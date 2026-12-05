module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, "The choosability
   version of Brooks' theorem -- a short proof", arXiv:2205.08326,
   https://arxiv.org/abs/2205.08326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08326.ListColoringExtension
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Choosability Version of Brooks' Theorem

Formalizes Michael Krivelevich's short proof of the choosability version of Brooks' theorem
(`arXiv:2205.08326`, `main.tex`, Theorem, lines 30–56): every
connected finite simple graph $G \not\simeq K_{\Delta + 1}$ with maximum degree at most $\Delta$
($\Delta \ge 3$) is $\Delta$-choosable.

Also establishes the disconnected `CliqueFree (Δ + 1)` corollary, the `listChromaticNumber ≤ Δ`
bound, and concrete `[Nontrivial]` non-vacuity and sharpness witnesses (`K_{3,3}`, `K₄`, and `C₅`,
illustrating the $\Delta = 2$ remark at line 34).

## Main declarations

- `Papers.arxiv_2205_08326.hasListColoring_of_connected_of_forall_degree_le`
- `Papers.arxiv_2205_08326.hasListColoring_of_connected_of_maxDegree_le`
- `Papers.arxiv_2205_08326.isChoosable_of_connected_of_forall_degree_le`
- `Papers.arxiv_2205_08326.isChoosable_of_connected_of_maxDegree_le`
- `Papers.arxiv_2205_08326.listChromaticNumber_le_of_connected_of_maxDegree_le`
- `Papers.arxiv_2205_08326.isChoosable_of_maxDegree_le_of_cliqueFree`
- `Papers.arxiv_2205_08326.isChoosable_three_completeBipartiteGraph_fin_three_three`,
  `Papers.arxiv_2205_08326.not_isChoosable_three_completeGraph_fin_four`,
  `Papers.arxiv_2205_08326.not_isChoosable_two_cycleGraph_five`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.08326`):
- Theorem statement (lines 30–31):
  `hasListColoring_of_connected_of_maxDegree_le`,
  `isChoosable_of_connected_of_maxDegree_le`,
  `listChromaticNumber_le_of_connected_of_maxDegree_le`.
- General case: cherry extraction, longest path `P`, farthest-neighbor cycle `C`, and Hamiltonian
  ordering $\sigma$ with (2) (lines 52–56): internal lemmas leading to
  `hasListColoring_of_connected_of_forall_degree_le`.
- $\Delta = 2$ separation remark (line 34): sharpness witness `not_isChoosable_two_cycleGraph_five`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2205_08326

open SimpleGraph

/-! ### 1. Component Inheritance, Non-Cliques, and Longest Simple Paths -/

section StructureHelpers

variable {V : Type*}

private lemma degree_induce_le {G : SimpleGraph V} {S : Set V} (v : S)
    [Fintype ↑((G.induce S).neighborSet v)] [Fintype ↑(G.neighborSet v.1)] :
    (G.induce S).degree v ≤ G.degree v.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((G.mem_neighborFinset v.1 w.1).mpr (((G.induce S).mem_neighborFinset v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_connectedComponent_le {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype ↥C] [DecidableRel C.toSimpleGraph.Adj]
    (v : ↥C) [Fintype ↑(G.neighborSet v.1)] :
    C.toSimpleGraph.degree v ≤ G.degree v.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun x ↦ x.1) (fun w hw ↦ Finset.mem_coe.mpr
    ((G.mem_neighborFinset v.1 w.1).mpr ((C.toSimpleGraph.mem_neighborFinset v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma exists_adj_mem_notMem_of_walk' {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma not_iso_completeGraph_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hlt : ∃ v : V, G.degree v < Δ) :
    ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1))) := by
  rintro ⟨e⟩
  obtain ⟨v, hv⟩ := hlt
  have hdeg : G.degree v = Δ := by
    rw [← e.degree_eq v]
    have hsub : (completeGraph (Fin (Δ + 1))).neighborFinset (e v) =
        Finset.univ.erase (e v) := by
      ext y; simp
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  omega

private lemma induced_component_properties [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {S : Set V} {w₀ : V} (hw₀ : w₀ ∉ S) (C : (G.induce S).ConnectedComponent)
    [Fintype ↥C] [DecidableRel C.toSimpleGraph.Adj] :
    Fintype.card ↥C < Fintype.card V ∧
    C.toSimpleGraph.Connected ∧
    (∀ x : ↥C, C.toSimpleGraph.degree x ≤ Δ) ∧
    (¬ Nonempty (C.toSimpleGraph ≃g completeGraph (Fin (Δ + 1)))) := by
  classical
  have hcard : Fintype.card ↥C < Fintype.card V := by
    refine Fintype.card_lt_of_injective_not_surjective
      (fun x : ↥C ↦ x.1.1) (fun a b h ↦ Subtype.ext (Subtype.ext h)) ?_
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj w₀
    exact hw₀ (hx ▸ x.1.2)
  have hC_conn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  let _ : Fintype S := Fintype.ofFinite S
  have hC_deg : ∀ x : ↥C, C.toSimpleGraph.degree x ≤ Δ := fun x ↦ by
    have h1 : C.toSimpleGraph.degree x ≤ (G.induce S).degree x.1 :=
      degree_connectedComponent_le C x
    have h2 : (G.induce S).degree x.1 ≤ G.degree x.1.1 :=
      degree_induce_le (G := G) (S := S) x.1
    exact (h1.trans h2).trans (hdeg x.1.1)
  have hex_lt : ∃ x : ↥C, C.toSimpleGraph.degree x < Δ := by
    obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
    let T : Set V := {z : V | ∃ hz : z ∈ S, (⟨z, hz⟩ : S) ∈ C}
    obtain ⟨p⟩ := hconn x₀.1 w₀
    obtain ⟨x, ⟨hxS, hxC⟩, y, hyT, hxy⟩ :=
      exists_adj_mem_notMem_of_walk' (S := T) p ⟨x₀.2, hx₀⟩ fun ⟨h, _⟩ ↦ hw₀ h
    have hyS : y ∉ S := fun hyS ↦ by
      have hsame : (⟨y, hyS⟩ : S) ∈ C :=
        (C.mem_supp_congr_adj (show (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy)).mp hxC
      exact hyT ⟨hyS, hsame⟩
    refine ⟨⟨⟨x, hxS⟩, hxC⟩, ?_⟩
    have hlt_x : (G.induce S).degree ⟨x, hxS⟩ < G.degree x := by
      let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hmap_sub : ((G.induce S).neighborFinset ⟨x, hxS⟩).map emb ⊂ G.neighborFinset x := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
          exact (G.mem_neighborFinset x w.1).mpr (((G.induce S).mem_neighborFinset _ _).mp hw)
        · have hy_nbr : y ∈ ((G.induce S).neighborFinset ⟨x, hxS⟩).map emb :=
            heq.symm ▸ (G.mem_neighborFinset x y).mpr hxy
          obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy_nbr
          exact hyS w.2
      calc (G.induce S).degree ⟨x, hxS⟩
          = ((G.induce S).neighborFinset ⟨x, hxS⟩).card :=
              (card_neighborFinset_eq_degree _ _).symm
        _ = (((G.induce S).neighborFinset ⟨x, hxS⟩).map emb).card :=
              (Finset.card_map emb).symm
        _ < (G.neighborFinset x).card := Finset.card_lt_card hmap_sub
        _ = G.degree x := G.card_neighborFinset_eq_degree x
    have h1 : C.toSimpleGraph.degree ⟨⟨x, hxS⟩, hxC⟩ ≤ (G.induce S).degree ⟨x, hxS⟩ :=
      degree_connectedComponent_le C ⟨⟨x, hxS⟩, hxC⟩
    have h3 := hdeg x
    omega
  exact ⟨hcard, hC_conn, hC_deg, not_iso_completeGraph_of_exists_degree_lt hex_lt⟩

private lemma exists_cherry_of_connected_of_regular_of_not_iso_complete [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = Δ)
    (hne : ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1)))) :
    ∃ v₁ v₂ v₃ : V, v₁ ≠ v₃ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ ¬ G.Adj v₁ v₃ := by
  classical
  have hnot_top : G ≠ ⊤ := by
    intro htop
    obtain ⟨v₀⟩ := hconn.nonempty
    have hcard : Fintype.card V = Δ + 1 := by
      have hdeg_top : G.degree v₀ = Fintype.card V - 1 := by
        have hsub : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
          ext w; simp [htop, mem_neighborFinset, eq_comm]
        rw [← card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      have hv₀ := hreg v₀
      omega
    let e : V ≃ Fin (Δ + 1) := Fintype.equivFinOfCardEq hcard
    refine hne ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    rw [htop, completeGraph_eq_top]
    simp [e.injective.eq_iff]
  have hnonadj : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall; push Not at hall
    exact hnot_top (eq_top_iff.mpr fun x y hxy ↦ hall x y hxy)
  obtain ⟨x, y, hxy_ne, hxy_nadj⟩ := hnonadj
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (hxy_ne rfl).elim
  | @cons _ w _ hxw q =>
    cases q with
    | nil => exact (hxy_nadj hxw).elim
    | @cons _ z _ hwz r =>
      have hxz_ne : x ≠ z := fun heq ↦ by
        subst heq
        have hdist : G.dist x y ≤ r.length := dist_le r
        simp only [Walk.length_cons] at hp
        omega
      have hxz_nadj : ¬ G.Adj x z := fun hxz ↦ by
        have hdist : G.dist x y ≤ (Walk.cons hxz r).length := dist_le (Walk.cons hxz r)
        simp only [Walk.length_cons] at hp hdist
        omega
      exact ⟨x, w, z, hxz_ne, hxw, hwz, hxz_nadj⟩

private lemma isChain_append_singleton {P : List V} {G : SimpleGraph V} {z : V}
    (hP : P.IsChain G.Adj) (hne : P ≠ []) (hadj : G.Adj (P.getLast hne) z) :
    (P ++ [z]).IsChain G.Adj := by
  induction P with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => exact List.IsChain.cons_cons hadj (List.isChain_singleton z)
    | cons b s =>
      rw [List.cons_append]
      cases hP with
      | cons_cons hab hrest =>
        refine List.IsChain.cons_cons hab (ih hrest (List.cons_ne_nil b s) ?_)
        simpa using hadj

private lemma isChain_getElem_adj {P : List V} {G : SimpleGraph V}
    (hP : P.IsChain G.Adj) {i : ℕ} (hi : i + 1 < P.length) :
    G.Adj P[i] P[i + 1] := by
  induction P generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b s =>
      cases hP with
      | cons_cons hab hrest =>
        cases i with
        | zero => exact hab
        | succ i' => exact ih hrest (by simpa using hi)

private lemma exists_longest_path_from_cherry [Finite V] {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} (hv₁₃ : v₁ ≠ v₃) (h₁₂ : G.Adj v₁ v₂) (h₂₃ : G.Adj v₂ v₃) :
    ∃ P : List V,
      P.Nodup ∧ P.IsChain G.Adj ∧ (∃ rest : List V, P = v₁ :: v₂ :: v₃ :: rest) ∧
      (∀ z : V, (h : P ≠ []) → G.Adj (P.getLast h) z → z ∈ P) := by
  classical
  have := Fintype.ofFinite V
  let Q : ℕ → Prop := fun d ↦ ∃ P : List V,
    P.Nodup ∧ P.IsChain G.Adj ∧ (∃ rest : List V, P = v₁ :: v₂ :: v₃ :: rest) ∧
    P.length + d = Fintype.card V
  have hnd₀ : ([v₁, v₂, v₃] : List V).Nodup := by
    simp [h₁₂.ne, h₂₃.ne, hv₁₃]
  have hch₀ : ([v₁, v₂, v₃] : List V).IsChain G.Adj :=
    List.IsChain.cons_cons h₁₂ (List.IsChain.cons_cons h₂₃ (List.isChain_singleton v₃))
  have hlen₀ : ([v₁, v₂, v₃] : List V).length ≤ Fintype.card V := hnd₀.length_le_card
  simp only [List.length_cons, List.length_nil] at hlen₀
  have hex : ∃ d : ℕ, Q d := ⟨Fintype.card V - 3, [v₁, v₂, v₃], hnd₀, hch₀, ⟨[], rfl⟩, by
    simp only [List.length_cons, List.length_nil]
    omega⟩
  let d : ℕ := Nat.find hex
  obtain ⟨P, hP_nd, hP_ch, ⟨rest, hP_eq⟩, hP_len⟩ := Nat.find_spec hex
  refine ⟨P, hP_nd, hP_ch, ⟨rest, hP_eq⟩, fun z hne hadj ↦ ?_⟩
  by_contra hzP
  have hP'_nd : (P ++ [z]).Nodup :=
    List.nodup_append.mpr ⟨hP_nd, List.nodup_singleton z, fun a ha b hb h ↦ by
      rw [List.mem_singleton.mp hb] at h; exact hzP (h ▸ ha)⟩
  have hd_pos : 1 ≤ d := by
    have hle := hP'_nd.length_le_card
    simp only [List.length_append, List.length_singleton] at hle
    omega
  have hP'_ch : (P ++ [z]).IsChain G.Adj := isChain_append_singleton hP_ch hne hadj
  have hP'_eq : P ++ [z] = v₁ :: v₂ :: v₃ :: (rest ++ [z]) := by
    rw [hP_eq]; simp
  have hlt : d - 1 < d := Nat.sub_lt hd_pos one_pos
  exact Nat.find_min hex hlt ⟨P ++ [z], hP'_nd, hP'_ch, ⟨rest ++ [z], hP'_eq⟩, by
    simp only [List.length_append, List.length_singleton]; omega⟩

end StructureHelpers

/-! ### 2. Hamiltonian Ordering Case and Strong Induction Proof -/

section MainProof

variable {V α : Type*}

private lemma hasListColoring_hamiltonian_case [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hreg : ∀ v : V, G.degree v = Δ) (hL : ∀ v : V, (L v).card = Δ)
    {n : ℕ} (hn4 : 4 ≤ n) (hn_card : Fintype.card V = n) (v : Fin n ↪ V)
    (hv_adj : ∀ t : Fin n, G.Adj (v t) (v ⟨(t.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hv02 : ¬ G.Adj (v ⟨0, by omega⟩) (v ⟨2, by omega⟩)) :
    G.HasListColoring L := by
  classical
  let v0 : V := v ⟨0, by omega⟩
  let v1 : V := v ⟨1, by omega⟩
  let v2 : V := v ⟨2, by omega⟩
  have hv_surj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨v.injective, by simp [hn_card]⟩).2
  have hex_j : ∃ w ∈ G.neighborFinset v1, w ≠ v0 ∧ w ≠ v2 := by
    by_contra hall; push Not at hall
    have hsub : G.neighborFinset v1 ⊆ ({v0, v2} : Finset V) := fun w hw ↦ by
      by_cases hw0 : w = v0
      · subst hw0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall w hw hw0))
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg v1] at hle
    have h2 : ({v0, v2} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hw_nbr, hw_ne0, hw_ne2⟩ := hex_j
  obtain ⟨j_fin, hj_eq⟩ := hv_surj w
  let j : ℕ := j_fin.1
  have hj_lt : j < n := j_fin.isLt
  have hj_adj : G.Adj v1 (v ⟨j, hj_lt⟩) := by
    have : v ⟨j, hj_lt⟩ = w := hj_eq
    rw [this]; exact (G.mem_neighborFinset v1 w).mp hw_nbr
  have hj_ge : 3 ≤ j := by
    have hj0 : j ≠ 0 := fun h ↦ hw_ne0 (by rw [← hj_eq]; congr 1; exact Fin.ext h)
    have hj1 : j ≠ 1 := fun h ↦
      hj_adj.ne (congrArg v (Fin.ext h.symm))
    have hj2 : j ≠ 2 := fun h ↦ hw_ne2 (by rw [← hj_eq]; congr 1; exact Fin.ext h)
    omega
  obtain ⟨c3, hc3L⟩ := Finset.card_pos.mp (by have := hL v2; omega : 0 < (L v2).card)
  obtain ⟨c1, hc1L, hinter⟩ :=
    exists_color_inter_pair_le_one (by omega : 1 ≤ Δ) v1 v0 (hL v1) (hL v0) c3
  let S : Finset V := {v0, v2}
  let f₀ : V → α := fun x ↦ if x = v0 then c1 else c3
  let M₁ : List V := List.ofFn fun i : Fin (j - 3) ↦ v ⟨i.1 + 3, by omega⟩
  let M₂ : List V := List.ofFn fun i : Fin (n - j) ↦ v ⟨n - 1 - i.1, by omega⟩
  let M : List V := M₁ ++ M₂
  have hM₁_nd : M₁.Nodup := List.nodup_ofFn.mpr fun a b hab ↦ by
    have hab' := congrArg Fin.val (v.injective hab); dsimp only at hab'; exact Fin.ext (by omega)
  have hM₂_nd : M₂.Nodup := List.nodup_ofFn.mpr fun a b hab ↦ by
    have ha := a.isLt; have hb := b.isLt
    have hab' := congrArg Fin.val (v.injective hab); dsimp only at hab'
    exact Fin.ext (by omega)
  have hM_disj : List.Disjoint M₁ M₂ := fun x hx₁ hx₂ ↦ by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx₁
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp hx₂
    have ha := a.isLt; have hb' := b.isLt
    have hab' := congrArg Fin.val (v.injective hb); dsimp only at hab'
    omega
  have hM_nd : M.Nodup :=
    List.nodup_append.mpr ⟨hM₁_nd, hM₂_nd, fun _ ha _ hb h ↦ hM_disj ha (h ▸ hb)⟩
  have hv0_ne_v1 : v0 ≠ v1 := fun h ↦ by
    have := congrArg Fin.val (v.injective h); dsimp only [v0, v1] at this; omega
  have hv2_ne_v1 : v2 ≠ v1 := fun h ↦ by
    have := congrArg Fin.val (v.injective h); dsimp only [v2, v1] at this; omega
  have hv0_ne_v2 : v0 ≠ v2 := fun h ↦ by
    have := congrArg Fin.val (v.injective h); dsimp only [v0, v2] at this; omega
  have huS : v1 ∉ S := fun h ↦ by
    rcases Finset.mem_insert.mp h with h0 | h2
    · exact hv0_ne_v1 h0.symm
    · exact hv2_ne_v1 (Finset.mem_singleton.mp h2).symm
  have huM : v1 ∉ M := fun h ↦ by
    rcases List.mem_append.mp h with h1 | h2
    · obtain ⟨a, ha⟩ := List.mem_ofFn.mp h1
      have := congrArg Fin.val (v.injective ha); dsimp only [v1] at this; omega
    · obtain ⟨b, hb⟩ := List.mem_ofFn.mp h2
      have := b.isLt
      have hb' := congrArg Fin.val (v.injective hb); dsimp only [v1] at hb'; omega
  have hdisj : ∀ x ∈ M, x ∉ S := fun x hxM hxS ↦ by
    have hidx : ∃ t : Fin n, 3 ≤ t.1 ∧ x = v t := by
      rcases List.mem_append.mp hxM with h1 | h2
      · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h1; exact ⟨⟨a.1 + 3, by omega⟩, by simp, rfl⟩
      · obtain ⟨b, rfl⟩ := List.mem_ofFn.mp h2
        have := b.isLt
        exact ⟨⟨n - 1 - b.1, by omega⟩, by simp; omega, rfl⟩
    obtain ⟨t, ht3, rfl⟩ := hidx
    rcases Finset.mem_insert.mp hxS with h0 | h2
    · have := congrArg Fin.val (v.injective h0); dsimp only at this; omega
    · have := congrArg Fin.val (v.injective (Finset.mem_singleton.mp h2))
      dsimp only at this; omega
  have hcov : ∀ x : V, x ∈ S ∨ x ∈ M ∨ x = v1 := fun x ↦ by
    obtain ⟨t, rfl⟩ := hv_surj x
    by_cases ht0 : t.1 = 0
    · exact Or.inl (Finset.mem_insert.mpr (Or.inl (by congr 1; exact Fin.ext ht0)))
    · by_cases ht1 : t.1 = 1
      · exact Or.inr (Or.inr (by congr 1; exact Fin.ext ht1))
      · by_cases ht2 : t.1 = 2
        · exact Or.inl (Finset.mem_insert_of_mem
            (Finset.mem_singleton.mpr (by congr 1; exact Fin.ext ht2)))
        · by_cases htj : t.1 < j
          · refine Or.inr (Or.inl (List.mem_append_left M₂
              (List.mem_ofFn.mpr ⟨⟨t.1 - 3, by omega⟩, ?_⟩)))
            congr 1; exact Fin.ext (by dsimp; omega)
          · have ht_lt := t.isLt
            refine Or.inr (Or.inl (List.mem_append_right M₁
              (List.mem_ofFn.mpr ⟨⟨n - 1 - t.1, by omega⟩, ?_⟩)))
            congr 1; exact Fin.ext (by dsimp; omega)
  have hM₁_len : M₁.length = j - 3 := List.length_ofFn
  have hM₂_len : M₂.length = n - j := List.length_ofFn
  have hM_len : M.length = (j - 3) + (n - j) := by simp [M, hM₁_len, hM₂_len]
  have hnext : ∀ i : Fin M.length, ∃ y : V,
      G.Adj M[i] y ∧ (y = v1 ∨ ∃ k : Fin M.length, i < k ∧ M[k] = y) := by
    intro i
    have hi_lt : i.1 < (j - 3) + (n - j) := hM_len ▸ i.isLt
    by_cases hi1 : i.1 < j - 3
    · have hMi : M[i] = v ⟨i.1 + 3, by omega⟩ := by
        change (M₁ ++ M₂)[i.1] = _
        rw [List.getElem_append_left (by rw [hM₁_len]; exact hi1)]
        simp [M₁]
      have hadj : G.Adj (v ⟨i.1 + 3, by omega⟩) (v ⟨i.1 + 4, by omega⟩) := by
        have h := hv_adj ⟨i.1 + 3, by omega⟩
        have hmod : (i.1 + 3 + 1) % n = i.1 + 4 := Nat.mod_eq_of_lt (by omega)
        simpa only [hmod] using h
      refine ⟨v ⟨i.1 + 4, by omega⟩, hMi ▸ hadj, ?_⟩
      right
      by_cases hlast₁ : i.1 + 1 < j - 3
      · have hi_succ : i.1 + 1 < M.length :=
          Nat.lt_of_lt_of_eq (by omega : i.1 + 1 < (j - 3) + (n - j)) hM_len.symm
        refine ⟨⟨i.1 + 1, hi_succ⟩, Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1), ?_⟩
        change (M₁ ++ M₂)[i.1 + 1] = _
        rw [List.getElem_append_left (by rw [hM₁_len]; exact hlast₁)]
        simp [M₁, Nat.add_assoc]
      · have hi_end : (j - 3) + (n - j - 1) < M.length :=
          Nat.lt_of_lt_of_eq (by omega : (j - 3) + (n - j - 1) < (j - 3) + (n - j)) hM_len.symm
        refine ⟨⟨(j - 3) + (n - j - 1), hi_end⟩, Fin.mk_lt_mk.mpr (by omega), ?_⟩
        change (M₁ ++ M₂)[(j - 3) + (n - j - 1)] = _
        rw [List.getElem_append_right (by rw [hM₁_len]; omega)]
        simp only [M₂, List.getElem_ofFn, hM₁_len, Nat.add_sub_cancel_left]
        congr 1; exact Fin.ext (by dsimp; omega)
    · let r : ℕ := i.1 - (j - 3)
      have hr_lt : r < n - j := by omega
      have hMi : M[i] = v ⟨n - 1 - r, by omega⟩ := by
        change (M₁ ++ M₂)[i.1] = _
        rw [List.getElem_append_right (by rw [hM₁_len]; omega)]
        simp [M₂, hM₁_len, r]
      by_cases hlast₂ : r + 1 < n - j
      · have hadj : G.Adj (v ⟨n - 1 - r, by omega⟩) (v ⟨n - 1 - (r + 1), by omega⟩) := by
          have h := hv_adj ⟨n - 1 - (r + 1), by omega⟩
          have hmod : (n - 1 - (r + 1) + 1) % n = n - 1 - r := by
            rw [show n - 1 - (r + 1) + 1 = n - 1 - r by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have h' : G.Adj (v ⟨n - 1 - (r + 1), by omega⟩) (v ⟨n - 1 - r, by omega⟩) := by
            simpa only [hmod] using h
          exact h'.symm
        refine ⟨v ⟨n - 1 - (r + 1), by omega⟩, hMi ▸ hadj, ?_⟩
        right
        have hi_succ : i.1 + 1 < M.length :=
          Nat.lt_of_lt_of_eq (by omega : i.1 + 1 < (j - 3) + (n - j)) hM_len.symm
        refine ⟨⟨i.1 + 1, hi_succ⟩, Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1), ?_⟩
        change (M₁ ++ M₂)[i.1 + 1] = _
        rw [List.getElem_append_right (by rw [hM₁_len]; omega)]
        simp only [M₂, List.getElem_ofFn, hM₁_len]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hr_last : n - 1 - r = j := by omega
        have hMi' : M[i] = v ⟨j, hj_lt⟩ := by
          rw [hMi]; congr 1; exact Fin.ext hr_last
        refine ⟨v1, hMi' ▸ hj_adj.symm, Or.inl rfl⟩
  have hf₀L : ∀ x ∈ S, f₀ x ∈ L x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · simp [f₀, hc1L]
    · rw [Finset.mem_singleton.mp hx2]
      simp [f₀, hv0_ne_v2.symm, hc3L]
  have hf₀adj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f₀ x ≠ f₀ y := fun x hx y hy hxy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx2 <;>
      rcases Finset.mem_insert.mp hy with rfl | hy2
    · exact (hxy.ne rfl).elim
    · rw [Finset.mem_singleton.mp hy2] at hxy; exact (hv02 hxy).elim
    · rw [Finset.mem_singleton.mp hx2] at hxy; exact (hv02 hxy.symm).elim
    · rw [Finset.mem_singleton.mp hx2, Finset.mem_singleton.mp hy2] at hxy
      exact (hxy.ne rfl).elim
  have hv0_adj_v1 : G.Adj v1 v0 := by
    have h := hv_adj ⟨0, by omega⟩
    have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    have h' : G.Adj v0 v1 := by simpa only [v0, v1, hmod] using h
    exact h'.symm
  have hv2_adj_v1 : G.Adj v1 v2 := by
    have h := hv_adj ⟨1, by omega⟩
    have hmod : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    simpa only [v1, v2, hmod] using h
  have hv0_S : v0 ∈ S := Finset.mem_insert_self _ _
  have hv2_S : v2 ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hf₀_v0 : f₀ v0 = c1 := by simp [f₀]
  have hf₀_v2 : f₀ v2 = c3 := by simp [f₀, hv0_ne_v2.symm]
  refine hasListColoring_extend_list_and_final (fun x ↦ (hreg x).le) hL S M f₀ hM_nd
    huS huM hdisj hcov hnext hf₀L hf₀adj hv0_ne_v2 hv0_adj_v1 hv2_adj_v1 hv0_S hv2_S ?_
  rwa [hf₀_v0, hf₀_v2]

private lemma hasListColoring_strong_ind {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L : V → Finset α),
      Fintype.card V = n → G.Connected → (∀ v : V, G.degree v ≤ Δ) →
      (¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1)))) →
      (∀ v : V, (L v).card = Δ) → G.HasListColoring L := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ L hn hconn hdeg hne hL
    classical
    by_cases hle : Fintype.card V ≤ Δ
    · exact hasListColoring_of_card_le G hle fun v ↦ (hL v).ge
    · by_cases hlt : ∃ v : V, G.degree v < Δ
      · obtain ⟨v, hv_lt⟩ := hlt
        have hcomp : ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
            C.toSimpleGraph.HasListColoring (fun x ↦ L x.1.1) := fun C ↦ by
          let _ : Fintype ↥C := Fintype.ofFinite ↥C
          let _ : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
          obtain ⟨hcard, hC_conn, hC_deg, hC_ne⟩ :=
            induced_component_properties hconn hdeg (Set.notMem_compl_iff.mpr rfl) C
          exact ih (Fintype.card ↥C) (hn ▸ hcard) C.toSimpleGraph (fun x ↦ L x.1.1) rfl
            hC_conn hC_deg hC_ne fun x ↦ hL x.1.1
        exact hasListColoring_of_induce_compl_singleton_of_deg_lt (hL v ▸ hv_lt)
          (hasListColoring_induce_of_components hcomp)
      · push Not at hlt
        have hreg : ∀ v : V, G.degree v = Δ := fun v ↦ le_antisymm (hdeg v) (hlt v)
        obtain ⟨v₁, v₂, v₃, hv₁₃, h₁₂, h₂₃, hv₁₃_nadj⟩ :=
          exists_cherry_of_connected_of_regular_of_not_iso_complete hconn hreg hne
        obtain ⟨P, hP_nd, hP_ch, ⟨rest, hP_eq⟩, hP_max⟩ :=
          exists_longest_path_from_cherry hv₁₃ h₁₂ h₂₃
        set ℓ : ℕ := P.length
        have hℓ3 : 3 ≤ ℓ := by simp [ℓ, hP_eq]
        have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
        let vP : ℕ → V := fun m ↦ P.getD m v₁
        have hvP_eq : ∀ {m : ℕ} (hm : m < ℓ), vP m = P[m]'hm := fun {m} hm ↦ by
          dsimp only [vP]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
        have hvP_adj : ∀ {m : ℕ}, m + 1 < ℓ → G.Adj (vP m) (vP (m + 1)) := fun {m} hm ↦ by
          rw [hvP_eq (by omega), hvP_eq hm]
          exact isChain_getElem_adj hP_ch hm
        have hlast_eq : P.getLast hP_ne = vP (ℓ - 1) := by
          rw [List.getLast_eq_getElem hP_ne, hvP_eq (by omega)]
        have hP_nbr : ∀ z : V, G.Adj (vP (ℓ - 1)) z → z ∈ P := fun z hz ↦
          hP_max z hP_ne (hlast_eq ▸ hz)
        have hex_i : ∃ i : ℕ, i < ℓ - 1 ∧ G.Adj (vP i) (vP (ℓ - 1)) :=
          ⟨ℓ - 2, by omega, by
            have := hvP_adj (m := ℓ - 2) (by omega)
            rwa [show ℓ - 2 + 1 = ℓ - 1 by omega] at this⟩
        let i₀ : ℕ := Nat.find hex_i
        have hi₀_lt : i₀ < ℓ - 1 := (Nat.find_spec hex_i).1
        have hi₀_adj : G.Adj (vP i₀) (vP (ℓ - 1)) := (Nat.find_spec hex_i).2
        have hi₀_min : ∀ j < i₀, ¬ G.Adj (vP j) (vP (ℓ - 1)) := fun j hj h ↦
          Nat.find_min hex_i hj ⟨by omega, h⟩
        let k : ℕ := ℓ - i₀
        have hk3 : 3 ≤ k := by
          have hsub : G.neighborFinset (vP (ℓ - 1)) ⊆ (Finset.Ico i₀ (ℓ - 1)).image vP := by
            intro z hz
            have hadj : G.Adj (vP (ℓ - 1)) z := (G.mem_neighborFinset _ _).mp hz
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hP_nbr z hadj)
            have hj_ne : j ≠ ℓ - 1 := fun h ↦ by
              rw [← hvP_eq hj, h] at hadj
              exact hadj.ne rfl
            have hj_ge : i₀ ≤ j := by
              by_contra hlt_j; push Not at hlt_j
              refine hi₀_min j hlt_j ?_
              rw [hvP_eq (by omega)]
              exact hadj.symm
            exact Finset.mem_image.mpr
              ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, by omega⟩, hvP_eq (by omega)⟩
          have hcard_le := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [G.card_neighborFinset_eq_degree, hreg (vP (ℓ - 1)), Nat.card_Ico] at hcard_le
          omega
        let cyc : Fin k ↪ V :=
          ⟨fun t ↦ vP (i₀ + t.1), fun a b hab ↦ by
            have ha : i₀ + a.1 < ℓ := by have := a.isLt; omega
            have hb : i₀ + b.1 < ℓ := by have := b.isLt; omega
            dsimp only at hab
            rw [hvP_eq ha, hvP_eq hb] at hab
            have heq := (List.Nodup.getElem_inj_iff hP_nd).mp hab
            exact Fin.ext (by omega)⟩
        have hcyc_apply : ∀ t : Fin k, cyc t = vP (i₀ + t.1) := fun _ ↦ rfl
        have hcyc_adj : ∀ t : Fin k,
            G.Adj (cyc t) (cyc ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := fun t ↦ by
          rw [hcyc_apply, hcyc_apply]
          dsimp only
          by_cases hlast : t.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hlast, ← Nat.add_assoc]
            exact hvP_adj (by omega)
          · have htl : t.1 + 1 = k := by have := t.isLt; omega
            rw [htl, Nat.mod_self, Nat.add_zero, show i₀ + t.1 = ℓ - 1 by omega]
            exact hi₀_adj.symm
        by_cases hkn : k < Fintype.card V
        · have hcompl_comp : ∀ C : (G.induce (Set.range cyc)ᶜ).ConnectedComponent,
              C.toSimpleGraph.HasListColoring (fun x ↦ L x.1.1) := fun C ↦ by
            let _ : Fintype ↥C := Fintype.ofFinite ↥C
            let _ : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
            have h0_not : cyc ⟨0, by omega⟩ ∉ (Set.range cyc)ᶜ :=
              Set.notMem_compl_iff.mpr ⟨⟨0, by omega⟩, rfl⟩
            obtain ⟨hcard, hC_conn, hC_deg, hC_ne⟩ :=
              induced_component_properties hconn hdeg h0_not C
            exact ih (Fintype.card ↥C) (hn ▸ hcard) C.toSimpleGraph (fun x ↦ L x.1.1) rfl
              hC_conn hC_deg hC_ne fun x ↦ hL x.1.1
          have hi₀_int : ∃ t₀ : Fin k, ∀ z : V, G.Adj (cyc t₀) z → z ∈ Set.range cyc := by
            refine ⟨⟨k - 1, by omega⟩, fun z hz ↦ ?_⟩
            have hidx : i₀ + (k - 1) = ℓ - 1 := by omega
            have hz' : G.Adj (vP (ℓ - 1)) z := by
              rw [hcyc_apply, hidx] at hz
              exact hz
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hP_nbr z hz')
            have hj_ne : j ≠ ℓ - 1 := fun h ↦ by
              rw [← hvP_eq hj, h] at hz'
              exact hz'.ne rfl
            have hj_ge : i₀ ≤ j := by
              by_contra hlt_j; push Not at hlt_j
              refine hi₀_min j hlt_j ?_
              rw [hvP_eq (by omega)]
              exact hz'.symm
            refine ⟨⟨j - i₀, by omega⟩, ?_⟩
            rw [hcyc_apply, show i₀ + (j - i₀) = j by omega, hvP_eq hj]
          exact hasListColoring_of_nonHamCycle_with_internal_vertex (by omega) hconn hdeg hL
            hk3 hkn cyc hcyc_adj hi₀_int (hasListColoring_induce_of_components hcompl_comp)
        · have hle_card : ℓ ≤ Fintype.card V := hP_nd.length_le_card
          have hi₀_zero : i₀ = 0 := by omega
          have hk_eq : k = Fintype.card V := by omega
          let v : Fin (Fintype.card V) ↪ V :=
            ⟨fun t ↦ cyc ⟨t.1, by omega⟩, fun a b hab ↦
              Fin.ext (by simpa using congrArg Fin.val (cyc.injective hab))⟩
          have hv_apply : ∀ t : Fin (Fintype.card V), v t = cyc ⟨t.1, by omega⟩ := fun _ ↦ rfl
          have hv_adj : ∀ t : Fin (Fintype.card V),
              G.Adj (v t) (v ⟨(t.1 + 1) % Fintype.card V,
                Nat.mod_lt _ (by omega)⟩) := fun t ↦ by
            rw [hv_apply, hv_apply, hcyc_apply, hcyc_apply]
            dsimp only
            rw [congrArg ((t.1 + 1) % ·) hk_eq.symm]
            have h := hcyc_adj ⟨t.1, by omega⟩
            rw [hcyc_apply, hcyc_apply] at h
            dsimp only at h
            exact h
          have hv02 : ¬ G.Adj (v ⟨0, by omega⟩) (v ⟨2, by omega⟩) := by
            have hv0 : v ⟨0, by omega⟩ = v₁ := by
              rw [hv_apply, hcyc_apply, hi₀_zero, Nat.zero_add, hvP_eq (by omega)]
              simp [hP_eq]
            have hv2 : v ⟨2, by omega⟩ = v₃ := by
              rw [hv_apply, hcyc_apply, hi₀_zero, Nat.zero_add, hvP_eq (by omega)]
              simp [hP_eq]
            rwa [hv0, hv2]
          exact hasListColoring_hamiltonian_case hΔ hreg hL (by omega) rfl v hv_adj hv02

/-- **Choosability version of Brooks' Theorem (degree-bound, polymorphic colors)**: if `G` is a
finite connected simple graph (`G ≄ K_{Δ + 1}`) with `G.degree v ≤ Δ` (`3 ≤ Δ`) for all `v`, then
`G` admits a proper `L`-list coloring whenever `Δ ≤ (L v).card` for all `v`. -/
theorem hasListColoring_of_connected_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (hne : ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1))))
    {L : V → Finset α} (hL : ∀ v : V, Δ ≤ (L v).card) :
    G.HasListColoring L := by
  obtain ⟨L', hL'⟩ := exists_sublist_card_eq L hL
  exact hasListColoring_mono (fun v ↦ (hL' v).1)
    (hasListColoring_strong_ind hΔ (Fintype.card V) G L' rfl hconn hdeg hne fun v ↦ (hL' v).2)

/-- **Choosability version of Brooks' Theorem (`maxDegree`, polymorphic colors)**: if `G` is a
finite connected simple graph (`G ≄ K_{Δ + 1}`) with `G.maxDegree ≤ Δ` (`3 ≤ Δ`), then `G` admits
a proper `L`-list coloring whenever `Δ ≤ (L v).card` for all `v`. -/
theorem hasListColoring_of_connected_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : G.Connected)
    (hdeg : G.maxDegree ≤ Δ) (hne : ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1))))
    {L : V → Finset α} (hL : ∀ v : V, Δ ≤ (L v).card) :
    G.HasListColoring L :=
  hasListColoring_of_connected_of_forall_degree_le hΔ hconn
    (fun v ↦ (G.degree_le_maxDegree v).trans hdeg) hne hL

/-- **Choosability version of Brooks' Theorem (`SimpleGraph.IsChoosable`, degree-bound)**: every
finite connected simple graph `G ≄ K_{Δ + 1}` with `∀ v, G.degree v ≤ Δ` (`3 ≤ Δ`) is
`Δ`-choosable. -/
theorem isChoosable_of_connected_of_forall_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (hne : ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1)))) :
    G.IsChoosable Δ :=
  isChoosable_of_forall_hasListColoring fun _ hL ↦
    hasListColoring_of_connected_of_forall_degree_le hΔ hconn hdeg hne hL

/-- **Choosability version of Brooks' Theorem (`SimpleGraph.IsChoosable`, `maxDegree`)**: every
finite connected simple graph `G ≄ K_{Δ + 1}` with `G.maxDegree ≤ Δ` (`3 ≤ Δ`) is
`Δ`-choosable. -/
theorem isChoosable_of_connected_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : G.Connected)
    (hdeg : G.maxDegree ≤ Δ) (hne : ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1)))) :
    G.IsChoosable Δ :=
  isChoosable_of_connected_of_forall_degree_le hΔ hconn
    (fun v ↦ (G.degree_le_maxDegree v).trans hdeg) hne

/-- Choice number bound: under the hypotheses of Brooks' theorem (`3 ≤ Δ`, connected,
`G.maxDegree ≤ Δ`, `G ≄ K_{Δ + 1}`), `G.listChromaticNumber ≤ Δ`. -/
theorem listChromaticNumber_le_of_connected_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : G.Connected)
    (hdeg : G.maxDegree ≤ Δ) (hne : ¬ Nonempty (G ≃g completeGraph (Fin (Δ + 1)))) :
    G.listChromaticNumber ≤ Δ :=
  (G.listChromaticNumber_le_iff Δ).mpr
    (isChoosable_of_connected_of_maxDegree_le hΔ hconn hdeg hne)

/-- Componentwise corollary without connectedness: any finite `(Δ + 1)`-clique-free simple graph
with `G.maxDegree ≤ Δ` (`3 ≤ Δ`) is `Δ`-choosable. -/
theorem isChoosable_of_maxDegree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hclique : G.CliqueFree (Δ + 1)) :
    G.IsChoosable Δ := by
  classical
  refine isChoosable_of_forall_hasListColoring fun L hL ↦
    hasListColoring_induce_of_components fun C ↦ ?_
  let _ : Fintype ↥C := Fintype.ofFinite ↥C
  let _ : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  have hC_conn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hC_deg : ∀ v : ↥C, C.toSimpleGraph.degree v ≤ Δ := fun v ↦
    (degree_connectedComponent_le C v).trans ((G.degree_le_maxDegree v.1).trans hdeg)
  have hC_ne : ¬ Nonempty (C.toSimpleGraph ≃g completeGraph (Fin (Δ + 1))) := by
    rintro ⟨e⟩
    let S : Finset V := Finset.univ.image (fun i : Fin (Δ + 1) ↦ (e.symm i).1)
    have hinj : Function.Injective (fun i : Fin (Δ + 1) ↦ (e.symm i).1) := fun a b h ↦
      e.symm.injective (Subtype.ext h)
    refine hclique S ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun h ↦ hab (by rw [h])
    exact e.symm.map_adj_iff.mpr hij
  exact hasListColoring_of_connected_of_forall_degree_le hΔ hC_conn hC_deg hC_ne fun v ↦ hL v.1

end MainProof

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Joint non-vacuity witness: `K_{3,3}` satisfies all hypotheses of Brooks' choosability theorem
for `Δ = 3` (connected, `maxDegree ≤ 3`, `≄ K₄`) and is `3`-choosable. -/
theorem isChoosable_three_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsChoosable 3 := by
  classical
  have hconn : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
    refine Connected.mk fun u v ↦ ?_
    rcases u with u | u <;> rcases v with v | v
    · exact Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (Sum.inl u) (Sum.inr 0) by simp) |>.trans
        (Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
          (Sum.inr 0) (Sum.inl v) by simp))
    · exact Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (Sum.inl u) (Sum.inr v) by simp)
    · exact Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (Sum.inr u) (Sum.inl v) by simp)
    · exact Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (Sum.inr u) (Sum.inl 0) by simp) |>.trans
        (Adj.reachable (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
          (Sum.inl 0) (Sum.inr v) by simp))
  have hdeg : ∀ v : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).degree v ≤ 3 := by
    rintro (v | w)
    · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl v) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr w) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hne : ¬ Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)) ≃g completeGraph (Fin 4)) := by
    rintro ⟨e⟩
    have hcard := Fintype.card_congr e.toEquiv
    simp at hcard
  exact isChoosable_of_connected_of_forall_degree_le (by decide : 3 ≤ 3) hconn hdeg hne

/-- Sharpness of `G ≄ K_{Δ + 1}`: `K₄` is connected with `maxDegree ≤ 3` yet not
`3`-choosable. -/
theorem not_isChoosable_three_completeGraph_fin_four :
    ¬ (completeGraph (Fin 4)).IsChoosable 3 := fun h ↦ by
  have hcol := h.colorable
  rw [completeGraph_eq_top] at hcol
  exact not_colorable_top_fin_four_three hcol

/-- Sharpness of `3 ≤ Δ` (`main.tex` line 34 remark): `C₅` is connected with `maxDegree ≤ 2` and
`C₅ ≄ K₃`, yet not `2`-choosable. -/
theorem not_isChoosable_two_cycleGraph_five :
    ¬ (cycleGraph 5).IsChoosable 2 := fun h ↦
  not_colorable_cycleGraph_five_two h.colorable

end Witnesses

end Papers.arxiv_2205_08326

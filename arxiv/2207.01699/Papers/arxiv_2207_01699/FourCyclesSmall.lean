module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Felipe
   Hernández-Lorenzana, Rocío Sánchez-López, "Cycles of length 3 and 4 in edge-colored complete
   graphs with restrictions in the color transitions", arXiv:2207.01699,
   https://arxiv.org/abs/2207.01699. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01699.ThreeCycles

import Mathlib.Tactic.Linarith

/-!
# Cycles of Length 4 in $H$-Colored Complete Graphs of Small Order ($4 \le n < 9$)

This module formalizes the existence theorem for $H$-cycles of length $4$ through every vertex of
an $H$-colored complete graph of small order $4 \le n < 9$ from Hortensia Galeana-Sánchez, Felipe
Hernández-Lorenzana, and Rocío Sánchez-López, *"Cycles of length 3 and 4 in edge-colored complete
graphs with restrictions in the color transitions"* (`arXiv:2207.01699`), in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_lt_nine_completePartiteNumber`:
  complete-partite-number and natural-number inequality form of the small-order $4$-$H$-cycle
  theorem ($4 \le |V| < 9$).
- `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_lt_nine`: every vertex of an
  $H$-colored $K_n$ ($4 \le n < 9$) with $k_x \ge (n + 1) / 2$ and no $3$-obstructed $4$-cycle
  starts and ends an $H$-cycle of length $4$.
- `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_lt_nine_mem_support`:
  cycle-support membership formulation of `exists_isHCycle_length_four_of_lt_nine`.

## Source correspondence

- `Cycles_of_length_3_and_4_in_edge-colored_complete_graphs.tex`
  (`arXiv:2207.01699`):
  - Theorem 1.3 (`\label{teo:4Hciclo-1}`, lines 136–143) and its proof in Section 4
    (lines 338–411):
    `exists_isHCycle_length_four_of_lt_nine_completePartiteNumber`,
    `exists_isHCycle_length_four_of_lt_nine`,
    `exists_isHCycle_length_four_of_lt_nine_mem_support`.
-/

@[expose] public section

namespace Papers.arxiv_2207_01699

open SimpleGraph Finset Function

/-! ### Pullback Transport, Equivalence Transfer, and Single-Vertex Deletion -/

section PullbackAndDeletion

universe u

variable {V : Type u} {V' C : Type*}

private abbrev topGraphHom (f : V' ↪ V) : (⊤ : SimpleGraph V') →g (⊤ : SimpleGraph V) :=
  ⟨f, by simp⟩

private lemma isHWalk_map_topGraphHom (H : Digraph C) (c : TopEdgeLabeling V C)
    (f : V' ↪ V) {u v : V'} (p : (⊤ : SimpleGraph V').Walk u v) :
    IsHWalk H c (p.map (topGraphHom f)) ↔
      IsHWalk H (TopEdgeLabeling.pullback c f) p := by
  rw [isHWalk_iff, isHWalk_iff, Walk.edgeList_map, List.map_map]
  rfl

private lemma isHCycle_map_topGraphHom (H : Digraph C) (c : TopEdgeLabeling V C)
    (f : V' ↪ V) {u : V'} (p : (⊤ : SimpleGraph V').Walk u u) :
    IsHCycle H c (p.map (topGraphHom f)) ↔
      IsHCycle H (TopEdgeLabeling.pullback c f) p := by
  rw [isHCycle_iff, isHCycle_iff, Walk.isCycle_map_iff_of_injective f.injective,
    isHWalk_map_topGraphHom, Walk.lastEdgeColor?_map, Walk.firstEdgeColor?_map]

private lemma cycleObstructionCount_map_topGraphHom (H : Digraph C) (c : TopEdgeLabeling V C)
    (f : V' ↪ V) {u : V'} (p : (⊤ : SimpleGraph V').Walk u u) :
    cycleObstructionCount H c (p.map (topGraphHom f)) =
      cycleObstructionCount H (TopEdgeLabeling.pullback c f) p := by
  classical
  rw [cycleObstructionCount_def, cycleObstructionCount_def]
  let φ := topGraphHom f
  have hlen : (p.map φ).length = p.length := Walk.length_map φ p
  have hget : ∀ (k : ℕ) (hk1 : k < (p.map φ).length) (hk2 : k < p.length),
      c ((p.map φ).edgeList[k]'(by rw [Walk.length_edgeList]; exact hk1)) =
        (TopEdgeLabeling.pullback c f)
          (p.edgeList[k]'(by rw [Walk.length_edgeList]; exact hk2)) := by
    intro k hk1 hk2
    simp only [Walk.edgeList_map, List.getElem_map]
    rfl
  refine Finset.card_bij (fun i _ ↦ ⟨i.val, hlen ▸ i.isLt⟩) ?_
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [isCycleObstructionAt_def] at hi ⊢
    let m : ℕ := i.val
    have hidx : (m + (p.map φ).length - 1) % (p.map φ).length =
        (m + p.length - 1) % p.length := by rw [hlen]
    have h1 := hget ((m + (p.map φ).length - 1) % (p.map φ).length)
      (Nat.mod_lt _ i.pos) (hidx ▸ Nat.mod_lt _ (hlen ▸ i.pos))
    have h1' : (TopEdgeLabeling.pullback c f)
        (p.edgeList[(m + (p.map φ).length - 1) % (p.map φ).length]'(by
          rw [Walk.length_edgeList]; exact hidx ▸ Nat.mod_lt _ (hlen ▸ i.pos))) =
      (TopEdgeLabeling.pullback c f)
        (p.edgeList[(m + p.length - 1) % p.length]'(by
          rw [Walk.length_edgeList]; exact Nat.mod_lt _ (hlen ▸ i.pos))) := by congr 2
    have h2 := hget m i.isLt (hlen ▸ i.isLt)
    rwa [h1, h1', h2] at hi
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, hlen.symm ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [isCycleObstructionAt_def] at hj ⊢
    let m : ℕ := j.val
    have hidx : (m + (p.map φ).length - 1) % (p.map φ).length =
        (m + p.length - 1) % p.length := by rw [hlen]
    have h1 := hget ((m + (p.map φ).length - 1) % (p.map φ).length)
      (Nat.mod_lt _ (hlen.symm ▸ j.pos)) (hidx ▸ Nat.mod_lt _ j.pos)
    have h1' : (TopEdgeLabeling.pullback c f)
        (p.edgeList[(m + (p.map φ).length - 1) % (p.map φ).length]'(by
          rw [Walk.length_edgeList]; exact hidx ▸ Nat.mod_lt _ j.pos)) =
      (TopEdgeLabeling.pullback c f)
        (p.edgeList[(m + p.length - 1) % p.length]'(by
          rw [Walk.length_edgeList]; exact Nat.mod_lt _ j.pos)) := by congr 2
    have h2 := hget m (hlen.symm ▸ j.isLt) j.isLt
    rwa [h1, h1', h2]

private def kotzigNeighborPullbackEmbedding {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) (f : V' ↪ V) (x : V') :
    kotzigNeighborGraph H (TopEdgeLabeling.pullback c f) x ↪g
      kotzigNeighborGraph H c (f x) where
  toFun u := ⟨f u.1, f.injective.ne u.2⟩
  inj' _ _ h := Subtype.ext (f.injective (Subtype.ext_iff.mp h))
  map_rel_iff' := @fun u₁ u₂ ↦ by
    rw [kotzigNeighborGraph_adj hH, kotzigNeighborGraph_adj hH]
    exact and_congr_left fun _ ↦
      ⟨fun hne h ↦ hne (Subtype.ext (congrArg f (Subtype.ext_iff.mp h))),
       fun hne h ↦ hne (Subtype.ext (f.injective (Subtype.ext_iff.mp h)))⟩

private def kotzigNeighborPullbackIso {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) (e : V' ≃ V) (x : V') :
    kotzigNeighborGraph H (TopEdgeLabeling.pullback c e.toEmbedding) x ≃g
      kotzigNeighborGraph H c (e x) where
  toFun u := ⟨e u.1, e.injective.ne u.2⟩
  invFun w := ⟨e.symm w.1, fun h ↦ w.2 (by simpa using congrArg e h)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := (kotzigNeighborPullbackEmbedding hH c e.toEmbedding x).map_rel_iff'

private lemma card_top_neighborSet [Fintype V] (x : V)
    [Fintype ((⊤ : SimpleGraph V).neighborSet x)] :
    Fintype.card ((⊤ : SimpleGraph V).neighborSet x) = Fintype.card V - 1 := by
  classical
  let eqv : (⊤ : SimpleGraph V).neighborSet x ≃ ↑(Finset.univ.erase x) :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr
        ⟨(((⊤ : SimpleGraph V).mem_neighborSet x y.1).mp y.2).ne', Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨y.1, (top_adj _ _).mpr (Finset.mem_erase.mp y.2).1.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ]

/-- Transferring the existence of a length-`4` `H`-cycle at `v` along `e : Fin n ≃ V` sending `0`
to `v`. -/
private lemma exists_isHCycle_length_four_of_equiv_fin [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) (c : TopEdgeLabeling V C) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : Fintype.card V = n)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, n + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (hfin : ∀ (c' : TopEdgeLabeling (Fin n) C),
      (∀ x : Fin n, (kotzigGraph H c' x).IsCompleteMultipartite) →
      (∀ x : Fin n, n + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c' x)) →
      (¬ ∃ (u : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u u),
        p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c' p = 3) →
      ∃ p : (⊤ : SimpleGraph (Fin n)).Walk ⟨0, hn1⟩ ⟨0, hn1⟩, IsHCycle H c' p ∧ p.length = 4)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  classical
  let z₀ : Fin n := ⟨0, hn1⟩
  let e₀ : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  let e : Fin n ≃ V := (Equiv.swap z₀ (e₀.symm v)).trans e₀
  have he0 : (topGraphHom e.toEmbedding) z₀ = v := by simp [e]
  let c' : TopEdgeLabeling (Fin n) C := TopEdgeLabeling.pullback c e.toEmbedding
  have hK' : ∀ x : Fin n, (kotzigGraph H c' x).IsCompleteMultipartite := fun x ↦ by
    rw [kotzigGraph_isCompleteMultipartite_iff_neighbor]
    exact (isCompleteMultipartite_iff_of_iso (kotzigNeighborPullbackIso hH c e x)).mpr
      ((kotzigGraph_isCompleteMultipartite_iff_neighbor H c (e x)).mp (hK (e x)))
  have hk_ge' : ∀ x : Fin n, n + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c' x) := fun x ↦ by
    rw [completePartiteNumber_kotzigGraph_eq_neighbor,
      completePartiteNumber_eq_of_iso (kotzigNeighborPullbackIso hH c e x),
      ← completePartiteNumber_kotzigGraph_eq_neighbor]
    exact hk_ge (e x)
  have hno4' : ¬ ∃ (u : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c' p = 3 := by
    rintro ⟨u, p, hp, hlen, hcnt⟩
    refine hno4 ⟨(topGraphHom e.toEmbedding) u, p.map (topGraphHom e.toEmbedding),
      hp.map e.injective, ?_, ?_⟩
    · rw [Walk.length_map, hlen]
    · rw [cycleObstructionCount_map_topGraphHom, hcnt]
  obtain ⟨p, hp, hlen⟩ := hfin c' hK' hk_ge' hno4'
  refine ⟨(p.map (topGraphHom e.toEmbedding)).copy he0 he0, ?_, ?_⟩
  · rw [isHCycle_copy, isHCycle_map_topGraphHom]
    exact hp
  · rw [Walk.length_copy, Walk.length_map, hlen]

/-- Deleting any vertex `z ≠ v` drops `completePartiteNumber` at every surviving vertex by at most
`1`. -/
private lemma completePartiteNumber_le_pullback_subtype_ne_add_one [Finite V] {H : Digraph C}
    (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (z : V) (x : {u : V // u ≠ z}) :
    completePartiteNumber (kotzigGraph H c x.1) ≤
      completePartiteNumber
        (kotzigGraph H (TopEdgeLabeling.pullback c (Embedding.subtype (· ≠ z))) x) + 1 := by
  classical
  rw [completePartiteNumber_kotzigGraph_eq_neighbor, completePartiteNumber_kotzigGraph_eq_neighbor]
  let f : {u : V // u ≠ z} ↪ V := Embedding.subtype (· ≠ z)
  let Γ := kotzigNeighborGraph H c x.1
  let Γ' := kotzigNeighborGraph H (TopEdgeLabeling.pullback c f) x
  have hΓ_mp : Γ.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c x.1).mp (hK x.1)
  let emb := kotzigNeighborPullbackEmbedding hH c f x
  let zN : (⊤ : SimpleGraph V).neighborSet x.1 := ⟨z, x.2⟩
  let P₀ : Set ((⊤ : SimpleGraph V).neighborSet x.1) := {y | ¬ Γ.Adj zN y}
  let Ψ : completePartiteParts Γ' → Set ((⊤ : SimpleGraph V).neighborSet x.1) :=
    fun S ↦ {y | ¬ Γ.Adj (emb (mem_completePartiteParts_iff.mp S.2).choose) y}
  have hsub : completePartiteParts Γ ⊆ insert P₀ (Ψ '' Set.univ) := by
    rintro P ⟨w, rfl⟩
    by_cases hwz : w.1 = z
    · exact .inl (show ({y | ¬ Γ.Adj w y} : Set _) = P₀ by rw [show w = zN from Subtype.ext hwz])
    · right
      let w' : (⊤ : SimpleGraph {u : V // u ≠ z}).neighborSet x :=
        ⟨⟨w.1, hwz⟩, fun h ↦ w.2 (congrArg Subtype.val h)⟩
      have hemb_w' : emb w' = w := Subtype.ext rfl
      let hmem : ({u' | ¬ Γ'.Adj w' u'} : Set _) ∈ completePartiteParts Γ' := ⟨w', rfl⟩
      let hex := mem_completePartiteParts_iff.mp hmem
      refine ⟨⟨{u' | ¬ Γ'.Adj w' u'}, hmem⟩, Set.mem_univ _, ?_⟩
      have hw'_in : w' ∈ ({u' | ¬ Γ'.Adj hex.choose u'} : Set _) :=
        hex.choose_spec ▸ Γ'.loopless.irrefl w'
      have hnot_adj : ¬ Γ.Adj (emb hex.choose) w := by
        change ¬ (kotzigNeighborGraph H c (f x)).Adj (emb hex.choose) w
        rw [← hemb_w', emb.map_rel_iff]
        exact hw'_in
      ext y
      exact ⟨fun h1 ↦ hΓ_mp.trans w (emb hex.choose) y (fun h ↦ hnot_adj h.symm) h1,
        fun h2 ↦ hΓ_mp.trans (emb hex.choose) w y hnot_adj h2⟩
  calc completePartiteNumber Γ = (completePartiteParts Γ).ncard := completePartiteNumber_def Γ
    _ ≤ (insert P₀ (Ψ '' Set.univ)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Ψ '' Set.univ).ncard + 1 := Set.ncard_insert_le P₀ _
    _ ≤ (Set.univ : Set (completePartiteParts Γ')).ncard + 1 :=
      Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1
    _ = completePartiteNumber Γ' + 1 := by
      rw [Set.ncard_univ, completePartiteNumber_def, Nat.card_coe_set_eq]

/-- Vertex-deletion reduction from even order `2 * m` to odd order `2 * m - 1` (`m ≥ 3`), handling
both `n = 6 → 5` and `n = 8 → 7`. -/
private lemma exists_isHCycle_length_four_of_even_step [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) (c : TopEdgeLabeling V C) {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (hprev : ∀ {W : Type u} [Fintype W] (c' : TopEdgeLabeling W C),
      Fintype.card W = 2 * m - 1 →
      (∀ x : W, (kotzigGraph H c' x).IsCompleteMultipartite) →
      (∀ x : W, Fintype.card W + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c' x)) →
      (¬ ∃ (u : W) (p : (⊤ : SimpleGraph W).Walk u u),
        p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c' p = 3) →
      ∀ v' : W, ∃ p : (⊤ : SimpleGraph W).Walk v' v', IsHCycle H c' p ∧ p.length = 4)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  classical
  have hcard_er : #(Finset.univ.erase v) = 2 * m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < #(Finset.univ.erase v))
  have hvz : v ≠ z := (Finset.mem_erase.mp hz).1.symm
  let V' : Type u := {u : V // u ≠ z}
  let f : V' ↪ V := Embedding.subtype (· ≠ z)
  let c' : TopEdgeLabeling V' C := TopEdgeLabeling.pullback c f
  have hcard' : Fintype.card V' = 2 * m - 1 := by
    have heqv : V' ≃ ↑(Finset.univ.erase z) :=
      { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, hcard]
  have hK' : ∀ x : V', (kotzigGraph H c' x).IsCompleteMultipartite := fun x ↦ by
    rw [kotzigGraph_isCompleteMultipartite_iff_neighbor]
    exact ((kotzigGraph_isCompleteMultipartite_iff_neighbor H c x.1).mp (hK x.1)).comap
      (kotzigNeighborPullbackEmbedding hH c f x)
  have hk_ge' : ∀ x : V', Fintype.card V' + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c' x) :=
    fun x ↦ by
      have h1 := hk_ge x.1
      have h2 := completePartiteNumber_le_pullback_subtype_ne_add_one hH c hK z x
      rw [hcard] at h1
      rw [hcard']
      dsimp only [c', f]
      omega
  have hno4' : ¬ ∃ (u : V') (p : (⊤ : SimpleGraph V').Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c' p = 3 := by
    rintro ⟨u, p, hp, hlen, hcnt⟩
    refine hno4 ⟨(topGraphHom f) u, p.map (topGraphHom f), hp.map f.injective, ?_, ?_⟩
    · rw [Walk.length_map, hlen]
    · rw [cycleObstructionCount_map_topGraphHom, hcnt]
  obtain ⟨p, hp, hlen⟩ := hprev c' hcard' hK' hk_ge' hno4' (⟨v, hvz⟩ : V')
  exact ⟨p.map (topGraphHom f), (isHCycle_map_topGraphHom H c f p).mpr hp,
    (Walk.length_map _ p).trans hlen⟩

end PullbackAndDeletion

/-! ### Base Cases $n = 4$ and $n = 5$ -/

section CasesFourAndFive

private lemma isIndepSet_pair_of_samePart {α : Type*} {Γ : SimpleGraph α} {u₁ u₂ : α}
    (hs : SamePart Γ u₁ u₂) : Γ.IsIndepSet ({u₁, u₂} : Set α) := by
  intro x hx y hy hne hadj
  rw [samePart_iff] at hs
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · exact hs hadj
  · exact hs hadj.symm
  · exact hne rfl

/-- Case `n = 4` on `Fin 4`: `k_x ≥ 3 = deg(x)` makes every two incident edges at `x` lie in
distinct parts, so `(0, 1, 2, 3, 0)` is an `H`-cycle of length `4`. -/
private lemma exists_isHCycle_length_four_fin4 {C : Type*} {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling (Fin 4) C)
    (hK : ∀ x : Fin 4, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : Fin 4, 4 + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x)) :
    ∃ p : (⊤ : SimpleGraph (Fin 4)).Walk 0 0, IsHCycle H c p ∧ p.length = 4 := by
  have hno_obs : ∀ {a x b : Fin 4} (hax : a ≠ x) (hxb : x ≠ b) (hab : a ≠ b),
      ¬ IsTwoStepObstruction H c (G := ⊤) hax hxb := by
    intro a x b hax hxb hab hobs
    let Γx := kotzigNeighborGraph H c x
    have hΓx_mp : Γx.IsCompleteMultipartite :=
      (kotzigGraph_isCompleteMultipartite_iff_neighbor H c x).mp (hK x)
    have hsp : SamePart Γx ⟨a, hax.symm⟩ ⟨b, hxb⟩ :=
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hax hxb.symm hab).mpr hobs
    let u₁ : (⊤ : SimpleGraph (Fin 4)).neighborSet x := ⟨a, hax.symm⟩
    let u₂ : (⊤ : SimpleGraph (Fin 4)).neighborSet x := ⟨b, hxb⟩
    have hne : u₁ ≠ u₂ := fun h ↦ hab (Subtype.ext_iff.mp h)
    have hcard_I : ({u₁, u₂} : Set _).ncard = 2 := Set.ncard_pair hne
    have hle := completePartiteNumber_le_card_sub_add_one hΓx_mp (isIndepSet_pair_of_samePart hsp)
      ⟨u₁, Set.mem_insert _ _⟩
    have hcard_N := card_top_neighborSet x
    have hk := hk_ge x
    rw [completePartiteNumber_kotzigGraph_eq_neighbor] at hk
    rw [hcard_N, Fintype.card_fin, hcard_I] at hle
    dsimp only [Γx] at hle
    omega
  let p := walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 2) (w := 3)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨p, ?_, rfl⟩
  rw [← cycleObstructionCount_eq_zero_iff_isHCycle
    (walk4_isCycle _ _ _ _ (by decide) (by decide))]
  classical
  rw [cycleObstructionCount_walk4]
  have h0 := hno_obs (a := 3) (x := 0) (b := 1) (by decide) (by decide) (by decide)
  have h1 := hno_obs (a := 0) (x := 1) (b := 2) (by decide) (by decide) (by decide)
  have h2 := hno_obs (a := 1) (x := 2) (b := 3) (by decide) (by decide) (by decide)
  have h3 := hno_obs (a := 2) (x := 3) (b := 0) (by decide) (by decide) (by decide)
  simp [h0, h1, h2, h3]

/-- At any vertex `x : Fin 5` with `k_x ≥ 3`, at most one unordered pair of distinct neighbors of
`x` can lie in the same part of `kotzigNeighborGraph H c x`. -/
private lemma eq_or_swap_of_two_samePart_fin5 {C : Type*} {H : Digraph C}
    {c : TopEdgeLabeling (Fin 5) C}
    (hK : ∀ x : Fin 5, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : Fin 5, 5 + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (x : Fin 5) {u₁ u₂ w₁ w₂ : (⊤ : SimpleGraph (Fin 5)).neighborSet x}
    (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
    (hsu : SamePart (kotzigNeighborGraph H c x) u₁ u₂)
    (hsw : SamePart (kotzigNeighborGraph H c x) w₁ w₂) :
    (u₁ = w₁ ∧ u₂ = w₂) ∨ (u₁ = w₂ ∧ u₂ = w₁) := by
  by_contra hne_pair
  let Nx := (⊤ : SimpleGraph (Fin 5)).neighborSet x
  let Γx := kotzigNeighborGraph H c x
  have hΓx_mp : Γx.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c x).mp (hK x)
  have hk3 : 3 ≤ completePartiteNumber Γx := by
    have h := hk_ge x
    rw [completePartiteNumber_kotzigGraph_eq_neighbor] at h
    dsimp only [Γx]
    omega
  have hcard_N : Fintype.card Nx = 4 := by
    rw [card_top_neighborSet x, Fintype.card_fin]
  by_cases hcross : SamePart Γx u₁ w₁
  · have hex_z : ∃ z : Nx, z ≠ u₁ ∧ z ≠ u₂ ∧ SamePart Γx u₁ z := by
      by_cases hw1 : w₁ = u₁ ∨ w₁ = u₂
      · refine ⟨w₂, ?_, ?_, hcross.trans hΓx_mp hsw⟩
        · intro h
          rcases hw1 with hw1 | hw1
          · exact hw (hw1.trans h.symm)
          · exact hne_pair (.inr ⟨h.symm, hw1.symm⟩)
        · intro h
          rcases hw1 with hw1 | hw1
          · exact hne_pair (.inl ⟨hw1.symm, h.symm⟩)
          · exact hw (hw1.trans h.symm)
      · push Not at hw1
        exact ⟨w₁, hw1.1, hw1.2, hcross⟩
    obtain ⟨z, hzu₁, hzu₂, hsz⟩ := hex_z
    let I : Set Nx := {u₁, u₂, z}
    have hI_indep : Γx.IsIndepSet I := by
      intro a ha b hb _ hadj
      have hsa : SamePart Γx u₁ a := by
        rcases ha with ha | ha | ha <;> rw [ha]
        exacts [samePart_refl Γx u₁, hsu, hsz]
      have hsb : SamePart Γx u₁ b := by
        rcases hb with hb | hb | hb <;> rw [hb]
        exacts [samePart_refl Γx u₁, hsu, hsz]
      exact (hsa.symm.trans hΓx_mp hsb) hadj
    have hI_card : I.ncard = 3 := by
      change (insert u₁ ({u₂, z} : Set Nx)).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp [hu, hzu₁.symm]), Set.ncard_pair hzu₂.symm]
    have hle := completePartiteNumber_le_card_sub_add_one hΓx_mp hI_indep ⟨u₁, Set.mem_insert _ _⟩
    rw [hcard_N, hI_card] at hle
    omega
  · have hdisj : u₁ ≠ w₁ ∧ u₁ ≠ w₂ ∧ u₂ ≠ w₁ ∧ u₂ ≠ w₂ := by
      refine ⟨fun h ↦ hcross (h ▸ samePart_refl Γx u₁),
        fun h ↦ hcross (h ▸ hsw.symm),
        fun h ↦ hcross (h ▸ hsu),
        fun h ↦ hcross (hsu.trans hΓx_mp (h ▸ hsw.symm))⟩
    let S_fin : Finset Nx := {u₁, u₂, w₁, w₂}
    have hS_card : #S_fin = 4 := by
      rcases hdisj with ⟨h1, h2, h3, h4⟩
      simp [S_fin, hu, hw, h1, h2, h3, h4]
    have hS_univ : S_fin = Finset.univ := Finset.eq_univ_of_card S_fin (hS_card.trans hcard_N.symm)
    let P₁ : Set Nx := {y | ¬ Γx.Adj u₁ y}
    let P₂ : Set Nx := {y | ¬ Γx.Adj w₁ y}
    have hsub : completePartiteParts Γx ⊆ {P₁, P₂} := by
      rintro P ⟨y, rfl⟩
      have hy_mem : y ∈ S_fin := hS_univ.symm ▸ Finset.mem_univ y
      have hsp_or : SamePart Γx u₁ y ∨ SamePart Γx w₁ y := by
        simp only [S_fin, Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with hy | hy | hy | hy <;> rw [hy]
        exacts [.inl (samePart_refl Γx u₁), .inl hsu, .inr (samePart_refl Γx w₁), .inr hsw]
      rcases hsp_or with h1 | h2
      · left
        exact Set.ext fun z ↦
          ⟨fun hyz ↦ hΓx_mp.trans u₁ y z h1 hyz, fun hu₁z ↦ hΓx_mp.trans y u₁ z h1.symm hu₁z⟩
      · right
        exact Set.ext fun z ↦
          ⟨fun hyz ↦ hΓx_mp.trans w₁ y z h2 hyz, fun hw₁z ↦ hΓx_mp.trans y w₁ z h2.symm hw₁z⟩
    have hle : completePartiteNumber Γx ≤ 2 :=
      calc completePartiteNumber Γx = (completePartiteParts Γx).ncard := completePartiteNumber_def _
        _ ≤ ({P₁, P₂} : Set (Set Nx)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 := (Set.ncard_insert_le P₁ {P₂}).trans (by rw [Set.ncard_singleton])
    omega

private def fin5CycleTriples : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun t ↦
    0 ≠ t.1 ∧ 0 ≠ t.2.1 ∧ 0 ≠ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private lemma card_fin5CycleTriples : #fin5CycleTriples = 24 := by decide

private def fin5ConsecTriples (p q r : Fin 5) : Finset (Fin 5 × Fin 5 × Fin 5) :=
  fin5CycleTriples.filter fun t ↦
    (p = 0 ∧ ((t.2.2 = q ∧ t.1 = r) ∨ (t.2.2 = r ∧ t.1 = q))) ∨
    (p = t.1 ∧ ((0 = q ∧ t.2.1 = r) ∨ (0 = r ∧ t.2.1 = q))) ∨
    (p = t.2.1 ∧ ((t.1 = q ∧ t.2.2 = r) ∨ (t.1 = r ∧ t.2.2 = q))) ∨
    (p = t.2.2 ∧ ((t.2.1 = q ∧ 0 = r) ∨ (t.2.1 = r ∧ 0 = q)))

private lemma card_fin5ConsecTriples_le_four (p q r : Fin 5) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : #(fin5ConsecTriples p q r) ≤ 4 := by
  revert p q r
  decide

/-- Case `n = 5` on `Fin 5`: of the `24` oriented `4`-cycles `(0, a, b, d, 0)` through `0`, each of
the `5` vertices of `Fin 5` obstructs at most `4` oriented `4`-cycles (`5 * 4 = 20 < 24`). -/
private lemma exists_isHCycle_length_four_fin5 {C : Type*} {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling (Fin 5) C)
    (hK : ∀ x : Fin 5, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : Fin 5, 5 + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x)) :
    ∃ p : (⊤ : SimpleGraph (Fin 5)).Walk 0 0, IsHCycle H c p ∧ p.length = 4 := by
  classical
  let BadAt : Fin 5 → Finset (Fin 5 × Fin 5 × Fin 5) := fun p ↦
    fin5CycleTriples.filter fun t ↦
      ∃ (q r : Fin 5) (hpq : p ≠ q) (hpr : p ≠ r), q ≠ r ∧
        SamePart (kotzigNeighborGraph H c p) ⟨q, hpq⟩ ⟨r, hpr⟩ ∧
        t ∈ fin5ConsecTriples p q r
  have hBadAt_le : ∀ p : Fin 5, #(BadAt p) ≤ 4 := fun p ↦ by
    by_cases hne : (BadAt p).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨_, q₀, r₀, hpq₀, hpr₀, hqr₀, hs₀, -⟩ := Finset.mem_filter.mp ht₀
      have hsub : BadAt p ⊆ fin5ConsecTriples p q₀ r₀ := by
        intro t ht
        obtain ⟨ht_mem, q, r, hpq, hpr, hqr, hs, hcon⟩ := Finset.mem_filter.mp ht
        have hu₀ : (⟨q₀, hpq₀⟩ : (⊤ : SimpleGraph (Fin 5)).neighborSet p) ≠ ⟨r₀, hpr₀⟩ :=
          fun h ↦ hqr₀ (Subtype.ext_iff.mp h)
        have hu : (⟨q, hpq⟩ : (⊤ : SimpleGraph (Fin 5)).neighborSet p) ≠ ⟨r, hpr⟩ :=
          fun h ↦ hqr (Subtype.ext_iff.mp h)
        have heq := eq_or_swap_of_two_samePart_fin5 hK hk_ge p hu₀ hu hs₀ hs
        rcases heq with ⟨hq, hr⟩ | ⟨hq, hr⟩
        · have hq' : q₀ = q := Subtype.ext_iff.mp hq
          have hr' : r₀ = r := Subtype.ext_iff.mp hr
          subst hq' hr'
          exact hcon
        · have hq' : q₀ = r := Subtype.ext_iff.mp hq
          have hr' : r₀ = q := Subtype.ext_iff.mp hr
          subst hq' hr'
          simp only [fin5ConsecTriples, Finset.mem_filter] at hcon ⊢
          refine ⟨ht_mem, ?_⟩
          rcases hcon.2 with ⟨hp, h1⟩ | ⟨hp, h1⟩ | ⟨hp, h1⟩ | ⟨hp, h1⟩
          · exact .inl ⟨hp, h1.symm⟩
          · exact .inr (.inl ⟨hp, h1.symm⟩)
          · exact .inr (.inr (.inl ⟨hp, h1.symm⟩))
          · exact .inr (.inr (.inr ⟨hp, h1.symm⟩))
      exact (Finset.card_le_card hsub).trans (card_fin5ConsecTriples_le_four p q₀ r₀ hpq₀ hpr₀ hqr₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hbiUnion_lt : #(Finset.univ.biUnion BadAt) < #fin5CycleTriples := by
    calc #(Finset.univ.biUnion BadAt) ≤ ∑ p : Fin 5, #(BadAt p) := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin 5, 4 := Finset.sum_le_sum fun p _ ↦ hBadAt_le p
      _ = 20 := by simp
      _ < 24 := by omega
      _ = #fin5CycleTriples := card_fin5CycleTriples.symm
  obtain ⟨t, ht_mem, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbiUnion_lt
  rcases t with ⟨a, b, d⟩
  have ht_props := (Finset.mem_filter.mp ht_mem).2
  rcases ht_props with ⟨h0a, h0b, h0d, hab, had, hbd⟩
  let W := walk4 (G := ⊤) h0a hab hbd h0d.symm
  refine ⟨W, ?_, rfl⟩
  rw [← cycleObstructionCount_eq_zero_iff_isHCycle (walk4_isCycle h0a hab hbd h0d.symm h0b had)]
  rw [cycleObstructionCount_walk4]
  have hnot_bad : ∀ p : Fin 5, (a, b, d) ∉ BadAt p :=
    fun p hp ↦ ht_not_bad (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hp⟩)
  have h0 : ¬ IsTwoStepObstruction H c (G := ⊤) h0d.symm h0a := fun hobs ↦
    hnot_bad 0 <| Finset.mem_filter.mpr ⟨ht_mem, d, a, h0d, h0a, had.symm,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c h0d.symm h0a.symm had.symm).mpr hobs,
      Finset.mem_filter.mpr ⟨ht_mem, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩⟩
  have h1 : ¬ IsTwoStepObstruction H c (G := ⊤) h0a hab := fun hobs ↦
    hnot_bad a <| Finset.mem_filter.mpr ⟨ht_mem, 0, b, h0a.symm, hab, h0b,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c h0a hab.symm h0b).mpr hobs,
      Finset.mem_filter.mpr ⟨ht_mem, .inr (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)⟩⟩
  have h2 : ¬ IsTwoStepObstruction H c (G := ⊤) hab hbd := fun hobs ↦
    hnot_bad b <| Finset.mem_filter.mpr ⟨ht_mem, a, d, hab.symm, hbd, had,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hab hbd.symm had).mpr hobs,
      Finset.mem_filter.mpr ⟨ht_mem, .inr (.inr (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))⟩⟩
  have h3 : ¬ IsTwoStepObstruction H c (G := ⊤) hbd h0d.symm := fun hobs ↦
    hnot_bad d <| Finset.mem_filter.mpr ⟨ht_mem, b, 0, hbd.symm, h0d.symm, h0b.symm,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hbd h0d h0b.symm).mpr hobs,
      Finset.mem_filter.mpr ⟨ht_mem, .inr (.inr (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩))⟩⟩
  simp [h0, h1, h2, h3]

end CasesFourAndFive

/-! ### Case $n = 7$ -/

section CaseSeven

/-- Proof-irrelevant wrapper stating that `y` and `z` are neighbors of `x` in `(⊤ : SimpleGraph V)`
belonging to the same non-adjacency part of `kotzigNeighborGraph H c x`. -/
private def SameAt {V C : Type*} (H : Digraph C) (c : TopEdgeLabeling V C) (x y z : V) : Prop :=
  ∃ (hxy : x ≠ y) (hxz : x ≠ z), SamePart (kotzigNeighborGraph H c x) ⟨y, hxy⟩ ⟨z, hxz⟩

private lemma sameAt_self {V C : Type*} {H : Digraph C} {c : TopEdgeLabeling V C} {x y : V}
    (hxy : x ≠ y) : SameAt H c x y y :=
  ⟨hxy, hxy, samePart_refl _ (⟨y, hxy⟩ : (⊤ : SimpleGraph V).neighborSet x)⟩

private lemma SameAt.symm {V C : Type*} {H : Digraph C} {c : TopEdgeLabeling V C} {x y z : V}
    (h : SameAt H c x y z) : SameAt H c x z y := by
  rcases h with ⟨hxy, hxz, hs⟩
  exact ⟨hxz, hxy, hs.symm⟩

private lemma SameAt.trans {V C : Type*} {H : Digraph C} {c : TopEdgeLabeling V C} {x a b d : V}
    (hK : (kotzigGraph H c x).IsCompleteMultipartite)
    (hab : SameAt H c x a b) (hbd : SameAt H c x b d) : SameAt H c x a d := by
  rcases hab with ⟨hxa, _, hs1⟩
  rcases hbd with ⟨_, hxd, hs2⟩
  exact ⟨hxa, hxd, hs1.trans ((kotzigGraph_isCompleteMultipartite_iff_neighbor H c x).mp hK) hs2⟩

private lemma ne_of_not_sameAt {V C : Type*} {H : Digraph C} {c : TopEdgeLabeling V C}
    {x a b : V} (hxa : x ≠ a) (hnot : ¬ SameAt H c x a b) : a ≠ b :=
  fun h ↦ hnot (h ▸ sameAt_self hxa)

/-- Any `4`-cycle `(a, b, d, e, a)` containing `v` whose four corners all cross distinct local parts
yields a length-`4` `H`-cycle at `v`, contradicting `hno_cyc`. -/
private lemma false_of_four_unobstructed {V C : Type*} {H : Digraph C} (hH : H.IsSymmetric)
    {c : TopEdgeLabeling V C} {v : V}
    (hno_cyc : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    {a b d e : V} (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hv : v = a ∨ v = b ∨ v = d ∨ v = e)
    (ha : ¬ SameAt H c a e b) (hb : ¬ SameAt H c b a d)
    (hd : ¬ SameAt H c d b e) (he : ¬ SameAt H c e d a) : False := by
  classical
  have hea : e ≠ a := hae.symm
  let W := walk4 (G := ⊤) hab hbd hde hea
  have hcyc : W.IsCycle := walk4_isCycle hab hbd hde hea had hbe
  have h0 : ¬ IsTwoStepObstruction H c (G := ⊤) hea hab := fun hobs ↦
    ha ⟨hae, hab, (samePart_kotzigNeighborGraph_iff_obstruction hH c hea hab.symm
      hbe.symm).mpr hobs⟩
  have h1 : ¬ IsTwoStepObstruction H c (G := ⊤) hab hbd := fun hobs ↦
    hb ⟨hab.symm, hbd,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hab hbd.symm had).mpr hobs⟩
  have h2 : ¬ IsTwoStepObstruction H c (G := ⊤) hbd hde := fun hobs ↦
    hd ⟨hbd.symm, hde,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hbd hde.symm hbe).mpr hobs⟩
  have h3 : ¬ IsTwoStepObstruction H c (G := ⊤) hde hea := fun hobs ↦
    he ⟨hde.symm, hea,
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hde hae had.symm).mpr hobs⟩
  have hHCyc : IsHCycle H c W := by
    rw [← cycleObstructionCount_eq_zero_iff_isHCycle hcyc, cycleObstructionCount_walk4]
    simp [h0, h1, h2, h3]
  have hv_mem : v ∈ W.support := by
    rw [walk4_support]
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  exact hno_cyc ((exists_walk_self_isHCycle_iff_exists_mem_support H c v 4).mpr
    ⟨a, W, hHCyc, rfl, hv_mem⟩)

/-- When `Fintype.card V = 7` and `4 ≤ completePartiteNumber (kotzigGraph H c a)`, no `4` distinct
neighbors of `a` can belong to the same part at `a` (since `6 - 4 + 1 = 3 < 4`). -/
private lemma not_four_sameAt_of_card_seven {V C : Type*} [Fintype V] {H : Digraph C}
    {c : TopEdgeLabeling V C} (hn : Fintype.card V = 7)
    (hK : ∀ a : V, (kotzigGraph H c a).IsCompleteMultipartite)
    (hk : ∀ a : V, 4 ≤ completePartiteNumber (kotzigGraph H c a))
    {a b₁ b₂ b₃ b₄ : V} (hb₁ : a ≠ b₁) (hb₂ : a ≠ b₂) (hb₃ : a ≠ b₃) (hb₄ : a ≠ b₄)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h14 : b₁ ≠ b₄)
    (h23 : b₂ ≠ b₃) (h24 : b₂ ≠ b₄) (h34 : b₃ ≠ b₄)
    (hs2 : SameAt H c a b₁ b₂) (hs3 : SameAt H c a b₁ b₃) (hs4 : SameAt H c a b₁ b₄) :
    False := by
  classical
  let Na := (⊤ : SimpleGraph V).neighborSet a
  let Γa := kotzigNeighborGraph H c a
  have hΓa_mp : Γa.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c a).mp (hK a)
  let u₁ : Na := ⟨b₁, hb₁⟩
  let u₂ : Na := ⟨b₂, hb₂⟩
  let u₃ : Na := ⟨b₃, hb₃⟩
  let u₄ : Na := ⟨b₄, hb₄⟩
  rcases hs2 with ⟨_, _, hsp2⟩
  rcases hs3 with ⟨_, _, hsp3⟩
  rcases hs4 with ⟨_, _, hsp4⟩
  let I : Set Na := {u₁, u₂, u₃, u₄}
  have hI_indep : Γa.IsIndepSet I := by
    intro w₁ hw₁ w₂ hw₂ _ hadj
    have hsw₁ : SamePart Γa u₁ w₁ := by
      rcases hw₁ with hw₁ | hw₁ | hw₁ | hw₁ <;> rw [hw₁]
      exacts [samePart_refl Γa u₁, hsp2, hsp3, hsp4]
    have hsw₂ : SamePart Γa u₁ w₂ := by
      rcases hw₂ with hw₂ | hw₂ | hw₂ | hw₂ <;> rw [hw₂]
      exacts [samePart_refl Γa u₁, hsp2, hsp3, hsp4]
    exact (hsw₁.symm.trans hΓa_mp hsw₂) hadj
  have hne12 : u₁ ≠ u₂ := fun h ↦ h12 (Subtype.ext_iff.mp h)
  have hne13 : u₁ ≠ u₃ := fun h ↦ h13 (Subtype.ext_iff.mp h)
  have hne14 : u₁ ≠ u₄ := fun h ↦ h14 (Subtype.ext_iff.mp h)
  have hne23 : u₂ ≠ u₃ := fun h ↦ h23 (Subtype.ext_iff.mp h)
  have hne24 : u₂ ≠ u₄ := fun h ↦ h24 (Subtype.ext_iff.mp h)
  have hne34 : u₃ ≠ u₄ := fun h ↦ h34 (Subtype.ext_iff.mp h)
  have hI_card : I.ncard = 4 := by
    change (insert u₁ (insert u₂ ({u₃, u₄} : Set Na))).ncard = 4
    rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Set.ncard_insert_of_notMem (by simp [hne23, hne24]), Set.ncard_pair hne34]
  have hle := completePartiteNumber_le_card_sub_add_one hΓa_mp hI_indep ⟨u₁, Set.mem_insert _ _⟩
  have hcard_N := card_top_neighborSet a
  have hka := hk a
  rw [completePartiteNumber_kotzigGraph_eq_neighbor] at hka
  rw [hcard_N, hn, hI_card] at hle
  dsimp only [Γa] at hle
  omega

/-- Since `4 ≤ completePartiteNumber (kotzigGraph H c t)`, removing the at most `2` parts of `b₁`
and `b₂` leaves at least `2` distinct parts, providing two neighbors `u₁, u₂` of `t` in distinct
parts at `t` and outside the parts of `b₁` and `b₂`. -/
private lemma exists_pair_diff_parts_avoiding_two {V C : Type*} [Finite V] {H : Digraph C}
    {c : TopEdgeLabeling V C}
    (hK : ∀ a : V, (kotzigGraph H c a).IsCompleteMultipartite)
    (hk : ∀ a : V, 4 ≤ completePartiteNumber (kotzigGraph H c a))
    {t b₁ b₂ : V} (htb₁ : t ≠ b₁) (htb₂ : t ≠ b₂) :
    ∃ u₁ u₂ : V, t ≠ u₁ ∧ t ≠ u₂ ∧ u₁ ≠ u₂ ∧
      ¬ SameAt H c t b₁ u₁ ∧ ¬ SameAt H c t b₂ u₁ ∧
      ¬ SameAt H c t b₁ u₂ ∧ ¬ SameAt H c t b₂ u₂ ∧
      ¬ SameAt H c t u₁ u₂ := by
  let Nt := (⊤ : SimpleGraph V).neighborSet t
  let Γt := kotzigNeighborGraph H c t
  have hΓt_mp : Γt.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c t).mp (hK t)
  let P₁ : Set Nt := {z | ¬ Γt.Adj ⟨b₁, htb₁⟩ z}
  let P₂ : Set Nt := {z | ¬ Γt.Adj ⟨b₂, htb₂⟩ z}
  let Rem : Set (Set Nt) := completePartiteParts Γt \ {P₁, P₂}
  have hkt : 4 ≤ (completePartiteParts Γt).ncard := by
    have h := hk t
    rwa [completePartiteNumber_kotzigGraph_eq_neighbor, completePartiteNumber_def] at h
  have hcov : completePartiteParts Γt ⊆ Rem ∪ {P₁, P₂} := Set.subset_sdiff_union _ _
  have hle_sum : (completePartiteParts Γt).ncard ≤ Rem.ncard + ({P₁, P₂} : Set (Set Nt)).ncard :=
    (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hP12_le : ({P₁, P₂} : Set (Set Nt)).ncard ≤ 2 :=
    (Set.ncard_insert_le P₁ {P₂}).trans (by rw [Set.ncard_singleton])
  have hRem_gt : 1 < Rem.ncard := by omega
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ_ne⟩ := (Set.one_lt_ncard_iff (Set.toFinite Rem)).mp hRem_gt
  obtain ⟨⟨w₁, rfl⟩, hQ₁_not⟩ := hQ₁
  obtain ⟨⟨w₂, rfl⟩, hQ₂_not⟩ := hQ₂
  have hnot_sp : ∀ {a w : Nt}, ({z | ¬ Γt.Adj w z} : Set Nt) ≠ {z | ¬ Γt.Adj a z} →
      ¬ SameAt H c t a.1 w.1 := by
    intro a w hne_set ⟨_, _, hsp⟩
    refine hne_set (Set.ext fun z ↦ ?_)
    exact ⟨fun hwz ↦ hΓt_mp.trans a w z hsp hwz, fun haz ↦ hΓt_mp.trans w a z hsp.symm haz⟩
  have hw1_b1 : ¬ SameAt H c t b₁ w₁.1 :=
    hnot_sp (a := ⟨b₁, htb₁⟩) (fun h ↦ hQ₁_not (.inl h))
  have hw1_b2 : ¬ SameAt H c t b₂ w₁.1 :=
    hnot_sp (a := ⟨b₂, htb₂⟩) (fun h ↦ hQ₁_not (.inr h))
  have hw2_b1 : ¬ SameAt H c t b₁ w₂.1 :=
    hnot_sp (a := ⟨b₁, htb₁⟩) (fun h ↦ hQ₂_not (.inl h))
  have hw2_b2 : ¬ SameAt H c t b₂ w₂.1 :=
    hnot_sp (a := ⟨b₂, htb₂⟩) (fun h ↦ hQ₂_not (.inr h))
  have hw12 : ¬ SameAt H c t w₁.1 w₂.1 := hnot_sp (fun h ↦ hQ_ne h.symm)
  exact ⟨w₁.1, w₂.1, w₁.2, w₂.2, ne_of_not_sameAt w₁.2 hw12,
    hw1_b1, hw1_b2, hw2_b1, hw2_b2, hw12⟩

/-- Decomposes a length-`3` `H`-cycle at `v` into `x, y : V` with `v, x, y` pairwise distinct and
all three triangle corners unobstructed. -/
private lemma exists_triangle_unobstructed_of_isHCycle_three {V C : Type*} {H : Digraph C}
    (hH : H.IsSymmetric) {c : TopEdgeLabeling V C} {v : V}
    {p : (⊤ : SimpleGraph V).Walk v v} (hp : IsHCycle H c p) (hlen : p.length = 3) :
    ∃ x y : V, v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
      ¬ SameAt H c v x y ∧ ¬ SameAt H c x v y ∧ ¬ SameAt H c y v x := by
  rcases p with _ | @⟨_, x, _, hvx, p₁⟩
  · cases hlen
  rcases p₁ with _ | @⟨_, y, _, hxy, p₂⟩
  · cases hlen
  rcases p₂ with _ | @⟨_, _, _, hyv, p₃⟩
  · cases hlen
  rcases p₃ with _ | _
  · change IsHCycle H c (walk3 (G := ⊤) hvx hxy hyv) at hp
    have hzero := (cycleObstructionCount_eq_zero_iff_isHCycle (walk3_isCycle hvx hxy hyv)).mpr hp
    classical
    rw [cycleObstructionCount_walk3] at hzero
    have h0 : ¬ IsTwoStepObstruction H c (G := ⊤) hyv hvx := by
      intro h; simp [h] at hzero
    have h1 : ¬ IsTwoStepObstruction H c (G := ⊤) hvx hxy := by
      intro h; simp [h] at hzero
    have h2 : ¬ IsTwoStepObstruction H c (G := ⊤) hxy hyv := by
      intro h; simp [h] at hzero
    refine ⟨x, y, hvx.ne, hyv.ne', hxy.ne, ?_, ?_, ?_⟩
    · rintro ⟨_, _, hs⟩
      exact h0 ((samePart_kotzigNeighborGraph_iff_obstruction hH c hyv hvx.symm
        hxy.ne').mp hs.symm)
    · rintro ⟨_, _, hs⟩
      exact h1 ((samePart_kotzigNeighborGraph_iff_obstruction hH c hvx hxy.symm hyv.ne').mp hs)
    · rintro ⟨_, _, hs⟩
      exact h2 ((samePart_kotzigNeighborGraph_iff_obstruction hH c hxy hyv.symm hvx.ne').mp hs.symm)
  · simp only [Walk.length_cons] at hlen
    omega

/-- Factored Case 1 (`wv` outside the two triangle-edge parts at `v`): assuming `{vw, xw, yw}` lie
in the same part at `w`, `wx` avoids `xv`'s part at `x`, and `wv` avoids both `vx`'s and `vy`'s
parts at `v`, choosing `u` in a fourth part at `v` forces `{wu, vu, xu, yu}` into one part at `u`,
contradicting `4 ≤ k_u`. -/
private lemma case1_contradiction_seven {V C : Type*} [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) {c : TopEdgeLabeling V C} (hn : Fintype.card V = 7)
    (hK : ∀ a : V, (kotzigGraph H c a).IsCompleteMultipartite)
    (hk : ∀ a : V, 4 ≤ completePartiteNumber (kotzigGraph H c a))
    {v : V} (hno_cyc : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    {x y w : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (hvw : v ≠ w) (hxw : x ≠ w) (hyw : y ≠ w)
    (htri_x : ¬ SameAt H c x v y) (htri_y : ¬ SameAt H c y v x)
    (hw_xv : SameAt H c w x v) (hw_xy : SameAt H c w x y)
    (hx_vw : ¬ SameAt H c x v w)
    (hv_xw : ¬ SameAt H c v x w) (hv_yw : ¬ SameAt H c v y w) : False := by
  obtain ⟨u₁, u₂, hvu₁, hvu₂, _, hx_u₁, hy_u₁, hx_u₂, hy_u₂, hu₁u₂⟩ :=
    exists_pair_diff_parts_avoiding_two hK hk hvx hvy
  have hex_u : ∃ u : V, v ≠ u ∧ ¬ SameAt H c v x u ∧ ¬ SameAt H c v y u ∧ ¬ SameAt H c v w u := by
    by_cases hwu₁ : SameAt H c v w u₁
    · refine ⟨u₂, hvu₂, hx_u₂, hy_u₂, fun hwu₂ ↦ hu₁u₂ (hwu₁.symm.trans (hK v) hwu₂)⟩
    · exact ⟨u₁, hvu₁, hx_u₁, hy_u₁, hwu₁⟩
  obtain ⟨u, hvu, hv_xu, hv_yu, hv_wu⟩ := hex_u
  have hxu : x ≠ u := ne_of_not_sameAt hvx hv_xu
  have hyu : y ≠ u := ne_of_not_sameAt hvy hv_yu
  have hwu : w ≠ u := ne_of_not_sameAt hvw hv_wu
  have hw_xu : ¬ SameAt H c w x u := fun hs ↦
    not_four_sameAt_of_card_seven hn hK hk hxw.symm hvw.symm hyw.symm hwu
      hvx.symm hxy hxu hvy hvu hyu hw_xv hw_xy hs
  have hw_vu : ¬ SameAt H c w v u := fun hs ↦ hw_xu (hw_xv.trans (hK w) hs)
  -- First show `SameAt H c u w v` via `(x, v, u, w, x)`.
  have hu_wv : SameAt H c u w v := by
    by_contra hnot
    exact false_of_four_unobstructed hH hno_cyc hvx.symm hxu hxw hvu hvw hwu.symm (.inr (.inl rfl))
      (fun h ↦ hx_vw h.symm) hv_xu (fun h ↦ hnot h.symm) (fun h ↦ hw_xu h.symm)
  -- Next show `SameAt H c u w x` via `(w, v, x, u, w)` or `(v, y, x, u, v)`.
  have hu_wx : SameAt H c u w x := by
    by_contra hnot
    have hu_vx : ¬ SameAt H c u v x := fun hs ↦ hnot (hu_wv.trans (hK u) hs)
    by_cases hxyu : SameAt H c x y u
    · have hx_vu : ¬ SameAt H c x v u := fun hs ↦ htri_x (hs.trans (hK x) hxyu.symm)
      exact false_of_four_unobstructed hH hno_cyc hvw.symm hxw.symm hwu hvx hvu hxu
        (.inr (.inl rfl)) (fun h ↦ hw_vu h.symm) (fun h ↦ hv_xw h.symm) hx_vu
        (fun h ↦ hnot h.symm)
    · exact false_of_four_unobstructed hH hno_cyc hvy hvx hvu hxy.symm hyu hxu (.inl rfl)
        (fun h ↦ hv_yu h.symm) htri_y hxyu (fun h ↦ hu_vx h.symm)
  -- Next show `SameAt H c u w y` via `(w, v, y, u, w)` or `(v, x, y, u, v)`.
  have hu_wy : SameAt H c u w y := by
    by_contra hnot
    have hu_vy : ¬ SameAt H c u v y := fun hs ↦ hnot (hu_wv.trans (hK u) hs)
    by_cases hyxu : SameAt H c y x u
    · have hy_vu : ¬ SameAt H c y v u := fun hs ↦ htri_y (hs.trans (hK y) hyxu.symm)
      exact false_of_four_unobstructed hH hno_cyc hvw.symm hyw.symm hwu hvy hvu hyu
        (.inr (.inl rfl)) (fun h ↦ hw_vu h.symm) (fun h ↦ hv_yw h.symm) hy_vu
        (fun h ↦ hnot h.symm)
    · exact false_of_four_unobstructed hH hno_cyc hvx hvy hvu hxy hxu hyu (.inl rfl)
        (fun h ↦ hv_xu h.symm) htri_x hyxu (fun h ↦ hu_vy h.symm)
  exact not_four_sameAt_of_card_seven hn hK hk hwu.symm hvu.symm hxu.symm hyu.symm
    hvw.symm hxw.symm hyw.symm hvx hvy hxy hu_wv hu_wx hu_wy

/-- Factored Case 2 (`wv` in `vx`'s part at `v`, symmetric in `x ↔ y`): choosing `u, s` in two
remaining parts at `v` forces `{wu, vu, yu}` into one part at `u`, `{ws, vs, ys}` into one part at
`s`, and `us` into one of those two parts, contradicting `4 ≤ k_u` or `4 ≤ k_s`. -/
private lemma case2_contradiction_seven {V C : Type*} [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) {c : TopEdgeLabeling V C} (hn : Fintype.card V = 7)
    (hK : ∀ a : V, (kotzigGraph H c a).IsCompleteMultipartite)
    (hk : ∀ a : V, 4 ≤ completePartiteNumber (kotzigGraph H c a))
    {v : V} (hno_cyc : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    {x y w : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (hvw : v ≠ w) (hxw : x ≠ w) (hyw : y ≠ w)
    (htri_v : ¬ SameAt H c v x y) (htri_x : ¬ SameAt H c x v y) (htri_y : ¬ SameAt H c y v x)
    (hw_xv : SameAt H c w x v) (hw_xy : SameAt H c w x y)
    (hy_vw : ¬ SameAt H c y v w)
    (hv_xw : SameAt H c v x w) : False := by
  have hv_yw : ¬ SameAt H c v y w := fun hs ↦ htri_v (hv_xw.trans (hK v) hs.symm)
  obtain ⟨u, s, hvu, hvs, hus, hv_xu, hv_yu, hv_xs, hv_ys, _⟩ :=
    exists_pair_diff_parts_avoiding_two hK hk hvx hvy
  -- Unified proof of Claims 3 and 4 for any `z` (`z = u` or `z = s`) avoiding `vx`'s and `vy`'s
  -- parts at `v`.
  have hclaim34 : ∀ {z : V} (hvz : v ≠ z) (hv_xz : ¬ SameAt H c v x z)
      (hv_yz : ¬ SameAt H c v y z),
      w ≠ z ∧ y ≠ z ∧ ¬ SameAt H c v w z ∧ ¬ SameAt H c w v z ∧
        SameAt H c z w v ∧ SameAt H c z w y := by
    intro z hvz hv_xz hv_yz
    have hv_wz : ¬ SameAt H c v w z := fun hs ↦ hv_xz (hv_xw.trans (hK v) hs)
    have hwz : w ≠ z := ne_of_not_sameAt hvw hv_wz
    have hxz : x ≠ z := ne_of_not_sameAt hvx hv_xz
    have hyz : y ≠ z := ne_of_not_sameAt hvy hv_yz
    have hw_xz : ¬ SameAt H c w x z := fun hs ↦
      not_four_sameAt_of_card_seven hn hK hk hxw.symm hvw.symm hyw.symm hwz
        hvx.symm hxy hxz hvy hvz hyz hw_xv hw_xy hs
    have hw_vz : ¬ SameAt H c w v z := fun hs ↦ hw_xz (hw_xv.trans (hK w) hs)
    have hw_yz : ¬ SameAt H c w y z := fun hs ↦ hw_xz (hw_xy.trans (hK w) hs)
    -- `SameAt H c z w v` via `(y, v, z, w, y)`.
    have hz_wv : SameAt H c z w v := by
      by_contra hnot
      exact false_of_four_unobstructed hH hno_cyc hvy.symm hyz hyw hvz hvw hwz.symm
        (.inr (.inl rfl)) (fun h ↦ hy_vw h.symm) hv_yz (fun h ↦ hnot h.symm) (fun h ↦ hw_yz h.symm)
    -- `SameAt H c z w y` via `(v, y, z, w, v)` or `(v, z, y, x, v)`.
    have hz_wy : SameAt H c z w y := by
      by_contra hnot
      have hz_vy : ¬ SameAt H c z v y := fun hs ↦ hnot (hz_wv.trans (hK z) hs)
      by_cases hyxz : SameAt H c y x z
      · have hy_vz : ¬ SameAt H c y v z := fun hs ↦ htri_y (hs.trans (hK y) hyxz.symm)
        exact false_of_four_unobstructed hH hno_cyc hvy hvz hvw hyz hyw hwz.symm (.inl rfl)
          (fun h ↦ hv_yw h.symm) hy_vz (fun h ↦ hnot h.symm) (fun h ↦ hw_vz h.symm)
      · exact false_of_four_unobstructed hH hno_cyc hvz hvy hvx hyz.symm hxz.symm hxy.symm
          (.inl rfl) hv_xz hz_vy (fun h ↦ hyxz h.symm) (fun h ↦ htri_x h.symm)
    exact ⟨hwz, hyz, hv_wz, hw_vz, hz_wv, hz_wy⟩
  obtain ⟨hwu, hyu, _, hw_vu, hu_wv, hu_wy⟩ := hclaim34 hvu hv_xu hv_yu
  obtain ⟨hws, hys, hv_ws, _, hs_wv, hs_wy⟩ := hclaim34 hvs hv_xs hv_ys
  -- Claim 5: `SameAt H c u w s ∨ SameAt H c s w u` via `(w, u, s, v, w)`.
  have hclaim5 : SameAt H c u w s ∨ SameAt H c s w u := by
    by_contra hnor
    push Not at hnor
    rcases hnor with ⟨hu_ws, hs_wu⟩
    have hs_vu : ¬ SameAt H c s v u := fun hs ↦ hs_wu (hs_wv.trans (hK s) hs)
    exact false_of_four_unobstructed hH hno_cyc hwu hws hvw.symm hus hvu.symm hvs.symm
      (.inr (.inr (.inr rfl))) hw_vu hu_ws (fun h ↦ hs_vu h.symm) (fun h ↦ hv_ws h.symm)
  rcases hclaim5 with hu_ws | hs_wu
  · exact not_four_sameAt_of_card_seven hn hK hk hwu.symm hvu.symm hyu.symm hus
      hvw.symm hyw.symm hws hvy hvs hys hu_wv hu_wy hu_ws
  · exact not_four_sameAt_of_card_seven hn hK hk hws.symm hvs.symm hys.symm hus.symm
      hvw.symm hyw.symm hwu hvy hvu hyu hs_wv hs_wy hs_wu

/-- When `w` avoids both triangle-edge parts at `v` and both triangle-edge parts at `x`, `(v, w, x,
y, v)` and `(v, x, y, w, v)` / `(v, y, w, x, v)` force `{vw, xw, yw}` into one part at `w`,
reducing directly to `case1_contradiction_seven` (and symmetrically when `x` and `y` are swapped).
-/
private lemma contradiction_of_mem_Sv_inter_Sx {V C : Type*} [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) {c : TopEdgeLabeling V C} (hn : Fintype.card V = 7)
    (hK : ∀ a : V, (kotzigGraph H c a).IsCompleteMultipartite)
    (hk : ∀ a : V, 4 ≤ completePartiteNumber (kotzigGraph H c a))
    {v : V} (hno_cyc : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    {x y w : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (hvw : v ≠ w) (hxw : x ≠ w) (hyw : y ≠ w)
    (htri_v : ¬ SameAt H c v x y) (htri_x : ¬ SameAt H c x v y) (htri_y : ¬ SameAt H c y v x)
    (hv_xw : ¬ SameAt H c v x w) (hv_yw : ¬ SameAt H c v y w)
    (hx_vw : ¬ SameAt H c x v w) (hx_yw : ¬ SameAt H c x y w) : False := by
  -- First show `SameAt H c w x v` via `(v, w, x, y, v)`.
  have hw_xv : SameAt H c w x v := by
    by_contra hnot
    exact false_of_four_unobstructed hH hno_cyc hvw hvx hvy hxw.symm hyw.symm hxy (.inl rfl)
      hv_yw (fun h ↦ hnot h.symm) (fun h ↦ hx_yw h.symm) (fun h ↦ htri_y h.symm)
  -- Next show `SameAt H c w x y` via `(v, x, y, w, v)` or `(v, y, w, x, v)`.
  have hw_xy : SameAt H c w x y := by
    by_contra hnot
    have hw_vy : ¬ SameAt H c w v y := fun hs ↦ hnot (hw_xv.trans (hK w) hs)
    by_cases hyvw : SameAt H c y v w
    · have hy_xw : ¬ SameAt H c y x w := fun hs ↦ htri_y (hyvw.trans (hK y) hs.symm)
      exact false_of_four_unobstructed hH hno_cyc hvx hvy hvw hxy hxw hyw (.inl rfl)
        (fun h ↦ hv_xw h.symm) htri_x hy_xw (fun h ↦ hw_vy h.symm)
    · exact false_of_four_unobstructed hH hno_cyc hvy hvw hvx hyw hxy.symm hxw.symm (.inl rfl)
        htri_v hyvw (fun h ↦ hnot h.symm) (fun h ↦ hx_vw h.symm)
  exact case1_contradiction_seven hH hn hK hk hno_cyc hvx hvy hxy hvw hxw hyw
    htri_x htri_y hw_xv hw_xy hx_vw hv_xw hv_yw

/-- Case `n = 7`: starting from a length-`3` `H`-cycle `(v, x, y, v)`, at least two of the
size-`≥ 2` subsets `S_v, S_x, S_y ⊆ V \ {v, x, y}` (`|V \ {v, x, y}| = 4`) intersect, and every
intersection branch yields a contradiction via Claims 1–5. -/
private lemma exists_isHCycle_length_four_of_card_seven {V C : Type*} [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) (c : TopEdgeLabeling V C) (hn : Fintype.card V = 7)
    (hK : ∀ a : V, (kotzigGraph H c a).IsCompleteMultipartite)
    (hk_ge : ∀ a : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c a))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  classical
  by_contra hno_cyc
  have hk4 : ∀ a : V, 4 ≤ completePartiteNumber (kotzigGraph H c a) := fun a ↦ by
    have h := hk_ge a
    rw [hn] at h
    omega
  obtain ⟨p3, hp3, hlen3⟩ :=
    exists_isHCycle_length_three_of_completePartiteNumber hH c (by omega) hK hk_ge hno4 v
  obtain ⟨x, y, hvx, hvy, hxy, htri_v, htri_x, htri_y⟩ :=
    exists_triangle_unobstructed_of_isHCycle_three hH hp3 hlen3
  let R : Finset V := ((Finset.univ.erase v).erase x).erase y
  have hmem_R : ∀ z : V, z ∈ R ↔ v ≠ z ∧ x ≠ z ∧ y ≠ z := fun z ↦ by
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hzy, hzx, hzv⟩ ↦ ⟨hzv.symm, hzx.symm, hzy.symm⟩,
      fun ⟨hvz, hxz, hyz⟩ ↦ ⟨hyz.symm, hxz.symm, hvz.symm⟩⟩
  have hcard_R : #R = 4 := by
    have hx_mem : x ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvx.symm, Finset.mem_univ x⟩
    have hy_mem : y ∈ (Finset.univ.erase v).erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨hvy.symm, Finset.mem_univ y⟩⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx_mem,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
  let Sv : Finset V := R.filter fun z ↦ ¬ SameAt H c v x z ∧ ¬ SameAt H c v y z
  let Sx : Finset V := R.filter fun z ↦ ¬ SameAt H c x v z ∧ ¬ SameAt H c x y z
  let Sy : Finset V := R.filter fun z ↦ ¬ SameAt H c y v z ∧ ¬ SameAt H c y x z
  have hcard_Sv : 2 ≤ #Sv := by
    obtain ⟨u₁, u₂, hvu₁, hvu₂, hu₁₂, h1, h2, h3, h4, -⟩ :=
      exists_pair_diff_parts_avoiding_two hK hk4 hvx hvy
    have hmem1 : u₁ ∈ Sv := Finset.mem_filter.mpr
      ⟨(hmem_R u₁).mpr ⟨hvu₁, ne_of_not_sameAt hvx h1, ne_of_not_sameAt hvy h2⟩, h1, h2⟩
    have hmem2 : u₂ ∈ Sv := Finset.mem_filter.mpr
      ⟨(hmem_R u₂).mpr ⟨hvu₂, ne_of_not_sameAt hvx h3, ne_of_not_sameAt hvy h4⟩, h3, h4⟩
    exact Nat.succ_le_of_lt (Finset.one_lt_card_iff.mpr ⟨u₁, u₂, hmem1, hmem2, hu₁₂⟩)
  have hcard_Sx : 2 ≤ #Sx := by
    obtain ⟨u₁, u₂, hxu₁, hxu₂, hu₁₂, h1, h2, h3, h4, -⟩ :=
      exists_pair_diff_parts_avoiding_two hK hk4 hvx.symm hxy
    have hmem1 : u₁ ∈ Sx := Finset.mem_filter.mpr
      ⟨(hmem_R u₁).mpr ⟨ne_of_not_sameAt hvx.symm h1, hxu₁, ne_of_not_sameAt hxy h2⟩, h1, h2⟩
    have hmem2 : u₂ ∈ Sx := Finset.mem_filter.mpr
      ⟨(hmem_R u₂).mpr ⟨ne_of_not_sameAt hvx.symm h3, hxu₂, ne_of_not_sameAt hxy h4⟩, h3, h4⟩
    exact Nat.succ_le_of_lt (Finset.one_lt_card_iff.mpr ⟨u₁, u₂, hmem1, hmem2, hu₁₂⟩)
  have hcard_Sy : 2 ≤ #Sy := by
    obtain ⟨u₁, u₂, hyu₁, hyu₂, hu₁₂, h1, h2, h3, h4, -⟩ :=
      exists_pair_diff_parts_avoiding_two hK hk4 hvy.symm hxy.symm
    have hmem1 : u₁ ∈ Sy := Finset.mem_filter.mpr
      ⟨(hmem_R u₁).mpr ⟨ne_of_not_sameAt hvy.symm h1, ne_of_not_sameAt hxy.symm h2, hyu₁⟩, h1, h2⟩
    have hmem2 : u₂ ∈ Sy := Finset.mem_filter.mpr
      ⟨(hmem_R u₂).mpr ⟨ne_of_not_sameAt hvy.symm h3, ne_of_not_sameAt hxy.symm h4, hyu₂⟩, h3, h4⟩
    exact Nat.succ_le_of_lt (Finset.one_lt_card_iff.mpr ⟨u₁, u₂, hmem1, hmem2, hu₁₂⟩)
  by_cases hvx_ne : (Sv ∩ Sx).Nonempty
  · obtain ⟨w, hw⟩ := hvx_ne
    obtain ⟨⟨hwR, hv_xw, hv_yw⟩, _, hx_vw, hx_yw⟩ :=
      (Finset.mem_inter.mp hw).imp Finset.mem_filter.mp Finset.mem_filter.mp
    obtain ⟨hvw, hxw, hyw⟩ := (hmem_R w).mp hwR
    exact contradiction_of_mem_Sv_inter_Sx hH hn hK hk4 hno_cyc hvx hvy hxy hvw hxw hyw
      htri_v htri_x htri_y hv_xw hv_yw hx_vw hx_yw
  · by_cases hvy_ne : (Sv ∩ Sy).Nonempty
    · obtain ⟨w, hw⟩ := hvy_ne
      obtain ⟨⟨hwR, hv_xw, hv_yw⟩, _, hy_vw, hy_xw⟩ :=
        (Finset.mem_inter.mp hw).imp Finset.mem_filter.mp Finset.mem_filter.mp
      obtain ⟨hvw, hxw, hyw⟩ := (hmem_R w).mp hwR
      exact contradiction_of_mem_Sv_inter_Sx hH hn hK hk4 hno_cyc hvy hvx hxy.symm hvw hyw hxw
        (fun h ↦ htri_v h.symm) htri_y htri_x hv_yw hv_xw hy_vw hy_xw
    · by_cases hxy_ne : (Sx ∩ Sy).Nonempty
      · obtain ⟨w, hw⟩ := hxy_ne
        obtain ⟨⟨hwR, hx_vw, hx_yw⟩, _, hy_vw, hy_xw⟩ :=
          (Finset.mem_inter.mp hw).imp Finset.mem_filter.mp Finset.mem_filter.mp
        obtain ⟨hvw, hxw, hyw⟩ := (hmem_R w).mp hwR
        -- Claim 1: `SameAt H c w x y` and `SameAt H c w x v`.
        have hw_xy : SameAt H c w x y := by
          by_contra hnot
          exact false_of_four_unobstructed hH hno_cyc hvy hvw hvx hyw hxy.symm hxw.symm (.inl rfl)
            htri_v hy_vw (fun h ↦ hnot h.symm) (fun h ↦ hx_vw h.symm)
        have hw_xv : SameAt H c w x v := by
          by_contra hnot
          have hw_yv : ¬ SameAt H c w y v := fun hs ↦ hnot (hw_xy.trans (hK w) hs)
          by_cases hvxw : SameAt H c v x w
          · have hv_yw : ¬ SameAt H c v y w := fun hs ↦ htri_v (hvxw.trans (hK v) hs.symm)
            exact false_of_four_unobstructed hH hno_cyc hvy.symm hyw hxy.symm hvw hvx hxw.symm
              (.inr (.inl rfl)) (fun h ↦ htri_y h.symm) hv_yw (fun h ↦ hnot h.symm)
              (fun h ↦ hx_yw h.symm)
          · exact false_of_four_unobstructed hH hno_cyc hyw hvy.symm hxy.symm hvw.symm hxw.symm hvx
              (.inr (.inr (.inl rfl))) hy_xw hw_yv (fun h ↦ hvxw h.symm) htri_x
        by_cases hvxw : SameAt H c v x w
        · exact case2_contradiction_seven hH hn hK hk4 hno_cyc hvx hvy hxy hvw hxw hyw
            htri_v htri_x htri_y hw_xv hw_xy hy_vw hvxw
        · by_cases hvyw : SameAt H c v y w
          · exact case2_contradiction_seven hH hn hK hk4 hno_cyc hvy hvx hxy.symm hvw hyw hxw
              (fun h ↦ htri_v h.symm) htri_y htri_x (hw_xy.symm.trans (hK w) hw_xv) hw_xy.symm
              hx_vw hvyw
          · exact case1_contradiction_seven hH hn hK hk4 hno_cyc hvx hvy hxy hvw hxw hyw
              htri_x htri_y hw_xv hw_xy hx_vw hvxw hvyw
      · have hdisj_vx : Disjoint Sv Sx :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hvx_ne)
        have hdisj_vy : Disjoint Sv Sy :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hvy_ne)
        have hdisj_xy : Disjoint Sx Sy :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hxy_ne)
        have hsub : Sv ∪ (Sx ∪ Sy) ⊆ R :=
          Finset.union_subset (Finset.filter_subset _ R)
            (Finset.union_subset (Finset.filter_subset _ R) (Finset.filter_subset _ R))
        have hcard_u : #(Sv ∪ (Sx ∪ Sy)) = #Sv + #Sx + #Sy := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_vx, hdisj_vy⟩),
            Finset.card_union_of_disjoint hdisj_xy, add_assoc]
        have hle := Finset.card_le_card hsub
        omega

end CaseSeven

/-! ### Main Small-Order $4$-$H$-Cycle Theorems ($4 \le n < 9$) -/

section MainTheorems

private lemma exists_isHCycle_length_four_of_card_five {V C : Type*} [Fintype V] {H : Digraph C}
    (hH : H.IsSymmetric) (c : TopEdgeLabeling V C) (hn : Fintype.card V = 5)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 :=
  exists_isHCycle_length_four_of_equiv_fin hH c (by omega) hn hK (fun x ↦ hn ▸ hk_ge x) hno4
    (fun c' hK' hk' _ ↦ exists_isHCycle_length_four_fin5 hH c' hK' hk') v

/-- Complete-partite-number and natural-number inequality form of the small-order length-`4`
`H`-cycle theorem: if `H` is symmetric, `4 ≤ Fintype.card V < 9`, every Kotzig auxiliary graph
`kotzigGraph H c x` is complete multipartite with
`Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x)`, and `(⊤ : SimpleGraph V)`
contains no simple `4`-cycle with `3` obstructions, then every vertex `v : V` starts and ends an
`H`-cycle of length `4`. -/
theorem exists_isHCycle_length_four_of_lt_nine_completePartiteNumber {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn4 : 4 ≤ Fintype.card V) (hn9 : Fintype.card V < 9)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  have hcases : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 ∨
      Fintype.card V = 7 ∨ Fintype.card V = 8 := by omega
  rcases hcases with hn | hn | hn | hn | hn
  · exact exists_isHCycle_length_four_of_equiv_fin hH c (by omega) hn hK (fun x ↦ hn ▸ hk_ge x)
      hno4 (fun c' hK' hk' _ ↦ exists_isHCycle_length_four_fin4 hH c' hK' hk') v
  · exact exists_isHCycle_length_four_of_card_five hH c hn hK hk_ge hno4 v
  · exact exists_isHCycle_length_four_of_even_step hH c (m := 3) (by omega) hn hK hk_ge hno4
      (fun c' hW5 hKW hkW hnoW v' ↦
        exists_isHCycle_length_four_of_card_five hH c' hW5 hKW hkW hnoW v') v
  · exact exists_isHCycle_length_four_of_card_seven hH c hn hK hk_ge hno4 v
  · exact exists_isHCycle_length_four_of_even_step hH c (m := 4) (by omega) hn hK hk_ge hno4
      (fun c' hW7 hKW hkW hnoW v' ↦
        exists_isHCycle_length_four_of_card_seven hH c' hW7 hKW hkW hnoW v') v

/-- Every vertex `v` of an `H`-colored complete graph `(⊤ : SimpleGraph V)` of small order
`4 ≤ n < 9` under a symmetric transition digraph `H` starts and ends an `H`-cycle of length `4`,
provided each Kotzig auxiliary graph `kotzigGraph H c x` is complete `k x`-partite with
`(n + 1) / 2 ≤ k x` and `(⊤ : SimpleGraph V)` contains no simple `4`-cycle with `3` obstructions. -/
theorem exists_isHCycle_length_four_of_lt_nine {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn4 : 4 ≤ Fintype.card V) (hn9 : Fintype.card V < 9)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  have hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite :=
    fun x ↦ (hk_part x).isCompleteMultipartite
  have hk_nat : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x) := by
    intro x
    have _ : Finite ((⊤ : SimpleGraph V).incidenceSet x) := Set.toFinite _
    have hk_eq : k x = completePartiteNumber (kotzigGraph H c x) :=
      (isCompleteKPartite_iff_eq_completePartiteNumber (hK x)).mp (hk_part x)
    have hreal : (Fintype.card V : ℝ) + 1 ≤ 2 * (k x : ℝ) := by
      have h := (div_le_iff₀ (two_pos : (0 : ℝ) < 2)).mp (hk_ge x)
      linarith
    rw [hk_eq] at hreal
    exact_mod_cast hreal
  exact exists_isHCycle_length_four_of_lt_nine_completePartiteNumber hH c hn4 hn9 hK hk_nat hno4 v

/-- Support-membership formulation of `exists_isHCycle_length_four_of_lt_nine`: under the
hypotheses of the small-order length-`4` `H`-cycle theorem (`4 ≤ Fintype.card V < 9`), every vertex
`v` belongs to the support of an `H`-cycle of length `4`. -/
theorem exists_isHCycle_length_four_of_lt_nine_mem_support {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn4 : 4 ≤ Fintype.card V) (hn9 : Fintype.card V < 9)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      IsHCycle H c p ∧ p.length = 4 ∧ v ∈ p.support :=
  (exists_walk_self_isHCycle_iff_exists_mem_support H c v 4).mp
    (exists_isHCycle_length_four_of_lt_nine hH c hn4 hn9 hk_part hk_ge hno4 v)

end MainTheorems

end Papers.arxiv_2207_01699

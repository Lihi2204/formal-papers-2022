module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.TieredTrees

/-!
# Attaching and Deleting the Maximum-Label Leaf of Upper-Diagonal FTTs

This module formalizes the recursive leaf-attachment and
leaf-removal operations on upper-diagonal fully-tiered trees, proving
that they are mutual inverses and establish the decomposition equivalence
`UpperDiagonalFTT (n + 1) ≃ UpperDiagonalFTT n × Fin n` for `0 < n`.

## Main declarations

- `Papers.arxiv_2210_11117.attachMaxGraph`, `isTree_attachMaxGraph`, `attachMaxFTT`,
  `weight_attachMaxFTT_eq_zero`, `attachMaxLeaf`: attaching `Fin.last n` in tier `Fin.last n`
  adjacent solely to `a.castSucc` preserves being an upper-diagonal FTT.
- `Papers.arxiv_2210_11117.removeMaxGraph`, `isTree_removeMaxGraph`, `removeMaxFTT`,
  `maxLeafNeighbor`, `weight_removeMaxFTT_eq_zero`, `removeMaxLeaf`: deleting `Fin.last n` and its
  unique incident edge preserves being an upper-diagonal FTT for `0 < n`.
- `Papers.arxiv_2210_11117.upperDiagonalFTTSuccEquiv`: explicit equivalence
  `UpperDiagonalFTT (n + 1) ≃ UpperDiagonalFTT n × Fin n` for `0 < n`.

## Source correspondence

- Lemma 4.11, Remark 4.12, and the recursive decomposition step of Theorem 4.13:
  Chen and Ohlig, `arXiv:2210.11117v2`, Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

open SimpleGraph

public section

/-! ### Attaching the maximum-label leaf (Lemma 4.11) -/

section AttachMax

/-- Graph obtained from `G : SimpleGraph (Fin n)` by adding `Fin.last n` adjacent solely to
`a.castSucc`. -/
def attachMaxGraph {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.map (Fin.castSuccEmb (n := n)) G ⊔ SimpleGraph.edge a.castSucc (Fin.last n)

theorem attachMaxGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) (u v : Fin (n + 1)) :
    (attachMaxGraph G a).Adj u v ↔
      (∃ u' v' : Fin n, G.Adj u' v' ∧ u'.castSucc = u ∧ v'.castSucc = v) ∨
      (u = a.castSucc ∧ v = Fin.last n) ∨ (u = Fin.last n ∧ v = a.castSucc) := by
  simp only [attachMaxGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  have hmap : (SimpleGraph.map (Fin.castSuccEmb (n := n)) G).Adj u v ↔
      ∃ u' v' : Fin n, G.Adj u' v' ∧ u'.castSucc = u ∧ v'.castSucc = v := by
    simpa [Fin.coe_castSuccEmb] using SimpleGraph.map_adj (Fin.castSuccEmb (n := n)) G u v
  rw [hmap]
  refine ⟨fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr h'.1),
    fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr ⟨h', ?_⟩)⟩
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Fin.castSucc_ne_last a
  · exact (Fin.castSucc_ne_last a).symm

@[simp]
theorem attachMaxGraph_adj_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (a u v : Fin n) :
    (attachMaxGraph G a).Adj u.castSucc v.castSucc ↔ G.Adj u v := by
  rw [attachMaxGraph_adj]
  simp [Fin.castSucc_ne_last]

@[simp]
theorem attachMaxGraph_adj_last {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) (u : Fin (n + 1)) :
    (attachMaxGraph G a).Adj u (Fin.last n) ↔ u = a.castSucc := by
  rw [attachMaxGraph_adj]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨h, rfl⟩)⟩
  rintro (⟨_, v', _, _, hv⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩)
  · exact absurd hv (Fin.castSucc_ne_last v')
  · rfl
  · exact absurd h2.symm (Fin.castSucc_ne_last a)

@[simp]
theorem attachMaxGraph_adj_last_left {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n)
    (u : Fin (n + 1)) : (attachMaxGraph G a).Adj (Fin.last n) u ↔ u = a.castSucc := by
  rw [SimpleGraph.adj_comm, attachMaxGraph_adj_last]

/-- Attaching a leaf `Fin.last n` adjacent to `a.castSucc` preserves being a tree. -/
theorem isTree_attachMaxGraph {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree) (a : Fin n) :
    (attachMaxGraph G a).IsTree := by
  have hMapAcyc : (G.map (Fin.castSuccEmb (n := n))).IsAcyclic := by
    intro v c hc
    have h_all : ∀ w ∈ c.support, ∃ w' : Fin n, w'.castSucc = w := fun w hw ↦ by
      obtain ⟨_, _, hadj⟩ := SimpleGraph.adj_of_mem_walk_support c hc.not_nil hw
      obtain ⟨u', _, _, hu', _⟩ := (SimpleGraph.map_adj (Fin.castSuccEmb (n := n)) G _ _).mp hadj
      exact ⟨u', hu'⟩
    let f : Fin (n + 1) → Fin n := fun x ↦ if h : x.val < n then ⟨x.val, h⟩ else a
    have hf_cast : ∀ x : Fin n, f x.castSucc = x := fun x ↦ by simp [f, x.isLt]
    let hhom : (G.map (Fin.castSuccEmb (n := n))) →g G :=
      { toFun := f, map_rel' := fun {x y} hxy ↦ by
          obtain ⟨u', v', huv, rfl, rfl⟩ :=
            (SimpleGraph.map_adj (Fin.castSuccEmb (n := n)) G x y).mp hxy
          simpa [hf_cast] using huv }
    have hinj_on : ∀ x ∈ c.support, ∀ y ∈ c.support, f x = f y → x = y := fun x hx y hy hxy ↦ by
      obtain ⟨x', rfl⟩ := h_all x hx
      obtain ⟨y', rfl⟩ := h_all y hy
      rw [hf_cast, hf_cast] at hxy
      rw [hxy]
    have htrail : (c.map hhom).IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
      refine hc.edges_nodup.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
      induction e₁ with
      | h x₁ y₁ =>
        induction e₂ with
        | h x₂ y₂ =>
          have hx₁ := c.fst_mem_support_of_mem_edges he₁
          have hy₁ := c.snd_mem_support_of_mem_edges he₁
          have hx₂ := c.fst_mem_support_of_mem_edges he₂
          have hy₂ := c.snd_mem_support_of_mem_edges he₂
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at heq ⊢
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hinj_on _ hx₁ _ hx₂ h1, hinj_on _ hy₁ _ hy₂ h2⟩
          · exact Or.inr ⟨hinj_on _ hx₁ _ hy₂ h1, hinj_on _ hy₁ _ hx₂ h2⟩
    have hcy : (c.map hhom).IsCycle := by
      refine ⟨⟨htrail, fun hnil ↦ ?_⟩, ?_⟩
      · have hlen := congrArg SimpleGraph.Walk.length hnil
        rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_nil] at hlen
        exact hc.not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen)
      · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
        exact hc.support_nodup.map_on fun x hx y hy hxy ↦
          hinj_on x (List.mem_of_mem_tail hx) y (List.mem_of_mem_tail hy) hxy
    exact hG.isAcyclic (c.map hhom) hcy
  have hNotReach : ¬(G.map (Fin.castSuccEmb (n := n))).Reachable a.castSucc (Fin.last n) := by
    rintro ⟨p⟩
    have hpen := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (Fin.castSucc_ne_last a))
    obtain ⟨_, v', _, _, hv'⟩ := (SimpleGraph.map_adj (Fin.castSuccEmb (n := n)) G _ _).mp hpen
    exact Fin.castSucc_ne_last v' hv'
  refine ⟨⟨fun u v ↦ ?_⟩, hMapAcyc.sup_edge_of_not_reachable hNotReach⟩
  have hreach_a : ∀ x : Fin (n + 1), (attachMaxGraph G a).Reachable a.castSucc x := fun x ↦
    Fin.lastCases (SimpleGraph.Adj.reachable ((attachMaxGraph_adj_last G a a.castSucc).mpr rfl))
      (fun x' ↦ (hG.connected a x').map
        ⟨Fin.castSucc, fun h ↦ (attachMaxGraph_adj_castSucc G a _ _).mpr h⟩) x
  exact (hreach_a u).symm.trans (hreach_a v)

private theorem castSucc_ne_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n) :
    x.castSucc ≠ (0 : Fin (n + 1)) ↔ x ≠ ⟨0, hn⟩ := by
  refine ⟨fun h h' ↦ h (Fin.ext ?_), fun h h' ↦ h (Fin.ext ?_)⟩
  · simpa using congrArg Fin.val h'
  · simpa using congrArg Fin.val h'

private theorem attachMaxGraph_branchVerts_correspondence {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) (a u' : Fin n) (h0u' : G.Adj ⟨0, hn⟩ u') :
    let v0 : Fin n := ⟨0, hn⟩
    let v0' : Fin (n + 1) := 0
    let B := branchVerts G Finset.univ v0 u'
    let B' := branchVerts (attachMaxGraph G a) Finset.univ v0' u'.castSucc
    (∀ x : Fin n, x.castSucc ∈ B' ↔ x ∈ B) ∧ (Fin.last n ∈ B' ↔ a ∈ B) := by
  intro v0 v0' B B'
  have hcast : ∀ x : Fin n, x.castSucc ∈ B' ↔ x ∈ B := fun x ↦ by
    rw [mem_branchVerts_iff, mem_branchVerts_iff]
    constructor
    · rintro ⟨_, hx0, hu', hx', hr⟩
      have hx0' : x ≠ v0 := (castSucc_ne_zero_iff hn x).mp hx0
      have hu0' : u' ≠ v0 := h0u'.ne'
      refine ⟨Finset.mem_univ x, hx0', by simp [hu0'], by simp [hx0'], ?_⟩
      obtain ⟨p, hp⟩ := hr.exists_isPath
      have hno_last : ∀ z ∈ p.support, z.1 ≠ Fin.last n := fun z hz hzlast ↦ by
        have hne_u : z ≠ ⟨u'.castSucc, hu'⟩ :=
          fun h ↦ Fin.castSucc_ne_last u' ((congrArg Subtype.val h.symm).trans hzlast)
        have hne_x : z ≠ ⟨x.castSucc, hx'⟩ :=
          fun h ↦ Fin.castSucc_ne_last x ((congrArg Subtype.val h.symm).trans hzlast)
        obtain ⟨p₁, p₂, _, _, hcat⟩ := hp.mem_support_iff_exists_append.mp hz
        have hne1 : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne hne_u.symm
        have hne2 : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne hne_x
        have hadj1 : (attachMaxGraph G a).Adj p₁.penultimate.1 z.1 := p₁.adj_penultimate hne1
        have hadj2 : (attachMaxGraph G a).Adj z.1 p₂.snd.1 := p₂.adj_snd hne2
        rw [hzlast] at hadj1 hadj2
        have heq_vert : p₁.penultimate = p₂.snd := Subtype.ext <|
          ((attachMaxGraph_adj_last G a _).mp hadj1).trans
            ((attachMaxGraph_adj_last_left G a _).mp hadj2).symm
        have hnd := hp.support_nodup
        rw [hcat, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        exact hnd.2.2 p₁.penultimate (p₁.getVert_mem_support (p₁.length - 1)) p₁.penultimate
          (heq_vert ▸ p₂.snd_mem_tail_support hne2) rfl
      have hlift :
          ∀ (y₁ y₂ : ((Finset.univ.erase v0' : Finset (Fin (n + 1))) : Set (Fin (n + 1))))
          (q : ((attachMaxGraph G a).induce
            ((Finset.univ.erase v0' : Finset (Fin (n + 1))) : Set (Fin (n + 1)))).Walk y₁ y₂),
          (∀ z ∈ q.support, z.1 ≠ Fin.last n) →
          ∀ (hy₁ : y₁.1.val < n) (hy₂ : y₂.1.val < n),
          (G.induce ((Finset.univ.erase v0 : Finset (Fin n)) : Set (Fin n))).Reachable
            ⟨⟨y₁.1.val, hy₁⟩, by
              simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
              exact (castSucc_ne_zero_iff hn ⟨y₁.1.val, hy₁⟩).mp (Finset.mem_erase.mp y₁.2).1⟩
            ⟨⟨y₂.1.val, hy₂⟩, by
              simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
              exact (castSucc_ne_zero_iff hn ⟨y₂.1.val, hy₂⟩).mp (Finset.mem_erase.mp y₂.2).1⟩ := by
        intro y₁ y₂ q hq hy₁ hy₂
        induction q with
        | nil => exact SimpleGraph.Reachable.rfl
        | @cons c d e hadj q' ihq =>
          have hd_lt : d.1.val < n := by
            have := d.1.isLt
            have : d.1.val ≠ n := fun h ↦ hq d (by simp) (Fin.ext h)
            omega
          have hadj' : (G.induce ((Finset.univ.erase v0 : Finset (Fin n)) : Set (Fin n))).Adj
              ⟨⟨c.1.val, hy₁⟩, by
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
                exact (castSucc_ne_zero_iff hn ⟨c.1.val, hy₁⟩).mp (Finset.mem_erase.mp c.2).1⟩
              ⟨⟨d.1.val, hd_lt⟩, by
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
                exact (castSucc_ne_zero_iff hn ⟨d.1.val, hd_lt⟩).mp (Finset.mem_erase.mp d.2).1⟩ :=
            (attachMaxGraph_adj_castSucc G a ⟨c.1.val, hy₁⟩ ⟨d.1.val, hd_lt⟩).mp hadj
          exact (SimpleGraph.Adj.reachable hadj').trans
            (ihq (fun z hz ↦ hq z (by simp [hz])) hd_lt hy₂)
      exact hlift _ _ p hno_last u'.isLt x.isLt
    · rintro ⟨_, hx0, _, _, hr⟩
      have hx0' : x.castSucc ≠ v0' := (castSucc_ne_zero_iff hn x).mpr hx0
      have hu0' : u'.castSucc ≠ v0' := (castSucc_ne_zero_iff hn u').mpr h0u'.ne'
      refine ⟨Finset.mem_univ _, hx0', by simp [hu0'], by simp [hx0'], ?_⟩
      let hom : (G.induce ((Finset.univ.erase v0 : Finset (Fin n)) : Set (Fin n))) →g
          ((attachMaxGraph G a).induce
            ((Finset.univ.erase v0' : Finset (Fin (n + 1))) : Set (Fin (n + 1)))) :=
        { toFun := fun z ↦ ⟨z.1.castSucc, by
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
            exact (castSucc_ne_zero_iff hn z.1).mpr (Finset.mem_erase.mp z.2).1⟩
          map_rel' := fun h ↦ (attachMaxGraph_adj_castSucc G a _ _).mpr h }
      exact SimpleGraph.Reachable.map hom hr
  refine ⟨hcast, ⟨fun hlast ↦ ?_, fun haB ↦ ?_⟩⟩
  · obtain ⟨_, _, hu', _, hr⟩ := mem_branchVerts_iff.mp hlast
    have ha0 : a ≠ v0 := fun ha0 ↦ by
      obtain ⟨p⟩ := hr
      have hne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (fun h ↦
        Fin.castSucc_ne_last u' (congrArg Subtype.val h))
      have hpeq := (attachMaxGraph_adj_last G a _).mp (p.adj_penultimate hne)
      have ha0_cast : a.castSucc = v0' := Fin.ext (by simpa [v0, v0'] using congrArg Fin.val ha0)
      exact (Finset.mem_erase.mp p.penultimate.2).1 (hpeq.trans ha0_cast)
    have ha0' : a.castSucc ≠ v0' := (castSucc_ne_zero_iff hn a).mpr ha0
    exact (hcast a).mp (mem_branchVerts_iff.mpr ⟨Finset.mem_univ _, ha0', hu', by simp [ha0'],
      hr.trans (SimpleGraph.Adj.reachable ((attachMaxGraph_adj_last_left G a a.castSucc).mpr rfl))⟩)
  · obtain ⟨_, _, hu', _, hr⟩ := mem_branchVerts_iff.mp ((hcast a).mpr haB)
    have hlast0 : Fin.last n ≠ v0' := fun h ↦ by
      have := congrArg Fin.val h
      simp [v0'] at this
      omega
    exact mem_branchVerts_iff.mpr ⟨Finset.mem_univ _, hlast0, hu', by simp [hlast0],
      hr.trans (SimpleGraph.Adj.reachable ((attachMaxGraph_adj_last G a a.castSucc).mpr rfl))⟩

/-- Attaching `Fin.last n` adjacent to `a.castSucc` to a `FullyTieredTree n` gives a
`FullyTieredTree (n + 1)` with identity tiering. -/
def attachMaxFTT {n : ℕ} (T : FullyTieredTree n) (a : Fin n) : FullyTieredTree (n + 1) where
  graph := attachMaxGraph T.graph a
  isTree := isTree_attachMaxGraph T.isTree a
  tier := 1
  tier_mono := fun _ _ _ huv ↦ huv

@[simp]
theorem attachMaxFTT_graph {n : ℕ} (T : FullyTieredTree n) (a : Fin n) :
    (attachMaxFTT T a).graph = attachMaxGraph T.graph a := by
  let _ := T.graph; rw [attachMaxFTT]

@[simp]
theorem attachMaxFTT_tier {n : ℕ} (T : FullyTieredTree n) (a : Fin n) :
    (attachMaxFTT T a).tier = 1 := by
  let _ := T.tier; rw [attachMaxFTT]

/-- Weight preservation under attaching the maximum-label leaf to an upper-diagonal FTT. -/
theorem weight_attachMaxFTT_eq_zero :
    ∀ {n : ℕ} (T : FullyTieredTree n), T.IsUpperDiagonal → ∀ (a : Fin n),
      (attachMaxFTT T a).weight = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hUD a
    classical
    by_cases hn1 : n = 1
    · subst hn1
      rw [FullyTieredTree.weight_def]
      exact subWeight_eq_zero_of_card_eq_two _ _ _ _
        (Finset.card_univ.trans (Fintype.card_fin 2))
    have hn_pos : 0 < n := Fin.pos a
    let v0 : Fin n := ⟨0, hn_pos⟩
    let T' := attachMaxFTT T a
    rw [T'.weight_eq_sum (Nat.succ_pos n)]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rcases u with ⟨u, hu⟩
    refine Fin.lastCases (motive := fun x ↦ ∀ hx : x ∈ (Finset.univ : Finset (Fin (n + 1))).filter
        (T'.graph.Adj 0),
        branchLocalWeight T'.graph T'.tier Finset.univ 0 x +
          subWeight T'.graph T'.tier (branchVerts T'.graph Finset.univ 0 x)
            (isTree_induce_branchVerts (isTree_induce_univ T'.isTree)
              (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.ne') = 0) ?_ ?_ u hu
    · intro hx
      have ha0 : (0 : Fin (n + 1)) = a.castSucc :=
        (attachMaxGraph_adj_last T.graph a 0).mp (Finset.mem_filter.mp hx).2
      have hb_last : branchVerts T'.graph Finset.univ 0 (Fin.last n) = {Fin.last n} := by
        ext x
        rw [mem_branchVerts_iff]
        refine ⟨fun ⟨_, _, _, _, hr⟩ ↦ ?_, fun hx' ↦ ?_⟩
        · obtain ⟨p⟩ := hr
          cases p with
          | nil => exact Finset.mem_singleton.mpr rfl
          | cons hadj _ =>
            rename_i y _
            have hy_eq : y.1 = a.castSucc := (attachMaxGraph_adj_last_left T.graph a y.1).mp hadj
            exact absurd (hy_eq.trans ha0.symm) (Finset.mem_erase.mp y.2).1
        · rw [Finset.mem_singleton.mp hx']
          have hne : Fin.last n ≠ (0 : Fin (n + 1)) := fun h ↦ by
            have := congrArg Fin.val h
            simp at this
            omega
          exact ⟨Finset.mem_univ _, hne, by simp [hne], by simp [hne], SimpleGraph.Reachable.rfl⟩
      have hloc : branchLocalWeight T'.graph T'.tier Finset.univ 0 (Fin.last n) = 0 := by
        rw [branchLocalWeight_eq_zero_iff, hb_last]
        intro x hx' h
        exact absurd (Finset.mem_singleton.mp hx' ▸ h.2) (lt_irrefl (Fin.last n))
      have hrec : subWeight T'.graph T'.tier (branchVerts T'.graph Finset.univ 0 (Fin.last n))
          (isTree_induce_branchVerts (isTree_induce_univ T'.isTree)
            (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.ne') = 0 :=
        subWeight_eq_zero_of_card_eq_one _ _ _ _ (by rw [hb_last]; rfl)
      rw [hloc, hrec]
    · intro u' hx
      have h0u' : T.graph.Adj v0 u' :=
        (attachMaxGraph_adj_castSucc T.graph a v0 u').mp (Finset.mem_filter.mp hx).2
      have ⟨hloc_u', hwt_u'⟩ := branch_weight_zero_of_weight_zero hn_pos T hUD u' h0u'
      let B := branchVerts T.graph Finset.univ v0 u'
      let B' := branchVerts T'.graph Finset.univ 0 u'.castSucc
      have ⟨hcast_mem, hlast_mem⟩ :=
        attachMaxGraph_branchVerts_correspondence hn_pos T.graph a u' h0u'
      have hloc_u'' : branchLocalWeight T'.graph T'.tier Finset.univ 0 u'.castSucc = 0 := by
        rw [branchLocalWeight_eq_zero_iff]
        intro w hw ⟨htw, hwu⟩
        refine Fin.lastCases (fun _ _ hwu' ↦ not_lt_of_ge (Fin.le_last _) hwu') ?_ w hw htw hwu
        intro w' hwB'' htw' hwu'
        exact branchLocalWeight_eq_zero_iff.mp hloc_u' w' ((hcast_mem w').mp hwB'')
          ⟨htw', hwu'⟩
      have hB_tree : (T.graph.induce (B : Set (Fin n))).IsTree :=
        isTree_induce_branchVerts (isTree_induce_univ T.isTree) (Finset.mem_univ u') h0u'.ne'
      have hB'_tree : (T'.graph.induce (B' : Set (Fin (n + 1)))).IsTree :=
        isTree_induce_branchVerts (isTree_induce_univ T'.isTree)
          (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.ne'
      have hsub_wt : subWeight T'.graph T'.tier B' hB'_tree = 0 := by
        by_cases haB : a ∈ B
        · have hB_lt : B.card < n := by
            simpa using card_branchVerts_lt (G := T.graph) (S := Finset.univ) (u := u')
              (Finset.mem_univ v0)
          let TB : FullyTieredTree B.card := flattenSubtree hB_tree
          have hTB_UD : TB.IsUpperDiagonal :=
            TB.isUpperDiagonal_iff.mpr
              ⟨by rw [weight_flattenSubtree]; exact hwt_u',
                fun _ ↦ by rw [flattenSubtree_tier]; rfl⟩
          let aB : Fin B.card := (B.orderIsoOfFin rfl).symm ⟨a, haB⟩
          have hcast_mem' : ∀ x : Fin n, x.castSucc ∈ B' ↔ x ∈ B := hcast_mem
          have hlast_mem' : Fin.last n ∈ B' ↔ a ∈ B := hlast_mem
          let toE : ((B' : Finset (Fin (n + 1))) : Set (Fin (n + 1))) → Fin (B.card + 1) :=
            fun x ↦ if h : x.1.val < n then
              ((B.orderIsoOfFin rfl).symm ⟨⟨x.1.val, h⟩, (hcast_mem' ⟨x.1.val, h⟩).mp x.2⟩).castSucc
            else Fin.last B.card
          have htoE_cast : ∀ (x' : Fin n) (hx' : x'.castSucc ∈ B'),
              toE ⟨x'.castSucc, hx'⟩ =
                ((B.orderIsoOfFin rfl).symm ⟨x', (hcast_mem' x').mp hx'⟩).castSucc :=
            fun x' hx' ↦ dite_eq_left x'.isLt
          have htoE_last : ∀ (hx : Fin.last n ∈ B'), toE ⟨Fin.last n, hx⟩ = Fin.last B.card :=
            fun _ ↦ dite_eq_right (lt_irrefl n)
          let invE : Fin (B.card + 1) → ((B' : Finset (Fin (n + 1))) : Set (Fin (n + 1))) :=
            Fin.lastCases ⟨Fin.last n, hlast_mem'.mpr haB⟩
              (fun j ↦ ⟨(B.orderIsoOfFin rfl j).1.castSucc,
                (hcast_mem' _).mpr (B.orderIsoOfFin rfl j).2⟩)
          have hinvE_last : invE (Fin.last B.card) = ⟨Fin.last n, hlast_mem'.mpr haB⟩ :=
            Fin.lastCases_last ..
          have hinvE_cast : ∀ j : Fin B.card, invE j.castSucc =
              ⟨(B.orderIsoOfFin rfl j).1.castSucc,
                (hcast_mem' _).mpr (B.orderIsoOfFin rfl j).2⟩ :=
            fun j ↦ Fin.lastCases_castSucc j
          let eB : ((B' : Finset (Fin (n + 1))) : Set (Fin (n + 1))) ≃o Fin (B.card + 1) :=
            { toFun := toE, invFun := invE
              left_inv := fun ⟨x, hx⟩ ↦
                Fin.lastCases (fun hx' ↦ by rw [htoE_last hx', hinvE_last]) (fun x' hx' ↦ by
                  rw [htoE_cast x' hx', hinvE_cast]
                  apply Subtype.ext
                  apply Fin.ext
                  exact congrArg (fun z : (B : Set (Fin n)) ↦ z.1.val)
                    ((B.orderIsoOfFin rfl).apply_symm_apply _)) x hx
              right_inv := fun i ↦
                Fin.lastCases (by rw [hinvE_last, htoE_last]) (fun j ↦ by
                  rw [hinvE_cast, htoE_cast]
                  exact congrArg Fin.castSucc ((B.orderIsoOfFin rfl).symm_apply_apply j)) i
              map_rel_iff' := fun {x y} ↦ by
                rcases x with ⟨x, hx⟩
                rcases y with ⟨y, hy⟩
                refine Fin.lastCases ?_ ?_ x hx <;> refine Fin.lastCases ?_ ?_ y hy
                · intro hx' hy'
                  change toE ⟨Fin.last n, hy'⟩ ≤ toE ⟨Fin.last n, hx'⟩ ↔ _
                  rw [htoE_last]
                  simp
                · intro y' hy' hx'
                  change toE ⟨Fin.last n, hx'⟩ ≤ toE ⟨y'.castSucc, hy'⟩ ↔ _
                  rw [htoE_last hx', htoE_cast y' hy']
                  simp
                · intro hy' x' hx'
                  change toE ⟨x'.castSucc, hx'⟩ ≤ toE ⟨Fin.last n, hy'⟩ ↔ _
                  rw [htoE_cast x' hx', htoE_last hy']
                  simp [Fin.le_last]
                · intro y' hy' x' hx'
                  change toE ⟨x'.castSucc, hx'⟩ ≤ toE ⟨y'.castSucc, hy'⟩ ↔ _
                  rw [htoE_cast x' hx', htoE_cast y' hy', Fin.castSucc_le_castSucc_iff]
                  exact (B.orderIsoOfFin rfl).symm.le_iff_le }
          have heB_adj : ∀ x y : ((B' : Finset (Fin (n + 1))) : Set (Fin (n + 1))),
              (attachMaxFTT TB aB).graph.Adj (eB x) (eB y) ↔ T'.graph.Adj x.1 y.1 := by
            rintro ⟨x, hx⟩ ⟨y, hy⟩
            refine Fin.lastCases ?_ ?_ x hx <;> refine Fin.lastCases ?_ ?_ y hy
            · intro hx' hy'
              change (attachMaxFTT TB aB).graph.Adj (toE ⟨Fin.last n, hy'⟩)
                (toE ⟨Fin.last n, hx'⟩) ↔ _
              rw [htoE_last]
              simp
            · intro y' hy' hx'
              change (attachMaxFTT TB aB).graph.Adj (toE ⟨Fin.last n, hx'⟩)
                (toE ⟨y'.castSucc, hy'⟩) ↔ (attachMaxGraph T.graph a).Adj (Fin.last n) y'.castSucc
              rw [htoE_last hx', htoE_cast y' hy', attachMaxFTT_graph,
                attachMaxGraph_adj_last_left, Fin.castSucc_inj]
              simp [aB, Subtype.ext_iff]
            · intro hy' x' hx'
              change (attachMaxFTT TB aB).graph.Adj (toE ⟨x'.castSucc, hx'⟩)
                (toE ⟨Fin.last n, hy'⟩) ↔ (attachMaxGraph T.graph a).Adj x'.castSucc (Fin.last n)
              rw [htoE_cast x' hx', htoE_last hy', attachMaxFTT_graph,
                attachMaxGraph_adj_last, Fin.castSucc_inj]
              simp [aB, Subtype.ext_iff]
            · intro y' hy' x' hx'
              change (attachMaxFTT TB aB).graph.Adj (toE ⟨x'.castSucc, hx'⟩)
                (toE ⟨y'.castSucc, hy'⟩) ↔ (attachMaxGraph T.graph a).Adj x'.castSucc y'.castSucc
              rw [htoE_cast x' hx', htoE_cast y' hy', attachMaxFTT_graph,
                attachMaxGraph_adj_castSucc, attachMaxGraph_adj_castSucc, flattenSubtree_graph]
              change T.graph.Adj (B.orderIsoOfFin rfl ((B.orderIsoOfFin rfl).symm ⟨x', _⟩)).1
                (B.orderIsoOfFin rfl ((B.orderIsoOfFin rfl).symm ⟨y', _⟩)).1 ↔ T.graph.Adj x' y'
              simp
          rw [subWeight_eq_weight_of_orderIso hB'_tree (attachMaxFTT TB aB) eB heB_adj
            (fun _ _ ↦ eB.lt_iff_lt)]
          exact ih B.card hB_lt TB hTB_UD aB
        · have hlast_not : Fin.last n ∉ B' := mt hlast_mem.mp haB
          let eB : (B' : Set (Fin (n + 1))) ≃o (B : Set (Fin n)) :=
            { toFun := fun x ↦
                have hlt : x.1.val < n := by
                  have := x.1.isLt
                  have : x.1.val ≠ n := fun h ↦ hlast_not ((Fin.ext h : x.1 = Fin.last n) ▸ x.2)
                  omega
                ⟨⟨x.1.val, hlt⟩, (hcast_mem ⟨x.1.val, hlt⟩).mp
                  (show (⟨x.1.val, hlt⟩ : Fin n).castSucc ∈ B' from x.2)⟩
              invFun := fun y ↦ ⟨y.1.castSucc, (hcast_mem y.1).mpr y.2⟩
              left_inv := fun _ ↦ by ext; rfl
              right_inv := fun _ ↦ by ext; rfl
              map_rel_iff' := Iff.rfl }
          rw [subWeight_congr_orderIso (t₁ := T'.tier) (t₂ := id) hB'_tree hB_tree eB
            (fun x y ↦ (attachMaxGraph_adj_castSucc T.graph a (eB x).1 (eB y).1).symm)
            (fun _ _ ↦ Iff.rfl), hwt_u']
      rw [hloc_u'', hsub_wt]

/-- Attaching `Fin.last n` in tier `Fin.last n` adjacent solely to `a.castSucc` maps
`UpperDiagonalFTT n` to `UpperDiagonalFTT (n + 1)`. -/
def attachMaxLeaf {n : ℕ} (T : UpperDiagonalFTT n) (a : Fin n) : UpperDiagonalFTT (n + 1) :=
  ⟨attachMaxFTT T.1 a,
    (attachMaxFTT T.1 a).isUpperDiagonal_iff.mpr
      ⟨weight_attachMaxFTT_eq_zero T.1 T.2 a, fun _ ↦ rfl⟩⟩

@[simp]
theorem attachMaxLeaf_val {n : ℕ} (T : UpperDiagonalFTT n) (a : Fin n) :
    (attachMaxLeaf T a).1 = attachMaxFTT T.1 a := by
  rw [attachMaxLeaf]

end AttachMax

/-! ### Removing the maximum-label leaf (Remark 4.12) and successor equivalence -/

section RemoveMax

/-- Removing the maximum-label vertex `Fin.last n` from a graph on `Fin (n + 1)`. -/
def removeMaxGraph {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin n) :=
  G.comap Fin.castSucc

@[simp]
theorem removeMaxGraph_adj {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (u v : Fin n) :
    (removeMaxGraph G).Adj u v ↔ G.Adj u.castSucc v.castSucc :=
  Iff.rfl

private theorem degree_last_eq_one {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    have : DecidableRel T.1.graph.Adj := Classical.decRel _
    T.1.graph.degree (Fin.last n) = 1 := by
  classical
  have h := max_vertex_isLeaf (n := n + 1) (by omega) T.1 T.2
  have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rwa [← hlast]

/-- Removing the maximum-label leaf from an upper-diagonal FTT of size `n + 1` (`0 < n`) yields
a tree on `Fin n`. -/
theorem isTree_removeMaxGraph {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    (removeMaxGraph T.1.graph).IsTree := by
  classical
  have hconn := T.1.isTree.connected.induce_compl_singleton_of_degree_eq_one
    (degree_last_eq_one hn T)
  let e : removeMaxGraph T.1.graph ≃g T.1.graph.induce ({Fin.last n}ᶜ : Set (Fin (n + 1))) :=
    { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun x ↦ ⟨x.1.val, by
        have := x.1.isLt
        have : x.1.val ≠ n := fun h ↦ x.2 (Fin.ext h)
        omega⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_rel_iff' := Iff.rfl }
  exact e.isTree_iff.mpr ⟨hconn, T.1.isTree.isAcyclic.induce _⟩

/-- Removing `Fin.last n` from an upper-diagonal FTT of size `n + 1` yields a
`FullyTieredTree n`. -/
def removeMaxFTT {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) : FullyTieredTree n where
  graph := removeMaxGraph T.1.graph
  isTree := isTree_removeMaxGraph hn T
  tier := 1
  tier_mono := fun _ _ _ huv ↦ huv

@[simp]
theorem removeMaxFTT_graph {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    (removeMaxFTT hn T).graph = removeMaxGraph T.1.graph := by
  rw [removeMaxFTT]

@[simp]
theorem removeMaxFTT_tier {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    (removeMaxFTT hn T).tier = 1 := by
  rw [removeMaxFTT]

/-- In an upper-diagonal FTT of size `n + 1` (`0 < n`), `Fin.last n` has a neighbor in `Fin n`. -/
theorem exists_maxLeafNeighbor {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    ∃ a : Fin n, T.1.graph.Adj (Fin.last n) a.castSucc := by
  classical
  obtain ⟨u, hadj, _⟩ :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (degree_last_eq_one hn T)
  have hu_lt : u.val < n := by
    have := u.isLt
    have : u.val ≠ n := fun h ↦ hadj.ne' (Fin.ext h)
    omega
  exact ⟨⟨u.val, hu_lt⟩, hadj⟩

/-- The unique neighbor `a : Fin n` of `Fin.last n` in an upper-diagonal FTT of size `n + 1`. -/
noncomputable def maxLeafNeighbor {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) : Fin n :=
  Classical.choose (exists_maxLeafNeighbor hn T)

theorem adj_last_maxLeafNeighbor {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    T.1.graph.Adj (Fin.last n) (maxLeafNeighbor hn T).castSucc :=
  Classical.choose_spec (exists_maxLeafNeighbor hn T)

theorem eq_maxLeafNeighbor_of_adj_last {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1))
    {u : Fin (n + 1)} (hadj : T.1.graph.Adj (Fin.last n) u) :
    u = (maxLeafNeighbor hn T).castSucc := by
  classical
  obtain ⟨_, _, hw_uniq⟩ :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (degree_last_eq_one hn T)
  exact (hw_uniq u hadj).trans (hw_uniq _ (adj_last_maxLeafNeighbor hn T)).symm

/-- Reattaching `Fin.last n` to `maxLeafNeighbor hn T` recovers `T.1.graph`. -/
theorem attachMaxGraph_removeMaxGraph {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    attachMaxGraph (removeMaxGraph T.1.graph) (maxLeafNeighbor hn T) = T.1.graph := by
  ext u v
  refine Fin.lastCases ?_ ?_ u <;> refine Fin.lastCases ?_ ?_ v
  · simp
  · intro v'
    rw [attachMaxGraph_adj_last_left]
    exact ⟨fun h ↦ h ▸ adj_last_maxLeafNeighbor hn T, eq_maxLeafNeighbor_of_adj_last hn T⟩
  · intro u'
    rw [attachMaxGraph_adj_last]
    exact ⟨fun h ↦ h ▸ (adj_last_maxLeafNeighbor hn T).symm,
      fun h ↦ eq_maxLeafNeighbor_of_adj_last hn T h.symm⟩
  · intro u' v'
    simp

/-- Weight preservation under deleting the maximum-label leaf of an upper-diagonal FTT. -/
theorem weight_removeMaxFTT_eq_zero :
    ∀ {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)),
      (removeMaxFTT hn T).weight = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn T
    classical
    by_cases hn1 : n = 1
    · subst hn1
      exact (removeMaxFTT hn T).weight_one
    let v0 : Fin n := ⟨0, hn⟩
    let T₀ := removeMaxFTT hn T
    let a := maxLeafNeighbor hn T
    have hgraph : T.1.graph = attachMaxGraph T₀.graph a :=
      (attachMaxGraph_removeMaxGraph hn T).symm
    rw [T₀.weight_eq_sum hn]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h0u : T₀.graph.Adj v0 u.1 := (Finset.mem_filter.mp u.2).2
    have h0u' : T.1.graph.Adj 0 u.1.castSucc := by
      rw [hgraph]
      exact (attachMaxGraph_adj_castSucc T₀.graph a v0 u.1).mpr h0u
    let B := branchVerts T₀.graph Finset.univ v0 u.1
    let B' := branchVerts T.1.graph Finset.univ 0 u.1.castSucc
    have ⟨hloc_B', hwt_B'⟩ :=
      branch_weight_zero_of_weight_zero (Nat.succ_pos n) T.1 T.2 u.1.castSucc h0u'
    have ⟨hcast_mem, hlast_mem⟩ :=
      attachMaxGraph_branchVerts_correspondence hn T₀.graph a u.1 h0u
    rw [← hgraph] at hcast_mem hlast_mem
    have hloc_B : branchLocalWeight T₀.graph T₀.tier Finset.univ v0 u.1 = 0 := by
      rw [branchLocalWeight_eq_zero_iff]
      intro w hw ⟨htw, hwu⟩
      exact branchLocalWeight_eq_zero_iff.mp hloc_B' w.castSucc ((hcast_mem w).mpr hw) ⟨htw, hwu⟩
    have hB_tree : (T₀.graph.induce (B : Set (Fin n))).IsTree :=
      isTree_induce_branchVerts (isTree_induce_univ T₀.isTree) (Finset.mem_univ u.1) h0u.ne'
    have hB'_tree : (T.1.graph.induce (B' : Set (Fin (n + 1)))).IsTree :=
      isTree_induce_branchVerts (isTree_induce_univ T.1.isTree) (Finset.mem_univ u.1.castSucc)
        h0u'.ne'
    have hsub_wt : subWeight T₀.graph T₀.tier B hB_tree = 0 := by
      by_cases haB : a ∈ B
      · have hB_lt : B.card < n := by
          simpa using card_branchVerts_lt (G := T₀.graph) (S := Finset.univ) (u := u.1)
            (Finset.mem_univ v0)
        have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨a, haB⟩
        have hB'_card : B'.card = B.card + 1 := by
          have hB'_eq : B' = insert (Fin.last n) (B.image Fin.castSucc) := by
            ext x
            refine Fin.lastCases ?_ ?_ x
            · simp only [Finset.mem_insert, Finset.mem_image, true_or, iff_true]
              exact hlast_mem.mpr haB
            · intro x'
              simp only [Finset.mem_insert, Finset.mem_image, Fin.castSucc_inj,
                exists_eq_right, false_or, Fin.castSucc_ne_last]
              exact hcast_mem x'
          rw [hB'_eq, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
            Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
        let TB' : FullyTieredTree (B.card + 1) :=
          { graph := (T.1.graph.induce (B' : Set (Fin (n + 1)))).comap (B'.orderIsoOfFin hB'_card)
            isTree := SimpleGraph.Iso.isTree_iff
              { toEquiv := (B'.orderIsoOfFin hB'_card).toEquiv, map_rel_iff' := Iff.rfl } |>.mpr
                hB'_tree
            tier := 1
            tier_mono := fun _ _ _ huv ↦ huv }
        have hTB'_UD : TB'.IsUpperDiagonal := by
          refine TB'.isUpperDiagonal_iff.mpr ⟨?_, fun _ ↦ rfl⟩
          symm
          rw [← hwt_B']
          exact subWeight_eq_weight_of_orderIso hB'_tree TB' (B'.orderIsoOfFin hB'_card).symm
            (fun x y ↦ by
              change T.1.graph.Adj
                (B'.orderIsoOfFin hB'_card ((B'.orderIsoOfFin hB'_card).symm x)).1
                (B'.orderIsoOfFin hB'_card ((B'.orderIsoOfFin hB'_card).symm y)).1 ↔
                  T.1.graph.Adj x.1 y.1
              simp)
            (fun _ _ ↦ (B'.orderIsoOfFin hB'_card).symm.lt_iff_lt)
        have he_last : (B'.orderIsoOfFin hB'_card) (Fin.last B.card) =
            ⟨Fin.last n, hlast_mem.mpr haB⟩ := by
          refine le_antisymm (Fin.le_last _) ?_
          simpa using (B'.orderIsoOfFin hB'_card).monotone
            (Fin.le_last ((B'.orderIsoOfFin hB'_card).symm ⟨Fin.last n, hlast_mem.mpr haB⟩))
        let toB : ((B : Finset (Fin n)) : Set (Fin n)) → Fin B.card := fun x ↦
          ⟨((B'.orderIsoOfFin hB'_card).symm ⟨x.1.castSucc, (hcast_mem x.1).mpr x.2⟩).val, by
            have hle := ((B'.orderIsoOfFin hB'_card).symm
              ⟨x.1.castSucc, (hcast_mem x.1).mpr x.2⟩).isLt
            have hne : ((B'.orderIsoOfFin hB'_card).symm
                ⟨x.1.castSucc, (hcast_mem x.1).mpr x.2⟩).val ≠ B.card := fun h ↦ by
              have := congrArg (B'.orderIsoOfFin hB'_card) (Fin.ext h : _ = Fin.last B.card)
              rw [OrderIso.apply_symm_apply, he_last] at this
              exact Fin.castSucc_ne_last x.1 (congrArg Subtype.val this)
            omega⟩
        have htoB_cast : ∀ x : ((B : Finset (Fin n)) : Set (Fin n)), (toB x).castSucc =
            (B'.orderIsoOfFin hB'_card).symm ⟨x.1.castSucc, (hcast_mem x.1).mpr x.2⟩ :=
          fun _ ↦ Fin.ext rfl
        let invB : Fin B.card → ((B : Finset (Fin n)) : Set (Fin n)) := fun i ↦
          have hlt : (B'.orderIsoOfFin hB'_card i.castSucc).1.val < n := by
            have hle := (B'.orderIsoOfFin hB'_card i.castSucc).1.isLt
            have hne : (B'.orderIsoOfFin hB'_card i.castSucc).1.val ≠ n := fun h ↦ by
              have : B'.orderIsoOfFin hB'_card i.castSucc =
                  B'.orderIsoOfFin hB'_card (Fin.last B.card) := by
                rw [he_last]
                exact Subtype.ext (Fin.ext h)
              exact Fin.castSucc_ne_last i ((B'.orderIsoOfFin hB'_card).injective this)
            omega
          ⟨⟨_, hlt⟩, (hcast_mem ⟨_, hlt⟩).mp
            (show (⟨(B'.orderIsoOfFin hB'_card i.castSucc).1.val, hlt⟩ : Fin n).castSucc ∈ B'
              from (B'.orderIsoOfFin hB'_card i.castSucc).2)⟩
        let eB : (B : Set (Fin n)) ≃o Fin B.card :=
          { toFun := toB, invFun := invB
            left_inv := fun x ↦ by
              apply Subtype.ext
              apply Fin.ext
              change (B'.orderIsoOfFin hB'_card (toB x).castSucc).1.val = x.1.val
              rw [htoB_cast, OrderIso.apply_symm_apply]
              rfl
            right_inv := fun i ↦ by
              apply Fin.ext
              have hinv_eq : (⟨(invB i).1.castSucc, (hcast_mem (invB i).1).mpr (invB i).2⟩ :
                  (B' : Set (Fin (n + 1)))) = B'.orderIsoOfFin hB'_card i.castSucc :=
                Subtype.ext (Fin.ext rfl)
              change ((B'.orderIsoOfFin hB'_card).symm
                ⟨(invB i).1.castSucc, (hcast_mem (invB i).1).mpr (invB i).2⟩).val = i.val
              rw [hinv_eq, OrderIso.symm_apply_apply]
              rfl
            map_rel_iff' := fun {x y} ↦
              (B'.orderIsoOfFin hB'_card).symm.le_iff_le
                (x := ⟨x.1.castSucc, (hcast_mem x.1).mpr x.2⟩)
                (y := ⟨y.1.castSucc, (hcast_mem y.1).mpr y.2⟩) }
        have heB_cast : ∀ x : (B : Set (Fin n)),
            (B'.orderIsoOfFin hB'_card (eB x).castSucc).1 = x.1.castSucc := fun x ↦ by
          change (B'.orderIsoOfFin hB'_card (toB x).castSucc).1 = x.1.castSucc
          rw [htoB_cast, OrderIso.apply_symm_apply]
        rw [subWeight_eq_weight_of_orderIso hB_tree (removeMaxFTT hB_pos ⟨TB', hTB'_UD⟩) eB
          (fun x y ↦ by
            rw [removeMaxFTT_graph, removeMaxGraph_adj]
            change T.1.graph.Adj (B'.orderIsoOfFin hB'_card (eB x).castSucc).1
              (B'.orderIsoOfFin hB'_card (eB y).castSucc).1 ↔
              T.1.graph.Adj x.1.castSucc y.1.castSucc
            rw [heB_cast, heB_cast])
          (fun _ _ ↦ by
            rw [removeMaxFTT_tier]
            exact eB.lt_iff_lt)]
        exact ih B.card hB_lt hB_pos ⟨TB', hTB'_UD⟩
      · have hlast_not : Fin.last n ∉ B' := mt hlast_mem.mp haB
        let eB : (B : Set (Fin n)) ≃o (B' : Set (Fin (n + 1))) :=
          { toFun := fun x ↦ ⟨x.1.castSucc, (hcast_mem x.1).mpr x.2⟩
            invFun := fun y ↦
              have hlt : y.1.val < n := by
                have := y.1.isLt
                have : y.1.val ≠ n := fun h ↦
                  hlast_not ((Fin.ext h : y.1 = Fin.last n) ▸ y.2)
                omega
              ⟨⟨y.1.val, hlt⟩, (hcast_mem ⟨y.1.val, hlt⟩).mp
                (show (⟨y.1.val, hlt⟩ : Fin n).castSucc ∈ B' from y.2)⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl
            map_rel_iff' := Iff.rfl }
        rw [subWeight_congr_orderIso (t₁ := T₀.tier) (t₂ := id) hB_tree hB'_tree eB
          (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)]
        exact hwt_B'
    change branchLocalWeight T₀.graph T₀.tier Finset.univ v0 u.1 +
      subWeight T₀.graph T₀.tier B hB_tree = 0
    rw [hloc_B, hsub_wt]

/-- Removing `Fin.last n` maps `UpperDiagonalFTT (n + 1)` to `UpperDiagonalFTT n`. -/
def removeMaxLeaf {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) : UpperDiagonalFTT n :=
  ⟨removeMaxFTT hn T,
    (removeMaxFTT hn T).isUpperDiagonal_iff.mpr
      ⟨weight_removeMaxFTT_eq_zero hn T, fun _ ↦ rfl⟩⟩

@[simp]
theorem removeMaxLeaf_val {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    (removeMaxLeaf hn T).1 = removeMaxFTT hn T := by
  rw [removeMaxLeaf]

@[simp]
theorem removeMaxLeaf_attachMaxLeaf {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT n) (a : Fin n) :
    removeMaxLeaf hn (attachMaxLeaf T a) = T := by
  ext u v
  · simp
  · have ht := (T.1.isUpperDiagonal_iff.mp T.2).2
    simp [ht]

@[simp]
theorem maxLeafNeighbor_attachMaxLeaf {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT n) (a : Fin n) :
    maxLeafNeighbor hn (attachMaxLeaf T a) = a := by
  have hadj := adj_last_maxLeafNeighbor hn (attachMaxLeaf T a)
  rw [attachMaxLeaf_val, attachMaxFTT_graph, attachMaxGraph_adj_last_left] at hadj
  exact Fin.castSucc_injective n hadj

@[simp]
theorem attachMaxLeaf_removeMaxLeaf {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    attachMaxLeaf (removeMaxLeaf hn T) (maxLeafNeighbor hn T) = T := by
  ext u v
  · rw [attachMaxLeaf_val, attachMaxFTT_graph, removeMaxLeaf_val, removeMaxFTT_graph]
    exact iff_of_eq (congrArg (fun G ↦ G.Adj u v) (attachMaxGraph_removeMaxGraph hn T))
  · have ht := (T.1.isUpperDiagonal_iff.mp T.2).2
    simp [ht]

/-- Explicit decomposition equivalence `UpperDiagonalFTT (n + 1) ≃ UpperDiagonalFTT n × Fin n`
for `0 < n`. -/
noncomputable def upperDiagonalFTTSuccEquiv (n : ℕ) (hn : 0 < n) :
    UpperDiagonalFTT (n + 1) ≃ UpperDiagonalFTT n × Fin n where
  toFun T := (removeMaxLeaf hn T, maxLeafNeighbor hn T)
  invFun p := attachMaxLeaf p.1 p.2
  left_inv T := attachMaxLeaf_removeMaxLeaf hn T
  right_inv p := Prod.ext (removeMaxLeaf_attachMaxLeaf hn p.1 p.2)
    (maxLeafNeighbor_attachMaxLeaf hn p.1 p.2)

@[simp]
theorem upperDiagonalFTTSuccEquiv_apply {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT (n + 1)) :
    upperDiagonalFTTSuccEquiv n hn T = (removeMaxLeaf hn T, maxLeafNeighbor hn T) := by
  rw [upperDiagonalFTTSuccEquiv]
  rfl

@[simp]
theorem upperDiagonalFTTSuccEquiv_symm_apply {n : ℕ} (hn : 0 < n) (T : UpperDiagonalFTT n)
    (a : Fin n) :
    (upperDiagonalFTTSuccEquiv n hn).symm (T, a) = attachMaxLeaf T a := by
  rw [upperDiagonalFTTSuccEquiv]
  rfl

end RemoveMax

end

end Papers.arxiv_2210_11117

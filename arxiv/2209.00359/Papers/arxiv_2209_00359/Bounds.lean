module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Thankachy, Elias John Thomas, Ullas
   Chandran, James Tuite, Gabriele Di Stefano, Grahame Erskine, "On the Vertex Position Number
   of Graphs", arXiv:2209.00359, https://arxiv.org/abs/2209.00359. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2209_00359.Defs

import Mathlib.Tactic.FinCases

/-!
# Degree, Eccentricity, Diameter, and Radius Bounds on Vertex Position Numbers

Formalization of Section 2 (Lemmas 2.4–2.5, Corollaries 2.6–2.7, Theorem 2.8 with Figure 2.3
tightness witnesses, Lemma 2.9, and Theorem 2.10) of Thankachy, Thomas, Chandran, Tuite,
Di Stefano, and Erskine (`arXiv:2209.00359`) under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. Degree and Eccentricity Lower Bounds (Lemmas 2.4–2.5) -/

section DegreeAndEccentricityLower

variable {V : Type*}

/-- Lemma 2.4: For every vertex `x`, `G.degree x ≤ p_x(G)`. -/
theorem degree_le_vertexPositionNum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V) :
    G.degree x ≤ vertexPositionNum G x := by
  rw [← card_neighborFinset_eq_degree]
  exact (coe_neighborFinset G x ▸ isVertexPositionSet_neighborSet G x).card_le_vertexPositionNum

/-- Lemma 2.4: `\delta(G) ≤ \mathrm{vp}^-(G)`. -/
theorem minDegree_le_lowerVertexPositionNum (G : SimpleGraph V) [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] : G.minDegree ≤ lowerVertexPositionNum G := by
  obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
  rw [← hx]; exact (G.minDegree_le_degree x).trans (degree_le_vertexPositionNum G x)

/-- Lemma 2.4: `\Delta(G) ≤ \mathrm{vp}(G)`. -/
theorem maxDegree_le_upperVertexPositionNum (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.maxDegree ≤ upperVertexPositionNum G := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
    rw [hx]
    exact (degree_le_vertexPositionNum G x).trans (vertexPositionNum_le_upperVertexPositionNum G x)

private lemma eccent_ne_top_of_connected {G : SimpleGraph V} [Finite V]
    (hconn : G.Connected) (x : V) : G.eccent x ≠ ⊤ := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite x
  rw [← hw, edist_ne_top_iff_reachable]; exact hconn x w

private lemma cast_eccent_toNat_of_connected {G : SimpleGraph V} [Finite V]
    (hconn : G.Connected) (x : V) : ((G.eccent x).toNat : ℕ∞) = G.eccent x :=
  ENat.natCast_toNat (eccent_ne_top_of_connected hconn x)

private lemma dist_fiber_card_le {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) (y : V) (B : Finset V) (t : ℕ) :
    {z ∈ B | G.dist y z = t}.card ≤ vertexPositionNum G y := by
  classical
  refine ((isVertexPositionSet_edist_eq G y (t : ℕ∞)).mono fun z hz ↦ ?_).card_le_vertexPositionNum
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
  rw [← (hconn y z).coe_dist_eq_edist, hz.2]

/-- Lemma 2.5: In a connected finite graph of order `n`,
`n - 1 ≤ p_x(G) * \mathrm{e}(x)`. -/
theorem card_sub_one_le_vertexPositionNum_mul_eccent {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) (x : V) :
    Fintype.card V - 1 ≤ vertexPositionNum G x * (G.eccent x).toNat := by
  classical
  set e := (G.eccent x).toNat
  have hmaps : ∀ v ∈ Finset.univ.erase x, G.dist x v ∈ Finset.Icc 1 e := fun v hv ↦
    Finset.mem_Icc.mpr ⟨hconn.pos_dist_of_ne (Finset.mem_erase.mp hv).1.symm, by
      rw [← ENat.natCast_le_natCast, (hconn x v).coe_dist_eq_edist,
        cast_eccent_toNat_of_connected hconn x]
      exact G.edist_le_eccent⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∑ t ∈ Finset.Icc 1 e, {v ∈ Finset.univ.erase x | G.dist x v = t}.card ≤
      ∑ _t ∈ Finset.Icc 1 e, vertexPositionNum G x :=
    Finset.sum_le_sum fun t _ ↦ dist_fiber_card_le hconn x (Finset.univ.erase x) t
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hfib
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_comm] at hle; omega

/-- Rational form of Lemma 2.5: `(n - 1) / \mathrm{e}(x) ≤ p_x(G)`.
-/
theorem card_sub_one_div_eccent_le_vertexPositionNum {G : SimpleGraph V} [Fintype V] [Nontrivial V]
    (hconn : G.Connected) (x : V) :
    ((Fintype.card V - 1 : ℕ) : ℚ) / ((G.eccent x).toNat : ℚ) ≤ vertexPositionNum G x := by
  have he_pos : 0 < (G.eccent x).toNat := Nat.pos_of_ne_zero fun h0 ↦ G.eccent_ne_zero x
    ((ENat.toNat_eq_zero.mp h0).resolve_right (eccent_ne_top_of_connected hconn x))
  rw [div_le_iff₀ (Nat.cast_pos.mpr he_pos)]
  exact_mod_cast card_sub_one_le_vertexPositionNum_mul_eccent hconn x

/-- Lemma 2.5: `n - 1 ≤ \mathrm{vp}^-(G) * \mathrm{diam}(G)`. -/
theorem card_sub_one_le_lowerVertexPositionNum_mul_diam {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] (hconn : G.Connected) :
    Fintype.card V - 1 ≤ lowerVertexPositionNum G * G.diam := by
  obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
  have he_le : (G.eccent x).toNat ≤ G.diam :=
    ENat.toNat_le_toNat G.eccent_le_ediam (G.connected_iff_ediam_ne_top.mp hconn)
  have h := card_sub_one_le_vertexPositionNum_mul_eccent hconn x
  rw [hx] at h; exact h.trans (Nat.mul_le_mul_left _ he_le)

/-- Lemma 2.5: `n - 1 ≤ \mathrm{vp}(G) * \mathrm{rad}(G).toNat`. -/
theorem card_sub_one_le_upperVertexPositionNum_mul_radius_toNat {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] (hconn : G.Connected) :
    Fintype.card V - 1 ≤ upperVertexPositionNum G * G.radius.toNat := by
  obtain ⟨x, hx⟩ := G.exists_eccent_eq_radius
  have h := card_sub_one_le_vertexPositionNum_mul_eccent hconn x
  rw [hx] at h
  exact h.trans (Nat.mul_le_mul_right _ (vertexPositionNum_le_upperVertexPositionNum G x))

/-- Lemma 2.5: `(n - 1 : ℕ∞) ≤ \mathrm{vp}(G) * \mathrm{rad}(G)`. -/
theorem card_sub_one_le_upperVertexPositionNum_mul_radius {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] (hconn : G.Connected) :
    ((Fintype.card V - 1 : ℕ) : ℕ∞) ≤ (upperVertexPositionNum G : ℕ∞) * G.radius := by
  rw [← ENat.natCast_toNat (G.radius_ne_top_iff.mpr hconn), ← Nat.cast_mul, ENat.natCast_le_natCast]
  exact card_sub_one_le_upperVertexPositionNum_mul_radius_toNat hconn

end DegreeAndEccentricityLower

/-! ### 2. Graphs with Vertex Position Number $1$ and Graph Joins (Corollaries 2.6–2.7) -/

section PathAndJoin

/-- For any nonempty path graph `P_{n+1}`, `\mathrm{vp}^-(P_{n+1}) = 1`. -/
theorem lowerVertexPositionNum_pathGraph (n : ℕ) :
    lowerVertexPositionNum (pathGraph (n + 1)) = 1 := by
  apply le_antisymm _ (one_le_lowerVertexPositionNum (pathGraph (n + 1)))
  let x₀ : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  refine (lowerVertexPositionNum_le_vertexPositionNum (pathGraph (n + 1)) x₀).trans ?_
  obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq (pathGraph (n + 1)) x₀
  rw [← hcard, Finset.card_le_one]; intro a ha b hb
  rcases le_total a b with hab | hba
  · obtain ⟨p, hp⟩ := ((connected_pathGraph_add_one n) x₀ b).exists_walk_length_eq_dist
    exact hS hb (Walk.isGeodesic_iff.mpr hp)
      (Walk.mem_support_hasse_of_ge_of_le (Fin (n + 1)) p (Fin.zero_le a) hab) ha
  · obtain ⟨p, hp⟩ := ((connected_pathGraph_add_one n) x₀ a).exists_walk_length_eq_dist
    exact (hS ha (Walk.isGeodesic_iff.mpr hp)
      (Walk.mem_support_hasse_of_ge_of_le (Fin (n + 1)) p (Fin.zero_le b) hba) hb).symm

private lemma diam_le_card_sub_one_of_connected {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Nonempty V] (hconn : G.Connected) : G.diam ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hlen : p.length + 1 ≤ Fintype.card V := by
    simpa [List.toFinset_card_of_nodup hp_path.support_nodup] using
      Finset.card_le_univ p.support.toFinset
  omega

private lemma walk_getVert_dist_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction p with
  | nil =>
    intro i j hij hj; simp only [Walk.length_nil, Nat.le_zero] at hj; subst hj
    have hi : i = 0 := by omega
    subst hi; simp
  | @cons a b c hadj q ih =>
    intro i j hij hj; cases i with
    | zero => cases j with
      | zero => simp
      | succ j' =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ, Nat.sub_zero]
        have h1 := dist_eq_one_iff_adj.mpr hadj
        have h2 : G.dist b (q.getVert j') ≤ j' := by
          simpa using ih (Nat.zero_le j') (by simpa using hj)
        have htri := hadj.reachable.dist_triangle_left (q.getVert j'); omega
    | succ i' => cases j with
      | zero => omega
      | succ j' =>
        simp only [Walk.getVert_cons_succ, Nat.succ_sub_succ]
        exact ih (Nat.succ_le_succ_iff.mp hij) (by simpa using hj)

/-- Corollary 2.6 (, part 1): A nonempty connected finite graph `G` satisfies
`\mathrm{vp}^-(G) = 1` if and only if `G` is isomorphic to a path graph. -/
theorem lowerVertexPositionNum_eq_one_iff_iso_pathGraph {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Nonempty V] (hconn : G.Connected) :
    lowerVertexPositionNum G = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · rcases subsingleton_or_nontrivial V with _ | _
    · refine ⟨{ toEquiv := Fintype.equivFin V, map_rel_iff' := fun {a b} ↦ ?_ }⟩
      obtain rfl : a = b := Subsingleton.elim a b; simp
    · have hdiam_eq : G.diam = Fintype.card V - 1 := le_antisymm
        (diam_le_card_sub_one_of_connected hconn)
        (by simpa [h] using card_sub_one_le_lowerVertexPositionNum_mul_diam hconn)
      obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
      obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
      have hplen : p.length = Fintype.card V - 1 := by omega
      let f : pathGraph (Fintype.card V) →g G :=
        { toFun := fun i ↦ p.getVert i.val
          map_rel' := fun {i j} hadj ↦ by
            rw [pathGraph_adj] at hadj; rcases hadj with h1 | h1
            · have hs := p.adj_getVert_succ (by omega : i.val < p.length); rwa [h1] at hs
            · have hs := p.adj_getVert_succ (by omega : j.val < p.length)
              rw [h1] at hs; exact hs.symm }
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        have h1 : p.support[i.val]'(by simp; omega) = p.support[j.val]'(by simp; omega) := by
          simpa [f, Walk.getVert_eq_support_getElem p (by omega : i.val ≤ p.length),
            Walk.getVert_eq_support_getElem p (by omega : j.val ≤ p.length)] using hij
        exact Fin.ext ((hp_path.support_nodup.getElem_inj_iff).mp h1)
      let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩)
      refine ⟨Iso.symm { toEquiv := e, map_rel_iff' := fun {i j} ↦
        ⟨fun hadj ↦ ?_, fun hadj ↦ f.map_rel hadj⟩ }⟩
      wlog hij : i.val ≤ j.val generalizing i j
      · exact (this hadj.symm (le_of_not_ge hij)).symm
      have hne : i.val ≠ j.val := fun h_eq ↦ G.loopless.irrefl _ ((Fin.ext h_eq) ▸ hadj)
      have h0i : G.dist u (e i) ≤ i.val := by
        simpa [e, f] using walk_getVert_dist_le p (Nat.zero_le i.val) (by omega : i.val ≤ p.length)
      have hjv : G.dist (e j) v ≤ p.length - j.val := by
        simpa [e, f, Walk.getVert_length] using
          walk_getVert_dist_le p (by omega : j.val ≤ p.length) (le_refl p.length)
      have htri : G.dist u v ≤ G.dist u (e i) + G.dist (e i) (e j) + G.dist (e j) v :=
        (hconn.dist_triangle).trans (Nat.add_le_add_right hconn.dist_triangle _)
      rw [huv, hdiam_eq, ← hplen, dist_eq_one_iff_adj.mpr hadj] at htri; rw [pathGraph_adj]; omega
  · rw [iso_lowerVertexPositionNum_eq e]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero V _ _)
    let iso : pathGraph (Fintype.card V) ≃g pathGraph (m + 1) :=
      { toEquiv := finCongr hm, map_rel_iff' := by simp [pathGraph_adj] }
    rw [iso_lowerVertexPositionNum_eq iso]; exact lowerVertexPositionNum_pathGraph m

/-- Corollary 2.6 (, part 2): A nonempty connected finite graph `G` satisfies
`\mathrm{vp}(G) = 1` if and only if `|V(G)| = 1` or `|V(G)| = 2`. -/
theorem upperVertexPositionNum_eq_one_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [Nonempty V]
    (hconn : G.Connected) :
    upperVertexPositionNum G = 1 ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases subsingleton_or_nontrivial V with _ | _
    · let _ : Unique V := ⟨⟨Classical.ofNonempty⟩, fun a ↦ Subsingleton.elim a _⟩
      exact Or.inl Fintype.card_unique
    · right
      have hmax : G.maxDegree ≤ 1 := h ▸ maxDegree_le_upperVertexPositionNum G
      have hrad_le_one : G.radius ≤ 1 := by
        obtain ⟨u⟩ := ‹Nonempty V›
        refine G.radius_le_eccent.trans ((G.eccent_le_iff u 1).mpr fun v ↦ ?_)
        by_contra! hgt
        obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
        have h2 : 2 ≤ p.length := by
          rw [hp_len]
          exact Nat.succ_le_of_lt (Nat.cast_lt.mp (by rwa [(hconn u v).coe_dist_eq_edist]))
        let w := p.getVert 1
        have hadj_uw : G.Adj u w := by simpa [w] using p.adj_getVert_succ (by omega : 0 < p.length)
        have hadj_wv : G.Adj w (p.getVert 2) := p.adj_getVert_succ (by omega : 1 < p.length)
        have hne_uv2 : u ≠ p.getVert 2 := fun heq ↦ by
          have h0 : p.support[0]'(by simp) = p.support[2]'(by simp; omega) := by
            simpa [Walk.getVert_eq_support_getElem p (by omega : 0 ≤ p.length),
              Walk.getVert_eq_support_getElem p (by omega : 2 ≤ p.length)] using heq
          have := (hp_path.support_nodup.getElem_inj_iff).mp h0; omega
        have hsub2 : ({u, p.getVert 2} : Finset V) ⊆ G.neighborFinset w := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]; rcases hz with rfl | rfl
          · exact hadj_uw.symm
          · exact hadj_wv
        have hdeg2 : 2 ≤ G.degree w := by
          rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne_uv2]
          exact Finset.card_le_card hsub2
        have := (G.degree_le_maxDegree w).trans hmax; omega
      have hcard_le : Fintype.card V - 1 ≤ 1 := Nat.cast_le.mp
        ((card_sub_one_le_upperVertexPositionNum_mul_radius hconn).trans
          (by simpa [h] using hrad_le_one))
      have hcard_ge : 2 ≤ Fintype.card V := Fintype.one_lt_card
      omega
  · obtain ⟨x⟩ := ‹Nonempty V›
    have h1_le : 1 ≤ upperVertexPositionNum G :=
      (one_le_vertexPositionNum G x).trans (vertexPositionNum_le_upperVertexPositionNum G x)
    rcases h with h1 | h2
    · exact le_antisymm ((upperVertexPositionNum_le_card G).trans_eq h1) h1_le
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact le_antisymm (Finset.sup_le fun y _ ↦
        (vertexPositionNum_le_card_sub_one_of_connected hconn y).trans (by omega)) h1_le

private lemma edist_completeJoin_inl_inl_of_not_adj {V₁ V₂ : Type*} [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x u : V₁} (hux : u ≠ x) (hnadj : ¬ G₁.Adj x u) :
    (G₁.completeJoin G₂).edist (.inl x) (.inl u) = 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  apply le_antisymm
  · let p : (G₁.completeJoin G₂).Walk (.inl x) (.inl u) :=
      Walk.cons (completeJoin_adj_inl_inr G₁ G₂ x v₀)
        (Walk.cons (completeJoin_adj_inr_inl G₁ G₂ v₀ u) Walk.nil)
    simpa [p] using p.edist_le
  · refine le_iInf fun p ↦ Nat.cast_le.mpr ?_; by_contra! hlt
    rcases p with _ | ⟨hadj1, _ | _⟩
    · exact hux rfl
    · exact hnadj hadj1
    · simp at hlt

private lemma card_joinNbrUnion {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) [Fintype V₁]
    [DecidableRel G₁.Adj] [Fintype V₂] (x : V₁) :
    let := Classical.decEq V₁; let := Classical.decEq V₂
    ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V₁ ⊕ V₂)) ∪
      (G₁.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩).card =
      Fintype.card V₂ + G₁.degree x := by
  classical
  have hdisj : Disjoint (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V₁ ⊕ V₂))
      ((G₁.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩) :=
    Finset.disjoint_left.mpr fun _ hR hL ↦ by
      rcases Finset.mem_map.mp hR with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hL with ⟨_, _, h⟩; cases h
  convert Finset.card_union_of_disjoint hdisj using 2
  · simp
  · simp [card_neighborFinset_eq_degree]

private lemma card_add_maxDegree_le_upperVertexPositionNum_completeJoin {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Nonempty V₁]
    [DecidableRel G₁.Adj] [Fintype V₂] :
    Fintype.card V₂ + G₁.maxDegree ≤ upperVertexPositionNum (G₁.completeJoin G₂) := by
  classical
  obtain ⟨x, hx⟩ := G₁.exists_maximal_degree_vertex
  let S_U : Finset (V₁ ⊕ V₂) := (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) ∪
    (G₁.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩
  have hpos : IsVertexPositionSet (G₁.completeJoin G₂) (.inl x) (S_U : Set _) := by
    refine (isVertexPositionSet_edist_eq (G₁.completeJoin G₂) (.inl x) 1).mono fun z hz ↦ ?_
    rw [Finset.coe_union, Set.mem_union] at hz; rcases hz with hzR | hzL
    · obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hzR)
      exact edist_eq_one_iff_adj.mpr (completeJoin_adj_inl_inr G₁ G₂ x v)
    · obtain ⟨u, huN, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hzL)
      exact edist_eq_one_iff_adj.mpr
        ((completeJoin_adj_inl G₁ G₂ x u).mpr ((mem_neighborFinset G₁ x u).mp huN))
  have hcardU : S_U.card = Fintype.card V₂ + G₁.degree x := by
    convert card_joinNbrUnion (V₂ := V₂) G₁ x
  rw [hx, ← hcardU]
  exact hpos.card_le_vertexPositionNum.trans (vertexPositionNum_le_upperVertexPositionNum _ _)

private def completeJoin_swap_iso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.completeJoin G₂ ≃g G₂.completeJoin G₁ where
  toEquiv := Equiv.sumComm V₁ V₂
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp

private lemma vertexPositionNum_completeJoin_inl_le {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (x : V₁) :
    vertexPositionNum (G₁.completeJoin G₂) (.inl x) ≤
      max (Fintype.card V₁ + G₂.maxDegree) (Fintype.card V₂ + G₁.maxDegree) := by
  classical
  let J := G₁.completeJoin G₂
  obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq J (.inl x)
  rw [← hScard]
  by_cases hexR : ∃ v : V₂, (.inr v : V₁ ⊕ V₂) ∈ S
  · obtain ⟨v₀, hv₀⟩ := hexR
    have hx_notMem : (.inl x : V₁ ⊕ V₂) ∉ S :=
      hS.not_mem_self (completeJoin_adj_inl_inr G₁ G₂ x v₀).reachable hv₀ (by simp)
    have hsub : S ⊆ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) ∪
        (G₁.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := fun z hz ↦ by
      cases z with
      | inr v => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      | inl u =>
        refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u, ?_, rfl⟩)
        rw [mem_neighborFinset]; have hux : u ≠ x := fun heq ↦ hx_notMem (heq ▸ hz)
        by_contra hnadj
        let p : J.Walk (.inl x) (.inl u) :=
          Walk.cons (completeJoin_adj_inl_inr G₁ G₂ x v₀)
            (Walk.cons (completeJoin_adj_inr_inl G₁ G₂ v₀ u) Walk.nil)
        have hp_geo : p.IsGeodesic := (Walk.isGeodesic_iff_edist p).mpr
          (edist_completeJoin_inl_inl_of_not_adj G₁ G₂ hux hnadj).symm
        nomatch hS hz hp_geo (by simp [p]) hv₀
    have hcardU : ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V₁ ⊕ V₂)) ∪
        (G₁.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩).card =
        Fintype.card V₂ + G₁.degree x := by
      convert card_joinNbrUnion (V₂ := V₂) G₁ x
    have hle := (Finset.card_le_card hsub).trans_eq hcardU
    exact (hle.trans (Nat.add_le_add_left (G₁.degree_le_maxDegree x) _)).trans (le_max_right _ _)
  · push Not at hexR
    have hsub : S ⊆ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := fun z hz ↦ by
      cases z with
      | inl u => exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
      | inr v => exact (hexR v hz).elim
    exact ((Finset.card_le_card hsub).trans (by simp)).trans
      ((Nat.le_add_right _ _).trans (le_max_left _ _))

/-- Corollary 2.7 (line 543): For nonempty finite graphs `G₁` and `G₂`, the vertex position number
of the join `G₁ ∨ G₂` equals `max (|V(G₁)| + \Delta(G₂)) (|V(G₂)| + \Delta(G₁))`. -/
theorem upperVertexPositionNum_completeJoin {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Nonempty V₁]
    [DecidableRel G₁.Adj] [Fintype V₂] [Nonempty V₂] [DecidableRel G₂.Adj] :
    upperVertexPositionNum (G₁.completeJoin G₂) =
      max (Fintype.card V₁ + G₂.maxDegree) (Fintype.card V₂ + G₁.maxDegree) := by
  apply le_antisymm
  · refine Finset.sup_le fun z _ ↦ ?_
    cases z with
    | inl x => exact vertexPositionNum_completeJoin_inl_le G₁ G₂ x
    | inr y =>
      rw [iso_vertexPositionNum_eq (completeJoin_swap_iso G₁ G₂) (.inr y)]
      simpa [completeJoin_swap_iso, max_comm] using vertexPositionNum_completeJoin_inl_le G₂ G₁ y
  · refine max_le ?_ (card_add_maxDegree_le_upperVertexPositionNum_completeJoin G₁ G₂)
    rw [iso_upperVertexPositionNum_eq (completeJoin_swap_iso G₁ G₂)]
    exact card_add_maxDegree_le_upperVertexPositionNum_completeJoin G₂ G₁

end PathAndJoin

/-! ### 3. Maximum-Degree Lower Bounds and Tightness Witnesses (Theorem 2.8, Figure 2.3) -/

section DegreeLowerAndWitnesses

private lemma dist_eq_succ_of_ne_and_inf_neighbor {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (hyx : y ≠ x)
    (hne : (G.neighborFinset x).Nonempty) :
    G.dist y x = (G.neighborFinset x).inf' hne (fun w ↦ G.dist y w) + 1 := by
  set r := (G.neighborFinset x).inf' hne (fun w ↦ G.dist y w)
  obtain ⟨w₀, hw₀N, hw₀_dist⟩ := Finset.exists_mem_eq_inf' hne (fun w ↦ G.dist y w)
  have hle : G.dist y x ≤ r + 1 := (hconn.dist_triangle).trans (by
    rw [hw₀_dist.symm, dist_eq_one_iff_adj.mpr ((mem_neighborFinset G x w₀).mp hw₀N).symm])
  have hge : r + 1 ≤ G.dist y x := by
    obtain ⟨p, hp⟩ := (hconn y x).exists_walk_length_eq_dist
    obtain ⟨z, hadj, q, rfl⟩ :
        ∃ (z : V) (hadj : G.Adj z x) (q : G.Walk y z), p = q.concat hadj := by
      cases p using Walk.concatRec with
      | Hnil => exact (hyx rfl).elim
      | Hconcat q hadj _ => exact ⟨_, hadj, q, rfl⟩
    have hr_le := Finset.inf'_le (fun w ↦ G.dist y w) ((mem_neighborFinset G x z).mpr hadj.symm)
    have hz_le := dist_le q
    rw [← hp, Walk.length_concat]; omega
  omega

/-- Theorem 2.8 (line 550, part 1): For every connected finite graph `G`,
`\Delta(G) + 1 ≤ 3 * \mathrm{vp}^-(G)`. -/
theorem maxDegree_add_one_le_three_mul_lowerVertexPositionNum {V : Type*} {G : SimpleGraph V}
    [Fintype V] [Nonempty V] [DecidableRel G.Adj] (hconn : G.Connected) :
    G.maxDegree + 1 ≤ 3 * lowerVertexPositionNum G := by
  classical
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  obtain ⟨y, hy⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
  rw [hx, ← hy]
  by_cases hdeg0 : G.degree x = 0
  · have := one_le_vertexPositionNum G y; omega
  · have hne : (G.neighborFinset x).Nonempty :=
      Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega)
    by_cases hyx : y = x
    · subst hyx; have := degree_le_vertexPositionNum G y; omega
    · set r := (G.neighborFinset x).inf' hne (fun w ↦ G.dist y w)
      have hdyx : G.dist y x = r + 1 := dist_eq_succ_of_ne_and_inf_neighbor hconn hyx hne
      let B : Finset V := insert x (G.neighborFinset x)
      have hB_card : B.card = G.degree x + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
          card_neighborFinset_eq_degree]
      have hmaps : ∀ z ∈ B, G.dist y z ∈ Finset.Icc r (r + 2) := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hzN
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hr_le := Finset.inf'_le (fun w ↦ G.dist y w) hzN
          have htri : G.dist y z ≤ G.dist y x + G.dist x z := hconn.dist_triangle
          rw [hdyx, dist_eq_one_iff_adj.mpr ((mem_neighborFinset G x z).mp hzN)] at htri
          exact Finset.mem_Icc.mpr ⟨hr_le, by omega⟩
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      have hle : ∑ t ∈ Finset.Icc r (r + 2), {z ∈ B | G.dist y z = t}.card ≤
          ∑ _t ∈ Finset.Icc r (r + 2), vertexPositionNum G y :=
        Finset.sum_le_sum fun t _ ↦ dist_fiber_card_le hconn y B t
      rw [hB_card] at hfib
      rw [Finset.sum_const, Nat.card_Icc, show r + 2 + 1 - r = 3 by omega, smul_eq_mul,
        mul_comm] at hle; omega

private lemma coloring_two_eq_iff_even_walk {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    c u = c v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b d hadj q ih =>
    have hne := Fin.val_ne_of_ne (c.valid hadj)
    have ha := (c a).isLt; have hb := (c b).isLt; have hd := (c d).isLt
    rw [Walk.length_cons, Nat.even_add_one, ← ih, Fin.ext_iff, Fin.ext_iff]; omega

/-- Theorem 2.8 (line 550, part 2): For every connected bipartite finite graph `G`,
`\Delta(G) ≤ 2 * \mathrm{vp}^-(G)`. -/
theorem maxDegree_le_two_mul_lowerVertexPositionNum_of_colorable {V : Type*} {G : SimpleGraph V}
    [Fintype V] [Nonempty V] [DecidableRel G.Adj] (hconn : G.Connected) (hcol : G.Colorable 2) :
    G.maxDegree ≤ 2 * lowerVertexPositionNum G := by
  classical
  obtain ⟨c⟩ := hcol
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  obtain ⟨y, hy⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
  rw [hx, ← hy]
  by_cases hdeg0 : G.degree x = 0
  · omega
  · have hne : (G.neighborFinset x).Nonempty :=
      Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega)
    by_cases hyx : y = x
    · subst hyx; have := degree_le_vertexPositionNum G y; omega
    · set r := (G.neighborFinset x).inf' hne (fun w ↦ G.dist y w)
      have hdyx : G.dist y x = r + 1 := dist_eq_succ_of_ne_and_inf_neighbor hconn hyx hne
      obtain ⟨w₀, hw₀N, hw₀_dist⟩ := Finset.exists_mem_eq_inf' hne (fun w ↦ G.dist y w)
      have hmaps : ∀ w ∈ G.neighborFinset x, G.dist y w ∈ ({r, r + 2} : Finset ℕ) := by
        intro w hwN
        have hadj : G.Adj x w := (mem_neighborFinset G x w).mp hwN
        have hadj₀ : G.Adj x w₀ := (mem_neighborFinset G x w₀).mp hw₀N
        have hr_le := Finset.inf'_le (fun u ↦ G.dist y u) hwN
        have htri : G.dist y w ≤ G.dist y x + G.dist x w := hconn.dist_triangle
        rw [hdyx, dist_eq_one_iff_adj.mpr hadj] at htri
        have hc_eq : c w = c w₀ := by
          have h1 := Fin.val_ne_of_ne (c.valid hadj); have h2 := Fin.val_ne_of_ne (c.valid hadj₀)
          have hx_lt := (c x).isLt; have hw_lt := (c w).isLt; have hw₀_lt := (c w₀).isLt
          exact Fin.ext (by omega)
        have hpar : Even (G.dist y w) ↔ Even r := by
          obtain ⟨p, hp⟩ := (hconn y w).exists_walk_length_eq_dist
          obtain ⟨p₀, hp₀⟩ := (hconn y w₀).exists_walk_length_eq_dist
          dsimp only [r]; rw [← hp, hw₀_dist, ← hp₀, ← coloring_two_eq_iff_even_walk c p,
            ← coloring_two_eq_iff_even_walk c p₀, hc_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : G.dist y w = r
        · exact Or.inl h1
        · right
          have hne_succ : G.dist y w ≠ r + 1 := fun heq ↦ by
            rw [heq, Nat.even_add_one] at hpar; exact iff_not_self hpar.symm
          omega
      have hfib := Finset.card_eq_sum_card_fiberwise hmaps
      have hle : ∑ t ∈ ({r, r + 2} : Finset ℕ), {w ∈ G.neighborFinset x | G.dist y w = t}.card ≤
          ∑ _t ∈ ({r, r + 2} : Finset ℕ), vertexPositionNum G y :=
        Finset.sum_le_sum fun t _ ↦ dist_fiber_card_le hconn y (G.neighborFinset x) t
      rw [card_neighborFinset_eq_degree] at hfib
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
      have hcard_pair : ({r, r + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      nlinarith

/-- Adjacency predicate for the left 14-vertex graph in Figure 2.3. -/
def fig23LeftAdj (u v : Fin 14) : Bool :=
  (u != v) && ((u == 0 && 2 ≤ v.val) || (v == 0 && 2 ≤ u.val) ||
    (u == 1 && 2 ≤ v.val && v.val < 6) || (v == 1 && 2 ≤ u.val && u.val < 6) ||
    (2 ≤ u.val && u.val < 10 && v.val == u.val + 4) ||
    (2 ≤ v.val && v.val < 10 && u.val == v.val + 4))

/-- Left 14-vertex tightness witness from Figure 2.3:
vertex `0` has degree `12`, vertex `1` is adjacent to `{2, 3, 4, 5}`, and `2 + i — 6 + i — 10 + i`
forms four paths of length `2` (`i = 0, 1, 2, 3`). -/
def fig23LeftGraph : SimpleGraph (Fin 14) where
  Adj u v := fig23LeftAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig23LeftGraph : DecidableRel fig23LeftGraph.Adj :=
  fun _ _ ↦ Bool.decEq _ true

/-- The left graph of Figure 2.3 is connected. -/
theorem fig23LeftGraph_connected : fig23LeftGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 14, fig23LeftGraph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w; fin_cases w <;> first
    | exact Reachable.refl _ | exact Adj.reachable (by decide)
    | exact (Adj.reachable (show fig23LeftGraph.Adj 0 2 by decide)).trans
        (Adj.reachable (show fig23LeftGraph.Adj 2 1 by decide))

/-- The left graph of Figure 2.3 has maximum degree `12`. -/
theorem fig23LeftGraph_maxDegree : fig23LeftGraph.maxDegree = 12 := by decide

private lemma fig23LeftGraph_edist_one_eq_three {c : Fin 14}
    (hc : c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13) : fig23LeftGraph.edist 1 c = 3 := by
  let w3 {a b d : Fin 14} (h1 : fig23LeftGraph.Adj 1 a) (h2 : fig23LeftGraph.Adj a b)
      (h3 : fig23LeftGraph.Adj b d) : fig23LeftGraph.Walk 1 d :=
    Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  apply le_antisymm
  · rcases hc with rfl | rfl | rfl | rfl
    · let p : fig23LeftGraph.Walk 1 10 := w3 (a := 2) (b := 6) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
    · let p : fig23LeftGraph.Walk 1 11 := w3 (a := 3) (b := 7) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
    · let p : fig23LeftGraph.Walk 1 12 := w3 (a := 4) (b := 8) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
    · let p : fig23LeftGraph.Walk 1 13 := w3 (a := 5) (b := 9) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
  · refine le_iInf fun p ↦ Nat.cast_le.mpr ?_; by_contra! hlt
    rcases p with _ | @⟨_, z, _, h1, _ | @⟨_, _, _, h2, _ | _⟩⟩
    · rcases hc with h | h | h | h <;> cases h
    · rcases hc with rfl | rfl | rfl | rfl <;> revert h1 <;> decide
    · rcases hc with rfl | rfl | rfl | rfl <;> fin_cases z <;> revert h1 h2 <;> decide
    · simp only [Walk.length_cons] at hlt; omega

private lemma fig23LeftGraph_triple_le {S : Finset (Fin 14)}
    (hS : IsVertexPositionSet fig23LeftGraph 1 (S : Set (Fin 14))) {a b c : Fin 14}
    (hadj : fig23LeftGraph.Adj 1 a ∧ fig23LeftGraph.Adj a b ∧ fig23LeftGraph.Adj b c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) (hc : c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13) :
    (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (if c ∈ S then 1 else 0) ≤ 1 := by
  obtain ⟨h1a, hab, hbc, hab_ne, hac_ne, hbc_ne⟩ := hadj
  let p : fig23LeftGraph.Walk 1 c := Walk.cons h1a (Walk.cons hab (Walk.cons hbc Walk.nil))
  have hp_geo : p.IsGeodesic :=
    (Walk.isGeodesic_iff_edist p).mpr (fig23LeftGraph_edist_one_eq_three hc).symm
  have hpab_geo : (Walk.cons h1a (Walk.cons hab Walk.nil) : fig23LeftGraph.Walk 1 b).IsGeodesic :=
    hp_geo.of_isSubwalk (Walk.isSubwalk_of_append_left rfl)
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hcS : c ∈ S <;>
    simp only [ha, hb, hcS, ↓reduceIte] <;> try omega
  · exact absurd (hS hb hpab_geo (by simp) ha) hab_ne
  · exact absurd (hS hb hpab_geo (by simp) ha) hab_ne
  · exact absurd (hS hcS hp_geo (by simp [p]) ha) hac_ne
  · exact absurd (hS hcS hp_geo (by simp [p]) hb) hbc_ne

/-- The left graph of Figure 2.3 attains `\mathrm{vp}^-(G) = 5 = \lceil (12 + 1)/3 \rceil`. -/
theorem fig23LeftGraph_lowerVertexPositionNum : lowerVertexPositionNum fig23LeftGraph = 5 := by
  apply le_antisymm
  · refine (lowerVertexPositionNum_le_vertexPositionNum fig23LeftGraph 1).trans ?_
    obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq fig23LeftGraph 1
    rw [← hcard]
    by_cases h1S : (1 : Fin 14) ∈ S
    · exact (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr (by_contra fun hz1 ↦
        hS.not_mem_self (fig23LeftGraph_connected 1 z) hz hz1 h1S)).trans (by simp)
    · have h0 := fig23LeftGraph_triple_le hS (a := 2) (b := 6) (c := 10) (by decide) (by simp)
      have h1 := fig23LeftGraph_triple_le hS (a := 3) (b := 7) (c := 11) (by decide) (by simp)
      have h2 := fig23LeftGraph_triple_le hS (a := 4) (b := 8) (c := 12) (by decide) (by simp)
      have h3 := fig23LeftGraph_triple_le hS (a := 5) (b := 9) (c := 13) (by decide) (by simp)
      have h0_le : (if (0 : Fin 14) ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rw [show S.card = ∑ z : Fin 14, if z ∈ S then 1 else 0 by simp [Finset.sum_ite_mem]]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.reduceSucc, add_zero,
        h1S, ↓reduceIte]; omega
  · have hbound := maxDegree_add_one_le_three_mul_lowerVertexPositionNum fig23LeftGraph_connected
    rw [fig23LeftGraph_maxDegree] at hbound; omega

/-- Adjacency predicate for the right 10-vertex bipartite graph in Figure 2.3. -/
def fig23RightAdj (u v : Fin 10) : Bool :=
  (u != v) && ((u == 0 && 2 ≤ v.val) || (v == 0 && 2 ≤ u.val) ||
    (u == 1 && 2 ≤ v.val && v.val < 6) || (v == 1 && 2 ≤ u.val && u.val < 6))

/-- Right 10-vertex bipartite tightness witness from Figure 2.3:
hub `0` has degree `8` (adjacent to `2..9`), vertex `1` has degree `4` (adjacent to `2..5`),
and `{0, 1}` vs `{2..9}` is a proper 2-coloring. -/
def fig23RightGraph : SimpleGraph (Fin 10) where
  Adj u v := fig23RightAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig23RightGraph : DecidableRel fig23RightGraph.Adj :=
  fun _ _ ↦ Bool.decEq _ true

/-- The right graph of Figure 2.3 is connected. -/
theorem fig23RightGraph_connected : fig23RightGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin 10, fig23RightGraph.Reachable 0 w from (h0 u).symm.trans (h0 v)
  intro w; fin_cases w <;> first
    | exact Reachable.refl _ | exact Adj.reachable (by decide)
    | exact (Adj.reachable (show fig23RightGraph.Adj 0 2 by decide)).trans
        (Adj.reachable (show fig23RightGraph.Adj 2 1 by decide))

/-- The right graph of Figure 2.3 is bipartite (`2`-colorable). -/
theorem fig23RightGraph_colorable_two : fig23RightGraph.Colorable 2 :=
  ⟨Coloring.mk (fun u ↦ if u.val < 2 then 0 else 1) (by decide)⟩

/-- The right graph of Figure 2.3 has maximum degree `8`. -/
theorem fig23RightGraph_maxDegree : fig23RightGraph.maxDegree = 8 := by decide

private lemma fig23RightGraph_edist_one_eq_three {d : Fin 10}
    (hd : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) : fig23RightGraph.edist 1 d = 3 := by
  let w3 {a b e : Fin 10} (h1 : fig23RightGraph.Adj 1 a) (h2 : fig23RightGraph.Adj a b)
      (h3 : fig23RightGraph.Adj b e) : fig23RightGraph.Walk 1 e :=
    Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  apply le_antisymm
  · rcases hd with rfl | rfl | rfl | rfl
    · let p : fig23RightGraph.Walk 1 6 := w3 (a := 2) (b := 0) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
    · let p : fig23RightGraph.Walk 1 7 := w3 (a := 2) (b := 0) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
    · let p : fig23RightGraph.Walk 1 8 := w3 (a := 2) (b := 0) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
    · let p : fig23RightGraph.Walk 1 9 := w3 (a := 2) (b := 0) (by decide) (by decide) (by decide)
      exact p.edist_le.trans (by simp [p, w3])
  · refine le_iInf fun p ↦ Nat.cast_le.mpr ?_; by_contra! hlt
    rcases p with _ | @⟨_, z, _, h1, _ | @⟨_, _, _, h2, _ | _⟩⟩
    · rcases hd with h | h | h | h <;> cases h
    · rcases hd with rfl | rfl | rfl | rfl <;> revert h1 <;> decide
    · rcases hd with rfl | rfl | rfl | rfl <;> fin_cases z <;> revert h1 h2 <;> decide
    · simp only [Walk.length_cons] at hlt; omega

private lemma fig23RightGraph_pair_le {S : Finset (Fin 10)}
    (hS : IsVertexPositionSet fig23RightGraph 1 (S : Set (Fin 10))) {f d : Fin 10}
    (hadj : fig23RightGraph.Adj 1 f ∧ fig23RightGraph.Adj f 0 ∧ fig23RightGraph.Adj 0 d ∧ f ≠ d)
    (hd : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) :
    (if f ∈ S then 1 else 0) + (if d ∈ S then 1 else 0) ≤ 1 := by
  obtain ⟨h1f, hf0, h0d, hfd_ne⟩ := hadj
  let p : fig23RightGraph.Walk 1 d := Walk.cons h1f (Walk.cons hf0 (Walk.cons h0d Walk.nil))
  have hp_geo : p.IsGeodesic :=
    (Walk.isGeodesic_iff_edist p).mpr (fig23RightGraph_edist_one_eq_three hd).symm
  by_cases hf : f ∈ S <;> by_cases hdS : d ∈ S <;>
    simp only [hf, hdS, ↓reduceIte] <;> try omega
  exact absurd (hS hdS hp_geo (by simp [p]) hf) hfd_ne

/-- The right bipartite graph of Figure 2.3 attains `\mathrm{vp}^-(G) = 4 = 8 / 2`. -/
theorem fig23RightGraph_lowerVertexPositionNum : lowerVertexPositionNum fig23RightGraph = 4 := by
  apply le_antisymm
  · refine (lowerVertexPositionNum_le_vertexPositionNum fig23RightGraph 1).trans ?_
    obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq fig23RightGraph 1
    rw [← hcard]
    by_cases h1S : (1 : Fin 10) ∈ S
    · exact (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr (by_contra fun hz1 ↦
        hS.not_mem_self (fig23RightGraph_connected 1 z) hz hz1 h1S)).trans (by simp)
    · by_cases h0S : (0 : Fin 10) ∈ S
      · have hsub : S ⊆ {0} := by
          intro z hz; rw [Finset.mem_singleton]; by_contra hz0
          let p : fig23RightGraph.Walk 1 6 := Walk.cons (show fig23RightGraph.Adj 1 2 by decide)
            (Walk.cons (show fig23RightGraph.Adj 2 0 by decide)
              (Walk.cons (show fig23RightGraph.Adj 0 6 by decide) Walk.nil))
          let p10 : fig23RightGraph.Walk 1 0 := Walk.cons (show fig23RightGraph.Adj 1 2 by decide)
            (Walk.cons (show fig23RightGraph.Adj 2 0 by decide) Walk.nil)
          have h10_ed : fig23RightGraph.edist 1 0 = 2 :=
            ((Walk.isGeodesic_iff_edist p10).mp (((Walk.isGeodesic_iff_edist p).mpr
              (fig23RightGraph_edist_one_eq_three (d := 6) (by simp)).symm).of_isSubwalk
              (Walk.isSubwalk_of_append_left rfl))).symm
          have hnot_f : ∀ {f : Fin 10}, fig23RightGraph.Adj 1 f → fig23RightGraph.Adj f 0 →
              f ≠ 0 → f ∉ S := fun {f} h1f hf0 hf_ne hfS ↦
            hf_ne (hS h0S ((Walk.isGeodesic_iff_edist (Walk.cons h1f (Walk.cons hf0 Walk.nil))).mpr
              h10_ed.symm) (by simp) hfS)
          have hnot_d : ∀ {d : Fin 10}, fig23RightGraph.Adj 0 d →
              (d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) → (0 : Fin 10) ≠ d → d ∉ S :=
            fun {d} h0d hd hd_ne hdS ↦
              hd_ne (hS hdS ((Walk.isGeodesic_iff_edist (Walk.cons (show fig23RightGraph.Adj 1 2
                by decide) (Walk.cons (show fig23RightGraph.Adj 2 0 by decide)
                  (Walk.cons h0d Walk.nil)))).mpr
                (by simpa using (fig23RightGraph_edist_one_eq_three hd).symm)) (by simp) h0S)
          fin_cases z <;> first
            | exact hz0 rfl | exact h1S hz
            | exact hnot_f (by decide) (by decide) (by decide) hz
            | exact hnot_d (by decide) (by simp) (by decide) hz
        exact (Finset.card_le_card hsub).trans (by simp)
      · have h0 := fig23RightGraph_pair_le hS (f := 2) (d := 6) (by decide) (by simp)
        have h1 := fig23RightGraph_pair_le hS (f := 3) (d := 7) (by decide) (by simp)
        have h2 := fig23RightGraph_pair_le hS (f := 4) (d := 8) (by decide) (by simp)
        have h3 := fig23RightGraph_pair_le hS (f := 5) (d := 9) (by decide) (by simp)
        rw [show S.card = ∑ z : Fin 10, if z ∈ S then 1 else 0 by simp [Finset.sum_ite_mem]]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.reduceSucc, add_zero,
          h0S, h1S, ↓reduceIte]; omega
  · have hbound := maxDegree_le_two_mul_lowerVertexPositionNum_of_colorable
      fig23RightGraph_connected fig23RightGraph_colorable_two
    rw [fig23RightGraph_maxDegree] at hbound; omega

end DegreeLowerAndWitnesses

/-! ### 4. Eccentricity, Radius, and Diameter Upper Bounds (Lemma 2.9, Theorem 2.10) -/

section EccentricityAndRadiusUpper

variable {V : Type*}

private lemma inter_geodesic_support_card_le_one {G : SimpleGraph V} [DecidableEq V]
    {x w : V} {p : G.Walk x w} (hp : p.IsGeodesic) {S : Finset V}
    (hS : IsVertexPositionSet G x (S : Set V)) :
    (S ∩ p.support.toFinset).card ≤ 1 := by
  rw [Finset.card_le_one]; intro a ha b hb
  rw [Finset.mem_inter, List.mem_toFinset] at ha hb
  obtain ⟨q₁, _, hq⟩ := p.mem_support_iff_exists_append.mp ha.2
  obtain ⟨r₁, _, hr⟩ := p.mem_support_iff_exists_append.mp hb.2
  have hq₁_pref : q₁.support <+: p.support := by
    rw [hq, Walk.support_append]; exact List.prefix_append _ _
  have hr₁_pref : r₁.support <+: p.support := by
    rw [hr, Walk.support_append]; exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hq₁_pref hr₁_pref with hqr | hrq
  · exact hS hb.1 (hr ▸ hp).of_append_left (hqr.subset q₁.end_mem_support) ha.1
  · exact (hS ha.1 (hq ▸ hp).of_append_left (hrq.subset r₁.end_mem_support) hb.1).symm

/-- Lemma 2.9: In a connected finite graph `G`,
`p_x(G) + \mathrm{e}(x) ≤ |V(G)|`. -/
theorem vertexPositionNum_add_eccent_le_card {G : SimpleGraph V} [Fintype V]
    (hconn : G.Connected) (x : V) :
    vertexPositionNum G x + (G.eccent x).toNat ≤ Fintype.card V := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G x
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite x
  obtain ⟨p, hp_len⟩ := (hconn x w).exists_walk_length_eq_dist
  have hp_geo : p.IsGeodesic := Walk.isGeodesic_iff.mpr hp_len
  let P : Finset V := p.support.toFinset
  have hP_card : P.card = (G.eccent x).toNat + 1 := by
    rw [List.toFinset_card_of_nodup hp_geo.isPath.support_nodup, Walk.length_support, hp_len,
      SimpleGraph.dist, hw]
  have hinter : (S ∩ P).card ≤ 1 := inter_geodesic_support_card_le_one hp_geo hS
  have hunion : (S ∪ P).card ≤ Fintype.card V := Finset.card_le_univ _
  have hie := Finset.card_union_add_card_inter S P
  omega

/-- Lemma 2.9:
`\mathrm{vp}(G) + \mathrm{rad}(G) ≤ |V(G)|`. -/
theorem upperVertexPositionNum_add_radius_le_card {G : SimpleGraph V} [Fintype V] [Nonempty V]
    (hconn : G.Connected) :
    upperVertexPositionNum G + G.radius.toNat ≤ Fintype.card V := by
  obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum G
  have hrad_le : G.radius.toNat ≤ (G.eccent x).toNat :=
    ENat.toNat_le_toNat G.radius_le_eccent (eccent_ne_top_of_connected hconn x)
  have h := vertexPositionNum_add_eccent_le_card hconn x; omega

/-- Lemma 2.9:
`\mathrm{vp}^-(G) + \mathrm{diam}(G) ≤ |V(G)|`. -/
theorem lowerVertexPositionNum_add_diam_le_card {G : SimpleGraph V} [Fintype V] [Nonempty V]
    (hconn : G.Connected) :
    lowerVertexPositionNum G + G.diam ≤ Fintype.card V := by
  obtain ⟨x, hx⟩ := G.exists_eccent_eq_ediam_of_finite
  have h1 := lowerVertexPositionNum_le_vertexPositionNum G x
  have h2 := vertexPositionNum_add_eccent_le_card hconn x
  have hdiam : G.diam = (G.eccent x).toNat := by rw [diam, hx]
  omega

/-- Theorem 2.10 (line 662): For every connected finite graph `G` with `\mathrm{rad}(G) ≥ 3`,
`\mathrm{vp}(G) + \mathrm{rad}(G) + 1 ≤ |V(G)|`. -/
theorem upperVertexPositionNum_add_radius_add_one_le_card {G : SimpleGraph V} [Fintype V]
    [Nonempty V] (hconn : G.Connected) (hrad : (3 : ℕ∞) ≤ G.radius) :
    upperVertexPositionNum G + G.radius.toNat + 1 ≤ Fintype.card V := by
  classical
  have hle := upperVertexPositionNum_add_radius_le_card hconn
  by_contra! hgt
  set R := G.radius.toNat
  have hR_cast : (R : ℕ∞) = G.radius := ENat.natCast_toNat (G.radius_ne_top_iff.mpr hconn)
  have hR3 : 3 ≤ R := Nat.cast_le.mp (hR_cast.symm ▸ hrad)
  obtain ⟨u, hu⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum G
  have hu_ecc_le := vertexPositionNum_add_eccent_le_card hconn u
  have hR_le_u : R ≤ (G.eccent u).toNat :=
    ENat.toNat_le_toNat G.radius_le_eccent (eccent_ne_top_of_connected hconn u)
  have hu_ecc : (G.eccent u).toNat = R := by omega
  obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G u
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite u
  obtain ⟨p, hp_len⟩ := (hconn u w).exists_walk_length_eq_dist
  have hp_geo : p.IsGeodesic := Walk.isGeodesic_iff.mpr hp_len
  have hplen : p.length = R := by rw [hp_len, SimpleGraph.dist, hw, hu_ecc]
  let P : Finset V := p.support.toFinset
  have hP_card : P.card = R + 1 := by
    rw [List.toFinset_card_of_nodup hp_geo.isPath.support_nodup, Walk.length_support, hplen]
  have hinter : (S ∩ P).card ≤ 1 := inter_geodesic_support_card_le_one hp_geo hS
  have hunion_le : (S ∪ P).card ≤ Fintype.card V := Finset.card_le_univ _
  have hie := Finset.card_union_add_card_inter S P
  have hunion_univ : S ∪ P = Finset.univ := Finset.eq_univ_of_card (S ∪ P) (by omega)
  let u₁ := p.getVert 1
  have hadj_uu₁ : G.Adj u u₁ := by simpa [u₁] using p.adj_getVert_succ (by omega : 0 < p.length)
  have hdist_P : ∀ k ≤ R, G.dist u₁ (p.getVert k) ≤ if k = R then R - 1 else R - 2 := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Walk.getVert_zero, show (0 : ℕ) ≠ R by omega, ↓reduceIte]
      rw [G.dist_comm, dist_eq_one_iff_adj.mpr hadj_uu₁]; omega
    · have hle_sub : G.dist u₁ (p.getVert k) ≤ k - 1 :=
        walk_getVert_dist_le p (Nat.pos_of_ne_zero hk0) (by omega : k ≤ p.length)
      split_ifs <;> omega
  have hall_le : ∀ v : V, G.dist u₁ v ≤ R - 1 := by
    intro v
    by_cases hvP : v ∈ P
    · rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hvP
      obtain ⟨k, hkv, hk_le⟩ := hvP; rw [← hkv]
      have h1 := hdist_P k (by omega); split_ifs at h1 <;> omega
    · have hvS : v ∈ S := (Finset.mem_union.mp (hunion_univ ▸ Finset.mem_univ v)).resolve_right hvP
      have hvu : v ≠ u := fun heq ↦ hvP (heq ▸ List.mem_toFinset.mpr p.start_mem_support)
      obtain ⟨q, hq_len⟩ := (hconn u v).exists_walk_length_eq_dist
      have hq_geo : q.IsGeodesic := Walk.isGeodesic_iff.mpr hq_len
      obtain ⟨z, hadj_zv, q', rfl⟩ :
          ∃ (z : V) (hadj : G.Adj z v) (q' : G.Walk u z), q = q'.concat hadj := by
        cases q using Walk.concatRec with
        | Hnil => exact (hvu rfl).elim
        | Hconcat q' hadj _ => exact ⟨_, hadj, q', rfl⟩
      have hzP : z ∈ P := (Finset.mem_union.mp (hunion_univ ▸ Finset.mem_univ z)).resolve_left
        (fun hzS ↦ hadj_zv.ne (hS hvS hq_geo (by simp) hzS))
      have hz_len_le : G.dist u z ≤ R - 1 := by
        have hdz_le := dist_le q'
        have hdv_le : G.dist u v ≤ R := by
          rw [← ENat.natCast_le_natCast, (hconn u v).coe_dist_eq_edist, ← hu_ecc,
            cast_eccent_toNat_of_connected hconn u]
          exact G.edist_le_eccent
        rw [Walk.length_concat] at hq_len; omega
      rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hzP
      obtain ⟨k, hkz, hk_le⟩ := hzP
      have hk_le_dist : k ≤ G.dist u z := by
        have hkw : G.dist z w ≤ R - k := by
          have h := walk_getVert_dist_le p hk_le (le_refl p.length)
          rw [Walk.getVert_length, hplen, hkz] at h; exact h
        have htri_uw : G.dist u w ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) w :=
          hconn.dist_triangle
        rw [← hp_len, hplen, hkz] at htri_uw; omega
      have h1 : G.dist u₁ z ≤ R - 2 := by
        rw [← hkz]; simpa [Nat.ne_of_lt (by omega : k < R)] using hdist_P k (by omega)
      have htri : G.dist u₁ v ≤ G.dist u₁ (p.getVert k) + G.dist (p.getVert k) v :=
        hconn.dist_triangle
      rw [hkz, dist_eq_one_iff_adj.mpr hadj_zv] at htri; omega
  have hecc_u₁ : G.eccent u₁ ≤ ((R - 1 : ℕ) : ℕ∞) := (G.eccent_le_iff u₁ _).mpr fun v ↦ by
    rw [← (hconn u₁ v).coe_dist_eq_edist, ENat.natCast_le_natCast]; exact hall_le v
  have hrad_le_u₁ : G.radius ≤ ((R - 1 : ℕ) : ℕ∞) := G.radius_le_eccent.trans hecc_u₁
  rw [← hR_cast, ENat.natCast_le_natCast] at hrad_le_u₁; omega

end EccentricityAndRadiusUpper

end Papers.arxiv_2209_00359

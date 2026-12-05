module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.ElimForestFinder
public import Papers.arxiv_2208_12543.VertexCoverW3
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.GetD

/-!
# Core Combinatorics and Bounded-Search-Tree Finder for `d`-Fold Vertex Cover (Section 5)

This module provides the graph-theoretic core for Section 5 of `arXiv:2208.12543`:

* `graphDFoldVertexCoverNum`: `d`-fold vertex cover number `vc_d(G)` on `Cslib.Complexity.Graph`.
* `HasDFoldVertexCoverLe.induce_subset` and `treedepth_gt_of_simplePath`: hereditary monotonicity
  of `d`-fold vertex cover and the `2 ^ t` path treedepth lower bound.
* `binCSP_dFold1_w1Hard`: `W[1]`-hardness of `BinCSP` parameterized by `vc_1(G)` (number of
  vertices), via polynomial-time reduction from `Clique`.
* `FatElimData`, `FatElimData.IsValidFor`, `FatElimData.toFatElimTree`, and
  `FatElimData.toElimForestData`: concrete flat representation of `k`-fat elimination trees.
* `solveFat` and `findFatElim`: elementary connected-obstruction bounded-search-tree algorithm
  deciding `vc_d(G) ≤ k` and outputting a valid `k`-fat elimination tree of depth `≤ d`
  (combinatorial core of Lemma `lem:fat-compute`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

/-! ### `d`-fold vertex cover on `Cslib.Complexity.Graph` and hereditary monotonicity -/

public section

/-- The `d`-fold vertex cover number `vc_d(G)` of a `Cslib.Complexity.Graph`. -/
@[expose] noncomputable def graphDFoldVertexCoverNum (d : ℕ) (G : Cslib.Complexity.Graph) : ℕ :=
  dFoldVertexCoverNum d G.induced

theorem graphDFoldVertexCoverNum_le_iff {d : ℕ} (hd : 1 ≤ d)
    {G : Cslib.Complexity.Graph} {k : ℕ} :
    graphDFoldVertexCoverNum d G ≤ k ↔ HasDFoldVertexCoverLe d G.induced k :=
  dFoldVertexCoverNum_le_iff hd

theorem graphTreedepth_le_mul_dFoldVertexCoverNum {d : ℕ} (hd : 1 ≤ d)
    (G : Cslib.Complexity.Graph) :
    graphTreedepth G ≤ d * graphDFoldVertexCoverNum d G :=
  treedepth_le_mul_dFoldVertexCoverNum hd G.induced

theorem graphDFoldVertexCoverNum_le_max_one_modToTreedepth {d : ℕ} (hd : 1 ≤ d)
    (G : Cslib.Complexity.Graph) :
    graphDFoldVertexCoverNum d G ≤ max 1 (graphModToTreedepth (d - 1) G) := by
  simpa [graphDFoldVertexCoverNum, graphModToTreedepth_eq] using
    dFoldVertexCoverNum_le_max_one_modToTreedepthNum hd G.induced

/-- Transport `HasDFoldVertexCoverLe` along an injective graph homomorphism (in particular, any
induced subgraph embedding) for `d ≥ 1`. -/
theorem HasDFoldVertexCoverLe.of_hom_injective {d : ℕ} (hd : 1 ≤ d)
    {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (f : G →g H) (hinj : Function.Injective f)
    (hH : HasDFoldVertexCoverLe d H k) : HasDFoldVertexCoverLe d G k := by
  obtain ⟨T⟩ := exists_fatElimTree_of_hasDFoldVertexCoverLe hd hH
  refine hasDFoldVertexCoverLe_of_fatElimTree ⟨{
    Node := T.Node
    nodeFinite := T.nodeFinite
    forest := T.forest
    root := T.root
    rootOf_eq := T.rootOf_eq
    depth_le := T.depth_le
    bag := fun v => T.bag (f v)
    bag_card_le := fun t => by
      have hsub : f '' ((fun v => T.bag (f v)) ⁻¹' {t}) ⊆ T.bag ⁻¹' {t} := by
        rintro _ ⟨v, hv, rfl⟩; exact hv
      calc ((fun v => T.bag (f v)) ⁻¹' {t}).ncard
          = (f '' ((fun v => T.bag (f v)) ⁻¹' {t})).ncard :=
            (Set.ncard_image_of_injective _ hinj).symm
        _ ≤ (T.bag ⁻¹' {t}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ k := T.bag_card_le t
    adj_comparable := fun hxy => T.adj_comparable (f.map_rel hxy)
  }⟩

/-- Hereditary monotonicity: `HasDFoldVertexCoverLe` passes to induced subgraphs. -/
theorem HasDFoldVertexCoverLe.induce_subset {d : ℕ} (hd : 1 ≤ d) {W : Type} [Finite W]
    {G : SimpleGraph W} {k : ℕ} {A B : Set W} (hAB : A ⊆ B)
    (hB : HasDFoldVertexCoverLe d (G.induce B) k) :
    HasDFoldVertexCoverLe d (G.induce A) k := by
  let f : G.induce A →g G.induce B :=
    ⟨fun x => ⟨x.1, hAB x.2⟩, fun h => h⟩
  exact hB.of_hom_injective hd f fun a b (h : f a = f b) =>
    Subtype.ext (congrArg (fun x : B => x.1) h)

/-- Hereditary monotonicity from a graph to any induced subgraph. -/
theorem HasDFoldVertexCoverLe.induce {d : ℕ} (hd : 1 ≤ d) {W : Type} [Finite W]
    {G : SimpleGraph W} {k : ℕ} (A : Set W) (hG : HasDFoldVertexCoverLe d G k) :
    HasDFoldVertexCoverLe d (G.induce A) k := by
  let f : G.induce A →g G := ⟨Subtype.val, fun h => h⟩
  exact hG.of_hom_injective hd f Subtype.val_injective

private lemma connectedComponent_supp_connected {W : Type} {G : SimpleGraph W}
    (C : G.ConnectedComponent) : (G.induce C.supp).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.exists_rep
  refine { preconnected := fun u v => ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  obtain ⟨w⟩ := ConnectedComponent.exact (u.2.trans v.2.symm)
  suffices h : ∀ {a b : W} (p : G.Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      (G.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from h w u.2 v.2
  intro a b p
  induction p with
  | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p ih =>
    intro hx hz
    have hy : y ∈ C.supp := (ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)).symm.trans hx
    have hadj : (G.induce C.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact hadj.reachable.trans (ih hy hz)

private lemma exists_root_treedepth_le_pred_local {W : Type} [Finite W] {G : SimpleGraph W}
    (hconn : G.Connected) {d : ℕ} (htd : treedepth G ≤ d + 1) :
    ∃ r : W, treedepth (G.induce ({r} : Set W)ᶜ) ≤ d := by
  classical
  obtain ⟨F, hFd, hFe⟩ := treedepth_le_iff.mp htd
  obtain ⟨v₀⟩ := hconn.nonempty
  let r : W := F.rootOf v₀
  have hroot_all : ∀ v : W, F.rootOf v = r := fun v => by
    obtain ⟨w⟩ := hconn v v₀
    induction w with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      rcases hFe hab with h | h
      · exact h.rootOf_eq.trans ih
      · exact h.rootOf_eq.symm.trans ih
  refine ⟨r, treedepth_le_iff.mpr ?_⟩
  let p' : ({r}ᶜ : Set W) → ({r}ᶜ : Set W) := fun x =>
    if h : F.parent x.1 = r then x else ⟨F.parent x.1, h⟩
  have hnot_root : ∀ x : ({r}ᶜ : Set W), F.parent x.1 ≠ x.1 := fun x hx =>
    x.2 ((F.rootOf_eq_self hx).symm.trans (hroot_all x.1))
  have hrank_pos : ∀ x : ({r}ᶜ : Set W), 1 ≤ F.rank x.1 := fun x =>
    Nat.pos_of_ne_zero (fun h0 => hnot_root x ((F.rank_eq_zero_iff x.1).mp h0))
  have hiter_sub : ∀ (m : ℕ) (x : ({r}ᶜ : Set W)), m < F.rank x.1 →
      (p'^[m] x).1 = F.parent^[m] x.1 := by
    intro m
    induction m with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hprev := ih x (by omega)
      set y := p'^[m] x
      have hy_rank : F.rank y.1 = F.rank x.1 - m := by rw [hprev, F.rank_iterate]
      have hpy_ne : F.parent (F.parent^[m] x.1) ≠ r := by
        intro hpr
        have hr_fix : F.parent r = r := F.parent_rootOf v₀
        have h0 : F.rank (F.parent y.1) = 0 :=
          (F.rank_eq_zero_iff _).mpr (by rw [hprev, hpr, hr_fix])
        have hdec := F.rank_parent_add_one (hnot_root y)
        omega
      simp [p', hprev, hpy_ne]
  have hroot_iter : ∀ v : W, F.parent^[F.rank v] v = F.rootOf v := fun v => by
    have h0 : F.rank (F.parent^[F.rank v] v) = 0 := by rw [F.rank_iterate]; omega
    have hfix : F.parent (F.parent^[F.rank v] v) = F.parent^[F.rank v] v :=
      (F.rank_eq_zero_iff _).mp h0
    exact (F.rootOf_eq_self hfix).symm.trans (F.rootOf_iterate (F.rank v) v)
  let F' : RootedForest ({r}ᶜ : Set W) := {
    parent := p'
    depthBound := d
    reachesRoot := fun x => by
      refine ⟨F.rank x.1 - 1, by have := F.rank_lt_depthBound x.1; have := hrank_pos x; omega, ?_⟩
      have hlt : F.rank x.1 - 1 < F.rank x.1 := by have := hrank_pos x; omega
      set y := p'^[F.rank x.1 - 1] x
      have hy_val : y.1 = F.parent^[F.rank x.1 - 1] x.1 := hiter_sub (F.rank x.1 - 1) x hlt
      have hpy : F.parent y.1 = r := by
        have hsucc : (F.rank x.1 - 1).succ = F.rank x.1 := by have := hrank_pos x; omega
        have hstep := Function.iterate_succ_apply' F.parent (F.rank x.1 - 1) x.1
        rw [hsucc] at hstep
        rw [hy_val, ← hstep, hroot_iter x.1]
        exact hroot_all x.1
      simp [p', hpy]
  }
  have hanc_lift : ∀ (a b : ({r}ᶜ : Set W)), F.IsAncestor a.1 b.1 → F'.IsAncestor a b := by
    rintro a b ⟨m, hm⟩
    have hm_le : ∃ m' < F.rank b.1, F.parent^[m'] b.1 = a.1 := by
      by_cases hlt : m < F.rank b.1
      · exact ⟨m, hlt, hm⟩
      · exfalso
        have hge : F.rank b.1 ≤ m := by omega
        rw [show m = (m - F.rank b.1) + F.rank b.1 by omega, Function.iterate_add_apply,
          hroot_iter b.1, F.iterate_parent_of_eq (F.parent_rootOf b.1)] at hm
        exact a.2 (hm.symm.trans (hroot_all b.1))
    obtain ⟨m', hm'lt, hm'eq⟩ := hm_le
    exact ⟨m', Subtype.ext ((hiter_sub m' b hm'lt).trans hm'eq)⟩
  refine ⟨F', le_rfl, fun {a b} hab => ?_⟩
  rcases hFe hab with h | h
  · exact Or.inl (hanc_lift a b h)
  · exact Or.inr (hanc_lift b a h)

/-- **Path treedepth lower bound**: if a finite graph contains a simple path on `≥ 2 ^ t` distinct
vertices, then its treedepth is strictly greater than `t`. -/
theorem treedepth_gt_of_simplePath :
    ∀ {t : ℕ} {W : Type} [Finite W] {G : SimpleGraph W} (P : List W),
      P.Nodup → 2 ^ t ≤ P.length →
      (∀ i (hi : i + 1 < P.length), G.Adj P[i] P[i + 1]) →
      t < treedepth G
  | 0, W, _, G, P, _, hlen, _ => by
      have hne : Nonempty W := by
        cases P with
        | nil => simp at hlen
        | cons v _ => exact ⟨v⟩
      by_contra hle
      have hhas : HasTreedepthLe G 0 := treedepth_le_iff.mp (by omega)
      exact (hasTreedepthLe_zero_iff.mp hhas).false hne.some
  | t + 1, W, _, G, P, hnodup, hlen, hadj => by
      by_contra hle
      have htd : treedepth G ≤ t + 1 := by omega
      have hneP : P ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      have hreach : ∀ a ∈ P, ∀ b ∈ P, G.Reachable a b := by
        have hstep : ∀ i (hi : i < P.length), G.Reachable P[0] P[i] := by
          intro i
          induction i with
          | zero => intro _; exact SimpleGraph.Reachable.refl _
          | succ i ih =>
            intro hi
            exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hadj i hi))
        intro a ha b hb
        obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
        exact (hstep ia hia).symm.trans (hstep ib hib)
      -- Restrict to the connected component containing `P`
      let C : G.ConnectedComponent := G.connectedComponentMk (P[0]'(List.length_pos_of_ne_nil hneP))
      have hP_in_C : ∀ v ∈ P, v ∈ C.supp := fun v hv =>
        ConnectedComponent.sound (hreach (P[0]'(List.length_pos_of_ne_nil hneP))
          (List.getElem_mem _) v hv).symm
      have hC_td : treedepth (G.induce C.supp) ≤ t + 1 :=
        (treedepth_induce_le G C.supp).trans htd
      have hconn : (G.induce C.supp).Connected := connectedComponent_supp_connected C
      obtain ⟨r, hr⟩ := exists_root_treedepth_le_pred_local hconn hC_td
      -- Remove `r.1` from `P` to get a simple path of length ≥ 2 ^ t in `G[C] - {r}`
      have hsplit : ∃ Q : List W, Q.Nodup ∧ 2 ^ t ≤ Q.length ∧
          (∀ v ∈ Q, v ∈ P ∧ v ≠ r.1) ∧
          (∀ i (hi : i + 1 < Q.length), G.Adj Q[i] Q[i + 1]) := by
        by_cases hrP : r.1 ∈ P
        · obtain ⟨idx, hidx, hreq⟩ := List.getElem_of_mem hrP
          let P₁ := P.take idx
          let P₂ := P.drop (idx + 1)
          have hlen1 : P₁.length = idx := List.length_take_of_le hidx.le
          have hlen2 : P₂.length = P.length - (idx + 1) := List.length_drop
          have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
          rcases le_or_gt (2 ^ t) P₁.length with h1 | h1
          · refine ⟨P₁, hnodup.sublist (List.take_sublist _ _), h1, fun v hv => ?_, fun i hi => ?_⟩
            · refine ⟨List.mem_of_mem_take hv, fun hvr => ?_⟩
              obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hv
              have hjlt : j < idx := by rw [hlen1] at hj; exact hj
              have hget : P₁[j] = P[j] := List.getElem_take
              have heq : P[j] = P[idx] := by rw [← hget, hvj, hvr, hreq]
              have hfin : (⟨j, by omega⟩ : Fin P.length) = ⟨idx, hidx⟩ :=
                (List.nodup_iff_injective_getElem.mp hnodup) heq
              have hval : j = idx := congrArg Fin.val hfin
              omega
            · have hi' : i + 1 < idx := by rw [hlen1] at hi; exact hi
              have h1' : P₁[i] = P[i] := List.getElem_take
              have h2' : P₁[i + 1] = P[i + 1] := List.getElem_take
              rw [h1', h2']; exact hadj i (by omega)
          · have h2 : 2 ^ t ≤ P₂.length := by omega
            refine ⟨P₂, hnodup.sublist (List.drop_sublist _ _), h2, fun v hv => ?_, fun i hi => ?_⟩
            · refine ⟨List.mem_of_mem_drop hv, fun hvr => ?_⟩
              obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hv
              have hget : P₂[j] = P[idx + 1 + j] := List.getElem_drop
              have heq : P[idx + 1 + j] = P[idx] := by rw [← hget, hvj, hvr, hreq]
              have hfin : (⟨idx + 1 + j, by rw [hlen2] at hj; omega⟩ : Fin P.length) =
                  ⟨idx, hidx⟩ := (List.nodup_iff_injective_getElem.mp hnodup) heq
              have hval : idx + 1 + j = idx := congrArg Fin.val hfin
              omega
            · have h1' : P₂[i] = P[idx + 1 + i] := List.getElem_drop
              have h2' : P₂[i + 1] = P[idx + 1 + (i + 1)] := List.getElem_drop
              have hidx_eq : idx + 1 + (i + 1) = (idx + 1 + i) + 1 := by omega
              simpa [h1', h2', hidx_eq] using hadj (idx + 1 + i) (by rw [hlen2] at hi; omega)
        · refine ⟨P, hnodup, (Nat.pow_le_pow_right (by omega) (Nat.le_succ t)).trans hlen,
            fun v hv => ⟨hv, fun h => hrP (h ▸ hv)⟩, hadj⟩
      obtain ⟨Q, hQnd, hQlen, hQmem, hQadj⟩ := hsplit
      let Q' : List ({x : C.supp // x ∈ ({r}ᶜ : Set C.supp)}) :=
        Q.attach.map fun ⟨v, hv⟩ =>
          ⟨⟨v, hP_in_C v (hQmem v hv).1⟩, fun h => (hQmem v hv).2 (congrArg Subtype.val h)⟩
      have hQ'nd : Q'.Nodup := by
        refine List.Nodup.map (fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab)) ?_
        exact List.nodup_attach.mpr hQnd
      have hQ'len : 2 ^ t ≤ Q'.length := by simpa [Q'] using hQlen
      have hQ'adj : ∀ i (hi : i + 1 < Q'.length),
          ((G.induce C.supp).induce ({r}ᶜ : Set C.supp)).Adj Q'[i] Q'[i + 1] := by
        intro i hi
        have hiQ : i + 1 < Q.length := by simpa [Q'] using hi
        simpa [Q'] using hQadj i hiQ
      have hgt := treedepth_gt_of_simplePath Q' hQ'nd hQ'len hQ'adj
      omega

end

/-! ### `W[1]`-hardness of `BinCSP / vc_1` (via `Clique`) -/

public section

/-- Polynomial-time reduction from `Clique` to `BinCSP` parameterized by `vc_1(G)` (number of
vertices). -/
@[expose] def cliqueToBinCSP (I : CliqueInstance) : BinCSPInstance :=
  if I.m == 0 then ⟨⟨[], []⟩, [], []⟩
  else if decide (I.graph.vertices.length < I.m) then unsatBinCSP
  else
    let k := min I.graph.vertices.length I.m
    let verts := List.range k
    let edges := (List.range k).flatMap fun i =>
      ((List.range k).filter (· != i)).map fun j => (i, j)
    let doms := (List.range k).flatMap fun i =>
      I.graph.vertices.map fun v => (i, v)
    let cons := (List.range k).flatMap fun i =>
      ((List.range k).filter (· != i)).flatMap fun j =>
        I.graph.vertices.flatMap fun u =>
          (I.graph.vertices.filter fun v => isAdjB I.graph u v).map fun v =>
            ((i, j), (u, v))
    ⟨⟨verts, edges⟩, doms, cons⟩

theorem cliqueToBinCSP_dFold1_le (I : CliqueInstance) :
    graphDFoldVertexCoverNum 1 (cliqueToBinCSP I).graph ≤ I.m := by
  rw [graphDFoldVertexCoverNum_le_iff le_rfl, hasDFoldVertexCoverLe_one_iff]
  unfold cliqueToBinCSP
  split_ifs with h0 hlt
  · have hm0 : I.m = 0 := beq_iff_eq.mp h0
    have : IsEmpty {v : ℕ // v ∈ ([] : List ℕ)} := ⟨fun x => List.not_mem_nil x.2⟩
    rw [hm0, Nat.card_eq_zero.mpr (Or.inl this)]
  · have hmpos : 1 ≤ I.m := by
      have : I.m ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      omega
    have hcard : Nat.card {v : ℕ // v ∈ ([0] : List ℕ)} ≤ 1 := by
      let f : {v : ℕ // v ∈ ([0] : List ℕ)} → Fin 1 := fun _ => 0
      have hinj : Function.Injective f := fun a b _ => Subtype.ext (by
        have ha : a.1 = 0 := List.mem_singleton.mp a.2
        have hb : b.1 = 0 := List.mem_singleton.mp b.2
        rw [ha, hb])
      calc Nat.card {v : ℕ // v ∈ ([0] : List ℕ)}
          ≤ Nat.card (Fin 1) := Nat.card_le_card_of_injective f hinj
        _ = 1 := Nat.card_fin 1
    simpa [unsatBinCSP_eq] using hcard.trans hmpos
  · set k := min I.graph.vertices.length I.m
    have hk : k ≤ I.m := Nat.min_le_right _ _
    have hcard : Nat.card {v : ℕ // v ∈ List.range k} ≤ k := by
      let f : {v : ℕ // v ∈ List.range k} → Fin k := fun x => ⟨x.1, List.mem_range.mp x.2⟩
      have hinj : Function.Injective f := fun a b h => Subtype.ext (congrArg Fin.val h)
      calc Nat.card {v : ℕ // v ∈ List.range k}
          ≤ Nat.card (Fin k) := Nat.card_le_card_of_injective f hinj
        _ = k := Nat.card_fin k
    exact hcard.trans hk

theorem cliqueToBinCSP_mem_iff (I : CliqueInstance) :
    I ∈ Clique ↔ cliqueToBinCSP I ∈ BinCSP := by
  unfold cliqueToBinCSP
  split_ifs with h0 hlt
  · have hm0 : I.m = 0 := beq_iff_eq.mp h0
    constructor
    · intro _
      refine ⟨fun _ => 0, (fun _ hv => nomatch hv), (fun _ hv _ _ _ => nomatch hv)⟩
    · intro _
      rw [mem_Clique_iff]
      refine ⟨∅, (fun _ h => nomatch h), ?_⟩
      simp [hm0]
  · have hlt' : I.graph.vertices.length < I.m := of_decide_eq_true hlt
    constructor
    · intro hcl
      rw [mem_Clique_iff] at hcl
      obtain ⟨S, hSsub, _, hScard⟩ := hcl
      have hle : S.card ≤ I.graph.vertices.length := by
        calc S.card ≤ I.graph.vertices.toFinset.card :=
              Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hSsub v hv)
          _ ≤ I.graph.vertices.length := List.toFinset_card_le _
      omega
    · intro hsat; exact (unsatBinCSP_not_mem hsat).elim
  · have hge : I.m ≤ I.graph.vertices.length := by
      have : ¬ I.graph.vertices.length < I.m := fun h => hlt (decide_eq_true h)
      omega
    have hk_eq : min I.graph.vertices.length I.m = I.m := Nat.min_eq_right hge
    constructor
    · intro hcl
      rw [mem_Clique_iff] at hcl
      obtain ⟨S, hSsub, hScl, hScard⟩ := hcl
      let L := S.toList
      have hLlen : L.length = I.m := by simp [L, hScard]
      have hLnd : L.Nodup := Finset.nodup_toList S
      refine ⟨fun i => L.getD i 0, ?_, ?_⟩
      · intro i hi
        rw [hk_eq, List.mem_range] at hi
        simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
        refine ⟨i, by omega, L.getD i 0, ?_, rfl, rfl⟩
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact hSsub _ (Finset.mem_toList.mp (List.getElem_mem _))
      · intro i hi j hj hij
        rw [hk_eq, List.mem_range] at hi hj
        have hne : i ≠ j := hij.ne
        have hiL : i < L.length := by omega
        have hjL : j < L.length := by omega
        have hmem_i : L[i] ∈ S := Finset.mem_toList.mp (List.getElem_mem hiL)
        have hmem_j : L[j] ∈ S := Finset.mem_toList.mp (List.getElem_mem hjL)
        have hneL : L[i] ≠ L[j] := fun h => by
          have hfin : (⟨i, hiL⟩ : Fin L.length) = ⟨j, hjL⟩ :=
            (List.nodup_iff_injective_getElem.mp hLnd) h
          exact hne (congrArg Fin.val hfin)
        have hadjL : I.graph.toSimpleGraph.Adj L[i] L[j] := hScl hmem_i hmem_j hneL
        simp only [BinCSPInstance.allows_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, bne_iff_ne, Prod.mk.injEq]
        left
        refine ⟨i, by omega, j, ⟨by omega, hne.symm⟩, L[i], hSsub _ hmem_i,
          L[j], ⟨hSsub _ hmem_j, (isAdjB_eq_true_iff _ _ _).mpr hadjL⟩, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL,
          List.getElem?_eq_getElem hjL]
    · rintro ⟨η, hdom, hcon⟩
      rw [mem_Clique_iff]
      have hdom' : ∀ i < I.m, η i ∈ I.graph.vertices := by
        intro i hi
        have h := hdom i (by rw [hk_eq, List.mem_range]; exact hi)
        simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h
        obtain ⟨_, _, v, hv, _, rfl⟩ := h
        exact hv
      have hadj' : ∀ i < I.m, ∀ j < I.m, i ≠ j → I.graph.toSimpleGraph.Adj (η i) (η j) := by
        intro i hi j hj hne
        have hedge : (⟨List.range (min I.graph.vertices.length I.m),
            (List.range (min I.graph.vertices.length I.m)).flatMap fun a =>
              ((List.range (min I.graph.vertices.length I.m)).filter (· != a)).map fun b =>
                (a, b)⟩ : Cslib.Complexity.Graph).toSimpleGraph.Adj i j := by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨hne, Or.inl ?_⟩
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            bne_iff_ne, Prod.mk.injEq]
          exact ⟨i, by omega, j, ⟨by omega, hne.symm⟩, rfl, rfl⟩
        have hall := hcon i (by rw [hk_eq, List.mem_range]; exact hi)
          j (by rw [hk_eq, List.mem_range]; exact hj) hedge
        simp only [BinCSPInstance.allows_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, bne_iff_ne, Prod.mk.injEq] at hall
        rcases hall with ⟨_, _, _, _, u, _, v, ⟨_, hadj⟩, ⟨_, _⟩, rfl, rfl⟩ |
          ⟨_, _, _, _, u, _, v, ⟨_, hadj⟩, ⟨_, _⟩, rfl, rfl⟩
        · exact (isAdjB_eq_true_iff _ _ _).mp hadj
        · exact ((isAdjB_eq_true_iff _ _ _).mp hadj).symm
      have hinj : Set.InjOn η (Finset.range I.m : Set ℕ) := by
        intro i hi j hj heq
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        by_contra hne
        exact (hadj' i hi j hj hne).ne heq
      refine ⟨(Finset.range I.m).image η, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact hdom' i (Finset.mem_range.mp hi)
      · intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact hadj' i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) fun h => huv (by rw [h])
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

theorem computableInPolyTime_cliqueToBinCSP :
    ComputableInPolyTime cliqueToBinCSP encCliqueInstance encBinCSP := by
  have hid : ComputableInPolyTime (fun I : CliqueInstance => I)
      encCliqueInstance encCliqueInstance :=
    (ComputableInDegree.of_eq fun _ => rfl).computableInPolyTime
  have hG : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime hid
  have hm : ComputableInPolyTime CliqueInstance.m encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime hid
  have hV : ComputableInPolyTime (fun I : CliqueInstance => I.graph.vertices)
      encCliqueInstance (encList encNat) :=
    (ComputableInDegree.fst' (ComputableInDegree.of_eq
      (f := fun G : Cslib.Complexity.Graph => (G.vertices, G.edges))
      (fun _ => rfl))).computableInPolyTime.comp hG
  have hVlen : ComputableInPolyTime (fun I : CliqueInstance => I.graph.vertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hk : ComputableInPolyTime (fun I : CliqueInstance => min I.graph.vertices.length I.m)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.binary_min_unary' hVlen hm
  have hrk : ComputableInPolyTime
      (fun I : CliqueInstance => List.range (min I.graph.vertices.length I.m))
      encCliqueInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp hk
  have hb := ComputableInPolyTime.unary_to_binary
  have hverts : ComputableInPolyTime
      (fun I : CliqueInstance => List.range (min I.graph.vertices.length I.m))
      encCliqueInstance (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun _ i => i) hrk
      (hb.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ =>
        congrArg (encList encNat) (by simp)
  have hedges : ComputableInPolyTime
      (fun I : CliqueInstance =>
        (List.range (min I.graph.vertices.length I.m)).flatMap fun i =>
          ((List.range (min I.graph.vertices.length I.m)).filter (· != i)).map fun j => (i, j))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let enc1 := encPair encCliqueInstance encUnary
    have hI1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.1) enc1 encCliqueInstance :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (List.range (min p.1.graph.vertices.length p.1.m)).filter (· != p.2))
        enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp hI1) ?_
      exact (poly_bool_not (poly_binary_beq
        (hb.comp (ComputableInPolyTime.snd enc1 encUnary))
        (hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encUnary))))).of_enc_eq fun _ =>
          congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encUnary))).prod
      (hb.comp (ComputableInPolyTime.snd enc1 encUnary))
  have hdoms : ComputableInPolyTime
      (fun I : CliqueInstance =>
        (List.range (min I.graph.vertices.length I.m)).flatMap fun i =>
          I.graph.vertices.map fun v => (i, v))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let enc1 := encPair encCliqueInstance encUnary
    refine ComputableInPolyTime.mapWithInput
      (hV.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)) ?_
    exact (hb.comp ((ComputableInPolyTime.snd encCliqueInstance encUnary).comp
      (ComputableInPolyTime.fst enc1 encNat))).prod (ComputableInPolyTime.snd enc1 encNat)
  have hcons : ComputableInPolyTime
      (fun I : CliqueInstance =>
        (List.range (min I.graph.vertices.length I.m)).flatMap fun i =>
          ((List.range (min I.graph.vertices.length I.m)).filter (· != i)).flatMap fun j =>
            I.graph.vertices.flatMap fun u =>
              (I.graph.vertices.filter fun v => isAdjB I.graph u v).map fun v =>
                ((i, j), (u, v)))
      encCliqueInstance (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let enc1 := encPair encCliqueInstance encUnary
    have hI1 : ComputableInPolyTime (fun p : _ × ℕ => p.1) enc1 encCliqueInstance :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : _ × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfiltJ : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (List.range (min p.1.graph.vertices.length p.1.m)).filter (· != p.2))
        enc1 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp hI1) ?_
      exact (poly_bool_not (poly_binary_beq
        (hb.comp (ComputableInPolyTime.snd enc1 encUnary))
        (hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encUnary))))).of_enc_eq fun _ =>
          congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.flatMapWithInput hfiltJ ?_
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : _ × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hj2 : ComputableInPolyTime (fun q : _ × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.flatMapWithInput ((hV.comp hI1).comp hp2) ?_
    let enc3 := encPair enc2 encNat
    have hq3 : ComputableInPolyTime (fun z : _ × ℕ => z.1) enc3 enc2 :=
      ComputableInPolyTime.fst _ _
    have hu3 : ComputableInPolyTime (fun z : _ × ℕ => z.2) enc3 encNat :=
      ComputableInPolyTime.snd _ _
    have hfiltV : ComputableInPolyTime
        (fun z : ((CliqueInstance × ℕ) × ℕ) × ℕ =>
          z.1.1.1.graph.vertices.filter fun v => isAdjB z.1.1.1.graph z.2 v)
        enc3 (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (((hV.comp hI1).comp hp2).comp hq3) ?_
      let enc4 := encPair enc3 encNat
      have hz4 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc4 enc3 :=
        ComputableInPolyTime.fst _ _
      exact computableInPolyTime_isAdjB.comp
        ((((((hG.comp hI1).comp hp2).comp hq3).comp hz4).prod (hu3.comp hz4)).prod
          (ComputableInPolyTime.snd enc3 encNat))
    refine ComputableInPolyTime.mapWithInput hfiltV ?_
    let enc4 := encPair enc3 encNat
    have hz4 : ComputableInPolyTime (fun w : _ × ℕ => w.1) enc4 enc3 :=
      ComputableInPolyTime.fst _ _
    exact ((hb.comp (((hi1.comp hp2).comp hq3).comp hz4)).prod
      (hb.comp ((hj2.comp hq3).comp hz4))).prod
      ((hu3.comp hz4).prod (ComputableInPolyTime.snd enc3 encNat))
  have hgraph : ComputableInPolyTime
      (fun I : CliqueInstance =>
        (⟨List.range (min I.graph.vertices.length I.m),
          (List.range (min I.graph.vertices.length I.m)).flatMap fun i =>
            ((List.range (min I.graph.vertices.length I.m)).filter (· != i)).map fun j =>
              (i, j)⟩ : Cslib.Complexity.Graph))
      encCliqueInstance encGraph :=
    (hverts.prod hedges).of_enc_eq fun _ => rfl
  have hmain := computableInPolyTime_binCSPMk hgraph hdoms hcons
  have hm0 := poly_binary_beq hm (ComputableInPolyTime.const (encOut := encNat) 0)
  have hlt := ComputableInPolyTime.binary_lt' (hb.comp hVlen) hm
  exact (ComputableInPolyTime.ite' hm0
    (ComputableInPolyTime.const (encOut := encBinCSP) ⟨⟨[], []⟩, [], []⟩)
    (ComputableInPolyTime.ite' hlt
      (ComputableInPolyTime.const (encOut := encBinCSP) unsatBinCSP) hmain)).of_enc_eq fun _ =>
    congrArg encBinCSP rfl

/-- **`BinCSP` parameterized by `vc_1(G)` (vertex count) is `W[1]`-hard**
(`arXiv:2208.12543` Section 5, line 838). -/
theorem binCSP_dFold1_w1Hard :
    WHard 1 encBinCSP (fun I => graphDFoldVertexCoverNum 1 I.graph) BinCSP :=
  Clique_wHard.trans (FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToBinCSP
    (h := id) cliqueToBinCSP_dFold1_le cliqueToBinCSP_mem_iff)

end

/-! ### Concrete `k`-fat elimination trees (`FatElimData`) -/

public section

/-- Flat representation of a `k`-fat elimination tree: entry `i` is `(parentIdx, bagVertices)`,
with `parentIdx = 0` at root `0` and `parentIdx < i` for every non-root node `i > 0`. -/
abbrev FatElimData : Type := List (ℕ × List ℕ)

/-- Binary encoding of `FatElimData`. -/
@[expose] def encFatElimData : FatElimData ↪ List Bool :=
  encList (encPair encNat (encList encNat))

theorem encFatElimData_eq :
    encFatElimData = (encList (encPair encNat (encList encNat))) := rfl

/-- Parent index of node `i` in `T` (defaults to `0`). -/
@[expose] def FatElimData.parentOf (T : FatElimData) (i : ℕ) : ℕ :=
  (T.getD i (0, [])).1

theorem FatElimData.parentOf_unfold_eq (T : FatElimData) (i : ℕ) :
    FatElimData.parentOf T i = ((T.getD i (0, [])).1) := rfl

/-- Ancestor relation on node indices in `FatElimData`. -/
@[expose] def FatElimData.IsAncestor (T : FatElimData) (a b : ℕ) : Prop :=
  ∃ m : ℕ, (T.parentOf)^[m] b = a

/-- `T` is a valid `k`-fat elimination tree of depth `≤ d` for the induced subgraph `G[S]`. -/
@[expose] def FatElimData.IsValidForSub (T : FatElimData) (G : Cslib.Complexity.Graph)
    (S : List ℕ) (d k : ℕ) : Prop :=
  (S = [] ∨ 0 < T.length) ∧
  (∀ i (hi : i < T.length),
    (i = 0 → T[i].1 = 0) ∧
    (0 < i → T[i].1 < i) ∧
    T[i].2.Nodup ∧
    T[i].2.length ≤ k ∧
    (∀ v ∈ T[i].2, v ∈ S) ∧
    (∃ m < d, (T.parentOf)^[m] i = 0)) ∧
  (∀ v ∈ S, ∃ i, ∃ hi : i < T.length, v ∈ T[i].2) ∧
  (∀ i (hi : i < T.length), ∀ j (hj : j < T.length), i ≠ j →
    ∀ v ∈ T[i].2, v ∉ T[j].2) ∧
  (∀ i (hi : i < T.length), ∀ j (hj : j < T.length),
    ∀ u ∈ T[i].2, ∀ v ∈ T[j].2, G.toSimpleGraph.Adj u v →
      T.IsAncestor i j ∨ T.IsAncestor j i)

theorem FatElimData.IsValidForSub_eq (T : FatElimData) (G : Cslib.Complexity.Graph) (S : List ℕ)
    (d k : ℕ) :
    FatElimData.IsValidForSub T G S d k = (
  (S = [] ∨ 0 < T.length) ∧
  (∀ i (hi : i < T.length),
    (i = 0 → T[i].1 = 0) ∧
    (0 < i → T[i].1 < i) ∧
    T[i].2.Nodup ∧
    T[i].2.length ≤ k ∧
    (∀ v ∈ T[i].2, v ∈ S) ∧
    (∃ m < d, (T.parentOf)^[m] i = 0)) ∧
  (∀ v ∈ S, ∃ i, ∃ hi : i < T.length, v ∈ T[i].2) ∧
  (∀ i (hi : i < T.length), ∀ j (hj : j < T.length), i ≠ j →
    ∀ v ∈ T[i].2, v ∉ T[j].2) ∧
  (∀ i (hi : i < T.length), ∀ j (hj : j < T.length),
    ∀ u ∈ T[i].2, ∀ v ∈ T[j].2, G.toSimpleGraph.Adj u v →
      T.IsAncestor i j ∨ T.IsAncestor j i)
    ) := rfl

/-- `T` is a valid `k`-fat elimination tree of depth `≤ d` for `G`. -/
@[expose] def FatElimData.IsValidFor (T : FatElimData) (G : Cslib.Complexity.Graph)
    (d k : ℕ) : Prop :=
  T.IsValidForSub G G.vertices d k

theorem FatElimData.IsValidFor_unfold_eq (T : FatElimData) (G : Cslib.Complexity.Graph)
    (d k : ℕ) :
    FatElimData.IsValidFor T G d k = (T.IsValidForSub G G.vertices d k) := rfl

/-- Every valid `FatElimData` for `(G, d, k)` (with `d ≥ 1`) certifies `vc_d(G) ≤ k` and yields a
`FatElimTree G.induced d k`. -/
theorem FatElimData.toFatElimTree {T : FatElimData} {G : Cslib.Complexity.Graph}
    {d k : ℕ} (hd : 1 ≤ d) (hT : T.IsValidFor G d k) :
    Nonempty (FatElimTree G.induced d k) := by
  classical
  obtain ⟨hne, hnodes, hcov, hdisj, hedge⟩ := hT
  by_cases hVemp : G.vertices = []
  · refine ⟨{
      Node := Unit
      forest := ⟨fun _ => (), d, fun _ => ⟨0, by omega, rfl⟩⟩
      root := ()
      rootOf_eq := fun _ => rfl
      depth_le := le_rfl
      bag := fun _ => ()
      bag_card_le := fun _ => by
        have : IsEmpty {v : ℕ // v ∈ G.vertices} := ⟨fun x => by rw [hVemp] at x; exact nomatch x.2⟩
        simp
      adj_comparable := fun _ => Or.inl ⟨0, rfl⟩
    }⟩
  · have hpos : 0 < T.length := hne.resolve_left hVemp
    let pF : Fin T.length → Fin T.length := fun i =>
      ⟨T[i.1].1, by
        rcases Nat.eq_zero_or_pos i.1 with h0 | hp
        · rw [(hnodes i.1 i.2).1 h0]; exact hpos
        · exact ((hnodes i.1 i.2).2.1 hp).trans i.2⟩
    have hiter : ∀ m (i : Fin T.length), (pF^[m] i).1 = (T.parentOf)^[m] i.1 := by
      intro m
      induction m with
      | zero => intro i; rfl
      | succ m ih =>
        intro i
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih i]
        change T[(pF^[m] i).1].1 = (T.getD (pF^[m] i).1 (0, [])).1
        rw [List.getD_eq_getElem _ _ (pF^[m] i).2]
    have hp0 : pF ⟨0, hpos⟩ = ⟨0, hpos⟩ := Fin.ext ((hnodes 0 hpos).1 rfl)
    let F : RootedForest (Fin T.length) := {
      parent := pF
      depthBound := d
      reachesRoot := fun i => by
        obtain ⟨m, hm, hm0⟩ := (hnodes i.1 i.2).2.2.2.2.2
        refine ⟨m, hm, ?_⟩
        have h1 : pF^[m] i = ⟨0, hpos⟩ := Fin.ext ((hiter m i).trans hm0)
        rw [h1, hp0]
    }
    have hroot : ∀ i : Fin T.length, F.rootOf i = ⟨0, hpos⟩ := fun i => by
      obtain ⟨m, _, hm0⟩ := (hnodes i.1 i.2).2.2.2.2.2
      have h1 : pF^[m] i = ⟨0, hpos⟩ := Fin.ext ((hiter m i).trans hm0)
      have hfix : F.parent (F.rootOf i) = F.rootOf i := F.parent_rootOf i
      have hroot0 : ∀ j : Fin T.length, F.parent j = j → j = ⟨0, hpos⟩ := fun j hj => by
        by_contra hne0
        have hp : 0 < j.1 := Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h)
        have hlt := (hnodes j.1 j.2).2.1 hp
        have heq : (F.parent j).1 = j.1 := congrArg Fin.val hj
        change T[j.1].1 = j.1 at heq
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      exact hroot0 (F.rootOf i) hfix
    choose bagIdx hbagLt hbagMem using fun x : {v : ℕ // v ∈ G.vertices} => hcov x.1 x.2
    let bag : {v : ℕ // v ∈ G.vertices} → Fin T.length := fun x => ⟨bagIdx x, hbagLt x⟩
    refine ⟨{
      Node := Fin T.length
      forest := F
      root := ⟨0, hpos⟩
      rootOf_eq := hroot
      depth_le := le_rfl
      bag := bag
      bag_card_le := fun i => by
        let S_i : Finset {v : ℕ // v ∈ G.vertices} :=
          (T[i.1].2.attach.map fun ⟨v, hv⟩ => ⟨v, (hnodes i.1 i.2).2.2.2.2.1 v hv⟩).toFinset
        have hsub : bag ⁻¹' {i} ⊆ (S_i : Set {v : ℕ // v ∈ G.vertices}) := by
          intro x hx
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
          have hx_i : bagIdx x = i.1 := congrArg Fin.val hx
          have hmem : x.1 ∈ T[i.1].2 := by simpa [hx_i] using hbagMem x
          simp only [S_i, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_attach,
            true_and, Subtype.exists]
          exact ⟨x.1, hmem, rfl⟩
        calc (bag ⁻¹' {i}).ncard
            ≤ (S_i : Set {v : ℕ // v ∈ G.vertices}).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = S_i.card := Set.ncard_coe_finset S_i
          _ ≤ (T[i.1].2.attach.map _).length := List.toFinset_card_le _
          _ = T[i.1].2.length := by simp
          _ ≤ k := (hnodes i.1 i.2).2.2.2.1
      adj_comparable := fun {x y} hxy => by
        rcases hedge (bag x).1 (bag x).2 (bag y).1 (bag y).2 x.1 (hbagMem x) y.1 (hbagMem y) hxy
          with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m, Fin.ext ((hiter m (bag y)).trans hm)⟩
        · exact Or.inr ⟨m, Fin.ext ((hiter m (bag x)).trans hm)⟩
    }⟩

theorem FatElimData.dFoldVertexCoverNum_le {T : FatElimData} {G : Cslib.Complexity.Graph}
    {d k : ℕ} (hd : 1 ≤ d) (hT : T.IsValidFor G d k) :
    graphDFoldVertexCoverNum d G ≤ k :=
  (dFoldVertexCoverNum_le_iff_exists_fatElimTree hd).mpr (FatElimData.toFatElimTree hd hT)

/-- Merge a root bag `U` above a list of valid child `FatElimData` trees by shifting each child
subtree's node indices by a running offset and attaching each child's root `0` to the new root
`0`. -/
@[expose] def mergeFat (U : List ℕ) (children : List FatElimData) : FatElimData :=
  (0, U) :: (children.foldl (fun (acc : FatElimData) (T : FatElimData) =>
    let off := acc.length + 1
    acc ++ (List.range T.length).map fun i =>
      let e := T.getD i (0, [])
      (if i == 0 then 0 else off + e.1, e.2)) [])

theorem mergeFat_eq (U : List ℕ) (children : List FatElimData) :
    mergeFat U children = (
  (0, U) :: (children.foldl (fun (acc : FatElimData) (T : FatElimData) =>
    let off := acc.length + 1
    acc ++ (List.range T.length).map fun i =>
      let e := T.getD i (0, [])
      (if i == 0 then 0 else off + e.1, e.2)) [])
    ) := rfl

/-- Nearest ancestor bag of `idx` in `T` with nonempty vertex list (within `fuel` steps). -/
@[expose] def FatElimData.toElimForestData.nearestNonempty (T : FatElimData) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, idx =>
    let bag := (T.getD idx (0, [])).2
    if !bag.isEmpty then some idx
    else if idx == 0 then none
    else FatElimData.toElimForestData.nearestNonempty T fuel (T.parentOf idx)

theorem FatElimData.toElimForestData.nearestNonempty_zero (T : FatElimData) (idx : ℕ) :
    FatElimData.toElimForestData.nearestNonempty T 0 idx = none := rfl
theorem FatElimData.toElimForestData.nearestNonempty_succ (T : FatElimData) (fuel idx : ℕ) :
    FatElimData.toElimForestData.nearestNonempty T (fuel + 1) idx =
      (let bag := (T.getD idx (0, [])).2
       if !bag.isEmpty then some idx
       else if idx == 0 then none
       else FatElimData.toElimForestData.nearestNonempty T fuel (T.parentOf idx)) := rfl

/-- Convert a valid `FatElimData` of depth `≤ d` and bag size `≤ k` into an `ElimForestData` of
depth `≤ d * k` by chaining vertices within each bag and attaching each bag's top vertex to the
bottom vertex of its nearest nonempty ancestor bag. -/
@[expose] def FatElimData.toElimForestData (T : FatElimData) (d k : ℕ) : ElimForestData :=
  let parents : List (ℕ × ℕ) :=
    (List.range T.length).flatMap fun i =>
      let bag := (T.getD i (0, [])).2
      let ancIdx :=
        if i == 0 then none
        else FatElimData.toElimForestData.nearestNonempty T T.length (T.parentOf i)
      let ancRep : Option ℕ := ancIdx.bind fun j => (T.getD j (0, [])).2.getLast?
      (List.range bag.length).map fun pos =>
        let v := bag.getD pos 0
        if pos == 0 then (v, ancRep.getD v)
        else (v, bag.getD (pos - 1) v)
  ⟨parents, d * k⟩

theorem FatElimData.toElimForestData_eq (T : FatElimData) (d k : ℕ) :
    T.toElimForestData d k = (
      let parents : List (ℕ × ℕ) :=
        (List.range T.length).flatMap fun i =>
          let bag := (T.getD i (0, [])).2
          let ancIdx :=
            if i == 0 then none
            else FatElimData.toElimForestData.nearestNonempty T T.length (T.parentOf i)
          let ancRep : Option ℕ := ancIdx.bind fun j => (T.getD j (0, [])).2.getLast?
          (List.range bag.length).map fun pos =>
            let v := bag.getD pos 0
            if pos == 0 then (v, ancRep.getD v)
            else (v, bag.getD (pos - 1) v)
      ⟨parents, d * k⟩
    ) := rfl

end

/-! ### Elementary connected-obstruction bounded-search-tree finder (`lem:fat-compute` core) -/

public section

/-- Connectedness of an induced vertex list `S` in `G`. -/
@[expose] def IsConnectedSub (G : Cslib.Complexity.Graph) (S : List ℕ) : Prop :=
  S ≠ [] ∧ ∀ u (hu : u ∈ S), ∀ v (hv : v ∈ S),
    (G.toSimpleGraph.induce {x | x ∈ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩

/-- Grow a connected subset of `U` starting from `U.headD 0` for `r` single-vertex steps. -/
@[expose] def growConnected (G : Cslib.Complexity.Graph) (U : List ℕ) : ℕ → List ℕ
  | 0 => U.take 1
  | r + 1 =>
    let R := growConnected G U r
    match U.find? fun v => !(R.any (· == v)) && R.any fun u => isAdjB G u v with
    | some v => v :: R
    | none => R

theorem growConnected_zero (G : Cslib.Complexity.Graph) (U : List ℕ) :
    growConnected G U 0 = U.take 1 := rfl

theorem growConnected_succ (G : Cslib.Complexity.Graph) (U : List ℕ) (r : ℕ) :
    growConnected G U (r + 1) = (
      let R := growConnected G U r
      match U.find? fun v => !(R.any (· == v)) && R.any fun u => isAdjB G u v with
      | some v => v :: R
      | none => R
    ) := rfl

/-- BFS layer expansion recording `(vertex, parent)` pairs for up to `L` layers from
`r = S.headD 0`. Returns `(seen, frontier)` where `seen` holds all reached `(v, parent)` pairs and
`frontier` holds vertices at exact distance `L`. -/
@[expose] def bfsStep (G : Cslib.Complexity.Graph) (S : List ℕ) (r : ℕ)
    (st : List (ℕ × ℕ) × List ℕ) : List (ℕ × ℕ) × List ℕ :=
  let seen := st.1
  let front := st.2
  let nextVerts := S.filter fun v =>
    !(seen.any fun p => p.1 == v) && front.any fun u => isAdjB G u v
  let nextPairs := nextVerts.map fun v =>
    (v, (front.find? fun u => isAdjB G u v).getD r)
  (seen ++ nextPairs, nextVerts)

theorem bfsStep_eq (G : Cslib.Complexity.Graph) (S : List ℕ) (r : ℕ)
    (st : List (ℕ × ℕ) × List ℕ) :
    bfsStep G S r st = (
  let seen := st.1
  let front := st.2
  let nextVerts := S.filter fun v =>
    !(seen.any fun p => p.1 == v) && front.any fun u => isAdjB G u v
  let nextPairs := nextVerts.map fun v =>
    (v, (front.find? fun u => isAdjB G u v).getD r)
  (seen ++ nextPairs, nextVerts)
    ) := rfl

/-- Run `L` BFS layers from `r = S.headD 0` inside `G[S]`. -/
@[expose] def bfsLayers (G : Cslib.Complexity.Graph) (S : List ℕ) (L : ℕ) :
    List (ℕ × ℕ) × List ℕ :=
  let r := S.headD 0
  (bfsStep G S r)^[L] ([(r, r)], [r])

theorem bfsLayers_eq (G : Cslib.Complexity.Graph) (S : List ℕ) (L : ℕ) :
    bfsLayers G S L = (
  let r := S.headD 0
  (bfsStep G S r)^[L] ([(r, r)], [r])
    ) := rfl

/-- Look up the BFS parent of `v` in `seen` (defaults to `v`). -/
@[expose] def bfsParent (seen : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  match seen.find? fun p => p.1 == v with
  | some p => p.2
  | none => v

theorem bfsParent_eq (seen : List (ℕ × ℕ)) (v : ℕ) :
    bfsParent seen v = (
  match seen.find? fun p => p.1 == v with
  | some p => p.2
  | none => v
    ) := rfl

/-- Walk `steps` steps up the BFS parent table from `v`, collecting the path `[v, p(v), ...]`. -/
@[expose] def bfsPath (seen : List (ℕ × ℕ)) : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | s + 1, v =>
    let p := bfsParent seen v
    if p == v then [v] else v :: bfsPath seen s p

theorem bfsPath_zero (seen : List (ℕ × ℕ)) (v : ℕ) : bfsPath seen 0 v = [v] := rfl

theorem bfsPath_succ (seen : List (ℕ × ℕ)) (s v : ℕ) :
    bfsPath seen (s + 1) v =
      (let p := bfsParent seen v; if p == v then [v] else v :: bfsPath seen s p) := rfl

/-- Connect every vertex in `W` to the BFS root by taking the deduplicated union of BFS paths. -/
@[expose] def connectToRoot (seen : List (ℕ × ℕ)) (L : ℕ) (W : List ℕ) : List ℕ :=
  (W.flatMap fun w => bfsPath seen L w).dedup

theorem connectToRoot_eq (seen : List (ℕ × ℕ)) (L : ℕ) (W : List ℕ) :
    connectToRoot seen L W = ((W.flatMap fun w => bfsPath seen L w).dedup) := rfl

/-- Recursive connected-obstruction size bound `fatObsBound d' k` for depth `d = d' + 1`. -/
@[expose] def fatObsBound : ℕ → ℕ → ℕ
  | 0, k => k + 1
  | d' + 1, k =>
    let L := 2 ^ ((d' + 2) * k)
    let B := fatObsBound d' k
    max (L + 1) ((k + 1) * (B + 1) ^ (k + 1) * (L + 1) + 1)

/-- Elementary bounded-search-tree solver on a subset `S` for depth `d = d' + 1` and bag size `k`.
Returns `Sum.inl T` (valid `k`-fat elimination tree of `G[S]` of depth `≤ d' + 1`) if
`vc_{d'+1}(G[S]) ≤ k`, or `Sum.inr O` (connected obstruction `O ⊆ S` with `vc_{d'+1}(G[O]) > k`
and `|O| ≤ fatObsBound d' k`) when `S` is connected and `vc_{d'+1}(G[S]) > k`. -/
@[expose] def solveFat : ℕ → Cslib.Complexity.Graph → ℕ → List ℕ → FatElimData ⊕ List ℕ
  | 0, G, k, S =>
    let U := S.dedup
    if U.length ≤ k then Sum.inl [(0, U)]
    else Sum.inr (growConnected G U k)
  | d' + 1, G, k, S =>
    let S' := S.dedup
    if S'.isEmpty then Sum.inl []
    else
      let L := 2 ^ ((d' + 2) * k)
      let bfs := bfsLayers G S' L
      let seen := bfs.1
      let front := bfs.2
      if !front.isEmpty then
        Sum.inr (bfsPath seen L (front.headD 0))
      else
        -- Iterative level-by-level candidate expansion for `k + 1` rounds (`|U| = 0, ..., k`)
        let stepRound (st : Option FatElimData × List (List ℕ) × List ℕ) :
            Option FatElimData × List (List ℕ) × List ℕ :=
          match st.1 with
          | some T => (some T, [], st.2.2)
          | none =>
            st.2.1.foldl (fun acc U =>
              match acc.1 with
              | some _ => acc
              | none =>
                let rem := S'.filter fun v => !(U.any (· == v))
                let comps := componentsOf G rem
                let results := comps.map fun C => solveFat d' G k C
                match results.find? fun r => match r with | Sum.inr _ => true | _ => false with
                | some (Sum.inr obs) =>
                  let expanded := obs.map fun v => v :: U
                  (none, acc.2.1 ++ expanded, acc.2.2 ++ obs)
                | _ =>
                  let trees := results.filterMap fun r =>
                    match r with | Sum.inl T => some T | _ => none
                  (some (mergeFat U trees), [], acc.2.2))
              (none, [], st.2.2)
        let final := stepRound^[k + 1] (none, [[]], [])
        match final.1 with
        | some T => Sum.inl T
        | none => Sum.inr (connectToRoot seen L final.2.2)

/-- Top-level **`lem:fat-compute` algorithm**: decides whether `vc_d(G) ≤ k` and returns a valid
`k`-fat elimination tree of depth `≤ d` when one exists. Works for arbitrary (connected or
disconnected) graphs `G`. -/
@[expose] def findFatElim (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) : Option FatElimData :=
  match d with
  | 0 => if G.vertices.isEmpty then some [] else none
  | 1 =>
    let U := G.vertices.dedup
    if U.length ≤ k then some [(0, U)] else none
  | d'' + 2 =>
    let S' := G.vertices.dedup
    if S'.isEmpty then some []
    else
      let stepRound (st : Option FatElimData × List (List ℕ)) :
          Option FatElimData × List (List ℕ) :=
        match st.1 with
        | some T => (some T, [])
        | none =>
          st.2.foldl (fun acc U =>
            match acc.1 with
            | some _ => acc
            | none =>
              let rem := S'.filter fun v => !(U.any (· == v))
              let comps := componentsOf G rem
              let results := comps.map fun C => solveFat d'' G k C
              match results.find? fun r => match r with | Sum.inr _ => true | _ => false with
              | some (Sum.inr obs) => (none, acc.2 ++ obs.map fun v => v :: U)
              | _ =>
                let trees := results.filterMap fun r =>
                  match r with | Sum.inl T => some T | _ => none
                (some (mergeFat U trees), []))
            (none, [])
      (stepRound^[k + 1] (none, [[]])).1

end

end Papers.arxiv_2208_12543

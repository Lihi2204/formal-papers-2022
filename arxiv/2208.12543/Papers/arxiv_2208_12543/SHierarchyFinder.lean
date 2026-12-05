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

public import Papers.arxiv_2208_12543.SHierarchyBFS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DFS Bounded-Search-Tree `k`-Fat Elimination Tree Finder (`lem:fat-compute` Correctness)

This module defines the DFS bounded-search-tree `k`-fat elimination tree finder (`dfsSolveFat`,
`dfsBranchFat`, `dfsFindFatElim`, `findOptimalFatElim`) and proves its full soundness,
completeness, and obstruction-size invariants.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity

public section

mutual
  /-- DFS bounded-search-tree solver on a subset `S` for depth `d' + 1` and bag size `k`. -/
  @[expose] def dfsSolveFat :
      ℕ → Cslib.Complexity.Graph → ℕ → List ℕ → FatElimData ⊕ List ℕ
    | 0, G, k, S =>
      let U := S.dedup
      if U.length ≤ k then Sum.inl [(0, U)]
      else Sum.inr (growConnected G U (min k U.length))
    | d' + 1, G, k, S =>
      let S' := S.dedup
      if S'.isEmpty then Sum.inl []
      else
        let L := cappedPow2 ((d' + 2) * k) (S'.length + 1)
        let bfs := bfsLayers G S' (min L S'.length)
        let seen := bfs.1
        let front := bfs.2
        if L ≤ S'.length && !front.isEmpty then
          Sum.inr (bfsPath seen L (front.headD 0))
        else
          match dfsBranchFat d' G k S' k [] with
          | Sum.inl T => Sum.inl T
          | Sum.inr obsVerts => Sum.inr (connectToRoot seen (min L S'.length) obsVerts)

  /-- Branching helper for `dfsSolveFat (d' + 1)`: tries to extend `U` by up to `remDepth`
  additional vertices to obtain a root bag of size `≤ k` whose deletion leaves components of
  `vc_{d'+1} ≤ k`. -/
  @[expose] def dfsBranchFat (d' : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) (S' : List ℕ) :
      ℕ → List ℕ → FatElimData ⊕ List ℕ
    | remDepth, U =>
      let rem := S'.filter fun v => !(U.any (· == v))
      let comps := componentsOf G rem
      let results := comps.map fun C => dfsSolveFat d' G k C
      match results.find? Sum.isRight with
      | some (Sum.inr obs) =>
        match remDepth with
        | 0 => Sum.inr obs
        | r + 1 =>
          obs.foldl (fun acc v =>
            match acc with
            | Sum.inl T => Sum.inl T
            | Sum.inr accObs =>
              match dfsBranchFat d' G k S' r (v :: U) with
              | Sum.inl T => Sum.inl T
              | Sum.inr subObs => Sum.inr (accObs ++ subObs).dedup)
            (Sum.inr obs)
      | _ =>
        let trees := results.filterMap fun r =>
          match r with | Sum.inl T => some T | _ => none
        Sum.inl (mergeFat U trees)
end

/-- Top-level DFS **`lem:fat-compute`** algorithm for arbitrary (connected or disconnected) graphs
`G`, depth `d`, and bag size `k`. -/
@[expose] def dfsFindFatElim (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) : Option FatElimData :=
  match d with
  | 0 => if G.vertices.isEmpty then some [] else none
  | 1 =>
    let U := G.vertices.dedup
    if U.length ≤ k then some [(0, U)] else none
  | d'' + 2 =>
    let S' := G.vertices.dedup
    if S'.isEmpty then some []
    else
      match dfsBranchFat d'' G k S' k [] with
      | Sum.inl T => some T
      | Sum.inr _ => none

theorem dfsFindFatElim_eq (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) :
    dfsFindFatElim d G k = (
  match d with
  | 0 => if G.vertices.isEmpty then some [] else none
  | 1 =>
    let U := G.vertices.dedup
    if U.length ≤ k then some [(0, U)] else none
  | d'' + 2 =>
    let S' := G.vertices.dedup
    if S'.isEmpty then some []
    else
      match dfsBranchFat d'' G k S' k [] with
      | Sum.inl T => some T
      | Sum.inr _ => none
    ) := rfl

/-- Linear-search helper for `findOptimalFatElim`, trying bag budgets `k, k + 1, ...` for `fuel`
steps until `dfsFindFatElim d G k` succeeds. -/
@[expose] def findOptimalFatElim.go (d : ℕ) (G : Cslib.Complexity.Graph) :
    ℕ → ℕ → ℕ × FatElimData
  | 0, k => (k, (dfsFindFatElim d G k).getD [])
  | fuel + 1, k =>
    match dfsFindFatElim d G k with
    | some T => (k, T)
    | none => findOptimalFatElim.go d G fuel (k + 1)

theorem findOptimalFatElim.go_zero (d : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) :
    findOptimalFatElim.go d G 0 k = (k, (dfsFindFatElim d G k).getD []) := rfl
theorem findOptimalFatElim.go_succ (d : ℕ) (G : Cslib.Complexity.Graph) (fuel k : ℕ) :
    findOptimalFatElim.go d G (fuel + 1) k =
      match dfsFindFatElim d G k with
      | some T => (k, T)
      | none => findOptimalFatElim.go d G fuel (k + 1) := rfl

/-- Find the exact `d`-fold vertex cover number `k = vc_d(G)` together with a witnessing `k`-fat
elimination tree of depth `≤ d` by trying `k = 0, 1, ..., |V(G)|`. -/
@[expose] def findOptimalFatElim (d : ℕ) (G : Cslib.Complexity.Graph) : ℕ × FatElimData :=
  findOptimalFatElim.go d G G.vertices.dedup.length 0

private lemma hasDFoldVertexCoverLe_succ_elim {d : ℕ} {W : Type} [Finite W] {G : SimpleGraph W}
    {k : ℕ} (hd : 1 ≤ d) (h : HasDFoldVertexCoverLe (d + 1) G k) :
    ∃ U : Set W, U.ncard ≤ k ∧
      ∀ C : (G.induce Uᶜ).ConnectedComponent,
        HasDFoldVertexCoverLe d ((G.induce Uᶜ).induce C.supp) k := by
  obtain ⟨T⟩ := exists_fatElimTree_of_hasDFoldVertexCoverLe (by omega) h
  let U : Set W := T.bag ⁻¹' {T.root}
  refine ⟨U, T.bag_card_le T.root, fun C => ?_⟩
  classical
  obtain ⟨v₀, hv₀⟩ := C.exists_rep
  have hnot_root : ∀ x : C.supp, T.bag x.1.1 ≠ T.root := fun x => x.1.2
  have hroot_fix : T.forest.parent T.root = T.root :=
    T.rootOf_eq T.root ▸ T.forest.parent_rootOf T.root
  let p' : {t : T.Node // t ≠ T.root} → {t : T.Node // t ≠ T.root} := fun t =>
    if h : T.forest.parent t.1 = T.root then t else ⟨T.forest.parent t.1, h⟩
  have ht_not_fix : ∀ t : {t : T.Node // t ≠ T.root}, T.forest.parent t.1 ≠ t.1 := fun t h =>
    t.2 ((T.forest.rootOf_eq_self h).symm.trans (T.rootOf_eq t.1))
  have ht_rank_pos : ∀ t : {t : T.Node // t ≠ T.root}, 1 ≤ T.forest.rank t.1 := fun t =>
    Nat.pos_of_ne_zero fun h0 => ht_not_fix t ((T.forest.rank_eq_zero_iff _).mp h0)
  have hroot_iter : ∀ t : T.Node, T.forest.parent^[T.forest.rank t] t = T.root := fun t => by
    have h0 : T.forest.rank (T.forest.parent^[T.forest.rank t] t) = 0 := by
      rw [T.forest.rank_iterate]; omega
    have hfix := (T.forest.rank_eq_zero_iff _).mp h0
    exact (T.forest.rootOf_eq_self hfix).symm.trans
      ((T.forest.rootOf_iterate (T.forest.rank t) t).trans (T.rootOf_eq t))
  have hiter_sub : ∀ (m : ℕ) (t : {t : T.Node // t ≠ T.root}), m < T.forest.rank t.1 →
      (p'^[m] t).1 = T.forest.parent^[m] t.1 := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro t hm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hprev := ih t (by omega)
      set y := p'^[m] t
      have hy_rank : T.forest.rank y.1 = T.forest.rank t.1 - m := by
        rw [hprev, T.forest.rank_iterate]
      have hne_r : T.forest.parent (T.forest.parent^[m] t.1) ≠ T.root := by
        intro hpr
        have h0 : T.forest.rank (T.forest.parent y.1) = 0 :=
          (T.forest.rank_eq_zero_iff _).mpr (by rw [hprev, hpr, hroot_fix])
        have hdec := T.forest.rank_parent_add_one (ht_not_fix y)
        omega
      simp [p', hprev, hne_r]
  let F' : RootedForest {t : T.Node // t ≠ T.root} := {
    parent := p'
    depthBound := d
    reachesRoot := fun t => by
      have hlt_d := T.forest.rank_lt_depthBound t.1
      have hdep := T.depth_le
      have hrp := ht_rank_pos t
      refine ⟨T.forest.rank t.1 - 1, by omega, ?_⟩
      have hval := hiter_sub (T.forest.rank t.1 - 1) t (by omega)
      have hpy : T.forest.parent (p'^[T.forest.rank t.1 - 1] t).1 = T.root := by
        have hsucc : (T.forest.rank t.1 - 1).succ = T.forest.rank t.1 := by omega
        have hstep := Function.iterate_succ_apply' T.forest.parent (T.forest.rank t.1 - 1) t.1
        rw [hsucc] at hstep
        rw [hval, ← hstep, hroot_iter t.1]
      simp [p', hpy]
  }
  have hanc_lift : ∀ a b : {t : T.Node // t ≠ T.root},
      T.forest.IsAncestor a.1 b.1 → F'.IsAncestor a b := by
    rintro a b ⟨m, hm⟩
    have hm_lt : m < T.forest.rank b.1 := by
      by_contra hge
      rw [show m = (m - T.forest.rank b.1) + T.forest.rank b.1 by omega,
        Function.iterate_add_apply, hroot_iter b.1, T.forest.iterate_parent_of_eq hroot_fix] at hm
      exact a.2 hm.symm
    exact ⟨m, Subtype.ext ((hiter_sub m b hm_lt).trans hm)⟩
  let bagC : C.supp → {t : T.Node // t ≠ T.root} := fun x => ⟨T.bag x.1.1, hnot_root x⟩
  let rC := F'.rootOf (bagC ⟨v₀, hv₀⟩)
  have hroot_C : ∀ x : C.supp, F'.rootOf (bagC x) = rC := fun x => by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (x.2.trans hv₀.symm)
    suffices h : ∀ {a b : ↑Uᶜ} (q : (G.induce Uᶜ).Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp),
        F'.rootOf (bagC ⟨a, ha⟩) = F'.rootOf (bagC ⟨b, hb⟩) from h w x.2 hv₀
    intro a b q
    induction q with
    | nil => intro _ _; rfl
    | @cons x y z hxy q ih =>
      intro hx hz
      have hy : y ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)).symm.trans hx
      have h1 : F'.rootOf (bagC ⟨x, hx⟩) = F'.rootOf (bagC ⟨y, hy⟩) := by
        rcases T.adj_comparable hxy with h | h
        · exact (hanc_lift _ _ h).rootOf_eq
        · exact (hanc_lift _ _ h).rootOf_eq.symm
      exact h1.trans (ih hy hz)
  let NodeC := {t : {t : T.Node // t ≠ T.root} // F'.rootOf t = rC}
  let pC : NodeC → NodeC := fun t => ⟨F'.parent t.1, (F'.rootOf_parent t.1).trans t.2⟩
  have hiter_C : ∀ m (t : NodeC), (pC^[m] t).1 = F'.parent^[m] t.1 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg F'.parent (ih t)
  let FC : RootedForest NodeC := {
    parent := pC
    depthBound := d
    reachesRoot := fun t => by
      obtain ⟨m, hm, hmfix⟩ := F'.reachesRoot t.1
      refine ⟨m, hm, Subtype.ext ?_⟩
      change F'.parent (pC^[m] t).1 = (pC^[m] t).1
      rw [hiter_C m t]; exact hmfix
  }
  have hrC_mem : F'.rootOf rC = rC := F'.rootOf_eq_self (F'.parent_rootOf _)
  have hroot_FC : ∀ t : NodeC, FC.rootOf t = ⟨rC, hrC_mem⟩ := fun t => by
    have hfix : FC.parent (FC.rootOf t) = FC.rootOf t := FC.parent_rootOf t
    have hfix' : F'.parent (FC.rootOf t).1 = (FC.rootOf t).1 := congrArg Subtype.val hfix
    have h1 : F'.rootOf (FC.rootOf t).1 = (FC.rootOf t).1 := F'.rootOf_eq_self hfix'
    exact Subtype.ext (h1.symm.trans (FC.rootOf t).2)
  have : Finite T.Node := T.nodeFinite
  refine hasDFoldVertexCoverLe_of_fatElimTree ⟨{
    Node := NodeC
    forest := FC
    root := ⟨rC, hrC_mem⟩
    rootOf_eq := hroot_FC
    depth_le := le_rfl
    bag := fun x => ⟨bagC x, hroot_C x⟩
    bag_card_le := fun t => by
      let f : C.supp → W := fun x => x.1.1
      have hinj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
      have hsub : f '' ((fun x : C.supp => (⟨bagC x, hroot_C x⟩ : NodeC)) ⁻¹' {t}) ⊆
          T.bag ⁻¹' {t.1.1} := by
        rintro _ ⟨x, hx, rfl⟩
        exact congrArg (fun z : NodeC => z.1.1) hx
      calc ((fun x : C.supp => (⟨bagC x, hroot_C x⟩ : NodeC)) ⁻¹' {t}).ncard
          = (f '' ((fun x : C.supp => (⟨bagC x, hroot_C x⟩ : NodeC)) ⁻¹' {t})).ncard :=
            (Set.ncard_image_of_injective _ hinj).symm
        _ ≤ (T.bag ⁻¹' {t.1.1}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ k := T.bag_card_le t.1.1
    adj_comparable := fun {x y} hxy => by
      rcases T.adj_comparable hxy with h | h
      · obtain ⟨m, hm⟩ := hanc_lift (bagC x) (bagC y) h
        exact Or.inl ⟨m, Subtype.ext ((hiter_C m _).trans hm)⟩
      · obtain ⟨m, hm⟩ := hanc_lift (bagC y) (bagC x) h
        exact Or.inr ⟨m, Subtype.ext ((hiter_C m _).trans hm)⟩
  }⟩

private instance finite_mem_list (L : List ℕ) : Finite {x : ℕ | x ∈ L} :=
  Finite.of_injective
    (fun x : {x : ℕ | x ∈ L} =>
      (⟨L.idxOf x.1, List.idxOf_lt_length_iff.mpr x.2⟩ : Fin L.length))
    (fun a b h => Subtype.ext <| by
      have hv : L.idxOf a.1 = L.idxOf b.1 := congrArg Fin.val h
      have ha : L.idxOf a.1 < L.length := List.idxOf_lt_length_iff.mpr a.2
      have hb : L.idxOf b.1 < L.length := List.idxOf_lt_length_iff.mpr b.2
      calc a.1 = L[L.idxOf a.1]'ha := (List.getElem_idxOf ha).symm
        _ = L[L.idxOf b.1]'hb := by simp [hv]
        _ = b.1 := List.getElem_idxOf hb)

/-- Factored branching invariant for `dfsBranchFat`, parameterized by the depth-`d'` specification
of `dfsSolveFat`. -/
private lemma dfsBranchFat_spec {d' : ℕ} {G : Cslib.Complexity.Graph} {k : ℕ}
    (ih_solve : ∀ S : List ℕ,
      (∀ T, dfsSolveFat d' G k S = Sum.inl T → T.IsValidForSub G S.dedup (d' + 1) k) ∧
      (IsConnectedSub G S.dedup → ∀ O, dfsSolveFat d' G k S = Sum.inr O →
        IsConnectedSub G O ∧ O.Nodup ∧ (∀ v ∈ O, v ∈ S.dedup) ∧
        O.length ≤ dfsObsBound d' k ∧
        ¬ HasDFoldVertexCoverLe (d' + 1) (G.toSimpleGraph.induce {x | x ∈ O}) k))
    {S' : List ℕ} (hS'nd : S'.Nodup) :
    ∀ (remDepth : ℕ) (U : List ℕ), U.Nodup → (∀ v ∈ U, v ∈ S') → remDepth + U.length = k →
      (∀ T, dfsBranchFat d' G k S' remDepth U = Sum.inl T →
        T.IsValidForSub G S' (d' + 2) k) ∧
      (∀ accObs, dfsBranchFat d' G k S' remDepth U = Sum.inr accObs →
        accObs ≠ [] ∧ accObs.Nodup ∧ (∀ v ∈ accObs, v ∈ S') ∧
        accObs.length ≤ branchObsBound (dfsObsBound d' k) remDepth ∧
        ∀ (O : List ℕ), (∀ w ∈ accObs, w ∈ O) → (∀ u ∈ U, u ∈ O) → (∀ w ∈ O, w ∈ S') →
          ∀ (Ustar : Set {x // x ∈ O}), Ustar.ncard ≤ k →
            (∀ u ∈ U, ∀ hu : u ∈ O, (⟨u, hu⟩ : {x // x ∈ O}) ∈ Ustar) →
            ¬ ∀ K : ((G.toSimpleGraph.induce {x | x ∈ O}).induce Ustarᶜ).ConnectedComponent,
              HasDFoldVertexCoverLe (d' + 1)
                (((G.toSimpleGraph.induce {x | x ∈ O}).induce Ustarᶜ).induce K.supp) k) := by
  intro remDepth
  induction remDepth with
  | zero =>
    intro U hUnd hUsub hsum
    rw [dfsBranchFat]
    set rem := S'.filter fun v => !(U.any (· == v))
    set comps := componentsOf G rem
    set results := comps.map fun C => dfsSolveFat d' G k C
    have hrem_nd : rem.Nodup := hS'nd.filter _
    have hrem_iff : ∀ v, v ∈ rem ↔ v ∈ S' ∧ v ∉ U := by
      intro v
      simp only [rem, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 v h rfl⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun w hw hwv => h2 (hwv ▸ hw)⟩⟩
    have hC_nd : ∀ C ∈ comps, C.Nodup := fun C hC =>
      (mem_componentsOf_sublist hC).nodup hrem_nd
    have hC_conn : ∀ C ∈ comps, IsConnectedSub G C := fun C hC =>
      ⟨mem_componentsOf_nonempty hC, fun u hu v hv => mem_componentsOf_connected hC hu hv⟩
    cases hfind : results.find? Sum.isRight with
    | none =>
      dsimp only
      have hall_inl : ∀ C ∈ comps, ∃ T, dfsSolveFat d' G k C = Sum.inl T := by
        intro C hC
        cases hres : dfsSolveFat d' G k C with
        | inl T => exact ⟨T, rfl⟩
        | inr O =>
          have hmem : Sum.inr O ∈ results := List.mem_map.mpr ⟨C, hC, hres⟩
          exact absurd ((List.find?_eq_none.mp hfind) _ hmem) (by simp)
      set trees := results.filterMap fun r => match r with | Sum.inl T => some T | _ => none
      have htrees_len : comps.length = trees.length := by
        simp only [trees, results]
        clear hfind trees results hC_nd hC_conn
        revert hall_inl
        generalize comps = cs0
        intro hall_inl
        induction cs0 with
        | nil => simp
        | cons C cs ih =>
          obtain ⟨T, hT⟩ := hall_inl C List.mem_cons_self
          simp [hT, ih fun C' hC' => hall_inl C' (List.mem_cons_of_mem C hC')]
      refine ⟨fun T hT => ?_, fun _ h => nomatch h⟩
      have hTeq : T = mergeFat U trees := (Sum.inl.inj hT).symm
      subst hTeq
      refine mergeFat_valid hUnd (by omega) hUsub htrees_len
        (fun C hC v hv => (hrem_iff v).mp ((mem_componentsOf_sublist hC).subset hv))
        (fun v hvS hvU => by
          obtain ⟨C, hC, hvC, _⟩ := exists_unique_mem_componentsOf (G := G)
            ((hrem_iff v).mpr ⟨hvS, hvU⟩)
          exact ⟨C, hC, hvC⟩)
        (componentsOf_disjoint hrem_nd)
        (fun u huS huU v hvS hvU huv => by
          obtain ⟨C, hC, huC, _⟩ := exists_unique_mem_componentsOf (G := G)
            ((hrem_iff u).mpr ⟨huS, huU⟩)
          have hvrem : v ∈ rem := (hrem_iff v).mpr ⟨hvS, hvU⟩
          have hreach : (G.toSimpleGraph.induce {x | x ∈ rem}).Reachable
              ⟨u, (hrem_iff u).mpr ⟨huS, huU⟩⟩ ⟨v, hvrem⟩ :=
            SimpleGraph.Adj.reachable (G := G.toSimpleGraph.induce {x | x ∈ rem})
              (u := ⟨u, (hrem_iff u).mpr ⟨huS, huU⟩⟩) (v := ⟨v, hvrem⟩) huv
          have hvC : v ∈ C := by
            simp only [componentsOf_eq, List.mem_map, List.mem_filter] at hC
            obtain ⟨r₀, ⟨hr₀, _⟩, rfl⟩ := hC
            obtain ⟨_, _, h1⟩ := (mem_reachableIn_iff G rem r₀ u).1 huC
            exact (mem_reachableIn_iff G rem r₀ v).2 ⟨hr₀, hvrem, h1.trans hreach⟩
          exact ⟨C, hC, huC, hvC⟩)
        (fun idx hidx => by
          have hget : ∀ (L : List (List ℕ))
              (hL : ∀ C ∈ L, ∃ T, dfsSolveFat d' G k C = Sum.inl T)
              (i : ℕ) (hi : i < (L.map (dfsSolveFat d' G k) |>.filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none).length),
              dfsSolveFat d' G k (L[i]'(by
                have hlen : (L.map (dfsSolveFat d' G k) |>.filterMap fun r =>
                    match r with | Sum.inl T => some T | _ => none).length = L.length := by
                  clear hi i
                  revert hL
                  induction L with
                  | nil => intro _; rfl
                  | cons c cs ih =>
                    intro hL
                    obtain ⟨t, ht⟩ := hL c List.mem_cons_self
                    simp only [List.map_cons, List.filterMap_cons, ht, List.length_cons]
                    exact congrArg Nat.succ (ih fun x hx => hL x (List.mem_cons_of_mem c hx))
                omega)) =
              Sum.inl ((L.map (dfsSolveFat d' G k) |>.filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none)[i]) := by
            intro L; induction L with
            | nil => intro _ _ hi; simp at hi
            | cons c cs ih =>
              intro hL i hi
              obtain ⟨t, ht⟩ := hL c List.mem_cons_self
              cases i with
              | zero => simp [ht]
              | succ i' =>
                simpa [ht] using ih (fun x hx => hL x (List.mem_cons_of_mem c hx)) i'
                  (by simpa [ht] using hi)
          have hC_res := hget comps hall_inl idx hidx
          have hC_dedup : comps[idx].dedup = comps[idx] :=
            List.Nodup.dedup (hC_nd _ (List.getElem_mem _))
          simpa [hC_dedup] using (ih_solve comps[idx]).1 trees[idx] hC_res)
    | some r =>
      cases r with
      | inl _ => have := List.find?_some hfind; simp at this
      | inr obs =>
        dsimp only
        have hmem_res : Sum.inr obs ∈ results := List.mem_of_find?_eq_some hfind
        obtain ⟨C, hC, hCres⟩ := List.mem_map.mp hmem_res
        have hC_dedup : C.dedup = C := List.Nodup.dedup (hC_nd C hC)
        have hobs := (ih_solve C).2 (by rw [hC_dedup]; exact hC_conn C hC) obs hCres
        rw [hC_dedup] at hobs
        obtain ⟨hOconn, hOnd, hOsubC, hOlen, hOno⟩ := hobs
        refine ⟨(fun _ h => nomatch h), fun accObs hacc => ?_⟩
        rcases Sum.inr.inj hacc with rfl
        have hOsubS : ∀ v ∈ obs, v ∈ S' := fun v hv =>
          ((hrem_iff v).mp ((mem_componentsOf_sublist hC).subset (hOsubC v hv))).1
        have hOdisjU : ∀ v ∈ obs, v ∉ U := fun v hv =>
          ((hrem_iff v).mp ((mem_componentsOf_sublist hC).subset (hOsubC v hv))).2
        refine ⟨hOconn.1, hOnd, hOsubS, by simpa [branchObsBound_zero,
          branchObsBound_succ] using hOlen, fun O hobsO hUinO _ Ustar hUcard hUsub_star hK => ?_⟩
        have hhit : ∃ v ∈ obs, ∃ hvO : v ∈ O, (⟨v, hvO⟩ : {x // x ∈ O}) ∈ Ustar := by
          by_contra hmiss
          push Not at hmiss
          obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil obs hOconn.1
          let K := ((G.toSimpleGraph.induce {x | x ∈ O}).induce Ustarᶜ).connectedComponentMk
            ⟨⟨v₀, hobsO v₀ hv₀⟩, hmiss v₀ hv₀ (hobsO v₀ hv₀)⟩
          have hmap : ∀ x : {z // z ∈ obs},
              ⟨⟨x.1, hobsO x.1 x.2⟩, hmiss x.1 x.2 (hobsO x.1 x.2)⟩ ∈ K.supp := by
            intro x
            obtain ⟨p⟩ := hOconn.2 x.1 x.2 v₀ hv₀
            let f : G.toSimpleGraph.induce {z | z ∈ obs} →g
                (G.toSimpleGraph.induce {z | z ∈ O}).induce Ustarᶜ :=
              ⟨fun z => ⟨⟨z.1, hobsO z.1 z.2⟩, hmiss z.1 z.2 (hobsO z.1 z.2)⟩, fun h => h⟩
            exact SimpleGraph.ConnectedComponent.sound ⟨p.map f⟩
          let g : G.toSimpleGraph.induce {z | z ∈ obs} →g
              ((G.toSimpleGraph.induce {z | z ∈ O}).induce Ustarᶜ).induce K.supp :=
            ⟨fun z => ⟨⟨⟨z.1, hobsO z.1 z.2⟩, hmiss z.1 z.2 (hobsO z.1 z.2)⟩, hmap z⟩, fun h => h⟩
          have hginj : Function.Injective g := fun a b h =>
            Subtype.ext (congrArg (fun z => z.1.1.1) h)
          exact hOno ((hK K).of_hom_injective (Nat.succ_pos d') g hginj)
        obtain ⟨v, hvobs, hvO, hvStar⟩ := hhit
        let f : Fin (v :: U).length → {x // x ∈ O} := fun idx =>
          ⟨(v :: U)[idx.1], by
            rcases List.mem_cons.mp (List.getElem_mem idx.2) with h | h
            · rw [h]; exact hvO
            · exact hUinO _ h⟩
        have hfinj : Function.Injective f := fun a b h => by
          have hnd_vU : (v :: U).Nodup := List.nodup_cons.mpr ⟨hOdisjU v hvobs, hUnd⟩
          exact (List.nodup_iff_injective_getElem.mp hnd_vU) (congrArg Subtype.val h)
        have hsub_star : Set.range f ⊆ Ustar := by
          rintro _ ⟨idx, rfl⟩
          cases hi : idx.1 with
          | zero =>
            have heq' : f idx = ⟨v, hvO⟩ := Subtype.ext (by simp [f, hi])
            rw [heq']; exact hvStar
          | succ i' =>
            have hmemU : (v :: U)[idx.1] ∈ U := by
              simp only [hi, List.getElem_cons_succ]; exact List.getElem_mem _
            exact hUsub_star _ hmemU _
        have hcard_ge : k + 1 ≤ Ustar.ncard := by
          calc k + 1 = (v :: U).length := by simp; omega
            _ = Nat.card (Fin (v :: U).length) := (Nat.card_fin _).symm
            _ = (Set.univ : Set (Fin (v :: U).length)).ncard := (Set.ncard_univ _).symm
            _ = (f '' Set.univ).ncard := (Set.ncard_image_of_injective _ hfinj).symm
            _ = (Set.range f).ncard := by rw [Set.image_univ]
            _ ≤ Ustar.ncard := Set.ncard_le_ncard hsub_star (Set.toFinite _)
        omega
  | succ r ih =>
    intro U hUnd hUsub hsum
    rw [dfsBranchFat]
    set rem := S'.filter fun v => !(U.any (· == v))
    set comps := componentsOf G rem
    set results := comps.map fun C => dfsSolveFat d' G k C
    have hrem_nd : rem.Nodup := hS'nd.filter _
    have hrem_iff : ∀ v, v ∈ rem ↔ v ∈ S' ∧ v ∉ U := by
      intro v
      simp only [rem, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 v h rfl⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun w hw hwv => h2 (hwv ▸ hw)⟩⟩
    have hC_nd : ∀ C ∈ comps, C.Nodup := fun C hC =>
      (mem_componentsOf_sublist hC).nodup hrem_nd
    have hC_conn : ∀ C ∈ comps, IsConnectedSub G C := fun C hC =>
      ⟨mem_componentsOf_nonempty hC, fun u hu v hv => mem_componentsOf_connected hC hu hv⟩
    cases hfind : results.find? Sum.isRight with
    | none =>
      dsimp only
      have hall_inl : ∀ C ∈ comps, ∃ T, dfsSolveFat d' G k C = Sum.inl T := by
        intro C hC
        cases hres : dfsSolveFat d' G k C with
        | inl T => exact ⟨T, rfl⟩
        | inr O =>
          have hmem : Sum.inr O ∈ results := List.mem_map.mpr ⟨C, hC, hres⟩
          exact absurd ((List.find?_eq_none.mp hfind) _ hmem) (by simp)
      set trees := results.filterMap fun r => match r with | Sum.inl T => some T | _ => none
      have htrees_len : comps.length = trees.length := by
        simp only [trees, results]
        clear hfind trees results hC_nd hC_conn
        revert hall_inl
        generalize comps = cs0
        intro hall_inl
        induction cs0 with
        | nil => simp
        | cons C cs ih' =>
          obtain ⟨T, hT⟩ := hall_inl C List.mem_cons_self
          simp [hT, ih' fun C' hC' => hall_inl C' (List.mem_cons_of_mem C hC')]
      refine ⟨fun T hT => ?_, fun _ h => nomatch h⟩
      have hTeq : T = mergeFat U trees := (Sum.inl.inj hT).symm
      subst hTeq
      refine mergeFat_valid hUnd (by omega) hUsub htrees_len
        (fun C hC v hv => (hrem_iff v).mp ((mem_componentsOf_sublist hC).subset hv))
        (fun v hvS hvU => by
          obtain ⟨C, hC, hvC, _⟩ := exists_unique_mem_componentsOf (G := G)
            ((hrem_iff v).mpr ⟨hvS, hvU⟩)
          exact ⟨C, hC, hvC⟩)
        (componentsOf_disjoint hrem_nd)
        (fun u huS huU v hvS hvU huv => by
          obtain ⟨C, hC, huC, _⟩ := exists_unique_mem_componentsOf (G := G)
            ((hrem_iff u).mpr ⟨huS, huU⟩)
          have hvrem : v ∈ rem := (hrem_iff v).mpr ⟨hvS, hvU⟩
          have hreach : (G.toSimpleGraph.induce {x | x ∈ rem}).Reachable
              ⟨u, (hrem_iff u).mpr ⟨huS, huU⟩⟩ ⟨v, hvrem⟩ :=
            SimpleGraph.Adj.reachable (G := G.toSimpleGraph.induce {x | x ∈ rem})
              (u := ⟨u, (hrem_iff u).mpr ⟨huS, huU⟩⟩) (v := ⟨v, hvrem⟩) huv
          have hvC : v ∈ C := by
            simp only [componentsOf_eq, List.mem_map, List.mem_filter] at hC
            obtain ⟨r₀, ⟨hr₀, _⟩, rfl⟩ := hC
            obtain ⟨_, _, h1⟩ := (mem_reachableIn_iff G rem r₀ u).1 huC
            exact (mem_reachableIn_iff G rem r₀ v).2 ⟨hr₀, hvrem, h1.trans hreach⟩
          exact ⟨C, hC, huC, hvC⟩)
        (fun idx hidx => by
          have hget : ∀ (L : List (List ℕ))
              (hL : ∀ C ∈ L, ∃ T, dfsSolveFat d' G k C = Sum.inl T)
              (i : ℕ) (hi : i < (L.map (dfsSolveFat d' G k) |>.filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none).length),
              dfsSolveFat d' G k (L[i]'(by
                have hlen : (L.map (dfsSolveFat d' G k) |>.filterMap fun r =>
                    match r with | Sum.inl T => some T | _ => none).length = L.length := by
                  clear hi i
                  revert hL
                  induction L with
                  | nil => intro _; rfl
                  | cons c cs ih' =>
                    intro hL
                    obtain ⟨t, ht⟩ := hL c List.mem_cons_self
                    simp only [List.map_cons, List.filterMap_cons, ht, List.length_cons]
                    exact congrArg Nat.succ (ih' fun x hx => hL x (List.mem_cons_of_mem c hx))
                omega)) =
              Sum.inl ((L.map (dfsSolveFat d' G k) |>.filterMap fun r =>
                match r with | Sum.inl T => some T | _ => none)[i]) := by
            intro L; induction L with
            | nil => intro _ _ hi; simp at hi
            | cons c cs ih' =>
              intro hL i hi
              obtain ⟨t, ht⟩ := hL c List.mem_cons_self
              cases i with
              | zero => simp [ht]
              | succ i' =>
                simpa [ht] using ih' (fun x hx => hL x (List.mem_cons_of_mem c hx)) i'
                  (by simpa [ht] using hi)
          have hC_res := hget comps hall_inl idx hidx
          have hC_dedup : comps[idx].dedup = comps[idx] :=
            List.Nodup.dedup (hC_nd _ (List.getElem_mem _))
          simpa [hC_dedup] using (ih_solve comps[idx]).1 trees[idx] hC_res)
    | some res =>
      cases res with
      | inl _ => have := List.find?_some hfind; simp at this
      | inr obs =>
        dsimp only
        have hmem_res : Sum.inr obs ∈ results := List.mem_of_find?_eq_some hfind
        obtain ⟨C, hC, hCres⟩ := List.mem_map.mp hmem_res
        have hC_dedup : C.dedup = C := List.Nodup.dedup (hC_nd C hC)
        have hobs := (ih_solve C).2 (by rw [hC_dedup]; exact hC_conn C hC) obs hCres
        rw [hC_dedup] at hobs
        obtain ⟨hOconn, hOnd, hOsubC, hOlen, hOno⟩ := hobs
        have hOsubS : ∀ v ∈ obs, v ∈ S' := fun v hv =>
          ((hrem_iff v).mp ((mem_componentsOf_sublist hC).subset (hOsubC v hv))).1
        have hOdisjU : ∀ v ∈ obs, v ∉ U := fun v hv =>
          ((hrem_iff v).mp ((mem_componentsOf_sublist hC).subset (hOsubC v hv))).2
        let stepF : FatElimData ⊕ List ℕ → ℕ → FatElimData ⊕ List ℕ := fun acc v =>
          match acc with
          | Sum.inl T => Sum.inl T
          | Sum.inr accObs =>
            match dfsBranchFat d' G k S' r (v :: U) with
            | Sum.inl T => Sum.inl T
            | Sum.inr subObs => Sum.inr (accObs ++ subObs).dedup
        have hfold : ∀ (vs : List ℕ) (init : List ℕ), (∀ v ∈ vs, v ∈ obs) →
            init ≠ [] → init.Nodup → (∀ x ∈ init, x ∈ S') →
            (∀ T, vs.foldl stepF (Sum.inr init) = Sum.inl T →
              T.IsValidForSub G S' (d' + 2) k) ∧
            (∀ out, vs.foldl stepF (Sum.inr init) = Sum.inr out →
              out ≠ [] ∧ out.Nodup ∧ (∀ x ∈ out, x ∈ S') ∧
              (∀ x ∈ init, x ∈ out) ∧
              out.length ≤ init.length + vs.length * branchObsBound (dfsObsBound d' k) r ∧
              ∀ v ∈ vs, ∃ subObs, dfsBranchFat d' G k S' r (v :: U) = Sum.inr subObs ∧
                ∀ x ∈ subObs, x ∈ out) := by
          intro vs
          induction vs with
          | nil =>
            intro init _ hne hnd hsub
            exact ⟨(fun _ h => nomatch h), fun out hout => by
              have heq : out = init := (Sum.inr.inj hout).symm
              subst heq
              exact ⟨hne, hnd, hsub, fun _ h => h, by simp, fun _ h => nomatch h⟩⟩
          | cons v vs ihv =>
            intro init hvs hne hnd hsub
            have hvobs : v ∈ obs := hvs v List.mem_cons_self
            have hvU_nd : (v :: U).Nodup := List.nodup_cons.mpr ⟨hOdisjU v hvobs, hUnd⟩
            have hvU_sub : ∀ x ∈ v :: U, x ∈ S' := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxU
              · exact hOsubS x hvobs
              · exact hUsub x hxU
            obtain ⟨hb_inl, hb_inr⟩ := ih (v :: U) hvU_nd hvU_sub (by simp; omega)
            dsimp only [List.foldl, stepF]
            cases hbr : dfsBranchFat d' G k S' r (v :: U) with
            | inl T =>
              have hconst : ∀ (ws : List ℕ), ws.foldl stepF (Sum.inl T) = Sum.inl T := by
                intro ws; induction ws with
                | nil => rfl
                | cons _ _ ihw => exact ihw
              rw [hconst]
              exact ⟨fun T' hT' => by
                have heq : T' = T := (Sum.inl.inj hT').symm; subst heq; exact hb_inl T' hbr,
                fun _ h => nomatch h⟩
            | inr subObs =>
              obtain ⟨_, _, hsubS, hsubLen, _⟩ := hb_inr subObs hbr
              set nextInit := (init ++ subObs).dedup
              have hnext_ne : nextInit ≠ [] := by
                obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil init hne
                intro hemp
                have hmem : x₀ ∈ nextInit := List.mem_dedup.mpr (List.mem_append_left _ hx₀)
                rw [hemp] at hmem; exact nomatch hmem
              have hnext_sub : ∀ x ∈ nextInit, x ∈ S' := fun x hx => by
                rcases List.mem_append.mp (List.mem_dedup.mp hx) with h | h
                · exact hsub x h
                · exact hsubS x h
              obtain ⟨hrest_inl, hrest_inr⟩ := ihv nextInit
                (fun w hw => hvs w (List.mem_cons_of_mem v hw)) hnext_ne
                (List.nodup_dedup _) hnext_sub
              refine ⟨hrest_inl, fun out hout => ?_⟩
              obtain ⟨hout_ne, hout_nd, hout_sub, hout_init, hout_len, hout_vs⟩ :=
                hrest_inr out hout
              have hnext_len : nextInit.length ≤ init.length + subObs.length :=
                (List.Sublist.length_le (List.dedup_sublist _)).trans (by simp)
              refine ⟨hout_ne, hout_nd, hout_sub,
                fun x hx => hout_init x (List.mem_dedup.mpr (List.mem_append_left _ hx)),
                ?_, fun w hw => ?_⟩
              · simp only [List.length_cons]
                calc out.length
                    ≤ nextInit.length + vs.length * branchObsBound (dfsObsBound d' k) r := hout_len
                  _ ≤ init.length + subObs.length +
                        vs.length * branchObsBound (dfsObsBound d' k) r := by omega
                  _ ≤ init.length + branchObsBound (dfsObsBound d' k) r +
                        vs.length * branchObsBound (dfsObsBound d' k) r := by omega
                  _ = init.length + (vs.length + 1) * branchObsBound (dfsObsBound d' k) r := by ring
              · rcases List.mem_cons.mp hw with rfl | hwvs
                · exact ⟨subObs, hbr, fun x hx =>
                    hout_init x (List.mem_dedup.mpr (List.mem_append_right _ hx))⟩
                · exact hout_vs w hwvs
        obtain ⟨hfinl, hfinr⟩ := hfold obs obs (fun _ h => h) hOconn.1 hOnd hOsubS
        refine ⟨hfinl, fun out hout => ?_⟩
        obtain ⟨hout_ne, hout_nd, hout_sub, hout_obs, hout_len, hout_all⟩ := hfinr out hout
        refine ⟨hout_ne, hout_nd, hout_sub, ?_, fun O houtO hUinO hOS Ustar hUcard hUstar hK => ?_⟩
        · dsimp only [branchObsBound_zero, branchObsBound_succ]
          have hmul : obs.length * branchObsBound (dfsObsBound d' k) r ≤
              dfsObsBound d' k * branchObsBound (dfsObsBound d' k) r :=
            Nat.mul_le_mul_right _ hOlen
          omega
        · have hhit : ∃ v ∈ obs, ∃ hvO : v ∈ O, (⟨v, hvO⟩ : {x // x ∈ O}) ∈ Ustar := by
            by_contra hmiss
            push Not at hmiss
            obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil obs hOconn.1
            have hobsO : ∀ x ∈ obs, x ∈ O := fun x hx => houtO x (hout_obs x hx)
            let K := ((G.toSimpleGraph.induce {x | x ∈ O}).induce Ustarᶜ).connectedComponentMk
              ⟨⟨v₀, hobsO v₀ hv₀⟩, hmiss v₀ hv₀ (hobsO v₀ hv₀)⟩
            have hmap : ∀ x : {z // z ∈ obs},
                ⟨⟨x.1, hobsO x.1 x.2⟩, hmiss x.1 x.2 (hobsO x.1 x.2)⟩ ∈ K.supp := by
              intro x
              obtain ⟨p⟩ := hOconn.2 x.1 x.2 v₀ hv₀
              let f : G.toSimpleGraph.induce {z | z ∈ obs} →g
                  (G.toSimpleGraph.induce {z | z ∈ O}).induce Ustarᶜ :=
                ⟨fun z => ⟨⟨z.1, hobsO z.1 z.2⟩, hmiss z.1 z.2 (hobsO z.1 z.2)⟩, fun h => h⟩
              exact SimpleGraph.ConnectedComponent.sound ⟨p.map f⟩
            let g : G.toSimpleGraph.induce {z | z ∈ obs} →g
                ((G.toSimpleGraph.induce {z | z ∈ O}).induce Ustarᶜ).induce K.supp :=
              ⟨fun z => ⟨⟨⟨z.1, hobsO z.1 z.2⟩, hmiss z.1 z.2 (hobsO z.1 z.2)⟩, hmap z⟩, fun h => h⟩
            have hginj : Function.Injective g := fun a b h =>
              Subtype.ext (congrArg (fun z => z.1.1.1) h)
            exact hOno ((hK K).of_hom_injective (Nat.succ_pos d') g hginj)
          obtain ⟨v, hvobs, hvO, hvStar⟩ := hhit
          obtain ⟨subObs, hbr, hsub_out⟩ := hout_all v hvobs
          have hvU_nd : (v :: U).Nodup := List.nodup_cons.mpr ⟨hOdisjU v hvobs, hUnd⟩
          have hvU_sub : ∀ x ∈ v :: U, x ∈ S' := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxU
            · exact hOsubS x hvobs
            · exact hUsub x hxU
          have hno := (ih (v :: U) hvU_nd hvU_sub (by simp; omega)).2 subObs hbr
          exact hno.2.2.2.2 O (fun x hx => houtO x (hsub_out x hx))
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxU
              · exact hvO
              · exact hUinO x hxU)
            hOS Ustar hUcard
            (fun x hx hxO => by
              rcases List.mem_cons.mp hx with rfl | hxU
              · exact hvStar
              · exact hUstar x hxU hxO)
            hK

/-- Joint soundness, completeness, and obstruction-size invariant for `dfsSolveFat`. -/
private lemma dfsSolveFat_spec :
    ∀ (d' : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ),
      (∀ T, dfsSolveFat d' G k S = Sum.inl T → T.IsValidForSub G S.dedup (d' + 1) k) ∧
      (IsConnectedSub G S.dedup → ∀ O, dfsSolveFat d' G k S = Sum.inr O →
        IsConnectedSub G O ∧ O.Nodup ∧ (∀ v ∈ O, v ∈ S.dedup) ∧
        O.length ≤ dfsObsBound d' k ∧
        ¬ HasDFoldVertexCoverLe (d' + 1) (G.toSimpleGraph.induce {x | x ∈ O}) k)
  | 0, G, k, S => by
      rw [dfsSolveFat]
      set U := S.dedup
      have hUnd : U.Nodup := List.nodup_dedup S
      split_ifs with hle
      · refine ⟨fun T hT => ?_, fun _ _ h => nomatch h⟩
        have hTeq : T = [(0, U)] := (Sum.inl.inj hT).symm
        subst hTeq
        refine ⟨Or.inr (by simp), fun i hi => ?_, fun v hv => ⟨0, by simp, hv⟩,
          fun i hi j hj hne => by simp at hi hj; omega, fun i hi j hj _ _ _ _ _ => by
            simp only [List.length_singleton] at hi hj
            left; exact ⟨0, by simp [Function.iterate_zero_apply]; omega⟩⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        exact ⟨fun _ => rfl, (fun h => nomatch h), hUnd, hle, fun _ h => h, 0, by omega, rfl⟩
      · refine ⟨(fun _ h => nomatch h), fun hconn O hO => ?_⟩
        have hOeq : O = growConnected G U (min k U.length) := (Sum.inr.inj hO).symm
        subst hOeq
        have hlt : k < U.length := Nat.lt_of_not_le hle
        have hmin : min k U.length = k := Nat.min_eq_left hlt.le
        rw [hmin]
        obtain ⟨hRconn, hRnd, hRsub, hRlen⟩ := growConnected_spec hconn hUnd k hlt
        refine ⟨hRconn, hRnd, hRsub, by simp [dfsObsBound_zero, hRlen], ?_⟩
        rw [hasDFoldVertexCoverLe_one_iff]
        have hcard : Nat.card {x : ℕ // x ∈ growConnected G U k} = k + 1 := by
          rw [Nat.card_eq_fintype_card]
          have hfin : Fintype.card {x : ℕ // x ∈ growConnected G U k} =
              (growConnected G U k).toFinset.card := by
            rw [← Fintype.card_coe]; exact Fintype.card_congr
              (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)
          rw [hfin, List.toFinset_card_of_nodup hRnd, hRlen]
        change ¬ Nat.card {x : ℕ // x ∈ growConnected G U k} ≤ k
        omega
  | d' + 1, G, k, S => by
      rw [dfsSolveFat]
      set S' := S.dedup
      have hS'nd : S'.Nodup := List.nodup_dedup S
      split_ifs with hemp
      · have hnil : S' = [] := List.isEmpty_iff.mp hemp
        refine ⟨fun T hT => ?_, fun _ _ h => nomatch h⟩
        have hTeq : T = [] := (Sum.inl.inj hT).symm
        subst hTeq
        refine ⟨Or.inl hnil, (fun _ hi => nomatch hi),
          (fun v hv => by rw [hnil] at hv; exact nomatch hv),
          (fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
      dsimp only
      split_ifs with hlong
      · refine ⟨(fun _ h => nomatch h), fun hconn O hO => ?_⟩
        have hS'ne : S' ≠ [] := hconn.1
        set L := cappedPow2 ((d' + 2) * k) (S'.length + 1)
        have hL_eq : L = min (2 ^ ((d' + 2) * k)) (S'.length + 1) := cappedPow2_eq _ _
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hlong
        obtain ⟨hL_le, hfront_ne⟩ := hlong
        have hL_pow : L = 2 ^ ((d' + 2) * k) := by omega
        have hminL : min L S'.length = L := Nat.min_eq_left hL_le
        have hOeq : O = bfsPath (bfsLayers G S' (min L S'.length)).1 L
            ((bfsLayers G S' (min L S'.length)).2.headD 0) := (Sum.inr.inj hO).symm
        subst hOeq
        have hinv := bfsLayers_inv (G := G) hS'nd hS'ne (min L S'.length)
        rw [hminL] at hinv
        set bfs := bfsLayers G S' L
        have hhead_mem : bfs.2.headD 0 ∈ bfs.2 := by
          cases hf : bfs.2 with
          | nil => exact (hfront_ne (by simpa [bfs, hminL] using hf)).elim
          | cons a _ => simp
        obtain ⟨hseen_h, hlay_h⟩ := (hinv.front_iff (bfs.2.headD 0)).mp hhead_mem
        obtain ⟨hPnd, hPlen, _, _, hPsub, hPadj⟩ := bfsPath_spec hinv L (bfs.2.headD 0) hseen_h
          (by omega)
        set P := bfsPath bfs.1 L (bfs.2.headD 0)
        have hP_eq : bfsPath (bfsLayers G S' (min L S'.length)).1 L
            ((bfsLayers G S' (min L S'.length)).2.headD 0) = P := by simp [P, bfs, hminL]
        rw [hP_eq]
        have hPconn : IsConnectedSub G P := by
          have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hstep : ∀ i (hi : i < P.length), (G.toSimpleGraph.induce {x | x ∈ P}).Reachable
                ⟨P[0]'(by omega), List.getElem_mem _⟩ ⟨P[i], List.getElem_mem hi⟩ := by
            intro i; induction i with
            | zero => intro _; exact SimpleGraph.Reachable.refl _
            | succ i ih =>
              intro hi
              have hadj : (G.toSimpleGraph.induce {x | x ∈ P}).Adj
                  ⟨P[i]'(by omega), List.getElem_mem _⟩ ⟨P[i + 1], List.getElem_mem hi⟩ :=
                hPadj i hi
              exact (ih (by omega)).trans hadj.reachable
          refine ⟨hPne, fun u hu v hv => ?_⟩
          obtain ⟨iu, hiu, hueq⟩ := List.getElem_of_mem hu
          obtain ⟨iv, hiv, hveq⟩ := List.getElem_of_mem hv
          have h1 := hstep iu hiu
          have h2 := hstep iv hiv
          have hu' : (⟨P[iu], List.getElem_mem hiu⟩ : {x | x ∈ P}) = ⟨u, hu⟩ := Subtype.ext hueq
          have hv' : (⟨P[iv], List.getElem_mem hiv⟩ : {x | x ∈ P}) = ⟨v, hv⟩ := Subtype.ext hveq
          rw [hu'] at h1; rw [hv'] at h2
          exact h1.symm.trans h2
        refine ⟨hPconn, hPnd, fun x hx => (hPsub x hx).1, ?_, ?_⟩
        · dsimp only [dfsObsBound_zero, dfsObsBound_succ]
          have : P.length = 2 ^ ((d' + 2) * k) + 1 := by omega
          exact le_trans (le_of_eq this) (le_max_left _ _)
        · intro hhas
          have htd := treedepth_le_mul_of_hasDFoldVertexCoverLe hhas
          let P' : List {x // x ∈ P} := P.attach
          have hP'nd : P'.Nodup := List.nodup_attach.mpr hPnd
          have hP'len : 2 ^ ((d' + 2) * k) ≤ P'.length := by simp [P']; omega
          have hP'adj : ∀ i (hi : i + 1 < P'.length),
              (G.toSimpleGraph.induce {x | x ∈ P}).Adj P'[i] P'[i + 1] := by
            intro i hi
            have hi' : i + 1 < P.length := by simpa [P'] using hi
            simp only [SimpleGraph.induce_adj, P', List.getElem_attach]
            exact hPadj i hi'
          have hgt := treedepth_gt_of_simplePath P' hP'nd hP'len hP'adj
          have hmul_eq : (d' + 1 + 1) * k = (d' + 2) * k := rfl
          omega
      · have hS'ne : S' ≠ [] := fun h => hemp (by simp [h])
        set L := cappedPow2 ((d' + 2) * k) (S'.length + 1)
        have hL_eq : L = min (2 ^ ((d' + 2) * k)) (S'.length + 1) := cappedPow2_eq _ _
        set L' := min L S'.length
        have hinv := bfsLayers_inv (G := G) hS'nd hS'ne L'
        have hfront_empty : (bfsLayers G S' L').2 = [] := by
          by_cases hle : L ≤ S'.length
          · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              List.isEmpty_eq_false_iff, not_and, not_not] at hlong
            exact hlong hle
          · by_contra hne
            have hL'_eq : L' = S'.length := Nat.min_eq_right (by omega)
            obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
            obtain ⟨hseen_v, hlay_v⟩ := (hinv.front_iff v).mp hv
            obtain ⟨hPnd, hPlen, _, _, hPsub, _⟩ := bfsPath_spec hinv L' v hseen_v (by omega)
            have hcard : (bfsPath (bfsLayers G S' L').1 L' v).toFinset.card ≤ S'.toFinset.card :=
              Finset.card_le_card fun x hx =>
                List.mem_toFinset.mpr (hPsub x (List.mem_toFinset.mp hx)).1
            rw [List.toFinset_card_of_nodup hPnd, List.toFinset_card_of_nodup hS'nd] at hcard
            omega
        obtain ⟨hb_inl, hb_inr⟩ := dfsBranchFat_spec (dfsSolveFat_spec d' G k) hS'nd k []
          List.nodup_nil (fun _ h => nomatch h) (by simp)
        cases hbr : dfsBranchFat d' G k S' k [] with
        | inl T =>
          exact ⟨fun T' hT' => (Sum.inl.inj hT') ▸ hb_inl T hbr, fun _ _ h => nomatch h⟩
        | inr obsVerts =>
          refine ⟨(fun _ h => nomatch h), fun hconn O hO => ?_⟩
          have hOeq : O = connectToRoot (bfsLayers G S' L').1 L' obsVerts := (Sum.inr.inj hO).symm
          subst hOeq
          obtain ⟨hobs_ne, _, hobs_sub, hobs_len, hobs_no⟩ := hb_inr obsVerts hbr
          rw [hfront_empty] at hinv
          obtain ⟨hOconn, hOnd, hOsub, hobs_in_O, hOlen⟩ :=
            connectToRoot_spec hconn hinv hobs_ne hobs_sub
          refine ⟨hOconn, hOnd, hOsub, ?_, ?_⟩
          · dsimp only [dfsObsBound_zero, dfsObsBound_succ]
            have hL'_le : L' ≤ 2 ^ ((d' + 2) * k) := by omega
            calc (connectToRoot (bfsLayers G S' L').1 L' obsVerts).length
                ≤ obsVerts.length * (L' + 1) := hOlen
              _ ≤ branchObsBound (dfsObsBound d' k) k * (2 ^ ((d' + 2) * k) + 1) :=
                  Nat.mul_le_mul hobs_len (by omega)
              _ ≤ _ := le_max_right _ _
          · intro hhas
            obtain ⟨Ustar, hUcard, hK⟩ :=
              hasDFoldVertexCoverLe_succ_elim (Nat.succ_pos d') hhas
            exact hobs_no _ hobs_in_O (fun _ h => nomatch h) hOsub Ustar hUcard
              (fun _ h => nomatch h) hK

private lemma isValidForSub_dedup_iff {T : FatElimData} {G : Cslib.Complexity.Graph} {d k : ℕ} :
    T.IsValidForSub G G.vertices.dedup d k ↔ T.IsValidFor G d k := by
  have hmem : ∀ v, v ∈ G.vertices.dedup ↔ v ∈ G.vertices := fun _ => List.mem_dedup
  have hemp : G.vertices.dedup = [] ↔ G.vertices = [] := by
    constructor
    · intro h
      cases hv : G.vertices with
      | nil => rfl
      | cons a _ =>
        have ha : a ∈ G.vertices.dedup := List.mem_dedup.mpr (by simp [hv])
        rw [h] at ha; exact nomatch ha
    · intro h; simp [h]
  simp only [FatElimData.IsValidForSub_eq, FatElimData.IsValidFor_unfold_eq, hmem, hemp]

theorem dfsSolveFat_obs_le (d' : ℕ) (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ)
    (hconn : IsConnectedSub G S.dedup) {O : List ℕ} (hO : dfsSolveFat d' G k S = Sum.inr O) :
    O.length ≤ dfsObsBound d' k :=
  ((dfsSolveFat_spec d' G k S).2 hconn O hO).2.2.2.1

theorem dfsFindFatElim_sound {d : ℕ} (hd : 1 ≤ d) (G : Cslib.Complexity.Graph) (k : ℕ)
    {T : FatElimData} (h : dfsFindFatElim d G k = some T) :
    T.IsValidFor G d k := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero =>
      dsimp only [dfsFindFatElim] at h
      split_ifs at h with hle
      have hTeq : T = [(0, G.vertices.dedup)] := (Option.some.inj h).symm
      subst hTeq
      rw [← isValidForSub_dedup_iff]
      refine ⟨Or.inr (by simp), fun i hi => ?_, fun v hv => ⟨0, by simp, hv⟩,
        fun i hi j hj hne => by simp at hi hj; omega, fun i hi j hj _ _ _ _ _ => by
          simp only [List.length_singleton] at hi hj
          left; exact ⟨0, by simp [Function.iterate_zero_apply]; omega⟩⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨fun _ => rfl, (fun h => nomatch h), List.nodup_dedup _, hle, fun _ hv => hv,
        0, by omega, rfl⟩
    | succ d'' =>
      dsimp only [dfsFindFatElim] at h
      split_ifs at h with hemp
      · have hTeq : T = [] := (Option.some.inj h).symm
        subst hTeq
        rw [← isValidForSub_dedup_iff]
        have hnil : G.vertices.dedup = [] := List.isEmpty_iff.mp hemp
        refine ⟨Or.inl hnil, (fun _ hi => nomatch hi),
          (fun v hv => by rw [hnil] at hv; exact nomatch hv),
          (fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
      · cases hbr : dfsBranchFat d'' G k G.vertices.dedup k [] with
        | inr _ => rw [hbr] at h; exact nomatch h
        | inl T' =>
          rw [hbr] at h
          have hTeq : T = T' := (Option.some.inj h).symm
          subst hTeq
          rw [← isValidForSub_dedup_iff]
          exact (dfsBranchFat_spec (dfsSolveFat_spec d'' G k) (List.nodup_dedup _) k []
            List.nodup_nil (fun _ h => nomatch h) (by simp)).1 T hbr

theorem dfsFindFatElim_complete {d : ℕ} (hd : 1 ≤ d) (G : Cslib.Complexity.Graph) (k : ℕ)
    (hvc : graphDFoldVertexCoverNum d G ≤ k) :
    (dfsFindFatElim d G k).isSome = true := by
  have hhas : HasDFoldVertexCoverLe d G.induced k :=
    (graphDFoldVertexCoverNum_le_iff hd).mp hvc
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero =>
      dsimp only [dfsFindFatElim]
      rw [hasDFoldVertexCoverLe_one_iff] at hhas
      have hcard : G.vertices.dedup.length = Nat.card {v : ℕ // v ∈ G.vertices} := by
        rw [Nat.card_eq_fintype_card]
        have hfin : Fintype.card {v : ℕ // v ∈ G.vertices} = G.vertices.toFinset.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
        rw [hfin, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hle : G.vertices.dedup.length ≤ k := by omega
      simp [hle]
    | succ d'' =>
      dsimp only [dfsFindFatElim]
      split_ifs with hemp
      · rfl
      · cases hbr : dfsBranchFat d'' G k G.vertices.dedup k [] with
        | inl _ => rfl
        | inr accObs =>
          exfalso
          have hno := (dfsBranchFat_spec (dfsSolveFat_spec d'' G k) (List.nodup_dedup _) k []
            List.nodup_nil (fun _ h => nomatch h) (by simp)).2 accObs hbr
          -- Transport `HasDFoldVertexCoverLe (d'' + 2) G.induced k` to the deduped induced graph
          let iso : G.toSimpleGraph.induce {x | x ∈ G.vertices.dedup} →g G.induced :=
            ⟨fun x => ⟨x.1, List.mem_dedup.mp x.2⟩, fun h => h⟩
          have hinj : Function.Injective iso := fun a b h =>
            Subtype.ext (congrArg (fun z : {v // v ∈ G.vertices} => z.1) h)
          have hhas' : HasDFoldVertexCoverLe (d'' + 2)
              (G.toSimpleGraph.induce {x | x ∈ G.vertices.dedup}) k :=
            hhas.of_hom_injective (by omega) iso hinj
          obtain ⟨Ustar, hUcard, hK⟩ := hasDFoldVertexCoverLe_succ_elim (Nat.succ_pos d'') hhas'
          exact hno.2.2.2.2 G.vertices.dedup hno.2.2.1 (fun _ h => nomatch h) (fun _ h => h)
            Ustar hUcard (fun _ h => nomatch h) hK

theorem dfsFindFatElim_isSome_iff {d : ℕ} (hd : 1 ≤ d) (G : Cslib.Complexity.Graph) (k : ℕ) :
    (dfsFindFatElim d G k).isSome = true ↔ graphDFoldVertexCoverNum d G ≤ k := by
  constructor
  · intro h
    cases hf : dfsFindFatElim d G k with
    | none => simp [hf] at h
    | some T => exact FatElimData.dFoldVertexCoverNum_le hd (dfsFindFatElim_sound hd G k hf)
  · exact dfsFindFatElim_complete hd G k

theorem findOptimalFatElim_spec {d : ℕ} (hd : 1 ≤ d) (G : Cslib.Complexity.Graph) :
    let res := findOptimalFatElim d G
    res.1 = graphDFoldVertexCoverNum d G ∧ res.2.IsValidFor G d res.1 := by
  have hvc_le : graphDFoldVertexCoverNum d G ≤ G.vertices.dedup.length := by
    have hcard : Nat.card {v : ℕ // v ∈ G.vertices} = G.vertices.dedup.length := by
      rw [Nat.card_eq_fintype_card]
      have hfin : Fintype.card {v : ℕ // v ∈ G.vertices} = G.vertices.toFinset.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
      rw [hfin, ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    have hhas : HasDFoldVertexCoverLe d G.induced (Nat.card {v : ℕ // v ∈ G.vertices}) :=
      hasDFoldVertexCoverLe_card hd G.induced
    rw [hcard] at hhas
    exact (graphDFoldVertexCoverNum_le_iff hd).mpr hhas
  have hgo : ∀ fuel k, (∀ j < k, dfsFindFatElim d G j = none) →
      graphDFoldVertexCoverNum d G ≤ k + fuel →
      let res := findOptimalFatElim.go d G fuel k
      res.1 = graphDFoldVertexCoverNum d G ∧ res.2.IsValidFor G d res.1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hprev hle
      have hlt : ¬ graphDFoldVertexCoverNum d G < k := fun h => by
        have hsome := dfsFindFatElim_complete hd G (graphDFoldVertexCoverNum d G) le_rfl
        rw [hprev _ h] at hsome; simp at hsome
      have heq : k = graphDFoldVertexCoverNum d G := by omega
      have hsome := dfsFindFatElim_complete hd G k (by omega)
      cases hf : dfsFindFatElim d G k with
      | none => simp [hf] at hsome
      | some T =>
        simp only [findOptimalFatElim.go, hf, Option.getD_some]
        exact ⟨heq, dfsFindFatElim_sound hd G k hf⟩
    | succ fuel ih =>
      intro k hprev hle
      dsimp only [findOptimalFatElim.go]
      cases hf : dfsFindFatElim d G k with
      | some T =>
        have hval := dfsFindFatElim_sound hd G k hf
        have hvc_le_k : graphDFoldVertexCoverNum d G ≤ k :=
          FatElimData.dFoldVertexCoverNum_le hd hval
        have hnot_lt : ¬ graphDFoldVertexCoverNum d G < k := fun h => by
          have hsome := dfsFindFatElim_complete hd G (graphDFoldVertexCoverNum d G) le_rfl
          rw [hprev _ h] at hsome; simp at hsome
        dsimp only
        exact ⟨by omega, hval⟩
      | none =>
        refine ih (k + 1) (fun j hj => ?_) (by omega)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
        · exact hprev j h
        · exact hf
  exact hgo G.vertices.dedup.length 0 (fun _ h => nomatch h) (by omega)

end

end Papers.arxiv_2208_12543

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.ClusterDecomposition

/-!
# Center-Extension Construction for Cluster Graphs

Formalization of the Figure 1 (`\label{Gdef}`) center-extension graph construction $G'$ from
Section 3 of Baumann and Briggs, *A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`,
`main.tex`). Given a finite graph $H$ with at most $r$ connected components, `addCentersGraph H r`
joins one distinct vertex of `Fin r` to all vertices of each connected component of $H$ and leaves
the remaining $r - c(H)$ vertices of `Fin r` isolated.

## Main declarations

- **Center-extension graph**: `compFinEquiv`, `addCentersGraph`,
  `instDecidableRelAddCentersGraphAdj`, `addCentersGraph_adj_inl_inl`,
  `addCentersGraph_adj_inr_inr`, `addCentersGraph_adj_inl_inr`, `addCentersGraph_adj_inr_inl`.
- **Structural invariants**: `isClusterGraph_addCentersGraph`,
  `connectedComponentAddCentersEquiv`, `indepNum_addCentersGraph`,
  `card_edgeFinset_addCentersGraph`, `isNKTGraph_addCentersGraph`.

## Source correspondence

Corresponds to `main.tex` Section 3, Figure 1 (`\label{Gdef}`,
lines 448--641) and Equation `\label{Hfact}` (line 613).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_08370

section AddCenters

variable {W : Type*}

/-- Canonical enumeration of the connected components of a finite graph. -/
noncomputable def compFinEquiv [Finite W] (H : SimpleGraph W) :
    H.ConnectedComponent ≃ Fin (Nat.card H.ConnectedComponent) :=
  let := Fintype.ofFinite H.ConnectedComponent
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

/-- The graph on `Fin r ⊕ W` extending `H` by an independent set `Fin r`, joining `i : Fin r` to
`v : W` precisely when `(compFinEquiv H (H.connectedComponentMk v)).1 = i.1` (so that when
`Nat.card H.ConnectedComponent ≤ r`, each connected component of `H` is joined to a distinct center
in `Fin r` and the remaining `r - Nat.card H.ConnectedComponent` vertices in `Fin r` are
isolated). -/
noncomputable def addCentersGraph [Finite W] (H : SimpleGraph W) (r : ℕ) :
    SimpleGraph (Fin r ⊕ W) where
  Adj
    | .inl _, .inl _ => False
    | .inr u, .inr v => H.Adj u v
    | .inl i, .inr v => (compFinEquiv H (H.connectedComponentMk v)).1 = i.1
    | .inr u, .inl j => (compFinEquiv H (H.connectedComponentMk u)).1 = j.1
  symm := ⟨by
    rintro (i | u) (j | v) h
    · exact h.elim
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | u) h
    · exact h
    · exact H.loopless.irrefl u h⟩

@[simp]
theorem addCentersGraph_adj_inl_inl [Finite W] (H : SimpleGraph W) (r : ℕ) (i j : Fin r) :
    ¬ (addCentersGraph H r).Adj (.inl i) (.inl j) := by
  exact id

@[simp]
theorem addCentersGraph_adj_inr_inr [Finite W] (H : SimpleGraph W) (r : ℕ) (u v : W) :
    (addCentersGraph H r).Adj (.inr u) (.inr v) ↔ H.Adj u v := by
  rfl

@[simp]
theorem addCentersGraph_adj_inl_inr [Finite W] (H : SimpleGraph W) (r : ℕ) (i : Fin r) (v : W) :
    (addCentersGraph H r).Adj (.inl i) (.inr v) ↔
      (compFinEquiv H (H.connectedComponentMk v)).1 = i.1 := by
  rfl

@[simp]
theorem addCentersGraph_adj_inr_inl [Finite W] (H : SimpleGraph W) (r : ℕ) (u : W) (j : Fin r) :
    (addCentersGraph H r).Adj (.inr u) (.inl j) ↔
      (compFinEquiv H (H.connectedComponentMk u)).1 = j.1 := by
  rfl

/-- Adjacency in `addCentersGraph H r` is decidable whenever `H.Adj` is decidable. -/
noncomputable instance instDecidableRelAddCentersGraphAdj [Finite W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : ℕ) : DecidableRel (addCentersGraph H r).Adj
  | .inl i, .inl j => isFalse (addCentersGraph_adj_inl_inl H r i j)
  | .inr u, .inr v => decidable_of_iff' (H.Adj u v) (addCentersGraph_adj_inr_inr H r u v)
  | .inl i, .inr v => decidable_of_iff' _ (addCentersGraph_adj_inl_inr H r i v)
  | .inr u, .inl j => decidable_of_iff' _ (addCentersGraph_adj_inr_inl H r u j)

/-- Joining one center per connected component of a cluster graph produces a cluster graph. -/
theorem isClusterGraph_addCentersGraph [Finite W] {H : SimpleGraph W} (hH : H.IsClusterGraph)
    (r : ℕ) : (addCentersGraph H r).IsClusterGraph := by
  have hH' := SimpleGraph.isClusterGraph_iff.mp hH
  rw [SimpleGraph.isClusterGraph_iff]
  rintro (i | u) (j | v) (k | w) huv hvw hne
  · exact huv.elim
  · exact huv.elim
  · exfalso
    rw [addCentersGraph_adj_inl_inr] at huv
    rw [addCentersGraph_adj_inr_inl] at hvw
    exact hne (congrArg Sum.inl (Fin.ext (huv.symm.trans hvw)))
  · rw [addCentersGraph_adj_inl_inr] at huv ⊢
    rw [addCentersGraph_adj_inr_inr] at hvw
    have hcomp : H.connectedComponentMk w = H.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hvw.symm
    exact (congrArg (fun c ↦ (compFinEquiv H c).1) hcomp).trans huv
  · exact hvw.elim
  · rw [addCentersGraph_adj_inr_inl] at huv
    rw [addCentersGraph_adj_inl_inr] at hvw
    rw [addCentersGraph_adj_inr_inr]
    have heq : compFinEquiv H (H.connectedComponentMk u) =
        compFinEquiv H (H.connectedComponentMk w) := Fin.ext (huv.trans hvw.symm)
    have hcomp : H.connectedComponentMk u = H.connectedComponentMk w :=
      (compFinEquiv H).injective heq
    have huw : u ≠ w := fun h ↦ hne (congrArg Sum.inr h)
    exact (isClusterGraph_iff_forall_reachable.mp hH) (ConnectedComponent.exact hcomp) huw
  · rw [addCentersGraph_adj_inr_inr] at huv
    rw [addCentersGraph_adj_inr_inl] at hvw ⊢
    have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj huv
    exact (congrArg (fun c ↦ (compFinEquiv H c).1) hcomp).trans hvw
  · exact hH' huv hvw (fun h ↦ hne (congrArg Sum.inr h))

/-- When `Nat.card H.ConnectedComponent ≤ r`, the connected components of `addCentersGraph H r`
are in bijection with `Fin r`. -/
noncomputable def connectedComponentAddCentersEquiv [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hcH : Nat.card H.ConnectedComponent ≤ r) :
    (addCentersGraph H r).ConnectedComponent ≃ Fin r where
  toFun := Quot.lift
    (fun
      | .inl i => i
      | .inr u => ⟨(compFinEquiv H (H.connectedComponentMk u)).1,
          Nat.lt_of_lt_of_le (compFinEquiv H _).2 hcH⟩)
    (by
      intro a b hab
      obtain ⟨p⟩ := hab
      induction p with
      | nil => rfl
      | @cons x y z hxy _ ihp =>
        refine Eq.trans ?_ ihp
        rcases x with i | u <;> rcases y with j | v
        · exact hxy.elim
        · rw [addCentersGraph_adj_inl_inr] at hxy; exact Fin.ext hxy.symm
        · rw [addCentersGraph_adj_inr_inl] at hxy; exact Fin.ext hxy
        · rw [addCentersGraph_adj_inr_inr] at hxy
          have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
            ConnectedComponent.connectedComponentMk_eq_of_adj hxy
          exact Fin.ext (congrArg (fun c ↦ (compFinEquiv H c).1) hcomp))
  invFun i := (addCentersGraph H r).connectedComponentMk (.inl i)
  left_inv := ConnectedComponent.ind fun
    | .inl _ => rfl
    | .inr u => by
      let i : Fin r := ⟨(compFinEquiv H (H.connectedComponentMk u)).1,
        Nat.lt_of_lt_of_le (compFinEquiv H _).2 hcH⟩
      have hadj : (addCentersGraph H r).Adj (.inl i) (.inr u) := by
        rw [addCentersGraph_adj_inl_inr]
      exact ConnectedComponent.sound hadj.reachable
  right_inv _ := rfl

/-- When `H.IsClusterGraph` and `Nat.card H.ConnectedComponent ≤ r`, `addCentersGraph H r` has
independence number `r`. -/
theorem indepNum_addCentersGraph [Finite W] {H : SimpleGraph W} (hH : H.IsClusterGraph) {r : ℕ}
    (hcH : Nat.card H.ConnectedComponent ≤ r) :
    (addCentersGraph H r).indepNum = r := by
  have := Fintype.ofFinite W
  rw [indepNum_eq_natCard_connectedComponent (isClusterGraph_addCentersGraph hH r),
    Nat.card_congr (connectedComponentAddCentersEquiv hcH),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When `Nat.card H.ConnectedComponent ≤ r`, `addCentersGraph H r` has
`#H.edgeFinset + Fintype.card W` edges. -/
theorem card_edgeFinset_addCentersGraph [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {r : ℕ} [DecidableRel (addCentersGraph H r).Adj]
    (hcH : Nat.card H.ConnectedComponent ≤ r) :
    #(addCentersGraph H r).edgeFinset = #H.edgeFinset + Fintype.card W := by
  let G' := addCentersGraph H r
  let liftFn : Sym2 (Fin r ⊕ W) → Option (H.edgeSet ⊕ W) :=
    Sym2.lift
      ⟨fun
        | .inl _, .inl _ => none
        | .inl _, .inr v => some (.inr v)
        | .inr u, .inl _ => some (.inr u)
        | .inr u, .inr v => if h : H.Adj u v then some (.inl ⟨s(u, v), h⟩) else none,
      by
        rintro (i | u) (j | v)
        · rfl
        · rfl
        · rfl
        · dsimp only
          by_cases h1 : H.Adj u v <;> by_cases h2 : H.Adj v u
          · simp only [h1, h2, ↓reduceDIte]
            congr 2; ext1; exact Sym2.eq_swap
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · simp only [h1, h2, ↓reduceDIte]⟩
  have hlift_some : ∀ {ed : Sym2 (Fin r ⊕ W)}, ed ∈ G'.edgeSet → (liftFn ed).isSome := by
    intro ed hed
    induction ed using Sym2.ind with
    | _ x y =>
      rcases x with i | u <;> rcases y with j | v
      · exact hed.elim
      · rfl
      · rfl
      · dsimp only [liftFn, Sym2.lift_mk]
        by_cases h : H.Adj u v
        · simp only [h, ↓reduceDIte]; rfl
        · exact absurd (hed : H.Adj u v) h
  let eEdge : H.edgeSet ⊕ W ≃ G'.edgeSet :=
    { toFun := fun
        | .inl ⟨ed, hed⟩ =>
          ⟨Sym2.map Sum.inr ed, by
            induction ed using Sym2.ind with
            | _ u v => exact hed⟩
        | .inr u =>
          let i : Fin r := ⟨(compFinEquiv H (H.connectedComponentMk u)).1,
            Nat.lt_of_lt_of_le (compFinEquiv H _).2 hcH⟩
          ⟨s(.inl i, .inr u), rfl⟩
      invFun := fun ⟨ed, hed⟩ => (liftFn ed).get (hlift_some hed)
      left_inv := fun
        | .inl ⟨ed, hed⟩ => by
          induction ed using Sym2.ind with
          | _ u v =>
            change (liftFn s(Sum.inr u, Sum.inr v)).get _ = _
            dsimp only [liftFn, Sym2.lift_mk]
            by_cases h : H.Adj u v
            · simp only [h, ↓reduceDIte, Option.get_some]
            · exact absurd (hed : H.Adj u v) h
        | .inr u => rfl
      right_inv := fun ⟨ed, hed⟩ => by
        induction ed using Sym2.ind with
        | _ x y =>
          rcases x with i | u <;> rcases y with j | v
          · exact hed.elim
          · have hval : (compFinEquiv H (H.connectedComponentMk v)).1 = i.1 := hed
            have hi : (⟨(compFinEquiv H (H.connectedComponentMk v)).1,
                Nat.lt_of_lt_of_le (compFinEquiv H _).2 hcH⟩ : Fin r) = i := Fin.ext hval
            ext1; simp only [liftFn, Sym2.lift_mk, Option.get_some, hi]
          · have hval : (compFinEquiv H (H.connectedComponentMk u)).1 = j.1 := hed
            have hj : (⟨(compFinEquiv H (H.connectedComponentMk u)).1,
                Nat.lt_of_lt_of_le (compFinEquiv H _).2 hcH⟩ : Fin r) = j := Fin.ext hval
            ext1; simp only [liftFn, Sym2.lift_mk, Option.get_some, hj, Sym2.eq_swap]
          · ext1
            dsimp only [liftFn, Sym2.lift_mk]
            by_cases h : H.Adj u v
            · simp only [h, ↓reduceDIte, Option.get_some]; rfl
            · exact absurd (hed : H.Adj u v) h }
  rw [edgeFinset_card, Fintype.card_congr eEdge.symm, Fintype.card_sum, edgeFinset_card]

private lemma sum_large_add_smallVertCount_eq_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) [Fintype G.ConnectedComponent]
    [DecidablePred (fun c : G.ConnectedComponent ↦ m ≤ Nat.card c)] :
    (∑ c ∈ Finset.univ.filter (fun c : G.ConnectedComponent ↦ m ≤ Nat.card c), Nat.card c) +
      clusterSmallVertCount G m = Fintype.card V := by
  classical
  have hfib : Fintype.card V = ∑ c : G.ConnectedComponent, Nat.card c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hfib, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset G.ConnectedComponent) (fun c ↦ m ≤ Nat.card c)]
  congr 1
  have hfib2 := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun v : V ↦ Nat.card (G.connectedComponentMk v) < m))
    (t := Finset.univ.filter (fun c : G.ConnectedComponent ↦ Nat.card c < m))
    (f := G.connectedComponentMk) (fun v hv ↦ by simpa using hv)
  rw [clusterSmallVertCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hfib2]
  have hflt : Finset.univ.filter (fun c : G.ConnectedComponent ↦ ¬ m ≤ Nat.card c) =
      Finset.univ.filter (fun c : G.ConnectedComponent ↦ Nat.card c < m) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hflt]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcard : Nat.card c = #{v : V | G.connectedComponentMk v = c} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hcard]; congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hc, h⟩⟩

private lemma natCard_connectedComponentAddCentersEquiv_symm [Finite W] {H : SimpleGraph W}
    {r : ℕ} (hcH : Nat.card H.ConnectedComponent ≤ r) (c : H.ConnectedComponent) :
    Nat.card ((connectedComponentAddCentersEquiv hcH).symm
      ⟨(compFinEquiv H c).1, Nat.lt_of_lt_of_le (compFinEquiv H c).2 hcH⟩) =
      Nat.card c + 1 := by
  let G' := addCentersGraph H r
  let i : Fin r := ⟨(compFinEquiv H c).1, Nat.lt_of_lt_of_le (compFinEquiv H c).2 hcH⟩
  let d : G'.ConnectedComponent := G'.connectedComponentMk (.inl i)
  have hmem_inr : ∀ u : W, G'.connectedComponentMk (.inr u) = d ↔ H.connectedComponentMk u = c :=
    fun u ↦ by
      rw [ConnectedComponent.eq]
      refine ⟨fun hreach ↦ ?_, fun hcomp ↦ ?_⟩
      · have h1 : connectedComponentAddCentersEquiv hcH (G'.connectedComponentMk (.inr u)) =
            connectedComponentAddCentersEquiv hcH (G'.connectedComponentMk (.inl i)) :=
          congrArg (connectedComponentAddCentersEquiv hcH) (ConnectedComponent.sound hreach)
        change (⟨(compFinEquiv H (H.connectedComponentMk u)).1, _⟩ : Fin r) = i at h1
        have hval : (compFinEquiv H (H.connectedComponentMk u)).1 = (compFinEquiv H c).1 :=
          congrArg (Fin.val : Fin r → ℕ) h1
        exact (compFinEquiv H).injective (Fin.ext hval)
      · have hadj : G'.Adj (.inl i) (.inr u) :=
          congrArg (fun x ↦ (compFinEquiv H x).1) hcomp
        exact hadj.symm.reachable
  let e : Unit ⊕ c ≃ d :=
    { toFun := fun
        | .inl () => ⟨.inl i, rfl⟩
        | .inr u => ⟨.inr u.1, (hmem_inr u.1).mpr u.2⟩
      invFun := fun
        | ⟨.inl _, _⟩ => .inl ()
        | ⟨.inr u, hu⟩ => .inr ⟨u, (hmem_inr u).mp hu⟩
      left_inv := fun
        | .inl () => rfl
        | .inr _ => rfl
      right_inv := fun
        | ⟨.inl j, hj⟩ => by
          have h1 : connectedComponentAddCentersEquiv hcH (G'.connectedComponentMk (.inl j)) =
              connectedComponentAddCentersEquiv hcH d :=
            congrArg (connectedComponentAddCentersEquiv hcH) hj
          dsimp [connectedComponentAddCentersEquiv, d] at h1
          subst h1; rfl
        | ⟨.inr _, _⟩ => rfl }
  have hd_eq : (connectedComponentAddCentersEquiv hcH).symm i = d := rfl
  rw [hd_eq, ← Nat.card_congr e, Nat.card_sum, Nat.card_unique, Nat.add_comm]

private lemma natCard_connectedComponentAddCentersEquiv_symm_of_ge [Finite W]
    {H : SimpleGraph W} {r : ℕ} (hcH : Nat.card H.ConnectedComponent ≤ r) (i : Fin r)
    (hi : Nat.card H.ConnectedComponent ≤ i.1) :
    Nat.card ((connectedComponentAddCentersEquiv hcH).symm i) = 1 := by
  let G' := addCentersGraph H r
  let d : G'.ConnectedComponent := G'.connectedComponentMk (.inl i)
  let e : Unit ≃ d :=
    { toFun := fun () => ⟨.inl i, rfl⟩
      invFun := fun _ => ()
      left_inv := fun () => rfl
      right_inv := fun
        | ⟨.inl j, hj⟩ => by
          have h1 : connectedComponentAddCentersEquiv hcH (G'.connectedComponentMk (.inl j)) =
              connectedComponentAddCentersEquiv hcH d :=
            congrArg (connectedComponentAddCentersEquiv hcH) hj
          dsimp [connectedComponentAddCentersEquiv, d] at h1
          subst h1; rfl
        | ⟨.inr u, hu⟩ => by
          have h1 : connectedComponentAddCentersEquiv hcH (G'.connectedComponentMk (.inr u)) =
              connectedComponentAddCentersEquiv hcH d :=
            congrArg (connectedComponentAddCentersEquiv hcH) hu
          dsimp [connectedComponentAddCentersEquiv, d] at h1
          have h2 := (compFinEquiv H (H.connectedComponentMk u)).2
          have h3 : (compFinEquiv H (H.connectedComponentMk u)).1 = i.1 := congrArg Fin.val h1
          lia }
  have hd_eq : (connectedComponentAddCentersEquiv hcH).symm i = d := rfl
  rw [hd_eq, ← Nat.card_congr e, Nat.card_unique]

/-- If `H` is an `(n - r, k - r, t - 1)`-cluster-graph with `2 ≤ t`, `t ≤ k`, `k ≤ n`,
`r ≤ k - t + 1`, and `Nat.card H.ConnectedComponent ≤ r`, then `addCentersGraph H r` is an
`(n, k, t)`-graph. -/
theorem isNKTGraph_addCentersGraph [Fintype W] {H : SimpleGraph W}
    (hH_clust : H.IsClusterGraph) {n k t r : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hr : r ≤ k - t + 1) (hcH : Nat.card H.ConnectedComponent ≤ r)
    (hH_nkt : IsNKTGraph H (n - r) (k - r) (t - 1)) :
    IsNKTGraph (addCentersGraph H r) n k t := by
  classical
  have := Fintype.ofFinite H.ConnectedComponent
  let G' := addCentersGraph H r
  have := Fintype.ofFinite G'.ConnectedComponent
  have hcardG' : Fintype.card (Fin r ⊕ W) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, hH_nkt.card_eq]; lia
  let embedComp : H.ConnectedComponent ↪ G'.ConnectedComponent :=
    { toFun := fun c ↦ (connectedComponentAddCentersEquiv hcH).symm
        ⟨(compFinEquiv H c).1, Nat.lt_of_lt_of_le (compFinEquiv H c).2 hcH⟩
      inj' := fun c₁ c₂ h ↦ by
        have h1 := congrArg (connectedComponentAddCentersEquiv hcH) h
        simp only [Equiv.apply_symm_apply] at h1
        have hval : (compFinEquiv H c₁).1 = (compFinEquiv H c₂).1 :=
          congrArg (Fin.val : Fin r → ℕ) h1
        exact (compFinEquiv H).injective (Fin.ext hval) }
  have hcard_embed : ∀ c : H.ConnectedComponent, Nat.card (embedComp c) = Nat.card c + 1 :=
    natCard_connectedComponentAddCentersEquiv_symm hcH
  let hlarge_equiv :
      {c : H.ConnectedComponent // t - 1 ≤ Nat.card c} ≃
        {d : G'.ConnectedComponent // t ≤ Nat.card d} :=
    { toFun := fun c ↦ ⟨embedComp c.1, by rw [hcard_embed]; have := c.2; omega⟩
      invFun := fun d ↦
        let i := connectedComponentAddCentersEquiv hcH d.1
        if hi : i.1 < Nat.card H.ConnectedComponent then
          ⟨(compFinEquiv H).symm ⟨i.1, hi⟩, by
            have hd_eq : embedComp ((compFinEquiv H).symm ⟨i.1, hi⟩) = d.1 := by
              change (connectedComponentAddCentersEquiv hcH).symm
                ⟨(compFinEquiv H ((compFinEquiv H).symm ⟨i.1, hi⟩)).1, _⟩ = d.1
              simp only [Equiv.apply_symm_apply, Fin.eta]
              exact (connectedComponentAddCentersEquiv hcH).symm_apply_apply d.1
            have hcard := d.2
            rw [← hd_eq, hcard_embed] at hcard
            omega⟩
        else
          False.elim (by
            have h1 := natCard_connectedComponentAddCentersEquiv_symm_of_ge hcH i (not_lt.mp hi)
            simp only [i, Equiv.symm_apply_apply] at h1
            have h2 := d.2
            omega)
      left_inv := fun c ↦ by
        ext1
        dsimp only
        split_ifs with hi
        · apply (compFinEquiv H).injective
          change (compFinEquiv H ((compFinEquiv H).symm
            ⟨((connectedComponentAddCentersEquiv hcH) (embedComp c.1)).1, hi⟩)) =
            compFinEquiv H c.1
          simp only [Equiv.apply_symm_apply]
          ext1
          change (compFinEquiv H c.1).1 = (compFinEquiv H c.1).1
          rfl
        · exfalso
          apply hi
          change ((connectedComponentAddCentersEquiv hcH)
            ((connectedComponentAddCentersEquiv hcH).symm
              ⟨(compFinEquiv H c.1).1, Nat.lt_of_lt_of_le (compFinEquiv H c.1).2 hcH⟩)).1 <
            Nat.card H.ConnectedComponent
          simp only [Equiv.apply_symm_apply]
          exact (compFinEquiv H c.1).2
      right_inv := fun d ↦ by
        ext1
        dsimp only
        split_ifs with hi
        · change (connectedComponentAddCentersEquiv hcH).symm
            ⟨(compFinEquiv H ((compFinEquiv H).symm
              ⟨(connectedComponentAddCentersEquiv hcH d.1).1, hi⟩)).1, _⟩ = d.1
          simp only [Equiv.apply_symm_apply, Fin.eta]
          exact (connectedComponentAddCentersEquiv hcH).symm_apply_apply d.1
        · exfalso
          have h1 := natCard_connectedComponentAddCentersEquiv_symm_of_ge hcH
            (connectedComponentAddCentersEquiv hcH d.1) (not_lt.mp hi)
          simp only [Equiv.symm_apply_apply] at h1
          have h2 := d.2
          omega }
  have hlarge_apply : ∀ c : {c : H.ConnectedComponent // t - 1 ≤ Nat.card c},
      (hlarge_equiv c).1 = embedComp c.1 := fun _ ↦ rfl
  have hlarge_eq : clusterLargeCompCount G' t = clusterLargeCompCount H (t - 1) := by
    rw [clusterLargeCompCount_def, clusterLargeCompCount_def]
    exact (Nat.card_congr hlarge_equiv).symm
  have hsumG' := sum_large_add_smallVertCount_eq_card G' t
  have hsumH := sum_large_add_smallVertCount_eq_card H (t - 1)
  have hsum_large :
      (∑ d ∈ Finset.univ.filter (fun d : G'.ConnectedComponent ↦ t ≤ Nat.card d), Nat.card d) =
        (∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ t - 1 ≤ Nat.card c),
          Nat.card c) + clusterLargeCompCount H (t - 1) := by
    have h1 : ∑ d : {d : G'.ConnectedComponent // t ≤ Nat.card d}, Nat.card d.1 =
        ∑ d ∈ Finset.univ.filter (fun d : G'.ConnectedComponent ↦ t ≤ Nat.card d), Nat.card d :=
      (Finset.sum_subtype (Finset.univ.filter (fun d : G'.ConnectedComponent ↦ t ≤ Nat.card d))
        (fun _ ↦ by simp) (fun d ↦ Nat.card d)).symm
    have h2 : ∑ c : {c : H.ConnectedComponent // t - 1 ≤ Nat.card c}, Nat.card c.1 =
        ∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ t - 1 ≤ Nat.card c), Nat.card c :=
      (Finset.sum_subtype (Finset.univ.filter (fun c : H.ConnectedComponent ↦ t - 1 ≤ Nat.card c))
        (fun _ ↦ by simp) (fun c ↦ Nat.card c)).symm
    rw [← h1, ← h2, ← Equiv.sum_comp hlarge_equiv]
    have hterm : ∀ c : {c : H.ConnectedComponent // t - 1 ≤ Nat.card c},
        Nat.card (hlarge_equiv c).1 = Nat.card c.1 + 1 := fun c ↦ by
      rw [hlarge_apply]
      exact hcard_embed c.1
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, clusterLargeCompCount_def, Nat.card_eq_fintype_card]
  have hsmall_rel :
      clusterSmallVertCount G' t + clusterLargeCompCount H (t - 1) =
        clusterSmallVertCount H (t - 1) + r := by
    rw [hcardG'] at hsumG'
    rw [hH_nkt.card_eq] at hsumH
    lia
  have hH_bound :
      (t - 2) * clusterLargeCompCount H (t - 1) + clusterSmallVertCount H (t - 1) ≤ k - r - 1 := by
    have h := largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph
      hH_clust hH_nkt (by lia : 1 ≤ t - 1) (by lia : 1 ≤ k - r)
    lia
  have hG'_bound :
      (t - 1) * clusterLargeCompCount G' t + clusterSmallVertCount G' t ≤ k - 1 := by
    rw [hlarge_eq]
    have hmul : (t - 1) * clusterLargeCompCount H (t - 1) =
        (t - 2) * clusterLargeCompCount H (t - 1) + clusterLargeCompCount H (t - 1) := by
      have : t - 1 = (t - 2) + 1 := by lia
      calc (t - 1) * clusterLargeCompCount H (t - 1)
          = ((t - 2) + 1) * clusterLargeCompCount H (t - 1) := by rw [this]
        _ = (t - 2) * clusterLargeCompCount H (t - 1) + clusterLargeCompCount H (t - 1) :=
            add_one_mul _ _
    lia
  have hG'_clust := isClusterGraph_addCentersGraph hH_clust r
  exact (isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le
    hG'_clust hcardG' (by lia : 1 ≤ t) (by lia : 1 ≤ k)).mpr hG'_bound

end AddCenters

end Papers.arxiv_2210_08370

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Papers.arxiv_2206_03898.DiameterTrees
import Papers.arxiv_2206_03898.StarClique
import Papers.arxiv_2206_03898.TreeGadgets

/-!
# Even-Diameter Tree Ramsey Non-Equivalence and Main Tree Theorems

This module completes Section 4.1 (`thm:non-equivalent_trees`) and proves Theorem 1.7(a)
(`thm:non-equivalentpairs` / `thm:diameterTrees`) of Simona Boyadzhiyska, Dennis Clemens, Pranshu
Gupta, and Jonathan Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms (using
the Nešetřil–Rödl and Folkman results imported via `TreeGadgets.lean`). It also formalizes the
Case-1 counterexample, literal disproof, and non-vacuity witness for the omitted `3 ≤ T.diam` and
`H ≄g K_t` hypotheses in `thm:non-equivalent_trees`.

## Main declarations

- `Papers.«arxiv-2206.03898».exists_distinguishing_of_even_diam`: constructs a finite graph `F'`
  with `F'.IsEdgeRamsey₂ T K_t` and `¬ F'.IsEdgeRamsey₂ T (K_t · K_2)` when `T ∈ \mathcal{T}'`,
  `3 ≤ T.diam`, `Even T.diam`, and `3 ≤ t`.
- `Papers.«arxiv-2206.03898».thm_nonEquivalentTrees_counterexample`,
  `Papers.«arxiv-2206.03898».thm_nonEquivalentTrees_literal_false`,
  `Papers.«arxiv-2206.03898».thm_nonEquivalentTrees_nonvacuous`: Case-1 counterexample
  (`K_{1, 2}`, `t = 3`, `K_3 · K_2`), disproof of the literal `thm:non-equivalent_trees`, and
  non-vacuity witness (`P_4`, `t = 3`, `K_3 · K_2`).
- `Papers.«arxiv-2206.03898».thm_nonEquivalentTrees`: sharp repaired version of
  `thm:non-equivalent_trees` with `3 ≤ T.diam` and `IsEmpty (H ≃g K_t)`.
- `Papers.«arxiv-2206.03898».thm_diameterTrees`: Theorem 1.7(a) (`thm:diameterTrees`).

## Source correspondence

- `paper.tex:248-257` (`\label{thm:non-equivalentpairs}`, `\label{thm:diameterTrees}`),
  `687-706`, `755-802` (`\label{thm:non-equivalent_trees}`):
  `exists_distinguishing_of_even_diam`, `thm_nonEquivalentTrees`, `thm_diameterTrees`.

## Formalization notes

- **Missing `3 ≤ T.diam` and `H ≄g K_t` hypotheses in `thm:non-equivalent_trees`
  (`paper.tex:696-699`)**: the literal definition of `\mathcal{T}'` at `paper.tex:687-691` omits
  `3 ≤ T.diam`, and the literal statement of `thm:non-equivalent_trees` omits both `3 ≤ T.diam`
  and `H ≄g K_t`. Consequently, `T = K_{1, 2}`, `t = 3`, `H = K_3 · K_2` satisfies all literal
  and standing hypotheses while `(T, K_3) ~ (T, H)` by `thm_starClique`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Induced Subtree and Gadget-Root Helpers -/

section EvenDiameterHelpers

private lemma degree_induce_le {V : Type*} (G : SimpleGraph V) (S : Set V) (x : S)
    [Fintype (G.neighborSet x.1)] [Fintype ((G.induce S).neighborSet x)] :
    (G.induce S).degree x ≤ G.degree x.1 := by
  have hinj : Function.Injective (fun w : (G.induce S).neighborSet x ↦
      (⟨w.1.1, w.2⟩ : G.neighborSet x.1)) := by
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h; cases h; rfl
  simpa only [← card_neighborSet_eq_degree] using Fintype.card_le_of_injective _ hinj

private lemma connected_induce_tree_dist_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {S : Set W} (hconn : (T.induce S).Connected) (u v : S) :
    (T.induce S).dist u v = T.dist u.1 v.1 := by
  have hS : (T.induce S).IsTree := ⟨hconn, hT.isAcyclic.induce S⟩
  let q := hS.uniquePath u v
  have hq_map : (q.map (Embedding.induce (G := T) S).toHom).IsPath :=
    (hS.uniquePath_isPath u v).map Subtype.val_injective
  have hlen : T.dist u.1 v.1 = (q.map (Embedding.induce (G := T) S).toHom).length :=
    isTree_dist_eq_path_length hT hq_map
  rw [Walk.length_map] at hlen
  rw [← hS.uniquePath_length_eq_dist u v, hlen]

private lemma exists_unique_branch_of_ne {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {x w : W} (hxw : x ≠ w) :
    ∃ z : W, T.Adj x z ∧ w ∈ T.bridgeReachSet z x := by
  let p := hT.uniquePath x w; have hp : p.IsPath := hT.uniquePath_isPath x w
  have hpos : 0 < p.length := by
    rw [hT.uniquePath_length_eq_dist]
    exact Nat.pos_of_ne_zero fun h0 ↦ hxw ((hT.connected x w).dist_eq_zero_iff.mp h0)
  have hadj : T.Adj x (p.getVert 1) := by simpa [p] using p.adj_getVert_succ (i := 0) hpos
  have hw : w ∈ T.bridgeReachSet (p.getVert 1) x := by
    simpa [p] using (isTree_bridgeReachSet_endpoints_of_path hT hp hpos).2
  exact ⟨p.getVert 1, hadj, hw⟩

private lemma branch_of_deg_le_two {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) [DecidableRel T.Adj]
    {x z z' : W} (hxz : T.Adj x z) (hdeg : T.degree z ≤ 2)
    (hzz' : T.Adj z z') (hz'_in : z' ∈ T.bridgeReachSet z x) :
    T.neighborFinset z = {x, z'} ∧
      ∀ w ∈ T.bridgeReachSet z x, w = z ∨ w ∈ T.bridgeReachSet z' z := by
  have hbr_zx : T.IsBridge s(z, x) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxz.symm
  have hne : x ≠ z' := fun h ↦ hbr_zx.notMem_bridgeReachSet (h ▸ hz'_in)
  have hsub : ({x, z'} : Finset W) ⊆ T.neighborFinset z := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h <;> rw [h]
    · exact (T.mem_neighborFinset z x).mpr hxz.symm
    · exact (T.mem_neighborFinset z z').mpr hzz'
  have hnb : T.neighborFinset z = {x, z'} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hne, T.card_neighborFinset_eq_degree]; exact hdeg
  refine ⟨hnb, fun w hw ↦ ?_⟩
  rcases eq_or_ne w z with rfl | hwz
  · exact Or.inl rfl
  · obtain ⟨v, hzv, hwv⟩ := exists_unique_branch_of_ne hT hwz.symm
    have hv_mem : v ∈ T.neighborFinset z := (T.mem_neighborFinset z v).mpr hzv
    rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl
    · exact (Set.disjoint_left.mp hbr_zx.disjoint_bridgeReachSet hw hwv).elim
    · exact Or.inr hwv

private lemma kAryTree_adj_root_elim {k i : ℕ} {x : kAryTreeV k (i + 1)}
    (h : (kAryTree k (i + 1)).Adj (kAryTreeRoot k (i + 1)) x) :
    ∃ j : Fin k, x = kAryTreeChild j (kAryTreeRoot k i) := by
  rcases kAryTreeV.eq_root_or_exists_child x with hroot | ⟨j, y, rfl⟩
  · rw [hroot] at h; exact ((kAryTree k (i + 1)).loopless.irrefl _ h).elim
  · rw [kAryTree_adj_root_child] at h; exact ⟨j, by rw [h]⟩

private lemma cGadgetRoots_eq_inl (U' : Type*) [Nonempty U'] :
    ∃ b : Bool, cGadgetRoot U' = .inl b ∧ cGadgetOtherRoot U' = .inl !b := by
  let v₀ : U' := Classical.arbitrary U'
  have hns := cGadgetPhi_labelGraph_zero_neighborSet_inr (⊥ : SimpleGraph U') v₀
  have hmem₁ : cGadgetRoot U' ∈
      ((cGadgetPhi (⊥ : SimpleGraph U')).labelGraph 0).neighborSet (.inr v₀) := by
    rw [hns]; exact Set.mem_insert _ _
  have hmem₂ : cGadgetOtherRoot U' ∈
      ((cGadgetPhi (⊥ : SimpleGraph U')).labelGraph 0).neighborSet (.inr v₀) := by
    rw [hns]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rw [mem_neighborSet, cGadgetPhi_labelGraph_zero_adj_iff] at hmem₁ hmem₂
  obtain ⟨_, _, h1, -⟩ | ⟨_, b₁, -, hb₁⟩ := hmem₁; · cases h1
  obtain ⟨_, _, h2, -⟩ | ⟨_, b₂, -, hb₂⟩ := hmem₂; · cases h2
  have hne : b₁ ≠ b₂ := fun h ↦ cGadgetRoot_ne_otherRoot U' (hb₁.trans (h ▸ hb₂.symm))
  have hnot : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
  exact ⟨b₁, hb₁, hnot ▸ hb₂⟩

private noncomputable def cGadgetRootBool (U' : Type*) [Nonempty U'] : Bool :=
  (cGadgetRoots_eq_inl U').choose

private lemma cGadgetRoot_eq_inl (U' : Type*) [Nonempty U'] :
    cGadgetRoot U' = .inl (cGadgetRootBool U') := (cGadgetRoots_eq_inl U').choose_spec.1

private lemma cGadgetOtherRoot_eq_inl (U' : Type*) [Nonempty U'] :
    cGadgetOtherRoot U' = .inl !(cGadgetRootBool U') := (cGadgetRoots_eq_inl U').choose_spec.2

end EvenDiameterHelpers

/-! ### 2. Even-Diameter Graph Construction and `F' → (T, K_t)` -/

section EvenDiameterGraph

private abbrev EvenV (t k a r : ℕ) (U' : Type*) : Type _ :=
  (Fin t × kAryTreeV k (r - 1)) ⊕ (Fin t × Fin a × (U' ⊕ kAryTreeV k (r - 2)))

private def evenRoot (t k a r : ℕ) (U' : Type*) (u : Fin t) : EvenV t k a r U' :=
  .inl (u, kAryTreeRoot k (r - 1))

private lemma evenRoot_injective {t k a r : ℕ} {U' : Type*} :
    Function.Injective (evenRoot t k a r U') := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1

private def evenOtherRoot (t k a r : ℕ) (U' : Type*) (u : Fin t) (j : Fin a) :
    EvenV t k a r U' := .inr (u, j, .inr (kAryTreeRoot k (r - 2)))

private noncomputable def evenGraph (t : ℕ) {U U' : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) :
    SimpleGraph (EvenV t (d * Fintype.card U) a r U') where
  Adj p q := match p, q with
    | .inl (u₁, v₁), .inl (u₂, v₂) =>
      (u₁ ≠ u₂ ∧ v₁ = kAryTreeRoot (d * Fintype.card U) (r - 1) ∧
        v₂ = kAryTreeRoot (d * Fintype.card U) (r - 1)) ∨
      (u₁ = u₂ ∧ (lambdaGadget d Γ (r - 1)).Adj v₁ v₂)
    | .inl (u₁, v₁), .inr (u₂, _, .inl _) =>
      u₁ = u₂ ∧ v₁ = kAryTreeRoot (d * Fintype.card U) (r - 1)
    | .inl _, .inr (_, _, .inr _) => False
    | .inr (u₁, _, .inl _), .inl (u₂, v₂) =>
      u₁ = u₂ ∧ v₂ = kAryTreeRoot (d * Fintype.card U) (r - 1)
    | .inr (_, _, .inr _), .inl _ => False
    | .inr (u₁, j₁, x₁), .inr (u₂, j₂, x₂) =>
      u₁ = u₂ ∧ j₁ = j₂ ∧
      match x₁, x₂ with
      | .inl w₁, .inl w₂ => Γ'.Adj w₁ w₂
      | .inl _, .inr y₂ => y₂ = kAryTreeRoot (d * Fintype.card U) (r - 2)
      | .inr y₁, .inl _ => y₁ = kAryTreeRoot (d * Fintype.card U) (r - 2)
      | .inr y₁, .inr y₂ => (lambdaGadget d Γ (r - 2)).Adj y₁ y₂
  symm := ⟨fun {p q} h ↦ by
    rcases p with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | y₁⟩ <;>
      rcases q with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;>
      first
      | (rcases h with ⟨hne, h1, h2⟩ | ⟨heq, hadj⟩
         exacts [Or.inl ⟨hne.symm, h2, h1⟩, Or.inr ⟨heq.symm, hadj.symm⟩])
      | exact ⟨h.1.symm, h.2⟩
      | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      | exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
      | exact h⟩
  loopless := ⟨fun p h ↦ by
    rcases p with ⟨u, v⟩ | ⟨u, j, w | y⟩
    · rcases h with ⟨hne, -, -⟩ | ⟨-, hadj⟩
      exacts [hne rfl, (lambdaGadget d Γ (r - 1)).loopless.irrefl v hadj]
    · exact Γ'.loopless.irrefl w h.2.2
    · exact (lambdaGadget d Γ (r - 2)).loopless.irrefl y h.2.2⟩

private noncomputable def evenLam1Emb (t : ℕ) {U U' : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) (u : Fin t) :
    lambdaGadget d Γ (r - 1) ↪g evenGraph t d Γ Γ' a r where
  toFun v := .inl (u, v)
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj h)).2
  map_rel_iff' := fun {_ _} ↦ by
    change ((u ≠ u ∧ _) ∨ (u = u ∧ (lambdaGadget d Γ (r - 1)).Adj _ _)) ↔ _; simp

private noncomputable def evenLam2Emb (t : ℕ) {U U' : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) (u : Fin t) (j : Fin a) :
    lambdaGadget d Γ (r - 2) ↪g evenGraph t d Γ Γ' a r where
  toFun y := .inr (u, j, .inr y)
  inj' _ _ h := Sum.inr.inj (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
  map_rel_iff' := fun {_ _} ↦ by
    change (u = u ∧ j = j ∧ (lambdaGadget d Γ (r - 2)).Adj _ _) ↔ _; simp

private noncomputable def evenCEmb (t : ℕ) {U U' : Type*} [Fintype U] [Nonempty U'] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) (u : Fin t) (j : Fin a) :
    cGadget Γ' ↪g evenGraph t d Γ Γ' a r where
  toFun
    | .inl b =>
      if b = cGadgetRootBool U' then evenRoot t (d * Fintype.card U) a r U' u
      else evenOtherRoot t (d * Fintype.card U) a r U' u j
    | .inr w => .inr (u, j, .inl w)
  inj' := by
    rintro (a₁ | w₁) (a₂ | w₂) h
    · by_cases h₁ : a₁ = cGadgetRootBool U' <;> by_cases h₂ : a₂ = cGadgetRootBool U'
      · subst h₁ h₂; rfl
      · simp [h₁, h₂, evenRoot, evenOtherRoot] at h
      · simp [h₁, h₂, evenRoot, evenOtherRoot] at h
      · congr 1; revert h₁ h₂; cases a₁ <;> cases a₂ <;> cases cGadgetRootBool U' <;> simp
    · dsimp only at h; split_ifs at h <;> cases h
    · dsimp only at h; split_ifs at h <;> cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2)
  map_rel_iff' := by
    rintro (a₁ | w₁) (a₂ | w₂)
    · by_cases h₁ : a₁ = cGadgetRootBool U' <;> by_cases h₂ : a₂ = cGadgetRootBool U' <;>
        simp [h₁, h₂, evenRoot, evenOtherRoot, evenGraph, SimpleGraph.irrefl]
    · by_cases h₁ : a₁ = cGadgetRootBool U' <;> simp [h₁, evenRoot, evenOtherRoot, evenGraph]
    · by_cases h₂ : a₂ = cGadgetRootBool U' <;> simp [h₂, evenRoot, evenOtherRoot, evenGraph]
    · change (evenGraph t d Γ Γ' a r).Adj (.inr (u, j, .inl w₁)) (.inr (u, j, .inl w₂)) ↔ _
      simp [evenGraph]

private lemma evenCEmb_root (t : ℕ) {U U' : Type*} [Fintype U] [Nonempty U'] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) (u : Fin t) (j : Fin a) :
    evenCEmb t d Γ Γ' a r u j (cGadgetRoot U') =
      evenRoot t (d * Fintype.card U) a r U' u := by
  rw [cGadgetRoot_eq_inl]
  change (if cGadgetRootBool U' = cGadgetRootBool U' then _ else _) = _; simp

private lemma evenCEmb_otherRoot (t : ℕ) {U U' : Type*} [Fintype U] [Nonempty U'] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) (u : Fin t) (j : Fin a) :
    evenCEmb t d Γ Γ' a r u j (cGadgetOtherRoot U') =
      evenOtherRoot t (d * Fintype.card U) a r U' u j := by
  rw [cGadgetOtherRoot_eq_inl]
  change (if (!cGadgetRootBool U') = cGadgetRootBool U' then _ else _) = _
  cases cGadgetRootBool U' <;> simp

private lemma evenCEmb_inr (t : ℕ) {U U' : Type*} [Fintype U] [Nonempty U'] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) (u : Fin t) (j : Fin a) (w : U') :
    evenCEmb t d Γ Γ' a r u j (.inr w) = .inr (u, j, .inl w) := rfl

private lemma labelGraph_pullback_map_adj {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : H.EdgeLabeling K} {k : K} (emb : G ↪g H) {a b : V}
    (h : ((C.pullback emb.toHom).labelGraph k).Adj a b) :
    (C.labelGraph k).Adj (emb a) (emb b) := by
  obtain ⟨hsub, hcol⟩ := labelGraph_adj_iff_get.mp h
  rw [EdgeLabeling.get_pullback (f := emb)] at hcol
  exact labelGraph_adj_iff_get.mpr ⟨emb.map_rel_iff.mpr hsub, hcol⟩

private lemma evenGraph_isEdgeRamsey₂ {W U V_J U' : Type*} [Fintype W] [Fintype U]
    {T : SimpleGraph W} {Γ : SimpleGraph U} {J : SimpleGraph V_J} {Γ' : SimpleGraph U'}
    {t d a r : ℕ} (ht : 3 ≤ t) (hr : 2 ≤ r) (hT : T.IsTree) [DecidableRel T.Adj]
    (hdeg : ∀ w : W, T.degree w ≤ d) {x y : W} (hxy : T.Adj x y)
    (hdist : ∀ z : W, T.dist x z ≤ r)
    (hon_iff : ∀ z : W, T.Adj x z →
      (OnLongestPath T z ↔ ∃ w ∈ T.bridgeReachSet z x, T.dist z w = r - 1))
    (A : Finset W) (hA_sub : ∀ z ∈ A, T.Adj x z ∧ OnLongestPath T z ∧ z ≠ y ∧ T.degree z ≤ 2)
    (hA_card : A.card = a) (h_other : ∀ z : W, T.Adj x z → OnLongestPath T z → z = y ∨ z ∈ A)
    (hΓ : Γ.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin (t - 1))))
    (hΓ' : Γ'.IsEdgeRamsey₂ T J)
    (hJ : J.IsVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin (t - 1))))) :
    (evenGraph t d Γ Γ' a r).IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := by
  classical
  have hbr : ∀ {a₀ b₀ : W}, T.Adj a₀ b₀ → T.IsBridge s(a₀, b₀) :=
    fun h ↦ isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h
  have : Nonempty U' := by
    obtain ⟨w₀⟩ := hT.connected.nonempty
    rcases (isEdgeRamsey₂_iff.mp hΓ' (fun _ ↦ (0 : Fin 2))) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ⟨f w₀⟩
    · obtain ⟨_, κ, _⟩ := (isVertexRamsey_iff.mp hJ) (fun _ ↦ (0 : Fin 2))
      exact ⟨f (κ ⟨0, by omega⟩)⟩
  rw [isEdgeRamsey₂_iff]; intro C; by_contra hnot; obtain ⟨hNoT, hNoK⟩ := not_or.mp hnot
  have htree1 : ∀ u : Fin t, ∃ f : (kAryTree d (r - 1)).Copy
      ((C.pullback (evenLam1Emb t d Γ Γ' a r u).toHom).labelGraph 0),
      f (kAryTreeRoot d (r - 1)) = kAryTreeRoot (d * Fintype.card U) (r - 1) := fun u ↦ by
    let e := evenLam1Emb t d Γ Γ' a r u
    obtain ⟨f, hf⟩ := obs_lambdaRamsey hΓ (r - 1) (C.pullback e.toHom)
      (fun h ↦ hNoT (h.trans (e.toCopy.isContained_labelGraph_pullback C 0)))
      (fun h ↦ hNoK (h.trans (e.toCopy.isContained_labelGraph_pullback C 1)))
    exact ⟨f, hf.trans (lambdaRoot_def _ _ _)⟩
  choose f₁ hf₁_root using htree1
  have htree2 : ∀ (u : Fin t) (j : Fin a), ∃ f : (kAryTree d (r - 2)).Copy
      ((C.pullback (evenLam2Emb t d Γ Γ' a r u j).toHom).labelGraph 0),
      f (kAryTreeRoot d (r - 2)) = kAryTreeRoot (d * Fintype.card U) (r - 2) := fun u j ↦ by
    let e := evenLam2Emb t d Γ Γ' a r u j
    obtain ⟨f, hf⟩ := obs_lambdaRamsey hΓ (r - 2) (C.pullback e.toHom)
      (fun h ↦ hNoT (h.trans (e.toCopy.isContained_labelGraph_pullback C 0)))
      (fun h ↦ hNoK (h.trans (e.toCopy.isContained_labelGraph_pullback C 1)))
    exact ⟨f, hf.trans (lambdaRoot_def _ _ _)⟩
  choose f₂ hf₂_root using htree2
  have hc_path : ∀ (u : Fin t) (j : Fin a), ∃ v : U',
      ((C.pullback (evenCEmb t d Γ Γ' a r u j).toHom).labelGraph 0).Adj
        (cGadgetRoot U') (.inr v) ∧
      ((C.pullback (evenCEmb t d Γ Γ' a r u j).toHom).labelGraph 0).Adj
        (.inr v) (cGadgetOtherRoot U') := fun u j ↦ by
    let e := evenCEmb t d Γ Γ' a r u j
    exact obs_cRamsey ht hΓ' hJ (C.pullback e.toHom)
      (fun h ↦ hNoT (h.trans (e.toCopy.isContained_labelGraph_pullback C 0)))
      (fun h ↦ hNoK (h.trans (e.toCopy.isContained_labelGraph_pullback C 1)))
  choose vOf hvOf₁ hvOf₂ using hc_path
  have hred_edge : ∃ u v : Fin t, u ≠ v ∧
      (C.labelGraph 0).Adj (evenRoot t (d * Fintype.card U) a r U' u)
        (evenRoot t (d * Fintype.card U) a r U' v) := by
    by_contra! hall
    refine hNoK ⟨⟨⟨evenRoot t (d * Fintype.card U) a r U', ?_⟩, evenRoot_injective⟩⟩
    intro u v huv
    have hadj : (evenGraph t d Γ Γ' a r).Adj (evenRoot t (d * Fintype.card U) a r U' u)
        (evenRoot t (d * Fintype.card U) a r U' v) := Or.inl ⟨huv, rfl, rfl⟩
    refine labelGraph_adj_iff_get.mpr ⟨hadj, Fin.ext ?_⟩
    have hlt := (C.get _ _ hadj).isLt
    have hne0 : (C.get _ _ hadj).val ≠ 0 :=
      fun h ↦ hall u v huv (labelGraph_adj_iff_get.mpr ⟨hadj, Fin.ext h⟩)
    omega
  obtain ⟨u, v, huv, hred_uv⟩ := hred_edge
  have hy_dist : ∀ w ∈ T.bridgeReachSet y x, T.dist y w ≤ r - 1 := fun w hw ↦ by
    have hadd := (hbr hxy).dist_eq_add_one_add_of_adj hxy (T.self_mem_bridgeReachSet x y) hw
    rw [SimpleGraph.dist_self] at hadd; have hdw := hdist w; omega
  obtain ⟨gy, hgy_root⟩ := tree_branch_isContained_kAryTree hT hxy
    (k := d) (i := r - 1) (fun z _ ↦ (hdeg z).trans (Nat.le_succ d)) hy_dist
  let S₀ : Set W := insert x (⋃ (z : W) (_ : T.Adj x z ∧ z ≠ y ∧ z ∉ A), T.bridgeReachSet z x)
  have hx_S₀ : x ∈ S₀ := Set.mem_insert _ _
  have hS₀_conn : (T.induce S₀).Connected := by
    refine Connected.mk fun a b ↦ ?_
    have hreach : ∀ s : S₀, (T.induce S₀).Reachable ⟨x, hx_S₀⟩ s := by
      rintro ⟨w, hw⟩; rcases Set.mem_insert_iff.mp hw with rfl | hw_u
      · exact Reachable.refl _
      · simp only [Set.mem_iUnion, exists_prop] at hw_u
        obtain ⟨z, ⟨hxz, hzy, hzA⟩, hw_z⟩ := hw_u
        have hsub : T.bridgeReachSet z x ⊆ S₀ := fun q hq ↦
          Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨z, ⟨hxz, hzy, hzA⟩, hq⟩)
        have hz_S₀ : z ∈ S₀ := hsub (T.self_mem_bridgeReachSet z x)
        have hadj_xz : (T.induce S₀).Adj ⟨x, hx_S₀⟩ ⟨z, hz_S₀⟩ := hxz
        exact hadj_xz.reachable.trans ((T.connected_induce_bridgeReachSet z x
          ⟨z, T.self_mem_bridgeReachSet z x⟩ ⟨w, hw_z⟩).map
            (⟨fun q ↦ ⟨q.1, hsub q.2⟩, fun h ↦ h⟩ :
              T.induce (T.bridgeReachSet z x) →g T.induce S₀))
    exact (hreach a).symm.trans (hreach b)
  have hS₀_dist : ∀ s : S₀, (T.induce S₀).dist ⟨x, hx_S₀⟩ s ≤ r - 1 := by
    rintro ⟨w, hw⟩; rw [connected_induce_tree_dist_eq hT hS₀_conn]; dsimp only
    rcases Set.mem_insert_iff.mp hw with rfl | hw_u
    · rw [SimpleGraph.dist_self]; omega
    · simp only [Set.mem_iUnion, exists_prop] at hw_u
      obtain ⟨z, ⟨hxz, hzy, hzA⟩, hw_z⟩ := hw_u
      have hne_r1 : T.dist z w ≠ r - 1 := fun heq ↦
        (h_other z hxz ((hon_iff z hxz).mpr ⟨w, hw_z, heq⟩)).elim hzy hzA
      have hadd := (hbr hxz).dist_eq_add_one_add_of_adj hxz (T.self_mem_bridgeReachSet x z) hw_z
      rw [SimpleGraph.dist_self] at hadd; have hdw := hdist w; omega
  obtain ⟨g₀, hg₀_root⟩ := rootedTree_isContained_kAryTree (r - 1)
    ⟨hS₀_conn, hT.isAcyclic.induce S₀⟩ ⟨x, hx_S₀⟩ (k := d)
    ((degree_induce_le T S₀ ⟨x, hx_S₀⟩).trans (hdeg x))
    (fun s _ ↦ (degree_induce_le T S₀ s).trans ((hdeg s.1).trans (Nat.le_succ d))) hS₀_dist
  have hz_child : ∀ z : A, ∃ z' : W, T.Adj z.1 z' ∧ z' ∈ T.bridgeReachSet z.1 x := by
    rintro ⟨z, hz⟩; obtain ⟨hxz, hon, -, -⟩ := hA_sub z hz
    obtain ⟨w₀, hw₀, hzw₀⟩ := (hon_iff z hxz).mp hon
    have hw₀z : z ≠ w₀ := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hzw₀; omega
    let p := hT.uniquePath z w₀; have hp := hT.uniquePath_isPath z w₀
    have hpos : 0 < p.length := by rw [hT.uniquePath_length_eq_dist]; omega
    have hzz' : T.Adj z (p.getVert 1) := by simpa [p] using p.adj_getVert_succ (i := 0) hpos
    exact ⟨p.getVert 1, hzz', (hbr hxz.symm).mem_bridgeReachSet_of_mem_support_of_isPath hp
      (T.self_mem_bridgeReachSet z x) hw₀ (Walk.getVert_mem_support p 1)⟩
  choose zOf hzz'_adj hz'_in using hz_child
  have hz'_branch : ∀ (z : A), T.neighborFinset z.1 = {x, zOf z} ∧
      ∀ w ∈ T.bridgeReachSet z.1 x, w = z.1 ∨ w ∈ T.bridgeReachSet (zOf z) z.1 := fun z ↦
    branch_of_deg_le_two hT (hA_sub z.1 z.2).1 (hA_sub z.1 z.2).2.2.2 (hzz'_adj z) (hz'_in z)
  have hz'_sub : ∀ (z : A), T.bridgeReachSet (zOf z) z.1 ⊆ T.bridgeReachSet z.1 x := fun z ↦
    bridgeReachSet_subset_of_adj_ne hT (hzz'_adj z) (hA_sub z.1 z.2).1.symm
      (fun h ↦ (hbr (hA_sub z.1 z.2).1.symm).notMem_bridgeReachSet (h ▸ hz'_in z))
  have hgz : ∀ z : A,
      ∃ g : (T.induce (T.bridgeReachSet (zOf z) z.1)).Copy (kAryTree d (r - 2)),
        g ⟨zOf z, T.self_mem_bridgeReachSet (zOf z) z.1⟩ = kAryTreeRoot d (r - 2) := fun z ↦ by
    have hxz := (hA_sub z.1 z.2).1
    refine tree_branch_isContained_kAryTree hT (hzz'_adj z) (k := d) (i := r - 2)
      (fun q _ ↦ (hdeg q).trans (Nat.le_succ d)) (fun q hq ↦ ?_)
    have h1 := (hbr hxz).dist_eq_add_one_add_of_adj hxz
      (T.self_mem_bridgeReachSet x z.1) (hz'_sub z hq)
    have h2 := (hbr (hzz'_adj z)).dist_eq_add_one_add_of_adj (hzz'_adj z)
      (T.self_mem_bridgeReachSet z.1 _) hq
    rw [SimpleGraph.dist_self] at h1 h2; have hdq := hdist q; omega
  choose gA hgA_root using hgz
  let eqA : A ≃ Fin a := A.equivFinOfCardEq hA_card
  let branch (w : W) : W := (hT.uniquePath x w).getVert 1
  have hbranch_spec : ∀ {w z : W}, x ≠ w → T.Adj x z → w ∈ T.bridgeReachSet z x →
      branch w = z := fun {w z} hxw hxz hw ↦ by
    let p := hT.uniquePath x w; have hp := hT.uniquePath_isPath x w
    have hpos : 0 < p.length := by
      rw [hT.uniquePath_length_eq_dist]
      exact Nat.pos_of_ne_zero fun h0 ↦ hxw ((hT.connected x w).dist_eq_zero_iff.mp h0)
    have hadj : T.Adj x (branch w) := by simpa [branch, p] using p.adj_getVert_succ (i := 0) hpos
    have hw' : w ∈ T.bridgeReachSet (branch w) x := by
      simpa [branch, p] using (isTree_bridgeReachSet_endpoints_of_path hT hp hpos).2
    by_contra hne
    exact (Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT hadj hxz hne) hw' hw).elim
  have hS₀_iff : ∀ w : W,
      w ∈ S₀ ↔ w ∉ T.bridgeReachSet y x ∧ ∀ z ∈ A, w ∉ T.bridgeReachSet z x := by
    intro w; constructor
    · rintro (hwx | hw_u)
      · rw [hwx]; exact ⟨(hbr hxy).notMem_bridgeReachSet_swap,
          fun z hz ↦ (hbr (hA_sub z hz).1).notMem_bridgeReachSet_swap⟩
      · simp only [Set.mem_iUnion, exists_prop] at hw_u
        obtain ⟨z₀, ⟨hxz₀, hzy₀, hzA₀⟩, hw_z₀⟩ := hw_u
        exact ⟨Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT hxz₀ hxy hzy₀) hw_z₀,
          fun z hz ↦ Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT hxz₀
            (hA_sub z hz).1 (fun h ↦ hzA₀ (h ▸ hz))) hw_z₀⟩
    · rintro ⟨hny, hnA⟩; by_cases hwx : w = x
      · rw [hwx]; exact hx_S₀
      · obtain ⟨z, hxz, hw_z⟩ := exists_unique_branch_of_ne hT (Ne.symm hwx)
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr
          ⟨z, ⟨hxz, fun h ↦ hny (h ▸ hw_z), fun h ↦ hnA z h hw_z⟩, hw_z⟩)
  let φ : W → EvenV t (d * Fintype.card U) a r U' := fun w ↦
    if hw_y : w ∈ T.bridgeReachSet y x then .inl (v, f₁ v (gy ⟨w, hw_y⟩))
    else if hw_S₀ : w ∈ S₀ then .inl (u, f₁ u (g₀ ⟨w, hw_S₀⟩))
    else let z := branch w; if hzA : z ∈ A then
      if hwz : w = z then .inr (u, eqA ⟨z, hzA⟩, .inl (vOf u (eqA ⟨z, hzA⟩)))
      else .inr (u, eqA ⟨z, hzA⟩, .inr (f₂ u (eqA ⟨z, hzA⟩) (gA ⟨z, hzA⟩ ⟨w, by
        have hwx : x ≠ w := fun h ↦ hw_S₀ (h ▸ hx_S₀)
        obtain ⟨z', hxz', hw_z'⟩ := exists_unique_branch_of_ne hT hwx
        have hbr_eq : z = z' := hbranch_spec hwx hxz' hw_z'
        exact (hz'_branch ⟨z, hzA⟩).2 w
          (by dsimp only; rw [hbr_eq]; exact hw_z') |>.resolve_left hwz⟩)))
    else .inl (u, kAryTreeRoot (d * Fintype.card U) (r - 1))
  have hφ_y : ∀ {w : W} (hw : w ∈ T.bridgeReachSet y x),
      φ w = .inl (v, f₁ v (gy ⟨w, hw⟩)) := fun hw ↦ by simp only [φ, hw, ↓reduceDIte]
  have hφ_S₀ : ∀ {w : W} (hw : w ∈ S₀),
      φ w = .inl (u, f₁ u (g₀ ⟨w, hw⟩)) := fun {w} hw ↦ by
    have hny : w ∉ T.bridgeReachSet y x := ((hS₀_iff w).mp hw).1
    simp only [φ, hny, ↓reduceDIte, hw]
  have hφ_z : ∀ {z : W} (hz : z ∈ A),
      φ z = .inr (u, eqA ⟨z, hz⟩, .inl (vOf u (eqA ⟨z, hz⟩))) := fun {z} hz ↦ by
    have hxz := (hA_sub z hz).1; have hzy := (hA_sub z hz).2.2.1
    have hz_mem := T.self_mem_bridgeReachSet z x
    have hny : z ∉ T.bridgeReachSet y x :=
      Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT hxz hxy hzy) hz_mem
    have hnS₀ : z ∉ S₀ := fun h ↦ ((hS₀_iff z).mp h).2 z hz hz_mem
    have hbr_eq : branch z = z := hbranch_spec hxz.ne hxz hz_mem
    have hzA' : branch z ∈ A := hbr_eq.symm ▸ hz
    have hsub : (⟨branch z, hzA'⟩ : A) = ⟨z, hz⟩ := Subtype.ext hbr_eq
    simp only [φ, hny, hnS₀, hzA', ↓reduceDIte]
    rw [dite_eq_left_of_eq_true (eq_true hbr_eq.symm), hsub]
  have hφ_z' : ∀ {z : W} (hz : z ∈ A) {w : W} (hw : w ∈ T.bridgeReachSet (zOf ⟨z, hz⟩) z),
      φ w = .inr (u, eqA ⟨z, hz⟩, .inr (f₂ u (eqA ⟨z, hz⟩) (gA ⟨z, hz⟩ ⟨w, hw⟩))) := by
    intro z hz w hw
    have hxz := (hA_sub z hz).1; have hzy := (hA_sub z hz).2.2.1
    have hw_ne_z : w ≠ z := fun h ↦ (hbr (hzz'_adj ⟨z, hz⟩)).notMem_bridgeReachSet_swap (h ▸ hw)
    have hw_zx := hz'_sub ⟨z, hz⟩ hw
    have hwx : x ≠ w := fun h ↦ (hbr hxz).notMem_bridgeReachSet_swap (h ▸ hw_zx)
    have hny : w ∉ T.bridgeReachSet y x :=
      Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT hxz hxy hzy) hw_zx
    have hnS₀ : w ∉ S₀ := fun h ↦ ((hS₀_iff w).mp h).2 z hz hw_zx
    have hbr_eq : branch w = z := hbranch_spec hwx hxz hw_zx
    have hzA' : branch w ∈ A := hbr_eq.symm ▸ hz
    have hw_ne_br : w ≠ branch w := hbr_eq ▸ hw_ne_z
    have hg_eq : ∀ (a₁ a₂ : A), a₁ = a₂ →
        ∀ (h₁ : w ∈ T.bridgeReachSet (zOf a₁) a₁.1) (h₂ : w ∈ T.bridgeReachSet (zOf a₂) a₂.1),
          (.inr (u, eqA a₁, .inr (f₂ u (eqA a₁) (gA a₁ ⟨w, h₁⟩))) :
            EvenV t (d * Fintype.card U) a r U') =
          .inr (u, eqA a₂, .inr (f₂ u (eqA a₂) (gA a₂ ⟨w, h₂⟩))) := by
      rintro _ _ rfl _ _; rfl
    simp only [φ, hny, hnS₀, hzA', hw_ne_br, ↓reduceDIte]
    exact hg_eq _ _ (Subtype.ext hbr_eq) _ _
  have hpart : ∀ w : W, w ∈ T.bridgeReachSet y x ∨ w ∈ S₀ ∨
      ∃ z : A, w = z.1 ∨ w ∈ T.bridgeReachSet (zOf z) z.1 := fun w ↦
    if hwy : w ∈ T.bridgeReachSet y x then Or.inl hwy
    else if hwS : w ∈ S₀ then Or.inr (Or.inl hwS)
    else Or.inr (Or.inr (by
      have hnot := (hS₀_iff w).not.mp hwS; push Not at hnot
      obtain ⟨z, hz, hwz⟩ := hnot hwy; exact ⟨⟨z, hz⟩, (hz'_branch ⟨z, hz⟩).2 w hwz⟩))
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ by
    rcases hpart w₁ with h₁ | h₁ | ⟨z₁, rfl | h₁⟩ <;>
      rcases hpart w₂ with h₂ | h₂ | ⟨z₂, rfl | h₂⟩ <;>
      first
      | (rw [hφ_y h₁, hφ_y h₂] at heq; exact congrArg Subtype.val
          (gy.injective ((f₁ v).injective (Prod.mk.inj (Sum.inl.inj heq)).2)))
      | (rw [hφ_S₀ h₁, hφ_S₀ h₂] at heq; exact congrArg Subtype.val
          (g₀.injective ((f₁ u).injective (Prod.mk.inj (Sum.inl.inj heq)).2)))
      | (rw [hφ_z z₁.2, hφ_z z₂.2] at heq; exact congrArg Subtype.val
          (eqA.injective (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).2).1))
      | (rw [hφ_z' z₁.2 h₁, hφ_z' z₂.2 h₂] at heq
         have hj : z₁ = z₂ := eqA.injective (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).2).1
         subst hj; exact congrArg Subtype.val ((gA z₁).injective ((f₂ u (eqA z₁)).injective
           (Sum.inr.inj (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).2).2))))
      | (rw [hφ_y h₁, hφ_S₀ h₂] at heq; exact (huv.symm (Prod.mk.inj (Sum.inl.inj heq)).1).elim)
      | (rw [hφ_S₀ h₁, hφ_y h₂] at heq; exact (huv (Prod.mk.inj (Sum.inl.inj heq)).1).elim)
      | (first | rw [hφ_y h₁] at heq | rw [hφ_S₀ h₁] at heq |
           rw [hφ_z z₁.2] at heq | rw [hφ_z' z₁.2 h₁] at heq
         first | rw [hφ_y h₂] at heq | rw [hφ_S₀ h₂] at heq |
           rw [hφ_z z₂.2] at heq | rw [hφ_z' z₂.2 h₂] at heq
         first
         | cases (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj heq)).2).2
         | cases heq)
  let idx : W → ℕ := fun w ↦
    if w ∈ T.bridgeReachSet y x then 0 else if w ∈ S₀ then 1
    else if ∃ z : A, w = z.1 then 2 else 3
  have hidx0 : ∀ {w}, w ∈ T.bridgeReachSet y x → idx w = 0 := fun hw ↦ by
    simp only [idx, hw, ↓reduceIte]
  have hidx1 : ∀ {w}, w ∈ S₀ → idx w = 1 := fun hw ↦ by
    have hny := ((hS₀_iff _).mp hw).1; simp only [idx, hny, hw, ↓reduceIte]
  have hidx2 : ∀ (z : A), idx z.1 = 2 := fun z ↦ by
    have hz_zx := T.self_mem_bridgeReachSet z.1 x
    have hny : z.1 ∉ T.bridgeReachSet y x := Set.disjoint_left.mp
      (disjoint_bridgeReachSet_of_adj_ne hT (hA_sub z.1 z.2).1 hxy (hA_sub z.1 z.2).2.2.1) hz_zx
    have hnS : z.1 ∉ S₀ := fun h ↦ ((hS₀_iff z.1).mp h).2 z.1 z.2 hz_zx
    have hex : ∃ z' : A, z.1 = z'.1 := ⟨z, rfl⟩; simp only [idx, hny, hnS, hex, ↓reduceIte]
  have hidx3 : ∀ {z : A} {w}, w ∈ T.bridgeReachSet (zOf z) z.1 → idx w = 3 := fun {z w} hw ↦ by
    have hw_zx := hz'_sub z hw
    have hny : w ∉ T.bridgeReachSet y x := Set.disjoint_left.mp
      (disjoint_bridgeReachSet_of_adj_ne hT (hA_sub z.1 z.2).1 hxy (hA_sub z.1 z.2).2.2.1) hw_zx
    have hnS : w ∉ S₀ := fun h ↦ ((hS₀_iff w).mp h).2 z.1 z.2 hw_zx
    have hnz : ¬ ∃ z' : A, w = z'.1 := by
      rintro ⟨z', rfl⟩; rcases eq_or_ne z'.1 z.1 with hweq | hwne
      · exact (hbr (hzz'_adj z)).notMem_bridgeReachSet_swap (hweq ▸ hw)
      · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT (hA_sub z.1 z.2).1
          (hA_sub z'.1 z'.2).1 hwne.symm) hw_zx (T.self_mem_bridgeReachSet z'.1 x)
    simp only [idx, hny, hnS, hnz, ↓reduceIte]
  have hedge : ∀ {w₁ w₂ : W}, T.Adj w₁ w₂ → idx w₁ ≤ idx w₂ →
      (C.labelGraph 0).Adj (φ w₁) (φ w₂) := fun {w₁ w₂} hw₁₂ hle ↦ by
    rcases hpart w₁ with h₁ | h₁ | ⟨z₁, rfl | h₁⟩ <;>
      rcases hpart w₂ with h₂ | h₂ | ⟨z₂, rfl | h₂⟩
    · rw [hφ_y h₁, hφ_y h₂]
      exact labelGraph_pullback_map_adj (evenLam1Emb t d Γ Γ' a r v)
        ((f₁ v).toHom.map_adj (gy.toHom.map_adj (v := ⟨w₁, h₁⟩) (w := ⟨w₂, h₂⟩) hw₁₂))
    · obtain ⟨rfl, rfl⟩ :=
        T.eq_of_mem_bridgeReachSet_of_notMem_of_adj h₁ ((hS₀_iff w₂).mp h₂).1 hw₁₂
      rw [hφ_y h₁, hφ_S₀ h₂,
        show (⟨w₁, h₁⟩ : T.bridgeReachSet w₁ w₂) = ⟨w₁, T.self_mem_bridgeReachSet w₁ w₂⟩ from rfl,
        show (⟨w₂, h₂⟩ : S₀) = ⟨w₂, hx_S₀⟩ from rfl, hgy_root, hg₀_root, hf₁_root v, hf₁_root u]
      exact hred_uv.symm
    · have hn₂ : z₂.1 ∉ T.bridgeReachSet y x := Set.disjoint_right.mp
        (disjoint_bridgeReachSet_of_adj_ne hT hxy (hA_sub z₂.1 z₂.2).1
          (hA_sub z₂.1 z₂.2).2.2.1.symm) (T.self_mem_bridgeReachSet z₂.1 x)
      obtain ⟨_, hzx⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj h₁ hn₂ hw₁₂
      exact ((hbr (hA_sub z₂.1 z₂.2).1).notMem_bridgeReachSet_swap
        (hzx ▸ T.self_mem_bridgeReachSet z₂.1 x)).elim
    · have hw₂_zx := hz'_sub z₂ h₂
      have hn₂ : w₂ ∉ T.bridgeReachSet y x := Set.disjoint_right.mp
        (disjoint_bridgeReachSet_of_adj_ne hT hxy (hA_sub z₂.1 z₂.2).1
          (hA_sub z₂.1 z₂.2).2.2.1.symm) hw₂_zx
      obtain ⟨_, hwx⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj h₁ hn₂ hw₁₂
      exact ((hbr (hA_sub z₂.1 z₂.2).1).notMem_bridgeReachSet_swap (hwx ▸ hw₂_zx)).elim
    · rw [hidx1 h₁, hidx0 h₂] at hle; omega
    · rw [hφ_S₀ h₁, hφ_S₀ h₂]
      exact labelGraph_pullback_map_adj (evenLam1Emb t d Γ Γ' a r u)
        ((f₁ u).toHom.map_adj (g₀.toHom.map_adj (v := ⟨w₁, h₁⟩) (w := ⟨w₂, h₂⟩) hw₁₂))
    · obtain ⟨_, hwx⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj
        (T.self_mem_bridgeReachSet z₂.1 x) (((hS₀_iff w₁).mp h₁).2 z₂.1 z₂.2) hw₁₂.symm
      rw [hφ_S₀ h₁, hφ_z z₂.2, show (⟨w₁, h₁⟩ : S₀) = ⟨x, hx_S₀⟩ from Subtype.ext hwx,
        hg₀_root, hf₁_root u]
      have hadj' := labelGraph_pullback_map_adj
        (evenCEmb t d Γ Γ' a r u (eqA z₂)) (hvOf₁ u (eqA z₂))
      rwa [evenCEmb_root, evenCEmb_inr] at hadj'
    · obtain ⟨rfl, _⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj
        (hz'_sub z₂ h₂) (((hS₀_iff w₁).mp h₁).2 z₂.1 z₂.2) hw₁₂.symm
      exact ((hbr (hzz'_adj z₂)).notMem_bridgeReachSet_swap h₂).elim
    · rw [hidx2 z₁, hidx0 h₂] at hle; omega
    · rw [hidx2 z₁, hidx1 h₂] at hle; omega
    · have hn₂ : z₂.1 ∉ T.bridgeReachSet z₁.1 x := Set.disjoint_right.mp
        (disjoint_bridgeReachSet_of_adj_ne hT (hA_sub z₁.1 z₁.2).1 (hA_sub z₂.1 z₂.2).1
          hw₁₂.ne) (T.self_mem_bridgeReachSet z₂.1 x)
      obtain ⟨_, hzx⟩ :=
        T.eq_of_mem_bridgeReachSet_of_notMem_of_adj (T.self_mem_bridgeReachSet z₁.1 x) hn₂ hw₁₂
      exact ((hA_sub z₂.1 z₂.2).1.ne hzx.symm).elim
    · by_cases heqz : z₁ = z₂
      · subst heqz
        have hw₂_mem : w₂ ∈ T.neighborFinset z₁.1 := (T.mem_neighborFinset z₁.1 w₂).mpr hw₁₂
        rw [(hz'_branch z₁).1, Finset.mem_insert, Finset.mem_singleton] at hw₂_mem
        rcases hw₂_mem with rfl | rfl
        · exact ((hbr (hA_sub z₁.1 z₁.2).1).notMem_bridgeReachSet_swap (hz'_sub z₁ h₂)).elim
        · rw [hφ_z z₁.2, hφ_z' z₁.2 h₂,
            show (⟨zOf z₁, h₂⟩ : T.bridgeReachSet (zOf z₁) z₁.1) =
              ⟨zOf z₁, T.self_mem_bridgeReachSet (zOf z₁) z₁.1⟩ from rfl,
            hgA_root z₁, hf₂_root u (eqA z₁)]
          have hadj' := labelGraph_pullback_map_adj (evenCEmb t d Γ Γ' a r u (eqA z₁))
            (hvOf₂ u (eqA z₁))
          rwa [evenCEmb_inr, evenCEmb_otherRoot] at hadj'
      · have hn₁ : z₁.1 ∉ T.bridgeReachSet z₂.1 x := Set.disjoint_left.mp
          (disjoint_bridgeReachSet_of_adj_ne hT (hA_sub z₁.1 z₁.2).1 (hA_sub z₂.1 z₂.2).1
            (fun h ↦ heqz (Subtype.ext h))) (T.self_mem_bridgeReachSet z₁.1 x)
        obtain ⟨rfl, _⟩ :=
          T.eq_of_mem_bridgeReachSet_of_notMem_of_adj (hz'_sub z₂ h₂) hn₁ hw₁₂.symm
        exact ((hbr (hzz'_adj z₂)).notMem_bridgeReachSet_swap h₂).elim
    · rw [hidx3 h₁, hidx0 h₂] at hle; omega
    · rw [hidx3 h₁, hidx1 h₂] at hle; omega
    · rw [hidx3 h₁, hidx2 z₂] at hle; omega
    · by_cases heqz : z₁ = z₂
      · subst heqz; rw [hφ_z' z₁.2 h₁, hφ_z' z₁.2 h₂]
        exact labelGraph_pullback_map_adj (evenLam2Emb t d Γ Γ' a r u (eqA z₁))
          ((f₂ u (eqA z₁)).toHom.map_adj
            ((gA z₁).toHom.map_adj (v := ⟨w₁, h₁⟩) (w := ⟨w₂, h₂⟩) hw₁₂))
      · have hn₂ : w₂ ∉ T.bridgeReachSet z₁.1 x := Set.disjoint_right.mp
          (disjoint_bridgeReachSet_of_adj_ne hT (hA_sub z₁.1 z₁.2).1 (hA_sub z₂.1 z₂.2).1
            (fun h ↦ heqz (Subtype.ext h))) (hz'_sub z₂ h₂)
        obtain ⟨_, hwx⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj (hz'_sub z₁ h₁) hn₂ hw₁₂
        exact ((hbr (hA_sub z₂.1 z₂.2).1).notMem_bridgeReachSet_swap (hwx ▸ hz'_sub z₂ h₂)).elim
  refine hNoT ⟨⟨⟨φ, fun {w₁ w₂} hw₁₂ ↦ ?_⟩, hφ_inj⟩⟩
  rcases le_total (idx w₁) (idx w₂) with hle | hle
  · exact hedge hw₁₂ hle
  · exact (hedge hw₁₂.symm hle).symm

end EvenDiameterGraph

/-! ### 3. Canonical Coloring `evenPhi`, `(T, K_t · K_2)`-Freeness, and Even Existence -/

section EvenDiameterFree

private def isRedEvenEdge (t k a r : ℕ) (U' : Type*) :
    EvenV t k a r U' → EvenV t k a r U' → Prop
  | .inl (u₁, v₁), .inl (u₂, v₂) => u₁ = u₂ ∧ (kAryTree k (r - 1)).Adj v₁ v₂
  | .inl (u₁, v₁), .inr (u₂, _, .inl _) => u₁ = u₂ ∧ v₁ = kAryTreeRoot k (r - 1)
  | .inr (u₁, _, .inl _), .inl (u₂, v₂) => u₁ = u₂ ∧ v₂ = kAryTreeRoot k (r - 1)
  | .inr (u₁, j₁, .inl _), .inr (u₂, j₂, .inr y₂) =>
    u₁ = u₂ ∧ j₁ = j₂ ∧ y₂ = kAryTreeRoot k (r - 2)
  | .inr (u₁, j₁, .inr y₁), .inr (u₂, j₂, .inl _) =>
    u₁ = u₂ ∧ j₁ = j₂ ∧ y₁ = kAryTreeRoot k (r - 2)
  | .inr (u₁, j₁, .inr y₁), .inr (u₂, j₂, .inr y₂) =>
    u₁ = u₂ ∧ j₁ = j₂ ∧ (kAryTree k (r - 2)).Adj y₁ y₂
  | _, _ => False

private lemma isRedEvenEdge_symm (t k a r : ℕ) (U' : Type*) (p q : EvenV t k a r U') :
    isRedEvenEdge t k a r U' p q ↔ isRedEvenEdge t k a r U' q p := by
  rcases p with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | y₁⟩ <;>
    rcases q with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;>
    simp only [isRedEvenEdge, eq_comm, adj_comm]

private lemma isRedEvenEdge_le_evenGraph {U U' : Type*} [Fintype U] {t d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {p q : EvenV t (d * Fintype.card U) a r U'}
    (h : isRedEvenEdge t (d * Fintype.card U) a r U' p q) :
    (evenGraph t d Γ Γ' a r).Adj p q := by
  rcases p with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | y₁⟩ <;>
    rcases q with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;>
    first
    | exact Or.inr ⟨h.1, kAryTree_le_lambdaGadget d Γ (r - 1) h.2⟩
    | exact h
    | exact ⟨h.1, h.2.1, kAryTree_le_lambdaGadget d Γ (r - 2) h.2.2⟩
    | exact False.elim h

private noncomputable def evenPhi (t : ℕ) {U U' : Type*} [Fintype U] (d : ℕ)
    (Γ : SimpleGraph U) (Γ' : SimpleGraph U') (a r : ℕ) :
    (evenGraph t d Γ Γ' a r).EdgeLabeling (Fin 2) := by
  classical
  exact EdgeLabeling.mk
    (fun p q _ ↦ if isRedEvenEdge t (d * Fintype.card U) a r U' p q then 0 else 1)
    (fun p q _ ↦ by simp only [isRedEvenEdge_symm t (d * Fintype.card U) a r U' p q])

private lemma evenPhi_get {t : ℕ} {U U' : Type*} [Fintype U] {d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {p q : EvenV t (d * Fintype.card U) a r U'}
    (hpq : (evenGraph t d Γ Γ' a r).Adj p q) :
    (evenPhi t d Γ Γ' a r).get p q hpq = @ite _
      (isRedEvenEdge t (d * Fintype.card U) a r U' p q) (Classical.propDecidable _) 0 1 := by
  dsimp only [evenPhi]; exact EdgeLabeling.get_mk _ _ _ _ _

private lemma evenPhi_red_adj_iff {t : ℕ} {U U' : Type*} [Fintype U] {d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {p q : EvenV t (d * Fintype.card U) a r U'} :
    ((evenPhi t d Γ Γ' a r).labelGraph 0).Adj p q ↔
      isRedEvenEdge t (d * Fintype.card U) a r U' p q := by
  rw [labelGraph_adj_iff_get]; refine ⟨fun ⟨hpq, h0⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [evenPhi_get] at h0
    split_ifs at h0 with h <;> first | exact h | exact absurd h0 one_ne_zero
  · have hpq := isRedEvenEdge_le_evenGraph (Γ := Γ) (Γ' := Γ') h
    exact ⟨hpq, by rw [evenPhi_get hpq]; simp [h]⟩

private lemma evenPhi_blue_adj_iff {t : ℕ} {U U' : Type*} [Fintype U] {d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {p q : EvenV t (d * Fintype.card U) a r U'} :
    ((evenPhi t d Γ Γ' a r).labelGraph 1).Adj p q ↔
      (evenGraph t d Γ Γ' a r).Adj p q ∧
        ¬ isRedEvenEdge t (d * Fintype.card U) a r U' p q := by
  rw [labelGraph_adj_iff_get]
  refine ⟨fun ⟨hpq, h1⟩ ↦ ?_, fun ⟨hpq, hnot⟩ ↦ ⟨hpq, by rw [evenPhi_get hpq]; simp [hnot]⟩⟩
  rw [evenPhi_get] at h1
  split_ifs at h1 with h <;> first | exact absurd h1 zero_ne_one | exact ⟨hpq, h⟩

private lemma even_cliqueFree_of_range {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {t : ℕ} (emb : G ↪g H) (hG : G.CliqueFree t) {K : Finset β} (hK : H.IsNClique t K)
    (hall : ∀ z ∈ K, ∃ a, z = emb a) : False := by
  classical
  let K' := K.preimage emb emb.injective.injOn
  have hmap : K'.image emb = K := Finset.ext fun z ↦
    ⟨fun hz ↦ let ⟨_, ha, h⟩ := Finset.mem_image.mp hz; h ▸ Finset.mem_preimage.mp ha,
     fun hz ↦ let ⟨a, ha⟩ := hall z hz
       Finset.mem_image.mpr ⟨a, Finset.mem_preimage.mpr (ha ▸ hz), ha.symm⟩⟩
  refine hG K' ⟨fun a ha b hb hab ↦ emb.map_rel_iff.mp (hK.isClique
    (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb) (emb.injective.ne hab)),
    by rw [← hK.card_eq, ← hmap, Finset.card_image_of_injective K' emb.injective]⟩

private lemma evenPhi_blue_free {U U' : Type*} [Fintype U] {Γ : SimpleGraph U}
    {Γ' : SimpleGraph U'} {t d a r : ℕ} (ht : 2 ≤ t)
    (hΓ : Γ.CliqueFree t) (hΓ' : Γ'.CliqueFree t) :
    ¬ (cliqueAttachedCliques t 1 2 ⊑ (evenPhi t d Γ Γ' a r).labelGraph 1) := by
  classical
  let B := (evenPhi t d Γ Γ' a r).labelGraph 1
  let base : Finset (EvenV t (d * Fintype.card U) a r U') :=
    Finset.univ.image (evenRoot t (d * Fintype.card U) a r U')
  have hno_out : ∀ p ∈ base, ∀ q ∉ base, ¬ B.Adj p q := by
    intro p hp q hq hpq; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
    rcases evenPhi_blue_adj_iff.mp hpq with ⟨hadj, hnot⟩
    rcases q with ⟨u', v'⟩ | ⟨u', j', w' | y'⟩
    · rcases hadj with ⟨-, -, hv'⟩ | ⟨rfl, hlam⟩
      · exact hq (Finset.mem_image.mpr ⟨u', Finset.mem_univ _, by simp [evenRoot, hv']⟩)
      · exact lambdaPhi_labelGraph_one_not_adj_root d Γ (r - 1) v'
          (lambdaPhi_labelGraph_one_adj_iff.mpr ⟨(lambdaRoot_def d Γ (r - 1)).symm ▸ hlam,
            fun hk ↦ hnot ⟨rfl, lambdaRoot_def d Γ (r - 1) ▸ hk⟩⟩)
    · exact hnot hadj
    · exact hadj
  refine not_isContained_kt_k2_of_only_base (t := t) (ht := by omega) (base := base) ?_ hno_out
  intro K hK; obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  by_cases hbase : z₀ ∈ base
  · refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rcases eq_or_ne z z₀ with rfl | hne; · exact hbase
      · by_contra hnot; exact hno_out z₀ hbase z hnot (hK.isClique hz₀ hz hne.symm)
    · rw [hK.card_eq, Finset.card_image_of_injective _ evenRoot_injective, Finset.card_univ,
        Fintype.card_fin]
  · exfalso; rcases z₀ with ⟨u₀, y₀⟩ | ⟨u₀, j₀, w₀ | y₀⟩
    · have hall : ∀ z ∈ K, ∃ y, z = .inl (u₀, y) := fun z hz ↦ by
        rcases eq_or_ne z (.inl (u₀, y₀)) with rfl | hne; · exact ⟨y₀, rfl⟩
        · obtain ⟨hadj, hnot⟩ := evenPhi_blue_adj_iff.mp (hK.isClique hz₀ hz hne.symm)
          rcases z with ⟨u, y⟩ | ⟨u, j, w | y⟩
          · rcases hadj with ⟨-, hy₀, _⟩ | ⟨rfl, _⟩
            · exact (hbase (Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _,
                by simp [evenRoot, hy₀]⟩)).elim
            · exact ⟨y, rfl⟩
          · exact (hnot hadj).elim
          · exact hadj.elim
      exact even_cliqueFree_of_range
        ({ toFun := fun y ↦ .inl (u₀, y), inj' := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2,
           map_rel_iff' := fun {a₁ a₂} ↦ by
             change B.Adj (.inl (u₀, a₁)) (.inl (u₀, a₂)) ↔ _
             rw [evenPhi_blue_adj_iff, lambdaPhi_labelGraph_one_adj_iff]
             simp [evenGraph, isRedEvenEdge] } : (lambdaPhi d Γ (r - 1)).labelGraph 1 ↪g B)
        (lambdaPhi_labelGraph_one_cliqueFree d Γ ht hΓ (r - 1)) hK hall
    · have hall : ∀ z ∈ K, ∃ w : U', z = .inr (u₀, j₀, .inl w) := fun z hz ↦ by
        rcases eq_or_ne z (.inr (u₀, j₀, .inl w₀)) with rfl | hne; · exact ⟨w₀, rfl⟩
        · obtain ⟨hadj, hnot⟩ := evenPhi_blue_adj_iff.mp (hK.isClique hz₀ hz hne.symm)
          rcases z with ⟨u, y⟩ | ⟨u, j, w | y⟩
          · exact (hnot hadj).elim
          · exact ⟨w, by rw [hadj.1, hadj.2.1]⟩
          · exact (hnot hadj).elim
      exact even_cliqueFree_of_range
        ({ toFun := fun w ↦ .inr (u₀, j₀, .inl w)
           inj' := fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
           map_rel_iff' := fun {a₁ a₂} ↦ by
             change B.Adj (.inr (u₀, j₀, .inl a₁)) (.inr (u₀, j₀, .inl a₂)) ↔ _
             rw [evenPhi_blue_adj_iff]; simp [evenGraph, isRedEvenEdge] } : Γ' ↪g B)
        hΓ' hK hall
    · have hall : ∀ z ∈ K, ∃ y, z = .inr (u₀, j₀, .inr y) := fun z hz ↦ by
        rcases eq_or_ne z (.inr (u₀, j₀, .inr y₀)) with rfl | hne; · exact ⟨y₀, rfl⟩
        · obtain ⟨hadj, hnot⟩ := evenPhi_blue_adj_iff.mp (hK.isClique hz₀ hz hne.symm)
          rcases z with ⟨u, y⟩ | ⟨u, j, w | y⟩
          · exact hadj.elim
          · exact (hnot hadj).elim
          · exact ⟨y, by rw [hadj.1, hadj.2.1]⟩
      exact even_cliqueFree_of_range
        ({ toFun := fun y ↦ .inr (u₀, j₀, .inr y)
           inj' := fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
           map_rel_iff' := fun {a₁ a₂} ↦ by
             change B.Adj (.inr (u₀, j₀, .inr a₁)) (.inr (u₀, j₀, .inr a₂)) ↔ _
             rw [evenPhi_blue_adj_iff, lambdaPhi_labelGraph_one_adj_iff]
             simp [evenGraph, isRedEvenEdge] } : (lambdaPhi d Γ (r - 2)).labelGraph 1 ↪g B)
        (lambdaPhi_labelGraph_one_cliqueFree d Γ ht hΓ (r - 2)) hK hall

private def evenComp {t k a r : ℕ} {U' : Type*} : EvenV t k a r U' → Fin t
  | .inl (u, _) => u
  | .inr (u, _, _) => u

private def evenBranch {t k a r : ℕ} {U' : Type*} : EvenV t k a r U' → Option (Fin a)
  | .inl _ => none
  | .inr (_, j, _) => some j

private lemma evenPhi_red_comp_eq {t : ℕ} {U U' : Type*} [Fintype U] {d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {p q : EvenV t (d * Fintype.card U) a r U'}
    (h : ((evenPhi t d Γ Γ' a r).labelGraph 0).Adj p q) : evenComp p = evenComp q := by
  rw [evenPhi_red_adj_iff] at h
  rcases p with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | y₁⟩ <;>
    rcases q with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;>
    first | exact h.1 | cases h

private lemma evenPhi_red_branch_eq {t : ℕ} {U U' : Type*} [Fintype U] {d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {u₀ : Fin t}
    {p q : EvenV t (d * Fintype.card U) a r U'}
    (h : ((evenPhi t d Γ Γ' a r).labelGraph 0).Adj p q)
    (hp : p ≠ evenRoot t (d * Fintype.card U) a r U' u₀)
    (hq : q ≠ evenRoot t (d * Fintype.card U) a r U' u₀)
    (hcomp : evenComp p = u₀) : evenBranch p = evenBranch q := by
  rw [evenPhi_red_adj_iff] at h
  rcases p with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | y₁⟩ <;>
    rcases q with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;>
    first
    | rfl
    | exact congrArg some h.2.1
    | (rcases h with ⟨rfl, rfl⟩; obtain rfl : u₁ = u₀ := hcomp; exact (hp rfl).elim)
    | (rcases h with ⟨rfl, rfl⟩; obtain rfl : u₁ = u₀ := hcomp; exact (hq rfl).elim)
    | exact False.elim h

private lemma walk_red_avoid_root_const {t : ℕ} {U U' : Type*} [Fintype U] {d a r : ℕ}
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {u₀ : Fin t}
    {p₁ p₂ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk p₁ p₂)
    (hno : evenRoot t (d * Fintype.card U) a r U' u₀ ∉ q.support) (hc : evenComp p₁ = u₀) :
    ∀ v ∈ q.support, evenComp v = u₀ ∧ evenBranch v = evenBranch p₁ ∧
      v ≠ evenRoot t (d * Fintype.card U) a r U' u₀ := by
  induction q with
  | nil =>
    intro v hv; simp only [Walk.support_nil, List.mem_singleton] at hv; subst hv
    exact ⟨hc, rfl, fun h ↦ hno (h ▸ List.mem_singleton.mpr rfl)⟩
  | @cons x y z hxy rest ih =>
    have hx_ne : x ≠ evenRoot t (d * Fintype.card U) a r U' u₀ :=
      fun h ↦ hno (h ▸ Walk.start_mem_support _)
    have hno_rest := fun h ↦ hno (List.mem_cons_of_mem x h)
    have hy_comp : evenComp y = u₀ := (evenPhi_red_comp_eq hxy).symm.trans hc
    have hy_ne : y ≠ evenRoot t (d * Fintype.card U) a r U' u₀ :=
      fun h ↦ hno_rest (h ▸ Walk.start_mem_support _)
    have hbr : evenBranch x = evenBranch y := evenPhi_red_branch_eq hxy hx_ne hy_ne hc
    intro v hv; simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv_rest
    · exact ⟨hc, rfl, hx_ne⟩
    · obtain ⟨h1, h2, h3⟩ := ih hno_rest hy_comp v hv_rest; exact ⟨h1, h2.trans hbr.symm, h3⟩

private lemma kAryTree_walk_avoid_root_proj {k m : ℕ} (c : Fin k)
    {a b : kAryTreeV k (m + 1)} (q : (kAryTree k (m + 1)).Walk a b)
    (hno : kAryTreeRoot k (m + 1) ∉ q.support) :
    ∀ x : kAryTreeV k m, a = kAryTreeChild c x →
      ∃ y : kAryTreeV k m, b = kAryTreeChild c y ∧
        ∃ q' : (kAryTree k m).Walk x y,
          q'.support.map (kAryTreeChild c) = q.support ∧ q'.length = q.length := by
  induction q with
  | nil => intro x ha; exact ⟨x, ha, .nil, by simp [ha], rfl⟩
  | @cons u v w huv rest ih =>
    intro x hu; subst hu
    have hno_rest := fun h ↦ hno (List.mem_cons_of_mem _ h)
    rcases kAryTreeV.eq_root_or_exists_child v with rfl | ⟨c', x', rfl⟩
    · exact (hno_rest (Walk.start_mem_support _)).elim
    · rw [kAryTree_adj_child_child] at huv; rcases huv with ⟨rfl, hx⟩
      obtain ⟨y, hy, q', hsupp, hlen⟩ := ih hno_rest x' rfl
      exact ⟨y, hy, .cons hx q', by simp [hsupp], by simp [hlen]⟩

private lemma kAryTree_path_avoid_root_length_le {k n m : ℕ} (hnm : n = m + 1)
    {x y : kAryTreeV k n} (q : (kAryTree k n).Walk x y) (hq : q.IsPath)
    (hno : kAryTreeRoot k n ∉ q.support) : q.length ≤ 2 * m := by
  subst hnm; cases q with
  | nil => simp
  | @cons _ v _ hav rest =>
    rcases kAryTreeV.eq_root_or_exists_child x with rfl | ⟨c, x', rfl⟩
    · exact (hno (Walk.start_mem_support _)).elim
    · obtain ⟨y', rfl, q', hsupp, hlen⟩ :=
        kAryTree_walk_avoid_root_proj c (Walk.cons hav rest) hno x' rfl
      have hq' : q'.IsPath :=
        (Walk.isPath_def q').mpr (List.Nodup.of_map (kAryTreeChild c) (hsupp ▸ hq.support_nodup))
      have hdist := isTree_dist_eq_path_length (isTree_kAryTree k m) hq'
      have hed := (kAryTree k m).connected_iff_ediam_ne_top.mp (isTree_kAryTree k m).connected
      have hle := (kAryTree k m).dist_le_diam (u := x') (v := y') hed
      have hkd := diam_kAryTree_le k m; omega

private lemma kAryTree_path_from_child_of_root_length_le {k n m : ℕ} (hnm : n = m + 1)
    {v y : kAryTreeV k n} (hroot : (kAryTree k n).Adj (kAryTreeRoot k n) v)
    (q : (kAryTree k n).Walk v y) (hq : q.IsPath)
    (hno : kAryTreeRoot k n ∉ q.support) : q.length ≤ m := by
  subst hnm; obtain ⟨c, rfl⟩ := kAryTree_adj_root_elim hroot
  obtain ⟨y', rfl, q', hsupp, hlen⟩ := kAryTree_walk_avoid_root_proj c q hno _ rfl
  have hq' : q'.IsPath :=
    (Walk.isPath_def q').mpr (List.Nodup.of_map (kAryTreeChild c) (hsupp ▸ hq.support_nodup))
  rw [← hlen, ← isTree_dist_eq_path_length (isTree_kAryTree k m) hq']
  exact dist_kAryTreeRoot_le k m y'

private lemma red_walk_in_branch_none_proj {t d a r : ℕ} {U U' : Type*} [Fintype U]
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {u₀ : Fin t}
    {p₁ p₂ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk p₁ p₂)
    (hall : ∀ w ∈ q.support, evenComp w = u₀ ∧ evenBranch w = none) :
    ∀ x : kAryTreeV (d * Fintype.card U) (r - 1), p₁ = .inl (u₀, x) →
      ∃ y : kAryTreeV (d * Fintype.card U) (r - 1), p₂ = .inl (u₀, y) ∧
        ∃ q' : (kAryTree (d * Fintype.card U) (r - 1)).Walk x y,
          q'.support.map (fun z ↦ (.inl (u₀, z) : EvenV t (d * Fintype.card U) a r U')) =
            q.support ∧ q'.length = q.length := by
  induction q with
  | nil => intro x hp₁; exact ⟨x, hp₁, .nil, by simp [hp₁], rfl⟩
  | @cons p v w hpv rest ih =>
    intro x hp; subst hp
    have hv_in := hall v (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    rcases v with ⟨u', x'⟩ | ⟨_, _, _⟩
    · obtain rfl : u' = u₀ := hv_in.1; rw [evenPhi_red_adj_iff] at hpv
      obtain ⟨y, hy, q', hsupp, hlen⟩ :=
        ih (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) x' rfl
      exact ⟨y, hy, .cons hpv.2 q', by simp [hsupp], by simp [hlen]⟩
    · simp [evenBranch] at hv_in

private lemma red_walk_in_branch_none_le {t d a r : ℕ} {U U' : Type*} [Fintype U]
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} (hr : 2 ≤ r) {u₀ : Fin t}
    {p₁ p₂ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk p₁ p₂) (hq : q.IsPath)
    (hno : evenRoot t (d * Fintype.card U) a r U' u₀ ∉ q.support)
    (hc : evenComp p₁ = u₀) (hb : evenBranch p₁ = none) : q.length ≤ 2 * (r - 2) := by
  have hsupp := walk_red_avoid_root_const q hno hc
  rcases p₁ with ⟨u₁, x₁⟩ | ⟨_, _, _⟩
  · obtain rfl : u₁ = u₀ := hc
    obtain ⟨y, -, q', hsupp_map, hlen⟩ := red_walk_in_branch_none_proj q
      (fun w hw ↦ ⟨(hsupp w hw).1, (hsupp w hw).2.1.trans hb⟩) x₁ rfl
    have hq' : q'.IsPath :=
      (Walk.isPath_def q').mpr (List.Nodup.of_map _ (hsupp_map ▸ hq.support_nodup))
    have hno' : kAryTreeRoot (d * Fintype.card U) (r - 1) ∉ q'.support :=
      fun hmem ↦ hno (hsupp_map ▸ List.mem_map.mpr ⟨_, hmem, rfl⟩)
    rw [← hlen]; exact kAryTree_path_avoid_root_length_le (by omega) q' hq' hno'
  · simp [evenBranch] at hb

private lemma red_walk_inr_proj {t d a r : ℕ} {U U' : Type*} [Fintype U]
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} {u₀ : Fin t} {j : Fin a}
    {p₁ p₂ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk p₁ p₂)
    (hno_other : evenOtherRoot t (d * Fintype.card U) a r U' u₀ j ∉ q.support) :
    ∀ z : kAryTreeV (d * Fintype.card U) (r - 2), p₁ = .inr (u₀, j, .inr z) →
      ∃ z' : kAryTreeV (d * Fintype.card U) (r - 2), p₂ = .inr (u₀, j, .inr z') ∧
        ∃ q' : (kAryTree (d * Fintype.card U) (r - 2)).Walk z z',
          q'.support.map (fun y ↦ (.inr (u₀, j, .inr y) :
            EvenV t (d * Fintype.card U) a r U')) = q.support ∧ q'.length = q.length := by
  induction q with
  | nil => intro z hp₁; exact ⟨z, hp₁, .nil, by simp [hp₁], rfl⟩
  | @cons p v w hpv rest ih =>
    intro z hp; subst hp
    have hz_ne : z ≠ kAryTreeRoot (d * Fintype.card U) (r - 2) :=
      fun h ↦ hno_other (by rw [evenOtherRoot, ← h]; exact Walk.start_mem_support _)
    have hno_rest := fun h ↦ hno_other (List.mem_cons_of_mem _ h)
    rw [evenPhi_red_adj_iff] at hpv
    rcases v with ⟨_, _⟩ | ⟨u', j', w' | z'⟩
    · cases hpv
    · exact (hz_ne hpv.2.2).elim
    · rcases hpv with ⟨rfl, rfl, hz⟩
      obtain ⟨y', hy', q', hsupp, hlen⟩ := ih hno_rest z' rfl
      exact ⟨y', hy', .cons hz q', by simp [hsupp], by simp [hlen]⟩

private lemma red_walk_from_otherRoot_le {t d a r : ℕ} {U U' : Type*} [Fintype U]
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} (hr : 3 ≤ r) {u₀ : Fin t} {j : Fin a}
    {a₀ b₀ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk a₀ b₀) (hq : q.IsPath)
    (ha₀ : a₀ = evenOtherRoot t (d * Fintype.card U) a r U' u₀ j)
    (hno : evenRoot t (d * Fintype.card U) a r U' u₀ ∉ q.support) : q.length ≤ r - 2 := by
  subst ha₀; cases q with
  | nil => simp
  | @cons _ v _ h01 rest =>
    have hno_other := (Walk.cons_isPath_iff _ _).mp hq |>.2
    have hno_rest := fun h ↦ hno (List.mem_cons_of_mem _ h)
    rw [evenPhi_red_adj_iff] at h01
    rcases v with ⟨_, _⟩ | ⟨u', j', w' | z'⟩
    · cases h01
    · rcases h01 with ⟨rfl, rfl, -⟩; cases rest with
      | nil => simp; omega
      | @cons _ y _ h12 rest2 =>
        exfalso; rw [evenPhi_red_adj_iff] at h12
        rcases y with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩
        · rcases h12 with ⟨rfl, rfl⟩
          exact hno_rest (List.mem_cons_of_mem _
            (by rw [evenRoot]; exact Walk.start_mem_support _))
        · cases h12
        · rcases h12 with ⟨rfl, rfl, rfl⟩
          exact hno_other (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    · rcases h01 with ⟨rfl, rfl, hz'⟩
      obtain ⟨z'', -, q', hsupp, hlen⟩ := red_walk_inr_proj rest hno_other z' rfl
      let qFull : (kAryTree (d * Fintype.card U) (r - 2)).Walk
          (kAryTreeRoot (d * Fintype.card U) (r - 2)) z'' := .cons hz' q'
      have hsuppFull : qFull.support.map (fun y ↦
          (.inr (u₀, j, .inr y) : EvenV t (d * Fintype.card U) a r U')) =
          (Walk.cons h01 rest).support := by simp [qFull, hsupp]; rfl
      have hqFull : qFull.IsPath :=
        (Walk.isPath_def qFull).mpr (List.Nodup.of_map _ (hsuppFull ▸ hq.support_nodup))
      have hdist := isTree_dist_eq_path_length (isTree_kAryTree _ (r - 2)) hqFull
      have hle := dist_kAryTreeRoot_le (d * Fintype.card U) (r - 2) z''
      have hqlen : qFull.length = q'.length + 1 := rfl
      rw [Walk.length_cons] at *; omega

private lemma red_walk_in_branch_some_le {t d a r : ℕ} {U U' : Type*} [Fintype U]
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} (hr : 3 ≤ r) {u₀ : Fin t} {j : Fin a}
    {p₁ p₂ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk p₁ p₂) (hq : q.IsPath)
    (hno : evenRoot t (d * Fintype.card U) a r U' u₀ ∉ q.support)
    (hc : evenComp p₁ = u₀) (hb : evenBranch p₁ = some j) : q.length ≤ 2 * (r - 2) := by
  classical
  let m₀ := evenOtherRoot t (d * Fintype.card U) a r U' u₀ j
  by_cases hm₀ : m₀ ∈ q.support
  · let q₁ := (q.takeUntil m₀ hm₀).reverse; let q₂ := q.dropUntil m₀ hm₀
    have hsupp₁ : evenRoot t (d * Fintype.card U) a r U' u₀ ∉ q₁.support := fun hmem ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hmem
      exact hno (Walk.support_takeUntil_subset_support q hm₀ hmem)
    have hsupp₂ := fun hmem ↦ hno (Walk.support_dropUntil_subset_support q hm₀ hmem)
    have hle₁ := red_walk_from_otherRoot_le hr q₁ (hq.takeUntil hm₀).reverse rfl hsupp₁
    have hle₂ := red_walk_from_otherRoot_le hr q₂ (hq.dropUntil hm₀) rfl hsupp₂
    have hlen := congrArg Walk.length (Walk.take_spec q hm₀); rw [Walk.length_append] at hlen
    have hrev : q₁.length = (q.takeUntil m₀ hm₀).length := Walk.length_reverse _
    dsimp only [q₁, q₂] at hle₁ hle₂ hrev; omega
  · rcases p₁ with ⟨_, _⟩ | ⟨u₁, j₁, w₁ | z₁⟩
    · simp [evenBranch] at hb
    · obtain rfl : u₁ = u₀ := hc; obtain rfl : j₁ = j := Option.some.inj hb
      cases q with
      | nil => simp
      | @cons _ v _ h01 rest =>
        exfalso; rw [evenPhi_red_adj_iff] at h01
        rcases v with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | z₂⟩
        · rcases h01 with ⟨rfl, rfl⟩
          exact hno (List.mem_cons_of_mem _ (by rw [evenRoot]; exact Walk.start_mem_support _))
        · cases h01
        · rcases h01 with ⟨rfl, rfl, rfl⟩
          exact hm₀ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    · obtain rfl : u₁ = u₀ := hc; obtain rfl : j₁ = j := Option.some.inj hb
      obtain ⟨z', -, q', hsupp_map, hlen⟩ := red_walk_inr_proj q hm₀ z₁ rfl
      have hq' : q'.IsPath :=
        (Walk.isPath_def q').mpr (List.Nodup.of_map _ (hsupp_map ▸ hq.support_nodup))
      have hdist := isTree_dist_eq_path_length (isTree_kAryTree _ (r - 2)) hq'
      have hed := (kAryTree (d * Fintype.card U) (r - 2)).connected_iff_ediam_ne_top.mp
        (isTree_kAryTree _ (r - 2)).connected
      have hle := (kAryTree (d * Fintype.card U) (r - 2)).dist_le_diam (u := z₁) (v := z') hed
      have hkd := diam_kAryTree_le (d * Fintype.card U) (r - 2); omega

private lemma red_walk_from_root {t d a r : ℕ} {U U' : Type*} [Fintype U]
    {Γ : SimpleGraph U} {Γ' : SimpleGraph U'} (hr : 2 ≤ r) {u₀ : Fin t}
    {a₀ b₀ : EvenV t (d * Fintype.card U) a r U'}
    (q : ((evenPhi t d Γ Γ' a r).labelGraph 0).Walk a₀ b₀) (hq : q.IsPath)
    (ha₀ : a₀ = evenRoot t (d * Fintype.card U) a r U' u₀) :
    (r ≤ q.length → ∃ j : Fin a,
      q.getVert 2 = evenOtherRoot t (d * Fintype.card U) a r U' u₀ j) ∧
    (3 ≤ r → q.length ≤ r) := by
  subst ha₀; cases q with
  | nil => exact ⟨fun h ↦ by simp at h; omega, fun _ ↦ by simp⟩
  | @cons _ v _ h01 rest =>
    have hrest_path := (Walk.cons_isPath_iff _ _).mp hq |>.1
    have hno_rest := (Walk.cons_isPath_iff _ _).mp hq |>.2
    rw [evenPhi_red_adj_iff] at h01
    rcases v with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | z₁⟩
    · rcases h01 with ⟨rfl, hv₁⟩
      have hsupp := walk_red_avoid_root_const rest hno_rest rfl
      obtain ⟨y', -, q', hsupp_map, hlen⟩ := red_walk_in_branch_none_proj rest
        (fun w hw ↦ ⟨(hsupp w hw).1, (hsupp w hw).2.1⟩) v₁ rfl
      have hq' : q'.IsPath :=
        (Walk.isPath_def q').mpr (List.Nodup.of_map _ (hsupp_map ▸ hrest_path.support_nodup))
      have hno' : kAryTreeRoot (d * Fintype.card U) (r - 1) ∉ q'.support :=
        fun hmem ↦ hno_rest (hsupp_map ▸ List.mem_map.mpr ⟨_, hmem, rfl⟩)
      have hle_rest : rest.length ≤ r - 2 := by
        rw [← hlen]; exact kAryTree_path_from_child_of_root_length_le (by omega) hv₁ q' hq' hno'
      exact ⟨fun hge ↦ by simp only [Walk.length_cons] at hge; omega,
        fun hr3 ↦ by simp only [Walk.length_cons]; omega⟩
    · rcases h01 with ⟨rfl, -⟩; cases rest with
      | nil => exact ⟨fun h ↦ by simp at h; omega, fun hr3 ↦ by simp; omega⟩
      | @cons _ y _ h12 tail =>
        have htail_path := (Walk.cons_isPath_iff _ _).mp hrest_path |>.1
        have hno_tail := fun h ↦ hno_rest (List.mem_cons_of_mem _ h)
        rw [evenPhi_red_adj_iff] at h12
        rcases y with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩
        · rcases h12 with ⟨rfl, rfl⟩
          exact (hno_rest (List.mem_cons_of_mem _
            (by rw [evenRoot]; exact Walk.start_mem_support _))).elim
        · cases h12
        · rcases h12 with ⟨rfl, rfl, rfl⟩
          refine ⟨fun _ ↦ ⟨j₁, by simp [evenOtherRoot]⟩, fun hr3 ↦ ?_⟩
          have hle_tail := red_walk_from_otherRoot_le hr3 tail htail_path rfl hno_tail
          simp only [Walk.length_cons]; omega
    · cases h01

private lemma evenPhi_red_free {W U U' : Type*} [Fintype W] [Fintype U]
    {T : SimpleGraph W} {Γ : SimpleGraph U} {Γ' : SimpleGraph U'}
    {t d a r : ℕ} (hr : 2 ≤ r) (hT : T.IsTree) [DecidableRel T.Adj]
    (hdiam : T.diam = 2 * r) {x : W} (L : Finset W)
    (hL_sub : ∀ z ∈ L, T.Adj x z ∧ OnLongestPath T z)
    (hL2 : 2 ≤ L.card) (hL_card : L.card = a + 1)
    (hon_iff : ∀ z : W, T.Adj x z →
      (OnLongestPath T z ↔ ∃ w ∈ T.bridgeReachSet z x, T.dist z w = r - 1))
    (hmid : ∀ (a₀ b₀ : W) (p : T.Walk a₀ b₀), p.IsPath → p.length = 2 * r → p.getVert r = x)
    (hdeg_r2 : r = 2 → 3 ≤ T.degree x) :
    ¬ (T ⊑ (evenPhi t d Γ Γ' a r).labelGraph 0) := by
  classical
  rintro ⟨f⟩
  let k := d * Fintype.card U; let u₀ := evenComp (f x)
  let r₀ := evenRoot t k a r U' u₀
  have hbr : ∀ {a₀ b₀ : W}, T.Adj a₀ b₀ → T.IsBridge s(a₀, b₀) :=
    fun h ↦ isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h
  have hsame : ∀ w : W, evenComp (f w) = u₀ := fun w ↦ by
    obtain ⟨p⟩ := hT.connected x w
    have hwalk : ∀ {a₀ b₀ : W} (q : T.Walk a₀ b₀), evenComp (f a₀) = evenComp (f b₀) := by
      intro a₀ b₀ q; induction q with
      | nil => rfl
      | @cons _ _ _ hab _ ih => exact (evenPhi_red_comp_eq (f.toHom.map_adj hab)).trans ih
    exact (hwalk p).symm
  by_cases hroot : f x = r₀
  · have hex_u : ∀ z : L, ∃ u : W, u ∈ T.bridgeReachSet z.1 x ∧
        ∃ j : Fin a, f u = evenOtherRoot t k a r U' u₀ j := fun z ↦ by
      obtain ⟨hxz, hon⟩ := hL_sub z.1 z.2; obtain ⟨w, hw_br, hzw⟩ := (hon_iff z.1 hxz).mp hon
      have hxw_dist : T.dist x w = r := by
        have hadd := (hbr hxz).dist_eq_add_one_add_of_adj hxz
          (T.self_mem_bridgeReachSet x z.1) hw_br
        rw [SimpleGraph.dist_self] at hadd; omega
      let p := hT.uniquePath x w; have hp := hT.uniquePath_isPath x w
      have hplen : p.length = r := (hT.uniquePath_length_eq_dist x w).trans hxw_dist
      have hp1 : p.getVert 1 = z.1 := by
        have hpos : 0 < p.length := by omega
        have hadj1 : T.Adj x (p.getVert 1) := by simpa [p] using p.adj_getVert_succ (i := 0) hpos
        have hw1 : w ∈ T.bridgeReachSet (p.getVert 1) x := by
          simpa [p] using (isTree_bridgeReachSet_endpoints_of_path hT hp hpos).2
        by_contra hne
        exact (Set.disjoint_left.mp
          (disjoint_bridgeReachSet_of_adj_ne hT hadj1 hxz hne) hw1 hw_br).elim
      have hzu : T.Adj z.1 (p.getVert 2) := by
        simpa [hp1, p] using p.adj_getVert_succ (i := 1) (by omega)
      have hdu : T.dist x (p.getVert 2) = 2 :=
        (isTree_dist_getVert_endpoints hT hp (k := 2) (hplen ▸ hr)).1
      have hu_mem : p.getVert 2 ∈ T.bridgeReachSet z.1 x := by
        by_contra hnot
        obtain ⟨_, hux⟩ := T.eq_of_mem_bridgeReachSet_of_notMem_of_adj
          (T.self_mem_bridgeReachSet z.1 x) hnot hzu
        rw [hux, SimpleGraph.dist_self] at hdu; omega
      let q := p.map f.toHom
      have hq : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_map]; exact hp.support_nodup.map f.injective
      obtain ⟨j, hj⟩ := (red_walk_from_root hr q hq hroot).1 (by simp [q, hplen])
      rw [Walk.getVert_map] at hj; exact ⟨p.getVert 2, hu_mem, j, hj⟩
    choose uOf hu_mem jOf hj_eq using hex_u
    have hlt : Fintype.card (Fin a) < Fintype.card L := by
      rw [Fintype.card_fin, Fintype.card_coe, hL_card]; omega
    obtain ⟨z₁, z₂, hne, heq_j⟩ := Fintype.exists_ne_map_eq_of_card_lt jOf hlt
    have hu_eq : uOf z₁ = uOf z₂ := f.injective ((hj_eq z₁).trans (heq_j ▸ (hj_eq z₂).symm))
    exact (Set.disjoint_left.mp (disjoint_bridgeReachSet_of_adj_ne hT (hL_sub z₁.1 z₁.2).1
      (hL_sub z₂.1 z₂.2).1 (Subtype.coe_ne_coe.mpr hne)) (hu_mem z₁) (hu_eq ▸ hu_mem z₂)).elim
  · by_cases hr2 : r = 2
    · have hdeg3 : 3 ≤ T.degree x := hdeg_r2 hr2
      obtain ⟨z₁, hz₁L, z₂, hz₂L, hz₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      subst hr2
      have hinj : Function.Injective (f : W → EvenV t k a 2 U') := f.injective
      rcases hfx : f x with ⟨u₁, v₁⟩ | ⟨u₁, j₁, w₁ | y₁⟩
      · obtain rfl : u₁ = u₀ := (congrArg evenComp hfx).symm.trans (hsame x)
        have hv₁_ne : v₁ ≠ kAryTreeRoot k (2 - 1) :=
          fun h ↦ hroot (by simp [r₀, hfx, evenRoot, h])
        obtain ⟨c, y₀, hy₀⟩ := (kAryTreeV.eq_root_or_exists_child v₁).resolve_left hv₁_ne
        rw [hy₀] at hfx
        have himg_sub : (T.neighborFinset x).image f ⊆ {evenRoot t k a 2 U' u₀} := by
          intro q hq; obtain ⟨nb, hnb, rfl⟩ := Finset.mem_image.mp hq; rw [Finset.mem_singleton]
          have hadj : ((evenPhi t d Γ Γ' a 2).labelGraph 0).Adj (f x) (f nb) :=
            f.toHom.map_adj ((T.mem_neighborFinset x nb).mp hnb)
          rw [hfx, evenPhi_red_adj_iff] at hadj
          rcases hfn : f nb with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;> rw [hfn] at hadj
          · rcases hadj with ⟨rfl, hv⟩
            rcases kAryTreeV.eq_root_or_exists_child v₂ with rfl | ⟨c', y', rfl⟩
            · rfl
            · rw [kAryTree_adj_child_child] at hv
              obtain rfl := kAryTreeV.eq_root_of_zero y₀
              obtain rfl := kAryTreeV.eq_root_of_zero y'
              exact ((kAryTree _ 0).loopless.irrefl _ hv.2).elim
          · exact (kAryTreeChild_ne_root c y₀ hadj.2).elim
          · cases hadj
        have hle := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_singleton,
          T.card_neighborFinset_eq_degree] at hle; omega
      · obtain rfl : u₁ = u₀ := (congrArg evenComp hfx).symm.trans (hsame x)
        have himg_sub : (T.neighborFinset x).image f ⊆
            {evenRoot t k a 2 U' u₀, evenOtherRoot t k a 2 U' u₀ j₁} := by
          intro q hq; obtain ⟨nb, hnb, rfl⟩ := Finset.mem_image.mp hq
          have hadj : ((evenPhi t d Γ Γ' a 2).labelGraph 0).Adj (f x) (f nb) :=
            f.toHom.map_adj ((T.mem_neighborFinset x nb).mp hnb)
          rw [hfx, evenPhi_red_adj_iff] at hadj
          rcases hfn : f nb with ⟨u₂, v₂⟩ | ⟨u₂, j₂, w₂ | y₂⟩ <;> rw [hfn] at hadj
          · rcases hadj with ⟨rfl, rfl⟩; exact Finset.mem_insert_self _ _
          · cases hadj
          · rcases hadj with ⟨rfl, rfl, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
        have hle := Finset.card_le_card himg_sub
        have hcard2 : ({evenRoot t k a 2 U' u₀,
            evenOtherRoot t k a 2 U' u₀ j₁} : Finset _).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        rw [Finset.card_image_of_injective _ hinj,
          T.card_neighborFinset_eq_degree] at hle; omega
      · obtain rfl : y₁ = kAryTreeRoot k (2 - 2) :=
          kAryTreeV.eq_root_of_zero (y₁ : kAryTreeV (d * Fintype.card U) 0)
        have hfx_other : f x = evenOtherRoot t k a 2 U' u₁ j₁ := hfx
        have hex_nb : ∀ z ∈ L, ∃ w : W, w ∈ T.bridgeReachSet z x ∧ T.Adj z w ∧ w ≠ x := by
          intro z hz; obtain ⟨hxz, hon⟩ := hL_sub z hz
          obtain ⟨w, hw_br, hzw⟩ := (hon_iff z hxz).mp hon
          exact ⟨w, hw_br, dist_eq_one_iff_adj.mp (by omega),
            fun h ↦ (hbr hxz).notMem_bridgeReachSet_swap (h ▸ hw_br)⟩
        obtain ⟨w₁', hw₁_br, hzw₁, hw₁x⟩ := hex_nb z₁ hz₁L
        obtain ⟨w₂', hw₂_br, hzw₂, hw₂x⟩ := hex_nb z₂ hz₂L
        have hw_ne : w₁' ≠ w₂' := fun h ↦ Set.disjoint_left.mp
          (disjoint_bridgeReachSet_of_adj_ne hT (hL_sub z₁ hz₁L).1
            (hL_sub z₂ hz₂L).1 hz₁₂) hw₁_br (h ▸ hw₂_br)
        have hfw_eq : ∀ {z w : W}, T.Adj x z → T.Adj z w → w ≠ x →
            f w = evenRoot t k a 2 U' u₁ := fun {z w} hxz hzw hwx ↦ by
          have hadj1 : ((evenPhi t d Γ Γ' a 2).labelGraph 0).Adj (f x) (f z) :=
            f.toHom.map_adj hxz
          rw [hfx, evenPhi_red_adj_iff] at hadj1
          rcases hfz : f z with ⟨u₂, v₂⟩ | ⟨u₂, j₂, vz | y₂⟩ <;> rw [hfz] at hadj1
          · cases hadj1
          · rcases hadj1 with ⟨rfl, rfl, -⟩
            have hadj2 : ((evenPhi t d Γ Γ' a 2).labelGraph 0).Adj (f z) (f w) :=
              f.toHom.map_adj hzw
            rw [hfz, evenPhi_red_adj_iff] at hadj2
            rcases hfw : f w with ⟨u₃, v₃⟩ | ⟨u₃, j₃, vw | y₃⟩ <;> rw [hfw] at hadj2
            · rcases hadj2 with ⟨rfl, rfl⟩; rfl
            · cases hadj2
            · rcases hadj2 with ⟨rfl, rfl, rfl⟩
              exact (hwx (f.injective (hfw.trans hfx_other.symm))).elim
          · exact ((kAryTree k 0).loopless.irrefl _ hadj1.2.2).elim
        exact hw_ne (f.injective ((hfw_eq (hL_sub z₁ hz₁L).1 hzw₁ hw₁x).trans
          (hfw_eq (hL_sub z₂ hz₂L).1 hzw₂ hw₂x).symm))
    · have hr3 : 3 ≤ r := by omega
      have := hT.connected.nonempty; obtain ⟨a₀, b₀, hab₀⟩ := T.exists_dist_eq_diam
      let p₀ := hT.uniquePath a₀ b₀; have hp₀ := hT.uniquePath_isPath a₀ b₀
      have hp₀len : p₀.length = 2 * r :=
        (hT.uniquePath_length_eq_dist a₀ b₀).trans (hab₀.trans hdiam)
      let q := p₀.map f.toHom
      have hq : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_map]; exact hp₀.support_nodup.map f.injective
      have hqlen : q.length = 2 * r := by simp [q, hp₀len]
      have hqx : q.getVert r = f x := by simp [q, hmid a₀ b₀ p₀ hp₀ hp₀len]
      by_cases hm : r₀ ∈ q.support
      · let q₁ := (q.takeUntil r₀ hm).reverse
        let q₂ := q.dropUntil r₀ hm
        have hle₁ := (red_walk_from_root hr q₁ (hq.takeUntil hm).reverse rfl).2 hr3
        have hle₂ := (red_walk_from_root hr q₂ (hq.dropUntil hm) rfl).2 hr3
        have hspec := Walk.take_spec q hm
        have hlen := congrArg Walk.length hspec; rw [Walk.length_append] at hlen
        have hrev : q₁.length = (q.takeUntil r₀ hm).length := Walk.length_reverse _
        dsimp only [q₁, q₂] at hle₁ hle₂ hrev
        have hlen1 : (q.takeUntil r₀ hm).length = r := by omega
        have hmid_eq : q.getVert r = r₀ := by
          rw [← hspec, Walk.getVert_append]; simp [hlen1]
        exact hroot (hqx.symm.trans hmid_eq)
      · have hle : q.length ≤ 2 * (r - 2) := by
          cases hbr : evenBranch (f a₀) with
          | none => exact red_walk_in_branch_none_le hr q hq hm (hsame a₀) hbr
          | some j => exact red_walk_in_branch_some_le hr3 q hq hm (hsame a₀) hbr
        omega

private lemma evenGraph_not_isEdgeRamsey₂ {W U U' : Type*} [Fintype W] [Fintype U]
    {T : SimpleGraph W} {Γ : SimpleGraph U} {Γ' : SimpleGraph U'}
    {t d a r : ℕ} (ht : 3 ≤ t) (hr : 2 ≤ r) (hT : T.IsTree) [DecidableRel T.Adj]
    (hdiam : T.diam = 2 * r) {x : W} (L : Finset W)
    (hL_sub : ∀ z ∈ L, T.Adj x z ∧ OnLongestPath T z)
    (hL2 : 2 ≤ L.card) (hL_card : L.card = a + 1)
    (hon_iff : ∀ z : W, T.Adj x z →
      (OnLongestPath T z ↔ ∃ w ∈ T.bridgeReachSet z x, T.dist z w = r - 1))
    (hmid : ∀ (a₀ b₀ : W) (p : T.Walk a₀ b₀), p.IsPath → p.length = 2 * r → p.getVert r = x)
    (hdeg_r2 : r = 2 → 3 ≤ T.degree x) (hΓ : Γ.CliqueFree t) (hΓ' : Γ'.CliqueFree t) :
    ¬ (evenGraph t d Γ Γ' a r).IsEdgeRamsey₂ T (cliqueAttachedCliques t 1 2) := by
  rw [isEdgeRamsey₂_iff, not_forall]
  exact ⟨evenPhi t d Γ Γ' a r, not_or.mpr
    ⟨evenPhi_red_free hr hT hdiam L hL_sub hL2 hL_card hon_iff hmid hdeg_r2,
     evenPhi_blue_free (by omega) hΓ hΓ'⟩⟩

/-- Distinguishing graph for any finite tree `T ∈ \mathcal{T}'` of even diameter at least `4`
and any `t ≥ 3`. -/
lemma exists_distinguishing_of_even_diam {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT' : InClassT' T) {t : ℕ} (ht : 3 ≤ t)
    (hdiam_ge : 3 ≤ T.diam) (hdiam_even : Even T.diam) :
    ∃ (V : Type) (_ : Finite V) (F : SimpleGraph V),
      F.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) ∧
      ¬ F.IsEdgeRamsey₂ T (cliqueAttachedCliques t 1 2) := by
  classical
  have hT := (inClassT'_def T).mp hT' |>.2.1
  have := hT.connected.nonempty; have := Fintype.ofFinite W
  have hnot_odd : ¬ Odd T.diam := Nat.not_odd_iff_even.mpr hdiam_even
  obtain ⟨r, hr_eq⟩ := hdiam_even
  have ⟨hdiam, hr⟩ : T.diam = 2 * r ∧ 2 ≤ r := ⟨by omega, by omega⟩
  let d := Finset.univ.sup (fun w : W ↦ T.degree w)
  have hdeg : ∀ w : W, T.degree w ≤ d :=
    fun w ↦ Finset.le_sup (f := fun w : W ↦ T.degree w) (Finset.mem_univ w)
  obtain ⟨x, hcenter, hdist_le, hon_iff, hmid, htwo⟩ :=
    even_diam_tree_structure hT (by omega : 1 ≤ r) hdiam
  have hx_cent : x ∈ T.center := hcenter ▸ Set.mem_singleton x
  have hclass := ((inClassT'_def T).mp hT').2.2.resolve_left hnot_odd
  have hdeg_at_most_one := hclass.2.1 x hx_cent
  have hdeg_r2 : r = 2 → 3 ≤ T.degree x := fun hr2 ↦ by
    have hnc := hclass.2.2 (by omega) x hx_cent
    rwa [← T.coe_neighborFinset, Set.ncard_coe_finset, T.card_neighborFinset_eq_degree] at hnc
  let L : Finset W := Finset.univ.filter (fun z ↦ T.Adj x z ∧ OnLongestPath T z)
  have hL_set : (L : Set W) = {z : W | T.Adj x z ∧ OnLongestPath T z} := by ext z; simp [L]
  have hL2 : 2 ≤ L.card := by rw [← Set.ncard_coe_finset, hL_set]; exact htwo
  obtain ⟨y, hyL, hy_max⟩ :=
    L.exists_max_image (fun z ↦ T.degree z) (Finset.card_pos.mp (by omega))
  have hL_sub : ∀ z ∈ L, T.Adj x z ∧ OnLongestPath T z := fun z hz ↦ (Finset.mem_filter.mp hz).2
  let A := L.erase y; let a := A.card
  have hL_card : L.card = a + 1 := (Finset.card_erase_add_one hyL).symm
  have hA_sub : ∀ z ∈ A, T.Adj x z ∧ OnLongestPath T z ∧ z ≠ y ∧ T.degree z ≤ 2 := by
    intro z hz; obtain ⟨hzy, hzL⟩ := Finset.mem_erase.mp hz; obtain ⟨hxz, hon_z⟩ := hL_sub z hzL
    refine ⟨hxz, hon_z, hzy, ?_⟩
    by_contra! hdeg_z; have hdeg_y : 3 ≤ T.degree y := le_trans hdeg_z (hy_max z hzL)
    have hnc_deg : ∀ w : W, (T.neighborSet w).ncard = T.degree w := fun w ↦ by
      rw [← T.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, T.coe_neighborFinset]
    have hsub : ({y, z} : Set W) ⊆
        {w : W | T.Adj x w ∧ 3 ≤ (T.neighborSet w).ncard ∧ OnLongestPath T w} := by
      rintro w (rfl | rfl)
      · exact ⟨(hL_sub _ hyL).1, by rw [hnc_deg]; omega, (hL_sub _ hyL).2⟩
      · exact ⟨hxz, by rw [hnc_deg]; omega, hon_z⟩
    have hnc2 := (Set.ncard_pair hzy.symm).symm.trans_le (Set.ncard_le_ncard hsub)
    omega
  have h_other : ∀ z : W, T.Adj x z → OnLongestPath T z → z = y ∨ z ∈ A := fun z hxz hon ↦
    if hzy : z = y then Or.inl hzy
    else Or.inr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hon⟩⟩)
  have hT_free : T.CliqueFree t := (cliqueFree_three_of_isAcyclic hT.isAcyclic).mono ht
  have hKt1_free : (⊤ : SimpleGraph (Fin (t - 1))).CliqueFree t :=
    cliqueFree_of_card_lt (by simp; omega)
  obtain ⟨U, _, Γ, hΓ_free, hΓ_ram⟩ := nr_cliqueFree hT_free hKt1_free
  obtain ⟨VJ, _, J, hJ_free, hJ_ram⟩ := folkman_vertex_ramsey_cliqueFree ht
  obtain ⟨U', _, Γ', hΓ'_free, hΓ'_ram⟩ := nr_cliqueFree hT_free hJ_free
  exact ⟨EvenV t (d * Fintype.card U) a r U', inferInstance, evenGraph t d Γ Γ' a r,
    evenGraph_isEdgeRamsey₂ ht hr hT hdeg (hL_sub y hyL).1 hdist_le hon_iff A hA_sub rfl h_other
      hΓ_ram hΓ'_ram hJ_ram,
    evenGraph_not_isEdgeRamsey₂ ht hr hT hdiam L hL_sub hL2 hL_card hon_iff hmid hdeg_r2
      hΓ_free hΓ'_free⟩

end EvenDiameterFree

/-! ### 4. Source Erratum Disproof, Non-Vacuity, and Main Tree Theorems -/

section MainTheorems

private lemma starGraph_three_diam : (starGraph (0 : Fin 3)).diam = 2 := by
  let T := starGraph (0 : Fin 3); have hT : T.IsTree := isTree_starGraph 0
  have h01 : T.Adj 0 1 := starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩
  have h02 : T.Adj 0 2 := starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩
  have hdist0 : ∀ w : Fin 3, T.dist 0 w ≤ 1 := fun w ↦ by
    fin_cases w
    · change T.dist 0 0 ≤ 1; rw [SimpleGraph.dist_self]; omega
    · exact dist_le (Walk.cons h01 .nil)
    · exact dist_le (Walk.cons h02 .nil)
  have hdist2 : ∀ u v : Fin 3, T.dist u v ≤ 2 := fun u v ↦ by
    have htri := hT.connected.dist_triangle (u := u) (v := 0) (w := v)
    rw [SimpleGraph.dist_comm (u := u) (v := 0)] at htri
    have := hdist0 u; have := hdist0 v; omega
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have hdiam_le : T.diam ≤ 2 := ENat.toNat_le_of_le_natCast (by
    simpa using ediam_le_iff.mpr fun u v ↦ by
      rw [← (hT.connected u v).coe_dist_eq_edist]; exact_mod_cast hdist2 u v)
  let p : T.Walk 1 2 := .cons h01.symm (.cons h02 .nil)
  have h12 : T.dist 1 2 = 2 :=
    isTree_dist_eq_path_length hT ((Walk.isPath_def p).mpr (by simp [p]))
  have h2_le := T.dist_le_diam (u := 1) (v := 2) hed
  dsimp only [T] at h12 h2_le hdiam_le; omega

/-- Counterexample showing that omitting `3 ≤ T.diam` makes the literal statement for
`\mathcal{T}'` false: `T = K_{1, 2}` belongs to `\mathcal{T}'`, `H = K_3 · K_2` is connected and
not isomorphic to `K_3`, yet `(K_{1, 2}, K_3) ~ (K_{1, 2}, K_3 · K_2)`. -/
theorem thm_nonEquivalentTrees_counterexample :
    InClassT' (starGraph (0 : Fin 3)) ∧
      (cliqueAttachedCliques 3 1 2).Connected ∧
      IsEmpty (cliqueAttachedCliques 3 1 2 ≃g (⊤ : SimpleGraph (Fin 3))) ∧
      AreRamseyEquiv (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3))
        (starGraph (0 : Fin 3)) (cliqueAttachedCliques 3 1 2) := by
  let T := starGraph (0 : Fin 3); have hT : T.IsTree := isTree_starGraph 0
  have hdiam : T.diam = 2 := starGraph_three_diam
  have hT' : InClassT' T := by
    rw [inClassT'_def]
    refine ⟨inferInstance, hT, Or.inr ⟨⟨1, by omega⟩, fun x _ ↦ ?_, fun h4 ↦ by omega⟩⟩
    have hemp : {y : Fin 3 | T.Adj x y ∧ 3 ≤ (T.neighborSet y).ncard ∧ OnLongestPath T y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y ⟨_, h3, _⟩ ↦ by
        have hsub : T.neighborFinset y ⊆ (Finset.univ : Finset (Fin 3)).erase y := fun z hz ↦
          Finset.mem_erase.mpr ⟨((T.mem_neighborFinset y z).mp hz).ne.symm, Finset.mem_univ _⟩
        have hcard : (T.neighborFinset y).card ≤ 2 := (Finset.card_le_card hsub).trans
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
        rw [← T.coe_neighborFinset, Set.ncard_coe_finset] at h3; omega
    rw [hemp, Set.ncard_empty]; omega
  exact ⟨hT', connected_cliqueAttachedCliques (by omega) (by omega),
    cliqueAttachedCliques_isEmpty_iso_top (by omega) (by omega),
    thm_starClique (s := 2) (t := 3) le_rfl le_rfl⟩

/-- Formal refutation of the literal source statement without the diameter lower bound
`3 ≤ T.diam` and without `H ≄g K_t` (with `H ≄g K_t` included so the refutation does not depend
on omitting distinctness of `(T, H)` from `(T, K_t)`). -/
theorem thm_nonEquivalentTrees_literal_false :
    ¬ ∀ {t : ℕ} {W V : Type} [Finite W] [Finite V]
        {T : SimpleGraph W} {H : SimpleGraph V},
        3 ≤ t → H.Connected → InClassT' T → IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t))) →
        ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) T H := by
  intro h; obtain ⟨hT', hconn, hiso, heq⟩ := thm_nonEquivalentTrees_counterexample
  exact h (t := 3) (W := Fin 3) (V := Fin 3 ⊕ (Fin 1 × Fin 1)) (by omega) hconn hT' hiso heq

/-- Non-vacuity witness showing the repaired hypotheses (`t = 3`, `T = P_4` of diameter `3`,
`H = K_3 · K_2`) are jointly satisfiable on genuine finite graphs. -/
theorem thm_nonEquivalentTrees_nonvacuous :
    ∃ (t : ℕ) (W V : Type) (_ : Finite W) (_ : Finite V)
      (T : SimpleGraph W) (H : SimpleGraph V),
      3 ≤ t ∧ InClassT' T ∧ 3 ≤ T.diam ∧ H.Connected ∧
        IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t))) := by
  let T := pathGraph 4; have hT : T.IsTree := isTree_pathGraph.mpr (by decide)
  let p : T.Walk 0 3 := Walk.cons (v := 1) (pathGraph_adj.mpr (Or.inl rfl))
    (Walk.cons (v := 2) (pathGraph_adj.mpr (Or.inl rfl))
      (Walk.cons (v := 3) (pathGraph_adj.mpr (Or.inl rfl)) .nil))
  have h03 : T.dist 0 3 = 3 := isTree_dist_eq_path_length hT ((Walk.isPath_def p).mpr (by decide))
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have h3_le := T.dist_le_diam (u := 0) (v := 3) hed
  have hdist_le : ∀ u v : Fin 4, T.dist u v ≤ 3 := fun u v ↦ by
    let q := hT.uniquePath u v; have hq := hT.uniquePath_isPath u v
    have hcard := Finset.card_le_univ q.support.toFinset
    rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support,
      Fintype.card_fin] at hcard
    rw [← hT.uniquePath_length_eq_dist u v]; omega
  have hdiam_le : T.diam ≤ 3 := ENat.toNat_le_of_le_natCast (by
    simpa using ediam_le_iff.mpr fun u v ↦ by
      rw [← (hT.connected u v).coe_dist_eq_edist]; exact_mod_cast hdist_le u v)
  have hT' : InClassT' T := by
    rw [inClassT'_def]; exact ⟨inferInstance, hT, Or.inl ⟨1, by omega⟩⟩
  exact ⟨3, Fin 4, Fin 3 ⊕ (Fin 1 × Fin 1), inferInstance, inferInstance, T,
    cliqueAttachedCliques 3 1 2, le_rfl, hT', by omega,
    connected_cliqueAttachedCliques (by omega) (by omega),
    cliqueAttachedCliques_isEmpty_iso_top (by omega) (by omega)⟩

/-- For every `t ≥ 3`, every finite tree `T ∈ \mathcal{T}'` of diameter at least `3`, and every
connected finite graph `H` not isomorphic to `K_t`, the pairs `(T, K_t)` and `(T, H)` are not
Ramsey equivalent. -/
theorem thm_nonEquivalentTrees {t : ℕ} (ht : 3 ≤ t) {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {H : SimpleGraph V}
    (hT' : InClassT' T) (hdiam : 3 ≤ T.diam)
    (hH_conn : H.Connected) (hne : IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t)))) :
    ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) T H := by
  intro hEq; have hTree := ((inClassT'_def T).mp hT').2.1
  have hT_ne : T ≠ ⊥ := fun hbot ↦ by
    have : T.ediam ≤ 0 := ediam_le_iff.mpr fun u v ↦ by
      obtain ⟨p⟩ := hTree.connected u v
      cases p with
      | nil => simp
      | cons hadj _ => rw [hbot] at hadj; exact hadj.elim
    have hdiam0 : T.diam = 0 := Nat.le_zero.mp (ENat.toNat_le_of_le_natCast (by simpa using this))
    omega
  have hKt_ne : (⊤ : SimpleGraph (Fin t)) ≠ ⊥ := fun hbot ↦ by
    have hadj : (⊤ : SimpleGraph (Fin t)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      Fin.mk.inj_iff.ne.mpr (by omega)
    rw [hbot] at hadj; exact hadj
  have hω_T : T.cliqueNum ≤ 2 := cliqueNum_le_two_of_isAcyclic hTree.isAcyclic
  have hω_Kt : (⊤ : SimpleGraph (Fin t)).cliqueNum = t := by
    rw [SimpleGraph.cliqueNum_top, Nat.card_fin]
  have hω_eq := max_cliqueNum_eq_of_areRamseyEquiv hT_ne hKt_ne hEq
  rw [hω_Kt, max_eq_right (by omega : T.cliqueNum ≤ t)] at hω_eq
  have hω_H : H.cliqueNum = t := by
    rcases le_or_gt H.cliqueNum T.cliqueNum with hle | hlt
    · rw [max_eq_left hle] at hω_eq; omega
    · rw [max_eq_right hlt.le] at hω_eq; exact hω_eq.symm
  have hKtk2_H : cliqueAttachedCliques t 1 2 ⊑ H :=
    cliqueAttachedCliques_one_two_isContained_of_connected (by omega) hH_conn hω_H hne
  have hex : ∃ (VF : Type) (_ : Finite VF) (F : SimpleGraph VF),
      F.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) ∧
      ¬ F.IsEdgeRamsey₂ T (cliqueAttachedCliques t 1 2) := by
    rcases Nat.even_or_odd T.diam with heven | hodd
    · exact exists_distinguishing_of_even_diam hT' ht hdiam heven
    · obtain ⟨r, hr⟩ := hodd; exact exists_distinguishing_of_odd_diam hTree ht hr
  obtain ⟨VF, _, F, hF_TK, hF_not⟩ := hex
  exact hF_not (((hEq.isEdgeRamsey₂_iff F).mp hF_TK).mono_target (IsContained.refl _) hKtk2_H)

/-- For every `t ≥ 3`, every finite tree `T ∈ \mathcal{T}`, and every connected finite graph `H`
not isomorphic to `K_t`, the pairs `(T, K_t)` and `(T, H)` are not Ramsey equivalent. -/
theorem thm_diameterTrees {t : ℕ} (ht : 3 ≤ t) {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {H : SimpleGraph V}
    (hT : InClassT T) (hH_conn : H.Connected) (hne : IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t)))) :
    ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) T H :=
  let ⟨hT', hdiam⟩ := hT.inClassT'
  thm_nonEquivalentTrees ht hT' hdiam hH_conn hne

end MainTheorems

end Papers.arxiv_2206_03898

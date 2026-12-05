module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized Kneser graphs", arXiv:2203.14036 (v1), https://arxiv.org/abs/2203.14036.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vertex $p$-Separators, Treewidth Bounds, and Balanced Component Bipartitions

This module formalizes the theory of vertex $p$-separators of finite simple graphs, proves the
Robertson–Seymour $p$-separator existence theorem unconditionally under standard Lean axioms, and
establishes the balanced component-union bipartition principle used to bound generalized Kneser
separators:

1. **Vertex $p$-separators (`IsPSeparator`)**: definition via connected components of the
   complement induced subgraph `G.induce Xᶜ`, unfolding and `Finset` cardinality characterizations,
   monotonicity in $p$, spanning-subgraph antitonicity, and universal separation by `Set.univ`.
2. **Robertson–Seymour $p$-separator theorem**: every finite simple graph `G` and real parameter
   `p ≥ 2 / 3` admits a $p$-separator `X` of cardinality at most `G.treewidth + 1`, proved via
   chordal completion, $w$-uniform tree decompositions, subtree bag-union counting, and tree
   centroids, together with `Finset` and lower-bound contrapositive forms.
3. **Balanced component-union bipartitions**: for any $p$-separator `X` with `p ≥ 2 / 3`, the
   remaining vertex set `V \ X` partitions into two disjoint, edge-uncrossed unions of components
   `A` and `B` each having size between `(1 - p) * |V \ X|` and `p * |V \ X|`.
4. **Concrete separation and sharpness witnesses**: explicit positive and negative $p$-separator
   witnesses on `pathGraph 3` and sharpness of `G.treewidth + 1` on `completeGraph (Fin n)`.

## Main declarations

* `Papers.arxiv_2203_14036.IsPSeparator`,
  `Papers.arxiv_2203_14036.isPSeparator_iff_ncard_supp`,
  `Papers.arxiv_2203_14036.isPSeparator_iff_card_sdiff`,
  `Papers.arxiv_2203_14036.IsPSeparator.mono_p`,
  `Papers.arxiv_2203_14036.IsPSeparator.anti_graph`: vertex $p$-separators and basic properties.
* `Papers.arxiv_2203_14036.exists_isPSeparator_ncard_le_treewidth_add_one`,
  `Papers.arxiv_2203_14036.exists_finset_isPSeparator_card_le_treewidth_add_one`,
  `Papers.arxiv_2203_14036.le_treewidth_add_one_of_forall_isPSeparator`: Robertson–Seymour
  $p$-separator theorem.
* `Papers.arxiv_2203_14036.exists_set_biPartition_of_isPSeparator`,
  `Papers.arxiv_2203_14036.exists_biPartition_of_isPSeparator`,
  `Papers.arxiv_2203_14036.exists_finset_biPartition_of_isPSeparator`: balanced component-union
  bipartition of `V \ X`.
* `Papers.arxiv_2203_14036.isPSeparator_pathGraph_three_singleton_one`,
  `Papers.arxiv_2203_14036.not_isPSeparator_pathGraph_three_singleton_zero`,
  `Papers.arxiv_2203_14036.not_isPSeparator_completeGraph_fin_of_ncard_le`: concrete witnesses
  and sharpness of `G.treewidth + 1`.

## Source correspondence

Corresponds to `main.tex`:

* Section 2, p. 3 (definition of $p$-separator preceding Result 2.4) —
  `Papers.arxiv_2203_14036.IsPSeparator`, `Papers.arxiv_2203_14036.isPSeparator_def`,
  `Papers.arxiv_2203_14036.isPSeparator_iff`,
  `Papers.arxiv_2203_14036.isPSeparator_iff_ncard_supp`,
  `Papers.arxiv_2203_14036.isPSeparator_iff_card_sdiff`,
  `Papers.arxiv_2203_14036.isPSeparator_univ`,
  `Papers.arxiv_2203_14036.IsPSeparator.mono_p`,
  `Papers.arxiv_2203_14036.IsPSeparator.anti_graph`,
  `Papers.arxiv_2203_14036.isPSeparator_pathGraph_three_singleton_one`,
  `Papers.arxiv_2203_14036.not_isPSeparator_pathGraph_three_singleton_zero`.
* Result 2.4 —
  `Papers.arxiv_2203_14036.exists_isPSeparator_ncard_le_treewidth_add_one`,
  `Papers.arxiv_2203_14036.exists_finset_isPSeparator_card_le_treewidth_add_one`,
  `Papers.arxiv_2203_14036.le_treewidth_add_one_of_forall_isPSeparator`,
  `Papers.arxiv_2203_14036.not_isPSeparator_completeGraph_fin_of_ncard_le`.
* Proof of Lemma 2.7 (, component-union partition step) —
  `Papers.arxiv_2203_14036.exists_set_biPartition_of_isPSeparator`,
  `Papers.arxiv_2203_14036.exists_biPartition_of_isPSeparator`,
  `Papers.arxiv_2203_14036.exists_finset_biPartition_of_isPSeparator`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_14036

section DefsAndBasic

/-! ### Vertex $p$-separators and basic properties -/

/-- For a simple graph `G` and real parameter `p`, a vertex subset `X ⊆ V` is a *$p$-separator* of
`G` if every connected component of `G.induce Xᶜ` has at most `p * (Xᶜ).ncard` vertices. -/
def IsPSeparator {V : Type*} (G : SimpleGraph V) (p : ℝ) (X : Set V) : Prop :=
  ∀ C : (G.induce Xᶜ).ConnectedComponent,
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ p * ((Xᶜ : Set V).ncard : ℝ)

/-- Definitional expansion of `IsPSeparator`. -/
lemma isPSeparator_def {V : Type*} (G : SimpleGraph V) (p : ℝ) (X : Set V) :
    IsPSeparator G p X =
      ∀ C : (G.induce Xᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ p * ((Xᶜ : Set V).ncard : ℝ) := rfl

/-- Logical characterization of `IsPSeparator` via component images in `V`. -/
@[simp, grind =]
lemma isPSeparator_iff {V : Type*} {G : SimpleGraph V} {p : ℝ} {X : Set V} :
    IsPSeparator G p X ↔
      ∀ C : (G.induce Xᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ p * ((Xᶜ : Set V).ncard : ℝ) := Iff.rfl

/-- Characterization of `IsPSeparator` directly in terms of `C.supp.ncard`. -/
theorem isPSeparator_iff_ncard_supp {V : Type*} {G : SimpleGraph V} {p : ℝ} {X : Set V} :
    IsPSeparator G p X ↔
      ∀ C : (G.induce Xᶜ).ConnectedComponent,
        (C.supp.ncard : ℝ) ≤ p * ((Xᶜ : Set V).ncard : ℝ) := by
  simp only [isPSeparator_iff, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Characterization of `IsPSeparator` for a finite vertex set `X : Finset V` on a `Fintype` via
`(Finset.univ \ X).card`. -/
theorem isPSeparator_iff_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : ℝ} {X : Finset V} :
    IsPSeparator G p (X : Set V) ↔
      ∀ C : (G.induce (X : Set V)ᶜ).ConnectedComponent,
        (C.supp.ncard : ℝ) ≤ p * ((Finset.univ \ X).card : ℝ) := by
  have hcompl : ((X : Set V)ᶜ : Set V).ncard = (Finset.univ \ X).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff]
  rw [isPSeparator_iff_ncard_supp, hcompl]

/-- The entire vertex set `Set.univ` is vacuously a $p$-separator of `G` for every real `p`. -/
theorem isPSeparator_univ {V : Type*} (G : SimpleGraph V) (p : ℝ) :
    IsPSeparator G p Set.univ := by
  intro C
  obtain ⟨⟨v, hv⟩, -⟩ := C.nonempty_supp
  exact (hv (Set.mem_univ v)).elim

/-- Monotonicity of `IsPSeparator` in the balance parameter `p`. -/
theorem IsPSeparator.mono_p {V : Type*} {G : SimpleGraph V} {p q : ℝ} {X : Set V}
    (hX : IsPSeparator G p X) (hpq : p ≤ q) : IsPSeparator G q X := fun C ↦
  (hX C).trans (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _))

/-- Spanning-subgraph antitonicity of `IsPSeparator` on finite vertex types: if `G ≤ H`, every
$p$-separator of `H` is also a $p$-separator of `G`. -/
theorem IsPSeparator.anti_graph {V : Type*} [Finite V] {G H : SimpleGraph V} {p : ℝ} {X : Set V}
    (hle : G ≤ H) (hX : IsPSeparator H p X) : IsPSeparator G p X := by
  rw [isPSeparator_iff_ncard_supp] at hX ⊢
  intro C
  obtain ⟨u, hu⟩ := C.nonempty_supp
  have hCeq : (G.induce Xᶜ).connectedComponentMk u = C :=
    SimpleGraph.ConnectedComponent.eq_of_common_vertex
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem hu
  have hle_ind : G.induce Xᶜ ≤ H.induce Xᶜ := fun _ _ hadj ↦ hle hadj
  let C' : (H.induce Xᶜ).ConnectedComponent := (H.induce Xᶜ).connectedComponentMk u
  have hsub : C.supp ⊆ C'.supp :=
    hCeq ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_supp_subset_supp hle_ind C'
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hncard : C.supp.ncard ≤ C'.supp.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  exact (Nat.cast_le.mpr hncard).trans (hX C')

end DefsAndBasic

section TreewidthSeparator

/-! ### Robertson–Seymour $p$-separator theorem via $w$-uniform tree decompositions -/

private def attachLeafGraph {I : Type*} (T : SimpleGraph I) (t₀ : I) : SimpleGraph (Option I) where
  Adj
    | some x, some y => T.Adj x y
    | some x, none => x = t₀
    | none, some y => y = t₀
    | none, none => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

private lemma isTree_attachLeafGraph {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (t₀ : I) :
    (attachLeafGraph T t₀).IsTree := by
  classical
  refine ⟨?_, ?_⟩
  · have to_t₀ : ∀ a : Option I, (attachLeafGraph T t₀).Reachable (some t₀) a
      | none => SimpleGraph.Adj.reachable (rfl : (attachLeafGraph T t₀).Adj (some t₀) none)
      | some x => let ⟨p⟩ := hT.connected t₀ x; ⟨p.map { toFun := some, map_rel' := id }⟩
    exact (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b), ⟨none⟩⟩
  · intro a c hc
    by_cases hnone : none ∈ c.support
    · have hc' := hc.rotate hnone
      let cr := c.rotate none hnone
      have hadj1 := cr.adj_snd hc'.not_nil
      have hadj2 := cr.adj_penultimate hc'.not_nil
      have hsnd : cr.snd = some t₀ := by
        rcases hs : cr.snd with _ | y <;> rw [hs] at hadj1
        exacts [hadj1.elim, congrArg some hadj1]
      have hpen : cr.penultimate = some t₀ := by
        rcases hp : cr.penultimate with _ | x <;> rw [hp] at hadj2
        exacts [hadj2.elim, congrArg some hadj2]
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · let S : Set (Option I) := {z | z.isSome}
      have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
        cases z with | none => exact (hnone hz).elim | some _ => rfl
      let cS := c.induce S hsub
      have hcS : cS.IsCycle :=
        SimpleGraph.Walk.IsCycle.of_map ((SimpleGraph.Walk.map_induce c hsub).symm ▸ hc)
      let f : (attachLeafGraph T t₀).induce S →g T :=
        { toFun := fun z ↦ z.1.get z.2
          map_rel' := fun {z₁ z₂} hadj ↦ by
            rcases z₁ with ⟨_ | _, h₁⟩ <;> rcases z₂ with ⟨_ | _, h₂⟩ <;>
              cases h₁ <;> cases h₂
            exact hadj }
      have hfinj : Function.Injective f := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
        cases a₁ <;> cases a₂ <;> cases h₁ <;> cases h₂
        exact Subtype.ext (congrArg some heq)
      exact hT.isAcyclic (cS.map f) (hcS.map hfinj)

private lemma exists_uniform_treeDecomposition_of_isChordal (w : ℕ) :
    ∀ k : ℕ, ∀ {U : Type*} [Finite U] (H : SimpleGraph U),
      H.IsChordal → H.cliqueNum ≤ w + 1 → Nat.card U = w + k + 1 →
      ∃ (T : SimpleGraph (Fin (k + 1))) (B : Fin (k + 1) → Set U),
        H.IsTreeDecomposition T B ∧ (∀ t : Fin (k + 1), (B t).ncard = w + 1) ∧
          ∀ ⦃t₁ t₂ : Fin (k + 1)⦄, T.Adj t₁ t₂ → (B t₁ ∩ B t₂).ncard = w
  | 0, U, _, H, _, _, hcard =>
    ⟨⊥, fun _ ↦ Set.univ, H.isTreeDecomposition_trivial,
      fun _ ↦ by rw [Set.ncard_univ, hcard],
      fun _ _ hadj ↦ False.elim hadj⟩
  | k + 1, U, _, H, hH, hcl, hcard => by
    classical
    let instFinU : Fintype U := Fintype.ofFinite U
    have hneU : Nonempty U :=
      Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨v, hv⟩ := hH.exists_isSimplicial
    let S : Set U := {v}ᶜ
    have hcardS : Nat.card S = w + k + 1 := by
      have h1 : Fintype.card S = Fintype.card U - 1 := by
        simpa [S] using Fintype.card_compl_set ({v} : Set U)
      rw [Nat.card_eq_fintype_card] at hcard ⊢
      omega
    obtain ⟨T', B', hTD', hB'card, hB'inter⟩ :=
      exists_uniform_treeDecomposition_of_isChordal w k (H.induce S) (hH.induce S)
        ((H.cliqueNum_induce_le S).trans hcl) hcardS
    have hNS_cl : (H.induce S).IsClique {u : S | H.Adj v u.1} := fun a ha b hb hne ↦
      hv ha hb (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨t₀, ht₀⟩ := hTD'.exists_subset_bag_of_isClique (Set.toFinite _) hNS_cl
    have hN_le : (H.neighborSet v).ncard ≤ w := by
      let s : Finset U := (Set.toFinite (insert v (H.neighborSet v))).toFinset
      have hs_coe : (s : Set U) = insert v (H.neighborSet v) := Set.Finite.coe_toFinset _
      have hs_cl : H.IsClique (s : Set U) := by
        rw [hs_coe, SimpleGraph.isClique_insert]
        exact ⟨SimpleGraph.isSimplicial_iff.mp hv, fun _ hw _ ↦ hw⟩
      have hscard : s.card ≤ w + 1 := hs_cl.card_le_cliqueNum.trans hcl
      have hnc : (insert v (H.neighborSet v)).ncard ≤ w + 1 := by
        rwa [← hs_coe, Set.ncard_coe_finset]
      have hv_not_N : v ∉ H.neighborSet v := fun h ↦ H.loopless.irrefl v h
      rw [Set.ncard_insert_of_notMem hv_not_N (Set.toFinite _)] at hnc
      omega
    have hN_sub : H.neighborSet v ⊆ Subtype.val '' B' t₀ := fun x hx ↦
      ⟨⟨x, (H.ne_of_adj hx).symm⟩, ht₀ hx, rfl⟩
    have hBt₀_card : (Subtype.val '' B' t₀).ncard = w + 1 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, hB'card t₀]
    obtain ⟨Q, hNQ, hQB, hQcard⟩ :=
      Set.exists_subsuperset_card_eq hN_sub hN_le (by omega : w ≤ (Subtype.val '' B' t₀).ncard)
    have hv_not_Bt₀ : v ∉ Subtype.val '' B' t₀ := by
      rintro ⟨u, -, huv⟩
      exact u.2 huv
    have hv_not_Q : v ∉ Q := fun hvQ ↦ hv_not_Bt₀ (hQB hvQ)
    let T_opt : SimpleGraph (Option (Fin (k + 1))) := attachLeafGraph T' t₀
    let B_opt : Option (Fin (k + 1)) → Set U := fun
      | some t => Subtype.val '' B' t
      | none => insert v Q
    have hTD_opt : H.IsTreeDecomposition T_opt B_opt := by
      refine ⟨isTree_attachLeafGraph hTD'.isTree t₀, ?_, ?_, ?_⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact ⟨none, by simp [B_opt, hxv]⟩
        · obtain ⟨t, ht⟩ := hTD'.exists_mem_of_vertex ⟨x, hxv⟩
          exact ⟨some t, ⟨x, hxv⟩, ht, rfl⟩
      · intro x y hadj
        by_cases hxv : x = v
        · subst hxv
          exact ⟨none, Set.mem_insert _ _, Set.mem_insert_of_mem _ (hNQ hadj)⟩
        · by_cases hyv : y = v
          · subst hyv
            exact ⟨none, Set.mem_insert_of_mem _ (hNQ hadj.symm), Set.mem_insert _ _⟩
          · obtain ⟨t, htx, hty⟩ := hTD'.exists_bag_of_adj (u := ⟨x, hxv⟩) (v := ⟨y, hyv⟩) hadj
            exact ⟨some t, ⟨⟨x, hxv⟩, htx, rfl⟩, ⟨⟨y, hyv⟩, hty, rfl⟩⟩
      · intro x
        by_cases hxv : x = v
        · subst hxv
          have hset : {o : Option (Fin (k + 1)) | x ∈ B_opt o} = {none} := by
            ext (_ | t)
            · simp [B_opt]
            · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false, B_opt,
                Set.mem_image, not_exists, not_and]
              exact fun y _ hyx ↦ y.2 (Set.mem_singleton_iff.mpr hyx)
          rw [hset]
          exact SimpleGraph.Preconnected.of_subsingleton
        · have hmem_some (t : Fin (k + 1)) : x ∈ B_opt (some t) ↔ (⟨x, hxv⟩ : S) ∈ B' t := by
            simp only [B_opt, Set.mem_image]
            refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun h ↦ ⟨⟨x, hxv⟩, h, rfl⟩⟩
            have heq : y = ⟨x, hxv⟩ := Subtype.ext hyx
            exact heq ▸ hy
          have liftReach {t₁ t₂ : Fin (k + 1)} {hx₁ : x ∈ B_opt (some t₁)}
              {hx₂ : x ∈ B_opt (some t₂)} :
              (T_opt.induce {o | x ∈ B_opt o}).Reachable ⟨some t₁, hx₁⟩ ⟨some t₂, hx₂⟩ := by
            obtain ⟨p⟩ := hTD'.preconnected_fiber ⟨x, hxv⟩
              ⟨t₁, (hmem_some t₁).mp hx₁⟩ ⟨t₂, (hmem_some t₂).mp hx₂⟩
            let φ : T'.induce {t | (⟨x, hxv⟩ : S) ∈ B' t} →g T_opt.induce {o | x ∈ B_opt o} :=
              { toFun := fun z ↦ ⟨some z.1, (hmem_some z.1).mpr z.2⟩, map_rel' := fun h ↦ h }
            exact ⟨p.map φ⟩
          by_cases hxQ : x ∈ Q
          · have ht₀_mem : x ∈ B_opt (some t₀) := hQB hxQ
            have hnone_mem : x ∈ B_opt none := Set.mem_insert_of_mem _ hxQ
            have hadj_leaf : (T_opt.induce {o | x ∈ B_opt o}).Adj
                ⟨some t₀, ht₀_mem⟩ ⟨none, hnone_mem⟩ := rfl
            have to_t₀ : ∀ o : {o | x ∈ B_opt o},
                (T_opt.induce {o | x ∈ B_opt o}).Reachable ⟨some t₀, ht₀_mem⟩ o := by
              rintro ⟨_ | _, _⟩
              exacts [hadj_leaf.reachable, liftReach]
            exact fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b)
          · have hnone_not : x ∉ B_opt none := by
              simp only [B_opt, Set.mem_insert_iff, not_or]
              exact ⟨hxv, hxQ⟩
            rintro ⟨_ | _, ho₁⟩ ⟨_ | _, ho₂⟩
            exacts [(hnone_not ho₁).elim, (hnone_not ho₁).elim, (hnone_not ho₂).elim, liftReach]
    have hB_opt_card : ∀ o : Option (Fin (k + 1)), (B_opt o).ncard = w + 1
      | none => by
        change (insert v Q).ncard = w + 1
        rw [Set.ncard_insert_of_notMem hv_not_Q (Set.toFinite _), hQcard]
      | some t => by simp [B_opt, Set.ncard_image_of_injective _ Subtype.val_injective, hB'card t]
    have hinter_Q : Subtype.val '' B' t₀ ∩ insert v Q = Q := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      refine ⟨fun ⟨hzB, hzvQ⟩ ↦ hzvQ.resolve_left (fun hzv ↦ hv_not_Bt₀ (hzv ▸ hzB)),
        fun hzQ ↦ ⟨hQB hzQ, .inr hzQ⟩⟩
    have hB_opt_inter : ∀ ⦃o₁ o₂ : Option (Fin (k + 1))⦄,
        T_opt.Adj o₁ o₂ → (B_opt o₁ ∩ B_opt o₂).ncard = w
      | some t₁, some t₂, hadj => by
        change (Subtype.val '' B' t₁ ∩ Subtype.val '' B' t₂).ncard = w
        rw [← Set.image_inter Subtype.val_injective,
          Set.ncard_image_of_injective _ Subtype.val_injective]
        exact hB'inter hadj
      | some t₁, none, hadj => by
        change t₁ = t₀ at hadj
        subst hadj
        change (Subtype.val '' B' t₁ ∩ insert v Q).ncard = w
        rw [hinter_Q, hQcard]
      | none, some t₂, hadj => by
        change t₂ = t₀ at hadj
        subst hadj
        change (insert v Q ∩ Subtype.val '' B' t₂).ncard = w
        rw [Set.inter_comm, hinter_Q, hQcard]
      | none, none, hadj => False.elim hadj
    let e : Fin (k + 2) ≃ Option (Fin (k + 1)) := finSuccEquiv (k + 1)
    let iso : T_opt.comap e ≃g T_opt := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact ⟨T_opt.comap e, B_opt ∘ e, hTD_opt.comap_treeIso iso,
      fun t ↦ hB_opt_card (e t), fun _ _ hadj ↦ hB_opt_inter hadj⟩

private lemma ncard_biUnion_of_uniform_treeDecomposition {U : Type*} [Finite U] {H : SimpleGraph U}
    {m w : ℕ} {T : SimpleGraph (Fin m)} {B : Fin m → Set U}
    (hTD : H.IsTreeDecomposition T B) (hBcard : ∀ t : Fin m, (B t).ncard = w + 1)
    (hBinter : ∀ ⦃t₁ t₂ : Fin m⦄, T.Adj t₁ t₂ → (B t₁ ∩ B t₂).ncard = w) :
    ∀ (n : ℕ) (S : Set (Fin m)), S.ncard = n → (T.induce S).Connected →
      (⋃ s ∈ S, B s).ncard = w + n := by
  intro n
  induction n with
  | zero =>
    intro S hS0 hSconn
    obtain ⟨⟨t, ht⟩⟩ := hSconn.nonempty
    exact absurd ((Set.ncard_eq_zero (Set.toFinite S)).mp hS0)
      (Set.nonempty_iff_ne_empty.mp ⟨t, ht⟩)
  | succ k ih =>
    intro S hSk hSconn
    classical
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · obtain ⟨t₀, rfl⟩ := Set.ncard_eq_one.mp hSk
      simp [hBcard t₀]
    · let TS : SimpleGraph S := T.induce S
      have hTS_tree : TS.IsTree := ⟨hSconn, hTD.isTree.isAcyclic.induce S⟩
      have hNontriv : Nontrivial S := by
        obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
        obtain ⟨y, hy, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) x
        exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.coe_ne_coe.mp hyx.symm⟩⟩
      obtain ⟨ℓ, hdeg⟩ := hTS_tree.exists_vert_degree_one_of_nontrivial
      have hcompl_conn : (TS.induce ({ℓ}ᶜ : Set S)).Connected :=
        hSconn.induce_compl_singleton_of_degree_eq_one hdeg
      obtain ⟨p, hadj_ℓp, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      let l₀ : Fin m := ℓ.1
      let p₀ : Fin m := p.1
      have hl₀S : l₀ ∈ S := ℓ.2
      have hadj_lp : T.Adj l₀ p₀ := hadj_ℓp
      let S' : Set (Fin m) := S \ {l₀}
      have hS'_card : S'.ncard = k := by
        rw [Set.ncard_sdiff_singleton_of_mem hl₀S, hSk]
        omega
      have hpS' : p₀ ∈ S' :=
        ⟨p.2, fun hpeq ↦ TS.ne_of_adj hadj_ℓp (Subtype.ext hpeq).symm⟩
      have hS'_conn : (T.induce S').Connected := by
        refine (SimpleGraph.connected_iff _).mpr ⟨fun ⟨a, haS, haℓ⟩ ⟨b, hbS, hbℓ⟩ ↦ ?_,
          ⟨⟨p₀, hpS'⟩⟩⟩
        have ha' : (⟨a, haS⟩ : S) ∈ ({ℓ}ᶜ : Set S) := fun h ↦ haℓ (congrArg Subtype.val h)
        have hb' : (⟨b, hbS⟩ : S) ∈ ({ℓ}ᶜ : Set S) := fun h ↦ hbℓ (congrArg Subtype.val h)
        obtain ⟨q⟩ := hcompl_conn.preconnected ⟨⟨a, haS⟩, ha'⟩ ⟨⟨b, hbS⟩, hb'⟩
        let φ : TS.induce ({ℓ}ᶜ : Set S) →g T.induce S' :=
          { toFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
            map_rel' := fun h ↦ h }
        exact ⟨q.map φ⟩
      have hinter_eq : B l₀ ∩ (⋃ s ∈ S', B s) = B l₀ ∩ B p₀ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        refine ⟨fun ⟨huℓ, s, hsS', hus⟩ ↦ ⟨huℓ, ?_⟩,
          fun ⟨huℓ, hup⟩ ↦ ⟨huℓ, p₀, hpS', hup⟩⟩
        obtain ⟨P, hP, -⟩ := hTD.isTree.existsUnique_path l₀ s
        have hne_ℓs : l₀ ≠ s := fun h ↦ hsS'.2 h.symm
        have hnotnil : ¬ P.Nil := SimpleGraph.Walk.not_nil_of_ne hne_ℓs
        have hsnd_mem : P.snd ∈ P.support :=
          List.mem_of_mem_tail (P.snd_mem_tail_support hnotnil)
        have hsnd_S : P.snd ∈ S :=
          (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp hSconn.preconnected)
            hl₀S hsS'.1 hP hsnd_mem
        have hadj_snd : TS.Adj ℓ ⟨P.snd, hsnd_S⟩ := P.adj_snd hnotnil
        have hsnd_eq : P.snd = p₀ := congrArg Subtype.val (hp_uniq ⟨P.snd, hsnd_S⟩ hadj_snd)
        have hu_snd : u ∈ B P.snd :=
          (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber u))
            huℓ hus hP hsnd_mem
        exact hsnd_eq ▸ hu_snd
      have hS_ins : insert l₀ S' = S :=
        Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hl₀S)
      have hunion_eq : (⋃ s ∈ S, B s) = B l₀ ∪ (⋃ s ∈ S', B s) := by
        rw [← hS_ins, Set.biUnion_insert]
      have hsum := Set.ncard_union_add_ncard_inter (B l₀) (⋃ s ∈ S', B s) (Set.toFinite _)
        (Set.toFinite _)
      rw [← hunion_eq, hinter_eq, hBinter hadj_lp, hBcard l₀, ih S' hS'_card hS'_conn] at hsum
      omega

private lemma snd_mem_component_compl_of_isPath {I : Type*} {T : SimpleGraph I} {t₀ z : I}
    {D : (T.induce ({t₀}ᶜ : Set I)).ConnectedComponent} (hz : z ∈ Subtype.val '' D.supp)
    {P : T.Walk t₀ z} (hP : P.IsPath) :
    T.Adj t₀ P.snd ∧ P.snd ∈ Subtype.val '' D.supp := by
  rcases hz with ⟨z_sub, hzD, hzv⟩
  cases P with
  | nil => exact (z_sub.2 hzv).elim
  | @cons _ s _ hadj Q =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    have hs_ne : s ∈ ({t₀}ᶜ : Set I) := fun hst ↦ hadj.ne hst.symm
    have hQ_sub : ∀ w ∈ Q.support, w ∈ ({t₀}ᶜ : Set I) := fun w hw hwt ↦ hP.2 (hwt ▸ hw)
    let Q_ind : (T.induce ({t₀}ᶜ : Set I)).Walk ⟨s, hs_ne⟩ z_sub :=
      (Q.induce ({t₀}ᶜ) hQ_sub).copy rfl (Subtype.ext hzv.symm)
    have hsD : (⟨s, hs_ne⟩ : ↥({t₀}ᶜ : Set I)) ∈ D.supp := by
      have hmk := (D.mem_supp_iff z_sub).mp hzD
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hmk]
      exact SimpleGraph.ConnectedComponent.sound ⟨Q_ind⟩
    rw [SimpleGraph.Walk.snd_cons]
    exact ⟨hadj, ⟨⟨s, hs_ne⟩, hsD, rfl⟩⟩

private lemma exists_centroid_of_isTree {I : Type*} [Fintype I] [Nonempty I] {T : SimpleGraph I}
    (hT : T.IsTree) :
    ∃ t₀ : I, ∀ D : (T.induce ({t₀}ᶜ : Set I)).ConnectedComponent,
      D.supp.ncard ≤ Fintype.card I / 2 := by
  classical
  let m : ℕ := Fintype.card I
  have finComp (t : I) : Finite (T.induce ({t}ᶜ : Set I)).ConnectedComponent :=
    Finite.of_surjective _ Quot.exists_rep
  let instFinComp (t : I) : Fintype (T.induce ({t}ᶜ : Set I)).ConnectedComponent :=
    @Fintype.ofFinite _ (finComp t)
  let maxBr : I → ℕ := fun t ↦
    @Finset.sup _ _ _ _ (@Finset.univ _ (instFinComp t))
      (fun D : (T.induce ({t}ᶜ : Set I)).ConnectedComponent ↦ D.supp.ncard)
  obtain ⟨t₀, -, ht₀_min⟩ := Finset.exists_min_image Finset.univ maxBr Finset.univ_nonempty
  refine ⟨t₀, fun D ↦ ?_⟩
  by_contra! hgt
  have hD_le_max : D.supp.ncard ≤ maxBr t₀ :=
    @Finset.le_sup _ _ _ _ (@Finset.univ _ (instFinComp t₀))
      (fun C : (T.induce ({t₀}ᶜ : Set I)).ConnectedComponent ↦ C.supp.ncard) D
      (@Finset.mem_univ _ (instFinComp t₀) D)
  obtain ⟨z₀, hz₀⟩ := D.nonempty_supp
  obtain ⟨P₀, hP₀, -⟩ := hT.existsUnique_path t₀ z₀.1
  obtain ⟨hadj_t₀s, hs_mem⟩ := snd_mem_component_compl_of_isPath ⟨z₀, hz₀, rfl⟩ hP₀
  let s : I := P₀.snd
  let UD : Set I := Subtype.val '' D.supp
  have hUD_card : UD.ncard = D.supp.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hs_in_UD : s ∈ UD := hs_mem
  rcases hs_mem with ⟨s_sub, hsD, hs_val⟩
  have no_walk_avoiding_s : ∀ {y : I}, y ∈ UD → ∀ R : T.Walk t₀ y, s ∈ R.support := by
    rintro _ ⟨y_sub, hyD, rfl⟩ R
    by_contra hs_not
    let Rp := R.toPath
    have hs_not_p : s ∉ Rp.val.support :=
      fun h ↦ hs_not (R.support_toPath_subset_support h)
    obtain ⟨W_sy⟩ := D.reachable_toSimpleGraph hsD hyD
    let ιD : D.toSimpleGraph →g T :=
      { toFun := fun x ↦ x.1.1, map_rel' := fun h ↦ h }
    let Q_sy : T.Walk s y_sub.1 := (W_sy.toPath.val.map ιD).copy hs_val rfl
    have hQ_path : Q_sy.IsPath := by
      have hinj : Function.Injective ιD := fun a b h ↦
        Subtype.ext (Subtype.ext h)
      exact (SimpleGraph.Walk.isPath_copy _ hs_val rfl).mpr (W_sy.toPath.property.map hinj)
    have ht₀_not_Q : t₀ ∉ Q_sy.support := by
      intro ht₀_mem
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at ht₀_mem
      rcases List.mem_map.mp ht₀_mem with ⟨w, -, hw_eq⟩
      exact w.1.2 hw_eq
    have hcons_path : (SimpleGraph.Walk.cons hadj_t₀s Q_sy).IsPath :=
      SimpleGraph.Walk.IsPath.cons hQ_path ht₀_not_Q
    have heq_path := (hT.existsUnique_path t₀ y_sub.1).unique Rp.property hcons_path
    have hs_mem_cons : s ∈ (SimpleGraph.Walk.cons hadj_t₀s Q_sy).support :=
      List.mem_cons_of_mem _ Q_sy.start_mem_support
    exact hs_not_p (heq_path.symm ▸ hs_mem_cons)
  have hmax_s_lt : maxBr s < D.supp.ncard := by
    have hlt_iff : maxBr s ≤ D.supp.ncard - 1 := by
      refine @Finset.sup_le _ _ _ _ (@Finset.univ _ (instFinComp s)) _ _ fun E _ ↦ ?_
      let UE : Set I := Subtype.val '' E.supp
      have hUE_card : UE.ncard = E.supp.ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      rw [← hUE_card]
      rcases Set.disjoint_or_nonempty_inter UE UD with hdisj | ⟨y, hyE, hyD⟩
      · have hsub : UE ⊆ UDᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
        have hle1 : UE.ncard ≤ (UDᶜ : Set I).ncard := Set.ncard_le_ncard hsub
        have hcompl : UD.ncard + (UDᶜ : Set I).ncard = m := by
          simpa [m, Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl UD
        omega
      · have hsub : UE ⊆ UD \ {s} := by
          rintro w ⟨w_sub, hwE, rfl⟩
          rcases hyE with ⟨y_sub, hyE', rfl⟩
          obtain ⟨W_yw⟩ := E.reachable_toSimpleGraph hyE' hwE
          let ιE : E.toSimpleGraph →g T :=
            { toFun := fun x ↦ x.1.1, map_rel' := fun h ↦ h }
          let R_yw : T.Walk y_sub.1 w_sub.1 := W_yw.map ιE
          have hs_not_R : s ∉ R_yw.support := by
            intro hsR
            rw [SimpleGraph.Walk.support_map] at hsR
            rcases List.mem_map.mp hsR with ⟨x, -, hx_eq⟩
            exact x.1.2 hx_eq
          have ht₀_not_R : t₀ ∉ R_yw.support := by
            intro ht₀R
            let R_t₀y : T.Walk t₀ y_sub.1 := (R_yw.takeUntil t₀ ht₀R).reverse
            have hs_in_pref : s ∈ R_t₀y.support := no_walk_avoiding_s hyD R_t₀y
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hs_in_pref
            exact hs_not_R ((R_yw.support_takeUntil_subset_support ht₀R) hs_in_pref)
          rcases hyD with ⟨y_d, hyD_supp, hy_eq⟩
          have hw_ne_t₀ : w_sub.1 ∈ ({t₀}ᶜ : Set I) :=
            fun hwt ↦ ht₀_not_R (hwt ▸ R_yw.end_mem_support)
          have hR_compl : ∀ x ∈ R_yw.support, x ∈ ({t₀}ᶜ : Set I) := fun x hx hxt ↦
            ht₀_not_R (hxt ▸ hx)
          let R_ind : (T.induce ({t₀}ᶜ : Set I)).Walk y_d ⟨w_sub.1, hw_ne_t₀⟩ :=
            (R_yw.induce ({t₀}ᶜ) hR_compl).copy (Subtype.ext hy_eq.symm) rfl
          have hwD_supp : (⟨w_sub.1, hw_ne_t₀⟩ : ↥({t₀}ᶜ : Set I)) ∈ D.supp := by
            have hmk := (D.mem_supp_iff y_d).mp hyD_supp
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hmk]
            exact SimpleGraph.ConnectedComponent.sound ⟨R_ind.reverse⟩
          exact ⟨⟨⟨w_sub.1, hw_ne_t₀⟩, hwD_supp, rfl⟩, w_sub.2⟩
        have hle1 : UE.ncard ≤ (UD \ {s}).ncard := Set.ncard_le_ncard hsub
        rw [Set.ncard_sdiff_singleton_of_mem hs_in_UD, hUD_card] at hle1
        exact hle1
    omega
  have hmin_s : maxBr t₀ ≤ maxBr s := ht₀_min s (Finset.mem_univ s)
  omega

/-- **Robertson–Seymour $p$-Separator Theorem**: every finite simple graph `G` and real parameter
`p ≥ 2 / 3` admits a vertex $p$-separator `X ⊆ V` of cardinality at most `G.treewidth + 1`. -/
theorem exists_isPSeparator_ncard_le_treewidth_add_one {V : Type*} [Finite V] (G : SimpleGraph V)
    {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) :
    ∃ X : Set V, IsPSeparator G p X ∧ X.ncard ≤ G.treewidth + 1 := by
  let w : ℕ := G.treewidth
  by_cases hsmall : Nat.card V ≤ w + 1
  · exact ⟨Set.univ, isPSeparator_univ G p, by rwa [Set.ncard_univ]⟩
  · obtain ⟨H, hGH, hHch, hHcl⟩ :=
      SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph.mp G.hasTreewidthLe_treewidth
    suffices ∃ X : Set V, IsPSeparator H ((2 : ℝ) / 3) X ∧ X.ncard ≤ w + 1 by
      obtain ⟨X, hXH, hXcard⟩ := this
      exact ⟨X, (hXH.anti_graph hGH).mono_p hp, hXcard⟩
    obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = Nat.card V - w - 1 := ⟨_, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hcardV : Nat.card V = w + k + 1 := by omega
    obtain ⟨T, B, hTD, hBcard, hBinter⟩ :=
      exists_uniform_treeDecomposition_of_isChordal w k H hHch hHcl hcardV
    by_cases hk_eq : k = 1
    · subst hk_eq
      have hadj01 : T.Adj 0 1 := by
        obtain ⟨q⟩ := hTD.isTree.connected 0 1
        cases q with
        | @cons _ b _ hadj _ =>
          fin_cases b
          exacts [(T.loopless.irrefl 0 hadj).elim, hadj]
      let X : Set V := B 0 ∩ B 1
      have hXcard : X.ncard = w := hBinter hadj01
      have hcompl_card : (Xᶜ : Set V).ncard = 2 := by
        have hsum := Set.ncard_add_ncard_compl X (Set.toFinite _)
        omega
      refine ⟨X, isPSeparator_iff_ncard_supp.mpr fun C ↦ ?_, by omega⟩
      have hC_le_one : C.supp.ncard ≤ 1 := by
        refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {a b} ha hb ↦ ?_
        obtain ⟨q⟩ := C.reachable_of_mem_supp ha hb
        cases q with
        | nil => rfl
        | @cons _ z _ hadj_az _ =>
          obtain ⟨t, hta, htz⟩ := hTD.exists_bag_of_adj hadj_az
          fin_cases t
          · have hdiff : (B 0 \ B 1).ncard ≤ 1 := by
              have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (B 0) (B 1) (Set.toFinite _)
              rw [hBinter hadj01, hBcard 0] at h1
              omega
            have ha0 : a.1 ∈ B 0 \ B 1 := ⟨hta, fun ha1 ↦ a.2 ⟨hta, ha1⟩⟩
            have hz0 : z.1 ∈ B 0 \ B 1 := ⟨htz, fun hz1 ↦ z.2 ⟨htz, hz1⟩⟩
            have heq_az := (Set.ncard_le_one_iff (Set.toFinite _)).mp hdiff ha0 hz0
            exact (hadj_az.ne (Subtype.ext heq_az)).elim
          · have hdiff : (B 1 \ B 0).ncard ≤ 1 := by
              have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (B 1) (B 0) (Set.toFinite _)
              rw [Set.inter_comm, hBinter hadj01, hBcard 1] at h1
              omega
            have ha1 : a.1 ∈ B 1 \ B 0 := ⟨hta, fun ha0 ↦ a.2 ⟨ha0, hta⟩⟩
            have hz1 : z.1 ∈ B 1 \ B 0 := ⟨htz, fun hz0 ↦ z.2 ⟨hz0, htz⟩⟩
            have heq_az := (Set.ncard_le_one_iff (Set.toFinite _)).mp hdiff ha1 hz1
            exact (hadj_az.ne (Subtype.ext heq_az)).elim
      rw [hcompl_card]
      have hC_real : (C.supp.ncard : ℝ) ≤ 1 := by exact_mod_cast hC_le_one
      linarith
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨t₀, ht₀⟩ := exists_centroid_of_isTree hTD.isTree
      let X : Set V := B t₀
      have hXcard : X.ncard = w + 1 := hBcard t₀
      have hcompl_card : (Xᶜ : Set V).ncard = k := by
        have hsum := Set.ncard_add_ncard_compl X (Set.toFinite _)
        omega
      refine ⟨X, fun C ↦ ?_, le_of_eq hXcard⟩
      let SC : Set V := Subtype.val '' C.supp
      have hSC_conn : (H.induce SC).Connected := by
        obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
        refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨u₀.1, u₀, hu₀, rfl⟩⟩⟩
        rintro ⟨_, ua, hua, rfl⟩ ⟨_, ub, hub, rfl⟩
        obtain ⟨q⟩ := C.connected_toSimpleGraph.preconnected ⟨ua, hua⟩ ⟨ub, hub⟩
        let φ : C.toSimpleGraph →g H.induce SC :=
          { toFun := fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, map_rel' := fun h ↦ h }
        exact ⟨q.map φ⟩
      have hF_conn : (T.induce (SimpleGraph.bagFiber B SC)).Connected :=
        hTD.connected_bagFiber hSC_conn
      have ht₀_not_F : t₀ ∉ SimpleGraph.bagFiber B SC := by
        rintro ⟨v, hvB, ⟨u, -, rfl⟩⟩
        exact u.2 hvB
      obtain ⟨⟨f₀, hf₀⟩⟩ := hF_conn.nonempty
      have hf₀_ne : f₀ ∈ ({t₀}ᶜ : Set (Fin (k + 1))) := fun h ↦ ht₀_not_F (h ▸ hf₀)
      let D : (T.induce ({t₀}ᶜ : Set (Fin (k + 1)))).ConnectedComponent :=
        (T.induce ({t₀}ᶜ : Set (Fin (k + 1)))).connectedComponentMk ⟨f₀, hf₀_ne⟩
      let UD : Set (Fin (k + 1)) := Subtype.val '' D.supp
      have hF_sub_UD : SimpleGraph.bagFiber B SC ⊆ UD := by
        intro f hf
        have hf_ne : f ∈ ({t₀}ᶜ : Set (Fin (k + 1))) := fun h ↦ ht₀_not_F (h ▸ hf)
        obtain ⟨q⟩ := hF_conn.preconnected ⟨f₀, hf₀⟩ ⟨f, hf⟩
        let φ : T.induce (SimpleGraph.bagFiber B SC) →g T.induce ({t₀}ᶜ : Set (Fin (k + 1))) :=
          { toFun := fun z ↦ ⟨z.1, fun h ↦ ht₀_not_F (h ▸ z.2)⟩, map_rel' := fun h ↦ h }
        have hmemD : (⟨f, hf_ne⟩ : ↥({t₀}ᶜ : Set (Fin (k + 1)))) ∈ D.supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff D _).mpr
            (SimpleGraph.ConnectedComponent.sound ⟨(q.map φ).reverse⟩)
        exact ⟨⟨f, hf_ne⟩, hmemD, rfl⟩
      have hSC_sub : SC ⊆ (⋃ s ∈ UD, B s) \ B t₀ := by
        intro v hvSC
        obtain ⟨f, hvf⟩ := hTD.exists_mem_of_vertex v
        have hfF : f ∈ SimpleGraph.bagFiber B SC := ⟨v, hvf, hvSC⟩
        rcases hvSC with ⟨u, -, rfl⟩
        exact ⟨Set.mem_biUnion (hF_sub_UD hfF) hvf, u.2⟩
      have hUD_conn : (T.induce UD).Connected := by
        obtain ⟨z₀, hz₀⟩ := D.nonempty_supp
        refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨z₀.1, z₀, hz₀, rfl⟩⟩⟩
        rintro ⟨_, za, hza, rfl⟩ ⟨_, zb, hzb, rfl⟩
        obtain ⟨q⟩ := D.connected_toSimpleGraph.preconnected ⟨za, hza⟩ ⟨zb, hzb⟩
        let φ : D.toSimpleGraph →g T.induce UD :=
          { toFun := fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, map_rel' := fun h ↦ h }
        exact ⟨q.map φ⟩
      obtain ⟨z₀, hz₀⟩ := D.nonempty_supp
      obtain ⟨P₀, hP₀, -⟩ := hTD.isTree.existsUnique_path t₀ z₀.1
      obtain ⟨hadj_s, hsUD⟩ := snd_mem_component_compl_of_isPath ⟨z₀, hz₀, rfl⟩ hP₀
      have hins_conn : (T.induce (insert t₀ UD)).Connected := by
        let s₀ : ↥(insert t₀ UD) := ⟨P₀.snd, .inr hsUD⟩
        have hadj_ind : (T.induce (insert t₀ UD)).Adj ⟨t₀, .inl rfl⟩ s₀ := hadj_s
        have to_s₀ : ∀ x : ↥(insert t₀ UD), (T.induce (insert t₀ UD)).Reachable s₀ x := by
          rintro ⟨x, rfl | hxUD⟩
          · exact hadj_ind.symm.reachable
          · obtain ⟨q⟩ := hUD_conn.preconnected ⟨P₀.snd, hsUD⟩ ⟨x, hxUD⟩
            let φ : T.induce UD →g T.induce (insert t₀ UD) :=
              { toFun := fun z ↦ ⟨z.1, .inr z.2⟩, map_rel' := fun h ↦ h }
            exact ⟨q.map φ⟩
        exact (SimpleGraph.connected_iff _).mpr
          ⟨fun a b ↦ (to_s₀ a).symm.trans (to_s₀ b), ⟨s₀⟩⟩
      have ht₀_not_UD : t₀ ∉ UD := by
        rintro ⟨u, -, hut⟩
        exact u.2 hut
      have hUD_card : UD.ncard = D.supp.ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      have hins_card : (insert t₀ UD).ncard = D.supp.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem ht₀_not_UD (Set.toFinite _), hUD_card]
      have hunion_card :=
        ncard_biUnion_of_uniform_treeDecomposition hTD hBcard hBinter
          (D.supp.ncard + 1) (insert t₀ UD) hins_card hins_conn
      rw [Set.biUnion_insert, ← Set.union_sdiff_self,
        Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
        hBcard t₀] at hunion_card
      have hsdiff_card : ((⋃ s ∈ UD, B s) \ B t₀).ncard = D.supp.ncard := by omega
      have hSC_le : SC.ncard ≤ (k + 1) / 2 := by
        have h1 : SC.ncard ≤ D.supp.ncard :=
          hsdiff_card ▸ Set.ncard_le_ncard hSC_sub (Set.toFinite _)
        have h2 : D.supp.ncard ≤ (k + 1) / 2 := by simpa using ht₀ D
        exact h1.trans h2
      have hnat_ineq : 3 * SC.ncard ≤ 2 * k := by omega
      have hreal_ineq : (3 : ℝ) * (SC.ncard : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hnat_ineq
      rw [hcompl_card]
      linarith

/-- `Finset` form of the Robertson–Seymour $p$-separator theorem on `[Finite V]`: for every
`p ≥ 2 / 3`, `G` admits `X : Finset V` with `IsPSeparator G p (X : Set V)` and
`X.card ≤ G.treewidth + 1`. -/
theorem exists_finset_isPSeparator_card_le_treewidth_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) :
    ∃ X : Finset V, IsPSeparator G p (X : Set V) ∧ X.card ≤ G.treewidth + 1 := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hScard⟩ := exists_isPSeparator_ncard_le_treewidth_add_one G hp
  let X : Finset V := Finset.univ.filter (· ∈ S)
  have hXcoe : (X : Set V) = S := by
    ext v
    simp [X]
  refine ⟨X, hXcoe ▸ hS, ?_⟩
  rwa [← Set.ncard_coe_finset, hXcoe]

/-- Lower-bound contrapositive of the Robertson–Seymour $p$-separator theorem: if every
$p$-separator of `G` (for some `p ≥ 2 / 3`) has at least `b` vertices, then
`b ≤ G.treewidth + 1`. -/
theorem le_treewidth_add_one_of_forall_isPSeparator {V : Type*} [Finite V] (G : SimpleGraph V)
    {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) {b : ℕ}
    (hb : ∀ X : Set V, IsPSeparator G p X → b ≤ X.ncard) :
    b ≤ G.treewidth + 1 := by
  obtain ⟨X, hX, hXle⟩ := exists_isPSeparator_ncard_le_treewidth_add_one G hp
  exact (hb X hX).trans hXle

end TreewidthSeparator

section BalancedBipartition

/-! ### Balanced component-union bipartition of `V \ X` -/

private lemma exists_finset_sum_between {ι : Type*} [Fintype ι] (c : ι → ℕ) {u : ℕ}
    (hu_sum : ∑ i : ι, c i = u) (hu_pos : 0 < u) {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) (hp1 : p < 1)
    (hc_le : ∀ i : ι, (c i : ℝ) ≤ p * (u : ℝ)) :
    ∃ J : Finset ι,
      (1 - p) * (u : ℝ) ≤ (∑ i ∈ J, c i : ℝ) ∧ (∑ i ∈ J, c i : ℝ) ≤ p * (u : ℝ) := by
  classical
  by_cases hbig : ∃ i₀ : ι, (1 - p) * (u : ℝ) ≤ (c i₀ : ℝ)
  · obtain ⟨i₀, hi₀⟩ := hbig
    exact ⟨{i₀}, by simpa using hi₀, by simpa using hc_le i₀⟩
  · push Not at hbig
    have step : ∀ K : Finset ι,
        ((∑ i ∈ K, c i : ℝ) < (1 - p) * (u : ℝ)) ∨
          ∃ J ⊆ K, (1 - p) * (u : ℝ) ≤ (∑ i ∈ J, c i : ℝ) ∧
            (∑ i ∈ J, c i : ℝ) ≤ p * (u : ℝ) := by
      intro K
      induction K using Finset.induction_on with
      | empty =>
        left
        have hu_real : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
        simp only [Finset.sum_empty]
        exact mul_pos (by linarith) hu_real
      | @insert x K' hxK' ih =>
        rcases ih with hlt | ⟨J, hJK', hJlo, hJhi⟩
        · by_cases hlt' : (∑ i ∈ insert x K', c i : ℝ) < (1 - p) * (u : ℝ)
          · exact .inl hlt'
          · right
            refine ⟨insert x K', Finset.Subset.rfl, le_of_not_gt hlt', ?_⟩
            rw [Finset.sum_insert hxK']
            have hcx : (c x : ℝ) < (1 - p) * (u : ℝ) := hbig x
            have h2p : 2 * (1 - p) * (u : ℝ) ≤ p * (u : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith [hp]) (Nat.cast_nonneg u)
            linarith
        · exact .inr ⟨J, hJK'.trans (Finset.subset_insert x K'), hJlo, hJhi⟩
    rcases step Finset.univ with hlt_univ | ⟨J, -, hJlo, hJhi⟩
    · exfalso
      rw [← Nat.cast_sum, hu_sum] at hlt_univ
      have hu_real : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
      have hp_pos : (u : ℝ) ≤ (1 - p) * (u : ℝ) := le_of_lt hlt_univ
      have h1 : (1 - p) * (u : ℝ) < 1 * (u : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith [hp]) hu_real
      linarith
    · exact ⟨J, hJlo, hJhi⟩

private lemma ncard_biUnion_component_supp {V : Type*} [Finite V] {G : SimpleGraph V} {X : Set V}
    (J : Finset (G.induce Xᶜ).ConnectedComponent) :
    (⋃ C ∈ J, Subtype.val '' C.supp).ncard = ∑ C ∈ J, C.supp.ncard := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert C₀ J' hC₀ ih =>
    rw [Finset.sum_insert hC₀]
    have hunion : (⋃ C ∈ insert C₀ J', Subtype.val '' C.supp) =
        (Subtype.val '' C₀.supp) ∪ (⋃ C ∈ J', Subtype.val '' C.supp) := by
      ext v
      simp
    have hdisj : Disjoint (Subtype.val '' C₀.supp) (⋃ C ∈ J', Subtype.val '' C.supp) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu₀, rfl⟩ hvJ'
      simp only [Set.mem_iUnion] at hvJ'
      rcases hvJ' with ⟨C₁, hC₁J', u', hu₁, hu_eq⟩
      have hu_sub : u = u' := Subtype.ext hu_eq.symm
      have hC_eq : C₀ = C₁ :=
        SimpleGraph.ConnectedComponent.eq_of_common_vertex hu₀ (hu_sub ▸ hu₁)
      exact hC₀ (hC_eq ▸ hC₁J')
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.val_injective, ih]

/-- **Balanced Component-Union Bipartition (`Set` form)**: if `X ⊆ V` is a $p$-separator of a
finite graph `G` with `p ≥ 2 / 3`, then `Xᶜ` partitions into two disjoint vertex sets `A` and `B`
with `(1 - p) * |(Xᶜ)| ≤ |A|, |B| ≤ p * |(Xᶜ)|` and no edges of `G` between `A` and `B`. -/
theorem exists_set_biPartition_of_isPSeparator {V : Type*} [Finite V] (G : SimpleGraph V) {p : ℝ}
    (hp : (2 : ℝ) / 3 ≤ p) {X : Set V} (hX : IsPSeparator G p X) :
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Xᶜ ∧
      (1 - p) * ((Xᶜ : Set V).ncard : ℝ) ≤ (A.ncard : ℝ) ∧
      (A.ncard : ℝ) ≤ p * ((Xᶜ : Set V).ncard : ℝ) ∧
      (1 - p) * ((Xᶜ : Set V).ncard : ℝ) ≤ (B.ncard : ℝ) ∧
      (B.ncard : ℝ) ≤ p * ((Xᶜ : Set V).ncard : ℝ) ∧
      ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b := by
  classical
  let instFinV : Fintype V := Fintype.ofFinite V
  let u : ℕ := (Xᶜ : Set V).ncard
  by_cases hp1 : p < 1
  · rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
    · have hXempty : (Xᶜ : Set V) = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hu0
      refine ⟨∅, ∅, Set.disjoint_empty _, by simp [hXempty], ?_, ?_, ?_, ?_,
        fun _ _ ha _ ↦ ha.elim⟩ <;> simp [hXempty]
    · let Comp := (G.induce Xᶜ).ConnectedComponent
      have finComp : Finite Comp := Finite.of_surjective _ Quot.exists_rep
      let instFinComp : Fintype Comp := @Fintype.ofFinite _ finComp
      have huniv_union : (⋃ C : Comp, Subtype.val '' C.supp) = Xᶜ := by
        ext v
        simp only [Set.mem_iUnion, Set.mem_image]
        refine ⟨fun ⟨_, u, _, huv⟩ ↦ huv ▸ u.2, fun hv ↦ ?_⟩
        exact ⟨(G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩,
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem, rfl⟩
      have hsum_univ : ∑ C : Comp, C.supp.ncard = u := by
        have h1 := ncard_biUnion_component_supp (J := (Finset.univ : Finset Comp))
        have h2 : (⋃ C ∈ (Finset.univ : Finset Comp), Subtype.val '' C.supp) =
            ⋃ C : Comp, Subtype.val '' C.supp := by simp
        rw [h2, huniv_union] at h1
        exact h1.symm
      have hc_le : ∀ C : Comp, (C.supp.ncard : ℝ) ≤ p * (u : ℝ) :=
        isPSeparator_iff_ncard_supp.mp hX
      obtain ⟨J, hJlo, hJhi⟩ := exists_finset_sum_between (fun C : Comp ↦ C.supp.ncard)
        hsum_univ hu_pos hp hp1 hc_le
      let A : Set V := ⋃ C ∈ J, Subtype.val '' C.supp
      let B : Set V := ⋃ C ∈ Jᶜ, Subtype.val '' C.supp
      have hdisjAB : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro _ ha hb
        simp only [A, B, Set.mem_iUnion] at ha hb
        rcases ha with ⟨C₁, hC₁, u₁, hu₁, rfl⟩
        rcases hb with ⟨C₂, hC₂, u₂, hu₂, hu_eq⟩
        have hu_sub : u₁ = u₂ := Subtype.ext hu_eq.symm
        have hC_eq : C₁ = C₂ :=
          SimpleGraph.ConnectedComponent.eq_of_common_vertex hu₁ (hu_sub ▸ hu₂)
        exact (Finset.mem_compl.mp hC₂) (hC_eq ▸ hC₁)
      have hunionAB : A ∪ B = Xᶜ := by
        rw [← huniv_union]
        ext v
        simp only [A, B, Set.mem_union, Set.mem_iUnion]
        refine ⟨fun h ↦ h.elim (fun ⟨C, _, hv⟩ ↦ ⟨C, hv⟩) (fun ⟨C, _, hv⟩ ↦ ⟨C, hv⟩),
          fun ⟨C, hv⟩ ↦ ?_⟩
        by_cases hCJ : C ∈ J
        · exact .inl ⟨C, hCJ, hv⟩
        · exact .inr ⟨C, Finset.mem_compl.mpr hCJ, hv⟩
      have hA_card : A.ncard = ∑ C ∈ J, C.supp.ncard := ncard_biUnion_component_supp J
      have hAB_sum : A.ncard + B.ncard = u := by
        rw [← Set.ncard_union_eq hdisjAB (Set.toFinite _) (Set.toFinite _), hunionAB]
      have hAB_real : (A.ncard : ℝ) + (B.ncard : ℝ) = (u : ℝ) := by exact_mod_cast hAB_sum
      have hA_lo : (1 - p) * (u : ℝ) ≤ (A.ncard : ℝ) := by
        rwa [hA_card, Nat.cast_sum]
      have hA_hi : (A.ncard : ℝ) ≤ p * (u : ℝ) := by
        rwa [hA_card, Nat.cast_sum]
      refine ⟨A, B, hdisjAB, hunionAB, hA_lo, hA_hi, by linarith, by linarith, ?_⟩
      intro a b ha hb hadj
      simp only [A, B, Set.mem_iUnion] at ha hb
      rcases ha with ⟨C₁, hC₁, ua, hua, rfl⟩
      rcases hb with ⟨C₂, hC₂, ub, hub, rfl⟩
      have hadj_ind : (G.induce Xᶜ).Adj ua ub := hadj
      have hub_C₁ : ub ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp hua hadj_ind
      have hC_eq : C₁ = C₂ := SimpleGraph.ConnectedComponent.eq_of_common_vertex hub_C₁ hub
      exact (Finset.mem_compl.mp hC₂) (hC_eq ▸ hC₁)
  · have hp_ge_one : 1 ≤ p := not_lt.mp hp1
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have h1mp_le : (1 - p) * (u : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hu_nonneg
    have hp_mul_nonneg : 0 ≤ p * (u : ℝ) :=
      mul_nonneg (by linarith [hp]) hu_nonneg
    have hu_le_pu : (u : ℝ) ≤ p * (u : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hp_ge_one hu_nonneg
    exact ⟨∅, Xᶜ, Set.empty_disjoint _, Set.empty_union _,
      by simpa using h1mp_le, by simpa using hp_mul_nonneg,
      h1mp_le.trans hu_nonneg, hu_le_pu, fun _ _ ha _ ↦ ha.elim⟩

/-- **Balanced Component-Union Bipartition (`Finset.filter` form)**: for a $p$-separator
`X : Set V` with `p ≥ 2 / 3`, `Finset.univ.filter (· ∉ X)` partitions into disjoint `A, B` each of
cardinality between `(1 - p)` and `p` times `(Finset.univ.filter (· ∉ X)).card` with no edges of
`G` crossing between `A` and `B`. -/
theorem exists_biPartition_of_isPSeparator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) {X : Set V} [DecidablePred (· ∈ X)]
    (hX : IsPSeparator G p X) :
    ∃ A B : Finset V, Disjoint A B ∧ (A ∪ B : Finset V) = Finset.univ.filter (· ∉ X) ∧
      (1 - p) * ((Finset.univ.filter (· ∉ X)).card : ℝ) ≤ (A.card : ℝ) ∧
      (A.card : ℝ) ≤ p * ((Finset.univ.filter (· ∉ X)).card : ℝ) ∧
      (1 - p) * ((Finset.univ.filter (· ∉ X)).card : ℝ) ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ p * ((Finset.univ.filter (· ∉ X)).card : ℝ) ∧
      ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b := by
  obtain ⟨SA, SB, hdisj, hunion, hAlo, hAhi, hBlo, hBhi, hnadj⟩ :=
    exists_set_biPartition_of_isPSeparator G hp hX
  classical
  let A : Finset V := Finset.univ.filter (· ∈ SA)
  let B : Finset V := Finset.univ.filter (· ∈ SB)
  let U : Finset V := Finset.univ.filter (· ∉ X)
  have hAcoe : (A : Set V) = SA := by ext v; simp [A]
  have hBcoe : (B : Set V) = SB := by ext v; simp [B]
  have hUcoe : (U : Set V) = Xᶜ := by ext v; simp [U]
  have hAcard : A.card = SA.ncard := by rw [← Set.ncard_coe_finset, hAcoe]
  have hBcard : B.card = SB.ncard := by rw [← Set.ncard_coe_finset, hBcoe]
  have hUcard : U.card = (Xᶜ : Set V).ncard := by rw [← Set.ncard_coe_finset, hUcoe]
  refine ⟨A, B, Finset.disjoint_coe.mp (hAcoe.symm ▸ hBcoe.symm ▸ hdisj),
    Finset.coe_injective (by rw [Finset.coe_union, hAcoe, hBcoe, hUcoe, hunion]),
    by rwa [hUcard, hAcard], by rwa [hUcard, hAcard],
    by rwa [hUcard, hBcard], by rwa [hUcard, hBcard],
    fun a b ha hb ↦ hnadj (hAcoe ▸ Finset.mem_coe.mpr ha) (hBcoe ▸ Finset.mem_coe.mpr hb)⟩

/-- **Balanced Component-Union Bipartition (`Finset.sdiff` form)**: for a $p$-separator
`X : Finset V` with `p ≥ 2 / 3`, `Finset.univ \ X` partitions into disjoint `A, B` each of
cardinality between `(1 - p)` and `p` times `(Finset.univ \ X).card` with no edges of `G` crossing
between `A` and `B`. -/
theorem exists_finset_biPartition_of_isPSeparator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {p : ℝ} (hp : (2 : ℝ) / 3 ≤ p) {X : Finset V}
    (hX : IsPSeparator G p (X : Set V)) :
    ∃ A B : Finset V, Disjoint A B ∧ (A ∪ B : Finset V) = Finset.univ \ X ∧
      (1 - p) * ((Finset.univ \ X).card : ℝ) ≤ (A.card : ℝ) ∧
      (A.card : ℝ) ≤ p * ((Finset.univ \ X).card : ℝ) ∧
      (1 - p) * ((Finset.univ \ X).card : ℝ) ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ p * ((Finset.univ \ X).card : ℝ) ∧
      ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ¬ G.Adj a b := by
  have hfilter : Finset.univ.filter (· ∉ (X : Set V)) = Finset.univ \ X := by
    ext v
    simp
  simpa only [hfilter] using exists_biPartition_of_isPSeparator G hp hX

end BalancedBipartition

section Witnesses

/-! ### Concrete separation and sharpness witnesses -/

/-- On the $3$-vertex path graph `pathGraph 3`, the midpoint singleton `{1}` is a
$(1 / 2)$-separator (splitting `{0, 2}` into two isolated singletons). -/
theorem isPSeparator_pathGraph_three_singleton_one :
    IsPSeparator (SimpleGraph.pathGraph 3) (1 / 2) {(1 : Fin 3)} := by
  rw [isPSeparator_iff_ncard_supp]
  have hcompl : (({(1 : Fin 3)} : Set (Fin 3))ᶜ).ncard = 2 := by
    have hsum := Set.ncard_add_ncard_compl ({(1 : Fin 3)} : Set (Fin 3))
    rw [Set.ncard_singleton, Nat.card_fin] at hsum
    omega
  rw [hcompl]
  intro C
  have hle1 : C.supp.ncard ≤ 1 := by
    refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {a b} ha hb ↦ ?_
    obtain ⟨q⟩ := C.reachable_of_mem_supp ha hb
    cases q with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      have hadj' : (SimpleGraph.pathGraph 3).Adj a.1 z.1 := hadj
      rcases a with ⟨a, ha1⟩
      rcases z with ⟨z, hz1⟩
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ha1 hz1
      revert ha1 hz1 hadj'
      fin_cases a <;> fin_cases z <;> simp [SimpleGraph.pathGraph_adj]
  have hreal : (C.supp.ncard : ℝ) ≤ 1 := by exact_mod_cast hle1
  linarith

/-- On the $3$-vertex path graph `pathGraph 3`, the endpoint singleton `{0}` is not a
$(2 / 3)$-separator (its complement `{1, 2}` remains connected of size `2`). -/
theorem not_isPSeparator_pathGraph_three_singleton_zero :
    ¬ IsPSeparator (SimpleGraph.pathGraph 3) (2 / 3) {(0 : Fin 3)} := by
  rw [isPSeparator_iff_ncard_supp]
  intro hsep
  let S : Set (Fin 3) := ({(0 : Fin 3)} : Set (Fin 3))ᶜ
  have hS_card : S.ncard = 2 := by
    have hsum := Set.ncard_add_ncard_compl ({(0 : Fin 3)} : Set (Fin 3))
    rw [Set.ncard_singleton, Nat.card_fin] at hsum
    dsimp only [S]
    omega
  let u₁ : S := ⟨1, by decide⟩
  let u₂ : S := ⟨2, by decide⟩
  let C := ((SimpleGraph.pathGraph 3).induce S).connectedComponentMk u₁
  have hadj12 : ((SimpleGraph.pathGraph 3).induce S).Adj u₁ u₂ := by
    change (SimpleGraph.pathGraph 3).Adj 1 2
    simp [SimpleGraph.pathGraph_adj]
  have hu₁ : u₁ ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hu₂ : u₂ ∈ C.supp := C.mem_supp_of_adj_mem_supp hu₁ hadj12
  have h2le : 2 ≤ C.supp.ncard := by
    have hpair : ({u₁, u₂} : Set S) ⊆ C.supp := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({u₁, u₂} : Set S).ncard = 2 := Set.ncard_pair (by decide)
    exact hcard_pair ▸ Set.ncard_le_ncard hpair (Set.toFinite _)
  have hle := hsep C
  rw [hS_card] at hle
  have h2real : (2 : ℝ) ≤ (C.supp.ncard : ℝ) := by exact_mod_cast h2le
  linarith

/-- Sharpness of the `G.treewidth + 1` bound: on any nonempty complete graph
`completeGraph (Fin n)` and any `p < 1`, no vertex subset `X` of cardinality at most
`(completeGraph (Fin n)).treewidth` is a $p$-separator. -/
theorem not_isPSeparator_completeGraph_fin_of_ncard_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p < 1)
    {X : Set (Fin n)} (hX : X.ncard ≤ (SimpleGraph.completeGraph (Fin n)).treewidth) :
    ¬ IsPSeparator (SimpleGraph.completeGraph (Fin n)) p X := by
  rw [SimpleGraph.treewidth_completeGraph_fin] at hX
  rw [isPSeparator_iff_ncard_supp]
  intro hsep
  have hcompl_pos : 1 ≤ (Xᶜ : Set (Fin n)).ncard := by
    have hsum := Set.ncard_add_ncard_compl X
    rw [Nat.card_fin] at hsum
    omega
  obtain ⟨u₀, hu₀⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (Xᶜ : Set (Fin n)).ncard)
  let Gc := (SimpleGraph.completeGraph (Fin n)).induce Xᶜ
  let C : Gc.ConnectedComponent := Gc.connectedComponentMk ⟨u₀, hu₀⟩
  have hsupp_univ : C.supp = Set.univ := by
    ext ⟨v, hv⟩
    simp only [Set.mem_univ, iff_true, SimpleGraph.ConnectedComponent.mem_supp_iff]
    by_cases hvu : v = u₀
    · subst hvu
      rfl
    · have hadj : Gc.Adj ⟨v, hv⟩ ⟨u₀, hu₀⟩ := hvu
      exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have hC_card : C.supp.ncard = (Xᶜ : Set (Fin n)).ncard := by
    rw [hsupp_univ, Set.ncard_univ, ← Set.ncard_ofPred]
    rfl
  have hle := hsep C
  rw [hC_card] at hle
  have hpos_real : (0 : ℝ) < ((Xᶜ : Set (Fin n)).ncard : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hlt : p * ((Xᶜ : Set (Fin n)).ncard : ℝ) < 1 * ((Xᶜ : Set (Fin n)).ncard : ℝ) :=
    mul_lt_mul_of_pos_right hp hpos_real
  linarith

end Witnesses

end Papers.arxiv_2203_14036

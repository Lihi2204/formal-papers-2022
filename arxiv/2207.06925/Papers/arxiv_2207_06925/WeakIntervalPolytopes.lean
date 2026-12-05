module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.WeakOrderPolytope

/-!
# Flow Polytope for the Interval Order Polytope

Formalization of Section 9.2 of Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering
polytopes and flow polytopes* (`arXiv:2207.06925v1`), together with re-export of Section 9.1
(`Papers.«arxiv-2207.06925».WeakOrderPolytope`), constructing the interval order flow network
$D_{\mathrm{IO}}^{\mathcal{C}}$ and flow polytope $\mathcal{F}(D_{\mathrm{IO}}^{\mathcal{C}})$,
verifying the node and arc counts `3^n` and `2 n 3^(n - 1)`, the `Fin 2` `4`-dimensional example,
the characterization of good arcs and facets for `3 ≤ |C|`, the repaired characterization of the
six non-adjacent facet-pair families (`|C| ≥ 4` vs. `|C| = 3`), and `Fin 3` adjacency
counterexamples for Pairs `3` and `6`.

## Main declarations

- `Papers.«arxiv-2207.06925».IONode`, `Papers.«arxiv-2207.06925».ioSource`,
  `Papers.«arxiv-2207.06925».ioSink`, `Papers.«arxiv-2207.06925».ioDigraph`,
  `Papers.«arxiv-2207.06925».card_ioNode`, `Papers.«arxiv-2207.06925».card_arc_ioDigraph`,
  `Papers.«arxiv-2207.06925».fig_int_order_fin2`: the interval order network, node/arc
  counts `3^n` and `2 n 3^(n - 1)`, and the `Fin 2` `4`-dimensional example.
- `Papers.«arxiv-2207.06925».IsIOBadArc`, `Papers.«arxiv-2207.06925».isGoodArc_ioDigraph_iff`:
  characterization of bad arcs, good arcs, and facets of `flowPolytope (ioDigraph C) ...` for
  `3 ≤ Fintype.card C`.
- `Papers.«arxiv-2207.06925».IsIONonAdjPairAlways`,
  `Papers.«arxiv-2207.06925».IsIONonAdjPairFourLe`, `Papers.«arxiv-2207.06925».IsIONonAdjPair`,
  `Papers.«arxiv-2207.06925».prop_IO_facet_adj_three_le`,
  `Papers.«arxiv-2207.06925».prop_IO_facet_adj`,
  `Papers.«arxiv-2207.06925».io_facet_fin3_counterexample`: the six non-adjacent facet-pair
  families for `3 ≤ |C|` and `4 ≤ |C|`, and `Fin 3` adjacency counterexamples for Pairs `3` and `6`.

## Source correspondence

- Section 9.2 (`FIG_int_order`, `prop_IO_facet_adj`, `fig_6_pairs`): `IONode`, `ioDigraph`,
  `card_ioNode`, `card_arc_ioDigraph`, `fig_int_order_fin2`, `IsIOBadArc`,
  `isGoodArc_ioDigraph_iff`, `IsIONonAdjPair`, `prop_IO_facet_adj_three_le`,
  `prop_IO_facet_adj`, `io_facet_fin3_counterexample`.

## Formalization notes

- In `prop_IO_facet_adj` (`fig_6_pairs`), Pairs `3` and `6` fail `|Ñ⁻| ≥ 2` and `|Ñ⁺| ≥ 2` at
  `|C| = 3`, so their facets are adjacent when `|C| = 3` (`io_facet_fin3_counterexample`).
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Section 9.2: Interval Order Network, Counts, and Benchmark Example -/

section IntervalOrderFlowPolytope

/-- Nodes of $D_{\mathrm{IO}}^{\mathcal{C}}$: pairs `(X, Y)` of subsets of `C` with `Y ⊆ X`. -/
def IONode (C : Type*) : Type _ := {p : Finset C × Finset C // p.2 ⊆ p.1}

/-- Decidable equality instance for `IONode C`. -/
instance instDecidableEqIONode {C : Type*} [DecidableEq C] : DecidableEq (IONode C) :=
  Subtype.instDecidableEq

/-- Source `(∅, ∅)` of $D_{\mathrm{IO}}^{\mathcal{C}}$. -/
def ioSource (C : Type*) : IONode C := ⟨(∅, ∅), Finset.empty_subset _⟩

lemma ioSource_def (C : Type*) : ioSource C = ⟨(∅, ∅), Finset.empty_subset _⟩ := rfl

/-- Sink `(C, C)` of $D_{\mathrm{IO}}^{\mathcal{C}}$. -/
def ioSink (C : Type*) [Fintype C] : IONode C := ⟨(Finset.univ, Finset.univ), Finset.Subset.rfl⟩

lemma ioSink_def (C : Type*) [Fintype C] :
    ioSink C = ⟨(Finset.univ, Finset.univ), Finset.Subset.rfl⟩ := rfl

/-- The interval order network $D_{\mathrm{IO}}^{\mathcal{C}}$: arcs go from `(X, Y)` to
`(X ∪ {i}, Y)` (`i ∉ X`) or to `(X, Y ∪ {i})` (`i ∈ X \ Y`). -/
def ioDigraph (C : Type*) : Digraph (IONode C) where
  Adj u v := u.1.1 ⊆ v.1.1 ∧ u.1.2 ⊆ v.1.2 ∧
    ((v.1.1.card = u.1.1.card + 1 ∧ v.1.2.card = u.1.2.card) ∨
     (v.1.1.card = u.1.1.card ∧ v.1.2.card = u.1.2.card + 1))

lemma ioDigraph_def (C : Type*) : ioDigraph C =
    ⟨fun u v ↦ u.1.1 ⊆ v.1.1 ∧ u.1.2 ⊆ v.1.2 ∧
      ((v.1.1.card = u.1.1.card + 1 ∧ v.1.2.card = u.1.2.card) ∨
       (v.1.1.card = u.1.1.card ∧ v.1.2.card = u.1.2.card + 1))⟩ := rfl

@[simp, grind =] theorem ioDigraph_adj (C : Type*) (u v : IONode C) :
    (ioDigraph C).Adj u v ↔ u.1.1 ⊆ v.1.1 ∧ u.1.2 ⊆ v.1.2 ∧
      ((v.1.1.card = u.1.1.card + 1 ∧ v.1.2.card = u.1.2.card) ∨
       (v.1.1.card = u.1.1.card ∧ v.1.2.card = u.1.2.card + 1)) := .rfl

/-- Decidable adjacency instance for `ioDigraph C`. -/
instance instDecidableRelIoDigraphAdj {C : Type*} [DecidableEq C] :
    DecidableRel (ioDigraph C).Adj := fun u v ↦
  inferInstanceAs (Decidable (u.1.1 ⊆ v.1.1 ∧ u.1.2 ⊆ v.1.2 ∧
    ((v.1.1.card = u.1.1.card + 1 ∧ v.1.2.card = u.1.2.card) ∨
     (v.1.1.card = u.1.1.card ∧ v.1.2.card = u.1.2.card + 1))))

/-- Finite node type instance for `ioDigraph C`. -/
noncomputable instance instFintypeIONode {C : Type*} [Fintype C] : Fintype (IONode C) := by
  classical exact Subtype.fintype (fun p : Finset C × Finset C ↦ p.2 ⊆ p.1)

/-- Finite arc type instance for `ioDigraph C`. -/
noncomputable instance instFintypeArcIoDigraph {C : Type*} [Fintype C] :
    Fintype (Arc (ioDigraph C)) := by
  classical exact Subtype.fintype (fun p : IONode C × IONode C ↦ (ioDigraph C).Adj p.1 p.2)

/-- `ioDigraph C` is acyclic for every type `C`. -/
theorem ioDigraph_isAcyclic (C : Type*) : (ioDigraph C).IsAcyclic :=
  isAcyclic_of_level (ioDigraph C) (fun u ↦ u.1.1.card + u.1.2.card) fun h ↦ by
    rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma ioDigraph_adj_iff_insert {C : Type*} [DecidableEq C] (u v : IONode C) :
    (ioDigraph C).Adj u v ↔
      (v.1.2 = u.1.2 ∧ ∃ i ∉ u.1.1, v.1.1 = insert i u.1.1) ∨
      (v.1.1 = u.1.1 ∧ ∃ i ∈ u.1.1, i ∉ u.1.2 ∧ v.1.2 = insert i u.1.2) := by
  constructor
  · rintro ⟨h1, h2, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩
    · have heq2 : v.1.2 = u.1.2 := (Finset.eq_of_subset_of_card_le h2 hc2.le).symm
      have hs : (v.1.1 \ u.1.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1, hc1]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
      have him := Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)
      refine Or.inl ⟨heq2, i, him.2, ?_⟩
      ext x; simp only [Finset.mem_insert]
      refine ⟨fun hx ↦ ?_, by rintro (rfl | hx); exacts [him.1, h1 hx]⟩
      by_cases hxu : x ∈ u.1.1
      · exact Or.inr hxu
      · exact Or.inl (Finset.mem_singleton.mp (hi ▸ Finset.mem_sdiff.mpr ⟨hx, hxu⟩))
    · have heq1 : v.1.1 = u.1.1 := (Finset.eq_of_subset_of_card_le h1 hc1.le).symm
      have hs : (v.1.2 \ u.1.2).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2, hc2]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
      have him := Finset.mem_sdiff.mp (hi ▸ Finset.mem_singleton_self i)
      refine Or.inr ⟨heq1, i, heq1 ▸ v.2 him.1, him.2, ?_⟩
      ext x; simp only [Finset.mem_insert]
      refine ⟨fun hx ↦ ?_, by rintro (rfl | hx); exacts [him.1, h2 hx]⟩
      by_cases hxu : x ∈ u.1.2
      · exact Or.inr hxu
      · exact Or.inl (Finset.mem_singleton.mp (hi ▸ Finset.mem_sdiff.mpr ⟨hx, hxu⟩))
  · rintro (⟨heq2, i, hni, heq1⟩ | ⟨heq1, i, _, hni, heq2⟩)
    · refine ⟨heq1 ▸ Finset.subset_insert _ _, heq2 ▸ Finset.Subset.rfl, Or.inl ⟨?_, ?_⟩⟩
      · rw [heq1, Finset.card_insert_of_notMem hni]
      · rw [heq2]
    · refine ⟨heq1 ▸ Finset.Subset.rfl, heq2 ▸ Finset.subset_insert _ _, Or.inr ⟨?_, ?_⟩⟩
      · rw [heq1]
      · rw [heq2, Finset.card_insert_of_notMem hni]

private lemma ioReach_fst {C : Type*} {X₁ X₂ Y : Finset C}
    (h1 : Y ⊆ X₁) (h2 : Y ⊆ X₂) (h12 : X₁ ⊆ X₂) :
    Relation.ReflTransGen (ioDigraph C).Adj (⟨(X₁, Y), h1⟩ : IONode C)
      (⟨(X₂, Y), h2⟩ : IONode C) := by
  classical
  suffices h : ∀ k (A : Finset C) (hA : Y ⊆ A), A ⊆ X₂ → (X₂ \ A).card ≤ k →
      Relation.ReflTransGen (ioDigraph C).Adj (⟨(A, Y), hA⟩ : IONode C)
        (⟨(X₂, Y), h2⟩ : IONode C) from
    h (X₂ \ X₁).card X₁ h1 h12 le_rfl
  intro k; induction k with
  | zero =>
    intro A hA hAX hk
    have hEmp : X₂ \ A = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq : A = X₂ := Finset.Subset.antisymm hAX (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
    subst heq; exact .refl
  | succ k ih =>
    intro A hA hAX hk
    rcases eq_or_ssubset_of_subset hAX with rfl | hlt
    · exact .refl
    · obtain ⟨i, hiX, hiA⟩ := Finset.exists_of_ssubset hlt
      have hstep : (ioDigraph C).Adj (⟨(A, Y), hA⟩ : IONode C)
          (⟨(insert i A, Y), hA.trans (Finset.subset_insert _ _)⟩ : IONode C) :=
        (ioDigraph_adj_iff_insert _ _).mpr (Or.inl ⟨rfl, i, hiA, rfl⟩)
      have hsub : insert i A ⊆ X₂ := Finset.insert_subset_iff.mpr ⟨hiX, hAX⟩
      have hss : X₂ \ insert i A ⊂ X₂ \ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq ↦
          (Finset.mem_sdiff.mp (heq ▸ Finset.mem_sdiff.mpr ⟨hiX, hiA⟩)).2
            (Finset.mem_insert_self _ _)⟩
      have hcard : (X₂ \ insert i A).card ≤ k := by
        have := Finset.card_lt_card hss; omega
      exact .head hstep (ih (insert i A) _ hsub hcard)

private lemma ioReach_snd {C : Type*} {X Y₁ Y₂ : Finset C}
    (h1 : Y₁ ⊆ X) (h2 : Y₂ ⊆ X) (h12 : Y₁ ⊆ Y₂) :
    Relation.ReflTransGen (ioDigraph C).Adj (⟨(X, Y₁), h1⟩ : IONode C)
      (⟨(X, Y₂), h2⟩ : IONode C) := by
  classical
  suffices h : ∀ k (B : Finset C) (hB : B ⊆ X), B ⊆ Y₂ → (Y₂ \ B).card ≤ k →
      Relation.ReflTransGen (ioDigraph C).Adj (⟨(X, B), hB⟩ : IONode C)
        (⟨(X, Y₂), h2⟩ : IONode C) from
    h (Y₂ \ Y₁).card Y₁ h1 h12 le_rfl
  intro k; induction k with
  | zero =>
    intro B hB hBY hk
    have hEmp : Y₂ \ B = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq : B = Y₂ := Finset.Subset.antisymm hBY (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
    subst heq; exact .refl
  | succ k ih =>
    intro B hB hBY hk
    rcases eq_or_ssubset_of_subset hBY with rfl | hlt
    · exact .refl
    · obtain ⟨i, hiY, hiB⟩ := Finset.exists_of_ssubset hlt
      have hiX : i ∈ X := h2 hiY
      have hstep : (ioDigraph C).Adj (⟨(X, B), hB⟩ : IONode C)
          (⟨(X, insert i B), Finset.insert_subset_iff.mpr ⟨hiX, hB⟩⟩ : IONode C) :=
        (ioDigraph_adj_iff_insert _ _).mpr (Or.inr ⟨rfl, i, hiX, hiB, rfl⟩)
      have hsub : insert i B ⊆ Y₂ := Finset.insert_subset_iff.mpr ⟨hiY, hBY⟩
      have hss : Y₂ \ insert i B ⊂ Y₂ \ B := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _), fun heq ↦
          (Finset.mem_sdiff.mp (heq ▸ Finset.mem_sdiff.mpr ⟨hiY, hiB⟩)).2
            (Finset.mem_insert_self _ _)⟩
      have hcard : (Y₂ \ insert i B).card ≤ k := by
        have := Finset.card_lt_card hss; omega
      exact .head hstep (ih (insert i B) _ hsub hcard)

/-- For every finite nonempty type `C`, `(ioDigraph C, ioSource C, ioSink C)` is reduced. -/
theorem isReduced_ioDigraph {C : Type*} [Fintype C] [Nonempty C] :
    IsReduced (ioDigraph C) (ioSource C) (ioSink C) := by
  classical
  refine isReduced_of_reach (ioDigraph_isAcyclic C) (fun h ↦ ?_) fun u ↦ ?_
  · exact Finset.univ_nonempty.ne_empty (congrArg (fun p : IONode C ↦ p.1.1) h).symm
  · refine ⟨(ioReach_fst (Finset.empty_subset _) (Finset.empty_subset u.1.1)
        (Finset.empty_subset _)).trans
      (ioReach_snd (Finset.empty_subset u.1.1) u.2 (Finset.empty_subset _)),
      (ioReach_fst u.2 (u.2.trans (Finset.subset_univ _)) (Finset.subset_univ _)).trans
      (ioReach_snd (u.2.trans (Finset.subset_univ _)) Finset.Subset.rfl (Finset.subset_univ _))⟩

/-- The interval order network $D_{\mathrm{IO}}^{\mathcal{C}}$ has `3 ^ Fintype.card C` nodes. -/
theorem card_ioNode {C : Type*} [Fintype C] :
    Fintype.card (IONode C) = 3 ^ Fintype.card C := by
  classical
  have heqv : IONode C ≃ (C → Fin 3) :=
    { toFun := fun u c ↦ if c ∈ u.1.2 then 0 else if c ∈ u.1.1 then 1 else 2
      invFun := fun f ↦ ⟨(Finset.univ.filter (fun c ↦ f c ≠ 2),
          Finset.univ.filter (fun c ↦ f c = 0)), fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega⟩
      left_inv := fun u ↦ Subtype.ext (Prod.ext
        (Finset.ext fun c ↦ by
          by_cases h2 : c ∈ u.1.2 <;> by_cases h1 : c ∈ u.1.1
          · simp [h2, h1]
          · exact absurd (u.2 h2) h1
          · simp [h2, h1]
          · simp [h2, h1])
        (Finset.ext fun c ↦ by by_cases h2 : c ∈ u.1.2 <;> by_cases h1 : c ∈ u.1.1 <;>
          simp [h2, h1]))
      right_inv := fun f ↦ funext fun c ↦ by
        have hfc : f c = 0 ∨ f c = 1 ∨ f c = 2 := by omega
        rcases hfc with h | h | h <;> simp [h] }
  rw [Fintype.card_congr heqv, Fintype.card_fun, Fintype.card_fin]

/-- Exact in-degree formula `(ioDigraph C).inDegree (X, Y) = X.card`. -/
theorem inDegree_ioDigraph {C : Type*} [Fintype C] (u : IONode C) :
    (ioDigraph C).inDegree u = u.1.1.card := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have hmem : ∀ w : IONode C, (ioDigraph C).Adj w u →
      (w.1.2 = u.1.2 → (u.1.1 \ w.1.1).Nonempty) ∧
      (w.1.2 ≠ u.1.2 → (u.1.2 \ w.1.2).Nonempty) := fun w hw ↦ by
    rw [ioDigraph_adj_iff_insert] at hw
    rcases hw with ⟨heq2, i, hni, heq1⟩ | ⟨_, i, _, hni, heq2⟩
    · refine ⟨fun _ ↦ ⟨i, Finset.mem_sdiff.mpr ⟨heq1 ▸ Finset.mem_insert_self _ _, hni⟩⟩,
        fun h ↦ absurd heq2.symm h⟩
    · refine ⟨fun h ↦ absurd (h.symm ▸ heq2 ▸ Finset.mem_insert_self i _) hni,
        fun _ ↦ ⟨i, Finset.mem_sdiff.mpr ⟨heq2 ▸ Finset.mem_insert_self _ _, hni⟩⟩⟩
  let f : ∀ w ∈ Finset.univ.filter (fun w : IONode C ↦ (ioDigraph C).Adj w u), C := fun w hw ↦
    if h2 : w.1.2 = u.1.2 then ((hmem w (Finset.mem_filter.mp hw).2).1 h2).choose
    else ((hmem w (Finset.mem_filter.mp hw).2).2 h2).choose
  refine Finset.card_bij f ?_ ?_ ?_
  · intro w hw
    dsimp only [f]; split_ifs with h2
    · exact (Finset.mem_sdiff.mp ((hmem w (Finset.mem_filter.mp hw).2).1 h2).choose_spec).1
    · exact u.2 (Finset.mem_sdiff.mp ((hmem w (Finset.mem_filter.mp hw).2).2 h2).choose_spec).1
  · intro w₁ hw₁ w₂ hw₂ heq
    have hadj₁ := (Finset.mem_filter.mp hw₁).2
    have hadj₂ := (Finset.mem_filter.mp hw₂).2
    have hprop : ∀ w hw (hadj : (ioDigraph C).Adj w u),
        (w.1.2 = u.1.2 → f w hw ∈ u.1.1 \ w.1.1 ∧ f w hw ∉ u.1.2 ∧
          u.1.1 = insert (f w hw) w.1.1) ∧
        (w.1.2 ≠ u.1.2 → f w hw ∈ u.1.2 \ w.1.2 ∧ f w hw ∈ u.1.2 ∧
          w.1.1 = u.1.1 ∧ u.1.2 = insert (f w hw) w.1.2) := by
      intro w hw hadj
      rw [ioDigraph_adj_iff_insert] at hadj
      constructor
      · intro h2
        have hspec := Finset.mem_sdiff.mp ((hmem w (Finset.mem_filter.mp hw).2).1 h2).choose_spec
        have hfdef : f w hw = ((hmem w (Finset.mem_filter.mp hw).2).1 h2).choose := by
          dsimp only [f]; simp [h2]
        rw [← hfdef] at hspec
        rcases hadj with ⟨_, i, hni, heq1⟩ | ⟨_, i, _, hni, heq2⟩
        · have hfi : f w hw = i := by
            have := hspec.1; rw [heq1, Finset.mem_insert] at this
            exact this.resolve_right hspec.2
          refine ⟨Finset.mem_sdiff.mpr hspec, fun hm ↦ hspec.2 (w.2 (h2 ▸ hm)), hfi ▸ heq1⟩
        · exact absurd (h2.symm ▸ heq2 ▸ Finset.mem_insert_self i _) hni
      · intro h2
        have hspec := Finset.mem_sdiff.mp ((hmem w (Finset.mem_filter.mp hw).2).2 h2).choose_spec
        have hfdef : f w hw = ((hmem w (Finset.mem_filter.mp hw).2).2 h2).choose := by
          dsimp only [f]; simp [h2]
        rw [← hfdef] at hspec
        rcases hadj with ⟨heq2, _⟩ | ⟨heq1, i, _, hni, heq2⟩
        · exact absurd heq2.symm h2
        · have hfi : f w hw = i := by
            have := hspec.1; rw [heq2, Finset.mem_insert] at this
            exact this.resolve_right hspec.2
          exact ⟨Finset.mem_sdiff.mpr hspec, hspec.1, heq1.symm, hfi ▸ heq2⟩
    by_cases h2₁ : w₁.1.2 = u.1.2 <;> by_cases h2₂ : w₂.1.2 = u.1.2
    · have p1 := (hprop w₁ hw₁ hadj₁).1 h2₁; have p2 := (hprop w₂ hw₂ hadj₂).1 h2₂
      apply Subtype.ext; apply Prod.ext
      · have h1 : u.1.1.erase (f w₁ hw₁) = w₁.1.1 := by
          rw [p1.2.2, Finset.erase_insert (Finset.mem_sdiff.mp p1.1).2]
        have h2 : u.1.1.erase (f w₂ hw₂) = w₂.1.1 := by
          rw [p2.2.2, Finset.erase_insert (Finset.mem_sdiff.mp p2.1).2]
        rw [← h1, ← h2, heq]
      · exact h2₁.trans h2₂.symm
    · have p1 := (hprop w₁ hw₁ hadj₁).1 h2₁; have p2 := (hprop w₂ hw₂ hadj₂).2 h2₂
      exact absurd (heq ▸ p2.2.1) p1.2.1
    · have p1 := (hprop w₁ hw₁ hadj₁).2 h2₁; have p2 := (hprop w₂ hw₂ hadj₂).1 h2₂
      exact absurd (heq.symm ▸ p1.2.1) p2.2.1
    · have p1 := (hprop w₁ hw₁ hadj₁).2 h2₁; have p2 := (hprop w₂ hw₂ hadj₂).2 h2₂
      apply Subtype.ext; apply Prod.ext
      · exact p1.2.2.1.trans p2.2.2.1.symm
      · have h1 : u.1.2.erase (f w₁ hw₁) = w₁.1.2 := by
          rw [p1.2.2.2, Finset.erase_insert (Finset.mem_sdiff.mp p1.1).2]
        have h2 : u.1.2.erase (f w₂ hw₂) = w₂.1.2 := by
          rw [p2.2.2.2, Finset.erase_insert (Finset.mem_sdiff.mp p2.1).2]
        rw [← h1, ← h2, heq]
  · intro i hi
    by_cases hi2 : i ∈ u.1.2
    · let w : IONode C := ⟨(u.1.1, u.1.2.erase i), (Finset.erase_subset i u.1.2).trans u.2⟩
      have hadj : (ioDigraph C).Adj w u := by
        rw [ioDigraph_adj_iff_insert]
        exact Or.inr ⟨rfl, i, hi, Finset.notMem_erase i _, (Finset.insert_erase hi2).symm⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have hne : w.1.2 ≠ u.1.2 := fun h ↦ by
        have him : i ∈ w.1.2 := h.symm ▸ hi2
        exact Finset.notMem_erase i u.1.2 him
      have hspec := Finset.mem_sdiff.mp ((hmem w hadj).2 hne).choose_spec
      have hfdef : f w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩) =
          ((hmem w hadj).2 hne).choose := by
        dsimp only [f]; simp [hne]
      rw [hfdef]
      by_contra hne_i
      exact hspec.2 (Finset.mem_erase.mpr ⟨hne_i, hspec.1⟩)
    · let w : IONode C := ⟨(u.1.1.erase i, u.1.2), Finset.subset_erase.mpr ⟨u.2, hi2⟩⟩
      have hadj : (ioDigraph C).Adj w u := by
        rw [ioDigraph_adj_iff_insert]
        exact Or.inl ⟨rfl, i, Finset.notMem_erase i _, (Finset.insert_erase hi).symm⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have heq2 : w.1.2 = u.1.2 := rfl
      have hspec := Finset.mem_sdiff.mp ((hmem w hadj).1 heq2).choose_spec
      have hfdef : f w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩) =
          ((hmem w hadj).1 heq2).choose := by
        dsimp only [f]; simp [heq2]
      rw [hfdef]
      by_contra hne_i
      exact hspec.2 (Finset.mem_erase.mpr ⟨hne_i, hspec.1⟩)

/-- Exact out-degree formula `(ioDigraph C).outDegree (X, Y) = (Finset.univ \ Y).card`. -/
theorem outDegree_ioDigraph {C : Type*} [Fintype C] [DecidableEq C] (u : IONode C) :
    (ioDigraph C).outDegree u = (Finset.univ \ u.1.2).card := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hmem : ∀ v : IONode C, (ioDigraph C).Adj u v →
      (v.1.2 = u.1.2 → (v.1.1 \ u.1.1).Nonempty) ∧
      (v.1.2 ≠ u.1.2 → (v.1.2 \ u.1.2).Nonempty) := fun v hv ↦ by
    rw [ioDigraph_adj_iff_insert] at hv
    rcases hv with ⟨heq2, i, hni, heq1⟩ | ⟨_, i, _, hni, heq2⟩
    · refine ⟨fun _ ↦ ⟨i, Finset.mem_sdiff.mpr ⟨heq1 ▸ Finset.mem_insert_self _ _, hni⟩⟩,
        fun h ↦ absurd heq2 h⟩
    · refine ⟨fun h ↦ absurd (h ▸ heq2 ▸ Finset.mem_insert_self i _) hni,
        fun _ ↦ ⟨i, Finset.mem_sdiff.mpr ⟨heq2 ▸ Finset.mem_insert_self _ _, hni⟩⟩⟩
  let f : ∀ v ∈ Finset.univ.filter (fun v : IONode C ↦ (ioDigraph C).Adj u v), C := fun v hv ↦
    if h2 : v.1.2 = u.1.2 then ((hmem v (Finset.mem_filter.mp hv).2).1 h2).choose
    else ((hmem v (Finset.mem_filter.mp hv).2).2 h2).choose
  refine Finset.card_bij f ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]; split_ifs with h2
    · intro hm
      exact (Finset.mem_sdiff.mp ((hmem v (Finset.mem_filter.mp hv).2).1 h2).choose_spec).2
        (u.2 hm)
    · exact (Finset.mem_sdiff.mp ((hmem v (Finset.mem_filter.mp hv).2).2 h2).choose_spec).2
  · intro v₁ hv₁ v₂ hv₂ heq
    have hadj₁ := (Finset.mem_filter.mp hv₁).2
    have hadj₂ := (Finset.mem_filter.mp hv₂).2
    have hprop : ∀ v hv (hadj : (ioDigraph C).Adj u v),
        (v.1.2 = u.1.2 → f v hv ∉ u.1.1 ∧ v.1.1 = insert (f v hv) u.1.1) ∧
        (v.1.2 ≠ u.1.2 → f v hv ∈ u.1.1 ∧ v.1.1 = u.1.1 ∧ v.1.2 = insert (f v hv) u.1.2) := by
      intro v hv hadj
      rw [ioDigraph_adj_iff_insert] at hadj
      constructor
      · intro h2
        have hspec := Finset.mem_sdiff.mp ((hmem v (Finset.mem_filter.mp hv).2).1 h2).choose_spec
        have hfdef : f v hv = ((hmem v (Finset.mem_filter.mp hv).2).1 h2).choose := by
          dsimp only [f]; simp [h2]
        rw [← hfdef] at hspec
        rcases hadj with ⟨_, i, hni, heq1⟩ | ⟨_, i, _, hni, heq2⟩
        · have hfi : f v hv = i := by
            have := hspec.1; rw [heq1, Finset.mem_insert] at this
            exact this.resolve_right hspec.2
          exact ⟨hspec.2, hfi ▸ heq1⟩
        · exact absurd (h2 ▸ heq2 ▸ Finset.mem_insert_self i _) hni
      · intro h2
        have hspec := Finset.mem_sdiff.mp ((hmem v (Finset.mem_filter.mp hv).2).2 h2).choose_spec
        have hfdef : f v hv = ((hmem v (Finset.mem_filter.mp hv).2).2 h2).choose := by
          dsimp only [f]; simp [h2]
        rw [← hfdef] at hspec
        rcases hadj with ⟨heq2, _⟩ | ⟨heq1, i, hi1, hni, heq2⟩
        · exact absurd heq2 h2
        · have hfi : f v hv = i := by
            have := hspec.1; rw [heq2, Finset.mem_insert] at this
            exact this.resolve_right hspec.2
          exact ⟨hfi ▸ hi1, heq1, hfi ▸ heq2⟩
    by_cases h2₁ : v₁.1.2 = u.1.2 <;> by_cases h2₂ : v₂.1.2 = u.1.2
    · have p1 := (hprop v₁ hv₁ hadj₁).1 h2₁; have p2 := (hprop v₂ hv₂ hadj₂).1 h2₂
      exact Subtype.ext (Prod.ext (by rw [p1.2, p2.2, heq]) (h2₁.trans h2₂.symm))
    · have p1 := (hprop v₁ hv₁ hadj₁).1 h2₁; have p2 := (hprop v₂ hv₂ hadj₂).2 h2₂
      exact absurd (heq ▸ p2.1) p1.1
    · have p1 := (hprop v₁ hv₁ hadj₁).2 h2₁; have p2 := (hprop v₂ hv₂ hadj₂).1 h2₂
      exact absurd (heq.symm ▸ p1.1) p2.1
    · have p1 := (hprop v₁ hv₁ hadj₁).2 h2₁; have p2 := (hprop v₂ hv₂ hadj₂).2 h2₂
      exact Subtype.ext (Prod.ext (p1.2.1.trans p2.2.1.symm) (by rw [p1.2.2, p2.2.2, heq]))
  · intro i hi
    rw [Finset.mem_sdiff] at hi
    by_cases hi1 : i ∈ u.1.1
    · let v : IONode C := ⟨(u.1.1, insert i u.1.2), Finset.insert_subset_iff.mpr ⟨hi1, u.2⟩⟩
      have hadj : (ioDigraph C).Adj u v := by
        rw [ioDigraph_adj_iff_insert]; exact Or.inr ⟨rfl, i, hi1, hi.2, rfl⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have hne : v.1.2 ≠ u.1.2 := fun h ↦ hi.2 (h ▸ Finset.mem_insert_self i _)
      have hspec := Finset.mem_sdiff.mp ((hmem v hadj).2 hne).choose_spec
      have hfdef : f v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩) =
          ((hmem v hadj).2 hne).choose := by
        dsimp only [f]; simp [hne]
      rw [hfdef]
      exact (Finset.mem_insert.mp hspec.1).resolve_right hspec.2
    · let v : IONode C := ⟨(insert i u.1.1, u.1.2), u.2.trans (Finset.subset_insert _ _)⟩
      have hadj : (ioDigraph C).Adj u v := by
        rw [ioDigraph_adj_iff_insert]; exact Or.inl ⟨rfl, i, hi1, rfl⟩
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have heq2 : v.1.2 = u.1.2 := rfl
      have hspec := Finset.mem_sdiff.mp ((hmem v hadj).1 heq2).choose_spec
      have hfdef : f v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩) =
          ((hmem v hadj).1 heq2).choose := by
        dsimp only [f]; simp [heq2]
      rw [hfdef]
      exact (Finset.mem_insert.mp hspec.1).resolve_right hspec.2

theorem redInDeg_ioDigraph {C : Type*} [Fintype C] [Nonempty C] (u : IONode C) :
    redInDeg (ioDigraph C) (ioSource C) (ioSink C) u = u.1.1.card := by
  rw [redInDeg_eq_inDegree_of_isReduced isReduced_ioDigraph u, inDegree_ioDigraph]

theorem redOutDeg_ioDigraph {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] (u : IONode C) :
    redOutDeg (ioDigraph C) (ioSource C) (ioSink C) u = (Finset.univ \ u.1.2).card := by
  rw [redOutDeg_eq_outDegree_of_isReduced isReduced_ioDigraph u, outDegree_ioDigraph]

/-- The interval order network $D_{\mathrm{IO}}^{\mathcal{C}}$ has
`2 * Fintype.card C * 3 ^ (Fintype.card C - 1)` arcs. -/
theorem card_arc_ioDigraph {C : Type*} [Fintype C] :
    Fintype.card (Arc (ioDigraph C)) = 2 * Fintype.card C * 3 ^ (Fintype.card C - 1) := by
  classical
  have h1 : Fintype.card (Arc (ioDigraph C)) =
      Fintype.card (Σ u : IONode C, {v : IONode C // (ioDigraph C).Adj u v}) :=
    Fintype.card_congr
      { toFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨u, ⟨v, h⟩⟩
        invFun := fun ⟨u, ⟨v, h⟩⟩ ↦ ⟨⟨u, v⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [h1, Fintype.card_sigma]
  have hout : ∀ u : IONode C, Fintype.card {v : IONode C // (ioDigraph C).Adj u v} =
      (Finset.univ \ u.1.2).card := fun u ↦ by
    rw [← outDegree_ioDigraph u, Digraph.outDegree_eq_card_filter, Fintype.card_subtype]
  have hswap : ∀ u : IONode C,
      (Finset.univ \ u.1.2).card = ∑ i : C, (if i ∉ u.1.2 then 1 else 0) := fun u ↦ by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  simp_rw [hout, hswap]
  rw [Finset.sum_comm]
  have hfib : ∀ i : C, (∑ u : IONode C, (if i ∉ u.1.2 then 1 else 0)) =
      2 * 3 ^ (Fintype.card C - 1) := fun i ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype]
    have heqv : {u : IONode C // i ∉ u.1.2} ≃ Bool × ({c : C // c ≠ i} → Fin 3) :=
      { toFun := fun ⟨u, hi⟩ ↦
          ⟨decide (i ∈ u.1.1), fun c ↦ if c.1 ∈ u.1.2 then 0 else if c.1 ∈ u.1.1 then 1 else 2⟩
        invFun := fun ⟨b, g⟩ ↦
          ⟨⟨(Finset.univ.filter (fun c ↦
              if hci : c = i then b = true else g ⟨c, hci⟩ ≠ 2),
            Finset.univ.filter (fun c ↦ ∃ hci : c ≠ i, g ⟨c, hci⟩ = 0)),
            fun c hc ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
              obtain ⟨hci, hg⟩ := hc
              simp [hci, hg]⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
               rintro ⟨hci, _⟩; exact hci rfl⟩
        left_inv := fun ⟨u, hi⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext
          (Finset.ext fun c ↦ by
            by_cases hci : c = i
            · subst hci; simp
            · by_cases h2 : c ∈ u.1.2 <;> by_cases h1 : c ∈ u.1.1
              · simp [hci, h2, h1]
              · exact absurd (u.2 h2) h1
              · simp [hci, h2, h1]
              · simp [hci, h2, h1])
          (Finset.ext fun c ↦ by
            by_cases hci : c = i
            · subst hci; simp [hi]
            · by_cases h2 : c ∈ u.1.2 <;> by_cases h1 : c ∈ u.1.1 <;> simp [hci, h2, h1])))
        right_inv := fun ⟨b, g⟩ ↦ Prod.ext
          (by cases b <;> simp)
          (funext fun ⟨c, hci⟩ ↦ by
            have hgc : g ⟨c, hci⟩ = 0 ∨ g ⟨c, hci⟩ = 1 ∨ g ⟨c, hci⟩ = 2 := by omega
            rcases hgc with h | h | h <;> simp [hci, h]) }
    rw [Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma no_deg_one_one_ioDigraph {C : Type*} [Fintype C]
    (hC : 3 ≤ Fintype.card C) (u : IONode C) :
    ¬ (redInDeg (ioDigraph C) (ioSource C) (ioSink C) u = 1 ∧
      redOutDeg (ioDigraph C) (ioSource C) (ioSink C) u = 1) := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  rw [redInDeg_ioDigraph, redOutDeg_ioDigraph]
  rintro ⟨hin, hout⟩
  have hc1 : u.1.2.card ≤ u.1.1.card := Finset.card_le_card u.2
  have hc2 : (Finset.univ \ u.1.2).card + u.1.2.card = Fintype.card C := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : u.1.2.card ≤ Fintype.card C := Finset.card_le_univ _
    omega
  omega

/-- For `3 ≤ Fintype.card C`, every corridor of `ioDigraph C` is a singleton `{a}`. -/
theorem ncard_corridor_ioDigraph {C : Type*} [Fintype C]
    (hC : 3 ≤ Fintype.card C) {K : Set (Arc (ioDigraph C))}
    (hK : IsCorridor (ioDigraph C) (ioSource C) (ioSink C) K) : K.ncard = 1 := by
  obtain ⟨_, _, hKb⟩ := hK
  obtain ⟨_, _, hcard⟩ := isCorridorBetween_singleton_of_no_deg_one_one (ioDigraph_isAcyclic C)
    (no_deg_one_one_ioDigraph hC) hKb
  exact hcard

theorem corridorOf_ioDigraph {C : Type*} [Fintype C]
    (hC : 3 ≤ Fintype.card C) (a : Arc (ioDigraph C)) :
    corridorOf (ioDigraph C) (ioSource C) (ioSink C) a = {a} ∧
      corridorInit (ioDigraph C) (ioSource C) (ioSink C) a = a.1.1 ∧
      corridorTerm (ioDigraph C) (ioSource C) (ioSink C) a = a.1.2 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  exact corridorOf_singleton_of_no_deg_one_one (ioDigraph_isAcyclic C)
    (no_deg_one_one_ioDigraph hC) (isReduced_ioDigraph.2 a)

/-- On `Fin 2`, `ioDigraph (Fin 2)` has `9` nodes, `12` arcs, and flow polytope of affine dimension
`4`. -/
theorem fig_int_order_fin2 :
    Fintype.card (IONode (Fin 2)) = 9 ∧
      Fintype.card (Arc (ioDigraph (Fin 2))) = 12 ∧
      Convex.affineDim (flowPolytope (ioDigraph (Fin 2)) (ioSource (Fin 2)) (ioSink (Fin 2))) =
        4 := by
  have hnodes : Fintype.card (IONode (Fin 2)) = 9 := by rw [card_ioNode]; decide
  have harcs : Fintype.card (Arc (ioDigraph (Fin 2))) = 12 := by rw [card_arc_ioDigraph]; decide
  let u1 : IONode (Fin 2) := ⟨({0}, ∅), Finset.empty_subset _⟩
  let u2 : IONode (Fin 2) := ⟨(Finset.univ, ∅), Finset.empty_subset _⟩
  let u3 : IONode (Fin 2) := ⟨(Finset.univ, {0}), Finset.subset_univ _⟩
  have h01 : (ioDigraph (Fin 2)).Adj (ioSource (Fin 2)) u1 := by rw [ioDigraph_adj]; decide
  have h12 : (ioDigraph (Fin 2)).Adj u1 u2 := by rw [ioDigraph_adj]; decide
  have h23 : (ioDigraph (Fin 2)).Adj u2 u3 := by rw [ioDigraph_adj]; decide
  have h34 : (ioDigraph (Fin 2)).Adj u3 (ioSink (Fin 2)) := by rw [ioDigraph_adj]; decide
  let q : ArrowWalk (ioDigraph (Fin 2)).AdjHom (ioSource (Fin 2)) (ioSink (Fin 2)) :=
    ((((ArrowWalk.nil (ioSource (Fin 2))).cons ⟨h01⟩).cons ⟨h12⟩).cons ⟨h23⟩).cons ⟨h34⟩
  have hst : ioSource (Fin 2) ≠ ioSink (Fin 2) := by decide
  have hP := isSTPath_arcSetOfWalk (ioDigraph_isAcyclic (Fin 2)) hst q
  have hdim' := affineDim_flowPolytope_eq (ioDigraph_isAcyclic (Fin 2)) ⟨arcSetOfWalk q, hP⟩
  have hred := isReduced_ioDigraph (C := Fin 2)
  have hA : (redArcs (ioDigraph (Fin 2)) (ioSource (Fin 2)) (ioSink (Fin 2))).ncard = 12 := by
    rw [show redArcs (ioDigraph (Fin 2)) (ioSource (Fin 2)) (ioSink (Fin 2)) = Set.univ from
      Set.eq_univ_of_forall hred.2, Set.ncard_univ, Nat.card_eq_fintype_card, harcs]
  have hN : (redNodes (ioDigraph (Fin 2)) (ioSource (Fin 2)) (ioSink (Fin 2))).ncard = 9 := by
    rw [show redNodes (ioDigraph (Fin 2)) (ioSource (Fin 2)) (ioSink (Fin 2)) = Set.univ from
      Set.eq_univ_of_forall hred.1, Set.ncard_univ, Nat.card_eq_fintype_card, hnodes]
  rw [hA, hN] at hdim'
  exact ⟨hnodes, harcs, by omega⟩

/-! ### Bad arcs and facet characterization on $D_{\mathrm{IO}}^{\mathcal{C}}$ -/

/-- The four families of non-facet ("bad") arcs of $D_{\mathrm{IO}}^{\mathcal{C}}$ for
`|C| ≥ 3`:
`((\emptyset,\emptyset), (\{i\},\emptyset))`,
`((\{i\},\emptyset), (\{i\},\{i\}))`,
`((C\setminus\{i\},C\setminus\{i\}), (C,C\setminus\{i\}))`, and
`((C,C\setminus\{i\}), (C,C))`. -/
def IsIOBadArc (C : Type*) [Fintype C] [DecidableEq C] (a : Arc (ioDigraph C)) : Prop :=
  ∃ i : C,
    (a.1.1.1 = (∅, ∅) ∧ a.1.2.1 = ({i}, ∅)) ∨
    (a.1.1.1 = ({i}, ∅) ∧ a.1.2.1 = ({i}, {i})) ∨
    (a.1.1.1 = (Finset.univ \ {i}, Finset.univ \ {i}) ∧
      a.1.2.1 = (Finset.univ, Finset.univ \ {i})) ∨
    (a.1.1.1 = (Finset.univ, Finset.univ \ {i}) ∧
      a.1.2.1 = (Finset.univ, Finset.univ))

lemma isIOBadArc_def (C : Type*) [Fintype C] [DecidableEq C] (a : Arc (ioDigraph C)) :
    IsIOBadArc C a =
      (∃ i : C,
        (a.1.1.1 = (∅, ∅) ∧ a.1.2.1 = ({i}, ∅)) ∨
        (a.1.1.1 = ({i}, ∅) ∧ a.1.2.1 = ({i}, {i})) ∨
        (a.1.1.1 = (Finset.univ \ {i}, Finset.univ \ {i}) ∧
          a.1.2.1 = (Finset.univ, Finset.univ \ {i})) ∨
        (a.1.1.1 = (Finset.univ, Finset.univ \ {i}) ∧
          a.1.2.1 = (Finset.univ, Finset.univ))) := rfl

lemma isBadArc_ioDigraph_iff {C : Type*} [Fintype C] [DecidableEq C]
    (a : Arc (ioDigraph C)) :
    IsIOBadArc C a ↔ (Finset.univ \ a.1.1.1.2).card ≤ 1 ∨ a.1.2.1.1.card ≤ 1 := by
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · right; rw [h2]; simp
    · right; rw [h2]; simp
    · left; rw [h1]; simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ {i})]
    · left; rw [h1]; simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ {i})]
  · rintro (hbad | hbad)
    · have hadj := a.2
      rw [ioDigraph_adj_iff_insert] at hadj
      have hge1 : 1 ≤ (Finset.univ \ a.1.1.1.2).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        rcases hadj with ⟨heq2, i, hni, heq1⟩ | ⟨heq1, i, _, hni, heq2⟩
        · have hle : a.1.1.1.2.card ≤ a.1.1.1.1.card := Finset.card_le_card a.1.1.2
          have hi1 : a.1.1.1.1.card + 1 ≤ Fintype.card C := by
            rw [← Finset.card_insert_of_notMem hni, ← heq1]; exact Finset.card_le_univ _
          omega
        · have hle : a.1.1.1.2.card + 1 ≤ Fintype.card C := by
            rw [← Finset.card_insert_of_notMem hni, ← heq2]; exact Finset.card_le_univ _
          omega
      have hcard1 : (Finset.univ \ a.1.1.1.2).card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
      have ha12 : a.1.1.1.2 = Finset.univ \ {i} := by
        have hss := Finset.sdiff_sdiff_eq_self (Finset.subset_univ a.1.1.1.2)
        rw [← hss, hi]
      refine ⟨i, ?_⟩
      rcases hadj with ⟨heq2, j, hnj, heq1⟩ | ⟨heq1, j, hj1, hnj, heq2⟩
      · have hji : j = i := by
          by_contra hne
          have hjmem : j ∈ Finset.univ \ a.1.1.1.2 :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hj2 ↦ hnj (a.1.1.2 hj2)⟩
          rw [hi, Finset.mem_singleton] at hjmem; exact hne hjmem
        subst hji
        have ha11 : a.1.1.1.1 = Finset.univ \ {j} := by
          refine Finset.Subset.antisymm (fun x hx ↦ ?_) (ha12 ▸ a.1.1.2)
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨Finset.mem_univ x, fun hxj ↦ hnj (hxj ▸ hx)⟩
        have ha21 : a.1.2.1.1 = Finset.univ := by
          rw [heq1, ha11]; ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_singleton, true_and, iff_true]
          exact em (x = j)
        right; right; left
        exact ⟨Prod.ext ha11 ha12, Prod.ext ha21 (heq2.trans ha12)⟩
      · have hji : j = i := by
          have hjmem : j ∈ Finset.univ \ a.1.1.1.2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnj⟩
          rw [hi, Finset.mem_singleton] at hjmem; exact hjmem
        subst hji
        have ha11 : a.1.1.1.1 = Finset.univ := by
          rw [Finset.eq_univ_iff_forall]; intro x
          by_cases hxj : x = j
          · exact hxj ▸ hj1
          · exact a.1.1.2 (ha12 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
              Finset.notMem_singleton.mpr hxj⟩)
        have ha22 : a.1.2.1.2 = Finset.univ := by
          rw [heq2, ha12]; ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_singleton, true_and, iff_true]
          exact em (x = j)
        right; right; right
        exact ⟨Prod.ext ha11 ha12, Prod.ext (heq1.trans ha11) ha22⟩
    · have hadj := a.2
      rw [ioDigraph_adj_iff_insert] at hadj
      have hge1 : 1 ≤ a.1.2.1.1.card := by
        rcases hadj with ⟨_, i, hni, heq1⟩ | ⟨heq1, i, hi1, _, _⟩
        · rw [heq1, Finset.card_insert_of_notMem hni]; omega
        · rw [heq1]; exact Finset.card_pos.mpr ⟨i, hi1⟩
      have hcard1 : a.1.2.1.1.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨i, ?_⟩
      rcases hadj with ⟨heq2, j, hnj, heq1⟩ | ⟨heq1, j, hj1, hnj, heq2⟩
      · have hji : j = i := by
          have hjmem : j ∈ a.1.2.1.1 := heq1 ▸ Finset.mem_insert_self j _
          rw [hi, Finset.mem_singleton] at hjmem; exact hjmem
        subst hji
        have ha11 : a.1.1.1.1 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          have hxmem : x ∈ a.1.2.1.1 := heq1 ▸ Finset.mem_insert_of_mem hx
          rw [hi, Finset.mem_singleton] at hxmem; subst hxmem; exact hnj hx
        have ha12 : a.1.1.1.2 = ∅ := Finset.subset_empty.mp (ha11 ▸ a.1.1.2)
        left; exact ⟨Prod.ext ha11 ha12, Prod.ext hi (heq2.trans ha12)⟩
      · have ha11 : a.1.1.1.1 = {i} := heq1.symm.trans hi
        have hji : j = i := by
          have := ha11 ▸ hj1; simpa using this
        subst hji
        have ha12 : a.1.1.1.2 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          have hxi : x = j := by have := ha11 ▸ a.1.1.2 hx; simpa using this
          exact hnj (hxi ▸ hx)
        have ha22 : a.1.2.1.2 = {j} := by rw [heq2, ha12]; ext x; simp
        right; left; exact ⟨Prod.ext ha11 ha12, Prod.ext hi ha22⟩

private lemma exists_two_stPaths_ioDigraph {C : Type*} [Fintype C] (hC : 3 ≤ Fintype.card C) :
    ∃ P Q : Set (Arc (ioDigraph C)),
      IsSTPath (ioDigraph C) (ioSource C) (ioSink C) P ∧
      IsSTPath (ioDigraph C) (ioSource C) (ioSink C) Q ∧ P ≠ Q := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c₁, c₂, hcne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card C)
  let u₁ : IONode C := ⟨({c₁}, ∅), Finset.empty_subset _⟩
  let u₂ : IONode C := ⟨({c₂}, ∅), Finset.empty_subset _⟩
  have h1 : (ioDigraph C).Adj (ioSource C) u₁ := by
    rw [ioDigraph_adj_iff_insert]; exact Or.inl ⟨rfl, c₁, Finset.notMem_empty _, rfl⟩
  have h2 : (ioDigraph C).Adj (ioSource C) u₂ := by
    rw [ioDigraph_adj_iff_insert]; exact Or.inl ⟨rfl, c₂, Finset.notMem_empty _, rfl⟩
  obtain ⟨q₁ : ArrowWalk (ioDigraph C).AdjHom u₁ (ioSink C)⟩ :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
      ((ioReach_fst (Finset.empty_subset {c₁}) (Finset.empty_subset Finset.univ)
          (Finset.subset_univ _)).trans
        (ioReach_snd (Finset.empty_subset Finset.univ) Finset.Subset.rfl (Finset.empty_subset _)))
  obtain ⟨q₂ : ArrowWalk (ioDigraph C).AdjHom u₂ (ioSink C)⟩ :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
      ((ioReach_fst (Finset.empty_subset {c₂}) (Finset.empty_subset Finset.univ)
          (Finset.subset_univ _)).trans
        (ioReach_snd (Finset.empty_subset Finset.univ) Finset.Subset.rfl (Finset.empty_subset _)))
  let w₁ : ArrowWalk (ioDigraph C).AdjHom (ioSource C) (ioSink C) :=
    ((ArrowWalk.nil (ioSource C)).cons ⟨h1⟩).comp q₁
  let w₂ : ArrowWalk (ioDigraph C).AdjHom (ioSource C) (ioSink C) :=
    ((ArrowWalk.nil (ioSource C)).cons ⟨h2⟩).comp q₂
  have hst : ioSource C ≠ ioSink C := fun h ↦
    Finset.univ_nonempty.ne_empty (congrArg (fun p : IONode C ↦ p.1.1) h).symm
  refine ⟨arcSetOfWalk w₁, arcSetOfWalk w₂,
    isSTPath_arcSetOfWalk (ioDigraph_isAcyclic C) hst w₁,
    isSTPath_arcSetOfWalk (ioDigraph_isAcyclic C) hst w₂, fun h ↦ ?_⟩
  have ha1 : (⟨(ioSource C, u₁), h1⟩ : Arc (ioDigraph C)) ∈ arcSetOfWalk w₂ := by
    rw [← h]; dsimp only [w₁]; rw [arcSetOfWalk_comp, arcSetOfWalk_cons, arcSetOfWalk_nil]
    exact Or.inl (Set.mem_insert _ _)
  dsimp only [w₂] at ha1
  rw [arcSetOfWalk_comp, arcSetOfWalk_cons, arcSetOfWalk_nil] at ha1
  rcases ha1 with (ha | ha) | ha
  · have := congrArg (fun x : Arc (ioDigraph C) ↦ x.1.2.1.1) ha
    dsimp only [u₁, u₂] at this
    exact hcne (Finset.mem_singleton.mp (this ▸ Finset.mem_singleton_self c₁))
  · exact ha
  · have hsub : ∀ {x y : IONode C}, Relation.ReflTransGen (ioDigraph C).Adj x y → x.1.1 ⊆ y.1.1 :=
      fun hr ↦ by
        induction hr with
        | refl => exact Finset.Subset.rfl
        | tail _ hadj ih => exact ih.trans hadj.1
    have hc2 : c₂ ∈ (∅ : Finset C) :=
      hsub (reach_of_mem_vertices q₂ (endpoints_mem_walk ha).1).1 (Finset.mem_singleton_self c₂)
    simp at hc2

/-- Characterization of facets and good arcs on $D_{\mathrm{IO}}^{\mathcal{C}}$ for
`3 ≤ Fintype.card C`: an arc-zero face is a facet iff the arc is good, and an arc is good iff it
is not in `IsIOBadArc C`. -/
theorem isGoodArc_ioDigraph_iff {C : Type*} [Fintype C] [DecidableEq C]
    (hC : 3 ≤ Fintype.card C) (a : Arc (ioDigraph C)) :
    (IsPaperFacet (flowPolytope (ioDigraph C) (ioSource C) (ioSink C))
        (arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) a) ↔
      IsGoodArc (ioDigraph C) (ioSource C) (ioSink C) a) ∧
    (IsGoodArc (ioDigraph C) (ioSource C) (ioSink C) a ↔ ¬ IsIOBadArc C a) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have h2 := exists_two_stPaths_ioDigraph hC
  have hnot1 : ¬ ∃! P : Set (Arc (ioDigraph C)),
      IsSTPath (ioDigraph C) (ioSource C) (ioSink C) P := by
    rintro ⟨R, _, hR⟩; obtain ⟨P, Q, hP, hQ, hPQ⟩ := h2
    exact hPQ ((hR P hP).trans (hR Q hQ).symm)
  have ha_red : a ∈ redArcs (ioDigraph C) (ioSource C) (ioSink C) := isReduced_ioDigraph.2 a
  constructor
  · rw [prop_FDI (ioDigraph_isAcyclic C) a]
    exact ⟨fun ⟨_, hor⟩ ↦ hor.resolve_left hnot1, fun h ↦ ⟨ha_red, Or.inr h⟩⟩
  · rw [isGoodArc_iff (ioDigraph_isAcyclic C) ha_red]
    have hcor := corridorOf_ioDigraph hC a
    rw [hcor.2.1, hcor.2.2, redOutDeg_ioDigraph, redInDeg_ioDigraph,
      isBadArc_ioDigraph_iff a, not_or, not_le, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

/-! ### Section 9.2: Six Non-Adjacent Facet-Pair Families and `|C| = 3` Boundary -/

/-- Endpoint pair `((X₁, Y₁), (X₂, Y₂))` of an arc in `ioDigraph C`. -/
def ioArcEndpoints {C : Type*} (a : Arc (ioDigraph C)) :
    (Finset C × Finset C) × (Finset C × Finset C) :=
  (a.1.1.1, a.1.2.1)

lemma ioArcEndpoints_def {C : Type*} (a : Arc (ioDigraph C)) :
    ioArcEndpoints a = (a.1.1.1, a.1.2.1) := rfl

/-- Unordered match of two arcs `{a, b}` against endpoint descriptions `p` and `q`. -/
def IsIOPairMatch {C : Type*} (a b : Arc (ioDigraph C))
    (p q : (Finset C × Finset C) × (Finset C × Finset C)) : Prop :=
  (ioArcEndpoints a = p ∧ ioArcEndpoints b = q) ∨ (ioArcEndpoints a = q ∧ ioArcEndpoints b = p)

lemma isIOPairMatch_def {C : Type*} (a b : Arc (ioDigraph C))
    (p q : (Finset C × Finset C) × (Finset C × Finset C)) :
    IsIOPairMatch a b p q =
      ((ioArcEndpoints a = p ∧ ioArcEndpoints b = q) ∨
       (ioArcEndpoints a = q ∧ ioArcEndpoints b = p)) := rfl

/-- First non-adjacent facet-pair family:
`(C, C \ {i, j}) → (C, C \ {i})` and `(C, C \ {i, j}) → (C, C \ {j})`. -/
def IsIOPair1 (C : Type*) [Fintype C] [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  ∃ i j : C, i ≠ j ∧
    IsIOPairMatch a b
      ((Finset.univ, Finset.univ \ {i, j}), (Finset.univ, Finset.univ \ {i}))
      ((Finset.univ, Finset.univ \ {i, j}), (Finset.univ, Finset.univ \ {j}))

/-- Second non-adjacent facet-pair family: `(C \ {i}, C \ {i, j}) → (C, C \ {i, j})` and
`(C \ {i}, C \ {i, j}) → (C \ {i}, C \ {i})`. -/
def IsIOPair2 (C : Type*) [Fintype C] [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  ∃ i j : C, i ≠ j ∧
    IsIOPairMatch a b
      ((Finset.univ \ {i}, Finset.univ \ {i, j}), (Finset.univ, Finset.univ \ {i, j}))
      ((Finset.univ \ {i}, Finset.univ \ {i, j}), (Finset.univ \ {i}, Finset.univ \ {i}))

/-- Third non-adjacent facet-pair family: `(C \ {i, j}, C \ {i, j}) → (C \ {i}, C \ {i, j})` and
`(C \ {i, j}, C \ {i, j}) → (C \ {j}, C \ {i, j})`. -/
def IsIOPair3 (C : Type*) [Fintype C] [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  ∃ i j : C, i ≠ j ∧
    IsIOPairMatch a b
      ((Finset.univ \ {i, j}, Finset.univ \ {i, j}), (Finset.univ \ {i}, Finset.univ \ {i, j}))
      ((Finset.univ \ {i, j}, Finset.univ \ {i, j}), (Finset.univ \ {j}, Finset.univ \ {i, j}))

/-- Fourth non-adjacent facet-pair family: `({i}, ∅) → ({i, j}, ∅)` and `({j}, ∅) → ({i, j}, ∅)`.
-/
def IsIOPair4 (C : Type*) [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  ∃ i j : C, i ≠ j ∧
    IsIOPairMatch a b (({i}, ∅), ({i, j}, ∅)) (({j}, ∅), ({i, j}, ∅))

/-- Fifth non-adjacent facet-pair family: `({j}, {j}) → ({i, j}, {j})` and
`({i, j}, ∅) → ({i, j}, {j})`. -/
def IsIOPair5 (C : Type*) [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  ∃ i j : C, i ≠ j ∧
    IsIOPairMatch a b (({j}, {j}), ({i, j}, {j})) (({i, j}, ∅), ({i, j}, {j}))

/-- Sixth non-adjacent facet-pair family: `({i, j}, {i}) → ({i, j}, {i, j})` and
`({i, j}, {j}) → ({i, j}, {i, j})`. -/
def IsIOPair6 (C : Type*) [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  ∃ i j : C, i ≠ j ∧
    IsIOPairMatch a b (({i, j}, {i}), ({i, j}, {i, j})) (({i, j}, {j}), ({i, j}, {i, j}))

/-- The four facet-pair families `(1, 2, 4, 5)` that are non-adjacent for all `|C| ≥ 3`. -/
def IsIONonAdjPairAlways (C : Type*) [Fintype C] [DecidableEq C]
    (a b : Arc (ioDigraph C)) : Prop :=
  IsIOPair1 C a b ∨ IsIOPair2 C a b ∨ IsIOPair4 C a b ∨ IsIOPair5 C a b

/-- The two facet-pair families `(3, 6)` that are non-adjacent iff `|C| ≥ 4`. -/
def IsIONonAdjPairFourLe (C : Type*) [Fintype C] [DecidableEq C]
    (a b : Arc (ioDigraph C)) : Prop :=
  IsIOPair3 C a b ∨ IsIOPair6 C a b

/-- All six non-adjacent facet-pair families on the interval order flow polytope. -/
def IsIONonAdjPair (C : Type*) [Fintype C] [DecidableEq C] (a b : Arc (ioDigraph C)) : Prop :=
  IsIONonAdjPairAlways C a b ∨ IsIONonAdjPairFourLe C a b

lemma isIONonAdjPair_def (C : Type*) [Fintype C] [DecidableEq C] (a b : Arc (ioDigraph C)) :
    IsIONonAdjPair C a b = (IsIONonAdjPairAlways C a b ∨ IsIONonAdjPairFourLe C a b) := rfl

private lemma io_card_sdiff_pair {C : Type*} [Fintype C] [DecidableEq C] {i j : C} (hne : i ≠ j) :
    (Finset.univ \ (Finset.univ \ ({i, j} : Finset C))).card = 2 := by
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), Finset.card_pair hne]

private lemma io_card_univ_sdiff_pair {C : Type*} [Fintype C] [DecidableEq C] {i j : C}
    (hne : i ≠ j) : (Finset.univ \ ({i, j} : Finset C)).card = Fintype.card C - 2 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hne]

private lemma io_card_univ_sdiff_singleton {C : Type*} [Fintype C] [DecidableEq C] (i : C) :
    (Finset.univ \ ({i} : Finset C)).card = Fintype.card C - 1 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]

private lemma io_pair_adj_of_match {C : Type*} {a b : Arc (ioDigraph C)}
    {p q : (Finset C × Finset C) × (Finset C × Finset C)}
    (hm : IsIOPairMatch a b p q) (hpq : p ≠ q) :
    a ≠ b := by
  intro heq
  rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hpq (ha.symm.trans ((congrArg ioArcEndpoints heq).trans hb))
  · exact hpq (hb.symm.trans ((congrArg ioArcEndpoints heq.symm).trans ha))

private lemma io_insert_univ_sdiff_pair_left {C : Type*} [Fintype C] [DecidableEq C] {i j : C}
    (hij : i ≠ j) : insert i (Finset.univ \ {i, j}) = Finset.univ \ {j} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
  refine ⟨fun h ↦ h.elim (fun hxi ↦ hxi ▸ hij) fun hn hx ↦ hn (Or.inr hx), fun h ↦ ?_⟩
  by_cases hxi : x = i
  · exact Or.inl hxi
  · exact Or.inr (by simp [hxi, h])

private lemma io_insert_univ_sdiff_singleton {C : Type*} [Fintype C] [DecidableEq C] (i : C) :
    insert i (Finset.univ \ {i}) = Finset.univ := by
  ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
    true_and, iff_true]; exact em (x = i)

private lemma io_pair_out_split {C : Type*} [Fintype C] [DecidableEq C]
    {a b : Arc (ioDigraph C)} (hab : a ≠ b) (hinit : a.1.1 = b.1.1)
    (hout : (Finset.univ \ a.1.1.1.2).card = 2) (hin : 2 ≤ a.1.1.1.1.card) :
    IsIOPair1 C a b ∨ IsIOPair2 C a b ∨ (4 ≤ Fintype.card C ∧ IsIOPair3 C a b) := by
  obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hout
  have haY : a.1.1.1.2 = Finset.univ \ {i, j} := by
    have hss := Finset.sdiff_sdiff_eq_self (Finset.subset_univ a.1.1.1.2)
    rw [← hss, hij_eq]
  have hsub_u : ∀ x : C, x ≠ i → x ≠ j → x ∈ a.1.1.1.1 := fun x hxi hxj ↦
    a.1.1.2 (haY ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxi, hxj]⟩)
  have hstep : ∀ e : Arc (ioDigraph C), e.1.1 = a.1.1 →
      (i ∈ a.1.1.1.1 → j ∈ a.1.1.1.1 →
        e.1.2.1 = (Finset.univ, Finset.univ \ {j}) ∨
        e.1.2.1 = (Finset.univ, Finset.univ \ {i})) ∧
      (i ∉ a.1.1.1.1 → j ∈ a.1.1.1.1 →
        e.1.2.1 = (Finset.univ, Finset.univ \ {i, j}) ∨
        e.1.2.1 = (Finset.univ \ {i}, Finset.univ \ {i})) ∧
      (i ∉ a.1.1.1.1 → j ∉ a.1.1.1.1 →
        e.1.2.1 = (Finset.univ \ {j}, Finset.univ \ {i, j}) ∨
        e.1.2.1 = (Finset.univ \ {i}, Finset.univ \ {i, j})) := by
    intro e he
    have hadj := e.2; rw [ioDigraph_adj_iff_insert, he] at hadj
    refine ⟨fun hi1 hj1 ↦ ?_, fun hi1 hj1 ↦ ?_, fun hi1 hj1 ↦ ?_⟩
    · rcases hadj with ⟨_, k, hnk, _⟩ | ⟨heq1, k, _, hnk, heq2⟩
      · exfalso
        by_cases hki : k = i
        · exact hnk (hki ▸ hi1)
        · by_cases hkj : k = j
          · exact hnk (hkj ▸ hj1)
          · exact hnk (hsub_u k hki hkj)
      · have hU : a.1.1.1.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
          by_cases hxi : x = i; · exact hxi ▸ hi1
          by_cases hxj : x = j; · exact hxj ▸ hj1
          exact hsub_u x hxi hxj
        have hkmem : k ∈ ({i, j} : Finset C) :=
          hij_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnk⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
        rcases hkmem with rfl | rfl
        · left; exact Prod.ext (heq1.trans hU)
            (by rw [heq2, haY, io_insert_univ_sdiff_pair_left hij])
        · right; exact Prod.ext (heq1.trans hU)
            (by rw [heq2, haY, Finset.pair_comm, io_insert_univ_sdiff_pair_left hij.symm])
    · have haX : a.1.1.1.1 = Finset.univ \ {i} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
        refine ⟨fun hx hxi ↦ hi1 (hxi ▸ hx), fun hxi ↦ ?_⟩
        by_cases hxj : x = j; · exact hxj ▸ hj1
        · exact hsub_u x hxi hxj
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨heq1, k, hk1, hnk, heq2⟩
      · have hki : k = i := by
          by_contra hkne; exact hnk (haX ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k,
            Finset.notMem_singleton.mpr hkne⟩)
        subst hki
        left; exact Prod.ext (by rw [heq1, haX, io_insert_univ_sdiff_singleton]) (heq2.trans haY)
      · have hkj : k = j := by
          have hkmem : k ∈ ({i, j} : Finset C) :=
            hij_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnk⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
          exact hkmem.resolve_left fun hki ↦ hi1 (hki ▸ hk1)
        subst hkj
        right; exact Prod.ext (heq1.trans haX)
          (by rw [heq2, haY, Finset.pair_comm, io_insert_univ_sdiff_pair_left hij.symm])
    · have haX : a.1.1.1.1 = Finset.univ \ {i, j} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and]
        refine ⟨fun hx h ↦ h.elim (fun hxi ↦ hi1 (hxi ▸ hx)) (fun hxj ↦ hj1 (hxj ▸ hx)),
          fun h ↦ by push Not at h; exact hsub_u x h.1 h.2⟩
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨_, k, hk1, hnk, _⟩
      · have hmem : k = i ∨ k = j := by
          by_contra hnot; push Not at hnot; exact hnk (hsub_u k hnot.1 hnot.2)
        rcases hmem with rfl | rfl
        · left; exact Prod.ext (by rw [heq1, haX, io_insert_univ_sdiff_pair_left hij])
            (heq2.trans haY)
        · right; exact Prod.ext
            (by rw [heq1, haX, Finset.pair_comm, io_insert_univ_sdiff_pair_left hij.symm])
            (heq2.trans haY)
      · exfalso; rw [haX, Finset.mem_sdiff] at hk1
        exact hk1.2 (hij_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnk⟩)
  have hbne : a.1.2.1 ≠ b.1.2.1 := fun heq ↦
    hab (Subtype.ext (Prod.ext hinit (Subtype.ext heq)))
  by_cases hi1 : i ∈ a.1.1.1.1 <;> by_cases hj1 : j ∈ a.1.1.1.1
  · have haU : a.1.1.1 = (Finset.univ, Finset.univ \ {i, j}) := Prod.ext (by
      rw [Finset.eq_univ_iff_forall]; intro x
      by_cases hxi : x = i; · exact hxi ▸ hi1
      by_cases hxj : x = j; · exact hxj ▸ hj1
      exact hsub_u x hxi hxj) haY
    have ha' := (hstep a rfl).1 hi1 hj1
    have hb' := (hstep b hinit.symm).1 hi1 hj1
    left; refine ⟨i, j, hij, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hbne
    · exact Or.inr ⟨Prod.ext haU ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans haU) hb'⟩
    · exact Or.inl ⟨Prod.ext haU ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans haU) hb'⟩
    · exact absurd (ha'.trans hb'.symm) hbne
  · have haX1 : a.1.1.1.1 = Finset.univ \ {j} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      refine ⟨fun hx hxj ↦ hj1 (hxj ▸ hx), fun hxj ↦ ?_⟩
      by_cases hxi : x = i; · exact hxi ▸ hi1
      · exact hsub_u x hxi hxj
    have haX2 : a.1.1.1.2 = Finset.univ \ {j, i} := by rw [haY, Finset.pair_comm]
    have ha_sw : a.1.1.1 = (Finset.univ \ {j}, Finset.univ \ {j, i}) := Prod.ext haX1 haX2
    have hstep_ji : ∀ e : Arc (ioDigraph C), e.1.1 = a.1.1 →
        e.1.2.1 = (Finset.univ, Finset.univ \ {j, i}) ∨
        e.1.2.1 = (Finset.univ \ {j}, Finset.univ \ {j}) := fun e he ↦ by
      have hadj := e.2; rw [ioDigraph_adj_iff_insert, he] at hadj
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨heq1, k, hk1, hnk, heq2⟩
      · have hkj : k = j := by
          by_contra hkne; exact hnk (haX1 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k,
            Finset.notMem_singleton.mpr hkne⟩)
        subst hkj
        left; exact Prod.ext (by rw [heq1, haX1, io_insert_univ_sdiff_singleton]) (heq2.trans haX2)
      · have hki : k = i := by
          have hkmem : k ∈ ({i, j} : Finset C) :=
            hij_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnk⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
          exact hkmem.resolve_right fun hkj ↦ hj1 (hkj ▸ hk1)
        subst hki
        right; exact Prod.ext (heq1.trans haX1)
          (by rw [heq2, haY, io_insert_univ_sdiff_pair_left hij])
    have ha' := hstep_ji a rfl; have hb' := hstep_ji b hinit.symm
    right; left; refine ⟨j, i, hij.symm, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hbne
    · exact Or.inl ⟨Prod.ext ha_sw ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans ha_sw) hb'⟩
    · exact Or.inr ⟨Prod.ext ha_sw ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans ha_sw) hb'⟩
    · exact absurd (ha'.trans hb'.symm) hbne
  · have haX : a.1.1.1 = (Finset.univ \ {i}, Finset.univ \ {i, j}) := Prod.ext (by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      refine ⟨fun hx hxi ↦ hi1 (hxi ▸ hx), fun hxi ↦ ?_⟩
      by_cases hxj : x = j; · exact hxj ▸ hj1
      · exact hsub_u x hxi hxj) haY
    have ha' := (hstep a rfl).2.1 hi1 hj1
    have hb' := (hstep b hinit.symm).2.1 hi1 hj1
    right; left; refine ⟨i, j, hij, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hbne
    · exact Or.inl ⟨Prod.ext haX ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans haX) hb'⟩
    · exact Or.inr ⟨Prod.ext haX ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans haX) hb'⟩
    · exact absurd (ha'.trans hb'.symm) hbne
  · have haX : a.1.1.1 = (Finset.univ \ {i, j}, Finset.univ \ {i, j}) := Prod.ext (by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and]
      refine ⟨fun hx h ↦ h.elim (fun hxi ↦ hi1 (hxi ▸ hx)) (fun hxj ↦ hj1 (hxj ▸ hx)),
        fun h ↦ by push Not at h; exact hsub_u x h.1 h.2⟩) haY
    have h4 : 4 ≤ Fintype.card C := by
      have hc : a.1.1.1.1.card = Fintype.card C - 2 := by
        rw [congrArg Prod.fst haX, io_card_univ_sdiff_pair hij]
      omega
    have ha' := (hstep a rfl).2.2 hi1 hj1
    have hb' := (hstep b hinit.symm).2.2 hi1 hj1
    right; right; refine ⟨h4, i, j, hij, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hbne
    · exact Or.inr ⟨Prod.ext haX ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans haX) hb'⟩
    · exact Or.inl ⟨Prod.ext haX ha',
        Prod.ext ((congrArg (fun u ↦ u.1) hinit.symm).trans haX) hb'⟩
    · exact absurd (ha'.trans hb'.symm) hbne

private lemma io_pair_in_split {C : Type*} [Fintype C] [DecidableEq C]
    {a b : Arc (ioDigraph C)} (hab : a ≠ b) (hterm : a.1.2 = b.1.2)
    (hin : a.1.2.1.1.card = 2) (hout : 2 ≤ (Finset.univ \ a.1.2.1.2).card) :
    IsIOPair4 C a b ∨ IsIOPair5 C a b ∨ (4 ≤ Fintype.card C ∧ IsIOPair6 C a b) := by
  obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hin
  have hstep : ∀ e : Arc (ioDigraph C), e.1.2 = a.1.2 →
      (i ∉ a.1.2.1.2 → j ∉ a.1.2.1.2 →
        e.1.1.1 = ({i}, ∅) ∨ e.1.1.1 = ({j}, ∅)) ∧
      (i ∉ a.1.2.1.2 → j ∈ a.1.2.1.2 →
        e.1.1.1 = ({j}, {j}) ∨ e.1.1.1 = ({i, j}, ∅)) ∧
      (i ∈ a.1.2.1.2 → j ∈ a.1.2.1.2 →
        e.1.1.1 = ({i, j}, {i}) ∨ e.1.1.1 = ({i, j}, {j})) := by
    intro e he
    have hadj := e.2; rw [ioDigraph_adj_iff_insert, he] at hadj
    refine ⟨fun hi2 hj2 ↦ ?_, fun hi2 hj2 ↦ ?_, fun hi2 hj2 ↦ ?_⟩
    · have haY : a.1.2.1.2 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have := hij_eq ▸ a.1.2.2 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨_, k, _, _, heq2⟩
      · have he1 : e.1.1.1.1 = ({i, j} : Finset C).erase k := by
          rw [← hij_eq, heq1, Finset.erase_insert hnk]
        have hmem : k = i ∨ k = j := by
          have := hij_eq ▸ heq1 ▸ Finset.mem_insert_self k e.1.1.1.1; simpa using this
        rcases hmem with rfl | rfl
        · right; refine Prod.ext ?_ (heq2.symm.trans haY)
          rw [he1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hij.symm, Or.inr h⟩⟩
        · left; refine Prod.ext ?_ (heq2.symm.trans haY)
          rw [he1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hij, Or.inl h⟩⟩
      · exfalso; have : k ∈ a.1.2.1.2 := heq2 ▸ Finset.mem_insert_self k _
        rw [haY] at this; simp at this
    · have haY : a.1.2.1.2 = {j} := by
        ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hj2⟩
        have := hij_eq ▸ a.1.2.2 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Finset.mem_singleton.mpr (this.resolve_left fun hxi ↦ hi2 (hxi ▸ hx))
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨heq1, k, _, hnk, heq2⟩
      · have he1 : e.1.1.1.1 = ({i, j} : Finset C).erase k := by
          rw [← hij_eq, heq1, Finset.erase_insert hnk]
        have hki : k = i := by
          have hmem : k = i ∨ k = j := by
            have := hij_eq ▸ heq1 ▸ Finset.mem_insert_self k e.1.1.1.1; simpa using this
          exact hmem.resolve_right fun hkj ↦ hnk (e.1.1.2 (heq2.symm ▸ haY ▸
            (hkj ▸ Finset.mem_singleton_self j)))
        subst hki
        left; refine Prod.ext ?_ (heq2.symm.trans haY)
        rw [he1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hij.symm, Or.inr h⟩⟩
      · have he2 : e.1.1.1.2 = ({j} : Finset C).erase k := by
          rw [← haY, heq2, Finset.erase_insert hnk]
        have hkj : k = j := Finset.mem_singleton.mp (haY ▸ heq2 ▸ Finset.mem_insert_self k _)
        subst hkj
        right; refine Prod.ext (heq1.symm.trans hij_eq) ?_
        rw [he2, Finset.erase_singleton]
    · have haY : a.1.2.1.2 = {i, j} := by
        ext x; refine ⟨fun hx ↦ hij_eq ▸ a.1.2.2 hx, fun hx ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨heq1, k, _, hnk, heq2⟩
      · exfalso
        have hk1 : k ∈ ({i, j} : Finset C) := hij_eq ▸ heq1 ▸ Finset.mem_insert_self k _
        exact hnk (e.1.1.2 (heq2.symm ▸ haY ▸ hk1))
      · have he2 : e.1.1.1.2 = ({i, j} : Finset C).erase k := by
          rw [← haY, heq2, Finset.erase_insert hnk]
        have hmem : k = i ∨ k = j := by
          have := haY ▸ heq2 ▸ Finset.mem_insert_self k e.1.1.1.2; simpa using this
        rcases hmem with rfl | rfl
        · right; refine Prod.ext (heq1.symm.trans hij_eq) ?_
          rw [he2]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hij.symm, Or.inr h⟩⟩
        · left; refine Prod.ext (heq1.symm.trans hij_eq) ?_
          rw [he2]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hij, Or.inl h⟩⟩
  have hane : a.1.1.1 ≠ b.1.1.1 := fun heq ↦
    hab (Subtype.ext (Prod.ext (Subtype.ext heq) hterm))
  by_cases hi2 : i ∈ a.1.2.1.2 <;> by_cases hj2 : j ∈ a.1.2.1.2
  · have haT : a.1.2.1 = ({i, j}, {i, j}) := Prod.ext hij_eq (by
      ext x; refine ⟨fun hx ↦ hij_eq ▸ a.1.2.2 hx, fun hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi2
      · exact (Finset.mem_singleton.mp hx) ▸ hj2)
    have h4 : 4 ≤ Fintype.card C := by
      have hc : (Finset.univ \ a.1.2.1.2).card = Fintype.card C - 2 := by
        rw [congrArg Prod.snd haT, io_card_univ_sdiff_pair hij]
      omega
    have ha' := (hstep a rfl).2.2 hi2 hj2
    have hb' := (hstep b hterm.symm).2.2 hi2 hj2
    right; right; refine ⟨h4, i, j, hij, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hane
    · exact Or.inl ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact Or.inr ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact absurd (ha'.trans hb'.symm) hane
  · have haT1 : a.1.2.1.1 = {j, i} := by rw [hij_eq, Finset.pair_comm]
    have haT2 : a.1.2.1.2 = {i} := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hi2⟩
      have := hij_eq ▸ a.1.2.2 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Finset.mem_singleton.mpr (this.resolve_right fun hxj ↦ hj2 (hxj ▸ hx))
    have haT : a.1.2.1 = ({j, i}, {i}) := Prod.ext haT1 haT2
    have hstep_ji : ∀ e : Arc (ioDigraph C), e.1.2 = a.1.2 →
        e.1.1.1 = ({i}, {i}) ∨ e.1.1.1 = ({j, i}, ∅) := fun e he ↦ by
      have hadj := e.2; rw [ioDigraph_adj_iff_insert, he] at hadj
      rcases hadj with ⟨heq2, k, hnk, heq1⟩ | ⟨heq1, k, _, hnk, heq2⟩
      · have he1 : e.1.1.1.1 = ({j, i} : Finset C).erase k := by
          rw [← haT1, heq1, Finset.erase_insert hnk]
        have hkj : k = j := by
          have hm : k = j ∨ k = i := by
            have := haT1 ▸ heq1 ▸ Finset.mem_insert_self k e.1.1.1.1; simpa using this
          exact hm.resolve_right fun hki ↦ hnk (e.1.1.2 (heq2.symm ▸ haT2 ▸
            (hki ▸ Finset.mem_singleton_self i)))
        subst hkj
        left; refine Prod.ext ?_ (heq2.symm.trans haT2)
        rw [he1]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hij, Or.inr h⟩⟩
      · have he2 : e.1.1.1.2 = ({i} : Finset C).erase k := by
          rw [← haT2, heq2, Finset.erase_insert hnk]
        have hki : k = i := Finset.mem_singleton.mp (haT2 ▸ heq2 ▸ Finset.mem_insert_self k _)
        subst hki
        right; refine Prod.ext (heq1.symm.trans haT1) ?_
        rw [he2, Finset.erase_singleton]
    have ha' := hstep_ji a rfl; have hb' := hstep_ji b hterm.symm
    right; left; refine ⟨j, i, hij.symm, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hane
    · exact Or.inl ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact Or.inr ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact absurd (ha'.trans hb'.symm) hane
  · have haT : a.1.2.1 = ({i, j}, {j}) := Prod.ext hij_eq (by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hj2⟩
      have := hij_eq ▸ a.1.2.2 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Finset.mem_singleton.mpr (this.resolve_left fun hxi ↦ hi2 (hxi ▸ hx)))
    have ha' := (hstep a rfl).2.1 hi2 hj2
    have hb' := (hstep b hterm.symm).2.1 hi2 hj2
    right; left; refine ⟨i, j, hij, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hane
    · exact Or.inl ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact Or.inr ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact absurd (ha'.trans hb'.symm) hane
  · have haT : a.1.2.1 = ({i, j}, ∅) := Prod.ext hij_eq (Finset.eq_empty_of_forall_notMem
        fun x hx ↦ by
      have := hij_eq ▸ a.1.2.2 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction)
    have ha' := (hstep a rfl).1 hi2 hj2
    have hb' := (hstep b hterm.symm).1 hi2 hj2
    left; refine ⟨i, j, hij, ?_⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hane
    · exact Or.inl ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact Or.inr ⟨Prod.ext ha' haT,
        Prod.ext hb' ((congrArg (fun u ↦ u.1) hterm.symm).trans haT)⟩
    · exact absurd (ha'.trans hb'.symm) hane

private lemma io_nonadj_pair_of_match {C : Type*} [Fintype C] [DecidableEq C]
    (hC : 3 ≤ Fintype.card C) {a b : Arc (ioDigraph C)}
    (h : IsIONonAdjPairAlways C a b ∨ (4 ≤ Fintype.card C ∧ IsIONonAdjPairFourLe C a b)) :
    a ≠ b ∧ IsNonAdjFacetPair (ioDigraph C) (ioSource C) (ioSink C) a b := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hca := corridorOf_ioDigraph hC a
  have hcb := corridorOf_ioDigraph hC b
  rw [isNonAdjFacetPair_def, hca.2.1, hca.2.2, hcb.2.1, hcb.2.2]
  simp_rw [redInDeg_ioDigraph, redOutDeg_ioDigraph]
  have hp1_ne : ∀ (i j : C), i ≠ j →
      (((Finset.univ : Finset C), Finset.univ \ ({i, j} : Finset C)),
        ((Finset.univ : Finset C), Finset.univ \ ({i} : Finset C))) ≠
      (((Finset.univ : Finset C), Finset.univ \ ({i, j} : Finset C)),
        ((Finset.univ : Finset C), Finset.univ \ ({j} : Finset C))) := by
    intro i j hij heq
    have := congrArg (fun p : (Finset C × Finset C) × (Finset C × Finset C) ↦ i ∈ p.2.2) heq
    simp [hij] at this
  rcases h with (⟨i, j, hij, hm⟩ | ⟨i, j, hij, hm⟩ | ⟨i, j, hij, hm⟩ | ⟨i, j, hij, hm⟩) |
      ⟨h4, ⟨i, j, hij, hm⟩ | ⟨i, j, hij, hm⟩⟩
  · have hne : a ≠ b := io_pair_adj_of_match hm (hp1_ne i j hij)
    have ⟨ha1, hb1⟩ : a.1.1.1 = (Finset.univ, Finset.univ \ {i, j}) ∧
        b.1.1.1 = (Finset.univ, Finset.univ \ {i, j}) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
    refine ⟨hne, Or.inl ⟨Subtype.ext (ha1.trans hb1.symm), ?_, Or.inl ?_⟩⟩
    · rw [congrArg Prod.snd ha1, io_card_sdiff_pair hij]
    · rw [congrArg Prod.fst ha1, Finset.card_univ]; omega
  · have hp2_ne : ((Finset.univ \ {i}, Finset.univ \ {i, j}),
          (Finset.univ, Finset.univ \ {i, j})) ≠
        ((Finset.univ \ {i}, Finset.univ \ {i, j}), (Finset.univ \ {i}, Finset.univ \ {i})) := by
      intro heq
      have := congrArg (fun p : (Finset C × Finset C) × (Finset C × Finset C) ↦ i ∈ p.2.1) heq
      simp at this
    have hne : a ≠ b := io_pair_adj_of_match hm hp2_ne
    have ⟨ha1, hb1⟩ : a.1.1.1 = (Finset.univ \ {i}, Finset.univ \ {i, j}) ∧
        b.1.1.1 = (Finset.univ \ {i}, Finset.univ \ {i, j}) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
    refine ⟨hne, Or.inl ⟨Subtype.ext (ha1.trans hb1.symm), ?_, Or.inl ?_⟩⟩
    · rw [congrArg Prod.snd ha1, io_card_sdiff_pair hij]
    · rw [congrArg Prod.fst ha1, io_card_univ_sdiff_singleton i]; omega
  · have hp4_ne : ((({i} : Finset C), (∅ : Finset C)), (({i, j} : Finset C), (∅ : Finset C))) ≠
        ((({j} : Finset C), (∅ : Finset C)), (({i, j} : Finset C), (∅ : Finset C))) := by
      intro heq
      have := congrArg (fun p : (Finset C × Finset C) × (Finset C × Finset C) ↦ i ∈ p.1.1) heq
      simp [hij] at this
    have hne : a ≠ b := io_pair_adj_of_match hm hp4_ne
    have ⟨ha2, hb2⟩ : a.1.2.1 = ({i, j}, ∅) ∧ b.1.2.1 = ({i, j}, ∅) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨congrArg Prod.snd ha, congrArg Prod.snd hb⟩
    refine ⟨hne, Or.inr ⟨Subtype.ext (ha2.trans hb2.symm), ?_, Or.inl ?_⟩⟩
    · rw [congrArg Prod.fst ha2, Finset.card_pair hij]
    · rw [congrArg Prod.snd ha2, Finset.sdiff_empty, Finset.card_univ]; exact hC.trans' (by decide)
  · have hp5_ne :
        ((({j} : Finset C), ({j} : Finset C)), (({i, j} : Finset C), ({j} : Finset C))) ≠
        ((({i, j} : Finset C), (∅ : Finset C)), (({i, j} : Finset C), ({j} : Finset C))) := by
      intro heq
      have := congrArg (fun p : (Finset C × Finset C) × (Finset C × Finset C) ↦ j ∈ p.1.2) heq
      simp at this
    have hne : a ≠ b := io_pair_adj_of_match hm hp5_ne
    have ⟨ha2, hb2⟩ : a.1.2.1 = ({i, j}, {j}) ∧ b.1.2.1 = ({i, j}, {j}) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨congrArg Prod.snd ha, congrArg Prod.snd hb⟩
    refine ⟨hne, Or.inr ⟨Subtype.ext (ha2.trans hb2.symm), ?_, Or.inl ?_⟩⟩
    · rw [congrArg Prod.fst ha2, Finset.card_pair hij]
    · rw [congrArg Prod.snd ha2, io_card_univ_sdiff_singleton j]; omega
  · have hp3_ne : ((Finset.univ \ {i, j}, Finset.univ \ {i, j}),
          (Finset.univ \ {i}, Finset.univ \ {i, j})) ≠
        ((Finset.univ \ {i, j}, Finset.univ \ {i, j}),
          (Finset.univ \ {j}, Finset.univ \ {i, j})) := by
      intro heq
      have := congrArg (fun p : (Finset C × Finset C) × (Finset C × Finset C) ↦ i ∈ p.2.1) heq
      simp [hij] at this
    have hne : a ≠ b := io_pair_adj_of_match hm hp3_ne
    have ⟨ha1, hb1⟩ : a.1.1.1 = (Finset.univ \ {i, j}, Finset.univ \ {i, j}) ∧
        b.1.1.1 = (Finset.univ \ {i, j}, Finset.univ \ {i, j}) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
    refine ⟨hne, Or.inl ⟨Subtype.ext (ha1.trans hb1.symm), ?_, Or.inl ?_⟩⟩
    · rw [congrArg Prod.snd ha1, io_card_sdiff_pair hij]
    · rw [congrArg Prod.fst ha1, io_card_univ_sdiff_pair hij]; omega
  · have hp6_ne :
        ((({i, j} : Finset C), ({i} : Finset C)), (({i, j} : Finset C), ({i, j} : Finset C))) ≠
        ((({i, j} : Finset C), ({j} : Finset C)), (({i, j} : Finset C), ({i, j} : Finset C))) := by
      intro heq
      have := congrArg (fun p : (Finset C × Finset C) × (Finset C × Finset C) ↦ i ∈ p.1.2) heq
      simp [hij] at this
    have hne : a ≠ b := io_pair_adj_of_match hm hp6_ne
    have ⟨ha2, hb2⟩ : a.1.2.1 = ({i, j}, {i, j}) ∧ b.1.2.1 = ({i, j}, {i, j}) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨congrArg Prod.snd ha, congrArg Prod.snd hb⟩
    refine ⟨hne, Or.inr ⟨Subtype.ext (ha2.trans hb2.symm), ?_, Or.inl ?_⟩⟩
    · rw [congrArg Prod.fst ha2, Finset.card_pair hij]
    · rw [congrArg Prod.snd ha2, io_card_univ_sdiff_pair hij]; omega

/-- **Repaired facet non-adjacency on $\mathcal{F}(D_{\mathrm{IO}}^{\mathcal{C}})$ for all
`|C| ≥ 3`**: two distinct facet-defining arcs `a ≠ b` have non-adjacent facets iff `{a, b}` is in
Pairs `1, 2, 4, 5` or (`4 ≤ |C|` and `{a, b}` is in Pairs `3, 6`). -/
theorem prop_IO_facet_adj_three_le {C : Type*} [Fintype C] [DecidableEq C]
    (hC : 3 ≤ Fintype.card C) {a b : Arc (ioDigraph C)}
    (ha : IsGoodArc (ioDigraph C) (ioSource C) (ioSink C) a)
    (hb : IsGoodArc (ioDigraph C) (ioSource C) (ioSink C) b)
    (hne : arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) a ≠
      arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) b) :
    ¬ IsAdjacentFacets (flowPolytope (ioDigraph C) (ioSource C) (ioSink C))
        (arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) a)
        (arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) b) ↔
      IsIONonAdjPairAlways C a b ∨ (4 ≤ Fintype.card C ∧ IsIONonAdjPairFourLe C a b) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hca := corridorOf_ioDigraph hC a
  have hcb := corridorOf_ioDigraph hC b
  have hab : a ≠ b := fun heq ↦
    hne (congrArg (arcZeroFace (ioDigraph C) (ioSource C) (ioSink C)) heq)
  rw [pro_non_adjacency_of_facets (ioDigraph_isAcyclic C) ha hb hne]
  constructor
  · intro hpair
    rw [isNonAdjFacetPair_def, hca.2.1, hca.2.2, hcb.2.1, hcb.2.2] at hpair
    simp_rw [redInDeg_ioDigraph, redOutDeg_ioDigraph] at hpair
    rcases hpair with ⟨hinit, hout, hin | ⟨e, _, he_term, hu_in, he_in, _⟩⟩ |
        ⟨hterm, hin, hout | ⟨e, _, he_init, hv_out, he_out, _⟩⟩
    · rcases io_pair_out_split hab hinit hout hin with h1 | h2 | ⟨h4, h3⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inr ⟨h4, Or.inl h3⟩
    · exfalso
      rw [(corridorOf_ioDigraph hC e).2.1] at he_in
      have hle : e.1.1.1.1.card ≤ a.1.1.1.1.card := Finset.card_le_card (he_term ▸ e.2.1)
      omega
    · rcases io_pair_in_split hab hterm hin hout with h4 | h5 | ⟨h4, h6⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h5)))
      · exact Or.inr ⟨h4, Or.inr h6⟩
    · exfalso
      rw [(corridorOf_ioDigraph hC e).2.2] at he_out
      have hle : (Finset.univ \ e.1.2.1.2).card ≤ (Finset.univ \ a.1.2.1.2).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (he_init ▸ e.2.2.1))
      omega
  · intro h
    exact (io_nonadj_pair_of_match hC h).2

/-- For `4 ≤ Fintype.card C`, two distinct facets `arcZeroFace ... a` and `arcZeroFace ... b` of
$\mathcal{F}(D_{\mathrm{IO}}^{\mathcal{C}})$ are non-adjacent if and only if `{a, b}` belongs to one
of the six pairs `IsIONonAdjPair C a b`. -/
theorem prop_IO_facet_adj {C : Type*} [Fintype C] [DecidableEq C] (hC : 4 ≤ Fintype.card C)
    {a b : Arc (ioDigraph C)} (ha : IsGoodArc (ioDigraph C) (ioSource C) (ioSink C) a)
    (hb : IsGoodArc (ioDigraph C) (ioSource C) (ioSink C) b)
    (hne : arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) a ≠
      arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) b) :
    ¬ IsAdjacentFacets (flowPolytope (ioDigraph C) (ioSource C) (ioSink C))
        (arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) a)
        (arcZeroFace (ioDigraph C) (ioSource C) (ioSink C) b) ↔
      IsIONonAdjPair C a b := by
  rw [prop_IO_facet_adj_three_le (by omega) ha hb hne, isIONonAdjPair_def]
  exact ⟨by rintro (h | ⟨_, h⟩); exacts [Or.inl h, Or.inr h],
    by rintro (h | h); exacts [Or.inl h, Or.inr ⟨hC, h⟩]⟩

/-- Counterexample at `|C| = 3`: on `Fin 3`, the third and sixth facet-pair families define valid
pairs of distinct facets (`IsGoodArc`, `IsIONonAdjPairFourLe`) that are actually adjacent in
$\mathcal{F}(D_{\mathrm{IO}}^{\mathrm{Fin}\;3})$. -/
theorem io_facet_fin3_counterexample :
    let u3 : IONode (Fin 3) := ⟨({2}, {2}), by decide⟩
    let v3a : IONode (Fin 3) := ⟨({0, 2}, {2}), by decide⟩
    let v3b : IONode (Fin 3) := ⟨({1, 2}, {2}), by decide⟩
    let a₃ : Arc (ioDigraph (Fin 3)) := ⟨(u3, v3a), by decide⟩
    let b₃ : Arc (ioDigraph (Fin 3)) := ⟨(u3, v3b), by decide⟩
    let u6a : IONode (Fin 3) := ⟨({0, 1}, {0}), by decide⟩
    let u6b : IONode (Fin 3) := ⟨({0, 1}, {1}), by decide⟩
    let v6 : IONode (Fin 3) := ⟨({0, 1}, {0, 1}), by decide⟩
    let a₆ : Arc (ioDigraph (Fin 3)) := ⟨(u6a, v6), by decide⟩
    let b₆ : Arc (ioDigraph (Fin 3)) := ⟨(u6b, v6), by decide⟩
    IsIOPair3 (Fin 3) a₃ b₃ ∧
      IsPaperFacet (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₃) ∧
      IsPaperFacet (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₃) ∧
      IsAdjacentFacets (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₃)
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₃) ∧
    IsIOPair6 (Fin 3) a₆ b₆ ∧
      IsPaperFacet (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₆) ∧
      IsPaperFacet (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₆) ∧
      IsAdjacentFacets (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₆)
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₆) := by
  intro u3 v3a v3b a₃ b₃ u6a u6b v6 a₆ b₆
  have hga := fun a ↦ isGoodArc_ioDigraph_iff (C := Fin 3) (by decide) a
  have ha3_g := (hga a₃).2.mpr (by rw [isBadArc_ioDigraph_iff]; decide)
  have hb3_g := (hga b₃).2.mpr (by rw [isBadArc_ioDigraph_iff]; decide)
  have ha6_g := (hga a₆).2.mpr (by rw [isBadArc_ioDigraph_iff]; decide)
  have hb6_g := (hga b₆).2.mpr (by rw [isBadArc_ioDigraph_iff]; decide)
  have ha3_f := (hga a₃).1.mpr ha3_g
  have hb3_f := (hga b₃).1.mpr hb3_g
  have ha6_f := (hga a₆).1.mpr ha6_g
  have hb6_f := (hga b₆).1.mpr hb6_g
  have hred := isReduced_ioDigraph (C := Fin 3)
  have hne3 : arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₃ ≠
      arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₃ := by
    rw [ne_eq, lem_AequalB (ioDigraph_isAcyclic (Fin 3)) (hred.2 a₃) (hred.2 b₃) ha3_f hb3_f,
      (corridorOf_ioDigraph (by decide) a₃).1, (corridorOf_ioDigraph (by decide) b₃).1,
      Set.singleton_eq_singleton_iff]; decide
  have hne6 : arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₆ ≠
      arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₆ := by
    rw [ne_eq, lem_AequalB (ioDigraph_isAcyclic (Fin 3)) (hred.2 a₆) (hred.2 b₆) ha6_f hb6_f,
      (corridorOf_ioDigraph (by decide) a₆).1, (corridorOf_ioDigraph (by decide) b₆).1,
      Set.singleton_eq_singleton_iff]; decide
  have hadj3 :
      IsAdjacentFacets (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₃)
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₃) := by
    by_contra hnot
    rcases (prop_IO_facet_adj_three_le (by decide) ha3_g hb3_g hne3).mp hnot with hA | ⟨h4, _⟩
    · rcases hA with ⟨i, j, _, hm⟩ | ⟨i, j, _, hm⟩ | ⟨i, j, _, hm⟩ | ⟨i, j, _, hm⟩
      · have h1 : a₃.1.1.1.1 = Finset.univ := by
          rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact congrArg (fun p ↦ p.1.1) ha
        have hc : a₃.1.1.1.1.card = 1 := by decide
        rw [h1, Finset.card_univ, Fintype.card_fin] at hc; omega
      · have h1 : a₃.1.1.1.1 = Finset.univ \ {i} := by
          rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact congrArg (fun p ↦ p.1.1) ha
        have hc : a₃.1.1.1.1.card = 1 := by decide
        rw [h1, io_card_univ_sdiff_singleton, Fintype.card_fin] at hc; omega
      · have h1 : a₃.1.2.1.2 = ∅ := by
          rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact congrArg (fun p ↦ p.2.2) ha
        have hc : a₃.1.2.1.2.card = 1 := by decide
        rw [h1, Finset.card_empty] at hc; omega
      · have h1 : a₃.1.2.1.1 = {i, j} ∧ b₃.1.2.1.1 = {i, j} := by
          rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            exact ⟨congrArg (fun p ↦ p.2.1) ha, congrArg (fun p ↦ p.2.1) hb⟩
        have hne_ab : a₃.1.2.1.1 ≠ b₃.1.2.1.1 := by decide
        exact hne_ab (h1.1.trans h1.2.symm)
    · exact absurd h4 (by decide)
  have hadj6 :
      IsAdjacentFacets (flowPolytope (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)))
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) a₆)
        (arcZeroFace (ioDigraph (Fin 3)) (ioSource (Fin 3)) (ioSink (Fin 3)) b₆) := by
    by_contra hnot
    rcases (prop_IO_facet_adj_three_le (by decide) ha6_g hb6_g hne6).mp hnot with hA | ⟨h4, _⟩
    · have hne6_init : a₆.1.1.1 ≠ b₆.1.1.1 := by decide
      rcases hA with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩
      · exact hne6_init (by rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          exact (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
      · exact hne6_init (by rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          exact (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
      · have h1 : a₆.1.2.1.2 = ∅ := by
          rcases hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact congrArg (fun p ↦ p.2.2) ha
        have hc : a₆.1.2.1.2.card = 2 := by decide
        rw [h1, Finset.card_empty] at hc; omega
      · have h1 : a₆.1.1.1.2 = ∅ ∨ b₆.1.1.1.2 = ∅ := by
          rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr (congrArg (fun p ↦ p.1.2) hb)
          · exact Or.inl (congrArg (fun p ↦ p.1.2) ha)
        rcases h1 with h | h
        · have hc : a₆.1.1.1.2.card = 1 := by decide
          rw [h, Finset.card_empty] at hc; omega
        · have hc : b₆.1.1.1.2.card = 1 := by decide
          rw [h, Finset.card_empty] at hc; omega
    · exact absurd h4 (by decide)
  exact ⟨⟨0, 1, by decide, Or.inr ⟨by decide, by decide⟩⟩, ha3_f, hb3_f, hadj3,
    ⟨0, 1, by decide, Or.inl ⟨by decide, by decide⟩⟩, ha6_f, hb6_f, hadj6⟩

end IntervalOrderFlowPolytope

end Papers.arxiv_2207_06925

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Daga, "Edge-Cuts and Rooted Spanning
   Trees", arXiv:2210.13320v1, https://arxiv.org/abs/2210.13320. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13320.Defs

/-!
# Cut Characterization of $k$-Respecting Edge-Cuts in Rooted Spanning Trees (`arXiv:2210.13320`)

This module formalizes the preliminaries (`sub_parts/prelim.tex`), the cut-characterization
results (`sub_parts/charac.tex` §2), and the main cut-cardinality theorem
(`sub_parts/intro.tex`, `thm:main_charac_lemma`) of Mohit Daga's *"Edge-Cuts and Rooted Spanning
Trees"* (`arXiv:2210.13320v1`) under standard Lean axioms, building on the canonical carriers
exported by `Papers.arxiv_2210_13320.Defs`.

## Main declarations

- `Papers.arxiv_2210_13320.symmDiff_eq_union_of_disjoint`,
  `Papers.arxiv_2210_13320.symmDiff_eq_sdiff_of_subset`: `Proposition \ref{simple-prop}`
  (`sub_parts/prelim.tex`).
- `Papers.arxiv_2210_13320.card_symmDiffFold_eq`,
  `Papers.arxiv_2210_13320.card_symmDiffFold_eq_inf'`,
  `Papers.arxiv_2210_13320.card_symmDiffFold_fin_eq`: `Proposition \ref{set-theory-result}`
  (`sub_parts/prelim.tex`).
- `Papers.arxiv_2210_13320.edgeBoundaryFinset_symmDiff`,
  `Papers.arxiv_2210_13320.edgeBoundaryFinset_symmDiffFold`,
  `Papers.arxiv_2210_13320.edgeBoundaryFinset_symmDiffFold_descFinset`,
  `Papers.arxiv_2210_13320.edgeBoundaryFinset_symmDiffFold_descFinset_fin`:
  `Lemma \ref{cutspace-vector-space}` (`sub_parts/prelim.tex`).
- `Papers.arxiv_2210_13320.descFinset_symmDiff_children`,
  `Papers.arxiv_2210_13320.exists_eq_symmDiffFold_descFinset`:
  `Proposition \ref{prop-A-can-be-written}` (`sub_parts/charac.tex`).
- `Papers.arxiv_2210_13320.treeParent_mem_descFinset`:
  `Proposition \ref{prop-both-u-parent-u-in-desc-v}` (`sub_parts/charac.tex`).
- `Papers.arxiv_2210_13320.edgeBoundaryFinset_descFinset_inter_tree_edgeFinset`:
  `Proposition \ref{prop-only-tree-edge}` (`sub_parts/charac.tex`).
- `Papers.arxiv_2210_13320.tree_edgeFinset_inter_edgeBoundaryFinset_symmDiffFold`:
  `Proposition \ref{claim-8a}` (`sub_parts/charac.tex`).
- `Papers.arxiv_2210_13320.eq_symmDiffFold_descFinset_of_inter_tree_edgeFinset`:
  `Proposition \ref{prop-sec3-main}` (`sub_parts/charac.tex`).
- `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset_inf'`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset_fin`,
  `Papers.arxiv_2210_13320.card_edgeBoundaryFinset_eq_of_isSpanningTree`:
  `Theorem \ref{thm:main_charac_lemma}` (`sub_parts/intro.tex`).

## Formalization notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_13320

/-! ### Preliminaries (`sub_parts/prelim.tex`) -/

section SetPreliminaries

/-- Disjointness simplification for symmetric difference (`Proposition \ref{simple-prop}`):
`A₁ ∩ A₂ = ∅ → A₁ ⊕ A₂ = A₁ ∪ A₂`. -/
theorem symmDiff_eq_union_of_disjoint {α : Type*} [DecidableEq α] {A₁ A₂ : Finset α}
    (h : A₁ ∩ A₂ = ∅) : symmDiff A₁ A₂ = A₁ ∪ A₂ :=
  Finset.symmDiff_eq_union_of_disjoint h

/-- Subset simplification for symmetric difference (`Proposition \ref{simple-prop}`):
`A₂ ⊆ A₁ → A₁ ⊕ A₂ = A₁ \ A₂`. -/
theorem symmDiff_eq_sdiff_of_subset {α : Type*} [DecidableEq α] {A₁ A₂ : Finset α}
    (h : A₂ ⊆ A₁) : symmDiff A₁ A₂ = A₁ \ A₂ :=
  Finset.symmDiff_eq_sdiff_of_subset h

/-- Alternating inclusion–exclusion cardinality formula for iterated symmetric differences
(`Proposition \ref{set-theory-result}`). -/
theorem card_symmDiffFold_eq {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) :
    ((Finset.symmDiffFold I A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 I.card,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ I.powersetCard l,
            (((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i).card : ℤ) :=
  Finset.card_symmDiffFold_eq I A

/-- Alternating inclusion–exclusion cardinality formula expressed via `Finset.inf'`
(`Proposition \ref{set-theory-result}`). -/
theorem card_symmDiffFold_eq_inf' {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) :
    ((Finset.symmDiffFold I A).card : ℤ) =
      ∑ l ∈ (Finset.Icc 1 I.card).attach,
        (-1 : ℤ) ^ (l.1 - 1) * (2 : ℤ) ^ (l.1 - 1) *
          ∑ S ∈ (I.powersetCard l.1).attach,
            ((S.1.inf' (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
              ((Finset.mem_Icc.mp l.2).1.trans_eq
                (Finset.mem_powersetCard.mp S.2).2.symm))) A).card : ℤ) :=
  Finset.card_symmDiffFold_eq_inf' I A

/-- Indexed `Fin k` alternating inclusion–exclusion cardinality formula
(`Proposition \ref{set-theory-result}`). -/
theorem card_symmDiffFold_fin_eq {α : Type*} [DecidableEq α]
    (k : ℕ) (A : Fin k → Finset α) :
    ((Finset.symmDiffFold (Finset.univ : Finset (Fin k)) A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
            (((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i).card : ℤ) :=
  Finset.card_symmDiffFold_fin_eq k A

end SetPreliminaries

section CutSpaceLinearity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut-space linearity on binary symmetric difference:
`\delta(A ⊕ B) = \delta(A) ⊕ \delta(B)`. -/
theorem edgeBoundaryFinset_symmDiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    G.edgeBoundaryFinset (symmDiff A B) =
      symmDiff (G.edgeBoundaryFinset A) (G.edgeBoundaryFinset B) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [Finset.mem_symmDiff, sym2_mem_edgeBoundaryFinset_iff]
    tauto

/-- Cut-space vector space linearity over `\oplus` (`Lemma \ref{cutspace-vector-space}`):
`\delta(\bigoplus_{i \in S} f(i)) = \bigoplus_{i \in S} \delta(f(i))`. -/
theorem edgeBoundaryFinset_symmDiffFold {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset ι) (f : ι → Finset V) :
    G.edgeBoundaryFinset (Finset.symmDiffFold S f) =
      Finset.symmDiffFold S (fun i ↦ G.edgeBoundaryFinset (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.symmDiffFold_insert hi, Finset.symmDiffFold_insert hi,
      edgeBoundaryFinset_symmDiff G, ih]

/-- Cut-space linearity specialized to rooted-tree descendant sets (`S : Finset V`). -/
theorem edgeBoundaryFinset_symmDiffFold_descFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (S : Finset V) :
    G.edgeBoundaryFinset (Finset.symmDiffFold S (descFinset hT r)) =
      Finset.symmDiffFold S (fun v ↦ G.edgeBoundaryFinset (descFinset hT r v)) :=
  edgeBoundaryFinset_symmDiffFold G S (descFinset hT r)

/-- Cut-space linearity specialized to `k` vertices `v : Fin k → V`
(`Lemma \ref{cutspace-vector-space}`). -/
theorem edgeBoundaryFinset_symmDiffFold_descFinset_fin (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {k : ℕ} (v : Fin k → V) :
    G.edgeBoundaryFinset
        (Finset.symmDiffFold (Finset.univ : Finset (Fin k)) (fun i ↦ descFinset hT r (v i))) =
      Finset.symmDiffFold (Finset.univ : Finset (Fin k))
        (fun i ↦ G.edgeBoundaryFinset (descFinset hT r (v i))) :=
  edgeBoundaryFinset_symmDiffFold G (Finset.univ : Finset (Fin k))
    (fun i ↦ descFinset hT r (v i))

end CutSpaceLinearity

/-! ### Cut Characterization (`sub_parts/charac.tex` §2 and `thm:main_charac_lemma`) -/

section CutCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-vertex decomposition
`v^{\downarrow T} \oplus \bigoplus_{c \in \mathrm{children}_T(v)} c^{\downarrow T} = \{v\}`
used in the proof of `Proposition \ref{prop-A-can-be-written}`. -/
theorem descFinset_symmDiff_children {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (r v : V) :
    symmDiff (descFinset hT r v)
      (Finset.symmDiffFold (hT.childrenFinset r v) (descFinset hT r)) = {v} := by
  have hdisj : ((hT.childrenFinset r v : Finset V) : Set V).PairwiseDisjoint (descFinset hT r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hc₁ hc₂
    rw [Function.onFun, ← Finset.disjoint_coe, coe_descFinset, coe_descFinset]
    exact hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne
  have hbi : (hT.childrenFinset r v).biUnion (descFinset hT r) = (descFinset hT r v).erase v := by
    ext u
    rw [Finset.mem_biUnion, Finset.mem_erase, ← Finset.mem_coe, coe_descFinset, and_comm]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, huc⟩
      rw [hT.mem_childrenFinset_iff] at hc
      rw [← Finset.mem_coe, coe_descFinset] at huc
      refine (hT.mem_sector_ne_iff_existsUnique_child).mpr ⟨c, ⟨hc, huc⟩, ?_⟩
      rintro c' ⟨hc', huc'⟩
      by_contra hne
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc' hc hne) huc' huc
    · intro hu
      obtain ⟨c, ⟨hc, huc⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp hu
      refine ⟨c, (hT.mem_childrenFinset_iff).mpr hc, ?_⟩
      rwa [← Finset.mem_coe, coe_descFinset]
  rw [Finset.symmDiffFold_eq_biUnion_of_pairwiseDisjoint hdisj, hbi,
    Finset.symmDiff_eq_sdiff_of_subset (Finset.erase_subset _ _)]
  ext u
  by_cases h : u = v <;> simp [h]

private lemma mem_symmDiffFold_boundary_iff {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (A : Finset V) (hrA : r ∉ A) (n : ℕ) :
    ∀ x : V, T.vertexLength r x = n →
      (x ∈ Finset.symmDiffFold
        ((Finset.univ.erase r).filter fun v ↦ (v ∈ A) ≠ (hT.treeParent r v ∈ A))
        (descFinset hT r) ↔ x ∈ A) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hlen
    let S : Finset V :=
      (Finset.univ.erase r).filter fun v ↦ (v ∈ A) ≠ (hT.treeParent r v ∈ A)
    by_cases hxr : x = r
    · subst x
      have hnot : r ∉ Finset.symmDiffFold S (descFinset hT r) := by
        intro hrS
        obtain ⟨v, hvS, hrv⟩ := Finset.mem_biUnion.mp (Finset.symmDiffFold_subset_biUnion S _ hrS)
        have hvr : v ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hvS).1).1
        exact hvr (hT.isAncestor_root_iff.mp ((mem_descFinset_iff hT).mp hrv))
      exact iff_of_false hnot hrA
    · let p : V := hT.treeParent r x
      have hp_len : T.vertexLength r p + 1 = n := hlen ▸ hT.vertexLength_treeParent_add_one hxr
      have hp_ih : p ∈ Finset.symmDiffFold S (descFinset hT r) ↔ p ∈ A :=
        ih (T.vertexLength r p) (by omega) p rfl
      have hxp_not_anc : ¬hT.IsAncestor r x p := fun hanc ↦ by
        have hle := hT.vertexLength_le_of_isAncestor hanc
        omega
      have hxS_iff : x ∈ S ↔ ((x ∈ A) ≠ (p ∈ A)) := by simp [S, p, hxr]
      have hfilt : (S.filter fun v ↦ x ∈ descFinset hT r v) =
          if x ∈ S then insert x (S.filter fun v ↦ p ∈ descFinset hT r v)
          else S.filter fun v ↦ p ∈ descFinset hT r v := by
        split_ifs with hxS
        · ext v
          simp only [Finset.mem_filter, Finset.mem_insert, mem_descFinset_iff,
            hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr]
          exact ⟨fun ⟨hvS, h⟩ ↦ h.elim Or.inl fun hvp ↦ Or.inr ⟨hvS, hvp⟩,
            fun h ↦ h.elim (fun hvx ↦ hvx.symm ▸ ⟨hxS, Or.inl rfl⟩)
              fun ⟨hvS, hvp⟩ ↦ ⟨hvS, Or.inr hvp⟩⟩
        · ext v
          simp only [Finset.mem_filter, mem_descFinset_iff,
            hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr]
          refine ⟨fun ⟨hvS, hvx⟩ ↦ ?_, fun ⟨hvS, hvp⟩ ↦ ⟨hvS, Or.inr hvp⟩⟩
          rcases hvx with rfl | hvp
          · exact absurd hvS hxS
          · exact ⟨hvS, hvp⟩
      rw [Finset.mem_symmDiffFold_iff_odd] at hp_ih
      change x ∈ Finset.symmDiffFold S (descFinset hT r) ↔ x ∈ A
      rw [Finset.mem_symmDiffFold_iff_odd]
      change Odd (S.filter fun v ↦ x ∈ descFinset hT r v).card ↔ x ∈ A
      rw [hfilt]
      have hx_not_p : x ∉ S.filter fun v ↦ p ∈ descFinset hT r v := fun hmem ↦
        hxp_not_anc ((mem_descFinset_iff hT).mp (Finset.mem_filter.mp hmem).2)
      by_cases hdiff : (x ∈ A) ≠ (p ∈ A)
      · have hxS : x ∈ S := hxS_iff.mpr hdiff
        simp only [hxS, ↓reduceIte, Finset.card_insert_of_notMem hx_not_p, Nat.odd_add_one]
        tauto
      · have hxS : x ∉ S := fun h ↦ hdiff (hxS_iff.mp h)
        simp only [hxS, ↓reduceIte]
        tauto

/-- Every vertex subset `A` (or its complement `V \ A`) equals
`\bigoplus_{v \in S} v^{\downarrow T}` for some `S ⊆ V \ {r}`
(`Proposition \ref{prop-A-can-be-written}`). -/
theorem exists_eq_symmDiffFold_descFinset {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (A : Finset V) :
    ∃ S ⊆ Finset.univ.erase r,
      A = Finset.symmDiffFold S (descFinset hT r) ∨
        Finset.univ \ A = Finset.symmDiffFold S (descFinset hT r) := by
  by_cases hrA : r ∈ A
  · let B : Finset V := Finset.univ \ A
    have hrB : r ∉ B := by simp [B, hrA]
    let S : Finset V :=
      (Finset.univ.erase r).filter fun v ↦ (v ∈ B) ≠ (hT.treeParent r v ∈ B)
    refine ⟨S, Finset.filter_subset _ _, Or.inr ?_⟩
    ext x
    exact (mem_symmDiffFold_boundary_iff hT r B hrB (T.vertexLength r x) x rfl).symm
  · let S : Finset V :=
      (Finset.univ.erase r).filter fun v ↦ (v ∈ A) ≠ (hT.treeParent r v ∈ A)
    refine ⟨S, Finset.filter_subset _ _, Or.inl ?_⟩
    ext x
    exact (mem_symmDiffFold_boundary_iff hT r A hrA (T.vertexLength r x) x rfl).symm

omit [DecidableEq V] in
/-- If `u ≠ r`, `u ≠ v`, and `u ∈ v^{\downarrow T}`, then the parent `\pi_T(u)` also lies in
`v^{\downarrow T}` (`Proposition \ref{prop-both-u-parent-u-in-desc-v}`). -/
theorem treeParent_mem_descFinset {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hu : u ≠ r) (hne : u ≠ v) (hmem : u ∈ descFinset hT r v) :
    hT.treeParent r u ∈ descFinset hT r v := by
  rw [mem_descFinset_iff] at hmem ⊢
  rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hu).mp hmem with rfl | hpar
  · exact absurd rfl hne
  · exact hpar

/-- For any non-root vertex `v ≠ r` of a spanning tree `T ≤ G`, the unique tree edge in
`\delta(v^{\downarrow T})` is `e_T(v)` (`Proposition \ref{prop-only-tree-edge}`). -/
theorem edgeBoundaryFinset_descFinset_inter_tree_edgeFinset
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    G.edgeBoundaryFinset (descFinset hT r v) ∩ T.edgeFinset = {treeEdge hT r v} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Finset.mem_inter, sym2_mem_edgeBoundaryFinset_iff, mem_edgeFinset, mem_edgeSet,
      Finset.mem_singleton, treeEdge_def]
    constructor
    · rintro ⟨⟨_, hxy⟩, hTxy⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hTxy with hchild | hchild
      · rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact absurd ((mem_descFinset_iff hT).mpr
            (hT.isAncestor_trans ((mem_descFinset_iff hT).mp hx) hchild.isAncestor)) hy
        · have hyr : y ≠ r := hchild.ne_root
          have hxpar : x = hT.treeParent r y := (hT.isAncestor_treeParent_of_isChild hchild).symm
          have hyv : y = v := by
            by_contra hne
            exact hx (hxpar ▸ treeParent_mem_descFinset hT hyr hne hy)
          subst hyv hxpar
          rfl
      · rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · have hxr : x ≠ r := hchild.ne_root
          have hypar : y = hT.treeParent r x := (hT.isAncestor_treeParent_of_isChild hchild).symm
          have hxv : x = v := by
            by_contra hne
            exact hy (hypar ▸ treeParent_mem_descFinset hT hxr hne hx)
          subst hxv hypar
          exact Sym2.eq_swap
        · exact absurd ((mem_descFinset_iff hT).mpr
            (hT.isAncestor_trans ((mem_descFinset_iff hT).mp hy) hchild.isAncestor)) hx
    · intro heq
      have hpar : T.Adj (hT.treeParent r v) v := hT.adj_treeParent hv
      have hnot : hT.treeParent r v ∉ descFinset hT r v := by
        simpa only [← coe_descFinset, Finset.mem_coe] using
          hT.notMem_sector_of_isChild (hT.isChild_treeParent hv)
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · subst x y
        exact ⟨⟨hTG hpar, Or.inr ⟨self_mem_descFinset hT r v, hnot⟩⟩, hpar⟩
      · subst x y
        exact ⟨⟨hTG hpar.symm, Or.inl ⟨self_mem_descFinset hT r v, hnot⟩⟩, hpar.symm⟩

/-- For any `S ⊆ V \ {r}`, the tree edges in `\delta(\bigoplus_{v \in S} v^{\downarrow T})` are
precisely `{e_T(v) | v ∈ S}` (`Proposition \ref{claim-8a}`). -/
theorem tree_edgeFinset_inter_edgeBoundaryFinset_symmDiffFold
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) {S : Finset V}
    (hSr : S ⊆ Finset.univ.erase r) :
    T.edgeFinset ∩ G.edgeBoundaryFinset (Finset.symmDiffFold S (descFinset hT r)) =
      S.image (treeEdge hT r) := by
  rw [edgeBoundaryFinset_symmDiffFold_descFinset, Finset.inter_symmDiffFold]
  have hsingle : ∀ v ∈ S,
      T.edgeFinset ∩ G.edgeBoundaryFinset (descFinset hT r v) = {treeEdge hT r v} := by
    intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.mp (hSr hv)).1
    rw [Finset.inter_comm, edgeBoundaryFinset_descFinset_inter_tree_edgeFinset hTG hT hvr]
  rw [Finset.symmDiffFold_congr rfl hsingle]
  have hdisj :
      (S : Set V).PairwiseDisjoint (fun v ↦ ({treeEdge hT r v} : Finset (Sym2 V))) := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_singleton]
    have hur : u ≠ r := (Finset.mem_erase.mp (hSr hu)).1
    have hvr : v ≠ r := (Finset.mem_erase.mp (hSr hv)).1
    exact fun h ↦ huv ((treeEdge_eq_iff hT hur hvr).mp h)
  rw [Finset.symmDiffFold_eq_biUnion_of_pairwiseDisjoint hdisj, Finset.biUnion_singleton]

/-- If `\delta(A) ∩ E(T) = {e_T(v) | v ∈ S}`, then either `A` or `V \ A` equals
`\bigoplus_{v \in S} v^{\downarrow T}` (`Proposition \ref{prop-sec3-main}`). -/
theorem eq_symmDiffFold_descFinset_of_inter_tree_edgeFinset
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A : Finset V) {S : Finset V}
    (hcut : G.edgeBoundaryFinset A ∩ T.edgeFinset = S.image (treeEdge hT r)) :
    A = Finset.symmDiffFold S (descFinset hT r) ∨
      Finset.univ \ A = Finset.symmDiffFold S (descFinset hT r) := by
  have hSr : S ⊆ Finset.univ.erase r :=
    subset_erase_root_of_inter_eq_image_treeEdge hT r A S ((Finset.inter_comm _ _).trans hcut)
  obtain ⟨S', hS'r, hrepr⟩ := exists_eq_symmDiffFold_descFinset hT r A
  have hbound :
      G.edgeBoundaryFinset A =
        G.edgeBoundaryFinset (Finset.symmDiffFold S' (descFinset hT r)) := by
    rcases hrepr with hA | hAc
    · rw [hA]
    · have hcompl : Finset.univ \ A = Aᶜ := by
        ext x
        simp
      rw [← G.edgeBoundaryFinset_compl A, ← hcompl, hAc]
  have himg : S'.image (treeEdge hT r) = S.image (treeEdge hT r) := by
    rw [← tree_edgeFinset_inter_edgeBoundaryFinset_symmDiffFold hTG hT r hS'r, ← hbound,
      Finset.inter_comm, hcut]
  have hinj : ((Finset.univ.erase r : Finset V) : Set V).InjOn (treeEdge hT r) :=
    fun u hu v hv h ↦ (treeEdge_eq_iff hT (Finset.mem_erase.mp hu).1
      (Finset.mem_erase.mp hv).1).mp h
  have hSeq : S' = S := by
    ext x
    constructor
    · intro hxS'
      have hmem : treeEdge hT r x ∈ S.image (treeEdge hT r) :=
        himg ▸ Finset.mem_image_of_mem _ hxS'
      obtain ⟨y, hyS, heq⟩ := Finset.mem_image.mp hmem
      exact (hinj (hS'r hxS') (hSr hyS) heq.symm) ▸ hyS
    · intro hxS
      have hmem : treeEdge hT r x ∈ S'.image (treeEdge hT r) :=
        himg.symm ▸ Finset.mem_image_of_mem _ hxS
      obtain ⟨y, hyS', heq⟩ := Finset.mem_image.mp hmem
      exact (hinj (hSr hxS) (hS'r hyS') heq.symm) ▸ hyS'
  rwa [hSeq] at hrepr

private lemma edgeBoundaryFinset_eq_symmDiffFold_of_inter_tree_edgeFinset
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r)) :
    G.edgeBoundaryFinset A =
      Finset.symmDiffFold S (fun v ↦ G.edgeBoundaryFinset (descFinset hT r v)) := by
  have hrepr := eq_symmDiffFold_descFinset_of_inter_tree_edgeFinset hTG hT r A
    ((Finset.inter_comm _ _).trans hcut)
  rw [← edgeBoundaryFinset_symmDiffFold_descFinset]
  rcases hrepr with hA | hAc
  · rw [hA]
  · have hcompl : Finset.univ \ A = Aᶜ := by
      ext x
      simp
    rw [← G.edgeBoundaryFinset_compl A, ← hcompl, hAc]

/-- Closed-form cardinality formula for a `k`-respecting cut
(`Theorem \ref{thm:main_charac_lemma}`): if `E(T) ∩ \delta(A) = {e_T(v) | v ∈ S}`, then
`|\delta(A)|` equals the alternating inclusion–exclusion sum over nonempty subsets `S' ⊆ S`. -/
theorem card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r)) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 S.card,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S' ∈ S.powersetCard l,
            (((S'.biUnion fun v ↦ G.edgeBoundaryFinset (descFinset hT r v)).filter
              fun e ↦ ∀ v ∈ S', e ∈ G.edgeBoundaryFinset (descFinset hT r v)).card : ℤ) := by
  rw [edgeBoundaryFinset_eq_symmDiffFold_of_inter_tree_edgeFinset hTG hT r A S hcut]
  convert Finset.card_symmDiffFold_eq S (fun v ↦ G.edgeBoundaryFinset (descFinset hT r v))

/-- Closed-form cardinality formula for a `k`-respecting cut expressed via `Finset.inf'`
(`Theorem \ref{thm:main_charac_lemma}`). -/
theorem card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset_inf'
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r)) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      ∑ l ∈ (Finset.Icc 1 S.card).attach,
        (-1 : ℤ) ^ (l.1 - 1) * (2 : ℤ) ^ (l.1 - 1) *
          ∑ S' ∈ (S.powersetCard l.1).attach,
            ((S'.1.inf' (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
              ((Finset.mem_Icc.mp l.2).1.trans_eq
                (Finset.mem_powersetCard.mp S'.2).2.symm)))
              (fun v ↦ G.edgeBoundaryFinset (descFinset hT r v))).card : ℤ) := by
  rw [edgeBoundaryFinset_eq_symmDiffFold_of_inter_tree_edgeFinset hTG hT r A S hcut]
  exact Finset.card_symmDiffFold_eq_inf' S (fun v ↦ G.edgeBoundaryFinset (descFinset hT r v))

/-- Indexed `Fin k` version of `card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset` for
`k` distinct vertices `v : Fin k ↪ V` (`Theorem \ref{thm:main_charac_lemma}`). -/
theorem card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset_fin
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) (A : Finset V)
    {k : ℕ} (v : Fin k ↪ V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A =
      Finset.univ.image (fun i ↦ treeEdge hT r (v i))) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S' ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
            (((S'.biUnion fun i ↦ G.edgeBoundaryFinset (descFinset hT r (v i))).filter
              fun e ↦ ∀ i ∈ S',
                e ∈ G.edgeBoundaryFinset (descFinset hT r (v i))).card : ℤ) := by
  let S : Finset V := Finset.univ.image v
  have himg_cut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r) := by
    rw [hcut, Finset.image_image]
    rfl
  have hrepr := eq_symmDiffFold_descFinset_of_inter_tree_edgeFinset hTG hT r A
    ((Finset.inter_comm _ _).trans himg_cut)
  have hinj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).InjOn v :=
    fun _ _ _ _ h ↦ v.injective h
  have hbound : G.edgeBoundaryFinset A =
      Finset.symmDiffFold (Finset.univ : Finset (Fin k))
        (fun i ↦ G.edgeBoundaryFinset (descFinset hT r (v i))) := by
    rw [← edgeBoundaryFinset_symmDiffFold, ← Finset.symmDiffFold_image hinj (descFinset hT r)]
    rcases hrepr with hA | hAc
    · rw [hA]
    · have hcompl : Finset.univ \ A = Aᶜ := by
        ext x
        simp
      rw [← G.edgeBoundaryFinset_compl A, ← hcompl, hAc]
  rw [hbound]
  convert Finset.card_symmDiffFold_fin_eq k (fun i ↦ G.edgeBoundaryFinset (descFinset hT r (v i)))

/-- Spanning-tree edge-set variant of `card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset`
accepting `G.IsSpanningTree T.edgeSet` (`Theorem \ref{thm:main_charac_lemma}`). -/
theorem card_edgeBoundaryFinset_eq_of_isSpanningTree
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hspan : G.IsSpanningTree T.edgeSet) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A =
      S.image (treeEdge (isSpanningTree_edgeSet_iff.mp hspan).2 r)) :
    ((G.edgeBoundaryFinset A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 S.card,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S' ∈ S.powersetCard l,
            (((S'.biUnion fun v ↦ G.edgeBoundaryFinset
                (descFinset (isSpanningTree_edgeSet_iff.mp hspan).2 r v)).filter
              fun e ↦ ∀ v ∈ S', e ∈ G.edgeBoundaryFinset
                (descFinset (isSpanningTree_edgeSet_iff.mp hspan).2 r v)).card : ℤ) :=
  card_edgeBoundaryFinset_eq_of_inter_tree_edgeFinset
    (isSpanningTree_edgeSet_iff.mp hspan).1
    (isSpanningTree_edgeSet_iff.mp hspan).2 r A S hcut

end CutCharacterization

end Papers.arxiv_2210_13320

end

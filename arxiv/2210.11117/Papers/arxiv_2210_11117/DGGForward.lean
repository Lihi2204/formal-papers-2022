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

public import Papers.arxiv_2210_11117.Col0Decomposition
public import Papers.arxiv_2210_11117.TieredTrees

/-!
# Forward DGG Map from CNMs to Weight-Zero Fully-Tiered Trees

This module constructs the forward Dugan–Glennon–Gunnells–Steingrímsson (2019) map
`NonAmbiguousTree.cnmToFTT` sending an `n × n` complete non-ambiguous matrix (`CNM n`) to a
weight-`0` fully-tiered tree on `Fin n` with tiering `x ↦ (M.perm.symm x).rev`, together with
structural characterization lemmas for its root edges, column-`0` block edges, and branches.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmCol0Child`: the column vertex in `M.col0Cols i`
  attached to vertex `0` for each internal entry `(i, 0)` of `M`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmToFTT`: recursive construction of the weight-`0`
  fully-tiered tree associated to `M : CNM n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmToFTT_weight`, `cnmToFTT_tier`,
  `cnmToFTT_adj_zero_iff`, `cnmToFTT_adj_in_col0Cols_iff`, `cnmToFTT_branchVerts_eq`: public
  characterization lemmas for `cnmToFTT`.

## Source correspondence

- Forward DGG bijection: Chen and Ohlig, `arXiv:2210.11117v2`, Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Column-`0` attachment vertices and recursive forward construction -/

private theorem cnmCol0Child_set_nonempty {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints) :
    ((M.col0Cols i).filter fun w ↦
      (M.perm.symm ⟨0, M.pos⟩).rev < (M.perm.symm w).rev).Nonempty := by
  refine ⟨M.perm i, Finset.mem_filter.mpr
    ⟨(M.perm_mem_col0Cols_iff hi).mp (M.mem_col0Rows_self hi), ?_⟩⟩
  rw [M.perm.symm_apply_apply, Fin.rev_lt_rev]
  exact M.lt_col0Leaf_of_mem_col0Ints hi

/-- For each internal entry `(i, 0)` of `M`, `cnmCol0Child M hi` is the smallest column index `w`
in `M.col0Cols i` whose tier `(M.perm.symm w).rev` exceeds `(M.perm.symm 0).rev`. -/
noncomputable def cnmCol0Child {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints) : Fin n :=
  ((M.col0Cols i).filter fun w ↦
    (M.perm.symm ⟨0, M.pos⟩).rev < (M.perm.symm w).rev).min' (cnmCol0Child_set_nonempty M hi)

theorem cnmCol0Child_mem_col0Cols {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints) :
    cnmCol0Child M hi ∈ M.col0Cols i :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (cnmCol0Child_set_nonempty M hi))).1

theorem cnmCol0Child_tier_gt {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints) :
    (M.perm.symm ⟨0, M.pos⟩).rev < (M.perm.symm (cnmCol0Child M hi)).rev :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (cnmCol0Child_set_nonempty M hi))).2

theorem cnmCol0Child_pos {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints) :
    0 < (cnmCol0Child M hi).val :=
  M.col0Cols_pos hi (cnmCol0Child_mem_col0Cols M hi)

theorem cnmCol0Child_min {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints) {w : Fin n}
    (hw : w ∈ M.col0Cols i)
    (htw : (M.perm.symm ⟨0, M.pos⟩).rev < (M.perm.symm w).rev) :
    cnmCol0Child M hi ≤ w :=
  Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hw, htw⟩)

private theorem cnm_col0_right_lt_rev_iff {n : ℕ} (M : CNM n) {i : Fin n} (hi : i ∈ M.col0Ints)
    {b₁ b₂ : Fin (M.col0Cols i).card} :
    (M.perm.symm ((M.col0Cols i).orderIsoOfFin rfl b₁).1).rev <
      (M.perm.symm ((M.col0Cols i).orderIsoOfFin rfl b₂).1).rev ↔
      ((M.flattenCol0Block hi).perm.symm b₁).rev <
        ((M.flattenCol0Block hi).perm.symm b₂).rev := by
  let eR := (M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi)
  let M' := M.flattenCol0Block hi
  rw [M.flattenCol0Block_perm_symm_eq hi b₁, M.flattenCol0Block_perm_symm_eq hi b₂,
    Fin.rev_lt_rev, Fin.rev_lt_rev, Fin.lt_def, Fin.lt_def]
  change (eR (M'.perm.symm b₂)).1.val < (eR (M'.perm.symm b₁)).1.val ↔
    M'.perm.symm b₂ < M'.perm.symm b₁
  rw [← Fin.lt_def]
  exact eR.lt_iff_lt

private noncomputable def cnmToFTTStep (n : ℕ)
    (rec : ∀ m < n, (M' : CNM m) →
      {T : FullyTieredTree m // T.weight = 0 ∧ ∀ x, T.tier x = (M'.perm.symm x).rev})
    (M : CNM n) :
    {T : FullyTieredTree n // T.weight = 0 ∧ ∀ x, T.tier x = (M.perm.symm x).rev} := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact isEmptyElim M
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨⟨⊥, SimpleGraph.IsTree.of_subsingleton, 1, fun _ _ h _ ↦ False.elim h⟩,
        FullyTieredTree.weight_one _, fun x ↦ Subsingleton.elim _ _⟩
    · let col0 : Fin n := ⟨0, M.pos⟩
      let tierFn : Equiv.Perm (Fin n) := M.perm.symm.trans Fin.revPerm
      have htier_apply : ∀ x : Fin n, tierFn x = (M.perm.symm x).rev := fun _ ↦ rfl
      let Tsub (i : Fin n) (hi : i ∈ M.col0Ints) :=
        rec (M.col0Cols i).card (M.card_col0Cols_lt hi) (M.flattenCol0Block hi)
      let G : SimpleGraph (Fin n) :=
        { Adj := fun x y ↦
            (x = col0 ∧ ∃ i, ∃ hi : i ∈ M.col0Ints, y = cnmCol0Child M hi) ∨
            (y = col0 ∧ ∃ i, ∃ hi : i ∈ M.col0Ints, x = cnmCol0Child M hi) ∨
            (∃ i, ∃ hi : i ∈ M.col0Ints,
              ∃ hx : x ∈ M.col0Cols i, ∃ hy : y ∈ M.col0Cols i,
                (Tsub i hi).1.graph.Adj
                  (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨x, hx⟩)
                  (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨y, hy⟩))
          symm := ⟨fun x y h ↦ by
            rcases h with h1 | h2 | ⟨i, hi, hx, hy, hadj⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨i, hi, hy, hx, hadj.symm⟩)⟩
          loopless := ⟨fun x h ↦ by
            rcases h with ⟨rfl, i, hi, heq⟩ | ⟨rfl, i, hi, heq⟩ | ⟨_, _, _, _, hadj⟩
            · have hpos := cnmCol0Child_pos M hi; rw [← heq] at hpos; exact Nat.lt_irrefl 0 hpos
            · have hpos := cnmCol0Child_pos M hi; rw [← heq] at hpos; exact Nat.lt_irrefl 0 hpos
            · exact (Tsub _ _).1.graph.loopless.irrefl _ hadj⟩ }
      have hAdj_col0 : ∀ y : Fin n,
          G.Adj col0 y ↔ ∃ i, ∃ hi : i ∈ M.col0Ints, y = cnmCol0Child M hi :=
        fun y ↦ ⟨fun h ↦ by
          rcases h with ⟨_, h⟩ | ⟨_, i, hi, heq⟩ | ⟨i, hi, hx, _, _⟩
          · exact h
          · exfalso
            have hpos := cnmCol0Child_pos M hi
            rw [← heq] at hpos
            exact Nat.lt_irrefl 0 hpos
          · exact absurd hx (M.col0_notin_col0Cols hi), fun h ↦ Or.inl ⟨rfl, h⟩⟩
      have hAdj_in : ∀ {i : Fin n} (hi : i ∈ M.col0Ints) {x y : Fin n}
          (hx : x ∈ M.col0Cols i) (hy : y ∈ M.col0Cols i),
          G.Adj x y ↔
            (Tsub i hi).1.graph.Adj
              (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨x, hx⟩)
              (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨y, hy⟩) := fun {i} hi x y hx hy ↦ by
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i', hi', hx', _, hadj⟩)
          · exact absurd hx (M.col0_notin_col0Cols hi)
          · exact absurd hy (M.col0_notin_col0Cols hi)
          · have hi_eq : i = i' := by
              by_contra hne
              exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne hi hi' hne) hx hx'
            subst hi_eq
            exact hadj
        · exact fun hadj ↦ Or.inr (Or.inr ⟨i, hi, hx, hy, hadj⟩)
      have hAdj_same : ∀ {i : Fin n} (hi : i ∈ M.col0Ints) {x y : Fin n},
          x ∈ M.col0Cols i → G.Adj x y → y ≠ col0 → y ∈ M.col0Cols i := by
        intro i hi x y hx hxy hy0
        rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i', hi', hx', hy', _⟩
        · exact absurd hx (M.col0_notin_col0Cols hi)
        · exact absurd rfl hy0
        · have hi_eq : i = i' := by
            by_contra hne
            exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne hi hi' hne) hx hx'
          subst hi_eq
          exact hy'
      let hHom (i : Fin n) (hi : i ∈ M.col0Ints) : (Tsub i hi).1.graph →g G :=
        { toFun := fun a ↦ ((M.col0Cols i).orderIsoOfFin rfl a).1
          map_rel' := fun {a b} hab ↦ Or.inr (Or.inr ⟨i, hi, ((M.col0Cols i).orderIsoOfFin rfl a).2,
            ((M.col0Cols i).orderIsoOfFin rfl b).2, by
              rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
              exact hab⟩) }
      have hReach0 : ∀ x : Fin n, G.Reachable col0 x := fun x ↦ by
        by_cases hx0 : x = col0
        · subst hx0; exact .rfl
        · have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h ↦ hx0 (Fin.ext h))
          obtain ⟨i, hi, hxC⟩ := M.exists_col0Int_of_pos_col hxpos
          let eC := (M.col0Cols i).orderIsoOfFin rfl
          have hstep : G.Adj col0 (cnmCol0Child M hi) := (hAdj_col0 _).mpr ⟨i, hi, rfl⟩
          have hreach_sub : (Tsub i hi).1.graph.Reachable
              (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩) (eC.symm ⟨x, hxC⟩) :=
            (Tsub i hi).1.isTree.connected _ _
          have hreach_G : G.Reachable (cnmCol0Child M hi) x := by
            have hmap := hreach_sub.map (hHom i hi)
            have hstart : (hHom i hi)
                (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩) =
                cnmCol0Child M hi :=
              congrArg Subtype.val (((M.col0Cols i).orderIsoOfFin rfl).apply_symm_apply _)
            have hend : (hHom i hi) (eC.symm ⟨x, hxC⟩) = x :=
              congrArg Subtype.val (((M.col0Cols i).orderIsoOfFin rfl).apply_symm_apply _)
            rwa [hstart, hend] at hmap
          exact (SimpleGraph.Adj.reachable hstep).trans hreach_G
      have hConn : G.Connected :=
        @SimpleGraph.Connected.mk _ G (fun x y ↦ (hReach0 x).symm.trans (hReach0 y)) ⟨col0⟩
      have hEdgeCard : G.edgeFinset.card + 1 = n := by
        let S0 : Finset (Sym2 (Fin n)) :=
          M.col0Ints.attach.image fun i ↦ s(col0, cnmCol0Child M i.2)
        let fEdge (i : Fin n) : Sym2 (Fin (M.col0Cols i).card) → Sym2 (Fin n) :=
          Sym2.map fun a ↦ ((M.col0Cols i).orderIsoOfFin rfl a).1
        have hfEdge_inj : ∀ i, Function.Injective (fEdge i) := fun i ↦
          Sym2.map.injective fun _ _ h ↦
            ((M.col0Cols i).orderIsoOfFin rfl).injective (Subtype.ext h)
        let Ssub (i : Fin n) (hi : i ∈ M.col0Ints) : Finset (Sym2 (Fin n)) :=
          (Tsub i hi).1.graph.edgeFinset.image (fEdge i)
        have hS0_card : S0.card = M.col0Ints.card := by
          rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
            rw [Sym2.eq_iff] at hab
            rcases hab with ⟨_, hu⟩ | ⟨_, h0'⟩
            · exact Subtype.ext (by
                by_contra hne
                exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne a.2 b.2 hne)
                  (cnmCol0Child_mem_col0Cols M a.2) (hu ▸ cnmCol0Child_mem_col0Cols M b.2))
            · exfalso
              have hpos := cnmCol0Child_pos M a.2
              have heq := congrArg Fin.val h0'
              rw [heq] at hpos
              exact Nat.lt_irrefl 0 hpos)]
          exact Finset.card_attach
        have hSsub_card : ∀ i (hi : i ∈ M.col0Ints),
            (Ssub i hi).card = (M.col0Cols i).card - 1 := by
          intro i hi
          have hT := (Tsub i hi).1.isTree.card_edgeFinset
          rw [Fintype.card_fin] at hT
          dsimp [Ssub]
          rw [Finset.card_image_of_injective _ (hfEdge_inj i)]
          omega
        have hE_eq : G.edgeFinset =
            S0 ∪ M.col0Ints.attach.biUnion fun i ↦ Ssub i.1 i.2 := by
          ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
              Finset.mem_biUnion, Finset.mem_attach, true_and, S0, Ssub]
            simp only [Finset.mem_image, Finset.mem_attach, true_and, SimpleGraph.mem_edgeFinset]
            constructor
            · intro hadj
              rcases hadj with ⟨rfl, i, hi, rfl⟩ | ⟨rfl, i, hi, rfl⟩ | ⟨i, hi, hx, hy, hadj⟩
              · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
              · exact Or.inl ⟨⟨i, hi⟩, Sym2.eq_swap⟩
              · refine Or.inr ⟨⟨i, hi⟩, s(((M.col0Cols i).orderIsoOfFin rfl).symm ⟨x, hx⟩,
                  ((M.col0Cols i).orderIsoOfFin rfl).symm ⟨y, hy⟩), hadj, ?_⟩
                change Sym2.map _ _ = _
                rw [Sym2.map_mk, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
            · rintro (⟨⟨i, hi⟩, heq⟩ | ⟨⟨i, hi⟩, e', he', heq⟩)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, i, hi, rfl⟩
                · exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
              · induction e' using Sym2.ind with
                | _ a b =>
                  simp only [SimpleGraph.mem_edgeSet] at he'
                  change Sym2.map _ _ = _ at heq
                  rw [Sym2.map_mk, Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · refine Or.inr (Or.inr ⟨i, hi, ((M.col0Cols i).orderIsoOfFin rfl a).2,
                      ((M.col0Cols i).orderIsoOfFin rfl b).2, ?_⟩)
                    dsimp only
                    rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
                    exact he'
                  · refine Or.inr (Or.inr ⟨i, hi, ((M.col0Cols i).orderIsoOfFin rfl b).2,
                      ((M.col0Cols i).orderIsoOfFin rfl a).2, ?_⟩)
                    dsimp only
                    rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
                    exact he'.symm
        have hdisj_S0 : Disjoint S0 (M.col0Ints.attach.biUnion fun i ↦ Ssub i.1 i.2) := by
          rw [Finset.disjoint_left]
          intro e he0 heu
          simp only [S0, Finset.mem_image, Finset.mem_attach, true_and, Ssub, fEdge,
            Finset.mem_biUnion] at he0 heu
          rcases he0 with ⟨⟨i, hi⟩, rfl⟩
          rcases heu with ⟨⟨j, hj⟩, e', _, heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · have h1' : ((M.col0Cols j).orderIsoOfFin rfl a).1 = ⟨0, M.pos⟩ := h1
              exact M.col0_notin_col0Cols hj (h1' ▸ ((M.col0Cols j).orderIsoOfFin rfl a).2)
            · have h2' : ((M.col0Cols j).orderIsoOfFin rfl b).1 = ⟨0, M.pos⟩ := h2
              exact M.col0_notin_col0Cols hj (h2' ▸ ((M.col0Cols j).orderIsoOfFin rfl b).2)
        have hdisj_sub : ∀ i₁ ∈ M.col0Ints.attach, ∀ i₂ ∈ M.col0Ints.attach,
            i₁ ≠ i₂ → Disjoint (Ssub i₁.1 i₁.2) (Ssub i₂.1 i₂.2) := by
          intro ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _ hne
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          simp only [Ssub, fEdge, Finset.mem_image] at he₁ he₂
          rcases he₁ with ⟨e₁, _, heq₁⟩
          rcases he₂ with ⟨e₂, _, heq₂⟩
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with
            | _ a₂ b₂ =>
              have heq := heq₁.trans heq₂.symm
              rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
              have hne' : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext h)
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne hi₁ hi₂ hne')
                  (h1 ▸ ((M.col0Cols i₁).orderIsoOfFin rfl a₁).2)
                  ((M.col0Cols i₂).orderIsoOfFin rfl a₂).2
              · exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne hi₁ hi₂ hne')
                  (h1 ▸ ((M.col0Cols i₁).orderIsoOfFin rfl a₁).2)
                  ((M.col0Cols i₂).orderIsoOfFin rfl b₂).2
        have hcol_part : M.col0Ints.attach.biUnion (fun i ↦ M.col0Cols i.1) =
            Finset.univ.erase col0 := by
          ext c
          simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_erase,
            Finset.mem_univ, and_true, Subtype.exists]
          constructor
          · rintro ⟨i, hi, hc⟩ h
            rw [h] at hc
            exact M.col0_notin_col0Cols hi hc
          · intro hc0
            obtain ⟨i, hi, hc⟩ :=
              M.exists_col0Int_of_pos_col (Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h))
            exact ⟨i, hi, hc⟩
        have hcol_sum : ∑ i ∈ M.col0Ints.attach, (M.col0Cols i.1).card = n - 1 := by
          have hdisj_C : ∀ i₁ ∈ M.col0Ints.attach, ∀ i₂ ∈ M.col0Ints.attach,
              i₁ ≠ i₂ → Disjoint (M.col0Cols i₁.1) (M.col0Cols i₂.1) := fun ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _
                hne ↦ M.disjoint_col0Cols_of_ne hi₁ hi₂ (fun h ↦ hne (Subtype.ext h))
          rw [← Finset.card_biUnion hdisj_C, hcol_part,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hE_eq, Finset.card_union_of_disjoint hdisj_S0, Finset.card_biUnion hdisj_sub, hS0_card]
        have hsum_sub : ∑ i ∈ M.col0Ints.attach, (Ssub i.1 i.2).card + M.col0Ints.card =
            ∑ i ∈ M.col0Ints.attach, (M.col0Cols i.1).card := by
          have hsum_add : ∑ i ∈ M.col0Ints.attach, ((Ssub i.1 i.2).card + 1) =
              ∑ i ∈ M.col0Ints.attach, (M.col0Cols i.1).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hSsub_card i.1 i.2]
            have hpos := M.card_col0Cols_pos i.2
            omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
            at hsum_add
          exact hsum_add
        rw [add_comm M.col0Ints.card _, hsum_sub, hcol_sum]
        have hpos := M.pos
        omega
      have hTree : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hConn, by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
          Fintype.card_fin]
        exact hEdgeCard⟩
      have hTierMono : ∀ ⦃u v : Fin n⦄, G.Adj u v → u < v → tierFn u < tierFn v := by
        intro u v huv hlt
        rcases huv with ⟨rfl, i, hi, rfl⟩ | ⟨hv0, i, hi, rfl⟩ | ⟨i, hi, hu, hv, hadj⟩
        · exact cnmCol0Child_tier_gt M hi
        · exfalso
          rw [hv0] at hlt
          exact Nat.not_lt_zero _ hlt
        · let eC := (M.col0Cols i).orderIsoOfFin rfl
          have hsub_lt : eC.symm ⟨u, hu⟩ < eC.symm ⟨v, hv⟩ := eC.symm.strictMono hlt
          have hsub_tier := (Tsub i hi).1.tier_mono hadj hsub_lt
          rw [(Tsub i hi).2.2 _, (Tsub i hi).2.2 _] at hsub_tier
          rw [htier_apply, htier_apply]
          have heq1 : (eC (eC.symm ⟨u, hu⟩)).1 = u := congrArg Subtype.val (eC.apply_symm_apply _)
          have heq2 : (eC (eC.symm ⟨v, hv⟩)).1 = v := congrArg Subtype.val (eC.apply_symm_apply _)
          rw [← heq1, ← heq2]
          exact (cnm_col0_right_lt_rev_iff M hi).mpr hsub_tier
      let T : FullyTieredTree n := ⟨G, hTree, tierFn, hTierMono⟩
      have hBranch : ∀ (i : Fin n) (hi : i ∈ M.col0Ints),
          branchVerts G Finset.univ col0 (cnmCol0Child M hi) = M.col0Cols i := by
        intro i hi
        ext w
        rw [mem_branchVerts_iff]
        constructor
        · rintro ⟨_, hw0, hu', hw', hr⟩
          obtain ⟨p⟩ := hr
          suffices h : ∀ (a b : ((Finset.univ.erase col0 : Finset (Fin n)) : Set (Fin n))),
              (G.induce ((Finset.univ.erase col0 : Finset (Fin n)) : Set (Fin n))).Walk a b →
              a.1 ∈ M.col0Cols i → b.1 ∈ M.col0Cols i from h _ _ p (cnmCol0Child_mem_col0Cols M hi)
          intro a b q ha
          induction q with
          | nil => exact ha
          | @cons x y z hxy q' ihq =>
            exact ihq (hAdj_same hi ha hxy (Finset.mem_erase.mp y.2).1)
        · intro hwC
          have hw0 : w ≠ col0 := fun h ↦ by
            rw [h] at hwC
            exact M.col0_notin_col0Cols hi hwC
          have hu0 : cnmCol0Child M hi ≠ col0 := fun h ↦ by
            have hc := cnmCol0Child_mem_col0Cols M hi
            rw [h] at hc
            exact M.col0_notin_col0Cols hi hc
          refine ⟨Finset.mem_univ w, hw0, by simp [hu0], by simp [hw0], ?_⟩
          let eC := (M.col0Cols i).orderIsoOfFin rfl
          have hreach_sub := (Tsub i hi).1.isTree.connected
            (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩) (eC.symm ⟨w, hwC⟩)
          let hom : (Tsub i hi).1.graph →g
              G.induce ((Finset.univ.erase col0 : Finset (Fin n)) : Set (Fin n)) :=
            { toFun := fun a ↦ ⟨(eC a).1, Finset.mem_erase.mpr
                ⟨fun h ↦ by
                  have ha := (eC a).2
                  rw [h] at ha
                  exact M.col0_notin_col0Cols hi ha, Finset.mem_univ _⟩⟩
              map_rel' := fun {a b} hab ↦ by
                change G.Adj (eC a).1 (eC b).1
                rw [hAdj_in hi (eC a).2 (eC b).2]
                dsimp only [eC]
                rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
                exact hab }
          have hmap := hreach_sub.map hom
          have hstart : hom (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩) =
              ⟨cnmCol0Child M hi, by simp [hu0]⟩ := by
            apply Subtype.ext
            change (eC (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩)).1 = _
            exact congrArg Subtype.val (eC.apply_symm_apply _)
          have hend : hom (eC.symm ⟨w, hwC⟩) = ⟨w, by simp [hw0]⟩ := by
            apply Subtype.ext
            change (eC (eC.symm ⟨w, hwC⟩)).1 = _
            exact congrArg Subtype.val (eC.apply_symm_apply _)
          rwa [hstart, hend] at hmap
      have hWeight : T.weight = 0 := by
        rw [T.weight_eq_sum M.pos]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have huAdj := (Finset.mem_filter.mp u.2).2
        obtain ⟨i, hi, hu_eq⟩ := (hAdj_col0 u.1).mp huAdj
        have hB : branchVerts T.graph Finset.univ col0 u.1 = M.col0Cols i := by
          change branchVerts G Finset.univ col0 u.1 = M.col0Cols i
          rw [hu_eq]
          exact hBranch i hi
        have hloc : branchLocalWeight T.graph T.tier Finset.univ col0 u.1 = 0 := by
          rw [branchLocalWeight_eq_zero_iff]
          intro w hw ⟨htw, hwu⟩
          rw [hB] at hw
          have hle := cnmCol0Child_min M hi hw htw
          rw [← hu_eq] at hle
          exact not_lt_of_ge hle hwu
        let eC := (M.col0Cols i).orderIsoOfFin rfl
        have hB_tree : (T.graph.induce
            ((branchVerts T.graph Finset.univ col0 u.1 : Finset (Fin n)) :
              Set (Fin n))).IsTree :=
          isTree_induce_branchVerts (isTree_induce_univ T.isTree)
            (Finset.mem_univ u.1) huAdj.ne'
        have hB_set : ((branchVerts T.graph Finset.univ col0 u.1 : Finset (Fin n)) :
            Set (Fin n)) = ((M.col0Cols i : Finset (Fin n)) : Set (Fin n)) := by
          ext x
          simp [hB]
        let eIso : ((branchVerts T.graph Finset.univ col0 u.1 : Finset (Fin n)) :
            Set (Fin n)) ≃o Fin (M.col0Cols i).card :=
          (Set.orderIsoOfEq _ _ hB_set).trans eC.symm
        have heIso_apply : ∀ x : ((branchVerts T.graph Finset.univ col0 u.1 : Finset (Fin n)) :
            Set (Fin n)), eIso x = eC.symm ⟨x.1, hB ▸ x.2⟩ := by
          intro x
          dsimp only [eIso, Set.orderIsoOfEq, RelIso.trans_apply, Equiv.setCongr_apply]
          rfl
        have heAdj : ∀ x y : ((branchVerts T.graph Finset.univ col0 u.1 :
            Finset (Fin n)) : Set (Fin n)),
            (Tsub i hi).1.graph.Adj (eIso x) (eIso y) ↔ T.graph.Adj x.1 y.1 := by
          intro x y
          rw [heIso_apply, heIso_apply]
          exact (hAdj_in hi (hB ▸ x.2) (hB ▸ y.2)).symm
        have heTier : ∀ x y : ((branchVerts T.graph Finset.univ col0 u.1 :
            Finset (Fin n)) : Set (Fin n)),
            (Tsub i hi).1.tier (eIso x) < (Tsub i hi).1.tier (eIso y) ↔
              T.tier x.1 < T.tier y.1 := by
          intro x y
          have hxC : x.1 ∈ M.col0Cols i := hB ▸ x.2
          have hyC : y.1 ∈ M.col0Cols i := hB ▸ y.2
          rw [heIso_apply, heIso_apply, (Tsub i hi).2.2 _, (Tsub i hi).2.2 _, htier_apply,
            htier_apply]
          have heq1 : (eC (eC.symm ⟨x.1, hxC⟩)).1 = x.1 :=
            congrArg Subtype.val (eC.apply_symm_apply _)
          have heq2 : (eC (eC.symm ⟨y.1, hyC⟩)).1 = y.1 :=
            congrArg Subtype.val (eC.apply_symm_apply _)
          conv_rhs => rw [← heq1, ← heq2]
          exact (cnm_col0_right_lt_rev_iff M hi).symm
        have hsub : subWeight T.graph T.tier
            (branchVerts T.graph Finset.univ col0 u.1) hB_tree = 0 := by
          rw [subWeight_eq_weight_of_orderIso hB_tree (Tsub i hi).1 eIso heAdj heTier]
          exact (Tsub i hi).2.1
        change branchLocalWeight T.graph T.tier Finset.univ ⟨0, M.pos⟩ u.1 +
          subWeight T.graph T.tier
            (branchVerts T.graph Finset.univ ⟨0, M.pos⟩ u.1) _ = 0
        rw [hloc, hsub]
      exact ⟨T, hWeight, htier_apply⟩

/-- Forward DGG map sending `M : CNM n` to a weight-`0` `FullyTieredTree n` with tiering
`x ↦ (M.perm.symm x).rev`. -/
noncomputable def cnmToFTT :
    ∀ n : ℕ, (M : CNM n) →
      {T : FullyTieredTree n // T.weight = 0 ∧ ∀ x, T.tier x = (M.perm.symm x).rev}
  | n => Nat.strongRecOn (motive := fun n ↦ (M : CNM n) →
      {T : FullyTieredTree n // T.weight = 0 ∧ ∀ x, T.tier x = (M.perm.symm x).rev})
      n (fun k ih ↦ cnmToFTTStep k ih)

private theorem cnmToFTT_eq (n : ℕ) (M : CNM n) :
    cnmToFTT n M = cnmToFTTStep n (fun m _ ↦ cnmToFTT m) M := by
  dsimp only [cnmToFTT]
  rw [Nat.strongRecOn_eq]

/-- The tree `(cnmToFTT n M).1` has weight `0`. -/
theorem cnmToFTT_weight (n : ℕ) (M : CNM n) : (cnmToFTT n M).1.weight = 0 :=
  (cnmToFTT n M).2.1

/-- The tiering of `(cnmToFTT n M).1` maps `x` to `(M.perm.symm x).rev`. -/
theorem cnmToFTT_tier (n : ℕ) (M : CNM n) (x : Fin n) :
    (cnmToFTT n M).1.tier x = (M.perm.symm x).rev :=
  (cnmToFTT n M).2.2 x

private theorem cnmToFTT_adj_iff {n : ℕ} (hn : 2 ≤ n) (M : CNM n) (x y : Fin n) :
    (cnmToFTT n M).1.graph.Adj x y ↔
      (x = ⟨0, M.pos⟩ ∧ ∃ i, ∃ hi : i ∈ M.col0Ints, y = cnmCol0Child M hi) ∨
      (y = ⟨0, M.pos⟩ ∧ ∃ i, ∃ hi : i ∈ M.col0Ints, x = cnmCol0Child M hi) ∨
      (∃ i, ∃ hi : i ∈ M.col0Ints,
        ∃ hx : x ∈ M.col0Cols i, ∃ hy : y ∈ M.col0Cols i,
          (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi)).1.graph.Adj
            (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨x, hx⟩)
            (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨y, hy⟩)) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [cnmToFTT_eq, cnmToFTTStep, dite_eq_right hn0, dite_eq_right hn1]

/-- For `2 ≤ n`, the neighbors of vertex `0` in `(cnmToFTT n M).1` are precisely the column-`0`
attachment vertices `cnmCol0Child M hi` for `i ∈ M.col0Ints`. -/
theorem cnmToFTT_adj_zero_iff {n : ℕ} (hn : 2 ≤ n) (M : CNM n) (y : Fin n) :
    (cnmToFTT n M).1.graph.Adj ⟨0, M.pos⟩ y ↔
      ∃ i, ∃ hi : i ∈ M.col0Ints, y = cnmCol0Child M hi := by
  rw [cnmToFTT_adj_iff hn]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, i, hi, heq⟩ | ⟨i, hi, hx, _, _⟩)
    · exact h
    · exfalso
      have hpos := cnmCol0Child_pos M hi
      rw [← heq] at hpos
      exact Nat.lt_irrefl 0 hpos
    · exact absurd hx (M.col0_notin_col0Cols hi)
  · exact fun h ↦ Or.inl ⟨rfl, h⟩

/-- For `2 ≤ n`, adjacency inside each column-`0` block `M.col0Cols i` in `(cnmToFTT n M).1`
agrees with adjacency in the recursive tree `(cnmToFTT _ (M.flattenCol0Block hi)).1`. -/
theorem cnmToFTT_adj_in_col0Cols_iff {n : ℕ} (hn : 2 ≤ n) (M : CNM n) {i : Fin n}
    (hi : i ∈ M.col0Ints) {x y : Fin n} (hx : x ∈ M.col0Cols i) (hy : y ∈ M.col0Cols i) :
    (cnmToFTT n M).1.graph.Adj x y ↔
      (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi)).1.graph.Adj
        (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨x, hx⟩)
        (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨y, hy⟩) := by
  rw [cnmToFTT_adj_iff hn]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i', hi', hx', _, hadj⟩)
    · exact absurd hx (M.col0_notin_col0Cols hi)
    · exact absurd hy (M.col0_notin_col0Cols hi)
    · have hi_eq : i = i' := by
        by_contra hne
        exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne hi hi' hne) hx hx'
      subst hi_eq
      exact hadj
  · exact fun hadj ↦ Or.inr (Or.inr ⟨i, hi, hx, hy, hadj⟩)

/-- For `2 ≤ n`, the branch of `(cnmToFTT n M).1` from `0` through `cnmCol0Child M hi` has
vertex set `M.col0Cols i`. -/
theorem cnmToFTT_branchVerts_eq {n : ℕ} (hn : 2 ≤ n) (M : CNM n) {i : Fin n}
    (hi : i ∈ M.col0Ints) :
    branchVerts (cnmToFTT n M).1.graph Finset.univ ⟨0, M.pos⟩ (cnmCol0Child M hi) =
      M.col0Cols i := by
  let col0 : Fin n := ⟨0, M.pos⟩
  let G := (cnmToFTT n M).1.graph
  let eC := (M.col0Cols i).orderIsoOfFin rfl
  let Tsub := (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi)).1
  ext w
  rw [mem_branchVerts_iff]
  constructor
  · rintro ⟨_, hw0, _, _, hr⟩
    obtain ⟨p⟩ := hr
    suffices h : ∀ (a b : ((Finset.univ.erase col0 : Finset (Fin n)) : Set (Fin n))),
        (G.induce ((Finset.univ.erase col0 : Finset (Fin n)) : Set (Fin n))).Walk a b →
        a.1 ∈ M.col0Cols i → b.1 ∈ M.col0Cols i from
      h _ _ p (cnmCol0Child_mem_col0Cols M hi)
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y z hxy q' ihq =>
      have hy0 : y.1 ≠ col0 := (Finset.mem_erase.mp y.2).1
      have hxyG : G.Adj x.1 y.1 := hxy
      have hyC : y.1 ∈ M.col0Cols i := by
        rcases (cnmToFTT_adj_iff hn M x.1 y.1).mp hxyG with
          ⟨hx0, _⟩ | ⟨hy0', _⟩ | ⟨i', hi', hx', hy', _⟩
        · rw [hx0] at ha
          exact absurd ha (M.col0_notin_col0Cols hi)
        · exact absurd hy0' hy0
        · have hi_eq : i = i' := by
            by_contra hne
            exact Finset.disjoint_left.mp (M.disjoint_col0Cols_of_ne hi hi' hne) ha hx'
          subst hi_eq
          exact hy'
      exact ihq hyC
  · intro hwC
    have hw0 : w ≠ col0 := fun h ↦ by
      rw [h] at hwC
      exact M.col0_notin_col0Cols hi hwC
    have hu0 : cnmCol0Child M hi ≠ col0 := fun h ↦ by
      have hc := cnmCol0Child_mem_col0Cols M hi
      rw [h] at hc
      exact M.col0_notin_col0Cols hi hc
    have hw0' : w ≠ ⟨0, M.pos⟩ := hw0
    have hu0' : cnmCol0Child M hi ≠ ⟨0, M.pos⟩ := hu0
    refine ⟨Finset.mem_univ w, hw0', by simp [hu0'], by simp [hw0'], ?_⟩
    have hreach_sub := Tsub.isTree.connected
      (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩) (eC.symm ⟨w, hwC⟩)
    let hom : Tsub.graph →g G.induce ((Finset.univ.erase col0 : Finset (Fin n)) : Set (Fin n)) :=
      { toFun := fun a ↦ ⟨(eC a).1, Finset.mem_erase.mpr
          ⟨fun h ↦ by
            have ha := (eC a).2
            rw [h] at ha
            exact M.col0_notin_col0Cols hi ha, Finset.mem_univ _⟩⟩
        map_rel' := fun {a b} hab ↦ by
          change (cnmToFTT n M).1.graph.Adj (eC a).1 (eC b).1
          rw [cnmToFTT_adj_in_col0Cols_iff hn M hi (eC a).2 (eC b).2]
          dsimp only [eC]
          rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
          exact hab }
    have hmap := hreach_sub.map hom
    have hstart : hom (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩) =
        ⟨cnmCol0Child M hi, by simp [hu0]⟩ := by
      apply Subtype.ext
      change (eC (eC.symm ⟨cnmCol0Child M hi, cnmCol0Child_mem_col0Cols M hi⟩)).1 = _
      exact congrArg Subtype.val (eC.apply_symm_apply _)
    have hend : hom (eC.symm ⟨w, hwC⟩) = ⟨w, by simp [hw0]⟩ := by
      apply Subtype.ext
      change (eC (eC.symm ⟨w, hwC⟩)).1 = _
      exact congrArg Subtype.val (eC.apply_symm_apply _)
    rwa [hstart, hend] at hmap

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

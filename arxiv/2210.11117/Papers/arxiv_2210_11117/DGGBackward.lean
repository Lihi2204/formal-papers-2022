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
# Backward DGG Map from Weight-Zero Fully-Tiered Trees to CNMs

This module constructs the backward Dugan–Glennon–Gunnells–Steingrímsson (2019) map
`NonAmbiguousTree.fttToCNM` sending a weight-`0` fully-tiered tree `T : FullyTieredTree n` to an
`n × n` complete non-ambiguous matrix (`CNM n`) with `M.perm.symm x = (T.tier x).rev`, together
with structural characterization lemmas for its vertices, column-`0` internal rows, and row/column
blocks.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.fttBranchRows`: the row indices `(T.tier x).rev`
  associated to vertices `x` in a root branch of `T`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.fttBranchMinRow`: the minimum row index in a root
  branch of `T`, placed in column `0` of `fttToCNM`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.fttFlattenBranch`: order-rescaled weight-`0`
  fully-tiered subtree induced on a root branch of `T`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.fttToCNM`: recursive construction of the `CNM n`
  associated to a weight-`0` `FullyTieredTree n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.fttToCNM_perm_symm`, `mem_fttToCNM_vertices_iff`,
  `mem_fttToCNM_col0_iff`, `mem_fttToCNM_col0Ints_iff`, `fttToCNM_col0Cols_eq`,
  `fttToCNM_col0Rows_eq`: public characterization lemmas for `fttToCNM`.

## Source correspondence

- Backward DGG bijection: Chen and Ohlig, `arXiv:2210.11117v2`, Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Branch row sets and order-rescaled branch subtrees -/

/-- The row indices `(T.tier x).rev` of vertices `x` in the branch of `T` from `0` through `u`. -/
noncomputable def fttBranchRows {n : ℕ} (T : FullyTieredTree n)
    (hn : 0 < n) (u : Fin n) : Finset (Fin n) :=
  (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).image fun x ↦ (T.tier x).rev

theorem mem_fttBranchRows_iff {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u r : Fin n} :
    r ∈ fttBranchRows T hn u ↔
      ∃ x ∈ branchVerts T.graph Finset.univ ⟨0, hn⟩ u, (T.tier x).rev = r := by
  change r ∈ (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).image (fun x ↦ (T.tier x).rev) ↔ _
  exact Finset.mem_image

theorem card_fttBranchRows_eq {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    (u : Fin n) :
    (fttBranchRows T hn u).card =
      (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).card := by
  refine Finset.card_image_of_injective _ fun x y hxy ↦ ?_
  exact T.tier.injective (Fin.rev_injective hxy)

theorem disjoint_fttBranchRows_of_ne {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u₁ u₂ : Fin n} (hu₁ : T.graph.Adj ⟨0, hn⟩ u₁) (hu₂ : T.graph.Adj ⟨0, hn⟩ u₂)
    (hne : u₁ ≠ u₂) :
    Disjoint (fttBranchRows T hn u₁) (fttBranchRows T hn u₂) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨x₁, hx₁, h1⟩ := (mem_fttBranchRows_iff T hn).mp hr₁
  obtain ⟨x₂, hx₂, h2⟩ := (mem_fttBranchRows_iff T hn).mp hr₂
  have hxeq : x₁ = x₂ := T.tier.injective (Fin.rev_injective (h1.trans h2.symm))
  subst hxeq
  have hdj := disjoint_branchVerts_of_ne (isTree_induce_univ T.isTree)
    (Finset.mem_univ ⟨0, hn⟩) (Finset.mem_univ u₁) (Finset.mem_univ u₂) hu₁ hu₂ hne
  exact Finset.disjoint_left.mp hdj hx₁ hx₂

theorem fttBranchRows_col0Leaf_notin {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    (u : Fin n) : (T.tier ⟨0, hn⟩).rev ∉ fttBranchRows T hn u := by
  intro hr
  obtain ⟨x, hx, heq⟩ := (mem_fttBranchRows_iff T hn).mp hr
  have hx0 : x = ⟨0, hn⟩ := T.tier.injective (Fin.rev_injective heq)
  exact (Finset.mem_erase.mp (branchVerts_subset_erase _ _ _ _ hx)).1 hx0

private theorem fttBranchRows_nonempty {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) :
    (fttBranchRows T hn u).Nonempty :=
  ⟨(T.tier u).rev, (mem_fttBranchRows_iff T hn).mpr
    ⟨u, mem_branchVerts_self (Finset.mem_univ u) hu.ne', rfl⟩⟩

/-- Minimum row index in the branch of `T` from `0` through a neighbor `u` of `0`. -/
noncomputable def fttBranchMinRow {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) : Fin n :=
  (fttBranchRows T hn u).min' (fttBranchRows_nonempty T hn hu)

theorem fttBranchMinRow_mem {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) :
    fttBranchMinRow T hn hu ∈ fttBranchRows T hn u :=
  Finset.min'_mem (fttBranchRows T hn u) _

theorem fttBranchMinRow_le {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u r : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) (hr : r ∈ fttBranchRows T hn u) :
    fttBranchMinRow T hn hu ≤ r :=
  Finset.min'_le (fttBranchRows T hn u) r hr

theorem fttBranchMinRow_lt_rev_zero {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) :
    fttBranchMinRow T hn hu < (T.tier ⟨0, hn⟩).rev := by
  have h0u : (⟨0, hn⟩ : Fin n) < u :=
    Nat.pos_of_ne_zero (fun h ↦ hu.ne (Fin.ext h.symm))
  have htu : T.tier ⟨0, hn⟩ < T.tier u := T.tier_mono hu h0u
  have hru_mem : (T.tier u).rev ∈ fttBranchRows T hn u :=
    (mem_fttBranchRows_iff T hn).mpr
      ⟨u, mem_branchVerts_self (Finset.mem_univ u) hu.ne', rfl⟩
  exact lt_of_le_of_lt (fttBranchMinRow_le T hn hu hru_mem) (Fin.rev_lt_rev.mpr htu)

theorem fttBranchMinRow_inj {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    {u₁ u₂ : Fin n} (hu₁ : T.graph.Adj ⟨0, hn⟩ u₁) (hu₂ : T.graph.Adj ⟨0, hn⟩ u₂)
    (heq : fttBranchMinRow T hn hu₁ = fttBranchMinRow T hn hu₂) :
    u₁ = u₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_fttBranchRows_of_ne T hn hu₁ hu₂ hne)
    (fttBranchMinRow_mem T hn hu₁) (heq ▸ fttBranchMinRow_mem T hn hu₂)

/-- Order-rescaled fully-tiered tree induced on the branch of `T` from `0` through `u`. -/
noncomputable def fttFlattenBranch {n : ℕ} (T : FullyTieredTree n)
    (hn : 0 < n) {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) :
    FullyTieredTree (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).card :=
  let B := branchVerts T.graph Finset.univ ⟨0, hn⟩ u
  let R := fttBranchRows T hn u
  let d := B.card
  let hcard : R.card = d := card_fttBranchRows_eq T hn u
  let eB : Fin d ≃o (B : Set (Fin n)) := B.orderIsoOfFin rfl
  let eR : Fin d ≃o (R : Set (Fin n)) := R.orderIsoOfFin hcard
  let mapTier : Fin d → Fin d := fun b ↦
    (eR.symm ⟨(T.tier (eB b).1).rev,
      (mem_fttBranchRows_iff T hn).mpr ⟨(eB b).1, (eB b).2, rfl⟩⟩).rev
  have hinj : Function.Injective mapTier := fun b₁ b₂ h ↦ by
    have h1 := Fin.rev_injective h
    have h2 := congrArg Subtype.val (eR.symm.injective h1)
    have h3 := T.tier.injective (Fin.rev_injective h2)
    exact eB.injective (Subtype.ext h3)
  let tierEquiv : Equiv.Perm (Fin d) := Equiv.ofBijective mapTier
    ((Fintype.bijective_iff_injective_and_card mapTier).mpr ⟨hinj, rfl⟩)
  { graph := (T.graph.induce (B : Set (Fin n))).comap eB
    isTree := SimpleGraph.Iso.isTree_iff
      { toEquiv := eB.toEquiv, map_rel_iff' := Iff.rfl } |>.mpr
        (isTree_induce_branchVerts (isTree_induce_univ T.isTree)
          (Finset.mem_univ u) hu.ne')
    tier := tierEquiv
    tier_mono := fun a b hab hlt ↦ by
      change mapTier a < mapTier b
      dsimp only [mapTier]
      rw [Fin.rev_lt_rev, eR.symm.lt_iff_lt]
      change (T.tier (eB b).1).rev < (T.tier (eB a).1).rev
      rw [Fin.rev_lt_rev]
      exact T.tier_mono hab (eB.strictMono hlt) }

theorem fttFlattenBranch_graph {n : ℕ} (T : FullyTieredTree n)
    (hn : 0 < n) {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u)
    (a b : Fin (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).card) :
    (fttFlattenBranch T hn hu).graph.Adj a b ↔
      T.graph.Adj
        (((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl) a).1
        (((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl) b).1 := by
  let _ := T.graph
  rw [fttFlattenBranch]
  exact Iff.rfl

theorem fttFlattenBranch_tier_apply {n : ℕ} (T : FullyTieredTree n)
    (hn : 0 < n) {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u)
    (b : Fin (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).card) :
    (fttFlattenBranch T hn hu).tier b =
      (((fttBranchRows T hn u).orderIsoOfFin (card_fttBranchRows_eq T hn u)).symm
        ⟨(T.tier
            (((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl) b).1).rev,
          (mem_fttBranchRows_iff T hn).mpr
            ⟨_, (((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl) b).2,
              rfl⟩⟩).rev := by
  let _ := T.tier
  dsimp only [fttFlattenBranch]
  rw [Equiv.ofBijective_apply]

theorem fttFlattenBranch_tier_lt_iff {n : ℕ} (T : FullyTieredTree n)
    (hn : 0 < n) {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u)
    (a b : Fin (branchVerts T.graph Finset.univ ⟨0, hn⟩ u).card) :
    (fttFlattenBranch T hn hu).tier a < (fttFlattenBranch T hn hu).tier b ↔
      T.tier ((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl a).1 <
        T.tier ((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl b).1 := by
  rw [fttFlattenBranch_tier_apply, fttFlattenBranch_tier_apply, Fin.rev_lt_rev,
    ((fttBranchRows T hn u).orderIsoOfFin (card_fttBranchRows_eq T hn u)).symm.lt_iff_lt]
  change (T.tier ((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl b).1).rev <
    (T.tier ((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl a).1).rev ↔
    T.tier ((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl a).1 <
      T.tier ((branchVerts T.graph Finset.univ ⟨0, hn⟩ u).orderIsoOfFin rfl b).1
  exact Fin.rev_lt_rev

theorem fttFlattenBranch_weight_eq_zero {n : ℕ} (T : FullyTieredTree n)
    (hwt : T.weight = 0) (hn : 0 < n) {u : Fin n} (hu : T.graph.Adj ⟨0, hn⟩ u) :
    (fttFlattenBranch T hn hu).weight = 0 := by
  classical
  let B := branchVerts T.graph Finset.univ ⟨0, hn⟩ u
  let eB := B.orderIsoOfFin rfl
  have hB_tree : (T.graph.induce (B : Set (Fin n))).IsTree :=
    isTree_induce_branchVerts (isTree_induce_univ T.isTree) (Finset.mem_univ u) hu.ne'
  have hsum := T.weight_eq_sum hn
  rw [hwt] at hsum
  have h0 := (Finset.sum_eq_zero_iff.mp hsum.symm)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ (Finset.mem_univ _)
  have hsub_wt : subWeight T.graph T.tier B hB_tree = 0 :=
    (Nat.add_eq_zero_iff.mp h0).2
  have heq :
      subWeight T.graph T.tier B hB_tree = (fttFlattenBranch T hn hu).weight := by
    refine subWeight_eq_weight_of_orderIso hB_tree (fttFlattenBranch T hn hu) eB.symm
      (fun x y ↦ by
        rw [fttFlattenBranch_graph]
        have hx : (eB (eB.symm x)).1 = x.1 := congrArg Subtype.val (eB.apply_symm_apply x)
        have hy : (eB (eB.symm y)).1 = y.1 := congrArg Subtype.val (eB.apply_symm_apply y)
        dsimp only [eB]
        rw [hx, hy])
      (fun x y ↦ by
        rw [fttFlattenBranch_tier_lt_iff]
        have hx : (eB (eB.symm x)).1 = x.1 := congrArg Subtype.val (eB.apply_symm_apply x)
        have hy : (eB (eB.symm y)).1 = y.1 := congrArg Subtype.val (eB.apply_symm_apply y)
        dsimp only [eB]
        rw [hx, hy])
  exact heq.symm.trans hsub_wt

/-! ### Recursive backward construction `fttToCNM` -/

private noncomputable def fttToCNMStep (n : ℕ)
    (rec : ∀ m < n, (T : FullyTieredTree m) → T.weight = 0 →
      {M : CNM m // ∀ x : Fin m, M.perm.symm x = (T.tier x).rev})
    (T : FullyTieredTree n) (hwt : T.weight = 0) :
    {M : CNM n // ∀ x : Fin n, M.perm.symm x = (T.tier x).rev} := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact False.elim (not_nonempty_iff.mpr inferInstance T.isTree.connected.nonempty)
  · by_cases hn1 : n = 1
    · subst hn1; exact ⟨CNM.one, fun x ↦ Subsingleton.elim _ _⟩
    · have hn2 : 2 ≤ n := by omega
      have hn : 0 < n := by omega
      let col0 : Fin n := ⟨0, hn⟩
      let y0 : Fin n := (T.tier col0).rev
      let nbs : Finset (Fin n) := Finset.univ.filter (T.graph.Adj col0)
      have hnbs_ne : nbs.Nonempty := by
        let v1 : Fin n := ⟨1, hn2⟩
        have hv1_ne : v1 ≠ col0 := fun h ↦ by
          have := congrArg Fin.val h
          simp [v1, col0] at this
        have hex : ∀ {x y : Fin n}, T.graph.Walk x y → x ≠ y → ∃ u, T.graph.Adj x u := by
          intro x y p
          induction p with
          | nil => exact fun h ↦ False.elim (h rfl)
          | cons hadj _ _ => exact fun _ ↦ ⟨_, hadj⟩
        obtain ⟨p⟩ := T.isTree.connected col0 v1
        obtain ⟨u, hadj⟩ := hex p hv1_ne.symm
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩⟩
      have hy0_pos : 0 < y0.val := by
        obtain ⟨u, hu⟩ := hnbs_ne
        have huAdj : T.graph.Adj col0 u := (Finset.mem_filter.mp hu).2
        have h0u : col0 < u := Nat.pos_of_ne_zero (fun h ↦ huAdj.ne (Fin.ext h.symm))
        have htu : T.tier col0 < T.tier u := T.tier_mono huAdj h0u
        have hy0_gt : (T.tier u).rev < y0 := Fin.rev_lt_rev.mpr htu
        exact lt_of_le_of_lt (Nat.zero_le _) hy0_gt
      let B (u : Fin n) := branchVerts T.graph Finset.univ col0 u
      let R (u : Fin n) := fttBranchRows T hn u
      have hB_lt : ∀ u ∈ nbs, (B u).card < n := fun u _ ↦ by
        simpa using card_branchVerts_lt (G := T.graph) (S := Finset.univ) (u := u)
          (Finset.mem_univ col0)
      let Msub (u : Fin n) (hu : u ∈ nbs) :=
        rec (B u).card (hB_lt u hu) (fttFlattenBranch T hn (Finset.mem_filter.mp hu).2)
          (fttFlattenBranch_weight_eq_zero T hwt hn (Finset.mem_filter.mp hu).2)
      let minRow (u : Fin n) (hu : u ∈ nbs) : Fin n :=
        fttBranchMinRow T hn (Finset.mem_filter.mp hu).2
      have hminRow_mem : ∀ u (hu : u ∈ nbs), minRow u hu ∈ R u := fun u hu ↦
        fttBranchMinRow_mem T hn (Finset.mem_filter.mp hu).2
      have hminRow_le : ∀ u (hu : u ∈ nbs), ∀ r ∈ R u, minRow u hu ≤ r :=
        fun u hu r hr ↦ fttBranchMinRow_le T hn (Finset.mem_filter.mp hu).2 hr
      have hminRow_lt_y0 : ∀ u (hu : u ∈ nbs), minRow u hu < y0 := fun u hu ↦
        fttBranchMinRow_lt_rev_zero T hn (Finset.mem_filter.mp hu).2
      have hminRow_zero_in_nbs : ∃ (u : Fin n) (hu : u ∈ nbs), minRow u hu = col0 := by
        have hcol0_ne_y0 : col0 ≠ y0 := fun h ↦ by
          rw [← h] at hy0_pos; exact Nat.lt_irrefl 0 hy0_pos
        let x0 := T.tier.symm col0.rev
        have hx0_ne0 : x0 ≠ col0 := fun h ↦ hcol0_ne_y0 (by
          dsimp only [y0, x0] at h ⊢
          have ht := congrArg T.tier h
          rw [Equiv.apply_symm_apply] at ht
          have hrev := congrArg Fin.rev ht
          rw [Fin.rev_rev] at hrev
          exact hrev)
        obtain ⟨u, _, h0u, hx0_B⟩ := exists_adj_mem_branchVerts
          (isTree_induce_univ T.isTree) (Finset.mem_univ col0) (Finset.mem_univ x0) hx0_ne0
        have hu : u ∈ nbs := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0u⟩
        have hcol0_R : col0 ∈ R u := (mem_fttBranchRows_iff T hn).mpr ⟨x0, hx0_B, by simp [x0]⟩
        exact ⟨u, hu, Fin.ext (Nat.le_zero.mp (hminRow_le u hu col0 hcol0_R))⟩
      let embedVerts (u : Fin n) (hu : u ∈ nbs) : Finset (Fin n × Fin n) :=
        let eB := (B u).orderIsoOfFin rfl
        let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
        (Msub u hu).1.vertices.image fun q ↦ ((eR q.1).1, (eB q.2).1)
      let verts : Finset (Fin n × Fin n) :=
        insert (y0, col0)
          ((nbs.attach.image fun u ↦ (minRow u.1 u.2, col0)) ∪
            (nbs.attach.biUnion fun u ↦ embedVerts u.1 u.2))
      have hmem_verts : ∀ p : Fin n × Fin n, p ∈ verts ↔
          (p = (y0, col0) ∨
            (∃ u, ∃ hu : u ∈ nbs, p = (minRow u hu, col0)) ∨
            (∃ u, ∃ hu : u ∈ nbs, ∃ hp1 : p.1 ∈ R u, ∃ hp2 : p.2 ∈ B u,
              (((R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)).symm ⟨p.1, hp1⟩,
                ((B u).orderIsoOfFin rfl).symm ⟨p.2, hp2⟩) ∈ (Msub u hu).1.vertices)) := by
        intro ⟨r, c⟩
        simp only [verts, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
          true_and, Finset.mem_biUnion, embedVerts, Subtype.exists]
        constructor
        · rintro (h | ⟨u, hu, heq⟩ | ⟨u, hu, ⟨a, b⟩, hab, heq⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨u, hu, heq.symm⟩)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            refine Or.inr (Or.inr ⟨u, hu,
              ((R u).orderIsoOfFin _ a).2, ((B u).orderIsoOfFin rfl b).2, ?_⟩)
            dsimp only
            rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
            exact hab
        · rintro (h | ⟨u, hu, h⟩ | ⟨u, hu, hr, hc, hmem⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨u, hu, h.symm⟩)
          · refine Or.inr (Or.inr ⟨u, hu, (_, _), hmem, ?_⟩)
            apply Prod.ext <;>
              exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
      have hB_disj : ∀ {u₁ u₂ : Fin n}, u₁ ∈ nbs → u₂ ∈ nbs → u₁ ≠ u₂ → Disjoint (B u₁) (B u₂) :=
        fun {u₁ u₂} hu₁ hu₂ hne ↦ disjoint_branchVerts_of_ne
          (isTree_induce_univ T.isTree) (Finset.mem_univ col0)
          (Finset.mem_univ u₁) (Finset.mem_univ u₂)
          (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 hne
      have hR_disj : ∀ {u₁ u₂ : Fin n}, u₁ ∈ nbs → u₂ ∈ nbs → u₁ ≠ u₂ → Disjoint (R u₁) (R u₂) :=
        fun {u₁ u₂} hu₁ hu₂ hne ↦ disjoint_fttBranchRows_of_ne T hn
          (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 hne
      have hB_cover : ∀ c : Fin n, c ≠ col0 → ∃ u ∈ nbs, c ∈ B u := fun c hc0 ↦ by
        obtain ⟨u, _, h0u, hcu⟩ := exists_adj_mem_branchVerts
          (isTree_induce_univ T.isTree) (Finset.mem_univ col0) (Finset.mem_univ c) hc0
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0u⟩, hcu⟩
      have hR_cover : ∀ r : Fin n, r ≠ y0 → ∃ u ∈ nbs, r ∈ R u := fun r hry0 ↦ by
        let x := T.tier.symm r.rev
        have hx_ne0 : x ≠ col0 := fun h ↦ hry0 (by dsimp only [y0]; rw [← h]; simp [x])
        obtain ⟨u, hu, hxB⟩ := hB_cover x hx_ne0
        exact ⟨u, hu, (mem_fttBranchRows_iff T hn).mpr ⟨x, hxB, by simp [x]⟩⟩
      have hB_not0 : ∀ u, col0 ∉ B u := fun u hc ↦
        (Finset.mem_erase.mp (branchVerts_subset_erase _ _ _ _ hc)).1 rfl
      have hR_not_y0 : ∀ u, y0 ∉ R u := fun u ↦ fttBranchRows_col0Leaf_notin T hn u
      have hMsub_perm_symm : ∀ u (hu : u ∈ nbs) (b : Fin (B u).card),
          (Msub u hu).1.perm.symm b =
            (((R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)).symm
              ⟨(T.tier ((B u).orderIsoOfFin rfl b).1).rev,
                (mem_fttBranchRows_iff T hn).mpr ⟨_, ((B u).orderIsoOfFin rfl b).2, rfl⟩⟩) := by
        intro u hu b
        have hp := (Msub u hu).2 b
        rw [hp, fttFlattenBranch_tier_apply, Fin.rev_rev]
      have hMsub_iso_root : ∀ u (hu : u ∈ nbs),
          (((R u).orderIsoOfFin (card_fttBranchRows_eq T hn u))
            ⟨0, Finset.card_pos.mpr ⟨u, mem_branchVerts_self (Finset.mem_univ u)
              (Finset.mem_filter.mp hu).2.ne'⟩⟩).1 = minRow u hu := fun u hu ↦
        CNM.iso_zero_eq_of_min (card_fttBranchRows_eq T hn u)
          (hminRow_mem u hu) (hminRow_le u hu) _
      have hroot_mem : (col0, col0) ∈ verts := by
        obtain ⟨u, hu, hmin⟩ := hminRow_zero_in_nbs
        exact (hmem_verts _).mpr (Or.inr (Or.inl ⟨u, hu, by rw [hmin]⟩))
      have hcol0_row_iff : ∀ r : Fin n, (r, col0) ∈ verts ↔
          r = y0 ∨ ∃ u, ∃ hu : u ∈ nbs, r = minRow u hu := fun r ↦ by
        rw [hmem_verts]
        constructor
        · rintro (heq | ⟨u, hu, heq⟩ | ⟨u, _, _, hc, _⟩)
          · exact Or.inl (Prod.mk.inj heq).1
          · exact Or.inr ⟨u, hu, (Prod.mk.inj heq).1⟩
          · exact absurd hc (hB_not0 u)
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
      have hM_perm : ∀ {r c : Fin n} (hc : c ≠ col0),
          (r, c) ∈ verts → ∃ u, ∃ hu : u ∈ nbs, r ∈ R u ∧ c ∈ B u := fun {r c} hc hrc ↦ by
        rw [hmem_verts] at hrc
        rcases hrc with heq | ⟨_, _, heq⟩ | ⟨u, hu, hr, hcB, _⟩
        · exact absurd (Prod.mk.inj heq).2 hc
        · exact absurd (Prod.mk.inj heq).2 hc
        · exact ⟨u, hu, hr, hcB⟩
      have hrow_in_u : ∀ u (hu : u ∈ nbs),
          (minRow u hu, ((B u).orderIsoOfFin rfl
            ⟨0, Finset.card_pos.mpr ⟨u, mem_branchVerts_self (Finset.mem_univ u)
              (Finset.mem_filter.mp hu).2.ne'⟩⟩).1) ∈ verts := by
        intro u hu
        let d := (B u).card
        have hd : 0 < d := Finset.card_pos.mpr ⟨u, mem_branchVerts_self (Finset.mem_univ u)
          (Finset.mem_filter.mp hu).2.ne'⟩
        let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
        let eB := (B u).orderIsoOfFin rfl
        refine (hmem_verts _).mpr (Or.inr (Or.inr ⟨u, hu, hminRow_mem u hu, (eB ⟨0, hd⟩).2, ?_⟩))
        have ha0 : eR.symm ⟨minRow u hu, hminRow_mem u hu⟩ = ⟨0, hd⟩ := by
          apply eR.injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext (hMsub_iso_root u hu).symm
        have hb0 : eB.symm ⟨(eB ⟨0, hd⟩).1, (eB ⟨0, hd⟩).2⟩ = ⟨0, hd⟩ := by
          apply eB.injective
          rw [OrderIso.apply_symm_apply]
        rw [ha0, hb0]
        exact (Msub u hu).1.root_mem
      have hM_nonAmbig : ∀ p ∈ verts, p ≠ (col0, col0) →
          Xor (∃ q ∈ verts, q.1 = p.1 ∧ q.2 < p.2)
            (∃ q ∈ verts, q.2 = p.2 ∧ q.1 < p.1) := by
        intro ⟨r, c⟩ hp hne
        by_cases hc0 : c = col0
        · subst hc0
          have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
          have hnoL : ¬ ∃ q ∈ verts, q.1 = r ∧ q.2 < col0 := by
            rintro ⟨q, _, _, hq2⟩; exact Nat.not_lt_zero _ hq2
          refine Or.inr ⟨⟨(col0, col0), hroot_mem, rfl, Fin.lt_def.mpr hr_pos⟩, hnoL⟩
        · obtain ⟨u, hu, hrR, hcB⟩ := hM_perm hc0 hp
          let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
          let eB := (B u).orderIsoOfFin rfl
          let a := eR.symm ⟨r, hrR⟩
          let b := eB.symm ⟨c, hcB⟩
          have ha_val : (eR a).1 = r := congrArg Subtype.val (eR.apply_symm_apply _)
          have hb_val : (eB b).1 = c := congrArg Subtype.val (eB.apply_symm_apply _)
          have hmem_sub : (a, b) ∈ (Msub u hu).1.vertices := by
            rcases (hmem_verts (r, c)).mp hp with heq | ⟨_, _, heq⟩ | ⟨u', hu', _, hc', h'⟩
            · exact absurd (Prod.mk.inj heq).2 hc0
            · exact absurd (Prod.mk.inj heq).2 hc0
            · have hu_eq : u = u' := by
                by_contra hne_u
                exact Finset.disjoint_left.mp (hB_disj hu hu' hne_u) hcB hc'
              subst hu_eq
              exact h'
          have hU_iff : (∃ q ∈ verts, q.2 = c ∧ q.1 < r) ↔
              (∃ q ∈ (Msub u hu).1.vertices, q.2 = b ∧ q.1 < a) := by
            constructor
            · rintro ⟨⟨r', c'⟩, hq, hq2, hq1⟩
              dsimp only at hq2 hq1
              subst hq2
              obtain ⟨u', hu', _, hc'B⟩ := hM_perm hc0 hq
              have hu_eq : u = u' := by
                by_contra hne_u
                exact Finset.disjoint_left.mp (hB_disj hu hu' hne_u) hcB hc'B
              subst hu_eq
              rcases (hmem_verts (r', c')).mp hq with heq | ⟨_, _, heq⟩ | ⟨u'', hu'', _, hc'', h''⟩
              · exact absurd (Prod.mk.inj heq).2 hc0
              · exact absurd (Prod.mk.inj heq).2 hc0
              · have hu_eq2 : u = u'' := by
                  by_contra hne_u
                  exact Finset.disjoint_left.mp (hB_disj hu hu'' hne_u) hcB hc''
                subst hu_eq2
                refine ⟨(_, _), h'', rfl, ?_⟩
                rw [eR.symm.lt_iff_lt]
                exact hq1
            · rintro ⟨⟨a', b'⟩, hq, hq2, hq1⟩
              dsimp only at hq2 hq1
              subst hq2
              refine ⟨((eR a').1, c), (hmem_verts _).mpr
                (Or.inr (Or.inr ⟨u, hu, (eR a').2, hcB, ?_⟩)), rfl, ?_⟩
              · dsimp only
                rw [OrderIso.symm_apply_apply]
                exact hq
              · rw [← ha_val]
                exact eR.strictMono hq1
          by_cases hsub_root : (a, b) = (Msub u hu).1.root
          · have har0 : r = minRow u hu := by
              have ha0 : a = ⟨0, (Msub u hu).1.pos⟩ := (Prod.mk.inj hsub_root).1
              rw [← ha_val, ha0]
              exact hMsub_iso_root u hu
            have hnoU : ¬ ∃ q ∈ verts, q.2 = c ∧ q.1 < r := by
              rw [hU_iff]
              rintro ⟨⟨a', _⟩, _, _, hq1⟩
              have ha0 : a = ⟨0, (Msub u hu).1.pos⟩ := (Prod.mk.inj hsub_root).1
              rw [ha0] at hq1
              exact Nat.not_lt_zero _ hq1
            refine Or.inl ⟨⟨(r, col0), (hcol0_row_iff r).mpr (Or.inr ⟨u, hu, har0⟩), rfl,
              Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h)⟩, hnoU⟩
          · have hL_iff : (∃ q ∈ verts, q.1 = r ∧ q.2 < c) ↔
                (∃ q ∈ (Msub u hu).1.vertices, q.1 = a ∧ q.2 < b) := by
              constructor
              · rintro ⟨⟨r', c'⟩, hq, hq1, hq2⟩
                dsimp only at hq1 hq2
                subst hq1
                by_cases hc'0 : c' = col0
                · have hq_col0 : (r', col0) ∈ verts := hc'0 ▸ hq
                  rcases (hcol0_row_iff r').mp hq_col0 with hry0 | ⟨u', hu', hmin⟩
                  · exact absurd (hry0 ▸ hrR) (hR_not_y0 u)
                  · have hu_eq : u = u' := by
                      by_contra hne_u
                      exact Finset.disjoint_left.mp (hR_disj hu hu' hne_u) hrR
                        (hmin ▸ hminRow_mem u' hu')
                    subst hu_eq
                    have ha0 : a = ⟨0, (Msub u hu).1.pos⟩ := by
                      apply eR.injective
                      rw [OrderIso.apply_symm_apply]
                      exact Subtype.ext (hmin.trans (hMsub_iso_root u hu).symm)
                    have hb_ne0 : b ≠ ⟨0, (Msub u hu).1.pos⟩ := fun hb0 ↦
                      hsub_root (Prod.ext ha0 hb0)
                    have hb_pos : ⟨0, (Msub u hu).1.pos⟩ < b := by
                      rw [Fin.lt_def]
                      exact Nat.pos_of_ne_zero fun hv ↦ hb_ne0 (Fin.ext hv)
                    exact ⟨(a, ⟨0, (Msub u hu).1.pos⟩), ha0 ▸ (Msub u hu).1.root_mem, rfl, hb_pos⟩
                · obtain ⟨u', hu', hr'R, _⟩ := hM_perm hc'0 hq
                  have hu_eq : u = u' := by
                    by_contra hne_u
                    exact Finset.disjoint_left.mp (hR_disj hu hu' hne_u) hrR hr'R
                  subst hu_eq
                  rcases (hmem_verts (r', c')).mp hq with
                    heq | ⟨_, _, heq⟩ | ⟨u'', hu'', hr'', _, h''⟩
                  · exact absurd (Prod.mk.inj heq).2 hc'0
                  · exact absurd (Prod.mk.inj heq).2 hc'0
                  · have hu_eq2 : u = u'' := by
                      by_contra hne_u
                      exact Finset.disjoint_left.mp (hR_disj hu hu'' hne_u) hrR hr''
                    subst hu_eq2
                    refine ⟨(_, _), h'', rfl, ?_⟩
                    rw [eB.symm.lt_iff_lt]
                    exact hq2
              · rintro ⟨⟨a', b'⟩, hq, hq1, hq2⟩
                dsimp only at hq1 hq2
                subst hq1
                refine ⟨(r, (eB b').1), (hmem_verts _).mpr
                  (Or.inr (Or.inr ⟨u, hu, hrR, (eB b').2, ?_⟩)), rfl, ?_⟩
                · dsimp only
                  rw [OrderIso.symm_apply_apply]
                  exact hq
                · rw [← hb_val]
                  exact eB.strictMono hq2
            rw [hL_iff, hU_iff]
            exact (Msub u hu).1.nonAmbiguous (a, b) hmem_sub hsub_root
      have hM_complete : ∀ p ∈ verts,
          (∃ q ∈ verts, q.1 = p.1 ∧ p.2 < q.2) ↔
          (∃ q ∈ verts, q.2 = p.2 ∧ p.1 < q.1) := by
        intro ⟨r, c⟩ hp
        by_cases hc0 : c = col0
        · subst hc0
          rcases (hcol0_row_iff r).mp hp with rfl | ⟨u, hu, rfl⟩
          · refine ⟨fun ⟨q, hq, hq1, hq2⟩ ↦ ?_, fun ⟨q, hq, hq2, hq1⟩ ↦ ?_⟩
            · exfalso
              have hq1' : q.1 = y0 := hq1
              have hq0 : q.2 ≠ col0 := fun h ↦ by rw [h] at hq2; exact Nat.not_lt_zero _ hq2
              obtain ⟨u, _, hrR, _⟩ := hM_perm hq0 hq
              exact hR_not_y0 u (hq1' ▸ hrR)
            · exfalso
              have hq2' : q.2 = col0 := hq2
              rcases (hcol0_row_iff q.1).mp (hq2' ▸ hq) with hqy0 | ⟨u, hu, hqmin⟩
              · rw [hqy0] at hq1; exact lt_irrefl _ hq1
              · exact absurd (hqmin ▸ hq1) (lt_asymm (hminRow_lt_y0 u hu))
          · refine ⟨fun _ ↦ ⟨(y0, col0), (hcol0_row_iff y0).mpr (Or.inl rfl), rfl,
              hminRow_lt_y0 u hu⟩, fun _ ↦ ?_⟩
            have hd : 0 < (B u).card := Finset.card_pos.mpr ⟨u, mem_branchVerts_self
              (Finset.mem_univ u) (Finset.mem_filter.mp hu).2.ne'⟩
            let c0 := ((B u).orderIsoOfFin rfl ⟨0, hd⟩).1
            have hc0_pos : 0 < c0.val := Nat.pos_of_ne_zero fun h ↦
              hB_not0 u ((Fin.ext h : c0 = col0) ▸ ((B u).orderIsoOfFin rfl ⟨0, hd⟩).2)
            exact ⟨(minRow u hu, c0), hrow_in_u u hu, rfl, Fin.lt_def.mpr hc0_pos⟩
        · obtain ⟨u, hu, hrR, hcB⟩ := hM_perm hc0 hp
          let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
          let eB := (B u).orderIsoOfFin rfl
          let a := eR.symm ⟨r, hrR⟩
          let b := eB.symm ⟨c, hcB⟩
          have ha_val : (eR a).1 = r := congrArg Subtype.val (eR.apply_symm_apply _)
          have hb_val : (eB b).1 = c := congrArg Subtype.val (eB.apply_symm_apply _)
          have hmem_sub : (a, b) ∈ (Msub u hu).1.vertices := by
            rcases (hmem_verts (r, c)).mp hp with heq | ⟨_, _, heq⟩ | ⟨u', hu', _, hc', h'⟩
            · exact absurd (Prod.mk.inj heq).2 hc0
            · exact absurd (Prod.mk.inj heq).2 hc0
            · have hu_eq : u = u' := by
                by_contra hne_u
                exact Finset.disjoint_left.mp (hB_disj hu hu' hne_u) hcB hc'
              subst hu_eq
              exact h'
          have hR_iff : (∃ q ∈ verts, q.1 = r ∧ c < q.2) ↔
              (∃ q ∈ (Msub u hu).1.vertices, q.1 = a ∧ b < q.2) := by
            constructor
            · rintro ⟨⟨r', c'⟩, hq, hq1, hq2⟩
              dsimp only at hq1 hq2
              subst hq1
              have hc'0 : c' ≠ col0 := fun h ↦ by rw [h] at hq2; exact Nat.not_lt_zero _ hq2
              obtain ⟨u', hu', hr'R, _⟩ := hM_perm hc'0 hq
              have hu_eq : u = u' := by
                by_contra hne_u
                exact Finset.disjoint_left.mp (hR_disj hu hu' hne_u) hrR hr'R
              subst hu_eq
              rcases (hmem_verts (r', c')).mp hq with heq | ⟨_, _, heq⟩ | ⟨u'', hu'', hr'', _, h''⟩
              · exact absurd (Prod.mk.inj heq).2 hc'0
              · exact absurd (Prod.mk.inj heq).2 hc'0
              · have hu_eq2 : u = u'' := by
                  by_contra hne_u
                  exact Finset.disjoint_left.mp (hR_disj hu hu'' hne_u) hrR hr''
                subst hu_eq2
                refine ⟨(_, _), h'', rfl, ?_⟩
                rw [eB.symm.lt_iff_lt]
                exact hq2
            · rintro ⟨⟨a', b'⟩, hq, hq1, hq2⟩
              dsimp only at hq1 hq2
              subst hq1
              refine ⟨(r, (eB b').1), (hmem_verts _).mpr
                (Or.inr (Or.inr ⟨u, hu, hrR, (eB b').2, ?_⟩)), rfl, ?_⟩
              · dsimp only
                rw [OrderIso.symm_apply_apply]
                exact hq
              · rw [← hb_val]
                exact eB.strictMono hq2
          have hD_iff : (∃ q ∈ verts, q.2 = c ∧ r < q.1) ↔
              (∃ q ∈ (Msub u hu).1.vertices, q.2 = b ∧ a < q.1) := by
            constructor
            · rintro ⟨⟨r', c'⟩, hq, hq2, hq1⟩
              dsimp only at hq2 hq1
              subst hq2
              obtain ⟨u', hu', _, hc'B⟩ := hM_perm hc0 hq
              have hu_eq : u = u' := by
                by_contra hne_u
                exact Finset.disjoint_left.mp (hB_disj hu hu' hne_u) hcB hc'B
              subst hu_eq
              rcases (hmem_verts (r', c')).mp hq with heq | ⟨_, _, heq⟩ | ⟨u'', hu'', _, hc'', h''⟩
              · exact absurd (Prod.mk.inj heq).2 hc0
              · exact absurd (Prod.mk.inj heq).2 hc0
              · have hu_eq2 : u = u'' := by
                  by_contra hne_u
                  exact Finset.disjoint_left.mp (hB_disj hu hu'' hne_u) hcB hc''
                subst hu_eq2
                refine ⟨(_, _), h'', rfl, ?_⟩
                rw [eR.symm.lt_iff_lt]
                exact hq1
            · rintro ⟨⟨a', b'⟩, hq, hq2, hq1⟩
              dsimp only at hq2 hq1
              subst hq2
              refine ⟨((eR a').1, c), (hmem_verts _).mpr
                (Or.inr (Or.inr ⟨u, hu, (eR a').2, hcB, ?_⟩)), rfl, ?_⟩
              · dsimp only
                rw [OrderIso.symm_apply_apply]
                exact hq
              · rw [← ha_val]
                exact eR.strictMono hq1
          rw [hR_iff, hD_iff]
          exact (Msub u hu).1.complete (a, b) hmem_sub
      have hrow_ne : ∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ verts := fun i ↦ by
        by_cases hiy0 : i = y0
        · exact ⟨col0, (hcol0_row_iff i).mpr (Or.inl hiy0)⟩
        · obtain ⟨u, hu, hiR⟩ := hR_cover i hiy0
          let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
          let eB := (B u).orderIsoOfFin rfl
          obtain ⟨a, ha⟩ := eR.surjective ⟨i, hiR⟩
          obtain ⟨b, hb⟩ := (Msub u hu).1.row_nonempty a
          refine ⟨(eB b).1, (hmem_verts _).mpr (Or.inr (Or.inr ⟨u, hu, hiR, (eB b).2, ?_⟩))⟩
          have ha_eq : eR.symm ⟨i, hiR⟩ = a := by
            apply eR.injective; rw [OrderIso.apply_symm_apply]; exact ha.symm
          dsimp only
          rw [ha_eq, OrderIso.symm_apply_apply]
          exact hb
      have hcol_ne : ∀ j : Fin n, ∃ i : Fin n, (i, j) ∈ verts := fun j ↦ by
        by_cases hj0 : j = col0
        · subst hj0
          exact ⟨y0, (hcol0_row_iff y0).mpr (Or.inl rfl)⟩
        · obtain ⟨u, hu, hjB⟩ := hB_cover j hj0
          let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
          let eB := (B u).orderIsoOfFin rfl
          obtain ⟨b, hb⟩ := eB.surjective ⟨j, hjB⟩
          obtain ⟨a, ha⟩ := (Msub u hu).1.col_nonempty b
          refine ⟨(eR a).1, (hmem_verts _).mpr (Or.inr (Or.inr ⟨u, hu, (eR a).2, hjB, ?_⟩))⟩
          have hb_eq : eB.symm ⟨j, hjB⟩ = b := by
            apply eB.injective; rw [OrderIso.apply_symm_apply]; exact hb.symm
          dsimp only
          rw [hb_eq, OrderIso.symm_apply_apply]
          exact ha
      let M : CNM n :=
        { pos := hn
          vertices := verts
          root_mem := hroot_mem
          nonAmbiguous := hM_nonAmbig
          complete := hM_complete
          row_nonempty := hrow_ne
          col_nonempty := hcol_ne }
      have hperm_symm : ∀ x : Fin n, M.perm.symm x = (T.tier x).rev := fun x ↦ by
        rw [Equiv.symm_apply_eq, eq_comm, ← M.isLeaf_iff_perm_eq]
        by_cases hx0 : x = col0
        · subst hx0
          have hy0_mem : (y0, col0) ∈ M.vertices := (hcol0_row_iff y0).mpr (Or.inl rfl)
          rw [M.isLeaf_iff_rightmost hy0_mem]
          rintro ⟨r, c⟩ hq hq1
          dsimp only at hq1
          by_contra hlt
          have hc0 : c ≠ col0 := fun h ↦ hlt (by simp [h])
          obtain ⟨u, _, hrR, _⟩ := hM_perm hc0 hq
          exact hR_not_y0 u (hq1 ▸ hrR)
        · obtain ⟨u, hu, hxB⟩ := hB_cover x hx0
          let eR := (R u).orderIsoOfFin (card_fttBranchRows_eq T hn u)
          let eB := (B u).orderIsoOfFin rfl
          let b := eB.symm ⟨x, hxB⟩
          have hb_val : (eB b).1 = x := congrArg Subtype.val (eB.apply_symm_apply _)
          have hrow_mem : (T.tier x).rev ∈ R u := (mem_fttBranchRows_iff T hn).mpr ⟨x, hxB, rfl⟩
          let a := eR.symm ⟨(T.tier x).rev, hrow_mem⟩
          have ha_sub : a = (Msub u hu).1.perm.symm b := by
            rw [hMsub_perm_symm u hu b]
            dsimp only [a]
            congr 1
            exact Subtype.ext (congrArg (fun z ↦ (T.tier z).rev) hb_val.symm)
          have hmem_leaf : ((T.tier x).rev, x) ∈ M.vertices := by
            refine (hmem_verts _).mpr (Or.inr (Or.inr ⟨u, hu, hrow_mem, hxB, ?_⟩))
            rw [show eR.symm ⟨(T.tier x).rev, hrow_mem⟩ = a from rfl,
              show eB.symm ⟨x, hxB⟩ = b from rfl, ha_sub]
            exact ((Msub u hu).1.isLeaf_symm_perm b).1
          rw [M.isLeaf_iff_bottommost hmem_leaf]
          rintro ⟨r, c⟩ hq hq2
          dsimp only at hq2
          obtain ⟨u', hu', _, hcB'⟩ := hM_perm hx0 (hq2 ▸ hq)
          have hu_eq : u = u' := by
            by_contra hne_u
            exact Finset.disjoint_left.mp (hB_disj hu hu' hne_u) hxB hcB'
          subst hu_eq
          rcases (hmem_verts (r, c)).mp hq with heq | ⟨_, _, heq⟩ | ⟨u'', hu'', _, hc'', h''⟩
          · exact absurd ((Prod.mk.inj heq).2.symm.trans hq2).symm hx0
          · exact absurd ((Prod.mk.inj heq).2.symm.trans hq2).symm hx0
          · have hu_eq2 : u = u'' := by
              by_contra hne_u
              exact Finset.disjoint_left.mp (hB_disj hu hu'' hne_u) hcB' (hq2 ▸ hc'')
            subst hu_eq2
            have hc_eq : eB.symm ⟨c, hc''⟩ = b := by
              apply eB.injective; rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
              exact Subtype.ext hq2
            rw [hc_eq] at h''
            have hle_a := (Msub u hu).1.le_perm_symm_of_mem h''
            rw [← ha_sub] at hle_a
            have hle_R := eR.monotone hle_a
            dsimp only [a] at hle_R
            rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hle_R
            exact hle_R
      exact ⟨M, hperm_symm⟩

/-- Backward DGG map sending a weight-`0` `FullyTieredTree n` to a `CNM n` with
`M.perm.symm x = (T.tier x).rev`. -/
noncomputable def fttToCNM :
    ∀ n : ℕ, (T : FullyTieredTree n) → T.weight = 0 →
      {M : CNM n // ∀ x : Fin n, M.perm.symm x = (T.tier x).rev}
  | n => Nat.strongRecOn (motive := fun n ↦ (T : FullyTieredTree n) → T.weight = 0 →
      {M : CNM n // ∀ x : Fin n, M.perm.symm x = (T.tier x).rev})
      n (fun k ih ↦ fttToCNMStep k ih)

private theorem fttToCNM_eq (n : ℕ) (T : FullyTieredTree n) (hwt : T.weight = 0) :
    fttToCNM n T hwt = fttToCNMStep n (fun m _ ↦ fttToCNM m) T hwt := by
  dsimp only [fttToCNM]
  rw [Nat.strongRecOn_eq]

/-- For `M = (fttToCNM n T hwt).1`, `M.perm.symm x = (T.tier x).rev`. -/
theorem fttToCNM_perm_symm (n : ℕ) (T : FullyTieredTree n) (hwt : T.weight = 0) (x : Fin n) :
    (fttToCNM n T hwt).1.perm.symm x = (T.tier x).rev :=
  (fttToCNM n T hwt).2 x

/-- Membership characterization of `(fttToCNM n T hwt).1.vertices` for `2 ≤ n`. -/
theorem mem_fttToCNM_vertices_iff {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) (p : Fin n × Fin n) :
    p ∈ (fttToCNM n T hwt).1.vertices ↔
      (p = ((T.tier ⟨0, by omega⟩).rev, ⟨0, by omega⟩) ∨
        (∃ u, ∃ hu : T.graph.Adj ⟨0, by omega⟩ u,
          p = (fttBranchMinRow T (by omega) hu, ⟨0, by omega⟩)) ∨
        (∃ u, ∃ hu : T.graph.Adj ⟨0, by omega⟩ u,
          ∃ hp1 : p.1 ∈ fttBranchRows T (by omega) u,
          ∃ hp2 : p.2 ∈ branchVerts T.graph Finset.univ ⟨0, by omega⟩ u,
            (((fttBranchRows T (by omega) u).orderIsoOfFin
                (card_fttBranchRows_eq T (by omega) u)).symm ⟨p.1, hp1⟩,
              ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl).symm
                ⟨p.2, hp2⟩) ∈
              (fttToCNM _ (fttFlattenBranch T (by omega) hu)
                (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu)).1.vertices)) := by
  rcases p with ⟨r, c⟩
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  rw [fttToCNM_eq, fttToCNMStep, dite_eq_right hn0, dite_eq_right hn1]
  dsimp only
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, Subtype.exists]
  constructor
  · rintro (h | ⟨u, hu, heq⟩ | ⟨u, hu, ⟨a, b⟩, hab, heq⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, heq.symm⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine Or.inr (Or.inr ⟨u, hu, ((fttBranchRows T (by omega) u).orderIsoOfFin _ a).2,
        ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl b).2, ?_⟩)
      dsimp only
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact hab
  · rintro (h | ⟨u, hu, h⟩ | ⟨u, hu, hr, hc, hmem⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨u, hu, h.symm⟩)
    · refine Or.inr (Or.inr ⟨u, hu, (_, _), hmem, ?_⟩)
      apply Prod.ext <;> exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

/-- Column-`0` membership characterization for `(fttToCNM n T hwt).1` when `2 ≤ n`. -/
theorem mem_fttToCNM_col0_iff {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) (r : Fin n) :
    (r, ⟨0, by omega⟩) ∈ (fttToCNM n T hwt).1.vertices ↔
      r = (T.tier ⟨0, by omega⟩).rev ∨
        ∃ u, ∃ hu : T.graph.Adj ⟨0, by omega⟩ u, r = fttBranchMinRow T (by omega) hu := by
  rw [mem_fttToCNM_vertices_iff hn]
  constructor
  · rintro (heq | ⟨u, hu, heq⟩ | ⟨u, _, _, hc, _⟩)
    · exact Or.inl (Prod.mk.inj heq).1
    · exact Or.inr ⟨u, hu, (Prod.mk.inj heq).1⟩
    · exact absurd hc (fun h ↦
        (Finset.mem_erase.mp (branchVerts_subset_erase _ _ _ _ h)).1 rfl)
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)

/-- Column-`0` internal row indices of `(fttToCNM n T hwt).1` for `2 ≤ n`. -/
theorem mem_fttToCNM_col0Ints_iff {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) (i : Fin n) :
    i ∈ (fttToCNM n T hwt).1.col0Ints ↔
      ∃ u, ∃ hu : T.graph.Adj ⟨0, by omega⟩ u, i = fttBranchMinRow T (by omega) hu := by
  rw [CNM.mem_col0Ints, CNM.mem_internals, CNM.isLeaf_iff_perm_eq]
  change (i, ⟨0, by omega⟩) ∈ (fttToCNM n T hwt).1.vertices ∧
    ¬(fttToCNM n T hwt).1.perm i = ⟨0, by omega⟩ ↔ _
  rw [mem_fttToCNM_col0_iff hn]
  constructor
  · rintro ⟨rfl | ⟨u, hu, rfl⟩, hnotleaf⟩
    · exfalso
      apply hnotleaf
      have hp := fttToCNM_perm_symm n T hwt ⟨0, by omega⟩
      rw [← hp, Equiv.apply_symm_apply]
    · exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Or.inr ⟨u, hu, rfl⟩, fun hleaf ↦ ?_⟩
    have hp := congrArg (fttToCNM n T hwt).1.perm.symm hleaf
    rw [(fttToCNM n T hwt).1.perm.symm_apply_apply, fttToCNM_perm_symm] at hp
    exact ne_of_lt (fttBranchMinRow_lt_rev_zero T (by omega) hu) hp

/-- For `2 ≤ n` and any neighbor `u` of `0` in `T`, the column block `M.col0Cols i` at
`i = fttBranchMinRow T hn hu` equals `branchVerts T.graph Finset.univ 0 u`. -/
theorem fttToCNM_col0Cols_eq {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) {u : Fin n} (hu : T.graph.Adj ⟨0, by omega⟩ u) :
    (fttToCNM n T hwt).1.col0Cols (fttBranchMinRow T (by omega) hu) =
      branchVerts T.graph Finset.univ ⟨0, by omega⟩ u := by
  let M := (fttToCNM n T hwt).1
  let col0 : Fin n := ⟨0, by omega⟩
  let i := fttBranchMinRow T (by omega) hu
  have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn T hwt i).mpr ⟨u, hu, rfl⟩
  have hsub_all : ∀ {v : Fin n} (hv : T.graph.Adj col0 v),
      M.col0Cols (fttBranchMinRow T (by omega) hv) ⊆
        branchVerts T.graph Finset.univ col0 v := by
    intro v hv c hc
    let iv := fttBranchMinRow T (by omega) hv
    have hiv : iv ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn T hwt iv).mpr ⟨v, hv, rfl⟩
    obtain ⟨q, _, hq2, hqp⟩ := (M.mem_col0Cols_iff hiv).mp hc
    let rc := M.rightChild (iv, ⟨0, M.pos⟩) (CNM.mem_col0Ints.mp hiv)
    have hrc_in : rc.1 ∈ fttBranchRows T (by omega) v ∧
        rc.2 ∈ branchVerts T.graph Finset.univ col0 v := by
      have hrc_pos : 0 < rc.2.val := M.lt_rightChild_snd _ (CNM.mem_col0Ints.mp hiv)
      rcases (mem_fttToCNM_vertices_iff hn T hwt rc).mp (M.rightChild_mem _ _) with
        heq | ⟨_, _, heq⟩ | ⟨v', _, hr', hc', _⟩
      · have h0 : rc.2 = ⟨0, by omega⟩ := (Prod.mk.inj heq).2
        rw [h0] at hrc_pos; exact absurd hrc_pos (Nat.lt_irrefl 0)
      · have h0 : rc.2 = ⟨0, by omega⟩ := (Prod.mk.inj heq).2
        rw [h0] at hrc_pos; exact absurd hrc_pos (Nat.lt_irrefl 0)
      · have hrv : rc.1 = iv := M.rightChild_fst _ (CNM.mem_col0Ints.mp hiv)
        have hmem_iv : iv ∈ fttBranchRows T (by omega) v := fttBranchMinRow_mem T (by omega) hv
        have hv_eq : v = v' := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_fttBranchRows_of_ne T (by omega) hv ‹_› hne)
            (hrv ▸ hmem_iv) hr'
        subst hv_eq
        exact ⟨hr', hc'⟩
    have hpres : ∀ {p₁ p₂ : Fin n × Fin n}, Relation.ReflTransGen M.isParent p₁ p₂ →
        (p₁.1 ∈ fttBranchRows T (by omega) v ∧
          p₁.2 ∈ branchVerts T.graph Finset.univ col0 v) →
        (p₂.1 ∈ fttBranchRows T (by omega) v ∧
          p₂.2 ∈ branchVerts T.graph Finset.univ col0 v) := by
      intro p₁ p₂ hpath hp₁
      induction hpath with
      | refl => exact hp₁
      | @tail a b _ hab iha =>
        obtain ⟨ha1, ha2⟩ := iha
        have hbM : b ∈ M.vertices := CNM.isParent_mem_right hab
        have ha_pos : 0 < a.2.val := Nat.pos_of_ne_zero fun h ↦
          (Finset.mem_erase.mp (branchVerts_subset_erase _ _ _ _ ha2)).1 (Fin.ext h)
        have hb_pos : 0 < b.2.val := lt_of_lt_of_le ha_pos (CNM.isParent_le hab).2.1
        rcases (mem_fttToCNM_vertices_iff hn T hwt b).mp hbM with heq | ⟨_, _, heq⟩ |
          ⟨v', hv', hb1, hb2, _⟩
        · have h0 : b.2 = ⟨0, by omega⟩ := (Prod.mk.inj heq).2
          rw [h0] at hb_pos; exact absurd hb_pos (Nat.lt_irrefl 0)
        · have h0 : b.2 = ⟨0, by omega⟩ := (Prod.mk.inj heq).2
          rw [h0] at hb_pos; exact absurd hb_pos (Nat.lt_irrefl 0)
        · rw [CNM.isParent_def] at hab
          rcases hab with hL | hU
          · rw [CNM.isLeftParent_def] at hL
            have hv_eq : v = v' := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_fttBranchRows_of_ne T (by omega) hv hv' hne)
                ha1 (hL.2.2.1 ▸ hb1)
            subst hv_eq
            exact ⟨hb1, hb2⟩
          · rw [CNM.isUpParent_def] at hU
            have hv_eq : v = v' := by
              by_contra hne
              exact Finset.disjoint_left.mp
                (disjoint_branchVerts_of_ne (isTree_induce_univ T.isTree) (Finset.mem_univ col0)
                  (Finset.mem_univ v) (Finset.mem_univ v') hv hv' hne)
                ha2 (hU.2.2.1 ▸ hb2)
            subst hv_eq
            exact ⟨hb1, hb2⟩
    rw [← hq2]
    exact (hpres hqp hrc_in).2
  apply Finset.Subset.antisymm (hsub_all hu)
  intro c hcB
  have hc0 : 0 < c.val := Nat.pos_of_ne_zero fun h ↦
    (Finset.mem_erase.mp (branchVerts_subset_erase _ _ _ _ hcB)).1 (Fin.ext h)
  obtain ⟨i', hi', hcC'⟩ := M.exists_col0Int_of_pos_col hc0
  obtain ⟨u', hu', rfl⟩ := (mem_fttToCNM_col0Ints_iff hn T hwt i').mp hi'
  have hcB' : c ∈ branchVerts T.graph Finset.univ col0 u' := hsub_all hu' hcC'
  have hu_eq : u = u' := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (disjoint_branchVerts_of_ne (isTree_induce_univ T.isTree) (Finset.mem_univ col0)
        (Finset.mem_univ u) (Finset.mem_univ u') hu hu' hne) hcB hcB'
  subst hu_eq
  exact hcC'

/-- For `2 ≤ n` and any neighbor `u` of `0` in `T`, the row block `M.col0Rows i` at
`i = fttBranchMinRow T hn hu` equals `fttBranchRows T hn u`. -/
theorem fttToCNM_col0Rows_eq {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) {u : Fin n} (hu : T.graph.Adj ⟨0, by omega⟩ u) :
    (fttToCNM n T hwt).1.col0Rows (fttBranchMinRow T (by omega) hu) =
      fttBranchRows T (by omega) u := by
  let M := (fttToCNM n T hwt).1
  let i := fttBranchMinRow T (by omega) hu
  have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn T hwt i).mpr ⟨u, hu, rfl⟩
  ext r
  rw [M.perm_mem_col0Cols_iff hi, fttToCNM_col0Cols_eq hn T hwt hu, mem_fttBranchRows_iff]
  constructor
  · intro hperm
    refine ⟨M.perm r, hperm, ?_⟩
    have hp := fttToCNM_perm_symm n T hwt (M.perm r)
    rw [M.perm.symm_apply_apply] at hp
    exact hp.symm
  · rintro ⟨x, hxB, rfl⟩
    have hp : M.perm.symm x = (T.tier x).rev := fttToCNM_perm_symm n T hwt x
    rw [← hp, M.perm.apply_symm_apply]
    exact hxB

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

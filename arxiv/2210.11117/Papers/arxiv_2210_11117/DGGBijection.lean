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

public import Papers.arxiv_2210_11117.DGGForward
public import Papers.arxiv_2210_11117.DGGBackward
public import Papers.arxiv_2210_11117.UpperDiagonalFTT

/-!
# The DGG Bijection Between CNMs and Weight-Zero Fully-Tiered Trees

This module proves that `NonAmbiguousTree.cnmToFTT` and `NonAmbiguousTree.fttToCNM` are mutual
inverses, establishing the Dugan–Glennon–Gunnells–Steingrímsson (2019) bijection
`NonAmbiguousTree.cnmEquivWeightZeroFTT`, its restriction to upper-diagonal CNMs and FTTs, and
the permutation bijection and `(n - 1)!` enumeration of upper-diagonal CNMs.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmEquivWeightZeroFTT`: the equivalence
  `CNM n ≃ {T : FullyTieredTree n // T.weight = 0}`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.cnmEquivWeightZeroFTT_tier`: exact leaf-to-tier
  correspondence `(cnmEquivWeightZeroFTT n M).1.tier x = (M.perm.symm x).rev`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.isUpperDiagonal_iff_ftt_isUpperDiagonal`:
  upper-diagonality preservation under `cnmEquivWeightZeroFTT`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.upperDiagonalCNMEquivUpperDiagonalFTT`: equivalence
  between upper-diagonal CNMs and upper-diagonal FTTs.
- `NonAmbiguousTree.upperDiagonalCNMEquivPerm`: Theorem 4.13, bijection `{M : CNM n //
  M.IsUpperDiagonal} ≃ Equiv.Perm (Fin (n - 1))`.
- `NonAmbiguousTree.card_upperDiagonalCNM`: Corollary 4.14, `Fintype.card {M : CNM n //
  M.IsUpperDiagonal} = (n - 1)!`.
- `NonAmbiguousTree.isEmpty_upperDiagonalCNM_zero_and_card_perm_zero`: `n = 0` boundary witness.

## Source correspondence

- Theorem 4.13 and Corollary 4.14: Chen and
  Ohlig, `arXiv:2210.11117v2`, Section 4.1.

## Formalization Notes

- Theorem 4.13 (`main.tex`, lines 599–602) and Corollary 4.14 (`main.tex`, lines 628–630) take
  explicit `0 < n`, matching the positive-size CNM domain (`n ≥ 1`) and guarding truncated
  natural-number subtraction `n - 1`: at `n = 0`, `{M : CNM 0 // M.IsUpperDiagonal}` is empty,
  whereas `Equiv.Perm (Fin (0 - 1))` has cardinality `1 = (0 - 1)!`
  (`isEmpty_upperDiagonalCNM_zero_and_card_perm_zero`).
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Base-case and transport helpers -/

private theorem ftt_isEmpty_zero (T : FullyTieredTree 0) : False :=
  not_nonempty_iff.mpr inferInstance T.isTree.connected.nonempty

private theorem ftt_ext {n : ℕ} {T₁ T₂ : FullyTieredTree n}
    (hG : T₁.graph = T₂.graph) (htier : T₁.tier = T₂.tier) : T₁ = T₂ := by
  obtain ⟨G₁, hT₁, tier₁, hm₁⟩ := T₁
  obtain ⟨G₂, hT₂, tier₂, hm₂⟩ := T₂
  dsimp only at hG htier
  subst hG htier
  rfl

private theorem cnm_ext {n : ℕ} {M₁ M₂ : CNM n}
    (hv : M₁.vertices = M₂.vertices) : M₁ = M₂ := by
  obtain ⟨pos₁, verts₁, root₁, nonAmb₁, comp₁, row₁, col₁⟩ := M₁
  obtain ⟨pos₂, verts₂, root₂, nonAmb₂, comp₂, row₂, col₂⟩ := M₂
  dsimp only at hv
  subst hv
  rfl

private theorem ftt_subsingleton_one (T₁ T₂ : FullyTieredTree 1) : T₁ = T₂ := by
  refine ftt_ext ?_ ?_
  · ext x y
    exact ⟨fun h ↦ False.elim (T₁.graph.ne_of_adj h (Subsingleton.elim x y)),
      fun h ↦ False.elim (T₂.graph.ne_of_adj h (Subsingleton.elim x y))⟩
  · ext x
    exact congrArg Fin.val (Subsingleton.elim (T₁.tier x) (T₂.tier x))

private theorem cnm_subsingleton_one (M₁ M₂ : CNM 1) : M₁ = M₂ := by
  refine cnm_ext ?_
  ext p
  exact ⟨fun _ ↦ Subsingleton.elim p (⟨0, M₂.pos⟩, ⟨0, M₂.pos⟩) ▸ M₂.root_mem,
    fun _ ↦ Subsingleton.elim p (⟨0, M₁.pos⟩, ⟨0, M₁.pos⟩) ▸ M₁.root_mem⟩

private theorem orderIsoOfFin_cast' {n d₁ d₂ : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    (hcard₁ : S₁.card = d₁) (hcard₂ : S₂.card = d₂) (hd : d₁ = d₂) (a : Fin d₁) :
    (S₁.orderIsoOfFin hcard₁ a).1 = (S₂.orderIsoOfFin hcard₂ (Fin.cast hd a)).1 := by
  subst hS
  subst hd
  rfl

private theorem orderIsoOfFin_symm_cast' {n d₁ d₂ : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    (hcard₁ : S₁.card = d₁) (hcard₂ : S₂.card = d₂) (hd : d₁ = d₂)
    (x : Fin n) (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    Fin.cast hd ((S₁.orderIsoOfFin hcard₁).symm ⟨x, hx₁⟩) =
      (S₂.orderIsoOfFin hcard₂).symm ⟨x, hx₂⟩ := by
  subst hS
  subst hd
  rfl

private noncomputable def fttCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (T : FullyTieredTree m₁) :
    FullyTieredTree m₂ := by
  subst h
  exact T

private theorem fttCast_adj_iff {m₁ m₂ : ℕ} (h : m₁ = m₂) (T : FullyTieredTree m₁)
    (a b : Fin m₂) :
    (fttCast h T).graph.Adj a b ↔ T.graph.Adj (Fin.cast h.symm a) (Fin.cast h.symm b) := by
  subst h
  rfl

private theorem fttCast_tier {m₁ m₂ : ℕ} (h : m₁ = m₂) (T : FullyTieredTree m₁)
    (a : Fin m₂) :
    (fttCast h T).tier a = (T.tier (Fin.cast h.symm a)).cast h := by
  subst h
  rfl

private noncomputable def cnmCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (M : CNM m₁) : CNM m₂ := by
  subst h
  exact M

private theorem mem_cnmCast_vertices_iff {m₁ m₂ : ℕ} (h : m₁ = m₂) (M : CNM m₁)
    (a b : Fin m₂) :
    (a, b) ∈ (cnmCast h M).vertices ↔
      (Fin.cast h.symm a, Fin.cast h.symm b) ∈ M.vertices := by
  subst h
  rfl

private theorem fttToCNM_congr_eq {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (T₁ : FullyTieredTree m₁) (hwt₁ : T₁.weight = 0)
    (T₂ : FullyTieredTree m₂) (hwt₂ : T₂.weight = 0)
    (hT : T₂ = fttCast h T₁) :
    (fttToCNM m₂ T₂ hwt₂).1 = cnmCast h (fttToCNM m₁ T₁ hwt₁).1 := by
  subst h
  subst hT
  rfl

private theorem cnmToFTT_congr_eq {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (M₁ : CNM m₁) (M₂ : CNM m₂) (hM : M₂ = cnmCast h M₁) :
    (cnmToFTT m₂ M₂).1 = fttCast h (cnmToFTT m₁ M₁).1 := by
  subst h
  subst hM
  rfl

/-! ### Left inverse: `fttToCNM (cnmToFTT M) = M` -/

private theorem fttToCNM_cnmToFTT_branchRows {n : ℕ} (hn : 2 ≤ n) (M : CNM n) {i : Fin n}
    (hi : i ∈ M.col0Ints) :
    fttBranchRows (cnmToFTT n M).1 M.pos (cnmCol0Child M hi) = M.col0Rows i := by
  ext r
  rw [mem_fttBranchRows_iff, cnmToFTT_branchVerts_eq hn M hi, M.perm_mem_col0Cols_iff hi]
  constructor
  · rintro ⟨x, hxC, rfl⟩
    rw [cnmToFTT_tier, Fin.rev_rev, M.perm.apply_symm_apply]
    exact hxC
  · intro hperm
    refine ⟨M.perm r, hperm, ?_⟩
    rw [cnmToFTT_tier, M.perm.symm_apply_apply, Fin.rev_rev]

private theorem fttToCNM_cnmToFTT_branchMinRow {n : ℕ} (hn : 2 ≤ n) (M : CNM n) {i : Fin n}
    (hi : i ∈ M.col0Ints) (hu : (cnmToFTT n M).1.graph.Adj ⟨0, M.pos⟩ (cnmCol0Child M hi)) :
    fttBranchMinRow (cnmToFTT n M).1 M.pos hu = i := by
  have hR := fttToCNM_cnmToFTT_branchRows hn M hi
  apply le_antisymm
  · exact fttBranchMinRow_le _ M.pos hu (hR ▸ M.mem_col0Rows_self hi)
  · have hmem := fttBranchMinRow_mem (cnmToFTT n M).1 M.pos hu
    rw [hR] at hmem
    exact M.min_col0Rows hi hmem

private theorem fttToCNM_cnmToFTT_flattenBranch {n : ℕ} (hn : 2 ≤ n) (M : CNM n) {i : Fin n}
    (hi : i ∈ M.col0Ints) (hu : (cnmToFTT n M).1.graph.Adj ⟨0, M.pos⟩ (cnmCol0Child M hi)) :
    fttFlattenBranch (cnmToFTT n M).1 M.pos hu =
      fttCast
        (congrArg Finset.card (cnmToFTT_branchVerts_eq hn M hi)).symm
        (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi)).1 := by
  let T := (cnmToFTT n M).1
  let u := cnmCol0Child M hi
  let B := branchVerts T.graph Finset.univ ⟨0, M.pos⟩ u
  let R := fttBranchRows T M.pos u
  have hB : B = M.col0Cols i := cnmToFTT_branchVerts_eq hn M hi
  have hR : R = M.col0Rows i := fttToCNM_cnmToFTT_branchRows hn M hi
  have hd : B.card = (M.col0Cols i).card := congrArg Finset.card hB
  let T₁ := fttFlattenBranch T M.pos hu
  let T₂ := (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi)).1
  refine ftt_ext ?_ ?_
  · ext a b
    have h1 : T₁.graph.Adj a b ↔
        T.graph.Adj ((B.orderIsoOfFin rfl) a).1 ((B.orderIsoOfFin rfl) b).1 :=
      fttFlattenBranch_graph T M.pos hu a b
    have h2 : (fttCast hd.symm T₂).graph.Adj a b ↔
        T₂.graph.Adj (Fin.cast hd a) (Fin.cast hd b) :=
      fttCast_adj_iff hd.symm T₂ a b
    rw [h1, h2]
    have ha_eq := orderIsoOfFin_cast' hB rfl rfl hd a
    have hb_eq := orderIsoOfFin_cast' hB rfl rfl hd b
    rw [ha_eq, hb_eq, cnmToFTT_adj_in_col0Cols_iff hn M hi
      ((M.col0Cols i).orderIsoOfFin rfl (Fin.cast hd a)).2
      ((M.col0Cols i).orderIsoOfFin rfl (Fin.cast hd b)).2]
    rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
  · ext b
    apply congrArg Fin.val
    have h1 : T₁.tier b =
        ((R.orderIsoOfFin (card_fttBranchRows_eq T M.pos u)).symm
          ⟨(T.tier ((B.orderIsoOfFin rfl) b).1).rev,
            (mem_fttBranchRows_iff T M.pos).mpr
              ⟨_, ((B.orderIsoOfFin rfl) b).2, rfl⟩⟩).rev :=
      fttFlattenBranch_tier_apply T M.pos hu b
    have h2 : (fttCast hd.symm T₂).tier b = (T₂.tier (Fin.cast hd b)).cast hd.symm :=
      fttCast_tier hd.symm T₂ b
    rw [h1, h2]
    apply (Fin.castOrderIso hd).injective
    change Fin.cast hd (((R.orderIsoOfFin (card_fttBranchRows_eq T M.pos u)).symm
      ⟨(T.tier ((B.orderIsoOfFin rfl) b).1).rev,
        (mem_fttBranchRows_iff T M.pos).mpr
          ⟨_, ((B.orderIsoOfFin rfl) b).2, rfl⟩⟩).rev) =
      Fin.cast hd ((T₂.tier (Fin.cast hd b)).cast hd.symm)
    rw [Fin.cast_cast, Fin.cast_eq_self]
    have hcast_rev : ∀ x : Fin B.card, (Fin.cast hd x).rev = Fin.cast hd x.rev := fun x ↦
      Fin.ext (by simp [Fin.val_rev, hd])
    apply Fin.rev_injective
    rw [hcast_rev, Fin.rev_rev]
    have htier_b : (T.tier ((B.orderIsoOfFin rfl) b).1).rev =
        M.perm.symm ((B.orderIsoOfFin rfl) b).1 := by
      rw [cnmToFTT_tier, Fin.rev_rev]
    simp only [htier_b]
    have hb_eq := orderIsoOfFin_cast' hB rfl rfl hd b
    have hperm := M.flattenCol0Block_perm_symm_eq hi (Fin.cast hd b)
    have htier_val : M.perm.symm ((B.orderIsoOfFin rfl) b).1 =
        ((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi)
          ((M.flattenCol0Block hi).perm.symm (Fin.cast hd b))).1 := by
      rw [hb_eq, hperm]
    simp only [htier_val]
    rw [orderIsoOfFin_symm_cast' hR (card_fttBranchRows_eq T M.pos u)
      (M.card_col0Rows_eq hi) hd _ _
      (((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi)
        ((M.flattenCol0Block hi).perm.symm (Fin.cast hd b))).2)]
    apply ((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi)).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext (congrArg
      (fun x ↦ ((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi) x).1)
      (by rw [cnmToFTT_tier, Fin.rev_rev]))

private theorem fttToCNM_cnmToFTT :
    ∀ n : ℕ, ∀ M : CNM n, (fttToCNM n (cnmToFTT n M).1 (cnmToFTT n M).2.1).1 = M := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M
    rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · exact isEmptyElim (show CNM 0 from (by omega : n = 0) ▸ M)
    · exact cnm_subsingleton_one _ _
    · let T := (cnmToFTT n M).1
      let hwt := (cnmToFTT n M).2.1
      let M' := (fttToCNM n T hwt).1
      refine cnm_ext ?_
      ext ⟨r, c⟩
      rw [mem_fttToCNM_vertices_iff hn2 T hwt]
      constructor
      · rintro (heq | ⟨u, hu, heq⟩ | ⟨u, hu, hrR, hcB, hmem⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          rw [cnmToFTT_tier, Fin.rev_rev]
          exact (M.isLeaf_symm_perm _).1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨i, hi, rfl⟩ := (cnmToFTT_adj_zero_iff hn2 M u).mp hu
          rw [fttToCNM_cnmToFTT_branchMinRow hn2 M hi hu]
          exact (CNM.mem_internals.mp (CNM.mem_col0Ints.mp hi)).1
        · obtain ⟨i, hi, rfl⟩ := (cnmToFTT_adj_zero_iff hn2 M u).mp hu
          have hB := cnmToFTT_branchVerts_eq hn2 M hi
          have hR := fttToCNM_cnmToFTT_branchRows hn2 M hi
          have hd : (branchVerts T.graph Finset.univ ⟨0, by omega⟩ (cnmCol0Child M hi)).card =
              (M.col0Cols i).card := congrArg Finset.card hB
          have hsub_cnm := fttToCNM_congr_eq hd.symm
            (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi)).1
            (cnmToFTT_weight _ _)
            (fttFlattenBranch T (by omega) hu)
            (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu)
            (fttToCNM_cnmToFTT_flattenBranch hn2 M hi hu)
          rw [hsub_cnm, ih (M.col0Cols i).card (M.card_col0Cols_lt hi) (M.flattenCol0Block hi),
            mem_cnmCast_vertices_iff, M.mem_flattenCol0Block_iff hi] at hmem
          have ha_eq : ((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi)
              (Fin.cast hd (((fttBranchRows T (by omega) (cnmCol0Child M hi)).orderIsoOfFin
                (card_fttBranchRows_eq T (by omega) (cnmCol0Child M hi))).symm
                ⟨r, hrR⟩))).1 = r := by
            rw [orderIsoOfFin_symm_cast' hR (card_fttBranchRows_eq T (by omega) _)
              (M.card_col0Rows_eq hi) hd r hrR (hR ▸ hrR)]
            exact congrArg Subtype.val
              (((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi)).apply_symm_apply _)
          have hb_eq : ((M.col0Cols i).orderIsoOfFin rfl
              (Fin.cast hd (((branchVerts T.graph Finset.univ ⟨0, by omega⟩
                (cnmCol0Child M hi)).orderIsoOfFin rfl).symm ⟨c, hcB⟩))).1 = c := by
            rw [orderIsoOfFin_symm_cast' hB rfl rfl hd c hcB (hB ▸ hcB)]
            exact congrArg Subtype.val
              (((M.col0Cols i).orderIsoOfFin rfl).apply_symm_apply _)
          rw [ha_eq, hb_eq] at hmem
          exact hmem
      · intro hrc
        by_cases hc0 : c = ⟨0, M.pos⟩
        · rw [hc0] at hrc ⊢
          rcases M.col0_mem_col0Ints_or_leaf hrc with hi | rfl
          · refine Or.inr (Or.inl ⟨cnmCol0Child M hi,
              (cnmToFTT_adj_zero_iff hn2 M _).mpr ⟨r, hi, rfl⟩, ?_⟩)
            rw [fttToCNM_cnmToFTT_branchMinRow hn2 M hi _]
          · refine Or.inl ?_
            rw [cnmToFTT_tier, Fin.rev_rev]
        · have hcpos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h)
          obtain ⟨i, hi, hpath⟩ := M.exists_col0_rightChild_ancestor hrc hcpos
          have hi' : i ∈ M.col0Ints := CNM.mem_col0Ints.mpr hi
          have hrR_M : r ∈ M.col0Rows i := (M.mem_col0Rows_iff hi').mpr ⟨(r, c), hrc, rfl, hpath⟩
          have hcC_M : c ∈ M.col0Cols i := (M.mem_col0Cols_iff hi').mpr ⟨(r, c), hrc, rfl, hpath⟩
          have hu : T.graph.Adj ⟨0, by omega⟩ (cnmCol0Child M hi') :=
            (cnmToFTT_adj_zero_iff hn2 M _).mpr ⟨i, hi', rfl⟩
          have hB := cnmToFTT_branchVerts_eq hn2 M hi'
          have hR := fttToCNM_cnmToFTT_branchRows hn2 M hi'
          have hrR : r ∈ fttBranchRows T (by omega) (cnmCol0Child M hi') := hR ▸ hrR_M
          have hcB : c ∈ branchVerts T.graph Finset.univ ⟨0, by omega⟩ (cnmCol0Child M hi') :=
            hB ▸ hcC_M
          refine Or.inr (Or.inr ⟨cnmCol0Child M hi', hu, hrR, hcB, ?_⟩)
          have hd : (branchVerts T.graph Finset.univ ⟨0, by omega⟩ (cnmCol0Child M hi')).card =
              (M.col0Cols i).card := congrArg Finset.card hB
          have hsub_cnm := fttToCNM_congr_eq hd.symm
            (cnmToFTT (M.col0Cols i).card (M.flattenCol0Block hi')).1
            (cnmToFTT_weight _ _)
            (fttFlattenBranch T (by omega) hu)
            (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu)
            (fttToCNM_cnmToFTT_flattenBranch hn2 M hi' hu)
          rw [hsub_cnm, ih (M.col0Cols i).card (M.card_col0Cols_lt hi') (M.flattenCol0Block hi'),
            mem_cnmCast_vertices_iff, M.mem_flattenCol0Block_iff hi']
          have ha_eq : ((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi')
              (Fin.cast hd (((fttBranchRows T (by omega) (cnmCol0Child M hi')).orderIsoOfFin
                (card_fttBranchRows_eq T (by omega) (cnmCol0Child M hi'))).symm
                ⟨r, hrR⟩))).1 = r := by
            rw [orderIsoOfFin_symm_cast' hR (card_fttBranchRows_eq T (by omega) _)
              (M.card_col0Rows_eq hi') hd r hrR hrR_M]
            exact congrArg Subtype.val
              (((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi')).apply_symm_apply _)
          have hb_eq : ((M.col0Cols i).orderIsoOfFin rfl
              (Fin.cast hd (((branchVerts T.graph Finset.univ ⟨0, by omega⟩
                (cnmCol0Child M hi')).orderIsoOfFin rfl).symm ⟨c, hcB⟩))).1 = c := by
            rw [orderIsoOfFin_symm_cast' hB rfl rfl hd c hcB hcC_M]
            exact congrArg Subtype.val
              (((M.col0Cols i).orderIsoOfFin rfl).apply_symm_apply _)
          rw [ha_eq, hb_eq]
          exact hrc

/-! ### Right inverse: `cnmToFTT (fttToCNM T) = T` -/

private theorem cnmToFTT_fttToCNM_col0Child {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) {u : Fin n} (hu : T.graph.Adj ⟨0, by omega⟩ u) :
    cnmCol0Child (fttToCNM n T hwt).1
      ((mem_fttToCNM_col0Ints_iff hn T hwt (fttBranchMinRow T (by omega) hu)).mpr
        ⟨u, hu, rfl⟩) = u := by
  classical
  let M := (fttToCNM n T hwt).1
  let i := fttBranchMinRow T (by omega) hu
  have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn T hwt i).mpr ⟨u, hu, rfl⟩
  have hB : M.col0Cols i = branchVerts T.graph Finset.univ ⟨0, by omega⟩ u :=
    fttToCNM_col0Cols_eq hn T hwt hu
  have h0u : (⟨0, by omega⟩ : Fin n) < u :=
    Nat.pos_of_ne_zero fun h ↦ hu.ne (Fin.ext h.symm)
  have hu_mem : u ∈ M.col0Cols i :=
    hB ▸ mem_branchVerts_self (Finset.mem_univ u) hu.ne'
  have hu_tier : (M.perm.symm ⟨0, M.pos⟩).rev < (M.perm.symm u).rev := by
    rw [fttToCNM_perm_symm, fttToCNM_perm_symm, Fin.rev_rev, Fin.rev_rev]
    exact T.tier_mono hu h0u
  apply le_antisymm
  · exact cnmCol0Child_min M hi hu_mem hu_tier
  · by_contra hlt
    push Not at hlt
    have hsum := T.weight_eq_sum (by omega : 0 < n)
    rw [hwt] at hsum
    have h0 := (Finset.sum_eq_zero_iff.mp hsum.symm)
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ (Finset.mem_univ _)
    have hloc := (Nat.add_eq_zero_iff.mp h0).1
    rw [branchLocalWeight_eq_zero_iff] at hloc
    have hw_mem := cnmCol0Child_mem_col0Cols M hi
    rw [hB] at hw_mem
    have hw_tier := cnmCol0Child_tier_gt M hi
    rw [fttToCNM_perm_symm, fttToCNM_perm_symm, Fin.rev_rev, Fin.rev_rev] at hw_tier
    exact hloc _ hw_mem ⟨hw_tier, hlt⟩

private theorem cnmToFTT_fttToCNM_flattenCol0Block {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n)
    (hwt : T.weight = 0) {u : Fin n} (hu : T.graph.Adj ⟨0, by omega⟩ u) :
    (fttToCNM n T hwt).1.flattenCol0Block
      ((mem_fttToCNM_col0Ints_iff hn T hwt (fttBranchMinRow T (by omega) hu)).mpr
        ⟨u, hu, rfl⟩) =
      cnmCast
        (congrArg Finset.card (fttToCNM_col0Cols_eq hn T hwt hu)).symm
        (fttToCNM _ (fttFlattenBranch T (by omega) hu)
          (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu)).1 := by
  let M := (fttToCNM n T hwt).1
  let i := fttBranchMinRow T (by omega) hu
  have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn T hwt i).mpr ⟨u, hu, rfl⟩
  have hB : M.col0Cols i = branchVerts T.graph Finset.univ ⟨0, by omega⟩ u :=
    fttToCNM_col0Cols_eq hn T hwt hu
  have hR : M.col0Rows i = fttBranchRows T (by omega) u :=
    fttToCNM_col0Rows_eq hn T hwt hu
  have hd : (M.col0Cols i).card =
      (branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).card := congrArg Finset.card hB
  let M₁ := M.flattenCol0Block hi
  let M₂ := (fttToCNM _ (fttFlattenBranch T (by omega) hu)
    (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu)).1
  refine cnm_ext ?_
  ext ⟨a, b⟩
  have h1 : (a, b) ∈ M₁.vertices ↔
      (((M.col0Rows i).orderIsoOfFin (M.card_col0Rows_eq hi) a).1,
        ((M.col0Cols i).orderIsoOfFin rfl b).1) ∈ M.vertices :=
    M.mem_flattenCol0Block_iff hi a b
  have h2 : (a, b) ∈ (cnmCast hd.symm M₂).vertices ↔
      (Fin.cast hd a, Fin.cast hd b) ∈ M₂.vertices :=
    mem_cnmCast_vertices_iff hd.symm M₂ a b
  rw [h1, h2]
  have ha_eq := orderIsoOfFin_cast' hR (M.card_col0Rows_eq hi)
    (card_fttBranchRows_eq T (by omega) u) hd a
  have hb_eq := orderIsoOfFin_cast' hB rfl rfl hd b
  rw [ha_eq, hb_eq, mem_fttToCNM_vertices_iff hn T hwt]
  let r' := ((fttBranchRows T (by omega) u).orderIsoOfFin
    (card_fttBranchRows_eq T (by omega) u) (Fin.cast hd a)).1
  let c' := ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl
    (Fin.cast hd b)).1
  have hc'_ne0 : c' ≠ ⟨0, by omega⟩ := fun h ↦
    (Finset.mem_erase.mp (branchVerts_subset_erase _ _ _ _
      ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl
        (Fin.cast hd b)).2)).1 h
  constructor
  · rintro (heq | ⟨_, _, heq⟩ | ⟨u', hu', hr', hc', hmem⟩)
    · exact absurd (Prod.mk.inj heq).2 hc'_ne0
    · exact absurd (Prod.mk.inj heq).2 hc'_ne0
    · have hu_eq : u = u' := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (disjoint_branchVerts_of_ne (isTree_induce_univ T.isTree)
            (Finset.mem_univ ⟨0, by omega⟩) (Finset.mem_univ u) (Finset.mem_univ u')
            hu hu' hne)
          ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl
            (Fin.cast hd b)).2 hc'
      subst hu_eq
      dsimp only at hmem
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at hmem
      exact hmem
  · intro hmem
    refine Or.inr (Or.inr ⟨u, hu,
      ((fttBranchRows T (by omega) u).orderIsoOfFin
        (card_fttBranchRows_eq T (by omega) u) (Fin.cast hd a)).2,
      ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl
        (Fin.cast hd b)).2, ?_⟩)
    dsimp only
    rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact hmem

private theorem cnmToFTT_fttToCNM :
    ∀ n : ℕ, ∀ (T : FullyTieredTree n) (hwt : T.weight = 0),
      (cnmToFTT n (fttToCNM n T hwt).1).1 = T := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hwt
    rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · exact False.elim (ftt_isEmpty_zero ((by omega : n = 0) ▸ T))
    · exact ftt_subsingleton_one _ _
    · let M := (fttToCNM n T hwt).1
      let T' := (cnmToFTT n M).1
      refine ftt_ext ?_ ?_
      · ext x y
        by_cases hx0 : x = ⟨0, M.pos⟩
        · subst hx0
          rw [cnmToFTT_adj_zero_iff hn2 M y]
          constructor
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨u, hu, rfl⟩ := (mem_fttToCNM_col0Ints_iff hn2 T hwt i).mp hi
            rw [cnmToFTT_fttToCNM_col0Child hn2 T hwt hu]
            exact hu
          · intro hy
            let i := fttBranchMinRow T (by omega) hy
            have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn2 T hwt i).mpr ⟨y, hy, rfl⟩
            exact ⟨i, hi, (cnmToFTT_fttToCNM_col0Child hn2 T hwt hy).symm⟩
        · by_cases hy0 : y = ⟨0, M.pos⟩
          · subst hy0
            rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := T.graph),
              cnmToFTT_adj_zero_iff hn2 M x]
            constructor
            · rintro ⟨i, hi, rfl⟩
              obtain ⟨u, hu, rfl⟩ := (mem_fttToCNM_col0Ints_iff hn2 T hwt i).mp hi
              rw [cnmToFTT_fttToCNM_col0Child hn2 T hwt hu]
              exact hu
            · intro hx
              let i := fttBranchMinRow T (by omega) hx
              have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn2 T hwt i).mpr ⟨x, hx, rfl⟩
              exact ⟨i, hi, (cnmToFTT_fttToCNM_col0Child hn2 T hwt hx).symm⟩
          · obtain ⟨u, _, hu, hxB⟩ := exists_adj_mem_branchVerts
              (isTree_induce_univ T.isTree) (Finset.mem_univ ⟨0, M.pos⟩)
              (Finset.mem_univ x) hx0
            let i := fttBranchMinRow T (by omega) hu
            have hi : i ∈ M.col0Ints := (mem_fttToCNM_col0Ints_iff hn2 T hwt i).mpr ⟨u, hu, rfl⟩
            have hB : M.col0Cols i = branchVerts T.graph Finset.univ ⟨0, by omega⟩ u :=
              fttToCNM_col0Cols_eq hn2 T hwt hu
            have hxC : x ∈ M.col0Cols i := hB ▸ hxB
            by_cases hyB : y ∈ branchVerts T.graph Finset.univ ⟨0, by omega⟩ u
            · have hyC : y ∈ M.col0Cols i := hB ▸ hyB
              rw [cnmToFTT_adj_in_col0Cols_iff hn2 M hi hxC hyC]
              have hd : (M.col0Cols i).card =
                  (branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).card :=
                congrArg Finset.card hB
              have hsub_ftt := cnmToFTT_congr_eq hd.symm
                (fttToCNM _ (fttFlattenBranch T (by omega) hu)
                  (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu)).1
                (M.flattenCol0Block hi)
                (cnmToFTT_fttToCNM_flattenCol0Block hn2 T hwt hu)
              rw [hsub_ftt, ih (branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).card
                (hd ▸ M.card_col0Cols_lt hi) (fttFlattenBranch T (by omega) hu)
                (fttFlattenBranch_weight_eq_zero T hwt (by omega) hu),
                fttCast_adj_iff, fttFlattenBranch_graph]
              have hax : ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl
                  (Fin.cast hd (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨x, hxC⟩))).1 = x := by
                rw [orderIsoOfFin_symm_cast' hB rfl rfl hd x hxC hxB]
                exact congrArg Subtype.val
                  (((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin
                    rfl).apply_symm_apply _)
              have hay : ((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin rfl
                  (Fin.cast hd (((M.col0Cols i).orderIsoOfFin rfl).symm ⟨y, hyC⟩))).1 = y := by
                rw [orderIsoOfFin_symm_cast' hB rfl rfl hd y hyC hyB]
                exact congrArg Subtype.val
                  (((branchVerts T.graph Finset.univ ⟨0, by omega⟩ u).orderIsoOfFin
                    rfl).apply_symm_apply _)
              rw [hax, hay]
            · constructor
              · intro hadj'
                exfalso
                have hx_br : x ∈ branchVerts T'.graph Finset.univ ⟨0, M.pos⟩
                    (cnmCol0Child M hi) := by
                  rw [cnmToFTT_branchVerts_eq hn2 M hi]
                  exact hxC
                obtain ⟨_, _, hu0', _, hreach⟩ := (mem_branchVerts_iff).mp hx_br
                have hy_br : y ∈ branchVerts T'.graph Finset.univ ⟨0, M.pos⟩
                    (cnmCol0Child M hi) :=
                  mem_branchVerts_iff.mpr
                    ⟨Finset.mem_univ y, hy0, hu0', Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩,
                      hreach.trans (SimpleGraph.Adj.reachable hadj')⟩
                rw [cnmToFTT_branchVerts_eq hn2 M hi] at hy_br
                exact hyB (hB ▸ hy_br)
              · intro hadj
                exfalso
                obtain ⟨u', _, hu', hyB'⟩ := exists_adj_mem_branchVerts
                  (isTree_induce_univ T.isTree) (Finset.mem_univ ⟨0, M.pos⟩)
                  (Finset.mem_univ y) hy0
                obtain ⟨_, _, hu'0, _, hr'⟩ := mem_branchVerts_iff.mp hyB'
                have hxB' : x ∈ branchVerts T.graph Finset.univ ⟨0, M.pos⟩ u' := by
                  refine mem_branchVerts_iff.mpr ⟨Finset.mem_univ x, hx0, hu'0, ?_, ?_⟩
                  · simp [hx0]
                  · exact hr'.trans (SimpleGraph.Adj.reachable hadj.symm)
                have hu_eq : u = u' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (disjoint_branchVerts_of_ne (isTree_induce_univ T.isTree)
                      (Finset.mem_univ ⟨0, M.pos⟩) (Finset.mem_univ u) (Finset.mem_univ u')
                      hu hu' hne) hxB hxB'
                subst hu_eq
                exact hyB hyB'
      · ext x
        rw [cnmToFTT_tier, fttToCNM_perm_symm, Fin.rev_rev]

/-! ### Main Equivalence and Corollaries (Theorem 4.13, Corollary 4.14) -/

/-- The Dugan–Glennon–Gunnells–Steingrímsson (2019) bijection between `n × n` complete
non-ambiguous matrices (`CNM n`) and weight-`0` fully-tiered trees on `Fin n`. -/
@[irreducible]
noncomputable def cnmEquivWeightZeroFTT (n : ℕ) :
    CNM n ≃ {T : FullyTieredTree n // T.weight = 0} where
  toFun M := ⟨(cnmToFTT n M).1, (cnmToFTT n M).2.1⟩
  invFun T := (fttToCNM n T.1 T.2).1
  left_inv := fttToCNM_cnmToFTT n
  right_inv T := Subtype.ext (cnmToFTT_fttToCNM n T.1 T.2)

/-- Exact leaf-to-tier correspondence of the DGG bijection: leaf `(y, x)` of `M` (where
`y = M.perm.symm x`) is mapped to vertex `x` at tier `n - 1 - y = (M.perm.symm x).rev`. -/
theorem cnmEquivWeightZeroFTT_tier {n : ℕ} (M : CNM n) (x : Fin n) :
    (cnmEquivWeightZeroFTT n M).1.tier x = (M.perm.symm x).rev := by
  rw [cnmEquivWeightZeroFTT]
  exact (cnmToFTT n M).2.2 x

/-- Under `cnmEquivWeightZeroFTT`, upper-diagonal CNMs correspond precisely to upper-diagonal
fully-tiered trees. -/
theorem isUpperDiagonal_iff_ftt_isUpperDiagonal {n : ℕ} (M : CNM n) :
    M.IsUpperDiagonal ↔ (cnmEquivWeightZeroFTT n M).1.IsUpperDiagonal := by
  rw [CNM.isUpperDiagonal_def, FullyTieredTree.isUpperDiagonal_iff]
  have hwt : (cnmEquivWeightZeroFTT n M).1.weight = 0 := (cnmEquivWeightZeroFTT n M).2
  simp only [hwt, true_and, cnmEquivWeightZeroFTT_tier]
  constructor
  · intro h x
    have hinv : M.perm.symm x = x.rev := by
      apply M.perm.injective
      rw [M.perm.apply_symm_apply, h x.rev, Fin.rev_rev]
    rw [hinv, Fin.rev_rev]
  · intro h i
    have h1 := h i.rev
    have h2 : M.perm.symm i.rev = i := by
      apply Fin.rev_injective
      simpa [Fin.rev_rev] using h1
    exact (M.perm.symm_apply_eq.mp h2).symm

/-- Bijection between upper-diagonal CNMs of size `n` and upper-diagonal FTTs of size `n`. -/
noncomputable def upperDiagonalCNMEquivUpperDiagonalFTT (n : ℕ) :
    {M : CNM n // M.IsUpperDiagonal} ≃ UpperDiagonalFTT n where
  toFun M := ⟨(cnmEquivWeightZeroFTT n M.1).1,
    (isUpperDiagonal_iff_ftt_isUpperDiagonal M.1).mp M.2⟩
  invFun T :=
    have hw : T.1.weight = 0 := (FullyTieredTree.isUpperDiagonal_iff T.1).mp T.2 |>.1
    ⟨(cnmEquivWeightZeroFTT n).symm ⟨T.1, hw⟩, by
      rw [isUpperDiagonal_iff_ftt_isUpperDiagonal]
      have heq : (cnmEquivWeightZeroFTT n ((cnmEquivWeightZeroFTT n).symm ⟨T.1, hw⟩)).1 = T.1 :=
        congrArg Subtype.val ((cnmEquivWeightZeroFTT n).apply_symm_apply ⟨T.1, hw⟩)
      rw [heq]
      exact T.2⟩
  left_inv M := Subtype.ext ((cnmEquivWeightZeroFTT n).symm_apply_apply M.1)
  right_inv T := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((cnmEquivWeightZeroFTT n).apply_symm_apply ⟨T.1, _⟩)

/-- Explicit bijection between upper-diagonal complete non-ambiguous matrices of size `n`
(`0 < n`) and permutations of `Fin (n - 1)`. -/
noncomputable def upperDiagonalCNMEquivPerm (n : ℕ) (hn : 0 < n) :
    {M : CNM n // M.IsUpperDiagonal} ≃ Equiv.Perm (Fin (n - 1)) :=
  (upperDiagonalCNMEquivUpperDiagonalFTT n).trans (upperDiagonalFTTEquivPerm n hn)

/-- There are `(n - 1)!` upper-diagonal complete non-ambiguous matrices of size `n` (`0 < n`). -/
theorem card_upperDiagonalCNM (n : ℕ) (hn : 0 < n) :
    Fintype.card {M : CNM n // M.IsUpperDiagonal} = (n - 1).factorial := by
  rw [Fintype.card_congr (upperDiagonalCNMEquivPerm n hn), Fintype.card_perm, Fintype.card_fin]

/-- Boundary witness at `n = 0`: `{M : CNM 0 // M.IsUpperDiagonal}` is empty, while under
truncated natural-number subtraction `Equiv.Perm (Fin (0 - 1))` has cardinality `1 = (0 - 1)!`. -/
theorem isEmpty_upperDiagonalCNM_zero_and_card_perm_zero :
    IsEmpty {M : CNM 0 // M.IsUpperDiagonal} ∧
      Fintype.card (Equiv.Perm (Fin (0 - 1))) = 1 ∧ (0 - 1).factorial = 1 :=
  ⟨⟨fun M ↦ False.elim (Nat.lt_irrefl 0 M.val.pos)⟩, by simp, rfl⟩

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

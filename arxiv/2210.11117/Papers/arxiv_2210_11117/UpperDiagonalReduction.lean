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

public import Papers.arxiv_2210_11117.RowColSwaps
public import Papers.arxiv_2210_11117.Determinant

/-!
# Reduction of CNMs to Upper-Diagonal Form via Row and Column Swaps

This module proves Theorem 4.29 of Chen and Ohlig (`arXiv:2210.11117v2`):
every `n × n` complete non-ambiguous matrix (`CNM n`) can be transformed into an upper-diagonal
CNM by a finite sequence of valid row and column swaps (indeed, inner row and column swaps fixing
row and column `0`), tracks determinant sign parity along row/column swap sequences over any
commutative ring, and records the `4 × 4` upper-diagonal matrix `CNM.fourUpperDiag` of integer
determinant `+1`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.det_toMatrix_of_isRowOrColSwap` and
  `det_toMatrix_eq_neg_one_pow_of_swap_seq`: determinant parity tracking along row/column swap
  sequences (`main.tex`, line 906).
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.reflTransGen_isInnerSwap_upperDiagonal`: every
  `M₀ : CNM n` reduces via `Relation.ReflTransGen CNM.IsInnerSwap` to an upper-diagonal CNM.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.exists_swap_seq_upperDiagonal` and
  `reflTransGen_isRowOrColSwap_upperDiagonal`: Theorem 4.29, stated both
  as a `List.IsChain CNM.IsRowOrColSwap` witness sequence and via `Relation.ReflTransGen`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.fourUpperDiag_det_toMatrix_int`: concrete
  `4 × 4` upper-diagonal CNM with `(CNM.fourUpperDiag.toMatrix ℤ).det = 1`.

## Source correspondence

Corresponds to Subsection 4.2 (Theorem 4.29, lines 904–963) of Chen and Ohlig,
`arXiv:2210.11117v2`.

## Formalization Notes

- Subsection 4.2 (`main.tex`, line 906) states in passing that "the determinant of any
  upper-diagonal matrix is `-1`". For `n = 1` (`CNM.one`) and `n = 4` (`CNM.fourUpperDiag`), the
  determinant of an upper-diagonal `n × n` CNM is `+1`, witnessed by
  `CNM.fourUpperDiag_det_toMatrix_int`.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

/-! ### Determinant parity along row and column swaps -/

/-- A row or column swap between CNMs either leaves the matrix unchanged or multiplies the
determinant of `toMatrix R` by `-1`. -/
theorem det_toMatrix_of_isRowOrColSwap {n : ℕ} {M₁ M₂ : CNM n}
    (h : M₁.IsRowOrColSwap M₂) (R : Type*) [CommRing R] :
    (M₂.toMatrix R).det = (M₁.toMatrix R).det ∨
      (M₂.toMatrix R).det = - (M₁.toMatrix R).det := by
  rw [isRowOrColSwap_def, isRowSwap_def, isColSwap_def] at h
  rcases h with ⟨r₁, r₂, hm⟩ | ⟨c₁, c₂, hm⟩
  · by_cases hne : r₁ = r₂
    · subst hne
      have heq : M₂ = M₁ := by
        ext ⟨i, j⟩
        simpa [mem_iff] using hm i j
      exact Or.inl (heq ▸ rfl)
    · exact Or.inr (det_toMatrix_rowSwap hne hm R)
  · by_cases hne : c₁ = c₂
    · subst hne
      have heq : M₂ = M₁ := by
        ext ⟨i, j⟩
        simpa [mem_iff] using hm i j
      exact Or.inl (heq ▸ rfl)
    · exact Or.inr (det_toMatrix_colSwap hne hm R)

/-- Along any `Relation.ReflTransGen CNM.IsRowOrColSwap` sequence from `M₁` to `M₂`, the determinant
over any commutative ring `R` changes by a power of `-1`. -/
theorem exists_sign_det_toMatrix_of_reflTransGen {n : ℕ} {M₁ M₂ : CNM n}
    (h : Relation.ReflTransGen CNM.IsRowOrColSwap M₁ M₂) (R : Type*) [CommRing R] :
    ∃ k : ℕ, (M₂.toMatrix R).det = (-1 : R) ^ k * (M₁.toMatrix R).det := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail M M' _ hstep ih =>
    rcases ih with ⟨k, hk⟩
    rcases det_toMatrix_of_isRowOrColSwap hstep R with hsame | hneg
    · exact ⟨k, hsame.trans hk⟩
    · refine ⟨k + 1, ?_⟩
      rw [hneg, hk, pow_succ']
      ring

/-- Along any valid chain of row or column swaps `seq`, the first and last CNMs have determinants
differing by a sign `(-1) ^ k`. -/
theorem det_toMatrix_eq_neg_one_pow_of_swap_seq {n : ℕ} {seq : List (CNM n)}
    (hchain : seq.IsChain CNM.IsRowOrColSwap) {M₀ M_last : CNM n}
    (hhead : seq.head? = some M₀) (hlast : seq.getLast? = some M_last)
    (R : Type*) [CommRing R] :
    ∃ k : ℕ, (M_last.toMatrix R).det = (-1 : R) ^ k * (M₀.toMatrix R).det := by
  have hrt : Relation.ReflTransGen CNM.IsRowOrColSwap M₀ M_last := by
    induction seq generalizing M₀ with
    | nil => simp at hhead
    | cons x xs ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact .refl
      | cons y ys =>
        rw [List.isChain_cons_cons] at hchain
        simp only [List.getLast?_cons_cons] at hlast
        exact Relation.ReflTransGen.head hchain.1 (ih hchain.2 rfl hlast)
  exact exists_sign_det_toMatrix_of_reflTransGen hrt R

/-! ### Stage 2: Reducing all column-`0` internal sub-blocks to upper-diagonal form -/

private lemma col0Cols_card_lt {n : ℕ} {M : CNM n} {i : Fin n} (hi : i ∈ col0Ints M) :
    (col0Cols M i).card < n := by
  have hsub : col0Cols M i ⊆ Finset.univ.erase ⟨0, M.pos⟩ := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ col0_notin_col0Cols hi (h0 ▸ hj), Finset.mem_univ j⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  have hpos := M.pos
  omega

private lemma perm_block_of_upperDiag {n : ℕ} (M₁ M : CNM n) {i : Fin n} (hi : i ∈ col0Ints M₁)
    {F' : CNM (col0Rows M₁ i).card} (hF' : F'.IsUpperDiagonal)
    (hagree_i : ∀ p : Fin n × Fin n,
      p.1 ∈ col0Rows M₁ i → p.2 ∉ col0Cols M₁ i → (p ∈ M.vertices ↔ p ∈ M₁.vertices))
    (hmatch : ∀ a b : Fin (col0Rows M₁ i).card,
      (((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1,
        ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm b : col0Cols M₁ i).1) ∈
        M.vertices ↔ (a, b) ∈ F'.vertices)
    (a : Fin (col0Rows M₁ i).card) :
    M.perm ((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1 =
      ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
        ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩ : col0Cols M₁ i).1 := by
  let eR := (col0Rows M₁ i).orderIsoOfFin rfl
  let eC := (col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
  let arev : Fin (col0Rows M₁ i).card := ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩
  let r := (eR a).1
  let c := (eC arev).1
  rw [← isLeaf_iff_perm_eq]
  have hmem : (r, c) ∈ M.vertices := by
    refine (hmatch a arev).mpr ?_
    have hpa := F'.perm_mem_vertices a
    rw [isUpperDiagonal_def] at hF'
    have hrev : a.rev = arev := by
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp [arev]
      omega
    rwa [hF' a, hrev] at hpa
  rw [M.isLeaf_iff_rightmost hmem]
  intro q hq hq1
  dsimp only at hq1
  by_cases hqC : q.2 ∈ col0Cols M₁ i
  · obtain ⟨b, hb⟩ := eC.surjective ⟨q.2, hqC⟩
    have hb_val : (eC b).1 = q.2 := congrArg Subtype.val hb
    have hab : (a, b) ∈ F'.vertices := by
      refine (hmatch a b).mp ?_
      change (r, (eC b).1) ∈ M.vertices
      rw [hb_val, ← hq1]
      exact hq
    have hleF : b ≤ F'.perm a := F'.le_perm_of_mem hab
    rw [isUpperDiagonal_def] at hF'
    have hrev : a.rev = arev := by
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp [arev]
      omega
    rw [hF' a, hrev] at hleF
    rw [← hb_val]
    exact eC.monotone hleF
  · have hqM₁ : (r, q.2) ∈ M₁.vertices :=
      (hagree_i (r, q.2) (eR a).2 hqC).mp (hq1 ▸ hq)
    obtain ⟨_, hq0⟩ :=
      (col0SubBlock_of_mem_col0Ints M₁ hi).row_outside r (eR a).2 q.2 hqM₁ hqC
    rw [hq0]
    exact Fin.le_def.mpr (Nat.zero_le _)

private lemma reduce_all_col0Blocks {n : ℕ} (hn : 2 ≤ n) (M₁ : CNM n)
    (hleaf : M₁.perm.symm ⟨0, M₁.pos⟩ = ⟨n - 1, by omega⟩)
    (ih : ∀ m < n, ∀ F₀ : CNM m, ∃ F : CNM m,
      Relation.ReflTransGen CNM.IsInnerSwap F₀ F ∧ F.IsUpperDiagonal) :
    ∃ M₂ : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₁ M₂ ∧
      M₂.perm.symm ⟨0, M₂.pos⟩ = ⟨n - 1, by omega⟩ ∧
      (∀ p : Fin n × Fin n,
        (∀ i ∈ col0Ints M₁, p.1 ∉ col0Rows M₁ i ∨ p.2 ∉ col0Cols M₁ i) →
          (p ∈ M₂.vertices ↔ p ∈ M₁.vertices)) ∧
      ∀ (i : Fin n) (hi : i ∈ col0Ints M₁) (a : Fin (col0Rows M₁ i).card),
        M₂.perm ((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1 =
          ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
            ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩ : col0Cols M₁ i).1 := by
  suffices hsub : ∀ S : Finset (Fin n), ∀ hS_sub : S ⊆ col0Ints M₁,
      ∃ M : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₁ M ∧
        (∀ p : Fin n × Fin n,
          (∀ i ∈ S, p.1 ∉ col0Rows M₁ i ∨ p.2 ∉ col0Cols M₁ i) →
            (p ∈ M.vertices ↔ p ∈ M₁.vertices)) ∧
        ∀ (i : Fin n) (hi : i ∈ S) (a : Fin (col0Rows M₁ i).card),
          M.perm ((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1 =
            ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq (hS_sub hi)).symm
              ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩ : col0Cols M₁ i).1 by
    obtain ⟨M₂, hpath, hagree, hpermBlocks⟩ := hsub (col0Ints M₁) (Finset.Subset.refl _)
    have hcol0 : ∀ p : Fin n × Fin n, p.2 = ⟨0, M₂.pos⟩ → (p ∈ M₂.vertices ↔ p ∈ M₁.vertices) :=
      fun p hp2 ↦ hagree p fun i hi ↦ Or.inr (hp2 ▸ col0_notin_col0Cols hi)
    have hleaf₂ : M₂.perm.symm ⟨0, M₂.pos⟩ = ⟨n - 1, by omega⟩ := by
      have h1 : M₁.isLeaf (⟨n - 1, by omega⟩, ⟨0, M₁.pos⟩) := by
        rw [isLeaf_iff_perm_eq, ← hleaf, M₁.perm.apply_symm_apply]
      have h2 : M₂.isLeaf (⟨n - 1, by omega⟩, ⟨0, M₂.pos⟩) := by
        rw [isLeaf_def] at h1 ⊢
        dsimp only at h1 ⊢
        refine ⟨(hcol0 _ rfl).mpr h1.1, fun q hq hq1 ↦ h1.2.1 q ?_ hq1, fun q hq hq2 ↦ ?_⟩
        · have hq0 : q.2 = ⟨0, M₁.pos⟩ := by
            have := h1.2.1 q ((hagree q ?_).mp hq) hq1
            · exact Fin.ext (Nat.le_zero.mp this)
            · intro i hi
              refine Or.inl ?_
              rw [hq1, ← hleaf]
              exact col0Leaf_notin_col0Rows hi
          exact (hcol0 q hq0).mp hq
        · exact h1.2.2 q ((hcol0 q hq2).mp hq) hq2
      rw [isLeaf_iff_perm_eq] at h2
      rw [← h2, M₂.perm.symm_apply_apply]
    exact ⟨M₂, hpath, hleaf₂, hagree, hpermBlocks⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨M₁, .refl, fun _ _ ↦ Iff.rfl, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert i S hiS ihS =>
    intro hsubS
    have hi : i ∈ col0Ints M₁ := hsubS (Finset.mem_insert_self i S)
    have hS : S ⊆ col0Ints M₁ := fun x hx ↦ hsubS (Finset.mem_insert_of_mem hx)
    obtain ⟨M, hpath, hagree, hpermS⟩ := ihS hS
    have hagree_i : ∀ p : Fin n × Fin n,
        p.1 ∈ col0Rows M₁ i ∨ p.2 ∈ col0Cols M₁ i → (p ∈ M.vertices ↔ p ∈ M₁.vertices) := by
      intro p hp
      refine hagree p fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hiS (h ▸ hj)
      rcases hp with hR | hC
      · exact Or.inl (Finset.disjoint_left.mp (disjoint_col0Rows_of_ne hi (hS hj) hne) hR)
      · exact Or.inr (Finset.disjoint_left.mp (disjoint_col0Cols_of_ne hi (hS hj) hne) hC)
    let hsb₁ := col0SubBlock_of_mem_col0Ints M₁ hi
    let hsbM : Col0SubBlock M i _ (col0Rows M₁ i) (col0Cols M₁ i) :=
      { rootRow_mem := hsb₁.rootRow_mem
        rootRow_min := hsb₁.rootRow_min
        rootCol_mem := hsb₁.rootCol_mem
        rootCol_min := hsb₁.rootCol_min
        rootCol_pos := hsb₁.rootCol_pos
        root_mem := (hagree_i _ (Or.inl hsb₁.rootRow_mem)).mpr hsb₁.root_mem
        col0_mem := (hagree_i _ (Or.inl hsb₁.rootRow_mem)).mpr hsb₁.col0_mem
        row_outside := fun r hr j hj hjC ↦
          hsb₁.row_outside r hr j ((hagree_i (r, j) (Or.inl hr)).mp hj) hjC
        col_inside := fun j hj r hr ↦
          hsb₁.col_inside j hj r ((hagree_i (r, j) (Or.inr hj)).mp hr)
        row_nonempty_in := fun r hr ↦ by
          obtain ⟨j, hjC, hjM₁⟩ := hsb₁.row_nonempty_in r hr
          exact ⟨j, hjC, (hagree_i (r, j) (Or.inl hr)).mpr hjM₁⟩ }
    have hlt_n : (col0Rows M₁ i).card < n := by
      rw [card_col0Rows_eq hi]
      exact col0Cols_card_lt hi
    obtain ⟨F', hF'_path, hF'_ud⟩ :=
      ih (col0Rows M₁ i).card hlt_n (flattenSubBlock M (card_col0Rows_eq hi) hsbM)
    obtain ⟨M', hstep_path, hstep_agree, _, hstep_match⟩ :=
      lift_reflTransGen_innerSwap_col0SubBlock M (card_col0Rows_eq hi) hsbM hF'_path
    have hagree' : ∀ p : Fin n × Fin n,
        (∀ j ∈ insert i S, p.1 ∉ col0Rows M₁ j ∨ p.2 ∉ col0Cols M₁ j) →
          (p ∈ M'.vertices ↔ p ∈ M₁.vertices) := by
      intro p hp
      exact (hstep_agree p (hp i (Finset.mem_insert_self i S))).trans
        (hagree p fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
    refine ⟨M', hpath.trans hstep_path, hagree', fun j hj a ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with hj_eq | hjS
    · subst hj_eq
      exact perm_block_of_upperDiag M₁ M' hi hF'_ud
        (fun p hpR hpC ↦ hagree' p fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hkS
          · exact Or.inr hpC
          · have hne : j ≠ k := fun h ↦ hiS (h ▸ hkS)
            exact Or.inl (Finset.disjoint_left.mp (disjoint_col0Rows_of_ne hi (hsubS hk) hne) hpR))
        hstep_match a
    · have hj_int : j ∈ col0Ints M₁ := hS hjS
      have hne : i ≠ j := fun h ↦ hiS (h ▸ hjS)
      let eRj := (col0Rows M₁ j).orderIsoOfFin rfl
      let eCj := (col0Cols M₁ j).orderIsoOfFin (card_col0Rows_eq hj_int).symm
      let arev : Fin (col0Rows M₁ j).card := ⟨(col0Rows M₁ j).card - 1 - a.val, by omega⟩
      have hagree_row : ∀ c : Fin n,
          ((eRj a).1, c) ∈ M'.vertices ↔ ((eRj a).1, c) ∈ M.vertices := fun c ↦
        hstep_agree ((eRj a).1, c)
          (Or.inl (Finset.disjoint_left.mp (disjoint_col0Rows_of_ne hj_int hi hne.symm) (eRj a).2))
      have hperm_eq : M'.perm (eRj a).1 = M.perm (eRj a).1 := by
        rw [← isLeaf_iff_perm_eq]
        have hleafM : M.isLeaf ((eRj a).1, M.perm (eRj a).1) := M.isLeaf_perm (eRj a).1
        rw [isLeaf_def] at hleafM ⊢
        dsimp only at hleafM ⊢
        refine ⟨(hagree_row _).mpr hleafM.1, fun q hq hq1 ↦ ?_, fun q hq hq2 ↦ ?_⟩
        · have hq_pair : ((eRj a).1, q.2) = q := Prod.ext hq1.symm rfl
          exact hleafM.2.1 q (hq_pair ▸ (hagree_row q.2).mp (hq1 ▸ hq)) hq1
        · by_cases hq_row : q.1 ∈ col0Rows M₁ i
          · exfalso
            have hcol_notin : M.perm (eRj a).1 ∉ col0Cols M₁ i := by
              rw [hpermS j hjS a]
              exact Finset.disjoint_left.mp (disjoint_col0Cols_of_ne hj_int hi hne.symm)
                (eCj arev).2
            have hqM : q ∈ M.vertices :=
              (hstep_agree q (Or.inr (hq2 ▸ hcol_notin))).mp hq
            have hqM₁ : q ∈ M₁.vertices := (hagree_i q (Or.inl hq_row)).mp hqM
            have hcol_in := (col0SubBlock_of_mem_col0Ints M₁ hj_int).col_inside
              (M.perm (eRj a).1) (by
                rw [hpermS j hjS a]
                exact (eCj arev).2) q.1 (hq2 ▸ hqM₁)
            exact Finset.disjoint_left.mp (disjoint_col0Rows_of_ne hi hj_int hne) hq_row hcol_in
          · exact hleafM.2.2 q ((hstep_agree q (Or.inl hq_row)).mp hq) hq2
      exact hperm_eq.trans (hpermS j hjS a)

/-! ### Stage 3: Interweaving column swaps to reach upper-diagonal form -/

private lemma perm_eq_of_colPerm_block {n : ℕ} (M₂ M : CNM n) (π : Equiv.Perm (Fin n))
    (hπ0 : π ⟨0, M₂.pos⟩ = ⟨0, M₂.pos⟩)
    (hMπ : ∀ r c : Fin n, (r, c) ∈ M.vertices ↔ (r, π.symm c) ∈ M₂.vertices)
    {C : Finset (Fin n)}
    (hπ_mono : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ < c₂ → π c₁ < π c₂)
    {r : Fin n} (hpermC : M₂.perm r ∈ C)
    (hcol_in : ∀ c : Fin n, (r, c) ∈ M₂.vertices → c ∈ C ∨ c = ⟨0, M₂.pos⟩) :
    M.perm r = π (M₂.perm r) := by
  rw [← isLeaf_iff_perm_eq]
  have hmem : (r, π (M₂.perm r)) ∈ M.vertices := by
    rw [hMπ, π.symm_apply_apply]
    exact M₂.perm_mem_vertices r
  rw [M.isLeaf_iff_rightmost hmem]
  intro q hq hq1
  dsimp only at hq1 ⊢
  have hqM₂ : (r, π.symm q.2) ∈ M₂.vertices := (hMπ r q.2).mp (hq1 ▸ hq)
  rcases hcol_in (π.symm q.2) hqM₂ with hqC | hq0
  · have hleM₂ : π.symm q.2 ≤ M₂.perm r := M₂.le_perm_of_mem hqM₂
    rcases eq_or_lt_of_le hleM₂ with heq | hlt
    · have : q.2 = π (M₂.perm r) := by
        simpa using congrArg π heq
      exact le_of_eq this
    · have hlt_pi := hπ_mono (π.symm q.2) hqC (M₂.perm r) hpermC hlt
      rw [π.apply_symm_apply] at hlt_pi
      exact le_of_lt hlt_pi
  · have hq2_zero : q.2 = ⟨0, M₂.pos⟩ := by
      have := congrArg π hq0
      simpa [hπ0] using this
    rw [hq2_zero]
    exact Fin.le_def.mpr (Nat.zero_le _)

private lemma interweave_col0Blocks {n : ℕ} (hn : 2 ≤ n) (M₁ M₂ : CNM n)
    (hleaf₁ : M₁.perm.symm ⟨0, M₁.pos⟩ = ⟨n - 1, by omega⟩)
    (hleaf₂ : M₂.perm.symm ⟨0, M₂.pos⟩ = ⟨n - 1, by omega⟩)
    (hagree₂ : ∀ p : Fin n × Fin n,
      (∀ i ∈ col0Ints M₁, p.1 ∉ col0Rows M₁ i ∨ p.2 ∉ col0Cols M₁ i) →
        (p ∈ M₂.vertices ↔ p ∈ M₁.vertices))
    (hblocks₂ : ∀ (i : Fin n) (hi : i ∈ col0Ints M₁) (a : Fin (col0Rows M₁ i).card),
      M₂.perm ((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1 =
        ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
          ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩ : col0Cols M₁ i).1) :
    ∃ M : CNM n, Relation.ReflTransGen CNM.IsInnerSwap M₂ M ∧ M.IsUpperDiagonal := by
  have hleaf₂_val : (M₂.perm.symm ⟨0, M₂.pos⟩).val = n - 1 := congrArg Fin.val hleaf₂
  have hrow_col_in : ∀ (i : Fin n) (hi : i ∈ col0Ints M₁) (r c : Fin n),
      r ∈ col0Rows M₁ i → (r, c) ∈ M₂.vertices → c ∈ col0Cols M₁ i ∨ c = ⟨0, M₁.pos⟩ := by
    intro i hi r c hr hrc
    by_cases hcC : c ∈ col0Cols M₁ i
    · exact Or.inl hcC
    · have hrcM₁ : (r, c) ∈ M₁.vertices := (hagree₂ (r, c) (fun j hj ↦ by
        by_cases hij : i = j
        · exact Or.inr (hij ▸ hcC)
        · exact Or.inl (Finset.disjoint_left.mp (disjoint_col0Rows_of_ne hi hj hij) hr))).mp hrc
      exact Or.inr ((col0SubBlock_of_mem_col0Ints M₁ hi).row_outside r hr c hrcM₁ hcC).2
  have hrow_perm_eq : ∀ (M : CNM n) (π : Equiv.Perm (Fin n)),
      π ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ →
      (∀ r c : Fin n, (r, c) ∈ M.vertices ↔ (r, π.symm c) ∈ M₂.vertices) →
      (∀ i : Fin n, i ∈ col0Ints M₁ →
        ∀ c₁ ∈ col0Cols M₁ i, ∀ c₂ ∈ col0Cols M₁ i, c₁ < c₂ → π c₁ < π c₂) →
      ∀ (i : Fin n) (hi : i ∈ col0Ints M₁) (a : Fin (col0Rows M₁ i).card),
        M.perm ((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1 =
          π ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
            ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩ : col0Cols M₁ i).1 := by
    intro M π hπ0 hMπ hπ_mono i hi a
    let r := ((col0Rows M₁ i).orderIsoOfFin rfl a : col0Rows M₁ i).1
    let c₀ := ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
      ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩ : col0Cols M₁ i).1
    have hM₂r : M₂.perm r = c₀ := hblocks₂ i hi a
    change M.perm r = π c₀
    rw [← hM₂r]
    refine perm_eq_of_colPerm_block M₂ M π hπ0 hMπ (hπ_mono i hi) ?_ ?_
    · rw [hM₂r]
      exact ((col0Cols M₁ i).orderIsoOfFin (card_col0Rows_eq hi).symm
        ⟨(col0Rows M₁ i).card - 1 - a.val, by omega⟩).2
    · intro c hrc
      exact hrow_col_in i hi r c ((col0Rows M₁ i).orderIsoOfFin rfl a).2 hrc
  have hlast_perm : ∀ (M : CNM n) (π : Equiv.Perm (Fin n)),
      π ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ →
      (∀ r c : Fin n, (r, c) ∈ M.vertices ↔ (r, π.symm c) ∈ M₂.vertices) →
      M.perm ⟨n - 1, by omega⟩ = ⟨0, M.pos⟩ := by
    intro M π hπ0 hMπ
    rw [← isLeaf_iff_perm_eq]
    have hleaf₂' : M₂.isLeaf (⟨n - 1, by omega⟩, ⟨0, M₂.pos⟩) := by
      rw [isLeaf_iff_perm_eq, ← hleaf₂, M₂.perm.apply_symm_apply]
    rw [isLeaf_def] at hleaf₂' ⊢
    dsimp only at hleaf₂' ⊢
    have hπ0_symm : π.symm ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ := by
      have := congrArg π.symm hπ0
      simpa using this.symm
    refine ⟨(hMπ _ _).mpr (by rw [hπ0_symm]; exact hleaf₂'.1), fun q hq hq1 ↦ ?_, fun q hq hq2 ↦ ?_⟩
    · have hqM₂ : (⟨n - 1, by omega⟩, π.symm q.2) ∈ M₂.vertices :=
        hq1 ▸ (hMπ q.1 q.2).mp hq
      have hq0 : π.symm q.2 = ⟨0, M₂.pos⟩ :=
        Fin.ext (Nat.le_zero.mp (hleaf₂'.2.1 (⟨n - 1, by omega⟩, π.symm q.2) hqM₂ rfl))
      have hq2_zero : q.2 = ⟨0, M.pos⟩ := by
        have := congrArg π hq0
        simpa [hπ0] using this
      rw [hq2_zero]
    · have hqM₂ : (q.1, ⟨0, M₂.pos⟩) ∈ M₂.vertices := by
        have := (hMπ q.1 q.2).mp hq
        rwa [hq2, hπ0_symm] at this
      exact hleaf₂'.2.2 (q.1, ⟨0, M₂.pos⟩) hqM₂ rfl
  suffices hstage : ∀ t : ℕ, ∀ ht : t ≤ n - 2,
      ∃ (M : CNM n) (π : Equiv.Perm (Fin n)),
        Relation.ReflTransGen CNM.IsInnerSwap M₂ M ∧
        π ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ ∧
        (∀ r c : Fin n, (r, c) ∈ M.vertices ↔ (r, π.symm c) ∈ M₂.vertices) ∧
        (∀ i : Fin n, i ∈ col0Ints M₁ →
          ∀ c₁ ∈ col0Cols M₁ i, ∀ c₂ ∈ col0Cols M₁ i, c₁ < c₂ → π c₁ < π c₂) ∧
        (∀ s (hst : s < t),
          M.perm ⟨n - 2 - s, by omega⟩ =
            (⟨s + 1, by
              have h1 : t ≤ n - 2 := ‹t ≤ n - 2›
              have h2 : 2 ≤ n := hn
              omega⟩ : Fin n)) by
    obtain ⟨M, π, hpath, hπ0, hMπ, _, hplaced⟩ := hstage (n - 2) le_rfl
    refine ⟨M, hpath, ?_⟩
    rw [isUpperDiagonal_def]
    intro r
    apply Fin.ext
    rw [Fin.val_rev]
    by_cases hr_last : r.val = n - 1
    · have h1 := hlast_perm M π hπ0 hMπ
      have hreq : r = ⟨n - 1, by omega⟩ := Fin.ext hr_last
      rw [hreq, h1]
      dsimp only
      omega
    · by_cases hr_pos : 0 < r.val
      · have hs : n - 2 - r.val < n - 2 := by omega
        have h1 := hplaced (n - 2 - r.val) hs
        have hreq : (⟨n - 2 - (n - 2 - r.val), by have := r.isLt; omega⟩ : Fin n) = r :=
          Fin.ext (by dsimp only; omega)
        rw [hreq] at h1
        rw [h1]
        dsimp only
        omega
      · have hr0 : r = ⟨0, M.pos⟩ := Fin.ext (by dsimp only; omega)
        rw [hr0]
        have hlt := (M.perm ⟨0, M.pos⟩).isLt
        have hne_lt : ∀ k : ℕ, k < n - 1 → (M.perm ⟨0, M.pos⟩).val ≠ k := by
          intro k hk hval
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · have heq : M.perm ⟨0, M.pos⟩ = M.perm ⟨n - 1, by omega⟩ :=
              (Fin.ext hval).trans (hlast_perm M π hπ0 hMπ).symm
            have h0last := M.perm.injective heq
            have := congrArg Fin.val h0last
            dsimp at this
            omega
          · have hs : k - 1 < n - 2 := by omega
            have h1 := hplaced (k - 1) hs
            have heq : M.perm ⟨0, M.pos⟩ = M.perm ⟨n - 2 - (k - 1), by omega⟩ :=
              (Fin.ext (by dsimp; omega)).trans h1.symm
            have h0r := M.perm.injective heq
            have := congrArg Fin.val h0r
            dsimp at this
            omega
        have hval0 : (M.perm ⟨0, M.pos⟩).val = n - 1 := by
          by_contra hne
          exact hne_lt (M.perm ⟨0, M.pos⟩).val (by omega) rfl
        omega
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨M₂, 1, .refl, rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ hlt ↦ hlt,
      fun s hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨M₀, π₀, hpath₀, hπ₀0, hMπ₀, hπ₀_mono, hplaced₀⟩ := ih (by omega)
    let rt : Fin n := ⟨n - 2 - t, by omega⟩
    have hrt_ne_leaf : rt ≠ M₁.perm.symm ⟨0, M₁.pos⟩ := by
      rw [hleaf₁]
      intro h
      have := congrArg Fin.val h
      dsimp [rt] at this
      omega
    obtain ⟨ic, hic, hrt_row⟩ := exists_col0Int_of_ne_leaf hrt_ne_leaf
    let eR := (col0Rows M₁ ic).orderIsoOfFin rfl
    let eC := (col0Cols M₁ ic).orderIsoOfFin (card_col0Rows_eq hic).symm
    obtain ⟨at_, hat⟩ := eR.surjective ⟨rt, hrt_row⟩
    have hat_val : (eR at_).1 = rt := congrArg Subtype.val hat
    have hperm_rt_ge : ∀ (M : CNM n) (π : Equiv.Perm (Fin n)),
        π ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ →
        (∀ r c : Fin n, (r, c) ∈ M.vertices ↔ (r, π.symm c) ∈ M₂.vertices) →
        (∀ s (hst : s < t), M.perm ⟨n - 2 - s, by omega⟩ = ⟨s + 1, by omega⟩) →
        t + 1 ≤ (M.perm rt).val := by
      intro M π hπ0 hMπ hplaced
      have hne0 : (M.perm rt).val ≠ 0 := fun hv ↦ by
        have heq : M.perm rt = M.perm ⟨n - 1, by omega⟩ :=
          (Fin.ext hv).trans (hlast_perm M π hπ0 hMπ).symm
        have := congrArg Fin.val (M.perm.injective heq)
        dsimp [rt] at this
        omega
      have hnes : ∀ s (hst : s < t), (M.perm rt).val ≠ s + 1 := fun s hs hv ↦ by
        have heq : M.perm rt = M.perm ⟨n - 2 - s, by omega⟩ :=
          (Fin.ext hv).trans (hplaced s hs).symm
        have := congrArg Fin.val (M.perm.injective heq)
        dsimp [rt] at this
        omega
      by_contra hlt
      exact hnes ((M.perm rt).val - 1) (by omega) (by omega)
    suffices hmove : ∀ d : ℕ, ∀ (M : CNM n) (π : Equiv.Perm (Fin n)),
        Relation.ReflTransGen CNM.IsInnerSwap M₂ M →
        π ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ →
        (∀ r c : Fin n, (r, c) ∈ M.vertices ↔ (r, π.symm c) ∈ M₂.vertices) →
        (∀ i : Fin n, i ∈ col0Ints M₁ →
          ∀ c₁ ∈ col0Cols M₁ i, ∀ c₂ ∈ col0Cols M₁ i, c₁ < c₂ → π c₁ < π c₂) →
        (∀ s (hst : s < t), M.perm ⟨n - 2 - s, by omega⟩ = ⟨s + 1, by omega⟩) →
        (M.perm rt).val - (t + 1) = d →
        ∃ (M' : CNM n) (π' : Equiv.Perm (Fin n)),
          Relation.ReflTransGen CNM.IsInnerSwap M₂ M' ∧
          π' ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ ∧
          (∀ r c : Fin n, (r, c) ∈ M'.vertices ↔ (r, π'.symm c) ∈ M₂.vertices) ∧
          (∀ i : Fin n, i ∈ col0Ints M₁ →
            ∀ c₁ ∈ col0Cols M₁ i, ∀ c₂ ∈ col0Cols M₁ i, c₁ < c₂ → π' c₁ < π' c₂) ∧
          (∀ s (hst : s < t + 1), M'.perm ⟨n - 2 - s, by omega⟩ = ⟨s + 1, by omega⟩) from
      hmove ((M₀.perm rt).val - (t + 1)) M₀ π₀ hpath₀ hπ₀0 hMπ₀ hπ₀_mono hplaced₀ rfl
    intro d
    induction d with
    | zero =>
      intro M π hpath hπ0 hMπ hπ_mono hplaced hd
      have hge := hperm_rt_ge M π hπ0 hMπ hplaced
      have hrt_eq : M.perm rt = ⟨t + 1, by have := ht; omega⟩ := Fin.ext (by dsimp only; omega)
      refine ⟨M, π, hpath, hπ0, hMπ, hπ_mono, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · exact hplaced s hlt
      · exact hrt_eq
    | succ d ihd =>
      intro M π hpath hπ0 hMπ hπ_mono hplaced hd
      have hge := hperm_rt_ge M π hπ0 hMπ hplaced
      let c := M.perm rt
      have hc_gt : t + 1 < c.val := by
        dsimp [c]
        omega
      let c' : Fin n := ⟨c.val - 1, by omega⟩
      have hc'c : c'.val + 1 = c.val := by
        dsimp [c']
        omega
      let arev : Fin (col0Rows M₁ ic).card :=
        ⟨(col0Rows M₁ ic).card - 1 - at_.val, by omega⟩
      have hc_eq : c = π (eC arev).1 := by
        dsimp [c]
        rw [← hat_val]
        exact hrow_perm_eq M π hπ0 hMπ hπ_mono ic hic at_
      have hπc_mem : π.symm c ∈ col0Cols M₁ ic := by
        rw [hc_eq, π.symm_apply_apply]
        exact (eC arev).2
      have hπc'_not_mem : π.symm c' ∉ col0Cols M₁ ic := by
        intro hc'C
        obtain ⟨b', hb'⟩ := eC.surjective ⟨π.symm c', hc'C⟩
        have hb'_val : (eC b').1 = π.symm c' := congrArg Subtype.val hb'
        have hlt_pre : (eC b').1 < (eC arev).1 := by
          by_contra hge_pre
          have hle_pre : (eC arev).1 ≤ (eC b').1 := le_of_not_gt hge_pre
          rcases eq_or_lt_of_le hle_pre with heq_pre | hlt_pre'
          · have : c = c' := by
              rw [hc_eq, heq_pre, hb'_val, π.apply_symm_apply]
            have := congrArg Fin.val this
            omega
          · have := hπ_mono ic hic (eC arev).1 (eC arev).2 (eC b').1 (eC b').2 hlt_pre'
            rw [← hc_eq, hb'_val, π.apply_symm_apply] at this
            rw [Fin.lt_def] at this
            omega
        have hb'_lt : b' < arev := eC.strictMono.lt_iff_lt.mp hlt_pre
        let b'rev : Fin (col0Rows M₁ ic).card :=
          ⟨(col0Rows M₁ ic).card - 1 - b'.val, by omega⟩
        have hat_lt : at_ < b'rev := by
          rw [Fin.lt_def] at hb'_lt ⊢
          dsimp [arev, b'rev] at hb'_lt ⊢
          omega
        let r' := (eR b'rev).1
        have hr'_gt : rt < r' := by
          rw [← hat_val]
          exact eR.strictMono hat_lt
        have hr'_lt : r'.val < n - 1 := by
          have hne_leaf : r' ≠ M₁.perm.symm ⟨0, M₁.pos⟩ := fun h ↦
            col0Leaf_notin_col0Rows hic (h ▸ (eR b'rev).2)
          rw [hleaf₁] at hne_leaf
          have hne_val : r'.val ≠ n - 1 := fun hv ↦ hne_leaf (Fin.ext hv)
          have := r'.isLt
          omega
        let s := n - 2 - r'.val
        have hs_lt : s < t := by
          rw [Fin.lt_def] at hr'_gt
          dsimp [rt, s] at hr'_gt ⊢
          omega
        have hr'_eq : (⟨n - 2 - s, by omega⟩ : Fin n) = r' := Fin.ext (by dsimp [s]; omega)
        have hperm_r'_1 : M.perm r' = c' := by
          dsimp [r']
          rw [hrow_perm_eq M π hπ0 hMπ hπ_mono ic hic b'rev]
          have hb'rev_eq :
              (⟨(col0Rows M₁ ic).card - 1 - b'rev.val, by omega⟩ :
                Fin (col0Rows M₁ ic).card) = b' := by
            apply Fin.ext
            dsimp [b'rev]
            omega
          rw [hb'rev_eq, hb'_val, π.apply_symm_apply]
        have hperm_r'_2 : M.perm r' = ⟨s + 1, by omega⟩ := hr'_eq ▸ hplaced s hs_lt
        have hval_eq := congrArg Fin.val (hperm_r'_1.symm.trans hperm_r'_2)
        dsimp [c'] at hval_eq
        omega
      have hdisj : ∀ r : Fin n, ¬ ((r, c') ∈ M.vertices ∧ (r, c) ∈ M.vertices) := by
        rintro r ⟨hr1, hr2⟩
        have hr1M₂ : (r, π.symm c') ∈ M₂.vertices := (hMπ r c').mp hr1
        have hr2M₂ : (r, π.symm c) ∈ M₂.vertices := (hMπ r c).mp hr2
        have hπc'_pos : 0 < (π.symm c').val := by
          have hne0 : π.symm c' ≠ ⟨0, M₁.pos⟩ := fun h ↦ by
            have : c' = ⟨0, M₁.pos⟩ := by
              have := congrArg π h
              simpa [hπ0] using this
            have := congrArg Fin.val this
            dsimp [c'] at this
            omega
          have : (π.symm c').val ≠ 0 := fun hv ↦ hne0 (Fin.ext hv)
          omega
        obtain ⟨j, hj, hjC⟩ := exists_col0Int_of_pos_col (M := M₁) hπc'_pos
        have hne : j ≠ ic := fun heq ↦ hπc'_not_mem (heq ▸ hjC)
        have hr_j : r ∈ col0Rows M₁ j := by
          by_cases hM₁ : (r, π.symm c') ∈ M₁.vertices
          · exact (col0SubBlock_of_mem_col0Ints M₁ hj).col_inside (π.symm c') hjC r hM₁
          · by_contra hr_notin
            refine hM₁ ((hagree₂ (r, π.symm c') fun k hk ↦ ?_).mp hr1M₂)
            by_cases hjk : j = k
            · exact Or.inl (hjk ▸ hr_notin)
            · exact Or.inr fun hck ↦
                Finset.disjoint_left.mp (disjoint_col0Cols_of_ne hj hk hjk) hjC hck
        have hr_ic : r ∈ col0Rows M₁ ic := by
          by_cases hM₁ : (r, π.symm c) ∈ M₁.vertices
          · exact (col0SubBlock_of_mem_col0Ints M₁ hic).col_inside (π.symm c) hπc_mem r hM₁
          · by_contra hr_notin
            refine hM₁ ((hagree₂ (r, π.symm c) fun k hk ↦ ?_).mp hr2M₂)
            by_cases hik : ic = k
            · exact Or.inl (hik ▸ hr_notin)
            · exact Or.inr fun hck ↦
                Finset.disjoint_left.mp (disjoint_col0Cols_of_ne hic hk hik) hπc_mem hck
        exact Finset.disjoint_left.mp (disjoint_col0Rows_of_ne hj hic hne) hr_j hr_ic
      let M' := adjColSwapCNM M c' c (by dsimp [c']; omega) hc'c hdisj
      let π' : Equiv.Perm (Fin n) := Equiv.swap c' c * π
      have hstep : M.IsInnerSwap M' := by
        rw [isInnerSwap_def, isInnerColSwap_def]
        exact Or.inr ⟨c', c, by dsimp [c']; omega, by omega,
          fun r col ↦ mem_adjColSwapCNM_iff M c' c (by dsimp [c']; omega) hc'c hdisj r col⟩
      have hπ'0 : π' ⟨0, M₁.pos⟩ = ⟨0, M₁.pos⟩ := by
        dsimp [π']
        rw [hπ0]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp [c'] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hMπ' : ∀ r col : Fin n, (r, col) ∈ M'.vertices ↔ (r, π'.symm col) ∈ M₂.vertices := by
        intro r col
        dsimp only [M', π']
        rw [mem_adjColSwapCNM_iff, hMπ, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
          Equiv.symm_swap]
      have hπ'_mono : ∀ i : Fin n, i ∈ col0Ints M₁ →
          ∀ c₁ ∈ col0Cols M₁ i, ∀ c₂ ∈ col0Cols M₁ i, c₁ < c₂ → π' c₁ < π' c₂ := by
        intro i hi c₁ hc₁ c₂ hc₂ hlt
        dsimp [π']
        refine swap_adj_lt_iff hc'c (hπ_mono i hi c₁ hc₁ c₂ hc₂ hlt) ?_
        rintro ⟨h1, h2⟩
        have hc₁_eq : c₁ = π.symm c' := by
          have := congrArg π.symm h1
          simpa using this
        have hc₂_eq : c₂ = π.symm c := by
          have := congrArg π.symm h2
          simpa using this
        have hi_eq : i = ic := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_col0Cols_of_ne hi hic hne)
            (hc₂_eq ▸ hc₂) hπc_mem
        exact hπc'_not_mem (hi_eq ▸ hc₁_eq ▸ hc₁)
      have hplaced' : ∀ s (hst : s < t),
          M'.perm ⟨n - 2 - s, by omega⟩ = ⟨s + 1, by omega⟩ := by
        intro s hs
        dsimp [M']
        rw [adjColSwapCNM_perm, hplaced s hs]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp [c'] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hd' : (M'.perm rt).val - (t + 1) = d := by
        have hperm' : M'.perm rt = c' := by
          dsimp [M', c]
          rw [adjColSwapCNM_perm]
          exact Equiv.swap_apply_right c' (M.perm rt)
        rw [hperm']
        dsimp [c']
        omega
      exact ihd M' π' (hpath.tail hstep) hπ'0 hMπ' hπ'_mono hplaced' hd'

/-! ### Main reduction theorems -/

/-- Every `n × n` complete non-ambiguous matrix `M₀` can be transformed into an upper-diagonal CNM
by a finite sequence of inner row and column swaps (preserving row `0` and column `0`). -/
theorem reflTransGen_isInnerSwap_upperDiagonal :
    ∀ (n : ℕ) (M₀ : CNM n), ∃ M : CNM n,
      Relation.ReflTransGen CNM.IsInnerSwap M₀ M ∧ M.IsUpperDiagonal := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M₀
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hpos := M₀.pos
      omega
    · refine ⟨M₀, .refl, ?_⟩
      rw [isUpperDiagonal_def]
      intro i
      exact Subsingleton.elim _ _
    · obtain ⟨M₁, hpath₁, hleaf₁⟩ := exists_innerSwap_col0_leaf_last hn2 M₀
      obtain ⟨M₂, hpath₂, hleaf₂, hagree₂, hblocks₂⟩ :=
        reduce_all_col0Blocks hn2 M₁ hleaf₁ ih
      obtain ⟨M₃, hpath₃, hud₃⟩ :=
        interweave_col0Blocks hn2 M₁ M₂ hleaf₁ hleaf₂ hagree₂ hblocks₂
      exact ⟨M₃, (hpath₁.trans hpath₂).trans hpath₃, hud₃⟩

/-- Every `n × n` CNM `M₀` is related to an upper-diagonal CNM by
`Relation.ReflTransGen CNM.IsRowOrColSwap`. -/
theorem reflTransGen_isRowOrColSwap_upperDiagonal {n : ℕ} (M₀ : CNM n) :
    ∃ M : CNM n, Relation.ReflTransGen CNM.IsRowOrColSwap M₀ M ∧ M.IsUpperDiagonal := by
  obtain ⟨M, hinner, hud⟩ := reflTransGen_isInnerSwap_upperDiagonal n M₀
  exact ⟨M, hinner.lift id (fun _ _ h ↦ IsInnerSwap.isRowOrColSwap h), hud⟩

/-- For every `n × n` CNM `M₀`, there exists a nonempty finite sequence `seq : List (CNM n)`
starting at `M₀` and ending at an upper-diagonal CNM such that consecutive entries are related by a
valid row or column swap. -/
theorem exists_swap_seq_upperDiagonal {n : ℕ} (M₀ : CNM n) :
    ∃ seq : List (CNM n),
      seq.head? = some M₀ ∧
      (∃ M_last : CNM n, seq.getLast? = some M_last ∧ M_last.IsUpperDiagonal) ∧
      seq.IsChain CNM.IsRowOrColSwap := by
  obtain ⟨M, hrt, hud⟩ := reflTransGen_isRowOrColSwap_upperDiagonal M₀
  suffices h : ∀ {A B : CNM n}, Relation.ReflTransGen CNM.IsRowOrColSwap A B →
      ∃ seq : List (CNM n),
        seq.head? = some A ∧
        seq.getLast? = some B ∧
        seq.IsChain CNM.IsRowOrColSwap by
    obtain ⟨seq, hhead, hlast, hchain⟩ := h hrt
    exact ⟨seq, hhead, ⟨M, hlast, hud⟩, hchain⟩
  intro A B hAB
  induction hAB using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[B], rfl, rfl, List.isChain_singleton _⟩
  | @head X Y hXY _ ih =>
    obtain ⟨seq, hhead, hlast, hchain⟩ := ih
    cases seq with
    | nil => simp at hhead
    | cons z zs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨X :: z :: zs, rfl, by simpa using hlast,
        List.isChain_cons_cons.mpr ⟨hXY, hchain⟩⟩

/-! ### Concrete `4 × 4` upper-diagonal witness of determinant `+1` -/

/-- The `4 × 4` upper-diagonal CNM `CNM.fourUpperDiag` has integer determinant `+1`, showing that
upper-diagonal CNMs can have determinant `+1` as well as `-1`. -/
theorem fourUpperDiag_det_toMatrix_int :
    (CNM.fourUpperDiag.toMatrix ℤ).det = 1 := by
  rw [CNM.det_toMatrix_int, CNM.fourUpperDiag_perm]
  decide

end CNM

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

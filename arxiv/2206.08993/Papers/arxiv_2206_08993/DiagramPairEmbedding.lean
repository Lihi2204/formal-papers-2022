module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Pan, Tianyi Yu, "A Bijection
   Between K-Kohnert Diagrams and Reverse Set-Valued Tableaux", arXiv:2206.08993,
   https://arxiv.org/abs/2206.08993, DOI: https://doi.org/10.37236/11434. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.KeyPolynomial.KKohnert
public import PaperLib.Combinatorics.KeyPolynomial.Lascoux

/-!
# Diagram-Pair Embedding of Reverse Set-Valued Tableaux

This module formalizes Subsection 2.2 (*Viewing $\RSVT(\alpha)$ as a pair of diagrams*,
`main.tex`, lines 295–376) together with Examples 2.2, 2.4, and 2.12 of Jianping Pan and
Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued tableaux*
(`arXiv:2206.08993`).

The embedding `toDiagramPair n` sends `T : ReverseSetValuedTableau` to a pair
`(L(T), E(T)) : DiagramPair n` recording leading and extra entries below `n` in each column of `T`.
On tableaux with entries `< n`, `toDiagramPair n` is injective, preserves row weight and excess,
admits explicit column-by-column recovery of `T`, respects leading-tableau projection, and commutes
with column-`0` peeling.

## Main declarations

- `toDiagramPair`, `mem_toDiagramPair_kohnert_iff`, `mem_toDiagramPair_ghost_iff`,
  `mem_toDiagramPair_cells_iff`: diagram-pair embedding and cell-membership characterizations.
- `card_toDiagramPair_kohnert`, `weight_toDiagramPair`, `excess_toDiagramPair`,
  `toDiagramPair_leadingTableau_toSetValued`, `ghost_toDiagramPair_eq_empty_iff`,
  `toDiagramPair_keyTableau_toSetValued`: cardinality, weight/excess preservation, and leading
  projection.
- `colLen_eq_card_diagramColSet_toDiagramPair`, `leadingTableau_entry_eq_descGet_toDiagramPair`,
  `entry_eq_recover_toDiagramPair`, `toDiagramPair_injOn`: column-by-column recovery and
  injectivity.
- `IsRsvtDiagramPair`, `rsvtOfDiagramPair`, `rsvtOfDiagramPairOpt`, `rsvtEquivDiagramPair`:
  decidable image characterization, computable partial inverse, and bundled equivalence.
- `ofDiagram_kohnert_mem_image_rssytOfComp`, `filter_ghost_empty_image_rsvtOfComp`,
  `lascouxPolynomial_eq_sum_image_toDiagramPair`: compatibility with `rssytOfComp`, `rsvtOfComp`,
  and `lascouxPolynomial`.
- `shiftLeft_toDiagramPair`, `card_filter_lt_colZeroKohnert_gt`,
  `isRsvtDiagramPair_consColZero_iff`: column-`0` peeling and suffix-count inequality.
- `witnessRsvtZeroTwoOne_mem_rsvtOfComp`,
  `toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams`, `toDiagramPair_witnessRsvtSix`:
  concrete witnesses for `![0, 2, 1]` and shape `(3, 2)`.

## Source correspondence

Complete coverage of Subsection 2.2 (`main.tex`, lines 295–376) and
associated concrete examples inside `namespace Papers.arxiv_2206_08993`:
- Diagram-pair embedding, recovery, injectivity, weight/excess preservation (lines 327–349):
  `toDiagramPair`, `entry_eq_recover_toDiagramPair`, `toDiagramPair_injOn`, `weight_toDiagramPair`,
  `excess_toDiagramPair`, `rsvtEquivDiagramPair`.
- Example `\label{RSVT as diagram pair}` (lines 351–368): `toDiagramPair_witnessRsvtSix`.
- Remark on leading diagrams (lines 370–376): `ofDiagram_kohnert_mem_image_rssytOfComp`,
  `filter_ghost_empty_image_rsvtOfComp`.
- Example `\label{eg_021k}` diagram-pair comparison (lines 531–648):
  `witnessRsvtZeroTwoOne_mem_rsvtOfComp`,
  `toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Auxiliary `descGet` and Suffix-Counting Lemmas -/

section DescGetHelpers

private lemma descGet_mem :
    ∀ (i : ℕ) (S : Finset ℕ), i < S.card → ReverseSemistandardTableau.descGet S i ∈ S
  | 0, S, hi => by
    have hne : S.Nonempty := Finset.card_pos.mp hi
    rw [ReverseSemistandardTableau.descGet_zero, dite_eq_left hne]; exact S.max'_mem hne
  | i + 1, S, hi => by
    have hne : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hi)
    rw [ReverseSemistandardTableau.descGet_succ, dite_eq_left hne]
    exact Finset.erase_subset _ _ (descGet_mem i _ (by
      rw [Finset.card_erase_of_mem (S.max'_mem hne)]; omega))

private lemma injOn_descGet_range (S : Finset ℕ) :
    Set.InjOn (ReverseSemistandardTableau.descGet S) (Finset.range S.card) := by
  intro i₁ hi₁ i₂ hi₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
  · exact absurd heq (ReverseSemistandardTableau.descGet_strictAnti h12 hi₂).ne'
  · rfl
  · exact absurd heq (ReverseSemistandardTableau.descGet_strictAnti h21 hi₁).ne

private lemma image_descGet_range (S : Finset ℕ) :
    (Finset.range S.card).image (ReverseSemistandardTableau.descGet S) = S :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦
      let ⟨i, hi, h⟩ := Finset.mem_image.mp hx
      h ▸ descGet_mem i S (Finset.mem_range.mp hi))
    (by rw [Finset.card_image_of_injOn (injOn_descGet_range S), Finset.card_range])

private lemma filter_range_lt_descGet_eq (S : Finset ℕ) (e : ℕ) :
    (Finset.range S.card).filter (fun j ↦ e < ReverseSemistandardTableau.descGet S j) =
      Finset.range (S.filter (e < ·)).card := by
  let P := (Finset.range S.card).filter (fun j ↦ e < ReverseSemistandardTableau.descGet S j)
  have himg : P.image (ReverseSemistandardTableau.descGet S) = S.filter (e < ·) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, P]
    constructor
    · rintro ⟨j, ⟨hj, hej⟩, rfl⟩; exact ⟨descGet_mem j S hj, hej⟩
    · rintro ⟨hxS, hex⟩
      rcases Finset.mem_image.mp ((image_descGet_range S).symm ▸ hxS) with ⟨j, hj, rfl⟩
      exact ⟨j, ⟨Finset.mem_range.mp hj, hex⟩, rfl⟩
  have hcard : P.card = (S.filter (e < ·)).card := by
    rw [← himg,
      Finset.card_image_of_injOn ((injOn_descGet_range S).mono (Finset.filter_subset _ _))]
  have hdown : ∀ a b : ℕ, a ≤ b → b ∈ P → a ∈ P := fun a b hab hb ↦ by
    rcases Finset.mem_filter.mp hb with ⟨hb_r, heb⟩
    have hb_lt : b < S.card := Finset.mem_range.mp hb_r
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hab hb_lt), ?_⟩
    exact hab.eq_or_lt.elim (fun h ↦ h ▸ heb) fun hlt ↦
      heb.trans (ReverseSemistandardTableau.descGet_strictAnti hlt hb_lt)
  rw [← hcard]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_range.mpr ?_)
    (by rw [Finset.card_range])
  exact lt_of_lt_of_le (by simp) (Finset.card_le_card fun y hy ↦
    hdown y x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hx)

private lemma lt_descGet_iff_lt_card_filter {S : Finset ℕ} {i e : ℕ} (hi : i < S.card) :
    e < ReverseSemistandardTableau.descGet S i ↔ i < (S.filter (e < ·)).card := by
  have hmem : i ∈ (Finset.range S.card).filter
      (fun j ↦ e < ReverseSemistandardTableau.descGet S j) ↔
      i ∈ Finset.range (S.filter (e < ·)).card := by rw [filter_range_lt_descGet_eq]
  simpa only [Finset.mem_filter, Finset.mem_range, hi, true_and] using hmem

private lemma descGet_le_iff_card_filter_le {S : Finset ℕ} {i e : ℕ} (hi : i < S.card) :
    ReverseSemistandardTableau.descGet S i ≤ e ↔ (S.filter (e < ·)).card ≤ i := by
  simpa only [not_lt] using (lt_descGet_iff_lt_card_filter hi).not

private lemma card_filter_lt_map_val {n : ℕ} (K : Finset (Fin n)) (e : Fin n) :
    ((K.map Fin.valEmbedding).filter (e.1 < ·)).card = (K.filter (e < ·)).card := by
  rw [Finset.filter_map, Finset.card_map]; rfl

private lemma filter_range_lt_descGet_diagramColSet {n : ℕ} (K : Diagram n) (c : ℕ) (e : Fin n) :
    (Finset.range (diagramColSet K c).card).filter (fun j ↦
        e.1 < ReverseSemistandardTableau.descGet
          ((diagramColSet K c).map Fin.valEmbedding) j) =
      Finset.range ((diagramColSet K c).filter (e < ·)).card := by
  have h := filter_range_lt_descGet_eq ((diagramColSet K c).map Fin.valEmbedding) e.1
  rwa [Finset.card_map, card_filter_lt_map_val] at h

private lemma exists_max'_eq_iff_of_eq_range {S : Finset ℕ} {k i : ℕ} (hS : S = Finset.range k) :
    (∃ hne : S.Nonempty, i = S.max' hne) ↔ k = i + 1 := by
  subst hS; constructor
  · rintro ⟨hne, rfl⟩
    have hlt := Finset.mem_range.mp (Finset.max'_mem _ hne)
    by_contra hne_k
    have hle := Finset.le_max' (Finset.range k) ((Finset.range k).max' hne + 1)
      (Finset.mem_range.mpr (by omega))
    omega
  · rintro rfl
    have hne : (Finset.range (i + 1)).Nonempty := ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i)⟩
    exact ⟨hne, le_antisymm
      (Finset.le_max' _ _ (Finset.mem_range.mpr (Nat.lt_succ_self i)))
      (Finset.max'_le _ _ _ fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

end DescGetHelpers

/-! ### Diagram-Pair Embedding of Reverse Set-Valued Tableaux -/

section Embedding

variable {n : ℕ}

/-- Embed a reverse set-valued tableau `T` into `DiagramPair n` by placing `(max T(i, c), c)` in
`kohnert` (when `< n`) and each extra element `x ∈ T(i, c) \ {max T(i, c)}` below `n` in `ghost`. -/
def toDiagramPair (n : ℕ) (T : ReverseSetValuedTableau) : DiagramPair n where
  kohnert := T.shape.cells.biUnion fun p ↦
    if h : T.leadingTableau.entry p.1 p.2 < n then
      {(⟨T.leadingTableau.entry p.1 p.2, h⟩, p.2)}
    else ∅
  ghost := T.shape.cells.biUnion fun p ↦
    (T.entry p.1 p.2).biUnion fun x ↦
      if h : x < n ∧ x ≠ T.leadingTableau.entry p.1 p.2 then {(⟨x, h.1⟩, p.2)} else ∅
  disjoint := Finset.disjoint_left.mpr fun ⟨r, c⟩ hk hg ↦ by
    simp only [Finset.mem_biUnion, YoungDiagram.mem_cells] at hk hg
    rcases hk with ⟨⟨i₁, c₁⟩, hc₁, hk₁⟩; dsimp only at hk₁
    split_ifs at hk₁ with hlt₁
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hk₁; rcases hk₁ with ⟨hr₁, rfl⟩
      rcases hg with ⟨⟨i₂, c₂⟩, hc₂, x, hx, hg₂⟩; dsimp only at hg₂
      split_ifs at hg₂ with hlt₂
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hg₂; rcases hg₂ with ⟨hr₂, rfl⟩
        have hr_eq : T.leadingTableau.entry i₁ c = x := congrArg Fin.val (hr₁.symm.trans hr₂)
        have hmem₁ : x ∈ T.entry i₁ c := hr_eq ▸ T.leadingTableau_entry_mem hc₁
        rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
        · exact (T.col_strict h12 hc₂ hmem₁ hx).false
        · exact hlt₂.2 hr_eq.symm
        · exact (T.col_strict h21 hc₁ hx hmem₁).false
      · exact absurd hg₂ (Finset.notMem_empty _)
    · exact absurd hk₁ (Finset.notMem_empty _)

/-- Membership in `(toDiagramPair n T).kohnert` holds iff `r.1` is a leading entry in column `c`. -/
@[simp, grind =] theorem mem_toDiagramPair_kohnert_iff {T : ReverseSetValuedTableau}
    {r : Fin n} {c : ℕ} :
    (r, c) ∈ (toDiagramPair n T).kohnert ↔
      ∃ i : ℕ, (i, c) ∈ T.shape ∧ T.leadingTableau.entry i c = r.1 := by
  dsimp only [toDiagramPair]; simp only [Finset.mem_biUnion, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨i, c'⟩, hic, hmem⟩; dsimp only at hmem
    split_ifs at hmem with hlt
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨hr, rfl⟩
      exact ⟨i, hic, (congrArg Fin.val hr).symm⟩
    · exact absurd hmem (Finset.notMem_empty _)
  · rintro ⟨i, hic, hr⟩
    refine ⟨(i, c), hic, ?_⟩
    have hlt : T.leadingTableau.entry i c < n := hr ▸ r.2
    dsimp only; rw [dite_eq_left hlt, Finset.mem_singleton]; exact Prod.ext (Fin.ext hr.symm) rfl

/-- Membership in `(toDiagramPair n T).ghost` holds iff `r.1` is an extra entry in column `c`. -/
@[simp, grind =] theorem mem_toDiagramPair_ghost_iff {T : ReverseSetValuedTableau}
    {r : Fin n} {c : ℕ} :
    (r, c) ∈ (toDiagramPair n T).ghost ↔
      ∃ i : ℕ, (i, c) ∈ T.shape ∧ r.1 ∈ T.entry i c ∧ r.1 ≠ T.leadingTableau.entry i c := by
  dsimp only [toDiagramPair]; simp only [Finset.mem_biUnion, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨i, c'⟩, hic, x, hx, hmem⟩; dsimp only at hmem
    split_ifs at hmem with hcond
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨hr, rfl⟩
      have hx_eq : r.1 = x := congrArg Fin.val hr
      exact ⟨i, hic, hx_eq ▸ hx, hx_eq ▸ hcond.2⟩
    · exact absurd hmem (Finset.notMem_empty _)
  · rintro ⟨i, hic, hr_mem, hr_ne⟩
    refine ⟨(i, c), hic, r.1, hr_mem, ?_⟩
    have hcond : r.1 < n ∧ r.1 ≠ T.leadingTableau.entry i c := ⟨r.2, hr_ne⟩
    dsimp only; rw [dite_eq_left hcond, Finset.mem_singleton]

/-- Membership in `(toDiagramPair n T).cells` holds iff `r.1` appears in column `c` of `T`. -/
@[grind =] theorem mem_toDiagramPair_cells_iff {T : ReverseSetValuedTableau}
    {r : Fin n} {c : ℕ} :
    (r, c) ∈ (toDiagramPair n T).cells ↔ ∃ i : ℕ, (i, c) ∈ T.shape ∧ r.1 ∈ T.entry i c := by
  rw [DiagramPair.mem_cells_iff, mem_toDiagramPair_kohnert_iff, mem_toDiagramPair_ghost_iff]
  constructor
  · rintro (⟨i, hic, hi⟩ | ⟨i, hic, hmem, _⟩)
    · exact ⟨i, hic, hi ▸ T.leadingTableau_entry_mem hic⟩
    · exact ⟨i, hic, hmem⟩
  · rintro ⟨i, hic, hmem⟩
    by_cases hlead : r.1 = T.leadingTableau.entry i c
    · exact Or.inl ⟨i, hic, hlead.symm⟩
    · exact Or.inr ⟨i, hic, hmem, hlead⟩

/-- When all entries of `T` are `< n`, `(toDiagramPair n T).kohnert.card = T.shape.card`. -/
theorem card_toDiagramPair_kohnert {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    (toDiagramPair n T).kohnert.card = T.shape.card := by
  symm
  refine Finset.card_bij
    (fun p hp ↦ (⟨T.leadingTableau.entry p.1 p.2,
      h p.1 p.2 _ (T.leadingTableau_entry_mem (YoungDiagram.mem_cells _ |>.mp hp))⟩, p.2))
    (fun p hp ↦ mem_toDiagramPair_kohnert_iff.mpr ⟨p.1, YoungDiagram.mem_cells _ |>.mp hp, rfl⟩)
    (fun ⟨i₁, c₁⟩ hp₁ ⟨i₂, c₂⟩ hp₂ heq ↦ ?_) (fun ⟨r, c⟩ hrc ↦ ?_)
  · rcases Prod.mk.inj heq with ⟨hr, hc⟩; subst hc
    have h₁ := YoungDiagram.mem_cells _ |>.mp hp₁; have h₂ := YoungDiagram.mem_cells _ |>.mp hp₂
    have hent : T.leadingTableau.entry i₁ c₁ = T.leadingTableau.entry i₂ c₁ := congrArg Fin.val hr
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd hent (T.leadingTableau.col_strict hlt h₂).ne'
    · rfl
    · exact absurd hent (T.leadingTableau.col_strict hgt h₁).ne
  · rcases mem_toDiagramPair_kohnert_iff.mp hrc with ⟨i, hic, hi⟩
    exact ⟨(i, c), YoungDiagram.mem_cells _ |>.mpr hic, Prod.ext (Fin.ext hi) rfl⟩

/-- `toDiagramPair n` preserves row weight: `(toDiagramPair n T).weight = T.compWeight n`. -/
theorem weight_toDiagramPair (n : ℕ) (T : ReverseSetValuedTableau) :
    (toDiagramPair n T).weight = T.compWeight n := by
  ext r
  rw [DiagramPair.weight_def, ← DiagramPair.cells_def, diagramRowWeight_apply,
    T.compWeight_apply, T.weight_def]
  symm
  refine Finset.card_bij (fun p _ ↦ (r, p.2)) (fun p hp ↦ ?_)
    (fun ⟨i₁, c₁⟩ hp₁ ⟨i₂, c₂⟩ hp₂ heq ↦ ?_) (fun ⟨r', c⟩ hrc ↦ ?_)
  · rcases Finset.mem_filter.mp hp with ⟨hp_sh, hp_ent⟩
    exact Finset.mem_filter.mpr
      ⟨mem_toDiagramPair_cells_iff.mpr ⟨p.1, YoungDiagram.mem_cells _ |>.mp hp_sh, hp_ent⟩, rfl⟩
  · have hc : c₁ = c₂ := (Prod.mk.inj heq).2; subst hc
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_sh, hp₁_ent⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_sh, hp₂_ent⟩
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · exact (T.col_strict h12 (YoungDiagram.mem_cells _ |>.mp hp₂_sh) hp₁_ent hp₂_ent).false.elim
    · rfl
    · exact (T.col_strict h21 (YoungDiagram.mem_cells _ |>.mp hp₁_sh) hp₂_ent hp₁_ent).false.elim
  · rcases Finset.mem_filter.mp hrc with ⟨hmem, rfl⟩
    rcases mem_toDiagramPair_cells_iff.mp hmem with ⟨i, hic, hi_ent⟩
    exact ⟨(i, c), Finset.mem_filter.mpr ⟨YoungDiagram.mem_cells _ |>.mpr hic, hi_ent⟩, rfl⟩

/-- When all entries of `T` are `< n`, `toDiagramPair n` preserves excess. -/
theorem excess_toDiagramPair {T : ReverseSetValuedTableau} (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    (toDiagramPair n T).excess = T.excess := by
  have hsum := (toDiagramPair n T).sum_weight
  rw [weight_toDiagramPair, T.sum_compWeight_eq_card_add_excess h,
    card_toDiagramPair_kohnert h] at hsum
  rw [DiagramPair.excess_def]; omega

/-- Embedding `T.leadingTableau.toSetValued` drops all ghost cells of `toDiagramPair n T`. -/
theorem toDiagramPair_leadingTableau_toSetValued (n : ℕ) (T : ReverseSetValuedTableau) :
    toDiagramPair n T.leadingTableau.toSetValued =
      DiagramPair.ofDiagram (toDiagramPair n T).kohnert := by
  refine DiagramPair.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_) (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  · simp only [mem_toDiagramPair_kohnert_iff, ofDiagram_kohnert,
      ReverseSemistandardTableau.toSetValued_shape,
      ReverseSetValuedTableau.leadingTableau_toSetValued,
      ReverseSetValuedTableau.leadingTableau_shape]
  · simp only [mem_toDiagramPair_ghost_iff, ofDiagram_ghost, Finset.notMem_empty, iff_false,
      not_exists, not_and, ReverseSemistandardTableau.toSetValued_shape,
      ReverseSetValuedTableau.leadingTableau_toSetValued]
    intro i hic hx
    rw [T.leadingTableau.toSetValued_entry_of_mem hic, Finset.mem_singleton] at hx
    exact not_not.mpr hx

/-- When all entries of `T` are `< n`, `(toDiagramPair n T).ghost = ∅` iff
`T = T.leadingTableau.toSetValued`. -/
theorem ghost_toDiagramPair_eq_empty_iff {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    (toDiagramPair n T).ghost = ∅ ↔ T = T.leadingTableau.toSetValued := by
  rw [← Finset.card_eq_zero, ← DiagramPair.excess_def, excess_toDiagramPair h,
    T.excess_eq_zero_iff]

/-- The diagram pair of `(keyTableau α).toSetValued` is `keyDiagramPair α`. -/
@[simp] theorem toDiagramPair_keyTableau_toSetValued (α : Fin n → ℕ) :
    toDiagramPair n (keyTableau α).toSetValued = keyDiagramPair α := by
  have hghost : (toDiagramPair n (keyTableau α).toSetValued).ghost = ∅ := by
    have hlead := congrArg DiagramPair.ghost
      (toDiagramPair_leadingTableau_toSetValued n (keyTableau α).toSetValued)
    simpa only [ReverseSetValuedTableau.leadingTableau_toSetValued, ofDiagram_ghost] using hlead
  refine DiagramPair.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_) (hghost.trans rfl)
  rw [mem_toDiagramPair_kohnert_iff, keyDiagramPair_kohnert, mem_skylineDiagram_iff]
  simp only [ReverseSemistandardTableau.toSetValued_shape,
    ReverseSetValuedTableau.leadingTableau_toSetValued]
  rw [← ReverseSemistandardTableau.mem_colSet_iff, colSet_keyTableau, Finset.mem_map]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨r', hc, hrr'⟩ ↦ (Fin.ext hrr' : r' = r) ▸ hc, fun hc ↦ ⟨r, hc, rfl⟩⟩

end Embedding

/-! ### Column Recovery and Injectivity -/

section Recovery

variable {n : ℕ}

/-- Column `c` of `(toDiagramPair n T).kohnert` recovers `T.leadingTableau.colSet c` when all
entries of `T` are `< n`. -/
theorem map_val_diagramColSet_toDiagramPair_kohnert {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) (c : ℕ) :
    (diagramColSet (toDiagramPair n T).kohnert c).map Fin.valEmbedding =
      T.leadingTableau.colSet c := by
  ext x
  simp only [Finset.mem_map, mem_diagramColSet_iff, mem_toDiagramPair_kohnert_iff,
    Fin.valEmbedding_apply, ReverseSemistandardTableau.mem_colSet_iff,
    ReverseSetValuedTableau.leadingTableau_shape]
  constructor
  · rintro ⟨r, ⟨i, hic, hi⟩, rfl⟩; exact ⟨i, hic, hi⟩
  · rintro ⟨i, hic, hx⟩
    exact ⟨⟨T.leadingTableau.entry i c, h i c _ (T.leadingTableau_entry_mem hic)⟩,
      ⟨i, hic, rfl⟩, hx⟩

/-- When all entries of `T` are `< n`, `T.shape.colLen c` equals
`(diagramColSet (toDiagramPair n T).kohnert c).card`. -/
theorem colLen_eq_card_diagramColSet_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) (c : ℕ) :
    T.shape.colLen c = (diagramColSet (toDiagramPair n T).kohnert c).card := by
  rw [← T.leadingTableau_shape, ← T.leadingTableau.card_colSet c,
    ← map_val_diagramColSet_toDiagramPair_kohnert h c, Finset.card_map]

/-- When all entries of `T` are `< n`, `T.leadingTableau.entry i c` is recovered by `descGet` on
column `c` of `(toDiagramPair n T).kohnert`. -/
theorem leadingTableau_entry_eq_descGet_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) (i c : ℕ) :
    T.leadingTableau.entry i c =
      ReverseSemistandardTableau.descGet
        ((diagramColSet (toDiagramPair n T).kohnert c).map Fin.valEmbedding) i := by
  rw [map_val_diagramColSet_toDiagramPair_kohnert h c, T.leadingTableau.entry_eq_descGet_colSet i c]

private lemma card_filter_lt_colSet_eq {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) {i₀ c : ℕ} (hi₀ : (i₀, c) ∈ T.shape)
    {r : Fin n} (hr_mem : r.1 ∈ T.entry i₀ c) (hr_ne : r.1 ≠ T.leadingTableau.entry i₀ c) :
    ((diagramColSet (toDiagramPair n T).kohnert c).filter (r < ·)).card = i₀ + 1 := by
  have hr_lt : r.1 < T.leadingTableau.entry i₀ c :=
    lt_of_le_of_ne (T.le_leadingTableau_entry hr_mem) hr_ne
  rw [← card_filter_lt_map_val, map_val_diagramColSet_toDiagramPair_kohnert h c,
    ReverseSemistandardTableau.colSet_def, Finset.filter_image]
  have hsub_eq : (Finset.range (T.shape.colLen c)).filter
      (fun j ↦ r.1 < T.leadingTableau.entry j c) = Finset.range (i₀ + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    have hi₀_lt : i₀ < T.shape.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hi₀
    refine ⟨fun ⟨hj, hrj⟩ ↦ ?_, fun hj ↦ ⟨lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hi₀_lt,
      lt_of_lt_of_le hr_lt (T.leadingTableau.col_weak (Nat.lt_succ_iff.mp hj) hi₀)⟩⟩
    by_contra hnot; push Not at hnot
    have hj_sh : (j, c) ∈ T.shape := YoungDiagram.mem_iff_lt_colLen.mpr hj
    exact absurd (T.col_strict (Nat.lt_of_succ_le hnot) hj_sh hr_mem
      (T.leadingTableau_entry_mem hj_sh)) (by omega)
  have hinj : Set.InjOn (fun j ↦ T.leadingTableau.entry j c)
      ↑((Finset.range (T.shape.colLen c)).filter
        (fun j ↦ r.1 < T.leadingTableau.entry j c)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (T.leadingTableau.col_strict hlt (YoungDiagram.mem_iff_lt_colLen.mpr h₂)).ne'
    · rfl
    · exact absurd heq (T.leadingTableau.col_strict hgt (YoungDiagram.mem_iff_lt_colLen.mpr h₁)).ne
  rw [T.leadingTableau_shape, Finset.card_image_of_injOn hinj, hsub_eq, Finset.card_range]

/-- Explicit column-by-column recovery formula for `T.entry i c` from `toDiagramPair n T` via the
suffix-count index `((diagramColSet (toDiagramPair n T).kohnert c).filter (r < ·)).card = i + 1`. -/
theorem entry_eq_recover_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) {i c : ℕ} (hic : (i, c) ∈ T.shape) :
    T.entry i c =
      insert (ReverseSemistandardTableau.descGet
          ((diagramColSet (toDiagramPair n T).kohnert c).map Fin.valEmbedding) i)
        (((diagramColSet (toDiagramPair n T).ghost c).filter fun r ↦
          ((diagramColSet (toDiagramPair n T).kohnert c).filter (r < ·)).card = i + 1).map
            Fin.valEmbedding) := by
  rw [← leadingTableau_entry_eq_descGet_toDiagramPair h i c]; ext x
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, mem_diagramColSet_iff,
    mem_toDiagramPair_ghost_iff, Fin.valEmbedding_apply]
  constructor
  · intro hx
    by_cases hx_lead : x = T.leadingTableau.entry i c
    · exact Or.inl hx_lead
    · exact Or.inr ⟨⟨x, h i c x hx⟩, ⟨⟨i, hic, hx, hx_lead⟩,
        card_filter_lt_colSet_eq h hic hx hx_lead⟩, rfl⟩
  · rintro (rfl | ⟨r, ⟨⟨i₀, hi₀, hr_mem, hr_ne⟩, hcard⟩, rfl⟩)
    · exact T.leadingTableau_entry_mem hic
    · have hi_eq : i₀ = i := by have h₀ := card_filter_lt_colSet_eq h hi₀ hr_mem hr_ne; omega
      exact hi_eq ▸ hr_mem

/-- Exact `Finset.max'` recovery formula: each extra entry `r` in column `c` belongs to the lowest
row `i` whose leading entry exceeds `r`. -/
theorem entry_eq_recover_max'_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) {i c : ℕ} (hic : (i, c) ∈ T.shape) :
    T.entry i c =
      insert (ReverseSemistandardTableau.descGet
          ((diagramColSet (toDiagramPair n T).kohnert c).map Fin.valEmbedding) i)
        (((diagramColSet (toDiagramPair n T).ghost c).filter fun r ↦
          ∃ hne : ((Finset.range (diagramColSet (toDiagramPair n T).kohnert c).card).filter
              fun j ↦ r.1 < ReverseSemistandardTableau.descGet
                ((diagramColSet (toDiagramPair n T).kohnert c).map Fin.valEmbedding) j).Nonempty,
            i = ((Finset.range (diagramColSet (toDiagramPair n T).kohnert c).card).filter
              fun j ↦ r.1 < ReverseSemistandardTableau.descGet
                ((diagramColSet (toDiagramPair n T).kohnert c).map Fin.valEmbedding) j).max'
                  hne).map Fin.valEmbedding) := by
  rw [entry_eq_recover_toDiagramPair h hic]; congr 2
  exact Finset.filter_congr fun r _ ↦ (exists_max'_eq_iff_of_eq_range
    (filter_range_lt_descGet_diagramColSet (toDiagramPair n T).kohnert c r)).symm

/-- `toDiagramPair n` is injective on reverse set-valued tableaux whose entries are all `< n`. -/
theorem toDiagramPair_injOn (n : ℕ) :
    Set.InjOn (toDiagramPair n)
      {T : ReverseSetValuedTableau | ∀ i j x, x ∈ T.entry i j → x < n} := by
  intro T₁ h₁ T₂ h₂ hEq
  have hsh : T₁.shape = T₂.shape := YoungDiagram.eq_of_colLen_eq fun c ↦ by
    rw [colLen_eq_card_diagramColSet_toDiagramPair h₁ c,
      colLen_eq_card_diagramColSet_toDiagramPair h₂ c, hEq]
  refine ReverseSetValuedTableau.ext_cells hsh fun p hp ↦ ?_
  have hp₁ : (p.1, p.2) ∈ T₁.shape := YoungDiagram.mem_cells _ |>.mp hp
  rw [entry_eq_recover_toDiagramPair h₁ hp₁, entry_eq_recover_toDiagramPair h₂ (hsh ▸ hp₁), hEq]

end Recovery

/-! ### Image Characterization, Computable Partial Inverse, and Equivalence -/

section Inverse

variable {n : ℕ}

/-- Characterization of diagram pairs `D : DiagramPair n` in the image of `toDiagramPair n` on
tableaux with entries `< n`: weakly decreasing Kohnert column lengths, row-weak `descGet` leading
entries, and strictly larger Kohnert suffix counts above each ghost cell than in the next column. -/
def IsRsvtDiagramPair (D : DiagramPair n) : Prop :=
  (∀ c : ℕ, (diagramColSet D.kohnert (c + 1)).card ≤ (diagramColSet D.kohnert c).card) ∧
  (∀ c i : ℕ, i < (diagramColSet D.kohnert (c + 1)).card →
    ReverseSemistandardTableau.descGet ((diagramColSet D.kohnert (c + 1)).map Fin.valEmbedding) i ≤
      ReverseSemistandardTableau.descGet ((diagramColSet D.kohnert c).map Fin.valEmbedding) i) ∧
  (∀ c : ℕ, ∀ e ∈ diagramColSet D.ghost c,
    ((diagramColSet D.kohnert (c + 1)).filter (e < ·)).card <
      ((diagramColSet D.kohnert c).filter (e < ·)).card)

/-- Defining equivalence for `IsRsvtDiagramPair`. -/
theorem isRsvtDiagramPair_def (D : DiagramPair n) :
    IsRsvtDiagramPair D ↔
      (∀ c : ℕ, (diagramColSet D.kohnert (c + 1)).card ≤ (diagramColSet D.kohnert c).card) ∧
      (∀ c i : ℕ, i < (diagramColSet D.kohnert (c + 1)).card →
        ReverseSemistandardTableau.descGet
            ((diagramColSet D.kohnert (c + 1)).map Fin.valEmbedding) i ≤
          ReverseSemistandardTableau.descGet
            ((diagramColSet D.kohnert c).map Fin.valEmbedding) i) ∧
      (∀ c : ℕ, ∀ e ∈ diagramColSet D.ghost c,
        ((diagramColSet D.kohnert (c + 1)).filter (e < ·)).card <
          ((diagramColSet D.kohnert c).filter (e < ·)).card) := Iff.rfl

private lemma diagramColSet_eq_empty_of_sup_lt {K : Diagram n} {c : ℕ}
    (hc : K.sup Prod.snd < c) : diagramColSet K c = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hr ↦
    absurd (Finset.le_sup (f := Prod.snd) (mem_diagramColSet_iff.mp hr)) (by omega)

/-- Computable decidability of `IsRsvtDiagramPair D`. -/
instance instDecidableIsRsvtDiagramPair (D : DiagramPair n) : Decidable (IsRsvtDiagramPair D) :=
  decidable_of_iff
    ((∀ c < D.kohnert.sup Prod.snd + 1,
        (diagramColSet D.kohnert (c + 1)).card ≤ (diagramColSet D.kohnert c).card) ∧
     (∀ c < D.kohnert.sup Prod.snd + 1,
        ∀ i < (diagramColSet D.kohnert (c + 1)).card,
          ReverseSemistandardTableau.descGet
              ((diagramColSet D.kohnert (c + 1)).map Fin.valEmbedding) i ≤
            ReverseSemistandardTableau.descGet
              ((diagramColSet D.kohnert c).map Fin.valEmbedding) i) ∧
     (∀ (p : Fin n × ℕ) (_ : p ∈ D.ghost),
        ((diagramColSet D.kohnert (p.2 + 1)).filter (p.1 < ·)).card <
          ((diagramColSet D.kohnert p.2).filter (p.1 < ·)).card)) <| by
    rw [isRsvtDiagramPair_def]
    refine and_congr ⟨fun h c ↦ ?_, fun h c _ ↦ h c⟩ <|
      and_congr ⟨fun h c i hi ↦ ?_, fun h c _ i hi ↦ h c i hi⟩
        ⟨fun h c e he ↦ h (e, c) (mem_diagramColSet_iff.mp he),
          fun h p hp ↦ h p.2 p.1 (mem_diagramColSet_iff.mpr hp)⟩
    · by_cases hc : c < D.kohnert.sup Prod.snd + 1
      · exact h c hc
      · rw [diagramColSet_eq_empty_of_sup_lt (by omega), Finset.card_empty]; exact Nat.zero_le _
    · by_cases hc : c < D.kohnert.sup Prod.snd + 1
      · exact h c hc i hi
      · rw [diagramColSet_eq_empty_of_sup_lt (by omega), Finset.card_empty] at hi; omega

private lemma card_colSet_antitone {D : DiagramPair n} (hD : IsRsvtDiagramPair D) :
    Antitone (fun c ↦ (diagramColSet D.kohnert c).card) := antitone_nat_of_succ_le hD.1

/-- The Young diagram recovered from `D` satisfying `IsRsvtDiagramPair D`, with column lengths
`(diagramColSet D.kohnert c).card`. -/
def rsvtShapeOfDiagramPair (D : DiagramPair n) (hD : IsRsvtDiagramPair D) : YoungDiagram where
  cells := (Finset.range (D.kohnert.sup Prod.snd + 1)).biUnion fun j ↦
    Finset.range ((diagramColSet D.kohnert j).card) ×ˢ {j}
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi : i₁ ≤ i₂, hj : j₁ ≤ j₂⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton] at hcell ⊢
    rcases hcell with ⟨j', hj', hi₂, rfl⟩
    exact ⟨j₁, hj.trans_lt hj',
      lt_of_le_of_lt hi (hi₂.trans_le (card_colSet_antitone hD hj)), rfl⟩

@[simp] theorem mem_rsvtShapeOfDiagramPair_iff {D : DiagramPair n} {hD : IsRsvtDiagramPair D}
    {i c : ℕ} :
    (i, c) ∈ rsvtShapeOfDiagramPair D hD ↔ i < (diagramColSet D.kohnert c).card := by
  rw [← YoungDiagram.mem_cells]; dsimp only [rsvtShapeOfDiagramPair]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, hi, heq⟩ ↦ heq ▸ hi, fun hi ↦ ?_⟩
  rcases Finset.card_pos.mp (Nat.zero_lt_of_lt hi) with ⟨r, hr⟩
  have hc_le := Finset.le_sup (f := Prod.snd) (mem_diagramColSet_iff.mp hr)
  exact ⟨c, Nat.lt_succ_of_le hc_le, hi, rfl⟩

@[simp] theorem colLen_rsvtShapeOfDiagramPair (D : DiagramPair n) (hD : IsRsvtDiagramPair D)
    (c : ℕ) : (rsvtShapeOfDiagramPair D hD).colLen c = (diagramColSet D.kohnert c).card := by
  have hiff : ∀ i, i < (rsvtShapeOfDiagramPair D hD).colLen c ↔
      i < (diagramColSet D.kohnert c).card := fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_rsvtShapeOfDiagramPair_iff]
  have h₁ := hiff ((rsvtShapeOfDiagramPair D hD).colLen c)
  have h₂ := hiff ((diagramColSet D.kohnert c).card); omega

private lemma descGet_antitone_cols {D : DiagramPair n} (hD : IsRsvtDiagramPair D)
    {c₁ c₂ i : ℕ} (hc : c₁ ≤ c₂) (hi : i < (diagramColSet D.kohnert c₂).card) :
    ReverseSemistandardTableau.descGet ((diagramColSet D.kohnert c₂).map Fin.valEmbedding) i ≤
      ReverseSemistandardTableau.descGet ((diagramColSet D.kohnert c₁).map Fin.valEmbedding) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc; clear hc
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (hD.2.1 (c₁ + d) i hi).trans (ih (lt_of_lt_of_le hi (hD.1 (c₁ + d))))

private lemma recoveredEntry_le_descGet {D : DiagramPair n} {i c b : ℕ}
    (hi : i < (diagramColSet D.kohnert c).card)
    (hb : b ∈ insert (ReverseSemistandardTableau.descGet
        ((diagramColSet D.kohnert c).map Fin.valEmbedding) i)
      (((diagramColSet D.ghost c).filter fun r ↦
        ((diagramColSet D.kohnert c).filter (r < ·)).card = i + 1).map Fin.valEmbedding)) :
    b ≤ ReverseSemistandardTableau.descGet
      ((diagramColSet D.kohnert c).map Fin.valEmbedding) i := by
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply] at hb
  rcases hb with rfl | ⟨r, ⟨_, hr_card⟩, rfl⟩
  · exact le_rfl
  · exact ((lt_descGet_iff_lt_card_filter (by simpa using hi)).mpr
      (by rw [card_filter_lt_map_val, hr_card]; omega)).le

/-- Recover a `ReverseSetValuedTableau` from a diagram pair `D : DiagramPair n` satisfying
`IsRsvtDiagramPair D`. -/
def rsvtOfDiagramPair (D : DiagramPair n) (hD : IsRsvtDiagramPair D) : ReverseSetValuedTableau where
  shape := rsvtShapeOfDiagramPair D hD
  entry i c :=
    if (i, c) ∈ rsvtShapeOfDiagramPair D hD then
      insert (ReverseSemistandardTableau.descGet
          ((diagramColSet D.kohnert c).map Fin.valEmbedding) i)
        (((diagramColSet D.ghost c).filter fun r ↦
          ((diagramColSet D.kohnert c).filter (r < ·)).card = i + 1).map Fin.valEmbedding)
    else ∅
  nonempty' h := by simp only [h, ite_true, Finset.insert_nonempty]
  row_weak' {i c₁ c₂} hc hcell a ha b hb := by
    have hle1 : c₁ + 1 ≤ c₂ := hc
    have hc₁ := (rsvtShapeOfDiagramPair D hD).up_left_mem le_rfl hc.le hcell
    have hsucc := (rsvtShapeOfDiagramPair D hD).up_left_mem le_rfl hle1 hcell
    have hi_c₂ := mem_rsvtShapeOfDiagramPair_iff.mp hcell
    have hi_succ := mem_rsvtShapeOfDiagramPair_iff.mp hsucc
    simp only [hc₁, ite_true] at ha; simp only [hcell, ite_true] at hb
    refine (recoveredEntry_le_descGet hi_c₂ hb).trans
      ((descGet_antitone_cols hD hle1 hi_c₂).trans ?_)
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply] at ha
    rcases ha with rfl | ⟨e, ⟨he_ghost, he_card⟩, rfl⟩
    · exact hD.2.1 c₁ i hi_succ
    · have hlt := hD.2.2 c₁ e he_ghost
      exact (descGet_le_iff_card_filter_le (by simpa using hi_succ)).mpr
        (by rw [card_filter_lt_map_val]; omega)
  col_strict' {i₁ i₂ c} hi hcell a ha b hb := by
    have hi₁ := (rsvtShapeOfDiagramPair D hD).up_left_mem hi.le le_rfl hcell
    have hsucc := (rsvtShapeOfDiagramPair D hD).up_left_mem (Nat.succ_le_of_lt hi) le_rfl hcell
    have hi₂_c := mem_rsvtShapeOfDiagramPair_iff.mp hcell
    have hsucc_c := mem_rsvtShapeOfDiagramPair_iff.mp hsucc
    simp only [hi₁, ite_true] at ha; simp only [hcell, ite_true] at hb
    have hle_succ : i₁ + 1 ≤ i₂ := hi
    have hmid_le : ReverseSemistandardTableau.descGet
        ((diagramColSet D.kohnert c).map Fin.valEmbedding) i₂ ≤
        ReverseSemistandardTableau.descGet
          ((diagramColSet D.kohnert c).map Fin.valEmbedding) (i₁ + 1) :=
      hle_succ.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (ReverseSemistandardTableau.descGet_strictAnti hlt (by simpa using hi₂_c)).le
    refine lt_of_le_of_lt ((recoveredEntry_le_descGet hi₂_c hb).trans hmid_le) ?_
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply] at ha
    rcases ha with rfl | ⟨e, ⟨he_ghost, he_card⟩, rfl⟩
    · exact ReverseSemistandardTableau.descGet_strictAnti (Nat.lt_succ_self i₁)
        (by simpa using hsucc_c)
    · have hlt_card : i₁ + 1 < ((diagramColSet D.kohnert c).map Fin.valEmbedding).card := by
        simpa using hsucc_c
      have hle_e := (descGet_le_iff_card_filter_le hlt_card).mpr
        (by rw [card_filter_lt_map_val, he_card])
      rcases Finset.mem_map.mp (descGet_mem (i₁ + 1) _ hlt_card) with ⟨r, hrK, hr_eq⟩
      have hne_val : r.1 ≠ e.1 := fun hval ↦ Finset.disjoint_left.mp D.disjoint
        (mem_diagramColSet_iff.mp hrK) ((Fin.ext hval : r = e) ▸ mem_diagramColSet_iff.mp he_ghost)
      exact lt_of_le_of_ne hle_e (hr_eq ▸ hne_val)
  zeros' hnot := ite_eq_right hnot

@[simp] theorem rsvtOfDiagramPair_shape (D : DiagramPair n) (hD : IsRsvtDiagramPair D) :
    (rsvtOfDiagramPair D hD).shape = rsvtShapeOfDiagramPair D hD := rfl

theorem rsvtOfDiagramPair_entry_of_mem {D : DiagramPair n} (hD : IsRsvtDiagramPair D)
    {i c : ℕ} (hic : (i, c) ∈ (rsvtOfDiagramPair D hD).shape) :
    (rsvtOfDiagramPair D hD).entry i c =
      insert (ReverseSemistandardTableau.descGet
          ((diagramColSet D.kohnert c).map Fin.valEmbedding) i)
        (((diagramColSet D.ghost c).filter fun r ↦
          ((diagramColSet D.kohnert c).filter (r < ·)).card = i + 1).map Fin.valEmbedding) :=
  ite_eq_left hic

/-- Leading entry of `rsvtOfDiagramPair D hD` at any `(i, c)` inside its shape. -/
theorem leadingTableau_entry_rsvtOfDiagramPair {D : DiagramPair n} (hD : IsRsvtDiagramPair D)
    {i c : ℕ} (hic : (i, c) ∈ (rsvtOfDiagramPair D hD).shape) :
    (rsvtOfDiagramPair D hD).leadingTableau.entry i c =
      ReverseSemistandardTableau.descGet ((diagramColSet D.kohnert c).map Fin.valEmbedding) i := by
  have hi : i < (diagramColSet D.kohnert c).card :=
    (mem_rsvtShapeOfDiagramPair_iff (hD := hD)).mp hic
  rw [(rsvtOfDiagramPair D hD).leadingTableau_entry_of_mem hic]
  refine le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦ ?_) (Finset.le_max' _ _ ?_)
  · rw [rsvtOfDiagramPair_entry_of_mem hD hic] at hx; exact recoveredEntry_le_descGet hi hx
  · rw [rsvtOfDiagramPair_entry_of_mem hD hic]; exact Finset.mem_insert_self _ _

/-- Computable partial inverse recovering `some T` when `IsRsvtDiagramPair D` holds and `none`
otherwise. -/
def rsvtOfDiagramPairOpt (D : DiagramPair n) : Option ReverseSetValuedTableau :=
  if h : IsRsvtDiagramPair D then some (rsvtOfDiagramPair D h) else none

@[simp] theorem isSome_rsvtOfDiagramPairOpt_iff {D : DiagramPair n} :
    (rsvtOfDiagramPairOpt D).isSome ↔ IsRsvtDiagramPair D := by
  rw [rsvtOfDiagramPairOpt]; split_ifs with h <;> simp [h]

theorem rsvtOfDiagramPairOpt_eq_some_iff {D : DiagramPair n} {T : ReverseSetValuedTableau} :
    rsvtOfDiagramPairOpt D = some T ↔ ∃ h : IsRsvtDiagramPair D, rsvtOfDiagramPair D h = T := by
  rw [rsvtOfDiagramPairOpt]
  split_ifs with h
  · exact ⟨fun heq ↦ ⟨h, Option.some.inj heq⟩, fun ⟨_, heq⟩ ↦ congrArg some heq⟩
  · simp [h]

theorem rsvtOfDiagramPairOpt_eq_none_iff {D : DiagramPair n} :
    rsvtOfDiagramPairOpt D = none ↔ ¬ IsRsvtDiagramPair D := by
  rw [rsvtOfDiagramPairOpt]; split_ifs with h <;> simp [h]

/-- If all entries of `T` are `< n`, then `toDiagramPair n T` satisfies `IsRsvtDiagramPair`. -/
theorem isRsvtDiagramPair_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) : IsRsvtDiagramPair (toDiagramPair n T) := by
  refine ⟨fun c ↦ ?_, fun c i hi ↦ ?_, fun c e he ↦ ?_⟩
  · rw [← colLen_eq_card_diagramColSet_toDiagramPair h (c + 1),
      ← colLen_eq_card_diagramColSet_toDiagramPair h c]
    exact T.shape.colLen_anti c (c + 1) (Nat.le_succ c)
  · rw [← leadingTableau_entry_eq_descGet_toDiagramPair h i (c + 1),
      ← leadingTableau_entry_eq_descGet_toDiagramPair h i c]
    rw [← colLen_eq_card_diagramColSet_toDiagramPair h (c + 1)] at hi
    exact T.leadingTableau.row_weak (Nat.le_succ c) (YoungDiagram.mem_iff_lt_colLen.mpr hi)
  · rcases mem_toDiagramPair_ghost_iff.mp (mem_diagramColSet_iff.mp he) with ⟨i, _, he_mem, he_ne⟩
    rw [card_filter_lt_colSet_eq h (T.mem_shape_of_mem_entry he_mem) he_mem he_ne,
      ← card_filter_lt_map_val, map_val_diagramColSet_toDiagramPair_kohnert h (c + 1),
      ReverseSemistandardTableau.colSet_def, Finset.filter_image]
    have hsub : (Finset.range (T.shape.colLen (c + 1))).filter
        (fun j ↦ e.1 < T.leadingTableau.entry j (c + 1)) ⊆ Finset.range i := by
      intro j hj; rcases Finset.mem_filter.mp hj with ⟨hj_range, hlt⟩
      rw [Finset.mem_range] at hj_range ⊢; by_contra hnot; push Not at hnot
      have hj_sh : (j, c + 1) ∈ T.shape := YoungDiagram.mem_iff_lt_colLen.mpr hj_range
      have hi_sh : (i, c + 1) ∈ T.shape := T.shape.up_left_mem hnot le_rfl hj_sh
      have hrow := T.row_weak (Nat.lt_add_one c) hi_sh he_mem (T.leadingTableau_entry_mem hi_sh)
      have hcol := T.leadingTableau.col_weak hnot hj_sh; omega
    exact lt_of_le_of_lt (Finset.card_image_le.trans (Finset.card_le_card hsub)) (by simp)

/-- Left inverse on `IsRsvtDiagramPair`: `rsvtOfDiagramPair (toDiagramPair n T) hD = T` whenever
all entries of `T` are `< n`. -/
theorem rsvtOfDiagramPair_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) (hD : IsRsvtDiagramPair (toDiagramPair n T)) :
    rsvtOfDiagramPair (toDiagramPair n T) hD = T := by
  have hsh : (rsvtOfDiagramPair (toDiagramPair n T) hD).shape = T.shape :=
    YoungDiagram.eq_of_colLen_eq fun c ↦ by
      rw [rsvtOfDiagramPair_shape, colLen_rsvtShapeOfDiagramPair,
        colLen_eq_card_diagramColSet_toDiagramPair h c]
  refine ReverseSetValuedTableau.ext_cells hsh fun p hp ↦ ?_
  have hp_rsvt : (p.1, p.2) ∈ (rsvtOfDiagramPair (toDiagramPair n T) hD).shape :=
    YoungDiagram.mem_cells _ |>.mp hp
  rw [rsvtOfDiagramPair_entry_of_mem hD hp_rsvt, entry_eq_recover_toDiagramPair h (hsh ▸ hp_rsvt)]

/-- Round-trip left-inverse identity: `rsvtOfDiagramPairOpt (toDiagramPair n T) = some T` whenever
all entries of `T` are `< n`. -/
theorem rsvtOfDiagramPairOpt_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    rsvtOfDiagramPairOpt (toDiagramPair n T) = some T :=
  rsvtOfDiagramPairOpt_eq_some_iff.mpr
    ⟨isRsvtDiagramPair_toDiagramPair h, rsvtOfDiagramPair_toDiagramPair h _⟩

/-- Every entry in `rsvtOfDiagramPair D hD` is strictly less than `n`. -/
theorem entry_lt_of_rsvtOfDiagramPair {D : DiagramPair n} (hD : IsRsvtDiagramPair D)
    {i c x : ℕ} (hx : x ∈ (rsvtOfDiagramPair D hD).entry i c) : x < n := by
  have hic := (rsvtOfDiagramPair D hD).mem_shape_of_mem_entry hx
  rw [rsvtOfDiagramPair_entry_of_mem hD hic] at hx
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply] at hx
  rcases hx with rfl | ⟨r, _, rfl⟩
  · have hi_lt : i < ((diagramColSet D.kohnert c).map Fin.valEmbedding).card := by
      rw [Finset.card_map]; exact (mem_rsvtShapeOfDiagramPair_iff (hD := hD)).mp hic
    rcases Finset.mem_map.mp (descGet_mem i _ hi_lt) with ⟨r, _, hr⟩; exact hr ▸ r.2
  · exact r.2

/-- Right inverse on `IsRsvtDiagramPair`: `toDiagramPair n (rsvtOfDiagramPair D hD) = D`. -/
theorem toDiagramPair_rsvtOfDiagramPair {D : DiagramPair n} (hD : IsRsvtDiagramPair D) :
    toDiagramPair n (rsvtOfDiagramPair D hD) = D := by
  refine DiagramPair.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_) (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  · rw [mem_toDiagramPair_kohnert_iff]; constructor
    · rintro ⟨i, hic, hr⟩
      rw [leadingTableau_entry_rsvtOfDiagramPair hD hic] at hr
      have hi_lt : i < ((diagramColSet D.kohnert c).map Fin.valEmbedding).card := by
        rw [Finset.card_map]; exact (mem_rsvtShapeOfDiagramPair_iff (hD := hD)).mp hic
      rcases Finset.mem_map.mp (hr ▸ descGet_mem i _ hi_lt) with ⟨r', hr', hval⟩
      exact mem_diagramColSet_iff.mp ((Fin.ext hval : r' = r) ▸ hr')
    · intro hrK
      have hmem_L : r.1 ∈ (diagramColSet D.kohnert c).map Fin.valEmbedding :=
        Finset.mem_map.mpr ⟨r, mem_diagramColSet_iff.mpr hrK, rfl⟩
      rw [← image_descGet_range ((diagramColSet D.kohnert c).map Fin.valEmbedding)] at hmem_L
      rcases Finset.mem_image.mp hmem_L with ⟨i, hi, hr⟩
      have hic : (i, c) ∈ (rsvtOfDiagramPair D hD).shape := by
        rw [rsvtOfDiagramPair_shape, mem_rsvtShapeOfDiagramPair_iff]
        rw [Finset.mem_range, Finset.card_map] at hi; exact hi
      exact ⟨i, hic, (leadingTableau_entry_rsvtOfDiagramPair hD hic).trans hr⟩
  · rw [mem_toDiagramPair_ghost_iff]; constructor
    · rintro ⟨i, hic, hr_mem, hr_ne⟩
      rw [leadingTableau_entry_rsvtOfDiagramPair hD hic] at hr_ne
      rw [rsvtOfDiagramPair_entry_of_mem hD hic] at hr_mem
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
        Fin.valEmbedding_apply] at hr_mem
      rcases hr_mem with hlead | ⟨r', ⟨hr'_ghost, _⟩, hval⟩
      · exact absurd hlead hr_ne
      · exact mem_diagramColSet_iff.mp ((Fin.ext hval : r' = r) ▸ hr'_ghost)
    · intro hrG
      have hpos : 0 < ((diagramColSet D.kohnert c).filter (r < ·)).card :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (hD.2.2 c r (mem_diagramColSet_iff.mpr hrG))
      let i := ((diagramColSet D.kohnert c).filter (r < ·)).card - 1
      have hi_lt : i < (diagramColSet D.kohnert c).card :=
        lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (Finset.card_filter_le _ _)
      have hic : (i, c) ∈ (rsvtOfDiagramPair D hD).shape :=
        (mem_rsvtShapeOfDiagramPair_iff (hD := hD)).mpr hi_lt
      refine ⟨i, hic, ?_, ?_⟩
      · rw [rsvtOfDiagramPair_entry_of_mem hD hic]
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply]
        exact Or.inr ⟨r, ⟨mem_diagramColSet_iff.mpr hrG, by omega⟩, rfl⟩
      · rw [leadingTableau_entry_rsvtOfDiagramPair hD hic]
        exact ((lt_descGet_iff_lt_card_filter (by rw [Finset.card_map]; exact hi_lt)).mpr
          (by rw [card_filter_lt_map_val]; omega)).ne

/-- If `rsvtOfDiagramPairOpt D = some T`, then all entries of `T` are `< n` and
`toDiagramPair n T = D`. -/
theorem toDiagramPair_eq_of_rsvtOfDiagramPairOpt_eq_some {D : DiagramPair n}
    {T : ReverseSetValuedTableau} (h : rsvtOfDiagramPairOpt D = some T) :
    (∀ i j x, x ∈ T.entry i j → x < n) ∧ toDiagramPair n T = D :=
  let ⟨hD, hT⟩ := rsvtOfDiagramPairOpt_eq_some_iff.mp h
  hT ▸ ⟨fun _ _ _ hx ↦ entry_lt_of_rsvtOfDiagramPair hD hx, toDiagramPair_rsvtOfDiagramPair hD⟩

/-- `IsRsvtDiagramPair D` characterizes the exact image of `toDiagramPair n` on reverse
set-valued tableaux with entries `< n`. -/
theorem mem_range_toDiagramPair_iff {D : DiagramPair n} :
    (∃ T : ReverseSetValuedTableau,
      (∀ i j x, x ∈ T.entry i j → x < n) ∧ toDiagramPair n T = D) ↔ IsRsvtDiagramPair D :=
  ⟨fun ⟨_, hT, hEq⟩ ↦ hEq ▸ isRsvtDiagramPair_toDiagramPair hT,
    fun hD ↦ ⟨rsvtOfDiagramPair D hD, fun _ _ _ hx ↦ entry_lt_of_rsvtOfDiagramPair hD hx,
      toDiagramPair_rsvtOfDiagramPair hD⟩⟩

/-- Bundled equivalence between reverse set-valued tableaux with entries `< n` and diagram pairs
satisfying `IsRsvtDiagramPair`. -/
def rsvtEquivDiagramPair (n : ℕ) :
    {T : ReverseSetValuedTableau // ∀ i j x, x ∈ T.entry i j → x < n} ≃
      {D : DiagramPair n // IsRsvtDiagramPair D} where
  toFun T := ⟨toDiagramPair n T.1, isRsvtDiagramPair_toDiagramPair T.2⟩
  invFun D := ⟨rsvtOfDiagramPair D.1 D.2, fun _ _ _ hx ↦ entry_lt_of_rsvtOfDiagramPair D.2 hx⟩
  left_inv T :=
    Subtype.ext (rsvtOfDiagramPair_toDiagramPair T.2 (isRsvtDiagramPair_toDiagramPair T.2))
  right_inv D := Subtype.ext (toDiagramPair_rsvtOfDiagramPair D.2)

@[simp] theorem rsvtEquivDiagramPair_apply
    (T : {T : ReverseSetValuedTableau // ∀ i j x, x ∈ T.entry i j → x < n}) :
    (rsvtEquivDiagramPair n T).1 = toDiagramPair n T.1 := rfl

@[simp] theorem rsvtEquivDiagramPair_symm_apply
    (D : {D : DiagramPair n // IsRsvtDiagramPair D}) :
    ((rsvtEquivDiagramPair n).symm D).1 = rsvtOfDiagramPair D.1 D.2 := rfl

/-- Every key diagram pair `keyDiagramPair α` satisfies `IsRsvtDiagramPair`. -/
theorem isRsvtDiagramPair_keyDiagramPair (α : Fin n → ℕ) :
    IsRsvtDiagramPair (keyDiagramPair α) := by
  rw [← toDiagramPair_keyTableau_toSetValued]
  exact isRsvtDiagramPair_toDiagramPair fun _ _ _ hx ↦ entry_lt_of_leftKey_le
    (mem_rsvtOfComp_iff.mp (toSetValued_mem_rsvtOfComp_iff.mpr (keyTableau_mem_rssytOfComp α))) hx

/-- Characterization of `IsRsvtDiagramPair` on a ghost-free diagram pair
`DiagramPair.ofDiagram K`. -/
theorem isRsvtDiagramPair_ofDiagram_iff {K : Diagram n} :
    IsRsvtDiagramPair (DiagramPair.ofDiagram K) ↔
      (∀ c : ℕ, (diagramColSet K (c + 1)).card ≤ (diagramColSet K c).card) ∧
      (∀ c i : ℕ, i < (diagramColSet K (c + 1)).card →
        ReverseSemistandardTableau.descGet ((diagramColSet K (c + 1)).map Fin.valEmbedding) i ≤
          ReverseSemistandardTableau.descGet ((diagramColSet K c).map Fin.valEmbedding) i) := by
  rw [isRsvtDiagramPair_def, ofDiagram_kohnert, ofDiagram_ghost]; simp [diagramColSet_def]

end Inverse

/-! ### Compatibility with `rssytOfComp`, `rsvtOfComp`, and Column-0 Peeling -/

section CompositionAndPeeling

variable {n : ℕ}

/-- `toDiagramPair n` is injective on `rsvtOfComp α`. -/
theorem injOn_toDiagramPair_rsvtOfComp (α : Fin n → ℕ) :
    Set.InjOn (toDiagramPair n) (rsvtOfComp α : Set ReverseSetValuedTableau) :=
  fun _ h₁ _ h₂ hEq ↦ toDiagramPair_injOn n
    (fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp h₁) hx)
    (fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp h₂) hx) hEq

/-- The diagram-pair image of `rsvtOfComp α` has the same cardinality as `rsvtOfComp α`. -/
theorem card_image_toDiagramPair_rsvtOfComp (α : Fin n → ℕ) :
    ((rsvtOfComp α).image (toDiagramPair n)).card = (rsvtOfComp α).card :=
  Finset.card_image_of_injOn (injOn_toDiagramPair_rsvtOfComp α)

/-- For every `(L, E) ∈ (rsvtOfComp α).image (toDiagramPair n)`, the ghost-free projection `(L, ∅)`
lies in the diagram-pair image of `rssytOfComp α`. -/
theorem ofDiagram_kohnert_mem_image_rssytOfComp {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ (rsvtOfComp α).image (toDiagramPair n)) :
    DiagramPair.ofDiagram D.kohnert ∈
      (rssytOfComp α).image (fun S ↦ toDiagramPair n S.toSetValued) := by
  rcases Finset.mem_image.mp hD with ⟨T, hT, rfl⟩
  exact Finset.mem_image.mpr ⟨T.leadingTableau, leadingTableau_mem_rssytOfComp hT,
    toDiagramPair_leadingTableau_toSetValued n T⟩

/-- The ghost-free pairs in `(rsvtOfComp α).image (toDiagramPair n)` coincide with the diagram-pair
image of `rssytOfComp α`. -/
theorem filter_ghost_empty_image_rsvtOfComp (α : Fin n → ℕ) :
    ((rsvtOfComp α).image (toDiagramPair n)).filter (fun D ↦ D.ghost = ∅) =
      (rssytOfComp α).image (fun S ↦ toDiagramPair n S.toSetValued) := by
  ext D; simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hghost⟩
    refine ⟨T.leadingTableau, leadingTableau_mem_rssytOfComp hT, ?_⟩
    rw [(ghost_toDiagramPair_eq_empty_iff
      fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hT) hx).mp hghost,
      ReverseSetValuedTableau.leadingTableau_toSetValued]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨⟨S.toSetValued, toSetValued_mem_rsvtOfComp_iff.mpr hS, rfl⟩, ?_⟩
    rw [ghost_toDiagramPair_eq_empty_iff (fun _ _ _ hx ↦ entry_lt_of_leftKey_le
      (mem_rsvtOfComp_iff.mp (toSetValued_mem_rsvtOfComp_iff.mpr hS)) hx),
      ReverseSetValuedTableau.leadingTableau_toSetValued]

/-- `lascouxPolynomial R β α` is the `(β ^ D.excess) * compMonomial R D.weight` sum over
`(rsvtOfComp α).image (toDiagramPair n)`. -/
theorem lascouxPolynomial_eq_sum_image_toDiagramPair (R : Type*) [CommSemiring R] (β : R)
    (α : Fin n → ℕ) :
    lascouxPolynomial R β α =
      ∑ D ∈ (rsvtOfComp α).image (toDiagramPair n),
        MvPolynomial.C (β ^ D.excess) * compMonomial R D.weight := by
  rw [lascouxPolynomial_def, Finset.sum_image (injOn_toDiagramPair_rsvtOfComp α)]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [excess_toDiagramPair (fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hT) hx),
    weight_toDiagramPair]

/-- Column-`0` peeling commutes with `toDiagramPair n`:
`(toDiagramPair n T).shiftLeft = toDiagramPair n T.shiftLeft`. -/
@[simp] theorem shiftLeft_toDiagramPair (n : ℕ) (T : ReverseSetValuedTableau) :
    (toDiagramPair n T).shiftLeft = toDiagramPair n T.shiftLeft := by
  refine DiagramPair.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_) (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  · simp only [shiftLeft_kohnert, mem_shiftDiagramLeft_iff, mem_toDiagramPair_kohnert_iff,
      T.shiftLeft_shape, YoungDiagram.mem_shiftLeft_iff, T.leadingTableau_shiftLeft,
      ReverseSemistandardTableau.shiftLeft_entry]
  · simp only [shiftLeft_ghost, mem_shiftDiagramLeft_iff, mem_toDiagramPair_ghost_iff,
      T.shiftLeft_shape, YoungDiagram.mem_shiftLeft_iff, T.leadingTableau_shiftLeft,
      ReverseSemistandardTableau.shiftLeft_entry, T.shiftLeft_entry]

/-- Column-`0` Kohnert row indices of `toDiagramPair n T`. -/
theorem mem_colZeroKohnert_toDiagramPair_iff (n : ℕ) (T : ReverseSetValuedTableau) (r : Fin n) :
    r ∈ (toDiagramPair n T).colZeroKohnert ↔
      ∃ i : ℕ, (i, 0) ∈ T.shape ∧ T.leadingTableau.entry i 0 = r.1 := by
  rw [mem_colZeroKohnert_iff, mem_toDiagramPair_kohnert_iff]

/-- Column-`0` ghost row indices of `toDiagramPair n T`. -/
theorem mem_colZeroGhost_toDiagramPair_iff (n : ℕ) (T : ReverseSetValuedTableau) (r : Fin n) :
    r ∈ (toDiagramPair n T).colZeroGhost ↔
      ∃ i : ℕ, (i, 0) ∈ T.shape ∧ r.1 ∈ T.entry i 0 ∧ r.1 ≠ T.leadingTableau.entry i 0 := by
  rw [mem_colZeroGhost_iff, mem_toDiagramPair_ghost_iff]

/-- When all entries of `T` are `< n`, `(toDiagramPair n T).colZeroKohnert` maps onto
`T.leadingTableau.colSet 0`. -/
theorem map_val_colZeroKohnert_toDiagramPair {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) :
    (toDiagramPair n T).colZeroKohnert.map Fin.valEmbedding = T.leadingTableau.colSet 0 :=
  map_val_diagramColSet_toDiagramPair_kohnert h 0

/-- Column-`0` ghost suffix-count inequality: for every `e ∈ (toDiagramPair n T).colZeroGhost`,
strictly more Kohnert cells lie strictly above `e` in column `0` than in column `0` of
`(toDiagramPair n T).shiftLeft` (when all entries of `T` are `< n`). -/
theorem card_filter_lt_colZeroKohnert_gt {T : ReverseSetValuedTableau}
    (h : ∀ i j x, x ∈ T.entry i j → x < n) {e : Fin n}
    (he : e ∈ (toDiagramPair n T).colZeroGhost) :
    ((toDiagramPair n T).shiftLeft.colZeroKohnert.filter (e < ·)).card <
      ((toDiagramPair n T).colZeroKohnert.filter (e < ·)).card := by
  have hR := (isRsvtDiagramPair_toDiagramPair h).2.2 0 e
    ((DiagramPair.colZeroGhost_def _).symm ▸ he)
  simpa only [DiagramPair.colZeroKohnert_def, shiftLeft_kohnert, diagramColSet_shiftDiagramLeft]
    using hR

/-- `IsRsvtDiagramPair` is preserved by `DiagramPair.shiftLeft`. -/
theorem isRsvtDiagramPair_shiftLeft {D : DiagramPair n} (hD : IsRsvtDiagramPair D) :
    IsRsvtDiagramPair D.shiftLeft :=
  ⟨fun c ↦ by simpa only [shiftLeft_kohnert, diagramColSet_shiftDiagramLeft] using hD.1 (c + 1),
   fun c i hi ↦ by
     simp only [shiftLeft_kohnert, diagramColSet_shiftDiagramLeft] at hi ⊢
     exact hD.2.1 (c + 1) i hi,
   fun c e he ↦ by
     simp only [shiftLeft_ghost, shiftLeft_kohnert, diagramColSet_shiftDiagramLeft] at he ⊢
     exact hD.2.2 (c + 1) e he⟩

/-- Column-`0` peeling characterization of `IsRsvtDiagramPair` on `DiagramPair.consColZero`. -/
theorem isRsvtDiagramPair_consColZero_iff {K₁ G₁ : Finset (Fin n)} (hdisj : Disjoint K₁ G₁)
    (d : DiagramPair n) :
    IsRsvtDiagramPair (DiagramPair.consColZero K₁ G₁ hdisj d) ↔
      IsRsvtDiagramPair d ∧ d.colZeroKohnert.card ≤ K₁.card ∧
      (∀ i < d.colZeroKohnert.card,
        ReverseSemistandardTableau.descGet (d.colZeroKohnert.map Fin.valEmbedding) i ≤
          ReverseSemistandardTableau.descGet (K₁.map Fin.valEmbedding) i) ∧
      (∀ e ∈ G₁, (d.colZeroKohnert.filter (e < ·)).card < (K₁.filter (e < ·)).card) := by
  rw [isRsvtDiagramPair_def, isRsvtDiagramPair_def, DiagramPair.colZeroKohnert_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun c ↦ by simpa using h1 (c + 1),
      fun c i hi ↦ by simpa using h2 (c + 1) i (by simpa using hi),
      fun c e he ↦ by simpa using h3 (c + 1) e (by simpa using he)⟩,
      by simpa using h1 0, fun i hi ↦ by simpa using h2 0 i (by simpa using hi),
      fun e he ↦ by simpa using h3 0 e (by simpa using he)⟩
  · rintro ⟨⟨hd1, hd2, hd3⟩, hlen0, hrow0, hghost0⟩
    refine ⟨fun c ↦ ?_, fun c i hi ↦ ?_, fun c e he ↦ ?_⟩
    · cases c with | zero => simpa using hlen0 | succ c => simpa using hd1 c
    · cases c with
      | zero => simpa using hrow0 i (by simpa using hi)
      | succ c => simpa using hd2 c i (by simpa using hi)
    · cases c with
      | zero => simpa using hghost0 e (by simpa using he)
      | succ c => simpa using hd3 c e (by simpa using he)

end CompositionAndPeeling

/-! ### Concrete Benchmark Witnesses -/

section Witnesses

private lemma mem_ofRowLens_pair {a b : ℕ} (hab : [a, b].SortedGE) {i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofRowLens [a, b] hab ↔ (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < b) := by
  rw [YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi : i < 2) with hi0 | rfl
    · exact Or.inl ⟨by omega, by simpa [Nat.lt_one_iff.mp hi0] using hj⟩
    · exact Or.inr ⟨rfl, by simpa using hj⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩) <;> exact ⟨by simp, hj⟩

/-- Concrete witness RSVT `T` of shape `(2, 1)` for `α = ![0, 2, 1]` with `T(0, 0) = {2}`,
`T(0, 1) = {0, 1}`, and `T(1, 0) = {0, 1}`. -/
def witnessRsvtZeroTwoOne : ReverseSetValuedTableau where
  shape := YoungDiagram.ofRowLens [2, 1] (by decide)
  entry i j := if (i, j) ∈ YoungDiagram.ofRowLens [2, 1] (by decide) then
    match i, j with | 0, 0 => {2} | 0, 1 => {0, 1} | 1, 0 => {0, 1} | _, _ => ∅ else ∅
  nonempty' {i j} h := by
    rw [ite_eq_left h]
    rcases (mem_ofRowLens_pair _).mp h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · rcases j with _ | _ | j <;> simp_all
    · rcases j with _ | j <;> simp_all
  row_weak' {i j₁ j₂} hj hcell a ha b hb := by
    rw [ite_eq_left ((YoungDiagram.ofRowLens [2, 1] _).up_left_mem le_rfl hj.le hcell)] at ha
    rw [ite_eq_left hcell] at hb
    rcases (mem_ofRowLens_pair _).mp hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have : j₁ = 0 := by omega
      have : j₂ = 1 := by omega
      subst j₁ j₂; simp only [Finset.mem_singleton, Finset.mem_insert] at ha hb; omega
    · omega
  col_strict' {i₁ i₂ j} hi hcell a ha c hc := by
    rw [ite_eq_left ((YoungDiagram.ofRowLens [2, 1] _).up_left_mem hi.le le_rfl hcell)] at ha
    rw [ite_eq_left hcell] at hc
    rcases (mem_ofRowLens_pair _).mp hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · omega
    · have : i₁ = 0 := by omega
      have : j = 0 := by omega
      subst i₁ j; simp only [Finset.mem_singleton, Finset.mem_insert] at ha hc; omega
  zeros' hnot := ite_eq_right hnot

private lemma leadingTableau_witnessRsvtZeroTwoOne :
    witnessRsvtZeroTwoOne.leadingTableau = keyTableau (![0, 2, 1] : Fin 3 → ℕ) := by
  have hcol : ∀ j, witnessRsvtZeroTwoOne.leadingTableau.colSet j =
      (keyTableau (![0, 2, 1] : Fin 3 → ℕ)).colSet j := fun j ↦ by
    rw [colSet_keyTableau]
    ext x
    rw [ReverseSemistandardTableau.mem_colSet_iff, ReverseSetValuedTableau.leadingTableau_shape]
    have hsh : ∀ i, (i, j) ∈ witnessRsvtZeroTwoOne.shape ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j < 1) :=
      fun i ↦ mem_ofRowLens_pair (by decide)
    rcases j with _ | _ | j
    · have h00 : witnessRsvtZeroTwoOne.leadingTableau.entry 0 0 = 2 := by decide
      have h10 : witnessRsvtZeroTwoOne.leadingTableau.entry 1 0 = 1 := by decide
      have hrhs : (Finset.univ.filter fun r : Fin 3 ↦ 0 < (![0, 2, 1] : Fin 3 → ℕ) r).map
          Fin.valEmbedding = {1, 2} := by decide
      rw [hrhs]
      simp only [hsh, Nat.zero_lt_two, Nat.zero_lt_one, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨by rintro ⟨i, rfl | rfl, rfl⟩ <;> [exact Or.inr h00; exact Or.inl h10],
        by rintro (rfl | rfl) <;> [exact ⟨1, Or.inr rfl, h10⟩; exact ⟨0, Or.inl rfl, h00⟩]⟩
    · have h01 : witnessRsvtZeroTwoOne.leadingTableau.entry 0 1 = 1 := by decide
      have hrhs : (Finset.univ.filter fun r : Fin 3 ↦ 1 < (![0, 2, 1] : Fin 3 → ℕ) r).map
          Fin.valEmbedding = {1} := by decide
      simp only [Nat.zero_add] at hsh ⊢
      rw [hrhs]
      simp only [hsh, Nat.one_lt_two, lt_irrefl, and_false, or_false, and_true,
        Finset.mem_singleton]
      exact ⟨by rintro ⟨_, rfl, rfl⟩; exact h01, fun hx ↦ ⟨0, rfl, h01.trans hx.symm⟩⟩
    · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      refine ⟨by rintro ⟨i, hi, _⟩; rcases (hsh i).mp hi with ⟨_, hj⟩ | ⟨_, hj⟩ <;> omega, ?_⟩
      rintro ⟨r, hr, _⟩; fin_cases r <;> simp at hr
  refine ReverseSemistandardTableau.eq_of_shape_eq_of_colSet_eq
    (YoungDiagram.eq_of_colLen_eq fun j ↦ ?_) hcol
  rw [← ReverseSemistandardTableau.card_colSet, hcol j, ReverseSemistandardTableau.card_colSet]

/-- `witnessRsvtZeroTwoOne` belongs to `rsvtOfComp ![0, 2, 1]` and projects to
`({(1, 0), (1, 1), (2, 0)}, {(0, 0), (0, 1)})` with round-trip recovery. -/
theorem witnessRsvtZeroTwoOne_mem_rsvtOfComp :
    witnessRsvtZeroTwoOne ∈ rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ) ∧
      toDiagramPair 3 witnessRsvtZeroTwoOne =
        ⟨{((1 : Fin 3), 0), ((1 : Fin 3), 1), ((2 : Fin 3), 0)},
          {((0 : Fin 3), 0), ((0 : Fin 3), 1)}, by decide⟩ ∧
      rsvtOfDiagramPairOpt (toDiagramPair 3 witnessRsvtZeroTwoOne) =
        some witnessRsvtZeroTwoOne := by
  have hmem : witnessRsvtZeroTwoOne ∈ rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ) := by
    rw [mem_rsvtOfComp_iff, ReverseSetValuedTableau.leftKey_def,
      leadingTableau_witnessRsvtZeroTwoOne, leftKey_keyTableau]
  exact ⟨hmem, by decide, rsvtOfDiagramPairOpt_toDiagramPair fun _ _ _ hx ↦
    entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hmem) hx⟩

/-- Separating witness between $\Delta(\mathrm{RSVT}(0, 2, 1))$ and $\mathrm{KKD}(0, 2, 1)$:
both have cardinality `11`, yet `toDiagramPair 3 witnessRsvtZeroTwoOne` lies in the former and not
in the latter. -/
theorem toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams :
    ((rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).image (toDiagramPair 3)).card = 11 ∧
      toDiagramPair 3 witnessRsvtZeroTwoOne ∈
        (rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).image (toDiagramPair 3) ∧
      toDiagramPair 3 witnessRsvtZeroTwoOne ∉ kKohnertDiagrams (![0, 2, 1] : Fin 3 → ℕ) := by
  refine ⟨by rw [card_image_toDiagramPair_rsvtOfComp, card_rsvtOfComp_zero_two_one],
    Finset.mem_image_of_mem _ witnessRsvtZeroTwoOne_mem_rsvtOfComp.1, fun hkkd ↦ ?_⟩
  have hg : ((0 : Fin 3), 0) ∈ (toDiagramPair 3 witnessRsvtZeroTwoOne).ghost := by
    rw [witnessRsvtZeroTwoOne_mem_rsvtOfComp.2.1]; decide
  exact Nat.lt_irrefl 0 (row_pos_of_mem_ghost_of_mem_kKohnertDiagrams hkkd hg)

/-- Concrete witness RSVT of shape `(3, 2)` over `Fin 6`: row `0` has `{5, 3}`, `{2, 1}`, `{1}`,
and row `1` has `{2, 0}`, `{0}`. -/
def witnessRsvtSix : ReverseSetValuedTableau where
  shape := YoungDiagram.ofRowLens [3, 2] (by decide)
  entry i j := if (i, j) ∈ YoungDiagram.ofRowLens [3, 2] (by decide) then
    match i, j with
    | 0, 0 => {5, 3} | 0, 1 => {2, 1} | 0, 2 => {1}
    | 1, 0 => {2, 0} | 1, 1 => {0} | _, _ => ∅ else ∅
  nonempty' {i j} h := by
    rw [ite_eq_left h]
    rcases (mem_ofRowLens_pair _).mp h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · rcases j with _ | _ | _ | j <;> simp_all; omega
    · rcases j with _ | _ | j <;> simp_all
  row_weak' {i j₁ j₂} hj hcell a ha b hb := by
    rw [ite_eq_left ((YoungDiagram.ofRowLens [3, 2] _).up_left_mem le_rfl hj.le hcell)] at ha
    rw [ite_eq_left hcell] at hb
    rcases (mem_ofRowLens_pair _).mp hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases j₂ with _ | _ | _ | j₂ <;> rcases j₁ with _ | _ | j₁ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;> omega
    · rcases j₂ with _ | _ | j₂ <;> rcases j₁ with _ | j₁ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;> omega
  col_strict' {i₁ i₂ j} hi hcell a ha c hc := by
    rw [ite_eq_left ((YoungDiagram.ofRowLens [3, 2] _).up_left_mem hi.le le_rfl hcell)] at ha
    rw [ite_eq_left hcell] at hc
    rcases (mem_ofRowLens_pair _).mp hcell with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · omega
    · have : i₁ = 0 := by omega
      subst i₁
      rcases j with _ | _ | j <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc <;> omega
  zeros' hnot := ite_eq_right hnot

/-- Benchmark check on `witnessRsvtSix`: verifies its Kohnert cells, ghost cells, row weight
`![2, 2, 2, 1, 0, 1]`, excess `3`, and round-trip recovery under `rsvtOfDiagramPairOpt`. -/
theorem toDiagramPair_witnessRsvtSix :
    (toDiagramPair 6 witnessRsvtSix).kohnert =
      {((2 : Fin 6), 0), ((5 : Fin 6), 0), ((0 : Fin 6), 1),
        ((2 : Fin 6), 1), ((1 : Fin 6), 2)} ∧
    (toDiagramPair 6 witnessRsvtSix).ghost =
      {((0 : Fin 6), 0), ((3 : Fin 6), 0), ((1 : Fin 6), 1)} ∧
    (toDiagramPair 6 witnessRsvtSix).weight = ![2, 2, 2, 1, 0, 1] ∧
    (toDiagramPair 6 witnessRsvtSix).excess = 3 ∧
    rsvtOfDiagramPairOpt (toDiagramPair 6 witnessRsvtSix) = some witnessRsvtSix := by
  have hlt : ∀ i j x, x ∈ witnessRsvtSix.entry i j → x < 6 := fun i j x hx ↦ by
    have hsh := witnessRsvtSix.mem_shape_of_mem_entry hx
    dsimp only [witnessRsvtSix] at hx hsh; rw [ite_eq_left hsh] at hx
    rcases (mem_ofRowLens_pair _).mp hsh with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · rcases j with _ | _ | _ | j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
        omega
    · rcases j with _ | _ | j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;>
        omega
  exact ⟨by decide, by decide, by decide, by decide, rsvtOfDiagramPairOpt_toDiagramPair hlt⟩

end Witnesses

end Papers.arxiv_2206_08993

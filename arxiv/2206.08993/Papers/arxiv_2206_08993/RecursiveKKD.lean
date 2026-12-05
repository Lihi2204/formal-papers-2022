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

public import Papers.arxiv_2206_08993.LeftSwap

/-!
# Recursive Description of $K$-Kohnert Diagrams

This module formalizes Subsection 5.1 (*Describing $\KKD(\alpha)$*) of Section 5 of Jianping Pan
and Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued tableaux*
(`arXiv:2206.08993`, `main.tex`, lines 1572–1775).

## Main declarations

- `compMaxBelowOpt_eq_some_of_subsetBruhatLe`, `compMaxBelow_spec_of_subsetBruhatLe`,
  `peelComp_compMaxBelow_le_of_le_succ`, `subsetBruhatLe_insert_erase_of_lt`: helpers relating
  `SubsetBruhatLe`, `compMaxBelow`, and `peelComp`.
- `reverseKKohnert_of_conds`: Lemma `\label{L: Reverse K-Kohnert}` — constructing a weak
  composition `γ` with `CompBruhatLe γ α` and `∀ r ∉ K₁ ∪ G₁, γ r = 0` such that
  `DiagramPair.consColZero K₁ G₁ hdisj d ∈ kKohnertDiagrams γ`.
- `mem_kKohnertDiagrams_consColZero_iff`, `mem_kKohnertDiagrams_iff_peel`: Theorem
  `\label{T: KKD image}` — recursive characterization of membership in `kKohnertDiagrams α`.
- `mem_kohnertDiagrams_consColZero_iff`, `mem_kohnertDiagrams_iff_peel`: recursive
  characterization of membership in `kohnertDiagrams α`.

## Source correspondence

Complete coverage of Subsection 5.1 (lines 1572–1775) of `main.tex`
inside `namespace Papers.arxiv_2206_08993`:
- `\label{L: Reverse K-Kohnert}` (lines 1636–1679): `reverseKKohnert_of_conds`.
- `\label{T: KKD image}` (lines 1613–1775): `mem_kKohnertDiagrams_consColZero_iff`,
  `mem_kKohnertDiagrams_iff_peel`, `mem_kohnertDiagrams_consColZero_iff`,
  `mem_kohnertDiagrams_iff_peel`.

## Formalization Notes

Lines 1772–1773 of `main.tex` write $\gamma \leqslant \overline{\sigma} \leqslant M(\alpha, K_1')$
(omitting the overline on $M(\alpha, K_1')$), whereas Condition~(4) requires
$\gamma \leqslant \overline{\sigma} \leqslant \overline{M(\alpha, K_1')}$; formalized directly from
$\sigma \leqslant M(\alpha, K_1')$ via peel monotonicity.
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Helper Lemmas on `SubsetBruhatLe`, `compMaxBelow`, and `peelComp` -/

section Helpers

variable {n : ℕ}

/-- When `SubsetBruhatLe S (compSupport α)`, the greedy algorithm `compMaxBelowOpt α S`
succeeds and outputs `some (compMaxBelow α S)`. -/
theorem compMaxBelowOpt_eq_some_of_subsetBruhatLe {α : Fin n → ℕ} {S : Finset (Fin n)}
    (hS : SubsetBruhatLe S (compSupport α)) :
    compMaxBelowOpt α S = some (compMaxBelow α S) := by
  have hcard : S.card = (compSupport α).card := (subsetBruhatLe_iff_galeSetLe.mp hS).1
  have hbot : botSubset S (compSupport α).card = S := by
    ext x; simp only [botSubset_def, Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    calc
      (S.filter (· ≤ x)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = (compSupport α).card := hcard
  have his : (compMaxBelowOpt α S).isSome :=
    (compMaxBelowOpt_isSome_iff α S).mpr ⟨hcard.ge, by rw [hbot]; exact hS⟩
  rcases Option.isSome_iff_exists.mp his with ⟨M, hM⟩
  rw [compMaxBelow_def, hM]; rfl

/-- Specification of `compMaxBelow α S` when `SubsetBruhatLe S (compSupport α)`: it satisfies
`CompBruhatLe (compMaxBelow α S) α`, has exact support `S`, and dominates every `γ ≤ α` with
`compSupport γ ⊆ S`. -/
theorem compMaxBelow_spec_of_subsetBruhatLe {α : Fin n → ℕ} {S : Finset (Fin n)}
    (hS : SubsetBruhatLe S (compSupport α)) :
    CompBruhatLe (compMaxBelow α S) α ∧ compSupport (compMaxBelow α S) = S ∧
      ∀ γ : Fin n → ℕ, CompBruhatLe γ α → compSupport γ ⊆ S →
        CompBruhatLe γ (compMaxBelow α S) := by
  have hM := compMaxBelowOpt_eq_some_of_subsetBruhatLe hS
  obtain ⟨hMα, hMS, hmax⟩ := compMaxBelowOpt_spec hM
  have hcard_S : S.card = (compSupport α).card := (subsetBruhatLe_iff_galeSetLe.mp hS).1
  have hcard_M : (compSupport (compMaxBelow α S)).card = (compSupport α).card :=
    (subsetBruhatLe_iff_galeSetLe.mp hMα.subsetBruhatLe_support).1
  exact ⟨hMα, Finset.eq_of_subset_of_card_le hMS (by omega), hmax⟩

/-- If every entry of `α` is `≤ m + 1` and `SubsetBruhatLe S (compSupport α)`, then every entry
of `peelComp (compMaxBelow α S)` is `≤ m`. -/
theorem peelComp_compMaxBelow_le_of_le_succ {α : Fin n → ℕ} {S : Finset (Fin n)} {m : ℕ}
    (hm : ∀ i : Fin n, α i ≤ m + 1) (hS : SubsetBruhatLe S (compSupport α)) :
    ∀ i : Fin n, peelComp (compMaxBelow α S) i ≤ m := by
  intro i
  have hMα := (compMaxBelow_spec_of_subsetBruhatLe hS).1
  have hsh : compShape (compMaxBelow α S) = compShape α := hMα.compShape_eq
  have hle : compMaxBelow α S i ≤ Finset.univ.sup (sortDesc (compMaxBelow α S)) := by
    have heq : compMaxBelow α S i =
        sortDesc (compMaxBelow α S) ((Tuple.sortDesc (compMaxBelow α S)).symm i) := by
      rw [sortDesc_def, Function.comp_apply, Equiv.apply_symm_apply]
    rw [heq]; exact Finset.le_sup (f := sortDesc (compMaxBelow α S)) (Finset.mem_univ _)
  have hsup : Finset.univ.sup (sortDesc (compMaxBelow α S)) ≤ m + 1 := by
    refine Finset.sup_le fun j _ ↦ ?_
    have hrow : sortDesc (compMaxBelow α S) j =
        (compShape (compMaxBelow α S)).rowLen j.1 :=
      (rowLen_compShape (compMaxBelow α S) j).symm
    rw [hrow, hsh, rowLen_compShape, sortDesc_def]
    exact hm _
  rw [peelComp_apply]; omega

/-- Replacing an element `i ∈ K` by a strictly smaller element `j ∉ K` produces a subset that is
`SubsetBruhatLe` than `K`. -/
theorem subsetBruhatLe_insert_erase_of_lt {K : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ K) (hj : j ∉ K) (hji : j < i) :
    SubsetBruhatLe (insert j (K.erase i)) K := by
  rw [subsetBruhatLe_iff_galeSetLe]
  have hj_not : j ∉ K.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have hcard : (insert j (K.erase i)).card = K.card := by
    rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩; omega
  refine ⟨hcard, fun m ↦ ?_⟩
  change ((insert j (K.erase i)).filter (m ≤ ·)).card ≤ (K.filter (m ≤ ·)).card
  by_cases hmj : m ≤ j
  · have hmi : m ≤ i := hmj.trans hji.le
    have h1 : (insert j (K.erase i)).filter (m ≤ ·) = insert j ((K.filter (m ≤ ·)).erase i) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hri, hrK⟩, hmr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hri, hrK, hmr⟩
      · rintro (rfl | ⟨hri, hrK, hmr⟩)
        · exact ⟨Or.inl rfl, hmj⟩
        · exact ⟨Or.inr ⟨hri, hrK⟩, hmr⟩
    have hj_not_f : j ∉ (K.filter (m ≤ ·)).erase i :=
      fun h ↦ hj (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    have hi_f : i ∈ K.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hi, hmi⟩
    rw [h1, Finset.card_insert_of_notMem hj_not_f, Finset.card_erase_of_mem hi_f]
    have := Finset.card_pos.mpr ⟨i, hi_f⟩; omega
  · have hsub : (insert j (K.erase i)).filter (m ≤ ·) ⊆ K.filter (m ≤ ·) := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hr', hmr⟩
      rcases Finset.mem_insert.mp hr' with rfl | hmem
      · exact absurd hmr hmj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hmem, hmr⟩
    exact Finset.card_le_card hsub

/-- Reassembling `(compSupport α)` and `(peelComp α)` recovers `skylineDiagram α`. -/
theorem consDiagramColZero_compSupport_skylineDiagram_peelComp (α : Fin n → ℕ) :
    consDiagramColZero (compSupport α) (skylineDiagram (peelComp α)) = skylineDiagram α := by
  ext ⟨r, c⟩
  cases c with
  | zero =>
    simp only [mem_consDiagramColZero_zero, mem_compSupport_iff, mem_skylineDiagram_iff]
  | succ c =>
    simp only [mem_consDiagramColZero_succ, mem_skylineDiagram_iff, peelComp_apply]
    omega

end Helpers

/-! ### Reverse $K$-Kohnert Lemma -/

section ReverseKKohnert

variable {n : ℕ}

private lemma kKohnertReach_cascade_pure {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (hghost : ∀ p ∈ D.ghost, r < p.1) (hrm : IsRightmostInRow D.cells r c) (hlt : r' < r)
    (hnot : (r', c) ∉ D.cells)
    (hmid : ∀ s : Fin n, r' < s → s < r → (s, c) ∉ D.kohnert → ∀ c' : ℕ, c ≤ c' → (s, c') ∉ D.cells)
    (hdisj : Disjoint (kohnertMove D.kohnert r r' c) D.ghost) :
    KKohnertReach D ⟨kohnertMove D.kohnert r r' c, D.ghost, hdisj⟩ := by
  suffices h : ∀ (d : ℕ) (D : DiagramPair n) (r r' : Fin n)
      (hdisj : Disjoint (kohnertMove D.kohnert r r' c) D.ghost),
      r.1 - r'.1 = d → (∀ p ∈ D.ghost, r < p.1) → IsRightmostInRow D.cells r c → r' < r →
      (r', c) ∉ D.cells →
      (∀ s : Fin n, r' < s → s < r → (s, c) ∉ D.kohnert → ∀ c' : ℕ, c ≤ c' → (s, c') ∉ D.cells) →
      KKohnertReach D ⟨kohnertMove D.kohnert r r' c, D.ghost, hdisj⟩ from
    h (r.1 - r'.1) D r r' hdisj rfl hghost hrm hlt hnot hmid
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro D r r' hdisj hd hghost hrm hlt hnot hmid
    have hr_not_ghost : (r, c) ∉ D.ghost := fun hg ↦ (lt_irrefl r) (hghost _ hg)
    have hr_koh : (r, c) ∈ D.kohnert := (Finset.mem_union.mp hrm.mem).resolve_right hr_not_ghost
    let E : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ r' < s ∧ s < r ∧ (s, c) ∉ D.kohnert
    by_cases hEne : E.Nonempty
    · let s : Fin n := E.max' hEne
      have hs_mem : s ∈ E := Finset.max'_mem E hEne
      rcases (Finset.mem_filter.mp hs_mem).2 with ⟨hr's, hsr, hsnot⟩
      have hs_not_ghost : (s, c) ∉ D.ghost := fun hg ↦ (lt_trans hsr (hghost _ hg)).false
      have hs_not_cells : (s, c) ∉ D.cells := fun hc ↦
        (Finset.mem_union.mp hc).elim hsnot hs_not_ghost
      have htgt_cells : IsKohnertTarget D.cells r s c := by
        refine ⟨hsr, hs_not_cells, fun w hsw hwr ↦ Finset.mem_union.mpr (Or.inl ?_)⟩
        by_contra hwnot
        exact not_le_of_gt hsw (Finset.le_max' E w
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr's.trans hsw, hwr, hwnot⟩))
      have htgt : IsKKohnertTarget D r s c :=
        (isKKohnertTarget_iff_isKohnertTarget_cells D r s c).mpr
          ⟨hrm, hr_koh, htgt_cells, fun w _ hwr hg ↦ (lt_trans hwr (hghost _ hg)).false⟩
      have hstep1 : KKohnertStep D (kKohnertMovePure D r s c htgt) :=
        ⟨r, s, c, htgt, Or.inl rfl⟩
      let D₁ := kKohnertMovePure D r s c htgt
      have hD₁_ghost : D₁.ghost = D.ghost := kKohnertMovePure_ghost
      have hD₁_koh : D₁.kohnert = kohnertMove D.kohnert r s c := kKohnertMovePure_kohnert
      have hD₁_cells : D₁.cells = kohnertMove D.cells r s c := cells_kKohnertMovePure htgt
      have hghost₁ : ∀ p ∈ D₁.ghost, s < p.1 := fun p hp ↦
        lt_trans hsr (hghost p (hD₁_ghost ▸ hp))
      have hrm₁ : IsRightmostInRow D₁.cells s c := by
        rw [hD₁_cells]
        refine ⟨Finset.mem_insert_self _ _, fun c' hc' ↦ ?_⟩
        by_contra hgt; push Not at hgt
        rcases mem_kohnertMove_iff.mp hc' with heq | ⟨_, hmem⟩
        · have := (Prod.mk.inj heq).2; omega
        · exact hmid s hr's hsr hsnot c' (le_of_lt hgt) hmem
      have hnot₁ : (r', c) ∉ D₁.cells := by
        rw [hD₁_cells]; intro h; rcases mem_kohnertMove_iff.mp h with heq | ⟨_, hmem⟩
        · exact hr's.ne (Prod.mk.inj heq).1
        · exact hnot hmem
      have hmid₁ : ∀ w : Fin n, r' < w → w < s → (w, c) ∉ D₁.kohnert →
          ∀ c' : ℕ, c ≤ c' → (w, c') ∉ D₁.cells := by
        intro w hr'w hws hwnot₁ c' hcc' hmem₁
        have hwnot : (w, c) ∉ D.kohnert := fun hwD ↦ hwnot₁ (by
          rw [hD₁_koh, mem_kohnertMove_iff]
          exact Or.inr ⟨fun h ↦ (hws.trans hsr).ne (Prod.mk.inj h).1, hwD⟩)
        rw [hD₁_cells, mem_kohnertMove_iff] at hmem₁
        rcases hmem₁ with heq | ⟨_, hwD'⟩
        · exact hws.ne (Prod.mk.inj heq).1
        · exact hmid w hr'w (hws.trans hsr) hwnot c' hcc' hwD'
      have hsub_lt : s.1 - r'.1 < d := by
        have := Fin.lt_def.mp hsr; have := Fin.lt_def.mp hr's; omega
      have hdisj₁ : Disjoint (kohnertMove D₁.kohnert s r' c) D₁.ghost := by
        rw [hD₁_koh, hD₁_ghost]; refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        rw [mem_kohnertMove_iff] at hp1
        rcases hp1 with rfl | ⟨_, hp_mv'⟩
        · exact absurd hp2 (fun hg ↦ (lt_trans (hr's.trans hsr) (hghost _ hg)).false)
        · rw [mem_kohnertMove_iff] at hp_mv'
          rcases hp_mv' with rfl | ⟨_, hp_k⟩
          · exact absurd hp2 (fun hg ↦ (lt_trans hsr (hghost _ hg)).false)
          · exact Finset.disjoint_left.mp D.disjoint hp_k hp2
      have hreach2 := ih (s.1 - r'.1) hsub_lt D₁ s r' hdisj₁ rfl hghost₁ hrm₁ hr's hnot₁ hmid₁
      have hpair_eq : (⟨kohnertMove D₁.kohnert s r' c, D₁.ghost, hdisj₁⟩ : DiagramPair n) =
          ⟨kohnertMove D.kohnert r r' c, D.ghost, hdisj⟩ := by
        refine DiagramPair.ext ?_ hD₁_ghost
        dsimp only; rw [hD₁_koh]
        ext p; simp only [mem_kohnertMove_iff]
        constructor
        · rintro (rfl | ⟨hne_s, rfl | ⟨hne_r, hpD⟩⟩)
          · exact Or.inl rfl
          · exact absurd rfl hne_s
          · exact Or.inr ⟨hne_r, hpD⟩
        · rintro (rfl | ⟨hne_r, hpD⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨fun h ↦ hs_not_cells (Finset.mem_union.mpr (Or.inl (h ▸ hpD))),
              Or.inr ⟨hne_r, hpD⟩⟩
      exact hstep1.kKohnertReach.trans (hpair_eq ▸ hreach2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hEne
      have htgt_cells : IsKohnertTarget D.cells r r' c := by
        refine ⟨hlt, hnot, fun w hr'w hwr ↦ Finset.mem_union.mpr (Or.inl ?_)⟩
        by_contra hwnot
        have : w ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'w, hwr, hwnot⟩
        rw [hEne] at this; exact Finset.notMem_empty _ this
      have htgt : IsKKohnertTarget D r r' c :=
        (isKKohnertTarget_iff_isKohnertTarget_cells D r r' c).mpr
          ⟨hrm, hr_koh, htgt_cells, fun w _ hwr hg ↦ (lt_trans hwr (hghost _ hg)).false⟩
      have hstep : KKohnertStep D (kKohnertMovePure D r r' c htgt) :=
        ⟨r, r', c, htgt, Or.inl rfl⟩
      have hpair_eq : kKohnertMovePure D r r' c htgt =
          ⟨kohnertMove D.kohnert r r' c, D.ghost, hdisj⟩ :=
        DiagramPair.ext kKohnertMovePure_kohnert kKohnertMovePure_ghost
      exact hpair_eq ▸ hstep.kKohnertReach

private lemma kKohnertReach_cascade_ghost {D : DiagramPair n} {r r' : Fin n} {c : ℕ}
    (hghost : ∀ p ∈ D.ghost, r < p.1) (hrm : IsRightmostInRow D.cells r c) (hlt : r' < r)
    (hnot : (r', c) ∉ D.cells)
    (hmid : ∀ s : Fin n, r' < s → s < r → (s, c) ∉ D.kohnert → ∀ c' : ℕ, c ≤ c' → (s, c') ∉ D.cells)
    (hdisj : Disjoint (kohnertMove D.kohnert r r' c) (insert (r, c) D.ghost)) :
    KKohnertReach D ⟨kohnertMove D.kohnert r r' c, insert (r, c) D.ghost, hdisj⟩ := by
  have hr_not_ghost : (r, c) ∉ D.ghost := fun hg ↦ (lt_irrefl r) (hghost _ hg)
  have hr_koh : (r, c) ∈ D.kohnert := (Finset.mem_union.mp hrm.mem).resolve_right hr_not_ghost
  let E : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ r' < s ∧ s < r ∧ (s, c) ∉ D.kohnert
  by_cases hEne : E.Nonempty
  · let s : Fin n := E.max' hEne
    have hs_mem : s ∈ E := Finset.max'_mem E hEne
    rcases (Finset.mem_filter.mp hs_mem).2 with ⟨hr's, hsr, hsnot⟩
    have hs_not_ghost : (s, c) ∉ D.ghost := fun hg ↦ (lt_trans hsr (hghost _ hg)).false
    have hs_not_cells : (s, c) ∉ D.cells := fun hc ↦
      (Finset.mem_union.mp hc).elim hsnot hs_not_ghost
    have htgt_cells : IsKohnertTarget D.cells r s c := by
      refine ⟨hsr, hs_not_cells, fun w hsw hwr ↦ Finset.mem_union.mpr (Or.inl ?_)⟩
      by_contra hwnot
      exact not_le_of_gt hsw (Finset.le_max' E w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr's.trans hsw, hwr, hwnot⟩))
    have htgt : IsKKohnertTarget D r s c :=
      (isKKohnertTarget_iff_isKohnertTarget_cells D r s c).mpr
        ⟨hrm, hr_koh, htgt_cells, fun w _ hwr hg ↦ (lt_trans hwr (hghost _ hg)).false⟩
    have hstep1 : KKohnertStep D (kKohnertMoveGhost D r s c htgt) := ⟨r, s, c, htgt, Or.inr rfl⟩
    let D₁ := kKohnertMoveGhost D r s c htgt
    have hD₁_ghost : D₁.ghost = insert (r, c) D.ghost := kKohnertMoveGhost_ghost
    have hD₁_koh : D₁.kohnert = kohnertMove D.kohnert r s c := kKohnertMoveGhost_kohnert
    have hD₁_cells : D₁.cells = insert (s, c) D.cells := cells_kKohnertMoveGhost htgt
    have hghost₁ : ∀ p ∈ D₁.ghost, s < p.1 := fun p hp ↦ by
      rw [hD₁_ghost, Finset.mem_insert] at hp
      rcases hp with rfl | hp'
      · exact hsr
      · exact lt_trans hsr (hghost p hp')
    have hrm₁ : IsRightmostInRow D₁.cells s c := by
      rw [hD₁_cells]
      refine ⟨Finset.mem_insert_self _ _, fun c' hc' ↦ ?_⟩
      by_contra hgt; push Not at hgt
      rcases Finset.mem_insert.mp hc' with heq | hmem
      · have := (Prod.mk.inj heq).2; omega
      · exact hmid s hr's hsr hsnot c' (le_of_lt hgt) hmem
    have hnot₁ : (r', c) ∉ D₁.cells := by
      rw [hD₁_cells]; intro h; rcases Finset.mem_insert.mp h with heq | hmem
      · exact hr's.ne (Prod.mk.inj heq).1
      · exact hnot hmem
    have hmid₁ : ∀ w : Fin n, r' < w → w < s → (w, c) ∉ D₁.kohnert →
        ∀ c' : ℕ, c ≤ c' → (w, c') ∉ D₁.cells := by
      intro w hr'w hws hwnot₁ c' hcc' hmem₁
      have hwnot : (w, c) ∉ D.kohnert := fun hwD ↦ hwnot₁ (by
        rw [hD₁_koh, mem_kohnertMove_iff]
        exact Or.inr ⟨fun h ↦ (hws.trans hsr).ne (Prod.mk.inj h).1, hwD⟩)
      rw [hD₁_cells, Finset.mem_insert] at hmem₁
      rcases hmem₁ with heq | hwD'
      · exact hws.ne (Prod.mk.inj heq).1
      · exact hmid w hr'w (hws.trans hsr) hwnot c' hcc' hwD'
    have hdisj₁ : Disjoint (kohnertMove D₁.kohnert s r' c) D₁.ghost := by
      rw [hD₁_koh, hD₁_ghost]; refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      rw [mem_kohnertMove_iff] at hp1
      rcases hp1 with rfl | ⟨_, hp_mv'⟩
      · rw [Finset.mem_insert] at hp2
        rcases hp2 with heq | hp_gh
        · exact (hr's.trans hsr).ne (Prod.mk.inj heq).1
        · exact absurd hp_gh (fun hg ↦ (lt_trans (hr's.trans hsr) (hghost _ hg)).false)
      · rw [mem_kohnertMove_iff] at hp_mv'
        rcases hp_mv' with rfl | ⟨hne_r, hp_k⟩
        · rw [Finset.mem_insert] at hp2
          rcases hp2 with heq | hp_gh
          · exact hsr.ne (Prod.mk.inj heq).1
          · exact absurd hp_gh (fun hg ↦ (lt_trans hsr (hghost _ hg)).false)
        · rw [Finset.mem_insert] at hp2
          rcases hp2 with rfl | hp_gh
          · exact hne_r rfl
          · exact Finset.disjoint_left.mp D.disjoint hp_k hp_gh
    have hreach2 := kKohnertReach_cascade_pure hghost₁ hrm₁ hr's hnot₁ hmid₁ hdisj₁
    have hpair_eq : (⟨kohnertMove D₁.kohnert s r' c, D₁.ghost, hdisj₁⟩ : DiagramPair n) =
        ⟨kohnertMove D.kohnert r r' c, insert (r, c) D.ghost, hdisj⟩ := by
      refine DiagramPair.ext ?_ hD₁_ghost
      dsimp only; rw [hD₁_koh]
      ext p; simp only [mem_kohnertMove_iff]
      constructor
      · rintro (rfl | ⟨hne_s, rfl | ⟨hne_r, hpD⟩⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne_s
        · exact Or.inr ⟨hne_r, hpD⟩
      · rintro (rfl | ⟨hne_r, hpD⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨fun h ↦ hs_not_cells (Finset.mem_union.mpr (Or.inl (h ▸ hpD))),
            Or.inr ⟨hne_r, hpD⟩⟩
    exact hstep1.kKohnertReach.trans (hpair_eq ▸ hreach2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hEne
    have htgt_cells : IsKohnertTarget D.cells r r' c := by
      refine ⟨hlt, hnot, fun w hr'w hwr ↦ Finset.mem_union.mpr (Or.inl ?_)⟩
      by_contra hwnot
      have : w ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'w, hwr, hwnot⟩
      rw [hEne] at this; exact Finset.notMem_empty _ this
    have htgt : IsKKohnertTarget D r r' c :=
      (isKKohnertTarget_iff_isKohnertTarget_cells D r r' c).mpr
        ⟨hrm, hr_koh, htgt_cells, fun w _ hwr hg ↦ (lt_trans hwr (hghost _ hg)).false⟩
    have hstep : KKohnertStep D (kKohnertMoveGhost D r r' c htgt) :=
      ⟨r, r', c, htgt, Or.inr rfl⟩
    have hpair_eq : kKohnertMoveGhost D r r' c htgt =
        ⟨kohnertMove D.kohnert r r' c, insert (r, c) D.ghost, hdisj⟩ :=
      DiagramPair.ext kKohnertMoveGhost_kohnert kKohnertMoveGhost_ghost
    exact hpair_eq ▸ hstep.kKohnertReach

private lemma kKohnertReach_consColZero_of_swap {M : Fin n → ℕ} {K₁ G₁ : Finset (Fin n)}
    (hdisj : Disjoint K₁ G₁) {g k : Fin n} (hgG : g ∈ G₁) (hmin : ∀ r ∈ G₁, g ≤ r)
    (hkK : k ∈ K₁) (hkg : k < g) (hsuppM : compSupport M = K₁) :
    let K₁' := insert g (K₁.erase k)
    let G₁' := G₁.erase g
    let M' := M ∘ Equiv.swap k g
    have hdisj' : Disjoint K₁' G₁' := by
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      rw [Finset.mem_erase] at hr2
      rcases Finset.mem_insert.mp hr1 with rfl | hrK
      · exact hr2.1 rfl
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hrK) hr2.2
    KKohnertReach
      (DiagramPair.consColZero K₁' G₁' hdisj' (keyDiagramPair (peelComp M')))
      (DiagramPair.consColZero K₁ G₁ hdisj (keyDiagramPair (peelComp M))) := by
  intro K₁' G₁' M' hdisj'
  have hg_not_K : g ∉ K₁ := Finset.disjoint_left.mp hdisj.symm hgG
  have hMg0 : M g = 0 := by
    by_contra hne
    exact hg_not_K (hsuppM ▸ mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne))
  have hMk_pos : 0 < M k := mem_compSupport_iff.mp (hsuppM ▸ hkK)
  have hM'k0 : M' k = 0 := by simp [M', Equiv.swap_apply_left, hMg0]
  have hM'g_eq : M' g = M k := by simp [M', Equiv.swap_apply_right]
  have hsuppM' : compSupport M' = K₁' := by
    ext r; simp only [mem_compSupport_iff, M', Function.comp_apply, K₁', Finset.mem_insert,
      Finset.mem_erase]
    by_cases hrg : r = g
    · subst hrg; simp [Equiv.swap_apply_right, hMk_pos]
    · by_cases hrk : r = k
      · subst hrk; simp [hkg.ne, Equiv.swap_apply_left, hMg0]
      · simp [Equiv.swap_apply_of_ne_of_ne hrk hrg, hrg, hrk, ← hsuppM, mem_compSupport_iff]
  let Dk : ℕ → Diagram n := fun t ↦
    (skylineDiagram M' \ (Finset.Ico t (M' g)).image fun c ↦ (g, c)) ∪
      (Finset.Ico t (M' g)).image fun c ↦ (k, c)
  have hmemD : ∀ (t : ℕ), t ≤ M' g → ∀ (r : Fin n) (c' : ℕ),
      (r, c') ∈ Dk t ↔
        (if r = g then c' < t
         else if r = k then c' < M' g ∧ t ≤ c'
         else c' < M' r) := by
    intro t ht r c'
    simp only [Dk, Finset.mem_union, Finset.mem_sdiff, mem_skylineDiagram_iff, Finset.mem_image,
      Finset.mem_Ico, Prod.mk.injEq]
    by_cases hrg : r = g
    · subst hrg
      simp only [hkg.ne, ite_true, true_and, false_and, and_false, exists_false, or_false]
      exact ⟨fun ⟨hc', hnot⟩ ↦ by_contra fun hge ↦ hnot ⟨c', ⟨by omega, hc'⟩, rfl⟩,
        fun hc' ↦ ⟨lt_of_lt_of_le hc' ht, by rintro ⟨c'', ⟨h1, _⟩, rfl⟩; omega⟩⟩
    · by_cases hrk : r = k
      · subst hrk; simp only [hkg.ne, ite_false, ite_true, hM'k0, Nat.not_lt_zero, false_and,
          false_or, true_and]
        exact ⟨fun ⟨c'', hc'', h2⟩ ↦ h2 ▸ ⟨hc''.2, hc''.1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨c', ⟨h2, h1⟩, rfl⟩⟩
      · simp [hrg, hrk, Ne.symm hrg, Ne.symm hrk]
  let Gh : Diagram n := consDiagramColZero G₁' ∅
  have hGh_above : ∀ p ∈ Gh, g < p.1 := fun p hp ↦ by
    rcases p with ⟨r, c⟩; cases c with
    | zero =>
      rw [mem_consDiagramColZero_zero, Finset.mem_erase] at hp
      exact lt_of_le_of_ne (hmin r hp.2) hp.1.symm
    | succ _ => rw [mem_consDiagramColZero_succ] at hp; exact absurd hp (Finset.notMem_empty _)
  have hdisj_Dk : ∀ t ≤ M' g, Disjoint (Dk t) Gh := fun t ht ↦
    Finset.disjoint_left.mpr fun ⟨r, c⟩ h1 h2 ↦ by
      have hgt := hGh_above _ h2
      rw [hmemD t ht] at h1
      have hr_ne_g : r ≠ g := hgt.ne'
      have hr_ne_k : r ≠ k := (lt_trans hkg hgt).ne'
      simp only [hr_ne_g, hr_ne_k, ↓reduceIte] at h1
      cases c with
      | zero =>
        rw [mem_consDiagramColZero_zero] at h2
        have hr_K' : r ∈ K₁' := hsuppM' ▸ mem_compSupport_iff.mpr (Nat.zero_lt_of_lt h1)
        exact Finset.disjoint_left.mp hdisj' hr_K' h2
      | succ _ => rw [mem_consDiagramColZero_succ] at h2; exact Finset.notMem_empty _ h2
  let P : ∀ t ≤ M' g, DiagramPair n := fun t ht ↦ ⟨Dk t, Gh, hdisj_Dk t ht⟩
  have hP_start : P (M' g) le_rfl =
      DiagramPair.consColZero K₁' G₁' hdisj' (keyDiagramPair (peelComp M')) := by
    refine DiagramPair.ext ?_ (by simp [P, Gh, consColZero_ghost])
    have hDk_top : Dk (M' g) = skylineDiagram M' := by
      ext ⟨r, c'⟩; rw [hmemD _ le_rfl, mem_skylineDiagram_iff]
      by_cases hrg : r = g
      · subst hrg; simp
      · by_cases hrk : r = k
        · subst hrk; simp only [hkg.ne, ite_false, ite_true, hM'k0]; omega
        · simp [hrg, hrk]
    simp only [P, hDk_top, consColZero_kohnert, keyDiagramPair_def, ofDiagram_kohnert,
      ← hsuppM', consDiagramColZero_compSupport_skylineDiagram_peelComp]
  have hDk0 : Dk 0 = skylineDiagram M := by
    ext ⟨r, c'⟩; rw [hmemD _ (Nat.zero_le _), mem_skylineDiagram_iff]
    by_cases hrg : r = g
    · subst hrg; simp [hMg0]
    · by_cases hrk : r = k
      · subst hrk; simp [hkg.ne, hM'g_eq]
      · simp only [hrg, hrk, ite_false, M', Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hrk hrg]
  have hP_end_disj : Disjoint (Dk 0) (insert (g, 0) Gh) := by
    rw [hDk0]; refine Finset.disjoint_left.mpr fun ⟨r, c⟩ h1 h2 ↦ ?_
    rw [Finset.mem_insert] at h2
    rcases h2 with heq | h2'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [mem_skylineDiagram_iff, hMg0] at h1; omega
    · have hrK : r ∈ K₁ := by
        cases c with
        | zero => exact hsuppM ▸ mem_compSupport_iff.mpr (mem_skylineDiagram_iff.mp h1)
        | succ _ => exact False.elim (Finset.notMem_empty _ (mem_consDiagramColZero_succ.mp h2'))
      cases c with
      | zero =>
        rw [mem_consDiagramColZero_zero, Finset.mem_erase] at h2'
        exact Finset.disjoint_left.mp hdisj hrK h2'.2
      | succ _ => exact Finset.notMem_empty _ (mem_consDiagramColZero_succ.mp h2')
  have hP_end : DiagramPair.consColZero K₁ G₁ hdisj (keyDiagramPair (peelComp M)) =
      ⟨Dk 0, insert (g, 0) Gh, hP_end_disj⟩ := by
    refine DiagramPair.ext ?_ ?_
    · simp only [hDk0, consColZero_kohnert, keyDiagramPair_def, ofDiagram_kohnert,
        ← hsuppM, consDiagramColZero_compSupport_skylineDiagram_peelComp]
    · simp only [consColZero_ghost, keyDiagramPair_def, ofDiagram_ghost, Gh]
      ext ⟨r, c⟩; cases c with
      | zero =>
        simp only [mem_consDiagramColZero_zero, Finset.mem_insert, Prod.mk.injEq, and_true]
        exact ⟨fun hr ↦ (eq_or_ne r g).elim Or.inl fun hne ↦
            Or.inr (Finset.mem_erase.mpr ⟨hne, hr⟩),
          fun h ↦ h.elim (fun heq ↦ heq ▸ hgG) Finset.mem_of_mem_erase⟩
      | succ _ => simp
  have hreach_pure : ∀ t (ht : 1 ≤ t) (htle : t ≤ M' g),
      KKohnertReach (P (M' g) le_rfl) (P t htle) := by
    intro t ht htle
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le htle
    induction m generalizing t with
    | zero =>
      have : t = M' g := by omega
      subst this; exact kKohnertReach_refl _
    | succ m ih =>
      have ht1 : t + 1 ≤ M' g := by omega
      have hprev := ih (t + 1) (by omega) ht1 (by omega)
      refine hprev.trans ?_
      have hrm : IsRightmostInRow (P (t + 1) ht1).cells g t := by
        refine ⟨Finset.mem_union_left _ ((hmemD _ ht1 g t).mpr (by simp)), fun c' hc' ↦ ?_⟩
        rcases Finset.mem_union.mp hc' with h1 | h2
        · have := (hmemD _ ht1 g c').mp h1; simp only [ite_true] at this; omega
        · exact absurd (hGh_above _ h2) (lt_irrefl g)
      have hnot : (k, t) ∉ (P (t + 1) ht1).cells := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · have := (hmemD _ ht1 k t).mp h1; simp only [hkg.ne, ite_false, ite_true] at this; omega
        · exact absurd (hGh_above _ h2) hkg.not_gt
      have hmid : ∀ s : Fin n, k < s → s < g → (s, t) ∉ (P (t + 1) ht1).kohnert →
          ∀ c' : ℕ, t ≤ c' → (s, c') ∉ (P (t + 1) ht1).cells := by
        intro s hks hsg hsnot c' htc' hc'
        rcases Finset.mem_union.mp hc' with h1 | h2
        · have hs1 := (hmemD _ ht1 s c').mp h1
          simp only [hsg.ne, hks.ne', ite_false] at hs1
          exact hsnot ((hmemD _ ht1 s t).mpr
            (by simp only [hsg.ne, hks.ne', ite_false]; exact lt_of_le_of_lt htc' hs1))
        · exact absurd (hGh_above _ h2) hsg.not_gt
      have hmove : kohnertMove (Dk (t + 1)) g k t = Dk t := by
        ext ⟨r, c'⟩
        rw [mem_kohnertMove_iff, hmemD _ ht1, hmemD _ htle]
        simp only [ne_eq, Prod.mk.injEq]
        by_cases hrg : r = g
        · subst hrg; simp only [hkg.ne', false_and, false_or, true_and, ite_true]; omega
        · by_cases hrk : r = k
          · subst hrk; simp only [hkg.ne, false_and, not_false_eq_true, true_and, ite_false,
              ite_true]; omega
          · simp [hrg, hrk]
      have hdisj_mv : Disjoint (kohnertMove (P (t + 1) ht1).kohnert g k t) (P (t + 1) ht1).ghost :=
        by simpa only [P, hmove] using hdisj_Dk t htle
      have hcas := kKohnertReach_cascade_pure hGh_above hrm hkg hnot hmid hdisj_mv
      have hpeq : (⟨kohnertMove (P (t + 1) ht1).kohnert g k t, (P (t + 1) ht1).ghost, hdisj_mv⟩ :
          DiagramPair n) = P t htle :=
        DiagramPair.ext hmove rfl
      exact hpeq ▸ hcas
  have h1_le : 1 ≤ M' g := by rw [hM'g_eq]; exact hMk_pos
  have hreach1 := hreach_pure 1 le_rfl h1_le
  have hrm0 : IsRightmostInRow (P 1 h1_le).cells g 0 := by
    refine ⟨Finset.mem_union_left _ ((hmemD _ h1_le g 0).mpr (by simp)), fun c' hc' ↦ ?_⟩
    rcases Finset.mem_union.mp hc' with h1 | h2
    · have := (hmemD _ h1_le g c').mp h1; simp only [ite_true] at this; omega
    · exact absurd (hGh_above _ h2) (lt_irrefl g)
  have hnot0 : (k, 0) ∉ (P 1 h1_le).cells := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · have := (hmemD _ h1_le k 0).mp h1; simp only [hkg.ne, ite_false, ite_true] at this; omega
    · exact absurd (hGh_above _ h2) hkg.not_gt
  have hmid0 : ∀ s : Fin n, k < s → s < g → (s, 0) ∉ (P 1 h1_le).kohnert →
      ∀ c' : ℕ, 0 ≤ c' → (s, c') ∉ (P 1 h1_le).cells := by
    intro s hks hsg hsnot c' _ hc'
    rcases Finset.mem_union.mp hc' with h1 | h2
    · have hs1 := (hmemD _ h1_le s c').mp h1
      simp only [hsg.ne, hks.ne', ite_false] at hs1
      exact hsnot ((hmemD _ h1_le s 0).mpr
        (by simp only [hsg.ne, hks.ne', ite_false]; exact Nat.zero_lt_of_lt hs1))
    · exact absurd (hGh_above _ h2) hsg.not_gt
  have hmove0 : kohnertMove (Dk 1) g k 0 = Dk 0 := by
    ext ⟨r, c'⟩
    rw [mem_kohnertMove_iff, hmemD _ h1_le, hmemD _ (Nat.zero_le _)]
    simp only [ne_eq, Prod.mk.injEq]
    by_cases hrg : r = g
    · subst hrg; simp only [hkg.ne', false_and, false_or, true_and, ite_true]; omega
    · by_cases hrk : r = k
      · subst hrk; simp only [hkg.ne, false_and, not_false_eq_true, true_and, ite_false,
          ite_true]; omega
      · simp [hrg, hrk]
  have hdisj_mv0 :
      Disjoint (kohnertMove (P 1 h1_le).kohnert g k 0) (insert (g, 0) (P 1 h1_le).ghost) := by
    change Disjoint (kohnertMove (Dk 1) g k 0) (insert (g, 0) Gh)
    rw [hmove0]; exact hP_end_disj
  have hreach0 := kKohnertReach_cascade_ghost hGh_above hrm0 hkg hnot0 hmid0 hdisj_mv0
  have hpair_end : (⟨kohnertMove (P 1 h1_le).kohnert g k 0,
      insert (g, 0) (P 1 h1_le).ghost, hdisj_mv0⟩ : DiagramPair n) =
      DiagramPair.consColZero K₁ G₁ hdisj (keyDiagramPair (peelComp M)) := by
    rw [hP_end]
    exact DiagramPair.ext hmove0 rfl
  exact hP_start ▸ hreach1.trans (hpair_end ▸ hreach0)

/-- Reverse $K$-Kohnert construction: if `SubsetBruhatLe K₁ (compSupport α)`, every `g ∈ G₁`
satisfies `|(K₁).filter (g ≤ ·)| < |(compSupport α).filter (g ≤ ·)|`, and
`d ∈ kKohnertDiagrams (peelComp (compMaxBelow α K₁))`, then there exists `γ` with
`CompBruhatLe γ α` and `γ r = 0` for all `r ∉ K₁ ∪ G₁` such that
`DiagramPair.consColZero K₁ G₁ hdisj d ∈ kKohnertDiagrams γ`. -/
theorem reverseKKohnert_of_conds {α : Fin n → ℕ} {K₁ G₁ : Finset (Fin n)}
    (hdisj : Disjoint K₁ G₁) {d : DiagramPair n}
    (hK : SubsetBruhatLe K₁ (compSupport α))
    (hG : ∀ g ∈ G₁, (K₁.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card)
    (hd : d ∈ kKohnertDiagrams (peelComp (compMaxBelow α K₁))) :
    ∃ γ : Fin n → ℕ, CompBruhatLe γ α ∧ (∀ r : Fin n, r ∉ K₁ ∪ G₁ → γ r = 0) ∧
      DiagramPair.consColZero K₁ G₁ hdisj d ∈ kKohnertDiagrams γ := by
  suffices h : ∀ (m : ℕ) (K₁ G₁ : Finset (Fin n)) (hdisj : Disjoint K₁ G₁),
      G₁.card = m → SubsetBruhatLe K₁ (compSupport α) →
      (∀ g ∈ G₁, (K₁.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card) →
      ∃ γ : Fin n → ℕ, CompBruhatLe γ α ∧ (∀ r : Fin n, r ∉ K₁ ∪ G₁ → γ r = 0) ∧
        DiagramPair.consColZero K₁ G₁ hdisj (keyDiagramPair (peelComp (compMaxBelow α K₁))) ∈
          kKohnertDiagrams γ by
    obtain ⟨γ, hγα, hγ_supp, hkey_mem⟩ := h G₁.card K₁ G₁ hdisj rfl hK hG
    have hd_reach := KKohnertReach.consColZero hdisj (mem_kKohnertDiagrams_iff.mp hd)
    exact ⟨γ, hγα, hγ_supp,
      mem_kKohnertDiagrams_iff.mpr ((mem_kKohnertDiagrams_iff.mp hkey_mem).trans hd_reach)⟩
  intro m
  induction m with
  | zero =>
    intro K₁ G₁ hdisj hm hK _
    have hG_empty : G₁ = ∅ := Finset.card_eq_zero.mp hm
    subst hG_empty
    obtain ⟨hMα, hMsupp, _⟩ := compMaxBelow_spec_of_subsetBruhatLe hK
    refine ⟨compMaxBelow α K₁, hMα, fun r hr ↦ ?_, ?_⟩
    · simp only [Finset.union_empty] at hr
      by_contra hne
      exact hr (hMsupp ▸ mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne))
    · have hdiag : DiagramPair.consColZero K₁ ∅ hdisj
          (keyDiagramPair (peelComp (compMaxBelow α K₁))) =
          keyDiagramPair (compMaxBelow α K₁) := by
        refine DiagramPair.ext ?_ ?_
        · rw [consColZero_kohnert, keyDiagramPair_kohnert]
          have h1 := consDiagramColZero_compSupport_skylineDiagram_peelComp (compMaxBelow α K₁)
          rwa [hMsupp] at h1
        · ext ⟨r, c⟩; cases c <;> simp [consColZero_ghost]
      rw [hdiag]; exact keyDiagramPair_mem_kKohnertDiagrams _
  | succ m ih =>
    intro K₁ G₁ hdisj hm hK hG
    have hne : G₁.Nonempty := Finset.card_pos.mp (by omega)
    let g := G₁.min' hne
    have hgG : g ∈ G₁ := Finset.min'_mem G₁ hne
    have hmin : ∀ r ∈ G₁, g ≤ r := fun r hr ↦ Finset.min'_le G₁ r hr
    have hgK : g ∉ K₁ := Finset.disjoint_left.mp hdisj.symm hgG
    have hM := compMaxBelowOpt_eq_some_of_subsetBruhatLe hK
    have hMsupp := (compMaxBelow_spec_of_subsetBruhatLe hK).2.1
    obtain ⟨k, hkK, hkg, _, hM'⟩ := compMaxBelowOpt_lift hM hgK (hG g hgG)
    let K₁' := insert g (K₁.erase k)
    let G₁' := G₁.erase g
    have hdisj' : Disjoint K₁' G₁' := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      rw [Finset.mem_erase] at hr2
      rcases Finset.mem_insert.mp hr1 with rfl | hrK
      · exact hr2.1 rfl
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hrK) hr2.2
    have hsupp_swap : K₁' = compSupport (compMaxBelow α K₁ ∘ Equiv.swap k g) := by
      have hsub : K₁' ⊆ compSupport (compMaxBelow α K₁ ∘ Equiv.swap k g) := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrK
        · rw [mem_compSupport_iff, Function.comp_apply, Equiv.swap_apply_right,
            ← mem_compSupport_iff, hMsupp]
          exact hkK
        · rcases Finset.mem_erase.mp hrK with ⟨hrk, hrK'⟩
          have hrg : r ≠ g := fun heq ↦ hgK (heq ▸ hrK')
          rw [mem_compSupport_iff, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrk hrg,
            ← mem_compSupport_iff, hMsupp]
          exact hrK'
      have hsub' : compSupport (compMaxBelow α K₁ ∘ Equiv.swap k g) ⊆ K₁' :=
        (compMaxBelowOpt_spec hM').2.1
      exact Finset.Subset.antisymm hsub hsub'
    have hK' : SubsetBruhatLe K₁' (compSupport α) := by
      rw [hsupp_swap]; exact (compMaxBelowOpt_spec hM').1.subsetBruhatLe_support
    have hM'_val : compMaxBelow α K₁' = compMaxBelow α K₁ ∘ Equiv.swap k g := by
      rw [compMaxBelow_def, hM']; rfl
    have hm' : G₁'.card = m := by rw [Finset.card_erase_of_mem hgG, hm]; omega
    have hG' : ∀ g' ∈ G₁', (K₁'.filter (g' ≤ ·)).card < ((compSupport α).filter (g' ≤ ·)).card := by
      intro g' hg'
      rw [Finset.mem_erase] at hg'
      have hgg' : g < g' := lt_of_le_of_ne (hmin g' hg'.2) hg'.1.symm
      have hkg' : k < g' := hkg.trans hgg'
      have hfilt : K₁'.filter (g' ≤ ·) = K₁.filter (g' ≤ ·) := by
        ext r; simp only [Finset.mem_filter, K₁', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hrK⟩, hle⟩
          · exact absurd (hle.trans_lt hgg') (lt_irrefl _)
          · exact ⟨hrK, hle⟩
        · rintro ⟨hrK, hle⟩
          exact ⟨Or.inr ⟨(hkg'.trans_le hle).ne', hrK⟩, hle⟩
      rw [hfilt]; exact hG g' hg'.2
    obtain ⟨γ, hγα, hγ_supp, hreach_γ⟩ := ih K₁' G₁' hdisj' hm' hK' hG'
    have hstep_swap := kKohnertReach_consColZero_of_swap hdisj hgG hmin hkK hkg hMsupp
    rw [← hM'_val] at hstep_swap
    refine ⟨γ, hγα, fun r hr ↦ hγ_supp r fun hr' ↦ hr ?_,
      mem_kKohnertDiagrams_iff.mpr ((mem_kKohnertDiagrams_iff.mp hreach_γ).trans hstep_swap)⟩
    rcases Finset.mem_union.mp hr' with hrK' | hrG'
    · rcases Finset.mem_insert.mp hrK' with rfl | hrK
      · exact Finset.mem_union_right _ hgG
      · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hrK)
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hrG')

end ReverseKKohnert

/-! ### Recursive Characterization of `kKohnertDiagrams` -/

section DescribeKKD

variable {n : ℕ}

private lemma kKohnertDiagrams_consColZero_of_conds {α : Fin n → ℕ} {K₁ G₁ : Finset (Fin n)}
    (hdisj : Disjoint K₁ G₁) {d : DiagramPair n}
    (hK : SubsetBruhatLe K₁ (compSupport α))
    (hG : ∀ g ∈ G₁, (K₁.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card)
    (hd : d ∈ kKohnertDiagrams (peelComp (compMaxBelow α K₁))) :
    DiagramPair.consColZero K₁ G₁ hdisj d ∈ kKohnertDiagrams α := by
  obtain ⟨γ, hγα, _, hmem⟩ := reverseKKohnert_of_conds hdisj hK hG hd
  have hsub : kKohnertDiagrams γ ⊆ kKohnertDiagrams α := ((compBruhatLe_tfae α γ).out 1 3).mp hγα
  exact hsub hmem

private lemma galeNatLe_replCol {i x : ℕ} {C : Finset ℕ}
    (hi : i ∈ C) (hx : x ∉ C) (hxi : x < i) :
    GaleNatLe (insert x (C.erase i)) C := by
  intro m
  by_cases hmx : m ≤ x
  · have hmi : m ≤ i := hmx.trans hxi.le
    have h1 : (insert x (C.erase i)).filter (m ≤ ·) = insert x ((C.filter (m ≤ ·)).erase i) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hyi, hyC⟩, hym⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyi, hyC, hym⟩
      · rintro (rfl | ⟨hyi, hyC, hym⟩)
        · exact ⟨Or.inl rfl, hmx⟩
        · exact ⟨Or.inr ⟨hyi, hyC⟩, hym⟩
    have hx_not : x ∉ (C.filter (m ≤ ·)).erase i :=
      fun h ↦ hx (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    have hi_f : i ∈ C.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hi, hmi⟩
    rw [h1, Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hi_f]
    have := Finset.card_pos.mpr ⟨i, hi_f⟩; omega
  · have hsub : (insert x (C.erase i)).filter (m ≤ ·) ⊆ C.filter (m ≤ ·) := fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hy', hym⟩
      rcases Finset.mem_insert.mp hy' with rfl | hyC
      · exact absurd hym hmx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hyC, hym⟩
    exact Finset.card_le_card hsub

private lemma galeNatLe_replCol_of_notMem {A C : Finset ℕ} {i x : ℕ}
    (hiA : i ∉ A) (hiC : i ∈ C) (hx : x ∉ C) (hxi : x < i)
    (hgap : ∀ y : ℕ, x < y → y < i → y ∈ C) (hGale : GaleNatLe A C) :
    GaleNatLe A (insert x (C.erase i)) := by
  intro m
  by_cases hmx : m ≤ x
  · have hmi : m ≤ i := hmx.trans hxi.le
    have h1 : (insert x (C.erase i)).filter (m ≤ ·) = insert x ((C.filter (m ≤ ·)).erase i) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hyi, hyC⟩, hym⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyi, hyC, hym⟩
      · rintro (rfl | ⟨hyi, hyC, hym⟩)
        · exact ⟨Or.inl rfl, hmx⟩
        · exact ⟨Or.inr ⟨hyi, hyC⟩, hym⟩
    have hx_not : x ∉ (C.filter (m ≤ ·)).erase i :=
      fun h ↦ hx (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    have hi_f : i ∈ C.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hiC, hmi⟩
    rw [h1, Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hi_f]
    have := Finset.card_pos.mpr ⟨i, hi_f⟩
    have := hGale m; omega
  · by_cases hmi : m ≤ i
    · have hx_lt_m : x < m := lt_of_not_ge hmx
      have h1 : (insert x (C.erase i)).filter (m ≤ ·) = (C.filter (m ≤ ·)).erase i := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hyi, hyC⟩, hym⟩
          · exact absurd hym hmx
          · exact ⟨hyi, hyC, hym⟩
        · rintro ⟨hyi, hyC, hym⟩
          exact ⟨Or.inr ⟨hyi, hyC⟩, hym⟩
      have hi_f : i ∈ C.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hiC, hmi⟩
      rw [h1, Finset.card_erase_of_mem hi_f]
      have hsub_C : Finset.Icc m i ⊆ C.filter (m ≤ ·) := fun y hy ↦ by
        rcases Finset.mem_Icc.mp hy with ⟨hmy, hyi⟩
        refine Finset.mem_filter.mpr ⟨?_, hmy⟩
        rcases hyi.eq_or_lt with rfl | hlt
        · exact hiC
        · exact hgap y (hx_lt_m.trans_le hmy) hlt
      have hdisj_C : Disjoint (Finset.Icc m i) (C.filter (i < ·)) :=
        Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
          have := (Finset.mem_Icc.mp hy1).2; have := (Finset.mem_filter.mp hy2).2; omega
      have hunion_C : Finset.Icc m i ∪ C.filter (i < ·) = C.filter (m ≤ ·) := by
        ext y; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro (⟨hmy, hyi⟩ | ⟨hyC, hiy⟩)
          · exact ⟨(Finset.mem_filter.mp (hsub_C (Finset.mem_Icc.mpr ⟨hmy, hyi⟩))).1, hmy⟩
          · exact ⟨hyC, hmi.trans hiy.le⟩
        · rintro ⟨hyC, hmy⟩
          rcases le_or_gt y i with hyi | hiy
          · exact Or.inl ⟨hmy, hyi⟩
          · exact Or.inr ⟨hyC, hiy⟩
      have hcard_C : (C.filter (m ≤ ·)).card = (i + 1 - m) + (C.filter (i < ·)).card := by
        rw [← hunion_C, Finset.card_union_of_disjoint hdisj_C, Nat.card_Icc]
      have hsub_A : A.filter (m ≤ ·) ⊆ Finset.Ico m i ∪ A.filter (i < ·) := fun y hy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨hyA, hmy⟩
        rcases lt_trichotomy y i with hyi | rfl | hiy
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hmy, hyi⟩)
        · exact absurd hyA hiA
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyA, hiy⟩)
      have hcard_A : (A.filter (m ≤ ·)).card ≤ (i - m) + (A.filter (i < ·)).card :=
        (Finset.card_le_card hsub_A).trans
          ((Finset.card_union_le _ _).trans (by rw [Nat.card_Ico]))
      have hG_succ : (A.filter (i < ·)).card ≤ (C.filter (i < ·)).card := by
        simpa only [Nat.succ_le_iff] using hGale (i + 1)
      omega
    · have h1 : (insert x (C.erase i)).filter (m ≤ ·) = C.filter (m ≤ ·) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        have hlt_x : x < m := lt_trans hxi (lt_of_not_ge hmi)
        have hlt_i : i < m := lt_of_not_ge hmi
        constructor
        · rintro ⟨rfl | ⟨_, hyC⟩, hym⟩
          · exact absurd hym hlt_x.not_ge
          · exact ⟨hyC, hym⟩
        · rintro ⟨hyC, hym⟩
          exact ⟨Or.inr ⟨(hlt_i.trans_le hym).ne', hyC⟩, hym⟩
      rw [h1]; exact hGale m

private lemma peelComp_kohnert_step_zero {α : Fin n → ℕ} {K₁ G₁ : Finset (Fin n)}
    (hdisj : Disjoint K₁ G₁) {d : DiagramPair n}
    (hK : SubsetBruhatLe K₁ (compSupport α))
    {i j : Fin n} (htgt : IsKKohnertTarget (DiagramPair.consColZero K₁ G₁ hdisj d) i j 0)
    {γ : Fin n → ℕ} (hγ_le : CompBruhatLe γ (peelComp (compMaxBelow α K₁)))
    (hγi : γ i = 0) :
    CompBruhatLe γ (peelComp (compMaxBelow α (insert j (K₁.erase i)))) := by
  classical
  have hzero := isKKohnertTarget_zero_iff.mp htgt
  rw [colZeroKohnert_consColZero, colZeroGhost_consColZero, shiftLeft_consColZero] at hzero
  rcases hzero with ⟨_, hiK, hji, hjK, _, hbet⟩
  set M₁ := compMaxBelow α K₁
  have hM₁_spec := compMaxBelow_spec_of_subsetBruhatLe hK
  let K₁' := insert j (K₁.erase i)
  have hK' : SubsetBruhatLe K₁' (compSupport α) :=
    (subsetBruhatLe_insert_erase_of_lt hiK hjK hji).trans hK
  let colPool : Finset ℕ → Finset ℕ := fun C ↦ (Finset.range i.1).filter (· ∉ C)
  have hcol_sub : ∀ c₁ c₂ : ℕ, c₁ ≤ c₂ →
      (keyTableau M₁).colSet c₂ ⊆ (keyTableau M₁).colSet c₁ := fun c₁ c₂ hc ↦ by
    intro x hx; rw [colSet_keyTableau, Finset.mem_map] at hx ⊢
    rcases hx with ⟨r, hr, rfl⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt hc (Finset.mem_filter.mp hr).2⟩, rfl⟩
  have hj_not_col : ∀ c : ℕ, j.1 ∉ (keyTableau M₁).colSet c := fun c hjc ↦ by
    have hc0 : j.1 ∈ (keyTableau M₁).colSet 0 := hcol_sub 0 c (Nat.zero_le c) hjc
    rw [colSet_keyTableau_zero, hM₁_spec.2.1, Finset.mem_map] at hc0
    rcases hc0 with ⟨r, hrK, hrej⟩
    exact hjK ((Fin.ext hrej) ▸ hrK)
  have hpool_ne : ∀ c : ℕ, (colPool ((keyTableau M₁).colSet c)).Nonempty := fun c ↦
    ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hj_not_col c⟩⟩
  let replCol : ℕ → Finset ℕ := fun c ↦
    let C := (keyTableau M₁).colSet c
    if i.1 ∈ C then insert ((colPool C).max' (hpool_ne c)) (C.erase i.1) else C
  have hrepl_card : ∀ c : ℕ, (replCol c).card = (keyTableau M₁).shape.colLen c := fun c ↦ by
    rw [← ReverseSemistandardTableau.card_colSet]
    dsimp only [replCol]; split_ifs with hi
    · have hm_mem := Finset.max'_mem (colPool ((keyTableau M₁).colSet c)) (hpool_ne c)
      have hm_not : (colPool ((keyTableau M₁).colSet c)).max' (hpool_ne c) ∉
          (keyTableau M₁).colSet c := (Finset.mem_filter.mp hm_mem).2
      rw [Finset.card_insert_of_notMem (fun hm ↦ hm_not (Finset.mem_of_mem_erase hm)),
        Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i.1, hi⟩; omega
    · rfl
  have hrepl_sub : ∀ c : ℕ, replCol (c + 1) ⊆ replCol c := by
    intro c
    have hsub_orig : (keyTableau M₁).colSet (c + 1) ⊆ (keyTableau M₁).colSet c :=
      hcol_sub c (c + 1) (Nat.le_succ c)
    dsimp only [replCol]
    by_cases hi1 : i.1 ∈ (keyTableau M₁).colSet (c + 1)
    · have hi0 : i.1 ∈ (keyTableau M₁).colSet c := hsub_orig hi1
      rw [ite_eq_left hi1, ite_eq_left hi0]
      set S₁ := colPool ((keyTableau M₁).colSet (c + 1))
      set S₀ := colPool ((keyTableau M₁).colSet c)
      set m₁ := S₁.max' (hpool_ne (c + 1))
      set m₀ := S₀.max' (hpool_ne c)
      have hm₁_lt : m₁ < i.1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S₁ _)).1
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · by_cases hm₀ : m₁ ∈ (keyTableau M₁).colSet c
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hm₁_lt.ne, hm₀⟩)
        · have hm₁_in_S₀ : m₁ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₁_lt, hm₀⟩
          have hS₀_sub : S₀ ⊆ S₁ := fun y hy ↦ let ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
            Finset.mem_filter.mpr ⟨hy1, fun h ↦ hy2 (hsub_orig h)⟩
          have heq : m₁ = m₀ :=
            le_antisymm (Finset.le_max' S₀ m₁ hm₁_in_S₀)
              (Finset.le_max' S₁ m₀ (hS₀_sub (Finset.max'_mem S₀ _)))
          rw [heq]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_erase.mp hx' with ⟨hxi, hxC⟩
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hsub_orig hxC⟩)
    · rw [ite_eq_right hi1]
      split_ifs with hi0
      · intro x hx
        have hne_i : x ≠ i.1 := fun h ↦ hi1 (h ▸ hx)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_i, hsub_orig hx⟩)
      · exact hsub_orig
  let T' : ReverseSemistandardTableau :=
    ReverseSemistandardTableau.ofColSets (keyTableau M₁).shape replCol hrepl_card hrepl_sub
  have hT'_col : ∀ c, T'.colSet c = replCol c :=
    fun c ↦ ReverseSemistandardTableau.colSet_ofColSets _ _ _ _ c
  have hT'_lt : ∀ r c, (r, c) ∈ T'.shape → T'.entry r c < n := fun r c hrc ↦ by
    have hmem : T'.entry r c ∈ T'.colSet c :=
      ReverseSemistandardTableau.mem_colSet_iff.mpr ⟨r, hrc, rfl⟩
    rw [hT'_col c] at hmem
    have hbd : ∀ c' x, x ∈ replCol c' → x < n := fun c' x hx ↦ by
      dsimp only [replCol] at hx
      split_ifs at hx with hi_c
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · set S_c := colPool ((keyTableau M₁).colSet c')
          have hm_lt : S_c.max' (hpool_ne c') < i.1 :=
            Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S_c (hpool_ne c'))).1
          exact hm_lt.trans i.2
        · have hxM : x ∈ (keyTableau M₁).colSet c' := Finset.mem_of_mem_erase hx'
          rcases ReverseSemistandardTableau.mem_colSet_iff.mp hxM with ⟨r₀, hr₀, rfl⟩
          exact rssyt_entry_lt_of_leftKey_le
            (mem_rssytOfComp_iff.mp (keyTableau_mem_rssytOfComp M₁)) hr₀
      · rcases ReverseSemistandardTableau.mem_colSet_iff.mp hx with ⟨r₀, hr₀, rfl⟩
        exact rssyt_entry_lt_of_leftKey_le
          (mem_rssytOfComp_iff.mp (keyTableau_mem_rssytOfComp M₁)) hr₀
    exact hbd c _ hmem
  let σ : Fin n → ℕ := T'.compWeight n
  have hT'_leftKey : T'.leftKey = T' :=
    ReverseSemistandardTableau.leftKey_eq_self_of_nested fun c ↦ by
      rw [hT'_col, hT'_col]; exact hrepl_sub c
  have hT'_eq_key : T' = keyTableau σ := by
    rw [← hT'_leftKey, rssyt_leftKey_eq_keyTableau hT'_lt, hT'_leftKey]
  have hcol_σ : ∀ c, (keyTableau σ).colSet c = replCol c := fun c ↦ by rw [← hT'_eq_key, hT'_col]
  have hcol0_σ : replCol 0 = K₁'.map Fin.valEmbedding := by
    have hi0 : i.1 ∈ (keyTableau M₁).colSet 0 := by
      rw [colSet_keyTableau_zero, hM₁_spec.2.1]; exact Finset.mem_map_of_mem _ hiK
    dsimp only [replCol]; rw [ite_eq_left hi0]
    have hmax0 : (colPool ((keyTableau M₁).colSet 0)).max' (hpool_ne 0) = j.1 := by
      refine le_antisymm ?_ (Finset.le_max' _ j.1
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hj_not_col 0⟩))
      by_contra hgt; push Not at hgt
      set y := (colPool ((keyTableau M₁).colSet 0)).max' (hpool_ne 0)
      have hy_mem := Finset.max'_mem (colPool ((keyTableau M₁).colSet 0)) (hpool_ne 0)
      have hy_lt : y < i.1 := Finset.mem_range.mp (Finset.mem_filter.mp hy_mem).1
      have hy_not : y ∉ (keyTableau M₁).colSet 0 := (Finset.mem_filter.mp hy_mem).2
      have hyK : (⟨y, hy_lt.trans i.2⟩ : Fin n) ∈ K₁ := hbet _ hgt hy_lt
      apply hy_not; rw [colSet_keyTableau_zero, hM₁_spec.2.1]
      exact Finset.mem_map_of_mem _ hyK
    rw [hmax0, colSet_keyTableau_zero, hM₁_spec.2.1]
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Fin.valEmbedding_apply,
      K₁']
    constructor
    · rintro (rfl | ⟨hxi, ⟨r, hrK, rfl⟩⟩)
      · exact ⟨j, Or.inl rfl, rfl⟩
      · exact ⟨r, Or.inr ⟨fun h ↦ hxi (congrArg Fin.val h), hrK⟩, rfl⟩
    · rintro ⟨r, rfl | ⟨hri, hrK⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Fin.val_injective.ne hri, r, hrK, rfl⟩
  have hsupp_σ : compSupport σ = K₁' := by
    have h0 := hcol_σ 0
    rw [colSet_keyTableau_zero, hcol0_σ] at h0
    exact Finset.map_injective Fin.valEmbedding h0
  have hσ_le_M₁ : CompBruhatLe σ M₁ := by
    rw [compBruhatLe_iff_galeNatLe]; intro c
    rw [hcol_σ c]
    refine ⟨by rw [hrepl_card c, ReverseSemistandardTableau.card_colSet], ?_⟩
    dsimp only [replCol]
    split_ifs with hi_c
    · have hm_mem := Finset.max'_mem (colPool ((keyTableau M₁).colSet c)) (hpool_ne c)
      exact galeNatLe_replCol hi_c (Finset.mem_filter.mp hm_mem).2
        (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    · exact galeNatLe_refl _
  have hσ_le_M' : CompBruhatLe σ (compMaxBelow α K₁') :=
    (compMaxBelow_spec_of_subsetBruhatLe hK').2.2 σ (hσ_le_M₁.trans hM₁_spec.1) hsupp_σ.subset
  have hγ_le_peel_σ : CompBruhatLe γ (peelComp σ) := by
    rw [compBruhatLe_iff_galeNatLe]; intro c
    have hγM₁ := (compBruhatLe_iff_galeNatLe.mp hγ_le) c
    rw [colSet_keyTableau_peelComp, hcol_σ (c + 1)]
    rw [colSet_keyTableau_peelComp] at hγM₁
    have hcard_eq : ((keyTableau γ).colSet c).card = (replCol (c + 1)).card := by
      rw [hγM₁.1, hrepl_card (c + 1), ReverseSemistandardTableau.card_colSet]
    refine ⟨hcard_eq, ?_⟩
    dsimp only [replCol]
    split_ifs with hi_c1
    · have hm_mem := Finset.max'_mem (colPool ((keyTableau M₁).colSet (c + 1))) (hpool_ne (c + 1))
      have hi_not_γ : i.1 ∉ (keyTableau γ).colSet c := fun h ↦ by
        rw [colSet_keyTableau, Finset.mem_map] at h
        rcases h with ⟨r, hr, hri⟩
        have hr_eq : r = i := Fin.ext hri
        have hc_lt := (Finset.mem_filter.mp hr).2
        rw [hr_eq, hγi] at hc_lt; omega
      have hgap : ∀ y : ℕ,
          (colPool ((keyTableau M₁).colSet (c + 1))).max' (hpool_ne (c + 1)) < y → y < i.1 →
          y ∈ (keyTableau M₁).colSet (c + 1) := fun y hmy hyi ↦ by
        by_contra hy_not
        have hy_pool : y ∈ colPool ((keyTableau M₁).colSet (c + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hyi, hy_not⟩
        exact not_le_of_gt hmy (Finset.le_max' _ y hy_pool)
      exact galeNatLe_replCol_of_notMem hi_not_γ hi_c1 (Finset.mem_filter.mp hm_mem).2
        (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1) hgap hγM₁.2
    · exact hγM₁.2
  exact hγ_le_peel_σ.trans hσ_le_M'.peelComp

/-- Every `D ∈ kKohnertDiagrams α` satisfies the column-`0` Bruhat bound, ghost suffix-count
inequality, and peeled-tail membership condition. -/
theorem conds_of_mem_kKohnertDiagrams :
    ∀ (M : ℕ) (α : Fin n → ℕ), (∀ i : Fin n, α i ≤ M) →
      ∀ D ∈ kKohnertDiagrams α,
        SubsetBruhatLe D.colZeroKohnert (compSupport α) ∧
        (∀ g ∈ D.colZeroGhost,
          (D.colZeroKohnert.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card) ∧
        D.shiftLeft ∈ kKohnertDiagrams (peelComp (compMaxBelow α D.colZeroKohnert))
  | 0, α, hM, D, hD => by
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hM i)
    subst hα0
    have hα_anti : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
    rw [kKohnertDiagrams_of_antitone hα_anti, Finset.mem_singleton] at hD
    subst hD
    have hK0 : SubsetBruhatLe (keyDiagramPair (0 : Fin n → ℕ)).colZeroKohnert (compSupport 0) := by
      rw [colZeroKohnert_keyDiagramPair, compSupport_def]
      exact subsetBruhatLe_refl _
    have hM0 : compMaxBelow (0 : Fin n → ℕ) ∅ = 0 := by
      have hspec := compMaxBelow_spec_of_subsetBruhatLe
        (show SubsetBruhatLe ∅ (compSupport (0 : Fin n → ℕ)) by
          rw [compSupport_def]; simp [subsetBruhatLe_refl])
      ext i; by_contra hne
      have : i ∈ compSupport (compMaxBelow (0 : Fin n → ℕ) ∅) :=
        mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne)
      rw [hspec.2.1] at this; exact Finset.notMem_empty _ this
    refine ⟨hK0, fun g hg ↦ ?_, ?_⟩
    · simp [colZeroGhost_keyDiagramPair] at hg
    · rw [colZeroKohnert_keyDiagramPair]
      have hemp : (Finset.univ.filter fun r : Fin n ↦ 0 < (0 : Fin n → ℕ) r) = ∅ := by simp
      rw [hemp, hM0]
      have hpeel0 : peelComp (0 : Fin n → ℕ) = 0 := by ext i; simp
      rw [shiftLeft_keyDiagramPair,
        show (fun r : Fin n ↦ (0 : Fin n → ℕ) r - 1) = (0 : Fin n → ℕ) by ext; simp, hpeel0]
      exact keyDiagramPair_mem_kKohnertDiagrams _
  | m + 1, α, hM, D, hD => by
    have hreach := mem_kKohnertDiagrams_iff.mp hD
    clear hD
    induction hreach with
    | refl =>
      have hsupp : (keyDiagramPair α).colZeroKohnert = compSupport α := by
        rw [colZeroKohnert_keyDiagramPair, compSupport_def]
      have hM_eq : compMaxBelow α (compSupport α) = α := by
        have hspec := compMaxBelow_spec_of_subsetBruhatLe (subsetBruhatLe_refl (compSupport α))
        exact compBruhatLe_antisymm hspec.1 (hspec.2.2 α (compBruhatLe_refl α) Finset.Subset.rfl)
      refine ⟨hsupp ▸ subsetBruhatLe_refl _, fun g hg ↦ ?_, ?_⟩
      · simp [colZeroGhost_keyDiagramPair] at hg
      · rw [hsupp, hM_eq, shiftLeft_keyDiagramPair]
        exact keyDiagramPair_mem_kKohnertDiagrams _
    | @tail D D' _ hstep ih =>
      rcases ih with ⟨hK_D, hG_D, hd_D⟩
      rcases hstep with ⟨r, r', c, htgt, hcase⟩
      cases c with
      | succ c' =>
        have htgt' := isKKohnertTarget_succ_iff.mp htgt
        have hstep' : KKohnertStep D.shiftLeft D'.shiftLeft := by
          rcases hcase with rfl | rfl
          · refine ⟨r, r', c', htgt', Or.inl (DiagramPair.ext ?_ ?_)⟩
            · simp only [shiftLeft_kohnert, kKohnertMovePure_kohnert]
              ext ⟨x, y⟩; simp only [mem_shiftDiagramLeft_iff, mem_kohnertMove_iff, Prod.mk.injEq]
              grind
            · simp [shiftLeft_ghost, kKohnertMovePure_ghost]
          · refine ⟨r, r', c', htgt', Or.inr (DiagramPair.ext ?_ ?_)⟩
            · simp only [shiftLeft_kohnert, kKohnertMoveGhost_kohnert]
              ext ⟨x, y⟩; simp only [mem_shiftDiagramLeft_iff, mem_kohnertMove_iff, Prod.mk.injEq]
              grind
            · simp only [shiftLeft_ghost, kKohnertMoveGhost_ghost]
              ext ⟨x, y⟩; simp only [mem_shiftDiagramLeft_iff, Finset.mem_insert, Prod.mk.injEq]
              grind
        have hcolK : D'.colZeroKohnert = D.colZeroKohnert := by
          rcases hcase with rfl | rfl <;> ext x <;>
            simp [mem_colZeroKohnert_iff, kKohnertMovePure_kohnert, kKohnertMoveGhost_kohnert,
              mem_kohnertMove_iff]
        have hcolG : D'.colZeroGhost = D.colZeroGhost := by
          rcases hcase with rfl | rfl <;> ext x <;>
            simp [mem_colZeroGhost_iff, kKohnertMovePure_ghost, kKohnertMoveGhost_ghost]
        rw [hcolK, hcolG]
        exact ⟨hK_D, hG_D, mem_kKohnertDiagrams_of_kKohnertStep hd_D hstep'⟩
      | zero =>
        have hzero := isKKohnertTarget_zero_iff.mp htgt
        rcases hzero with ⟨hempty_D, hr_D, hr'r, hr'K, _, _⟩
        have hcolK : D'.colZeroKohnert = insert r' (D.colZeroKohnert.erase r) := by
          rcases hcase with rfl | rfl <;> ext x <;>
            simp only [mem_colZeroKohnert_iff, kKohnertMovePure_kohnert, kKohnertMoveGhost_kohnert,
              mem_kohnertMove_iff, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, and_true] <;>
            grind
        have hshift_eq : D'.shiftLeft = D.shiftLeft := by
          rcases hcase with rfl | rfl <;> refine DiagramPair.ext ?_ ?_ <;>
            ext ⟨x, y⟩ <;> simp [shiftLeft_kohnert, shiftLeft_ghost, kKohnertMovePure_kohnert,
              kKohnertMovePure_ghost, kKohnertMoveGhost_kohnert, kKohnertMoveGhost_ghost,
              mem_kohnertMove_iff]
        have hK_D' : SubsetBruhatLe D'.colZeroKohnert (compSupport α) :=
          hcolK ▸ (subsetBruhatLe_insert_erase_of_lt hr_D hr'K hr'r).trans hK_D
        have hG_D' : ∀ g ∈ D'.colZeroGhost,
            (D'.colZeroKohnert.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card := by
          have hstep_gale : ∀ g : Fin n,
              (D'.colZeroKohnert.filter (g ≤ ·)).card ≤ (D.colZeroKohnert.filter (g ≤ ·)).card :=
            fun g ↦ (subsetBruhatLe_iff_galeSetLe.mp
              (hcolK ▸ subsetBruhatLe_insert_erase_of_lt hr_D hr'K hr'r)).2 g
          rcases hcase with rfl | rfl
          · have hcolG : (kKohnertMovePure D r r' 0 htgt).colZeroGhost = D.colZeroGhost := by
              ext x; simp [mem_colZeroGhost_iff, kKohnertMovePure_ghost]
            rw [hcolG]
            exact fun g hg ↦ lt_of_le_of_lt (hstep_gale g) (hG_D g hg)
          · have hcolG : (kKohnertMoveGhost D r r' 0 htgt).colZeroGhost =
                insert r D.colZeroGhost := by
              ext x; simp [mem_colZeroGhost_iff, kKohnertMoveGhost_ghost, Finset.mem_insert]
            rw [hcolG]; intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg'
            · have hle_α : (D.colZeroKohnert.filter (g ≤ ·)).card ≤
                  ((compSupport α).filter (g ≤ ·)).card :=
                (subsetBruhatLe_iff_galeSetLe.mp hK_D).2 g
              have hfilt_eq : (insert r' (D.colZeroKohnert.erase g)).filter (g ≤ ·) =
                  (D.colZeroKohnert.filter (g ≤ ·)).erase g := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨rfl | ⟨hx1, hx2⟩, hxg⟩
                  · exact absurd (hxg.trans_lt hr'r) (lt_irrefl _)
                  · exact ⟨hx1, hx2, hxg⟩
                · rintro ⟨hx1, hx2, hxg⟩
                  exact ⟨Or.inr ⟨hx1, hx2⟩, hxg⟩
              have hg_in : g ∈ D.colZeroKohnert.filter (g ≤ ·) :=
                Finset.mem_filter.mpr ⟨hr_D, le_rfl⟩
              rw [hcolK, hfilt_eq, Finset.card_erase_of_mem hg_in]
              have := Finset.card_pos.mpr ⟨g, hg_in⟩
              omega
            · exact lt_of_le_of_lt (hstep_gale g) (hG_D g hg')
        have hpeel_le : ∀ x : Fin n, peelComp (compMaxBelow α D.colZeroKohnert) x ≤ m :=
          peelComp_compMaxBelow_le_of_le_succ hM hK_D
        obtain ⟨hd_K, hd_G, hd_sh⟩ :=
          conds_of_mem_kKohnertDiagrams m (peelComp (compMaxBelow α D.colZeroKohnert))
            hpeel_le D.shiftLeft hd_D
        have hd_eq : DiagramPair.consColZero D.shiftLeft.colZeroKohnert D.shiftLeft.colZeroGhost
            D.shiftLeft.disjoint_colZero D.shiftLeft.shiftLeft = D.shiftLeft :=
          consColZero_shiftLeft D.shiftLeft
        obtain ⟨γ, hγ_le, hγ_supp, hγ_mem⟩ :=
          reverseKKohnert_of_conds D.shiftLeft.disjoint_colZero hd_K hd_G hd_sh
        rw [consColZero_shiftLeft] at hγ_mem
        have hγr : γ r = 0 := hγ_supp r fun hmem ↦ by
          rcases Finset.mem_union.mp hmem with hk | hg
          · exact hempty_D 0 (D.shiftLeft.kohnert_subset_cells (mem_colZeroKohnert_iff.mp hk))
          · exact hempty_D 0 (D.shiftLeft.ghost_subset_cells (mem_colZeroGhost_iff.mp hg))
        have htgt_cons : IsKKohnertTarget
            (DiagramPair.consColZero D.colZeroKohnert D.colZeroGhost D.disjoint_colZero
              D.shiftLeft) r r' 0 := by
          rwa [consColZero_shiftLeft]
        have hγ_le' := peelComp_kohnert_step_zero D.disjoint_colZero hK_D htgt_cons hγ_le hγr
        rw [← hcolK] at hγ_le'
        have hsub : kKohnertDiagrams γ ⊆
            kKohnertDiagrams (peelComp (compMaxBelow α D'.colZeroKohnert)) :=
          ((compBruhatLe_tfae _ γ).out 1 3).mp hγ_le'
        rw [hshift_eq]
        exact ⟨hK_D', hG_D', hsub hγ_mem⟩

/-- Recursive column-`0` characterization of `kKohnertDiagrams α` on `DiagramPair.consColZero`:
`(K₁, G₁, d) ∈ kKohnertDiagrams α` iff `SubsetBruhatLe K₁ (compSupport α)`, every `g ∈ G₁`
satisfies `|(K₁).filter (g ≤ ·)| < |(compSupport α).filter (g ≤ ·)|`, and
`d ∈ kKohnertDiagrams (peelComp (compMaxBelow α K₁))`. -/
theorem mem_kKohnertDiagrams_consColZero_iff {α : Fin n → ℕ} {K₁ G₁ : Finset (Fin n)}
    (hdisj : Disjoint K₁ G₁) (d : DiagramPair n) :
    DiagramPair.consColZero K₁ G₁ hdisj d ∈ kKohnertDiagrams α ↔
      SubsetBruhatLe K₁ (compSupport α) ∧
      (∀ g ∈ G₁, (K₁.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card) ∧
      d ∈ kKohnertDiagrams (peelComp (compMaxBelow α K₁)) := by
  constructor
  · intro hmem
    have hconds := conds_of_mem_kKohnertDiagrams (Finset.univ.sup α) α
      (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) _ hmem
    simpa only [colZeroKohnert_consColZero, colZeroGhost_consColZero, shiftLeft_consColZero]
      using hconds
  · rintro ⟨hK, hG, hd⟩
    exact kKohnertDiagrams_consColZero_of_conds hdisj hK hG hd

/-- Recursive column-peeling characterization of `D ∈ kKohnertDiagrams α` for arbitrary
`D : DiagramPair n`. -/
theorem mem_kKohnertDiagrams_iff_peel {α : Fin n → ℕ} {D : DiagramPair n} :
    D ∈ kKohnertDiagrams α ↔
      SubsetBruhatLe D.colZeroKohnert (compSupport α) ∧
      (∀ g ∈ D.colZeroGhost,
        (D.colZeroKohnert.filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card) ∧
      D.shiftLeft ∈ kKohnertDiagrams (peelComp (compMaxBelow α D.colZeroKohnert)) := by
  conv_lhs => rw [← consColZero_shiftLeft D]
  exact mem_kKohnertDiagrams_consColZero_iff D.disjoint_colZero D.shiftLeft

/-- Recursive characterization of `kohnertDiagrams α` on `consDiagramColZero K₁ d`. -/
theorem mem_kohnertDiagrams_consColZero_iff {α : Fin n → ℕ} (K₁ : Finset (Fin n)) (d : Diagram n) :
    consDiagramColZero K₁ d ∈ kohnertDiagrams α ↔
      SubsetBruhatLe K₁ (compSupport α) ∧
      d ∈ kohnertDiagrams (peelComp (compMaxBelow α K₁)) := by
  rw [← ofDiagram_mem_kKohnertDiagrams_iff]
  have heq : DiagramPair.ofDiagram (consDiagramColZero K₁ d) =
      DiagramPair.consColZero K₁ ∅ (Finset.disjoint_empty_right K₁) (DiagramPair.ofDiagram d) := by
    refine DiagramPair.ext (by simp [consColZero_kohnert]) ?_
    ext ⟨r, c⟩; cases c <;> simp [consColZero_ghost]
  rw [heq, mem_kKohnertDiagrams_consColZero_iff, ofDiagram_mem_kKohnertDiagrams_iff]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]

/-- Recursive characterization of `kohnertDiagrams α` for arbitrary `D : Diagram n`. -/
theorem mem_kohnertDiagrams_iff_peel {α : Fin n → ℕ} {D : Diagram n} :
    D ∈ kohnertDiagrams α ↔
      SubsetBruhatLe (diagramColSet D 0) (compSupport α) ∧
      shiftDiagramLeft D ∈ kohnertDiagrams (peelComp (compMaxBelow α (diagramColSet D 0))) := by
  conv_lhs => rw [← consDiagramColZero_diagramColSet_shiftDiagramLeft D]
  exact mem_kohnertDiagrams_consColZero_iff (diagramColSet D 0) (shiftDiagramLeft D)

end DescribeKKD

end Papers.arxiv_2206_08993

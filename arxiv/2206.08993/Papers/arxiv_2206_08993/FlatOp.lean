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

public import Papers.arxiv_2206_08993.SharpOp

/-!
# The Flat Operator and Iterated Sharp/Flat Sequences on Kohnert Diagrams

This module formalizes the $\flat_k$ operator, sharp/flat duality, and iterated $\sharp$/$\flat$
reversal lemmas from Section 6 (*Two operators on Kohnert diagrams*)
of Jianping Pan and Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued
tableaux* (`arXiv:2206.08993`, `main.tex`, lines 2521–2894).

## Main declarations

- `flatCandidates`, `flatOp`, `flatOp_eq_some_iff`, `flatOp_of_sharpOp`, `sharpOp_of_flatOp`,
  `isSome_flatOp_iff`, `flatOp_comm_of_gt_lt`: computable $\flat_k$ operator, partial-inverse
  duality with $\sharp_g$, exact well-definedness, and conditional commutativity.
- `sharpList`, `flatList`, `sharpList_colZero_properties`, `flatList_colZero_properties`,
  `flatList_after_sharpList`, `sharpList_after_flatList`: iterated $\sharp$ and $\flat$ sequences
  and their sorted-output reversal theorems.

## Source correspondence

Complete coverage of Subsections 6.3–6.4 (`\label{section.flat.sharp}`, lines 2521–2894) of
`main.tex` inside `namespace Papers.arxiv_2206_08993`:
- Definition of $\flat_k$ (lines 2525–2536): `flatOp`, `flatOp_eq_some_iff`.
- `\label{L: sharp and flat are inverses}` (lines 2538–2562): `flatOp_of_sharpOp`,
  `sharpOp_of_flatOp`.
- `\label{L: flat well-defined}` (lines 2567–2637): `isSome_flatOp_iff`.
- `\label{L: flat commute}` (lines 2704–2723): `flatOp_comm_of_gt_lt`.
- `\label{L: many flat after many sharp}` (lines 2734–2779): `flatList_after_sharpList`.
- `\label{L: many sharp after many flat}` (lines 2872–2893): `sharpList_after_flatList`.

## Formalization Notes

Line 2534 of `main.tex` contains a typographical slip writing $\flat_k(D) := (D', k)$ instead
of $\flat_k(D) := (D', g)$; every subsequent statement (`\label{L: sharp and flat are inverses}` at
line 2546, `\label{L: flat well-defined}` at line 2581, `\label{L: flat commute}` at line 2708) and
worked example uses $(D', g)$ (witnessed in `flatOp_line2534_second_component_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### The $\flat_k$ Operator, Partial Inverses, Well-Definedness, and Commutativity -/

section FlatOp

variable {n : ℕ}

/-- The candidate row set
`{g ∈ diagramColSet D 0 | k ≤ g ∧ replaceColZero D g k ∈ kohnertDiagrams α}` checked computably via
`(kohnertLabel α _).isSome`. -/
def flatCandidates (α : Fin n → ℕ) (k : Fin n) (D : Diagram n) : Finset (Fin n) :=
  (diagramColSet D 0).filter fun g ↦ k ≤ g ∧ (kohnertLabel α (replaceColZero D g k)).isSome

/-- Defining equation for `flatCandidates`. -/
theorem flatCandidates_def (α : Fin n → ℕ) (k : Fin n) (D : Diagram n) :
    flatCandidates α k D =
      (diagramColSet D 0).filter fun g ↦
        k ≤ g ∧ (kohnertLabel α (replaceColZero D g k)).isSome := rfl

@[simp, grind =]
lemma mem_flatCandidates_iff {α : Fin n → ℕ} {k : Fin n} {D : Diagram n} {g : Fin n} :
    g ∈ flatCandidates α k D ↔
      g ∈ diagramColSet D 0 ∧ k ≤ g ∧ replaceColZero D g k ∈ kohnertDiagrams α := by
  simp [flatCandidates_def]

/-- The $\flat_k$ operator on Kohnert diagrams of weak composition `α`. For `D ∈ kohnertDiagrams α`,
finds the smallest `g ∈ diagramColSet D 0` with `k ≤ g` such that `replaceColZero D g k` remains in
`kohnertDiagrams α`, returning `some (replaceColZero D g k, g)` if such `g` exists and `none`
otherwise. -/
def flatOp (α : Fin n → ℕ) (k : Fin n) (D : Diagram n) : Option (Diagram n × Fin n) :=
  if (kohnertLabel α D).isSome then
    let S := flatCandidates α k D
    if h : S.Nonempty then
      let g := S.min' h
      some (replaceColZero D g k, g)
    else
      none
  else
    none

/-- Defining equation for `flatOp`. -/
theorem flatOp_def (α : Fin n → ℕ) (k : Fin n) (D : Diagram n) :
    flatOp α k D =
      if (kohnertLabel α D).isSome then
        let S := flatCandidates α k D
        if h : S.Nonempty then
          let g := S.min' h
          some (replaceColZero D g k, g)
        else
          none
      else
        none := rfl

/-- Exact characterization of `flatOp α k D = some (D', g)`: `D` and `D' = replaceColZero D g k`
both belong to `kohnertDiagrams α`, `g ∈ diagramColSet D 0` satisfies `k ≤ g`, and `g` is the
smallest such row in `diagramColSet D 0`. -/
theorem flatOp_eq_some_iff {α : Fin n → ℕ} {k : Fin n} {D D' : Diagram n} {g : Fin n} :
    flatOp α k D = some (D', g) ↔
      D ∈ kohnertDiagrams α ∧ g ∈ diagramColSet D 0 ∧ k ≤ g ∧ D' = replaceColZero D g k ∧
        D' ∈ kohnertDiagrams α ∧
        ∀ r ∈ diagramColSet D 0, k ≤ r → r < g → replaceColZero D r k ∉ kohnertDiagrams α := by
  rw [flatOp_def, extremal_op_eq_some_iff (S := flatCandidates α k D) (D := D) (D' := D')
    (x := k) (y := g) (Rel := (· > ·)) (pick := Finset.min' _)
    (fun h ↦ Finset.min'_mem _ h) (fun h r hr ↦ not_lt_of_ge (Finset.min'_le _ r hr))
    (fun a b h1 h2 ↦ le_antisymm (le_of_not_gt h1) (le_of_not_gt h2))
    (fun r ↦ by simpa only [not_lt] using mem_flatCandidates_iff)]
  simp only [not_lt, gt_iff_lt]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h r hr h1 h2 ↦ h r hr h2 h1, fun h r hr h1 h2 ↦ h r hr h2 h1⟩

/-- If `D ∈ kohnertDiagrams α` and `k ∈ diagramColSet D 0`, then `flatOp α k D = some (D, k)`. -/
theorem flatOp_of_mem_colZero {α : Fin n → ℕ} {k : Fin n} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (hk : k ∈ diagramColSet D 0) :
    flatOp α k D = some (D, k) :=
  flatOp_eq_some_iff.mpr ⟨hD, hk, le_rfl, (replaceColZero_self hk).symm, hD,
    fun _ _ hle hlt ↦ absurd (lt_of_le_of_lt hle hlt) (lt_irrefl k)⟩

/-- If `flatOp α k D = some (D', g)` and `k ∉ diagramColSet D 0`, then `k < g` and
`g ∉ diagramColSet D' 0`. -/
theorem lt_and_notMem_colZero_of_flatOp {α : Fin n → ℕ} {k : Fin n} {D D' : Diagram n}
    {g : Fin n} (h : flatOp α k D = some (D', g)) (hk : k ∉ diagramColSet D 0) :
    k < g ∧ g ∉ diagramColSet D' 0 := by
  rcases flatOp_eq_some_iff.mp h with ⟨_, hgD, hkg, rfl, _, _⟩
  have hne : k ≠ g := fun heq ↦ hk (heq ▸ hgD)
  exact ⟨lt_of_le_of_ne hkg hne, by simp [hne.symm]⟩

private lemma replaceColZero_chain_swap {D : Diagram n} {a b r : Fin n}
    (ha : a ∈ diagramColSet D 0) (hb : b ∉ diagramColSet D 0) (har : a ≠ r) (hbr : b ≠ r) :
    replaceColZero (replaceColZero D a b) r a = replaceColZero D r b := by
  ext ⟨x, c⟩
  cases c with
  | zero =>
    have ha0 : (a, 0) ∈ D := mem_diagramColSet_iff.mp ha
    have hb0 : (b, 0) ∉ D := mt mem_diagramColSet_iff.mpr hb
    simp only [mem_replaceColZero_zero]; grind
  | succ _ => simp

/-- Partial-inverse property from `sharpOp` to `flatOp`: if `sharpOp α g D = some (D', k)`,
then `flatOp α k D' = some (D, g)`. -/
theorem flatOp_of_sharpOp {α : Fin n → ℕ} {g k : Fin n} {D D' : Diagram n}
    (h : sharpOp α g D = some (D', k)) :
    flatOp α k D' = some (D, g) := by
  rcases sharpOp_eq_some_iff.mp h with ⟨hD, hkD, hkg, hD'_eq, hD', hmax⟩
  by_cases hgD : g ∈ diagramColSet D 0
  · rw [sharpOp_of_mem_colZero hD hgD, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact flatOp_of_mem_colZero hD hgD
  · subst hD'_eq
    refine flatOp_eq_some_iff.mpr ⟨hD', by simp, hkg, (replaceColZero_cancel hkD hgD).symm, hD,
      fun r hrD' hkr hrg ↦ ?_⟩
    rw [diagramColSet_replaceColZero_zero, Finset.mem_insert, Finset.mem_erase] at hrD'
    rcases hrD' with rfl | ⟨hrk, hrD⟩
    · exact absurd hrg (lt_irrefl _)
    · rw [replaceColZero_chain_swap hkD hgD hrk.symm hrg.ne']
      exact hmax r hrD (lt_of_le_of_ne hkr hrk.symm) hrg.le

/-- Partial-inverse property from `flatOp` to `sharpOp`: if `flatOp α k D = some (D', g)`,
then `sharpOp α g D' = some (D, k)`. -/
theorem sharpOp_of_flatOp {α : Fin n → ℕ} {k g : Fin n} {D D' : Diagram n}
    (h : flatOp α k D = some (D', g)) :
    sharpOp α g D' = some (D, k) := by
  rcases flatOp_eq_some_iff.mp h with ⟨hD, hgD, hkg, hD'_eq, hD', hmin⟩
  by_cases hkD : k ∈ diagramColSet D 0
  · rw [flatOp_of_mem_colZero hD hkD, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact sharpOp_of_mem_colZero hD hkD
  · subst hD'_eq
    refine sharpOp_eq_some_iff.mpr ⟨hD', by simp, hkg, (replaceColZero_cancel hgD hkD).symm, hD,
      fun r hrD' hkr hrg ↦ ?_⟩
    rw [diagramColSet_replaceColZero_zero, Finset.mem_insert, Finset.mem_erase] at hrD'
    rcases hrD' with rfl | ⟨hrg_ne, hrD⟩
    · exact absurd hkr (lt_irrefl _)
    · rw [replaceColZero_chain_swap hgD hkD hrg_ne.symm hkr.ne]
      exact hmin r hrD hkr.le (lt_of_le_of_ne hrg hrg_ne)

/-- Exact well-definedness criterion for `flatOp`: for
`D ∈ kohnertDiagrams α`, `(flatOp α k D).isSome` holds if and only if either
`k ∈ diagramColSet D 0` or column `0` of `D` has strictly more cells strictly above row `k` than
column `1` of `D` does. -/
theorem isSome_flatOp_iff {α : Fin n → ℕ} {k : Fin n} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    (flatOp α k D).isSome ↔
      k ∈ diagramColSet D 0 ∨
        ((diagramColSet D 1).filter (k < ·)).card <
          ((diagramColSet D 0).filter (k < ·)).card := by
  constructor
  · intro hs
    by_cases hkD : k ∈ diagramColSet D 0
    · exact Or.inl hkD
    · right
      rcases Option.isSome_iff_exists.mp hs with ⟨⟨D', g⟩, hflat⟩
      rcases flatOp_eq_some_iff.mp hflat with ⟨_, hgD, hkg, rfl, hD', _⟩
      have hkg_lt : k < g := lt_of_le_of_ne hkg (fun heq ↦ hkD (heq ▸ hgD))
      set T' := kohnertDiagramsEquivKohnertTableaux α ⟨replaceColZero D g k, hD'⟩
      have hT'_diag : T'.diagram = replaceColZero D g k :=
        kohnertDiagramsEquivKohnertTableaux_apply_diagram α _
      have hle : ((diagramColSet D 1).filter (k < ·)).card ≤
          ((diagramColSet (replaceColZero D g k) 0).filter (k < ·)).card := by
        simpa [hT'_diag] using T'.card_diagramColSet_succ_filter_gt_le 0 k
      have herase : (diagramColSet (replaceColZero D g k) 0).filter (k < ·) =
          ((diagramColSet D 0).filter (k < ·)).erase g := by
        ext r; simp only [diagramColSet_replaceColZero_zero, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_erase]
        exact ⟨fun ⟨h, hkr⟩ ↦ let ⟨h1, h2⟩ := h.resolve_left (fun hrk ↦ hkr.ne' hrk)
          ⟨h1, h2, hkr⟩, fun ⟨hrg, hrD, hkr⟩ ↦ ⟨Or.inr ⟨hrg, hrD⟩, hkr⟩⟩
      have hg_filt : g ∈ (diagramColSet D 0).filter (k < ·) := Finset.mem_filter.mpr ⟨hgD, hkg_lt⟩
      rw [herase, Finset.card_erase_of_mem hg_filt] at hle
      have hpos : 0 < ((diagramColSet D 0).filter (k < ·)).card :=
        Finset.card_pos.mpr ⟨g, hg_filt⟩
      omega
  · rintro (hkD | hlt_card)
    · rw [flatOp_of_mem_colZero hD hkD]; rfl
    · by_cases hkD : k ∈ diagramColSet D 0
      · rw [flatOp_of_mem_colZero hD hkD]; rfl
      · set T := kohnertDiagramsEquivKohnertTableaux α ⟨D, hD⟩
        have hTD : T.diagram = D := kohnertDiagramsEquivKohnertTableaux_apply_diagram α ⟨D, hD⟩
        let CandRows : Finset (Fin n) := (diagramColSet D 0).filter fun r ↦
          k < r ∧ ∀ m : Fin n, T.label r 0 = some m → ∀ r' : Fin n, k < r' → T.label r' 1 ≠ some m
        have hCandRows_ne : CandRows.Nonempty := by
          let A0 := Finset.univ.filter fun i : Fin n ↦
            0 < α i ∧ T.placement i 0 ∈ (diagramColSet D 0).filter (k < ·)
          let A1 := Finset.univ.filter fun i : Fin n ↦
            1 < α i ∧ T.placement i 1 ∈ (diagramColSet D 1).filter (k < ·)
          have hcard0 : A0.card = ((diagramColSet D 0).filter (k < ·)).card :=
            card_placement_preimage_eq T (hTD ▸ Finset.filter_subset _ _)
          have hcard1 : A1.card = ((diagramColSet D 1).filter (k < ·)).card :=
            card_placement_preimage_eq T (hTD ▸ Finset.filter_subset _ _)
          have hnot_sub : ¬ A0 ⊆ A1 := fun hsub ↦
            not_le_of_gt (by rwa [← hcard1, ← hcard0] at hlt_card) (Finset.card_le_card hsub)
          rcases Finset.not_subset.mp hnot_sub with ⟨m, hm0, hm1⟩
          rcases (Finset.mem_filter.mp hm0).2 with ⟨hm_pos, hm_pl0⟩
          rcases Finset.mem_filter.mp hm_pl0 with ⟨hplD, hkm⟩
          refine ⟨T.placement m 0, Finset.mem_filter.mpr ⟨hplD, hkm, fun m' hm' r' hkr' hl1 ↦ ?_⟩⟩
          obtain rfl : m' = m := Option.some.inj (hm'.symm.trans (T.label_placement_of_lt hm_pos))
          have hpl1 := (T.placement_eq_iff (T.lt_apply_of_label_eq_some hl1)).mpr hl1
          exact hm1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.lt_apply_of_label_eq_some hl1,
            Finset.mem_filter.mpr ⟨hpl1 ▸ hTD ▸ mem_diagramColSet_iff.mpr
              (T.mem_diagram_of_label_eq_some hl1), hpl1.symm ▸ hkr'⟩⟩)
        let rm := CandRows.min' hCandRows_ne
        rcases Finset.mem_filter.mp (Finset.min'_mem CandRows hCandRows_ne) with
          ⟨hrmD, hk_rm, hrm_no1⟩
        obtain ⟨m, hrm_lbl⟩ := label_of_colZero hD hrmD
        obtain ⟨h1, h2, h3, h4⟩ := moveColZeroCell_first_three T (hTD ▸ hrmD) (hTD ▸ hkD) hrm_lbl
          (hk_rm.le.trans (T.entry_ge_row hrm_lbl))
          (fun r' hl1 ↦ le_of_not_gt fun hgt ↦ hrm_no1 m hrm_lbl r' hgt hl1)
        let T_flat : KohnertTableau α :=
          { diagram := replaceColZero T.diagram rm k
            label := moveColZeroCell T.label rm k m
            isSome_iff' := h1, col_content' := h2, entry_ge_row' := h3, row_weak_col' := h4
            inversion_above' := fun r₁ r₂ c i j hij hr21 hl₁ hl₂ ↦ by
              cases c with
              | zero =>
                have hrmk : rm ≠ k := hk_rm.ne'
                rcases moveColZeroCell_cases hrmk hl₂ with ⟨h2k, rfl⟩ | ⟨h2k, _, hl2⟩
                · rcases moveColZeroCell_cases hrmk hl₁ with ⟨h1k, _⟩ | ⟨_, _, hl1⟩
                  · exact absurd (h1k.trans h2k.symm) hr21.ne'
                  · rcases lt_trichotomy r₁ rm with hr₁_lt | hr₁_eq | hr₁_gt
                    · by_cases hno : ∃ r' : Fin n, r₂ < r' ∧ T.label r' 1 = some i
                      · exact hno
                      · refine absurd (Finset.min'_le CandRows r₁ (Finset.mem_filter.mpr
                          ⟨mem_colZero_of_label hTD hl1, h2k ▸ hr21, fun m' hm' r' hkr' hl1' ↦ ?_⟩))
                          (not_le_of_gt hr₁_lt)
                        obtain rfl : m' = i := Option.some.inj (hm'.symm.trans hl1)
                        exact hno ⟨r', h2k ▸ hkr', hl1'⟩
                    · exact absurd (Option.some.inj ((hr₁_eq ▸ hl1).symm.trans hrm_lbl)) hij.ne
                    · rcases T.inversion_above hij hr₁_gt hl1 hrm_lbl with ⟨r', hr', hl1'⟩
                      exact ⟨r', (h2k ▸ hk_rm).trans hr', hl1'⟩
                · rcases moveColZeroCell_cases hrmk hl₁ with ⟨h1k, rfl⟩ | ⟨_, _, hl1⟩
                  · exact T.inversion_above hij (lt_trans (h1k ▸ hr21) hk_rm) hrm_lbl hl2
                  · exact T.inversion_above hij hr21 hl1 hl2
              | succ _ => exact T.inversion_above hij hr21 hl₁ hl₂ }
        have hne_flat : (flatCandidates α k D).Nonempty := ⟨rm, mem_flatCandidates_iff.mpr
          ⟨hrmD, hk_rm.le, hTD ▸ T_flat.diagram_mem_kohnertDiagrams⟩⟩
        rw [flatOp_def]; simp [isSome_kohnertLabel_iff.mpr hD, hne_flat]

/-- Conditional commutativity of `flatOp`: if `k₂ < k₁`,
`flatOp α k₁ D = some (D₁, g₁)`, `flatOp α k₂ D₁ = some (Dfinal, g₂)`, and `g₁ < g₂`, then
applying `flatOp α k₂` followed by `flatOp α k₁` to `D` also succeeds with the same row outputs
`g₂`, `g₁` and the same final diagram `Dfinal`. -/
theorem flatOp_comm_of_gt_lt {α : Fin n → ℕ} {k₁ k₂ g₁ g₂ : Fin n} {D D₁ Dfinal : Diagram n}
    (hk : k₂ < k₁) (h₁ : flatOp α k₁ D = some (D₁, g₁))
    (h₂ : flatOp α k₂ D₁ = some (Dfinal, g₂)) (hg : g₁ < g₂) :
    ∃ D₂ ∈ kohnertDiagrams α,
      flatOp α k₂ D = some (D₂, g₂) ∧ flatOp α k₁ D₂ = some (Dfinal, g₁) := by
  obtain ⟨D₂, hD₂, hs_g₁, hs_g₂⟩ :=
    sharpOp_comm_rev_of_lt_gt hg (sharpOp_of_flatOp h₂) (sharpOp_of_flatOp h₁) hk
  exact ⟨D₂, hD₂, flatOp_of_sharpOp hs_g₂, flatOp_of_sharpOp hs_g₁⟩

end FlatOp

/-! ### Iterated $\sharp$ and $\flat$ Sequences and Reversal Lemmas -/

section IteratedSharpFlat

variable {n : ℕ}

private def runColOp (op : Fin n → Diagram n → Option (Diagram n × Fin n))
    (α : Fin n → ℕ) : List (Fin n) → Diagram n → Option (Diagram n × List (Fin n))
  | [], D => if (kohnertLabel α D).isSome then some (D, []) else none
  | x :: xs, D =>
    (op x D).bind fun ⟨D₁, y⟩ ↦ (runColOp op α xs D₁).map fun ⟨Dm, ys⟩ ↦ (Dm, y :: ys)

/-- Run `sharpOp α g` left-to-right along `gs`, returning the final diagram and the list of row
outputs `ks` in the same order. -/
def sharpList (α : Fin n → ℕ) : List (Fin n) → Diagram n → Option (Diagram n × List (Fin n))
  | [], D => if (kohnertLabel α D).isSome then some (D, []) else none
  | g :: gs, D =>
    (sharpOp α g D).bind fun ⟨D₁, k⟩ ↦ (sharpList α gs D₁).map fun ⟨Dm, ks⟩ ↦ (Dm, k :: ks)

@[simp] lemma sharpList_nil (α : Fin n → ℕ) (D : Diagram n) :
    sharpList α [] D = if (kohnertLabel α D).isSome then some (D, []) else none := rfl

@[simp] lemma sharpList_cons (α : Fin n → ℕ) (g : Fin n) (gs : List (Fin n)) (D : Diagram n) :
    sharpList α (g :: gs) D =
      (sharpOp α g D).bind fun ⟨D₁, k⟩ ↦ (sharpList α gs D₁).map fun ⟨Dm, ks⟩ ↦ (Dm, k :: ks) := rfl

private lemma sharpList_eq_runColOp (α : Fin n → ℕ) (gs : List (Fin n)) (D : Diagram n) :
    sharpList α gs D = runColOp (sharpOp α) α gs D := by
  induction gs generalizing D with
  | nil => rfl
  | cons _ _ ih => simp only [sharpList_cons, runColOp, ih]

/-- Run `flatOp α e` left-to-right along `es`, returning the final diagram and the list of row
outputs `gs` in the same order. -/
def flatList (α : Fin n → ℕ) : List (Fin n) → Diagram n → Option (Diagram n × List (Fin n))
  | [], D => if (kohnertLabel α D).isSome then some (D, []) else none
  | e :: es, D =>
    (flatOp α e D).bind fun ⟨D₁, g⟩ ↦ (flatList α es D₁).map fun ⟨Dm, gs⟩ ↦ (Dm, g :: gs)

@[simp] lemma flatList_nil (α : Fin n → ℕ) (D : Diagram n) :
    flatList α [] D = if (kohnertLabel α D).isSome then some (D, []) else none := rfl

@[simp] lemma flatList_cons (α : Fin n → ℕ) (e : Fin n) (es : List (Fin n)) (D : Diagram n) :
    flatList α (e :: es) D =
      (flatOp α e D).bind fun ⟨D₁, g⟩ ↦ (flatList α es D₁).map fun ⟨Dm, gs⟩ ↦ (Dm, g :: gs) := rfl

private lemma flatList_eq_runColOp (α : Fin n → ℕ) (es : List (Fin n)) (D : Diagram n) :
    flatList α es D = runColOp (flatOp α) α es D := by
  induction es generalizing D with
  | nil => rfl
  | cons _ _ ih => simp only [flatList_cons, runColOp, ih]

private lemma runColOp_length_eq {op : Fin n → Diagram n → Option (Diagram n × Fin n)}
    {α : Fin n → ℕ} {xs ys : List (Fin n)} {D₀ Dm : Diagram n}
    (h : runColOp op α xs D₀ = some (Dm, ys)) : ys.length = xs.length := by
  induction xs generalizing D₀ ys with
  | nil =>
    rw [runColOp] at h; split_ifs at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨_, rfl⟩; rfl
  | cons x xs ih =>
    rw [runColOp, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, y⟩, _, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', ys'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [ih hrec]

private lemma runColOp_append {op : Fin n → Diagram n → Option (Diagram n × Fin n)}
    {α : Fin n → ℕ} (hdom : ∀ x D D' y, op x D = some (D', y) → (kohnertLabel α D).isSome)
    {xs₁ xs₂ : List (Fin n)} {D₀ Dm : Diagram n} {ys : List (Fin n)} :
    runColOp op α (xs₁ ++ xs₂) D₀ = some (Dm, ys) ↔
      ∃ D₁ ys₁ ys₂, runColOp op α xs₁ D₀ = some (D₁, ys₁) ∧
        runColOp op α xs₂ D₁ = some (Dm, ys₂) ∧ ys = ys₁ ++ ys₂ := by
  induction xs₁ generalizing D₀ ys with
  | nil =>
    simp only [List.nil_append, runColOp]
    refine ⟨fun h ↦ ?_, fun ⟨D₁, ys₁, ys₂, h1, h2, hy⟩ ↦ ?_⟩
    · have hs : (kohnertLabel α D₀).isSome := by
        cases h0 : xs₂ with
        | nil => rw [h0, runColOp] at h; split_ifs at h with hs; exact hs
        | cons x xs' =>
          rw [h0, runColOp, Option.bind_eq_some_iff] at h
          rcases h with ⟨⟨D', y⟩, hop, _⟩; exact hdom x D₀ D' y hop
      exact ⟨D₀, [], ys, by simp [hs], h, rfl⟩
    · subst hy; split_ifs at h1; rcases Prod.mk.inj (Option.some.inj h1) with ⟨rfl, rfl⟩; exact h2
  | cons x xs₁ ih =>
    refine ⟨fun h ↦ ?_, fun ⟨D₁, ys₁, ys₂, h1, h2, hy⟩ ↦ ?_⟩
    · rw [List.cons_append, runColOp, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨D', y⟩, hop, hmap⟩
      rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', ys'⟩, hrec, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases ih.mp hrec with ⟨D₁, ys₁, ys₂, h1, h2, rfl⟩
      exact ⟨D₁, y :: ys₁, ys₂, by simp [runColOp, hop, h1], h2, rfl⟩
    · subst hy; rw [runColOp, Option.bind_eq_some_iff] at h1
      rcases h1 with ⟨⟨D', y⟩, hop, hmap⟩
      rcases Option.map_eq_some_iff.mp hmap with ⟨⟨D₁', ys₁'⟩, h1', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [List.cons_append, runColOp, hop, Option.bind_some, Option.map_eq_some_iff]
      exact ⟨(Dm, ys₁' ++ ys₂), ih.mpr ⟨D₁', ys₁', ys₂, h1', h2, rfl⟩, rfl⟩

/-- Decomposition of `sharpList` across list concatenation. -/
theorem sharpList_append {α : Fin n → ℕ} {gs₁ gs₂ : List (Fin n)} {D₀ Dm : Diagram n}
    {ks : List (Fin n)} :
    sharpList α (gs₁ ++ gs₂) D₀ = some (Dm, ks) ↔
      ∃ D₁ ks₁ ks₂, sharpList α gs₁ D₀ = some (D₁, ks₁) ∧
        sharpList α gs₂ D₁ = some (Dm, ks₂) ∧ ks = ks₁ ++ ks₂ := by
  simp only [sharpList_eq_runColOp]
  exact runColOp_append fun _ _ _ _ h ↦ isSome_kohnertLabel_iff.mpr (sharpOp_eq_some_iff.mp h).1

/-- Decomposition of `flatList` across list concatenation. -/
theorem flatList_append {α : Fin n → ℕ} {es₁ es₂ : List (Fin n)} {D₀ Dm : Diagram n}
    {gs : List (Fin n)} :
    flatList α (es₁ ++ es₂) D₀ = some (Dm, gs) ↔
      ∃ D₁ gs₁ gs₂, flatList α es₁ D₀ = some (D₁, gs₁) ∧
        flatList α es₂ D₁ = some (Dm, gs₂) ∧ gs = gs₁ ++ gs₂ := by
  simp only [flatList_eq_runColOp]
  exact runColOp_append fun _ _ _ _ h ↦ isSome_kohnertLabel_iff.mpr (flatOp_eq_some_iff.mp h).1

private lemma runColOp_colZero_properties {op : Fin n → Diagram n → Option (Diagram n × Fin n)}
    {α : Fin n → ℕ} {R : Fin n → Fin n → Prop} (hR_irr : ∀ x, ¬ R x x)
    (hstep : ∀ x D D' y, op x D = some (D', y) → x ∉ diagramColSet D 0 →
      y ∈ diagramColSet D 0 ∧ D' = replaceColZero D y x ∧ y ∉ diagramColSet D' 0 ∧
      ∀ z : Fin n, R x z → y ≠ z)
    {xs ys : List (Fin n)} {D₀ Dm : Diagram n}
    (hpw : xs.Pairwise R) (hdisj : ∀ x ∈ xs, x ∉ diagramColSet D₀ 0)
    (h : runColOp op α xs D₀ = some (Dm, ys)) :
    Dm ∈ kohnertDiagrams α ∧ ys.length = xs.length ∧ ys.Nodup ∧
      (∀ y ∈ ys, y ∉ diagramColSet Dm 0) ∧
      diagramColSet Dm 0 ∪ ys.toFinset = diagramColSet D₀ 0 ∪ xs.toFinset ∧
      shiftDiagramLeft Dm = shiftDiagramLeft D₀ := by
  induction xs generalizing D₀ ys with
  | nil =>
    rw [runColOp] at h; split_ifs at h with hs
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
    exact ⟨isSome_kohnertLabel_iff.mp hs, rfl, List.nodup_nil, by simp, by simp, rfl⟩
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hxR, hpw'⟩
    rw [runColOp, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, y⟩, hop, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', ys'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    obtain ⟨hyD₀, hD₁_eq, hy_not_D₁, hy_ne⟩ := hstep x D₀ D₁ y hop (hdisj x List.mem_cons_self)
    have hdisj₁ : ∀ x' ∈ xs, x' ∉ diagramColSet D₁ 0 := fun x' hx' hm ↦ by
      rw [hD₁_eq, diagramColSet_replaceColZero_zero, Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with rfl | ⟨_, hm₀⟩
      · exact hR_irr x' (hxR x' hx')
      · exact hdisj x' (List.mem_cons_of_mem x hx') hm₀
    obtain ⟨hDm', hlen', hnodup', hys'_not, hunion', hshift'⟩ := ih hpw' hdisj₁ hrec
    have hy_not_xs : y ∉ xs := fun hm ↦ hy_ne y (hxR y hm) rfl
    have hnot_in : y ∉ diagramColSet Dm' 0 ∧ y ∉ ys' := by
      have hy_in : y ∉ diagramColSet Dm' 0 ∪ ys'.toFinset := by
        rw [hunion', Finset.mem_union, List.mem_toFinset]
        rintro (hm₁ | hm_xs)
        · exact hy_not_D₁ hm₁
        · exact hy_not_xs hm_xs
      exact ⟨fun hm ↦ hy_in (Finset.mem_union_left _ hm),
        fun hm ↦ hy_in (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))⟩
    refine ⟨hDm', by simp [hlen'], List.nodup_cons.mpr ⟨hnot_in.2, hnodup'⟩,
      fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hnot_in.1) (hys'_not z), ?_,
      by rw [hshift', hD₁_eq, shiftDiagramLeft_replaceColZero]⟩
    ext z; have hz_lhs : z ∈ diagramColSet Dm' 0 ∪ (y :: ys').toFinset ↔
        z = y ∨ z ∈ diagramColSet Dm' 0 ∪ ys'.toFinset := by simp
    rw [hz_lhs, hunion']
    simp only [hD₁_eq, diagramColSet_replaceColZero_zero, List.toFinset_cons, Finset.mem_union,
      Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
    exact ⟨fun h ↦ h.elim (fun hzy ↦ Or.inl (hzy ▸ hyD₀)) fun h' ↦
        h'.elim (fun h1 ↦ h1.elim (Or.inr ∘ Or.inl) (Or.inl ∘ And.right)) (Or.inr ∘ Or.inr),
      fun h ↦ h.elim (fun hzD₀ ↦ if hzy : z = y then Or.inl hzy else
        Or.inr (Or.inl (Or.inr ⟨hzy, hzD₀⟩))) fun h' ↦
        h'.elim (Or.inr ∘ Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr)⟩

/-- Structural properties of `sharpList α gs D₀ = some (Dm, ks)` when `gs` is strictly increasing
and disjoint from `diagramColSet D₀ 0`: `Dm ∈ kohnertDiagrams α`, `ks.length = gs.length`, `ks` has
no duplicates, every `k ∈ ks` is absent from `diagramColSet Dm 0`, and `diagramColSet Dm 0 ∪
ks.toFinset = diagramColSet D₀ 0 ∪ gs.toFinset`. -/
theorem sharpList_colZero_properties {α : Fin n → ℕ} {gs ks : List (Fin n)} {D₀ Dm : Diagram n}
    (hpw : gs.Pairwise (· < ·)) (hdisj : ∀ g ∈ gs, g ∉ diagramColSet D₀ 0)
    (h : sharpList α gs D₀ = some (Dm, ks)) :
    Dm ∈ kohnertDiagrams α ∧ ks.length = gs.length ∧ ks.Nodup ∧
      (∀ k ∈ ks, k ∉ diagramColSet Dm 0) ∧
      diagramColSet Dm 0 ∪ ks.toFinset = diagramColSet D₀ 0 ∪ gs.toFinset ∧
      shiftDiagramLeft Dm = shiftDiagramLeft D₀ :=
  runColOp_colZero_properties lt_irrefl (fun g D D' k hsh hg ↦ by
    obtain ⟨hkg_lt, hk_not⟩ := lt_and_notMem_colZero_of_sharpOp hsh hg
    rcases sharpOp_eq_some_iff.mp hsh with ⟨_, hkD, _, hD', _, _⟩
    exact ⟨hkD, hD', hk_not, fun z hgz ↦ (lt_trans hkg_lt hgz).ne⟩)
    hpw hdisj ((sharpList_eq_runColOp α gs D₀).symm ▸ h)

/-- Structural properties of `flatList α es D₀ = some (Dm, gs)` when `es` is strictly decreasing
and disjoint from `diagramColSet D₀ 0`: `Dm ∈ kohnertDiagrams α`, `gs.length = es.length`, `gs` has
no duplicates, every `g ∈ gs` is absent from `diagramColSet Dm 0`, and `diagramColSet Dm 0 ∪
gs.toFinset = diagramColSet D₀ 0 ∪ es.toFinset`. -/
theorem flatList_colZero_properties {α : Fin n → ℕ} {es gs : List (Fin n)} {D₀ Dm : Diagram n}
    (hpw : es.Pairwise (· > ·)) (hdisj : ∀ e ∈ es, e ∉ diagramColSet D₀ 0)
    (h : flatList α es D₀ = some (Dm, gs)) :
    Dm ∈ kohnertDiagrams α ∧ gs.length = es.length ∧ gs.Nodup ∧
      (∀ g ∈ gs, g ∉ diagramColSet Dm 0) ∧
      diagramColSet Dm 0 ∪ gs.toFinset = diagramColSet D₀ 0 ∪ es.toFinset ∧
      shiftDiagramLeft Dm = shiftDiagramLeft D₀ :=
  runColOp_colZero_properties (R := (· > ·)) (fun _ ↦ lt_irrefl _) (fun e D D' g hfl he ↦ by
    obtain ⟨heg_lt, hg_not⟩ := lt_and_notMem_colZero_of_flatOp hfl he
    rcases flatOp_eq_some_iff.mp hfl with ⟨_, hgD, _, hD', _, _⟩
    exact ⟨hgD, hD', hg_not, fun z hze ↦ (lt_trans hze heg_lt).ne'⟩)
    hpw hdisj ((flatList_eq_runColOp α es D₀).symm ▸ h)

private lemma runColOp_reverse {op dualOp : Fin n → Diagram n → Option (Diagram n × Fin n)}
    {α : Fin n → ℕ}
    (hdom : ∀ x D D' y, op x D = some (D', y) → (kohnertLabel α D).isSome)
    (hdual_dom : ∀ x D D' y, dualOp x D = some (D', y) → (kohnertLabel α D).isSome)
    (hinv : ∀ x D D' y, op x D = some (D', y) → dualOp y D' = some (D, x))
    {xs ys : List (Fin n)} {D₀ Dm : Diagram n} (h : runColOp op α xs D₀ = some (Dm, ys)) :
    runColOp dualOp α ys.reverse Dm = some (D₀, xs.reverse) := by
  induction xs generalizing D₀ ys with
  | nil =>
    rw [runColOp] at h; split_ifs at h with hs
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; simp [runColOp, hs]
  | cons x xs ih =>
    rw [runColOp, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, y⟩, hop, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', ys'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [List.reverse_cons, List.reverse_cons]
    exact (runColOp_append hdual_dom).mpr ⟨D₁, xs.reverse, [x], ih hrec,
      by simp [runColOp, hinv _ _ _ _ hop, hdom _ _ _ _ hop], rfl⟩

private def relInvCount (S : Fin n → Fin n → Prop) [DecidableRel S] : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => (xs.filter (fun y ↦ ¬ S x y)).length + relInvCount S xs

private lemma relInvCount_append_swap {S : Fin n → Fin n → Prop} [DecidableRel S]
    (pre : List (Fin n)) {a b : Fin n} (hba : S b a) (hab : ¬ S a b) (suf : List (Fin n)) :
    relInvCount S (pre ++ b :: a :: suf) + 1 = relInvCount S (pre ++ a :: b :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, relInvCount, List.filter_cons, decide_eq_true hab,
      decide_eq_false (not_not.mpr hba), ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x pre ih =>
    simp only [List.cons_append, relInvCount, List.filter_append, List.filter_cons,
      List.length_append]
    by_cases hxa : S x a <;> by_cases hxb : S x b <;> simp [hxa, hxb] <;> omega

private lemma exists_adj_not_rel {S : Fin n → Fin n → Prop}
    (hS_trans : ∀ {a b c}, S a b → S b c → S a c)
    {ys : List (Fin n)} (hnot : ¬ ys.Pairwise S) :
    ∃ pre a b suf, ys = pre ++ a :: b :: suf ∧ ¬ S a b := by
  induction ys with
  | nil => exact absurd List.Pairwise.nil hnot
  | cons a ys ih =>
    cases ys with
    | nil => exact absurd (List.pairwise_singleton S a) hnot
    | cons b suf =>
      by_cases hab : S a b
      · have hnot' : ¬ (b :: suf).Pairwise S := fun hpw' ↦ hnot <|
          List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim
            (fun h ↦ h ▸ hab) (fun hz' ↦ hS_trans hab ((List.pairwise_cons.mp hpw').1 z hz')), hpw'⟩
        rcases ih hnot' with ⟨pre, u, v, suf', heq, huv⟩
        exact ⟨a :: pre, u, v, suf', by simp [heq], huv⟩
      · exact ⟨[], a, b, suf, rfl, hab⟩

private def PairSortInv (R S : Fin n → Fin n → Prop) (xys : List (Fin n × Fin n)) : Prop :=
  (xys.map Prod.snd).Nodup ∧
  ∀ i j (hi : i < xys.length) (hj : j < xys.length),
    i < j → S xys[j].2 xys[i].2 → R xys[i].1 xys[j].1

private lemma pairSortInv_swap {R S : Fin n → Fin n → Prop}
    (hS_irr : ∀ x, ¬ S x x) (hS_trans : ∀ {a b c}, S a b → S b c → S a c)
    {pre suf : List (Fin n × Fin n)} {p₁ p₂ : Fin n × Fin n}
    (hpinv : PairSortInv R S (pre ++ p₁ :: p₂ :: suf)) (hp₂₁ : S p₂.2 p₁.2) :
    PairSortInv R S (pre ++ p₂ :: p₁ :: suf) := by
  let L₁ := pre ++ p₁ :: p₂ :: suf
  let L₂ := pre ++ p₂ :: p₁ :: suf
  have hperm : (L₂.map Prod.snd).Perm (L₁.map Prod.snd) := by
    simp only [L₁, L₂, List.map_append, List.map_cons]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  refine ⟨hperm.nodup_iff.mpr hpinv.1, fun i j hi hj hij hS ↦ ?_⟩
  let m := pre.length
  let σ : ℕ → ℕ := fun k ↦ if k = m then m + 1 else if k = m + 1 then m else k
  have hσ_lt : ∀ {k}, k < L₂.length → σ k < L₁.length := fun {k} hk ↦ by
    have hk' : k < L₁.length := by simpa [L₁, L₂] using hk
    have hm1 : m + 1 < L₁.length := by simp [L₁, m]
    dsimp only [σ]; split_ifs <;> omega
  have hget : ∀ k (hk : k < L₂.length), L₂[k] = L₁[σ k]'(hσ_lt hk) := fun k hk ↦ by
    by_cases hkm : k = m
    · subst hkm; simp [L₁, L₂, σ, m]
    · by_cases hkm1 : k = m + 1
      · subst hkm1; simp [L₁, L₂, σ, m, List.getElem_append_right (by omega : m ≤ m + 1)]
      · simp only [σ, hkm, hkm1, ↓reduceIte]
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · simp [L₁, L₂, List.getElem_append_left hlt]
        · have hm2 : m + 2 ≤ k := by omega
          simp only [L₁, L₂, List.getElem_append_right (by omega : m ≤ k)]
          apply Option.some.inj
          simp only [← List.getElem?_eq_getElem]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2
          have : k - m = d + 2 := by omega
          rw [this]; rfl
  rw [hget i hi, hget j hj] at hS ⊢
  have hlt_or : σ i < σ j ∨ (i = m ∧ j = m + 1) := by
    dsimp only [σ]; split_ifs <;> omega
  rcases hlt_or with hσ_lt' | ⟨rfl, rfl⟩
  · exact hpinv.2 (σ i) (σ j) (hσ_lt hi) (hσ_lt hj) hσ_lt' hS
  · exfalso
    have hL₂m : L₂[m] = p₂ := by simp [L₂, m]
    have hL₂m1 : L₂[m + 1] = p₁ := by
      simp [L₂, m, List.getElem_append_right (by omega : m ≤ m + 1)]
    rw [← hget m hi, ← hget (m + 1) hj, hL₂m, hL₂m1] at hS
    exact hS_irr _ (hS_trans hp₂₁ hS)

private lemma runColOp_sort_outputs {op : Fin n → Diagram n → Option (Diagram n × Fin n)}
    {α : Fin n → ℕ} {R S : Fin n → Fin n → Prop} [DecidableRel S]
    (hS_irr : ∀ x, ¬ S x x) (hS_trans : ∀ {a b c}, S a b → S b c → S a c)
    (hS_trich : ∀ a b, a ≠ b → ¬ S a b → S b a)
    (hdom : ∀ x D D' y, op x D = some (D', y) → (kohnertLabel α D).isSome)
    (hcomm : ∀ {x₁ x₂ y₁ y₂ : Fin n} {D D₁ Dfinal : Diagram n},
      R x₁ x₂ → op x₁ D = some (D₁, y₁) → op x₂ D₁ = some (Dfinal, y₂) → S y₂ y₁ →
      ∃ D₂, op x₂ D = some (D₂, y₂) ∧ op x₁ D₂ = some (Dfinal, y₁))
    {D₀ Dm : Diagram n} :
    ∀ (inv : ℕ) (xys : List (Fin n × Fin n)),
      relInvCount S (xys.map Prod.snd) ≤ inv →
      PairSortInv R S xys →
      runColOp op α (xys.map Prod.fst) D₀ = some (Dm, xys.map Prod.snd) →
      ∃ xys' : List (Fin n × Fin n), xys'.Perm xys ∧ (xys'.map Prod.snd).Pairwise S ∧
        runColOp op α (xys'.map Prod.fst) D₀ = some (Dm, xys'.map Prod.snd)
  | inv, xys, hinv, hpinv, hrun => by
    by_cases hpw : (xys.map Prod.snd).Pairwise S
    · exact ⟨xys, List.Perm.refl xys, hpw, hrun⟩
    · obtain ⟨pre_y, y₁, y₂, suf_y, hys_eq, hnotS⟩ :=
        @exists_adj_not_rel n S hS_trans (xys.map Prod.snd) hpw
      have hne_y : y₁ ≠ y₂ := by
        have hnd := hpinv.1; rw [hys_eq, List.nodup_append] at hnd
        exact fun heq ↦ (List.nodup_cons.mp hnd.2.1).1 (heq ▸ List.mem_cons_self)
      have hy₂₁ : S y₂ y₁ := hS_trich y₁ y₂ hne_y hnotS
      have hpre_len : pre_y.length + 1 < xys.length := by
        have := congrArg List.length hys_eq; simp at this; omega
      obtain ⟨pre, rest, hpre_l, rfl⟩ :
          ∃ pre rest, pre.length = pre_y.length ∧ xys = pre ++ rest :=
        ⟨xys.take pre_y.length, xys.drop pre_y.length, by simp; omega,
          (List.take_append_drop _ _).symm⟩
      rcases rest with _ | ⟨p₁, _ | ⟨p₂, suf⟩⟩
      · have := congrArg List.length hys_eq; simp at this; omega
      · have := congrArg List.length hys_eq; simp at this; omega
      · have hmap_eq : (pre ++ p₁ :: p₂ :: suf).map Prod.snd = pre_y ++ y₁ :: y₂ :: suf_y := hys_eq
        simp only [List.map_append, List.map_cons] at hmap_eq
        obtain ⟨_, htail⟩ := List.append_inj hmap_eq (by simp [hpre_l])
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨hp₁y, hp₂y, _⟩; subst hp₁y; subst hp₂y
        have hp₁₂_R : R p₁.1 p₂.1 := by
          have h := hpinv.2 pre.length (pre.length + 1) (by simp) (by simp) (by omega)
          simp only [List.getElem_append_right (by omega : pre.length ≤ pre.length), Nat.sub_self,
            List.getElem_cons_zero,
            List.getElem_append_right (by omega : pre.length ≤ pre.length + 1),
            Nat.add_sub_cancel_left, List.getElem_cons_succ] at h
          exact h hy₂₁
        have hinv_step : relInvCount S ((pre ++ p₂ :: p₁ :: suf).map Prod.snd) + 1 =
            relInvCount S ((pre ++ p₁ :: p₂ :: suf).map Prod.snd) := by
          simpa only [List.map_append, List.map_cons] using
            relInvCount_append_swap (pre.map Prod.snd) hy₂₁ hnotS (suf.map Prod.snd)
        cases inv with
        | zero => omega
        | succ inv' =>
          have hsplit : runColOp op α (pre.map Prod.fst ++ (p₁.1 :: p₂.1 :: suf.map Prod.fst)) D₀ =
              some (Dm, pre.map Prod.snd ++ (p₁.2 :: p₂.2 :: suf.map Prod.snd)) := by
            simpa only [List.map_append, List.map_cons] using hrun
          rcases (runColOp_append hdom).mp hsplit with ⟨Da, _, _, hpre_op, hrest_op, hys_ab⟩
          obtain ⟨rfl, rfl⟩ := List.append_inj hys_ab (by simp [runColOp_length_eq hpre_op])
          have hmid : runColOp op α ([p₁.1, p₂.1] ++ suf.map Prod.fst) Da =
              some (Dm, [p₁.2, p₂.2] ++ suf.map Prod.snd) := hrest_op
          rcases (runColOp_append hdom).mp hmid with ⟨Db, _, _, htwo, hsuf_op, hys_ms⟩
          obtain ⟨rfl, rfl⟩ := List.append_inj hys_ms (runColOp_length_eq htwo).symm
          simp only [runColOp, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at htwo
          rcases htwo with ⟨D₁, y₁', hop₁, Db', ys₁', ⟨D₂', y₂', hop₂, Db'', ys₀, hnil, rfl, rfl⟩,
            heq_top⟩
          split_ifs at hnil with hsDb; rcases Prod.mk.inj (Option.some.inj hnil) with ⟨rfl, rfl⟩
          simp only [Prod.mk.injEq, List.cons.injEq, and_true] at heq_top
          rcases heq_top with ⟨rfl, rfl, rfl⟩
          obtain ⟨D₂, hop₂', hop₁'⟩ := hcomm hp₁₂_R hop₁ hop₂ hy₂₁
          have hrun_new : runColOp op α ((pre ++ p₂ :: p₁ :: suf).map Prod.fst) D₀ =
              some (Dm, (pre ++ p₂ :: p₁ :: suf).map Prod.snd) := by
            simp only [List.map_append, List.map_cons]
            have htwo' : runColOp op α [p₂.1, p₁.1] Da = some (D₂', [p₂.2, p₁.2]) := by
              simp [runColOp, hop₂', hop₁', hsDb]
            have hrest' : runColOp op α ([p₂.1, p₁.1] ++ suf.map Prod.fst) Da =
                some (Dm, [p₂.2, p₁.2] ++ suf.map Prod.snd) :=
              (runColOp_append hdom).mpr ⟨D₂', [p₂.2, p₁.2], suf.map Prod.snd, htwo', hsuf_op, rfl⟩
            exact (runColOp_append hdom).mpr
              ⟨Da, pre.map Prod.snd, p₂.2 :: p₁.2 :: suf.map Prod.snd, hpre_op, hrest', rfl⟩
          obtain ⟨xys', hperm', hpw', hfinal⟩ := runColOp_sort_outputs hS_irr hS_trans hS_trich hdom
            hcomm inv' (pre ++ p₂ :: p₁ :: suf) (by omega)
            (pairSortInv_swap hS_irr hS_trans hpinv hy₂₁) hrun_new
          exact ⟨xys', hperm'.trans (List.Perm.append_left pre (List.Perm.swap p₁ p₂ suf)),
            hpw', hfinal⟩

private lemma runColOp_after_dualList
    {op dualOp : Fin n → Diagram n → Option (Diagram n × Fin n)}
    {α : Fin n → ℕ} {R S : Fin n → Fin n → Prop}
    (hR_irr : ∀ x, ¬ R x x) (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hR_trich : ∀ a b, a ≠ b → ¬ R a b → R b a)
    (hS_irr : ∀ x, ¬ S x x) (hS_trans : ∀ {a b c}, S a b → S b c → S a c)
    (hdom : ∀ x D D' y, op x D = some (D', y) → (kohnertLabel α D).isSome)
    (hdual_dom : ∀ x D D' y, dualOp x D = some (D', y) → (kohnertLabel α D).isSome)
    (hcomm : ∀ {x₁ x₂ y₁ y₂ : Fin n} {D D₁ Dfinal : Diagram n},
      R x₁ x₂ → op x₁ D = some (D₁, y₁) → op x₂ D₁ = some (Dfinal, y₂) → R y₂ y₁ →
      ∃ D₂, op x₂ D = some (D₂, y₂) ∧ op x₁ D₂ = some (Dfinal, y₁))
    (hinv : ∀ x D D' y, op x D = some (D', y) → dualOp y D' = some (D, x))
    {xs ys ys_rev : List (Fin n)} {D₀ Dm : Diagram n}
    (hpw_xs : xs.Pairwise R) (hlen : ys.length = xs.length) (hnodup : ys.Nodup)
    (hrun : runColOp op α xs D₀ = some (Dm, ys))
    (hperm_rev : ys_rev.Perm ys) (hpw_rev : ys_rev.Pairwise S)
    (hRS_rev : ∀ a b, R a b ↔ S b a) :
    ∃ xs' : List (Fin n), xs'.Perm xs ∧ xs'.toFinset = xs.toFinset ∧
      runColOp dualOp α ys_rev Dm = some (D₀, xs') := by
  classical
  have hmap1 : (xs.zip ys).map Prod.fst = xs := List.map_fst_zip (by omega)
  have hmap2 : (xs.zip ys).map Prod.snd = ys := List.map_snd_zip (by omega)
  have hzip_len : (xs.zip ys).length = xs.length := by simp [hlen]
  have hpinv : PairSortInv R R (xs.zip ys) := by
    refine ⟨by rwa [hmap2], fun i j hi hj hij _ ↦ ?_⟩
    simp only [List.getElem_zip]
    exact (List.pairwise_iff_getElem.mp hpw_xs) i j (hzip_len ▸ hi) (hzip_len ▸ hj) hij
  obtain ⟨xys', hperm, hpw_R, hrun_sorted⟩ := runColOp_sort_outputs
    hR_irr hR_trans hR_trich hdom hcomm (relInvCount R ((xs.zip ys).map Prod.snd))
    (xs.zip ys) le_rfl hpinv (by rwa [hmap1, hmap2])
  have hperm_fst : (xys'.map Prod.fst).Perm xs := hmap1 ▸ hperm.map Prod.fst
  have hperm_snd : (xys'.map Prod.snd).Perm ys := hmap2 ▸ hperm.map Prod.snd
  have hys_eq : ys_rev = (xys'.map Prod.snd).reverse :=
    (hperm_rev.trans (hperm_snd.symm.trans (List.reverse_perm _).symm)).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ False.elim (hS_irr _ (hS_trans h1 h2))) hpw_rev
      (List.pairwise_reverse.mpr (hpw_R.imp fun h ↦ (hRS_rev _ _).mp h))
  have hdual_rev := runColOp_reverse hdom hdual_dom hinv hrun_sorted
  rw [← hys_eq] at hdual_rev
  have hxs'_perm : (xys'.map Prod.fst).reverse.Perm xs := (List.reverse_perm _).trans hperm_fst
  have hxs'_finset : (xys'.map Prod.fst).reverse.toFinset = xs.toFinset := by
    ext x; rw [List.mem_toFinset, List.mem_toFinset]; exact hxs'_perm.mem_iff
  exact ⟨(xys'.map Prod.fst).reverse, hxs'_perm, hxs'_finset, hdual_rev⟩

/-- Reversing a sequence of $\sharp_g$ operations by a sequence of $\flat_e$ operations: if `gs` is
strictly increasing with
`∀ g ∈ gs, g ∉ diagramColSet D₀ 0` and `sharpList α gs D₀ = some (Dm, ks)`, then for any strictly
decreasing permutation `es` of `ks`, `flatList α es Dm = some (D₀, gs')` for some permutation `gs'`
of `gs` (hence `gs'.toFinset = gs.toFinset`). -/
theorem flatList_after_sharpList {α : Fin n → ℕ} {gs ks es : List (Fin n)} {D₀ Dm : Diagram n}
    (hpw_gs : gs.Pairwise (· < ·)) (hdisj : ∀ g ∈ gs, g ∉ diagramColSet D₀ 0)
    (hsh : sharpList α gs D₀ = some (Dm, ks))
    (hperm_es : es.Perm ks) (hpw_es : es.Pairwise (· > ·)) :
    ∃ gs' : List (Fin n), gs'.Perm gs ∧ gs'.toFinset = gs.toFinset ∧
      flatList α es Dm = some (D₀, gs') := by
  obtain ⟨_, hlen, hnodup, _, _, _⟩ := sharpList_colZero_properties hpw_gs hdisj hsh
  simpa only [← flatList_eq_runColOp] using runColOp_after_dualList
    (op := sharpOp α) (dualOp := flatOp α) (R := (· < ·)) (S := (· > ·))
    lt_irrefl lt_trans (fun a b hab hna ↦ lt_of_le_of_ne (le_of_not_gt hna) hab.symm)
    (fun _ ↦ lt_irrefl _) (fun h1 h2 ↦ gt_trans h1 h2)
    (fun _ _ _ _ h ↦ isSome_kohnertLabel_iff.mpr (sharpOp_eq_some_iff.mp h).1)
    (fun _ _ _ _ h ↦ isSome_kohnertLabel_iff.mpr (flatOp_eq_some_iff.mp h).1)
    (fun hg h1 h2 hk ↦ let ⟨D₂, _, h2', h1'⟩ := sharpOp_comm_of_lt_gt hg h1 h2 hk; ⟨D₂, h2', h1'⟩)
    (fun _ _ _ _ h ↦ flatOp_of_sharpOp h)
    hpw_gs hlen hnodup ((sharpList_eq_runColOp α gs D₀).symm.trans hsh) hperm_es hpw_es
    (fun _ _ ↦ Iff.rfl)

/-- Reversing a sequence of $\flat_e$ operations by a sequence of $\sharp_g$ operations: if `es` is
strictly decreasing with
`∀ e ∈ es, e ∉ diagramColSet D₀ 0` and `flatList α es D₀ = some (Dm, gs)`, then for any strictly
increasing permutation `gs_asc` of `gs`, `sharpList α gs_asc Dm = some (D₀, es')` for some
permutation `es'` of `es` (hence `es'.toFinset = es.toFinset`). -/
theorem sharpList_after_flatList {α : Fin n → ℕ} {es gs gs_asc : List (Fin n)} {D₀ Dm : Diagram n}
    (hpw_es : es.Pairwise (· > ·)) (hdisj : ∀ e ∈ es, e ∉ diagramColSet D₀ 0)
    (hfl : flatList α es D₀ = some (Dm, gs))
    (hperm_gs : gs_asc.Perm gs) (hpw_gs : gs_asc.Pairwise (· < ·)) :
    ∃ es' : List (Fin n), es'.Perm es ∧ es'.toFinset = es.toFinset ∧
      sharpList α gs_asc Dm = some (D₀, es') := by
  obtain ⟨_, hlen, hnodup, _, _, _⟩ := flatList_colZero_properties hpw_es hdisj hfl
  simpa only [← sharpList_eq_runColOp] using runColOp_after_dualList
    (op := flatOp α) (dualOp := sharpOp α) (R := (· > ·)) (S := (· < ·))
    (fun _ ↦ lt_irrefl _) (fun h1 h2 ↦ gt_trans h1 h2)
    (fun a b hab hna ↦ lt_of_le_of_ne (le_of_not_gt hna) hab)
    lt_irrefl lt_trans
    (fun _ _ _ _ h ↦ isSome_kohnertLabel_iff.mpr (flatOp_eq_some_iff.mp h).1)
    (fun _ _ _ _ h ↦ isSome_kohnertLabel_iff.mpr (sharpOp_eq_some_iff.mp h).1)
    (fun hk h1 h2 hg ↦ let ⟨D₂, _, h2', h1'⟩ := flatOp_comm_of_gt_lt hk h1 h2 hg; ⟨D₂, h2', h1'⟩)
    (fun _ _ _ _ h ↦ sharpOp_of_flatOp h)
    hpw_es hlen hnodup ((flatList_eq_runColOp α es D₀).symm.trans hfl) hperm_gs hpw_gs
    (fun _ _ ↦ Iff.rfl)

end IteratedSharpFlat

section ErrataWitness

/-- Concrete witness on $\alpha = (0, 2, 1)$ (`![0, 2, 1]`) showing that the second output
component of `flatOp α k D'` is the displaced source row `g` rather than the target row `k`: for
$D = \{(0, 0), (1, 0), (1, 1)\} \in \mathrm{KD}(\alpha)$ and
$D' = \{(1, 0), (1, 1), (2, 0)\} \in \mathrm{KD}(\alpha)$, `sharpOp α 2 D = some (D', 0)` and
`flatOp α 0 D' = some (D, 2)` with `(D, 0) ≠ (D, 2)`. -/
theorem flatOp_line2534_second_component_ne :
    let α : Fin 3 → ℕ := ![0, 2, 1]
    let D : Diagram 3 := {(0, 0), (1, 0), (1, 1)}
    let D' : Diagram 3 := {(1, 0), (1, 1), (2, 0)}
    D ∈ kohnertDiagrams α ∧
      D' ∈ kohnertDiagrams α ∧
      sharpOp α 2 D = some (D', 0) ∧
      flatOp α 0 D' = some (D, 2) ∧
      (D, (0 : Fin 3)) ≠ (D, (2 : Fin 3)) := by
  refine ⟨by rw [kohnertDiagrams_finThree_zero_two_one]; decide,
    by rw [kohnertDiagrams_finThree_zero_two_one]; decide,
    by rw [sharpOp_eq_some_iff, kohnertDiagrams_finThree_zero_two_one]; decide,
    by rw [flatOp_eq_some_iff, kohnertDiagrams_finThree_zero_two_one]; decide,
    by decide⟩

end ErrataWitness

end Papers.arxiv_2206_08993

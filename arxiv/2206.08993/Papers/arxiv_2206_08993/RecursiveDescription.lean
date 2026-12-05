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

public import PaperLib.Combinatorics.KeyPolynomial.KohnertTheorem
public import Papers.arxiv_2206_08993.RecursiveKKD

/-!
# Recursive Description of $\mathrm{RSVT}$ and $\mathrm{RSSYT} = \mathrm{KD}$

This module formalizes Subsection 5.2 (*Describing $\RSVT(\alpha)$*) of Section 5, together with
Remark `\label{natual_map}` and Theorem `\cite{Ko}` (`\RSSYT(\alpha) = \KD(\alpha)`), of
Jianping Pan and Tianyi Yu, *A bijection between $K$-Kohnert diagrams and reverse set-valued
tableaux* (`arXiv:2206.08993`, `main.tex`, lines 391–407 and
1777–2011).

## Main declarations

- `compWeight_leftKey_consColZero`: Lemma `\label{L: Left key and m}` — for
  `T = (L₁, E₁, t)` with entries `< n`, `compMinAboveOpt (T.shiftLeft.leftKey.compWeight n) L₁`
  exists and `T.leftKey.compWeight n = indicatorComp L₁ + m`.
- `mem_image_toDiagramPair_rsvtOfComp_consColZero_iff`,
  `mem_image_toDiagramPair_rsvtOfComp_iff_peel`: Theorem `\label{T: RSVT image}` — recursive
  characterization of membership in `(rsvtOfComp α).image (toDiagramPair n)`.
- `image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams`,
  `rssytKeyPolynomial_eq_kohnertPolynomial`, `rssytKeyPolynomial_eq_keyPolynomial`: Corollary
  `\RSSYT(\alpha) = \KD(\alpha)` (lines 1938–1965) and equality of RSSYT and Kohnert/Demazure
  key polynomials.
- `mem_rsvtOfComp_of_kohnertDiagrams`, `rsvt_mem_rsvtOfComp_of_kohnert`: Lemma
  `\label{L: RSVT in another set}` — if `T = (L, E) ∈ RSVT(α)` and `L ∈ KD(γ)`, then
  `T ∈ RSVT(γ)`.

## Source correspondence

Complete coverage of Subsection 5.2 (`\label{section.describe KKD RSVT}`, lines 1777–2011) of
`main.tex` inside `namespace Papers.arxiv_2206_08993`:
- `\label{L: Left key and m}` (lines 1782–1815): `compWeight_leftKey_consColZero`.
- `\label{T: RSVT image}` (lines 1817–1928):
  `mem_image_toDiagramPair_rsvtOfComp_consColZero_iff`,
  `mem_image_toDiagramPair_rsvtOfComp_iff_peel`.
- Corollary `RSSYT(α) = KD(α)` (lines 1938–1965) & Remark `\label{natual_map}` (lines 397–407):
  `image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams`,
  `rssytKeyPolynomial_eq_kohnertPolynomial`, `rssytKeyPolynomial_eq_keyPolynomial`.
- `\label{L: RSVT in another set}` (lines 1971–2011):
  `mem_rsvtOfComp_of_kohnertDiagrams`, `rsvt_mem_rsvtOfComp_of_kohnert`.

## Formalization Notes

Line 1904 of `main.tex` (in the proof of Theorem `\label{T: RSVT image}`) writes
$|[e, n] \cap L_1'| < j$ (closed interval) instead of $|(e, n] \cap L_1'| < j$ (half-open
interval from Condition~(3) at line 1830); the proof here uses the strict half-open inequality
`(d.colZeroKohnert.filter (e < ·)).card < (K₁.filter (e < ·)).card` directly. Line 1964 also
has a typographical slip writing $\KKD(\alpha) = \RSSYT(\alpha)$ instead of
$\KD(\alpha) = \RSSYT(\alpha)$.
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Left Key Recurrence -/

section LeftKeyRecurrence

variable {n : ℕ}

private lemma rssyt_galeNatLe_colSet_succ (L : ReverseSemistandardTableau) (c : ℕ) :
    GaleNatLe (L.colSet (c + 1)) (L.colSet c) := by
  intro m
  have hcol : ∀ k : ℕ, ((L.colSet k).filter (m ≤ ·)).card =
      ((Finset.range (L.shape.colLen k)).filter fun i ↦ m ≤ L.entry i k).card := by
    intro k
    rw [ReverseSemistandardTableau.colSet_def, Finset.filter_image, Finset.card_image_of_injOn]
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ < L.shape.colLen k :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hi₂' : i₂ < L.shape.colLen k :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (L.col_strict hlt ((YoungDiagram.mem_iff_lt_colLen).mpr hi₂')).ne'
    · rfl
    · exact absurd heq (L.col_strict hgt ((YoungDiagram.mem_iff_lt_colLen).mpr hi₁')).ne
  rw [hcol (c + 1), hcol c]
  refine Finset.card_le_card fun i hi ↦ ?_
  rcases Finset.mem_filter.mp hi with ⟨hi_r, hm_le⟩
  have hi_lt : i < L.shape.colLen (c + 1) := Finset.mem_range.mp hi_r
  have hcell : (i, c + 1) ∈ L.shape := (YoungDiagram.mem_iff_lt_colLen).mpr hi_lt
  have hcell0 : (i, c) ∈ L.shape := L.shape.up_left_mem le_rfl (Nat.le_succ c) hcell
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen).mp hcell0),
    hm_le.trans (L.row_weak (Nat.le_succ c) hcell)⟩

private lemma compSupport_shiftLeft_leftKey_compWeight {T : ReverseSetValuedTableau}
    (hT : ∀ i j x, x ∈ T.entry i j → x < n) :
    compSupport (T.shiftLeft.leftKey.compWeight n) =
      (toDiagramPair n T).shiftLeft.colZeroKohnert := by
  have hT_sh : ∀ i j x, x ∈ T.shiftLeft.entry i j → x < n := fun i j x hx ↦ by
    rw [T.shiftLeft_entry] at hx; exact hT i (j + 1) x hx
  have hkey := leftKey_eq_keyTableau hT_sh
  have hmap : (compSupport (T.shiftLeft.leftKey.compWeight n)).map Fin.valEmbedding =
      ((toDiagramPair n T).shiftLeft.colZeroKohnert).map Fin.valEmbedding := by
    rw [← colSet_keyTableau_zero, ← hkey, ReverseSetValuedTableau.colSet_leftKey_zero,
      shiftLeft_toDiagramPair, map_val_colZeroKohnert_toDiagramPair hT_sh]
  exact Finset.map_injective Fin.valEmbedding hmap

/-- Left-key recurrence under column-`0` peeling: for `T` with entries `< n` and column-`0`
leading set `L₁`, `compMinAboveOpt (T.shiftLeft.leftKey.compWeight n) L₁` evaluates to `some m`
satisfying `T.leftKey.compWeight n = indicatorComp L₁ + m`. -/
theorem compWeight_leftKey_consColZero {T : ReverseSetValuedTableau}
    (hT : ∀ i j x, x ∈ T.entry i j → x < n) :
    ∃ m : Fin n → ℕ,
      compMinAboveOpt (T.shiftLeft.leftKey.compWeight n)
        (toDiagramPair n T).colZeroKohnert = some m ∧
      T.leftKey.compWeight n = indicatorComp (toDiagramPair n T).colZeroKohnert + m := by
  set L₁ := (toDiagramPair n T).colZeroKohnert
  set γ := T.shiftLeft.leftKey.compWeight n
  have hT_sh : ∀ i j x, x ∈ T.shiftLeft.entry i j → x < n := fun i j x hx ↦ by
    rw [T.shiftLeft_entry] at hx; exact hT i (j + 1) x hx
  have hsupp_γ : compSupport γ = (toDiagramPair n T).shiftLeft.colZeroKohnert :=
    compSupport_shiftLeft_leftKey_compWeight hT
  have hgale : GaleSetLe (compSupport γ) L₁ := by
    rw [hsupp_γ]
    intro r
    have hmap : ∀ (S : Finset (Fin n)), (S.filter (r ≤ ·)).card =
        ((S.map Fin.valEmbedding).filter (r.1 ≤ ·)).card := fun S ↦ by
      rw [Finset.filter_map, Finset.card_map]; rfl
    rw [hmap, hmap, shiftLeft_toDiagramPair, map_val_colZeroKohnert_toDiagramPair hT_sh,
      map_val_colZeroKohnert_toDiagramPair hT, T.leadingTableau_shiftLeft,
      ReverseSemistandardTableau.colSet_shiftLeft]
    exact rssyt_galeNatLe_colSet_succ T.leadingTableau 0 r.1
  have his : (compMinAboveOpt γ L₁).isSome :=
    (compMinAboveOpt_isSome_iff_galeSetLe γ L₁).mpr hgale
  rcases Option.isSome_iff_exists.mp his with ⟨m, hm⟩
  refine ⟨m, hm, ?_⟩
  obtain ⟨_, hm_supp, _⟩ := compMinAboveOpt_spec hm
  have hkey_T : keyTableau (T.leftKey.compWeight n) = T.leftKey := (leftKey_eq_keyTableau hT).symm
  have hkey_γ : keyTableau γ = T.shiftLeft.leftKey := (leftKey_eq_keyTableau hT_sh).symm
  have hcol0_L₁ : T.leadingTableau.colSet 0 = L₁.map Fin.valEmbedding :=
    (map_val_colZeroKohnert_toDiagramPair hT).symm
  have hcol_eq : ∀ c : ℕ,
      (keyTableau (T.leftKey.compWeight n)).colSet c =
        (keyTableau (indicatorComp L₁ + m)).colSet c := by
    intro c
    rw [hkey_T]
    cases c with
    | zero =>
      rw [ReverseSetValuedTableau.colSet_leftKey_zero, hcol0_L₁, colSet_keyTableau_zero]
      congr 1; ext r
      simp only [mem_compSupport_iff, Pi.add_apply, indicatorComp_apply]
      by_cases hr : r ∈ L₁
      · simp [hr]
      · have hmr : m r = 0 := by
          by_contra hne
          exact hr (hm_supp (mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne)))
        simp [hr, hmr]
    | succ k =>
      rw [ReverseSetValuedTableau.colSet_leftKey_succ, hcol0_L₁, ← hkey_γ,
        ← colSet_keyTableau_compMinAbove hm k, colSet_keyTableau, colSet_keyTableau]
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, indicatorComp_apply]
      by_cases hr : r ∈ L₁
      · constructor <;> intro h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [hr, ↓reduceIte]; omega⟩
        · have h' := (Finset.mem_filter.mp h).2; simp only [hr, ↓reduceIte] at h'; omega
      · have hmr : m r = 0 := by
          by_contra hne
          exact hr (hm_supp (mem_compSupport_iff.mpr (Nat.pos_of_ne_zero hne)))
        constructor <;> intro h
        · omega
        · have h' := (Finset.mem_filter.mp h).2; simp only [hr, ↓reduceIte, hmr] at h'; omega
  have hsh_eq : (keyTableau (T.leftKey.compWeight n)).shape =
      (keyTableau (indicatorComp L₁ + m)).shape := by
    refine YoungDiagram.eq_of_colLen_eq fun c ↦ ?_
    rw [← ReverseSemistandardTableau.card_colSet, hcol_eq c, ReverseSemistandardTableau.card_colSet]
  exact keyTableau_injective
    (ReverseSemistandardTableau.eq_of_shape_eq_of_colSet_eq hsh_eq hcol_eq)

end LeftKeyRecurrence

/-! ### Recursive Characterization of $\mathrm{RSVT}(\alpha)$ -/

section DescribeRSVT


variable {n : ℕ}

private irreducible_def inRsvtImage (α : Fin n → ℕ) (D : DiagramPair n) : Prop :=
  D ∈ (rsvtOfComp α).image (toDiagramPair n)

private lemma inRsvtImage_iff {α : Fin n → ℕ} {D : DiagramPair n} :
    inRsvtImage α D ↔ D ∈ (rsvtOfComp α).image (toDiagramPair n) := by
  rw [inRsvtImage_def]

private lemma toDiagramPair_injective_of_lt {T₁ T₂ : ReverseSetValuedTableau}
    (h₁ : ∀ i j x, x ∈ T₁.entry i j → x < n) (h₂ : ∀ i j x, x ∈ T₂.entry i j → x < n)
    (heq : toDiagramPair n T₁ = toDiagramPair n T₂) : T₁ = T₂ := by
  have h1 := rsvtOfDiagramPairOpt_toDiagramPair h₁
  have h2 := rsvtOfDiagramPairOpt_toDiagramPair h₂
  rw [heq, h2] at h1
  exact Option.some.inj h1.symm

private lemma descGet_mem_finset {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    ReverseSemistandardTableau.descGet S i ∈ S := by
  induction i generalizing S with
  | zero =>
    have hne : S.Nonempty := Finset.card_pos.mp hi
    rw [ReverseSemistandardTableau.descGet_zero, dite_eq_left hne]
    exact Finset.max'_mem S hne
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hi)
    rw [ReverseSemistandardTableau.descGet_succ, dite_eq_left hne]
    exact Finset.mem_of_mem_erase
      (ih (by rw [Finset.card_erase_of_mem (Finset.max'_mem S hne)]; omega))

private lemma exists_descGet_eq_of_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    ∃ j < S.card, ReverseSemistandardTableau.descGet S j = x := by
  induction S using Finset.strongInduction with
  | H S ihS =>
    have hne : S.Nonempty := ⟨x, hx⟩
    by_cases hmax : x = S.max' hne
    · exact ⟨0, Finset.card_pos.mpr hne,
        by rw [ReverseSemistandardTableau.descGet_zero, dite_eq_left hne, hmax]⟩
    · have hx_er : x ∈ S.erase (S.max' hne) := Finset.mem_erase.mpr ⟨hmax, hx⟩
      obtain ⟨j, hj_lt, hj_eq⟩ :=
        ihS (S.erase (S.max' hne)) (Finset.erase_ssubset (Finset.max'_mem S hne)) hx_er
      rw [Finset.card_erase_of_mem (Finset.max'_mem S hne)] at hj_lt
      refine ⟨j + 1, by omega, ?_⟩
      rw [ReverseSemistandardTableau.descGet_succ, dite_eq_left hne, hj_eq]

private lemma isRsvtDiagramPair_consColZero_of_galeSetLe {K₁ G₁ : Finset (Fin n)}
    (hdisj : Disjoint K₁ G₁) {d : DiagramPair n} (hR_d : IsRsvtDiagramPair d)
    (hgale : GaleSetLe d.colZeroKohnert K₁)
    (hG : ∀ e ∈ G₁, (d.colZeroKohnert.filter (e < ·)).card < (K₁.filter (e < ·)).card) :
    IsRsvtDiagramPair (DiagramPair.consColZero K₁ G₁ hdisj d) := by
  refine (isRsvtDiagramPair_consColZero_iff hdisj d).mpr ⟨hR_d, ?_, ?_, hG⟩
  · by_cases hemp : d.colZeroKohnert = ∅
    · simp [hemp]
    · have hne : d.colZeroKohnert.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      set r₀ := d.colZeroKohnert.min' hne
      have hsub_all : d.colZeroKohnert.filter (r₀ ≤ ·) = d.colZeroKohnert :=
        Finset.filter_true_of_mem fun x hx ↦ Finset.min'_le d.colZeroKohnert x hx
      calc
        d.colZeroKohnert.card = (d.colZeroKohnert.filter (r₀ ≤ ·)).card := by rw [hsub_all]
        _ ≤ (K₁.filter (r₀ ≤ ·)).card := hgale r₀
        _ ≤ K₁.card := Finset.card_le_card (Finset.filter_subset _ _)
  · intro i hi
    have hi_map : i < (d.colZeroKohnert.map Fin.valEmbedding).card := by
      rw [Finset.card_map]; exact hi
    set v := ReverseSemistandardTableau.descGet (d.colZeroKohnert.map Fin.valEmbedding) i
    rcases Finset.mem_map.mp (descGet_mem_finset hi_map) with ⟨r_v, _, hrv_val⟩
    simp only [Fin.valEmbedding_apply] at hrv_val
    have hcnt_d : i + 1 ≤ (d.colZeroKohnert.filter (r_v ≤ ·)).card := by
      have hinj : ∀ j ∈ Finset.range (i + 1),
          ReverseSemistandardTableau.descGet (d.colZeroKohnert.map Fin.valEmbedding) j ∈
            (d.colZeroKohnert.filter (r_v ≤ ·)).map Fin.valEmbedding := by
        intro j hj
        have hj_lt : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj_card : j < (d.colZeroKohnert.map Fin.valEmbedding).card := by
          rw [Finset.card_map]; omega
        have hv_le : v ≤
            ReverseSemistandardTableau.descGet (d.colZeroKohnert.map Fin.valEmbedding) j :=
          hj_lt.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
            (ReverseSemistandardTableau.descGet_strictAnti h hi_map).le
        rcases Finset.mem_map.mp (descGet_mem_finset hj_card) with ⟨r_j, hr_j, hrj_val⟩
        simp only [Fin.valEmbedding_apply] at hrj_val
        rw [Finset.mem_map]
        refine ⟨r_j, Finset.mem_filter.mpr ⟨hr_j, ?_⟩, hrj_val⟩
        change r_v.1 ≤ r_j.1; rw [hrv_val, hrj_val]; exact hv_le
      have hcard_le := Finset.card_le_card_of_injOn
        (f := ReverseSemistandardTableau.descGet (d.colZeroKohnert.map Fin.valEmbedding))
        hinj (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd heq (ReverseSemistandardTableau.descGet_strictAnti hlt
              (by rw [Finset.card_map]; have := Finset.mem_range.mp hj₂; omega)).ne'
          · rfl
          · exact absurd heq (ReverseSemistandardTableau.descGet_strictAnti hgt
              (by rw [Finset.card_map]; have := Finset.mem_range.mp hj₁; omega)).ne)
      rw [Finset.card_range, Finset.card_map] at hcard_le; exact hcard_le
    have hcnt_K : i + 1 ≤ (K₁.filter (r_v ≤ ·)).card := hcnt_d.trans (hgale r_v)
    by_contra hlt_u; push Not at hlt_u
    have hsub_K : (K₁.filter (r_v ≤ ·)).map Fin.valEmbedding ⊆
        (Finset.range i).image
          (ReverseSemistandardTableau.descGet (K₁.map Fin.valEmbedding)) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨r_x, hr_x, rfl⟩
      rcases Finset.mem_filter.mp hr_x with ⟨hrK, hrv_x⟩
      obtain ⟨j, hj_card, hj_eq⟩ :=
        exists_descGet_eq_of_mem (Finset.mem_map_of_mem Fin.valEmbedding hrK)
      simp only [Fin.valEmbedding_apply] at hj_eq
      rw [Finset.card_map] at hj_card
      have hji : j < i := by
        by_contra hij; push Not at hij
        have hle_u : ReverseSemistandardTableau.descGet (K₁.map Fin.valEmbedding) j ≤
            ReverseSemistandardTableau.descGet (K₁.map Fin.valEmbedding) i :=
          hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
            (ReverseSemistandardTableau.descGet_strictAnti h
              (by rw [Finset.card_map]; exact hj_card)).le
        have hv_le_rx : v ≤ r_x.1 := by dsimp only [v]; rw [← hrv_val]; exact hrv_x
        have hu_lt_v : ReverseSemistandardTableau.descGet (K₁.map Fin.valEmbedding) i < v := hlt_u
        omega
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hji, hj_eq⟩
    have hle_i := ((Finset.card_map _).symm.trans_le (Finset.card_le_card hsub_K)).trans
      ((Finset.card_image_le).trans_eq (Finset.card_range i))
    omega

/-- Recursive column-`0` characterization of `(rsvtOfComp α).image (toDiagramPair n)` on
`DiagramPair.consColZero`: membership holds iff `SubsetBruhatLe K₁ (compSupport α)`, every
`e ∈ G₁` satisfies `|(d.colZeroKohnert).filter (e < ·)| < |(K₁).filter (e < ·)|`, and
`d ∈ (rsvtOfComp (peelComp (compMaxBelow α K₁))).image (toDiagramPair n)`. -/
theorem mem_image_toDiagramPair_rsvtOfComp_consColZero_iff {α : Fin n → ℕ}
    {K₁ G₁ : Finset (Fin n)} (hdisj : Disjoint K₁ G₁) (d : DiagramPair n) :
    DiagramPair.consColZero K₁ G₁ hdisj d ∈ (rsvtOfComp α).image (toDiagramPair n) ↔
      SubsetBruhatLe K₁ (compSupport α) ∧
      (∀ e ∈ G₁, (d.colZeroKohnert.filter (e < ·)).card < (K₁.filter (e < ·)).card) ∧
      d ∈ (rsvtOfComp (peelComp (compMaxBelow α K₁))).image (toDiagramPair n) := by
  rw [← inRsvtImage_iff, ← inRsvtImage_iff]
  constructor
  · intro hmem
    rw [inRsvtImage_iff] at hmem
    rcases Finset.mem_image.mp hmem with ⟨T, hT_mem, hTD⟩
    have hT_le : T.leftKey ≤ keyTableau α := mem_rsvtOfComp_iff.mp hT_mem
    have hT_lt : ∀ i j x, x ∈ T.entry i j → x < n :=
      fun _ _ _ hx ↦ entry_lt_of_leftKey_le hT_le hx
    have hK₁ : (toDiagramPair n T).colZeroKohnert = K₁ := by
      rw [hTD, colZeroKohnert_consColZero]
    have hG₁ : (toDiagramPair n T).colZeroGhost = G₁ := by
      rw [hTD, colZeroGhost_consColZero]
    have hd : toDiagramPair n T.shiftLeft = d := by
      rw [← shiftLeft_toDiagramPair, hTD, shiftLeft_consColZero]
    have hcomp_le : CompBruhatLe (T.leftKey.compWeight n) α := by
      rw [compBruhatLe_def, ← leftKey_eq_keyTableau hT_lt]; exact hT_le
    have hsupp_T : compSupport (T.leftKey.compWeight n) = K₁ := by
      have hmap : (compSupport (T.leftKey.compWeight n)).map Fin.valEmbedding =
          K₁.map Fin.valEmbedding := by
        rw [← colSet_keyTableau_zero, ← leftKey_eq_keyTableau hT_lt,
          ReverseSetValuedTableau.colSet_leftKey_zero,
          ← map_val_colZeroKohnert_toDiagramPair hT_lt, hK₁]
      exact Finset.map_injective Fin.valEmbedding hmap
    have hK_bruhat : SubsetBruhatLe K₁ (compSupport α) :=
      hsupp_T ▸ hcomp_le.subsetBruhatLe_support
    refine ⟨hK_bruhat, fun e he ↦ ?_, ?_⟩
    · have hlt := card_filter_lt_colZeroKohnert_gt hT_lt (hG₁.symm ▸ he)
      rwa [hK₁, shiftLeft_toDiagramPair, hd] at hlt
    · obtain ⟨m, hm_opt, hm_eq⟩ := compWeight_leftKey_consColZero hT_lt
      rw [hK₁] at hm_opt hm_eq
      rw [hm_eq] at hcomp_le
      have hcard_eq : K₁.card = (compSupport α).card :=
        (subsetBruhatLe_iff_galeSetLe.mp hK_bruhat).1
      obtain ⟨M, hM_opt, hγ_peel⟩ :=
        (compMinAboveOpt_add_iff_compMaxBelowOpt_peel hcard_eq).mp ⟨m, hm_opt, hcomp_le⟩
      have hM_eq : compMaxBelow α K₁ = M := by rw [compMaxBelow_def, hM_opt]; rfl
      rw [inRsvtImage_iff]
      have hT_sh_lt : ∀ i j x, x ∈ T.shiftLeft.entry i j → x < n := fun i j x hx ↦ by
        rw [T.shiftLeft_entry] at hx; exact hT_lt i (j + 1) x hx
      have hT_sh_rsvt : T.shiftLeft ∈ rsvtOfComp (peelComp (compMaxBelow α K₁)) := by
        refine mem_rsvtOfComp_iff.mpr ?_
        rw [leftKey_eq_keyTableau hT_sh_lt, ← compBruhatLe_def, hM_eq]
        exact hγ_peel
      exact hd ▸ Finset.mem_image_of_mem (toDiagramPair n) hT_sh_rsvt
  · rintro ⟨hK, hG, hd_mem⟩
    rw [inRsvtImage_iff] at hd_mem ⊢
    rcases Finset.mem_image.mp hd_mem with ⟨t, ht_mem, htd⟩
    have ht_le : t.leftKey ≤ keyTableau (peelComp (compMaxBelow α K₁)) :=
      mem_rsvtOfComp_iff.mp ht_mem
    have ht_lt : ∀ i j x, x ∈ t.entry i j → x < n :=
      fun _ _ _ hx ↦ entry_lt_of_leftKey_le ht_le hx
    set γ := t.leftKey.compWeight n
    have hγ_le : CompBruhatLe γ (peelComp (compMaxBelow α K₁)) := by
      rw [compBruhatLe_def, ← leftKey_eq_keyTableau ht_lt]; exact ht_le
    have hM_opt : compMaxBelowOpt α K₁ = some (compMaxBelow α K₁) :=
      compMaxBelowOpt_eq_some_of_subsetBruhatLe hK
    have hcard_eq : K₁.card = (compSupport α).card :=
      (subsetBruhatLe_iff_galeSetLe.mp hK).1
    obtain ⟨m, hm_opt, hm_le⟩ :=
      (compMinAboveOpt_add_iff_compMaxBelowOpt_peel hcard_eq).mpr
        ⟨compMaxBelow α K₁, hM_opt, hγ_le⟩
    have hgale_γ : GaleSetLe (compSupport γ) K₁ :=
      (compMinAboveOpt_isSome_iff_galeSetLe γ K₁).mp (by rw [hm_opt]; rfl)
    have hsupp_γ : compSupport γ = d.colZeroKohnert := by
      have hmap : (compSupport γ).map Fin.valEmbedding = d.colZeroKohnert.map Fin.valEmbedding := by
        rw [← colSet_keyTableau_zero, ← leftKey_eq_keyTableau ht_lt,
          ReverseSetValuedTableau.colSet_leftKey_zero, ← htd,
          map_val_colZeroKohnert_toDiagramPair ht_lt]
      exact Finset.map_injective Fin.valEmbedding hmap
    have hgale_d : GaleSetLe d.colZeroKohnert K₁ := hsupp_γ ▸ hgale_γ
    have hR_d : IsRsvtDiagramPair d := htd ▸ isRsvtDiagramPair_toDiagramPair ht_lt
    have hR_D : IsRsvtDiagramPair (DiagramPair.consColZero K₁ G₁ hdisj d) :=
      isRsvtDiagramPair_consColZero_of_galeSetLe hdisj hR_d hgale_d hG
    let T := rsvtOfDiagramPair (DiagramPair.consColZero K₁ G₁ hdisj d) hR_D
    have hTD : toDiagramPair n T = DiagramPair.consColZero K₁ G₁ hdisj d :=
      toDiagramPair_rsvtOfDiagramPair hR_D
    have hT_lt : ∀ i j x, x ∈ T.entry i j → x < n :=
      fun _ _ _ hx ↦ entry_lt_of_rsvtOfDiagramPair hR_D hx
    have hT_sh_eq : T.shiftLeft = t := by
      refine toDiagramPair_injective_of_lt (fun i j x hx ↦ ?_) ht_lt ?_
      · rw [T.shiftLeft_entry] at hx; exact hT_lt i (j + 1) x hx
      · rw [← shiftLeft_toDiagramPair, hTD, shiftLeft_consColZero, htd]
    obtain ⟨m', hm'_opt, hm'_eq⟩ := compWeight_leftKey_consColZero hT_lt
    rw [hTD, colZeroKohnert_consColZero] at hm'_opt hm'_eq
    rw [hT_sh_eq] at hm'_opt
    have hm_eq : m' = m := Option.some.inj (hm'_opt.symm.trans hm_opt)
    rw [hm_eq] at hm'_eq
    have hT_rsvt : T ∈ rsvtOfComp α := by
      refine mem_rsvtOfComp_iff.mpr ?_
      rw [leftKey_eq_keyTableau hT_lt, ← compBruhatLe_def, hm'_eq]
      exact hm_le
    exact hTD ▸ Finset.mem_image_of_mem (toDiagramPair n) hT_rsvt

/-- Recursive column-peeling characterization of `D ∈ (rsvtOfComp α).image (toDiagramPair n)` for
arbitrary `D : DiagramPair n`. -/
theorem mem_image_toDiagramPair_rsvtOfComp_iff_peel {α : Fin n → ℕ} {D : DiagramPair n} :
    D ∈ (rsvtOfComp α).image (toDiagramPair n) ↔
      SubsetBruhatLe D.colZeroKohnert (compSupport α) ∧
      (∀ e ∈ D.colZeroGhost,
        (D.shiftLeft.colZeroKohnert.filter (e < ·)).card < (D.colZeroKohnert.filter (e < ·)).card) ∧
      D.shiftLeft ∈
        (rsvtOfComp (peelComp (compMaxBelow α D.colZeroKohnert))).image (toDiagramPair n) := by
  conv_lhs => rw [← consColZero_shiftLeft D]
  exact mem_image_toDiagramPair_rsvtOfComp_consColZero_iff D.disjoint_colZero D.shiftLeft

end DescribeRSVT

/-! ### Equivalence $\mathrm{RSSYT}(\alpha) = \mathrm{KD}(\alpha)$ and $\mathrm{RSVT}$ Inclusion -/

section RssytEqKdAndInclusion


variable {n : ℕ}

private theorem image_rssytOfComp_eq_kohnertDiagrams_aux (M : ℕ) :
    ∀ (α : Fin n → ℕ), (∀ i : Fin n, α i ≤ M) →
      (rssytOfComp α).image (fun S ↦ toDiagramPair n S.toSetValued) =
        (kohnertDiagrams α).image DiagramPair.ofDiagram := by
  induction M with
  | zero =>
    intro α hM
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hM i)
    have hα_anti : Antitone α := by rw [hα0]; exact fun _ _ _ ↦ le_rfl
    rw [rssytOfComp_of_antitone hα_anti, kohnertDiagrams_of_antitone hα_anti,
      Finset.image_singleton, Finset.image_singleton]
    congr 1
    refine DiagramPair.ext ?_ ?_
    · ext ⟨r, c⟩
      simp only [mem_toDiagramPair_kohnert_iff, ReverseSemistandardTableau.toSetValued_shape,
        keyTableau_shape, ReverseSetValuedTableau.leadingTableau_toSetValued,
        ofDiagram_kohnert, mem_skylineDiagram_iff, hα0, Pi.zero_apply, Nat.not_lt_zero,
        iff_false]
      rintro ⟨i, hi, _⟩
      have : (i, c) ∈ compShape (0 : Fin n → ℕ) := hi
      rw [YoungDiagram.mem_iff_lt_colLen, colLen_compShape] at this
      simp at this
    · ext ⟨r, c⟩; simp
  | succ m ih =>
    intro α hM
    ext D
    rw [← filter_ghost_empty_image_rsvtOfComp, Finset.mem_filter]
    constructor
    · rintro ⟨hD_rsvt, hghost⟩
      obtain ⟨hK, _, hd_rsvt⟩ := mem_image_toDiagramPair_rsvtOfComp_iff_peel.mp hD_rsvt
      have hsh_ghost : D.shiftLeft.ghost = ∅ := by
        rw [shiftLeft_ghost, hghost]; ext ⟨r, c⟩; simp
      have hpeel_le : ∀ i : Fin n, peelComp (compMaxBelow α D.colZeroKohnert) i ≤ m :=
        peelComp_compMaxBelow_le_of_le_succ hM hK
      have hd_mem : D.shiftLeft ∈
          (rssytOfComp (peelComp (compMaxBelow α D.colZeroKohnert))).image
            (fun S ↦ toDiagramPair n S.toSetValued) := by
        rw [← filter_ghost_empty_image_rsvtOfComp]
        exact Finset.mem_filter.mpr ⟨hd_rsvt, hsh_ghost⟩
      rw [ih _ hpeel_le, Finset.mem_image] at hd_mem
      rcases hd_mem with ⟨dk, hdk_kd, hdk_eq⟩
      refine Finset.mem_image.mpr ⟨D.kohnert, ?_, DiagramPair.ext rfl hghost.symm⟩
      rw [mem_kohnertDiagrams_iff_peel]
      refine ⟨hK, ?_⟩
      have hsh_k : dk = shiftDiagramLeft D.kohnert := by
        have := congrArg DiagramPair.kohnert hdk_eq
        simpa only [shiftLeft_kohnert, ofDiagram_kohnert] using this
      rwa [← hsh_k]
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨K, hK_kd, rfl⟩
      rw [mem_kohnertDiagrams_iff_peel] at hK_kd
      rcases hK_kd with ⟨hK, hd_kd⟩
      have hpeel_le : ∀ i : Fin n, peelComp (compMaxBelow α (diagramColSet K 0)) i ≤ m :=
        peelComp_compMaxBelow_le_of_le_succ hM hK
      have hd_mem : DiagramPair.ofDiagram (shiftDiagramLeft K) ∈
          (rssytOfComp (peelComp (compMaxBelow α (diagramColSet K 0)))).image
            (fun S ↦ toDiagramPair n S.toSetValued) := by
        rw [ih _ hpeel_le]
        exact Finset.mem_image_of_mem _ hd_kd
      rw [← filter_ghost_empty_image_rsvtOfComp, Finset.mem_filter] at hd_mem
      refine ⟨mem_image_toDiagramPair_rsvtOfComp_iff_peel.mpr ?_, rfl⟩
      have hcolK : (DiagramPair.ofDiagram K).colZeroKohnert = diagramColSet K 0 := rfl
      have hshK : (DiagramPair.ofDiagram K).shiftLeft =
          DiagramPair.ofDiagram (shiftDiagramLeft K) :=
        DiagramPair.ext rfl (by ext ⟨r, c⟩; simp)
      rw [hcolK, hshK]
      refine ⟨hK, fun e he ↦ ?_, hd_mem.1⟩
      simp [DiagramPair.colZeroGhost_def] at he

/-- Under the diagram-pair embedding `S ↦ toDiagramPair n S.toSetValued`, `rssytOfComp α`
coincides with `(kohnertDiagrams α).image DiagramPair.ofDiagram`. -/
theorem image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams (α : Fin n → ℕ) :
    (rssytOfComp α).image (fun S ↦ toDiagramPair n S.toSetValued) =
      (kohnertDiagrams α).image DiagramPair.ofDiagram :=
  image_rssytOfComp_eq_kohnertDiagrams_aux (Finset.univ.sup α) α
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i))

/-- Equality of the reverse semistandard tableau generating polynomial `rssytKeyPolynomial R α`
and the Kohnert polynomial `kohnertPolynomial R α`. -/
theorem rssytKeyPolynomial_eq_kohnertPolynomial (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    rssytKeyPolynomial R α = kohnertPolynomial R α := by
  rw [← lascouxPolynomial_zero R α, lascouxPolynomial_eq_sum_image_toDiagramPair]
  have hsum :
      (∑ D ∈ (rsvtOfComp α).image (toDiagramPair n),
        MvPolynomial.C ((0 : R) ^ D.excess) * compMonomial R D.weight) =
      ∑ D ∈ ((rsvtOfComp α).image (toDiagramPair n)).filter (fun D ↦ D.excess = 0),
        compMonomial R D.weight := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases hex : D.excess = 0 <;> simp [hex, zero_pow]
  have hfilt :
      ((rsvtOfComp α).image (toDiagramPair n)).filter (fun D ↦ D.excess = 0) =
        (kohnertDiagrams α).image DiagramPair.ofDiagram := by
    have heq : ((rsvtOfComp α).image (toDiagramPair n)).filter (fun D ↦ D.excess = 0) =
        ((rsvtOfComp α).image (toDiagramPair n)).filter (fun D ↦ D.ghost = ∅) :=
      Finset.filter_congr fun D _ ↦ by rw [DiagramPair.excess_def, Finset.card_eq_zero]
    rw [heq, filter_ghost_empty_image_rsvtOfComp,
      image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams]
  rw [hsum, hfilt, Finset.sum_image (fun _ _ _ _ h ↦ DiagramPair.ofDiagram_injective h),
    kohnertPolynomial_def]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [weight_ofDiagram]

/-- Equality of the RSSYT key polynomial and the Demazure key polynomial `keyPolynomial R α`. -/
theorem rssytKeyPolynomial_eq_keyPolynomial (R : Type*) [CommRing R] (α : Fin n → ℕ) :
    rssytKeyPolynomial R α = keyPolynomial R α := by
  rw [rssytKeyPolynomial_eq_kohnertPolynomial, keyPolynomial_eq_kohnertPolynomial]

private theorem mem_rsvtOfComp_of_kohnertDiagrams_aux (M : ℕ) :
    ∀ (α γ : Fin n → ℕ), (∀ i : Fin n, γ i ≤ M) →
      ∀ {D : DiagramPair n},
        inRsvtImage α D →
        D.kohnert ∈ kohnertDiagrams γ →
        inRsvtImage γ D := by
  induction M with
  | zero =>
    intro α γ hM D hDα hKγ
    rw [inRsvtImage_iff] at hDα ⊢
    have hγ0 : γ = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hM i)
    have hγ_anti : Antitone γ := by rw [hγ0]; exact fun _ _ _ ↦ le_rfl
    rw [kohnertDiagrams_of_antitone hγ_anti, Finset.mem_singleton] at hKγ
    have hK0 : D.kohnert = ∅ := by
      rw [hKγ]; ext ⟨r, c⟩; simp [mem_skylineDiagram_iff, hγ0]
    have hD_eq : D = DiagramPair.ofDiagram ∅ := by
      rcases Finset.mem_image.mp hDα with ⟨T, hT_mem, rfl⟩
      have hT_lt : ∀ i j x, x ∈ T.entry i j → x < n :=
        fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hT_mem) hx
      have hR := isRsvtDiagramPair_toDiagramPair hT_lt
      refine DiagramPair.ext hK0 ?_
      ext ⟨r, c⟩
      simp only [ofDiagram_ghost, Finset.notMem_empty, iff_false]
      intro hg
      have hcol_empty : diagramColSet (toDiagramPair n T).kohnert c = ∅ := by
        ext x; simp [mem_diagramColSet_iff, hK0]
      have hlt := hR.2.2 c r (mem_diagramColSet_iff.mpr hg)
      rw [hcol_empty] at hlt; simp at hlt
    rw [hD_eq]
    have h0_mem : DiagramPair.ofDiagram (∅ : Diagram n) ∈
        (kohnertDiagrams γ).image DiagramPair.ofDiagram := by
      rw [kohnertDiagrams_of_antitone hγ_anti, Finset.image_singleton, Finset.mem_singleton]
      congr 1; ext ⟨r, c⟩; simp [mem_skylineDiagram_iff, hγ0]
    rw [← image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams,
      ← filter_ghost_empty_image_rsvtOfComp, Finset.mem_filter] at h0_mem
    exact h0_mem.1
  | succ m ih =>
    intro α γ hM D hDα hKγ
    obtain ⟨_, hG_α, hd_α⟩ :=
      mem_image_toDiagramPair_rsvtOfComp_iff_peel.mp (inRsvtImage_iff.mp hDα)
    rw [mem_kohnertDiagrams_iff_peel] at hKγ
    rcases hKγ with ⟨hK_γ, hd_γ⟩
    have hcol0 : diagramColSet D.kohnert 0 = D.colZeroKohnert := rfl
    rw [hcol0] at hK_γ hd_γ
    have hpeel_le : ∀ i : Fin n, peelComp (compMaxBelow γ D.colZeroKohnert) i ≤ m :=
      peelComp_compMaxBelow_le_of_le_succ hM hK_γ
    have hd_γ' := inRsvtImage_iff.mp <| ih
      (peelComp (compMaxBelow α D.colZeroKohnert))
      (peelComp (compMaxBelow γ D.colZeroKohnert)) hpeel_le
      (inRsvtImage_iff.mpr hd_α) hd_γ
    have hres := (@mem_image_toDiagramPair_rsvtOfComp_iff_peel n γ D).mpr ⟨hK_γ, hG_α, hd_γ'⟩
    exact inRsvtImage_iff.mpr hres

/-- Leading-diagram transfer for diagram-pair images of reverse set-valued tableaux: if
`D ∈ (rsvtOfComp α).image (toDiagramPair n)` and `D.kohnert ∈ kohnertDiagrams γ`, then
`D ∈ (rsvtOfComp γ).image (toDiagramPair n)`. -/
theorem mem_rsvtOfComp_of_kohnertDiagrams {α γ : Fin n → ℕ} {D : DiagramPair n}
    (hDα : D ∈ (rsvtOfComp α).image (toDiagramPair n))
    (hKγ : D.kohnert ∈ kohnertDiagrams γ) :
    D ∈ (rsvtOfComp γ).image (toDiagramPair n) :=
  inRsvtImage_iff.mp <| mem_rsvtOfComp_of_kohnertDiagrams_aux (Finset.univ.sup γ) α γ
    (fun i ↦ Finset.le_sup (f := γ) (Finset.mem_univ i)) (inRsvtImage_iff.mpr hDα) hKγ

/-- Leading-diagram transfer on `ReverseSetValuedTableau`: if `T ∈ rsvtOfComp α` and
`(toDiagramPair n T).kohnert ∈ kohnertDiagrams γ`, then `T ∈ rsvtOfComp γ`. -/
theorem rsvt_mem_rsvtOfComp_of_kohnert {α γ : Fin n → ℕ} {T : ReverseSetValuedTableau}
    (hTα : T ∈ rsvtOfComp α) (hKγ : (toDiagramPair n T).kohnert ∈ kohnertDiagrams γ) :
    T ∈ rsvtOfComp γ := by
  have hDγ := mem_rsvtOfComp_of_kohnertDiagrams (Finset.mem_image_of_mem _ hTα) hKγ
  rcases Finset.mem_image.mp hDγ with ⟨T', hT'γ, heq⟩
  have hT_lt : ∀ i j x, x ∈ T.entry i j → x < n :=
    fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hTα) hx
  have hT'_lt : ∀ i j x, x ∈ T'.entry i j → x < n :=
    fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hT'γ) hx
  have hTeq : T' = T := toDiagramPair_injective_of_lt hT'_lt hT_lt heq
  exact hTeq ▸ hT'γ

end RssytEqKdAndInclusion

end Papers.arxiv_2206_08993

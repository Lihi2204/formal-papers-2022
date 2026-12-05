module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/


public import Papers.arxiv_2210_07306.Defs

import Mathlib.Data.Finset.Sort

/-!
# Canonical `YoungDiagram` Equivalence for Stripe Diagrams

This module establishes the bijection between the formal stripe representation of Young diagrams
`Papers.arxiv_2210_07306.YoungStripeDiagram w h` (§1) and Mathlib's canonical `YoungDiagram`
type with outer corners `YoungDiagram.corners`, together with boundary cases at `w = 0` and `h = 0`.

## Main declarations

- `Papers.arxiv_2210_07306.YoungStripeDiagram.steps_pos`
- `Papers.arxiv_2210_07306.youngStripeEquivYoungDiagram`
- `Papers.arxiv_2210_07306.steps_eq_corners_card`
- `Papers.arxiv_2210_07306.oddStepCount_eq_card_oddCornerYoungDiagrams`
- `Papers.arxiv_2210_07306.evenStepCount_eq_card_evenCornerYoungDiagrams`

## Source correspondence

- §1, p. 1 (equivalence between formal stripe diagrams and canonical Young diagrams with outer
  corners): `youngStripeEquivYoungDiagram`, `steps_eq_corners_card`,
  `oddStepCount_eq_card_oddCornerYoungDiagrams`, `evenStepCount_eq_card_evenCornerYoungDiagrams`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Section 1: Canonical `YoungDiagram` equivalence and edge cases -/

/-- Any `YoungStripeDiagram w h` has at least one step (`1 ≤ D.steps`). -/
theorem YoungStripeDiagram.steps_pos {w h : ℕ} (D : YoungStripeDiagram w h) : 0 < D.steps := by
  rw [YoungStripeDiagram.steps_def, Finset.card_pos]
  exact ⟨D.stripe ⟨0, D.height_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private def stripeToYoungDiagram {w h : ℕ} (D : YoungStripeDiagram w h) : YoungDiagram where
  cells := (Finset.range h ×ˢ Finset.range w).filter fun c ↦
    ∃ hi : c.1 < h, c.2 < D.stripe ⟨h - 1 - c.1, by omega⟩
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢
    rcases ha with ⟨⟨_, _⟩, hia, hja⟩
    have hb1 : b.1 < h := lt_of_le_of_lt hba.1 hia
    have hidx : (⟨h - 1 - a.1, by omega⟩ : Fin h) ≤ ⟨h - 1 - b.1, by omega⟩ := by
      change h - 1 - a.1 ≤ h - 1 - b.1
      have := hba.1
      omega
    have hjb : b.2 < D.stripe ⟨h - 1 - b.1, by omega⟩ :=
      lt_of_le_of_lt hba.2 (lt_of_lt_of_le hja (D.mono hidx))
    exact ⟨⟨hb1, lt_of_lt_of_le hjb (D.stripe_le_width _)⟩, hb1, hjb⟩

private lemma mem_stripeToYoungDiagram_iff {w h : ℕ} (D : YoungStripeDiagram w h) {i j : ℕ} :
    (i, j) ∈ stripeToYoungDiagram D ↔ ∃ hi : i < h, j < D.stripe ⟨h - 1 - i, by omega⟩ := by
  change (i, j) ∈ (stripeToYoungDiagram D).cells ↔ _
  simp only [stripeToYoungDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, hi, hj⟩; exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩; exact ⟨⟨hi, lt_of_lt_of_le hj (D.stripe_le_width _)⟩, hi, hj⟩

private lemma rowLen_stripeToYoungDiagram_of_lt {w h : ℕ} (D : YoungStripeDiagram w h) {i : ℕ}
    (hi : i < h) :
    (stripeToYoungDiagram D).rowLen i = D.stripe ⟨h - 1 - i, by omega⟩ := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hlt : D.stripe ⟨h - 1 - i, by omega⟩ < (stripeToYoungDiagram D).rowLen i := by omega
    have hmem := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    rw [mem_stripeToYoungDiagram_iff] at hmem
    rcases hmem with ⟨_, hcontra⟩
    omega
  · by_contra hgt
    have hlt : (stripeToYoungDiagram D).rowLen i < D.stripe ⟨h - 1 - i, by omega⟩ := by omega
    have hmem : (i, (stripeToYoungDiagram D).rowLen i) ∈ stripeToYoungDiagram D :=
      (mem_stripeToYoungDiagram_iff D).mpr ⟨hi, hlt⟩
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
    exact lt_irrefl _ hmem

private lemma rowLen_stripeToYoungDiagram_of_le {w h : ℕ} (D : YoungStripeDiagram w h) {i : ℕ}
    (hi : h ≤ i) :
    (stripeToYoungDiagram D).rowLen i = 0 := by
  by_contra hne
  have hpos : 0 < (stripeToYoungDiagram D).rowLen i := Nat.pos_of_ne_zero hne
  have hmem := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  rw [mem_stripeToYoungDiagram_iff] at hmem
  rcases hmem with ⟨hilt, _⟩
  omega

private lemma rowLen_zero_stripeToYoungDiagram {w h : ℕ} (D : YoungStripeDiagram w h) :
    (stripeToYoungDiagram D).rowLen 0 = w := by
  rw [rowLen_stripeToYoungDiagram_of_lt D D.height_pos]
  simpa using D.last_eq

private lemma colLen_zero_stripeToYoungDiagram {w h : ℕ} (D : YoungStripeDiagram w h) :
    (stripeToYoungDiagram D).colLen 0 = h := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hlt : h < (stripeToYoungDiagram D).colLen 0 := by omega
    have hmem := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [mem_stripeToYoungDiagram_iff] at hmem
    rcases hmem with ⟨hcontra, _⟩
    omega
  · by_contra hgt
    have hlt : (stripeToYoungDiagram D).colLen 0 < h := by omega
    have hpos := D.stripe_pos ⟨h - 1 - (stripeToYoungDiagram D).colLen 0, by omega⟩
    have hmem : ((stripeToYoungDiagram D).colLen 0, 0) ∈ stripeToYoungDiagram D :=
      (mem_stripeToYoungDiagram_iff D).mpr ⟨hlt, by omega⟩
    rw [YoungDiagram.mem_iff_lt_colLen] at hmem
    exact lt_irrefl _ hmem

/-- Explicit bijection between `YoungStripeDiagram w h` and canonical `YoungDiagram`s `μ` of
width `μ.rowLen 0 = w` and height `μ.colLen 0 = h` (when `0 < w` and `0 < h`), reversing row
order so that row `i < h` of `μ` has length `D.stripe ⟨h - 1 - i, ...⟩`. -/
def youngStripeEquivYoungDiagram {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    YoungStripeDiagram w h ≃ { μ : YoungDiagram // μ.rowLen 0 = w ∧ μ.colLen 0 = h } where
  toFun D := ⟨stripeToYoungDiagram D,
    rowLen_zero_stripeToYoungDiagram D, colLen_zero_stripeToYoungDiagram D⟩
  invFun μ :=
    { height_pos := hh
      stripe := fun i ↦ μ.1.rowLen (h - 1 - i.val)
      stripe_pos := fun i ↦ by
        by_cases hi : i.val = h - 1
        · have h0 : h - 1 - i.val = 0 := by omega
          rw [h0, μ.2.1]
          exact hw
        · have hi_lt := i.isLt
          have hlt : h - 1 - i.val < μ.1.colLen 0 := by rw [μ.2.2]; omega
          exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      mono := fun i₁ i₂ hle ↦ by
        apply μ.1.rowLen_anti
        change i₁.val ≤ i₂.val at hle
        omega
      last_eq := by
        have h0 : h - 1 - (h - 1) = 0 := Nat.sub_self (h - 1)
        change μ.1.rowLen (h - 1 - (h - 1)) = w
        rw [h0, μ.2.1] }
  left_inv D := by
    ext i
    have hi := i.isLt
    change (stripeToYoungDiagram D).rowLen (h - 1 - i.val) = D.stripe i
    rw [rowLen_stripeToYoungDiagram_of_lt D (by omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)
  right_inv μ := by
    ext ⟨i, j⟩
    change (i, j) ∈ stripeToYoungDiagram _ ↔ (i, j) ∈ μ.1
    rw [mem_stripeToYoungDiagram_iff]
    constructor
    · rintro ⟨hi, hj⟩
      have hidx : h - 1 - (h - 1 - i) = i := by omega
      change j < μ.1.rowLen (h - 1 - (h - 1 - i)) at hj
      rw [hidx] at hj
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
    · intro hmem
      have hi : i < h := by rw [← μ.2.2]; exact YoungDiagram.lt_colLen_zero_of_mem hmem
      refine ⟨hi, ?_⟩
      change j < μ.1.rowLen (h - 1 - (h - 1 - i))
      have hidx : h - 1 - (h - 1 - i) = i := by omega
      rw [hidx]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hmem

@[simp]
theorem mem_youngStripeEquivYoungDiagram_iff {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (D : YoungStripeDiagram w h) {i j : ℕ} :
    (i, j) ∈ (youngStripeEquivYoungDiagram hw hh D).1 ↔
      ∃ hi : i < h, j < D.stripe ⟨h - 1 - i, by omega⟩ :=
  mem_stripeToYoungDiagram_iff D

/-- For `i < h`, the `i`-th row of `(youngStripeEquivYoungDiagram hw hh D).1` has length
`D.stripe ⟨h - 1 - i, ...⟩`. -/
theorem rowLen_youngStripeEquivYoungDiagram_of_lt {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (D : YoungStripeDiagram w h) {i : ℕ} (hi : i < h) :
    (youngStripeEquivYoungDiagram hw hh D).1.rowLen i = D.stripe ⟨h - 1 - i, by omega⟩ :=
  rowLen_stripeToYoungDiagram_of_lt D hi

/-- For `h ≤ i`, the `i`-th row of `(youngStripeEquivYoungDiagram hw hh D).1` has length `0`. -/
theorem rowLen_youngStripeEquivYoungDiagram_of_le {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (D : YoungStripeDiagram w h) {i : ℕ} (hi : h ≤ i) :
    (youngStripeEquivYoungDiagram hw hh D).1.rowLen i = 0 :=
  rowLen_stripeToYoungDiagram_of_le D hi

@[simp]
theorem stripe_symm_youngStripeEquivYoungDiagram {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (μ : { μ : YoungDiagram // μ.rowLen 0 = w ∧ μ.colLen 0 = h }) (i : Fin h) :
    ((youngStripeEquivYoungDiagram hw hh).symm μ).stripe i = μ.1.rowLen (h - 1 - i.val) := by
  rfl

/-- The step count `D.steps` of a stripe diagram `D : YoungStripeDiagram w h` equals the number of
outer corners `(YoungDiagram.corners (youngStripeEquivYoungDiagram hw hh D).1).card` of the
corresponding `YoungDiagram`. -/
theorem steps_eq_corners_card {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (D : YoungStripeDiagram w h) :
    D.steps = (YoungDiagram.corners (youngStripeEquivYoungDiagram hw hh D).1).card := by
  classical
  let μ : YoungDiagram := (youngStripeEquivYoungDiagram hw hh D).1
  have hcol : μ.colLen 0 = h := (youngStripeEquivYoungDiagram hw hh D).2.2
  rw [YoungStripeDiagram.steps_def]
  symm
  refine Finset.card_bij (fun c _ ↦ c.2 + 1) ?_ ?_ ?_
  · intro c hc
    rw [YoungDiagram.mem_corners] at hc
    have hfst : c.1 < h := by rw [← hcol]; exact hc.fst_lt_colLen_zero
    have hrow : μ.rowLen c.1 = c.2 + 1 := hc.rowLen_eq_snd_add_one
    rw [Finset.mem_image]
    refine ⟨⟨h - 1 - c.1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [← rowLen_youngStripeEquivYoungDiagram_of_lt hw hh D hfst]
    exact hrow
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [YoungDiagram.mem_corners] at hc₁ hc₂
    have hsnd : c₁.2 = c₂.2 := Nat.succ.inj heq
    have ht1 : YoungDiagram.IsCorner μ.transpose c₁.swap :=
      (YoungDiagram.isCorner_transpose (μ := μ) (c := c₁.swap)).mpr (by simpa using hc₁)
    have ht2 : YoungDiagram.IsCorner μ.transpose c₂.swap :=
      (YoungDiagram.isCorner_transpose (μ := μ) (c := c₂.swap)).mpr (by simpa using hc₂)
    exact Prod.swap_inj.mp (ht1.eq_of_fst_eq ht2 hsnd)
  · intro s hs
    let S : Finset (Fin h) := Finset.univ.filter fun k : Fin h ↦ D.stripe k = s
    have hS : S.Nonempty := by
      rw [Finset.mem_image] at hs
      rcases hs with ⟨k, _, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let k₀ : Fin h := S.min' hS
    have hk₀_lt := k₀.isLt
    have hk₀_mem : D.stripe k₀ = s := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hs_pos : 1 ≤ s := hk₀_mem ▸ D.stripe_pos k₀
    let i : ℕ := h - 1 - k₀.val
    let j : ℕ := s - 1
    refine ⟨(i, j), ?_, by dsimp [j]; omega⟩
    rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
    have hi_lt : i < h := by dsimp [i]; omega
    have hrow_i : μ.rowLen i = j + 1 := by
      rw [rowLen_youngStripeEquivYoungDiagram_of_lt hw hh D hi_lt]
      have hk_eq : (⟨h - 1 - i, by omega⟩ : Fin h) = k₀ := Fin.ext (by dsimp [i]; omega)
      rw [hk_eq, hk₀_mem]
      dsimp [j]
      omega
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow_i]; omega), ?_, ?_⟩
    · rw [YoungDiagram.mem_iff_lt_rowLen, hrow_i]
      omega
    · rw [YoungDiagram.mem_iff_lt_rowLen]
      by_cases hk0 : k₀.val = 0
      · have hi1 : h ≤ i + 1 := by dsimp [i]; omega
        rw [rowLen_youngStripeEquivYoungDiagram_of_le hw hh D hi1]
        omega
      · have hi1 : i + 1 < h := by dsimp [i]; omega
        rw [rowLen_youngStripeEquivYoungDiagram_of_lt hw hh D hi1]
        let k₁ : Fin h := ⟨k₀.val - 1, by omega⟩
        have hk₁_lt : k₁ < k₀ := by change k₀.val - 1 < k₀.val; omega
        have hk₁_notMem : k₁ ∉ S := fun hmem ↦ not_lt_of_ge (S.min'_le k₁ hmem) hk₁_lt
        have hk₁_ne : D.stripe k₁ ≠ s := by simpa [S, Finset.mem_filter] using hk₁_notMem
        have hk₁_le : D.stripe k₁ ≤ D.stripe k₀ := D.mono hk₁_lt.le
        have hk₁_idx : (⟨h - 1 - (i + 1), by omega⟩ : Fin h) = k₁ :=
          Fin.ext (by dsimp [i, k₁]; omega)
        rw [hk₁_idx]
        dsimp [j]
        omega

private lemma card_stepDiagrams_eq_card_cornerYoungDiagrams {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (YoungStripeDiagram w h)).filter fun D ↦ P D.steps).card =
      ((youngDiagramFinset w h).filter fun μ ↦ P (YoungDiagram.corners μ).card).card := by
  refine Finset.card_bij (fun D _ ↦ (youngStripeEquivYoungDiagram hw hh D).1) ?_ ?_ ?_
  · intro D hD
    rw [Finset.mem_filter] at hD ⊢
    refine ⟨mem_youngDiagramFinset.mpr (youngStripeEquivYoungDiagram hw hh D).2, ?_⟩
    rw [← steps_eq_corners_card hw hh D]
    exact hD.2
  · intro D₁ _ D₂ _ heq
    exact (youngStripeEquivYoungDiagram hw hh).injective (Subtype.ext heq)
  · intro μ hμ
    rw [Finset.mem_filter, mem_youngDiagramFinset] at hμ
    refine ⟨(youngStripeEquivYoungDiagram hw hh).symm ⟨μ, hμ.1⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let D := (youngStripeEquivYoungDiagram hw hh).symm ⟨μ, hμ.1⟩
      have hcard := steps_eq_corners_card hw hh D
      rw [Equiv.apply_symm_apply] at hcard
      rw [hcard]
      exact hμ.2
    · exact congrArg Subtype.val ((youngStripeEquivYoungDiagram hw hh).apply_symm_apply ⟨μ, hμ.1⟩)

/-- For `0 < w` and `0 < h`, `oddStepCount w h` equals `(oddCornerYoungDiagrams w h).card`. -/
theorem oddStepCount_eq_card_oddCornerYoungDiagrams {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    oddStepCount w h = (oddCornerYoungDiagrams w h).card := by
  classical
  rw [oddStepCount_def]
  have h1 : oddStepDiagrams w h =
      (Finset.univ : Finset (YoungStripeDiagram w h)).filter fun D ↦ Odd D.steps := by
    ext D; simp [mem_oddStepDiagrams]
  have h2 : oddCornerYoungDiagrams w h =
      (youngDiagramFinset w h).filter fun μ ↦ Odd (YoungDiagram.corners μ).card := by
    ext μ; simp [mem_oddCornerYoungDiagrams]
  rw [h1, h2]
  exact card_stepDiagrams_eq_card_cornerYoungDiagrams hw hh Odd

/-- For `0 < w` and `0 < h`, `evenStepCount w h` equals `(evenCornerYoungDiagrams w h).card`. -/
theorem evenStepCount_eq_card_evenCornerYoungDiagrams {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    evenStepCount w h = (evenCornerYoungDiagrams w h).card := by
  classical
  rw [evenStepCount_def]
  have h1 : evenStepDiagrams w h =
      (Finset.univ : Finset (YoungStripeDiagram w h)).filter fun D ↦ Even D.steps := by
    ext D; simp [mem_evenStepDiagrams]
  have h2 : evenCornerYoungDiagrams w h =
      (youngDiagramFinset w h).filter fun μ ↦ Even (YoungDiagram.corners μ).card := by
    ext μ; simp [mem_evenCornerYoungDiagrams]
  rw [h1, h2]
  exact card_stepDiagrams_eq_card_cornerYoungDiagrams hw hh Even

/-- `oddStepDiagrams 0 h` is empty for every `h`. -/
theorem oddStepDiagrams_zero_left (h : ℕ) : oddStepDiagrams 0 h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro D _
  exact Nat.not_lt_zero 0 D.width_pos

/-- `evenStepDiagrams 0 h` is empty for every `h`. -/
theorem evenStepDiagrams_zero_left (h : ℕ) : evenStepDiagrams 0 h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro D _
  exact Nat.not_lt_zero 0 D.width_pos

/-- `oddStepDiagrams w 0` is empty for every `w`. -/
theorem oddStepDiagrams_zero_right (w : ℕ) : oddStepDiagrams w 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro D _
  exact Nat.not_lt_zero 0 D.height_pos

/-- `evenStepDiagrams w 0` is empty for every `w`. -/
theorem evenStepDiagrams_zero_right (w : ℕ) : evenStepDiagrams w 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro D _
  exact Nat.not_lt_zero 0 D.height_pos

/-- `oddStepCount 0 h = 0` for every `h`. -/
theorem oddStepCount_zero_left (h : ℕ) : oddStepCount 0 h = 0 := by
  rw [oddStepCount_def, oddStepDiagrams_zero_left, Finset.card_empty]

/-- `evenStepCount 0 h = 0` for every `h`. -/
theorem evenStepCount_zero_left (h : ℕ) : evenStepCount 0 h = 0 := by
  rw [evenStepCount_def, evenStepDiagrams_zero_left, Finset.card_empty]

/-- `oddStepCount w 0 = 0` for every `w`. -/
theorem oddStepCount_zero_right (w : ℕ) : oddStepCount w 0 = 0 := by
  rw [oddStepCount_def, oddStepDiagrams_zero_right, Finset.card_empty]

/-- `evenStepCount w 0 = 0` for every `w`. -/
theorem evenStepCount_zero_right (w : ℕ) : evenStepCount w 0 = 0 := by
  rw [evenStepCount_def, evenStepDiagrams_zero_right, Finset.card_empty]

/-- `youngDiagramFinset 0 h = ∅` whenever `0 < h`. -/
theorem youngDiagramFinset_zero_left {h : ℕ} (hh : 0 < h) : youngDiagramFinset 0 h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [mem_youngDiagramFinset] at hμ
  have hmem : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hμ.2.symm ▸ hh)
  have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  omega

/-- `youngDiagramFinset w 0 = ∅` whenever `0 < w`. -/
theorem youngDiagramFinset_zero_right {w : ℕ} (hw : 0 < w) : youngDiagramFinset w 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [mem_youngDiagramFinset] at hμ
  have hmem : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (hμ.1.symm ▸ hw)
  have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- `youngDiagramFinset 0 0 = {⊥}`. -/
theorem youngDiagramFinset_zero_zero : youngDiagramFinset 0 0 = {⊥} := by
  ext μ
  rw [mem_youngDiagramFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hc⟩
    ext ⟨i, j⟩
    constructor
    · intro hmem
      have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem
      omega
    · intro hbot
      exact (YoungDiagram.notMem_bot _ hbot).elim
  · rintro rfl
    exact ⟨YoungDiagram.rowLen_bot 0, YoungDiagram.colLen_bot 0⟩

/-- `oddCornerYoungDiagrams 0 h = ∅` for every `h`. -/
theorem oddCornerYoungDiagrams_zero_left (h : ℕ) : oddCornerYoungDiagrams 0 h = ∅ := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    rw [mem_oddCornerYoungDiagrams, youngDiagramFinset_zero_zero, Finset.mem_singleton] at hμ
    rcases hμ with ⟨rfl, hodd⟩
    have hbot_corners : (YoungDiagram.corners (⊥ : YoungDiagram)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def] at hc
      exact YoungDiagram.notMem_bot c hc.1
    rw [hbot_corners] at hodd
    exact Nat.not_odd_zero hodd
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    rw [mem_oddCornerYoungDiagrams, youngDiagramFinset_zero_left hh] at hμ
    exact Finset.notMem_empty μ hμ.1

/-- `evenCornerYoungDiagrams 0 h = ∅` whenever `0 < h`. -/
theorem evenCornerYoungDiagrams_zero_left {h : ℕ} (hh : 0 < h) :
    evenCornerYoungDiagrams 0 h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [mem_evenCornerYoungDiagrams, youngDiagramFinset_zero_left hh] at hμ
  exact Finset.notMem_empty μ hμ.1

/-- `oddCornerYoungDiagrams w 0 = ∅` for every `w`. -/
theorem oddCornerYoungDiagrams_zero_right (w : ℕ) : oddCornerYoungDiagrams w 0 = ∅ := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact oddCornerYoungDiagrams_zero_left 0
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    rw [mem_oddCornerYoungDiagrams, youngDiagramFinset_zero_right hw] at hμ
    exact Finset.notMem_empty μ hμ.1

/-- `evenCornerYoungDiagrams w 0 = ∅` whenever `0 < w`. -/
theorem evenCornerYoungDiagrams_zero_right {w : ℕ} (hw : 0 < w) :
    evenCornerYoungDiagrams w 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [mem_evenCornerYoungDiagrams, youngDiagramFinset_zero_right hw] at hμ
  exact Finset.notMem_empty μ hμ.1

/-- `evenCornerYoungDiagrams 0 0 = {⊥}`. -/
theorem evenCornerYoungDiagrams_zero_zero : evenCornerYoungDiagrams 0 0 = {⊥} := by
  ext μ
  rw [mem_evenCornerYoungDiagrams, youngDiagramFinset_zero_zero, Finset.mem_singleton]
  constructor
  · exact fun ⟨h, _⟩ ↦ h
  · rintro rfl
    refine ⟨rfl, ?_⟩
    have hbot_corners : (YoungDiagram.corners (⊥ : YoungDiagram)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def] at hc
      exact YoungDiagram.notMem_bot c hc.1
    rw [hbot_corners]
    exact Even.zero


end Papers.arxiv_2210_07306

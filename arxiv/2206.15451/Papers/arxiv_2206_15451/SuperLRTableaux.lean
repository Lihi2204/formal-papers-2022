module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nohra Hage, "A super
   Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
   rule", arXiv:2206.15451v3, https://arxiv.org/abs/2206.15451v3, DOI:
   https://doi.org/10.1007/s10801-026-01524-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15451.LittlewoodRichardson
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

import Mathlib.Order.Sum.Order

/-!
# Classical Yamanouchi Tableaux and Super LR Alphabet Stabilization

Formalization of Section 4.2.1 (`SS:Yamanouchi`, `SuperRSK.tex:4099-4113`) of Nohra Hage,
"A super Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
rule" (`arXiv:2206.15451v3`), together with order-embedding invariance and unconditional alphabet
stabilization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Classical Yamanouchi words, weights, and `LR(μ, λ)` (`ClassicalYamanouchiAndLR`)**:
   - `IsYamanouchiWord` (reusing `List.IsLatticeWord`, representing 1-based letters
     `1, 2, ...` as 0-based `0, 1, ...`), `isYamanouchiWord_def`, `isYamanouchiWord_iff`, and the
     computable decision procedure `isYamanouchiWordOk` (`isYamanouchiWordOk_eq_true`);
   - `ClassicalLRTableau` (reusing canonical `TauCeti.LRTableau`), `skewColReading` (matching
     Hage's column reading word $\mathbf{R}(S)$ via `equivSkewSemistandardYoungTableau`),
     `skewColReading_perm_readingWord`, and the equivalence between `TauCeti`'s right-to-left
     top-to-bottom `readingWord` and `skewColReading.reverse`
     (`isLatticeWord_readingWord_iff_skewColReading_reverse`,
     `isYamanouchiWord_readingWord_iff_skewColReading_reverse`);
   - finite-alphabet necessity witness `yamanouchi_nonempty_outer_necessary` for `SS:Yamanouchi`'s
     `[Hage25]` multiplicity formula (`(hookParity 1 0, [1], [1], [1, 1])`).
2. **Alphabet embedding and stabilization (`AlphabetEmbeddingAndStabilization`)**:
   order-embedding invariance and unconditional alphabet stabilization (`mapTableauEmb`,
   `mapSkewEmb`, `rectify_mapSkewEmb`, `lrSkewFiberEmbEquiv`, `stableSuperLRCoeff`,
   `card_lrSkewFiber_eq`, `superSkewSchurPlactic_eq_stable`, `superSkewSchurPoly_eq_stable`).

## Main declarations

- `Papers.arxiv_2206_15451.IsYamanouchiWord`, `Papers.arxiv_2206_15451.isYamanouchiWordOk`,
  `Papers.arxiv_2206_15451.ClassicalLRTableau`, `Papers.arxiv_2206_15451.skewColReading`,
  `Papers.arxiv_2206_15451.skewColReading_perm_readingWord`,
  `Papers.arxiv_2206_15451.yamanouchi_nonempty_outer_necessary`
- `Papers.arxiv_2206_15451.mapTableauEmb`, `Papers.arxiv_2206_15451.mapSkewEmb`,
  `Papers.arxiv_2206_15451.rectify_mapSkewEmb`,
  `Papers.arxiv_2206_15451.lrSkewFiberEmbEquiv`,
  `Papers.arxiv_2206_15451.stableSuperLRCoeff`,
  `Papers.arxiv_2206_15451.card_lrSkewFiber_eq`,
  `Papers.arxiv_2206_15451.superSkewSchurPlactic_eq_stable`,
  `Papers.arxiv_2206_15451.superSkewSchurPoly_eq_stable`

## Source correspondence

- `SuperRSK.tex`: Section 4.2.1
  (`SS:Yamanouchi`, lines 4099--4113).
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

/-! ### Section 4.2.1: Classical Yamanouchi Words and Littlewood--Richardson Tableaux -/

section ClassicalYamanouchiAndLR

/-- A word over `ℕ` (representing 1-based letters `1', 2', ...` as `0, 1, ...`) is
**Yamanouchi** (`SS:Yamanouchi`, `SuperRSK.tex:4101`) when every prefix contains `i` at least as
often as `i + 1`, reusing `List.IsLatticeWord`. -/
def IsYamanouchiWord (w : List ℕ) : Prop :=
  w.IsLatticeWord

/-- Explicit unfolding of `IsYamanouchiWord`. -/
theorem isYamanouchiWord_def (w : List ℕ) : IsYamanouchiWord w ↔ w.IsLatticeWord :=
  Iff.rfl

/-- Prefix letter-count characterization of `IsYamanouchiWord`. -/
theorem isYamanouchiWord_iff (w : List ℕ) :
    IsYamanouchiWord w ↔ ∀ p, p <+: w → ∀ i, p.count (i + 1) ≤ p.count i :=
  List.isLatticeWord_iff

private theorem le_foldl_max (w : List ℕ) (a : ℕ) : a ≤ w.foldl max a := by
  induction w generalizing a with
  | nil => exact le_rfl
  | cons y ys ih => exact (le_max_left a y).trans (ih _)

private theorem mem_le_foldl_max {w : List ℕ} (a : ℕ) {x : ℕ} (hx : x ∈ w) :
    x ≤ w.foldl max a := by
  induction w generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right a x).trans (le_foldl_max ys _)
    · exact ih _ hx

/-- Computable decision procedure for `IsYamanouchiWord`, checking all prefixes `w.take k`
(`k ≤ w.length`) and all letters `i ≤ w.foldl max 0`. -/
@[expose] def isYamanouchiWordOk (w : List ℕ) : Bool :=
  (List.range (w.length + 1)).all fun k ↦
    (List.range (w.foldl max 0 + 1)).all fun i ↦
      decide ((w.take k).count (i + 1) ≤ (w.take k).count i)

/-- Soundness and completeness of `isYamanouchiWordOk`. -/
theorem isYamanouchiWordOk_eq_true (w : List ℕ) :
    isYamanouchiWordOk w = true ↔ IsYamanouchiWord w := by
  rw [isYamanouchiWord_iff]
  unfold isYamanouchiWordOk
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h p hp i
    have hpre := List.prefix_iff_eq_take.mp hp
    by_cases hi : i < w.foldl max 0 + 1
    · rw [hpre]
      exact h p.length (Nat.lt_succ_of_le hp.length_le) i hi
    · have hnot : i + 1 ∉ p := fun hmem ↦
        hi (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ i)
          (mem_le_foldl_max 0 (hp.subset hmem))))
      rw [List.count_eq_zero.mpr hnot]
      exact Nat.zero_le _
  · intro h k _ i _
    exact h (w.take k) (List.take_prefix k w) i

/-- Decidability of `IsYamanouchiWord` via `isYamanouchiWordOk`. -/
instance instDecidablePredIsYamanouchiWord : DecidablePred IsYamanouchiWord :=
  fun w ↦ decidable_of_iff (isYamanouchiWordOk w = true) (isYamanouchiWordOk_eq_true w)

/-- Classical Littlewood--Richardson tableaux of skew shape `ν / lam` and weight `μ`
(`SS:Yamanouchi`, `SuperRSK.tex:4103-4112`), reusing canonical `TauCeti.LRTableau`. -/
abbrev ClassicalLRTableau (lam ν μ : YoungDiagram) : Type :=
  TauCeti.LRTableau lam ν μ

/-- Column reading word $\mathbf{R}(S)$ of a classical skew semistandard Young tableau `S`
(columns left to right, each column bottom to top), via
`SuperSkewTableau.equivSkewSemistandardYoungTableau`. -/
def skewColReading {inner outer : YoungDiagram} (S : SkewSemistandardYoungTableau inner outer) :
    List ℕ :=
  ((SuperSkewTableau.equivSkewSemistandardYoungTableau inner outer).symm S).colReading

/-- Explicit unfolding of `skewColReading`. -/
theorem skewColReading_def {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) :
    skewColReading S =
      ((SuperSkewTableau.equivSkewSemistandardYoungTableau inner outer).symm S).colReading := by
  unfold skewColReading; rfl

/-- `skewColReading S` is a permutation of `TauCeti`'s row reading word `S.readingWord`. -/
theorem skewColReading_perm_readingWord {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) :
    (skewColReading S).Perm S.readingWord := by
  rw [List.perm_iff_count]
  intro a
  rw [skewColReading_def, SuperSkewTableau.count_colReading,
    SkewSemistandardYoungTableau.count_readingWord, SkewSemistandardYoungTableau.content_apply]
  refine congrArg Finset.card (Finset.filter_congr fun c hc ↦ ?_)
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
  change (if (c.1, c.2) ∈ outer ∧ (c.1, c.2) ∉ inner then some (S c.1 c.2) else none) = some a ↔
    S c.1 c.2 = a
  rw [ite_eq_left hc, Option.some.injEq]

section SkewLatticeEquivHelpers

private def rowColCount {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (c y a : ℕ) : ℕ :=
  ((outer.cells \ inner.cells).filter fun p ↦ p.1 < y ∧ c ≤ p.2 ∧ S p.1 p.2 = a).card

private def colCellInd {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (c a r : ℕ) : ℕ :=
  if (r, c) ∈ outer.cells \ inner.cells ∧ S r c = a then 1 else 0

private theorem sum_range_rowCount_eq_rowColCount {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (y a : ℕ) :
    ∑ r ∈ Finset.range y, S.rowCount r a = rowColCount S 0 y a := by
  have hrow : ∀ r, S.rowCount r a =
      ((Finset.range (outer.rowLen 0)).filter fun j ↦
        (r, j) ∈ outer.cells \ inner.cells ∧ S r j = a).card := fun r ↦ by
    rw [SkewSemistandardYoungTableau.rowCount_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Finset.mem_sdiff,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, not_lt, and_assoc]
    exact ⟨fun ⟨hi, ho, hv⟩ ↦
      ⟨ho.trans_le (outer.rowLen_anti 0 r (Nat.zero_le r)), ho, hi, hv⟩,
      fun ⟨_, ho, hi, hv⟩ ↦ ⟨hi, ho, hv⟩⟩
  have h1 : ∑ r ∈ Finset.range y, S.rowCount r a =
      ((Finset.range y ×ˢ Finset.range (outer.rowLen 0)).filter fun p ↦
        p ∈ outer.cells \ inner.cells ∧ S p.1 p.2 = a).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hrow, Finset.card_filter]
  rw [h1, rowColCount]
  refine Finset.card_bij (fun p _ ↦ p)
    (fun ⟨r, j⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨hp.2.1, hp.1.1, Nat.zero_le _, hp.2.2⟩)
    (fun _ _ _ _ h ↦ h)
    (fun ⟨r, j⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells] at hp
      have hj := (YoungDiagram.mem_iff_lt_rowLen.mp hp.1.1).trans_le
        (outer.rowLen_anti 0 r (Nat.zero_le r))
      exact ⟨(r, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2.1, Finset.mem_range.mpr hj⟩,
          Finset.mem_sdiff.mpr hp.1, hp.2.2.2⟩, rfl⟩)

private theorem rowColCount_eq_add {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (c y a : ℕ) :
    rowColCount S c y a =
      (∑ r ∈ Finset.range y, colCellInd S c a r) + rowColCount S (c + 1) y a := by
  let s := (outer.cells \ inner.cells).filter fun p ↦ p.1 < y ∧ c ≤ p.2 ∧ S p.1 p.2 = a
  have hsplit := (Finset.card_filter_add_card_filter_not (s := s) (fun p ↦ p.2 = c)).symm
  have hfst : (s.filter fun p ↦ p.2 = c).card = ∑ r ∈ Finset.range y, colCellInd S c a r := by
    unfold colCellInd
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun ⟨r, j⟩ hp ↦ by
        simp only [s, Finset.mem_filter] at hp
        rcases hp with ⟨⟨hm, hr, _, hval⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hm, hval⟩)
      (fun ⟨r₁, j₁⟩ h₁ ⟨r₂, j₂⟩ h₂ hr ↦ by
        simp only [Finset.mem_filter] at h₁ h₂
        exact Prod.ext hr (h₁.2.trans h₂.2.symm))
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨(r, c), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hr.2.1, hr.1, le_rfl, hr.2.2⟩, rfl⟩, rfl⟩)
  have hsnd : (s.filter fun p ↦ ¬ p.2 = c).card = rowColCount S (c + 1) y a := by
    unfold rowColCount
    congr 1; ext ⟨i, j⟩
    simp only [s, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, hr, hcj, hv⟩, hne⟩ ↦ ⟨hm, hr, by omega, hv⟩,
      fun ⟨hm, hr, hcj, hv⟩ ↦ ⟨⟨hm, hr, by omega, hv⟩, by omega⟩⟩
  change s.card = _ + _
  rw [← hfst, ← hsnd]; exact hsplit

private theorem rowColCount_succ_step {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (c : ℕ)
    (hS : ∀ k x, rowColCount S c (x + 1) (k + 1) ≤ rowColCount S c x k) :
    ∀ k x, rowColCount S (c + 1) (x + 1) (k + 1) ≤ rowColCount S (c + 1) x k := by
  intro k x
  have hind : ∀ y,
      (∑ r ∈ Finset.range (y + 1), colCellInd S c (k + 1) r) +
        rowColCount S (c + 1) (y + 1) (k + 1) ≤
      (∑ r ∈ Finset.range y, colCellInd S c k r) + rowColCount S (c + 1) y k := fun y ↦ by
    rw [← rowColCount_eq_add, ← rowColCount_eq_add]; exact hS k y
  have hcol_inj : ∀ r₁ r₂, (r₁, c) ∈ outer.cells \ inner.cells →
      (r₂, c) ∈ outer.cells \ inner.cells → S r₁ c = S r₂ c → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂ heq
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at h₁ h₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hlt
    · exact absurd heq (Nat.ne_of_lt (S.col_strict hlt h₁.2 h₂.1))
    · rfl
    · exact absurd heq.symm (Nat.ne_of_lt (S.col_strict hlt h₂.2 h₁.1))
  by_cases hpos0 : ∃ r₀ ∈ Finset.range x, (r₀, c) ∈ outer.cells \ inner.cells ∧ S r₀ c = k
  · rcases hpos0 with ⟨r₀, hr₀, hmem₀, hval₀⟩
    by_cases hpos1 : ∃ r₁ ∈ Finset.range (x + 1),
        (r₁, c) ∈ outer.cells \ inner.cells ∧ S r₁ c = k + 1
    · rcases hpos1 with ⟨r₁, hr₁, hmem₁, hval₁⟩
      have h1 : 1 ≤ ∑ r ∈ Finset.range (x + 1), colCellInd S c (k + 1) r := by
        have heq : colCellInd S c (k + 1) r₁ = 1 := by
          unfold colCellInd; exact ite_eq_left ⟨hmem₁, hval₁⟩
        exact heq.symm.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr₁)
      have h0 : ∑ r ∈ Finset.range x, colCellInd S c k r = 1 := by
        unfold colCellInd
        rw [Finset.sum_eq_single r₀
          (fun r _ hr ↦ ite_eq_right fun h ↦ hr (hcol_inj r r₀ h.1 hmem₀ (h.2.trans hval₀.symm)))
          (fun h ↦ absurd hr₀ h)]
        exact ite_eq_left ⟨hmem₀, hval₀⟩
      have hx := hind x; rw [h0] at hx; omega
    · have hr₀_lt : r₀ < x := Finset.mem_range.mp hr₀
      have htop := hind r₀
      have h1z : ∑ r ∈ Finset.range (r₀ + 1), colCellInd S c (k + 1) r = 0 := by
        unfold colCellInd
        exact Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun h ↦
          hpos1 ⟨r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), h⟩
      have h0z : ∑ r ∈ Finset.range r₀, colCellInd S c k r = 0 := by
        unfold colCellInd
        exact Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun h ↦
          (Nat.ne_of_lt (Finset.mem_range.mp hr))
            (hcol_inj r r₀ h.1 hmem₀ (h.2.trans hval₀.symm))
      rw [h1z, h0z, Nat.zero_add, Nat.zero_add] at htop
      let A := (outer.cells \ inner.cells).filter fun p ↦
        r₀ + 1 ≤ p.1 ∧ p.1 < x + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k + 1
      let B := (outer.cells \ inner.cells).filter fun p ↦
        p.1 = r₀ ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k
      have hsplitA : rowColCount S (c + 1) (x + 1) (k + 1) =
          rowColCount S (c + 1) (r₀ + 1) (k + 1) + A.card := by
        have hs := (Finset.card_filter_add_card_filter_not
          (s := (outer.cells \ inner.cells).filter
            fun p ↦ p.1 < x + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k + 1)
          (fun p ↦ p.1 < r₀ + 1)).symm
        have hf : ((outer.cells \ inner.cells).filter
            fun p ↦ p.1 < x + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k + 1).filter (fun p ↦ p.1 < r₀ + 1) =
            (outer.cells \ inner.cells).filter
              fun p ↦ p.1 < r₀ + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k + 1 := by
          ext p; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hm, h1, h2, h3⟩, h4⟩ ↦ ⟨hm, h4, h2, h3⟩,
            fun ⟨hm, h1, h2, h3⟩ ↦ ⟨⟨hm, by omega, h2, h3⟩, h1⟩⟩
        have hn : ((outer.cells \ inner.cells).filter
            fun p ↦ p.1 < x + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k + 1).filter
            (fun p ↦ ¬ p.1 < r₀ + 1) = A := by
          ext p; simp only [A, Finset.mem_filter]
          exact ⟨fun ⟨⟨hm, h1, h2, h3⟩, h4⟩ ↦ ⟨hm, by omega, h1, h2, h3⟩,
            fun ⟨hm, h1, h2, h3, h4⟩ ↦ ⟨⟨hm, h2, h3, h4⟩, by omega⟩⟩
        rw [hf, hn] at hs; exact hs
      have hsplitB : rowColCount S (c + 1) r₀ k + B.card = rowColCount S (c + 1) (r₀ + 1) k := by
        have hs := Finset.card_filter_add_card_filter_not
          (s := (outer.cells \ inner.cells).filter
            fun p ↦ p.1 < r₀ + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k)
          (fun p ↦ p.1 < r₀)
        have hf : ((outer.cells \ inner.cells).filter
            fun p ↦ p.1 < r₀ + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k).filter (fun p ↦ p.1 < r₀) =
            (outer.cells \ inner.cells).filter
              fun p ↦ p.1 < r₀ ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k := by
          ext p; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨hm, h1, h2, h3⟩, h4⟩ ↦ ⟨hm, h4, h2, h3⟩,
            fun ⟨hm, h1, h2, h3⟩ ↦ ⟨⟨hm, by omega, h2, h3⟩, h1⟩⟩
        have hn : ((outer.cells \ inner.cells).filter
            fun p ↦ p.1 < r₀ + 1 ∧ c + 1 ≤ p.2 ∧ S p.1 p.2 = k).filter (fun p ↦ ¬ p.1 < r₀) =
            B := by
          ext p; simp only [B, Finset.mem_filter]
          exact ⟨fun ⟨⟨hm, h1, h2, h3⟩, h4⟩ ↦ ⟨hm, by omega, h2, h3⟩,
            fun ⟨hm, h1, h2, h3⟩ ↦ ⟨⟨hm, by omega, h2, h3⟩, by omega⟩⟩
        rw [hf, hn] at hs; exact hs
      have hAB : A.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ (r₀, p.2))
          (fun ⟨r, j⟩ hp ↦ by
            simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff,
              YoungDiagram.mem_cells] at hp hmem₀
            rcases hp with ⟨⟨hout, hin⟩, hr, _, hcj, hval⟩
            have hr0j_out : (r₀, j) ∈ outer := outer.up_left_mem (by omega) le_rfl hout
            have hr0j_nin : (r₀, j) ∉ inner := fun hc ↦
              hmem₀.2 (inner.up_left_mem le_rfl (by omega) hc)
            have hge : k ≤ S r₀ j := by
              rw [← hval₀]; exact S.row_weak (by omega) hr0j_out
            have hlt : S r₀ j < k + 1 := by
              rw [← hval]; exact S.col_strict (by omega) hr0j_nin hout
            dsimp only [B]
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
              YoungDiagram.mem_cells]
            exact ⟨⟨hr0j_out, hr0j_nin⟩, rfl, hcj, by dsimp only; omega⟩)
          (fun ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ hj ↦ by
            obtain ⟨_, rfl⟩ := Prod.mk.inj hj
            simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff,
              YoungDiagram.mem_cells] at hp₁ hp₂
            rcases lt_trichotomy r₁ r₂ with hlt | rfl | hlt
            · exact absurd (S.col_strict hlt hp₁.1.2 hp₂.1.1) (by omega)
            · rfl
            · exact absurd (S.col_strict hlt hp₂.1.2 hp₁.1.1) (by omega))
      have hsub : rowColCount S (c + 1) (r₀ + 1) k ≤ rowColCount S (c + 1) x k :=
        Finset.card_le_card fun p hp ↦ by
          simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by omega, hp.2.2⟩
      omega
  · have h0z : ∑ r ∈ Finset.range x, colCellInd S c k r = 0 := by
      unfold colCellInd
      exact Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun h ↦ hpos0 ⟨r, hr, h⟩
    have hx := hind x; rw [h0z, Nat.zero_add] at hx; omega

private theorem suffix_colCount_le_of_rowLattice {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer)
    (hS : ∀ k x, ∑ r ∈ Finset.range (x + 1), S.rowCount r (k + 1) ≤
      ∑ r ∈ Finset.range x, S.rowCount r k) (c k : ℕ) :
    ((outer.cells \ inner.cells).filter fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = k + 1).card ≤
      ((outer.cells \ inner.cells).filter fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = k).card := by
  have hall : ∀ c k x, rowColCount S c (x + 1) (k + 1) ≤ rowColCount S c x k := by
    intro c'
    induction c' with
    | zero => intro k' x'; simpa only [← sum_range_rowCount_eq_rowColCount] using hS k' x'
    | succ c' ih => exact rowColCount_succ_step S c' ih
  have hN : ∀ a, ((outer.cells \ inner.cells).filter fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = a).card =
      rowColCount S c (outer.colLen 0) a := fun a ↦ by
    rw [rowColCount]; congr 1; ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨⟨ho, hi⟩, hcj, hv⟩
      exact ⟨⟨ho, hi⟩,
        (YoungDiagram.mem_iff_lt_colLen.mp ho).trans_le (outer.colLen_anti 0 j (Nat.zero_le j)),
        hcj, hv⟩
    · rintro ⟨h, _, hcj, hv⟩; exact ⟨h, hcj, hv⟩
  rw [hN (k + 1), hN k]
  refine (Finset.card_le_card fun p hp ↦ ?_).trans (hall c k (outer.colLen 0))
  simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by omega, hp.2.2⟩

private def skewColRev {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (j : ℕ) : List ℕ :=
  (((SuperSkewTableau.equivSkewSemistandardYoungTableau inner outer).symm S).colWord j).reverse

private theorem skewColReading_reverse {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) :
    (skewColReading S).reverse =
      (List.range (outer.rowLen 0)).reverse.flatMap (skewColRev S) := by
  rw [skewColReading_def, SuperSkewTableau.colReading_def, List.reverse_flatMap]; rfl

private theorem pairwise_lt_skewColRev {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) (j : ℕ) :
    (skewColRev S j).Pairwise (· < ·) := by
  have hfilt : ∀ (L : List ℕ) (f : ℕ → Option ℕ), L.Pairwise (· < ·) →
      (∀ {i₁ i₂ a b}, i₁ < i₂ → f i₁ = some a → f i₂ = some b → a < b) →
      (L.filterMap f).Pairwise (· < ·) := by
    intro L f hL hf
    induction L with
    | nil => simp
    | cons i L ih =>
      have hL' := List.pairwise_cons.mp hL
      cases hfi : f i with
      | none => simpa [hfi] using ih hL'.2
      | some a =>
        simp only [List.filterMap, hfi, List.pairwise_cons]
        refine ⟨fun b hb ↦ ?_, ih hL'.2⟩
        obtain ⟨r, hr, hfr⟩ := List.mem_filterMap.mp hb
        exact hf (hL'.1 r hr) hfi hfr
  rw [skewColRev, SuperSkewTableau.colWord_def, List.filterMap_reverse, List.reverse_reverse]
  refine hfilt _ _ List.pairwise_lt_range fun {i₁ i₂ a b} hi h₁ h₂ ↦ ?_
  change (if (i₁, j) ∈ outer ∧ (i₁, j) ∉ inner then some (S i₁ j) else none) = some a at h₁
  change (if (i₂, j) ∈ outer ∧ (i₂, j) ∉ inner then some (S i₂ j) else none) = some b at h₂
  by_cases hm₁ : (i₁, j) ∈ outer ∧ (i₁, j) ∉ inner
  · rw [ite_eq_left hm₁, Option.some.injEq] at h₁
    by_cases hm₂ : (i₂, j) ∈ outer ∧ (i₂, j) ∉ inner
    · rw [ite_eq_left hm₂, Option.some.injEq] at h₂
      subst h₁; subst h₂; exact S.col_strict hi hm₁.2 hm₂.1
    · rw [ite_eq_right hm₂] at h₂; cases h₂
  · rw [ite_eq_right hm₁] at h₁; cases h₁

private theorem count_flatMap_range'_reverse_skewColRev {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) {c : ℕ} (hc : c ≤ outer.rowLen 0) (a : ℕ) :
    ((List.range' c (outer.rowLen 0 - c)).reverse.flatMap (skewColRev S)).count a =
      ((outer.cells \ inner.cells).filter fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = a).card := by
  have hsum : ∀ s n (g : ℕ → ℕ),
      ((List.range' s n).map g).sum = ∑ j ∈ Finset.Ico s (s + n), g j := by
    intro s n g
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      have hico : Finset.Ico s (s + (n + 1)) = insert s (Finset.Ico (s + 1) (s + 1 + n)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [List.range'_succ, List.map_cons, List.sum_cons, ih (s + 1), hico,
        Finset.sum_insert (by simp)]
  have hcnt : ∀ (N : ℕ) (f : ℕ → Option ℕ),
      ((List.range N).filterMap f).count a = ((Finset.range N).filter fun i ↦ f i =
        some a).card := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.filterMap_append, List.count_append, ih,
        Finset.range_add_one, Finset.filter_insert]
      cases h : f N with
      | none => simp [h]
      | some v => by_cases hv : v = a <;> simp [h, hv]
  have hcol : ∀ j, (skewColRev S j).count a =
      ((Finset.range (outer.colLen 0)).filter fun i ↦
        (i, j) ∈ outer.cells \ inner.cells ∧ S i j = a).card := fun j ↦ by
    rw [skewColRev, SuperSkewTableau.colWord_def, List.filterMap_reverse, List.reverse_reverse]
    change ((List.range (outer.colLen 0)).filterMap
      (fun i ↦ if (i, j) ∈ outer ∧ (i, j) ∉ inner then some (S i j) else none)).count a = _
    rw [hcnt]; refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
    by_cases hm : (i, j) ∈ outer ∧ (i, j) ∉ inner <;> simp [hm]
  rw [List.count_flatMap, List.map_reverse, List.sum_reverse, hsum, Nat.add_sub_cancel' hc]
  dsimp only [Function.comp_def]
  have h1 : ∑ j ∈ Finset.Ico c (outer.rowLen 0), (skewColRev S j).count a =
      ((Finset.Ico c (outer.rowLen 0) ×ˢ Finset.range (outer.colLen 0)).filter fun q ↦
        (q.2, q.1) ∈ outer.cells \ inner.cells ∧ S q.2 q.1 = a).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol, Finset.card_filter]
  rw [h1]
  refine Finset.card_bij (fun q _ ↦ (q.2, q.1))
    (fun ⟨j, i⟩ hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq ⊢
      exact ⟨hq.2.1, hq.1.1.1, hq.2.2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun ⟨i, j⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells] at hp
      have hi := (YoungDiagram.mem_iff_lt_colLen.mp hp.1.1).trans_le
        (outer.colLen_anti 0 j (Nat.zero_le j))
      have hj := (YoungDiagram.mem_iff_lt_rowLen.mp hp.1.1).trans_le
        (outer.rowLen_anti 0 i (Nat.zero_le i))
      exact ⟨(j, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hp.2.1, hj⟩, Finset.mem_range.mpr hi⟩,
          Finset.mem_sdiff.mpr hp.1, hp.2.2⟩, rfl⟩)

private theorem prefix_reverse_range_flatMap {α : Type*} (M : ℕ) (f : ℕ → List α)
    {p : List α} (hp : p <+: (List.range M).reverse.flatMap f) :
    p = (List.range M).reverse.flatMap f ∨
      ∃ c < M, ∃ q, q <+: f c ∧
        p = (List.range' (c + 1) (M - (c + 1))).reverse.flatMap f ++ q := by
  induction M generalizing p with
  | zero => left; simpa using hp
  | succ M ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons] at hp
    obtain ⟨t, ht⟩ := hp
    rcases List.append_eq_append_iff.mp ht with ⟨a, ha, _⟩ | ⟨b, rfl, ht'⟩
    · exact Or.inr ⟨M, Nat.lt_succ_self M, p, ⟨a, ha.symm⟩, by simp⟩
    · obtain hfull | ⟨c, hc, q, hq, rfl⟩ := ih ⟨t, ht'.symm⟩
      · left; rw [List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.flatMap_cons, hfull]
      · refine Or.inr ⟨c, by omega, q, hq, ?_⟩
        have hrange : List.range' (c + 1) (M + 1 - (c + 1)) =
            List.range' (c + 1) (M - (c + 1)) ++ [M] := by
          rw [show M + 1 - (c + 1) = (M - (c + 1)) + 1 by omega, ← List.range'_append,
            show c + 1 + 1 * (M - (c + 1)) = M by omega, List.range'_one]
        rw [hrange, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, List.append_assoc]

private theorem count_prefix_of_pairwise_lt {L q : List ℕ} (hL : L.Pairwise (· < ·))
    (hq : q <+: L) {k : ℕ} (hk : k + 1 ∈ q) :
    q.count (k + 1) = L.count (k + 1) ∧ q.count k = L.count k := by
  obtain ⟨t, rfl⟩ := hq
  have hlt : ∀ y ∈ t, k + 1 < y := (List.pairwise_append.mp hL).2.2 _ hk
  have h1 : k + 1 ∉ t := fun hm ↦ (lt_irrefl (k + 1)) (hlt _ hm)
  have h0 : k ∉ t := fun hm ↦ by have := hlt _ hm; omega
  simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h0]

end SkewLatticeEquivHelpers

/-- Equivalence between `TauCeti`'s top-to-bottom right-to-left `readingWord` and the reverse
`(skewColReading S).reverse` of Hage's bottom-to-top left-to-right column reading word
(`SS:Yamanouchi`, `SuperRSK.tex:4103-4112`) for the lattice/Yamanouchi property. -/
theorem isLatticeWord_readingWord_iff_skewColReading_reverse {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) :
    S.readingWord.IsLatticeWord ↔ (skewColReading S).reverse.IsLatticeWord := by
  rw [SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
  constructor
  · intro hS
    rw [List.isLatticeWord_iff, skewColReading_reverse]
    intro p hp k
    rcases prefix_reverse_range_flatMap (outer.rowLen 0) (skewColRev S) hp with
      rfl | ⟨c, hc, q, hq, rfl⟩
    · rw [List.range_eq_range', ← Nat.sub_zero (outer.rowLen 0),
        count_flatMap_range'_reverse_skewColRev S (Nat.zero_le _) (k + 1),
        count_flatMap_range'_reverse_skewColRev S (Nat.zero_le _) k]
      exact suffix_colCount_le_of_rowLattice S hS 0 k
    · by_cases hmem : k + 1 ∈ q
      · obtain ⟨hc1, hc0⟩ := count_prefix_of_pairwise_lt (pairwise_lt_skewColRev S c) hq hmem
        have hjoin : ∀ a,
            ((List.range' (c + 1) (outer.rowLen 0 - (c + 1))).reverse.flatMap
              (skewColRev S)).count a + (skewColRev S c).count a =
            ((List.range' c (outer.rowLen 0 - c)).reverse.flatMap
              (skewColRev S)).count a := fun a ↦ by
          have hr : List.range' c (outer.rowLen 0 - c) =
              c :: List.range' (c + 1) (outer.rowLen 0 - (c + 1)) := by
            rw [show outer.rowLen 0 - c = (outer.rowLen 0 - (c + 1)) + 1 by omega,
              List.range'_succ]
          rw [hr, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
            List.count_append]
        rw [List.count_append, List.count_append, hc1, hc0, hjoin (k + 1), hjoin k,
          count_flatMap_range'_reverse_skewColRev S hc.le (k + 1),
          count_flatMap_range'_reverse_skewColRev S hc.le k]
        exact suffix_colCount_le_of_rowLattice S hS c k
      · rw [List.count_append, List.count_append, List.count_eq_zero.mpr hmem, add_zero]
        have hle := suffix_colCount_le_of_rowLattice S hS (c + 1) k
        rcases le_or_gt (c + 1) (outer.rowLen 0) with hc1 | hc1
        · rw [← count_flatMap_range'_reverse_skewColRev S hc1 (k + 1),
            ← count_flatMap_range'_reverse_skewColRev S hc1 k] at hle
          omega
        · simp [show outer.rowLen 0 - (c + 1) = 0 by omega]
  · intro hrev k x₀
    have hcol : ∀ c,
        ((outer.cells \ inner.cells).filter fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = k + 1).card ≤
          ((outer.cells \ inner.cells).filter fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = k).card := by
      intro c
      by_cases hc : c ≤ outer.rowLen 0
      · have hpre : (List.range' c (outer.rowLen 0 - c)).reverse.flatMap (skewColRev S) <+:
            (skewColReading S).reverse := by
          rw [skewColReading_reverse]
          have hr : List.range (outer.rowLen 0) =
              List.range' 0 c ++ List.range' c (outer.rowLen 0 - c) := by
            rw [List.range_eq_range',
              show outer.rowLen 0 = c + (outer.rowLen 0 - c) by omega, ← List.range'_append]
            simp
          rw [hr, List.reverse_append, List.flatMap_append]
          exact List.prefix_append _ _
        have hcnt := List.isLatticeWord_iff.mp hrev _ hpre k
        rwa [count_flatMap_range'_reverse_skewColRev S hc (k + 1),
          count_flatMap_range'_reverse_skewColRev S hc k] at hcnt
      · have hempty : ((outer.cells \ inner.cells).filter
            fun p ↦ c ≤ p.2 ∧ S p.1 p.2 = k + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨i, j⟩ hp hbad
          rw [Finset.mem_sdiff, YoungDiagram.mem_cells] at hp
          have hj := (YoungDiagram.mem_iff_lt_rowLen.mp hp.1).trans_le
            (outer.rowLen_anti 0 i (Nat.zero_le i))
          omega
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    rw [sum_range_rowCount_eq_rowColCount, sum_range_rowCount_eq_rowColCount,
      rowColCount, rowColCount]
    let A := (outer.cells \ inner.cells).filter
      fun p ↦ p.1 < x₀ + 1 ∧ 0 ≤ p.2 ∧ S p.1 p.2 = k + 1
    let B := (outer.cells \ inner.cells).filter
      fun p ↦ p.1 < x₀ ∧ 0 ≤ p.2 ∧ S p.1 p.2 = k
    by_cases hA : A.Nonempty
    · let cols := A.image Prod.snd
      have hcols : cols.Nonempty := hA.image Prod.snd
      obtain ⟨⟨r₀, j₀⟩, hr₀_A, hc₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem cols hcols)
      dsimp only at hc₀_eq
      subst hc₀_eq
      have hr₀_mem := (Finset.mem_filter.mp hr₀_A).1
      have hr₀_le := (Finset.mem_filter.mp hr₀_A).2.1
      have hr₀_val := (Finset.mem_filter.mp hr₀_A).2.2.2
      rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hr₀_mem
      have hA_sub : A ⊆ (outer.cells \ inner.cells).filter
          fun p ↦ cols.min' hcols ≤ p.2 ∧ S p.1 p.2 = k + 1 :=
        fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          Finset.min'_le cols p.2 (Finset.mem_image_of_mem Prod.snd hp),
          (Finset.mem_filter.mp hp).2.2.2⟩
      have hB_sup : ((outer.cells \ inner.cells).filter
          fun p ↦ cols.min' hcols ≤ p.2 ∧ S p.1 p.2 = k) ⊆ B := by
        intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells, B] at hp ⊢
        refine ⟨hp.1, ?_, Nat.zero_le _, hp.2.2⟩
        by_contra hi
        have hri : r₀ ≤ i := by omega
        have hr0j_out : (r₀, j) ∈ outer := outer.up_left_mem hri le_rfl hp.1.1
        have hr0j_nin : (r₀, j) ∉ inner := fun hc ↦
          hr₀_mem.2 (inner.up_left_mem le_rfl hp.2.1 hc)
        have h1 : k + 1 ≤ S r₀ j := by rw [← hr₀_val]; exact S.row_weak_of_le hp.2.1 hr0j_out
        rcases hri.eq_or_lt with rfl | hlt
        · omega
        · exact absurd (S.col_strict hlt hr0j_nin hp.1.1) (by omega)
      exact (Finset.card_le_card hA_sub).trans
        ((hcol (cols.min' hcols)).trans (Finset.card_le_card hB_sup))
    · change A.card ≤ B.card
      rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
      exact Nat.zero_le _

/-- Yamanouchi-word equivalence between `TauCeti`'s `readingWord` and
`(skewColReading S).reverse`. -/
theorem isYamanouchiWord_readingWord_iff_skewColReading_reverse {inner outer : YoungDiagram}
    (S : SkewSemistandardYoungTableau inner outer) :
    IsYamanouchiWord S.readingWord ↔ IsYamanouchiWord (skewColReading S).reverse := by
  rw [isYamanouchiWord_def, isYamanouchiWord_def]
  exact isLatticeWord_readingWord_iff_skewColReading_reverse S

end ClassicalYamanouchiAndLR

/-! ### Order Embeddings, Alphabet Stabilization, and Unconditional Skew Fibers -/

section AlphabetEmbeddingAndStabilization

section OrderEmbTransfer

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private theorem superRowRel_mapEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) (x y : α) :
    superRowRel ε' (f x) (f y) ↔ superRowRel ε x y := by
  simp only [superRowRel_def, f.lt_iff_lt, f.injective.eq_iff, hf]

private theorem superColRel_mapEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) (x y : α) :
    superColRel ε' (f x) (f y) ↔ superColRel ε x y := by
  simp only [superColRel_def, f.lt_iff_lt, f.injective.eq_iff, hf]

/-- Push a straight super tableau along an order-and-parity embedding `f : α ↪o β`. -/
def mapTableauEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2} (hf : ∀ a, ε' (f a) = ε a)
    {μ : YoungDiagram} (T : SuperTableau ε μ) : SuperTableau ε' μ where
  entry i j := (T i j).map f
  isSome' {i j} h := by simp [T.isSome h]
  zeros' {i j} h := by simp [T.zeros h]
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact (superRowRel_mapEmb f hf a b).mpr (T.row_rel' hj h₂ ha hb)
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact (superColRel_mapEmb f hf a b).mpr (T.col_rel' hi h₂ ha hb)

@[simp] theorem mapTableauEmb_apply (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {μ : YoungDiagram} (T : SuperTableau ε μ) (i j : ℕ) :
    mapTableauEmb f hf T i j = (T i j).map f := by
  unfold mapTableauEmb; rfl

theorem mapTableauEmb_injective (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {μ : YoungDiagram} :
    Function.Injective (mapTableauEmb f hf (μ := μ)) := by
  intro T₁ T₂ h; apply SuperTableau.ext; intro i j
  exact Option.map_injective f.injective (congrArg (fun T : SuperTableau ε' μ ↦ T i j) h)

@[simp] theorem colReading_mapTableauEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {μ : YoungDiagram} (T : SuperTableau ε μ) :
    (mapTableauEmb f hf T).colReading = T.colReading.map f := by
  simp only [SuperTableau.colReading_def, List.map_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  simp [SuperTableau.colWord_def, List.map_filterMap, Option.map_eq_bind]

/-- Push a skew super tableau along an order-and-parity embedding `f : α ↪o β`. -/
def mapSkewEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2} (hf : ∀ a, ε' (f a) = ε a)
    {lam ν : YoungDiagram} (S : SuperSkewTableau ε lam ν) : SuperSkewTableau ε' lam ν where
  entry i j := (S i j).map f
  le := S.le
  isSome' {i j} hin hout := by simp [S.isSome hin hout]
  none_inner' {i j} h := by simp [S.none_of_mem_inner h]
  none_outer' {i j} h := by simp [S.none_of_notMem_outer h]
  row_rel' {i j₁ j₂ x y} hj hin hout hx hy := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact (superRowRel_mapEmb f hf a b).mpr (S.row_rel' hj hin hout ha hb)
  col_rel' {i₁ i₂ j x y} hi hin hout hx hy := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact (superColRel_mapEmb f hf a b).mpr (S.col_rel' hi hin hout ha hb)

@[simp] theorem mapSkewEmb_apply (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν : YoungDiagram} (S : SuperSkewTableau ε lam ν)
    (i j : ℕ) : mapSkewEmb f hf S i j = (S i j).map f := by
  unfold mapSkewEmb; rfl

theorem mapSkewEmb_injective (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν : YoungDiagram} :
    Function.Injective (mapSkewEmb f hf (lam := lam) (ν := ν)) := by
  intro S₁ S₂ h; apply SuperSkewTableau.ext; intro i j
  exact Option.map_injective f.injective
    (congrArg (fun S : SuperSkewTableau ε' lam ν ↦ S i j) h)

@[simp] theorem colReading_mapSkewEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν : YoungDiagram} (S : SuperSkewTableau ε lam ν) :
    (mapSkewEmb f hf S).colReading = S.colReading.map f := by
  simp only [SuperSkewTableau.colReading_def, List.map_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  simp [SuperSkewTableau.colWord_def, List.map_filterMap, Option.map_eq_bind]

private theorem superRowBump_mapEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) (x : α) (row : List α) :
    superRowBump ε' (f x) (row.map f) =
      ((superRowBump ε x row).1.map f, (superRowBump ε x row).2.map f) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : superColRel ε x y
    · have h' := (superColRel_mapEmb f hf x y).mpr h
      rw [map_cons, superRowBump_cons_of_colRel _ h, superRowBump_cons_of_colRel _ h']; rfl
    · have h' : ¬ superColRel ε' (f x) (f y) := mt (superColRel_mapEmb f hf x y).mp h
      rw [map_cons, superRowBump_cons, superRowBump_cons, ite_eq_right h, ite_eq_right h', ih]
      rfl

private theorem superRowInsert_mapEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) (x : α) (rows : List (List α)) :
    superRowInsert ε' (f x) (rows.map (List.map f)) =
      (superRowInsert ε x rows).map (List.map f) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hbump := superRowBump_mapEmb f hf x row
    cases hb : (superRowBump ε x row).2 with
    | none =>
      have hb' : (superRowBump ε' (f x) (row.map f)).2 = none := by rw [hbump, hb]; rfl
      rw [map_cons, superRowInsert_cons_of_eq_none ε' _ hb',
        superRowInsert_cons_of_eq_none ε _ hb, map_cons, hbump]
    | some y =>
      have hb' : (superRowBump ε' (f x) (row.map f)).2 = some (f y) := by rw [hbump, hb]; rfl
      rw [map_cons, superRowInsert_cons_of_eq_some ε' _ hb',
        superRowInsert_cons_of_eq_some ε _ hb, map_cons, hbump, ih y]

private theorem superRS_fst_mapEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) (w : List α) :
    (superRS ε' (w.map f)).1 = (superRS ε w).1.map (List.map f) := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [map_append, map_singleton, superRS_append_singleton, superRS_append_singleton, ih,
      superRowInsert_mapEmb f hf]

@[simp] theorem toRows_mapTableauEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {μ : YoungDiagram} (T : SuperTableau ε μ) :
    (mapTableauEmb f hf T).toRows = T.toRows.map (List.map f) := by
  rw [← SuperTableau.superRS_fst_colReading, colReading_mapTableauEmb, superRS_fst_mapEmb f hf,
    SuperTableau.superRS_fst_colReading]

/-- Rectification commutes with pushing a skew tableau along an order-and-parity embedding. -/
theorem rectify_mapSkewEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν : YoungDiagram} (S : SuperSkewTableau ε lam ν) :
    rectify (mapSkewEmb f hf S) = ⟨(rectify S).1, mapTableauEmb f hf (rectify S).2⟩ := by
  rw [sigma_superTableau_eq_iff_toRows, toRows_mapTableauEmb, rectify_eq_ofWord, rectify_eq_ofWord,
    SuperTableau.toRows_ofWord, SuperTableau.toRows_ofWord, colReading_mapSkewEmb,
    superRS_fst_mapEmb f hf]

private theorem mem_colReading_of_eq_some {γ : Type*} [LinearOrder γ] {δ : γ → ZMod 2}
    {lam ν : YoungDiagram} {S : SuperSkewTableau δ lam ν} {i j : ℕ} {b : γ}
    (hb : S i j = some b) : b ∈ S.colReading := by
  rw [← List.count_pos_iff, S.count_colReading, Finset.card_pos]
  exact ⟨(i, j), Finset.mem_filter.mpr
    ⟨S.isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨b, hb⟩), hb⟩⟩

private theorem sigma_mapTableauEmb_injective (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {μ₁ μ₂ : YoungDiagram}
    {T₁ : SuperTableau ε μ₁} {T₂ : SuperTableau ε μ₂}
    (h : (⟨μ₁, mapTableauEmb f hf T₁⟩ : Σ κ, SuperTableau ε' κ) =
      ⟨μ₂, mapTableauEmb f hf T₂⟩) :
    (⟨μ₁, T₁⟩ : Σ κ, SuperTableau ε κ) = ⟨μ₂, T₂⟩ := by
  obtain ⟨hμ, hp⟩ := Sigma.ext_iff.mp h; subst hμ
  exact congrArg (Sigma.mk μ₁) (mapTableauEmb_injective f hf (eq_of_heq hp))

private noncomputable def pullbackSkewEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν : YoungDiagram} (S' : SuperSkewTableau ε' lam ν)
    (hrange : ∀ i j b, S' i j = some b → ∃ a, f a = b) : SuperSkewTableau ε lam ν where
  entry i j := @dite (Option α) (∃ a, S' i j = some (f a)) (Classical.propDecidable _)
    (fun h ↦ some h.choose) (fun _ ↦ none)
  le := S'.le
  isSome' {i j} hin hout := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (S'.isSome hin hout)
    obtain ⟨a, rfl⟩ := hrange i j b hb
    have hex : ∃ a, S' i j = some (f a) := ⟨a, hb⟩
    rw [dite_eq_left hex]; rfl
  none_inner' {i j} hin :=
    dite_eq_right fun ⟨a, ha⟩ ↦ by rw [S'.none_of_mem_inner hin] at ha; cases ha
  none_outer' {i j} hout :=
    dite_eq_right fun ⟨a, ha⟩ ↦ by rw [S'.none_of_notMem_outer hout] at ha; cases ha
  row_rel' {i j₁ j₂ x y} hj hin₁ hout₂ hx hy := by
    have h1 : ∃ a, S' i j₁ = some (f a) := by
      by_contra hn; rw [dite_eq_right hn] at hx; cases hx
    have h2 : ∃ a, S' i j₂ = some (f a) := by
      by_contra hn; rw [dite_eq_right hn] at hy; cases hy
    rw [dite_eq_left h1, Option.some.injEq] at hx
    rw [dite_eq_left h2, Option.some.injEq] at hy
    exact (superRowRel_mapEmb f hf x y).mp
      (S'.row_rel' hj hin₁ hout₂ (hx ▸ h1.choose_spec) (hy ▸ h2.choose_spec))
  col_rel' {i₁ i₂ j x y} hi hin₁ hout₂ hx hy := by
    have h1 : ∃ a, S' i₁ j = some (f a) := by
      by_contra hn; rw [dite_eq_right hn] at hx; cases hx
    have h2 : ∃ a, S' i₂ j = some (f a) := by
      by_contra hn; rw [dite_eq_right hn] at hy; cases hy
    rw [dite_eq_left h1, Option.some.injEq] at hx
    rw [dite_eq_left h2, Option.some.injEq] at hy
    exact (superColRel_mapEmb f hf x y).mp
      (S'.col_rel' hi hin₁ hout₂ (hx ▸ h1.choose_spec) (hy ▸ h2.choose_spec))

private theorem mapSkewEmb_pullbackSkewEmb (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν : YoungDiagram} (S' : SuperSkewTableau ε' lam ν)
    (hrange : ∀ i j b, S' i j = some b → ∃ a, f a = b) :
    mapSkewEmb f hf (pullbackSkewEmb f hf S' hrange) = S' := by
  classical
  apply SuperSkewTableau.ext; intro i j; rw [mapSkewEmb_apply]
  change Option.map f (@dite (Option α) (∃ a, S' i j = some (f a)) (Classical.propDecidable _)
    (fun h ↦ some h.choose) (fun _ ↦ none)) = S' i j
  by_cases h : ∃ a, S' i j = some (f a)
  · rw [dite_eq_left h, Option.map_some, ← h.choose_spec]
  · rw [dite_eq_right h, Option.map_none]
    cases hb : S' i j with
    | none => rfl
    | some b => obtain ⟨a, rfl⟩ := hrange i j b hb; exact absurd ⟨a, hb⟩ h

private theorem lrSkewFiber_mem_range (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν μ : YoungDiagram} {T : SuperTableau ε μ}
    (S' : lrSkewFiber ε' lam ν (mapTableauEmb f hf T)) (i j : ℕ) (b : β)
    (hb : S'.1 i j = some b) : ∃ a, f a = b := by
  have hrel : SuperPlacticRel ε' S'.1.colReading (mapTableauEmb f hf T).colReading := by
    rw [crossSectionProperty_rows,
      (crossSectionProperty_rows ε' _ _).mp (colReading_rectify_rel S'.1),
      SuperTableau.superRS_fst_colReading, SuperTableau.superRS_fst_colReading,
      ← sigma_superTableau_eq_iff_toRows, mem_lrSkewFiber.mp S'.2]
  have hmem : b ∈ (mapTableauEmb f hf T).colReading :=
    hrel.perm.subset (mem_colReading_of_eq_some hb)
  rw [colReading_mapTableauEmb, List.mem_map] at hmem
  obtain ⟨a, _, ha⟩ := hmem; exact ⟨a, ha⟩

/-- Every order-and-parity embedding `f : α ↪o β` induces a canonical bijection between skew
Littlewood--Richardson fibers `lrSkewFiber ε lam ν T` and
`lrSkewFiber ε' lam ν (mapTableauEmb f hf T)`. -/
noncomputable def lrSkewFiberEmbEquiv (f : α ↪o β) {ε : α → ZMod 2} {ε' : β → ZMod 2}
    (hf : ∀ a, ε' (f a) = ε a) {lam ν μ : YoungDiagram} (T : SuperTableau ε μ) :
    lrSkewFiber ε lam ν T ≃ lrSkewFiber ε' lam ν (mapTableauEmb f hf T) where
  toFun S := ⟨mapSkewEmb f hf S.1, by
    rw [mem_lrSkewFiber, rectify_mapSkewEmb, mem_lrSkewFiber.mp S.2]⟩
  invFun S' :=
    let S := pullbackSkewEmb f hf S'.1 (lrSkewFiber_mem_range f hf S')
    ⟨S, mem_lrSkewFiber.mpr (sigma_mapTableauEmb_injective f hf (by
      rw [← rectify_mapSkewEmb f hf S, mapSkewEmb_pullbackSkewEmb, mem_lrSkewFiber.mp S'.2]))⟩
  left_inv S := Subtype.ext (mapSkewEmb_injective f hf (mapSkewEmb_pullbackSkewEmb f hf
    (mapSkewEmb f hf S.1) fun i j b hb ↦ by
      rw [mapSkewEmb_apply, Option.map_eq_some_iff] at hb
      obtain ⟨a, _, ha⟩ := hb; exact ⟨a, ha⟩))
  right_inv S' := Subtype.ext (mapSkewEmb_pullbackSkewEmb f hf S'.1
    (lrSkewFiber_mem_range f hf S'))

end OrderEmbTransfer

section Stabilization

/-- Parity extension on `α ⊕ₗ Fin k` preserving `ε` on `α` and assigning odd parity `1` to
extra symbols in `Fin k`. -/
def extParity {α : Type*} (ε : α → ZMod 2) (k : ℕ) : α ⊕ₗ Fin k → ZMod 2 :=
  fun x ↦ match ofLex x with | Sum.inl a => ε a | Sum.inr _ => 1

/-- Left injection `α ↪o α ⊕ₗ Fin k` into the lexicographically extended alphabet. -/
def extInlEmb (α : Type*) (k : ℕ) [LinearOrder α] : α ↪o (α ⊕ₗ Fin k) where
  toFun := Sum.inlₗ
  inj' _ _ h := by cases h; rfl
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

@[simp] theorem extParity_extInlEmb {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (k : ℕ) (a : α) :
    extParity ε k (extInlEmb α k a) = ε a := by
  unfold extParity extInlEmb; rfl

private def diagExtTableau {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (ν : YoungDiagram) :
    SuperTableau (extParity ε (ν.rowLen 0 + ν.colLen 0)) ν where
  entry i j := if h : (i, j) ∈ ν then some (Sum.inrₗ ⟨i + j, by
    have hi : i < ν.colLen 0 := ν.lt_colLen_zero_of_mem h
    have hj : j < ν.rowLen 0 :=
      (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (ν.rowLen_anti 0 i (Nat.zero_le _))
    omega⟩) else none
  isSome' {i j} h := by rw [dite_eq_left h]; rfl
  zeros' {i j} h := dite_eq_right h
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    have h₁ := ν.up_left_mem le_rfl hj.le h₂
    rw [dite_eq_left h₁, Option.some.injEq] at hx
    rw [dite_eq_left h₂, Option.some.injEq] at hy
    subst hx; subst hy
    exact superRowRel_of_lt (Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by omega)))
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    have h₁ := ν.up_left_mem hi.le le_rfl h₂
    rw [dite_eq_left h₁, Option.some.injEq] at hx
    rw [dite_eq_left h₂, Option.some.injEq] at hy
    subst hx; subst hy
    exact superColRel_of_lt (Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by omega)))

/-- **Alphabet-stabilized super Littlewood--Richardson coefficient** `c_{lam, μ}^ν`: computed by
adjoining strictly larger odd symbols so the outer shape `ν` always admits a super tableau. Equals
`superLRCoeff ε lam μ ν` whenever `Nonempty (SuperTableau ε ν)` and equals
`Nat.card (lrSkewFiber ε lam ν T)` for every `lam ≤ ν` and `T : SuperTableau ε μ`. -/
noncomputable def stableSuperLRCoeff {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (lam μ ν : YoungDiagram) : ℕ :=
  superLRCoeff (extParity ε (ν.rowLen 0 + ν.colLen 0)) lam μ ν

/-- Explicit unfolding of `stableSuperLRCoeff`. -/
theorem stableSuperLRCoeff_def {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (lam μ ν : YoungDiagram) :
    stableSuperLRCoeff ε lam μ ν =
      superLRCoeff (extParity ε (ν.rowLen 0 + ν.colLen 0)) lam μ ν := by
  unfold stableSuperLRCoeff; rfl

/-- For `lam ≤ ν`, the cardinality of `lrSkewFiber ε lam ν T` equals `stableSuperLRCoeff ε lam μ ν`
without requiring `Nonempty (SuperTableau ε ν)`. -/
theorem card_lrSkewFiber_eq_stableSuperLRCoeff {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    {lam μ ν : YoungDiagram} (hle : lam ≤ ν) (T : SuperTableau ε μ) :
    Nat.card (lrSkewFiber ε lam ν T) = stableSuperLRCoeff ε lam μ ν := by
  rw [stableSuperLRCoeff_def, Nat.card_congr (lrSkewFiberEmbEquiv
    (extInlEmb α (ν.rowLen 0 + ν.colLen 0)) (extParity_extInlEmb ε _) T)]
  exact card_lrSkewFiber (extParity ε (ν.rowLen 0 + ν.colLen 0)) hle ⟨diagExtTableau ε ν⟩ _

/-- **Unconditional skew-fiber independence**: for any signed alphabet `(α, ε)` and `lam ≤ ν`,
`Nat.card (lrSkewFiber ε lam ν T)` is independent of `T : SuperTableau ε μ`, even when
`SuperTableau ε ν` is empty. -/
theorem card_lrSkewFiber_eq {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    {lam μ ν : YoungDiagram} (hle : lam ≤ ν) (T₁ T₂ : SuperTableau ε μ) :
    Nat.card (lrSkewFiber ε lam ν T₁) = Nat.card (lrSkewFiber ε lam ν T₂) :=
  (card_lrSkewFiber_eq_stableSuperLRCoeff ε hle T₁).trans
    (card_lrSkewFiber_eq_stableSuperLRCoeff ε hle T₂).symm

/-- Whenever `SuperTableau ε ν` is nonempty, `stableSuperLRCoeff ε lam μ ν` coincides with
`superLRCoeff ε lam μ ν`. -/
theorem stableSuperLRCoeff_eq_superLRCoeff {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    {lam μ ν : YoungDiagram} (hν : Nonempty (SuperTableau ε ν)) :
    stableSuperLRCoeff ε lam μ ν = superLRCoeff ε lam μ ν := by
  by_cases hle : lam ≤ ν
  · by_cases hμ : Nonempty (SuperTableau ε μ)
    · obtain ⟨T⟩ := hμ
      exact (card_lrSkewFiber_eq_stableSuperLRCoeff ε hle T).symm.trans
        (card_lrSkewFiber ε hle hν T)
    · obtain ⟨t⟩ := hν
      let emb := extInlEmb α (ν.rowLen 0 + ν.colLen 0)
      let ε' := extParity ε (ν.rowLen 0 + ν.colLen 0)
      have hhf : ∀ a, ε' (emb a) = ε a := extParity_extInlEmb ε _
      have hemp₁ : IsEmpty (lrMulFiber ε' lam μ (mapTableauEmb emb hhf t)) :=
        ⟨fun ⟨⟨t', t''⟩, hp⟩ ↦ hμ ⟨by
          classical
          have hrel : SuperPlacticRel ε' (t'.colReading ++ t''.colReading)
              (mapTableauEmb emb hhf t).colReading := by
            rw [mem_lrMulFiber, sigma_superTableau_eq_iff_toRows, toRows_tableauStar] at hp
            rw [crossSectionProperty_rows, SuperTableau.superRS_fst_colReading, hp]
          have hperm := hrel.perm
          exact
            { entry := fun i j ↦
                if h : ∃ a, t'' i j = some (emb a) then some h.choose else none
              isSome' := fun {i j} hm ↦ by
                obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (t''.isSome hm)
                have hb_mem : b ∈ (mapTableauEmb emb hhf t).colReading :=
                  hperm.subset (mem_append_right _ (t''.mem_colReading_iff.mpr
                    ⟨i, j, hm, t''.get_eq_of_eq_some hm hb⟩))
                rw [colReading_mapTableauEmb, List.mem_map] at hb_mem
                obtain ⟨a, _, rfl⟩ := hb_mem
                have hex : ∃ a, t'' i j = some (emb a) := ⟨a, hb⟩
                rw [dite_eq_left hex]; rfl
              zeros' := fun {i j} hm ↦
                dite_eq_right fun ⟨a, ha⟩ ↦ by rw [t''.zeros hm] at ha; cases ha
              row_rel' := fun {i j₁ j₂ x y} hj hm hx hy ↦ by
                have h1 : ∃ a, t'' i j₁ = some (emb a) := by
                  by_contra hn; rw [dite_eq_right hn] at hx; cases hx
                have h2 : ∃ a, t'' i j₂ = some (emb a) := by
                  by_contra hn; rw [dite_eq_right hn] at hy; cases hy
                rw [dite_eq_left h1, Option.some.injEq] at hx
                rw [dite_eq_left h2, Option.some.injEq] at hy
                exact (superRowRel_mapEmb emb hhf x y).mp
                  (t''.row_rel' hj hm (hx ▸ h1.choose_spec) (hy ▸ h2.choose_spec))
              col_rel' := fun {i₁ i₂ j x y} hi hm hx hy ↦ by
                have h1 : ∃ a, t'' i₁ j = some (emb a) := by
                  by_contra hn; rw [dite_eq_right hn] at hx; cases hx
                have h2 : ∃ a, t'' i₂ j = some (emb a) := by
                  by_contra hn; rw [dite_eq_right hn] at hy; cases hy
                rw [dite_eq_left h1, Option.some.injEq] at hx
                rw [dite_eq_left h2, Option.some.injEq] at hy
                exact (superColRel_mapEmb emb hhf x y).mp
                  (t''.col_rel' hi hm (hx ▸ h1.choose_spec) (hy ▸ h2.choose_spec)) }⟩⟩
      have hemp₂ : IsEmpty (lrMulFiber ε lam μ t) := ⟨fun ⟨⟨_, t''⟩, _⟩ ↦ hμ ⟨t''⟩⟩
      rw [stableSuperLRCoeff_def, ← card_lrMulFiber ε' lam μ (mapTableauEmb emb hhf t),
        ← card_lrMulFiber ε lam μ t, @Nat.card_of_isEmpty _ hemp₁, @Nat.card_of_isEmpty _ hemp₂]
  · rw [stableSuperLRCoeff_def, superLRCoeff_eq_zero_of_not_le _ hle,
      superLRCoeff_eq_zero_of_not_le _ hle]

private theorem sigma_cast_pair {α : Type*} [LinearOrder α] {ε : α → ZMod 2}
    (p : Σ κ, SuperTableau ε κ) {μ₂ : YoungDiagram} (h : p.1 = μ₂) :
    (⟨μ₂, h ▸ p.2⟩ : Σ κ, SuperTableau ε κ) = p := by
  rcases p with ⟨μ₁, t⟩; dsimp only at h; subst h; rfl

/-- **Unconditional skew Littlewood--Richardson rule in $R_\Sigma$**:
for every finite signed alphabet `(α, ε)` and `lam ≤ ν`, `superSkewSchurPlactic ε lam ν` expands
over `(ν.card - lam.card).Partition` with coefficients `stableSuperLRCoeff ε lam _ ν`, without
requiring `Nonempty (SuperTableau ε ν)`. -/
theorem superSkewSchurPlactic_eq_stable {α : Type*} [LinearOrder α] [Fintype α]
    (ε : α → ZMod 2) {lam ν : YoungDiagram} (hle : lam ≤ ν) :
    superSkewSchurPlactic ε lam ν =
      ∑ κ : (ν.card - lam.card).Partition,
        (stableSuperLRCoeff ε lam (YoungDiagram.ofPartition κ) ν : ℤ) •
          superSchurPlactic ε (YoungDiagram.ofPartition κ) := by
  classical
  let g : SuperSkewTableau ε lam ν →
      Σ κ : (ν.card - lam.card).Partition, SuperTableau ε (YoungDiagram.ofPartition κ) :=
    fun S ↦
      let rt := rectify S
      let hc : rt.1.card = ν.card - lam.card := by
        rw [← SuperTableau.length_colReading rt.2,
          ← (colReading_rectify_rel S).length_eq, SuperSkewTableau.length_colReading]
      ⟨rt.1.toPartition hc, (YoungDiagram.ofPartition_toPartition hc).symm ▸ rt.2⟩
  have hg_eq : ∀ S : SuperSkewTableau ε lam ν,
      (⟨YoungDiagram.ofPartition (g S).1, (g S).2⟩ : Σ κ, SuperTableau ε κ) = rectify S :=
    fun S ↦ sigma_cast_pair (rectify S) (YoungDiagram.ofPartition_toPartition _).symm
  have hg_plactic : ∀ S : SuperSkewTableau ε lam ν,
      SuperPlacticMonoid.mk ε S.colReading = tableauToPlactic (g S).2 := fun S ↦ by
    rw [tableauToPlactic_def, SuperPlacticMonoid.mk_eq_mk, crossSectionProperty_rows,
      (crossSectionProperty_rows ε _ _).mp (colReading_rectify_rel S),
      SuperTableau.superRS_fst_colReading, SuperTableau.superRS_fst_colReading,
      (sigma_superTableau_eq_iff_toRows.mp (hg_eq S)).symm]
  have hg_fib : ∀ (q : Σ κ : (ν.card - lam.card).Partition,
      SuperTableau ε (YoungDiagram.ofPartition κ)) (S : SuperSkewTableau ε lam ν),
      g S = q ↔ S ∈ lrSkewFiber ε lam ν q.2 := by
    intro ⟨κ, T⟩ S; rw [mem_lrSkewFiber, ← hg_eq S]
    refine ⟨fun hS ↦ by rw [hS], fun h ↦ ?_⟩
    exact Sigma.ext (YoungDiagram.ofPartition_injective (congrArg Sigma.fst h))
      (Sigma.ext_iff.mp h).2
  have hcard : ∀ q : Σ κ : (ν.card - lam.card).Partition,
      SuperTableau ε (YoungDiagram.ofPartition κ),
      Nat.card { S // g S = q } = stableSuperLRCoeff ε lam (YoungDiagram.ofPartition q.1) ν := by
    intro ⟨κ, T⟩; rw [← card_lrSkewFiber_eq_stableSuperLRCoeff ε hle T]
    exact Nat.card_congr ⟨fun ⟨S, hS⟩ ↦ ⟨S, (hg_fib ⟨κ, T⟩ S).mp hS⟩,
      fun ⟨S, hS⟩ ↦ ⟨S, (hg_fib ⟨κ, T⟩ S).mpr hS⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [superSkewSchurPlactic_def, Finset.sum_congr rfl fun S _ ↦ by
    rw [hg_plactic S, tableauToPlactic_def], ← Finset.sum_fiberwise Finset.univ g]
  have h1 : ∀ q : Σ κ : (ν.card - lam.card).Partition, SuperTableau ε (YoungDiagram.ofPartition κ),
      ∑ S ∈ Finset.univ.filter (fun S ↦ g S = q),
        MonoidAlgebra.single (SuperPlacticMonoid.mk ε (g S).2.colReading) (1 : ℤ) =
        (stableSuperLRCoeff ε lam (YoungDiagram.ofPartition q.1) ν : ℤ) •
          MonoidAlgebra.single (tableauToPlactic q.2) (1 : ℤ) := fun q ↦ by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard q,
      tableauToPlactic_def]
  rw [Finset.sum_congr rfl fun q _ ↦ h1 q, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun κ _ ↦ by rw [superSchurPlactic_def, Finset.smul_sum]

/-- **Unconditional skew Littlewood--Richardson rule in $\mathbb{Z}[X]$**. -/
theorem superSkewSchurPoly_eq_stable {α : Type*} [LinearOrder α] [Fintype α]
    (ε : α → ZMod 2) {lam ν : YoungDiagram} (hle : lam ≤ ν) :
    superSkewSchurPoly ε lam ν =
      ∑ κ : (ν.card - lam.card).Partition,
        (stableSuperLRCoeff ε lam (YoungDiagram.ofPartition κ) ν : ℤ) •
          superSchurPoly ε (YoungDiagram.ofPartition κ) := by
  simp only [superSkewSchurPoly_def, superSchurPoly_def, superSkewSchurPlactic_eq_stable ε hle,
    map_sum, map_zsmul]

end Stabilization

end AlphabetEmbeddingAndStabilization

/-! ### Classical vs. Stabilized Witness (`SS:Yamanouchi`) -/

section YamanouchiOuterNonemptinessWitness

/-- Finite-alphabet outer-nonemptiness necessity witness for `SS:Yamanouchi`
(`SuperRSK.tex:4103-4112`): over `(Fin 1, hookParity 1 0)` with `lam = (1)`, `μ = (1)`, and
`ν = (1, 1)`, `lam ≤ ν` and `Nat.card (ClassicalLRTableau lam ν μ) = 1`, yet
`IsEmpty (SuperTableau (hookParity 1 0) ν)`, so `superLRCoeff (hookParity 1 0) lam μ ν = 0`,
whereas alphabet stabilization gives `stableSuperLRCoeff (hookParity 1 0) lam μ ν = 1`. -/
theorem yamanouchi_nonempty_outer_necessary :
    let ε := hookParity 1 0
    let lam := YoungDiagram.ofRowLens [1] (by decide)
    let μ := YoungDiagram.ofRowLens [1] (by decide)
    let ν := YoungDiagram.ofRowLens [1, 1] (by decide)
    lam ≤ ν ∧ IsEmpty (SuperTableau ε ν) ∧ Nat.card (TauCeti.LRTableau lam ν μ) = 1 ∧
      superLRCoeff ε lam μ ν = 0 ∧ stableSuperLRCoeff ε lam μ ν = 1 := by
  intro ε lam μ ν
  have hlam_mem : ∀ i j, (i, j) ∈ lam ↔ i = 0 ∧ j = 0 := fun i j ↦ by
    change (i, j) ∈ YoungDiagram.ofRowLens [1] (by decide) ↔ _
    rw [YoungDiagram.mem_ofRowLens]
    exact ⟨fun ⟨hi, hj⟩ ↦ by simp at hi hj; exact ⟨by omega, by omega⟩,
      fun ⟨hi, hj⟩ ↦ by subst hi; subst hj; decide⟩
  have hν_mem : ∀ i j, (i, j) ∈ ν ↔ (i = 0 ∨ i = 1) ∧ j = 0 := fun i j ↦ by
    change (i, j) ∈ YoungDiagram.ofRowLens [1, 1] (by decide) ↔ _
    rw [YoungDiagram.mem_ofRowLens]
    exact ⟨fun ⟨hi, hj⟩ ↦ by
      simp at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp at hj <;> omega,
      fun ⟨h, hj⟩ ↦ by rcases h with rfl | rfl <;> subst hj <;> decide⟩
  have hsdiff_iff : ∀ i j, (i, j) ∈ ν.cells \ lam.cells ↔ i = 1 ∧ j = 0 := fun i j ↦ by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, hν_mem, hlam_mem]; omega
  have hle : lam ≤ ν := fun ⟨i, j⟩ h ↦ (hν_mem i j).mpr (by have := (hlam_mem i j).mp h; omega)
  have hempty : IsEmpty (SuperTableau ε ν) := ⟨fun T ↦ by
    have h00 : (0, 0) ∈ ν := (hν_mem 0 0).mpr ⟨Or.inl rfl, rfl⟩
    have h10 : (1, 0) ∈ ν := (hν_mem 1 0).mpr ⟨Or.inr rfl, rfl⟩
    have hc := T.colRel (by omega : 0 < 1) h10
    rw [Fin.eq_zero (T.get 0 0 h00), Fin.eq_zero (T.get 1 0 h10), superColRel_refl_iff] at hc
    revert hc; decide⟩
  have hμ_rowLen : ∀ k, μ.rowLen k = if k = 0 then 1 else 0 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; rw [ite_eq_left rfl]
      have h0 : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp
        (by change (0, 0) ∈ lam; exact (hlam_mem 0 0).mpr ⟨rfl, rfl⟩)
      have h1 : ¬ 1 < μ.rowLen 0 := fun h ↦ by
        have hm := (hlam_mem 0 1).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h); omega
      omega
    · rw [ite_eq_right hk]
      have h0 : ¬ 0 < μ.rowLen k := fun h ↦
        hk ((hlam_mem k 0).mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)).1
      omega
  have hlr_card : Nat.card (TauCeti.LRTableau lam ν μ) = 1 := by
    let T0_skew : SkewSemistandardYoungTableau lam ν :=
      { entry := fun _ _ ↦ 0, le := hle, row_weak' := fun _ _ _ ↦ le_rfl,
        col_strict' := fun hi h₁ h₂ ↦ by rw [hν_mem] at h₂; rw [hlam_mem] at h₁; exfalso; omega,
        zeros_inner' := fun _ ↦ rfl, zeros' := fun _ ↦ rfl }
    have hT0_content : ⇑T0_skew.content = μ.rowLen := by
      ext k; rw [SkewSemistandardYoungTableau.content_apply, hμ_rowLen]
      have hset : (ν.cells \ lam.cells).filter (fun c ↦ T0_skew c.1 c.2 = k) =
          if k = 0 then {(1, 0)} else ∅ := by
        split_ifs with hk
        · ext ⟨i, j⟩; simp only [Finset.mem_filter, hsdiff_iff, Finset.mem_singleton, Prod.ext_iff]
          change (i = 1 ∧ j = 0) ∧ 0 = k ↔ _; omega
        · rw [Finset.filter_eq_empty_iff]; intro ⟨i, j⟩ _; change 0 = k →
          False; exact fun h ↦ hk h.symm
      rw [hset]; split_ifs <;> simp
    have hT0_lat : T0_skew.readingWord.IsLatticeWord := by
      rw [SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]; intro k x
      have hz : ∀ r, T0_skew.rowCount r (k + 1) = 0 := fun r ↦ by
        rw [SkewSemistandardYoungTableau.rowCount_def, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro j _ hbad; change 0 = k + 1 at hbad; omega
      simp [hz]
    let T0 : TauCeti.LRTableau lam ν μ := ⟨T0_skew, hT0_content, hT0_lat⟩
    have huniq : ∀ T : TauCeti.LRTableau lam ν μ, T = T0 := fun T ↦ by
      refine Subtype.ext (SkewSemistandardYoungTableau.ext fun i j ↦ ?_)
      by_cases hij : (i, j) ∈ ν.cells \ lam.cells
      · obtain ⟨rfl, rfl⟩ := (hsdiff_iff i j).mp hij
        have hc0 : T.1.content 0 = 1 := by rw [T.2.1, hμ_rowLen]; rfl
        rw [SkewSemistandardYoungTableau.content_apply] at hc0
        by_contra hne
        have he : (ν.cells \ lam.cells).filter (fun c ↦ T.1 c.1 c.2 = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro ⟨a, b⟩ hab heq
          obtain ⟨rfl, rfl⟩ := (hsdiff_iff a b).mp hab; exact hne heq
        rw [he, Finset.card_empty] at hc0; omega
      · rw [T.1.zeros_of_notMem_sdiff hij]; rfl
    have heq : TauCeti.LRTableau lam ν μ ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ T0, fun T ↦ (huniq T).symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_unit]
  have hstab_one : stableSuperLRCoeff ε lam μ ν = 1 := by
    have hμ_eq : μ = exLRBox1 := exLRBox1_def.symm
    let Tμ : SuperTableau ε μ := hμ_eq ▸ exLRBox1Tab ε 0
    rw [← card_lrSkewFiber_eq_stableSuperLRCoeff ε hle Tμ]
    let S0 : SuperSkewTableau ε lam ν :=
      { entry := fun i j ↦ if i = 1 ∧ j = 0 then some 0 else none, le := hle,
        isSome' := fun {i j} hin hout ↦ by
          obtain ⟨rfl, rfl⟩ := (hsdiff_iff i j).mp (Finset.mem_sdiff.mpr ⟨hout, hin⟩); simp
        none_inner' := fun {i j} hin ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ by
          subst h1; subst h2; exact absurd ((hlam_mem 1 0).mp hin) (by decide)
        none_outer' := fun {i j} hout ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ by
          subst h1; subst h2; exact hout ((hν_mem 1 0).mpr ⟨Or.inr rfl, rfl⟩)
        row_rel' := fun {i j₁ j₂ _ _} _ _ _ hx hy ↦ by
          have h1 : i = 1 ∧ j₁ = 0 := by by_contra h; rw [ite_eq_right h] at hx; cases hx
          have h2 : i = 1 ∧ j₂ = 0 := by by_contra h; rw [ite_eq_right h] at hy; cases hy
          omega
        col_rel' := fun {i₁ i₂ j _ _} _ _ _ hx hy ↦ by
          have h1 : i₁ = 1 ∧ j = 0 := by by_contra h; rw [ite_eq_right h] at hx; cases hx
          have h2 : i₂ = 1 ∧ j = 0 := by by_contra h; rw [ite_eq_right h] at hy; cases hy
          omega }
    have hS_uniq : ∀ S : SuperSkewTableau ε lam ν, S = S0 := fun S ↦ by
      apply SuperSkewTableau.ext; intro i j
      by_cases hij : (i, j) ∈ ν.cells \ lam.cells
      · obtain ⟨rfl, rfl⟩ := (hsdiff_iff i j).mp hij; have hm := Finset.mem_sdiff.mp hij
        rw [S.eq_some_get hm.2 hm.1, S0.eq_some_get hm.2 hm.1,
          Fin.eq_zero (S.get 1 0 hm.2 hm.1), Fin.eq_zero (S0.get 1 0 hm.2 hm.1)]
      · rw [S.none_of_notMem_sdiff hij, S0.none_of_notMem_sdiff hij]
    have hS0_col : S0.colReading = [0] := by
      have hlen : S0.colReading.length = 1 := by
        have hc1 : ν.card = 2 := by
          rw [← YoungDiagram.sum_rowLens_eq_card]
          change (YoungDiagram.ofRowLens [1, 1] _).rowLens.sum = 2
          rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide
        have hc2 : lam.card = 1 := by
          rw [← YoungDiagram.sum_rowLens_eq_card]
          change (YoungDiagram.ofRowLens [1] _).rowLens.sum = 1
          rw [YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]; decide
        rw [SuperSkewTableau.length_colReading, hc1, hc2]
      rcases hcr : S0.colReading with _ | ⟨x, _ | _⟩ <;> simp [hcr] at hlen; rw [Fin.eq_zero x]
    have hrec0 : rectify S0 = ⟨μ, Tμ⟩ := by
      have hcast : ∀ {κ₁ κ₂ : YoungDiagram} (h : κ₁ = κ₂) (t : SuperTableau ε κ₂),
          (⟨κ₁, h ▸ t⟩ : Σ κ, SuperTableau ε κ) = ⟨κ₂, t⟩ := fun h t ↦ by subst h; rfl
      rw [hcast hμ_eq (exLRBox1Tab ε 0), rectify_eq_ofWord, hS0_col,
        sigma_superTableau_eq_iff_toRows, SuperTableau.toRows_ofWord, toRows_exLRBox1Tab]
      decide
    have heq : lrSkewFiber ε lam ν Tμ ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨S0, mem_lrSkewFiber.mpr hrec0⟩,
        fun ⟨S, _⟩ ↦ Subtype.ext (hS_uniq S).symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_unit]
  exact ⟨hle, hempty, hlr_card, superLRCoeff_eq_zero_of_isEmpty ε lam μ ν hempty, hstab_one⟩

end YamanouchiOuterNonemptinessWitness

end Papers.arxiv_2206_15451
end

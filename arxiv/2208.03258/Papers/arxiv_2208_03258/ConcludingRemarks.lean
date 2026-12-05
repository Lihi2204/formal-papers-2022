module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren, "A
   convex set with a rich difference", arXiv:2208.03258, https://arxiv.org/abs/2208.03258.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexRepresentation
public import Papers.arxiv_2208_03258.Construction
public import Papers.arxiv_2208_03258.Defs
public import Papers.arxiv_2208_03258.UpperBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks and Optimality

This module formalizes Section "Concluding remarks" of Oliver Roche-Newton and Audie Warren,
*"A convex set with a rich difference"* (`arXiv:2208.03258`), together with the joint optimality
theorem combining the main construction and representation upper bound, in Lean with standard
axioms:

1. **Sumset representation upper bound (`addSumCount_le_const_mul_card_rpow`,
   `exists_const_addSumCount_le`)**: for every additively convex finite subset `A ⊆ ℝ` and every
   `C : ℝ`, `addSumCount A A C ≤ 29 * |A| ^ (2 / 3)`.
2. **Rich-difference cardinality upper bound (`card_filter_addDiffCount_ge_le`,
   `card_filter_addDiffCount_ge_real_le`)**: for every additively convex finite subset `A ⊆ ℝ`
   and threshold `t ≥ 1`, `|{d ∈ A - A : t ≤ addDiffCount A A d}| ≤ 32768 * |A| ^ 3 / t ^ 3`.
3. **Rich-difference cardinality lower bound (`exists_isAddConvex_card_rich_diffs_ge`,
   `exists_isAddConvex_card_nonzero_rich_diffs_ge`)**: gluing `⌊n / (2t)⌋` rapidly scaled copies
   of the `2t`-element integer construction with `n mod (2t)` separated singletons yields an
   additively convex set `A ⊆ ℝ` of size `n` having `≫ n / t` differences of multiplicity at
   least `t`.
4. **Joint optimality (`optimal_rich_difference_representation`)**: for every `m ≥ 1`, every
   additively convex set `A ⊆ ℝ` of size `2 * m` satisfies `addDiffCount A A d ≤ m` for all
   `d ≠ 0`, and equality `addDiffCount A A d = m` is attained.

## Source correspondence

* `main.tex`, Section "Concluding remarks":
  * Equation `\eqref{reps}`: `Papers.arxiv_2208_03258.addSumCount_le_const_mul_card_rpow`,
    `Papers.arxiv_2208_03258.exists_const_addSumCount_le`
  * Equation `\eqref{upper}`: `Papers.arxiv_2208_03258.card_filter_addDiffCount_ge_le`,
    `Papers.arxiv_2208_03258.card_filter_addDiffCount_ge_real_le`
  * Equation `\eqref{lower}`: `Papers.arxiv_2208_03258.exists_isAddConvex_card_rich_diffs_ge`,
    `Papers.arxiv_2208_03258.exists_isAddConvex_card_nonzero_rich_diffs_ge`
  * Joint optimality of the main construction and upper bound:
    `Papers.arxiv_2208_03258.optimal_rich_difference_representation`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2208_03258

/-! ### 1. Sumset Representation and Rich-Difference Upper Bounds -/

section UpperBounds

/-- For any additively convex finite set `A ⊆ ℝ` and target `C : ℝ`, the number of sum
representations `a + b = C` with `a, b ∈ A` satisfies
`Finset.addSumCount A A C ≤ 29 * (A.card : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem addSumCount_le_const_mul_card_rpow
    {A : Finset ℝ} (hA : A.IsAddConvex) (C : ℝ) :
    (PaperLib.Finset.addSumCount A A C : ℝ) ≤ 29 * (A.card : ℝ) ^ (2 / 3 : ℝ) :=
  hA.addSumCount_le C

/-- There exists an absolute constant `K > 0` such that every additively convex finite set
`A ⊆ ℝ` and target `C : ℝ` satisfy `Finset.addSumCount A A C ≤ K * (A.card : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem exists_const_addSumCount_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℝ), A.IsAddConvex → ∀ C : ℝ,
      (PaperLib.Finset.addSumCount A A C : ℝ) ≤ K * (A.card : ℝ) ^ (2 / 3 : ℝ) :=
  ⟨29, by norm_num, fun _ hA C ↦ addSumCount_le_const_mul_card_rpow hA C⟩

/-- For any additively convex finite set `A ⊆ ℝ` and natural-number threshold `t ≥ 1`, the number
of differences `d ∈ A - A` occurring at least `t` times in `A ×ˢ A` is at most
`32768 * (A.card : ℝ) ^ 3 / (t : ℝ) ^ 3`. -/
theorem card_filter_addDiffCount_ge_le
    {A : Finset ℝ} (hA : A.IsAddConvex) {t : ℕ} (ht : 1 ≤ t) :
    (((A - A).filter fun d ↦ t ≤ Finset.addDiffCount A A d).card : ℝ) ≤
      32768 * (A.card : ℝ) ^ 3 / (t : ℝ) ^ 3 :=
  hA.card_filter_addDiffCount_ge_le ht

/-- For any additively convex finite set `A ⊆ ℝ` and real threshold `t ≥ 1`, the number of
differences `d ∈ A - A` occurring at least `t` times in `A ×ˢ A` is at most
`32768 * (A.card : ℝ) ^ 3 / t ^ 3`. -/
theorem card_filter_addDiffCount_ge_real_le
    {A : Finset ℝ} (hA : A.IsAddConvex) {t : ℝ} (ht : 1 ≤ t) :
    (((A - A).filter fun d ↦ t ≤ (Finset.addDiffCount A A d : ℝ)).card : ℝ) ≤
      32768 * (A.card : ℝ) ^ 3 / t ^ 3 := by
  let k : ℕ := Nat.ceil t
  have hk_pos : 0 < t := by linarith
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr hk_pos
  have htk : t ≤ (k : ℝ) := Nat.le_ceil t
  have hsub : ((A - A).filter fun d ↦ t ≤ (Finset.addDiffCount A A d : ℝ)) ⊆
      ((A - A).filter fun d ↦ k ≤ Finset.addDiffCount A A d) := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, Nat.ceil_le.mpr hd.2⟩
  have hcard : (((A - A).filter fun d ↦ t ≤ (Finset.addDiffCount A A d : ℝ)).card : ℝ) ≤
      (((A - A).filter fun d ↦ k ≤ Finset.addDiffCount A A d).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hnat := card_filter_addDiffCount_ge_le hA hk1
  have hpow : t ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ hk_pos.le htk 3
  have hdiv : 32768 * (A.card : ℝ) ^ 3 / (k : ℝ) ^ 3 ≤
      32768 * (A.card : ℝ) ^ 3 / t ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  exact hcard.trans (hnat.trans hdiv)

end UpperBounds

/-! ### 2. Gluing Construction for the Rich-Difference Lower Bound -/

section GluingLowerBound

/-- Positive affine transform of a finite integer set `B₀`, shifted to start at `a` with scale
`b`. -/
private def affineIntBlock (B₀ : Finset ℤ) (m₀ a b : ℤ) : Finset ℤ :=
  B₀.image (fun x ↦ a + b * (x - m₀))

private lemma affineIntBlock_strictMono {m₀ a b : ℤ} (hb : 0 < b) :
    StrictMono (fun x : ℤ ↦ a + b * (x - m₀)) := by
  intro x y hxy
  nlinarith

private lemma affineIntBlock_card {B₀ : Finset ℤ} {m₀ a b : ℤ} (hb : 0 < b) :
    (affineIntBlock B₀ m₀ a b).card = B₀.card :=
  Finset.card_image_of_injective B₀ (affineIntBlock_strictMono hb).injective

private lemma affineIntBlock_nonempty {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty) (m₀ a b : ℤ) :
    (affineIntBlock B₀ m₀ a b).Nonempty :=
  hB₀.image _

private lemma affineIntBlock_orderEmbOfFin {B₀ : Finset ℤ} {m₀ a b : ℤ} (hb : 0 < b)
    (k : ℕ) (hk : k < (affineIntBlock B₀ m₀ a b).card) :
    (affineIntBlock B₀ m₀ a b).orderEmbOfFin rfl ⟨k, hk⟩ =
      a + b * (B₀.orderEmbOfFin rfl ⟨k, (affineIntBlock_card hb) ▸ hk⟩ - m₀) := by
  have hcard : (affineIntBlock B₀ m₀ a b).card = B₀.card := affineIntBlock_card hb
  let f : Fin (affineIntBlock B₀ m₀ a b).card → ℤ := fun i ↦
    a + b * (B₀.orderEmbOfFin rfl ⟨i.1, hcard ▸ i.2⟩ - m₀)
  have hf : StrictMono f := fun i j hij ↦
    affineIntBlock_strictMono hb ((B₀.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij))
  have heq : (affineIntBlock B₀ m₀ a b).orderEmbOfFin rfl = OrderEmbedding.ofStrictMono f hf :=
    (Finset.orderEmbOfFin_unique' rfl fun i ↦
      Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem B₀ rfl _)).symm
  rw [heq]
  rfl

private lemma affineIntBlock_sub {B₀ : Finset ℤ} {m₀ a b : ℤ} (hb : 0 < b)
    {i j : ℕ} (hi : i < (affineIntBlock B₀ m₀ a b).card)
    (hj : j < (affineIntBlock B₀ m₀ a b).card) :
    (affineIntBlock B₀ m₀ a b).orderEmbOfFin rfl ⟨j, hj⟩ -
      (affineIntBlock B₀ m₀ a b).orderEmbOfFin rfl ⟨i, hi⟩ =
      b * (B₀.orderEmbOfFin rfl ⟨j, (affineIntBlock_card hb) ▸ hj⟩ -
        B₀.orderEmbOfFin rfl ⟨i, (affineIntBlock_card hb) ▸ hi⟩) := by
  rw [affineIntBlock_orderEmbOfFin hb j hj, affineIntBlock_orderEmbOfFin hb i hi]
  ring

private lemma affineIntBlock_isAddConvex {B₀ : Finset ℤ} (hB₀ : B₀.IsAddConvex)
    {m₀ a b : ℤ} (hb : 0 < b) :
    (affineIntBlock B₀ m₀ a b).IsAddConvex := by
  intro i hi
  rw [affineIntBlock_sub hb (by omega) (by omega), affineIntBlock_sub hb (by omega) hi]
  exact mul_lt_mul_of_pos_left (hB₀ i ((affineIntBlock_card hb) ▸ hi)) hb

private lemma affineIntBlock_min' {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty) {a b : ℤ} (hb : 0 < b) :
    (affineIntBlock B₀ (B₀.min' hB₀) a b).min' (affineIntBlock_nonempty hB₀ _ a b) = a := by
  have hne := affineIntBlock_nonempty hB₀ (B₀.min' hB₀) a b
  rw [← Finset.orderEmbOfFin_zero rfl hne.card_pos,
    affineIntBlock_orderEmbOfFin hb 0 hne.card_pos,
    Finset.orderEmbOfFin_zero rfl hB₀.card_pos]
  ring

private lemma affineIntBlock_max' {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty) {a b : ℤ} (hb : 0 < b) :
    (affineIntBlock B₀ (B₀.min' hB₀) a b).max' (affineIntBlock_nonempty hB₀ _ a b) =
      a + b * (B₀.max' hB₀ - B₀.min' hB₀) := by
  have hne := affineIntBlock_nonempty hB₀ (B₀.min' hB₀) a b
  have hcard : (affineIntBlock B₀ (B₀.min' hB₀) a b).card = B₀.card := affineIntBlock_card hb
  have hlast := Finset.orderEmbOfFin_last (s := affineIntBlock B₀ (B₀.min' hB₀) a b)
    rfl hne.card_pos
  rw [← hlast, affineIntBlock_orderEmbOfFin hb _ _]
  have hfin : (⟨(affineIntBlock B₀ (B₀.min' hB₀) a b).card - 1,
      by have := hne.card_pos; omega⟩ : Fin B₀.card) =
      ⟨B₀.card - 1, by have := hB₀.card_pos; omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin, Finset.orderEmbOfFin_last rfl hB₀.card_pos]

private lemma affineIntBlock_first_gap_ge {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty)
    (hB₀2 : 2 ≤ B₀.card) {a b : ℤ} (hb : 0 < b)
    (h2 : 2 ≤ (affineIntBlock B₀ (B₀.min' hB₀) a b).card) :
    b ≤ (affineIntBlock B₀ (B₀.min' hB₀) a b).orderEmbOfFin rfl ⟨1, by omega⟩ -
      (affineIntBlock B₀ (B₀.min' hB₀) a b).orderEmbOfFin rfl ⟨0, by omega⟩ := by
  rw [affineIntBlock_sub hb (by omega) (by omega)]
  have hlt : B₀.orderEmbOfFin rfl ⟨0, by omega⟩ < B₀.orderEmbOfFin rfl ⟨1, by omega⟩ :=
    (B₀.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  nlinarith

private lemma affineIntBlock_last_gap_le {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty)
    (hB₀2 : 2 ≤ B₀.card) {a b : ℤ} (hb : 0 < b)
    (h2 : 2 ≤ (affineIntBlock B₀ (B₀.min' hB₀) a b).card) :
    (affineIntBlock B₀ (B₀.min' hB₀) a b).orderEmbOfFin rfl
        ⟨(affineIntBlock B₀ (B₀.min' hB₀) a b).card - 1, by omega⟩ -
      (affineIntBlock B₀ (B₀.min' hB₀) a b).orderEmbOfFin rfl
        ⟨(affineIntBlock B₀ (B₀.min' hB₀) a b).card - 2, by omega⟩ ≤
      b * (B₀.max' hB₀ - B₀.min' hB₀) := by
  have hcard : (affineIntBlock B₀ (B₀.min' hB₀) a b).card = B₀.card := affineIntBlock_card hb
  rw [affineIntBlock_sub hb (by omega) (by omega)]
  have hf1 : (⟨(affineIntBlock B₀ (B₀.min' hB₀) a b).card - 1, by omega⟩ : Fin B₀.card) =
      ⟨B₀.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hf2 : (⟨(affineIntBlock B₀ (B₀.min' hB₀) a b).card - 2, by omega⟩ : Fin B₀.card) =
      ⟨B₀.card - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hf1, hf2]
  have hmin := Finset.min'_le B₀ _ (Finset.orderEmbOfFin_mem B₀ rfl ⟨B₀.card - 2, by omega⟩)
  have hmax := Finset.le_max' B₀ _ (Finset.orderEmbOfFin_mem B₀ rfl ⟨B₀.card - 1, by omega⟩)
  exact mul_le_mul_of_nonneg_left (by omega) hb.le

/-- Scale sequence `(S + 1) ^ j` separating consecutive glued blocks. -/
private def gluedScale (S : ℤ) (j : ℕ) : ℤ :=
  (S + 1) ^ j

/-- Span `max' - min'` of block `j` in the glued integer construction. -/
private def gluedSpan (S M₀ m₀ : ℤ) (q j : ℕ) : ℤ :=
  if j < q then gluedScale S j * (M₀ - m₀) else 0

/-- Bridge gap between block `j` and block `j + 1` in the glued integer construction. -/
private def gluedBridge (S : ℤ) (q j : ℕ) : ℤ :=
  if j < q then gluedScale S j * S else gluedScale S q * S + (j : ℤ)

/-- Starting point `min'` of block `j` in the glued integer construction. -/
private def gluedShift (S M₀ m₀ : ℤ) (q : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => gluedShift S M₀ m₀ q j + gluedSpan S M₀ m₀ q j + gluedBridge S q j

private lemma gluedScale_pos {S : ℤ} (hS : 2 ≤ S) (j : ℕ) : 0 < gluedScale S j :=
  pow_pos (by omega) j

private lemma gluedScale_lt_succ {S : ℤ} (hS : 2 ≤ S) (j : ℕ) :
    gluedScale S j < gluedScale S (j + 1) := by
  rw [gluedScale, gluedScale, pow_succ]
  nlinarith [pow_pos (by omega : 0 < S + 1) j]

private lemma gluedScale_le_of_le {S : ℤ} (hS : 2 ≤ S) {i j : ℕ} (hij : i ≤ j) :
    gluedScale S i ≤ gluedScale S j :=
  pow_le_pow_right₀ (by omega) hij

private lemma gluedScale_mul_S_lt_succ {S : ℤ} (hS : 2 ≤ S) (j : ℕ) :
    gluedScale S j * S < gluedScale S (j + 1) := by
  rw [gluedScale, gluedScale, pow_succ]
  nlinarith [pow_pos (by omega : 0 < S + 1) j]

private lemma gluedBridge_pos {S : ℤ} (hS : 2 ≤ S) (q j : ℕ) :
    0 < gluedBridge S q j := by
  dsimp [gluedBridge]
  split_ifs
  · exact mul_pos (gluedScale_pos hS j) (by omega)
  · have hpos := mul_pos (gluedScale_pos hS q) (by omega : 0 < S)
    omega

private lemma gluedBridge_lt_succ_of_ge {S : ℤ} (hS : 2 ≤ S) (q j : ℕ) (hq : q ≤ j + 1) :
    gluedBridge S q j < gluedBridge S q (j + 1) := by
  dsimp [gluedBridge]
  split_ifs with h1 h2
  · omega
  · have hle : gluedScale S j ≤ gluedScale S q := gluedScale_le_of_le hS (by omega)
    have hmul : gluedScale S j * S ≤ gluedScale S q * S :=
      mul_le_mul_of_nonneg_right hle (by omega)
    omega
  · omega
  · omega

/-- Family of `q + r` integer blocks: `q` scaled copies of `B₀` followed by `r` separated
singletons. -/
private def gluedIntBlocks (B₀ : Finset ℤ) (m₀ M₀ : ℤ) (q r : ℕ) :
    Fin (q + r) → Finset ℤ :=
  fun j ↦
    if j.1 < q then
      affineIntBlock B₀ m₀
        (gluedShift (M₀ - m₀ + 1) M₀ m₀ q j.1)
        (gluedScale (M₀ - m₀ + 1) j.1)
    else
      {gluedShift (M₀ - m₀ + 1) M₀ m₀ q j.1}

private lemma gluedIntBlocks_nonempty {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty) (m₀ M₀ : ℤ)
    (q r : ℕ) (j : Fin (q + r)) :
    (gluedIntBlocks B₀ m₀ M₀ q r j).Nonempty := by
  dsimp only [gluedIntBlocks]
  split_ifs
  · exact affineIntBlock_nonempty hB₀ _ _ _
  · exact Finset.singleton_nonempty _

private lemma gluedIntBlocks_min' {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty) (M₀ : ℤ)
    (hS : 2 ≤ M₀ - B₀.min' hB₀ + 1) (q r : ℕ) (j : Fin (q + r)) :
    (gluedIntBlocks B₀ (B₀.min' hB₀) M₀ q r j).min'
        (gluedIntBlocks_nonempty hB₀ (B₀.min' hB₀) M₀ q r j) =
      gluedShift (M₀ - B₀.min' hB₀ + 1) M₀ (B₀.min' hB₀) q j.1 := by
  dsimp only [gluedIntBlocks]
  split_ifs
  · exact affineIntBlock_min' hB₀ (gluedScale_pos hS j.1)
  · simp

private lemma gluedIntBlocks_max' {B₀ : Finset ℤ} (hB₀ : B₀.Nonempty)
    (hS : 2 ≤ B₀.max' hB₀ - B₀.min' hB₀ + 1) (q r : ℕ) (j : Fin (q + r)) :
    (gluedIntBlocks B₀ (B₀.min' hB₀) (B₀.max' hB₀) q r j).max'
        (gluedIntBlocks_nonempty hB₀ (B₀.min' hB₀) (B₀.max' hB₀) q r j) =
      gluedShift (B₀.max' hB₀ - B₀.min' hB₀ + 1) (B₀.max' hB₀) (B₀.min' hB₀) q j.1 +
        gluedSpan (B₀.max' hB₀ - B₀.min' hB₀ + 1) (B₀.max' hB₀) (B₀.min' hB₀) q j.1 := by
  dsimp only [gluedIntBlocks, gluedSpan]
  split_ifs
  · exact affineIntBlock_max' hB₀ (gluedScale_pos hS j.1)
  · simp

private lemma gluedIntBlocks_card (B₀ : Finset ℤ) (m₀ M₀ : ℤ)
    (hS : 2 ≤ M₀ - m₀ + 1) (q r : ℕ) (j : Fin (q + r)) :
    (gluedIntBlocks B₀ m₀ M₀ q r j).card = if j.1 < q then B₀.card else 1 := by
  dsimp only [gluedIntBlocks]
  split_ifs
  · exact affineIntBlock_card (gluedScale_pos hS j.1)
  · simp

private lemma base_min'_lt_max' {B₀ : Finset ℤ} (hB₀ne : B₀.Nonempty) (hB₀2 : 2 ≤ B₀.card) :
    B₀.min' hB₀ne < B₀.max' hB₀ne := by
  rw [← Finset.orderEmbOfFin_zero rfl hB₀ne.card_pos,
    ← Finset.orderEmbOfFin_last rfl hB₀ne.card_pos]
  exact (B₀.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

private lemma first_gap_congr {A B : Finset ℤ} (h : A = B) (c : ℤ)
    (hB : ∀ _ : 2 ≤ B.card,
      c ≤ B.orderEmbOfFin rfl ⟨1, by omega⟩ - B.orderEmbOfFin rfl ⟨0, by omega⟩) :
    ∀ _ : 2 ≤ A.card,
      c ≤ A.orderEmbOfFin rfl ⟨1, by omega⟩ - A.orderEmbOfFin rfl ⟨0, by omega⟩ := by
  subst h
  exact hB

private lemma last_gap_congr_le {A B : Finset ℤ} (h : A = B) (c : ℤ)
    (hB : ∀ _ : 2 ≤ B.card,
      B.orderEmbOfFin rfl ⟨B.card - 1, by omega⟩ -
        B.orderEmbOfFin rfl ⟨B.card - 2, by omega⟩ ≤ c) :
    ∀ _ : 2 ≤ A.card,
      A.orderEmbOfFin rfl ⟨A.card - 1, by omega⟩ -
        A.orderEmbOfFin rfl ⟨A.card - 2, by omega⟩ ≤ c := by
  subst h
  exact hB

private lemma isAddConvex_gluedIntBlocks_biUnion {B₀ : Finset ℤ}
    (hB₀conv : B₀.IsAddConvex) (hB₀ne : B₀.Nonempty) (hB₀2 : 2 ≤ B₀.card) (q r : ℕ) :
    (Finset.univ.biUnion (gluedIntBlocks B₀ (B₀.min' hB₀ne) (B₀.max' hB₀ne) q r)).IsAddConvex := by
  let m₀ := B₀.min' hB₀ne
  let M₀ := B₀.max' hB₀ne
  let S := M₀ - m₀ + 1
  have hlt : m₀ < M₀ := base_min'_lt_max' hB₀ne hB₀2
  have hS : 2 ≤ S := by omega
  have hmin : ∀ j, (gluedIntBlocks B₀ m₀ M₀ q r j).min'
        (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r j) =
      gluedShift S M₀ m₀ q j.1 :=
    gluedIntBlocks_min' hB₀ne M₀ hS q r
  have hmax : ∀ j, (gluedIntBlocks B₀ m₀ M₀ q r j).max'
        (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r j) =
      gluedShift S M₀ m₀ q j.1 + gluedSpan S M₀ m₀ q j.1 :=
    gluedIntBlocks_max' hB₀ne hS q r
  have hdiff_bridge : ∀ (j : ℕ) (hj : j + 1 < q + r),
      (gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, hj⟩).min'
          (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r _) -
        (gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).max'
          (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r _) =
        gluedBridge S q j := by
    intro j hj
    rw [hmin, hmax]
    dsimp [gluedShift]
    ring
  refine Finset.isAddConvex_biUnion_of_lt_gaps (gluedIntBlocks B₀ m₀ M₀ q r)
    ?_ (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r) ?_ ?_ ?_ ?_
  · intro j
    dsimp only [gluedIntBlocks]
    split_ifs
    · exact affineIntBlock_isAddConvex hB₀conv (gluedScale_pos hS j.1)
    · exact Finset.isAddConvex_singleton _
  · intro j hj
    rw [← sub_pos, hdiff_bridge j hj]
    exact gluedBridge_pos hS q j
  · intro j hj hcard2
    rw [hdiff_bridge j hj]
    have hjq : j < q := by
      by_contra hnot
      have hcard1 : (gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).card = 1 := by
        rw [gluedIntBlocks_card B₀ m₀ M₀ hS q r]
        simp [hnot]
      omega
    have hblock : gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩ =
        affineIntBlock B₀ m₀ (gluedShift S M₀ m₀ q j) (gluedScale S j) := by
      dsimp only [gluedIntBlocks]
      split_ifs
      rfl
    have hsub : (gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).orderEmbOfFin rfl
          ⟨(gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).card - 1, by omega⟩ -
        (gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).orderEmbOfFin rfl
          ⟨(gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).card - 2, by omega⟩ ≤
        gluedScale S j * (M₀ - m₀) :=
      last_gap_congr_le hblock (gluedScale S j * (M₀ - m₀))
        (fun h2 ↦ affineIntBlock_last_gap_le hB₀ne hB₀2 (gluedScale_pos hS j) h2) hcard2
    have hlt_bridge : gluedScale S j * (M₀ - m₀) < gluedBridge S q j := by
      dsimp only [gluedBridge]
      split_ifs
      exact mul_lt_mul_of_pos_left (by omega : M₀ - m₀ < S) (gluedScale_pos hS j)
    exact hsub.trans_lt hlt_bridge
  · intro j hj hcard2
    rw [hdiff_bridge j hj]
    have hj1q : j + 1 < q := by
      by_contra hnot
      have hcard1 : (gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, hj⟩).card = 1 := by
        rw [gluedIntBlocks_card B₀ m₀ M₀ hS q r]
        simp [hnot]
      omega
    have hjq : j < q := by omega
    have hblock : gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, hj⟩ =
        affineIntBlock B₀ m₀ (gluedShift S M₀ m₀ q (j + 1)) (gluedScale S (j + 1)) := by
      dsimp only [gluedIntBlocks]
      split_ifs
      rfl
    have hsub : gluedScale S (j + 1) ≤
        (gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, hj⟩).orderEmbOfFin rfl ⟨1, by omega⟩ -
          (gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, hj⟩).orderEmbOfFin rfl ⟨0, by omega⟩ :=
      first_gap_congr hblock (gluedScale S (j + 1))
        (fun h2 ↦ affineIntBlock_first_gap_ge hB₀ne hB₀2 (gluedScale_pos hS (j + 1)) h2) hcard2
    have hlt_bridge : gluedBridge S q j < gluedScale S (j + 1) := by
      dsimp only [gluedBridge]
      split_ifs
      exact gluedScale_mul_S_lt_succ hS j
    exact hlt_bridge.trans_le hsub
  · intro j hj hcard1
    rw [hdiff_bridge j (by omega), hdiff_bridge (j + 1) hj]
    have hge : q ≤ j + 1 := by
      by_contra hlt_q
      push Not at hlt_q
      have hcard2t : (gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, by omega⟩).card = B₀.card := by
        rw [gluedIntBlocks_card B₀ m₀ M₀ hS q r]
        simp [hlt_q]
      omega
    exact gluedBridge_lt_succ_of_ge hS q j hge

private lemma card_gluedIntBlocks_biUnion {B₀ : Finset ℤ}
    (hB₀ne : B₀.Nonempty) (hB₀2 : 2 ≤ B₀.card) (q r : ℕ) :
    (Finset.univ.biUnion (gluedIntBlocks B₀ (B₀.min' hB₀ne) (B₀.max' hB₀ne) q r)).card =
      q * B₀.card + r := by
  let m₀ := B₀.min' hB₀ne
  let M₀ := B₀.max' hB₀ne
  let S := M₀ - m₀ + 1
  have hlt : m₀ < M₀ := base_min'_lt_max' hB₀ne hB₀2
  have hS : 2 ≤ S := by omega
  have hstep : ∀ (j : ℕ) (hj : j + 1 < q + r),
      (gluedIntBlocks B₀ m₀ M₀ q r ⟨j, by omega⟩).max'
          (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r _) <
        (gluedIntBlocks B₀ m₀ M₀ q r ⟨j + 1, hj⟩).min'
          (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r _) := by
    intro j hj
    rw [gluedIntBlocks_max' hB₀ne hS q r, gluedIntBlocks_min' hB₀ne M₀ hS q r]
    have hpos : 0 < gluedBridge (B₀.max' hB₀ne - B₀.min' hB₀ne + 1) q j :=
      gluedBridge_pos hS q j
    dsimp only [gluedShift, m₀, M₀, S]
    omega
  have hmono : ∀ (a b : ℕ) (ha : a < q + r) (hb : b < q + r), a < b →
      (gluedIntBlocks B₀ m₀ M₀ q r ⟨a, ha⟩).max'
          (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r _) <
        (gluedIntBlocks B₀ m₀ M₀ q r ⟨b, hb⟩).min'
          (gluedIntBlocks_nonempty hB₀ne m₀ M₀ q r _) := by
    intro a b
    induction b with
    | zero => intro _ _ hab; omega
    | succ b ih =>
      intro ha hb hab
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt_ab
      · exact hstep a hb
      · exact ((ih ha (by omega) hlt_ab).trans_le
          (Finset.min'_le _ _ (Finset.max'_mem _ _))).trans (hstep b hb)
  have hdisj : Pairwise fun i j ↦
      Disjoint (gluedIntBlocks B₀ m₀ M₀ q r i) (gluedIntBlocks B₀ m₀ M₀ q r j) := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt_ij | heq | hgt_ij
    · exact Finset.disjoint_left.mpr fun x hxi hxj ↦
        (Finset.le_max' _ x hxi).not_gt
          ((hmono i.1 j.1 i.2 j.2 hlt_ij).trans_le (Finset.min'_le _ x hxj))
    · exact absurd (Fin.ext heq) hij
    · exact Finset.disjoint_left.mpr fun x hxi hxj ↦
        (Finset.le_max' _ x hxj).not_gt
          ((hmono j.1 i.1 j.2 i.2 hgt_ij).trans_le (Finset.min'_le _ x hxi))
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij), Fin.sum_univ_add]
  have hsum1 : ∑ i : Fin q, (gluedIntBlocks B₀ m₀ M₀ q r (Fin.castAdd r i)).card =
      q * B₀.card := by
    have hterm : ∀ i : Fin q,
        (gluedIntBlocks B₀ m₀ M₀ q r (Fin.castAdd r i)).card = B₀.card := by
      intro i
      rw [gluedIntBlocks_card B₀ m₀ M₀ hS q r]
      simp [i.2]
    simp [hterm]
  have hsum2 : ∑ i : Fin r, (gluedIntBlocks B₀ m₀ M₀ q r (Fin.natAdd q i)).card = r := by
    have hterm : ∀ i : Fin r,
        (gluedIntBlocks B₀ m₀ M₀ q r (Fin.natAdd q i)).card = 1 := by
      intro i
      rw [gluedIntBlocks_card B₀ m₀ M₀ hS q r]
      simp
    simp [hterm]
  rw [hsum1, hsum2]

private lemma le_addDiffCount_gluedIntBlocks_biUnion {t q r : ℕ} (ht : 1 ≤ t)
    (hB₀ : (intConstructionSet t).Nonempty) {j : ℕ} (hj : j < q) :
    let B₀ := intConstructionSet t
    let m₀ := B₀.min' hB₀
    let M₀ := B₀.max' hB₀
    let S := M₀ - m₀ + 1
    let d := gluedScale S j * (3 * (t : ℤ) ^ 2 - (t : ℤ))
    t ≤ Finset.addDiffCount
      (Finset.univ.biUnion (gluedIntBlocks B₀ m₀ M₀ q r))
      (Finset.univ.biUnion (gluedIntBlocks B₀ m₀ M₀ q r)) d := by
  intro B₀ m₀ M₀ S d
  have hB₀2 : 2 ≤ B₀.card := by
    dsimp only [B₀]
    rw [card_intConstructionSet ht]
    omega
  have hlt : m₀ < M₀ := base_min'_lt_max' hB₀ hB₀2
  have hS : 2 ≤ S := by omega
  have hscale_pos : 0 < gluedScale S j := gluedScale_pos hS j
  rw [Finset.addDiffCount_def]
  let U := Finset.univ.biUnion (gluedIntBlocks B₀ m₀ M₀ q r)
  let f : ℕ → ℤ × ℤ := fun i ↦
    (gluedShift S M₀ m₀ q j + gluedScale S j * (intConstructionSeq t (t + 1 + i) - m₀),
      gluedShift S M₀ m₀ q j + gluedScale S j * (intConstructionSeq t (1 + 2 * i) - m₀))
  have hinj : Set.InjOn f (Finset.range t : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hij
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have h2 : gluedShift S M₀ m₀ q j +
          gluedScale S j * (intConstructionSeq t (1 + 2 * i₁) - m₀) =
        gluedShift S M₀ m₀ q j +
          gluedScale S j * (intConstructionSeq t (1 + 2 * i₂) - m₀) :=
      (Prod.mk.inj hij).2
    have hseq : intConstructionSeq t (1 + 2 * i₁) = intConstructionSeq t (1 + 2 * i₂) := by
      have hmul : gluedScale S j * (intConstructionSeq t (1 + 2 * i₁) - m₀) =
          gluedScale S j * (intConstructionSeq t (1 + 2 * i₂) - m₀) := by
        omega
      have hsub := mul_left_cancel₀ hscale_pos.ne' hmul
      omega
    have heq := (strictMonoOn_intConstructionSeq ht).injOn
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hseq
    omega
  have hmaps : Set.MapsTo f (Finset.range t : Set ℕ)
      (((U ×ˢ U).filter fun p ↦ p.1 + -p.2 = d) : Set (ℤ × ℤ)) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range] at hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    have hmem_block : ∀ x ∈ B₀,
        gluedShift S M₀ m₀ q j + gluedScale S j * (x - m₀) ∈ U := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [gluedIntBlocks]
      split_ifs
      exact Finset.mem_image_of_mem _ hx
    have hx1 : intConstructionSeq t (t + 1 + i) ∈ B₀ :=
      mem_intConstructionSet_iff.mpr ⟨t + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hx2 : intConstructionSeq t (1 + 2 * i) ∈ B₀ :=
      mem_intConstructionSet_iff.mpr ⟨1 + 2 * i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    refine ⟨⟨hmem_block _ hx1, hmem_block _ hx2⟩, ?_⟩
    dsimp [f, d]
    rw [intConstructionSeq_add_eq (by omega)]
    ring
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

private lemma isAddConvex_image_intCast {U : Finset ℤ} (hU : U.IsAddConvex) :
    (U.image (Int.cast : ℤ → ℝ)).IsAddConvex := by
  let f : Fin U.card → ℝ := fun i ↦ ((U.orderEmbOfFin rfl i : ℤ) : ℝ)
  have hf : StrictMono f := fun i j hij ↦
    Int.cast_lt.mpr ((U.orderEmbOfFin rfl).strictMono hij)
  have himg : U.image (Int.cast : ℤ → ℝ) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ Finset.univ.map (U.orderEmbOfFin rfl).toEmbedding := by
        rw [Finset.map_orderEmbOfFin_univ]
        exact ha
      rcases Finset.mem_map.mp ha' with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, Finset.orderEmbOfFin_mem U rfl i, rfl⟩
  rw [himg, Finset.isAddConvex_image_univ_iff hf]
  intro i hi
  have hstep := hU i hi
  dsimp [f]
  exact_mod_cast hstep

private lemma addDiffCount_image_intCast (U : Finset ℤ) (d : ℤ) :
    Finset.addDiffCount (U.image (Int.cast : ℤ → ℝ)) (U.image (Int.cast : ℤ → ℝ)) (d : ℝ) =
      Finset.addDiffCount U U d := by
  symm
  rw [Finset.addDiffCount_def, Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, ?_⟩
    dsimp at hp ⊢
    exact_mod_cast hp.2
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with ha hb
    exact Prod.ext (Int.cast_injective ha) (Int.cast_injective hb)
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_image] at hp
    rcases hp.1.1 with ⟨a, ha, rfl⟩
    rcases hp.1.2 with ⟨b, hb, rfl⟩
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, rfl⟩
    dsimp at hp ⊢
    exact_mod_cast hp.2

private lemma mem_nonzero_rich_diffs {A : Finset ℝ} {t : ℕ} (ht : 1 ≤ t) {x : ℝ}
    (hx0 : x ≠ 0) (hcnt : t ≤ Finset.addDiffCount A A x) :
    x ∈ ((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d := by
  rcases Finset.addDiffCount_pos_iff.mp (lt_of_lt_of_le ht hcnt) with ⟨a, ha, b, hb, hab⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hx0, hab ▸ Finset.sub_mem_sub ha hb⟩, hcnt⟩

private lemma exists_glued_nonzero_rich_diffs {t n : ℕ} (ht : 1 ≤ t) :
    ∃ A : Finset ℝ, A.IsAddConvex ∧ A.card = n ∧
      2 * (n / (2 * t)) ≤
        (((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d).card := by
  set q := n / (2 * t)
  set r := n % (2 * t)
  have hqr : q * (2 * t) + r = n := Nat.div_add_mod' n (2 * t)
  have hB₀ : (intConstructionSet t).Nonempty := by
    rw [← Finset.card_pos, card_intConstructionSet ht]
    omega
  set B₀ := intConstructionSet t
  set m₀ := B₀.min' hB₀
  set M₀ := B₀.max' hB₀
  set S := M₀ - m₀ + 1
  have hB₀card : B₀.card = 2 * t := card_intConstructionSet ht
  have hB₀2 : 2 ≤ B₀.card := by omega
  have hlt : m₀ < M₀ := base_min'_lt_max' hB₀ hB₀2
  have hS : 2 ≤ S := by omega
  set U := Finset.univ.biUnion (gluedIntBlocks B₀ m₀ M₀ q r)
  let A : Finset ℝ := U.image (Int.cast : ℤ → ℝ)
  have hAconv : A.IsAddConvex :=
    isAddConvex_image_intCast (isAddConvex_gluedIntBlocks_biUnion
      (isAddConvex_intConstructionSet ht) hB₀ hB₀2 q r)
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective U Int.cast_injective,
      card_gluedIntBlocks_biUnion hB₀ hB₀2 q r, hB₀card, hqr]
  let dZ : ℕ → ℤ := fun j ↦ gluedScale S j * (3 * (t : ℤ) ^ 2 - (t : ℤ))
  have hquad_pos : 0 < 3 * (t : ℤ) ^ 2 - (t : ℤ) := by
    have htZ : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    nlinarith
  have hdZ_pos : ∀ j : ℕ, 0 < dZ j := fun j ↦ mul_pos (gluedScale_pos hS j) hquad_pos
  have hdZ_mono : StrictMono dZ := by
    intro i j hij
    dsimp [dZ]
    have hlt_scale : gluedScale S i < gluedScale S j := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + 1 + k := ⟨j - i - 1, by omega⟩
      exact (gluedScale_lt_succ hS i).trans_le (gluedScale_le_of_le hS (by omega))
    exact mul_lt_mul_of_pos_right hlt_scale hquad_pos
  let posDiff : ℕ → ℝ := fun j ↦ (dZ j : ℝ)
  let negDiff : ℕ → ℝ := fun j ↦ -(dZ j : ℝ)
  have hpos_inj : Function.Injective posDiff :=
    Int.cast_injective.comp hdZ_mono.injective
  have hneg_inj : Function.Injective negDiff :=
    neg_injective.comp hpos_inj
  let P₁ := (Finset.range q).image posDiff
  let P₂ := (Finset.range q).image negDiff
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hxj⟩
    have h1 : (0 : ℝ) < posDiff i := Int.cast_pos.mpr (hdZ_pos i)
    have h2 : negDiff j < (0 : ℝ) := neg_lt_zero.mpr (Int.cast_pos.mpr (hdZ_pos j))
    linarith
  let D₀ := ((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d
  have hP₁_sub : P₁ ⊆ D₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hcountU := le_addDiffCount_gluedIntBlocks_biUnion (r := r) ht hB₀ (Finset.mem_range.mp hj)
    have hcountA : t ≤ Finset.addDiffCount A A (posDiff j) := by
      dsimp [posDiff, dZ]
      rwa [addDiffCount_image_intCast]
    exact mem_nonzero_rich_diffs ht (Int.cast_pos.mpr (hdZ_pos j)).ne' hcountA
  have hP₂_sub : P₂ ⊆ D₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hcountU := le_addDiffCount_gluedIntBlocks_biUnion (r := r) ht hB₀ (Finset.mem_range.mp hj)
    have hcountA : t ≤ Finset.addDiffCount A A (negDiff j) := by
      dsimp [negDiff]
      rw [Finset.addDiffCount_neg]
      dsimp [dZ]
      rwa [addDiffCount_image_intCast]
    exact mem_nonzero_rich_diffs ht (neg_lt_zero.mpr (Int.cast_pos.mpr (hdZ_pos j))).ne hcountA
  have hcard_le : 2 * q ≤ D₀.card := by
    calc
      2 * q = P₁.card + P₂.card := by
        rw [Finset.card_image_of_injective _ hpos_inj,
          Finset.card_image_of_injective _ hneg_inj, Finset.card_range]
        ring
      _ = (P₁ ∪ P₂).card := (Finset.card_union_of_disjoint hP_disj).symm
      _ ≤ D₀.card := Finset.card_le_card (Finset.union_subset hP₁_sub hP₂_sub)
  exact ⟨A, hAconv, hAcard, hcard_le⟩

/-- For all natural numbers `t ≥ 1` and `n ≥ t`, there exists an additively convex finite set
`A ⊆ ℝ` of size `n` such that the number of differences `d ∈ A - A` occurring at least `t`
times strictly exceeds `n / (2 * t)`. -/
theorem exists_isAddConvex_card_rich_diffs_ge
    {t n : ℕ} (ht : 1 ≤ t) (hn : t ≤ n) :
    ∃ A : Finset ℝ, A.IsAddConvex ∧ A.card = n ∧
      (n : ℝ) / (2 * (t : ℝ)) <
        (((A - A).filter fun d ↦ t ≤ Finset.addDiffCount A A d).card : ℝ) := by
  obtain ⟨A, hAconv, hAcard, hD₀⟩ := exists_glued_nonzero_rich_diffs (n := n) ht
  set q := n / (2 * t)
  set D₀ := ((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d
  set D := (A - A).filter fun d ↦ t ≤ Finset.addDiffCount A A d
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a₀, ha₀⟩
  have h0_mem : (0 : ℝ) ∈ D := by
    refine Finset.mem_filter.mpr ⟨sub_self a₀ ▸ Finset.sub_mem_sub ha₀ ha₀, ?_⟩
    rw [Finset.addDiffCount_self_zero, hAcard]
    exact hn
  have h0_not_mem : (0 : ℝ) ∉ D₀ := fun h ↦
    Finset.notMem_erase 0 (A - A) (Finset.mem_filter.mp h).1
  have hsub : insert (0 : ℝ) D₀ ⊆ D := by
    refine Finset.insert_subset_iff.mpr ⟨h0_mem, fun d hd ↦ ?_⟩
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨Finset.mem_of_mem_erase hd.1, hd.2⟩
  have hD_card : 2 * q + 1 ≤ D.card := by
    calc
      2 * q + 1 ≤ D₀.card + 1 := Nat.add_le_add_right hD₀ 1
      _ = (insert (0 : ℝ) D₀).card := (Finset.card_insert_of_notMem h0_not_mem).symm
      _ ≤ D.card := Finset.card_le_card hsub
  have hn_lt : n < (2 * q + 1) * (2 * t) := by
    have h1 : n < (2 * t) * (q + 1) := Nat.lt_mul_div_succ n (by omega)
    have h2 : (q + 1) * (2 * t) ≤ (2 * q + 1) * (2 * t) :=
      Nat.mul_le_mul_right (2 * t) (by omega)
    linarith
  have hn_lt_real : (n : ℝ) < (D.card : ℝ) * (2 * (t : ℝ)) := by
    have h1 : (n : ℝ) < ((2 * q + 1 : ℕ) : ℝ) * (2 * (t : ℝ)) := by exact_mod_cast hn_lt
    have h2 : ((2 * q + 1 : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_card
    exact h1.trans_le (mul_le_mul_of_nonneg_right h2 (by positivity))
  exact ⟨A, hAconv, hAcard, (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ))).mpr hn_lt_real⟩

/-- For all natural numbers `t ≥ 1` and `n ≥ 2 * t`, there exists an additively convex finite set
`A ⊆ ℝ` of size `n` such that the number of nonzero differences `d ∈ (A - A).erase 0`
occurring at least `t` times is at least `n / (2 * t)` and strictly exceeds `n / (3 * t)`. -/
theorem exists_isAddConvex_card_nonzero_rich_diffs_ge
    {t n : ℕ} (ht : 1 ≤ t) (hn : 2 * t ≤ n) :
    ∃ A : Finset ℝ, A.IsAddConvex ∧ A.card = n ∧
      n / (2 * t) ≤
        (((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d).card ∧
      (n : ℝ) / (3 * (t : ℝ)) <
        ((((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d).card : ℝ) := by
  obtain ⟨A, hAconv, hAcard, hD₀⟩ := exists_glued_nonzero_rich_diffs (n := n) ht
  set q := n / (2 * t)
  have hq_pos : 1 ≤ q := Nat.div_pos hn (by omega)
  set D₀ := ((A - A).erase 0).filter fun d ↦ t ≤ Finset.addDiffCount A A d
  have hdiv_le : q ≤ D₀.card := le_trans (by omega : q ≤ 2 * q) hD₀
  have hn_lt : n < (2 * q) * (3 * t) := by
    have h1 : n < (2 * t) * (q + 1) := Nat.lt_mul_div_succ n (by omega)
    have h2 : (q + 1) * (2 * t) ≤ (2 * q) * (2 * t) :=
      Nat.mul_le_mul_right (2 * t) (by omega)
    have h3 : (2 * q) * (2 * t) < (2 * q) * (3 * t) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith
  have hn_lt_real : (n : ℝ) < (D₀.card : ℝ) * (3 * (t : ℝ)) := by
    have h1 : (n : ℝ) < ((2 * q : ℕ) : ℝ) * (3 * (t : ℝ)) := by exact_mod_cast hn_lt
    have h2 : ((2 * q : ℕ) : ℝ) ≤ (D₀.card : ℝ) := by exact_mod_cast hD₀
    exact h1.trans_le (mul_le_mul_of_nonneg_right h2 (by positivity))
  exact ⟨A, hAconv, hAcard, hdiv_le,
    (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (t : ℝ))).mpr hn_lt_real⟩

end GluingLowerBound

/-! ### 3. Joint Optimality of the Construction and Upper Bound -/

section Optimality

/-- Joint optimality of the rich-difference construction and representation upper bound: for every
`m ≥ 1`, every additively convex set `A ⊆ ℝ` of size `2 * m` has at most `m` representations for
any nonzero difference `d ≠ 0`, and there exist an additively convex set `A ⊆ ℝ` of size `2 * m`
and a nonzero difference `d ∈ A - A` having exactly `m` representations. -/
theorem optimal_rich_difference_representation {m : ℕ} (hm : 1 ≤ m) :
    (∀ (A : Finset ℝ), A.IsAddConvex → A.card = 2 * m → ∀ d : ℝ, d ≠ 0 →
      Finset.addDiffCount A A d ≤ m) ∧
    (∃ (A : Finset ℝ) (d : ℝ),
      A.IsAddConvex ∧ A.card = 2 * m ∧ d ∈ A - A ∧ d ≠ 0 ∧
        Finset.addDiffCount A A d = m) := by
  have hupper : ∀ (A : Finset ℝ), A.IsAddConvex → A.card = 2 * m → ∀ d : ℝ, d ≠ 0 →
      Finset.addDiffCount A A d ≤ m := by
    intro A hA hcard d hd
    have hle := addDiffCount_real_le_card_div_two_of_ne_zero hA hd
    rw [hcard] at hle
    omega
  refine ⟨hupper, ?_⟩
  obtain ⟨A, d, hA, hcard, hdmem, hdne, hge⟩ :=
    exists_isAddConvex_card_two_mul_and_addDiffCount_ge hm
  exact ⟨A, d, hA, hcard, hdmem, hdne, le_antisymm (hupper A hA hcard d hdne) hge⟩

end Optimality

end Papers.arxiv_2208_03258

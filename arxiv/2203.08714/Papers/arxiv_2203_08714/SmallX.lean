module

public import PaperLib.RepresentationTheory.Weingarten.CatalanLeading
public import PaperLib.RepresentationTheory.Weingarten.CharacterFormula
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_08714.PartitionTree

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import TauCeti.Combinatorics.Enumerative.Catalan

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Small-$x$ Asymptotics of the Formanek--Weingarten Function and Dictionary Incompatibility

This module formalizes the Section 1 rational-positivity bridges on $(0, \frac{1}{d - 1})$ and all
Section 2 ("Small $x$") theorems of Maciej Dołęga and Jonathan Novak, *Procesi's Conjecture on the
Formanek-Weingarten Function is False* (`main.tex`,
`arXiv:2203.08714`):

1. **Interval $(0, \frac{1}{d - 1})$ rational formula and positive rational outputs**: analytic
   character--hook--content formula on `Set.Ioo 0 (1 / (d - 1))`, exact rational evaluation
   `Nat.Partition.monotoneWalkRatEval` on `(0, 1 / (d - 1))`, and positive rational values at the
   Formanek scale `x = 1 / d`.
2. **Genus expansion, length dominance, and dictionary incompatibility**: existential parity
   reparameterization $r = d - \ell(\alpha) + 2k$, characterization of $M_\beta(x) / M_\alpha(x)
   \to 0$ via $\ell(\beta) < \ell(\alpha)$, right-hand strict domination $M_\alpha(x) < M_\beta(x)$
   near $0^+$, explicit $d = 6$ length-inversion witness `([1, 5], [2, 2, 2])`, and sharpness of
   $d = 6$ as the minimal degree where `ProcesiGT α β` can reverse part counts.
3. **Catalan leading product and equal-length divergence on `((1, 3^n), (2^n, n + 1))`**:
   `alphaThreeFamily`, `betaTwoFamily`, `catalanPartProd`, bridge
   `monotoneWalkGenusCount_zero_eq_catalanPartProd`, `ascParts`-indexed Catalan product and
   product-of-ratios limit, asymptotic equivalence $\mathrm{Cat}_n / 2^n \sim \frac{1}{\sqrt{\pi}
   n^{3/2}} 2^n$ for the `limUnder` sequence of actual small-$x$ function ratios, the "law of small
   numbers" ($1 \le n \le 4$), and reversal for all $n \ge 5$.

## Main declarations

- `Papers.arxiv_2203_08714.monotoneWalkSeries_eq_sum_spechtCharValue_of_mem_Ioo`,
  `Papers.arxiv_2203_08714.exists_pos_rat_monotoneWalkSeries_eq_of_mem_Ioo`,
  `Papers.arxiv_2203_08714.exists_pos_rat_monotoneWalkSeries_inv_natCast`.
- `Papers.arxiv_2203_08714.exists_eq_sub_card_parts_add_two_mul_of_monotoneWalkCount_ne_zero`,
  `Papers.arxiv_2203_08714.tendsto_monotoneWalkSeries_div_eq_zero_iff`,
  `Papers.arxiv_2203_08714.eventually_monotoneWalkSeries_lt_of_card_parts_lt`,
  `Papers.arxiv_2203_08714.small_x_reversal_of_procesiGT_of_card_parts_lt`,
  `Papers.arxiv_2203_08714.isLeast_six_exists_procesiGT_and_card_parts_lt`.
- `Papers.arxiv_2203_08714.alphaThreeFamily`, `Papers.arxiv_2203_08714.betaTwoFamily`,
  `Papers.arxiv_2203_08714.catalanPartProd`,
  `Papers.arxiv_2203_08714.isEquivalent_limUnder_series_div_betaTwoFamily_alphaThreeFamily`,
  `Papers.arxiv_2203_08714.tendsto_limUnder_series_div_betaTwoFamily_alphaThreeFamily_atTop`,
  `Papers.arxiv_2203_08714.eventually_series_betaTwoFamily_lt_alphaThreeFamily_of_le_four`,
  `Papers.arxiv_2203_08714.small_x_reversal_alphaThreeFamily_betaTwoFamily`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 1, eqs. (1.1)--(1.2) (, lines 162--184):
  `monotoneWalkSeries_eq_sum_spechtCharValue_of_mem_Ioo`, `monotoneWalkRatEval_pos_of_mem_Ioo`,
  `exists_pos_rat_monotoneWalkSeries_eq_of_mem_Ioo`,
  `exists_pos_rat_monotoneWalkSeries_inv_natCast`.
- Section 2, eqs. (2.1)--(2.2) and dictionary length incompatibility (lines 233--256):
  `exists_eq_sub_card_parts_add_two_mul_of_monotoneWalkCount_ne_zero`,
  `monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries_of_mem_Ioo`,
  `tendsto_monotoneWalkSeries_div_eq_zero_iff`,
  `eventually_monotoneWalkSeries_lt_of_card_parts_lt`,
  `small_x_reversal_of_procesiGT_of_card_parts_lt`, `procesiGT_part6One5_part6Two3`,
  `tendsto_monotoneWalkSeries_div_part6One5_part6Two3`,
  `eventually_monotoneWalkSeries_part6One5_lt_part6Two3`,
  `card_parts_ge_of_procesiGT_of_le_five`, `exists_procesiGT_and_card_parts_lt_iff`,
  `isLeast_six_exists_procesiGT_and_card_parts_lt`.
- Section 2, eqs. (2.3)--(2.6) (, lines 258--297):
  `alphaThreeFamily`, `betaTwoFamily`, `catalanPartProd`, `isEquivalent_catalan_div_two_pow`,
  `isEquivalent_catalanPartProd_ratio`, `tendsto_catalan_div_two_pow_atTop`,
  `tendsto_catalanPartProd_ratio_atTop`, `monotoneWalkGenusCount_zero_eq_catalanPartProd`,
  `monotoneWalkGenusCount_zero_eq_prod_ascParts`,
  `tendsto_monotoneWalkSeries_div_eq_catalanPartProd_div`,
  `tendsto_monotoneWalkSeries_div_eq_prod_ascParts`,
  `eventually_monotoneWalkSeries_lt_of_card_eq_of_catalanPartProd_lt`,
  `tendsto_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily`,
  `limUnder_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily`,
  `isEquivalent_limUnder_series_div_betaTwoFamily_alphaThreeFamily`,
  `tendsto_limUnder_series_div_betaTwoFamily_alphaThreeFamily_atTop`,
  `eventually_series_betaTwoFamily_lt_alphaThreeFamily_of_le_four`,
  `eventually_series_alphaThreeFamily_lt_betaTwoFamily_of_five_le`,
  `one_lt_catalan_div_two_pow_iff`, `small_x_reversal_alphaThreeFamily_betaTwoFamily`.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics
open scoped BigOperators Topology Asymptotics

namespace Papers.arxiv_2203_08714

/-! ### 1. Interval `(0, 1 / (d - 1))` rational formula and positive rational outputs -/

private lemma abs_mul_sub_one_lt_one_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) : |x| * ((d : ℝ) - 1) < 1 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  rw [abs_of_pos hx.1]; exact (lt_div_iff₀ hd1).mp hx.2

/-- Analytic Matsumoto--Novak character--hook--content expansion on `(0, 1 / (d - 1))` (`2 ≤ d`). -/
theorem monotoneWalkSeries_eq_sum_spechtCharValue_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d)
    (α : d.Partition) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) :
    α.monotoneWalkSeries x = ∑ lam : d.Partition, (TauCeti.spechtCharValue lam α : ℝ) /
      ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
        (((YoungDiagram.ofPartition lam).hookLength c : ℝ) *
          (1 - (YoungDiagram.cellContent c : ℝ) * x)) :=
  α.monotoneWalkSeries_eq_sum_spechtCharValue (abs_mul_sub_one_lt_one_of_mem_Ioo hd hx)

/-- For `2 ≤ d` and `q : ℚ` with `(q : ℝ) ∈ (0, 1 / (d - 1))`, `α.monotoneWalkRatEval q` is
strictly positive and casts to `α.monotoneWalkSeries (q : ℝ)`. -/
theorem monotoneWalkRatEval_pos_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d) (α : d.Partition) {q : ℚ}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) :
    0 < α.monotoneWalkRatEval q ∧ ((α.monotoneWalkRatEval q : ℚ) : ℝ) = α.monotoneWalkSeries q := by
  have habs := abs_mul_sub_one_lt_one_of_mem_Ioo hd hq
  have hq0 : 0 < q := (Rat.cast_pos (K := ℝ)).mp hq.1
  refine ⟨α.monotoneWalkRatEval_pos hq0 (by rwa [abs_of_pos hq.1] at habs),
    α.cast_monotoneWalkRatEval_eq_monotoneWalkSeries habs⟩

/-- Every rational argument `q : ℚ` in `(0, 1 / (d - 1))` (`2 ≤ d`) produces a strictly positive
rational output for `α.monotoneWalkSeries`. -/
theorem exists_pos_rat_monotoneWalkSeries_eq_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d) (α : d.Partition)
    {q : ℚ} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∃ r : ℚ, 0 < r ∧ α.monotoneWalkSeries (q : ℝ) = (r : ℝ) :=
  ⟨α.monotoneWalkRatEval q, (monotoneWalkRatEval_pos_of_mem_Ioo hd α hq).1,
    (monotoneWalkRatEval_pos_of_mem_Ioo hd α hq).2.symm⟩

/-- At the Formanek scale `x = 1 / d` (`1 ≤ d`), `α.monotoneWalkSeries (1 / (d : ℝ))` is the cast
of the strictly positive rational number `α.monotoneWalkRatEval (1 / (d : ℚ))`. -/
theorem exists_pos_rat_monotoneWalkSeries_inv_natCast {d : ℕ} (hd : 1 ≤ d) (α : d.Partition) :
    ∃ r : ℚ, 0 < r ∧ α.monotoneWalkSeries (1 / (d : ℝ)) = (r : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hq0 : (0 : ℚ) < 1 / (d : ℚ) := div_pos one_pos (Nat.cast_pos.mpr hd)
  have hcast : ((1 / (d : ℚ) : ℚ) : ℝ) = 1 / (d : ℝ) := by simp
  have hq_lt : ((1 / (d : ℚ) : ℚ) : ℝ) * ((d : ℝ) - 1) < 1 := by
    rw [hcast, one_div_mul_eq_div]
    exact (div_lt_one hd_pos).mpr (by linarith)
  obtain ⟨r, hr_pos, hr_eq⟩ := α.exists_pos_rat_monotoneWalkSeries_eq hq0 hq_lt
  exact ⟨r, hr_pos, hcast ▸ hr_eq⟩

/-! ### 2. Genus expansion, small-$x$ length dominance, and dictionary incompatibility -/

/-- Any walk length `r` with `α.monotoneWalkCount r ≠ 0` has the genus form
`r = d - α.parts.card + 2 * k` for some `k : ℕ`. -/
theorem exists_eq_sub_card_parts_add_two_mul_of_monotoneWalkCount_ne_zero {d r : ℕ}
    {α : d.Partition} (h : α.monotoneWalkCount r ≠ 0) :
    ∃ k : ℕ, r = d - α.parts.card + 2 * k := by
  obtain ⟨hle, hmod⟩ := Nat.Partition.le_and_sub_mod_two_eq_zero_of_monotoneWalkCount_ne_zero h
  exact ⟨(r - (d - α.parts.card)) / 2, by omega⟩

/-- Genus power-times-even-series factorization of `α.monotoneWalkSeries` on `(0, 1 / (d - 1))`. -/
theorem monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries_of_mem_Ioo {d : ℕ} (hd : 2 ≤ d)
    (α : d.Partition) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / ((d : ℝ) - 1))) :
    α.monotoneWalkSeries x = x ^ (d - α.parts.card) * α.monotoneWalkGenusSeries x :=
  α.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries (abs_mul_sub_one_lt_one_of_mem_Ioo hd hx)

private lemma nhdsWithin_compl_zero_neBot : Filter.NeBot (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) :=
  (nhdsGT_neBot (0 : ℝ)).mono
    (nhdsWithin_mono 0 fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))

/-- Exact length criterion for small-$x$ vanishing: $M_\beta(x) / M_\alpha(x) \to 0$ as $x \to 0$
(`x ≠ 0`) if and only if `β.parts.card < α.parts.card`. -/
theorem tendsto_monotoneWalkSeries_div_eq_zero_iff {d : ℕ} {α β : d.Partition} :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) ↔
      β.parts.card < α.parts.card := by
  refine ⟨fun hlim ↦ ?_, Nat.Partition.tendsto_monotoneWalkSeries_div_eq_zero⟩
  have _ : Filter.NeBot (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := nhdsWithin_compl_zero_neBot
  rcases lt_trichotomy β.parts.card α.parts.card with hlt | heq | hgt
  · exact hlt
  · have hcat := Nat.Partition.tendsto_monotoneWalkSeries_div_eq_div heq.symm
    have hpos : (0 : ℝ) < ((β.parts.map fun p ↦ catalan (p - 1)).prod : ℝ) /
        ((α.parts.map fun p ↦ catalan (p - 1)).prod : ℝ) := by
      rw [← β.monotoneWalkGenusCount_zero, ← α.monotoneWalkGenusCount_zero]
      exact div_pos (Nat.cast_pos.mpr β.monotoneWalkGenusCount_zero_pos)
        (Nat.cast_pos.mpr α.monotoneWalkGenusCount_zero_pos)
    exact absurd (tendsto_nhds_unique hlim hcat) hpos.ne
  · have hrev := Nat.Partition.tendsto_monotoneWalkSeries_div_eq_zero hgt
    have hdom : ∀ᶠ x : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, x ≠ 0 ∧ |x| * ((d : ℝ) - 1) < 1 := by
      have ho : {x : ℝ | |x| * ((d : ℝ) - 1) < 1} ∈ nhds (0 : ℝ) :=
        (isOpen_Iio.preimage (continuous_abs.mul continuous_const)).mem_nhds (by simp)
      exact eventually_nhdsWithin_iff.mpr
        (Filter.mem_of_superset ho fun _ hx hx0 ↦ ⟨Set.mem_compl_singleton_iff.mp hx0, hx⟩)
    have hmul : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (0 * 0)) := by
      refine (hlim.mul hrev).congr' ?_
      filter_upwards [hdom] with x ⟨hx0, hx⟩
      have hα := α.monotoneWalkSeries_ne_zero hx0 hx
      have hβ := β.monotoneWalkSeries_ne_zero hx0 hx
      field_simp
    simpa using tendsto_nhds_unique tendsto_const_nhds hmul

private lemma eventually_pos_and_mem_domain_Ioi (d : ℕ) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x ∧ x * ((d : ℝ) - 1) < 1 := by
  have hdom : {x : ℝ | |x| * ((d : ℝ) - 1) < 1} ∈ nhds (0 : ℝ) :=
    (isOpen_Iio.preimage (continuous_abs.mul continuous_const)).mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, tendsto_nhdsWithin_of_tendsto_nhds (fun ⦃_⦄ a ↦ a) hdom]
    with x hx0 hx
  exact ⟨hx0, by simpa only [Set.mem_ofPred_eq, abs_of_pos hx0] using hx⟩

/-- Whenever `α.parts.card < β.parts.card`, `α.monotoneWalkSeries x < β.monotoneWalkSeries x` for
all sufficiently small `x > 0`. -/
theorem eventually_monotoneWalkSeries_lt_of_card_parts_lt {d : ℕ} {α β : d.Partition}
    (hlen : α.parts.card < β.parts.card) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), α.monotoneWalkSeries x < β.monotoneWalkSeries x := by
  have hratio : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      α.monotoneWalkSeries x / β.monotoneWalkSeries x < 1 :=
    (Nat.Partition.tendsto_monotoneWalkSeries_div_Ioi_eq_zero hlen).eventually
      (isOpen_Iio.mem_nhds zero_lt_one)
  filter_upwards [hratio, eventually_pos_and_mem_domain_Ioi d] with x hlt ⟨hx0, hx⟩
  exact (div_lt_one (β.monotoneWalkSeries_pos hx0 hx)).mp hlt

/-- **Unequal-length small-$x$ incompatibility with Procesi's order:** whenever `ProcesiGT α β` and
`α.parts.card < β.parts.card`, `α` precedes `β` in dictionary order yet
`α.monotoneWalkSeries x / β.monotoneWalkSeries x → 0` and `α.monotoneWalkSeries x <
β.monotoneWalkSeries x` for all sufficiently small `x > 0`. -/
theorem small_x_reversal_of_procesiGT_of_card_parts_lt {d : ℕ} {α β : d.Partition}
    (hgt : ProcesiGT α β) (hlen : α.parts.card < β.parts.card) :
    ProcesiGT α β ∧
      Filter.Tendsto (fun x : ℝ ↦ α.monotoneWalkSeries x / β.monotoneWalkSeries x)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) ∧
      ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), α.monotoneWalkSeries x < β.monotoneWalkSeries x :=
  ⟨hgt, Nat.Partition.tendsto_monotoneWalkSeries_div_eq_zero hlen,
    eventually_monotoneWalkSeries_lt_of_card_parts_lt hlen⟩

/-- Explicit `d = 6` witness `(1, 5) > (2, 2, 2)` in Procesi's dictionary order. -/
theorem procesiGT_part6One5_part6Two3 : ProcesiGT part6One5 part6Two3 :=
  procesiGT_iff_dictLT.mpr dictLT_part6One5_part6Two3

/-- At `d = 6`, although `ProcesiGT part6One5 part6Two3`, the ratio
`part6One5.monotoneWalkSeries x / part6Two3.monotoneWalkSeries x` tends to `0` as `x → 0`. -/
theorem tendsto_monotoneWalkSeries_div_part6One5_part6Two3 :
    Filter.Tendsto (fun x : ℝ ↦ part6One5.monotoneWalkSeries x / part6Two3.monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
  Nat.Partition.tendsto_monotoneWalkSeries_div_eq_zero card_parts_part6One5_lt_part6Two3

/-- At `d = 6`, `part6One5.monotoneWalkSeries x < part6Two3.monotoneWalkSeries x` for all
sufficiently small `x > 0`, reversing Procesi's inequality near `0^+`. -/
theorem eventually_monotoneWalkSeries_part6One5_lt_part6Two3 :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      part6One5.monotoneWalkSeries x < part6Two3.monotoneWalkSeries x :=
  eventually_monotoneWalkSeries_lt_of_card_parts_lt card_parts_part6One5_lt_part6Two3

private lemma length_ge_of_lex_of_sum_le_five :
    ∀ {l₁ l₂ : List ℕ}, List.Lex (· < ·) l₁ l₂ → (∀ x ∈ l₁, 0 < x) → (∀ x ∈ l₂, 0 < x) →
      l₂.Pairwise (· ≤ ·) → l₁.sum = l₂.sum → l₁.sum ≤ 5 → l₂.length ≤ l₁.length
  | [], b :: _, _, _, hpos₂, _, hsum, _ => by
    have := hpos₂ b List.mem_cons_self; simp at hsum; omega
  | a :: t₁, _ :: t₂, .cons hlex, hpos₁, hpos₂, hsort₂, hsum, hle => by
    have ha := hpos₁ a List.mem_cons_self
    rw [List.pairwise_cons] at hsort₂; simp only [List.sum_cons] at hsum hle
    exact Nat.succ_le_succ (length_ge_of_lex_of_sum_le_five hlex
      (fun x hx ↦ hpos₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hpos₂ x (List.mem_cons_of_mem _ hx)) hsort₂.2 (by omega) (by omega))
  | a :: t₁, b :: t₂, .rel hab, hpos₁, _, hsort₂, hsum, hle => by
    have ha := hpos₁ a List.mem_cons_self
    rw [List.pairwise_cons] at hsort₂
    rcases t₁ with _ | ⟨x, xs⟩
    · simp only [List.sum_cons, List.sum_nil] at hsum; omega
    · rcases t₂ with _ | ⟨c, _ | ⟨e, _⟩⟩
      · simp
      · simp
      · have hc := hsort₂.1 c List.mem_cons_self
        have he := hsort₂.1 e (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [List.sum_cons] at hsum hle; omega

/-- **Sharpness for `d ≤ 5`:** on `d.Partition` with `d ≤ 5`, `ProcesiGT α β` implies
`β.parts.card ≤ α.parts.card` (dictionary order is weakly length-decreasing). -/
theorem card_parts_ge_of_procesiGT_of_le_five {d : ℕ} (hd : d ≤ 5) {α β : d.Partition}
    (h : ProcesiGT α β) : β.parts.card ≤ α.parts.card := by
  rw [← ascParts_length α, ← ascParts_length β]
  rw [procesiGT_iff_dictLT, dictLT_def] at h
  exact length_ge_of_lex_of_sum_le_five h (fun _ hx ↦ pos_of_mem_ascParts hx)
    (fun _ hx ↦ pos_of_mem_ascParts hx) (ascParts_sorted β)
    ((ascParts_sum α).trans (ascParts_sum β).symm) ((ascParts_sum α).trans_le hd)

private lemma lex_replicate_append (m x : ℕ) {l₁ l₂ : List ℕ} (h : List.Lex (· < ·) l₁ l₂) :
    List.Lex (· < ·) (List.replicate m x ++ l₁) (List.replicate m x ++ l₂) := by
  induction m with
  | zero => simpa using h
  | succ m ih => exact List.Lex.cons ih

/-- **Exact degree threshold (`6 ≤ d`) for dictionary length inversion:** `d.Partition` admits
`α, β` with `ProcesiGT α β` and `α.parts.card < β.parts.card` if and only if `6 ≤ d`. -/
theorem exists_procesiGT_and_card_parts_lt_iff {d : ℕ} :
    (∃ α β : d.Partition, ProcesiGT α β ∧ α.parts.card < β.parts.card) ↔ 6 ≤ d := by
  refine ⟨fun ⟨α, β, hgt, hlt⟩ ↦ by_contra fun hnot ↦
    not_le_of_gt hlt (card_parts_ge_of_procesiGT_of_le_five (by omega) hgt), fun hd ↦ ?_⟩
  let m := d - 6
  let l₁ := List.replicate m 1 ++ [1, 5]
  let l₂ := List.replicate m 1 ++ [2, 2, 2]
  have hp₁ : ∀ x ∈ l₁, 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hr | hs
    · rw [List.eq_of_mem_replicate hr]; decide
    · simp at hs; omega
  have hp₂ : ∀ x ∈ l₂, 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hr | hs
    · rw [List.eq_of_mem_replicate hr]; decide
    · simp at hs; omega
  have hs₁ : l₁.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by decide,
      fun x hx y hy ↦ by rw [List.eq_of_mem_replicate hx]; simp at hy; omega⟩
  have hs₂ : l₂.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by decide,
      fun x hx y hy ↦ by rw [List.eq_of_mem_replicate hx]; simp at hy; omega⟩
  let α := ofAscParts d l₁ hp₁ (by simp [l₁, m]; omega) hs₁
  let β := ofAscParts d l₂ hp₂ (by simp [l₂, m]; omega) hs₂
  refine ⟨α, β, ?_, ?_⟩
  · rw [procesiGT_iff_dictLT, dictLT_def, ascParts_ofAscParts, ascParts_ofAscParts]
    exact lex_replicate_append m 1 (List.Lex.rel (by decide))
  · rw [← ascParts_length, ← ascParts_length, ascParts_ofAscParts, ascParts_ofAscParts]
    simp [l₁, l₂]

/-- `6` is the least degree `d` admitting `α, β : d.Partition` with `ProcesiGT α β` and
`α.parts.card < β.parts.card`. -/
theorem isLeast_six_exists_procesiGT_and_card_parts_lt :
    IsLeast {d : ℕ | ∃ α β : d.Partition, ProcesiGT α β ∧ α.parts.card < β.parts.card} 6 :=
  ⟨exists_procesiGT_and_card_parts_lt_iff.mpr le_rfl,
    fun _ hd ↦ exists_procesiGT_and_card_parts_lt_iff.mp hd⟩

/-! ### 3. Infinite equal-length family and Catalan ratio asymptotics -/

/-- Infinite partition family `α_n = (1, 3^n)` of degree `3 * n + 1` and length `n + 1`. -/
def alphaThreeFamily (n : ℕ) : (3 * n + 1).Partition :=
  ofAscParts (3 * n + 1) (1 :: List.replicate n 3)
    (fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact zero_lt_one
      · rw [List.eq_of_mem_replicate hxr]; decide)
    (by simp [mul_comm, add_comm])
    (List.pairwise_cons.mpr ⟨fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; decide,
      List.pairwise_replicate.mpr (Or.inr (le_refl 3))⟩)
/-- Infinite partition family `β_n = (2^n, n + 1)` of degree `3 * n + 1` and length `n + 1`. -/
def betaTwoFamily (n : ℕ) : (3 * n + 1).Partition :=
  ofAscParts (3 * n + 1) (List.replicate n 2 ++ [n + 1])
    (fun x hx ↦ by
      rcases List.mem_append.mp hx with hxr | hxs
      · rw [List.eq_of_mem_replicate hxr]; decide
      · rw [List.mem_singleton.mp hxs]; omega)
    (by simp; omega)
    (List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr (le_refl 2)),
      List.pairwise_singleton _ _, fun x hx y hy ↦ by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx; rw [List.mem_singleton.mp hy]; omega⟩)
@[simp, grind =] theorem ascParts_alphaThreeFamily (n : ℕ) :
    ascParts (alphaThreeFamily n) = 1 :: List.replicate n 3 := by simp [alphaThreeFamily]
@[simp, grind =] theorem parts_alphaThreeFamily (n : ℕ) :
    (alphaThreeFamily n).parts = 1 ::ₘ Multiset.replicate n 3 := by
  rw [← coe_ascParts, ascParts_alphaThreeFamily, ← Multiset.cons_coe, Multiset.coe_replicate]
@[simp, grind =] theorem ascParts_betaTwoFamily (n : ℕ) :
    ascParts (betaTwoFamily n) = List.replicate n 2 ++ [n + 1] := by simp [betaTwoFamily]
@[simp, grind =] theorem parts_betaTwoFamily (n : ℕ) :
    (betaTwoFamily n).parts = Multiset.replicate n 2 + {n + 1} := by
  rw [← coe_ascParts, ascParts_betaTwoFamily, ← Multiset.coe_add, Multiset.coe_replicate,
    Multiset.coe_singleton]
/-- `alphaThreeFamily n` has `n + 1` parts. -/
@[grind =] theorem card_parts_alphaThreeFamily (n : ℕ) :
    (alphaThreeFamily n).parts.card = n + 1 := by
  rw [← ascParts_length, ascParts_alphaThreeFamily]; simp
/-- `betaTwoFamily n` has `n + 1` parts. -/
@[grind =] theorem card_parts_betaTwoFamily (n : ℕ) :
    (betaTwoFamily n).parts.card = n + 1 := by
  rw [← ascParts_length, ascParts_betaTwoFamily]; simp
/-- `alphaThreeFamily n` and `betaTwoFamily n` have the same length `n + 1`. -/
theorem card_parts_alphaThreeFamily_eq_betaTwoFamily (n : ℕ) :
    (alphaThreeFamily n).parts.card = (betaTwoFamily n).parts.card := by
  rw [card_parts_alphaThreeFamily, card_parts_betaTwoFamily]
/-- For every `1 ≤ n`, `alphaThreeFamily n` strictly precedes `betaTwoFamily n` in `DictLT`. -/
theorem dictLT_alphaThreeFamily_betaTwoFamily {n : ℕ} (hn : 1 ≤ n) :
    DictLT (alphaThreeFamily n) (betaTwoFamily n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [dictLT_def, ascParts_alphaThreeFamily, ascParts_betaTwoFamily]
  simp only [List.replicate_succ, List.cons_append]; exact List.Lex.rel (by decide)
/-- Procesi-notation form: for `1 ≤ n`, `ProcesiGT (alphaThreeFamily n) (betaTwoFamily n)`. -/
theorem procesiGT_alphaThreeFamily_betaTwoFamily {n : ℕ} (hn : 1 ≤ n) :
    ProcesiGT (alphaThreeFamily n) (betaTwoFamily n) :=
  (procesiGT_def _ _).mpr (dictLT_alphaThreeFamily_betaTwoFamily hn)

/-- Leading monotone-walk Catalan product `m_0(α) = ∏_{p ∈ α} Cat_{p - 1}` of a partition `α`. -/
def catalanPartProd {d : ℕ} (α : d.Partition) : ℕ := (α.parts.map fun p ↦ catalan (p - 1)).prod
/-- Defining formula for `catalanPartProd`. -/
theorem catalanPartProd_def {d : ℕ} (α : d.Partition) :
    catalanPartProd α = (α.parts.map fun p ↦ catalan (p - 1)).prod := by rfl
/-- `catalanPartProd` computed over the sorted list `ascParts α`. -/
theorem catalanPartProd_eq_prod_ascParts {d : ℕ} (α : d.Partition) :
    catalanPartProd α = ((ascParts α).map fun p ↦ catalan (p - 1)).prod := by
  rw [catalanPartProd_def, ← coe_ascParts, Multiset.map_coe, Multiset.prod_coe]
private theorem catalan_pos (k : ℕ) : 0 < catalan k :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have hc := succ_mul_catalan_eq_centralBinom k; rw [h0, mul_zero] at hc
    exact k.centralBinom_pos.ne hc
@[simp] theorem catalanPartProd_pos {d : ℕ} (α : d.Partition) : 0 < catalanPartProd α := by
  rw [catalanPartProd_eq_prod_ascParts]
  exact List.prod_pos fun x hx ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact catalan_pos _
@[simp, grind =] theorem catalanPartProd_alphaThreeFamily (n : ℕ) :
    catalanPartProd (alphaThreeFamily n) = 2 ^ n := by
  rw [catalanPartProd_eq_prod_ascParts, ascParts_alphaThreeFamily]; simp [catalan_two]
@[simp, grind =] theorem catalanPartProd_betaTwoFamily (n : ℕ) :
    catalanPartProd (betaTwoFamily n) = catalan n := by
  rw [catalanPartProd_eq_prod_ascParts, ascParts_betaTwoFamily]; simp
/-- Exact identity for the small-`x` monotone-walk leading-coefficient ratio on
`(alphaThreeFamily n, betaTwoFamily n)`. -/
theorem catalanPartProd_ratio_betaTwoFamily_alphaThreeFamily (n : ℕ) :
    (catalanPartProd (betaTwoFamily n) : ℝ) / (catalanPartProd (alphaThreeFamily n) : ℝ) =
      (catalan n : ℝ) / (2 : ℝ) ^ n := by
  rw [catalanPartProd_betaTwoFamily, catalanPartProd_alphaThreeFamily, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Asymptotic equivalence `catalan n / 2 ^ n ~ 1 / (√π * n ^ (3 / 2)) * 2 ^ n` as `n → ∞`. -/
theorem isEquivalent_catalan_div_two_pow :
    (fun n : ℕ ↦ (catalan n : ℝ) / (2 : ℝ) ^ n) ~[Filter.atTop]
      (fun n : ℕ ↦ 1 / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ n) := by
  have hdiv := Nat.isEquivalent_catalan.div
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (2 : ℝ) ^ n))
  refine hdiv.congr_right (Eventually.of_forall fun n ↦ ?_)
  simp only [Pi.div_apply]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [h4]; field_simp
/-- Asymptotic equivalence for the Catalan product ratio of `(betaTwoFamily n, alphaThreeFamily n)`
as `n → ∞`. -/
theorem isEquivalent_catalanPartProd_ratio :
    (fun n : ℕ ↦
        (catalanPartProd (betaTwoFamily n) : ℝ) / (catalanPartProd (alphaThreeFamily n) : ℝ))
      ~[Filter.atTop]
      (fun n : ℕ ↦ 1 / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ n) := by
  simpa only [catalanPartProd_ratio_betaTwoFamily_alphaThreeFamily] using
    isEquivalent_catalan_div_two_pow

/-- The ratio `(catalan n : ℝ) / 2 ^ n` tends to `+∞` as `n → ∞`. -/
theorem tendsto_catalan_div_two_pow_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (catalan n : ℝ) / (2 : ℝ) ^ n) Filter.atTop Filter.atTop := by
  refine isEquivalent_catalan_div_two_pow.symm.tendsto_atTop ?_
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * (n : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop atTop :=
    (_root_.tendsto_exp_mul_div_rpow_atTop (3 / 2) (Real.log 2)
      (Real.log_pos one_lt_two)).comp tendsto_natCast_atTop_atTop
  have hc : (0 : ℝ) < 1 / Real.sqrt Real.pi := by positivity
  refine (Tendsto.const_mul_atTop hc hexp).congr fun n ↦ ?_
  have hpow : Real.exp (Real.log 2 * (n : ℝ)) = (2 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log zero_lt_two]
  rw [hpow]; ring
/-- The Catalan product ratio of `betaTwoFamily n` to `alphaThreeFamily n` tends to `+∞` as
`n → ∞`, showing incompatibility of dictionary order with small-`x` asymptotics. -/
theorem tendsto_catalanPartProd_ratio_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        (catalanPartProd (betaTwoFamily n) : ℝ) / (catalanPartProd (alphaThreeFamily n) : ℝ))
      Filter.atTop Filter.atTop := by
  simpa only [catalanPartProd_ratio_betaTwoFamily_alphaThreeFamily] using
    tendsto_catalan_div_two_pow_atTop

/-- Bridge identifying the genus-zero walk count `α.monotoneWalkGenusCount 0` with
`catalanPartProd α`. -/
@[simp, grind =]
theorem monotoneWalkGenusCount_zero_eq_catalanPartProd {d : ℕ} (α : d.Partition) :
    α.monotoneWalkGenusCount 0 = catalanPartProd α := by
  rw [α.monotoneWalkGenusCount_zero, catalanPartProd_def]

/-- `ascParts`-indexed Catalan product formula $m_0(\alpha) = \prod_{i=1}^{\ell(\alpha)}
\mathrm{Cat}_{\alpha_i - 1}$. -/
theorem monotoneWalkGenusCount_zero_eq_prod_ascParts {d : ℕ} (α : d.Partition) :
    α.monotoneWalkGenusCount 0 =
      ∏ i : Fin (ascParts α).length, catalan ((ascParts α)[i.val] - 1) := by
  rw [monotoneWalkGenusCount_zero_eq_catalanPartProd, catalanPartProd_eq_prod_ascParts]
  have hofFn : (List.ofFn fun i : Fin (ascParts α).length ↦ catalan ((ascParts α)[i.val] - 1)) =
      (ascParts α).map fun p ↦ catalan (p - 1) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hofFn, List.prod_ofFn]

/-- Small-$x$ ratio limit for equal-length partitions in terms of `catalanPartProd`. -/
theorem tendsto_monotoneWalkSeries_div_eq_catalanPartProd_div {d : ℕ} {α β : d.Partition}
    (h : α.parts.card = β.parts.card) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((catalanPartProd β : ℝ) / (catalanPartProd α : ℝ))) := by
  simpa only [catalanPartProd_def] using Nat.Partition.tendsto_monotoneWalkSeries_div_eq_div h

/-- `ascParts`-indexed product-of-ratios small-$x$ limit for equal-length partitions (eq. 2.4):
$\lim_{x \to 0} M_\beta(x) / M_\alpha(x) = \prod_{i=1}^\ell
\mathrm{Cat}_{\beta_i - 1} / \mathrm{Cat}_{\alpha_i - 1}$. -/
theorem tendsto_monotoneWalkSeries_div_eq_prod_ascParts {d : ℕ} {α β : d.Partition}
    (h : α.parts.card = β.parts.card) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (∏ i : Fin (ascParts α).length,
        (catalan ((ascParts β)[i.val]'(i.isLt.trans_eq
            ((ascParts_length α).trans (h.trans (ascParts_length β).symm))) - 1) : ℝ) /
          (catalan ((ascParts α)[i.val] - 1) : ℝ))) := by
  have heq : (∏ i : Fin α.parts.card,
      (catalan ((β.parts.sort (· ≤ ·)).getD i.val 0 - 1) : ℝ) /
        (catalan ((α.parts.sort (· ≤ ·)).getD i.val 0 - 1) : ℝ)) =
      ∏ i : Fin (ascParts α).length,
        (catalan ((ascParts β)[i.val]'(i.isLt.trans_eq
            ((ascParts_length α).trans (h.trans (ascParts_length β).symm))) - 1) : ℝ) /
          (catalan ((ascParts α)[i.val] - 1) : ℝ) := by
    refine Fintype.prod_equiv (finCongr (ascParts_length α).symm) _ _ fun i ↦ ?_
    have hiβ : i.val < (β.parts.sort (· ≤ ·)).length :=
      i.isLt.trans_eq (h.trans (Multiset.length_sort (· ≤ ·)).symm)
    have hiα : i.val < (α.parts.sort (· ≤ ·)).length :=
      i.isLt.trans_eq (Multiset.length_sort (· ≤ ·)).symm
    simp only [finCongr_apply, Fin.val_cast, ascParts_def, List.getD_eq_getElem _ 0 hiβ,
      List.getD_eq_getElem _ 0 hiα]
  rw [← heq]; exact Nat.Partition.tendsto_monotoneWalkSeries_div_eq_prod_fin h (· ≤ ·)

/-- Equal-length strict small-$x$ comparison: if `α.parts.card = β.parts.card` and
`catalanPartProd α < catalanPartProd β`, then `α.monotoneWalkSeries x < β.monotoneWalkSeries x`
for all sufficiently small `x > 0`. -/
theorem eventually_monotoneWalkSeries_lt_of_card_eq_of_catalanPartProd_lt {d : ℕ}
    {α β : d.Partition} (hcard : α.parts.card = β.parts.card)
    (hcat : catalanPartProd α < catalanPartProd β) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), α.monotoneWalkSeries x < β.monotoneWalkSeries x := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ α.monotoneWalkSeries x / β.monotoneWalkSeries x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((catalanPartProd α : ℝ) / (catalanPartProd β : ℝ))) := by
    simpa only [catalanPartProd_def] using
      Nat.Partition.tendsto_monotoneWalkSeries_div_Ioi_eq_div hcard.symm
  have hlt1 : (catalanPartProd α : ℝ) / (catalanPartProd β : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (catalanPartProd_pos β))).mpr (Nat.cast_lt.mpr hcat)
  filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds hlt1), eventually_pos_and_mem_domain_Ioi d]
    with x hrat ⟨hx0, hx⟩
  exact (div_lt_one (β.monotoneWalkSeries_pos hx0 hx)).mp hrat

/-- For every `n : ℕ`, the small-$x$ ratio of `betaTwoFamily n` to `alphaThreeFamily n` converges
to `(catalan n : ℝ) / (2 : ℝ) ^ n`. -/
theorem tendsto_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily (n : ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (betaTwoFamily n).monotoneWalkSeries x / (alphaThreeFamily n).monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((catalan n : ℝ) / (2 : ℝ) ^ n)) := by
  rw [← catalanPartProd_ratio_betaTwoFamily_alphaThreeFamily n]
  exact tendsto_monotoneWalkSeries_div_eq_catalanPartProd_div
    (card_parts_alphaThreeFamily_eq_betaTwoFamily n)

/-- Exact evaluation of `limUnder` as `x → 0` (`x ≠ 0`) for the monotone-walk series ratio of
`(betaTwoFamily n, alphaThreeFamily n)`. -/
theorem limUnder_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily (n : ℕ) :
    limUnder (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (fun x : ℝ ↦
        (betaTwoFamily n).monotoneWalkSeries x / (alphaThreeFamily n).monotoneWalkSeries x) =
      (catalan n : ℝ) / (2 : ℝ) ^ n := by
  have _ : Filter.NeBot (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := nhdsWithin_compl_zero_neBot
  exact (tendsto_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily n).limUnder_eq

/-- Asymptotic equivalence (eq. 2.6) for the actual small-$x$ ratio limits of
`(betaTwoFamily n, alphaThreeFamily n)` as `n → ∞`:
$\lim_{x \to 0} \frac{M_{\beta_n}(x)}{M_{\alpha_n}(x)} \sim \frac{1}{\sqrt{\pi} n^{3/2}} 2^n$. -/
theorem isEquivalent_limUnder_series_div_betaTwoFamily_alphaThreeFamily :
    (fun n : ℕ ↦ limUnder (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (fun x : ℝ ↦
          (betaTwoFamily n).monotoneWalkSeries x / (alphaThreeFamily n).monotoneWalkSeries x))
      ~[Filter.atTop]
      (fun n : ℕ ↦ 1 / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ n) := by
  simp_rw [limUnder_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily]
  exact isEquivalent_catalan_div_two_pow

/-- Divergence to `+∞` as `n → ∞` of the sequence of actual small-$x$ ratio limits for
`(betaTwoFamily n, alphaThreeFamily n)`. -/
theorem tendsto_limUnder_series_div_betaTwoFamily_alphaThreeFamily_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ limUnder (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (fun x : ℝ ↦
          (betaTwoFamily n).monotoneWalkSeries x / (alphaThreeFamily n).monotoneWalkSeries x))
      Filter.atTop Filter.atTop := by
  simp_rw [limUnder_monotoneWalkSeries_div_betaTwoFamily_alphaThreeFamily]
  exact tendsto_catalan_div_two_pow_atTop

/-- At `n = 0`, `alphaThreeFamily 0` and `betaTwoFamily 0` coincide (`(1) ⊢ 1`). -/
@[simp]
theorem alphaThreeFamily_zero_eq_betaTwoFamily_zero : alphaThreeFamily 0 = betaTwoFamily 0 :=
  ascParts_injective (by simp)

/-- `ProcesiGT (alphaThreeFamily n) (betaTwoFamily n)` holds if and only if `1 ≤ n`. -/
theorem procesiGT_alphaThreeFamily_betaTwoFamily_iff {n : ℕ} :
    ProcesiGT (alphaThreeFamily n) (betaTwoFamily n) ↔ 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [procesiGT_iff_dictLT]
  · exact ⟨fun _ ↦ hn, procesiGT_alphaThreeFamily_betaTwoFamily⟩

private lemma catalan_lt_two_pow_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    catalan n < 2 ^ n := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    (rw [catalan_eq_centralBinom_div]; decide)

private lemma two_pow_lt_catalan_of_five_le : ∀ {n : ℕ}, 5 ≤ n → 2 ^ n < catalan n
  | 5, _ => by rw [catalan_eq_centralBinom_div]; decide
  | n + 6, _ => by
    have ih := two_pow_lt_catalan_of_five_le (n := n + 5) (by omega)
    have hrec := Nat.add_two_mul_catalan_succ (n + 5)
    refine Nat.lt_of_mul_lt_mul_left ?_ (a := n + 7)
    calc (n + 7) * 2 ^ (n + 6) = 2 * (n + 7) * 2 ^ (n + 5) := by ring
      _ < 2 * (n + 7) * catalan (n + 5) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 2 * (2 * (n + 5) + 1) * catalan (n + 5) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = (n + 7) * catalan (n + 6) := hrec.symm

/-- **Law of small numbers (`1 ≤ n ≤ 4`):** `(catalan n : ℝ) / (2 : ℝ) ^ n < 1`. -/
theorem catalan_div_two_pow_lt_one_of_le_four {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    (catalan n : ℝ) / (2 : ℝ) ^ n < 1 :=
  (div_lt_one (by positivity)).mpr (by exact_mod_cast catalan_lt_two_pow_of_le_four hn1 hn4)

/-- **Law of small numbers (`1 ≤ n ≤ 4`):** `ProcesiGT (alphaThreeFamily n) (betaTwoFamily n)` and
`(betaTwoFamily n).monotoneWalkSeries x < (alphaThreeFamily n).monotoneWalkSeries x` near `0^+`. -/
theorem eventually_series_betaTwoFamily_lt_alphaThreeFamily_of_le_four {n : ℕ}
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    ProcesiGT (alphaThreeFamily n) (betaTwoFamily n) ∧
      ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (betaTwoFamily n).monotoneWalkSeries x < (alphaThreeFamily n).monotoneWalkSeries x :=
  ⟨procesiGT_alphaThreeFamily_betaTwoFamily hn1,
    eventually_monotoneWalkSeries_lt_of_card_eq_of_catalanPartProd_lt
      (card_parts_alphaThreeFamily_eq_betaTwoFamily n).symm
      (by rw [catalanPartProd_betaTwoFamily, catalanPartProd_alphaThreeFamily]
          exact catalan_lt_two_pow_of_le_four hn1 hn4)⟩

/-- Exact crossover threshold: `1 < (catalan n : ℝ) / (2 : ℝ) ^ n` if and only if `5 ≤ n`. -/
theorem one_lt_catalan_div_two_pow_iff {n : ℕ} :
    1 < (catalan n : ℝ) / (2 : ℝ) ^ n ↔ 5 ≤ n := by
  rw [one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  have hcast : ((2 : ℝ) ^ n < (catalan n : ℝ)) ↔ 2 ^ n < catalan n := by norm_cast
  rw [hcast]
  refine ⟨fun hlt ↦ by_contra fun hn5 ↦ ?_, two_pow_lt_catalan_of_five_le⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp at hlt
  · exact not_lt_of_gt (catalan_lt_two_pow_of_le_four hn1 (by omega)) hlt

/-- For every `5 ≤ n`, `1 < (catalan n : ℝ) / (2 : ℝ) ^ n`. -/
theorem one_lt_catalan_div_two_pow_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    1 < (catalan n : ℝ) / (2 : ℝ) ^ n :=
  one_lt_catalan_div_two_pow_iff.mpr hn

/-- For every `5 ≤ n`, `(alphaThreeFamily n).monotoneWalkSeries x <
(betaTwoFamily n).monotoneWalkSeries x` for all sufficiently small `x > 0`. -/
theorem eventually_series_alphaThreeFamily_lt_betaTwoFamily_of_five_le {n : ℕ}
    (hn : 5 ≤ n) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (alphaThreeFamily n).monotoneWalkSeries x < (betaTwoFamily n).monotoneWalkSeries x :=
  eventually_monotoneWalkSeries_lt_of_card_eq_of_catalanPartProd_lt
    (card_parts_alphaThreeFamily_eq_betaTwoFamily n)
    (by rw [catalanPartProd_alphaThreeFamily, catalanPartProd_betaTwoFamily]
        exact two_pow_lt_catalan_of_five_le hn)

/-- **Equal-length small-$x$ reversal for all `5 ≤ n`:** `alphaThreeFamily n` and `betaTwoFamily n`
have the same length `n + 1` and satisfy `ProcesiGT (alphaThreeFamily n) (betaTwoFamily n)`, yet
`1 < (catalan n : ℝ) / (2 : ℝ) ^ n` and `(alphaThreeFamily n).monotoneWalkSeries x <
(betaTwoFamily n).monotoneWalkSeries x` for all sufficiently small `x > 0`. -/
theorem small_x_reversal_alphaThreeFamily_betaTwoFamily {n : ℕ} (hn : 5 ≤ n) :
    (alphaThreeFamily n).parts.card = (betaTwoFamily n).parts.card ∧
      ProcesiGT (alphaThreeFamily n) (betaTwoFamily n) ∧
      1 < (catalan n : ℝ) / (2 : ℝ) ^ n ∧
      ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (alphaThreeFamily n).monotoneWalkSeries x < (betaTwoFamily n).monotoneWalkSeries x :=
  ⟨card_parts_alphaThreeFamily_eq_betaTwoFamily n,
    procesiGT_alphaThreeFamily_betaTwoFamily (by omega),
    one_lt_catalan_div_two_pow_of_five_le hn,
    eventually_series_alphaThreeFamily_lt_betaTwoFamily_of_five_le hn⟩

end Papers.arxiv_2203_08714

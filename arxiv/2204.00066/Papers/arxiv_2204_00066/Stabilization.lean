module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2204_00066.QuotientPoly

/-!
# Stabilization of $R_\lambda(q)$ and Explicit Formula for the Limit Series $R_{\lambda 1^\infty}$

This module formalizes Section 6 (, lines 422–462) of
`main.tex` (`arXiv:2204.00066v1`), including part `1`-extension
(`addOne`, `addOnes`), stabilization modulo $q^{\alpha_1 + 1}$, the limit formal power series
`limitRSeries` ($R_{\lambda 1^\infty}$) with coefficientwise and product-topology convergence,
`qFactSeries` ($S_k$), the limit recursion, the explicit product formula for $R_{\lambda 1^\infty}$,
all three Section 6 examples, and Erratum 7.

## Main declarations

- **Part `1`-extension**: `addOne`, `addOne_def`, `addOne_parts`, `addOnes`, `addOnes_def`,
  `addOnes_parts`, `addOnes_zero`, `addOnes_succ`, `card_parts_addOne`, `card_parts_addOnes`,
  `count_addOne_one`, `count_addOne_ne_one`, `count_addOnes_one`, `count_addOnes_ne_one`,
  `eStat_addOne`, `eStat_addOnes`, `colLen_addOne_zero`, `colLen_addOne_pos`,
  `colLen_addOnes_zero`, `colLen_addOnes_pos`.
- **Stabilization modulo $q^{\alpha_1 + 1}$**: `X_pow_dvd_rPoly_addOne_sub`,
  `coeff_rPoly_addOne_eq_of_le`, `coeff_rPoly_addOnes_eq_of_le`.
- **Limit power series $R_{\lambda 1^\infty}$**: `limitRSeries`, `limitRSeries_def`,
  `coeff_limitRSeries`, `coeff_limitRSeries_eq_of_le`, `eventually_coeff_rPoly_addOnes_eq`,
  `tendsto_rPoly_addOnes`, `limitRSeries_addOne`, `limitRSeries_addOnes`,
  `limitRSeries_eq_of_count_eq`, `constantCoeff_limitRSeries`, `isUnit_limitRSeries`,
  `coeff_limitRSeries_nonneg`, `limitRSeries_zero`, `limitRSeries_ones`.
- **Factorials $S_k$, limit recursion, and explicit formula**: `qFactSeries`, `qFactSeries_def`,
  `qFactSeries_zero`, `qFactSeries_succ`, `constantCoeff_qFactSeries`, `isUnit_qFactSeries`,
  `limitDenom`, `limitDenom_def`, `limitDenom_addOne`, `limitDenom_addOnes`,
  `limitDenom_eq_prod_largestPart`, `limitDenom_eq_prod_sortedCorners`, `constantCoeff_limitDenom`,
  `isUnit_limitDenom`, `one_sub_X_mul_limitRSeries_eq`, `limitDenom_mul_limitRSeries`,
  `limitRSeries_eq_ringInverse_limitDenom`, `limitRSeriesRat_eq_inv`,
  `limitDenom_sortedCorners_mul_limitRSeries`.
- **Examples and Erratum 7**: `limitDenom_ofSums_strictAnti`, `limitRSeries_ofSums_strictAnti`,
  `limitRSeriesRat_ofSums_strictAnti`, `replicatePart`, `replicatePart_def`, `replicatePart_parts`,
  `limitDenom_replicatePart`, `limitRSeries_replicatePart`, `limitRSeriesRat_replicatePart`,
  `erratum_bullet2_three_sq`, `staircaseSqParts`, `staircaseSqParts_def`, `count_staircaseSqParts`,
  `sum_staircaseSqParts`, `staircaseSqPart`, `staircaseSqPart_def`, `staircaseSqPart_parts`,
  `limitDenom_staircaseSqPart`, `limitRSeries_staircaseSqPart`, `limitRSeriesRat_staircaseSqPart`.

## Source correspondence

Source file: `main.tex` (, lines 422–462):

- Line 424 ($\lambda^+$): `addOne`, `addOnes`.
- Theorem 6.1 (, line 426): `X_pow_dvd_rPoly_addOne_sub`,
  `coeff_rPoly_addOne_eq_of_le`, `coeff_rPoly_addOnes_eq_of_le`.
- Lines 436–438 ($R_{\lambda 1^\infty}$): `limitRSeries`, `coeff_limitRSeries_eq_of_le`,
  `eventually_coeff_rPoly_addOnes_eq`, `tendsto_rPoly_addOnes`, `limitRSeries_addOne`,
  `limitRSeries_addOnes`, `limitRSeries_eq_of_count_eq`, `constantCoeff_limitRSeries`,
  `isUnit_limitRSeries`, `coeff_limitRSeries_nonneg`.
- Line 440 ($S_k$): `qFactSeries`.
- Eq. `(12)` (line 446): `one_sub_X_mul_limitRSeries_eq`.
- Theorem 6.2 (, Eq. `(10)`, line 442): `limitDenom`,
  `limitDenom_mul_limitRSeries`, `limitRSeries_eq_ringInverse_limitDenom`,
  `limitRSeriesRat_eq_inv`, `limitDenom_sortedCorners_mul_limitRSeries`.
- Examples (lines 458–462): `limitDenom_ofSums_strictAnti`, `limitRSeries_ofSums_strictAnti`,
  `limitRSeriesRat_ofSums_strictAnti`, `replicatePart`, `limitDenom_replicatePart`,
  `limitRSeries_replicatePart`, `limitRSeriesRat_replicatePart`, `erratum_bullet2_three_sq`,
  `staircaseSqPart`, `limitDenom_staircaseSqPart`, `limitRSeries_staircaseSqPart`,
  `limitRSeriesRat_staircaseSqPart`.

## Formalization Notes

- **Erratum 7 (line 460)**: The second example prints
  $R_{N^k 1^\infty} = \frac{1}{(1-q)^{N(k-1)+1}(1-q^2)(1-q^3)\cdots(1-q^k)}$, swapping $N$ and
  $k$ in the exponent of $(1 - q)$. The true exponent is $e(N^k) + 1 = k(N - 1) + 1$, witnessed at
  $N = 3, k = 2$ by `erratum_bullet2_three_sq` (true exponent `5` vs printed `4`).
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

/-! ### Part `1`-Extension ($\lambda^+$ and $\lambda 1^k$) -/

section AddOnes

/-- Extends a partition `lam` of `n` by one part equal to `1`, producing a partition of `n + 1`. -/
def addOne {n : ℕ} (lam : n.Partition) : (n + 1).Partition where
  parts := 1 ::ₘ lam.parts
  parts_pos := fun ha ↦
    (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ Nat.one_pos) lam.parts_pos
  parts_sum := by rw [Multiset.sum_cons, lam.parts_sum, add_comm]

/-- Definitional unfolding of `addOne`. -/
theorem addOne_def {n : ℕ} (lam : n.Partition) :
    addOne lam =
      { parts := 1 ::ₘ lam.parts
        parts_pos := fun ha ↦
          (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ Nat.one_pos) lam.parts_pos
        parts_sum := by rw [Multiset.sum_cons, lam.parts_sum, add_comm] } := rfl

/-- The parts multiset of `addOne lam`. -/
@[simp]
theorem addOne_parts {n : ℕ} (lam : n.Partition) : (addOne lam).parts = 1 ::ₘ lam.parts := rfl

/-- Extends `lam : n.Partition` by `k` parts equal to `1`, producing a partition of `n + k`. -/
def addOnes (k : ℕ) {n : ℕ} (lam : n.Partition) : (n + k).Partition where
  parts := Multiset.replicate k 1 + lam.parts
  parts_pos := fun ha ↦ by
    rcases Multiset.mem_add.mp ha with h1 | h2
    · rw [(Multiset.mem_replicate.mp h1).2]; exact Nat.one_pos
    · exact lam.parts_pos h2
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, lam.parts_sum, add_comm]

/-- Definitional unfolding of `addOnes`. -/
theorem addOnes_def (k : ℕ) {n : ℕ} (lam : n.Partition) :
    addOnes k lam =
      { parts := Multiset.replicate k 1 + lam.parts
        parts_pos := fun ha ↦ by
          rcases Multiset.mem_add.mp ha with h1 | h2
          · rw [(Multiset.mem_replicate.mp h1).2]; exact Nat.one_pos
          · exact lam.parts_pos h2
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, lam.parts_sum,
            add_comm] } := rfl

/-- The parts multiset of `addOnes k lam`. -/
@[simp]
theorem addOnes_parts (k : ℕ) {n : ℕ} (lam : n.Partition) :
    (addOnes k lam).parts = Multiset.replicate k 1 + lam.parts := rfl

@[simp]
theorem addOnes_zero {n : ℕ} (lam : n.Partition) : addOnes 0 lam = lam :=
  Nat.Partition.ext (by simp)

/-- Appending `k + 1` ones equals applying `addOne` after `addOnes k`. -/
theorem addOnes_succ (k : ℕ) {n : ℕ} (lam : n.Partition) :
    addOnes (k + 1) lam = addOne (addOnes k lam) :=
  Nat.Partition.ext (by simp [Multiset.replicate_succ])

/-- Appending one `1` increases the number of parts by `1`. -/
theorem card_parts_addOne {n : ℕ} (lam : n.Partition) :
    (addOne lam).parts.card = lam.parts.card + 1 := by simp

/-- Appending `k` ones increases the number of parts by `k`. -/
theorem card_parts_addOnes (k : ℕ) {n : ℕ} (lam : n.Partition) :
    (addOnes k lam).parts.card = lam.parts.card + k := by simp [add_comm]

/-- Multiplicity of `1` in `addOne lam`. -/
theorem count_addOne_one {n : ℕ} (lam : n.Partition) :
    (addOne lam).parts.count 1 = lam.parts.count 1 + 1 := by simp

/-- Multiplicity of any part `m ≠ 1` in `addOne lam`. -/
theorem count_addOne_ne_one {n : ℕ} (lam : n.Partition) {m : ℕ} (hm : m ≠ 1) :
    (addOne lam).parts.count m = lam.parts.count m := by simp [Multiset.count_cons_of_ne hm]

/-- Multiplicity of `1` in `addOnes k lam`. -/
theorem count_addOnes_one (k : ℕ) {n : ℕ} (lam : n.Partition) :
    (addOnes k lam).parts.count 1 = lam.parts.count 1 + k := by simp [add_comm]

/-- Multiplicity of any part `m ≠ 1` in `addOnes k lam`. -/
theorem count_addOnes_ne_one (k : ℕ) {n : ℕ} (lam : n.Partition) {m : ℕ} (hm : m ≠ 1) :
    (addOnes k lam).parts.count m = lam.parts.count m := by
  simp [Multiset.count_replicate, hm.symm]

/-- Appending one `1` preserves `eStat`. -/
theorem eStat_addOne {n : ℕ} (lam : n.Partition) : eStat (addOne lam) = eStat lam := by
  rw [eStat_def, eStat_def, card_parts_addOne]; omega

/-- Appending `k` ones preserves `eStat`. -/
theorem eStat_addOnes (k : ℕ) {n : ℕ} (lam : n.Partition) : eStat (addOnes k lam) = eStat lam := by
  rw [eStat_def, eStat_def, card_parts_addOnes]; omega

/-- Column `0` length of `addOne lam`. -/
theorem colLen_addOne_zero {n : ℕ} (lam : n.Partition) :
    colLen (addOne lam) 0 = colLen lam 0 + 1 := by
  rw [colLen_zero, colLen_zero, card_parts_addOne]

/-- Column `j` length of `addOne lam` for `0 < j`. -/
theorem colLen_addOne_pos {n : ℕ} (lam : n.Partition) {j : ℕ} (hj : 0 < j) :
    colLen (addOne lam) j = colLen lam j := by
  rw [colLen_def, colLen_def, YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
    addOne_parts, Multiset.filter_cons_of_neg _ (by omega)]

/-- Column `0` length of `addOnes k lam`. -/
theorem colLen_addOnes_zero (k : ℕ) {n : ℕ} (lam : n.Partition) :
    colLen (addOnes k lam) 0 = colLen lam 0 + k := by
  rw [colLen_zero, colLen_zero, card_parts_addOnes]

/-- Column `j` length of `addOnes k lam` for `0 < j`. -/
theorem colLen_addOnes_pos (k : ℕ) {n : ℕ} (lam : n.Partition) {j : ℕ} (hj : 0 < j) :
    colLen (addOnes k lam) j = colLen lam j := by
  have hnil : (Multiset.replicate k 1).filter (j < ·) = 0 :=
    Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      rw [Multiset.mem_filter, Multiset.mem_replicate] at ha; omega
  rw [colLen_def, colLen_def, YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
    addOnes_parts, Multiset.filter_add, hnil, zero_add]

end AddOnes

/-! ### Private Helpers -/

section Helpers

private theorem rPoly_eq_of_parts_eq {m n : ℕ} {lam : m.Partition} {mu : n.Partition}
    (h : lam.parts = mu.parts) : rPoly lam = rPoly mu := by
  have hmn : m = n := by rw [← lam.parts_sum, ← mu.parts_sum, h]
  subst hmn; exact congrArg rPoly (Nat.Partition.ext h)

private theorem rPoly_addOnes_add (a b : ℕ) {n : ℕ} (lam : n.Partition) :
    rPoly (addOnes (a + b) lam) = rPoly (addOnes b (addOnes a lam)) :=
  rPoly_eq_of_parts_eq (by simp [Multiset.replicate_add, add_assoc, add_comm])

private theorem count_erase_nat (m : Multiset ℕ) (a b : ℕ) :
    (m.erase a).count b = if b = a then m.count a - 1 else m.count b := by
  split_ifs with h
  · exact h ▸ Multiset.count_erase_self b m
  · exact Multiset.count_erase_of_ne h m

end Helpers

/-! ### Stabilization Modulo $q^{\alpha_1 + 1}$ -/

section StabilizationMod

private theorem X_dvd_rPoly_addOne_sub {n : ℕ} (lam : n.Partition) :
    Polynomial.X ∣ rPoly (addOne lam) - rPoly lam := by
  rw [← pow_one Polynomial.X, Polynomial.X_pow_dvd_iff]
  intro d hd
  have hd0 : d = 0 := by omega
  subst hd0; rw [Polynomial.coeff_sub, coeff_zero_rPoly, coeff_zero_rPoly, sub_self]

private theorem eq_ones_of_largestPart_le_one {n : ℕ} {lam : n.Partition}
    (hmax : lam.largestPart ≤ 1) : lam = TauCeti.Nat.Partition.ones n := by
  apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
  refine Multiset.eq_replicate.mpr ⟨?_, fun x hx ↦ ?_⟩
  · have heq : lam.parts = Multiset.replicate lam.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun a ha ↦ by
        have := lam.parts_pos ha; have := Nat.Partition.le_largestPart_of_mem ha; omega
    have hcard := congrArg Multiset.sum heq
    rw [lam.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hcard; exact hcard.symm
  · have := lam.parts_pos hx; have := Nat.Partition.le_largestPart_of_mem hx; omega

private theorem isCorner_addOne_map {m : ℕ} {lam : (m + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) :
    (YoungDiagram.ofPartition (addOne lam)).IsCorner
      (if c.2 = 0 then (c.1 + 1, 0) else c) := by
  rw [isCorner_iff_colLen] at hc ⊢
  by_cases hc2 : c.2 = 0
  · rw [ite_eq_left hc2]; dsimp only
    rw [colLen_addOne_zero, colLen_addOne_pos lam Nat.one_pos]; simp only [hc2, zero_add] at hc
    omega
  · rw [ite_eq_right hc2]
    rw [colLen_addOne_pos lam (Nat.pos_of_ne_zero hc2), colLen_addOne_pos lam (Nat.succ_pos c.2)]
    exact hc

private theorem exists_corner_addOne_preimage {m : ℕ} {lam : (m + 1).Partition}
    (hα : 0 < lam.parts.count 1) {d : ℕ × ℕ}
    (hd : (YoungDiagram.ofPartition (addOne lam)).IsCorner d) :
    ∃ c, (YoungDiagram.ofPartition lam).IsCorner c ∧
      (if c.2 = 0 then (c.1 + 1, 0) else c) = d := by
  rw [isCorner_iff_colLen] at hd
  by_cases hd2 : d.2 = 0
  · have hdiff := colLen_eq_colLen_succ_add_count lam 0; rw [zero_add] at hdiff
    rw [hd2, colLen_addOne_zero, zero_add, colLen_addOne_pos lam Nat.one_pos] at hd
    refine ⟨(colLen lam 0 - 1, 0), ?_, ?_⟩
    · rw [isCorner_iff_colLen]; dsimp only; rw [zero_add]; omega
    · rw [ite_eq_left rfl]; ext <;> [dsimp only; exact hd2.symm]; omega
  · refine ⟨d, ?_, ite_eq_right hd2⟩
    rw [isCorner_iff_colLen]
    rw [colLen_addOne_pos lam (Nat.pos_of_ne_zero hd2),
      colLen_addOne_pos lam (Nat.succ_pos d.2)] at hd
    exact hd

private theorem erasePartition_addOne_parts {m : ℕ} {lam : (m + 1).Partition}
    (hα : 0 < lam.parts.count 1) {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c)
    (hd : (YoungDiagram.ofPartition (addOne lam)).IsCorner
      (if c.2 = 0 then (c.1 + 1, 0) else c)) :
    hd.erasePartition.parts = (addOne hc.erasePartition).parts := by
  by_cases hc2 : c.2 = 0
  · have hd2 : (if c.2 = 0 then (c.1 + 1, 0) else c).2 = 0 := by rw [ite_eq_left hc2]
    rw [parts_erasePartition_of_zero hd hd2, addOne_parts, addOne_parts,
      Multiset.erase_cons_head, parts_erasePartition_of_zero hc hc2,
      Multiset.cons_erase (Multiset.count_pos.mp hα)]
  · have hc_pos : 0 < c.2 := Nat.pos_of_ne_zero hc2
    have hφ2 : (if c.2 = 0 then (c.1 + 1, 0) else c).2 = c.2 := by rw [ite_eq_right hc2]
    rw [parts_erasePartition_of_pos hd (by rw [hφ2]; exact hc_pos), hφ2, addOne_parts, addOne_parts,
      parts_erasePartition_of_pos hc hc_pos, Multiset.ext]
    intro k
    simp only [Multiset.count_cons, count_erase_nat]
    split_ifs <;> omega

private theorem X_pow_dvd_rTerm_addOne_sub {m : ℕ} {lam : (m + 1).Partition}
    (hα : 0 < lam.parts.count 1) (hmax : 1 < lam.largestPart) {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c)
    (hd : (YoungDiagram.ofPartition (addOne lam)).IsCorner
      (if c.2 = 0 then (c.1 + 1, 0) else c))
    (ih : Polynomial.X ^ (hc.erasePartition.parts.count 1 + 1) ∣
      rPoly (addOne hc.erasePartition) - rPoly hc.erasePartition) :
    Polynomial.X ^ (lam.parts.count 1 + 1) ∣
      rTerm (addOne lam) ⟨_, YoungDiagram.mem_corners.mpr hd⟩ -
        rTerm lam ⟨c, YoungDiagram.mem_corners.mpr hc⟩ := by
  rw [rTerm_def, rTerm_def]; dsimp only
  rw [rPoly_eq_of_parts_eq (erasePartition_addOne_parts hα hc hd)]
  by_cases hc2 : c.2 = 0
  · have hφ2 : (if c.2 = 0 then (c.1 + 1, 0) else c).2 = 0 := by rw [ite_eq_left hc2]
    have hcnt_er : hc.erasePartition.parts.count 1 = lam.parts.count 1 - 1 := by
      rw [parts_erasePartition_of_zero hc hc2, Multiset.count_erase_self]
    have ih' : Polynomial.X ^ lam.parts.count 1 ∣
        rPoly (addOne hc.erasePartition) - rPoly hc.erasePartition := by
      rwa [hcnt_er, Nat.sub_add_cancel hα] at ih
    have hcol1_pos : 0 < colLen lam 1 := (colLen_pos_iff lam 1).mpr hmax
    have hdiff :
        Polynomial.X ^ colLen (addOne lam) (0 + 1) *
            (∑ i ∈ Finset.range ((addOne lam).parts.count 0 + 1), Polynomial.X ^ i) *
            rPoly (addOne hc.erasePartition) -
          Polynomial.X ^ colLen lam (0 + 1) *
            (∑ i ∈ Finset.range (lam.parts.count 0 + 1), Polynomial.X ^ i) *
            rPoly hc.erasePartition =
          Polynomial.X ^ colLen lam 1 *
            (rPoly (addOne hc.erasePartition) - rPoly hc.erasePartition) := by
      rw [colLen_addOne_pos lam Nat.one_pos, parts_count_zero_eq_zero, parts_count_zero_eq_zero]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]; ring
    rw [hφ2, hc2, hdiff, add_comm (lam.parts.count 1) 1, pow_add]
    exact mul_dvd_mul (pow_dvd_pow Polynomial.X hcol1_pos) ih'
  · have hc_pos : 0 < c.2 := Nat.pos_of_ne_zero hc2
    have hφ2 : (if c.2 = 0 then (c.1 + 1, 0) else c).2 = c.2 := by rw [ite_eq_right hc2]
    rw [hφ2, colLen_addOne_pos lam (Nat.succ_pos c.2)]
    by_cases hc1 : c.2 = 1
    · have hcnt_er : hc.erasePartition.parts.count 1 = lam.parts.count 1 + 1 := by
        rw [parts_erasePartition_of_pos hc hc_pos, hc1, Multiset.count_cons_self,
          Multiset.count_erase_of_ne (by decide)]
      have ih' := (pow_dvd_pow Polynomial.X (by omega :
        lam.parts.count 1 + 1 ≤ hc.erasePartition.parts.count 1 + 1)).trans ih
      let G : Polynomial ℤ := ∑ i ∈ Finset.range (lam.parts.count 1 + 1), Polynomial.X ^ i
      have hsum_add : ∑ i ∈ Finset.range ((addOne lam).parts.count c.2 + 1), Polynomial.X ^ i =
          G + Polynomial.X ^ (lam.parts.count 1 + 1) := by
        rw [hc1, count_addOne_one, Finset.sum_range_succ]
      rw [hsum_add, show ∑ i ∈ Finset.range (lam.parts.count c.2 + 1), Polynomial.X ^ i = G by
        rw [hc1]]
      rw [show Polynomial.X ^ colLen lam (c.2 + 1) * (G + Polynomial.X ^ (lam.parts.count 1 + 1)) *
            rPoly (addOne hc.erasePartition) -
          Polynomial.X ^ colLen lam (c.2 + 1) * G * rPoly hc.erasePartition =
          Polynomial.X ^ colLen lam (c.2 + 1) *
            (G * (rPoly (addOne hc.erasePartition) - rPoly hc.erasePartition) +
              Polynomial.X ^ (lam.parts.count 1 + 1) * rPoly (addOne hc.erasePartition)) by ring]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right ih' _) (dvd_mul_right _ _)) _
    · have hcnt_er : hc.erasePartition.parts.count 1 = lam.parts.count 1 := by
        rw [parts_erasePartition_of_pos hc hc_pos, Multiset.count_cons_of_ne (by omega),
          Multiset.count_erase_of_ne (by omega)]
      have ih' : Polynomial.X ^ (lam.parts.count 1 + 1) ∣
          rPoly (addOne hc.erasePartition) - rPoly hc.erasePartition := by rwa [hcnt_er] at ih
      rw [count_addOne_ne_one lam hc1]
      rw [show Polynomial.X ^ colLen lam (c.2 + 1) *
            (∑ i ∈ Finset.range (lam.parts.count c.2 + 1), Polynomial.X ^ i) *
            rPoly (addOne hc.erasePartition) -
          Polynomial.X ^ colLen lam (c.2 + 1) *
            (∑ i ∈ Finset.range (lam.parts.count c.2 + 1), Polynomial.X ^ i) *
            rPoly hc.erasePartition =
          (Polynomial.X ^ colLen lam (c.2 + 1) *
            ∑ i ∈ Finset.range (lam.parts.count c.2 + 1), Polynomial.X ^ i) *
            (rPoly (addOne hc.erasePartition) - rPoly hc.erasePartition) by ring]
      exact dvd_mul_of_dvd_right ih' _

/-- For any partition `lam`, `rPoly (addOne lam) - rPoly lam` is divisible by
`Polynomial.X ^ (lam.parts.count 1 + 1)`. -/
theorem X_pow_dvd_rPoly_addOne_sub :
    ∀ {n : ℕ} (lam : n.Partition),
      Polynomial.X ^ (lam.parts.count 1 + 1) ∣ rPoly (addOne lam) - rPoly lam
  | 0, lam => by
    rw [show lam.parts.count 1 + 1 = 1 by simp [Nat.Partition.partition_zero_parts], pow_one]
    exact X_dvd_rPoly_addOne_sub lam
  | m + 1, lam => by
    by_cases hα : lam.parts.count 1 = 0
    · rw [hα, zero_add, pow_one]; exact X_dvd_rPoly_addOne_sub lam
    · have hα_pos : 0 < lam.parts.count 1 := Nat.pos_of_ne_zero hα
      by_cases hmax : lam.largestPart ≤ 1
      · have hlam : lam = TauCeti.Nat.Partition.ones (m + 1) :=
          eq_ones_of_largestPart_le_one hmax
        have hadd_eq : rPoly (addOne lam) = rPoly (TauCeti.Nat.Partition.ones (m + 2)) :=
          rPoly_eq_of_parts_eq (by simp [hlam, Multiset.replicate_succ])
        rw [hadd_eq, hlam, (dVal_and_rPoly_ones (m + 2)).2, (dVal_and_rPoly_ones (m + 1)).2,
          sub_self]
        exact dvd_zero _
      · have hmax_gt : 1 < lam.largestPart := by omega
        let φ : ℕ × ℕ → ℕ × ℕ := fun c ↦ if c.2 = 0 then (c.1 + 1, 0) else c
        have hφ_inj : Function.Injective φ := fun a b hab ↦ by
          dsimp only [φ] at hab
          by_cases ha : a.2 = 0 <;> by_cases hb : b.2 = 0
          · simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab
            exact Prod.ext (by omega) (by omega)
          · simp only [ha, hb, ↓reduceIte] at hab
            exact absurd (congrArg Prod.snd hab).symm hb
          · simp only [ha, hb, ↓reduceIte] at hab
            exact absurd (congrArg Prod.snd hab) ha
          · simpa only [ha, hb, ↓reduceIte] using hab
        have hr_add :
            rPoly (addOne lam) =
              ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
                rTerm (addOne lam) ⟨φ c.1, YoungDiagram.mem_corners.mpr
                  (isCorner_addOne_map (YoungDiagram.mem_corners.mp c.2))⟩ := by
          rw [rPoly_eq_sum_rTerm (addOne lam)]; symm
          refine Finset.sum_bij (fun c _ ↦ ⟨φ c.1, YoungDiagram.mem_corners.mpr
            (isCorner_addOne_map (YoungDiagram.mem_corners.mp c.2))⟩)
            (fun _ _ ↦ Finset.mem_attach _ _)
            (fun _ _ _ _ h ↦ Subtype.ext (hφ_inj (congrArg Subtype.val h)))
            (fun d _ ↦ by
              obtain ⟨c, hc, hcd⟩ :=
                exists_corner_addOne_preimage hα_pos (YoungDiagram.mem_corners.mp d.2)
              exact ⟨⟨c, YoungDiagram.mem_corners.mpr hc⟩, Finset.mem_attach _ _, Subtype.ext hcd⟩)
            (fun _ _ ↦ rfl)
        rw [hr_add, rPoly_eq_sum_rTerm lam, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun c _ ↦ ?_
        have hc := YoungDiagram.mem_corners.mp c.2
        exact X_pow_dvd_rTerm_addOne_sub hα_pos hmax_gt hc (isCorner_addOne_map hc)
          (X_pow_dvd_rPoly_addOne_sub hc.erasePartition)

/-- Coefficients of `rPoly (addOne lam)` and `rPoly lam` agree for degrees
`d ≤ lam.parts.count 1`. -/
theorem coeff_rPoly_addOne_eq_of_le {n : ℕ} (lam : n.Partition) {d : ℕ}
    (hd : d ≤ lam.parts.count 1) :
    (rPoly (addOne lam)).coeff d = (rPoly lam).coeff d := by
  have h := Polynomial.X_pow_dvd_iff.mp (X_pow_dvd_rPoly_addOne_sub lam) d (by omega)
  rw [Polynomial.coeff_sub] at h; exact sub_eq_zero.mp h

/-- Coefficients of `rPoly (addOnes k lam)` and `rPoly lam` agree for degrees
`d ≤ lam.parts.count 1`. -/
theorem coeff_rPoly_addOnes_eq_of_le (k : ℕ) {n : ℕ} (lam : n.Partition) {d : ℕ}
    (hd : d ≤ lam.parts.count 1) :
    (rPoly (addOnes k lam)).coeff d = (rPoly lam).coeff d := by
  induction k with
  | zero => rw [addOnes_zero]
  | succ k ih =>
    rw [addOnes_succ, coeff_rPoly_addOne_eq_of_le _ (by rw [count_addOnes_one]; omega), ih]

private theorem coeff_rPoly_addOnes_eq_of_le_of_le {n : ℕ} (lam : n.Partition) {d k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hd : d ≤ k₁ + lam.parts.count 1) :
    (rPoly (addOnes k₂ lam)).coeff d = (rPoly (addOnes k₁ lam)).coeff d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [rPoly_addOnes_add, coeff_rPoly_addOnes_eq_of_le _ _ (by rw [count_addOnes_one]; omega)]

end StabilizationMod

/-! ### Limit Series $R_{\lambda 1^\infty}$ and Convergence -/

section LimitSeries

/-- The limit formal power series $R_{\lambda 1^\infty} \in \mathbb{Z}\llbracket q\rrbracket$. -/
noncomputable def limitRSeries {n : ℕ} (lam : n.Partition) : PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ (rPoly (addOnes d lam)).coeff d

/-- Definitional unfolding of `limitRSeries`. -/
theorem limitRSeries_def {n : ℕ} (lam : n.Partition) :
    limitRSeries lam = PowerSeries.mk fun d ↦ (rPoly (addOnes d lam)).coeff d := rfl

@[simp]
theorem coeff_limitRSeries {n : ℕ} (lam : n.Partition) (d : ℕ) :
    PowerSeries.coeff d (limitRSeries lam) = (rPoly (addOnes d lam)).coeff d := by
  rw [limitRSeries_def, PowerSeries.coeff_mk]

/-- Stabilization of coefficients: for `d ≤ k + lam.parts.count 1`, the `d`-th coefficient of
`limitRSeries lam` equals that of `rPoly (addOnes k lam)`. -/
theorem coeff_limitRSeries_eq_of_le {n : ℕ} (lam : n.Partition) {d k : ℕ}
    (hdk : d ≤ k + lam.parts.count 1) :
    PowerSeries.coeff d (limitRSeries lam) = (rPoly (addOnes k lam)).coeff d := by
  rw [coeff_limitRSeries]
  rcases le_or_gt k d with hkd | hdk_lt
  · exact coeff_rPoly_addOnes_eq_of_le_of_le lam hkd hdk
  · exact (coeff_rPoly_addOnes_eq_of_le_of_le lam hdk_lt.le (by omega)).symm

/-- Eventual constancy of each coefficient of `rPoly (addOnes k lam)` at
`PowerSeries.coeff d (limitRSeries lam)`. -/
theorem eventually_coeff_rPoly_addOnes_eq {n : ℕ} (lam : n.Partition) (d : ℕ) :
    ∀ᶠ k in Filter.atTop,
      (rPoly (addOnes k lam)).coeff d = PowerSeries.coeff d (limitRSeries lam) :=
  Filter.eventually_atTop.mpr ⟨d, fun _ hk ↦ (coeff_limitRSeries_eq_of_le lam (by omega)).symm⟩

section Convergence
open scoped PowerSeries.WithPiTopology

/-- As `k → ∞`, `rPoly (addOnes k lam)` converges in `PowerSeries ℤ` to `limitRSeries lam`. -/
theorem tendsto_rPoly_addOnes {n : ℕ} (lam : n.Partition) :
    Filter.Tendsto (fun k : ℕ ↦ (rPoly (addOnes k lam) : PowerSeries ℤ))
      Filter.atTop (nhds (limitRSeries lam)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := d) fun k hk ↦ ?_
  rw [Polynomial.coeff_coe]; exact (coeff_limitRSeries_eq_of_le lam (by omega)).symm

end Convergence

private theorem limitRSeries_eq_of_parts_eq {m n : ℕ} {lam : m.Partition} {mu : n.Partition}
    (h : lam.parts = mu.parts) : limitRSeries lam = limitRSeries mu := by
  ext d; rw [coeff_limitRSeries, coeff_limitRSeries]
  exact congrArg (fun p : Polynomial ℤ ↦ p.coeff d) (rPoly_eq_of_parts_eq (by simp [h]))

/-- Appending one `1` does not change `limitRSeries`. -/
theorem limitRSeries_addOne {n : ℕ} (lam : n.Partition) :
    limitRSeries (addOne lam) = limitRSeries lam := by
  ext d; rw [coeff_limitRSeries]
  rw [rPoly_eq_of_parts_eq (by simp [Multiset.replicate_succ] :
    (addOnes d (addOne lam)).parts = (addOnes (d + 1) lam).parts)]
  exact (coeff_limitRSeries_eq_of_le lam (by omega)).symm

/-- Appending `k` ones does not change `limitRSeries`. -/
theorem limitRSeries_addOnes (k : ℕ) {n : ℕ} (lam : n.Partition) :
    limitRSeries (addOnes k lam) = limitRSeries lam := by
  induction k with
  | zero => rw [addOnes_zero]
  | succ k ih => rw [addOnes_succ, limitRSeries_addOne, ih]

/-- Two partitions with equal multiplicities for all parts `k ≥ 2` share the same
`limitRSeries`. -/
theorem limitRSeries_eq_of_count_eq {m n : ℕ} {lam : m.Partition} {mu : n.Partition}
    (h : ∀ k, 2 ≤ k → lam.parts.count k = mu.parts.count k) :
    limitRSeries lam = limitRSeries mu := by
  have heq : (addOnes (mu.parts.count 1) lam).parts = (addOnes (lam.parts.count 1) mu).parts := by
    rw [Multiset.ext]; intro k; rcases k with _ | _ | k
    · simp [Nat.Partition.count_parts_zero, Multiset.count_replicate]
    · simp [add_comm]
    · rw [count_addOnes_ne_one _ _ (by omega), count_addOnes_ne_one _ _ (by omega)]
      exact h (k + 2) (by omega)
  rw [← limitRSeries_addOnes (mu.parts.count 1) lam,
    ← limitRSeries_addOnes (lam.parts.count 1) mu]
  exact limitRSeries_eq_of_parts_eq heq

/-- The constant coefficient of `limitRSeries lam` equals `1`. -/
@[simp]
theorem constantCoeff_limitRSeries {n : ℕ} (lam : n.Partition) :
    PowerSeries.constantCoeff (limitRSeries lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_limitRSeries, addOnes_zero,
    coeff_zero_rPoly]

/-- `limitRSeries lam` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_limitRSeries {n : ℕ} (lam : n.Partition) : IsUnit (limitRSeries lam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_limitRSeries]; exact isUnit_one)

/-- Every coefficient of `limitRSeries lam` is nonnegative. -/
theorem coeff_limitRSeries_nonneg {n : ℕ} (lam : n.Partition) (d : ℕ) :
    0 ≤ PowerSeries.coeff d (limitRSeries lam) := by
  rw [coeff_limitRSeries]; exact coeff_rPoly_nonneg _ d

@[simp]
theorem limitRSeries_zero (lam : Nat.Partition 0) : limitRSeries lam = 1 := by
  ext d
  have heq : (addOnes d lam).parts = (TauCeti.Nat.Partition.ones d).parts := by
    simp [Nat.Partition.partition_zero_parts]
  rw [coeff_limitRSeries, rPoly_eq_of_parts_eq heq, (dVal_and_rPoly_ones d).2,
    Polynomial.coeff_one, PowerSeries.coeff_one]

@[simp]
theorem limitRSeries_ones (n : ℕ) : limitRSeries (TauCeti.Nat.Partition.ones n) = 1 := by
  have heq : (TauCeti.Nat.Partition.ones n).parts =
      (addOnes n (Nat.Partition.indiscrete 0)).parts := by simp
  rw [limitRSeries_eq_of_parts_eq heq, limitRSeries_addOnes, limitRSeries_zero]

end LimitSeries

/-! ### Factorials $S_k$, Limit Recursion, and Explicit Limit Formula -/

section LimitFormula

/-- The $q$-factorial power series
$S_k(q) = \prod_{i=1}^k (1 - q^i) \in \mathbb{Z}\llbracket q\rrbracket$. -/
noncomputable def qFactSeries (k : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range k, (1 - PowerSeries.X ^ (i + 1))

/-- Definitional unfolding of `qFactSeries`. -/
theorem qFactSeries_def (k : ℕ) :
    qFactSeries k = ∏ i ∈ Finset.range k, (1 - PowerSeries.X ^ (i + 1)) := rfl

@[simp]
theorem qFactSeries_zero : qFactSeries 0 = 1 := by simp [qFactSeries_def]

/-- Successor recurrence `qFactSeries (k + 1) = qFactSeries k * (1 - PowerSeries.X ^ (k + 1))`. -/
theorem qFactSeries_succ (k : ℕ) :
    qFactSeries (k + 1) = qFactSeries k * (1 - PowerSeries.X ^ (k + 1)) := by
  rw [qFactSeries_def, qFactSeries_def, Finset.prod_range_succ]

@[simp]
theorem constantCoeff_qFactSeries (k : ℕ) : PowerSeries.constantCoeff (qFactSeries k) = 1 := by
  rw [qFactSeries_def, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero i),
    sub_zero]

/-- `qFactSeries k` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_qFactSeries (k : ℕ) : IsUnit (qFactSeries k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qFactSeries]; exact isUnit_one)

/-- Denominator series $(1 - q)^{e(\lambda)} \prod_{k=2}^n S_{\alpha_k}(q)$ for
$R_{\lambda 1^\infty}$. -/
noncomputable def limitDenom {n : ℕ} (lam : n.Partition) : PowerSeries ℤ :=
  (1 - PowerSeries.X) ^ eStat lam * ∏ k ∈ Finset.Icc 2 n, qFactSeries (lam.parts.count k)

/-- Definitional unfolding of `limitDenom`. -/
theorem limitDenom_def {n : ℕ} (lam : n.Partition) :
    limitDenom lam =
      (1 - PowerSeries.X) ^ eStat lam * ∏ k ∈ Finset.Icc 2 n, qFactSeries (lam.parts.count k) :=
  rfl

private theorem limitDenom_eq_of_parts_eq {m n : ℕ} {lam : m.Partition} {mu : n.Partition}
    (h : lam.parts = mu.parts) : limitDenom lam = limitDenom mu := by
  have hmn : m = n := by rw [← lam.parts_sum, ← mu.parts_sum, h]
  subst hmn; exact congrArg limitDenom (Nat.Partition.ext h)

/-- Appending one `1` does not change `limitDenom`. -/
theorem limitDenom_addOne {n : ℕ} (lam : n.Partition) :
    limitDenom (addOne lam) = limitDenom lam := by
  rw [limitDenom_def, limitDenom_def, eStat_addOne]; congr 1
  symm
  refine Finset.prod_subset_one_on_sdiff (Finset.Icc_subset_Icc_right (Nat.le_succ n))
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
    have h0 : lam.parts.count k = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
      have := lam.le_of_mem_parts hmem; omega
    rw [count_addOne_ne_one lam (by omega), h0, qFactSeries_zero]
  · rw [count_addOne_ne_one lam (by have := (Finset.mem_Icc.mp hk).1; omega)]

/-- Appending `k` ones does not change `limitDenom`. -/
theorem limitDenom_addOnes (k : ℕ) {n : ℕ} (lam : n.Partition) :
    limitDenom (addOnes k lam) = limitDenom lam := by
  induction k with
  | zero => rw [addOnes_zero]
  | succ k ih => rw [addOnes_succ, limitDenom_addOne, ih]

/-- Expresses `limitDenom lam` with product range `Finset.Icc 2 lam.largestPart`. -/
theorem limitDenom_eq_prod_largestPart {n : ℕ} (lam : n.Partition) :
    limitDenom lam =
      (1 - PowerSeries.X) ^ eStat lam *
        ∏ k ∈ Finset.Icc 2 lam.largestPart, qFactSeries (lam.parts.count k) := by
  rw [limitDenom_def]; congr 1; symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.Partition.largestPart_le lam))
    fun k hk hnot ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
  have h0 : lam.parts.count k = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
    have := Nat.Partition.le_largestPart_of_mem hmem; have := hnot hk.1; omega
  rw [h0, qFactSeries_zero]

/-- When `1 ∉ lam.parts`, expresses `limitDenom lam` as a product over `sortedCorners lam`. -/
theorem limitDenom_eq_prod_sortedCorners {n : ℕ} (lam : n.Partition) (h1 : 1 ∉ lam.parts) :
    limitDenom lam =
      (1 - PowerSeries.X) ^ eStat lam *
        ∏ r : Fin (sortedCorners lam).length,
          qFactSeries (lam.parts.count ((sortedCorners lam)[r].2 + 1)) := by
  rw [limitDenom_def]; congr 1
  let s : Finset ℕ := (Finset.univ : Finset (Fin (sortedCorners lam).length)).image
    fun r ↦ (sortedCorners lam)[r].2 + 1
  have hprod_img :
      ∏ r : Fin (sortedCorners lam).length,
          qFactSeries (lam.parts.count ((sortedCorners lam)[r].2 + 1)) =
        ∏ k ∈ s, qFactSeries (lam.parts.count k) := by
    symm; refine Finset.prod_image fun r₁ _ r₂ _ heq ↦ Fin.ext ?_
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq' | hlt
    · have := sortedCorners_snd_strictAnti lam r₁.2 r₂.2 hlt
      simp only [Fin.getElem_fin] at heq; omega
    · exact heq'
    · have := sortedCorners_snd_strictAnti lam r₂.2 r₁.2 hlt
      simp only [Fin.getElem_fin] at heq; omega
  have hsub : s ⊆ Finset.Icc 2 n := fun k hk ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
    have hc := mem_sortedCorners.mp (List.getElem_mem r.isLt)
    have hmem := (mem_parts_iff_exists_isCorner lam ((sortedCorners lam)[r].2 + 1)).mpr ⟨_, hc, rfl⟩
    have hne1 : (sortedCorners lam)[r].2 + 1 ≠ 1 := fun h ↦ h1 (h ▸ hmem)
    exact Finset.mem_Icc.mpr ⟨by omega, lam.le_of_mem_parts hmem⟩
  rw [hprod_img]; symm
  refine Finset.prod_subset hsub fun k _ hnot ↦ ?_
  have hcnt : lam.parts.count k = 0 := count_eq_zero_of_notMem_corners lam fun c hc hck ↦ by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
    exact hnot (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, hck⟩)
  rw [hcnt, qFactSeries_zero]

@[simp]
theorem constantCoeff_limitDenom {n : ℕ} (lam : n.Partition) :
    PowerSeries.constantCoeff (limitDenom lam) = 1 := by
  rw [limitDenom_def, map_mul, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero,
    one_pow, one_mul, map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ constantCoeff_qFactSeries _

/-- `limitDenom lam` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_limitDenom {n : ℕ} (lam : n.Partition) : IsUnit (limitDenom lam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_limitDenom]; exact isUnit_one)

private theorem coeff_mul_congr_right {h f g : PowerSeries ℤ} {d : ℕ}
    (hfg : ∀ i ≤ d, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff d (h * f) = PowerSeries.coeff d (h * g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hfg x.2 ((Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_left _ _)]

private theorem coeff_mul_congr_left {f g h : PowerSeries ℤ} {d : ℕ}
    (hfg : ∀ i ≤ d, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff d (f * h) = PowerSeries.coeff d (g * h) := by
  rw [mul_comm f h, mul_comm g h]; exact coeff_mul_congr_right hfg

private theorem coe_finset_sum_polynomial (ι : Type*) (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((∑ i ∈ s, f i : Polynomial ℤ) : PowerSeries ℤ) = ∑ i ∈ s, (f i : PowerSeries ℤ) := by
  ext d; simp only [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]

private theorem isCorner_addOnes_zero {m k : ℕ} (lam : (m + 1).Partition) (hk : 0 < k)
    (h1 : 1 ∉ lam.parts) :
    (YoungDiagram.ofPartition (addOnes k lam)).IsCorner (colLen (addOnes k lam) 0 - 1, 0) := by
  rw [isCorner_iff_colLen]; dsimp only
  rw [colLen_addOnes_zero, colLen_addOnes_pos k lam Nat.one_pos]
  have hdiff := colLen_eq_colLen_succ_add_count lam 0
  rw [zero_add, Multiset.count_eq_zero.mpr h1, add_zero] at hdiff; omega

/-- Limit corner recursion for `limitRSeries lam` when `1 ∉ lam.parts`. -/
theorem one_sub_X_mul_limitRSeries_eq {m : ℕ} (lam : (m + 1).Partition) (h1 : 1 ∉ lam.parts) :
    (1 - PowerSeries.X) * limitRSeries lam =
      (1 - PowerSeries.X) * PowerSeries.X ^ colLen lam 1 * limitRSeries lam +
        ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          PowerSeries.X ^ colLen lam (c.1.2 + 1) *
            (if c.1.2 = 1 then 1 else 1 - PowerSeries.X ^ (lam.parts.count c.1.2 + 1)) *
            limitRSeries (YoungDiagram.mem_corners.mp c.2).erasePartition := by
  ext d
  let mu : (m + (d + 1) + 1).Partition :=
    ⟨(addOnes (d + 1) lam).parts, (addOnes (d + 1) lam).parts_pos,
      by rw [(addOnes (d + 1) lam).parts_sum]; omega⟩
  have hmu_parts : mu.parts = (addOnes (d + 1) lam).parts := rfl
  have hcol_mu : ∀ j, colLen mu j = colLen (addOnes (d + 1) lam) j := fun j ↦ by
    rw [colLen_def, colLen_def, YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
      hmu_parts]
  have hc0_corner : (YoungDiagram.ofPartition mu).IsCorner (colLen mu 0 - 1, 0) := by
    rw [isCorner_iff_colLen, hcol_mu 0, hcol_mu 1]
    exact (isCorner_iff_colLen (addOnes (d + 1) lam) _).mp
      (isCorner_addOnes_zero lam (Nat.succ_pos d) h1)
  let c0 : (YoungDiagram.ofPartition mu).corners :=
    ⟨(colLen mu 0 - 1, 0), YoungDiagram.mem_corners.mpr hc0_corner⟩
  have hrec := congrArg (fun p : Polynomial ℤ ↦ (p : PowerSeries ℤ)) (one_sub_X_mul_rPoly_eq mu)
  rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
    coe_finset_sum_polynomial, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ c0)] at hrec
  have hlhs : PowerSeries.coeff d ((1 - PowerSeries.X) * limitRSeries lam) =
      PowerSeries.coeff d ((1 - PowerSeries.X) * (rPoly mu : PowerSeries ℤ)) :=
    coeff_mul_congr_right fun i hi ↦ by
      rw [Polynomial.coeff_coe, rPoly_eq_of_parts_eq hmu_parts]
      exact coeff_limitRSeries_eq_of_le lam (by omega)
  have hc0_coeff :
      PowerSeries.coeff d ((Polynomial.X ^ colLen mu (c0.1.2 + 1) *
          (1 - Polynomial.X ^ (mu.parts.count c0.1.2 + 1)) *
          rPoly hc0_corner.erasePartition : Polynomial ℤ) : PowerSeries ℤ) =
        PowerSeries.coeff d ((1 - PowerSeries.X) * PowerSeries.X ^ colLen lam 1 *
          limitRSeries lam) := by
    have her0 : rPoly hc0_corner.erasePartition = rPoly (addOnes d lam) :=
      rPoly_eq_of_parts_eq (by
        rw [parts_erasePartition_of_zero hc0_corner rfl, hmu_parts, addOnes_parts, addOnes_parts,
          Multiset.replicate_succ, Multiset.cons_add, Multiset.erase_cons_head])
    rw [show c0.1.2 = 0 from rfl, parts_count_zero_eq_zero, zero_add, pow_one, hcol_mu,
      colLen_addOnes_pos (d + 1) lam Nat.one_pos, her0, mul_comm (Polynomial.X ^ colLen lam 1),
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_X]
    refine (coeff_mul_congr_right fun i hi ↦ ?_).symm
    rw [Polynomial.coeff_coe]; exact coeff_limitRSeries_eq_of_le lam (by omega)
  have hc_pos_of_mem : ∀ c : (YoungDiagram.ofPartition lam).corners, 0 < c.1.2 := fun c ↦ by
    have hmem := (mem_parts_iff_exists_isCorner lam (c.1.2 + 1)).mpr
      ⟨c.1, YoungDiagram.mem_corners.mp c.2, rfl⟩
    by_contra h0; have hz : c.1.2 = 0 := by omega
    rw [hz, zero_add] at hmem; exact h1 hmem
  have hcorner_mu : ∀ c : (YoungDiagram.ofPartition lam).corners,
      (YoungDiagram.ofPartition mu).IsCorner c.1 := fun c ↦ by
    rw [isCorner_iff_colLen, hcol_mu, hcol_mu, colLen_addOnes_pos _ _ (hc_pos_of_mem c),
      colLen_addOnes_pos _ _ (Nat.succ_pos _)]
    exact (isCorner_iff_colLen lam c.1).mp (YoungDiagram.mem_corners.mp c.2)
  have hbij :
      ∑ c ∈ (YoungDiagram.ofPartition mu).corners.attach.erase c0,
          ((Polynomial.X ^ colLen mu (c.1.2 + 1) * (1 - Polynomial.X ^ (mu.parts.count c.1.2 + 1)) *
            rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition : Polynomial ℤ) :
            PowerSeries ℤ) =
        ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          ((Polynomial.X ^ colLen mu (c.1.2 + 1) * (1 - Polynomial.X ^ (mu.parts.count c.1.2 + 1)) *
            rPoly (hcorner_mu c).erasePartition : Polynomial ℤ) : PowerSeries ℤ) := by
    symm; refine Finset.sum_bij (fun c _ ↦ ⟨c.1, YoungDiagram.mem_corners.mpr (hcorner_mu c)⟩)
      (fun c _ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
        have h2 := congrArg (fun x : (YoungDiagram.ofPartition mu).corners ↦ x.1.2) heq
        have := hc_pos_of_mem c; dsimp only [c0] at h2; omega, Finset.mem_attach _ _⟩)
      (fun _ _ _ _ h ↦
        Subtype.ext (congrArg (fun x : (YoungDiagram.ofPartition mu).corners ↦ x.1) h))
      (fun c' hc' ↦ by
        have hc'_mu := YoungDiagram.mem_corners.mp c'.2
        have hc'2 : c'.1.2 ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hc').1 (Subtype.ext (by
          ext <;> [dsimp only [c0]; exact hz]
          rw [((isCorner_iff_colLen mu c'.1).mp hc'_mu).2.1, hz]))
        have hc'_lam : (YoungDiagram.ofPartition lam).IsCorner c'.1 := by
          rw [isCorner_iff_colLen]
          have := (isCorner_iff_colLen mu c'.1).mp hc'_mu
          rwa [hcol_mu, hcol_mu, colLen_addOnes_pos _ _ (Nat.pos_of_ne_zero hc'2),
            colLen_addOnes_pos _ _ (Nat.succ_pos _)] at this
        exact ⟨⟨c'.1, YoungDiagram.mem_corners.mpr hc'_lam⟩, Finset.mem_attach _ _,
          Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_eq :
      PowerSeries.coeff d (∑ c ∈ (YoungDiagram.ofPartition mu).corners.attach.erase c0,
          ((Polynomial.X ^ colLen mu (c.1.2 + 1) * (1 - Polynomial.X ^ (mu.parts.count c.1.2 + 1)) *
            rPoly (YoungDiagram.mem_corners.mp c.2).erasePartition : Polynomial ℤ) :
            PowerSeries ℤ)) =
        PowerSeries.coeff d (∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          PowerSeries.X ^ colLen lam (c.1.2 + 1) *
            (if c.1.2 = 1 then 1 else 1 - PowerSeries.X ^ (lam.parts.count c.1.2 + 1)) *
            limitRSeries (YoungDiagram.mem_corners.mp c.2).erasePartition) := by
    rw [hbij, map_sum, map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_lam := YoungDiagram.mem_corners.mp c.2
    have hcnt_pos : 0 < lam.parts.count (c.1.2 + 1) :=
      Multiset.count_pos.mpr ((mem_parts_iff_exists_isCorner lam _).mpr ⟨c.1, hc_lam, rfl⟩)
    have her :
        rPoly (hcorner_mu c).erasePartition = rPoly (addOnes (d + 1) hc_lam.erasePartition) :=
      rPoly_eq_of_parts_eq (by
        rw [parts_erasePartition_of_pos (hcorner_mu c) (hc_pos_of_mem c), hmu_parts, addOnes_parts,
          addOnes_parts, parts_erasePartition_of_pos hc_lam (hc_pos_of_mem c), Multiset.ext]
        intro j
        simp only [Multiset.count_cons, Multiset.count_add, count_erase_nat,
          Multiset.count_replicate]
        split_ifs <;> omega)
    rw [hcol_mu, colLen_addOnes_pos (d + 1) lam (Nat.succ_pos c.1.2), her, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_X]
    refine Eq.trans (coeff_mul_congr_right fun i hi ↦ ?_) (coeff_mul_congr_left fun i hi ↦ ?_)
    · rw [Polynomial.coeff_coe]
      exact (coeff_limitRSeries_eq_of_le hc_lam.erasePartition (by omega)).symm
    · refine coeff_mul_congr_right fun i hi ↦ ?_
      by_cases hc1 : c.1.2 = 1
      · rw [ite_eq_left hc1, hc1, hmu_parts, count_addOnes_one, Multiset.count_eq_zero.mpr h1,
          zero_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
        have hlt : i < d + 1 + 1 := by omega
        simp [hlt.ne]
      · rw [ite_eq_right hc1, hmu_parts, count_addOnes_ne_one _ _ hc1]
  have hrec_d := congrArg (PowerSeries.coeff d) hrec
  rw [map_add] at hrec_d; rw [hlhs, hrec_d, map_add, hc0_coeff, hsum_eq]

private theorem limitDenom_erasePartition_pos {m : ℕ} {lam : (m + 1).Partition} {c : ℕ × ℕ}
    (hc : (YoungDiagram.ofPartition lam).IsCorner c) (hc2 : 0 < c.2) :
    limitDenom lam * (if c.2 = 1 then 1 else 1 - PowerSeries.X ^ (lam.parts.count c.2 + 1)) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ lam.parts.count (c.2 + 1)) *
        limitDenom hc.erasePartition := by
  have he : eStat lam = eStat hc.erasePartition + 1 := (eStat_erasePartition_of_pos hc hc2).symm
  have hmem := (mem_parts_iff_exists_isCorner lam (c.2 + 1)).mpr ⟨c, hc, rfl⟩
  have hcnt_pos : 0 < lam.parts.count (c.2 + 1) := Multiset.count_pos.mpr hmem
  have hmem_Icc : c.2 + 1 ∈ Finset.Icc 2 (m + 1) :=
    Finset.mem_Icc.mpr ⟨by omega, lam.le_of_mem_parts hmem⟩
  have hprod_er :
      ∏ k ∈ Finset.Icc 2 m, qFactSeries (hc.erasePartition.parts.count k) =
        ∏ k ∈ Finset.Icc 2 (m + 1), qFactSeries (hc.erasePartition.parts.count k) := by
    refine Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.le_succ m)) fun k hk hnot ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
    have hk_eq : k = m + 1 := by have := hnot hk.1; omega
    subst hk_eq
    have h0 : hc.erasePartition.parts.count (m + 1) = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
      have := hc.erasePartition.le_of_mem_parts hm; omega
    rw [h0, qFactSeries_zero]
  rw [limitDenom_def, limitDenom_def, he, pow_succ, hprod_er,
    ← Finset.mul_prod_erase _ _ hmem_Icc,
    ← Finset.mul_prod_erase (Finset.Icc 2 (m + 1))
      (fun k ↦ qFactSeries (hc.erasePartition.parts.count k)) hmem_Icc,
    count_erasePartition_self hc,
    show qFactSeries (lam.parts.count (c.2 + 1)) =
      qFactSeries (lam.parts.count (c.2 + 1) - 1) *
        (1 - PowerSeries.X ^ lam.parts.count (c.2 + 1)) by
      have := qFactSeries_succ (lam.parts.count (c.2 + 1) - 1)
      rwa [Nat.sub_add_cancel hcnt_pos] at this]
  by_cases hc1 : c.2 = 1
  · have hrest :
        ∏ k ∈ (Finset.Icc 2 (m + 1)).erase (c.2 + 1), qFactSeries (lam.parts.count k) =
          ∏ k ∈ (Finset.Icc 2 (m + 1)).erase (c.2 + 1),
            qFactSeries (hc.erasePartition.parts.count k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        obtain ⟨hne, hk_icc⟩ := Finset.mem_erase.mp hk
        rw [count_erasePartition_of_ne hc hne (by have := (Finset.mem_Icc.mp hk_icc).1; omega)]
    rw [ite_eq_left hc1, hrest]; ring
  · have hmem2 : c.2 ∈ (Finset.Icc 2 (m + 1)).erase (c.2 + 1) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by
        have := lam.le_of_mem_parts hmem; omega⟩⟩
    rw [← Finset.mul_prod_erase _ _ hmem2,
      ← Finset.mul_prod_erase ((Finset.Icc 2 (m + 1)).erase (c.2 + 1))
        (fun k ↦ qFactSeries (hc.erasePartition.parts.count k)) hmem2,
      count_erasePartition_pred hc hc2, qFactSeries_succ]
    have hrest :
        ∏ k ∈ ((Finset.Icc 2 (m + 1)).erase (c.2 + 1)).erase c.2, qFactSeries (lam.parts.count k) =
          ∏ k ∈ ((Finset.Icc 2 (m + 1)).erase (c.2 + 1)).erase c.2,
            qFactSeries (hc.erasePartition.parts.count k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        obtain ⟨hne2, hk'⟩ := Finset.mem_erase.mp hk
        rw [count_erasePartition_of_ne hc (Finset.mem_erase.mp hk').1 hne2]
    rw [ite_eq_right hc1, hrest]; ring

private theorem sum_corners_telescope {m : ℕ} (lam : (m + 1).Partition) (h1 : 1 ∉ lam.parts) :
    ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        (PowerSeries.X ^ colLen lam (c.1.2 + 1) - PowerSeries.X ^ colLen lam c.1.2 :
          PowerSeries ℤ) =
      1 - PowerSeries.X ^ colLen lam 1 := by
  have hlen : 0 < (sortedCorners lam).length := length_sortedCorners_pos lam (Nat.succ_pos m)
  have hbij :
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
          (PowerSeries.X ^ colLen lam (c.1.2 + 1) - PowerSeries.X ^ colLen lam c.1.2 :
            PowerSeries ℤ) =
        ∑ r : Fin (sortedCorners lam).length,
          (PowerSeries.X ^ colLen lam ((sortedCorners lam)[r].2 + 1) -
            PowerSeries.X ^ colLen lam (sortedCorners lam)[r].2 : PowerSeries ℤ) := by
    symm; refine Finset.sum_bij (fun r _ ↦ ⟨(sortedCorners lam)[r],
      YoungDiagram.mem_corners.mpr (mem_sortedCorners.mp (List.getElem_mem r.isLt))⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff (sortedCorners_nodup lam)).mp
        (congrArg Subtype.val h)))
      (fun c _ ↦ by
        obtain ⟨r, hr, hrc⟩ :=
          List.getElem_of_mem (mem_sortedCorners.mpr (YoungDiagram.mem_corners.mp c.2))
        exact ⟨⟨r, hr⟩, Finset.mem_univ _, Subtype.ext hrc⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_fin_eq_sum_range]
  have htel : ∀ k (hk : k < (sortedCorners lam).length),
      ∑ r ∈ Finset.range (k + 1),
          (if hr : r < (sortedCorners lam).length then
            (PowerSeries.X ^ colLen lam ((sortedCorners lam)[r].2 + 1) -
              PowerSeries.X ^ colLen lam (sortedCorners lam)[r].2 : PowerSeries ℤ)
          else 0) =
        1 - PowerSeries.X ^ colLen lam (sortedCorners lam)[k].2 := by
    intro k; induction k with
    | zero =>
      intro hk
      rw [Finset.sum_range_one, dite_eq_left hk, colLen_head_succ_eq_zero lam (Nat.succ_pos m),
        pow_zero]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hk), dite_eq_left hk,
        colLen_succ_sortedCorners lam hk]
      ring
  have hlast := htel ((sortedCorners lam).length - 1) (Nat.sub_lt hlen Nat.one_pos)
  rw [Nat.sub_add_cancel hlen] at hlast
  simp only [Fin.getElem_fin]
  rw [hlast]; congr 2
  have hge1 : 1 ≤ (sortedCorners lam)[(sortedCorners lam).length - 1].2 := by
    have hc := mem_sortedCorners.mp (List.getElem_mem (Nat.sub_lt hlen Nat.one_pos))
    have hmem := (mem_parts_iff_exists_isCorner lam _).mpr ⟨_, hc, rfl⟩
    by_contra h0; have hz : (sortedCorners lam)[(sortedCorners lam).length - 1].2 = 0 := by omega
    rw [hz, zero_add] at hmem; exact h1 hmem
  have hcol_const : ∀ j, 1 ≤ j → j ≤ (sortedCorners lam)[(sortedCorners lam).length - 1].2 →
      colLen lam j = colLen lam 1 := by
    intro j hj1 hj2; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    induction d with
    | zero => rfl
    | succ d ihd =>
      have hcol := colLen_eq_colLen_succ_add_count lam (d + 1)
      have hcnt : lam.parts.count (d + 2) = 0 :=
          count_eq_zero_of_notMem_corners lam fun c hc hce ↦ by
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
        rcases eq_or_lt_of_le (show r ≤ (sortedCorners lam).length - 1 by omega) with rfl | hlt
        · omega
        · have := sortedCorners_snd_strictAnti lam hr (Nat.sub_lt hlen Nat.one_pos) hlt; omega
      rw [hcnt, add_zero] at hcol; rw [← hcol, ihd (by omega) (by omega)]
  exact hcol_const _ hge1 le_rfl

/-- **Explicit product formula for $R_{\lambda 1^\infty}$**: unconditionally for every partition
`lam : n.Partition`, `limitDenom lam * limitRSeries lam = 1` in `PowerSeries ℤ`. -/
theorem limitDenom_mul_limitRSeries :
    ∀ {n : ℕ} (lam : n.Partition), limitDenom lam * limitRSeries lam = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lam
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have he0 : eStat lam = 0 := by rw [eStat_def]; omega
      rw [limitDenom_def, he0, pow_zero, Finset.Icc_eq_empty (by decide), Finset.prod_empty,
        mul_one, limitRSeries_zero, mul_one]
    · by_cases h1 : 1 ∈ lam.parts
      · let k := lam.parts.count 1
        have hk_pos : 0 < k := Multiset.count_pos.mpr h1
        let mu_parts := lam.parts.filter (· ≠ 1)
        have hsum_parts : lam.parts.sum = mu_parts.sum + k := by
          have hsplit : lam.parts = lam.parts.filter (· ≠ 1) + lam.parts.filter (· = 1) := by
            rw [Multiset.ext]; intro a; simp only [Multiset.count_add, Multiset.count_filter]
            split_ifs <;> omega
          conv_lhs => rw [hsplit, Multiset.sum_add]
          rw [Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul, mul_one]
        let mu : (n - k).Partition :=
          { parts := mu_parts
            parts_pos := fun hx ↦ lam.parts_pos (Multiset.mem_filter.mp hx).1
            parts_sum := by have := lam.parts_sum; omega }
        have hlam_eq : lam.parts = (addOnes k mu).parts := by
          rw [addOnes_parts, Multiset.ext]; intro a
          by_cases ha : a = 1
          · subst ha; simp [mu, mu_parts, k]
          · simp only [mu, mu_parts, Multiset.count_add, Multiset.count_replicate,
              Multiset.count_filter, ite_eq_right (Ne.symm ha), ite_eq_left ha, zero_add]
        rw [limitDenom_eq_of_parts_eq hlam_eq, limitRSeries_eq_of_parts_eq hlam_eq,
          limitDenom_addOnes, limitRSeries_addOnes]
        exact ih (n - k) (by omega) mu
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        have hrec := congrArg (limitDenom lam * ·) (one_sub_X_mul_limitRSeries_eq lam h1)
        rw [mul_add, Finset.mul_sum] at hrec
        have hterm :
            ∀ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
              limitDenom lam * (PowerSeries.X ^ colLen lam (c.1.2 + 1) *
                  (if c.1.2 = 1 then 1 else 1 - PowerSeries.X ^ (lam.parts.count c.1.2 + 1)) *
                  limitRSeries (YoungDiagram.mem_corners.mp c.2).erasePartition) =
                (1 - PowerSeries.X) *
                  (PowerSeries.X ^ colLen lam (c.1.2 + 1) - PowerSeries.X ^ colLen lam c.1.2) := by
          intro c _
          have hc := YoungDiagram.mem_corners.mp c.2
          have hc2_pos : 0 < c.1.2 := by
            have hmem := (mem_parts_iff_exists_isCorner lam (c.1.2 + 1)).mpr ⟨c.1, hc, rfl⟩
            by_contra h0; have hz : c.1.2 = 0 := by omega
            rw [hz, zero_add] at hmem; exact h1 hmem
          have hden := limitDenom_erasePartition_pos hc hc2_pos
          have hih := ih m (Nat.lt_succ_self m) hc.erasePartition
          have hcol := colLen_eq_colLen_succ_add_count lam c.1.2
          calc
            limitDenom lam * (PowerSeries.X ^ colLen lam (c.1.2 + 1) *
                (if c.1.2 = 1 then 1 else 1 - PowerSeries.X ^ (lam.parts.count c.1.2 + 1)) *
                limitRSeries hc.erasePartition)
              = PowerSeries.X ^ colLen lam (c.1.2 + 1) *
                  (limitDenom lam *
                    (if c.1.2 = 1 then 1 else 1 - PowerSeries.X ^ (lam.parts.count c.1.2 + 1))) *
                  limitRSeries hc.erasePartition := by ring
            _ = PowerSeries.X ^ colLen lam (c.1.2 + 1) *
                  ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ lam.parts.count (c.1.2 + 1)) *
                    limitDenom hc.erasePartition) * limitRSeries hc.erasePartition := by rw [hden]
            _ = (1 - PowerSeries.X) * (PowerSeries.X ^ colLen lam (c.1.2 + 1) *
                  (1 - PowerSeries.X ^ lam.parts.count (c.1.2 + 1))) *
                  (limitDenom hc.erasePartition * limitRSeries hc.erasePartition) := by ring
            _ = (1 - PowerSeries.X) * (PowerSeries.X ^ colLen lam (c.1.2 + 1) -
                  PowerSeries.X ^ colLen lam c.1.2) := by
                rw [hih, mul_one, mul_sub, mul_one, ← pow_add, ← hcol]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_corners_telescope lam h1] at hrec
        have hcol1_pos : 0 < colLen lam 1 := by
          rw [colLen_pos_iff]
          have hmem := lam.largestPart_mem_parts (Nat.succ_pos m)
          have hpos := lam.largestPart_pos (Nat.succ_pos m)
          have hne1 : lam.largestPart ≠ 1 := fun h ↦ h1 (h ▸ hmem)
          omega
        have hunit1 : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
        have hunit2 : IsUnit (1 - PowerSeries.X ^ colLen lam 1 : PowerSeries ℤ) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [zero_pow hcol1_pos.ne'])
        have heq :
            (1 - PowerSeries.X) * (1 - PowerSeries.X ^ colLen lam 1) *
                (limitDenom lam * limitRSeries lam) =
              (1 - PowerSeries.X) * (1 - PowerSeries.X ^ colLen lam 1) * 1 := by
          calc
            (1 - PowerSeries.X) * (1 - PowerSeries.X ^ colLen lam 1) *
                (limitDenom lam * limitRSeries lam)
              = limitDenom lam * ((1 - PowerSeries.X) * limitRSeries lam) -
                  limitDenom lam * ((1 - PowerSeries.X) * PowerSeries.X ^ colLen lam 1 *
                    limitRSeries lam) := by ring
            _ = (1 - PowerSeries.X) * (1 - PowerSeries.X ^ colLen lam 1) * 1 := by
                rw [hrec]; ring
        exact (hunit1.mul hunit2).mul_left_cancel heq

/-- Expresses `limitRSeries lam` as `Ring.inverse (limitDenom lam)` in `PowerSeries ℤ`. -/
theorem limitRSeries_eq_ringInverse_limitDenom {n : ℕ} (lam : n.Partition) :
    limitRSeries lam = Ring.inverse (limitDenom lam) := by
  calc
    limitRSeries lam = 1 * limitRSeries lam := (one_mul _).symm
    _ = (Ring.inverse (limitDenom lam) * limitDenom lam) * limitRSeries lam := by
        rw [Ring.inverse_mul_cancel _ (isUnit_limitDenom lam)]
    _ = Ring.inverse (limitDenom lam) * (limitDenom lam * limitRSeries lam) := by rw [mul_assoc]
    _ = Ring.inverse (limitDenom lam) := by rw [limitDenom_mul_limitRSeries lam, mul_one]

/-- Expresses `limitRSeries lam` in `PowerSeries ℚ` as the inverse of `limitDenom lam`. -/
theorem limitRSeriesRat_eq_inv {n : ℕ} (lam : n.Partition) :
    PowerSeries.map (Int.castRingHom ℚ) (limitRSeries lam) =
      (PowerSeries.map (Int.castRingHom ℚ) (limitDenom lam))⁻¹ := by
  have hcc :
      PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) (limitDenom lam)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_limitDenom]
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hcc, mul_comm, ← map_mul, limitDenom_mul_limitRSeries,
    map_one]

/-- Corner-indexed form of the explicit product formula when `1 ∉ lam.parts`. -/
theorem limitDenom_sortedCorners_mul_limitRSeries {n : ℕ} (lam : n.Partition)
    (h1 : 1 ∉ lam.parts) :
    ((1 - PowerSeries.X) ^ eStat lam *
      ∏ r : Fin (sortedCorners lam).length,
        qFactSeries (lam.parts.count ((sortedCorners lam)[r].2 + 1))) *
      limitRSeries lam = 1 := by
  rw [← limitDenom_eq_prod_sortedCorners lam h1]; exact limitDenom_mul_limitRSeries lam

end LimitFormula

/-! ### Section 6 Examples and Erratum 7 -/

section Examples

private theorem coeff_one_mul (f g : PowerSeries ℤ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private theorem coeff_one_one_sub_X_pow :
    ∀ k : ℕ, PowerSeries.coeff 1 ((1 - PowerSeries.X : PowerSeries ℤ) ^ k) = -(k : ℤ)
  | 0 => by simp
  | k + 1 => by
    have h0 : PowerSeries.coeff 0 ((1 - PowerSeries.X : PowerSeries ℤ) ^ k) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, one_pow]
    rw [pow_succ, coeff_one_mul, h0, coeff_one_one_sub_X_pow k]; simp

/-- First example (strictly decreasing parts greater than `1`). -/
theorem limitDenom_ofSums_strictAnti (l : List ℕ) (hs : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 1 < x) :
    limitDenom (Nat.Partition.ofSums l.sum ↑l (by simp)) = (1 - PowerSeries.X) ^ l.sum := by
  set lam := Nat.Partition.ofSums l.sum ↑l (by simp)
  have hparts : lam.parts = ↑l :=
    (Nat.Partition.ofSums_parts l.sum ↑l (by simp)).trans
      (Multiset.filter_eq_self.mpr fun x hx ↦ by
        have := hpos x (Multiset.mem_coe.mp hx); omega)
  have hnodup : l.Nodup := hs.imp ne_of_gt
  have hcard : lam.parts.card = l.length := by rw [hparts, Multiset.coe_card]
  have hle : l.length ≤ l.sum := hcard ▸ lam.card_parts_le
  have hsub : l.toFinset ⊆ Finset.Icc 2 l.sum := fun x hx ↦ by
    have hm := List.mem_toFinset.mp hx; exact Finset.mem_Icc.mpr ⟨hpos x hm, List.le_sum_of_mem hm⟩
  have hprod :
      ∏ k ∈ Finset.Icc 2 l.sum, qFactSeries (lam.parts.count k) =
        (1 - PowerSeries.X) ^ l.length := by
    rw [← Finset.prod_subset hsub fun k _ hk ↦ by
      have h0 : lam.parts.count k = 0 := by
        rw [hparts, Multiset.coe_count]
        exact List.count_eq_zero.mpr fun hm ↦ hk (List.mem_toFinset.mpr hm)
      rw [h0, qFactSeries_zero]]
    have hcongr :
        ∏ k ∈ l.toFinset, qFactSeries (lam.parts.count k) =
          ∏ _k ∈ l.toFinset, (1 - PowerSeries.X) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have h1 : lam.parts.count k = 1 := by
        rw [hparts, Multiset.coe_count, hnodup.count, ite_eq_left (List.mem_toFinset.mp hk)]
      rw [h1, qFactSeries_def, Finset.range_one, Finset.prod_singleton, zero_add, pow_one]
    rw [hcongr, Finset.prod_const, List.toFinset_card_of_nodup hnodup]
  rw [limitDenom_def, eStat_def, hcard, hprod, ← pow_add, Nat.sub_add_cancel hle]

/-- `Ring.inverse` form of the first example for strictly decreasing parts greater than `1`. -/
theorem limitRSeries_ofSums_strictAnti (l : List ℕ) (hs : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 1 < x) :
    limitRSeries (Nat.Partition.ofSums l.sum ↑l (by simp)) =
      Ring.inverse ((1 - PowerSeries.X) ^ l.sum) := by
  rw [limitRSeries_eq_ringInverse_limitDenom, limitDenom_ofSums_strictAnti l hs hpos]

/-- `PowerSeries ℚ` inverse form of the first example. -/
theorem limitRSeriesRat_ofSums_strictAnti (l : List ℕ) (hs : l.Pairwise (· > ·))
    (hpos : ∀ x ∈ l, 1 < x) :
    PowerSeries.map (Int.castRingHom ℚ) (limitRSeries (Nat.Partition.ofSums l.sum ↑l (by simp))) =
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ l.sum)⁻¹ := by
  rw [limitRSeriesRat_eq_inv, limitDenom_ofSums_strictAnti l hs hpos]; simp [PowerSeries.map_X]

/-- The rectangular partition $N^k \vdash k N$ consisting of `k` copies of `N` (for `0 < N`). -/
def replicatePart (k N : ℕ) (hN : 0 < N) : (k * N).Partition where
  parts := Multiset.replicate k N
  parts_pos := fun ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ hN
  parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul]

/-- Definitional unfolding of `replicatePart`. -/
theorem replicatePart_def (k N : ℕ) (hN : 0 < N) :
    replicatePart k N hN =
      { parts := Multiset.replicate k N
        parts_pos := fun ha ↦ (Multiset.mem_replicate.mp ha).2 ▸ hN
        parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul] } := rfl

@[simp]
theorem replicatePart_parts (k N : ℕ) (hN : 0 < N) :
    (replicatePart k N hN).parts = Multiset.replicate k N := rfl

/-- Repaired second example ($N^k 1^\infty$ for `1 ≤ k`, `2 ≤ N`):
`limitDenom (replicatePart k N _) = (1 - X) ^ (k * (N - 1) + 1) * ∏ j ∈ Icc 2 k, (1 - X ^ j)`. -/
theorem limitDenom_replicatePart {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    limitDenom (replicatePart k N (by omega)) =
      (1 - PowerSeries.X) ^ (k * (N - 1) + 1) *
        ∏ j ∈ Finset.Icc 2 k, (1 - PowerSeries.X ^ j) := by
  let lam := replicatePart k N (by omega)
  have he : eStat lam = k * (N - 1) := by
    rw [eStat_def, replicatePart_parts, Multiset.card_replicate, Nat.mul_sub_left_distrib, mul_one]
  have hprod :
      ∏ j ∈ Finset.Icc 2 (k * N), qFactSeries (lam.parts.count j) = qFactSeries k := by
    rw [Finset.prod_eq_single N]
    · simp [lam]
    · intro j _ hne
      have h0 : lam.parts.count j = 0 := by simp [lam, Multiset.count_replicate, hne.symm]
      rw [h0, qFactSeries_zero]
    · intro habs; exact absurd (Finset.mem_Icc.mpr ⟨hN, Nat.le_mul_of_pos_left N hk⟩) habs
  have hq :
      qFactSeries k = (1 - PowerSeries.X) * ∏ j ∈ Finset.Icc 2 k, (1 - PowerSeries.X ^ j) := by
    rw [qFactSeries_def, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hk,
      zero_add, pow_one]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; exact ⟨j - 1, by omega, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [limitDenom_def, he, hprod, hq, pow_add, pow_one]; ring

/-- `Ring.inverse` form of the repaired second example (`replicatePart k N`). -/
theorem limitRSeries_replicatePart {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    limitRSeries (replicatePart k N (by omega)) =
      Ring.inverse
        ((1 - PowerSeries.X) ^ (k * (N - 1) + 1) *
          ∏ j ∈ Finset.Icc 2 k, (1 - PowerSeries.X ^ j)) := by
  rw [limitRSeries_eq_ringInverse_limitDenom, limitDenom_replicatePart hk hN]

/-- `PowerSeries ℚ` inverse form of the repaired second example (`replicatePart k N`). -/
theorem limitRSeriesRat_replicatePart {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    PowerSeries.map (Int.castRingHom ℚ) (limitRSeries (replicatePart k N (by omega))) =
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ (k * (N - 1) + 1) *
        ∏ j ∈ Finset.Icc 2 k, (1 - PowerSeries.X ^ j))⁻¹ := by
  rw [limitRSeriesRat_eq_inv, limitDenom_replicatePart hk hN]; simp [PowerSeries.map_X]

/-- **Erratum 7**: At `N = 3, k = 2` (`replicatePart 2 3`), the printed denominator
`(1 - X) ^ (3 * (2 - 1) + 1) * (1 - X ^ 2) = (1 - X) ^ 4 * (1 - X ^ 2)` does not invert
`limitRSeries lam` in either `PowerSeries ℤ` or `PowerSeries ℚ`. -/
theorem erratum_bullet2_three_sq :
    let lam : (2 * 3).Partition := replicatePart 2 3 (by decide)
    let printedDenom : PowerSeries ℤ :=
      (1 - PowerSeries.X) ^ (3 * (2 - 1) + 1) * (1 - PowerSeries.X ^ 2)
    printedDenom * limitRSeries lam ≠ 1 ∧
      PowerSeries.map (Int.castRingHom ℚ) (limitRSeries lam) ≠
        (PowerSeries.map (Int.castRingHom ℚ) printedDenom)⁻¹ := by
  intro lam printedDenom
  have hden : limitDenom lam = (1 - PowerSeries.X) ^ 5 * (1 - PowerSeries.X ^ 2) := by
    simpa [lam] using limitDenom_replicatePart (k := 2) (N := 3) (by decide) (by decide)
  have hcoeff : ∀ m : ℕ,
      PowerSeries.coeff 1 ((1 - PowerSeries.X : PowerSeries ℤ) ^ m * (1 - PowerSeries.X ^ 2)) =
        -(m : ℤ) := fun m ↦ by
    have h0 : PowerSeries.coeff 0 ((1 - PowerSeries.X : PowerSeries ℤ) ^ m) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_sub, map_one,
        PowerSeries.constantCoeff_X, sub_zero, one_pow]
    rw [coeff_one_mul, h0, coeff_one_one_sub_X_pow m]
    simp [PowerSeries.coeff_X_pow]
  have hneZ : printedDenom * limitRSeries lam ≠ 1 := by
    intro h
    have heq : printedDenom = limitDenom lam := by
      calc
        printedDenom = printedDenom * (limitRSeries lam * limitDenom lam) := by
            rw [mul_comm (limitRSeries lam), limitDenom_mul_limitRSeries, mul_one]
        _ = (printedDenom * limitRSeries lam) * limitDenom lam := by ring
        _ = limitDenom lam := by rw [h, one_mul]
    have hc := congrArg (PowerSeries.coeff 1) heq
    dsimp only [printedDenom] at hc
    rw [hden, show 3 * (2 - 1) + 1 = 4 from rfl, hcoeff 4, hcoeff 5] at hc; omega
  have hneQ :
      PowerSeries.map (Int.castRingHom ℚ) (limitRSeries lam) ≠
        (PowerSeries.map (Int.castRingHom ℚ) printedDenom)⁻¹ := by
    intro h
    have hcc :
        PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) printedDenom) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [printedDenom]
    rw [PowerSeries.eq_inv_iff_mul_eq_one hcc, mul_comm, ← map_mul,
      ← map_one (PowerSeries.map (Int.castRingHom ℚ))] at h
    exact hneZ (PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective h)
  exact ⟨hneZ, hneQ⟩

/-- The multiset of parts $N^2 (N - 1)^2 \cdots 2^2$ for the third example. -/
def staircaseSqParts (N : ℕ) : Multiset ℕ :=
  ∑ j ∈ Finset.Icc 2 N, Multiset.replicate 2 j

/-- Definitional unfolding of `staircaseSqParts`. -/
theorem staircaseSqParts_def (N : ℕ) :
    staircaseSqParts N = ∑ j ∈ Finset.Icc 2 N, Multiset.replicate 2 j := rfl

/-- Multiplicity of `k` in `staircaseSqParts N`. -/
theorem count_staircaseSqParts (N k : ℕ) :
    (staircaseSqParts N).count k = if k ∈ Finset.Icc 2 N then 2 else 0 := by
  rw [staircaseSqParts_def, Multiset.count_sum']
  by_cases hk : k ∈ Finset.Icc 2 N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro habs; exact absurd hk habs
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro j hj; have hne : k ≠ j := fun h ↦ hk (h ▸ hj); simp [hne]

/-- Sum of `staircaseSqParts N` equals `N ^ 2 + N - 2`. -/
theorem sum_staircaseSqParts (N : ℕ) : (staircaseSqParts N).sum = N ^ 2 + N - 2 := by
  induction N with
  | zero => simp [staircaseSqParts_def]
  | succ N ih =>
    rcases N with _ | N
    · simp [staircaseSqParts_def]
    · rw [staircaseSqParts_def, Finset.sum_Icc_succ_top (by omega), Multiset.sum_add,
        ← staircaseSqParts_def, ih, Multiset.sum_replicate, smul_eq_mul]
      have hge : 2 ≤ (N + 1) ^ 2 + (N + 1) := by nlinarith
      have hsq : (N + 1 + 1) ^ 2 + (N + 1 + 1) = (N + 1) ^ 2 + (N + 1) + 2 * (N + 1 + 1) := by
        ring
      omega

private theorem card_staircaseSqParts {N : ℕ} (hN : 1 ≤ N) :
    (staircaseSqParts N).card = 2 * (N - 1) := by
  rw [staircaseSqParts_def, Multiset.card_sum]
  simp only [Multiset.card_replicate, Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega

/-- The staircase-squared partition $N^2 (N - 1)^2 \cdots 2^2 \vdash N^2 + N - 2$. -/
def staircaseSqPart (N : ℕ) : (N ^ 2 + N - 2).Partition where
  parts := staircaseSqParts N
  parts_pos := fun ha ↦ by
    have hpos : 0 < (staircaseSqParts N).count _ := Multiset.count_pos.mpr ha
    rw [count_staircaseSqParts] at hpos
    split_ifs at hpos with hmem
    · exact lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hmem).1
    · omega
  parts_sum := sum_staircaseSqParts N

/-- Definitional unfolding of `staircaseSqPart`. -/
theorem staircaseSqPart_def (N : ℕ) :
    staircaseSqPart N =
      { parts := staircaseSqParts N
        parts_pos := fun ha ↦ by
          have hpos : 0 < (staircaseSqParts N).count _ := Multiset.count_pos.mpr ha
          rw [count_staircaseSqParts] at hpos
          split_ifs at hpos with hmem <;>
            [exact lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hmem).1; omega]
        parts_sum := sum_staircaseSqParts N } := rfl

@[simp]
theorem staircaseSqPart_parts (N : ℕ) :
    (staircaseSqPart N).parts = staircaseSqParts N := rfl

/-- Third example ($N^2 (N - 1)^2 \cdots 2^2 1^\infty$ for `1 ≤ N`):
`limitDenom (staircaseSqPart N) = (1 - X) ^ (N ^ 2 - 1) * (1 - X ^ 2) ^ (N - 1)`. -/
theorem limitDenom_staircaseSqPart {N : ℕ} (hN : 1 ≤ N) :
    limitDenom (staircaseSqPart N) =
      (1 - PowerSeries.X) ^ (N ^ 2 - 1) * (1 - PowerSeries.X ^ 2) ^ (N - 1) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have he : eStat (staircaseSqPart 1) = 0 := by rw [eStat_def]; simp
    rw [limitDenom_def, he]; simp
  · have hle_sum : N ≤ N ^ 2 + N - 2 := by
      have : 2 ≤ N ^ 2 := by nlinarith
      omega
    have hle_sq : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    have he : eStat (staircaseSqPart N) = N ^ 2 - N := by
      rw [eStat_def, staircaseSqPart_parts, card_staircaseSqParts hN]
      have hge : 2 ≤ N ^ 2 + N := by nlinarith
      omega
    have hprod :
        ∏ k ∈ Finset.Icc 2 (N ^ 2 + N - 2), qFactSeries ((staircaseSqPart N).parts.count k) =
          (1 - PowerSeries.X) ^ (N - 1) * (1 - PowerSeries.X ^ 2) ^ (N - 1) := by
      rw [← Finset.prod_subset (Finset.Icc_subset_Icc_right hle_sum) fun k _ hk ↦ by
        rw [staircaseSqPart_parts, count_staircaseSqParts, ite_eq_right hk, qFactSeries_zero]]
      have hcongr :
          ∏ k ∈ Finset.Icc 2 N, qFactSeries ((staircaseSqPart N).parts.count k) =
            ∏ _k ∈ Finset.Icc 2 N, ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [staircaseSqPart_parts, count_staircaseSqParts, ite_eq_left hk, qFactSeries_def,
            Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton]
          simp
      rw [hcongr, Finset.prod_const, Nat.card_Icc, mul_pow, show N + 1 - 2 = N - 1 by omega]
    rw [limitDenom_def, he, hprod, ← mul_assoc, ← pow_add,
      show N ^ 2 - N + (N - 1) = N ^ 2 - 1 by omega]

/-- `Ring.inverse` form of the third example (`staircaseSqPart N`). -/
theorem limitRSeries_staircaseSqPart {N : ℕ} (hN : 1 ≤ N) :
    limitRSeries (staircaseSqPart N) =
      Ring.inverse ((1 - PowerSeries.X) ^ (N ^ 2 - 1) * (1 - PowerSeries.X ^ 2) ^ (N - 1)) := by
  rw [limitRSeries_eq_ringInverse_limitDenom, limitDenom_staircaseSqPart hN]

/-- `PowerSeries ℚ` inverse form of the third example (`staircaseSqPart N`). -/
theorem limitRSeriesRat_staircaseSqPart {N : ℕ} (hN : 1 ≤ N) :
    PowerSeries.map (Int.castRingHom ℚ) (limitRSeries (staircaseSqPart N)) =
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ (N ^ 2 - 1) *
        (1 - PowerSeries.X ^ 2) ^ (N - 1))⁻¹ := by
  rw [limitRSeriesRat_eq_inv, limitDenom_staircaseSqPart hN]; simp [PowerSeries.map_X]

end Examples

end Papers.arxiv_2204_00066

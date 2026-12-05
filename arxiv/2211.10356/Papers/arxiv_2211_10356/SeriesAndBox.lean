module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingliang Zhu and Antal Joós, "Packing 1.35·10^{11} rectangles into a unit square",
arXiv:2211.10356 (v1), https://arxiv.org/abs/2211.10356. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2211_10356.Defs

import PaperLib.Geometry.Packing.RectanglePacking.Regions
import TauCeti.Analysis.SpecificLimits.ReciprocalSeries

/-!
# Meir–Moser Area Series, Empty-Box Tail Grid Packing, and Numerical Checks

Area summation identities for the Meir–Moser rectangle sequence `P_i` (`1 / i × 1 / (i + 1)`),
partial sums and tail remaining areas, numerical and geometric bounds for the `10^11`
computer-search empty box `E`, the `188888 × 188888` grid packing of tail rectangles inside `E`
yielding a conditional packing of `1.35 · 10^11` rectangles into `[0, 1]^2`, the Table 1 ratio check
at `10^11`, and the excess-area verification for the final packing corollary.

## Main declarations

- Abstract and Section 1 series: `hasSum_meirMoser_area`, `summable_meirMoser_area`,
  `tsum_meirMoser_area_eq_one`
- Partial sums and tail area: `sum_meirMoser_area_prefix`, `sum_Icc_meirMoser_area`,
  `hasSum_meirMoser_area_tail`, `tsum_meirMoser_area_tail`
- Subsection 2.1 numerical and geometric bounds: `remainingArea_juliaPackedCount_lt`,
  `sqrt_ten_pow_neg_eleven`, `emptyBoxWidth_lt_sqrt`, `emptyBoxHeight_lt_sqrt`,
  `sq_gridSideCount_gt`, `totalPackedTarget_le_juliaPacked_add_sq_grid`
- Subsection 2.2 Table 1 ratio check: `emptyBox_area_ratio_juliaPackedCount`
- Subsection 2.1 grid packing and conditional assembly: `hasMeirMoserTail_grid_packing`,
  `hasMeirMoserPrefixPacking_add_grid`, `hasMeirMoserTail_grid_packing_emptyBox`,
  `hasMeirMoserPrefixPacking_after_emptyBox`, `hasMeirMoserPrefixPacking_totalPackedTarget`
- Subsection 2.3 corollary excess-area bounds: `corollarySide_sq_lt`,
  `corollarySide_sq_sub_one_pos`, `corollarySide_sq_sub_one_lt`

## Source correspondence

Corresponds to `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`):
- Abstract and Section 1: `hasSum_meirMoser_area`, `summable_meirMoser_area`,
  `tsum_meirMoser_area_eq_one`.
- Subsection 2.1 (computer-assisted packing up to `10^11`, remaining area, empty box `E`, and
  tail grid packing): `sum_meirMoser_area_prefix`, `sum_Icc_meirMoser_area`,
  `hasSum_meirMoser_area_tail`, `tsum_meirMoser_area_tail`, `remainingArea_juliaPackedCount_lt`,
  `sqrt_ten_pow_neg_eleven`, `emptyBoxWidth_lt_sqrt`, `emptyBoxHeight_lt_sqrt`,
  `sq_gridSideCount_gt`, `totalPackedTarget_le_juliaPacked_add_sq_grid`,
  `hasMeirMoserTail_grid_packing`, `hasMeirMoserPrefixPacking_add_grid`,
  `hasMeirMoserTail_grid_packing_emptyBox`, `hasMeirMoserPrefixPacking_after_emptyBox`,
  `hasMeirMoserPrefixPacking_totalPackedTarget`.
- Subsection 2.2 (Table 1 ratio at `10^11`): `emptyBox_area_ratio_juliaPackedCount`.
- Subsection 2.3 (final packing corollary): `corollarySide_sq_lt`,
  `corollarySide_sq_sub_one_pos`, `corollarySide_sq_sub_one_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_10356

open PaperLib.EuclideanGeometry

/-! ### Abstract and Section 1 area series -/

section AreaSeries

private lemma sum_range_inv_sub (N : ℕ) :
    ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) = 1 - 1 / ((N : ℝ) + 1) := by
  have h := Finset.sum_range_sub' (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) N
  simp only [Nat.cast_zero, zero_add, inv_one, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two] at h
  simpa only [one_div] using h

private def tailEquiv (N : ℕ) : ℕ ≃ {k : ℕ+ // N < (k : ℕ)} where
  toFun n := ⟨⟨N + n + 1, Nat.succ_pos _⟩, by simp only [PNat.mk_coe]; omega⟩
  invFun i := (i.1 : ℕ) - N - 1
  left_inv n := by simp only [PNat.mk_coe]; omega
  right_inv i := by
    apply Subtype.ext
    apply PNat.eq
    simp only [PNat.mk_coe]
    have hi : N < (i.1 : ℕ) := i.2
    omega

private lemma tailEquiv_apply_val (N n : ℕ) :
    ((tailEquiv N n).1 : ℕ) = N + n + 1 := rfl

/-- The areas `meirMoserWidth i * meirMoserHeight i = 1 / (i * (i + 1))` over `i : ℕ+` sum to
`1`. -/
theorem hasSum_meirMoser_area :
    HasSum (fun i : ℕ+ ↦ meirMoserWidth i * meirMoserHeight i) 1 := by
  refine Equiv.pnatEquivNat.symm.hasSum_iff.mp ?_
  have hfun :
      ((fun i : ℕ+ ↦ meirMoserWidth i * meirMoserHeight i) ∘ Equiv.pnatEquivNat.symm) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
    funext n
    simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, meirMoserWidth_mul_height,
      Nat.succPNat_coe, Nat.cast_succ, one_div, add_assoc, one_add_one_eq_two]
  rw [hfun]
  exact TauCeti.hasSum_inv_add_one_sub_inv_add_two

/-- The Meir–Moser rectangle areas `meirMoserWidth i * meirMoserHeight i` are summable over
`ℕ+`. -/
theorem summable_meirMoser_area :
    Summable (fun i : ℕ+ ↦ meirMoserWidth i * meirMoserHeight i) :=
  hasSum_meirMoser_area.summable

/-- The `tsum` of the Meir–Moser rectangle areas over `ℕ+` equals `1`. -/
theorem tsum_meirMoser_area_eq_one :
    ∑' i : ℕ+, meirMoserWidth i * meirMoserHeight i = 1 :=
  hasSum_meirMoser_area.tsum_eq

/-- Partial sum of the first `N` Meir–Moser rectangle areas: `∑_{k=1}^N 1/(k(k+1)) = 1 - 1/(N+1)`.
-/
theorem sum_meirMoser_area_prefix (N : ℕ) :
    ∑ k : Fin N,
      meirMoserWidth (finEquivMeirMoserPrefix N k).1 *
        meirMoserHeight (finEquivMeirMoserPrefix N k).1 =
      1 - 1 / ((N : ℝ) + 1) := by
  have hterm : ∀ k : Fin N,
      meirMoserWidth (finEquivMeirMoserPrefix N k).1 *
        meirMoserHeight (finEquivMeirMoserPrefix N k).1 =
        ((((k : ℕ) : ℝ) + 1)⁻¹ - (((k : ℕ) : ℝ) + 2)⁻¹) := by
    intro k
    rw [meirMoserWidth_mul_height, finEquivMeirMoserPrefix_apply]
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one, one_div, add_assoc, one_add_one_eq_two]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹)]
  exact sum_range_inv_sub N

/-- Partial sum of `1 / (k * (k + 1))` over `k ∈ Finset.Icc 1 N` equals `1 - 1 / (N + 1)`. -/
theorem sum_Icc_meirMoser_area (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The tail of the Meir–Moser area series over `k > N` sums to `1 / (N + 1)`. -/
theorem hasSum_meirMoser_area_tail (N : ℕ) :
    HasSum (fun i : {k : ℕ+ // N < (k : ℕ)} ↦ meirMoserWidth i.1 * meirMoserHeight i.1)
      (1 / ((N : ℝ) + 1)) := by
  refine (tailEquiv N).hasSum_iff.mp ?_
  have hnat :
      HasSum (fun n : ℕ ↦ (((n + N : ℕ) : ℝ) + 1)⁻¹ - (((n + N : ℕ) : ℝ) + 2)⁻¹)
        (1 - ∑ n ∈ Finset.range N, (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹)) :=
    (hasSum_nat_add_iff' N).mpr TauCeti.hasSum_inv_add_one_sub_inv_add_two
  rw [sum_range_inv_sub N, sub_sub_cancel] at hnat
  have hfun :
      ((fun i : {k : ℕ+ // N < (k : ℕ)} ↦ meirMoserWidth i.1 * meirMoserHeight i.1) ∘
          tailEquiv N) =
        fun n : ℕ ↦ (((n + N : ℕ) : ℝ) + 1)⁻¹ - (((n + N : ℕ) : ℝ) + 2)⁻¹ := by
    funext n
    simp only [Function.comp_apply, meirMoserWidth_mul_height, tailEquiv_apply_val]
    rw [Nat.add_comm N n]
    simp only [Nat.cast_add, Nat.cast_one, one_div, add_assoc, one_add_one_eq_two]
  rwa [hfun]

/-- The `tsum` of the Meir–Moser tail rectangle areas over `k > N` equals `1 / (N + 1)`. -/
theorem tsum_meirMoser_area_tail (N : ℕ) :
    ∑' i : {k : ℕ+ // N < (k : ℕ)}, meirMoserWidth i.1 * meirMoserHeight i.1 =
      1 / ((N : ℝ) + 1) :=
  (hasSum_meirMoser_area_tail N).tsum_eq

end AreaSeries

/-! ### Subsection 2.1 and 2.2 numerical and geometric bounds -/

section NumericalBounds

/-- Remaining area after packing `juliaPackedCount = 10^11` rectangles is strictly less than
`10^-11`. -/
theorem remainingArea_juliaPackedCount_lt :
    1 / ((juliaPackedCount : ℝ) + 1) < (10 : ℝ) ^ (-11 : ℤ) := by
  rw [juliaPackedCount_def]
  norm_num

/-- Identity `Real.sqrt (10^-11) = Real.sqrt 10 * 10^-6`. -/
theorem sqrt_ten_pow_neg_eleven :
    Real.sqrt ((10 : ℝ) ^ (-11 : ℤ)) = Real.sqrt 10 * (10 : ℝ) ^ (-6 : ℤ) := by
  have hpow : (10 : ℝ) ^ (-11 : ℤ) = 10 * ((10 : ℝ) ^ (-6 : ℤ)) ^ 2 := by norm_num
  rw [hpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]

/-- The empty-box width `emptyBoxWidth` is strictly less than `Real.sqrt (10^-11)`. -/
theorem emptyBoxWidth_lt_sqrt : emptyBoxWidth < Real.sqrt ((10 : ℝ) ^ (-11 : ℤ)) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [emptyBoxWidth_def]
  norm_num

/-- The empty-box height `emptyBoxHeight` is strictly less than `Real.sqrt (10^-11)`. -/
theorem emptyBoxHeight_lt_sqrt : emptyBoxHeight < Real.sqrt ((10 : ℝ) ^ (-11 : ℤ)) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [emptyBoxHeight_def]
  norm_num

/-- The grid count `gridSideCount^2 = 188888^2` exceeds `3.5 · 10^10 = 35 * 10^9`. -/
theorem sq_gridSideCount_gt : 35 * 10 ^ 9 < gridSideCount ^ 2 := by
  rw [gridSideCount_def]
  norm_num

/-- The target `totalPackedTarget = 1.35 · 10^11` is at most
`juliaPackedCount + gridSideCount^2`. -/
theorem totalPackedTarget_le_juliaPacked_add_sq_grid :
    totalPackedTarget ≤ juliaPackedCount + gridSideCount ^ 2 := by
  rw [totalPackedTarget_def, juliaPackedCount_def, gridSideCount_def]
  norm_num

/-- Table 1 ratio check at `10^11`: the ratio of empty-box area `emptyBoxWidth * emptyBoxHeight` to
the remaining area `1 / (10^11 + 1)` rounds to `0.3568` within `10^-4`. -/
theorem emptyBox_area_ratio_juliaPackedCount :
    |(emptyBoxWidth * emptyBoxHeight) / (1 / ((juliaPackedCount : ℝ) + 1)) - 3568 / 10000| <
      1 / 10000 := by
  rw [emptyBoxWidth_def, emptyBoxHeight_def, juliaPackedCount_def]
  norm_num

end NumericalBounds

/-! ### Tail grid packing in `E` and conditional packing of `1.35 · 10^11` rectangles -/

section TailGridAndAssembly

private def tailRangeEquiv (A B : ℕ) : Fin B ≃ {k : ℕ+ // A < (k : ℕ) ∧ (k : ℕ) ≤ A + B} where
  toFun j := ⟨⟨A + j.1 + 1, Nat.succ_pos _⟩, by simp only [PNat.mk_coe]; omega⟩
  invFun i := ⟨(i.1 : ℕ) - A - 1, by have h1 := i.2.1; have h2 := i.2.2; omega⟩
  left_inv j := Fin.ext (by simp only [PNat.mk_coe]; omega)
  right_inv i := by
    apply Subtype.ext
    apply PNat.eq
    simp only [PNat.mk_coe]
    have h1 := i.2.1
    omega

private lemma tailRangeEquiv_lt {A B : ℕ} (j : Fin B) : A < ((tailRangeEquiv A B j).1 : ℕ) :=
  (tailRangeEquiv A B j).2.1

/-- Any `M * K` tail rectangles immediately following `N` pack without rotation into
`[0, wE] × [0, hE]` on an `M × K` uniform grid of cell size `1 / (N + 1)` whenever
`M / (N + 1) ≤ wE` and `K / (N + 1) ≤ hE`. -/
theorem hasMeirMoserTail_grid_packing {N M K : ℕ} {wE hE : ℝ}
    (hW : (M : ℝ) / ((N : ℝ) + 1) ≤ wE) (hH : (K : ℝ) / ((N : ℝ) + 1) ≤ hE) :
    HasAxisParallelRectPacking
      (fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserWidth i.1)
      (fun i ↦ meirMoserHeight i.1) wE hE := by
  let e := tailRangeEquiv N (M * K)
  let w₀ : ℝ := 1 / ((N : ℝ) + 1)
  have hw₀ : 0 ≤ w₀ := by positivity
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hw_le : ∀ j : Fin (M * K), meirMoserWidth (e j).1 ≤ w₀ := by
    intro j
    rw [meirMoserWidth_def]
    have hlt : N + 1 ≤ ((e j).1 : ℕ) := Nat.succ_le_of_lt (tailRangeEquiv_lt j)
    have hle : (N : ℝ) + 1 ≤ ((e j).1 : ℝ) := by exact_mod_cast hlt
    exact one_div_le_one_div_of_le hpos hle
  have hh_le : ∀ j : Fin (M * K), meirMoserHeight (e j).1 ≤ w₀ :=
    fun j ↦ (meirMoserHeight_le_width (e j).1).trans (hw_le j)
  have hgrid :
      HasAxisParallelRectPacking (fun j : Fin (M * K) ↦ meirMoserWidth (e j).1)
        (fun j ↦ meirMoserHeight (e j).1) ((M : ℝ) * w₀) ((K : ℝ) * w₀) :=
    hasAxisParallelRectPacking_of_card_le_grid hw₀ hw₀
      (by rw [Fintype.card_fin]) hw_le hh_le
  have hW' : (M : ℝ) * w₀ ≤ wE := by
    simpa only [w₀, mul_one_div] using hW
  have hH' : (K : ℝ) * w₀ ≤ hE := by
    simpa only [w₀, mul_one_div] using hH
  have hbox := hgrid.mono_box hW' hH'
  have hcomp := hbox.comp_injective e.symm.injective
  have hwe :
      (fun j : Fin (M * K) ↦ meirMoserWidth (e j).1) ∘ e.symm =
        fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserWidth i.1 := by
    funext i
    simp only [Function.comp_apply, e.apply_symm_apply]
  have hhe :
      (fun j : Fin (M * K) ↦ meirMoserHeight (e j).1) ∘ e.symm =
        fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserHeight i.1 := by
    funext i
    simp only [Function.comp_apply, e.apply_symm_apply]
  rwa [hwe, hhe] at hcomp

/-- Any rotatable packing of the first `N` Meir–Moser rectangles into `[0, 1]^2` leaving an
interior-disjoint empty box `wE × hE` with `M / (N + 1) ≤ wE` and `K / (N + 1) ≤ hE` extends to
a packing of the first `N + M * K` rectangles in `[0, 1]^2`. -/
theorem hasMeirMoserPrefixPacking_add_grid {N M K : ℕ} {wE hE : ℝ}
    (hpack : HasMeirMoserPackingWithEmptyBox N wE hE)
    (hW : (M : ℝ) / ((N : ℝ) + 1) ≤ wE) (hH : (K : ℝ) / ((N : ℝ) + 1) ≤ hE) :
    HasMeirMoserPrefixPacking (N + M * K) 1 1 := by
  obtain ⟨_, _, x₁, y₁, rot₁, xE, yE, hpack₁, hx0, hx1, hy0, hy1, hdisj⟩ :=
    hasMeirMoserPackingWithEmptyBox_iff.mp hpack
  obtain ⟨x₂, y₂, rot₂, hpack₂⟩ :=
    hasAxisParallelRotatableRectPacking_iff.mp (hasMeirMoserTail_grid_packing hW hH).of_nonrot
  have hE_sub :
      Set.Icc xE (xE + wE) ×ˢ Set.Icc yE (yE + hE) ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
    rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    exact ⟨⟨hx0.trans hu0, hu1.trans hx1⟩, ⟨hy0.trans hv0, hv1.trans hy1⟩⟩
  have hsum_is := isAxisParallelRotatableRectPacking_emptyBox_replace hpack₁ hpack₂ hE_sub
    (fun i _ ↦ hdisj i)
  have hsum_has :
      HasAxisParallelRotatableRectPacking
        (Sum.elim
          (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1)
          (fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserWidth i.1))
        (Sum.elim
          (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserHeight i.1)
          (fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserHeight i.1))
        1 1 :=
    hasAxisParallelRotatableRectPacking_iff.mpr ⟨_, _, _, hsum_is⟩
  let f : {k : ℕ+ // (k : ℕ) ≤ N + M * K} →
      {k : ℕ+ // (k : ℕ) ≤ N} ⊕ {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} :=
    fun i ↦
      if h : (i.1 : ℕ) ≤ N then Sum.inl ⟨i.1, h⟩
      else Sum.inr ⟨i.1, Nat.lt_of_not_le h, i.2⟩
  have hf : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : (i.1 : ℕ) ≤ N <;> by_cases hj : (j.1 : ℕ) ≤ N
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj hij))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij Sum.inl_ne_inr
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm Sum.inl_ne_inr
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Subtype.ext (Subtype.mk.inj (Sum.inr.inj hij))
  have hcomp := hsum_has.comp_injective hf
  have hfw :
      (Sum.elim
        (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserWidth i.1)
        (fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserWidth i.1)) ∘ f =
        fun i : {k : ℕ+ // (k : ℕ) ≤ N + M * K} ↦ meirMoserWidth i.1 := by
    funext i
    dsimp only [Function.comp_apply, f]
    split_ifs <;> rfl
  have hfh :
      (Sum.elim
        (fun i : {k : ℕ+ // (k : ℕ) ≤ N} ↦ meirMoserHeight i.1)
        (fun i : {k : ℕ+ // N < (k : ℕ) ∧ (k : ℕ) ≤ N + M * K} ↦ meirMoserHeight i.1)) ∘ f =
        fun i : {k : ℕ+ // (k : ℕ) ≤ N + M * K} ↦ meirMoserHeight i.1 := by
    funext i
    dsimp only [Function.comp_apply, f]
    split_ifs <;> rfl
  rw [hfw, hfh] at hcomp
  exact hasMeirMoserPrefixPacking_iff.mpr hcomp

private lemma gridSideCount_div_le_emptyBoxWidth :
    (gridSideCount : ℝ) / ((juliaPackedCount : ℝ) + 1) ≤ emptyBoxWidth := by
  rw [gridSideCount_def, juliaPackedCount_def, emptyBoxWidth_def]
  norm_num

private lemma gridSideCount_div_le_emptyBoxHeight :
    (gridSideCount : ℝ) / ((juliaPackedCount : ℝ) + 1) ≤ emptyBoxHeight := by
  rw [gridSideCount_def, juliaPackedCount_def, emptyBoxHeight_def]
  norm_num

/-- The `gridSideCount^2` tail rectangles immediately following `juliaPackedCount` pack without
rotation into `[0, emptyBoxWidth] × [0, emptyBoxHeight]` on a `gridSideCount × gridSideCount`
uniform grid of cell size `1 / (juliaPackedCount + 1)`. -/
theorem hasMeirMoserTail_grid_packing_emptyBox :
    HasAxisParallelRectPacking
      (fun i : {k : ℕ+ //
          juliaPackedCount < (k : ℕ) ∧ (k : ℕ) ≤ juliaPackedCount + gridSideCount ^ 2} ↦
        meirMoserWidth i.1)
      (fun i ↦ meirMoserHeight i.1) emptyBoxWidth emptyBoxHeight := by
  let g :
      {k : ℕ+ // juliaPackedCount < (k : ℕ) ∧ (k : ℕ) ≤ juliaPackedCount + gridSideCount ^ 2} →
        {k : ℕ+ //
          juliaPackedCount < (k : ℕ) ∧
            (k : ℕ) ≤ juliaPackedCount + gridSideCount * gridSideCount} :=
    fun i ↦ ⟨i.1, i.2.1, by simpa only [sq] using i.2.2⟩
  have hg : Function.Injective g :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact (hasMeirMoserTail_grid_packing gridSideCount_div_le_emptyBoxWidth
    gridSideCount_div_le_emptyBoxHeight).comp_injective hg

/-- Conditional assembly: any rotatable packing of the first `juliaPackedCount = 10^11` rectangles
into `[0, 1]^2` leaving an interior-disjoint empty box `emptyBoxWidth × emptyBoxHeight` extends to
a packing of `juliaPackedCount + gridSideCount^2` rectangles in `[0, 1]^2`. -/
theorem hasMeirMoserPrefixPacking_after_emptyBox
    (hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight) :
    HasMeirMoserPrefixPacking (juliaPackedCount + gridSideCount ^ 2) 1 1 := by
  simpa only [sq] using
    hasMeirMoserPrefixPacking_add_grid hcomp gridSideCount_div_le_emptyBoxWidth
      gridSideCount_div_le_emptyBoxHeight

/-- Conditional assembly to `1.35 · 10^11`: any rotatable packing of the first `10^11`
rectangles into `[0, 1]^2` leaving an interior-disjoint empty box `emptyBoxWidth × emptyBoxHeight`
yields a rotatable packing of `totalPackedTarget = 135 * 10^9` rectangles in `[0, 1]^2`. -/
theorem hasMeirMoserPrefixPacking_totalPackedTarget
    (hcomp : HasMeirMoserPackingWithEmptyBox juliaPackedCount emptyBoxWidth emptyBoxHeight) :
    HasMeirMoserPrefixPacking totalPackedTarget 1 1 :=
  (hasMeirMoserPrefixPacking_after_emptyBox hcomp).mono totalPackedTarget_le_juliaPacked_add_sq_grid

end TailGridAndAssembly

/-! ### Subsection 2.3 corollary excess-area check -/

section CorollaryAreaCheck

/-- The area `(1 + 1 / (1.35 · 10^11 + 1))^2` of the corollary square container is strictly less
than `1 + corollaryEpsilonBound` (`1 + 1.49 · 10^-11`). -/
theorem corollarySide_sq_lt : corollarySide * corollarySide < 1 + corollaryEpsilonBound := by
  rw [corollarySide_def, corollaryEpsilonBound_def, totalPackedTarget_def]
  norm_num

/-- The excess area `corollarySide * corollarySide - 1` of the corollary square container is
strictly positive. -/
theorem corollarySide_sq_sub_one_pos : 0 < corollarySide * corollarySide - 1 := by
  rw [corollarySide_def]
  have hpos : (0 : ℝ) < 1 / ((totalPackedTarget : ℝ) + 1) := by positivity
  nlinarith

/-- The excess area `corollarySide * corollarySide - 1` is strictly less than
`corollaryEpsilonBound = 1.49 · 10^-11`. -/
theorem corollarySide_sq_sub_one_lt :
    corollarySide * corollarySide - 1 < corollaryEpsilonBound := by
  linarith [corollarySide_sq_lt]

end CorollaryAreaCheck

end Papers.arxiv_2211_10356

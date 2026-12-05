module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Chain.LYM
public import PaperLib.Probability.Combinatorics.LevyConcentration
public import Papers.arxiv_2201_09861.ExtremalMeasure

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Multiset-Box LYM Bounds and Unit-Fraction Anti-Concentration

This module formalizes the discrete multiset-rectangle extremal combinatorics and the
`2`-separated product anti-concentration engine for sums of independent random variables at
unit-fraction concentration bounds `1 / k_i`:

1. **Discrete multiset rectangles (`L(k_1, ..., k_n)`)**: coordinate-sum top rank
   `multisetBoxMaxSum`, coordinate-sum rank `multisetBoxRank`, rank layers `multisetBoxLayer`,
   middle-diagonal sums `middleDiagonalSum`, order-isomorphism transport
   `multisetBoxOrderIsoChainProd` to `(i : ι) → Fin ((k i - 1) + 1)`, rank-layer positivity,
   symmetry, unimodality, normalized matching, the slice-density LYM inequality
   `multisetBox_lym_inequality`, the multi-layer chain-free density bound
   `multisetBox_sum_div_le_of_isChainFree`, and the unconditional middle-diagonal cardinality
   bound `card_le_middleDiagonalSum_of_isChainFree`.
2. **Exact arithmetic-progression product bridge and `2`-separated tuple anti-concentration**:
   exact identification `arithProgMeasure_pi_sum_Ioc_neg_eq` of the centered interval mass
   `(-ℓ, ℓ]` under `Measure.pi (fun i ↦ arithProgMeasure (k i))` with
   `middleDiagonalSum k ℓ / ∏ i, k i` via rank reflection `r ↦ N - r`, `ℓ`-chain-freeness and
   cardinality bound `twoSeparated_tuple_sum_Ioc_le` for sorted `2`-separated coordinate maps,
   uniform Finset product comparison `twoSeparated_uniformOfFinset_pi_sum_Ioc_le`, and centered
   interval attainment `arithProgMeasure_pi_sum_Ioc_le_centered` and
   `levyConc_sum_pi_arithProgMeasure`.
3. **Concrete `[Nontrivial]` witnesses**: explicit evaluation on `ι = Fin 2`, `k = ![2, 3]`,
   `ℓ = 1` (`middleDiagonalSum ![2, 3] 1 = 2` and centered probability `1 / 3`).

## Main declarations

* `Papers.arxiv_2201_09861.multisetBoxMaxSum`, `Papers.arxiv_2201_09861.multisetBoxRank`,
  `Papers.arxiv_2201_09861.multisetBoxLayer`, `Papers.arxiv_2201_09861.middleDiagonalSum`,
  `Papers.arxiv_2201_09861.multisetBoxOrderIsoChainProd`: discrete multiset-box rank, layers,
  middle diagonals, and chain-product order isomorphism.
* `Papers.arxiv_2201_09861.card_multisetBoxLayer_pos`,
  `Papers.arxiv_2201_09861.card_multisetBoxLayer_symm`,
  `Papers.arxiv_2201_09861.card_multisetBoxLayer_mono_le_half`,
  `Papers.arxiv_2201_09861.card_multisetBoxLayer_anti_ge_ceil_half`,
  `Papers.arxiv_2201_09861.isUnimodalFin_card_multisetBoxLayer`: positivity, reflection symmetry,
  and unimodality of multiset-box rank layers.
* `Papers.arxiv_2201_09861.multisetBox_lym_inequality`,
  `Papers.arxiv_2201_09861.multisetBox_sum_div_le_of_isChainFree`,
  `Papers.arxiv_2201_09861.card_le_middleDiagonalSum_of_isChainFree`: antichain LYM inequality,
  chain-free slice-density inequality, and middle-diagonal `m`-Sperner cardinality bound.
* `Papers.arxiv_2201_09861.arithProgMeasure_pi_sum_Ioc_neg_eq`: exact identity between centered
  `(-ℓ, ℓ]` probability under `Measure.pi (fun i ↦ arithProgMeasure (k i))` and
  `middleDiagonalSum k ℓ / ∏ i, k i`.
* `Papers.arxiv_2201_09861.isChainFree_filter_twoSeparated_tuple_sum_Ioc`,
  `Papers.arxiv_2201_09861.twoSeparated_tuple_sum_Ioc_le`,
  `Papers.arxiv_2201_09861.twoSeparated_uniformOfFinset_pi_sum_Ioc_le`,
  `Papers.arxiv_2201_09861.twoSeparated_uniformOfFinset_pi_sum_Ioc_le_juskeviciusMeasure`:
  `ℓ`-chain-freeness, tuple count bound, and product-measure anti-concentration bounds for
  `2`-separated uniform laws.
* `Papers.arxiv_2201_09861.arithProgMeasure_pi_sum_Ioc_le_centered`,
  `Papers.arxiv_2201_09861.levyConc_sum_pi_arithProgMeasure`,
  `Papers.arxiv_2201_09861.juskeviciusMeasure_inv_nat_pi_sum_Ioc_le_centered`: centered interval
  attainment on `(-ℓ, ℓ]` for products of `arithProgMeasure` and unit-fraction
  `juskeviciusMeasure`.
* `Papers.arxiv_2201_09861.middleDiagonalSum_two_three_one`,
  `Papers.arxiv_2201_09861.arithProgMeasure_pi_two_three_centered_witness`: concrete
  `[Nontrivial]` witnesses on `Fin 2` with `k = ![2, 3]` and `ℓ = 1`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
* Lines 219–230: discrete multiset rectangle `L(k_1, ..., k_n)`, product order, rank layers `L_i`,
  symmetry `|L_i| = |L_{N - i}|`, unimodality on `i ≤ ⌊N / 2⌋` and `i ≥ ⌈N / 2⌉`, and middle
  diagonal sum `f(k_1, ..., k_n, k)`.
* Lines 233–238: `card_le_middleDiagonalSum_of_isChainFree` (note: line 236 prints
  `f(m_1, ..., m_n, k)` as a purely notational slip for `f(k_1, ..., k_n, k)`, which is written
  explicitly as `f(k_1, ..., k_n, k)` in the proof on line 265).
* Lines 242–247: `multisetBox_lym_inequality`.
* Lines 258–261 (`\eqref{sumaaa}`): `multisetBox_sum_div_le_of_isChainFree`.
* Lines 148–150 and 268–289 ( core): `arithProgMeasure_pi_sum_Ioc_neg_eq`,
  `twoSeparated_tuple_sum_Ioc_le`, `twoSeparated_uniformOfFinset_pi_sum_Ioc_le`,
  `arithProgMeasure_pi_sum_Ioc_le_centered`, and `levyConc_sum_pi_arithProgMeasure`.

## Formalization Notes

* `KolmRogArxiv.tex` (`arXiv:2201.09861v1`), line 236: prints `f(m_1, ..., m_n, k)`
  as a notational slip for `f(k_1, ..., k_n, k)`, which is written explicitly in the proof
  (line 265).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2201_09861

/-! ### 1. Discrete multiset-box ranks, layers, and chain-product bridge -/

section MultisetBoxDefs

/-- Maximum coordinate-sum rank `N = ∑ i, (k i - 1)` of the discrete multiset rectangle
`(i : ι) → Fin (k i)`. -/
def multisetBoxMaxSum {ι : Type*} [Fintype ι] (k : ι → ℕ) : ℕ :=
  ∑ i, (k i - 1)

/-- Definitional expansion of `Papers.arxiv_2201_09861.multisetBoxMaxSum`. -/
theorem multisetBoxMaxSum_def {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    multisetBoxMaxSum k = ∑ i, (k i - 1) :=
  rfl

@[simp, grind =]
theorem multisetBoxMaxSum_ones {ι : Type*} [Fintype ι] :
    multisetBoxMaxSum (fun _ : ι ↦ 1) = 0 := by
  simp [multisetBoxMaxSum_def]

/-- When `1 ≤ k i` for all `i`, `multisetBoxMaxSum k + Fintype.card ι = ∑ i, k i`. -/
theorem multisetBoxMaxSum_add_card {ι : Type*} [Fintype ι] {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) :
    multisetBoxMaxSum k + Fintype.card ι = ∑ i, k i := by
  rw [multisetBoxMaxSum_def, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk i)

/-- Coordinate-sum rank `∑ i, (v i : ℕ)` of a tuple `v : (i : ι) → Fin (k i)`. -/
def multisetBoxRank {ι : Type*} [Fintype ι] {k : ι → ℕ} (v : (i : ι) → Fin (k i)) : ℕ :=
  ∑ i, (v i : ℕ)

/-- Definitional expansion of `Papers.arxiv_2201_09861.multisetBoxRank`. -/
theorem multisetBoxRank_def {ι : Type*} [Fintype ι] {k : ι → ℕ} (v : (i : ι) → Fin (k i)) :
    multisetBoxRank v = ∑ i, (v i : ℕ) :=
  rfl

@[simp, grind =]
theorem multisetBoxRank_eq_zero_iff {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (v : (i : ι) → Fin (k i)) :
    multisetBoxRank v = 0 ↔ ∀ i, (v i : ℕ) = 0 := by
  simp [multisetBoxRank_def]

/-- Every tuple `v : (i : ι) → Fin (k i)` has coordinate-sum rank at most `multisetBoxMaxSum k`. -/
theorem multisetBoxRank_le_maxSum {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (v : (i : ι) → Fin (k i)) :
    multisetBoxRank v ≤ multisetBoxMaxSum k := by
  rw [multisetBoxRank_def, multisetBoxMaxSum_def]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (v i).isLt

/-- `multisetBoxRank` is monotone with respect to the coordinatewise order. -/
theorem multisetBoxRank_mono {ι : Type*} [Fintype ι] {k : ι → ℕ} :
    Monotone (multisetBoxRank (ι := ι) (k := k)) := fun _ _ hvw ↦
  Finset.sum_le_sum fun i _ ↦ Fin.val_le_of_le (hvw i)

/-- `multisetBoxRank` is strictly monotone with respect to the coordinatewise order. -/
theorem multisetBoxRank_strictMono {ι : Type*} [Fintype ι] {k : ι → ℕ} :
    StrictMono (multisetBoxRank (ι := ι) (k := k)) := fun _ _ hvw ↦ by
  rw [Pi.lt_def] at hvw
  rcases hvw with ⟨hle, i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ Fin.val_le_of_le (hle i)) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Coordinatewise reversal `i ↦ (v i).rev` reflects `multisetBoxRank` across
`multisetBoxMaxSum k`. -/
@[simp]
theorem multisetBoxRank_rev {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (v : (i : ι) → Fin (k i)) :
    multisetBoxRank (fun i ↦ (v i).rev) = multisetBoxMaxSum k - multisetBoxRank v := by
  rw [multisetBoxRank_def, multisetBoxRank_def, multisetBoxMaxSum_def]
  refine Nat.eq_sub_of_add_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := (v i).isLt
  rw [Fin.val_rev]
  omega

/-- The `r`-th coordinate-sum rank layer `L_r = {v | ∑ i, v i = r}` of `(i : ι) → Fin (k i)`. -/
def multisetBoxLayer {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (r : ℕ) :
    Finset ((i : ι) → Fin (k i)) :=
  Order.rankLayer (multisetBoxRank (k := k)) r

/-- Definitional expansion of `Papers.arxiv_2201_09861.multisetBoxLayer`. -/
theorem multisetBoxLayer_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (r : ℕ) :
    multisetBoxLayer k r = Order.rankLayer (multisetBoxRank (k := k)) r :=
  rfl

@[simp, grind =]
theorem mem_multisetBoxLayer_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ} {r : ℕ}
    {v : (i : ι) → Fin (k i)} :
    v ∈ multisetBoxLayer k r ↔ multisetBoxRank v = r := by
  rw [multisetBoxLayer_def, Order.mem_rankLayer_iff]

/-- Every rank layer `multisetBoxLayer k r` is an antichain in the coordinatewise order. -/
theorem isAntichain_multisetBoxLayer {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (r : ℕ) :
    IsAntichain (· ≤ ·) (multisetBoxLayer k r : Set ((i : ι) → Fin (k i))) := by
  rw [multisetBoxLayer_def]
  exact Order.isAntichain_rankLayer (fun _ _ hxy ↦ multisetBoxRank_strictMono hxy) r

/-- Every rank layer above `multisetBoxMaxSum k` is empty. -/
theorem multisetBoxLayer_eq_empty_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    {r : ℕ} (hr : multisetBoxMaxSum k < r) :
    multisetBoxLayer k r = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have hle := multisetBoxRank_le_maxSum v
    have heq := mem_multisetBoxLayer_iff.mp hv
    omega

/-- Sum `f(k_1, ..., k_n, m)` of the cardinalities of the `m` central rank layers of
`(i : ι) → Fin (k i)`. -/
def middleDiagonalSum {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (m : ℕ) : ℕ :=
  ∑ r ∈ Order.centralRankIndices (multisetBoxMaxSum k) m, #(multisetBoxLayer k r)

/-- Definitional expansion of `Papers.arxiv_2201_09861.middleDiagonalSum`. -/
theorem middleDiagonalSum_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (m : ℕ) :
    middleDiagonalSum k m =
      ∑ r ∈ Order.centralRankIndices (multisetBoxMaxSum k) m, #(multisetBoxLayer k r) :=
  rfl

@[simp, grind =]
theorem middleDiagonalSum_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    middleDiagonalSum k 0 = 0 := by
  simp [middleDiagonalSum_def, Order.centralRankIndices_def]

/-- Coordinatewise order isomorphism identifying `(i : ι) → Fin (k i)` (for `∀ i, 1 ≤ k i`) with
the canonical chain product `(i : ι) → Fin ((k i - 1) + 1)`. -/
def multisetBoxOrderIsoChainProd {ι : Type*} {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ((i : ι) → Fin (k i)) ≃o ((i : ι) → Fin ((k i - 1) + 1)) where
  toFun v i := Fin.cast (Nat.sub_add_cancel (hk i)).symm (v i)
  invFun w i := Fin.cast (Nat.sub_add_cancel (hk i)) (w i)
  left_inv _ := funext fun _ ↦ Fin.ext rfl
  right_inv _ := funext fun _ ↦ Fin.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem multisetBoxOrderIsoChainProd_apply {ι : Type*} {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i)
    (v : (i : ι) → Fin (k i)) (i : ι) :
    multisetBoxOrderIsoChainProd hk v i =
      Fin.cast (Nat.sub_add_cancel (hk i)).symm (v i) :=
  rfl

@[simp, grind =]
theorem multisetBoxOrderIsoChainProd_symm_apply {ι : Type*} {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i)
    (w : (i : ι) → Fin ((k i - 1) + 1)) (i : ι) :
    (multisetBoxOrderIsoChainProd hk).symm w i =
      Fin.cast (Nat.sub_add_cancel (hk i)) (w i) :=
  rfl

@[simp]
theorem chainProdRank_multisetBoxOrderIsoChainProd {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) (v : (i : ι) → Fin (k i)) :
    Order.chainProdRank (fun i ↦ k i - 1) (multisetBoxOrderIsoChainProd hk v) =
      multisetBoxRank v := by
  rw [Order.chainProdRank_def, multisetBoxRank_def]
  rfl

@[simp]
theorem multisetBoxRank_multisetBoxOrderIsoChainProd_symm {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) (w : (i : ι) → Fin ((k i - 1) + 1)) :
    multisetBoxRank ((multisetBoxOrderIsoChainProd hk).symm w) =
      Order.chainProdRank (fun i ↦ k i - 1) w := by
  rw [multisetBoxRank_def, Order.chainProdRank_def]
  rfl

end MultisetBoxDefs

/-! ### 2. Rank-layer symmetry, unimodality, LYM inequality, and `m`-Sperner bound -/

section MultisetBoxLYM

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}

/-- When `1 ≤ k i` for all `i`, `(i : ι) → Fin (k i)` satisfies Harper's normalized matching
property with respect to `multisetBoxRank` and top rank `multisetBoxMaxSum k`. -/
theorem hasNormalizedMatching_multisetBox (hk : ∀ i, 1 ≤ k i) :
    Order.HasNormalizedMatching (multisetBoxRank (k := k)) (multisetBoxMaxSum k) := by
  rw [multisetBoxMaxSum_def]
  exact (Order.OrderIso.hasNormalizedMatching_iff (multisetBoxOrderIsoChainProd hk)
    (chainProdRank_multisetBoxOrderIsoChainProd hk)).mp
    (Order.hasNormalizedMatching_chainProd (fun i ↦ k i - 1))

/-- When `1 ≤ k i` for all `i`, `(i : ι) → Fin (k i)` admits a symmetric chain decomposition with
respect to `multisetBoxRank` and top rank `multisetBoxMaxSum k`. -/
theorem exists_isSymmetricChainDecomp_multisetBox (hk : ∀ i, 1 ≤ k i) :
    ∃ 𝒞 : Finset (Finset ((i : ι) → Fin (k i))),
      Order.IsSymmetricChainDecomp (multisetBoxRank (k := k)) (multisetBoxMaxSum k) 𝒞 := by
  obtain ⟨𝒞₀, h𝒞₀⟩ := Order.exists_isSymmetricChainDecomp_chainProd (fun i ↦ k i - 1)
  rw [← multisetBoxMaxSum_def] at h𝒞₀
  exact ⟨_, Order.OrderIso.isSymmetricChainDecomp_map (multisetBoxOrderIsoChainProd hk).symm
    (multisetBoxRank_multisetBoxOrderIsoChainProd_symm hk) h𝒞₀⟩

/-- Exact cardinality bridge from `multisetBoxLayer k r` to the canonical chain-product rank layer
`Order.rankLayer (Order.chainProdRank (fun i ↦ k i - 1)) r`. -/
theorem card_multisetBoxLayer_eq_card_chainProdRank (hk : ∀ i, 1 ≤ k i) (r : ℕ) :
    #(multisetBoxLayer k r) =
      #(Order.rankLayer (Order.chainProdRank (fun i ↦ k i - 1)) r) := by
  refine Finset.card_bij (fun v _ ↦ multisetBoxOrderIsoChainProd hk v)
    (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ (multisetBoxOrderIsoChainProd hk).injective h)
    (fun w hw ↦ ⟨(multisetBoxOrderIsoChainProd hk).symm w, ?_,
      (multisetBoxOrderIsoChainProd hk).apply_symm_apply w⟩)
  · rw [Order.mem_rankLayer_iff, chainProdRank_multisetBoxOrderIsoChainProd]
    exact mem_multisetBoxLayer_iff.mp hv
  · rw [mem_multisetBoxLayer_iff, multisetBoxRank_multisetBoxOrderIsoChainProd_symm]
    exact Order.mem_rankLayer_iff.mp hw

/-- For `1 ≤ k i` and `r ≤ multisetBoxMaxSum k`, `multisetBoxLayer k r` is nonempty. -/
theorem multisetBoxLayer_nonempty (hk : ∀ i, 1 ≤ k i) {r : ℕ} (hr : r ≤ multisetBoxMaxSum k) :
    (multisetBoxLayer k r).Nonempty := by
  rw [multisetBoxLayer_def]
  exact (hasNormalizedMatching_multisetBox hk).rankLayer_nonempty hr

/-- For `1 ≤ k i` and `r ≤ multisetBoxMaxSum k`, `multisetBoxLayer k r` has strictly positive
cardinality. -/
theorem card_multisetBoxLayer_pos (hk : ∀ i, 1 ≤ k i) {r : ℕ} (hr : r ≤ multisetBoxMaxSum k) :
    0 < #(multisetBoxLayer k r) :=
  Finset.card_pos.mpr (multisetBoxLayer_nonempty hk hr)

/-- Rank-layer cardinality symmetry: for `r ≤ multisetBoxMaxSum k`,
`#(multisetBoxLayer k r) = #(multisetBoxLayer k (multisetBoxMaxSum k - r))`. -/
theorem card_multisetBoxLayer_symm (k : ι → ℕ) {r : ℕ} (hr : r ≤ multisetBoxMaxSum k) :
    #(multisetBoxLayer k r) = #(multisetBoxLayer k (multisetBoxMaxSum k - r)) := by
  refine Finset.card_bij (fun v _ ↦ fun i ↦ (v i).rev)
    (fun v hv ↦ ?_) (fun u _ w _ h ↦ funext fun i ↦ Fin.rev_injective (congrFun h i))
    (fun w hw ↦ ⟨fun i ↦ (w i).rev, ?_, funext fun i ↦ Fin.rev_rev (w i)⟩)
  · rw [mem_multisetBoxLayer_iff, multisetBoxRank_rev, mem_multisetBoxLayer_iff.mp hv]
  · rw [mem_multisetBoxLayer_iff, multisetBoxRank_rev, mem_multisetBoxLayer_iff.mp hw]
    omega

/-- Monotonicity of multiset-box rank-layer sizes up to `⌊N / 2⌋ = multisetBoxMaxSum k / 2`. -/
theorem card_multisetBoxLayer_mono_le_half (hk : ∀ i, 1 ≤ k i) {r s : ℕ}
    (hrs : r ≤ s) (hs : s ≤ multisetBoxMaxSum k / 2) :
    #(multisetBoxLayer k r) ≤ #(multisetBoxLayer k s) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_multisetBox hk
  rw [multisetBoxLayer_def, multisetBoxLayer_def]
  exact h𝒞.card_rankLayer_mono_le_half hrs hs

/-- Antitonicity of multiset-box rank-layer sizes from `⌊N / 2⌋ = multisetBoxMaxSum k / 2` up to
`multisetBoxMaxSum k`. -/
theorem card_multisetBoxLayer_anti_ge_half (hk : ∀ i, 1 ≤ k i) {r s : ℕ}
    (hr : multisetBoxMaxSum k / 2 ≤ r) (hrs : r ≤ s) (hs : s ≤ multisetBoxMaxSum k) :
    #(multisetBoxLayer k s) ≤ #(multisetBoxLayer k r) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_multisetBox hk
  rw [multisetBoxLayer_def, multisetBoxLayer_def]
  exact h𝒞.card_rankLayer_anti_ge_half hr hrs hs

/-- Antitonicity of multiset-box rank-layer sizes from `⌈N / 2⌉ = (multisetBoxMaxSum k + 1) / 2`
up to `multisetBoxMaxSum k`. -/
theorem card_multisetBoxLayer_anti_ge_ceil_half (hk : ∀ i, 1 ≤ k i) {r s : ℕ}
    (hr : (multisetBoxMaxSum k + 1) / 2 ≤ r) (hrs : r ≤ s) (hs : s ≤ multisetBoxMaxSum k) :
    #(multisetBoxLayer k s) ≤ #(multisetBoxLayer k r) :=
  card_multisetBoxLayer_anti_ge_half hk (by omega) hrs hs

/-- The sequence `r ↦ #(multisetBoxLayer k r)` on `Fin (multisetBoxMaxSum k + 1)` is unimodal
(`IsUnimodalFin`), with both `⌊N / 2⌋` and `⌈N / 2⌉` serving as modes. -/
theorem isUnimodalFin_card_multisetBoxLayer (hk : ∀ i, 1 ≤ k i) :
    IsUnimodalFin (fun r : Fin (multisetBoxMaxSum k + 1) ↦ #(multisetBoxLayer k r.1)) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isSymmetricChainDecomp_multisetBox hk
  simpa only [multisetBoxLayer_def] using h𝒞.isUnimodalFin_card_rankLayer

/-- **Multiset-box LYM inequality**: for `∀ i, 1 ≤ k i` and any antichain `ℱ` in the discrete
multiset rectangle `(i : ι) → Fin (k i)`, the sum of normalized rank-layer densities
`#(ℱ ∩ multisetBoxLayer k r) / #(multisetBoxLayer k r)` over `0 ≤ r ≤ multisetBoxMaxSum k` is at
most `1`. -/
theorem multisetBox_lym_inequality (hk : ∀ i, 1 ≤ k i)
    {ℱ : Finset ((i : ι) → Fin (k i))}
    (hℱ : IsAntichain (· ≤ ·) (ℱ : Set ((i : ι) → Fin (k i)))) :
    ∑ r ∈ Finset.range (multisetBoxMaxSum k + 1),
      (#(ℱ ∩ multisetBoxLayer k r) : ℝ) / (#(multisetBoxLayer k r) : ℝ) ≤ 1 := by
  let e := multisetBoxOrderIsoChainProd hk
  let 𝒜 : Finset ((i : ι) → Fin ((k i - 1) + 1)) := ℱ.map e.toEquiv.toEmbedding
  have h𝒜 : IsAntichain (· ≤ ·) (𝒜 : Set ((i : ι) → Fin ((k i - 1) + 1))) := by
    intro x hx y hy hne hle
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨w, hw, rfl⟩
    exact hℱ hu hw (fun h ↦ hne (congrArg _ h)) (e.le_iff_le.mp hle)
  have hbound := Order.sum_card_inter_rankLayer_div_le_one_of_isAntichain (𝕜 := ℝ) h𝒜
  rw [← multisetBoxMaxSum_def] at hbound
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans_le hbound
  have hinter : #(ℱ ∩ multisetBoxLayer k r) =
      #(𝒜 ∩ Order.rankLayer (Order.chainProdRank (fun i ↦ k i - 1)) r) := by
    refine Finset.card_bij (fun v _ ↦ e v)
      (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
    · rcases Finset.mem_inter.mp hv with ⟨hvℱ, hvr⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hvℱ,
        Order.mem_rankLayer_iff.mpr
          ((chainProdRank_multisetBoxOrderIsoChainProd hk v).trans
            (mem_multisetBoxLayer_iff.mp hvr))⟩
    · rcases Finset.mem_inter.mp hw with ⟨hw𝒜, hwr⟩
      rcases Finset.mem_map.mp hw𝒜 with ⟨u, huℱ, rfl⟩
      simpa only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply] using
        Finset.mem_inter.mpr ⟨huℱ, mem_multisetBoxLayer_iff.mpr
          ((chainProdRank_multisetBoxOrderIsoChainProd hk u).symm.trans
            (Order.mem_rankLayer_iff.mp hwr))⟩
  rw [hinter, card_multisetBoxLayer_eq_card_chainProdRank hk r]

/-- **Multi-layer chain-free density bound**: for `∀ i, 1 ≤ k i`, `m : ℕ`, and any `m`-chain-free
family `ℱ` in `(i : ι) → Fin (k i)`, the sum of normalized rank-layer densities
`#(ℱ ∩ multisetBoxLayer k r) / #(multisetBoxLayer k r)` over `0 ≤ r ≤ multisetBoxMaxSum k` is at
most `m`. -/
theorem multisetBox_sum_div_le_of_isChainFree (hk : ∀ i, 1 ≤ k i) {m : ℕ}
    {ℱ : Finset ((i : ι) → Fin (k i))}
    (hℱ : (ℱ : Set ((i : ι) → Fin (k i))).IsChainFree m) :
    ∑ r ∈ Finset.range (multisetBoxMaxSum k + 1),
      (#(ℱ ∩ multisetBoxLayer k r) : ℝ) / (#(multisetBoxLayer k r) : ℝ) ≤ (m : ℝ) := by
  simp_rw [multisetBoxLayer_def]
  exact (hasNormalizedMatching_multisetBox hk).sum_card_inter_rankLayer_div_le_of_isChainFree hℱ

/-- **Middle-diagonal `m`-Sperner bound for multiset boxes**: for `∀ i, 1 ≤ k i`, every `m : ℕ`
(unconditionally, with no upper bound on `m`), and any `m`-chain-free family `ℱ` in
`(i : ι) → Fin (k i)`, `#ℱ ≤ middleDiagonalSum k m`. -/
theorem card_le_middleDiagonalSum_of_isChainFree (hk : ∀ i, 1 ≤ k i) {m : ℕ}
    {ℱ : Finset ((i : ι) → Fin (k i))}
    (hℱ : (ℱ : Set ((i : ι) → Fin (k i))).IsChainFree m) :
    #ℱ ≤ middleDiagonalSum k m := by
  rw [middleDiagonalSum_def]
  simp_rw [multisetBoxLayer_def]
  exact (hasNormalizedMatching_multisetBox hk).card_le_sum_centralRankIndices_of_isChainFree
    (fun r hr ↦ by
      rw [← multisetBoxLayer_def, ← multisetBoxLayer_def]
      exact card_multisetBoxLayer_symm k hr)
    (by simpa only [multisetBoxLayer_def] using isUnimodalFin_card_multisetBoxLayer hk) hℱ

/-- `middleDiagonalSum k m` equals the maximum sum of `m` rank-layer cardinalities: for any set of
rank indices `S : Finset ℕ` with `#S ≤ m`,
`∑ r ∈ S, #(multisetBoxLayer k r) ≤ middleDiagonalSum k m`. -/
theorem sum_card_multisetBoxLayer_le_middleDiagonalSum (hk : ∀ i, 1 ≤ k i) {m : ℕ}
    {S : Finset ℕ} (hS : #S ≤ m) :
    ∑ r ∈ S, #(multisetBoxLayer k r) ≤ middleDiagonalSum k m := by
  let ℱ := S.biUnion (multisetBoxLayer k)
  have hdisj : (S : Set ℕ).PairwiseDisjoint (multisetBoxLayer k) := by
    intro r _ s _ hrs
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvr hvs
    exact hrs ((mem_multisetBoxLayer_iff.mp hvr).symm.trans (mem_multisetBoxLayer_iff.mp hvs))
  have hcf : (ℱ : Set ((i : ι) → Fin (k i))).IsChainFree m := by
    rw [Set.isChainFree_iff]
    intro f hmono
    by_contra hmem
    push Not at hmem
    have hstrict : StrictMono (multisetBoxRank ∘ f) :=
      fun _ _ hij ↦ multisetBoxRank_strictMono (hmono hij)
    let emb : Fin (m + 1) ↪ ℕ := ⟨multisetBoxRank ∘ f, hstrict.injective⟩
    have hsub : Finset.univ.map emb ⊆ S := fun r hr ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨s, hsS, hfs⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (hmem j))
      change multisetBoxRank (f j) ∈ S
      rwa [mem_multisetBoxLayer_iff.mp hfs]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rw [← Finset.card_biUnion hdisj]
  exact card_le_middleDiagonalSum_of_isChainFree hk hcf

/-- Sharpness of `card_le_middleDiagonalSum_of_isChainFree`: for every `k : ι → ℕ` and `m : ℕ`,
`Order.centralRankUnion (multisetBoxRank (k := k)) (multisetBoxMaxSum k) m` is `m`-chain-free and
has cardinality `middleDiagonalSum k m`. -/
theorem isChainFree_and_card_centralRankUnion_multisetBox (k : ι → ℕ) (m : ℕ) :
    ((Order.centralRankUnion (multisetBoxRank (k := k)) (multisetBoxMaxSum k) m :
        Finset ((i : ι) → Fin (k i))) : Set ((i : ι) → Fin (k i))).IsChainFree m ∧
      #(Order.centralRankUnion (multisetBoxRank (k := k)) (multisetBoxMaxSum k) m) =
        middleDiagonalSum k m :=
  ⟨Order.isChainFree_centralRankUnion (fun _ _ hxy ↦ multisetBoxRank_strictMono hxy)
      (multisetBoxMaxSum k) m,
    by rw [Order.card_centralRankUnion, middleDiagonalSum_def]; simp_rw [multisetBoxLayer_def]⟩

end MultisetBoxLYM

/-! ### 3. Exact bridge to `arithProgMeasure` and `2`-separated tuple sum anti-concentration -/

noncomputable section UnitFractionEngine

private lemma pi_uniformOfFinset_univ_real_finset {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (ℱ : Finset ((i : ι) → Fin (k i))) :
    (Measure.pi (fun i ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (k i))))).real
        (ℱ : Set ((i : ι) → Fin (k i))) =
      (#ℱ : ℝ) / (∏ i, (k i : ℝ)) := by
  classical
  have hne : ∀ i, Nonempty (Fin (k i)) := fun i ↦ ⟨⟨0, hk i⟩⟩
  let ν : (i : ι) → Measure (Fin (k i)) :=
    fun i ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (k i)))
  have hprob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
    have := hne i
    infer_instance
  have hsing : ∀ v : (i : ι) → Fin (k i),
      (Measure.pi ν).real {v} = (∏ i, (k i : ℝ))⁻¹ := fun v ↦ by
    rw [measureReal_def, Measure.pi_singleton]
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), ν i {v i} = (k i : ℝ≥0∞)⁻¹ := fun i _ ↦ by
      rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.prod_congr rfl hterm, ENNReal.toReal_prod, ← Finset.prod_inv_distrib]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum : ∀ T : Finset ((i : ι) → Fin (k i)),
      (Measure.pi ν).real (T : Set ((i : ι) → Fin (k i))) =
        ∑ v ∈ T, (Measure.pi ν).real {v} := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using ha)) s.measurableSet,
        Finset.sum_insert ha, ih]
  rw [hsum ℱ, Finset.sum_congr rfl (fun v _ ↦ hsing v), Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

private lemma pi_map_uniformOfFinset_univ_sum_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (a : (i : ι) → Fin (k i) → ℝ)
    {E : Set ℝ} (hE : MeasurableSet E) [DecidablePred (· ∈ E)] :
    (Measure.pi (fun i ↦
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin (k i)))).map (a i))).real
        {z : ι → ℝ | (∑ i, z i) ∈ E} =
      (#(Finset.univ.filter (fun v : (i : ι) → Fin (k i) ↦ (∑ i, a i (v i)) ∈ E)) : ℝ) /
        (∏ i, (k i : ℝ)) := by
  have hne : ∀ i, Nonempty (Fin (k i)) := fun i ↦ ⟨⟨0, hk i⟩⟩
  let ν : (i : ι) → Measure (Fin (k i)) :=
    fun i ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin (k i)))
  have hprob_ν : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
    have := hne i
    infer_instance
  have hprob_map : ∀ i, IsProbabilityMeasure ((ν i).map (a i)) := fun i ↦
    ⟨by rw [Measure.map_apply (measurable_of_countable (a i)) .univ, Set.preimage_univ,
      measure_univ]⟩
  let Φ : ((i : ι) → Fin (k i)) → (ι → ℝ) := fun v i ↦ a i (v i)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_of_countable (a i)).comp (measurable_pi_apply i)
  have hpi : Measure.pi (fun i ↦ (ν i).map (a i)) = (Measure.pi ν).map Φ :=
    (Measure.pi_map_pi fun i ↦ (measurable_of_countable (a i)).aemeasurable).symm
  have hmS : MeasurableSet {z : ι → ℝ | (∑ i, z i) ∈ E} := hE.preimage (by fun_prop)
  rw [hpi, map_measureReal_apply hΦ hmS]
  have hpre : Φ ⁻¹' {z : ι → ℝ | (∑ i, z i) ∈ E} =
      ((Finset.univ.filter (fun v : (i : ι) → Fin (k i) ↦ (∑ i, a i (v i)) ∈ E) :
          Finset ((i : ι) → Fin (k i))) : Set ((i : ι) → Fin (k i))) := by
    ext v
    simp [Φ]
  rw [hpre, pi_uniformOfFinset_univ_real_finset hk]

private lemma map_arithProgAtom_uniformOfFinset_univ (m : ℕ) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).map
        (fun j : Fin m ↦ ((2 * (j : ℤ) - (m : ℤ) + 1 : ℤ) : ℝ)) =
      arithProgMeasure m := by
  let g : Fin m → ℤ := fun j ↦ 2 * (j : ℤ) - (m : ℤ) + 1
  have hbij : Set.BijOn g (Set.univ : Set (Fin m)) (arithProgSupport m : Set ℤ) := by
    refine ⟨fun j _ ↦ Finset.mem_coe.mpr (mem_arithProgSupport_iff.mpr ⟨j.1, j.isLt, rfl⟩),
      fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp only [g] at h; omega), fun z hz ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_arithProgSupport_iff.mp (Finset.mem_coe.mp hz)
    exact ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
  have hmap_int : (Measure.uniformOfFinset (Finset.univ : Finset (Fin m))).map g =
      arithProgIntMeasure m := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
      arithProgIntMeasure_eq_uniformOn]
    exact hbij.map_uniformOn
  rw [arithProgMeasure_def, ← hmap_int,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Coordinate-sum identity for centered step-`2` arithmetic-progression atoms: for `∀ i, 1 ≤ k i`
and `v : (i : ι) → Fin (k i)`,
`∑ i, (2 * v i - k i + 1) = 2 * multisetBoxRank v - multisetBoxMaxSum k` in `ℤ`. -/
theorem sum_arithProgAtom_eq_two_mul_rank_sub {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) (v : (i : ι) → Fin (k i)) :
    (∑ i, (2 * ((v i : ℕ) : ℤ) - (k i : ℤ) + 1)) =
      2 * (multisetBoxRank v : ℤ) - (multisetBoxMaxSum k : ℤ) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      (2 * ((v i : ℕ) : ℤ) - (k i : ℤ) + 1) =
        2 * ((v i : ℕ) : ℤ) - ((k i - 1 : ℕ) : ℤ) := fun i _ ↦ by
    have := hk i
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    multisetBoxRank_def, multisetBoxMaxSum_def]
  push_cast
  rfl

/-- Exact reflection equivalence on `[0, N]`: for `r ≤ N` and every `ℓ : ℕ`,
`2 * r - N ∈ (-ℓ, ℓ]` holds in `ℤ` if and only if `N - r ∈ Order.centralRankIndices N ℓ`. -/
theorem mem_Ioc_neg_iff_sub_mem_centralRankIndices {N r : ℕ} (hr : r ≤ N) (ℓ : ℕ) :
    (-(ℓ : ℤ) < 2 * (r : ℤ) - (N : ℤ) ∧ 2 * (r : ℤ) - (N : ℤ) ≤ (ℓ : ℤ)) ↔
      N - r ∈ Order.centralRankIndices N ℓ := by
  rw [Order.mem_centralRankIndices_iff]
  omega

/-- Exact tuple-count identity for centered step-`2` arithmetic-progression sums: for `∀ i, 1 ≤ k i`
and every `ℓ : ℕ`, the number of tuples `v : (i : ι) → Fin (k i)` whose corresponding atom sum lies
in `(-ℓ, ℓ]` equals `middleDiagonalSum k ℓ`. -/
theorem card_filter_arithProgAtom_sum_Ioc_eq_middleDiagonalSum {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (ℓ : ℕ)
    [DecidablePred (· ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ))] :
    #(Finset.univ.filter (fun v : (i : ι) → Fin (k i) ↦
        (∑ i, ((2 * ((v i : ℕ) : ℤ) - (k i : ℤ) + 1 : ℤ) : ℝ)) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ))) =
      middleDiagonalSum k ℓ := by
  rw [ ← (isChainFree_and_card_centralRankUnion_multisetBox k ℓ).2]
  refine Finset.card_bij (fun v _ ↦ fun i ↦ (v i).rev)
    (fun v hv ↦ ?_) (fun u _ w _ h ↦ funext fun i ↦ Fin.rev_injective (congrFun h i))
    (fun w hw ↦ ⟨fun i ↦ (w i).rev, ?_, funext fun i ↦ Fin.rev_rev (w i)⟩)
  · have hv_ioc := (Finset.mem_filter.mp hv).2
    have hsum : (∑ i, ((2 * ((v i : ℕ) : ℤ) - (k i : ℤ) + 1 : ℤ) : ℝ)) =
        ((2 * (multisetBoxRank v : ℤ) - (multisetBoxMaxSum k : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_sum, sum_arithProgAtom_eq_two_mul_rank_sub hk v]
    rw [hsum, Set.mem_Ioc] at hv_ioc
    have hint : -(ℓ : ℤ) < 2 * (multisetBoxRank v : ℤ) - (multisetBoxMaxSum k : ℤ) ∧
        2 * (multisetBoxRank v : ℤ) - (multisetBoxMaxSum k : ℤ) ≤ (ℓ : ℤ) :=
      ⟨by exact_mod_cast hv_ioc.1, by exact_mod_cast hv_ioc.2⟩
    rw [Order.mem_centralRankUnion_iff, multisetBoxRank_rev]
    exact (mem_Ioc_neg_iff_sub_mem_centralRankIndices (multisetBoxRank_le_maxSum v) ℓ).mp hint
  · rw [Order.mem_centralRankUnion_iff] at hw
    have hw_le : multisetBoxRank w ≤ multisetBoxMaxSum k := multisetBoxRank_le_maxSum w
    have hrev_rank : multisetBoxRank (fun i ↦ (w i).rev) =
        multisetBoxMaxSum k - multisetBoxRank w := multisetBoxRank_rev w
    have hsub_eq : multisetBoxMaxSum k - multisetBoxRank (fun i ↦ (w i).rev) =
        multisetBoxRank w := by omega
    have hint := (mem_Ioc_neg_iff_sub_mem_centralRankIndices
      (multisetBoxRank_le_maxSum (fun i ↦ (w i).rev)) ℓ).mpr (hsub_eq.symm ▸ hw)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum : (∑ i, ((2 * ((((w i).rev : ℕ)) : ℤ) - (k i : ℤ) + 1 : ℤ) : ℝ)) =
        ((2 * (multisetBoxRank (fun i ↦ (w i).rev) : ℤ) -
          (multisetBoxMaxSum k : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_sum, sum_arithProgAtom_eq_two_mul_rank_sub hk (fun i ↦ (w i).rev)]
    rw [hsum, Set.mem_Ioc]
    exact ⟨by exact_mod_cast hint.1, by exact_mod_cast hint.2⟩

/-- **Exact product-measure bridge for `arithProgMeasure`**: for `∀ i, 1 ≤ k i` and every `ℓ : ℕ`,
the mass assigned by `Measure.pi (fun i ↦ arithProgMeasure (k i))` to the centered sum event
`{z | (∑ i, z i) ∈ (-ℓ, ℓ]}` equals `(middleDiagonalSum k ℓ : ℝ) / (∏ i, (k i : ℝ))`. -/
theorem arithProgMeasure_pi_sum_Ioc_neg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (ℓ : ℕ) :
    (Measure.pi (fun i ↦ arithProgMeasure (k i))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} =
      (middleDiagonalSum k ℓ : ℝ) / (∏ i, (k i : ℝ)) := by
  classical
  have hfun : (fun i ↦ arithProgMeasure (k i)) =
      fun i ↦ (Measure.uniformOfFinset (Finset.univ : Finset (Fin (k i)))).map
        (fun j : Fin (k i) ↦ ((2 * (j : ℤ) - (k i : ℤ) + 1 : ℤ) : ℝ)) :=
    funext fun i ↦ (map_arithProgAtom_uniformOfFinset_univ (k i)).symm
  rw [hfun, pi_map_uniformOfFinset_univ_sum_real hk _ measurableSet_Ioc,
    card_filter_arithProgAtom_sum_Ioc_eq_middleDiagonalSum hk ℓ]

private lemma sum_fin_succ_sub_castSucc {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (∑ t : Fin m, (g t.succ - g t.castSucc)) = g (Fin.last m) - g 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun j ↦ g j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- **`ℓ`-chain-freeness of `2`-separated tuple sums in `(x - ℓ, x + ℓ]`**: if each coordinate map
`a i : Fin (k i) → ℝ` is sorted and `2`-separated (`u < w → 2 ≤ a i w - a i u`), then for every
`ℓ : ℕ` and `x : ℝ`, the family of tuples `v : (i : ι) → Fin (k i)` with
`∑ i, a i (v i) ∈ (x - ℓ, x + ℓ]` is `ℓ`-chain-free. -/
theorem isChainFree_filter_twoSeparated_tuple_sum_Ioc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} {a : (i : ι) → Fin (k i) → ℝ}
    (ha : ∀ i (u w : Fin (k i)), u < w → 2 ≤ a i w - a i u) (ℓ : ℕ) (x : ℝ)
    [DecidablePred (· ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ)))] :
    ((Finset.univ.filter (fun v : (i : ι) → Fin (k i) ↦
        (∑ i, a i (v i)) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))) :
          Finset ((i : ι) → Fin (k i))) : Set ((i : ι) → Fin (k i))).IsChainFree ℓ := by
  rw [Set.isChainFree_iff]
  intro f hmono
  by_contra hmem
  push Not at hmem
  let g : Fin (ℓ + 1) → ℝ := fun t ↦ ∑ i, a i (f t i)
  have hstep : ∀ t : Fin ℓ, 2 ≤ g t.succ - g t.castSucc := fun t ↦ by
    have hlt : f t.castSucc < f t.succ := hmono Fin.castSucc_lt_succ
    rw [Pi.lt_def] at hlt
    rcases hlt with ⟨hle, i₀, hi₀⟩
    have hcoord_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ a i (f t.succ i) - a i (f t.castSucc i) := fun i _ ↦ by
      rcases eq_or_lt_of_le (hle i) with heq | hlt_i
      · rw [heq, sub_self]
      · linarith [ha i (f t.castSucc i) (f t.succ i) hlt_i]
    calc (2 : ℝ)
        ≤ a i₀ (f t.succ i₀) - a i₀ (f t.castSucc i₀) := ha i₀ _ _ hi₀
      _ ≤ ∑ i, (a i (f t.succ i) - a i (f t.castSucc i)) :=
          Finset.single_le_sum hcoord_nonneg (Finset.mem_univ i₀)
      _ = g t.succ - g t.castSucc := Finset.sum_sub_distrib _ _
  have htele : 2 * (ℓ : ℝ) ≤ g (Fin.last ℓ) - g 0 := by
    calc 2 * (ℓ : ℝ)
        = ∑ _t : Fin ℓ, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ t : Fin ℓ, (g t.succ - g t.castSucc) := Finset.sum_le_sum fun t _ ↦ hstep t
      _ = g (Fin.last ℓ) - g 0 := sum_fin_succ_sub_castSucc g
  have h0 : g 0 ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ)) :=
    (Finset.mem_filter.mp (Finset.mem_coe.mp (hmem 0))).2
  have hlast : g (Fin.last ℓ) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ)) :=
    (Finset.mem_filter.mp (Finset.mem_coe.mp (hmem (Fin.last ℓ)))).2
  linarith [h0.1, hlast.2]

/-- **`2`-separated tuple sum anti-concentration bound**: for `∀ i, 1 ≤ k i`, sorted `2`-separated
coordinate maps `a i : Fin (k i) → ℝ` (`u < w → 2 ≤ a i w - a i u`), and every `ℓ : ℕ` and `x : ℝ`,
at most `middleDiagonalSum k ℓ` tuples `v : (i : ι) → Fin (k i)` satisfy
`∑ i, a i (v i) ∈ (x - ℓ, x + ℓ]`. -/
theorem twoSeparated_tuple_sum_Ioc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) {a : (i : ι) → Fin (k i) → ℝ}
    (ha : ∀ i (u w : Fin (k i)), u < w → 2 ≤ a i w - a i u) (ℓ : ℕ) (x : ℝ)
    [DecidablePred (· ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ)))] :
    #(Finset.univ.filter (fun v : (i : ι) → Fin (k i) ↦
        (∑ i, a i (v i)) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ)))) ≤
      middleDiagonalSum k ℓ :=
  card_le_middleDiagonalSum_of_isChainFree hk
    (isChainFree_filter_twoSeparated_tuple_sum_Ioc ha ℓ x)

/-- **`2`-separated uniform Finset product anti-concentration bound**: if each `μ i` (`i : ι`) is
the uniform distribution `Measure.uniformOfFinset (S i)` on a `k i`-element `2`-separated finite
set `S i ⊆ ℝ` (`#(S i) = k i`, `1 ≤ k i`, and `2 ≤ |u - w|` for distinct `u, w ∈ S i`), then for
every `ℓ : ℕ` and `x : ℝ`,
`(Measure.pi μ).real {z | (∑ i, z i) ∈ (x - ℓ, x + ℓ]} ≤
  (Measure.pi (fun i ↦ arithProgMeasure (k i))).real {z | (∑ i, z i) ∈ (-ℓ, ℓ]}`. -/
theorem twoSeparated_uniformOfFinset_pi_sum_Ioc_le {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) {S : ι → Finset ℝ}
    (hcard : ∀ i, #(S i) = k i)
    (hsep : ∀ i, ∀ u ∈ S i, ∀ w ∈ S i, u ≠ w → 2 ≤ |u - w|)
    {μ : ι → Measure ℝ} (hμ : ∀ i, μ i = Measure.uniformOfFinset (S i))
    (ℓ : ℕ) (x : ℝ) :
    (Measure.pi μ).real {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi (fun i ↦ arithProgMeasure (k i))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  classical
  let e : (i : ι) → Fin (k i) ≃o S i := fun i ↦ (S i).orderIsoOfFin (hcard i)
  let a : (i : ι) → Fin (k i) → ℝ := fun i j ↦ (e i j).1
  have ha : ∀ i (u w : Fin (k i)), u < w → 2 ≤ a i w - a i u := fun i u w huw ↦ by
    have hlt : a i u < a i w := (e i).strictMono huw
    have habs := hsep i (a i w) (e i w).2 (a i u) (e i u).2 hlt.ne'
    rwa [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at habs
  have hμ_eq : μ = fun i ↦
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (k i)))).map (a i) := by
    ext i : 1
    rw [hμ i, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
    symm
    refine Set.BijOn.map_uniformOn ⟨fun j _ ↦ (e i j).2,
      fun j₁ _ j₂ _ h ↦ (e i).injective (Subtype.ext h), fun y hy ↦ ?_⟩
    exact ⟨(e i).symm ⟨y, hy⟩, Set.mem_univ _,
      congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hy⟩)⟩
  rw [hμ_eq, pi_map_uniformOfFinset_univ_sum_real hk a measurableSet_Ioc,
    arithProgMeasure_pi_sum_Ioc_neg_eq hk ℓ]
  refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (k i))
  exact_mod_cast twoSeparated_tuple_sum_Ioc_le hk ha ℓ x

/-- `arithProgMeasure k` coincides with `Measure.uniformOfFinset` on the `k`-element `2`-separated
real Finset `(arithProgSupport k).map ⟨Int.cast, Int.cast_injective⟩`. -/
theorem arithProgMeasure_eq_uniformOfFinset_map (k : ℕ) :
    arithProgMeasure k =
      Measure.uniformOfFinset
        ((arithProgSupport k).map ⟨(Int.cast : ℤ → ℝ), Int.cast_injective⟩) := by
  rw [arithProgMeasure_def, arithProgIntMeasure_eq_uniformOn,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact Function.Embedding.map_uniformOn_finset ⟨(Int.cast : ℤ → ℝ), Int.cast_injective⟩
    (arithProgSupport k)

/-- **Centered interval attainment for products of `arithProgMeasure`**: for `∀ i, 1 ≤ k i` and
every `ℓ : ℕ` and `x : ℝ`, no half-open interval `(x, x + 2 * ℓ]` of length `2 * ℓ` has greater
probability under `Measure.pi (fun i ↦ arithProgMeasure (k i))` than the centered interval
`(-ℓ, ℓ]`. -/
theorem arithProgMeasure_pi_sum_Ioc_le_centered {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (ℓ : ℕ) (x : ℝ) :
    (Measure.pi (fun i ↦ arithProgMeasure (k i))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + 2 * (ℓ : ℝ))} ≤
      (Measure.pi (fun i ↦ arithProgMeasure (k i))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  let S : ι → Finset ℝ :=
    fun i ↦ (arithProgSupport (k i)).map ⟨(Int.cast : ℤ → ℝ), Int.cast_injective⟩
  have hcard : ∀ i, #(S i) = k i := fun i ↦ by
    rw [Finset.card_map, card_arithProgSupport]
  have hsep : ∀ i, ∀ u ∈ S i, ∀ w ∈ S i, u ≠ w → 2 ≤ |u - w| := fun i u hu w hw huw ↦ by
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_map.mp hw
    have hz_ne : z₁ ≠ z₂ := fun h ↦ huw (congrArg _ h)
    have h2 : ((2 : ℤ) : ℝ) ≤ (|z₁ - z₂| : ℤ) :=
      Int.cast_le.mpr (two_le_abs_sub_of_mem_arithProgSupport hz₁ hz₂ hz_ne)
    simpa [← Int.cast_sub, ← Int.cast_abs] using h2
  have hIoc : Set.Ioc x (x + 2 * (ℓ : ℝ)) =
      Set.Ioc ((x + (ℓ : ℝ)) - (ℓ : ℝ)) ((x + (ℓ : ℝ)) + (ℓ : ℝ)) := by
    congr 1 <;> ring
  rw [hIoc]
  exact twoSeparated_uniformOfFinset_pi_sum_Ioc_le hk hcard hsep
    (fun i ↦ arithProgMeasure_eq_uniformOfFinset_map (k i)) ℓ (x + (ℓ : ℝ))

/-- **Exact Lévy concentration at scale `2 * ℓ` for products of `arithProgMeasure`**: for
`∀ i, 1 ≤ k i` and every `ℓ : ℕ`, `levyConcHalfOpen` of `∑ i, z i` under
`Measure.pi (fun i ↦ arithProgMeasure (k i))` at scale `2 * ℓ` is attained on `(-ℓ, ℓ]`. -/
theorem levyConc_sum_pi_arithProgMeasure {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (ℓ : ℕ) :
    levyConcHalfOpen (fun z : ι → ℝ ↦ ∑ i, z i)
        (Measure.pi (fun i ↦ arithProgMeasure (k i))) (2 * (ℓ : ℝ)) =
      (Measure.pi (fun i ↦ arithProgMeasure (k i))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  have _ : ∀ i, IsProbabilityMeasure (arithProgMeasure (k i)) :=
    fun i ↦ isProbabilityMeasure_arithProgMeasure (hk i)
  have hm : Measurable (fun z : ι → ℝ ↦ ∑ i, z i) := by fun_prop
  have _ : IsProbabilityMeasure
      ((Measure.pi (fun i ↦ arithProgMeasure (k i))).map (fun z : ι → ℝ ↦ ∑ i, z i)) :=
    ⟨by rw [Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩
  refine le_antisymm ?_ ?_
  · rw [levyConcHalfOpen_def,
      levyConcMeasure_le_iff
        ((Measure.pi (fun i ↦ arithProgMeasure (k i))).map (fun z : ι → ℝ ↦ ∑ i, z i))]
    intro x
    rw [map_measureReal_apply hm measurableSet_Ioc]
    exact arithProgMeasure_pi_sum_Ioc_le_centered hk ℓ x
  · have hge := probReal_Ioc_le_levyConcHalfOpen
      (P := Measure.pi (fun i ↦ arithProgMeasure (k i))) hm.aemeasurable (2 * (ℓ : ℝ)) (-(ℓ : ℝ))
    have hset : {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (-(ℓ : ℝ) + 2 * (ℓ : ℝ))} =
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
      congr 1 with z
      have heq : -(ℓ : ℝ) + 2 * (ℓ : ℝ) = (ℓ : ℝ) := by ring
      rw [heq]
    rwa [hset] at hge

/-- Unit-fraction `juskeviciusMeasure` form of the `2`-separated uniform Finset product bound: if
each `μ i` (`i : ι`) equals `Measure.uniformOfFinset (S i)` on a `k i`-element `2`-separated
Finset `S i ⊆ ℝ` (`1 ≤ k i`), then for every `ℓ : ℕ` and `x : ℝ`,
`(Measure.pi μ).real {z | ∑ i, z i ∈ (x - ℓ, x + ℓ]} ≤
  (Measure.pi (fun i ↦ juskeviciusMeasure (1 / k i))).real {z | ∑ i, z i ∈ (-ℓ, ℓ]}`. -/
theorem twoSeparated_uniformOfFinset_pi_sum_Ioc_le_juskeviciusMeasure {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) {S : ι → Finset ℝ}
    (hcard : ∀ i, #(S i) = k i)
    (hsep : ∀ i, ∀ u ∈ S i, ∀ w ∈ S i, u ≠ w → 2 ≤ |u - w|)
    {μ : ι → Measure ℝ} (hμ : ∀ i, μ i = Measure.uniformOfFinset (S i))
    (ℓ : ℕ) (x : ℝ) :
    (Measure.pi μ).real {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (x - (ℓ : ℝ)) (x + (ℓ : ℝ))} ≤
      (Measure.pi (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ)))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  have heq : (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))) =
      fun i ↦ arithProgMeasure (k i) :=
    funext fun i ↦ juskeviciusMeasure_inv_nat (hk i)
  rw [heq]
  exact twoSeparated_uniformOfFinset_pi_sum_Ioc_le hk hcard hsep hμ ℓ x

/-- Unit-fraction `juskeviciusMeasure` form of centered interval attainment: for `∀ i, 1 ≤ k i`
and every `ℓ : ℕ` and `x : ℝ`,
`(Measure.pi (fun i ↦ juskeviciusMeasure (1 / k i))).real {z | ∑ i, z i ∈ (x, x + 2 * ℓ]} ≤
  (Measure.pi (fun i ↦ juskeviciusMeasure (1 / k i))).real {z | ∑ i, z i ∈ (-ℓ, ℓ]}`. -/
theorem juskeviciusMeasure_inv_nat_pi_sum_Ioc_le_centered {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) (ℓ : ℕ) (x : ℝ) :
    (Measure.pi (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ)))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc x (x + 2 * (ℓ : ℝ))} ≤
      (Measure.pi (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ)))).real
        {z : ι → ℝ | (∑ i, z i) ∈ Set.Ioc (-(ℓ : ℝ)) (ℓ : ℝ)} := by
  have heq : (fun i ↦ juskeviciusMeasure (1 / (k i : ℝ))) =
      fun i ↦ arithProgMeasure (k i) :=
    funext fun i ↦ juskeviciusMeasure_inv_nat (hk i)
  rw [heq]
  exact arithProgMeasure_pi_sum_Ioc_le_centered hk ℓ x

end UnitFractionEngine

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ι = Fin 2`, `k = ![2, 3]`, `ℓ = 1` -/

section Witnesses

/-- Concrete evaluation on `ι = Fin 2`, `k = ![2, 3]`: `multisetBoxMaxSum ![2, 3] = 3` and
`middleDiagonalSum ![2, 3] 1 = 2`. -/
theorem middleDiagonalSum_two_three_one :
    multisetBoxMaxSum ![2, 3] = 3 ∧ middleDiagonalSum ![2, 3] 1 = 2 := by
  decide

/-- Concrete `[Nontrivial]` witness on `ι = Fin 2`, `k = ![2, 3]`, `ℓ = 1`: the multiset box
`(i : Fin 2) → Fin (![2, 3] i)` is nontrivial, `middleDiagonalSum ![2, 3] 1 = 2`, and the centered
interval `(-1, 1]` has exact probability `1 / 3` (attaining `levyConcHalfOpen` at scale `2`) under
the product `arithProgMeasure 2 × arithProgMeasure 3`. -/
theorem arithProgMeasure_pi_two_three_centered_witness :
    Nontrivial ((i : Fin 2) → Fin (![2, 3] i)) ∧
      middleDiagonalSum ![2, 3] 1 = 2 ∧
      (Measure.pi (fun i : Fin 2 ↦ arithProgMeasure (![2, 3] i))).real
          {z : Fin 2 → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} = 1 / 3 ∧
      levyConcHalfOpen (fun z : Fin 2 → ℝ ↦ ∑ i, z i)
          (Measure.pi (fun i : Fin 2 ↦ arithProgMeasure (![2, 3] i))) 2 = 1 / 3 := by
  have hk : ∀ i : Fin 2, 1 ≤ (![2, 3] : Fin 2 → ℕ) i := by decide
  have h2 : ∀ i : Fin 2, 2 ≤ (![2, 3] : Fin 2 → ℕ) i := by decide
  have hnt : Nontrivial ((i : Fin 2) → Fin (![2, 3] i)) := by
    refine ⟨fun i ↦ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hk i)⟩,
      fun i ↦ ⟨1, h2 i⟩, fun h ↦ ?_⟩
    have h0 := congrArg (fun v ↦ (v 0 : ℕ)) h
    dsimp only at h0
    omega
  have hprob : (Measure.pi (fun i : Fin 2 ↦ arithProgMeasure (![2, 3] i))).real
      {z : Fin 2 → ℝ | (∑ i, z i) ∈ Set.Ioc (-1 : ℝ) 1} = 1 / 3 := by
    have heq := arithProgMeasure_pi_sum_Ioc_neg_eq hk 1
    rw [Nat.cast_one] at heq
    rw [heq, middleDiagonalSum_two_three_one.2, Fin.prod_univ_two]
    norm_num
  have hconc : levyConcHalfOpen (fun z : Fin 2 → ℝ ↦ ∑ i, z i)
      (Measure.pi (fun i : Fin 2 ↦ arithProgMeasure (![2, 3] i))) 2 = 1 / 3 := by
    have h := levyConc_sum_pi_arithProgMeasure hk 1
    rw [Nat.cast_one, mul_one] at h
    exact h.trans hprob
  exact ⟨hnt, middleDiagonalSum_two_three_one.2, hprob, hconc⟩

end Witnesses

end Papers.arxiv_2201_09861

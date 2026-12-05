module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antal Joós, "Perfect packing of squares",
   arXiv:2212.04121, https://arxiv.org/abs/2212.04121. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04121.Boxes
public import Papers.arxiv_2212_04121.PSeriesBounds
public import Papers.arxiv_2212_04121.AlgorithmB
public import Papers.arxiv_2212_04121.AlgorithmC

import Mathlib.Tactic

/-!
# Main Perfect Packing Theorems and Errata Witnesses

Formalizes the perfect square packing theorems in rectangles and squares for
`t ∈ [Real.logb 3 2, 2 / 3]`, Paulhus's initial three-square configuration, joint non-vacuity of the
algorithmic hypotheses, and compiling witnesses for source discrepancies from Antal Joós,
*Perfect packing of squares*.

## Main declarations

- `IsPerfectSquarePackingInRect`, `IsPerfectSquarePackingInSquare`,
  `tsum_sq_squareSide_subtype_eq`, `isPerfectSquarePackingInRect_iff_tsum`,
  `isPerfectSquarePackingInSquare_iff_tsum`, `isPerfectSquarePackingInSquare_iff_rect`:
  perfect square packing predicates in rectangles and squares and their series area forms.
- `paulhusInitPos`, `paulhusBox₁`, `paulhusBox₂`, `paulhusBox₃`, `paulhusBoxes`,
  `paulhusBoxes_nonempty`, `paulhusBoxes_disjoint`, `paulhusBoxes_closedRegion_subset`,
  `paulhusBoxes_disjoint_initSquares`, `paulhusBoxes_area_sub_eq`, `paulhusBoxes_area_eq`,
  `paulhusBoxes_height_eq`, `paulhusBoxes_height_le`: Paulhus three-square placement and remaining
  box estimates.
- `theorem2_perfectPacking`: perfect packing in `[0, realZeta (2 * t)] × [0, 1]` for
  `Real.logb 3 2 ≤ t ≤ 2 / 3`.
- `theorem1_perfectPacking`, `theorem1_perfectPacking_eval`: specializations at `t = 2 / 3`.
- `remark1_perfectPacking_square`: constructive perfect packing in the square of side
  `Real.sqrt (realZeta (4 / 3))` at `t = 2 / 3`.
- `lemma4_lemma5_joint_nonvacuity`: joint non-vacuity witness on the 3-box Paulhus configuration.
- `erratum_algCVerbatim_misses_n`: compiling witness for the `(c1)` starting-index discrepancy.

## Source correspondence

- Section 2, Theorem 1: `theorem1_perfectPacking`, `theorem1_perfectPacking_eval`.
- Section 2, Theorem 2: `theorem2_perfectPacking`.
- Section 5, Remark 1: `remark1_perfectPacking_square`.
- Section 5, Paulhus initial configuration: `paulhusInitPos`, `paulhusBoxes` and associated
  lemmas.
- Section 5, Lemma 4 and Lemma 5: `lemma4_lemma5_joint_nonvacuity`.

## Formalization Notes

- Section 4, step `(c1)`: `erratum_algCVerbatim_misses_n` shows that starting at `n₁ = n + 1` leaves
  square `S^t_n` unplaced at `(0, 0)` outside every box of the initial Paulhus collection.
-/

public section

open PaperLib

namespace Papers.arxiv_2212_04121

/-! ### Perfect square packing predicates -/

/-- A family of squares `{S^t_n | n ≥ 1}` admits a perfect packing in `[0, W] × [0, H]` if
`1 / 2 < t`, the container area `W * H` equals the total square area `realZeta (2 * t)`, and
the squares admit an axis-parallel rectangle packing in `[0, W] × [0, H]`. -/
@[expose] def IsPerfectSquarePackingInRect (t W H : ℝ) : Prop :=
  1 / 2 < t ∧ W * H = realZeta (2 * t) ∧
    EuclideanGeometry.HasAxisParallelRectPacking
      (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1)
      (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) W H

/-- Unfolding lemma for `IsPerfectSquarePackingInRect`. -/
theorem isPerfectSquarePackingInRect_def (t W H : ℝ) :
    IsPerfectSquarePackingInRect t W H =
      (1 / 2 < t ∧ W * H = realZeta (2 * t) ∧
        EuclideanGeometry.HasAxisParallelRectPacking
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1)
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) W H) :=
  rfl

/-- Characterization of `IsPerfectSquarePackingInRect`. -/
@[simp, grind =]
theorem isPerfectSquarePackingInRect_iff {t W H : ℝ} :
    IsPerfectSquarePackingInRect t W H ↔
      1 / 2 < t ∧ W * H = realZeta (2 * t) ∧
        EuclideanGeometry.HasAxisParallelRectPacking
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1)
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) W H :=
  Iff.rfl

/-- A family of squares `{S^t_n | n ≥ 1}` admits a perfect packing in `[0, L]^2` if `1 / 2 < t`,
`L ^ 2 = realZeta (2 * t)`, and the squares admit an axis-parallel square packing in `[0, L]^2`. -/
@[expose] def IsPerfectSquarePackingInSquare (t L : ℝ) : Prop :=
  1 / 2 < t ∧ L ^ 2 = realZeta (2 * t) ∧
    EuclideanGeometry.HasAxisParallelSquarePacking
      (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) L

/-- Unfolding lemma for `IsPerfectSquarePackingInSquare`. -/
theorem isPerfectSquarePackingInSquare_def (t L : ℝ) :
    IsPerfectSquarePackingInSquare t L =
      (1 / 2 < t ∧ L ^ 2 = realZeta (2 * t) ∧
        EuclideanGeometry.HasAxisParallelSquarePacking
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) L) :=
  rfl

/-- Characterization of `IsPerfectSquarePackingInSquare`. -/
@[simp, grind =]
theorem isPerfectSquarePackingInSquare_iff {t L : ℝ} :
    IsPerfectSquarePackingInSquare t L ↔
      1 / 2 < t ∧ L ^ 2 = realZeta (2 * t) ∧
        EuclideanGeometry.HasAxisParallelSquarePacking
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) L :=
  Iff.rfl

/-- The total area of the squares `{S^t_n | n ≥ 1}`, indexed by `{n : ℕ // 1 ≤ n}`, equals
`realZeta (2 * t)` for `1 / 2 < t`. -/
theorem tsum_sq_squareSide_subtype_eq (t : ℝ) (ht : 1 / 2 < t) :
    ∑' j : {n : ℕ // 1 ≤ n}, (squareSide t j.1) ^ 2 = realZeta (2 * t) := by
  let e : {n : ℕ // 1 ≤ n} ≃ ℕ :=
    { toFun := fun j ↦ j.1 - 1
      invFun := fun n ↦ ⟨n + 1, Nat.le_add_left 1 n⟩
      left_inv := fun j ↦ Subtype.ext (Nat.sub_add_cancel j.2)
      right_inv := fun n ↦ Nat.add_sub_cancel n 1 }
  have hcongr : (∑' j : {n : ℕ // 1 ≤ n}, (squareSide t j.1) ^ 2) =
      ∑' j : {n : ℕ // 1 ≤ n}, (squareSide t (e j + 1)) ^ 2 := by
    refine tsum_congr fun j ↦ ?_
    dsimp [e]
    rw [Nat.sub_add_cancel j.2]
  rw [hcongr, Equiv.tsum_eq e (fun n : ℕ ↦ (squareSide t (n + 1)) ^ 2),
    tsum_sq_squareSide_eq t ht]

/-- Characterization of `IsPerfectSquarePackingInRect` equating the container area `W * H`
directly to the total area `∑' j : {n : ℕ // 1 ≤ n}, (squareSide t j.1) ^ 2` of the squares
`{S^t_n | n ≥ 1}`. -/
theorem isPerfectSquarePackingInRect_iff_tsum {t W H : ℝ} :
    IsPerfectSquarePackingInRect t W H ↔
      1 / 2 < t ∧ W * H = ∑' j : {n : ℕ // 1 ≤ n}, (squareSide t j.1) ^ 2 ∧
        EuclideanGeometry.HasAxisParallelRectPacking
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1)
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) W H := by
  rw [isPerfectSquarePackingInRect_iff]
  refine ⟨fun ⟨ht, harea, hpack⟩ ↦
      ⟨ht, harea.trans (tsum_sq_squareSide_subtype_eq t ht).symm, hpack⟩,
    fun ⟨ht, harea, hpack⟩ ↦
      ⟨ht, harea.trans (tsum_sq_squareSide_subtype_eq t ht), hpack⟩⟩

/-- Characterization of `IsPerfectSquarePackingInSquare` equating the container area `L ^ 2`
directly to the total area `∑' j : {n : ℕ // 1 ≤ n}, (squareSide t j.1) ^ 2` of the squares
`{S^t_n | n ≥ 1}`. -/
theorem isPerfectSquarePackingInSquare_iff_tsum {t L : ℝ} :
    IsPerfectSquarePackingInSquare t L ↔
      1 / 2 < t ∧ L ^ 2 = ∑' j : {n : ℕ // 1 ≤ n}, (squareSide t j.1) ^ 2 ∧
        EuclideanGeometry.HasAxisParallelSquarePacking
          (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide t j.1) L := by
  rw [isPerfectSquarePackingInSquare_iff]
  refine ⟨fun ⟨ht, harea, hpack⟩ ↦
      ⟨ht, harea.trans (tsum_sq_squareSide_subtype_eq t ht).symm, hpack⟩,
    fun ⟨ht, harea, hpack⟩ ↦
      ⟨ht, harea.trans (tsum_sq_squareSide_subtype_eq t ht), hpack⟩⟩

/-- Perfect square packing in `[0, L]^2` coincides with perfect square packing in
`[0, L] × [0, L]`. -/
theorem isPerfectSquarePackingInSquare_iff_rect {t L : ℝ} :
    IsPerfectSquarePackingInSquare t L ↔ IsPerfectSquarePackingInRect t L L := by
  simp only [isPerfectSquarePackingInSquare_iff, isPerfectSquarePackingInRect_iff,
    sq, EuclideanGeometry.hasAxisParallelRectPacking_self_iff_square]

/-! ### Geometric separation helpers -/

private lemma box_disjoint_squareOpen_iff (b : Box) (t : ℝ) (pos : ℝ × ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Disjoint b.openRegion (squareOpen t pos j) ↔
      b.x₀ + b.dx ≤ pos.1 ∨ pos.1 + squareSide t j ≤ b.x₀ ∨
        b.y₀ + b.dy ≤ pos.2 ∨ pos.2 + squareSide t j ≤ b.y₀ := by
  have hs : 0 < squareSide t j := squareSide_pos t j hj
  have hopen : squareOpen t pos j = (Box.squareAt pos.1 pos.2 (squareSide t j) hs).openRegion := by
    rw [squareOpen_eq, Box.openRegion_def]
    simp
  rw [hopen]
  exact Box.disjoint_openRegion_iff b (Box.squareAt pos.1 pos.2 (squareSide t j) hs)

private lemma disjoint_squareOpen_iff (t : ℝ) (p₁ p₂ : ℝ × ℝ) {j₁ j₂ : ℕ}
    (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) :
    Disjoint (squareOpen t p₁ j₁) (squareOpen t p₂ j₂) ↔
      p₁.1 + squareSide t j₁ ≤ p₂.1 ∨ p₂.1 + squareSide t j₂ ≤ p₁.1 ∨
        p₁.2 + squareSide t j₁ ≤ p₂.2 ∨ p₂.2 + squareSide t j₂ ≤ p₁.2 := by
  have hs₁ : 0 < squareSide t j₁ := squareSide_pos t j₁ h₁
  have hs₂ : 0 < squareSide t j₂ := squareSide_pos t j₂ h₂
  have ho₁ : squareOpen t p₁ j₁ = (Box.squareAt p₁.1 p₁.2 (squareSide t j₁) hs₁).openRegion := by
    rw [squareOpen_eq, Box.openRegion_def]
    simp
  have ho₂ : squareOpen t p₂ j₂ = (Box.squareAt p₂.1 p₂.2 (squareSide t j₂) hs₂).openRegion := by
    rw [squareOpen_eq, Box.openRegion_def]
    simp
  rw [ho₁, ho₂]
  exact Box.disjoint_openRegion_iff
    (Box.squareAt p₁.1 p₁.2 (squareSide t j₁) hs₁)
    (Box.squareAt p₂.1 p₂.2 (squareSide t j₂) hs₂)

private lemma box_closedRegion_subset_Icc_iff (b : Box) {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    b.closedRegion ⊆ Set.Icc 0 W ×ˢ Set.Icc 0 H ↔
      0 ≤ b.x₀ ∧ b.x₀ + b.dx ≤ W ∧ 0 ≤ b.y₀ ∧ b.y₀ + b.dy ≤ H := by
  have hΩ : (⟨0, 0, W, H, hW, hH⟩ : Box).closedRegion = Set.Icc 0 W ×ˢ Set.Icc 0 H := by
    rw [Box.closedRegion_def]
    simp
  rw [← hΩ, Box.closedRegion_subset_iff]
  simp

private lemma rpow_neg_lt_one {a t : ℝ} (ha : 1 < a) (ht : 0 < t) : a ^ (-t) < 1 := by
  have h : a ^ (-t) < a ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt ha (neg_lt_zero.mpr ht)
  simpa using h

/-! ### Paulhus 3-square placement and remaining boxes -/

/-- Lower-left corner positions of the first three squares `1, 2, 3` placed horizontally along
the bottom edge of `[0, realZeta (2 * t)] × [0, 1]`. -/
@[expose] noncomputable def paulhusInitPos (t : ℝ) : ℕ → ℝ × ℝ
  | 1 => (0, 0)
  | 2 => (1, 0)
  | 3 => (1 + (2 : ℝ) ^ (-t), 0)
  | _ => (0, 0)

/-- Unfolding lemma for `paulhusInitPos` at index `1`. -/
@[simp]
theorem paulhusInitPos_one (t : ℝ) : paulhusInitPos t 1 = (0, 0) := rfl

/-- Unfolding lemma for `paulhusInitPos` at index `2`. -/
@[simp]
theorem paulhusInitPos_two (t : ℝ) : paulhusInitPos t 2 = (1, 0) := rfl

/-- Unfolding lemma for `paulhusInitPos` at index `3`. -/
@[simp]
theorem paulhusInitPos_three (t : ℝ) : paulhusInitPos t 3 = (1 + (2 : ℝ) ^ (-t), 0) := rfl

/-- First remaining box `[1 + 2 ^ (-t) + 3 ^ (-t), realZeta (2 * t)] × [0, 1]` after placing
the first three squares. -/
@[expose] noncomputable def paulhusBox₁ (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) : Box :=
  ⟨1 + (2 : ℝ) ^ (-t) + (3 : ℝ) ^ (-t), 0,
    realZeta (2 * t) - 1 - (2 : ℝ) ^ (-t) - (3 : ℝ) ^ (-t), 1,
    by linarith [realZeta_sub_three_gt_one t ht0 ht1], one_pos⟩

/-- Second remaining box `[1, 1 + 2 ^ (-t)] × [2 ^ (-t), 1]` above the second square. -/
@[expose] noncomputable def paulhusBox₂ (t : ℝ) (ht0 : 1 / 2 < t) : Box :=
  ⟨1, (2 : ℝ) ^ (-t), (2 : ℝ) ^ (-t), 1 - (2 : ℝ) ^ (-t),
    Real.rpow_pos_of_pos (by norm_num) (-t),
    by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -t < 0)
      rw [Real.rpow_zero] at h
      exact sub_pos.mpr h⟩

/-- Third remaining box `[1 + 2 ^ (-t), 1 + 2 ^ (-t) + 3 ^ (-t)] × [3 ^ (-t), 1]` above the
third square. -/
@[expose] noncomputable def paulhusBox₃ (t : ℝ) (ht0 : 1 / 2 < t) : Box :=
  ⟨1 + (2 : ℝ) ^ (-t), (3 : ℝ) ^ (-t), (3 : ℝ) ^ (-t), 1 - (3 : ℝ) ^ (-t),
    Real.rpow_pos_of_pos (by norm_num) (-t),
    by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3)
        (by linarith : -t < 0)
      rw [Real.rpow_zero] at h
      exact sub_pos.mpr h⟩

/-- Finite collection of the three remaining boxes after placing the first three squares in
`[0, realZeta (2 * t)] × [0, 1]`. -/
@[expose] noncomputable def paulhusBoxes (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) : Finset Box :=
  {paulhusBox₁ t ht0 ht1, paulhusBox₂ t ht0, paulhusBox₃ t ht0}

/-- Unfolding lemma for `paulhusBoxes`. -/
theorem paulhusBoxes_def (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    paulhusBoxes t ht0 ht1 = {paulhusBox₁ t ht0 ht1, paulhusBox₂ t ht0, paulhusBox₃ t ht0} :=
  rfl

private lemma paulhusBox_ne_one_two (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    paulhusBox₁ t ht0 ht1 ≠ paulhusBox₂ t ht0 := by
  intro h
  have hx := congr_arg Box.x₀ h
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  change 1 + (2 : ℝ) ^ (-t) + (3 : ℝ) ^ (-t) = 1 at hx
  linarith

private lemma paulhusBox_ne_one_three (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    paulhusBox₁ t ht0 ht1 ≠ paulhusBox₃ t ht0 := by
  intro h
  have hx := congr_arg Box.x₀ h
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  change 1 + (2 : ℝ) ^ (-t) + (3 : ℝ) ^ (-t) = 1 + (2 : ℝ) ^ (-t) at hx
  linarith

private lemma paulhusBox_ne_two_three (t : ℝ) (ht0 : 1 / 2 < t) :
    paulhusBox₂ t ht0 ≠ paulhusBox₃ t ht0 := by
  intro h
  have hx := congr_arg Box.x₀ h
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  change 1 = 1 + (2 : ℝ) ^ (-t) at hx
  linarith

private lemma paulhusBox₁_notMem (t : ℝ) (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    paulhusBox₁ t ht0 ht1 ∉ ({paulhusBox₂ t ht0, paulhusBox₃ t ht0} : Finset Box) := by
  simp [paulhusBox_ne_one_two t ht0 ht1, paulhusBox_ne_one_three t ht0 ht1]

private lemma paulhusBox₂_notMem (t : ℝ) (ht0 : 1 / 2 < t) :
    paulhusBox₂ t ht0 ∉ ({paulhusBox₃ t ht0} : Finset Box) := by
  simp [paulhusBox_ne_two_three t ht0]

/-- The Paulhus collection of three remaining boxes is nonempty. -/
theorem paulhusBoxes_nonempty {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    (paulhusBoxes t ht0 ht1).Nonempty := by
  rw [paulhusBoxes_def]
  exact Finset.insert_nonempty _ _

/-- The three remaining boxes in `paulhusBoxes` have cardinality `3`. -/
theorem paulhusBoxes_card {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    (paulhusBoxes t ht0 ht1).card = 3 := by
  rw [paulhusBoxes_def, Finset.card_insert_of_notMem (paulhusBox₁_notMem t ht0 ht1),
    Finset.card_insert_of_notMem (paulhusBox₂_notMem t ht0), Finset.card_singleton]

/-- The three remaining boxes in `paulhusBoxes` have pairwise disjoint open interiors. -/
theorem paulhusBoxes_disjoint {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    IsDisjointBoxSet (paulhusBoxes t ht0 ht1) := by
  rw [isDisjointBoxSet_iff, paulhusBoxes_def]
  intro b₁ hb₁ b₂ hb₂ hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  rcases hb₁ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inl (by dsimp [paulhusBox₁, paulhusBox₂]; linarith))
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inl (by dsimp [paulhusBox₁, paulhusBox₃]; linarith))
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inl (by dsimp [paulhusBox₁, paulhusBox₂]; linarith)
  · exact absurd rfl hne
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inl (by dsimp [paulhusBox₂, paulhusBox₃]; linarith)
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inl (by dsimp [paulhusBox₁, paulhusBox₃]; linarith)
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inl (by dsimp [paulhusBox₂, paulhusBox₃]; linarith))
  · exact absurd rfl hne

/-- Every box in `paulhusBoxes` lies inside the closed rectangle `[0, realZeta (2 * t)] × [0, 1]`.
-/
theorem paulhusBoxes_closedRegion_subset {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    ∀ b ∈ paulhusBoxes t ht0 ht1,
      b.closedRegion ⊆ Set.Icc 0 (realZeta (2 * t)) ×ˢ Set.Icc 0 1 := by
  intro b hb
  rw [paulhusBoxes_def] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  have hzpos : 0 < realZeta (2 * t) := realZeta_two_mul_pos t ht0
  have hsub := realZeta_sub_three_gt_one t ht0 ht1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have h2lt : (2 : ℝ) ^ (-t) < 1 := rpow_neg_lt_one (by norm_num) (by linarith)
  have h3lt : (3 : ℝ) ^ (-t) < 1 := rpow_neg_lt_one (by norm_num) (by linarith)
  rw [box_closedRegion_subset_Icc_iff b hzpos one_pos]
  rcases hb with rfl | rfl | rfl <;> dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃] <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Every box in `paulhusBoxes` is interior-disjoint from the first three squares placed at
`paulhusInitPos`. -/
theorem paulhusBoxes_disjoint_initSquares {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    ∀ b ∈ paulhusBoxes t ht0 ht1, ∀ j, 1 ≤ j → j ≤ 3 →
      Disjoint b.openRegion (squareOpen t (paulhusInitPos t j) j) := by
  intro b hb j hj1 hj3
  rw [paulhusBoxes_def] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · rw [box_disjoint_squareOpen_iff b t (paulhusInitPos t 1) (by decide)]
    simp only [paulhusInitPos_one, squareSide_apply, Nat.cast_one, Real.one_rpow]
    rcases hb with rfl | rfl | rfl <;> dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃]
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rw [box_disjoint_squareOpen_iff b t (paulhusInitPos t 2) (by decide)]
    simp only [paulhusInitPos_two, squareSide_apply, Nat.cast_ofNat]
    rcases hb with rfl | rfl | rfl <;> dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃]
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
  · rw [box_disjoint_squareOpen_iff b t (paulhusInitPos t 3) (by decide)]
    simp only [paulhusInitPos_three, squareSide_apply, Nat.cast_ofNat]
    rcases hb with rfl | rfl | rfl <;> dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃]
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Total area of `paulhusBoxes` in terms of `realZeta (2 * t)` and the first three squares. -/
theorem paulhusBoxes_area_sub_eq {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    boxSetArea (paulhusBoxes t ht0 ht1) =
      realZeta (2 * t) - 1 - (2 : ℝ) ^ (-2 * t) - (3 : ℝ) ^ (-2 * t) := by
  rw [paulhusBoxes_def, boxSetArea_insert (paulhusBox₁_notMem t ht0 ht1),
    boxSetArea_insert (paulhusBox₂_notMem t ht0), boxSetArea_def, Finset.sum_singleton]
  simp only [Box.area_eq]
  dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃]
  have h2sq : (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t) = (2 : ℝ) ^ (-2 * t) := by
    simpa [squareSide_apply, sq] using squareSide_sq t 2
  have h3sq : (3 : ℝ) ^ (-t) * (3 : ℝ) ^ (-t) = (3 : ℝ) ^ (-2 * t) := by
    simpa [squareSide_apply, sq] using squareSide_sq t 3
  linarith [h2sq, h3sq]

/-- Total area of `paulhusBoxes` equals the infinite tail `∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * t)`.
-/
theorem paulhusBoxes_area_eq {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3) :
    boxSetArea (paulhusBoxes t ht0 ht1) = ∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * t) := by
  rw [paulhusBoxes_area_sub_eq ht0 ht1]
  have hs : 1 < 2 * t := by linarith
  have hsplit := sum_Icc_add_tail_eq_realZeta (2 * t) hs 3
  have hfin : ∑ j ∈ Finset.Icc (1 : ℕ) 3, (j : ℝ) ^ (-(2 * t)) =
      1 + (2 : ℝ) ^ (-2 * t) + (3 : ℝ) ^ (-2 * t) := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton]
    simp [neg_mul]
  have htail : ∑' k : ℕ, ((3 + 1 + k : ℕ) : ℝ) ^ (-(2 * t)) =
      ∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * t) := by
    refine tsum_congr fun m ↦ ?_
    rw [show (3 + 1 + m : ℕ) = 4 + m by omega, neg_mul]
  linarith [hsplit, hfin, htail]

/-- Exact total height of `paulhusBoxes` for `Real.logb 3 2 ≤ t ≤ 2 / 3`. -/
theorem paulhusBoxes_height_eq {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3)
    (ht_log : Real.logb 3 2 ≤ t) :
    boxSetHeight (paulhusBoxes t ht0 ht1) = realZeta (2 * t) - 2 * (3 : ℝ) ^ (-t) := by
  rw [paulhusBoxes_def, boxSetHeight_insert (paulhusBox₁_notMem t ht0 ht1),
    boxSetHeight_insert (paulhusBox₂_notMem t ht0), boxSetHeight_def, Finset.sum_singleton]
  simp only [Box.height_eq]
  dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃]
  have h1 : 1 ≤ realZeta (2 * t) - 1 - (2 : ℝ) ^ (-t) - (3 : ℝ) ^ (-t) :=
    (realZeta_sub_three_gt_one t ht0 ht1).le
  have h2 : 1 - (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-t) :=
    (two_pow_neg_gt_one_sub t (by linarith)).le
  have h3 : (3 : ℝ) ^ (-t) ≤ 1 - (3 : ℝ) ^ (-t) := three_pow_neg_le_one_sub t ht_log
  rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]
  ring

/-- Height upper bound on `paulhusBoxes` for `Real.logb 3 2 ≤ t ≤ 2 / 3`. -/
theorem paulhusBoxes_height_le {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ 2 / 3)
    (ht_log : Real.logb 3 2 ≤ t) :
    boxSetHeight (paulhusBoxes t ht0 ht1) ≤ (1 / (1 - t)) * ((4 - 1 : ℕ) : ℝ) ^ (1 - t) := by
  rw [paulhusBoxes_height_eq ht0 ht1 ht_log]
  simpa using height_bound_interval t ht_log ht1

/-! ### Main theorems for `[Real.logb 3 2, 2 / 3]` and `t = 2 / 3` -/

/-- For every `t` in `[Real.logb 3 2, 2 / 3]`, the squares of side length `n ^ (-t)` (`n ≥ 1`)
pack perfectly into the rectangle `[0, realZeta (2 * t)] × [0, 1]`. -/
theorem theorem2_perfectPacking (t : ℝ) (ht0 : Real.logb 3 2 ≤ t) (ht1 : t ≤ 2 / 3) :
    IsPerfectSquarePackingInRect t (realZeta (2 * t)) 1 := by
  have ht_half : 1 / 2 < t := logb_three_two_gt_half.trans_le ht0
  rw [isPerfectSquarePackingInRect_iff]
  refine ⟨ht_half, mul_one _, ?_⟩
  let ℬ := paulhusBoxes t ht_half ht1
  have harea : ∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ :=
    (paulhusBoxes_area_eq ht_half ht1).symm.le
  have hht : boxSetHeight ℬ ≤ (1 / (1 - t)) * ((4 - 1 : ℕ) : ℝ) ^ (1 - t) :=
    paulhusBoxes_height_le ht_half ht1 ht0
  obtain ⟨hc_sub, hc_disj⟩ := lemma5_algC_packs_into_boxSet ht_half ht1 (by decide)
    (paulhusBoxes_nonempty ht_half ht1) (paulhusBoxes_disjoint ht_half ht1) harea hht
    defaultBoxPicker_mem
  let x : {n : ℕ // 1 ≤ n} → ℝ := fun j ↦
    if j.1 ≤ 3 then (paulhusInitPos t j.1).1 else (algCPlaced t defaultBoxPicker 4 ℬ j.1).1
  let y : {n : ℕ // 1 ≤ n} → ℝ := fun j ↦
    if j.1 ≤ 3 then (paulhusInitPos t j.1).2 else (algCPlaced t defaultBoxPicker 4 ℬ j.1).2
  refine ⟨x, y, ?_⟩
  have hzpos : 0 < realZeta (2 * t) := realZeta_two_mul_pos t ht_half
  rw [EuclideanGeometry.isAxisParallelRectPacking_iff_Icc_disjoint_Ioo hzpos.le zero_le_one]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have h2lt : (2 : ℝ) ^ (-t) < 1 := rpow_neg_lt_one (by norm_num) (by linarith)
  have h3lt : (3 : ℝ) ^ (-t) < 1 := rpow_neg_lt_one (by norm_num) (by linarith)
  have hzeta_gt : 1 + (2 : ℝ) ^ (-t) + (3 : ℝ) ^ (-t) + 1 < realZeta (2 * t) := by
    linarith [realZeta_sub_three_gt_one t ht_half ht1]
  have hinit_sub : ∀ j, 1 ≤ j → j ≤ 3 →
      squareClosed t (paulhusInitPos t j) j ⊆ Set.Icc 0 (realZeta (2 * t)) ×ˢ Set.Icc 0 1 := by
    intro j hj1 hj3
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rw [squareClosed_eq]
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    rcases hj_cases with rfl | rfl | rfl <;>
      simp only [paulhusInitPos_one, paulhusInitPos_two, paulhusInitPos_three,
        squareSide_apply, Nat.cast_one, Real.one_rpow, Nat.cast_ofNat] at hu1 hu2 hv1 hv2
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hinit_disj : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ 3 → 1 ≤ j₂ → j₂ ≤ 3 → j₁ ≠ j₂ →
      Disjoint (squareOpen t (paulhusInitPos t j₁) j₁)
        (squareOpen t (paulhusInitPos t j₂) j₂) := by
    intro j₁ j₂ hj1a hj1b hj2a hj2b hne
    rw [disjoint_squareOpen_iff t (paulhusInitPos t j₁) (paulhusInitPos t j₂) hj1a hj2a]
    have hc1 : j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 := by omega
    have hc2 : j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 := by omega
    rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simp [squareSide_apply])
    · exact Or.inl (by simp [squareSide_apply, h2pos.le])
    · exact Or.inr (Or.inl (by simp [squareSide_apply]))
    · exact absurd rfl hne
    · exact Or.inl (by simp [squareSide_apply])
    · exact Or.inr (Or.inl (by simp [squareSide_apply, h2pos.le]))
    · exact Or.inr (Or.inl (by simp [squareSide_apply]))
    · exact absurd rfl hne
  refine ⟨fun j _ ↦ ?_, fun j₁ j₂ hne _ _ ↦ ?_⟩
  · change squareClosed t (x j, y j) j.1 ⊆ Set.Icc 0 (realZeta (2 * t)) ×ˢ Set.Icc 0 1
    by_cases hj : j.1 ≤ 3
    · have hxy : (x j, y j) = paulhusInitPos t j.1 := by simp [x, y, hj]
      rw [hxy]
      exact hinit_sub j.1 j.2 hj
    · have hj4 : 4 ≤ j.1 := by omega
      have hxy : (x j, y j) = algCPlaced t defaultBoxPicker 4 ℬ j.1 := by simp [x, y, hj]
      rw [hxy]
      obtain ⟨b₀, hb₀, hsub⟩ := hc_sub j.1 hj4
      exact hsub.trans (paulhusBoxes_closedRegion_subset ht_half ht1 b₀ hb₀)
  · change Disjoint (squareOpen t (x j₁, y j₁) j₁.1) (squareOpen t (x j₂, y j₂) j₂.1)
    have hval_ne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    by_cases hj1 : j₁.1 ≤ 3 <;> by_cases hj2 : j₂.1 ≤ 3
    · have hp1 : (x j₁, y j₁) = paulhusInitPos t j₁.1 := by simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = paulhusInitPos t j₂.1 := by simp [x, y, hj2]
      rw [hp1, hp2]
      exact hinit_disj j₁.1 j₂.1 j₁.2 hj1 j₂.2 hj2 hval_ne
    · have hp1 : (x j₁, y j₁) = paulhusInitPos t j₁.1 := by simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = algCPlaced t defaultBoxPicker 4 ℬ j₂.1 := by simp [x, y, hj2]
      rw [hp1, hp2]
      obtain ⟨b₀, hb₀, hsub⟩ := hc_sub j₂.1 (by omega)
      exact (paulhusBoxes_disjoint_initSquares ht_half ht1 b₀ hb₀ j₁.1 j₁.2 hj1).symm.mono_right
        (squareOpen_subset_box_openRegion hsub)
    · have hp1 : (x j₁, y j₁) = algCPlaced t defaultBoxPicker 4 ℬ j₁.1 := by simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = paulhusInitPos t j₂.1 := by simp [x, y, hj2]
      rw [hp1, hp2]
      obtain ⟨b₀, hb₀, hsub⟩ := hc_sub j₁.1 (by omega)
      exact (paulhusBoxes_disjoint_initSquares ht_half ht1 b₀ hb₀ j₂.1 j₂.2 hj2).mono_left
        (squareOpen_subset_box_openRegion hsub)
    · have hp1 : (x j₁, y j₁) = algCPlaced t defaultBoxPicker 4 ℬ j₁.1 := by simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = algCPlaced t defaultBoxPicker 4 ℬ j₂.1 := by simp [x, y, hj2]
      rw [hp1, hp2]
      exact hc_disj j₁.1 j₂.1 (by omega) (by omega) hval_ne

/-- At `t = 2 / 3`, the squares of side length `n ^ (-(2 / 3))` (`n ≥ 1`) pack perfectly into the
rectangle `[0, realZeta (4 / 3)] × [0, 1]`. -/
theorem theorem1_perfectPacking :
    IsPerfectSquarePackingInRect (2 / 3) (realZeta (4 / 3)) 1 := by
  have h := theorem2_perfectPacking (2 / 3) logb_three_two_lt_two_thirds.le le_rfl
  rwa [show 2 * (2 / 3 : ℝ) = 4 / 3 by norm_num] at h

/-- Unreduced-argument form of `theorem1_perfectPacking` at `t = 2 / 3`, with container width
`realZeta (2 * (2 / 3))`. -/
theorem theorem1_perfectPacking_eval :
    IsPerfectSquarePackingInRect (2 / 3) (realZeta (2 * (2 / 3))) 1 :=
  theorem2_perfectPacking (2 / 3) logb_three_two_lt_two_thirds.le le_rfl

/-! ### Remark 1: Perfect packing in a square at `t = 2 / 3` -/

private lemma rpow_neg_div_lt {a b r : ℝ} (p q : ℕ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hr : r = (p : ℝ) / q) (h : 1 < a ^ p * b ^ q) : a ^ (-r) < b := by
  subst hr
  rw [Real.rpow_neg ha.le, inv_lt_comm₀ (Real.rpow_pos_of_pos ha _) hb]
  refine lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg ha.le _) ?_
  conv_rhs =>
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  rw [inv_pow, ← one_div, div_lt_iff₀ (pow_pos hb q)]
  exact h

private lemma lt_rpow_neg_div {a b r : ℝ} (p q : ℕ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hr : r = (p : ℝ) / q) (h : a ^ p * b ^ q < 1) : b < a ^ (-r) := by
  subst hr
  rw [Real.rpow_neg ha.le, lt_inv_comm₀ hb (Real.rpow_pos_of_pos ha _)]
  refine lt_of_pow_lt_pow_left₀ q (inv_nonneg.mpr hb.le) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  rw [inv_pow, ← one_div, lt_div_iff₀ (pow_pos hb q)]
  exact h

private lemma realZeta_four_thirds_bounds :
    10 / 3 < realZeta (4 / 3) ∧ realZeta (4 / 3) < 4 := by
  have h2m13_gt : 7 / 9 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    lt_rpow_neg_div 1 3 (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h2m13_lt : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 4 / 5 :=
    rpow_neg_div_lt 1 3 (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  constructor
  · have hsplit := sum_Icc_add_tail_eq_realZeta (4 / 3) (by norm_num) 1
    have hfin : ∑ j ∈ Finset.Icc (1 : ℕ) 1, (j : ℝ) ^ (-(4 / 3 : ℝ)) = 1 := by
      simp
    have htail := tail_rpow_ge_of_one_le (2 / 3) (by norm_num) (n := 2) (by decide)
    rw [show (-2 * (2 / 3 : ℝ)) = -(4 / 3 : ℝ) by norm_num,
      show (1 - 2 * (2 / 3 : ℝ)) = -(1 / 3 : ℝ) by norm_num,
      show (2 * (2 / 3 : ℝ) - 1) = 1 / 3 by norm_num] at htail
    have htail' : 3 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        ∑' k : ℕ, ((2 + k : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
      linarith [htail]
    linarith [hsplit, hfin, htail']
  · have hsplit := sum_Icc_add_tail_eq_realZeta (4 / 3) (by norm_num) 2
    have hfin : ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) ^ (-(4 / 3 : ℝ)) =
        1 + (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
      norm_num
    have htail := tail_rpow_lt_of_two_le (2 / 3) (by norm_num) (n := 3) (by decide)
    rw [show (-2 * (2 / 3 : ℝ)) = -(4 / 3 : ℝ) by norm_num,
      show (1 - 2 * (2 / 3 : ℝ)) = -(1 / 3 : ℝ) by norm_num,
      show (2 * (2 / 3 : ℝ) - 1) = 1 / 3 by norm_num,
      show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num] at htail
    have h2m43 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = (1 / 2) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [show (-(4 / 3 : ℝ)) = -1 + (-(1 / 3 : ℝ)) by norm_num, Real.rpow_add (by norm_num)]
      norm_num
    have htail' : ∑' k : ℕ, ((3 + k : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤
        3 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      linarith [htail]
    linarith [hsplit, hfin, htail', h2m43]

private noncomputable def r1L : ℝ := Real.sqrt (realZeta (4 / 3))

private lemma r1L_sq : r1L ^ 2 = realZeta (4 / 3) :=
  Real.sq_sqrt (by linarith [realZeta_four_thirds_bounds.1])

private lemma r1L_bounds : 18 / 10 < r1L ∧ r1L < 2 := by
  have hL_nn : 0 ≤ r1L := Real.sqrt_nonneg _
  have hsq := r1L_sq
  have hb := realZeta_four_thirds_bounds
  exact ⟨by nlinarith, by nlinarith⟩

private lemma r1S2_bounds :
    5 / 8 < (2 : ℝ) ^ (-(2 / 3 : ℝ)) ∧ (2 : ℝ) ^ (-(2 / 3 : ℝ)) < 2 / 3 :=
  ⟨lt_rpow_neg_div 2 3 (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num),
   rpow_neg_div_lt 2 3 (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩

private lemma r1S3_bounds :
    3 / 8 < (3 : ℝ) ^ (-(2 / 3 : ℝ)) ∧ (3 : ℝ) ^ (-(2 / 3 : ℝ)) < 1 / 2 :=
  ⟨lt_rpow_neg_div 2 3 (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num),
   rpow_neg_div_lt 2 3 (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)⟩

private noncomputable def remark1InitPos : ℕ → ℝ × ℝ
  | 1 => (0, 0)
  | 2 => (1, 0)
  | 3 => (1, (2 : ℝ) ^ (-(2 / 3 : ℝ)))
  | _ => (0, 0)

@[simp] private lemma remark1InitPos_one : remark1InitPos 1 = (0, 0) := rfl
@[simp] private lemma remark1InitPos_two : remark1InitPos 2 = (1, 0) := rfl
@[simp] private lemma remark1InitPos_three :
    remark1InitPos 3 = (1, (2 : ℝ) ^ (-(2 / 3 : ℝ))) := rfl

private noncomputable def r1Box₁ : Box :=
  ⟨0, 1, 1, r1L - 1, one_pos, by linarith [r1L_bounds.1]⟩

private noncomputable def r1Box₂ : Box :=
  ⟨1 + (2 : ℝ) ^ (-(2 / 3 : ℝ)), 0, r1L - 1 - (2 : ℝ) ^ (-(2 / 3 : ℝ)),
    (2 : ℝ) ^ (-(2 / 3 : ℝ)), by linarith [r1L_bounds.1, r1S2_bounds.2],
    by linarith [r1S2_bounds.1]⟩

private noncomputable def r1Box₃ : Box :=
  ⟨1 + (3 : ℝ) ^ (-(2 / 3 : ℝ)), (2 : ℝ) ^ (-(2 / 3 : ℝ)),
    r1L - 1 - (3 : ℝ) ^ (-(2 / 3 : ℝ)), (3 : ℝ) ^ (-(2 / 3 : ℝ)),
    by linarith [r1L_bounds.1, r1S3_bounds.2], by linarith [r1S3_bounds.1]⟩

private noncomputable def r1Box₄ : Box :=
  ⟨1, (2 : ℝ) ^ (-(2 / 3 : ℝ)) + (3 : ℝ) ^ (-(2 / 3 : ℝ)), r1L - 1,
    r1L - (2 : ℝ) ^ (-(2 / 3 : ℝ)) - (3 : ℝ) ^ (-(2 / 3 : ℝ)),
    by linarith [r1L_bounds.1],
    by linarith [r1L_bounds.1, r1S2_bounds.2, r1S3_bounds.2]⟩

private noncomputable def r1Boxes : Finset Box := {r1Box₁, r1Box₂, r1Box₃, r1Box₄}

private lemma r1Box_ne_12 : r1Box₁ ≠ r1Box₂ := fun h ↦ by
  have hx := congr_arg Box.x₀ h
  change 0 = 1 + (2 : ℝ) ^ (-(2 / 3 : ℝ)) at hx
  linarith [r1S2_bounds.1]

private lemma r1Box_ne_13 : r1Box₁ ≠ r1Box₃ := fun h ↦ by
  have hx := congr_arg Box.x₀ h
  change 0 = 1 + (3 : ℝ) ^ (-(2 / 3 : ℝ)) at hx
  linarith [r1S3_bounds.1]

private lemma r1Box_ne_14 : r1Box₁ ≠ r1Box₄ := fun h ↦ by
  have hx := congr_arg Box.x₀ h
  change 0 = 1 at hx
  linarith

private lemma r1Box_ne_23 : r1Box₂ ≠ r1Box₃ := fun h ↦ by
  have hx := congr_arg Box.x₀ h
  change 1 + (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 + (3 : ℝ) ^ (-(2 / 3 : ℝ)) at hx
  linarith [r1S2_bounds.1, r1S3_bounds.2]

private lemma r1Box_ne_24 : r1Box₂ ≠ r1Box₄ := fun h ↦ by
  have hx := congr_arg Box.x₀ h
  change 1 + (2 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 at hx
  linarith [r1S2_bounds.1]

private lemma r1Box_ne_34 : r1Box₃ ≠ r1Box₄ := fun h ↦ by
  have hx := congr_arg Box.x₀ h
  change 1 + (3 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 at hx
  linarith [r1S3_bounds.1]

private lemma r1Boxes_disjoint : IsDisjointBoxSet r1Boxes := by
  rw [isDisjointBoxSet_iff]
  intro b₁ hb₁ b₂ hb₂ hne
  simp only [r1Boxes, Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
  have hL := r1L_bounds
  have hs2 := r1S2_bounds
  have hs3 := r1S3_bounds
  rcases hb₁ with rfl | rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rw [Box.disjoint_openRegion_iff]; exact Or.inl (by dsimp [r1Box₁, r1Box₂]; linarith)
  · rw [Box.disjoint_openRegion_iff]; exact Or.inl (by dsimp [r1Box₁, r1Box₃]; linarith)
  · rw [Box.disjoint_openRegion_iff]; exact Or.inl (by dsimp [r1Box₁, r1Box₄]; linarith)
  · rw [Box.disjoint_openRegion_iff]; exact Or.inr (Or.inl (by dsimp [r1Box₁, r1Box₂]; linarith))
  · exact absurd rfl hne
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inr (Or.inl (by dsimp [r1Box₂, r1Box₃]; linarith)))
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inr (Or.inl (by dsimp [r1Box₂, r1Box₄]; linarith)))
  · rw [Box.disjoint_openRegion_iff]; exact Or.inr (Or.inl (by dsimp [r1Box₁, r1Box₃]; linarith))
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inr (Or.inr (by dsimp [r1Box₂, r1Box₃]; linarith)))
  · exact absurd rfl hne
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inr (Or.inl (by dsimp [r1Box₃, r1Box₄]; linarith)))
  · rw [Box.disjoint_openRegion_iff]; exact Or.inr (Or.inl (by dsimp [r1Box₁, r1Box₄]; linarith))
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inr (Or.inr (by dsimp [r1Box₂, r1Box₄]; linarith)))
  · rw [Box.disjoint_openRegion_iff]
    exact Or.inr (Or.inr (Or.inr (by dsimp [r1Box₃, r1Box₄]; linarith)))
  · exact absurd rfl hne

private lemma r1Boxes_subset :
    ∀ b ∈ r1Boxes, b.closedRegion ⊆ Set.Icc 0 r1L ×ˢ Set.Icc 0 r1L := by
  intro b hb
  simp only [r1Boxes, Finset.mem_insert, Finset.mem_singleton] at hb
  have hL := r1L_bounds
  have hs2 := r1S2_bounds
  have hs3 := r1S3_bounds
  rw [box_closedRegion_subset_Icc_iff b (by linarith) (by linarith)]
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp [r1Box₁, r1Box₂, r1Box₃, r1Box₄] <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma r1Boxes_area :
    ∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * (2 / 3 : ℝ)) ≤ boxSetArea r1Boxes := by
  have hsum_tail : ∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * (2 / 3 : ℝ)) =
      realZeta (4 / 3) - 1 - (2 : ℝ) ^ (-(4 / 3 : ℝ)) - (3 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    have hsplit := sum_Icc_add_tail_eq_realZeta (4 / 3) (by norm_num) 3
    have hfin : ∑ j ∈ Finset.Icc (1 : ℕ) 3, (j : ℝ) ^ (-(4 / 3 : ℝ)) =
        1 + (2 : ℝ) ^ (-(4 / 3 : ℝ)) + (3 : ℝ) ^ (-(4 / 3 : ℝ)) := by
      rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.Icc_self, Finset.sum_singleton]
      norm_num
    have htail : ∑' k : ℕ, ((3 + 1 + k : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) =
        ∑' m : ℕ, ((4 + m : ℕ) : ℝ) ^ (-2 * (2 / 3 : ℝ)) := by
      refine tsum_congr fun m ↦ ?_
      rw [show (3 + 1 + m : ℕ) = 4 + m by omega, show -2 * (2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
    linarith [hsplit, hfin, htail]
  have h2sq : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    simpa [squareSide_apply, show -2 * (2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num] using
      squareSide_sq (2 / 3) 2
  have h3sq : ((3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = (3 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    simpa [squareSide_apply, show -2 * (2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num] using
      squareSide_sq (2 / 3) 3
  have h1nm : r1Box₁ ∉ ({r1Box₂, r1Box₃, r1Box₄} : Finset Box) := by
    simp [r1Box_ne_12, r1Box_ne_13, r1Box_ne_14]
  have h2nm : r1Box₂ ∉ ({r1Box₃, r1Box₄} : Finset Box) := by simp [r1Box_ne_23, r1Box_ne_24]
  have h3nm : r1Box₃ ∉ ({r1Box₄} : Finset Box) := by simp [r1Box_ne_34]
  have harea_eq :
      boxSetArea r1Boxes =
        r1L ^ 2 - 1 - ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 - ((3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 := by
    simp only [r1Boxes]
    rw [boxSetArea_insert h1nm, boxSetArea_insert h2nm, boxSetArea_insert h3nm,
      boxSetArea_def, Finset.sum_singleton]
    simp only [Box.area_eq]
    dsimp [r1Box₁, r1Box₂, r1Box₃, r1Box₄]
    ring
  linarith [hsum_tail, h2sq, h3sq, harea_eq, r1L_sq]

private lemma r1Boxes_height :
    boxSetHeight r1Boxes ≤ (1 / (1 - (2 / 3 : ℝ))) * ((4 - 1 : ℕ) : ℝ) ^ (1 - (2 / 3 : ℝ)) := by
  have h1nm : r1Box₁ ∉ ({r1Box₂, r1Box₃, r1Box₄} : Finset Box) := by
    simp [r1Box_ne_12, r1Box_ne_13, r1Box_ne_14]
  have h2nm : r1Box₂ ∉ ({r1Box₃, r1Box₄} : Finset Box) := by simp [r1Box_ne_23, r1Box_ne_24]
  have h3nm : r1Box₃ ∉ ({r1Box₄} : Finset Box) := by simp [r1Box_ne_34]
  have hL := r1L_bounds
  have hs2 := r1S2_bounds
  have hs3 := r1S3_bounds
  have hht_lt4 : boxSetHeight r1Boxes < 4 := by
    simp only [r1Boxes]
    rw [boxSetHeight_insert h1nm, boxSetHeight_insert h2nm, boxSetHeight_insert h3nm,
      boxSetHeight_def, Finset.sum_singleton]
    simp only [Box.height_eq]
    dsimp [r1Box₁, r1Box₂, r1Box₃, r1Box₄]
    have h1 : max (1 : ℝ) (r1L - 1) = 1 := max_eq_left (by linarith)
    have h2 : max (r1L - 1 - (2 : ℝ) ^ (-(2 / 3 : ℝ))) ((2 : ℝ) ^ (-(2 / 3 : ℝ))) < 1 :=
      max_lt (by linarith) (by linarith)
    have h3 : max (r1L - 1 - (3 : ℝ) ^ (-(2 / 3 : ℝ))) ((3 : ℝ) ^ (-(2 / 3 : ℝ))) < 1 :=
      max_lt (by linarith) (by linarith)
    have h4 : max (r1L - 1) (r1L - (2 : ℝ) ^ (-(2 / 3 : ℝ)) - (3 : ℝ) ^ (-(2 / 3 : ℝ))) < 1 :=
      max_lt (by linarith) (by linarith)
    linarith
  have h3_13 : (4 / 3 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by norm_num) _) ?_
    rw [← Real.rpow_natCast (x := (3 : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hrhs : (4 : ℝ) < (1 / (1 - (2 / 3 : ℝ))) * ((4 - 1 : ℕ) : ℝ) ^ (1 - (2 / 3 : ℝ)) := by
    rw [show (1 / (1 - (2 / 3 : ℝ))) = 3 by norm_num,
      show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num,
      show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num]
    linarith
  linarith

private lemma r1Boxes_disjoint_init :
    ∀ b ∈ r1Boxes, ∀ j, 1 ≤ j → j ≤ 3 →
      Disjoint b.openRegion (squareOpen (2 / 3) (remark1InitPos j) j) := by
  intro b hb j hj1 hj3
  simp only [r1Boxes, Finset.mem_insert, Finset.mem_singleton] at hb
  have hL := r1L_bounds
  have hs2 := r1S2_bounds
  have hs3 := r1S3_bounds
  have hjc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hjc with rfl | rfl | rfl
  · rw [box_disjoint_squareOpen_iff b (2 / 3) (remark1InitPos 1) (by decide)]
    simp only [remark1InitPos_one, squareSide_apply, Nat.cast_one, Real.one_rpow]
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp [r1Box₁, r1Box₂, r1Box₃, r1Box₄]
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rw [box_disjoint_squareOpen_iff b (2 / 3) (remark1InitPos 2) (by decide)]
    simp only [remark1InitPos_two, squareSide_apply, Nat.cast_ofNat]
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp [r1Box₁, r1Box₂, r1Box₃, r1Box₄]
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rw [box_disjoint_squareOpen_iff b (2 / 3) (remark1InitPos 3) (by decide)]
    simp only [remark1InitPos_three, squareSide_apply, Nat.cast_ofNat]
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp [r1Box₁, r1Box₂, r1Box₃, r1Box₄]
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- At `t = 2 / 3`, the squares of side length `n ^ (-(2 / 3))` (`n ≥ 1`) pack perfectly into the
square of side `Real.sqrt (realZeta (4 / 3))`. -/
theorem remark1_perfectPacking_square :
    IsPerfectSquarePackingInSquare (2 / 3) (Real.sqrt (realZeta (4 / 3))) := by
  rw [isPerfectSquarePackingInSquare_iff]
  change 1 / 2 < (2 / 3 : ℝ) ∧ r1L ^ 2 = realZeta (2 * (2 / 3 : ℝ)) ∧
    EuclideanGeometry.HasAxisParallelSquarePacking
      (fun j : {n : ℕ // 1 ≤ n} ↦ squareSide (2 / 3) j.1) r1L
  rw [show 2 * (2 / 3 : ℝ) = 4 / 3 by norm_num]
  refine ⟨by norm_num, r1L_sq, ?_⟩
  rw [← EuclideanGeometry.hasAxisParallelRectPacking_self_iff_square]
  have hℬ_ne : r1Boxes.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨hc_sub, hc_disj⟩ := lemma5_algC_packs_into_boxSet (by norm_num) le_rfl (by decide)
    hℬ_ne r1Boxes_disjoint r1Boxes_area r1Boxes_height defaultBoxPicker_mem
  have hL := r1L_bounds
  have hs2 := r1S2_bounds
  have hs3 := r1S3_bounds
  have hinit_sub : ∀ j, 1 ≤ j → j ≤ 3 →
      squareClosed (2 / 3) (remark1InitPos j) j ⊆ Set.Icc 0 r1L ×ˢ Set.Icc 0 r1L := by
    intro j hj1 hj3
    have hjc : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rw [squareClosed_eq]
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    rcases hjc with rfl | rfl | rfl <;>
      simp only [remark1InitPos_one, remark1InitPos_two, remark1InitPos_three,
        squareSide_apply, Nat.cast_one, Real.one_rpow, Nat.cast_ofNat] at hu1 hu2 hv1 hv2
    · exact ⟨⟨by linarith only [hu1], by linarith only [hu2, hL.1]⟩,
        ⟨by linarith only [hv1], by linarith only [hv2, hL.1]⟩⟩
    · exact ⟨⟨by linarith only [hu1], by linarith only [hu2, hL.1, hs2.2]⟩,
        ⟨by linarith only [hv1], by linarith only [hv2, hL.1, hs2.2]⟩⟩
    · exact ⟨⟨by linarith only [hu1], by linarith only [hu2, hL.1, hs3.2]⟩,
        ⟨by linarith only [hv1, hs2.1], by linarith only [hv2, hL.1, hs2.2, hs3.2]⟩⟩
  have hinit_disj : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ 3 → 1 ≤ j₂ → j₂ ≤ 3 → j₁ ≠ j₂ →
      Disjoint (squareOpen (2 / 3) (remark1InitPos j₁) j₁)
        (squareOpen (2 / 3) (remark1InitPos j₂) j₂) := by
    intro j₁ j₂ hj1a hj1b hj2a hj2b hne
    rw [disjoint_squareOpen_iff (2 / 3) (remark1InitPos j₁) (remark1InitPos j₂) hj1a hj2a]
    have hc1 : j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 := by omega
    have hc2 : j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 := by omega
    rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simp [squareSide_apply])
    · exact Or.inl (by simp [squareSide_apply])
    · exact Or.inr (Or.inl (by simp [squareSide_apply]))
    · exact absurd rfl hne
    · exact Or.inr (Or.inr (Or.inl (by simp [squareSide_apply])))
    · exact Or.inr (Or.inl (by simp [squareSide_apply]))
    · exact Or.inr (Or.inr (Or.inr (by simp [squareSide_apply])))
    · exact absurd rfl hne
  let x : {n : ℕ // 1 ≤ n} → ℝ := fun j ↦
    if j.1 ≤ 3 then (remark1InitPos j.1).1
    else (algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j.1).1
  let y : {n : ℕ // 1 ≤ n} → ℝ := fun j ↦
    if j.1 ≤ 3 then (remark1InitPos j.1).2
    else (algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j.1).2
  refine ⟨x, y, ?_⟩
  rw [EuclideanGeometry.isAxisParallelRectPacking_iff_Icc_disjoint_Ioo
    (by linarith only [hL.1]) (by linarith only [hL.1])]
  refine ⟨fun j _ ↦ ?_, fun j₁ j₂ hne _ _ ↦ ?_⟩
  · change squareClosed (2 / 3) (x j, y j) j.1 ⊆ Set.Icc 0 r1L ×ˢ Set.Icc 0 r1L
    by_cases hj : j.1 ≤ 3
    · have hxy : (x j, y j) = remark1InitPos j.1 := by simp [x, y, hj]
      rw [hxy]
      exact hinit_sub j.1 j.2 hj
    · have hxy : (x j, y j) = algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j.1 := by
        simp [x, y, hj]
      rw [hxy]
      obtain ⟨b₀, hb₀, hsub⟩ := hc_sub j.1 (by omega)
      exact hsub.trans (r1Boxes_subset b₀ hb₀)
  · change Disjoint (squareOpen (2 / 3) (x j₁, y j₁) j₁.1) (squareOpen (2 / 3) (x j₂, y j₂) j₂.1)
    have hval_ne : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    by_cases hj1 : j₁.1 ≤ 3 <;> by_cases hj2 : j₂.1 ≤ 3
    · have hp1 : (x j₁, y j₁) = remark1InitPos j₁.1 := by simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = remark1InitPos j₂.1 := by simp [x, y, hj2]
      rw [hp1, hp2]
      exact hinit_disj j₁.1 j₂.1 j₁.2 hj1 j₂.2 hj2 hval_ne
    · have hp1 : (x j₁, y j₁) = remark1InitPos j₁.1 := by simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j₂.1 := by
        simp [x, y, hj2]
      rw [hp1, hp2]
      obtain ⟨b₀, hb₀, hsub⟩ := hc_sub j₂.1 (by omega)
      exact (r1Boxes_disjoint_init b₀ hb₀ j₁.1 j₁.2 hj1).symm.mono_right
        (squareOpen_subset_box_openRegion hsub)
    · have hp1 : (x j₁, y j₁) = algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j₁.1 := by
        simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = remark1InitPos j₂.1 := by simp [x, y, hj2]
      rw [hp1, hp2]
      obtain ⟨b₀, hb₀, hsub⟩ := hc_sub j₁.1 (by omega)
      exact (r1Boxes_disjoint_init b₀ hb₀ j₂.1 j₂.2 hj2).mono_left
        (squareOpen_subset_box_openRegion hsub)
    · have hp1 : (x j₁, y j₁) = algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j₁.1 := by
        simp [x, y, hj1]
      have hp2 : (x j₂, y j₂) = algCPlaced (2 / 3) defaultBoxPicker 4 r1Boxes j₂.1 := by
        simp [x, y, hj2]
      rw [hp1, hp2]
      exact hc_disj j₁.1 j₂.1 (by omega) (by omega) hval_ne

/-! ### Joint non-vacuity witness and compiling errata counterexamples -/

/-- Joint non-vacuity witness: the three-box Paulhus configuration at `t = 2 / 3` and `n = 4`
simultaneously satisfies all hypotheses of the non-failure criterion and invariant theorem on a
genuine non-degenerate 3-box set. -/
theorem lemma4_lemma5_joint_nonvacuity :
    ∃ (t : ℝ) (n : ℕ) (ℬ : Finset Box),
      1 / 2 < t ∧ t ≤ 2 / 3 ∧ 1 ≤ n ∧ ℬ.Nonempty ∧ ℬ.card = 3 ∧
      IsDisjointBoxSet ℬ ∧
      ∑' m : ℕ, ((n + m : ℕ) : ℝ) ^ (-2 * t) ≤ boxSetArea ℬ ∧
      boxSetHeight ℬ ≤ (1 / (1 - t)) * ((n - 1 : ℕ) : ℝ) ^ (1 - t) ∧
      boxSetHeight ℬ ≤ (n : ℝ) ^ (1 - t) / (2 * t - 1) ∧
      (∀ S hS, defaultBoxPicker S hS ∈ S) := by
  refine ⟨2 / 3, 4, paulhusBoxes (2 / 3) (by norm_num) le_rfl, by norm_num, le_rfl, by decide,
    paulhusBoxes_nonempty (by norm_num) le_rfl, paulhusBoxes_card (by norm_num) le_rfl,
    paulhusBoxes_disjoint (by norm_num) le_rfl,
    (paulhusBoxes_area_eq (by norm_num) le_rfl).symm.le, ?_, ?_, defaultBoxPicker_mem⟩
  · exact paulhusBoxes_height_le (by norm_num) le_rfl logb_three_two_lt_two_thirds.le
  · have hht := paulhusBoxes_height_le (by norm_num) le_rfl logb_three_two_lt_two_thirds.le
    have hpow : ((4 - 1 : ℕ) : ℝ) ^ (1 - (2 / 3 : ℝ)) ≤ (4 : ℝ) ^ (1 - (2 / 3 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hrhs : (1 / (1 - (2 / 3 : ℝ))) * ((4 - 1 : ℕ) : ℝ) ^ (1 - (2 / 3 : ℝ)) ≤
        ((4 : ℕ) : ℝ) ^ (1 - (2 / 3 : ℝ)) / (2 * (2 / 3 : ℝ) - 1) := by
      have heq1 : 1 / (1 - (2 / 3 : ℝ)) = 3 := by norm_num
      have heq2 : ∀ x : ℝ, x / (2 * (2 / 3 : ℝ) - 1) = 3 * x := fun x ↦ by ring
      rw [heq1, heq2]
      simpa using mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)
    exact hht.trans hrhs

/-- Counterexample witness for the verbatim starting index `n₁ = n + 1` at initialization:
starting `runAlgCVerbatim` at `n = 4` leaves square `4` unplaced at `(0, 0)`, outside every box of
the initial Paulhus collection. -/
theorem erratum_algCVerbatim_misses_n (k : ℕ) :
    (runAlgCVerbatim (2 / 3) defaultBoxPicker 4
        (paulhusBoxes (2 / 3) (by norm_num) le_rfl) k).placed 4 = (0, 0) ∧
      ¬ ∃ b ∈ paulhusBoxes (2 / 3) (by norm_num) le_rfl,
        squareClosed (2 / 3)
          ((runAlgCVerbatim (2 / 3) defaultBoxPicker 4
            (paulhusBoxes (2 / 3) (by norm_num) le_rfl) k).placed 4) 4 ⊆ b.closedRegion := by
  have hp : (runAlgCVerbatim (2 / 3) defaultBoxPicker 4
      (paulhusBoxes (2 / 3) (by norm_num) le_rfl) k).placed 4 = (0, 0) := by
    rw [runAlgCVerbatim_def]
    exact runAlgC_placed_lt k (by omega)
  refine ⟨hp, ?_⟩
  rintro ⟨b, hb, hsub⟩
  rw [hp] at hsub
  have hmem : (0, 0) ∈ squareClosed (2 / 3) (0, 0) 4 := by
    rw [squareClosed_eq]
    have hs : 0 ≤ squareSide (2 / 3) 4 := (squareSide_pos (2 / 3) 4 (by decide)).le
    exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have hbmem := hsub hmem
  rw [Box.closedRegion_def] at hbmem
  have hx0 : 1 ≤ b.x₀ := by
    rw [paulhusBoxes_def] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    rcases hb with rfl | rfl | rfl <;> dsimp [paulhusBox₁, paulhusBox₂, paulhusBox₃] <;> linarith
  linarith [hbmem.1.1]

end Papers.arxiv_2212_04121

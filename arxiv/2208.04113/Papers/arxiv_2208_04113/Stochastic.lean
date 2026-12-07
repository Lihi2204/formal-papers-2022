module

/- Source paper attribution (adapted work):
   Adapted from: Béla Jónás, "Distribution of rooks on a chess-board representing a Latin
   square partitioned by a subsystem (Part 1.)", arXiv:2208.04113 (v2),
   https://arxiv.org/abs/2208.04113 (Ann. Univ. Sci. Budapest. Sect. Math. 65 (2022), 43-68).
   Copyright (c) 2022 Béla Jónás, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2208_04113.Bricks

/-!
# Low-Dimensional Rook Counts, Multistochastic Arrays, and Large Bricks

Explicit rook-count identities in dimensions `d = 2` (Ryser numbers and square auxiliaries) and
`d = 3` (Cruse's remote-mate sum formula), generalization of the rook Distribution Theorem to
unit-line-sum (`IsLineSumOne`) and `d`-fold stochastic (`IsMultistochastic`) arrays (bridged in
dimension `2` to `doublyStochastic`), files and layers of bricks (`Brick.brickFile`,
`Brick.brickLayer`), and large bricks (`Brick.IsLarge`, `Brick.IsUniformlyLarge`).

## Main declarations

- **Dimension `2`, Ryser numbers, and dimension `3` rook counts**:
  `Brick.ryserNumber`, `Brick.ryserNumber_remoteMate`,
  `Brick.edge_auxiliary_zero_eq_of_add_edge_eq`, `Brick.edge_auxiliary_one_eq_of_add_edge_eq`,
  `Brick.ryserNumber_eq_zero_of_add_edge_eq`, `LatinSuperCube.card_rooks_inter_auxiliary_zero_two`,
  `LatinSuperCube.card_rooks_inter_auxiliary_one_two`,
  `LatinSuperCube.card_rooks_inter_remoteMate_two`, `LatinSuperCube.card_rooks_sub_remoteMate_two`,
  `LatinSuperCube.card_rooks_sub_remoteMate_eq_ryserNumber`,
  `LatinSuperCube.card_rooks_remoteMate_eq_sub_ryserNumber`,
  `LatinSuperCube.card_rooks_remoteMate_eq_add_ryserNumber_remoteMate`,
  `LatinSuperCube.card_rooks_inter_eq_remoteMate_of_add_edge_eq`,
  `LatinSuperCube.card_rooks_inter_auxiliary_zero_three`,
  `LatinSuperCube.card_rooks_inter_flip_zero_one_three`,
  `LatinSuperCube.card_rooks_add_remoteMate_three`.
- **Multistochastic arrays and stochastic distribution**:
  `IsLineSumOne`, `IsMultistochastic`, `isMultistochastic_matrix_iff`, `LatinSuperCube.indicator`,
  `LatinSuperCube.sum_indicator_eq_card_rooks_inter`, `LatinSuperCube.isLineSumOne_indicator`,
  `LatinSuperCube.isMultistochastic_indicator`, `sum_cells_of_edge_eq_of_isLineSumOne`,
  `natCast_mul_sum_flip_of_isLineSumOne`, `sum_flip_eq_of_isLineSumOne`,
  `sum_flip_eq_sum_flip_of_isLineSumOne`, `sum_cells_add_remoteMate_three_of_isLineSumOne`,
  `exists_intCast_sum_cells_add_remoteMate_three`,
  `sum_cells_sub_remoteMate_two_of_isLineSumOne`, `exists_intCast_sum_cells_sub_remoteMate_two`.
- **Brick files, layers, large bricks, counterexample, and repairs**:
  `Brick.brickFile`, `Brick.brickLayer`, `Brick.brickLayer_nonempty_iff`,
  `Brick.card_brickLayer_of_mem`, `Brick.IsLarge`, `Brick.isLarge_iff_exists_lt_add_edge`,
  `Brick.IsUniformlyLarge`, `counterexample_large_brick_exists_nonempty_brickLayer_zero`,
  `le_sum_brickLayer_of_isMultistochastic`, `sum_brickLayer_pos_of_isMultistochastic`,
  `LatinSuperCube.sub_le_card_rooks_inter_brickLayer`,
  `LatinSuperCube.one_le_card_rooks_inter_brickLayer`,
  `sum_brickLayer_ne_zero_of_isUniformlyLarge`,
  `LatinSuperCube.card_rooks_inter_brickLayer_ne_zero_of_isUniformlyLarge`,
  `LatinSuperCube.one_le_card_rooks_inter_brickLayer_three`.

## Source correspondence

Formalizes Section 4 Part 2 (*Case `d = 2`*, *Case `d = 3`*, and items 4.24–4.35, lines 422–527)
of Béla Jónás, *Distribution of rooks on a chess-board representing a Latin square partitioned by a
subsystem (Part 1.)*, `arXiv:2208.04113v2`:
- *Case `d = 2`*, Definition 4.24, Corollary 4.25 (lines 422–458):
  `LatinSuperCube.card_rooks_inter_auxiliary_zero_two`,
  `LatinSuperCube.card_rooks_inter_auxiliary_one_two`,
  `LatinSuperCube.card_rooks_inter_remoteMate_two`, `LatinSuperCube.card_rooks_sub_remoteMate_two`,
  `Brick.ryserNumber`, `LatinSuperCube.card_rooks_sub_remoteMate_eq_ryserNumber`,
  `LatinSuperCube.card_rooks_remoteMate_eq_sub_ryserNumber`, `Brick.ryserNumber_remoteMate`,
  `LatinSuperCube.card_rooks_remoteMate_eq_add_ryserNumber_remoteMate`,
  `Brick.edge_auxiliary_zero_eq_of_add_edge_eq`, `Brick.edge_auxiliary_one_eq_of_add_edge_eq`,
  `Brick.ryserNumber_eq_zero_of_add_edge_eq`,
  `LatinSuperCube.card_rooks_inter_eq_remoteMate_of_add_edge_eq`.
- *Case `d = 3`* (lines 459–486): `LatinSuperCube.card_rooks_inter_auxiliary_zero_three`,
  `LatinSuperCube.card_rooks_inter_flip_zero_one_three`,
  `LatinSuperCube.card_rooks_add_remoteMate_three`.
- Remarks 4.26, 4.28–4.30 and Corollary 4.27 (lines 488–506): `IsLineSumOne`, `IsMultistochastic`,
  `isMultistochastic_matrix_iff`, `LatinSuperCube.indicator`,
  `sum_cells_of_edge_eq_of_isLineSumOne`, `natCast_mul_sum_flip_of_isLineSumOne`,
  `sum_flip_eq_of_isLineSumOne`, `sum_flip_eq_sum_flip_of_isLineSumOne`,
  `sum_cells_add_remoteMate_three_of_isLineSumOne`,
  `exists_intCast_sum_cells_add_remoteMate_three`,
  `sum_cells_sub_remoteMate_two_of_isLineSumOne`, `exists_intCast_sum_cells_sub_remoteMate_two`.
- Definitions 4.31–4.33 and Corollaries 4.34–4.35 (lines 508–527): `Brick.brickFile`,
  `Brick.brickLayer`, `Brick.IsLarge`, `Brick.IsUniformlyLarge`,
  `counterexample_large_brick_exists_nonempty_brickLayer_zero`,
  `le_sum_brickLayer_of_isMultistochastic`, `sum_brickLayer_pos_of_isMultistochastic`,
  `LatinSuperCube.sub_le_card_rooks_inter_brickLayer`,
  `LatinSuperCube.one_le_card_rooks_inter_brickLayer`,
  `sum_brickLayer_ne_zero_of_isUniformlyLarge`,
  `LatinSuperCube.card_rooks_inter_brickLayer_ne_zero_of_isUniformlyLarge`,
  `LatinSuperCube.one_le_card_rooks_inter_brickLayer_three`.

## Formalization notes

- **Section 4, Corollary 4.34 (`Distribution_of_rooks_on_a_chess-board.tex:520-522`,
  `arXiv:2208.04113v2`)**: Definition 4.33 (lines 516–518) defines a brick $T$ to be *large*
  (`Brick.IsLarge`) when $T$ has *a* layer of size $a \times b$ with $a + b > n$ (an existential
  condition over axis pairs). Corollary 4.34 (lines 520–522) then asserts that if $T$
  is a large brick in a $d$-fold stochastic matrix or $d$-LSC, $T$ has *no* layer whose entry sum
  or rook count is $0$. For $d \ge 3$, existential largeness along one axis pair does not constrain
  layers spanned by other axis pairs: in `LatinSuperCube.cyclic 3 3` ($n = 3$), the visible real
  brick `Brick.origin (n := 3) ![2, 2, 1]` is large via its $2 \times 2$ layers ($2 + 2 > 3$), yet
  its nonempty $2 \times 1$ layer `brickLayer 1 2 ![1, 0, 0]` contains $0$ rooks
  (`counterexample_large_brick_exists_nonempty_brickLayer_zero`,
  `not_forall_brickLayer_pos_of_isLarge`). Two sharp repairs hold: (1) any nonempty `(i₁, i₂)`-layer
  of `T` whose spanning edges satisfy `n < T.edge i₁ + T.edge i₂` has entry sum at least
  `T.edge i₁ + T.edge i₂ - n > 0` and at least `1` rook (`sum_brickLayer_pos_of_isMultistochastic`,
  `LatinSuperCube.one_le_card_rooks_inter_brickLayer`), so every large brick has at least one such
  layer (and in `d = 2`, every nonempty layer has this property); and (2) under
  `Brick.IsUniformlyLarge` (`n < T.edge i₁ + T.edge i₂` for all `i₁ ≠ i₂`), every nonempty layer has
  nonzero sum and nonzero rook count (`sum_brickLayer_ne_zero_of_isUniformlyLarge`,
  `LatinSuperCube.card_rooks_inter_brickLayer_ne_zero_of_isUniformlyLarge`).
-/

@[expose] public section

namespace Papers.arxiv_2208_04113

/-! ### Helper lemmas for low-dimensional orthogonal areas and coordinate flips -/

section Helpers

private lemma finTwo_ext {α : Type*} {t s : Fin 2 → α} (h0 : t 0 = s 0) (h1 : t 1 = s 1) :
    t = s := by
  funext ⟨k, hk⟩; match k with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega
private lemma orthArea_two_zero {n : ℕ} (T : Brick 2 n) : T.orthArea 0 = T.edge 1 := by
  have h : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  rw [Brick.orthArea_def, h, Finset.prod_singleton]
private lemma orthArea_two_one {n : ℕ} (T : Brick 2 n) : T.orthArea 1 = T.edge 0 := by
  have h : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  rw [Brick.orthArea_def, h, Finset.prod_singleton]
private lemma auxiliary_zero_auxiliary_one_two {n : ℕ} (T : Brick 2 n) :
    (T.auxiliary 0).auxiliary 1 = T.remoteMate := by
  have h : symmDiff ({(0 : Fin 2)} : Finset (Fin 2)) {1} = Finset.univ := by decide
  rw [Brick.auxiliary_def, Brick.auxiliary_def, Brick.flip_flip, h, Brick.remoteMate_def]
private lemma orthArea_three_zero {n : ℕ} (T : Brick 3 n) :
    T.orthArea 0 = T.edge 1 * T.edge 2 := by
  have h : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  rw [Brick.orthArea_def, h, Finset.prod_pair (by decide)]
private lemma orthArea_three_one {n : ℕ} (T : Brick 3 n) :
    T.orthArea 1 = T.edge 0 * T.edge 2 := by
  have h : (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} := by decide
  rw [Brick.orthArea_def, h, Finset.prod_pair (by decide)]
private lemma orthArea_three_two {n : ℕ} (T : Brick 3 n) :
    T.orthArea 2 = T.edge 0 * T.edge 1 := by
  have h : (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} := by decide
  rw [Brick.orthArea_def, h, Finset.prod_pair (by decide)]
private lemma auxiliary_zero_auxiliary_one_three {n : ℕ} (T : Brick 3 n) :
    (T.auxiliary 0).auxiliary 1 = T.flip {0, 1} := by
  have h : symmDiff ({(0 : Fin 3)} : Finset (Fin 3)) {1} = {0, 1} := by decide
  rw [Brick.auxiliary_def, Brick.auxiliary_def, Brick.flip_flip, h]
private lemma flip_zero_one_auxiliary_two_three {n : ℕ} (T : Brick 3 n) :
    (T.flip {0, 1}).auxiliary 2 = T.remoteMate := by
  have h : symmDiff ({(0 : Fin 3), 1} : Finset (Fin 3)) {2} = Finset.univ := by decide
  rw [Brick.auxiliary_def, Brick.flip_flip, h, Brick.remoteMate_def]
private lemma neg_one_pow_eq_of_mod_two_eq {R : Type*} [Ring R] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]; simp
private lemma sum_chessFile_eq_sum_update {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (i : Fin d) (base : Fin d → Fin n) (f : (Fin d → Fin n) → R) :
    ∑ x ∈ chessFile i base, f x = ∑ u : Fin n, f (Function.update base i u) := by
  symm
  refine Finset.sum_bij (fun u _ ↦ Function.update base i u)
    (fun u _ ↦ mem_chessFile_iff.mpr fun j hj ↦ Function.update_of_ne hj u base)
    (fun u₁ _ u₂ _ h ↦ by simpa using congrFun h i)
    (fun x hx ↦ ⟨x i, Finset.mem_univ _, funext fun j ↦ ?_⟩) (fun _ _ ↦ rfl)
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, mem_chessFile_iff.mp hx j hj]

end Helpers

/-! ### Section 4 Part 2a: Case `d = 2` and Ryser numbers (items 4.24–4.25) -/

namespace Brick

section DimensionTwo
variable {n : ℕ}

/-- The Ryser number `(T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ)` of a `2`-dimensional brick `T` in
`Fin 2 → Fin n`. -/
def ryserNumber (T : Brick 2 n) : ℤ := (T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ)
lemma ryserNumber_def (T : Brick 2 n) :
    T.ryserNumber = (T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ) := rfl

/-- The Ryser number of `T.remoteMate` equals `-T.ryserNumber`. -/
@[simp] theorem ryserNumber_remoteMate (T : Brick 2 n) :
    T.remoteMate.ryserNumber = -T.ryserNumber := by
  have h0 : T.edge 0 ≤ n := T.edge_le 0
  have h1 : T.edge 1 ≤ n := T.edge_le 1
  rw [ryserNumber_def, ryserNumber_def, edge_remoteMate, edge_remoteMate]; omega

/-- If `T.edge 0 + T.edge 1 = n`, the first auxiliary brick `T.auxiliary 0` is a square. -/
theorem edge_auxiliary_zero_eq_of_add_edge_eq {T : Brick 2 n} (h : T.edge 0 + T.edge 1 = n) :
    (T.auxiliary 0).edge 0 = (T.auxiliary 0).edge 1 := by
  rw [edge_auxiliary_self, edge_auxiliary_of_ne T (by decide)]; omega

/-- If `T.edge 0 + T.edge 1 = n`, the second auxiliary brick `T.auxiliary 1` is a square. -/
theorem edge_auxiliary_one_eq_of_add_edge_eq {T : Brick 2 n} (h : T.edge 0 + T.edge 1 = n) :
    (T.auxiliary 1).edge 0 = (T.auxiliary 1).edge 1 := by
  rw [edge_auxiliary_of_ne T (by decide), edge_auxiliary_self]; omega

/-- If `T.edge 0 + T.edge 1 = n`, the Ryser number of `T` equals `0`. -/
theorem ryserNumber_eq_zero_of_add_edge_eq {T : Brick 2 n} (h : T.edge 0 + T.edge 1 = n) :
    T.ryserNumber = 0 := by rw [ryserNumber_def]; omega

end DimensionTwo
end Brick

namespace LatinSuperCube

section DimensionTwo
variable {n : ℕ}

/-- In a `2`-dimensional Latin supercube `L`, the auxiliary brick `T.auxiliary 0` contains
`T.edge 1 - |L.rooks ∩ T.cells|` rooks. -/
theorem card_rooks_inter_auxiliary_zero_two (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    ((L.rooks ∩ (T.auxiliary 0).cells).card : ℤ) =
      (T.edge 1 : ℤ) - ((L.rooks ∩ T.cells).card : ℤ) := by
  have h := L.card_rooks_inter_add_auxiliary T 0; rw [orthArea_two_zero] at h; omega

/-- In a `2`-dimensional Latin supercube `L`, the auxiliary brick `T.auxiliary 1` contains
`T.edge 0 - |L.rooks ∩ T.cells|` rooks. -/
theorem card_rooks_inter_auxiliary_one_two (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    ((L.rooks ∩ (T.auxiliary 1).cells).card : ℤ) =
      (T.edge 0 : ℤ) - ((L.rooks ∩ T.cells).card : ℤ) := by
  have h := L.card_rooks_inter_add_auxiliary T 1; rw [orthArea_two_one] at h; omega

/-- In a `2`-dimensional Latin supercube `L`, the remote mate `T.remoteMate` contains
`n - T.edge 0 - T.edge 1 + |L.rooks ∩ T.cells|` rooks. -/
theorem card_rooks_inter_remoteMate_two (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      (n : ℤ) - (T.edge 0 : ℤ) - (T.edge 1 : ℤ) + ((L.rooks ∩ T.cells).card : ℤ) := by
  have h0 : T.edge 0 ≤ n := T.edge_le 0
  have h1 := L.card_rooks_inter_add_auxiliary T 0
  have h2 := L.card_rooks_inter_add_auxiliary (T.auxiliary 0) 1
  rw [orthArea_two_zero] at h1
  rw [auxiliary_zero_auxiliary_one_two, orthArea_two_one, Brick.edge_auxiliary_self] at h2
  omega

/-- In a `2`-dimensional Latin supercube `L`, the difference between the rook counts in `T` and
`T.remoteMate` equals `T.edge 0 + T.edge 1 - n`. -/
theorem card_rooks_sub_remoteMate_two (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    ((L.rooks ∩ T.cells).card : ℤ) - ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      (T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ) := by
  have h := L.card_rooks_inter_remoteMate_two T; omega

/-- In a `2`-dimensional Latin supercube `L`, the difference between the rook counts in `T` and
`T.remoteMate` equals `T.ryserNumber`. -/
theorem card_rooks_sub_remoteMate_eq_ryserNumber (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    ((L.rooks ∩ T.cells).card : ℤ) - ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      T.ryserNumber := by
  rw [L.card_rooks_sub_remoteMate_two T, Brick.ryserNumber_def]

/-- In a `2`-dimensional Latin supercube `L`, the rook count in `T.remoteMate` equals the rook
count in `T` minus `T.ryserNumber`. -/
theorem card_rooks_remoteMate_eq_sub_ryserNumber (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      ((L.rooks ∩ T.cells).card : ℤ) - T.ryserNumber := by
  have h := L.card_rooks_sub_remoteMate_eq_ryserNumber T; omega

/-- In a `2`-dimensional Latin supercube `L`, the rook count in `T.remoteMate` equals the rook
count in `T` plus `T.remoteMate.ryserNumber`. -/
theorem card_rooks_remoteMate_eq_add_ryserNumber_remoteMate (L : LatinSuperCube 2 n)
    (T : Brick 2 n) :
    ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      ((L.rooks ∩ T.cells).card : ℤ) + T.remoteMate.ryserNumber := by
  rw [T.ryserNumber_remoteMate, ← sub_eq_add_neg, L.card_rooks_remoteMate_eq_sub_ryserNumber]

/-- If `T.edge 0 + T.edge 1 = n` in a `2`-dimensional Latin supercube `L`, then `T` and
`T.remoteMate` contain the same number of rooks. -/
theorem card_rooks_inter_eq_remoteMate_of_add_edge_eq (L : LatinSuperCube 2 n) {T : Brick 2 n}
    (h : T.edge 0 + T.edge 1 = n) :
    (L.rooks ∩ T.cells).card = (L.rooks ∩ T.remoteMate.cells).card := by
  have hsub := L.card_rooks_sub_remoteMate_eq_ryserNumber T
  rw [T.ryserNumber_eq_zero_of_add_edge_eq h] at hsub; omega

/-! ### Section 4 Part 2b: Case `d = 3` rook counts -/

/-- In a `3`-dimensional Latin supercube `L`, the auxiliary brick `T.auxiliary 0` contains
`T.edge 1 * T.edge 2 - |L.rooks ∩ T.cells|` rooks. -/
theorem card_rooks_inter_auxiliary_zero_three (L : LatinSuperCube 3 n) (T : Brick 3 n) :
    ((L.rooks ∩ (T.auxiliary 0).cells).card : ℤ) =
      (T.edge 1 : ℤ) * (T.edge 2 : ℤ) - ((L.rooks ∩ T.cells).card : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (L.card_rooks_inter_add_auxiliary T 0)
  rw [orthArea_three_zero] at h
  push_cast at h
  linarith

/-- Over `ℚ` (`n ≠ 0`), the distance-`2` brick `T.flip {0, 1}` in a `3`-dimensional Latin supercube
`L` contains `((T.flip {0, 1}).volume - T.volume) / n + |L.rooks ∩ T.cells|` rooks. -/
theorem card_rooks_inter_flip_zero_one_three [NeZero n] (L : LatinSuperCube 3 n) (T : Brick 3 n) :
    ((L.rooks ∩ (T.flip {0, 1}).cells).card : ℚ) =
      (((T.flip {0, 1}).volume : ℚ) - (T.volume : ℚ)) / (n : ℚ) +
        ((L.rooks ∩ T.cells).card : ℚ) := by
  have hcard : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
  simpa [hcard] using L.card_rooks_inter_flip_eq T {0, 1}

/-- In any `3`-dimensional Latin supercube `L`, for every brick `T : Brick 3 n` (including
degenerate cases with `T.edge 2 = 0` or `T.edge 2 = n`), the total number of rooks in `T` and
`T.remoteMate` equals `n ^ 2 - (a + b + c) * n + (a * b + b * c + c * a)`. -/
theorem card_rooks_add_remoteMate_three (L : LatinSuperCube 3 n) (T : Brick 3 n) :
    ((L.rooks ∩ T.cells).card : ℤ) + ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      (n : ℤ) ^ 2 - ((T.edge 0 : ℤ) + T.edge 1 + T.edge 2) * n +
        ((T.edge 0 : ℤ) * T.edge 1 + (T.edge 1 : ℤ) * T.edge 2 + (T.edge 2 : ℤ) * T.edge 0) := by
  have ha : T.edge 0 ≤ n := T.edge_le 0
  have hb : T.edge 1 ≤ n := T.edge_le 1
  have h1 := congrArg (Nat.cast (R := ℤ)) (L.card_rooks_inter_add_auxiliary T 0)
  have h2 := congrArg (Nat.cast (R := ℤ)) (L.card_rooks_inter_add_auxiliary (T.auxiliary 0) 1)
  have h3 := congrArg (Nat.cast (R := ℤ)) (L.card_rooks_inter_add_auxiliary (T.flip {0, 1}) 2)
  rw [orthArea_three_zero] at h1
  rw [auxiliary_zero_auxiliary_one_three, orthArea_three_one, Brick.edge_auxiliary_self,
    Brick.edge_auxiliary_of_ne T (by decide)] at h2
  rw [flip_zero_one_auxiliary_two_three, orthArea_three_two, Brick.edge_flip, Brick.edge_flip] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false, or_true,
    ↓reduceIte] at h3
  push_cast [ha, hb] at h1 h2 h3
  linear_combination h1 - h2 + h3

end DimensionTwo

end LatinSuperCube

/-! ### Section 4 Part 2c: `d`-fold stochastic arrays and stochastic distribution (4.26–4.30) -/

section MultistochasticDefs

/-- A `d`-dimensional array `M : (Fin d → Fin n) → R` has unit file sums when the sum of its
entries along every `1`-dimensional file `chessFile i base` equals `1`. -/
def IsLineSumOne {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R]
    (M : (Fin d → Fin n) → R) : Prop :=
  ∀ (i : Fin d) (base : Fin d → Fin n), ∑ x ∈ chessFile i base, M x = 1
lemma isLineSumOne_def {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R]
    (M : (Fin d → Fin n) → R) :
    IsLineSumOne M = ∀ (i : Fin d) (base : Fin d → Fin n), ∑ x ∈ chessFile i base, M x = 1 := rfl
@[grind =] lemma isLineSumOne_iff {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R]
    {M : (Fin d → Fin n) → R} :
    IsLineSumOne M ↔ ∀ (i : Fin d) (base : Fin d → Fin n), ∑ x ∈ chessFile i base, M x = 1 :=
  Iff.rfl

/-- A `d`-dimensional array `M : (Fin d → Fin n) → R` is multistochastic (`d`-fold stochastic) when
every entry of `M` is nonnegative and every `1`-dimensional file sums to `1`. -/
def IsMultistochastic {d n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (M : (Fin d → Fin n) → R) : Prop :=
  (∀ x, 0 ≤ M x) ∧ IsLineSumOne M
lemma isMultistochastic_def {d n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (M : (Fin d → Fin n) → R) :
    IsMultistochastic M = ((∀ x, 0 ≤ M x) ∧ IsLineSumOne M) := rfl
@[grind =] lemma isMultistochastic_iff {d n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    {M : (Fin d → Fin n) → R} :
    IsMultistochastic M ↔ (∀ x, 0 ≤ M x) ∧ IsLineSumOne M := Iff.rfl

/-- Every entry of a multistochastic array `M` is nonnegative. -/
theorem IsMultistochastic.nonneg {d n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    {M : (Fin d → Fin n) → R} (hM : IsMultistochastic M) (x : Fin d → Fin n) : 0 ≤ M x := hM.1 x

/-- Every multistochastic array `M` satisfies `IsLineSumOne M`. -/
theorem IsMultistochastic.isLineSumOne {d n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    {M : (Fin d → Fin n) → R} (hM : IsMultistochastic M) : IsLineSumOne M := hM.2

end MultistochasticDefs

namespace LatinSuperCube

section Indicator

/-- The `(0, 1)`-valued characteristic array of the rook set of `L : LatinSuperCube d n` with
entries in `R`. -/
def indicator {d n : ℕ} (R : Type*) [Zero R] [One R] (L : LatinSuperCube d n)
    (x : Fin d → Fin n) : R := if x ∈ L.rooks then 1 else 0
lemma indicator_def {d n : ℕ} (R : Type*) [Zero R] [One R] (L : LatinSuperCube d n) :
    L.indicator R = fun x ↦ if x ∈ L.rooks then 1 else 0 := rfl
@[simp, grind =] lemma indicator_apply {d n : ℕ} (R : Type*) [Zero R] [One R]
    (L : LatinSuperCube d n) (x : Fin d → Fin n) :
    L.indicator R x = if x ∈ L.rooks then 1 else 0 := rfl

/-- Summing `L.indicator R` over a cell set `X` yields `((L.rooks ∩ X).card : R)`. -/
theorem sum_indicator_eq_card_rooks_inter {d n : ℕ} (R : Type*) [AddCommMonoidWithOne R]
    (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) :
    ∑ x ∈ X, L.indicator R x = ((L.rooks ∩ X).card : R) := by
  simp only [indicator_apply]
  rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const, nsmul_one]

/-- The characteristic array `L.indicator R` of any Latin supercube `L` has unit file sums. -/
theorem isLineSumOne_indicator {d n : ℕ} (R : Type*) [AddCommMonoidWithOne R]
    (L : LatinSuperCube d n) : IsLineSumOne (L.indicator R) := fun i base ↦ by
  rw [L.sum_indicator_eq_card_rooks_inter R (chessFile i base),
    L.card_rooks_inter_chessFile i base, Nat.cast_one]

/-- The characteristic array `L.indicator R` of any Latin supercube `L` is multistochastic. -/
theorem isMultistochastic_indicator {d n : ℕ} (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] (L : LatinSuperCube d n) : IsMultistochastic (L.indicator R) :=
  ⟨fun x ↦ by by_cases hx : x ∈ L.rooks <;> simp [hx], L.isLineSumOne_indicator R⟩

end Indicator
end LatinSuperCube

section MatrixBridge

private lemma sum_chessFile_two_zero {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin n) (Fin n) R) (base : Fin 2 → Fin n) :
    ∑ x ∈ chessFile (0 : Fin 2) base, A (x 0) (x 1) = ∑ i : Fin n, A i (base 1) := by
  rw [sum_chessFile_eq_sum_update]; exact Finset.sum_congr rfl fun u _ ↦ by simp

private lemma sum_chessFile_two_one {n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin n) (Fin n) R) (base : Fin 2 → Fin n) :
    ∑ x ∈ chessFile (1 : Fin 2) base, A (x 0) (x 1) = ∑ j : Fin n, A (base 0) j := by
  rw [sum_chessFile_eq_sum_update]; exact Finset.sum_congr rfl fun u _ ↦ by simp

/-- A `2`-dimensional array `(x 0, x 1) ↦ A (x 0) (x 1)` is multistochastic if and only if the
square matrix `A : Matrix (Fin n) (Fin n) R` belongs to `doublyStochastic R (Fin n)`. -/
theorem isMultistochastic_matrix_iff {n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix (Fin n) (Fin n) R} :
    IsMultistochastic (fun x : Fin 2 → Fin n ↦ A (x 0) (x 1)) ↔
      A ∈ doublyStochastic R (Fin n) := by
  rw [isMultistochastic_iff, isLineSumOne_iff, mem_doublyStochastic_iff_sum]
  refine ⟨fun ⟨hnn, hline⟩ ↦ ⟨fun i j ↦ hnn ![i, j], fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hnn, hrow, hcol⟩ ↦ ⟨fun x ↦ hnn (x 0) (x 1), fun ⟨k, hk⟩ base ↦ ?_⟩⟩
  · simpa using (sum_chessFile_two_one A ![i, i]).symm.trans (hline 1 ![i, i])
  · simpa using (sum_chessFile_two_zero A ![j, j]).symm.trans (hline 0 ![j, j])
  · match k with
    | 0 => exact (sum_chessFile_two_zero A base).trans (hcol (base 1))
    | 1 => exact (sum_chessFile_two_one A base).trans (hrow (base 0))
    | _ + 2 => omega

end MatrixBridge

section StochasticDistribution

private lemma sum_cells_of_edge_eq_semiring {d n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    {M : (Fin d → Fin n) → R} (hM : IsLineSumOne M) {T : Brick d n} {i : Fin d}
    (hi : T.edge i = n) :
    ∑ x ∈ T.cells, M x = (T.orthArea i : R) := by
  have hsides : T.sides i = Finset.univ :=
    Finset.eq_univ_of_card (T.sides i) ((T.card_sides i).trans (hi.trans (Fintype.card_fin n).symm))
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let S' : Finset (Fin d) := Finset.univ.erase i
  let P : Finset (S' → Fin n) := Fintype.piFinset fun k : S' ↦ T.sides k.1
  let lift : (S' → Fin n) → (Fin d → Fin n) :=
    fun u j ↦ if hj : j ∈ S' then u ⟨j, hj⟩ else ⟨0, hn⟩
  have hpart : ∑ x ∈ T.cells, M x =
      ∑ u ∈ P, ∑ x ∈ T.cells with (fun k : S' ↦ x k.1) = u, M x :=
    (Finset.sum_fiberwise_of_maps_to
      (fun _ hx ↦ Fintype.mem_piFinset.mpr fun k ↦ Brick.mem_cells_iff.mp hx k.1) M).symm
  have hfiber : ∀ u ∈ P,
      (T.cells.filter fun x ↦ (fun k : S' ↦ x k.1) = u) = chessFile i (lift u) :=
    fun u hu ↦ Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Brick.mem_cells_iff, mem_chessFile_iff, lift]
      refine ⟨fun ⟨_, hxu⟩ j hji ↦ ?_, fun hxf ↦ ⟨fun j ↦ ?_, funext fun ⟨j, hjS⟩ ↦ ?_⟩⟩
      · have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        simp [hjS, congrFun hxu ⟨j, hjS⟩]
      · by_cases hji : j = i
        · simp [hji, hsides]
        · have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [show x j = u ⟨j, hjS⟩ by simpa [hjS] using hxf j hji]
          exact Fintype.mem_piFinset.mp hu ⟨j, hjS⟩
      · simpa [hjS] using hxf j (Finset.mem_erase.mp hjS).1
  have hPcard : P.card = T.orthArea i := by
    simp only [P, Fintype.card_piFinset, Brick.orthArea_def, Brick.edge_def]
    exact Finset.prod_coe_sort S' fun j ↦ (T.sides j).card
  rw [hpart, Finset.sum_congr rfl fun u hu ↦ by rw [hfiber u hu, hM i (lift u)],
    Finset.sum_const, nsmul_one, hPcard]

private lemma sum_cells_add_auxiliary_semiring {d n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    {M : (Fin d → Fin n) → R} (hM : IsLineSumOne M) (T : Brick d n) (i : Fin d) :
    ∑ x ∈ T.cells, M x + ∑ x ∈ (T.auxiliary i).cells, M x = (T.orthArea i : R) := by
  rw [← Finset.sum_union (T.disjoint_cells_auxiliary i), T.cells_union_auxiliary i,
    sum_cells_of_edge_eq_semiring hM (T.edge_spanAxis_self i), T.orthArea_spanAxis_self i]

/-- Over a commutative ring `R` (`n ≠ 0`), if `M` has unit file sums and `T.edge i = n`, then the
sum of `M` over `T.cells` equals `(T.orthArea i : R)`. -/
theorem sum_cells_of_edge_eq_of_isLineSumOne {d n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {M : (Fin d → Fin n) → R} (hM : IsLineSumOne M) {T : Brick d n} {i : Fin d}
    (hi : T.edge i = n) :
    ∑ x ∈ T.cells, M x = (T.orthArea i : R) :=
  sum_cells_of_edge_eq_semiring hM hi

/-- Division-free stochastic Distribution Theorem over any commutative ring `R` for any array `M`
with unit file sums. -/
theorem natCast_mul_sum_flip_of_isLineSumOne {d n : ℕ} {R : Type*} [CommRing R]
    {M : (Fin d → Fin n) → R} (hM : IsLineSumOne M) (T : Brick d n) (I : Finset (Fin d)) :
    (n : R) * ∑ x ∈ (T.flip I).cells, M x =
      ((T.flip I).volume : R) -
        (-1 : R) ^ I.card * ((T.volume : R) - (n : R) * ∑ x ∈ T.cells, M x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Finset.eq_empty_of_isEmpty I]
      simp
    · let i₀ : Fin d := ⟨0, hd⟩
      have hv1 : T.volume = 0 := by
        rw [Brick.volume_eq_prod_edge]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.eq_zero_of_le_zero (T.edge_le i₀))
      have hv2 : (T.flip I).volume = 0 := by
        rw [Brick.volume_eq_prod_edge]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Nat.eq_zero_of_le_zero ((T.flip I).edge_le i₀))
      simp [hv1, hv2]
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      have haux : (T.flip J).auxiliary i = T.flip (insert i J) := by
        rw [Brick.auxiliary_def, Brick.flip_flip]; congr 1; ext k
        by_cases hki : k = i <;> simp [Finset.mem_symmDiff, hki, hi]
      have hsum := sum_cells_add_auxiliary_semiring hM (T.flip J) i
      have hvol : (T.flip J).volume + ((T.flip J).auxiliary i).volume =
          (T.flip J).orthArea i * n := by
        rw [(T.flip J).volume_add_volume_auxiliary i, (T.flip J).volume_spanAxis i]
      rw [haux] at hsum hvol
      have hvolR := congrArg (Nat.cast (R := R)) hvol
      push_cast at hvolR
      have hrel : (n : R) * ∑ x ∈ (T.flip (insert i J)).cells, M x =
          ((T.flip J).volume : R) + ((T.flip (insert i J)).volume : R) -
            (n : R) * ∑ x ∈ (T.flip J).cells, M x := by
        linear_combination (n : R) * hsum - hvolR
      rw [hrel, ih, Finset.card_insert_of_notMem hi, pow_succ]
      ring

/-- Stochastic Distribution Theorem over any characteristic-zero field `K` (`n ≠ 0`) for any array
`M` with unit file sums. -/
theorem sum_flip_eq_of_isLineSumOne {d n : ℕ} [NeZero n] {K : Type*} [Field K] [CharZero K]
    {M : (Fin d → Fin n) → K} (hM : IsLineSumOne M) (T : Brick d n) (I : Finset (Fin d)) :
    ∑ x ∈ (T.flip I).cells, M x =
      ((T.flip I).volume : K) / (n : K) -
        (-1 : K) ^ I.card * ((T.volume : K) / (n : K) - ∑ x ∈ T.cells, M x) := by
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := natCast_mul_sum_flip_of_isLineSumOne hM T I
  rw [eq_sub_iff_add_eq] at h ⊢; field_simp; linear_combination h

/-- In arrays with unit file sums over a characteristic-zero field `K` (`n ≠ 0`), the entry sum in
`T.flip I` depends only on the entry sum in `T`, the volumes of `T` and `T.flip I`, and the parity
of `I.card`. -/
theorem sum_flip_eq_sum_flip_of_isLineSumOne {d₁ d₂ n : ℕ} [NeZero n]
    {K : Type*} [Field K] [CharZero K]
    {M₁ : (Fin d₁ → Fin n) → K} {M₂ : (Fin d₂ → Fin n) → K}
    (hM₁ : IsLineSumOne M₁) (hM₂ : IsLineSumOne M₂)
    {T₁ : Brick d₁ n} {T₂ : Brick d₂ n}
    {I₁ : Finset (Fin d₁)} {I₂ : Finset (Fin d₂)}
    (hsum : ∑ x ∈ T₁.cells, M₁ x = ∑ x ∈ T₂.cells, M₂ x)
    (hvol : T₁.volume = T₂.volume)
    (hvol_flip : (T₁.flip I₁).volume = (T₂.flip I₂).volume)
    (hpar : I₁.card % 2 = I₂.card % 2) :
    ∑ x ∈ (T₁.flip I₁).cells, M₁ x = ∑ x ∈ (T₂.flip I₂).cells, M₂ x := by
  rw [sum_flip_eq_of_isLineSumOne hM₁ T₁ I₁, sum_flip_eq_of_isLineSumOne hM₂ T₂ I₂,
    hsum, hvol, hvol_flip, neg_one_pow_eq_of_mod_two_eq hpar]

/-- Cruse's remote-mate sum identity in dimension `3` for any array `M` with unit file sums over a
commutative ring `R`. -/
theorem sum_cells_add_remoteMate_three_of_isLineSumOne {n : ℕ} {R : Type*} [CommRing R]
    {M : (Fin 3 → Fin n) → R} (hM : IsLineSumOne M) (T : Brick 3 n) :
    ∑ x ∈ T.cells, M x + ∑ x ∈ T.remoteMate.cells, M x =
      (n : R) ^ 2 - ((T.edge 0 : R) + T.edge 1 + T.edge 2) * n +
        ((T.edge 0 : R) * T.edge 1 + (T.edge 1 : R) * T.edge 2 + (T.edge 2 : R) * T.edge 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Fin 3 → Fin 0) := ⟨fun f ↦ (f 0).elim0⟩
    rw [Finset.eq_empty_of_isEmpty T.cells, Finset.eq_empty_of_isEmpty T.remoteMate.cells,
      Nat.eq_zero_of_le_zero (T.edge_le 0), Nat.eq_zero_of_le_zero (T.edge_le 1),
      Nat.eq_zero_of_le_zero (T.edge_le 2)]; simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have ha : T.edge 0 ≤ n := T.edge_le 0; have hb : T.edge 1 ≤ n := T.edge_le 1
    have h1 := sum_cells_add_auxiliary_semiring hM T 0
    have h2 := sum_cells_add_auxiliary_semiring hM (T.auxiliary 0) 1
    have h3 := sum_cells_add_auxiliary_semiring hM (T.flip {0, 1}) 2
    rw [orthArea_three_zero] at h1
    rw [auxiliary_zero_auxiliary_one_three, orthArea_three_one, Brick.edge_auxiliary_self,
      Brick.edge_auxiliary_of_ne T (by decide)] at h2
    rw [flip_zero_one_auxiliary_two_three, orthArea_three_two, Brick.edge_flip,
      Brick.edge_flip] at h3
    simp only [Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false, or_true,
      ↓reduceIte] at h3
    push_cast [ha, hb] at h1 h2 h3; linear_combination h1 - h2 + h3

/-- For any `3`-dimensional array `M` with unit file sums over a commutative ring `R`, the sum of
entries in `T` and `T.remoteMate` is an integer cast. -/
theorem exists_intCast_sum_cells_add_remoteMate_three {n : ℕ} {R : Type*} [CommRing R]
    {M : (Fin 3 → Fin n) → R} (hM : IsLineSumOne M) (T : Brick 3 n) :
    ∃ m : ℤ, ∑ x ∈ T.cells, M x + ∑ x ∈ T.remoteMate.cells, M x = (m : R) := by
  refine ⟨(n : ℤ) ^ 2 - ((T.edge 0 : ℤ) + T.edge 1 + T.edge 2) * n +
    ((T.edge 0 : ℤ) * T.edge 1 + (T.edge 1 : ℤ) * T.edge 2 + (T.edge 2 : ℤ) * T.edge 0), ?_⟩
  rw [sum_cells_add_remoteMate_three_of_isLineSumOne hM T]; push_cast; rfl

/-- Remote-mate difference identity in dimension `2` for any array `M` with unit file sums over a
commutative ring `R`: `∑_{T} M - ∑_{T.remoteMate} M = T.ryserNumber`. -/
theorem sum_cells_sub_remoteMate_two_of_isLineSumOne {n : ℕ} {R : Type*} [CommRing R]
    {M : (Fin 2 → Fin n) → R} (hM : IsLineSumOne M) (T : Brick 2 n) :
    ∑ x ∈ T.cells, M x - ∑ x ∈ T.remoteMate.cells, M x = (T.ryserNumber : R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Fin 2 → Fin 0) := ⟨fun f ↦ (f 0).elim0⟩
    rw [Finset.eq_empty_of_isEmpty T.cells, Finset.eq_empty_of_isEmpty T.remoteMate.cells,
      Brick.ryserNumber_def, Nat.eq_zero_of_le_zero (T.edge_le 0),
      Nat.eq_zero_of_le_zero (T.edge_le 1)]; simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have ha : T.edge 0 ≤ n := T.edge_le 0
    have h1 := sum_cells_add_auxiliary_semiring hM T 0
    have h2 := sum_cells_add_auxiliary_semiring hM (T.auxiliary 0) 1
    rw [orthArea_two_zero] at h1
    rw [auxiliary_zero_auxiliary_one_two, orthArea_two_one, Brick.edge_auxiliary_self] at h2
    rw [Brick.ryserNumber_def]; push_cast [ha] at h1 h2 ⊢; linear_combination h1 - h2

/-- For any `2`-dimensional array `M` with unit file sums over a commutative ring `R`, the
difference between the entry sums in `T` and `T.remoteMate` is an integer cast. -/
theorem exists_intCast_sum_cells_sub_remoteMate_two {n : ℕ} {R : Type*} [CommRing R]
    {M : (Fin 2 → Fin n) → R} (hM : IsLineSumOne M) (T : Brick 2 n) :
    ∃ m : ℤ, ∑ x ∈ T.cells, M x - ∑ x ∈ T.remoteMate.cells, M x = (m : R) :=
  ⟨T.ryserNumber, sum_cells_sub_remoteMate_two_of_isLineSumOne hM T⟩

/-- Remark 4.29 sharpness witness: in the triply stochastic array `M = fun _ ↦ 1 / 3` on
`Fin 3 → Fin 3`, the visible real `1 × 1 × 1` brick `T = Brick.origin ![1, 1, 1]` has entry sum
`1 / 3 ∉ ℤ`, whereas `∑_{x ∈ T} M x + ∑_{x ∈ T.remoteMate} M x = 3 ∈ ℤ`. -/
theorem exists_isMultistochastic_non_int_sum_cells :
    ∃ (M : (Fin 3 → Fin 3) → ℚ) (T : Brick 3 3),
      IsMultistochastic M ∧ T.IsVisible ∧ T.IsReal ∧
        (∀ m : ℤ, ∑ x ∈ T.cells, M x ≠ (m : ℚ)) ∧
        ∃ m : ℤ, ∑ x ∈ T.cells, M x + ∑ x ∈ T.remoteMate.cells, M x = (m : ℚ) := by
  let M : (Fin 3 → Fin 3) → ℚ := fun _ ↦ (1 : ℚ) / 3
  let T : Brick 3 3 := Brick.origin (n := 3) ![1, 1, 1]
  have hM : IsMultistochastic M := by
    refine ⟨fun _ ↦ by norm_num, fun i base ↦ ?_⟩
    rw [sum_chessFile_eq_sum_update]
    simp [M]
  have hvis : T.IsVisible := Brick.isVisible_origin ![1, 1, 1]
  have hreal : T.IsReal := Brick.isReal_iff.mpr fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => change 1 ≤ T.edge 0 ∧ T.edge 0 < 3; simp [T]
    | 1 => change 1 ≤ T.edge 1 ∧ T.edge 1 < 3; simp [T]
    | 2 => change 1 ≤ T.edge 2 ∧ T.edge 2 < 3; simp [T]
    | _ + 3 => omega
  have hsumT : ∑ x ∈ T.cells, M x = (1 : ℚ) / 3 := by
    have hvol : T.cells.card = 1 := by
      rw [Brick.card_cells, Fin.prod_univ_three]
      simp [T]
    simp [M, hvol]
  have hnot_int : ∀ m : ℤ, ∑ x ∈ T.cells, M x ≠ (m : ℚ) := by
    intro m hm
    rw [hsumT] at hm
    have hm3 : (1 : ℚ) = ((3 * m : ℤ) : ℚ) := by push_cast; linarith
    have hmZ : (1 : ℤ) = 3 * m := Int.cast_inj.mp hm3
    omega
  exact ⟨M, T, hM, hvis, hreal, hnot_int,
    exists_intCast_sum_cells_add_remoteMate_three hM.isLineSumOne T⟩

end StochasticDistribution

/-! ### Section 4 Part 2d: Files and layers of bricks and large bricks (items 4.31–4.35) -/

namespace Brick

section FilesLayersAndLarge
variable {d n : ℕ}

/-- The file of a brick `T` parallel to axis `i` through `base`, consisting of all cells of
`chessFile i base` that lie in `T.cells`. -/
def brickFile (T : Brick d n) (i : Fin d) (base : Fin d → Fin n) : Finset (Fin d → Fin n) :=
  chessFile i base ∩ T.cells
lemma brickFile_def (T : Brick d n) (i : Fin d) (base : Fin d → Fin n) :
    T.brickFile i base = chessFile i base ∩ T.cells := rfl
@[simp, grind =] lemma mem_brickFile_iff {T : Brick d n} {i : Fin d} {base x : Fin d → Fin n} :
    x ∈ T.brickFile i base ↔ x ∈ chessFile i base ∧ x ∈ T.cells := Finset.mem_inter

/-- The layer of a brick `T` spanned by axes `i₁` and `i₂` through `base`, consisting of all cells
of `chessLayer i₁ i₂ base` that lie in `T.cells`. -/
def brickLayer (T : Brick d n) (i₁ i₂ : Fin d) (base : Fin d → Fin n) : Finset (Fin d → Fin n) :=
  chessLayer i₁ i₂ base ∩ T.cells
lemma brickLayer_def (T : Brick d n) (i₁ i₂ : Fin d) (base : Fin d → Fin n) :
    T.brickLayer i₁ i₂ base = chessLayer i₁ i₂ base ∩ T.cells := rfl
@[simp, grind =] lemma mem_brickLayer_iff {T : Brick d n} {i₁ i₂ : Fin d} {base x : Fin d → Fin n} :
    x ∈ T.brickLayer i₁ i₂ base ↔ x ∈ chessLayer i₁ i₂ base ∧ x ∈ T.cells := Finset.mem_inter

/-- For distinct axes `i₁ ≠ i₂`, the brick layer `T.brickLayer i₁ i₂ base` is nonempty if and only
if `T.sides i₁` and `T.sides i₂` are nonempty and `base j ∈ T.sides j` for all `j ∉ {i₁, i₂}`. -/
theorem brickLayer_nonempty_iff {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} :
    (T.brickLayer i₁ i₂ base).Nonempty ↔
      (T.sides i₁).Nonempty ∧ (T.sides i₂).Nonempty ∧
        ∀ j, j ≠ i₁ → j ≠ i₂ → base j ∈ T.sides j := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hbase⟩ ↦ ?_⟩
  · obtain ⟨hxL, hxT⟩ := mem_brickLayer_iff.mp hx
    exact ⟨⟨x i₁, mem_cells_iff.mp hxT i₁⟩, ⟨x i₂, mem_cells_iff.mp hxT i₂⟩,
      fun j hj₁ hj₂ ↦ mem_chessLayer_iff.mp hxL j hj₁ hj₂ ▸ mem_cells_iff.mp hxT j⟩
  · refine ⟨Function.update (Function.update base i₁ u₁) i₂ u₂, mem_brickLayer_iff.mpr ⟨?_, ?_⟩⟩
    · exact mem_chessLayer_iff.mpr fun j hj₁ hj₂ ↦ by simp [hj₁, hj₂]
    · refine mem_cells_iff.mpr fun j ↦ ?_
      by_cases hj₂ : j = i₂
      · subst hj₂; simpa using hu₂
      · by_cases hj₁ : j = i₁
        · subst hj₁; simpa [hi] using hu₁
        · simpa [hj₁, hj₂] using hbase j hj₁ hj₂

private lemma card_brickLayer_of_off_mem {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} (hbase : ∀ j, j ≠ i₁ → j ≠ i₂ → base j ∈ T.sides j) :
    (T.brickLayer i₁ i₂ base).card = T.edge i₁ * T.edge i₂ := by
  rw [edge_def, edge_def, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ Function.update (Function.update base i₁ p.1) i₂ p.2)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    refine mem_brickLayer_iff.mpr ⟨mem_chessLayer_iff.mpr fun j hj₁ hj₂ ↦ by simp [hj₁, hj₂],
      mem_cells_iff.mpr fun j ↦ ?_⟩
    by_cases hj₂ : j = i₂
    · subst hj₂; simpa using hp₂
    · by_cases hj₁ : j = i₁
      · subst hj₁; simpa [hi] using hp₁
      · simpa [hj₁, hj₂] using hbase j hj₁ hj₂
  · have h1 : p₁.1 = p₂.1 := by simpa [hi] using congrFun h i₁
    have h2 : p₁.2 = p₂.2 := by simpa using congrFun h i₂
    exact Prod.ext h1 h2
  · obtain ⟨hxL, hxT⟩ := mem_brickLayer_iff.mp hx
    refine ⟨(x i₁, x i₂), Finset.mem_product.mpr ⟨mem_cells_iff.mp hxT i₁, mem_cells_iff.mp hxT i₂⟩,
      funext fun j ↦ ?_⟩
    by_cases hj₂ : j = i₂
    · subst hj₂; simp
    · by_cases hj₁ : j = i₁
      · subst hj₁; simp [hi]
      · simp [hj₁, hj₂, mem_chessLayer_iff.mp hxL j hj₁ hj₂]

/-- For distinct axes `i₁ ≠ i₂` and `base ∈ T.cells`, the brick layer `T.brickLayer i₁ i₂ base` has
cardinality `T.edge i₁ * T.edge i₂`. -/
theorem card_brickLayer_of_mem {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} (hbase : base ∈ T.cells) :
    (T.brickLayer i₁ i₂ base).card = T.edge i₁ * T.edge i₂ :=
  card_brickLayer_of_off_mem hi fun j _ _ ↦ mem_cells_iff.mp hbase j

/-- Every nonempty brick layer `T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) has cardinality
`T.edge i₁ * T.edge i₂`. -/
theorem card_brickLayer_of_nonempty {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    (T.brickLayer i₁ i₂ base).card = T.edge i₁ * T.edge i₂ :=
  card_brickLayer_of_off_mem hi ((brickLayer_nonempty_iff hi).mp hne).2.2

/-- A brick `T` is large when there exist distinct coordinate axes `i₁ ≠ i₂` such that `T` has a
nonempty `(i₁, i₂)`-layer and `n < T.edge i₁ + T.edge i₂`. -/
def IsLarge (T : Brick d n) : Prop :=
  ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ (∃ base, (T.brickLayer i₁ i₂ base).Nonempty) ∧
    n < T.edge i₁ + T.edge i₂
lemma isLarge_def (T : Brick d n) :
    T.IsLarge = ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ (∃ base, (T.brickLayer i₁ i₂ base).Nonempty) ∧
      n < T.edge i₁ + T.edge i₂ := rfl
@[grind =] lemma isLarge_iff {T : Brick d n} :
    T.IsLarge ↔ ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ (∃ base, (T.brickLayer i₁ i₂ base).Nonempty) ∧
      n < T.edge i₁ + T.edge i₂ := Iff.rfl

/-- For a non-degenerate brick `T`, `T.IsLarge` holds if and only if there exist distinct axes
`i₁ ≠ i₂` with `n < T.edge i₁ + T.edge i₂`. -/
theorem isLarge_iff_exists_lt_add_edge {T : Brick d n} (hT : T.IsNonDegenerate) :
    T.IsLarge ↔ ∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ n < T.edge i₁ + T.edge i₂ := by
  obtain ⟨base, hbase⟩ := T.cells_nonempty_iff.mpr hT
  have hmem : ∀ i₁ i₂ : Fin d, base ∈ T.brickLayer i₁ i₂ base :=
    fun i₁ i₂ ↦ mem_brickLayer_iff.mpr ⟨mem_chessLayer_iff.mpr fun _ _ _ ↦ rfl, hbase⟩
  rw [isLarge_iff]
  refine exists_congr fun i₁ ↦ exists_congr fun i₂ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨⟨base, base, hmem i₁ i₂⟩, h⟩⟩

/-- A brick `T` is uniformly large when `n < T.edge i₁ + T.edge i₂` holds for every pair of distinct
coordinate axes `i₁ ≠ i₂`. -/
def IsUniformlyLarge (T : Brick d n) : Prop :=
  ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → n < T.edge i₁ + T.edge i₂
lemma isUniformlyLarge_def (T : Brick d n) :
    T.IsUniformlyLarge = ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → n < T.edge i₁ + T.edge i₂ := rfl
@[grind =] lemma isUniformlyLarge_iff {T : Brick d n} :
    T.IsUniformlyLarge ↔ ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → n < T.edge i₁ + T.edge i₂ := Iff.rfl

/-- In dimension `2`, existential largeness `T.IsLarge` implies uniform largeness
`T.IsUniformlyLarge`. -/
theorem IsLarge.isUniformlyLarge_two {T : Brick 2 n} (hT : T.IsLarge) :
    T.IsUniformlyLarge := by
  obtain ⟨j₁, j₂, hj, -, hlt⟩ := hT
  intro i₁ i₂ hi
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    first | exact absurd rfl hj | exact absurd rfl hi | exact hlt | rwa [Nat.add_comm]

/-- For `T : Brick 3 n`, `T.IsUniformlyLarge` holds iff `n < T.edge 0 + T.edge 1`,
`n < T.edge 1 + T.edge 2`, and `n < T.edge 0 + T.edge 2`. -/
theorem isUniformlyLarge_three_iff {T : Brick 3 n} :
    T.IsUniformlyLarge ↔
      n < T.edge 0 + T.edge 1 ∧ n < T.edge 1 + T.edge 2 ∧ n < T.edge 0 + T.edge 2 := by
  rw [isUniformlyLarge_iff]
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 1 2 (by decide), h 0 2 (by decide)⟩,
    fun ⟨h01, h12, h02⟩ i₁ i₂ hi ↦ ?_⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    first | exact absurd rfl hi | exact h01 | exact h12 | exact h02 | rwa [Nat.add_comm]

end FilesLayersAndLarge
end Brick

/-! ### Discrepancy counterexample and sharp layer lower bounds -/

section LargeBrickBounds

/-- Counterexample in `LatinSuperCube.cyclic 3 3` showing that the visible real large brick
`Brick.origin (n := 3) ![2, 2, 1]` of size `2 × 2 × 1` possesses a nonempty `2 × 1` layer
(`brickLayer 1 2 ![1, 0, 0]`) containing `0` rooks and having indicator sum `0` in the
multistochastic array `L.indicator ℚ`. -/
theorem counterexample_large_brick_exists_nonempty_brickLayer_zero :
    let L := LatinSuperCube.cyclic 3 3
    let T := Brick.origin (n := 3) ![2, 2, 1]
    IsMultistochastic (L.indicator ℚ) ∧ T.IsVisible ∧ T.IsReal ∧ T.IsLarge ∧
      (T.brickLayer 1 2 ![1, 0, 0]).Nonempty ∧
      (L.rooks ∩ T.brickLayer 1 2 ![1, 0, 0]).card = 0 ∧
      ∑ x ∈ T.brickLayer 1 2 ![1, 0, 0], L.indicator ℚ x = 0 := by
  intro L T
  have hms : IsMultistochastic (L.indicator ℚ) := L.isMultistochastic_indicator ℚ
  have hvis : T.IsVisible := Brick.isVisible_origin ![2, 2, 1]
  have he0 : T.edge 0 = 2 := by simp [T]
  have he1 : T.edge 1 = 2 := by simp [T]
  have he2 : T.edge 2 = 1 := by simp [T]
  have hreal : T.IsReal := Brick.isReal_iff.mpr fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => change 1 ≤ T.edge 0 ∧ T.edge 0 < 3; omega
    | 1 => change 1 ≤ T.edge 1 ∧ T.edge 1 < 3; omega
    | 2 => change 1 ≤ T.edge 2 ∧ T.edge 2 < 3; omega
    | _ + 3 => omega
  have hlarge : T.IsLarge := (T.isLarge_iff_exists_lt_add_edge hreal.isNonDegenerate).mpr
    ⟨0, 1, by decide, by omega⟩
  have hne : (T.brickLayer 1 2 ![1, 0, 0]).Nonempty := by
    refine ⟨![1, 0, 0], Brick.mem_brickLayer_iff.mpr ⟨mem_chessLayer_iff.mpr fun _ _ _ ↦ rfl,
      Brick.mem_cells_iff.mpr fun ⟨k, hk⟩ ↦ ?_⟩⟩
    match k with | 0 => simp [T] | 1 => simp [T] | 2 => simp [T] | _ + 3 => omega
  have hcard : (L.rooks ∩ T.brickLayer 1 2 ![1, 0, 0]).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxR, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxL, hxT⟩ := Brick.mem_brickLayer_iff.mp hxB
    have hx0 : x 0 = 1 := mem_chessLayer_iff.mp hxL 0 (by decide) (by decide)
    have hx1 : (x 1).val < 2 := by simpa [T] using Brick.mem_cells_iff.mp hxT 1
    have hx2 : (x 2).val < 1 := by simpa [T] using Brick.mem_cells_iff.mp hxT 2
    have hsum : ∑ i : Fin 3, ((x i : ℕ) : ZMod 3) = 0 :=
      LatinSuperCube.mem_rooks_cyclic_iff.mp hxR
    rw [Fin.sum_univ_three, hx0] at hsum
    have hx2_val : (x 2 : ℕ) = 0 := by omega
    have hmod : (1 : ZMod 3) + ((x 1 : ℕ) : ZMod 3) + 0 = 0 := by simpa [hx2_val] using hsum
    have hx1_cases : (x 1 : ℕ) = 0 ∨ (x 1 : ℕ) = 1 := by omega
    rcases hx1_cases with h1 | h1
    · rw [h1, Nat.cast_zero, add_zero, add_zero] at hmod; exact absurd hmod (by decide)
    · rw [h1, Nat.cast_one, add_zero] at hmod; exact absurd hmod (by decide)
  have hsum_ind : ∑ x ∈ T.brickLayer 1 2 ![1, 0, 0], L.indicator ℚ x = 0 := by
    rw [L.sum_indicator_eq_card_rooks_inter ℚ, hcard, Nat.cast_zero]
  exact ⟨hms, hvis, hreal, hlarge, hne, hcard, hsum_ind⟩

/-- Direct negation of the naive universal form of Corollary 4.34 for both `d`-dimensional Latin
supercubes and `d`-fold stochastic arrays: even for a visible, real, large brick `T`, a nonempty
brick layer `T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) need not have positive rook count or positive
entry sum. -/
theorem not_forall_brickLayer_pos_of_isLarge :
    (¬ ∀ (d n : ℕ) (L : LatinSuperCube d n) (T : Brick d n),
      T.IsVisible → T.IsReal → T.IsLarge →
      ∀ (i₁ i₂ : Fin d) (base : Fin d → Fin n),
        i₁ ≠ i₂ → (T.brickLayer i₁ i₂ base).Nonempty →
        0 < (L.rooks ∩ T.brickLayer i₁ i₂ base).card) ∧
    (¬ ∀ (d n : ℕ) (M : (Fin d → Fin n) → ℚ) (T : Brick d n),
      IsMultistochastic M → T.IsVisible → T.IsReal → T.IsLarge →
      ∀ (i₁ i₂ : Fin d) (base : Fin d → Fin n),
        i₁ ≠ i₂ → (T.brickLayer i₁ i₂ base).Nonempty →
        0 < ∑ x ∈ T.brickLayer i₁ i₂ base, M x) := by
  obtain ⟨hms, hvis, hreal, hlarge, hne, hcard, hsum⟩ :=
    counterexample_large_brick_exists_nonempty_brickLayer_zero
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpos := h 3 3 (LatinSuperCube.cyclic 3 3) (Brick.origin (n := 3) ![2, 2, 1])
      hvis hreal hlarge 1 2 ![1, 0, 0] (by decide) hne
    omega
  · have hpos := h 3 3 ((LatinSuperCube.cyclic 3 3).indicator ℚ)
      (Brick.origin (n := 3) ![2, 2, 1]) hms hvis hreal hlarge 1 2 ![1, 0, 0] (by decide) hne
    linarith

private def sliceLayerEmbed {d n : ℕ} (i₁ i₂ : Fin d) (base : Fin d → Fin n)
    (a : Fin 2 → Fin n) : Fin d → Fin n :=
  Function.update (Function.update base i₁ (a 0)) i₂ (a 1)

private lemma isLineSumOne_sliceLayerEmbed {d n : ℕ} {R : Type*} [AddCommMonoid R] [One R]
    {M : (Fin d → Fin n) → R} (hM : IsLineSumOne M) {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    (base : Fin d → Fin n) :
    IsLineSumOne (fun a : Fin 2 → Fin n ↦ M (sliceLayerEmbed i₁ i₂ base a)) := by
  intro ⟨k, hk⟩ b
  match k with
  | 0 =>
    change ∑ a ∈ chessFile (0 : Fin 2) b, M (sliceLayerEmbed i₁ i₂ base a) = 1
    rw [sum_chessFile_eq_sum_update, ← hM i₁ (Function.update base i₂ (b 1)),
      sum_chessFile_eq_sum_update]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg M (funext fun j ↦ ?_)
    by_cases h2 : j = i₂
    · subst h2; simp [sliceLayerEmbed, hi.symm]
    · by_cases h1 : j = i₁
      · subst h1; simp [sliceLayerEmbed, hi]
      · simp [sliceLayerEmbed, h1, h2]
  | 1 =>
    change ∑ a ∈ chessFile (1 : Fin 2) b, M (sliceLayerEmbed i₁ i₂ base a) = 1
    rw [sum_chessFile_eq_sum_update, ← hM i₂ (Function.update base i₁ (b 0)),
      sum_chessFile_eq_sum_update]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg M (funext fun j ↦ ?_)
    by_cases h2 : j = i₂
    · subst h2; simp [sliceLayerEmbed]
    · by_cases h1 : j = i₁
      · subst h1; simp [sliceLayerEmbed, hi]
      · simp [sliceLayerEmbed, h1, h2]
  | _ + 2 => omega

private lemma sum_brickLayer_eq_sum_slice {d n : ℕ} {R : Type*} [AddCommMonoid R]
    (M : (Fin d → Fin n) → R) {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    ∑ x ∈ T.brickLayer i₁ i₂ base, M x =
      ∑ a ∈ (⟨![T.sides i₁, T.sides i₂]⟩ : Brick 2 n).cells, M (sliceLayerEmbed i₁ i₂ base a) := by
  have hbase := ((T.brickLayer_nonempty_iff hi).mp hne).2.2
  symm
  refine Finset.sum_bij (fun a _ ↦ sliceLayerEmbed i₁ i₂ base a)
    (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · refine Brick.mem_brickLayer_iff.mpr ⟨mem_chessLayer_iff.mpr fun j hj₁ hj₂ ↦ by
      simp [sliceLayerEmbed, hj₁, hj₂], Brick.mem_cells_iff.mpr fun j ↦ ?_⟩
    by_cases hj₂ : j = i₂
    · subst hj₂; simpa [sliceLayerEmbed] using Brick.mem_cells_iff.mp ha 1
    · by_cases hj₁ : j = i₁
      · subst hj₁; simpa [sliceLayerEmbed, hi] using Brick.mem_cells_iff.mp ha 0
      · simpa [sliceLayerEmbed, hj₁, hj₂] using hbase j hj₁ hj₂
  · have h0 : a₁ 0 = a₂ 0 := by simpa [sliceLayerEmbed, hi] using congrFun h i₁
    have h1 : a₁ 1 = a₂ 1 := by simpa [sliceLayerEmbed] using congrFun h i₂
    exact finTwo_ext h0 h1
  · obtain ⟨hxL, hxT⟩ := Brick.mem_brickLayer_iff.mp hx
    refine ⟨![x i₁, x i₂], Brick.mem_cells_iff.mpr fun ⟨k, hk⟩ ↦ by
      match k with
      | 0 => exact Brick.mem_cells_iff.mp hxT i₁
      | 1 => exact Brick.mem_cells_iff.mp hxT i₂
      | _ + 2 => omega, funext fun j ↦ ?_⟩
    by_cases hj₂ : j = i₂
    · subst hj₂; simp [sliceLayerEmbed]
    · by_cases hj₁ : j = i₁
      · subst hj₁; simp [sliceLayerEmbed, hi]
      · simp [sliceLayerEmbed, hj₁, hj₂, mem_chessLayer_iff.mp hxL j hj₁ hj₂]

/-- In any multistochastic array `M` over a strictly ordered commutative ring `R`, every nonempty
brick layer `T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) with `n < T.edge i₁ + T.edge i₂` has entry sum
at least `((T.edge i₁ + T.edge i₂ - n : ℕ) : R)`. -/
theorem le_sum_brickLayer_of_isMultistochastic {d n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : (Fin d → Fin n) → R} (hM : IsMultistochastic M)
    {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) {base : Fin d → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) (hlarge : n < T.edge i₁ + T.edge i₂) :
    ((T.edge i₁ + T.edge i₂ - n : ℕ) : R) ≤ ∑ x ∈ T.brickLayer i₁ i₂ base, M x := by
  let M' : (Fin 2 → Fin n) → R := fun a ↦ M (sliceLayerEmbed i₁ i₂ base a)
  let T' : Brick 2 n := ⟨![T.sides i₁, T.sides i₂]⟩
  have hline : IsLineSumOne M' := isLineSumOne_sliceLayerEmbed hM.isLineSumOne hi base
  have hdiff := sum_cells_sub_remoteMate_two_of_isLineSumOne hline T'
  have hrem_nn : 0 ≤ ∑ a ∈ T'.remoteMate.cells, M' a :=
    Finset.sum_nonneg fun a _ ↦ hM.nonneg (sliceLayerEmbed i₁ i₂ base a)
  have hryser : (T'.ryserNumber : R) = ((T.edge i₁ + T.edge i₂ - n : ℕ) : R) := by
    have he0 : T'.edge 0 = T.edge i₁ := rfl
    have he1 : T'.edge 1 = T.edge i₂ := rfl
    have hle : n ≤ T.edge i₁ + T.edge i₂ := Nat.le_of_lt hlarge
    rw [Brick.ryserNumber_def, he0, he1, ← Int.natCast_add, ← Int.ofNat_sub hle, Int.cast_natCast]
  rw [sum_brickLayer_eq_sum_slice M hi hne, ← hryser]
  linarith

/-- In any multistochastic array `M` over a strictly ordered commutative ring `R`, every nonempty
brick layer `T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) with `n < T.edge i₁ + T.edge i₂` has strictly
positive entry sum. -/
theorem sum_brickLayer_pos_of_isMultistochastic {d n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : (Fin d → Fin n) → R} (hM : IsMultistochastic M)
    {T : Brick d n} {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) {base : Fin d → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) (hlarge : n < T.edge i₁ + T.edge i₂) :
    0 < ∑ x ∈ T.brickLayer i₁ i₂ base, M x := by
  have hpos : (0 : R) < ((T.edge i₁ + T.edge i₂ - n : ℕ) : R) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlarge)
  exact hpos.trans_le (le_sum_brickLayer_of_isMultistochastic hM hi hne hlarge)

/-- Every large brick `T` has at least one nonempty brick layer with strictly positive entry sum in
any multistochastic array `M` over a strictly ordered commutative ring `R`. -/
theorem exists_brickLayer_sum_pos_of_isLarge {d n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : (Fin d → Fin n) → R} (hM : IsMultistochastic M)
    {T : Brick d n} (hT : T.IsLarge) :
    ∃ (i₁ i₂ : Fin d) (base : Fin d → Fin n),
      i₁ ≠ i₂ ∧ (T.brickLayer i₁ i₂ base).Nonempty ∧ 0 < ∑ x ∈ T.brickLayer i₁ i₂ base, M x := by
  obtain ⟨i₁, i₂, hi, ⟨base, hne⟩, hlarge⟩ := hT
  exact ⟨i₁, i₂, base, hi, hne, sum_brickLayer_pos_of_isMultistochastic hM hi hne hlarge⟩

/-- In dimension `2`, every nonempty layer of a large brick `T` has strictly positive entry sum in
any multistochastic array `M` over a strictly ordered commutative ring `R`. -/
theorem sum_brickLayer_pos_two_of_isLarge {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {M : (Fin 2 → Fin n) → R} (hM : IsMultistochastic M)
    {T : Brick 2 n} (hT : T.IsLarge) {i₁ i₂ : Fin 2} (hi : i₁ ≠ i₂) {base : Fin 2 → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    0 < ∑ x ∈ T.brickLayer i₁ i₂ base, M x :=
  sum_brickLayer_pos_of_isMultistochastic hM hi hne (hT.isUniformlyLarge_two i₁ i₂ hi)

/-- For a uniformly large brick `T`, every nonempty brick layer `T.brickLayer i₁ i₂ base`
(`i₁ ≠ i₂`) has nonzero entry sum in any multistochastic array `M` over a strictly ordered
commutative ring `R`. -/
theorem sum_brickLayer_ne_zero_of_isUniformlyLarge {d n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {M : (Fin d → Fin n) → R} (hM : IsMultistochastic M)
    {T : Brick d n} (hT : T.IsUniformlyLarge) {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    ∑ x ∈ T.brickLayer i₁ i₂ base, M x ≠ 0 :=
  (sum_brickLayer_pos_of_isMultistochastic hM hi hne (hT i₁ i₂ hi)).ne'

end LargeBrickBounds

namespace LatinSuperCube

section LargeBrickRooks
variable {d n : ℕ}

/-- In any Latin supercube `L : LatinSuperCube d n`, every nonempty brick layer
`T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) with `n < T.edge i₁ + T.edge i₂` contains at least
`T.edge i₁ + T.edge i₂ - n` rooks. -/
theorem sub_le_card_rooks_inter_brickLayer (L : LatinSuperCube d n) {T : Brick d n}
    {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) {base : Fin d → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) (hlarge : n < T.edge i₁ + T.edge i₂) :
    T.edge i₁ + T.edge i₂ - n ≤ (L.rooks ∩ T.brickLayer i₁ i₂ base).card := by
  have h := le_sum_brickLayer_of_isMultistochastic (L.isMultistochastic_indicator ℤ) hi hne hlarge
  rw [L.sum_indicator_eq_card_rooks_inter ℤ] at h
  exact Nat.cast_le.mp h

/-- In any Latin supercube `L : LatinSuperCube d n`, every nonempty brick layer
`T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) with `n < T.edge i₁ + T.edge i₂` contains at least `1`
rook. -/
theorem one_le_card_rooks_inter_brickLayer (L : LatinSuperCube d n) {T : Brick d n}
    {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂) {base : Fin d → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) (hlarge : n < T.edge i₁ + T.edge i₂) :
    1 ≤ (L.rooks ∩ T.brickLayer i₁ i₂ base).card :=
  (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlarge)).trans
    (L.sub_le_card_rooks_inter_brickLayer hi hne hlarge)

/-- Every large brick `T` in `L : LatinSuperCube d n` has at least one nonempty brick layer
containing at least `1` rook. -/
theorem exists_brickLayer_one_le_card_rooks_of_isLarge (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.IsLarge) :
    ∃ (i₁ i₂ : Fin d) (base : Fin d → Fin n),
      i₁ ≠ i₂ ∧ (T.brickLayer i₁ i₂ base).Nonempty ∧
        1 ≤ (L.rooks ∩ T.brickLayer i₁ i₂ base).card := by
  obtain ⟨i₁, i₂, hi, ⟨base, hne⟩, hlarge⟩ := hT
  exact ⟨i₁, i₂, base, hi, hne, L.one_le_card_rooks_inter_brickLayer hi hne hlarge⟩

/-- In a `2`-dimensional Latin supercube `L`, every nonempty layer of a large brick `T` contains at
least `1` rook. -/
theorem one_le_card_rooks_inter_brickLayer_two_of_isLarge (L : LatinSuperCube 2 n) {T : Brick 2 n}
    (hT : T.IsLarge) {i₁ i₂ : Fin 2} (hi : i₁ ≠ i₂) {base : Fin 2 → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    1 ≤ (L.rooks ∩ T.brickLayer i₁ i₂ base).card :=
  L.one_le_card_rooks_inter_brickLayer hi hne (hT.isUniformlyLarge_two i₁ i₂ hi)

/-- For a uniformly large brick `T` in `L : LatinSuperCube d n`, every nonempty brick layer
`T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) has nonzero rook count. -/
theorem card_rooks_inter_brickLayer_ne_zero_of_isUniformlyLarge (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.IsUniformlyLarge) {i₁ i₂ : Fin d} (hi : i₁ ≠ i₂)
    {base : Fin d → Fin n} (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    (L.rooks ∩ T.brickLayer i₁ i₂ base).card ≠ 0 :=
  Nat.ne_of_gt (L.one_le_card_rooks_inter_brickLayer hi hne (hT i₁ i₂ hi))

/-- In a `3`-dimensional Latin supercube `L`, if `T : Brick 3 n` satisfies
`n < T.edge 0 + T.edge 1`, `n < T.edge 1 + T.edge 2`, and `n < T.edge 0 + T.edge 2`, then every
nonempty layer `T.brickLayer i₁ i₂ base` (`i₁ ≠ i₂`) of `T` contains at least `1` rook. -/
theorem one_le_card_rooks_inter_brickLayer_three (L : LatinSuperCube 3 n) {T : Brick 3 n}
    (h01 : n < T.edge 0 + T.edge 1) (h12 : n < T.edge 1 + T.edge 2)
    (h02 : n < T.edge 0 + T.edge 2) {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂) {base : Fin 3 → Fin n}
    (hne : (T.brickLayer i₁ i₂ base).Nonempty) :
    1 ≤ (L.rooks ∩ T.brickLayer i₁ i₂ base).card :=
  L.one_le_card_rooks_inter_brickLayer hi hne
    ((Brick.isUniformlyLarge_three_iff.mpr ⟨h01, h12, h02⟩) i₁ i₂ hi)

/-- Intended-domain witness for uniform largeness: in `LatinSuperCube.cyclic 3 3`,
`Brick.origin (n := 3) ![2, 2, 2]` is visible, real, and uniformly large, with every nonempty
layer containing at least `1` rook. -/
theorem exists_visible_real_isUniformlyLarge_three :
    let L := LatinSuperCube.cyclic 3 3
    let T := Brick.origin (n := 3) ![2, 2, 2]
    T.IsVisible ∧ T.IsReal ∧ T.IsUniformlyLarge ∧
      (∀ (i₁ i₂ : Fin 3) (base : Fin 3 → Fin 3),
        i₁ ≠ i₂ → (T.brickLayer i₁ i₂ base).Nonempty →
        1 ≤ (L.rooks ∩ T.brickLayer i₁ i₂ base).card) := by
  intro L T
  have he0 : T.edge 0 = 2 := by simp [T]
  have he1 : T.edge 1 = 2 := by simp [T]
  have he2 : T.edge 2 = 2 := by simp [T]
  have hreal : T.IsReal := Brick.isReal_iff.mpr fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => change 1 ≤ T.edge 0 ∧ T.edge 0 < 3; omega
    | 1 => change 1 ≤ T.edge 1 ∧ T.edge 1 < 3; omega
    | 2 => change 1 ≤ T.edge 2 ∧ T.edge 2 < 3; omega
    | _ + 3 => omega
  have hunif : T.IsUniformlyLarge :=
    Brick.isUniformlyLarge_three_iff.mpr ⟨by omega, by omega, by omega⟩
  exact ⟨Brick.isVisible_origin _, hreal, hunif, fun i₁ i₂ base hi hne ↦
    L.one_le_card_rooks_inter_brickLayer hi hne (hunif i₁ i₂ hi)⟩

end LargeBrickRooks

end LatinSuperCube

end Papers.arxiv_2208_04113

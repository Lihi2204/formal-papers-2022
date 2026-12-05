module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, Vinayak Gupta, "Moore-Penrose
   inverse of distance Laplacians of trees are Z matrices", arXiv:2207.12402,
   https://arxiv.org/abs/2207.12402. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Explicit Counterexamples and Illustrative Tree Benchmarks

This module formalizes the three explicit matrix and graph benchmarks in R. Balaji and Vinayak
Gupta, *Moore-Penrose inverse of distance Laplacians of trees are Z matrices* (`arXiv:2207.12402`),
under standard Lean axioms:

1. **Path $P_4$ classical Laplacian counterexample**: The path graph `pathFour` on four vertices
   (`Fin 4`) is a tree (`isTree_pathFour`), its classical Laplacian `pathFour.lapMatrix ℝ` equals
   the explicit $4 \times 4$ matrix `pathFourLapExplicit`, and its Moore–Penrose pseudoinverse
   `(pathFour.lapMatrix ℝ).pinv` equals `pathFourLapPinvExplicit`. Because entry $(0, 1)$ equals
   $1 / 8 > 0$, `(pathFour.lapMatrix ℝ).pinv` is not a Z-matrix, distinguishing classical tree
   Laplacians from tree distance Laplacians.
2. **$5 \times 5$ Euclidean distance matrix counterexample**: The matrix
   `edmFive i j = ((i : ℝ) - (j : ℝ)) ^ 2` on `Fin 5` is a genuine squared Euclidean distance
   matrix realized by collinear points `edmFivePoints : Fin 5 → EuclideanSpace ℝ (Fin 1)` and is
   conditionally negative semidefinite on zero-sum vectors. Its distance Laplacian
   `edmFiveDistLap = edmFiveDelta - edmFive` has Moore–Penrose pseudoinverse
   `edmFiveDistLapPinvExplicit`, whose $(0, 4)$ entry equals $1 / 810 > 0$, showing that the
   Z-matrix property fails for general Euclidean distance matrices.
3. **Illustrative 16-vertex tree $T_{16}$**: The 16-vertex graph `tree16 : SimpleGraph (Fin 16)`
   (indexing source vertex $k \in \{1, \dots, 16\}$ as `k - 1 : Fin 16`) is connected with 15
   edges, hence a tree (`isTree_tree16`). Explicit unique paths from the root vertex `0` ("1") and
   target vertex `1` ("2"), vertex degrees, exact graph distances, and the induced partition sets
   $V_1', V_2, V_3, V_1, V_A, V_B, U_1, U_2, Q_{11}, Q_{12}, W_1, W_2$ are computed and verified
   against the unique tree paths and distances of `tree16`.

## Main declarations

- `Papers.arxiv_2207_12402.pathFour`, `Papers.arxiv_2207_12402.isTree_pathFour`,
  `Papers.arxiv_2207_12402.pathFourLapExplicit`,
  `Papers.arxiv_2207_12402.pathFourLapPinvExplicit`,
  `Papers.arxiv_2207_12402.lapMatrix_pathFour_eq`,
  `Papers.arxiv_2207_12402.pinv_lapMatrix_pathFour_eq`,
  `Papers.arxiv_2207_12402.pinv_lapMatrix_pathFour_zero_one_pos`,
  `Papers.arxiv_2207_12402.not_isZMatrix_pinv_lapMatrix_pathFour`
- `Papers.arxiv_2207_12402.edmFive`, `Papers.arxiv_2207_12402.edmFivePoints`,
  `Papers.arxiv_2207_12402.edmFive_eq_dist_sq`,
  `Papers.arxiv_2207_12402.edmFive_dotProduct_mulVec_nonpos_of_sum_eq_zero`,
  `Papers.arxiv_2207_12402.edmFiveEta`, `Papers.arxiv_2207_12402.edmFiveDelta`,
  `Papers.arxiv_2207_12402.edmFiveDistLap`,
  `Papers.arxiv_2207_12402.edmFiveDistLapPinvExplicit`,
  `Papers.arxiv_2207_12402.pinv_edmFiveDistLap_eq`,
  `Papers.arxiv_2207_12402.pinv_edmFiveDistLap_zero_four_pos`,
  `Papers.arxiv_2207_12402.not_isZMatrix_pinv_edmFiveDistLap`
- `Papers.arxiv_2207_12402.tree16`, `Papers.arxiv_2207_12402.connected_tree16`,
  `Papers.arxiv_2207_12402.card_edgeFinset_tree16`, `Papers.arxiv_2207_12402.isTree_tree16`,
  `Papers.arxiv_2207_12402.degree_tree16_zero`, `Papers.arxiv_2207_12402.tree16PathZeroOne`,
  `Papers.arxiv_2207_12402.isPath_tree16PathZeroOne`,
  `Papers.arxiv_2207_12402.support_tree16PathZeroOne`,
  `Papers.arxiv_2207_12402.tree16RootPath`, `Papers.arxiv_2207_12402.isPath_tree16RootPath`,
  `Papers.arxiv_2207_12402.dist_tree16_zero`, `Papers.arxiv_2207_12402.tree16V1Prime`,
  `Papers.arxiv_2207_12402.tree16V2`, `Papers.arxiv_2207_12402.tree16V3`,
  `Papers.arxiv_2207_12402.tree16V1`, `Papers.arxiv_2207_12402.tree16VA`,
  `Papers.arxiv_2207_12402.tree16VB`, `Papers.arxiv_2207_12402.tree16U1`,
  `Papers.arxiv_2207_12402.tree16U2`, `Papers.arxiv_2207_12402.tree16Q11`,
  `Papers.arxiv_2207_12402.tree16Q12`, `Papers.arxiv_2207_12402.tree16W1`,
  `Papers.arxiv_2207_12402.tree16W2`

## Source correspondence

- `arXiv:2207.12402`, Section 1 (path $P_4$ classical Laplacian counterexample):
  `pathFour`, `isTree_pathFour`, `pathFourLapExplicit`, `pathFourLapPinvExplicit`,
  `lapMatrix_pathFour_eq`, `pinv_lapMatrix_pathFour_eq`, `pinv_lapMatrix_pathFour_zero_one_pos`,
  `not_isZMatrix_pinv_lapMatrix_pathFour`.
- `arXiv:2207.12402`, Section 3.3 and Sections 3.5–3.8 ($T_{16}$ illustration):
  `tree16`, `connected_tree16`, `card_edgeFinset_tree16`, `isTree_tree16`, `degree_tree16_zero`,
  `neighborFinset_tree16_zero`, `tree16PathZeroOne`, `isPath_tree16PathZeroOne`,
  `support_tree16PathZeroOne`, `tree16RootPath`, `isPath_tree16RootPath`, `dist_tree16_zero`,
  `tree16V1Prime`, `tree16V2`, `tree16V3`, `tree16V1`, `tree16VA`, `tree16VB`, `tree16U1`,
  `tree16U2`, `tree16Q11`, `tree16Q12`, `tree16W1`, `tree16W2`, `mem_tree16VA_iff`,
  `mem_tree16VB_iff`, `mem_tree16U1_iff`, `mem_tree16U2_iff`.
- `arXiv:2207.12402`, Section 4 ($5 \times 5$ Euclidean distance matrix counterexample):
  `edmFive`, `edmFivePoints`, `edmFive_eq_dist_sq`,
  `edmFive_dotProduct_mulVec_nonpos_of_sum_eq_zero`, `edmFiveEta`, `edmFiveDelta`,
  `edmFiveDistLap`, `edmFiveDistLapPinvExplicit`, `pinv_edmFiveDistLap_eq`,
  `pinv_edmFiveDistLap_zero_four_pos`, `not_isZMatrix_pinv_edmFiveDistLap`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2207_12402

/-! ### Path $P_4$ classical Laplacian counterexample -/

/-- The path graph $P_4$ on `Fin 4` with edges `0 ~ 1`, `1 ~ 2`, and `2 ~ 3`. -/
def pathFour : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by cases h <;> omega⟩

/-- Decidability of adjacency in `pathFour`. -/
instance instDecidableRelPathFourAdj : DecidableRel pathFour.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

@[simp, grind =]
theorem pathFour_adj_iff (i j : Fin 4) :
    pathFour.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

private def pathFourRootWalk : (v : Fin 4) → pathFour.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons (v := 1) (Or.inl rfl) .nil
  | ⟨2, _⟩ => .cons (v := 1) (Or.inl rfl) (.cons (v := 2) (Or.inl rfl) .nil)
  | ⟨3, _⟩ =>
      .cons (v := 1) (Or.inl rfl)
        (.cons (v := 2) (Or.inl rfl) (.cons (v := 3) (Or.inl rfl) .nil))

/-- `pathFour` is connected. -/
theorem connected_pathFour : pathFour.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    ⟨(pathFourRootWalk u).reverse.append (pathFourRootWalk v)⟩

/-- `pathFour` has exactly `3` edges. -/
theorem card_edgeFinset_pathFour : pathFour.edgeFinset.card = 3 := by
  decide

/-- The path graph `pathFour` on four vertices is a tree. -/
theorem isTree_pathFour : pathFour.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_pathFour, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, card_edgeFinset_pathFour,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Explicit $4 \times 4$ classical Laplacian matrix of the path graph $P_4$. -/
def pathFourLapExplicit : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0 | 0, _ => 0
    | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1 | 1, _ => 0
    | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 2 | 2, _ => -1
    | _, 0 => 0 | _, 1 => 0 | _, 2 => -1 | _, _ => 1

/-- Explicit $4 \times 4$ Moore–Penrose pseudoinverse of the classical Laplacian of $P_4$. -/
noncomputable def pathFourLapPinvExplicit : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 7 / 8 | 0, 1 => 1 / 8 | 0, 2 => -3 / 8 | 0, _ => -5 / 8
    | 1, 0 => 1 / 8 | 1, 1 => 3 / 8 | 1, 2 => -1 / 8 | 1, _ => -3 / 8
    | 2, 0 => -3 / 8 | 2, 1 => -1 / 8 | 2, 2 => 3 / 8 | 2, _ => 1 / 8
    | _, 0 => -5 / 8 | _, 1 => -3 / 8 | _, 2 => 1 / 8 | _, _ => 7 / 8

private lemma degree_pathFour_zero : pathFour.degree 0 = 1 := by decide
private lemma degree_pathFour_one : pathFour.degree 1 = 2 := by decide
private lemma degree_pathFour_two : pathFour.degree 2 = 2 := by decide
private lemma degree_pathFour_three : pathFour.degree 3 = 1 := by decide

/-- The classical Laplacian `pathFour.lapMatrix ℝ` coincides with `pathFourLapExplicit`. -/
theorem lapMatrix_pathFour_eq : pathFour.lapMatrix ℝ = pathFourLapExplicit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      pathFourLapExplicit, pathFour_adj_iff, degree_pathFour_zero, degree_pathFour_one,
      degree_pathFour_two, degree_pathFour_three]

private def pathFourLapInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 0 | 0, _ => 0
    | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1 | 1, _ => 0
    | 2, 0 => 0 | 2, 1 => -1 | 2, 2 => 2 | 2, _ => -1
    | _, 0 => 0 | _, 1 => 0 | _, 2 => -1 | _, _ => 1

private def pathFourLapPinvScaledInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 7 | 0, 1 => 1 | 0, 2 => -3 | 0, _ => -5
    | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => -1 | 1, _ => -3
    | 2, 0 => -3 | 2, 1 => -1 | 2, 2 => 3 | 2, _ => 1
    | _, 0 => -5 | _, 1 => -3 | _, 2 => 1 | _, _ => 7

private def pathFourCenterProjScaledInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if i = j then 6 else -2

private lemma pathFourLapInt_mul_pinv :
    pathFourLapInt * pathFourLapPinvScaledInt = pathFourCenterProjScaledInt := by decide

private lemma pathFourLapPinvInt_mul_lap :
    pathFourLapPinvScaledInt * pathFourLapInt = pathFourCenterProjScaledInt := by decide

private lemma pathFourCenterProjInt_mul_lap :
    pathFourCenterProjScaledInt * pathFourLapInt = 8 • pathFourLapInt := by decide

private lemma pathFourCenterProjInt_mul_pinv :
    pathFourCenterProjScaledInt * pathFourLapPinvScaledInt = 8 • pathFourLapPinvScaledInt := by
  decide

private lemma pathFourLapExplicit_eq_map :
    pathFourLapExplicit = pathFourLapInt.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pathFourLapExplicit, pathFourLapInt]

private lemma pathFourLapPinvExplicit_eq_smul_map :
    pathFourLapPinvExplicit =
      (1 / 8 : ℝ) • pathFourLapPinvScaledInt.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pathFourLapPinvExplicit, pathFourLapPinvScaledInt] <;>
    ring

private lemma map_int_mul {n : Type*} [Fintype n] (A B : Matrix n n ℤ) :
    A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) =
      (A * B).map (Int.castRingHom ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_nat_smul {n : Type*} (c : ℕ) (A : Matrix n n ℤ) :
    (c • A).map (Int.castRingHom ℝ) = (c : ℝ) • A.map (Int.castRingHom ℝ) := by
  ext i j
  simp

/-- `pathFourLapPinvExplicit` satisfies the four Moore–Penrose equations for
`pathFourLapExplicit`. -/
theorem isMoorePenroseInverse_pathFourLapExplicit :
    Matrix.IsMoorePenroseInverse pathFourLapExplicit pathFourLapPinvExplicit := by
  have hLP : pathFourLapExplicit * pathFourLapPinvExplicit =
      (1 / 8 : ℝ) • pathFourCenterProjScaledInt.map (Int.castRingHom ℝ) := by
    rw [pathFourLapExplicit_eq_map, pathFourLapPinvExplicit_eq_smul_map, Matrix.mul_smul,
      map_int_mul, pathFourLapInt_mul_pinv]
  have hPL : pathFourLapPinvExplicit * pathFourLapExplicit =
      (1 / 8 : ℝ) • pathFourCenterProjScaledInt.map (Int.castRingHom ℝ) := by
    rw [pathFourLapExplicit_eq_map, pathFourLapPinvExplicit_eq_smul_map, Matrix.smul_mul,
      map_int_mul, pathFourLapPinvInt_mul_lap]
  have hHerm : ((1 / 8 : ℝ) • pathFourCenterProjScaledInt.map (Int.castRingHom ℝ)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [pathFourCenterProjScaledInt]
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, hLP ▸ hHerm, hPL ▸ hHerm⟩
  · rw [hLP, pathFourLapExplicit_eq_map, Matrix.smul_mul, map_int_mul,
      pathFourCenterProjInt_mul_lap, map_nat_smul, smul_smul]
    norm_num
  · rw [hPL, pathFourLapPinvExplicit_eq_smul_map, Matrix.mul_smul, Matrix.smul_mul,
      map_int_mul, pathFourCenterProjInt_mul_pinv, map_nat_smul, smul_smul, smul_smul]
    norm_num

/-- The Moore–Penrose pseudoinverse of `pathFour.lapMatrix ℝ` equals `pathFourLapPinvExplicit`. -/
theorem pinv_lapMatrix_pathFour_eq :
    (pathFour.lapMatrix ℝ).pinv = pathFourLapPinvExplicit := by
  rw [lapMatrix_pathFour_eq, Matrix.pinv_eq_iff_isMoorePenroseInverse]
  exact isMoorePenroseInverse_pathFourLapExplicit

/-- The $(0, 1)$ off-diagonal entry of `(pathFour.lapMatrix ℝ).pinv` equals $1 / 8$. -/
theorem pinv_lapMatrix_pathFour_zero_one :
    (pathFour.lapMatrix ℝ).pinv 0 1 = 1 / 8 := by
  rw [pinv_lapMatrix_pathFour_eq]
  rfl

/-- The $(0, 1)$ off-diagonal entry of `(pathFour.lapMatrix ℝ).pinv` is strictly positive. -/
theorem pinv_lapMatrix_pathFour_zero_one_pos :
    0 < (pathFour.lapMatrix ℝ).pinv 0 1 := by
  rw [pinv_lapMatrix_pathFour_zero_one]
  norm_num

/-- The Moore–Penrose pseudoinverse of the classical Laplacian of $P_4$ is not a Z-matrix. -/
theorem not_isZMatrix_pinv_lapMatrix_pathFour :
    ¬ (pathFour.lapMatrix ℝ).pinv.IsZMatrix := by
  intro hZ
  have hle : (pathFour.lapMatrix ℝ).pinv 0 1 ≤ 0 := hZ.offDiag_nonpos (by decide)
  linarith [pinv_lapMatrix_pathFour_zero_one_pos]

/-! ### $5 \times 5$ Euclidean distance matrix counterexample -/

/-- The $5 \times 5$ squared Euclidean distance matrix with $(i, j)$ entry $(i - j)^2$. -/
def edmFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ ((i.val : ℝ) - (j.val : ℝ)) ^ 2

@[simp, grind =]
theorem edmFive_apply (i j : Fin 5) :
    edmFive i j = ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := rfl

/-- Collinear point configuration in `EuclideanSpace ℝ (Fin 1)` realizing `edmFive`. -/
noncomputable def edmFivePoints (i : Fin 5) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (i.val : ℝ))

/-- Every entry of `edmFive` is the squared Euclidean distance between the corresponding points of
`edmFivePoints` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem edmFive_eq_dist_sq (i j : Fin 5) :
    edmFive i j = dist (edmFivePoints i) (edmFivePoints j) ^ 2 := by
  rw [edmFive_apply, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rfl

/-- `edmFive` is conditionally negative semidefinite on the hyperplane of zero-sum vectors:
for every `x : Fin 5 → ℝ` with `∑ i, x i = 0`, `x ⬝ᵥ (edmFive *ᵥ x) ≤ 0`. -/
theorem edmFive_dotProduct_mulVec_nonpos_of_sum_eq_zero (x : Fin 5 → ℝ)
    (hx : ∑ i : Fin 5, x i = 0) :
    x ⬝ᵥ (edmFive *ᵥ x) ≤ 0 := by
  have hx5 : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := by
    simpa [Fin.sum_univ_five, add_assoc] using hx
  have hexpand : x ⬝ᵥ (edmFive *ᵥ x) = -2 * (x 1 + 2 * x 2 + 3 * x 3 + 4 * x 4) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, edmFive_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have h3 : ((3 : Fin 5).val : ℝ) = 3 := by norm_num
    have h4 : ((4 : Fin 5).val : ℝ) = 4 := by norm_num
    rw [h3, h4]
    linear_combination 2 * (x 1 + 4 * x 2 + 9 * x 3 + 16 * x 4) * hx5
  rw [hexpand]
  nlinarith [sq_nonneg (x 1 + 2 * x 2 + 3 * x 3 + 4 * x 4)]

/-- Row-sum vector $\eta_i = \sum_j D_{ij}$ of `edmFive`. -/
def edmFiveEta (i : Fin 5) : ℝ :=
  ∑ j : Fin 5, edmFive i j

/-- Diagonal row-sum matrix $\Delta = \mathrm{diag}(\eta_1, \dots, \eta_5)$ of `edmFive`. -/
def edmFiveDelta : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal edmFiveEta

/-- Distance Laplacian $S = \Delta - D$ associated with `edmFive`. -/
def edmFiveDistLap : Matrix (Fin 5) (Fin 5) ℝ :=
  edmFiveDelta - edmFive

/-- Explicit $5 \times 5$ Moore–Penrose pseudoinverse $S^\dagger$ of `edmFiveDistLap`. -/
noncomputable def edmFiveDistLapPinvExplicit : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2 / 81 | 0, 1 => -1 / 81 | 0, 2 => -1 / 90 | 0, 3 => -1 / 405 | 0, _ => 1 / 810
    | 1, 0 => -1 / 81 | 1, 1 => 19 / 405 | 1, 2 => -1 / 45 | 1, 3 => -4 / 405 | 1, _ => -1 / 405
    | 2, 0 => -1 / 90 | 2, 1 => -1 / 45 | 2, 2 => 1 / 15 | 2, 3 => -1 / 45 | 2, _ => -1 / 90
    | 3, 0 => -1 / 405 | 3, 1 => -4 / 405 | 3, 2 => -1 / 45 | 3, 3 => 19 / 405 | 3, _ => -1 / 81
    | _, 0 => 1 / 810 | _, 1 => -1 / 405 | _, 2 => -1 / 90 | _, 3 => -1 / 81 | _, _ => 2 / 81

private def edmFiveDistLapInt : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 30 | 0, 1 => -1 | 0, 2 => -4 | 0, 3 => -9 | 0, _ => -16
    | 1, 0 => -1 | 1, 1 => 15 | 1, 2 => -1 | 1, 3 => -4 | 1, _ => -9
    | 2, 0 => -4 | 2, 1 => -1 | 2, 2 => 10 | 2, 3 => -1 | 2, _ => -4
    | 3, 0 => -9 | 3, 1 => -4 | 3, 2 => -1 | 3, 3 => 15 | 3, _ => -1
    | _, 0 => -16 | _, 1 => -9 | _, 2 => -4 | _, 3 => -1 | _, _ => 30

private def edmFiveDistLapPinvScaledInt : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 20 | 0, 1 => -10 | 0, 2 => -9 | 0, 3 => -2 | 0, _ => 1
    | 1, 0 => -10 | 1, 1 => 38 | 1, 2 => -18 | 1, 3 => -8 | 1, _ => -2
    | 2, 0 => -9 | 2, 1 => -18 | 2, 2 => 54 | 2, 3 => -18 | 2, _ => -9
    | 3, 0 => -2 | 3, 1 => -8 | 3, 2 => -18 | 3, 3 => 38 | 3, _ => -10
    | _, 0 => 1 | _, 1 => -2 | _, 2 => -9 | _, 3 => -10 | _, _ => 20

private def edmFiveCenterProjScaledInt : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ if i = j then 648 else -162

private lemma edmFiveDistLapInt_mul_pinv :
    edmFiveDistLapInt * edmFiveDistLapPinvScaledInt = edmFiveCenterProjScaledInt := by decide

private lemma edmFiveDistLapPinvInt_mul_lap :
    edmFiveDistLapPinvScaledInt * edmFiveDistLapInt = edmFiveCenterProjScaledInt := by decide

private lemma edmFiveCenterProjInt_mul_lap :
    edmFiveCenterProjScaledInt * edmFiveDistLapInt = 810 • edmFiveDistLapInt := by decide

private lemma edmFiveCenterProjInt_mul_pinv :
    edmFiveCenterProjScaledInt * edmFiveDistLapPinvScaledInt =
      810 • edmFiveDistLapPinvScaledInt := by decide

private lemma edmFiveDistLap_eq_map :
    edmFiveDistLap = edmFiveDistLapInt.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [edmFiveDistLap, edmFiveDelta, edmFiveEta, Fin.sum_univ_five, edmFive_apply,
      edmFiveDistLapInt] <;>
    norm_num

private lemma edmFiveDistLapPinvExplicit_eq_smul_map :
    edmFiveDistLapPinvExplicit =
      (1 / 810 : ℝ) • edmFiveDistLapPinvScaledInt.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [edmFiveDistLapPinvExplicit, edmFiveDistLapPinvScaledInt] <;>
    norm_num

/-- `edmFiveDistLapPinvExplicit` satisfies all four Moore–Penrose equations for `edmFiveDistLap`. -/
theorem isMoorePenroseInverse_edmFiveDistLap :
    Matrix.IsMoorePenroseInverse edmFiveDistLap edmFiveDistLapPinvExplicit := by
  have hSP : edmFiveDistLap * edmFiveDistLapPinvExplicit =
      (1 / 810 : ℝ) • edmFiveCenterProjScaledInt.map (Int.castRingHom ℝ) := by
    rw [edmFiveDistLap_eq_map, edmFiveDistLapPinvExplicit_eq_smul_map, Matrix.mul_smul,
      map_int_mul, edmFiveDistLapInt_mul_pinv]
  have hPS : edmFiveDistLapPinvExplicit * edmFiveDistLap =
      (1 / 810 : ℝ) • edmFiveCenterProjScaledInt.map (Int.castRingHom ℝ) := by
    rw [edmFiveDistLap_eq_map, edmFiveDistLapPinvExplicit_eq_smul_map, Matrix.smul_mul,
      map_int_mul, edmFiveDistLapPinvInt_mul_lap]
  have hHerm :
      ((1 / 810 : ℝ) • edmFiveCenterProjScaledInt.map (Int.castRingHom ℝ)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [edmFiveCenterProjScaledInt]
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, hSP ▸ hHerm, hPS ▸ hHerm⟩
  · rw [hSP, edmFiveDistLap_eq_map, Matrix.smul_mul, map_int_mul,
      edmFiveCenterProjInt_mul_lap, map_nat_smul, smul_smul]
    norm_num
  · rw [hPS, edmFiveDistLapPinvExplicit_eq_smul_map, Matrix.mul_smul, Matrix.smul_mul,
      map_int_mul, edmFiveCenterProjInt_mul_pinv, map_nat_smul, smul_smul, smul_smul]
    norm_num

/-- The Moore–Penrose pseudoinverse of `edmFiveDistLap` equals `edmFiveDistLapPinvExplicit`. -/
theorem pinv_edmFiveDistLap_eq :
    edmFiveDistLap.pinv = edmFiveDistLapPinvExplicit := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse]
  exact isMoorePenroseInverse_edmFiveDistLap

/-- The $(0, 4)$ entry ($s^\dagger_{15}$ in 1-based indexing) of `edmFiveDistLap.pinv` equals
$1 / 810$. -/
theorem pinv_edmFiveDistLap_zero_four :
    edmFiveDistLap.pinv 0 4 = 1 / 810 := by
  rw [pinv_edmFiveDistLap_eq]
  rfl

/-- The $(0, 4)$ off-diagonal entry of `edmFiveDistLap.pinv` is strictly positive. -/
theorem pinv_edmFiveDistLap_zero_four_pos :
    0 < edmFiveDistLap.pinv 0 4 := by
  rw [pinv_edmFiveDistLap_zero_four]
  norm_num

/-- The Moore–Penrose pseudoinverse of `edmFiveDistLap` is not a Z-matrix. -/
theorem not_isZMatrix_pinv_edmFiveDistLap :
    ¬ edmFiveDistLap.pinv.IsZMatrix := by
  intro hZ
  have hle : edmFiveDistLap.pinv 0 4 ≤ 0 := hZ.offDiag_nonpos (by decide)
  linarith [pinv_edmFiveDistLap_zero_four_pos]

/-! ### Illustrative 16-vertex tree $T_{16}$ (`Fin 16`, 0-indexed `k - 1`) -/

/-- Ordered directed list of the 15 edges of the 16-vertex tree $T_{16}$, with source vertex
$k \in \{1, \dots, 16\}$ represented by `k - 1 : Fin 16`. -/
def tree16EdgePairs : List (Fin 16 × Fin 16) :=
  [(0, 9), (0, 2), (2, 3), (0, 6), (4, 5), (4, 1), (8, 6), (6, 7),
   (3, 1), (10, 2), (11, 10), (12, 2), (13, 3), (1, 14), (15, 14)]

/-- Directed edge predicate for `tree16` encoding the 15 edges in `tree16EdgePairs`. -/
def tree16DirAdj (u v : Fin 16) : Bool :=
  match u.val, v.val with
  | 0, 9 | 0, 2 | 2, 3 | 0, 6 | 4, 5 | 4, 1 | 8, 6 | 6, 7
  | 3, 1 | 10, 2 | 11, 10 | 12, 2 | 13, 3 | 1, 14 | 15, 14 => true
  | _, _ => false

private lemma tree16DirAdj_irrefl (u : Fin 16) : tree16DirAdj u u = false := by
  fin_cases u <;> rfl

/-- The 16-vertex illustrative tree $T_{16}$ on `Fin 16` (`k - 1` for source vertex `k`). -/
def tree16 : SimpleGraph (Fin 16) where
  Adj u v := tree16DirAdj u v = true ∨ tree16DirAdj v u = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rw [tree16DirAdj_irrefl] at h
    cases h <;> contradiction⟩

/-- Decidability of adjacency in `tree16`. -/
instance instDecidableRelTree16Adj : DecidableRel tree16.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (tree16DirAdj u v = true ∨ tree16DirAdj v u = true))

@[simp, grind =]
theorem tree16_adj_iff (u v : Fin 16) :
    tree16.Adj u v ↔ tree16DirAdj u v = true ∨ tree16DirAdj v u = true := Iff.rfl

/-- Explicit canonical walk from root vertex `0` ("1") to any vertex `v : Fin 16` in `tree16`. -/
def tree16RootPath : (v : Fin 16) → tree16.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 3) (Or.inl rfl) (.cons (v := 1) (Or.inl rfl) .nil))
  | ⟨2, _⟩ => .cons (v := 2) (Or.inl rfl) .nil
  | ⟨3, _⟩ => .cons (v := 2) (Or.inl rfl) (.cons (v := 3) (Or.inl rfl) .nil)
  | ⟨4, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 3) (Or.inl rfl)
          (.cons (v := 1) (Or.inl rfl) (.cons (v := 4) (Or.inr rfl) .nil)))
  | ⟨5, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 3) (Or.inl rfl)
          (.cons (v := 1) (Or.inl rfl)
            (.cons (v := 4) (Or.inr rfl) (.cons (v := 5) (Or.inl rfl) .nil))))
  | ⟨6, _⟩ => .cons (v := 6) (Or.inl rfl) .nil
  | ⟨7, _⟩ => .cons (v := 6) (Or.inl rfl) (.cons (v := 7) (Or.inl rfl) .nil)
  | ⟨8, _⟩ => .cons (v := 6) (Or.inl rfl) (.cons (v := 8) (Or.inr rfl) .nil)
  | ⟨9, _⟩ => .cons (v := 9) (Or.inl rfl) .nil
  | ⟨10, _⟩ => .cons (v := 2) (Or.inl rfl) (.cons (v := 10) (Or.inr rfl) .nil)
  | ⟨11, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 10) (Or.inr rfl) (.cons (v := 11) (Or.inr rfl) .nil))
  | ⟨12, _⟩ => .cons (v := 2) (Or.inl rfl) (.cons (v := 12) (Or.inr rfl) .nil)
  | ⟨13, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 3) (Or.inl rfl) (.cons (v := 13) (Or.inr rfl) .nil))
  | ⟨14, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 3) (Or.inl rfl)
          (.cons (v := 1) (Or.inl rfl) (.cons (v := 14) (Or.inl rfl) .nil)))
  | ⟨15, _⟩ =>
      .cons (v := 2) (Or.inl rfl)
        (.cons (v := 3) (Or.inl rfl)
          (.cons (v := 1) (Or.inl rfl)
            (.cons (v := 14) (Or.inl rfl) (.cons (v := 15) (Or.inr rfl) .nil))))
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- `tree16` is connected. -/
theorem connected_tree16 : tree16.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    ⟨(tree16RootPath u).reverse.append (tree16RootPath v)⟩

/-- Explicit `Finset` of the 15 undirected edges of `tree16`. -/
def tree16ExplicitEdges : Finset (Sym2 (Fin 16)) :=
  {s(0, 9), s(0, 2), s(2, 3), s(0, 6), s(4, 5), s(4, 1), s(8, 6), s(6, 7),
   s(3, 1), s(10, 2), s(11, 10), s(12, 2), s(13, 3), s(1, 14), s(15, 14)}

private lemma mem_tree16ExplicitEdges_of_dirAdj {u v : Fin 16} (h : tree16DirAdj u v = true) :
    s(u, v) ∈ tree16ExplicitEdges := by
  fin_cases u <;> fin_cases v <;>
    first
    | contradiction
    | simp [tree16ExplicitEdges]

private lemma adj_tree16_of_mem_tree16ExplicitEdges {e : Sym2 (Fin 16)}
    (he : e ∈ tree16ExplicitEdges) : e ∈ tree16.edgeFinset := by
  simp only [tree16ExplicitEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp [SimpleGraph.mem_edgeFinset, tree16_adj_iff, tree16DirAdj]

/-- The edge finset of `tree16` equals `tree16ExplicitEdges`. -/
theorem edgeFinset_tree16_eq : tree16.edgeFinset = tree16ExplicitEdges := by
  ext e
  refine ⟨fun he ↦ ?_, adj_tree16_of_mem_tree16ExplicitEdges⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, tree16_adj_iff] at he
    rcases he with h | h
    · exact mem_tree16ExplicitEdges_of_dirAdj h
    · rw [Sym2.eq_swap]
      exact mem_tree16ExplicitEdges_of_dirAdj h

/-- `tree16` has exactly `15` edges. -/
theorem card_edgeFinset_tree16 : tree16.edgeFinset.card = 15 := by
  rw [edgeFinset_tree16_eq]
  decide

/-- The 16-vertex graph `tree16` is a tree. -/
theorem isTree_tree16 : tree16.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_tree16, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, card_edgeFinset_tree16,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Degrees, unique paths, distances, and vertex partitions of $T_{16}$ -/

/-- The neighbor finset of vertex `0` ("1") in `tree16` is `{2, 6, 9}` (`{3, 7, 10}` 1-indexed). -/
theorem neighborFinset_tree16_zero :
    tree16.neighborFinset 0 = {2, 6, 9} := by
  ext v
  fin_cases v <;> simp [SimpleGraph.mem_neighborFinset, tree16_adj_iff, tree16DirAdj]

/-- Vertex `0` ("1") has degree `3` in `tree16`. -/
theorem degree_tree16_zero : tree16.degree 0 = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_tree16_zero]
  decide

/-- Every canonical walk `tree16RootPath v` from `0` to `v` is a simple path in `tree16`. -/
theorem isPath_tree16RootPath (v : Fin 16) : (tree16RootPath v).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  fin_cases v <;> decide

/-- By uniqueness of paths in a tree, any path from `0` to `v` in `tree16` equals
`tree16RootPath v`. -/
theorem eq_tree16RootPath_of_isPath {v : Fin 16} {p : tree16.Walk 0 v} (hp : p.IsPath) :
    p = tree16RootPath v :=
  (isTree_tree16.existsUnique_path 0 v).unique hp (isPath_tree16RootPath v)

/-- The distance in `tree16` from `0` ("1") to any vertex `v` equals `(tree16RootPath v).length`. -/
theorem dist_tree16_zero (v : Fin 16) :
    tree16.dist 0 v = (tree16RootPath v).length := by
  obtain ⟨p, hp, hlen⟩ := connected_tree16.exists_path_of_dist 0 v
  rw [← hlen, eq_tree16RootPath_of_isPath hp]

/-- The unique path $\mathbf{P}_{12}$ in `tree16` from vertex `0` ("1") to vertex `1` ("2"). -/
def tree16PathZeroOne : tree16.Walk 0 1 :=
  tree16RootPath 1

/-- `tree16PathZeroOne` is a path in `tree16`. -/
theorem isPath_tree16PathZeroOne : tree16PathZeroOne.IsPath :=
  isPath_tree16RootPath 1

/-- The vertex support of `tree16PathZeroOne` is `[0, 2, 3, 1]` (`[1, 3, 4, 2]` 1-indexed),
identifying $u_1 = 2$ ("3") and $u_2 = 3$ ("4"). -/
theorem support_tree16PathZeroOne :
    tree16PathZeroOne.support = [0, 2, 3, 1] := rfl

/-- The distance between vertex `0` ("1") and vertex `1` ("2") in `tree16` is `3`. -/
theorem dist_tree16_zero_one : tree16.dist 0 1 = 3 := by
  rw [dist_tree16_zero]
  rfl

/-- Explicit canonical walk from vertex `1` ("2") to any vertex `v : Fin 16` in `tree16`. -/
def tree16TargetPath : (v : Fin 16) → tree16.Walk 1 v
  | ⟨0, _⟩ => (tree16RootPath 1).reverse
  | ⟨1, _⟩ => .nil
  | ⟨2, _⟩ =>
      .cons (v := 3) (Or.inr rfl) (.cons (v := 2) (Or.inr rfl) .nil)
  | ⟨3, _⟩ => .cons (v := 3) (Or.inr rfl) .nil
  | ⟨4, _⟩ => .cons (v := 4) (Or.inr rfl) .nil
  | ⟨5, _⟩ => .cons (v := 4) (Or.inr rfl) (.cons (v := 5) (Or.inl rfl) .nil)
  | ⟨6, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl)
          (.cons (v := 0) (Or.inr rfl) (.cons (v := 6) (Or.inl rfl) .nil)))
  | ⟨7, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl)
          (.cons (v := 0) (Or.inr rfl)
            (.cons (v := 6) (Or.inl rfl) (.cons (v := 7) (Or.inl rfl) .nil))))
  | ⟨8, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl)
          (.cons (v := 0) (Or.inr rfl)
            (.cons (v := 6) (Or.inl rfl) (.cons (v := 8) (Or.inr rfl) .nil))))
  | ⟨9, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl)
          (.cons (v := 0) (Or.inr rfl) (.cons (v := 9) (Or.inl rfl) .nil)))
  | ⟨10, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl) (.cons (v := 10) (Or.inr rfl) .nil))
  | ⟨11, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl)
          (.cons (v := 10) (Or.inr rfl) (.cons (v := 11) (Or.inr rfl) .nil)))
  | ⟨12, _⟩ =>
      .cons (v := 3) (Or.inr rfl)
        (.cons (v := 2) (Or.inr rfl) (.cons (v := 12) (Or.inr rfl) .nil))
  | ⟨13, _⟩ => .cons (v := 3) (Or.inr rfl) (.cons (v := 13) (Or.inr rfl) .nil)
  | ⟨14, _⟩ => .cons (v := 14) (Or.inl rfl) .nil
  | ⟨15, _⟩ => .cons (v := 14) (Or.inl rfl) (.cons (v := 15) (Or.inr rfl) .nil)
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Every walk `tree16TargetPath v` from `1` ("2") to `v` is a simple path in `tree16`. -/
theorem isPath_tree16TargetPath (v : Fin 16) : (tree16TargetPath v).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  fin_cases v <;> decide

/-- Any path from `1` ("2") to `v` in `tree16` equals `tree16TargetPath v`. -/
theorem eq_tree16TargetPath_of_isPath {v : Fin 16} {p : tree16.Walk 1 v} (hp : p.IsPath) :
    p = tree16TargetPath v :=
  (isTree_tree16.existsUnique_path 1 v).unique hp (isPath_tree16TargetPath v)

/-- The distance in `tree16` from `1` ("2") to `v` equals `(tree16TargetPath v).length`. -/
theorem dist_tree16_one (v : Fin 16) :
    tree16.dist 1 v = (tree16TargetPath v).length := by
  obtain ⟨p, hp, hlen⟩ := connected_tree16.exists_path_of_dist 1 v
  rw [← hlen, eq_tree16TargetPath_of_isPath hp]

/-- Explicit canonical walk from $u_1 = 2$ ("3") to any vertex `v` in `tree16`. -/
def tree16U1Path : (v : Fin 16) → tree16.Walk 2 v
  | ⟨0, _⟩ => .cons (v := 0) (Or.inr rfl) .nil
  | ⟨1, _⟩ => .cons (v := 3) (Or.inl rfl) (.cons (v := 1) (Or.inl rfl) .nil)
  | ⟨2, _⟩ => .nil
  | ⟨3, _⟩ => .cons (v := 3) (Or.inl rfl) .nil
  | ⟨4, _⟩ =>
      .cons (v := 3) (Or.inl rfl)
        (.cons (v := 1) (Or.inl rfl) (.cons (v := 4) (Or.inr rfl) .nil))
  | ⟨5, _⟩ =>
      .cons (v := 3) (Or.inl rfl)
        (.cons (v := 1) (Or.inl rfl)
          (.cons (v := 4) (Or.inr rfl) (.cons (v := 5) (Or.inl rfl) .nil)))
  | ⟨6, _⟩ => .cons (v := 0) (Or.inr rfl) (.cons (v := 6) (Or.inl rfl) .nil)
  | ⟨7, _⟩ =>
      .cons (v := 0) (Or.inr rfl)
        (.cons (v := 6) (Or.inl rfl) (.cons (v := 7) (Or.inl rfl) .nil))
  | ⟨8, _⟩ =>
      .cons (v := 0) (Or.inr rfl)
        (.cons (v := 6) (Or.inl rfl) (.cons (v := 8) (Or.inr rfl) .nil))
  | ⟨9, _⟩ => .cons (v := 0) (Or.inr rfl) (.cons (v := 9) (Or.inl rfl) .nil)
  | ⟨10, _⟩ => .cons (v := 10) (Or.inr rfl) .nil
  | ⟨11, _⟩ => .cons (v := 10) (Or.inr rfl) (.cons (v := 11) (Or.inr rfl) .nil)
  | ⟨12, _⟩ => .cons (v := 12) (Or.inr rfl) .nil
  | ⟨13, _⟩ => .cons (v := 3) (Or.inl rfl) (.cons (v := 13) (Or.inr rfl) .nil)
  | ⟨14, _⟩ =>
      .cons (v := 3) (Or.inl rfl)
        (.cons (v := 1) (Or.inl rfl) (.cons (v := 14) (Or.inl rfl) .nil))
  | ⟨15, _⟩ =>
      .cons (v := 3) (Or.inl rfl)
        (.cons (v := 1) (Or.inl rfl)
          (.cons (v := 14) (Or.inl rfl) (.cons (v := 15) (Or.inr rfl) .nil)))
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Every walk `tree16U1Path v` from `2` ("3") to `v` is a simple path in `tree16`. -/
theorem isPath_tree16U1Path (v : Fin 16) : (tree16U1Path v).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  fin_cases v <;> decide

/-- The distance in `tree16` from $u_1 = 2$ ("3") to `v` equals `(tree16U1Path v).length`. -/
theorem dist_tree16_two (v : Fin 16) :
    tree16.dist 2 v = (tree16U1Path v).length := by
  obtain ⟨p, hp, hlen⟩ := connected_tree16.exists_path_of_dist 2 v
  have huniq : p = tree16U1Path v :=
    (isTree_tree16.existsUnique_path 2 v).unique hp (isPath_tree16U1Path v)
  rw [← hlen, huniq]

/-- Explicit canonical walk from $u_2 = 3$ ("4") to any vertex `v` in `tree16`. -/
def tree16U2Path : (v : Fin 16) → tree16.Walk 3 v
  | ⟨0, _⟩ => .cons (v := 2) (Or.inr rfl) (.cons (v := 0) (Or.inr rfl) .nil)
  | ⟨1, _⟩ => .cons (v := 1) (Or.inl rfl) .nil
  | ⟨2, _⟩ => .cons (v := 2) (Or.inr rfl) .nil
  | ⟨3, _⟩ => .nil
  | ⟨4, _⟩ => .cons (v := 1) (Or.inl rfl) (.cons (v := 4) (Or.inr rfl) .nil)
  | ⟨5, _⟩ =>
      .cons (v := 1) (Or.inl rfl)
        (.cons (v := 4) (Or.inr rfl) (.cons (v := 5) (Or.inl rfl) .nil))
  | ⟨6, _⟩ =>
      .cons (v := 2) (Or.inr rfl)
        (.cons (v := 0) (Or.inr rfl) (.cons (v := 6) (Or.inl rfl) .nil))
  | ⟨7, _⟩ =>
      .cons (v := 2) (Or.inr rfl)
        (.cons (v := 0) (Or.inr rfl)
          (.cons (v := 6) (Or.inl rfl) (.cons (v := 7) (Or.inl rfl) .nil)))
  | ⟨8, _⟩ =>
      .cons (v := 2) (Or.inr rfl)
        (.cons (v := 0) (Or.inr rfl)
          (.cons (v := 6) (Or.inl rfl) (.cons (v := 8) (Or.inr rfl) .nil)))
  | ⟨9, _⟩ =>
      .cons (v := 2) (Or.inr rfl)
        (.cons (v := 0) (Or.inr rfl) (.cons (v := 9) (Or.inl rfl) .nil))
  | ⟨10, _⟩ => .cons (v := 2) (Or.inr rfl) (.cons (v := 10) (Or.inr rfl) .nil)
  | ⟨11, _⟩ =>
      .cons (v := 2) (Or.inr rfl)
        (.cons (v := 10) (Or.inr rfl) (.cons (v := 11) (Or.inr rfl) .nil))
  | ⟨12, _⟩ => .cons (v := 2) (Or.inr rfl) (.cons (v := 12) (Or.inr rfl) .nil)
  | ⟨13, _⟩ => .cons (v := 13) (Or.inr rfl) .nil
  | ⟨14, _⟩ => .cons (v := 1) (Or.inl rfl) (.cons (v := 14) (Or.inl rfl) .nil)
  | ⟨15, _⟩ =>
      .cons (v := 1) (Or.inl rfl)
        (.cons (v := 14) (Or.inl rfl) (.cons (v := 15) (Or.inr rfl) .nil))
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Every walk `tree16U2Path v` from `3` ("4") to `v` is a simple path in `tree16`. -/
theorem isPath_tree16U2Path (v : Fin 16) : (tree16U2Path v).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  fin_cases v <;> decide

/-- The distance in `tree16` from $u_2 = 3$ ("4") to `v` equals `(tree16U2Path v).length`. -/
theorem dist_tree16_three (v : Fin 16) :
    tree16.dist 3 v = (tree16U2Path v).length := by
  obtain ⟨p, hp, hlen⟩ := connected_tree16.exists_path_of_dist 3 v
  have huniq : p = tree16U2Path v :=
    (isTree_tree16.existsUnique_path 3 v).unique hp (isPath_tree16U2Path v)
  rw [← hlen, huniq]

/-- Component $V_1'$ of $T_{16} \setminus \{1\}$ containing vertex `1` ("2"), in 0-indexed `Fin 16`
(`{3, 13, 11, 12, 4, 14, 2, 5, 6, 15, 16}` 1-indexed). -/
def tree16V1Prime : Finset (Fin 16) :=
  {2, 12, 10, 11, 3, 13, 1, 4, 5, 14, 15}

/-- Component $V_2 = \{9\}$ (`{10}` 1-indexed) of $T_{16} \setminus \{1\}$. -/
def tree16V2 : Finset (Fin 16) := {9}

/-- Component $V_3 = \{6, 8, 7\}$ (`{7, 9, 8}` 1-indexed) of $T_{16} \setminus \{1\}$. -/
def tree16V3 : Finset (Fin 16) := {6, 8, 7}

/-- Reduced first component $V_1 = V_1' \setminus \{2\}$ (`tree16V1Prime.erase 1`). -/
def tree16V1 : Finset (Fin 16) :=
  {2, 12, 10, 11, 3, 13, 4, 5, 14, 15}

/-- Subset $V_A \subseteq V_1$ of vertices whose path to `0` ("1") avoids `1` ("2")
(`{3, 4, 14, 11, 13, 12}` 1-indexed). -/
def tree16VA : Finset (Fin 16) :=
  {2, 3, 13, 10, 12, 11}

/-- Subset $V_B \subseteq V_1$ of vertices whose path to `0` ("1") passes through `1` ("2")
(`{5, 6, 15, 16}` 1-indexed). -/
def tree16VB : Finset (Fin 16) :=
  {4, 5, 14, 15}

/-- Nearest-neighbor cell $U_1 \subseteq V_A$ attached to $u_1 = 2$ ("3")
(`{3, 11, 12, 13}` 1-indexed). -/
def tree16U1 : Finset (Fin 16) :=
  {2, 10, 11, 12}

/-- Nearest-neighbor cell $U_2 \subseteq V_A$ attached to $u_2 = 3$ ("4")
(`{4, 14}` 1-indexed). -/
def tree16U2 : Finset (Fin 16) :=
  {3, 13}

/-- First component $Q_{11} = \{11, 10\}$ (`{12, 11}` 1-indexed) of $[U_1] \setminus \{u_1\}$. -/
def tree16Q11 : Finset (Fin 16) :=
  {11, 10}

/-- Second component $Q_{12} = \{12\}$ (`{13}` 1-indexed) of $[U_1] \setminus \{u_1\}$. -/
def tree16Q12 : Finset (Fin 16) :=
  {12}

/-- First component $W_1 = \{4, 5\}$ (`{5, 6}` 1-indexed) of $[V_B]$. -/
def tree16W1 : Finset (Fin 16) :=
  {4, 5}

/-- Second component $W_2 = \{14, 15\}$ (`{15, 16}` 1-indexed) of $[V_B]$. -/
def tree16W2 : Finset (Fin 16) :=
  {14, 15}

/-- `tree16V1` equals `tree16V1Prime.erase 1`. -/
theorem tree16V1_eq_erase : tree16V1 = tree16V1Prime.erase 1 := by
  decide

/-- `tree16V1`, `tree16V2`, and `tree16V3` partition `(Finset.univ.erase 0).erase 1`
($\{3, \dots, 16\}$ in 1-based indexing). -/
theorem tree16_components_partition :
    tree16V1 ∪ tree16V2 ∪ tree16V3 = (Finset.univ.erase 0).erase 1 ∧
      Disjoint tree16V1 tree16V2 ∧
      Disjoint tree16V1 tree16V3 ∧
      Disjoint tree16V2 tree16V3 := by
  decide

/-- `tree16V1Prime` consists precisely of those vertices `v ≠ 0` whose unique path from `0` in
`tree16` passes through vertex `2` ("3"). -/
theorem mem_tree16V1Prime_iff (v : Fin 16) :
    v ∈ tree16V1Prime ↔ (2 : Fin 16) ∈ (tree16RootPath v).support := by
  fin_cases v <;> decide

/-- `tree16V2` consists precisely of those vertices `v ≠ 0` whose unique path from `0` in `tree16`
passes through vertex `9` ("10"). -/
theorem mem_tree16V2_iff (v : Fin 16) :
    v ∈ tree16V2 ↔ (9 : Fin 16) ∈ (tree16RootPath v).support := by
  fin_cases v <;> decide

/-- `tree16V3` consists precisely of those vertices `v ≠ 0` whose unique path from `0` in `tree16`
passes through vertex `6` ("7"). -/
theorem mem_tree16V3_iff (v : Fin 16) :
    v ∈ tree16V3 ↔ (6 : Fin 16) ∈ (tree16RootPath v).support := by
  fin_cases v <;> decide

/-- `tree16VA` and `tree16VB` partition `tree16V1`. -/
theorem tree16VA_union_tree16VB :
    tree16VA ∪ tree16VB = tree16V1 ∧ Disjoint tree16VA tree16VB := by
  decide

/-- `tree16VA` is characterized by $y \in V_1$ and $(1 : \mathrm{Fin}\,16) \notin
V(\mathbf{P}_{1y})$ on `tree16`. -/
theorem mem_tree16VA_iff (y : Fin 16) :
    y ∈ tree16VA ↔ y ∈ tree16V1 ∧ (1 : Fin 16) ∉ (tree16RootPath y).support := by
  fin_cases y <;> decide

/-- `tree16VB` is characterized by $y \in V_1$ and $(1 : \mathrm{Fin}\,16) \in V(\mathbf{P}_{1y})$
on `tree16`. -/
theorem mem_tree16VB_iff (y : Fin 16) :
    y ∈ tree16VB ↔ y ∈ tree16V1 ∧ (1 : Fin 16) ∈ (tree16RootPath y).support := by
  fin_cases y <;> decide

/-- `tree16U1` and `tree16U2` partition `tree16VA`. -/
theorem tree16U1_union_tree16U2 :
    tree16U1 ∪ tree16U2 = tree16VA ∧ Disjoint tree16U1 tree16U2 := by
  decide

/-- `tree16U1` is characterized inside `tree16VA` by $d(u_1, y) \le d(u_2, y)$ ($u_1 = 2$,
$u_2 = 3$). -/
theorem mem_tree16U1_iff (y : Fin 16) :
    y ∈ tree16U1 ↔ y ∈ tree16VA ∧ tree16.dist 2 y ≤ tree16.dist 3 y := by
  rw [dist_tree16_two, dist_tree16_three]
  fin_cases y <;> decide

/-- `tree16U2` is characterized inside `tree16VA` by $d(u_2, y) \le d(u_1, y)$ ($u_1 = 2$,
$u_2 = 3$). -/
theorem mem_tree16U2_iff (y : Fin 16) :
    y ∈ tree16U2 ↔ y ∈ tree16VA ∧ tree16.dist 3 y ≤ tree16.dist 2 y := by
  rw [dist_tree16_two, dist_tree16_three]
  fin_cases y <;> decide

/-- `tree16Q11` and `tree16Q12` partition `tree16U1.erase 2` ($U_1 \setminus \{u_1\}$), and have no
edges between them in `tree16`. -/
theorem tree16Q11_union_tree16Q12 :
    tree16Q11 ∪ tree16Q12 = tree16U1.erase 2 ∧
      Disjoint tree16Q11 tree16Q12 ∧
      ∀ u ∈ tree16Q11, ∀ v ∈ tree16Q12, ¬ tree16.Adj u v := by
  decide

/-- `tree16W1` and `tree16W2` partition `tree16VB`, are each connected by an edge in `tree16`, and
have no edges between them in `tree16`. -/
theorem tree16W1_union_tree16W2 :
    tree16W1 ∪ tree16W2 = tree16VB ∧
      Disjoint tree16W1 tree16W2 ∧
      tree16.Adj 4 5 ∧
      tree16.Adj 14 15 ∧
      ∀ u ∈ tree16W1, ∀ v ∈ tree16W2, ¬ tree16.Adj u v := by
  decide

end Papers.arxiv_2207_12402

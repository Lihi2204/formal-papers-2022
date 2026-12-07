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

public import Papers.arxiv_2208_04113.Bricks

/-!
# Remote Brick Couples, Cruse Capacity, and Door Hinges

Balanced `2`-dimensional remote brick couples (`IsBalancedRBC`), Cruse's integer capacity polynomial
(`cruseCapacity`) and `3`-dimensional RBC capacity (`Brick.rbcCapacity`), stuffed `3`-dimensional
remote brick couples (`IsStuffedRBC`), degenerate bricks and degenerate RBCs (`Brick.IsDegenerate`,
`Brick.IsDegenerateRBC`), standard rook density of RBC unions, axis bricks (`Brick.IsAxis`), door
hinge decompositions (`Brick.hingeCellsOfAxes`, `Brick.hingeCells`, `Brick.hingeAxisBrick`), the
standalone hinge proof that every `3`-dimensional RBC contains `rbcCapacity` rooks, complementary
hinge partitions of `Fin 3 → Fin n`, and composite-order standard-density witnesses.

## Main declarations

- **Balanced & stuffed RBCs and Cruse capacity**: `IsBalancedRBC`, `cruseCapacity`,
  `mul_cruseCapacity`, `cruseCapacity_eq_add_mul`, `cruseCapacity_zero`, `cruseCapacity_self`,
  `cruseCapacity_sub_pred`, `strictMono_cruseCapacity_of_pos`, `cruseCapacity_increasing_of_pos`,
  `strictAnti_cruseCapacity_of_neg`, `cruseCapacity_decreasing_of_neg`,
  `cruseCapacity_const_of_eq_zero`, `Brick.rbcCapacity`, `Brick.rbcCapacity_remoteMate`,
  `Brick.mul_rbcCapacity_eq_volume_add`, `Brick.rbcCapacity_nonneg`, `IsStuffedRBC`,
  `LatinSuperCube.isBalancedRBC`, `LatinSuperCube.isBalancedRBC_sliceLayer`,
  `LatinSuperCube.isStuffedRBC`.
- **Degenerate bricks, degenerate RBCs, and standard density**: `Brick.IsDegenerate`,
  `Brick.isDegenerate_iff_not_isNonDegenerate`, `Brick.cells_eq_empty_of_isDegenerate`,
  `Brick.volume_eq_zero_of_isDegenerate`, `Brick.card_rooks_inter_eq_zero_of_isDegenerate`,
  `Brick.IsDegenerateRBC`, `Brick.isDegenerateRBC_iff_not_isReal`,
  `Brick.rbcCapacity_of_edge_two_eq_zero`, `Brick.rbcCapacity_of_edge_two_eq_self`,
  `LatinSuperCube.card_rooks_inter_remoteMate_of_edge_two_eq_zero`,
  `LatinSuperCube.card_rooks_inter_of_edge_two_eq_self`,
  `LatinSuperCube.card_rooks_origin_succ_sub`,
  `LatinSuperCube.deflection_cells_union_remoteMate`,
  `LatinSuperCube.hasStandardDensity_cells_union_remoteMate`,
  `LatinSuperCube.hasStandardDensity_cells_union_remoteMate_of_isReal`.
- **Axes, hinges, direct hinge capacity theorem, and complementary hinges**: `Brick.IsAxis`,
  `Brick.IsAxis.isNBrick`, `Brick.IsAxis.not_isNSqBrick`, `Brick.hingeCellsOfAxes`,
  `Brick.hingeCells`, `Brick.hingeAxisBrick`, `Brick.cells_hingeAxisBrick`,
  `Brick.IsReal.isAxis_hingeAxisBrick`, `Brick.cells_union_flip_one`,
  `Brick.cells_remoteMate_union_flip_one_two`,
  `Brick.disjoint_cells_spanAxis_remoteMate_spanAxis`, `Brick.hingeCells_eq_spanAxis_union`,
  `Brick.card_cells_union_remoteMate_hinge`, `Brick.rbcCapacity_eq_hinge_volumes_div`,
  `LatinSuperCube.card_rooks_add_remoteMate_via_hinge`,
  `Brick.compl_hingeCells_eq_hingeCellsOfAxes`, `Brick.disjoint_hingeCells_hingeCellsOfAxes_flip`,
  `Brick.hingeCells_union_hingeCellsOfAxes_flip`, `Brick.complHingeAxisBrick`,
  `Brick.IsReal.isAxis_complHingeAxisBrick`.
- **Non-vacuity and composite-order separation witnesses**:
  `LatinSuperCube.isBalancedRBC_cyclic_two_three_origin`,
  `LatinSuperCube.not_isBalancedRBC_empty_origin_three`,
  `LatinSuperCube.isStuffedRBC_cyclic_three_three_origin`,
  `LatinSuperCube.not_isStuffedRBC_empty_origin_three`,
  `LatinSuperCube.cyclic_three_four_real_standardDensity_witness`,
  `LatinSuperCube.cyclic_three_four_real_deflection_ne_zero_witness`.

## Source correspondence

Formalizes Section 7 ("Remote Brick Couples (RBCs)", items 7.1–7.13, lines 718–855) of Béla Jónás,
*Distribution of rooks on a chess-board representing a Latin square partitioned by a subsystem
(Part 1.)*, `arXiv:2208.04113v2`:
- Definition 7.1 (lines 727–729): `IsBalancedRBC`, `isBalancedRBC_remoteMate_iff`.
- Definition 7.2 and Remark 7.6 (lines 731–736, 751–753, 772–793): `cruseCapacity`,
  `mul_cruseCapacity`, `cruseCapacity_eq_add_mul`, `cruseCapacity_zero`, `cruseCapacity_self`,
  `cruseCapacity_sub_pred`, `cruseCapacity_increasing_of_pos`, `cruseCapacity_decreasing_of_neg`,
  `cruseCapacity_const_of_eq_zero`, `Brick.rbcCapacity`, `Brick.rbcCapacity_remoteMate`,
  `Brick.mul_rbcCapacity_eq_volume_add`, `Brick.rbcCapacity_nonneg`,
  `LatinSuperCube.card_rooks_origin_succ_sub`.
- Definition 7.3, Corollary 7.4, and Remark 7.5 (lines 738–749): `IsStuffedRBC`,
  `LatinSuperCube.isBalancedRBC`, `LatinSuperCube.isBalancedRBC_sliceLayer`,
  `LatinSuperCube.isStuffedRBC` (with `Brick 2 n` vs `Brick 3 n` distinguishing the `d = 2` and
  `d = 3` carriers noted in Remark 7.5).
- Definition 7.7 (lines 755–776): `Brick.IsDegenerate`, `Brick.cells_eq_empty_of_isDegenerate`,
  `Brick.volume_eq_zero_of_isDegenerate`, `Brick.card_rooks_inter_eq_zero_of_isDegenerate`,
  `Brick.IsDegenerateRBC`, `Brick.isDegenerateRBC_iff_not_isReal`,
  `Brick.rbcCapacity_of_edge_two_eq_zero`, `Brick.rbcCapacity_of_edge_two_eq_self`,
  `LatinSuperCube.card_rooks_inter_remoteMate_of_edge_two_eq_zero`,
  `LatinSuperCube.card_rooks_inter_of_edge_two_eq_self`.
- Remark 7.8 (lines 795–799): `LatinSuperCube.deflection_cells_union_remoteMate`,
  `LatinSuperCube.hasStandardDensity_cells_union_remoteMate`,
  `LatinSuperCube.hasStandardDensity_cells_union_remoteMate_of_isReal`.
- Definition 7.9 and hinge decompositions (lines 808–817): `Brick.IsAxis`, `Brick.IsAxis.isNBrick`,
  `Brick.IsAxis.not_isNSqBrick`, `Brick.hingeCellsOfAxes`, `Brick.hingeCells`,
  `Brick.hingeAxisBrick`, `Brick.cells_hingeAxisBrick`, `Brick.IsReal.isAxis_hingeAxisBrick`,
  `Brick.cells_union_flip_one`, `Brick.cells_remoteMate_union_flip_one_two`,
  `Brick.disjoint_cells_spanAxis_remoteMate_spanAxis`, `Brick.hingeCells_eq_spanAxis_union`.
- Corollary 7.10 `\label{(502)}` (lines 819–823): `Brick.card_cells_union_remoteMate_hinge`.
- Corollary 7.11 `\label{theo5.10}`, `\label{(503)}` (lines 826–830):
  `Brick.rbcCapacity_eq_hinge_volumes_div`.
- Theorem 7.12 (lines 833–850): `LatinSuperCube.card_rooks_add_remoteMate_via_hinge`.
- Remark 7.13 (lines 852–854): `Brick.compl_hingeCells_eq_hingeCellsOfAxes`,
  `Brick.disjoint_hingeCells_hingeCellsOfAxes_flip`,
  `Brick.hingeCells_union_hingeCellsOfAxes_flip`, `Brick.complHingeAxisBrick`,
  `Brick.IsReal.isAxis_complHingeAxisBrick`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04113

section Helpers

private lemma prod_fin_two {M : Type*} [CommMonoid M] (f : Fin 2 → M) :
    (∏ i : Fin 2, f i) = f 0 * f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; simp

private lemma prod_fin_three {M : Type*} [CommMonoid M] (f : Fin 3 → M) :
    (∏ i : Fin 3, f i) = f 0 * f 1 * f 2 := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]; simp [mul_assoc]

private lemma orthArea_zero_three {n : ℕ} (T : Brick 3 n) :
    T.orthArea 0 = T.edge 1 * T.edge 2 := by
  rw [T.orthArea_def, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]; simp

private lemma orthArea_one_three {n : ℕ} (T : Brick 3 n) :
    T.orthArea 1 = T.edge 0 * T.edge 2 := by
  rw [T.orthArea_def, show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]; simp

private lemma orthArea_two_three {n : ℕ} (T : Brick 3 n) :
    T.orthArea 2 = T.edge 0 * T.edge 1 := by
  rw [T.orthArea_def, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]; simp

private lemma mem_cells_three_iff {n : ℕ} {B : Brick 3 n} {x : Fin 3 → Fin n} :
    x ∈ B.cells ↔ x 0 ∈ B.sides 0 ∧ x 1 ∈ B.sides 1 ∧ x 2 ∈ B.sides 2 := by
  rw [Brick.mem_cells_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp

end Helpers

/-! ### Balanced RBCs, Cruse capacity, and stuffed RBCs -/

section BalancedAndCruse

/-- A remote brick couple `(T, T.remoteMate)` on `Fin 2 → Fin n` is balanced with respect to a
rook set `R` when `|R ∩ T.cells| - |R ∩ T.remoteMate.cells| = T.edge 0 + T.edge 1 - n` over `ℤ`. -/
def IsBalancedRBC {n : ℕ} (R : Finset (Fin 2 → Fin n)) (T : Brick 2 n) : Prop :=
  ((R ∩ T.cells).card : ℤ) - ((R ∩ T.remoteMate.cells).card : ℤ) =
    (T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ)

lemma isBalancedRBC_def {n : ℕ} (R : Finset (Fin 2 → Fin n)) (T : Brick 2 n) :
    IsBalancedRBC R T =
      (((R ∩ T.cells).card : ℤ) - ((R ∩ T.remoteMate.cells).card : ℤ) =
        (T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ)) := rfl

@[grind =]
lemma isBalancedRBC_iff {n : ℕ} {R : Finset (Fin 2 → Fin n)} {T : Brick 2 n} :
    IsBalancedRBC R T ↔
      ((R ∩ T.cells).card : ℤ) - ((R ∩ T.remoteMate.cells).card : ℤ) =
        (T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ) := Iff.rfl

/-- `IsBalancedRBC` is symmetric under replacing `T` by its remote mate `T.remoteMate`. -/
theorem isBalancedRBC_remoteMate_iff {n : ℕ} {R : Finset (Fin 2 → Fin n)} {T : Brick 2 n} :
    IsBalancedRBC R T.remoteMate ↔ IsBalancedRBC R T := by
  rw [isBalancedRBC_iff, isBalancedRBC_iff, T.remoteMate_remoteMate, T.edge_remoteMate,
    T.edge_remoteMate, Nat.cast_sub (T.edge_le 0), Nat.cast_sub (T.edge_le 1)]
  omega

/-- Cruse's integer capacity polynomial `n ^ 2 - (a + b + c) * n + (a * b + b * c + c * a)`. -/
def cruseCapacity (n a b c : ℤ) : ℤ :=
  n ^ 2 - (a + b + c) * n + (a * b + b * c + c * a)

lemma cruseCapacity_def (n a b c : ℤ) :
    cruseCapacity n a b c = n ^ 2 - (a + b + c) * n + (a * b + b * c + c * a) := rfl

/-- Multiplying `cruseCapacity n a b c` by `n` yields `a * b * c + (n - a) * (n - b) * (n - c)`. -/
theorem mul_cruseCapacity (n a b c : ℤ) :
    n * cruseCapacity n a b c = a * b * c + (n - a) * (n - b) * (n - c) := by
  rw [cruseCapacity_def]; ring

/-- `cruseCapacity n` is invariant under `(a, b, c) ↦ (n - a, n - b, n - c)`. -/
theorem cruseCapacity_sub (n a b c : ℤ) :
    cruseCapacity n (n - a) (n - b) (n - c) = cruseCapacity n a b c := by
  rw [cruseCapacity_def, cruseCapacity_def]; ring

/-- Linear decomposition `cruseCapacity n a b c = (n - a) * (n - b) + c * (a + b - n)` in `c`. -/
theorem cruseCapacity_eq_add_mul (n a b c : ℤ) :
    cruseCapacity n a b c = (n - a) * (n - b) + c * (a + b - n) := by
  rw [cruseCapacity_def]; ring

/-- At `c = 0`, `cruseCapacity n a b 0 = (n - a) * (n - b)`. -/
@[simp]
theorem cruseCapacity_zero (n a b : ℤ) :
    cruseCapacity n a b 0 = (n - a) * (n - b) := by
  rw [cruseCapacity_eq_add_mul]; ring

/-- At `c = n`, `cruseCapacity n a b n = a * b`. -/
@[simp]
theorem cruseCapacity_self (n a b : ℤ) :
    cruseCapacity n a b n = a * b := by
  rw [cruseCapacity_def]; ring

/-- Advancing `c - 1` to `c` changes `cruseCapacity n a b` by `a + b - n`. -/
theorem cruseCapacity_sub_pred (n a b c : ℤ) :
    cruseCapacity n a b c - cruseCapacity n a b (c - 1) = a + b - n := by
  rw [cruseCapacity_def, cruseCapacity_def]; ring

/-- When `a + b - n > 0`, `cruseCapacity n a b` is strictly increasing in `c`. -/
theorem strictMono_cruseCapacity_of_pos {n a b : ℤ} (h : 0 < a + b - n) :
    StrictMono (cruseCapacity n a b) := fun _ _ hc ↦ by
  rw [cruseCapacity_eq_add_mul, cruseCapacity_eq_add_mul, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_right hc h

/-- When `0 < n` and `a + b - n > 0`, `cruseCapacity n a b` is strictly increasing and increases
from `(n - a) * (n - b)` at `0` to `a * b` at `n`. -/
theorem cruseCapacity_increasing_of_pos {n a b : ℤ} (hn : 0 < n) (h : 0 < a + b - n) :
    StrictMono (cruseCapacity n a b) ∧ (n - a) * (n - b) < a * b :=
  ⟨strictMono_cruseCapacity_of_pos h, by
    simpa only [cruseCapacity_zero, cruseCapacity_self] using
      strictMono_cruseCapacity_of_pos h hn⟩

/-- When `a + b - n < 0`, `cruseCapacity n a b` is strictly decreasing in `c`. -/
theorem strictAnti_cruseCapacity_of_neg {n a b : ℤ} (h : a + b - n < 0) :
    StrictAnti (cruseCapacity n a b) := fun _ _ hc ↦ by
  rw [cruseCapacity_eq_add_mul, cruseCapacity_eq_add_mul, add_lt_add_iff_left]
  exact mul_lt_mul_of_neg_right hc h

/-- When `0 < n` and `a + b - n < 0`, `cruseCapacity n a b` is strictly decreasing and decreases
from `(n - a) * (n - b)` at `0` to `a * b` at `n`. -/
theorem cruseCapacity_decreasing_of_neg {n a b : ℤ} (hn : 0 < n) (h : a + b - n < 0) :
    StrictAnti (cruseCapacity n a b) ∧ a * b < (n - a) * (n - b) :=
  ⟨strictAnti_cruseCapacity_of_neg h, by
    simpa only [cruseCapacity_zero, cruseCapacity_self] using
      strictAnti_cruseCapacity_of_neg h hn⟩

/-- When `a + b - n = 0`, `cruseCapacity n a b c` equals `a * b` for every `c` and
`(n - a) * (n - b) = a * b`. -/
theorem cruseCapacity_const_of_eq_zero {n a b : ℤ} (h : a + b - n = 0) :
    (∀ c : ℤ, cruseCapacity n a b c = a * b) ∧ (n - a) * (n - b) = a * b := by
  have hsub : (n - a) * (n - b) = a * b := by
    rw [show n - a = b by omega, show n - b = a by omega, mul_comm]
  refine ⟨fun c ↦ ?_, hsub⟩
  rw [cruseCapacity_eq_add_mul, h, mul_zero, add_zero, hsub]

end BalancedAndCruse

namespace Brick

section CapacityAndDegeneracy

/-- Capacity `cruseCapacity n (T.edge 0) (T.edge 1) (T.edge 2)` of the remote brick couple
`(T, T.remoteMate)` in dimension `3`. -/
def rbcCapacity {n : ℕ} (T : Brick 3 n) : ℤ :=
  cruseCapacity n (T.edge 0) (T.edge 1) (T.edge 2)

lemma rbcCapacity_def {n : ℕ} (T : Brick 3 n) :
    T.rbcCapacity = cruseCapacity n (T.edge 0) (T.edge 1) (T.edge 2) := rfl

/-- A `3`-dimensional brick and its remote mate have the same RBC capacity. -/
@[simp]
theorem rbcCapacity_remoteMate {n : ℕ} (T : Brick 3 n) :
    T.remoteMate.rbcCapacity = T.rbcCapacity := by
  rw [rbcCapacity_def, rbcCapacity_def, T.edge_remoteMate, T.edge_remoteMate, T.edge_remoteMate,
    Nat.cast_sub (T.edge_le 0), Nat.cast_sub (T.edge_le 1), Nat.cast_sub (T.edge_le 2),
    cruseCapacity_sub]

/-- Multiplying `T.rbcCapacity` by `n` equals `T.volume + T.remoteMate.volume` over `ℤ`. -/
theorem mul_rbcCapacity_eq_volume_add {n : ℕ} (T : Brick 3 n) :
    (n : ℤ) * T.rbcCapacity = (T.volume : ℤ) + (T.remoteMate.volume : ℤ) := by
  rw [rbcCapacity_def, mul_cruseCapacity, T.volume_eq_prod_edge, T.remoteMate.volume_eq_prod_edge,
    prod_fin_three, prod_fin_three, T.edge_remoteMate, T.edge_remoteMate, T.edge_remoteMate]
  push_cast [Nat.cast_sub (T.edge_le 0), Nat.cast_sub (T.edge_le 1), Nat.cast_sub (T.edge_le 2)]
  ring

/-- The RBC capacity `T.rbcCapacity` of every `T : Brick 3 n` is nonnegative. -/
theorem rbcCapacity_nonneg {n : ℕ} (T : Brick 3 n) : 0 ≤ T.rbcCapacity := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : T.edge 0 = 0 := Nat.eq_zero_of_le_zero (T.edge_le 0)
    have h1 : T.edge 1 = 0 := Nat.eq_zero_of_le_zero (T.edge_le 1)
    have h2 : T.edge 2 = 0 := Nat.eq_zero_of_le_zero (T.edge_le 2)
    simp [rbcCapacity_def, h0, h1, h2]
  · have hmul : 0 ≤ (n : ℤ) * T.rbcCapacity := by
      rw [T.mul_rbcCapacity_eq_volume_add]; positivity
    exact nonneg_of_mul_nonneg_right hmul (Nat.cast_pos.mpr hn)

/-- A brick `T` is degenerate when at least one coordinate edge `T.edge i` has length `0`. -/
def IsDegenerate {d n : ℕ} (T : Brick d n) : Prop :=
  ∃ i : Fin d, T.edge i = 0

lemma isDegenerate_def {d n : ℕ} (T : Brick d n) :
    T.IsDegenerate = ∃ i : Fin d, T.edge i = 0 := rfl

@[grind =]
lemma isDegenerate_iff {d n : ℕ} {T : Brick d n} :
    T.IsDegenerate ↔ ∃ i : Fin d, T.edge i = 0 := Iff.rfl

/-- A brick is degenerate if and only if it is not non-degenerate. -/
theorem isDegenerate_iff_not_isNonDegenerate {d n : ℕ} {T : Brick d n} :
    T.IsDegenerate ↔ ¬ T.IsNonDegenerate := by
  rw [isDegenerate_iff, isNonDegenerate_iff_one_le_edge]; push Not; simp

/-- Every degenerate brick has an empty cell set. -/
theorem cells_eq_empty_of_isDegenerate {d n : ℕ} {T : Brick d n} (hT : T.IsDegenerate) :
    T.cells = ∅ := by
  rwa [← Finset.not_nonempty_iff_eq_empty, cells_nonempty_iff,
    ← isDegenerate_iff_not_isNonDegenerate]

/-- Every degenerate brick has volume `0`. -/
theorem volume_eq_zero_of_isDegenerate {d n : ℕ} {T : Brick d n} (hT : T.IsDegenerate) :
    T.volume = 0 := by
  rw [volume_def, cells_eq_empty_of_isDegenerate hT, Finset.card_empty]

/-- Every degenerate brick contains `0` rooks of any Latin supercube `L`. -/
theorem card_rooks_inter_eq_zero_of_isDegenerate {d n : ℕ} (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.IsDegenerate) : (L.rooks ∩ T.cells).card = 0 := by
  rw [cells_eq_empty_of_isDegenerate hT, Finset.inter_empty, Finset.card_empty]

/-- A remote brick couple `(T, T.remoteMate)` is degenerate when `T` or `T.remoteMate` is
degenerate. -/
def IsDegenerateRBC {d n : ℕ} (T : Brick d n) : Prop :=
  T.IsDegenerate ∨ T.remoteMate.IsDegenerate

lemma isDegenerateRBC_def {d n : ℕ} (T : Brick d n) :
    T.IsDegenerateRBC = (T.IsDegenerate ∨ T.remoteMate.IsDegenerate) := rfl

@[grind =]
lemma isDegenerateRBC_iff {d n : ℕ} {T : Brick d n} :
    T.IsDegenerateRBC ↔ T.IsDegenerate ∨ T.remoteMate.IsDegenerate := Iff.rfl

/-- `(T, T.remoteMate)` is a degenerate RBC if and only if `T` is not a real brick. -/
theorem isDegenerateRBC_iff_not_isReal {d n : ℕ} {T : Brick d n} :
    T.IsDegenerateRBC ↔ ¬ T.IsReal := by
  rw [isDegenerateRBC_iff, isDegenerate_iff, isDegenerate_iff, isReal_iff, ← exists_or]
  push Not
  refine exists_congr fun i ↦ ?_
  have hle := T.edge_le i
  rw [T.edge_remoteMate]
  omega

/-- When `T.edge 2 = 0`, `T.rbcCapacity` equals the orthogonal area `T.remoteMate.orthArea 2` of
`T.remoteMate` perpendicular to the third axis. -/
theorem rbcCapacity_of_edge_two_eq_zero {n : ℕ} {T : Brick 3 n} (h : T.edge 2 = 0) :
    T.rbcCapacity = (T.remoteMate.orthArea 2 : ℤ) := by
  rw [rbcCapacity_def, h, Nat.cast_zero, cruseCapacity_zero, orthArea_two_three,
    T.edge_remoteMate, T.edge_remoteMate, Nat.cast_mul,
    Nat.cast_sub (T.edge_le 0), Nat.cast_sub (T.edge_le 1)]

/-- When `T.edge 2 = n`, `T.rbcCapacity` equals the orthogonal area `T.orthArea 2` of `T`
perpendicular to the third axis. -/
theorem rbcCapacity_of_edge_two_eq_self {n : ℕ} {T : Brick 3 n} (h : T.edge 2 = n) :
    T.rbcCapacity = (T.orthArea 2 : ℤ) := by
  rw [rbcCapacity_def, h, cruseCapacity_self, orthArea_two_three, Nat.cast_mul]

end CapacityAndDegeneracy

end Brick

/-- A remote brick couple `(T, T.remoteMate)` on `Fin 3 → Fin n` is stuffed with respect to a
rook set `R` when `|R ∩ T.cells| + |R ∩ T.remoteMate.cells| = T.rbcCapacity` over `ℤ`. -/
def IsStuffedRBC {n : ℕ} (R : Finset (Fin 3 → Fin n)) (T : Brick 3 n) : Prop :=
  ((R ∩ T.cells).card : ℤ) + ((R ∩ T.remoteMate.cells).card : ℤ) = T.rbcCapacity

lemma isStuffedRBC_def {n : ℕ} (R : Finset (Fin 3 → Fin n)) (T : Brick 3 n) :
    IsStuffedRBC R T =
      (((R ∩ T.cells).card : ℤ) + ((R ∩ T.remoteMate.cells).card : ℤ) = T.rbcCapacity) := rfl

@[grind =]
lemma isStuffedRBC_iff {n : ℕ} {R : Finset (Fin 3 → Fin n)} {T : Brick 3 n} :
    IsStuffedRBC R T ↔
      ((R ∩ T.cells).card : ℤ) + ((R ∩ T.remoteMate.cells).card : ℤ) = T.rbcCapacity := Iff.rfl

/-- `IsStuffedRBC` is symmetric under replacing `T` by its remote mate `T.remoteMate`. -/
theorem isStuffedRBC_remoteMate_iff {n : ℕ} {R : Finset (Fin 3 → Fin n)} {T : Brick 3 n} :
    IsStuffedRBC R T.remoteMate ↔ IsStuffedRBC R T := by
  rw [isStuffedRBC_iff, isStuffedRBC_iff, T.remoteMate_remoteMate, T.rbcCapacity_remoteMate,
    add_comm]

/-! ### Balanced and stuffed RBC theorems and standard density on `LatinSuperCube` -/

namespace LatinSuperCube

section RBCProperties

/-- In every `2`-dimensional Latin supercube `L`, every remote brick couple `(T, T.remoteMate)` is
balanced. -/
theorem isBalancedRBC {n : ℕ} (L : LatinSuperCube 2 n) (T : Brick 2 n) :
    IsBalancedRBC L.rooks T := by
  rw [isBalancedRBC_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Fin 2 → Fin 0) := ⟨fun f ↦ (f 0).elim0⟩
    rw [Finset.eq_empty_of_isEmpty (L.rooks ∩ T.cells),
      Finset.eq_empty_of_isEmpty (L.rooks ∩ T.remoteMate.cells),
      Nat.eq_zero_of_le_zero (T.edge_le 0), Nat.eq_zero_of_le_zero (T.edge_le 1)]
    simp
  · have hdist := L.natCast_mul_card_rooks_inter_flip T Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, ← T.remoteMate_def] at hdist
    have hvol : (T.volume : ℤ) - (T.remoteMate.volume : ℤ) =
        (n : ℤ) * ((T.edge 0 : ℤ) + (T.edge 1 : ℤ) - (n : ℤ)) := by
      rw [T.volume_eq_prod_edge, T.remoteMate.volume_eq_prod_edge, prod_fin_two, prod_fin_two,
        T.edge_remoteMate, T.edge_remoteMate]
      push_cast [Nat.cast_sub (T.edge_le 0), Nat.cast_sub (T.edge_le 1)]
      ring
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    linarith

/-- In every `3`-dimensional Latin supercube `M`, every remote brick couple `(T, T.remoteMate)` in
any `2`-dimensional layer `M.sliceLayer hi base` is balanced. -/
theorem isBalancedRBC_sliceLayer {n : ℕ} (M : LatinSuperCube 3 n) {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂)
    (base : Fin 3 → Fin n) (T : Brick 2 n) : IsBalancedRBC (M.sliceLayer hi base).rooks T :=
  (M.sliceLayer hi base).isBalancedRBC T

/-- In every `3`-dimensional Latin supercube `M`, every remote brick couple `(T, T.remoteMate)` is
stuffed. -/
theorem isStuffedRBC {n : ℕ} (M : LatinSuperCube 3 n) (T : Brick 3 n) :
    IsStuffedRBC M.rooks T := by
  rw [isStuffedRBC_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Fin 3 → Fin 0) := ⟨fun f ↦ (f 0).elim0⟩
    rw [Finset.eq_empty_of_isEmpty (M.rooks ∩ T.cells),
      Finset.eq_empty_of_isEmpty (M.rooks ∩ T.remoteMate.cells), T.rbcCapacity_def,
      Nat.eq_zero_of_le_zero (T.edge_le 0), Nat.eq_zero_of_le_zero (T.edge_le 1),
      Nat.eq_zero_of_le_zero (T.edge_le 2)]
    simp
  · have hdist := M.natCast_mul_card_rooks_inter_flip T Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, ← T.remoteMate_def] at hdist
    have hvol := T.mul_rbcCapacity_eq_volume_add
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    linarith

/-- When `T.edge 2 = 0`, the remote mate `T.remoteMate` contains `T.rbcCapacity` rooks of
`L : LatinSuperCube 3 n`. -/
theorem card_rooks_inter_remoteMate_of_edge_two_eq_zero {n : ℕ} (L : LatinSuperCube 3 n)
    {T : Brick 3 n} (h : T.edge 2 = 0) :
    ((L.rooks ∩ T.remoteMate.cells).card : ℤ) = T.rbcCapacity := by
  have hst := isStuffedRBC_iff.mp (L.isStuffedRBC T)
  have hdeg : (L.rooks ∩ T.cells).card = 0 :=
    T.card_rooks_inter_eq_zero_of_isDegenerate L ⟨2, h⟩
  rw [hdeg, Nat.cast_zero, zero_add] at hst
  exact hst

/-- When `T.edge 2 = n`, `T` contains `T.rbcCapacity` rooks of `L : LatinSuperCube 3 n`. -/
theorem card_rooks_inter_of_edge_two_eq_self {n : ℕ} (L : LatinSuperCube 3 n)
    {T : Brick 3 n} (h : T.edge 2 = n) :
    ((L.rooks ∩ T.cells).card : ℤ) = T.rbcCapacity := by
  rw [L.card_rooks_inter_of_edge_eq h, T.rbcCapacity_of_edge_two_eq_self h]

/-- Geometric layer-step identity: for `M : LatinSuperCube 3 n` and `a b c : ℕ` with `c < n`,
stepping `T₀ := Brick.origin ![a, b, c]` to `T₁ := Brick.origin ![a, b, c + 1]` increases `M`'s
rook count in `T` by the `2`-dimensional origin brick rook count `c₀` in layer `c` and decreases
`M`'s rook count in `T.remoteMate` by the `2`-dimensional remote-mate rook count `c₂` in layer `c`,
where `(c₀ : ℤ) - c₂ = (min a n : ℤ) + (min b n : ℤ) - n`. -/
theorem card_rooks_origin_succ_sub {n : ℕ} (M : LatinSuperCube 3 n) (a b c : ℕ) (hc : c < n) :
    let T₀ : Brick 3 n := Brick.origin ![a, b, c]
    let T₁ : Brick 3 n := Brick.origin ![a, b, c + 1]
    let Lc : LatinSuperCube 2 n := M.sliceLayer (by decide : (0 : Fin 3) ≠ 1) (fun _ ↦ ⟨c, hc⟩)
    let B : Brick 2 n := Brick.origin ![a, b]
    let c₀ : ℕ := (Lc.rooks ∩ B.cells).card
    let c₂ : ℕ := (Lc.rooks ∩ B.remoteMate.cells).card
    ((M.rooks ∩ T₁.cells).card : ℤ) - ((M.rooks ∩ T₀.cells).card : ℤ) = (c₀ : ℤ) ∧
      ((M.rooks ∩ T₁.remoteMate.cells).card : ℤ) -
        ((M.rooks ∩ T₀.remoteMate.cells).card : ℤ) = -(c₂ : ℤ) ∧
      (c₀ : ℤ) - (c₂ : ℤ) = (min a n : ℤ) + (min b n : ℤ) - (n : ℤ) := by
  dsimp only
  set T₀ : Brick 3 n := Brick.origin ![a, b, c]
  set T₁ : Brick 3 n := Brick.origin ![a, b, c + 1]
  set Lc : LatinSuperCube 2 n := M.sliceLayer (by decide : (0 : Fin 3) ≠ 1) (fun _ ↦ ⟨c, hc⟩)
  set B : Brick 2 n := Brick.origin ![a, b]
  set c₀ : ℕ := (Lc.rooks ∩ B.cells).card
  set c₂ : ℕ := (Lc.rooks ∩ B.remoteMate.cells).card
  have hsub₀ : M.rooks ∩ T₀.cells ⊆ M.rooks ∩ T₁.cells := by
    intro x hx
    simp only [T₀, T₁, Finset.mem_inter, mem_cells_three_iff, Brick.mem_sides_origin_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.1, Nat.lt_succ_of_lt hx.2.2.2⟩
  have hc₀ : ((M.rooks ∩ T₁.cells) \ (M.rooks ∩ T₀.cells)).card = c₀ := by
    refine Finset.card_bij (fun x _ ↦ ![x 0, x 1]) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      (fun u hu ↦ ?_)
    · simp only [T₀, T₁, Finset.mem_sdiff, Finset.mem_inter, mem_cells_three_iff,
        Brick.mem_sides_origin_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hx
      obtain ⟨⟨hxM, hx0, hx1, hx2_lt⟩, hnot⟩ := hx
      have hx2_ge : ¬ (x 2).val < c := fun hlt ↦ hnot ⟨hxM, hx0, hx1, hlt⟩
      have hx2_eq : x 2 = ⟨c, hc⟩ := Fin.ext (by dsimp; omega)
      have hupd : Function.update (Function.update (fun _ : Fin 3 ↦ ⟨c, hc⟩) 0 (![x 0, x 1] 0)) 1
          (![x 0, x 1] 1) = x := by
        funext j; fin_cases j <;> simp [hx2_eq]
      simp only [Lc, B, Finset.mem_inter, mem_rooks_sliceLayer_iff, Brick.mem_cells_iff,
        Brick.mem_sides_origin_iff]
      refine ⟨?_, fun i ↦ by fin_cases i <;> simp [hx0, hx1]⟩
      rwa [hupd]
    · simp only [T₀, T₁, Finset.mem_sdiff, Finset.mem_inter, mem_cells_three_iff,
        Brick.mem_sides_origin_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hx hy
      have hx2 : (x 2).val = c := by
        have : ¬ (x 2).val < c := fun hlt ↦ hx.2 ⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hlt⟩
        omega
      have hy2 : (y 2).val = c := by
        have : ¬ (y 2).val < c := fun hlt ↦ hy.2 ⟨hy.1.1, hy.1.2.1, hy.1.2.2.1, hlt⟩
        omega
      have h0 : x 0 = y 0 := congrFun hxy 0
      have h1 : x 1 = y 1 := congrFun hxy 1
      funext j; fin_cases j
      · exact h0
      · exact h1
      · exact Fin.ext (hx2.trans hy2.symm)
    · simp only [Lc, B, Finset.mem_inter, mem_rooks_sliceLayer_iff, Brick.mem_cells_iff,
        Brick.mem_sides_origin_iff] at hu
      refine ⟨![u 0, u 1, ⟨c, hc⟩], ?_, by funext i; fin_cases i <;> rfl⟩
      have hupd : Function.update (Function.update (fun _ : Fin 3 ↦ ⟨c, hc⟩) 0 (u 0)) 1 (u 1) =
          ![u 0, u 1, ⟨c, hc⟩] := by
        funext j; fin_cases j <;> rfl
      simp only [T₀, T₁, Finset.mem_sdiff, Finset.mem_inter, mem_cells_three_iff,
        Brick.mem_sides_origin_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hu0 : (u 0).val < a := by simpa using hu.2 0
      have hu1 : (u 1).val < b := by simpa using hu.2 1
      refine ⟨⟨?_, hu0, hu1, Nat.lt_succ_self c⟩, fun h ↦ Nat.lt_irrefl c h.2.2.2⟩
      rw [← hupd]
      exact hu.1
  have hsub₂ : M.rooks ∩ T₁.remoteMate.cells ⊆ M.rooks ∩ T₀.remoteMate.cells := by
    intro x hx
    simp only [T₀, T₁, Finset.mem_inter, mem_cells_three_iff, Brick.sides_remoteMate,
      Finset.mem_compl, Brick.mem_sides_origin_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.1, fun hlt ↦ hx.2.2.2 (Nat.lt_succ_of_lt hlt)⟩
  have hc₂ : ((M.rooks ∩ T₀.remoteMate.cells) \ (M.rooks ∩ T₁.remoteMate.cells)).card = c₂ := by
    refine Finset.card_bij (fun x _ ↦ ![x 0, x 1]) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      (fun u hu ↦ ?_)
    · simp only [T₀, T₁, Finset.mem_sdiff, Finset.mem_inter, mem_cells_three_iff,
        Brick.sides_remoteMate, Finset.mem_compl, Brick.mem_sides_origin_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hx
      obtain ⟨⟨hxM, hx0, hx1, hx2_ge⟩, hnot⟩ := hx
      have hx2_lt : (x 2).val < c + 1 := by
        by_contra hge
        exact hnot ⟨hxM, hx0, hx1, hge⟩
      have hx2_eq : x 2 = ⟨c, hc⟩ := Fin.ext (by dsimp; omega)
      have hupd : Function.update (Function.update (fun _ : Fin 3 ↦ ⟨c, hc⟩) 0 (![x 0, x 1] 0)) 1
          (![x 0, x 1] 1) = x := by
        funext j; fin_cases j <;> simp [hx2_eq]
      simp only [Lc, B, Finset.mem_inter, mem_rooks_sliceLayer_iff, Brick.mem_cells_iff,
        Brick.sides_remoteMate, Finset.mem_compl, Brick.mem_sides_origin_iff]
      refine ⟨?_, fun i ↦ by fin_cases i <;> simp [hx0, hx1]⟩
      rwa [hupd]
    · simp only [T₀, T₁, Finset.mem_sdiff, Finset.mem_inter, mem_cells_three_iff,
        Brick.sides_remoteMate, Finset.mem_compl, Brick.mem_sides_origin_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hx hy
      have hx2 : (x 2).val = c := by
        have : (x 2).val < c + 1 := by
          by_contra hge; exact hx.2 ⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hge⟩
        omega
      have hy2 : (y 2).val = c := by
        have : (y 2).val < c + 1 := by
          by_contra hge; exact hy.2 ⟨hy.1.1, hy.1.2.1, hy.1.2.2.1, hge⟩
        omega
      have h0 : x 0 = y 0 := congrFun hxy 0
      have h1 : x 1 = y 1 := congrFun hxy 1
      funext j; fin_cases j
      · exact h0
      · exact h1
      · exact Fin.ext (hx2.trans hy2.symm)
    · simp only [Lc, B, Finset.mem_inter, mem_rooks_sliceLayer_iff, Brick.mem_cells_iff,
        Brick.sides_remoteMate, Finset.mem_compl, Brick.mem_sides_origin_iff] at hu
      refine ⟨![u 0, u 1, ⟨c, hc⟩], ?_, by funext i; fin_cases i <;> rfl⟩
      have hupd : Function.update (Function.update (fun _ : Fin 3 ↦ ⟨c, hc⟩) 0 (u 0)) 1 (u 1) =
          ![u 0, u 1, ⟨c, hc⟩] := by
        funext j; fin_cases j <;> rfl
      simp only [T₀, T₁, Finset.mem_sdiff, Finset.mem_inter, mem_cells_three_iff,
        Brick.sides_remoteMate, Finset.mem_compl, Brick.mem_sides_origin_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      have hu0 : ¬ (u 0).val < a := by simpa using hu.2 0
      have hu1 : ¬ (u 1).val < b := by simpa using hu.2 1
      refine ⟨⟨?_, hu0, hu1, Nat.lt_irrefl c⟩, fun h ↦ h.2.2.2 (Nat.lt_succ_self c)⟩
      rw [← hupd]
      exact hu.1
  have hstep₀ : (M.rooks ∩ T₁.cells).card = (M.rooks ∩ T₀.cells).card + c₀ := by
    have h := Finset.card_sdiff_add_card_eq_card hsub₀
    omega
  have hstep₂ : (M.rooks ∩ T₀.remoteMate.cells).card =
      (M.rooks ∩ T₁.remoteMate.cells).card + c₂ := by
    have h := Finset.card_sdiff_add_card_eq_card hsub₂
    omega
  have hbal := isBalancedRBC_iff.mp
    (M.isBalancedRBC_sliceLayer (by decide : (0 : Fin 3) ≠ 1) (fun _ ↦ ⟨c, hc⟩) B)
  have he0 : B.edge 0 = min a n := by simp [B]
  have he1 : B.edge 1 = min b n := by simp [B]
  rw [he0, he1] at hbal
  push_cast at hbal
  refine ⟨by omega, by omega, hbal⟩

/-- For `n ≠ 0`, the union `T.cells ∪ T.remoteMate.cells` of every `3`-dimensional RBC has zero
deflection in `L : LatinSuperCube 3 n`. -/
theorem deflection_cells_union_remoteMate {n : ℕ} [NeZero n] (L : LatinSuperCube 3 n)
    (T : Brick 3 n) : L.deflection (T.cells ∪ T.remoteMate.cells) = 0 := by
  have hdisj := T.disjoint_cells_remoteMate (by omega : 1 ≤ 3)
  have hcard : (T.cells ∪ T.remoteMate.cells).card = T.volume + T.remoteMate.volume := by
    rw [Finset.card_union_of_disjoint hdisj, T.volume_def, T.remoteMate.volume_def]
  have hrooks : (L.rooks ∩ (T.cells ∪ T.remoteMate.cells)).card =
      (L.rooks ∩ T.cells).card + (L.rooks ∩ T.remoteMate.cells).card := by
    rw [Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (hdisj.mono inf_le_right inf_le_right)]
  have hcap : (n : ℤ) *
      (((L.rooks ∩ T.cells).card : ℤ) + ((L.rooks ∩ T.remoteMate.cells).card : ℤ)) =
      (T.volume : ℤ) + (T.remoteMate.volume : ℤ) := by
    rw [isStuffedRBC_iff.mp (L.isStuffedRBC T), T.mul_rbcCapacity_eq_volume_add]
  have hcapQ := congrArg (Int.cast (R := ℚ)) hcap
  push_cast at hcapQ
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [L.deflection_def, hcard, hrooks, Nat.cast_add, Nat.cast_add, sub_eq_zero, div_eq_iff hn,
    ← hcapQ, mul_comm]

/-- Whenever `T.cells ∪ T.remoteMate.cells` is nonempty, it has standard rook density `1 / n` in
every `3`-dimensional Latin supercube `L`. -/
theorem hasStandardDensity_cells_union_remoteMate {n : ℕ} (L : LatinSuperCube 3 n)
    {T : Brick 3 n} (hne : (T.cells ∪ T.remoteMate.cells).Nonempty) :
    L.HasStandardDensity (T.cells ∪ T.remoteMate.cells) := by
  have : NeZero n := ⟨Nat.ne_of_gt (hne.choose 0).pos⟩
  exact (hasStandardDensity_iff_deflection_eq_zero hne).mpr (L.deflection_cells_union_remoteMate T)

/-- For every real brick `T : Brick 3 n`, `T.cells ∪ T.remoteMate.cells` has standard rook density
`1 / n` in `L : LatinSuperCube 3 n`. -/
theorem hasStandardDensity_cells_union_remoteMate_of_isReal {n : ℕ} (L : LatinSuperCube 3 n)
    {T : Brick 3 n} (hT : T.IsReal) : L.HasStandardDensity (T.cells ∪ T.remoteMate.cells) :=
  L.hasStandardDensity_cells_union_remoteMate (hT.cells_nonempty.mono Finset.subset_union_left)

end RBCProperties

end LatinSuperCube

/-! ### Axes, door hinges, hinge volume & capacity, direct hinge theorem, and complements -/

namespace Brick

section Hinges

/-- A brick `T` is an axis when exactly one coordinate edge `T.edge i` has length `n`. -/
def IsAxis {d n : ℕ} (T : Brick d n) : Prop :=
  (Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card = 1

lemma isAxis_def {d n : ℕ} (T : Brick d n) :
    T.IsAxis = ((Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card = 1) := rfl

@[grind =]
lemma isAxis_iff {d n : ℕ} {T : Brick d n} :
    T.IsAxis ↔ (Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card = 1 := Iff.rfl

/-- Every axis brick is an `n`-brick. -/
theorem IsAxis.isNBrick {d n : ℕ} {T : Brick d n} (h : T.IsAxis) : T.IsNBrick := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦ T.edge j = n :=
    hi ▸ Finset.mem_singleton_self i
  exact ⟨i, (Finset.mem_filter.mp hmem).2⟩

/-- No axis brick is an `n^2`-brick. -/
theorem IsAxis.not_isNSqBrick {d n : ℕ} {T : Brick d n} (h : T.IsAxis) : ¬ T.IsNSqBrick := by
  rw [isNSqBrick_iff, isAxis_iff.mp h]; omega

/-- A brick is an axis if and only if it is an `n`-brick and not an `n^2`-brick. -/
theorem isAxis_iff_isNBrick_and_not_isNSqBrick {d n : ℕ} {T : Brick d n} :
    T.IsAxis ↔ T.IsNBrick ∧ ¬ T.IsNSqBrick := by
  have hpos : (0 < (Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card) ↔ T.IsNBrick := by
    rw [Finset.card_pos, isNBrick_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  rw [isAxis_iff, isNSqBrick_iff, ← hpos]
  omega

/-- Cell set of the hinge formed from `T : Brick 3 n` along axes `i₁` and `i₂`:
`T.cells ∪ (T.flip {i₁}).cells ∪ (T.flip {i₁, i₂}).cells ∪ T.remoteMate.cells`. -/
def hingeCellsOfAxes {n : ℕ} (T : Brick 3 n) (i₁ i₂ : Fin 3) : Finset (Fin 3 → Fin n) :=
  T.cells ∪ (T.flip {i₁}).cells ∪ (T.flip {i₁, i₂}).cells ∪ T.remoteMate.cells

lemma hingeCellsOfAxes_def {n : ℕ} (T : Brick 3 n) (i₁ i₂ : Fin 3) :
    T.hingeCellsOfAxes i₁ i₂ =
      T.cells ∪ (T.flip {i₁}).cells ∪ (T.flip {i₁, i₂}).cells ∪ T.remoteMate.cells := rfl

/-- Cell set of the canonical door hinge `T_0 ∪ T_{1b} ∪ T_{2bc} ∪ T_3`
(`T.hingeCellsOfAxes 1 2`). -/
def hingeCells {n : ℕ} (T : Brick 3 n) : Finset (Fin 3 → Fin n) :=
  T.hingeCellsOfAxes 1 2

lemma hingeCells_def {n : ℕ} (T : Brick 3 n) :
    T.hingeCells = T.hingeCellsOfAxes 1 2 := rfl

/-- Axis brick `(T.flip {1}).spanAxis 2` (`T_{1b} ∪ T_{2bc}`) of the canonical hinge of `T`. -/
def hingeAxisBrick {n : ℕ} (T : Brick 3 n) : Brick 3 n :=
  (T.flip {1}).spanAxis 2

lemma hingeAxisBrick_def {n : ℕ} (T : Brick 3 n) :
    T.hingeAxisBrick = (T.flip {1}).spanAxis 2 := rfl

private lemma auxiliary_two_flip_one {n : ℕ} (T : Brick 3 n) :
    (T.flip {1}).auxiliary 2 = T.flip {1, 2} := by
  rw [auxiliary_def, flip_flip]
  exact congrArg T.flip (by decide)

private lemma auxiliary_zero_remoteMate {n : ℕ} (T : Brick 3 n) :
    T.remoteMate.auxiliary 0 = T.flip {1, 2} := by
  rw [remoteMate_def, auxiliary_def, flip_flip]
  exact congrArg T.flip (by decide)

/-- The cell set of `T.hingeAxisBrick` is `(T.flip {1}).cells ∪ (T.flip {1, 2}).cells`. -/
theorem cells_hingeAxisBrick {n : ℕ} (T : Brick 3 n) :
    T.hingeAxisBrick.cells = (T.flip {1}).cells ∪ (T.flip {1, 2}).cells := by
  rw [hingeAxisBrick_def, ← auxiliary_two_flip_one, (T.flip {1}).cells_union_auxiliary 2]

/-- When `T : Brick 3 n` is a real brick, `T.hingeAxisBrick` is an axis (`IsAxis`). -/
theorem IsReal.isAxis_hingeAxisBrick {n : ℕ} {T : Brick 3 n} (hT : T.IsReal) :
    T.hingeAxisBrick.IsAxis := by
  rw [isAxis_iff]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ T.hingeAxisBrick.edge i = n) = {2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · have h0 := hT 0
      have he0 : T.hingeAxisBrick.edge 0 = T.edge 0 := by
        rw [hingeAxisBrick_def, edge_spanAxis_of_ne (T.flip {1}) (by decide : (0 : Fin 3) ≠ 2),
          edge_flip]
        simp
      change T.hingeAxisBrick.edge 0 = n ↔ (0 : Fin 3) = 2
      rw [he0]
      constructor
      · intro h; omega
      · intro h; cases h
    · have h1 := hT 1
      have he1 : T.hingeAxisBrick.edge 1 = n - T.edge 1 := by
        rw [hingeAxisBrick_def, edge_spanAxis_of_ne (T.flip {1}) (by decide : (1 : Fin 3) ≠ 2),
          edge_flip]
        simp
      change T.hingeAxisBrick.edge 1 = n ↔ (1 : Fin 3) = 2
      rw [he1]
      constructor
      · intro h; omega
      · intro h; cases h
    · simp [hingeAxisBrick_def]
    · omega
  rw [hfilt, Finset.card_singleton]

/-- The union `T.cells ∪ (T.flip {1}).cells` equals the `n`-brick `(T.spanAxis 1).cells`. -/
theorem cells_union_flip_one {n : ℕ} (T : Brick 3 n) :
    T.cells ∪ (T.flip {1}).cells = (T.spanAxis 1).cells := by
  rw [← T.auxiliary_def 1, T.cells_union_auxiliary 1]

/-- The union `T.remoteMate.cells ∪ (T.flip {1, 2}).cells` equals
`(T.remoteMate.spanAxis 0).cells`. -/
theorem cells_remoteMate_union_flip_one_two {n : ℕ} (T : Brick 3 n) :
    T.remoteMate.cells ∪ (T.flip {1, 2}).cells = (T.remoteMate.spanAxis 0).cells := by
  rw [← auxiliary_zero_remoteMate, T.remoteMate.cells_union_auxiliary 0]

/-- The two `n`-bricks `T.spanAxis 1` and `T.remoteMate.spanAxis 0` of a hinge are disjoint. -/
theorem disjoint_cells_spanAxis_remoteMate_spanAxis {n : ℕ} (T : Brick 3 n) :
    Disjoint (T.spanAxis 1).cells (T.remoteMate.spanAxis 0).cells :=
  Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h1 := (mem_sides_spanAxis_iff.mp (mem_cells_iff.mp hx₁ 2)) (by decide)
    have h2 := (mem_sides_spanAxis_iff.mp (mem_cells_iff.mp hx₂ 2)) (by decide)
    rw [sides_remoteMate, Finset.mem_compl] at h2
    exact h2 h1

/-- `T.hingeCells` decomposes as the union of `(T.spanAxis 1).cells` and
`(T.remoteMate.spanAxis 0).cells`. -/
theorem hingeCells_eq_spanAxis_union {n : ℕ} (T : Brick 3 n) :
    T.hingeCells = (T.spanAxis 1).cells ∪ (T.remoteMate.spanAxis 0).cells := by
  rw [hingeCells_def, hingeCellsOfAxes_def, ← cells_union_flip_one,
    ← cells_remoteMate_union_flip_one_two]
  ac_rfl

/-- The hinge leaves `T.cells ∪ T.remoteMate.cells` are disjoint from `T.hingeAxisBrick.cells`. -/
theorem disjoint_cells_union_remoteMate_hingeAxisBrick {n : ℕ} (T : Brick 3 n) :
    Disjoint (T.cells ∪ T.remoteMate.cells) T.hingeAxisBrick.cells := by
  rw [cells_hingeAxisBrick, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right, T.remoteMate_def]
  refine ⟨⟨?_, ?_⟩,
    ⟨T.disjoint_cells_flip_of_ne (by decide), T.disjoint_cells_flip_of_ne (by decide)⟩⟩
  · simpa only [flip_empty] using T.disjoint_cells_flip_of_ne (I := ∅) (J := {1}) (by decide)
  · simpa only [flip_empty] using T.disjoint_cells_flip_of_ne (I := ∅) (J := {1, 2}) (by decide)

/-- `T.hingeCells` decomposes into the leaves `T.cells ∪ T.remoteMate.cells` and the axis
`T.hingeAxisBrick.cells`. -/
theorem hingeCells_eq_leaves_union_hingeAxisBrick {n : ℕ} (T : Brick 3 n) :
    T.hingeCells = (T.cells ∪ T.remoteMate.cells) ∪ T.hingeAxisBrick.cells := by
  rw [hingeCells_def, hingeCellsOfAxes_def, cells_hingeAxisBrick]
  ac_rfl

/-- Hinge volume identity: `|T_0 ∪ T_3| = |T_0 ∪ T_{1b}| + |T_3 ∪ T_{2bc}| - |T_{1b} ∪ T_{2bc}|`
over `ℤ`. -/
theorem card_cells_union_remoteMate_hinge {n : ℕ} (T : Brick 3 n) :
    ((T.cells ∪ T.remoteMate.cells).card : ℤ) =
      ((T.cells ∪ (T.flip {1}).cells).card : ℤ) +
        ((T.remoteMate.cells ∪ (T.flip {1, 2}).cells).card : ℤ) -
        (((T.flip {1}).cells ∪ (T.flip {1, 2}).cells).card : ℤ) := by
  have h1 : T.hingeCells.card =
      (T.cells ∪ (T.flip {1}).cells).card + (T.remoteMate.cells ∪ (T.flip {1, 2}).cells).card := by
    rw [hingeCells_eq_spanAxis_union,
      Finset.card_union_of_disjoint T.disjoint_cells_spanAxis_remoteMate_spanAxis,
      cells_union_flip_one, cells_remoteMate_union_flip_one_two]
  have h2 : T.hingeCells.card =
      (T.cells ∪ T.remoteMate.cells).card + ((T.flip {1}).cells ∪ (T.flip {1, 2}).cells).card := by
    rw [hingeCells_eq_leaves_union_hingeAxisBrick,
      Finset.card_union_of_disjoint T.disjoint_cells_union_remoteMate_hingeAxisBrick,
      cells_hingeAxisBrick]
  omega

/-- Hinge capacity identity (`n ≠ 0`) over `ℚ`: `T.rbcCapacity` expressed as the alternating sum of
volumes of the three `n`-bricks of the hinge divided by `n`. -/
theorem rbcCapacity_eq_hinge_volumes_div {n : ℕ} [NeZero n] (T : Brick 3 n) :
    (T.rbcCapacity : ℚ) =
      ((T.volume : ℚ) + ((T.flip {1}).volume : ℚ)) / (n : ℚ) +
        ((T.remoteMate.volume : ℚ) + ((T.flip {1, 2}).volume : ℚ)) / (n : ℚ) -
        (((T.flip {1}).volume : ℚ) + ((T.flip {1, 2}).volume : ℚ)) / (n : ℚ) := by
  have hd03 : Disjoint T.cells T.remoteMate.cells := T.disjoint_cells_remoteMate (by omega)
  have hd01 : Disjoint T.cells (T.flip {1}).cells := by
    simpa only [flip_empty] using T.disjoint_cells_flip_of_ne (I := ∅) (J := {1}) (by decide)
  have hd32 : Disjoint T.remoteMate.cells (T.flip {1, 2}).cells := by
    rw [remoteMate_def]; exact T.disjoint_cells_flip_of_ne (by decide)
  have hd12 : Disjoint (T.flip {1}).cells (T.flip {1, 2}).cells :=
    T.disjoint_cells_flip_of_ne (by decide)
  have hcard := T.card_cells_union_remoteMate_hinge
  rw [Finset.card_union_of_disjoint hd03, Finset.card_union_of_disjoint hd01,
    Finset.card_union_of_disjoint hd32, Finset.card_union_of_disjoint hd12,
    ← volume_def, ← volume_def, ← volume_def, ← volume_def, Nat.cast_add,
    ← T.mul_rbcCapacity_eq_volume_add] at hcard
  have hQ := congrArg (Int.cast (R := ℚ)) hcard
  push_cast at hQ
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linarith

/-- The complement of `T.hingeCells` is the hinge `(T.flip {2}).hingeCellsOfAxes 0 2`. -/
theorem compl_hingeCells_eq_hingeCellsOfAxes {n : ℕ} (T : Brick 3 n) :
    (T.hingeCells)ᶜ = (T.flip {2}).hingeCellsOfAxes 0 2 := by
  ext x
  rw [hingeCells_def, hingeCellsOfAxes_def, hingeCellsOfAxes_def]
  simp only [Finset.mem_compl, Finset.mem_union, mem_cells_three_iff,
    sides_remoteMate, mem_sides_flip_iff]
  by_cases h0 : x 0 ∈ T.sides 0 <;> by_cases h1 : x 1 ∈ T.sides 1 <;>
    by_cases h2 : x 2 ∈ T.sides 2 <;> simp [h0, h1, h2]

/-- `T.hingeCells` and its complementary hinge `(T.flip {2}).hingeCellsOfAxes 0 2` are
disjoint. -/
theorem disjoint_hingeCells_hingeCellsOfAxes_flip {n : ℕ} (T : Brick 3 n) :
    Disjoint T.hingeCells ((T.flip {2}).hingeCellsOfAxes 0 2) := by
  rw [← T.compl_hingeCells_eq_hingeCellsOfAxes]
  exact disjoint_compl_right

/-- The chessboard `Fin 3 → Fin n` decomposes into two disjoint hinges `T.hingeCells` and
`(T.flip {2}).hingeCellsOfAxes 0 2`. -/
theorem hingeCells_union_hingeCellsOfAxes_flip {n : ℕ} (T : Brick 3 n) :
    T.hingeCells ∪ (T.flip {2}).hingeCellsOfAxes 0 2 = Finset.univ := by
  rw [← T.compl_hingeCells_eq_hingeCellsOfAxes]
  exact Finset.union_compl T.hingeCells

/-- Axis brick `((T.flip {2}).flip {0}).spanAxis 2` of the complementary hinge
`(T.flip {2}).hingeCellsOfAxes 0 2`. -/
def complHingeAxisBrick {n : ℕ} (T : Brick 3 n) : Brick 3 n :=
  ((T.flip {2}).flip {0}).spanAxis 2

lemma complHingeAxisBrick_def {n : ℕ} (T : Brick 3 n) :
    T.complHingeAxisBrick = ((T.flip {2}).flip {0}).spanAxis 2 := rfl

/-- When `T : Brick 3 n` is a real brick, `T.complHingeAxisBrick` is an axis (`IsAxis`). -/
theorem IsReal.isAxis_complHingeAxisBrick {n : ℕ} {T : Brick 3 n} (hT : T.IsReal) :
    T.complHingeAxisBrick.IsAxis := by
  rw [isAxis_iff]
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ T.complHingeAxisBrick.edge i = n) = {2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · have h0 := hT 0
      have he0 : T.complHingeAxisBrick.edge 0 = n - T.edge 0 := by
        rw [complHingeAxisBrick_def,
          edge_spanAxis_of_ne ((T.flip {2}).flip {0}) (by decide : (0 : Fin 3) ≠ 2),
          edge_flip, edge_flip]
        simp
      change T.complHingeAxisBrick.edge 0 = n ↔ (0 : Fin 3) = 2
      rw [he0]
      constructor
      · intro h; omega
      · intro h; cases h
    · have h1 := hT 1
      have he1 : T.complHingeAxisBrick.edge 1 = T.edge 1 := by
        rw [complHingeAxisBrick_def,
          edge_spanAxis_of_ne ((T.flip {2}).flip {0}) (by decide : (1 : Fin 3) ≠ 2),
          edge_flip, edge_flip]
        simp
      change T.complHingeAxisBrick.edge 1 = n ↔ (1 : Fin 3) = 2
      rw [he1]
      constructor
      · intro h; omega
      · intro h; cases h
    · simp [complHingeAxisBrick_def]
    · omega
  rw [hfilt, Finset.card_singleton]

end Hinges

end Brick

namespace LatinSuperCube

/-- Direct hinge proof that every remote brick couple `(T, T.remoteMate)` in a `3`-dimensional Latin
supercube `L` contains `n ^ 2 - (a + b + c) * n + (a * b + b * c + c * a)` rooks, obtained solely
from the `n`-brick rook counts of `T.spanAxis 1`, `T.remoteMate.spanAxis 0`, and
`T.hingeAxisBrick` without invoking the Distribution Theorem. -/
theorem card_rooks_add_remoteMate_via_hinge {n : ℕ} (L : LatinSuperCube 3 n) (T : Brick 3 n) :
    ((L.rooks ∩ T.cells).card : ℤ) + ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      (n : ℤ) ^ 2 - ((T.edge 0 : ℤ) + T.edge 1 + T.edge 2) * n +
        ((T.edge 0 : ℤ) * T.edge 1 + (T.edge 1 : ℤ) * T.edge 2 + (T.edge 2 : ℤ) * T.edge 0) := by
  have hspan1 : (L.rooks ∩ (T.spanAxis 1).cells).card = T.edge 0 * T.edge 2 := by
    rw [L.card_rooks_inter_of_edge_eq (T.edge_spanAxis_self 1), T.orthArea_spanAxis_self 1,
      orthArea_one_three]
  have hspan0 : (L.rooks ∩ (T.remoteMate.spanAxis 0).cells).card =
      (n - T.edge 1) * (n - T.edge 2) := by
    rw [L.card_rooks_inter_of_edge_eq (T.remoteMate.edge_spanAxis_self 0),
      T.remoteMate.orthArea_spanAxis_self 0, orthArea_zero_three, T.edge_remoteMate,
      T.edge_remoteMate]
  have haxis : (L.rooks ∩ T.hingeAxisBrick.cells).card = T.edge 0 * (n - T.edge 1) := by
    rw [T.hingeAxisBrick_def, L.card_rooks_inter_of_edge_eq ((T.flip {1}).edge_spanAxis_self 2),
      (T.flip {1}).orthArea_spanAxis_self 2, orthArea_two_three, T.edge_flip, T.edge_flip]
    simp
  have hpart1 : (L.rooks ∩ T.hingeCells).card =
      (L.rooks ∩ (T.spanAxis 1).cells).card + (L.rooks ∩ (T.remoteMate.spanAxis 0).cells).card := by
    rw [T.hingeCells_eq_spanAxis_union, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (T.disjoint_cells_spanAxis_remoteMate_spanAxis.mono inf_le_right inf_le_right)]
  have hpart2 : (L.rooks ∩ T.hingeCells).card =
      ((L.rooks ∩ T.cells).card + (L.rooks ∩ T.remoteMate.cells).card) +
        (L.rooks ∩ T.hingeAxisBrick.cells).card := by
    rw [T.hingeCells_eq_leaves_union_hingeAxisBrick, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (T.disjoint_cells_union_remoteMate_hingeAxisBrick.mono inf_le_right inf_le_right),
      Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
        ((T.disjoint_cells_remoteMate (by omega)).mono inf_le_right inf_le_right)]
  have hhinge : ((L.rooks ∩ T.cells).card : ℤ) + ((L.rooks ∩ T.remoteMate.cells).card : ℤ) =
      ((T.edge 0 * T.edge 2 : ℕ) : ℤ) + (((n - T.edge 1) * (n - T.edge 2) : ℕ) : ℤ) -
        ((T.edge 0 * (n - T.edge 1) : ℕ) : ℤ) := by
    rw [hspan1, hspan0] at hpart1
    rw [haxis] at hpart2
    omega
  calc ((L.rooks ∩ T.cells).card : ℤ) + ((L.rooks ∩ T.remoteMate.cells).card : ℤ)
      = (T.edge 0 : ℤ) * T.edge 2 + ((n : ℤ) - T.edge 1) * ((n : ℤ) - T.edge 2) -
          (T.edge 0 : ℤ) * ((n : ℤ) - T.edge 1) := by
        rw [hhinge]
        push_cast [Nat.cast_sub (T.edge_le 1), Nat.cast_sub (T.edge_le 2)]
        rfl
    _ = (n : ℤ) ^ 2 - ((T.edge 0 : ℤ) + T.edge 1 + T.edge 2) * n +
          ((T.edge 0 : ℤ) * T.edge 1 + (T.edge 1 : ℤ) * T.edge 2 +
            (T.edge 2 : ℤ) * T.edge 0) := by ring

/-! ### Non-vacuity benchmarks and composite-order separation witnesses -/

section Witnesses

/-- Positive `IsBalancedRBC` witness on `LatinSuperCube.cyclic 2 3` and `Brick.origin ![1, 2]`. -/
theorem isBalancedRBC_cyclic_two_three_origin :
    IsBalancedRBC (cyclic 2 3).rooks (Brick.origin (n := 3) ![1, 2]) :=
  (cyclic 2 3).isBalancedRBC (Brick.origin (n := 3) ![1, 2])

/-- Negative `IsBalancedRBC` benchmark: the empty rook set on `Fin 2 → Fin 3` is not balanced on
`Brick.origin ![2, 2]`. -/
theorem not_isBalancedRBC_empty_origin_three :
    ¬ IsBalancedRBC (∅ : Finset (Fin 2 → Fin 3)) (Brick.origin (n := 3) ![2, 2]) := by
  rw [isBalancedRBC_iff]; simp [Brick.edge_origin]

/-- Positive `IsStuffedRBC` witness on `LatinSuperCube.cyclic 3 3` and `Brick.origin ![1, 2, 1]`. -/
theorem isStuffedRBC_cyclic_three_three_origin :
    IsStuffedRBC (cyclic 3 3).rooks (Brick.origin (n := 3) ![1, 2, 1]) :=
  (cyclic 3 3).isStuffedRBC (Brick.origin (n := 3) ![1, 2, 1])

/-- Negative `IsStuffedRBC` benchmark: the empty rook set on `Fin 3 → Fin 3` is not stuffed on
`Brick.origin ![1, 1, 1]`. -/
theorem not_isStuffedRBC_empty_origin_three :
    ¬ IsStuffedRBC (∅ : Finset (Fin 3 → Fin 3)) (Brick.origin (n := 3) ![1, 1, 1]) := by
  rw [isStuffedRBC_iff, Brick.rbcCapacity_def]
  simp [Brick.edge_origin, cruseCapacity_def]

/-- Joint intended-domain witness at composite order `n = 4`: `Brick.origin (n := 4) ![2, 2, 1]` in
`LatinSuperCube.cyclic 3 4` is simultaneously visible, real, of standard rook density `1 / 4`
(showing sharpness of the prime-order hypothesis in `not_hasStandardDensity_of_prime_of_isReal`),
stuffed as an RBC, and has an axis brick `hingeAxisBrick`. -/
theorem cyclic_three_four_real_standardDensity_witness :
    let T := Brick.origin (n := 4) ![2, 2, 1]
    T.IsVisible ∧ T.IsReal ∧ (cyclic 3 4).HasStandardDensity T.cells ∧
      IsStuffedRBC (cyclic 3 4).rooks T ∧ T.hingeAxisBrick.IsAxis := by
  dsimp only
  set T : Brick 3 4 := Brick.origin (n := 4) ![2, 2, 1]
  have hReal : T.IsReal := by
    rw [Brick.isReal_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp [T]
  have hinter : (cyclic 3 4).rooks ∩ T.cells = {0} := by
    ext x
    simp only [T, Finset.mem_inter, mem_rooks_cyclic_iff, Brick.mem_cells_iff,
      Brick.mem_sides_origin_iff, Finset.mem_singleton]
    revert x; decide
  have hcard : T.cells.card = 4 := by
    rw [T.card_cells, prod_fin_three]; simp [T]
  have hStd : (cyclic 3 4).HasStandardDensity T.cells := by
    rw [hasStandardDensity_iff]
    refine ⟨hReal.cells_nonempty, ?_⟩
    rw [density_def, hinter, Finset.card_singleton, hcard]
    norm_num
  exact ⟨Brick.isVisible_origin _, hReal, hStd, (cyclic 3 4).isStuffedRBC T,
    hReal.isAxis_hingeAxisBrick⟩

/-- Joint intended-domain witness at composite order `n = 4` with nonzero deflection:
`Brick.origin (n := 4) ![1, 1, 1]` in `LatinSuperCube.cyclic 3 4` is visible, real, and satisfies
`deflection ≠ 0`. -/
theorem cyclic_three_four_real_deflection_ne_zero_witness :
    let T' := Brick.origin (n := 4) ![1, 1, 1]
    T'.IsVisible ∧ T'.IsReal ∧ (cyclic 3 4).deflection T'.cells ≠ 0 := by
  dsimp only
  set T' : Brick 3 4 := Brick.origin (n := 4) ![1, 1, 1]
  have hReal : T'.IsReal := by
    rw [Brick.isReal_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp [T']
  have hinter : (cyclic 3 4).rooks ∩ T'.cells = {0} := by
    ext x
    simp only [T', Finset.mem_inter, mem_rooks_cyclic_iff, Brick.mem_cells_iff,
      Brick.mem_sides_origin_iff, Finset.mem_singleton]
    revert x; decide
  have hvol : T'.volume = 1 := by
    rw [T'.volume_eq_prod_edge, prod_fin_three]; simp [T']
  refine ⟨Brick.isVisible_origin _, hReal, ?_⟩
  rw [deflection_cells, hvol, hinter, Finset.card_singleton]
  norm_num

end Witnesses

end LatinSuperCube

end Papers.arxiv_2208_04113

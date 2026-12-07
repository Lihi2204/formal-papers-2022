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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Nat.Choose.Sum
public import PaperLib.InformationTheory.Coding.AmalgamatedCovering
public import Papers.arxiv_2208_04113.Bricks

/-!
# Taxicab Geometry, Brick Diameter, and Sum of Rook Hamming Distances

Taxicab (`ℓ¹`) distance `taxicabDist` on `Fin d → ℤ`, Hamming brick diameter `Brick.diam`, the
alternating weighted binomial identity `∑_{k=0}^d k (-1)^k (d.choose k) = 0` for `2 ≤ d`, sphere
rook counts `LatinSuperCube.sphereRookCount`, total rook Hamming distance
`LatinSuperCube.rookDistSum`, the Distance Theorem, rook-count independence across Latin
supercubes, and remote-mate diameter duality.

## Main declarations

- `taxicabDist`, `taxicabDist_self`, `taxicabDist_eq_zero_iff`, `taxicabDist_comm`,
  `taxicabDist_triangle`, `taxicabDist_zero_natCast`, `taxicabDist_zero_pair`: taxicab distance on
  `Fin d → ℤ` and its metric and origin-ray identities.
- `Brick.diam`, `Brick.diam_two`, `Brick.diam_three`, `Brick.diam_eq_taxicabDist_edges`,
  `Brick.diam_permute`, `Brick.diam_flip`, `Brick.diam_remoteMate`,
  `Brick.diam_add_diam_remoteMate`: diameter of a Hamming brick and its behavior under coordinate
  permutations, flips, and remote mates.
- `sum_mul_neg_one_pow_choose_eq_zero`, `sum_cast_mul_neg_one_pow_choose_eq_zero`,
  `sum_mul_neg_one_pow_choose_one`: alternating weighted binomial identity for `2 ≤ d` and its
  `d = 1` sharpness check.
- `Brick.volume_flip`, `Brick.snoc`, `Brick.card_brickSphere_cells_snoc_zero`,
  `Brick.card_brickSphere_cells_snoc_succ`, `Brick.sum_mul_card_brickSphere_cells`,
  `Brick.IsReal.eq_remoteMate_cells_of_mem_parts_of_dist_eq_dim`: flipped-brick product volumes,
  dimension-step sphere volume recurrences, weighted sphere volume sums, and remote-mate uniqueness.
- `LatinSuperCube.sphereRookCount`, `LatinSuperCube.sphereRookCount_cast_eq`,
  `LatinSuperCube.rookDistSum`, `LatinSuperCube.rookDistSum_eq_sum_sphereRookCount`,
  `LatinSuperCube.rookDistSum_cast_eq_sum_div`,
  `LatinSuperCube.mul_rookDistSum_eq_sum_mul_card_brickSphere`, `LatinSuperCube.rookDistSum_eq`,
  `LatinSuperCube.exists_rookDistSum_ne_dim_one`, `LatinSuperCube.rookDistSum_eq_rookDistSum`,
  `LatinSuperCube.exists_card_rooks_inter_ne_and_rookDistSum_eq`,
  `LatinSuperCube.rookDistSum_eq_mul_diam_remoteMate`,
  `LatinSuperCube.rookDistSum_remoteMate_eq_mul_diam`: sphere rook counts, the Distance Theorem for
  real and non-real non-degenerate bricks, `d = 1` sharpness, independence from rook placement, and
  remote-mate diameter formulas.

## Source correspondence

Formalizes Section 5 ("Taxicab Geometry", items 5.1–5.2, lines 528–548) and Section 6 ("Sum of
Hamming Distances", items 6.1–6.4, lines 550–717) of Béla Jónás, *Distribution of rooks on a
chess-board representing a Latin square partitioned by a subsystem (Part 1.)*,
`arXiv:2208.04113v2`:
- Section 5 prose (lines 530–535): `taxicabDist`, `taxicabDist_self`, `taxicabDist_eq_zero_iff`,
  `taxicabDist_comm`, `taxicabDist_triangle`, `taxicabDist_zero_natCast`, `taxicabDist_zero_pair`.
- Definitions 5.1 and 5.2 (lines 537–547): `Brick.diam`, `Brick.diam_two`, `Brick.diam_three`,
  `Brick.diam_eq_taxicabDist_edges`, `Brick.diam_permute`, `Brick.diam_flip`,
  `Brick.diam_remoteMate`, `Brick.diam_add_diam_remoteMate`.
- Theorem 6.1 (`\label{theo4.1}`, lines 554–608): `sum_mul_neg_one_pow_choose_eq_zero`,
  `sum_cast_mul_neg_one_pow_choose_eq_zero`, `sum_mul_neg_one_pow_choose_one`.
- Section 6 sphere rook counts and eq. `(6.2)` (`\label{(401)}`, lines 610–628, 697–702):
  `LatinSuperCube.sphereRookCount`, `LatinSuperCube.sphereRookCount_eq_sum_flip`,
  `LatinSuperCube.sphereRookCount_cast_eq_of_nonempty`, `LatinSuperCube.sphereRookCount_cast_eq`,
  `LatinSuperCube.sphereRookCount_cast_eq_div_of_not_isReal`, `LatinSuperCube.rookDistSum`,
  `LatinSuperCube.rookDistSum_eq_sum_sphereRookCount`,
  `LatinSuperCube.rookDistSum_cast_eq_sum_div`.
- Theorem 6.2 (`\label{(402)}`, lines 629–702):
  `Brick.volume_flip`, `Brick.snoc`, `Brick.card_brickSphere_cells_snoc_zero`,
  `Brick.card_brickSphere_cells_snoc_succ`, `Brick.sum_mul_card_brickSphere_cells`,
  `LatinSuperCube.mul_rookDistSum_eq_sum_mul_card_brickSphere`, `LatinSuperCube.rookDistSum_eq`,
  `LatinSuperCube.rookDistSum_two`, `LatinSuperCube.rookDistSum_three`,
  `LatinSuperCube.exists_rookDistSum_ne_dim_one`.
- Corollary 6.3 (lines 704–706): `LatinSuperCube.rookDistSum_eq_rookDistSum`,
  `LatinSuperCube.exists_card_rooks_inter_ne_and_rookDistSum_eq`.
- Corollary 6.4 (`\label{(405)}`, lines 708–716):
  `Brick.IsReal.eq_remoteMate_cells_of_mem_parts_of_dist_eq_dim`,
  `LatinSuperCube.rookDistSum_eq_mul_diam_remoteMate`,
  `LatinSuperCube.rookDistSum_remoteMate_eq_mul_diam`,
  `LatinSuperCube.rookDistSum_add_rookDistSum_remoteMate`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04113

/-! ### Section 5: Taxicab geometry and Hamming brick diameter -/

section TaxicabGeometry
variable {d : ℕ}

/-- Taxicab (`ℓ¹`) distance `∑ i : Fin d, (p i - q i).natAbs` between integer lattice points
`p, q : Fin d → ℤ`. -/
def taxicabDist (p q : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (p i - q i).natAbs

lemma taxicabDist_def (p q : Fin d → ℤ) :
    taxicabDist p q = ∑ i : Fin d, (p i - q i).natAbs := rfl

@[simp]
theorem taxicabDist_self (p : Fin d → ℤ) : taxicabDist p p = 0 := by
  simp [taxicabDist_def]

/-- The taxicab distance between `p` and `q` is `0` if and only if `p = q`. -/
@[grind =]
theorem taxicabDist_eq_zero_iff {p q : Fin d → ℤ} : taxicabDist p q = 0 ↔ p = q := by
  rw [taxicabDist_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h]⟩

/-- Taxicab distance on `Fin d → ℤ` is symmetric. -/
theorem taxicabDist_comm (p q : Fin d → ℤ) : taxicabDist p q = taxicabDist q p := by
  rw [taxicabDist_def, taxicabDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Taxicab distance on `Fin d → ℤ` satisfies the triangle inequality. -/
theorem taxicabDist_triangle (p q r : Fin d → ℤ) :
    taxicabDist p r ≤ taxicabDist p q + taxicabDist q r := by
  rw [taxicabDist_def, taxicabDist_def, taxicabDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : p i - r i = (p i - q i) + (q i - r i) := by ring
  rw [hsub]
  exact Int.natAbs_add_le _ _

/-- The taxicab distance from the origin `0` to `(e_1, ..., e_d)` with `e : Fin d → ℕ` equals
`∑ i : Fin d, e i`. -/
theorem taxicabDist_zero_natCast (e : Fin d → ℕ) :
    taxicabDist 0 (fun i ↦ (e i : ℤ)) = ∑ i : Fin d, e i := by
  simp [taxicabDist_def]

/-- In dimension `2`, the taxicab distance from the origin `0` to `(r, c)` with `r, c : ℕ` equals
`r + c`. -/
theorem taxicabDist_zero_pair (r c : ℕ) : taxicabDist 0 ![(r : ℤ), (c : ℤ)] = r + c := by
  have h : (fun i : Fin 2 ↦ ((![r, c] i : ℕ) : ℤ)) = ![(r : ℤ), (c : ℤ)] := by
    ext i; fin_cases i <;> rfl
  simpa [Fin.sum_univ_two, h] using taxicabDist_zero_natCast ![r, c]

/-- The `ℓ¹` distance on `PiLp 1 (fun _ : Fin d ↦ ℝ)` between real-embedded lattice points
equals `(taxicabDist p q : ℝ)`. -/
theorem dist_toLp_one_eq_taxicabDist (p q : Fin d → ℤ) :
    dist (WithLp.toLp 1 (fun i : Fin d ↦ (p i : ℝ)))
      (WithLp.toLp 1 (fun i : Fin d ↦ (q i : ℝ))) = (taxicabDist p q : ℝ) := by
  rw [PiLp.dist_eq_sum (by norm_num), taxicabDist_def, Nat.cast_sum]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.dist_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_sub, ← Int.cast_abs]
  exact congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs (p i - q i))

/-- On natural-number vectors `u, v : Fin d → ℕ`, `taxicabDist` agrees definitionally with
`InformationTheory.manhattanDist`. -/
theorem taxicabDist_natCast_eq_manhattanDist (u v : Fin d → ℕ) :
    taxicabDist (fun i ↦ (u i : ℤ)) (fun i ↦ (v i : ℤ)) =
      InformationTheory.manhattanDist u v := by
  rw [taxicabDist_def, InformationTheory.manhattanDist_def]

end TaxicabGeometry

namespace Brick

section Diameter
variable {d n : ℕ}

/-- Diameter `∑ i : Fin d, T.edge i` of a Hamming brick `T : Brick d n`. -/
def diam (T : Brick d n) : ℕ :=
  ∑ i : Fin d, T.edge i

lemma diam_def (T : Brick d n) : T.diam = ∑ i : Fin d, T.edge i := rfl

/-- The diameter of a `2`-dimensional brick `T : Brick 2 n` is `T.edge 0 + T.edge 1`. -/
theorem diam_two (T : Brick 2 n) : T.diam = T.edge 0 + T.edge 1 :=
  Fin.sum_univ_two T.edge

/-- The diameter of a `3`-dimensional brick `T : Brick 3 n` is `T.edge 0 + T.edge 1 + T.edge 2`. -/
theorem diam_three (T : Brick 3 n) : T.diam = T.edge 0 + T.edge 1 + T.edge 2 :=
  Fin.sum_univ_three T.edge

/-- The diameter of `T` equals the taxicab distance from the origin `0` to its edge-length vector
`fun i ↦ (T.edge i : ℤ)`. -/
theorem diam_eq_taxicabDist_edges (T : Brick d n) :
    T.diam = taxicabDist 0 (fun i ↦ (T.edge i : ℤ)) :=
  (taxicabDist_zero_natCast T.edge).symm

@[simp]
theorem diam_permute (σ : Fin d → Equiv.Perm (Fin n)) (T : Brick d n) :
    (T.permute σ).diam = T.diam := by
  simp [diam_def]

/-- Diameter of the flipped brick `T.flip I` in terms of the edges of `T`. -/
theorem diam_flip (T : Brick d n) (I : Finset (Fin d)) :
    (T.flip I).diam = ∑ i : Fin d, if i ∈ I then n - T.edge i else T.edge i := by
  simp [diam_def]

/-- The diameter of the remote mate `T.remoteMate` equals `∑ i : Fin d, (n - T.edge i)`. -/
theorem diam_remoteMate (T : Brick d n) :
    T.remoteMate.diam = ∑ i : Fin d, (n - T.edge i) := by
  simp [diam_def]

/-- The diameters of a brick `T` and its remote mate `T.remoteMate` sum to `d * n`. -/
theorem diam_add_diam_remoteMate (T : Brick d n) :
    T.diam + T.remoteMate.diam = d * n := by
  rw [diam_def, diam_remoteMate, ← Finset.sum_add_distrib]
  have hsum : ∀ i : Fin d, T.edge i + (n - T.edge i) = n := fun i ↦
    Nat.add_sub_of_le (T.edge_le i)
  simp [hsum]

end Diameter

end Brick

/-! ### Section 6: Alternating weighted binomial identity -/

section BinomialIdentity

/-- For every `d ≥ 2`, the alternating weighted binomial sum `∑_{k=0}^d k (-1)^k (d.choose k)`
equals `0` in `ℤ`. -/
theorem sum_mul_neg_one_pow_choose_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), (k : ℤ) * (-1) ^ k * (d.choose k : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ j : ℕ, ((j + 1 : ℕ) : ℤ) * (-1) ^ (j + 1) * ((m + 2).choose (j + 1) : ℤ) =
      -((m + 2 : ℕ) : ℤ) * ((-1) ^ j * ((m + 1).choose j : ℤ)) := fun j ↦ by
    have hch : (j + 1) * (m + 2).choose (j + 1) = (m + 2) * (m + 1).choose j := by
      have h := Nat.add_one_mul_choose_eq (m + 1) j
      linarith
    have hcast : ((j + 1 : ℕ) : ℤ) * ((m + 2).choose (j + 1) : ℤ) =
        ((m + 2 : ℕ) : ℤ) * ((m + 1).choose j : ℤ) := by exact_mod_cast hch
    calc
      ((j + 1 : ℕ) : ℤ) * (-1) ^ (j + 1) * ((m + 2).choose (j + 1) : ℤ)
          = (-1) ^ (j + 1) * (((j + 1 : ℕ) : ℤ) * ((m + 2).choose (j + 1) : ℤ)) := by ring
      _ = (-1) ^ (j + 1) * (((m + 2 : ℕ) : ℤ) * ((m + 1).choose j : ℤ)) := by rw [hcast]
      _ = -((m + 2 : ℕ) : ℤ) * ((-1) ^ j * ((m + 1).choose j : ℤ)) := by rw [pow_succ]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have halt : ∑ j ∈ Finset.range (m + 2), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) = 0 := by
    have hpow := add_pow (-1 : ℤ) 1 (m + 1)
    simpa using hpow.symm
  rw [halt, mul_zero]

/-- Over any commutative ring `R`, for `d ≥ 2`, the alternating weighted binomial sum
`∑_{k=0}^d (k : R) * (-1)^k * (d.choose k : R)` equals `0`. -/
theorem sum_cast_mul_neg_one_pow_choose_eq_zero {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    ∑ k ∈ Finset.range (d + 1), (k : R) * (-1 : R) ^ k * (d.choose k : R) = 0 := by
  have h := congrArg (Int.cast (R := R)) (sum_mul_neg_one_pow_choose_eq_zero hd)
  simpa using h

/-- At `d = 1`, the alternating weighted binomial sum `∑_{k=0}^1 k (-1)^k (1.choose k)` equals
`-1`, demonstrating that the hypothesis `2 ≤ d` is sharp. -/
theorem sum_mul_neg_one_pow_choose_one :
    ∑ k ∈ Finset.range 2, (k : ℤ) * (-1) ^ k * ((1 : ℕ).choose k : ℤ) = -1 := by
  decide

end BinomialIdentity

/-! ### Sphere volumes, dimension-step recurrences, and weighted sphere volume sum -/

private lemma sum_cellSetDist_eq_sum_mul_card_inter_brickSphere {d n : ℕ}
    (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) (S : Finset (Fin d → Fin n)) :
    ∑ x ∈ S, cellSetDist X hX x =
      ∑ k ∈ Finset.range (d + 1), k * (S ∩ brickSphere X hX k).card := by
  have hunion : (Finset.range (d + 1)).biUnion (fun k ↦ S ∩ brickSphere X hX k) = S := by
    rw [← Finset.inter_biUnion, biUnion_range_brickSphere X hX, Finset.inter_univ]
  have hdisj : ( ↑(Finset.range (d + 1)) : Set ℕ).PairwiseDisjoint
      (fun k ↦ S ∩ brickSphere X hX k) :=
    fun _ _ _ _ hne ↦ (disjoint_brickSphere_of_ne X hX hne).mono inf_le_right inf_le_right
  conv_lhs => rw [← hunion]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ x ∈ S ∩ brickSphere X hX k, cellSetDist X hX x = k := fun x hx ↦
    mem_brickSphere_iff.mp (Finset.mem_inter.mp hx).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

namespace Brick

section SphereVolumes
variable {d n : ℕ}

/-- The volume of the flipped brick `T.flip I` equals
`(∏ i ∈ I, (n - T.edge i)) * (∏ j ∈ Iᶜ, T.edge j)`. -/
theorem volume_flip (T : Brick d n) (I : Finset (Fin d)) :
    (T.flip I).volume = (∏ i ∈ I, (n - T.edge i)) * ∏ j ∈ Iᶜ, T.edge j := by
  rw [volume_eq_prod_edge]
  simp_rw [edge_flip]
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

/-- Extend a `d`-dimensional brick `T : Brick d n` to `Brick (d + 1) n` by appending `S` along the
last coordinate axis `Fin.last d`. -/
def snoc (T : Brick d n) (S : Finset (Fin n)) : Brick (d + 1) n :=
  ⟨Fin.snoc T.sides S⟩

lemma snoc_def (T : Brick d n) (S : Finset (Fin n)) :
    T.snoc S = ⟨Fin.snoc T.sides S⟩ := rfl

@[simp, grind =]
lemma sides_snoc_castSucc (T : Brick d n) (S : Finset (Fin n)) (i : Fin d) :
    (T.snoc S).sides i.castSucc = T.sides i := by
  simp [snoc_def]

@[simp, grind =]
lemma sides_snoc_last (T : Brick d n) (S : Finset (Fin n)) :
    (T.snoc S).sides (Fin.last d) = S := by
  simp [snoc_def]

@[simp]
theorem edge_snoc_castSucc (T : Brick d n) (S : Finset (Fin n)) (i : Fin d) :
    (T.snoc S).edge i.castSucc = T.edge i := by
  simp [edge_def]

@[simp]
theorem edge_snoc_last (T : Brick d n) (S : Finset (Fin n)) :
    (T.snoc S).edge (Fin.last d) = S.card := by
  simp [edge_def]

/-- If `T.cells` and `S` are nonempty, then `(T.snoc S).cells` is nonempty. -/
theorem cells_snoc_nonempty {T : Brick d n} (hT : T.cells.Nonempty) {S : Finset (Fin n)}
    (hS : S.Nonempty) : (T.snoc S).cells.Nonempty := by
  refine cells_nonempty_iff.mpr ( Fin.lastCases ?_ fun i ↦ ?_ )
  · simpa using hS
  · simpa using cells_nonempty_iff.mp hT i

private lemma cellSetDist_cells_snoc {T : Brick d n} (hT : T.cells.Nonempty) {S : Finset (Fin n)}
    (hS : S.Nonempty) (c : Fin (d + 1) → Fin n) :
    cellSetDist (T.snoc S).cells (T.cells_snoc_nonempty hT hS) c =
      cellSetDist T.cells hT (Fin.init c) + if c (Fin.last d) ∈ S then 0 else 1 := by
  rw [(T.snoc S).cellSetDist_cells, T.cellSetDist_cells, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  simp only [sides_snoc_castSucc, sides_snoc_last, Fin.init_def]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i.castSucc ∈ T.sides i <;> simp [hi]
  · by_cases hlast : c (Fin.last d) ∈ S <;> simp [hlast]

/-- Radius-`0` sphere volume of `T.snoc S` equals `S.card * |S_0(T)|`. -/
theorem card_brickSphere_cells_snoc_zero {T : Brick d n} (hT : T.cells.Nonempty)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (brickSphere (T.snoc S).cells (T.cells_snoc_nonempty hT hS) 0).card =
      S.card * (brickSphere T.cells hT 0).card := by
  rw [brickSphere_zero, brickSphere_zero, card_cells, card_cells, Fin.prod_univ_castSucc]
  simp [Nat.mul_comm]

/-- Dimension-step recurrence for Hamming sphere volumes around `T.snoc S`:
`|S_{k+1}(T.snoc S)| = |S| * |S_{k+1}(T)| + (n - |S|) * |S_k(T)|`. -/
theorem card_brickSphere_cells_snoc_succ {T : Brick d n} (hT : T.cells.Nonempty)
    {S : Finset (Fin n)} (hS : S.Nonempty) (k : ℕ) :
    (brickSphere (T.snoc S).cells (T.cells_snoc_nonempty hT hS) (k + 1)).card =
      S.card * (brickSphere T.cells hT (k + 1)).card +
        (n - S.card) * (brickSphere T.cells hT k).card := by
  let snocPair : Fin n × (Fin d → Fin n) → Fin (d + 1) → Fin n := fun p ↦ Fin.snoc p.2 p.1
  have hsnoc_inj : Function.Injective snocPair := fun p₁ p₂ h ↦ by
    have h1 : p₁.1 = p₂.1 := by
      simpa [snocPair] using congrFun h (Fin.last d)
    have h2 : p₁.2 = p₂.2 := funext fun i ↦ by
      simpa [snocPair] using congrFun h i.castSucc
    exact Prod.ext h1 h2
  let f : Fin n × (Fin d → Fin n) ↪ (Fin (d + 1) → Fin n) := ⟨snocPair, hsnoc_inj⟩
  let A : Finset (Fin (d + 1) → Fin n) := (S ×ˢ brickSphere T.cells hT (k + 1)).map f
  let B : Finset (Fin (d + 1) → Fin n) := (Sᶜ ×ˢ brickSphere T.cells hT k).map f
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun c hcA hcB ↦ by
    obtain ⟨⟨a, u⟩, ha, rfl⟩ := Finset.mem_map.mp hcA
    obtain ⟨⟨b, v⟩, hb, hbv⟩ := Finset.mem_map.mp hcB
    have hab : b = a := by simpa [f, snocPair] using congrFun hbv (Fin.last d)
    exact (Finset.mem_compl.mp (Finset.mem_product.mp hb).1) (hab ▸ (Finset.mem_product.mp ha).1)
  have heq : brickSphere (T.snoc S).cells (T.cells_snoc_nonempty hT hS) (k + 1) = A ∪ B := by
    ext c
    simp only [mem_brickSphere_iff, cellSetDist_cells_snoc hT hS c, Finset.mem_union, A, B,
      Finset.mem_map, Finset.mem_product, Finset.mem_compl, mem_brickSphere_iff, Prod.exists]
    constructor
    · intro hdist
      by_cases hcS : c (Fin.last d) ∈ S
      · simp only [hcS, ↓reduceIte, add_zero] at hdist
        exact Or.inl ⟨c (Fin.last d), Fin.init c, ⟨hcS, hdist⟩, Fin.snoc_init_self c⟩
      · simp only [hcS, ↓reduceIte] at hdist
        exact Or.inr ⟨c (Fin.last d), Fin.init c, ⟨hcS, by omega⟩, Fin.snoc_init_self c⟩
    · rintro (⟨a, u, ⟨ha, hu⟩, rfl⟩ | ⟨b, v, ⟨hb, hv⟩, rfl⟩)
      · simp [f, snocPair, Fin.init_snoc, ha, hu]
      · simp [f, snocPair, Fin.init_snoc, hb, hv]
  rw [heq, Finset.card_union_of_disjoint hdisj]
  simp [A, B, Finset.card_compl]

/-- Weighted sum of Hamming sphere volumes around any nonempty brick `T`:
`∑_{k=0}^d k * |S_k(T)| = n ^ (d - 1) * ∑ i : Fin d, (n - T.edge i)`. -/
theorem sum_mul_card_brickSphere_cells (T : Brick d n) (hT : T.cells.Nonempty) :
    ∑ k ∈ Finset.range (d + 1), k * (brickSphere T.cells hT k).card =
      n ^ (d - 1) * ∑ i : Fin d, (n - T.edge i) := by
  have hpart := sum_cellSetDist_eq_sum_mul_card_inter_brickSphere T.cells hT Finset.univ
  simp only [Finset.univ_inter] at hpart
  rw [← hpart]
  simp_rw [T.cellSetDist_cells hT, Finset.card_filter]
  rw [Finset.sum_comm]
  have haxis : ∀ i : Fin d,
      (∑ c : Fin d → Fin n, if c i ∉ T.sides i then 1 else 0) =
        n ^ (d - 1) * (n - T.edge i) := fun i ↦ by
    rw [← Finset.card_filter]
    have hbi : (Finset.univ.filter fun c : Fin d → Fin n ↦ c i ∉ T.sides i) =
        (T.sides i)ᶜ.biUnion (chessSubspace d n i) := by
      ext c
      simp
    rw [hbi, Finset.card_biUnion
      (fun j₁ _ j₂ _ hne ↦ disjoint_chessSubspace_of_ne i hne)]
    simp [Finset.card_compl, card_sides, Nat.mul_comm]
  simp_rw [haxis, ← Finset.mul_sum]

/-- For a real brick `T`, `T.remoteMate.cells` is the unique part of `T.finpartition` at minimum
Hamming distance `d` from `T.cells`. -/
theorem IsReal.eq_remoteMate_cells_of_mem_parts_of_dist_eq_dim {T : Brick d n} (hT : T.IsReal)
    {U : Finset (Fin d → Fin n)} (hU : U ∈ (T.finpartition hT.cells_nonempty).parts)
    (hU_ne : U.Nonempty) (hdist : cellSetPairDist T.cells U hT.cells_nonempty hU_ne = d) :
    U = T.remoteMate.cells := by
  obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp (T.parts_finpartition hT.cells_nonempty ▸ hU)
  rw [T.cellSetPairDist_cells_flip hT.cells_nonempty hU_ne] at hdist
  have hI : I = Finset.univ := Finset.eq_univ_of_card I (hdist.trans (Fintype.card_fin d).symm)
  rw [hI, ← T.remoteMate_def]

end SphereVolumes

end Brick

/-! ### Sphere rook counts, Distance Theorem, and remote-mate diameter corollaries -/

namespace LatinSuperCube

section RookDistances
variable {d n : ℕ}

/-- Number of rooks `(L.rooks ∩ brickSphere T.cells hT k).card` of `L` lying in the Hamming sphere
`S_k(T)` of radius `k` around a nonempty brick `T`. -/
def sphereRookCount (L : LatinSuperCube d n) (T : Brick d n) (hT : T.cells.Nonempty) (k : ℕ) : ℕ :=
  (L.rooks ∩ brickSphere T.cells hT k).card

lemma sphereRookCount_def (L : LatinSuperCube d n) (T : Brick d n) (hT : T.cells.Nonempty)
    (k : ℕ) : L.sphereRookCount T hT k = (L.rooks ∩ brickSphere T.cells hT k).card := rfl

@[simp]
theorem sphereRookCount_zero (L : LatinSuperCube d n) (T : Brick d n) (hT : T.cells.Nonempty) :
    L.sphereRookCount T hT 0 = (L.rooks ∩ T.cells).card := by
  simp [sphereRookCount_def]

/-- For `k > d`, the Hamming sphere `S_k(T)` contains `0` rooks of `L`. -/
theorem sphereRookCount_eq_zero_of_gt (L : LatinSuperCube d n) (T : Brick d n)
    (hT : T.cells.Nonempty) {k : ℕ} (hk : d < k) : L.sphereRookCount T hT k = 0 := by
  simp [sphereRookCount_def, brickSphere_eq_empty_of_gt T.cells hT hk]

/-- The rook count in `S_k(T)` equals the sum of rook counts across the flipped bricks `T.flip I`
for `I ∈ T.properAxes.powersetCard k`. -/
theorem sphereRookCount_eq_sum_flip (L : LatinSuperCube d n) (T : Brick d n)
    (hT : T.cells.Nonempty) (k : ℕ) :
    L.sphereRookCount T hT k =
      ∑ I ∈ T.properAxes.powersetCard k, (L.rooks ∩ (T.flip I).cells).card := by
  rw [sphereRookCount_def, T.brickSphere_cells_eq_biUnion_flip hT k, Finset.inter_biUnion,
    Finset.card_biUnion (fun I _ J _ hne ↦
      (T.disjoint_cells_flip_of_ne hne).mono inf_le_right inf_le_right)]

/-- Summing `L.sphereRookCount T hT k` over `k ∈ Finset.range (d + 1)` recovers `n ^ (d - 1)`. -/
theorem sum_sphereRookCount (L : LatinSuperCube d n) (T : Brick d n) (hT : T.cells.Nonempty) :
    ∑ k ∈ Finset.range (d + 1), L.sphereRookCount T hT k = n ^ (d - 1) := by
  have hunion : (Finset.range (d + 1)).biUnion
      (fun k ↦ L.rooks ∩ brickSphere T.cells hT k) = L.rooks := by
    rw [← Finset.inter_biUnion, biUnion_range_brickSphere T.cells hT, Finset.inter_univ]
  have hdisj : (↑(Finset.range (d + 1)) : Set ℕ).PairwiseDisjoint
      (fun k ↦ L.rooks ∩ brickSphere T.cells hT k) :=
    fun _ _ _ _ hne ↦
      (disjoint_brickSphere_of_ne T.cells hT hne).mono inf_le_right inf_le_right
  simp_rw [sphereRookCount_def]
  rw [← Finset.card_biUnion hdisj, hunion, L.card_rooks]

/-- Over `ℚ` (`n ≠ 0`), for any nonempty brick `T`, the rook count in `S_k(T)` satisfies
`s_k = V(S_k(T)) / n - (T.properAxes.card.choose k) * (-1)^k * L.deflection T.cells`. -/
theorem sphereRookCount_cast_eq_properAxes [NeZero n] (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.cells.Nonempty) (k : ℕ) :
    (L.sphereRookCount T hT k : ℚ) =
      ((brickSphere T.cells hT k).card : ℚ) / (n : ℚ) -
        (T.properAxes.card.choose k : ℚ) * (-1 : ℚ) ^ k * L.deflection T.cells := by
  rw [L.sphereRookCount_eq_sum_flip T hT k, Nat.cast_sum]
  have hterm : ∀ I ∈ T.properAxes.powersetCard k,
      ((L.rooks ∩ (T.flip I).cells).card : ℚ) =
        ((T.flip I).volume : ℚ) / (n : ℚ) - (-1 : ℚ) ^ k * L.deflection T.cells := fun I hI ↦ by
    rw [L.card_rooks_inter_flip_eq_sub_deflection T I, (Finset.mem_powersetCard.mp hI).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Nat.cast_sum,
    ← T.card_brickSphere_cells hT k, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  ring

/-- Over `ℚ` (`n ≠ 0`), for any nonempty brick `T`, the rook count in `S_k(T)` satisfies
`s_k = V(S_k(T)) / n - (d.choose k) * (-1)^k * L.deflection T.cells`. -/
theorem sphereRookCount_cast_eq_of_nonempty [NeZero n] (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.cells.Nonempty) (k : ℕ) :
    (L.sphereRookCount T hT k : ℚ) =
      ((brickSphere T.cells hT k).card : ℚ) / (n : ℚ) -
        (d.choose k : ℚ) * (-1 : ℚ) ^ k * L.deflection T.cells := by
  rw [L.sphereRookCount_cast_eq_properAxes hT k]
  by_cases hR : T.IsReal
  · rw [Brick.properAxes_eq_univ_of_isReal hR, Finset.card_univ, Fintype.card_fin]
  · have hN : T.IsNBrick :=
      (Brick.isNBrick_iff_not_isReal (Brick.cells_nonempty_iff.mp hT)).mpr hR
    rw [L.deflection_eq_zero_of_isNBrick hN]
    ring

/-- Over `ℚ` (`n ≠ 0`), for a real brick `T`, the rook count in `S_k(T)` satisfies
`s_k = V(S_k(T)) / n - (d.choose k) * (-1)^k * L.deflection T.cells`. -/
theorem sphereRookCount_cast_eq [NeZero n] (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.IsReal) (k : ℕ) :
    (L.sphereRookCount T hT.cells_nonempty k : ℚ) =
      ((brickSphere T.cells hT.cells_nonempty k).card : ℚ) / (n : ℚ) -
        (d.choose k : ℚ) * (-1 : ℚ) ^ k * L.deflection T.cells :=
  L.sphereRookCount_cast_eq_of_nonempty hT.cells_nonempty k

/-- Over `ℚ` (`n ≠ 0`), for a nonempty non-real brick `T`, the rook count in `S_k(T)` equals
`V(S_k(T)) / n`. -/
theorem sphereRookCount_cast_eq_div_of_not_isReal [NeZero n] (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.cells.Nonempty) (hNR : ¬ T.IsReal) (k : ℕ) :
    (L.sphereRookCount T hT k : ℚ) = ((brickSphere T.cells hT k).card : ℚ) / (n : ℚ) := by
  have hN : T.IsNBrick := (Brick.isNBrick_iff_not_isReal (Brick.cells_nonempty_iff.mp hT)).mpr hNR
  rw [L.sphereRookCount_cast_eq_of_nonempty hT k, L.deflection_eq_zero_of_isNBrick hN]
  ring

/-- Sum `∑ x ∈ L.rooks, cellSetDist T.cells hT x` of Hamming distances of all rooks of `L` from a
nonempty brick `T`. -/
def rookDistSum (L : LatinSuperCube d n) (T : Brick d n) (hT : T.cells.Nonempty) : ℕ :=
  ∑ x ∈ L.rooks, cellSetDist T.cells hT x

lemma rookDistSum_def (L : LatinSuperCube d n) (T : Brick d n) (hT : T.cells.Nonempty) :
    L.rookDistSum T hT = ∑ x ∈ L.rooks, cellSetDist T.cells hT x := rfl

/-- Decomposing `L.rookDistSum T hT` across Hamming spheres gives
`∑_{k=0}^d k * L.sphereRookCount T hT k`. -/
theorem rookDistSum_eq_sum_sphereRookCount (L : LatinSuperCube d n) (T : Brick d n)
    (hT : T.cells.Nonempty) :
    L.rookDistSum T hT = ∑ k ∈ Finset.range (d + 1), k * L.sphereRookCount T hT k :=
  sum_cellSetDist_eq_sum_mul_card_inter_brickSphere T.cells hT L.rooks

/-- For `2 ≤ d` and `n ≠ 0`, the total rook Hamming distance from any nonempty brick `T` satisfies
`(L.rookDistSum T hT : ℚ) = ∑_{k=0}^d k * (|S_k(T)| / n)`. -/
theorem rookDistSum_cast_eq_sum_div (hd : 2 ≤ d) [NeZero n] (L : LatinSuperCube d n)
    (T : Brick d n) (hT : T.cells.Nonempty) :
    (L.rookDistSum T hT : ℚ) =
      ∑ k ∈ Finset.range (d + 1), (k : ℚ) * (((brickSphere T.cells hT k).card : ℚ) / (n : ℚ)) := by
  rw [L.rookDistSum_eq_sum_sphereRookCount T hT, Nat.cast_sum]
  simp_rw [Nat.cast_mul, L.sphereRookCount_cast_eq_of_nonempty hT, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hcancel : (∑ k ∈ Finset.range (d + 1),
      (k : ℚ) * ((d.choose k : ℚ) * (-1 : ℚ) ^ k * L.deflection T.cells)) = 0 := by
    have hrew : (∑ k ∈ Finset.range (d + 1),
        (k : ℚ) * ((d.choose k : ℚ) * (-1 : ℚ) ^ k * L.deflection T.cells)) =
      L.deflection T.cells *
        ∑ k ∈ Finset.range (d + 1), (k : ℚ) * (-1 : ℚ) ^ k * (d.choose k : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, sum_cast_mul_neg_one_pow_choose_eq_zero hd, mul_zero]
  rw [hcancel, sub_zero]

/-- For `2 ≤ d`, multiplying `L.rookDistSum T hT` by `n` gives the weighted sphere volume sum
`∑_{k=0}^d k * |S_k(T)|`. -/
theorem mul_rookDistSum_eq_sum_mul_card_brickSphere (hd : 2 ≤ d) (L : LatinSuperCube d n)
    (T : Brick d n) (hT : T.cells.Nonempty) :
    n * L.rookDistSum T hT = ∑ k ∈ Finset.range (d + 1), k * (brickSphere T.cells hT k).card := by
  have hn_pos : 0 < n := (hT.choose ⟨0, by omega⟩).pos
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, L.rookDistSum_cast_eq_sum_div hd T hT, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  field_simp

/-- **Distance Theorem**: for `2 ≤ d`, any Latin supercube `L : LatinSuperCube d n`, and any
nonempty brick `T : Brick d n` (whether real or an `n`-brick), the sum of Hamming distances of all
rooks of `L` from `T` equals `n ^ (d - 2) * ∑ i : Fin d, (n - T.edge i)`. -/
theorem rookDistSum_eq (hd : 2 ≤ d) (L : LatinSuperCube d n) (T : Brick d n)
    (hT : T.cells.Nonempty) :
    L.rookDistSum T hT = n ^ (d - 2) * ∑ i : Fin d, (n - T.edge i) := by
  have hn_pos : 0 < n := (hT.choose ⟨0, by omega⟩).pos
  apply Nat.mul_left_cancel hn_pos
  have hpow : n * n ^ (d - 2) = n ^ (d - 1) := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    rw [h1, pow_succ']
  rw [L.mul_rookDistSum_eq_sum_mul_card_brickSphere hd T hT,
    T.sum_mul_card_brickSphere_cells hT, ← mul_assoc, hpow]

/-- In dimension `d = 2`, the sum of rook Hamming distances from any nonempty brick `T` equals
`(n - T.edge 0) + (n - T.edge 1)`. -/
theorem rookDistSum_two (L : LatinSuperCube 2 n) (T : Brick 2 n) (hT : T.cells.Nonempty) :
    L.rookDistSum T hT = (n - T.edge 0) + (n - T.edge 1) := by
  simpa [Fin.sum_univ_two] using L.rookDistSum_eq (by decide) T hT

/-- In dimension `d = 3`, the sum of rook Hamming distances from any nonempty brick `T` equals
`n * ((n - T.edge 0) + (n - T.edge 1) + (n - T.edge 2))`. -/
theorem rookDistSum_three (L : LatinSuperCube 3 n) (T : Brick 3 n) (hT : T.cells.Nonempty) :
    L.rookDistSum T hT = n * ((n - T.edge 0) + (n - T.edge 1) + (n - T.edge 2)) := by
  simpa [Fin.sum_univ_three] using L.rookDistSum_eq (by decide) T hT

/-- In dimension `d = 1` (with `n = 2`), there exist two Latin supercubes `L₁, L₂` and a visible
real brick `T` such that `L₁.rookDistSum` and `L₂.rookDistSum` differ, showing that `2 ≤ d` is
essential for the Distance Theorem. -/
theorem exists_rookDistSum_ne_dim_one :
    ∃ (L₁ L₂ : LatinSuperCube 1 2) (T : Brick 1 2) (hT : T.IsReal),
      T.IsVisible ∧
        L₁.rookDistSum T hT.cells_nonempty ≠ L₂.rookDistSum T hT.cells_nonempty := by
  let L₁ : LatinSuperCube 1 2 := cyclic 1 2
  let L₂ : LatinSuperCube 1 2 := L₁.permuteLayers ![Equiv.swap 0 1]
  let T : Brick 1 2 := Brick.origin (fun _ ↦ 1)
  have hT : T.IsReal := Brick.isReal_iff.mpr fun i ↦ by simp [T]
  refine ⟨L₁, L₂, T, hT, Brick.isVisible_origin _, ?_⟩
  have h1 : L₁.rookDistSum T hT.cells_nonempty = 0 := by
    have hrooks : L₁.rooks = {0} := by
      ext x
      simp only [L₁, mem_rooks_cyclic_iff, Fin.sum_univ_one, Finset.mem_singleton]
      refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by simp [hx]⟩
      rw [Subsingleton.elim i 0]
      have hx0 : ((x 0 : ℕ) : ZMod 2) = 0 := hx
      have hxval : (x 0 : ℕ) = 0 := by
        have hlt := (x 0).isLt
        have hmod := congrArg ZMod.val hx0
        simpa [ZMod.val_natCast_of_lt hlt] using hmod
      exact Fin.ext hxval
    rw [rookDistSum_def, hrooks, Finset.sum_singleton, cellSetDist_eq_zero_iff]
    simp [T]
  have h2 : L₂.rookDistSum T hT.cells_nonempty = 1 := by
    let c₁ : Fin 1 → Fin 2 := fun _ ↦ 1
    have hrooks : L₂.rooks = {c₁} := by
      ext x
      simp only [L₂, mem_rooks_permuteLayers_iff, L₁, mem_rooks_cyclic_iff, Fin.sum_univ_one,
        permuteCell_apply, Finset.mem_singleton]
      refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ by subst hx; decide⟩
      rw [Subsingleton.elim i 0]
      have h0 : x 0 = 0 ∨ x 0 = 1 := by omega
      rcases h0 with h0 | h0
      · exfalso
        simp [h0] at hx
      · simp [h0, c₁]
    rw [rookDistSum_def, hrooks, Finset.sum_singleton, T.cellSetDist_cells hT.cells_nonempty]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ c₁ i ∉ T.sides i) = Finset.univ := by
      ext i; simp [T, c₁]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  omega

/-- For `2 ≤ d`, the sum of rook Hamming distances from any nonempty brick `T` is independent of the
choice of Latin supercube `L` (and in particular independent of `(L.rooks ∩ T.cells).card`). -/
theorem rookDistSum_eq_rookDistSum (hd : 2 ≤ d) (L₁ L₂ : LatinSuperCube d n) (T : Brick d n)
    (hT : T.cells.Nonempty) :
    L₁.rookDistSum T hT = L₂.rookDistSum T hT :=
  (L₁.rookDistSum_eq hd T hT).trans (L₂.rookDistSum_eq hd T hT).symm

/-- Non-vacuity witness for rook-count independence: on `Fin 2 → Fin 2`, there exist two Latin
supercubes `L₁, L₂` and a visible real brick `T` containing different numbers of rooks of `L₁` and
`L₂` yet having equal `rookDistSum`. -/
theorem exists_card_rooks_inter_ne_and_rookDistSum_eq :
    ∃ (L₁ L₂ : LatinSuperCube 2 2) (T : Brick 2 2) (hT : T.IsReal),
      T.IsVisible ∧ (L₁.rooks ∩ T.cells).card ≠ (L₂.rooks ∩ T.cells).card ∧
        L₁.rookDistSum T hT.cells_nonempty = L₂.rookDistSum T hT.cells_nonempty := by
  let L₁ : LatinSuperCube 2 2 := cyclic 2 2
  let L₂ : LatinSuperCube 2 2 := L₁.permuteLayers ![Equiv.swap 0 1, 1]
  let T : Brick 2 2 := Brick.origin (fun _ ↦ 1)
  have hT : T.IsReal := Brick.isReal_iff.mpr fun i ↦ by simp [T]
  refine ⟨L₁, L₂, T, hT, Brick.isVisible_origin _, ?_,
    rookDistSum_eq_rookDistSum (by decide) L₁ L₂ T hT.cells_nonempty⟩
  have hmem₁ : (0 : Fin 2 → Fin 2) ∈ L₁.rooks ∩ T.cells := by
    simp [L₁, T]
  have hempty₂ : L₂.rooks ∩ T.cells = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxR, hxT⟩ := Finset.mem_inter.mp hx
    have hx0 : (x 0 : ℕ) = 0 := Nat.lt_one_iff.mp (by simpa [T] using Brick.mem_cells_iff.mp hxT 0)
    have hx1 : (x 1 : ℕ) = 0 := Nat.lt_one_iff.mp (by simpa [T] using Brick.mem_cells_iff.mp hxT 1)
    have hx0' : x 0 = 0 := Fin.ext hx0
    have hx1' : x 1 = 0 := Fin.ext hx1
    change x ∈ (L₁.permuteLayers ![Equiv.swap 0 1, 1]).rooks at hxR
    rw [mem_rooks_permuteLayers_iff] at hxR
    change permuteCell ![Equiv.swap 0 1, 1]⁻¹ x ∈ (cyclic 2 2).rooks at hxR
    rw [mem_rooks_cyclic_iff, Fin.sum_univ_two] at hxR
    simp [hx0', hx1'] at hxR
  rw [hempty₂, Finset.card_empty]
  exact Finset.card_ne_zero.mpr ⟨0, hmem₁⟩

/-- For `2 ≤ d` and a real brick `T`, the sum of rook Hamming distances from `T` equals
`n ^ (d - 2) * T.remoteMate.diam`. -/
theorem rookDistSum_eq_mul_diam_remoteMate (hd : 2 ≤ d) (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.IsReal) :
    L.rookDistSum T hT.cells_nonempty = n ^ (d - 2) * T.remoteMate.diam := by
  rw [L.rookDistSum_eq hd T hT.cells_nonempty, T.diam_remoteMate]

/-- For `2 ≤ d` and a real brick `T`, the sum of rook Hamming distances from its remote mate
`T.remoteMate` equals `n ^ (d - 2) * T.diam`. -/
theorem rookDistSum_remoteMate_eq_mul_diam (hd : 2 ≤ d) (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.IsReal) :
    L.rookDistSum T.remoteMate ((Brick.isReal_remoteMate_iff.mpr hT).cells_nonempty) =
      n ^ (d - 2) * T.diam := by
  rw [L.rookDistSum_eq_mul_diam_remoteMate hd (Brick.isReal_remoteMate_iff.mpr hT),
    T.remoteMate_remoteMate]

/-- For `2 ≤ d` and a real brick `T`, the rook distance sums from `T` and `T.remoteMate` add up to
`d * n ^ (d - 1)`. -/
theorem rookDistSum_add_rookDistSum_remoteMate (hd : 2 ≤ d) (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.IsReal) :
    L.rookDistSum T hT.cells_nonempty +
        L.rookDistSum T.remoteMate ((Brick.isReal_remoteMate_iff.mpr hT).cells_nonempty) =
      d * n ^ (d - 1) := by
  have hpow : n ^ (d - 2) * n = n ^ (d - 1) := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    rw [h1, pow_succ]
  rw [L.rookDistSum_eq_mul_diam_remoteMate hd hT, L.rookDistSum_remoteMate_eq_mul_diam hd hT,
    ← mul_add, add_comm, T.diam_add_diam_remoteMate]
  calc
    n ^ (d - 2) * (d * n) = d * (n ^ (d - 2) * n) := by ring
    _ = d * n ^ (d - 1) := by rw [hpow]

end RookDistances

end LatinSuperCube

end Papers.arxiv_2208_04113

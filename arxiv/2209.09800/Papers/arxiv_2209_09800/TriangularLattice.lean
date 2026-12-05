module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Papers.arxiv_2209_09800.Defs

/-!
# Triangular Lattices, Common-Unit-Neighbor Closure, and Lattice Uniqueness

Geometry of unit triangular lattices in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` for Jérémy
Lavollée and Konrad Swanepoel, *A tight bound for the number of edges of matchstick graphs*
(`arXiv:2209.09800`, `main.tex`), proved under standard Lean axioms.

## Main declarations

- **Triangular lattices and affine closure**: `stdTriangularLattice`, `IsTriangularLattice`,
  `LiesOnTriangularLattice`, `add_sub_mem_of_isTriangularLattice`,
  `add_intCast_smul_sub_mem_of_isTriangularLattice`.
- **Metric separation, six unit neighbors, and regular-hexagon side parallelism**:
  `norm_sq_stdTriangularLattice_vec`, `one_le_dist_of_mem_isTriangularLattice`,
  `norm_stdTriangularLattice_vec_eq_one_iff`, `ncard_unitNeighbors_of_isTriangularLattice`,
  `exists_regular_six_edgeVec_parallel_of_isTriangularLattice`,
  `exists_isRegular_hexagon_edgeVec_parallel_of_isTriangularLattice`.
- **Common-unit-neighbor closure and unit-edge lattice uniqueness**:
  `mem_of_isTriangularLattice_of_dist_eq_one`, `eq_of_subset_of_isTriangularLattice`,
  `existsUnique_isTriangularLattice_of_dist_eq_one`, `eq_of_isTriangularLattice_of_dist_eq_one`.
- **Penny-drawing bridges and equilateral triangle witness**:
  `IsMatchstickDrawing.isPennyDrawing_of_subset_isTriangularLattice`,
  `IsMatchstickDrawing.isPennyDrawing_of_liesOnTriangularLattice`,
  `IsMatchstickDrawing.isPennyGraph_of_liesOnTriangularLattice`,
  `unitTrianglePlacement`, `isPennyDrawing_top_fin_three`,
  `card_edgeFinset_top_fin_three_eq_floor`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 1 (`main.tex:60, 77`): equilateral triangle `K_3` tightness witness on the triangular
  lattice and parallelism of unit lattice edges to the sides of a regular hexagon.
- Section 1.2 (`main.tex:116–120`, Lemma `\label{latticelemma}`): `stdTriangularLattice`,
  `IsTriangularLattice`, `LiesOnTriangularLattice`, and `mem_of_isTriangularLattice_of_dist_eq_one`.
- Section 2.4 (`main.tex:220–221`): penny-drawing and penny-graph bridges for matchstick drawings
  lying on a triangular lattice.
- Section 2.5 (`main.tex:336`): uniqueness of the triangular lattice containing the endpoints of a
  unit-length edge (`eq_of_isTriangularLattice_of_dist_eq_one`,
  `existsUnique_isTriangularLattice_of_dist_eq_one`).
-/

public section

namespace Papers.arxiv_2209_09800

open Function Set SimpleGraph
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### 1. Standard and isometric triangular lattices -/

/-- The standard unit triangular lattice `{m (1, 0) + n (1/2, √3/2) | m, n ∈ ℤ}` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdTriangularLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m n : ℤ, x = (m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]}

/-- Explicit set-builder formula for `stdTriangularLattice`. -/
theorem stdTriangularLattice_def : stdTriangularLattice =
    {x | ∃ m n : ℤ, x = (m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]} := by rfl

/-- Membership characterization for `stdTriangularLattice`. -/
@[simp, grind =] theorem mem_stdTriangularLattice_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdTriangularLattice ↔
      ∃ m n : ℤ, x = (m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2] := by rfl

/-- A subset `L` of `EuclideanSpace ℝ (Fin 2)` is a **triangular lattice** if it is the image of
`stdTriangularLattice` under an ambient planar isometry equivalence. -/
def IsTriangularLattice (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), L = f '' stdTriangularLattice

/-- Explicit unfolding of `IsTriangularLattice`. -/
theorem isTriangularLattice_def (L : Set (EuclideanSpace ℝ (Fin 2))) : IsTriangularLattice L ↔
    ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
      L = f '' stdTriangularLattice := by rfl

/-- Existential characterization of `IsTriangularLattice`. -/
@[simp, grind =] theorem isTriangularLattice_iff {L : Set (EuclideanSpace ℝ (Fin 2))} :
    IsTriangularLattice L ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
        L = f '' stdTriangularLattice := by rfl

/-- A subset `S` of `EuclideanSpace ℝ (Fin 2)` **lies on a triangular lattice** if `S ⊆ L` for some
triangular lattice `L`. -/
def LiesOnTriangularLattice (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ L : Set (EuclideanSpace ℝ (Fin 2)), IsTriangularLattice L ∧ S ⊆ L

/-- Explicit unfolding of `LiesOnTriangularLattice`. -/
theorem liesOnTriangularLattice_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    LiesOnTriangularLattice S ↔
      ∃ L : Set (EuclideanSpace ℝ (Fin 2)), IsTriangularLattice L ∧ S ⊆ L := by rfl

/-- Existential characterization of `LiesOnTriangularLattice`. -/
@[simp, grind =] theorem liesOnTriangularLattice_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    LiesOnTriangularLattice S ↔
      ∃ L : Set (EuclideanSpace ℝ (Fin 2)), IsTriangularLattice L ∧ S ⊆ L := by rfl

/-- `stdTriangularLattice` is a triangular lattice. -/
theorem isTriangularLattice_stdTriangularLattice : IsTriangularLattice stdTriangularLattice :=
  ⟨IsometryEquiv.refl _, (Set.image_id stdTriangularLattice).symm⟩

/-- Images of triangular lattices under planar isometry equivalences are triangular lattices. -/
theorem IsTriangularLattice.image_isometryEquiv {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) (g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    IsTriangularLattice (g '' L) := by
  rcases hL with ⟨f, rfl⟩; exact ⟨f.trans g, by ext x; simp [Set.mem_image]⟩

/-- Subsets of sets lying on a triangular lattice also lie on a triangular lattice. -/
theorem LiesOnTriangularLattice.mono {S T : Set (EuclideanSpace ℝ (Fin 2))} (hST : S ⊆ T)
    (hT : LiesOnTriangularLattice T) : LiesOnTriangularLattice S :=
  let ⟨L, hL, hTL⟩ := hT; ⟨L, hL, hST.trans hTL⟩

/-- Images of sets lying on a triangular lattice under planar isometry equivalences also lie on a
triangular lattice. -/
theorem LiesOnTriangularLattice.image_isometryEquiv {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : LiesOnTriangularLattice S) (g : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    LiesOnTriangularLattice (g '' S) :=
  let ⟨L, hL, hSL⟩ := hS; ⟨g '' L, hL.image_isometryEquiv g, Set.image_mono hSL⟩

/-- The origin belongs to `stdTriangularLattice`. -/
theorem zero_mem_stdTriangularLattice : (0 : EuclideanSpace ℝ (Fin 2)) ∈ stdTriangularLattice :=
  ⟨0, 0, by simp⟩

/-- `stdTriangularLattice` is closed under vector addition. -/
theorem add_mem_stdTriangularLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdTriangularLattice) (hy : y ∈ stdTriangularLattice) :
    x + y ∈ stdTriangularLattice := by
  rcases hx with ⟨m₁, n₁, rfl⟩; rcases hy with ⟨m₂, n₂, rfl⟩
  refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩; push_cast; rw [add_smul, add_smul]; abel

/-- `stdTriangularLattice` is closed under negation. -/
theorem neg_mem_stdTriangularLattice {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdTriangularLattice) : -x ∈ stdTriangularLattice := by
  rcases hx with ⟨m, n, rfl⟩; refine ⟨-m, -n, ?_⟩; push_cast; rw [neg_smul, neg_smul]; abel

/-- `stdTriangularLattice` is closed under vector subtraction. -/
theorem sub_mem_stdTriangularLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdTriangularLattice) (hy : y ∈ stdTriangularLattice) :
    x - y ∈ stdTriangularLattice :=
  sub_eq_add_neg x y ▸ add_mem_stdTriangularLattice hx (neg_mem_stdTriangularLattice hy)

/-- `stdTriangularLattice` is closed under integer scalar multiplication `(k : ℝ) • x`. -/
theorem intCast_smul_mem_stdTriangularLattice (k : ℤ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdTriangularLattice) : (k : ℝ) • x ∈ stdTriangularLattice := by
  rcases hx with ⟨m, n, rfl⟩
  refine ⟨k * m, k * n, ?_⟩; push_cast; rw [smul_add, smul_smul, smul_smul]

/-- Every triangular lattice `L` is closed under integer affine combinations
`c + (m : ℝ) • (a - c) + (n : ℝ) • (b - c)` of any three points `a, b, c ∈ L`. -/
theorem add_intCast_smul_sub_mem_of_isTriangularLattice {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (m n : ℤ) :
    c + (m : ℝ) • (a - c) + (n : ℝ) • (b - c) ∈ L := by
  rcases hL with ⟨f, rfl⟩
  rcases ha with ⟨a₀, ha₀, rfl⟩; rcases hb with ⟨b₀, hb₀, rfl⟩; rcases hc with ⟨c₀, hc₀, rfl⟩
  let g := isometryLinearMap f.isometry
  have hf_eq : ∀ u : EuclideanSpace ℝ (Fin 2), f u = g u + f 0 := fun u ↦ by
    dsimp [g]; rw [isometryLinearMap_apply, sub_add_cancel]
  refine ⟨c₀ + (m : ℝ) • (a₀ - c₀) + (n : ℝ) • (b₀ - c₀),
    add_mem_stdTriangularLattice
      (add_mem_stdTriangularLattice hc₀
        (intCast_smul_mem_stdTriangularLattice m (sub_mem_stdTriangularLattice ha₀ hc₀)))
      (intCast_smul_mem_stdTriangularLattice n (sub_mem_stdTriangularLattice hb₀ hc₀)), ?_⟩
  rw [hf_eq (c₀ + (m : ℝ) • (a₀ - c₀) + (n : ℝ) • (b₀ - c₀)), hf_eq a₀, hf_eq b₀, hf_eq c₀]
  simp only [map_add, map_smul, map_sub]; module

/-- Every triangular lattice `L` is closed under parallelogram completion `a + b - c`. -/
theorem add_sub_mem_of_isTriangularLattice {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) : a + b - c ∈ L := by
  have h := add_intCast_smul_sub_mem_of_isTriangularLattice hL ha hb hc 1 1
  rwa [Int.cast_one, one_smul, one_smul, show c + (a - c) + (b - c) = a + b - c by abel] at h

/-! ### 2. Metric separation, unit neighbors, and regular-hexagon side parallelism -/

/-- Exact squared-norm formula `‖m e₀ + n e₁‖² = m² + m n + n²` on `stdTriangularLattice`. -/
theorem norm_sq_stdTriangularLattice_vec (m n : ℤ) :
    ‖(m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]‖ ^ 2 =
      ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  push_cast; nlinarith [hsq3]

private lemma stdTriangularLattice_coords_eq {m₁ n₁ m₂ n₂ : ℤ}
    (h : (m₁ : ℝ) • !₂[(1 : ℝ), 0] + (n₁ : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2] =
      (m₂ : ℝ) • !₂[(1 : ℝ), 0] + (n₂ : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hn : (n₁ : ℝ) = n₂ := by nlinarith
  have hm : (m₁ : ℝ) = m₂ := by linarith
  exact ⟨Int.cast_injective hm, Int.cast_injective hn⟩

private lemma one_le_quad_of_ne_zero {m n : ℤ} (hne : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ m ^ 2 + m * n + n ^ 2 := by
  have hpos : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
    rcases hne with hm | hn
    · have := sq_pos_of_ne_zero hm; nlinarith [sq_nonneg n]
    · have := sq_pos_of_ne_zero hn; nlinarith [sq_nonneg m]
  nlinarith [sq_nonneg (m + n)]

/-- Distinct points of `stdTriangularLattice` have Euclidean distance at least `1`. -/
theorem one_le_dist_of_mem_stdTriangularLattice {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ stdTriangularLattice) (hy : y ∈ stdTriangularLattice) (hxy : x ≠ y) :
    1 ≤ dist x y := by
  obtain ⟨m, n, hmn⟩ := sub_mem_stdTriangularLattice hx hy
  have hne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_smul, add_zero] at hmn; exact hxy (sub_eq_zero.mp hmn)
  have hsq : (1 : ℝ) ≤ dist x y ^ 2 := by
    rw [dist_eq_norm, hmn, norm_sq_stdTriangularLattice_vec]
    exact_mod_cast one_le_quad_of_ne_zero hne
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Distinct points of any triangular lattice `L` have Euclidean distance at least `1`. -/
theorem one_le_dist_of_mem_isTriangularLattice {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) : 1 ≤ dist x y := by
  rcases hL with ⟨f, rfl⟩; rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
  rw [f.dist_eq]; exact one_le_dist_of_mem_stdTriangularLattice hx₀ hy₀ fun h ↦ hxy (congrArg f h)

/-- Distinct points of any set lying on a triangular lattice have Euclidean distance at least `1`.
-/
theorem one_le_dist_of_mem_liesOnTriangularLattice {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : LiesOnTriangularLattice S) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : 1 ≤ dist x y :=
  let ⟨_, hL, hSL⟩ := hS; one_le_dist_of_mem_isTriangularLattice hL (hSL hx) (hSL hy) hxy

/-- Characterization of the six integer coordinate pairs yielding unit vectors in
`stdTriangularLattice`. -/
theorem norm_stdTriangularLattice_vec_eq_one_iff {m n : ℤ} :
    ‖(m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]‖ = 1 ↔
      (m, n) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ)) := by
  have hiff_sq :
      ‖(m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]‖ = 1 ↔
        m ^ 2 + m * n + n ^ 2 = 1 := by
    refine ⟨fun h1 ↦ ?_, fun hq ↦ ?_⟩
    · have hsq := congrArg (· ^ 2) h1
      rw [norm_sq_stdTriangularLattice_vec, one_pow] at hsq; exact_mod_cast hsq
    · have hsq : ‖(m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]‖ ^ 2 = 1 := by
        rw [norm_sq_stdTriangularLattice_vec, hq]; norm_num
      nlinarith [norm_nonneg ((m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2])]
  rw [hiff_sq]
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have hm_bnd : -1 ≤ m ∧ m ≤ 1 := ⟨by nlinarith [sq_nonneg (m + n), sq_nonneg n],
      by nlinarith [sq_nonneg (m + n), sq_nonneg n]⟩
    have hn_bnd : -1 ≤ n ∧ n ≤ 1 := ⟨by nlinarith [sq_nonneg (m + n), sq_nonneg m],
      by nlinarith [sq_nonneg (m + n), sq_nonneg m]⟩
    rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl <;>
      rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl | rfl | rfl <;> simp at hq ⊢
  · rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> norm_num

/-- Every point of any triangular lattice `L` has exactly six unit-distance neighbors in `L`. -/
theorem ncard_unitNeighbors_of_isTriangularLattice {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ L) :
    {y ∈ L | dist x y = 1}.ncard = 6 := by
  rcases hL with ⟨f, rfl⟩; rcases hx with ⟨x₀, hx₀, rfl⟩
  let F : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
  let φ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    f (x₀ + ((p.1 : ℝ) • !₂[(1 : ℝ), 0] + (p.2 : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]))
  have hφ_inj : Function.Injective φ := fun p₁ p₂ hp ↦ by
    obtain ⟨h1, h2⟩ := stdTriangularLattice_coords_eq (add_left_cancel (f.injective hp))
    exact Prod.ext h1 h2
  have hset : {y ∈ f '' stdTriangularLattice | dist (f x₀) y = 1} = φ '' (F : Set (ℤ × ℤ)) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨y₀, hy₀, rfl⟩, hd⟩
      rw [f.dist_eq, _root_.dist_comm, dist_eq_norm] at hd
      obtain ⟨m, n, hmn⟩ := sub_mem_stdTriangularLattice hy₀ hx₀; rw [hmn] at hd
      refine ⟨(m, n), by simpa [F] using norm_stdTriangularLattice_vec_eq_one_iff.mp hd, ?_⟩
      dsimp [φ]; rw [← hmn, add_sub_cancel]
    · rintro ⟨⟨m, n⟩, hmn, rfl⟩
      have hd1 : ‖(m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]‖ = 1 :=
        norm_stdTriangularLattice_vec_eq_one_iff.mpr (by simpa [F] using hmn)
      refine ⟨⟨_, add_mem_stdTriangularLattice hx₀ ⟨m, n, rfl⟩, rfl⟩, ?_⟩
      dsimp [φ]; rw [f.dist_eq, _root_.dist_comm, dist_eq_norm, add_sub_cancel_left, hd1]
  rw [hset, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_coe_finset]; decide

private lemma regular_six_three_edgeVec (α : ℝ) :
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos α, Real.sin α]
    let u₀p : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin α, Real.cos α]
    let H := Polygon.regular 6 0 1 α
    H.edgeVec 0 = (-1 / 2 : ℝ) • u₀ + (Real.sqrt 3 / 2) • u₀p ∧
    H.edgeVec 4 = u₀ ∧
    H.edgeVec 5 = (1 / 2 : ℝ) • u₀ + (Real.sqrt 3 / 2) • u₀p := by
  intro u₀ u₀p H
  have hc1 : Real.cos (α + 2 * Real.pi / 6) =
      Real.cos α * (1 / 2) - Real.sin α * (Real.sqrt 3 / 2) := by
    rw [show α + 2 * Real.pi / 6 = α + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs1 : Real.sin (α + 2 * Real.pi / 6) =
      Real.sin α * (1 / 2) + Real.cos α * (Real.sqrt 3 / 2) := by
    rw [show α + 2 * Real.pi / 6 = α + Real.pi / 3 by ring,
      Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hc4 : Real.cos (α + 2 * Real.pi * 4 / 6) =
      -Real.cos α * (1 / 2) + Real.sin α * (Real.sqrt 3 / 2) := by
    rw [show α + 2 * Real.pi * 4 / 6 = (α + Real.pi / 3) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hs4 : Real.sin (α + 2 * Real.pi * 4 / 6) =
      -Real.sin α * (1 / 2) - Real.cos α * (Real.sqrt 3 / 2) := by
    rw [show α + 2 * Real.pi * 4 / 6 = (α + Real.pi / 3) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hc5 : Real.cos (α + 2 * Real.pi * 5 / 6) =
      Real.cos α * (1 / 2) + Real.sin α * (Real.sqrt 3 / 2) := by
    rw [show α + 2 * Real.pi * 5 / 6 = (α - Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs5 : Real.sin (α + 2 * Real.pi * 5 / 6) =
      Real.sin α * (1 / 2) - Real.cos α * (Real.sqrt 3 / 2) := by
    rw [show α + 2 * Real.pi * 5 / 6 = (α - Real.pi / 3) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hrot : finRotate 6 (0 : Fin 6) = 1 ∧ finRotate 6 (4 : Fin 6) = 5 ∧
      finRotate 6 (5 : Fin 6) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [Polygon.edgeVec_def]; fin_cases i <;>
      [simp [H, u₀, u₀p, hrot.1, hc1]; simp [H, u₀, u₀p, hrot.1, hs1]] <;> ring
  · ext i; rw [Polygon.edgeVec_def]; fin_cases i <;>
      [simp [H, u₀, hrot.2.1, hc5, hc4]; simp [H, u₀, hrot.2.1, hs5, hs4]] <;> ring
  · ext i; rw [Polygon.edgeVec_def]; fin_cases i <;>
      [simp [H, u₀, u₀p, hrot.2.2, hc5]; simp [H, u₀, u₀p, hrot.2.2, hs5]] <;> ring

/-- For every triangular lattice `L`, there exists an angle `θ₀ : ℝ` such that every unit-distance
pair `x, y ∈ L` has displacement `y - x` parallel to a side of `Polygon.regular 6 0 1 θ₀`. -/
theorem exists_regular_six_edgeVec_parallel_of_isTriangularLattice
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsTriangularLattice L) :
    ∃ θ₀ : ℝ, ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ L → y ∈ L → dist x y = 1 →
      ∃ (j : Fin 6) (c : ℝ), y - x = c • (Polygon.regular 6 0 1 θ₀).edgeVec j := by
  rcases hL with ⟨f, rfl⟩
  let g := isometryLinearMap f.isometry
  have hg_sub : ∀ a b : EuclideanSpace ℝ (Fin 2), f b - f a = g (b - a) := fun a b ↦ by
    rw [map_sub, isometryLinearMap_apply, isometryLinearMap_apply, sub_sub_sub_cancel_right]
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, Real.sqrt 3 / 2]
  let u₀ := g e₀; let u₁ := g e₁
  let z₀ : ℂ := EuclideanGeometry.planeToComplexL2 u₀; let α : ℝ := z₀.arg
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_isometryLinearMap f.isometry]
    simpa [e₀] using norm_stdTriangularLattice_vec_eq_one_iff (m := 1) (n := 0) |>.mpr (by simp)
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_isometryLinearMap f.isometry]
    simpa [e₁] using norm_stdTriangularLattice_vec_eq_one_iff (m := 0) (n := 1) |>.mpr (by simp)
  have hu₀_polar : u₀ = !₂[Real.cos α, Real.sin α] := by
    have hpolar := Complex.norm_mul_cos_add_sin_mul_I z₀
    rw [LinearIsometryEquiv.norm_map, hu₀_norm, Complex.ofReal_one, one_mul] at hpolar
    ext i; fin_cases i
    · simpa [z₀, α, Complex.cos_ofReal_re, Complex.sin_ofReal_im] using
        (congrArg Complex.re hpolar).symm
    · simpa [z₀, α, Complex.cos_ofReal_im, Complex.sin_ofReal_re] using
        (congrArg Complex.im hpolar).symm
  let u₀p : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin α, Real.cos α]
  have hu₁_decomp : u₁ = (1 / 2 : ℝ) • u₀ + (Real.sqrt 3 / 2) • u₀p ∨
      u₁ = (1 / 2 : ℝ) • u₀ - (Real.sqrt 3 / 2) • u₀p := by
    set s := -Real.sin α * u₁ 0 + Real.cos α * u₁ 1
    have hc : Real.cos α * u₁ 0 + Real.sin α * u₁ 1 = 1 / 2 := by
      have hinner_01 : ⟪u₀, u₁⟫ = 1 / 2 := by
        rw [inner_isometryLinearMap f.isometry, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
      rw [hu₀_polar, PiLp.inner_apply, Fin.sum_univ_two] at hinner_01
      simpa [mul_comm] using hinner_01
    have hu₁_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hu₁_norm; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hcs := Real.cos_sq_add_sin_sq α
    have hs_sq : s ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      have hid : (Real.cos α * u₁ 0 + Real.sin α * u₁ 1) ^ 2 + s ^ 2 =
          (Real.cos α ^ 2 + Real.sin α ^ 2) * (u₁ 0 ^ 2 + u₁ 1 ^ 2) := by dsimp [s]; ring
      rw [hc, hcs, hu₁_sq] at hid; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hs_def : s = -Real.sin α * u₁ 0 + Real.cos α * u₁ 1 := rfl
    have hrec0 : u₁ 0 = (1 / 2) * Real.cos α - s * Real.sin α := by
      linear_combination Real.cos α * hc - Real.sin α * hs_def - u₁ 0 * hcs
    have hrec1 : u₁ 1 = (1 / 2) * Real.sin α + s * Real.cos α := by
      linear_combination Real.sin α * hc + Real.cos α * hs_def - u₁ 1 * hcs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with hs_pos | hs_neg
    · left; ext i; rw [hu₀_polar]; fin_cases i <;> simp [u₀p, hrec0, hrec1, hs_pos]; ring
    · right; ext i; rw [hu₀_polar]; fin_cases i <;> simp [u₀p, hrec0, hrec1, hs_neg]; ring
  obtain ⟨he0, he4, he5⟩ := regular_six_three_edgeVec α
  change (Polygon.regular 6 0 1 α).edgeVec 0 = (-1 / 2 : ℝ) • !₂[Real.cos α, Real.sin α] +
      (Real.sqrt 3 / 2) • u₀p at he0
  change (Polygon.regular 6 0 1 α).edgeVec 5 = (1 / 2 : ℝ) • !₂[Real.cos α, Real.sin α] +
      (Real.sqrt 3 / 2) • u₀p at he5
  rw [← hu₀_polar] at he0 he4 he5
  refine ⟨α, ?_⟩; rintro _ _ ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩ hd
  rw [f.dist_eq, _root_.dist_comm, dist_eq_norm] at hd
  obtain ⟨m, n, hmn⟩ := sub_mem_stdTriangularLattice hy₀ hx₀; rw [hmn] at hd
  have hvec : f y₀ - f x₀ = (m : ℝ) • u₀ + (n : ℝ) • u₁ := by
    rw [hg_sub, hmn, map_add, map_smul, map_smul]
  rcases norm_stdTriangularLattice_vec_eq_one_iff.mp hd with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact ⟨4, 1, by rw [hvec, he4]; simp⟩
  · exact ⟨4, -1, by rw [hvec, he4]; simp⟩
  · rcases hu₁_decomp with hu₁ | hu₁
    · exact ⟨5, 1, by rw [hvec, he5, hu₁]; simp⟩
    · exact ⟨0, -1, by rw [hvec, he0, hu₁]; simp only [Int.cast_zero, zero_smul, zero_add,
        Int.cast_one, one_smul, neg_one_smul]; module⟩
  · rcases hu₁_decomp with hu₁ | hu₁
    · exact ⟨5, -1, by rw [hvec, he5, hu₁]; simp⟩
    · exact ⟨0, 1, by rw [hvec, he0, hu₁]; simp only [Int.cast_zero, zero_smul, zero_add,
        Int.cast_neg, Int.cast_one, neg_one_smul, one_smul]; module⟩
  · rcases hu₁_decomp with hu₁ | hu₁
    · exact ⟨0, -1, by rw [hvec, he0, hu₁]; simp only [Int.cast_one, one_smul,
        Int.cast_neg, neg_one_smul]; module⟩
    · exact ⟨5, 1, by rw [hvec, he5, hu₁]; simp only [Int.cast_one, one_smul,
        Int.cast_neg, neg_one_smul]; module⟩
  · rcases hu₁_decomp with hu₁ | hu₁
    · exact ⟨0, 1, by rw [hvec, he0, hu₁]; simp only [Int.cast_neg, Int.cast_one,
        neg_one_smul, one_smul]; module⟩
    · exact ⟨5, -1, by rw [hvec, he5, hu₁]; simp only [Int.cast_neg, Int.cast_one,
        neg_one_smul, one_smul]; module⟩

private lemma hasNondegenerateEdges_regular_six (θ₀ : ℝ) :
    (Polygon.regular 6 0 1 θ₀).HasNondegenerateEdges := by
  rw [Polygon.hasNondegenerateEdges_iff_edgeLength_pos]
  intro k
  rw [Polygon.edgeLength_regular (by omega) 0 zero_le_one θ₀ k,
    show (Real.pi / (6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.sin_pi_div_six]
  norm_num

/-- For every triangular lattice `L`, there exists a regular hexagon `H` with nondegenerate edges
(`H = Polygon.regular 6 0 1 θ₀`) such that every unit-distance pair `x, y ∈ L` has displacement
`y - x` parallel to a side of `H`. -/
theorem exists_isRegular_hexagon_edgeVec_parallel_of_isTriangularLattice
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsTriangularLattice L) :
    ∃ H : Polygon (EuclideanSpace ℝ (Fin 2)) 6,
      H.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      H.HasNondegenerateEdges ∧
      (∃ θ₀ : ℝ, H = Polygon.regular 6 0 1 θ₀) ∧
      ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ L → y ∈ L → dist x y = 1 →
        ∃ (j : Fin 6) (c : ℝ), y - x = c • H.edgeVec j := by
  obtain ⟨θ₀, hθ₀⟩ := exists_regular_six_edgeVec_parallel_of_isTriangularLattice hL
  exact ⟨Polygon.regular 6 0 1 θ₀, Polygon.isRegular_regular 6 0 zero_le_one θ₀,
    hasNondegenerateEdges_regular_six θ₀, ⟨θ₀, rfl⟩, hθ₀⟩

/-! ### 3. Common-unit-neighbor closure and unit-edge lattice uniqueness -/

private lemma rank_plane : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]; rfl

private lemma quad_not_eq_two {m n : ℤ} : m ^ 2 + m * n + n ^ 2 ≠ 2 := by
  intro h
  have hmod : (m ^ 2 + m * n + n ^ 2) % 3 = 2 % 3 := congrArg (· % 3) h
  have hred : (m ^ 2 + m * n + n ^ 2) % 3 =
      ((m % 3) ^ 2 + (m % 3) * (n % 3) + (n % 3) ^ 2) % 3 := by
    simp [sq, Int.add_emod, Int.mul_emod]
  rw [hred] at hmod
  have hm := Int.emod_nonneg m (by norm_num : (3 : ℤ) ≠ 0)
  have hm' := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 3)
  have hn := Int.emod_nonneg n (by norm_num : (3 : ℤ) ≠ 0)
  have hn' := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 3)
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hmr | hmr | hmr <;>
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hnr | hnr | hnr <;>
    simp [hmr, hnr] at hmod

/-- If `a` and `b` are distinct points on a triangular lattice `L` and `c` lies at Euclidean
distance `1` from both `a` and `b`, then `c` belongs to the same triangular lattice `L`. -/
theorem mem_of_isTriangularLattice_of_dist_eq_one {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) (hca : dist c a = 1) (hcb : dist c b = 1) :
    c ∈ L := by
  rcases hL with ⟨f, rfl⟩; rcases ha with ⟨a₀, ha₀, rfl⟩; rcases hb with ⟨b₀, hb₀, rfl⟩
  refine ⟨f.symm c, ?_, f.apply_symm_apply c⟩
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ hab (congrArg f h)
  have hc₀a₀ : dist (f.symm c) a₀ = 1 := by rw [← f.dist_eq, f.apply_symm_apply]; exact hca
  have hc₀b₀ : dist (f.symm c) b₀ = 1 := by rw [← f.dist_eq, f.apply_symm_apply]; exact hcb
  let b₁ := b₀ - a₀; let c₁ := f.symm c - a₀
  suffices hc₁ : c₁ ∈ stdTriangularLattice by simpa [c₁] using add_mem_stdTriangularLattice hc₁ ha₀
  obtain ⟨m, n, hmn⟩ := sub_mem_stdTriangularLattice hb₀ ha₀
  change b₁ = _ at hmn
  have hb₁_ne : b₁ ≠ 0 := sub_ne_zero.mpr ha₀b₀.symm
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_smul, add_zero] at hmn; exact hb₁_ne hmn
  have hc₁_zero : dist c₁ 0 = 1 := by rw [dist_zero_right, ← dist_eq_norm]; exact hc₀a₀
  have hc₁_b₁ : dist c₁ b₁ = 1 := by
    dsimp [c₁, b₁]; rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hc₀b₀
  have hq_ge : 1 ≤ m ^ 2 + m * n + n ^ 2 := one_le_quad_of_ne_zero hmn_ne
  have hq_le : m ^ 2 + m * n + n ^ 2 ≤ 4 := by
    have htri : ‖b₁‖ ≤ 2 := by
      have h := dist_triangle_left 0 b₁ c₁; rw [dist_zero_left, hc₁_zero, hc₁_b₁] at h; linarith
    exact_mod_cast (show ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) ≤ 4 by
      rw [← norm_sq_stdTriangularLattice_vec, ← hmn]; nlinarith [norm_nonneg b₁])
  let pt : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun x y ↦
    (x : ℝ) • !₂[(1 : ℝ), 0] + (y : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]
  have hpt_dist : ∀ x₁ y₁ x₂ y₂ : ℤ,
      (x₁ - x₂) ^ 2 + (x₁ - x₂) * (y₁ - y₂) + (y₁ - y₂) ^ 2 = 1 →
      dist (pt x₁ y₁) (pt x₂ y₂) = 1 := fun x₁ y₁ x₂ y₂ hq ↦ by
    have hsub : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) := by
      dsimp [pt]; push_cast; rw [sub_smul, sub_smul]; abel
    have hsq : dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, norm_sq_stdTriangularLattice_vec, hq]; norm_num
    nlinarith [dist_nonneg (x := pt x₁ y₁) (y := pt x₂ y₂)]
  have hpt_zero : pt 0 0 = 0 := by simp [pt]
  have htwo_cands : ∀ x₁ y₁ x₂ y₂ : ℤ, (x₁ ≠ x₂ ∨ y₁ ≠ y₂) →
      x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 = 1 →
      (x₁ - m) ^ 2 + (x₁ - m) * (y₁ - n) + (y₁ - n) ^ 2 = 1 →
      x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2 = 1 →
      (x₂ - m) ^ 2 + (x₂ - m) * (y₂ - n) + (y₂ - n) ^ 2 = 1 →
      c₁ ∈ stdTriangularLattice := fun x₁ y₁ x₂ y₂ hne h10 h1b h20 h2b ↦ by
    have hp₁₂ : pt x₁ y₁ ≠ pt x₂ y₂ := fun heq ↦ by
      obtain ⟨hx, hy⟩ := stdTriangularLattice_coords_eq heq; exact hne.elim (· hx) (· hy)
    rcases SimpleGraph.eq_of_unit_dist_two_centers rank_plane hb₁_ne.symm
        (hpt_zero ▸ hpt_dist x₁ y₁ 0 0 (by simpa using h10)) (hmn ▸ hpt_dist x₁ y₁ m n h1b)
        (hpt_zero ▸ hpt_dist x₂ y₂ 0 0 (by simpa using h20)) (hmn ▸ hpt_dist x₂ y₂ m n h2b)
        hc₁_zero hc₁_b₁ with h | h | h
    · exact (hp₁₂ h).elim
    · exact h ▸ ⟨x₁, y₁, rfl⟩
    · exact h ▸ ⟨x₂, y₂, rfl⟩
  rcases (by have := quad_not_eq_two (m := m) (n := n); omega :
      m ^ 2 + m * n + n ^ 2 = 1 ∨ m ^ 2 + m * n + n ^ 2 = 3 ∨
      m ^ 2 + m * n + n ^ 2 = 4) with hq1 | hq3 | hq4
  · exact htwo_cands (-n) (m + n) (m + n) (-m) (by omega) (by linarith) (by linarith)
      (by linarith) (by linarith)
  · have hdiv3 : (m - n) % 3 = 0 := by
      have h1 : (m - n) ^ 2 % 3 = 0 := by
        rw [show (m - n) ^ 2 = (m ^ 2 + m * n + n ^ 2) - 3 * (m * n) by ring, hq3,
          show (3 : ℤ) - 3 * (m * n) = 3 * (1 - m * n) by ring]
        exact Int.mul_emod_right 3 (1 - m * n)
      have hmod : ((m - n) % 3) ^ 2 % 3 = 0 := by simpa [sq, Int.mul_emod] using h1
      have := Int.emod_nonneg (m - n) (by norm_num : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (m - n) (by norm_num : (0 : ℤ) < 3)
      rcases (by omega : (m - n) % 3 = 0 ∨ (m - n) % 3 = 1 ∨ (m - n) % 3 = 2) with
        hr | hr | hr <;> simp [hr] at hmod ⊢
    let u := (2 * m + n) / 3; let v := (m + 2 * n) / 3
    have huv : m = 2 * u - v ∧ n = 2 * v - u := by dsimp [u, v]; omega
    have huv_q : u ^ 2 - u * v + v ^ 2 = 1 := by
      have : 3 * (u ^ 2 - u * v + v ^ 2) = m ^ 2 + m * n + n ^ 2 := by rw [huv.1, huv.2]; ring
      omega
    have hne : u ≠ u - v ∨ v - u ≠ v := by
      by_contra h0; push Not at h0; have : u = 0 ∧ v = 0 := by omega
      rw [this.1, this.2] at huv_q; norm_num at huv_q
    exact htwo_cands u (v - u) (u - v) v hne (by linarith)
      (by rw [huv.1, huv.2]; linarith) (by linarith) (by rw [huv.1, huv.2]; linarith)
  · have hmod2 : m % 2 = 0 ∧ n % 2 = 0 := by
      have := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
      have := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 2)
      have hpar : ((m % 2) ^ 2 + (m % 2) * (n % 2) + (n % 2) ^ 2) % 2 = 0 := by
        simpa [sq, Int.add_emod, Int.mul_emod] using (by omega : (m ^ 2 + m * n + n ^ 2) % 2 = 0)
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm | hm <;>
        rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn <;> simp [hm, hn] at hpar ⊢
    let m' := m / 2; let n' := n / 2; let p₁ := pt m' n'
    have hmn2 : m = 2 * m' ∧ n = 2 * n' := by dsimp [m', n']; omega
    have hb₁_two : b₁ = (2 : ℝ) • p₁ := by
      rw [hmn, hmn2.1, hmn2.2]; dsimp only [p₁, pt]; push_cast; module
    have hp₁_norm : ‖p₁‖ ^ 2 = 1 := by
      rw [norm_sq_stdTriangularLattice_vec]
      exact_mod_cast (show m' ^ 2 + m' * n' + n' ^ 2 = 1 by rw [hmn2.1, hmn2.2] at hq4; linarith)
    have hc₁_norm : ‖c₁‖ = 1 := by rwa [dist_zero_right] at hc₁_zero
    have hc₁_b₁_norm : ‖c₁ - (2 : ℝ) • p₁‖ = 1 := by rwa [dist_eq_norm, hb₁_two] at hc₁_b₁
    have hpar := parallelogram_law_with_norm ℝ c₁ (c₁ - (2 : ℝ) • p₁)
    rw [show c₁ + (c₁ - (2 : ℝ) • p₁) = (2 : ℝ) • (c₁ - p₁) by module,
      show c₁ - (c₁ - (2 : ℝ) • p₁) = (2 : ℝ) • p₁ by abel, norm_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num), hc₁_norm, hc₁_b₁_norm, mul_pow, mul_pow, hp₁_norm] at hpar
    have hzero : ‖c₁ - p₁‖ = 0 := by nlinarith [norm_nonneg (c₁ - p₁)]
    rw [sub_eq_zero.mp (norm_eq_zero.mp hzero)]; exact ⟨m', n', rfl⟩

private lemma eq_stdTriangularLattice_of_subset {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsTriangularLattice L) (hsub : stdTriangularLattice ⊆ L) :
    L = stdTriangularLattice := by
  refine Subset.antisymm (fun x hx ↦ ?_) hsub
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let β : ℝ := (2 / Real.sqrt 3) * x 1; let α : ℝ := x 0 - (1 / 2) * β
  let m : ℤ := ⌊α + 1 / 2⌋; let n : ℤ := ⌊β + 1 / 2⌋
  let y : EuclideanSpace ℝ (Fin 2) :=
    (m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[1 / 2, Real.sqrt 3 / 2]
  have hy_std : y ∈ stdTriangularLattice := ⟨m, n, rfl⟩
  suffices hxy : x = y from hxy ▸ hy_std
  by_contra hxy
  have h1 : (1 : ℝ) ≤ dist x y ^ 2 := by
    nlinarith [one_le_dist_of_mem_isTriangularLattice hL hx (hsub hy_std) hxy,
      dist_nonneg (x := x) (y := y)]
  let u : ℝ := α - m; let v : ℝ := β - n
  have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp [u, m]; linarith [Int.floor_le (α + 1 / 2)]
  have hu_hi : u ≤ 1 / 2 := by dsimp [u, m]; linarith [Int.lt_floor_add_one (α + 1 / 2)]
  have hv_lo : -(1 / 2 : ℝ) ≤ v := by dsimp [v, n]; linarith [Int.floor_le (β + 1 / 2)]
  have hv_hi : v ≤ 1 / 2 := by dsimp [v, n]; linarith [Int.lt_floor_add_one (β + 1 / 2)]
  have hx0 : x 0 = α + (1 / 2) * β := by dsimp [α]; ring
  have hx1 : x 1 = β * (Real.sqrt 3 / 2) := by dsimp [β]; field_simp [hs3_ne]
  have hd_sq : dist x y ^ 2 = u ^ 2 + u * v + v ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [hx0, hx1]; dsimp [u, v]; nlinarith [hsq3]
  have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hv_sq : v ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_nonneg (u - v)]

/-- No triangular lattice is a proper subset of another triangular lattice. -/
theorem eq_of_subset_of_isTriangularLattice {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : IsTriangularLattice L₁) (hL₂ : IsTriangularLattice L₂) (hsub : L₁ ⊆ L₂) :
    L₁ = L₂ := by
  rcases hL₁ with ⟨f, rfl⟩
  have heq := eq_stdTriangularLattice_of_subset (hL₂.image_isometryEquiv f.symm) fun x hx ↦
    ⟨f x, hsub ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩
  exact Subset.antisymm hsub fun y hy ↦ ⟨f.symm y, heq ▸ ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩

private noncomputable def unitSegmentIsometryEquiv {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : dist a b = 1) : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) := by
  let u : EuclideanSpace ℝ (Fin 2) := b - a; let v : EuclideanSpace ℝ (Fin 2) := !₂[-u 1, u 0]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hnorm : ‖u‖ = 1 := by dsimp [u]; rw [← dist_eq_norm, _root_.dist_comm]; exact hab
    have h := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  refine
    { toFun := fun x ↦ a + x 0 • u + x 1 • v
      invFun := fun y ↦ !₂[(y 0 - a 0) * u 0 + (y 1 - a 1) * u 1,
        -(y 0 - a 0) * u 1 + (y 1 - a 1) * u 0]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, v]
        · linear_combination x 0 * hu_sq
        · linear_combination x 1 * hu_sq
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, v]
        · linear_combination (y 0 - a 0) * hu_sq
        · linear_combination (y 1 - a 1) * hu_sq
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
        have hsq : dist (a + x₁ 0 • u + x₁ 1 • v) (a + x₂ 0 • u + x₂ 1 • v) ^ 2 =
            dist x₁ x₂ ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, v]
          linear_combination ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2) * hu_sq
        nlinarith [dist_nonneg (x := a + x₁ 0 • u + x₁ 1 • v) (y := a + x₂ 0 • u + x₂ 1 • v),
          dist_nonneg (x := x₁) (y := x₂)] }

private lemma unitSegmentIsometryEquiv_apply {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : dist a b = 1) (x : EuclideanSpace ℝ (Fin 2)) : unitSegmentIsometryEquiv hab x =
      a + x 0 • (b - a) + x 1 • !₂[-(b - a) 1, (b - a) 0] := by rfl

/-- Any two points `a, b` at Euclidean distance `1` belong to a **unique** triangular lattice. -/
theorem existsUnique_isTriangularLattice_of_dist_eq_one {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : dist a b = 1) :
    ∃! L : Set (EuclideanSpace ℝ (Fin 2)), IsTriangularLattice L ∧ a ∈ L ∧ b ∈ L := by
  let g := unitSegmentIsometryEquiv hab
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, Real.sqrt 3 / 2]
  have hg0 : g 0 = a := by ext i; rw [unitSegmentIsometryEquiv_apply]; simp
  have hge₀ : g e₀ = b := by ext i; rw [unitSegmentIsometryEquiv_apply]; simp [e₀]
  refine ⟨g '' stdTriangularLattice,
    ⟨⟨g, rfl⟩, ⟨0, zero_mem_stdTriangularLattice, hg0⟩, ⟨e₀, ⟨1, 0, by simp [e₀]⟩, hge₀⟩⟩, ?_⟩
  rintro L ⟨hL, ha, hb⟩
  have hab_ne : a ≠ b := fun h ↦ by rw [h, _root_.dist_self] at hab; norm_num at hab
  let c := g e₁
  have hca : dist c a = 1 := by
    rw [← hg0, g.dist_eq, dist_zero_right]
    simpa [e₁] using norm_stdTriangularLattice_vec_eq_one_iff (m := 0) (n := 1) |>.mpr (by simp)
  have hcb : dist c b = 1 := by
    have hsq : dist c b ^ 2 = 1 := by
      rw [← hge₀, g.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀, e₁, div_pow]; norm_num
    nlinarith [dist_nonneg (x := c) (y := b)]
  have hc : c ∈ L := mem_of_isTriangularLattice_of_dist_eq_one hL ha hb hab_ne hca hcb
  refine (eq_of_subset_of_isTriangularLattice ⟨g, rfl⟩ hL ?_).symm
  rintro _ ⟨x, ⟨m, n, rfl⟩, rfl⟩
  have hgx : g ((m : ℝ) • e₀ + (n : ℝ) • e₁) =
      a + (m : ℝ) • (b - a) + (n : ℝ) • (c - a) := by
    ext i; simp only [c, g, unitSegmentIsometryEquiv_apply, e₀, e₁, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; fin_cases i <;> simp <;> ring
  rw [hgx]; exact add_intCast_smul_sub_mem_of_isTriangularLattice hL hb hc ha m n

/-- If two triangular lattices `L₁` and `L₂` both contain the endpoints `a, b` of a unit-length
segment (`dist a b = 1`), then `L₁ = L₂`. -/
theorem eq_of_isTriangularLattice_of_dist_eq_one
    {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hL₁ : IsTriangularLattice L₁) (hL₂ : IsTriangularLattice L₂)
    {a b : EuclideanSpace ℝ (Fin 2)}
    (ha₁ : a ∈ L₁) (hb₁ : b ∈ L₁) (ha₂ : a ∈ L₂) (hb₂ : b ∈ L₂)
    (hab : dist a b = 1) : L₁ = L₂ :=
  (existsUnique_isTriangularLattice_of_dist_eq_one hab).unique ⟨hL₁, ha₁, hb₁⟩ ⟨hL₂, ha₂, hb₂⟩

/-! ### 4. Penny-drawing bridges and unit equilateral triangle witness -/

section PennyBridgesAndTriangle

variable {V : Type*}

/-- Every matchstick drawing whose placed vertices lie in a triangular lattice `L` is automatically
a penny drawing. -/
theorem IsMatchstickDrawing.isPennyDrawing_of_subset_isTriangularLattice
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsTriangularLattice L)
    (hp : Set.range p ⊆ L) : IsPennyDrawing G p :=
  isPennyDrawing_iff.mpr ⟨h, fun _ _ huv ↦ one_le_dist_of_mem_isTriangularLattice hL
    (hp (Set.mem_range_self _)) (hp (Set.mem_range_self _)) (h.injective.ne huv)⟩

/-- Every matchstick drawing whose vertex range lies on a triangular lattice is a penny drawing. -/
theorem IsMatchstickDrawing.isPennyDrawing_of_liesOnTriangularLattice
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p)
    (hp : LiesOnTriangularLattice (Set.range p)) : IsPennyDrawing G p :=
  let ⟨_, hL, hsub⟩ := hp; h.isPennyDrawing_of_subset_isTriangularLattice hL hsub

/-- Every graph admitting a matchstick drawing on a triangular lattice is a penny graph. -/
theorem IsMatchstickDrawing.isPennyGraph_of_liesOnTriangularLattice
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} (h : IsMatchstickDrawing G p)
    (hp : LiesOnTriangularLattice (Set.range p)) : IsPennyGraph G :=
  (h.isPennyDrawing_of_liesOnTriangularLattice hp).isPennyGraph

/-- Vertex placement of the unit equilateral triangle `K_3` on `stdTriangularLattice`. -/
noncomputable def unitTrianglePlacement : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => !₂[(1 : ℝ), 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

/-- Explicit pattern-matching unfolding of `unitTrianglePlacement`. -/
theorem unitTrianglePlacement_def (i : Fin 3) : unitTrianglePlacement i =
    match i with | 0 => 0 | 1 => !₂[(1 : ℝ), 0] | 2 => !₂[1 / 2, Real.sqrt 3 / 2] := by
  fin_cases i <;> rfl

/-- Evaluation of `unitTrianglePlacement` at vertex `0`. -/
@[simp, grind =] theorem unitTrianglePlacement_zero : unitTrianglePlacement 0 = 0 := by rfl

/-- Evaluation of `unitTrianglePlacement` at vertex `1`. -/
@[simp, grind =] theorem unitTrianglePlacement_one :
    unitTrianglePlacement 1 = !₂[(1 : ℝ), 0] := by rfl

/-- Evaluation of `unitTrianglePlacement` at vertex `2`. -/
@[simp, grind =] theorem unitTrianglePlacement_two :
    unitTrianglePlacement 2 = !₂[1 / 2, Real.sqrt 3 / 2] := by rfl

/-- All three vertices of `unitTrianglePlacement` belong to `stdTriangularLattice`. -/
theorem range_unitTrianglePlacement_subset_stdTriangularLattice :
    Set.range unitTrianglePlacement ⊆ stdTriangularLattice := by
  rintro _ ⟨i, rfl⟩; fin_cases i
  · exact zero_mem_stdTriangularLattice
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩

/-- `Set.range unitTrianglePlacement` lies on a triangular lattice. -/
theorem liesOnTriangularLattice_range_unitTrianglePlacement :
    LiesOnTriangularLattice (Set.range unitTrianglePlacement) :=
  ⟨stdTriangularLattice, isTriangularLattice_stdTriangularLattice,
    range_unitTrianglePlacement_subset_stdTriangularLattice⟩

private lemma dist_unitTrianglePlacement_of_ne {i j : Fin 3} (hij : i ≠ j) :
    Dist.dist (unitTrianglePlacement i) (unitTrianglePlacement j) = 1 := by
  have hsq : Dist.dist (unitTrianglePlacement i) (unitTrianglePlacement j) ^ 2 = 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [unitTrianglePlacement, div_pow]
    all_goals norm_num
  nlinarith [dist_nonneg (x := unitTrianglePlacement i) (y := unitTrianglePlacement j)]

/-- The unit equilateral triangle `(⊤ : SimpleGraph (Fin 3))` placed via `unitTrianglePlacement`
on `stdTriangularLattice` is a penny drawing. -/
theorem isPennyDrawing_top_fin_three :
    IsPennyDrawing (⊤ : SimpleGraph (Fin 3)) unitTrianglePlacement :=
  IsPennyDrawing.of_dist_eq_one_of_pairwise_one_le_dist
    (fun _ _ hadj ↦ dist_unitTrianglePlacement_of_ne hadj.ne)
    (fun _ _ hij ↦ (dist_unitTrianglePlacement_of_ne hij).ge)

/-- `unitTrianglePlacement` is a matchstick drawing of `(⊤ : SimpleGraph (Fin 3))`. -/
theorem isMatchstickDrawing_top_fin_three :
    IsMatchstickDrawing (⊤ : SimpleGraph (Fin 3)) unitTrianglePlacement :=
  isPennyDrawing_top_fin_three.isMatchstickDrawing

/-- The complete graph `(⊤ : SimpleGraph (Fin 3))` is a penny graph. -/
theorem isPennyGraph_top_fin_three : IsPennyGraph (⊤ : SimpleGraph (Fin 3)) :=
  isPennyDrawing_top_fin_three.isPennyGraph

/-- The complete graph `(⊤ : SimpleGraph (Fin 3))` is a matchstick graph. -/
theorem isMatchstickGraph_top_fin_three : IsMatchstickGraph (⊤ : SimpleGraph (Fin 3)) :=
  isMatchstickDrawing_top_fin_three.isMatchstickGraph

/-- Tightness of Harborth's floor bound `⌊3n - √(12n - 3)⌋₊` at `n = 3`: the complete graph on
`Fin 3` placed on `stdTriangularLattice` achieves `3 = ⌊3 * 3 - √(12 * 3 - 3)⌋₊` edges. -/
theorem card_edgeFinset_top_fin_three_eq_floor :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 ∧
      ⌊3 * (Fintype.card (Fin 3) : ℝ) -
        Real.sqrt (12 * (Fintype.card (Fin 3) : ℝ) - 3)⌋₊ = 3 := by
  refine ⟨by decide, ?_⟩; rw [Fintype.card_fin]
  have hlt : Real.sqrt (12 * ((3 : ℕ) : ℝ) - 3) < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt : 5 < Real.sqrt (12 * ((3 : ℕ) : ℝ) - 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine (Nat.floor_eq_iff (by push_cast at hlt ⊢; linarith)).mpr
    ⟨by push_cast at hlt ⊢; linarith, by push_cast at hgt ⊢; linarith⟩

end PennyBridgesAndTriangle

end Papers.arxiv_2209_09800

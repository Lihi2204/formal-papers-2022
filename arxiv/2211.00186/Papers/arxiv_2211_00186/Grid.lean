module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, "A Proof Without Words:
   Triangles in the Triangular Grid", arXiv:2211.00186 (v1), https://arxiv.org/abs/2211.00186v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.EquilateralSet.Basic
public import PaperLib.Combinatorics.Grid.TriangularGrid
public import PaperLib.Combinatorics.Grid.TriangularLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Triangular Grid Geometry and Equilateral Lattice Triangle Classification

Canonical Euclidean realization of the regular $n$-vertices-per-side triangular grid in
$\mathbb{R}^2$, its equilateral triangle subsets (`equilateralTrianglesInGrid`), bridges to
`Combinatorics.Grid.TriangularVertex`, `SimpleGraph.triangularLatticeGraph`,
`Metric.IsEquilateralSet`, and `Affine.Triangle`, and the exact $60^\circ$ lattice-rotation and
$120^\circ$-sector classification of all equilateral triangles on the triangular lattice.

## Main declarations

- `Papers.arxiv_2211_00186.gridEmbed`: canonical injective embedding of
  $\mathbb{Z} \times \mathbb{Z}$ into $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), with
  squared-distance formula $\Delta x^2 + \Delta x \Delta y + \Delta y^2$ and adjacency bridge to
  `SimpleGraph.triangularLatticeGraph`.
- `Papers.arxiv_2211_00186.triangularGridIndices`,
  `Papers.arxiv_2211_00186.triangularGridPoints`,
  `Papers.arxiv_2211_00186.triangularGridIndicesEquivTriangularVertex`:
  the $n$-vertices-per-side triangular grid region of cardinality $n (n + 1) / 2$ and its canonical
  bijection with `Combinatorics.Grid.TriangularVertex (n - 1)` for $n \ge 1$.
- `Papers.arxiv_2211_00186.equilateralTrianglesInGrid`,
  `Papers.arxiv_2211_00186.mem_equilateralTrianglesInGrid_iff_exists_affineTriangle`:
  all $3$-element equilateral subsets of `triangularGridPoints n` (characterized via both
  `Metric.IsEquilateralSet` and `Affine.Triangle.Equilateral`).
- `Papers.arxiv_2211_00186.latticeRot60`,
  `Papers.arxiv_2211_00186.eq_latticeRot60_or_eq_symm_of_equilateral`,
  `Papers.arxiv_2211_00186.exists_unique_canonical_triangle_params`:
  algebraic classification of equilateral lattice triples via $60^\circ$ lattice rotation and
  unique canonical $120^\circ$-sector coordinates $(x_{\min}, y_{\min}, s, t)$.

## Source correspondence

Formalizes the geometric carrier and lattice-classification backbone underlying the theorem and
figures of `main.tex` (`arXiv:2211.00186v1`, lines 31–43;
`assets/triangles_in_triangles_subset.pdf`, `assets/triangles_in_triangles.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_00186

open Combinatorics.Grid PaperLib

/-! ### 1. Canonical Lattice Embedding in Euclidean Plane -/

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma gridEmbed_inj_aux {p q : ℤ × ℤ}
    (h : (!₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2] :
        EuclideanSpace ℝ (Fin 2)) =
      !₂[(q.1 : ℝ) + (q.2 : ℝ) / 2, (q.2 : ℝ) * Real.sqrt 3 / 2]) : p = q := by
  have h1 : (p.2 : ℝ) * Real.sqrt 3 / 2 = (q.2 : ℝ) * Real.sqrt 3 / 2 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hp2 : (p.2 : ℝ) = (q.2 : ℝ) := by
    apply mul_right_cancel₀ hsqrt
    linarith
  have h0 : (p.1 : ℝ) + (p.2 : ℝ) / 2 = (q.1 : ℝ) + (q.2 : ℝ) / 2 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hp1 : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  exact Prod.ext (Int.cast_injective hp1) (Int.cast_injective hp2)

/-- Canonical embedding of the triangular lattice $\mathbb{Z} \times \mathbb{Z}$ into
$\mathbb{R}^2$, sending $(a, b)$ to $(a + b / 2,\; b \sqrt{3} / 2)$. -/
noncomputable def gridEmbed : ℤ × ℤ ↪ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2]
  inj' _ _ h := gridEmbed_inj_aux h

/-- Definitional expansion of `gridEmbed`. -/
theorem gridEmbed_def (p : ℤ × ℤ) :
    gridEmbed p = !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2] := by
  rfl

/-- First coordinate of `gridEmbed p`. -/
@[simp, grind =]
theorem gridEmbed_apply_zero (p : ℤ × ℤ) :
    gridEmbed p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by
  rfl

/-- Second coordinate of `gridEmbed p`. -/
@[simp, grind =]
theorem gridEmbed_apply_one (p : ℤ × ℤ) :
    gridEmbed p 1 = (p.2 : ℝ) * Real.sqrt 3 / 2 := by
  rfl

/-- Additivity of `gridEmbed` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
theorem gridEmbed_add (p q : ℤ × ℤ) :
    gridEmbed (p + q) = gridEmbed p + gridEmbed q := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Subtraction compatibility of `gridEmbed` on $\mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
theorem gridEmbed_sub (p q : ℤ × ℤ) :
    gridEmbed (p - q) = gridEmbed p - gridEmbed q := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `gridEmbed` sends $(0, 0)$ to the origin of $\mathbb{R}^2$. -/
@[simp, grind =]
theorem gridEmbed_zero : gridEmbed 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Exact integer quadratic norm `a^2 + a * b + b^2` for a lattice vector `(a, b)`. -/
def latticeNormSq (v : ℤ × ℤ) : ℤ :=
  v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2

/-- Definitional unfolding of `latticeNormSq`. -/
theorem latticeNormSq_def (v : ℤ × ℤ) :
    latticeNormSq v = v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 := by
  rfl

/-- Evaluation of `latticeNormSq` on `(a, b)`. -/
@[simp, grind =]
theorem latticeNormSq_mk (a b : ℤ) :
    latticeNormSq (a, b) = a ^ 2 + a * b + b ^ 2 := by
  rfl

/-- Twice `latticeNormSq v` equals `v.1^2 + v.2^2 + (v.1 + v.2)^2`. -/
theorem two_mul_latticeNormSq (v : ℤ × ℤ) :
    2 * latticeNormSq v = v.1 ^ 2 + v.2 ^ 2 + (v.1 + v.2) ^ 2 := by
  rw [latticeNormSq_def]
  ring

/-- `latticeNormSq v` is always nonnegative. -/
theorem latticeNormSq_nonneg (v : ℤ × ℤ) : 0 ≤ latticeNormSq v := by
  have h := two_mul_latticeNormSq v
  nlinarith [sq_nonneg v.1, sq_nonneg v.2, sq_nonneg (v.1 + v.2)]

/-- `latticeNormSq v` is strictly positive whenever `v ≠ 0`. -/
theorem latticeNormSq_pos {v : ℤ × ℤ} (hv : v ≠ 0) : 0 < latticeNormSq v := by
  have h := two_mul_latticeNormSq v
  by_contra hle
  have hz : v.1 ^ 2 + v.2 ^ 2 + (v.1 + v.2) ^ 2 ≤ 0 := by linarith
  have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2, sq_nonneg (v.1 + v.2)]
  have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2, sq_nonneg (v.1 + v.2)]
  exact hv (Prod.ext hv1 hv2)

/-- Squared Euclidean norm of `gridEmbed v` equals `(latticeNormSq v : ℝ)`. -/
theorem norm_sq_gridEmbed (v : ℤ × ℤ) :
    ‖gridEmbed v‖ ^ 2 = (latticeNormSq v : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, gridEmbed_apply_zero, gridEmbed_apply_one,
    latticeNormSq_def]
  have h3 : Real.sqrt 3 ^ 2 = 3 := sqrt_three_sq
  push_cast
  linear_combination ((v.2 : ℝ) ^ 2 / 4) * h3

/-- Squared Euclidean distance between `gridEmbed p` and `gridEmbed q`. -/
theorem dist_sq_gridEmbed (p q : ℤ × ℤ) :
    dist (gridEmbed p) (gridEmbed q) ^ 2 = (latticeNormSq (p - q) : ℝ) := by
  rw [dist_eq_norm, ← gridEmbed_sub, norm_sq_gridEmbed]

/-- Unit-distance adjacency under `gridEmbed` coincides with `SimpleGraph.triangularLatticeGraph`
under the shear `(a, b) ↦ (a + b, b)`. -/
theorem triangularLatticeGraph_adj_iff_dist_gridEmbed_eq_one (p q : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj (p.1 + p.2, p.2) (q.1 + q.2, q.2) ↔
      dist (gridEmbed p) (gridEmbed q) = 1 := by
  rw [SimpleGraph.triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
  have hdist : dist (gridEmbed p) (gridEmbed q) = 1 ↔ dist (gridEmbed p) (gridEmbed q) ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow],
     fun h ↦ by nlinarith [dist_nonneg (x := gridEmbed p) (y := gridEmbed q)]⟩
  rw [hdist, dist_sq_gridEmbed, Int.cast_eq_one, latticeNormSq_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have hsub2 : p.1 + p.2 - (q.1 + q.2) - (p.2 - q.2) = p.1 - q.1 := by omega
  have hsub1 : p.1 + p.2 - (q.1 + q.2) = (p.1 - q.1) + (p.2 - q.2) := by omega
  rw [hsub2, hsub1]
  generalize p.1 - q.1 = dx
  generalize p.2 - q.2 = dy
  constructor
  · intro hmax
    rcases (show dx = -1 ∨ dx = 0 ∨ dx = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
      omega
  · intro hq
    have h2 : dx ^ 2 + dy ^ 2 + (dx + dy) ^ 2 = 2 := by linarith
    have hdx : -1 ≤ dx ∧ dx ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hdy : -1 ≤ dy ∧ dy ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases (show dx = -1 ∨ dx = 0 ∨ dx = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show dy = -1 ∨ dy = 0 ∨ dy = 1 by omega) with rfl | rfl | rfl <;>
      omega

/-! ### 2. The $n$-Vertices-per-Side Triangular Grid Region -/

/-- Integer lattice coordinates `(a, b) ∈ ℤ × ℤ` in the regular triangular region with `n`
vertices on each side (`0 ≤ a`, `0 ≤ b`, `a + b < n`). -/
def triangularGridIndices (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n).filter fun p ↦ p.1 + p.2 < (n : ℤ)

/-- Definitional unfolding of `triangularGridIndices`. -/
theorem triangularGridIndices_def (n : ℕ) :
    triangularGridIndices n =
      (Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n).filter fun p ↦ p.1 + p.2 < (n : ℤ) := by
  rfl

/-- Membership characterization for `triangularGridIndices n`. -/
@[simp, grind =]
theorem mem_triangularGridIndices {n : ℕ} {p : ℤ × ℤ} :
    p ∈ triangularGridIndices n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ) := by
  rw [triangularGridIndices_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_Ico]
  omega

/-- For `n = 0`, `triangularGridIndices 0` is empty. -/
@[simp]
theorem triangularGridIndices_zero : triangularGridIndices 0 = ∅ := by
  ext p
  rw [mem_triangularGridIndices]
  simp only [Finset.notMem_empty, iff_false]
  omega

/-- Canonical equivalence between `triangularGridIndices n` and `TriangularVertex (n - 1)` when
`1 ≤ n`. -/
def triangularGridIndicesEquivTriangularVertex (n : ℕ) (hn : 1 ≤ n) :
    { p : ℤ × ℤ // p ∈ triangularGridIndices n } ≃ TriangularVertex (n - 1) where
  toFun p :=
    { fst := p.1.1.toNat
      snd := p.1.2.toNat
      sum_le := by
        have hp := mem_triangularGridIndices.mp p.2
        omega }
  invFun v :=
    ⟨((v.fst : ℤ), (v.snd : ℤ)), by
      rw [mem_triangularGridIndices]
      have hv := v.sum_le
      omega⟩
  left_inv p := by
    apply Subtype.ext
    have hp := mem_triangularGridIndices.mp p.2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  right_inv v := by
    ext <;> simp

/-- Number of lattice points in `triangularGridIndices n` is `n * (n + 1) / 2`. -/
theorem card_triangularGridIndices (n : ℕ) :
    (triangularGridIndices n).card = n * (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have heq : (triangularGridIndices n).card = Fintype.card (TriangularVertex (n - 1)) := by
      rw [← Fintype.card_coe (triangularGridIndices n)]
      exact Fintype.card_congr (triangularGridIndicesEquivTriangularVertex n hn)
    rw [heq, card_triangularVertex]
    have h1 : n - 1 + 1 = n := by omega
    have h2 : n - 1 + 2 = n + 1 := by omega
    rw [h1, h2]

/-- The finite set of Euclidean vertices in $\mathbb{R}^2$ forming the regular triangular grid
region with `n` vertices on each side. -/
noncomputable def triangularGridPoints (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (triangularGridIndices n).map gridEmbed

/-- Definitional unfolding of `triangularGridPoints`. -/
theorem triangularGridPoints_def (n : ℕ) :
    triangularGridPoints n = (triangularGridIndices n).map gridEmbed := by
  rfl

/-- Membership characterization for `triangularGridPoints n`. -/
@[simp, grind =]
theorem mem_triangularGridPoints {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ triangularGridPoints n ↔ ∃ p ∈ triangularGridIndices n, gridEmbed p = x := by
  simp [triangularGridPoints_def]

/-- Number of vertices in `triangularGridPoints n` is `n * (n + 1) / 2`. -/
theorem card_triangularGridPoints (n : ℕ) :
    (triangularGridPoints n).card = n * (n + 1) / 2 := by
  rw [triangularGridPoints_def, Finset.card_map, card_triangularGridIndices]

/-! ### 3. Equilateral Triangles in the Grid -/

/-- The finite set of all equilateral triangles (as unordered $3$-element vertex subsets) whose
vertices belong to the $n$-vertices-per-side triangular grid `triangularGridPoints n`. -/
noncomputable def equilateralTrianglesInGrid (n : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact ((triangularGridPoints n).powersetCard 3).filter fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
    ∃ r : ℝ, Metric.IsEquilateralSet r (T : Set (EuclideanSpace ℝ (Fin 2)))

/-- Membership characterization for `equilateralTrianglesInGrid n`. -/
@[simp, grind =]
theorem mem_equilateralTrianglesInGrid_iff {n : ℕ} {T : Finset (EuclideanSpace ℝ (Fin 2))} :
    T ∈ equilateralTrianglesInGrid n ↔
      T ⊆ triangularGridPoints n ∧ T.card = 3 ∧
        ∃ r : ℝ, Metric.IsEquilateralSet r (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  simp only [equilateralTrianglesInGrid, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private lemma affineIndependent_of_pairwise_dist_eq {r : ℝ} (hr : 0 < r)
    {pts : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdist : ∀ i j : Fin 3, i ≠ j → dist (pts i) (pts j) = r) :
    AffineIndependent ℝ pts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 2, Fintype.linearIndependent_iff]
  intro g hg
  let u : EuclideanSpace ℝ (Fin 2) := pts 0 -ᵥ pts 2
  let v : EuclideanSpace ℝ (Fin 2) := pts 1 -ᵥ pts 2
  have huniv : (Finset.univ : Finset { i : Fin 3 // i ≠ 2 }) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨i, hi⟩
    fin_cases i
    · simp
    · simp
    · exact (hi rfl).elim
  change ∑ i : { i : Fin 3 // i ≠ 2 }, g i • (pts i.1 -ᵥ pts 2) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  set a : ℝ := g ⟨0, by decide⟩
  set b : ℝ := g ⟨1, by decide⟩
  have hlin : a • u + b • v = 0 := hg
  have hu2 : ‖u‖ ^ 2 = r ^ 2 := by
    rw [show ‖u‖ = dist (pts 0) (pts 2) from (dist_eq_norm_vsub _ _ _).symm,
      hdist 0 2 (by decide)]
  have hv2 : ‖v‖ ^ 2 = r ^ 2 := by
    rw [show ‖v‖ = dist (pts 1) (pts 2) from (dist_eq_norm_vsub _ _ _).symm,
      hdist 1 2 (by decide)]
  have huv2 : ‖u - v‖ ^ 2 = r ^ 2 := by
    have huv_eq : u - v = pts 0 -ᵥ pts 1 := by simp [u, v, vsub_eq_sub]
    rw [huv_eq, show ‖pts 0 -ᵥ pts 1‖ = dist (pts 0) (pts 1) from (dist_eq_norm_vsub _ _ _).symm,
      hdist 0 1 (by decide)]
  have hnorm_sub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hinner : inner ℝ u v = r ^ 2 / 2 := by linarith
  have hi_u : inner ℝ u (a • u + b • v) = 0 := by rw [hlin, inner_zero_right]
  have hi_v : inner ℝ v (a • u + b • v) = 0 := by rw [hlin, inner_zero_right]
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hu2,
    hinner] at hi_u
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hv2,
    real_inner_comm, hinner] at hi_v
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ha : a = 0 := by
    have hdiff : (3 / 4 : ℝ) * r ^ 2 * a = 0 := by linear_combination hi_u - 1 / 2 * hi_v
    rcases mul_eq_zero.mp hdiff with h34 | ha0
    · linarith
    · exact ha0
  have hb : b = 0 := by
    have hcomb' : r ^ 2 * b = 0 := by rw [ha] at hi_v; linarith
    rcases mul_eq_zero.mp hcomb' with hr0 | hb0
    · exact (hr2.ne' hr0).elim
    · exact hb0
  rintro ⟨i, hi⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact absurd rfl hi

/-- Equivalence between `equilateralTrianglesInGrid n` and $3$-vertex sets of equilateral
`Affine.Triangle`s lying inside `triangularGridPoints n`. -/
theorem mem_equilateralTrianglesInGrid_iff_exists_affineTriangle {n : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin 2))} :
    T ∈ equilateralTrianglesInGrid n ↔
      T ⊆ triangularGridPoints n ∧
        ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
          t.Equilateral ∧ Set.range t.points = (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_equilateralTrianglesInGrid_iff]
  simp only [Metric.isEquilateralSet_iff]
  constructor
  · rintro ⟨hsub, hcard, r, hrpos, hpair⟩
    refine ⟨hsub, ?_⟩
    have hcard_coe : Fintype.card T = 3 := by simpa using hcard
    let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hcard_coe).symm
    let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i : EuclideanSpace ℝ (Fin 2))
    have hdist : ∀ i j : Fin 3, i ≠ j → dist (pts i) (pts j) = r := fun i j hij ↦
      hpair (e i).2 (e j).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hij))
    let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨pts, affineIndependent_of_pairwise_dist_eq hrpos hdist⟩
    refine ⟨t, ⟨r, hdist⟩, ?_⟩
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp [t, pts]⟩
  · rintro ⟨hsub, t, ⟨r, heq⟩, hrange⟩
    refine ⟨hsub, ?_, ?_⟩
    · have hset : (T : Set (EuclideanSpace ℝ (Fin 2))) = Set.range t.points := hrange.symm
      have hcard_set : (T : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 := by
        rw [hset, Set.ncard_range_of_injective t.independent.injective, Nat.card_fin]
      simpa [Set.ncard_coe_finset] using hcard_set
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      have hrpos : 0 < r := by
        rw [← heq 0 1 h01, dist_pos]
        exact t.independent.injective.ne h01
      refine ⟨r, hrpos, ?_⟩
      intro x hx y hy hxy
      rw [← hrange] at hx hy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      have hij : i ≠ j := fun h ↦ hxy (congrArg t.points h)
      exact heq i j hij

/-! ### 4. Lattice $60^\circ$ Rotation and Equilateral Classification -/

/-- Counterclockwise $60^\circ$ lattice rotation on $\mathbb{Z} \times \mathbb{Z}$, sending
$(u, v) \mapsto (-v, u + v)$. -/
def latticeRot60 (v : ℤ × ℤ) : ℤ × ℤ :=
  (-v.2, v.1 + v.2)

/-- Definitional unfolding of `latticeRot60`. -/
theorem latticeRot60_def (v : ℤ × ℤ) : latticeRot60 v = (-v.2, v.1 + v.2) := by
  rfl

/-- Coordinate evaluation of `latticeRot60`. -/
@[simp, grind =]
theorem latticeRot60_mk (u v : ℤ) : latticeRot60 (u, v) = (-v, u + v) := by
  rfl

/-- Applying `latticeRot60` twice yields the $120^\circ$ lattice rotation
`(u, v) ↦ (-u - v, u)`. -/
@[simp, grind =]
theorem latticeRot60_twice (v : ℤ × ℤ) :
    latticeRot60 (latticeRot60 v) = (-v.1 - v.2, v.1) := by
  rcases v with ⟨x, y⟩
  simp only [latticeRot60_def]
  exact Prod.ext (by ring) (by ring)

/-- Applying `latticeRot60` three times yields central inversion `-v`. -/
theorem latticeRot60_three (v : ℤ × ℤ) :
    latticeRot60 (latticeRot60 (latticeRot60 v)) = -v := by
  apply Prod.ext
  · simp only [latticeRot60_def, Prod.fst_neg]; ring
  · simp only [latticeRot60_def, Prod.snd_neg]; ring

/-- `latticeRot60` preserves `latticeNormSq`. -/
@[simp, grind =]
theorem latticeNormSq_latticeRot60 (v : ℤ × ℤ) :
    latticeNormSq (latticeRot60 v) = latticeNormSq v := by
  rcases v with ⟨x, y⟩
  simp only [latticeNormSq_def, latticeRot60_def]
  ring

/-- `latticeRot60` satisfies `latticeNormSq (latticeRot60 v - v) = latticeNormSq v`. -/
theorem latticeNormSq_latticeRot60_sub (v : ℤ × ℤ) :
    latticeNormSq (latticeRot60 v - v) = latticeNormSq v := by
  rcases v with ⟨x, y⟩
  simp only [latticeNormSq_def, latticeRot60_def, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma equilateral_lattice_det_eq_zero_or_neg (u v : ℤ × ℤ)
    (huv : latticeNormSq u = latticeNormSq v)
    (hsub : latticeNormSq (u - v) = latticeNormSq u) :
    (u.1 * v.2 - u.2 * v.1 = latticeNormSq u) ∨
      (u.1 * v.2 - u.2 * v.1 = -latticeNormSq u) := by
  set nu : ℤ := latticeNormSq u
  set nv : ℤ := latticeNormSq v
  set A : ℤ := 2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2
  set B : ℤ := u.1 * v.2 - u.2 * v.1
  have hsub_id : latticeNormSq (u - v) = nu + nv - A := by
    simp only [nu, nv, A, latticeNormSq_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have hA : A = nu := by linarith
  have hlag : A ^ 2 + 3 * B ^ 2 = 4 * nu * nv := by
    simp only [A, B, nu, nv, latticeNormSq_def]
    ring
  have hB2 : B ^ 2 = nu ^ 2 := by
    rw [hA, ← huv] at hlag
    linarith
  have hfac : (B - nu) * (B + nu) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hm | hp
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private lemma eq_latticeRot60_of_det_eq {u v : ℤ × ℤ}
    (huv : latticeNormSq u = latticeNormSq v)
    (hsub : latticeNormSq (u - v) = latticeNormSq u)
    (hdet : u.1 * v.2 - u.2 * v.1 = latticeNormSq u) :
    v = latticeRot60 u := by
  set d : ℤ × ℤ := v - latticeRot60 u
  have hd_id : 2 * latticeNormSq d =
      2 * latticeNormSq u + 2 * latticeNormSq v -
        (2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2) -
        3 * (u.1 * v.2 - u.2 * v.1) := by
    simp only [d, latticeNormSq_def, latticeRot60_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have hsub_id : latticeNormSq (u - v) =
      latticeNormSq u + latticeNormSq v -
        (2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2) := by
    simp only [latticeNormSq_def, Prod.fst_sub, Prod.snd_sub]
    ring
  have hnorm0 : latticeNormSq d = 0 := by linarith
  have hd0 : d = 0 := by
    by_contra hne
    exact absurd (latticeNormSq_pos hne) (by omega)
  exact sub_eq_zero.mp hd0

/-- **Equilateral lattice rotation theorem**: if nonzero lattice vectors `u, v : ℤ × ℤ` span an
equilateral triangle with the origin under `gridEmbed`, then `v = latticeRot60 u` or
`u = latticeRot60 v`. -/
theorem eq_latticeRot60_or_eq_symm_of_equilateral (u v : ℤ × ℤ)
    (hd1 : dist (gridEmbed u) 0 = dist (gridEmbed v) 0)
    (hd2 : dist (gridEmbed u) (gridEmbed v) = dist (gridEmbed u) 0) :
    v = latticeRot60 u ∨ u = latticeRot60 v := by
  have hsq1 : dist (gridEmbed u) 0 ^ 2 = dist (gridEmbed v) 0 ^ 2 := by rw [hd1]
  have hsq2 : dist (gridEmbed u) (gridEmbed v) ^ 2 = dist (gridEmbed u) 0 ^ 2 := by rw [hd2]
  rw [← gridEmbed_zero, dist_sq_gridEmbed, dist_sq_gridEmbed, sub_zero, sub_zero] at hsq1
  rw [← gridEmbed_zero, dist_sq_gridEmbed, dist_sq_gridEmbed, sub_zero] at hsq2
  have huv : latticeNormSq u = latticeNormSq v := by exact_mod_cast hsq1
  have hsub : latticeNormSq (u - v) = latticeNormSq u := by exact_mod_cast hsq2
  rcases equilateral_lattice_det_eq_zero_or_neg u v huv hsub with hpos | hneg
  · exact Or.inl (eq_latticeRot60_of_det_eq huv hsub hpos)
  · refine Or.inr (eq_latticeRot60_of_det_eq huv.symm ?_ ?_)
    · rw [show v - u = -(u - v) by simp]
      have : latticeNormSq (-(u - v)) = latticeNormSq (u - v) := by
        simp only [latticeNormSq_def, Prod.fst_neg, Prod.snd_neg]; ring
      omega
    · have : v.1 * u.2 - v.2 * u.1 = -(u.1 * v.2 - u.2 * v.1) := by ring
      omega

/-- $120^\circ$-sector partition lemma: for any nonzero vector `u : ℤ × ℤ`, among the three cyclic
edge vectors `u`, `latticeRot60^[2] u`, and `latticeRot60^[4] u`, exactly one satisfies
`0 ≤ w.2 ∧ 0 < w.1 + w.2`. -/
theorem exists_unique_sector_of_ne_zero {u : ℤ × ℤ} (hu : u ≠ 0) :
    (0 ≤ u.2 ∧ 0 < u.1 + u.2) ∨
      (0 ≤ (latticeRot60 (latticeRot60 u)).2 ∧
        0 < (latticeRot60 (latticeRot60 u)).1 + (latticeRot60 (latticeRot60 u)).2) ∨
      (0 ≤ (latticeRot60 (latticeRot60 (latticeRot60 (latticeRot60 u)))).2 ∧
        0 < (latticeRot60 (latticeRot60 (latticeRot60 (latticeRot60 u)))).1 +
          (latticeRot60 (latticeRot60 (latticeRot60 (latticeRot60 u)))).2) := by
  rcases u with ⟨x, y⟩
  simp only [latticeRot60_twice]
  have hne : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ ↦ hu (Prod.ext hx hy)
  by_cases h1 : 0 ≤ y ∧ 0 < x + y
  · exact Or.inl h1
  · by_cases h2 : y < 0 ∧ 0 ≤ x
    · refine Or.inr (Or.inl ⟨h2.2, by omega⟩)
    · refine Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Uniqueness of the $120^\circ$-sector condition across cyclic shifts of an equilateral triple. -/
theorem not_sector_and_rot120_sector (u : ℤ × ℤ) :
    ¬ ((0 ≤ u.2 ∧ 0 < u.1 + u.2) ∧
        (0 ≤ (latticeRot60 (latticeRot60 u)).2 ∧
          0 < (latticeRot60 (latticeRot60 u)).1 + (latticeRot60 (latticeRot60 u)).2)) := by
  rcases u with ⟨x, y⟩
  simp only [latticeRot60_twice]
  omega

/-- Every equilateral lattice triple `{p₀, p₁, p₂}` admits a unique canonical counterclockwise
representative `(p₀', p₁', p₂')` with `p₁' - p₀' = (t - s, s)` and `p₂' - p₀' = (-s, t)` for
unique `xMin yMin : ℤ` and `s t : ℕ` with `1 ≤ t`. -/
theorem exists_unique_canonical_triangle_params {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : T.card = 3) (r : ℝ)
    (hr : Metric.IsEquilateralSet r (T : Set (EuclideanSpace ℝ (Fin 2))))
    (hsub : ∀ x ∈ T, ∃ p : ℤ × ℤ, gridEmbed p = x) :
    ∃! q : ℤ × ℤ × ℕ × ℕ,
      1 ≤ q.2.2.2 ∧
        T = {gridEmbed (q.1 + (q.2.2.1 : ℤ), q.2.1),
             gridEmbed (q.1 + (q.2.2.2 : ℤ), q.2.1 + (q.2.2.1 : ℤ)),
             gridEmbed (q.1, q.2.1 + (q.2.2.2 : ℤ))} := by
  have hcard_coe : Fintype.card T = 3 := by simpa using hcard
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hcard_coe).symm
  choose p_fun hp_fun using fun i : Fin 3 ↦ hsub (e i).1 (e i).2
  let q0 : ℤ × ℤ := p_fun 0
  let q1 : ℤ × ℤ := p_fun 1
  let q2 : ℤ × ℤ := p_fun 2
  have hT_eq : T = {gridEmbed q0, gridEmbed q1, gridEmbed q2} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      generalize hi_eq : e.symm ⟨x, hx⟩ = i
      have hxi : (e i : EuclideanSpace ℝ (Fin 2)) = x := by rw [← hi_eq]; simp
      fin_cases i
      · exact Or.inl ((hp_fun 0).trans hxi).symm
      · exact Or.inr (Or.inl ((hp_fun 1).trans hxi).symm)
      · exact Or.inr (Or.inr ((hp_fun 2).trans hxi).symm)
    · rintro (rfl | rfl | rfl)
      · rw [hp_fun 0]; exact (e 0).2
      · rw [hp_fun 1]; exact (e 1).2
      · rw [hp_fun 2]; exact (e 2).2
  have hd01 : dist (gridEmbed q0) (gridEmbed q1) = r :=
    hr.dist_eq (hp_fun 0 ▸ (e 0).2) (hp_fun 1 ▸ (e 1).2)
      (hp_fun 0 ▸ hp_fun 1 ▸ Subtype.coe_ne_coe.mpr (e.injective.ne (by decide)))
  have hd02 : dist (gridEmbed q0) (gridEmbed q2) = r :=
    hr.dist_eq (hp_fun 0 ▸ (e 0).2) (hp_fun 2 ▸ (e 2).2)
      (hp_fun 0 ▸ hp_fun 2 ▸ Subtype.coe_ne_coe.mpr (e.injective.ne (by decide)))
  have hd12 : dist (gridEmbed q1) (gridEmbed q2) = r :=
    hr.dist_eq (hp_fun 1 ▸ (e 1).2) (hp_fun 2 ▸ (e 2).2)
      (hp_fun 1 ▸ hp_fun 2 ▸ Subtype.coe_ne_coe.mpr (e.injective.ne (by decide)))
  have hq01 : q1 ≠ q0 := fun h ↦ by
    have : gridEmbed q1 = gridEmbed q0 := congrArg gridEmbed h
    rw [this, dist_self] at hd01
    exact hr.pos.ne hd01
  have hrot_raw : q2 - q0 = latticeRot60 (q1 - q0) ∨ q1 - q0 = latticeRot60 (q2 - q0) := by
    apply eq_latticeRot60_or_eq_symm_of_equilateral (q1 - q0) (q2 - q0)
    · rw [dist_eq_norm, dist_eq_norm, gridEmbed_sub, gridEmbed_sub, sub_zero, sub_zero,
        ← dist_eq_norm, ← dist_eq_norm, dist_comm (gridEmbed q1), dist_comm (gridEmbed q2),
        hd01, hd02]
    · rw [dist_eq_norm, dist_eq_norm, gridEmbed_sub, gridEmbed_sub, sub_zero,
        sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, hd12,
        dist_comm (gridEmbed q1), hd01]
  have exists_ccw : ∃ P₀ P₁ P₂ : ℤ × ℤ,
      T = {gridEmbed P₀, gridEmbed P₁, gridEmbed P₂} ∧
        P₁ ≠ P₀ ∧ P₂ - P₀ = latticeRot60 (P₁ - P₀) := by
    rcases hrot_raw with h | h
    · exact ⟨q0, q1, q2, hT_eq, hq01, h⟩
    · refine ⟨q0, q2, q1, ?_, fun h02 ↦ ?_, h⟩
      · rw [hT_eq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · have : gridEmbed q2 = gridEmbed q0 := congrArg gridEmbed h02
        rw [this, dist_self] at hd02
        exact hr.pos.ne hd02
  rcases exists_ccw with ⟨P₀, P₁, P₂, hTP, hP01, hP⟩
  have hP1 : P₂.1 - P₀.1 = -(P₁.2 - P₀.2) := by
    simpa [latticeRot60_def] using congrArg Prod.fst hP
  have hP2 : P₂.2 - P₀.2 = (P₁.1 - P₀.1) + (P₁.2 - P₀.2) := by
    simpa [latticeRot60_def] using congrArg Prod.snd hP
  have h21 : P₂ - P₁ = latticeRot60 (latticeRot60 (P₁ - P₀)) := by
    apply Prod.ext <;>
      simp only [latticeRot60_twice, Prod.fst_sub, Prod.snd_sub] <;> omega
  have hcycle1 : P₀ - P₁ = latticeRot60 (P₂ - P₁) := by
    apply Prod.ext <;>
      simp only [latticeRot60_def, Prod.fst_sub, Prod.snd_sub] <;> omega
  have h4 : P₀ - P₂ = latticeRot60 (latticeRot60 (latticeRot60 (latticeRot60 (P₁ - P₀)))) := by
    apply Prod.ext <;>
      simp only [latticeRot60_twice, Prod.fst_sub, Prod.snd_sub] <;> omega
  have hcycle2 : P₁ - P₂ = latticeRot60 (P₀ - P₂) := by
    apply Prod.ext <;>
      simp only [latticeRot60_def, Prod.fst_sub, Prod.snd_sub] <;> omega
  have hsector := exists_unique_sector_of_ne_zero (sub_ne_zero.mpr hP01)
  have exists_canon : ∃ xMin yMin : ℤ, ∃ s t : ℕ, 1 ≤ t ∧
      T = {gridEmbed (xMin + (s : ℤ), yMin),
           gridEmbed (xMin + (t : ℤ), yMin + (s : ℤ)),
           gridEmbed (xMin, yMin + (t : ℤ))} := by
    have extract : ∀ A₀ A₁ A₂ : ℤ × ℤ,
        T = {gridEmbed A₀, gridEmbed A₁, gridEmbed A₂} →
        A₂ - A₀ = latticeRot60 (A₁ - A₀) →
        0 ≤ (A₁ - A₀).2 → 0 < (A₁ - A₀).1 + (A₁ - A₀).2 →
        ∃ xMin yMin : ℤ, ∃ s t : ℕ, 1 ≤ t ∧
          T = {gridEmbed (xMin + (s : ℤ), yMin),
               gridEmbed (xMin + (t : ℤ), yMin + (s : ℤ)),
               gridEmbed (xMin, yMin + (t : ℤ))} := by
      intro A₀ A₁ A₂ hTA hAr hy2 hy12
      have h1 : A₂.1 - A₀.1 = -(A₁.2 - A₀.2) := by
        simpa [latticeRot60_def] using congrArg Prod.fst hAr
      have h2 : A₂.2 - A₀.2 = (A₁.1 - A₀.1) + (A₁.2 - A₀.2) := by
        simpa [latticeRot60_def] using congrArg Prod.snd hAr
      dsimp only [Prod.fst_sub, Prod.snd_sub] at hy2 hy12
      refine ⟨A₂.1, A₀.2, (A₁.2 - A₀.2).toNat, ((A₁.1 - A₀.1) + (A₁.2 - A₀.2)).toNat,
        by omega, ?_⟩
      have hA₀ : A₀ = (A₂.1 + ((A₁.2 - A₀.2).toNat : ℤ), A₀.2) :=
        Prod.ext (by omega) rfl
      have hA₁ : A₁ = (A₂.1 + (((A₁.1 - A₀.1) + (A₁.2 - A₀.2)).toNat : ℤ),
          A₀.2 + ((A₁.2 - A₀.2).toNat : ℤ)) :=
        Prod.ext (by omega) (by omega)
      have hA₂ : A₂ = (A₂.1, A₀.2 + (((A₁.1 - A₀.1) + (A₁.2 - A₀.2)).toNat : ℤ)) :=
        Prod.ext rfl (by omega)
      rw [hTA, ← hA₀, ← hA₁, ← hA₂]
    rcases hsector with h0 | h1 | h2
    · exact extract P₀ P₁ P₂ hTP hP h0.1 h0.2
    · refine extract P₁ P₂ P₀ ?_ hcycle1 (by rw [h21]; exact h1.1) (by rw [h21]; exact h1.2)
      · rw [hTP]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine extract P₂ P₀ P₁ ?_ hcycle2 (by rw [h4]; exact h2.1) (by rw [h4]; exact h2.2)
      · rw [hTP]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases exists_canon with ⟨xMin, yMin, s, t, ht, hTcanon⟩
  refine ⟨(xMin, yMin, s, t), ⟨ht, hTcanon⟩, ?_⟩
  rintro ⟨x', y', s', t'⟩ ⟨ht', hT'⟩
  dsimp only at ht' hT'
  have hmem_sets :
      ({(x' + (s' : ℤ), y'), (x' + (t' : ℤ), y' + (s' : ℤ)), (x', y' + (t' : ℤ))} :
          Finset (ℤ × ℤ)) =
        {(xMin + (s : ℤ), yMin), (xMin + (t : ℤ), yMin + (s : ℤ)), (xMin, yMin + (t : ℤ))} := by
    ext p
    have hp := congrArg (fun S ↦ gridEmbed p ∈ S) (hT'.symm.trans hTcanon)
    simpa [gridEmbed.injective.eq_iff] using hp
  have hx_eq : x' = xMin := by
    have hle1 : xMin ≤ x' := by
      have hp : (x', y' + (t' : ℤ)) ∈
          ({(xMin + (s : ℤ), yMin), (xMin + (t : ℤ), yMin + (s : ℤ)), (xMin, yMin + (t : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [← hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hle2 : x' ≤ xMin := by
      have hp : (xMin, yMin + (t : ℤ)) ∈
          ({(x' + (s' : ℤ), y'), (x' + (t' : ℤ), y' + (s' : ℤ)), (x', y' + (t' : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    omega
  have hy_eq : y' = yMin := by
    have hle1 : yMin ≤ y' := by
      have hp : (x' + (s' : ℤ), y') ∈
          ({(xMin + (s : ℤ), yMin), (xMin + (t : ℤ), yMin + (s : ℤ)), (xMin, yMin + (t : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [← hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hle2 : y' ≤ yMin := by
      have hp : (xMin + (s : ℤ), yMin) ∈
          ({(x' + (s' : ℤ), y'), (x' + (t' : ℤ), y' + (s' : ℤ)), (x', y' + (t' : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    omega
  subst hx_eq hy_eq
  have hw_eq : s' + t' = s + t := by
    have hle1 : s' + t' ≤ s + t := by
      have hp : (x' + (t' : ℤ), y' + (s' : ℤ)) ∈
          ({(x' + (s : ℤ), y'), (x' + (t : ℤ), y' + (s : ℤ)), (x', y' + (t : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [← hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hle2 : s + t ≤ s' + t' := by
      have hp : (x' + (t : ℤ), y' + (s : ℤ)) ∈
          ({(x' + (s' : ℤ), y'), (x' + (t' : ℤ), y' + (s' : ℤ)), (x', y' + (t' : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    omega
  have hs_eq : s' = s := by
    have hle1 : s ≤ s' := by
      have hp : (x' + (s' : ℤ), y') ∈
          ({(x' + (s : ℤ), y'), (x' + (t : ℤ), y' + (s : ℤ)), (x', y' + (t : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [← hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hle2 : s' ≤ s := by
      have hp : (x' + (s : ℤ), y') ∈
          ({(x' + (s' : ℤ), y'), (x' + (t' : ℤ), y' + (s' : ℤ)), (x', y' + (t' : ℤ))} :
            Finset (ℤ × ℤ)) := by
        rw [hmem_sets]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    omega
  have ht_eq : t' = t := by omega
  subst hs_eq ht_eq
  rfl

end Papers.arxiv_2211_00186

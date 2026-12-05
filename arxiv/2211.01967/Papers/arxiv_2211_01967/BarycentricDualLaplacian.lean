module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01967.TriangulationLaplacian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barycentric Dual Cotangent Laplacian, Sub-Triangle Stiffness, and Tetrahedron Witnesses

This module extends `Papers.arxiv_2211_01967.TriangulationLaplacian` with the barycentric
refinement formulas, dual pyramid assembly, and regular tetrahedron witnesses from Section 2.4
(Eq. (405), Eq. (448), line 452) and Appendix B (`\label{sec:appendix_dualLap}`, Eqs.
`\label{eqn:dualLapMatrix}`–`\label{eqn:lapdual_theta_dual}`, lines 1317–1396) of Giunzioni,
Ortiz G., Merlini, Adrian, and Andriulli (`arXiv:2211.01967v1`):

1. **Barycentric medians, sub-cell validity, and Eq. (1328)**: `triangleMedian`,
   `barySubEdgeLength`, `barySubAngle`, Heron's-formula proof of the one-sixth area identity
   `barySubTriangle_area_eq_sixth`, valid `barySubTriangularCell` construction
   (`isTriangleSides_barySub`), and the exact cotangent-stiffness match
   `barySub_cotangent_eq_localElementMatrix` (Eq. `\label{eqn:dualLapMatrix}`).
2. **Dual pyramid assembly, `PosSemidef`, and Eq. (448)**: `dualPyramidWeightMatrix`, partition of
   unity `transpose_mulVec_dualPyramidWeightMatrix_ones`, `assembleDualLaplacian`, symmetry,
   `posSemidef_assembleDualLaplacian`, constant-vector nullspace, and the 3D surface-gradient
   formulas (`dotProduct_assembleDualLaplacian_eq_sum_surfGrad`, Eq. (448)).
3. **Regular unit-edge tetrahedron witnesses**: primal mesh `tetraCell`, 3D realization `tetra3D`
   matching `tetraCell` with surface gradient norms `2 / √3`, 24-cell barycentric refinement
   `tetraBaryCell`, dual weight matrix `tetraDualWeightMatrix` (with no exported `Decidable`
   instances), and explicit non-degeneracy, symmetry, `PosSemidef`, and nullspace certifications
   (`tetraCell_primalLaplacian_properties`, `tetraBaryCell_dualLaplacian_properties`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Matrix
open scoped InnerProductSpace

/-! ### 1. Barycentric Medians, Sub-Triangle Validity, and Eq. (1328) -/

/-- Length of the median to the side of length `a` in a triangle with side lengths `(a, b, c)`:
$m_a = \frac{1}{2}\sqrt{2b^2 + 2c^2 - a^2}$. -/
def triangleMedian (a b c : ℝ) : ℝ :=
  Real.sqrt (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) / 2

theorem triangleMedian_def (a b c : ℝ) :
    triangleMedian a b c = Real.sqrt (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) / 2 := by rfl

/-- Squared median identity $4 m_a^2 = 2b^2 + 2c^2 - a^2$ when $a^2 \le 2b^2 + 2c^2$. -/
theorem four_mul_triangleMedian_sq {a b c : ℝ} (h : a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2) :
    4 * (triangleMedian a b c) ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 := by
  rw [triangleMedian_def, div_pow, Real.sq_sqrt (by linarith)]
  ring

/-- Analytic edge length $|\bar{e}_{\bar{c}, \bar{v}_{m,j}}|$ in a barycentric sub-triangle
$\bar{c} \subset c$ indexed by $\mathrm{NoC}(\bar{v}_{m,j})$
(Eq. `\label{eqn:lapdual_edgedual}`). -/
def barySubEdgeLength (noc : ℕ) (eSide mVert mSide : ℝ) : ℝ :=
  if noc = 1 then (1 / 2 : ℝ) * eSide
  else if noc = 2 then (2 / 3 : ℝ) * mVert
  else (1 / 3 : ℝ) * mSide

theorem barySubEdgeLength_def (noc : ℕ) (eSide mVert mSide : ℝ) :
    barySubEdgeLength noc eSide mVert mSide =
      if noc = 1 then (1 / 2 : ℝ) * eSide
      else if noc = 2 then (2 / 3 : ℝ) * mVert
      else (1 / 3 : ℝ) * mSide := by rfl

/-- Analytic interior angle $\theta_{\bar{c}, mj}$ of a barycentric sub-triangle $\bar{c}$ at
vertex $\bar{v}_{m,j}$ indexed by $\mathrm{NoC}(\bar{v}_{m,j})$
(Eq. `\label{eqn:lapdual_theta_dual}`). -/
def barySubAngle (noc : ℕ) (eSide mVert mSide : ℝ) : ℝ :=
  if noc = 1 then
    triangleAngle ((2 / 3 : ℝ) * mVert) ((1 / 3 : ℝ) * mSide) ((1 / 2 : ℝ) * eSide)
  else if noc = 2 then
    triangleAngle ((1 / 3 : ℝ) * mSide) ((1 / 2 : ℝ) * eSide) ((2 / 3 : ℝ) * mVert)
  else triangleAngle ((1 / 2 : ℝ) * eSide) ((2 / 3 : ℝ) * mVert) ((1 / 3 : ℝ) * mSide)

theorem barySubAngle_def (noc : ℕ) (eSide mVert mSide : ℝ) :
    barySubAngle noc eSide mVert mSide =
      if noc = 1 then
        triangleAngle ((2 / 3 : ℝ) * mVert) ((1 / 3 : ℝ) * mSide) ((1 / 2 : ℝ) * eSide)
      else if noc = 2 then
        triangleAngle ((1 / 3 : ℝ) * mSide) ((1 / 2 : ℝ) * eSide) ((2 / 3 : ℝ) * mVert)
      else triangleAngle ((1 / 2 : ℝ) * eSide) ((2 / 3 : ℝ) * mVert) ((1 / 3 : ℝ) * mSide) := by
  rfl

private theorem heronAreaSq_expand (x y z : ℝ) :
    heronAreaSq x y z =
      (2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2 -
        x ^ 4 - y ^ 4 - z ^ 4) / 16 := by
  rw [heronAreaSq_def]; ring

/-- Exact squared-area identity for any barycentric sub-triangle of a triangle `(a, b, c)`:
$\mathrm{heronAreaSq}(\frac{1}{2}a, \frac{2}{3}m_b, \frac{1}{3}m_a) =
\frac{1}{36}\mathrm{heronAreaSq}(a, b, c)$. -/
theorem barySubTriangle_heronAreaSq_eq_div_thirtySix {a b c : ℝ} (h : IsTriangleSides a b c) :
    heronAreaSq ((1 / 2 : ℝ) * a) ((2 / 3 : ℝ) * triangleMedian b c a)
      ((1 / 3 : ℝ) * triangleMedian a b c) = heronAreaSq a b c / 36 := by
  rcases (isTriangleSides_def _ _ _).mp h with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hmb : triangleMedian b c a ^ 2 = (2 * c ^ 2 + 2 * a ^ 2 - b ^ 2) / 4 := by
    linarith [four_mul_triangleMedian_sq (by nlinarith [sq_nonneg (c - a)] :
      b ^ 2 ≤ 2 * c ^ 2 + 2 * a ^ 2)]
  have hma : triangleMedian a b c ^ 2 = (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) / 4 := by
    linarith [four_mul_triangleMedian_sq (by nlinarith [sq_nonneg (b - c)] :
      a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2)]
  have h4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by ring
  rw [heronAreaSq_expand, heronAreaSq_expand]
  simp only [h4, mul_pow, hmb, hma]
  ring

/-- **One-sixth area theorem (`|\bar{c}| = |c| / 6`, Appendix B line 1343)**: the Heron area of
every barycentric sub-triangle equals one-sixth of the Heron area of its parent triangle. -/
theorem barySubTriangle_area_eq_sixth {a b c : ℝ} (h : IsTriangleSides a b c) :
    Real.sqrt (heronAreaSq ((1 / 2 : ℝ) * a) ((2 / 3 : ℝ) * triangleMedian b c a)
      ((1 / 3 : ℝ) * triangleMedian a b c)) = Real.sqrt (heronAreaSq a b c) / 6 := by
  rw [barySubTriangle_heronAreaSq_eq_div_thirtySix h,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 36),
    show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Every barycentric sub-triangle derived from valid parent side lengths `(a, b, c)` satisfies
the strict triangle inequalities. -/
theorem isTriangleSides_barySub {a b c : ℝ} (h : IsTriangleSides a b c) :
    IsTriangleSides ((1 / 2 : ℝ) * a) ((2 / 3 : ℝ) * triangleMedian b c a)
      ((1 / 3 : ℝ) * triangleMedian a b c) := by
  have hH : 0 < heronAreaSq ((1 / 2 : ℝ) * a) ((2 / 3 : ℝ) * triangleMedian b c a)
      ((1 / 3 : ℝ) * triangleMedian a b c) := by
    rw [barySubTriangle_heronAreaSq_eq_div_thirtySix h]
    exact div_pos (heronAreaSq_pos h) (by norm_num)
  rcases (isTriangleSides_def _ _ _).mp h with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hmb : 0 < triangleMedian b c a := by
    rw [triangleMedian_def]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (c - a)]))
      (by norm_num)
  have hma : 0 < triangleMedian a b c := by
    rw [triangleMedian_def]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (b - c)]))
      (by norm_num)
  exact isTriangleSides_of_heronAreaSq_pos (by positivity) (by positivity) (by positivity) hH

/-- Canonical mapping from `NoC` vertex multiplicity to local corner index in `Fin 3`:
`1 ↦ 2` (centroid), `2 ↦ 1` (edge midpoint), `otherwise ↦ 0` (primal vertex). -/
def baryNocToFin3 (noc : ℕ) : Fin 3 :=
  if noc = 1 then 2 else if noc = 2 then 1 else 0

/-- Local opposite edge lengths `(s₀, s₁, s₂) = (m_side/3, 2 m_vert/3, e/2)` of a barycentric
sub-triangle corresponding to corners `(0, 1, 2)`. -/
def barySubEdge (a b c : ℝ) : Fin 3 → ℝ
  | 0 => (1 / 3 : ℝ) * triangleMedian a b c
  | 1 => (2 / 3 : ℝ) * triangleMedian b c a
  | 2 => (1 / 2 : ℝ) * a

/-- Construct a valid barycentric sub-triangle `TriangularCell` from vertex indices `vert` and
parent triangle side lengths `(a, b, c)` satisfying `IsTriangleSides`. -/
def barySubTriangularCell {nBarV : ℕ} (vert : Fin 3 → Fin nBarV) {a b c : ℝ}
    (h : IsTriangleSides a b c) : TriangularCell nBarV where
  vert := vert
  edge := barySubEdge a b c
  area := Real.sqrt (heronAreaSq a b c) / 6
  area_pos := div_pos (Real.sqrt_pos.mpr (heronAreaSq_pos h)) (by norm_num)
  isTriangleSides_edge := (isTriangleSides_barySub h).reverse
  area_sq_eq := by
    have hnn : 0 ≤ heronAreaSq a b c := (heronAreaSq_pos h).le
    have hsym : heronAreaSq (barySubEdge a b c 0) (barySubEdge a b c 1) (barySubEdge a b c 2) =
        heronAreaSq ((1 / 2 : ℝ) * a) ((2 / 3 : ℝ) * triangleMedian b c a)
          ((1 / 3 : ℝ) * triangleMedian a b c) := by
      simp only [barySubEdge, heronAreaSq_def]; ring
    rw [hsym, barySubTriangle_heronAreaSq_eq_div_thirtySix h, div_pow, Real.sq_sqrt hnn]
    ring

@[simp]
theorem barySubTriangularCell_vert {nBarV : ℕ} (vert : Fin 3 → Fin nBarV) {a b c : ℝ}
    (h : IsTriangleSides a b c) : (barySubTriangularCell vert h).vert = vert := by
  rw [barySubTriangularCell]

@[simp]
theorem barySubTriangularCell_edge {nBarV : ℕ} (vert : Fin 3 → Fin nBarV) {a b c : ℝ}
    (h : IsTriangleSides a b c) : (barySubTriangularCell vert h).edge = barySubEdge a b c := by
  rw [barySubTriangularCell]

@[simp]
theorem barySubTriangularCell_area {nBarV : ℕ} (vert : Fin 3 → Fin nBarV) {a b c : ℝ}
    (h : IsTriangleSides a b c) :
    (barySubTriangularCell vert h).area = Real.sqrt (heronAreaSq a b c) / 6 := by
  rw [barySubTriangularCell]

theorem barySubTriangularCell_edge_baryNocToFin3 {nBarV : ℕ} (vert : Fin 3 → Fin nBarV)
    {a b c : ℝ} (h : IsTriangleSides a b c) (noc : ℕ) :
    (barySubTriangularCell vert h).edge (baryNocToFin3 noc) =
      barySubEdgeLength noc a (triangleMedian b c a) (triangleMedian a b c) := by
  rw [barySubTriangularCell_edge, barySubEdgeLength_def, baryNocToFin3]
  split_ifs <;> rfl

/-- **Diagonal Eq. (1328) bridge**: the barycentric sub-triangle diagonal entry formula matches
`localElementMatrix` of `barySubTriangularCell`. -/
theorem barySub_cotangent_diag_eq_localElementMatrix {nBarV : ℕ} (vert : Fin 3 → Fin nBarV)
    {a b c : ℝ} (h : IsTriangleSides a b c) (noc : ℕ) :
    barySubEdgeLength noc a (triangleMedian b c a) (triangleMedian a b c) ^ 2 /
        (4 * (barySubTriangularCell vert h).area) =
      localElementMatrix (barySubTriangularCell vert h)
        (baryNocToFin3 noc) (baryNocToFin3 noc) := by
  rw [localElementMatrix_apply_diag, barySubTriangularCell_edge_baryNocToFin3]

private theorem cotangent_offDiag_baryCell {nBarV : ℕ} (vert : Fin 3 → Fin nBarV) {a b c : ℝ}
    (h : IsTriangleSides a b c) {i j d : Fin 3} (hij : i ≠ j) (hid : i ≠ d) (hjd : j ≠ d) :
    ((barySubTriangularCell vert h).edge i * (barySubTriangularCell vert h).edge j /
        (4 * (barySubTriangularCell vert h).area)) *
      Real.cos (triangleAngle ((barySubTriangularCell vert h).edge d)
          ((barySubTriangularCell vert h).edge j) ((barySubTriangularCell vert h).edge i) +
        triangleAngle ((barySubTriangularCell vert h).edge d)
          ((barySubTriangularCell vert h).edge i) ((barySubTriangularCell vert h).edge j)) =
      localElementMatrix (barySubTriangularCell vert h) i j := by
  rw [localElementMatrix_apply_ne _ hij hid hjd]
  have hs : IsTriangleSides ((barySubTriangularCell vert h).edge 2)
      ((barySubTriangularCell vert h).edge 1) ((barySubTriangularCell vert h).edge 0) := by
    rw [barySubTriangularCell_edge]; exact isTriangleSides_barySub h
  refine cotangent_offDiag_formula ?_ (barySubTriangularCell vert h).area_pos.ne'
  fin_cases i <;> fin_cases j <;> fin_cases d <;>
    first | contradiction | exact hs | exact hs.swap_left | exact hs.rotate.rotate |
      exact hs.reverse | exact hs.swap_left.rotate | exact hs.reverse.swap_left

private theorem barySubAngle_eq_cell {nBarV : ℕ} (vert : Fin 3 → Fin nBarV) {a b c : ℝ}
    (h : IsTriangleSides a b c) {noc : ℕ} {j d : Fin 3}
    (hj : baryNocToFin3 noc ≠ j) (hd : baryNocToFin3 noc ≠ d) (hjd : j ≠ d) :
    barySubAngle noc a (triangleMedian b c a) (triangleMedian a b c) =
      triangleAngle ((barySubTriangularCell vert h).edge d)
        ((barySubTriangularCell vert h).edge j)
        ((barySubTriangularCell vert h).edge (baryNocToFin3 noc)) := by
  rw [barySubAngle_def, barySubTriangularCell_edge]
  rcases eq_or_ne noc 1 with rfl | h1
  · simp only [baryNocToFin3, ↓reduceIte, barySubEdge] at hj hd ⊢
    fin_cases j <;> fin_cases d <;> first | contradiction | rfl | exact triangleAngle_comm _ _ _
  · rcases eq_or_ne noc 2 with rfl | h2
    · simp only [baryNocToFin3, OfNat.ofNat_ne_one, ↓reduceIte, barySubEdge] at hj hd ⊢
      fin_cases j <;> fin_cases d <;> first | contradiction | rfl | exact triangleAngle_comm _ _ _
    · simp only [baryNocToFin3, h1, h2, ↓reduceIte, barySubEdge] at hj hd ⊢
      fin_cases j <;> fin_cases d <;> first | contradiction | rfl | exact triangleAngle_comm _ _ _

/-- **Off-diagonal Eq. (1328) bridge**: the barycentric sub-triangle
edge-length and interior-angle formula (`barySubEdgeLength`, `barySubAngle`) equals the
off-diagonal entry of `localElementMatrix (barySubTriangularCell vert h)`. -/
theorem barySub_cotangent_eq_localElementMatrix {nBarV : ℕ} (vert : Fin 3 → Fin nBarV)
    {a b c : ℝ} (h : IsTriangleSides a b c) {noc₁ noc₂ : ℕ}
    (hne : baryNocToFin3 noc₁ ≠ baryNocToFin3 noc₂) :
    (barySubEdgeLength noc₁ a (triangleMedian b c a) (triangleMedian a b c) *
        barySubEdgeLength noc₂ a (triangleMedian b c a) (triangleMedian a b c) /
        (4 * (barySubTriangularCell vert h).area)) *
      Real.cos (barySubAngle noc₁ a (triangleMedian b c a) (triangleMedian a b c) +
        barySubAngle noc₂ a (triangleMedian b c a) (triangleMedian a b c)) =
      localElementMatrix (barySubTriangularCell vert h)
        (baryNocToFin3 noc₁) (baryNocToFin3 noc₂) := by
  obtain ⟨d, hd1, hd2⟩ : ∃ d : Fin 3, baryNocToFin3 noc₁ ≠ d ∧ baryNocToFin3 noc₂ ≠ d := by
    revert hne; generalize baryNocToFin3 noc₁ = i; generalize baryNocToFin3 noc₂ = j
    fin_cases i <;> fin_cases j <;> decide
  rw [← barySubTriangularCell_edge_baryNocToFin3 vert h noc₁,
    ← barySubTriangularCell_edge_baryNocToFin3 vert h noc₂,
    barySubAngle_eq_cell vert h hne hd1 hd2, barySubAngle_eq_cell vert h hne.symm hd2 hd1]
  exact cotangent_offDiag_baryCell vert h hne hd1 hd2

/-! ### 2. Dual Pyramid Assembly, `PosSemidef`, and Eq. (448) -/

/-- Dual pyramid basis assembly weight matrix $W \in \mathbb{R}^{n_C \times n_{\bar{V}}}$ mapping
barycentric vertex basis functions $\bar{\lambda}_{\bar{v}}$ to dual pyramid basis functions
$\tilde{\lambda}_n = \sum_{\bar{v}} W_{n, \bar{v}} \bar{\lambda}_{\bar{v}}$ via
$W_{n, \bar{v}} = \mathrm{NoC}(\bar{v})^{-1}$ when $\bar{v} \in c_n$ and $0$ otherwise
(Eq. (405)). -/
def dualPyramidWeightMatrix {nC nBarV : ℕ} (inCell : Fin nC → Fin nBarV → Prop)
    [∀ n v, Decidable (inCell n v)] (noc : Fin nBarV → ℕ) :
    Matrix (Fin nC) (Fin nBarV) ℝ :=
  Matrix.of fun n v ↦ if inCell n v then (noc v : ℝ)⁻¹ else 0

@[simp]
theorem dualPyramidWeightMatrix_apply {nC nBarV : ℕ} (inCell : Fin nC → Fin nBarV → Prop)
    [∀ n v, Decidable (inCell n v)] (noc : Fin nBarV → ℕ) (n : Fin nC) (v : Fin nBarV) :
    dualPyramidWeightMatrix inCell noc n v = if inCell n v then (noc v : ℝ)⁻¹ else 0 := by rfl

/-- Partition of unity across primal cells for every barycentric vertex $\bar{v}$ whose cell count
$\mathrm{NoC}(\bar{v}) = \#\{n \mid \bar{v} \in c_n\}$ is positive:
$\sum_{n=1}^{n_C} W_{n, \bar{v}} = 1$. -/
theorem transpose_mulVec_dualPyramidWeightMatrix_ones {nC nBarV : ℕ}
    (inCell : Fin nC → Fin nBarV → Prop) [∀ n v, Decidable (inCell n v)]
    (noc : Fin nBarV → ℕ)
    (hnoc_eq : ∀ v : Fin nBarV, noc v = (Finset.univ.filter fun n : Fin nC ↦ inCell n v).card)
    (hnoc_pos : ∀ v : Fin nBarV, 0 < noc v) :
    (Matrix.transpose (dualPyramidWeightMatrix inCell noc)).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext v
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_one,
    dualPyramidWeightMatrix_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hnoc_eq v]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hnoc_pos v).ne')

/-- Analytic dual Laplace–Beltrami stiffness matrix
$\tilde{\mathbf{\Delta}} = W \bar{\mathbf{\Delta}} W^{\mathsf{T}}$ formed from the barycentric
refined stiffness matrix $\bar{\mathbf{\Delta}}$
(Eqs. `\label{eqn:dualLapMatrix}` and (1323)). -/
def assembleDualLaplacian {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barCells : Fin nBarC → TriangularCell nBarV) :
    Matrix (Fin nC) (Fin nC) ℝ :=
  (W * assemblePrimalLaplacian barCells) * Matrix.transpose W

theorem assembleDualLaplacian_def {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barCells : Fin nBarC → TriangularCell nBarV) :
    assembleDualLaplacian W barCells =
      (W * assemblePrimalLaplacian barCells) * Matrix.transpose W := by rfl

/-- Bilinear form decomposition of `assembleDualLaplacian`. -/
theorem dotProduct_assembleDualLaplacian_mulVec {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barCells : Fin nBarC → TriangularCell nBarV)
    (u v : Fin nC → ℝ) :
    u ⬝ᵥ (assembleDualLaplacian W barCells *ᵥ v) =
      (Wᵀ *ᵥ u) ⬝ᵥ (assemblePrimalLaplacian barCells *ᵥ (Wᵀ *ᵥ v)) := by
  rw [assembleDualLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose W u]

/-- The dual Laplace–Beltrami stiffness matrix $\tilde{\mathbf{\Delta}}$ is symmetric. -/
theorem isSymm_assembleDualLaplacian {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barCells : Fin nBarC → TriangularCell nBarV) :
    (assembleDualLaplacian W barCells).IsSymm := by
  have hbar := isSymm_assemblePrimalLaplacian barCells
  rw [Matrix.IsSymm, assembleDualLaplacian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hbar.eq, Matrix.mul_assoc]

/-- The assembled dual Laplace–Beltrami stiffness matrix $\tilde{\mathbf{\Delta}}$ is positive
semidefinite. -/
theorem posSemidef_assembleDualLaplacian {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barCells : Fin nBarC → TriangularCell nBarV) :
    (assembleDualLaplacian W barCells).PosSemidef := by
  have h := (posSemidef_assemblePrimalLaplacian barCells).mul_mul_conjTranspose_same W
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, ← assembleDualLaplacian_def] at h

/-- **Nullspace of the dual discrete Laplace–Beltrami matrix (Section 2.4 line 452)**:
$\tilde{\mathbf{\Delta}} \mathbf{1}_{N_C} = \mathbf{0}$. -/
theorem mulVec_assembleDualLaplacian_ones {nC nBarV nBarC : ℕ}
    (inCell : Fin nC → Fin nBarV → Prop) [∀ n v, Decidable (inCell n v)]
    (noc : Fin nBarV → ℕ)
    (hnoc_eq : ∀ v : Fin nBarV, noc v = (Finset.univ.filter fun n : Fin nC ↦ inCell n v).card)
    (hnoc_pos : ∀ v : Fin nBarV, 0 < noc v)
    (barCells : Fin nBarC → TriangularCell nBarV) :
    (assembleDualLaplacian (dualPyramidWeightMatrix inCell noc) barCells).mulVec (fun _ ↦ 1) =
      0 := by
  rw [assembleDualLaplacian_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    transpose_mulVec_dualPyramidWeightMatrix_ones inCell noc hnoc_eq hnoc_pos,
    mulVec_assemblePrimalLaplacian_ones, Matrix.mulVec_zero]

/-- **Dual surface-gradient stiffness formula (Section 2.4 Eq. (448))**: bilinear form identity
$u^{\mathsf{T}}\tilde{\mathbf{\Delta}}v =
\sum_{\bar{c}} |\bar{c}|\langle\nabla_\Gamma \tilde{u}_h, \nabla_\Gamma \tilde{v}_h\rangle$. -/
theorem dotProduct_assembleDualLaplacian_eq_sum_surfGrad {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barT : Fin nBarC → Triangle3D nBarV)
    (u v : Fin nC → ℝ) :
    u ⬝ᵥ (assembleDualLaplacian W (fun c ↦ (barT c).toTriangularCell) *ᵥ v) =
      ∑ c : Fin nBarC, (barT c).toTriangularCell.area *
        ⟪∑ a : Fin 3, (Wᵀ *ᵥ u) ((barT c).vert a) • (barT c).surfGrad a,
          ∑ b : Fin 3, (Wᵀ *ᵥ v) ((barT c).vert b) • (barT c).surfGrad b⟫_ℝ := by
  rw [dotProduct_assembleDualLaplacian_mulVec, dotProduct_assemblePrimalLaplacian_eq_sum_surfGrad]

/-- **Entrywise dual surface-gradient formula (Section 2.4 Eq. (448))**:
$(\tilde{\mathbf{\Delta}})_{mn} =
(\nabla_\Gamma \tilde{\lambda}_m, \nabla_\Gamma \tilde{\lambda}_n)_{L^2(\Gamma_h)}$. -/
theorem assembleDualLaplacian_apply_eq_sum_surfGrad {nC nBarV nBarC : ℕ}
    (W : Matrix (Fin nC) (Fin nBarV) ℝ) (barT : Fin nBarC → Triangle3D nBarV)
    (m n : Fin nC) :
    assembleDualLaplacian W (fun c ↦ (barT c).toTriangularCell) m n =
      ∑ c : Fin nBarC, (barT c).toTriangularCell.area *
        ⟪∑ a : Fin 3, W m ((barT c).vert a) • (barT c).surfGrad a,
          ∑ b : Fin 3, W n ((barT c).vert b) • (barT c).surfGrad b⟫_ℝ := by
  have hwt : ∀ (k : Fin nC) (v : Fin nBarV), (Wᵀ *ᵥ Pi.single k (1 : ℝ)) v = W k v :=
    fun k v ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h := dotProduct_assembleDualLaplacian_eq_sum_surfGrad W barT
    (Pi.single m 1) (Pi.single n 1)
  have hmat : Pi.single m (1 : ℝ) ⬝ᵥ
      (assembleDualLaplacian W (fun c ↦ (barT c).toTriangularCell) *ᵥ Pi.single n 1) =
      assembleDualLaplacian W (fun c ↦ (barT c).toTriangularCell) m n := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simpa only [hmat, hwt] using h

/-! ### 3. Regular Unit-Edge Tetrahedron Mesh Instantiations -/

private def tetraVert : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1

/-- Regular unit-edge tetrahedron surface triangulation (`nV = 4`, `nC = 4`, unit edge lengths,
and positive triangle areas $\sqrt{3}/4$). -/
def tetraCell (c : Fin 4) : TriangularCell 4 where
  vert := tetraVert c
  edge := fun _ ↦ 1
  area := Real.sqrt 3 / 4
  area_pos := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  isTriangleSides_edge := by rw [isTriangleSides_def]; norm_num
  area_sq_eq := by
    rw [heronAreaSq_def, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Every primal cell of the unit-edge tetrahedron has valid side lengths `(1, 1, 1)`. -/
theorem tetraCell_isTriangleSides (c : Fin 4) :
    IsTriangleSides ((tetraCell c).edge 0) ((tetraCell c).edge 1) ((tetraCell c).edge 2) :=
  (tetraCell c).isTriangleSides_edge

private def tetraPos : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![Real.sqrt 2 / 4, Real.sqrt 2 / 4, Real.sqrt 2 / 4]
  | 1 => WithLp.toLp 2 ![Real.sqrt 2 / 4, -(Real.sqrt 2 / 4), -(Real.sqrt 2 / 4)]
  | 2 => WithLp.toLp 2 ![-(Real.sqrt 2 / 4), Real.sqrt 2 / 4, -(Real.sqrt 2 / 4)]
  | 3 => WithLp.toLp 2 ![-(Real.sqrt 2 / 4), -(Real.sqrt 2 / 4), Real.sqrt 2 / 4]

private theorem norm_tetraPos_sub_sq {i j : Fin 4} (hij : i ≠ j) :
    ‖tetraPos i - tetraPos j‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij |
      (simp [tetraPos]; nlinarith [hsq])

private theorem norm_sub_sq_inner_euc (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm x y]
  ring

private theorem inner_tetraPos_sub {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ⟪tetraPos b - tetraPos a, tetraPos c - tetraPos a⟫_ℝ = 1 / 2 := by
  have h1 := norm_tetraPos_sub_sq hab.symm
  have h2 := norm_tetraPos_sub_sq hac.symm
  have h3 := norm_tetraPos_sub_sq hbc
  have hsub : ‖(tetraPos b - tetraPos a) - (tetraPos c - tetraPos a)‖ ^ 2 = 1 := by
    rwa [show (tetraPos b - tetraPos a) - (tetraPos c - tetraPos a) = tetraPos b - tetraPos c by
      abel]
  linarith [norm_sub_sq_inner_euc (tetraPos b - tetraPos a) (tetraPos c - tetraPos a)]

private theorem tetraVert_distinct (c : Fin 4) :
    tetraVert c 0 ≠ tetraVert c 1 ∧ tetraVert c 0 ≠ tetraVert c 2 ∧
      tetraVert c 1 ≠ tetraVert c 2 := by
  fin_cases c <;> decide

/-- Explicit 3D Euclidean realization of the regular unit-edge tetrahedron
(`nV = 4`, `nC = 4`). -/
def tetra3D (c : Fin 4) : Triangle3D 4 where
  vert := tetraVert c
  pos := fun a ↦ tetraPos (tetraVert c a)
  noncollinear := by
    obtain ⟨h01, h02, h12⟩ := tetraVert_distinct c
    rw [norm_tetraPos_sub_sq h01.symm, norm_tetraPos_sub_sq h02.symm,
      inner_tetraPos_sub h01 h02 h12]
    norm_num

/-- Every 3D face of `tetra3D` induces the primal cell `tetraCell c`. -/
theorem tetra3D_toTriangularCell_eq (c : Fin 4) :
    (tetra3D c).toTriangularCell = tetraCell c := by
  obtain ⟨h01, h02, h12⟩ := tetraVert_distinct c
  refine TriangularCell.ext (Triangle3D.toTriangularCell_vert _) ?_ ?_
  · ext a
    rw [Triangle3D.toTriangularCell_edge]
    fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Triangle3D.oppEdge_zero,
        Triangle3D.oppEdge_one, Triangle3D.oppEdge_two, tetra3D, tetraCell]
    · exact (sq_eq_one_iff.mp (norm_tetraPos_sub_sq h12.symm)).resolve_right
        (by linarith [norm_nonneg (tetraPos (tetraVert c 2) - tetraPos (tetraVert c 1))])
    · exact (sq_eq_one_iff.mp (norm_tetraPos_sub_sq h02)).resolve_right
        (by linarith [norm_nonneg (tetraPos (tetraVert c 0) - tetraPos (tetraVert c 2))])
    · exact (sq_eq_one_iff.mp (norm_tetraPos_sub_sq h01.symm)).resolve_right
        (by linarith [norm_nonneg (tetraPos (tetraVert c 1) - tetraPos (tetraVert c 0))])
  · rw [Triangle3D.toTriangularCell_area]
    dsimp [tetra3D, tetraCell]
    rw [norm_tetraPos_sub_sq h01.symm, norm_tetraPos_sub_sq h02.symm,
      inner_tetraPos_sub h01 h02 h12, show (1 : ℝ) * 1 - (1 / 2) ^ 2 = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring

/-- Every P1 nodal surface gradient on the unit-edge regular tetrahedron has norm `2 / √3`. -/
theorem norm_tetra3D_surfGrad (c : Fin 4) (a : Fin 3) :
    ‖(tetra3D c).surfGrad a‖ = 2 / Real.sqrt 3 := by
  have h := area_mul_inner_surfGrad_eq_localElementMatrix (tetra3D c) a a
  rw [tetra3D_toTriangularCell_eq, localElementMatrix_apply_diag,
    real_inner_self_eq_norm_sq] at h
  dsimp [tetraCell] at h
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : ‖(tetra3D c).surfGrad a‖ ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hpos.ne'] at h ⊢
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Diagonal `(0, 0)` entry of the tetrahedron primal stiffness matrix equals `Real.sqrt 3`. -/
theorem assemblePrimalLaplacian_tetraCell_apply_zero :
    assemblePrimalLaplacian tetraCell 0 0 = Real.sqrt 3 := by
  let e₀ : Fin 4 → ℝ := Pi.single 0 1
  have h := dotProduct_assemblePrimalLaplacian_mulVec tetraCell e₀ e₀
  have h00 : e₀ ⬝ᵥ (assemblePrimalLaplacian tetraCell *ᵥ e₀) =
      assemblePrimalLaplacian tetraCell 0 0 := by
    simp only [e₀, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h00, Fin.sum_univ_four] at h
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 : (fun a ↦ e₀ ((tetraCell 0).vert a)) ⬝ᵥ
      (localElementMatrix (tetraCell 0) *ᵥ (fun b ↦ e₀ ((tetraCell 0).vert b))) = 0 := by
    rw [dotProduct_localElementMatrix_mulVec]; simp [e₀, tetraCell, tetraVert]
  have hface : ∀ c : Fin 4, c ≠ 0 →
      (fun a ↦ e₀ ((tetraCell c).vert a)) ⬝ᵥ
        (localElementMatrix (tetraCell c) *ᵥ (fun b ↦ e₀ ((tetraCell c).vert b))) =
        1 / Real.sqrt 3 := fun c hc ↦ by
    fin_cases c <;>
      first | exact absurd rfl hc |
        (rw [dotProduct_localElementMatrix_mulVec]; simp [e₀, tetraCell, tetraVert];
         field_simp [hne])
  rw [h0, hface 1 (by decide), hface 2 (by decide), hface 3 (by decide)] at h
  rw [h]; field_simp [hne]; nlinarith [hsq]

/-- The assembled primal Laplace–Beltrami stiffness matrix of the unit-edge tetrahedron is
nonzero, symmetric, positive semidefinite, and annihilates the all-ones vector. -/
theorem tetraCell_primalLaplacian_properties :
    assemblePrimalLaplacian tetraCell ≠ 0 ∧
      (assemblePrimalLaplacian tetraCell).IsSymm ∧
      (assemblePrimalLaplacian tetraCell).PosSemidef ∧
      (assemblePrimalLaplacian tetraCell).mulVec (fun _ ↦ 1) = 0 := by
  refine ⟨fun h ↦ ?_, isSymm_assemblePrimalLaplacian tetraCell,
    posSemidef_assemblePrimalLaplacian tetraCell, mulVec_assemblePrimalLaplacian_ones tetraCell⟩
  have h00 := congrFun (congrFun h 0) 0
  rw [assemblePrimalLaplacian_tetraCell_apply_zero, Matrix.zero_apply] at h00
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Boolean incidence table between the 4 primal tetrahedron faces and the 14 barycentric
vertices (4 primal vertices, 6 edge midpoints, and 4 face centroids). -/
def tetraBaryInCellBool : Fin 4 → Fin 14 → Bool
  | 0, v => v == 1 || v == 2 || v == 3 || v == 7 || v == 8 || v == 9 || v == 10
  | 1, v => v == 0 || v == 2 || v == 3 || v == 5 || v == 6 || v == 9 || v == 11
  | 2, v => v == 0 || v == 1 || v == 3 || v == 4 || v == 6 || v == 8 || v == 12
  | 3, v => v == 0 || v == 1 || v == 2 || v == 4 || v == 5 || v == 7 || v == 13

/-- Incidence predicate between the 4 primal tetrahedron faces and the 14 barycentric vertices. -/
def tetraBaryInCell (n : Fin 4) (v : Fin 14) : Prop :=
  tetraBaryInCellBool n v = true

/-- Number of incident primal cells `NoC(v) ∈ {1, 2, 3}` for each of the 14 barycentric
vertices of the tetrahedron. -/
def tetraBaryNoc : Fin 14 → ℕ
  | 0 | 1 | 2 | 3 => 3
  | 4 | 5 | 6 | 7 | 8 | 9 => 2
  | 10 | 11 | 12 | 13 => 1

theorem tetraBaryNoc_eq (v : Fin 14) :
    tetraBaryNoc v =
      (@Finset.filter (Fin 4) (fun n ↦ tetraBaryInCell n v)
        (fun n ↦ inferInstanceAs (Decidable (tetraBaryInCellBool n v = true)))
        Finset.univ).card := by
  fin_cases v <;> decide

theorem tetraBaryNoc_pos (v : Fin 14) : 0 < tetraBaryNoc v := by
  fin_cases v <;> decide

/-- Local sub-triangle vertex table within a single primal triangle. -/
def tetraSubVertAux (v₀ v₁ v₂ e₀₁ e₁₂ e₂₀ g : Fin 14) : Fin 6 → Fin 3 → Fin 14
  | 0, 0 => v₀ | 0, 1 => e₀₁ | 0, 2 => g
  | 1, 0 => v₁ | 1, 1 => e₀₁ | 1, 2 => g
  | 2, 0 => v₁ | 2, 1 => e₁₂ | 2, 2 => g
  | 3, 0 => v₂ | 3, 1 => e₁₂ | 3, 2 => g
  | 4, 0 => v₂ | 4, 1 => e₂₀ | 4, 2 => g
  | 5, 0 => v₀ | 5, 1 => e₂₀ | 5, 2 => g

/-- Vertex index table for the 24 barycentric sub-triangles of the tetrahedron. -/
def tetraBaryVert (k : Fin 24) : Fin 3 → Fin 14 :=
  let s : Fin 6 := ⟨k.1 % 6, Nat.mod_lt _ (by norm_num)⟩
  match k.1 / 6 with
  | 0 => tetraSubVertAux 1 2 3 7 9 8 10 s
  | 1 => tetraSubVertAux 0 3 2 6 9 5 11 s
  | 2 => tetraSubVertAux 0 1 3 4 8 6 12 s
  | _ => tetraSubVertAux 0 2 1 5 7 4 13 s

private def tetraBaryEdge : Fin 3 → ℝ
  | 0 => Real.sqrt 3 / 6
  | 1 => Real.sqrt 3 / 3
  | 2 => 1 / 2

private theorem heronAreaSq_tetraBaryEdge :
    heronAreaSq (tetraBaryEdge 0) (tetraBaryEdge 1) (tetraBaryEdge 2) = 3 / 576 := by
  have h4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by ring
  rw [heronAreaSq_expand]; dsimp [tetraBaryEdge]
  simp only [h4, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Barycentric refinement triangulation (`nBarV = 14`, `nBarC = 24`) of the regular unit-edge
tetrahedron, with 30°-60°-90° sub-triangles of area $\sqrt{3}/24$. -/
def tetraBaryCell (k : Fin 24) : TriangularCell 14 where
  vert := tetraBaryVert k
  edge := tetraBaryEdge
  area := Real.sqrt 3 / 24
  area_pos := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  isTriangleSides_edge := by
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact isTriangleSides_of_heronAreaSq_pos (by dsimp [tetraBaryEdge]; positivity)
      (by dsimp [tetraBaryEdge]; positivity) (by dsimp [tetraBaryEdge]; norm_num)
      (by rw [heronAreaSq_tetraBaryEdge]; norm_num)
  area_sq_eq := by rw [heronAreaSq_tetraBaryEdge, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Dual pyramid assembly weight matrix `W` for the 4-cell, 14-barycentric-vertex regular
tetrahedron. -/
def tetraDualWeightMatrix : Matrix (Fin 4) (Fin 14) ℝ :=
  @dualPyramidWeightMatrix 4 14 tetraBaryInCell
    (fun n v ↦ inferInstanceAs (Decidable (tetraBaryInCellBool n v = true))) tetraBaryNoc

@[simp]
theorem tetraDualWeightMatrix_apply (n : Fin 4) (v : Fin 14) :
    tetraDualWeightMatrix n v =
      if tetraBaryInCellBool n v = true then (tetraBaryNoc v : ℝ)⁻¹ else 0 :=
  @dualPyramidWeightMatrix_apply 4 14 tetraBaryInCell
    (fun n v ↦ inferInstanceAs (Decidable (tetraBaryInCellBool n v = true))) tetraBaryNoc n v

private def baryLocalCoeff : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 / 2 | 1, 1 => 2 | 2, 2 => 3 / 2
  | 0, 1 => -(1 / 2) | 1, 0 => -(1 / 2)
  | 0, 2 => 0 | 2, 0 => 0
  | 1, 2 => -(3 / 2) | 2, 1 => -(3 / 2)

private theorem localElementMatrix_tetraBaryCell (k : Fin 24) (a b : Fin 3) :
    localElementMatrix (tetraBaryCell k) a b = baryLocalCoeff a b * (Real.sqrt 3)⁻¹ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | rw [localElementMatrix_apply_diag]
    | rw [localElementMatrix_apply_ne _ (d := 0) (by decide) (by decide) (by decide)]
    | rw [localElementMatrix_apply_ne _ (d := 1) (by decide) (by decide) (by decide)]
    | rw [localElementMatrix_apply_ne _ (d := 2) (by decide) (by decide) (by decide)]
  all_goals
    dsimp [tetraBaryCell, tetraBaryEdge, baryLocalCoeff]
    field_simp [hne]; nlinarith [hsq]

/-- Scaled (`× 6`) integer dual-pyramid weight row `0` for kernel evaluation. -/
def tetraW0Z (v : Fin 14) : ℤ :=
  if tetraBaryInCellBool 0 v then 6 / (tetraBaryNoc v : ℤ) else 0

/-- Scaled (`× 2`) integer local cotangent stiffness coefficients for a 30°-60°-90°
sub-triangle. -/
def baryLocalCoeffZ : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 1 | 1, 1 => 4 | 2, 2 => 3
  | 0, 1 => -1 | 1, 0 => -1
  | 0, 2 => 0 | 2, 0 => 0
  | 1, 2 => -3 | 2, 1 => -3

private theorem sum_tetraDual_coeff_Z :
    (∑ k : Fin 24, ∑ a : Fin 3, ∑ b : Fin 3,
      tetraW0Z (tetraBaryVert k a) * baryLocalCoeffZ a b *
        tetraW0Z (tetraBaryVert k b)) = 360 := by
  decide

private theorem tetraW_cast (v : Fin 14) :
    tetraDualWeightMatrix 0 v = (tetraW0Z v : ℝ) / 6 := by
  fin_cases v <;>
    norm_num [tetraDualWeightMatrix_apply, tetraW0Z, tetraBaryInCellBool, tetraBaryNoc]

private theorem baryLocalCoeff_cast (a b : Fin 3) :
    baryLocalCoeff a b = (baryLocalCoeffZ a b : ℝ) / 2 := by
  fin_cases a <;> fin_cases b <;> norm_num [baryLocalCoeff, baryLocalCoeffZ]

private theorem sum_tetraDual_coeff :
    (∑ k : Fin 24, ∑ a : Fin 3, ∑ b : Fin 3,
      tetraDualWeightMatrix 0 ((tetraBaryCell k).vert a) * baryLocalCoeff a b *
        tetraDualWeightMatrix 0 ((tetraBaryCell k).vert b)) = 5 := by
  trans ((∑ k : Fin 24, ∑ a : Fin 3, ∑ b : Fin 3,
      tetraW0Z (tetraBaryVert k a) * baryLocalCoeffZ a b *
        tetraW0Z (tetraBaryVert k b) : ℤ) : ℝ) / 72
  · simp only [tetraBaryCell, tetraW_cast, baryLocalCoeff_cast]
    push_cast; simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [sum_tetraDual_coeff_Z]; norm_num

/-- Diagonal `(0, 0)` entry of the tetrahedron dual Laplace–Beltrami stiffness matrix equals
`5 * (√3)⁻¹`. -/
theorem assembleDualLaplacian_tetraBaryCell_apply_zero :
    assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell 0 0 = 5 * (Real.sqrt 3)⁻¹ := by
  let e₀ : Fin 4 → ℝ := Pi.single 0 1
  have h00 : e₀ ⬝ᵥ (assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell *ᵥ e₀) =
      assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell 0 0 := by
    simp only [e₀, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hwt : tetraDualWeightMatrixᵀ *ᵥ e₀ = tetraDualWeightMatrix 0 := by
    ext v; simp [e₀, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h00, dotProduct_assembleDualLaplacian_mulVec, hwt,
    dotProduct_assemblePrimalLaplacian_mulVec]
  have hfactor :
      (∑ k : Fin 24,
        (fun a ↦ tetraDualWeightMatrix 0 ((tetraBaryCell k).vert a)) ⬝ᵥ
          (localElementMatrix (tetraBaryCell k) *ᵥ
            (fun b ↦ tetraDualWeightMatrix 0 ((tetraBaryCell k).vert b)))) =
      (∑ k : Fin 24, ∑ a : Fin 3, ∑ b : Fin 3,
        tetraDualWeightMatrix 0 ((tetraBaryCell k).vert a) * baryLocalCoeff a b *
          tetraDualWeightMatrix 0 ((tetraBaryCell k).vert b)) * (Real.sqrt 3)⁻¹ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [localElementMatrix_tetraBaryCell]; ring
  rw [hfactor]
  exact congrArg (· * (Real.sqrt 3)⁻¹) sum_tetraDual_coeff

/-- The assembled dual Laplace–Beltrami stiffness matrix of the unit-edge tetrahedron is
nonzero, symmetric, positive semidefinite, and annihilates the all-ones vector. -/
theorem tetraBaryCell_dualLaplacian_properties :
    assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell ≠ 0 ∧
      (assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell).IsSymm ∧
      (assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell).PosSemidef ∧
      (assembleDualLaplacian tetraDualWeightMatrix tetraBaryCell).mulVec (fun _ ↦ 1) = 0 := by
  refine ⟨fun h ↦ ?_,
    isSymm_assembleDualLaplacian _ tetraBaryCell,
    posSemidef_assembleDualLaplacian _ tetraBaryCell, ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    rw [assembleDualLaplacian_tetraBaryCell_apply_zero, Matrix.zero_apply] at h00
    have hpos : (0 : ℝ) < 5 * (Real.sqrt 3)⁻¹ :=
      mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    linarith
  · exact @mulVec_assembleDualLaplacian_ones 4 14 24 tetraBaryInCell
      (fun n v ↦ inferInstanceAs (Decidable (tetraBaryInCellBool n v = true)))
      tetraBaryNoc tetraBaryNoc_eq tetraBaryNoc_pos tetraBaryCell

end Papers.arxiv_2211_01967
end

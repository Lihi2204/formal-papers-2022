module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M P, P Paramanathan, "Bivariate
   fractal interpolation functions on triangular domain for numerical integration and
   approximation", arXiv:2210.06435 (v1), https://arxiv.org/abs/2210.06435. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2210_06435.IFS

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.TietzeExtension

/-!
# Read–Bajraktarević Operator, Bivariate Fractal Interpolation Function, and Plane Relation

This module formalizes Section 2.2 (Theorem 2.1) and Section 4 (Theorem 4.1) of Aparna M P and
P Paramanathan, `arXiv:2210.06435v1`:
- Canonical `Affine.Simplex ℝ Point2 2` representation `Triangle2.simplex`, closed-interior
  coincidence `Triangle2.closedInterior_simplex_eq`, barycentric coordinates `baryCoord`, and
  identification `baryCoord_eq_simplex_coord` with Mathlib's `AffineBasis.coord`.
- Domain invariance $L_n(D) \subseteq D_n$, $L_n^{-1}(D_n) \subseteq D$, and
  $L_n(D) = D_n$ (`baseAffineMap_image_domain`).
- The complete metric space $\mathbb{F}$ (`InterpSpace D`) of continuous functions $f : D \to
  \mathbb{R}$ interpolating the subtriangle data $f(x_{nj}, y_{nj}) = z_{nj}$.
- Edge-to-edge compatibility (`ValidTriangulation D`, with constructor
  `ValidTriangulation.of_const_alpha7`) ensuring the Read–Bajraktarević operator
  $(Tf)(x, y) = F_n(L_n^{-1}(x, y), f(L_n^{-1}(x, y)))$ is well-defined across shared
  subtriangle edges (matching $\alpha_{n7}$ at non-vertex overlap points; at shared vertices,
  `subVerts_eq_of_mem_subDomain` forces matching vertex indices and values unconditionally).
- Theorem 2.1 (`rbFixedPoint`, `rbFixedPoint_interpolates`, `rbFixedPoint_unique`,
  `graph_eq_attractor`): existence, vertex interpolation, and uniqueness of the fixed-point
  bivariate fractal interpolation function $f^* \in \mathbb{F}$ and identification of its graph
  with the unique nonempty compact attractor $G$ of the IFS in `WeightedR3 θ`.
- Equivalence with the general Read–Bajraktarević theory in
  `PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic` (`isRBVerticallyContractive`,
  `interpDataFun`, `isRBCompatible`, `rbFixedPoint_eqOn_fif`).
- Theorem 4.1 (`subPlane_eq_bary_sum`, `basePlane_eq_bary_sum`, `bfif_subPlane_relation`): the
  barycentric expansions of $h_n$ and $b$ and the decomposition
  $f^*(x, y) = h_n(x, y) + \alpha_{n7}(f^* - b)(L_n^{-1}(x, y))$.

## Main declarations

- `Papers.arxiv_2210_06435.Triangle2.simplex`: Canonical `Affine.Simplex ℝ Point2 2` of $T$.
- `Papers.arxiv_2210_06435.Triangle2.closedInterior_simplex_eq`:
  `T.simplex.closedInterior = T.domain`.
- `Papers.arxiv_2210_06435.baryCoord`: Barycentric coordinates $\lambda_0, \lambda_1, \lambda_2$
  on a non-degenerate triangle $T$.
- `Papers.arxiv_2210_06435.baryCoord_eq_simplex_coord`: Equality between `baryCoord` and
  Mathlib's canonical `AffineBasis.coord` of `T.simplex`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.ValidTriangulation`: Edge-to-edge and
  non-vertex overlap scaling compatibility across adjacent subtriangles.
- `Papers.arxiv_2210_06435.TriangulationIFSData.overlap_inv_and_verticalMap_eq`: Unconditional
  agreement of $L_n^{-1}$ and vertical branches on `D.subDomain n ∩ D.subDomain m`.
- `Papers.arxiv_2210_06435.InterpSpace`: Complete metric space $\mathbb{F}$ of continuous
  interpolants on $D$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.rbOperator`: Read–Bajraktarević contraction
  $T : \mathbb{F} \to \mathbb{F}$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.rbFixedPoint`: Unique fixed-point BFIF $f^*$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.rbFixedPoint_interpolates`: Interpolation of
  `D.zSub` by `D.rbFixedPoint`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.rbFixedPoint_unique`: Uniqueness of $f^*$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.graph_eq_attractor`: Theorem 2.1 identifying
  $\mathrm{graph}(f^*)$ with the IFS attractor $G$ in `WeightedR3 θ`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.isRBCompatible`: Compatibility witness for
  `Dynamics.IsRBCompatible`.
- `Papers.arxiv_2210_06435.TriangulationIFSData.rbFixedPoint_eqOn_fif`: Agreement on $D$ with
  `Dynamics.IsRBCompatible.fif`.
- `Papers.arxiv_2210_06435.planeThrough`: Equation of the affine plane through three
  non-collinear data points.
- `Papers.arxiv_2210_06435.TriangulationIFSData.bfif_subPlane_relation`: Theorem 4.1 relating
  $f^*$, $h_n$, and $b$.

## Source correspondence

- `main.tex`, Section 2.2 (Theorem 2.1, Equations (6)–(7)) and
  Section 4 (Theorem 4.1, Equations (9)–(12)).

## Formalization notes

- Theorem 2.1 proof (`main.tex`, lines 243–276): `ValidTriangulation D` captures edge-to-edge
  vertex-color alignment (`hvalid.1`) and matching vertical scaling factors
  $\alpha_{n7} = \alpha_{m7}$ at non-vertex points of $D_n \cap D_m$ (`hvalid.2`), because
  non-constant $\alpha_{n7}$ can produce edge discontinuities along shared edges when $f$ is
  nonlinear on $\partial D$, whereas at a single shared vertex $p = (x_{nj_0}, y_{nj_0})$,
  `hvalid.1` forces $(x_{mj_0}, y_{mj_0}) = (x_{nj_0}, y_{nj_0})$ so both branches equal
  $z_{nj_0} = z_{mj_0}$ without needing $\alpha_{n7} = \alpha_{m7}$.
- `graph_eq_attractor` assumes the explicit $\ell_1$ base-contraction condition
  `hbase : ∀ n, max (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|) < 1` from
  Proposition 2.1 (`main.tex`, lines 184–227), ensuring hyperbolicity of the IFS in a weighted
  metric $\sigma$ on `WeightedR3 θ` and existence of the unique attractor $G$.
- See `README.md` (*Formalization Notes*).
-/

namespace Papers.arxiv_2210_06435

public section

private theorem affineIndependent_of_twiceSignedArea_ne_zero {p₁ p₂ p₃ : Point2}
    (harea : twiceSignedArea p₁ p₂ p₃ ≠ 0) :
    AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₁, p₂, p₃] 0,
    Fintype.linearIndependent_iff]
  intro g hg i
  have hx := congrArg xCoord hg
  have hy := congrArg yCoord hg
  have hsum_eq : (∑ j : {x : Fin 3 // x ≠ 0}, g j • (![p₁, p₂, p₃] j -ᵥ ![p₁, p₂, p₃] 0)) =
      g ⟨1, by decide⟩ • (p₂ - p₁) + g ⟨2, by decide⟩ • (p₃ - p₁) := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      decide
    rw [huniv, Finset.sum_pair (by decide)]
    rfl
  rw [hsum_eq] at hx hy
  simp only [xCoord_def, yCoord_def, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hx hy
  have hdet : twiceSignedArea p₁ p₂ p₃ =
      (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₃ 0 - p₁ 0) * (p₂ 1 - p₁ 1) := by
    simp only [twiceSignedArea_def, xCoord_def, yCoord_def]
    ring
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    have hmul : g ⟨1, by decide⟩ * twiceSignedArea p₁ p₂ p₃ = 0 := by
      rw [hdet]
      linear_combination (p₃ 1 - p₁ 1) * hx - (p₃ 0 - p₁ 0) * hy
    exact (mul_eq_zero.mp hmul).resolve_right harea
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have hmul : g ⟨2, by decide⟩ * twiceSignedArea p₁ p₂ p₃ = 0 := by
      rw [hdet]
      linear_combination -(p₂ 1 - p₁ 1) * hx + (p₂ 0 - p₁ 0) * hy
    exact (mul_eq_zero.mp hmul).resolve_right harea
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact (hk rfl).elim
  · exact hg1
  · exact hg2
  · omega

/-- The canonical $2$-simplex (`Affine.Simplex ℝ Point2 2`) associated with a non-degenerate
triangle $T$. -/
noncomputable def Triangle2.simplex (T : Triangle2) : Affine.Simplex ℝ Point2 2 where
  points := ![T.v₁, T.v₂, T.v₃]
  independent := by exact affineIndependent_of_twiceSignedArea_ne_zero T.area_ne_zero

theorem Triangle2.simplex_def (T : Triangle2)
    (h : AffineIndependent ℝ ![T.v₁, T.v₂, T.v₃]) :
    T.simplex = ⟨![T.v₁, T.v₂, T.v₃], h⟩ := by
  unfold Triangle2.simplex
  rfl

@[simp]
theorem Triangle2.simplex_points (T : Triangle2) :
    T.simplex.points = ![T.v₁, T.v₂, T.v₃] := by
  unfold Triangle2.simplex
  rfl

/-- The closed interior of `T.simplex` coincides with the triangular domain `T.domain`. -/
theorem Triangle2.closedInterior_simplex_eq (T : Triangle2) :
    T.simplex.closedInterior = T.domain := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior, Triangle2.simplex_points,
    Triangle2.domain_def]
  congr 1
  ext p
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- The canonical `AffineBasis (Fin 3) ℝ Point2` induced by `T.simplex`. -/
noncomputable def Triangle2.affineBasis (T : Triangle2) : AffineBasis (Fin 3) ℝ Point2 where
  toFun := T.simplex.points
  ind' := T.simplex.independent
  tot' := by exact T.simplex.affineSpan_eq_top finrank_euclideanSpace_fin

theorem Triangle2.affineBasis_def (T : Triangle2)
    (h : affineSpan ℝ (Set.range T.simplex.points) = ⊤) :
    T.affineBasis = ⟨T.simplex.points, T.simplex.independent, h⟩ := by
  unfold Triangle2.affineBasis
  rfl

@[simp]
theorem Triangle2.coe_affineBasis (T : Triangle2) :
    (T.affineBasis : Fin 3 → Point2) = ![T.v₁, T.v₂, T.v₃] := by
  unfold Triangle2.affineBasis
  exact T.simplex_points

/-- Barycentric coordinate $\lambda_j(p)$ ($j \in \{0, 1, 2\}$) of $p \in \mathbb{R}^2$ with
respect to a non-degenerate triangle $T$. -/
@[expose] noncomputable def baryCoord (T : Triangle2) (j : Fin 3) (p : Point2) : ℝ :=
  match j with
  | 0 => twiceSignedArea p T.v₂ T.v₃ / twiceSignedArea T.v₁ T.v₂ T.v₃
  | 1 => twiceSignedArea T.v₁ p T.v₃ / twiceSignedArea T.v₁ T.v₂ T.v₃
  | 2 => twiceSignedArea T.v₁ T.v₂ p / twiceSignedArea T.v₁ T.v₂ T.v₃

theorem baryCoord_def (T : Triangle2) (j : Fin 3) (p : Point2) :
    baryCoord T j p =
      match j with
      | 0 => twiceSignedArea p T.v₂ T.v₃ / twiceSignedArea T.v₁ T.v₂ T.v₃
      | 1 => twiceSignedArea T.v₁ p T.v₃ / twiceSignedArea T.v₁ T.v₂ T.v₃
      | 2 => twiceSignedArea T.v₁ T.v₂ p / twiceSignedArea T.v₁ T.v₂ T.v₃ := rfl

theorem baryCoord_combo (T : Triangle2) (j : Fin 3) {a b : ℝ} (hab : a + b = 1)
    (x y : Point2) :
    baryCoord T j (a • x + b • y) = a * baryCoord T j x + b * baryCoord T j y := by
  have hdet := T.area_ne_zero
  have hb : b = 1 - a := by linarith
  subst hb
  fin_cases j <;>
    simp only [baryCoord, twiceSignedArea_def, xCoord_def, yCoord_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    (field_simp [hdet]; ring)

theorem baryCoord_apply_vertex (T : Triangle2) (j k : Fin 3) :
    baryCoord T j (T.vertex k) = if j = k then 1 else 0 := by
  have hdet := T.area_ne_zero
  fin_cases j <;> fin_cases k <;>
    simp only [baryCoord, Triangle2.vertex_def] <;>
    first
    | (rw [div_self hdet]; rfl)
    | (dsimp [twiceSignedArea_def]; ring)

theorem baryCoord_sum_one (T : Triangle2) (p : Point2) :
    baryCoord T 0 p + baryCoord T 1 p + baryCoord T 2 p = 1 := by
  have hdet := T.area_ne_zero
  simp only [baryCoord]
  field_simp [hdet]
  dsimp [twiceSignedArea_def]
  ring

theorem baryCoord_reconstruct (T : Triangle2) (p : Point2) :
    baryCoord T 0 p • T.v₁ + baryCoord T 1 p • T.v₂ + baryCoord T 2 p • T.v₃ = p := by
  have hdet := T.area_ne_zero
  apply point2_ext
  · simp only [baryCoord, xCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdet]
    dsimp [xCoord_def, yCoord_def, twiceSignedArea_def]
    ring
  · simp only [baryCoord, yCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdet]
    dsimp [xCoord_def, yCoord_def, twiceSignedArea_def]
    ring

/-- Identification of `baryCoord T j p` with Mathlib's canonical barycentric coordinate
`T.affineBasis.coord j p` on the 2-simplex `T.simplex`. -/
theorem baryCoord_eq_simplex_coord (T : Triangle2) (j : Fin 3) (p : Point2) :
    baryCoord T j p = T.affineBasis.coord j p := by
  let w : Fin 3 → ℝ := fun i => baryCoord T i p
  have hw : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    exact baryCoord_sum_one T p
  have hcomb : Finset.univ.affineCombination ℝ T.affineBasis w = p := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw,
      Fin.sum_univ_three, Triangle2.coe_affineBasis]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, w]
    exact baryCoord_reconstruct T p
  symm
  calc T.affineBasis.coord j p
      = T.affineBasis.coord j (Finset.univ.affineCombination ℝ T.affineBasis w) := by
          rw [hcomb]
    _ = w j := T.affineBasis.coord_apply_combination_of_mem (Finset.mem_univ j) hw

theorem baryCoord_nonneg_of_mem_domain (T : Triangle2) {p : Point2} (hp : p ∈ T.domain)
    (j : Fin 3) : 0 ≤ baryCoord T j p := by
  let S : Set Point2 := {q | ∀ k : Fin 3, 0 ≤ baryCoord T k q}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab k
    rw [baryCoord_combo T k hab]
    exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))
  have hsub : ({T.v₁, T.v₂, T.v₃} : Set Point2) ⊆ S := by
    intro q hq k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · change 0 ≤ baryCoord T k (T.vertex 0)
      rw [baryCoord_apply_vertex]; split_ifs <;> norm_num
    · change 0 ≤ baryCoord T k (T.vertex 1)
      rw [baryCoord_apply_vertex]; split_ifs <;> norm_num
    · change 0 ≤ baryCoord T k (T.vertex 2)
      rw [baryCoord_apply_vertex]; split_ifs <;> norm_num
  exact convexHull_min hsub hconv hp j

theorem eq_vertex_of_baryCoord_eq_one (T : Triangle2) {p : Point2} (hp : p ∈ T.domain)
    {j : Fin 3} (hj : baryCoord T j p = 1) : p = T.vertex j := by
  have h0 := baryCoord_nonneg_of_mem_domain T hp 0
  have h1 := baryCoord_nonneg_of_mem_domain T hp 1
  have h2 := baryCoord_nonneg_of_mem_domain T hp 2
  have hsum := baryCoord_sum_one T p
  have hrec := baryCoord_reconstruct T p
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · change baryCoord T 0 p = 1 at hj
    have hb1 : baryCoord T 1 p = 0 := by linarith
    have hb2 : baryCoord T 2 p = 0 := by linarith
    rw [← hrec, hj, hb1, hb2]
    simp [Triangle2.vertex_def]
  · change baryCoord T 1 p = 1 at hj
    have hb0 : baryCoord T 0 p = 0 := by linarith
    have hb2 : baryCoord T 2 p = 0 := by linarith
    rw [← hrec, hb0, hj, hb2]
    simp [Triangle2.vertex_def]
  · change baryCoord T 2 p = 1 at hj
    have hb0 : baryCoord T 0 p = 0 := by linarith
    have hb1 : baryCoord T 1 p = 0 := by linarith
    rw [← hrec, hb0, hb1, hj]
    simp [Triangle2.vertex_def]
  · omega

namespace TriangulationIFSData

/-- Compactness of the base triangular domain $D = \mathrm{convexHull}\ \mathbb{R}\ \{v_1, v_2,
v_3\}$. -/
theorem isCompact_baseDomain (D : TriangulationIFSData) : IsCompact D.base.domain :=
  D.base.isCompact_domain

/-- Compactness of each closed subtriangle $D_n$. -/
theorem isCompact_subDomain (D : TriangulationIFSData) (n : D.ι) : IsCompact (D.subDomain n) := by
  classical
  have hfin : (Set.range (D.subVerts n)).Finite := Set.finite_range _
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin

/-- Every outer vertex $v_j$ of $D$ appears as a vertex of at least one subtriangle $D_m$. -/
theorem exists_subVerts_eq_base_vertex (D : TriangulationIFSData) (j : Fin 3) :
    ∃ (m : D.ι) (k : Fin 3), D.subVerts m k = D.base.vertex j := by
  have hv : D.base.vertex j ∈ ⋃ m, D.subDomain m :=
    D.cover_domain ▸ D.base.vertex_mem_domain j
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hv
  let S : Set Point2 := {q | baryCoord D.base j q < 1}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change baryCoord D.base j (a • x + b • y) < 1
    rw [baryCoord_combo D.base j hab]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      rw [zero_mul, zero_add, one_mul]
      exact hy
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        rw [one_mul, zero_mul, add_zero]
        exact hx
      · have h1 : a * baryCoord D.base j x + b * baryCoord D.base j y < a * 1 + b * 1 :=
          add_lt_add (mul_lt_mul_of_pos_left hx ha_pos) (mul_lt_mul_of_pos_left hy hb_pos)
        linarith
  by_contra hnone
  push Not at hnone
  have hsub : Set.range (D.subVerts m) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    change baryCoord D.base j (D.subVerts m k) < 1
    have hle1 : baryCoord D.base j (D.subVerts m k) ≤ 1 := by
      have h0 := baryCoord_nonneg_of_mem_domain D.base (D.subVerts_mem_domain m k) 0
      have h1 := baryCoord_nonneg_of_mem_domain D.base (D.subVerts_mem_domain m k) 1
      have h2 := baryCoord_nonneg_of_mem_domain D.base (D.subVerts_mem_domain m k) 2
      have hsum := baryCoord_sum_one D.base (D.subVerts m k)
      have h0_le : baryCoord D.base 0 (D.subVerts m k) ≤ 1 := by linarith
      have h1_le : baryCoord D.base 1 (D.subVerts m k) ≤ 1 := by linarith
      have h2_le : baryCoord D.base 2 (D.subVerts m k) ≤ 1 := by linarith
      rcases j with ⟨_ | _ | _ | r, hr⟩
      · exact h0_le
      · exact h1_le
      · exact h2_le
      · omega
    refine lt_of_le_of_ne hle1 fun heq1 => hnone m k ?_
    exact eq_vertex_of_baryCoord_eq_one D.base (D.subVerts_mem_domain m k) heq1
  have hlt : baryCoord D.base j (D.base.vertex j) < 1 := convexHull_min hsub hconv hm
  rw [baryCoord_apply_vertex] at hlt
  simp at hlt

/-- Forward domain mapping property: $L_n(D) \subseteq D_n$. -/
theorem baseAffineMap_mapsTo_subDomain (D : TriangulationIFSData) (n : D.ι) :
    Set.MapsTo (D.baseAffineMap n) D.base.domain (D.subDomain n) := by
  have hconv : Convex ℝ ((D.baseAffineMap n) ⁻¹' D.subDomain n) :=
    (convex_convexHull ℝ _).affine_preimage (D.baseAffineMap n)
  have hsub : ({D.base.v₁, D.base.v₂, D.base.v₃} : Set Point2) ⊆
      (D.baseAffineMap n) ⁻¹' D.subDomain n := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · change D.baseAffineMap n (D.base.vertex 0) ∈ D.subDomain n
      rw [D.baseAffineMap_apply_vertex]
      exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · change D.baseAffineMap n (D.base.vertex 1) ∈ D.subDomain n
      rw [D.baseAffineMap_apply_vertex]
      exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · change D.baseAffineMap n (D.base.vertex 2) ∈ D.subDomain n
      rw [D.baseAffineMap_apply_vertex]
      exact subset_convexHull ℝ _ ⟨2, rfl⟩
  exact convexHull_min hsub hconv

/-- Inverse domain mapping property: $L_n^{-1}(D_n) \subseteq D$. -/
theorem baseAffineInv_mapsTo_baseDomain (D : TriangulationIFSData) (n : D.ι) :
    Set.MapsTo (D.baseAffineInv n) (D.subDomain n) D.base.domain := by
  have hconv : Convex ℝ ((D.baseAffineInv n) ⁻¹' D.base.domain) :=
    (convex_convexHull ℝ _).affine_preimage (D.baseAffineInv n)
  have hsub : Set.range (D.subVerts n) ⊆ (D.baseAffineInv n) ⁻¹' D.base.domain := by
    rintro _ ⟨j, rfl⟩
    change D.baseAffineInv n (D.subVerts n j) ∈ D.base.domain
    rw [D.baseAffineInv_apply_vertex]
    exact D.base.vertex_mem_domain j
  exact convexHull_min hsub hconv

/-- Image property $L_n(D) = D_n$. -/
theorem baseAffineMap_image_domain (D : TriangulationIFSData) (n : D.ι) :
    D.baseAffineMap n '' D.base.domain = D.subDomain n := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (D.baseAffineMap_mapsTo_subDomain n)) ?_
  intro q hq
  exact ⟨D.baseAffineInv n q, D.baseAffineInv_mapsTo_baseDomain n hq,
    D.baseAffineMap_apply_baseAffineInv n q⟩

/-- Subtriangle $D_n$ packaged as a `Triangle2`. -/
@[expose] def subTriangle (D : TriangulationIFSData) (n : D.ι) : Triangle2 where
  v₁ := D.subVerts n 0
  v₂ := D.subVerts n 1
  v₃ := D.subVerts n 2
  area_ne_zero := D.subVerts_nondeg n

theorem subTriangle_def (D : TriangulationIFSData) (n : D.ι) :
    D.subTriangle n =
      ⟨D.subVerts n 0, D.subVerts n 1, D.subVerts n 2, D.subVerts_nondeg n⟩ := rfl

theorem subTriangle_domain_eq (D : TriangulationIFSData) (n : D.ι) :
    (D.subTriangle n).domain = D.subDomain n := by
  rw [Triangle2.domain_def (D.subTriangle n), D.subDomain_def n, subTriangle]
  congr 1
  ext q
  simp [Fin.exists_fin_succ, eq_comm]

/-- Edge-to-edge triangulation and shared-edge scaling compatibility ensuring that the
Read–Bajraktarević operator $(Tf)(x, y) = F_n(L_n^{-1}(x, y), f(L_n^{-1}(x, y)))$ is well-defined
along common edges of adjacent subtriangles $D_n$ and $D_m$. Notice that $\alpha_{n7} =
\alpha_{m7}$ is required only at non-vertex overlap points $p \in D_n \cap D_m$: if
$p = (x_{nj_0}, y_{nj_0}) \in D_m$, the vertex-color alignment condition forces
$(x_{mj_0}, y_{mj_0}) = (x_{nj_0}, y_{nj_0})$, so $L_n^{-1}(p) = v_{j_0} = L_m^{-1}(p)$ and both
vertical branches reduce to $z_{nj_0} = z_{mj_0}$ unconditionally regardless of $\alpha_{n7}$ and
$\alpha_{m7}$. -/
@[expose] def ValidTriangulation (D : TriangulationIFSData) : Prop :=
  (∀ (n m : D.ι) (p : Point2), p ∈ D.subDomain n → p ∈ D.subDomain m →
    p ∈ convexHull ℝ {q : Point2 | ∃ j : Fin 3, D.subVerts n j = q ∧ D.subVerts m j = q}) ∧
  (∀ (n m : D.ι) (p : Point2), p ∈ D.subDomain n → p ∈ D.subDomain m →
    (∀ j : Fin 3, p ≠ D.subVerts n j) → D.alpha7 n = D.alpha7 m)

theorem validTriangulation_def (D : TriangulationIFSData) :
    D.ValidTriangulation ↔
      (∀ (n m : D.ι) (p : Point2), p ∈ D.subDomain n → p ∈ D.subDomain m →
        p ∈ convexHull ℝ {q : Point2 | ∃ j : Fin 3, D.subVerts n j = q ∧ D.subVerts m j = q}) ∧
      (∀ (n m : D.ι) (p : Point2), p ∈ D.subDomain n → p ∈ D.subDomain m →
        (∀ j : Fin 3, p ≠ D.subVerts n j) → D.alpha7 n = D.alpha7 m) :=
  (by unfold ValidTriangulation; rfl : D.ValidTriangulation ↔ _)

/-- Constructor for `ValidTriangulation` when the vertical scaling factor $\alpha_{n7}$ is
constant across all subtriangles. -/
theorem ValidTriangulation.of_const_alpha7 (D : TriangulationIFSData)
    (hgeom : ∀ (n m : D.ι) (p : Point2), p ∈ D.subDomain n → p ∈ D.subDomain m →
      p ∈ convexHull ℝ {q : Point2 | ∃ j : Fin 3, D.subVerts n j = q ∧ D.subVerts m j = q})
    (hconst : ∀ n m : D.ι, D.alpha7 n = D.alpha7 m) :
    D.ValidTriangulation :=
  ⟨hgeom, fun n m _ _ _ _ => hconst n m⟩

/-- If `D` satisfies vertex-color alignment (`hvalid.1`) and a vertex `D.subVerts n j₀` lies in
`D.subDomain m`, then `D.subVerts m j₀ = D.subVerts n j₀` (proved via `baryCoord (D.subTriangle n)
j₀`). Thus when two subtriangles meet only at a single vertex, `D.baseAffineInv` and
`D.verticalMap` agree there unconditionally without requiring `D.alpha7 n = D.alpha7 m`. -/
theorem subVerts_eq_of_mem_subDomain (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    {n m : D.ι} {j₀ : Fin 3} (hm : D.subVerts n j₀ ∈ D.subDomain m) :
    D.subVerts m j₀ = D.subVerts n j₀ := by
  have hn : D.subVerts n j₀ ∈ D.subDomain n := subset_convexHull ℝ _ ⟨j₀, rfl⟩
  have hmem := hvalid.1 n m (D.subVerts n j₀) hn hm
  by_contra hne
  let S : Set Point2 := {q | baryCoord (D.subTriangle n) j₀ q = 0}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b _ _ hab
    change baryCoord (D.subTriangle n) j₀ (a • x + b • y) = 0
    rw [baryCoord_combo (D.subTriangle n) j₀ hab, hx, hy, mul_zero, mul_zero, add_zero]
  have hsub : {q : Point2 | ∃ j : Fin 3, D.subVerts n j = q ∧ D.subVerts m j = q} ⊆ S := by
    rintro q ⟨j, rfl, hmj⟩
    have hj : j₀ ≠ j := by
      rintro rfl
      exact hne hmj
    change baryCoord (D.subTriangle n) j₀ (D.subVerts n j) = 0
    have hv : D.subVerts n j = (D.subTriangle n).vertex j := by
      fin_cases j <;> rfl
    rw [hv, baryCoord_apply_vertex]
    simp [hj]
  have hzero : baryCoord (D.subTriangle n) j₀ (D.subVerts n j₀) = 0 :=
    convexHull_min hsub hconv hmem
  have hv0 : D.subVerts n j₀ = (D.subTriangle n).vertex j₀ := by
    fin_cases j₀ <;> rfl
  rw [hv0, baryCoord_apply_vertex] at hzero
  simp at hzero

private theorem affineMap_combo_self {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (f : P →ᵃ[ℝ] Q) {a b : ℝ} (hab : a + b = 1) (x y : P) :
    f (a • x + b • y) = a • f x + b • f y := by
  have hb : b = 1 - a := by linarith
  subst hb
  have h1 : a • x + (1 - a) • y = a • (x - y) +ᵥ y := by
    rw [vadd_eq_add]; module
  have h2 : f x = f.linear (x - y) + f y := by
    have hx : x = (x - y) +ᵥ y := by rw [vadd_eq_add]; module
    conv_lhs => rw [hx, AffineMap.map_vadd, vadd_eq_add]
  rw [h1, AffineMap.map_vadd, map_smul, vadd_eq_add, h2]
  module

/-- On a valid triangulation, if $p \in D_n \cap D_m$ is not a vertex of $D_n$, then
$L_n^{-1}(p) = L_m^{-1}(p)$ and $Q_n(L_n^{-1}(p)) = Q_m(L_m^{-1}(p))$. -/
theorem overlap_inv_and_planarPart_eq (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (n m : D.ι) (p : Point2) (hn : p ∈ D.subDomain n) (hm : p ∈ D.subDomain m)
    (hnonvert : ∀ j : Fin 3, p ≠ D.subVerts n j) :
    D.baseAffineInv n p = D.baseAffineInv m p ∧
      D.planarPart n (D.baseAffineInv n p) = D.planarPart m (D.baseAffineInv m p) := by
  have hα : D.alpha7 n = D.alpha7 m := hvalid.2 n m p hn hm hnonvert
  have hp : p ∈ convexHull ℝ
      {q : Point2 | ∃ j : Fin 3, D.subVerts n j = q ∧ D.subVerts m j = q} :=
    hvalid.1 n m p hn hm
  let S : Set Point2 := {q : Point2 |
    D.baseAffineInv n q = D.baseAffineInv m q ∧
      D.planarPart n (D.baseAffineInv n q) = D.planarPart m (D.baseAffineInv m q)}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hinv_x : D.baseAffineInv n (a • x + b • y) =
        a • D.baseAffineInv n x + b • D.baseAffineInv n y :=
      affineMap_combo_self (D.baseAffineInv n) hab x y
    have hinv_y : D.baseAffineInv m (a • x + b • y) =
        a • D.baseAffineInv m x + b • D.baseAffineInv m y :=
      affineMap_combo_self (D.baseAffineInv m) hab x y
    refine ⟨?_, ?_⟩
    · rw [hinv_x, hinv_y, hx.1, hy.1]
    · rw [hinv_x, hinv_y,
        affineMap_combo_self (D.planarPart n) hab _ _,
        affineMap_combo_self (D.planarPart m) hab _ _,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hx.2, hy.2]
  have hsub : {q : Point2 | ∃ j : Fin 3, D.subVerts n j = q ∧ D.subVerts m j = q} ⊆ S := by
    rintro q ⟨j, rfl, hmj⟩
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← hmj]
      rw [D.baseAffineInv_apply_vertex, D.baseAffineInv_apply_vertex]
    · have h1 : D.planarPart n (D.baseAffineInv n (D.subVerts n j)) =
          D.zSub n j - D.alpha7 n * D.zBase j := by
        rw [D.baseAffineInv_apply_vertex]
        have hv := D.verticalMap_apply_vertex n j
        rw [verticalMap_def] at hv
        linarith
      have h2 : D.planarPart m (D.baseAffineInv m (D.subVerts n j)) =
          D.zSub m j - D.alpha7 m * D.zBase j := by
        conv_lhs => rw [← hmj]
        rw [D.baseAffineInv_apply_vertex]
        have hv := D.verticalMap_apply_vertex m j
        rw [verticalMap_def] at hv
        linarith
      rw [h1, h2, hα, D.zSub_consistent n m j j hmj.symm]
  exact convexHull_min hsub hconv hp

end TriangulationIFSData

/-- The space $\mathbb{F}$ of continuous functions $f : D \to \mathbb{R}$ interpolating the
subtriangle vertex data $f(x_{nj}, y_{nj}) = z_{nj}$ (Section 2.2). -/
@[ext]
structure InterpSpace (D : TriangulationIFSData) where
  /-- Underlying continuous real-valued function on $D$. -/
  toContinuousMap : C(D.base.domain, ℝ)
  /-- Endpoint interpolation condition $f(x_{nj}, y_{nj}) = z_{nj}$. -/
  interpolates : ∀ (n : D.ι) (j : Fin 3),
    toContinuousMap ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j

theorem InterpSpace.apply_base_vertex {D : TriangulationIFSData} (f : InterpSpace D)
    (j : Fin 3) :
    f.toContinuousMap ⟨D.base.vertex j, D.base.vertex_mem_domain j⟩ = D.zBase j := by
  obtain ⟨m, k, hmk⟩ := D.exists_subVerts_eq_base_vertex j
  have hsub : (⟨D.base.vertex j, D.base.vertex_mem_domain j⟩ : D.base.domain) =
      ⟨D.subVerts m k, D.subVerts_mem_domain m k⟩ :=
    Subtype.ext hmk.symm
  rw [hsub, f.interpolates m k, D.zSub_base_consistent m k j hmk]

noncomputable instance InterpSpace.instMetricSpace (D : TriangulationIFSData) :
    MetricSpace (InterpSpace D) :=
  MetricSpace.induced InterpSpace.toContinuousMap
    (fun _ _ h => InterpSpace.ext h) inferInstance

theorem InterpSpace.dist_eq (D : TriangulationIFSData) (f g : InterpSpace D) :
    dist f g = dist f.toContinuousMap g.toContinuousMap := rfl

instance InterpSpace.instCompleteSpace (D : TriangulationIFSData) :
    CompleteSpace (InterpSpace D) := by
  let S : Set C(D.base.domain, ℝ) :=
    {f | ∀ (n : D.ι) (j : Fin 3),
      f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j}
  have hclosed : IsClosed S := by
    have heq : S = ⋂ (p : D.ι × Fin 3),
        {f : C(D.base.domain, ℝ) |
          f ⟨D.subVerts p.1 p.2, D.subVerts_mem_domain p.1 p.2⟩ = D.zSub p.1 p.2} := by
      ext f
      simp [S, Prod.forall]
    rw [heq]
    refine isClosed_iInter fun p => ?_
    exact isClosed_singleton.preimage
      (continuous_id.eval continuous_const)
  have hcomp : IsComplete S := hclosed.isComplete
  let fwd : InterpSpace D → C(D.base.domain, ℝ) := InterpSpace.toContinuousMap
  have hisom : Isometry fwd := fun _ _ => rfl
  refine (completeSpace_iff_isComplete_range hisom.isUniformInducing).mpr ?_
  have hrange : Set.range fwd = S := by
    ext g
    exact ⟨fun ⟨f, hf⟩ => hf ▸ f.interpolates, fun hg => ⟨⟨g, hg⟩, rfl⟩⟩
  rw [hrange]
  exact hcomp

instance InterpSpace.instNonempty (D : TriangulationIFSData) : Nonempty (InterpSpace D) := by
  classical
  let e : D.ι × Fin 3 → D.base.domain :=
    fun q => ⟨D.subVerts q.1 q.2, D.subVerts_mem_domain q.1 q.2⟩
  let S : Set D.base.domain := Set.range e
  have hS_fin : S.Finite := Set.finite_range e
  have hS_closed : IsClosed S := hS_fin.isClosed
  have : Finite S := hS_fin.to_subtype
  let gFun : S → ℝ := fun p =>
    let q := Classical.choose p.2
    D.zSub q.1 q.2
  have hg_cont : Continuous gFun :=
    continuous_iff_isClosed.mpr fun _ _ => (Set.toFinite _).isClosed
  let g : C(S, ℝ) := ⟨gFun, hg_cont⟩
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hS_closed g
  refine ⟨⟨f, fun n j => ?_⟩⟩
  let p₀ : S := ⟨e (n, j), Set.mem_range_self (n, j)⟩
  have hq : e (Classical.choose p₀.2) = e (n, j) := Classical.choose_spec p₀.2
  have hv : D.subVerts (Classical.choose p₀.2).1 (Classical.choose p₀.2).2 =
      D.subVerts n j := congrArg Subtype.val hq
  have hrest : f p₀.1 = g p₀ := congrArg (fun k : C(S, ℝ) => k p₀) hf
  change f (e (n, j)) = D.zSub n j
  rw [show f (e (n, j)) = f p₀.1 from rfl, hrest]
  exact D.zSub_consistent _ n _ j hv

/-- Nonemptiness of the interpolation space $\mathbb{F}$ for any triangulation data `D`. -/
theorem nonempty_interpSpace (D : TriangulationIFSData) : Nonempty (InterpSpace D) :=
  InterpSpace.instNonempty D

namespace TriangulationIFSData

/-- Branch formula for $Tf$ on subtriangle $D_n$. -/
noncomputable def rbBranch (D : TriangulationIFSData) (n : D.ι)
    (f : InterpSpace D) (p : D.base.domain) : ℝ := by
  classical
  exact if hp : p.1 ∈ D.subDomain n then
    D.verticalMap n
      (D.baseAffineInv n p.1, f.toContinuousMap ⟨D.baseAffineInv n p.1,
        D.baseAffineInv_mapsTo_baseDomain n hp⟩)
  else 0

theorem rbBranch_def (D : TriangulationIFSData) (n : D.ι)
    (f : InterpSpace D) (p : D.base.domain) :
    D.rbBranch n f p = by
      classical
      exact if hp : p.1 ∈ D.subDomain n then
        D.verticalMap n
          (D.baseAffineInv n p.1, f.toContinuousMap ⟨D.baseAffineInv n p.1,
            D.baseAffineInv_mapsTo_baseDomain n hp⟩)
      else 0 :=
  (by unfold rbBranch; rfl : D.rbBranch n f p = _)

theorem rbBranch_eq_of_mem (D : TriangulationIFSData) (n : D.ι)
    (f : InterpSpace D) (p : D.base.domain) (hp : p.1 ∈ D.subDomain n) :
    D.rbBranch n f p = D.verticalMap n
      (D.baseAffineInv n p.1, f.toContinuousMap ⟨D.baseAffineInv n p.1,
        D.baseAffineInv_mapsTo_baseDomain n hp⟩) := by
  classical
  rw [D.rbBranch_def n f p]
  simp [hp]

theorem continuousOn_rbBranch (D : TriangulationIFSData) (n : D.ι)
    (f : InterpSpace D) :
    ContinuousOn (D.rbBranch n f) {p : D.base.domain | p.1 ∈ D.subDomain n} := by
  let g : {p : D.base.domain | p.1 ∈ D.subDomain n} → ℝ := fun p =>
    D.verticalMap n
      (D.baseAffineInv n p.1.1, f.toContinuousMap ⟨D.baseAffineInv n p.1.1,
        D.baseAffineInv_mapsTo_baseDomain n p.2⟩)
  have hg : Continuous g := by
    simp only [g, verticalMap_def, planarPart_apply]
    have hinv : Continuous (fun p : {p : D.base.domain | p.1 ∈ D.subDomain n} =>
        D.baseAffineInv n p.1.1) :=
      (D.baseAffineInv n).continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hx_lin : Continuous (fun q : Point2 => xCoord q) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hy_lin : Continuous (fun q : Point2 => yCoord q) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hx : Continuous (fun p : {p : D.base.domain | p.1 ∈ D.subDomain n} =>
        xCoord (D.baseAffineInv n p.1.1)) := hx_lin.comp hinv
    have hy : Continuous (fun p : {p : D.base.domain | p.1 ∈ D.subDomain n} =>
        yCoord (D.baseAffineInv n p.1.1)) := hy_lin.comp hinv
    have hf : Continuous (fun p : {p : D.base.domain | p.1 ∈ D.subDomain n} =>
        f.toContinuousMap ⟨D.baseAffineInv n p.1.1,
          D.baseAffineInv_mapsTo_baseDomain n p.2⟩) :=
      f.toContinuousMap.continuous.comp (hinv.subtype_mk _)
    exact ((continuous_const.mul hx).add (continuous_const.mul hy) |>.add continuous_const).add
      (continuous_const.mul hf)
  rw [continuousOn_iff_continuous_domRestrict]
  convert hg using 1
  ext p
  exact D.rbBranch_eq_of_mem n f p.1 p.2

/-- Pointwise evaluation of the Read–Bajraktarević operator $Tf$ on $D$. -/
noncomputable def rbFun (D : TriangulationIFSData) (f : InterpSpace D)
    (p : D.base.domain) : ℝ :=
  let hcov : ∃ n : D.ι, p.1 ∈ D.subDomain n := by
    have hp : p.1 ∈ ⋃ n, D.subDomain n := D.cover_domain ▸ p.2
    exact Set.mem_iUnion.mp hp
  D.rbBranch (Classical.choose hcov) f p

theorem rbFun_def (D : TriangulationIFSData) (f : InterpSpace D)
    (p : D.base.domain) :
    D.rbFun f p =
      let hcov : ∃ n : D.ι, p.1 ∈ D.subDomain n := by
        have hp : p.1 ∈ ⋃ n, D.subDomain n := D.cover_domain ▸ p.2
        exact Set.mem_iUnion.mp hp
      D.rbBranch (Classical.choose hcov) f p := by
  unfold rbFun
  rfl

/-- On a valid triangulation, for every $p \in D_n \cap D_m$ and every $f \in \mathbb{F}$,
$L_n^{-1}(p) = L_m^{-1}(p)$ and $F_n(L_n^{-1}(p), f(L_n^{-1}(p))) =
F_m(L_m^{-1}(p), f(L_m^{-1}(p)))$. At non-vertex points this follows from
`overlap_inv_and_planarPart_eq` and `hvalid.2`; at a vertex $p = (x_{nj_0}, y_{nj_0})$,
`subVerts_eq_of_mem_subDomain` forces $(x_{mj_0}, y_{mj_0}) = (x_{nj_0}, y_{nj_0})$, so both
sides evaluate to $z_{nj_0} = z_{mj_0}$ unconditionally without requiring
$\alpha_{n7} = \alpha_{m7}$. -/
theorem overlap_inv_and_verticalMap_eq (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (n m : D.ι) (p : Point2) (hn : p ∈ D.subDomain n) (hm : p ∈ D.subDomain m)
    (f : InterpSpace D) :
    D.baseAffineInv n p = D.baseAffineInv m p ∧
      D.verticalMap n (D.baseAffineInv n p,
          f.toContinuousMap ⟨D.baseAffineInv n p, D.baseAffineInv_mapsTo_baseDomain n hn⟩) =
        D.verticalMap m (D.baseAffineInv m p,
          f.toContinuousMap ⟨D.baseAffineInv m p, D.baseAffineInv_mapsTo_baseDomain m hm⟩) := by
  classical
  by_cases hnonvert : ∀ j : Fin 3, p ≠ D.subVerts n j
  · obtain ⟨hinv, hQ⟩ := D.overlap_inv_and_planarPart_eq hvalid n m p hn hm hnonvert
    have hα : D.alpha7 n = D.alpha7 m := hvalid.2 n m p hn hm hnonvert
    have hsub : (⟨D.baseAffineInv n p, D.baseAffineInv_mapsTo_baseDomain n hn⟩ :
        D.base.domain) =
        ⟨D.baseAffineInv m p, D.baseAffineInv_mapsTo_baseDomain m hm⟩ :=
      Subtype.ext hinv
    refine ⟨hinv, ?_⟩
    rw [verticalMap_def, verticalMap_def, hQ, hα, hsub]
  · push Not at hnonvert
    obtain ⟨j₀, rfl⟩ := hnonvert
    have hmj₀ : D.subVerts m j₀ = D.subVerts n j₀ :=
      D.subVerts_eq_of_mem_subDomain hvalid hm
    have hinv_n : D.baseAffineInv n (D.subVerts n j₀) = D.base.vertex j₀ :=
      D.baseAffineInv_apply_vertex n j₀
    have hinv_m : D.baseAffineInv m (D.subVerts n j₀) = D.base.vertex j₀ := by
      rw [← hmj₀]
      exact D.baseAffineInv_apply_vertex m j₀
    refine ⟨hinv_n.trans hinv_m.symm, ?_⟩
    have hsub_n : (⟨D.baseAffineInv n (D.subVerts n j₀),
        D.baseAffineInv_mapsTo_baseDomain n hn⟩ : D.base.domain) =
        ⟨D.base.vertex j₀, D.base.vertex_mem_domain j₀⟩ :=
      Subtype.ext hinv_n
    have hsub_m : (⟨D.baseAffineInv m (D.subVerts n j₀),
        D.baseAffineInv_mapsTo_baseDomain m hm⟩ : D.base.domain) =
        ⟨D.base.vertex j₀, D.base.vertex_mem_domain j₀⟩ :=
      Subtype.ext hinv_m
    rw [hsub_n, hsub_m, f.apply_base_vertex j₀, hinv_n, hinv_m,
      D.verticalMap_apply_vertex n j₀, D.verticalMap_apply_vertex m j₀]
    exact D.zSub_consistent n m j₀ j₀ hmj₀.symm

theorem rbFun_eq_of_mem (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : InterpSpace D) (n : D.ι) (p : D.base.domain) (hp : p.1 ∈ D.subDomain n) :
    D.rbFun f p = D.verticalMap n
      (D.baseAffineInv n p.1, f.toContinuousMap ⟨D.baseAffineInv n p.1,
        D.baseAffineInv_mapsTo_baseDomain n hp⟩) := by
  rw [rbFun_def]
  dsimp only
  let hcov : ∃ k : D.ι, p.1 ∈ D.subDomain k := by
    have hmem : p.1 ∈ ⋃ k, D.subDomain k := D.cover_domain ▸ p.2
    exact Set.mem_iUnion.mp hmem
  set m := Classical.choose hcov
  have hm : p.1 ∈ D.subDomain m := Classical.choose_spec hcov
  rw [D.rbBranch_eq_of_mem m f p hm]
  exact (D.overlap_inv_and_verticalMap_eq hvalid m n p.1 hm hp f).2

theorem continuous_rbFun (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : InterpSpace D) : Continuous (D.rbFun f) := by
  rw [continuous_iff_isClosed]
  intro C hC
  let F : D.ι → Set D.base.domain := fun n => {p : D.base.domain | p.1 ∈ D.subDomain n}
  have hF_closed : ∀ n, IsClosed (F n) := fun n =>
    (D.isCompact_subDomain n).isClosed.preimage continuous_subtype_val
  have heq : (D.rbFun f) ⁻¹' C = ⋃ n, F n ∩ (D.rbBranch n f) ⁻¹' C := by
    ext p
    simp only [F, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hpC
      have hp : p.1 ∈ ⋃ n, D.subDomain n := D.cover_domain ▸ p.2
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      refine ⟨n, hn, ?_⟩
      have h1 := D.rbFun_eq_of_mem hvalid f n p hn
      have h2 := D.rbBranch_eq_of_mem n f p hn
      rw [h2, ← h1]
      exact hpC
    · rintro ⟨n, hn, hpC⟩
      have h1 := D.rbFun_eq_of_mem hvalid f n p hn
      have h2 := D.rbBranch_eq_of_mem n f p hn
      rw [h1, ← h2]
      exact hpC
  rw [heq]
  refine isClosed_iUnion_of_finite fun n => ?_
  exact (D.continuousOn_rbBranch n f).preimage_isClosed_of_isClosed (hF_closed n) hC

/-- The Read–Bajraktarević operator $T : \mathbb{F} \to \mathbb{F}$ (Equation (6)). -/
noncomputable def rbOperator (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : InterpSpace D) : InterpSpace D where
  toContinuousMap := ⟨D.rbFun f, D.continuous_rbFun hvalid f⟩
  interpolates n j := by
    have hmem : D.subVerts n j ∈ D.subDomain n := subset_convexHull ℝ _ ⟨j, rfl⟩
    change D.rbFun f ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ = D.zSub n j
    rw [D.rbFun_eq_of_mem hvalid f n _ hmem]
    have hinv : D.baseAffineInv n (D.subVerts n j) = D.base.vertex j :=
      D.baseAffineInv_apply_vertex n j
    have hsub : (⟨D.baseAffineInv n (D.subVerts n j),
        D.baseAffineInv_mapsTo_baseDomain n hmem⟩ : D.base.domain) =
        ⟨D.base.vertex j, D.base.vertex_mem_domain j⟩ :=
      Subtype.ext hinv
    rw [hsub, f.apply_base_vertex j, hinv]
    exact D.verticalMap_apply_vertex n j

theorem rbOperator_def (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : InterpSpace D) :
    (D.rbOperator hvalid f).toContinuousMap = ⟨D.rbFun f, D.continuous_rbFun hvalid f⟩ :=
  (by unfold rbOperator; rfl : (D.rbOperator hvalid f).toContinuousMap = _)

@[simp]
theorem rbOperator_apply (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (f : InterpSpace D) (p : D.base.domain) :
    (D.rbOperator hvalid f).toContinuousMap p = D.rbFun f p :=
  (by unfold rbOperator; rfl : (D.rbOperator hvalid f).toContinuousMap p = _)

/-- Contractivity of the Read–Bajraktarević operator $T$ with factor $\alpha = \max_n |\alpha_{n7}|
< 1$ (Theorem 2.1 proof). -/
theorem contractingWith_rbOperator (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    let α : NNReal := Real.toNNReal
      (Finset.univ.sup' Finset.univ_nonempty fun n => |D.alpha7 n|)
    ContractingWith α (D.rbOperator hvalid) := by
  classical
  let α : NNReal := Real.toNNReal
    (Finset.univ.sup' Finset.univ_nonempty fun n => |D.alpha7 n|)
  have hsup_lt : (Finset.univ.sup' Finset.univ_nonempty fun n => |D.alpha7 n|) < 1 := by
    rw [Finset.sup'_lt_iff]
    exact fun n _ => D.abs_alpha7_lt_one n
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun n => |D.alpha7 n| := by
    obtain ⟨n₀⟩ := D.nonempty
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun n => |D.alpha7 n|) (Finset.mem_univ n₀))
  have hα_coe : (α : ℝ) = Finset.univ.sup' Finset.univ_nonempty fun n => |D.alpha7 n| :=
    Real.coe_toNNReal _ hsup_nonneg
  have hα_lt : (α : ℝ) < 1 := hα_coe ▸ hsup_lt
  refine ⟨hα_lt, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [InterpSpace.dist_eq, InterpSpace.dist_eq]
  refine (ContinuousMap.dist_le (mul_nonneg α.2 dist_nonneg)).mpr fun p => ?_
  have hp : p.1 ∈ ⋃ n, D.subDomain n := D.cover_domain ▸ p.2
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
  rw [rbOperator_apply, rbOperator_apply,
    D.rbFun_eq_of_mem hvalid f n p hn, D.rbFun_eq_of_mem hvalid g n p hn,
    Real.dist_eq, verticalMap_def, verticalMap_def]
  dsimp only
  rw [planarPart_apply]
  have hdiff : D.alpha5 n * xCoord (D.baseAffineInv n p.1) +
        D.alpha6 n * yCoord (D.baseAffineInv n p.1) + D.beta3 n +
        D.alpha7 n * f.toContinuousMap ⟨D.baseAffineInv n p.1,
          D.baseAffineInv_mapsTo_baseDomain n hn⟩ -
      (D.alpha5 n * xCoord (D.baseAffineInv n p.1) +
        D.alpha6 n * yCoord (D.baseAffineInv n p.1) + D.beta3 n +
        D.alpha7 n * g.toContinuousMap ⟨D.baseAffineInv n p.1,
          D.baseAffineInv_mapsTo_baseDomain n hn⟩) =
      D.alpha7 n * (f.toContinuousMap ⟨D.baseAffineInv n p.1,
          D.baseAffineInv_mapsTo_baseDomain n hn⟩ -
        g.toContinuousMap ⟨D.baseAffineInv n p.1,
          D.baseAffineInv_mapsTo_baseDomain n hn⟩) := by ring
  rw [hdiff, abs_mul]
  have hn_le : |D.alpha7 n| ≤ (α : ℝ) := by
    rw [hα_coe]
    exact Finset.le_sup' (fun m => |D.alpha7 m|) (Finset.mem_univ n)
  have hf_le : |f.toContinuousMap ⟨D.baseAffineInv n p.1,
        D.baseAffineInv_mapsTo_baseDomain n hn⟩ -
      g.toContinuousMap ⟨D.baseAffineInv n p.1,
        D.baseAffineInv_mapsTo_baseDomain n hn⟩| ≤
      dist f.toContinuousMap g.toContinuousMap := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  exact mul_le_mul hn_le hf_le (abs_nonneg _) α.2

/-- Unique fixed-point bivariate fractal interpolation function $f^* \in \mathbb{F}$ of the
Read–Bajraktarević operator $T$ (Theorem 2.1). -/
noncomputable def rbFixedPoint (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    InterpSpace D :=
  (D.contractingWith_rbOperator hvalid).fixedPoint (D.rbOperator hvalid)

theorem rbFixedPoint_def (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    D.rbFixedPoint hvalid =
      (D.contractingWith_rbOperator hvalid).fixedPoint (D.rbOperator hvalid) :=
  (by unfold rbFixedPoint; rfl : D.rbFixedPoint hvalid = _)

theorem rbOperator_rbFixedPoint (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    D.rbOperator hvalid (D.rbFixedPoint hvalid) = D.rbFixedPoint hvalid :=
  (D.contractingWith_rbOperator hvalid).fixedPoint_isFixedPt

/-- Uniqueness of the fixed-point BFIF $f^* \in \mathbb{F}$: any fixed point of
`D.rbOperator hvalid` coincides with `D.rbFixedPoint hvalid`. -/
theorem rbFixedPoint_unique (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    {f : InterpSpace D} (hf : D.rbOperator hvalid f = f) :
    f = D.rbFixedPoint hvalid :=
  (D.contractingWith_rbOperator hvalid).fixedPoint_unique hf

/-- Fixed-point functional equation satisfied by $f^*$ on each subtriangle $D_n$
(Equation (7)). -/
theorem rbFixedPoint_spec (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n) :
    (D.rbFixedPoint hvalid).toContinuousMap ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ =
      D.verticalMap n (D.baseAffineInv n p,
        (D.rbFixedPoint hvalid).toContinuousMap
          ⟨D.baseAffineInv n p, D.baseAffineInv_mapsTo_baseDomain n hp⟩) := by
  let pD : D.base.domain := ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩
  have hfix := congrArg (fun g : InterpSpace D => g.toContinuousMap pD)
    (D.rbOperator_rbFixedPoint hvalid)
  exact hfix.symm.trans (D.rbFun_eq_of_mem hvalid (D.rbFixedPoint hvalid) n pD hp)

/-- Explicit interpolation property of the fixed-point BFIF $f^* \in \mathbb{F}$ at every
subtriangle vertex $(x_{nj}, y_{nj})$ (Theorem 2.1). -/
theorem rbFixedPoint_interpolates (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (n : D.ι) (j : Fin 3) :
    (D.rbFixedPoint hvalid).toContinuousMap ⟨D.subVerts n j, D.subVerts_mem_domain n j⟩ =
      D.zSub n j :=
  (D.rbFixedPoint hvalid).interpolates n j

/-- The compact graph $\{(x, y, f^*(x, y)) : (x, y) \in D\}$ inside `WeightedR3 θ`. -/
noncomputable def bfifGraphCompacts (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (θ : ℝ) [Fact (0 < θ)] :
    TopologicalSpace.NonemptyCompacts (WeightedR3 θ) where
  carrier := Set.range fun p : D.base.domain =>
    WeightedR3.ofCoords p.1 ((D.rbFixedPoint hvalid).toContinuousMap p)
  isCompact' := by
    refine isCompact_range ?_
    have hcont_val : Continuous fun p : D.base.domain =>
        (p.1, (D.rbFixedPoint hvalid).toContinuousMap p) :=
      continuous_subtype_val.prodMk (D.rbFixedPoint hvalid).toContinuousMap.continuous
    have hfun : (fun p : D.base.domain =>
          (WeightedR3.ofCoords p.1 ((D.rbFixedPoint hvalid).toContinuousMap p) :
            WeightedR3 θ)) =
        (weightedR3HomeomorphProd θ).symm ∘
          fun p : D.base.domain => (p.1, (D.rbFixedPoint hvalid).toContinuousMap p) := by
      funext p
      exact (weightedR3HomeomorphProd_symm_apply θ
        (p.1, (D.rbFixedPoint hvalid).toContinuousMap p)).symm
    rw [hfun]
    exact (weightedR3HomeomorphProd θ).symm.continuous.comp hcont_val
  nonempty' := by
    refine ⟨WeightedR3.ofCoords D.base.v₁ ((D.rbFixedPoint hvalid).toContinuousMap
      ⟨D.base.v₁, D.base.vertex_mem_domain 0⟩), ?_⟩
    exact ⟨⟨D.base.v₁, D.base.vertex_mem_domain 0⟩, rfl⟩

theorem bfifGraphCompacts_def (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (θ : ℝ) [Fact (0 < θ)] :
    (D.bfifGraphCompacts hvalid θ : Set (WeightedR3 θ)) =
      Set.range fun p : D.base.domain =>
        WeightedR3.ofCoords p.1 ((D.rbFixedPoint hvalid).toContinuousMap p) :=
  (by unfold bfifGraphCompacts; rfl :
    (D.bfifGraphCompacts hvalid θ : Set (WeightedR3 θ)) = _)

/-- The graph $G' = \{(x, y, f^*(x, y)) : (x, y) \in D\}$ of the fixed-point BFIF is always
invariant under the Hutchinson operator $W(G') = \bigcup_{n=1}^N w_n(G')$. -/
theorem bfifGraphCompacts_invariant (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (θ : ℝ) [Fact (0 < θ)] :
    (D.bfifGraphCompacts hvalid θ : Set (WeightedR3 θ)) =
      ⋃ n, D.weightedIfsMap θ n '' (D.bfifGraphCompacts hvalid θ : Set (WeightedR3 θ)) := by
  ext q
  simp only [bfifGraphCompacts_def, Set.mem_iUnion, Set.mem_image, Set.mem_range,
    Subtype.exists]
  constructor
  · rintro ⟨p, hpD, rfl⟩
    have hp : p ∈ ⋃ n, D.subDomain n := D.cover_domain ▸ hpD
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    let u : D.base.domain := ⟨D.baseAffineInv n p, D.baseAffineInv_mapsTo_baseDomain n hn⟩
    refine ⟨n, WeightedR3.ofCoords u.1 ((D.rbFixedPoint hvalid).toContinuousMap u),
      ⟨u.1, u.2, rfl⟩, ?_⟩
    apply WeightedR3.ext
    · simp only [D.point_weightedIfsMap, WeightedR3.point_ofCoords]
      exact D.baseAffineMap_apply_baseAffineInv n p
    · simp only [D.height_weightedIfsMap, WeightedR3.point_ofCoords,
        WeightedR3.height_ofCoords]
      exact (D.rbFixedPoint_spec hvalid n hn).symm
  · rintro ⟨n, _, ⟨u, huD, rfl⟩, rfl⟩
    have hmem : D.baseAffineMap n u ∈ D.subDomain n :=
      D.baseAffineMap_mapsTo_subDomain n huD
    have hpD : D.baseAffineMap n u ∈ D.base.domain :=
      D.subDomain_subset_domain n hmem
    refine ⟨D.baseAffineMap n u, hpD, ?_⟩
    have hspec := D.rbFixedPoint_spec hvalid n hmem
    have hinv : D.baseAffineInv n (D.baseAffineMap n u) = u :=
      D.baseAffineInv_apply_baseAffineMap n u
    have hsub : (⟨D.baseAffineInv n (D.baseAffineMap n u),
        D.baseAffineInv_mapsTo_baseDomain n hmem⟩ : D.base.domain) = ⟨u, huD⟩ :=
      Subtype.ext hinv
    apply WeightedR3.ext
    · simp only [D.point_weightedIfsMap, WeightedR3.point_ofCoords]
    · simp only [D.height_weightedIfsMap, WeightedR3.point_ofCoords,
        WeightedR3.height_ofCoords]
      rw [hspec]
      exact congrArg (D.verticalMap n)
        (Prod.ext hinv (congrArg (D.rbFixedPoint hvalid).toContinuousMap hsub))

/-- Theorem 2.1 (hyperbolic form): Whenever the weighted IFS `D.weightedIfsMap θ` is hyperbolic,
its unique nonempty compact attractor $G$ coincides with the graph
$G' = \{(x, y, f^*(x, y)) : (x, y) \in D\}$ of the unique interpolating BFIF
$f^* \in \mathbb{F}$. -/
theorem attractor_eq_bfifGraphCompacts (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    {θ : ℝ} [Fact (0 < θ)] (hw : Dynamics.IsHyperbolicIFS (D.weightedIfsMap θ))
    {G : TopologicalSpace.NonemptyCompacts (WeightedR3 θ)}
    (hG : (G : Set (WeightedR3 θ)) =
      ⋃ n, D.weightedIfsMap θ n '' (G : Set (WeightedR3 θ))) :
    G = D.bfifGraphCompacts hvalid θ := by
  have h1 := Dynamics.eq_attractor_of_iUnion_image_eq hw hG.symm
  have h2 := Dynamics.eq_attractor_of_iUnion_image_eq hw
    (D.bfifGraphCompacts_invariant hvalid θ).symm
  exact h1.trans h2.symm

/-- Theorem 2.1: Under base $\ell_1$-contraction `hbase`, there exists a weighted metric $\sigma$
(`WeightedR3 θ`) for which the IFS is hyperbolic and its unique nonempty compact attractor $G$
coincides with the graph $G' = \{(x, y, f^*(x, y)) : (x, y) \in D\}$ of the unique fixed-point
interpolating BFIF $f^* \in \mathbb{F}$. -/
theorem graph_eq_attractor (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (hbase : ∀ n, max (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|) < 1) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (G : TopologicalSpace.NonemptyCompacts (WeightedR3 θ)),
      Dynamics.IsHyperbolicIFS (D.weightedIfsMap θ) ∧
      (G : Set (WeightedR3 θ)) =
        ⋃ n, D.weightedIfsMap θ n '' (G : Set (WeightedR3 θ)) ∧
      (∀ G' : TopologicalSpace.NonemptyCompacts (WeightedR3 θ),
        (G' : Set (WeightedR3 θ)) =
          ⋃ n, D.weightedIfsMap θ n '' (G' : Set (WeightedR3 θ)) → G' = G) ∧
      D.bfifGraphCompacts hvalid θ = G := by
  obtain ⟨θ, hθ, _, _, hhyp, G, hG_inv, hG_uniq⟩ :=
    exists_hyperbolic_metric_and_attractor D hbase
  exact ⟨θ, hθ, G, hhyp.isHyperbolicIFS, hG_inv, hG_uniq,
    hG_uniq (D.bfifGraphCompacts hvalid θ) (D.bfifGraphCompacts_invariant hvalid θ)⟩

/-- Vertical contractivity $|\alpha_{n7}| < 1$ expressed via
`Dynamics.IsRBVerticallyContractive`. -/
theorem isRBVerticallyContractive (D : TriangulationIFSData) :
    Dynamics.IsRBVerticallyContractive D.alpha7 :=
  D.abs_alpha7_lt_one

/-- Vertex interpolation datum $z_0 : \mathbb{R}^2 \to \mathbb{R}$ mapping each subtriangle vertex
$(x_{nj}, y_{nj})$ to $z_{nj}$ and $0$ elsewhere. -/
noncomputable def interpDataFun (D : TriangulationIFSData) (p : Point2) : ℝ := by
  classical
  exact if h : ∃ q : D.ι × Fin 3, D.subVerts q.1 q.2 = p then
    D.zSub h.choose.1 h.choose.2
  else 0

theorem interpDataFun_def (D : TriangulationIFSData) (p : Point2) :
    D.interpDataFun p = by
      classical
      exact if h : ∃ q : D.ι × Fin 3, D.subVerts q.1 q.2 = p then
        D.zSub h.choose.1 h.choose.2
      else 0 :=
  (by unfold interpDataFun; rfl : D.interpDataFun p = _)

@[simp]
theorem interpDataFun_apply_subVerts (D : TriangulationIFSData) (n : D.ι) (j : Fin 3) :
    D.interpDataFun (D.subVerts n j) = D.zSub n j := by
  classical
  rw [interpDataFun_def]
  split_ifs with hex
  · exact D.zSub_consistent hex.choose.1 n hex.choose.2 j hex.choose_spec
  · exact absurd ⟨(n, j), rfl⟩ hex

theorem interpDataFun_apply_base_vertex (D : TriangulationIFSData) (j : Fin 3) :
    D.interpDataFun (D.base.vertex j) = D.zBase j := by
  obtain ⟨m, k, hmk⟩ := D.exists_subVerts_eq_base_vertex j
  rw [← hmk, D.interpDataFun_apply_subVerts]
  exact D.zSub_base_consistent m k j hmk

/-- On a valid triangulation, the triangulation data satisfies the general Read–Bajraktarević
compatibility predicate `Dynamics.IsRBCompatible` from
`PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic`. -/
theorem isRBCompatible (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    Dynamics.IsRBCompatible D.base.domain (fun n p => D.baseAffineMap n p)
      (fun n p => D.baseAffineInv n p)
      (Set.range fun q : D.ι × Fin 3 => D.subVerts q.1 q.2) D.interpDataFun D.alpha7
      (fun n p => D.planarPart n p) := by
  classical
  refine ⟨⟨D.base.v₁, D.base.vertex_mem_domain 0⟩, D.isCompact_baseDomain, ?_, ?_, ?_,
    fun n => (D.baseAffineMap n).continuous_of_finiteDimensional.continuousOn,
    fun n => (D.baseAffineInv n).continuous_of_finiteDimensional.continuousOn,
    fun n u _ => D.baseAffineInv_apply_baseAffineMap n u,
    fun n => (D.planarPart n).continuous_of_finiteDimensional.continuousOn, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact D.subVerts_mem_domain q.1 q.2
  · obtain ⟨f₀⟩ := nonempty_interpSpace D
    refine ⟨fun p => if hp : p ∈ D.base.domain then f₀.toContinuousMap ⟨p, hp⟩ else 0, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hdom : D.base.domain.domRestrict
          (fun p => if hp : p ∈ D.base.domain then f₀.toContinuousMap ⟨p, hp⟩ else 0) =
          fun p : D.base.domain => f₀.toContinuousMap p := by
        funext p
        simp only [Set.domRestrict_apply]
        split_ifs with hp
        · rfl
        · exact absurd p.2 hp
      rw [hdom]
      exact f₀.toContinuousMap.continuous
    · rintro _ ⟨q, rfl⟩
      dsimp only
      split_ifs with hp
      · rw [f₀.interpolates q.1 q.2, D.interpDataFun_apply_subVerts]
      · exact absurd (D.subVerts_mem_domain q.1 q.2) hp
  · simp_rw [D.baseAffineMap_image_domain]
    exact D.cover_domain.symm
  · intro f hf i j x hi hj
    rw [D.baseAffineMap_image_domain i] at hi
    rw [D.baseAffineMap_image_domain j] at hj
    simp only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul]
    by_cases hnonvert : ∀ k : Fin 3, x ≠ D.subVerts i k
    · obtain ⟨hinv, hQ⟩ := D.overlap_inv_and_planarPart_eq hvalid i j x hi hj hnonvert
      have hα : D.alpha7 i = D.alpha7 j := hvalid.2 i j x hi hj hnonvert
      rw [hQ, hinv, hα]
    · push Not at hnonvert
      obtain ⟨k₀, rfl⟩ := hnonvert
      have hjk₀ : D.subVerts j k₀ = D.subVerts i k₀ :=
        D.subVerts_eq_of_mem_subDomain hvalid hj
      have hinv_i : D.baseAffineInv i (D.subVerts i k₀) = D.base.vertex k₀ :=
        D.baseAffineInv_apply_vertex i k₀
      have hinv_j : D.baseAffineInv j (D.subVerts i k₀) = D.base.vertex k₀ := by
        rw [← hjk₀]
        exact D.baseAffineInv_apply_vertex j k₀
      obtain ⟨m, r, hmr⟩ := D.exists_subVerts_eq_base_vertex k₀
      have hfv : f (D.base.vertex k₀) = D.zBase k₀ := by
        have hmemR : D.base.vertex k₀ ∈ Set.range fun q : D.ι × Fin 3 => D.subVerts q.1 q.2 :=
          ⟨(m, r), hmr⟩
        rw [hf _ hmemR, D.interpDataFun_apply_base_vertex]
      rw [hinv_i, hinv_j, hfv]
      have hvi := D.verticalMap_apply_vertex i k₀
      have hvj := D.verticalMap_apply_vertex j k₀
      rw [verticalMap_def] at hvi hvj
      have hz : D.zSub i k₀ = D.zSub j k₀ := D.zSub_consistent i j k₀ k₀ hjk₀.symm
      linarith
  · intro f hf i p hp hi
    rw [D.baseAffineMap_image_domain i] at hi
    rcases hp with ⟨⟨m, k⟩, rfl⟩
    have hik : D.subVerts i k = D.subVerts m k := D.subVerts_eq_of_mem_subDomain hvalid hi
    have hinv_i : D.baseAffineInv i (D.subVerts m k) = D.base.vertex k := by
      rw [← hik]
      exact D.baseAffineInv_apply_vertex i k
    obtain ⟨m', r', hmr'⟩ := D.exists_subVerts_eq_base_vertex k
    have hfv : f (D.base.vertex k) = D.zBase k := by
      have hmemR : D.base.vertex k ∈ Set.range fun q : D.ι × Fin 3 => D.subVerts q.1 q.2 :=
        ⟨(m', r'), hmr'⟩
      rw [hf _ hmemR, D.interpDataFun_apply_base_vertex]
    simp only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul, hinv_i, hfv,
      D.interpDataFun_apply_subVerts]
    have hvi := D.verticalMap_apply_vertex i k
    rw [verticalMap_def] at hvi
    have hz : D.zSub i k = D.zSub m k := D.zSub_consistent i m k k hik
    linarith

/-- Identification of `D.rbFixedPoint hvalid` with the abstract fractal interpolation function
`(D.isRBCompatible hvalid).fif D.isRBVerticallyContractive` from
`PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic`. -/
theorem rbFixedPoint_eqOn_fif (D : TriangulationIFSData) (hvalid : D.ValidTriangulation) :
    Set.EqOn
      (fun p => by
        classical
        exact if hp : p ∈ D.base.domain then
          (D.rbFixedPoint hvalid).toContinuousMap ⟨p, hp⟩ else 0)
      ((D.isRBCompatible hvalid).fif D.isRBVerticallyContractive) D.base.domain := by
  classical
  refine (D.isRBCompatible hvalid).eqOn_fif_of_functional_eq D.isRBVerticallyContractive ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have hdom : D.base.domain.domRestrict
        (fun p => if hp : p ∈ D.base.domain then
          (D.rbFixedPoint hvalid).toContinuousMap ⟨p, hp⟩ else 0) =
        fun p : D.base.domain => (D.rbFixedPoint hvalid).toContinuousMap p := by
      funext p
      simp only [Set.domRestrict_apply]
      split_ifs with hp
      · rfl
      · exact absurd p.2 hp
    rw [hdom]
    exact (D.rbFixedPoint hvalid).toContinuousMap.continuous
  · rintro _ ⟨q, rfl⟩
    split_ifs with hp
    · rw [(D.rbFixedPoint hvalid).interpolates q.1 q.2, D.interpDataFun_apply_subVerts]
    · exact absurd (D.subVerts_mem_domain q.1 q.2) hp
  · intro i u hu
    have hmem : D.baseAffineMap i u ∈ D.subDomain i := D.baseAffineMap_mapsTo_subDomain i hu
    have hdom : D.baseAffineMap i u ∈ D.base.domain := D.subDomain_subset_domain i hmem
    split_ifs
    have hspec := D.rbFixedPoint_spec hvalid i hmem
    have hinv : D.baseAffineInv i (D.baseAffineMap i u) = u :=
      D.baseAffineInv_apply_baseAffineMap i u
    have hsub1 : (⟨D.baseAffineMap i u, hdom⟩ : D.base.domain) =
        ⟨D.baseAffineMap i u, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨i, hmem⟩⟩ :=
      Subtype.ext rfl
    have hsub2 : (⟨D.baseAffineInv i (D.baseAffineMap i u),
        D.baseAffineInv_mapsTo_baseDomain i hmem⟩ : D.base.domain) = ⟨u, hu⟩ :=
      Subtype.ext hinv
    rw [hsub1, hspec, hsub2, hinv, verticalMap_def, smul_eq_mul, add_comm]

end TriangulationIFSData

/-- Equation of the plane passing through three non-collinear points
$(p_1, z_1), (p_2, z_2), (p_3, z_3) \in \mathbb{R}^2 \times \mathbb{R}$
(Equations (10)–(11) in Section 4). -/
@[expose] noncomputable def planeThrough (p₁ p₂ p₃ : Point2) (z₁ z₂ z₃ : ℝ) : Point2 →ᵃ[ℝ] ℝ :=
  let den := twiceSignedArea p₁ p₂ p₃
  let cy := xCoord p₂ * z₃ - xCoord p₃ * z₂ + xCoord p₃ * z₁ - xCoord p₁ * z₃ +
    xCoord p₁ * z₂ - xCoord p₂ * z₁
  let cx := -(yCoord p₂ * z₃ - yCoord p₃ * z₂ + yCoord p₃ * z₁ - yCoord p₁ * z₃ +
    yCoord p₁ * z₂ - yCoord p₂ * z₁)
  let c0 := -((xCoord p₃ * yCoord p₂ - xCoord p₂ * yCoord p₃) * z₁ +
    (xCoord p₁ * yCoord p₃ - xCoord p₃ * yCoord p₁) * z₂ +
    (xCoord p₂ * yCoord p₁ - xCoord p₁ * yCoord p₂) * z₃)
  { toFun := fun p => (cy * yCoord p + cx * xCoord p + c0) / den
    linear :=
      { toFun := fun p => (cy * yCoord p + cx * xCoord p) / den
        map_add' := fun p q => by simp [xCoord_def, yCoord_def]; ring
        map_smul' := fun r p => by simp [xCoord_def, yCoord_def]; ring }
    map_vadd' := fun p v => by simp [xCoord_def, yCoord_def]; ring }

theorem planeThrough_def (p₁ p₂ p₃ : Point2) (z₁ z₂ z₃ : ℝ) :
    planeThrough p₁ p₂ p₃ z₁ z₂ z₃ =
      let den := twiceSignedArea p₁ p₂ p₃
      let cy := xCoord p₂ * z₃ - xCoord p₃ * z₂ + xCoord p₃ * z₁ - xCoord p₁ * z₃ +
        xCoord p₁ * z₂ - xCoord p₂ * z₁
      let cx := -(yCoord p₂ * z₃ - yCoord p₃ * z₂ + yCoord p₃ * z₁ - yCoord p₁ * z₃ +
        yCoord p₁ * z₂ - yCoord p₂ * z₁)
      let c0 := -((xCoord p₃ * yCoord p₂ - xCoord p₂ * yCoord p₃) * z₁ +
        (xCoord p₁ * yCoord p₃ - xCoord p₃ * yCoord p₁) * z₂ +
        (xCoord p₂ * yCoord p₁ - xCoord p₁ * yCoord p₂) * z₃)
      { toFun := fun p => (cy * yCoord p + cx * xCoord p + c0) / den
        linear :=
          { toFun := fun p => (cy * yCoord p + cx * xCoord p) / den
            map_add' := fun p q => by simp [xCoord_def, yCoord_def]; ring
            map_smul' := fun r p => by simp [xCoord_def, yCoord_def]; ring }
        map_vadd' := fun p v => by simp [xCoord_def, yCoord_def]; ring } := rfl

theorem planeThrough_apply_verts {p₁ p₂ p₃ : Point2} (harea : twiceSignedArea p₁ p₂ p₃ ≠ 0)
    (z₁ z₂ z₃ : ℝ) :
    planeThrough p₁ p₂ p₃ z₁ z₂ z₃ p₁ = z₁ ∧
    planeThrough p₁ p₂ p₃ z₁ z₂ z₃ p₂ = z₂ ∧
    planeThrough p₁ p₂ p₃ z₁ z₂ z₃ p₃ = z₃ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [planeThrough, AffineMap.coe_mk]; field_simp [harea]
    dsimp [twiceSignedArea_def]; ring
  · simp only [planeThrough, AffineMap.coe_mk]; field_simp [harea]
    dsimp [twiceSignedArea_def]; ring
  · simp only [planeThrough, AffineMap.coe_mk]; field_simp [harea]
    dsimp [twiceSignedArea_def]; ring

namespace TriangulationIFSData

/-- The plane $h_n(x, y)$ passing through the three vertices of subtriangle $D_n$
(Equation (10)). -/
@[expose] noncomputable def subPlane (D : TriangulationIFSData) (n : D.ι) : Point2 →ᵃ[ℝ] ℝ :=
  planeThrough (D.subVerts n 0) (D.subVerts n 1) (D.subVerts n 2)
    (D.zSub n 0) (D.zSub n 1) (D.zSub n 2)

theorem subPlane_def (D : TriangulationIFSData) (n : D.ι) :
    D.subPlane n =
      planeThrough (D.subVerts n 0) (D.subVerts n 1) (D.subVerts n 2)
        (D.zSub n 0) (D.zSub n 1) (D.zSub n 2) := rfl

/-- The plane $b(x, y)$ passing through the three vertices of the outer triangle $D$
(Equation (11)). -/
@[expose] noncomputable def basePlane (D : TriangulationIFSData) : Point2 →ᵃ[ℝ] ℝ :=
  planeThrough D.base.v₁ D.base.v₂ D.base.v₃ (D.zBase 0) (D.zBase 1) (D.zBase 2)

theorem basePlane_def (D : TriangulationIFSData) :
    D.basePlane =
      planeThrough D.base.v₁ D.base.v₂ D.base.v₃ (D.zBase 0) (D.zBase 1) (D.zBase 2) := rfl

theorem subPlane_apply_vertex (D : TriangulationIFSData) (n : D.ι) (j : Fin 3) :
    D.subPlane n (D.subVerts n j) = D.zSub n j := by
  have h := planeThrough_apply_verts (D.subVerts_nondeg n) (D.zSub n 0) (D.zSub n 1) (D.zSub n 2)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem basePlane_apply_vertex (D : TriangulationIFSData) (j : Fin 3) :
    D.basePlane (D.base.vertex j) = D.zBase j := by
  have h := planeThrough_apply_verts D.base.area_ne_zero (D.zBase 0) (D.zBase 1) (D.zBase 2)
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem affineMap_eq_bary_sum (T : Triangle2) (f : Point2 →ᵃ[ℝ] ℝ) (p : Point2) :
    f p = baryCoord T 0 p * f T.v₁ + baryCoord T 1 p * f T.v₂ + baryCoord T 2 p * f T.v₃ := by
  have hrec := baryCoord_reconstruct T p
  have hsum := baryCoord_sum_one T p
  have hsub_lin : ∀ u v : Point2, f u - f v = f.linear (u - v) := by
    intro u v
    have h := f.map_vadd v (u - v)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
    linarith
  have hdiff : p - T.v₃ =
      baryCoord T 0 p • (T.v₁ - T.v₃) + baryCoord T 1 p • (T.v₂ - T.v₃) := by
    have hb2 : baryCoord T 2 p = 1 - baryCoord T 0 p - baryCoord T 1 p := by linarith
    conv_lhs => rw [← hrec, hb2]
    module
  have hlin := hsub_lin p T.v₃
  rw [hdiff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← hsub_lin, ← hsub_lin] at hlin
  have h3 : (baryCoord T 0 p + baryCoord T 1 p + baryCoord T 2 p) * f T.v₃ = f T.v₃ := by
    rw [hsum, one_mul]
  linarith

/-- Barycentric representation of the subtriangle plane $h_n(p)$:
$$h_n(p) = \sum_{j=0}^2 \lambda_{nj}(p) z_{nj}.$$ -/
theorem subPlane_eq_bary_sum (D : TriangulationIFSData) (n : D.ι) (p : Point2) :
    D.subPlane n p =
      baryCoord (D.subTriangle n) 0 p * D.zSub n 0 +
        baryCoord (D.subTriangle n) 1 p * D.zSub n 1 +
        baryCoord (D.subTriangle n) 2 p * D.zSub n 2 := by
  rw [affineMap_eq_bary_sum (D.subTriangle n) (D.subPlane n) p]
  change baryCoord (D.subTriangle n) 0 p * D.subPlane n (D.subVerts n 0) +
      baryCoord (D.subTriangle n) 1 p * D.subPlane n (D.subVerts n 1) +
      baryCoord (D.subTriangle n) 2 p * D.subPlane n (D.subVerts n 2) = _
  rw [D.subPlane_apply_vertex n 0, D.subPlane_apply_vertex n 1, D.subPlane_apply_vertex n 2]

/-- Barycentric representation of the base plane $b(p)$:
$$b(p) = \sum_{j=0}^2 \lambda_{j}(p) z_{j}.$$ -/
theorem basePlane_eq_bary_sum (D : TriangulationIFSData) (p : Point2) :
    D.basePlane p =
      baryCoord D.base 0 p * D.zBase 0 +
        baryCoord D.base 1 p * D.zBase 1 +
        baryCoord D.base 2 p * D.zBase 2 := by
  rw [affineMap_eq_bary_sum D.base D.basePlane p]
  change baryCoord D.base 0 p * D.basePlane (D.base.vertex 0) +
      baryCoord D.base 1 p * D.basePlane (D.base.vertex 1) +
      baryCoord D.base 2 p * D.basePlane (D.base.vertex 2) = _
  rw [D.basePlane_apply_vertex 0, D.basePlane_apply_vertex 1, D.basePlane_apply_vertex 2]

/-- Section 4 (following Equation (11)):
$Q_n(x, y) = h_n(L_n(x, y)) - \alpha_{n7} b(x, y)$ for all $(x, y) \in \mathbb{R}^2$. -/
theorem planarPart_eq_subPlane_sub_basePlane (D : TriangulationIFSData) (n : D.ι) (p : Point2) :
    D.planarPart n p = D.subPlane n (D.baseAffineMap n p) - D.alpha7 n * D.basePlane p := by
  let g : Point2 →ᵃ[ℝ] ℝ := (D.subPlane n).comp (D.baseAffineMap n)
  have hg_apply : D.subPlane n (D.baseAffineMap n p) = g p := rfl
  rw [hg_apply, affineMap_eq_bary_sum D.base (D.planarPart n) p,
    affineMap_eq_bary_sum D.base g p, affineMap_eq_bary_sum D.base D.basePlane p]
  have hv : ∀ j : Fin 3,
      D.planarPart n (D.base.vertex j) =
        g (D.base.vertex j) - D.alpha7 n * D.basePlane (D.base.vertex j) := by
    intro j
    dsimp [g, AffineMap.comp_apply]
    rw [D.baseAffineMap_apply_vertex, D.subPlane_apply_vertex, D.basePlane_apply_vertex]
    have hvj := D.verticalMap_apply_vertex n j
    rw [verticalMap_def] at hvj
    linarith
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  simp only [Triangle2.vertex_zero, Triangle2.vertex_one, Triangle2.vertex_two] at h0 h1 h2
  rw [h0, h1, h2]
  ring

/-- Theorem 4.1 (Equation (9)): On each subtriangle $D_n$, the bivariate fractal interpolation
function $f^*$ satisfies
$$f^*(x, y) = h_n(x, y) + \alpha_{n7}(f^* - b)(L_n^{-1}(x, y)),$$
where $h_n$ and $b$ are the planes passing through the vertices of $D_n$ and $D$. -/
theorem bfif_subPlane_relation (D : TriangulationIFSData) (hvalid : D.ValidTriangulation)
    (n : D.ι) {p : Point2} (hp : p ∈ D.subDomain n) :
    (D.rbFixedPoint hvalid).toContinuousMap
        ⟨p, D.cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩⟩ =
      D.subPlane n p + D.alpha7 n *
        ((D.rbFixedPoint hvalid).toContinuousMap
            ⟨D.baseAffineInv n p, D.baseAffineInv_mapsTo_baseDomain n hp⟩ -
          D.basePlane (D.baseAffineInv n p)) := by
  rw [D.rbFixedPoint_spec hvalid n hp, verticalMap_def,
    D.planarPart_eq_subPlane_sub_basePlane n (D.baseAffineInv n p),
    D.baseAffineMap_apply_baseAffineInv n p]
  ring

end TriangulationIFSData

end

end Papers.arxiv_2210_06435

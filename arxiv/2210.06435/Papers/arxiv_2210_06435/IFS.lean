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

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2210_06435.Triangulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Function System and Attractor for Bivariate Fractal Interpolation

This module formalizes Section 2.2 (through Proposition 2.1) of Aparna M P and P Paramanathan,
`arXiv:2210.06435v1`:
- 3-colored triangulation data on a non-degenerate triangle $D \subseteq \mathbb{R}^2$.
- Explicit Cramer's-rule coefficients $\alpha_{n1}, \dots, \alpha_{n6}, \beta_{n1}, \beta_{n2},
  \beta_{n3}$, the invertible affine base maps $L_n : \mathbb{R}^2 \toᵃ[\mathbb{R}] \mathbb{R}^2$,
  vertical maps $F_n(x, y, z) = Q_n(x, y) + \alpha_{n7} z$, and 3D IFS maps
  $w_n(x, y, z) = (L_n(x, y), F_n(x, y, z))$ together with their $3 \times 3$ matrix
  representation (`TriangulationIFSData.ifsMatrix`, `TriangulationIFSData.ifsMap_eq_matrix_vec`).
- Verification of the endpoint conditions $L_n(x_j, y_j) = (x_{nj}, y_{nj})$ and
  $F_n(x_j, y_j, z_j) = z_{nj}$.
- Instantiation of the weighted metric $\sigma((x, y, z), (x', y', z')) = |x - x'| + |y - y'| +
  \theta |z - z'|$ via `Dynamics.WeightedSkewProd Point2L1 ℝ θ` (`WeightedR3 θ`), bridge
  homeomorphisms `point2HomeomorphL1` and `weightedR3HomeomorphProd`, bi-Lipschitz equivalence to
  Euclidean $\mathbb{R}^3$ (`weightedR3_euclidean3_equiv`), hyperbolicity
  (`Dynamics.IsHyperbolicIFSWith`) of the IFS, existence and uniqueness of the nonempty compact
  attractor $G = \bigcup_{n=1}^N w_n(G)$ via
  `PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson`,
  and fixed-point membership (`TriangulationIFSData.mem_attractor_of_fixedPt`).

## Main declarations

- `Papers.arxiv_2210_06435.TriangulationIFSData`: 3-colored triangulation, interpolation data,
  and vertical scaling factors $\alpha_{n7} \in (-1, 1)$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.baseAffineMap`: The affine contraction $L_n$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.verticalMap`: The vertical map $F_n$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.ifsMap`: The 3D IFS map $w_n = (L_n, F_n)$.
- `Papers.arxiv_2210_06435.TriangulationIFSData.ifsMatrix`: The $3 \times 3$ matrix of $w_n$
  in Equation (5).
- `Papers.arxiv_2210_06435.Point2L1`: $\mathbb{R}^2$ with the $\ell_1$ norm (`PiLp 1`).
- `Papers.arxiv_2210_06435.WeightedR3`: Canonical weighted skew-product carrier
  `Dynamics.WeightedSkewProd Point2L1 ℝ θ` equipped with the weighted metric $\sigma$.
- `Papers.arxiv_2210_06435.weightedR3HomeomorphProd`: Homeomorphism `WeightedR3 θ ≃ₜ Point2 × ℝ`.
- `Papers.arxiv_2210_06435.weightedR3ToEuclidean3`: Canonical map from `WeightedR3 θ` to
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2210_06435.weightedR3HomeomorphEuclidean3`: Bi-Lipschitz homeomorphism
  `WeightedR3 θ ≃ₜ EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2210_06435.weightedR3_euclidean3_equiv`: Direct bi-Lipschitz equivalence between
  `WeightedR3 θ` and `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2210_06435.exists_hyperbolic_metric_and_attractor`: Proposition 2.1 establishing
  metric equivalence, `Dynamics.IsHyperbolicIFSWith` contractivity, and unique attractor $G$.
- `Papers.arxiv_2210_06435.exists_euclidean3_attractor`: Unique nonempty compact attractor
  $G_{\mathrm{eucl}} \subseteq \mathbb{R}^3$ for the conjugate Euclidean $\mathbb{R}^3$ IFS.
- `Papers.arxiv_2210_06435.TriangulationIFSData.mem_attractor_of_fixedPt`: Any fixed point of
  a branch map $w_n$ belongs to the attractor $G$.

## Source correspondence

- `main.tex`, Section 2.2, Equations (1)–(5), and Proposition 2.1.

## Formalization Notes

- `exists_hyperbolic_metric_and_attractor` and `exists_euclidean3_attractor` make explicit the
  sharp base $\ell_1$-contraction condition
  `hbase : ∀ n, max (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|) < 1`
  (Proposition 2.1, `main.tex`, lines 184–227; refuted without `hbase` in
  `prop2_1_weightedR3_counterexample`). See `README.md` (*Formalization Notes*).
-/

namespace Papers.arxiv_2210_06435

public section

/-- Data specifying a 3-colored triangulation $D = \bigcup_{n} D_n$ of a non-degenerate triangle
$D \subseteq \mathbb{R}^2$, interpolation values $z_{nj}$, and vertical scaling factors
$\alpha_{n7} \in (-1, 1)$. -/
structure TriangulationIFSData where
  /-- Outer triangular domain $D$. -/
  base : Triangle2
  /-- Data values $z_1, z_2, z_3$ at the vertices of $D$. -/
  zBase : Fin 3 → ℝ
  /-- Index type for the $N$ subtriangles ($N \ge 1$). -/
  ι : Type*
  /-- Finiteness instance for the subtriangle index type `ι`. -/
  [fintype : Fintype ι]
  /-- Nonemptiness witness for the subtriangle index type `ι`. -/
  [nonempty : Nonempty ι]
  /-- Vertices $(x_{nj}, y_{nj})$ of subtriangle $D_n$, ordered by vertex colors $1, 2, 3$. -/
  subVerts : ι → Fin 3 → Point2
  /-- Each subtriangle $D_n$ is non-degenerate. -/
  subVerts_nondeg : ∀ n, twiceSignedArea (subVerts n 0) (subVerts n 1) (subVerts n 2) ≠ 0
  /-- All subtriangle vertices lie in $D$. -/
  subVerts_mem_domain : ∀ n j, subVerts n j ∈ base.domain
  /-- Data values $z_{nj}$ at the vertices of $D_n$. -/
  zSub : ι → Fin 3 → ℝ
  /-- Consistency of data values at shared vertices across subtriangles. -/
  zSub_consistent : ∀ n m j k, subVerts n j = subVerts m k → zSub n j = zSub m k
  /-- Consistency with the outer triangle vertex data. -/
  zSub_base_consistent : ∀ n j k, subVerts n j = base.vertex k → zSub n j = zBase k
  /-- Vertical scaling factors $\alpha_{n7}$. -/
  alpha7 : ι → ℝ
  /-- Strict contractivity in the vertical coordinate: $|\alpha_{n7}| < 1$. -/
  abs_alpha7_lt_one : ∀ n, |alpha7 n| < 1
  /-- The subtriangles cover $D$: $D = \bigcup_{n} D_n$. -/
  cover_domain : base.domain = ⋃ n, convexHull ℝ (Set.range (subVerts n))

instance TriangulationIFSData.instFintypeIdx (D : TriangulationIFSData) : Fintype D.ι :=
  D.fintype

instance TriangulationIFSData.instNonemptyIdx (D : TriangulationIFSData) : Nonempty D.ι :=
  D.nonempty

namespace TriangulationIFSData

/-- Closed subtriangle $D_n = \mathrm{convexHull}\ \mathbb{R}\ \{p_{n0}, p_{n1}, p_{n2}\}$. -/
@[expose] def subDomain (D : TriangulationIFSData) (n : D.ι) : Set Point2 :=
  convexHull ℝ (Set.range (D.subVerts n))

theorem subDomain_def (D : TriangulationIFSData) (n : D.ι) :
    D.subDomain n = convexHull ℝ (Set.range (D.subVerts n)) := rfl

theorem subDomain_subset_domain (D : TriangulationIFSData) (n : D.ι) :
    D.subDomain n ⊆ D.base.domain := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨j, rfl⟩
  exact D.subVerts_mem_domain n j

/-- The determinant denominator $\Delta_0 = (x_1 - x_2)(y_1 - y_3) - (x_1 - x_3)(y_1 - y_2) \neq 0$
of the outer triangle $D$. -/
@[expose] def baseDet (D : TriangulationIFSData) : ℝ :=
  twiceSignedArea D.base.v₁ D.base.v₂ D.base.v₃

theorem baseDet_def (D : TriangulationIFSData) :
    D.baseDet = twiceSignedArea D.base.v₁ D.base.v₂ D.base.v₃ := rfl

theorem baseDet_ne_zero (D : TriangulationIFSData) : D.baseDet ≠ 0 :=
  D.base.area_ne_zero

/-- Explicit Cramer's-rule coefficient $\alpha_{n1}$ (Equation (5)). -/
noncomputable def alpha1 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)) * (yCoord D.base.v₁ - yCoord D.base.v₃) -
    (xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)) * (yCoord D.base.v₁ - yCoord D.base.v₂)) /
    D.baseDet

theorem alpha1_def (D : TriangulationIFSData) (n : D.ι) :
    D.alpha1 n =
      ((xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)) * (yCoord D.base.v₁ - yCoord D.base.v₃) -
        (xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)) *
          (yCoord D.base.v₁ - yCoord D.base.v₂)) / D.baseDet :=
  (by unfold alpha1; rfl : D.alpha1 n = _)

/-- Explicit Cramer's-rule coefficient $\alpha_{n2}$ (Equation (5)). -/
noncomputable def alpha2 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)) * (xCoord D.base.v₁ - xCoord D.base.v₂) -
    (xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)) * (xCoord D.base.v₁ - xCoord D.base.v₃)) /
    D.baseDet

theorem alpha2_def (D : TriangulationIFSData) (n : D.ι) :
    D.alpha2 n =
      ((xCoord (D.subVerts n 0) - xCoord (D.subVerts n 2)) * (xCoord D.base.v₁ - xCoord D.base.v₂) -
        (xCoord (D.subVerts n 0) - xCoord (D.subVerts n 1)) *
          (xCoord D.base.v₁ - xCoord D.base.v₃)) / D.baseDet :=
  (by unfold alpha2; rfl : D.alpha2 n = _)

/-- Explicit Cramer's-rule coefficient $\alpha_{n3}$ (Equation (5)). -/
noncomputable def alpha3 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)) * (yCoord D.base.v₁ - yCoord D.base.v₃) -
    (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)) * (yCoord D.base.v₁ - yCoord D.base.v₂)) /
    D.baseDet

theorem alpha3_def (D : TriangulationIFSData) (n : D.ι) :
    D.alpha3 n =
      ((yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)) * (yCoord D.base.v₁ - yCoord D.base.v₃) -
        (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)) *
          (yCoord D.base.v₁ - yCoord D.base.v₂)) / D.baseDet :=
  (by unfold alpha3; rfl : D.alpha3 n = _)

/-- Explicit Cramer's-rule coefficient $\alpha_{n4}$ (Equation (5)). -/
noncomputable def alpha4 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)) * (xCoord D.base.v₁ - xCoord D.base.v₂) -
    (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)) * (xCoord D.base.v₁ - xCoord D.base.v₃)) /
    D.baseDet

theorem alpha4_def (D : TriangulationIFSData) (n : D.ι) :
    D.alpha4 n =
      ((yCoord (D.subVerts n 0) - yCoord (D.subVerts n 2)) * (xCoord D.base.v₁ - xCoord D.base.v₂) -
        (yCoord (D.subVerts n 0) - yCoord (D.subVerts n 1)) *
          (xCoord D.base.v₁ - xCoord D.base.v₃)) / D.baseDet :=
  (by unfold alpha4; rfl : D.alpha4 n = _)

/-- Explicit Cramer's-rule coefficient $\alpha_{n5}$ (Equation (5)). -/
noncomputable def alpha5 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((D.zSub n 0 - D.alpha7 n * D.zBase 0) * (yCoord D.base.v₂ - yCoord D.base.v₃) +
    (D.zSub n 1 - D.alpha7 n * D.zBase 1) * (yCoord D.base.v₃ - yCoord D.base.v₁) +
    (D.zSub n 2 - D.alpha7 n * D.zBase 2) * (yCoord D.base.v₁ - yCoord D.base.v₂)) /
    D.baseDet

theorem alpha5_def (D : TriangulationIFSData) (n : D.ι) :
    D.alpha5 n =
      ((D.zSub n 0 - D.alpha7 n * D.zBase 0) * (yCoord D.base.v₂ - yCoord D.base.v₃) +
        (D.zSub n 1 - D.alpha7 n * D.zBase 1) * (yCoord D.base.v₃ - yCoord D.base.v₁) +
        (D.zSub n 2 - D.alpha7 n * D.zBase 2) * (yCoord D.base.v₁ - yCoord D.base.v₂)) /
        D.baseDet :=
  (by unfold alpha5; rfl : D.alpha5 n = _)

/-- Explicit Cramer's-rule coefficient $\alpha_{n6}$ (Equation (5)). -/
noncomputable def alpha6 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  (-((D.zSub n 0 - D.alpha7 n * D.zBase 0) * (xCoord D.base.v₂ - xCoord D.base.v₃) +
    (D.zSub n 1 - D.alpha7 n * D.zBase 1) * (xCoord D.base.v₃ - xCoord D.base.v₁) +
    (D.zSub n 2 - D.alpha7 n * D.zBase 2) * (xCoord D.base.v₁ - xCoord D.base.v₂))) /
    D.baseDet

theorem alpha6_def (D : TriangulationIFSData) (n : D.ι) :
    D.alpha6 n =
      (-((D.zSub n 0 - D.alpha7 n * D.zBase 0) * (xCoord D.base.v₂ - xCoord D.base.v₃) +
        (D.zSub n 1 - D.alpha7 n * D.zBase 1) * (xCoord D.base.v₃ - xCoord D.base.v₁) +
        (D.zSub n 2 - D.alpha7 n * D.zBase 2) * (xCoord D.base.v₁ - xCoord D.base.v₂))) /
        D.baseDet :=
  (by unfold alpha6; rfl : D.alpha6 n = _)

/-- Explicit Cramer's-rule translation coefficient $\beta_{n1}$ (Equation (5)). -/
noncomputable def beta1 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((xCoord (D.subVerts n 0) * xCoord D.base.v₂ - xCoord D.base.v₁ * xCoord (D.subVerts n 1)) *
      yCoord D.base.v₃ +
    (xCoord (D.subVerts n 2) * xCoord D.base.v₁ - xCoord D.base.v₃ * xCoord (D.subVerts n 0)) *
      yCoord D.base.v₂ +
    (xCoord (D.subVerts n 1) * xCoord D.base.v₃ - xCoord D.base.v₂ * xCoord (D.subVerts n 2)) *
      yCoord D.base.v₁) / D.baseDet

theorem beta1_def (D : TriangulationIFSData) (n : D.ι) :
    D.beta1 n =
      ((xCoord (D.subVerts n 0) * xCoord D.base.v₂ - xCoord D.base.v₁ * xCoord (D.subVerts n 1)) *
          yCoord D.base.v₃ +
        (xCoord (D.subVerts n 2) * xCoord D.base.v₁ - xCoord D.base.v₃ * xCoord (D.subVerts n 0)) *
          yCoord D.base.v₂ +
        (xCoord (D.subVerts n 1) * xCoord D.base.v₃ - xCoord D.base.v₂ * xCoord (D.subVerts n 2)) *
          yCoord D.base.v₁) / D.baseDet :=
  (by unfold beta1; rfl : D.beta1 n = _)

/-- Explicit Cramer's-rule translation coefficient $\beta_{n2}$ (Equation (5)). -/
noncomputable def beta2 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((xCoord D.base.v₂ * yCoord D.base.v₃ - xCoord D.base.v₃ * yCoord D.base.v₂) *
      yCoord (D.subVerts n 0) +
    (xCoord D.base.v₃ * yCoord D.base.v₁ - xCoord D.base.v₁ * yCoord D.base.v₃) *
      yCoord (D.subVerts n 1) +
    (xCoord D.base.v₁ * yCoord D.base.v₂ - xCoord D.base.v₂ * yCoord D.base.v₁) *
      yCoord (D.subVerts n 2)) / D.baseDet

theorem beta2_def (D : TriangulationIFSData) (n : D.ι) :
    D.beta2 n =
      ((xCoord D.base.v₂ * yCoord D.base.v₃ - xCoord D.base.v₃ * yCoord D.base.v₂) *
          yCoord (D.subVerts n 0) +
        (xCoord D.base.v₃ * yCoord D.base.v₁ - xCoord D.base.v₁ * yCoord D.base.v₃) *
          yCoord (D.subVerts n 1) +
        (xCoord D.base.v₁ * yCoord D.base.v₂ - xCoord D.base.v₂ * yCoord D.base.v₁) *
          yCoord (D.subVerts n 2)) / D.baseDet :=
  (by unfold beta2; rfl : D.beta2 n = _)

/-- Explicit Cramer's-rule vertical offset $\beta_{n3}$ (Equation (5)). -/
noncomputable def beta3 (D : TriangulationIFSData) (n : D.ι) : ℝ :=
  ((D.zSub n 0 - D.alpha7 n * D.zBase 0) *
      (xCoord D.base.v₂ * yCoord D.base.v₃ - xCoord D.base.v₃ * yCoord D.base.v₂) +
    (D.zSub n 1 - D.alpha7 n * D.zBase 1) *
      (xCoord D.base.v₃ * yCoord D.base.v₁ - xCoord D.base.v₁ * yCoord D.base.v₃) +
    (D.zSub n 2 - D.alpha7 n * D.zBase 2) *
      (xCoord D.base.v₁ * yCoord D.base.v₂ - xCoord D.base.v₂ * yCoord D.base.v₁)) /
    D.baseDet

theorem beta3_def (D : TriangulationIFSData) (n : D.ι) :
    D.beta3 n =
      ((D.zSub n 0 - D.alpha7 n * D.zBase 0) *
          (xCoord D.base.v₂ * yCoord D.base.v₃ - xCoord D.base.v₃ * yCoord D.base.v₂) +
        (D.zSub n 1 - D.alpha7 n * D.zBase 1) *
          (xCoord D.base.v₃ * yCoord D.base.v₁ - xCoord D.base.v₁ * yCoord D.base.v₃) +
        (D.zSub n 2 - D.alpha7 n * D.zBase 2) *
          (xCoord D.base.v₁ * yCoord D.base.v₂ - xCoord D.base.v₂ * yCoord D.base.v₁)) /
        D.baseDet :=
  (by unfold beta3; rfl : D.beta3 n = _)

/-- The $2 \times 2$ linear matrix of $L_n$. -/
noncomputable def baseLinearMatrix (D : TriangulationIFSData) (n : D.ι) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![D.alpha1 n, D.alpha2 n; D.alpha3 n, D.alpha4 n]

theorem baseLinearMatrix_def (D : TriangulationIFSData) (n : D.ι) :
    D.baseLinearMatrix n = !![D.alpha1 n, D.alpha2 n; D.alpha3 n, D.alpha4 n] := by
  unfold baseLinearMatrix; rfl

/-- The affine contraction $L_n : \mathbb{R}^2 \toᵃ[\mathbb{R}] \mathbb{R}^2$ mapping $D$ to
$D_n$ (Equation (2)). -/
noncomputable def baseAffineMap (D : TriangulationIFSData) (n : D.ι) : Point2 →ᵃ[ℝ] Point2 where
  toFun p := mkPoint2
    (D.alpha1 n * xCoord p + D.alpha2 n * yCoord p + D.beta1 n)
    (D.alpha3 n * xCoord p + D.alpha4 n * yCoord p + D.beta2 n)
  linear :=
    { toFun := fun p => mkPoint2
        (D.alpha1 n * xCoord p + D.alpha2 n * yCoord p)
        (D.alpha3 n * xCoord p + D.alpha4 n * yCoord p)
      map_add' := fun p q => by
        apply point2_ext
        · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
        · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
      map_smul' := fun r p => by
        apply point2_ext
        · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
        · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring }
  map_vadd' := fun p v => by
    apply point2_ext
    · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
    · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring

@[simp]
theorem xCoord_baseAffineMap (D : TriangulationIFSData) (n : D.ι) (p : Point2) :
    xCoord (D.baseAffineMap n p) =
      D.alpha1 n * xCoord p + D.alpha2 n * yCoord p + D.beta1 n := by
  simp [baseAffineMap]

@[simp]
theorem yCoord_baseAffineMap (D : TriangulationIFSData) (n : D.ι) (p : Point2) :
    yCoord (D.baseAffineMap n p) =
      D.alpha3 n * xCoord p + D.alpha4 n * yCoord p + D.beta2 n := by
  simp [baseAffineMap]

/-- Endpoint condition (1): $L_n(x_j, y_j) = (x_{nj}, y_{nj})$ for $j = 0, 1, 2$. -/
theorem baseAffineMap_apply_vertex (D : TriangulationIFSData) (n : D.ι) (j : Fin 3) :
    D.baseAffineMap n (D.base.vertex j) = D.subVerts n j := by
  have hdet : D.baseDet ≠ 0 := D.baseDet_ne_zero
  fin_cases j <;> apply point2_ext <;>
    simp only [Triangle2.vertex_def, xCoord_baseAffineMap, yCoord_baseAffineMap,
      alpha1, alpha2, alpha3, alpha4, beta1, beta2] <;>
    (field_simp [hdet]; dsimp [baseDet, twiceSignedArea_def]; ring)

/-- Determinant identity $\det(L_n) = \frac{\Delta_n}{\Delta_0}$. -/
theorem det_baseLinearMatrix (D : TriangulationIFSData) (n : D.ι) :
    (D.baseLinearMatrix n).det =
      twiceSignedArea (D.subVerts n 0) (D.subVerts n 1) (D.subVerts n 2) / D.baseDet := by
  have hdet : D.baseDet ≠ 0 := D.baseDet_ne_zero
  simp only [baseLinearMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, alpha1, alpha2, alpha3, alpha4]
  field_simp [hdet]
  dsimp [baseDet, twiceSignedArea_def]
  ring

theorem det_baseLinearMatrix_ne_zero (D : TriangulationIFSData) (n : D.ι) :
    (D.baseLinearMatrix n).det ≠ 0 := by
  rw [D.det_baseLinearMatrix]
  exact div_ne_zero (D.subVerts_nondeg n) D.baseDet_ne_zero

/-- Explicit inverse affine map $L_n^{-1} : \mathbb{R}^2 \toᵃ[\mathbb{R}] \mathbb{R}^2$. -/
noncomputable def baseAffineInv (D : TriangulationIFSData) (n : D.ι) : Point2 →ᵃ[ℝ] Point2 :=
  let detL := (D.baseLinearMatrix n).det
  { toFun := fun q => mkPoint2
      ((D.alpha4 n * (xCoord q - D.beta1 n) - D.alpha2 n * (yCoord q - D.beta2 n)) / detL)
      ((-D.alpha3 n * (xCoord q - D.beta1 n) + D.alpha1 n * (yCoord q - D.beta2 n)) / detL)
    linear :=
      { toFun := fun q => mkPoint2
          ((D.alpha4 n * xCoord q - D.alpha2 n * yCoord q) / detL)
          ((-D.alpha3 n * xCoord q + D.alpha1 n * yCoord q) / detL)
        map_add' := fun p q => by
          apply point2_ext
          · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
          · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
        map_smul' := fun r p => by
          apply point2_ext
          · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
          · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring }
    map_vadd' := fun p v => by
      apply point2_ext
      · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring
      · simp [xCoord_def, yCoord_def, mkPoint2_def]; ring }

@[simp]
theorem baseAffineInv_apply_baseAffineMap (D : TriangulationIFSData) (n : D.ι) (p : Point2) :
    D.baseAffineInv n (D.baseAffineMap n p) = p := by
  have hd : (D.baseLinearMatrix n).det ≠ 0 := D.det_baseLinearMatrix_ne_zero n
  have hdet_eq : (D.baseLinearMatrix n).det =
      D.alpha1 n * D.alpha4 n - D.alpha2 n * D.alpha3 n := by
    simp [baseLinearMatrix, Matrix.det_fin_two]
  apply point2_ext
  · simp only [baseAffineInv, AffineMap.coe_mk, xCoord_mkPoint2,
      xCoord_baseAffineMap, yCoord_baseAffineMap]
    field_simp [hd]; rw [hdet_eq]; ring
  · simp only [baseAffineInv, AffineMap.coe_mk, yCoord_mkPoint2,
      xCoord_baseAffineMap, yCoord_baseAffineMap]
    field_simp [hd]; rw [hdet_eq]; ring

@[simp]
theorem baseAffineMap_apply_baseAffineInv (D : TriangulationIFSData) (n : D.ι) (q : Point2) :
    D.baseAffineMap n (D.baseAffineInv n q) = q := by
  have hd : (D.baseLinearMatrix n).det ≠ 0 := D.det_baseLinearMatrix_ne_zero n
  have hdet_eq : (D.baseLinearMatrix n).det =
      D.alpha1 n * D.alpha4 n - D.alpha2 n * D.alpha3 n := by
    simp [baseLinearMatrix, Matrix.det_fin_two]
  apply point2_ext
  · simp only [baseAffineInv, AffineMap.coe_mk, xCoord_mkPoint2, yCoord_mkPoint2,
      xCoord_baseAffineMap]
    field_simp [hd]; rw [hdet_eq]; ring
  · simp only [baseAffineInv, AffineMap.coe_mk, xCoord_mkPoint2, yCoord_mkPoint2,
      yCoord_baseAffineMap]
    field_simp [hd]; rw [hdet_eq]; ring

@[simp]
theorem baseAffineInv_apply_vertex (D : TriangulationIFSData) (n : D.ι) (j : Fin 3) :
    D.baseAffineInv n (D.subVerts n j) = D.base.vertex j := by
  rw [← D.baseAffineMap_apply_vertex n j, D.baseAffineInv_apply_baseAffineMap]

private theorem affineMap_linear_comp (g f : Point2 →ᵃ[ℝ] Point2) (p : Point2) :
    g.linear (f.linear p) = g (f p) - g (f 0) := by
  have h := g.map_vadd (f 0) (f.linear p)
  rw [← f.map_vadd 0 p, vadd_eq_add, add_zero] at h
  exact eq_sub_of_add_eq h.symm

/-- Bundled affine equivalence $L_n : \mathbb{R}^2 \simeqᵃ[\mathbb{R}] \mathbb{R}^2$. -/
noncomputable def baseAffineEquiv (D : TriangulationIFSData) (n : D.ι) : Point2 ≃ᵃ[ℝ] Point2 where
  toEquiv :=
    { toFun := D.baseAffineMap n
      invFun := D.baseAffineInv n
      left_inv := D.baseAffineInv_apply_baseAffineMap n
      right_inv := D.baseAffineMap_apply_baseAffineInv n }
  linear :=
    { toLinearMap := (D.baseAffineMap n).linear
      invFun := (D.baseAffineInv n).linear
      left_inv := fun p => by
        change (D.baseAffineInv n).linear ((D.baseAffineMap n).linear p) = p
        rw [affineMap_linear_comp, D.baseAffineInv_apply_baseAffineMap,
          D.baseAffineInv_apply_baseAffineMap, sub_zero]
      right_inv := fun q => by
        change (D.baseAffineMap n).linear ((D.baseAffineInv n).linear q) = q
        rw [affineMap_linear_comp, D.baseAffineMap_apply_baseAffineInv,
          D.baseAffineMap_apply_baseAffineInv, sub_zero] }
  map_vadd' p v := (D.baseAffineMap n).map_vadd p v

/-- The planar affine part $Q_n(x, y) = \alpha_{n5} x + \alpha_{n6} y + \beta_{n3}$
(Section 2.2, following Equation (4)). -/
noncomputable def planarPart (D : TriangulationIFSData) (n : D.ι) : Point2 →ᵃ[ℝ] ℝ where
  toFun p := D.alpha5 n * xCoord p + D.alpha6 n * yCoord p + D.beta3 n
  linear :=
    { toFun := fun p => D.alpha5 n * xCoord p + D.alpha6 n * yCoord p
      map_add' := fun p q => by simp [xCoord_def, yCoord_def]; ring
      map_smul' := fun r p => by simp [xCoord_def, yCoord_def]; ring }
  map_vadd' := fun p v => by simp [xCoord_def, yCoord_def]; ring

theorem planarPart_def (D : TriangulationIFSData) (n : D.ι) :
    D.planarPart n =
      { toFun := fun p => D.alpha5 n * xCoord p + D.alpha6 n * yCoord p + D.beta3 n
        linear :=
          { toFun := fun p => D.alpha5 n * xCoord p + D.alpha6 n * yCoord p
            map_add' := fun p q => by simp [xCoord, yCoord]; ring
            map_smul' := fun r p => by simp [xCoord, yCoord]; ring }
        map_vadd' := fun p v => by simp [xCoord, yCoord]; ring } := by
  unfold planarPart; rfl

@[simp]
theorem planarPart_apply (D : TriangulationIFSData) (n : D.ι) (p : Point2) :
    D.planarPart n p = D.alpha5 n * xCoord p + D.alpha6 n * yCoord p + D.beta3 n :=
  (by unfold planarPart; rfl : D.planarPart n p = _)

/-- The vertical map $F_n(x, y, z) = Q_n(x, y) + \alpha_{n7} z$ (Equation (4)). -/
noncomputable def verticalMap (D : TriangulationIFSData) (n : D.ι) (q : Point2 × ℝ) : ℝ :=
  D.planarPart n q.1 + D.alpha7 n * q.2

theorem verticalMap_def (D : TriangulationIFSData) (n : D.ι) (q : Point2 × ℝ) :
    D.verticalMap n q = D.planarPart n q.1 + D.alpha7 n * q.2 :=
  (by unfold verticalMap; rfl : D.verticalMap n q = _)

/-- Endpoint condition (3): $F_n(x_j, y_j, z_j) = z_{nj}$ for $j = 0, 1, 2$. -/
theorem verticalMap_apply_vertex (D : TriangulationIFSData) (n : D.ι) (j : Fin 3) :
    D.verticalMap n (D.base.vertex j, D.zBase j) = D.zSub n j := by
  have hdet : D.baseDet ≠ 0 := D.baseDet_ne_zero
  fin_cases j <;>
    simp only [Triangle2.vertex_def, verticalMap, planarPart_apply, alpha5, alpha6, beta3] <;>
    (field_simp [hdet]; dsimp [baseDet, twiceSignedArea_def]; ring)

/-- The 3D iterated function system map $w_n(x, y, z) = (L_n(x, y), F_n(x, y, z))$
(Section 2.2, Equation (5)). -/
noncomputable def ifsMap (D : TriangulationIFSData) (n : D.ι) (q : Point2 × ℝ) : Point2 × ℝ :=
  (D.baseAffineMap n q.1, D.verticalMap n q)

theorem ifsMap_def (D : TriangulationIFSData) (n : D.ι) (q : Point2 × ℝ) :
    D.ifsMap n q = (D.baseAffineMap n q.1, D.verticalMap n q) :=
  (by unfold ifsMap; rfl : D.ifsMap n q = _)

/-- The $3 \times 3$ linear matrix of $w_n$ in Equation (5) (`main.tex`, lines 155–167). -/
noncomputable def ifsMatrix (D : TriangulationIFSData) (n : D.ι) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![D.alpha1 n, D.alpha2 n, 0;
    D.alpha3 n, D.alpha4 n, 0;
    D.alpha5 n, D.alpha6 n, D.alpha7 n]

theorem ifsMatrix_def (D : TriangulationIFSData) (n : D.ι) :
    D.ifsMatrix n =
      !![D.alpha1 n, D.alpha2 n, 0;
        D.alpha3 n, D.alpha4 n, 0;
        D.alpha5 n, D.alpha6 n, D.alpha7 n] :=
  (by unfold ifsMatrix; rfl : D.ifsMatrix n = _)

/-- The $3$-vector translation shift of $w_n$ in Equation (5) (`main.tex`, lines 155–167). -/
noncomputable def ifsShift (D : TriangulationIFSData) (n : D.ι) : Fin 3 → ℝ :=
  ![D.beta1 n, D.beta2 n, D.beta3 n]

theorem ifsShift_def (D : TriangulationIFSData) (n : D.ι) :
    D.ifsShift n = ![D.beta1 n, D.beta2 n, D.beta3 n] :=
  (by unfold ifsShift; rfl : D.ifsShift n = _)

/-- Matrix-vector form of $w_n(x, y, z)$ from Equation (5):
$W_n(x, y, z) = A_n [x, y, z]^T + [\beta_{n1}, \beta_{n2}, \beta_{n3}]^T$. -/
theorem ifsMap_eq_matrix_vec (D : TriangulationIFSData) (n : D.ι) (p : Point2) (z : ℝ) :
    let w := D.ifsMap n (p, z)
    ![xCoord w.1, yCoord w.1, w.2] =
      (D.ifsMatrix n).mulVec ![xCoord p, yCoord p, z] + D.ifsShift n := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
    ifsMap_def, ifsMatrix_def, ifsShift_def]
  fin_cases i
  · simp only [Fin.zero_eta, xCoord_baseAffineMap, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · simp only [Fin.mk_one, yCoord_baseAffineMap, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  · simp only [Fin.reduceFinMk, verticalMap_def, planarPart_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring

end TriangulationIFSData

/-- Planar $\mathbb{R}^2$ equipped with the $\ell_1$ norm (`PiLp 1`). -/
abbrev Point2L1 := PiLp 1 (fun _ : Fin 2 => ℝ)

/-- Canonical homeomorphism between Euclidean $\mathbb{R}^2$ (`Point2`) and $\ell_1$-normed
$\mathbb{R}^2$ (`Point2L1`). -/
noncomputable def point2HomeomorphL1 : Point2 ≃ₜ Point2L1 where
  toFun p := WithLp.toLp 1 p.ofLp
  invFun q := WithLp.toLp 2 q.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (PiLp.continuous_toLp 1 (fun _ : Fin 2 => ℝ)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (PiLp.continuous_ofLp 1 (fun _ : Fin 2 => ℝ))

theorem point2HomeomorphL1_def :
    point2HomeomorphL1 =
      { toFun := fun p => WithLp.toLp 1 p.ofLp
        invFun := fun q => WithLp.toLp 2 q.ofLp
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (PiLp.continuous_toLp 1 (fun _ : Fin 2 => ℝ)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
        continuous_invFun :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
            (PiLp.continuous_ofLp 1 (fun _ : Fin 2 => ℝ)) } := by
  unfold point2HomeomorphL1; rfl

@[simp]
theorem point2HomeomorphL1_apply_zero (p : Point2) :
    point2HomeomorphL1 p 0 = xCoord p := by
  unfold point2HomeomorphL1; rw [xCoord_def]; rfl

@[simp]
theorem point2HomeomorphL1_apply_one (p : Point2) :
    point2HomeomorphL1 p 1 = yCoord p := by
  unfold point2HomeomorphL1; rw [yCoord_def]; rfl

@[simp]
theorem xCoord_point2HomeomorphL1_symm (q : Point2L1) :
    xCoord (point2HomeomorphL1.symm q) = q 0 := by
  unfold point2HomeomorphL1; rw [xCoord_def]; rfl

@[simp]
theorem yCoord_point2HomeomorphL1_symm (q : Point2L1) :
    yCoord (point2HomeomorphL1.symm q) = q 1 := by
  unfold point2HomeomorphL1; rw [yCoord_def]; rfl

theorem dist_point2HomeomorphL1 (p q : Point2) :
    dist (point2HomeomorphL1 p) (point2HomeomorphL1 q) =
      |xCoord p - xCoord q| + |yCoord p - yCoord q| := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
  simp only [point2HomeomorphL1_apply_zero, point2HomeomorphL1_apply_one, Real.dist_eq]

/-- Canonical $\theta$-weighted skew-product carrier $\mathbb{R}^2 \times_\theta \mathbb{R}$
equipped with the weighted $\ell_1$ metric
$\sigma((x, y, z), (x', y', z')) = |x - x'| + |y - y'| + \theta |z - z'|$. -/
abbrev WeightedR3 (θ : ℝ) := Dynamics.WeightedSkewProd Point2L1 ℝ θ

/-- Construct a point of `WeightedR3 θ` from planar coordinates `p : Point2` and height `z : ℝ`. -/
noncomputable def WeightedR3.ofCoords {θ : ℝ} (p : Point2) (z : ℝ) : WeightedR3 θ :=
  Dynamics.WeightedSkewProd.ofProd (point2HomeomorphL1 p, z)

theorem WeightedR3.ofCoords_def {θ : ℝ} (p : Point2) (z : ℝ) :
    (WeightedR3.ofCoords p z : WeightedR3 θ) =
      Dynamics.WeightedSkewProd.ofProd (point2HomeomorphL1 p, z) := by
  unfold WeightedR3.ofCoords; rfl

/-- Extract the planar `Point2` coordinate of a point in `WeightedR3 θ`. -/
noncomputable def WeightedR3.point {θ : ℝ} (q : WeightedR3 θ) : Point2 :=
  point2HomeomorphL1.symm q.toProd.1

theorem WeightedR3.point_def {θ : ℝ} (q : WeightedR3 θ) :
    q.point = point2HomeomorphL1.symm q.toProd.1 := by
  unfold WeightedR3.point; rfl

/-- Extract the vertical `ℝ` coordinate of a point in `WeightedR3 θ`. -/
def WeightedR3.height {θ : ℝ} (q : WeightedR3 θ) : ℝ :=
  q.toProd.2

theorem WeightedR3.height_def {θ : ℝ} (q : WeightedR3 θ) :
    q.height = q.toProd.2 := by
  unfold WeightedR3.height; rfl

@[simp]
theorem WeightedR3.point_ofCoords {θ : ℝ} (p : Point2) (z : ℝ) :
    (WeightedR3.ofCoords p z : WeightedR3 θ).point = p :=
  point2HomeomorphL1.symm_apply_apply p

@[simp]
theorem WeightedR3.height_ofCoords {θ : ℝ} (p : Point2) (z : ℝ) :
    (WeightedR3.ofCoords p z : WeightedR3 θ).height = z := by
  rw [WeightedR3.height_def, WeightedR3.ofCoords_def, Dynamics.WeightedSkewProd.toProd_ofProd]

@[simp]
theorem WeightedR3.ofCoords_point_height {θ : ℝ} (q : WeightedR3 θ) :
    WeightedR3.ofCoords q.point q.height = q := by
  apply Dynamics.WeightedSkewProd.ext
  exact Prod.ext (point2HomeomorphL1.apply_symm_apply q.toProd.1) rfl

theorem WeightedR3.ext {θ : ℝ} {p q : WeightedR3 θ}
    (hp : p.point = q.point) (hz : p.height = q.height) : p = q := by
  apply Dynamics.WeightedSkewProd.ext
  exact Prod.ext (point2HomeomorphL1.symm.injective hp) hz

/-- Canonical homeomorphism between `WeightedR3 θ` and `Point2 × ℝ`. -/
noncomputable def weightedR3HomeomorphProd (θ : ℝ) [Fact (0 < θ)] :
    WeightedR3 θ ≃ₜ Point2 × ℝ :=
  (Dynamics.WeightedSkewProd.homeomorphProd Point2L1 ℝ θ).trans
    (point2HomeomorphL1.symm.prodCongr (Homeomorph.refl ℝ))

theorem weightedR3HomeomorphProd_def (θ : ℝ) [Fact (0 < θ)] :
    weightedR3HomeomorphProd θ =
      (Dynamics.WeightedSkewProd.homeomorphProd Point2L1 ℝ θ).trans
        (point2HomeomorphL1.symm.prodCongr (Homeomorph.refl ℝ)) := by
  unfold weightedR3HomeomorphProd; rfl

@[simp]
theorem weightedR3HomeomorphProd_apply (θ : ℝ) [Fact (0 < θ)] (q : WeightedR3 θ) :
    weightedR3HomeomorphProd θ q = (q.point, q.height) := by
  rw [weightedR3HomeomorphProd_def, Homeomorph.trans_apply, Homeomorph.coe_prodCongr,
    Prod.map_apply, Homeomorph.refl_apply, Dynamics.WeightedSkewProd.homeomorphProd_apply,
    WeightedR3.point_def, WeightedR3.height_def]
  rfl

@[simp]
theorem weightedR3HomeomorphProd_symm_apply (θ : ℝ) [Fact (0 < θ)] (x : Point2 × ℝ) :
    (weightedR3HomeomorphProd θ).symm x = WeightedR3.ofCoords x.1 x.2 := by
  rw [weightedR3HomeomorphProd_def, Homeomorph.symm_trans_apply,
    Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Homeomorph.symm_symm,
    Homeomorph.refl_symm, Prod.map_apply, Homeomorph.refl_apply,
    Dynamics.WeightedSkewProd.homeomorphProd_symm_apply, WeightedR3.ofCoords_def]
  rfl

theorem WeightedR3.dist_eq {θ : ℝ} [Fact (0 < θ)] (p q : WeightedR3 θ) :
    dist p q =
      |xCoord p.point - xCoord q.point| + |yCoord p.point - yCoord q.point| +
        θ * |p.height - q.height| := by
  rw [Dynamics.WeightedSkewProd.dist_eq, Dynamics.weightedSkewDist_apply]
  have hp1 : p.toProd.1 = point2HomeomorphL1 p.point :=
    (point2HomeomorphL1.apply_symm_apply p.toProd.1).symm
  have hq1 : q.toProd.1 = point2HomeomorphL1 q.point :=
    (point2HomeomorphL1.apply_symm_apply q.toProd.1).symm
  rw [hp1, hq1, dist_point2HomeomorphL1, Real.dist_eq]
  rfl

/-- Canonical coordinate identification of `WeightedR3 θ` with Euclidean $\mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`). -/
noncomputable def weightedR3ToEuclidean3 {θ : ℝ} (p : WeightedR3 θ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[xCoord p.point, yCoord p.point, p.height]

theorem weightedR3ToEuclidean3_def {θ : ℝ} (p : WeightedR3 θ) :
    weightedR3ToEuclidean3 p = !₂[xCoord p.point, yCoord p.point, p.height] := by
  unfold weightedR3ToEuclidean3; rfl

/-- Direct bi-Lipschitz equivalence between `WeightedR3 θ` (equipped with the weighted $\ell_1$
metric $\sigma$) and canonical Euclidean $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`). -/
theorem weightedR3_euclidean3_equiv (θ : ℝ) [Fact (0 < θ)] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p q : WeightedR3 θ,
        c₁ * dist (weightedR3ToEuclidean3 p) (weightedR3ToEuclidean3 q) ≤ dist p q ∧
        dist p q ≤ c₂ * dist (weightedR3ToEuclidean3 p) (weightedR3ToEuclidean3 q) := by
  have hθ : 0 < θ := Fact.out
  refine ⟨min 1 θ, 2 + θ, lt_min zero_lt_one hθ, by linarith, ?_⟩
  intro p q
  let u := weightedR3ToEuclidean3 p
  let v := weightedR3ToEuclidean3 q
  let dx := xCoord p.point - xCoord q.point
  let dy := yCoord p.point - yCoord q.point
  let dz := p.height - q.height
  have hx_le : |dx| ≤ dist u v := by
    rw [dist_eq_norm]
    simpa [u, v, weightedR3ToEuclidean3, dx] using (PiLp.norm_apply_le (p := 2) (u - v) 0)
  have hy_le : |dy| ≤ dist u v := by
    rw [dist_eq_norm]
    simpa [u, v, weightedR3ToEuclidean3, dy] using (PiLp.norm_apply_le (p := 2) (u - v) 1)
  have hz_le : |dz| ≤ dist u v := by
    rw [dist_eq_norm]
    simpa [u, v, weightedR3ToEuclidean3, dz] using (PiLp.norm_apply_le (p := 2) (u - v) 2)
  have huv_le : dist u v ≤ |dx| + |dy| + |dz| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change dx ^ 2 + dy ^ 2 + dz ^ 2 ≤ (|dx| + |dy| + |dz|) ^ 2
    nlinarith [abs_nonneg dx, abs_nonneg dy, abs_nonneg dz,
      sq_abs dx, sq_abs dy, sq_abs dz]
  constructor
  · calc min 1 θ * dist u v
        ≤ min 1 θ * (|dx| + |dy| + |dz|) :=
          mul_le_mul_of_nonneg_left huv_le (le_min zero_le_one hθ.le)
      _ = min 1 θ * |dx| + min 1 θ * |dy| + min 1 θ * |dz| := by ring
      _ ≤ 1 * |dx| + 1 * |dy| + θ * |dz| := by
          gcongr <;> first | exact min_le_left _ _ | exact min_le_right _ _
      _ = dist p q := by rw [WeightedR3.dist_eq]; ring
  · calc dist p q
        = |dx| + |dy| + θ * |dz| := WeightedR3.dist_eq p q
      _ ≤ dist u v + dist u v + θ * dist u v := by gcongr
      _ = (2 + θ) * dist u v := by ring

/-- Bi-Lipschitz homeomorphism between `WeightedR3 θ` and `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def weightedR3HomeomorphEuclidean3 (θ : ℝ) [Fact (0 < θ)] :
    WeightedR3 θ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := weightedR3ToEuclidean3
  invFun v := WeightedR3.ofCoords (mkPoint2 (v 0) (v 1)) (v 2)
  left_inv p := by
    apply WeightedR3.ext
    · exact point2_ext rfl rfl
    · rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    obtain ⟨c₁, _, hc₁, _, hlip⟩ := weightedR3_euclidean3_equiv θ
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₁⁻¹) fun p q => ?_).continuous
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc₁.le), inv_mul_eq_div, le_div_iff₀' hc₁]
    exact (hlip p q).1
  continuous_invFun := by
    obtain ⟨_, c₂, _, hc₂, hlip⟩ := weightedR3_euclidean3_equiv θ
    let inv : EuclideanSpace ℝ (Fin 3) → WeightedR3 θ :=
      fun v => WeightedR3.ofCoords (mkPoint2 (v 0) (v 1)) (v 2)
    have hright : ∀ v, weightedR3ToEuclidean3 (inv v) = v := fun v => by
      ext i
      fin_cases i <;> rfl
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c₂) fun u v => ?_).continuous
    rw [Real.coe_toNNReal _ hc₂.le]
    have h := (hlip (inv u) (inv v)).2
    rwa [hright u, hright v] at h

@[simp]
theorem weightedR3HomeomorphEuclidean3_apply (θ : ℝ) [Fact (0 < θ)] (p : WeightedR3 θ) :
    weightedR3HomeomorphEuclidean3 θ p = weightedR3ToEuclidean3 p := by
  unfold weightedR3HomeomorphEuclidean3; rfl

@[simp]
theorem weightedR3HomeomorphEuclidean3_symm_apply (θ : ℝ) [Fact (0 < θ)]
    (v : EuclideanSpace ℝ (Fin 3)) :
    (weightedR3HomeomorphEuclidean3 θ).symm v =
      WeightedR3.ofCoords (mkPoint2 (v 0) (v 1)) (v 2) := by
  unfold weightedR3HomeomorphEuclidean3; rfl

/-- Bi-Lipschitz equivalence between the weighted metric $\sigma$ on `WeightedR3 θ` and the
standard metric on `Point2 × ℝ`. -/
theorem weightedR3_dist_equiv (θ : ℝ) [Fact (0 < θ)] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ p q : WeightedR3 θ,
        c₁ * dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) ≤ dist p q ∧
        dist p q ≤ c₂ * dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) := by
  have hθ : 0 < θ := Fact.out
  refine ⟨min 1 θ, 2 + θ, lt_min zero_lt_one hθ, by linarith, ?_⟩
  intro p q
  let dx := xCoord p.point - xCoord q.point
  let dy := yCoord p.point - yCoord q.point
  let dz := p.height - q.height
  have hx_le : |dx| ≤ dist p.point q.point := by
    rw [dist_eq_norm]
    simpa [xCoord_def, dx] using (PiLp.norm_apply_le (p := 2) (p.point - q.point) 0)
  have hy_le : |dy| ≤ dist p.point q.point := by
    rw [dist_eq_norm]
    simpa [yCoord_def, dy] using (PiLp.norm_apply_le (p := 2) (p.point - q.point) 1)
  have h1_le : dist p.point q.point ≤ |dx| + |dy| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change dx ^ 2 + dy ^ 2 ≤ (|dx| + |dy|) ^ 2
    nlinarith [abs_nonneg dx, abs_nonneg dy, sq_abs dx, sq_abs dy]
  have hd1 : dist p.point q.point ≤
      dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) :=
    le_max_left _ _
  have hd2 : |dz| ≤
      dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) := by
    rw [weightedR3HomeomorphProd_apply, weightedR3HomeomorphProd_apply, Prod.dist_eq]
    rw [show |dz| = dist p.height q.height from (Real.dist_eq p.height q.height).symm]
    exact le_max_right (dist p.point q.point) (dist p.height q.height)
  constructor
  · have hmax : dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) ≤
        dist p.point q.point + |dz| := by
      rw [weightedR3HomeomorphProd_apply, weightedR3HomeomorphProd_apply, Prod.dist_eq]
      rw [show |dz| = dist p.height q.height from (Real.dist_eq p.height q.height).symm]
      exact max_le (le_add_of_nonneg_right dist_nonneg)
        (le_add_of_nonneg_left dist_nonneg)
    calc min 1 θ * dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q)
        ≤ min 1 θ * (dist p.point q.point + |dz|) :=
          mul_le_mul_of_nonneg_left hmax (le_min zero_le_one hθ.le)
      _ = min 1 θ * dist p.point q.point + min 1 θ * |dz| := mul_add _ _ _
      _ ≤ 1 * (|dx| + |dy|) + θ * |dz| := by
          gcongr <;> first | exact min_le_left _ _ | exact min_le_right _ _
      _ = dist p q := by rw [WeightedR3.dist_eq]; ring
  · calc dist p q
        = |dx| + |dy| + θ * |dz| := WeightedR3.dist_eq p q
      _ ≤ dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) +
          dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) +
          θ * dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) := by
          gcongr
          · exact hx_le.trans hd1
          · exact hy_le.trans hd1
      _ = (2 + θ) * dist (weightedR3HomeomorphProd θ p) (weightedR3HomeomorphProd θ q) := by ring

/-- Lift of `ifsMap D n` to `WeightedR3 θ`. -/
noncomputable def TriangulationIFSData.weightedIfsMap (D : TriangulationIFSData)
    (θ : ℝ) (n : D.ι) (p : WeightedR3 θ) : WeightedR3 θ :=
  WeightedR3.ofCoords (D.baseAffineMap n p.point) (D.verticalMap n (p.point, p.height))

theorem TriangulationIFSData.weightedIfsMap_def (D : TriangulationIFSData)
    (θ : ℝ) (n : D.ι) (p : WeightedR3 θ) :
    D.weightedIfsMap θ n p =
      WeightedR3.ofCoords (D.baseAffineMap n p.point) (D.verticalMap n (p.point, p.height)) :=
  (by unfold TriangulationIFSData.weightedIfsMap; rfl : D.weightedIfsMap θ n p = _)

@[simp]
theorem TriangulationIFSData.point_weightedIfsMap (D : TriangulationIFSData)
    (θ : ℝ) (n : D.ι) (p : WeightedR3 θ) :
    (D.weightedIfsMap θ n p).point = D.baseAffineMap n p.point :=
  WeightedR3.point_ofCoords (D.baseAffineMap n p.point) (D.verticalMap n (p.point, p.height))

@[simp]
theorem TriangulationIFSData.height_weightedIfsMap (D : TriangulationIFSData)
    (θ : ℝ) (n : D.ι) (p : WeightedR3 θ) :
    (D.weightedIfsMap θ n p).height = D.verticalMap n (p.point, p.height) := by
  rw [D.weightedIfsMap_def θ n p, WeightedR3.height_ofCoords]

/-- Single-step distance bound for `weightedIfsMap D θ n` in the weighted metric $\sigma$
(Proposition 2.1 proof, line 205). -/
theorem TriangulationIFSData.dist_weightedIfsMap_le (D : TriangulationIFSData)
    (θ : ℝ) [Fact (0 < θ)] (n : D.ι) (p q : WeightedR3 θ) :
    dist (D.weightedIfsMap θ n p) (D.weightedIfsMap θ n q) ≤
      (|D.alpha1 n| + |D.alpha3 n| + θ * |D.alpha5 n|) * |xCoord p.point - xCoord q.point| +
      (|D.alpha2 n| + |D.alpha4 n| + θ * |D.alpha6 n|) * |yCoord p.point - yCoord q.point| +
      θ * |D.alpha7 n| * |p.height - q.height| := by
  have hθ : 0 < θ := Fact.out
  rw [WeightedR3.dist_eq, point_weightedIfsMap, point_weightedIfsMap,
    height_weightedIfsMap, height_weightedIfsMap,
    verticalMap_def, verticalMap_def, planarPart_apply, planarPart_apply]
  let dx := xCoord p.point - xCoord q.point
  let dy := yCoord p.point - yCoord q.point
  let dz := p.height - q.height
  have hx : |xCoord (D.baseAffineMap n p.point) - xCoord (D.baseAffineMap n q.point)| ≤
      |D.alpha1 n| * |dx| + |D.alpha2 n| * |dy| := by
    simp only [xCoord_baseAffineMap]
    rw [show (D.alpha1 n * xCoord p.point + D.alpha2 n * yCoord p.point + D.beta1 n) -
        (D.alpha1 n * xCoord q.point + D.alpha2 n * yCoord q.point + D.beta1 n) =
        D.alpha1 n * dx + D.alpha2 n * dy by ring]
    simpa [abs_mul] using abs_add_le (D.alpha1 n * dx) (D.alpha2 n * dy)
  have hy : |yCoord (D.baseAffineMap n p.point) - yCoord (D.baseAffineMap n q.point)| ≤
      |D.alpha3 n| * |dx| + |D.alpha4 n| * |dy| := by
    simp only [yCoord_baseAffineMap]
    rw [show (D.alpha3 n * xCoord p.point + D.alpha4 n * yCoord p.point + D.beta2 n) -
        (D.alpha3 n * xCoord q.point + D.alpha4 n * yCoord q.point + D.beta2 n) =
        D.alpha3 n * dx + D.alpha4 n * dy by ring]
    simpa [abs_mul] using abs_add_le (D.alpha3 n * dx) (D.alpha4 n * dy)
  have hz : |D.alpha5 n * xCoord p.point + D.alpha6 n * yCoord p.point + D.beta3 n +
        D.alpha7 n * p.height -
        (D.alpha5 n * xCoord q.point + D.alpha6 n * yCoord q.point + D.beta3 n +
          D.alpha7 n * q.height)| ≤
      |D.alpha5 n| * |dx| + |D.alpha6 n| * |dy| + |D.alpha7 n| * |dz| := by
    rw [show D.alpha5 n * xCoord p.point + D.alpha6 n * yCoord p.point + D.beta3 n +
        D.alpha7 n * p.height -
        (D.alpha5 n * xCoord q.point + D.alpha6 n * yCoord q.point + D.beta3 n +
          D.alpha7 n * q.height) =
        (D.alpha5 n * dx + D.alpha6 n * dy) + D.alpha7 n * dz by ring]
    have h12 : |D.alpha5 n * dx + D.alpha6 n * dy| ≤
        |D.alpha5 n| * |dx| + |D.alpha6 n| * |dy| := by
      simpa [abs_mul] using abs_add_le (D.alpha5 n * dx) (D.alpha6 n * dy)
    have h3 : |D.alpha7 n * dz| = |D.alpha7 n| * |dz| := abs_mul _ _
    linarith [abs_add_le (D.alpha5 n * dx + D.alpha6 n * dy) (D.alpha7 n * dz)]
  have hθz := mul_le_mul_of_nonneg_left hz hθ.le
  linarith

/-- Proposition 2.1: If the base affine maps $L_n$ are $\ell_1$-contractive
($\max_n \max(|\alpha_{n1}| + |\alpha_{n3}|, |\alpha_{n2}| + |\alpha_{n4}|) < 1$) and
$|\alpha_{n7}| < 1$, then there exists $\theta > 0$ such that the weighted metric $\sigma$ on
`WeightedR3 θ` is bi-Lipschitz equivalent to Euclidean $\mathbb{R}^3$, every $w_n$ is a
contraction with respect to $\sigma$ (`Dynamics.IsHyperbolicIFSWith`), and there exists a unique
nonempty compact attractor $G \subseteq \mathbb{R}^3$ satisfying
$G = \bigcup_{n=1}^N w_n(G)$. -/
theorem exists_hyperbolic_metric_and_attractor (D : TriangulationIFSData)
    (hbase : ∀ n, max (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|) < 1) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (c : NNReal),
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p q : WeightedR3 θ,
        c₁ * dist (weightedR3ToEuclidean3 p) (weightedR3ToEuclidean3 q) ≤ dist p q ∧
        dist p q ≤ c₂ * dist (weightedR3ToEuclidean3 p) (weightedR3ToEuclidean3 q)) ∧
      Dynamics.IsHyperbolicIFSWith c (D.weightedIfsMap θ) ∧
      ∃! G : TopologicalSpace.NonemptyCompacts (WeightedR3 θ),
        (G : Set (WeightedR3 θ)) =
          ⋃ n, D.weightedIfsMap θ n '' (G : Set (WeightedR3 θ)) := by
  classical
  let fL : D.ι → ℝ := fun n => max (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|)
  let cL : ℝ := Finset.univ.sup' Finset.univ_nonempty fL
  have hcL_lt : cL < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ => hbase n
  let mid : ℝ := (1 + cL) / 2
  have hmid_gt : cL < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < 1 := by dsimp [mid]; linarith
  let fQ : D.ι → ℝ := fun n => max (|D.alpha5 n|) (|D.alpha6 n|)
  let KQ : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fQ
  have hKQ_pos : 0 < KQ := by
    obtain ⟨n₀⟩ := D.nonempty
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fQ :=
      le_trans (le_max_of_le_left (abs_nonneg _)) (Finset.le_sup' fQ (Finset.mem_univ n₀))
    dsimp [KQ]; linarith
  let θ : ℝ := (mid - cL) / KQ
  have hθ : 0 < θ := div_pos (sub_pos.mpr hmid_gt) hKQ_pos
  have : Fact (0 < θ) := ⟨hθ⟩
  let cA : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n => |D.alpha7 n|
  have hcA_lt : cA < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun n _ => D.abs_alpha7_lt_one n
  have hcA_nonneg : 0 ≤ cA := by
    obtain ⟨n₀⟩ := D.nonempty
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun n => |D.alpha7 n|) (Finset.mem_univ n₀))
  let c : NNReal := ⟨max mid cA, le_max_of_le_right hcA_nonneg⟩
  have hc_lt : (c : ℝ) < 1 := max_lt hmid_lt hcA_lt
  have hdist : ∀ n, ∀ p q : WeightedR3 θ,
      dist (D.weightedIfsMap θ n p) (D.weightedIfsMap θ n q) ≤
        (c : ℝ) * dist p q := by
    intro n p q
    have hnL : fL n ≤ cL := Finset.le_sup' fL (Finset.mem_univ n)
    have hnQ : fQ n ≤ KQ := by
      have hle : fQ n ≤ Finset.univ.sup' Finset.univ_nonempty fQ :=
        Finset.le_sup' fQ (Finset.mem_univ n)
      dsimp [KQ]; linarith
    have hnA : |D.alpha7 n| ≤ cA := Finset.le_sup' (fun m => |D.alpha7 m|) (Finset.mem_univ n)
    have hθKQ : θ * KQ = mid - cL := div_mul_cancel₀ _ hKQ_pos.ne'
    have h13 : |D.alpha1 n| + |D.alpha3 n| + θ * |D.alpha5 n| ≤ mid := by
      have h5 : θ * |D.alpha5 n| ≤ θ * KQ :=
        mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hnQ) hθ.le
      linarith [le_max_left (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|)]
    have h24 : |D.alpha2 n| + |D.alpha4 n| + θ * |D.alpha6 n| ≤ mid := by
      have h6 : θ * |D.alpha6 n| ≤ θ * KQ :=
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hnQ) hθ.le
      linarith [le_max_right (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|)]
    have hstep := D.dist_weightedIfsMap_le θ n p q
    have hmid_le_c : mid ≤ (c : ℝ) := le_max_left mid cA
    have hcA_le_c : cA ≤ (c : ℝ) := le_max_right mid cA
    calc dist (D.weightedIfsMap θ n p) (D.weightedIfsMap θ n q)
        ≤ (|D.alpha1 n| + |D.alpha3 n| + θ * |D.alpha5 n|) * |xCoord p.point - xCoord q.point| +
          (|D.alpha2 n| + |D.alpha4 n| + θ * |D.alpha6 n|) * |yCoord p.point - yCoord q.point| +
          θ * |D.alpha7 n| * |p.height - q.height| := hstep
      _ ≤ mid * |xCoord p.point - xCoord q.point| +
          mid * |yCoord p.point - yCoord q.point| +
          θ * cA * |p.height - q.height| := by gcongr
      _ ≤ (c : ℝ) * |xCoord p.point - xCoord q.point| +
          (c : ℝ) * |yCoord p.point - yCoord q.point| +
          (c : ℝ) * (θ * |p.height - q.height|) := by
          have : θ * cA * |p.height - q.height| ≤ (c : ℝ) * (θ * |p.height - q.height|) := by
            have := mul_le_mul_of_nonneg_left hcA_le_c
              (mul_nonneg hθ.le (abs_nonneg (p.height - q.height)))
            linarith
          gcongr
      _ = (c : ℝ) * dist p q := by rw [WeightedR3.dist_eq]; ring
  have hc_ifs : Dynamics.IsHyperbolicIFSWith c (D.weightedIfsMap θ) :=
    Dynamics.isHyperbolicIFSWith_of_dist_le c.2 hc_lt hdist
  have hw : Dynamics.IsHyperbolicIFS (D.weightedIfsMap θ) := hc_ifs.isHyperbolicIFS
  refine ⟨θ, ⟨hθ⟩, c, weightedR3_euclidean3_equiv θ, hc_ifs,
    hw.attractor, (Dynamics.iUnion_image_attractor hw).symm, ?_⟩
  intro G' hG'
  exact Dynamics.eq_attractor_of_iUnion_image_eq hw hG'.symm

/-- Unique nonempty compact attractor $G_{\mathrm{eucl}} \subseteq \mathbb{R}^3$ for the
Euclidean $\mathbb{R}^3$ conjugate IFS
$x \mapsto \Phi_\theta(w_n(\theta, \Phi_\theta^{-1}(x)))$, lifted from the hyperbolic IFS on
`WeightedR3 θ` via `Dynamics.map_homeomorph_attractor_eq`. -/
theorem exists_euclidean3_attractor (D : TriangulationIFSData)
    (hbase : ∀ n, max (|D.alpha1 n| + |D.alpha3 n|) (|D.alpha2 n| + |D.alpha4 n|) < 1) :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)),
      ∃! G_eucl : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 3)),
        (G_eucl : Set (EuclideanSpace ℝ (Fin 3))) =
          ⋃ n, (fun x => weightedR3HomeomorphEuclidean3 θ
            (D.weightedIfsMap θ n ((weightedR3HomeomorphEuclidean3 θ).symm x))) ''
            (G_eucl : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨θ, hθ, _, _, hc_ifs, _⟩ := exists_hyperbolic_metric_and_attractor D hbase
  let hw : Dynamics.IsHyperbolicIFS (D.weightedIfsMap θ) := hc_ifs.isHyperbolicIFS
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ WeightedR3 θ := (weightedR3HomeomorphEuclidean3 θ).symm
  let g : D.ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun n x => weightedR3HomeomorphEuclidean3 θ
      (D.weightedIfsMap θ n ((weightedR3HomeomorphEuclidean3 θ).symm x))
  let G_eucl : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin 3)) :=
    hw.attractor.map (weightedR3HomeomorphEuclidean3 θ)
      (weightedR3HomeomorphEuclidean3 θ).continuous
  have hw_conj : ∀ n u, D.weightedIfsMap θ n u = e (g n (e.symm u)) := fun n u => by
    simp only [e, g, Homeomorph.symm_symm, Homeomorph.symm_apply_apply]
  refine ⟨θ, hθ, G_eucl, ?_, ?_⟩
  · have hstep : ∀ n, g n '' (G_eucl : Set (EuclideanSpace ℝ (Fin 3))) =
        (weightedR3HomeomorphEuclidean3 θ) ''
          (D.weightedIfsMap θ n '' (hw.attractor : Set (WeightedR3 θ))) := fun n => by
      simp only [G_eucl, TopologicalSpace.NonemptyCompacts.coe_map, Set.image_image, g,
        Homeomorph.symm_apply_apply]
    change (G_eucl : Set (EuclideanSpace ℝ (Fin 3))) =
      ⋃ n, g n '' (G_eucl : Set (EuclideanSpace ℝ (Fin 3)))
    rw [Set.iUnion_congr hstep, ← Set.image_iUnion, Dynamics.iUnion_image_attractor hw,
      TopologicalSpace.NonemptyCompacts.coe_map]
  · intro K hK
    have hmap := Dynamics.map_homeomorph_attractor_eq e hK.symm hw_conj hw
    apply TopologicalSpace.NonemptyCompacts.ext
    have himg := congrArg (fun B : TopologicalSpace.NonemptyCompacts (WeightedR3 θ) =>
      (weightedR3HomeomorphEuclidean3 θ) '' (B : Set (WeightedR3 θ))) hmap
    simpa only [e, G_eucl, TopologicalSpace.NonemptyCompacts.coe_map, Set.image_image,
      Homeomorph.apply_symm_apply, Set.image_id'] using himg

/-- Any fixed point of a branch map $w_n$ of a hyperbolic IFS belongs to its compact attractor
$G$. -/
theorem TriangulationIFSData.mem_attractor_of_fixedPt (D : TriangulationIFSData)
    {θ : ℝ} [Fact (0 < θ)]
    (hw : Dynamics.IsHyperbolicIFS (D.weightedIfsMap θ))
    {G : TopologicalSpace.NonemptyCompacts (WeightedR3 θ)}
    (hG : (G : Set (WeightedR3 θ)) =
      ⋃ m, D.weightedIfsMap θ m '' (G : Set (WeightedR3 θ)))
    (n : D.ι) {x : WeightedR3 θ} (hx : D.weightedIfsMap θ n x = x) :
    x ∈ G := by
  obtain ⟨r, hr⟩ := hw
  have hcont : ContractingWith r (D.weightedIfsMap θ n) := hr.contractingWith n
  obtain ⟨y₀, hy₀⟩ := G.nonempty
  have hiter : ∀ k : ℕ, ((D.weightedIfsMap θ n)^[k] y₀) ∈ (G : Set (WeightedR3 θ)) := by
    intro k
    induction k with
    | zero => exact hy₀
    | succ k ih =>
      rw [Function.iterate_succ_apply', hG]
      exact Set.subset_iUnion (fun m => D.weightedIfsMap θ m '' (G : Set _)) n
        ⟨_, ih, rfl⟩
  have hfix : hcont.fixedPoint = x := (hcont.fixedPoint_unique hx).symm
  have htend :
      Filter.Tendsto (fun k : ℕ => (D.weightedIfsMap θ n)^[k] y₀)
        Filter.atTop (nhds x) := by
    rw [← hfix]
    exact hcont.tendsto_iterate_fixedPoint y₀
  exact G.isCompact.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hiter)

end

end Papers.arxiv_2210_06435

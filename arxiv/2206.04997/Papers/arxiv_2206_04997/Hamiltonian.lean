module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. D. Anderson, "Dynamics of a Rotated
   Orthogonal Gravitational Wedge Billiard", arXiv:2206.04997 (v1),
   https://arxiv.org/abs/2206.04997, DOI: https://doi.org/10.1142/S0218127423501365. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04997.Frames
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hamiltonian Formulation, Symplectic Integrability, and Free Flight

Dimensionless Hamiltonian mechanics, symplectic decoupling in the wall-aligned frame
$\mathcal{B}_W(\theta)$, 1D approximation limits near the wedge walls, complete Liouville
integrability on phase space `Plane × Plane`, free-flight parabolic trajectories, and
configuration-space bounds for the rotated orthogonal gravitational wedge billiard. The
piecewise-parabolic 1D and 2D bouncing flows (`BouncingFlow`) are formalized in
`Papers.arxiv_2206_04997.BouncingFlow`.

## Main declarations

- `Papers.arxiv_2206_04997.billiardH`, `Papers.arxiv_2206_04997.xTildeCoord`,
  `Papers.arxiv_2206_04997.yTildeCoord`, `Papers.arxiv_2206_04997.uTildeCoord`,
  `Papers.arxiv_2206_04997.wTildeCoord`, `Papers.arxiv_2206_04997.Hx`,
  `Papers.arxiv_2206_04997.Hy`, `Papers.arxiv_2206_04997.billiardH_eq_Hx_add_Hy`,
  `Papers.arxiv_2206_04997.tendsto_Hy_nhds_zero`,
  `Papers.arxiv_2206_04997.tendsto_Hx_nhds_zero`: dimensionless gravitational billiard
  Hamiltonian, its exact decoupling into two 1D Hamiltonians in $\mathcal{B}_W(\theta)$, and
  1D approximation limit theorems near $\partial\mathcal{Q}_A$ and $\partial\mathcal{Q}_B$.
- `Papers.arxiv_2206_04997.hasFDerivAt_billiardH`, `Papers.arxiv_2206_04997.hasFDerivAt_Hx`,
  `Papers.arxiv_2206_04997.hasFDerivAt_Hy`,
  `Papers.arxiv_2206_04997.hamiltonianVectorField_billiardH`,
  `Papers.arxiv_2206_04997.hamiltonianVectorField_Hx`,
  `Papers.arxiv_2206_04997.hamiltonianVectorField_Hy`,
  `Papers.arxiv_2206_04997.billiardIntegrals`,
  `Papers.arxiv_2206_04997.poissonBracket_Hx_Hy`,
  `Papers.arxiv_2206_04997.isIntegrableSystem_billiardIntegrals`: Hamilton's equations,
  vanishing Poisson bracket `{Hx θ, Hy θ} = 0`, and Liouville complete integrability on
  `Plane × Plane`.
- `Papers.arxiv_2206_04997.freeFlight`, `Papers.arxiv_2206_04997.hasDerivAt_freeFlight`,
  `Papers.arxiv_2206_04997.xTildeCoord_bounds_of_mem_allowedRegion`,
  `Papers.arxiv_2206_04997.yTildeCoord_bounds_of_mem_allowedRegion`: exact free-flight
  parabolic solutions, conservation of `billiardH`, `Hx`, and `Hy`, and global
  configuration-space trajectory bounds.
- `BouncingFlow` (`bouncePos1D`, `bounceVel1D`, `bounceTrajW`) is in
  `Papers.arxiv_2206_04997.BouncingFlow`.

## Source correspondence

Corresponds to `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997`),
Sections 2.2 and 2.3:

- Section 2.2: `billiardH`, `billiardH_eq_kinetic_sub_inner_gravityC`, `freeFlight`,
  `hasDerivAt_freeFlight`.
- Section 2.3: `xTildeCoord`, `yTildeCoord`, `uTildeCoord`, `wTildeCoord`, `Hx`, `Hy`,
  `billiardH_eq_Hx_add_Hy`, `tendsto_Hy_nhds_zero`, `tendsto_Hx_nhds_zero`,
  `billiardIntegrals`, `poissonBracket_Hx_Hy`, `isIntegrableSystem_billiardIntegrals`,
  `xTildeCoord_freeFlight`, `uTildeCoord_freeFlight`, `yTildeCoord_freeFlight`,
  `wTildeCoord_freeFlight`, `xTildeCoord_bounds_of_mem_allowedRegion`,
  `yTildeCoord_bounds_of_mem_allowedRegion` (with `BouncingFlow` in
  `Papers.arxiv_2206_04997.BouncingFlow`).

## Source discrepancy notes

- Section 2.3 writes `\tilde{u}(t) = \tilde{u}_0 - t\cos(\varphi)` in the second equation for
  motion near `\partial\mathcal{Q}_A`, using the dynamic polar angle `\varphi` instead of the
  fixed wedge rotation angle `\theta`. The exact `Hx` Hamilton equation has `-cos θ`;
  `uTildeCoord_freeFlight` proves `\tilde{u}(t) = \tilde{u}_0 - t \cos θ`.
-/

@[expose] public section

open scoped Real InnerProductSpace ContDiff Manifold

namespace Papers.arxiv_2206_04997

section DimensionlessHamiltonian

/-- The dimensionless gravitational billiard Hamiltonian `H(q, p) = ‖p‖² / 2 + q_y` on
`Plane × Plane`. -/
noncomputable def billiardH (z : Plane × Plane) : ℝ :=
  ‖z.2‖ ^ 2 / 2 + z.1 1

/-- Definitional unfolding of `billiardH`. -/
lemma billiardH_def (z : Plane × Plane) : billiardH z = ‖z.2‖ ^ 2 / 2 + z.1 1 := rfl

/-- Coordinate expression `H(x, y, u, w) = (u² + w²) / 2 + y`. -/
@[simp, grind =]
lemma billiardH_apply (z : Plane × Plane) :
    billiardH z = (z.2 0 ^ 2 + z.2 1 ^ 2) / 2 + z.1 1 := by
  rw [billiardH_def, ← mkPlane_eta z.2, norm_sq_mkPlane]
  simp

/-- Coordinate evaluation of `billiardH` on `mkPlane` pairs. -/
lemma billiardH_mkPlane (x y u w : ℝ) :
    billiardH (mkPlane x y, mkPlane u w) = (u ^ 2 + w ^ 2) / 2 + y := by
  simp

/-- Potential term written via the dimensionless downward gravity vector `gravityC`. -/
lemma billiardH_eq_kinetic_sub_inner_gravityC (z : Plane × Plane) :
    billiardH z = ‖z.2‖ ^ 2 / 2 - ⟪gravityC, z.1⟫_ℝ := by
  rw [billiardH_def, gravityC_eq_neg_ey, inner_neg_left, inner_ey_left, sub_neg_eq_add]

/-- Nonnegativity of `billiardH` whenever `q_y ≥ 0`. -/
lemma billiardH_nonneg_of_nonneg_y {z : Plane × Plane} (hy : 0 ≤ z.1 1) :
    0 ≤ billiardH z := by
  rw [billiardH_def]
  positivity

/-- The wall-aligned position coordinate $\tilde{x} = \langle \bm{q}, \bm{\tilde{e}}_r \rangle$ in
the $\mathcal{B}_W(\theta)$ frame. -/
noncomputable def xTildeCoord (θ : ℝ) (q : Plane) : ℝ := ⟪q, erW θ⟫_ℝ

/-- The wall-aligned position coordinate $\tilde{y} = \langle \bm{q}, \bm{\tilde{e}}_\theta
\rangle$ in the $\mathcal{B}_W(\theta)$ frame. -/
noncomputable def yTildeCoord (θ : ℝ) (q : Plane) : ℝ := ⟪q, eθW θ⟫_ℝ

/-- The wall-aligned momentum coordinate $\tilde{u} = \langle \bm{p}, \bm{\tilde{e}}_r \rangle$ in
the $\mathcal{B}_W(\theta)$ frame. -/
noncomputable def uTildeCoord (θ : ℝ) (p : Plane) : ℝ := ⟪p, erW θ⟫_ℝ

/-- The wall-aligned momentum coordinate $\tilde{w} = \langle \bm{p}, \bm{\tilde{e}}_\theta
\rangle$ in the $\mathcal{B}_W(\theta)$ frame. -/
noncomputable def wTildeCoord (θ : ℝ) (p : Plane) : ℝ := ⟪p, eθW θ⟫_ℝ

/-- Definitional unfolding of `xTildeCoord`. -/
lemma xTildeCoord_def (θ : ℝ) (q : Plane) : xTildeCoord θ q = ⟪q, erW θ⟫_ℝ := rfl

/-- Definitional unfolding of `yTildeCoord`. -/
lemma yTildeCoord_def (θ : ℝ) (q : Plane) : yTildeCoord θ q = ⟪q, eθW θ⟫_ℝ := rfl

/-- Definitional unfolding of `uTildeCoord`. -/
lemma uTildeCoord_def (θ : ℝ) (p : Plane) : uTildeCoord θ p = ⟪p, erW θ⟫_ℝ := rfl

/-- Definitional unfolding of `wTildeCoord`. -/
lemma wTildeCoord_def (θ : ℝ) (p : Plane) : wTildeCoord θ p = ⟪p, eθW θ⟫_ℝ := rfl

/-- Explicit Cartesian coordinate formula for `xTildeCoord`. -/
@[simp, grind =]
lemma xTildeCoord_apply (θ : ℝ) (q : Plane) :
    xTildeCoord θ q = q 0 * Real.sin θ + q 1 * Real.cos θ := by
  rw [xTildeCoord_def, inner_plane, erW_zero, erW_one]

/-- Explicit Cartesian coordinate formula for `yTildeCoord`. -/
@[simp, grind =]
lemma yTildeCoord_apply (θ : ℝ) (q : Plane) :
    yTildeCoord θ q = -q 0 * Real.cos θ + q 1 * Real.sin θ := by
  rw [yTildeCoord_def, inner_plane, eθW_zero, eθW_one]
  ring

/-- Explicit Cartesian coordinate formula for `uTildeCoord`. -/
@[simp, grind =]
lemma uTildeCoord_apply (θ : ℝ) (p : Plane) :
    uTildeCoord θ p = p 0 * Real.sin θ + p 1 * Real.cos θ := by
  rw [uTildeCoord_def, inner_plane, erW_zero, erW_one]

/-- Explicit Cartesian coordinate formula for `wTildeCoord`. -/
@[simp, grind =]
lemma wTildeCoord_apply (θ : ℝ) (p : Plane) :
    wTildeCoord θ p = -p 0 * Real.cos θ + p 1 * Real.sin θ := by
  rw [wTildeCoord_def, inner_plane, eθW_zero, eθW_one]
  ring

/-- Equality between `xTildeCoord` and the first $\mathcal{B}_W(\theta)$ coordinate. -/
lemma xTildeCoord_eq_basisW_repr_zero (θ : ℝ) (q : Plane) :
    xTildeCoord θ q = (basisW θ).repr q 0 := by
  rw [xTildeCoord_apply, basisW_repr_zero]

/-- Equality between `yTildeCoord` and the second $\mathcal{B}_W(\theta)$ coordinate. -/
lemma yTildeCoord_eq_basisW_repr_one (θ : ℝ) (q : Plane) :
    yTildeCoord θ q = (basisW θ).repr q 1 := by
  rw [yTildeCoord_apply, basisW_repr_one]

/-- Equality between `uTildeCoord` and the first $\mathcal{B}_W(\theta)$ coordinate. -/
lemma uTildeCoord_eq_basisW_repr_zero (θ : ℝ) (p : Plane) :
    uTildeCoord θ p = (basisW θ).repr p 0 := by
  rw [uTildeCoord_apply, basisW_repr_zero]

/-- Equality between `wTildeCoord` and the second $\mathcal{B}_W(\theta)$ coordinate. -/
lemma wTildeCoord_eq_basisW_repr_one (θ : ℝ) (p : Plane) :
    wTildeCoord θ p = (basisW θ).repr p 1 := by
  rw [wTildeCoord_apply, basisW_repr_one]

/-- Reconstruction of `q : Plane` from its $\mathcal{B}_W(\theta)$ position coordinates. -/
lemma plane_eq_xTilde_yTilde (θ : ℝ) (q : Plane) :
    q = xTildeCoord θ q • erW θ + yTildeCoord θ q • eθW θ :=
  plane_eq_inner_erW_eθW θ q

/-- Reconstruction of `p : Plane` from its $\mathcal{B}_W(\theta)$ momentum coordinates. -/
lemma plane_eq_uTilde_wTilde (θ : ℝ) (p : Plane) :
    p = uTildeCoord θ p • erW θ + wTildeCoord θ p • eθW θ :=
  plane_eq_inner_erW_eθW θ p

/-- Evaluation of `xTildeCoord` on a linear combination of `erW θ` and `eθW θ`. -/
lemma xTildeCoord_smul_erW_add_smul_eθW (θ a b : ℝ) :
    xTildeCoord θ (a • erW θ + b • eθW θ) = a := by
  rw [xTildeCoord_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_erW_self, inner_eθW_erW]
  ring

/-- Evaluation of `yTildeCoord` on a linear combination of `erW θ` and `eθW θ`. -/
lemma yTildeCoord_smul_erW_add_smul_eθW (θ a b : ℝ) :
    yTildeCoord θ (a • erW θ + b • eθW θ) = b := by
  rw [yTildeCoord_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_erW_eθW, inner_eθW_self]
  ring

/-- Evaluation of `uTildeCoord` on a linear combination of `erW θ` and `eθW θ`. -/
lemma uTildeCoord_smul_erW_add_smul_eθW (θ a b : ℝ) :
    uTildeCoord θ (a • erW θ + b • eθW θ) = a :=
  xTildeCoord_smul_erW_add_smul_eθW θ a b

/-- Evaluation of `wTildeCoord` on a linear combination of `erW θ` and `eθW θ`. -/
lemma wTildeCoord_smul_erW_add_smul_eθW (θ a b : ℝ) :
    wTildeCoord θ (a • erW θ + b • eθW θ) = b :=
  yTildeCoord_smul_erW_add_smul_eθW θ a b

/-- Squared Euclidean norm expressed in $\mathcal{B}_W(\theta)$ coordinates. -/
lemma norm_sq_plane_eq_xTilde_sq_add_yTilde_sq (θ : ℝ) (q : Plane) :
    ‖q‖ ^ 2 = xTildeCoord θ q ^ 2 + yTildeCoord θ q ^ 2 := by
  rw [← (basisW θ).repr.norm_map q, ← mkPlane_eta ((basisW θ).repr q), norm_sq_mkPlane,
    ← xTildeCoord_eq_basisW_repr_zero, ← yTildeCoord_eq_basisW_repr_one]

/-- Squared Euclidean norm of momentum expressed in $\mathcal{B}_W(\theta)$ coordinates. -/
lemma norm_sq_plane_eq_uTilde_sq_add_wTilde_sq (θ : ℝ) (p : Plane) :
    ‖p‖ ^ 2 = uTildeCoord θ p ^ 2 + wTildeCoord θ p ^ 2 :=
  norm_sq_plane_eq_xTilde_sq_add_yTilde_sq θ p

/-- Membership in `allowedRegion θ` expressed in `xTildeCoord` and `yTildeCoord`. -/
lemma mem_allowedRegion_iff_xTilde_yTilde {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (q : Plane) : q ∈ allowedRegion θ ↔ 0 ≤ xTildeCoord θ q ∧ 0 ≤ yTildeCoord θ q :=
  mem_allowedRegion_iff_wedgeCoords hθ q

/-- Membership in `wallA θ` expressed in `xTildeCoord` and `yTildeCoord`. -/
lemma mem_wallA_iff_xTilde_yTilde {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wallA θ ↔ 0 ≤ xTildeCoord θ q ∧ yTildeCoord θ q = 0 :=
  mem_wallA_iff_wedgeCoords hθ q

/-- Membership in `wallB θ` expressed in `xTildeCoord` and `yTildeCoord`. -/
lemma mem_wallB_iff_xTilde_yTilde {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wallB θ ↔ xTildeCoord θ q = 0 ∧ 0 ≤ yTildeCoord θ q :=
  mem_wallB_iff_wedgeCoords hθ q

/-- Membership in `wedge θ` expressed in `xTildeCoord` and `yTildeCoord`. -/
lemma mem_wedge_iff_xTilde_yTilde {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (q : Plane) :
    q ∈ wedge θ ↔
      0 ≤ xTildeCoord θ q ∧ 0 ≤ yTildeCoord θ q ∧
        (xTildeCoord θ q = 0 ∨ yTildeCoord θ q = 0) :=
  mem_wedge_iff_wedgeCoords hθ q

/-- The decoupled 1D Hamiltonian along $\bm{\tilde{e}}_r$, given by
$\tilde{H}_{\tilde{x}}(\bm{q}, \bm{p}) = \tilde{u}^2 / 2 + \tilde{x}\cos\theta$. -/
noncomputable def Hx (θ : ℝ) (z : Plane × Plane) : ℝ :=
  uTildeCoord θ z.2 ^ 2 / 2 + xTildeCoord θ z.1 * Real.cos θ

/-- The decoupled 1D Hamiltonian along $\bm{\tilde{e}}_\theta$, given by
$\tilde{H}_{\tilde{y}}(\bm{q}, \bm{p}) = \tilde{w}^2 / 2 + \tilde{y}\sin\theta$. -/
noncomputable def Hy (θ : ℝ) (z : Plane × Plane) : ℝ :=
  wTildeCoord θ z.2 ^ 2 / 2 + yTildeCoord θ z.1 * Real.sin θ

/-- Definitional unfolding of `Hx`. -/
lemma Hx_def (θ : ℝ) (z : Plane × Plane) :
    Hx θ z = uTildeCoord θ z.2 ^ 2 / 2 + xTildeCoord θ z.1 * Real.cos θ := rfl

/-- Definitional unfolding of `Hy`. -/
lemma Hy_def (θ : ℝ) (z : Plane × Plane) :
    Hy θ z = wTildeCoord θ z.2 ^ 2 / 2 + yTildeCoord θ z.1 * Real.sin θ := rfl

/-- Exact symplectic decoupling of the billiard Hamiltonian in $\mathcal{B}_W(\theta)$:
$H = \tilde{H}_{\tilde{x}} + \tilde{H}_{\tilde{y}}$. -/
lemma billiardH_eq_Hx_add_Hy (θ : ℝ) (z : Plane × Plane) :
    billiardH z = Hx θ z + Hy θ z := by
  rw [billiardH_def, Hx_def, Hy_def, norm_sq_plane_eq_uTilde_sq_add_wTilde_sq θ z.2]
  have hy : z.1 1 = xTildeCoord θ z.1 * Real.cos θ + yTildeCoord θ z.1 * Real.sin θ :=
    plane_coord_one_eq_wedgeCoords θ z.1
  rw [hy]
  ring

/-- Nonnegativity of `Hx θ z` when `z.1 ∈ allowedRegion θ` and `θ ∈ (0, π / 2)`. -/
lemma Hx_nonneg_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) : 0 ≤ Hx θ z := by
  rw [Hx_def]
  have hqx := ((mem_allowedRegion_iff_xTilde_yTilde hθ z.1).1 hz).1
  have hc := (cos_pos_of_mem_Ioo_pi_div_two hθ).le
  positivity

/-- Nonnegativity of `Hy θ z` when `z.1 ∈ allowedRegion θ` and `θ ∈ (0, π / 2)`. -/
lemma Hy_nonneg_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) : 0 ≤ Hy θ z := by
  rw [Hy_def]
  have hqy := ((mem_allowedRegion_iff_xTilde_yTilde hθ z.1).1 hz).2
  have hs := (sin_pos_of_mem_Ioo_pi_div_two hθ).le
  positivity

/-- `Hx θ z ≤ billiardH z` when `z.1 ∈ allowedRegion θ` and `θ ∈ (0, π / 2)`. -/
lemma Hx_le_billiardH_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) : Hx θ z ≤ billiardH z := by
  rw [billiardH_eq_Hx_add_Hy θ z]
  exact le_add_of_nonneg_right (Hy_nonneg_of_mem_allowedRegion hθ hz)

/-- `Hy θ z ≤ billiardH z` when `z.1 ∈ allowedRegion θ` and `θ ∈ (0, π / 2)`. -/
lemma Hy_le_billiardH_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) : Hy θ z ≤ billiardH z := by
  rw [billiardH_eq_Hx_add_Hy θ z]
  exact le_add_of_nonneg_left (Hx_nonneg_of_mem_allowedRegion hθ hz)

/-- Nonnegativity of `billiardH z` when `z.1 ∈ allowedRegion θ` and `θ ∈ (0, π / 2)`. -/
lemma billiardH_nonneg_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) : 0 ≤ billiardH z :=
  (Hx_nonneg_of_mem_allowedRegion hθ hz).trans (Hx_le_billiardH_of_mem_allowedRegion hθ hz)

/-- One-dimensional approximation limit near `wallA θ`: when `|\tilde{y}|` and `|\tilde{w}|` are
sufficiently small, `Hy θ z` is arbitrarily close to `0` and `billiardH z` is arbitrarily close to
`Hx θ z`. -/
theorem tendsto_Hy_nhds_zero (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Plane × Plane,
      |yTildeCoord θ z.1| < δ → |wTildeCoord θ z.2| < δ →
        |Hy θ z| < ε ∧ |billiardH z - Hx θ z| < ε := by
  refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), fun z hy hw => ?_⟩
  have hδ1 : min 1 (ε / 2) ≤ 1 := min_le_left 1 (ε / 2)
  have hδε : min 1 (ε / 2) ≤ ε / 2 := min_le_right 1 (ε / 2)
  have hw1 : |wTildeCoord θ z.2| < 1 := lt_of_lt_of_le hw hδ1
  have hw_sq : wTildeCoord θ z.2 ^ 2 / 2 < ε / 2 := by
    have hsq : wTildeCoord θ z.2 ^ 2 ≤ |wTildeCoord θ z.2| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (wTildeCoord θ z.2)]
    linarith
  have hy_sin : |yTildeCoord θ z.1 * Real.sin θ| < ε / 2 := by
    rw [abs_mul]
    calc |yTildeCoord θ z.1| * |Real.sin θ|
        ≤ |yTildeCoord θ z.1| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = |yTildeCoord θ z.1| := mul_one _
      _ < ε / 2 := lt_of_lt_of_le hy hδε
  have hHy : |Hy θ z| < ε := by
    rw [Hy_def]
    calc |wTildeCoord θ z.2 ^ 2 / 2 + yTildeCoord θ z.1 * Real.sin θ|
        ≤ |wTildeCoord θ z.2 ^ 2 / 2| + |yTildeCoord θ z.1 * Real.sin θ| := abs_add_le _ _
      _ = wTildeCoord θ z.2 ^ 2 / 2 + |yTildeCoord θ z.1 * Real.sin θ| := by
          rw [abs_of_nonneg (by positivity)]
      _ < ε / 2 + ε / 2 := add_lt_add hw_sq hy_sin
      _ = ε := add_halves ε
  refine ⟨hHy, ?_⟩
  rwa [billiardH_eq_Hx_add_Hy θ z, add_sub_cancel_left]

/-- One-dimensional approximation limit near `wallB θ`: when `|\tilde{x}|` and `|\tilde{u}|` are
sufficiently small, `Hx θ z` is arbitrarily close to `0` and `billiardH z` is arbitrarily close to
`Hy θ z`. -/
theorem tendsto_Hx_nhds_zero (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Plane × Plane,
      |xTildeCoord θ z.1| < δ → |uTildeCoord θ z.2| < δ →
        |Hx θ z| < ε ∧ |billiardH z - Hy θ z| < ε := by
  refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), fun z hx hu => ?_⟩
  have hδ1 : min 1 (ε / 2) ≤ 1 := min_le_left 1 (ε / 2)
  have hδε : min 1 (ε / 2) ≤ ε / 2 := min_le_right 1 (ε / 2)
  have hu1 : |uTildeCoord θ z.2| < 1 := lt_of_lt_of_le hu hδ1
  have hu_sq : uTildeCoord θ z.2 ^ 2 / 2 < ε / 2 := by
    have hsq : uTildeCoord θ z.2 ^ 2 ≤ |uTildeCoord θ z.2| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (uTildeCoord θ z.2)]
    linarith
  have hx_cos : |xTildeCoord θ z.1 * Real.cos θ| < ε / 2 := by
    rw [abs_mul]
    calc |xTildeCoord θ z.1| * |Real.cos θ|
        ≤ |xTildeCoord θ z.1| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
      _ = |xTildeCoord θ z.1| := mul_one _
      _ < ε / 2 := lt_of_lt_of_le hx hδε
  have hHx : |Hx θ z| < ε := by
    rw [Hx_def]
    calc |uTildeCoord θ z.2 ^ 2 / 2 + xTildeCoord θ z.1 * Real.cos θ|
        ≤ |uTildeCoord θ z.2 ^ 2 / 2| + |xTildeCoord θ z.1 * Real.cos θ| := abs_add_le _ _
      _ = uTildeCoord θ z.2 ^ 2 / 2 + |xTildeCoord θ z.1 * Real.cos θ| := by
          rw [abs_of_nonneg (by positivity)]
      _ < ε / 2 + ε / 2 := add_lt_add hu_sq hx_cos
      _ = ε := add_halves ε
  refine ⟨hHx, ?_⟩
  rwa [billiardH_eq_Hx_add_Hy θ z, add_sub_cancel_right]

end DimensionlessHamiltonian

section SymplecticIntegrability

private lemma hasFDerivAt_half_norm_sq (p₀ : Plane) :
    HasFDerivAt (fun p : Plane => ‖p‖ ^ 2 / 2) (innerSL ℝ p₀) p₀ := by
  simp only [div_eq_mul_inv]
  have h := (hasStrictFDerivAt_norm_sq p₀).hasFDerivAt.mul_const (2⁻¹ : ℝ)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [two_smul]
  ring

private lemma hasFDerivAt_half_inner_sq (u₀ p₀ : Plane) :
    HasFDerivAt (fun p : Plane => ⟪p, u₀⟫_ℝ ^ 2 / 2)
      (innerSL ℝ (⟪p₀, u₀⟫_ℝ • u₀)) p₀ := by
  have hfun : (fun p : Plane => ⟪p, u₀⟫_ℝ) = innerSL ℝ u₀ := by
    funext p; simp [real_inner_comm]
  have hlin : HasFDerivAt (fun p : Plane => ⟪p, u₀⟫_ℝ) (innerSL ℝ u₀) p₀ :=
    hfun ▸ (innerSL ℝ u₀).hasFDerivAt
  simp only [div_eq_mul_inv]
  convert (hlin.pow 2).mul_const (2⁻¹ : ℝ) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [real_inner_comm u₀ p₀]
  ring

private lemma hasFDerivAt_1d_ham (u₀ : Plane) (c : ℝ) (z : Plane × Plane) :
    HasFDerivAt (fun w : Plane × Plane => ⟪w.2, u₀⟫_ℝ ^ 2 / 2 + ⟪w.1, u₀⟫_ℝ * c)
      ((innerSL ℝ (c • u₀)).coprod (innerSL ℝ (⟪z.2, u₀⟫_ℝ • u₀))) z := by
  have hq : HasFDerivAt (fun w : Plane × Plane => ⟪w.1, u₀⟫_ℝ * c)
      ((innerSL ℝ (c • u₀)).comp (ContinuousLinearMap.fst ℝ Plane Plane)) z := by
    have hfun : (fun w : Plane × Plane => ⟪w.1, u₀⟫_ℝ * c) =
        fun w => innerSL ℝ (c • u₀) w.1 := by
      ext w
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
      ring
    exact hfun ▸ (innerSL ℝ (c • u₀)).hasFDerivAt.comp z hasFDerivAt_fst
  have hp : HasFDerivAt (fun w : Plane × Plane => ⟪w.2, u₀⟫_ℝ ^ 2 / 2)
      ((innerSL ℝ (⟪z.2, u₀⟫_ℝ • u₀)).comp (ContinuousLinearMap.snd ℝ Plane Plane)) z :=
    (hasFDerivAt_half_inner_sq u₀ z.2).comp z hasFDerivAt_snd
  convert hp.add hq using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [add_comm]

/-- Fréchet derivative of `billiardH` on `Plane × Plane`, giving partial gradients
`∇_q H = e_y` and `∇_p H = p`. -/
theorem hasFDerivAt_billiardH (z : Plane × Plane) :
    HasFDerivAt billiardH ((innerSL ℝ ey).coprod (innerSL ℝ z.2)) z := by
  have hq : HasFDerivAt (fun w : Plane × Plane => w.1 1)
      ((innerSL ℝ ey).comp (ContinuousLinearMap.fst ℝ Plane Plane)) z := by
    have hinner : (fun w : Plane × Plane => w.1 1) = fun w => innerSL ℝ ey w.1 := by
      ext w; simp
    exact hinner ▸ (innerSL ℝ ey).hasFDerivAt.comp z hasFDerivAt_fst
  have hp : HasFDerivAt (fun w : Plane × Plane => ‖w.2‖ ^ 2 / 2)
      ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Plane Plane)) z :=
    (hasFDerivAt_half_norm_sq z.2).comp z hasFDerivAt_snd
  have hsum : billiardH = fun w : Plane × Plane => ‖w.2‖ ^ 2 / 2 + w.1 1 := funext billiardH_def
  rw [hsum]
  convert hp.add hq using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [add_comm]

/-- Fréchet derivative of `Hx θ` on `Plane × Plane`, giving partial gradients
`∇_q Hx = cos θ • erW θ` and `∇_p Hx = uTildeCoord θ z.2 • erW θ`. -/
theorem hasFDerivAt_Hx (θ : ℝ) (z : Plane × Plane) :
    HasFDerivAt (Hx θ)
      ((innerSL ℝ (Real.cos θ • erW θ)).coprod (innerSL ℝ (uTildeCoord θ z.2 • erW θ))) z :=
  hasFDerivAt_1d_ham (erW θ) (Real.cos θ) z

/-- Fréchet derivative of `Hy θ` on `Plane × Plane`, giving partial gradients
`∇_q Hy = sin θ • eθW θ` and `∇_p Hy = wTildeCoord θ z.2 • eθW θ`. -/
theorem hasFDerivAt_Hy (θ : ℝ) (z : Plane × Plane) :
    HasFDerivAt (Hy θ)
      ((innerSL ℝ (Real.sin θ • eθW θ)).coprod (innerSL ℝ (wTildeCoord θ z.2 • eθW θ))) z :=
  hasFDerivAt_1d_ham (eθW θ) (Real.sin θ) z

/-- Hamilton's equations for `billiardH`: `X_H(q, p) = (p, g)`. -/
theorem hamiltonianVectorField_billiardH (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField billiardH z =
      (z.2, gravityC) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_billiardH z),
    gravityC_eq_neg_ey]

/-- Hamilton's equations for `Hx θ`: `X_{Hx}(q, p) = (\tilde{u} \tilde{e}_r, -\cos θ \tilde{e}_r)`.
-/
theorem hamiltonianVectorField_Hx (θ : ℝ) (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField (Hx θ) z =
      (uTildeCoord θ z.2 • erW θ, -(Real.cos θ • erW θ)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_Hx θ z)

/-- Hamilton's equations for `Hy θ`:
`X_{Hy}(q, p) = (\tilde{w} \tilde{e}_\theta, -\sin θ \tilde{e}_\theta)`. -/
theorem hamiltonianVectorField_Hy (θ : ℝ) (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField (Hy θ) z =
      (wTildeCoord θ z.2 • eθW θ, -(Real.sin θ • eθW θ)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_Hy θ z)

/-- The Hamiltonian vector field of `billiardH` is the sum of those of `Hx θ` and `Hy θ`. -/
theorem hamiltonianVectorField_billiardH_eq_add (θ : ℝ) (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField billiardH z =
      (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField (Hx θ) z +
        (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField (Hy θ) z := by
  rw [hamiltonianVectorField_billiardH, hamiltonianVectorField_Hx, hamiltonianVectorField_Hy,
    Prod.mk_add_mk]
  refine Prod.ext (plane_eq_uTilde_wTilde θ z.2) ?_
  calc gravityC = xTildeCoord θ gravityC • erW θ + yTildeCoord θ gravityC • eθW θ :=
        plane_eq_xTilde_yTilde θ gravityC
    _ = -Real.cos θ • erW θ + -Real.sin θ • eθW θ := by
        rw [xTildeCoord_eq_basisW_repr_zero, yTildeCoord_eq_basisW_repr_one,
          gravityW_coords_zero, gravityW_coords_one]
    _ = -(Real.cos θ • erW θ) + -(Real.sin θ • eθW θ) := by simp [neg_smul]

/-- The pair of decoupled integrals `(Hx θ, Hy θ)` on `Plane × Plane`. -/
noncomputable def billiardIntegrals (θ : ℝ) (z : Plane × Plane) : Fin 2 → ℝ :=
  ![Hx θ z, Hy θ z]

/-- Definitional unfolding of `billiardIntegrals`. -/
lemma billiardIntegrals_def (θ : ℝ) (z : Plane × Plane) :
    billiardIntegrals θ z = ![Hx θ z, Hy θ z] := rfl

/-- First component of `billiardIntegrals θ` is `Hx θ`. -/
@[simp, grind =]
lemma billiardIntegrals_zero (θ : ℝ) (z : Plane × Plane) :
    billiardIntegrals θ z 0 = Hx θ z := rfl

/-- Second component of `billiardIntegrals θ` is `Hy θ`. -/
@[simp, grind =]
lemma billiardIntegrals_one (θ : ℝ) (z : Plane × Plane) :
    billiardIntegrals θ z 1 = Hy θ z := rfl

/-- `Hx θ` and `Hy θ` are in Poisson involution everywhere on `Plane × Plane`. -/
theorem poissonBracket_Hx_Hy (θ : ℝ) (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).poissonBracket (Hx θ) (Hy θ) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_Hx θ z) (hasFDerivAt_Hy θ z)]
  simp [real_inner_smul_left, real_inner_smul_right]

/-- `Hx θ` is in Poisson involution with `billiardH`. -/
theorem poissonBracket_billiardH_Hx (θ : ℝ) (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).poissonBracket billiardH (Hx θ) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_billiardH z) (hasFDerivAt_Hx θ z),
    real_inner_smul_right, real_inner_smul_right, inner_ey_left, erW_one, ← uTildeCoord_def]
  ring

/-- `Hy θ` is in Poisson involution with `billiardH`. -/
theorem poissonBracket_billiardH_Hy (θ : ℝ) (z : Plane × Plane) :
    (TauCeti.stdSymplecticForm (V := Plane)).poissonBracket billiardH (Hy θ) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_billiardH z) (hasFDerivAt_Hy θ z),
    real_inner_smul_right, real_inner_smul_right, inner_ey_left, eθW_one, ← wTildeCoord_def]
  ring

private lemma contDiff_1d_ham (u₀ : Plane) (c : ℝ) :
    ContDiff ℝ ∞ (fun z : Plane × Plane => ⟪z.2, u₀⟫_ℝ ^ 2 / 2 + ⟪z.1, u₀⟫_ℝ * c) := by
  have h2 : ContDiff ℝ ∞ (fun z : Plane × Plane => ⟪z.2, u₀⟫_ℝ) := by
    have hfun : (fun z : Plane × Plane => ⟪z.2, u₀⟫_ℝ) =
        (innerSL ℝ u₀).comp (ContinuousLinearMap.snd ℝ Plane Plane) := by
      funext z; rw [real_inner_comm]; rfl
    exact hfun ▸ ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ ∞ (fun z : Plane × Plane => ⟪z.1, u₀⟫_ℝ) := by
    have hfun : (fun z : Plane × Plane => ⟪z.1, u₀⟫_ℝ) =
        (innerSL ℝ u₀).comp (ContinuousLinearMap.fst ℝ Plane Plane) := by
      funext z; rw [real_inner_comm]; rfl
    exact hfun ▸ ContinuousLinearMap.contDiff _
  simp only [div_eq_mul_inv]
  exact ((h2.pow 2).mul contDiff_const).add (h1.mul contDiff_const)

private lemma contDiff_Hx (θ : ℝ) : ContDiff ℝ ∞ (Hx θ) :=
  contDiff_1d_ham (erW θ) (Real.cos θ)

private lemma contDiff_Hy (θ : ℝ) : ContDiff ℝ ∞ (Hy θ) :=
  contDiff_1d_ham (eθW θ) (Real.sin θ)

/-- Every point of `Plane × Plane` is a regular point of `billiardIntegrals θ` for
`θ ∈ (0, π / 2)`. -/
theorem isRegularPoint_billiardIntegrals {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (z : Plane × Plane) :
    TauCeti.IsRegularPoint 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ) (billiardIntegrals θ) z := by
  let L0 : Plane × Plane →L[ℝ] ℝ :=
    (innerSL ℝ (Real.cos θ • erW θ)).coprod (innerSL ℝ (uTildeCoord θ z.2 • erW θ))
  let L1 : Plane × Plane →L[ℝ] ℝ :=
    (innerSL ℝ (Real.sin θ • eθW θ)).coprod (innerSL ℝ (wTildeCoord θ z.2 • eθW θ))
  let L : Plane × Plane →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi ![L0, L1]
  have hL : HasFDerivAt (billiardIntegrals θ) L z := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasFDerivAt_Hx θ z
    · exact hasFDerivAt_Hy θ z
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, hL.fderiv]
  intro v
  have hc : Real.cos θ ≠ 0 := cos_ne_zero_of_mem_Ioo_pi_div_two hθ
  have hs : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_Ioo_pi_div_two hθ
  refine ⟨((v 0 / Real.cos θ) • erW θ + (v 1 / Real.sin θ) • eθW θ, 0), funext fun i => ?_⟩
  fin_cases i
  · change L0 ((v 0 / Real.cos θ) • erW θ + (v 1 / Real.sin θ) • eθW θ, 0) = v 0
    simp [L0, real_inner_smul_right, inner_add_right]
    field_simp [hc]
  · change L1 ((v 0 / Real.cos θ) • erW θ + (v 1 / Real.sin θ) • eθW θ, 0) = v 1
    simp [L1, real_inner_smul_right, inner_add_right]
    field_simp [hs]

/-- Complete Liouville integrability of the rotated orthogonal wedge billiard integrals
`billiardIntegrals θ = ![Hx θ, Hy θ]` on `(Plane × Plane, ω₀)` for `θ ∈ (0, π / 2)`. -/
theorem isIntegrableSystem_billiardIntegrals {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    (TauCeti.stdSymplecticForm (V := Plane)).constSmooth.IsIntegrableSystem
      (billiardIntegrals θ) where
  contMDiff := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_Hx θ
    · exact contDiff_Hy θ
  poissonBracket_eq_zero i j x := by
    rw [TauCeti.SymplecticForm.poissonBracket_constSmooth]
    have h0 : (fun z => billiardIntegrals θ z 0) = Hx θ := rfl
    have h1 : (fun z => billiardIntegrals θ z 1) = Hy θ := rfl
    fin_cases i <;> fin_cases j
    · exact TauCeti.SymplecticForm.poissonBracket_self _ _ _
    · exact poissonBracket_Hx_Hy θ x
    · change (TauCeti.stdSymplecticForm (V := Plane)).poissonBracket (Hy θ) (Hx θ) x = 0
      rw [← TauCeti.SymplecticForm.neg_poissonBracket, poissonBracket_Hx_Hy, neg_zero]
    · exact TauCeti.SymplecticForm.poissonBracket_self _ _ _
  dense_setOf_isRegularPoint := by
    have huniv : {x | TauCeti.IsRegularPoint 𝓘(ℝ, Plane × Plane) 𝓘(ℝ, Fin 2 → ℝ)
        (billiardIntegrals θ) x} = Set.univ :=
      Set.eq_univ_iff_forall.2 (isRegularPoint_billiardIntegrals hθ)
    rw [huniv]
    exact dense_univ
  two_mul_card_eq_finrank := by
    simp [Module.finrank_prod]

end SymplecticIntegrability

section FreeFlight

/-- Exact free-flight parabolic trajectory in dimensionless gravitational coordinates:
`q(t) = q₀ + t p₀ + (t² / 2) g`, `p(t) = p₀ + t g`. -/
noncomputable def freeFlight (t : ℝ) (q₀ p₀ : Plane) : Plane × Plane :=
  (q₀ + t • p₀ + (t ^ 2 / 2) • gravityC, p₀ + t • gravityC)

/-- Definitional unfolding of `freeFlight`. -/
lemma freeFlight_def (t : ℝ) (q₀ p₀ : Plane) :
    freeFlight t q₀ p₀ = (q₀ + t • p₀ + (t ^ 2 / 2) • gravityC, p₀ + t • gravityC) := rfl

/-- At `t = 0`, `freeFlight` evaluates to `(q₀, p₀)`. -/
@[simp]
lemma freeFlight_zero (q₀ p₀ : Plane) : freeFlight 0 q₀ p₀ = (q₀, p₀) := by
  simp [freeFlight_def]

/-- Flow semigroup property of `freeFlight`. -/
lemma freeFlight_add (t s : ℝ) (q₀ p₀ : Plane) :
    freeFlight (t + s) q₀ p₀ =
      freeFlight t (freeFlight s q₀ p₀).1 (freeFlight s q₀ p₀).2 := by
  rw [freeFlight_def, freeFlight_def, freeFlight_def]
  refine Prod.ext ?_ ?_ <;> module

/-- `freeFlight · q₀ p₀` solves Hamilton's equations for `billiardH` at every time `t : ℝ`. -/
theorem hasDerivAt_freeFlight (q₀ p₀ : Plane) (t : ℝ) :
    HasDerivAt (fun τ => freeFlight τ q₀ p₀)
      ((TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField billiardH
        (freeFlight t q₀ p₀)) t := by
  rw [hamiltonianVectorField_billiardH]
  have h1 : HasDerivAt (fun τ : ℝ => q₀ + τ • p₀ + (τ ^ 2 / 2) • gravityC)
      (p₀ + t • gravityC) t := by
    have hd := ((hasDerivAt_const t q₀).fun_add ((hasDerivAt_id t).smul_const p₀)).fun_add
      (((hasDerivAt_pow 2 t).div_const 2).smul_const gravityC)
    rwa [show (0 : Plane) + (1 : ℝ) • p₀ + (↑(2 : ℕ) * t ^ (2 - 1) / 2) • gravityC =
        p₀ + t • gravityC by
      simp only [zero_add, one_smul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [mul_div_cancel_left₀ _ two_ne_zero]] at hd
  have h2 : HasDerivAt (fun τ : ℝ => p₀ + τ • gravityC) gravityC t := by
    have hd := (hasDerivAt_const t p₀).fun_add ((hasDerivAt_id t).smul_const gravityC)
    rwa [show (0 : Plane) + (1 : ℝ) • gravityC = gravityC by simp] at hd
  exact h1.prodMk h2

/-- `freeFlight · q₀ p₀` is a global integral curve of `billiardH` on `Plane × Plane`. -/
theorem isMIntegralCurve_freeFlight (q₀ p₀ : Plane) :
    IsMIntegralCurve (fun t => freeFlight t q₀ p₀)
      ((TauCeti.stdSymplecticForm (V := Plane)).constSmooth.hamiltonianVectorField billiardH) := by
  intro t
  rw [TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth]
  exact (hasDerivAt_freeFlight q₀ p₀ t).hasFDerivAt.hasMFDerivAt

/-- $\mathcal{B}_W(\theta)$ first position coordinate along `freeFlight`. -/
lemma xTildeCoord_freeFlight (θ t : ℝ) (q₀ p₀ : Plane) :
    xTildeCoord θ (freeFlight t q₀ p₀).1 =
      xTildeCoord θ q₀ + t * uTildeCoord θ p₀ - t ^ 2 * Real.cos θ / 2 := by
  simp only [freeFlight_def, xTildeCoord_def, uTildeCoord_def, inner_add_left, real_inner_smul_left]
  have hg : ⟪gravityC, erW θ⟫_ℝ = -Real.cos θ := by
    rw [← xTildeCoord_def, xTildeCoord_eq_basisW_repr_zero, gravityW_coords_zero]
  rw [hg]
  ring

/-- $\mathcal{B}_W(\theta)$ first momentum coordinate along `freeFlight`. -/
lemma uTildeCoord_freeFlight (θ t : ℝ) (q₀ p₀ : Plane) :
    uTildeCoord θ (freeFlight t q₀ p₀).2 = uTildeCoord θ p₀ - t * Real.cos θ := by
  simp only [freeFlight_def, uTildeCoord_def, inner_add_left, real_inner_smul_left]
  have hg : ⟪gravityC, erW θ⟫_ℝ = -Real.cos θ := by
    rw [← xTildeCoord_def, xTildeCoord_eq_basisW_repr_zero, gravityW_coords_zero]
  rw [hg]
  ring

/-- $\mathcal{B}_W(\theta)$ second position coordinate along `freeFlight`. -/
lemma yTildeCoord_freeFlight (θ t : ℝ) (q₀ p₀ : Plane) :
    yTildeCoord θ (freeFlight t q₀ p₀).1 =
      yTildeCoord θ q₀ + t * wTildeCoord θ p₀ - t ^ 2 * Real.sin θ / 2 := by
  simp only [freeFlight_def, yTildeCoord_def, wTildeCoord_def, inner_add_left, real_inner_smul_left]
  have hg : ⟪gravityC, eθW θ⟫_ℝ = -Real.sin θ := by
    rw [← yTildeCoord_def, yTildeCoord_eq_basisW_repr_one, gravityW_coords_one]
  rw [hg]
  ring

/-- $\mathcal{B}_W(\theta)$ second momentum coordinate along `freeFlight`. -/
lemma wTildeCoord_freeFlight (θ t : ℝ) (q₀ p₀ : Plane) :
    wTildeCoord θ (freeFlight t q₀ p₀).2 = wTildeCoord θ p₀ - t * Real.sin θ := by
  simp only [freeFlight_def, wTildeCoord_def, inner_add_left, real_inner_smul_left]
  have hg : ⟪gravityC, eθW θ⟫_ℝ = -Real.sin θ := by
    rw [← yTildeCoord_def, yTildeCoord_eq_basisW_repr_one, gravityW_coords_one]
  rw [hg]
  ring

/-- Specialization of `xTildeCoord_freeFlight` starting on `wallB θ` (`\tilde{x}_0 = 0`). -/
lemma xTildeCoord_freeFlight_of_mem_wallB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (t : ℝ)
    {q₀ : Plane} (hq₀ : q₀ ∈ wallB θ) (p₀ : Plane) :
    xTildeCoord θ (freeFlight t q₀ p₀).1 = t * uTildeCoord θ p₀ - t ^ 2 * Real.cos θ / 2 := by
  rw [xTildeCoord_freeFlight, ((mem_wallB_iff_xTilde_yTilde hθ q₀).1 hq₀).1, zero_add]

/-- Specialization of `yTildeCoord_freeFlight` starting on `wallA θ` (`\tilde{y}_0 = 0`). -/
lemma yTildeCoord_freeFlight_of_mem_wallA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (t : ℝ)
    {q₀ : Plane} (hq₀ : q₀ ∈ wallA θ) (p₀ : Plane) :
    yTildeCoord θ (freeFlight t q₀ p₀).1 = t * wTildeCoord θ p₀ - t ^ 2 * Real.sin θ / 2 := by
  rw [yTildeCoord_freeFlight, ((mem_wallA_iff_xTilde_yTilde hθ q₀).1 hq₀).2, zero_add]

/-- Conservation of `Hx θ` along free flight. -/
theorem freeFlight_conserves_Hx (θ t : ℝ) (q₀ p₀ : Plane) :
    Hx θ (freeFlight t q₀ p₀) = Hx θ (q₀, p₀) := by
  rw [Hx_def, Hx_def, uTildeCoord_freeFlight, xTildeCoord_freeFlight]
  ring

/-- Conservation of `Hy θ` along free flight. -/
theorem freeFlight_conserves_Hy (θ t : ℝ) (q₀ p₀ : Plane) :
    Hy θ (freeFlight t q₀ p₀) = Hy θ (q₀, p₀) := by
  rw [Hy_def, Hy_def, wTildeCoord_freeFlight, yTildeCoord_freeFlight]
  ring

/-- Conservation of `billiardH` along free flight. -/
theorem freeFlight_conserves_billiardH (t : ℝ) (q₀ p₀ : Plane) :
    billiardH (freeFlight t q₀ p₀) = billiardH (q₀, p₀) := by
  rw [billiardH_eq_Hx_add_Hy 0, billiardH_eq_Hx_add_Hy 0, freeFlight_conserves_Hx,
    freeFlight_conserves_Hy]

/-- Upper bound `xTildeCoord θ z.1 ≤ Hx θ z / cos θ` for `θ ∈ (0, π / 2)`. -/
lemma xTildeCoord_le_Hx_div_cos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (z : Plane × Plane) : xTildeCoord θ z.1 ≤ Hx θ z / Real.cos θ := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  rw [le_div_iff₀ hc, Hx_def]
  nlinarith [sq_nonneg (uTildeCoord θ z.2)]

/-- Upper bound `yTildeCoord θ z.1 ≤ Hy θ z / sin θ` for `θ ∈ (0, π / 2)`. -/
lemma yTildeCoord_le_Hy_div_sin {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (z : Plane × Plane) : yTildeCoord θ z.1 ≤ Hy θ z / Real.sin θ := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  rw [le_div_iff₀ hs, Hy_def]
  nlinarith [sq_nonneg (wTildeCoord θ z.2)]

/-- Configuration-space bounds `0 ≤ \tilde{x} ≤ H / \cos θ` for `z.1 ∈ allowedRegion θ`. -/
theorem xTildeCoord_bounds_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) :
    0 ≤ xTildeCoord θ z.1 ∧ xTildeCoord θ z.1 ≤ billiardH z / Real.cos θ := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  refine ⟨((mem_allowedRegion_iff_xTilde_yTilde hθ z.1).1 hz).1, ?_⟩
  exact (xTildeCoord_le_Hx_div_cos hθ z).trans
    (div_le_div_of_nonneg_right (Hx_le_billiardH_of_mem_allowedRegion hθ hz) hc.le)

/-- Configuration-space bounds `0 ≤ \tilde{y} ≤ H / \sin θ` for `z.1 ∈ allowedRegion θ`. -/
theorem yTildeCoord_bounds_of_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z : Plane × Plane} (hz : z.1 ∈ allowedRegion θ) :
    0 ≤ yTildeCoord θ z.1 ∧ yTildeCoord θ z.1 ≤ billiardH z / Real.sin θ := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  refine ⟨((mem_allowedRegion_iff_xTilde_yTilde hθ z.1).1 hz).2, ?_⟩
  exact (yTildeCoord_le_Hy_div_sin hθ z).trans
    (div_le_div_of_nonneg_right (Hy_le_billiardH_of_mem_allowedRegion hθ hz) hs.le)

end FreeFlight

end Papers.arxiv_2206_04997

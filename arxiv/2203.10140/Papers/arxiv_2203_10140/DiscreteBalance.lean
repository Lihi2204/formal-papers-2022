module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Ibragimov, Ernest Zakirov, Ilya
   Indrupskiy, Daniil Anikeev, "Fundamentals in Peaceman Model for Well-Block radius For
   Non-Linear Flows Near Well", arXiv:2203.10140, https://arxiv.org/abs/2203.10140. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DiscreteGreenConvergence
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Discrete Five-Point Material Balance and Finite-Difference Well Matrix

This module formalizes the finite-difference five-point discrete Poisson system on the square
lattice domain `Ω₀ = [-L, L]²`, existence and uniqueness of the discrete solution matrix `P_M`,
anisotropic and isotropic material balance reductions, dihedral `D₄` symmetry of the square-domain
discrete Green's function, the unconditional Peaceman material balance identity
`p₁ - p₀ = (α / 4) q`, and exact base-case witnesses for `M = 1` and `M = 2`.

## Main declarations

* `squareDomain`, `gridDomain`, `mem_discreteGridSupport_squareDomain`,
  `mem_discreteGridSupport_gridDomain`: open and closed square flow domains `(-L, L)²` and
  `[-L, L]²` in `ℂ` and their lattice support characterizations.
* `peacemanAlpha`, `diffX2`, `diffY2`, `anisoStencilOp`, `isoStencilOp`: reservoir resistance
  factor `α = μ / (k h)`, finite-difference operators, and balance reductions
  (`anisoFivePointBalance_reduce`, `anisoFivePointBalance_unitThickness_reduce`,
  `materialBalance_of_axial_symmetry`).
* `fdWellMatrix`, `fdWellBlockMatrix`: discrete Poisson solution on `[-L, L]²` and `(2M+1) × (2M+1)`
  matrix `P_M`, with existence and uniqueness (`fdWellMatrix_solves_a1`,
  `fdWellMatrix_boundary_eq_zero`, `fdWellMatrix_unique`, `existsUnique_fdWellMatrix`,
  `existsUnique_fdWellBlockMatrix`).
* `discretePlanarGreen_squareDomain_neg_fst`, `discretePlanarGreen_squareDomain_neg_snd`,
  `discretePlanarGreen_squareDomain_swap`, `discretePlanarGreen_squareDomain_rot90`,
  `fdWellMatrix_axial_eq`, `fdWellMatrix_diag_eq`, `fdWellMatrix_material_balance`: `D₄` symmetry
  and unconditional Peaceman material balance `p(1, 0) - p(0, 0) = (α / 4) q`.
* `fdWellMatrix_m1_witness`, `fdWellMatrix_m2_witness`: exact `M = 1` and `M = 2` evaluations,
  exhibiting axial vs. diagonal non-equality `(1, 1) ≠ (1, 0)`.

## Source correspondence

* `AAPeaceman_Find_Arch.tex`:
  * Section 1 (`\eqref{Mat-Bal}`–`\eqref{Mat-Bal-0}`): `peacemanAlpha_one_thickness`,
    `anisoFivePointBalance_unitThickness_reduce`.
  * Section 4.1 (`\eqref{p_1-p_0-peac}`): `peacemanAlpha`, `anisoFivePointBalance_reduce`.
  * Section 4.2 (`\eqref{a-0}`–`\eqref{a-01}`, `P_M`): `anisoStencilOp`,
    `anisoStencil_density_iff_balance`, `anisoStencilOp_eq_isoStencilOp`, `fdWellBlockMatrix`.
  * Section 4.3 (`\eqref{Omega-0}`–`\eqref{p_1-p_0-1}`, Assumption `\ref{symmetry}`,
    Definition `\ref{material balance}`): `gridDomain`, `squareDomain`, `fdWellMatrix`,
    `fdWellMatrix_solves_a1`, `fdWellMatrix_boundary_eq_zero`, `existsUnique_fdWellMatrix`,
    `existsUnique_fdWellBlockMatrix`, `fdWellMatrix_axial_eq`, `fdWellMatrix_diag_eq`,
    `fdWellMatrix_material_balance`, `materialBalance_of_axial_symmetry`.

## Formalization Notes

* In Section 4.3 (`\ref{symmetry}`), the symmetry hypothesis is written for the four diagonal
  neighbors `p_{-1,1} = p_{1,-1} = p_{-1,-1} = p_{1,1} = p_1`, whereas the five-point balance
  equation uses the axial neighbors `p(±Δ, 0), p(0, ±Δ)`. Both axial and diagonal `D₄` symmetries
  are proved unconditionally for `fdWellMatrix`, while `fdWellMatrix_m2_witness` confirms that
  diagonal and axial values differ (`p(1,1) ≠ p(1,0)`).
-/

public section

noncomputable section

open Complex Metric Set

namespace Papers.arxiv_2203_10140

/-! ### 1. Square Lattice Domain and Grid Support -/

/-- Open square domain `{z : ℂ | |z.re| < L ∧ |z.im| < L}` corresponding to the interior of
`[-L, L]²`. -/
@[expose] def squareDomain (L : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| < L ∧ |z.im| < L}

/-- Defining formula for `squareDomain`. -/
theorem squareDomain_def (L : ℝ) :
    squareDomain L = {z : ℂ | |z.re| < L ∧ |z.im| < L} := rfl

/-- Membership characterization for `squareDomain`. -/
@[simp, grind =]
theorem mem_squareDomain {L : ℝ} {z : ℂ} :
    z ∈ squareDomain L ↔ |z.re| < L ∧ |z.im| < L := Iff.rfl

/-- Closed square flow domain `[-L, L]²` in `ℂ`. -/
@[expose] def gridDomain (L : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ L ∧ |z.im| ≤ L}

/-- Defining formula for `gridDomain`. -/
theorem gridDomain_def (L : ℝ) :
    gridDomain L = {z : ℂ | |z.re| ≤ L ∧ |z.im| ≤ L} := rfl

/-- Membership characterization for `gridDomain`. -/
@[simp, grind =]
theorem mem_gridDomain {L : ℝ} {z : ℂ} :
    z ∈ gridDomain L ↔ |z.re| ≤ L ∧ |z.im| ≤ L := Iff.rfl

/-- The open square `squareDomain L` is contained in `gridDomain L`. -/
theorem squareDomain_subset_gridDomain (L : ℝ) : squareDomain L ⊆ gridDomain L :=
  fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

/-- For `0 < L`, `0` lies in `squareDomain L`. -/
theorem zero_mem_squareDomain {L : ℝ} (hL : 0 < L) : (0 : ℂ) ∈ squareDomain L := by
  simp [mem_squareDomain, hL]

/-- For `0 ≤ L`, `0` lies in `gridDomain L`. -/
theorem zero_mem_gridDomain {L : ℝ} (hL : 0 ≤ L) : (0 : ℂ) ∈ gridDomain L := by
  simp [mem_gridDomain, hL]

/-- `squareDomain L` is open in `ℂ`. -/
theorem isOpen_squareDomain (L : ℝ) : IsOpen (squareDomain L) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- `gridDomain L` is closed in `ℂ`. -/
theorem isClosed_gridDomain (L : ℝ) : IsClosed (gridDomain L) :=
  (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- `gridDomain L` is bounded in `ℂ`. -/
theorem isBounded_gridDomain (L : ℝ) : Bornology.IsBounded (gridDomain L) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨2 * max L 0, fun z hz ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  have hre : |z.re| ≤ max L 0 := hz.1.trans (le_max_left L 0)
  have him : |z.im| ≤ max L 0 := hz.2.trans (le_max_left L 0)
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- `squareDomain L` is bounded in `ℂ`. -/
theorem isBounded_squareDomain (L : ℝ) : Bornology.IsBounded (squareDomain L) :=
  (isBounded_gridDomain L).subset (squareDomain_subset_gridDomain L)

private lemma abs_convex_combo_lt {x y a b L : ℝ} (hx : |x| < L) (hy : |y| < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : |a * x + b * y| < L := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * L + b * L := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hy
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
            (mul_le_mul_of_nonneg_left hy.le hb)
    _ = L := by rw [← add_mul, hab, one_mul]

/-- `squareDomain L` is convex over `ℝ`. -/
theorem convex_squareDomain (L : ℝ) : Convex ℝ (squareDomain L) := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨by simpa using abs_convex_combo_lt hx.1 hy.1 ha hb hab,
   by simpa using abs_convex_combo_lt hx.2 hy.2 ha hb hab⟩

/-- For `0 < L`, `squareDomain L` is connected. -/
theorem isConnected_squareDomain {L : ℝ} (hL : 0 < L) : IsConnected (squareDomain L) :=
  (convex_squareDomain L).isConnected ⟨0, zero_mem_squareDomain hL⟩

/-- For `0 < L` and `0 < M`, a lattice point `p : ℤ × ℤ` lies in
`NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M)` if and only if
`|p.1| < M ∧ |p.2| < M`. -/
theorem mem_discreteGridSupport_squareDomain {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {p : ℤ × ℤ} :
    p ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M) ↔
      |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep_pos : 0 < L / (M : ℝ) := div_pos hL hM_pos
  rw [NumericalAnalysis.mem_discreteGridSupport, mem_squareDomain,
    NumericalAnalysis.gridPoint2D_re, NumericalAnalysis.gridPoint2D_im]
  have hcoord : ∀ n : ℤ, |(n : ℝ) * (L / (M : ℝ))| < L ↔ |n| < (M : ℤ) := fun n ↦ by
    rw [abs_mul, abs_of_pos hstep_pos, mul_div_assoc', div_lt_iff₀ hM_pos, mul_comm L (M : ℝ),
      mul_lt_mul_iff_left₀ hL]
    exact_mod_cast Iff.rfl
  exact and_congr (hcoord p.1) (hcoord p.2)

/-- Open-interval characterization of `discreteGridSupport (squareDomain L) (L / M)`. -/
theorem mem_discreteGridSupport_squareDomain_iff_bounds {L : ℝ} (hL : 0 < L) {M : ℕ}
    (hM : 0 < M) {p : ℤ × ℤ} :
    p ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M) ↔
      (-(M : ℤ) < p.1 ∧ p.1 < (M : ℤ)) ∧ (-(M : ℤ) < p.2 ∧ p.2 < (M : ℤ)) := by
  rw [mem_discreteGridSupport_squareDomain hL hM, abs_lt, abs_lt]

/-- For `0 < L` and `0 < M`, a lattice point `p : ℤ × ℤ` lies in
`NumericalAnalysis.discreteGridSupport (gridDomain L) (L / M)` if and only if
`|p.1| ≤ M ∧ |p.2| ≤ M`. -/
theorem mem_discreteGridSupport_gridDomain {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {p : ℤ × ℤ} :
    p ∈ NumericalAnalysis.discreteGridSupport (gridDomain L) (L / M) ↔
      |p.1| ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep_pos : 0 < L / (M : ℝ) := div_pos hL hM_pos
  rw [NumericalAnalysis.mem_discreteGridSupport, mem_gridDomain,
    NumericalAnalysis.gridPoint2D_re, NumericalAnalysis.gridPoint2D_im]
  have hcoord : ∀ n : ℤ, |(n : ℝ) * (L / (M : ℝ))| ≤ L ↔ |n| ≤ (M : ℤ) := fun n ↦ by
    rw [abs_mul, abs_of_pos hstep_pos, mul_div_assoc', div_le_iff₀ hM_pos, mul_comm L (M : ℝ),
      mul_le_mul_iff_left₀ hL]
    exact_mod_cast Iff.rfl
  exact and_congr (hcoord p.1) (hcoord p.2)

/-- Boundary lattice points of `[-M, M]²` are precisely those points in `gridDomain L` outside
`squareDomain L`, i.e., `|i| ≤ M`, `|j| ≤ M`, and `|i| = M ∨ |j| = M`. -/
theorem mem_gridBoundary_iff {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M) {p : ℤ × ℤ} :
    (p ∈ NumericalAnalysis.discreteGridSupport (gridDomain L) (L / M) ∧
        p ∉ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M)) ↔
      ((|p.1| ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ)) ∧ (|p.1| = (M : ℤ) ∨ |p.2| = (M : ℤ))) := by
  rw [mem_discreteGridSupport_gridDomain hL hM, mem_discreteGridSupport_squareDomain hL hM]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_contra hor
    push Not at hor
    exact hnot ⟨lt_of_le_of_ne h1 hor.1, lt_of_le_of_ne h2 hor.2⟩
  · rintro ⟨⟨h1, h2⟩, hbd⟩
    refine ⟨⟨h1, h2⟩, fun ⟨h1lt, h2lt⟩ ↦ ?_⟩
    rcases hbd with h1eq | h2eq <;> omega

/-! ### 2. Reservoir Mobility Factor, Finite-Difference Operators, and Material Balance -/

/-- Effective Darcy resistance factor `α = μ / (k * h)` for permeability `k`, reservoir
thickness `h`, and fluid viscosity `μ`. -/
@[expose] def peacemanAlpha (k h μ : ℝ) : ℝ := μ / (k * h)

/-- Defining formula for `peacemanAlpha`. -/
theorem peacemanAlpha_def (k h μ : ℝ) : peacemanAlpha k h μ = μ / (k * h) := rfl

/-- For unit reservoir thickness `h = 1`, `peacemanAlpha k 1 μ = μ / k`. -/
@[simp, grind =]
theorem peacemanAlpha_one_thickness (k μ : ℝ) : peacemanAlpha k 1 μ = μ / k := by
  rw [peacemanAlpha_def, mul_one]

/-- Positivity of `peacemanAlpha` under positive `k`, `h`, `μ`. -/
theorem peacemanAlpha_pos {k h μ : ℝ} (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ) :
    0 < peacemanAlpha k h μ := by
  rw [peacemanAlpha_def]; positivity

/-- Discrete second difference in the `x`-direction at `p : ℤ × ℤ`. -/
@[expose] def diffX2 (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u (p.1 + 1, p.2) - 2 * u p + u (p.1 - 1, p.2)

/-- Defining formula for `diffX2`. -/
theorem diffX2_def (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    diffX2 u p = u (p.1 + 1, p.2) - 2 * u p + u (p.1 - 1, p.2) := rfl

/-- Discrete second difference in the `y`-direction at `p : ℤ × ℤ`. -/
@[expose] def diffY2 (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u (p.1, p.2 + 1) - 2 * u p + u (p.1, p.2 - 1)

/-- Defining formula for `diffY2`. -/
theorem diffY2_def (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    diffY2 u p = u (p.1, p.2 + 1) - 2 * u p + u (p.1, p.2 - 1) := rfl

/-- Sum of `diffX2` and `diffY2` equals `-NumericalAnalysis.discreteLaplacian5`. -/
theorem diffX2_add_diffY2_eq_neg_discreteLaplacian5 (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    diffX2 u p + diffY2 u p = -NumericalAnalysis.discreteLaplacian5 u p := by
  rw [diffX2_def, diffY2_def, NumericalAnalysis.discreteLaplacian5_def]; ring

/-- Anisotropic finite-difference balance operator on a rectangular grid `(Δx, Δy)`:
`(k h Δy / (μ Δx)) (u_{i+1,j} - 2 u_{i,j} + u_{i-1,j}) +
 (k h Δx / (μ Δy)) (u_{i,j+1} - 2 u_{i,j} + u_{i,j-1})`. -/
@[expose] def anisoStencilOp (k h μ dx dy : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (k * h * dy / (μ * dx)) * diffX2 u p + (k * h * dx / (μ * dy)) * diffY2 u p

/-- Defining formula for `anisoStencilOp`. -/
theorem anisoStencilOp_def (k h μ dx dy : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    anisoStencilOp k h μ dx dy u p =
      (k * h * dy / (μ * dx)) * diffX2 u p + (k * h * dx / (μ * dy)) * diffY2 u p := rfl

/-- Isotropic finite-difference balance operator on a square grid:
`(k h / μ) ((u_{i+1,j} - 2 u_{i,j} + u_{i-1,j}) + (u_{i,j+1} - 2 u_{i,j} + u_{i,j-1}))`. -/
@[expose] def isoStencilOp (k h μ : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (k * h / μ) * (diffX2 u p + diffY2 u p)

/-- Defining formula for `isoStencilOp`. -/
theorem isoStencilOp_def (k h μ : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    isoStencilOp k h μ u p = (k * h / μ) * (diffX2 u p + diffY2 u p) := rfl

/-- Relation between `isoStencilOp` and `NumericalAnalysis.discreteLaplacian5`. -/
theorem isoStencilOp_eq_neg_discreteLaplacian5 (k h μ : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    isoStencilOp k h μ u p = -(k * h / μ) * NumericalAnalysis.discreteLaplacian5 u p := by
  rw [isoStencilOp_def, diffX2_add_diffY2_eq_neg_discreteLaplacian5]; ring

/-- On a square grid `dx = dy = Δ ≠ 0`, `anisoStencilOp` reduces to `isoStencilOp`. -/
theorem anisoStencilOp_eq_isoStencilOp (k h μ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (u : ℤ × ℤ → ℝ)
    (p : ℤ × ℤ) : anisoStencilOp k h μ Δ Δ u p = isoStencilOp k h μ u p := by
  rw [anisoStencilOp_def, isoStencilOp_def]
  have hmul : k * h * Δ / (μ * Δ) = k * h / μ := by field_simp [hΔ]
  rw [hmul]; ring

/-- Equivalence between the density form of the anisotropic five-point equation (dividing by
`dx²`, `dy²`, and `dx * dy`) and the Peaceman balance form `anisoStencilOp ... = q δ_{p,0}`. -/
theorem anisoStencil_density_iff_balance (k h μ q : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    (k * h / μ) * (diffX2 u p / dx ^ 2) + (k * h / μ) * (diffY2 u p / dy ^ 2) =
        (if p = (0, 0) then q else 0) / (dx * dy) ↔
      anisoStencilOp k h μ dx dy u p = if p = (0, 0) then q else 0 := by
  have hxy : dx * dy ≠ 0 := mul_ne_zero hdx hdy
  have hscale :
      dx * dy * ((k * h / μ) * (diffX2 u p / dx ^ 2) + (k * h / μ) * (diffY2 u p / dy ^ 2)) =
        anisoStencilOp k h μ dx dy u p := by rw [anisoStencilOp_def]; field_simp [hdx, hdy]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hmul := congrArg (fun t ↦ dx * dy * t) heq
    rwa [hscale, mul_div_cancel₀ _ hxy] at hmul
  · apply mul_left_cancel₀ hxy
    rwa [hscale, mul_div_cancel₀ _ hxy]

/-- **Anisotropic five-point material balance reduction**: given five-spot pressures `p₀, p₁, p₂,
p₃, p₄` satisfying the rectangular material-balance equation with thickness `h`, equal grid steps
`dx = dy = Δ ≠ 0`, and four-neighbor symmetry `p₁ = p₂ = p₃ = p₄`, the axial pressure drop equals
`p₁ - p₀ = (α / 4) q` with `α = μ / (k h)`. -/
theorem anisoFivePointBalance_reduce {k h μ q dx dy Δ p₀ p₁ p₂ p₃ p₄ : ℝ}
    (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) (hdx : dx = Δ) (hdy : dy = Δ)
    (hsym : p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄)
    (hbal : (k * h / μ) * ((p₁ - 2 * p₀ + p₃) / dx ^ 2) +
        (k * h / μ) * ((p₂ - 2 * p₀ + p₄) / dy ^ 2) = q / (dx * dy)) :
    p₁ - p₀ = (peacemanAlpha k h μ / 4) * q := by
  rw [hdx, hdy] at hbal
  rcases hsym with ⟨h12, h23, h34⟩
  rw [← h34, ← h23, ← h12] at hbal
  have h4 : 4 * (k * h / μ) * (p₁ - p₀) = q := by
    calc 4 * (k * h / μ) * (p₁ - p₀)
        = Δ ^ 2 * ((k * h / μ) * ((p₁ - 2 * p₀ + p₁) / Δ ^ 2) +
            (k * h / μ) * ((p₁ - 2 * p₀ + p₁) / Δ ^ 2)) := by field_simp [hΔ]; ring
      _ = Δ ^ 2 * (q / (Δ * Δ)) := congrArg (fun t ↦ Δ ^ 2 * t) hbal
      _ = q := by rw [← sq]; field_simp [hΔ]
  rw [peacemanAlpha_def]; field_simp [hk, hh, hμ] at h4 ⊢; linarith

/-- **Unit-thickness material balance reduction** (`h = 1`, `α = μ / k`): reduction of the
rectangular five-spot balance equation to `p₁ - p₀ = (α / 4) q`. -/
theorem anisoFivePointBalance_unitThickness_reduce {k μ q dx dy Δ p₀ p₁ p₂ p₃ p₄ : ℝ}
    (hk : k ≠ 0) (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) (hdx : dx = Δ) (hdy : dy = Δ)
    (hsym : p₁ = p₂ ∧ p₂ = p₃ ∧ p₃ = p₄)
    (hbal : (k / μ) * ((p₁ - 2 * p₀ + p₃) / dx ^ 2) +
        (k / μ) * ((p₂ - 2 * p₀ + p₄) / dy ^ 2) = q / (dx * dy)) :
    p₁ - p₀ = (peacemanAlpha k 1 μ / 4) * q :=
  anisoFivePointBalance_reduce hk one_ne_zero hμ hΔ hdx hdy hsym
    (by simpa only [mul_one] using hbal)

/-- **Symmetric material balance**: for any grid function `u : ℤ × ℤ → ℝ` solving the isotropic
five-point balance equation at `(0, 0)` and enjoying axial four-neighbor symmetry
`u (1, 0) = u (-1, 0) = u (0, 1) = u (0, -1)`, one has
`u (1, 0) - u (0, 0) = (peacemanAlpha k h μ / 4) * q`. -/
theorem materialBalance_of_axial_symmetry {k h μ q : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    {u : ℤ × ℤ → ℝ}
    (hsym : u (1, 0) = u (-1, 0) ∧ u (-1, 0) = u (0, 1) ∧ u (0, 1) = u (0, -1))
    (hbal : isoStencilOp k h μ u (0, 0) = q) :
    u (1, 0) - u (0, 0) = (peacemanAlpha k h μ / 4) * q := by
  rcases hsym with ⟨h1, h2, h3⟩
  rw [isoStencilOp_def, diffX2_def, diffY2_def] at hbal
  simp only [zero_add, zero_sub] at hbal
  rw [← h3, ← h2, ← h1] at hbal
  have h4 : 4 * (k * h / μ) * (u (1, 0) - u (0, 0)) = q := by linarith
  rw [peacemanAlpha_def]; field_simp [hk, hh, hμ] at h4 ⊢; linarith

/-! ### 3. Finite-Difference Well Matrix `P_M`: Existence and Uniqueness -/

/-- Scaled discrete Dirichlet Green's function solving the finite-difference Poisson system on
`Ω₀ = [-L, L]²` with grid step `Δ = L / M`:
`fdWellMatrix k h μ q L M p = -((μ * q) / (k * h)) * discretePlanarGreen ... p`. -/
@[expose] def fdWellMatrix (k h μ q L : ℝ) (M : ℕ) (p : ℤ × ℤ) : ℝ :=
  -((μ * q) / (k * h)) * NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / M) p

/-- Defining formula for `fdWellMatrix`. -/
theorem fdWellMatrix_def (k h μ q L : ℝ) (M : ℕ) (p : ℤ × ℤ) :
    fdWellMatrix k h μ q L M p =
      -((μ * q) / (k * h)) * NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / M) p :=
  rfl

/-- Expressing `fdWellMatrix` via `peacemanAlpha`. -/
theorem fdWellMatrix_eq_neg_alpha_mul_green (k h μ q L : ℝ) (M : ℕ) (p : ℤ × ℤ) :
    fdWellMatrix k h μ q L M p =
      -(peacemanAlpha k h μ * q) *
        NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / M) p := by
  rw [fdWellMatrix_def, peacemanAlpha_def]; ring

/-- Conversion from `Fin (2 * M + 1)` matrix index to centered lattice coordinate in
`[-M, M]`. -/
@[expose] def matrixIdxToInt (M : ℕ) (i : Fin (2 * M + 1)) : ℤ := (i : ℤ) - (M : ℤ)

/-- Defining formula for `matrixIdxToInt`. -/
theorem matrixIdxToInt_def (M : ℕ) (i : Fin (2 * M + 1)) :
    matrixIdxToInt M i = (i : ℤ) - (M : ℤ) := rfl

/-- Explicit `(2M + 1) × (2M + 1)` finite-difference pressure matrix
`P_M = (p_{i,j})_{-M ≤ i ≤ M, -M ≤ j ≤ M}` represented in `Matrix`. -/
@[expose] def fdWellBlockMatrix (k h μ q L : ℝ) (M : ℕ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  Matrix.of fun i j ↦ fdWellMatrix k h μ q L M (matrixIdxToInt M i, matrixIdxToInt M j)

/-- Entry formula for `fdWellBlockMatrix`. -/
@[simp, grind =]
theorem fdWellBlockMatrix_apply (k h μ q L : ℝ) (M : ℕ) (i j : Fin (2 * M + 1)) :
    fdWellBlockMatrix k h μ q L M i j =
      fdWellMatrix k h μ q L M ((i : ℤ) - (M : ℤ), (j : ℤ) - (M : ℤ)) := rfl

private lemma discreteLaplacian5_const_mul (c : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    NumericalAnalysis.discreteLaplacian5 (fun r ↦ c * u r) p =
      c * NumericalAnalysis.discreteLaplacian5 u p := by
  simp only [NumericalAnalysis.discreteLaplacian5_def]; ring

private lemma discreteLaplacian5_add (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    NumericalAnalysis.discreteLaplacian5 (fun r ↦ u r + v r) p =
      NumericalAnalysis.discreteLaplacian5 u p + NumericalAnalysis.discreteLaplacian5 v p := by
  simp only [NumericalAnalysis.discreteLaplacian5_def]; ring

private lemma discreteLaplacian5_sub (u v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    NumericalAnalysis.discreteLaplacian5 (fun r ↦ u r - v r) p =
      NumericalAnalysis.discreteLaplacian5 u p - NumericalAnalysis.discreteLaplacian5 v p := by
  simp only [NumericalAnalysis.discreteLaplacian5_def]; ring

private lemma discreteLaplacian5_eq_zero_of_support {U : Set ℂ} (hb : Bornology.IsBounded U)
    {Δ : ℝ} (hΔ : 0 < Δ) {d : ℤ × ℤ → ℝ}
    (hsupp : ∀ r ∉ NumericalAnalysis.discreteGridSupport U Δ, d r = 0)
    (hpde : ∀ r ∈ NumericalAnalysis.discreteGridSupport U Δ,
      NumericalAnalysis.discreteLaplacian5 d r = 0) :
    d = 0 := by
  let u : ℤ × ℤ → ℝ := fun r ↦ d r + NumericalAnalysis.discretePlanarGreen U Δ r
  have hu_supp : ∀ r ∉ NumericalAnalysis.discreteGridSupport U Δ, u r = 0 := fun r hr ↦ by
    simp [u, hsupp r hr, NumericalAnalysis.discretePlanarGreen_eq_zero_of_notMem hr]
  have hu_pde : ∀ r ∈ NumericalAnalysis.discreteGridSupport U Δ,
      NumericalAnalysis.discreteLaplacian5 u r = if r = (0, 0) then 1 else 0 := fun r hr ↦ by
    change NumericalAnalysis.discreteLaplacian5
      (fun s ↦ d s + NumericalAnalysis.discretePlanarGreen U Δ s) r = _
    rw [discreteLaplacian5_add, hpde r hr, zero_add,
      NumericalAnalysis.discretePlanarGreen_eq hb hΔ hr]
  ext r
  have hr := congrFun (NumericalAnalysis.discretePlanarGreen_unique hb hΔ hu_supp hu_pde) r
  dsimp only [u] at hr; simp only [Pi.zero_apply]; linarith

/-- Inside the open square `|i| < M ∧ |j| < M`, `fdWellMatrix` satisfies
`discreteLaplacian5 (fdWellMatrix ...) (i, j) = -((μ * q) / (k * h)) * δ_{(i,j),(0,0)}`. -/
theorem fdWellMatrix_discreteLaplacian5_eq {k h μ q L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {i j : ℤ} (hi : |i| < (M : ℤ)) (hj : |j| < (M : ℤ)) :
    NumericalAnalysis.discreteLaplacian5 (fdWellMatrix k h μ q L M) (i, j) =
      -((μ * q) / (k * h)) * (if (i, j) = (0, 0) then 1 else 0) := by
  have hΔ : 0 < L / (M : ℝ) := div_pos hL (Nat.cast_pos.mpr hM)
  have hmem : (i, j) ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M) :=
    (mem_discreteGridSupport_squareDomain hL hM).mpr ⟨hi, hj⟩
  change NumericalAnalysis.discreteLaplacian5
    (fun r ↦ -((μ * q) / (k * h)) *
      NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / M) r) (i, j) = _
  rw [discreteLaplacian5_const_mul,
    NumericalAnalysis.discretePlanarGreen_eq (isBounded_squareDomain L) hΔ hmem]

/-- **Existence of solution to the isotropic discrete Poisson equation**: for `k, h, μ ≠ 0`,
`0 < L`, `0 < M`, at every interior lattice point `|i| < M ∧ |j| < M`, `fdWellMatrix` satisfies
`(k h / μ) ((p_{i+1,j} - 2p_{i,j} + p_{i-1,j}) + (p_{i,j+1} - 2p_{i,j} + p_{i,j-1})) =
  q δ_{i,j}`. -/
theorem fdWellMatrix_solves_a1 {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) {i j : ℤ} (hi : |i| < (M : ℤ)) (hj : |j| < (M : ℤ)) :
    (k * h / μ) *
        ((fdWellMatrix k h μ q L M (i + 1, j) - 2 * fdWellMatrix k h μ q L M (i, j) +
            fdWellMatrix k h μ q L M (i - 1, j)) +
          (fdWellMatrix k h μ q L M (i, j + 1) - 2 * fdWellMatrix k h μ q L M (i, j) +
            fdWellMatrix k h μ q L M (i, j - 1))) =
      if (i, j) = (0, 0) then q else 0 := by
  change isoStencilOp k h μ (fdWellMatrix k h μ q L M) (i, j) = _
  rw [isoStencilOp_eq_neg_discreteLaplacian5, fdWellMatrix_discreteLaplacian5_eq hL hM hi hj]
  split_ifs
  · field_simp [hk, hh, hμ]
  · ring

/-- **Anisotropic equal-step equation satisfied by `fdWellMatrix`**. -/
theorem fdWellMatrix_solves_a0 {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) {i j : ℤ} (hi : |i| < (M : ℤ)) (hj : |j| < (M : ℤ)) :
    (k * h / μ) * (diffX2 (fdWellMatrix k h μ q L M) (i, j) / (L / M) ^ 2) +
        (k * h / μ) * (diffY2 (fdWellMatrix k h μ q L M) (i, j) / (L / M) ^ 2) =
      (if (i, j) = (0, 0) then q else 0) / ((L / M) * (L / M)) := by
  have hΔ : L / (M : ℝ) ≠ 0 := (div_pos hL (Nat.cast_pos.mpr hM)).ne'
  rw [anisoStencil_density_iff_balance k h μ q hΔ hΔ,
    anisoStencilOp_eq_isoStencilOp k h μ hΔ]
  exact fdWellMatrix_solves_a1 hk hh hμ hL hM hi hj

/-- Outside the interior `|i| < M ∧ |j| < M`, `fdWellMatrix` vanishes identically. -/
theorem fdWellMatrix_eq_zero_of_outside (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    {i j : ℤ} (hout : (M : ℤ) ≤ |i| ∨ (M : ℤ) ≤ |j|) :
    fdWellMatrix k h μ q L M (i, j) = 0 := by
  have hnot : (i, j) ∉ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M) := by
    rw [mem_discreteGridSupport_squareDomain hL hM]
    dsimp only
    omega
  rw [fdWellMatrix_def, NumericalAnalysis.discretePlanarGreen_eq_zero_of_notMem hnot, mul_zero]

/-- Explicit Dirichlet boundary condition `p_{-M,j} = p_{M,j} = p_{i,-M} = p_{i,M} = 0` for
`fdWellMatrix`. -/
theorem fdWellMatrix_boundary_eq_zero (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    (i j : ℤ) :
    fdWellMatrix k h μ q L M (-(M : ℤ), j) = 0 ∧
      fdWellMatrix k h μ q L M ((M : ℤ), j) = 0 ∧
      fdWellMatrix k h μ q L M (i, -(M : ℤ)) = 0 ∧
      fdWellMatrix k h μ q L M (i, (M : ℤ)) = 0 :=
  ⟨fdWellMatrix_eq_zero_of_outside k h μ q hL hM (Or.inl (by simp [abs_neg])),
   fdWellMatrix_eq_zero_of_outside k h μ q hL hM (Or.inl (by simp)),
   fdWellMatrix_eq_zero_of_outside k h μ q hL hM (Or.inr (by simp [abs_neg])),
   fdWellMatrix_eq_zero_of_outside k h μ q hL hM (Or.inr (by simp))⟩

/-- **Uniqueness on `[-M, M]²`**: any grid function `u : ℤ × ℤ → ℝ` solving the isotropic
five-point Poisson equation on the interior `|i| < M ∧ |j| < M` and vanishing on the boundary
`p_{-M, j} = p_{M, j} = p_{i, -M} = p_{i, M} = 0` coincides with `fdWellMatrix` everywhere on
`[-M, M]²`. -/
theorem fdWellMatrix_unique {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) {u : ℤ × ℤ → ℝ}
    (hbdy : ∀ i j : ℤ, |i| ≤ (M : ℤ) → |j| ≤ (M : ℤ) →
      (|i| = (M : ℤ) ∨ |j| = (M : ℤ)) → u (i, j) = 0)
    (hpde : ∀ i j : ℤ, |i| < (M : ℤ) → |j| < (M : ℤ) →
      isoStencilOp k h μ u (i, j) = if (i, j) = (0, 0) then q else 0) :
    ∀ i j : ℤ, |i| ≤ (M : ℤ) → |j| ≤ (M : ℤ) → u (i, j) = fdWellMatrix k h μ q L M (i, j) := by
  have hΔ : 0 < L / (M : ℝ) := div_pos hL (Nat.cast_pos.mpr hM)
  let uTrunc : ℤ × ℤ → ℝ := fun r ↦ if |r.1| ≤ (M : ℤ) ∧ |r.2| ≤ (M : ℤ) then u r else 0
  let d : ℤ × ℤ → ℝ := fun r ↦ uTrunc r - fdWellMatrix k h μ q L M r
  have hbox_eq : ∀ a b : ℤ, -(M : ℤ) ≤ a → a ≤ (M : ℤ) → -(M : ℤ) ≤ b → b ≤ (M : ℤ) →
      uTrunc (a, b) = u (a, b) := fun a b ha1 ha2 hb1 hb2 ↦ by
    simp only [uTrunc, abs_le, ha1, ha2, hb1, hb2, and_self, ↓reduceIte]
  have hd_supp : ∀ r ∉ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M),
      d r = 0 := by
    intro ⟨i, j⟩ hij
    rw [mem_discreteGridSupport_squareDomain hL hM, not_and_or, not_lt, not_lt] at hij
    dsimp only at hij
    have hfd0 := fdWellMatrix_eq_zero_of_outside k h μ q hL hM hij
    have hu0 : uTrunc (i, j) = 0 := by
      by_cases hbox : |i| ≤ (M : ℤ) ∧ |j| ≤ (M : ℤ)
      · have hbd : |i| = (M : ℤ) ∨ |j| = (M : ℤ) := by
          rcases hij with hi | hj <;> [left; right] <;> omega
        simp [uTrunc, hbox, hbdy i j hbox.1 hbox.2 hbd]
      · simp [uTrunc, hbox]
    simp [d, hu0, hfd0]
  have hd_pde : ∀ r ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M),
      NumericalAnalysis.discreteLaplacian5 d r = 0 := by
    intro ⟨i, j⟩ hij
    rw [mem_discreteGridSupport_squareDomain hL hM] at hij
    obtain ⟨hi1, hi2⟩ := abs_lt.mp hij.1
    obtain ⟨hj1, hj2⟩ := abs_lt.mp hij.2
    have hu_eq : NumericalAnalysis.discreteLaplacian5 uTrunc (i, j) =
        NumericalAnalysis.discreteLaplacian5 u (i, j) := by
      simp only [NumericalAnalysis.discreteLaplacian5_def,
        hbox_eq i j (by omega) (by omega) (by omega) (by omega),
        hbox_eq (i + 1) j (by omega) (by omega) (by omega) (by omega),
        hbox_eq (i - 1) j (by omega) (by omega) (by omega) (by omega),
        hbox_eq i (j + 1) (by omega) (by omega) (by omega) (by omega),
        hbox_eq i (j - 1) (by omega) (by omega) (by omega) (by omega)]
    have hLu : NumericalAnalysis.discreteLaplacian5 u (i, j) =
        -((μ * q) / (k * h)) * (if (i, j) = (0, 0) then 1 else 0) := by
      have hiso := hpde i j hij.1 hij.2
      rw [isoStencilOp_eq_neg_discreteLaplacian5] at hiso
      apply mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hk hh) hμ))
      rw [hiso]
      split_ifs
      · field_simp [hk, hh, hμ]
      · ring
    change NumericalAnalysis.discreteLaplacian5 (fun r ↦ uTrunc r - fdWellMatrix k h μ q L M r)
      (i, j) = 0
    rw [discreteLaplacian5_sub, hu_eq, hLu,
      fdWellMatrix_discreteLaplacian5_eq hL hM hij.1 hij.2, sub_self]
  have hd0 := discreteLaplacian5_eq_zero_of_support (isBounded_squareDomain L) hΔ hd_supp hd_pde
  intro i j hi hj
  have hij := congrFun hd0 (i, j)
  dsimp only [d, Pi.zero_apply] at hij
  obtain ⟨hi1, hi2⟩ := abs_le.mp hi
  obtain ⟨hj1, hj2⟩ := abs_le.mp hj
  rw [hbox_eq i j hi1 hi2 hj1 hj2] at hij
  linarith

/-- **Existence and uniqueness on `ℤ × ℤ`**: there exists a unique function `u : ℤ × ℤ → ℝ`
supported in `[-M, M]²`, vanishing on the boundary `|i| = M ∨ |j| = M`, and solving the five-point
isotropic Poisson system on the interior `|i| < M ∧ |j| < M`. -/
theorem existsUnique_fdWellMatrix {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    ∃! u : ℤ × ℤ → ℝ,
      (∀ i j : ℤ, ((M : ℤ) ≤ |i| ∨ (M : ℤ) ≤ |j|) → u (i, j) = 0) ∧
      (∀ i j : ℤ, |i| < (M : ℤ) → |j| < (M : ℤ) →
        isoStencilOp k h μ u (i, j) = if (i, j) = (0, 0) then q else 0) := by
  refine ⟨fdWellMatrix k h μ q L M,
    ⟨fun i j hout ↦ fdWellMatrix_eq_zero_of_outside k h μ q hL hM hout,
     fun i j hi hj ↦ fdWellMatrix_solves_a1 hk hh hμ hL hM hi hj⟩, ?_⟩
  intro u ⟨hu_out, hu_pde⟩
  ext ⟨i, j⟩
  by_cases hbox : |i| ≤ (M : ℤ) ∧ |j| ≤ (M : ℤ)
  · refine fdWellMatrix_unique hk hh hμ hL hM (fun i' j' _ _ hbd ↦ ?_) hu_pde i j hbox.1 hbox.2
    exact hu_out i' j' (by rcases hbd with h1 | h2 <;> [left; right] <;> omega)
  · rw [not_and_or, not_le, not_le] at hbox
    have hout : (M : ℤ) ≤ |i| ∨ (M : ℤ) ≤ |j| := by
      rcases hbox with h1 | h2 <;> [left; right] <;> omega
    rw [hu_out i j hout, fdWellMatrix_eq_zero_of_outside k h μ q hL hM hout]

/-- Interior equation and boundary conditions for the `(2M + 1) × (2M + 1)` matrix
`fdWellBlockMatrix`: existence and uniqueness of `P_M`. -/
theorem existsUnique_fdWellBlockMatrix {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    ∃! P : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ,
      (∀ i j : Fin (2 * M + 1),
        (i.1 = 0 ∨ i.1 = 2 * M ∨ j.1 = 0 ∨ j.1 = 2 * M) → P i j = 0) ∧
      (∀ i j : Fin (2 * M + 1),
        ∀ (hi0 : 0 < i.1) (hiM : i.1 < 2 * M) (hj0 : 0 < j.1) (hjM : j.1 < 2 * M),
        (k * h / μ) *
            ((P ⟨i.1 + 1, by omega⟩ j - 2 * P i j + P ⟨i.1 - 1, by omega⟩ j) +
              (P i ⟨j.1 + 1, by omega⟩ - 2 * P i j + P i ⟨j.1 - 1, by omega⟩)) =
          if i.1 = M ∧ j.1 = M then q else 0) := by
  let extU : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ → ℤ × ℤ → ℝ := fun P r ↦
    if hr : -(M : ℤ) ≤ r.1 ∧ r.1 ≤ (M : ℤ) ∧ -(M : ℤ) ≤ r.2 ∧ r.2 ≤ (M : ℤ) then
      P ⟨(r.1 + M).toNat, by omega⟩ ⟨(r.2 + M).toNat, by omega⟩
    else 0
  have hext_apply : ∀ (P : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ)
      (i j : Fin (2 * M + 1)), extU P ((i : ℤ) - M, (j : ℤ) - M) = P i j := by
    intro P i j
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hbox : -(M : ℤ) ≤ (i : ℤ) - M ∧ (i : ℤ) - M ≤ (M : ℤ) ∧
        -(M : ℤ) ≤ (j : ℤ) - M ∧ (j : ℤ) - M ≤ (M : ℤ) := by omega
    simp only [extU, hbox, and_self, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  refine ⟨fdWellBlockMatrix k h μ q L M, ⟨?_, ?_⟩, ?_⟩
  · intro i j hbd
    have hi_lt := i.isLt; have hj_lt := j.isLt
    rw [fdWellBlockMatrix_apply]
    refine fdWellMatrix_eq_zero_of_outside k h μ q hL hM ?_
    rcases hbd with h0 | h2M | h0 | h2M
    · left; rw [h0]; simp
    · left; rw [h2M, le_abs]; left; omega
    · right; rw [h0]; simp
    · right; rw [h2M, le_abs]; left; omega
  · intro i j hi0 hiM hj0 hjM
    simp only [fdWellBlockMatrix_apply]
    have hi_abs : |(i : ℤ) - M| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hj_abs : |(j : ℤ) - M| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hsol := fdWellMatrix_solves_a1 hk hh hμ hL hM (q := q) hi_abs hj_abs
    have h00 : (((i : ℤ) - M, (j : ℤ) - M) = (0, 0)) ↔ (i.1 = M ∧ j.1 = M) := by
      simp only [Prod.mk.injEq]; omega
    rw [show (((⟨i.1 + 1, by omega⟩ : Fin (2 * M + 1)) : ℤ) - M) = ((i : ℤ) - M) + 1 by
          simp; omega,
        show (((⟨i.1 - 1, by omega⟩ : Fin (2 * M + 1)) : ℤ) - M) = ((i : ℤ) - M) - 1 by
          simp; omega,
        show (((⟨j.1 + 1, by omega⟩ : Fin (2 * M + 1)) : ℤ) - M) = ((j : ℤ) - M) + 1 by
          simp; omega,
        show (((⟨j.1 - 1, by omega⟩ : Fin (2 * M + 1)) : ℤ) - M) = ((j : ℤ) - M) - 1 by
          simp; omega, hsol]
    simp only [h00]
  · intro P ⟨hPbdy, hPpde⟩
    have hu_eq : ∀ i j : ℤ, |i| ≤ (M : ℤ) → |j| ≤ (M : ℤ) →
        extU P (i, j) = fdWellMatrix k h μ q L M (i, j) := by
      refine fdWellMatrix_unique hk hh hμ hL hM ?_ ?_
      · intro i j hi hj hbd
        obtain ⟨hi1, hi2⟩ := abs_le.mp hi; obtain ⟨hj1, hj2⟩ := abs_le.mp hj
        simp only [extU, hi1, hi2, hj1, hj2, and_self, ↓reduceDIte]
        apply hPbdy
        have hbd_fin : ∀ x : ℤ, -(M : ℤ) ≤ x → x ≤ (M : ℤ) → |x| = (M : ℤ) →
            (x + M).toNat = 0 ∨ (x + M).toNat = 2 * M := fun x hx1 hx2 hax ↦ by
          rcases abs_eq (Nat.cast_nonneg M) |>.mp hax with h | h <;> [right; left] <;> omega
        rcases hbd with h1 | h2
        · rcases hbd_fin i hi1 hi2 h1 with ha | ha
          · left; exact ha
          · right; left; exact ha
        · rcases hbd_fin j hj1 hj2 h2 with hb | hb
          · right; right; left; exact hb
          · right; right; right; exact hb
      · intro i j hi hj
        obtain ⟨hi1, hi2⟩ := abs_lt.mp hi; obtain ⟨hj1, hj2⟩ := abs_lt.mp hj
        have hpde' := hPpde ⟨(i + M).toNat, by omega⟩ ⟨(j + M).toNat, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        dsimp only at hpde'
        have hbox (a b : ℤ) (ha1 : -(M : ℤ) ≤ a) (ha2 : a ≤ (M : ℤ))
            (hb1 : -(M : ℤ) ≤ b) (hb2 : b ≤ (M : ℤ)) :
            extU P (a, b) = P ⟨(a + M).toNat, by omega⟩ ⟨(b + M).toNat, by omega⟩ := by
          simp only [extU, ha1, ha2, hb1, hb2, and_self, ↓reduceDIte]
        rw [isoStencilOp_def, diffX2_def, diffY2_def,
          hbox i j (by omega) (by omega) (by omega) (by omega),
          hbox (i + 1) j (by omega) (by omega) (by omega) (by omega),
          hbox (i - 1) j (by omega) (by omega) (by omega) (by omega),
          hbox i (j + 1) (by omega) (by omega) (by omega) (by omega),
          hbox i (j - 1) (by omega) (by omega) (by omega) (by omega),
          ← show (⟨(i + M).toNat + 1, by omega⟩ : Fin (2 * M + 1)) =
            ⟨(i + 1 + M).toNat, by omega⟩ from Fin.ext (by dsimp; omega),
          ← show (⟨(i + M).toNat - 1, by omega⟩ : Fin (2 * M + 1)) =
            ⟨(i - 1 + M).toNat, by omega⟩ from Fin.ext (by dsimp; omega),
          ← show (⟨(j + M).toNat + 1, by omega⟩ : Fin (2 * M + 1)) =
            ⟨(j + 1 + M).toNat, by omega⟩ from Fin.ext (by dsimp; omega),
          ← show (⟨(j + M).toNat - 1, by omega⟩ : Fin (2 * M + 1)) =
            ⟨(j - 1 + M).toNat, by omega⟩ from Fin.ext (by dsimp; omega),
          hpde']
        simp only [show (((i + M).toNat = M ∧ (j + M).toNat = M) ↔ (i, j) = (0, 0)) by
          simp only [Prod.mk.injEq]; omega]
    ext i j
    have hi_lt := i.isLt; have hj_lt := j.isLt
    rw [fdWellBlockMatrix_apply, ← hext_apply P i j]
    exact hu_eq ((i : ℤ) - M) ((j : ℤ) - M) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)

/-- Linearity of `fdWellMatrix` in the production rate `q` (additivity). -/
theorem fdWellMatrix_add_rate (k h μ q₁ q₂ L : ℝ) (M : ℕ) (p : ℤ × ℤ) :
    fdWellMatrix k h μ (q₁ + q₂) L M p =
      fdWellMatrix k h μ q₁ L M p + fdWellMatrix k h μ q₂ L M p := by
  simp only [fdWellMatrix_def]; ring

/-- Linearity of `fdWellMatrix` in the production rate `q` (scalar multiplication). -/
theorem fdWellMatrix_smul_rate (k h μ c q L : ℝ) (M : ℕ) (p : ℤ × ℤ) :
    fdWellMatrix k h μ (c * q) L M p = c * fdWellMatrix k h μ q L M p := by
  simp only [fdWellMatrix_def]; ring

/-- Under `0 < k, h, μ` and `0 ≤ q` (production), `fdWellMatrix` is nonpositive everywhere. -/
theorem fdWellMatrix_nonpos_of_nonneg {k h μ q : ℝ} (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ)
    (hq : 0 ≤ q) (L : ℝ) (M : ℕ) (p : ℤ × ℤ) : fdWellMatrix k h μ q L M p ≤ 0 := by
  rw [fdWellMatrix_def]
  have hG := NumericalAnalysis.discretePlanarGreen_nonneg (squareDomain L) (L / M) p
  have hfac : 0 ≤ (μ * q) / (k * h) := by positivity
  nlinarith

/-- Under `0 < k, h, μ, q, L` and `0 < M`, `fdWellMatrix k h μ q L M (0, 0) < 0`. -/
theorem fdWellMatrix_zero_neg_of_pos {k h μ q L : ℝ} (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ)
    (hq : 0 < q) (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    fdWellMatrix k h μ q L M (0, 0) < 0 := by
  rw [fdWellMatrix_def]
  have hΔ : 0 < L / (M : ℝ) := div_pos hL (Nat.cast_pos.mpr hM)
  have hG := NumericalAnalysis.discretePlanarGreen_zero_pos (isBounded_squareDomain L)
    (zero_mem_squareDomain hL) hΔ
  have hfac : 0 < (μ * q) / (k * h) := by positivity
  nlinarith

/-! ### 4. Dihedral `D₄` Symmetry, Scale Invariance, and Unconditional Material Balance -/

private lemma discretePlanarGreen_squareDomain_symm (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (T : ℤ × ℤ → ℤ × ℤ) (hT_zero : ∀ r, T r = (0, 0) ↔ r = (0, 0))
    (hT_mem : ∀ r, r ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) Δ ↔
      T r ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) Δ)
    (hT_lap : ∀ (v : ℤ × ℤ → ℝ) (r : ℤ × ℤ),
      NumericalAnalysis.discreteLaplacian5 (fun s ↦ v (T s)) r =
        NumericalAnalysis.discreteLaplacian5 v (T r))
    (p : ℤ × ℤ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (T p) =
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ p := by
  let G := NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ
  have hsupp : ∀ r ∉ NumericalAnalysis.discreteGridSupport (squareDomain L) Δ, G (T r) = 0 :=
    fun r hr ↦ NumericalAnalysis.discretePlanarGreen_eq_zero_of_notMem (mt (hT_mem r).mpr hr)
  have hpde : ∀ r ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) Δ,
      NumericalAnalysis.discreteLaplacian5 (fun s ↦ G (T s)) r =
        if r = (0, 0) then 1 else 0 := fun r hr ↦ by
    rw [hT_lap G r,
      NumericalAnalysis.discretePlanarGreen_eq (isBounded_squareDomain L) hΔ ((hT_mem r).mp hr)]
    simp only [hT_zero]
  exact congrFun
    (NumericalAnalysis.discretePlanarGreen_unique (isBounded_squareDomain L) hΔ hsupp hpde) p

/-- Reflection symmetry across the `y`-axis: `G_{Ω₀,Δ}(-i, j) = G_{Ω₀,Δ}(i, j)`. -/
theorem discretePlanarGreen_squareDomain_neg_fst (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (i j : ℤ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-i, j) =
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (i, j) := by
  refine discretePlanarGreen_squareDomain_symm L hΔ (fun r ↦ (-r.1, r.2))
    (fun ⟨_, _⟩ ↦ by simp)
    (fun ⟨_, _⟩ ↦ by simp [NumericalAnalysis.mem_discreteGridSupport, mem_squareDomain, abs_neg])
    (fun v ⟨a, b⟩ ↦ by
      simp only [NumericalAnalysis.discreteLaplacian5_def, show -(a + 1) = -a - 1 by ring,
        show -(a - 1) = -a + 1 by ring]
      ring) (i, j)

/-- Reflection symmetry across the `x`-axis: `G_{Ω₀,Δ}(i, -j) = G_{Ω₀,Δ}(i, j)`. -/
theorem discretePlanarGreen_squareDomain_neg_snd (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (i j : ℤ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (i, -j) =
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (i, j) := by
  refine discretePlanarGreen_squareDomain_symm L hΔ (fun r ↦ (r.1, -r.2))
    (fun ⟨_, _⟩ ↦ by simp)
    (fun ⟨_, _⟩ ↦ by simp [NumericalAnalysis.mem_discreteGridSupport, mem_squareDomain, abs_neg])
    (fun v ⟨a, b⟩ ↦ by
      simp only [NumericalAnalysis.discreteLaplacian5_def, show -(b + 1) = -b - 1 by ring,
        show -(b - 1) = -b + 1 by ring]
      ring) (i, j)

/-- Diagonal reflection symmetry: `G_{Ω₀,Δ}(j, i) = G_{Ω₀,Δ}(i, j)`. -/
theorem discretePlanarGreen_squareDomain_swap (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (i j : ℤ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (j, i) =
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (i, j) :=
  discretePlanarGreen_squareDomain_symm L hΔ (fun r ↦ (r.2, r.1))
    (fun ⟨_, _⟩ ↦ by simp [and_comm])
    (fun ⟨_, _⟩ ↦ by simp [NumericalAnalysis.mem_discreteGridSupport, mem_squareDomain, and_comm])
    (fun v ⟨_, _⟩ ↦ by simp only [NumericalAnalysis.discreteLaplacian5_def]; ring) (i, j)

/-- Quarter-turn `90°` rotational symmetry: `G_{Ω₀,Δ}(-j, i) = G_{Ω₀,Δ}(i, j)`. -/
theorem discretePlanarGreen_squareDomain_rot90 (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (i j : ℤ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-j, i) =
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (i, j) := by
  rw [discretePlanarGreen_squareDomain_neg_fst L hΔ j i,
    discretePlanarGreen_squareDomain_swap L hΔ i j]

/-- Four-fold axial symmetry of `discretePlanarGreen (squareDomain L) Δ`: the four axial
neighbors `(1, 0)`, `(-1, 0)`, `(0, 1)`, `(0, -1)` take the same value. -/
theorem discretePlanarGreen_squareDomain_axial_eq (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (1, 0) =
        NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-1, 0) ∧
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-1, 0) =
        NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (0, 1) ∧
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (0, 1) =
        NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (0, -1) := by
  have h1 := (discretePlanarGreen_squareDomain_neg_fst L hΔ 1 0).symm
  have h2 := (discretePlanarGreen_squareDomain_swap L hΔ 0 1).symm
  exact ⟨h1, by rw [← h1, h2], (discretePlanarGreen_squareDomain_neg_snd L hΔ 0 1).symm⟩

/-- Four-fold diagonal symmetry of `discretePlanarGreen (squareDomain L) Δ`: the four diagonal
neighbors `(1, 1)`, `(-1, 1)`, `(-1, -1)`, `(1, -1)` take the same value. -/
theorem discretePlanarGreen_squareDomain_diag_eq (L : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (1, 1) =
        NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-1, 1) ∧
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-1, 1) =
        NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-1, -1) ∧
      NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (-1, -1) =
        NumericalAnalysis.discretePlanarGreen (squareDomain L) Δ (1, -1) :=
  ⟨(discretePlanarGreen_squareDomain_neg_fst L hΔ 1 1).symm,
   (discretePlanarGreen_squareDomain_neg_snd L hΔ (-1) 1).symm,
   discretePlanarGreen_squareDomain_neg_fst L hΔ 1 (-1)⟩

/-- Reflection symmetry of `fdWellMatrix` across the `y`-axis. -/
theorem fdWellMatrix_neg_fst (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    (i j : ℤ) : fdWellMatrix k h μ q L M (-i, j) = fdWellMatrix k h μ q L M (i, j) := by
  simp only [fdWellMatrix_def,
    discretePlanarGreen_squareDomain_neg_fst L (div_pos hL (Nat.cast_pos.mpr hM)) i j]

/-- Reflection symmetry of `fdWellMatrix` across the `x`-axis. -/
theorem fdWellMatrix_neg_snd (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    (i j : ℤ) : fdWellMatrix k h μ q L M (i, -j) = fdWellMatrix k h μ q L M (i, j) := by
  simp only [fdWellMatrix_def,
    discretePlanarGreen_squareDomain_neg_snd L (div_pos hL (Nat.cast_pos.mpr hM)) i j]

/-- Diagonal reflection symmetry of `fdWellMatrix`. -/
theorem fdWellMatrix_swap (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M) (i j : ℤ) :
    fdWellMatrix k h μ q L M (j, i) = fdWellMatrix k h μ q L M (i, j) := by
  simp only [fdWellMatrix_def,
    discretePlanarGreen_squareDomain_swap L (div_pos hL (Nat.cast_pos.mpr hM)) i j]

/-- Quarter-turn `90°` rotational symmetry of `fdWellMatrix`. -/
theorem fdWellMatrix_rot90 (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M) (i j : ℤ) :
    fdWellMatrix k h μ q L M (-j, i) = fdWellMatrix k h μ q L M (i, j) := by
  simp only [fdWellMatrix_def,
    discretePlanarGreen_squareDomain_rot90 L (div_pos hL (Nat.cast_pos.mpr hM)) i j]

/-- Unconditional four-fold axial symmetry of `fdWellMatrix` at `(±1, 0), (0, ±1)`. -/
theorem fdWellMatrix_axial_eq (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    fdWellMatrix k h μ q L M (1, 0) = fdWellMatrix k h μ q L M (-1, 0) ∧
      fdWellMatrix k h μ q L M (-1, 0) = fdWellMatrix k h μ q L M (0, 1) ∧
      fdWellMatrix k h μ q L M (0, 1) = fdWellMatrix k h μ q L M (0, -1) := by
  obtain ⟨h1, h2, h3⟩ :=
    discretePlanarGreen_squareDomain_axial_eq L (div_pos hL (Nat.cast_pos.mpr hM))
  simp only [fdWellMatrix_def, h1, h2, h3, and_self]

/-- Unconditional four-fold diagonal symmetry of `fdWellMatrix` at `(±1, ±1)`. -/
theorem fdWellMatrix_diag_eq (k h μ q : ℝ) {L : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    fdWellMatrix k h μ q L M (1, 1) = fdWellMatrix k h μ q L M (-1, 1) ∧
      fdWellMatrix k h μ q L M (-1, 1) = fdWellMatrix k h μ q L M (-1, -1) ∧
      fdWellMatrix k h μ q L M (-1, -1) = fdWellMatrix k h μ q L M (1, -1) := by
  obtain ⟨h1, h2, h3⟩ :=
    discretePlanarGreen_squareDomain_diag_eq L (div_pos hL (Nat.cast_pos.mpr hM))
  simp only [fdWellMatrix_def, h1, h2, h3, and_self]

/-- **Unconditional Peaceman material balance identity for `fdWellMatrix`**: without imposing
any external symmetry assumption, `D₄` axial symmetry and the five-point equation at `(0, 0)`
yield `p(1, 0) - p(0, 0) = (α / 4) q = (μ / (4 k h)) q` for all `k, h, μ ≠ 0`, `0 < L`,
`0 < M`. -/
theorem fdWellMatrix_material_balance {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    fdWellMatrix k h μ q L M (1, 0) - fdWellMatrix k h μ q L M (0, 0) =
      (peacemanAlpha k h μ / 4) * q := by
  have h0M : |(0 : ℤ)| < (M : ℤ) := by simp [hM]
  have hbal : isoStencilOp k h μ (fdWellMatrix k h μ q L M) (0, 0) = q := by
    have hs := fdWellMatrix_solves_a1 hk hh hμ hL hM (q := q) h0M h0M
    simp only [↓reduceIte] at hs
    exact hs
  exact materialBalance_of_axial_symmetry hk hh hμ (fdWellMatrix_axial_eq k h μ q hL hM) hbal

/-- **Material balance identity on the `(2M + 1) × (2M + 1)` matrix `P_M`**:
`P_M(M+1, M) - P_M(M, M) = (α / 4) q`. -/
theorem fdWellBlockMatrix_material_balance {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    fdWellBlockMatrix k h μ q L M ⟨M + 1, by omega⟩ ⟨M, by omega⟩ -
        fdWellBlockMatrix k h μ q L M ⟨M, by omega⟩ ⟨M, by omega⟩ =
      (peacemanAlpha k h μ / 4) * q := by
  simp only [fdWellBlockMatrix_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self]
  exact fdWellMatrix_material_balance hk hh hμ hL hM

/-- **Domain-size scale invariance of the discrete Green's function**: for any `0 < L₁, L₂` and
`0 < M`, `discretePlanarGreen (squareDomain L₁) (L₁ / M) = discretePlanarGreen (squareDomain L₂)
(L₂ / M)`. -/
theorem discretePlanarGreen_squareDomain_scale {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {M : ℕ} (hM : 0 < M) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L₁) (L₁ / M) =
      NumericalAnalysis.discretePlanarGreen (squareDomain L₂) (L₂ / M) := by
  have hΔ₁ : 0 < L₁ / (M : ℝ) := div_pos hL₁ (Nat.cast_pos.mpr hM)
  have hΔ₂ : 0 < L₂ / (M : ℝ) := div_pos hL₂ (Nat.cast_pos.mpr hM)
  refine NumericalAnalysis.discretePlanarGreen_unique (isBounded_squareDomain L₂) hΔ₂
    (fun p hp ↦ NumericalAnalysis.discretePlanarGreen_eq_zero_of_notMem <| by
      simpa [mem_discreteGridSupport_squareDomain hL₁ hM,
        mem_discreteGridSupport_squareDomain hL₂ hM] using hp)
    (fun p hp ↦ NumericalAnalysis.discretePlanarGreen_eq (isBounded_squareDomain L₁) hΔ₁ <| by
      simpa [mem_discreteGridSupport_squareDomain hL₁ hM,
        mem_discreteGridSupport_squareDomain hL₂ hM] using hp)

/-- Domain-size scale invariance of `fdWellMatrix` for fixed `M > 0`. -/
theorem fdWellMatrix_scale_invariant (k h μ q : ℝ) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {M : ℕ} (hM : 0 < M) :
    fdWellMatrix k h μ q L₁ M = fdWellMatrix k h μ q L₂ M := by
  ext p; simp only [fdWellMatrix_def, discretePlanarGreen_squareDomain_scale hL₁ hL₂ hM]

/-- For `M ≥ 2`, `0 < L`, and `0 < k, h, μ, q`, the axial neighbor pressure
`fdWellMatrix k h μ q L M (1, 0)` is strictly negative. -/
theorem fdWellMatrix_axial_neg_of_pos {k h μ q L : ℝ} (hk : 0 < k) (hh : 0 < h) (hμ : 0 < μ)
    (hq : 0 < q) (hL : 0 < L) {M : ℕ} (hM : 2 ≤ M) :
    fdWellMatrix k h μ q L M (1, 0) < 0 := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hΔ : 0 < L / (M : ℝ) := div_pos hL (Nat.cast_pos.mpr hM_pos)
  have h10_mem : (1, 0) ∈ NumericalAnalysis.discreteGridSupport (squareDomain L) (L / M) := by
    rw [mem_discreteGridSupport_squareDomain hL hM_pos]; simp only [abs_one, abs_zero]; omega
  have hG00 := NumericalAnalysis.discretePlanarGreen_zero_pos (isBounded_squareDomain L)
    (zero_mem_squareDomain hL) hΔ
  have hG_eq := NumericalAnalysis.discretePlanarGreen_eq (isBounded_squareDomain L) hΔ h10_mem
  rw [NumericalAnalysis.discreteLaplacian5_def] at hG_eq; norm_num at hG_eq
  have hnn1 := NumericalAnalysis.discretePlanarGreen_nonneg (squareDomain L) (L / M) (2, 0)
  have hnn2 := NumericalAnalysis.discretePlanarGreen_nonneg (squareDomain L) (L / M) (1, 1)
  have hnn3 := NumericalAnalysis.discretePlanarGreen_nonneg (squareDomain L) (L / M) (1, -1)
  have hG10_pos : 0 < NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / M) (1, 0) := by
    linarith
  rw [fdWellMatrix_def]
  have hfac : 0 < (μ * q) / (k * h) := by positivity
  nlinarith

/-! ### 5. Exact Base-Case Witnesses (`M = 1` and `M = 2`) -/

/-- **`M = 1` exact lattice witness**: on the single-interior-point grid (`M = 1`, `0 < L`),
`G_{Ω₀,L}(0, 0) = 1 / 4`, `p₀ = -(α / 4) q`, `p₁ = 0`, and `p₁ - p₀ = (α / 4) q`. -/
theorem fdWellMatrix_m1_witness {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) :
    NumericalAnalysis.discretePlanarGreen (squareDomain L) L (0, 0) = 1 / 4 ∧
      fdWellMatrix k h μ q L 1 (0, 0) = -(peacemanAlpha k h μ / 4) * q ∧
      fdWellMatrix k h μ q L 1 (1, 0) = 0 ∧
      fdWellMatrix k h μ q L 1 (1, 0) - fdWellMatrix k h μ q L 1 (0, 0) =
        (peacemanAlpha k h μ / 4) * q := by
  have h10 : fdWellMatrix k h μ q L 1 (1, 0) = 0 :=
    (fdWellMatrix_boundary_eq_zero k h μ q hL one_pos 0 0).2.1
  have hbal := fdWellMatrix_material_balance hk hh hμ hL one_pos (q := q)
  have hp0 : fdWellMatrix k h μ q L 1 (0, 0) = -(peacemanAlpha k h μ / 4) * q := by
    rw [h10] at hbal; linarith
  have hG00 : NumericalAnalysis.discretePlanarGreen (squareDomain L) L (0, 0) = 1 / 4 := by
    have hbal1 := fdWellMatrix_material_balance one_ne_zero one_ne_zero one_ne_zero hL one_pos
      (q := 1)
    have h10_1 : fdWellMatrix 1 1 1 1 L 1 (1, 0) = 0 :=
      (fdWellMatrix_boundary_eq_zero 1 1 1 1 hL one_pos 0 0).2.1
    rw [h10_1, fdWellMatrix_def] at hbal1
    simp only [Nat.cast_one, div_one, peacemanAlpha_def] at hbal1
    norm_num at hbal1; linarith
  exact ⟨hG00, hp0, h10, hbal⟩

/-- **`M = 2` exact lattice witness**: via `NumericalAnalysis.discretePlanarGreen_unitSquareTwo`
and domain-scale invariance, for every `0 < L` (in particular `L = 2, Δ = 1`),
`p(0, 0) = -(3 / 8) α q`, axial `p(1, 0) = -(1 / 8) α q`, diagonal `p(1, 1) = -(1 / 16) α q`,
`p(1, 0) - p(0, 0) = (α / 4) q`, and `p(1, 1) - p(0, 0) = (5 / 16) α q`, which differs from
`(α / 4) q` whenever `q ≠ 0` and `k, h, μ ≠ 0`. -/
theorem fdWellMatrix_m2_witness {k h μ q L : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hL : 0 < L) :
    fdWellMatrix k h μ q L 2 (0, 0) = -(3 / 8) * (peacemanAlpha k h μ * q) ∧
      fdWellMatrix k h μ q L 2 (1, 0) = -(1 / 8) * (peacemanAlpha k h μ * q) ∧
      fdWellMatrix k h μ q L 2 (1, 1) = -(1 / 16) * (peacemanAlpha k h μ * q) ∧
      fdWellMatrix k h μ q L 2 (1, 0) - fdWellMatrix k h μ q L 2 (0, 0) =
        (peacemanAlpha k h μ / 4) * q ∧
      fdWellMatrix k h μ q L 2 (1, 1) - fdWellMatrix k h μ q L 2 (0, 0) =
        (5 / 16) * (peacemanAlpha k h μ * q) ∧
      (q ≠ 0 → fdWellMatrix k h μ q L 2 (1, 1) ≠ fdWellMatrix k h μ q L 2 (1, 0) ∧
        fdWellMatrix k h μ q L 2 (1, 1) - fdWellMatrix k h μ q L 2 (0, 0) ≠
          (peacemanAlpha k h μ / 4) * q) := by
  obtain ⟨hG00, hG10, hG11, _⟩ := NumericalAnalysis.discretePlanarGreen_unitSquareTwo
  have hscale : NumericalAnalysis.discretePlanarGreen (squareDomain L) (L / (2 : ℕ)) =
      NumericalAnalysis.discretePlanarGreen (squareDomain 2) 1 := by
    have hs := discretePlanarGreen_squareDomain_scale hL (by norm_num : (0 : ℝ) < 2)
      (M := 2) (by norm_num)
    simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0)] using hs
  have hU_eq : squareDomain 2 = {z : ℂ | |z.re| < 2 ∧ |z.im| < 2} := rfl
  rw [← hU_eq] at hG00 hG10 hG11
  have hp00 : fdWellMatrix k h μ q L 2 (0, 0) = -(3 / 8) * (peacemanAlpha k h μ * q) := by
    rw [fdWellMatrix_eq_neg_alpha_mul_green, hscale, hG00]; ring
  have hp10 : fdWellMatrix k h μ q L 2 (1, 0) = -(1 / 8) * (peacemanAlpha k h μ * q) := by
    rw [fdWellMatrix_eq_neg_alpha_mul_green, hscale, hG10]; ring
  have hp11 : fdWellMatrix k h μ q L 2 (1, 1) = -(1 / 16) * (peacemanAlpha k h μ * q) := by
    rw [fdWellMatrix_eq_neg_alpha_mul_green, hscale, hG11]; ring
  have hax : fdWellMatrix k h μ q L 2 (1, 0) - fdWellMatrix k h μ q L 2 (0, 0) =
      (peacemanAlpha k h μ / 4) * q := by rw [hp10, hp00]; ring
  have hdiag : fdWellMatrix k h μ q L 2 (1, 1) - fdWellMatrix k h μ q L 2 (0, 0) =
      (5 / 16) * (peacemanAlpha k h μ * q) := by rw [hp11, hp00]; ring
  refine ⟨hp00, hp10, hp11, hax, hdiag, fun hq ↦ ?_⟩
  have hαq : peacemanAlpha k h μ * q ≠ 0 := by
    rw [peacemanAlpha_def]; exact mul_ne_zero (div_ne_zero hμ (mul_ne_zero hk hh)) hq
  exact ⟨fun heq ↦ hαq (by rw [hp11, hp10] at heq; linarith),
    fun heq ↦ hαq (by rw [hdiag] at heq; linarith)⟩

end Papers.arxiv_2203_10140

end

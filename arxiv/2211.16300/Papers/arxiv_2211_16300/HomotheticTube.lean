module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2211_16300.Identification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homothetic State Tubes, Vertex-Polytope Scaling, and Farkas Duality

This module formalizes the homothetic tube (HT) parameterization, vertex-polytope scaling
properties, dual linear programming reformulations, and Farkas strong duality necessity from
Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith,
*"Dual adaptive MPC using an exact set-membership reformulation"* (`arXiv:2211.16300v1`),
covering Section 3.3.1 (Homothetic tubes, Equations (14)–(17) and Proposition 1), Section 3.4(a)
(Homothetic terminal invariant set, Proposition 3(a), Equation (24)), and Section 4.2.1
(Homothetic predicted state tube, Corollary 1.1, Equations (33)–(34)).

## Main declarations

* `Papers.arxiv_2211_16300.homotheticTubeSet`,
  `Papers.arxiv_2211_16300.homotheticPolyhedralSet`: Minkowski-sum and hyperplane representations
  $\{z\} \oplus \alpha \mathbb{X}_0$ and $\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$
  (Equations (14)–(15)), convexity, closedness, and compactness/boundedness from a bounded base.
* `Papers.arxiv_2211_16300.htVertexState`,
  `Papers.arxiv_2211_16300.IsHTBasePolytope`: exact base polytope specification
  $\mathbb{X}_0^H = \{x \mid H_x x \le \mathbf{1}\} = \mathrm{co}\{x^1, \dots, x^q\}$
  (Equation (15)), `Convex.IsPolytope`, compactness, boundedness, $q > 0$, and the full
  nonnegative scaling theorem
  `Papers.arxiv_2211_16300.IsHTBasePolytope.homotheticPolyhedralSet_eq_convexHull`.
* `Papers.arxiv_2211_16300.htVertexInput`,
  `Papers.arxiv_2211_16300.htVertexD`,
  `Papers.arxiv_2211_16300.htVertexResidual`,
  `Papers.arxiv_2211_16300.IsSupportBoundF`,
  `Papers.arxiv_2211_16300.IsSupportBoundW`: vertex state/input evaluations, regressor and
  nominal residual quantities, and offline support bounds $\bar{f}, \bar{w}$ (Equation (16)).
* `Papers.arxiv_2211_16300.SatisfiesHTRSTConstraints`,
  `Papers.arxiv_2211_16300.ht_step_propagation_of_dual`,
  `Papers.arxiv_2211_16300.ht_rst_sound`: **Proposition 1** (`Pr:HT_RST`, Equations
  (17a)–(17d)).
* `Papers.arxiv_2211_16300.exists_ht_dual_of_vertex_ineq`,
  `Papers.arxiv_2211_16300.ht_vertex_ineq_iff_exists_dual`,
  `Papers.arxiv_2211_16300.ht_vertex_propagation_iff_exists_dual`,
  `Papers.arxiv_2211_16300.ht_step_propagation_iff_exists_dual`: Farkas strong duality
  necessity and iff characterizations for Proposition 1.
* `Papers.arxiv_2211_16300.SatisfiesHTTerminalConstraints`,
  `Papers.arxiv_2211_16300.ht_terminal_sound`: **Proposition 3(a)** (`Prop:TerminalConditions`,
  Equation (24)).
* `Papers.arxiv_2211_16300.SatisfiesHTPSTConstraints`,
  `Papers.arxiv_2211_16300.ht_pst_sound`: **Corollary 1.1** (Equations (33)–(34)).

## Source correspondence

* Section 3.3.1, `eq:HT_Parameterization` (Equation (14)) & Equation (15):
  `homotheticTubeSet`, `homotheticPolyhedralSet`, `homotheticTubeSet_subset_polyhedral`,
  `homotheticTubeSet_eq_polyhedral_of_pos`, `htVertexState`, `IsHTBasePolytope`,
  `IsHTBasePolytope.homotheticPolyhedralSet_eq_convexHull`.
* Section 3.3.1, `eq:x_jlk` (Equation (16)):
  `htVertexInput`, `htVertexD`, `htVertexResidual`, `IsSupportBoundF`, `supportBoundF_smul_le`,
  `IsSupportBoundW`.
* Section 3.3.1, Proposition 1 (`Pr:HT_RST`, `eq:HT_RST`, Equations (17a)–(17d)) and Farkas
  duality (`main_ESM.tex:250`):
  `SatisfiesHTRSTConstraints`, `ht_step_propagation_of_dual`, `ht_rst_sound`,
  `exists_ht_dual_of_vertex_ineq`, `ht_vertex_ineq_iff_exists_dual`,
  `ht_vertex_propagation_iff_exists_dual`, `ht_step_propagation_iff_exists_dual`.
* Section 3.4, Proposition 3(a) (`Prop:TerminalConditions`, `eq:HT_TermCond`, Equation (24)):
  `SatisfiesHTTerminalConstraints`, `ht_terminal_sound`.
* Section 4.2.1, Corollary 1.1 (`eq:HT_PST_Parameterization`, `eq:HT_PST_propagation`,
  Equations (33)–(34)):
  `SatisfiesHTPSTConstraints`, `ht_pst_sound`.

## Formalization notes

None.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2211_16300

/-! ### Section 3.3.1: Homothetic Tube Sets and Base Polytope Geometry (Equations (14)–(15)) -/

/-- The Minkowski-sum homothetic tube cross-section
$\mathbb{X}_{l|k}^H = \{z\} \oplus \alpha \mathbb{X}_0 = \{z + \alpha y \mid y \in \mathbb{X}_0\}$
(Equation (14), `eq:HT_Parameterization`). -/
def homotheticTubeSet {n : ℕ} (X₀ : Set (Fin n → ℝ)) (z : Fin n → ℝ) (α : ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ y ∈ X₀, x = z + α • y}

/-- Definitional unfolding of `homotheticTubeSet`. -/
theorem homotheticTubeSet_def {n : ℕ} (X₀ : Set (Fin n → ℝ)) (z : Fin n → ℝ) (α : ℝ) :
    homotheticTubeSet X₀ z α = {x | ∃ y ∈ X₀, x = z + α • y} := by
  rfl

/-- Membership criterion for `homotheticTubeSet`. -/
@[simp, grind =]
theorem mem_homotheticTubeSet_iff {n : ℕ} (X₀ : Set (Fin n → ℝ))
    (z : Fin n → ℝ) (α : ℝ) (x : Fin n → ℝ) :
    x ∈ homotheticTubeSet X₀ z α ↔ ∃ y ∈ X₀, x = z + α • y := by
  rfl

/-- Hyperplane representation of the homothetic tube cross-section
$\{x \in \mathbb{R}^n \mid H_x (x - z) \le \alpha \mathbf{1}\}$ associated with the base polytope
$\mathbb{X}_0^H = H_x.\mathrm{halfspacePolyhedron}\ \mathbf{1}$ (Equations (14)–(15)). -/
def homotheticPolyhedralSet {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (z : Fin n → ℝ) (α : ℝ) : Set (Fin n → ℝ) :=
  {x | H_x *ᵥ (x - z) ≤ α • onesVec n_x}

/-- Definitional unfolding of `homotheticPolyhedralSet`. -/
theorem homotheticPolyhedralSet_def {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (z : Fin n → ℝ) (α : ℝ) :
    homotheticPolyhedralSet H_x z α = {x | H_x *ᵥ (x - z) ≤ α • onesVec n_x} := by
  rfl

/-- Membership criterion for `homotheticPolyhedralSet`. -/
@[simp, grind =]
theorem mem_homotheticPolyhedralSet_iff {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (z : Fin n → ℝ) (α : ℝ) (x : Fin n → ℝ) :
    x ∈ homotheticPolyhedralSet H_x z α ↔ H_x *ᵥ (x - z) ≤ α • onesVec n_x := by
  rfl

/-- Shifted half-space polyhedron membership criterion for `homotheticPolyhedralSet`. -/
theorem mem_homotheticPolyhedralSet_iff_sub_mem {n n_x : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (z : Fin n → ℝ) (α : ℝ) (x : Fin n → ℝ) :
    x ∈ homotheticPolyhedralSet H_x z α ↔
      x - z ∈ H_x.halfspacePolyhedron (α • onesVec n_x) := by
  rw [mem_homotheticPolyhedralSet_iff, Matrix.mem_halfspacePolyhedron_iff]

/-- Expression of `homotheticPolyhedralSet H_x z α` as the vector translate of
`H_x.halfspacePolyhedron (α • onesVec n_x)` by `z`. -/
theorem homotheticPolyhedralSet_eq_vadd_halfspacePolyhedron {n n_x : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (z : Fin n → ℝ) (α : ℝ) :
    homotheticPolyhedralSet H_x z α = z +ᵥ H_x.halfspacePolyhedron (α • onesVec n_x) := by
  ext x
  rw [mem_homotheticPolyhedralSet_iff_sub_mem, Set.mem_vadd_set]
  constructor
  · intro hx
    exact ⟨x - z, hx, add_sub_cancel z x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_left] using hy

/-- At center `0` and scale `1`, `homotheticPolyhedralSet` equals the base half-space polyhedron
$H_x.\mathrm{halfspacePolyhedron}\ \mathbf{1}$. -/
theorem homotheticPolyhedralSet_zero_one {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ) :
    homotheticPolyhedralSet H_x 0 1 = H_x.halfspacePolyhedron (onesVec n_x) := by
  ext x
  simp [mem_homotheticPolyhedralSet_iff, Matrix.mem_halfspacePolyhedron_iff]

/-- The origin belongs to the base half-space polyhedron $\{x \mid H_x x \le \mathbf{1}\}$. -/
theorem zero_mem_basePolyhedron {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ H_x.halfspacePolyhedron (onesVec n_x) := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Matrix.mulVec_zero]
  intro i
  simp [onesVec_apply]

/-- Every homothetic polyhedral set $\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ is convex. -/
theorem homotheticPolyhedralSet_convex {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (z : Fin n → ℝ) (α : ℝ) :
    Convex ℝ (homotheticPolyhedralSet H_x z α) := by
  rw [homotheticPolyhedralSet_eq_vadd_halfspacePolyhedron]
  exact (H_x.convex_halfspacePolyhedron (α • onesVec n_x)).vadd z

/-- Every homothetic polyhedral set $\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ is closed. -/
theorem isClosed_homotheticPolyhedralSet {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (z : Fin n → ℝ) (α : ℝ) :
    IsClosed (homotheticPolyhedralSet H_x z α) := by
  have heq :
      homotheticPolyhedralSet H_x z α =
        (fun x : Fin n → ℝ ↦ x - z) ⁻¹' H_x.halfspacePolyhedron (α • onesVec n_x) := by
    ext x
    exact mem_homotheticPolyhedralSet_iff_sub_mem H_x z α x
  rw [heq]
  exact (H_x.isClosed_halfspacePolyhedron (α • onesVec n_x)).preimage
    (continuous_id.sub continuous_const)

/-- For $\alpha \ge 0$, the Minkowski-sum homothetic tube set $\{z\} \oplus \alpha \mathbb{X}_0^H$
is contained in $\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$. -/
theorem homotheticTubeSet_subset_polyhedral {n n_x : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    homotheticTubeSet (H_x.halfspacePolyhedron (onesVec n_x)) z α ⊆
      homotheticPolyhedralSet H_x z α := by
  rintro x ⟨y, hy, rfl⟩ i
  rw [add_sub_cancel_left, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply]
  exact smul_le_smul_of_nonneg_left (hy i) hα

/-- For $\alpha > 0$, the Minkowski-sum homothetic tube set $\{z\} \oplus \alpha \mathbb{X}_0^H$
coincides with $\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$. -/
theorem homotheticTubeSet_eq_polyhedral_of_pos {n n_x : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (z : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    homotheticTubeSet (H_x.halfspacePolyhedron (onesVec n_x)) z α =
      homotheticPolyhedralSet H_x z α := by
  apply Set.Subset.antisymm (homotheticTubeSet_subset_polyhedral H_x z (le_of_lt hα))
  intro x hx
  refine ⟨α⁻¹ • (x - z), fun i ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply]
    have hxi : (H_x *ᵥ (x - z)) i ≤ α := by
      simpa [Pi.smul_apply, smul_eq_mul, onesVec_apply] using hx i
    exact (inv_mul_le_iff₀ hα).mpr (by linarith)
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hα), one_smul, add_sub_cancel]

/-- When the base half-space polyhedron $\mathbb{X}_0^H = H_x.\mathrm{halfspacePolyhedron}\
\mathbf{1}$ is bounded, the zero-scale homothetic set $\{x \mid H_x(x - z) \le 0\}$ collapses to
the singleton $\{z\}$. -/
theorem homotheticPolyhedralSet_zero_eq_singleton_of_isBounded_base {n n_x : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    (hbdd : Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x)))
    (z : Fin n → ℝ) :
    homotheticPolyhedralSet H_x z 0 = {z} := by
  ext x
  constructor
  · intro hx
    rw [mem_homotheticPolyhedralSet_iff, zero_smul] at hx
    have hne : (H_x.halfspacePolyhedron (onesVec n_x)).Nonempty :=
      ⟨0, zero_mem_basePolyhedron H_x⟩
    have hrec : x - z ∈ Set.recessionCone ℝ (H_x.halfspacePolyhedron (onesVec n_x)) := by
      change x - z ∈
        (Set.recessionCone ℝ (H_x.halfspacePolyhedron (onesVec n_x)) : Set (Fin n → ℝ))
      rw [Matrix.recessionCone_halfspacePolyhedron hne, Matrix.mem_halfspacePolyhedron_iff]
      exact hx
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin n → ℝ)
    by_contra hne_z
    have hsub_ne : x - z ≠ 0 := sub_ne_zero.mpr hne_z
    have hnorm_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr hsub_ne
    let t : ℝ := (max R 0 + 1) / ‖x - z‖
    have ht_nonneg : 0 ≤ t := by positivity
    have hmem :
        (0 : Fin n → ℝ) + t • (x - z) ∈ H_x.halfspacePolyhedron (onesVec n_x) :=
      Set.mem_recessionCone.mp hrec 0 (zero_mem_basePolyhedron H_x) t ht_nonneg
    rw [zero_add] at hmem
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_nonneg] at hball
    have hmul : t * ‖x - z‖ = max R 0 + 1 := div_mul_cancel₀ _ hnorm_pos.ne'
    linarith [le_max_left R 0]
  · rintro rfl
    rw [mem_homotheticPolyhedralSet_iff, sub_self, Matrix.mulVec_zero, zero_smul]

/-- Whenever the base half-space polyhedron $H_x.\mathrm{halfspacePolyhedron}\ \mathbf{1}$ is
bounded and $\alpha \ge 0$, every homothetic cross-section
$\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ is compact. -/
theorem homotheticPolyhedralSet_isCompact_of_isBounded_base {n n_x : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    (hbdd : Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x)))
    (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsCompact (homotheticPolyhedralSet H_x z α) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [homotheticPolyhedralSet_zero_eq_singleton_of_isBounded_base hbdd z]
    exact isCompact_singleton
  · rw [← homotheticTubeSet_eq_polyhedral_of_pos H_x z hα_pos]
    have hcomp_base : IsCompact (H_x.halfspacePolyhedron (onesVec n_x)) :=
      Metric.isCompact_of_isClosed_isBounded
        (H_x.isClosed_halfspacePolyhedron (onesVec n_x)) hbdd
    have himg :
        homotheticTubeSet (H_x.halfspacePolyhedron (onesVec n_x)) z α =
          (fun y : Fin n → ℝ ↦ z + α • y) '' H_x.halfspacePolyhedron (onesVec n_x) := by
      ext x
      simp only [mem_homotheticTubeSet_iff, Set.mem_image]
      exact ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, hx.symm⟩, fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, hx.symm⟩⟩
    rw [himg]
    exact hcomp_base.image (continuous_const.add (continuous_const_smul α))

/-- Whenever the base half-space polyhedron $H_x.\mathrm{halfspacePolyhedron}\ \mathbf{1}$ is
bounded and $\alpha \ge 0$, every homothetic cross-section
$\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ is bounded. -/
theorem homotheticPolyhedralSet_isBounded_of_isBounded_base {n n_x : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    (hbdd : Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x)))
    (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Bornology.IsBounded (homotheticPolyhedralSet H_x z α) :=
  (homotheticPolyhedralSet_isCompact_of_isBounded_base hbdd z hα).isBounded

/-- The $j$-th translated and scaled vertex $x_{l|k}^j = z_{l|k} + \alpha_{l|k} x^j$ of a
homothetic tube cross-section (first equation in Equation (16), `eq:x_jlk`). -/
def htVertexState {n q : ℕ} (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (j : Fin q) : Fin n → ℝ :=
  z + α • x_vert j

/-- Definitional unfolding of `htVertexState`. -/
theorem htVertexState_def {n q : ℕ} (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (j : Fin q) :
    htVertexState x_vert z α j = z + α • x_vert j := by
  rfl

/-- Coordinatewise evaluation of `htVertexState`. -/
@[simp, grind =]
theorem htVertexState_apply {n q : ℕ} (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (j : Fin q) (i : Fin n) :
    htVertexState x_vert z α j i = z i + α * x_vert j i := by
  rfl

/-- At zero scale $\alpha = 0$, every vertex state collapses to the center $z$. -/
@[simp]
theorem htVertexState_zero_scale {n q : ℕ} (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (j : Fin q) :
    htVertexState x_vert z 0 j = z := by
  ext i
  simp [htVertexState]

/-- Exact hyperplane-vertex specification of the homothetic tube base polytope
$\mathbb{X}_0^H = \{x \mid H_x x \le \mathbf{1}\} = \mathrm{co}\{x^1, \dots, x^q\}$
(Equation (15)). -/
def IsHTBasePolytope {n n_x q : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) : Prop :=
  H_x.halfspacePolyhedron (onesVec n_x) = convexHull ℝ (Set.range x_vert)

/-- Characterization of `IsHTBasePolytope`. -/
theorem isHTBasePolytope_def {n n_x q : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) :
    IsHTBasePolytope H_x x_vert ↔
      H_x.halfspacePolyhedron (onesVec n_x) = convexHull ℝ (Set.range x_vert) := by
  rfl

namespace IsHTBasePolytope

/-- A homothetic tube base set satisfying `IsHTBasePolytope` is a convex polytope
(`Convex.IsPolytope`). -/
theorem isPolytope {n n_x q : ℕ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} (hbase : IsHTBasePolytope H_x x_vert) :
    Convex.IsPolytope (H_x.halfspacePolyhedron (onesVec n_x)) := by
  rw [isHTBasePolytope_def] at hbase
  rw [hbase]
  have hrange :
      Set.range x_vert = ((Finset.univ.image x_vert : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x
    simp
  rw [hrange]
  exact Convex.isPolytope_convexHull_finset (Finset.univ.image x_vert)

/-- A homothetic tube base set satisfying `IsHTBasePolytope` is compact. -/
theorem isCompact {n n_x q : ℕ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} (hbase : IsHTBasePolytope H_x x_vert) :
    IsCompact (H_x.halfspacePolyhedron (onesVec n_x)) :=
  hbase.isPolytope.isCompact

/-- A homothetic tube base set satisfying `IsHTBasePolytope` is metrically bounded. -/
theorem isBounded {n n_x q : ℕ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} (hbase : IsHTBasePolytope H_x x_vert) :
    Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x)) :=
  hbase.isPolytope.isBounded

/-- Since $0 \in \{x \mid H_x x \le \mathbf{1}\}$, any vertex family `x_vert` witnessing
`IsHTBasePolytope` must have strictly positive cardinality `0 < q`. -/
theorem pos_num_vertices {n n_x q : ℕ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} (hbase : IsHTBasePolytope H_x x_vert) :
    0 < q := by
  rw [isHTBasePolytope_def] at hbase
  have hne_hull : (convexHull ℝ (Set.range x_vert)).Nonempty := by
    rw [← hbase]
    exact ⟨0, zero_mem_basePolyhedron H_x⟩
  obtain ⟨_, j, rfl⟩ := convexHull_nonempty_iff.mp hne_hull
  exact j.pos

/-- **Homothetic Scaling Theorem** (Equations (14)–(15)): for every center $z \in \mathbb{R}^n$
and nonnegative scale $\alpha \ge 0$, the polyhedral cross-section
$\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ equals the convex hull of the translated and scaled
vertices $\{z + \alpha x^j\}_{j=1}^q$. -/
theorem homotheticPolyhedralSet_eq_convexHull {n n_x q : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) {z : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    homotheticPolyhedralSet H_x z α = convexHull ℝ (Set.range (htVertexState x_vert z α)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [homotheticPolyhedralSet_zero_eq_singleton_of_isBounded_base hbase.isBounded z]
    have hq_ne : Nonempty (Fin q) := ⟨⟨0, hbase.pos_num_vertices⟩⟩
    have hrange : Set.range (htVertexState x_vert z 0) = {z} := by
      have hfn : htVertexState x_vert z 0 = fun _ : Fin q ↦ z :=
        funext fun j ↦ htVertexState_zero_scale x_vert z j
      rw [hfn, Set.range_const]
    rw [hrange, convexHull_singleton]
  · rw [← homotheticTubeSet_eq_polyhedral_of_pos H_x z hα_pos]
    let f : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
      (α • LinearMap.id).toAffineMap + AffineMap.const ℝ (Fin n → ℝ) z
    have hf_apply (y : Fin n → ℝ) : f y = z + α • y := by
      simp [f, add_comm]
    have hf_tube :
        homotheticTubeSet (H_x.halfspacePolyhedron (onesVec n_x)) z α =
          f '' H_x.halfspacePolyhedron (onesVec n_x) := by
      ext x
      simp only [mem_homotheticTubeSet_iff, Set.mem_image, hf_apply]
      exact ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, hx.symm⟩, fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, hx.symm⟩⟩
    have hf_verts : f '' Set.range x_vert = Set.range (htVertexState x_vert z α) := by
      ext x
      simp only [Set.mem_image, Set.mem_range, hf_apply]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, by rw [htVertexState_def]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨x_vert j, ⟨j, rfl⟩, by rw [htVertexState_def]⟩
    rw [hf_tube, (isHTBasePolytope_def H_x x_vert).mp hbase, f.image_convexHull, hf_verts]

/-- Under `IsHTBasePolytope`, every homothetic cross-section with $\alpha \ge 0$ is a convex
polytope. -/
theorem isPolytope_homotheticPolyhedralSet {n n_x q : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Convex.IsPolytope (homotheticPolyhedralSet H_x z α) := by
  rw [hbase.homotheticPolyhedralSet_eq_convexHull hα]
  have hrange :
      Set.range (htVertexState x_vert z α) =
        ((Finset.univ.image (htVertexState x_vert z α) :
          Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x
    simp
  rw [hrange]
  exact Convex.isPolytope_convexHull_finset _

/-- Under `IsHTBasePolytope`, every homothetic cross-section with $\alpha \ge 0$ is compact. -/
theorem isCompact_homotheticPolyhedralSet {n n_x q : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsCompact (homotheticPolyhedralSet H_x z α) :=
  (hbase.isPolytope_homotheticPolyhedralSet z hα).isCompact

/-- Under `IsHTBasePolytope`, every homothetic cross-section with $\alpha \ge 0$ is bounded. -/
theorem isBounded_homotheticPolyhedralSet {n n_x q : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    Bornology.IsBounded (homotheticPolyhedralSet H_x z α) :=
  (hbase.isPolytope_homotheticPolyhedralSet z hα).isBounded

end IsHTBasePolytope

/-! ### Vertex Evaluations, Support Bounds, and Proposition 1 (Equations (16)–(17)) -/

/-- The tube control input $u_{l|k}^j = K(x_{l|k}^j - r_{k+l}) + v_{l|k}$ evaluated at the $j$-th
homothetic tube vertex $x_{l|k}^j$ (second equation in Equation (16), `eq:x_jlk`). -/
def htVertexInput {n m q : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (z : Fin n → ℝ) (α : ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (j : Fin q) : Fin m → ℝ :=
  tubeControlLaw K r_l v_l (htVertexState x_vert z α j)

/-- Definitional unfolding of `htVertexInput`. -/
theorem htVertexInput_def {n m q : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (z : Fin n → ℝ) (α : ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (j : Fin q) :
    htVertexInput K x_vert z α r_l v_l j =
      tubeControlLaw K r_l v_l (htVertexState x_vert z α j) := by
  rfl

/-- Coordinatewise evaluation of `htVertexInput`. -/
@[simp, grind =]
theorem htVertexInput_apply {n m q : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (z : Fin n → ℝ) (α : ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (j : Fin q) (i : Fin m) :
    htVertexInput K x_vert z α r_l v_l j i =
      (K *ᵥ (htVertexState x_vert z α j - r_l)) i + v_l i := by
  rw [htVertexInput_def, tubeControlLaw_apply]

/-- The regressor matrix $D_{l|k}^j = D(x_{l|k}^j, u_{l|k}^j)$ evaluated at the $j$-th homothetic
tube vertex state-input pair $(x_{l|k}^j, u_{l|k}^j)$ (third equation in Equation (16),
`eq:x_jlk`). -/
def htVertexD {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_l : Fin n → ℝ) (v_l : Fin m → ℝ)
    (j : Fin q) : Matrix (Fin n) (Fin p) ℝ :=
  sys.regressorD (htVertexState x_vert z α j) (htVertexInput K x_vert z α r_l v_l j)

/-- Definitional unfolding of `htVertexD`. -/
theorem htVertexD_def {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (j : Fin q) :
    htVertexD sys K x_vert z α r_l v_l j =
      sys.regressorD (htVertexState x_vert z α j) (htVertexInput K x_vert z α r_l v_l j) := by
  rfl

/-- Entrywise evaluation of `htVertexD`. -/
@[simp, grind =]
theorem htVertexD_apply {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_l : Fin n → ℝ) (v_l : Fin m → ℝ)
    (j : Fin q) (row : Fin n) (col : Fin p) :
    htVertexD sys K x_vert z α r_l v_l j row col =
      (sys.A col *ᵥ htVertexState x_vert z α j) row +
        (sys.B col *ᵥ htVertexInput K x_vert z α r_l v_l j) row := by
  rw [htVertexD_def, UncertainLinearSystem.regressorD_apply]

/-- The nominal vertex residual vector $d_{l|k}^j = A_0 x_{l|k}^j + B_0 u_{l|k}^j - z_{l+1|k}$
relative to the next-step tube center $z_{l+1|k}$ (fourth equation in Equation (16),
`eq:x_jlk`). -/
def htVertexResidual {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_l : Fin n → ℝ) (v_l : Fin m → ℝ)
    (z_next : Fin n → ℝ) (j : Fin q) : Fin n → ℝ :=
  sys.A₀ *ᵥ htVertexState x_vert z α j +
    sys.B₀ *ᵥ htVertexInput K x_vert z α r_l v_l j - z_next

/-- Definitional unfolding of `htVertexResidual`. -/
theorem htVertexResidual_def {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_l : Fin n → ℝ) (v_l : Fin m → ℝ)
    (z_next : Fin n → ℝ) (j : Fin q) :
    htVertexResidual sys K x_vert z α r_l v_l z_next j =
      sys.A₀ *ᵥ htVertexState x_vert z α j +
        sys.B₀ *ᵥ htVertexInput K x_vert z α r_l v_l j - z_next := by
  rfl

/-- Coordinatewise evaluation of `htVertexResidual`. -/
@[simp, grind =]
theorem htVertexResidual_apply {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_l : Fin n → ℝ) (v_l : Fin m → ℝ)
    (z_next : Fin n → ℝ) (j : Fin q) (row : Fin n) :
    htVertexResidual sys K x_vert z α r_l v_l z_next j row =
      (sys.A₀ *ᵥ htVertexState x_vert z α j) row +
        (sys.B₀ *ᵥ htVertexInput K x_vert z α r_l v_l j) row - z_next row := by
  rfl

/-- Offline state-input constraint support bound $\bar{f} \in \mathbb{R}^{n_c}$ on the base
polytope $\mathbb{X}_0 = \{x \mid H_x x \le \mathbf{1}\}$: for every $x \in \mathbb{X}_0$,
$(F + G K) x \le \bar{f}$ (fifth equation in Equation (16), `eq:x_jlk`). -/
def IsSupportBoundF {n m n_c n_x : ℕ} (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (f_bar : Fin n_c → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, H_x *ᵥ x ≤ onesVec n_x → (Z.F + Z.G * K) *ᵥ x ≤ f_bar

/-- Characterization of `IsSupportBoundF`. -/
theorem isSupportBoundF_def {n m n_c n_x : ℕ} (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (f_bar : Fin n_c → ℝ) :
    IsSupportBoundF Z K H_x f_bar ↔
      ∀ x : Fin n → ℝ, H_x *ᵥ x ≤ onesVec n_x → (Z.F + Z.G * K) *ᵥ x ≤ f_bar := by
  rfl

/-- Nonnegative scaling consequence of `IsSupportBoundF`: if $H_x d \le \alpha \mathbf{1}$ with
$\alpha \ge 0$, then $(F + G K) d \le \alpha \bar{f}$. -/
theorem supportBoundF_smul_le {n m n_c n_x : ℕ}
    {Z : StateInputConstraints n m n_c} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {f_bar : Fin n_c → ℝ}
    (hf : IsSupportBoundF Z K H_x f_bar)
    {d : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α) (hd : H_x *ᵥ d ≤ α • onesVec n_x) :
    (Z.F + Z.G * K) *ᵥ d ≤ α • f_bar := by
  rcases lt_or_eq_of_le hα with hα_pos | rfl
  · have h_scaled : H_x *ᵥ (α⁻¹ • d) ≤ onesVec n_x := fun i ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply]
      have hdi : (H_x *ᵥ d) i ≤ α := by
        simpa [Pi.smul_apply, smul_eq_mul, onesVec_apply] using hd i
      exact (inv_mul_le_iff₀ hα_pos).mpr (by linarith)
    have h_step := hf (α⁻¹ • d) h_scaled
    rw [Matrix.mulVec_smul] at h_step
    intro s
    have hs := h_step s
    simp only [Pi.smul_apply, smul_eq_mul] at hs ⊢
    have h_eq : ((Z.F + Z.G * K) *ᵥ d) s =
        α * (α⁻¹ * ((Z.F + Z.G * K) *ᵥ d) s) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hα_pos), one_mul]
    rw [h_eq]
    exact mul_le_mul_of_nonneg_left hs (le_of_lt hα_pos)
  · intro s
    simp only [zero_smul, Pi.zero_apply]
    have hf0 : 0 ≤ f_bar s := by
      have h0 : H_x *ᵥ (0 : Fin n → ℝ) ≤ onesVec n_x := fun i ↦ by
        rw [Matrix.mulVec_zero, Pi.zero_apply, onesVec_apply]
        exact zero_le_one
      have h_zero := hf 0 h0 s
      rwa [Matrix.mulVec_zero, Pi.zero_apply] at h_zero
    by_contra h_not_le
    push Not at h_not_le
    set v := ((Z.F + Z.G * K) *ᵥ d) s
    have hv_pos : 0 < v := h_not_le
    set R := (f_bar s + 1) / v
    have hR_pos : 0 < R := div_pos (by linarith) hv_pos
    have hRd : H_x *ᵥ (R • d) ≤ onesVec n_x := fun i ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply]
      have hdi : (H_x *ᵥ d) i ≤ 0 := by simpa using hd i
      have hRdi : R * (H_x *ᵥ d) i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hR_pos) hdi
      linarith
    have h_step := hf (R • d) hRd s
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h_step
    have hRv : R * v = f_bar s + 1 := div_mul_cancel₀ (f_bar s + 1) (ne_of_gt hv_pos)
    linarith

/-- Offline disturbance support bound $\bar{w} \in \mathbb{R}^{n_x}$ on $\mathbb{W}$ along the
rows of $H_x$: for every $w \in \mathbb{W}$, $H_x w \le \bar{w}$ (sixth equation in Equation (16),
`eq:x_jlk`). -/
def IsSupportBoundW {n n_x : ℕ} (W : Set (Fin n → ℝ))
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) : Prop :=
  ∀ w ∈ W, H_x *ᵥ w ≤ w_bar

/-- Characterization of `IsSupportBoundW`. -/
theorem isSupportBoundW_def {n n_x : ℕ} (W : Set (Fin n → ℝ))
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) :
    IsSupportBoundW W H_x w_bar ↔ ∀ w ∈ W, H_x *ᵥ w ≤ w_bar := by
  rfl

/-- The linear programming constraints of **Proposition 1** (`Pr:HT_RST`, Equations (17a)–(17d),
`eq:HT_RST`) for the homothetic robust state tube at time step $k$. -/
def SatisfiesHTRSTConstraints {n m p n_c n_x n_θ q : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ) (w_bar : Fin n_x → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (N k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (z : Fin (N + 1) → Fin n → ℝ) (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  (∀ l : Fin (N + 1), 0 ≤ α l) ∧
  (∀ (l : Fin N) (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ l j i s) ∧
  (∀ l : Fin N,
    (Z.F + Z.G * K) *ᵥ z l.castSucc +
      Z.G *ᵥ (v l - K *ᵥ r (k + l.val)) +
      α l.castSucc • f_bar ≤ onesVec n_c) ∧
  (-(H_x *ᵥ z 0) - α 0 • onesVec n_x ≤ -(H_x *ᵥ x_k)) ∧
  (∀ (l : Fin N) (j : Fin q),
    Λ l j *ᵥ h_θ_k +
      H_x *ᵥ htVertexResidual sys K x_vert (z l.castSucc) (α l.castSucc)
        (r (k + l.val)) (v l) (z l.succ) j -
      α l.succ • onesVec n_x ≤ -w_bar) ∧
  (∀ (l : Fin N) (j : Fin q),
    H_x * htVertexD sys K x_vert (z l.castSucc) (α l.castSucc)
      (r (k + l.val)) (v l) j = Λ l j * H_θ)

/-- Characterization of `SatisfiesHTRSTConstraints`. -/
theorem satisfiesHTRSTConstraints_def {n m p n_c n_x n_θ q : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ) (w_bar : Fin n_x → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (N k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (z : Fin (N + 1) → Fin n → ℝ) (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesHTRSTConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k N k x_k r z α v Λ ↔
      (∀ l : Fin (N + 1), 0 ≤ α l) ∧
      (∀ (l : Fin N) (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ l j i s) ∧
      (∀ l : Fin N,
        (Z.F + Z.G * K) *ᵥ z l.castSucc +
          Z.G *ᵥ (v l - K *ᵥ r (k + l.val)) +
          α l.castSucc • f_bar ≤ onesVec n_c) ∧
      (-(H_x *ᵥ z 0) - α 0 • onesVec n_x ≤ -(H_x *ᵥ x_k)) ∧
      (∀ (l : Fin N) (j : Fin q),
        Λ l j *ᵥ h_θ_k +
          H_x *ᵥ htVertexResidual sys K x_vert (z l.castSucc) (α l.castSucc)
            (r (k + l.val)) (v l) (z l.succ) j -
          α l.succ • onesVec n_x ≤ -w_bar) ∧
      (∀ (l : Fin N) (j : Fin q),
        H_x * htVertexD sys K x_vert (z l.castSucc) (α l.castSucc)
          (r (k + l.val)) (v l) j = Λ l j * H_θ) := by
  rfl

private theorem ht_vertex_step_sub_eq {n m p q : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (z z_next r_l : Fin n → ℝ) (α : ℝ) (v_l : Fin m → ℝ)
    (θ : Fin p → ℝ) (w : Fin n → ℝ) (j : Fin q) :
    sys.step θ (htVertexState x_vert z α j)
        (htVertexInput K x_vert z α r_l v_l j) w - z_next =
      htVertexResidual sys K x_vert z α r_l v_l z_next j +
        htVertexD sys K x_vert z α r_l v_l j *ᵥ θ + w := by
  rw [UncertainLinearSystem.step_def, sys.systemA_mulVec_add_systemB_mulVec,
    htVertexResidual_def, htVertexD_def]
  ext row
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

private theorem ht_step_convex_preimage {n m p n_x : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l z_next : Fin n → ℝ) (α_next : ℝ) (v_l : Fin m → ℝ)
    (θ : Fin p → ℝ) (w : Fin n → ℝ) :
    Convex ℝ {y | sys.step θ y (tubeControlLaw K r_l v_l y) w ∈
      homotheticPolyhedralSet H_x z_next α_next} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have h_aff :
      sys.step θ (a • y₁ + b • y₂) (tubeControlLaw K r_l v_l (a • y₁ + b • y₂)) w =
        a • sys.step θ y₁ (tubeControlLaw K r_l v_l y₁) w +
          b • sys.step θ y₂ (tubeControlLaw K r_l v_l y₂) w := by
    rw [sys.step_tubeControlLaw, sys.step_tubeControlLaw, sys.step_tubeControlLaw,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext row
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * (sys.closedLoopA K θ *ᵥ y₁) row + b * (sys.closedLoopA K θ *ᵥ y₂) row +
          (sys.systemB θ *ᵥ (v_l - K *ᵥ r_l)) row + w row
          = a * (sys.closedLoopA K θ *ᵥ y₁) row + b * (sys.closedLoopA K θ *ᵥ y₂) row +
              (a + b) * ((sys.systemB θ *ᵥ (v_l - K *ᵥ r_l)) row + w row) := by
            rw [hab]
            ring
      _ = a * ((sys.closedLoopA K θ *ᵥ y₁) row +
            (sys.systemB θ *ᵥ (v_l - K *ᵥ r_l)) row + w row) +
          b * ((sys.closedLoopA K θ *ᵥ y₂) row +
            (sys.systemB θ *ᵥ (v_l - K *ᵥ r_l)) row + w row) := by ring
  change sys.step θ (a • y₁ + b • y₂) (tubeControlLaw K r_l v_l (a • y₁ + b • y₂)) w ∈
    homotheticPolyhedralSet H_x z_next α_next
  rw [h_aff]
  exact homotheticPolyhedralSet_convex H_x z_next α_next hy₁ hy₂ ha hb hab

/-- Core single-step vertex-to-polytope propagation lemma for homothetic tubes: if the dual
multiplier conditions (17c)–(17d) hold for step $(z, \alpha) \to (z^+, \alpha^+)$ with
$\alpha \ge 0$, then every state $x \in \{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ maps into
$\{x^+ \mid H_x(x^+ - z^+) \le \alpha^+ \mathbf{1}\}$ under all
$\theta \in H_\theta.\mathrm{halfspacePolyhedron}\ h_{\theta_k}$ and $w \in \mathbb{W}$. -/
theorem ht_step_propagation_of_dual {n m p n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hw_bar : IsSupportBoundW W H_x w_bar)
    {z z_next r_l : Fin n → ℝ} {α α_next : ℝ} {v_l : Fin m → ℝ}
    {Λ_l : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hα : 0 ≤ α)
    (hΛ_nonneg : ∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_l j i s)
    (hIneq : ∀ j : Fin q,
      Λ_l j *ᵥ h_θ_k +
        H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j -
        α_next • onesVec n_x ≤ -w_bar)
    (hEq : ∀ j : Fin q,
      H_x * htVertexD sys K x_vert z α r_l v_l j = Λ_l j * H_θ)
    {x : Fin n → ℝ} (hx : x ∈ homotheticPolyhedralSet H_x z α)
    {θ : Fin p → ℝ} (hθ : θ ∈ H_θ.halfspacePolyhedron h_θ_k)
    {w : Fin n → ℝ} (hw : w ∈ W) :
    sys.step θ x (tubeControlLaw K r_l v_l x) w ∈
      homotheticPolyhedralSet H_x z_next α_next := by
  let S : Set (Fin n → ℝ) :=
    {y | sys.step θ y (tubeControlLaw K r_l v_l y) w ∈
      homotheticPolyhedralSet H_x z_next α_next}
  have hS_conv : Convex ℝ S :=
    ht_step_convex_preimage sys K H_x r_l z_next α_next v_l θ w
  have h_verts : Set.range (htVertexState x_vert z α) ⊆ S := by
    rintro _ ⟨j, rfl⟩
    change H_x *ᵥ
      (sys.step θ (htVertexState x_vert z α j)
        (tubeControlLaw K r_l v_l (htVertexState x_vert z α j)) w - z_next) ≤
      α_next • onesVec n_x
    rw [← htVertexInput_def, ht_vertex_step_sub_eq, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, hEq j, ← Matrix.mulVec_mulVec]
    have hΛθ : Λ_l j *ᵥ (H_θ *ᵥ θ) ≤ Λ_l j *ᵥ h_θ_k :=
      mulVec_mono_of_nonneg (hΛ_nonneg j) (Matrix.mem_halfspacePolyhedron_iff.mp hθ)
    have hHw : H_x *ᵥ w ≤ w_bar := hw_bar w hw
    have h_ineq_j := hIneq j
    intro i
    have h1 := hΛθ i
    have h2 := hHw i
    have h3 := h_ineq_j i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one] at h1 h2 h3 ⊢
    linarith
  have h_hull : convexHull ℝ (Set.range (htVertexState x_vert z α)) ⊆ S :=
    convexHull_min h_verts hS_conv
  rw [hbase.homotheticPolyhedralSet_eq_convexHull hα] at hx
  exact h_hull hx

/-- **Proposition 1** (`Pr:HT_RST`, Section 3.3.1, citing Lorenzen et al. 2019, Proposition 9):
Under the homothetic tube parameterization (Equations (14)–(16)), if the dual linear programming
constraints (Equations (17a)–(17d), `SatisfiesHTRSTConstraints`) hold, then
$\{\mathbb{X}_{l|k}^H\}_{l=0}^N$ with $\mathbb{X}_{l|k}^H = \{x \mid H_x(x - z_{l|k}) \le
\alpha_{l|k} \mathbf{1}\}$ satisfies the state-input constraints (Equation (6)) and robust tube
propagation dynamics (Equation (13)). -/
theorem ht_rst_sound {n m p n_c n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {N k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ}
    {v : Fin N → Fin m → ℝ} {Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW W H_x w_bar)
    (hHT : SatisfiesHTRSTConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k N k x_k r z α v Λ) :
    IsRobustStateTube sys Z W (H_θ.halfspacePolyhedron h_θ_k) K N k x_k r v
      (fun l ↦ homotheticPolyhedralSet H_x (z l) (α l)) := by
  rcases hHT with ⟨hα, hΛ_nonneg, h17a, h17b, h17c, h17d⟩
  rw [isRobustStateTube_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := h17b i
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one] at hi ⊢
    linarith
  · intro l x hx
    rw [mem_stateInputConstraints_iff]
    have h_fbar_le :
        (Z.F + Z.G * K) *ᵥ (x - z l.castSucc) ≤ α l.castSucc • f_bar :=
      supportBoundF_smul_le hf_bar (hα l.castSucc) hx
    have h_decomp :
        Z.F *ᵥ x + Z.G *ᵥ tubeControlLaw K (r (k + l.val)) (v l) x =
          (Z.F + Z.G * K) *ᵥ (x - z l.castSucc) +
            ((Z.F + Z.G * K) *ᵥ z l.castSucc + Z.G *ᵥ (v l - K *ᵥ r (k + l.val))) := by
      ext s
      simp only [tubeControlLaw_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
      ring
    rw [h_decomp]
    intro s
    have hs1 := h_fbar_le s
    have hs2 := h17a l s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply] at hs1 hs2 ⊢
    linarith
  · intro l x hx θ hθ w hw
    exact ht_step_propagation_of_dual hbase hw_bar (hα l.castSucc) (hΛ_nonneg l)
      (h17c l) (h17d l) hx hθ hw

/-! ### Farkas Strong Duality Necessity and Equivalences for Proposition 1 -/

/-- **Farkas Strong Duality Necessity for Proposition 1** (`main_ESM.tex:250`): if
$\Theta_k = H_\theta.\mathrm{halfspacePolyhedron}\ h_{\theta_k}$ is nonempty and the vertex
propagation inequality with support bound $\bar{w}$ holds at every vertex $j$ for every
$\theta \in \Theta_k$, then there exist nonnegative dual multiplier matrices $\Lambda_l^j \ge 0$
satisfying Equations (17c)–(17d). -/
theorem exists_ht_dual_of_vertex_ineq {n m p n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    (hne : (H_θ.halfspacePolyhedron h_θ_k).Nonempty)
    (r_l : Fin n → ℝ) (z : Fin n → ℝ) (α : ℝ)
    (z_next : Fin n → ℝ) (α_next : ℝ) (v_l : Fin m → ℝ) (w_bar : Fin n_x → ℝ)
    (h_ineq : ∀ (j : Fin q), ∀ θ ∈ H_θ.halfspacePolyhedron h_θ_k,
      H_x *ᵥ (htVertexResidual sys K x_vert z α r_l v_l z_next j +
        htVertexD sys K x_vert z α r_l v_l j *ᵥ θ) + w_bar ≤ α_next • onesVec n_x) :
    ∃ Λ_l : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
      (∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_l j i s) ∧
      (∀ j : Fin q,
        Λ_l j *ᵥ h_θ_k +
          H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j -
          α_next • onesVec n_x ≤ -w_bar) ∧
      (∀ j : Fin q,
        H_x * htVertexD sys K x_vert z α r_l v_l j = Λ_l j * H_θ) := by
  have hne' : ∃ θ : Fin p → ℝ, H_θ *ᵥ θ ≤ h_θ_k := hne
  have hrow : ∀ (j : Fin q) (i : Fin n_x),
      ∃ u : Fin n_θ → ℝ,
        0 ≤ u ∧
        H_θᵀ *ᵥ u = (H_x * htVertexD sys K x_vert z α r_l v_l j) i ∧
        dotProduct u h_θ_k ≤
          α_next - w_bar i - (H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j) i := by
    intro j i
    let c : Fin p → ℝ := (H_x * htVertexD sys K x_vert z α r_l v_l j) i
    let δ : ℝ :=
      α_next - w_bar i - (H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j) i
    refine (Matrix.farkas_affine hne' c δ).mp fun θ hθ ↦ ?_
    have hi := h_ineq j θ hθ i
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec] at hi
    have hdot : c ⬝ᵥ θ = ((H_x * htVertexD sys K x_vert z α r_l v_l j) *ᵥ θ) i := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hi
    rw [hdot]
    linarith
  choose u hu_nonneg hu_eq hu_dot using hrow
  refine ⟨fun j ↦ Matrix.of fun i s ↦ u j i s, ?_, ?_, ?_⟩
  · exact fun j i s ↦ hu_nonneg j i s
  · intro j i
    have hdi := hu_dot j i
    have hmul : (Matrix.of (fun i' s ↦ u j i' s) *ᵥ h_θ_k) i = dotProduct (u j i) h_θ_k := rfl
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one]
    rw [hmul]
    linarith
  · intro j
    ext i k_p
    have hk := congrFun (hu_eq j i) k_p
    rw [← hk, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.transpose_apply, mul_comm]

/-- Exact Farkas duality equivalence between the robust vertex inequality with support bound
$\bar{w}$ and existence of nonnegative dual multiplier matrices $\Lambda_l^j$ satisfying Equations
(17c)–(17d). -/
theorem ht_vertex_ineq_iff_exists_dual {n m p n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    (hne : (H_θ.halfspacePolyhedron h_θ_k).Nonempty)
    (r_l : Fin n → ℝ) (z : Fin n → ℝ) (α : ℝ)
    (z_next : Fin n → ℝ) (α_next : ℝ) (v_l : Fin m → ℝ) (w_bar : Fin n_x → ℝ) :
    (∀ (j : Fin q), ∀ θ ∈ H_θ.halfspacePolyhedron h_θ_k,
      H_x *ᵥ (htVertexResidual sys K x_vert z α r_l v_l z_next j +
        htVertexD sys K x_vert z α r_l v_l j *ᵥ θ) + w_bar ≤ α_next • onesVec n_x) ↔
    ∃ Λ_l : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
      (∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_l j i s) ∧
      (∀ j : Fin q,
        Λ_l j *ᵥ h_θ_k +
          H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j -
          α_next • onesVec n_x ≤ -w_bar) ∧
      (∀ j : Fin q,
        H_x * htVertexD sys K x_vert z α r_l v_l j = Λ_l j * H_θ) := by
  constructor
  · exact exists_ht_dual_of_vertex_ineq hne r_l z α z_next α_next v_l w_bar
  · rintro ⟨Λ_l, hΛ_nonneg, hIneq, hEq⟩ j θ hθ
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hEq j, ← Matrix.mulVec_mulVec]
    have hΛθ : Λ_l j *ᵥ (H_θ *ᵥ θ) ≤ Λ_l j *ᵥ h_θ_k :=
      mulVec_mono_of_nonneg (hΛ_nonneg j) (Matrix.mem_halfspacePolyhedron_iff.mp hθ)
    have h_ineq_j := hIneq j
    intro i
    have h1 := hΛθ i
    have h2 := h_ineq_j i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one] at h1 h2 ⊢
    linarith

/-- Equivalence between robust one-step vertex propagation across all $\theta \in \Theta_k$ and
$w \in \mathbb{W}$ and existence of dual multipliers $\Lambda_l^j$ satisfying Equations
(17c)–(17d), whenever $\bar{w}$ is a tight support bound on $\mathbb{W}$ along the rows of
$H_x$. -/
theorem ht_vertex_propagation_iff_exists_dual {n m p n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    (hw_bar : IsSupportBoundW W H_x w_bar)
    (hw_tight : ∀ i : Fin n_x, ∃ w ∈ W, (H_x *ᵥ w) i = w_bar i)
    (hne : (H_θ.halfspacePolyhedron h_θ_k).Nonempty)
    (r_l : Fin n → ℝ) (z : Fin n → ℝ) (α : ℝ)
    (z_next : Fin n → ℝ) (α_next : ℝ) (v_l : Fin m → ℝ) :
    (∀ (j : Fin q), ∀ θ ∈ H_θ.halfspacePolyhedron h_θ_k, ∀ w ∈ W,
      sys.step θ (htVertexState x_vert z α j) (htVertexInput K x_vert z α r_l v_l j) w ∈
        homotheticPolyhedralSet H_x z_next α_next) ↔
    ∃ Λ_l : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
      (∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_l j i s) ∧
      (∀ j : Fin q,
        Λ_l j *ᵥ h_θ_k +
          H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j -
          α_next • onesVec n_x ≤ -w_bar) ∧
      (∀ j : Fin q,
        H_x * htVertexD sys K x_vert z α r_l v_l j = Λ_l j * H_θ) := by
  rw [← ht_vertex_ineq_iff_exists_dual hne r_l z α z_next α_next v_l w_bar]
  constructor
  · intro h j θ hθ i
    obtain ⟨w, hw, hwi⟩ := hw_tight i
    have hstep := (mem_homotheticPolyhedralSet_iff _ _ _ _).mp (h j θ hθ w hw)
    rw [ht_vertex_step_sub_eq, Matrix.mulVec_add, Matrix.mulVec_add] at hstep
    have hi := hstep i
    rw [Matrix.mulVec_add]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hi ⊢
    linarith
  · intro h j θ hθ w hw
    rw [mem_homotheticPolyhedralSet_iff, ht_vertex_step_sub_eq, Matrix.mulVec_add]
    have hHw := hw_bar w hw
    have h_ineq := h j θ hθ
    intro i
    have h1 := h_ineq i
    have h2 := hHw i
    simp only [Pi.add_apply] at h1 ⊢
    linarith

/-- Full equivalence between single-step set propagation on
$\{x \mid H_x(x - z) \le \alpha \mathbf{1}\}$ ($\alpha \ge 0$) and existence of dual multipliers
$\Lambda_l^j$ satisfying Equations (17c)–(17d), under `IsHTBasePolytope`, tight disturbance
support bound $\bar{w}$, and nonempty $\Theta_k$. -/
theorem ht_step_propagation_iff_exists_dual {n m p n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hw_bar : IsSupportBoundW W H_x w_bar)
    (hw_tight : ∀ i : Fin n_x, ∃ w ∈ W, (H_x *ᵥ w) i = w_bar i)
    (hne : (H_θ.halfspacePolyhedron h_θ_k).Nonempty)
    (r_l : Fin n → ℝ) (z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (z_next : Fin n → ℝ) (α_next : ℝ) (v_l : Fin m → ℝ) :
    (∀ x ∈ homotheticPolyhedralSet H_x z α, ∀ θ ∈ H_θ.halfspacePolyhedron h_θ_k, ∀ w ∈ W,
      sys.step θ x (tubeControlLaw K r_l v_l x) w ∈
        homotheticPolyhedralSet H_x z_next α_next) ↔
    ∃ Λ_l : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
      (∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_l j i s) ∧
      (∀ j : Fin q,
        Λ_l j *ᵥ h_θ_k +
          H_x *ᵥ htVertexResidual sys K x_vert z α r_l v_l z_next j -
          α_next • onesVec n_x ≤ -w_bar) ∧
      (∀ j : Fin q,
        H_x * htVertexD sys K x_vert z α r_l v_l j = Λ_l j * H_θ) := by
  rw [← ht_vertex_propagation_iff_exists_dual hw_bar hw_tight hne r_l z α z_next α_next v_l]
  constructor
  · intro h j θ hθ w hw
    have hj : htVertexState x_vert z α j ∈ homotheticPolyhedralSet H_x z α := by
      rw [hbase.homotheticPolyhedralSet_eq_convexHull hα]
      exact subset_convexHull ℝ _ ⟨j, rfl⟩
    exact h (htVertexState x_vert z α j) hj θ hθ w hw
  · rintro h x hx θ hθ w hw
    let S : Set (Fin n → ℝ) :=
      {y | sys.step θ y (tubeControlLaw K r_l v_l y) w ∈
        homotheticPolyhedralSet H_x z_next α_next}
    have hS_conv : Convex ℝ S :=
      ht_step_convex_preimage sys K H_x r_l z_next α_next v_l θ w
    have h_verts : Set.range (htVertexState x_vert z α) ⊆ S := by
      rintro _ ⟨j, rfl⟩
      exact h j θ hθ w hw
    rw [hbase.homotheticPolyhedralSet_eq_convexHull hα] at hx
    exact convexHull_min h_verts hS_conv hx

/-! ### Section 3.4(a): Homothetic Terminal Invariant Set (Proposition 3(a), Equation (24)) -/

/-- The terminal linear programming constraints of **Proposition 3(a)** (`Prop:TerminalConditions`,
Equation (24), `eq:HT_TermCond`) for the homothetic terminal set
$\mathbb{X}_{N|k}^H = \{x \mid H_x (x - z_{N|k}) \le \alpha_{N|k} \mathbf{1}\}$ with terminal
reference $\tilde{x}_{N|k} = z_{N|k}$. -/
def SatisfiesHTTerminalConstraints {n m p n_c n_x n_θ q : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ) (w_bar : Fin n_x → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (z_N : Fin n → ℝ) (α_N : ℝ) (v_N : Fin m → ℝ)
    (Λ_N : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  0 ≤ α_N ∧
  (∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_N j i s) ∧
  (Z.F *ᵥ z_N + Z.G *ᵥ v_N + α_N • f_bar ≤ onesVec n_c) ∧
  (∀ j : Fin q,
    Λ_N j *ᵥ h_θ_k +
      H_x *ᵥ htVertexResidual sys K x_vert z_N α_N z_N v_N z_N j -
      α_N • onesVec n_x ≤ -w_bar) ∧
  (∀ j : Fin q,
    H_x * htVertexD sys K x_vert z_N α_N z_N v_N j = Λ_N j * H_θ)

/-- Characterization of `SatisfiesHTTerminalConstraints`. -/
theorem satisfiesHTTerminalConstraints_def {n m p n_c n_x n_θ q : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ) (w_bar : Fin n_x → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (z_N : Fin n → ℝ) (α_N : ℝ) (v_N : Fin m → ℝ)
    (Λ_N : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesHTTerminalConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k z_N α_N v_N Λ_N ↔
      0 ≤ α_N ∧
      (∀ (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_N j i s) ∧
      (Z.F *ᵥ z_N + Z.G *ᵥ v_N + α_N • f_bar ≤ onesVec n_c) ∧
      (∀ j : Fin q,
        Λ_N j *ᵥ h_θ_k +
          H_x *ᵥ htVertexResidual sys K x_vert z_N α_N z_N v_N z_N j -
          α_N • onesVec n_x ≤ -w_bar) ∧
      (∀ j : Fin q,
        H_x * htVertexD sys K x_vert z_N α_N z_N v_N j = Λ_N j * H_θ) := by
  rfl

/-- **Proposition 3(a)** (`Prop:TerminalConditions`, Section 3.4, Equation (24), `eq:HT_TermCond`):
Under the homothetic tube parameterization (Equation (14)) with $\tilde{x}_{N|k} = z_{N|k}$, if
`SatisfiesHTTerminalConstraints` holds, then $\mathbb{X}_{N|k}^H = \{x \mid H_x(x - z_{N|k}) \le
\alpha_{N|k} \mathbf{1}\}$ satisfies the terminal invariance and state-input constraint conditions
(Equation (23)). -/
theorem ht_terminal_sound {n m p n_c n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ}
    {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {z_N : Fin n → ℝ} {α_N : ℝ} {v_N : Fin m → ℝ}
    {Λ_N : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW W H_x w_bar)
    (hTerm :
      SatisfiesHTTerminalConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k z_N α_N v_N Λ_N) :
    IsTerminalInvariantSet sys Z W (H_θ.halfspacePolyhedron h_θ_k) K z_N v_N
      (homotheticPolyhedralSet H_x z_N α_N) := by
  rcases hTerm with ⟨hα_N, hΛ_N, h24a, h24b, h24c⟩
  rw [isTerminalInvariantSet_def]
  refine ⟨fun x hx θ hθ w hw ↦
    ht_step_propagation_of_dual hbase hw_bar hα_N hΛ_N h24b h24c hx hθ hw, ?_⟩
  intro x hx
  rw [mem_stateInputConstraints_iff]
  have h_fbar_le : (Z.F + Z.G * K) *ᵥ (x - z_N) ≤ α_N • f_bar :=
    supportBoundF_smul_le hf_bar hα_N hx
  have h_decomp :
      Z.F *ᵥ x + Z.G *ᵥ tubeControlLaw K z_N v_N x =
        (Z.F + Z.G * K) *ᵥ (x - z_N) + (Z.F *ᵥ z_N + Z.G *ᵥ v_N) := by
    ext s
    simp only [tubeControlLaw_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
    ring
  rw [h_decomp]
  intro s
  have hs1 := h_fbar_le s
  have hs2 := h24a s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply] at hs1 hs2 ⊢
  linarith

/-! ### Section 4.2.1: Homothetic Predicted State Tubes (Corollary 1.1, Equations (33)–(34)) -/

/-- The dual constraints of **Corollary 1.1** (Section 4.2.1, Equation (34),
`eq:HT_PST_propagation`) for the homothetic predicted state tube
$\hat{\mathbb{X}}_{l|k}^H = \{\hat{z}_{l|k}\} \oplus \hat{\alpha}_{l|k} \mathbb{X}_0$
(Equation (33), `eq:HT_PST_Parameterization`). -/
def SatisfiesHTPSTConstraints {n m p n_x n_θ q : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
    (N k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) (h_θ_hat : Fin N → Fin n_θ → ℝ)
    (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (Λ_hat : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  (∀ l : Fin (N + 1), 0 ≤ α_hat l) ∧
  (∀ (l : Fin N) (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_hat l j i s) ∧
  (-(H_x *ᵥ z_hat 0) - α_hat 0 • onesVec n_x ≤ -(H_x *ᵥ x_k)) ∧
  (∀ (l : Fin N) (j : Fin q),
    H_x * htVertexD sys K x_vert (z_hat l.castSucc) (α_hat l.castSucc)
      (r (k + l.val)) (v l) j = Λ_hat l j * H_θ) ∧
  (∀ (l : Fin N) (j : Fin q),
    Λ_hat l j *ᵥ h_θ_hat l +
      H_x *ᵥ htVertexResidual sys K x_vert (z_hat l.castSucc) (α_hat l.castSucc)
        (r (k + l.val)) (v l) (z_hat l.succ) j -
      α_hat l.succ • onesVec n_x ≤ -w_bar)

/-- Characterization of `SatisfiesHTPSTConstraints`. -/
theorem satisfiesHTPSTConstraints_def {n m p n_x n_θ q : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
    (N k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) (h_θ_hat : Fin N → Fin n_θ → ℝ)
    (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (Λ_hat : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesHTPSTConstraints sys K H_x x_vert w_bar H_θ N k x_k r v h_θ_hat z_hat α_hat Λ_hat ↔
      (∀ l : Fin (N + 1), 0 ≤ α_hat l) ∧
      (∀ (l : Fin N) (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ Λ_hat l j i s) ∧
      (-(H_x *ᵥ z_hat 0) - α_hat 0 • onesVec n_x ≤ -(H_x *ᵥ x_k)) ∧
      (∀ (l : Fin N) (j : Fin q),
        H_x * htVertexD sys K x_vert (z_hat l.castSucc) (α_hat l.castSucc)
          (r (k + l.val)) (v l) j = Λ_hat l j * H_θ) ∧
      (∀ (l : Fin N) (j : Fin q),
        Λ_hat l j *ᵥ h_θ_hat l +
          H_x *ᵥ htVertexResidual sys K x_vert (z_hat l.castSucc) (α_hat l.castSucc)
            (r (k + l.val)) (v l) (z_hat l.succ) j -
          α_hat l.succ • onesVec n_x ≤ -w_bar) := by
  rfl

/-- **Corollary 1.1** (Section 4.2.1, Equations (33)–(34), `eq:HT_PST_Parameterization`,
`eq:HT_PST_propagation`): Under the homothetic PST parameterization (Equation (33)), if
`SatisfiesHTPSTConstraints` holds, then
$\{\hat{\mathbb{X}}_{l|k}^H\}_{l=0}^N$ with $\hat{\mathbb{X}}_{l|k}^H = \{x \mid H_x(x -
\hat{z}_{l|k}) \le \hat{\alpha}_{l|k} \mathbf{1}\}$ satisfies the predicted state tube dynamics
(Equation (32)) with respect to the predicted parameter sets
$\hat{\Theta}_{l|k} = H_\theta.\mathrm{halfspacePolyhedron}\ \hat{h}_{\theta_{l|k}}$. -/
theorem ht_pst_sound {n m p n_x n_θ q : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {N k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {v : Fin N → Fin m → ℝ} {h_θ_hat : Fin N → Fin n_θ → ℝ}
    {z_hat : Fin (N + 1) → Fin n → ℝ} {α_hat : Fin (N + 1) → ℝ}
    {Λ_hat : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hw_bar : IsSupportBoundW W H_x w_bar)
    (hPST :
      SatisfiesHTPSTConstraints sys K H_x x_vert w_bar H_θ N k x_k r v
        h_θ_hat z_hat α_hat Λ_hat) :
    IsPredictedStateTube sys W K N k x_k r v
      (fun l ↦ H_θ.halfspacePolyhedron (h_θ_hat l))
      (fun l ↦ homotheticPolyhedralSet H_x (z_hat l) (α_hat l)) := by
  rcases hPST with ⟨hα_hat, hΛ_hat, h34a, h34b, h34c⟩
  rw [isPredictedStateTube_def]
  refine ⟨?_, fun l x hx θ hθ w hw ↦
    ht_step_propagation_of_dual hbase hw_bar (hα_hat l.castSucc) (hΛ_hat l)
      (h34c l) (h34b l) hx hθ hw⟩
  intro i
  have hi := h34a i
  rw [Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
    mul_one] at hi ⊢
  linarith

end Papers.arxiv_2211_16300

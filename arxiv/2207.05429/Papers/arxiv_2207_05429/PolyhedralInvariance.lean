module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfei Song, "Positive Invariance Condition
   for Continuous Dynamical Systems Based on Nagumo Theorem", arXiv:2207.05429,
   https://arxiv.org/abs/2207.05429. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_05429.Nagumo
public import Papers.arxiv_2207_05429.TangentCones

import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Positive Invariance Criteria for Polyhedra, Polytopes, and Polyhedral Cones

This module formalizes Section 3.2 ("Invariance Condition") for polyhedra, polytopes, polyhedral
cones, and the nonnegative orthant from Yunfei Song, *Positive Invariance Condition for Continuous
Dynamical Systems Based on Nagumo Theorem* (`arXiv:2207.05429v1`), in Lean with standard axioms.

Combining Nagumo's theorem (`ODE.isPositivelyInvariantIVP_euclideanSpace_iff_frontier`) with the
Bouligand tangent-cone characterizations from `Papers.arxiv_2207_05429.TangentCones`, we
establish:

1. **H-form polyhedra and polyhedral cones**: exact necessary and sufficient active-constraint
   inequality criteria on the boundary `frontier (Convex.polyhedronH G b)` and
   `frontier (Convex.polyhedralConeH G)` for general continuous non-autonomous systems.
2. **Nonnegative orthant (H-form)**: exact necessary and sufficient nonnegativity criterion
   `x i = 0 → 0 ≤ (f t₀ x) i` on `frontier (Convex.nonnegOrthantSet n)`.
3. **V-form polytopes**: necessity of the vertex tangent-cone condition at every generating vertex
   (and every extreme point) for all continuous systems (in both edge-difference and zero-sum
   forms), exact equivalence for time-varying and autonomous affine/linear systems via convex
   combinations of local radial steps, and a compiling 2-simplex counterexample showing that the
   vertex condition alone is insufficient for general nonlinear vector fields.
4. **V-form polyhedral cones and Metzler orthant criterion**: necessity of the ray tangent-cone
   condition at every generator ray for all continuous systems, exact equivalence for time-varying
   and autonomous linear systems, specialization to the coordinate basis rays of
   `Convex.nonnegOrthantSet n` (yielding the off-diagonal Metzler nonnegativity criterion for
   linear systems), and a compiling 2D affine counterexample showing that the basis-ray condition
   fails to imply invariance for inhomogeneous affine systems.

## Main declarations

- **H-polyhedra, H-polyhedral cones, and H-orthant**:
  - `Invariance.isPositivelyInvariantIVP_polyhedronH_iff`,
    `Invariance.isPositivelyInvariantIVP_polyhedronH_iff_mulVec`,
    `Invariance.isPositivelyInvariantIVP_polyhedronH_iff_tuple`,
    `Invariance.isPositivelyInvariantIVP_polyhedralConeH_iff`,
    `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_iff`,
    `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_iff_tuple`.
- **V-polytopes (necessity, affine/linear sufficiency, and nonlinear counterexample)**:
  - `Invariance.isPositivelyInvariantIVP_polytopeV_exists_nonneg`,
    `Invariance.isPositivelyInvariantIVP_polytopeV_extremePoints_exists_nonneg`,
    `Invariance.mem_posTangentConeAt_polytopeV_iff_sum_zero`,
    `Invariance.isPositivelyInvariantIVP_polytopeV_exists_nonneg_sum_zero`,
    `Invariance.isPositivelyInvariantIVP_polytopeV_affine_iff`,
    `Invariance.isPositivelyInvariantIVP_polytopeV_autonomous_affine_iff`,
    `Invariance.isPositivelyInvariantIVP_polytopeV_linear_iff`,
    `Invariance.polytopeV_eq23_nonlinear_counterexample`.
- **V-polyhedral cones, basis-ray orthant criterion, and Metzler characterization**:
  - `Invariance.isPositivelyInvariantIVP_polyhedralConeV_exists_ray_cone`,
    `Invariance.isPositivelyInvariantIVP_polyhedralConeV_exists_diff`,
    `Invariance.isPositivelyInvariantIVP_polyhedralConeV_linear_iff`,
    `Invariance.isPositivelyInvariantIVP_polyhedralConeV_autonomous_linear_iff`,
    `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_single_nonneg`,
    `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_linear_iff`,
    `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_autonomous_linear_iff`,
    `Invariance.nonnegOrthantSet_eq25_affine_counterexample`.

## Source correspondence

Anchored to `invariancecondition.tex` (`arXiv:2207.05429v1`,
Section 3.2, lines 467–524 and 647–673):
- Theorem 3.7 (`\label{iceq21}`, lines 474–486):
  `Invariance.isPositivelyInvariantIVP_polyhedronH_iff`,
  `Invariance.isPositivelyInvariantIVP_polyhedronH_iff_tuple`, and
  `Invariance.isPositivelyInvariantIVP_polyhedralConeH_iff`.
- Corollary 3.8 (`\label{iceq22}`, lines 488–498):
  `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_iff` and
  `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_iff_tuple`.
- Theorem 3.9 (`\label{iceq23}`, lines 500–511) and zero-sum reformulation (`\label{iceq231}`,
  lines 516–523):
  `Invariance.isPositivelyInvariantIVP_polytopeV_exists_nonneg`,
  `Invariance.isPositivelyInvariantIVP_polytopeV_extremePoints_exists_nonneg`,
  `Invariance.mem_posTangentConeAt_polytopeV_iff_sum_zero`,
  `Invariance.isPositivelyInvariantIVP_polytopeV_exists_nonneg_sum_zero`,
  `Invariance.isPositivelyInvariantIVP_polytopeV_affine_iff`,
  `Invariance.isPositivelyInvariantIVP_polytopeV_autonomous_affine_iff`,
  `Invariance.isPositivelyInvariantIVP_polytopeV_linear_iff`, and
  `Invariance.polytopeV_eq23_nonlinear_counterexample`.
- Theorem 3.10 (`\label{iceq24}`, lines 647–659):
  `Invariance.isPositivelyInvariantIVP_polyhedralConeV_exists_ray_cone`,
  `Invariance.isPositivelyInvariantIVP_polyhedralConeV_exists_diff`,
  `Invariance.isPositivelyInvariantIVP_polyhedralConeV_linear_iff`, and
  `Invariance.isPositivelyInvariantIVP_polyhedralConeV_autonomous_linear_iff`.
- Corollary 3.11 (`\label{iceq25}`, lines 661–672):
  `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_single_nonneg`,
  `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_linear_iff`,
  `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_autonomous_linear_iff`, and
  `Invariance.nonnegOrthantSet_eq25_affine_counterexample`.

## Formalization Notes

- **Vertex-only and ray-only sufficiency for nonlinear/affine systems in Theorem 3.9, Theorem 3.10,
  and Corollary 3.11 (`arXiv:2207.05429v1`,
  lines 500–511 and 647–672)**:
  1. *V-polytopes (Theorem 3.9)*: Checking `f(t₀, x^i) ∈ T_P(x^i)` only at the extreme points
     (vertices) `x^i` is necessary for every continuous system
     (`Invariance.isPositivelyInvariantIVP_polytopeV_exists_nonneg`) and both necessary and
     sufficient when `f(t, x) = A(t) x + c(t)` is affine in `x`
     (`Invariance.isPositivelyInvariantIVP_polytopeV_affine_iff`), because convex combinations of
     local radial steps `x^i + δ f(t₀, x^i) ∈ P` remain in `P`. For general nonlinear systems,
     however, `f(t₀, ·)` need not preserve convex combinations on `∂P`: on the standard 2-simplex
     `Δ₂ = conv{(0, 0), (1, 0), (0, 1)} ⊂ ℝ²` with `f(t, x) = x₁ x₂ (1, 1)` on `Δ₂`, `f(t, x^i) = 0`
     at all three vertices yet trajectories starting at `(1/2, 1/2) ∈ ∂Δ₂` exit `Δ₂`
     (`Invariance.polytopeV_eq23_nonlinear_counterexample`).
  2. *V-polyhedral cones and basis rays (Theorem 3.10 and Corollary 3.11)*: Checking
     `f(t₀, x̂^i) ∈ T_{C_P}(x̂^i)` only at generator rays `x̂^i` (and `f_j(t₀, e^i) ≥ 0` for `j ≠ i`
     on `ℝ₊ⁿ`) is necessary for all continuous systems and necessary and sufficient for linear
     systems `f(t, x) = A(t) x` (`Invariance.isPositivelyInvariantIVP_polyhedralConeV_linear_iff`,
     `Invariance.isPositivelyInvariantIVP_nonnegOrthantSet_linear_iff`). It fails to be sufficient
     for general nonlinear or inhomogeneous affine systems because `0 ∈ ∂C_P` is omitted: for
     `f(t, (x₁, x₂)) = (x₂ - 1, x₁ - 1)` on `ℝ₊²`, `f_j(t, e^i) = 0 ≥ 0` for `j ≠ i` holds at both
     basis vectors `e¹, e²`, yet `f(t, 0) = (-1, -1) ∉ T_{ℝ₊²}(0)` and trajectories from `0` leave
     `ℝ₊²` (`Invariance.nonnegOrthantSet_eq25_affine_counterexample`).
- **Minor index-symbol typographical note (`arXiv:2207.05429v1`, line 657)**:
  Equation writes the upper summation limit as `k` rather than `ℓ` after
  declaring `j = 1, 2, ..., ℓ` on line 652.
-/

public section

namespace Papers.arxiv_2207_05429.Invariance

noncomputable section

open Filter Function Set VariationalAnalysis
open _root_.Papers.arxiv_2207_05429.ODE _root_.Papers.arxiv_2207_05429.Convex
open scoped _root_.Matrix InnerProductSpace NNReal Topology

/-! ### 1. Shared Boundary-Exit and Matrix-Row Helpers -/

section Helpers

private lemma row_dotProduct_eq_mulVec {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (v : Fin n → ℝ) :
    (_root_.Matrix.row G i) ⬝ᵥ v = (G *ᵥ v) i := by
  simp [_root_.Matrix.row, dotProduct, _root_.Matrix.mulVec]

private lemma mem_posTangentConeAt_of_add_smul_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : _root_.Convex ℝ S) {x y : E} (hx : x ∈ S)
    {t : ℝ} (ht : 0 < t) (hmem : x + t • y ∈ S) : y ∈ posTangentConeAt S x := by
  have hsub : (x + t • y) - x ∈ posTangentConeAt S x :=
    _root_.ODE.sub_mem_tangentConeAt_of_convex hS hx hmem
  have hsmul := smul_mem_posTangentConeAt hsub (inv_nonneg.mpr ht.le)
  rwa [add_sub_cancel_left, inv_smul_smul₀ ht.ne'] at hsmul

private lemma exists_gt_zero_apply_gt_of_hasDerivWithinAt {φ : ℝ → ℝ} {c d : ℝ}
    (hφ0 : φ 0 = c) (hd : HasDerivWithinAt φ d (Ici (0 : ℝ)) 0) (hd_pos : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ c < φ t := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - c)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hnhds : 𝓝[Ici (0 : ℝ) \ {0}] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
      congr 1; ext t; simp [lt_iff_le_and_ne, eq_comm]
    rw [hnhds] at h1
    refine h1.congr fun t ↦ ?_
    simp [slope_def_field, hφ0, div_eq_inv_mul]
  have hwin : (fun t : ℝ ↦ t⁻¹ * (φ t - c)) ⁻¹' Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    hslope.eventually (Ioi_mem_nhds hd_pos)
  obtain ⟨t, ht_pos, ht_val⟩ := Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hwin)
  have ht0 : 0 < t := mem_Ioi.mp ht_pos
  have hprod : 0 < t⁻¹ * (φ t - c) := mem_Ioi.mp ht_val
  have hdiff : 0 < φ t - c := pos_of_mul_pos_right hprod (inv_nonneg.mpr ht0.le)
  exact ⟨t, ht0, sub_pos.mp hdiff⟩

private lemma exists_gt_zero_apply_lt_of_hasDerivWithinAt {φ : ℝ → ℝ} {c d : ℝ}
    (hφ0 : φ 0 = c) (hd : HasDerivWithinAt φ d (Ici (0 : ℝ)) 0) (hd_neg : d < 0) :
    ∃ t : ℝ, 0 < t ∧ φ t < c := by
  obtain ⟨t, ht0, hgt⟩ := exists_gt_zero_apply_gt_of_hasDerivWithinAt
    (φ := fun s ↦ -φ s) (c := -c) (by simp [hφ0]) hd.neg (neg_pos.mpr hd_neg)
  exact ⟨t, ht0, by linarith⟩

end Helpers

/-! ### 2. H-Form Polyhedra, Polyhedral Cones, and the Nonnegative Orthant -/

section PolyhedronHInvariance

variable {m n : ℕ}

/-- **Theorem 3.7 (H-polyhedron, row dot-product form)**: under continuity and global IVP
uniqueness on `Convex.polyhedronH G b`, the polyhedron is positively invariant from all `t₀ ≥ 0`
if and only if `(Matrix.row G i) ⬝ᵥ (f t₀ x).ofLp ≤ 0` for every `t₀ ≥ 0`, every boundary point
`x ∈ frontier (polyhedronH G b)`, and every active constraint `i ∈ activeConstraintsH G b x`. -/
theorem isPositivelyInvariantIVP_polyhedronH_iff {G : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f (polyhedronH G b)) :
    IsPositivelyInvariantIVP f (polyhedronH G b) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (polyhedronH G b),
        ∀ i ∈ activeConstraintsH G b x, (_root_.Matrix.row G i) ⬝ᵥ (f t₀ x).ofLp ≤ 0 := by
  rw [isPositivelyInvariantIVP_euclideanSpace_iff_frontier
    (isClosed_polyhedronH G b) (convex_polyhedronH G b) hf huniq]
  refine forall₂_congr fun t₀ _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [mem_posTangentConeAt_polyhedronH_iff (mem_polyhedronH_of_mem_frontier hx)]
  simp_rw [row_dotProduct_eq_mulVec]

/-- **Theorem 3.7 (H-polyhedron, matrix-vector product form)**: equivalent formulation in terms of
`(G *ᵥ (f t₀ x).ofLp) i ≤ 0` at every active constraint `i ∈ activeConstraintsH G b x`. -/
theorem isPositivelyInvariantIVP_polyhedronH_iff_mulVec {G : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f (polyhedronH G b)) :
    IsPositivelyInvariantIVP f (polyhedronH G b) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (polyhedronH G b),
        ∀ i ∈ activeConstraintsH G b x, (G *ᵥ (f t₀ x).ofLp) i ≤ 0 := by
  rw [isPositivelyInvariantIVP_polyhedronH_iff hf huniq]
  simp_rw [row_dotProduct_eq_mulVec]

/-- **Theorem 3.7 (indexed active-constraint tuple form)**: for any boundary point
`x ∈ frontier (polyhedronH G b)` and any finite active constraint family `i₁, ..., iₖ`, positive
invariance is equivalent to `(_root_.Matrix.row G (idx j)) ⬝ᵥ (f t₀ x).ofLp ≤ 0` for all
`j : Fin k`. -/
theorem isPositivelyInvariantIVP_polyhedronH_iff_tuple {G : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f (polyhedronH G b)) :
    IsPositivelyInvariantIVP f (polyhedronH G b) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (polyhedronH G b),
        ∀ (k : ℕ) (idx : Fin k → Fin m),
          (∀ j : Fin k, idx j ∈ activeConstraintsH G b x) →
          ∀ j : Fin k, (_root_.Matrix.row G (idx j)) ⬝ᵥ (f t₀ x).ofLp ≤ 0 := by
  rw [isPositivelyInvariantIVP_polyhedronH_iff hf huniq]
  refine ⟨fun h t₀ ht₀ x hx _ idx hact j ↦ h t₀ ht₀ x hx (idx j) (hact j), ?_⟩
  intro h t₀ ht₀ x hx i hi
  exact h t₀ ht₀ x hx 1 (fun _ ↦ i) (fun _ ↦ hi) 0

/-- **Theorem 3.7 (H-polyhedral cone)**: under continuity and global IVP uniqueness on
`Convex.polyhedralConeH G`, the polyhedral cone is positively invariant from all `t₀ ≥ 0` if and
only if `(Matrix.row G i) ⬝ᵥ (f t₀ x).ofLp ≤ 0` whenever `x ∈ frontier (polyhedralConeH G)` and
`(Matrix.row G i) ⬝ᵥ x.ofLp = 0`. -/
theorem isPositivelyInvariantIVP_polyhedralConeH_iff {G : Matrix (Fin m) (Fin n) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f (polyhedralConeH G)) :
    IsPositivelyInvariantIVP f (polyhedralConeH G) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (polyhedralConeH G),
        ∀ i : Fin m, (_root_.Matrix.row G i) ⬝ᵥ x.ofLp = 0 →
          (_root_.Matrix.row G i) ⬝ᵥ (f t₀ x).ofLp ≤ 0 := by
  rw [polyhedralConeH_def] at huniq ⊢
  rw [isPositivelyInvariantIVP_polyhedronH_iff hf huniq]
  simp_rw [mem_activeConstraintsH_iff, row_dotProduct_eq_mulVec, Pi.zero_apply]

/-- **Corollary 3.8 (nonnegative orthant)**: under continuity and global IVP uniqueness on
`Convex.nonnegOrthantSet n`, the nonnegative orthant is positively invariant from all `t₀ ≥ 0` if
and only if `0 ≤ (f t₀ x) i` whenever `x ∈ frontier (nonnegOrthantSet n)` and `x i = 0`. -/
theorem isPositivelyInvariantIVP_nonnegOrthantSet_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f (nonnegOrthantSet n)) :
    IsPositivelyInvariantIVP f (nonnegOrthantSet n) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (nonnegOrthantSet n),
        ∀ i : Fin n, x i = 0 → 0 ≤ (f t₀ x) i := by
  rw [isPositivelyInvariantIVP_euclideanSpace_iff_frontier
    (isClosed_nonnegOrthantSet n) (convex_nonnegOrthantSet n) hf huniq]
  refine forall₂_congr fun t₀ _ ↦ forall₂_congr fun x hx ↦ ?_
  exact mem_posTangentConeAt_nonnegOrthantSet_iff ((isClosed_nonnegOrthantSet n).frontier_subset hx)

/-- **Corollary 3.8 (indexed zero-coordinate tuple form)**: equivalent formulation over any
finite tuple of zero coordinates `x (idx j) = 0` (`j : Fin k`) on
`frontier (nonnegOrthantSet n)`. -/
theorem isPositivelyInvariantIVP_nonnegOrthantSet_iff_tuple
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f (nonnegOrthantSet n)) :
    IsPositivelyInvariantIVP f (nonnegOrthantSet n) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x ∈ frontier (nonnegOrthantSet n),
        ∀ (k : ℕ) (idx : Fin k → Fin n),
          (∀ j : Fin k, x (idx j) = 0) → ∀ j : Fin k, 0 ≤ (f t₀ x) (idx j) := by
  rw [isPositivelyInvariantIVP_nonnegOrthantSet_iff hf huniq]
  refine ⟨fun h t₀ ht₀ x hx _ idx hzero j ↦ h t₀ ht₀ x hx (idx j) (hzero j), ?_⟩
  intro h t₀ ht₀ x hx i hi
  exact h t₀ ht₀ x hx 1 (fun _ ↦ i) (fun _ ↦ hi) 0

end PolyhedronHInvariance

/-! ### 3. V-Form Polytopes: Necessity, Affine/Linear Equivalence, and Nonlinear Counterexample -/

section PolytopeVInvariance

variable {ℓ₁ n : ℕ}

/-- **Theorem 3.9 (necessity at all vertices for general systems)**: if `Convex.polytopeV x` is
positively invariant under `f` with globally unique IVP solutions on `polytopeV x`, then at
every `t₀ ≥ 0` and every generating vertex `x i`, `f t₀ (x i)` lies in the conic hull of the
inward edge vectors `x j - x i` (`j ≠ i`). -/
theorem isPositivelyInvariantIVP_polytopeV_exists_nonneg
    {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : IsPositivelyInvariantIVP f (polytopeV x))
    (huniq : HasUniqueGlobalIVPOn f (polytopeV x))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin ℓ₁) :
    ∃ α : Fin ℓ₁ → ℝ,
      (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
        f t₀ (x i) = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) :=
  mem_posTangentConeAt_polytopeV_iff.mp
    (hinv.mem_posTangentConeAt huniq ht₀ (mem_polytopeV_self x i))

/-- **Theorem 3.9 (necessity at all extreme points)**: if `Convex.polytopeV x` is positively
invariant under `f` with globally unique IVP solutions, then every extreme point
`v ∈ (polytopeV x).extremePoints ℝ` coincides with some `x i` satisfying the vertex conic-hull
condition. -/
theorem isPositivelyInvariantIVP_polytopeV_extremePoints_exists_nonneg
    {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : IsPositivelyInvariantIVP f (polytopeV x))
    (huniq : HasUniqueGlobalIVPOn f (polytopeV x))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ (polytopeV x).extremePoints ℝ) :
    ∃ (i : Fin ℓ₁) (α : Fin ℓ₁ → ℝ),
      x i = v ∧ (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
        f t₀ v = ∑ j ∈ Finset.univ.erase i, α j • (x j - v) := by
  obtain ⟨i, rfl⟩ := extremePoints_polytopeV_subset_range x hv
  obtain ⟨α, hα, heq⟩ := isPositivelyInvariantIVP_polytopeV_exists_nonneg hinv huniq ht₀ i
  exact ⟨i, α, rfl, hα, heq⟩

/-- **Zero-sum reformulation of the polytope vertex tangent-cone condition**: `y` belongs to
`posTangentConeAt (polytopeV x) (x i)` if and only if `y = ∑ j, α j • x j` for scalars `α`
satisfying `α j ≥ 0` (`j ≠ i`) and `∑ j, α j = 0`. -/
theorem mem_posTangentConeAt_polytopeV_iff_sum_zero
    {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)} {i : Fin ℓ₁} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (polytopeV x) (x i) ↔
      ∃ α : Fin ℓ₁ → ℝ,
        (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
          (∑ j : Fin ℓ₁, α j = 0) ∧
          y = ∑ j : Fin ℓ₁, α j • x j := by
  rw [mem_posTangentConeAt_polytopeV_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    classical
    let β : Fin ℓ₁ → ℝ := Function.update α i (-(∑ j ∈ Finset.univ.erase i, α j))
    refine ⟨β, fun j hj ↦ by simpa [β, hj] using hα j hj, ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, β j = ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [β, Finset.ne_of_mem_erase hj]
      simp only [β, Function.update_self, herase, neg_add_cancel]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, β j • x j =
          ∑ j ∈ Finset.univ.erase i, α j • x j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [β, Finset.ne_of_mem_erase hj]
      simp only [β, Function.update_self, herase, neg_smul, Finset.sum_smul, smul_sub,
        Finset.sum_sub_distrib]
      abel
  · rintro ⟨α, hα, hsum, rfl⟩
    refine ⟨α, hα, ?_⟩
    have hαi : α i = -(∑ j ∈ Finset.univ.erase i, α j) := by
      have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hαi]
    simp only [neg_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
    abel

/-- **Theorem 3.9 (necessity in zero-sum form)**: under positive invariance and global IVP
uniqueness on `Convex.polytopeV x`, for every `t₀ ≥ 0` and every `i : Fin ℓ₁`, there exist
scalars `α : Fin ℓ₁ → ℝ` with `α j ≥ 0` (`j ≠ i`), `∑ j, α j = 0`, and
`f t₀ (x i) = ∑ j, α j • x j`. -/
theorem isPositivelyInvariantIVP_polytopeV_exists_nonneg_sum_zero
    {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : IsPositivelyInvariantIVP f (polytopeV x))
    (huniq : HasUniqueGlobalIVPOn f (polytopeV x))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin ℓ₁) :
    ∃ α : Fin ℓ₁ → ℝ,
      (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
        (∑ j : Fin ℓ₁, α j = 0) ∧
        f t₀ (x i) = ∑ j : Fin ℓ₁, α j • x j :=
  mem_posTangentConeAt_polytopeV_iff_sum_zero.mp
    (hinv.mem_posTangentConeAt huniq ht₀ (mem_polytopeV_self x i))

private lemma continuousOn_sum {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def matrixEntryLinear (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuousOn_uncurry_matrix_affine {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hc : ContinuousOn c (Ici (0 : ℝ))) :
    ContinuousOn (uncurry fun t z ↦ (A t).toEuclideanLin z + c t) (Ici (0 : ℝ) ×ˢ univ) := by
  have hcoord_cont : ∀ i : Fin n, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((A p.1).toEuclideanLin p.2 + c p.1) i)
      (Ici (0 : ℝ) ×ˢ univ) := fun i ↦ by
    have hcoord : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((A p.1).toEuclideanLin p.2 + c p.1) i) =
        fun p ↦ (∑ j : Fin n, A p.1 i j * p.2 j) + c p.1 i := by
      ext p; simp [_root_.Matrix.toEuclideanLin, _root_.Matrix.mulVec, dotProduct]
    rw [hcoord]
    refine (continuousOn_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_).add ?_
    · have hAij : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ A p.1 i j)
          (Ici (0 : ℝ) ×ˢ univ) :=
        ((LinearMap.continuous_of_finiteDimensional (matrixEntryLinear n i j)).comp_continuousOn
          hA).comp continuousOn_fst fun _ hp ↦ hp.1
      have hzj : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 j)
          (Ici (0 : ℝ) ×ˢ univ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn continuousOn_snd
      exact hAij.mul hzj
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hc.comp continuousOn_fst fun _ hp ↦ hp.1)
  have hsum_eq : (uncurry fun t z ↦ (A t).toEuclideanLin z + c t) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, (((A p.1).toEuclideanLin p.2 + c p.1) i) •
          EuclideanSpace.single i (1 : ℝ) := by
    ext p i; simp [uncurry, Pi.single_apply]
  rw [hsum_eq]
  exact continuousOn_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
    (hcoord_cont i).smul continuousOn_const

private lemma hasUniqueGlobalIVPOn_matrix_affine {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hc : ContinuousOn c (Ici (0 : ℝ)))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    HasUniqueGlobalIVPOn (fun t z ↦ (A t).toEuclideanLin z + c t) S := by
  refine hasUniqueGlobalIVPOn_of_compact_lipschitz
    (continuousOn_uncurry_matrix_affine hA hc) fun a b ha _ ↦ ?_
  have hbound : ∀ i j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |A t i j| ≤ M := fun i j ↦ by
    have hAij : ContinuousOn (fun t ↦ A t i j) (Icc a b) :=
      (LinearMap.continuous_of_finiteDimensional (matrixEntryLinear n i j)).comp_continuousOn
        (hA.mono fun t (ht : t ∈ Icc a b) ↦ ha.trans ht.1)
    have hcont : ContinuousOn (fun t ↦ |A t i j|) (Icc a b) :=
      continuous_abs.comp_continuousOn hAij
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
    have h1 := hM t ht
    rw [Real.norm_of_nonneg (abs_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)
  choose M hM0 hM using hbound
  refine ⟨∑ i : Fin n, ∑ j : Fin n, M i j, fun t ht x y ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, ← map_sub]
  let w : EuclideanSpace ℝ (Fin n) := (A t).toEuclideanLin (x - y)
  have hw_sum : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc ‖w‖
      ≤ ∑ i : Fin n, ‖w i • EuclideanSpace.single i (1 : ℝ)‖ := by
          conv_lhs => rw [hw_sum]
          exact norm_sum_le Finset.univ _
    _ = ∑ i : Fin n, |w i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnorm1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
          rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrow : w i = ∑ j : Fin n, A t i j * (x - y) j := by
            simp [w, _root_.Matrix.toEuclideanLin, _root_.Matrix.mulVec, dotProduct, mul_sub,
              Finset.sum_sub_distrib]
          rw [hrow]
          calc |∑ j : Fin n, A t i j * (x - y) j|
              ≤ ∑ j : Fin n, |A t i j * (x - y) j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, |A t i j| * |(x - y) j| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin n, M i j * ‖x - y‖ := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (hM i j t ht) ?_
                  (abs_nonneg _) (hM0 i j)
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
    _ = (∑ i : Fin n, ∑ j : Fin n, M i j) * ‖x - y‖ := by
          simp_rw [← Finset.sum_mul]

/-- **Theorem 3.9 (exact equivalence for time-varying affine systems on V-polytopes)**: for a
continuous time-varying affine vector field `f(t, z) = A(t) z + c(t)`, `Convex.polytopeV x` is
positively invariant from all `t₀ ≥ 0` if and only if the vertex tangent-cone condition holds at
every generating vertex `x i`. -/
theorem isPositivelyInvariantIVP_polytopeV_affine_iff
    (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hc : ContinuousOn c (Ici (0 : ℝ))) :
    IsPositivelyInvariantIVP (fun t z ↦ (A t).toEuclideanLin z + c t) (polytopeV x) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i : Fin ℓ₁,
        ∃ α : Fin ℓ₁ → ℝ,
          (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
            (A t₀).toEuclideanLin (x i) + c t₀ =
              ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) := by
  let f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t z ↦ (A t).toEuclideanLin z + c t
  have hf_cont : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ) :=
    continuousOn_uncurry_matrix_affine hA hc
  have huniq : HasUniqueGlobalIVPOn f (polytopeV x) :=
    hasUniqueGlobalIVPOn_matrix_affine hA hc (polytopeV x)
  refine ⟨fun hinv _ ht₀ i ↦
    isPositivelyInvariantIVP_polytopeV_exists_nonneg hinv huniq ht₀ i, fun hvert ↦ ?_⟩
  rw [isPositivelyInvariantIVP_iff_forall_mem_posTangentConeAt
    (isClosed_polytopeV x) (convex_polytopeV x) hf_cont huniq]
  intro t₀ ht₀ z hz
  obtain ⟨θ, hθ0, hθ1, rfl⟩ := mem_polytopeV_iff.mp hz
  cases isEmpty_or_nonempty (Fin ℓ₁) with
  | inl hempty =>
      have h0 : (∑ i : Fin ℓ₁, θ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ IsEmpty.elim hempty i
      linarith
  | inr hne =>
      have hex : ∀ i : Fin ℓ₁, ∃ δ : ℝ, 0 < δ ∧
          ∀ τ ∈ Icc (0 : ℝ) δ, x i + τ • f t₀ (x i) ∈ polytopeV x := fun i ↦
        (mem_posTangentConeAt_polytopeV_iff_exists_Icc x i).mp
          (mem_posTangentConeAt_polytopeV_iff.mpr (hvert t₀ ht₀ i))
      choose δ_fn hδ_pos hδ_mem using hex
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
      have hδ_gt : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
      have hstep_mem : ∀ i : Fin ℓ₁, x i + δ • f t₀ (x i) ∈ polytopeV x := fun i ↦
        hδ_mem i δ ⟨hδ_gt.le, Finset.inf'_le δ_fn (Finset.mem_univ i)⟩
      have haff : f t₀ (∑ i : Fin ℓ₁, θ i • x i) = ∑ i : Fin ℓ₁, θ i • f t₀ (x i) := by
        dsimp only [f]
        rw [map_sum]
        simp_rw [map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hθ1, one_smul]
      have hcomb : (∑ i : Fin ℓ₁, θ i • x i) + δ • f t₀ (∑ i : Fin ℓ₁, θ i • x i) =
          ∑ i : Fin ℓ₁, θ i • (x i + δ • f t₀ (x i)) := by
        rw [haff, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [f]; module
      have hsum_mem : (∑ i : Fin ℓ₁, θ i • x i) + δ • f t₀ (∑ i : Fin ℓ₁, θ i • x i) ∈
          polytopeV x := by
        rw [hcomb]
        exact (convex_polytopeV x).sum_mem (fun i _ ↦ hθ0 i) hθ1 (fun i _ ↦ hstep_mem i)
      exact mem_posTangentConeAt_of_add_smul_mem (convex_polytopeV x) hz hδ_gt hsum_mem

/-- **Theorem 3.9 (exact equivalence for autonomous affine systems on V-polytopes)**: for an
autonomous affine vector field `g(z) = A z + c`, `Convex.polytopeV x` is positively invariant if
and only if the vertex tangent-cone condition holds at every generating vertex `x i`. -/
theorem isPositivelyInvariantIVP_polytopeV_autonomous_affine_iff
    (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    IsPositivelyInvariantIVP (fun _ z ↦ A.toEuclideanLin z + c) (polytopeV x) ↔
      ∀ i : Fin ℓ₁,
        ∃ α : Fin ℓ₁ → ℝ,
          (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
            A.toEuclideanLin (x i) + c = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) := by
  rw [isPositivelyInvariantIVP_polytopeV_affine_iff x continuousOn_const continuousOn_const]
  exact ⟨fun h i ↦ h 0 le_rfl i, fun h _ _ i ↦ h i⟩

/-- **Theorem 3.9 (exact equivalence for autonomous linear systems on V-polytopes)**: for an
autonomous linear vector field `g(z) = A z`, `Convex.polytopeV x` is positively invariant if and
only if the vertex tangent-cone condition holds at every generating vertex `x i`. -/
theorem isPositivelyInvariantIVP_polytopeV_linear_iff
    (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPositivelyInvariantIVP (fun _ z ↦ A.toEuclideanLin z) (polytopeV x) ↔
      ∀ i : Fin ℓ₁,
        ∃ α : Fin ℓ₁ → ℝ,
          (∀ j : Fin ℓ₁, j ≠ i → 0 ≤ α j) ∧
            A.toEuclideanLin (x i) = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) := by
  simpa only [add_zero] using isPositivelyInvariantIVP_polytopeV_autonomous_affine_iff x A 0

private lemma lipschitzWith_max_zero_min_one :
    LipschitzWith 1 (fun r : ℝ ↦ max (0 : ℝ) (min (1 : ℝ) r)) := by
  have h1 : LipschitzWith 1 (fun r : ℝ ↦ min (1 : ℝ) r) :=
    ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id).weaken (by norm_num)
  exact ((LipschitzWith.const (0 : ℝ)).max h1).weaken (by norm_num)

private lemma abs_max_zero_min_one_le_one (r : ℝ) :
    |max (0 : ℝ) (min (1 : ℝ) r)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min (1 : ℝ) r)],
    max_le zero_le_one (min_le_left 1 r)⟩

/-- **Counterexample to sufficiency in Theorem 3.9 for nonlinear vector fields**: on the standard
2-simplex `Δ₂ = conv{(0, 0), (1, 0), (0, 1)} ⊂ ℝ²`, let `f` be the globally Lipschitz vector field
agreeing on `Δ₂` with `f(t, x) = x₁ x₂ (1, 1)`. Then `f` has globally unique IVP solutions on `Δ₂`
and vanishes at all three vertices (so the vertex tangent-cone condition holds trivially with
`α = 0`), yet at `x₀ = (1/2, 1/2) ∈ Δ₂` the solution exits `Δ₂` (`¬ IsPositivelyInvariantIVP f Δ₂`).
-/
theorem polytopeV_eq23_nonlinear_counterexample :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let Δ₂ : Set (EuclideanSpace ℝ (Fin 2)) := polytopeV v
    let dir : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let clamp01 : ℝ → ℝ := fun r ↦ max (0 : ℝ) (min (1 : ℝ) r)
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ (clamp01 (x 0) * clamp01 (x 1)) • dir
    (∀ t : ℝ, ∀ x ∈ Δ₂, f t x = (x 0 * x 1) • dir) ∧
    (Continuous (uncurry f) ∧ HasUniqueGlobalIVPOn f Δ₂) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i : Fin 3,
      ∃ α : Fin 3 → ℝ,
        (∀ j : Fin 3, j ≠ i → 0 ≤ α j) ∧
          f t₀ (v i) = ∑ j ∈ Finset.univ.erase i, α j • (v j - v i)) ∧
    ¬ IsPositivelyInvariantIVP f Δ₂ := by
  intro v Δ₂ dir clamp01 f
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = EuclideanSpace.single 0 1 := rfl
  have hv2 : v 2 = EuclideanSpace.single 1 1 := rfl
  have hΔ_coords : ∀ z ∈ Δ₂, 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 := by
    intro z hz
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := mem_polytopeV_iff.mp hz
    have hsum : θ 0 + θ 1 + θ 2 = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hθ1
    have hz0 : (∑ i : Fin 3, θ i • v i) 0 = θ 1 := by
      simp [Fin.sum_univ_three, hv0, hv1, hv2]
    have hz1 : (∑ i : Fin 3, θ i • v i) 1 = θ 2 := by
      simp [Fin.sum_univ_three, hv0, hv1, hv2]
    rw [hz0, hz1]
    exact ⟨hθ0 1, hθ0 2, by linarith [hθ0 0]⟩
  have hf_on_Δ : ∀ t : ℝ, ∀ x ∈ Δ₂, f t x = (x 0 * x 1) • dir := fun _ x hx ↦ by
    obtain ⟨hx0, hx1, hxsum⟩ := hΔ_coords x hx
    dsimp only [f, clamp01]
    rw [min_eq_right (by linarith), max_eq_right hx0,
      min_eq_right (by linarith), max_eq_right hx1]
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (clamp01 (x 0) * clamp01 (x 1)) • dir
  have hf_lip : LipschitzWith (2 * ‖dir‖₊) g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp only [g]
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hcoord_le : ∀ k : Fin 2, |clamp01 (x k) - clamp01 (y k)| ≤ dist x y := fun k ↦ by
      have hc1 : |clamp01 (x k) - clamp01 (y k)| ≤ dist (x k) (y k) := by
        simpa [Real.dist_eq] using lipschitzWith_max_zero_min_one.dist_le_mul (x k) (y k)
      have hc2 : dist (x k) (y k) ≤ dist x y := by
        rw [Real.dist_eq, dist_eq_norm]
        simpa using PiLp.norm_apply_le (x - y) k
      exact hc1.trans hc2
    have hdiff : |clamp01 (x 0) * clamp01 (x 1) - clamp01 (y 0) * clamp01 (y 1)| ≤
        2 * dist x y := by
      have hid : clamp01 (x 0) * clamp01 (x 1) - clamp01 (y 0) * clamp01 (y 1) =
          clamp01 (x 0) * (clamp01 (x 1) - clamp01 (y 1)) +
            (clamp01 (x 0) - clamp01 (y 0)) * clamp01 (y 1) := by ring
      rw [hid]
      calc |clamp01 (x 0) * (clamp01 (x 1) - clamp01 (y 1)) +
              (clamp01 (x 0) - clamp01 (y 0)) * clamp01 (y 1)|
          ≤ |clamp01 (x 0) * (clamp01 (x 1) - clamp01 (y 1))| +
              |(clamp01 (x 0) - clamp01 (y 0)) * clamp01 (y 1)| := abs_add_le _ _
        _ = |clamp01 (x 0)| * |clamp01 (x 1) - clamp01 (y 1)| +
              |clamp01 (x 0) - clamp01 (y 0)| * |clamp01 (y 1)| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * dist x y + dist x y * 1 :=
            add_le_add
              (mul_le_mul (abs_max_zero_min_one_le_one _) (hcoord_le 1) (abs_nonneg _) zero_le_one)
              (mul_le_mul (hcoord_le 0) (abs_max_zero_min_one_le_one _) (abs_nonneg _) dist_nonneg)
        _ = 2 * dist x y := by ring
    have hmul : |clamp01 (x 0) * clamp01 (x 1) - clamp01 (y 0) * clamp01 (y 1)| * ‖dir‖ ≤
        (2 * dist x y) * ‖dir‖ :=
      mul_le_mul_of_nonneg_right hdiff (norm_nonneg dir)
    simpa [NNReal.coe_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hf_eq_g : f = fun _ ↦ g := rfl
  have hf_cont : Continuous (uncurry f) := by
    rw [hf_eq_g]
    exact hf_lip.continuous.comp continuous_snd
  have hf_uniq : HasUniqueGlobalIVPOn f Δ₂ := by
    rw [hf_eq_g]
    exact hasUniqueGlobalIVPOn_autonomous_of_lipschitzWith hf_lip
  have hvert : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i : Fin 3,
      ∃ α : Fin 3 → ℝ,
        (∀ j : Fin 3, j ≠ i → 0 ≤ α j) ∧
          f t₀ (v i) = ∑ j ∈ Finset.univ.erase i, α j • (v j - v i) := by
    intro t₀ _ i
    refine ⟨0, fun _ _ ↦ le_rfl, ?_⟩
    rw [hf_on_Δ t₀ (v i) (mem_polytopeV_self v i)]
    fin_cases i <;> simp [hv0, hv1, hv2]
  have hnot_inv : ¬ IsPositivelyInvariantIVP f Δ₂ := by
    intro hinv
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • v 1 + (1 / 2 : ℝ) • v 2
    have hx₀_mem : x₀ ∈ Δ₂ := by
      refine mem_polytopeV_iff.mpr ⟨![0, 1 / 2, 1 / 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp [Fin.sum_univ_three]; norm_num
      · simp [x₀, Fin.sum_univ_three, hv0, hv1, hv2]
    obtain ⟨γ, hγ, -⟩ := hf_uniq 0 le_rfl x₀ hx₀_mem
    let s : ℝ → ℝ := fun t ↦ γ t 0 + γ t 1
    have hx₀_0 : x₀ 0 = 1 / 2 := by simp [x₀, hv1, hv2]
    have hx₀_1 : x₀ 1 = 1 / 2 := by simp [x₀, hv1, hv2]
    have hs0 : s 0 = 1 := by
      dsimp only [s]
      rw [hγ.init, hx₀_0, hx₀_1]; norm_num
    have hd0 : HasDerivWithinAt γ (f 0 x₀) (Ici (0 : ℝ)) 0 := by
      simpa only [hγ.init] using hγ.hasDerivWithinAt le_rfl
    have hcoord0 : HasDerivWithinAt (fun t ↦ γ t 0) ((f 0 x₀) 0) (Ici (0 : ℝ)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 hd0
    have hcoord1 : HasDerivWithinAt (fun t ↦ γ t 1) ((f 0 x₀) 1) (Ici (0 : ℝ)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 hd0
    have hderiv_val : (f 0 x₀) 0 + (f 0 x₀) 1 = 1 / 2 := by
      rw [hf_on_Δ 0 x₀ hx₀_mem, hx₀_0, hx₀_1]
      simp [dir]; norm_num
    have hs_deriv : HasDerivWithinAt s (1 / 2 : ℝ) (Ici (0 : ℝ)) 0 := by
      have hadd := hcoord0.add hcoord1
      rw [hderiv_val] at hadd
      exact hadd
    obtain ⟨t, ht_pos, hst⟩ :=
      exists_gt_zero_apply_gt_of_hasDerivWithinAt hs0 hs_deriv (by norm_num)
    have hγt_mem : γ t ∈ Δ₂ := hinv 0 le_rfl x₀ hx₀_mem γ hγ t ht_pos.le
    obtain ⟨_, _, hle1⟩ := hΔ_coords (γ t) hγt_mem
    dsimp only [s] at hst
    linarith
  exact ⟨hf_on_Δ, ⟨hf_cont, hf_uniq⟩, hvert, hnot_inv⟩

end PolytopeVInvariance

/-! ### 4. V-Form Polyhedral Cones and Metzler Nonnegative-Orthant Characterization -/

section PolyhedralConeVInvariance

variable {ℓ n : ℕ}

/-- **Theorem 3.10 (necessity at all ray generators for general systems)**: if
`Convex.polyhedralConeV xHat` is positively invariant under `f` with globally unique IVP
solutions on `polyhedralConeV xHat`, then at every `t₀ ≥ 0` and every generator ray `xHat i`,
`f t₀ (xHat i) = αHat • xHat i + ∑ j ∈ Finset.univ.erase i, α j • xHat j` for some `αHat : ℝ` and
`α j ≥ 0` (`j ≠ i`). -/
theorem isPositivelyInvariantIVP_polyhedralConeV_exists_ray_cone
    {xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : IsPositivelyInvariantIVP f (polyhedralConeV xHat))
    (huniq : HasUniqueGlobalIVPOn f (polyhedralConeV xHat))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin ℓ) :
    ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
      (∀ j : Fin ℓ, j ≠ i → 0 ≤ α j) ∧
        f t₀ (xHat i) = αHat • xHat i + ∑ j ∈ Finset.univ.erase i, α j • xHat j :=
  mem_posTangentConeAt_polyhedralConeV_iff.mp
    (hinv.mem_posTangentConeAt huniq ht₀ (mem_polyhedralConeV_self xHat i))

/-- **Theorem 3.10 (necessity in ray-difference form)**: equivalent necessity statement
`f t₀ (xHat i) = α i • xHat i + ∑ j ∈ Finset.univ.erase i, α j • (xHat j - xHat i)` with
`α j ≥ 0` (`j ≠ i`). -/
theorem isPositivelyInvariantIVP_polyhedralConeV_exists_diff
    {xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : IsPositivelyInvariantIVP f (polyhedralConeV xHat))
    (huniq : HasUniqueGlobalIVPOn f (polyhedralConeV xHat))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin ℓ) :
    ∃ α : Fin ℓ → ℝ,
      (∀ j : Fin ℓ, j ≠ i → 0 ≤ α j) ∧
        f t₀ (xHat i) = α i • xHat i + ∑ j ∈ Finset.univ.erase i, α j • (xHat j - xHat i) :=
  mem_posTangentConeAt_polyhedralConeV_iff_diff.mp
    (hinv.mem_posTangentConeAt huniq ht₀ (mem_polyhedralConeV_self xHat i))

/-- **Theorem 3.10 (exact equivalence for time-varying linear systems on V-polyhedral cones)**: for
a continuous time-varying linear system `f(t, z) = A(t) z`, `Convex.polyhedralConeV xHat` is
positively invariant from all `t₀ ≥ 0` if and only if the ray tangent-cone condition holds at every
generator ray `xHat i`. -/
theorem isPositivelyInvariantIVP_polyhedralConeV_linear_iff
    (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n))
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) :
    IsPositivelyInvariantIVP (fun t z ↦ (A t).toEuclideanLin z) (polyhedralConeV xHat) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i : Fin ℓ,
        ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
          (∀ j : Fin ℓ, j ≠ i → 0 ≤ α j) ∧
            (A t₀).toEuclideanLin (xHat i) =
              αHat • xHat i + ∑ j ∈ Finset.univ.erase i, α j • xHat j := by
  let f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t z ↦ (A t).toEuclideanLin z
  have hf_cont : ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ) := by
    simpa only [f, add_zero] using continuousOn_uncurry_matrix_affine hA
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n))))
  have huniq : HasUniqueGlobalIVPOn f (polyhedralConeV xHat) := by
    simpa only [f, add_zero] using hasUniqueGlobalIVPOn_matrix_affine hA
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n)))) (polyhedralConeV xHat)
  refine ⟨fun hinv _ ht₀ i ↦
    isPositivelyInvariantIVP_polyhedralConeV_exists_ray_cone hinv huniq ht₀ i, fun hray ↦ ?_⟩
  rw [isPositivelyInvariantIVP_iff_forall_mem_posTangentConeAt
    (isClosed_polyhedralConeV xHat) (convex_polyhedralConeV xHat) hf_cont huniq]
  intro t₀ ht₀ z hz
  obtain ⟨θHat, hθHat, rfl⟩ := mem_polyhedralConeV_iff.mp hz
  cases isEmpty_or_nonempty (Fin ℓ) with
  | inl hempty =>
      have h0 : (∑ i : Fin ℓ, θHat i • xHat i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ IsEmpty.elim hempty i
      rw [h0]
      refine mem_posTangentConeAt_of_add_smul_mem (convex_polyhedralConeV xHat)
        (zero_mem_polyhedralConeV xHat) zero_lt_one ?_
      have hf0 : f t₀ 0 = 0 := by simp [f]
      rw [one_smul, zero_add, hf0]
      exact zero_mem_polyhedralConeV xHat
  | inr hne =>
      have hex : ∀ i : Fin ℓ, ∃ δ : ℝ, 0 < δ ∧
          ∀ τ ∈ Icc (0 : ℝ) δ, xHat i + τ • f t₀ (xHat i) ∈ polyhedralConeV xHat := fun i ↦
        (mem_posTangentConeAt_polyhedralConeV_iff_exists_Icc xHat i).mp
          (mem_posTangentConeAt_polyhedralConeV_iff.mpr (hray t₀ ht₀ i))
      choose δ_fn hδ_pos hδ_mem using hex
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
      have hδ_gt : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
      have hstep_mem : ∀ i : Fin ℓ, xHat i + δ • f t₀ (xHat i) ∈ polyhedralConeV xHat := fun i ↦
        hδ_mem i δ ⟨hδ_gt.le, Finset.inf'_le δ_fn (Finset.mem_univ i)⟩
      have hlin : f t₀ (∑ i : Fin ℓ, θHat i • xHat i) =
          ∑ i : Fin ℓ, θHat i • f t₀ (xHat i) := by
        dsimp only [f]
        rw [map_sum]
        simp_rw [map_smul]
      have hcomb : (∑ i : Fin ℓ, θHat i • xHat i) + δ • f t₀ (∑ i : Fin ℓ, θHat i • xHat i) =
          ∑ i : Fin ℓ, θHat i • (xHat i + δ • f t₀ (xHat i)) := by
        rw [hlin, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_add, smul_smul, mul_comm, ← smul_smul]
      have hsum_mem : (∑ i : Fin ℓ, θHat i • xHat i) + δ • f t₀ (∑ i : Fin ℓ, θHat i • xHat i) ∈
          polyhedralConeV xHat := by
        rw [hcomb]
        induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
        | empty => simpa using zero_mem_polyhedralConeV xHat
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha]
            have h1 : θHat a • (xHat a + δ • f t₀ (xHat a)) ∈ polyhedralConeV xHat :=
              smul_mem_polyhedralConeV (hθHat a) (hstep_mem a)
            have hhalf := (convex_polyhedralConeV xHat) h1 ih
              (half_pos zero_lt_one).le (half_pos zero_lt_one).le (add_halves (1 : ℝ))
            have htwo := smul_mem_polyhedralConeV zero_le_two hhalf
            have hlin_id : (2 : ℝ) • ((1 / 2 : ℝ) • (θHat a • (xHat a + δ • f t₀ (xHat a))) +
                (1 / 2 : ℝ) • ∑ i ∈ s, θHat i • (xHat i + δ • f t₀ (xHat i))) =
                θHat a • (xHat a + δ • f t₀ (xHat a)) +
                  ∑ i ∈ s, θHat i • (xHat i + δ • f t₀ (xHat i)) := by module
            rwa [hlin_id] at htwo
      exact mem_posTangentConeAt_of_add_smul_mem (convex_polyhedralConeV xHat) hz hδ_gt hsum_mem

/-- **Theorem 3.10 (exact equivalence for autonomous linear systems on V-polyhedral cones)**: for
an autonomous linear vector field `g(z) = A z`, `Convex.polyhedralConeV xHat` is positively
invariant if and only if the ray tangent-cone condition holds at every generator ray `xHat i`. -/
theorem isPositivelyInvariantIVP_polyhedralConeV_autonomous_linear_iff
    (xHat : Fin ℓ → EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPositivelyInvariantIVP (fun _ z ↦ A.toEuclideanLin z) (polyhedralConeV xHat) ↔
      ∀ i : Fin ℓ,
        ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
          (∀ j : Fin ℓ, j ≠ i → 0 ≤ α j) ∧
            A.toEuclideanLin (xHat i) =
              αHat • xHat i + ∑ j ∈ Finset.univ.erase i, α j • xHat j := by
  rw [isPositivelyInvariantIVP_polyhedralConeV_linear_iff xHat continuousOn_const]
  exact ⟨fun h i ↦ h 0 le_rfl i, fun h _ _ i ↦ h i⟩

/-- **Corollary 3.11 (basis-ray necessity on the nonnegative orthant)**: if
`Convex.nonnegOrthantSet n` is positively invariant under `f` with globally unique IVP solutions,
then for every `t₀ ≥ 0` and every standard basis vector `eⁱ = EuclideanSpace.single i 1`, all
off-diagonal coordinates `(f t₀ (EuclideanSpace.single i 1)) j` (`j ≠ i`) are nonnegative. -/
theorem isPositivelyInvariantIVP_nonnegOrthantSet_single_nonneg
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hinv : IsPositivelyInvariantIVP f (nonnegOrthantSet n))
    (huniq : HasUniqueGlobalIVPOn f (nonnegOrthantSet n))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {i j : Fin n} (hji : j ≠ i) :
    0 ≤ (f t₀ (EuclideanSpace.single i (1 : ℝ))) j := by
  have hei : EuclideanSpace.single i (1 : ℝ) ∈ nonnegOrthantSet n :=
    mem_nonnegOrthantSet_iff.mpr fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
  exact mem_posTangentConeAt_nonnegOrthantSet_single_iff.mp
    (hinv.mem_posTangentConeAt huniq ht₀ hei) j hji

private lemma toEuclideanLin_single_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (A.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))) j = A j i := by
  change (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = A j i
  simp [_root_.Matrix.mulVec, dotProduct]

/-- **Corollary 3.11 (Metzler characterization for time-varying linear systems)**: a continuous
time-varying linear system `x'(t) = A(t) x(t)` leaves `Convex.nonnegOrthantSet n` positively
invariant from all `t₀ ≥ 0` if and only if `A(t₀)` is Metzler (`0 ≤ A t₀ j i` for all `j ≠ i`)
for every `t₀ ≥ 0`. -/
theorem isPositivelyInvariantIVP_nonnegOrthantSet_linear_iff
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Ici (0 : ℝ))) :
    IsPositivelyInvariantIVP (fun t z ↦ (A t).toEuclideanLin z) (nonnegOrthantSet n) ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i j : Fin n, j ≠ i → 0 ≤ A t₀ j i := by
  rw [nonnegOrthantSet_eq_polyhedralConeV n,
    isPositivelyInvariantIVP_polyhedralConeV_linear_iff
      (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) hA]
  refine forall₂_congr fun t₀ _ ↦ forall_congr' fun i ↦ ?_
  have hiff := mem_posTangentConeAt_nonnegOrthantSet_single_iff
    (i := i) (y := (A t₀).toEuclideanLin (EuclideanSpace.single i (1 : ℝ)))
  rw [nonnegOrthantSet_eq_polyhedralConeV n, mem_posTangentConeAt_polyhedralConeV_iff] at hiff
  rw [hiff]
  simp_rw [toEuclideanLin_single_apply (A t₀)]

/-- **Corollary 3.11 (Metzler characterization for autonomous linear systems)**: an autonomous
linear system `x'(t) = A x(t)` leaves `Convex.nonnegOrthantSet n` positively invariant if and only
if `A` is a Metzler matrix (`0 ≤ A j i` for all `j ≠ i`). -/
theorem isPositivelyInvariantIVP_nonnegOrthantSet_autonomous_linear_iff
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPositivelyInvariantIVP (fun _ z ↦ A.toEuclideanLin z) (nonnegOrthantSet n) ↔
      ∀ i j : Fin n, j ≠ i → 0 ≤ A j i := by
  rw [isPositivelyInvariantIVP_nonnegOrthantSet_linear_iff continuousOn_const]
  exact ⟨fun h i j hji ↦ h 0 le_rfl i j hji, fun h _ _ i j hji ↦ h i j hji⟩

/-- **Counterexample to sufficiency in Corollary 3.11 / Theorem 3.10 for inhomogeneous affine
systems**: on `Convex.nonnegOrthantSet 2`, the affine vector field
`f(t, (x₁, x₂)) = (x₂ - 1, x₁ - 1)` has globally unique IVP solutions and satisfies the basis-ray
condition `0 ≤ (f t eⁱ) j` (`j ≠ i`) at both `e⁰ = (1, 0)` and `e¹ = (0, 1)`, yet
`f(t, 0) = (-1, -1) ∉ nonnegOrthantSet 2` and trajectories starting at `0` exit
`nonnegOrthantSet 2` (`¬ IsPositivelyInvariantIVP f (nonnegOrthantSet 2)`). -/
theorem nonnegOrthantSet_eq25_affine_counterexample :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ EuclideanSpace.single 0 (x 1 - 1) + EuclideanSpace.single 1 (x 0 - 1)
    (Continuous (uncurry f) ∧ HasUniqueGlobalIVPOn f (nonnegOrthantSet 2)) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i j : Fin 2, j ≠ i →
      0 ≤ (f t₀ (EuclideanSpace.single i (1 : ℝ))) j) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → f t₀ 0 ∉ nonnegOrthantSet 2) ∧
    ¬ IsPositivelyInvariantIVP f (nonnegOrthantSet 2) := by
  intro f
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let c : EuclideanSpace ℝ (Fin 2) :=
    -(EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
  have hf_eq : ∀ t x, f t x = A.toEuclideanLin x + c := fun _ x ↦ by
    ext i; fin_cases i <;>
      simp [f, A, c, _root_.Matrix.toEuclideanLin, _root_.Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, sub_eq_add_neg, add_comm]
  have hf_cont : Continuous (uncurry f) := by
    have hfun : uncurry f = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin p.2 + c := by
      ext p i; exact congrArg (· i) (hf_eq p.1 p.2)
    rw [hfun]
    exact ((LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).comp continuous_snd).add
      continuous_const
  have hf_uniq : HasUniqueGlobalIVPOn f (nonnegOrthantSet 2) := by
    have hfun : f = fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
        ((fun _ : ℝ ↦ A) t).toEuclideanLin x + (fun _ : ℝ ↦ c) t :=
      funext fun t ↦ funext fun x ↦ hf_eq t x
    rw [hfun]
    exact hasUniqueGlobalIVPOn_matrix_affine continuousOn_const continuousOn_const
      (nonnegOrthantSet 2)
  have hbasis : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ i j : Fin 2, j ≠ i →
      0 ≤ (f t₀ (EuclideanSpace.single i (1 : ℝ))) j := by
    intro _ _ i j hji
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · simp [f]
    · simp [f]
    · exact absurd rfl hji
  have hzero_out : ∀ t₀ : ℝ, 0 ≤ t₀ → f t₀ 0 ∉ nonnegOrthantSet 2 := by
    intro t₀ _ hmem
    have h0 : 0 ≤ (f t₀ 0) 0 := (mem_nonnegOrthantSet_iff.mp hmem) 0
    dsimp only [f] at h0
    simp at h0
    norm_num at h0
  have hnot_inv : ¬ IsPositivelyInvariantIVP f (nonnegOrthantSet 2) := by
    intro hinv
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthantSet 2 :=
      mem_nonnegOrthantSet_iff.mpr fun _ ↦ le_rfl
    obtain ⟨γ, hγ, -⟩ := hf_uniq 0 le_rfl 0 h0_mem
    have hd0 : HasDerivWithinAt γ (f 0 0) (Ici (0 : ℝ)) 0 := by
      simpa only [hγ.init] using hγ.hasDerivWithinAt le_rfl
    have hcoord0 : HasDerivWithinAt (fun t ↦ γ t 0) ((f 0 0) 0) (Ici (0 : ℝ)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt 0 hd0
    have hf00 : (f 0 0) 0 = -1 := by simp [f]
    rw [hf00] at hcoord0
    have hinit0 : γ 0 0 = 0 := by simp [hγ.init]
    obtain ⟨t, ht_pos, hlt⟩ :=
      exists_gt_zero_apply_lt_of_hasDerivWithinAt hinit0 hcoord0 (by norm_num)
    have hγt_mem : γ t ∈ nonnegOrthantSet 2 := hinv 0 le_rfl 0 h0_mem γ hγ t ht_pos.le
    linarith [(mem_nonnegOrthantSet_iff.mp hγt_mem) 0]
  exact ⟨⟨hf_cont, hf_uniq⟩, hbasis, hzero_out, hnot_inv⟩

end PolyhedralConeVInvariance

end

end Papers.arxiv_2207_05429.Invariance

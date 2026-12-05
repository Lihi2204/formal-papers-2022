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

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Papers.arxiv_2207_05429.ConvexSets

import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Optimization.Conic.FinitelyGenerated
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Tangent Cones of Classical Convex Sets in Euclidean Space

This module formalizes Section 3.1 ("Tangent Cones") of Yunfei Song, *Positive Invariance Condition
for Continuous Dynamical Systems Based on Nagumo Theorem* (`arXiv:2207.05429v1`), in Lean with
standard axioms.

Using Mathlib's Bouligand tangent cone `posTangentConeAt` on `EuclideanSpace ℝ (Fin n)`, we derive
explicit algebraic characterizations, local radial feasibility equivalences, and lineality
properties for every family of convex sets introduced in `Papers.arxiv_2207_05429.ConvexSets`:

1. **Interior points**: at any interior point `x ∈ interior S`, `posTangentConeAt S x = Set.univ`
   (`ODE.tangentConeAt_eq_univ_of_mem_interior`), specialized to strict-inequality loci of
   H-polyhedra, the positive orthant interior, ellipsoid interiors, and Lorentz cone interiors.
2. **H-form polyhedra, polyhedral cones, and the nonnegative orthant**: active-constraint half-space
   intersections for `Convex.polyhedronH` and `Convex.polyhedralConeH`, single-active-constraint
   half-space reduction, local straight-line segment feasibility, and the coordinatewise zero-index
   tangent cone of `Convex.nonnegOrthantSet`.
3. **V-form polytopes, polyhedral cones, and standard basis rays**: finitely generated conic-hull
   formulas for `Convex.polytopeV` at any generator `x i` (with salience / line-freeness when `x i`
   is an extreme point) and for `Convex.polyhedralConeV` at any ray generator `x i` (in both shifted
   and difference forms, containing the full line spanned by `x i`), together with specialization to
   the coordinate basis rays `EuclideanSpace.single i 1` of `Convex.nonnegOrthantSet`.
4. **Ellipsoids and Lorentz cones**: exact tangent half-space and tangent hyperplane lineality space
   at boundary points of `Convex.ellipsoidSet`, Stern–Wolkowicz self-duality and vertex tangent cone
   at `0` for `Convex.lorentzConeSet`, smooth-mantle tangent half-space and lineality space at
   nonzero boundary points of `Convex.lorentzConeSet`, two-ray boundary decomposition of every
   Lorentz cone vector for `2 ≤ n`, and concrete counterexamples witnessing the quantifier
   discrepancies in the literal display of Theorem 3.6.

## Main declarations

- **Interior tangent cones**: `Convex.posTangentConeAt_polyhedronH_of_strict`,
  `Convex.posTangentConeAt_nonnegOrthantSet_of_pos`,
  `Convex.posTangentConeAt_ellipsoidSet_of_lt_one`, `Convex.posTangentConeAt_ellipsoidSet_zero`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_lt_zero`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_self`.
- **H-polyhedra, H-polyhedral cones, and H-orthant**: `Convex.posTangentConeAt_polyhedronH`,
  `Convex.posTangentConeAt_polyhedronH_of_mem_frontier`,
  `Convex.mem_posTangentConeAt_polyhedronH_iff`,
  `Convex.mem_posTangentConeAt_polyhedronH_iff_exists_Icc`,
  `Convex.posTangentConeAt_polyhedronH_of_activeConstraintsH_eq_singleton`,
  `Convex.posTangentConeAt_polyhedralConeH`,
  `Convex.posTangentConeAt_polyhedralConeH_of_mem_frontier`,
  `Convex.mem_posTangentConeAt_polyhedralConeH_iff`,
  `Convex.mem_posTangentConeAt_polyhedralConeH_iff_exists_Icc`,
  `Convex.posTangentConeAt_polyhedralConeH_zero`, `Convex.posTangentConeAt_nonnegOrthantSet`,
  `Convex.posTangentConeAt_nonnegOrthantSet_of_mem_frontier`,
  `Convex.mem_posTangentConeAt_nonnegOrthantSet_iff`.
- **V-polytopes, V-polyhedral cones, and V-orthant basis rays**:
  `Convex.posTangentConeAt_polytopeV`, `Convex.mem_posTangentConeAt_polytopeV_iff`,
  `Convex.mem_posTangentConeAt_polytopeV_iff_exists_Icc`,
  `Convex.eq_zero_of_mem_of_neg_mem_posTangentConeAt_polytopeV`,
  `Convex.posTangentConeAt_polyhedralConeV`, `Convex.mem_posTangentConeAt_polyhedralConeV_iff`,
  `Convex.posTangentConeAt_polyhedralConeV_eq_diff`,
  `Convex.mem_posTangentConeAt_polyhedralConeV_iff_diff`,
  `Convex.mem_posTangentConeAt_polyhedralConeV_iff_exists_Icc`,
  `Convex.smul_self_mem_posTangentConeAt_polyhedralConeV`,
  `Convex.posTangentConeAt_polyhedralConeV_zero`, `Convex.posTangentConeAt_nonnegOrthantSet_single`,
  `Convex.mem_posTangentConeAt_nonnegOrthantSet_single_iff`.
- **Ellipsoids, Lorentz cones, and statement discrepancy witnesses**:
  `Convex.posTangentConeAt_ellipsoidSet_of_mem_frontier`,
  `Convex.mem_posTangentConeAt_ellipsoidSet_iff_of_mem_frontier`,
  `Convex.posTangentConeAt_ellipsoidSet_inter_neg_of_mem_frontier`,
  `Convex.IsLorentzMatrix.setOf_forall_lorentzConeSet_dotProduct_nonpos`,
  `Convex.posTangentConeAt_lorentzConeSet_zero`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_zero_eq_setOf_forall`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero`,
  `Convex.IsLorentzMatrix.mem_posTangentConeAt_lorentzConeSet_iff_of_mem_frontier_ne_zero`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_inter_neg_of_mem_frontier_ne_zero`,
  `Convex.IsLorentzMatrix.exists_mem_frontier_add_eq`,
  `Convex.ellipsoid_eq12_quantified_counterexample`,
  `Convex.lorentzCone_eq12_mantle_and_vertex_counterexample`.

## Source correspondence

Anchored to `invariancecondition.tex` (`arXiv:2207.05429v1`,
Section 3.1, lines 328–466):
- Interior-point tangent cone remark (lines 333–336): `ODE.tangentConeAt_eq_univ_of_mem_interior`
  with `Convex.posTangentConeAt_polyhedronH_of_strict`,
  `Convex.posTangentConeAt_nonnegOrthantSet_of_pos`,
  `Convex.posTangentConeAt_ellipsoidSet_of_lt_one`, and
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_lt_zero`.
- Theorem 3.1 (`\label{icthm1}`, lines 338–357) and single-constraint half-space
  remark (lines 358–361): `Convex.posTangentConeAt_polyhedronH`,
  `Convex.posTangentConeAt_polyhedronH_of_mem_frontier`,
  `Convex.mem_posTangentConeAt_polyhedronH_iff_exists_Icc`,
  `Convex.posTangentConeAt_polyhedralConeH`, and
  `Convex.posTangentConeAt_polyhedronH_of_activeConstraintsH_eq_singleton`.
- Corollary 3.2 (`\label{3eq13}`, lines 364–374): `Convex.posTangentConeAt_nonnegOrthantSet` and
  `Convex.posTangentConeAt_nonnegOrthantSet_of_mem_frontier`.
- Theorem 3.3 (lines 391–400) and extreme-point line-freeness remark (lines 424–425):
  `Convex.posTangentConeAt_polytopeV`, `Convex.mem_posTangentConeAt_polytopeV_iff_exists_Icc`, and
  `Convex.eq_zero_of_mem_of_neg_mem_posTangentConeAt_polytopeV`.
- Theorem 3.4 (`\label{3eq11}`, lines 402–422) and extreme-ray line remark (lines 426–427):
  `Convex.posTangentConeAt_polyhedralConeV`, `Convex.posTangentConeAt_polyhedralConeV_eq_diff`,
  `Convex.mem_posTangentConeAt_polyhedralConeV_iff_exists_Icc`, and
  `Convex.smul_self_mem_posTangentConeAt_polyhedralConeV`.
- Corollary 3.5 (`\label{3eq14}`, lines 430–442):
  `Convex.posTangentConeAt_nonnegOrthantSet_single`.
- Smooth tangent-space prose (lines 447–452) and Theorem 3.6 (`\label{3eq12}`, lines 455–465):
  `Convex.posTangentConeAt_ellipsoidSet_of_mem_frontier`,
  `Convex.posTangentConeAt_ellipsoidSet_inter_neg_of_mem_frontier`,
  `Convex.IsLorentzMatrix.setOf_forall_lorentzConeSet_dotProduct_nonpos`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_zero_eq_setOf_forall`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero`,
  `Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_inter_neg_of_mem_frontier_ne_zero`, and
  `Convex.IsLorentzMatrix.exists_mem_frontier_add_eq`.

## Formalization Notes

- **Quantifier collision and vertex/mantle split in Theorem 3.6 (`arXiv:2207.05429v1`, lines
  455–465)**:
  Equation (12) writes
  `T_E(x) (or T_{C_L}) = {y ∈ ℝ^n | y^T Q x ≤ 0, for all x ∈ E (or C_L)}`, reusing the boundary
  base-point symbol `x` as a universally quantified variable over the entire set:
  1. *Ellipsoids*: at any boundary point `x ∈ ∂E` (`x^T Q x = 1`), the tangent cone is the
     unquantified outer-normal half-space `{y ∈ ℝ^n | y^T Q x ≤ 0}`
     (`Convex.posTangentConeAt_ellipsoidSet_of_mem_frontier`), matching lines 450–452 and downstream
     Section 3.2. Universally quantifying over all `z ∈ E` collapses
     `{y | ∀ z ∈ E, y^T Q z ≤ 0}` to `{0}`, which differs from `T_E(x)` as witnessed on the unit
     disk in `ℝ^2` by `Convex.ellipsoid_eq12_quantified_counterexample`.
  2. *Lorentz cones*: as noted on lines 447–449, `∂C_L` is smooth away from the vertex `0` and
     nonsmooth at `0`, so the tangent cone splits into two regimes: at the vertex `0 ∈ ∂C_L`,
     `T_{C_L}(0) = C_L = {y ∈ ℝ^n | ∀ z ∈ C_L, y^T Q z ≤ 0}` by Stern–Wolkowicz self-duality
     (`Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_zero_eq_setOf_forall`), whereas
     `{y | y^T Q 0 ≤ 0} = ℝ^n` is strictly larger; at any nonzero mantle point `x ∈ ∂C_L \ {0}`,
     `T_{C_L}(x) = {y ∈ ℝ^n | y^T Q x ≤ 0}`
     (`Convex.IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero`), whereas the
     universally quantified formula yields `C_L` (strictly smaller, missing `-x ∈ T_{C_L}(x)`). Both
     Lorentz cases are witnessed on `ℝ^2` by
     `Convex.lorentzCone_eq12_mantle_and_vertex_counterexample`.
- **Minor summation-limit and symbol typographical notes (`arXiv:2207.05429v1`, lines 408–437)**:
  Equations (`\label{3eq11}`, line 408) and line 417 write upper summation index `k` while declaring
  `j = 1, 2, ..., ℓ` (with line 415 writing `T_{C_P}` and `T_P(x^i)` for `C_P` and
  `T_{C_P}(x^i)`), and Corollary 3.5 (`\label{3eq14}`, line 436) writes `T_{ℝ_+^n}(x)` on the
  left-hand side for the tangent cone at `e^i`.
-/

@[expose] public section

namespace Papers.arxiv_2207_05429.Convex

noncomputable section

open Filter Set
open scoped _root_.Matrix Pointwise InnerProductSpace NNReal Topology

/-! ### 1. Shared Convex Tangent Cone and Bilinear Form Helpers -/

section Helpers

variable {n : ℕ}

private lemma mem_posTangentConeAt_of_add_smul_mem {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) {t : ℝ} (ht : 0 < t)
    (hmem : x + t • y ∈ S) : y ∈ posTangentConeAt S x := by
  have hsub : (x + t • y) - x ∈ posTangentConeAt S x :=
    ODE.sub_mem_tangentConeAt_of_convex hS hx hmem
  have hsmul := VariationalAnalysis.smul_mem_posTangentConeAt hsub (inv_nonneg.mpr ht.le)
  rwa [add_sub_cancel_left, inv_smul_smul₀ ht.ne'] at hsmul
private lemma mem_posTangentConeAt_of_exists_Icc_mem {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Convex ℝ S) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S)
    (h : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • y ∈ S) : y ∈ posTangentConeAt S x := by
  rcases h with ⟨δ, hδ, hmem⟩
  exact mem_posTangentConeAt_of_add_smul_mem hS hx hδ (hmem δ ⟨hδ.le, le_rfl⟩)
private lemma tendsto_add_one_div_smul (y u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ y + (1 / (k + 1 : ℝ)) • u) atTop (𝓝 y) := by
  have h := (tendsto_const_nhds (x := y)).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u)
  rwa [zero_smul, add_zero] at h
private lemma continuous_dotProduct_const (v : Fin n → ℝ) :
    Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ v := by
  have hEq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ v) =
      fun z ↦ ⟪z, WithLp.toLp 2 v⟫_ℝ := funext fun z ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hEq ▸ continuous_id.inner continuous_const
private lemma isClosed_setOf_dotProduct_nonpos (v : Fin n → ℝ) :
    IsClosed {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ v ≤ 0} :=
  isClosed_le (continuous_dotProduct_const v) continuous_const
private lemma inter_neg_setOf_dotProduct_nonpos (v : Fin n → ℝ) :
    {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ v ≤ 0} ∩
        -{y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ v ≤ 0} =
      {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ v = 0} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_ofPred_eq, WithLp.ofLp_neg, neg_dotProduct,
    neg_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
private lemma dotProduct_mulVec_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQs : Q.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) : x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) = y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQs.eq, dotProduct_comm]
private lemma dotProduct_mulVec_add_smul {Q : Matrix (Fin n) (Fin n) ℝ} (hQs : Q.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (x + t • y).ofLp ⬝ᵥ (Q *ᵥ (x + t • y).ofLp) =
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + 2 * t * (y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) +
        t ^ 2 * (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm hQs x y]; ring
private lemma dotProduct_mulVec_sub {Q : Matrix (Fin n) (Fin n) ℝ} (hQs : Q.IsSymm)
    (z x : EuclideanSpace ℝ (Fin n)) :
    (z - x).ofLp ⬝ᵥ (Q *ᵥ (z - x).ofLp) =
      z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) - 2 * (z.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  have h := dotProduct_mulVec_add_smul hQs z x (-1)
  have hsub : z + (-1 : ℝ) • x = z - x := by module
  rw [hsub, dotProduct_mulVec_symm hQs x z] at h; linarith
private lemma quadForm_add_smul_le_of_dotProduct_lt_zero {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQs : Q.IsSymm) {x v : EuclideanSpace ℝ (Fin n)} (hv : v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 0)
    {t : ℝ} (ht_nonneg : 0 ≤ t)
    (ht_le : t ≤ -(v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) / (|v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)| + 1)) :
    (x + t • v).ofLp ⬝ᵥ (Q *ᵥ (x + t • v).ofLp) ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  let a : ℝ := -(v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp))
  let b : ℝ := |v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)|
  have hden : 0 < b + 1 := by positivity
  have htb : t * b ≤ a := by
    have hmul : t * (b + 1) ≤ a := (le_div_iff₀ hden).mp ht_le
    nlinarith
  have htsq : t ^ 2 * (v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) ≤ t ^ 2 * b :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
  rw [dotProduct_mulVec_add_smul hQs x v t]
  have hlin : 2 * t * (v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) = -(2 * t * a) := by dsimp [a]; ring
  rw [hlin]; nlinarith

end Helpers

/-! ### 2. Interior Point Tangent Cones -/

section InteriorCones

variable {m n : ℕ}

/-- At any point `x` satisfying `(G x)_i < b_i` for all `i`, `posTangentConeAt (polyhedronH G b) x`
is `Set.univ`. -/
theorem posTangentConeAt_polyhedronH_of_strict {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin m, (G *ᵥ x.ofLp) i < b i) :
    posTangentConeAt (polyhedronH G b) x = Set.univ :=
  ODE.tangentConeAt_eq_univ_of_mem_interior (strict_subset_interior_polyhedronH G b hx)
/-- At any strictly positive vector `x`, `posTangentConeAt (nonnegOrthantSet n) x = Set.univ`. -/
theorem posTangentConeAt_nonnegOrthantSet_of_pos {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 < x i) :
    posTangentConeAt (nonnegOrthantSet n) x = Set.univ :=
  ODE.tangentConeAt_eq_univ_of_mem_interior ((interior_nonnegOrthantSet n).symm ▸ hx)
/-- At any interior point `x` of `ellipsoidSet Q` (`x^T Q x < 1`), the tangent cone is `Set.univ`.
-/
theorem posTangentConeAt_ellipsoidSet_of_lt_one {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 1) :
    posTangentConeAt (ellipsoidSet Q) x = Set.univ :=
  ODE.tangentConeAt_eq_univ_of_mem_interior ((interior_ellipsoidSet hQ).symm ▸ hx)
/-- At the origin `0`, `posTangentConeAt (ellipsoidSet Q) 0 = Set.univ` for positive definite `Q`.
-/
theorem posTangentConeAt_ellipsoidSet_zero {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    posTangentConeAt (ellipsoidSet Q) 0 = Set.univ :=
  ODE.tangentConeAt_eq_univ_of_mem_interior (zero_mem_interior_ellipsoidSet hQ)
/-- At any point `x` in the strict Lorentz cone interior (`x^T Q x < 0` and `x^T Q u < 0`), the
Bouligand tangent cone to `Convex.lorentzConeSet Q u` is `Set.univ`. -/
theorem IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_lt_zero
    {Q : Matrix (Fin n) (Fin n) ℝ} {u x : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u)
    (hx_quad : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 0) (hx_axis : x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) < 0) :
    posTangentConeAt (lorentzConeSet Q u) x = Set.univ := by
  refine ODE.tangentConeAt_eq_univ_of_mem_interior ?_
  rw [hQ.interior_lorentzConeSet]; exact ⟨hx_quad, hx_axis⟩
/-- At the axis vector `u`, `posTangentConeAt (lorentzConeSet Q u) u = Set.univ`. -/
theorem IsLorentzMatrix.posTangentConeAt_lorentzConeSet_self {Q : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u) :
    posTangentConeAt (lorentzConeSet Q u) u = Set.univ :=
  ODE.tangentConeAt_eq_univ_of_mem_interior hQ.self_mem_interior_lorentzConeSet

end InteriorCones

/-! ### 3. H-Polyhedra, H-Polyhedral Cones, and the Nonnegative Orthant -/

section PolyhedronHTangent

variable {m n : ℕ}

private lemma exists_Icc_mem_polyhedronH_of_active_nonpos {G : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedronH G b)
    (hy : ∀ i ∈ activeConstraintsH G b x, (G *ᵥ y.ofLp) i ≤ 0) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • y ∈ polyhedronH G b := by
  classical
  let stepBound : Fin m → ℝ := fun i ↦
    if (G *ᵥ x.ofLp) i = b i then 1
    else if (G *ᵥ y.ofLp) i ≤ 0 then 1
    else (b i - (G *ᵥ x.ofLp) i) / (G *ᵥ y.ofLp) i
  have hstep_pos : ∀ i : Fin m, 0 < stepBound i := fun i ↦ by
    dsimp only [stepBound]; split_ifs with hact hyi
    · exact one_pos
    · exact one_pos
    · push Not at hyi
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (mem_polyhedronH_iff.mp hx i) hact)) hyi
  let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image stepBound)
  have hSne : S.Nonempty := Finset.insert_nonempty 1 _
  let δ : ℝ := S.min' hSne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ S := Finset.min'_mem S hSne
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with h1 | ⟨i, hi⟩
    · rw [h1]; exact one_pos
    · rw [← hi]; exact hstep_pos i
  refine ⟨δ, hδ_pos, fun t ht ↦ mem_polyhedronH_iff.mpr fun i ↦ ?_⟩
  have ht_le : t ≤ stepBound i := ht.2.trans (Finset.min'_le S (stepBound i) (by simp [S]))
  have hlin : (G *ᵥ (x + t • y).ofLp) i = (G *ᵥ x.ofLp) i + t * (G *ᵥ y.ofLp) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin]
  by_cases hact : (G *ᵥ x.ofLp) i = b i
  · have hyi : (G *ᵥ y.ofLp) i ≤ 0 := hy i (mem_activeConstraintsH_iff.mpr hact)
    nlinarith [ht.1]
  · by_cases hyi : (G *ᵥ y.ofLp) i ≤ 0
    · nlinarith [mem_polyhedronH_iff.mp hx i, ht.1]
    · push Not at hyi
      have hsb : stepBound i = (b i - (G *ᵥ x.ofLp) i) / (G *ᵥ y.ofLp) i := by
        simp [stepBound, hact, not_le.mpr hyi]
      rw [hsb, le_div_iff₀ hyi] at ht_le; linarith
/-- For any `x ∈ polyhedronH G b`, the Bouligand tangent cone at `x` is cut out by the homogeneous
linear inequalities `(G y)_i ≤ 0` indexed by `i ∈ activeConstraintsH G b x`. -/
theorem posTangentConeAt_polyhedronH {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedronH G b) :
    posTangentConeAt (polyhedronH G b) x =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i ∈ activeConstraintsH G b x, (G *ᵥ y.ofLp) i ≤ 0} := by
  apply Subset.antisymm
  · intro y hy i hi
    have hact : (G *ᵥ x.ofLp) i = b i := mem_activeConstraintsH_iff.mp hi
    obtain ⟨h, w, hh_pos, -, hw, hmem⟩ :=
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hy
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ (G *ᵥ z.ofLp) i :=
      (LinearMap.toContinuousLinearMap ((EuclideanSpace.proj i).toLinearMap.comp
        G.toEuclideanLin)).continuous
    refine isClosed_Iic.mem_of_tendsto (hcont.tendsto y |>.comp hw)
      (Eventually.of_forall fun k ↦ ?_)
    have hle : (G *ᵥ (x + h k • w k).ofLp) i ≤ b i := mem_polyhedronH_iff.mp (hmem k) i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hact] at hle
    dsimp only [Function.comp_def]
    exact nonpos_of_mul_nonpos_right (by linarith) (hh_pos k)
  · intro y hy
    exact mem_posTangentConeAt_of_exists_Icc_mem (convex_polyhedronH G b) hx
      (exists_Icc_mem_polyhedronH_of_active_nonpos hx hy)
/-- Active-constraint tangent cone formula at any boundary point `x ∈ frontier (polyhedronH G b)`.
-/
theorem posTangentConeAt_polyhedronH_of_mem_frontier {G : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (polyhedronH G b)) :
    posTangentConeAt (polyhedronH G b) x =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i ∈ activeConstraintsH G b x, (G *ᵥ y.ofLp) i ≤ 0} :=
  posTangentConeAt_polyhedronH (mem_polyhedronH_of_mem_frontier hx)
theorem mem_posTangentConeAt_polyhedronH_iff {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedronH G b) :
    y ∈ posTangentConeAt (polyhedronH G b) x ↔
      ∀ i ∈ activeConstraintsH G b x, (G *ᵥ y.ofLp) i ≤ 0 := by
  rw [posTangentConeAt_polyhedronH hx, Set.mem_ofPred_eq]
/-- Local radial feasibility equivalence for `polyhedronH G b` at `x ∈ polyhedronH G b`. -/
theorem mem_posTangentConeAt_polyhedronH_iff_exists_Icc {G : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedronH G b) :
    y ∈ posTangentConeAt (polyhedronH G b) x ↔
      ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • y ∈ polyhedronH G b :=
  ⟨fun hy ↦ exists_Icc_mem_polyhedronH_of_active_nonpos hx
      ((mem_posTangentConeAt_polyhedronH_iff hx).mp hy),
    mem_posTangentConeAt_of_exists_Icc_mem (convex_polyhedronH G b) hx⟩
/-- When a single linear constraint `i₀` is active at `x ∈ polyhedronH G b`, the tangent cone
`posTangentConeAt (polyhedronH G b) x` reduces to the closed half-space `{y | (G y)_{i₀} ≤ 0}`. -/
theorem posTangentConeAt_polyhedronH_of_activeConstraintsH_eq_singleton
    {G : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} {i₀ : Fin m}
    (hx : x ∈ polyhedronH G b) (hact : activeConstraintsH G b x = {i₀}) :
    posTangentConeAt (polyhedronH G b) x =
      {y : EuclideanSpace ℝ (Fin n) | (G *ᵥ y.ofLp) i₀ ≤ 0} := by
  rw [posTangentConeAt_polyhedronH hx, hact]; simp
/-- For any `x ∈ polyhedralConeH G`, `posTangentConeAt (polyhedralConeH G) x` consists of all `y`
satisfying `(G y)_i ≤ 0` whenever `(G x)_i = 0`. -/
theorem posTangentConeAt_polyhedralConeH {G : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedralConeH G) :
    posTangentConeAt (polyhedralConeH G) x =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, (G *ᵥ x.ofLp) i = 0 → (G *ᵥ y.ofLp) i ≤ 0} := by
  rw [polyhedralConeH_def] at hx ⊢
  rw [posTangentConeAt_polyhedronH hx]; ext y; simp [mem_activeConstraintsH_iff]
/-- Active-constraint tangent cone formula at `x ∈ frontier (polyhedralConeH G)`. -/
theorem posTangentConeAt_polyhedralConeH_of_mem_frontier {G : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (polyhedralConeH G)) :
    posTangentConeAt (polyhedralConeH G) x =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, (G *ᵥ x.ofLp) i = 0 → (G *ᵥ y.ofLp) i ≤ 0} :=
  posTangentConeAt_polyhedralConeH ((isClosed_polyhedralConeH G).frontier_subset hx)
theorem mem_posTangentConeAt_polyhedralConeH_iff {G : Matrix (Fin m) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedralConeH G) :
    y ∈ posTangentConeAt (polyhedralConeH G) x ↔
      ∀ i : Fin m, (G *ᵥ x.ofLp) i = 0 → (G *ᵥ y.ofLp) i ≤ 0 := by
  rw [posTangentConeAt_polyhedralConeH hx, Set.mem_ofPred_eq]
/-- Local radial feasibility equivalence for `polyhedralConeH G` at `x ∈ polyhedralConeH G`. -/
theorem mem_posTangentConeAt_polyhedralConeH_iff_exists_Icc {G : Matrix (Fin m) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ polyhedralConeH G) :
    y ∈ posTangentConeAt (polyhedralConeH G) x ↔
      ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • y ∈ polyhedralConeH G := by
  rw [polyhedralConeH_def] at hx ⊢; exact mem_posTangentConeAt_polyhedronH_iff_exists_Icc hx
/-- At the origin `0`, `posTangentConeAt (polyhedralConeH G) 0 = polyhedralConeH G`. -/
theorem posTangentConeAt_polyhedralConeH_zero (G : Matrix (Fin m) (Fin n) ℝ) :
    posTangentConeAt (polyhedralConeH G) 0 = polyhedralConeH G := by
  rw [posTangentConeAt_polyhedralConeH (zero_mem_polyhedralConeH G)]
  ext y; simp [mem_polyhedralConeH_iff]
/-- For any `x ∈ nonnegOrthantSet n`, `posTangentConeAt (nonnegOrthantSet n) x` consists of all
vectors `y` with `0 ≤ y i` whenever `x i = 0`. -/
theorem posTangentConeAt_nonnegOrthantSet {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthantSet n) :
    posTangentConeAt (nonnegOrthantSet n) x =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i = 0 → 0 ≤ y i} := by
  rw [nonnegOrthantSet_eq_polyhedralConeH n] at hx ⊢
  rw [posTangentConeAt_polyhedralConeH hx]; ext y; simp [Matrix.neg_mulVec, Matrix.one_mulVec]
/-- Coordinatewise tangent cone formula at `x ∈ frontier (nonnegOrthantSet n)`. -/
theorem posTangentConeAt_nonnegOrthantSet_of_mem_frontier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (nonnegOrthantSet n)) :
    posTangentConeAt (nonnegOrthantSet n) x =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i = 0 → 0 ≤ y i} :=
  posTangentConeAt_nonnegOrthantSet ((isClosed_nonnegOrthantSet n).frontier_subset hx)
theorem mem_posTangentConeAt_nonnegOrthantSet_iff {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthantSet n) :
    y ∈ posTangentConeAt (nonnegOrthantSet n) x ↔ ∀ i : Fin n, x i = 0 → 0 ≤ y i := by
  rw [posTangentConeAt_nonnegOrthantSet hx, Set.mem_ofPred_eq]

end PolyhedronHTangent

/-! ### 4. V-Polytope Vertex Tangent Cones and Extreme-Point Salience -/

section PolytopeVTangent

variable {ℓ₁ n : ℕ}

private lemma polytopeV_cone_eq_fgSpan (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ₁) :
    {y : EuclideanSpace ℝ (Fin n) | ∃ α : Fin ℓ₁ → ℝ,
      (∀ j, j ≠ i → 0 ≤ α j) ∧ y = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i)} =
      (ProperCone.fgSpan (fun j : Fin ℓ₁ ↦ x j - x i) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext y; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, ProperCone.mem_fgSpan_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨fun j ↦ if j = i then 0 else α j, fun j ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hj
      · exact le_rfl
      · exact hα j hj
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam, fun j _ ↦ hlam j, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
private lemma exists_Icc_mem_polytopeV_of_cone {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)} {i : Fin ℓ₁}
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∃ α : Fin ℓ₁ → ℝ,
      (∀ j, j ≠ i → 0 ≤ α j) ∧ y = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i)) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x i + t • y ∈ polytopeV x := by
  rcases hy with ⟨α, hα, rfl⟩
  let S : ℝ := ∑ j ∈ Finset.univ.erase i, α j
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ hα j (Finset.ne_of_mem_erase hj)
  have hden : 0 < S + 1 := by linarith
  refine ⟨(S + 1)⁻¹, inv_pos.mpr hden, fun t ht ↦ mem_polytopeV_iff.mpr ?_⟩
  have htS_le : t * S ≤ 1 := by
    calc t * S ≤ (S + 1)⁻¹ * S := mul_le_mul_of_nonneg_right ht.2 hS_nonneg
      _ ≤ (S + 1)⁻¹ * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
      _ = 1 := inv_mul_cancel₀ hden.ne'
  let θ : Fin ℓ₁ → ℝ := fun j ↦ if j = i then 1 - t * S else t * α j
  refine ⟨θ, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only [θ]; split_ifs with hj
    · linarith
    · exact mul_nonneg ht.1 (hα j hj)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, θ j = t * S := by
      calc ∑ j ∈ Finset.univ.erase i, θ j
          = ∑ j ∈ Finset.univ.erase i, t * α j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [θ, Finset.ne_of_mem_erase hj]
        _ = t * S := (Finset.mul_sum _ _ _).symm
    simp only [θ, ↓reduceIte, herase]; ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, θ j • x j =
        ∑ j ∈ Finset.univ.erase i, (t * α j) • x j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [θ, Finset.ne_of_mem_erase hj]
    have hθi : θ i = 1 - t * S := by dsimp only [θ]; simp
    rw [hθi, herase, Finset.smul_sum]
    simp_rw [← mul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
    change x i + (∑ j ∈ Finset.univ.erase i, (t * α j) • x j - (t * S) • x i) =
      (1 - t * S) • x i + ∑ j ∈ Finset.univ.erase i, (t * α j) • x j
    rw [sub_smul, one_smul]; abel
/-- At any generating vertex `x i` of `Convex.polytopeV x`, the Bouligand tangent cone equals the
conic hull of the inward edge differences `x j - x i` (`j ≠ i`). -/
theorem posTangentConeAt_polytopeV (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ₁) :
    posTangentConeAt (polytopeV x) (x i) =
      {y : EuclideanSpace ℝ (Fin n) | ∃ α : Fin ℓ₁ → ℝ,
        (∀ j, j ≠ i → 0 ≤ α j) ∧ y = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i)} := by
  apply Subset.antisymm
  · rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex (convex_polytopeV x)
      (mem_polytopeV_self x i), polytopeV_cone_eq_fgSpan x i]
    refine closure_minimal ?_ (ProperCone.fgSpan _).isClosed
    rintro v ⟨t, ht, z, hz, rfl⟩
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := mem_polytopeV_iff.mp hz
    rw [SetLike.mem_coe, ProperCone.mem_fgSpan_iff]
    refine ⟨fun j ↦ t * θ j, fun j ↦ mul_nonneg ht (hθ0 j), ?_⟩
    have hdiff : ∑ j : Fin ℓ₁, θ j • (x j - x i) = (∑ j : Fin ℓ₁, θ j • x j) - x i := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ1, one_smul]
    simp_rw [mul_smul, ← Finset.smul_sum, hdiff]
  · intro y hy
    exact mem_posTangentConeAt_of_exists_Icc_mem (convex_polytopeV x) (mem_polytopeV_self x i)
      (exists_Icc_mem_polytopeV_of_cone hy)
theorem mem_posTangentConeAt_polytopeV_iff {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)} {i : Fin ℓ₁}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (polytopeV x) (x i) ↔
      ∃ α : Fin ℓ₁ → ℝ,
        (∀ j, j ≠ i → 0 ≤ α j) ∧ y = ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) := by
  rw [posTangentConeAt_polytopeV x i, Set.mem_ofPred_eq]
/-- Local radial feasibility equivalence for `Convex.polytopeV x` at a generator `x i`. -/
theorem mem_posTangentConeAt_polytopeV_iff_exists_Icc
    (x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ₁) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (polytopeV x) (x i) ↔
      ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x i + t • y ∈ polytopeV x :=
  ⟨fun hy ↦ exists_Icc_mem_polytopeV_of_cone (mem_posTangentConeAt_polytopeV_iff.mp hy),
    mem_posTangentConeAt_of_exists_Icc_mem (convex_polytopeV x) (mem_polytopeV_self x i)⟩
/-- At any extreme point `x i ∈ extremePoints ℝ (polytopeV x)`, the Bouligand tangent cone
`posTangentConeAt (polytopeV x) (x i)` is salient (contains no nontrivial lines). -/
theorem eq_zero_of_mem_of_neg_mem_posTangentConeAt_polytopeV
    {x : Fin ℓ₁ → EuclideanSpace ℝ (Fin n)} {i : Fin ℓ₁}
    (hx_ext : x i ∈ extremePoints ℝ (polytopeV x)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ posTangentConeAt (polytopeV x) (x i))
    (hny : -y ∈ posTangentConeAt (polytopeV x) (x i)) : y = 0 := by
  obtain ⟨δ₁, hδ₁, hmem₁⟩ := (mem_posTangentConeAt_polytopeV_iff_exists_Icc x i).mp hy
  obtain ⟨δ₂, hδ₂, hmem₂⟩ := (mem_posTangentConeAt_polytopeV_iff_exists_Icc x i).mp hny
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hp : x i + δ • y ∈ polytopeV x := hmem₁ δ ⟨hδ.le, min_le_left _ _⟩
  have hq : x i + δ • (-y) ∈ polytopeV x := hmem₂ δ ⟨hδ.le, min_le_right _ _⟩
  have hmid : x i ∈ openSegment ℝ (x i + δ • y) (x i + δ • (-y)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq : x i + δ • y = x i :=
    ((mem_extremePoints.mp hx_ext).2 (x i + δ • y) hp (x i + δ • (-y)) hq hmid).1
  have hsmul : δ • y = 0 := by rw [← add_sub_cancel_left (x i) (δ • y), heq, sub_self]
  exact (smul_eq_zero.mp hsmul).resolve_left hδ.ne'

end PolytopeVTangent

/-! ### 5. V-Polyhedral Cone Ray Tangent Cones and Basis Rays of the Nonnegative Orthant -/

section PolyhedralConeVTangent

variable {ℓ n : ℕ}

private lemma polyhedralConeV_cone_eq_fgSpan (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    {y : EuclideanSpace ℝ (Fin n) | ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
      (∀ j, j ≠ i → 0 ≤ α j) ∧ y = αHat • x i + ∑ j ∈ Finset.univ.erase i, α j • x j} =
      (ProperCone.fgSpan (Sum.elim (fun _ : Unit ↦ -x i) x) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  ext y; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, ProperCone.mem_fgSpan_iff]
  constructor
  · rintro ⟨αHat, α, hα, rfl⟩
    let c : Unit ⊕ Fin ℓ → ℝ :=
      Sum.elim (fun _ ↦ max (-αHat) 0) (fun j ↦ if j = i then max αHat 0 else α j)
    refine ⟨c, ?_, ?_⟩
    · rintro (⟨⟩ | j)
      · exact le_max_right _ _
      · dsimp only [c, Sum.elim_inr]; split_ifs with hj
        · exact le_max_right _ _
        · exact hα j hj
    · rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have herase : ∑ j ∈ Finset.univ.erase i, c (.inr j) • x j =
          ∑ j ∈ Finset.univ.erase i, α j • x j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.ne_of_mem_erase hj]
      rw [herase]
      simp only [c, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, smul_neg]
      have hmax : max αHat 0 - max (-αHat) 0 = αHat := by
        rcases le_total 0 αHat with h0 | h0
        · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
        · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
      rw [← add_assoc, ← sub_eq_neg_add, ← sub_smul, hmax]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨lam (.inr i) - lam (.inl ()), fun j ↦ lam (.inr j), fun j _ ↦ hlam (.inr j), ?_⟩
    rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_neg, sub_smul]; abel
private lemma exists_Icc_mem_polyhedralConeV_of_cone {x : Fin ℓ → EuclideanSpace ℝ (Fin n)}
    {i : Fin ℓ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
      (∀ j, j ≠ i → 0 ≤ α j) ∧ y = αHat • x i + ∑ j ∈ Finset.univ.erase i, α j • x j) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x i + t • y ∈ polyhedralConeV x := by
  rcases hy with ⟨αHat, α, hα, rfl⟩
  have hden : 0 < |αHat| + 1 := by positivity
  refine ⟨(|αHat| + 1)⁻¹, inv_pos.mpr hden, fun t ht ↦ mem_polyhedralConeV_iff.mpr ?_⟩
  have ht_abs : t * |αHat| ≤ 1 := by
    calc t * |αHat| ≤ (|αHat| + 1)⁻¹ * |αHat| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg αHat)
      _ ≤ (|αHat| + 1)⁻¹ * (|αHat| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
      _ = 1 := inv_mul_cancel₀ hden.ne'
  have ht_ge : -1 ≤ t * αHat := by
    have hneg : -|αHat| ≤ αHat := neg_abs_le αHat
    have hmul : -(t * |αHat|) ≤ t * αHat := by nlinarith [ht.1]
    linarith
  let θHat : Fin ℓ → ℝ := fun j ↦ if j = i then 1 + t * αHat else t * α j
  refine ⟨θHat, fun j ↦ ?_, ?_⟩
  · dsimp only [θHat]; split_ifs with hj
    · linarith
    · exact mul_nonneg ht.1 (hα j hj)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, θHat j • x j =
        ∑ j ∈ Finset.univ.erase i, (t * α j) • x j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [θHat, Finset.ne_of_mem_erase hj]
    simp only [θHat, ↓reduceIte, herase, smul_add, smul_smul, Finset.smul_sum]
    rw [add_smul, one_smul, add_assoc]
/-- At any ray generator `x i` of `Convex.polyhedralConeV x`, the Bouligand tangent cone consists of
all combinations `αHat • x i + ∑ j ∈ Finset.univ.erase i, α j • x j` with arbitrary `αHat : ℝ` and
`0 ≤ α j` for `j ≠ i`. -/
theorem posTangentConeAt_polyhedralConeV (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    posTangentConeAt (polyhedralConeV x) (x i) =
      {y : EuclideanSpace ℝ (Fin n) | ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
        (∀ j, j ≠ i → 0 ≤ α j) ∧ y = αHat • x i + ∑ j ∈ Finset.univ.erase i, α j • x j} := by
  apply Subset.antisymm
  · rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex (convex_polyhedralConeV x)
      (mem_polyhedralConeV_self x i), polyhedralConeV_cone_eq_fgSpan x i]
    refine closure_minimal ?_ (ProperCone.fgSpan _).isClosed
    rintro v ⟨t, ht, z, hz, rfl⟩
    obtain ⟨θHat, hθHat, rfl⟩ := mem_polyhedralConeV_iff.mp hz
    rw [← polyhedralConeV_cone_eq_fgSpan x i, Set.mem_ofPred_eq]
    refine ⟨t * θHat i - t, fun j ↦ t * θHat j, fun j _ ↦ mul_nonneg ht (hθHat j), ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [smul_sub, smul_add, Finset.smul_sum, mul_smul, sub_smul]; abel
  · intro y hy
    exact mem_posTangentConeAt_of_exists_Icc_mem (convex_polyhedralConeV x)
      (mem_polyhedralConeV_self x i) (exists_Icc_mem_polyhedralConeV_of_cone hy)
theorem mem_posTangentConeAt_polyhedralConeV_iff {x : Fin ℓ → EuclideanSpace ℝ (Fin n)} {i : Fin ℓ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (polyhedralConeV x) (x i) ↔
      ∃ (αHat : ℝ) (α : Fin ℓ → ℝ),
        (∀ j, j ≠ i → 0 ≤ α j) ∧ y = αHat • x i + ∑ j ∈ Finset.univ.erase i, α j • x j := by
  rw [posTangentConeAt_polyhedralConeV x i, Set.mem_ofPred_eq]
/-- Equivalence of `posTangentConeAt (polyhedralConeV x) (x i)` with the difference representation
`α i • x i + ∑ j ∈ Finset.univ.erase i, α j • (x j - x i)` (`0 ≤ α j` for `j ≠ i`). -/
theorem posTangentConeAt_polyhedralConeV_eq_diff
    (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    posTangentConeAt (polyhedralConeV x) (x i) =
      {y : EuclideanSpace ℝ (Fin n) | ∃ α : Fin ℓ → ℝ,
        (∀ j, j ≠ i → 0 ≤ α j) ∧
          y = α i • x i + ∑ j ∈ Finset.univ.erase i, α j • (x j - x i)} := by
  rw [posTangentConeAt_polyhedralConeV x i]; ext y; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨αHat, α, hα, rfl⟩
    classical
    let β : Fin ℓ → ℝ := Function.update α i (αHat + ∑ j ∈ Finset.univ.erase i, α j)
    refine ⟨β, fun j hj ↦ by simpa [β, hj] using hα j hj, ?_⟩
    have hβi : β i = αHat + ∑ j ∈ Finset.univ.erase i, α j := Function.update_self i _ α
    have herase : ∑ j ∈ Finset.univ.erase i, β j • (x j - x i) =
        ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [β, Finset.ne_of_mem_erase hj]
    rw [hβi, herase]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, add_smul]; abel
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β i - ∑ j ∈ Finset.univ.erase i, β j, β, hβ, ?_⟩
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul]; abel
theorem mem_posTangentConeAt_polyhedralConeV_iff_diff {x : Fin ℓ → EuclideanSpace ℝ (Fin n)}
    {i : Fin ℓ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (polyhedralConeV x) (x i) ↔
      ∃ α : Fin ℓ → ℝ, (∀ j, j ≠ i → 0 ≤ α j) ∧
        y = α i • x i + ∑ j ∈ Finset.univ.erase i, α j • (x j - x i) := by
  rw [posTangentConeAt_polyhedralConeV_eq_diff x i, Set.mem_ofPred_eq]
/-- Local radial feasibility equivalence for `Convex.polyhedralConeV x` at a ray generator `x i`. -/
theorem mem_posTangentConeAt_polyhedralConeV_iff_exists_Icc
    (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (polyhedralConeV x) (x i) ↔
      ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ, x i + t • y ∈ polyhedralConeV x :=
  ⟨fun hy ↦ exists_Icc_mem_polyhedralConeV_of_cone (mem_posTangentConeAt_polyhedralConeV_iff.mp hy),
    mem_posTangentConeAt_of_exists_Icc_mem (convex_polyhedralConeV x)
      (mem_polyhedralConeV_self x i)⟩
/-- For every `c : ℝ`, `c • x i ∈ posTangentConeAt (polyhedralConeV x) (x i)`; in particular, when
`x i ≠ 0`, the tangent cone at `x i` contains the full line spanned by `x i`. -/
theorem smul_self_mem_posTangentConeAt_polyhedralConeV
    (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) (c : ℝ) :
    c • x i ∈ posTangentConeAt (polyhedralConeV x) (x i) :=
  mem_posTangentConeAt_polyhedralConeV_iff.mpr ⟨c, 0, fun _ _ ↦ le_rfl, by simp⟩
/-- At the origin `0`, `posTangentConeAt (polyhedralConeV x) 0 = polyhedralConeV x`. -/
theorem posTangentConeAt_polyhedralConeV_zero (x : Fin ℓ → EuclideanSpace ℝ (Fin n)) :
    posTangentConeAt (polyhedralConeV x) 0 = polyhedralConeV x := by
  simpa only [zero_add, Set.image_id'] using VariationalAnalysis.posTangentConeAt_cone_eq
    (isClosed_polyhedralConeV x) (fun _ hc _ hv ↦ smul_mem_polyhedralConeV hc hv) 0
private lemma sum_erase_single_apply (α : Fin n → ℝ) (i k : Fin n) :
    (∑ j ∈ Finset.univ.erase i, α j • EuclideanSpace.single j (1 : ℝ)) k =
      if k = i then 0 else α k := by
  change (EuclideanSpace.proj k)
    (∑ j ∈ Finset.univ.erase i, α j • EuclideanSpace.single j (1 : ℝ)) = _
  rw [map_sum]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      change (α j • EuclideanSpace.single j (1 : ℝ)) k = 0
      simp [(Finset.ne_of_mem_erase hj).symm]
  · simp only [hki, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · change (α k • EuclideanSpace.single k (1 : ℝ)) k = α k; simp
    · intro j _ hjk
      change (α j • EuclideanSpace.single j (1 : ℝ)) k = 0
      simp [Ne.symm hjk]
    · intro hk_not
      exact False.elim (hk_not (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
/-- At the `i`-th standard Euclidean basis vector `EuclideanSpace.single i 1`, the Bouligand tangent
cone to `Convex.nonnegOrthantSet n` consists of all vectors `y` with `0 ≤ y j` for every `j ≠ i`. -/
theorem posTangentConeAt_nonnegOrthantSet_single (i : Fin n) :
    posTangentConeAt (nonnegOrthantSet n) (EuclideanSpace.single i (1 : ℝ)) =
      {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, j ≠ i → 0 ≤ y j} := by
  rw [nonnegOrthantSet_eq_polyhedralConeV n,
    posTangentConeAt_polyhedralConeV (fun k : Fin n ↦ EuclideanSpace.single k (1 : ℝ)) i]
  ext y; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨αHat, α, hα, rfl⟩ j hj
    rw [PiLp.add_apply, sum_erase_single_apply]
    simp only [hj, ↓reduceIte]
    have hsi : (αHat • EuclideanSpace.single i (1 : ℝ)) j = 0 := by simp [hj]
    rw [hsi, zero_add]; exact hα j hj
  · intro hy
    refine ⟨y i, fun k ↦ y k, hy, ?_⟩
    ext k; rw [PiLp.add_apply, sum_erase_single_apply]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
theorem mem_posTangentConeAt_nonnegOrthantSet_single_iff {i : Fin n}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ posTangentConeAt (nonnegOrthantSet n) (EuclideanSpace.single i (1 : ℝ)) ↔
      ∀ j : Fin n, j ≠ i → 0 ≤ y j := by
  rw [posTangentConeAt_nonnegOrthantSet_single i, Set.mem_ofPred_eq]

end PolyhedralConeVTangent

/-! ### 6. Ellipsoid Tangent Cones and Tangent Hyperplane Lineality Spaces -/

section EllipsoidTangent

variable {n : ℕ}

/-- At any boundary point `x ∈ frontier (ellipsoidSet Q)` of a positive definite ellipsoid, the
Bouligand tangent cone equals the outer-normal half-space `{y | y^T Q x ≤ 0}`. -/
theorem posTangentConeAt_ellipsoidSet_of_mem_frontier {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ellipsoidSet Q)) :
    posTangentConeAt (ellipsoidSet Q) x =
      {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0} := by
  have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hx_eq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 1 := by
    have hx' := hx; rw [frontier_ellipsoidSet hQ, Set.mem_ofPred_eq] at hx'; exact hx'
  have hx_mem : x ∈ ellipsoidSet Q := mem_ellipsoidSet_iff.mpr hx_eq.le
  apply Subset.antisymm
  · rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex (convex_ellipsoidSet hQ)
      hx_mem]
    refine closure_minimal ?_ (isClosed_setOf_dotProduct_nonpos (Q *ᵥ x.ofLp))
    rintro v ⟨t, ht, z, hz, rfl⟩
    have hz_le : z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 1 := mem_ellipsoidSet_iff.mp hz
    have hnonneg : 0 ≤ (z - x).ofLp ⬝ᵥ (Q *ᵥ (z - x).ofLp) :=
      hQ.posSemidef.dotProduct_mulVec_nonneg (z - x).ofLp
    rw [dotProduct_mulVec_sub hQs z x, hx_eq] at hnonneg
    have hsub : (z - x).ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 := by
      rw [WithLp.ofLp_sub, sub_dotProduct, hx_eq]; linarith
    change (t • (z - x)).ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0
    rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht hsub
  · intro y hy
    rw [Set.mem_ofPred_eq] at hy
    have hstrict : ∀ v : EuclideanSpace ℝ (Fin n),
        v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 0 → v ∈ posTangentConeAt (ellipsoidSet Q) x := fun v hv ↦ by
      let t : ℝ := -(v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) / (|v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)| + 1)
      have ht : 0 < t := div_pos (neg_pos.mpr hv) (by positivity)
      exact mem_posTangentConeAt_of_add_smul_mem (convex_ellipsoidSet hQ) hx_mem ht
        (mem_ellipsoidSet_iff.mpr
          ((quadForm_add_smul_le_of_dotProduct_lt_zero hQs hv ht.le le_rfl).trans_eq hx_eq))
    refine (VariationalAnalysis.isClosed_posTangentConeAt (ellipsoidSet Q) x).mem_of_tendsto
      (tendsto_add_one_div_smul y (-x)) (Eventually.of_forall fun k ↦ hstrict _ ?_)
    have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, add_dotProduct, smul_dotProduct,
      neg_dotProduct, smul_eq_mul, hx_eq, mul_neg, mul_one]
    linarith
theorem mem_posTangentConeAt_ellipsoidSet_iff_of_mem_frontier {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ellipsoidSet Q)) :
    y ∈ posTangentConeAt (ellipsoidSet Q) x ↔ y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 := by
  rw [posTangentConeAt_ellipsoidSet_of_mem_frontier hQ hx, Set.mem_ofPred_eq]
/-- The lineality space `T_E(x) ∩ (-T_E(x))` of `posTangentConeAt (ellipsoidSet Q) x` at any
boundary point `x ∈ frontier (ellipsoidSet Q)` equals the tangent hyperplane
`{y | y^T Q x = 0}`. -/
theorem posTangentConeAt_ellipsoidSet_inter_neg_of_mem_frontier {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (ellipsoidSet Q)) :
    posTangentConeAt (ellipsoidSet Q) x ∩ -posTangentConeAt (ellipsoidSet Q) x =
      {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0} := by
  rw [posTangentConeAt_ellipsoidSet_of_mem_frontier hQ hx, inter_neg_setOf_dotProduct_nonpos]

end EllipsoidTangent

/-! ### 7. Lorentz Cone Self-Duality, Vertex & Mantle Tangent Cones, and Boundary Spanning -/

section LorentzTangent

variable {n : ℕ}

private def stdSliceProj (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (EuclideanSpace.proj lastIdx).smulRight (EuclideanSpace.single lastIdx (1 : ℝ))
private lemma stdSliceProj_apply [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    stdSliceProj n x i =
      if i = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ then 0 else x i := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  change x i - (x lastIdx • EuclideanSpace.single lastIdx (1 : ℝ)) i =
    if i = lastIdx then 0 else x i
  by_cases hi : i = lastIdx
  · subst hi; simp
  · simp [hi]
private lemma stdSliceProj_idem [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    stdSliceProj n (stdSliceProj n x) = stdSliceProj n x := by
  ext i; rw [stdSliceProj_apply, stdSliceProj_apply]; split_ifs <;> rfl
private lemma stdSliceProj_single_last [NeZero n] :
    stdSliceProj n
        (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ)) = 0 := by
  ext i; rw [stdSliceProj_apply]; split_ifs with hi
  · simp
  · simp [hi]
private lemma lorentzSignDiag_bilinear [NeZero n] (y z : EuclideanSpace ℝ (Fin n)) :
    y.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ z.ofLp) =
      ⟪stdSliceProj n y, stdSliceProj n z⟫_ℝ -
        y ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ *
          z ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast : lastIdx.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  rw [Matrix.lorentzSignDiag_def, dotProduct, PiLp.inner_apply]
  simp only [Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx),
    ← Finset.add_sum_erase _ (fun i : Fin n ↦ stdSliceProj n z i * stdSliceProj n y i)
      (Finset.mem_univ lastIdx)]
  have h0 : stdSliceProj n z lastIdx * stdSliceProj n y lastIdx = 0 := by
    rw [stdSliceProj_apply, stdSliceProj_apply]; simp [lastIdx]
  have herase : ∑ i ∈ Finset.univ.erase lastIdx,
        y.ofLp i * ((if i.val + 1 = n then (-1 : ℝ) else 1) * z.ofLp i) =
      ∑ i ∈ Finset.univ.erase lastIdx, stdSliceProj n z i * stdSliceProj n y i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ lastIdx := Finset.ne_of_mem_erase hi
    have hval : i.val + 1 ≠ n := fun h ↦ hne (Fin.ext (by dsimp [lastIdx]; omega))
    rw [stdSliceProj_apply, stdSliceProj_apply]
    simp only [show i ≠ ⟨n - 1, _⟩ from hne, hval, ↓reduceIte]; ring
  change y lastIdx * ((if lastIdx.val + 1 = n then (-1 : ℝ) else 1) * z lastIdx) +
      ∑ i ∈ Finset.univ.erase lastIdx,
        y.ofLp i * ((if i.val + 1 = n then (-1 : ℝ) else 1) * z.ofLp i) =
    (stdSliceProj n z lastIdx * stdSliceProj n y lastIdx +
      ∑ i ∈ Finset.univ.erase lastIdx, stdSliceProj n z i * stdSliceProj n y i) -
      y lastIdx * z lastIdx
  rw [h0, zero_add, herase]; simp only [hlast, ↓reduceIte]; ring
private lemma mem_standardLorentzCone_iff_norm_slice [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ standardLorentzCone n ↔
      ‖stdSliceProj n x‖ ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [standardLorentzCone_def, mem_lorentzConeSet_iff, lorentzSignDiag_bilinear x x,
    lorentzSignDiag_bilinear x (EuclideanSpace.single lastIdx 1), stdSliceProj_single_last,
    inner_zero_right, real_inner_self_eq_norm_sq]
  have h1 : (EuclideanSpace.single lastIdx (1 : ℝ)) lastIdx = 1 := by simp
  change ‖stdSliceProj n x‖ ^ 2 - x lastIdx * x lastIdx ≤ 0 ∧
      0 - x lastIdx * (EuclideanSpace.single lastIdx (1 : ℝ)) lastIdx ≤ 0 ↔
    ‖stdSliceProj n x‖ ≤ x lastIdx
  rw [h1, mul_one, zero_sub, neg_nonpos, ← sq]
  refine ⟨fun ⟨hsq, hnonneg⟩ ↦ ?_, fun hle ↦
    ⟨by nlinarith [norm_nonneg (stdSliceProj n x)], (norm_nonneg _).trans hle⟩⟩
  have habs := sq_le_sq.mp (by linarith : ‖stdSliceProj n x‖ ^ 2 ≤ (x lastIdx) ^ 2)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] at habs
private lemma standardLorentzCone_self_dual [NeZero n] :
    {y : EuclideanSpace ℝ (Fin n) |
        ∀ z ∈ standardLorentzCone n, y.ofLp ⬝ᵥ (Matrix.lorentzSignDiag n *ᵥ z.ofLp) ≤ 0} =
      standardLorentzCone n := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single lastIdx (1 : ℝ)
  apply Subset.antisymm
  · intro y hy
    rw [mem_standardLorentzCone_iff_norm_slice]
    by_cases hpy : stdSliceProj n y = 0
    · have he_mem : eLast ∈ standardLorentzCone n := by
        rw [mem_standardLorentzCone_iff_norm_slice]
        simp [eLast, stdSliceProj_single_last, lastIdx]
      have hle := hy eLast he_mem
      rw [lorentzSignDiag_bilinear, hpy, inner_zero_left] at hle
      have he1 : eLast lastIdx = 1 := by simp [eLast]
      change 0 - y lastIdx * eLast lastIdx ≤ 0 at hle
      rw [he1, mul_one, zero_sub, neg_nonpos] at hle
      rwa [hpy, norm_zero]
    · have hnorm_pos : 0 < ‖stdSliceProj n y‖ := norm_pos_iff.mpr hpy
      let z : EuclideanSpace ℝ (Fin n) := ‖stdSliceProj n y‖⁻¹ • stdSliceProj n y + eLast
      have hpz : stdSliceProj n z = ‖stdSliceProj n y‖⁻¹ • stdSliceProj n y := by
        dsimp only [z, eLast]
        rw [map_add, map_smul, stdSliceProj_idem, stdSliceProj_single_last, add_zero]
      have hz_last : z lastIdx = 1 := by simp [z, eLast, stdSliceProj_apply, lastIdx]
      have hz_mem : z ∈ standardLorentzCone n := by
        rw [mem_standardLorentzCone_iff_norm_slice, hpz, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
        exact hz_last.ge
      have hle := hy z hz_mem
      rw [lorentzSignDiag_bilinear, hpz, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
      change ‖stdSliceProj n y‖⁻¹ * ‖stdSliceProj n y‖ ^ 2 - y lastIdx * z lastIdx ≤ 0 at hle
      rw [hz_last, mul_one, sq, inv_mul_cancel_left₀ hnorm_pos.ne'] at hle
      linarith
  · intro y hy z hz
    rw [mem_standardLorentzCone_iff_norm_slice] at hy hz
    rw [lorentzSignDiag_bilinear]
    have hcs : ⟪stdSliceProj n y, stdSliceProj n z⟫_ℝ ≤
        ‖stdSliceProj n y‖ * ‖stdSliceProj n z‖ := real_inner_le_norm _ _
    have hprod : ‖stdSliceProj n y‖ * ‖stdSliceProj n z‖ ≤ y lastIdx * z lastIdx :=
      mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy)
    linarith
/-- **Stern–Wolkowicz Lorentz cone self-duality**: for any Lorentz shape pair `(Q, u)` satisfying
`Convex.IsLorentzMatrix Q u`, the `Q`-polar cone
`{y | ∀ z ∈ lorentzConeSet Q u, y^T Q z ≤ 0}` coincides with `lorentzConeSet Q u`. -/
theorem IsLorentzMatrix.setOf_forall_lorentzConeSet_dotProduct_nonpos
    {Q : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u) :
    {y : EuclideanSpace ℝ (Fin n) | ∀ z ∈ lorentzConeSet Q u, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} =
      lorentzConeSet Q u := by
  let _ : NeZero n := hQ.neZero
  ext y; rw [hQ.mem_lorentzConeSet_iff_toStandard, ← standardLorentzCone_self_dual]
  simp only [Set.mem_ofPred_eq]; constructor
  · intro hy w hw
    have hz : hQ.toStandardLorentzEquiv.symm w ∈ lorentzConeSet Q u := by
      rw [hQ.mem_lorentzConeSet_iff_toStandard, hQ.toStandardLorentzEquiv.apply_symm_apply]
      exact hw
    have hdot := hQ.toStandardLorentzEquiv_dotProduct y (hQ.toStandardLorentzEquiv.symm w)
    rw [hQ.toStandardLorentzEquiv.apply_symm_apply] at hdot
    exact hdot.trans_le (hy _ hz)
  · intro hy z hz
    rw [← hQ.toStandardLorentzEquiv_dotProduct y z]
    exact hy _ (hQ.mem_lorentzConeSet_iff_toStandard.mp hz)
/-- At the vertex `0`, `posTangentConeAt (lorentzConeSet Q u) 0 = lorentzConeSet Q u`. -/
theorem posTangentConeAt_lorentzConeSet_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    posTangentConeAt (lorentzConeSet Q u) 0 = lorentzConeSet Q u := by
  simpa only [zero_add, Set.image_id'] using VariationalAnalysis.posTangentConeAt_cone_eq
    (isClosed_lorentzConeSet Q u) (fun _ hc _ hv ↦ smul_mem_lorentzConeSet hc hv) 0
/-- At the vertex `0` of `Convex.lorentzConeSet Q u` (`IsLorentzMatrix Q u`), the Bouligand tangent
cone equals `{y | ∀ z ∈ lorentzConeSet Q u, y^T Q z ≤ 0}`. -/
theorem IsLorentzMatrix.posTangentConeAt_lorentzConeSet_zero_eq_setOf_forall
    {Q : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u) :
    posTangentConeAt (lorentzConeSet Q u) 0 =
      {y : EuclideanSpace ℝ (Fin n) | ∀ z ∈ lorentzConeSet Q u, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} := by
  rw [posTangentConeAt_lorentzConeSet_zero, hQ.setOf_forall_lorentzConeSet_dotProduct_nonpos]
/-- At any nonzero mantle point `x ∈ frontier (lorentzConeSet Q u)` (`x ≠ 0`) of a Lorentz cone,
the Bouligand tangent cone equals the outer-normal half-space `{y | y^T Q x ≤ 0}`. -/
theorem IsLorentzMatrix.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero
    {Q : Matrix (Fin n) (Fin n) ℝ} {u x : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u)
    (hx : x ∈ frontier (lorentzConeSet Q u)) (hx0 : x ≠ 0) :
    posTangentConeAt (lorentzConeSet Q u) x =
      {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0} := by
  have hQs : Q.IsSymm := (isLorentzMatrix_iff.mp hQ).1
  have hx' := hx; rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq] at hx'
  obtain ⟨hx_quad, hx_axis⟩ := hx'
  have hx_mem : x ∈ lorentzConeSet Q u := mem_lorentzConeSet_iff.mpr ⟨hx_quad.le, hx_axis⟩
  have hx_axis_lt : x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) < 0 := by
    refine lt_of_le_of_ne hx_axis fun heq ↦
      hx0 (hQ.eq_zero_of_mem_of_neg_mem_lorentzConeSet hx_mem ?_)
    rw [mem_lorentzConeSet_iff]
    refine ⟨by simpa [hx_quad] using (dotProduct_mulVec_add_smul hQs 0 x (-1)).le, by simp [heq]⟩
  apply Subset.antisymm
  · rw [VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hQ.convex_lorentzConeSet
      hx_mem]
    refine closure_minimal ?_ (isClosed_setOf_dotProduct_nonpos (Q *ᵥ x.ofLp))
    rintro v ⟨t, ht, z, hz, rfl⟩
    have hz' := hz
    rw [← hQ.setOf_forall_lorentzConeSet_dotProduct_nonpos, Set.mem_ofPred_eq] at hz'
    have hsub : (z - x).ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 := by
      rw [WithLp.ofLp_sub, sub_dotProduct, hx_quad, sub_zero]; exact hz' x hx_mem
    change (t • (z - x)).ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0
    rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht hsub
  · intro y hy
    rw [Set.mem_ofPred_eq] at hy
    have hstrict : ∀ v : EuclideanSpace ℝ (Fin n),
        v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 0 → v ∈ posTangentConeAt (lorentzConeSet Q u) x := fun v hv ↦ by
      let c : ℝ := -(x.ofLp ⬝ᵥ (Q *ᵥ u.ofLp))
      let d : ℝ := |v.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)|
      have hden₂ : 0 < d + 1 := by positivity
      let t : ℝ :=
        min (-(v.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) / (|v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)| + 1)) (c / (d + 1))
      have ht : 0 < t := lt_min (div_pos (neg_pos.mpr hv) (by positivity))
        (div_pos (neg_pos.mpr hx_axis_lt) hden₂)
      refine mem_posTangentConeAt_of_add_smul_mem hQ.convex_lorentzConeSet hx_mem ht
        (mem_lorentzConeSet_iff.mpr ⟨(quadForm_add_smul_le_of_dotProduct_lt_zero hQs hv ht.le
          (min_le_left _ _)).trans_eq hx_quad, ?_⟩)
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
      have htd : t * d ≤ c := by
        have hmul : t * (d + 1) ≤ c := (le_div_iff₀ hden₂).mp (min_le_right _ _)
        nlinarith [ht.le]
      have hmul_d : t * (v.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) ≤ t * d :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
      dsimp [c] at htd; linarith
    refine (VariationalAnalysis.isClosed_posTangentConeAt (lorentzConeSet Q u) x).mem_of_tendsto
      (tendsto_add_one_div_smul y u) (Eventually.of_forall fun k ↦ hstrict _ ?_)
    have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hux : u.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) < 0 := by rwa [dotProduct_mulVec_symm hQs u x]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    nlinarith
theorem IsLorentzMatrix.mem_posTangentConeAt_lorentzConeSet_iff_of_mem_frontier_ne_zero
    {Q : Matrix (Fin n) (Fin n) ℝ} {u x y : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u)
    (hx : x ∈ frontier (lorentzConeSet Q u)) (hx0 : x ≠ 0) :
    y ∈ posTangentConeAt (lorentzConeSet Q u) x ↔ y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0 := by
  rw [hQ.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero hx hx0, Set.mem_ofPred_eq]
/-- At any nonzero mantle point `x ∈ frontier (lorentzConeSet Q u)` (`x ≠ 0`), the lineality space
`T_{C_L}(x) ∩ (-T_{C_L}(x))` equals the smooth tangent hyperplane `{y | y^T Q x = 0}`. -/
theorem IsLorentzMatrix.posTangentConeAt_lorentzConeSet_inter_neg_of_mem_frontier_ne_zero
    {Q : Matrix (Fin n) (Fin n) ℝ} {u x : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u)
    (hx : x ∈ frontier (lorentzConeSet Q u)) (hx0 : x ≠ 0) :
    posTangentConeAt (lorentzConeSet Q u) x ∩ -posTangentConeAt (lorentzConeSet Q u) x =
      {y : EuclideanSpace ℝ (Fin n) | y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0} := by
  rw [hQ.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero hx hx0,
    inter_neg_setOf_dotProduct_nonpos]
private lemma mem_frontier_standardLorentzCone_of_slice_unit [NeZero n]
    {d : EuclideanSpace ℝ (Fin n)} (hd_proj : stdSliceProj n d = d) (hd_norm : ‖d‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    c • (d + EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ)) ∈
      frontier (standardLorentzCone n) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single lastIdx (1 : ℝ)
  have hd_last : d lastIdx = 0 := by
    simpa [stdSliceProj_apply, lastIdx] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v lastIdx) hd_proj.symm
  have hv_proj : stdSliceProj n (c • (d + eLast)) = c • d := by
    dsimp only [eLast]; rw [map_smul, map_add, hd_proj, stdSliceProj_single_last, add_zero]
  have hv_last : (c • (d + eLast)) lastIdx = c := by simp [eLast, hd_last, lastIdx]
  rw [standardLorentzCone_def, (isLorentzMatrix_lorentzSignDiag n).frontier_lorentzConeSet]
  refine ⟨?_, ?_⟩
  · rw [lorentzSignDiag_bilinear, hv_proj, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hc, hd_norm, mul_one]
    change c ^ 2 - (c • (d + eLast)) lastIdx * (c • (d + eLast)) lastIdx = 0
    rw [hv_last]; ring
  · rw [lorentzSignDiag_bilinear, stdSliceProj_single_last, inner_zero_right]
    have he1 : eLast lastIdx = 1 := by simp [eLast]
    change 0 - (c • (d + eLast)) lastIdx * eLast lastIdx ≤ 0
    rw [hv_last, he1, mul_one, zero_sub, neg_nonpos]; exact hc
/-- **Lorentz cone two-ray boundary decomposition**: in dimension `2 ≤ n`, every vector
`z ∈ lorentzConeSet Q u` (`IsLorentzMatrix Q u`) decomposes as `z = z₁ + z₂` with
`z₁, z₂ ∈ frontier (lorentzConeSet Q u)`. -/
theorem IsLorentzMatrix.exists_mem_frontier_add_eq {Q : Matrix (Fin n) (Fin n) ℝ}
    {u z : EuclideanSpace ℝ (Fin n)} (hQ : IsLorentzMatrix Q u) (hn : 2 ≤ n)
    (hz : z ∈ lorentzConeSet Q u) :
    ∃ z₁ ∈ frontier (lorentzConeSet Q u), ∃ z₂ ∈ frontier (lorentzConeSet Q u), z = z₁ + z₂ := by
  let _ : NeZero n := hQ.neZero
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hQ.pos_dim Nat.one_pos⟩
  let idx0 : Fin n := ⟨0, by omega⟩
  have h0_ne : idx0 ≠ lastIdx := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [idx0, lastIdx] at hv; omega
  let eLast : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single lastIdx (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin n) := hQ.toStandardLorentzEquiv z
  have hw : ‖stdSliceProj n w‖ ≤ w lastIdx :=
    mem_standardLorentzCone_iff_norm_slice.mp (hQ.mem_lorentzConeSet_iff_toStandard.mp hz)
  have hex_d : ∃ d : EuclideanSpace ℝ (Fin n),
      stdSliceProj n d = d ∧ ‖d‖ = 1 ∧ ‖stdSliceProj n w‖ • d = stdSliceProj n w := by
    by_cases hpw : stdSliceProj n w = 0
    · refine ⟨EuclideanSpace.single idx0 (1 : ℝ), ?_, EuclideanSpace.orthonormal_single.1 idx0,
        by simp [hpw]⟩
      ext i; rw [stdSliceProj_apply]
      by_cases hi : i = lastIdx
      · subst hi; simp [h0_ne.symm]
      · simp [show i ≠ ⟨n - 1, _⟩ from hi]
    · have hnorm_pos : 0 < ‖stdSliceProj n w‖ := norm_pos_iff.mpr hpw
      refine ⟨‖stdSliceProj n w‖⁻¹ • stdSliceProj n w,
        by simp [map_smul, stdSliceProj_idem],
        by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne'],
        smul_inv_smul₀ hnorm_pos.ne' _⟩
  obtain ⟨d, hd_proj, hd_norm, hd_span⟩ := hex_d
  let c₁ : ℝ := (w lastIdx + ‖stdSliceProj n w‖) / 2
  let c₂ : ℝ := (w lastIdx - ‖stdSliceProj n w‖) / 2
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; linarith [norm_nonneg (stdSliceProj n w)]
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; linarith
  let w₁ : EuclideanSpace ℝ (Fin n) := c₁ • (d + eLast)
  let w₂ : EuclideanSpace ℝ (Fin n) := c₂ • (-d + eLast)
  have hw₁_front : w₁ ∈ frontier (standardLorentzCone n) :=
    mem_frontier_standardLorentzCone_of_slice_unit hd_proj hd_norm hc₁
  have hw₂_front : w₂ ∈ frontier (standardLorentzCone n) :=
    mem_frontier_standardLorentzCone_of_slice_unit
      (by simp [map_neg, hd_proj]) (by rw [norm_neg, hd_norm]) hc₂
  have hw_decomp : w = stdSliceProj n w + w lastIdx • eLast := by
    ext i; rw [PiLp.add_apply, stdSliceProj_apply]
    by_cases hi : i = lastIdx
    · subst hi; simp [eLast, lastIdx]
    · simp [eLast, lastIdx, show i ≠ ⟨n - 1, _⟩ from hi]
  have hw_sum : w = w₁ + w₂ := by
    have hc_sub : c₁ - c₂ = ‖stdSliceProj n w‖ := by dsimp [c₁, c₂]; ring
    have hc_add : c₁ + c₂ = w lastIdx := by dsimp [c₁, c₂]; ring
    calc w = ‖stdSliceProj n w‖ • d + w lastIdx • eLast := by rw [hd_span, ← hw_decomp]
      _ = (c₁ - c₂) • d + (c₁ + c₂) • eLast := by rw [hc_sub, hc_add]
      _ = w₁ + w₂ := by dsimp [w₁, w₂]; module
  have hpre : lorentzConeSet Q u =
      (hQ.toStandardLorentzEquiv.toHomeomorph : EuclideanSpace ℝ (Fin n) → _) ⁻¹'
        standardLorentzCone n := by ext v; exact hQ.mem_lorentzConeSet_iff_toStandard
  have hfront_pull : ∀ v ∈ frontier (standardLorentzCone n),
      hQ.toStandardLorentzEquiv.symm v ∈ frontier (lorentzConeSet Q u) := fun v hv ↦ by
    rw [hpre, ← hQ.toStandardLorentzEquiv.toHomeomorph.preimage_frontier]; simpa using hv
  refine ⟨hQ.toStandardLorentzEquiv.symm w₁, hfront_pull w₁ hw₁_front,
    hQ.toStandardLorentzEquiv.symm w₂, hfront_pull w₂ hw₂_front, ?_⟩
  rw [← map_add, ← hw_sum]; exact (hQ.toStandardLorentzEquiv.symm_apply_apply z).symm

end LorentzTangent

/-! ### 8. Disproofs of the Literal Quantified/Unquantified Display in Theorem 3.6 -/

section Eq12Counterexamples

/-- Planar unit-disk counterexample (`Q = 1` on `EuclideanSpace ℝ (Fin 2)`): `Q` is positive
definite and `e_0 ∈ frontier (ellipsoidSet 1)`, yet `{y | ∀ z ∈ ellipsoidSet 1, y^T 1 z ≤ 0}`
collapses to `{0}` and differs from `posTangentConeAt (ellipsoidSet 1) e_0`. -/
theorem ellipsoid_eq12_quantified_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    Q.PosDef ∧
      x ∈ frontier (ellipsoidSet Q) ∧
      {y : EuclideanSpace ℝ (Fin 2) |
          ∀ z ∈ ellipsoidSet Q, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} = {0} ∧
      posTangentConeAt (ellipsoidSet Q) x ≠
        {y : EuclideanSpace ℝ (Fin 2) |
          ∀ z ∈ ellipsoidSet Q, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hx : x ∈ frontier (ellipsoidSet Q) := by
    rw [frontier_ellipsoidSet hQ]; simp [Q, x, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
  have hpol : {y : EuclideanSpace ℝ (Fin 2) |
      ∀ z ∈ ellipsoidSet Q, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} = {0} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy z _ ↦ by simp [hy]⟩
    by_contra hy0
    have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let z : EuclideanSpace ℝ (Fin 2) := ‖y‖⁻¹ • y
    have hydot : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      simp only [RCLike.inner_apply, conj_trivial]
    have hz : z ∈ ellipsoidSet Q := by
      rw [mem_ellipsoidSet_iff]
      simp only [Q, z, Matrix.one_mulVec, WithLp.ofLp_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hydot]
      have h1 : ‖y‖⁻¹ * (‖y‖⁻¹ * ‖y‖ ^ 2) = 1 := by field_simp [hnorm.ne']
      linarith
    have hle := hy z hz
    simp only [Q, z, Matrix.one_mulVec, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul,
      hydot] at hle
    have hval : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp [hnorm.ne']
    linarith
  refine ⟨hQ, hx, hpol, fun heq ↦ ?_⟩
  rw [hpol, posTangentConeAt_ellipsoidSet_of_mem_frontier hQ hx] at heq
  have hnx_mem : -x ∈ {y : EuclideanSpace ℝ (Fin 2) | y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0} := by
    simp [Q, x, dotProduct, Fin.sum_univ_two]
  rw [heq, Set.mem_singleton_iff, neg_eq_zero] at hnx_mem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hnx_mem
  simp [x] at h0
/-- Planar standard Lorentz cone counterexample (`Q = Matrix.lorentzSignDiag 2`, `u = e_1` on
`EuclideanSpace ℝ (Fin 2)`): at the nonzero mantle point `x = e_0 + e_1`, the tangent cone differs
from `{y | ∀ z ∈ lorentzConeSet Q u, y^T Q z ≤ 0}`; at the vertex `0`, the tangent cone differs
from `{y | y^T Q 0 ≤ 0}`. -/
theorem lorentzCone_eq12_mantle_and_vertex_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.lorentzSignDiag 2
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let x : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    IsLorentzMatrix Q u ∧
      x ∈ frontier (lorentzConeSet Q u) ∧ x ≠ 0 ∧
      posTangentConeAt (lorentzConeSet Q u) x ≠
        {y : EuclideanSpace ℝ (Fin 2) |
          ∀ z ∈ lorentzConeSet Q u, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (lorentzConeSet Q u) ∧
      posTangentConeAt (lorentzConeSet Q u) 0 ≠
        {y : EuclideanSpace ℝ (Fin 2) |
          y.ofLp ⬝ᵥ (Q *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp) ≤ 0} := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.lorentzSignDiag 2
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hQ : IsLorentzMatrix Q u := isLorentzMatrix_lorentzSignDiag 2
  have hx_front : x ∈ frontier (lorentzConeSet Q u) := by
    rw [hQ.frontier_lorentzConeSet]; dsimp only [Q]; rw [Matrix.lorentzSignDiag_def]
    simp [x, u, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [x] at h1
  have hmantle_ne : posTangentConeAt (lorentzConeSet Q u) x ≠
      {y : EuclideanSpace ℝ (Fin 2) |
        ∀ z ∈ lorentzConeSet Q u, y.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) ≤ 0} := by
    rw [hQ.posTangentConeAt_lorentzConeSet_of_mem_frontier_ne_zero hx_front hx0,
      hQ.setOf_forall_lorentzConeSet_dotProduct_nonpos]
    intro heq
    have hnx_lhs : -x ∈ {y : EuclideanSpace ℝ (Fin 2) | y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ 0} := by
      have hx' := hx_front; rw [hQ.frontier_lorentzConeSet, Set.mem_ofPred_eq] at hx'
      rw [Set.mem_ofPred_eq, WithLp.ofLp_neg, neg_dotProduct, hx'.1, neg_zero]
    have hnx_cone : -x ∈ lorentzConeSet Q u := heq ▸ hnx_lhs
    have hx_cone : x ∈ lorentzConeSet Q u := (isClosed_lorentzConeSet Q u).frontier_subset hx_front
    exact hx0 (hQ.eq_zero_of_mem_of_neg_mem_lorentzConeSet hx_cone hnx_cone)
  have h0_front : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (lorentzConeSet Q u) := by
    rw [hQ.frontier_lorentzConeSet]; simp
  have hvert_ne : posTangentConeAt (lorentzConeSet Q u) 0 ≠
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp ⬝ᵥ (Q *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp) ≤ 0} := by
    rw [posTangentConeAt_lorentzConeSet_zero]
    intro heq
    have hnu_rhs : -u ∈ {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp ⬝ᵥ (Q *ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp) ≤ 0} := by simp
    have hnu_cone : -u ∈ lorentzConeSet Q u := heq.symm ▸ hnu_rhs
    have hu0 : u = 0 :=
      hQ.eq_zero_of_mem_of_neg_mem_lorentzConeSet hQ.self_mem_lorentzConeSet hnu_cone
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu0; simp [u] at h1
  exact ⟨hQ, hx_front, hx0, hmantle_ne, h0_front, hvert_ne⟩

end Eq12Counterexamples

end

end Papers.arxiv_2207_05429.Convex

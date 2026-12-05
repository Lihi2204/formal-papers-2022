module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liwei Zhang, Haoyang Liu, and Xiantao Xiao, "Regrets of Proximal Method of Multipliers for Online
Non-convex Optimization with Long Term Constraints", arXiv:2204.10986 (v2),
https://arxiv.org/abs/2204.10986. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Weighted Projection, Dual Subproblem, and Multiplier Recovery (Section 4)

This module formalizes Section 4 of Zhang, Liu, and Xiao (*Regrets of Proximal Method of
Multipliers for Online Non-convex Optimization with Long Term Constraints*, `arXiv:2204.10986v2`):

1. **Weighted distance and weighted projection**: `weightedDistToSet` and
   `weightedProj` onto a nonempty closed convex subset `C ⊆ EuclideanSpace ℝ (Fin n)` with
   respect to a positive-definite real matrix `G`, with variational characterization, fixed-point
   property, firm nonexpansiveness, Lipschitz continuity, and scalar-identity specializations.
2. **Smoothness of half squared weighted distance** (Lemma 11):
   `hasGradientAt_half_weightedDistToSet_sq` and
   `contDiff_one_half_weightedDistToSet_sq`.
3. **Convex-constraint subproblem, slack Lagrangian duality, and dual gradient**
   (Eqs. (20)–(23), Proposition 12, Eq. (24), and Eq. (25)):
   exact dual-objective evaluation via the slack Lagrangian, gradient formula for `dualObj`,
   multiplier recovery `dual_multiplier_update_eq`, primal-dual optimality recovery
   `isMinOn_convexSubproblem_of_isMaxOn_dualObj`, and the diagonal specialization
   $\Theta_0 = \eta I$.

## Main declarations

- Weighted distance & projection: `weightedDistToSet`, `weightedDistToSet_def`, `weightedProj`,
  `weightedProj_def`, `weightedProj_mem`, `weightedDist_weightedProj_le`,
  `weightedDistToSet_eq_weightedDist_weightedProj`, `eq_weightedProj_iff`, `weightedProj_eq_self`,
  `weightedNorm_weightedProj_sub_sq_le_inner`, `weightedNorm_weightedProj_sub_le`,
  `continuous_weightedProj`, `weightedProj_smul_one`, `weightedDistToSet_smul_one`.
- Distance smoothness (Lemma 11): `hasGradientAt_half_weightedDistToSet_sq`,
  `contDiff_one_half_weightedDistToSet_sq`.
- Subproblem, dual, and Proposition 12: `jacobianMatrix`, `jacobianMatrix_def`,
  `jacobianMatrix_toEuclideanLin_apply`, `jacobianMatrix_transpose_toEuclideanLin`,
  `posDef_add_smul_one`, `dualPoint`, `dualPoint_def`, `dualObj`, `dualObj_def`,
  `slackLagrangian`, `slackLagrangian_def`, `dualObj_add_eq_inf_slackLagrangian`,
  `hasGradientAt_dualObj`, `dual_multiplier_update_eq`,
  `isMinOn_convexSubproblem_of_isMaxOn_dualObj`, `dualPoint_smul_one`, `dualObj_smul_one`,
  `weightedProj_dualPoint_smul_one`.

## Source correspondence

Anchored to `PMM_Nonconvex_Online_v2.tex` (`arXiv:2204.10986v2`, Section 4):
`weightedDistToSet`, `weightedProj`, `eq_weightedProj_iff`,
`weightedNorm_weightedProj_sub_le`, `weightedProj_smul_one`, `weightedDistToSet_smul_one`;
Lemma 11 (`hasGradientAt_half_weightedDistToSet_sq`,
`contDiff_one_half_weightedDistToSet_sq`); Eqs. (20)–(23) (`jacobianMatrix`,
`posDef_add_smul_one`, `dualPoint`, `dualObj`, `slackLagrangian`,
`dualObj_add_eq_inf_slackLagrangian`, `isMinOn_convexSubproblem_of_isMaxOn_dualObj`);
Proposition 12 and Eq. (24) (`hasGradientAt_dualObj`, `dual_multiplier_update_eq`);
Eq. (25) (`dualObj_smul_one`, `weightedProj_dualPoint_smul_one`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace Topology
  ComplexOrder

namespace Papers.arxiv_2204_10986

noncomputable section WeightedProjectionTheory

/-! ### Weighted Distance and Weighted Projection -/

section WeightedDistAndProj

variable {n : ℕ}

/-- The `G`-weighted distance from `x` to a subset `C ⊆ EuclideanSpace ℝ (Fin n)`, defined by
`sInf ((Matrix.weightedDist G x) '' C)`. -/
def weightedDistToSet (G : Matrix (Fin n) (Fin n) ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := sInf ((Matrix.weightedDist G x) '' C)

/-- Definitional unfolding of `weightedDistToSet`. -/
theorem weightedDistToSet_def (G : Matrix (Fin n) (Fin n) ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedDistToSet G C x = sInf ((Matrix.weightedDist G x) '' C) := by rfl

private lemma posDef_isSymm {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) : G.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq

private lemma inner_posDef_toEuclideanLin_eq_sq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪G.toEuclideanLin v, v⟫_ℝ = Matrix.weightedNorm G v ^ 2 := by
  rw [real_inner_comm, Matrix.weightedNorm_sq_of_posSemidef hG.posSemidef]

private lemma choleskyLower_det_ne_zero {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    hG.posSemidef.choleskyLower.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_choleskyLower_of_posDef hG)).ne_zero

private def choleskyCLE {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  hG.posSemidef.choleskyLower.toEuclideanCLE (choleskyLower_det_ne_zero hG)

private lemma choleskyCLE_apply {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    choleskyCLE hG x = hG.posSemidef.choleskyLower.toEuclideanLin x :=
  Matrix.toEuclideanCLE_apply _ (choleskyLower_det_ne_zero hG) x

private lemma choleskyCLE_inner {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪choleskyCLE hG u, choleskyCLE hG v⟫_ℝ = ⟪G.toEuclideanLin u, v⟫_ℝ := by
  rw [choleskyCLE_apply, choleskyCLE_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    ← Matrix.mul_toEuclideanLin_apply, hG.posSemidef.transpose_choleskyLower_mul_self,
    real_inner_comm, Matrix.inner_toEuclideanLin_comm_of_isSymm (posDef_isSymm hG)]

/-- The `G`-weighted projection of `x` onto `C ⊆ EuclideanSpace ℝ (Fin n)`: when `G.PosDef`, it is
the Cholesky pullback of the Euclidean metric projection `Optimization.metricProj`; otherwise it
defaults to `x`. -/
def weightedProj (G : Matrix (Fin n) (Fin n) ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite (EuclideanSpace ℝ (Fin n)) G.PosDef (Classical.propDecidable _)
    (fun hG ↦
      let e := hG.posSemidef.choleskyLower.toEuclideanCLE
        (((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_choleskyLower_of_posDef hG)).ne_zero)
      e.symm (Optimization.metricProj (e '' C) (e x))) (fun _ ↦ x)

/-- Definitional unfolding of `weightedProj`. -/
theorem weightedProj_def (G : Matrix (Fin n) (Fin n) ℝ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedProj G C x =
      @dite (EuclideanSpace ℝ (Fin n)) G.PosDef (Classical.propDecidable _)
        (fun hG ↦
          let e := hG.posSemidef.choleskyLower.toEuclideanCLE
            (((Matrix.isUnit_iff_isUnit_det _).mp
              (Matrix.isUnit_choleskyLower_of_posDef hG)).ne_zero)
          e.symm (Optimization.metricProj (e '' C) (e x))) (fun _ ↦ x) := by rfl

private lemma weightedProj_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    weightedProj G C x =
      (choleskyCLE hG).symm (Optimization.metricProj (choleskyCLE hG '' C) (choleskyCLE hG x)) :=
  by rw [weightedProj_def, dite_eq_left hG]; rfl

private lemma choleskyCLE_image_props {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) :
    (choleskyCLE hG '' C).Nonempty ∧ IsClosed (choleskyCLE hG '' C) ∧
      Convex ℝ (choleskyCLE hG '' C) :=
  ⟨hne.image _, (choleskyCLE hG).toHomeomorph.isClosed_image.mpr hclosed,
    hconv.linear_image (choleskyCLE hG).toLinearMap⟩

/-- The `G`-weighted projection onto a nonempty closed convex set `C` belongs to `C`. -/
theorem weightedProj_mem {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) : weightedProj G C x ∈ C := by
  obtain ⟨hne', hcl', hcv'⟩ := choleskyCLE_image_props hG hne hclosed hconv
  rcases Optimization.metricProj_mem hne' hcl' hcv' (choleskyCLE hG x) with ⟨u, hu, heq⟩
  rw [weightedProj_of_posDef hG, ← heq, (choleskyCLE hG).symm_apply_apply]; exact hu

/-- Variational inequality characterization of `weightedProj`: for `G.PosDef` and a
nonempty closed convex set `C`, `p = weightedProj G C x` if and only if `p ∈ C` and
`⟪G.toEuclideanLin (x - p), u - p⟫_ℝ ≤ 0` for every `u ∈ C`. -/
theorem eq_weightedProj_iff {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x p : EuclideanSpace ℝ (Fin n)} :
    p = weightedProj G C x ↔ p ∈ C ∧ ∀ u ∈ C, ⟪G.toEuclideanLin (x - p), u - p⟫_ℝ ≤ 0 := by
  obtain ⟨hne', hcl', hcv'⟩ := choleskyCLE_image_props hG hne hclosed hconv
  rw [weightedProj_of_posDef hG, ContinuousLinearEquiv.eq_symm_apply,
    Optimization.eq_metricProj_iff hne' hcl' hcv']
  constructor
  · rintro ⟨⟨u, hu, hu_eq⟩, hle⟩
    have hp : p = u := (choleskyCLE hG).injective hu_eq.symm
    refine ⟨hp ▸ hu, fun v hv ↦ ?_⟩
    have h := hle (choleskyCLE hG v) ⟨v, hv, rfl⟩
    rwa [← map_sub, ← map_sub, choleskyCLE_inner hG] at h
  · rintro ⟨hp, hle⟩; refine ⟨⟨p, hp, rfl⟩, fun _ ⟨v, hv, hveq⟩ ↦ ?_⟩
    rw [← hveq, ← map_sub, ← map_sub, choleskyCLE_inner hG]; exact hle v hv

/-- Optimality of `weightedProj`: for every `u ∈ C`,
`Matrix.weightedDist G x (weightedProj G C x) ≤ Matrix.weightedDist G x u`. -/
theorem weightedDist_weightedProj_le {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ C) : Matrix.weightedDist G x (weightedProj G C x) ≤ Matrix.weightedDist G x u := by
  set p := weightedProj G C x
  have hvi : ⟪G.toEuclideanLin (x - p), u - p⟫_ℝ ≤ 0 :=
    ((eq_weightedProj_iff hG hne hclosed hconv).mp rfl).2 u hu
  have hsq : Matrix.weightedNorm G (x - p) ^ 2 ≤ Matrix.weightedNorm G (x - u) ^ 2 := by
    rw [← inner_posDef_toEuclideanLin_eq_sq hG, ← inner_posDef_toEuclideanLin_eq_sq hG]
    have hsplit : x - u = (x - p) - (u - p) := by abel
    have hsymm : ⟪G.toEuclideanLin (u - p), x - p⟫_ℝ = ⟪G.toEuclideanLin (x - p), u - p⟫_ℝ := by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_comm_of_isSymm (posDef_isSymm hG),
        real_inner_comm]
    have hexp : ⟪G.toEuclideanLin (x - u), x - u⟫_ℝ =
        ⟪G.toEuclideanLin (x - p), x - p⟫_ℝ - 2 * ⟪G.toEuclideanLin (x - p), u - p⟫_ℝ +
          ⟪G.toEuclideanLin (u - p), u - p⟫_ℝ := by
      calc ⟪G.toEuclideanLin (x - u), x - u⟫_ℝ
          = ⟪G.toEuclideanLin ((x - p) - (u - p)), (x - p) - (u - p)⟫_ℝ := by rw [hsplit]
        _ = ⟪G.toEuclideanLin (x - p) - G.toEuclideanLin (u - p), (x - p) - (u - p)⟫_ℝ := by
            rw [map_sub]
        _ = (⟪G.toEuclideanLin (x - p), x - p⟫_ℝ - ⟪G.toEuclideanLin (x - p), u - p⟫_ℝ) -
            (⟪G.toEuclideanLin (u - p), x - p⟫_ℝ - ⟪G.toEuclideanLin (u - p), u - p⟫_ℝ) := by
            rw [inner_sub_left, inner_sub_right (G.toEuclideanLin (x - p)),
              inner_sub_right (G.toEuclideanLin (u - p))]
        _ = ⟪G.toEuclideanLin (x - p), x - p⟫_ℝ - 2 * ⟪G.toEuclideanLin (x - p), u - p⟫_ℝ +
            ⟪G.toEuclideanLin (u - p), u - p⟫_ℝ := by rw [hsymm]; ring
    have hnn : 0 ≤ ⟪G.toEuclideanLin (u - p), u - p⟫_ℝ := by
      rw [inner_posDef_toEuclideanLin_eq_sq hG]; exact sq_nonneg _
    linarith [hexp]
  have hnonneg : 0 ≤ Matrix.weightedNorm G (x - u) := Matrix.weightedNorm_nonneg G _
  rw [Matrix.weightedDist_def, Matrix.weightedDist_def]
  nlinarith [Matrix.weightedNorm_nonneg G (x - p)]

/-- The weighted distance to a nonempty closed convex set `C` is attained at
`weightedProj G C x`. -/
theorem weightedDistToSet_eq_weightedDist_weightedProj {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) :
    weightedDistToSet G C x = Matrix.weightedDist G x (weightedProj G C x) := by
  rw [weightedDistToSet_def]; apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact Matrix.weightedDist_nonneg G x u⟩
      ⟨weightedProj G C x, weightedProj_mem hG hne hclosed hconv x, rfl⟩
  · refine le_csInf (hne.image _) fun _ ⟨u, hu, heq⟩ ↦
      heq ▸ weightedDist_weightedProj_le hG hne hclosed hconv x hu

/-- Points already in `C` are fixed by `weightedProj G C`, unconditionally. -/
@[simp]
theorem weightedProj_eq_self (G : Matrix (Fin n) (Fin n) ℝ) {C : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) : weightedProj G C x = x := by
  by_cases hG : G.PosDef
  · rw [weightedProj_of_posDef hG, Optimization.metricProj_eq_self (Set.mem_image_of_mem _ hx),
      (choleskyCLE hG).symm_apply_apply]
  · rw [weightedProj_def, dite_eq_right hG]

/-- Firm nonexpansiveness of `weightedProj G C` in the `G`-weighted norm. -/
theorem weightedNorm_weightedProj_sub_sq_le_inner {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm G (weightedProj G C x - weightedProj G C y) ^ 2 ≤
      ⟪G.toEuclideanLin (x - y), weightedProj G C x - weightedProj G C y⟫_ℝ := by
  rw [weightedProj_of_posDef hG, weightedProj_of_posDef hG]; set e := choleskyCLE hG
  set px := Optimization.metricProj (e '' C) (e x); set py := Optimization.metricProj (e '' C) (e y)
  have hfirm := Optimization.norm_metricProj_sub_sq_le_inner (e '' C) (e x) (e y)
  have h1 : Matrix.weightedNorm G (e.symm px - e.symm py) ^ 2 = ‖px - py‖ ^ 2 := by
    rw [← inner_posDef_toEuclideanLin_eq_sq hG, ← choleskyCLE_inner hG, map_sub,
      e.apply_symm_apply, e.apply_symm_apply, real_inner_self_eq_norm_sq]
  have h2 : ⟪G.toEuclideanLin (x - y), e.symm px - e.symm py⟫_ℝ = ⟪e x - e y, px - py⟫_ℝ := by
    rw [← choleskyCLE_inner hG, map_sub, map_sub, e.apply_symm_apply, e.apply_symm_apply]
  rwa [h1, h2]

/-- `1`-Lipschitz continuity of `weightedProj G C` in the `G`-weighted norm. -/
theorem weightedNorm_weightedProj_sub_le {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm G (weightedProj G C x - weightedProj G C y) ≤
      Matrix.weightedNorm G (x - y) := by
  rw [weightedProj_of_posDef hG, weightedProj_of_posDef hG]; set e := choleskyCLE hG
  have hlip := (Optimization.lipschitzWith_one_metricProj (e '' C)).dist_le_mul (e x) (e y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  have hl : Matrix.weightedNorm G
      (e.symm (Optimization.metricProj (e '' C) (e x)) -
        e.symm (Optimization.metricProj (e '' C) (e y))) =
      ‖Optimization.metricProj (e '' C) (e x) - Optimization.metricProj (e '' C) (e y)‖ := by
    rw [hG.posSemidef.weightedNorm_eq_norm_choleskyLower, ← choleskyCLE_apply hG, map_sub,
      e.apply_symm_apply, e.apply_symm_apply]
  have hr : Matrix.weightedNorm G (x - y) = ‖e x - e y‖ := by
    rw [hG.posSemidef.weightedNorm_eq_norm_choleskyLower, ← choleskyCLE_apply hG, map_sub]
  rwa [hl, hr]

/-- Continuity of `weightedProj G C` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_weightedProj (G : Matrix (Fin n) (Fin n) ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Continuous (weightedProj G C) := by
  by_cases hG : G.PosDef
  · have heq : weightedProj G C =
        fun x ↦ (choleskyCLE hG).symm (Optimization.metricProj (choleskyCLE hG '' C)
          (choleskyCLE hG x)) := funext (weightedProj_of_posDef hG C)
    rw [heq]; exact (choleskyCLE hG).symm.continuous.comp
      ((Optimization.continuous_metricProj _).comp (choleskyCLE hG).continuous)
  · have heq : weightedProj G C = id :=
      funext fun x ↦ by rw [weightedProj_def, dite_eq_right hG]; rfl
    rw [heq]; exact continuous_id

private lemma smul_one_posDef {c : ℝ} (hc : 0 < c) : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  by simpa only [Matrix.smul_one_eq_diagonal] using Matrix.posDef_diagonal_iff.mpr fun _ ↦ hc

private lemma smul_one_toEuclideanLin (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x = c • x := by
  rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma weightedNorm_smul_one {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) x = Real.sqrt c * ‖x‖ := by
  rw [Matrix.weightedNorm_def, smul_one_toEuclideanLin, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg x)]

private lemma weightedDist_smul_one {c : ℝ} (hc : 0 ≤ c) (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedDist (c • (1 : Matrix (Fin n) (Fin n) ℝ)) x y = Real.sqrt c * dist x y := by
  rw [Matrix.weightedDist_def, weightedNorm_smul_one hc, dist_eq_norm]

/-- For any positive scalar `c > 0`, the `(c • 1)`-weighted projection agrees with the standard
Euclidean metric projection `Optimization.metricProj C x`. -/
theorem weightedProj_smul_one {c : ℝ} (hc : 0 < c) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedProj (c • (1 : Matrix (Fin n) (Fin n) ℝ)) C x = Optimization.metricProj C x := by
  symm; rw [eq_weightedProj_iff (smul_one_posDef hc) hne hclosed hconv]
  refine ⟨Optimization.metricProj_mem hne hclosed hconv x, fun u hu ↦ ?_⟩
  rw [smul_one_toEuclideanLin, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc.le
    (Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hu)

/-- For any positive scalar `c > 0`, the `(c • 1)`-weighted distance to a nonempty closed convex set
`C` equals `Real.sqrt c * Metric.infDist x C`. -/
theorem weightedDistToSet_smul_one {c : ℝ} (hc : 0 < c) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedDistToSet (c • (1 : Matrix (Fin n) (Fin n) ℝ)) C x =
      Real.sqrt c * Metric.infDist x C := by
  rw [weightedDistToSet_eq_weightedDist_weightedProj (smul_one_posDef hc) hne hclosed hconv,
    weightedProj_smul_one hc hne hclosed hconv, weightedDist_smul_one hc.le, Metric.infDist_eq_iInf]
  congr 1
  rw [dist_eq_norm, Optimization.metricProj_eq_hilbertProjection hne hclosed hconv,
    GameTheory.norm_sub_hilbertProjection_eq_iInf]
  simp only [dist_eq_norm]

end WeightedDistAndProj
/-! ### Differentiability of Half Squared Weighted Distance (Lemma 11) -/
section WeightedDistGradient
variable {n : ℕ}

private lemma half_weightedDistToSet_sq_diff_bounds {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ (1 / 2 : ℝ) * weightedDistToSet G C y ^ 2 -
        (1 / 2 : ℝ) * weightedDistToSet G C x ^ 2 -
        ⟪G.toEuclideanLin (x - weightedProj G C x), y - x⟫_ℝ ∧
      (1 / 2 : ℝ) * weightedDistToSet G C y ^ 2 -
        (1 / 2 : ℝ) * weightedDistToSet G C x ^ 2 -
        ⟪G.toEuclideanLin (x - weightedProj G C x), y - x⟫_ℝ ≤
        (1 / 2 : ℝ) * Matrix.weightedNorm G (y - x) ^ 2 := by
  set p := weightedProj G C x; set q := weightedProj G C y
  have hp_mem : p ∈ C := weightedProj_mem hG hne hclosed hconv x
  have hq_mem : q ∈ C := weightedProj_mem hG hne hclosed hconv y
  have hdx : weightedDistToSet G C x = Matrix.weightedNorm G (x - p) :=
    (weightedDistToSet_eq_weightedDist_weightedProj hG hne hclosed hconv x).trans
      (Matrix.weightedDist_def G x p)
  have hdy : weightedDistToSet G C y = Matrix.weightedNorm G (y - q) :=
    (weightedDistToSet_eq_weightedDist_weightedProj hG hne hclosed hconv y).trans
      (Matrix.weightedDist_def G y q)
  have hsymm := posDef_isSymm hG
  constructor
  · rw [hdx, hdy, ← inner_posDef_toEuclideanLin_eq_sq hG, ← inner_posDef_toEuclideanLin_eq_sq hG]
    have hvi : ⟪G.toEuclideanLin (x - p), q - p⟫_ℝ ≤ 0 :=
      ((eq_weightedProj_iff hG hne hclosed hconv).mp rfl).2 q hq_mem
    have hsplit : y - q = (x - p) + ((y - x) - (q - p)) := by abel
    have hquad : ⟪G.toEuclideanLin (y - q), y - q⟫_ℝ = ⟪G.toEuclideanLin (x - p), x - p⟫_ℝ +
          2 * ⟪G.toEuclideanLin (x - p), (y - x) - (q - p)⟫_ℝ +
          ⟪G.toEuclideanLin ((y - x) - (q - p)), (y - x) - (q - p)⟫_ℝ := by
      rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right]
      have hc : ⟪G.toEuclideanLin ((y - x) - (q - p)), x - p⟫_ℝ =
          ⟪G.toEuclideanLin (x - p), (y - x) - (q - p)⟫_ℝ := by
        rw [real_inner_comm, Matrix.inner_toEuclideanLin_comm_of_isSymm hsymm, real_inner_comm]
      linarith
    have hnn : 0 ≤ ⟪G.toEuclideanLin ((y - x) - (q - p)), (y - x) - (q - p)⟫_ℝ := by
      rw [inner_posDef_toEuclideanLin_eq_sq hG]; exact sq_nonneg _
    have hsub_inner : ⟪G.toEuclideanLin (x - p), (y - x) - (q - p)⟫_ℝ =
        ⟪G.toEuclideanLin (x - p), y - x⟫_ℝ - ⟪G.toEuclideanLin (x - p), q - p⟫_ℝ :=
      inner_sub_right _ _ _
    rw [hquad, hsub_inner]; linarith
  · have hopt : weightedDistToSet G C y ^ 2 ≤ Matrix.weightedNorm G (y - p) ^ 2 := by
      rw [hdy]
      have hle := weightedDist_weightedProj_le hG hne hclosed hconv y hp_mem
      rw [Matrix.weightedDist_def, Matrix.weightedDist_def] at hle
      nlinarith [Matrix.weightedNorm_nonneg G (y - q), Matrix.weightedNorm_nonneg G (y - p)]
    rw [← inner_posDef_toEuclideanLin_eq_sq hG] at hopt
    rw [hdx, ← inner_posDef_toEuclideanLin_eq_sq hG, ← inner_posDef_toEuclideanLin_eq_sq hG]
    have hsplit : y - p = (x - p) + (y - x) := by abel
    have hquad : ⟪G.toEuclideanLin (y - p), y - p⟫_ℝ = ⟪G.toEuclideanLin (x - p), x - p⟫_ℝ +
          2 * ⟪G.toEuclideanLin (x - p), y - x⟫_ℝ + ⟪G.toEuclideanLin (y - x), y - x⟫_ℝ := by
      rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right]
      have hc : ⟪G.toEuclideanLin (y - x), x - p⟫_ℝ = ⟪G.toEuclideanLin (x - p), y - x⟫_ℝ := by
        rw [real_inner_comm, Matrix.inner_toEuclideanLin_comm_of_isSymm hsymm, real_inner_comm]
      linarith
    linarith

/-- For a nonempty closed convex set `C ⊆ EuclideanSpace ℝ (Fin n)` and a positive-definite real
matrix `G`, the function `x ↦ (1 / 2) * weightedDistToSet G C x ^ 2` has gradient
`G.toEuclideanLin (x - weightedProj G C x)` at every `x`. -/
theorem hasGradientAt_half_weightedDistToSet_sq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * weightedDistToSet G C z ^ 2)
      (G.toEuclideanLin (x - weightedProj G C x)) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  set K : ℝ := (1 / 2 : ℝ) * ‖G‖ + 1; have hK : 0 < K := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / K, div_pos hc hK, fun y hy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := half_weightedDistToSet_sq_diff_bounds hG hne hclosed hconv x y
  have hnorm_G : Matrix.weightedNorm G (y - x) ^ 2 ≤ ‖G‖ * ‖y - x‖ ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hG.posSemidef]
    calc ⟪y - x, G.toEuclideanLin (y - x)⟫_ℝ
        ≤ ‖y - x‖ * ‖G.toEuclideanLin (y - x)‖ := real_inner_le_norm _ _
      _ ≤ ‖y - x‖ * (‖G‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le G (y - x)) (norm_nonneg _)
      _ = ‖G‖ * ‖y - x‖ ^ 2 := by ring
  have hy' : ‖y - x‖ < c / K := by simpa only [dist_eq_norm] using hy
  rw [Real.norm_of_nonneg hlo]
  have hstep : (1 / 2 : ℝ) * Matrix.weightedNorm G (y - x) ^ 2 ≤ K * ‖y - x‖ ^ 2 := by
    have : (1 / 2 : ℝ) * ‖G‖ ≤ K := by dsimp only [K]; linarith
    nlinarith [sq_nonneg ‖y - x‖]
  have hstep2 : K * ‖y - x‖ ≤ c := by
    have hlt := mul_lt_mul_of_pos_left hy' hK; rw [mul_div_cancel₀ _ hK.ne'] at hlt; exact hlt.le
  calc (1 / 2 : ℝ) * weightedDistToSet G C y ^ 2 - (1 / 2 : ℝ) * weightedDistToSet G C x ^ 2 -
        ⟪G.toEuclideanLin (x - weightedProj G C x), y - x⟫_ℝ
      ≤ (1 / 2 : ℝ) * Matrix.weightedNorm G (y - x) ^ 2 := hhi
    _ ≤ K * ‖y - x‖ ^ 2 := hstep
    _ = (K * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hstep2 (norm_nonneg _)

/-- For a nonempty closed convex set `C ⊆ EuclideanSpace ℝ (Fin n)` and a positive-definite real
matrix `G`, the function `x ↦ (1 / 2) * weightedDistToSet G C x ^ 2` is continuously
differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_half_weightedDistToSet_sq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) : ContDiff ℝ 1 (fun z ↦ (1 / 2 : ℝ) * weightedDistToSet G C z ^ 2) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (G.toEuclideanLin (x - weightedProj G C x)), ?_, fun x ↦
      (hasGradientAt_half_weightedDistToSet_sq hG hne hclosed hconv x).hasFDerivAt⟩
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) G).continuous.comp
      (continuous_id.sub (continuous_weightedProj G C)))

end WeightedDistGradient

/-! ### Jacobian, Dual Subproblem, Slack Lagrangian, and Proposition 12 -/

section DualSubproblem

variable {n p : ℕ}

/-- The Jacobian matrix `𝒥g(x₀) ∈ ℝ^{p × n}` whose `i`-th row is `gradient (g i) x₀`. -/
def jacobianMatrix (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin p) (Fin n) ℝ := Matrix.of fun i j ↦ gradient (g i) x₀ j

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix g x₀ = Matrix.of fun i j ↦ gradient (g i) x₀ j := by rfl

/-- Coordinatewise action of `jacobianMatrix g x₀` on a vector `v`:
`(jacobianMatrix g x₀).toEuclideanLin v i = ⟪gradient (g i) x₀, v⟫_ℝ`. -/
theorem jacobianMatrix_toEuclideanLin_apply (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (jacobianMatrix g x₀).toEuclideanLin v i = ⟪gradient (g i) x₀, v⟫_ℝ := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, jacobianMatrix_def,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_comm]

private lemma jacobianMatrix_toEuclideanLin_sub_apply (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (jacobianMatrix g x₀).toEuclideanLin (x₀ - x₁) i = -⟪gradient (g i) x₀, x₁ - x₀⟫_ℝ := by
  rw [jacobianMatrix_toEuclideanLin_apply, show x₀ - x₁ = -(x₁ - x₀) by abel, inner_neg_right]

/-- Action of the transpose `(jacobianMatrix g x₀)ᵀ` on `y : EuclideanSpace ℝ (Fin p)`:
`(jacobianMatrix g x₀)ᵀ.toEuclideanLin y = ∑ i, y i • gradient (g i) x₀`. -/
theorem jacobianMatrix_transpose_toEuclideanLin (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    (jacobianMatrix g x₀)ᵀ.toEuclideanLin y = ∑ i : Fin p, y i • gradient (g i) x₀ := by
  ext j; rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, jacobianMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    WithLp.ofLp_sum, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Adding a positive scalar multiple `α • 1` (`0 < α`) to a positive-semidefinite matrix `Θ₀`
yields a positive-definite matrix `Θ₀ + α • 1`. -/
theorem posDef_add_smul_one {Θ₀ : Matrix (Fin n) (Fin n) ℝ} (hΘ₀ : Θ₀.PosSemidef)
    {α : ℝ} (hα : 0 < α) : (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hΘ₀ (smul_one_posDef hα)

/-- The dual-induced projection basepoint
`x₀ - (Θ₀ + α • 1)⁻¹.toEuclideanLin (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ y)`. -/
def dualPoint (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ₀ : Matrix (Fin n) (Fin n) ℝ) (σ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) :=
  x₀ - (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
    (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y)

/-- Definitional unfolding of `dualPoint`. -/
theorem dualPoint_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ₀ : Matrix (Fin n) (Fin n) ℝ) (σ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) :
    dualPoint f g Θ₀ σ α x₀ y = x₀ - (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
      (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y) := by rfl

/-- The dual subproblem objective `ω_t(y)` from Eq. (22). -/
def dualObj (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ) (σ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  -(σ / 2) * ‖y‖ ^ 2 + ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)⟫_ℝ -
    (1 / 2) * Matrix.weightedNorm (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y) ^ 2 +
    (1 / 2) * weightedDistToSet (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)) C
      (dualPoint f g Θ₀ σ α x₀ y) ^ 2

/-- Definitional unfolding of `dualObj`. -/
theorem dualObj_def (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ) (σ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam y : EuclideanSpace ℝ (Fin p)) :
    dualObj C f g Θ₀ σ α x₀ lam y = -(σ / 2) * ‖y‖ ^ 2 +
      ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)⟫_ℝ -
      (1 / 2) * Matrix.weightedNorm (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
        (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y) ^ 2 +
      (1 / 2) * weightedDistToSet (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)) C
        (dualPoint f g Θ₀ σ α x₀ y) ^ 2 := by rfl

/-- The Lagrangian `L^t(x, z, w, y)` of the slack-variable quadratic program (Eq. (21)). -/
def slackLagrangian (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ₀ : Matrix (Fin n) (Fin n) ℝ) (σ α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (z w y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (f x₀ + ⟪gradient f x₀, x - x₀⟫_ℝ + (1 / 2) * ⟪Θ₀.toEuclideanLin (x - x₀), x - x₀⟫_ℝ) +
    (α / 2) * ‖x - x₀‖ ^ 2 + (1 / (2 * σ)) * ‖z‖ ^ 2 +
    ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀) +
      σ • (jacobianMatrix g x₀).toEuclideanLin (x - x₀) - z + w⟫_ℝ

/-- Definitional unfolding of `slackLagrangian`. -/
theorem slackLagrangian_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (Θ₀ : Matrix (Fin n) (Fin n) ℝ) (σ α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (z w y : EuclideanSpace ℝ (Fin p)) :
    slackLagrangian f g Θ₀ σ α x₀ lam x z w y =
      (f x₀ + ⟪gradient f x₀, x - x₀⟫_ℝ + (1 / 2) * ⟪Θ₀.toEuclideanLin (x - x₀), x - x₀⟫_ℝ) +
        (α / 2) * ‖x - x₀‖ ^ 2 + (1 / (2 * σ)) * ‖z‖ ^ 2 +
        ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀) +
          σ • (jacobianMatrix g x₀).toEuclideanLin (x - x₀) - z + w⟫_ℝ := by rfl

private lemma mul_nonsing_inv_toEuclideanLin {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) : H.toEuclideanLin (H⁻¹.toEuclideanLin v) = v := by
  rw [← Matrix.mul_toEuclideanLin_apply,
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma nonsing_inv_mul_toEuclideanLin {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) : H⁻¹.toEuclideanLin (H.toEuclideanLin v) = v := by
  rw [← Matrix.mul_toEuclideanLin_apply,
    Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma slackLagrangian_complete_square (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) {Θ₀ : Matrix (Fin n) (Fin n) ℝ}
    (hΘ₀ : Θ₀.PosSemidef) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (z w y : EuclideanSpace ℝ (Fin p)) :
    let H := Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)
    let b := gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y
    slackLagrangian f g Θ₀ σ α x₀ lam x z w y =
      f x₀ + (-(σ / 2) * ‖y‖ ^ 2 + ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)⟫_ℝ -
          (1 / 2) * Matrix.weightedNorm H⁻¹ b ^ 2) +
        (1 / 2) * Matrix.weightedDist H (dualPoint f g Θ₀ σ α x₀ y) x ^ 2 +
        (1 / (2 * σ)) * ‖z - σ • y‖ ^ 2 + ⟪y, w⟫_ℝ := by
  intro H b; have hH : H.PosDef := posDef_add_smul_one hΘ₀ hα
  have hHinv : H⁻¹.PosDef := hH.inv; have hHsymm : H.IsSymm := posDef_isSymm hH
  have hH_quad : ⟪H.toEuclideanLin (x - x₀), x - x₀⟫_ℝ =
      ⟪Θ₀.toEuclideanLin (x - x₀), x - x₀⟫_ℝ + α * ‖x - x₀‖ ^ 2 := by
    dsimp only [H]; rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      smul_one_toEuclideanLin, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hdist_sq : Matrix.weightedDist H (dualPoint f g Θ₀ σ α x₀ y) x ^ 2 =
      ⟪H.toEuclideanLin (x - x₀), x - x₀⟫_ℝ + 2 * ⟪b, x - x₀⟫_ℝ +
        Matrix.weightedNorm H⁻¹ b ^ 2 := by
    rw [Matrix.weightedDist_def, ← inner_posDef_toEuclideanLin_eq_sq hH]
    have hdiff : dualPoint f g Θ₀ σ α x₀ y - x = -((x - x₀) + H⁻¹.toEuclideanLin b) := by
      rw [dualPoint_def]; dsimp only [H, b]; abel
    rw [hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg, map_add,
      mul_nonsing_inv_toEuclideanLin hH b, inner_add_left, inner_add_right, inner_add_right]
    have hcross : ⟪H.toEuclideanLin (x - x₀), H⁻¹.toEuclideanLin b⟫_ℝ = ⟪b, x - x₀⟫_ℝ := by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_comm_of_isSymm hHsymm,
        mul_nonsing_inv_toEuclideanLin hH b, real_inner_comm]
    have hinv_sq : ⟪b, H⁻¹.toEuclideanLin b⟫_ℝ = Matrix.weightedNorm H⁻¹ b ^ 2 :=
      (Matrix.weightedNorm_sq_of_posSemidef hHinv.posSemidef b).symm
    rw [hcross, hinv_sq]; ring
  have hb_inner : ⟪b, x - x₀⟫_ℝ =
      ⟪gradient f x₀, x - x₀⟫_ℝ + ⟪y, σ • (jacobianMatrix g x₀).toEuclideanLin (x - x₀)⟫_ℝ := by
    dsimp only [b]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      ← Matrix.inner_toEuclideanLin_eq_inner_transpose]
  have hz_sq : (1 / (2 * σ)) * ‖z - σ • y‖ ^ 2 =
      (1 / (2 * σ)) * ‖z‖ ^ 2 - ⟪y, z⟫_ℝ + (σ / 2) * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hσ.le, real_inner_smul_right,
      real_inner_comm z y]; field_simp [hσ.ne']
  have hlag_inner : ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀) +
        σ • (jacobianMatrix g x₀).toEuclideanLin (x - x₀) - z + w⟫_ℝ =
      ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)⟫_ℝ +
        ⟪y, σ • (jacobianMatrix g x₀).toEuclideanLin (x - x₀)⟫_ℝ - ⟪y, z⟫_ℝ + ⟪y, w⟫_ℝ := by
    rw [inner_add_right, inner_sub_right, inner_add_right]
  rw [slackLagrangian_def, hlag_inner, hdist_sq, hH_quad, hb_inner, hz_sq]; ring

/-- For `y ≥ 0` (coordinatewise), `σ > 0`, `α > 0`, `Θ₀.PosSemidef`, and a nonempty closed convex
set `C`, the infimum of `slackLagrangian` over `x ∈ C, z ≥ 0, w ≥ 0` is attained at
`(weightedProj (Θ₀ + α • 1) C (dualPoint f g Θ₀ σ α x₀ y), σ • y, 0)` and equals
`dualObj C f g Θ₀ σ α x₀ lam y + f x₀`. -/
theorem dualObj_add_eq_inf_slackLagrangian {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} (hΘ₀ : Θ₀.PosSemidef) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin p))
    {y : EuclideanSpace ℝ (Fin p)} (hy : ∀ i, 0 ≤ y i) :
    let H := Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)
    let xStar := weightedProj H C (dualPoint f g Θ₀ σ α x₀ y)
    slackLagrangian f g Θ₀ σ α x₀ lam xStar (σ • y) 0 y =
        dualObj C f g Θ₀ σ α x₀ lam y + f x₀ ∧
      (∀ x ∈ C, ∀ z w : EuclideanSpace ℝ (Fin p), (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ w i) →
        dualObj C f g Θ₀ σ α x₀ lam y + f x₀ ≤ slackLagrangian f g Θ₀ σ α x₀ lam x z w y) ∧
      sInf {r : ℝ | ∃ x ∈ C, ∃ z w : EuclideanSpace ℝ (Fin p),
        (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ w i) ∧ r = slackLagrangian f g Θ₀ σ α x₀ lam x z w y} =
        dualObj C f g Θ₀ σ α x₀ lam y + f x₀ := by
  intro H xStar; have hH : H.PosDef := posDef_add_smul_one hΘ₀ hα
  have hval : slackLagrangian f g Θ₀ σ α x₀ lam xStar (σ • y) 0 y =
      dualObj C f g Θ₀ σ α x₀ lam y + f x₀ := by
    rw [slackLagrangian_complete_square f g hΘ₀ hσ hα x₀ lam xStar (σ • y) 0 y, sub_self,
      norm_zero, inner_zero_right,
      ← weightedDistToSet_eq_weightedDist_weightedProj hH hne hclosed hconv, dualObj_def]; ring
  have hle : ∀ x ∈ C, ∀ z w : EuclideanSpace ℝ (Fin p), (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ w i) →
      dualObj C f g Θ₀ σ α x₀ lam y + f x₀ ≤ slackLagrangian f g Θ₀ σ α x₀ lam x z w y := by
    intro x hx z w _ hw
    rw [slackLagrangian_complete_square f g hΘ₀ hσ hα x₀ lam x z w y, dualObj_def]
    have hdist : weightedDistToSet H C (dualPoint f g Θ₀ σ α x₀ y) ^ 2 ≤
        Matrix.weightedDist H (dualPoint f g Θ₀ σ α x₀ y) x ^ 2 := by
      rw [weightedDistToSet_eq_weightedDist_weightedProj hH hne hclosed hconv]
      have h1 := weightedDist_weightedProj_le hH hne hclosed hconv (dualPoint f g Θ₀ σ α x₀ y) hx
      nlinarith [Matrix.weightedDist_nonneg H (dualPoint f g Θ₀ σ α x₀ y) xStar,
        Matrix.weightedDist_nonneg H (dualPoint f g Θ₀ σ α x₀ y) x]
    have hznn : 0 ≤ (1 / (2 * σ)) * ‖z - σ • y‖ ^ 2 := by positivity
    have hwnn : 0 ≤ ⟪y, w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hy i)
    linarith
  refine ⟨hval, hle, le_antisymm ?_ ?_⟩
  · refine csInf_le ⟨dualObj C f g Θ₀ σ α x₀ lam y + f x₀, ?_⟩ ?_
    · rintro _ ⟨x, hx, z, w, hz, hw, rfl⟩; exact hle x hx z w hz hw
    · exact ⟨xStar, weightedProj_mem hH hne hclosed hconv _, σ • y, 0,
        fun i ↦ mul_nonneg hσ.le (hy i), fun _ ↦ le_rfl, hval.symm⟩
  · refine le_csInf ⟨_, xStar, weightedProj_mem hH hne hclosed hconv _, σ • y, 0,
      fun i ↦ mul_nonneg hσ.le (hy i), fun _ ↦ le_rfl, rfl⟩ ?_
    rintro _ ⟨x, hx, z, w, hz, hw, rfl⟩; exact hle x hx z w hz hw

private lemma hasFDerivAt_const_inner_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a x : E) :
    HasFDerivAt (fun y : E ↦ ⟪y, a⟫_ℝ) (InnerProductSpace.toDual ℝ E a) x := by
  have h : (fun y : E ↦ ⟪y, a⟫_ℝ) = (InnerProductSpace.toDual ℝ E a : E → ℝ) :=
    funext fun y ↦ by simp only [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [h]; exact (InnerProductSpace.toDual ℝ E a).hasFDerivAt

private lemma hasGradientAt_neg_half_smul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (σ : ℝ) (y : E) :
    HasGradientAt (fun z : E ↦ -(σ / 2) * ‖z‖ ^ 2) (-(σ • y)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • InnerProductSpace.toDual ℝ E y) y := by
    have heq : (fun z : E ↦ ‖z‖ ^ 2) = fun z ↦ ⟪id z, id z⟫_ℝ :=
      funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    have h := (hasFDerivAt_id y).inner (𝕜 := ℝ) (hasFDerivAt_id y); rw [← heq] at h
    have hclm : ((2 : ℝ) • InnerProductSpace.toDual ℝ E y) = (fderivInnerCLM ℝ (id y, id y)).comp
          ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) := by
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id',
        id_eq, fderivInnerCLM_apply, smul_eq_mul, real_inner_comm y v, two_mul]
    rw [hclm]; exact h
  have hclm2 : InnerProductSpace.toDual ℝ E (-(σ • y)) =
      (-(σ / 2)) • ((2 : ℝ) • InnerProductSpace.toDual ℝ E y) := by
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_neg_left, real_inner_smul_left, smul_eq_mul]; ring
  rw [hclm2]; exact hnorm.const_mul (-(σ / 2))

private lemma hasGradientAt_half_weightedNorm_inv_comp (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    let J := jacobianMatrix g x₀
    let b : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ gradient f x₀ + σ • Jᵀ.toEuclideanLin z
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * Matrix.weightedNorm H⁻¹ (b z) ^ 2)
      (σ • J.toEuclideanLin (H⁻¹.toEuclideanLin (b y))) y := by
  intro J b; have hHinv : H⁻¹.PosDef := hH.inv; have hHinv_symm : H⁻¹.IsSymm := posDef_isSymm hHinv
  have heq : (fun z ↦ (1 / 2 : ℝ) * Matrix.weightedNorm H⁻¹ (b z) ^ 2) =
      fun z ↦ (1 / 2 : ℝ) * ⟪b z, Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹ (b z)⟫_ℝ := by
    ext z; rw [Matrix.weightedNorm_sq_of_posSemidef hHinv.posSemidef, Matrix.toEuclideanCLM_apply]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    σ • Jᵀ.toEuclideanLin.toContinuousLinearMap
  have hb : HasFDerivAt b L y := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin p) ↦ gradient f x₀)
        (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) y :=
      hasFDerivAt_const (gradient f x₀) y
    have h2 : HasFDerivAt (fun z ↦ σ • Jᵀ.toEuclideanLin z) L y := by
      have : (fun z ↦ σ • Jᵀ.toEuclideanLin z) = (L : _ → _) := funext fun z ↦ by
        simp only [L, FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap']
      rw [this]; exact L.hasFDerivAt
    simpa only [zero_add] using h1.fun_add h2
  have hHb : HasFDerivAt (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹ (b z))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹).comp L) y :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹).hasFDerivAt.comp y hb
  convert (HasFDerivAt.inner (𝕜 := ℝ) hb hHb).const_mul (1 / 2 : ℝ) using 1; ext v
  change ⟪σ • J.toEuclideanLin (H⁻¹.toEuclideanLin (b y)), v⟫_ℝ =
    (1 / 2 : ℝ) * (⟪b y, H⁻¹.toEuclideanLin (σ • Jᵀ.toEuclideanLin v)⟫_ℝ +
      ⟪σ • Jᵀ.toEuclideanLin v, H⁻¹.toEuclideanLin (b y)⟫_ℝ)
  have h1 : ⟪b y, H⁻¹.toEuclideanLin (σ • Jᵀ.toEuclideanLin v)⟫_ℝ =
      ⟪H⁻¹.toEuclideanLin (b y), σ • Jᵀ.toEuclideanLin v⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_comm_of_isSymm hHinv_symm, real_inner_comm]
  have h2 : ⟪σ • Jᵀ.toEuclideanLin v, H⁻¹.toEuclideanLin (b y)⟫_ℝ =
      ⟪H⁻¹.toEuclideanLin (b y), σ • Jᵀ.toEuclideanLin v⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪H⁻¹.toEuclideanLin (b y), σ • Jᵀ.toEuclideanLin v⟫_ℝ =
      ⟪σ • J.toEuclideanLin (H⁻¹.toEuclideanLin (b y)), v⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_smul_left, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose]
  rw [h1, h2, h3]; ring

/-- **Proposition 12, gradient formula**: for a nonempty closed convex
set `C`, `Θ₀.PosSemidef`, and `0 < α`, the dual objective `dualObj C f g Θ₀ σ α x₀ lam` has
gradient
`-(σ • y) + lam + σ • (g(x₀) - 𝒥g(x₀)(x₀ - weightedProj (Θ₀ + α • 1) C (dualPoint ...)))`
at every `y`. -/
theorem hasGradientAt_dualObj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} (hΘ₀ : Θ₀.PosSemidef) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam y : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (dualObj C f g Θ₀ σ α x₀ lam)
      (-(σ • y) + lam + σ • (WithLp.toLp 2 (fun i ↦ g i x₀) -
        (jacobianMatrix g x₀).toEuclideanLin
          (x₀ - weightedProj (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)) C
            (dualPoint f g Θ₀ σ α x₀ y)))) y := by
  set H := Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ); set J := jacobianMatrix g x₀
  have hH : H.PosDef := posDef_add_smul_one hΘ₀ hα
  have hHinv_symm : H⁻¹.IsSymm := posDef_isSymm hH.inv
  have h1 := (hasGradientAt_neg_half_smul_norm_sq σ y).hasFDerivAt
  have h2 := hasFDerivAt_const_inner_dual (lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)) y
  have h3 := (hasGradientAt_half_weightedNorm_inv_comp f g hH σ x₀ y).hasFDerivAt
  let A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -(σ • (Matrix.toEuclideanCLM (𝕜 := ℝ) H⁻¹).comp Jᵀ.toEuclideanLin.toContinuousLinearMap)
  have hdp : HasFDerivAt (dualPoint f g Θ₀ σ α x₀) A y := by
    have hfun : dualPoint f g Θ₀ σ α x₀ =
        fun z ↦ (x₀ - H⁻¹.toEuclideanLin (gradient f x₀)) + A z := by
      funext z; rw [dualPoint_def]
      simp only [A, map_add, map_smul, FunLike.coe_neg, FunLike.coe_smul, Pi.neg_apply,
        Pi.smul_apply, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
        LinearMap.coe_toContinuousLinearMap']
      dsimp only [H, J]; abel
    rw [hfun]; simpa only [zero_add] using (hasFDerivAt_const _ y).fun_add A.hasFDerivAt
  have h4 : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * weightedDistToSet H C
        (dualPoint f g Θ₀ σ α x₀ z) ^ 2)
      ((InnerProductSpace.toDual ℝ _ (H.toEuclideanLin (dualPoint f g Θ₀ σ α x₀ y -
        weightedProj H C (dualPoint f g Θ₀ σ α x₀ y)))).comp A) y :=
    ((hasGradientAt_half_weightedDistToSet_sq hH hne hclosed hconv
      (dualPoint f g Θ₀ σ α x₀ y)).hasFDerivAt).comp y hdp
  have hsum := ((h1.fun_add h2).fun_sub h3).fun_add h4
  have hobj : dualObj C f g Θ₀ σ α x₀ lam =
      fun z ↦ ((-(σ / 2) * ‖z‖ ^ 2 + ⟪z, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)⟫_ℝ) -
          (1 / 2 : ℝ) * Matrix.weightedNorm H⁻¹
            (gradient f x₀ + σ • Jᵀ.toEuclideanLin z) ^ 2) +
        (1 / 2 : ℝ) * weightedDistToSet H C (dualPoint f g Θ₀ σ α x₀ z) ^ 2 := by
    funext z; rw [dualObj_def]
  rw [hasGradientAt_iff_hasFDerivAt, hobj]; convert hsum using 1; ext v
  change ⟪-(σ • y) + lam + σ • (WithLp.toLp 2 (fun i ↦ g i x₀) -
      J.toEuclideanLin (x₀ - weightedProj H C (dualPoint f g Θ₀ σ α x₀ y))), v⟫_ℝ =
    ⟪-(σ • y), v⟫_ℝ + ⟪lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀), v⟫_ℝ -
      ⟪σ • J.toEuclideanLin (H⁻¹.toEuclideanLin (gradient f x₀ + σ • Jᵀ.toEuclideanLin y)), v⟫_ℝ +
      ⟪H.toEuclideanLin (dualPoint f g Θ₀ σ α x₀ y - weightedProj H C (dualPoint f g Θ₀ σ α x₀ y)),
        -(σ • H⁻¹.toEuclideanLin (Jᵀ.toEuclideanLin v))⟫_ℝ
  set r := dualPoint f g Θ₀ σ α x₀ y - weightedProj H C (dualPoint f g Θ₀ σ α x₀ y)
  have hterm4 : ⟪H.toEuclideanLin r, -(σ • H⁻¹.toEuclideanLin (Jᵀ.toEuclideanLin v))⟫_ℝ =
      -⟪σ • J.toEuclideanLin r, v⟫_ℝ := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_smul_left,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, hHinv_symm.eq,
      nonsing_inv_mul_toEuclideanLin hH r, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose]
  have hcombine : H⁻¹.toEuclideanLin (gradient f x₀ + σ • Jᵀ.toEuclideanLin y) + r =
      x₀ - weightedProj H C (dualPoint f g Θ₀ σ α x₀ y) := by
    dsimp only [r]; rw [dualPoint_def]; dsimp only [H, J]; abel
  have hJlin : ⟪σ • J.toEuclideanLin (x₀ - weightedProj H C (dualPoint f g Θ₀ σ α x₀ y)), v⟫_ℝ =
      ⟪σ • J.toEuclideanLin (H⁻¹.toEuclideanLin (gradient f x₀ + σ • Jᵀ.toEuclideanLin y)), v⟫_ℝ +
        ⟪σ • J.toEuclideanLin r, v⟫_ℝ := by
    rw [← hcombine, map_add, smul_add, inner_add_left]
  rw [hterm4, smul_sub, inner_add_left, inner_add_left, inner_sub_left, inner_add_left, hJlin]
  ring

/-- **Proposition 12 (Eq. (24))**: for `xNext` computed from
`yStar` by weighted projection (Eq. (23)), the dual multiplier update satisfies
`[lam + σ (g(x₀) + 𝒥g(x₀)(xNext - x₀))]_+ = [∇ω(yStar) + σ yStar]_+`. -/
theorem dual_multiplier_update_eq {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} (hΘ₀ : Θ₀.PosSemidef) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam yStar : EuclideanSpace ℝ (Fin p)) :
    let xNext := weightedProj (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)) C
      (dualPoint f g Θ₀ σ α x₀ yStar)
    WithLp.toLp 2 (fun i ↦ max 0 (lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ))) =
      WithLp.toLp 2 (fun i ↦
        max 0 ((gradient (dualObj C f g Θ₀ σ α x₀ lam) yStar + σ • yStar) i)) := by
  intro xNext
  have hgrad := (hasGradientAt_dualObj hne hclosed hconv f g hΘ₀ σ hα x₀ lam yStar).gradient
  ext i; simp only [hgrad, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
    smul_eq_mul]
  rw [jacobianMatrix_toEuclideanLin_sub_apply]; congr 1; ring

/-- **Primal-dual recovery (Eq. (23) and Eq. (20))**: if `yStar ≥ 0`
maximizes `dualObj C f g Θ₀ σ α x₀ lam` over the nonnegative orthant `{y | ∀ i, 0 ≤ y i}`, then
`xNext = weightedProj (Θ₀ + α • 1) C (dualPoint f g Θ₀ σ α x₀ yStar)` minimizes the
convex-constraint subproblem objective (Eq. (20)) over `C`. -/
theorem isMinOn_convexSubproblem_of_isMaxOn_dualObj {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {Θ₀ : Matrix (Fin n) (Fin n) ℝ} (hΘ₀ : Θ₀.PosSemidef) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam yStar : EuclideanSpace ℝ (Fin p))
    (hyStar_nonneg : ∀ i, 0 ≤ yStar i)
    (hmax : IsMaxOn (dualObj C f g Θ₀ σ α x₀ lam) {y | ∀ i, 0 ≤ y i} yStar) :
    let xNext := weightedProj (Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)) C
      (dualPoint f g Θ₀ σ α x₀ yStar)
    IsMinOn (fun x ↦
      (f x₀ + ⟪gradient f x₀, x - x₀⟫_ℝ + (1 / 2) * ⟪Θ₀.toEuclideanLin (x - x₀), x - x₀⟫_ℝ) +
        (1 / (2 * σ)) * ‖WithLp.toLp 2 (fun i ↦
          max 0 (lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, x - x₀⟫_ℝ)))‖ ^ 2 +
        (α / 2) * ‖x - x₀‖ ^ 2) C xNext := by
  intro xNext; set H := Θ₀ + α • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hH : H.PosDef := posDef_add_smul_one hΘ₀ hα
  have hgrad := hasGradientAt_dualObj hne hclosed hconv f g hΘ₀ σ hα x₀ lam yStar
  set gVal := -(σ • yStar) + lam + σ • (WithLp.toLp 2 (fun i ↦ g i x₀) -
    (jacobianMatrix g x₀).toEuclideanLin (x₀ - xNext))
  have hgrad_le : ∀ y : EuclideanSpace ℝ (Fin p), (∀ i, 0 ≤ y i) → ⟪gVal, y - yStar⟫_ℝ ≤ 0 := by
    intro y hy; let φ : ℝ → ℝ := fun t ↦ dualObj C f g Θ₀ σ α x₀ lam (yStar + t • (y - yStar))
    have hφ_deriv : HasDerivAt φ ⟪gVal, y - yStar⟫_ℝ 0 := by
      let Lline := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (y - yStar)
      have hline : HasDerivAt (fun t : ℝ ↦ yStar + t • (y - yStar)) (y - yStar) (0 : ℝ) := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have hfun : (fun t : ℝ ↦ yStar + t • (y - yStar)) = fun t ↦ yStar + Lline t := by
          funext t; simp [Lline]
        rw [hfun]; convert (hasFDerivAt_const yStar (0 : ℝ)).fun_add Lline.hasFDerivAt using 1
        ext s; simp [Lline]
      have hgrad0 : HasFDerivAt (dualObj C f g Θ₀ σ α x₀ lam)
          (InnerProductSpace.toDual ℝ _ gVal) (yStar + (0 : ℝ) • (y - yStar)) := by
        simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
      simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgrad0.comp_hasDerivAt (0 : ℝ) hline
    by_contra hpos; push Not at hpos
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ • (φ (0 + t) - φ 0) :=
      hφ_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
    obtain ⟨t, ht_slope, ht0, _⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hmem : ∀ i, 0 ≤ (yStar + t • (y - yStar)) i := fun i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      nlinarith [hyStar_nonneg i, hy i]
    have hle_max : φ t ≤ φ 0 := by
      simpa only [φ, zero_smul, add_zero, Set.mem_ofPred_eq] using hmax hmem
    rw [zero_add, smul_eq_mul] at ht_slope
    have hlt : 0 < φ t - φ 0 := by
      have hmul := mul_pos ht0 ht_slope; rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
    linarith
  have hgVal_coord : ∀ i : Fin p,
      gVal i = lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ) - σ * yStar i := fun i ↦ by
    simp only [gVal, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [jacobianMatrix_toEuclideanLin_sub_apply]; ring
  have hgVal_nonpos : ∀ i : Fin p, gVal i ≤ 0 := fun i ↦ by
    let y : EuclideanSpace ℝ (Fin p) := yStar + EuclideanSpace.single i 1
    have hy : ∀ j, 0 ≤ y j := fun j ↦ by
      simp only [y, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
      by_cases hij : j = i
      · subst hij; simp only [ite_true]; linarith [hyStar_nonneg j]
      · simp only [hij, ite_false, add_zero]; exact hyStar_nonneg j
    have h := hgrad_le y hy; have hsub : y - yStar = EuclideanSpace.single i 1 := by simp [y]
    rwa [hsub, EuclideanSpace.inner_single_right, one_mul] at h
  have hcomp_zero : ∀ i : Fin p, yStar i * gVal i = 0 := fun i ↦ by
    have h1 : ⟪gVal, 0 - yStar⟫_ℝ ≤ 0 := hgrad_le 0 (fun _ ↦ le_rfl)
    rw [zero_sub, inner_neg_right, neg_nonpos, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [star_trivial, dotProduct] at h1
    have hterm_le : ∀ j ∈ Finset.univ, yStar j * gVal j ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hyStar_nonneg j) (hgVal_nonpos j)
    have hsum_eq : ∑ j : Fin p, yStar j * gVal j = 0 := le_antisymm (Finset.sum_nonpos hterm_le) h1
    exact (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp hsum_eq i (Finset.mem_univ i)
  have hmax_eq : ∀ i : Fin p,
      max 0 (lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ)) = σ * yStar i := fun i ↦ by
    have hgi := hgVal_coord i; have hle0 := hgVal_nonpos i; have hcz := hcomp_zero i
    rcases mul_eq_zero.mp hcz with hy0 | hg0
    · rw [hy0, mul_zero, sub_zero] at hgi; rw [← hgi, max_eq_left hle0, hy0, mul_zero]
    · have heq : lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ) = σ * yStar i := by
        linarith
      rw [heq, max_eq_right (mul_nonneg hσ.le (hyStar_nonneg i))]
  intro x hx
  set z : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i ↦ max 0 (lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, x - x₀⟫_ℝ)))
  set w : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i ↦ max 0 (-(lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, x - x₀⟫_ℝ))))
  have hbal : lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀) +
      σ • (jacobianMatrix g x₀).toEuclideanLin (x - x₀) - z + w = 0 := by
    ext i; simp only [z, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, jacobianMatrix_toEuclideanLin_apply]
    set a := lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, x - x₀⟫_ℝ)
    have ha : lam i + σ * g i x₀ + σ * ⟪gradient (g i) x₀, x - x₀⟫_ℝ = a := by ring
    rw [ha]; rcases le_total 0 a with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  have hlag_x : slackLagrangian f g Θ₀ σ α x₀ lam x z w yStar =
      (f x₀ + ⟪gradient f x₀, x - x₀⟫_ℝ + (1 / 2) * ⟪Θ₀.toEuclideanLin (x - x₀), x - x₀⟫_ℝ) +
        (1 / (2 * σ)) * ‖z‖ ^ 2 + (α / 2) * ‖x - x₀‖ ^ 2 := by
    rw [slackLagrangian_def, hbal, inner_zero_right]; ring
  have hdual_le := (dualObj_add_eq_inf_slackLagrangian hne hclosed hconv f g hΘ₀ hσ hα x₀ lam
    hyStar_nonneg).2.1 x hx z w (fun i ↦ le_max_left 0 _) (fun i ↦ le_max_left 0 _)
  have hdual_eq := (dualObj_add_eq_inf_slackLagrangian hne hclosed hconv f g hΘ₀ hσ hα x₀ lam
    hyStar_nonneg).1
  have hzNext_eq : WithLp.toLp 2 (fun i ↦
        max 0 (lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ))) = σ • yStar := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]; exact hmax_eq i
  have hinner_xNext : ⟪yStar, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀) +
      σ • (jacobianMatrix g x₀).toEuclideanLin (xNext - x₀) - σ • yStar + 0⟫_ℝ = 0 := by
    rw [add_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, jacobianMatrix_toEuclideanLin_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hgi := hgVal_coord i; have hcz := hcomp_zero i
    have : lam i + σ * g i x₀ + σ * ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ - σ * yStar i = gVal i := by
      linarith
    rwa [this, mul_comm]
  have hlag_xNext : slackLagrangian f g Θ₀ σ α x₀ lam xNext (σ • yStar) 0 yStar =
      (f x₀ + ⟪gradient f x₀, xNext - x₀⟫_ℝ +
          (1 / 2) * ⟪Θ₀.toEuclideanLin (xNext - x₀), xNext - x₀⟫_ℝ) +
        (1 / (2 * σ)) * ‖σ • yStar‖ ^ 2 + (α / 2) * ‖xNext - x₀‖ ^ 2 := by
    rw [slackLagrangian_def, hinner_xNext]; ring
  change (f x₀ + ⟪gradient f x₀, xNext - x₀⟫_ℝ +
      (1 / 2) * ⟪Θ₀.toEuclideanLin (xNext - x₀), xNext - x₀⟫_ℝ) +
    (1 / (2 * σ)) * ‖WithLp.toLp 2 (fun i ↦
      max 0 (lam i + σ * (g i x₀ + ⟪gradient (g i) x₀, xNext - x₀⟫_ℝ)))‖ ^ 2 +
    (α / 2) * ‖xNext - x₀‖ ^ 2 ≤
    (f x₀ + ⟪gradient f x₀, x - x₀⟫_ℝ + (1 / 2) * ⟪Θ₀.toEuclideanLin (x - x₀), x - x₀⟫_ℝ) +
    (1 / (2 * σ)) * ‖z‖ ^ 2 + (α / 2) * ‖x - x₀‖ ^ 2
  rw [hzNext_eq, ← hlag_xNext, hdual_eq, ← hlag_x]; exact hdual_le

/-! ### Diagonal Specialization `Θ₀ = η • 1` (Eq. (25)) -/

private lemma inv_smul_one_eq {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hmul : (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]
  exact Matrix.inv_eq_right_inv hmul

/-- Specialization of `dualPoint` when `Θ₀ = η • 1` with `0 < α + η`. -/
theorem dualPoint_smul_one (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) {σ α η : ℝ} (hpos : 0 < α + η)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    dualPoint f g (η • (1 : Matrix (Fin n) (Fin n) ℝ)) σ α x₀ y =
      x₀ - (α + η)⁻¹ • (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y) := by
  rw [dualPoint_def, show η • (1 : Matrix (Fin n) (Fin n) ℝ) + α • 1 = (α + η) • 1 by
      rw [← add_smul, add_comm], inv_smul_one_eq hpos.ne', smul_one_toEuclideanLin]

/-- Diagonal specialization of the dual objective (Eq. (25)): when `Θ₀ = η • 1` with
`0 < α + η` and `C` is nonempty, closed, and convex, `dualObj` simplifies to the unweighted
Euclidean distance and squared-norm form. -/
theorem dualObj_smul_one {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {σ α η : ℝ} (hpos : 0 < α + η)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam y : EuclideanSpace ℝ (Fin p)) :
    dualObj C f g (η • (1 : Matrix (Fin n) (Fin n) ℝ)) σ α x₀ lam y =
      -(σ / 2) * ‖y‖ ^ 2 + ⟪y, lam + σ • WithLp.toLp 2 (fun i ↦ g i x₀)⟫_ℝ -
        (1 / (2 * (α + η))) *
          ‖gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y‖ ^ 2 +
        ((α + η) / 2) * Metric.infDist (x₀ - (α + η)⁻¹ •
          (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y)) C ^ 2 := by
  have hsum : η • (1 : Matrix (Fin n) (Fin n) ℝ) + α • 1 = (α + η) • 1 := by
    rw [← add_smul, add_comm]
  rw [dualObj_def, dualPoint_smul_one f g hpos x₀ y, hsum, inv_smul_one_eq hpos.ne',
    weightedNorm_smul_one (inv_nonneg.mpr hpos.le),
    weightedDistToSet_smul_one hpos hne hclosed hconv, mul_pow, mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr hpos.le), Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']

/-- Diagonal specialization of the primal recovery formula (Eq. (23) with `Θ₀ = η • 1`):
`weightedProj (η • 1 + α • 1) C (dualPoint ...)` reduces to the standard Euclidean projection
`Optimization.metricProj C (x₀ - (α + η)⁻¹ • (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ y))`. -/
theorem weightedProj_dualPoint_smul_one {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    {σ α η : ℝ} (hpos : 0 < α + η)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    weightedProj (η • (1 : Matrix (Fin n) (Fin n) ℝ) + α • 1) C
        (dualPoint f g (η • (1 : Matrix (Fin n) (Fin n) ℝ)) σ α x₀ y) =
      Optimization.metricProj C
        (x₀ - (α + η)⁻¹ • (gradient f x₀ + σ • (jacobianMatrix g x₀)ᵀ.toEuclideanLin y)) := by
  rw [show η • (1 : Matrix (Fin n) (Fin n) ℝ) + α • 1 = (α + η) • 1 by rw [← add_smul, add_comm],
    dualPoint_smul_one f g hpos x₀ y, weightedProj_smul_one hpos hne hclosed hconv]

end DualSubproblem
end WeightedProjectionTheory
end Papers.arxiv_2204_10986

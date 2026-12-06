module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.SurfaceBasis
public import Papers.arxiv_2207_11141.CurveBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Sharp 2D Surface Basis Lipschitz Constants, Projected Residuals, and Bound Counterexamples

This module establishes the sharp global Lipschitz constants and `C^1` seminorms of the truncated
2D tensor-product Fourier surface basis, defines the weighted 2D residual vector fields, feasible
weight polytope, and radial projection operator together with their repaired `(1 - ε)`-Lipschitz
and `< 1` derivative-norm guarantees, and proves genuine-carrier counterexamples refuting the
printed Frobenius bound $\sqrt{k^2 + 2 l^2} / (k l)$. Proved under standard Lean axioms.

## Main declarations

* Sharp 2D basis Lipschitz constants and `derivNorm 1`:
  * `Papers.arxiv_2207_11141.lipschitzWith_surfXiField₁`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfEtaField₁`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfPhiField₁`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfXiField₂`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfEtaField₂`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfPhiField₂`.
  * `Papers.arxiv_2207_11141.surfaceBasisLip`,
    `Papers.arxiv_2207_11141.surfaceBasisLip_nonneg`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfaceBasisField`,
    `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfaceBasisField`,
    `Papers.arxiv_2207_11141.derivNorm_one_surfaceBasisSmooth`.
* 2D surface residual fields, feasible set, and radial projection:
  * `Papers.arxiv_2207_11141.surfaceResidual`,
    `Papers.arxiv_2207_11141.contDiff_surfaceResidual`,
    `Papers.arxiv_2207_11141.isTangentToUnitSquareBoundary_surfaceResidual`,
    `Papers.arxiv_2207_11141.surfaceResidualSmooth`,
    `Papers.arxiv_2207_11141.derivNorm_one_surfaceResidualSmooth_le`.
  * `Papers.arxiv_2207_11141.surfaceFeasibleSet`,
    `Papers.arxiv_2207_11141.surfaceProject`,
    `Papers.arxiv_2207_11141.surfaceProject_mem_feasibleSet`,
    `Papers.arxiv_2207_11141.surfaceProject_eq_self_of_mem`,
    `Papers.arxiv_2207_11141.surfaceProject_idempotent`,
    `Papers.arxiv_2207_11141.lipschitzWith_surfaceResidual_project`,
    `Papers.arxiv_2207_11141.derivNorm_one_surfaceResidualSmooth_project_lt_one`.
* Genuine-carrier counterexamples to the printed bound $\sqrt{k^2 + 2 l^2} / (k l)$:
  * `Papers.arxiv_2207_11141.statedSurfaceBound`,
    `Papers.arxiv_2207_11141.statedSurfaceBound_lt_two_div`,
    `Papers.arxiv_2207_11141.surfEtaField₁_fderiv_gt_statedSurfaceBound`,
    `Papers.arxiv_2207_11141.not_lipschitzOnWith_surfEtaField₁_statedSurfaceBound`,
    `Papers.arxiv_2207_11141.surfPhiField₁_fderiv_gt_statedSurfaceBound`,
    `Papers.arxiv_2207_11141.not_lipschitzOnWith_surfPhiField₁_statedSurfaceBound`,
    `Papers.arxiv_2207_11141.surfEtaField₁_counterexample_eq49`,
    `Papers.arxiv_2207_11141.surfPhiField₁_counterexample_eq49`,
    `Papers.arxiv_2207_11141.weightedProject_statedSurfaceBound_not_one_lipschitz`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, Section 5.2, lines 1043–1058, eqs. (5.9)–(5.10)).

## Formalization notes

* On `main.tex` line 1051 (`arXiv:2207.11141v2`, eq. (5.9)), the
  printed bound $\sqrt{k^2 + 2 l^2} / (k l)$ omits a factor of `2` when squaring
  $\partial_y \cos(2\pi l y) = -2\pi l \sin(2\pi l y)$ and falls strictly below the sharp
  Lipschitz constant $\max(1 / l, 2 / k)$ whenever $k^2 < 2 l^2$ (already at $k = l = 1$, where
  $2 > \sqrt{3}$). See `Papers/arxiv_2207_11141/README.md`.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Sharp 2D Basis Lipschitz Constants and `derivNorm 1` -/

section SurfaceBasisLipschitz

private lemma lipschitzWith_coordSwap_conj
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    LipschitzWith K (fun p ↦ coordSwap (F (coordSwap p))) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_coordSwap]
  calc ‖F (coordSwap p) - F (coordSwap q)‖
      = dist (F (coordSwap p)) (F (coordSwap q)) := (dist_eq_norm _ _).symm
    _ ≤ (K : ℝ) * dist (coordSwap p) (coordSwap q) := hF.dist_le_mul _ _
    _ = (K : ℝ) * dist p q := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_coordSwap]

/-- Every `surfXiField₁ k` is globally `1`-Lipschitz on `ℝ²`. -/
theorem lipschitzWith_surfXiField₁ (k : ℕ) : LipschitzWith 1 (surfXiField₁ k) := by
  refine lipschitzWith_of_nnNorm_fderiv_le ((contDiff_surfXiField₁ k).differentiable (by simp)) ?_
  intro p
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  exact norm_fderiv_surfXiField₁_le k p

/-- `surfEtaField₁ k l` is globally Lipschitz with sharp constant `max (1 / l) (2 / k)`. -/
theorem lipschitzWith_surfEtaField₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    LipschitzWith (Real.toNNReal (max (1 / (l : ℝ)) (2 / (k : ℝ)))) (surfEtaField₁ k l) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_surfEtaField₁ k l).differentiable (by simp)) ?_
  intro p
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
  exact norm_fderiv_surfEtaField₁_le_max hk hl p

/-- `surfPhiField₁ k l` is globally Lipschitz with sharp constant `max (1 / l) (2 / k)`. -/
theorem lipschitzWith_surfPhiField₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    LipschitzWith (Real.toNNReal (max (1 / (l : ℝ)) (2 / (k : ℝ)))) (surfPhiField₁ k l) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_surfPhiField₁ k l).differentiable (by simp)) ?_
  intro p
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
  exact norm_fderiv_surfPhiField₁_le_max hk hl p

/-- Every `surfXiField₂ k` is globally `1`-Lipschitz on `ℝ²`. -/
theorem lipschitzWith_surfXiField₂ (k : ℕ) : LipschitzWith 1 (surfXiField₂ k) := by
  rw [show surfXiField₂ k = fun p ↦ coordSwap (surfXiField₁ k (coordSwap p)) from
    funext (surfXiField₂_def k)]
  exact lipschitzWith_coordSwap_conj (lipschitzWith_surfXiField₁ k)

/-- `surfEtaField₂ k l` is globally Lipschitz with sharp constant `max (1 / l) (2 / k)`. -/
theorem lipschitzWith_surfEtaField₂ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    LipschitzWith (Real.toNNReal (max (1 / (l : ℝ)) (2 / (k : ℝ)))) (surfEtaField₂ k l) := by
  rw [show surfEtaField₂ k l = fun p ↦ coordSwap (surfEtaField₁ k l (coordSwap p)) from
    funext (surfEtaField₂_def k l)]
  exact lipschitzWith_coordSwap_conj (lipschitzWith_surfEtaField₁ hk hl)

/-- `surfPhiField₂ k l` is globally Lipschitz with sharp constant `max (1 / l) (2 / k)`. -/
theorem lipschitzWith_surfPhiField₂ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    LipschitzWith (Real.toNNReal (max (1 / (l : ℝ)) (2 / (k : ℝ)))) (surfPhiField₂ k l) := by
  rw [show surfPhiField₂ k l = fun p ↦ coordSwap (surfPhiField₁ k l (coordSwap p)) from
    funext (surfPhiField₂_def k l)]
  exact lipschitzWith_coordSwap_conj (lipschitzWith_surfPhiField₁ hk hl)

/-- Sharp Lipschitz constant of `surfaceBasisField N idx` on `[0, 1]²` and on `ℝ²`. -/
def surfaceBasisLip (N : ℕ) (idx : SurfaceBasisIndex N) : ℝ :=
  match idx with
  | .xi₁ _ => 1
  | .eta₁ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))
  | .phi₁ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))
  | .xi₂ _ => 1
  | .eta₂ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))
  | .phi₂ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))

theorem surfaceBasisLip_def (N : ℕ) (idx : SurfaceBasisIndex N) :
    surfaceBasisLip N idx =
      match idx with
      | .xi₁ _ => 1
      | .eta₁ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))
      | .phi₁ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))
      | .xi₂ _ => 1
      | .eta₂ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1))
      | .phi₂ k l => max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1)) := by
  rfl

@[simp, grind =]
theorem surfaceBasisLip_xi₁ {N : ℕ} (k : Fin N) :
    surfaceBasisLip N (.xi₁ k) = 1 := by rfl

@[simp, grind =]
theorem surfaceBasisLip_eta₁ {N : ℕ} (k l : Fin N) :
    surfaceBasisLip N (.eta₁ k l) = max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem surfaceBasisLip_phi₁ {N : ℕ} (k l : Fin N) :
    surfaceBasisLip N (.phi₁ k l) = max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem surfaceBasisLip_xi₂ {N : ℕ} (k : Fin N) :
    surfaceBasisLip N (.xi₂ k) = 1 := by rfl

@[simp, grind =]
theorem surfaceBasisLip_eta₂ {N : ℕ} (k l : Fin N) :
    surfaceBasisLip N (.eta₂ k l) = max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem surfaceBasisLip_phi₂ {N : ℕ} (k l : Fin N) :
    surfaceBasisLip N (.phi₂ k l) = max (1 / ((l.1 : ℝ) + 1)) (2 / ((k.1 : ℝ) + 1)) := by rfl

/-- Every sharp surface basis Lipschitz constant is nonnegative. -/
theorem surfaceBasisLip_nonneg (N : ℕ) (idx : SurfaceBasisIndex N) :
    0 ≤ surfaceBasisLip N idx := by
  cases idx with
  | xi₁ _ | xi₂ _ => exact zero_le_one
  | eta₁ _ _ | phi₁ _ _ | eta₂ _ _ | phi₂ _ _ => exact le_max_of_le_left (by positivity)

/-- Every truncated 2D surface basis vector field is globally Lipschitz with sharp constant
`surfaceBasisLip N idx`. -/
theorem lipschitzWith_surfaceBasisField (N : ℕ) (idx : SurfaceBasisIndex N) :
    LipschitzWith (Real.toNNReal (surfaceBasisLip N idx)) (surfaceBasisField N idx) := by
  cases idx with
  | xi₁ k =>
    simpa [Real.toNNReal_one] using lipschitzWith_surfXiField₁ (k.1 + 1)
  | eta₁ k l =>
    simpa using lipschitzWith_surfEtaField₁ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)
  | phi₁ k l =>
    simpa using lipschitzWith_surfPhiField₁ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)
  | xi₂ k =>
    simpa [Real.toNNReal_one] using lipschitzWith_surfXiField₂ (k.1 + 1)
  | eta₂ k l =>
    simpa using lipschitzWith_surfEtaField₂ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)
  | phi₂ k l =>
    simpa using lipschitzWith_surfPhiField₂ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfaceBasisField N idx)(p)‖ = surfaceBasisLip N idx`. -/
theorem sSup_norm_fderiv_surfaceBasisField (N : ℕ) (idx : SurfaceBasisIndex N) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfaceBasisField N idx) p‖) '' unitSquareSet) =
      surfaceBasisLip N idx := by
  cases idx with
  | xi₁ k =>
    simpa using sSup_norm_fderiv_surfXiField₁ (Nat.succ_le_succ k.1.zero_le)
  | eta₁ k l =>
    simpa using sSup_norm_fderiv_surfEtaField₁ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)
  | phi₁ k l =>
    simpa using sSup_norm_fderiv_surfPhiField₁ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)
  | xi₂ k =>
    simpa using sSup_norm_fderiv_surfXiField₂ (Nat.succ_le_succ k.1.zero_le)
  | eta₂ k l =>
    simpa using sSup_norm_fderiv_surfEtaField₂ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)
  | phi₂ k l =>
    simpa using sSup_norm_fderiv_surfPhiField₂ (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le)

/-- Exact `C^1` seminorm `derivNorm 1 (surfaceBasisSmooth N idx) = surfaceBasisLip N idx`. -/
theorem derivNorm_one_surfaceBasisSmooth (N : ℕ) (idx : SurfaceBasisIndex N) :
    CompactContDiffMap.derivNorm 1 (surfaceBasisSmooth N idx) = surfaceBasisLip N idx := by
  rw [CompactContDiffMap.derivNorm_one_eq_sSup_fderivWithin uniqueDiffOn_unitSquareSet]
  have himg : (fun x ↦ ‖fderivWithin ℝ (surfaceBasisSmooth N idx).extend unitSquareSet x‖) ''
        unitSquareSet =
      (fun p ↦ ‖fderiv ℝ (surfaceBasisField N idx) p‖) '' unitSquareSet := by
    refine Set.image_congr fun x hx ↦ ?_
    rw [CompactContDiffMap.fderivWithin_extend_eq_of_eqOn (surfaceBasisSmooth N idx)
        (fun y ↦ (surfaceBasisSmooth_apply N idx y).symm) hx,
      fderivWithin_unitSquareSet_eq_fderiv (contDiff_surfaceBasisField N idx) hx]
  rw [himg, sSup_norm_fderiv_surfaceBasisField]

end SurfaceBasisLipschitz

/-! ### 2. Surface Residual Vector Fields, Feasible Set, and Radial Projection -/

section SurfaceResidualAndProjection

/-- Weighted 2D surface residual vector field built from the frequency-`N` Fourier basis. -/
def surfaceResidual (N : ℕ) (w : SurfaceBasisIndex N → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ idx, w idx • surfaceBasisField N idx p

theorem surfaceResidual_def (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    surfaceResidual N w = fun p ↦ ∑ idx, w idx • surfaceBasisField N idx p := by rfl

@[simp, grind =]
theorem surfaceResidual_apply (N : ℕ) (w : SurfaceBasisIndex N → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    surfaceResidual N w p = ∑ idx, w idx • surfaceBasisField N idx p := by rfl

/-- Every 2D surface residual vector field is `C^∞` on `ℝ²`. -/
theorem contDiff_surfaceResidual (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    ContDiff ℝ ∞ (surfaceResidual N w) :=
  ContDiff.sum fun idx _ ↦ (contDiff_surfaceBasisField N idx).const_smul (w idx)

/-- Every 2D surface residual vector field is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfaceResidual (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    IsTangentToUnitSquareBoundary (surfaceResidual N w) :=
  isTangentToUnitSquareBoundary_sum_smul (isTangentToUnitSquareBoundary_surfaceBasisField N) w

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfaceResidual N w`. -/
def surfaceResidualSmooth (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfaceResidual N w) (contDiff_surfaceResidual N w)

theorem surfaceResidualSmooth_def (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    surfaceResidualSmooth N w =
      CompactContDiffMap.ofContDiff (surfaceResidual N w) (contDiff_surfaceResidual N w) := by
  rfl

@[simp, grind =]
theorem surfaceResidualSmooth_apply (N : ℕ) (w : SurfaceBasisIndex N → ℝ) (x : unitSquareSet) :
    surfaceResidualSmooth N w x = surfaceResidual N w x.1 := by rfl

/-- Pointwise evaluation of `(surfaceResidualSmooth N w).extend` on `unitSquareSet`. -/
theorem surfaceResidualSmooth_extend_of_mem (N : ℕ) (w : SurfaceBasisIndex N → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    (surfaceResidualSmooth N w).extend x = surfaceResidual N w x := by
  rw [(surfaceResidualSmooth N w).extend_apply_of_mem hx, surfaceResidualSmooth_apply]

/-- Decomposition of `surfaceResidualSmooth N w` as a weighted sum of `surfaceBasisSmooth`. -/
theorem surfaceResidualSmooth_eq_sum (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    surfaceResidualSmooth N w =
      ∑ idx : SurfaceBasisIndex N, w idx • surfaceBasisSmooth N idx := by
  ext x i
  have hsum : ∀ (s : Finset (SurfaceBasisIndex N)),
      (∑ idx ∈ s, w idx • surfaceBasisSmooth N idx) x =
        ∑ idx ∈ s, w idx • surfaceBasisField N idx x.1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change w a • surfaceBasisSmooth N a x + (∑ idx ∈ s, w idx • surfaceBasisSmooth N idx) x = _
      rw [surfaceBasisSmooth_apply, ih]
  rw [surfaceResidualSmooth_apply, surfaceResidual_apply, hsum Finset.univ]

/-- First-derivative seminorm triangle inequality for `surfaceResidualSmooth N w`. -/
theorem derivNorm_one_surfaceResidualSmooth_le (N : ℕ) (w : SurfaceBasisIndex N → ℝ) :
    CompactContDiffMap.derivNorm 1 (surfaceResidualSmooth N w) ≤
      ∑ idx : SurfaceBasisIndex N, |w idx| * surfaceBasisLip N idx := by
  rw [surfaceResidualSmooth_eq_sum]
  have hsum : ∀ (s : Finset (SurfaceBasisIndex N)),
      CompactContDiffMap.derivNorm 1 (∑ idx ∈ s, w idx • surfaceBasisSmooth N idx) ≤
        ∑ idx ∈ s, |w idx| * surfaceBasisLip N idx := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, CompactContDiffMap.derivNorm_zero_map]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      calc CompactContDiffMap.derivNorm 1
            (w a • surfaceBasisSmooth N a + ∑ idx ∈ s, w idx • surfaceBasisSmooth N idx)
          ≤ CompactContDiffMap.derivNorm 1 (w a • surfaceBasisSmooth N a) +
              CompactContDiffMap.derivNorm 1 (∑ idx ∈ s, w idx • surfaceBasisSmooth N idx) :=
            CompactContDiffMap.derivNorm_add_le isCompact_unitSquareSet
              uniqueDiffOn_unitSquareSet le_top _ _
        _ ≤ ‖w a‖ * CompactContDiffMap.derivNorm 1 (surfaceBasisSmooth N a) +
              ∑ idx ∈ s, |w idx| * surfaceBasisLip N idx :=
            add_le_add (CompactContDiffMap.derivNorm_smul_le isCompact_unitSquareSet
              uniqueDiffOn_unitSquareSet le_top (w a) (surfaceBasisSmooth N a)) ih
        _ = |w a| * surfaceBasisLip N a + ∑ idx ∈ s, |w idx| * surfaceBasisLip N idx := by
            rw [Real.norm_eq_abs, derivNorm_one_surfaceBasisSmooth]
  exact hsum Finset.univ

/-- The 2D feasible weight set
$\mathcal{W}^\varepsilon = \{w \mid \sum_n |w_n| L_n \le 1 - \varepsilon\}$
using the sharp basis Lipschitz constants `surfaceBasisLip N`. -/
def surfaceFeasibleSet (N : ℕ) (ε : ℝ) : Set (SurfaceBasisIndex N → ℝ) :=
  weightedFeasibleSet (surfaceBasisLip N) ε

theorem surfaceFeasibleSet_def (N : ℕ) (ε : ℝ) :
    surfaceFeasibleSet N ε = weightedFeasibleSet (surfaceBasisLip N) ε := by rfl

@[simp, grind =]
theorem mem_surfaceFeasibleSet_iff {N : ℕ} {ε : ℝ} {w : SurfaceBasisIndex N → ℝ} :
    w ∈ surfaceFeasibleSet N ε ↔
      ∑ idx : SurfaceBasisIndex N, |w idx| * surfaceBasisLip N idx ≤ 1 - ε := by
  simp [surfaceFeasibleSet_def]

/-- Radial scaling projection onto `surfaceFeasibleSet N ε`:
$\pi(w) = \frac{1 - \varepsilon}{\max\{1 - \varepsilon, \sum_n |w_n| L_n\}} \cdot w$. -/
def surfaceProject (N : ℕ) (ε : ℝ) (w : SurfaceBasisIndex N → ℝ) : SurfaceBasisIndex N → ℝ :=
  weightedProject (surfaceBasisLip N) ε w

theorem surfaceProject_def (N : ℕ) (ε : ℝ) (w : SurfaceBasisIndex N → ℝ) :
    surfaceProject N ε w = weightedProject (surfaceBasisLip N) ε w := by rfl

@[simp, grind =]
theorem surfaceProject_apply (N : ℕ) (ε : ℝ) (w : SurfaceBasisIndex N → ℝ)
    (idx : SurfaceBasisIndex N) :
    surfaceProject N ε w idx =
      ((1 - ε) / max (1 - ε) (∑ j : SurfaceBasisIndex N, |w j| * surfaceBasisLip N j)) *
        w idx := by
  simp [surfaceProject_def]

/-- `surfaceProject N ε` maps every weight vector into `surfaceFeasibleSet N ε` when `ε ≤ 1`. -/
theorem surfaceProject_mem_feasibleSet (N : ℕ) {ε : ℝ} (hε : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    surfaceProject N ε w ∈ surfaceFeasibleSet N ε :=
  weightedProject_mem_feasibleSet hε w

/-- `surfaceProject N ε` fixes every weight vector already in `surfaceFeasibleSet N ε` when
`ε < 1`. -/
theorem surfaceProject_eq_self_of_mem (N : ℕ) {ε : ℝ} (hε : ε < 1) {w : SurfaceBasisIndex N → ℝ}
    (hw : w ∈ surfaceFeasibleSet N ε) :
    surfaceProject N ε w = w :=
  weightedProject_eq_self_of_mem hε hw

/-- `surfaceProject N ε` is idempotent for `ε < 1`. -/
theorem surfaceProject_idempotent (N : ℕ) {ε : ℝ} (hε : ε < 1) (w : SurfaceBasisIndex N → ℝ) :
    surfaceProject N ε (surfaceProject N ε w) = surfaceProject N ε w :=
  weightedProject_idempotent hε w

/-- Projecting surface weights via `surfaceProject N ε` ensures the resulting 2D residual vector
field is globally `(1 - ε)`-Lipschitz on `ℝ²` whenever `ε ≤ 1`. -/
theorem lipschitzWith_surfaceResidual_project (N : ℕ) {ε : ℝ} (hε : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    LipschitzWith (Real.toNNReal (1 - ε)) (surfaceResidual N (surfaceProject N ε w)) := by
  simpa [surfaceResidual_def, surfaceProject_def] using
    lipschitzWith_weightedProject_sum_smul (surfaceBasisLip_nonneg N)
      (lipschitzWith_surfaceBasisField N) hε w

/-- On `unitSquareSet`, `(surfaceResidualSmooth N (surfaceProject N ε w)).extend` is
`(1 - ε)`-Lipschitz whenever `ε ≤ 1`. -/
theorem lipschitzOnWith_surfaceResidualSmooth_project (N : ℕ) {ε : ℝ} (hε : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    LipschitzOnWith (Real.toNNReal (1 - ε))
      (surfaceResidualSmooth N (surfaceProject N ε w)).extend unitSquareSet := by
  intro x hx y hy
  rw [surfaceResidualSmooth_extend_of_mem N _ hx, surfaceResidualSmooth_extend_of_mem N _ hy]
  exact lipschitzWith_surfaceResidual_project N hε w x y

/-- Projecting weights via `surfaceProject N ε` ensures
`derivNorm 1 (surfaceResidualSmooth N (surfaceProject N ε w)) ≤ 1 - ε` whenever `ε ≤ 1`. -/
theorem derivNorm_one_surfaceResidualSmooth_project_le (N : ℕ) {ε : ℝ} (hε : ε ≤ 1)
    (w : SurfaceBasisIndex N → ℝ) :
    CompactContDiffMap.derivNorm 1 (surfaceResidualSmooth N (surfaceProject N ε w)) ≤ 1 - ε :=
  (derivNorm_one_surfaceResidualSmooth_le N (surfaceProject N ε w)).trans
    (mem_surfaceFeasibleSet_iff.mp (surfaceProject_mem_feasibleSet N hε w))

/-- Projecting weights via `surfaceProject N ε` ensures
`derivNorm 1 (surfaceResidualSmooth N (surfaceProject N ε w)) ≤ 1 - ε < 1` for `0 < ε ≤ 1`. -/
theorem derivNorm_one_surfaceResidualSmooth_project_lt_one (N : ℕ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (w : SurfaceBasisIndex N → ℝ) :
    CompactContDiffMap.derivNorm 1 (surfaceResidualSmooth N (surfaceProject N ε w)) ≤ 1 - ε ∧
      1 - ε < 1 :=
  ⟨derivNorm_one_surfaceResidualSmooth_project_le N hε₁ w, sub_lt_self 1 hε₀⟩

end SurfaceResidualAndProjection

/-! ### 3. Counterexamples to the Printed Bound $\sqrt{k^2 + 2 l^2} / (k l)$ -/

section StatedSurfaceBoundCounterexamples

/-- The printed surface basis bound $\sqrt{k^2 + 2 l^2} / (k l)$ obtained when omitting the square
on the factor `2` from differentiating $\cos(2\pi l y)$ or $\sin(2\pi l y)$. -/
def statedSurfaceBound (k l : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) ^ 2 + 2 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ))

theorem statedSurfaceBound_def (k l : ℕ) :
    statedSurfaceBound k l =
      Real.sqrt ((k : ℝ) ^ 2 + 2 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ)) := by
  rfl

/-- `statedSurfaceBound k l` is always nonnegative. -/
theorem statedSurfaceBound_nonneg (k l : ℕ) : 0 ≤ statedSurfaceBound k l := by
  rw [statedSurfaceBound_def]
  positivity

/-- Whenever `0 < k`, `0 < l`, and `k ^ 2 < 2 * l ^ 2`, `statedSurfaceBound k l` is strictly less
than `2 / k`. -/
theorem statedSurfaceBound_lt_two_div {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k ^ 2 < 2 * l ^ 2) :
    statedSurfaceBound k l < 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hklR : (k : ℝ) ^ 2 < 2 * (l : ℝ) ^ 2 := by exact_mod_cast hkl
  rw [statedSurfaceBound_def, div_lt_div_iff₀ (mul_pos hkpos hlpos) hkpos]
  have hrt : Real.sqrt ((k : ℝ) ^ 2 + 2 * (l : ℝ) ^ 2) < 2 * (l : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  nlinarith

private lemma mem_unitSquareSet_of_bounds {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    WithLp.toLp 2 ![x, y] ∈ unitSquareSet :=
  mem_unitSquareSet_iff.mpr ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩

private lemma unitSquareSet_mem_nhds_of_mem_Ioo {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    unitSquareSet ∈ nhds (WithLp.toLp 2 ![x, y]) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ioo (0 : ℝ) 1 ∩
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Ioo (0 : ℝ) 1
  have hopen : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩)
    fun _ hq ↦ mem_unitSquareSet_iff.mpr ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩

private lemma norm_fderiv_surfEtaField₁_at_peak {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ‖fderiv ℝ (surfEtaField₁ k l) (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (4 * (l : ℝ))])‖ =
      2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hargx : Real.pi * k * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hkpos.ne']
  have hargy : 2 * Real.pi * l * (1 / (4 * (l : ℝ))) = Real.pi / 2 := by
    field_simp [hlpos.ne']; ring
  rw [norm_fderiv_surfEtaField₁ hk hl]
  change Real.sqrt
      ((Real.cos (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.cos (2 * Real.pi * l * (1 / (4 * (l : ℝ)))) / l) ^ 2 +
        (2 * Real.sin (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.sin (2 * Real.pi * l * (1 / (4 * (l : ℝ)))) / k) ^ 2) = 2 / (k : ℝ)
  rw [hargx, hargy, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / k)]

private lemma norm_fderiv_surfPhiField₁_at_bdry_peak {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ‖fderiv ℝ (surfPhiField₁ k l) (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 0])‖ = 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hargx : Real.pi * k * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hkpos.ne']
  rw [norm_fderiv_surfPhiField₁ hk hl]
  change Real.sqrt
      ((Real.cos (Real.pi * k * (1 / (2 * (k : ℝ)))) * Real.sin (2 * Real.pi * l * 0) / l) ^ 2 +
        (2 * Real.sin (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.cos (2 * Real.pi * l * 0) / k) ^ 2) = 2 / (k : ℝ)
  rw [hargx, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / k)]

private lemma norm_fderiv_surfPhiField₁_at_int_peak {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ‖fderiv ℝ (surfPhiField₁ k l) (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (2 * (l : ℝ))])‖ =
      2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hargx : Real.pi * k * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hkpos.ne']
  have hargy : 2 * Real.pi * l * (1 / (2 * (l : ℝ))) = Real.pi := by field_simp [hlpos.ne']
  rw [norm_fderiv_surfPhiField₁ hk hl]
  change Real.sqrt
      ((Real.cos (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.sin (2 * Real.pi * l * (1 / (2 * (l : ℝ)))) / l) ^ 2 +
        (2 * Real.sin (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.cos (2 * Real.pi * l * (1 / (2 * (l : ℝ)))) / k) ^ 2) = 2 / (k : ℝ)
  rw [hargx, hargy, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_pi, Real.cos_pi]
  have hsq : (2 * 1 * (-1 : ℝ) / (k : ℝ)) ^ 2 = (2 / (k : ℝ)) ^ 2 := by ring
  rw [zero_mul, zero_div, zero_pow two_ne_zero, zero_add, hsq,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / k)]

/-- For all `0 < k`, `0 < l` with `k ^ 2 < 2 * l ^ 2`, `surfEtaField₁ k l` has Jacobian operator
norm strictly exceeding `statedSurfaceBound k l` at an interior point of `unitSquareSet`. -/
theorem surfEtaField₁_fderiv_gt_statedSurfaceBound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k ^ 2 < 2 * l ^ 2) :
    ∃ p ∈ unitSquareSet, statedSurfaceBound k l < ‖fderiv ℝ (surfEtaField₁ k l) p‖ := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  refine ⟨WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (4 * (l : ℝ))],
    mem_unitSquareSet_of_bounds (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      (by positivity) (by rw [div_le_one (by positivity)]; linarith), ?_⟩
  rw [norm_fderiv_surfEtaField₁_at_peak hk hl]
  exact statedSurfaceBound_lt_two_div hk hl hkl

/-- For all `0 < k`, `0 < l` with `k ^ 2 < 2 * l ^ 2`, `statedSurfaceBound k l` fails to be a
Lipschitz constant for `surfEtaField₁ k l` on `unitSquareSet`. -/
theorem not_lipschitzOnWith_surfEtaField₁_statedSurfaceBound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k ^ 2 < 2 * l ^ 2) :
    ¬ LipschitzOnWith (Real.toNNReal (statedSurfaceBound k l))
      (surfEtaField₁ k l) unitSquareSet := by
  intro hlip
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hnhds : unitSquareSet ∈
      nhds (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (4 * (l : ℝ))]) :=
    unitSquareSet_mem_nhds_of_mem_Ioo (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
      (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have hle : ‖fderiv ℝ (surfEtaField₁ k l)
        (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (4 * (l : ℝ))])‖ ≤
      (Real.toNNReal (statedSurfaceBound k l) : ℝ) :=
    ((contDiff_surfEtaField₁ k l).differentiable (by simp) _).hasFDerivAt.le_of_lipschitzOn
      hnhds hlip
  rw [Real.coe_toNNReal _ (statedSurfaceBound_nonneg k l),
    norm_fderiv_surfEtaField₁_at_peak hk hl] at hle
  linarith [statedSurfaceBound_lt_two_div hk hl hkl]

/-- For all `0 < k`, `0 < l` with `k ^ 2 < 2 * l ^ 2`, `surfPhiField₁ k l` has Jacobian operator
norm strictly exceeding `statedSurfaceBound k l` at a point of `unitSquareSet`. -/
theorem surfPhiField₁_fderiv_gt_statedSurfaceBound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k ^ 2 < 2 * l ^ 2) :
    ∃ p ∈ unitSquareSet, statedSurfaceBound k l < ‖fderiv ℝ (surfPhiField₁ k l) p‖ := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  refine ⟨WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 0],
    mem_unitSquareSet_of_bounds (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      le_rfl zero_le_one, ?_⟩
  rw [norm_fderiv_surfPhiField₁_at_bdry_peak hk hl]
  exact statedSurfaceBound_lt_two_div hk hl hkl

/-- For all `0 < k`, `0 < l` with `k ^ 2 < 2 * l ^ 2`, `statedSurfaceBound k l` fails to be a
Lipschitz constant for `surfPhiField₁ k l` on `unitSquareSet`. -/
theorem not_lipschitzOnWith_surfPhiField₁_statedSurfaceBound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hkl : k ^ 2 < 2 * l ^ 2) :
    ¬ LipschitzOnWith (Real.toNNReal (statedSurfaceBound k l))
      (surfPhiField₁ k l) unitSquareSet := by
  intro hlip
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hnhds : unitSquareSet ∈
      nhds (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (2 * (l : ℝ))]) :=
    unitSquareSet_mem_nhds_of_mem_Ioo (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
      (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have hle : ‖fderiv ℝ (surfPhiField₁ k l)
        (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (2 * (l : ℝ))])‖ ≤
      (Real.toNNReal (statedSurfaceBound k l) : ℝ) :=
    ((contDiff_surfPhiField₁ k l).differentiable (by simp) _).hasFDerivAt.le_of_lipschitzOn
      hnhds hlip
  rw [Real.coe_toNNReal _ (statedSurfaceBound_nonneg k l),
    norm_fderiv_surfPhiField₁_at_int_peak hk hl] at hle
  linarith [statedSurfaceBound_lt_two_div hk hl hkl]

private lemma statedSurfaceBound_one_one : statedSurfaceBound 1 1 = Real.sqrt 3 := by
  simp [statedSurfaceBound_def]
  norm_num

/-- Concrete `(k, l) = (1, 1)` counterexample for `surfEtaField₁` at `(1/2, 1/4) ∈ unitSquareSet`:
the Jacobian operator norm equals `2 > √3`, and `surfEtaField₁ 1 1` is not `√3`-Lipschitz on
`unitSquareSet`. -/
theorem surfEtaField₁_counterexample_eq49 :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 4]
    p ∈ unitSquareSet ∧
      ‖fderiv ℝ (surfEtaField₁ 1 1) p‖ = 2 ∧
      Real.sqrt ((1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) / (1 * 1) < 2 ∧
      ¬ LipschitzOnWith (Real.toNNReal (Real.sqrt 3)) (surfEtaField₁ 1 1) unitSquareSet := by
  intro p
  have hval : ‖fderiv ℝ (surfEtaField₁ 1 1) p‖ = 2 := by
    simpa [p] using norm_fderiv_surfEtaField₁_at_peak Nat.one_pos Nat.one_pos
  have hlt : Real.sqrt ((1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) / (1 * 1) < 2 := by
    simpa [statedSurfaceBound_def] using
      statedSurfaceBound_lt_two_div Nat.one_pos Nat.one_pos (by norm_num : 1 ^ 2 < 2 * 1 ^ 2)
  refine ⟨mem_unitSquareSet_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hval, hlt, ?_⟩
  simpa [statedSurfaceBound_one_one] using not_lipschitzOnWith_surfEtaField₁_statedSurfaceBound
    Nat.one_pos Nat.one_pos (by norm_num : 1 ^ 2 < 2 * 1 ^ 2)

/-- Concrete `(k, l) = (1, 1)` counterexample for `surfPhiField₁` at `(1/2, 0) ∈ unitSquareSet`:
the Jacobian operator norm equals `2 > √3`, and `surfPhiField₁ 1 1` is not `√3`-Lipschitz on
`unitSquareSet`. -/
theorem surfPhiField₁_counterexample_eq49 :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    p ∈ unitSquareSet ∧
      ‖fderiv ℝ (surfPhiField₁ 1 1) p‖ = 2 ∧
      Real.sqrt ((1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) / (1 * 1) < 2 ∧
      ¬ LipschitzOnWith (Real.toNNReal (Real.sqrt 3)) (surfPhiField₁ 1 1) unitSquareSet := by
  intro p
  have hval : ‖fderiv ℝ (surfPhiField₁ 1 1) p‖ = 2 := by
    simpa [p] using norm_fderiv_surfPhiField₁_at_bdry_peak Nat.one_pos Nat.one_pos
  have hlt : Real.sqrt ((1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2) / (1 * 1) < 2 := by
    simpa [statedSurfaceBound_def] using
      statedSurfaceBound_lt_two_div Nat.one_pos Nat.one_pos (by norm_num : 1 ^ 2 < 2 * 1 ^ 2)
  refine ⟨mem_unitSquareSet_of_bounds (by norm_num) (by norm_num) le_rfl zero_le_one,
    hval, hlt, ?_⟩
  simpa [statedSurfaceBound_one_one] using not_lipschitzOnWith_surfPhiField₁_statedSurfaceBound
    Nat.one_pos Nat.one_pos (by norm_num : 1 ^ 2 < 2 * 1 ^ 2)

/-- Using the uncorrected bound `statedSurfaceBound 1 1 = √3` in `weightedProject` with
`ε = 1 / 10` fixes a weight vector whose residual vector field fails to be `1`-Lipschitz on
`unitSquareSet`. -/
theorem weightedProject_statedSurfaceBound_not_one_lipschitz :
    let ε : ℝ := 1 / 10
    let L : Fin 1 → ℝ := fun _ ↦ statedSurfaceBound 1 1
    let w : Fin 1 → ℝ := fun _ ↦ (1 - ε) / Real.sqrt 3
    w ∈ weightedFeasibleSet L ε ∧
      weightedProject L ε w = w ∧
      ¬ LipschitzOnWith 1 (fun p ↦ weightedProject L ε w 0 • surfEtaField₁ 1 1 p)
        unitSquareSet := by
  intro ε L w
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw_nonneg : 0 ≤ (1 - ε) / Real.sqrt 3 := div_nonneg (by norm_num [ε]) hsqrt3_pos.le
  have hmem : w ∈ weightedFeasibleSet L ε := by
    rw [mem_weightedFeasibleSet_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, L, w,
      statedSurfaceBound_one_one]
    rw [abs_of_nonneg hw_nonneg, div_mul_cancel₀ _ hsqrt3_pos.ne']
  have hproj : weightedProject L ε w = w :=
    weightedProject_eq_self_of_mem (by norm_num [ε]) hmem
  refine ⟨hmem, hproj, ?_⟩
  rw [hproj]
  intro hlip
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 4]
  have hnhds : unitSquareSet ∈ nhds p :=
    unitSquareSet_mem_nhds_of_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsmul := ((contDiff_surfEtaField₁ 1 1).differentiable (by simp) p).hasFDerivAt.const_smul
    (w 0)
  have hle : ‖w 0 • fderiv ℝ (surfEtaField₁ 1 1) p‖ ≤ 1 := by
    simpa using hsmul.le_of_lipschitzOn hnhds hlip
  rw [norm_smul, Real.norm_eq_abs, surfEtaField₁_counterexample_eq49.2.1] at hle
  have habs : |w 0| = (9 / 10 : ℝ) / Real.sqrt 3 := by
    change |(1 - (1 / 10 : ℝ)) / Real.sqrt 3| = _
    rw [abs_of_nonneg hw_nonneg]
    norm_num
  rw [habs] at hle
  have hgt : (1 : ℝ) < (9 / 10 : ℝ) / Real.sqrt 3 * 2 := by
    have hlt : Real.sqrt 3 < 9 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have heq : (9 / 10 : ℝ) / Real.sqrt 3 * 2 = (9 / 5 : ℝ) / Real.sqrt 3 := by ring
    rw [heq, one_lt_div hsqrt3_pos]
    exact hlt
  linarith

end StatedSurfaceBoundCounterexamples

end Papers.arxiv_2207_11141

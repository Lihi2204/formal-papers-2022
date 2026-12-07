/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2207_14480.RelativeSubdiff

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Differentiability

/-!
# Examples, Dependence on `φ`, and Double-Well Convex Relaxation (`arxiv-2207.14480`)

Formalization of Sections 4.1, 4.2, and 4.3 of Obmann–Haltmeier,
*Convergence analysis of critical point regularization with non-convex regularizers*
(`arXiv:2207.14480`).

## Main declarations

* Section 4.1: `tikhonovObj_quad_expansion`, `quadTikhonovOp_inner_eq`,
  `mul_norm_sq_le_inner_quadTikhonovOp`, `mem_relCritPoints_quad_const_iff`,
  `relCritPoints_quad_zero`, `mem_relCritPoints_quad_ellipsoid_iff`, `posPartLp`, `negPartLp`,
  `relCritPoints_posPartLp_eq_singleton`, `relCritPoints_negPartLp_eq_singleton_of_nonneg`,
  `exists_pos_ball_subset_relCritPoints_negPartLp_of_neg`.
* Section 4.2: `doubleWellAtom_le_half_sq`, `abs_doubleWellDeriv_le`,
  `doubleWellAtom_relSubdiff`, `summable_doubleWellAtom`, `memℓp_doubleWellDeriv`, `doubleWellReg`,
  `doubleWellGrad`, `exists_bound_doubleWellGrad_mem_relSubdiff`, `adjoint_diagMulLpCLM`,
  `doubleWell_critPoint_iff`, `doubleWellConvexEnvelopeDeriv`,
  `hasDerivAt_doubleWellConvexEnvelope`, `continuous_doubleWellConvexEnvelope`,
  `monotone_doubleWellConvexEnvelopeDeriv`, `convexOn_doubleWellConvexEnvelope`,
  `doubleWellConvexEnvelope_le_doubleWellAtom`, `le_doubleWellConvexEnvelope_of_convexOn`,
  `doubleWellConvexReg`, `doubleWellConvexGrad`, `convexOn_doubleWellConvexReg`,
  `hasGradientAt_doubleWellConvexReg`, `doubleWellConvex_critPoint_coord_eq_half`,
  `doubleWellConvex_critPoint_coord_of_half_lt`, `doubleWell_critPoint_ne_convex_of_half_lt`.
* Section 4.3: `le_add_phi_iff_isMinOn_max`, `forall_le_add_phi_iff_isMinOn_max`.

## Source correspondence

* `main.tex`: Section 4.1 (`main.tex:706-733`), Section 4.2 (`main.tex:735-802`),
  and Section 4.3 (`main.tex:805-817`).
* Remark (lines 762–764): global relative subdifferentiability requires `Memℓp w 2`.
* Critical points (lines 766–779): `k i ≠ 0` second branch needs
  `q * w i < (α * w i + k i * y i) / (k i ^ 2 + α)`.
* Convex envelope (lines 786–794): uses repaired middle branch from `Defs.lean`.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 4.1: Dependence on `φ` and quadratic ellipsoids -/

section QuadTikhonov

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Quadratic Taylor expansion around `xφ` of the Hilbert-space Tikhonov functional
`(1 / 2) * ‖K x - yδ‖ ^ 2 + (α / 2) * ‖x‖ ^ 2`. -/
theorem tikhonovObj_quad_expansion (K : X →L[ℝ] Y) (yδ : Y) (α : ℝ) (xφ x₀ : X) :
    (1 / 2 : ℝ) * ‖K (xφ + x₀) - yδ‖ ^ 2 + (α / 2) * ‖xφ + x₀‖ ^ 2 =
      (1 / 2 : ℝ) * ‖K xφ - yδ‖ ^ 2 + (α / 2) * ‖xφ‖ ^ 2 +
        ⟪x₀, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) xφ - K.adjoint yδ⟫_ℝ +
        (1 / 2) * ⟪x₀, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) x₀⟫_ℝ := by
  have hnormK : ‖K (xφ + x₀) - yδ‖ ^ 2 =
      ‖K xφ - yδ‖ ^ 2 + 2 * ⟪K.adjoint (K xφ - yδ), x₀⟫_ℝ + ⟪x₀, K.adjoint (K x₀)⟫_ℝ := by
    rw [show K (xφ + x₀) - yδ = (K xφ - yδ) + K x₀ by rw [K.map_add]; abel, norm_add_sq_real,
      ← ContinuousLinearMap.adjoint_inner_left K x₀ (K xφ - yδ),
      ← real_inner_self_eq_norm_sq (K x₀), ← ContinuousLinearMap.adjoint_inner_right K x₀ (K x₀)]
  have hnormX : ‖xφ + x₀‖ ^ 2 = ‖xφ‖ ^ 2 + 2 * ⟪xφ, x₀⟫_ℝ + ⟪x₀, x₀⟫_ℝ := by
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]
  have hinner_r :
      ⟪x₀, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) xφ - K.adjoint yδ⟫_ℝ =
        ⟪K.adjoint (K xφ - yδ), x₀⟫_ℝ + α * ⟪xφ, x₀⟫_ℝ := by
    rw [show (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) xφ - K.adjoint yδ =
      K.adjoint (K xφ - yδ) + α • xφ by
      change K.adjoint (K xφ) + α • xφ - K.adjoint yδ = _; rw [K.adjoint.map_sub]; abel,
      inner_add_right, inner_smul_right, real_inner_comm x₀, real_inner_comm x₀ xφ]
  have hinner_L : ⟪x₀, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) x₀⟫_ℝ =
      ⟪x₀, K.adjoint (K x₀)⟫_ℝ + α * ⟪x₀, x₀⟫_ℝ := by
    change ⟪x₀, K.adjoint (K x₀) + α • x₀⟫_ℝ = _; rw [inner_add_right, inner_smul_right]
  rw [hnormK, hnormX, hinner_r, hinner_L]; ring

/-- Quadratic form identity `⟪v, (K† ∘ K + α I) v⟫ = ‖K v‖ ^ 2 + α * ‖v‖ ^ 2`. -/
theorem quadTikhonovOp_inner_eq (K : X →L[ℝ] Y) (α : ℝ) (v : X) :
    ⟪v, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) v⟫_ℝ = ‖K v‖ ^ 2 + α * ‖v‖ ^ 2 := by
  change ⟪v, K.adjoint (K v) + α • v⟫_ℝ = _
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Positive-definiteness lower bound `α * ‖v‖ ^ 2 ≤ ⟪v, (K† ∘ K + α I) v⟫`. -/
theorem mul_norm_sq_le_inner_quadTikhonovOp (K : X →L[ℝ] Y) (α : ℝ) (v : X) :
    α * ‖v‖ ^ 2 ≤ ⟪v, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) v⟫_ℝ := by
  rw [quadTikhonovOp_inner_eq]; linarith [sq_nonneg ‖K v‖]

private lemma eq_of_quadTikhonovOp_inner_nonpos (K : X →L[ℝ] Y) {α : ℝ} (hα : 0 < α)
    {x x₀ : X} (hle : (1 / 2 : ℝ) * ⟪x - x₀,
      (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) (x - x₀)⟫_ℝ ≤ 0) : x = x₀ := by
  have hpd := mul_norm_sq_le_inner_quadTikhonovOp K α (x - x₀)
  have hnorm0 : ‖x - x₀‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x - x₀‖, norm_nonneg (x - x₀)]))

private lemma hasFDerivAt_quadTikhonov (K : X →L[ℝ] Y) (yδ : Y) (α : ℝ) (x : X) :
    HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
      (InnerProductSpace.toDual ℝ X
        ((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) x - K.adjoint yδ)) x := by
  set L : X →L[ℝ] X := K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X
  set r : X := L x - K.adjoint yδ; rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hquad (h : X) : ((1 / 2 : ℝ) * ‖K (x + h) - yδ‖ ^ 2 + (α / 2) * ‖x + h‖ ^ 2) -
      ((1 / 2 : ℝ) * ‖K x - yδ‖ ^ 2 + (α / 2) * ‖x‖ ^ 2) -
      InnerProductSpace.toDual ℝ X r h = (1 / 2 : ℝ) * ⟪h, L h⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply]
    have hcomm : ⟪r, h⟫_ℝ = ⟪h, r⟫_ℝ := real_inner_comm _ _
    linarith [tikhonovObj_quad_expansion K yδ α x h]
  simp_rw [hquad]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let C : ℝ := (1 / 2 : ℝ) * ‖L‖ + 1; have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : X) (div_pos hε hC)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hbound : ‖(1 / 2 : ℝ) * ⟪h, L h⟫_ℝ‖ ≤ (1 / 2 : ℝ) * ‖L‖ * ‖h‖ * ‖h‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hcs : |⟪h, L h⟫_ℝ| ≤ ‖h‖ * ‖L h‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) h (L h)
    nlinarith [L.le_opNorm h, norm_nonneg h, norm_nonneg L]
  calc ‖(1 / 2 : ℝ) * ⟪h, L h⟫_ℝ‖ ≤ (1 / 2 : ℝ) * ‖L‖ * ‖h‖ * ‖h‖ := hbound
    _ ≤ C * ‖h‖ * ‖h‖ := by gcongr; dsimp [C]; linarith
    _ ≤ ε * ‖h‖ := by gcongr; exact (lt_div_iff₀' hC).mp hh |>.le

private lemma quadTikhonov_residual_eq_zero_of_isMinOn (K : X →L[ℝ] Y) (yδ : Y) (α : ℝ)
    {xMin : X}
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2) Set.univ xMin) :
    (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) xMin - K.adjoint yδ = 0 :=
  (InnerProductSpace.toDual ℝ X).injective <| by
    rw [map_zero]
    exact IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall (isMinOn_univ_iff.mp hxMin))
      (hasFDerivAt_quadTikhonov K yδ α xMin)

/-- Ellipsoid characterization of `relCritPoints` for quadratic Tikhonov
regularization `T u = (1 / 2) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2` with perturbation `φ`. -/
theorem mem_relCritPoints_quad_ellipsoid_iff (K : X →L[ℝ] Y) (yδ : Y) (α : ℝ)
    (φ : X → ℝ) {xφ x : X}
    (hxφ : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 + α * φ u)
      Set.univ xφ) :
    x ∈ relCritPoints (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
        (fun u ↦ α * φ u) ↔
      ⟪x - xφ, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) xφ - K.adjoint yδ⟫_ℝ +
        (1 / 2 : ℝ) *
          ⟪x - xφ, (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) (x - xφ)⟫_ℝ ≤
        α * φ xφ := by
  rw [mem_relCritPoints_iff, isRelCritPoint_iff]
  let T : X → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2
  rw [show (∀ u : X, T x ≤ T u + α * φ u) ↔ T x ≤ T xφ + α * φ xφ from
    ⟨fun h ↦ h xφ, fun h u ↦ h.trans (isMinOn_univ_iff.mp hxφ u)⟩]
  have hexp := tikhonovObj_quad_expansion K yδ α xφ (x - xφ); rw [add_sub_cancel] at hexp
  change T x ≤ T xφ + α * φ xφ ↔ _; dsimp [T] at hexp ⊢; exact ⟨fun h ↦ by linarith, fun h ↦ by
    linarith⟩

/-- Ellipsoid characterization of `relCritPoints` for quadratic Tikhonov regularization with a
constant bound `φ ≡ ε`. -/
theorem mem_relCritPoints_quad_const_iff (K : X →L[ℝ] Y) (yδ : Y) (α ε : ℝ) {xMin x : X}
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2) Set.univ xMin) :
    x ∈ relCritPoints (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
        (fun _ ↦ α * ε) ↔
      (1 / 2 : ℝ) * ⟪x - xMin,
        (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ X) (x - xMin)⟫_ℝ ≤ α * ε := by
  have hxMin_phi : IsMinOn (fun u ↦
      (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 + α * ε) Set.univ xMin :=
    isMinOn_univ_iff.mpr fun u ↦ by linarith [isMinOn_univ_iff.mp hxMin u]
  have hell := mem_relCritPoints_quad_ellipsoid_iff K yδ α (fun _ ↦ ε) hxMin_phi (x := x)
  rwa [quadTikhonov_residual_eq_zero_of_isMinOn K yδ α hxMin, inner_zero_right, zero_add] at hell

/-- For `0 < α` and `ε = 0`, the `0`-relative critical point set of quadratic Tikhonov
regularization collapses to `{xMin}`. -/
theorem relCritPoints_quad_zero (K : X →L[ℝ] Y) (yδ : Y) {α : ℝ} (hα : 0 < α) {xMin : X}
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2) Set.univ xMin) :
    relCritPoints (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2) 0 = {xMin} := by
  ext x; have hzero : (0 : X → ℝ) = fun _ ↦ α * (0 : ℝ) := by ext _; simp
  rw [hzero, mem_relCritPoints_quad_const_iff K yδ α 0 hxMin, mul_zero, mem_singleton_iff]
  exact ⟨eq_of_quadTikhonovOp_inner_nonpos K hα, fun h ↦ by subst h; simp⟩

end QuadTikhonov

/-! ### Section 4.1: Positive and negative parts on `ℓ²(ℕ)` -/

section LpParts

private lemma abs_max_zero_le_abs (t : ℝ) : |max (0 : ℝ) t| ≤ |t| := by
  rw [abs_of_nonneg (le_max_left 0 t)]; exact max_le (abs_nonneg t) (le_abs_self t)

/-- Pointwise positive part `i ↦ max 0 (x i)` on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def posPartLp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun i ↦ max 0 (x i), (lp.memℓp x).mono' fun i ↦ by
    simpa only [Real.norm_eq_abs] using abs_max_zero_le_abs (x i)⟩

/-- Definitional unfolding of `Papers.arxiv_2207_14480.posPartLp`. -/
theorem posPartLp_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : ⇑(posPartLp x) = fun i ↦ max 0 (x i) := by
  unfold posPartLp; rfl
@[simp, grind =] theorem posPartLp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    posPartLp x i = max 0 (x i) := by
  unfold posPartLp; rfl

/-- Pointwise negative part `i ↦ max 0 (-x i)` on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def negPartLp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun i ↦ max 0 (-x i), (lp.memℓp x).mono' fun i ↦ by
    simpa only [Real.norm_eq_abs, abs_neg] using abs_max_zero_le_abs (-x i)⟩

/-- Definitional unfolding of `Papers.arxiv_2207_14480.negPartLp`. -/
theorem negPartLp_def (x : lp (fun _ : ℕ ↦ ℝ) 2) : ⇑(negPartLp x) = fun i ↦ max 0 (-x i) := by
  unfold negPartLp; rfl
@[simp, grind =] theorem negPartLp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    negPartLp x i = max 0 (-x i) := by
  unfold negPartLp; rfl

private lemma summable_sq_lp (x : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun i ↦ x i ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private lemma norm_sq_lp_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) : ‖x‖ ^ 2 = ∑' i : ℕ, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun i ↦ by change x i * x i = x i ^ 2; ring

private lemma inner_lp_eq_tsum (x y : lp (fun _ : ℕ ↦ ℝ) 2) : ⟪x, y⟫_ℝ = ∑' i : ℕ, x i * y i := by
  rw [lp.inner_eq_tsum]; exact tsum_congr fun i ↦ by change y i * x i = x i * y i; ring

private lemma norm_sq_lp_le_of_coord {f g : lp (fun _ : ℕ ↦ ℝ) 2} (h : ∀ i : ℕ, |f i| ≤ |g i|) :
    ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) (summable_sq_lp f) (summable_sq_lp g)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private lemma norm_lp_le_of_coord {f g : lp (fun _ : ℕ ↦ ℝ) 2} (h : ∀ i : ℕ, |f i| ≤ |g i|) :
    ‖f‖ ≤ ‖g‖ := by
  rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_sq (norm_nonneg g)]
  exact Real.sqrt_le_sqrt (norm_sq_lp_le_of_coord h)

private lemma quadTikhonov_collapse_of_phi_zero
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (yδ : Y) {α : ℝ} (hα : 0 < α)
    {φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ} (hφ_nn : ∀ u, 0 ≤ φ u)
    {xMin : lp (fun _ : ℕ ↦ ℝ) 2} (hφ_zero : φ xMin = 0)
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
      Set.univ xMin) :
    IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 + α * φ u)
        Set.univ xMin ∧
      relCritPoints (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
        (fun u ↦ α * φ u) = {xMin} := by
  have hxMin_phi : IsMinOn (fun u ↦
      (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 + α * φ u) Set.univ xMin :=
    isMinOn_univ_iff.mpr fun u ↦ by
      have := isMinOn_univ_iff.mp hxMin u; have := mul_nonneg hα.le (hφ_nn u)
      rw [hφ_zero, mul_zero, add_zero]; linarith
  refine ⟨hxMin_phi, ?_⟩; have hres := quadTikhonov_residual_eq_zero_of_isMinOn K yδ α hxMin
  ext x; rw [mem_relCritPoints_quad_ellipsoid_iff K yδ α φ hxMin_phi, hφ_zero, mul_zero, hres,
    inner_zero_right, zero_add, mem_singleton_iff]
  exact ⟨eq_of_quadTikhonovOp_inner_nonpos K hα, fun h ↦ by subst h; simp⟩

/-- When `φ x = (β / 2) * ‖posPartLp x‖ ^ 2` (`0 < β`) and the Tikhonov minimizer `xMin` is
nonpositive coordinatewise, `xMin` remains a minimizer of `T + α * φ` and
`relCritPoints T (fun u ↦ α * φ u) = {xMin}`. -/
theorem relCritPoints_posPartLp_eq_singleton
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (yδ : Y) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
      Set.univ xMin) (hxMin_le : ∀ i : ℕ, xMin i ≤ 0) :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (β / 2) * ‖posPartLp u‖ ^ 2
    IsMinOn (fun u ↦ T u + α * φ u) Set.univ xMin ∧
      relCritPoints T (fun u ↦ α * φ u) = {xMin} := by
  have hpos_zero : posPartLp xMin = 0 := by ext i; simp [hxMin_le i]
  exact quadTikhonov_collapse_of_phi_zero K yδ hα (fun u ↦ by positivity)
    (by rw [hpos_zero, norm_zero]; ring) hxMin

/-- When `φ x = (β / 2) * ‖negPartLp x‖ ^ 2` (`0 < β`) and the Tikhonov minimizer `xMin` is
nonnegative coordinatewise, `xMin` remains a minimizer of `T + α * φ` and
`relCritPoints T (fun u ↦ α * φ u) = {xMin}`. -/
theorem relCritPoints_negPartLp_eq_singleton_of_nonneg
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (yδ : Y) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
      Set.univ xMin) (hxMin_ge : ∀ i : ℕ, 0 ≤ xMin i) :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (β / 2) * ‖negPartLp u‖ ^ 2
    IsMinOn (fun u ↦ T u + α * φ u) Set.univ xMin ∧
      relCritPoints T (fun u ↦ α * φ u) = {xMin} := by
  have hneg_zero : negPartLp xMin = 0 := by ext i; simp [hxMin_ge i]
  exact quadTikhonov_collapse_of_phi_zero K yδ hα (fun u ↦ by positivity)
    (by rw [hneg_zero, norm_zero]; ring) hxMin

private lemma strictConvexOn_quadTikhonov
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (yδ : Y) {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ
      (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2) := by
  have hconvK : ConvexOn ℝ Set.univ
      (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2) :=
    ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      have htri : ‖K (a • u + b • v) - yδ‖ ≤ a * ‖K u - yδ‖ + b * ‖K v - yδ‖ := by
        rw [show K (a • u + b • v) - yδ = a • (K u - yδ) + b • (K v - yδ) by
          rw [K.map_add, K.map_smul, K.map_smul]
          calc a • K u + b • K v - yδ = a • K u + b • K v - (a + b) • yδ := by rw [hab, one_smul]
            _ = a • (K u - yδ) + b • (K v - yδ) := by rw [add_smul, smul_sub, smul_sub]; abel]
        exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only; simp only [smul_eq_mul]; nlinarith [mul_nonneg (mul_nonneg ha hb)
        (sq_nonneg (‖K u - yδ‖ - ‖K v - yδ‖))]⟩
  have hstrictX : StrictConvexOn ℝ Set.univ
      (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (α / 2) * ‖u‖ ^ 2) :=
    ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ by
      have hcomb : ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, mul_pow, mul_pow,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        obtain rfl := eq_sub_of_add_eq hab; ring_nf
      dsimp only; simp only [smul_eq_mul]; rw [hcomb]
      nlinarith [mul_pos (half_pos hα) (mul_pos (mul_pos ha hb)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))))]⟩
  exact hconvK.add_strictConvexOn hstrictX

private lemma convexOn_negPartLp_norm_sq {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (β / 2) * ‖negPartLp u‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord (i : ℕ) : (negPartLp (a • x + b • y) i) ^ 2 ≤
      a * (negPartLp x i) ^ 2 + b * (negPartLp y i) ^ 2 := by
    simp only [negPartLp_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hmax : max (0 : ℝ) (-(a * x i + b * y i)) ≤ a * max 0 (-x i) + b * max 0 (-y i) := by
      rw [show -(a * x i + b * y i) = a * (-x i) + b * (-y i) by ring]
      exact max_le (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (-x i))
        ha) (mul_le_mul_of_nonneg_left (le_max_right 0 (-y i)) hb))
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max (0 : ℝ) (-x i) - max 0 (-y i)))]
  have hsum : ‖negPartLp (a • x + b • y)‖ ^ 2 ≤ a * ‖negPartLp x‖ ^ 2 + b * ‖negPartLp y‖ ^ 2 := by
    rw [norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum, ← tsum_mul_left,
      ← tsum_mul_left, ← ((summable_sq_lp (negPartLp x)).mul_left a).tsum_add
        ((summable_sq_lp (negPartLp y)).mul_left b)]
    exact Summable.tsum_le_tsum hcoord (summable_sq_lp _)
      (((summable_sq_lp (negPartLp x)).mul_left a).add ((summable_sq_lp (negPartLp y)).mul_left b))
  dsimp only; simp only [smul_eq_mul]; nlinarith

private lemma continuous_negPartLp :
    Continuous (negPartLp : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢; refine lt_of_le_of_lt (norm_lp_le_of_coord fun i ↦ ?_) hy
  simp only [lp.coeFn_sub, Pi.sub_apply, negPartLp_apply]
  by_cases hy0 : 0 ≤ -y i <;> by_cases hx0 : 0 ≤ -x i
  · rw [max_eq_right hy0, max_eq_right hx0, show -y i - -x i = -(y i - x i) by ring, abs_neg]
  · rw [max_eq_right hy0, max_eq_left (le_of_not_ge hx0), sub_zero, abs_of_nonneg hy0]
    linarith [neg_abs_le (y i - x i)]
  · rw [max_eq_left (le_of_not_ge hy0), max_eq_right hx0, zero_sub, abs_neg, abs_of_nonneg hx0]
    linarith [le_abs_self (y i - x i)]
  · rw [max_eq_left (le_of_not_ge hy0), max_eq_left (le_of_not_ge hx0)]; simp

private lemma hasFDerivAt_negPartLp_zero_of_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : ∀ i : ℕ, 0 ≤ x i) :
    HasFDerivAt (fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (β / 2) * ‖negPartLp u‖ ^ 2)
      (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) x := by
  have hneg_zero : negPartLp x = 0 := by ext i; simp [hx i]
  rw [hasFDerivAt_iff_isLittleO]
  simp_rw [show ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, (β / 2) * ‖negPartLp y‖ ^ 2 -
    (β / 2) * ‖negPartLp x‖ ^ 2 - (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (y - x) =
    (β / 2) * ‖negPartLp y‖ ^ 2 from fun y ↦ by rw [hneg_zero, norm_zero]; simp]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let C : ℝ := β / 2 + 1; have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hC)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hnorm_le : ‖negPartLp y‖ ^ 2 ≤ ‖y - x‖ ^ 2 := norm_sq_lp_le_of_coord fun i ↦ by
    simp only [negPartLp_apply, lp.coeFn_sub, Pi.sub_apply]
    rw [abs_of_nonneg (le_max_left 0 (-y i))]
    exact max_le (abs_nonneg _) (by linarith [hx i, neg_abs_le (y i - x i)])
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (y - x), (show β / 2 ≤ C by dsimp [C]; linarith),
    (lt_div_iff₀' hC).mp hy |>.le]

/-- When `φ x = (β / 2) * ‖negPartLp x‖ ^ 2` (`0 < β`) and the Tikhonov minimizer `xMin` has at
least one negative entry, `u ↦ T u + α * φ u` attains a unique global minimizer `xφ` with
`0 < φ xφ`, and `relCritPoints T (fun u ↦ α * φ u)` contains a positive-radius ball around `xφ`
(so it is not a singleton). -/
theorem exists_pos_ball_subset_relCritPoints_negPartLp_of_neg
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (yδ : Y) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {xMin : lp (fun _ : ℕ ↦ ℝ) 2}
    (hxMin : IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2)
      Set.univ xMin) (hxMin_neg : ∃ i : ℕ, xMin i < 0) :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * ‖K u - yδ‖ ^ 2 + (α / 2) * ‖u‖ ^ 2
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ (β / 2) * ‖negPartLp u‖ ^ 2
    ∃ xφ : lp (fun _ : ℕ ↦ ℝ) 2,
      IsMinOn (fun u ↦ T u + α * φ u) Set.univ xφ ∧
      (∀ y : lp (fun _ : ℕ ↦ ℝ) 2, IsMinOn (fun u ↦ T u + α * φ u) Set.univ y → y = xφ) ∧
      0 < φ xφ ∧
      (∃ δ > (0 : ℝ), Metric.ball xφ δ ⊆ relCritPoints T (fun u ↦ α * φ u)) ∧
      ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, relCritPoints T (fun u ↦ α * φ u) ≠ {z} := by
  intro T φ; have hstrict_T := strictConvexOn_quadTikhonov K yδ hα
  have hstrict_F := hstrict_T.add_convexOn ((convexOn_negPartLp_norm_sq hβ.le).smul hα.le)
  have hcont_F : Continuous (fun u ↦ T u + α * φ u) := (by dsimp [T]; fun_prop : Continuous T).add
    (continuous_const.mul (continuous_const.mul ((continuous_norm.comp
      continuous_negPartLp).pow 2)))
  have hcoerc_F : TauCeti.IsNormCoerciveOn (fun u ↦ ((T u + α * φ u : ℝ) : EReal)) Set.univ :=
    TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := α / 2) (β := 0) (p := 2) (half_pos hα)
      (by norm_num) fun u _ ↦ EReal.coe_le_coe_iff.mpr <| by
        rw [Real.rpow_two, sub_zero]; dsimp [T, φ]; nlinarith [sq_nonneg ‖K u - yδ‖,
          mul_nonneg hα.le (mul_nonneg (half_pos hβ).le (sq_nonneg ‖negPartLp u‖))]
  obtain ⟨xφ, ⟨_, hxφ_min⟩, hxφ_uniq⟩ := TauCeti.existsUnique_isMinOn_of_strictConvexOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨0, mem_univ _⟩ isClosed_univ
    hstrict_F (hcont_F.lowerSemicontinuous.lowerSemicontinuousOn univ) (Or.inr hcoerc_F)
  let L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    K.adjoint.comp K + α • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  have hxφ_pos : 0 < φ xφ := by
    by_contra! hle
    have hφ_zero : φ xφ = 0 := le_antisymm hle (by dsimp [φ]; positivity)
    have hneg0 : negPartLp xφ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <|
      (mul_eq_zero.mp hφ_zero).resolve_left (half_pos hβ).ne')
    have hxφ_nonneg : ∀ i : ℕ, 0 ≤ xφ i := fun i ↦ by
      have hi : max (0 : ℝ) (-xφ i) = 0 := by
        simpa only [negPartLp_apply, lp.coeFn_zero, Pi.zero_apply] using
          congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z i) hneg0
      linarith [le_max_right (0 : ℝ) (-xφ i)]
    have hd_φ : HasFDerivAt (fun u ↦ α * φ u) (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) xφ := by
      simpa only [smul_zero] using
        (hasFDerivAt_negPartLp_zero_of_nonneg hβ.le hxφ_nonneg).const_mul α
    have hr0 : L xφ - K.adjoint yδ = 0 := (InnerProductSpace.toDual ℝ _).injective <| by
      simpa only [add_zero, map_zero] using IsLocalMin.hasFDerivAt_eq_zero
        (Eventually.of_forall (isMinOn_univ_iff.mp hxφ_min))
        ((hasFDerivAt_quadTikhonov K yδ α xφ).add hd_φ)
    have hxφ_T : IsMinOn T Set.univ xφ := isMinOn_univ_iff.mpr fun u ↦ by
      have hexp := tikhonovObj_quad_expansion K yδ α xφ (u - xφ); rw [add_sub_cancel] at hexp
      change T u = T xφ + ⟪u - xφ, L xφ - K.adjoint yδ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u - xφ, L (u - xφ)⟫_ℝ at hexp
      have hpd := mul_norm_sq_le_inner_quadTikhonovOp K α (u - xφ)
      rw [hr0, inner_zero_right, add_zero] at hexp; nlinarith [sq_nonneg ‖u - xφ‖]
    have hxφ_eq := hstrict_T.eq_of_isMinOn hxφ_T hxMin (mem_univ _) (mem_univ _)
    obtain ⟨i, hi⟩ := hxMin_neg; linarith [hxφ_eq ▸ hxφ_nonneg i]
  let g : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
    fun x ↦ ⟪x - xφ, L xφ - K.adjoint yδ⟫_ℝ + (1 / 2 : ℝ) * ⟪x - xφ, L (x - xφ)⟫_ℝ
  have hopen : IsOpen {x | g x < α * φ xφ} :=
    (by dsimp [g]; fun_prop : Continuous g).isOpen_preimage _ isOpen_Iio
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen xφ (by
    dsimp only [mem_ofPred_eq, g]; simp only [sub_self, inner_zero_left, map_zero, add_zero,
      mul_zero]; positivity)
  have hsub_crit : Metric.ball xφ δ ⊆ relCritPoints T (fun u ↦ α * φ u) := fun x hx ↦ by
    rw [mem_relCritPoints_quad_ellipsoid_iff K yδ α φ hxφ_min]; exact (hball hx).le
  have hnot_sing (z : lp (fun _ : ℕ ↦ ℝ) 2) : relCritPoints T (fun u ↦ α * φ u) ≠ {z} := by
    intro heq; let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by rw [lp.norm_single two_pos, norm_one]
    have hxφ_in := hsub_crit (Metric.mem_ball_self hδ_pos)
    have hx1_in := hsub_crit (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), he0_norm, mul_one]; exact half_lt_self hδ_pos :
      xφ + (δ / 2) • e0 ∈ Metric.ball xφ δ)
    rw [heq, mem_singleton_iff] at hxφ_in hx1_in
    have hnorm0 : ‖(δ / 2) • e0‖ = 0 := by
      rw [show (δ / 2) • e0 = (xφ + (δ / 2) • e0) - xφ by abel, hx1_in, hxφ_in, sub_self,
        norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he0_norm, mul_one] at hnorm0; linarith
  exact ⟨xφ, hxφ_min, fun y hy ↦ hxφ_uniq y ⟨mem_univ y, hy⟩, hxφ_pos, ⟨δ, hδ_pos, hsub_crit⟩,
    hnot_sing⟩

end LpParts

/-! ### Section 4.2: Double-well potential and convex relaxation -/

section DoubleWell1D

/-- Upper bound `doubleWellAtom q w t ≤ t ^ 2 / 2` for `0 ≤ w`. -/
theorem doubleWellAtom_le_half_sq {q w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    doubleWellAtom q w t ≤ t ^ 2 / 2 := by
  by_cases ht : t ≤ q * w
  · rw [doubleWellAtom_of_le ht]
  · rw [doubleWellAtom_of_gt (lt_of_not_ge ht)]
    linarith [mul_nonneg hw (sub_nonneg.mpr (lt_of_not_ge ht).le)]

/-- Derivative bound `|doubleWellDeriv q w t| ≤ |t|` for `1 / 2 ≤ q` and `0 < w`. -/
theorem abs_doubleWellDeriv_le {q w : ℝ} (hq : 1 / 2 ≤ q) (hw : 0 < w) (t : ℝ) :
    |doubleWellDeriv q w t| ≤ |t| := by
  by_cases ht : t ≤ q * w
  · rw [doubleWellDeriv_of_le ht]
  · have hgt : q * w < t := lt_of_not_ge ht; rw [doubleWellDeriv_of_gt hgt]
    rw [abs_of_pos (lt_of_le_of_lt (mul_nonneg (by linarith) hw.le) hgt), abs_le]
    constructor <;> nlinarith

/-- Pointwise relative subgradient inequality for `doubleWellAtom` and `doubleWellDeriv`. -/
theorem doubleWellAtom_relSubdiff {q w : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) (hw : 0 ≤ w)
    (t u : ℝ) :
    doubleWellAtom q w t + doubleWellDeriv q w t * (u - t) ≤ doubleWellAtom q w u + w ^ 2 := by
  by_cases ht : t ≤ q * w <;> by_cases hu : u ≤ q * w
  · rw [doubleWellAtom_of_le ht, doubleWellDeriv_of_le ht, doubleWellAtom_of_le hu]
    nlinarith [sq_nonneg (u - t)]
  · rw [doubleWellAtom_of_le ht, doubleWellDeriv_of_le ht, doubleWellAtom_of_gt (lt_of_not_ge hu)]
    nlinarith [sq_nonneg (u - t - w)]
  · rw [doubleWellAtom_of_gt (lt_of_not_ge ht), doubleWellDeriv_of_gt (lt_of_not_ge ht),
      doubleWellAtom_of_le hu]
    nlinarith [sq_nonneg (u - t + w)]
  · rw [doubleWellAtom_of_gt (lt_of_not_ge ht), doubleWellDeriv_of_gt (lt_of_not_ge ht),
      doubleWellAtom_of_gt (lt_of_not_ge hu)]
    nlinarith [sq_nonneg (u - t)]

end DoubleWell1D

section DoubleWellLp

/-- Summability of `i ↦ doubleWellAtom q (w i) (x i)` for `x ∈ ℓ²(ℕ)`. -/
theorem summable_doubleWellAtom {q : ℝ} (hq : 1 / 2 ≤ q) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun i : ℕ ↦ doubleWellAtom q (w i) (x i) :=
  ((summable_sq_lp x).div_const 2).of_nonneg_of_le
    (fun _ ↦ doubleWellAtom_nonneg hq) (fun i ↦ doubleWellAtom_le_half_sq (hw i).le (x i))

/-- Square-summability (`Memℓp ... 2`) of `i ↦ doubleWellDeriv q (w i) (x i)` for `x ∈ ℓ²(ℕ)`. -/
theorem memℓp_doubleWellDeriv {q : ℝ} (hq : 1 / 2 ≤ q) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun i : ℕ ↦ doubleWellDeriv q (w i) (x i)) 2 :=
  (lp.memℓp x).mono' fun i ↦ by
    simpa only [Real.norm_eq_abs] using abs_doubleWellDeriv_le hq (hw i) (x i)

/-- Perturbed double-well regularizer `R(x) = ∑' i, doubleWellAtom q (w i) (x i)` on `ℓ²(ℕ)`. -/
noncomputable def doubleWellReg (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ∑' i : ℕ, doubleWellAtom q (w i) (x i)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellReg`. -/
theorem doubleWellReg_def (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    doubleWellReg q w x = ∑' i : ℕ, doubleWellAtom q (w i) (x i) := by
  rw [doubleWellReg]

/-- Coordinatewise generalized gradient `(doubleWellDeriv q (w i) (x i))_{i ∈ ℕ}` on `ℓ²(ℕ)`. -/
noncomputable def doubleWellGrad (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  @dite _ (1 / 2 ≤ q ∧ ∀ i : ℕ, 0 < w i) (Classical.propDecidable _)
    (fun h ↦ ⟨fun i ↦ doubleWellDeriv q (w i) (x i), memℓp_doubleWellDeriv h.1 h.2 x⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellGrad`. -/
theorem doubleWellGrad_def (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    doubleWellGrad q w x = @dite _ (1 / 2 ≤ q ∧ ∀ i : ℕ, 0 < w i) (Classical.propDecidable _)
      (fun h ↦ ⟨fun i ↦ doubleWellDeriv q (w i) (x i), memℓp_doubleWellDeriv h.1 h.2 x⟩)
      (fun _ ↦ 0) := by
  unfold doubleWellGrad; rfl
@[simp, grind =] theorem doubleWellGrad_apply {q : ℝ} (hq : 1 / 2 ≤ q) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 < w i) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    doubleWellGrad q w x i = doubleWellDeriv q (w i) (x i) := by
  rw [doubleWellGrad_def, dite_eq_left ⟨hq, hw⟩]

/-- Repaired Remark (lines 762–764): under `Memℓp w 2`, `doubleWellGrad q w x` lies in
`relSubdiff (doubleWellReg q w) φ x` for the constant `φ ≡ ∑' i, w i ^ 2`. -/
theorem exists_bound_doubleWellGrad_mem_relSubdiff {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (hw_mem : Memℓp w 2) :
    ∃ φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ, (∀ u, 0 ≤ φ u) ∧
      ∀ x, InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (doubleWellGrad q w x) ∈
        relSubdiff (doubleWellReg q w) φ x := by
  have hw_sq : Summable fun i : ℕ ↦ w i ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
      hw_mem.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine ⟨fun _ ↦ ∑' i : ℕ, w i ^ 2, fun _ ↦ tsum_nonneg fun i ↦ sq_nonneg (w i), fun x ↦ ?_⟩
  rw [mem_relSubdiff_iff]; intro u
  rw [InnerProductSpace.toDual_apply_apply, inner_lp_eq_tsum, doubleWellReg_def, doubleWellReg_def]
  have hsum_in : Summable fun i : ℕ ↦ doubleWellGrad q w x i * (u - x) i := by
    have h0 : Summable fun i : ℕ ↦ (u - x) i * doubleWellGrad q w x i :=
      lp.summable_inner (doubleWellGrad q w x) (u - x)
    simpa only [mul_comm] using h0
  have hsum_x := summable_doubleWellAtom hq hw x; have hsum_u := summable_doubleWellAtom hq hw u
  rw [← hsum_x.tsum_add hsum_in, ← hsum_u.tsum_add hw_sq]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) (hsum_x.add hsum_in) (hsum_u.add hw_sq)
  rw [doubleWellGrad_apply hq hw x i, lp.coeFn_sub, Pi.sub_apply]
  exact doubleWellAtom_relSubdiff hq hq1 (hw i).le (x i) (u i)

/-- A bounded real diagonal multiplier on `ℓ²(ℕ)` is self-adjoint. -/
theorem adjoint_diagMulLpCLM (k : ℕ → ℝ) (hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C) :
    (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk).adjoint =
      diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [inner_lp_eq_tsum, inner_lp_eq_tsum]; refine tsum_congr fun i ↦ ?_
  rw [diagMulLpCLM_apply, diagMulLpCLM_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma diagMulLpCLM_crit_coord (k : ℕ → ℝ) (hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C)
    (α : ℝ) (y x g : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    ((diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk).adjoint
        (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk x - y) + α • g) i =
      k i * (k i * x i - y i) + α * g i := by
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    adjoint_diagMulLpCLM k hk, diagMulLpCLM_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
    diagMulLpCLM_apply, smul_eq_mul]

/-- Repaired componentwise characterization (Equation (4.2), `main.tex:756-779`) of critical
points of the nonconvex double-well Tikhonov equation `K† (K x - y) + α • ∇R(x) = 0`. -/
theorem doubleWell_critPoint_iff {α q : ℝ} (hα : 0 < α) (hq : 1 / 2 ≤ q) (hq1 : q < 1)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (k : ℕ → ℝ) (hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C)
    (y x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk).adjoint
        (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk x - y) + α • doubleWellGrad q w x = 0 ↔
      ∀ i : ℕ, (k i = 0 → x i = 0 ∨ x i = w i) ∧ (k i ≠ 0 →
        (x i = k i * y i / (k i ^ 2 + α) ∧ k i * y i / (k i ^ 2 + α) ≤ q * w i) ∨
          (x i = (α * w i + k i * y i) / (k i ^ 2 + α) ∧
            q * w i < (α * w i + k i * y i) / (k i ^ 2 + α))) := by
  have hcoord (i : ℕ) :
      ((diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk).adjoint
          (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk x - y) + α • doubleWellGrad q w x) i = 0 ↔
        (k i = 0 → x i = 0 ∨ x i = w i) ∧ (k i ≠ 0 →
          (x i = k i * y i / (k i ^ 2 + α) ∧ k i * y i / (k i ^ 2 + α) ≤ q * w i) ∨
            (x i = (α * w i + k i * y i) / (k i ^ 2 + α) ∧
              q * w i < (α * w i + k i * y i) / (k i ^ 2 + α))) := by
    rw [diagMulLpCLM_crit_coord k hk α y x (doubleWellGrad q w x) i,
      doubleWellGrad_apply hq hw x i]
    have hden : 0 < k i ^ 2 + α := by positivity
    constructor
    · intro heq; refine ⟨fun hki ↦ ?_, fun _ ↦ ?_⟩
      · rw [hki, zero_mul, zero_add] at heq
        have hd0 := (mul_eq_zero.mp heq).resolve_left hα.ne'
        by_cases hx : x i ≤ q * w i
        · rw [doubleWellDeriv_of_le hx] at hd0; exact Or.inl hd0
        · rw [doubleWellDeriv_of_gt (lt_of_not_ge hx)] at hd0; exact Or.inr (sub_eq_zero.mp hd0)
      · by_cases hx : x i ≤ q * w i
        · rw [doubleWellDeriv_of_le hx] at heq
          have hsol : x i = k i * y i / (k i ^ 2 + α) := by rw [eq_div_iff hden.ne']; linarith
          exact Or.inl ⟨hsol, hsol ▸ hx⟩
        · have hx_gt : q * w i < x i := lt_of_not_ge hx; rw [doubleWellDeriv_of_gt hx_gt] at heq
          have hsol : x i = (α * w i + k i * y i) / (k i ^ 2 + α) := by
            rw [eq_div_iff hden.ne']; linarith
          exact Or.inr ⟨hsol, hsol ▸ hx_gt⟩
    · intro ⟨h0, hnz⟩; by_cases hki : k i = 0
      · rw [hki, zero_mul, zero_add]; rcases h0 hki with hx0 | hxw
        · rw [hx0, doubleWellDeriv_of_le (mul_pos (by linarith) (hw i)).le, mul_zero]
        · rw [hxw, doubleWellDeriv_of_gt (mul_lt_of_lt_one_left (hw i) hq1), sub_self, mul_zero]
      · rcases hnz hki with ⟨hx_eq, hx_le⟩ | ⟨hx_eq, hx_gt⟩ <;>
          [rw [doubleWellDeriv_of_le (hx_eq ▸ hx_le), hx_eq];
           rw [doubleWellDeriv_of_gt (hx_eq ▸ hx_gt), hx_eq]] <;> (field_simp [hden.ne']; ring)
  exact ⟨fun h i ↦ (hcoord i).mp (by rw [h, lp.coeFn_zero, Pi.zero_apply]),
    fun h ↦ by ext i; rw [lp.coeFn_zero, Pi.zero_apply]; exact (hcoord i).mpr (h i)⟩

end DoubleWellLp

section DoubleWellConvexEnvelope

/-- Derivative of the repaired convex envelope `doubleWellConvexEnvelope q w` on `ℝ`. -/
noncomputable def doubleWellConvexEnvelopeDeriv (q w t : ℝ) : ℝ :=
  if t ≤ (q - 1 / 2) * w then t else if (q + 1 / 2) * w ≤ t then t - w else (q - 1 / 2) * w

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellConvexEnvelopeDeriv`. -/
theorem doubleWellConvexEnvelopeDeriv_def (q w t : ℝ) :
    doubleWellConvexEnvelopeDeriv q w t = if t ≤ (q - 1 / 2) * w then t
      else if (q + 1 / 2) * w ≤ t then t - w else (q - 1 / 2) * w := by
  rw [doubleWellConvexEnvelopeDeriv]

private lemma doubleWellConvexEnvelopeDeriv_of_le {q w t : ℝ} (h : t ≤ (q - 1 / 2) * w) :
    doubleWellConvexEnvelopeDeriv q w t = t := by
  rw [doubleWellConvexEnvelopeDeriv_def]; exact ite_eq_left h

private lemma doubleWellConvexEnvelopeDeriv_of_ge {q w t : ℝ} (hw : 0 < w)
    (h : (q + 1 / 2) * w ≤ t) : doubleWellConvexEnvelopeDeriv q w t = t - w := by
  rw [doubleWellConvexEnvelopeDeriv_def,
    ite_eq_right (not_le_of_gt (lt_of_lt_of_le (by nlinarith) h)), ite_eq_left h]

private lemma doubleWellConvexEnvelopeDeriv_mid {q w t : ℝ} (h1 : (q - 1 / 2) * w < t)
    (h2 : t < (q + 1 / 2) * w) : doubleWellConvexEnvelopeDeriv q w t = (q - 1 / 2) * w := by
  rw [doubleWellConvexEnvelopeDeriv_def, ite_eq_right (not_le_of_gt h1),
    ite_eq_right (not_le_of_gt h2)]

private lemma hasDerivAt_of_sq_rem {f : ℝ → ℝ} {d t : ℝ}
    (hrem : ∀ᶠ s in 𝓝 t, |f s - f t - d * (s - t)| ≤ (s - t) ^ 2 / 2) : HasDerivAt f d t := by
  rw [hasDerivAt_iff_isLittleO]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [hrem, Metric.ball_mem_nhds t (by positivity : 0 < 2 * ε)] with s hs_rem hs_ball
  rw [Metric.mem_ball, Real.dist_eq] at hs_ball
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (s - t) d]
  exact hs_rem.trans (by
    rw [show (s - t) ^ 2 / 2 = |s - t| / 2 * |s - t| by rw [← sq_abs (s - t)]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private lemma hasDerivAt_half_sq_sub (c d t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - c) ^ 2 / 2 + d) (t - c) t :=
  hasDerivAt_of_sq_rem <| Eventually.of_forall fun s ↦ by
    rw [show ((s - c) ^ 2 / 2 + d) - ((t - c) ^ 2 / 2 + d) - (t - c) * (s - t) =
      (s - t) ^ 2 / 2 by ring, abs_of_nonneg (by positivity)]

/-- Every point `t : ℝ` is a point of differentiability of `doubleWellConvexEnvelope q w` with
derivative `doubleWellConvexEnvelopeDeriv q w t` when `0 < w`. -/
theorem hasDerivAt_doubleWellConvexEnvelope {q w : ℝ} (hw : 0 < w) (t : ℝ) :
    HasDerivAt (doubleWellConvexEnvelope q w) (doubleWellConvexEnvelopeDeriv q w t) t := by
  set a : ℝ := (q - 1 / 2) * w; set b : ℝ := (q + 1 / 2) * w
  have hab : a < b := by dsimp [a, b]; linarith
  rcases lt_trichotomy t a with ht_lt | rfl | ht_gt
  · rw [doubleWellConvexEnvelopeDeriv_of_le ht_lt.le]
    have hq := hasDerivAt_half_sq_sub 0 0 t; simp only [sub_zero, add_zero] at hq
    exact hq.congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Iio.mem_nhds ht_lt] with s hs
      exact doubleWellConvexEnvelope_of_le hs.le
  · rw [doubleWellConvexEnvelopeDeriv_of_le le_rfl]; refine hasDerivAt_of_sq_rem ?_
    filter_upwards [isOpen_Iio.mem_nhds hab] with s hs_b; rw [doubleWellConvexEnvelope_of_le le_rfl]
    rcases le_or_gt s a with hs_le | hs_gt
    · rw [doubleWellConvexEnvelope_of_le hs_le,
        show s ^ 2 / 2 - a ^ 2 / 2 - a * (s - a) = (s - a) ^ 2 / 2 by ring,
        abs_of_nonneg (by positivity)]
    · rw [doubleWellConvexEnvelope_mid hs_gt hs_b, show s * (q - 1 / 2) * w -
        (q - 1 / 2) ^ 2 * w ^ 2 / 2 - a ^ 2 / 2 - a * (s - a) = 0 by dsimp [a]; ring, abs_zero]
      positivity
  · rcases lt_trichotomy t b with ht_mid | rfl | ht_b
    · rw [doubleWellConvexEnvelopeDeriv_mid ht_gt ht_mid]
      have h0 := ((hasDerivAt_id' t).mul_const a).sub_const ((q - 1 / 2) ^ 2 * w ^ 2 / 2)
      rw [show (fun s : ℝ ↦ s * a - (q - 1 / 2) ^ 2 * w ^ 2 / 2) = fun s : ℝ ↦
        s * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2 by ext s; dsimp [a]; ring, one_mul] at h0
      exact h0.congr_of_eventuallyEq <| by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht_gt, ht_mid⟩] with s ⟨hs1, hs2⟩
        exact doubleWellConvexEnvelope_mid hs1 hs2
    · rw [doubleWellConvexEnvelopeDeriv_of_ge hw le_rfl, show b - w = a by dsimp [a, b]; ring]
      refine hasDerivAt_of_sq_rem ?_; filter_upwards [isOpen_Ioi.mem_nhds hab] with s hs_a
      rw [doubleWellConvexEnvelope_of_ge hw le_rfl]; rcases le_or_gt b s with hs_ge | hs_lt
      · rw [doubleWellConvexEnvelope_of_ge hw hs_ge,
          show ((s - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2) -
            ((b - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2) - a * (s - b) = (s - b) ^ 2 / 2 by
            dsimp [a, b]; ring, abs_of_nonneg (by positivity)]
      · rw [doubleWellConvexEnvelope_mid hs_a hs_lt,
          show s * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2 -
            ((b - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2) - a * (s - b) = 0 by dsimp [a, b]; ring,
          abs_zero]; positivity
    · rw [doubleWellConvexEnvelopeDeriv_of_ge hw ht_b.le]
      exact (hasDerivAt_half_sq_sub w ((q - 1 / 2) * w ^ 2) t).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_Ioi.mem_nhds ht_b] with s hs
        exact doubleWellConvexEnvelope_of_ge hw hs.le

/-- Continuity of `doubleWellConvexEnvelope q w` when `0 < w`. -/
theorem continuous_doubleWellConvexEnvelope {q w : ℝ} (hw : 0 < w) :
    Continuous (doubleWellConvexEnvelope q w) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_doubleWellConvexEnvelope hw t).continuousAt

private lemma doubleWellConvexEnvelopeDeriv_mono_and_lip {q w : ℝ} (hw : 0 < w)
    {s t : ℝ} (hst : s ≤ t) :
    0 ≤ doubleWellConvexEnvelopeDeriv q w t - doubleWellConvexEnvelopeDeriv q w s ∧
      doubleWellConvexEnvelopeDeriv q w t - doubleWellConvexEnvelopeDeriv q w s ≤ t - s := by
  set a : ℝ := (q - 1 / 2) * w; set b : ℝ := (q + 1 / 2) * w
  have ha : a = (q - 1 / 2) * w := rfl; have hb : b = (q + 1 / 2) * w := rfl
  rcases le_or_gt s a with hs_a | hs_a <;> rcases le_or_gt t a with ht_a | ht_a
  · rw [doubleWellConvexEnvelopeDeriv_of_le hs_a, doubleWellConvexEnvelopeDeriv_of_le ht_a]
    exact ⟨sub_nonneg.mpr hst, le_rfl⟩
  · rcases lt_or_ge t b with ht_b | ht_b
    · rw [doubleWellConvexEnvelopeDeriv_of_le hs_a, doubleWellConvexEnvelopeDeriv_mid ht_a ht_b]
      exact ⟨by linarith [ha], by linarith [ha]⟩
    · rw [doubleWellConvexEnvelopeDeriv_of_le hs_a, doubleWellConvexEnvelopeDeriv_of_ge hw ht_b]
      exact ⟨by linarith [ha, hb], by linarith [ha, hb]⟩
  · exact False.elim (not_le_of_gt (hs_a.trans_le hst) ht_a)
  · rcases lt_or_ge s b with hs_b | hs_b <;> rcases lt_or_ge t b with ht_b | ht_b
    · rw [doubleWellConvexEnvelopeDeriv_mid hs_a hs_b, doubleWellConvexEnvelopeDeriv_mid ht_a ht_b]
      exact ⟨by linarith, by linarith⟩
    · rw [doubleWellConvexEnvelopeDeriv_mid hs_a hs_b, doubleWellConvexEnvelopeDeriv_of_ge hw ht_b]
      exact ⟨by linarith [ha, hb], by linarith [ha, hb]⟩
    · exact False.elim (not_lt_of_ge (hs_b.trans hst) ht_b)
    · rw [doubleWellConvexEnvelopeDeriv_of_ge hw hs_b, doubleWellConvexEnvelopeDeriv_of_ge hw ht_b]
      exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `doubleWellConvexEnvelopeDeriv q w` when `0 < w`. -/
theorem monotone_doubleWellConvexEnvelopeDeriv {q w : ℝ} (hw : 0 < w) :
    Monotone (doubleWellConvexEnvelopeDeriv q w) := fun _ _ hst ↦
  sub_nonneg.mp (doubleWellConvexEnvelopeDeriv_mono_and_lip hw hst).1

private lemma abs_doubleWellConvexEnvelopeDeriv_sub_le {q w : ℝ} (hw : 0 < w) (s t : ℝ) :
    |doubleWellConvexEnvelopeDeriv q w s - doubleWellConvexEnvelopeDeriv q w t| ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · obtain ⟨h0, h1⟩ := doubleWellConvexEnvelopeDeriv_mono_and_lip hw hst
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; exact h1
  · obtain ⟨h0, h1⟩ := doubleWellConvexEnvelopeDeriv_mono_and_lip hw hts
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hts)]; exact h1

/-- Global convexity of `doubleWellConvexEnvelope q w` on `ℝ` when `0 < w`. -/
theorem convexOn_doubleWellConvexEnvelope {q w : ℝ} (hw : 0 < w) :
    ConvexOn ℝ Set.univ (doubleWellConvexEnvelope q w) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_doubleWellConvexEnvelope hw t).differentiableAt) ?_
  rw [show deriv (doubleWellConvexEnvelope q w) = doubleWellConvexEnvelopeDeriv q w from
    funext fun t ↦ (hasDerivAt_doubleWellConvexEnvelope hw t).deriv]
  exact monotone_doubleWellConvexEnvelopeDeriv hw

/-- Minorant property: `doubleWellConvexEnvelope q w t ≤ doubleWellAtom q w t` for `0 < w`. -/
theorem doubleWellConvexEnvelope_le_doubleWellAtom {q w : ℝ} (hw : 0 < w) (t : ℝ) :
    doubleWellConvexEnvelope q w t ≤ doubleWellAtom q w t := by
  by_cases h1 : t ≤ (q - 1 / 2) * w
  · rw [doubleWellConvexEnvelope_of_le h1, doubleWellAtom_of_le (h1.trans (by nlinarith))]
  · by_cases h2 : (q + 1 / 2) * w ≤ t
    · rw [doubleWellConvexEnvelope_of_ge hw h2,
        doubleWellAtom_of_gt (lt_of_lt_of_le (by nlinarith) h2)]
    · rw [doubleWellConvexEnvelope_mid (lt_of_not_ge h1) (lt_of_not_ge h2)]
      by_cases hq : t ≤ q * w
      · rw [doubleWellAtom_of_le hq]; linarith [sq_nonneg (t - (q - 1 / 2) * w)]
      · rw [doubleWellAtom_of_gt (lt_of_not_ge hq)]; linarith [sq_nonneg (t - (q + 1 / 2) * w)]

/-- Greatest convex minorant property: every convex minorant `g ≤ doubleWellAtom q w` on `ℝ`
satisfies `g ≤ doubleWellConvexEnvelope q w`. -/
theorem le_doubleWellConvexEnvelope_of_convexOn {q w : ℝ} (hw : 0 < w) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hle : ∀ t : ℝ, g t ≤ doubleWellAtom q w t) (t : ℝ) :
    g t ≤ doubleWellConvexEnvelope q w t := by
  by_cases h1 : t ≤ (q - 1 / 2) * w
  · rw [doubleWellConvexEnvelope_of_le h1]
    exact (hle t).trans_eq (doubleWellAtom_of_le (h1.trans (by nlinarith)))
  · by_cases h2 : (q + 1 / 2) * w ≤ t
    · rw [doubleWellConvexEnvelope_of_ge hw h2]
      exact (hle t).trans_eq (doubleWellAtom_of_gt (lt_of_lt_of_le (by nlinarith) h2))
    · rw [doubleWellConvexEnvelope_mid (lt_of_not_ge h1) (lt_of_not_ge h2)]
      let a : ℝ := (q - 1 / 2) * w; let b : ℝ := (q + 1 / 2) * w
      let l1 : ℝ := (b - t) / w; let l2 : ℝ := (t - a) / w
      have hl1 : 0 ≤ l1 := div_nonneg (sub_nonneg.mpr (lt_of_not_ge h2).le) hw.le
      have hl2 : 0 ≤ l2 := div_nonneg (sub_nonneg.mpr (lt_of_not_ge h1).le) hw.le
      have hconv := hg.2 (mem_univ a) (mem_univ b) hl1 hl2 (by
        dsimp [l1, l2, a, b]; field_simp [hw.ne']; ring)
      rw [show l1 • a + l2 • b = t by dsimp [l1, l2, a, b]; field_simp [hw.ne']; ring] at hconv
      simp only [smul_eq_mul] at hconv
      have hga := (hle a).trans_eq (doubleWellAtom_of_le (by dsimp [a]; nlinarith))
      have hgb := (hle b).trans_eq (doubleWellAtom_of_gt (by dsimp [b]; nlinarith))
      have hlin : l1 * (a ^ 2 / 2) + l2 * ((b - w) ^ 2 / 2 + (q - 1 / 2) * w ^ 2) =
          t * (q - 1 / 2) * w - (q - 1 / 2) ^ 2 * w ^ 2 / 2 := by
        dsimp [l1, l2, a, b]; field_simp [hw.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hga hl1, mul_le_mul_of_nonneg_left hgb hl2]

/-- Nonnegativity of `doubleWellConvexEnvelope q w t` for `1 / 2 ≤ q` and `0 < w`. -/
theorem doubleWellConvexEnvelope_nonneg {q w : ℝ} (hq : 1 / 2 ≤ q) (hw : 0 < w) (t : ℝ) :
    0 ≤ doubleWellConvexEnvelope q w t := by
  by_cases h1 : t ≤ (q - 1 / 2) * w
  · rw [doubleWellConvexEnvelope_of_le h1]; positivity
  · by_cases h2 : (q + 1 / 2) * w ≤ t
    · rw [doubleWellConvexEnvelope_of_ge hw h2]; have := sub_nonneg.mpr hq; positivity
    · rw [doubleWellConvexEnvelope_mid (lt_of_not_ge h1) (lt_of_not_ge h2)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) hw.le, sq_nonneg ((q - 1 / 2) * w)]

/-- Derivative bound `|doubleWellConvexEnvelopeDeriv q w t| ≤ |t|` for `1 / 2 ≤ q`, `0 < w`. -/
theorem abs_doubleWellConvexEnvelopeDeriv_le {q w : ℝ} (hq : 1 / 2 ≤ q) (hw : 0 < w) (t : ℝ) :
    |doubleWellConvexEnvelopeDeriv q w t| ≤ |t| := by
  by_cases h1 : t ≤ (q - 1 / 2) * w
  · rw [doubleWellConvexEnvelopeDeriv_of_le h1]
  · have h1_gt : (q - 1 / 2) * w < t := lt_of_not_ge h1
    rw [abs_of_pos (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hq) hw.le) h1_gt)]
    by_cases h2 : (q + 1 / 2) * w ≤ t
    · rw [doubleWellConvexEnvelopeDeriv_of_ge hw h2, abs_of_nonneg (by nlinarith)]; linarith
    · rw [doubleWellConvexEnvelopeDeriv_mid h1_gt (lt_of_not_ge h2),
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq) hw.le)]; linarith

end DoubleWellConvexEnvelope

section DoubleWellConvexLp

/-- Summability of `i ↦ doubleWellConvexEnvelope q (w i) (x i)` for `x ∈ ℓ²(ℕ)`. -/
theorem summable_doubleWellConvexEnvelope {q : ℝ} (hq : 1 / 2 ≤ q)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun i : ℕ ↦ doubleWellConvexEnvelope q (w i) (x i) :=
  ((summable_sq_lp x).div_const 2).of_nonneg_of_le
    (fun i ↦ doubleWellConvexEnvelope_nonneg hq (hw i) (x i))
    (fun i ↦ (doubleWellConvexEnvelope_le_doubleWellAtom (hw i) (x i)).trans
      (doubleWellAtom_le_half_sq (hw i).le (x i)))

/-- Square-summability (`Memℓp ... 2`) of `i ↦ doubleWellConvexEnvelopeDeriv q (w i) (x i)`. -/
theorem memℓp_doubleWellConvexEnvelopeDeriv {q : ℝ} (hq : 1 / 2 ≤ q)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun i : ℕ ↦ doubleWellConvexEnvelopeDeriv q (w i) (x i)) 2 :=
  (lp.memℓp x).mono' fun i ↦ by
    simpa only [Real.norm_eq_abs] using abs_doubleWellConvexEnvelopeDeriv_le hq (hw i) (x i)

/-- Convex relaxation `R^{conv}(x) = ∑' i, doubleWellConvexEnvelope q (w i) (x i)` on `ℓ²(ℕ)`. -/
noncomputable def doubleWellConvexReg (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ∑' i : ℕ, doubleWellConvexEnvelope q (w i) (x i)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellConvexReg`. -/
theorem doubleWellConvexReg_def (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    doubleWellConvexReg q w x = ∑' i : ℕ, doubleWellConvexEnvelope q (w i) (x i) := by
  rw [doubleWellConvexReg]

/-- Coordinatewise gradient `(doubleWellConvexEnvelopeDeriv q (w i) (x i))_{i ∈ ℕ}` on `ℓ²(ℕ)`. -/
noncomputable def doubleWellConvexGrad (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  @dite _ (1 / 2 ≤ q ∧ ∀ i : ℕ, 0 < w i) (Classical.propDecidable _)
    (fun h ↦ ⟨fun i ↦ doubleWellConvexEnvelopeDeriv q (w i) (x i),
      memℓp_doubleWellConvexEnvelopeDeriv h.1 h.2 x⟩)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.arxiv_2207_14480.doubleWellConvexGrad`. -/
theorem doubleWellConvexGrad_def (q : ℝ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    doubleWellConvexGrad q w x = @dite _ (1 / 2 ≤ q ∧ ∀ i : ℕ, 0 < w i) (Classical.propDecidable _)
      (fun h ↦ ⟨fun i ↦ doubleWellConvexEnvelopeDeriv q (w i) (x i),
        memℓp_doubleWellConvexEnvelopeDeriv h.1 h.2 x⟩)
      (fun _ ↦ 0) := by
  unfold doubleWellConvexGrad; rfl

@[simp, grind =] theorem doubleWellConvexGrad_apply {q : ℝ} (hq : 1 / 2 ≤ q) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 < w i) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    doubleWellConvexGrad q w x i = doubleWellConvexEnvelopeDeriv q (w i) (x i) := by
  rw [doubleWellConvexGrad_def, dite_eq_left ⟨hq, hw⟩]

/-- Global convexity of `doubleWellConvexReg q w` on `ℓ²(ℕ)` when `1 / 2 ≤ q` and `∀ i, 0 < w i`. -/
theorem convexOn_doubleWellConvexReg {q : ℝ} (hq : 1 / 2 ≤ q) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) :
    ConvexOn ℝ Set.univ (doubleWellConvexReg q w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [doubleWellConvexReg_def, doubleWellConvexReg_def, doubleWellConvexReg_def]
  simp only [smul_eq_mul]
  have hx := summable_doubleWellConvexEnvelope hq hw x
  have hy := summable_doubleWellConvexEnvelope hq hw y
  rw [← hx.tsum_mul_left, ← hy.tsum_mul_left, ← (hx.mul_left a).tsum_add (hy.mul_left b)]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) (summable_doubleWellConvexEnvelope hq hw _)
    ((hx.mul_left a).add (hy.mul_left b))
  simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (convexOn_doubleWellConvexEnvelope (hw i)).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

/-- Fréchet gradient of `doubleWellConvexReg q w` on `ℓ²(ℕ)` is `doubleWellConvexGrad q w x`. -/
theorem hasGradientAt_doubleWellConvexReg {q : ℝ} (hq : 1 / 2 ≤ q)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasGradientAt (doubleWellConvexReg q w) (doubleWellConvexGrad q w x) x := by
  have hcont : Continuous (doubleWellConvexGrad q w) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢; refine lt_of_le_of_lt (norm_lp_le_of_coord fun i ↦ ?_) hy
    simp only [lp.coeFn_sub, Pi.sub_apply, doubleWellConvexGrad_apply hq hw]
    exact abs_doubleWellConvexEnvelopeDeriv_sub_le (hw i) (y i) (z i)
  have hsub (z : lp (fun _ : ℕ ↦ ℝ) 2) :
      doubleWellConvexGrad q w z ∈ TauCeti.subdifferential (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2))
        (fun u ↦ (doubleWellConvexReg q w u : EReal)) z := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro u
    rw [innerₗ_apply_apply, real_inner_comm, inner_lp_eq_tsum,
      doubleWellConvexReg_def, doubleWellConvexReg_def]
    have hsum_z := summable_doubleWellConvexEnvelope hq hw z
    have hsum_u := summable_doubleWellConvexEnvelope hq hw u
    have hsum_in : Summable fun i : ℕ ↦ doubleWellConvexGrad q w z i * (u - z) i := by
      have h0 : Summable fun i : ℕ ↦ (u - z) i * doubleWellConvexGrad q w z i :=
        lp.summable_inner (doubleWellConvexGrad q w z) (u - z)
      simpa only [mul_comm] using h0
    rw [← hsum_z.tsum_add hsum_in]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (hsum_z.add hsum_in) hsum_u
    rw [doubleWellConvexGrad_apply hq hw z i, lp.coeFn_sub, Pi.sub_apply]
    have htan := (convexOn_doubleWellConvexEnvelope (q := q) (hw i)).inner_gradient_sub_le
      (hasDerivAt_doubleWellConvexEnvelope (q := q) (hw i) (z i)).differentiableAt (u i)
    rw [gradient_eq_deriv', (hasDerivAt_doubleWellConvexEnvelope (q := q) (hw i) (z i)).deriv]
      at htan
    have htan' : (u i - z i) * doubleWellConvexEnvelopeDeriv q (w i) (z i) ≤
        doubleWellConvexEnvelope q (w i) (u i) - doubleWellConvexEnvelope q (w i) (z i) := htan
    linarith
  simpa only [EReal.toReal_coe] using TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient
    hcont.continuousAt (Eventually.of_forall hsub)

/-- Coordinatewise comparison (`q = 1 / 2`, `k i = 0`): critical equation iff `x i ∈ [0, w i]`. -/
theorem doubleWellConvex_critPoint_coord_eq_half {α : ℝ} (hα : 0 < α)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (k : ℕ → ℝ) (hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C)
    (y x : lp (fun _ : ℕ ↦ ℝ) 2) {i : ℕ} (hki : k i = 0) :
    ((diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk).adjoint
        (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk x - y) +
        α • doubleWellConvexGrad (1 / 2) w x) i = 0 ↔ x i ∈ Set.Icc 0 (w i) := by
  rw [diagMulLpCLM_crit_coord k hk α y x (doubleWellConvexGrad (1 / 2) w x) i,
    doubleWellConvexGrad_apply le_rfl hw x i, hki, zero_mul, zero_add, mul_eq_zero,
    or_iff_right hα.ne', Set.mem_Icc]
  constructor
  · intro hderiv; by_cases hle0 : x i ≤ 0
    · rw [doubleWellConvexEnvelopeDeriv_of_le (by linarith)] at hderiv
      exact ⟨by linarith, by linarith [hw i]⟩
    · by_cases hge1 : w i ≤ x i
      · rw [doubleWellConvexEnvelopeDeriv_of_ge (hw i) (by linarith)] at hderiv
        exact ⟨by linarith [hw i], by linarith⟩
      · exact ⟨(lt_of_not_ge hle0).le, (lt_of_not_ge hge1).le⟩
  · rintro ⟨hx0, hxw⟩; rcases eq_or_lt_of_le hx0 with h0 | h0
    · rw [← h0, doubleWellConvexEnvelopeDeriv_of_le (by linarith)]
    · rcases eq_or_lt_of_le hxw with h1 | h1
      · rw [h1, doubleWellConvexEnvelopeDeriv_of_ge (hw i) (by linarith), sub_self]
      · rw [doubleWellConvexEnvelopeDeriv_mid (by linarith) (by linarith)]; ring

/-- Coordinatewise comparison (`1 / 2 < q`, `k i = 0`): critical equation forces `x i = 0`. -/
theorem doubleWellConvex_critPoint_coord_of_half_lt {α q : ℝ} (hα : 0 < α) (hq : 1 / 2 < q)
    {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i) (k : ℕ → ℝ) (hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C)
    (y x : lp (fun _ : ℕ ↦ ℝ) 2) {i : ℕ} (hki : k i = 0) :
    ((diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk).adjoint
        (diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk x - y) +
        α • doubleWellConvexGrad q w x) i = 0 ↔ x i = 0 := by
  rw [diagMulLpCLM_crit_coord k hk α y x (doubleWellConvexGrad q w x) i,
    doubleWellConvexGrad_apply hq.le hw x i, hki, zero_mul, zero_add, mul_eq_zero,
    or_iff_right hα.ne']
  have hpos_a : 0 < (q - 1 / 2) * w i := mul_pos (sub_pos.mpr hq) (hw i)
  constructor
  · intro hderiv; by_cases h1 : x i ≤ (q - 1 / 2) * w i
    · rwa [doubleWellConvexEnvelopeDeriv_of_le h1] at hderiv
    · by_cases h2 : (q + 1 / 2) * w i ≤ x i
      · rw [doubleWellConvexEnvelopeDeriv_of_ge (hw i) h2] at hderiv
        have hxw : x i = w i := sub_eq_zero.mp hderiv; rw [hxw] at h2; nlinarith [hw i]
      · rw [doubleWellConvexEnvelopeDeriv_mid (lt_of_not_ge h1) (lt_of_not_ge h2)] at hderiv
        linarith
  · intro hx0; rw [hx0, doubleWellConvexEnvelopeDeriv_of_le hpos_a.le]

/-- Separation theorem (`1 / 2 < q < 1`, `k i = 0`): `lp.single 2 i (w i)` solves the nonconvex
critical equation yet fails the convex relaxation equation. -/
theorem doubleWell_critPoint_ne_convex_of_half_lt {α q : ℝ} (hα : 0 < α)
    (hq : 1 / 2 < q) (hq1 : q < 1) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 < w i)
    (k : ℕ → ℝ) (hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C) {i : ℕ} (hki : k i = 0) :
    let K := diagMulLpCLM (E := fun _ : ℕ ↦ ℝ) 2 k hk
    let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (w i)
    K.adjoint (K x - 0) + α • doubleWellGrad q w x = 0 ∧
      K.adjoint (K x - 0) + α • doubleWellConvexGrad q w x ≠ 0 := by
  intro K x; constructor
  · rw [doubleWell_critPoint_iff hα hq.le hq1 hw k hk 0 x]; intro j
    refine ⟨fun _ ↦ ?_, fun hkj ↦ Or.inl ⟨?_, ?_⟩⟩
    · dsimp only [x]; by_cases hji : j = i
      · rw [hji]; exact Or.inr (lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i (w i))
      · exact Or.inl (lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 i (w i) hji)
    · have hji : j ≠ i := fun heq ↦ hkj (heq ▸ hki)
      rw [show x j = 0 from lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 i (w i) hji,
        lp.coeFn_zero, Pi.zero_apply, mul_zero, zero_div]
    · rw [lp.coeFn_zero, Pi.zero_apply, mul_zero, zero_div]; exact (mul_pos (by linarith) (hw j)).le
  · intro heq; have hi_coord : (K.adjoint (K x - 0) + α • doubleWellConvexGrad q w x) i = 0 := by
      rw [heq, lp.coeFn_zero, Pi.zero_apply]
    have hx0 := (doubleWellConvex_critPoint_coord_of_half_lt hα hq hw k hk 0 x hki).mp hi_coord
    rw [show x i = w i from lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i (w i)] at hx0
    linarith [hw i]

end DoubleWellConvexLp

/-! ### Section 4.3: Non-equivalence limiting-problem characterization -/

section NonEquivalence

/-- Limiting-problem equivalence for non-equivalence to Tikhonov regularization: for a feasible
point `xφ ∈ S` with `φ ≥ 0` on `S`, an element `x : X` satisfies `R x ≤ R xφ + φ xφ` if and only
if `x` minimizes `u ↦ max (R u) (R xφ + φ xφ)` on `S`. -/
theorem le_add_phi_iff_isMinOn_max {X : Type*} {S : Set X} (R : X → ℝ) {φ : X → ℝ} {xφ : X}
    (hxφ_mem : xφ ∈ S) (hφ_nn : ∀ u ∈ S, 0 ≤ φ u) (x : X) :
    R x ≤ R xφ + φ xφ ↔ IsMinOn (fun u ↦ max (R u) (R xφ + φ xφ)) S x := by
  constructor
  · intro hle u _
    dsimp only
    rw [max_eq_right hle]
    exact le_max_right (R u) (R xφ + φ xφ)
  · intro hmin
    have h1 : max (R x) (R xφ + φ xφ) ≤ max (R xφ) (R xφ + φ xφ) := hmin hxφ_mem
    have h2 : R xφ ≤ R xφ + φ xφ := le_add_of_nonneg_right (hφ_nn xφ hxφ_mem)
    rw [max_eq_right h2] at h1
    exact (le_max_left (R x) (R xφ + φ xφ)).trans h1

/-- Universal-infimum form of the limiting-problem equivalence: for a minimizer `xφ ∈ S` of
`u ↦ R u + φ u` on `S` with `φ ≥ 0` on `S`, an element `x : X` satisfies
`∀ u ∈ S, R x ≤ R u + φ u` if and only if `x` minimizes `u ↦ max (R u) (R xφ + φ xφ)` on `S`. -/
theorem forall_le_add_phi_iff_isMinOn_max {X : Type*} {S : Set X} {R φ : X → ℝ} {xφ : X}
    (hxφ_mem : xφ ∈ S) (hxφ_min : IsMinOn (fun u ↦ R u + φ u) S xφ)
    (hφ_nn : ∀ u ∈ S, 0 ≤ φ u) (x : X) :
    (∀ u ∈ S, R x ≤ R u + φ u) ↔ IsMinOn (fun u ↦ max (R u) (R xφ + φ xφ)) S x := by
  rw [← le_add_phi_iff_isMinOn_max R hxφ_mem hφ_nn x]
  exact ⟨fun h ↦ h xφ hxφ_mem, fun h u hu ↦ h.trans (hxφ_min hu)⟩

end NonEquivalence

end Papers.arxiv_2207_14480
end

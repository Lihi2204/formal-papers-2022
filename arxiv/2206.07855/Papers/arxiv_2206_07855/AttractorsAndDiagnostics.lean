/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E Hampton, James D Meiss,
   "Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map", arXiv:2206.07855
   (v1), https://arxiv.org/abs/2206.07855, DOI: https://doi.org/10.1063/5.0103436. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07855.FixedPoints
public import Papers.arxiv_2206_07855.BoundedOrbits
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Attractors, Lyapunov Diagnostics, and 2D Hénon Reduction

Formalizes Section 5 (`3DBif.tex:699-951`) of Hampton–Meiss (`arXiv:2206.07855v1`):
`\Eq{FirstReturn}`, `\Eq{MLE}`/`\Eq{MLENumeric}`, negative MLE on attracting basins,
zero MLE for isometric tangents, `(u, v)` plane (`\Eq{UVPlane}`), `\Eq{RotationNumber}`,
golden/silver NS basepoints (`\Eq{GoldenSegment}`, `\Eq{SilverSegment}`), and `δ = 0` 2D Hénon.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2206_07855

open Matrix Filter
open scoped Matrix Topology

private lemma norm_toLp_two_sq (x : Fin 3 → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma toLp_two_norm_le_sum (x : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ |x 0| + |x 1| + |x 2| :=
  le_of_sq_le_sq (norm_toLp_two_sq x ▸ by
    simp only [dotProduct, Fin.sum_univ_three]; nlinarith [sq_abs (x 0), sq_abs (x 1),
      sq_abs (x 2), abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]) (by positivity)

private lemma coord_abs_le_norm_toLp (x : Fin 3 → ℝ) (i : Fin 3) : |x i| ≤ ‖WithLp.toLp 2 x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-! ### Section 1: Approximate return time (`\Eq{FirstReturn}`) -/

/-- Forward orbit point `f^[t] ξ₀` at discrete time `t : ℕ`. -/
def orbitPt {α : Type*} (f : α → α) (ξ₀ : α) (t : ℕ) : α := f^[t] ξ₀

/-- Definitional equation for `orbitPt`. -/
theorem orbitPt_def {α : Type*} (f : α → α) (ξ₀ : α) (t : ℕ) : orbitPt f ξ₀ t = f^[t] ξ₀ := by
  rw [orbitPt]

/-- Evaluation of `orbitPt` at `t = 0`. -/
@[simp] theorem orbitPt_zero {α : Type*} (f : α → α) (ξ₀ : α) : orbitPt f ξ₀ 0 = ξ₀ := by
  rw [orbitPt]; rfl

/-- Step recurrence for `orbitPt`. -/
@[simp] theorem orbitPt_succ {α : Type*} (f : α → α) (ξ₀ : α) (t : ℕ) :
    orbitPt f ξ₀ (t + 1) = f (orbitPt f ξ₀ t) := by
  rw [orbitPt_def, orbitPt_def, Function.iterate_succ_apply']

/-- Approximate return predicate `\Eq{FirstReturn}`: `0 < p` and `‖ξ_{T + p} - ξ_T‖ < tol`. -/
def IsApproxReturn (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ₀ : Fin 3 → ℝ) (T p : ℕ) (tol : ℝ) :
    Prop := 0 < p ∧ ‖WithLp.toLp 2 (f^[T + p] ξ₀ - f^[T] ξ₀)‖ < tol

/-- Definitional equation for `IsApproxReturn`. -/
theorem isApproxReturn_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ₀ : Fin 3 → ℝ) (T p : ℕ)
    (tol : ℝ) : IsApproxReturn f ξ₀ T p tol =
      (0 < p ∧ ‖WithLp.toLp 2 (f^[T + p] ξ₀ - f^[T] ξ₀)‖ < tol) := by rw [IsApproxReturn]

/-- Characterization of `IsApproxReturn`. -/
@[simp] theorem isApproxReturn_iff (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ₀ : Fin 3 → ℝ) (T p : ℕ)
    (tol : ℝ) : IsApproxReturn f ξ₀ T p tol ↔
      0 < p ∧ ‖WithLp.toLp 2 (f^[T + p] ξ₀ - f^[T] ξ₀)‖ < tol := by rw [IsApproxReturn]

/-- Any `p`-periodic point `f^[T] ξ₀` (`0 < p`) satisfies `IsApproxReturn` for `tol > 0`. -/
theorem isApproxReturn_of_periodic_at {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ξ₀ : Fin 3 → ℝ}
    {T p : ℕ} (hp : 0 < p) (hper : f^[p] (f^[T] ξ₀) = f^[T] ξ₀) {tol : ℝ} (htol : 0 < tol) :
    IsApproxReturn f ξ₀ T p tol := (isApproxReturn_iff f ξ₀ T p tol).mpr ⟨hp, by
  simpa [Nat.add_comm T p, Function.iterate_add_apply, hper] using htol⟩

/-- Every exact period-`p` orbit (`0 < p`) satisfies `IsApproxReturn` for all `T`, `tol > 0`. -/
theorem isApproxReturn_of_periodic {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ξ₀ : Fin 3 → ℝ}
    {p : ℕ} (hp : 0 < p) (hper : f^[p] ξ₀ = ξ₀) (T : ℕ) {tol : ℝ} (htol : 0 < tol) :
    IsApproxReturn f ξ₀ T p tol := isApproxReturn_of_periodic_at hp
  (by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]) htol

/-- For `a + b + c = 1`, `α ≤ α_SN`, `ξ_-` satisfies `IsApproxReturn` for `p > 0`, `tol > 0`. -/
theorem isApproxReturn_q3dMap_xMinus {a b c : ℝ} (habc : a + b + c = 1) {δ α σ : ℝ}
    (hα : α ≤ alphaSN δ σ) (T : ℕ) {p : ℕ} (hp : 0 < p) {tol : ℝ} (htol : 0 < tol) :
    IsApproxReturn (q3dMap δ α 0 σ a b c) (fixedPtVec (xMinus δ α σ)) T p tol :=
  isApproxReturn_of_periodic hp ((isFixedPt_q3dMap_xMinus habc hα).iterate p) T htol

/-- Along any convergent orbit, `IsApproxReturn f ξ₀ T p tol` holds eventually in `T`. -/
theorem isApproxReturn_of_tendsto {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ξ₀ q : Fin 3 → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ f^[n] ξ₀) atTop (𝓝 q)) {p : ℕ} (hp : 0 < p)
    {tol : ℝ} (htol : 0 < tol) : ∀ᶠ T : ℕ in atTop, IsApproxReturn f ξ₀ T p tol := by
  have hcoord : ∀ i : Fin 3, ∀ᶠ T : ℕ in atTop, |f^[T + p] ξ₀ i - f^[T] ξ₀ i| < tol / 3 := by
    intro i; have h0 := ((tendsto_pi_nhds.mp (htend.comp (tendsto_add_atTop_nat p))) i).sub
      ((tendsto_pi_nhds.mp htend) i); rw [sub_self] at h0
    simpa [Real.dist_eq] using h0.eventually (Metric.ball_mem_nhds 0 (by linarith))
  filter_upwards [hcoord 0, hcoord 1, hcoord 2] with T h0 h1 h2
  rw [isApproxReturn_iff]; refine ⟨hp, (toLp_two_norm_le_sum _).trans_lt ?_⟩; dsimp; linarith

/-! ### Section 2: Tangent evolution, `\Eq{MLE}`, and `\Eq{MLENumeric}` -/

/-- Default unit initial tangent vector `(1, 1, 1) / √3` in `Fin 3 → ℝ` (`3DBif.tex:847`). -/
noncomputable def v0UnitVec : Fin 3 → ℝ := ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- Definitional equation for `v0UnitVec`. -/
theorem v0UnitVec_def : v0UnitVec = ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] := by
  rw [v0UnitVec]

/-- Coordinate evaluation of `v0UnitVec`. -/
@[simp] theorem v0UnitVec_apply (i : Fin 3) : v0UnitVec i = 1 / Real.sqrt 3 := by
  rw [v0UnitVec]; fin_cases i <;> rfl

/-- `v0UnitVec` is nonzero. -/
theorem v0UnitVec_ne_zero : v0UnitVec ≠ 0 := fun h ↦ (Real.sqrt_pos.mpr (by norm_num :
  (0 : ℝ) < 3)).ne' <| by simpa [v0UnitVec_apply] using congrFun h 0

/-- Default unit initial tangent vector `(1, 1, 1) / √3` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def v0Unit : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v0UnitVec

/-- Definitional equation for `v0Unit`. -/
theorem v0Unit_def : v0Unit = WithLp.toLp 2 v0UnitVec := by rw [v0Unit]

/-- Euclidean `L²` norm of `WithLp.toLp 2 v0UnitVec` equals `1`. -/
theorem norm_toLp_v0UnitVec : ‖WithLp.toLp 2 v0UnitVec‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [PiLp.norm_eq_of_L2, show ∑ i : Fin 3, ‖v0UnitVec i‖ ^ 2 = 1 by
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, v0UnitVec_apply]
    field_simp; linarith, Real.sqrt_one]

/-- Euclidean `L²` norm of `v0Unit` equals `1`. -/
theorem norm_v0Unit : ‖v0Unit‖ = 1 := by rw [v0Unit_def]; exact norm_toLp_v0UnitVec

/-- Tangent vector evolution `v_{n+1} = DL(f^[n](ξ₀)) v_n` with `v_0 = v₀` (`3DBif.tex:839`). -/
def tangentVec (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => v₀
  | n + 1 => q3dJacobian δ τ σ a b c (f^[n] ξ₀) *ᵥ tangentVec δ τ σ a b c f ξ₀ v₀ n

/-- Definitional equation for `tangentVec`. -/
theorem tangentVec_def (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) (n : ℕ) : tangentVec δ τ σ a b c f ξ₀ v₀ n = match n with
      | 0 => v₀
      | k + 1 => q3dJacobian δ τ σ a b c (f^[k] ξ₀) *ᵥ tangentVec δ τ σ a b c f ξ₀ v₀ k := by
  cases n <;> rfl

/-- Initial condition `tangentVec ... 0 = v₀`. -/
@[simp] theorem tangentVec_zero (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) : tangentVec δ τ σ a b c f ξ₀ v₀ 0 = v₀ := by rw [tangentVec]

/-- Step recurrence `tangentVec ... (n + 1) = q3dJacobian ... (f^[n] ξ₀) *ᵥ tangentVec ... n`. -/
@[simp] theorem tangentVec_succ (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) (n : ℕ) : tangentVec δ τ σ a b c f ξ₀ v₀ (n + 1) =
      q3dJacobian δ τ σ a b c (f^[n] ξ₀) *ᵥ tangentVec δ τ σ a b c f ξ₀ v₀ n := by rw [tangentVec]

/-- Along a `q3dMap` orbit, `tangentVec` equals `orbitJacobianProd ... n *ᵥ v₀`. -/
theorem tangentVec_eq_orbitJacobianProd_mulVec (δ α τ σ a b c : ℝ) (ξ₀ v₀ : Fin 3 → ℝ)
    (n : ℕ) : tangentVec δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ n =
      Dynamics.orbitJacobianProd (q3dMap δ α τ σ a b c) ξ₀ n *ᵥ v₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [tangentVec_succ, ih, Dynamics.orbitJacobianProd_succ,
      jacobianMatrix_q3dMap, Matrix.mulVec_mulVec]

/-- Whenever `δ ≠ 0` and `v₀ ≠ 0`, every iterate `tangentVec ... n` is nonzero. -/
theorem tangentVec_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (τ σ a b c : ℝ)
    (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ₀ : Fin 3 → ℝ) {v₀ : Fin 3 → ℝ} (hv₀ : v₀ ≠ 0)
    (n : ℕ) : tangentVec δ τ σ a b c f ξ₀ v₀ n ≠ 0 := by
  induction n with
  | zero => simpa using hv₀
  | succ n ih =>
    rw [tangentVec_succ]; intro h0; have hmul := Matrix.nonsing_inv_mul
      (q3dJacobian δ τ σ a b c (f^[n] ξ₀)) (by rw [det_q3dJacobian]; exact hδ.isUnit)
    exact ih (by rw [← Matrix.one_mulVec (tangentVec δ τ σ a b c f ξ₀ v₀ n), ← hmul,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])

/-- Maximal Lyapunov exponent `\Eq{MLE}`: `limsup_{n → ∞} log ‖v_n‖ / n`. -/
noncomputable def mle (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ₀ v₀ : Fin 3 → ℝ) :
    ℝ := Filter.limsup
  (fun n : ℕ ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ)) Filter.atTop

/-- Definitional equation for `mle`. -/
theorem mle_def (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (ξ₀ v₀ : Fin 3 → ℝ) :
    mle δ τ σ a b c f ξ₀ v₀ = Filter.limsup (fun n : ℕ ↦ Real.log ‖WithLp.toLp 2
      (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ)) Filter.atTop := by rw [mle]

/-- Finite-window numeric MLE `\Eq{MLENumeric}` over `[T, T + ΔT)` (guarded at `ΔT = 0`). -/
noncomputable def mleNumeric (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) (T ΔT : ℕ) : ℝ :=
  if h : 0 < ΔT then
    (Finset.Ico T (T + ΔT)).sup' (Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right h))
      (fun n ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ)) else 0

/-- Definitional equation for `mleNumeric`. -/
theorem mleNumeric_def (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) (T ΔT : ℕ) : mleNumeric δ τ σ a b c f ξ₀ v₀ T ΔT = if h : 0 < ΔT then
      (Finset.Ico T (T + ΔT)).sup' (Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right h))
        (fun n ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ))
    else 0 := by rw [mleNumeric]

/-- On an empty window (`ΔT = 0`), `mleNumeric` evaluates to `0`. -/
@[simp] theorem mleNumeric_zero (δ τ σ a b c : ℝ) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ₀ v₀ : Fin 3 → ℝ) (T : ℕ) : mleNumeric δ τ σ a b c f ξ₀ v₀ T 0 = 0 := by
  rw [mleNumeric_def]; split_ifs with h <;> [omega; rfl]

/-- For `0 < ΔT`, `mleNumeric` equals the `Finset.sup'` over `Finset.Ico T (T + ΔT)`. -/
theorem mleNumeric_eq_sup' {δ τ σ a b c : ℝ} {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ξ₀ v₀ : Fin 3 → ℝ} {T ΔT : ℕ} (hΔT : 0 < ΔT) : mleNumeric δ τ σ a b c f ξ₀ v₀ T ΔT =
      (Finset.Ico T (T + ΔT)).sup' (Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hΔT))
        (fun n ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ)) := by
  rw [mleNumeric_def]; split_ifs; rfl

private lemma dotProduct_steinLinearMap_ge_half {B P : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : ∀ i j : Fin 3, |(Matrix.steinLinearMap B P - 1) i j| ≤ (1 / 18 : ℝ)) (w : Fin 3 → ℝ) :
    (1 / 2 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Matrix.steinLinearMap B P *ᵥ w) := by
  let E := Matrix.steinLinearMap B P - 1
  rw [show Matrix.steinLinearMap B P = 1 + E from (add_sub_cancel 1 _).symm, Matrix.add_mulVec,
    Matrix.one_mulVec, dotProduct_add]
  have herr : |w ⬝ᵥ (E *ᵥ w)| ≤ (1 / 6 : ℝ) * (w ⬝ᵥ w) := by
    rw [show w ⬝ᵥ (E *ᵥ w) = ∑ i : Fin 3, ∑ j : Fin 3, E i j * (w i * w j) by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    calc |∑ i : Fin 3, ∑ j : Fin 3, E i j * (w i * w j)|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, |E i j * (w i * w j)| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (1 / 18 : ℝ) * ((w i ^ 2 + w j ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; refine mul_le_mul (hE i j) ?_ (abs_nonneg _) (by norm_num)
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w i + w j), sq_nonneg (w i - w j)]
      _ = (1 / 6 : ℝ) * (w ⬝ᵥ w) := by simp only [Fin.sum_univ_three, dotProduct]; ring
  linarith [(abs_le.mp herr).1, norm_toLp_two_sq w ▸ sq_nonneg _]

private lemma norm_toLp_mulVec_le (B : Matrix (Fin 3) (Fin 3) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ i j : Fin 3, |B i j| ≤ K) (x : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ 9 * K * ‖WithLp.toLp 2 x‖ := by
  have hi : ∀ i : Fin 3, |(B *ᵥ x) i| ≤ 3 * K * ‖WithLp.toLp 2 x‖ := fun i ↦
    calc |(B *ᵥ x) i| = |∑ j : Fin 3, B i j * x j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin 3, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, K * ‖WithLp.toLp 2 x‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hB i j) (coord_abs_le_norm_toLp x j) (abs_nonneg _) hK
      _ = 3 * K * ‖WithLp.toLp 2 x‖ := by simp; ring
  have h012 := toLp_two_norm_le_sum (B *ᵥ x); linarith [hi 0, hi 1, hi 2]

private lemma tangentVec_bounded_of_tendsto {δ α τ σ a b c : ℝ} {p ξ₀ v₀ : Fin 3 → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (q3dMap δ α τ σ a b c)^[n] ξ₀) atTop (𝓝 p))
    (hδ : δ ≠ 0) (hv₀ : v₀ ≠ 0) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ n)‖ / n) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ n)‖ / n) := by
  let f := q3dMap δ α τ σ a b c; let v := tangentVec δ τ σ a b c f ξ₀ v₀
  let A := q3dJacobian δ τ σ a b c p; let J := fun n ↦ q3dJacobian δ τ σ a b c (f^[n] ξ₀)
  have hJ_tend : Tendsto J atTop (𝓝 A) :=
    (continuous_q3dJacobian δ τ σ a b c).continuousAt.tendsto.comp htend
  let K : ℝ := 1 + ∑ q : Fin 3 × Fin 3, |A q.1 q.2|
  have h1K : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, ∀ i j : Fin 3, |J n i j| ≤ K from
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
      filter_upwards [((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hJ_tend) i)) j).eventually
        (Metric.closedBall_mem_nhds (A i j) zero_lt_one)] with n hn
      have hA : |A i j| ≤ ∑ q : Fin 3 × Fin 3, |A q.1 q.2| :=
        Finset.single_le_sum (fun q _ ↦ abs_nonneg (A q.1 q.2)) (Finset.mem_univ (i, j))
      have hadd := abs_add_le (J n i j - A i j) (A i j); rw [sub_add_cancel] at hadd
      rw [Real.dist_eq] at hn; dsimp [K]; linarith)
  let L : ℝ := max 2 (max (9 * K) (9 * (1 + |δ|⁻¹ * K)))
  have hL_gt : 1 < L := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hstep_fwd : ∀ k, ‖WithLp.toLp 2 (v (N₁ + k + 1))‖ ≤ L * ‖WithLp.toLp 2 (v (N₁ + k))‖ :=
    fun k ↦ by dsimp [v]; rw [tangentVec_succ]; exact (norm_toLp_mulVec_le _ (by linarith)
      (hN₁ (N₁ + k) (Nat.le_add_right N₁ k)) _).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _))
  have hstep_bwd : ∀ k, ‖WithLp.toLp 2 (v (N₁ + k))‖ ≤ L * ‖WithLp.toLp 2 (v (N₁ + k + 1))‖ :=
    fun k ↦ by
      let Jn := J (N₁ + k)
      let Ji : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![0, 1, 0], ![0, 0, 1], ![δ⁻¹, -δ⁻¹ * Jn 0 0, -δ⁻¹ * Jn 0 1]]
      have hinv : Ji *ᵥ v (N₁ + k + 1) = v (N₁ + k) := by
        dsimp [v]; rw [tangentVec_succ]; ext i; fin_cases i <;>
          simp [Ji, Jn, J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [hδ]; ring
      have hJi_bd : ∀ i j : Fin 3, |Ji i j| ≤ 1 + |δ|⁻¹ * K := fun i j ↦ by
        have hk := hN₁ (N₁ + k) (Nat.le_add_right N₁ k)
        have hp : 0 ≤ |δ|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
        fin_cases i <;> fin_cases j <;> simp only [Ji, Jn, Matrix.of_apply, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, abs_zero, abs_one,
          abs_neg, abs_mul, abs_inv]
        all_goals try exact le_add_of_le_of_nonneg zero_le_one (by positivity)
        all_goals try exact le_add_of_le_of_nonneg le_rfl (by positivity)
        · exact le_add_of_nonneg_of_le zero_le_one (le_mul_of_one_le_right hp h1K)
        · exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left (hk 0 0) hp)
        · exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left (hk 0 1) hp)
      rw [← hinv]; exact (norm_toLp_mulVec_le Ji (by positivity) hJi_bd _).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
          (norm_nonneg _))
  have hpow : ∀ k, ‖WithLp.toLp 2 (v (N₁ + k))‖ ≤ L ^ k * ‖WithLp.toLp 2 (v N₁)‖ ∧
      ‖WithLp.toLp 2 (v N₁)‖ ≤ L ^ k * ‖WithLp.toLp 2 (v (N₁ + k))‖ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨(hstep_fwd k).trans ?_, ih.2.trans ?_⟩
      · rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.1 (by linarith)
      · rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left (hstep_bwd k) (by positivity)
  have hvn_pos : ∀ n, 0 < ‖WithLp.toLp 2 (v n)‖ := fun n ↦
    norm_pos_iff.mpr fun h ↦ tangentVec_ne_zero hδ τ σ a b c f ξ₀ hv₀ n (congrArg WithLp.ofLp h)
  let M : ℝ := |Real.log ‖WithLp.toLp 2 (v N₁)‖| + Real.log L
  have hboth : ∀ᶠ n : ℕ in atTop, -M ≤ Real.log ‖WithLp.toLp 2 (v n)‖ / (n : ℝ) ∧
      Real.log ‖WithLp.toLp 2 (v n)‖ / (n : ℝ) ≤ M := by
    filter_upwards [eventually_ge_atTop (N₁ + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    have hkn : ((n - N₁ : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n N₁)
    have ⟨hpf, hpb⟩ := hpow (n - N₁); rw [Nat.add_sub_cancel' (by omega)] at hpf hpb
    have hlf := Real.log_le_log (hvn_pos n) hpf; have hlb := Real.log_le_log (hvn_pos N₁) hpb
    rw [Real.log_mul (pow_ne_zero _ (by linarith)) (hvn_pos N₁).ne', Real.log_pow] at hlf
    rw [Real.log_mul (pow_ne_zero _ (by linarith)) (hvn_pos n).ne', Real.log_pow] at hlb
    have hL : 0 ≤ Real.log L := (Real.log_pos hL_gt).le
    refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_iff₀ hn_pos).mpr ?_⟩ <;>
      nlinarith [le_abs_self (Real.log ‖WithLp.toLp 2 (v N₁)‖),
        neg_abs_le (Real.log ‖WithLp.toLp 2 (v N₁)‖)]
  exact ⟨⟨M, Filter.eventually_map.mpr (hboth.mono fun _ h ↦ h.2)⟩,
    ⟨-M, Filter.eventually_map.mpr (hboth.mono fun _ h ↦ h.1)⟩⟩

/-- On attracting fixed-point basins (`δ ≠ 0`, `v₀ ≠ 0`), `tangentVec ≠ 0` and `mle < 0`. -/
theorem mle_neg_of_tendsto_attractingPt {δ α τ σ a b c : ℝ} {p ξ₀ v₀ : Fin 3 → ℝ}
    (hat : Dynamics.IsDiscreteAttractingPt (q3dMap δ α τ σ a b c) p)
    (htend : Tendsto (fun n : ℕ ↦ (q3dMap δ α τ σ a b c)^[n] ξ₀) atTop (𝓝 p))
    (hδ : δ ≠ 0) (hv₀ : v₀ ≠ 0) :
    (∀ n : ℕ, tangentVec δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ n ≠ 0) ∧
      mle δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ < 0 := by
  let f := q3dMap δ α τ σ a b c; let v := tangentVec δ τ σ a b c f ξ₀ v₀
  have hv_ne := tangentVec_ne_zero hδ τ σ a b c f ξ₀ hv₀; refine ⟨hv_ne, ?_⟩
  let A := q3dJacobian δ τ σ a b c p
  have hA_schur : A.IsSchurStable := (Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable A).mp
    (by have hsp := hat.isDiscreteAttracting; rwa [(hasFDerivAt_q3dMap ..).fderiv] at hsp)
  let P := A.steinSeries 1
  have hV_lo : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ sub_nonneg.mp (by
    have h0 := (hA_schur.posSemidef_steinSeries_sub_self
      Matrix.PosDef.one.posSemidef).dotProduct_mulVec_nonneg x
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] using h0)
  obtain ⟨_, β, _, _, hP_bds⟩ := TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P)
    continuous_const fun _ ↦ hA_schur.posDef_steinSeries Matrix.PosDef.one
  have hV_hi : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (P *ᵥ x) ≤ β * (x ⬝ᵥ x) := fun x ↦ by
    simpa [norm_toLp_two_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).2
  have hβ_ge_one : 1 ≤ β := by
    have hed : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hlo := hV_lo ![1, 0, 0]; have hhi := hV_hi ![1, 0, 0]; rw [hed] at hlo hhi; linarith
  let J : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun n ↦ q3dJacobian δ τ σ a b c (f^[n] ξ₀)
  have hcont_stein : Continuous (fun B ↦ Matrix.steinLinearMap B P) := (continuous_const.sub
    ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)).congr
    fun B ↦ (Matrix.steinLinearMap_apply B P).symm
  have hstein_tend : Tendsto (fun n ↦ Matrix.steinLinearMap (J n) P - 1) atTop (𝓝 0) := by
    have hlim := ((hcont_stein.tendsto A).comp
      ((continuous_q3dJacobian δ τ σ a b c).continuousAt.tendsto.comp htend)).sub
      (tendsto_const_nhds (x := (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    rwa [show Matrix.steinLinearMap A P - 1 = 0 by
      rw [hA_schur.steinLinearMap_steinSeries 1, sub_self]] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop,
      ∀ i j : Fin 3, |(Matrix.steinLinearMap (J n) P - 1) i j| ≤ (1 / 18 : ℝ) from
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
      filter_upwards [((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hstein_tend) i)) j).eventually
        (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 18))] with n hn
      rw [Real.dist_eq, sub_zero] at hn; exact hn)
  let V : (Fin 3 → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (P *ᵥ x); let r : ℝ := 1 - 1 / (2 * β)
  have hr_pos : 0 < r := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * β)
    dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith [div_pos zero_lt_one (by linarith : 0 < 2 * β)]
  have hV_step : ∀ n ≥ N₀, V (v (n + 1)) ≤ r * V (v n) := fun n hn ↦ by
    have hdiff := Matrix.dotProduct_steinLinearMap_mulVec (J n) P (v n)
    have hge := dotProduct_steinLinearMap_ge_half (hN₀ n hn) (v n)
    rw [← show v (n + 1) = J n *ᵥ v n from tangentVec_succ ..] at hdiff
    have hdiv : (1 / (2 * β)) * V (v n) ≤ (1 / 2 : ℝ) * (v n ⬝ᵥ v n) :=
      (mul_le_mul_of_nonneg_left (hV_hi (v n)) (by positivity)).trans_eq
        (by field_simp [show β ≠ 0 by linarith])
    dsimp [V, r] at hdiff hge hdiv ⊢; linarith
  have hV_pow : ∀ k : ℕ, V (v (N₀ + k)) ≤ r ^ k * V (v N₀) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc]; exact (hV_step (N₀ + k) (Nat.le_add_right N₀ k)).trans
        (by rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih hr_pos.le)
  have hVN_pos : 0 < V (v N₀) := (norm_toLp_two_sq (v N₀) ▸ sq_pos_of_pos
    (norm_pos_iff.mpr fun h ↦ hv_ne N₀ (congrArg WithLp.ofLp h))).trans_le (hV_lo (v N₀))
  let C : ℝ := Real.sqrt (V (v N₀)); let ρ : ℝ := Real.sqrt r
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
  have hlogρ_neg : Real.log ρ < 0 :=
    Real.log_neg hρ_pos ((Real.sqrt_lt' one_pos).mpr (by simpa using hr_lt))
  have hnorm_bound : ∀ k : ℕ, ‖WithLp.toLp 2 (v (N₀ + k))‖ ≤ C * ρ ^ k := fun k ↦
    le_of_sq_le_sq (((norm_toLp_two_sq _).trans_le (hV_lo _)).trans ((hV_pow k).trans_eq (by
      rw [mul_pow, Real.sq_sqrt hVN_pos.le, ← pow_mul, mul_comm k 2, pow_mul,
        Real.sq_sqrt hr_pos.le]; ring))) (by positivity)
  have hu_ev : ∀ᶠ n : ℕ in atTop,
      Real.log ‖WithLp.toLp 2 (v n)‖ / (n : ℝ) ≤ Real.log ρ / 2 := by
    have herror : Tendsto (fun n : ℕ ↦ (Real.log C - (N₀ : ℝ) * Real.log ρ) / (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (N₀ + 1), herror.eventually
        (gt_mem_nhds (by linarith : (0 : ℝ) < -(Real.log ρ) / 2))] with n hn herr
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (norm_pos_iff.mpr fun h ↦ hv_ne n (congrArg WithLp.ofLp h))
      (by simpa [Nat.add_sub_cancel' (by omega : N₀ ≤ n)] using hnorm_bound (n - N₀))
    rw [Real.log_mul (Real.sqrt_pos.mpr hVN_pos).ne' (pow_ne_zero _ hρ_pos.ne'), Real.log_pow,
      Nat.cast_sub (by omega)] at hlog
    have hid : ((Real.log C - (N₀ : ℝ) * Real.log ρ) / (n : ℝ) + Real.log ρ) * (n : ℝ) =
        Real.log C + ((n : ℝ) - (N₀ : ℝ)) * Real.log ρ := by field_simp [hn_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      (Real.log C - (N₀ : ℝ) * Real.log ρ) / (n : ℝ) + Real.log ρ ≤ Real.log ρ / 2) hn_pos.le
    exact (div_le_iff₀ hn_pos).mpr (by dsimp [C] at hid hmul; linarith)
  exact (Filter.limsup_le_of_le (tangentVec_bounded_of_tendsto htend hδ
    hv₀).2.isCoboundedUnder_le hu_ev).trans_lt (by linarith)

/-- If `v₀ ≠ 0` and the tangent norm stays constant (`‖v_n‖ = ‖v₀‖`), then `mle = 0`. -/
theorem mle_eq_zero_of_isometric_tangent {δ τ σ a b c : ℝ}
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ξ₀ v₀ : Fin 3 → ℝ} (hv₀ : v₀ ≠ 0)
    (hiso : ∀ n : ℕ, ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ =
      ‖WithLp.toLp 2 v₀‖) : mle δ τ σ a b c f ξ₀ v₀ = 0 := by
  have hv₀_pos : 0 < ‖WithLp.toLp 2 v₀‖ := norm_pos_iff.mpr fun h ↦ hv₀ (congrArg WithLp.ofLp h)
  rw [mle_def, show (fun n : ℕ ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ /
      (n : ℝ)) = fun n : ℕ ↦ Real.log (Real.exp (Real.log ‖WithLp.toLp 2 v₀‖)) / (n : ℝ) from
    funext fun n ↦ by rw [hiso n, Real.exp_log hv₀_pos]]
  exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).limsup_eq

/-- Equivalence between `\Eq{MLENumeric}` and `\Eq{MLE}` for `0 < ΔT` and bounded sequences. -/
theorem limsup_mleNumeric_eq_mle {δ τ σ a b c : ℝ} {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ξ₀ v₀ : Fin 3 → ℝ} {ΔT : ℕ} (hΔT : 0 < ΔT)
    (hbdd_le : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ)))
    (hbdd_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / (n : ℝ))) :
    Filter.limsup (fun T : ℕ ↦ mleNumeric δ τ σ a b c f ξ₀ v₀ T ΔT) atTop =
      mle δ τ σ a b c f ξ₀ v₀ := by
  let u : ℕ → ℝ := fun n ↦ Real.log ‖WithLp.toLp 2 (tangentVec δ τ σ a b c f ξ₀ v₀ n)‖ / n
  let b : ℕ → ℝ := fun T ↦ mleNumeric δ τ σ a b c f ξ₀ v₀ T ΔT
  have hle_b : ∀ T : ℕ, u T ≤ b T := fun T ↦ by
    dsimp [b]; rw [mleNumeric_eq_sup' hΔT]
    exact Finset.le_sup' u (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hΔT⟩)
  obtain ⟨M, hM⟩ := hbdd_le; rw [Filter.eventually_map] at hM
  have hb_bdd_le : IsBoundedUnder (· ≤ ·) atTop b := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hM; refine ⟨M, eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩⟩
    dsimp [b]; rw [mleNumeric_eq_sup' hΔT, Finset.sup'_le_iff]
    exact fun n hn ↦ hN n ((Finset.mem_Ico.mp hn).1.trans' hT)
  have hb_cob : IsCoboundedUnder (· ≤ ·) atTop b :=
    let ⟨m, hm⟩ := hbdd_ge; IsBoundedUnder.isCoboundedUnder_le ⟨m, Filter.eventually_map.mpr
      ((Filter.eventually_map.mp hm).mono fun T hT ↦ hT.trans (hle_b T))⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (Filter.limsup_le_limsup (Eventually.of_forall hle_b) hbdd_ge.isCoboundedUnder_le hb_bdd_le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) ⟨M, hM⟩)
  exact Filter.limsup_le_of_le hb_cob (eventually_atTop.mpr ⟨N, fun T hT ↦ by
    rw [mleNumeric_eq_sup' hΔT, Finset.sup'_le_iff]
    exact fun n hn ↦ (hN n ((Finset.mem_Ico.mp hn).1.trans' hT)).le⟩)

/-- Along any convergent `q3dMap` orbit (`δ ≠ 0`, `v₀ ≠ 0`), `limsup mleNumeric = mle`. -/
theorem limsup_mleNumeric_eq_mle_of_tendsto {δ α τ σ a b c : ℝ} {p ξ₀ v₀ : Fin 3 → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (q3dMap δ α τ σ a b c)^[n] ξ₀) atTop (𝓝 p))
    (hδ : δ ≠ 0) (hv₀ : v₀ ≠ 0) {ΔT : ℕ} (hΔT : 0 < ΔT) :
    Filter.limsup (fun T ↦ mleNumeric δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ T ΔT) atTop =
      mle δ τ σ a b c (q3dMap δ α τ σ a b c) ξ₀ v₀ :=
  let h := tangentVec_bounded_of_tendsto htend hδ hv₀; limsup_mleNumeric_eq_mle hΔT h.1 h.2

/-- Concrete `(SC)` basin witness near `ξ_-` at `(δ, α, σ) = (0.05, -0.24830, -0.29130)`. -/
theorem sc_witness_basin_mle_neg :
    ∃ W ∈ 𝓝 (fixedPtVec (xMinus 0.05 (-0.24830) (-0.29130))), ∀ ξ₀ ∈ W,
      mle 0.05 0 (-0.29130) 1 0 0 (henon3dMap 0.05 (-0.24830) (-0.29130)) ξ₀ v0UnitVec < 0 := by
  obtain ⟨hat, hlas⟩ := sc_witness_isDiscreteAttractingPt
  obtain ⟨W, hW, hconv⟩ := hlas.exists_mem_nhds_tendsto
  refine ⟨W, hW, fun ξ₀ hξ₀ ↦ ?_⟩; rw [henon3dMap_def] at hat hconv ⊢
  exact (mle_neg_of_tendsto_attractingPt hat (hconv ξ₀ hξ₀) (by norm_num) v0UnitVec_ne_zero).2

/-! ### Section 3: Orthogonal `(u, v)` plane, golden/silver segments & rotation number -/

/-- First orthogonal axis `u = (-1, 1, 0)` orthogonal to `x = y = z` (`\Eq{UVPlane}`). -/
def uPlaneVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-1 : ℝ), 1, 0]

/-- Definitional equation for `uPlaneVec`. -/
theorem uPlaneVec_def : uPlaneVec = WithLp.toLp 2 ![(-1 : ℝ), 1, 0] := by rw [uPlaneVec]

/-- Coordinate evaluation of `uPlaneVec`. -/
@[simp] theorem uPlaneVec_apply (i : Fin 3) : uPlaneVec i = ![(-1 : ℝ), 1, 0] i := by
  rw [uPlaneVec]

/-- Second orthogonal axis `v = (1, 1, -2)` orthogonal to `x = y = z` (`\Eq{UVPlane}`). -/
def vPlaneVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, -2]

/-- Definitional equation for `vPlaneVec`. -/
theorem vPlaneVec_def : vPlaneVec = WithLp.toLp 2 ![(1 : ℝ), 1, -2] := by rw [vPlaneVec]

/-- Coordinate evaluation of `vPlaneVec`. -/
@[simp] theorem vPlaneVec_apply (i : Fin 3) : vPlaneVec i = ![(1 : ℝ), 1, -2] i := by
  rw [vPlaneVec]

/-- Normal vector `(1, 1, 1)` along the fixed-point diagonal line `x = y = z`. -/
def diagPlaneNormal : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, 1]

/-- Definitional equation for `diagPlaneNormal`. -/
theorem diagPlaneNormal_def : diagPlaneNormal = WithLp.toLp 2 ![(1 : ℝ), 1, 1] := by
  rw [diagPlaneNormal]

/-- Coordinate evaluation of `diagPlaneNormal`. -/
@[simp] theorem diagPlaneNormal_apply (i : Fin 3) : diagPlaneNormal i = ![(1 : ℝ), 1, 1] i := by
  rw [diagPlaneNormal]

/-- `diagPlaneNormal` coincides with `WithLp.toLp 2 (fixedPtVec 1)`. -/
theorem diagPlaneNormal_eq_fixedPtVec : diagPlaneNormal = WithLp.toLp 2 (fixedPtVec 1) := by
  rw [diagPlaneNormal_def]; congr 1; ext i; fin_cases i <;> simp [fixedPtVec_apply]

/-- Mutual orthogonality of `{uPlaneVec, vPlaneVec, diagPlaneNormal}`. -/
theorem uv_plane_orthogonal : inner ℝ uPlaneVec vPlaneVec = 0 ∧
    inner ℝ uPlaneVec diagPlaneNormal = 0 ∧ inner ℝ vPlaneVec diagPlaneNormal = 0 := by
  rw [uPlaneVec_def, vPlaneVec_def, diagPlaneNormal_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; norm_num

/-- `fixedPtVec x = (x, x, x)` is orthogonal to both `uPlaneVec` and `vPlaneVec`. -/
theorem fixedPtVec_orthogonal_uv (x : ℝ) : inner ℝ (WithLp.toLp 2 (fixedPtVec x)) uPlaneVec = 0 ∧
    inner ℝ (WithLp.toLp 2 (fixedPtVec x)) vPlaneVec = 0 := by
  rw [uPlaneVec_def, vPlaneVec_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    fixedPtVec_apply]; constructor <;> [norm_num; (norm_num; ring)]

/-- Orthogonal complement of `{uPlaneVec, vPlaneVec}` is the diagonal `fixedPtVec`. -/
theorem orthogonal_uv_iff_fixedPtVec (ξ : EuclideanSpace ℝ (Fin 3)) :
    (inner ℝ ξ uPlaneVec = 0 ∧ inner ℝ ξ vPlaneVec = 0) ↔
      ∃ x : ℝ, ξ = WithLp.toLp 2 (fixedPtVec x) := by
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ fixedPtVec_orthogonal_uv x⟩
  rw [uPlaneVec_def] at hu; rw [vPlaneVec_def] at hv
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hu hv
  norm_num at hu hv; refine ⟨ξ 0, ?_⟩; ext i; fin_cases i <;>
    [change ξ 0 = fixedPtVec (ξ 0) 0; change ξ 1 = fixedPtVec (ξ 0) 1;
      change ξ 2 = fixedPtVec (ξ 0) 2] <;> simp only [fixedPtVec_apply] <;> linarith

/-- Time-`T` empirical rotation number `\Eq{RotationNumber}` (guarded to `0` at `T = 0`). -/
noncomputable def rotationNumberApprox (θ : ℕ → ℝ) (T : ℕ) : ℝ :=
  if T = 0 then 0 else (∑ t ∈ Finset.Icc 1 T, θ t) / (2 * Real.pi * (T : ℝ))

/-- Definitional equation for `rotationNumberApprox`. -/
theorem rotationNumberApprox_def (θ : ℕ → ℝ) (T : ℕ) : rotationNumberApprox θ T = if T = 0 then 0
    else (∑ t ∈ Finset.Icc 1 T, θ t) / (2 * Real.pi * (T : ℝ)) := by rw [rotationNumberApprox]

/-- At `T = 0`, `rotationNumberApprox` evaluates to `0`. -/
@[simp] theorem rotationNumberApprox_zero (θ : ℕ → ℝ) : rotationNumberApprox θ 0 = 0 := by
  simp [rotationNumberApprox_def]

/-- For `0 < T`, `rotationNumberApprox θ T = (∑ t ∈ Finset.Icc 1 T, θ t) / (2 * π * T)`. -/
theorem rotationNumberApprox_eq_div (θ : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    rotationNumberApprox θ T = (∑ t ∈ Finset.Icc 1 T, θ t) / (2 * Real.pi * (T : ℝ)) := by
  rw [rotationNumberApprox_def]; split_ifs with h <;> [omega; rfl]

/-- For `θ t = 2 * π * ω` and `0 < T`, `rotationNumberApprox θ T = ω`. -/
theorem rotationNumberApprox_const {θ : ℕ → ℝ} (ω : ℝ) (hθ : ∀ t : ℕ, θ t = 2 * Real.pi * ω)
    {T : ℕ} (hT : 0 < T) : rotationNumberApprox θ T = ω := by
  rw [rotationNumberApprox_eq_div θ hT, Finset.sum_congr rfl fun t _ ↦ hθ t, Finset.sum_const,
    Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
  have hden : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'; field_simp [Real.pi_ne_zero]

/-- Golden-mean rotation number `ω_g = (√5 - 1) / 2` (`\Eq{GoldenSegment}`). -/
noncomputable def omegaGolden : ℝ := (Real.sqrt 5 - 1) / 2

/-- Definitional equation for `omegaGolden`. -/
theorem omegaGolden_def : omegaGolden = (Real.sqrt 5 - 1) / 2 := by rw [omegaGolden]

/-- `omegaGolden` is irrational. -/
theorem omegaGolden_irrational : Irrational omegaGolden := by
  rw [omegaGolden_def]; rintro ⟨q, hq⟩
  exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)) ⟨2 * q + 1, by push_cast; linarith⟩

/-- `omegaGolden` lies strictly in `(1 / 2, 1)`. -/
theorem omegaGolden_mem_Ioo : omegaGolden ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  rw [omegaGolden_def]; have h2 := Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 5)
  have h3 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2)
  exact ⟨by linarith, by linarith⟩

/-- Silver-mean rotation number `ω_s = 1 / √2` (`\Eq{SilverSegment}`). -/
noncomputable def omegaSilver : ℝ := 1 / Real.sqrt 2

/-- Definitional equation for `omegaSilver`. -/
theorem omegaSilver_def : omegaSilver = 1 / Real.sqrt 2 := by rw [omegaSilver]

/-- `omegaSilver` is irrational. -/
theorem omegaSilver_irrational : Irrational omegaSilver := by
  rw [omegaSilver_def, one_div]; exact irrational_sqrt_two.inv

/-- `omegaSilver` lies strictly in `(1 / 2, 1)`. -/
theorem omegaSilver_mem_Ioo : omegaSilver ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  rw [omegaSilver_def]; have h1 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have h2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), (div_lt_one (by linarith)).mpr h1⟩

/-- Exact `(MC)` Neimark–Sacker parameter `σ_g` for the golden mean `\Eq{GoldenSegment}`. -/
noncomputable def sigmaGolden : ℝ := 2 * (0.7 : ℝ) * Real.cos (2 * Real.pi * omegaGolden) + 1

/-- Definitional equation for `sigmaGolden`. -/
theorem sigmaGolden_def : sigmaGolden = 2 * (0.7 : ℝ) * Real.cos (2 * Real.pi * omegaGolden) + 1
    := by rw [sigmaGolden]

/-- Exact `(MC)` Neimark–Sacker parameter `α_{g0}` for the golden mean `\Eq{GoldenSegment}`. -/
noncomputable def alphaGolden0 : ℝ := alphaNS 1 0 0.7 sigmaGolden

/-- Definitional equation for `alphaGolden0`. -/
theorem alphaGolden0_def : alphaGolden0 = alphaNS 1 0 0.7 sigmaGolden := by rw [alphaGolden0]

/-- Exact `(MC)` Neimark–Sacker parameter `σ_s` for the silver mean `\Eq{SilverSegment}`. -/
noncomputable def sigmaSilver : ℝ := 2 * (0.7 : ℝ) * Real.cos (2 * Real.pi * omegaSilver) + 1

/-- Definitional equation for `sigmaSilver`. -/
theorem sigmaSilver_def : sigmaSilver = 2 * (0.7 : ℝ) * Real.cos (2 * Real.pi * omegaSilver) + 1
    := by rw [sigmaSilver]

/-- Exact `(MC)` Neimark–Sacker parameter `α_{s0}` for the silver mean `\Eq{SilverSegment}`. -/
noncomputable def alphaSilver0 : ℝ := alphaNS 1 0 0.7 sigmaSilver

/-- Definitional equation for `alphaSilver0`. -/
theorem alphaSilver0_def : alphaSilver0 = alphaNS 1 0 0.7 sigmaSilver := by rw [alphaSilver0]

private lemma mc_ns_basepoint_spec {ω σ α₀ : ℝ} (hω : ω ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hσ : σ = 2 * (0.7 : ℝ) * Real.cos (2 * Real.pi * ω) + 1) (hα : α₀ = alphaNS 1 0 0.7 σ) :
    let p := fixedPtVec (xMinus 0.7 α₀ σ); let J := q3dJacobian 0.7 0 σ 1 0 0 p
    let L := (fderiv ℝ (henon3dMap 0.7 α₀ σ) p).toLinearMap
    let μ : ℂ := Complex.exp (2 * Real.pi * ω * Complex.I)
    xNS 0 1 0 0.7 σ = Real.cos (2 * Real.pi * ω) + 0.7 / 2 ∧
      xMinus 0.7 α₀ σ = xNS 0 1 0 0.7 σ ∧ Function.IsFixedPt (henon3dMap 0.7 α₀ σ) p ∧
      J.principalMinorSum 2 = 0.7 * (J.trace - 0.7) + 1 ∧ J.charpoly.map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C (0.7 : ℂ)) * (Polynomial.X - Polynomial.C μ) *
          (Polynomial.X - Polynomial.C (star μ)) ∧ μ ∈ Dynamics.complexifiedSpectrum L ∧
      star μ ∈ Dynamics.complexifiedSpectrum L ∧ ‖μ‖ = 1 ∧ ‖star μ‖ = 1 ∧ μ ≠ star μ ∧
      Dynamics.IsDiscreteNonhyperbolicPt (henon3dMap 0.7 α₀ σ) p := by
  intro p J L μ
  have hxNS_eq : xNS 0 1 0 0.7 σ = Real.cos (2 * Real.pi * ω) + 0.7 / 2 := by
    rw [hσ, xNS_def]; ring
  have hxm : xMinus 0.7 α₀ σ = xNS 0 1 0 0.7 σ := hα ▸ xMinus_at_alphaNS
    (by rw [hxNS_eq, xSN_def, hσ]; nlinarith [Real.cos_le_one (2 * Real.pi * ω)])
  have hp_eq : p = fixedPtVec (xNS 0 1 0 0.7 σ) := congrArg fixedPtVec hxm
  have hfp : Function.IsFixedPt (henon3dMap 0.7 α₀ σ) p := by
    rw [henon3dMap_def, hp_eq, isFixedPt_q3dMap_fixedPtVec_iff (a := 1) (b := 0) (c := 0)
      (by norm_num), fixedPt_quad_eq_zero_iff_alphaBif, hα, alphaNS_def]
  have htr : J.trace = 0.7 + 2 * Real.cos (2 * Real.pi * ω) := by
    dsimp [J]; rw [hp_eq, (fixedPt_trace_secondTrace 0.7 σ 1 0 0 _).1, hxNS_eq]; ring
  have hs : J.principalMinorSum 2 = 2 * (0.7 : ℝ) * Real.cos (2 * Real.pi * ω) + 1 := by
    dsimp [J]; rw [hp_eq, (fixedPt_trace_secondTrace 0.7 σ 1 0 0 _).2.1, hσ]; ring
  have hconj : star μ = Complex.exp (-2 * Real.pi * ω * Complex.I) := by
    dsimp [μ]; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have hfac : J.charpoly.map (algebraMap ℝ ℂ) = (Polynomial.X - Polynomial.C (0.7 : ℂ)) *
      (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (star μ)) := by
    rw [Matrix.charpoly_fin_three_eq_cubicBifPoly, htr, hs, det_q3dJacobian, hconj]
    exact (Polynomial.cubicBifPoly_neimarkSacker_of_angle (0.7 : ℝ) ω).2
  have hL_eq : L = Matrix.toLin' J := by
    dsimp [L, J]; rw [henon3dMap_def, (hasFDerivAt_q3dMap 0.7 α₀ 0 σ 1 0 0 p).fderiv]; rfl
  have hmem_μ : μ ∈ Dynamics.complexifiedSpectrum L := by
    rw [hL_eq, Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
      ← show Polynomial.aeval μ (J.charpoly.map (algebraMap ℝ ℂ)) = Polynomial.aeval μ J.charpoly
        from by simp [Polynomial.aeval_map_algebraMap], hfac]; simp [μ]
  have hμ_eq : μ = Complex.exp (↑(2 * Real.pi * ω) * Complex.I) := by
    dsimp [μ]; congr 1; push_cast; ring
  have hnorm_μ : ‖μ‖ = 1 := hμ_eq ▸ Complex.norm_exp_ofReal_mul_I _
  have hne : μ ≠ star μ := fun heq ↦ by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hω.1] :
      0 < 2 * Real.pi * ω - Real.pi) (by nlinarith [Real.pi_pos, hω.2])
    have him := congrArg Complex.im heq; rw [Real.sin_sub_pi] at hpos
    simp only [Complex.star_def, Complex.conj_im, hμ_eq, Complex.exp_ofReal_mul_I_im] at him
    linarith
  exact ⟨hxNS_eq, hxm, hfp, by rw [htr, hs]; ring, hfac, hmem_μ,
    hL_eq ▸ (Dynamics.complexifiedSpectrum_conj_mem_iff J μ).mp (hL_eq ▸ hmem_μ), hnorm_μ,
    by rwa [norm_star], hne, hfp, by rw [henon3dMap_def]; exact differentiableAt_q3dMap ..,
    μ, hmem_μ, hnorm_μ⟩

/-- **Golden-mean NS basepoint (`\Eq{GoldenSegment}`)**: at `(alphaGolden0, sigmaGolden)` with
`δ = 0.7`, `ξ_-` is nonhyperbolic on the NS locus with multipliers `exp (± 2π i omegaGolden)`. -/
theorem goldenSegment_ns_basepoint :
    let p := fixedPtVec (xMinus 0.7 alphaGolden0 sigmaGolden)
    let J := q3dJacobian 0.7 0 sigmaGolden 1 0 0 p
    let L := (fderiv ℝ (henon3dMap 0.7 alphaGolden0 sigmaGolden) p).toLinearMap
    let μ : ℂ := Complex.exp (2 * Real.pi * omegaGolden * Complex.I)
    Irrational omegaGolden ∧
    xNS 0 1 0 0.7 sigmaGolden = Real.cos (2 * Real.pi * omegaGolden) + 0.7 / 2 ∧
    xMinus 0.7 alphaGolden0 sigmaGolden = xNS 0 1 0 0.7 sigmaGolden ∧
    Function.IsFixedPt (henon3dMap 0.7 alphaGolden0 sigmaGolden) p ∧
    J.principalMinorSum 2 = 0.7 * (J.trace - 0.7) + 1 ∧ J.charpoly.map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C (0.7 : ℂ)) * (Polynomial.X - Polynomial.C μ) *
        (Polynomial.X - Polynomial.C (star μ)) ∧ μ ∈ Dynamics.complexifiedSpectrum L ∧
    star μ ∈ Dynamics.complexifiedSpectrum L ∧ ‖μ‖ = 1 ∧ ‖star μ‖ = 1 ∧ μ ≠ star μ ∧
    Dynamics.IsDiscreteNonhyperbolicPt (henon3dMap 0.7 alphaGolden0 sigmaGolden) p :=
  ⟨omegaGolden_irrational,
    mc_ns_basepoint_spec omegaGolden_mem_Ioo sigmaGolden_def alphaGolden0_def⟩

/-- **Silver-mean NS basepoint (`\Eq{SilverSegment}`)**: at `(alphaSilver0, sigmaSilver)` with
`δ = 0.7`, `ξ_-` is nonhyperbolic on the NS locus with multipliers `exp (± 2π i omegaSilver)`. -/
theorem silverSegment_ns_basepoint :
    let p := fixedPtVec (xMinus 0.7 alphaSilver0 sigmaSilver)
    let J := q3dJacobian 0.7 0 sigmaSilver 1 0 0 p
    let L := (fderiv ℝ (henon3dMap 0.7 alphaSilver0 sigmaSilver) p).toLinearMap
    let μ : ℂ := Complex.exp (2 * Real.pi * omegaSilver * Complex.I)
    Irrational omegaSilver ∧
    xNS 0 1 0 0.7 sigmaSilver = Real.cos (2 * Real.pi * omegaSilver) + 0.7 / 2 ∧
    xMinus 0.7 alphaSilver0 sigmaSilver = xNS 0 1 0 0.7 sigmaSilver ∧
    Function.IsFixedPt (henon3dMap 0.7 alphaSilver0 sigmaSilver) p ∧
    J.principalMinorSum 2 = 0.7 * (J.trace - 0.7) + 1 ∧ J.charpoly.map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C (0.7 : ℂ)) * (Polynomial.X - Polynomial.C μ) *
        (Polynomial.X - Polynomial.C (star μ)) ∧ μ ∈ Dynamics.complexifiedSpectrum L ∧
    star μ ∈ Dynamics.complexifiedSpectrum L ∧ ‖μ‖ = 1 ∧ ‖star μ‖ = 1 ∧ μ ≠ star μ ∧
    Dynamics.IsDiscreteNonhyperbolicPt (henon3dMap 0.7 alphaSilver0 sigmaSilver) p :=
  ⟨omegaSilver_irrational,
    mc_ns_basepoint_spec omegaSilver_mem_Ioo sigmaSilver_def alphaSilver0_def⟩

/-! ### Section 4: `δ = 0` 2D Hénon semi-direct reduction (Section 5.2, `3DBif.tex:945-951`) -/

/-- Classic two-dimensional Hénon map `(x, y) ↦ (1 - a_H x^2 + y, b_H x)` (`\cite{Henon76}`). -/
def henon2dClassic (aH bH : ℝ) (xy : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 - aH * xy 0 ^ 2 + xy 1, bH * xy 0]

/-- Definitional equation for `henon2dClassic`. -/
theorem henon2dClassic_def (aH bH : ℝ) (xy : Fin 2 → ℝ) : henon2dClassic aH bH xy =
    ![1 - aH * xy 0 ^ 2 + xy 1, bH * xy 0] := by rw [henon2dClassic]

/-- Component evaluation of `henon2dClassic`. -/
@[simp] theorem henon2dClassic_apply (aH bH : ℝ) (xy : Fin 2 → ℝ) : henon2dClassic aH bH xy =
    ![1 - aH * xy 0 ^ 2 + xy 1, bH * xy 0] := by rw [henon2dClassic]

/-- **Semi-direct reduction at `δ = 0`**: the `(x, y)` projection semiconjugates `q3dMap 0`
iterates to `![q3dQuad ... (xy 0) (xy 1), xy 0]`, while `z` trails `y` by one iterate. -/
theorem q3dMap_zero_det_semidirect (α τ σ a b c : ℝ) (ξ : Fin 3 → ℝ) (n : ℕ) :
    let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![u 0, u 1]
    let f2d : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun xy ↦ ![q3dQuad α τ σ a b c (xy 0) (xy 1), xy 0]
    proj (q3dMap 0 α τ σ a b c ξ) = f2d (proj ξ) ∧
      proj ((q3dMap 0 α τ σ a b c)^[n] ξ) = f2d^[n] (proj ξ) ∧
      ((q3dMap 0 α τ σ a b c)^[n + 1] ξ) 2 = ((q3dMap 0 α τ σ a b c)^[n] ξ) 1 := by
  intro proj f2d; have hsemi : Function.Semiconj proj (q3dMap 0 α τ σ a b c) f2d :=
    fun u ↦ by ext i; fin_cases i <;> simp [proj, f2d]
  exact ⟨hsemi ξ, (hsemi.iterate_right n) ξ, by rw [Function.iterate_succ_apply', q3dMap_two]⟩

/-- **Classic Hénon reduction (`3DBif.tex:945-951`)**: at `(δ, α, σ) = (0, -1.4, -0.3)`, the
`(x, y)` projection of `henon3dMap` is conjugate to `henon2dClassic 1.4 0.3`. -/
theorem henon3d_classic_conjugate :
    let φ : (Fin 2 → ℝ) ≃ (Fin 2 → ℝ) :=
      ⟨fun uv ↦ ![(-1.4 : ℝ) * uv 0, -(1.4 / 0.3 : ℝ) * uv 1],
       fun xy ↦ ![(-1.4 : ℝ)⁻¹ * xy 0, (-(1.4 / 0.3 : ℝ))⁻¹ * xy 1],
       fun uv ↦ by ext i; fin_cases i <;> simp <;> ring,
       fun xy ↦ by ext i; fin_cases i <;> simp <;> ring⟩
    let proj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ 0, ξ 1]
    (∀ (uv : Fin 2 → ℝ) (z : ℝ), proj (henon3dMap 0 (-1.4) (-0.3) ![φ uv 0, φ uv 1, z]) =
        φ (henon2dClassic 1.4 0.3 uv)) ∧
    (∀ ξ : Fin 3 → ℝ, φ.symm (proj (henon3dMap 0 (-1.4) (-0.3) ξ)) =
        henon2dClassic 1.4 0.3 (φ.symm (proj ξ))) ∧
    (∀ (n : ℕ) (ξ : Fin 3 → ℝ), φ.symm (proj ((henon3dMap 0 (-1.4) (-0.3))^[n] ξ)) =
        (henon2dClassic 1.4 0.3)^[n] (φ.symm (proj ξ))) := by
  intro φ proj
  have h1 : ∀ (uv : Fin 2 → ℝ) (z : ℝ), proj (henon3dMap 0 (-1.4) (-0.3) ![φ uv 0, φ uv 1, z]) =
      φ (henon2dClassic 1.4 0.3 uv) := fun uv z ↦ by
    ext i; fin_cases i <;> · dsimp [proj, φ]; simp only [henon3dMap_apply, henon2dClassic_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring
  have h2 : Function.Semiconj (fun ξ ↦ φ.symm (proj ξ))
      (henon3dMap 0 (-1.4) (-0.3)) (henon2dClassic 1.4 0.3) := fun ξ ↦ φ.symm_apply_eq.mpr <| by
    have hinv := h1 (φ.symm (proj ξ)) (ξ 2)
    rwa [show ![φ (φ.symm (proj ξ)) 0, φ (φ.symm (proj ξ)) 1, ξ 2] = ξ by
      rw [φ.apply_symm_apply]; ext i; fin_cases i <;> simp [proj]] at hinv
  exact ⟨h1, h2, fun n ξ ↦ h2.iterate_right n ξ⟩

end Papers.arxiv_2206_07855

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06986.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Case Dynamics: Normal Forms and Escape to Infinity (Parts 1, 2(a), 2(b))

This module formalizes Proposition 1.3, parts 1, 2(a), and 2(b) of Castañeda and
Rebollo-Perdomo (`arXiv:2209.06986`, Section 4.1), where $\deg P_1 = \deg P_2 = 1$:

- **Part 1** ($\deg A_1 \le 1$, i.e. $a_{12} = 0$): affine conjugation to the cubic-trajectory
  normal form $\dot X = Y$, $\dot Y = Z$, $\dot Z = A_3$, proving that every nontrivial
  trajectory escapes to infinity in both forward and backward time.
- **Part 2 reduction** ($\deg A_1 = 2$, i.e. $a_{12} \ne 0$): affine conjugation `PhiToVmu` to
  the one-parameter normal form `Vmu μ` given by $\dot X = Y$, $\dot Y = Z$, $\dot Z = Y^2 + \mu$
  with first integral `Hmu μ` given by $-\mu Y + Z^2/2 - Y^3/3$.
- **Part 2(a)** ($\mu > 0$): every trajectory escapes to infinity in both forward and backward
  time.
- **Part 2(b)** ($\mu = 0$): existence and uniqueness of the closed, flow-invariant cuspidal
  cylinder `cuspidalSurface`, sharpness (every trajectory on the surface stays bounded in at
  least one time direction), and escape to infinity in both time directions for every trajectory
  outside the surface.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2209_06986

open Polynomial Filter Topology Set Real
open scoped Manifold

public section

noncomputable section

/-! ### Linear Polynomial Evaluation Helper -/

/-- A degree-one real polynomial evaluates as `P.leadingCoeff * x + P.coeff 0`. -/
theorem eval_eq_of_natDegree_eq_one {P : Polynomial ℝ} (hP : P.natDegree = 1) (x : ℝ) :
    P.eval x = P.leadingCoeff * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hP]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one]
  rw [Polynomial.leadingCoeff, hP]
  ring

private theorem const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f 0 x) : f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hcont : ContinuousOn f (Icc a b) :=
      fun x hx => (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont
      (fun x hx => hf x (Ioo_subset_Icc_self hx))
    have hnum : f b - f a = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
    linarith

/-! ### Part 1: Affine Reduction to `Vlin` and Escape of Nontrivial Trajectories -/

/-- The linear-case normal form vector field `(Y, Z, A₃)` on `ℝ³`. -/
def Vlin (A₃ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 1, q 2, A₃]

@[simp] theorem Vlin_apply_zero (A₃ : ℝ) (q : Fin 3 → ℝ) : Vlin A₃ q 0 = q 1 := by
  unfold Vlin; rfl

@[simp] theorem Vlin_apply_one (A₃ : ℝ) (q : Fin 3 → ℝ) : Vlin A₃ q 1 = q 2 := by
  unfold Vlin; rfl

@[simp] theorem Vlin_apply_two (A₃ : ℝ) (q : Fin 3 → ℝ) : Vlin A₃ q 2 = A₃ := by
  unfold Vlin; rfl

/-- The normal form vector field `Vlin A₃` is smooth of arbitrary order. -/
theorem contDiff_Vlin {n : WithTop ℕ∞} (A₃ : ℝ) : ContDiff ℝ n (Vlin A₃) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  · exact contDiff_const

private def phiLin₁Fun (S : NilpotentVectorField) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 / (S.p₁ * S.p₂), S.P₁.eval (q 1) / (S.p₁ * S.p₂), S.P₂.eval (q 2) / S.p₂]

private def phiLin₁InvFun (S : NilpotentVectorField) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![S.p₁ * S.p₂ * r 0, (S.p₁ * S.p₂ * r 1 - S.P₁.coeff 0) / S.p₁,
    (S.p₂ * r 2 - S.P₂.coeff 0) / S.p₂]

/-- Affine homeomorphism conjugating `S.Ftilde` to `Vlin S.A₃` when `deg P₁ = deg P₂ = 1`. -/
def PhiLin₁ (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) :
    (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := phiLin₁Fun S
  invFun := phiLin₁InvFun S
  left_inv q := by
    have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
    have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
    ext i
    fin_cases i
    · change S.p₁ * S.p₂ * (q 0 / (S.p₁ * S.p₂)) = q 0; field_simp
    · change (S.p₁ * S.p₂ * (S.P₁.eval (q 1) / (S.p₁ * S.p₂)) - S.P₁.coeff 0) / S.p₁ = q 1
      rw [eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]; field_simp; ring
    · change (S.p₂ * (S.P₂.eval (q 2) / S.p₂) - S.P₂.coeff 0) / S.p₂ = q 2
      rw [eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]; field_simp; ring
  right_inv r := by
    have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
    have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
    ext i
    fin_cases i
    · change (S.p₁ * S.p₂ * r 0) / (S.p₁ * S.p₂) = r 0; field_simp
    · change S.P₁.eval ((S.p₁ * S.p₂ * r 1 - S.P₁.coeff 0) / S.p₁) / (S.p₁ * S.p₂) = r 1
      rw [eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]; field_simp; ring
    · change S.P₂.eval ((S.p₂ * r 2 - S.P₂.coeff 0) / S.p₂) / S.p₂ = r 2
      rw [eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]; field_simp; ring
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).div_const _
    · change Continuous fun q : Fin 3 → ℝ => S.P₁.eval (q 1) / (S.p₁ * S.p₂)
      have h : (fun q : Fin 3 → ℝ => S.P₁.eval (q 1) / (S.p₁ * S.p₂)) =
          fun q => (S.p₁ * q 1 + S.P₁.coeff 0) / (S.p₁ * S.p₂) := by
        funext q; rw [eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]
      rw [h]
      exact ((continuous_const.mul (continuous_apply 1)).add continuous_const).div_const _
    · change Continuous fun q : Fin 3 → ℝ => S.P₂.eval (q 2) / S.p₂
      have h : (fun q : Fin 3 → ℝ => S.P₂.eval (q 2) / S.p₂) =
          fun q => (S.p₂ * q 2 + S.P₂.coeff 0) / S.p₂ := by
        funext q; rw [eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]
      rw [h]
      exact ((continuous_const.mul (continuous_apply 2)).add continuous_const).div_const _
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (continuous_apply 0)
    · exact ((continuous_const.mul (continuous_apply 1)).sub continuous_const).div_const _
    · exact ((continuous_const.mul (continuous_apply 2)).sub continuous_const).div_const _

@[simp] theorem PhiLin₁_apply_zero (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (q : Fin 3 → ℝ) :
    PhiLin₁ S hd₁ hd₂ q 0 = q 0 / (S.p₁ * S.p₂) := by
  unfold PhiLin₁ phiLin₁Fun; rfl

@[simp] theorem PhiLin₁_apply_one (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (q : Fin 3 → ℝ) :
    PhiLin₁ S hd₁ hd₂ q 1 = S.P₁.eval (q 1) / (S.p₁ * S.p₂) := by
  unfold PhiLin₁ phiLin₁Fun; rfl

@[simp] theorem PhiLin₁_apply_two (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (q : Fin 3 → ℝ) :
    PhiLin₁ S hd₁ hd₂ q 2 = S.P₂.eval (q 2) / S.p₂ := by
  unfold PhiLin₁ phiLin₁Fun; rfl

private theorem hasDerivAt_PhiLin₁_comp (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree ≤ 1)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ (S.Ftilde (γ t)) t) :
    HasDerivAt (fun s => PhiLin₁ S hd₁ hd₂ (γ s))
      (Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (γ t))) t := by
  have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
  have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
  have ha₁₂ : S.a₁₂ = 0 := S.natDegree_A₁_le_one_iff.mp hA₁
  rw [hasDerivAt_pi] at hγ ⊢
  intro i
  have h0 : HasDerivAt (fun s => γ s 0) (S.P₁.eval (γ t 1)) t := by simpa using hγ 0
  have h1 : HasDerivAt (fun s => γ s 1) (S.P₂.eval (γ t 2)) t := by simpa using hγ 1
  have h2 : HasDerivAt (fun s => γ s 2) S.A₃ t := by simpa [ha₁₂] using hγ 2
  fin_cases i
  · simpa [PhiLin₁_apply_zero, PhiLin₁_apply_one, Vlin_apply_zero] using
      h0.div_const (S.p₁ * S.p₂)
  · change HasDerivAt (fun s => PhiLin₁ S hd₁ hd₂ (γ s) 1)
      (Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (γ t)) 1) t
    have heq : (fun s => PhiLin₁ S hd₁ hd₂ (γ s) 1) =
        fun s => (S.p₁ * γ s 1 + S.P₁.coeff 0) / (S.p₁ * S.p₂) := by
      funext s; rw [PhiLin₁_apply_one, eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]
    rw [heq]
    convert ((h1.const_mul S.p₁).add_const (S.P₁.coeff 0)).div_const (S.p₁ * S.p₂) using 1
    simp only [Vlin_apply_one, PhiLin₁_apply_two]; field_simp
  · change HasDerivAt (fun s => PhiLin₁ S hd₁ hd₂ (γ s) 2)
      (Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (γ t)) 2) t
    have heq : (fun s => PhiLin₁ S hd₁ hd₂ (γ s) 2) =
        fun s => (S.p₂ * γ s 2 + S.P₂.coeff 0) / S.p₂ := by
      funext s; rw [PhiLin₁_apply_two, eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]
    rw [heq]
    convert ((h2.const_mul S.p₂).add_const (S.P₂.coeff 0)).div_const S.p₂ using 1
    simp only [Vlin_apply_two]; field_simp

private theorem hasDerivAt_PhiLin₁_symm_comp (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree ≤ 1)
    {η : ℝ → Fin 3 → ℝ} {t : ℝ} (hη : HasDerivAt η (Vlin S.A₃ (η t)) t) :
    HasDerivAt (fun s => (PhiLin₁ S hd₁ hd₂).symm (η s))
      (S.Ftilde ((PhiLin₁ S hd₁ hd₂).symm (η t))) t := by
  have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
  have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
  have ha₁₂ : S.a₁₂ = 0 := S.natDegree_A₁_le_one_iff.mp hA₁
  rw [hasDerivAt_pi] at hη ⊢
  intro i
  have h0 : HasDerivAt (fun s => η s 0) (η t 1) t := hη 0
  have h1 : HasDerivAt (fun s => η s 1) (η t 2) t := hη 1
  have h2 : HasDerivAt (fun s => η s 2) S.A₃ t := hη 2
  have hP1 : S.P₁.eval ((PhiLin₁ S hd₁ hd₂).symm (η t) 1) = S.p₁ * S.p₂ * η t 1 := by
    have := congrArg (fun v : Fin 3 → ℝ => v 1) ((PhiLin₁ S hd₁ hd₂).apply_symm_apply (η t))
    rw [PhiLin₁_apply_one] at this
    calc
      S.P₁.eval ((PhiLin₁ S hd₁ hd₂).symm (η t) 1)
          = (S.p₁ * S.p₂) * (S.P₁.eval ((PhiLin₁ S hd₁ hd₂).symm (η t) 1) / (S.p₁ * S.p₂)) := by
            field_simp
      _ = S.p₁ * S.p₂ * η t 1 := by rw [this]
  have hP2 : S.P₂.eval ((PhiLin₁ S hd₁ hd₂).symm (η t) 2) = S.p₂ * η t 2 := by
    have := congrArg (fun v : Fin 3 → ℝ => v 2) ((PhiLin₁ S hd₁ hd₂).apply_symm_apply (η t))
    rw [PhiLin₁_apply_two] at this
    calc
      S.P₂.eval ((PhiLin₁ S hd₁ hd₂).symm (η t) 2)
          = S.p₂ * (S.P₂.eval ((PhiLin₁ S hd₁ hd₂).symm (η t) 2) / S.p₂) := by field_simp
      _ = S.p₂ * η t 2 := by rw [this]
  fin_cases i
  · change HasDerivAt (fun s => S.p₁ * S.p₂ * η s 0) (S.Ftilde _ 0) t
    rw [S.Ftilde_apply_zero, hP1]; exact h0.const_mul (S.p₁ * S.p₂)
  · change HasDerivAt (fun s => (S.p₁ * S.p₂ * η s 1 - S.P₁.coeff 0) / S.p₁) (S.Ftilde _ 1) t
    rw [S.Ftilde_apply_one, hP2]
    convert ((h1.const_mul (S.p₁ * S.p₂)).sub_const (S.P₁.coeff 0)).div_const S.p₁ using 1
    field_simp
  · change HasDerivAt (fun s => (S.p₂ * η s 2 - S.P₂.coeff 0) / S.p₂) (S.Ftilde _ 2) t
    rw [S.Ftilde_apply_two, ha₁₂]
    convert ((h2.const_mul S.p₂).sub_const (S.P₂.coeff 0)).div_const S.p₂ using 1
    field_simp; ring

private def vlinTraj (A₃ : ℝ) (q₀ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![A₃ / 6 * t ^ 3 + q₀ 2 / 2 * t ^ 2 + q₀ 1 * t + q₀ 0,
    A₃ / 2 * t ^ 2 + q₀ 2 * t + q₀ 1,
    A₃ * t + q₀ 2]

private theorem vlinTraj_zero (A₃ : ℝ) (q₀ : Fin 3 → ℝ) : vlinTraj A₃ q₀ 0 = q₀ := by
  ext i; fin_cases i <;> simp [vlinTraj]

private theorem hasDerivAt_vlinTraj (A₃ : ℝ) (q₀ : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (vlinTraj A₃ q₀) (Vlin A₃ (vlinTraj A₃ q₀ t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s => A₃ / 6 * s ^ 3 + q₀ 2 / 2 * s ^ 2 + q₀ 1 * s + q₀ 0)
      (A₃ / 2 * t ^ 2 + q₀ 2 * t + q₀ 1) t
    have h3 := (hasDerivAt_pow 3 t).const_mul (A₃ / 6)
    have h2 := (hasDerivAt_pow 2 t).const_mul (q₀ 2 / 2)
    have h1 := (hasDerivAt_id' t).const_mul (q₀ 1)
    convert ((h3.fun_add h2).fun_add h1).add_const (q₀ 0) using 1
    norm_num; ring
  · change HasDerivAt (fun s => A₃ / 2 * s ^ 2 + q₀ 2 * s + q₀ 1) (A₃ * t + q₀ 2) t
    have h2 := (hasDerivAt_pow 2 t).const_mul (A₃ / 2)
    have h1 := (hasDerivAt_id' t).const_mul (q₀ 2)
    convert (h2.fun_add h1).add_const (q₀ 1) using 1
    norm_num; ring
  · change HasDerivAt (fun s => A₃ * s + q₀ 2) A₃ t
    convert ((hasDerivAt_id' t).const_mul A₃).add_const (q₀ 2) using 1
    ring

private theorem escapesToInfinityBoth_of_linear_coord {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {q₀ : Fin 3 → ℝ} (hI : maxInterval v q₀ = univ)
    (i : Fin 3) (a b : ℝ) (ha : a ≠ 0)
    (hcoord : ∀ t, maxTrajectory v q₀ t i = a * t + b) :
    EscapesToInfinityBoth v q₀ := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hnorm : ∀ t, |a| * |t| - |b| ≤ ‖maxTrajectory v q₀ t‖ := fun t => by
    have h1 : |a * t + b| ≤ ‖maxTrajectory v q₀ t‖ := by
      rw [← hcoord t, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (maxTrajectory v q₀ t) i
    have h2 : |a * t| - |b| ≤ |a * t + b| := by
      have := abs_sub_abs_le_abs_sub (a * t) (-b)
      simpa [sub_neg_eq_add, abs_neg] using this
    rw [abs_mul] at h2; linarith
  rw [escapesToInfinityBoth_iff, escapesToInfinityForward_iff, escapesToInfinityBackward_iff]
  constructor
  · intro R
    refine ⟨(max R 0 + |b|) / |a|, by simp [hI], fun t _ ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    have hmul : max R 0 + |b| ≤ |a| * t := (div_le_iff₀' ha_pos).mp ht
    have hge : max R 0 ≤ |a| * |t| - |b| := by rw [abs_of_nonneg ht0]; linarith
    exact le_trans (le_max_left R 0) (le_trans hge (hnorm t))
  · intro R
    refine ⟨-((max R 0 + |b|) / |a|), by simp [hI], fun t _ ht => ?_⟩
    have h0 : 0 ≤ (max R 0 + |b|) / |a| := by positivity
    have ht0 : t ≤ 0 := by linarith
    have hmul : max R 0 + |b| ≤ |a| * (-t) := (div_le_iff₀' ha_pos).mp (by linarith)
    have hge : max R 0 ≤ |a| * |t| - |b| := by rw [abs_of_nonpos ht0]; linarith
    exact le_trans (le_max_left R 0) (le_trans hge (hnorm t))

private theorem escapesToInfinityBoth_Vlin_of_ne_zero {A₃ : ℝ} {q₀ : Fin 3 → ℝ}
    (hnon : Vlin A₃ q₀ ≠ 0) : EscapesToInfinityBoth (Vlin A₃) q₀ := by
  have hI : maxInterval (Vlin A₃) q₀ = univ :=
    maxInterval_eq_univ_of_global (vlinTraj_zero A₃ q₀) (hasDerivAt_vlinTraj A₃ q₀)
  have hT : ∀ t, maxTrajectory (Vlin A₃) q₀ t = vlinTraj A₃ q₀ t := fun t => by
    have := maxTrajectory_eq_of_global (contDiff_Vlin A₃) (hasDerivAt_vlinTraj A₃ q₀) t
    rwa [vlinTraj_zero] at this
  by_cases hA : A₃ ≠ 0
  · exact escapesToInfinityBoth_of_linear_coord hI 2 A₃ (q₀ 2) hA fun t => by
      simp [hT, vlinTraj]
  · push Not at hA
    by_cases h2 : q₀ 2 ≠ 0
    · exact escapesToInfinityBoth_of_linear_coord hI 1 (q₀ 2) (q₀ 1) h2 fun t => by
        rw [hT, vlinTraj, hA]; simp
    · push Not at h2
      have h1 : q₀ 1 ≠ 0 := by
        intro h1; apply hnon; ext i; fin_cases i <;> simp [hA, h2, h1]
      exact escapesToInfinityBoth_of_linear_coord hI 0 (q₀ 1) (q₀ 0) h1 fun t => by
        rw [hT, vlinTraj, hA, h2]; simp

private theorem F_eq_zero_iff_Vlin_eq_zero (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree ≤ 1)
    (p : Fin 3 → ℝ) :
    S.F p = 0 ↔ Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) = 0 := by
  have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
  have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
  have ha₁₂ : S.a₁₂ = 0 := S.natDegree_A₁_le_one_iff.mp hA₁
  have hF1 : S.F₁ (p 0) (p 1) = S.P₁.eval (S.PsiInv p 1) := by
    rw [S.F₁_def, S.PsiInv_apply_one, S.eval_A₁]
  have hF2 : S.F₂ (p 0) (p 1) (p 2) =
      S.P₂.eval (S.PsiInv p 2) - (S.a₁₁ + 2 * S.a₁₂ * p 0) * S.P₁.eval (S.PsiInv p 1) := by
    rw [S.F₂_def, S.PsiInv_apply_two, S.eval_A₂, hF1]
  have hF3 : S.F₃ (p 0) (p 1) =
      -(S.a₂₁ / S.denom) * S.P₁.eval (S.PsiInv p 1) + S.A₃ := by
    rw [S.F₃_def, ha₁₂, hF1]; ring
  constructor
  · intro h
    have h0 : S.F p 0 = 0 := congrFun h 0
    have h1 : S.F p 1 = 0 := congrFun h 1
    have h2 : S.F p 2 = 0 := congrFun h 2
    rw [S.F_apply_zero, hF1] at h0
    rw [S.F_apply_one, hF2, h0] at h1
    rw [S.F_apply_two, hF3, h0] at h2
    have hP2 : S.P₂.eval (S.PsiInv p 2) = 0 := by linarith
    have hA3 : S.A₃ = 0 := by linarith
    ext i
    fin_cases i
    · change Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) 0 = 0
      rw [Vlin_apply_zero, PhiLin₁_apply_one, h0, zero_div]
    · change Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) 1 = 0
      rw [Vlin_apply_one, PhiLin₁_apply_two, hP2, zero_div]
    · change Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) 2 = 0
      rw [Vlin_apply_two, hA3]
  · intro h
    have h0 : Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) 0 = 0 := congrFun h 0
    have h1 : Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) 1 = 0 := congrFun h 1
    have h2 : Vlin S.A₃ (PhiLin₁ S hd₁ hd₂ (S.PsiInv p)) 2 = 0 := congrFun h 2
    simp only [Vlin_apply_zero, PhiLin₁_apply_one, div_eq_zero_iff, mul_eq_zero,
      hp₁, hp₂, or_self, or_false] at h0
    simp only [Vlin_apply_one, PhiLin₁_apply_two, div_eq_zero_iff, hp₂, or_false] at h1
    simp only [Vlin_apply_two] at h2
    ext i
    fin_cases i
    · change S.F p 0 = 0; rw [S.F_apply_zero, hF1, h0]
    · change S.F p 1 = 0; rw [S.F_apply_one, hF2, h0, h1]; ring
    · change S.F p 2 = 0; rw [S.F_apply_two, hF3, h0, h2]; ring

/-- When `deg P₁ = deg P₂ = 1` and `deg A₁ ≤ 1`, every nontrivial trajectory of `S.F` escapes to
infinity in both forward and backward time. -/
theorem prop_1_3_part1 (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree ≤ 1)
    (p : Fin 3 → ℝ) (hnon : S.F p ≠ 0) :
    EscapesToInfinityBoth S.F p := by
  let Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := S.PsiHomeomorph.symm.trans (PhiLin₁ S hd₁ hd₂)
  have hΦ_eq : ∀ x, Φ x = PhiLin₁ S hd₁ hd₂ (S.PsiInv x) := fun x => by
    simp [Φ]
  have hΦinv_eq : ∀ y, Φ.symm y = S.Psi ((PhiLin₁ S hd₁ hd₂).symm y) := fun y => by
    simp [Φ]
  have hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (S.F (γ t)) t →
      HasDerivAt (fun s => Φ (γ s)) (Vlin S.A₃ (Φ (γ t))) t := fun γ t hγ => by
    simpa only [hΦ_eq] using hasDerivAt_PhiLin₁_comp S hd₁ hd₂ hA₁ (S.hasDerivAt_PsiInv_comp hγ)
  have hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (Vlin S.A₃ (η t)) t →
      HasDerivAt (fun s => Φ.symm (η s)) (S.F (Φ.symm (η t))) t := fun η t hη => by
    simpa only [hΦinv_eq] using
      S.hasDerivAt_Psi_comp (hasDerivAt_PhiLin₁_symm_comp S hd₁ hd₂ hA₁ hη)
  rw [escapesToInfinityBoth_iff_of_diffeo (contDiff_Vlin S.A₃) Φ hΦ hΦinv p]
  apply escapesToInfinityBoth_Vlin_of_ne_zero
  intro hzero
  rw [hΦ_eq] at hzero
  exact hnon ((F_eq_zero_iff_Vlin_eq_zero S hd₁ hd₂ hA₁ p).mpr hzero)

/-! ### Part 2: Affine Reduction to the One-Parameter Normal Form `Vmu` -/

/-- The one-parameter reduced vector field `(Y, Z, Y² + μ)` on `ℝ³`. -/
def Vmu (μ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 1, q 2, (q 1) ^ 2 + μ]

@[simp] theorem Vmu_apply_zero (μ : ℝ) (q : Fin 3 → ℝ) : Vmu μ q 0 = q 1 := by
  unfold Vmu; rfl

@[simp] theorem Vmu_apply_one (μ : ℝ) (q : Fin 3 → ℝ) : Vmu μ q 1 = q 2 := by
  unfold Vmu; rfl

@[simp] theorem Vmu_apply_two (μ : ℝ) (q : Fin 3 → ℝ) : Vmu μ q 2 = (q 1) ^ 2 + μ := by
  unfold Vmu; rfl

/-- The polynomial first integral `H_μ(X, Y, Z) = -μ Y + Z² / 2 - Y³ / 3` of `Vmu μ`. -/
def Hmu (μ : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  -μ * q 1 + (q 2) ^ 2 / 2 - (q 1) ^ 3 / 3

theorem Hmu_def (μ : ℝ) (q : Fin 3 → ℝ) :
    Hmu μ q = -μ * q 1 + (q 2) ^ 2 / 2 - (q 1) ^ 3 / 3 := by
  unfold Hmu; rfl

/-- The reduced vector field `Vmu μ` is smooth of arbitrary order. -/
theorem contDiff_Vmu {n : WithTop ℕ∞} (μ : ℝ) : ContDiff ℝ n (Vmu μ) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).pow 2).add contDiff_const

/-- The function `Hmu μ` is continuous on `ℝ³`. -/
theorem continuous_Hmu (μ : ℝ) : Continuous (Hmu μ) := by
  have heq : Hmu μ = fun q : Fin 3 → ℝ => -μ * q 1 + (q 2) ^ 2 / 2 - (q 1) ^ 3 / 3 := by
    funext q; exact Hmu_def μ q
  rw [heq]
  exact ((continuous_const.mul (continuous_apply 1)).add
    (((continuous_apply 2).pow 2).div_const 2)).sub
    (((continuous_apply 1).pow 3).div_const 3)

private theorem hasDerivAt_Hmu_along_Vmu (μ : ℝ) {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (Vmu μ (γ t)) t) :
    HasDerivAt (fun s => Hmu μ (γ s)) 0 t := by
  rw [hasDerivAt_pi] at hγ
  have h1 : HasDerivAt (fun s => γ s 1) (γ t 2) t := hγ 1
  have h2 : HasDerivAt (fun s => γ s 2) ((γ t 1) ^ 2 + μ) t := hγ 2
  have heq : (fun s => Hmu μ (γ s)) =
      fun s => -μ * γ s 1 + (γ s 2) ^ 2 / 2 - (γ s 1) ^ 3 / 3 := by
    funext s; exact Hmu_def μ (γ s)
  rw [heq]
  have hd1 := h1.const_mul (-μ)
  have hd2 := (h2.pow 2).div_const 2
  have hd3 := (h1.pow 3).div_const 3
  convert (hd1.add hd2).sub hd3 using 1; ring

/-- `Hmu μ` is constant along every maximal trajectory of `Vmu μ`. -/
theorem Hmu_const_along_maxTrajectory (μ : ℝ) (q : Fin 3 → ℝ) {t : ℝ}
    (ht : t ∈ maxInterval (Vmu μ) q) :
    Hmu μ (maxTrajectory (Vmu μ) q t) = Hmu μ q := by
  set f : ℝ → ℝ := fun s => Hmu μ (maxTrajectory (Vmu μ) q s)
  have hf : ∀ s ∈ maxInterval (Vmu μ) q, HasDerivAt f 0 s := fun s hs =>
    hasDerivAt_Hmu_along_Vmu μ (hasDerivAt_maxTrajectory (contDiff_Vmu μ) q hs)
  have h0 : (0 : ℝ) ∈ maxInterval (Vmu μ) q := zero_mem_maxInterval (contDiff_Vmu μ) q
  have h0v : f 0 = Hmu μ q := by simp [f]
  rcases le_total t 0 with hle | hle
  · have := const_on_Icc_of_hasDerivAt_zero hle fun s hs =>
      hf s ((ordConnected_maxInterval (Vmu μ) q).out ht h0 hs)
    linarith [h0v]
  · have := const_on_Icc_of_hasDerivAt_zero hle fun s hs =>
      hf s ((ordConnected_maxInterval (Vmu μ) q).out h0 ht hs)
    linarith [h0v]

private def phiLin₂Fun (S : NilpotentVectorField) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![S.a₁₂ * S.p₁ * q 0, S.a₁₂ * S.p₁ * S.P₁.eval (q 1), S.a₁₂ * S.p₁ ^ 2 * S.P₂.eval (q 2)]

private def phiLin₂InvFun (S : NilpotentVectorField) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![r 0 / (S.a₁₂ * S.p₁),
    (r 1 / (S.a₁₂ * S.p₁) - S.P₁.coeff 0) / S.p₁,
    (r 2 / (S.a₁₂ * S.p₁ ^ 2) - S.P₂.coeff 0) / S.p₂]

/-- Affine homeomorphism conjugating `S.Ftilde` to `Vmu S.mu` when `deg P₁ = deg P₂ = 1` and
`deg A₁ = 2`. -/
def PhiLin₂ (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2) :
    (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := phiLin₂Fun S
  invFun := phiLin₂InvFun S
  left_inv q := by
    have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
    have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
    have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
    ext i
    fin_cases i
    · change S.a₁₂ * S.p₁ * q 0 / (S.a₁₂ * S.p₁) = q 0; field_simp
    · change (S.a₁₂ * S.p₁ * S.P₁.eval (q 1) / (S.a₁₂ * S.p₁) - S.P₁.coeff 0) / S.p₁ = q 1
      rw [eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]; field_simp; ring
    · change (S.a₁₂ * S.p₁ ^ 2 * S.P₂.eval (q 2) / (S.a₁₂ * S.p₁ ^ 2) - S.P₂.coeff 0) / S.p₂ = q 2
      rw [eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]; field_simp; ring
  right_inv r := by
    have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
    have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
    have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
    ext i
    fin_cases i
    · change S.a₁₂ * S.p₁ * (r 0 / (S.a₁₂ * S.p₁)) = r 0; field_simp
    · change S.a₁₂ * S.p₁ * S.P₁.eval ((r 1 / (S.a₁₂ * S.p₁) - S.P₁.coeff 0) / S.p₁) = r 1
      rw [eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]; field_simp; ring
    · change S.a₁₂ * S.p₁ ^ 2 *
        S.P₂.eval ((r 2 / (S.a₁₂ * S.p₁ ^ 2) - S.P₂.coeff 0) / S.p₂) = r 2
      rw [eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]; field_simp; ring
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (continuous_apply 0)
    · change Continuous fun q : Fin 3 → ℝ => S.a₁₂ * S.p₁ * S.P₁.eval (q 1)
      have h : (fun q : Fin 3 → ℝ => S.a₁₂ * S.p₁ * S.P₁.eval (q 1)) =
          fun q => S.a₁₂ * S.p₁ * (S.p₁ * q 1 + S.P₁.coeff 0) := by
        funext q; rw [eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]
      rw [h]
      exact continuous_const.mul ((continuous_const.mul (continuous_apply 1)).add continuous_const)
    · change Continuous fun q : Fin 3 → ℝ => S.a₁₂ * S.p₁ ^ 2 * S.P₂.eval (q 2)
      have h : (fun q : Fin 3 → ℝ => S.a₁₂ * S.p₁ ^ 2 * S.P₂.eval (q 2)) =
          fun q => S.a₁₂ * S.p₁ ^ 2 * (S.p₂ * q 2 + S.P₂.coeff 0) := by
        funext q; rw [eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]
      rw [h]
      exact continuous_const.mul ((continuous_const.mul (continuous_apply 2)).add continuous_const)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply 0).div_const _
    · exact (((continuous_apply 1).div_const _).sub continuous_const).div_const _
    · exact (((continuous_apply 2).div_const _).sub continuous_const).div_const _

@[simp] theorem PhiLin₂_apply_zero (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (q : Fin 3 → ℝ) :
    PhiLin₂ S hd₁ hd₂ hA₁ q 0 = S.a₁₂ * S.p₁ * q 0 := by
  unfold PhiLin₂ phiLin₂Fun; rfl

@[simp] theorem PhiLin₂_apply_one (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (q : Fin 3 → ℝ) :
    PhiLin₂ S hd₁ hd₂ hA₁ q 1 = S.a₁₂ * S.p₁ * S.P₁.eval (q 1) := by
  unfold PhiLin₂ phiLin₂Fun; rfl

@[simp] theorem PhiLin₂_apply_two (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (q : Fin 3 → ℝ) :
    PhiLin₂ S hd₁ hd₂ hA₁ q 2 = S.a₁₂ * S.p₁ ^ 2 * S.P₂.eval (q 2) := by
  unfold PhiLin₂ phiLin₂Fun; rfl

/-- Polynomial homeomorphism conjugating `S.F` directly to `Vmu S.mu` when `deg P₁ = deg P₂ = 1`
and `deg A₁ = 2`. -/
def PhiToVmu (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2) :
    (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
  S.PsiHomeomorph.symm.trans (PhiLin₂ S hd₁ hd₂ hA₁)

@[simp] theorem PhiToVmu_apply (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (p : Fin 3 → ℝ) :
    PhiToVmu S hd₁ hd₂ hA₁ p = PhiLin₂ S hd₁ hd₂ hA₁ (S.PsiInv p) := by
  unfold PhiToVmu; simp

@[simp] theorem PhiToVmu_symm_apply (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (r : Fin 3 → ℝ) :
    (PhiToVmu S hd₁ hd₂ hA₁).symm r = S.Psi ((PhiLin₂ S hd₁ hd₂ hA₁).symm r) := by
  unfold PhiToVmu; simp

private theorem denom_eq_p₂ (S : NilpotentVectorField) (hd₂ : S.P₂.natDegree = 1) :
    S.denom = S.p₂ := by
  rw [S.denom_eq, S.d₂_eq, hd₂]; simp

private theorem hasDerivAt_PhiLin₂_comp (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ (S.Ftilde (γ t)) t) :
    HasDerivAt (fun s => PhiLin₂ S hd₁ hd₂ hA₁ (γ s))
      (Vmu S.mu (PhiLin₂ S hd₁ hd₂ hA₁ (γ t))) t := by
  have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
  have hden : S.denom = S.p₂ := denom_eq_p₂ S hd₂
  rw [hasDerivAt_pi] at hγ ⊢
  intro i
  have h0 : HasDerivAt (fun s => γ s 0) (S.P₁.eval (γ t 1)) t := by simpa using hγ 0
  have h1 : HasDerivAt (fun s => γ s 1) (S.P₂.eval (γ t 2)) t := by simpa using hγ 1
  have h2 : HasDerivAt (fun s => γ s 2)
      (S.a₁₂ / S.p₂ * (S.P₁.eval (γ t 1)) ^ 2 + S.A₃) t := by
    have := hγ 2; rwa [S.Ftilde_apply_two, hden] at this
  fin_cases i
  · simpa [PhiLin₂_apply_zero, PhiLin₂_apply_one, Vmu_apply_zero] using
      h0.const_mul (S.a₁₂ * S.p₁)
  · change HasDerivAt (fun s => PhiLin₂ S hd₁ hd₂ hA₁ (γ s) 1)
      (Vmu S.mu (PhiLin₂ S hd₁ hd₂ hA₁ (γ t)) 1) t
    have heq : (fun s => PhiLin₂ S hd₁ hd₂ hA₁ (γ s) 1) =
        fun s => S.a₁₂ * S.p₁ * (S.p₁ * γ s 1 + S.P₁.coeff 0) := by
      funext s; rw [PhiLin₂_apply_one, eval_eq_of_natDegree_eq_one hd₁, ← S.p₁_eq]
    rw [heq]
    convert ((h1.const_mul S.p₁).add_const (S.P₁.coeff 0)).const_mul (S.a₁₂ * S.p₁) using 1
    simp only [Vmu_apply_one, PhiLin₂_apply_two]; ring
  · change HasDerivAt (fun s => PhiLin₂ S hd₁ hd₂ hA₁ (γ s) 2)
      (Vmu S.mu (PhiLin₂ S hd₁ hd₂ hA₁ (γ t)) 2) t
    have heq : (fun s => PhiLin₂ S hd₁ hd₂ hA₁ (γ s) 2) =
        fun s => S.a₁₂ * S.p₁ ^ 2 * (S.p₂ * γ s 2 + S.P₂.coeff 0) := by
      funext s; rw [PhiLin₂_apply_two, eval_eq_of_natDegree_eq_one hd₂, ← S.p₂_eq]
    rw [heq]
    convert ((h2.const_mul S.p₂).add_const (S.P₂.coeff 0)).const_mul (S.a₁₂ * S.p₁ ^ 2) using 1
    simp only [Vmu_apply_two, PhiLin₂_apply_one, S.mu_eq]; field_simp

private theorem hasDerivAt_PhiLin₂_symm_comp (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    {η : ℝ → Fin 3 → ℝ} {t : ℝ} (hη : HasDerivAt η (Vmu S.mu (η t)) t) :
    HasDerivAt (fun s => (PhiLin₂ S hd₁ hd₂ hA₁).symm (η s))
      (S.Ftilde ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t))) t := by
  have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
  have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
  have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
  have hden : S.denom = S.p₂ := denom_eq_p₂ S hd₂
  rw [hasDerivAt_pi] at hη ⊢
  intro i
  have h0 : HasDerivAt (fun s => η s 0) (η t 1) t := hη 0
  have h1 : HasDerivAt (fun s => η s 1) (η t 2) t := hη 1
  have h2 : HasDerivAt (fun s => η s 2) ((η t 1) ^ 2 + S.mu) t := hη 2
  have hP1 : S.P₁.eval ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t) 1) = η t 1 / (S.a₁₂ * S.p₁) := by
    have := congrArg (fun v : Fin 3 → ℝ => v 1)
      ((PhiLin₂ S hd₁ hd₂ hA₁).apply_symm_apply (η t))
    rw [PhiLin₂_apply_one] at this
    calc
      S.P₁.eval ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t) 1)
          = (S.a₁₂ * S.p₁ * S.P₁.eval ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t) 1)) /
              (S.a₁₂ * S.p₁) := by field_simp
      _ = η t 1 / (S.a₁₂ * S.p₁) := by rw [this]
  have hP2 : S.P₂.eval ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t) 2) = η t 2 / (S.a₁₂ * S.p₁ ^ 2) := by
    have := congrArg (fun v : Fin 3 → ℝ => v 2)
      ((PhiLin₂ S hd₁ hd₂ hA₁).apply_symm_apply (η t))
    rw [PhiLin₂_apply_two] at this
    calc
      S.P₂.eval ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t) 2)
          = (S.a₁₂ * S.p₁ ^ 2 * S.P₂.eval ((PhiLin₂ S hd₁ hd₂ hA₁).symm (η t) 2)) /
              (S.a₁₂ * S.p₁ ^ 2) := by field_simp
      _ = η t 2 / (S.a₁₂ * S.p₁ ^ 2) := by rw [this]
  fin_cases i
  · change HasDerivAt (fun s => η s 0 / (S.a₁₂ * S.p₁)) (S.Ftilde _ 0) t
    rw [S.Ftilde_apply_zero, hP1]; exact h0.div_const (S.a₁₂ * S.p₁)
  · change HasDerivAt (fun s => (η s 1 / (S.a₁₂ * S.p₁) - S.P₁.coeff 0) / S.p₁)
      (S.Ftilde _ 1) t
    rw [S.Ftilde_apply_one, hP2]
    convert ((h1.div_const (S.a₁₂ * S.p₁)).sub_const (S.P₁.coeff 0)).div_const S.p₁ using 1
    field_simp
  · change HasDerivAt (fun s => (η s 2 / (S.a₁₂ * S.p₁ ^ 2) - S.P₂.coeff 0) / S.p₂)
      (S.Ftilde _ 2) t
    rw [S.Ftilde_apply_two, hden, hP1]
    convert ((h2.div_const (S.a₁₂ * S.p₁ ^ 2)).sub_const (S.P₂.coeff 0)).div_const S.p₂ using 1
    rw [S.mu_eq]; field_simp

/-- Forward ODE conjugacy: `PhiToVmu` sends trajectories of `S.F` to trajectories of `Vmu S.mu`. -/
theorem hasDerivAt_PhiToVmu_comp (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ (S.F (γ t)) t) :
    HasDerivAt (fun s => PhiToVmu S hd₁ hd₂ hA₁ (γ s))
      (Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ (γ t))) t := by
  simpa only [PhiToVmu_apply] using
    hasDerivAt_PhiLin₂_comp S hd₁ hd₂ hA₁ (S.hasDerivAt_PsiInv_comp hγ)

/-- Inverse ODE conjugacy: `(PhiToVmu).symm` sends trajectories of `Vmu S.mu` to trajectories of
`S.F`. -/
theorem hasDerivAt_PhiToVmu_symm_comp (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    {η : ℝ → Fin 3 → ℝ} {t : ℝ} (hη : HasDerivAt η (Vmu S.mu (η t)) t) :
    HasDerivAt (fun s => (PhiToVmu S hd₁ hd₂ hA₁).symm (η s))
      (S.F ((PhiToVmu S hd₁ hd₂ hA₁).symm (η t))) t := by
  simpa only [PhiToVmu_symm_apply] using
    S.hasDerivAt_Psi_comp (hasDerivAt_PhiLin₂_symm_comp S hd₁ hd₂ hA₁ hη)

/-- Maximal intervals of `Vmu S.mu` and `S.F` coincide under `PhiToVmu`. -/
theorem maxInterval_Vmu_eq_F (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (p : Fin 3 → ℝ) :
    maxInterval (Vmu S.mu) (PhiToVmu S hd₁ hd₂ hA₁ p) = maxInterval S.F p :=
  maxInterval_eq_of_diffeo (PhiToVmu S hd₁ hd₂ hA₁)
    (fun _ _ h => hasDerivAt_PhiToVmu_comp S hd₁ hd₂ hA₁ h)
    (fun _ _ h => hasDerivAt_PhiToVmu_symm_comp S hd₁ hd₂ hA₁ h) p

/-- Maximal trajectories of `S.F` map to maximal trajectories of `Vmu S.mu` under `PhiToVmu`. -/
theorem maxTrajectory_PhiToVmu (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (p : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ maxInterval S.F p) :
    PhiToVmu S hd₁ hd₂ hA₁ (maxTrajectory S.F p t) =
      maxTrajectory (Vmu S.mu) (PhiToVmu S hd₁ hd₂ hA₁ p) t :=
  maxTrajectory_comp_of_diffeo (contDiff_Vmu S.mu) (PhiToVmu S hd₁ hd₂ hA₁)
    (fun _ _ h => hasDerivAt_PhiToVmu_comp S hd₁ hd₂ hA₁ h) p ht

/-- Two-sided escape to infinity for `S.F` is equivalent to two-sided escape for `Vmu S.mu`. -/
theorem escapesToInfinityBoth_F_iff_Vmu (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (p : Fin 3 → ℝ) :
    EscapesToInfinityBoth S.F p ↔ EscapesToInfinityBoth (Vmu S.mu) (PhiToVmu S hd₁ hd₂ hA₁ p) :=
  escapesToInfinityBoth_iff_of_diffeo (contDiff_Vmu S.mu) (PhiToVmu S hd₁ hd₂ hA₁)
    (fun _ _ h => hasDerivAt_PhiToVmu_comp S hd₁ hd₂ hA₁ h)
    (fun _ _ h => hasDerivAt_PhiToVmu_symm_comp S hd₁ hd₂ hA₁ h) p

/-- `PhiToVmu` preserves equilibria between `S.F` and `Vmu S.mu`. -/
theorem F_eq_zero_iff_Vmu_eq_zero (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (p : Fin 3 → ℝ) :
    S.F p = 0 ↔ Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) = 0 := by
  have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
  have hp₁ : S.p₁ ≠ 0 := S.p₁_ne_zero
  have hp₂ : S.p₂ ≠ 0 := S.p₂_ne_zero
  have hF1 : S.F₁ (p 0) (p 1) = S.P₁.eval (S.PsiInv p 1) := by
    rw [S.F₁_def, S.PsiInv_apply_one, S.eval_A₁]
  have hF2 : S.F₂ (p 0) (p 1) (p 2) =
      S.P₂.eval (S.PsiInv p 2) - (S.a₁₁ + 2 * S.a₁₂ * p 0) * S.P₁.eval (S.PsiInv p 1) := by
    rw [S.F₂_def, S.PsiInv_apply_two, S.eval_A₂, hF1]
  have hF3 : S.F₃ (p 0) (p 1) =
      S.a₁₂ / S.denom * (S.P₁.eval (S.PsiInv p 1)) ^ 2 -
        S.a₂₁ / S.denom * S.P₁.eval (S.PsiInv p 1) + S.A₃ := by
    rw [S.F₃_def, hF1]
  constructor
  · intro h
    have h0 : S.F p 0 = 0 := congrFun h 0
    have h1 : S.F p 1 = 0 := congrFun h 1
    have h2 : S.F p 2 = 0 := congrFun h 2
    rw [S.F_apply_zero, hF1] at h0
    rw [S.F_apply_one, hF2, h0] at h1
    rw [S.F_apply_two, hF3, h0] at h2
    have hP2 : S.P₂.eval (S.PsiInv p 2) = 0 := by linarith
    have hA3 : S.A₃ = 0 := by linarith
    ext i
    fin_cases i
    · change Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) 0 = 0
      rw [Vmu_apply_zero, PhiToVmu_apply, PhiLin₂_apply_one, h0, mul_zero]
    · change Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) 1 = 0
      rw [Vmu_apply_one, PhiToVmu_apply, PhiLin₂_apply_two, hP2, mul_zero]
    · change Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) 2 = 0
      rw [Vmu_apply_two, PhiToVmu_apply, PhiLin₂_apply_one, h0, S.mu_eq, hA3]; ring
  · intro h
    have h0 : Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) 0 = 0 := congrFun h 0
    have h1 : Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) 1 = 0 := congrFun h 1
    have h2 : Vmu S.mu (PhiToVmu S hd₁ hd₂ hA₁ p) 2 = 0 := congrFun h 2
    simp only [Vmu_apply_zero, PhiToVmu_apply, PhiLin₂_apply_one, mul_eq_zero, ha, hp₁,
      or_self, false_or] at h0
    simp only [Vmu_apply_one, PhiToVmu_apply, PhiLin₂_apply_two, mul_eq_zero, ha,
      pow_eq_zero_iff (by norm_num : 2 ≠ 0), hp₁, or_self, false_or] at h1
    simp only [Vmu_apply_two, PhiToVmu_apply, PhiLin₂_apply_one, h0, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, S.mu_eq, mul_eq_zero, ha, hp₂,
      pow_eq_zero_iff (by norm_num : 2 ≠ 0), hp₁, or_false] at h2
    ext i
    fin_cases i
    · change S.F p 0 = 0; rw [S.F_apply_zero, hF1, h0]
    · change S.F p 1 = 0; rw [S.F_apply_one, hF2, h0, h1]; ring
    · change S.F p 2 = 0; rw [S.F_apply_two, hF3, h0, h2]; ring

/-! ### Part 2(a): Escape to Infinity for `μ > 0` -/

private theorem linear_growth_on_Ici {Z : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hZ : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt Z d s ∧ μ ≤ d) :
    ∀ R : ℝ, ∃ T ≥ 0, ∀ t ≥ T, R ≤ Z t := by
  have hge : ∀ t ≥ 0, Z 0 + μ * t ≤ Z t := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · linarith
    · choose d hd hμd using hZ
      have hcont : ContinuousOn Z (Icc 0 t) :=
        fun s hs => (hd s hs.1).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Z (fun s => if hs : 0 ≤ s then d s hs
        else 0) hpos hcont (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt hs.1
          simpa [hs0] using hd s hs0)
      have hc0 : 0 ≤ c := le_of_lt hc.1
      have h1 : μ ≤ (Z t - Z 0) / (t - 0) := by
        have := hμd c hc0; simp only [hc0, ↓reduceDIte] at hslope; linarith
      have h2 := (le_div_iff₀ hpos).mp (by simpa using h1)
      linarith
  intro R
  refine ⟨max 0 ((R - Z 0) / μ), le_max_left _ _, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_left 0 _) ht
  have hT2 : (R - Z 0) / μ ≤ t := le_trans (le_max_right 0 _) ht
  have hR : R ≤ Z 0 + μ * t := by have := (div_le_iff₀' hμ).mp hT2; linarith
  exact le_trans hR (hge t ht0)

/-- When `μ > 0`, every trajectory of `Vmu μ` escapes to infinity in both forward and backward
time. -/
theorem escapesToInfinityBoth_Vmu_of_pos {μ : ℝ} (hμ : 0 < μ) (q : Fin 3 → ℝ) :
    EscapesToInfinityBoth (Vmu μ) q := by
  rw [escapesToInfinityBoth_iff]
  constructor
  · by_cases hbdd : BddAbove (maxInterval (Vmu μ) q)
    · exact escapesToInfinityForward_of_bddAbove (contDiff_Vmu μ) hbdd
    · have hIci := Ici_zero_subset_maxInterval_of_not_bddAbove (contDiff_Vmu μ) hbdd
      have hgrow := linear_growth_on_Ici (Z := fun s => maxTrajectory (Vmu μ) q s 2) hμ
        fun s hs => ⟨(maxTrajectory (Vmu μ) q s 1) ^ 2 + μ,
          (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu μ) q (hIci hs))) 2,
          by linarith [sq_nonneg (maxTrajectory (Vmu μ) q s 1)]⟩
      rw [escapesToInfinityForward_iff]
      intro R
      obtain ⟨T, hT0, hge⟩ := hgrow R
      refine ⟨T, hIci hT0, fun t _ ht => ?_⟩
      have hnorm : |maxTrajectory (Vmu μ) q t 2| ≤ ‖maxTrajectory (Vmu μ) q t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (maxTrajectory (Vmu μ) q t) 2
      exact le_trans (hge t ht) (le_trans (le_abs_self _) hnorm)
  · by_cases hbdd : BddBelow (maxInterval (Vmu μ) q)
    · exact escapesToInfinityBackward_of_bddBelow (contDiff_Vmu μ) hbdd
    · have hIic := Iic_zero_subset_maxInterval_of_not_bddBelow (contDiff_Vmu μ) hbdd
      have hgrow := linear_growth_on_Ici (Z := fun s => -(maxTrajectory (Vmu μ) q (-s) 2)) hμ
        fun s hs => by
          have hneg : -s ∈ maxInterval (Vmu μ) q := hIic (by linarith : -s ≤ 0)
          have hd2 := (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu μ) q hneg)) 2
          have hcomp : HasDerivAt (fun u => -(maxTrajectory (Vmu μ) q (-u) 2))
              ((maxTrajectory (Vmu μ) q (-s) 1) ^ 2 + μ) s := by
            have := (hd2.comp s (hasDerivAt_neg s)).fun_neg
            simpa [Function.comp_def] using this
          exact ⟨_, hcomp, by linarith [sq_nonneg (maxTrajectory (Vmu μ) q (-s) 1)]⟩
      rw [escapesToInfinityBackward_iff]
      intro R
      obtain ⟨T, hT0, hge⟩ := hgrow R
      refine ⟨-T, hIic (show -T ≤ 0 by linarith), fun t _ ht => ?_⟩
      have h1 : R ≤ -(maxTrajectory (Vmu μ) q t 2) := by
        simpa [neg_neg] using hge (-t) (by linarith)
      have hnorm : |maxTrajectory (Vmu μ) q t 2| ≤ ‖maxTrajectory (Vmu μ) q t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (maxTrajectory (Vmu μ) q t) 2
      exact le_trans h1 (le_trans (neg_le_abs _) hnorm)

/-- When `deg P₁ = deg P₂ = 1`, `deg A₁ = 2`, and `μ > 0`, every trajectory of `S.F` escapes to
infinity in both forward and backward time. -/
theorem prop_1_3_part2a (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : 0 < S.mu) (p : Fin 3 → ℝ) :
    EscapesToInfinityBoth S.F p := by
  rw [escapesToInfinityBoth_F_iff_Vmu S hd₁ hd₂ hA₁ p]
  exact escapesToInfinityBoth_Vmu_of_pos hμ (PhiToVmu S hd₁ hd₂ hA₁ p)

/-! ### Part 2(b): Cuspidal Invariant Surface and Escape Outside It for `μ = 0` -/

/-- The cuspidal invariant cylinder `H₀⁻¹(0)` of the normal form `Vmu 0`. -/
def cuspidalSurfaceV0 : Set (Fin 3 → ℝ) :=
  {q | Hmu 0 q = 0}

/-- The cuspidal invariant surface of `S.F` obtained by pulling back `cuspidalSurfaceV0` along
`PhiToVmu`. -/
def cuspidalSurface (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2) :
    Set (Fin 3 → ℝ) :=
  (PhiToVmu S hd₁ hd₂ hA₁) ⁻¹' cuspidalSurfaceV0

@[simp] theorem mem_cuspidalSurfaceV0_iff {q : Fin 3 → ℝ} :
    q ∈ cuspidalSurfaceV0 ↔ Hmu 0 q = 0 := by
  unfold cuspidalSurfaceV0; rfl

@[simp] theorem mem_cuspidalSurface_iff (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    {p : Fin 3 → ℝ} :
    p ∈ cuspidalSurface S hd₁ hd₂ hA₁ ↔ PhiToVmu S hd₁ hd₂ hA₁ p ∈ cuspidalSurfaceV0 := by
  unfold cuspidalSurface; rfl

/-- The cuspidal surface `cuspidalSurfaceV0` is closed in `ℝ³`. -/
theorem isClosed_cuspidalSurfaceV0 : IsClosed cuspidalSurfaceV0 := by
  have heq : cuspidalSurfaceV0 = Hmu 0 ⁻¹' {0} := by ext q; simp
  rw [heq]
  exact isClosed_singleton.preimage (continuous_Hmu 0)

/-- The cuspidal surface `cuspidalSurfaceV0` is flow-invariant under `Vmu 0`. -/
theorem cuspidalSurfaceV0_invariant :
    ∀ q ∈ cuspidalSurfaceV0, ∀ t ∈ maxInterval (Vmu 0) q,
      maxTrajectory (Vmu 0) q t ∈ cuspidalSurfaceV0 := by
  intro q hq t ht
  rw [mem_cuspidalSurfaceV0_iff] at hq ⊢
  rw [Hmu_const_along_maxTrajectory 0 q ht, hq]

/-- Zero is the unique level of `Hmu 0` containing an equilibrium of `Vmu 0`. -/
theorem cuspidalSurfaceV0_unique_singular_level :
    ∀ c : ℝ, (∃ q : Fin 3 → ℝ, Hmu 0 q = c ∧ Vmu 0 q = 0) ↔ c = 0 := by
  intro c
  constructor
  · rintro ⟨q, hH, hV⟩
    have h1 : q 1 = 0 := by simpa using congrFun hV 0
    have h2 : q 2 = 0 := by simpa using congrFun hV 1
    rw [← hH, Hmu_def, h1, h2]; ring
  · rintro rfl
    refine ⟨0, by simp [Hmu_def], ?_⟩
    ext i; fin_cases i <;> simp

/-- `cuspidalSurfaceV0` is the cuspidal cubic cylinder `Z² / 2 = Y³ / 3`. -/
theorem cuspidalSurfaceV0_eq_cuspidal_cylinder :
    cuspidalSurfaceV0 = {q | (q 2) ^ 2 / 2 = (q 1) ^ 3 / 3} := by
  ext q
  simp only [mem_cuspidalSurfaceV0_iff, Hmu_def, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private theorem abs_sub_cube_le_four_mul_abs_cube_sub (a b : ℝ) :
    |a - b| ^ 3 ≤ 4 * |a ^ 3 - b ^ 3| := by
  have hquad : (a - b) ^ 2 ≤ 4 * (a ^ 2 + a * b + b ^ 2) := by
    have : 0 ≤ 3 * (a + b) ^ 2 := by positivity
    linarith
  have hnonneg : 0 ≤ a ^ 2 + a * b + b ^ 2 := by linarith [sq_nonneg (a - b)]
  have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  calc
    |a - b| ^ 3 = |a - b| * (a - b) ^ 2 := by rw [pow_succ, sq_abs]; ring
    _ ≤ |a - b| * (4 * (a ^ 2 + a * b + b ^ 2)) :=
      mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
    _ = 4 * (|a - b| * |a ^ 2 + a * b + b ^ 2|) := by rw [abs_of_nonneg hnonneg]; ring
    _ = 4 * |a ^ 3 - b ^ 3| := by rw [← abs_mul, ← hfac]

private theorem exists_real_cube_root (A : ℝ) : ∃ y : ℝ, y ^ 3 = A := by
  by_cases hA : 0 ≤ A
  · refine ⟨A ^ (1 / 3 : ℝ), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  · push Not at hA
    refine ⟨-((-A) ^ (1 / 3 : ℝ)), ?_⟩
    have hcube : ((-A) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = -A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -A)]; norm_num
    have : (-((-A) ^ (1 / 3 : ℝ))) ^ 3 = -(((-A) ^ (1 / 3 : ℝ)) ^ 3) := by ring
    rw [this, hcube, neg_neg]

private theorem unbounded_Z_of_ode_on_Ici {Y Z : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hY : ∀ s ≥ 0, HasDerivAt Y (Z s) s)
    (hZ : ∀ s ≥ 0, HasDerivAt Z ((Y s) ^ 2) s)
    (hH : ∀ s ≥ 0, (Y s) ^ 3 = 3 * ((Z s) ^ 2 / 2 - c)) :
    ∀ R : ℝ, ∃ T ≥ 0, ∀ t ≥ T, R ≤ Z t := by
  have hZ_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → Z s ≤ Z t := fun s t hs hst => by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn Z (Icc s t) :=
        fun u hu => (hZ u (le_trans hs hu.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Z (fun u => (Y u) ^ 2) hlt hcont
        (fun u hu => hZ u (le_trans hs (le_of_lt hu.1)))
      have hnonneg : 0 ≤ (Z t - Z s) / (t - s) := by rw [← hslope]; exact sq_nonneg _
      have := (le_div_iff₀ (sub_pos.mpr hlt)).mp hnonneg
      linarith
  by_cases hZbdd : BddAbove (Z '' Ici 0)
  · exfalso
    set L := sSup (Z '' Ici 0)
    have hne : (Z '' Ici 0).Nonempty := ⟨Z 0, 0, le_rfl, rfl⟩
    have hZ_lim : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, |Z t - L| < ε := fun ε hε => by
      obtain ⟨_, ⟨T, hT0, rfl⟩, hTz⟩ := exists_lt_of_lt_csSup hne (by linarith : L - ε < L)
      refine ⟨T, hT0, fun t ht => ?_⟩
      have h1 : Z T ≤ Z t := hZ_mono hT0 ht
      have h2 : Z t ≤ L := le_csSup hZbdd ⟨t, le_trans hT0 ht, rfl⟩
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨Yinf, hYinf⟩ := exists_real_cube_root (3 * (L ^ 2 / 2 - c))
    have hY_lim : ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, |Y t - Yinf| < ε := fun ε hε => by
      set δ := min 1 (ε ^ 3 / (12 * (|L| + 1)))
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      obtain ⟨T, hT0, hZT⟩ := hZ_lim δ hδ
      refine ⟨T, hT0, fun t ht => ?_⟩
      have hZd : |Z t - L| < δ := hZT t ht
      have hZ1 : |Z t - L| ≤ 1 := le_trans (le_of_lt hZd) (min_le_left _ _)
      have hZsum : |Z t + L| ≤ 2 * (|L| + 1) := by
        have : Z t + L = (Z t - L) + 2 * L := by ring
        rw [this]
        calc
          |(Z t - L) + 2 * L| ≤ |Z t - L| + |2 * L| := abs_add_le _ _
          _ = |Z t - L| + 2 * |L| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * (|L| + 1) := by linarith
      have hcube_diff : |(Y t) ^ 3 - Yinf ^ 3| = (3 / 2) * |Z t - L| * |Z t + L| := by
        rw [hH t (le_trans hT0 ht), hYinf]
        have : 3 * ((Z t) ^ 2 / 2 - c) - 3 * (L ^ 2 / 2 - c) =
            (3 / 2) * ((Z t - L) * (Z t + L)) := by ring
        rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; ring
      have hcube_lt : 4 * |(Y t) ^ 3 - Yinf ^ 3| < ε ^ 3 := by
        rw [hcube_diff]
        have h1 : |Z t - L| * |Z t + L| < δ * (2 * (|L| + 1)) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hZsum (abs_nonneg _))
            (mul_lt_mul_of_pos_right hZd (by positivity))
        have h2 : 6 * (δ * (2 * (|L| + 1))) ≤ ε ^ 3 := by
          have hδ2 : δ ≤ ε ^ 3 / (12 * (|L| + 1)) := min_le_right _ _
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * (|L| + 1))).mp hδ2
          linarith
        linarith
      have hpow : |Y t - Yinf| ^ 3 < ε ^ 3 :=
        lt_of_le_of_lt (abs_sub_cube_le_four_mul_abs_cube_sub (Y t) Yinf) hcube_lt
      by_contra hge; push Not at hge
      have : ε ^ 3 ≤ |Y t - Yinf| ^ 3 := by gcongr
      linarith
    have hYinf_zero : Yinf = 0 := by
      by_contra hneY
      have hYsq_pos : 0 < Yinf ^ 2 := by positivity
      obtain ⟨T₁, hT₁0, hYT₁⟩ := hY_lim (|Yinf| / 2) (by positivity)
      obtain ⟨T₂, _, hZT₂⟩ := hZ_lim (Yinf ^ 2 / 16) (by positivity)
      set T := max T₁ T₂
      have hT0 : 0 ≤ T := le_trans hT₁0 (le_max_left _ _)
      have hcont : ContinuousOn Z (Icc T (T + 1)) :=
        fun u hu => (hZ u (le_trans hT0 hu.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Z (fun u => (Y u) ^ 2)
        (by linarith : T < T + 1) hcont (fun u hu => hZ u (le_trans hT0 (le_of_lt hu.1)))
      have hYξ_dist : |Y ξ - Yinf| < |Yinf| / 2 :=
        hYT₁ ξ (le_trans (le_max_left _ _) (le_of_lt hξ.1))
      have hYξ_abs : |Yinf| / 2 < |Y ξ| := by
        have := abs_sub_abs_le_abs_sub Yinf (Y ξ); rw [abs_sub_comm] at this; linarith
      have hYξ_sq : Yinf ^ 2 / 4 < (Y ξ) ^ 2 := by
        have h1 : (|Yinf| / 2) ^ 2 < |Y ξ| ^ 2 := by nlinarith [abs_nonneg Yinf, abs_nonneg (Y ξ)]
        rw [sq_abs] at h1
        have h2 : (|Yinf| / 2) ^ 2 = Yinf ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
        linarith
      have h1 := (abs_lt.mp (hZT₂ (T + 1) (le_trans (le_max_right _ _) (by linarith))))
      have h2 := (abs_lt.mp (hZT₂ T (le_max_right _ _)))
      have heq : (Y ξ) ^ 2 = Z (T + 1) - Z T := by
        have : T + 1 - T = 1 := by ring
        rwa [this, div_one] at hslope
      linarith
    have hL_zero : L = 0 := by
      by_contra hneL
      have hLpos : 0 < |L| := abs_pos.mpr hneL
      obtain ⟨T₁, hT₁0, hZT₁⟩ := hZ_lim (|L| / 2) (by linarith)
      obtain ⟨T₂, _, hYT₂⟩ := hY_lim (|L| / 8) (by linarith)
      set T := max T₁ T₂
      have hT0 : 0 ≤ T := le_trans hT₁0 (le_max_left _ _)
      have hcont : ContinuousOn Y (Icc T (T + 1)) :=
        fun u hu => (hY u (le_trans hT0 hu.1)).continuousAt.continuousWithinAt
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope Y Z
        (by linarith : T < T + 1) hcont (fun u hu => hY u (le_trans hT0 (le_of_lt hu.1)))
      have hZη_dist : |Z η - L| < |L| / 2 := hZT₁ η (le_trans (le_max_left _ _) (le_of_lt hη.1))
      have hZη_abs : |L| / 2 < |Z η| := by
        have := abs_sub_abs_le_abs_sub L (Z η); rw [abs_sub_comm] at this; linarith
      have hY_diff : |Y (T + 1) - Y T| < |L| / 4 := by
        have h1 := hYT₂ (T + 1) (le_trans (le_max_right _ _) (by linarith))
        have h2 := hYT₂ T (le_max_right _ _)
        calc
          |Y (T + 1) - Y T| = |(Y (T + 1) - Yinf) - (Y T - Yinf)| := by ring_nf
          _ ≤ |Y (T + 1) - Yinf| + |Y T - Yinf| := abs_sub _ _
          _ < |L| / 4 := by linarith
      have heq : Z η = Y (T + 1) - Y T := by
        have : T + 1 - T = 1 := by ring
        rwa [this, div_one] at hslope
      rw [heq] at hZη_abs; linarith
    rw [hYinf_zero, hL_zero] at hYinf
    exact hc (by linarith)
  · intro R
    rw [not_bddAbove_iff] at hZbdd
    obtain ⟨_, ⟨T, hT0, rfl⟩, hRz⟩ := hZbdd R
    exact ⟨T, hT0, fun t ht => le_trans (le_of_lt hRz) (hZ_mono hT0 ht)⟩

/-- When `μ = 0`, every trajectory of `Vmu 0` outside `cuspidalSurfaceV0` escapes to infinity in
both forward and backward time. -/
theorem escapesToInfinityBoth_Vmu_zero_of_notMem {q : Fin 3 → ℝ}
    (hq : q ∉ cuspidalSurfaceV0) :
    EscapesToInfinityBoth (Vmu 0) q := by
  set c := Hmu 0 q
  have hc : c ≠ 0 := by simpa [cuspidalSurfaceV0] using hq
  rw [escapesToInfinityBoth_iff]
  constructor
  · by_cases hbdd : BddAbove (maxInterval (Vmu 0) q)
    · exact escapesToInfinityForward_of_bddAbove (contDiff_Vmu 0) hbdd
    · have hIci := Ici_zero_subset_maxInterval_of_not_bddAbove (contDiff_Vmu 0) hbdd
      have hgrow := unbounded_Z_of_ode_on_Ici
        (Y := fun s => maxTrajectory (Vmu 0) q s 1)
        (Z := fun s => maxTrajectory (Vmu 0) q s 2) hc
        (fun s hs => (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q (hIci hs))) 1)
        (fun s hs => by
          simpa using (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q (hIci hs))) 2)
        (fun s hs => by
          have hH := Hmu_const_along_maxTrajectory 0 q (hIci hs)
          rw [Hmu_def] at hH; linarith)
      rw [escapesToInfinityForward_iff]
      intro R
      obtain ⟨T, hT0, hge⟩ := hgrow R
      refine ⟨T, hIci hT0, fun t _ ht => ?_⟩
      have hnorm : |maxTrajectory (Vmu 0) q t 2| ≤ ‖maxTrajectory (Vmu 0) q t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (maxTrajectory (Vmu 0) q t) 2
      exact le_trans (hge t ht) (le_trans (le_abs_self _) hnorm)
  · by_cases hbdd : BddBelow (maxInterval (Vmu 0) q)
    · exact escapesToInfinityBackward_of_bddBelow (contDiff_Vmu 0) hbdd
    · have hIic := Iic_zero_subset_maxInterval_of_not_bddBelow (contDiff_Vmu 0) hbdd
      have hgrow := unbounded_Z_of_ode_on_Ici
        (Y := fun s => maxTrajectory (Vmu 0) q (-s) 1)
        (Z := fun s => -(maxTrajectory (Vmu 0) q (-s) 2)) hc
        (fun s hs => by
          have hneg : -s ∈ maxInterval (Vmu 0) q := hIic (by linarith : -s ≤ 0)
          have hd1 := (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hneg)) 1
          simpa [Function.comp_def] using hd1.comp s (hasDerivAt_neg s))
        (fun s hs => by
          have hneg : -s ∈ maxInterval (Vmu 0) q := hIic (by linarith : -s ≤ 0)
          have hd2 := (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hneg)) 2
          simpa [Function.comp_def] using (hd2.comp s (hasDerivAt_neg s)).fun_neg)
        (fun s hs => by
          have hneg : -s ∈ maxInterval (Vmu 0) q := hIic (by linarith : -s ≤ 0)
          have hH := Hmu_const_along_maxTrajectory 0 q hneg
          rw [Hmu_def] at hH; linarith)
      rw [escapesToInfinityBackward_iff]
      intro R
      obtain ⟨T, hT0, hge⟩ := hgrow R
      refine ⟨-T, hIic (show -T ≤ 0 by linarith), fun t _ ht => ?_⟩
      have h1 : R ≤ -(maxTrajectory (Vmu 0) q t 2) := by
        simpa [neg_neg] using hge (-t) (by linarith)
      have hnorm : |maxTrajectory (Vmu 0) q t 2| ≤ ‖maxTrajectory (Vmu 0) q t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (maxTrajectory (Vmu 0) q t) 2
      exact le_trans h1 (le_trans (neg_le_abs _) hnorm)

private theorem bounded_pos_branch_on_Iic {X Y Z : ℝ → ℝ} {I : Set ℝ}
    (hI_conn : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hX : ∀ s ∈ I, HasDerivAt X (Y s) s)
    (hY : ∀ s ∈ I, HasDerivAt Y (Z s) s)
    (hZ : ∀ s ∈ I, HasDerivAt Z ((Y s) ^ 2) s)
    (hH : ∀ s ∈ I, (Z s) ^ 2 / 2 = (Y s) ^ 3 / 3)
    (hY0 : 0 < Y 0) (hZ0 : 0 < Z 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, t ≤ 0 → |X t| ≤ M ∧ |Y t| ≤ M ∧ |Z t| ≤ M := by
  set s := Real.sqrt 6
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set a := (Real.sqrt (Y 0))⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hY0)
  have hZ_formula : ∀ u ∈ I, 0 < Z u → 0 < Y u ∧ Z u = 2 / s * Y u * Real.sqrt (Y u) := by
    intro u hu hZu
    have hYu : 0 < Y u := by
      by_contra hle; push Not at hle
      have hcube : (Y u) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (Y u)]
      have hsq : 0 < (Z u) ^ 2 := by positivity
      linarith [hH u hu]
    refine ⟨hYu, ?_⟩
    have hrhs_pos : 0 < 2 / s * Y u * Real.sqrt (Y u) := by positivity
    have hsq_eq : (Z u) ^ 2 = (2 / s * Y u * Real.sqrt (Y u)) ^ 2 := by
      have hsqY : (Real.sqrt (Y u)) ^ 2 = Y u := Real.sq_sqrt (le_of_lt hYu)
      calc
        (Z u) ^ 2 = 2 / 3 * (Y u) ^ 3 := by linarith [hH u hu]
        _ = 4 / s ^ 2 * (Y u) ^ 2 * (Real.sqrt (Y u)) ^ 2 := by rw [hs_sq, hsqY]; ring
        _ = (2 / s * Y u * Real.sqrt (Y u)) ^ 2 := by ring
    nlinarith
  have hw_deriv : ∀ u ∈ I, 0 < Z u →
      HasDerivAt (fun v => (Real.sqrt (Y v))⁻¹ + v / s) 0 u := by
    intro u hu hZu
    obtain ⟨hYu, hZeq⟩ := hZ_formula u hu hZu
    have hsqY_pos : 0 < Real.sqrt (Y u) := Real.sqrt_pos.mpr hYu
    have hsqY_sq : (Real.sqrt (Y u)) ^ 2 = Y u := Real.sq_sqrt (le_of_lt hYu)
    have h1 : HasDerivAt (fun v => Real.sqrt (Y v)) (Z u / (2 * Real.sqrt (Y u))) u := by
      have := (Real.hasDerivAt_sqrt (ne_of_gt hYu)).comp u (hY u hu)
      simpa [Function.comp_def, div_eq_inv_mul] using this
    have h2 : HasDerivAt (fun v => (Real.sqrt (Y v))⁻¹)
        (-(Z u / (2 * Real.sqrt (Y u))) / (Real.sqrt (Y u)) ^ 2) u :=
      h1.inv (ne_of_gt hsqY_pos)
    have h3 : HasDerivAt (fun v => v / s) (1 / s) u := (hasDerivAt_id u).div_const s
    convert h2.add h3 using 1
    rw [hsqY_sq, hZeq]
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    have hYne : Y u ≠ 0 := ne_of_gt hYu
    have hsqne : Real.sqrt (Y u) ≠ 0 := ne_of_gt hsqY_pos
    field_simp; ring
  have hZ_pos_all : ∀ t ∈ I, t ≤ 0 → 0 < Z t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁I, ht₁le, hZt₁⟩ := hnot
    set S : Set ℝ := {u ∈ Icc t₁ 0 | Z u ≤ 0}
    have hSne : S.Nonempty := ⟨t₁, ⟨le_rfl, ht₁le⟩, hZt₁⟩
    have hSbdd : BddAbove S := ⟨0, fun u hu => hu.1.2⟩
    set t₀ := sSup S
    have ht₁t₀ : t₁ ≤ t₀ := le_csSup hSbdd ⟨⟨le_rfl, ht₁le⟩, hZt₁⟩
    have ht₀le0 : t₀ ≤ 0 := csSup_le hSne fun u hu => hu.1.2
    have hIcc_sub : Icc t₁ 0 ⊆ I := hI_conn.out ht₁I h0
    have ht₀I : t₀ ∈ I := hIcc_sub ⟨ht₁t₀, ht₀le0⟩
    have hZt₀_le : Z t₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hcont := (hZ t₀ ht₀I).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (Z t₀) hpos
      obtain ⟨u, huS, hlt⟩ := exists_lt_of_lt_csSup hSne (by linarith : t₀ - δ < t₀)
      have hule : u ≤ t₀ := le_csSup hSbdd huS
      have hdist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      have hZdist : |Z u - Z t₀| < Z t₀ := by simpa [Real.dist_eq] using hball hdist
      linarith [(abs_lt.mp hZdist).1, huS.2]
    have ht₀_lt0 : t₀ < 0 := lt_of_le_of_ne ht₀le0 fun heq => by rw [heq] at hZt₀_le; linarith
    have hZ_pos_Ioc : ∀ u ∈ Ioc t₀ 0, 0 < Z u := fun u hu => by
      by_contra hle; push Not at hle
      have huS : u ∈ S := ⟨⟨le_trans ht₁t₀ (le_of_lt hu.1), hu.2⟩, hle⟩
      linarith [le_csSup hSbdd huS, hu.1]
    have hZt₀_eq : Z t₀ = 0 := by
      refine le_antisymm hZt₀_le ?_
      by_contra hneg; push Not at hneg
      have hcont := (hZ t₀ ht₀I).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (-Z t₀) (by linarith)
      set u := min 0 (t₀ + δ / 2)
      have huIoc : u ∈ Ioc t₀ 0 := ⟨lt_min ht₀_lt0 (by linarith), min_le_left _ _⟩
      have hdist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huIoc.1)]
        linarith [min_le_right 0 (t₀ + δ / 2)]
      have hZdist : |Z u - Z t₀| < -Z t₀ := by simpa [Real.dist_eq] using hball hdist
      linarith [(abs_lt.mp hZdist).2, hZ_pos_Ioc u huIoc]
    have hY_lb : ∀ u ∈ Ioo t₀ 0, 1 / (a - t₀ / s) ^ 2 ≤ Y u := fun u hu => by
      have hw_eq := const_on_Icc_of_hasDerivAt_zero (le_of_lt hu.2) fun v hv =>
        hw_deriv v (hIcc_sub ⟨le_trans ht₁t₀ (le_of_lt (lt_of_lt_of_le hu.1 hv.1)), hv.2⟩)
          (hZ_pos_Ioc v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩)
      have hwu : (Real.sqrt (Y u))⁻¹ = a - u / s := by
        simp only [zero_div, add_zero] at hw_eq; linarith
      have hYu_pos : 0 < Y u := (hZ_formula u (hIcc_sub ⟨le_trans ht₁t₀ (le_of_lt hu.1),
        le_of_lt hu.2⟩) (hZ_pos_Ioc u ⟨hu.1, le_of_lt hu.2⟩)).1
      have hYu_eq : Y u = 1 / (a - u / s) ^ 2 := by
        rw [← hwu, one_div, inv_pow, inv_inv, Real.sq_sqrt (le_of_lt hYu_pos)]
      have hden_pos : 0 < a - u / s := by
        have : u / s < 0 := div_neg_of_neg_of_pos hu.2 hs_pos
        linarith
      have hden_le : a - u / s ≤ a - t₀ / s := by
        have : t₀ / s ≤ u / s := div_le_div_of_nonneg_right (le_of_lt hu.1) (le_of_lt hs_pos)
        linarith
      rw [hYu_eq]
      gcongr
    have ha_t₀_pos : 0 < a - t₀ / s := by
      have : t₀ / s < 0 := div_neg_of_neg_of_pos ht₀_lt0 hs_pos
      linarith
    have hYt₀_pos : 0 < Y t₀ := by
      set c₀ := 1 / (a - t₀ / s) ^ 2
      have hc₀ : 0 < c₀ := by positivity
      suffices c₀ ≤ Y t₀ by linarith
      by_contra hlt; push Not at hlt
      have hcont := (hY t₀ ht₀I).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (c₀ - Y t₀) (by linarith)
      set u := min (t₀ / 2) (t₀ + δ / 2)
      have huIoo : u ∈ Ioo t₀ 0 :=
        ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      have hdist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huIoo.1)]
        linarith [min_le_right (t₀ / 2) (t₀ + δ / 2)]
      have hYdist : |Y u - Y t₀| < c₀ - Y t₀ := by simpa [Real.dist_eq] using hball hdist
      linarith [(abs_lt.mp hYdist).2, hY_lb u huIoo]
    have hcube : 0 < (Y t₀) ^ 3 := pow_pos hYt₀_pos 3
    have := hH t₀ ht₀I
    rw [hZt₀_eq] at this
    linarith
  set M := max (|X 0| + s / a) (max (1 / a ^ 2) (2 / (s * a ^ 3)))
  refine ⟨M, by positivity, fun t htI ht0 => ?_⟩
  have hIcc : Icc t 0 ⊆ I := hI_conn.out htI h0
  have hY_eq : ∀ u ∈ Icc t 0, Y u = 1 / (a - u / s) ^ 2 := fun u hu => by
    have hw := const_on_Icc_of_hasDerivAt_zero hu.2 fun v hv =>
      hw_deriv v (hIcc ⟨le_trans hu.1 hv.1, hv.2⟩)
        (hZ_pos_all v (hIcc ⟨le_trans hu.1 hv.1, hv.2⟩) hv.2)
    have hwu : (Real.sqrt (Y u))⁻¹ = a - u / s := by
      simp only [zero_div, add_zero] at hw; linarith
    have hYu := (hZ_formula u (hIcc hu) (hZ_pos_all u (hIcc hu) hu.2)).1
    rw [← hwu, one_div, inv_pow, inv_inv, Real.sq_sqrt (le_of_lt hYu)]
  have hu_ge : ∀ u ∈ Icc t 0, a ≤ a - u / s := fun u hu => by
    have : u / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 (le_of_lt hs_pos)
    linarith
  have hX_eq : X t = X 0 - s / a + s / (a - t / s) := by
    have hd : ∀ u ∈ Icc t 0, HasDerivAt (fun v => X v - s / (a - v / s)) 0 u := fun u hu => by
      have hupos : 0 < a - u / s := lt_of_lt_of_le ha_pos (hu_ge u hu)
      have hdu : HasDerivAt (fun v => a - v / s) (-(1 / s)) u := by
        simpa using ((hasDerivAt_id u).div_const s).const_sub a
      have hinv : HasDerivAt (fun v => s * (a - v / s)⁻¹)
          (s * (-(-(1 / s)) / (a - u / s) ^ 2)) u :=
        (hdu.inv (ne_of_gt hupos)).const_mul s
      have heq : (fun v => X v - s / (a - v / s)) = fun v => X v - s * (a - v / s)⁻¹ := by
        funext v; rw [div_eq_mul_inv]
      rw [heq]
      convert (hX u (hIcc hu)).sub hinv using 1
      rw [hY_eq u hu]
      have hsne : s ≠ 0 := ne_of_gt hs_pos
      have hune : a - u / s ≠ 0 := ne_of_gt hupos
      field_simp; ring
    have hconst := const_on_Icc_of_hasDerivAt_zero ht0 hd
    simp only [zero_div, sub_zero] at hconst
    linarith
  have hat_ge : a ≤ a - t / s := hu_ge t ⟨le_rfl, ht0⟩
  have hat_pos : 0 < a - t / s := lt_of_lt_of_le ha_pos hat_ge
  have hYt : Y t = 1 / (a - t / s) ^ 2 := hY_eq t ⟨le_rfl, ht0⟩
  have hZt : Z t = 2 / (s * (a - t / s) ^ 3) := by
    have hZeq := (hZ_formula t htI (hZ_pos_all t htI ht0)).2
    have hsqt : Real.sqrt (Y t) = 1 / (a - t / s) := by
      rw [hYt, one_div, Real.sqrt_inv, Real.sqrt_sq (le_of_lt hat_pos), one_div]
    rw [hZeq, hsqt, hYt]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 0 < s / (a - t / s) := div_pos hs_pos hat_pos
    have h2 : s / (a - t / s) ≤ s / a := div_le_div_of_nonneg_left (le_of_lt hs_pos) ha_pos hat_ge
    have h3 : |s / (a - t / s) - s / a| ≤ s / a := by rw [abs_le]; constructor <;> linarith
    have h4 : |X t| ≤ |X 0| + s / a := by
      have : X t = X 0 + (s / (a - t / s) - s / a) := by linarith [hX_eq]
      rw [this]; exact le_trans (abs_add_le _ _) (by linarith)
    exact le_trans h4 (le_max_left _ _)
  · rw [hYt, abs_of_pos (by positivity)]
    have : 1 / (a - t / s) ^ 2 ≤ 1 / a ^ 2 := by gcongr
    exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [hZt, abs_of_pos (by positivity)]
    have : 2 / (s * (a - t / s) ^ 3) ≤ 2 / (s * a ^ 3) := by gcongr
    exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Every point on `cuspidalSurfaceV0` fails to escape to infinity in at least one time direction,
so `cuspidalSurfaceV0` is sharp. -/
theorem not_escapesToInfinityBoth_Vmu_zero_of_mem {q : Fin 3 → ℝ}
    (hq : q ∈ cuspidalSurfaceV0) :
    ¬ EscapesToInfinityBoth (Vmu 0) q := by
  have hrel : (q 2) ^ 2 / 2 = (q 1) ^ 3 / 3 := by
    have := mem_cuspidalSurfaceV0_iff.mp hq; rw [Hmu_def] at this; linarith
  have hq1_nonneg : 0 ≤ q 1 := by
    by_contra hlt; push Not at hlt
    have hcube : (q 1) ^ 3 < 0 := Odd.pow_neg (by decide) hlt
    linarith [sq_nonneg (q 2)]
  rcases eq_or_lt_of_le hq1_nonneg with hq1_zero | hq1_pos
  · have hq1 : q 1 = 0 := hq1_zero.symm
    have hq2 : q 2 = 0 := by rw [hq1] at hrel; nlinarith
    have hV0 : Vmu 0 q = 0 := by ext i; fin_cases i <;> simp [hq1, hq2]
    have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => q) (Vmu 0 q) t := fun t => by
      rw [hV0]; exact hasDerivAt_const t q
    have hT : ∀ t : ℝ, maxTrajectory (Vmu 0) q t = q := fun t =>
      maxTrajectory_eq_of_global (contDiff_Vmu 0) hconst t
    intro hboth
    obtain ⟨T, hTmem, hge⟩ := (escapesToInfinityForward_iff.mp
      (escapesToInfinityBoth_iff.mp hboth).1) (‖q‖ + 1)
    have := hge T hTmem le_rfl
    rw [hT T] at this; linarith
  · have hq2_ne : q 2 ≠ 0 := by
      intro h0; rw [h0] at hrel; linarith [pow_pos hq1_pos 3]
    have hH_traj : ∀ s ∈ maxInterval (Vmu 0) q,
        (maxTrajectory (Vmu 0) q s 2) ^ 2 / 2 = (maxTrajectory (Vmu 0) q s 1) ^ 3 / 3 := by
      intro s hs
      have hH := Hmu_const_along_maxTrajectory 0 q hs
      rw [mem_cuspidalSurfaceV0_iff.mp hq, Hmu_def] at hH; linarith
    rcases lt_or_gt_of_ne hq2_ne with hq2_neg | hq2_pos
    · set I₁ : Set ℝ := {s | -s ∈ maxInterval (Vmu 0) q}
      have hI₁_conn : I₁.OrdConnected := ⟨fun a ha b hb c hc =>
        (ordConnected_maxInterval (Vmu 0) q).out hb ha ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩
      have h0I₁ : (0 : ℝ) ∈ I₁ := by
        simpa [I₁] using zero_mem_maxInterval (contDiff_Vmu 0) q
      obtain ⟨M, hM0, hMbdd⟩ := bounded_pos_branch_on_Iic (I := I₁)
        (X := fun s => -(maxTrajectory (Vmu 0) q (-s) 0))
        (Y := fun s => maxTrajectory (Vmu 0) q (-s) 1)
        (Z := fun s => -(maxTrajectory (Vmu 0) q (-s) 2))
        hI₁_conn h0I₁
        (fun s hs => by
          have hd0 := (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hs)) 0
          simpa [Function.comp_def] using (hd0.comp s (hasDerivAt_neg s)).fun_neg)
        (fun s hs => by
          have hd1 := (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hs)) 1
          simpa [Function.comp_def] using hd1.comp s (hasDerivAt_neg s))
        (fun s hs => by
          have hd2 := (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hs)) 2
          simpa [Function.comp_def] using (hd2.comp s (hasDerivAt_neg s)).fun_neg)
        (fun s hs => by have := hH_traj (-s) hs; linarith)
        (by simpa using hq1_pos) (by simp; linarith)
      intro hboth
      obtain ⟨T, hTmem, hge⟩ := (escapesToInfinityForward_iff.mp
        (escapesToInfinityBoth_iff.mp hboth).1) (M + 1)
      set t := max T 0
      have ht_mem : t ∈ maxInterval (Vmu 0) q := by
        rcases le_total T 0 with hle | hle
        · simp only [t, max_eq_right hle]; exact zero_mem_maxInterval (contDiff_Vmu 0) q
        · simp only [t, max_eq_left hle]; exact hTmem
      have hnt_mem : -t ∈ I₁ := by simpa [I₁] using ht_mem
      have hnt_le : -t ≤ 0 := by linarith [le_max_right T 0]
      obtain ⟨hX, hY, hZ⟩ := hMbdd (-t) hnt_mem hnt_le
      have hnorm : ‖maxTrajectory (Vmu 0) q t‖ ≤ M := by
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro i; fin_cases i
        · simpa [neg_neg] using hX
        · simpa [neg_neg] using hY
        · simpa [neg_neg] using hZ
      linarith [hge t ht_mem (le_max_left T 0)]
    · obtain ⟨M, hM0, hMbdd⟩ := bounded_pos_branch_on_Iic (I := maxInterval (Vmu 0) q)
        (X := fun s => maxTrajectory (Vmu 0) q s 0)
        (Y := fun s => maxTrajectory (Vmu 0) q s 1)
        (Z := fun s => maxTrajectory (Vmu 0) q s 2)
        (ordConnected_maxInterval (Vmu 0) q) (zero_mem_maxInterval (contDiff_Vmu 0) q)
        (fun s hs => (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hs)) 0)
        (fun s hs => (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hs)) 1)
        (fun s hs => by
          simpa using (hasDerivAt_pi.mp (hasDerivAt_maxTrajectory (contDiff_Vmu 0) q hs)) 2)
        hH_traj (by simpa using hq1_pos) (by simpa using hq2_pos)
      intro hboth
      obtain ⟨T, hTmem, hge⟩ := (escapesToInfinityBackward_iff.mp
        (escapesToInfinityBoth_iff.mp hboth).2) (M + 1)
      set t := min T 0
      have ht_mem : t ∈ maxInterval (Vmu 0) q := by
        rcases le_total T 0 with hle | hle
        · simp only [t, min_eq_left hle]; exact hTmem
        · simp only [t, min_eq_right hle]; exact zero_mem_maxInterval (contDiff_Vmu 0) q
      obtain ⟨hX, hY, hZ⟩ := hMbdd t ht_mem (min_le_right T 0)
      have hnorm : ‖maxTrajectory (Vmu 0) q t‖ ≤ M := by
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro i; fin_cases i
        · exact hX
        · exact hY
        · exact hZ
      linarith [hge t ht_mem (min_le_left T 0)]

/-- The cuspidal surface of `S.F` is closed in `ℝ³`. -/
theorem isClosed_cuspidalSurface (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2) :
    IsClosed (cuspidalSurface S hd₁ hd₂ hA₁) :=
  isClosed_cuspidalSurfaceV0.preimage (PhiToVmu S hd₁ hd₂ hA₁).continuous

/-- The cuspidal surface of `S.F` is flow-invariant when `μ = 0`. -/
theorem cuspidalSurface_invariant (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : S.mu = 0) :
    ∀ p ∈ cuspidalSurface S hd₁ hd₂ hA₁, ∀ t ∈ maxInterval S.F p,
      maxTrajectory S.F p t ∈ cuspidalSurface S hd₁ hd₂ hA₁ := by
  intro p hp t ht
  rw [mem_cuspidalSurface_iff] at hp ⊢
  rw [maxTrajectory_PhiToVmu S hd₁ hd₂ hA₁ p ht]
  have ht' : t ∈ maxInterval (Vmu S.mu) (PhiToVmu S hd₁ hd₂ hA₁ p) := by
    rwa [maxInterval_Vmu_eq_F S hd₁ hd₂ hA₁ p]
  rw [hμ] at ht' ⊢
  exact cuspidalSurfaceV0_invariant _ hp t ht'

/-- When `μ = 0`, `cuspidalSurface` coincides with the set of points whose trajectories do not
escape to infinity in both time directions. -/
theorem cuspidalSurface_eq_not_escapesToInfinityBoth (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : S.mu = 0) :
    cuspidalSurface S hd₁ hd₂ hA₁ = {p | ¬ EscapesToInfinityBoth S.F p} := by
  ext p
  change p ∈ cuspidalSurface S hd₁ hd₂ hA₁ ↔ ¬ EscapesToInfinityBoth S.F p
  rw [mem_cuspidalSurface_iff, escapesToInfinityBoth_F_iff_Vmu S hd₁ hd₂ hA₁ p, hμ]
  constructor
  · exact not_escapesToInfinityBoth_Vmu_zero_of_mem
  · intro hnot; by_contra hnotmem
    exact hnot (escapesToInfinityBoth_Vmu_zero_of_notMem hnotmem)

/-- When `deg P₁ = deg P₂ = 1`, `deg A₁ = 2`, and `μ = 0`, there exists a unique closed
flow-invariant cuspidal surface separating non-escaping trajectories from trajectories that escape
to infinity in both time directions, and zero is the unique singular level of the pullback of
`Hmu 0`. -/
theorem prop_1_3_part2b (S : NilpotentVectorField)
    (hd₁ : S.P₁.natDegree = 1) (hd₂ : S.P₂.natDegree = 1) (hA₁ : S.A₁.natDegree = 2)
    (hμ : S.mu = 0) :
    (∃! S₀ : Set (Fin 3 → ℝ),
      IsClosed S₀ ∧
      (∀ p ∈ S₀, ∀ t ∈ maxInterval S.F p, maxTrajectory S.F p t ∈ S₀) ∧
      (∀ p ∈ S₀, ¬ EscapesToInfinityBoth S.F p) ∧
      (∀ p ∉ S₀, EscapesToInfinityBoth S.F p)) ∧
    (∀ p ∉ cuspidalSurface S hd₁ hd₂ hA₁, EscapesToInfinityBoth S.F p) ∧
    (∀ c : ℝ,
      (∃ p : Fin 3 → ℝ, Hmu 0 (PhiToVmu S hd₁ hd₂ hA₁ p) = c ∧ S.F p = 0) ↔ c = 0) := by
  have heq := cuspidalSurface_eq_not_escapesToInfinityBoth S hd₁ hd₂ hA₁ hμ
  have hmem_iff : ∀ p,
      p ∈ cuspidalSurface S hd₁ hd₂ hA₁ ↔ ¬ EscapesToInfinityBoth S.F p := fun p => by
    rw [heq]; rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨cuspidalSurface S hd₁ hd₂ hA₁, ?_, ?_⟩
    · refine ⟨isClosed_cuspidalSurface S hd₁ hd₂ hA₁,
        cuspidalSurface_invariant S hd₁ hd₂ hA₁ hμ,
        fun p hp => (hmem_iff p).mp hp,
        fun p hp => by by_contra hnot; exact hp ((hmem_iff p).mpr hnot)⟩
    · rintro T ⟨_, _, hT_in, hT_out⟩
      ext p
      rw [hmem_iff p]
      constructor
      · exact hT_in p
      · intro hnot; by_contra hpT; exact hnot (hT_out p hpT)
  · intro p hp; by_contra hnot; exact hp ((hmem_iff p).mpr hnot)
  · intro c
    rw [← cuspidalSurfaceV0_unique_singular_level c]
    constructor
    · rintro ⟨p, hH, hFp⟩
      refine ⟨PhiToVmu S hd₁ hd₂ hA₁ p, hH, ?_⟩
      have := (F_eq_zero_iff_Vmu_eq_zero S hd₁ hd₂ hA₁ p).mp hFp
      rwa [hμ] at this
    · rintro ⟨q, hH, hVq⟩
      refine ⟨(PhiToVmu S hd₁ hd₂ hA₁).symm q, by simpa using hH, ?_⟩
      rw [F_eq_zero_iff_Vmu_eq_zero S hd₁ hd₂ hA₁, (PhiToVmu S hd₁ hd₂ hA₁).apply_symm_apply, hμ]
      exact hVq

end

end

end Papers.arxiv_2209_06986

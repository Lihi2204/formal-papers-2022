/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "The Gradient flow
   equation of Rabinowitz action functional in a symplectization", arXiv:2202.00281,
   https://arxiv.org/abs/2202.00281. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00281.ModuliSpaces

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Symmetries `O(2) ⋉ ℕ` and Chas–Sullivan Additivity (`Appendix A`)

Formalizes Appendix A of Urs Frauenfelder, *"The Gradient flow equation of
Rabinowitz action functional in a symplectization"* (`arXiv:2202.00281`, lines 646–737):

1. **`O(2) ⋉ ℕ` symmetries on `ℒ = C^∞(S¹, M)` and `ℒ × ℝ`**:
   - Circle reparametrization `loopReparam r u (t) = u(t + r)` (`r ∈ ℝ / ℤ`),
   - Time-reversal involution `loopReverse u (t) = u(-t)`,
   - Iteration monoid action `loopIterate n u (t) = u(n t)` (`n ∈ ℕ`),
   satisfying the semidirect product relations `I ∘ r_* = (-r)_* ∘ I` and
   `r_* ∘ n_* = n_* ∘ (n r)_*`.
2. **Transformation laws for `𝒜^H` and `𝔞^H`**:
   `rabinowitzAction_reparam`, `rabinowitzAction_reverse`, `rabinowitzAction_iterate`,
   invariance of the zero-mean-Hamiltonian loop space `ℒ_H` (`isMeanZeroLoop_reparam`,
   `isMeanZeroLoop_reverse`, `isMeanZeroLoop_iterate` for `n ≥ 1`), and
   `restrictedAreaAction_reparam`, `restrictedAreaAction_reverse`, `restrictedAreaAction_iterate`.
3. **Loop concatenation `u # v`, Chas–Sullivan additivity of `𝔞^H`, and failure for `𝒜^H`**:
   `PiecewiseSmoothLoop` (carrying a.e. differentiability, local `L²` chart velocity, and FTC
   recovery in charts modeling `ℒ^{1,2} = W^{1,2}(S¹, N)`), `loopConcat`,
   `restrictedAreaActionPW_loopConcat` proving `𝔞^H(u # v) = 𝔞^H(u) + 𝔞^H(v)`,
   `rabinowitzActionPW_loopConcat_eq_iff`, and
   `not_exists_rabinowitzActionPW_loopConcat_multiplier`.

## Main declarations

* `Papers.arxiv_2202_00281.loopReparam`, `Papers.arxiv_2202_00281.loopReverse`,
  `Papers.arxiv_2202_00281.loopIterate`
* `Papers.arxiv_2202_00281.rabinowitzAction_reparam`,
  `Papers.arxiv_2202_00281.rabinowitzAction_reverse`,
  `Papers.arxiv_2202_00281.rabinowitzAction_iterate`
* `Papers.arxiv_2202_00281.IsMeanZeroLoop`, `Papers.arxiv_2202_00281.restrictedAreaAction`,
  `Papers.arxiv_2202_00281.restrictedAreaAction_reparam`,
  `Papers.arxiv_2202_00281.restrictedAreaAction_reverse`,
  `Papers.arxiv_2202_00281.restrictedAreaAction_iterate`
* `Papers.arxiv_2202_00281.PiecewiseSmoothLoop`, `Papers.arxiv_2202_00281.loopConcat`,
  `Papers.arxiv_2202_00281.restrictedAreaActionPW_loopConcat`,
  `Papers.arxiv_2202_00281.rabinowitzActionPW_loopConcat_eq_iff`,
  `Papers.arxiv_2202_00281.not_exists_rabinowitzActionPW_loopConcat_multiplier`

## Source correspondence

* Appendix A (`arXiv:2202.00281`, lines 646–737): all declarations in this file.

## Formalization Notes

* Appendix A (line 698) states `ℒ_H` invariance under `n_*` for all `n ∈ ℕ`; for `n = 0`,
  `(0_* u)(t) = u(0)` has mean value `H(u(0))` rather than `∫₀¹ H(u) dt`, so
  `isMeanZeroLoop_iterate` states `1 ≤ n` explicitly. Also line 733 omits the `1/2` Jacobian
  factor in `∫₀¹ H(u # v) dt = (1/2)(∫₀¹ H(u) dt + ∫₀¹ H(v) dt)` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti intervalIntegral
open scoped ContDiff Interval Manifold Topology

namespace Papers.arxiv_2202_00281

/-! ### Periodic interval integral helpers -/

section PeriodicHelpers

private lemma periodic_add_nat (g : ℝ → ℝ) (hg : Periodic g 1) (t : ℝ) (n : ℕ) :
    g (t + (n : ℝ)) = g t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, hg, ih]

private lemma periodic_add_int (g : ℝ → ℝ) (hg : Periodic g 1) (t : ℝ) (m : ℤ) :
    g (t + (m : ℝ)) = g t := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hg, ih]
  | pred k ih =>
    have h1 := hg (t + (((-↑k : ℤ) : ℝ) - 1))
    rw [show t + (((-↑k : ℤ) : ℝ) - 1) + 1 = t + ((-↑k : ℤ) : ℝ) by ring] at h1
    rw [Int.cast_sub, Int.cast_one, ← h1, ih]

private lemma periodic_intervalIntegral_add_one (g : ℝ → ℝ) (hg : Periodic g 1)
    (hc : Continuous g) (r : ℝ) :
    ∫ t in r..(r + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
  let k : ℤ := ⌊r⌋
  have h1_int : IntervalIntegrable g volume r ((k : ℝ) + 1) :=
    hc.intervalIntegrable r ((k : ℝ) + 1)
  have h2_int : IntervalIntegrable g volume ((k : ℝ) + 1) (r + 1) :=
    hc.intervalIntegrable ((k : ℝ) + 1) (r + 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int]
  have ha : ∫ t in r..((k : ℝ) + 1), g t = ∫ y in (r - (k : ℝ))..1, g y := by
    have hcomp := intervalIntegral.integral_comp_add_right g (k : ℝ)
      (a := r - (k : ℝ)) (b := 1)
    simp only [sub_add_cancel] at hcomp
    rw [show 1 + (k : ℝ) = (k : ℝ) + 1 by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun y _ ↦ periodic_add_int g hg y k
  have hb : ∫ t in ((k : ℝ) + 1)..(r + 1), g t = ∫ y in (0 : ℝ)..(r - (k : ℝ)), g y := by
    have hcomp := intervalIntegral.integral_comp_add_right g ((k : ℝ) + 1)
      (a := 0) (b := r - (k : ℝ))
    simp only [zero_add] at hcomp
    rw [show r - (k : ℝ) + ((k : ℝ) + 1) = r + 1 by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      simpa only [Int.cast_add, Int.cast_one] using periodic_add_int g hg y (k + 1)
  rw [ha, hb, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (r - (k : ℝ))) (hc.intervalIntegrable (r - (k : ℝ)) 1)

private lemma periodic_intervalIntegral_shift (g : ℝ → ℝ) (hg : Periodic g 1)
    (hc : Continuous g) (r : ℝ) :
    ∫ t in (0 : ℝ)..1, g (t + r) = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_add_right g r, zero_add, add_comm (1 : ℝ) r]
  exact periodic_intervalIntegral_add_one g hg hc r

private lemma periodic_intervalIntegral_neg (g : ℝ → ℝ) (hg : Periodic g 1)
    (hc : Continuous g) :
    ∫ t in (0 : ℝ)..1, g (-t) = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_neg g, neg_zero]
  simpa using periodic_intervalIntegral_add_one g hg hc (-1)

private lemma periodic_intervalIntegral_nat (g : ℝ → ℝ) (hg : Periodic g 1) (hc : Continuous g)
    (n : ℕ) :
    ∫ t in (0 : ℝ)..(n : ℝ), g t = (n : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : IntervalIntegrable g volume 0 (k : ℝ) := hc.intervalIntegrable 0 (k : ℝ)
    have h2 : IntervalIntegrable g volume (k : ℝ) ((k : ℝ) + 1) :=
      hc.intervalIntegrable (k : ℝ) ((k : ℝ) + 1)
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih,
      periodic_intervalIntegral_add_one g hg hc (k : ℝ)]
    ring

private lemma periodic_intervalIntegral_mul_nat (g : ℝ → ℝ) (hg : Periodic g 1)
    (hc : Continuous g) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (n : ℝ) * g ((n : ℝ) * t) = (n : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hne,
      mul_zero, mul_one, periodic_intervalIntegral_nat g hg hc n, smul_eq_mul,
      inv_mul_cancel_left₀ hne]

private lemma periodic_intervalIntegral_mul_nat_of_pos (g : ℝ → ℝ) (hg : Periodic g 1)
    (hc : Continuous g) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..1, g ((n : ℝ) * t) = ∫ t in (0 : ℝ)..1, g t := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_comp_mul_left g hne, mul_zero, mul_one,
    periodic_intervalIntegral_nat g hg hc n, smul_eq_mul, inv_mul_cancel_left₀ hne]

private lemma altMap_fin1_neg {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) :
    α ![-v] = -α ![v] := by
  have h1 : (![-v] : Fin 1 → V) = Function.update (![v] : Fin 1 → V) 0 (-v) := by
    ext i
    fin_cases i
    rfl
  have h2 : Function.update (![v] : Fin 1 → V) 0 v = ![v] := by
    ext i
    fin_cases i
    rfl
  change α.toAlternatingMap ![-v] = -α.toAlternatingMap ![v]
  rw [h1, α.toAlternatingMap.map_update_neg, h2]

private lemma altMap_fin1_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (c : ℝ) (v : V) :
    α ![c • v] = c * α ![v] := by
  have h1 : (![c • v] : Fin 1 → V) = Function.update (![v] : Fin 1 → V) 0 (c • v) := by
    ext i
    fin_cases i
    rfl
  have h2 : Function.update (![v] : Fin 1 → V) 0 v = ![v] := by
    ext i
    fin_cases i
    rfl
  change α.toAlternatingMap ![c • v] = c * α.toAlternatingMap ![v]
  rw [h1, α.toAlternatingMap.map_update_smul, h2, smul_eq_mul]

end PeriodicHelpers

/-! ### `O(2) ⋉ ℕ` actions on `ℒ = C^∞(S¹, N)` -/

section LoopSymmetries

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Periodicity of the velocity vector `u.dt (t + 1) = u.dt t` along a smooth loop `u`. -/
theorem SmoothLoop.dt_periodic (u : SmoothLoop I N) (t : ℝ) :
    u.dt (t + 1) = u.dt t := by
  have hcomp : (fun τ : ℝ ↦ u (τ + 1)) = u.toFun := funext u.periodic
  have h1 : mfderiv 𝓘(ℝ) I (fun τ : ℝ ↦ u (τ + 1)) t (1 : ℝ) = u.dt (t + 1) := by
    have hfun : (fun τ : ℝ ↦ u (τ + 1)) = u.toFun ∘ fun τ : ℝ ↦ τ + 1 := rfl
    have hmf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ ↦ τ + 1) t
        (ContinuousLinearMap.id ℝ ℝ :
          TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (t + 1)) := by
      simpa using ((hasFDerivAt_id t).add_const (1 : ℝ)).hasMFDerivAt
    rw [SmoothLoop.dt_def, hfun, mfderiv_comp (f := fun τ : ℝ ↦ τ + 1) t
      (u.smooth.mdifferentiableAt (x := t + 1) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      hmf.mdifferentiableAt, hmf.mfderiv]
    rfl
  rw [← h1, hcomp]
  exact (u.dt_def t).symm

/-- Periodicity of `u(t + n) = u(t)` for all `n : ℕ`. -/
theorem SmoothLoop.periodic_add_nat (u : SmoothLoop I N) (t : ℝ) (n : ℕ) :
    u (t + (n : ℝ)) = u t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, u.periodic, ih]

/-- Periodicity of `u(t - 1) = u(t)`. -/
theorem SmoothLoop.periodic_sub_one (u : SmoothLoop I N) (t : ℝ) :
    u (t - 1) = u t := by
  have h := u.periodic (t - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Circle reparametrization `(r_* u)(t) = u(t + r)` (`r ∈ S¹ = ℝ / ℤ`). -/
def loopReparam (r : ℝ) (u : SmoothLoop I N) : SmoothLoop I N where
  toFun t := u (t + r)
  smooth := u.smooth.comp (contMDiff_id.add contMDiff_const)
  periodic t := by
    rw [add_right_comm]
    exact u.periodic (t + r)

@[simp]
theorem loopReparam_apply (r : ℝ) (u : SmoothLoop I N) (t : ℝ) :
    loopReparam r u t = u (t + r) := by rfl

theorem loopReparam_zero (u : SmoothLoop I N) :
    loopReparam 0 u = u := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (t + 0) = u.toFun t
  rw [add_zero]

theorem loopReparam_add (r₁ r₂ : ℝ) (u : SmoothLoop I N) :
    loopReparam (r₁ + r₂) u = loopReparam r₁ (loopReparam r₂ u) := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (t + (r₁ + r₂)) = u.toFun (t + r₁ + r₂)
  rw [add_assoc]

theorem loopReparam_one (u : SmoothLoop I N) :
    loopReparam 1 u = u := by
  ext t
  exact u.periodic t

/-- Time-reversal involution `(I u)(t) = u(-t)`. -/
def loopReverse (u : SmoothLoop I N) : SmoothLoop I N where
  toFun t := u (-t)
  smooth := u.smooth.comp (contMDiff_neg (I := 𝓘(ℝ)) (n := ∞))
  periodic t := by
    rw [neg_add, ← sub_eq_add_neg, u.periodic_sub_one]

@[simp]
theorem loopReverse_apply (u : SmoothLoop I N) (t : ℝ) :
    loopReverse u t = u (-t) := by rfl

theorem loopReverse_involutive (u : SmoothLoop I N) :
    loopReverse (loopReverse u) = u := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (- -t) = u.toFun t
  rw [neg_neg]

/-- Semidirect product relation `I (r_* u) = (-r)_* (I u)` for `O(2) = S¹ ⋊ ℤ/2ℤ`. -/
theorem loopReverse_loopReparam (r : ℝ) (u : SmoothLoop I N) :
    loopReverse (loopReparam r u) = loopReparam (-r) (loopReverse u) := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (-t + r) = u.toFun (-(t + -r))
  rw [neg_add, neg_neg]

/-- Iteration action `(n_* u)(t) = u(n t)` of the monoid `ℕ` on `ℒ`. -/
def loopIterate (n : ℕ) (u : SmoothLoop I N) : SmoothLoop I N where
  toFun t := u ((n : ℝ) * t)
  smooth := u.smooth.comp (contDiff_const.mul contDiff_id).contMDiff
  periodic t := by
    rw [mul_add, mul_one, u.periodic_add_nat]

@[simp]
theorem loopIterate_apply (n : ℕ) (u : SmoothLoop I N) (t : ℝ) :
    loopIterate n u t = u ((n : ℝ) * t) := by rfl

theorem loopIterate_one (u : SmoothLoop I N) :
    loopIterate 1 u = u := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (((1 : ℕ) : ℝ) * t) = u.toFun t
  rw [Nat.cast_one, one_mul]

theorem loopIterate_mul (m n : ℕ) (u : SmoothLoop I N) :
    loopIterate (m * n) u = loopIterate m (loopIterate n u) := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (((m * n : ℕ) : ℝ) * t) = u.toFun ((n : ℝ) * ((m : ℝ) * t))
  rw [Nat.cast_mul, mul_assoc, mul_left_comm]

/-- Semidirect product relation `r_* (n_* u) = n_* ((n r)_* u)` for `O(2) ⋉ ℕ`. -/
theorem loopReparam_loopIterate (r : ℝ) (n : ℕ) (u : SmoothLoop I N) :
    loopReparam r (loopIterate n u) = loopIterate n (loopReparam ((n : ℝ) * r) u) := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun ((n : ℝ) * (t + r)) = u.toFun ((n : ℝ) * t + (n : ℝ) * r)
  rw [mul_add]

theorem loopIterate_loopReverse (n : ℕ) (u : SmoothLoop I N) :
    loopIterate n (loopReverse u) = loopReverse (loopIterate n u) := by
  refine SmoothLoop.ext (funext fun t ↦ ?_)
  change u.toFun (-((n : ℝ) * t)) = u.toFun ((n : ℝ) * (-t))
  rw [mul_neg]

theorem SmoothLoop.dt_loopReparam (r : ℝ) (u : SmoothLoop I N) (t : ℝ) :
    (loopReparam r u).dt t = u.dt (t + r) := by
  have hcomp : (loopReparam r u).toFun = u.toFun ∘ fun τ : ℝ ↦ τ + r := rfl
  have hmf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ ↦ τ + r) t
      (ContinuousLinearMap.id ℝ ℝ :
        TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (t + r)) := by
    simpa using ((hasFDerivAt_id t).add_const r).hasMFDerivAt
  rw [SmoothLoop.dt_def, SmoothLoop.dt_def, hcomp,
    mfderiv_comp (f := fun τ : ℝ ↦ τ + r) t
      (u.smooth.mdifferentiableAt (x := t + r) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      hmf.mdifferentiableAt, hmf.mfderiv]
  rfl

theorem SmoothLoop.dt_loopReverse (u : SmoothLoop I N) (t : ℝ) :
    (loopReverse u).dt t = -(u.dt (-t)) := by
  have hcomp : (loopReverse u).toFun = u.toFun ∘ fun τ : ℝ ↦ -τ := rfl
  have hmf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ ↦ -τ) t
      ((-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) :
        TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) (-t)) :=
    (hasFDerivAt_id t).neg.hasMFDerivAt
  rw [SmoothLoop.dt_def, SmoothLoop.dt_def, hcomp,
    mfderiv_comp (f := fun τ : ℝ ↦ -τ) t
      (u.smooth.mdifferentiableAt (x := -t) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      hmf.mdifferentiableAt, hmf.mfderiv]
  exact map_neg (mfderiv 𝓘(ℝ) I u.toFun (-t)) (1 : ℝ)

theorem SmoothLoop.dt_loopIterate (n : ℕ) (u : SmoothLoop I N) (t : ℝ) :
    (loopIterate n u).dt t = (n : ℝ) • u.dt ((n : ℝ) * t) := by
  have hcomp : (loopIterate n u).toFun = u.toFun ∘ fun τ : ℝ ↦ (n : ℝ) * τ := rfl
  have hmf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ ↦ (n : ℝ) * τ) t
      (((n : ℝ) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) :
        TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) ((n : ℝ) * t)) :=
    ((hasFDerivAt_id t).const_smul (n : ℝ)).hasMFDerivAt
  rw [SmoothLoop.dt_def, SmoothLoop.dt_def, hcomp,
    mfderiv_comp (f := fun τ : ℝ ↦ (n : ℝ) * τ) t
      (u.smooth.mdifferentiableAt (x := (n : ℝ) * t) (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      hmf.mdifferentiableAt, hmf.mfderiv]
  exact map_smul (mfderiv 𝓘(ℝ) I u.toFun ((n : ℝ) * t)) (n : ℝ) (1 : ℝ)

private lemma continuous_pullback_integrand (u : SmoothLoop I N) (θ : SmoothForm I N ℝ 1) :
    Continuous (fun t : ℝ ↦ θ.1 (u t) ![u.dt t]) := by
  let γ : SmoothForm 𝓘(ℝ) ℝ ℝ 1 := SmoothForm.mpullback u.toFun u.smooth θ
  let f : ℝ → (ℝ [⋀^Fin 1]→L[ℝ] ℝ) := fun t ↦ γ.1 t
  have hγ_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have h := RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt γ.1 (γ.contMDiff t)
    rw [𝓘(ℝ).range_eq_univ, contDiffWithinAt_univ] at h
    have hin : RoughForm.inChartAt (I := 𝓘(ℝ)) γ.1 t = f := by
      ext τ
      rw [RoughForm.inChartAt_apply]
      simp [mfderivWithin_univ, mfderiv_id]
      rfl
    rwa [hin] at h
  have happ : Continuous (fun t : ℝ ↦ f t ![(1 : ℝ)]) :=
    ((ContinuousAlternatingMap.apply ℝ ℝ ℝ (![(1 : ℝ)] : Fin 1 → ℝ)).contDiff.comp
      hγ_cd).continuous
  refine happ.congr fun t ↦ ?_
  change (SmoothForm.mpullback u.toFun u.smooth θ).1 t ![(1 : ℝ)] =
    θ.1 (u.toFun t) ![u.dt t]
  rw [SmoothForm.coe_mpullback, SmoothLoop.dt_def]
  refine (mpullback_apply (I := 𝓘(ℝ)) (I' := I) u.toFun θ.1 t ![(1 : ℝ)]).trans ?_
  congr 1
  ext i
  fin_cases i
  rfl

/-- Pullback integral invariance under circle reparametrization `r_*`. -/
theorem pullbackIntegral_loopReparam (r : ℝ) (u : SmoothLoop I N) (θ : SmoothForm I N ℝ 1) :
    (loopReparam r u).pullbackIntegral θ = u.pullbackIntegral θ := by
  let g : ℝ → ℝ := fun t ↦ θ.1 (u t) ![u.dt t]
  have hg_per : Periodic g 1 := fun t ↦ by
    dsimp only [g]
    rw [u.periodic t, u.dt_periodic t]
  have hcongr : ∀ t : ℝ, θ.1 (loopReparam r u t) ![(loopReparam r u).dt t] = g (t + r) := fun t ↦ by
    dsimp only [g]
    rw [u.dt_loopReparam r t]
    rfl
  rw [SmoothLoop.pullbackIntegral_def, SmoothLoop.pullbackIntegral_def,
    intervalIntegral.integral_congr fun t _ ↦ hcongr t]
  exact periodic_intervalIntegral_shift g hg_per (continuous_pullback_integrand u θ) r

/-- Pullback integral sign reversal under time reversal `I`. -/
theorem pullbackIntegral_loopReverse (u : SmoothLoop I N) (θ : SmoothForm I N ℝ 1) :
    (loopReverse u).pullbackIntegral θ = -u.pullbackIntegral θ := by
  let g : ℝ → ℝ := fun t ↦ θ.1 (u t) ![u.dt t]
  have hg_per : Periodic g 1 := fun t ↦ by
    dsimp only [g]
    rw [u.periodic t, u.dt_periodic t]
  have hcongr : ∀ t : ℝ, θ.1 (loopReverse u t) ![(loopReverse u).dt t] = -g (-t) := fun t ↦ by
    dsimp only [g]
    rw [u.dt_loopReverse t]
    change θ.1 (u (-t)) ![-u.dt (-t)] = -(θ.1 (u (-t)) ![u.dt (-t)])
    exact altMap_fin1_neg (θ.1 (u (-t))) (u.dt (-t))
  rw [SmoothLoop.pullbackIntegral_def, SmoothLoop.pullbackIntegral_def,
    intervalIntegral.integral_congr fun t _ ↦ hcongr t, intervalIntegral.integral_neg]
  congr 1
  exact periodic_intervalIntegral_neg g hg_per (continuous_pullback_integrand u θ)

/-- Pullback integral scaling by `n` under `n`-fold iteration `n_*`. -/
theorem pullbackIntegral_loopIterate (n : ℕ) (u : SmoothLoop I N) (θ : SmoothForm I N ℝ 1) :
    (loopIterate n u).pullbackIntegral θ = (n : ℝ) * u.pullbackIntegral θ := by
  let g : ℝ → ℝ := fun t ↦ θ.1 (u t) ![u.dt t]
  have hg_per : Periodic g 1 := fun t ↦ by
    dsimp only [g]
    rw [u.periodic t, u.dt_periodic t]
  have hcongr : ∀ t : ℝ,
      θ.1 (loopIterate n u t) ![(loopIterate n u).dt t] = (n : ℝ) * g ((n : ℝ) * t) := fun t ↦ by
    dsimp only [g]
    rw [u.dt_loopIterate n t]
    change θ.1 (u ((n : ℝ) * t)) ![(n : ℝ) • u.dt ((n : ℝ) * t)] =
      (n : ℝ) * (θ.1 (u ((n : ℝ) * t)) ![u.dt ((n : ℝ) * t)])
    exact altMap_fin1_smul (θ.1 (u ((n : ℝ) * t))) (n : ℝ) (u.dt ((n : ℝ) * t))
  rw [SmoothLoop.pullbackIntegral_def, SmoothLoop.pullbackIntegral_def,
    intervalIntegral.integral_congr fun t _ ↦ hcongr t]
  exact periodic_intervalIntegral_mul_nat g hg_per (continuous_pullback_integrand u θ) n

private lemma periodic_comp_smoothLoop (u : SmoothLoop I N) (f : N → ℝ) :
    Periodic (fun t : ℝ ↦ f (u t)) 1 := fun t ↦ by
  dsimp only
  rw [u.periodic t]

private lemma meanValue_comp_eq (u v : SmoothLoop I N) (f : N → ℝ) (φ : ℝ → ℝ)
    (huv : ∀ t : ℝ, v t = u (φ t))
    (hint : ∫ t in (0 : ℝ)..1, f (u (φ t)) = ∫ t in (0 : ℝ)..1, f (u t)) :
    v.meanValue f = u.meanValue f := by
  rw [SmoothLoop.meanValue_def, SmoothLoop.meanValue_def]
  simp_rw [huv]
  exact hint

/-- Mean value invariance under circle reparametrization `r_*`. -/
theorem meanValue_loopReparam (r : ℝ) (u : SmoothLoop I N) {f : N → ℝ} (hf : Continuous f) :
    (loopReparam r u).meanValue f = u.meanValue f :=
  meanValue_comp_eq u (loopReparam r u) f (fun t ↦ t + r) (fun _ ↦ rfl)
    (periodic_intervalIntegral_shift (fun t ↦ f (u t)) (periodic_comp_smoothLoop u f)
      (hf.comp u.smooth.continuous) r)

/-- Mean value invariance under time reversal `I`. -/
theorem meanValue_loopReverse (u : SmoothLoop I N) {f : N → ℝ} (hf : Continuous f) :
    (loopReverse u).meanValue f = u.meanValue f :=
  meanValue_comp_eq u (loopReverse u) f (fun t ↦ -t) (fun _ ↦ rfl)
    (periodic_intervalIntegral_neg (fun t ↦ f (u t)) (periodic_comp_smoothLoop u f)
      (hf.comp u.smooth.continuous))

/-- Mean value invariance under `n`-fold iteration `n_*` for `n ≥ 1`. -/
theorem meanValue_loopIterate {n : ℕ} (hn : 1 ≤ n) (u : SmoothLoop I N) {f : N → ℝ}
    (hf : Continuous f) :
    (loopIterate n u).meanValue f = u.meanValue f :=
  meanValue_comp_eq u (loopIterate n u) f (fun t ↦ (n : ℝ) * t) (fun _ ↦ rfl)
    (periodic_intervalIntegral_mul_nat_of_pos (fun t ↦ f (u t)) (periodic_comp_smoothLoop u f)
      (hf.comp u.smooth.continuous) hn)

end LoopSymmetries

/-! ### Symmetry transformation laws for `𝒜^H` and `𝔞^H` -/

section ActionSymmetries

private lemma continuous_symplectizationHam {M : Type*} [TopologicalSpace M] :
    Continuous (symplectizationHam (M := M)) := by
  have heq : (symplectizationHam (M := M)) = fun p : ℝ × M ↦ Real.exp p.1 - 1 :=
    funext symplectizationHam_def
  rw [heq]
  exact (Real.continuous_exp.comp continuous_fst).sub continuous_const

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Invariance of Rabinowitz action `𝒜^H(r_*(u, τ)) = 𝒜^H(u, τ)` under `r ∈ S¹`. -/
theorem rabinowitzAction_reparam (α : SmoothForm I M ℝ 1)
    (r : ℝ) (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ) :
    rabinowitzAction I α (loopReparam r u) τ = rabinowitzAction I α u τ := by
  rw [rabinowitzAction_def, rabinowitzAction_def, pullbackIntegral_loopReparam,
    meanValue_loopReparam r u continuous_symplectizationHam]

/-- Anti-invariance of Rabinowitz action `𝒜^H(I(u, τ)) = -𝒜^H(u, τ)` under time reversal. -/
theorem rabinowitzAction_reverse (α : SmoothForm I M ℝ 1)
    (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ) :
    rabinowitzAction I α (loopReverse u) (-τ) = -rabinowitzAction I α u τ := by
  rw [rabinowitzAction_def, rabinowitzAction_def, pullbackIntegral_loopReverse,
    meanValue_loopReverse u continuous_symplectizationHam]
  ring

/-- Homogeneity of Rabinowitz action `𝒜^H(n_*(u, τ)) = n 𝒜^H(u, τ)` for `n ∈ ℕ`. -/
theorem rabinowitzAction_iterate (α : SmoothForm I M ℝ 1)
    (n : ℕ) (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ) :
    rabinowitzAction I α (loopIterate n u) ((n : ℝ) * τ) = (n : ℝ) * rabinowitzAction I α u τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rabinowitzAction_def, rabinowitzAction_def, pullbackIntegral_loopIterate]
    simp
  · rw [rabinowitzAction_def, rabinowitzAction_def, pullbackIntegral_loopIterate,
      meanValue_loopIterate hn u continuous_symplectizationHam]
    ring

variable (I) in
/-- Membership predicate for the zero-mean-Hamiltonian loop space `ℒ_H = ℋ⁻¹(0)`. -/
def IsMeanZeroLoop (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) : Prop :=
  u.meanValue symplectizationHam = 0

variable (I) in
/-- Negative area functional `𝔞^H(u) = -∫_{S¹} u^* λ` restricted to `ℒ_H`. -/
def restrictedAreaAction (α : SmoothForm I M ℝ 1)
    (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) : ℝ :=
  -u.pullbackIntegral α.symplectization

theorem isMeanZeroLoop_reparam (r : ℝ) {u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)}
    (hu : IsMeanZeroLoop I u) : IsMeanZeroLoop I (loopReparam r u) := by
  rw [IsMeanZeroLoop, meanValue_loopReparam r u continuous_symplectizationHam]
  exact hu

theorem isMeanZeroLoop_reverse {u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)}
    (hu : IsMeanZeroLoop I u) : IsMeanZeroLoop I (loopReverse u) := by
  rw [IsMeanZeroLoop, meanValue_loopReverse u continuous_symplectizationHam]
  exact hu

theorem isMeanZeroLoop_iterate {n : ℕ} (hn : 1 ≤ n) {u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)}
    (hu : IsMeanZeroLoop I u) : IsMeanZeroLoop I (loopIterate n u) := by
  rw [IsMeanZeroLoop, meanValue_loopIterate hn u continuous_symplectizationHam]
  exact hu

/-- Invariance `𝔞^H(r_* u) = 𝔞^H(u)` under circle reparametrization. -/
theorem restrictedAreaAction_reparam (α : SmoothForm I M ℝ 1)
    (r : ℝ) (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) :
    restrictedAreaAction I α (loopReparam r u) = restrictedAreaAction I α u := by
  rw [restrictedAreaAction, restrictedAreaAction, pullbackIntegral_loopReparam r u]

/-- Anti-invariance `𝔞^H(I u) = -𝔞^H(u)` under time reversal. -/
theorem restrictedAreaAction_reverse (α : SmoothForm I M ℝ 1)
    (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) :
    restrictedAreaAction I α (loopReverse u) = -restrictedAreaAction I α u := by
  rw [restrictedAreaAction, restrictedAreaAction, pullbackIntegral_loopReverse u, neg_neg]

/-- Homogeneity `𝔞^H(n_* u) = n 𝔞^H(u)` under `n`-fold iteration. -/
theorem restrictedAreaAction_iterate (α : SmoothForm I M ℝ 1)
    (n : ℕ) (u : SmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) :
    restrictedAreaAction I α (loopIterate n u) = (n : ℝ) * restrictedAreaAction I α u := by
  rw [restrictedAreaAction, restrictedAreaAction, pullbackIntegral_loopIterate n u]
  ring

end ActionSymmetries

/-! ### Loop concatenation `u # v`, Chas–Sullivan additivity of `𝔞^H`, and obstruction for `𝒜^H` -/

section ConcatenationAndChasSullivan

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

private lemma smoothLoop_hasDerivAt_in_chart {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (u : SmoothLoop I N) (x : N) {t : ℝ} (ht : u t ∈ (chartAt H x).source) :
    HasDerivAt (fun s : ℝ ↦ extChartAt I x (u s))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u t) (u.dt t)) t := by
  have hx_mf := (hasMFDerivAt_extChartAt (I := I) ht).mdifferentiableAt.hasMFDerivAt
  have hu_mf := (u.smooth.mdifferentiable (by simp) t).hasMFDerivAt
  have hcomp := hx_mf.comp t hu_mf
  let L : ℝ →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u t)).comp
    (mfderiv 𝓘(ℝ) I u.toFun t)
  have hfd : HasFDerivAt (fun s : ℝ ↦ extChartAt I x (u s)) L t := hcomp.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ extChartAt I x (u s)) (L (1 : ℝ)) t := hfd.hasDerivAt
  have hL1 : L (1 : ℝ) = mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u t) (u.dt t) := by
    rw [SmoothLoop.dt_def]
    rfl
  exact hL1 ▸ hd

private lemma smoothLoop_continuousOn_chart_vel {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (u : SmoothLoop I N) (x : N) {a b : ℝ}
    (hsrc : ∀ t ∈ Icc a b, u t ∈ (chartAt H x).source) :
    ContinuousOn (fun t : ℝ ↦ (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u t) (u.dt t) : E))
      (Icc a b) := by
  let U : Set ℝ := u.toFun ⁻¹' (chartAt H x).source
  have hU_open : IsOpen U := (chartAt H x).open_source.preimage u.smooth.continuous
  have hsub : Icc a b ⊆ U := hsrc
  have hmd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ ↦ extChartAt I x (u t)) U :=
    (contMDiffOn_extChartAt (I := I) (x := x)).comp u.smooth.contMDiffOn
      (Set.mapsTo_preimage _ _)
  have hcd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ extChartAt I x (u t)) U := hmd.contDiffOn
  have hdw_cont : ContinuousOn (derivWithin (fun t : ℝ ↦ extChartAt I x (u t)) U) U :=
    (hcd.derivWithin (m := 0) hU_open.uniqueDiffOn (by norm_num)).continuousOn
  refine (hdw_cont.mono hsub).congr fun t ht ↦ ?_
  exact ((smoothLoop_hasDerivAt_in_chart u x (hsrc t ht)).hasDerivWithinAt.derivWithin
    (hU_open.uniqueDiffOn t (hsub ht))).symm

/-- A continuous `1`-periodic loop on `N` with `W^{1,2}` velocity field
`vel : ∀ t, T_{u(t)} N`, modeling `ℒ^{1,2} = W^{1,2}(S¹, N)` for loop concatenation:
`vel` is a.e. the classical manifold derivative of `toFun`, locally `L²` in every coordinate
chart, and recovers `toFun` in charts via the fundamental theorem of calculus. -/
structure PiecewiseSmoothLoop (I : ModelWithCorners ℝ E H) (N : Type*)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] where
  /-- Underlying continuous `1`-periodic curve `ℝ → N`. -/
  toFun : ℝ → N
  /-- Continuity of the curve. -/
  continuous : Continuous toFun
  /-- `1`-periodicity `u(t + 1) = u(t)`. -/
  periodic : ∀ t : ℝ, toFun (t + 1) = toFun t
  /-- Weak / a.e. tangent velocity field `u'(t) ∈ T_{u(t)} N`. -/
  vel : ∀ t : ℝ, TangentSpace I (toFun t)
  /-- `vel` is almost everywhere the classical manifold derivative of `toFun`. -/
  ae_hasMFDerivAt :
    ∀ᵐ t ∂volume, HasMFDerivAt 𝓘(ℝ) I toFun t ((ContinuousLinearMap.id ℝ ℝ).smulRight (vel t))
  /-- Local `L²` integrability of the chart velocity `(extChartAt I x ∘ u)'` along any interval
  contained in a coordinate chart. -/
  memLp_in_chart : ∀ (x : N) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, toFun t ∈ (chartAt H x).source) →
    MemLp (fun t : ℝ ↦ (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (toFun t) (vel t) : E)) 2
      (volume.restrict (Icc a b))
  /-- Fundamental theorem of calculus in charts: `u` is recovered from `vel` in every chart. -/
  integral_in_chart : ∀ [CompleteSpace E] (x : N) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, toFun t ∈ (chartAt H x).source) →
    ∀ t₀ ∈ Icc a b, ∀ t₁ ∈ Icc a b,
      ∫ t in t₀..t₁, (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (toFun t) (vel t) : E) =
        extChartAt I x (toFun t₁) - extChartAt I x (toFun t₀)
  /-- Integrability of the pullback `1`-form integrand along `[0, 1]`. -/
  integrable_pullback : ∀ θ : SmoothForm I N ℝ 1,
    IntervalIntegrable (fun t : ℝ ↦ θ.1 (toFun t) ![vel t]) volume 0 1

variable {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

@[nolint defsWithUnderscore]
instance : CoeFun (PiecewiseSmoothLoop I N) (fun _ ↦ ℝ → N) where
  coe u := u.toFun

/-- The velocity field `u.vel` agrees almost everywhere with `mfderiv 𝓘(ℝ) I u.toFun t 1`. -/
theorem PiecewiseSmoothLoop.vel_ae_eq_mfderiv (u : PiecewiseSmoothLoop I N) :
    ∀ᵐ t ∂volume, u.vel t = mfderiv 𝓘(ℝ) I u.toFun t (1 : ℝ) := by
  filter_upwards [u.ae_hasMFDerivAt] with t ht
  have hmf : mfderiv 𝓘(ℝ) I u.toFun t = (ContinuousLinearMap.id ℝ ℝ).smulRight (u.vel t) :=
    ht.mfderiv
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (u.toFun t) ↦ L (1 : ℝ)) hmf
  change (mfderiv 𝓘(ℝ) I u.toFun t) (1 : ℝ) = (1 : ℝ) • u.vel t at h1
  rw [one_smul] at h1
  exact h1.symm

/-- Canonical inclusion `ℒ = C^∞(S¹, N) → ℒ^{1,2}`. -/
def PiecewiseSmoothLoop.ofSmoothLoop (u : SmoothLoop I N) : PiecewiseSmoothLoop I N where
  toFun := u.toFun
  continuous := u.smooth.continuous
  periodic := u.periodic
  vel := u.dt
  ae_hasMFDerivAt := Filter.Eventually.of_forall fun t ↦ by
    have h := (u.smooth.mdifferentiable (by simp) t).hasMFDerivAt
    have hEq : mfderiv 𝓘(ℝ) I u.toFun t =
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (u.dt t) :
          TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (u.toFun t)) := by
      refine ContinuousLinearMap.ext_ring ?_
      change mfderiv 𝓘(ℝ) I u.toFun t (1 : ℝ) = (1 : ℝ) • u.dt t
      rw [one_smul, SmoothLoop.dt_def]
    exact (congrArg (fun f ↦ HasMFDerivAt 𝓘(ℝ) I u.toFun t f) hEq).mp h
  memLp_in_chart x a b hab hsrc := by
    let g : ℝ → E := fun t ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u t) (u.dt t)
    have hg_cont : ContinuousOn g (Icc a b) := smoothLoop_continuousOn_chart_vel u x hsrc
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
      hg_cont.aestronglyMeasurable measurableSet_Icc
    have hg_sq : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) (volume.restrict (Icc a b)) :=
      (hg_cont.norm.pow 2).integrableOn_Icc
    exact (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq
  integral_in_chart x a b _ hsrc t₀ ht₀ t₁ ht₁ := by
    let g : ℝ → E := fun t ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u t) (u.dt t)
    have hsub : uIcc t₀ t₁ ⊆ Icc a b := uIcc_subset_Icc ht₀ ht₁
    have hderiv : ∀ t ∈ uIcc t₀ t₁,
        HasDerivAt (fun s : ℝ ↦ extChartAt I x (u s)) (g t) t := fun t ht ↦
      smoothLoop_hasDerivAt_in_chart u x (hsrc t (hsub ht))
    have hg_cont : ContinuousOn g (uIcc t₀ t₁) :=
      (smoothLoop_continuousOn_chart_vel u x hsrc).mono hsub
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
  integrable_pullback θ := (continuous_pullback_integrand u θ).intervalIntegrable 0 1

/-- Pullback integral `∫₀¹ θ_{u(t)}(u'(t)) dt` on `ℒ^{1,2}`. -/
def PiecewiseSmoothLoop.pullbackIntegral (u : PiecewiseSmoothLoop I N)
    (θ : SmoothForm I N ℝ 1) : ℝ :=
  ∫ t in (0 : ℝ)..1, θ.1 (u t) ![u.vel t]

/-- `u.pullbackIntegral θ` depends only on the underlying curve `u.toFun` (uniqueness of `vel`).
-/
theorem PiecewiseSmoothLoop.pullbackIntegral_eq_of_toFun_eq
    {u v : PiecewiseSmoothLoop I N} (h : u.toFun = v.toFun) (θ : SmoothForm I N ℝ 1) :
    u.pullbackIntegral θ = v.pullbackIntegral θ := by
  refine intervalIntegral.integral_congr_ae ?_
  have h_ae : ∀ᵐ t ∂volume,
      θ.1 (u.toFun t) ![u.vel t] = θ.1 (v.toFun t) ![v.vel t] := by
    filter_upwards [u.vel_ae_eq_mfderiv, v.vel_ae_eq_mfderiv] with t hu hv
    rw [hu, hv]
    rcases u with ⟨uf, _, _, _, _, _, _, _⟩
    rcases v with ⟨vf, _, _, _, _, _, _, _⟩
    dsimp only at h ⊢
    subst h
    rfl
  exact h_ae.mono fun t ht _ ↦ ht

/-- Mean value `∫₀¹ f(u(t)) dt` on `ℒ^{1,2}`. -/
def PiecewiseSmoothLoop.meanValue (u : PiecewiseSmoothLoop I N) (f : N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (u t)

@[simp]
theorem PiecewiseSmoothLoop.pullbackIntegral_ofSmoothLoop (u : SmoothLoop I N)
    (θ : SmoothForm I N ℝ 1) :
    (PiecewiseSmoothLoop.ofSmoothLoop u).pullbackIntegral θ = u.pullbackIntegral θ := by
  rw [SmoothLoop.pullbackIntegral_def u θ]
  rfl

@[simp]
theorem PiecewiseSmoothLoop.meanValue_ofSmoothLoop (u : SmoothLoop I N) (f : N → ℝ) :
    (PiecewiseSmoothLoop.ofSmoothLoop u).meanValue f = u.meanValue f := by
  rw [SmoothLoop.meanValue_def u f]
  rfl

private def concatCurve (u v : PiecewiseSmoothLoop I N) (t : ℝ) : N :=
  if Int.fract t ≤ 1 / 2 then u (2 * Int.fract t) else v (2 * Int.fract t - 1)

private lemma concatCurve_of_le (u v : PiecewiseSmoothLoop I N) {t : ℝ}
    (h : Int.fract t ≤ 1 / 2) :
    concatCurve u v t = u (2 * Int.fract t) := by
  simp only [concatCurve, h, ↓reduceIte]

private lemma concatCurve_of_not_le (u v : PiecewiseSmoothLoop I N) {t : ℝ}
    (h : ¬ Int.fract t ≤ 1 / 2) :
    concatCurve u v t = v (2 * Int.fract t - 1) := by
  simp only [concatCurve, h, ↓reduceIte]

private lemma concatCurve_periodic (u v : PiecewiseSmoothLoop I N) (t : ℝ) :
    concatCurve u v (t + 1) = concatCurve u v t := by
  simp only [concatCurve, Int.fract_add_one]

private lemma concatCurve_continuous (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0) :
    Continuous (concatCurve u v) := by
  let g : ℝ → N := fun s ↦ if s ≤ 1 / 2 then u (2 * s) else v (2 * s - 1)
  have hg_cont : Continuous g := by
    refine Continuous.if_le (u.continuous.comp (continuous_const.mul continuous_id))
      (v.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const))
      continuous_id continuous_const fun s hs ↦ ?_
    rw [hs]
    have h1 : u (2 * (1 / 2 : ℝ)) = u 0 := by
      simpa using u.periodic 0
    have h2 : v (2 * (1 / 2 : ℝ) - 1) = v 0 := by norm_num
    rw [h1, h2, huv]
  have hg0 : g 0 = u 0 := by
    simp only [g, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero]
  have hg1 : g 1 = u 0 := by
    simp only [g, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    have hv1 : v (2 * (1 : ℝ) - 1) = v (0 + 1) := by norm_num
    rw [hv1, v.periodic 0, huv]
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hInt : ∃ k : ℤ, t = (k : ℝ)
  · rcases hInt with ⟨k, rfl⟩
    have hval : concatCurve u v (k : ℝ) = u 0 := by
      simp only [concatCurve, Int.fract_intCast, hg0, g]
    have hleft : Tendsto (concatCurve u v) (𝓝[<] (k : ℝ)) (𝓝 (u 0)) := by
      have hev : ∀ᶠ s in 𝓝[<] (k : ℝ), concatCurve u v s = g (s - ((k - 1 : ℤ) : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 1 < (k : ℝ))] with s hs
        have hfl : ⌊s⌋ = k - 1 := by
          rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
          exact ⟨hs.1.le, by linarith [hs.2]⟩
        simp only [concatCurve, Int.fract, hfl, g]
      have hlim : Tendsto (fun s : ℝ ↦ g (s - ((k - 1 : ℤ) : ℝ))) (𝓝[<] (k : ℝ)) (𝓝 (g 1)) := by
        refine (hg_cont.continuousAt.tendsto).comp ?_
        have hsub : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by
          rw [Int.cast_sub, Int.cast_one]
          ring
        rw [← hsub]
        exact (continuousWithinAt_id.sub continuousWithinAt_const).tendsto
      rw [← hg1]
      exact hlim.congr' (hev.mono fun s hs ↦ hs.symm)
    have hright : Tendsto (concatCurve u v) (𝓝[>] (k : ℝ)) (𝓝 (u 0)) := by
      have hev : ∀ᶠ s in 𝓝[>] (k : ℝ), concatCurve u v s = g (s - (k : ℝ)) := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) < (k : ℝ) + 1)] with s hs
        have hfl : ⌊s⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨hs.1.le, hs.2⟩
        simp only [concatCurve, Int.fract, hfl, g]
      have hlim : Tendsto (fun s : ℝ ↦ g (s - (k : ℝ))) (𝓝[>] (k : ℝ)) (𝓝 (g 0)) := by
        refine (hg_cont.continuousAt.tendsto).comp ?_
        have hsub : (k : ℝ) - (k : ℝ) = 0 := sub_self _
        rw [← hsub]
        exact (continuousWithinAt_id.sub continuousWithinAt_const).tendsto
      rw [← hg0]
      exact hlim.congr' (hev.mono fun s hs ↦ hs.symm)
    rw [← hval] at hleft hright
    have hunion : ContinuousWithinAt (concatCurve u v) (Iic (k : ℝ) ∪ Ici (k : ℝ)) (k : ℝ) :=
      (continuousWithinAt_Iio_iff_Iic.mp hleft).union (continuousWithinAt_Ioi_iff_Ici.mp hright)
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
  · have hnot : ∀ k : ℤ, t ≠ (k : ℝ) := fun k h ↦ hInt ⟨k, h⟩
    have hfl_lt : ((⌊t⌋ : ℤ) : ℝ) < t :=
      lt_of_le_of_ne (Int.floor_le t) (Ne.symm (hnot ⌊t⌋))
    have hfl_gt : t < ((⌊t⌋ + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one t
    have hev : ∀ᶠ s in 𝓝 t, concatCurve u v s = g (s - (⌊t⌋ : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hfl_lt hfl_gt] with s hs
      have hfl : ⌊s⌋ = ⌊t⌋ := by
        rw [Int.floor_eq_iff]
        exact ⟨hs.1.le, by simpa [Int.cast_add, Int.cast_one] using hs.2⟩
      simp only [concatCurve, Int.fract, hfl, g]
    have hcont_shift : ContinuousAt (fun s : ℝ ↦ g (s - (⌊t⌋ : ℝ))) t :=
      hg_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    exact hcont_shift.congr_of_eventuallyEq hev

private def concatVel (u v : PiecewiseSmoothLoop I N) (t : ℝ) :
    TangentSpace I (concatCurve u v t) :=
  if h : Int.fract t ≤ 1 / 2 then
    (congrArg (TangentSpace I) (concatCurve_of_le u v h)).mpr
      ((2 : ℝ) • u.vel (2 * Int.fract t))
  else
    (congrArg (TangentSpace I) (concatCurve_of_not_le u v h)).mpr
      ((2 : ℝ) • v.vel (2 * Int.fract t - 1))

private lemma concat_eval_pullback (u v : PiecewiseSmoothLoop I N)
    (θ : SmoothForm I N ℝ 1) (t : ℝ) :
    θ.1 (concatCurve u v t) ![concatVel u v t] =
      if Int.fract t ≤ 1 / 2 then
        2 * θ.1 (u (2 * Int.fract t)) ![u.vel (2 * Int.fract t)]
      else
        2 * θ.1 (v (2 * Int.fract t - 1)) ![v.vel (2 * Int.fract t - 1)] := by
  by_cases h : Int.fract t ≤ 1 / 2
  · simp only [concatVel, h, ↓reduceDIte, ↓reduceIte]
    have hp : concatCurve u v t = u (2 * Int.fract t) := concatCurve_of_le u v h
    revert hp
    generalize concatCurve u v t = x
    rintro rfl
    simp only [Eq.mpr]
    exact altMap_fin1_smul (θ.1 (u (2 * Int.fract t))) 2 (u.vel (2 * Int.fract t))
  · simp only [concatVel, h, ↓reduceDIte, ↓reduceIte]
    have hp : concatCurve u v t = v (2 * Int.fract t - 1) := concatCurve_of_not_le u v h
    revert hp
    generalize concatCurve u v t = x
    rintro rfl
    simp only [Eq.mpr]
    exact altMap_fin1_smul (θ.1 (v (2 * Int.fract t - 1))) 2 (v.vel (2 * Int.fract t - 1))

omit [IsManifold I ∞ N] in
private lemma mfderiv_extChartAt_congr_mpr
    (x : N) {p q : N} (hp : p = q) (w : TangentSpace I q) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) p ((congrArg (TangentSpace I) hp).mpr w) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) q w := by
  subst hp
  rfl

omit [IsManifold I ∞ N] in
private lemma hasMFDerivAt_congr_eq_mpr
    {f g : ℝ → N} {t : ℝ} (heq : f =ᶠ[𝓝 t] g) (ht : f t = g t)
    {v : TangentSpace I (g t)}
    (hg : HasMFDerivAt 𝓘(ℝ) I g t ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) :
    HasMFDerivAt 𝓘(ℝ) I f t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((congrArg (TangentSpace I) ht).mpr v)) := by
  have h1 := hg.congr_of_eventuallyEq heq
  revert ht
  generalize f t = y
  rintro rfl
  exact h1

private lemma qmp_two_mul_sub (d₀ : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (fun t : ℝ ↦ 2 * (t - d₀)) volume volume := by
  have h1 := (MeasureTheory.Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    two_ne_zero).comp
      (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) d₀).quasiMeasurePreserving
  simpa only [Function.comp_def, smul_eq_mul] using h1

private lemma concatCurve_even_eq (u v : PiecewiseSmoothLoop I N) (m : ℤ) {t : ℝ}
    (ht : t ∈ Icc (m : ℝ) ((m : ℝ) + 1 / 2)) :
    concatCurve u v t = u (2 * (t - (m : ℝ))) := by
  by_cases hlt : t < (m : ℝ) + 1 / 2
  · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1, by linarith⟩
    have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
    have hle : Int.fract t ≤ 1 / 2 := by linarith
    rw [concatCurve_of_le u v hle, hfr]
  · have heq : t = (m : ℝ) + 1 / 2 := le_antisymm ht.2 (not_lt.mp hlt)
    subst heq
    have hfl : ⌊(m : ℝ) + 1 / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract ((m : ℝ) + 1 / 2) = 1 / 2 := by rw [Int.fract, hfl]; ring
    rw [concatCurve_of_le u v (by linarith), hfr]
    congr 1
    ring

private lemma concatCurve_odd_eq (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0) (m : ℤ) {t : ℝ}
    (ht : t ∈ Icc ((m : ℝ) + 1 / 2) ((m : ℝ) + 1)) :
    concatCurve u v t = v (2 * (t - ((m : ℝ) + 1 / 2))) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have hfl : ⌊(m : ℝ) + 1 / 2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract ((m : ℝ) + 1 / 2) = 1 / 2 := by rw [Int.fract, hfl]; ring
    rw [concatCurve_of_le u v (by linarith), hfr]
    have h1 : u (2 * (1 / 2 : ℝ)) = u 0 := by simpa using u.periodic 0
    have h2 : v (2 * ((m : ℝ) + 1 / 2 - ((m : ℝ) + 1 / 2))) = v 0 := by simp
    rw [h1, h2, huv]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : Int.fract ((m : ℝ) + 1) = 0 := by
        rw [← Int.cast_one, ← Int.cast_add, Int.fract_intCast]
      rw [concatCurve_of_le u v (by linarith), hfl, mul_zero]
      have hv1 : v (2 * ((m : ℝ) + 1 - ((m : ℝ) + 1 / 2))) = v (0 + 1) := by ring_nf
      rw [hv1, v.periodic 0, huv]
    · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, hlt⟩
      have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
      have hnle : ¬ Int.fract t ≤ 1 / 2 := by linarith
      rw [concatCurve_of_not_le u v hnle, hfr]
      congr 1
      ring

private lemma concat_chart_vel_even_ae (u v : PiecewiseSmoothLoop I N) (x : N) (m : ℤ)
    {c d : ℝ} (hc : (m : ℝ) ≤ c) (hd : d ≤ (m : ℝ) + 1 / 2) :
    ∀ᵐ t ∂(volume.restrict (Icc c d)),
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E) =
        (2 : ℝ) • (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u (2 * (t - (m : ℝ))))
          (u.vel (2 * (t - (m : ℝ)))) : E) := by
  have hne : ∀ᵐ t ∂volume, t ≠ (m : ℝ) + 1 / 2 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht htne
  have ht_lt : t < (m : ℝ) + 1 / 2 := lt_of_le_of_ne (ht.2.trans hd) htne
  have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨hc.trans ht.1, by linarith⟩
  have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
  have hle : Int.fract t ≤ 1 / 2 := by linarith
  simp only [concatVel, hle, ↓reduceDIte]
  rw [mfderiv_extChartAt_congr_mpr x (concatCurve_of_le u v hle)
    ((2 : ℝ) • u.vel (2 * Int.fract t)), map_smul, hfr]

private lemma concat_chart_vel_odd_ae (u v : PiecewiseSmoothLoop I N) (x : N) (m : ℤ)
    {c d : ℝ} (hc : (m : ℝ) + 1 / 2 ≤ c) (hd : d ≤ (m : ℝ) + 1) :
    ∀ᵐ t ∂(volume.restrict (Icc c d)),
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E) =
        (2 : ℝ) • (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (v (2 * (t - ((m : ℝ) + 1 / 2))))
          (v.vel (2 * (t - ((m : ℝ) + 1 / 2)))) : E) := by
  have hne1 : ∀ᵐ t ∂volume, t ≠ (m : ℝ) + 1 / 2 := ae_iff.mpr (by simp)
  have hne2 : ∀ᵐ t ∂volume, t ≠ (m : ℝ) + 1 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne1,
    ae_restrict_of_ae hne2] with t ht htne1 htne2
  have ht_gt : (m : ℝ) + 1 / 2 < t := lt_of_le_of_ne (hc.trans ht.1) htne1.symm
  have ht_lt : t < (m : ℝ) + 1 := lt_of_le_of_ne (ht.2.trans hd) htne2
  have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, ht_lt⟩
  have hfr : Int.fract t = t - (m : ℝ) := by rw [Int.fract, hfl]
  have hnle : ¬ Int.fract t ≤ 1 / 2 := by linarith
  simp only [concatVel, hnle, ↓reduceDIte]
  have harg : 2 * Int.fract t - 1 = 2 * (t - ((m : ℝ) + 1 / 2)) := by rw [hfr]; ring
  rw [mfderiv_extChartAt_congr_mpr x (concatCurve_of_not_le u v hnle)
    ((2 : ℝ) • v.vel (2 * Int.fract t - 1)), map_smul, harg]

private lemma memLp_comp_two_mul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {c d d₀ : ℝ} (hcd : c ≤ d)
    (hg : MemLp g 2 (volume.restrict (Icc (2 * (c - d₀)) (2 * (d - d₀))))) :
    MemLp (fun t : ℝ ↦ (2 : ℝ) • g (2 * (t - d₀))) 2 (volume.restrict (Icc c d)) := by
  let φ : ℝ → ℝ := fun t ↦ 2 * (t - d₀)
  have hmaps : MapsTo φ (Icc c d) (Icc (2 * (c - d₀)) (2 * (d - d₀))) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hqmp := (qmp_two_mul_sub d₀).restrict (s := Icc c d) hmaps
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (2 : ℝ) • g (2 * (t - d₀)))
      (volume.restrict (Icc c d)) :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).const_smul (2 : ℝ)
  have hint_sq : IntervalIntegrable (fun y : ℝ ↦ ‖g y‖ ^ 2) volume
      (2 * (c - d₀)) (2 * (d - d₀)) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hint_shift : IntervalIntegrable (fun t : ℝ ↦ 4 * ‖g (2 * (t - d₀))‖ ^ 2)
      volume c d := by
    have h1 := (hint_sq.comp_mul_left (c := (2 : ℝ))).comp_sub_right d₀
    have heq : (fun t : ℝ ↦ 4 * ‖g (2 * (t - d₀))‖ ^ 2) =
        fun t : ℝ ↦ (4 : ℝ) * ((fun x ↦ ‖g (2 * x)‖ ^ 2) (t - d₀)) := by
      ext t
      congr 1
    rw [heq]
    convert h1.const_mul (4 : ℝ) using 1 <;> ring
  have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖(2 : ℝ) • g (2 * (t - d₀))‖ ^ 2) (Icc c d)
      volume := by
    have hle : (fun t : ℝ ↦ ‖(2 : ℝ) • g (2 * (t - d₀))‖ ^ 2) =
        fun t : ℝ ↦ 4 * ‖g (2 * (t - d₀))‖ ^ 2 := by
      ext t
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      ring
    rw [hle, ← intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    exact hint_shift
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint_norm

private lemma concat_chart_block (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0) (x : N)
    {k : ℤ} {c d : ℝ} (hcd : c ≤ d) (hc : (k : ℝ) / 2 ≤ c) (hd : d ≤ ((k : ℝ) + 1) / 2)
    (hsrc : ∀ t ∈ Icc c d, concatCurve u v t ∈ (chartAt H x).source) :
    MemLp (fun t : ℝ ↦
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E))
      2 (volume.restrict (Icc c d)) ∧
    (∀ [CompleteSpace E],
      ∫ t in c..d,
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E) =
          extChartAt I x (concatCurve u v d) - extChartAt I x (concatCurve u v c)) := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hcm : (m : ℝ) ≤ c := by push_cast at hc; linarith
    have hdm : d ≤ (m : ℝ) + 1 / 2 := by push_cast at hd; linarith
    have hev_src : ∀ y ∈ Icc (2 * (c - (m : ℝ))) (2 * (d - (m : ℝ))),
        u y ∈ (chartAt H x).source := fun y hy ↦ by
      let t := y / 2 + (m : ℝ)
      have ht : t ∈ Icc c d := ⟨by dsimp [t]; linarith [hy.1], by dsimp [t]; linarith [hy.2]⟩
      have hcc := hsrc t ht
      rwa [concatCurve_even_eq u v m ⟨hcm.trans ht.1, ht.2.trans hdm⟩,
        show 2 * (t - (m : ℝ)) = y by dsimp [t]; ring] at hcc
    have hae := concat_chart_vel_even_ae u v x m hcm hdm
    have hmem : MemLp (fun t : ℝ ↦
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E))
        2 (volume.restrict (Icc c d)) := by
      refine (memLp_comp_two_mul_sub hcd (u.memLp_in_chart x _ _ (by linarith) hev_src)).ae_eq ?_
      exact hae.mono fun _ ht ↦ ht.symm
    refine ⟨hmem, fun [CompleteSpace E] ↦ ?_⟩
    let G : ℝ → E := fun t ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x)
      (concatCurve u v t) (concatVel u v t)
    let g : ℝ → E := fun y ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x) (u y) (u.vel y)
    have hae_int : ∀ᵐ t ∂volume, t ∈ Ι c d → G t = (2 : ℝ) • g (2 * (t - (m : ℝ))) := by
      have hae' : ∀ᵐ t ∂(volume.restrict (Icc c d)), _ := hae
      rw [ae_restrict_iff' measurableSet_Icc] at hae'
      refine hae'.mono fun t ht hmem_ioc ↦ ht ?_
      rw [uIoc_of_le hcd] at hmem_ioc
      exact Ioc_subset_Icc_self hmem_ioc
    change ∫ t in c..d, G t = _
    rw [intervalIntegral.integral_congr_ae hae_int,
      intervalIntegral.integral_smul (2 : ℝ) (fun t : ℝ ↦ g (2 * (t - (m : ℝ)))),
      intervalIntegral.integral_comp_sub_right (fun s ↦ g (2 * s)) (m : ℝ),
      intervalIntegral.integral_comp_mul_left g two_ne_zero]
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    have hint_u := u.integral_in_chart x (2 * (c - (m : ℝ))) (2 * (d - (m : ℝ)))
      (by linarith) hev_src (2 * (c - (m : ℝ))) ⟨le_rfl, by linarith⟩
      (2 * (d - (m : ℝ))) ⟨by linarith, le_rfl⟩
    change ∫ y in (2 * (c - (m : ℝ)))..(2 * (d - (m : ℝ))), g y = _ at hint_u
    rw [hint_u,
      concatCurve_even_eq u v m ⟨hcm.trans hcd, hdm⟩,
      concatCurve_even_eq u v m ⟨hcm, hcd.trans hdm⟩]
  · have hcm : (m : ℝ) + 1 / 2 ≤ c := by push_cast at hc; linarith
    have hdm : d ≤ (m : ℝ) + 1 := by push_cast at hd; linarith
    have hodd_src : ∀ y ∈ Icc (2 * (c - ((m : ℝ) + 1 / 2))) (2 * (d - ((m : ℝ) + 1 / 2))),
        v y ∈ (chartAt H x).source := fun y hy ↦ by
      let t := y / 2 + ((m : ℝ) + 1 / 2)
      have ht : t ∈ Icc c d := ⟨by dsimp [t]; linarith [hy.1], by dsimp [t]; linarith [hy.2]⟩
      have hcc := hsrc t ht
      rwa [concatCurve_odd_eq u v huv m ⟨hcm.trans ht.1, ht.2.trans hdm⟩,
        show 2 * (t - ((m : ℝ) + 1 / 2)) = y by dsimp [t]; ring] at hcc
    have hae := concat_chart_vel_odd_ae u v x m hcm hdm
    have hmem : MemLp (fun t : ℝ ↦
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E))
        2 (volume.restrict (Icc c d)) := by
      refine (memLp_comp_two_mul_sub hcd (v.memLp_in_chart x _ _ (by linarith) hodd_src)).ae_eq ?_
      exact hae.mono fun _ ht ↦ ht.symm
    refine ⟨hmem, fun [CompleteSpace E] ↦ ?_⟩
    let G : ℝ → E := fun t ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x)
      (concatCurve u v t) (concatVel u v t)
    let g : ℝ → E := fun y ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x) (v y) (v.vel y)
    have hae_int : ∀ᵐ t ∂volume, t ∈ Ι c d →
        G t = (2 : ℝ) • g (2 * (t - ((m : ℝ) + 1 / 2))) := by
      have hae' : ∀ᵐ t ∂(volume.restrict (Icc c d)), _ := hae
      rw [ae_restrict_iff' measurableSet_Icc] at hae'
      refine hae'.mono fun t ht hmem_ioc ↦ ht ?_
      rw [uIoc_of_le hcd] at hmem_ioc
      exact Ioc_subset_Icc_self hmem_ioc
    change ∫ t in c..d, G t = _
    rw [intervalIntegral.integral_congr_ae hae_int,
      intervalIntegral.integral_smul (2 : ℝ) (fun t : ℝ ↦ g (2 * (t - ((m : ℝ) + 1 / 2)))),
      intervalIntegral.integral_comp_sub_right (fun s ↦ g (2 * s)) ((m : ℝ) + 1 / 2),
      intervalIntegral.integral_comp_mul_left g two_ne_zero]
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    have hint_v := v.integral_in_chart x (2 * (c - ((m : ℝ) + 1 / 2))) (2 * (d - ((m : ℝ) + 1 / 2)))
      (by linarith) hodd_src (2 * (c - ((m : ℝ) + 1 / 2))) ⟨le_rfl, by linarith⟩
      (2 * (d - ((m : ℝ) + 1 / 2))) ⟨by linarith, le_rfl⟩
    change ∫ y in (2 * (c - ((m : ℝ) + 1 / 2)))..(2 * (d - ((m : ℝ) + 1 / 2))), g y = _ at hint_v
    rw [hint_v,
      concatCurve_odd_eq u v huv m ⟨hcm.trans hcd, hdm⟩,
      concatCurve_odd_eq u v huv m ⟨hcm, hcd.trans hdm⟩]

private lemma concat_chart_induction (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0) (x : N)
    (n : ℕ) : ∀ c d : ℝ, c ≤ d → ⌈2 * d⌉ - ⌊2 * c⌋ ≤ (n : ℤ) →
    (∀ t ∈ Icc c d, concatCurve u v t ∈ (chartAt H x).source) →
    MemLp (fun t : ℝ ↦
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E))
      2 (volume.restrict (Icc c d)) ∧
    (∀ [CompleteSpace E],
      ∫ t in c..d,
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E) =
          extChartAt I x (concatCurve u v d) - extChartAt I x (concatCurve u v c)) := by
  induction n with
  | zero =>
    intro c d hcd hn hsrc
    have hc_le : (⌊2 * c⌋ : ℝ) / 2 ≤ c := by
      linarith [Int.floor_le (2 * c)]
    have hd_le : d ≤ ((⌊2 * c⌋ : ℝ) + 1) / 2 := by
      have hceil : ⌈2 * d⌉ ≤ ⌊2 * c⌋ := by omega
      have hle1 : (2 * d : ℝ) ≤ (⌈2 * d⌉ : ℝ) := Int.le_ceil (2 * d)
      have hle2 : (⌈2 * d⌉ : ℝ) ≤ (⌊2 * c⌋ : ℝ) := by exact_mod_cast hceil
      linarith
    exact concat_chart_block u v huv x hcd hc_le hd_le hsrc
  | succ n ih =>
    intro c d hcd hn hsrc
    let s : ℝ := ((⌊2 * c⌋ : ℝ) + 1) / 2
    by_cases hds : d ≤ s
    · have hc_le : (⌊2 * c⌋ : ℝ) / 2 ≤ c := by linarith [Int.floor_le (2 * c)]
      exact concat_chart_block u v huv x hcd hc_le hds hsrc
    · have hlt : s < d := not_le.mp hds
      have hcs : c ≤ s := by
        have := Int.lt_floor_add_one (2 * c)
        dsimp [s]
        linarith
      have hc_le : (⌊2 * c⌋ : ℝ) / 2 ≤ c := by linarith [Int.floor_le (2 * c)]
      have h_left := concat_chart_block u v huv x hcs hc_le le_rfl
        fun t ht ↦ hsrc t ⟨ht.1, ht.2.trans hlt.le⟩
      have hfl_s : ⌊2 * s⌋ = ⌊2 * c⌋ + 1 := by
        have h2s : 2 * s = ((⌊2 * c⌋ + 1 : ℤ) : ℝ) := by dsimp [s]; push_cast; ring
        rw [h2s, Int.floor_intCast]
      have hn_right : ⌈2 * d⌉ - ⌊2 * s⌋ ≤ (n : ℤ) := by omega
      have h_right := ih s d hlt.le hn_right fun t ht ↦ hsrc t ⟨hcs.trans ht.1, ht.2⟩
      have hmem : MemLp (fun t : ℝ ↦
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (concatCurve u v t) (concatVel u v t) : E))
          2 (volume.restrict (Icc c d)) := by
        refine (MeasureTheory.memLp_add_measure.mpr ⟨h_left.1, h_right.1⟩).mono_measure ?_
        have hunion : Icc c d = Icc c s ∪ Icc s d := (Set.Icc_union_Icc_eq_Icc hcs hlt.le).symm
        rw [hunion]
        exact MeasureTheory.Measure.restrict_union_le _ _
      refine ⟨hmem, fun [CompleteSpace E] ↦ ?_⟩
      let G : ℝ → E := fun t ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x)
        (concatCurve u v t) (concatVel u v t)
      have hint1 : IntervalIntegrable G volume c s := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcs]
        exact h_left.1.integrable (by norm_num)
      have hint2 : IntervalIntegrable G volume s d := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
        exact h_right.1.integrable (by norm_num)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h_left.2, h_right.2]
      abel

private lemma concatCurve_ae_hasMFDerivAt (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0) :
    ∀ᵐ t ∂volume, HasMFDerivAt 𝓘(ℝ) I (concatCurve u v) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (concatVel u v t)) := by
  have hu_all : ∀ᵐ t ∂volume, ∀ m : ℤ,
      HasMFDerivAt 𝓘(ℝ) I u.toFun (2 * (t - (m : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (u.vel (2 * (t - (m : ℝ))))) :=
    MeasureTheory.ae_all_iff.mpr fun m ↦ (qmp_two_mul_sub (m : ℝ)).ae u.ae_hasMFDerivAt
  have hv_all : ∀ᵐ t ∂volume, ∀ m : ℤ,
      HasMFDerivAt 𝓘(ℝ) I v.toFun (2 * (t - ((m : ℝ) + 1 / 2)))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (v.vel (2 * (t - ((m : ℝ) + 1 / 2))))) :=
    MeasureTheory.ae_all_iff.mpr fun m ↦ (qmp_two_mul_sub ((m : ℝ) + 1 / 2)).ae v.ae_hasMFDerivAt
  have hnot_half : ∀ᵐ t ∂volume, t ∉ Set.range (fun k : ℤ ↦ (k : ℝ) / 2) := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ t ∉ Set.range (fun k : ℤ ↦ (k : ℝ) / 2)} =
        Set.range (fun k : ℤ ↦ (k : ℝ) / 2) := by
      ext t
      simp
    rw [hset]
    exact (Set.countable_range (fun k : ℤ ↦ (k : ℝ) / 2)).measure_zero volume
  filter_upwards [hu_all, hv_all, hnot_half] with t hu hv hnh
  let m : ℤ := ⌊t⌋
  have hm_ne : t ≠ (m : ℝ) := fun h ↦ hnh ⟨2 * m, by push_cast; linarith⟩
  have hm_half_ne : t ≠ (m : ℝ) + 1 / 2 := fun h ↦ hnh ⟨2 * m + 1, by push_cast; linarith⟩
  have hm_lt : (m : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) hm_ne.symm
  have ht_lt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
  rcases lt_or_gt_of_ne hm_half_ne with h_even | h_odd
  · have hmem : Ioo (m : ℝ) ((m : ℝ) + 1 / 2) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨hm_lt, h_even⟩
    have hev : concatCurve u v =ᶠ[𝓝 t] fun s ↦ u (2 * (s - (m : ℝ))) :=
      Filter.eventually_of_mem hmem fun s hs ↦ concatCurve_even_eq u v m ⟨hs.1.le, hs.2.le⟩
    have hfl : Int.fract t = t - (m : ℝ) := by rw [Int.fract]
    have hle : Int.fract t ≤ 1 / 2 := by linarith
    have hdf : HasDerivAt (fun s : ℝ ↦ 2 * (s - (m : ℝ))) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const (m : ℝ)).const_mul 2
    have hcomp : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ u (2 * (s - (m : ℝ)))) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((2 : ℝ) • u.vel (2 * (t - (m : ℝ))))) := by
      have hc := (hu m).comp t hdf.hasFDerivAt.hasMFDerivAt
      have heq_clm : (((ContinuousLinearMap.id ℝ ℝ).smulRight (u.vel (2 * (t - (m : ℝ))))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ))) =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight ((2 : ℝ) • u.vel (2 * (t - (m : ℝ)))) :
            TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (u (2 * (t - (m : ℝ))))) := by
        refine ContinuousLinearMap.ext_ring ?_
        simp [smul_comm]
      exact (congrArg (fun f ↦ HasMFDerivAt 𝓘(ℝ) I (fun s ↦ u (2 * (s - (m : ℝ)))) t f)
        heq_clm).mp hc
    simp only [concatVel, hle, ↓reduceDIte]
    have hcomp' : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ u (2 * (s - (m : ℝ)))) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((2 : ℝ) • u.vel (2 * Int.fract t))) := by
      rwa [hfl]
    exact hasMFDerivAt_congr_eq_mpr hev (concatCurve_of_le u v hle) hcomp'
  · have hmem : Ioo ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨h_odd, ht_lt⟩
    have hev : concatCurve u v =ᶠ[𝓝 t] fun s ↦ v (2 * (s - ((m : ℝ) + 1 / 2))) :=
      Filter.eventually_of_mem hmem fun s hs ↦
        concatCurve_odd_eq u v huv m ⟨hs.1.le, hs.2.le⟩
    have hfl : Int.fract t = t - (m : ℝ) := by rw [Int.fract]
    have hnle : ¬ Int.fract t ≤ 1 / 2 := by linarith
    have hdf : HasDerivAt (fun s : ℝ ↦ 2 * (s - ((m : ℝ) + 1 / 2))) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const ((m : ℝ) + 1 / 2)).const_mul 2
    have hcomp : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ v (2 * (s - ((m : ℝ) + 1 / 2)))) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          ((2 : ℝ) • v.vel (2 * (t - ((m : ℝ) + 1 / 2))))) := by
      have hc := (hv m).comp t hdf.hasFDerivAt.hasMFDerivAt
      have heq_clm : (((ContinuousLinearMap.id ℝ ℝ).smulRight
            (v.vel (2 * (t - ((m : ℝ) + 1 / 2))))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ))) =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight
            ((2 : ℝ) • v.vel (2 * (t - ((m : ℝ) + 1 / 2)))) :
            TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (v (2 * (t - ((m : ℝ) + 1 / 2))))) := by
        refine ContinuousLinearMap.ext_ring ?_
        simp [smul_comm]
      exact (congrArg (fun f ↦
        HasMFDerivAt 𝓘(ℝ) I (fun s ↦ v (2 * (s - ((m : ℝ) + 1 / 2)))) t f) heq_clm).mp hc
    simp only [concatVel, hnle, ↓reduceDIte]
    have harg : 2 * (t - ((m : ℝ) + 1 / 2)) = 2 * Int.fract t - 1 := by rw [hfl]; ring
    have hcomp' : HasMFDerivAt 𝓘(ℝ) I (fun s : ℝ ↦ v (2 * (s - ((m : ℝ) + 1 / 2)))) t
        ((ContinuousLinearMap.id ℝ ℝ).smulRight ((2 : ℝ) • v.vel (2 * Int.fract t - 1))) := by
      rwa [← harg]
    have hpt : concatCurve u v t = v (2 * (t - ((m : ℝ) + 1 / 2))) := by
      rw [concatCurve_of_not_le u v hnle, harg]
    have hfin := hasMFDerivAt_congr_eq_mpr hev hpt hcomp'
    have heq_vel : (congrArg (TangentSpace I) hpt).mpr ((2 : ℝ) • v.vel (2 * Int.fract t - 1)) =
        (congrArg (TangentSpace I) (concatCurve_of_not_le u v hnle)).mpr
          ((2 : ℝ) • v.vel (2 * Int.fract t - 1)) := by
      have aux : ∀ {q1 q2 : N} (hq : q1 = q2) (h1 : concatCurve u v t = q1)
          (h2 : concatCurve u v t = q2) (w : E),
          (congrArg (TangentSpace I) h1).mpr w = (congrArg (TangentSpace I) h2).mpr w := by
        intro q1 q2 hq h1 h2 w; subst hq; rfl
      exact aux (congrArg v harg) hpt (concatCurve_of_not_le u v hnle) _
    exact heq_vel ▸ hfin

/-- **Loop concatenation `u # v`** of two loops `u, v ∈ ℒ^{1,2}` with common basepoint
`u(0) = v(0)`:
`(u # v)(t) = u(2t)` for `0 ≤ t ≤ 1/2` and `v(2t - 1)` for `1/2 ≤ t ≤ 1`. -/
def loopConcat (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0) :
    PiecewiseSmoothLoop I N where
  toFun := concatCurve u v
  continuous := concatCurve_continuous u v huv
  periodic := concatCurve_periodic u v
  vel := concatVel u v
  ae_hasMFDerivAt := concatCurve_ae_hasMFDerivAt u v huv
  memLp_in_chart x a b hab hsrc :=
    (concat_chart_induction u v huv x (Int.toNat (⌈2 * b⌉ - ⌊2 * a⌋)) a b hab
      (Int.self_le_toNat _) hsrc).1
  integral_in_chart x a b _ hsrc t₀ ht₀ t₁ ht₁ := by
    rcases le_total t₀ t₁ with h01 | h10
    · exact (concat_chart_induction u v huv x (Int.toNat (⌈2 * t₁⌉ - ⌊2 * t₀⌋)) t₀ t₁ h01
        (Int.self_le_toNat _) fun t ht ↦ hsrc t ⟨ht₀.1.trans ht.1, ht.2.trans ht₁.2⟩).2
    · let G : ℝ → E := fun t ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x)
        (concatCurve u v t) (concatVel u v t)
      change ∫ t in t₀..t₁, G t = _
      rw [intervalIntegral.integral_symm]
      have h := (concat_chart_induction u v huv x (Int.toNat (⌈2 * t₀⌉ - ⌊2 * t₁⌋)) t₁ t₀ h10
        (Int.self_le_toNat _) fun t ht ↦ hsrc t ⟨ht₁.1.trans ht.1, ht.2.trans ht₀.2⟩).2
      change ∫ t in t₁..t₀, G t = _ at h
      rw [h, neg_sub]
  integrable_pullback θ := by
    have h1_int : IntervalIntegrable (fun t : ℝ ↦ 2 * θ.1 (u (2 * t)) ![u.vel (2 * t)])
        volume 0 (1 / 2) := by
      have h := (u.integrable_pullback θ).comp_mul_left (c := (2 : ℝ))
      simpa [mul_comm] using h.const_mul (2 : ℝ)
    have h2_int : IntervalIntegrable
        (fun t : ℝ ↦ 2 * θ.1 (v (2 * t - 1)) ![v.vel (2 * t - 1)]) volume (1 / 2) 1 := by
      have hv := (v.integrable_pullback θ).comp_mul_left (c := (2 : ℝ))
      have hv_shift := hv.comp_sub_right (1 / 2 : ℝ)
      have heq : (fun t : ℝ ↦ 2 * θ.1 (v (2 * t - 1)) ![v.vel (2 * t - 1)]) =
          fun t : ℝ ↦ (2 : ℝ) * ((fun y ↦ θ.1 (v y) ![v.vel y]) (2 * (t - 1 / 2))) := by
        ext t
        congr 1
        have harg : 2 * t - 1 = 2 * (t - 1 / 2) := by ring
        rw [harg]
      rw [heq]
      convert hv_shift.const_mul (2 : ℝ) using 1 <;> norm_num
    refine IntervalIntegrable.trans ?_ ?_ (b := (1 / 2 : ℝ))
    · refine h1_int.congr_ae ?_
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ ?_
      dsimp only
      have hfl : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, by linarith [ht.2]⟩
      rw [concat_eval_pullback, hfl]
      simp only [ht.2, ↓reduceIte]
    · refine h2_int.congr_ae ?_
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have hne1 : ∀ᵐ t ∂volume.restrict (Ioc (1 / 2 : ℝ) 1), t ≠ (1 : ℝ) :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with t ht ht1
      have hfl : Int.fract t = t :=
        Int.fract_eq_self.mpr ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩
      rw [concat_eval_pullback, hfl]
      simp only [not_le.mpr ht.1, ↓reduceIte]

/-- Additivity of pullback `1`-form integrals under loop concatenation:
`∫₀¹ (u # v)^* θ = ∫₀¹ u^* θ + ∫₀¹ v^* θ`. -/
theorem pullbackIntegral_loopConcat (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0)
    (θ : SmoothForm I N ℝ 1) :
    (loopConcat u v huv).pullbackIntegral θ = u.pullbackIntegral θ + v.pullbackIntegral θ := by
  have hint := (loopConcat u v huv).integrable_pullback θ
  have hsub1 : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hsub2 : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num)
  have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  rw [PiecewiseSmoothLoop.pullbackIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      θ.1 (loopConcat u v huv t) ![(loopConcat u v huv).vel t] = u.pullbackIntegral θ := by
    have hae : ∀ t ∈ Ι (0 : ℝ) (1 / 2 : ℝ),
        θ.1 (loopConcat u v huv t) ![(loopConcat u v huv).vel t] =
          2 * θ.1 (u (2 * t)) ![u.vel (2 * t)] := fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have hfl : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, by linarith [ht.2]⟩
      change θ.1 (concatCurve u v t) ![concatVel u v t] = _
      rw [concat_eval_pullback, hfl]
      simp only [ht.2, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae),
      intervalIntegral.integral_const_mul (2 : ℝ) (fun t : ℝ ↦ θ.1 (u (2 * t)) ![u.vel (2 * t)]),
      intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ θ.1 (u y) ![u.vel y]) two_ne_zero,
      mul_zero, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, smul_eq_mul,
      mul_inv_cancel_left₀ two_ne_zero]
    rfl
  have h2 : ∫ t in (1 / 2 : ℝ)..(1 : ℝ),
      θ.1 (loopConcat u v huv t) ![(loopConcat u v huv).vel t] = v.pullbackIntegral θ := by
    have hae : ∀ᵐ t ∂volume, t ∈ Ι (1 / 2 : ℝ) (1 : ℝ) →
        θ.1 (loopConcat u v huv t) ![(loopConcat u v huv).vel t] =
          2 * θ.1 (v (2 * t - 1)) ![v.vel (2 * t - 1)] := by
      filter_upwards [hne1] with t ht1 ht
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      have hfl : Int.fract t = t :=
        Int.fract_eq_self.mpr ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩
      change θ.1 (concatCurve u v t) ![concatVel u v t] = _
      rw [concat_eval_pullback, hfl]
      simp only [not_le.mpr ht.1, ↓reduceIte]
    have hshift : ∫ t in (1 / 2 : ℝ)..(1 : ℝ),
        2 * θ.1 (v (2 * t - 1)) ![v.vel (2 * t - 1)] = v.pullbackIntegral θ := by
      have heq2 : (fun t : ℝ ↦ 2 * θ.1 (v (2 * (t - 1 / 2))) ![v.vel (2 * (t - 1 / 2))]) =
          fun t : ℝ ↦ 2 * θ.1 (v (2 * t - 1)) ![v.vel (2 * t - 1)] := by
        ext t
        congr 1
        have harg : 2 * (t - 1 / 2) = 2 * t - 1 := by ring
        rw [harg]
      rw [← heq2,
        intervalIntegral.integral_const_mul (2 : ℝ)
          (fun t : ℝ ↦ θ.1 (v (2 * (t - 1 / 2))) ![v.vel (2 * (t - 1 / 2))]),
        intervalIntegral.integral_comp_sub_right
          (fun s : ℝ ↦ (fun y : ℝ ↦ θ.1 (v y) ![v.vel y]) (2 * s)) (1 / 2 : ℝ),
        intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ θ.1 (v y) ![v.vel y]) two_ne_zero]
      rw [PiecewiseSmoothLoop.pullbackIntegral]
      norm_num
      ring
    rw [intervalIntegral.integral_congr_ae hae, hshift]
  rw [h1, h2]

/-- Mean value formula under loop concatenation:
`∫₀¹ f((u # v)(t)) dt = (1/2) (∫₀¹ f(u(t)) dt + ∫₀¹ f(v(t)) dt)`. -/
theorem meanValue_loopConcat (u v : PiecewiseSmoothLoop I N) (huv : u 0 = v 0)
    {f : N → ℝ} (hf : Continuous f) :
    (loopConcat u v huv).meanValue f = (1 / 2 : ℝ) * (u.meanValue f + v.meanValue f) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ f (loopConcat u v huv t)) volume 0 1 :=
    (hf.comp (loopConcat u v huv).continuous).intervalIntegrable 0 1
  have hsub1 : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hsub2 : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num)
  have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  rw [PiecewiseSmoothLoop.meanValue,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (loopConcat u v huv t) =
      (1 / 2 : ℝ) * u.meanValue f := by
    have hae : ∀ t ∈ Ι (0 : ℝ) (1 / 2 : ℝ),
        f (loopConcat u v huv t) = f (u (2 * t)) := fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have hfl : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, by linarith [ht.2]⟩
      change f (concatCurve u v t) = _
      simp only [concatCurve, hfl, ht.2, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae),
      intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ f (u y)) two_ne_zero]
    norm_num [PiecewiseSmoothLoop.meanValue]
  have h2 : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), f (loopConcat u v huv t) =
      (1 / 2 : ℝ) * v.meanValue f := by
    have hae : ∀ᵐ t ∂volume, t ∈ Ι (1 / 2 : ℝ) (1 : ℝ) →
        f (loopConcat u v huv t) = f (v (2 * (t - 1 / 2))) := by
      filter_upwards [hne1] with t ht1 ht
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      have hfl : Int.fract t = t :=
        Int.fract_eq_self.mpr ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩
      change f (concatCurve u v t) = _
      simp only [concatCurve, hfl, not_le.mpr ht.1, ↓reduceIte]
      congr 2
      ring
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ f (v (2 * s))) (1 / 2 : ℝ),
      intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ f (v y)) two_ne_zero]
    norm_num [PiecewiseSmoothLoop.meanValue]
  rw [h1, h2]
  ring

end ConcatenationAndChasSullivan

section ChasSullivanAction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- Zero-mean-Hamiltonian constraint `ℒ^{1,2}_H` on `PiecewiseSmoothLoop`. -/
def IsMeanZeroPWLoop (u : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) : Prop :=
  u.meanValue symplectizationHam = 0

variable (I) in
/-- Restricted negative area functional `𝔞^H(u) = -∫_{S¹} u^* λ` on `ℒ^{1,2}`. -/
def restrictedAreaActionPW (α : SmoothForm I M ℝ 1)
    (u : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) : ℝ :=
  -u.pullbackIntegral α.symplectization

variable (I) in
/-- Rabinowitz action functional `𝒜^H(u, τ) = -∫_{S¹} u^* λ + τ ∫₀¹ H(u) dt` on
`ℒ^{1,2} × ℝ`. -/
def rabinowitzActionPW (α : SmoothForm I M ℝ 1)
    (u : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (τ : ℝ) : ℝ :=
  -u.pullbackIntegral α.symplectization + τ * u.meanValue symplectizationHam

/-- Closure of `ℒ^{1,2}_H` under loop concatenation: if `u, v ∈ ℒ^{1,2}_H` satisfy
`u(0) = v(0)`, then `u # v ∈ ℒ^{1,2}_H`. -/
theorem isMeanZeroPWLoop_loopConcat
    {u v : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)} (huv : u 0 = v 0)
    (hu : IsMeanZeroPWLoop I u) (hv : IsMeanZeroPWLoop I v) :
    IsMeanZeroPWLoop I (loopConcat u v huv) := by
  rw [IsMeanZeroPWLoop, meanValue_loopConcat u v huv continuous_symplectizationHam, hu, hv]
  ring

/-- **Chas–Sullivan additivity of `𝔞^H` (Appendix A)**:
for any `u, v ∈ ℒ^{1,2}` with `u(0) = v(0)`,
`𝔞^H(u # v) = 𝔞^H(u) + 𝔞^H(v)`. -/
theorem restrictedAreaActionPW_loopConcat (α : SmoothForm I M ℝ 1)
    (u v : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (huv : u 0 = v 0) :
    restrictedAreaActionPW I α (loopConcat u v huv) =
      restrictedAreaActionPW I α u + restrictedAreaActionPW I α v := by
  rw [restrictedAreaActionPW, restrictedAreaActionPW, restrictedAreaActionPW,
    pullbackIntegral_loopConcat]
  ring

/-- Characterization of when `𝒜^H(u # v, ρ) = 𝒜^H(u, τ) + 𝒜^H(v, σ)` holds for a multiplier
`ρ ∈ ℝ`. -/
theorem rabinowitzActionPW_loopConcat_eq_iff (α : SmoothForm I M ℝ 1)
    (u v : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)) (huv : u 0 = v 0)
    (τ σ ρ : ℝ) :
    rabinowitzActionPW I α (loopConcat u v huv) ρ =
      rabinowitzActionPW I α u τ + rabinowitzActionPW I α v σ ↔
    ρ * ((1 / 2 : ℝ) * (u.meanValue symplectizationHam + v.meanValue symplectizationHam)) =
      τ * u.meanValue symplectizationHam + σ * v.meanValue symplectizationHam := by
  rw [rabinowitzActionPW, rabinowitzActionPW, rabinowitzActionPW,
    pullbackIntegral_loopConcat, meanValue_loopConcat u v huv continuous_symplectizationHam]
  constructor <;> intro h <;> linarith

/-- **Obstruction to Chas–Sullivan additivity of `𝒜^H` (Appendix A)**:
whenever `∫₀¹ H(u) dt + ∫₀¹ H(v) dt = 0` while `τ ∫₀¹ H(u) dt + σ ∫₀¹ H(v) dt ≠ 0`, there is
no Lagrange multiplier `ρ ∈ ℝ` making `𝒜^H(u # v, ρ) = 𝒜^H(u, τ) + 𝒜^H(v, σ)`. -/
theorem not_exists_rabinowitzActionPW_loopConcat_multiplier (α : SmoothForm I M ℝ 1)
    {u v : PiecewiseSmoothLoop (𝓘(ℝ).prod I) (ℝ × M)} (huv : u 0 = v 0)
    {τ σ : ℝ}
    (hsum : u.meanValue symplectizationHam + v.meanValue symplectizationHam = 0)
    (hne : τ * u.meanValue symplectizationHam + σ * v.meanValue symplectizationHam ≠ 0) :
    ¬ ∃ ρ : ℝ, rabinowitzActionPW I α (loopConcat u v huv) ρ =
      rabinowitzActionPW I α u τ + rabinowitzActionPW I α v σ := by
  rintro ⟨ρ, hρ⟩
  rw [rabinowitzActionPW_loopConcat_eq_iff, hsum, mul_zero, mul_zero] at hρ
  exact hne hρ.symm

end ChasSullivanAction

attribute [nolint defsWithUnderscore] loopReparam loopReverse loopIterate IsMeanZeroLoop
  restrictedAreaAction PiecewiseSmoothLoop.toFun PiecewiseSmoothLoop.vel loopConcat
  PiecewiseSmoothLoop.ofSmoothLoop PiecewiseSmoothLoop.pullbackIntegral
  PiecewiseSmoothLoop.meanValue IsMeanZeroPWLoop restrictedAreaActionPW rabinowitzActionPW
end Papers.arxiv_2202_00281

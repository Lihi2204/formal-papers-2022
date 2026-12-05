module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Nguyen Thanh Huong, Dang
   Quang Long, "Existence results and numerical solution of fully fourth order nonlinear
   functional differential equations", arXiv:2208.05685 (v1), https://arxiv.org/abs/2208.05685.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05685.Existence

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Continuous Iterative Method, Convergence, and Regularity Lift

Formalization of the continuous iterative method for the fourth-order clamped-beam functional
boundary value problem on $[0, 1]$, its contraction convergence estimate, the $C^2 \to C^6$
regularity lift across iterations, and uniform-in-$k$ $C^2$ derivative bounds on the continuous
iterates $\psi_k$ under standard Lean axioms.

## Main declarations

* Canonical initialization and continuous iterates: `canonicalPsiZero`, `iterPsi`, `iterU`,
  `iterUbar`, `iterY`, `iterYbar`, `iterV`, `iterVbar`, `iterZ`, `iterZbar`, together with
  invariance (`iterPsi_continuousOn`, `iterPsi_abs_le`) and derivative identifications on $[0, 1]$.
* Supremum norm on $[0, 1]$ and convergence estimate: `supNormIcc`, `iterErrorFactor`,
  `abs_iterPsi_sub_fixedPtPsi_le`, `thm2`, `thm2_of_bound`, and componentwise derivative bounds
  `abs_iterU_sub_exactSolU_le`, `abs_iterY_sub_deriv_le`,
  `abs_iterV_sub_iteratedDeriv_two_le`, `abs_iterZ_sub_iteratedDeriv_three_le`.
* Regularity induction: `prop2` and `prop2_canonical`.
* Uniform-in-iteration $C^2$ bounds: `uniqueDiffOn_domainD`,
  `exists_uniform_c2_bound_iterPsi`, `exists_uniform_c2_bound_canonicalIterPsi`.

## Source correspondence

`Paper1_11-8_.tex` (`arXiv:2208.05685v1`):
* Section 3 (`\label{iter1c}`–`\label{eqpkd}`): `canonicalPsiZero`, `iterPsi`,
  `iterU`, `iterUbar`, `iterY`, `iterYbar`, `iterV`, `iterVbar`, `iterZ`, `iterZbar`,
  `iterErrorFactor`, `thm2`.
* Section 3: `prop2`, `prop2_canonical`.
* Section 3 (uniform $C^2$ regularity for discrete convergence):
  `exists_uniform_c2_bound_iterPsi`, `exists_uniform_c2_bound_canonicalIterPsi`.

## Formalization Notes

None for the continuous iterative method, and `\label{prop2}`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2208_05685

/-! ### 1. Continuous Iterative Sequence -/

section ContinuousSequence

/-- Canonical initial iterate `ψ₀(t) = f(t, 0, ..., 0)` on `[0, 1]`. -/
@[expose] def canonicalPsiZero (prob : BVPProblem) (t : ℝ) : ℝ :=
  prob.f t 0

/-- Definitional formula for `canonicalPsiZero`. -/
theorem canonicalPsiZero_def (prob : BVPProblem) :
    canonicalPsiZero prob = fun t ↦ prob.f t 0 := rfl

/-- Pointwise formula for `canonicalPsiZero`. -/
theorem canonicalPsiZero_apply (prob : BVPProblem) (t : ℝ) :
    canonicalPsiZero prob t = prob.f t 0 := rfl

/-- Continuity on `[0, 1]` of `canonicalPsiZero prob` when `f` is continuous on `domainD M`. -/
theorem continuousOn_canonicalPsiZero (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M)) :
    ContinuousOn (canonicalPsiZero prob) (Icc 0 1) :=
  hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦
    prob.pair_zero_mem_domainD hM ht

/-- `C^n` regularity on `[0, 1]` of `canonicalPsiZero prob` when `f` is `C^n` on `domainD M`. -/
theorem contDiffOn_canonicalPsiZero (prob : BVPProblem) {M : ℝ} {n : WithTop ℕ∞} (hM : 0 ≤ M)
    (hf_cd : ContDiffOn ℝ n (Function.uncurry prob.f) (prob.domainD M)) :
    ContDiffOn ℝ n (canonicalPsiZero prob) (Icc 0 1) :=
  hf_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ht ↦
    prob.pair_zero_mem_domainD hM ht

/-- Pointwise bound `|canonicalPsiZero prob t| ≤ M` on `[0, 1]`. -/
theorem abs_canonicalPsiZero_le (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |canonicalPsiZero prob t| ≤ M :=
  hf_bd _ (prob.pair_zero_mem_domainD hM ht)

/-- Continuous fixed-point iterate `ψ_k` defined by `ψ₀` and `ψ_{k+1} = opA ψ_k`. -/
@[expose] noncomputable def iterPsi (prob : BVPProblem) (ψ₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => ψ₀
  | k + 1 => prob.opA (iterPsi prob ψ₀ k)

@[simp] theorem iterPsi_zero (prob : BVPProblem) (ψ₀ : ℝ → ℝ) :
    iterPsi prob ψ₀ 0 = ψ₀ := rfl

@[simp] theorem iterPsi_succ (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterPsi prob ψ₀ (k + 1) = prob.opA (iterPsi prob ψ₀ k) := rfl

/-- Pointwise successor formula for `iterPsi`. -/
theorem iterPsi_succ_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterPsi prob ψ₀ (k + 1) t = prob.opA (iterPsi prob ψ₀ k) t := rfl

/-- Continuous iterate `u_k(t) = g(t) + G₀(ψ_k)(t)`. -/
@[expose] noncomputable def iterU (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  prob.hermitePoly t + ODE.clampedBeamOp0 (iterPsi prob ψ₀ k) t

/-- Definitional formula for `iterU`. -/
theorem iterU_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterU prob ψ₀ k = fun t ↦ prob.hermitePoly t + ODE.clampedBeamOp0 (iterPsi prob ψ₀ k) t :=
  rfl

/-- Pointwise formula for `iterU`. -/
theorem iterU_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterU prob ψ₀ k t = prob.hermitePoly t + ODE.clampedBeamOp0 (iterPsi prob ψ₀ k) t := rfl

/-- Delayed continuous iterate `ū_k(t) = u_k(φ₀(t))`. -/
@[expose] noncomputable def iterUbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iterU prob ψ₀ k (prob.φ 0 t)

/-- Definitional formula for `iterUbar`. -/
theorem iterUbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterUbar prob ψ₀ k = fun t ↦ iterU prob ψ₀ k (prob.φ 0 t) := rfl

/-- Pointwise formula for `iterUbar`. -/
theorem iterUbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterUbar prob ψ₀ k t = iterU prob ψ₀ k (prob.φ 0 t) := rfl

/-- Continuous iterate `y_k(t) = g'(t) + G₁(ψ_k)(t)`. -/
@[expose] noncomputable def iterY (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  deriv prob.hermitePoly t + ODE.clampedBeamOp1 (iterPsi prob ψ₀ k) t

/-- Definitional formula for `iterY`. -/
theorem iterY_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterY prob ψ₀ k = fun t ↦ deriv prob.hermitePoly t + ODE.clampedBeamOp1 (iterPsi prob ψ₀ k) t :=
  rfl

/-- Pointwise formula for `iterY`. -/
theorem iterY_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterY prob ψ₀ k t = deriv prob.hermitePoly t + ODE.clampedBeamOp1 (iterPsi prob ψ₀ k) t := rfl

/-- Delayed continuous iterate `ȳ_k(t) = y_k(φ₁(t))`. -/
@[expose] noncomputable def iterYbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iterY prob ψ₀ k (prob.φ 1 t)

/-- Definitional formula for `iterYbar`. -/
theorem iterYbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterYbar prob ψ₀ k = fun t ↦ iterY prob ψ₀ k (prob.φ 1 t) := rfl

/-- Pointwise formula for `iterYbar`. -/
theorem iterYbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterYbar prob ψ₀ k t = iterY prob ψ₀ k (prob.φ 1 t) := rfl

/-- Continuous iterate `v_k(t) = g''(t) + G₂(ψ_k)(t)`. -/
@[expose] noncomputable def iterV (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 prob.hermitePoly t + ODE.clampedBeamOp2 (iterPsi prob ψ₀ k) t

/-- Definitional formula for `iterV`. -/
theorem iterV_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterV prob ψ₀ k = fun t ↦
      iteratedDeriv 2 prob.hermitePoly t + ODE.clampedBeamOp2 (iterPsi prob ψ₀ k) t := rfl

/-- Pointwise formula for `iterV`. -/
theorem iterV_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterV prob ψ₀ k t =
      iteratedDeriv 2 prob.hermitePoly t + ODE.clampedBeamOp2 (iterPsi prob ψ₀ k) t := rfl

/-- Delayed continuous iterate `v̄_k(t) = v_k(φ₂(t))`. -/
@[expose] noncomputable def iterVbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iterV prob ψ₀ k (prob.φ 2 t)

/-- Definitional formula for `iterVbar`. -/
theorem iterVbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterVbar prob ψ₀ k = fun t ↦ iterV prob ψ₀ k (prob.φ 2 t) := rfl

/-- Pointwise formula for `iterVbar`. -/
theorem iterVbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterVbar prob ψ₀ k t = iterV prob ψ₀ k (prob.φ 2 t) := rfl

/-- Continuous iterate `z_k(t) = g'''(t) + G₃(ψ_k)(t)`. -/
@[expose] noncomputable def iterZ (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv 3 prob.hermitePoly t + ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) t

/-- Definitional formula for `iterZ`. -/
theorem iterZ_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterZ prob ψ₀ k = fun t ↦
      iteratedDeriv 3 prob.hermitePoly t + ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) t := rfl

/-- Pointwise formula for `iterZ`. -/
theorem iterZ_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterZ prob ψ₀ k t =
      iteratedDeriv 3 prob.hermitePoly t + ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) t := rfl

/-- Delayed continuous iterate `z̄_k(t) = z_k(φ₃(t))`. -/
@[expose] noncomputable def iterZbar (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iterZ prob ψ₀ k (prob.φ 3 t)

/-- Definitional formula for `iterZbar`. -/
theorem iterZbar_def (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) :
    iterZbar prob ψ₀ k = fun t ↦ iterZ prob ψ₀ k (prob.φ 3 t) := rfl

/-- Pointwise formula for `iterZbar`. -/
theorem iterZbar_apply (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iterZbar prob ψ₀ k t = iterZ prob ψ₀ k (prob.φ 3 t) := rfl

/-- Component `0` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterU prob ψ₀ k t`. -/
theorem inducedState_iterPsi_zero (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 0 = iterU prob ψ₀ k t := by
  rw [prob.inducedState_zero, iterU_apply]

/-- Component `1` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterUbar prob ψ₀ k t`. -/
theorem inducedState_iterPsi_one (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 1 = iterUbar prob ψ₀ k t := by
  rw [prob.inducedState_one, iterUbar_apply, iterU_apply]

/-- Component `2` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterY prob ψ₀ k t`. -/
theorem inducedState_iterPsi_two (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 2 = iterY prob ψ₀ k t := by
  rw [prob.inducedState_two, iterY_apply]

/-- Component `3` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterYbar prob ψ₀ k t`. -/
theorem inducedState_iterPsi_three (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 3 = iterYbar prob ψ₀ k t := by
  rw [prob.inducedState_three, iterYbar_apply, iterY_apply]

/-- Component `4` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterV prob ψ₀ k t`. -/
theorem inducedState_iterPsi_four (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 4 = iterV prob ψ₀ k t := by
  rw [prob.inducedState_four, iterV_apply]

/-- Component `5` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterVbar prob ψ₀ k t`. -/
theorem inducedState_iterPsi_five (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 5 = iterVbar prob ψ₀ k t := by
  rw [prob.inducedState_five, iterVbar_apply, iterV_apply]

/-- Component `6` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterZ prob ψ₀ k t`. -/
theorem inducedState_iterPsi_six (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 6 = iterZ prob ψ₀ k t := by
  rw [prob.inducedState_six, iterZ_apply]

/-- Component `7` of `prob.inducedState (iterPsi prob ψ₀ k) t` equals `iterZbar prob ψ₀ k t`. -/
theorem inducedState_iterPsi_seven (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prob.inducedState (iterPsi prob ψ₀ k) t 7 = iterZbar prob ψ₀ k t := by
  rw [prob.inducedState_seven, iterZbar_apply, iterZ_apply]

private lemma iterPsi_continuousOn_and_abs_le (prob : BVPProblem) {M : ℝ} {ψ₀ : ℝ → ℝ}
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) (k : ℕ) :
    ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1) ∧
      ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ k t| ≤ M := by
  induction k with
  | zero => exact ⟨hψ₀_cont, hψ₀_bd⟩
  | succ k ih =>
    exact ⟨prob.continuousOn_opA hφ hφ_mem hf_cont ih.1 ih.2,
      fun _ ht ↦ prob.abs_opA_le hφ_mem hf_bd ih.1 ih.2 ht⟩

/-- Continuity of `iterPsi prob ψ₀ k` on `[0, 1]` for all `k` when `ψ₀ ∈ B[0, M]`. -/
theorem iterPsi_continuousOn (prob : BVPProblem) {M : ℝ} {ψ₀ : ℝ → ℝ}
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) (k : ℕ) :
    ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1) :=
  (iterPsi_continuousOn_and_abs_le prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k).1

/-- Uniform bound `|iterPsi prob ψ₀ k t| ≤ M` on `[0, 1]` for all `k` when `ψ₀ ∈ B[0, M]`. -/
theorem iterPsi_abs_le (prob : BVPProblem) {M : ℝ} {ψ₀ : ℝ → ℝ}
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterPsi prob ψ₀ k t| ≤ M :=
  (iterPsi_continuousOn_and_abs_le prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k).2 t ht

/-- Continuity on `[0, 1]` of the canonical iterates `iterPsi prob (canonicalPsiZero prob) k`. -/
theorem canonicalIterPsi_continuousOn (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M) (k : ℕ) :
    ContinuousOn (iterPsi prob (canonicalPsiZero prob) k) (Icc 0 1) :=
  iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd
    (continuousOn_canonicalPsiZero prob hM hf_cont)
    (fun _ ht ↦ abs_canonicalPsiZero_le prob hM hf_bd ht) k

/-- Uniform bound `|iterPsi prob (canonicalPsiZero prob) k t| ≤ M` on `[0, 1]`. -/
theorem canonicalIterPsi_abs_le (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterPsi prob (canonicalPsiZero prob) k t| ≤ M :=
  iterPsi_abs_le prob hφ hφ_mem hf_cont hf_bd
    (continuousOn_canonicalPsiZero prob hM hf_cont)
    (fun _ ht ↦ abs_canonicalPsiZero_le prob hM hf_bd ht) k ht

private lemma isClampedBeamBVPSol_iterU (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) :
    ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d (iterPsi prob ψ₀ k)
      (iterU prob ψ₀ k) := by
  simpa only [iterU_def, prob.hermitePoly_def] using
    ODE.isClampedBeamBVPSol_hermite_add_op prob.a prob.b prob.c prob.d hψk

/-- Fourth-order differentiability `ContDiffOn ℝ 4 (iterU prob ψ₀ k) (Icc 0 1)` whenever
`iterPsi prob ψ₀ k` is continuous on `[0, 1]`. -/
theorem iterU_contDiffOn_four (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) :
    ContDiffOn ℝ 4 (iterU prob ψ₀ k) (Icc 0 1) :=
  (isClampedBeamBVPSol_iterU prob ψ₀ k hψk).1

/-- Identification `derivWithin (iterU prob ψ₀ k) (Icc 0 1) = iterY prob ψ₀ k` on `[0, 1]`. -/
theorem derivWithin_iterU_eq_iterY (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) :
    EqOn (derivWithin (iterU prob ψ₀ k) (Icc 0 1)) (iterY prob ψ₀ k) (Icc 0 1) := fun t ht ↦ by
  have h := ODE.eqOn_deriv_of_isClampedBeamBVPSol (isClampedBeamBVPSol_iterU prob ψ₀ k hψk) ht
  dsimp only at h
  rwa [ODE.derivWithin_clampedBeamBoundaryPoly _ _ _ _ ht,
    ← ODE.deriv_clampedBeamBoundaryPoly, ← prob.hermitePoly_def] at h

/-- Identification `iteratedDerivWithin 2 (iterU prob ψ₀ k) (Icc 0 1) = iterV prob ψ₀ k` on
`[0, 1]`. -/
theorem iteratedDerivWithin_two_iterU_eq_iterV (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) :
    EqOn (iteratedDerivWithin 2 (iterU prob ψ₀ k) (Icc 0 1)) (iterV prob ψ₀ k) (Icc 0 1) :=
  fun t ht ↦ by
    have h := ODE.eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol
      (isClampedBeamBVPSol_iterU prob ψ₀ k hψk) ht
    dsimp only at h
    rwa [ODE.iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ ht,
      ← ODE.iteratedDeriv_two_clampedBeamBoundaryPoly, ← prob.hermitePoly_def] at h

/-- Identification `iteratedDerivWithin 3 (iterU prob ψ₀ k) (Icc 0 1) = iterZ prob ψ₀ k` on
`[0, 1]`. -/
theorem iteratedDerivWithin_three_iterU_eq_iterZ (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) :
    EqOn (iteratedDerivWithin 3 (iterU prob ψ₀ k) (Icc 0 1)) (iterZ prob ψ₀ k) (Icc 0 1) :=
  fun t ht ↦ by
    have h := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol
      (isClampedBeamBVPSol_iterU prob ψ₀ k hψk) ht
    dsimp only at h
    rwa [ODE.iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ ht,
      ← ODE.iteratedDeriv_three_clampedBeamBoundaryPoly, ← prob.hermitePoly_def] at h

/-- Identification `iteratedDerivWithin 4 (iterU prob ψ₀ k) (Icc 0 1) = iterPsi prob ψ₀ k` on
`[0, 1]`. -/
theorem iteratedDerivWithin_four_iterU_eq_iterPsi (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) :
    EqOn (iteratedDerivWithin 4 (iterU prob ψ₀ k) (Icc 0 1)) (iterPsi prob ψ₀ k) (Icc 0 1) :=
  (isClampedBeamBVPSol_iterU prob ψ₀ k hψk).2.2.2.2.2

end ContinuousSequence

/-! ### 2. Convergence Estimate (Theorem 2) -/

section ConvergenceEstimate

/-- Supremum norm `‖g‖ = sup_{t ∈ [0, 1]} |g(t)|` on `[0, 1]`. -/
@[expose] noncomputable def supNormIcc (g : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |g t|) '' Icc 0 1)

/-- Definitional formula for `supNormIcc`. -/
theorem supNormIcc_def (g : ℝ → ℝ) :
    supNormIcc g = sSup ((fun t ↦ |g t|) '' Icc 0 1) := rfl

private lemma bddAbove_image_abs_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    BddAbove ((fun t ↦ |g t|) '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove

private lemma nonempty_image_abs_Icc (g : ℝ → ℝ) :
    ((fun t ↦ |g t|) '' Icc 0 1).Nonempty :=
  ⟨|g 0|, 0, left_mem_Icc.mpr zero_le_one, rfl⟩

/-- Nonnegativity of `supNormIcc g`. -/
theorem supNormIcc_nonneg (g : ℝ → ℝ) : 0 ≤ supNormIcc g :=
  Real.sSup_nonneg (forall_mem_image.2 fun _ _ ↦ abs_nonneg _)

/-- Pointwise bound `|g t| ≤ supNormIcc g` for `t ∈ [0, 1]` when `g` is continuous on `[0, 1]`. -/
theorem abs_le_supNormIcc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |g t| ≤ supNormIcc g :=
  le_csSup (bddAbove_image_abs_Icc hg) (mem_image_of_mem _ ht)

/-- Characterization of upper bounds on `supNormIcc g` for continuous `g` on `[0, 1]`. -/
theorem supNormIcc_le_iff {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (B : ℝ) :
    supNormIcc g ≤ B ↔ ∀ t ∈ Icc 0 1, |g t| ≤ B :=
  ⟨fun h _ ht ↦ (abs_le_supNormIcc hg ht).trans h,
    fun h ↦ csSup_le (nonempty_image_abs_Icc g) (forall_mem_image.2 h)⟩

/-- Geometric contraction error factor `p_k = q^k / (1 - q)`. -/
@[expose] noncomputable def iterErrorFactor (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k / (1 - q)

/-- Definitional formula for `iterErrorFactor`. -/
theorem iterErrorFactor_def (q : ℝ) (k : ℕ) :
    iterErrorFactor q k = q ^ k / (1 - q) := rfl

/-- Initial value `iterErrorFactor q 0 = 1 / (1 - q)`. -/
theorem iterErrorFactor_zero (q : ℝ) : iterErrorFactor q 0 = 1 / (1 - q) := by
  rw [iterErrorFactor_def, pow_zero]

/-- Recurrence `iterErrorFactor q (k + 1) = q * iterErrorFactor q k`. -/
theorem iterErrorFactor_succ (q : ℝ) (k : ℕ) :
    iterErrorFactor q (k + 1) = q * iterErrorFactor q k := by
  rw [iterErrorFactor_def, iterErrorFactor_def, pow_succ', mul_div_assoc]

/-- Nonnegativity of `iterErrorFactor q k` when `0 ≤ q` and `q < 1`. -/
theorem iterErrorFactor_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    0 ≤ iterErrorFactor q k :=
  div_nonneg (pow_nonneg hq0 k) (sub_pos.mpr hq1).le

/-- Uniform error estimate `|ψ_k(t) - ψ(t)| ≤ (q^k / (1 - q)) * d` on `[0, 1]` from an arbitrary
upper bound `d` on `‖ψ₁ - ψ₀‖`. -/
theorem abs_iterPsi_sub_fixedPtPsi_le_of_bound (prob : BVPProblem) {M d : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (hD : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ 1 t - ψ₀ t| ≤ d)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterPsi prob ψ₀ k t -
        prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq t| ≤
      iterErrorFactor (contractionConst L) k * d := by
  let ψ := prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  let q := contractionConst L
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have hψ_bd : ∀ s ∈ Icc 0 1, |ψ s| ≤ M := fun _ hs ↦
    prob.fixedPtPsi_abs_le hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq hs
  have hψ_fix : EqOn (prob.opA ψ) ψ (Icc 0 1) :=
    prob.fixedPtPsi_fixedPt hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  let S₀ : ℝ := supNormIcc (fun s ↦ ψ₀ s - ψ s)
  have hS₀_cont : ContinuousOn (fun s ↦ ψ₀ s - ψ s) (Icc 0 1) := hψ₀_cont.sub hψ_cont
  have hS₀_le : S₀ ≤ d + q * S₀ := (supNormIcc_le_iff hS₀_cont _).2 fun s hs ↦ by
    have htri : |ψ₀ s - ψ s| ≤ |ψ₀ s - prob.opA ψ₀ s| + |prob.opA ψ₀ s - prob.opA ψ s| := by
      rw [hψ_fix hs]
      exact abs_sub_le _ (prob.opA ψ₀ s) _
    have hstep1 : |ψ₀ s - prob.opA ψ₀ s| ≤ d := by
      rw [abs_sub_comm]
      exact hD s hs
    have hstep2 : |prob.opA ψ₀ s - prob.opA ψ s| ≤ q * S₀ :=
      prob.abs_opA_sub_le hφ_mem hL_nn hf_lip hψ₀_cont hψ_cont hψ₀_bd hψ_bd
        (fun r hr ↦ abs_le_supNormIcc hS₀_cont hr) hs
    exact htri.trans (add_le_add hstep1 hstep2)
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hS₀_final : S₀ ≤ iterErrorFactor q 0 * d := by
    rw [iterErrorFactor_zero, one_div, inv_mul_eq_div]
    exact (le_div_iff₀ h1q).2 (by linarith)
  suffices h : ∀ n : ℕ, ∀ s ∈ Icc 0 1, |iterPsi prob ψ₀ n s - ψ s| ≤ iterErrorFactor q n * d from
    h k t ht
  intro n
  induction n with
  | zero =>
    intro s hs
    exact (abs_le_supNormIcc hS₀_cont hs).trans hS₀_final
  | succ n ih =>
    intro s hs
    have hn_cont : ContinuousOn (iterPsi prob ψ₀ n) (Icc 0 1) :=
      iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd n
    have hn_bd : ∀ r ∈ Icc 0 1, |iterPsi prob ψ₀ n r| ≤ M := fun _ hr ↦
      iterPsi_abs_le prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd n hr
    rw [iterPsi_succ_apply, ← hψ_fix hs, iterErrorFactor_succ, mul_assoc]
    exact prob.abs_opA_sub_le hφ_mem hL_nn hf_lip hn_cont hψ_cont hn_bd hψ_bd ih hs

/-- Uniform error estimate `|ψ_k(t) - ψ(t)| ≤ (q^k / (1 - q)) * ‖ψ₁ - ψ₀‖` on `[0, 1]`. -/
theorem abs_iterPsi_sub_fixedPtPsi_le (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterPsi prob ψ₀ k t -
        prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq t| ≤
      iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s) :=
  abs_iterPsi_sub_fixedPtPsi_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    hψ₀_cont hψ₀_bd
    (fun _ hs ↦ abs_le_supNormIcc ((iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd
      hψ₀_cont hψ₀_bd 1).sub hψ₀_cont) hs) k ht

private lemma isClampedBeamBVPSol_exactSolU (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d
      (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
      (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) := by
  simpa only [prob.exactSolU_def, prob.hermitePoly_def] using
    ODE.isClampedBeamBVPSol_hermite_add_op prob.a prob.b prob.c prob.d
      (prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)

private lemma exactSolU_derivWithin_eq (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    derivWithin (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t =
      deriv prob.hermitePoly t +
        ODE.clampedBeamOp1 (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t := by
  have h := ODE.eqOn_deriv_of_isClampedBeamBVPSol
    (isClampedBeamBVPSol_exactSolU prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) ht
  dsimp only at h
  rwa [ODE.derivWithin_clampedBeamBoundaryPoly _ _ _ _ ht,
    ← ODE.deriv_clampedBeamBoundaryPoly, ← prob.hermitePoly_def] at h

private lemma exactSolU_iteratedDerivWithin_two_eq (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin 2 (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t =
      iteratedDeriv 2 prob.hermitePoly t +
        ODE.clampedBeamOp2 (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t := by
  have h := ODE.eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol
    (isClampedBeamBVPSol_exactSolU prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) ht
  dsimp only at h
  rwa [ODE.iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ ht,
    ← ODE.iteratedDeriv_two_clampedBeamBoundaryPoly, ← prob.hermitePoly_def] at h

private lemma exactSolU_iteratedDerivWithin_three_eq (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin 3 (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t =
      iteratedDeriv 3 prob.hermitePoly t +
        ODE.clampedBeamOp3 (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t := by
  have h := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol
    (isClampedBeamBVPSol_exactSolU prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) ht
  dsimp only at h
  rwa [ODE.iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ ht,
    ← ODE.iteratedDeriv_three_clampedBeamBoundaryPoly, ← prob.hermitePoly_def] at h

/-- Convergence estimate for `iterU` in the arbitrary-bound form. -/
theorem abs_iterU_sub_exactSolU_le_of_bound (prob : BVPProblem) {M d : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (hD : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ 1 t - ψ₀ t| ≤ d)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterU prob ψ₀ k t -
        prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq t| ≤
      greenL1Bound 0 * (iterErrorFactor (contractionConst L) k * d) := by
  rw [iterU_apply, prob.exactSolU_apply, add_sub_add_left_eq_sub, greenL1Bound_zero]
  exact ODE.abs_clampedBeamOp0_sub_le
    (iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k)
    (prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
    (fun s hs ↦ abs_iterPsi_sub_fixedPtPsi_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd
      hL_nn hf_lip hq hψ₀_cont hψ₀_bd hD k hs) ht

/-- Convergence estimate for `iterY` against `derivWithin exactSolU` in the arbitrary-bound form.
-/
theorem abs_iterY_sub_deriv_le_of_bound (prob : BVPProblem) {M d : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (hD : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ 1 t - ψ₀ t| ≤ d)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterY prob ψ₀ k t -
        derivWithin (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound 1 * (iterErrorFactor (contractionConst L) k * d) := by
  rw [iterY_apply, exactSolU_derivWithin_eq prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq ht,
    add_sub_add_left_eq_sub, greenL1Bound_one]
  exact ODE.abs_clampedBeamOp1_sub_le
    (iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k)
    (prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
    (fun s hs ↦ abs_iterPsi_sub_fixedPtPsi_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd
      hL_nn hf_lip hq hψ₀_cont hψ₀_bd hD k hs) ht

/-- Convergence estimate for `iterV` against `iteratedDerivWithin 2 exactSolU` in the
arbitrary-bound form. -/
theorem abs_iterV_sub_iteratedDeriv_two_le_of_bound (prob : BVPProblem) {M d : ℝ}
    {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (hD : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ 1 t - ψ₀ t| ≤ d)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterV prob ψ₀ k t -
        iteratedDerivWithin 2
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound 2 * (iterErrorFactor (contractionConst L) k * d) := by
  rw [iterV_apply,
    exactSolU_iteratedDerivWithin_two_eq prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq ht,
    add_sub_add_left_eq_sub, greenL1Bound_two]
  exact ODE.abs_clampedBeamOp2_sub_le
    (iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k)
    (prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
    (fun s hs ↦ abs_iterPsi_sub_fixedPtPsi_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd
      hL_nn hf_lip hq hψ₀_cont hψ₀_bd hD k hs) ht

/-- Convergence estimate for `iterZ` against `iteratedDerivWithin 3 exactSolU` in the
arbitrary-bound form. -/
theorem abs_iterZ_sub_iteratedDeriv_three_le_of_bound (prob : BVPProblem) {M d : ℝ}
    {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (hD : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ 1 t - ψ₀ t| ≤ d)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterZ prob ψ₀ k t -
        iteratedDerivWithin 3
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound 3 * (iterErrorFactor (contractionConst L) k * d) := by
  rw [iterZ_apply,
    exactSolU_iteratedDerivWithin_three_eq prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq ht,
    add_sub_add_left_eq_sub, greenL1Bound_three]
  exact ODE.abs_clampedBeamOp3_sub_le
    (iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k)
    (prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
    (fun s hs ↦ abs_iterPsi_sub_fixedPtPsi_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd
      hL_nn hf_lip hq hψ₀_cont hψ₀_bd hD k hs) ht

/-- Convergence of the continuous iterative method for orders `0 ≤ m ≤ 3`, given an arbitrary upper
bound `d` on `‖ψ₁ - ψ₀‖`. -/
theorem thm2_of_bound (prob : BVPProblem) {M d : ℝ} {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (hD : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ 1 t - ψ₀ t| ≤ d)
    (k : ℕ) (m : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iteratedDerivWithin m.1 (iterU prob ψ₀ k) (Icc 0 1) t -
        iteratedDerivWithin m.1
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound m * (iterErrorFactor (contractionConst L) k * d) := by
  have hψk_cont := iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k
  fin_cases m
  · simp only [Fin.zero_eta, iteratedDerivWithin_zero]
    exact abs_iterU_sub_exactSolU_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
      hψ₀_cont hψ₀_bd hD k ht
  · simp only [Fin.mk_one, iteratedDerivWithin_one]
    rw [derivWithin_iterU_eq_iterY prob ψ₀ k hψk_cont ht]
    exact abs_iterY_sub_deriv_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
      hψ₀_cont hψ₀_bd hD k ht
  · dsimp only
    rw [iteratedDerivWithin_two_iterU_eq_iterV prob ψ₀ k hψk_cont ht]
    exact abs_iterV_sub_iteratedDeriv_two_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip
      hq hψ₀_cont hψ₀_bd hD k ht
  · dsimp only
    rw [iteratedDerivWithin_three_iterU_eq_iterZ prob ψ₀ k hψk_cont ht]
    exact abs_iterZ_sub_iteratedDeriv_three_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn
      hf_lip hq hψ₀_cont hψ₀_bd hD k ht

/-- Uniform error estimate for `iterU prob ψ₀ k` against `prob.exactSolU`. -/
theorem abs_iterU_sub_exactSolU_le (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterU prob ψ₀ k t -
        prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq t| ≤
      greenL1Bound 0 * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  abs_iterU_sub_exactSolU_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    hψ₀_cont hψ₀_bd (fun _ hs ↦ abs_le_supNormIcc ((iterPsi_continuousOn prob hφ hφ_mem hf_cont
      hf_bd hψ₀_cont hψ₀_bd 1).sub hψ₀_cont) hs) k ht

/-- Uniform error estimate for `iterY prob ψ₀ k` against `derivWithin (prob.exactSolU ...)`. -/
theorem abs_iterY_sub_deriv_le (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterY prob ψ₀ k t -
        derivWithin (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound 1 * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  abs_iterY_sub_deriv_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    hψ₀_cont hψ₀_bd (fun _ hs ↦ abs_le_supNormIcc ((iterPsi_continuousOn prob hφ hφ_mem hf_cont
      hf_bd hψ₀_cont hψ₀_bd 1).sub hψ₀_cont) hs) k ht

/-- Uniform error estimate for `iterV prob ψ₀ k` against
`iteratedDerivWithin 2 (prob.exactSolU ...)`. -/
theorem abs_iterV_sub_iteratedDeriv_two_le (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterV prob ψ₀ k t -
        iteratedDerivWithin 2
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound 2 * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  abs_iterV_sub_iteratedDeriv_two_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    hψ₀_cont hψ₀_bd (fun _ hs ↦ abs_le_supNormIcc ((iterPsi_continuousOn prob hφ hφ_mem hf_cont
      hf_bd hψ₀_cont hψ₀_bd 1).sub hψ₀_cont) hs) k ht

/-- Uniform error estimate for `iterZ prob ψ₀ k` against
`iteratedDerivWithin 3 (prob.exactSolU ...)`. -/
theorem abs_iterZ_sub_iteratedDeriv_three_le (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iterZ prob ψ₀ k t -
        iteratedDerivWithin 3
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound 3 * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  abs_iterZ_sub_iteratedDeriv_three_le_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    hψ₀_cont hψ₀_bd (fun _ hs ↦ abs_le_supNormIcc ((iterPsi_continuousOn prob hφ hφ_mem hf_cont
      hf_bd hψ₀_cont hψ₀_bd 1).sub hψ₀_cont) hs) k ht

/-- Convergence of the continuous iterative method in `C^3([0, 1])`:
`‖u_k^(m) - u^(m)‖ ≤ M_m * (q^k / (1 - q)) * ‖ψ₁ - ψ₀‖` for `0 ≤ m ≤ 3`. -/
theorem thm2 (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M)
    (k : ℕ) (m : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iteratedDerivWithin m.1 (iterU prob ψ₀ k) (Icc 0 1) t -
        iteratedDerivWithin m.1
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound m * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  thm2_of_bound prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq hψ₀_cont hψ₀_bd
    (fun _ hs ↦ abs_le_supNormIcc ((iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd
      hψ₀_cont hψ₀_bd 1).sub hψ₀_cont) hs) k m ht

end ConvergenceEstimate

/-! ### 3. Higher Regularity Induction (Proposition 2) -/

section RegularityInduction

private lemma contDiffOn_iteratedDeriv_hermitePoly (prob : BVPProblem) (m n : ℕ) :
    ContDiffOn ℝ n (iteratedDeriv m prob.hermitePoly) (Icc 0 1) := by
  have hiter : ContDiff ℝ ∞ (iteratedDeriv m prob.hermitePoly) := by
    rw [iteratedDeriv_eq_iterate]
    exact (prob.contDiff_hermitePoly ∞).iterate_deriv m
  exact (hiter.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn

private lemma contDiffOn_deriv_hermitePoly (prob : BVPProblem) (n : ℕ) :
    ContDiffOn ℝ n (deriv prob.hermitePoly) (Icc 0 1) := by
  simpa only [iteratedDeriv_one] using contDiffOn_iteratedDeriv_hermitePoly prob 1 n

private lemma iterComponents_contDiffOn (prob : BVPProblem) {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {k : ℕ} (hψk_cd : ContDiffOn ℝ 2 (iterPsi prob ψ₀ k) (Icc 0 1)) :
    ContDiffOn ℝ 3 (iterZ prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 4 (iterV prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 5 (iterY prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 6 (iterU prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterUbar prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterYbar prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterVbar prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterZbar prob ψ₀ k) (Icc 0 1) := by
  have hψk_nat : ContDiffOn ℝ (2 : ℕ) (iterPsi prob ψ₀ k) (Icc 0 1) := by
    exact_mod_cast hψk_cd
  have hZ : ContDiffOn ℝ 3 (iterZ prob ψ₀ k) (Icc 0 1) := by
    rw [iterZ_def]
    exact (contDiffOn_iteratedDeriv_hermitePoly prob 3 3).add
      (by exact_mod_cast ODE.contDiffOn_clampedBeamOp3 2 hψk_nat)
  have hV : ContDiffOn ℝ 4 (iterV prob ψ₀ k) (Icc 0 1) := by
    rw [iterV_def]
    exact (contDiffOn_iteratedDeriv_hermitePoly prob 2 4).add
      (by exact_mod_cast ODE.contDiffOn_clampedBeamOp2 2 hψk_nat)
  have hY : ContDiffOn ℝ 5 (iterY prob ψ₀ k) (Icc 0 1) := by
    rw [iterY_def]
    exact (contDiffOn_deriv_hermitePoly prob 5).add
      (by exact_mod_cast ODE.contDiffOn_clampedBeamOp1 2 hψk_nat)
  have hU : ContDiffOn ℝ 6 (iterU prob ψ₀ k) (Icc 0 1) := by
    rw [iterU_def]
    exact (prob.contDiffOn_hermitePoly 6).add
      (by exact_mod_cast ODE.contDiffOn_clampedBeamOp0 2 hψk_nat)
  have hUbar : ContDiffOn ℝ 2 (iterUbar prob ψ₀ k) (Icc 0 1) := by
    rw [iterUbar_def]
    exact (hU.of_le (by norm_num)).comp (hφ_cd 0) fun _ ht ↦ hφ_mem 0 _ ht
  have hYbar : ContDiffOn ℝ 2 (iterYbar prob ψ₀ k) (Icc 0 1) := by
    rw [iterYbar_def]
    exact (hY.of_le (by norm_num)).comp (hφ_cd 1) fun _ ht ↦ hφ_mem 1 _ ht
  have hVbar : ContDiffOn ℝ 2 (iterVbar prob ψ₀ k) (Icc 0 1) := by
    rw [iterVbar_def]
    exact (hV.of_le (by norm_num)).comp (hφ_cd 2) fun _ ht ↦ hφ_mem 2 _ ht
  have hZbar : ContDiffOn ℝ 2 (iterZbar prob ψ₀ k) (Icc 0 1) := by
    rw [iterZbar_def]
    exact (hZ.of_le (by norm_num)).comp (hφ_cd 3) fun _ ht ↦ hφ_mem 3 _ ht
  exact ⟨hZ, hV, hY, hU, hUbar, hYbar, hVbar, hZbar⟩

private lemma inducedState_iterPsi_contDiffOn (prob : BVPProblem) {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {k : ℕ} (hψk_cd : ContDiffOn ℝ 2 (iterPsi prob ψ₀ k) (Icc 0 1)) :
    ContDiffOn ℝ 2 (prob.inducedState (iterPsi prob ψ₀ k)) (Icc 0 1) := by
  obtain ⟨hZ, hV, hY, hU, hUbar, hYbar, hVbar, hZbar⟩ :=
    iterComponents_contDiffOn prob hφ_cd hφ_mem hψk_cd
  refine contDiffOn_pi.2 fun i ↦ ?_
  fin_cases i
  · exact hU.of_le (by norm_num)
  · exact hUbar
  · exact hY.of_le (by norm_num)
  · exact hYbar
  · exact hV.of_le (by norm_num)
  · exact hVbar
  · exact hZ.of_le (by norm_num)
  · exact hZbar

/-- `C^2` to `C^6` regularity induction across all continuous iterates when `φ_m ∈ C^2([0, 1])`,
`f ∈ C^2(D_M)` is bounded by `M`, and `ψ₀ ∈ C^2([0, 1]) ∩ B[0, M]`. -/
theorem prop2 (prob : BVPProblem) {M : ℝ} {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) (k : ℕ) :
    ContDiffOn ℝ 2 (iterPsi prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 3 (iterZ prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 4 (iterV prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 5 (iterY prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 6 (iterU prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterUbar prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterYbar prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterVbar prob ψ₀ k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterZbar prob ψ₀ k) (Icc 0 1) := by
  have hψ_main : ∀ n : ℕ, ContDiffOn ℝ 2 (iterPsi prob ψ₀ n) (Icc 0 1) ∧
      ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ n t| ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨hψ₀_cd, hψ₀_bd⟩
    | succ n ih =>
      have hstate_cd := inducedState_iterPsi_contDiffOn prob hφ_cd hφ_mem ih.1
      have hnext_cd : ContDiffOn ℝ 2 (iterPsi prob ψ₀ (n + 1)) (Icc 0 1) := by
        rw [iterPsi_succ, prob.opA_def]
        exact hf_cd.comp (contDiffOn_id.prodMk hstate_cd) fun _ ht ↦
          prob.inducedState_mem_domainD ih.1.continuousOn ih.2 hφ_mem ht
      have hnext_bd : ∀ t ∈ Icc 0 1, |iterPsi prob ψ₀ (n + 1) t| ≤ M := fun _ ht ↦
        prob.abs_opA_le hφ_mem hf_bd ih.1.continuousOn ih.2 ht
      exact ⟨hnext_cd, hnext_bd⟩
  have hψk_cd := (hψ_main k).1
  exact ⟨hψk_cd, iterComponents_contDiffOn prob hφ_cd hφ_mem hψk_cd⟩

/-- Specialization of `prop2` to the canonical initialization `ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem prop2_canonical (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M) (k : ℕ) :
    ContDiffOn ℝ 2 (iterPsi prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 3 (iterZ prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 4 (iterV prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 5 (iterY prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 6 (iterU prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterUbar prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterYbar prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterVbar prob (canonicalPsiZero prob) k) (Icc 0 1) ∧
      ContDiffOn ℝ 2 (iterZbar prob (canonicalPsiZero prob) k) (Icc 0 1) :=
  prop2 prob hφ_cd hφ_mem hf_cd hf_bd
    (contDiffOn_canonicalPsiZero prob hM hf_cd)
    (fun _ ht ↦ abs_canonicalPsiZero_le prob hM hf_bd ht) k

end RegularityInduction

/-! ### 4. Uniform-in-Iteration $C^2$ Bounds -/

section UniformC2Bounds

/-- For `M > 0`, the invariant box `prob.domainD M` has the unique differentiability property
`UniqueDiffOn ℝ (prob.domainD M)`. -/
theorem uniqueDiffOn_domainD (prob : BVPProblem) {M : ℝ} (hM : 0 < M) :
    UniqueDiffOn ℝ (prob.domainD M) := by
  have hconv : Convex ℝ (prob.domainD M) := by
    rw [prob.domainD_eq_univ_prod]
    exact (convex_Icc 0 1).prod (convex_pi fun i _ ↦ convex_Icc _ _)
  let U : Set (ℝ × (Fin 8 → ℝ)) :=
    Ioo (0 : ℝ) 1 ×ˢ ⋂ i : Fin 8,
      (fun x : Fin 8 → ℝ ↦ x i) ⁻¹' Ioo (-prob.stateBound M i) (prob.stateBound M i)
  have hU_open : IsOpen U := isOpen_Ioo.prod <| isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_apply i)
  have hU_sub : U ⊆ prob.domainD M := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [mem_iInter] at hx
    refine ⟨Ioo_subset_Icc_self ht, fun i ↦ ?_⟩
    have hi := hx i
    rw [mem_preimage, mem_Ioo] at hi
    exact abs_le.mpr ⟨hi.1.le, hi.2.le⟩
  have hpos : ∀ i : Fin 8, 0 < prob.stateBound M i := fun i ↦ by
    rw [prob.stateBound_def]
    exact add_pos_of_nonneg_of_pos (prob.hermiteDerivNorm_nonneg _)
      (mul_pos (greenL1Bound_pos _) hM)
  have hmid_U : ((1 / 2 : ℝ), (0 : Fin 8 → ℝ)) ∈ U := by
    refine ⟨⟨by norm_num, by norm_num⟩, mem_iInter.2 fun i ↦ ?_⟩
    simpa only [mem_preimage, Pi.zero_apply, mem_Ioo, neg_lt_zero] using ⟨hpos i, hpos i⟩
  exact uniqueDiffOn_convex hconv ⟨((1 / 2 : ℝ), 0), mem_interior.mpr ⟨U, hU_sub, hU_open, hmid_U⟩⟩

private lemma hasDerivAt_iteratedDeriv_hermitePoly (prob : BVPProblem) (m : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv m prob.hermitePoly)
      (iteratedDeriv (m + 1) prob.hermitePoly t) t := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv m prob.hermitePoly) t := by
    rw [iteratedDeriv_eq_iterate]
    exact ((prob.contDiff_hermitePoly ∞).iterate_deriv m).differentiable (by simp) t
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private lemma hasDerivWithinAt_iterU (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (iterU prob ψ₀ k) (iterY prob ψ₀ k t) (Icc 0 1) t := by
  have hg : HasDerivWithinAt prob.hermitePoly (deriv prob.hermitePoly t) (Icc 0 1) t := by
    have h0 := (hasDerivAt_iteratedDeriv_hermitePoly prob 0 t).hasDerivWithinAt (s := Icc 0 1)
    simpa only [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one] using h0
  have hop := ODE.hasDerivWithinAt_clampedBeamOp0 hψk ht
  simpa only [iterU_def, iterY_apply, Pi.add_def] using hg.add hop

private lemma hasDerivWithinAt_iterY (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (iterY prob ψ₀ k) (iterV prob ψ₀ k t) (Icc 0 1) t := by
  have hg : HasDerivWithinAt (deriv prob.hermitePoly)
      (iteratedDeriv 2 prob.hermitePoly t) (Icc 0 1) t := by
    have h1 := (hasDerivAt_iteratedDeriv_hermitePoly prob 1 t).hasDerivWithinAt (s := Icc 0 1)
    simpa only [iteratedDeriv_one] using h1
  have hop := ODE.hasDerivWithinAt_clampedBeamOp1 hψk ht
  simpa only [iterY_def, iterV_apply, Pi.add_def] using hg.add hop

private lemma hasDerivWithinAt_iterV (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (iterV prob ψ₀ k) (iterZ prob ψ₀ k t) (Icc 0 1) t := by
  have hg := (hasDerivAt_iteratedDeriv_hermitePoly prob 2 t).hasDerivWithinAt (s := Icc 0 1)
  have hop := ODE.hasDerivWithinAt_clampedBeamOp2 hψk ht
  simpa only [iterV_def, iterZ_apply, Pi.add_def] using hg.add hop

private lemma hasDerivWithinAt_iterZ (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ)
    (hψk : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (iterZ prob ψ₀ k) (iterPsi prob ψ₀ k t) (Icc 0 1) t := by
  have hg : HasDerivWithinAt (iteratedDeriv 3 prob.hermitePoly) 0 (Icc 0 1) t := by
    have h0 := (hasDerivAt_iteratedDeriv_hermitePoly prob 3 t).hasDerivWithinAt (s := Icc 0 1)
    rwa [prob.hermitePoly_def, ODE.iteratedDeriv_four_clampedBeamBoundaryPoly] at h0
  have hop := ODE.hasDerivWithinAt_clampedBeamOp3 hψk ht
  simpa only [iterZ_def, Pi.add_def, zero_add] using hg.add hop

private lemma hasDerivWithinAt_comp_phi {f f' φ : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ f (φ s)) (f' (φ t) * derivWithin φ (Icc 0 1) t) (Icc 0 1) t :=
  (hf (φ t) (hφ_mem t ht)).comp t
    ((hφ.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    fun _ hs ↦ hφ_mem _ hs

private lemma hasDerivWithinAt_comp_phi_mul_deriv {f f' φ : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ f (φ s) * derivWithin φ (Icc 0 1) s)
      ((f' (φ t) * derivWithin φ (Icc 0 1) t) * derivWithin φ (Icc 0 1) t +
        f (φ t) * iteratedDerivWithin 2 φ (Icc 0 1) t) (Icc 0 1) t := by
  have h1 := hasDerivWithinAt_comp_phi hf hφ hφ_mem ht
  have hd_cd : ContDiffOn ℝ 1 (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
    hφ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have h2 : HasDerivWithinAt (derivWithin φ (Icc 0 1))
      (iteratedDerivWithin 2 φ (Icc 0 1) t) (Icc 0 1) t := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hd_cd.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  exact h1.mul h2

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private noncomputable def stateDeriv1 (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    ℝ × (Fin 8 → ℝ) :=
  (1, fun i ↦ match i with
    | 0 => iterY prob ψ₀ k t
    | 1 => iterY prob ψ₀ k (prob.φ 0 t) * derivWithin (prob.φ 0) (Icc 0 1) t
    | 2 => iterV prob ψ₀ k t
    | 3 => iterV prob ψ₀ k (prob.φ 1 t) * derivWithin (prob.φ 1) (Icc 0 1) t
    | 4 => iterZ prob ψ₀ k t
    | 5 => iterZ prob ψ₀ k (prob.φ 2 t) * derivWithin (prob.φ 2) (Icc 0 1) t
    | 6 => iterPsi prob ψ₀ k t
    | 7 => iterPsi prob ψ₀ k (prob.φ 3 t) * derivWithin (prob.φ 3) (Icc 0 1) t)

private noncomputable def stateDeriv2 (prob : BVPProblem) (ψ₀ : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    ℝ × (Fin 8 → ℝ) :=
  (0, fun i ↦ match i with
    | 0 => iterV prob ψ₀ k t
    | 1 => (iterV prob ψ₀ k (prob.φ 0 t) * derivWithin (prob.φ 0) (Icc 0 1) t) *
        derivWithin (prob.φ 0) (Icc 0 1) t +
        iterY prob ψ₀ k (prob.φ 0 t) * iteratedDerivWithin 2 (prob.φ 0) (Icc 0 1) t
    | 2 => iterZ prob ψ₀ k t
    | 3 => (iterZ prob ψ₀ k (prob.φ 1 t) * derivWithin (prob.φ 1) (Icc 0 1) t) *
        derivWithin (prob.φ 1) (Icc 0 1) t +
        iterV prob ψ₀ k (prob.φ 1 t) * iteratedDerivWithin 2 (prob.φ 1) (Icc 0 1) t
    | 4 => iterPsi prob ψ₀ k t
    | 5 => (iterPsi prob ψ₀ k (prob.φ 2 t) * derivWithin (prob.φ 2) (Icc 0 1) t) *
        derivWithin (prob.φ 2) (Icc 0 1) t +
        iterZ prob ψ₀ k (prob.φ 2 t) * iteratedDerivWithin 2 (prob.φ 2) (Icc 0 1) t
    | 6 => derivWithin (iterPsi prob ψ₀ k) (Icc 0 1) t
    | 7 => (derivWithin (iterPsi prob ψ₀ k) (Icc 0 1) (prob.φ 3 t) *
        derivWithin (prob.φ 3) (Icc 0 1) t) * derivWithin (prob.φ 3) (Icc 0 1) t +
        iterPsi prob ψ₀ k (prob.φ 3 t) * iteratedDerivWithin 2 (prob.φ 3) (Icc 0 1) t)

private lemma hasDerivWithinAt_stateLift (prob : BVPProblem) {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {k : ℕ} (hψk_cont : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s ↦ (s, prob.inducedState (iterPsi prob ψ₀ k) s))
      (stateDeriv1 prob ψ₀ k t) (Icc 0 1) t := by
  refine (hasDerivWithinAt_id t (Icc 0 1)).prodMk
    (hasDerivWithinAt_pi.2 (forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · simpa only [inducedState_iterPsi_zero, stateDeriv1] using
      hasDerivWithinAt_iterU prob ψ₀ k hψk_cont ht
  · simpa only [inducedState_iterPsi_one, iterUbar_def, stateDeriv1] using
      hasDerivWithinAt_comp_phi (fun _ hx ↦ hasDerivWithinAt_iterU prob ψ₀ k hψk_cont hx)
        (hφ_cd 0) (hφ_mem 0) ht
  · simpa only [inducedState_iterPsi_two, stateDeriv1] using
      hasDerivWithinAt_iterY prob ψ₀ k hψk_cont ht
  · simpa only [inducedState_iterPsi_three, iterYbar_def, stateDeriv1] using
      hasDerivWithinAt_comp_phi (fun _ hx ↦ hasDerivWithinAt_iterY prob ψ₀ k hψk_cont hx)
        (hφ_cd 1) (hφ_mem 1) ht
  · simpa only [inducedState_iterPsi_four, stateDeriv1] using
      hasDerivWithinAt_iterV prob ψ₀ k hψk_cont ht
  · simpa only [inducedState_iterPsi_five, iterVbar_def, stateDeriv1] using
      hasDerivWithinAt_comp_phi (fun _ hx ↦ hasDerivWithinAt_iterV prob ψ₀ k hψk_cont hx)
        (hφ_cd 2) (hφ_mem 2) ht
  · simpa only [inducedState_iterPsi_six, stateDeriv1] using
      hasDerivWithinAt_iterZ prob ψ₀ k hψk_cont ht
  · simpa only [inducedState_iterPsi_seven, iterZbar_def, stateDeriv1] using
      hasDerivWithinAt_comp_phi (fun _ hx ↦ hasDerivWithinAt_iterZ prob ψ₀ k hψk_cont hx)
        (hφ_cd 3) (hφ_mem 3) ht

private lemma hasDerivWithinAt_stateDeriv1 (prob : BVPProblem) {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {k : ℕ} (hψk_cd : ContDiffOn ℝ 2 (iterPsi prob ψ₀ k) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (stateDeriv1 prob ψ₀ k) (stateDeriv2 prob ψ₀ k t) (Icc 0 1) t := by
  have hψk_cont := hψk_cd.continuousOn
  have hψk_d : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (iterPsi prob ψ₀ k) (derivWithin (iterPsi prob ψ₀ k) (Icc 0 1) x)
        (Icc 0 1) x := fun x hx ↦
    ((hψk_cd.differentiableOn (by norm_num) x hx)).hasDerivWithinAt
  refine (hasDerivWithinAt_const t (Icc 0 1) 1).prodMk
    (hasDerivWithinAt_pi.2 (forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · simpa only [stateDeriv1, stateDeriv2] using hasDerivWithinAt_iterY prob ψ₀ k hψk_cont ht
  · simpa only [stateDeriv1, stateDeriv2] using
      hasDerivWithinAt_comp_phi_mul_deriv (fun _ hx ↦ hasDerivWithinAt_iterY prob ψ₀ k hψk_cont hx)
        (hφ_cd 0) (hφ_mem 0) ht
  · simpa only [stateDeriv1, stateDeriv2] using hasDerivWithinAt_iterV prob ψ₀ k hψk_cont ht
  · simpa only [stateDeriv1, stateDeriv2] using
      hasDerivWithinAt_comp_phi_mul_deriv (fun _ hx ↦ hasDerivWithinAt_iterV prob ψ₀ k hψk_cont hx)
        (hφ_cd 1) (hφ_mem 1) ht
  · simpa only [stateDeriv1, stateDeriv2] using hasDerivWithinAt_iterZ prob ψ₀ k hψk_cont ht
  · simpa only [stateDeriv1, stateDeriv2] using
      hasDerivWithinAt_comp_phi_mul_deriv (fun _ hx ↦ hasDerivWithinAt_iterZ prob ψ₀ k hψk_cont hx)
        (hφ_cd 2) (hφ_mem 2) ht
  · simpa only [stateDeriv1, stateDeriv2] using hψk_d t ht
  · simpa only [stateDeriv1, stateDeriv2] using
      hasDerivWithinAt_comp_phi_mul_deriv hψk_d (hφ_cd 3) (hφ_mem 3) ht

private lemma derivWithin_stateLift_eq (prob : BVPProblem) {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {k : ℕ} (hψk_cont : ContinuousOn (iterPsi prob ψ₀ k) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    derivWithin (fun s ↦ (s, prob.inducedState (iterPsi prob ψ₀ k) s)) (Icc 0 1) t =
      stateDeriv1 prob ψ₀ k t :=
  (hasDerivWithinAt_stateLift prob hφ_cd hφ_mem hψk_cont ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma iteratedDerivWithin_two_stateLift_eq (prob : BVPProblem) {ψ₀ : ℝ → ℝ}
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {k : ℕ} (hψk_cd : ContDiffOn ℝ 2 (iterPsi prob ψ₀ k) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin 2 (fun s ↦ (s, prob.inducedState (iterPsi prob ψ₀ k) s)) (Icc 0 1) t =
      stateDeriv2 prob ψ₀ k t := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hEq : EqOn (derivWithin (fun s ↦ (s, prob.inducedState (iterPsi prob ψ₀ k) s)) (Icc 0 1))
      (stateDeriv1 prob ψ₀ k) (Icc 0 1) := fun _ hs ↦
    derivWithin_stateLift_eq prob hφ_cd hφ_mem hψk_cd.continuousOn hs
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hEq (hEq ht)]
  exact (hasDerivWithinAt_stateDeriv1 prob hφ_cd hφ_mem hψk_cd ht).derivWithin (hud t ht)

/-- Uniform-in-iteration `C^2` bounds for `iterPsi prob ψ₀ k`: there exist `B₀, B₁, B₂ ≥ 0`
bounding `|ψ_k|`, `|ψ_k'|`, and `|ψ_k''|` simultaneously for all `k : ℕ` on `[0, 1]`. -/
theorem exists_uniform_c2_bound_iterPsi (prob : BVPProblem) {M : ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) :
    ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 1 →
        |iterPsi prob ψ₀ k t| ≤ B₀ ∧
        |derivWithin (iterPsi prob ψ₀ k) (Icc 0 1) t| ≤ B₁ ∧
        |iteratedDerivWithin 2 (iterPsi prob ψ₀ k) (Icc 0 1) t| ≤ B₂ := by
  have hud_I : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hud_D : UniqueDiffOn ℝ (prob.domainD M) := uniqueDiffOn_domainD prob hM
  have hprop2 : ∀ k : ℕ, ContDiffOn ℝ 2 (iterPsi prob ψ₀ k) (Icc 0 1) := fun k ↦
    (prop2 prob hφ_cd hφ_mem hf_cd hf_bd hψ₀_cd hψ₀_bd k).1
  have hψ_bd : ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 1 → |iterPsi prob ψ₀ k t| ≤ M := fun k _ ht ↦
    iterPsi_abs_le prob (fun m ↦ (hφ_cd m).continuousOn) hφ_mem hf_cd.continuousOn hf_bd
      hψ₀_cd.continuousOn hψ₀_bd k ht
  have hcomp_D : IsCompact (prob.domainD M) := prob.isCompact_domainD M
  have hK_of : ∀ j : ℕ, (j : WithTop ℕ∞) ≤ 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ prob.domainD M,
        ‖iteratedFDerivWithin ℝ j (Function.uncurry prob.f) (prob.domainD M) p‖ ≤ C := by
    intro j hj
    have hcont : ContinuousOn
        (iteratedFDerivWithin ℝ j (Function.uncurry prob.f) (prob.domainD M))
        (prob.domainD M) :=
      hf_cd.continuousOn_iteratedFDerivWithin hj hud_D
    obtain ⟨C, hC⟩ := hcomp_D.exists_bound_of_continuousOn hcont
    exact ⟨max 0 C, le_max_left 0 C, fun p hp ↦ (hC p hp).trans (le_max_right 0 C)⟩
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := hK_of 0 (by norm_num)
  obtain ⟨K₁, _, hK₁⟩ := hK_of 1 (by norm_num)
  obtain ⟨K₂, _, hK₂⟩ := hK_of 2 (by norm_num)
  let K : ℝ := max K₀ (max K₁ K₂)
  have hK_nn : 0 ≤ K := hK₀_nn.trans (le_max_left _ _)
  have hK_le : ∀ i ≤ 2, ∀ p ∈ prob.domainD M,
      ‖iteratedFDerivWithin ℝ i (Function.uncurry prob.f) (prob.domainD M) p‖ ≤ K := by
    intro i hi p hp
    interval_cases i
    · exact (hK₀ p hp).trans (le_max_left _ _)
    · exact (hK₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hK₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Φ₁ : ℝ := ∑ m : Fin 4, supNormIcc (derivWithin (prob.φ m) (Icc 0 1))
  let Φ₂ : ℝ := ∑ m : Fin 4, supNormIcc (iteratedDerivWithin 2 (prob.φ m) (Icc 0 1))
  have hΦ₁_nn : 0 ≤ Φ₁ := Finset.sum_nonneg fun _ _ ↦ supNormIcc_nonneg _
  have hΦ₂_nn : 0 ≤ Φ₂ := Finset.sum_nonneg fun _ _ ↦ supNormIcc_nonneg _
  have hφ_d1 : ∀ m : Fin 4, ∀ t ∈ Icc 0 1, |derivWithin (prob.φ m) (Icc 0 1) t| ≤ Φ₁ :=
    fun m t ht ↦
      (abs_le_supNormIcc ((hφ_cd m).continuousOn_derivWithin hud_I (by norm_num)) ht).trans
        (Finset.single_le_sum (f := fun j : Fin 4 ↦ supNormIcc (derivWithin (prob.φ j) (Icc 0 1)))
          (fun _ _ ↦ supNormIcc_nonneg _) (Finset.mem_univ m))
  have hφ_d2 : ∀ m : Fin 4, ∀ t ∈ Icc 0 1,
      |iteratedDerivWithin 2 (prob.φ m) (Icc 0 1) t| ≤ Φ₂ := fun m t ht ↦
    (abs_le_supNormIcc ((hφ_cd m).continuousOn_iteratedDerivWithin (by norm_num) hud_I) ht).trans
      (Finset.single_le_sum
        (f := fun j : Fin 4 ↦ supNormIcc (iteratedDerivWithin 2 (prob.φ j) (Icc 0 1)))
        (fun _ _ ↦ supNormIcc_nonneg _) (Finset.mem_univ m))
  let S_bd : ℝ := M + prob.stateBound M 2 + prob.stateBound M 4 + prob.stateBound M 6
  have hS_bd_nn : 0 ≤ S_bd := add_nonneg (add_nonneg (add_nonneg hM.le
    (prob.stateBound_nonneg hM.le 2)) (prob.stateBound_nonneg hM.le 4))
    (prob.stateBound_nonneg hM.le 6)
  have hstate_bds : ∀ (k : ℕ) (s : ℝ), s ∈ Icc 0 1 →
      |iterPsi prob ψ₀ k s| ≤ S_bd ∧ |iterY prob ψ₀ k s| ≤ S_bd ∧
        |iterV prob ψ₀ k s| ≤ S_bd ∧ |iterZ prob ψ₀ k s| ≤ S_bd := by
    intro k s hs
    have hmem := (prob.inducedState_mem_domainD (hprop2 k).continuousOn
      (fun r hr ↦ hψ_bd k r hr) hφ_mem hs).2
    have h2 : |iterY prob ψ₀ k s| ≤ prob.stateBound M 2 := hmem 2
    have h4 : |iterV prob ψ₀ k s| ≤ prob.stateBound M 4 := hmem 4
    have h6 : |iterZ prob ψ₀ k s| ≤ prob.stateBound M 6 := hmem 6
    have hp : |iterPsi prob ψ₀ k s| ≤ M := hψ_bd k s hs
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [S_bd] <;>
      linarith [prob.stateBound_nonneg hM.le 2, prob.stateBound_nonneg hM.le 4,
        prob.stateBound_nonneg hM.le 6]
  let C₁ : ℝ := max 1 (S_bd * (1 + Φ₁))
  have hC₁_one : 1 ≤ C₁ := le_max_left _ _
  have hC₁_nn : 0 ≤ C₁ := zero_le_one.trans hC₁_one
  have h_sd1_norm : ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 1 →
      ‖stateDeriv1 prob ψ₀ k t‖ ≤ C₁ := by
    intro k t ht
    dsimp only [stateDeriv1]
    rw [Prod.norm_def]
    refine max_le (by simpa only [Real.norm_eq_abs, abs_one] using hC₁_one) ?_
    refine (pi_norm_le_iff_of_nonneg hC₁_nn).2 fun i ↦ ?_
    have h_mul : ∀ a : ℝ, |a| ≤ S_bd → ∀ m : Fin 4,
        |a * derivWithin (prob.φ m) (Icc 0 1) t| ≤ C₁ := fun a ha m ↦ by
      rw [abs_mul]
      calc |a| * |derivWithin (prob.φ m) (Icc 0 1) t|
          ≤ S_bd * Φ₁ := mul_le_mul ha (hφ_d1 m t ht) (abs_nonneg _) hS_bd_nn
        _ ≤ S_bd * (1 + Φ₁) := mul_le_mul_of_nonneg_left (by linarith) hS_bd_nn
        _ ≤ C₁ := le_max_right _ _
    have h_raw : ∀ a : ℝ, |a| ≤ S_bd → |a| ≤ C₁ := fun a ha ↦
      ha.trans ((le_mul_of_one_le_right hS_bd_nn (by linarith)).trans (le_max_right _ _))
    fin_cases i <;> dsimp only [Real.norm_eq_abs]
    · exact h_raw _ (hstate_bds k t ht).2.1
    · exact h_mul _ (hstate_bds k _ (hφ_mem 0 t ht)).2.1 0
    · exact h_raw _ (hstate_bds k t ht).2.2.1
    · exact h_mul _ (hstate_bds k _ (hφ_mem 1 t ht)).2.2.1 1
    · exact h_raw _ (hstate_bds k t ht).2.2.2
    · exact h_mul _ (hstate_bds k _ (hφ_mem 2 t ht)).2.2.2 2
    · exact h_raw _ (hstate_bds k t ht).1
    · exact h_mul _ (hstate_bds k _ (hφ_mem 3 t ht)).1 3
  let B₁₀ : ℝ := supNormIcc (derivWithin ψ₀ (Icc 0 1))
  let B₁ : ℝ := max B₁₀ (K * C₁)
  have hB₁_nn : 0 ≤ B₁ := (supNormIcc_nonneg _).trans (le_max_left _ _)
  have hψ_d1_bd : ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 1 →
      |derivWithin (iterPsi prob ψ₀ k) (Icc 0 1) t| ≤ B₁ := by
    intro k t ht
    cases k with
    | zero =>
      have hcont : ContinuousOn (derivWithin ψ₀ (Icc 0 1)) (Icc 0 1) :=
        hψ₀_cd.continuousOn_derivWithin hud_I (by norm_num)
      exact (abs_le_supNormIcc hcont ht).trans (le_max_left _ _)
    | succ k =>
      let g : ℝ → ℝ × (Fin 8 → ℝ) := fun s ↦ (s, prob.inducedState (iterPsi prob ψ₀ k) s)
      have hg_cd : ContDiffOn ℝ 2 g (Icc 0 1) :=
        contDiffOn_id.prodMk (inducedState_iterPsi_contDiffOn prob hφ_cd hφ_mem (hprop2 k))
      have hg_map : MapsTo g (Icc 0 1) (prob.domainD M) := fun s hs ↦
        prob.inducedState_mem_domainD (hprop2 k).continuousOn (fun r hr ↦ hψ_bd k r hr)
          hφ_mem hs
      have hcomp := norm_iteratedFDerivWithin_comp_le (n := 1) (C := K) (D := C₁)
        hf_cd hg_cd (by norm_num) hud_D hud_I hg_map ht
        (fun i hi ↦ hK_le i (by omega) _ (hg_map ht))
        (fun i hi1 hi2 ↦ by
          have hi_eq : i = 1 := by omega
          subst hi_eq
          rw [pow_one, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            iteratedDerivWithin_one]
          simpa only [g] using
            (derivWithin_stateLift_eq prob hφ_cd hφ_mem (hprop2 k).continuousOn ht).symm ▸
              h_sd1_norm k t ht)
      have hcomp_eq : iterPsi prob ψ₀ (k + 1) = Function.uncurry prob.f ∘ g := by
        ext s
        rw [iterPsi_succ_apply, prob.opA_apply]
        rfl
      rw [← Real.norm_eq_abs, ← iteratedDerivWithin_one,
        ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin (𝕜 := ℝ), hcomp_eq]
      refine hcomp.trans ?_
      simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using le_max_right B₁₀ (K * C₁)
  let S_all : ℝ := S_bd + B₁
  have hS_all_nn : 0 ≤ S_all := add_nonneg hS_bd_nn hB₁_nn
  let C₂ : ℝ := S_all * (1 + Φ₁ ^ 2 + Φ₂)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg hS_all_nn (by positivity)
  have h_sd2_norm : ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 1 →
      ‖stateDeriv2 prob ψ₀ k t‖ ≤ C₂ := by
    intro k t ht
    dsimp only [stateDeriv2]
    rw [Prod.norm_def]
    refine max_le (by simpa only [norm_zero] using hC₂_nn) ?_
    refine (pi_norm_le_iff_of_nonneg hC₂_nn).2 fun i ↦ ?_
    have h_raw : ∀ a : ℝ, |a| ≤ S_all → |a| ≤ C₂ := fun a ha ↦
      ha.trans (le_mul_of_one_le_right hS_all_nn (by nlinarith [sq_nonneg Φ₁]))
    have h_quad : ∀ a b : ℝ, |a| ≤ S_all → |b| ≤ S_all → ∀ m : Fin 4,
        |(a * derivWithin (prob.φ m) (Icc 0 1) t) * derivWithin (prob.φ m) (Icc 0 1) t +
          b * iteratedDerivWithin 2 (prob.φ m) (Icc 0 1) t| ≤ C₂ := by
      intro a b ha hb m
      have hd1 := hφ_d1 m t ht
      have hd2 := hφ_d2 m t ht
      have hterm1 : |a * derivWithin (prob.φ m) (Icc 0 1) t *
          derivWithin (prob.φ m) (Icc 0 1) t| ≤ S_all * Φ₁ ^ 2 := by
        rw [abs_mul, abs_mul]
        have h1 : |a| * |derivWithin (prob.φ m) (Icc 0 1) t| ≤ S_all * Φ₁ :=
          mul_le_mul ha hd1 (abs_nonneg _) hS_all_nn
        exact (mul_le_mul h1 hd1 (abs_nonneg _) (mul_nonneg hS_all_nn hΦ₁_nn)).trans_eq
          (by ring)
      have hterm2 : |b * iteratedDerivWithin 2 (prob.φ m) (Icc 0 1) t| ≤ S_all * Φ₂ := by
        rw [abs_mul]
        exact mul_le_mul hb hd2 (abs_nonneg _) hS_all_nn
      calc |(a * derivWithin (prob.φ m) (Icc 0 1) t) * derivWithin (prob.φ m) (Icc 0 1) t +
              b * iteratedDerivWithin 2 (prob.φ m) (Icc 0 1) t|
          ≤ |a * derivWithin (prob.φ m) (Icc 0 1) t * derivWithin (prob.φ m) (Icc 0 1) t| +
              |b * iteratedDerivWithin 2 (prob.φ m) (Icc 0 1) t| := abs_add_le _ _
        _ ≤ S_all * Φ₁ ^ 2 + S_all * Φ₂ := add_le_add hterm1 hterm2
        _ ≤ C₂ := by dsimp only [C₂]; nlinarith
    have hS_le : ∀ x, x ≤ S_bd → x ≤ S_all := fun x hx ↦ hx.trans (by linarith)
    have hB₁_le : ∀ x, x ≤ B₁ → x ≤ S_all := fun x hx ↦ hx.trans (by linarith)
    fin_cases i <;> dsimp only [Real.norm_eq_abs]
    · exact h_raw _ (hS_le _ (hstate_bds k t ht).2.2.1)
    · exact h_quad _ _ (hS_le _ (hstate_bds k _ (hφ_mem 0 t ht)).2.2.1)
        (hS_le _ (hstate_bds k _ (hφ_mem 0 t ht)).2.1) 0
    · exact h_raw _ (hS_le _ (hstate_bds k t ht).2.2.2)
    · exact h_quad _ _ (hS_le _ (hstate_bds k _ (hφ_mem 1 t ht)).2.2.2)
        (hS_le _ (hstate_bds k _ (hφ_mem 1 t ht)).2.2.1) 1
    · exact h_raw _ (hS_le _ (hstate_bds k t ht).1)
    · exact h_quad _ _ (hS_le _ (hstate_bds k _ (hφ_mem 2 t ht)).1)
        (hS_le _ (hstate_bds k _ (hφ_mem 2 t ht)).2.2.2) 2
    · exact h_raw _ (hB₁_le _ (hψ_d1_bd k t ht))
    · exact h_quad _ _ (hB₁_le _ (hψ_d1_bd k _ (hφ_mem 3 t ht)))
        (hS_le _ (hstate_bds k _ (hφ_mem 3 t ht)).1) 3
  let D₂ : ℝ := max 1 (max C₁ C₂)
  have hD₂_one : 1 ≤ D₂ := le_max_left _ _
  let B₂₀ : ℝ := supNormIcc (iteratedDerivWithin 2 ψ₀ (Icc 0 1))
  let B₂ : ℝ := max B₂₀ (2 * K * D₂ ^ 2)
  have hB₂_nn : 0 ≤ B₂ := (supNormIcc_nonneg _).trans (le_max_left _ _)
  refine ⟨M, B₁, B₂, hM.le, hB₁_nn, hB₂_nn, fun k t ht ↦ ?_⟩
  refine ⟨hψ_bd k t ht, hψ_d1_bd k t ht, ?_⟩
  cases k with
  | zero =>
    have hcont : ContinuousOn (iteratedDerivWithin 2 ψ₀ (Icc 0 1)) (Icc 0 1) :=
      hψ₀_cd.continuousOn_iteratedDerivWithin (by norm_num) hud_I
    exact (abs_le_supNormIcc hcont ht).trans (le_max_left _ _)
  | succ k =>
    let g : ℝ → ℝ × (Fin 8 → ℝ) := fun s ↦ (s, prob.inducedState (iterPsi prob ψ₀ k) s)
    have hg_cd : ContDiffOn ℝ 2 g (Icc 0 1) :=
      contDiffOn_id.prodMk (inducedState_iterPsi_contDiffOn prob hφ_cd hφ_mem (hprop2 k))
    have hg_map : MapsTo g (Icc 0 1) (prob.domainD M) := fun s hs ↦
      prob.inducedState_mem_domainD (hprop2 k).continuousOn (fun r hr ↦ hψ_bd k r hr)
        hφ_mem hs
    have hcomp := norm_iteratedFDerivWithin_comp_le (n := 2) (C := K) (D := D₂)
      hf_cd hg_cd (by norm_num) hud_D hud_I hg_map ht
      (fun i hi ↦ hK_le i hi _ (hg_map ht))
      (fun i hi1 hi2 ↦ by
        interval_cases i
        · rw [pow_one, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            iteratedDerivWithin_one,
            derivWithin_stateLift_eq prob hφ_cd hφ_mem (hprop2 k).continuousOn ht]
          exact (h_sd1_norm k t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
        · rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            iteratedDerivWithin_two_stateLift_eq prob hφ_cd hφ_mem (hprop2 k) ht]
          have hC₂_D₂ : C₂ ≤ D₂ := (le_max_right _ _).trans (le_max_right _ _)
          exact (h_sd2_norm k t ht).trans (hC₂_D₂.trans (by nlinarith)))
    have hcomp_eq : iterPsi prob ψ₀ (k + 1) = Function.uncurry prob.f ∘ g := by
      ext s
      rw [iterPsi_succ_apply, prob.opA_apply]
      rfl
    rw [← Real.norm_eq_abs,
      ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin (𝕜 := ℝ), hcomp_eq]
    refine hcomp.trans ?_
    norm_num only [Nat.factorial_two, Nat.cast_ofNat]
    exact le_max_right B₂₀ (2 * K * D₂ ^ 2)

/-- Uniform-in-iteration `C^2` bounds for the canonical iteration starting at
`canonicalPsiZero prob`. -/
theorem exists_uniform_c2_bound_canonicalIterPsi (prob : BVPProblem) {M : ℝ} (hM : 0 < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M) :
    ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      ∀ (k : ℕ) (t : ℝ), t ∈ Icc 0 1 →
        |iterPsi prob (canonicalPsiZero prob) k t| ≤ B₀ ∧
        |derivWithin (iterPsi prob (canonicalPsiZero prob) k) (Icc 0 1) t| ≤ B₁ ∧
        |iteratedDerivWithin 2 (iterPsi prob (canonicalPsiZero prob) k) (Icc 0 1) t| ≤ B₂ :=
  exists_uniform_c2_bound_iterPsi prob hM hφ_cd hφ_mem hf_cd hf_bd
    (contDiffOn_canonicalPsiZero prob hM.le hf_cd)
    (fun _ ht ↦ abs_canonicalPsiZero_le prob hM.le hf_bd ht)

end UniformC2Bounds

end Papers.arxiv_2208_05685

end

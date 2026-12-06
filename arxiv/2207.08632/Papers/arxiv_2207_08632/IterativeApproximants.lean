module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08632.IterativePolySchemes

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Concrete VIM and BLUES Iterative Approximants and Operator Bridges

This module formalizes the concrete PDE integral recurrences for the Mann, Ishikawa, and Hybrid
Picard--Krasnoselskii iterative procedures applied to the variational iteration method (VIM) and
the Beyond Linear Use of Equation Superposition (BLUES) function method, together with bridges
equating abstract operator iterates, separable polynomial representations, and concrete PDE
integral recurrences from Jonas Berx, *Convergence acceleration for the BLUES function method*
(`arXiv:2207.08632`).

## Main declarations

* **Concrete PDE integral recurrences**: `vimMannSeq`, `vimIshikawaMid`, `vimIshikawaSeq`,
  `vimIshikawaLiteralMid`, `vimIshikawaLiteralSeq`, `vimHybridMid`, `vimHybridSeq`,
  `bluesMannSeq`, `bluesIshikawaMid`, `bluesIshikawaSeq`, `bluesHybridMid`, and `bluesHybridSeq`.
* **Operator and polynomial bridges**: equivalence theorems `picardIter_*`, `mannIter_*`,
  `ishikawaIter_*`, `ishikawaMid_*`, `hybridIter_*`, `hybridMid_*`, and `*_eq_poly` relating
  abstract operator iterates, temporal polynomials, and concrete PDE integral recurrences.

## Source correspondence

`BLUES_convergence.tex` Section 4: Eq. (12) (`vimMannSeq`, `BLUES_convergence.tex:218`), Eq. (15)
(`vimIshikawaSeq`, repaired sign; `vimIshikawaLiteralSeq`, literal sign, `:237--243`), Eq. (18)
(`vimHybridSeq`, `:251--257`), Eq. (20) (`bluesMannSeq`, `:280`), Eq. (22) (`bluesIshikawaSeq`,
`:297`), and Eq. (25) (`bluesHybridSeq`, `:315`).

## Source notes

* In Section 4 (`BLUES_convergence.tex:241`), Eq. (15) prints
  $+\alpha_n \int_0^t \mathrm{d}s\,(\cdots)$ instead of $-\alpha_n \int_0^t \mathrm{d}s\,(\cdots)$
  in the second update equation, breaking the $\beta_n = 0$ reduction to Eq. (12)
  (`BLUES_convergence.tex:218`, proved in `Papers.arxiv_2207_08632.IterativeReductions`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set

/-! ### 1. Concrete PDE Integral Recurrences -/

/-- Concrete Mann VIM integral recurrence sequence. -/
@[expose] def vimMannSeq (a : ℝ) (α : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => vimInit
  | n + 1 => fun x t ↦
      vimMannSeq a α n x t - α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimMannSeq a α n) x s

/-- Base step of `vimMannSeq`. -/
@[simp, grind =]
theorem vimMannSeq_zero_step (a : ℝ) (α : ℕ → ℝ) : vimMannSeq a α 0 = vimInit := rfl
/-- Recursive step of `vimMannSeq`. -/
@[simp, grind =]
theorem vimMannSeq_succ (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimMannSeq a α (n + 1) x t =
      vimMannSeq a α n x t - α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimMannSeq a α n) x s :=
  rfl
/-- Recursor representation of `vimMannSeq`. -/
theorem vimMannSeq_def (a : ℝ) (α : ℕ → ℝ) :
    vimMannSeq a α = Nat.rec vimInit
      (fun n u x t ↦ u x t - α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a u x s) := by
  refine funext fun n ↦ ?_
  induction n with | zero => rfl | succ _ ih => ext x t; simp only [vimMannSeq_succ, ih]

/-- Concrete Ishikawa VIM integral recurrence sequence (repaired sign). -/
@[expose] def vimIshikawaSeq (a : ℝ) (α β : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => vimInit
  | n + 1 => fun x t ↦
      let v := fun y r ↦ vimIshikawaSeq a α β n y r -
        β n * ∫ s in (0 : ℝ)..r, nonlinearPDEOp a (vimIshikawaSeq a α β n) y s
      (1 - α n) * vimIshikawaSeq a α β n x t + α n * v x t -
        α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a v x s

/-- Intermediate predictor for `vimIshikawaSeq`. -/
@[expose] def vimIshikawaMid (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  vimIshikawaSeq a α β n x t -
    β n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaSeq a α β n) x s

/-- Function-level defining formula for `vimIshikawaMid`. -/
theorem vimIshikawaMid_def (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    vimIshikawaMid a α β n = fun x t ↦ vimIshikawaSeq a α β n x t -
      β n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaSeq a α β n) x s := rfl
/-- Pointwise evaluation formula for `vimIshikawaMid`. -/
@[simp, grind =]
theorem vimIshikawaMid_apply (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaMid a α β n x t = vimIshikawaSeq a α β n x t -
      β n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaSeq a α β n) x s := rfl
/-- Base step of `vimIshikawaSeq`. -/
@[simp, grind =]
theorem vimIshikawaSeq_zero_step (a : ℝ) (α β : ℕ → ℝ) : vimIshikawaSeq a α β 0 = vimInit := rfl
/-- Recursive step of `vimIshikawaSeq`. -/
@[simp, grind =]
theorem vimIshikawaSeq_succ (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaSeq a α β (n + 1) x t =
      (1 - α n) * vimIshikawaSeq a α β n x t + α n * vimIshikawaMid a α β n x t -
        α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaMid a α β n) x s := rfl
/-- Recursor representation of `vimIshikawaSeq`. -/
theorem vimIshikawaSeq_def (a : ℝ) (α β : ℕ → ℝ) :
    vimIshikawaSeq a α β = Nat.rec vimInit
      (fun n u x t ↦
        let v := fun y r ↦ u y r - β n * ∫ s in (0 : ℝ)..r, nonlinearPDEOp a u y s
        (1 - α n) * u x t + α n * v x t - α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a v x s) := by
  refine funext fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ _ ih => ext x t; simp only [vimIshikawaSeq_succ, vimIshikawaMid_def, ih]

/-- Literal printed Ishikawa VIM integral recurrence sequence (`+` sign on outer integral). -/
@[expose] def vimIshikawaLiteralSeq (a : ℝ) (α β : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => vimInit
  | n + 1 => fun x t ↦
      let v := fun y r ↦ vimIshikawaLiteralSeq a α β n y r -
        β n * ∫ s in (0 : ℝ)..r, nonlinearPDEOp a (vimIshikawaLiteralSeq a α β n) y s
      (1 - α n) * vimIshikawaLiteralSeq a α β n x t + α n * v x t +
        α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a v x s

/-- Intermediate predictor for `vimIshikawaLiteralSeq`. -/
@[expose] def vimIshikawaLiteralMid (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  vimIshikawaLiteralSeq a α β n x t -
    β n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaLiteralSeq a α β n) x s

/-- Function-level defining formula for `vimIshikawaLiteralMid`. -/
theorem vimIshikawaLiteralMid_def (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    vimIshikawaLiteralMid a α β n = fun x t ↦ vimIshikawaLiteralSeq a α β n x t -
      β n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaLiteralSeq a α β n) x s := rfl
/-- Pointwise evaluation formula for `vimIshikawaLiteralMid`. -/
@[simp, grind =]
theorem vimIshikawaLiteralMid_apply (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaLiteralMid a α β n x t = vimIshikawaLiteralSeq a α β n x t -
      β n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaLiteralSeq a α β n) x s := rfl
/-- Base step of `vimIshikawaLiteralSeq`. -/
@[simp, grind =]
theorem vimIshikawaLiteralSeq_zero_step (a : ℝ) (α β : ℕ → ℝ) :
    vimIshikawaLiteralSeq a α β 0 = vimInit := rfl
/-- Recursive step of `vimIshikawaLiteralSeq`. -/
@[simp, grind =]
theorem vimIshikawaLiteralSeq_succ (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaLiteralSeq a α β (n + 1) x t =
      (1 - α n) * vimIshikawaLiteralSeq a α β n x t + α n * vimIshikawaLiteralMid a α β n x t +
        α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimIshikawaLiteralMid a α β n) x s := rfl
/-- Recursor representation of `vimIshikawaLiteralSeq`. -/
theorem vimIshikawaLiteralSeq_def (a : ℝ) (α β : ℕ → ℝ) :
    vimIshikawaLiteralSeq a α β = Nat.rec vimInit
      (fun n u x t ↦
        let v := fun y r ↦ u y r - β n * ∫ s in (0 : ℝ)..r, nonlinearPDEOp a u y s
        (1 - α n) * u x t + α n * v x t + α n * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a v x s) := by
  refine funext fun n ↦ ?_
  induction n with | zero => rfl | succ _ ih =>
    ext x t; simp only [vimIshikawaLiteralSeq_succ, vimIshikawaLiteralMid_def, ih]

/-- Concrete Hybrid Picard--Krasnoselskii VIM integral recurrence sequence. -/
@[expose] def vimHybridSeq (a lam : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => vimInit
  | n + 1 => fun x t ↦
      let v := fun y r ↦ vimHybridSeq a lam n y r -
        lam * ∫ s in (0 : ℝ)..r, nonlinearPDEOp a (vimHybridSeq a lam n) y s
      v x t - ∫ s in (0 : ℝ)..t, nonlinearPDEOp a v x s

/-- Intermediate predictor for `vimHybridSeq`. -/
@[expose] def vimHybridMid (a lam : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  vimHybridSeq a lam n x t - lam * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimHybridSeq a lam n) x s

/-- Function-level defining formula for `vimHybridMid`. -/
theorem vimHybridMid_def (a lam : ℝ) (n : ℕ) :
    vimHybridMid a lam n = fun x t ↦ vimHybridSeq a lam n x t -
      lam * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimHybridSeq a lam n) x s := rfl
/-- Pointwise evaluation formula for `vimHybridMid`. -/
@[simp, grind =]
theorem vimHybridMid_apply (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    vimHybridMid a lam n x t = vimHybridSeq a lam n x t -
      lam * ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimHybridSeq a lam n) x s := rfl
/-- Base step of `vimHybridSeq`. -/
@[simp, grind =]
theorem vimHybridSeq_zero_step (a lam : ℝ) : vimHybridSeq a lam 0 = vimInit := rfl
/-- Recursive step of `vimHybridSeq`. -/
@[simp, grind =]
theorem vimHybridSeq_succ (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    vimHybridSeq a lam (n + 1) x t =
      vimHybridMid a lam n x t - ∫ s in (0 : ℝ)..t, nonlinearPDEOp a (vimHybridMid a lam n) x s :=
  rfl
/-- Recursor representation of `vimHybridSeq`. -/
theorem vimHybridSeq_def (a lam : ℝ) :
    vimHybridSeq a lam = Nat.rec vimInit
      (fun _ u x t ↦
        let v := fun y r ↦ u y r - lam * ∫ s in (0 : ℝ)..r, nonlinearPDEOp a u y s
        v x t - ∫ s in (0 : ℝ)..t, nonlinearPDEOp a v x s) := by
  refine funext fun n ↦ ?_
  induction n with | zero => rfl | succ _ ih =>
    ext x t; simp only [vimHybridSeq_succ, vimHybridMid_def, ih]

/-- Concrete Mann BLUES integral recurrence sequence. -/
@[expose] def bluesMannSeq (a : ℝ) (α : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => bluesInit a
  | n + 1 => fun x t ↦
      (1 - α n) * bluesMannSeq a α n x t + α n * bluesInit a x t +
        α n * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesMannSeq a α n) x s

/-- Base step of `bluesMannSeq`. -/
@[simp, grind =]
theorem bluesMannSeq_zero_step (a : ℝ) (α : ℕ → ℝ) : bluesMannSeq a α 0 = bluesInit a := rfl
/-- Recursive step of `bluesMannSeq`. -/
@[simp, grind =]
theorem bluesMannSeq_succ (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    bluesMannSeq a α (n + 1) x t =
      (1 - α n) * bluesMannSeq a α n x t + α n * bluesInit a x t +
        α n * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesMannSeq a α n) x s := rfl
/-- Recursor representation of `bluesMannSeq`. -/
theorem bluesMannSeq_def (a : ℝ) (α : ℕ → ℝ) :
    bluesMannSeq a α = Nat.rec (bluesInit a)
      (fun n u x t ↦ (1 - α n) * u x t + α n * bluesInit a x t +
        α n * ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp u x s) := by
  refine funext fun n ↦ ?_
  induction n with | zero => rfl | succ _ ih => ext x t; simp only [bluesMannSeq_succ, ih]

/-- Concrete Ishikawa BLUES integral recurrence sequence. -/
@[expose] def bluesIshikawaSeq (a : ℝ) (α β : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => bluesInit a
  | n + 1 => fun x t ↦
      let v := fun y r ↦ (1 - β n) * bluesIshikawaSeq a α β n y r + β n * bluesInit a y r +
        β n * ∫ s in (0 : ℝ)..r,
          bluesGreen a (r - s) * residualPDEOp (bluesIshikawaSeq a α β n) y s
      (1 - α n) * bluesIshikawaSeq a α β n x t + α n * bluesInit a x t +
        α n * ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp v x s

/-- Intermediate predictor for `bluesIshikawaSeq`. -/
@[expose] def bluesIshikawaMid (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  (1 - β n) * bluesIshikawaSeq a α β n x t + β n * bluesInit a x t +
    β n * ∫ s in (0 : ℝ)..t,
      bluesGreen a (t - s) * residualPDEOp (bluesIshikawaSeq a α β n) x s

/-- Function-level defining formula for `bluesIshikawaMid`. -/
theorem bluesIshikawaMid_def (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    bluesIshikawaMid a α β n = fun x t ↦
      (1 - β n) * bluesIshikawaSeq a α β n x t + β n * bluesInit a x t +
        β n * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesIshikawaSeq a α β n) x s := rfl
/-- Pointwise evaluation formula for `bluesIshikawaMid`. -/
@[simp, grind =]
theorem bluesIshikawaMid_apply (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    bluesIshikawaMid a α β n x t =
      (1 - β n) * bluesIshikawaSeq a α β n x t + β n * bluesInit a x t +
        β n * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesIshikawaSeq a α β n) x s := rfl
/-- Base step of `bluesIshikawaSeq`. -/
@[simp, grind =]
theorem bluesIshikawaSeq_zero_step (a : ℝ) (α β : ℕ → ℝ) :
    bluesIshikawaSeq a α β 0 = bluesInit a := rfl
/-- Recursive step of `bluesIshikawaSeq`. -/
@[simp, grind =]
theorem bluesIshikawaSeq_succ (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    bluesIshikawaSeq a α β (n + 1) x t =
      (1 - α n) * bluesIshikawaSeq a α β n x t + α n * bluesInit a x t +
        α n * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesIshikawaMid a α β n) x s := rfl
/-- Recursor representation of `bluesIshikawaSeq`. -/
theorem bluesIshikawaSeq_def (a : ℝ) (α β : ℕ → ℝ) :
    bluesIshikawaSeq a α β = Nat.rec (bluesInit a)
      (fun n u x t ↦
        let v := fun y r ↦ (1 - β n) * u y r + β n * bluesInit a y r +
          β n * ∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * residualPDEOp u y s
        (1 - α n) * u x t + α n * bluesInit a x t +
          α n * ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp v x s) := by
  refine funext fun n ↦ ?_
  induction n with | zero => rfl | succ _ ih =>
    ext x t; simp only [bluesIshikawaSeq_succ, bluesIshikawaMid_def, ih]

/-- Concrete Hybrid Picard--Krasnoselskii BLUES integral recurrence sequence. -/
@[expose] def bluesHybridSeq (a lam : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => bluesInit a
  | n + 1 => fun x t ↦
      let v := fun y r ↦ (1 - lam) * bluesHybridSeq a lam n y r + lam * bluesInit a y r +
        lam * ∫ s in (0 : ℝ)..r,
          bluesGreen a (r - s) * residualPDEOp (bluesHybridSeq a lam n) y s
      bluesInit a x t + ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp v x s

/-- Intermediate predictor for `bluesHybridSeq`. -/
@[expose] def bluesHybridMid (a lam : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  (1 - lam) * bluesHybridSeq a lam n x t + lam * bluesInit a x t +
    lam * ∫ s in (0 : ℝ)..t,
      bluesGreen a (t - s) * residualPDEOp (bluesHybridSeq a lam n) x s

/-- Function-level defining formula for `bluesHybridMid`. -/
theorem bluesHybridMid_def (a lam : ℝ) (n : ℕ) :
    bluesHybridMid a lam n = fun x t ↦
      (1 - lam) * bluesHybridSeq a lam n x t + lam * bluesInit a x t +
        lam * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesHybridSeq a lam n) x s := rfl
/-- Pointwise evaluation formula for `bluesHybridMid`. -/
@[simp, grind =]
theorem bluesHybridMid_apply (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    bluesHybridMid a lam n x t =
      (1 - lam) * bluesHybridSeq a lam n x t + lam * bluesInit a x t +
        lam * ∫ s in (0 : ℝ)..t,
          bluesGreen a (t - s) * residualPDEOp (bluesHybridSeq a lam n) x s := rfl
/-- Base step of `bluesHybridSeq`. -/
@[simp, grind =]
theorem bluesHybridSeq_zero_step (a lam : ℝ) : bluesHybridSeq a lam 0 = bluesInit a := rfl
/-- Recursive step of `bluesHybridSeq`. -/
@[simp, grind =]
theorem bluesHybridSeq_succ (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    bluesHybridSeq a lam (n + 1) x t =
      bluesInit a x t + ∫ s in (0 : ℝ)..t,
        bluesGreen a (t - s) * residualPDEOp (bluesHybridMid a lam n) x s := rfl
/-- Recursor representation of `bluesHybridSeq`. -/
theorem bluesHybridSeq_def (a lam : ℝ) :
    bluesHybridSeq a lam = Nat.rec (bluesInit a)
      (fun _ u x t ↦
        let v := fun y r ↦ (1 - lam) * u y r + lam * bluesInit a y r +
          lam * ∫ s in (0 : ℝ)..r, bluesGreen a (r - s) * residualPDEOp u y s
        bluesInit a x t + ∫ s in (0 : ℝ)..t, bluesGreen a (t - s) * residualPDEOp v x s) := by
  refine funext fun n ↦ ?_
  induction n with | zero => rfl | succ _ ih =>
    ext x t; simp only [bluesHybridSeq_succ, bluesHybridMid_def, ih]

/-! ### 2. Equivalence of Operator Iterates, Polynomials, and PDE Recurrences -/

private lemma vimOp_eq_separable_poly {u : ℝ → ℝ → ℝ} {P : Polynomial ℝ}
    (hu : ∀ y s, u y s = Real.exp (-y) * P.eval s) (hP : P.eval 0 = 1) (a x t : ℝ) :
    vimOp a u x t = Real.exp (-x) * (vimPolyStep a P).eval t := by
  have hfn : u = fun y s ↦ Real.exp (-y) * P.eval s := funext fun y ↦ funext (hu y)
  rw [hfn, vimOp_separable_poly_of_eval_zero a hP x t]

private lemma separable_vim_affine_combo {u₁ u₂ : ℝ → ℝ → ℝ} {P₁ P₂ : Polynomial ℝ}
    (h₁ : ∀ y s, u₁ y s = Real.exp (-y) * P₁.eval s)
    (h₂ : ∀ y s, u₂ y s = Real.exp (-y) * P₂.eval s) (c x t : ℝ) :
    ((1 - c) • u₁ + c • u₂) x t = Real.exp (-x) * ((1 - c) • P₁ + c • P₂).eval t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁ x t, h₂ x t,
    Polynomial.eval_add, Polynomial.eval_smul]; ring

private lemma bluesOp_eq_separable_poly (a : ℝ) {u : ℝ → ℝ → ℝ} {Q : Polynomial ℝ}
    (hu : ∀ y s, 0 ≤ s → u y s = Real.exp (-a * s - y) * Q.eval s)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesOp a u x t = Real.exp (-a * t - x) * (bluesPolyStep Q).eval t := by
  rw [bluesOp_congr_on_Icc a x ht fun y s hs ↦ hu y s hs.1]
  exact bluesOp_separable_poly a Q x ht

private lemma separable_blues_affine_combo (a : ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {Q₁ Q₂ : Polynomial ℝ}
    (h₁ : ∀ y s, 0 ≤ s → u₁ y s = Real.exp (-a * s - y) * Q₁.eval s)
    (h₂ : ∀ y s, 0 ≤ s → u₂ y s = Real.exp (-a * s - y) * Q₂.eval s)
    (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((1 - c) • u₁ + c • u₂) x t =
      Real.exp (-a * t - x) * ((1 - c) • Q₁ + c • Q₂).eval t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁ x t ht, h₂ x t ht,
    Polynomial.eval_add, Polynomial.eval_smul]; ring

/-- Picard VIM iterates equal `vimPicardApprox`. -/
theorem picardIter_vimOp_eq_vimPicardApprox (a : ℝ) (n : ℕ) (x t : ℝ) :
    picardIter (vimOp a) vimInit n x t = vimPicardApprox a n x t :=
  iterate_vimOp_eq_vimPicardApprox a n x t
/-- Picard VIM iterates match the separable temporal polynomial `vimPicardPoly`. -/
theorem picardIter_vimOp_eq_poly (a : ℝ) (n : ℕ) (x t : ℝ) :
    picardIter (vimOp a) vimInit n x t = Real.exp (-x) * (vimPicardPoly a n).eval t := by
  rw [picardIter_vimOp_eq_vimPicardApprox, vimPicardApprox_apply, vimPicardPoly_eval]

/-- Picard BLUES iterates equal `bluesPicardApprox` for $t \ge 0$. -/
theorem picardIter_bluesOp_eq_bluesPicardApprox (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    picardIter (bluesOp a) (bluesInit a) n x t = bluesPicardApprox a n x t :=
  iterate_bluesOp_eq_bluesPicardApprox a n x ht
/-- Picard BLUES iterates match the modulated temporal polynomial `bluesPicardPoly` for
$t \ge 0$. -/
theorem picardIter_bluesOp_eq_poly (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    picardIter (bluesOp a) (bluesInit a) n x t =
      Real.exp (-a * t - x) * (bluesPicardPoly n).eval t := by
  rw [picardIter_bluesOp_eq_bluesPicardApprox a n x ht, bluesPicardApprox_apply,
    bluesPicardPoly_eval]

/-- Mann VIM iterates match the separable temporal polynomial `vimMannPoly`. -/
theorem mannIter_vimOp_eq_poly (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    mannIter α (vimOp a) vimInit n x t = Real.exp (-x) * (vimMannPoly a α n).eval t := by
  induction n generalizing x t with
  | zero => exact vimInit_eq_separable_one x t
  | succ k ih =>
    exact separable_vim_affine_combo ih
      (fun y s ↦ vimOp_eq_separable_poly ih (vimMannPoly_eval_zero a α k) a y s) (α k) x t
/-- Mann VIM operator iterates coincide with the concrete integral recurrence `vimMannSeq`. -/
theorem mannIter_vimOp_eq_vimMannSeq (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    mannIter α (vimOp a) vimInit n x t = vimMannSeq a α n x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ k ih =>
    have hfn : mannIter α (vimOp a) vimInit k = vimMannSeq a α k := by ext y r; exact ih y r
    rw [mannIter_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vimOp_apply, hfn, vimMannSeq_succ]; ring
/-- Concrete Mann VIM recurrence `vimMannSeq` matches `vimMannPoly`. -/
theorem vimMannSeq_eq_poly (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimMannSeq a α n x t = Real.exp (-x) * (vimMannPoly a α n).eval t := by
  rw [← mannIter_vimOp_eq_vimMannSeq, mannIter_vimOp_eq_poly]

/-- Ishikawa VIM iterates match the separable temporal polynomial `vimIshikawaPoly`. -/
theorem ishikawaIter_vimOp_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaIter α β (vimOp a) vimInit n x t =
      Real.exp (-x) * (vimIshikawaPoly a α β n).eval t := by
  induction n generalizing x t with
  | zero => exact vimInit_eq_separable_one x t
  | succ k ih =>
    have hTu : ∀ y s, vimOp a (ishikawaIter α β (vimOp a) vimInit k) y s =
        Real.exp (-y) * (vimPolyStep a (vimIshikawaPoly a α β k)).eval s :=
      fun y s ↦ vimOp_eq_separable_poly ih (vimIshikawaPoly_eval_zero a α β k) a y s
    have hv : ∀ y s, ishikawaMid α β (vimOp a) vimInit k y s =
        Real.exp (-y) * (vimIshikawaMidPoly a α β k).eval s :=
      fun y s ↦ separable_vim_affine_combo ih hTu (β k) y s
    have hTv : ∀ y s, vimOp a (ishikawaMid α β (vimOp a) vimInit k) y s =
        Real.exp (-y) * (vimPolyStep a (vimIshikawaMidPoly a α β k)).eval s :=
      fun y s ↦ vimOp_eq_separable_poly hv (vimIshikawaMidPoly_eval_zero a α β k) a y s
    exact separable_vim_affine_combo ih hTv (α k) x t
/-- Ishikawa VIM intermediate predictors match `vimIshikawaMidPoly`. -/
theorem ishikawaMid_vimOp_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaMid α β (vimOp a) vimInit n x t =
      Real.exp (-x) * (vimIshikawaMidPoly a α β n).eval t := by
  have hu := ishikawaIter_vimOp_eq_poly a α β n
  have hTu : ∀ y s, vimOp a (ishikawaIter α β (vimOp a) vimInit n) y s =
      Real.exp (-y) * (vimPolyStep a (vimIshikawaPoly a α β n)).eval s :=
    fun y s ↦ vimOp_eq_separable_poly hu (vimIshikawaPoly_eval_zero a α β n) a y s
  exact separable_vim_affine_combo hu hTu (β n) x t

private lemma ishikawaIter_and_mid_vimOp_eq_seq (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    ishikawaIter α β (vimOp a) vimInit n = vimIshikawaSeq a α β n ∧
      ishikawaMid α β (vimOp a) vimInit n = vimIshikawaMid a α β n := by
  induction n with
  | zero =>
    refine ⟨rfl, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [ishikawaMid_apply, ishikawaIter_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vimOp_apply, vimIshikawaMid_apply,
      vimIshikawaSeq_zero_step]; ring
  | succ k ih =>
    have hsucc : ishikawaIter α β (vimOp a) vimInit (k + 1) = vimIshikawaSeq a α β (k + 1) := by
      refine funext fun x ↦ funext fun t ↦ ?_
      rw [ishikawaIter_succ_eq_mid]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vimOp_apply, ih.1, ih.2,
        vimIshikawaSeq_succ]; ring
    refine ⟨hsucc, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [ishikawaMid_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vimOp_apply, hsucc,
      vimIshikawaMid_apply]; ring

/-- Ishikawa VIM operator iterates coincide with `vimIshikawaSeq`. -/
theorem ishikawaIter_vimOp_eq_vimIshikawaSeq (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaIter α β (vimOp a) vimInit n x t = vimIshikawaSeq a α β n x t :=
  congrFun (congrFun (ishikawaIter_and_mid_vimOp_eq_seq a α β n).1 x) t
/-- Ishikawa VIM intermediate predictors coincide with `vimIshikawaMid`. -/
theorem ishikawaMid_vimOp_eq_vimIshikawaMid (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaMid α β (vimOp a) vimInit n x t = vimIshikawaMid a α β n x t :=
  congrFun (congrFun (ishikawaIter_and_mid_vimOp_eq_seq a α β n).2 x) t
/-- Concrete Ishikawa VIM recurrence `vimIshikawaSeq` matches `vimIshikawaPoly`. -/
theorem vimIshikawaSeq_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaSeq a α β n x t = Real.exp (-x) * (vimIshikawaPoly a α β n).eval t := by
  rw [← ishikawaIter_vimOp_eq_vimIshikawaSeq, ishikawaIter_vimOp_eq_poly]
/-- Concrete Ishikawa VIM predictor `vimIshikawaMid` matches `vimIshikawaMidPoly`. -/
theorem vimIshikawaMid_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaMid a α β n x t = Real.exp (-x) * (vimIshikawaMidPoly a α β n).eval t := by
  rw [← ishikawaMid_vimOp_eq_vimIshikawaMid, ishikawaMid_vimOp_eq_poly]

/-- Hybrid Picard--Krasnoselskii VIM iterates match `vimHybridPoly`. -/
theorem hybridIter_vimOp_eq_poly (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiIter lam (vimOp a) vimInit n x t =
      Real.exp (-x) * (vimHybridPoly a lam n).eval t := by
  induction n generalizing x t with
  | zero => exact vimInit_eq_separable_one x t
  | succ k ih =>
    have hTu : ∀ y s, vimOp a (hybridPicardKrasnoselskiiIter lam (vimOp a) vimInit k) y s =
        Real.exp (-y) * (vimPolyStep a (vimHybridPoly a lam k)).eval s :=
      fun y s ↦ vimOp_eq_separable_poly ih (vimHybridPoly_eval_zero a lam k) a y s
    have hv : ∀ y s, hybridPicardKrasnoselskiiMid lam (vimOp a) vimInit k y s =
        Real.exp (-y) * (vimHybridMidPoly a lam k).eval s :=
      fun y s ↦ separable_vim_affine_combo ih hTu lam y s
    exact vimOp_eq_separable_poly hv (vimHybridMidPoly_eval_zero a lam k) a x t
/-- Hybrid Picard--Krasnoselskii VIM intermediate predictors match `vimHybridMidPoly`. -/
theorem hybridMid_vimOp_eq_poly (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiMid lam (vimOp a) vimInit n x t =
      Real.exp (-x) * (vimHybridMidPoly a lam n).eval t := by
  have hu := hybridIter_vimOp_eq_poly a lam n
  have hTu : ∀ y s, vimOp a (hybridPicardKrasnoselskiiIter lam (vimOp a) vimInit n) y s =
      Real.exp (-y) * (vimPolyStep a (vimHybridPoly a lam n)).eval s :=
    fun y s ↦ vimOp_eq_separable_poly hu (vimHybridPoly_eval_zero a lam n) a y s
  exact separable_vim_affine_combo hu hTu lam x t

private lemma hybridIter_and_mid_vimOp_eq_seq (a lam : ℝ) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam (vimOp a) vimInit n = vimHybridSeq a lam n ∧
      hybridPicardKrasnoselskiiMid lam (vimOp a) vimInit n = vimHybridMid a lam n := by
  induction n with
  | zero =>
    refine ⟨rfl, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [hybridPicardKrasnoselskiiMid_apply, hybridPicardKrasnoselskiiIter_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vimOp_apply, vimHybridMid_apply,
      vimHybridSeq_zero_step]; ring
  | succ k ih =>
    have hsucc :
        hybridPicardKrasnoselskiiIter lam (vimOp a) vimInit (k + 1) =
          vimHybridSeq a lam (k + 1) := by
      refine funext fun x ↦ funext fun t ↦ ?_
      rw [hybridPicardKrasnoselskiiIter_succ_eq_mid, vimOp_apply, ih.2, vimHybridSeq_succ]
    refine ⟨hsucc, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [hybridPicardKrasnoselskiiMid_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vimOp_apply, hsucc,
      vimHybridMid_apply]; ring

/-- Hybrid Picard--Krasnoselskii VIM operator iterates coincide with `vimHybridSeq`. -/
theorem hybridIter_vimOp_eq_vimHybridSeq (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiIter lam (vimOp a) vimInit n x t = vimHybridSeq a lam n x t :=
  congrFun (congrFun (hybridIter_and_mid_vimOp_eq_seq a lam n).1 x) t
/-- Hybrid Picard--Krasnoselskii VIM intermediate predictors coincide with `vimHybridMid`. -/
theorem hybridMid_vimOp_eq_vimHybridMid (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiMid lam (vimOp a) vimInit n x t = vimHybridMid a lam n x t :=
  congrFun (congrFun (hybridIter_and_mid_vimOp_eq_seq a lam n).2 x) t
/-- Concrete Hybrid Picard--Krasnoselskii VIM recurrence `vimHybridSeq` matches
`vimHybridPoly`. -/
theorem vimHybridSeq_eq_poly (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    vimHybridSeq a lam n x t = Real.exp (-x) * (vimHybridPoly a lam n).eval t := by
  rw [← hybridIter_vimOp_eq_vimHybridSeq, hybridIter_vimOp_eq_poly]
/-- Concrete Hybrid Picard--Krasnoselskii VIM predictor `vimHybridMid` matches
`vimHybridMidPoly`. -/
theorem vimHybridMid_eq_poly (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    vimHybridMid a lam n x t = Real.exp (-x) * (vimHybridMidPoly a lam n).eval t := by
  rw [← hybridMid_vimOp_eq_vimHybridMid, hybridMid_vimOp_eq_poly]

/-- Mann BLUES iterates match the modulated temporal polynomial `bluesMannPoly` for
$t \ge 0$. -/
theorem mannIter_bluesOp_eq_poly (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mannIter α (bluesOp a) (bluesInit a) n x t =
      Real.exp (-a * t - x) * (bluesMannPoly α n).eval t := by
  induction n generalizing x t with
  | zero => exact bluesInit_eq_separable_one a x t
  | succ k ih =>
    exact separable_blues_affine_combo a ih
      (fun y s hs ↦ bluesOp_eq_separable_poly a ih y hs) (α k) x ht
/-- Mann BLUES operator iterates coincide with the concrete integral recurrence
`bluesMannSeq`. -/
theorem mannIter_bluesOp_eq_bluesMannSeq (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    mannIter α (bluesOp a) (bluesInit a) n x t = bluesMannSeq a α n x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ k ih =>
    have hfn : mannIter α (bluesOp a) (bluesInit a) k = bluesMannSeq a α k := by
      ext y r; exact ih y r
    rw [mannIter_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bluesOp_apply, ← bluesInit_apply a x t,
      hfn, bluesMannSeq_succ]; ring
/-- Concrete Mann BLUES recurrence `bluesMannSeq` matches `bluesMannPoly` for $t \ge 0$. -/
theorem bluesMannSeq_eq_poly (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesMannSeq a α n x t = Real.exp (-a * t - x) * (bluesMannPoly α n).eval t := by
  rw [← mannIter_bluesOp_eq_bluesMannSeq, mannIter_bluesOp_eq_poly a α n x ht]

/-- Ishikawa BLUES iterates match the modulated temporal polynomial `bluesIshikawaPoly` for
$t \ge 0$. -/
theorem ishikawaIter_bluesOp_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ishikawaIter α β (bluesOp a) (bluesInit a) n x t =
      Real.exp (-a * t - x) * (bluesIshikawaPoly α β n).eval t := by
  induction n generalizing x t with
  | zero => exact bluesInit_eq_separable_one a x t
  | succ k ih =>
    have hTu : ∀ y s, 0 ≤ s →
        bluesOp a (ishikawaIter α β (bluesOp a) (bluesInit a) k) y s =
          Real.exp (-a * s - y) * (bluesPolyStep (bluesIshikawaPoly α β k)).eval s :=
      fun y s hs ↦ bluesOp_eq_separable_poly a ih y hs
    have hv : ∀ y s, 0 ≤ s →
        ishikawaMid α β (bluesOp a) (bluesInit a) k y s =
          Real.exp (-a * s - y) * (bluesIshikawaMidPoly α β k).eval s :=
      fun y s hs ↦ separable_blues_affine_combo a ih hTu (β k) y hs
    have hTv : ∀ y s, 0 ≤ s →
        bluesOp a (ishikawaMid α β (bluesOp a) (bluesInit a) k) y s =
          Real.exp (-a * s - y) * (bluesPolyStep (bluesIshikawaMidPoly α β k)).eval s :=
      fun y s hs ↦ bluesOp_eq_separable_poly a hv y hs
    exact separable_blues_affine_combo a ih hTv (α k) x ht
/-- Ishikawa BLUES intermediate predictors match `bluesIshikawaMidPoly` for $t \ge 0$. -/
theorem ishikawaMid_bluesOp_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ishikawaMid α β (bluesOp a) (bluesInit a) n x t =
      Real.exp (-a * t - x) * (bluesIshikawaMidPoly α β n).eval t := by
  have hu := ishikawaIter_bluesOp_eq_poly a α β n
  have hTu : ∀ y s, 0 ≤ s →
      bluesOp a (ishikawaIter α β (bluesOp a) (bluesInit a) n) y s =
        Real.exp (-a * s - y) * (bluesPolyStep (bluesIshikawaPoly α β n)).eval s :=
    fun y s hs ↦ bluesOp_eq_separable_poly a hu y hs
  exact separable_blues_affine_combo a hu hTu (β n) x ht

private lemma ishikawaIter_and_mid_bluesOp_eq_seq (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    ishikawaIter α β (bluesOp a) (bluesInit a) n = bluesIshikawaSeq a α β n ∧
      ishikawaMid α β (bluesOp a) (bluesInit a) n = bluesIshikawaMid a α β n := by
  induction n with
  | zero =>
    refine ⟨rfl, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [ishikawaMid_apply, ishikawaIter_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bluesOp_apply, ← bluesInit_apply a x t,
      bluesIshikawaMid_apply, bluesIshikawaSeq_zero_step]; ring
  | succ k ih =>
    have hsucc :
        ishikawaIter α β (bluesOp a) (bluesInit a) (k + 1) =
          bluesIshikawaSeq a α β (k + 1) := by
      refine funext fun x ↦ funext fun t ↦ ?_
      rw [ishikawaIter_succ_eq_mid]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bluesOp_apply, ← bluesInit_apply a x t,
        ih.1, ih.2, bluesIshikawaSeq_succ]; ring
    refine ⟨hsucc, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [ishikawaMid_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bluesOp_apply, ← bluesInit_apply a x t,
      hsucc, bluesIshikawaMid_apply]; ring

/-- Ishikawa BLUES operator iterates coincide with `bluesIshikawaSeq`. -/
theorem ishikawaIter_bluesOp_eq_bluesIshikawaSeq (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaIter α β (bluesOp a) (bluesInit a) n x t = bluesIshikawaSeq a α β n x t :=
  congrFun (congrFun (ishikawaIter_and_mid_bluesOp_eq_seq a α β n).1 x) t
/-- Ishikawa BLUES intermediate predictors coincide with `bluesIshikawaMid`. -/
theorem ishikawaMid_bluesOp_eq_bluesIshikawaMid (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaMid α β (bluesOp a) (bluesInit a) n x t = bluesIshikawaMid a α β n x t :=
  congrFun (congrFun (ishikawaIter_and_mid_bluesOp_eq_seq a α β n).2 x) t
/-- Concrete Ishikawa BLUES recurrence `bluesIshikawaSeq` matches `bluesIshikawaPoly` for
$t \ge 0$. -/
theorem bluesIshikawaSeq_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    bluesIshikawaSeq a α β n x t =
      Real.exp (-a * t - x) * (bluesIshikawaPoly α β n).eval t := by
  rw [← ishikawaIter_bluesOp_eq_bluesIshikawaSeq, ishikawaIter_bluesOp_eq_poly a α β n x ht]
/-- Concrete Ishikawa BLUES predictor `bluesIshikawaMid` matches `bluesIshikawaMidPoly` for
$t \ge 0$. -/
theorem bluesIshikawaMid_eq_poly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    bluesIshikawaMid a α β n x t =
      Real.exp (-a * t - x) * (bluesIshikawaMidPoly α β n).eval t := by
  rw [← ishikawaMid_bluesOp_eq_bluesIshikawaMid, ishikawaMid_bluesOp_eq_poly a α β n x ht]

/-- Hybrid Picard--Krasnoselskii BLUES iterates match `bluesHybridPoly` for $t \ge 0$. -/
theorem hybridIter_bluesOp_eq_poly (a lam : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hybridPicardKrasnoselskiiIter lam (bluesOp a) (bluesInit a) n x t =
      Real.exp (-a * t - x) * (bluesHybridPoly lam n).eval t := by
  induction n generalizing x t with
  | zero => exact bluesInit_eq_separable_one a x t
  | succ k ih =>
    have hTu : ∀ y s, 0 ≤ s →
        bluesOp a (hybridPicardKrasnoselskiiIter lam (bluesOp a) (bluesInit a) k) y s =
          Real.exp (-a * s - y) * (bluesPolyStep (bluesHybridPoly lam k)).eval s :=
      fun y s hs ↦ bluesOp_eq_separable_poly a ih y hs
    have hv : ∀ y s, 0 ≤ s →
        hybridPicardKrasnoselskiiMid lam (bluesOp a) (bluesInit a) k y s =
          Real.exp (-a * s - y) * (bluesHybridMidPoly lam k).eval s :=
      fun y s hs ↦ separable_blues_affine_combo a ih hTu lam y hs
    exact bluesOp_eq_separable_poly a hv x ht
/-- Hybrid Picard--Krasnoselskii BLUES intermediate predictors match `bluesHybridMidPoly` for
$t \ge 0$. -/
theorem hybridMid_bluesOp_eq_poly (a lam : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hybridPicardKrasnoselskiiMid lam (bluesOp a) (bluesInit a) n x t =
      Real.exp (-a * t - x) * (bluesHybridMidPoly lam n).eval t := by
  have hu := hybridIter_bluesOp_eq_poly a lam n
  have hTu : ∀ y s, 0 ≤ s →
      bluesOp a (hybridPicardKrasnoselskiiIter lam (bluesOp a) (bluesInit a) n) y s =
        Real.exp (-a * s - y) * (bluesPolyStep (bluesHybridPoly lam n)).eval s :=
    fun y s hs ↦ bluesOp_eq_separable_poly a hu y hs
  exact separable_blues_affine_combo a hu hTu lam x ht

private lemma hybridIter_and_mid_bluesOp_eq_seq (a lam : ℝ) (n : ℕ) :
    hybridPicardKrasnoselskiiIter lam (bluesOp a) (bluesInit a) n = bluesHybridSeq a lam n ∧
      hybridPicardKrasnoselskiiMid lam (bluesOp a) (bluesInit a) n = bluesHybridMid a lam n := by
  induction n with
  | zero =>
    refine ⟨rfl, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [hybridPicardKrasnoselskiiMid_apply, hybridPicardKrasnoselskiiIter_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bluesOp_apply, ← bluesInit_apply a x t,
      bluesHybridMid_apply, bluesHybridSeq_zero_step]; ring
  | succ k ih =>
    have hsucc :
        hybridPicardKrasnoselskiiIter lam (bluesOp a) (bluesInit a) (k + 1) =
          bluesHybridSeq a lam (k + 1) := by
      refine funext fun x ↦ funext fun t ↦ ?_
      rw [hybridPicardKrasnoselskiiIter_succ_eq_mid, bluesOp_apply, ← bluesInit_apply a x t, ih.2,
        bluesHybridSeq_succ]
    refine ⟨hsucc, funext fun x ↦ funext fun t ↦ ?_⟩
    rw [hybridPicardKrasnoselskiiMid_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bluesOp_apply, ← bluesInit_apply a x t,
      hsucc, bluesHybridMid_apply]; ring

/-- Hybrid Picard--Krasnoselskii BLUES operator iterates coincide with `bluesHybridSeq`. -/
theorem hybridIter_bluesOp_eq_bluesHybridSeq (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiIter lam (bluesOp a) (bluesInit a) n x t =
      bluesHybridSeq a lam n x t :=
  congrFun (congrFun (hybridIter_and_mid_bluesOp_eq_seq a lam n).1 x) t
/-- Hybrid Picard--Krasnoselskii BLUES intermediate predictors coincide with
`bluesHybridMid`. -/
theorem hybridMid_bluesOp_eq_bluesHybridMid (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiMid lam (bluesOp a) (bluesInit a) n x t =
      bluesHybridMid a lam n x t :=
  congrFun (congrFun (hybridIter_and_mid_bluesOp_eq_seq a lam n).2 x) t
/-- Concrete Hybrid Picard--Krasnoselskii BLUES recurrence `bluesHybridSeq` matches
`bluesHybridPoly` for $t \ge 0$. -/
theorem bluesHybridSeq_eq_poly (a lam : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesHybridSeq a lam n x t = Real.exp (-a * t - x) * (bluesHybridPoly lam n).eval t := by
  rw [← hybridIter_bluesOp_eq_bluesHybridSeq, hybridIter_bluesOp_eq_poly a lam n x ht]
/-- Concrete Hybrid Picard--Krasnoselskii BLUES predictor `bluesHybridMid` matches
`bluesHybridMidPoly` for $t \ge 0$. -/
theorem bluesHybridMid_eq_poly (a lam : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesHybridMid a lam n x t = Real.exp (-a * t - x) * (bluesHybridMidPoly lam n).eval t := by
  rw [← hybridMid_bluesOp_eq_bluesHybridMid, hybridMid_bluesOp_eq_poly a lam n x ht]

end Papers.arxiv_2207_08632

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method for second-order partial differential equations: application to a nonlinear
   telegrapher equation", arXiv:2205.08823 (v1), https://arxiv.org/abs/2205.08823v1, DOI:
   https://doi.org/10.1016/j.padiff.2022.100392. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08823.MatrixBlues
public import Papers.arxiv_2205_08823.Telegrapher
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Initial-Condition Benchmark and First-Order Approximant

This module formalizes the trigonometric initial-condition example of Section 3 (`sec:telegrapher`,
Eqs. `eq:zeroth-order_filled` and `eq:first-order_filled`, lines 289–302) of Berx and Indekeu
(`arXiv:2205.08823v1`), with parameters $\alpha = 1$, $f(x) = 1 + \sin x$, and $g(x) = 0$:

1. Exact verification of the zeroth-order approximant
   $\mathbf{U}^{(0)}(x,t) = (\sin x + t + e^{-t}, \, 1 - e^{-t})^\top$
   (Eq. `eq:zeroth-order_filled`).
2. Exact computation of the residual $\mathcal{R}_x \mathbf{U}^{(0)}$ and closed-form verification
   of the first-order BLUES approximant
   $\mathbf{U}^{(1)}(x,t) = (u^{(1)}(x,t), u^{(1)}_t(x,t))^\top$ (repaired Eq.
   `eq:first-order_filled`), proved via linear ODE uniqueness (`eq_bluesDuhamel_of_differentiable`).
3. Compiling counterexample showing that the printed Eq. `eq:first-order_filled` (which writes
   $t^3$ instead of $2t^3$ in the $x$-independent polynomial bracket) disagrees with the true
   first BLUES iterate at `(c = 1, x = 0, t = 1)`.

## Main declarations

- `Papers.arxiv_2205_08823.trigInitPos`: Initial position $f(x) = 1 + \sin x$.
- `Papers.arxiv_2205_08823.trigZerothU`, `Papers.arxiv_2205_08823.trigZerothV`: Components of
  Eq. `eq:zeroth-order_filled`.
- `Papers.arxiv_2205_08823.trigZerothApprox_eq`: Proof that `bluesIter ... 0 x t` equals
  `![trigZerothU x t, trigZerothV x t]`.
- `Papers.arxiv_2205_08823.trigFirstU`, `Papers.arxiv_2205_08823.trigFirstV`: Exact repaired
  components of Eq. `eq:first-order_filled` (with `2 * t ^ 3`).
- `Papers.arxiv_2205_08823.trigFirstV_eq_deriv_t`: Derivative relation
  $v^{(1)}(x,t) = u^{(1)}_t(x,t)$.
- `Papers.arxiv_2205_08823.trigFirstApprox_eq`: Proof that the first BLUES iterate
  `bluesIter ... 1 x t` equals `![trigFirstU c x t, trigFirstV c x t]`.
- `Papers.arxiv_2205_08823.printedTrigFirstU_ne_bluesIter`: Counterexample showing the printed
  Eq. `eq:first-order_filled` differs from the first BLUES iterate by $t^3 / 6$.

## Source correspondence

- `BLUES_telegrapher16May_elsarticle.tex`, Section 3
  (`sec:telegrapher`, Eqs. `eq:zeroth-order_filled` and `eq:first-order_filled`, lines 289–302).

## Formalization Notes

- In Eq. `eq:first-order_filled` (line 299), the $x$-independent bracket is printed as
  $(t^3 - 6t^2 + 9t)$; evaluating Eq. `eq:iteration_telegrapher` from $\mathbf{U}^{(0)}$ gives
  $(2t^3 - 6t^2 + 9t)$ instead (differing by $t^3 / 6$).
-/

namespace Papers.arxiv_2205_08823

open MeasureTheory
open scoped Matrix

public section

/-- Initial position $f(x) = 1 + \sin x$ for
Eqs. `eq:zeroth-order_filled`–`eq:first-order_filled`. -/
noncomputable def trigInitPos (x : ℝ) : ℝ :=
  1 + Real.sin x

theorem trigInitPos_def : trigInitPos = fun x ↦ 1 + Real.sin x := by
  unfold trigInitPos
  rfl

@[simp]
theorem trigInitPos_apply (x : ℝ) : trigInitPos x = 1 + Real.sin x := by
  unfold trigInitPos
  rfl

/-- Zeroth-order position approximant $u^{(0)}(x,t) = \sin x + t + e^{-t}$
(Eq. `eq:zeroth-order_filled`). -/
noncomputable def trigZerothU (x t : ℝ) : ℝ :=
  Real.sin x + t + Real.exp (-t)

theorem trigZerothU_def : trigZerothU = fun x t ↦ Real.sin x + t + Real.exp (-t) := by
  unfold trigZerothU
  rfl

@[simp]
theorem trigZerothU_apply (x t : ℝ) : trigZerothU x t = Real.sin x + t + Real.exp (-t) := by
  unfold trigZerothU
  rfl

/-- Zeroth-order velocity approximant $v^{(0)}(x,t) = 1 - e^{-t}$
(Eq. `eq:zeroth-order_filled`). -/
noncomputable def trigZerothV (_x t : ℝ) : ℝ :=
  1 - Real.exp (-t)

theorem trigZerothV_def : trigZerothV = fun _ t ↦ 1 - Real.exp (-t) := by
  unfold trigZerothV
  rfl

@[simp]
theorem trigZerothV_apply (x t : ℝ) : trigZerothV x t = 1 - Real.exp (-t) := by
  unfold trigZerothV
  rfl

/-- Verification of Eq. `eq:zeroth-order_filled`: for $\alpha = 1$, $f(x) = 1 + \sin x$, and
$g(x) = 0$, the zeroth BLUES iterate equals $(\sin x + t + e^{-t}, \, 1 - e^{-t})^\top$. -/
theorem trigZerothApprox_eq (c x t : ℝ) :
    bluesIter (telegrapherCoeffMatrix 1) (telegrapherResidualOp c)
        (telegrapherInit trigInitPos 0) telegrapherSource 0 x t =
      ![trigZerothU x t, trigZerothV x t] := by
  rw [bluesIter_zero_telegrapher one_ne_zero (telegrapherResidualOp c) trigInitPos 0 x t]
  funext i
  fin_cases i <;>
    simp [telegrapherZerothApprox_0, telegrapherZerothApprox_1, trigInitPos_apply,
      trigZerothU_apply, trigZerothV_apply]
  ring

private theorem dx2_trigZerothU (x t : ℝ) : dx2 trigZerothU x t = -Real.sin x := by
  rw [dx2_apply]
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ trigZerothU z t) y = Real.cos y := by
    intro y
    have h1 : HasDerivAt (fun z ↦ Real.sin z + t + Real.exp (-t)) (Real.cos y) y := by
      simpa using ((Real.hasDerivAt_sin y).add_const t).add_const (Real.exp (-t))
    exact h1.deriv
  have hd2 : HasDerivAt (fun y ↦ deriv (fun z ↦ trigZerothU z t) y) (-Real.sin x) x := by
    have heq : (fun y ↦ deriv (fun z ↦ trigZerothU z t) y) = Real.cos := funext hd1
    rw [heq]
    exact Real.hasDerivAt_cos x
  exact hd2.deriv

/-- Closed-form evaluation of the residual $\mathcal{R}_x \mathbf{U}^{(0)}(x,t)$ for the
trigonometric example: the second component equals
$c^2 u^{(0)}_{xx} - (u^{(0)})^2 = -(c^2 + 2t + 2e^{-t})\sin x + \frac{1}{2}\cos(2x) -
(\frac{1}{2} + (t + e^{-t})^2)$. -/
theorem trigZeroth_residual_apply_1 (c x t : ℝ) :
    telegrapherResidualOp c
        (bluesIter (telegrapherCoeffMatrix 1) (telegrapherResidualOp c)
          (telegrapherInit trigInitPos 0) telegrapherSource 0) x t 1 =
      -(c ^ 2 + 2 * t + 2 * Real.exp (-t)) * Real.sin x + Real.cos (2 * x) / 2 -
        (1 / 2 + (t + Real.exp (-t)) ^ 2) := by
  have heq_fn : (fun y s ↦ bluesIter (telegrapherCoeffMatrix 1) (telegrapherResidualOp c)
      (telegrapherInit trigInitPos 0) telegrapherSource 0 y s 0) = trigZerothU := by
    funext y s
    rw [trigZerothApprox_eq c y s]
    rfl
  have hval : bluesIter (telegrapherCoeffMatrix 1) (telegrapherResidualOp c)
      (telegrapherInit trigInitPos 0) telegrapherSource 0 x t 0 = trigZerothU x t := by
    rw [trigZerothApprox_eq c x t]
    rfl
  rw [telegrapherResidualOp_apply_1, heq_fn, hval, dx2_trigZerothU, trigZerothU_apply]
  have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [two_mul, Real.cos_add]
    have hsq := Real.sin_sq_add_cos_sq x
    nlinarith
  linarith [hcos2]

/-- Exact first-order position approximant $u^{(1)}(x,t)$ (repaired Eq. `eq:first-order_filled`,
using `2 * t ^ 3` in place of the misprinted `t ^ 3`):
$$u^{(1)}(x,t) = \sin x \left[e^{-t}(2t - (c^2 - 4)) - t^2 - (c^2 - 2)t + (c^2 - 3)\right]
  + \frac{1}{2}\cos(2x)(e^{-t} + t - 1)
  - \frac{1}{6}\left[3e^{-2t} - e^{-t}(6t^2 + 12t + 9) + (2t^3 - 6t^2 + 9t)\right].$$ -/
noncomputable def trigFirstU (c x t : ℝ) : ℝ :=
  Real.sin x *
      (Real.exp (-t) * (2 * t - (c ^ 2 - 4)) - t ^ 2 - (c ^ 2 - 2) * t + (c ^ 2 - 3)) +
    Real.cos (2 * x) / 2 * (Real.exp (-t) + t - 1) -
    (3 * Real.exp (-2 * t) - Real.exp (-t) * (6 * t ^ 2 + 12 * t + 9) +
      (2 * t ^ 3 - 6 * t ^ 2 + 9 * t)) / 6

theorem trigFirstU_def (c : ℝ) :
    trigFirstU c = fun x t ↦
      Real.sin x *
          (Real.exp (-t) * (2 * t - (c ^ 2 - 4)) - t ^ 2 - (c ^ 2 - 2) * t + (c ^ 2 - 3)) +
        Real.cos (2 * x) / 2 * (Real.exp (-t) + t - 1) -
        (3 * Real.exp (-2 * t) - Real.exp (-t) * (6 * t ^ 2 + 12 * t + 9) +
          (2 * t ^ 3 - 6 * t ^ 2 + 9 * t)) / 6 := by
  unfold trigFirstU
  rfl

@[simp]
theorem trigFirstU_apply (c x t : ℝ) :
    trigFirstU c x t =
      Real.sin x *
          (Real.exp (-t) * (2 * t - (c ^ 2 - 4)) - t ^ 2 - (c ^ 2 - 2) * t + (c ^ 2 - 3)) +
        Real.cos (2 * x) / 2 * (Real.exp (-t) + t - 1) -
        (3 * Real.exp (-2 * t) - Real.exp (-t) * (6 * t ^ 2 + 12 * t + 9) +
          (2 * t ^ 3 - 6 * t ^ 2 + 9 * t)) / 6 := by
  unfold trigFirstU
  rfl

/-- Exact first-order velocity approximant $v^{(1)}(x,t) = u^{(1)}_t(x,t)$
(Eq. `eq:first-order_filled`). -/
noncomputable def trigFirstV (c x t : ℝ) : ℝ :=
  Real.sin x *
      (Real.exp (-t) * (-2 * t + c ^ 2 - 2) - 2 * t - (c ^ 2 - 2)) +
    Real.cos (2 * x) / 2 * (-Real.exp (-t) + 1) -
    (-6 * Real.exp (-2 * t) + Real.exp (-t) * (6 * t ^ 2 - 3) +
      (6 * t ^ 2 - 12 * t + 9)) / 6

theorem trigFirstV_def (c : ℝ) :
    trigFirstV c = fun x t ↦
      Real.sin x *
          (Real.exp (-t) * (-2 * t + c ^ 2 - 2) - 2 * t - (c ^ 2 - 2)) +
        Real.cos (2 * x) / 2 * (-Real.exp (-t) + 1) -
        (-6 * Real.exp (-2 * t) + Real.exp (-t) * (6 * t ^ 2 - 3) +
          (6 * t ^ 2 - 12 * t + 9)) / 6 := by
  unfold trigFirstV
  rfl

@[simp]
theorem trigFirstV_apply (c x t : ℝ) :
    trigFirstV c x t =
      Real.sin x *
          (Real.exp (-t) * (-2 * t + c ^ 2 - 2) - 2 * t - (c ^ 2 - 2)) +
        Real.cos (2 * x) / 2 * (-Real.exp (-t) + 1) -
        (-6 * Real.exp (-2 * t) + Real.exp (-t) * (6 * t ^ 2 - 3) +
          (6 * t ^ 2 - 12 * t + 9)) / 6 := by
  unfold trigFirstV
  rfl

private theorem hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using hc

private theorem hasDerivAt_exp_neg_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hc := (Real.hasDerivAt_exp (-2 * t)).comp t hm
  simpa [Function.comp_def, mul_comm] using hc

private theorem hasDerivAt_trigFirstU (c x t : ℝ) :
    HasDerivAt (fun s ↦ trigFirstU c x s) (trigFirstV c x t) t := by
  have hA : HasDerivAt
      (fun s ↦ Real.exp (-s) * (2 * s - (c ^ 2 - 4)) - s ^ 2 - (c ^ 2 - 2) * s + (c ^ 2 - 3))
      (Real.exp (-t) * (-2 * t + c ^ 2 - 2) - 2 * t - (c ^ 2 - 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - (c ^ 2 - 4)) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (c ^ 2 - 4)
    have hprod := (hasDerivAt_exp_neg t).mul hlin
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hlin2 : HasDerivAt (fun s : ℝ ↦ (c ^ 2 - 2) * s) (c ^ 2 - 2) t := by
      simpa using (hasDerivAt_id t).const_mul (c ^ 2 - 2)
    have hcomb := ((hprod.sub hpow).sub hlin2).add_const (c ^ 2 - 3)
    refine hcomb.congr_deriv ?_
    ring
  have hB : HasDerivAt (fun s ↦ Real.exp (-s) + s - 1) (-Real.exp (-t) + 1) t := by
    simpa using ((hasDerivAt_exp_neg t).add (hasDerivAt_id t)).sub_const 1
  have hD : HasDerivAt
      (fun s ↦ (3 * Real.exp (-2 * s) - Real.exp (-s) * (6 * s ^ 2 + 12 * s + 9) +
        (2 * s ^ 3 - 6 * s ^ 2 + 9 * s)) / 6)
      ((-6 * Real.exp (-2 * t) + Real.exp (-t) * (6 * t ^ 2 - 3) +
        (6 * t ^ 2 - 12 * t + 9)) / 6) t := by
    have h1 := (hasDerivAt_exp_neg_two t).const_mul (3 : ℝ)
    have hpoly1 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2 + 12 * s + 9) (12 * t + 12) t := by
      have hp2 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2) (12 * t) t := by
        have hraw := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
        refine hraw.congr_deriv ?_
        ring
      have hp1 : HasDerivAt (fun s : ℝ ↦ 12 * s) 12 t := by
        simpa using (hasDerivAt_id t).const_mul (12 : ℝ)
      exact (hp2.add hp1).add_const 9
    have h2 := (hasDerivAt_exp_neg t).mul hpoly1
    have hpoly2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 - 6 * s ^ 2 + 9 * s)
        (6 * t ^ 2 - 12 * t + 9) t := by
      have hp3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (6 * t ^ 2) t := by
        have hraw := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
        refine hraw.congr_deriv ?_
        ring
      have hp2 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2) (12 * t) t := by
        have hraw := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
        refine hraw.congr_deriv ?_
        ring
      have hp1 : HasDerivAt (fun s : ℝ ↦ 9 * s) 9 t := by
        simpa using (hasDerivAt_id t).const_mul (9 : ℝ)
      exact (hp3.sub hp2).add hp1
    have hcomb := ((h1.sub h2).add hpoly2).div_const 6
    refine hcomb.congr_deriv ?_
    ring
  have hfull := ((hA.const_mul (Real.sin x)).add (hB.const_mul (Real.cos (2 * x) / 2))).sub hD
  refine hfull.congr_deriv ?_
  simp [trigFirstV_apply]

/-- Derivative identity $v^{(1)}(x,t) = u^{(1)}_t(x,t)$ of Eq. `eq:first-order_filled`. -/
theorem trigFirstV_eq_deriv_t (c x t : ℝ) :
    trigFirstV c x t = deriv (fun s ↦ trigFirstU c x s) t :=
  (hasDerivAt_trigFirstU c x t).deriv.symm

private theorem hasDerivAt_trigFirstV (c x t : ℝ) :
    HasDerivAt (fun s ↦ trigFirstV c x s)
      (-trigFirstV c x t + 1 +
        (-(c ^ 2 + 2 * t + 2 * Real.exp (-t)) * Real.sin x + Real.cos (2 * x) / 2 -
          (1 / 2 + (t + Real.exp (-t)) ^ 2))) t := by
  have hA : HasDerivAt
      (fun s ↦ Real.exp (-s) * (-2 * s + c ^ 2 - 2) - 2 * s - (c ^ 2 - 2))
      (Real.exp (-t) * (2 * t - c ^ 2) - 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s + c ^ 2 - 2) (-2) t := by
      simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).add_const (c ^ 2)).sub_const 2
    have hprod := (hasDerivAt_exp_neg t).mul hlin
    have hlin2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcomb := (hprod.sub hlin2).sub_const (c ^ 2 - 2)
    refine hcomb.congr_deriv ?_
    ring
  have hB : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s) + 1) (Real.exp (-t)) t := by
    simpa using ((hasDerivAt_exp_neg t).neg).add_const 1
  have hD : HasDerivAt
      (fun s ↦ (-6 * Real.exp (-2 * s) + Real.exp (-s) * (6 * s ^ 2 - 3) +
        (6 * s ^ 2 - 12 * s + 9)) / 6)
      ((12 * Real.exp (-2 * t) - Real.exp (-t) * (6 * t ^ 2 - 12 * t - 3) +
        (12 * t - 12)) / 6) t := by
    have h1 := (hasDerivAt_exp_neg_two t).const_mul (-6 : ℝ)
    have hpoly1 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2 - 3) (12 * t) t := by
      have hp2 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2) (12 * t) t := by
        have hraw := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
        refine hraw.congr_deriv ?_
        ring
      exact hp2.sub_const 3
    have h2 := (hasDerivAt_exp_neg t).mul hpoly1
    have hpoly2 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2 - 12 * s + 9) (12 * t - 12) t := by
      have hp2 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2) (12 * t) t := by
        have hraw := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
        refine hraw.congr_deriv ?_
        ring
      have hp1 : HasDerivAt (fun s : ℝ ↦ 12 * s) 12 t := by
        simpa using (hasDerivAt_id t).const_mul (12 : ℝ)
      exact (hp2.sub hp1).add_const 9
    have hcomb := ((h1.add h2).add hpoly2).div_const 6
    refine hcomb.congr_deriv ?_
    ring
  have hfull := ((hA.const_mul (Real.sin x)).add (hB.const_mul (Real.cos (2 * x) / 2))).sub hD
  refine hfull.congr_deriv ?_
  have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [trigFirstV_apply]
  linarith [hexp2]

/-- Verification of repaired Eq. `eq:first-order_filled`: for $\alpha = 1$, $f(x) = 1 + \sin x$,
and $g(x) = 0$, the first BLUES iterate $\mathbf{U}^{(1)}(x,t)$ equals
`![trigFirstU c x t, trigFirstV c x t]`. -/
theorem trigFirstApprox_eq (c x t : ℝ) :
    bluesIter (telegrapherCoeffMatrix 1) (telegrapherResidualOp c)
        (telegrapherInit trigInitPos 0) telegrapherSource 1 x t =
      ![trigFirstU c x t, trigFirstV c x t] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := telegrapherCoeffMatrix 1
  let R := telegrapherResidualOp c
  let C := telegrapherInit trigInitPos 0
  let ψ := telegrapherSource
  let U0 := bluesIter A R C ψ 0
  let W : ℝ → ℝ → (Fin 2 → ℝ) := fun y s ↦ ![trigFirstU c y s, trigFirstV c y s]
  have hR_cont : Continuous (fun s ↦ R U0 x s) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · have hz : (fun s ↦ R U0 x s 0) = fun _ ↦ 0 :=
        funext fun s ↦ telegrapherResidualOp_apply_0 c U0 x s
      change Continuous (fun s ↦ R U0 x s 0)
      rw [hz]
      exact continuous_const
    · have h1 : (fun s ↦ R U0 x s 1) =
          fun s ↦ -(c ^ 2 + 2 * s + 2 * Real.exp (-s)) * Real.sin x + Real.cos (2 * x) / 2 -
            (1 / 2 + (s + Real.exp (-s)) ^ 2) :=
        funext fun s ↦ trigZeroth_residual_apply_1 c x s
      change Continuous (fun s ↦ R U0 x s 1)
      rw [h1]
      have hexp : Continuous (fun s : ℝ ↦ Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
      exact (((((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul hexp)).neg).mul continuous_const).add continuous_const).sub
        (continuous_const.add ((continuous_id.add hexp).pow 2))
  have hW_diff : ∀ s, DifferentiableAt ℝ (fun r ↦ W x r) s := by
    intro s
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · exact (hasDerivAt_trigFirstU c x s).differentiableAt
    · exact (hasDerivAt_trigFirstV c x s).differentiableAt
  have hW_op : ∀ s, linearTimeOp A W x s = ψ x s + R U0 x s := by
    intro s
    have hd0 : deriv (fun r ↦ W x r) s 0 = trigFirstV c x s :=
      ((hasDerivAt_pi.mp (hW_diff s).hasDerivAt) 0).deriv ▸ (hasDerivAt_trigFirstU c x s).deriv
    have hd1 : deriv (fun r ↦ W x r) s 1 =
        -trigFirstV c x s + 1 +
          (-(c ^ 2 + 2 * s + 2 * Real.exp (-s)) * Real.sin x + Real.cos (2 * x) / 2 -
            (1 / 2 + (s + Real.exp (-s)) ^ 2)) :=
      ((hasDerivAt_pi.mp (hW_diff s).hasDerivAt) 1).deriv ▸ (hasDerivAt_trigFirstV c x s).deriv
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [linearTimeOp_apply, Pi.sub_apply, Pi.add_apply, hd0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        telegrapherCoeffMatrix_00, telegrapherCoeffMatrix_01, ψ, telegrapherSource_apply_0,
        R, telegrapherResidualOp_apply_0, W, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [linearTimeOp_apply, Pi.sub_apply, Pi.add_apply, hd1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        telegrapherCoeffMatrix_10, telegrapherCoeffMatrix_11, ψ, telegrapherSource_apply_1,
        R, W, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [trigZeroth_residual_apply_1]
      ring
  have hψ_cont : Continuous (fun s ↦ ψ x s) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · have h0 : (fun s ↦ ψ x s 0) = fun _ ↦ 0 := funext fun s ↦ telegrapherSource_apply_0 x s
      change Continuous (fun s ↦ ψ x s 0)
      rw [h0]
      exact continuous_const
    · have h1 : (fun s ↦ ψ x s 1) = fun _ ↦ 1 := funext fun s ↦ telegrapherSource_apply_1 x s
      change Continuous (fun s ↦ ψ x s 1)
      rw [h1]
      exact continuous_const
  have hW_cont : Continuous (fun s ↦ linearTimeOp A W x s) := by
    simp_rw [hW_op]
    exact hψ_cont.add hR_cont
  have hrep := eq_bluesDuhamel_of_differentiable A W x t hW_diff hW_cont
  have hW0 : (fun y ↦ W y 0) = C := by
    funext y
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [W, trigFirstU_apply, C, trigInitPos_apply]
      ring
    · simp [W, trigFirstV_apply, C]
      ring
  have hsum : bluesDuhamel A C (linearTimeOp A W) x t =
      bluesIter A R C ψ 1 x t := by
    have hmul_cont : ∀ (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ → (Fin 2 → ℝ)),
        Continuous M → Continuous v → Continuous (fun s ↦ M s *ᵥ v s) := by
      intro M v hM hv
      rw [continuous_pi_iff]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply 0).comp ((continuous_apply i).comp hM)).mul
        ((continuous_apply 0).comp hv)).add
        (((continuous_apply 1).comp ((continuous_apply i).comp hM)).mul
        ((continuous_apply 1).comp hv))
    have hk_cont : Continuous (fun s ↦ bluesKernel A (t - s)) :=
      (continuous_bluesKernel A).comp (continuous_const.sub continuous_id)
    have hi1 : IntervalIntegrable (fun s ↦ bluesKernel A (t - s) *ᵥ ψ x s) volume 0 t :=
      (hmul_cont _ _ hk_cont hψ_cont).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun s ↦ bluesKernel A (t - s) *ᵥ R U0 x s) volume 0 t :=
      (hmul_cont _ _ hk_cont hR_cont).intervalIntegrable 0 t
    have hcongr : (fun s ↦ bluesKernel A (t - s) *ᵥ linearTimeOp A W x s) =
        fun s ↦ bluesKernel A (t - s) *ᵥ ψ x s + bluesKernel A (t - s) *ᵥ R U0 x s := by
      funext s
      rw [hW_op s, Matrix.mulVec_add]
    simp only [bluesDuhamel_apply, bluesIter_succ]
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    abel
  change bluesIter A R C ψ 1 x t = W x t
  rw [hrep, hW0, hsum]

/-- Printed formula for $u^{(1)}(x,t)$ in Eq. `eq:first-order_filled` (line 299 of the preprint),
which omits the factor `2` on the $t^3$ term (`t ^ 3` instead of `2 * t ^ 3`). -/
noncomputable def printedTrigFirstU (c x t : ℝ) : ℝ :=
  Real.sin x *
      (Real.exp (-t) * (2 * t - (c ^ 2 - 4)) - t ^ 2 - (c ^ 2 - 2) * t + (c ^ 2 - 3)) +
    Real.cos (2 * x) / 2 * (Real.exp (-t) + t - 1) -
    (3 * Real.exp (-2 * t) - Real.exp (-t) * (6 * t ^ 2 + 12 * t + 9) +
      (t ^ 3 - 6 * t ^ 2 + 9 * t)) / 6

/-- Exact algebraic discrepancy between the true first BLUES approximant `trigFirstU` and the
printed formula `printedTrigFirstU` in Eq. `eq:first-order_filled`:
`trigFirstU c x t - printedTrigFirstU c x t = -(t ^ 3 / 6)`. -/
theorem trigFirstU_sub_printedTrigFirstU (c x t : ℝ) :
    trigFirstU c x t - printedTrigFirstU c x t = -(t ^ 3 / 6) := by
  simp only [trigFirstU, printedTrigFirstU]
  ring

/-- Counterexample demonstrating that the printed Eq. `eq:first-order_filled` disagrees with the
first BLUES iterate at `(c = 1, x = 0, t = 1)`. -/
theorem printedTrigFirstU_ne_bluesIter :
    printedTrigFirstU 1 0 1 ≠
      bluesIter (telegrapherCoeffMatrix 1) (telegrapherResidualOp 1)
        (telegrapherInit trigInitPos 0) telegrapherSource 1 0 1 0 := by
  rw [trigFirstApprox_eq 1 0 1]
  simp only [Matrix.cons_val_zero]
  intro h
  have hdiff : trigFirstU 1 0 1 - printedTrigFirstU 1 0 1 = 0 := by linarith
  rw [trigFirstU_sub_printedTrigFirstU] at hdiff
  norm_num at hdiff

end

end Papers.arxiv_2205_08823

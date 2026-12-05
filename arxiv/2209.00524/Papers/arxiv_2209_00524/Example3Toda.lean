module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.IntegrabilityConditions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Example 3: Discrete Toda Quad System, Class $\mathcal{Q}$, Singular Operators, and Transpose

This module formalizes the third main example of Louis Brady and Pavlos Xenitidis, *"Systems of
difference equations, symmetries and integrability conditions"* (`arXiv:2209.00524v1`), under
standard Lean axioms.

## Main declarations

- `todaQuad`, `todaRegDomain`, `todaSampleSol`: discrete Toda quad system (eq. (21)),
  regularity domain, and non-degenerate affine-linear solution on $\mathbb{Z}^2$.
- `todaQuad_jacobian_00`, `todaQuad_jacobian_10`, `todaQuad_jacobian_01`, `todaQuad_jacobian_11`,
  `todaQuad_jacobian_ne_zero`, `todaQuad_jacobian_det_zero`: singular Jacobians (eq. (22)).
- `appearingVars_todaQuad`, `todaElim12`, `todaElim23`, `todaElim34`, `todaElim41`,
  `todaQuad_inClassQ`: class $\mathcal{Q}$ membership and edge-eliminable pairs (eq. (23)).
- `todaSym3a`, `todaSym3a_three_quad_elim`, `todaSym3a_isSymmetry`: three-quadrilateral
  elimination proof of the first-order polynomial symmetry `(G^{(1)}, G^{(2)})` (Figure 3).
- `todaOpA`, `todaOpB`, `todaOpAInv`, `todaOpBInv`, `todaOpAInv_mul_todaOpA`,
  `todaOpBInv_mul_todaOpB`, `toda_comp_BInv_A`, `toda_comp_AInv_B`: local singular inverses and
  3-term compositions.
- `transposeQuad_todaQuad`, `isSymmetry_transposeJet_todaQuad`, `todaSym3aM_isSymmetry`:
  lattice-direction transpose (Remark 3).

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`): Section 2.4.3 (eqs.
  `\eqref{eq:sys3}`–`\eqref{eq:matQex3}`, Figure 3), Section 3.2.2 (local inverses and
  compositions), and Section 3, Remark 3.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

open DifferenceRing

section TodaSystem

/-- Discrete Toda quad system (eq. (21)):
$Q^{(0)} = u_{0,0} - v_{1,1}$,
$Q^{(1)} = (u_{1,0} - u_{0,0})(v_{1,0} - u_{0,0}) - (u_{0,1} - u_{0,0})(v_{0,1} - u_{0,0})$. -/
def todaQuad (U : QuadJet 2) : Fin 2 → ℝ
  | 0 => U (0, 0) 0 - U (1, 1) 1
  | 1 => (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
      (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0)

@[simp, grind =]
theorem todaQuad_zero (U : QuadJet 2) :
    todaQuad U 0 = U (0, 0) 0 - U (1, 1) 1 := rfl

@[simp, grind =]
theorem todaQuad_one (U : QuadJet 2) :
    todaQuad U 1 = (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
      (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0) := rfl

/-- Auxiliary scalar function $f_{0,0} = u_{0,1} + v_{0,1} - u_{1,0} - v_{1,0}$ appearing in
$\mathrm{Q}_{(0,0)}$ (eq. (22)). -/
def todaF00 (U : QuadJet 2) : ℝ :=
  U (0, 1) 0 + U (0, 1) 1 - U (1, 0) 0 - U (1, 0) 1

@[simp, grind =]
theorem todaF00_apply (U : QuadJet 2) :
    todaF00 U = U (0, 1) 0 + U (0, 1) 1 - U (1, 0) 0 - U (1, 0) 1 := rfl

/-- Regularity domain of `todaQuad` on which the four edge differences
$u_{1,0} - u_{0,0}$, $v_{1,0} - u_{0,0}$, $u_{0,1} - u_{0,0}$, and $v_{0,1} - u_{0,0}$ are all
non-zero. -/
def todaRegDomain : Set (QuadJet 2) :=
  {U | U (1, 0) 0 ≠ U (0, 0) 0 ∧ U (1, 0) 1 ≠ U (0, 0) 0 ∧
    U (0, 1) 0 ≠ U (0, 0) 0 ∧ U (0, 1) 1 ≠ U (0, 0) 0}

@[simp, grind =]
theorem mem_todaRegDomain_iff (U : QuadJet 2) :
    U ∈ todaRegDomain ↔
      U (1, 0) 0 ≠ U (0, 0) 0 ∧ U (1, 0) 1 ≠ U (0, 0) 0 ∧
        U (0, 1) 0 ≠ U (0, 0) 0 ∧ U (0, 1) 1 ≠ U (0, 0) 0 := Iff.rfl

theorem todaRegDomain_isOpen : IsOpen todaRegDomain := by
  have hc : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun U : QuadJet 2 ↦ U p b) :=
    fun p b ↦ (continuous_apply b).comp (continuous_apply p)
  have h10_0 := isOpen_ne_fun (hc (1, 0) 0) (hc (0, 0) 0)
  have h10_1 := isOpen_ne_fun (hc (1, 0) 1) (hc (0, 0) 0)
  have h01_0 := isOpen_ne_fun (hc (0, 1) 0) (hc (0, 0) 0)
  have h01_1 := isOpen_ne_fun (hc (0, 1) 1) (hc (0, 0) 0)
  simpa only [todaRegDomain, Set.ofPred_and] using (h10_0.inter (h10_1.inter (h01_0.inter h01_1)))

/-- Explicit non-degenerate affine-linear solution $u(n, m) = n + 2m$,
$v(n, m) = n + 2m - 3$ of `todaQuad` on $\mathbb{Z}^2$. -/
def todaSampleSol (nm : ℤ × ℤ) : Fin 2 → ℝ
  | 0 => (nm.1 : ℝ) + 2 * (nm.2 : ℝ)
  | 1 => (nm.1 : ℝ) + 2 * (nm.2 : ℝ) - 3

@[simp, grind =]
theorem todaSampleSol_zero (n m : ℤ) :
    todaSampleSol (n, m) 0 = (n : ℝ) + 2 * (m : ℝ) := rfl

@[simp, grind =]
theorem todaSampleSol_one (n m : ℤ) :
    todaSampleSol (n, m) 1 = (n : ℝ) + 2 * (m : ℝ) - 3 := rfl

theorem todaSampleSol_mem_regDomain (n m : ℤ) :
    quadSlice todaSampleSol n m ∈ todaRegDomain := by
  simp only [mem_todaRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, todaSampleSol_zero, todaSampleSol_one, Int.cast_add, Int.cast_one,
    ne_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem todaRegDomain_nonempty : todaRegDomain.Nonempty :=
  ⟨quadSlice todaSampleSol 0 0, todaSampleSol_mem_regDomain 0 0⟩

theorem todaSampleSol_isQuadSolution : IsQuadSolution todaQuad todaSampleSol := by
  intro n m
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, todaQuad_zero, quadSlice_apply, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, add_zero, todaSampleSol_zero, todaSampleSol_one, Int.cast_add,
      Int.cast_one, Pi.zero_apply]
    ring
  · simp only [Fin.mk_one, todaQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, add_zero, todaSampleSol_zero, todaSampleSol_one, Int.cast_add, Int.cast_one,
      Pi.zero_apply]
    ring

private noncomputable def todaBasisJet (p : Fin 2 × Fin 2) (b : Fin 2) : QuadJet 2 :=
  Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) p (Pi.single b 1)

@[simp]
private lemma todaBasisJet_apply (p q : Fin 2 × Fin 2) (b c : Fin 2) :
    todaBasisJet p b q c = if q = p ∧ c = b then 1 else 0 := by
  simp only [todaBasisJet, Pi.single_apply]
  by_cases hqp : q = p
  · subst hqp
    simp [Pi.single_apply]
  · simp [hqp]

theorem todaQuad_differentiableAt (U : QuadJet 2) :
    DifferentiableAt ℝ todaQuad U := by
  have hc : ∀ (p : Fin 2 × Fin 2) (b : Fin 2),
      DifferentiableAt ℝ (fun X : QuadJet 2 ↦ X p b) U := fun p b ↦
    ((differentiableAt_pi.mp differentiableAt_id p) |> differentiableAt_pi.mp) b
  refine differentiableAt_pi.2 fun i ↦ ?_
  fin_cases i
  · exact (hc (0, 0) 0).sub (hc (1, 1) 1)
  · exact (((hc (1, 0) 0).sub (hc (0, 0) 0)).mul ((hc (1, 0) 1).sub (hc (0, 0) 0))).sub
      (((hc (0, 1) 0).sub (hc (0, 0) 0)).mul ((hc (0, 1) 1).sub (hc (0, 0) 0)))

theorem todaQuad_differentiableOn :
    DifferentiableOn ℝ todaQuad todaRegDomain :=
  fun U _ ↦ (todaQuad_differentiableAt U).differentiableWithinAt

private lemma hasDerivAt_todaQuad_00_1 (U : QuadJet 2) :
    HasDerivAt (fun t : ℝ ↦ todaQuad (U + t • todaBasisJet (0, 0) 0) 1) (todaF00 U) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦
      (U (1, 0) 0 - (U (0, 0) 0 + t)) * (U (1, 0) 1 - (U (0, 0) 0 + t)) -
      (U (0, 1) 0 - (U (0, 0) 0 + t)) * (U (0, 1) 1 - (U (0, 0) 0 + t)))
      (((-1) * (U (1, 0) 1 - U (0, 0) 0) + (U (1, 0) 0 - U (0, 0) 0) * (-1)) -
        ((-1) * (U (0, 1) 1 - U (0, 0) 0) + (U (0, 1) 0 - U (0, 0) 0) * (-1))) 0 := by
    have ha : HasDerivAt (fun t : ℝ ↦ U (1, 0) 0 - (U (0, 0) 0 + t)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (U (1, 0) 0)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 0) 0))
    have hb : HasDerivAt (fun t : ℝ ↦ U (1, 0) 1 - (U (0, 0) 0 + t)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (U (1, 0) 1)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 0) 0))
    have hc : HasDerivAt (fun t : ℝ ↦ U (0, 1) 0 - (U (0, 0) 0 + t)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (U (0, 1) 0)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 0) 0))
    have hd : HasDerivAt (fun t : ℝ ↦ U (0, 1) 1 - (U (0, 0) 0 + t)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (U (0, 1) 1)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 0) 0))
    simpa using (ha.mul hb).fun_sub (hc.mul hd)
  convert h1 using 1
  · ext t; simp [todaQuad_one]
  · simp only [todaF00_apply]; ring

/-- Jacobian matrix $\mathrm{Q}_{(0,0)}$ of `todaQuad` (eq. (22)):
$\mathrm{Q}_{(0,0)} = \begin{pmatrix} 1 & 0 \\ f_{0,0} & 0 \end{pmatrix}$. -/
theorem todaQuad_jacobian_00 (U : QuadJet 2) :
    quadJacobian todaQuad U 0 0 =
      Matrix.of fun a b ↦ if b = 0 then (if a = 0 then 1 else todaF00 U) else 0 := by
  have hdiff := todaQuad_differentiableAt U
  ext a b
  rw [quadJacobian_eq_deriv todaQuad U hdiff]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h1 : HasDerivAt (fun t : ℝ ↦ U (0, 0) 0 + t - U (1, 1) 1) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 0) 0)).sub_const (U (1, 1) 1)
    have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 0)
          (Pi.single 0 1)) 0) =
        fun t : ℝ ↦ U (0, 0) 0 + t - U (1, 1) 1 := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 0) 0) 0 = _; simp [todaQuad_zero]
    rw [hfun, h1.deriv]; simp
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 0)
          (Pi.single 1 1)) 0) = fun _ : ℝ ↦ todaQuad U 0 := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 0) 1) 0 = _; simp [todaQuad_zero]
    rw [hfun, deriv_const]; simp
  · simpa [todaBasisJet] using (hasDerivAt_todaQuad_00_1 U).deriv
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 0)
          (Pi.single 1 1)) 1) = fun _ : ℝ ↦ todaQuad U 1 := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 0) 1) 1 = _; simp [todaQuad_one]
    rw [hfun, deriv_const]; simp

/-- Jacobian matrix $\mathrm{Q}_{(1,0)}$ of `todaQuad` (eq. (22)):
$\mathrm{Q}_{(1,0)} = \begin{pmatrix} 0 & 0 \\ v_{1,0} - u_{0,0} & u_{1,0} - u_{0,0}
\end{pmatrix}$. -/
theorem todaQuad_jacobian_10 (U : QuadJet 2) :
    quadJacobian todaQuad U 1 0 = Matrix.of fun a b ↦ if a = 0 then 0 else
      if b = 0 then U (1, 0) 1 - U (0, 0) 0 else U (1, 0) 0 - U (0, 0) 0 := by
  have hdiff := todaQuad_differentiableAt U
  ext a b
  rw [quadJacobian_eq_deriv todaQuad U hdiff]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 0)
          (Pi.single 0 1)) 0) = fun _ : ℝ ↦ todaQuad U 0 := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 0) 0) 0 = _; simp [todaQuad_zero]
    rw [hfun, deriv_const]; simp
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 0)
          (Pi.single 1 1)) 0) = fun _ : ℝ ↦ todaQuad U 0 := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 0) 1) 0 = _; simp [todaQuad_zero]
    rw [hfun, deriv_const]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦
        (U (1, 0) 0 + t - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
        (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0))
        (U (1, 0) 1 - U (0, 0) 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ U (1, 0) 0 + t - U (0, 0) 0) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (U (1, 0) 0)).sub_const (U (0, 0) 0)
      simpa using (ha.mul_const (U (1, 0) 1 - U (0, 0) 0)).sub_const
        ((U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0))
    have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 0)
          (Pi.single 0 1)) 1) =
        fun t : ℝ ↦ (U (1, 0) 0 + t - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
          (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0) := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 0) 0) 1 = _; simp [todaQuad_one]
    rw [hfun, hd.deriv]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦
        (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 + t - U (0, 0) 0) -
        (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0))
        (U (1, 0) 0 - U (0, 0) 0) 0 := by
      have hb : HasDerivAt (fun t : ℝ ↦ U (1, 0) 1 + t - U (0, 0) 0) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (U (1, 0) 1)).sub_const (U (0, 0) 0)
      simpa using (hb.const_mul (U (1, 0) 0 - U (0, 0) 0)).sub_const
        ((U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0))
    have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 0)
          (Pi.single 1 1)) 1) =
        fun t : ℝ ↦ (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 + t - U (0, 0) 0) -
          (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0) := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 0) 1) 1 = _; simp [todaQuad_one]
    rw [hfun, hd.deriv]; simp

/-- Jacobian matrix $\mathrm{Q}_{(0,1)}$ of `todaQuad` (eq. (22)):
$\mathrm{Q}_{(0,1)} = \begin{pmatrix} 0 & 0 \\ u_{0,0} - v_{0,1} & u_{0,0} - u_{0,1}
\end{pmatrix}$. -/
theorem todaQuad_jacobian_01 (U : QuadJet 2) :
    quadJacobian todaQuad U 0 1 = Matrix.of fun a b ↦ if a = 0 then 0 else
      if b = 0 then U (0, 0) 0 - U (0, 1) 1 else U (0, 0) 0 - U (0, 1) 0 := by
  have hdiff := todaQuad_differentiableAt U
  ext a b
  rw [quadJacobian_eq_deriv todaQuad U hdiff]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 1)
          (Pi.single 0 1)) 0) = fun _ : ℝ ↦ todaQuad U 0 := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 1) 0) 0 = _; simp [todaQuad_zero]
    rw [hfun, deriv_const]; simp
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 1)
          (Pi.single 1 1)) 0) = fun _ : ℝ ↦ todaQuad U 0 := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 1) 1) 0 = _; simp [todaQuad_zero]
    rw [hfun, deriv_const]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦
        (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
        (U (0, 1) 0 + t - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0))
        (U (0, 0) 0 - U (0, 1) 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ U (0, 1) 0 + t - U (0, 0) 0) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 1) 0)).sub_const (U (0, 0) 0)
      have hsub := (hasDerivAt_const (0 : ℝ)
        ((U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0))).fun_sub
        (ha.mul_const (U (0, 1) 1 - U (0, 0) 0))
      convert hsub using 1; ring
    have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 1)
          (Pi.single 0 1)) 1) =
        fun t : ℝ ↦ (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
          (U (0, 1) 0 + t - U (0, 0) 0) * (U (0, 1) 1 - U (0, 0) 0) := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 1) 0) 1 = _; simp [todaQuad_one]
    rw [hfun, hd.deriv]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦
        (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
        (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 + t - U (0, 0) 0))
        (U (0, 0) 0 - U (0, 1) 0) 0 := by
      have hb : HasDerivAt (fun t : ℝ ↦ U (0, 1) 1 + t - U (0, 0) 0) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (U (0, 1) 1)).sub_const (U (0, 0) 0)
      have hsub := (hasDerivAt_const (0 : ℝ)
        ((U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0))).fun_sub
        (hb.const_mul (U (0, 1) 0 - U (0, 0) 0))
      convert hsub using 1; ring
    have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (0, 1)
          (Pi.single 1 1)) 1) =
        fun t : ℝ ↦ (U (1, 0) 0 - U (0, 0) 0) * (U (1, 0) 1 - U (0, 0) 0) -
          (U (0, 1) 0 - U (0, 0) 0) * (U (0, 1) 1 + t - U (0, 0) 0) := by
      ext t; change todaQuad (U + t • todaBasisJet (0, 1) 1) 1 = _; simp [todaQuad_one]
    rw [hfun, hd.deriv]; simp

/-- Jacobian matrix $\mathrm{Q}_{(1,1)}$ of `todaQuad` (eq. (22)):
$\mathrm{Q}_{(1,1)} = \begin{pmatrix} 0 & -1 \\ 0 & 0 \end{pmatrix}$. -/
theorem todaQuad_jacobian_11 (U : QuadJet 2) :
    quadJacobian todaQuad U 1 1 =
      Matrix.of fun a b ↦ if a = 0 then (if b = 0 then 0 else -1) else 0 := by
  have hdiff := todaQuad_differentiableAt U
  ext a b
  rw [quadJacobian_eq_deriv todaQuad U hdiff]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 1)
          (Pi.single 0 1)) 0) = fun _ : ℝ ↦ todaQuad U 0 := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 1) 0) 0 = _; simp [todaQuad_zero]
    rw [hfun, deriv_const]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦ U (0, 0) 0 - (U (1, 1) 1 + t)) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (U (0, 0) 0)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_add (U (1, 1) 1))
    have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 1)
          (Pi.single 1 1)) 0) = fun t : ℝ ↦ U (0, 0) 0 - (U (1, 1) 1 + t) := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 1) 1) 0 = _; simp [todaQuad_zero]
    rw [hfun, hd.deriv]; simp
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 1)
          (Pi.single 0 1)) 1) = fun _ : ℝ ↦ todaQuad U 1 := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 1) 0) 1 = _; simp [todaQuad_one]
    rw [hfun, deriv_const]; simp
  · have hfun : (fun t : ℝ ↦
        todaQuad (U + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) (1, 1)
          (Pi.single 1 1)) 1) = fun _ : ℝ ↦ todaQuad U 1 := by
      ext t; change todaQuad (U + t • todaBasisJet (1, 1) 1) 1 = _; simp [todaQuad_one]
    rw [hfun, deriv_const]; simp

/-- Every Jacobian matrix $\mathrm{Q}_{(p,q)}(U)$ of `todaQuad` is non-zero on `todaRegDomain`
(Section 2.4.3). -/
theorem todaQuad_jacobian_ne_zero {U : QuadJet 2} (hU : U ∈ todaRegDomain) (p q : Fin 2) :
    quadJacobian todaQuad U p q ≠ 0 := by
  rcases hU with ⟨hu10, _, hu01, _⟩
  fin_cases p <;> fin_cases q <;> dsimp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [todaQuad_jacobian_00] at h00
    simp at h00
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    rw [todaQuad_jacobian_01] at h11
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte] at h11
    exact hu01 (sub_eq_zero.mp h11).symm
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    rw [todaQuad_jacobian_10] at h11
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte] at h11
    exact hu10 (sub_eq_zero.mp h11)
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [todaQuad_jacobian_11] at h01
    simp at h01

/-- Every Jacobian matrix $\mathrm{Q}_{(p,q)}(U)$ of `todaQuad` is singular ($\det = 0$)
(Section 2.4.3). -/
theorem todaQuad_jacobian_det_zero (U : QuadJet 2) (p q : Fin 2) :
    (quadJacobian todaQuad U p q).det = 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [todaQuad_jacobian_00, todaQuad_jacobian_10, todaQuad_jacobian_01,
      todaQuad_jacobian_11, Matrix.det_fin_two]

end TodaSystem

section ClassQMembership

/-- The appearing variables of `todaQuad` are precisely the six variables
$\mathcal{U} = \{u_{0,0}, u_{1,0}, v_{1,0}, u_{0,1}, v_{0,1}, v_{1,1}\}$;
$u_{1,1}$ and $v_{0,0}$ do not appear (Section 2.4.3). -/
theorem appearingVars_todaQuad :
    appearingVars todaQuad =
      {((0, 0), 0), ((1, 0), 0), ((1, 0), 1), ((0, 1), 0), ((0, 1), 1), ((1, 1), 1)} := by
  ext ⟨⟨p, q⟩, b⟩
  simp only [mem_appearingVars, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases p <;> fin_cases q <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, and_self,
      and_true, and_false, or_self, or_true, or_false, iff_true, iff_false]
  · exact ⟨0, 1, fun h ↦ by have h0 := congrFun h 0; simp [todaQuad_zero] at h0⟩
  · rintro ⟨U, t, hne⟩
    exact False.elim (hne (by ext i; fin_cases i <;> simp [todaQuad_zero, todaQuad_one]))
  · refine ⟨fun r _ ↦ if r = (0, 1) then 1 else 0, 2, fun h ↦ ?_⟩
    have h1 := congrFun h 1
    simp [todaQuad_one] at h1
  · refine ⟨fun r _ ↦ if r = (0, 1) then 1 else 0, 2, fun h ↦ ?_⟩
    have h1 := congrFun h 1
    simp [todaQuad_one] at h1
  · refine ⟨fun r _ ↦ if r = (1, 0) then 1 else 0, 2, fun h ↦ ?_⟩
    have h1 := congrFun h 1
    simp [todaQuad_one] at h1
  · refine ⟨fun r _ ↦ if r = (1, 0) then 1 else 0, 2, fun h ↦ ?_⟩
    have h1 := congrFun h 1
    simp [todaQuad_one] at h1
  · rintro ⟨U, t, hne⟩
    exact False.elim (hne (by ext i; fin_cases i <;> simp [todaQuad_zero, todaQuad_one]))
  · exact ⟨0, 1, fun h ↦ by have h0 := congrFun h 0; simp [todaQuad_zero] at h0⟩

/-- Eliminable pair $(u_{0,0}, v_{1,0})$ on edge $E_{12}$ (`e = 0`) (eq. (23)). -/
def todaElim12 : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 0), 0), ((1, 0), 1)}

/-- Eliminable pair $(u_{1,0}, v_{1,1})$ on edge $E_{23}$ (`e = 1`) (eq. (23)). -/
def todaElim23 : Finset ((Fin 2 × Fin 2) × Fin 2) := {((1, 0), 0), ((1, 1), 1)}

/-- Eliminable pair $(u_{0,1}, v_{1,1})$ on edge $E_{34}$ (`e = 2`) (eq. (23)). -/
def todaElim34 : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 1), 0), ((1, 1), 1)}

/-- Eliminable pair $(u_{0,0}, v_{0,1})$ on edge $E_{41}$ (`e = 3`) (eq. (23)). -/
def todaElim41 : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 0), 0), ((0, 1), 1)}

private lemma todaQuad_eliminable_u00_v
    (pv pv' : Fin 2 × Fin 2) (e : QuadEdge)
    (hpv : (pv = (1, 0) ∧ pv' = (0, 1) ∧ e = 0) ∨ (pv = (0, 1) ∧ pv' = (1, 0) ∧ e = 3)) :
    IsEliminableOnEdge todaQuad todaRegDomain e {((0, 0), 0), (pv, 1)} := by
  have hpv00 : pv ≠ (0, 0) := by rcases hpv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpv11 : pv ≠ (1, 1) := by rcases hpv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpv'00 : pv' ≠ (0, 0) := by rcases hpv with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpv'11 : pv' ≠ (1, 1) := by rcases hpv with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpv_ne : pv ≠ pv' := by rcases hpv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  have he_on : IsOnEdge 2 e {((0, 0), 0), (pv, 1)} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      rcases hpv with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> simp
  have hq1_eq : ∀ U : QuadJet 2,
      todaQuad U 1 =
        (U pv 0 - U (0, 0) 0) * (U pv 1 - U (0, 0) 0) -
          (U pv' 0 - U (0, 0) 0) * (U pv' 1 - U (0, 0) 0) ∨
      todaQuad U 1 =
        (U pv' 0 - U (0, 0) 0) * (U pv' 1 - U (0, 0) 0) -
          (U pv 0 - U (0, 0) 0) * (U pv 1 - U (0, 0) 0) := by
    intro U
    rcases hpv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  let Ω : Set (QuadJet 2) :=
    {X | X pv 0 ≠ X (1, 1) 1 ∧ X pv' 0 ≠ X (1, 1) 1 ∧ X pv' 1 ≠ X (1, 1) 1}
  have hΩ_open : IsOpen Ω := by
    have hc : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun X : QuadJet 2 ↦ X p b) :=
      fun p b ↦ (continuous_apply b).comp (continuous_apply p)
    exact (isOpen_ne_fun (hc pv 0) (hc (1, 1) 1)).inter
      ((isOpen_ne_fun (hc pv' 0) (hc (1, 1) 1)).inter
        (isOpen_ne_fun (hc pv' 1) (hc (1, 1) 1)))
  let X0 : QuadJet 2 := quadSlice todaSampleSol 0 0
  have hX0_mem : X0 ∈ Ω := by
    have hr := todaSampleSol_mem_regDomain 0 0
    have hq0 := congrFun (todaSampleSol_isQuadSolution 0 0) 0
    simp only [todaQuad_zero, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, add_zero, Pi.zero_apply] at hq0
    have hu00_eq : X0 (0, 0) 0 = X0 (1, 1) 1 := by
      simp only [X0, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero]; linarith
    rcases hpv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · simp only [Ω, Set.mem_ofPred_eq, ← hu00_eq]
      exact ⟨hr.1, hr.2.2.1, hr.2.2.2⟩
    · simp only [Ω, Set.mem_ofPred_eq, ← hu00_eq]
      exact ⟨hr.2.2.1, hr.1, hr.2.1⟩
  let sol : QuadJet 2 → QuadJet 2 := fun X ↦
    Function.update
      (Function.update X (0, 0) (Function.update (X (0, 0)) 0 (X (1, 1) 1)))
      pv
      (Function.update (X pv) 1
        (X (1, 1) 1 + (X pv' 0 - X (1, 1) 1) * (X pv' 1 - X (1, 1) 1) /
          (X pv 0 - X (1, 1) 1)))
  refine ⟨he_on, ?_, ?_, Ω, hΩ_open, ⟨X0, hX0_mem⟩, sol, ?_, ?_, ?_⟩
  · refine Finset.card_pair fun h ↦ ?_
    have := congrArg Prod.snd h
    simp at this
  · intro U₁ hU₁ U₂ hU₂ hQ₁ hQ₂ hag
    have h11 : U₁ (1, 1) 1 = U₂ (1, 1) 1 := hag ((1, 1), 1) (by simp [hpv11.symm])
    have hpv0 : U₁ pv 0 = U₂ pv 0 := hag (pv, 0) (by simp [hpv00])
    have hpv'0 : U₁ pv' 0 = U₂ pv' 0 := hag (pv', 0) (by simp [hpv_ne.symm, hpv'00])
    have hpv'1 : U₁ pv' 1 = U₂ pv' 1 := hag (pv', 1) (by simp [hpv_ne.symm])
    have hu00_1 : U₁ (0, 0) 0 = U₁ (1, 1) 1 := sub_eq_zero.mp (congrFun hQ₁ 0)
    have hu00_2 : U₂ (0, 0) 0 = U₂ (1, 1) 1 := sub_eq_zero.mp (congrFun hQ₂ 0)
    have hu00 : U₁ (0, 0) 0 = U₂ (0, 0) 0 := hu00_1.trans (h11.trans hu00_2.symm)
    have hpv_ne0 : U₂ pv 0 - U₂ (0, 0) 0 ≠ 0 := by
      rcases hpv with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact sub_ne_zero.mpr hU₂.1
      · exact sub_ne_zero.mpr hU₂.2.2.1
    have hpv1 : U₁ pv 1 = U₂ pv 1 := by
      have e1 := congrFun hQ₁ 1; have e2 := congrFun hQ₂ 1
      simp only [Pi.zero_apply] at e1 e2
      have hprod : (U₂ pv 0 - U₂ (0, 0) 0) * (U₁ pv 1 - U₂ (0, 0) 0) =
          (U₂ pv 0 - U₂ (0, 0) 0) * (U₂ pv 1 - U₂ (0, 0) 0) := by
        rcases hq1_eq U₁ with h1 | h1 <;> rcases hq1_eq U₂ with h2 | h2
        · rw [h1, hpv0, hu00, hpv'0, hpv'1] at e1; rw [h2] at e2; linarith
        · rw [h1, hpv0, hu00, hpv'0, hpv'1] at e1; rw [h2] at e2; linarith
        · rw [h1, hpv0, hu00, hpv'0, hpv'1] at e1; rw [h2] at e2; linarith
        · rw [h1, hpv0, hu00, hpv'0, hpv'1] at e1; rw [h2] at e2; linarith
      exact sub_left_inj.mp (mul_left_cancel₀ hpv_ne0 hprod)
    ext ⟨p, q⟩ b
    by_cases h00 : ((p, q), b) = ((0, 0), 0)
    · cases h00; exact hu00
    · by_cases hpvb : ((p, q), b) = (pv, 1)
      · cases hpvb; exact hpv1
      · exact hag ((p, q), b) (by simp [h00, hpvb])
  · intro X Y hXY
    have h11 : X (1, 1) 1 = Y (1, 1) 1 := hXY ((1, 1), 1) (by simp [hpv11.symm])
    have hpv0 : X pv 0 = Y pv 0 := hXY (pv, 0) (by simp [hpv00])
    have hpv'0 : X pv' 0 = Y pv' 0 := hXY (pv', 0) (by simp [hpv_ne.symm, hpv'00])
    have hpv'1 : X pv' 1 = Y pv' 1 := hXY (pv', 1) (by simp [hpv_ne.symm])
    ext ⟨p, q⟩ b
    by_cases h00 : ((p, q), b) = ((0, 0), 0)
    · cases h00; simp [sol, hpv00.symm, h11]
    · by_cases hpvb : ((p, q), b) = (pv, 1)
      · cases hpvb; simp [sol, h11, hpv0, hpv'0, hpv'1]
      · have hne : ((p, q), b) ∉ ({((0, 0), 0), (pv, 1)} : Finset _) := by simp [h00, hpvb]
        have hxy := hXY ((p, q), b) hne
        by_cases hp : (p, q) = pv
        · rw [hp]
          have hb : b ≠ 1 := fun h ↦ hpvb (by simp [hp, h])
          simp only [sol, Function.update_self, Function.update_of_ne hb]
          simpa [hp] using hxy
        · by_cases h0 : (p, q) = (0, 0)
          · rw [h0]
            have hb : b ≠ 0 := fun h ↦ h00 (by simp [h0, h])
            simp only [sol, Function.update_of_ne hpv00.symm, Function.update_self,
              Function.update_of_ne hb]
            simpa [h0] using hxy
          · simp only [sol, Function.update_of_ne hp, Function.update_of_ne h0]
            exact hxy
  · intro X hX
    rcases hX with ⟨h1, h2, h3⟩
    have hd : X pv 0 - X (1, 1) 1 ≠ 0 := sub_ne_zero.mpr h1
    have hn1 : X pv' 0 - X (1, 1) 1 ≠ 0 := sub_ne_zero.mpr h2
    have hn2 : X pv' 1 - X (1, 1) 1 ≠ 0 := sub_ne_zero.mpr h3
    have hfrac : (X pv' 0 - X (1, 1) 1) * (X pv' 1 - X (1, 1) 1) / (X pv 0 - X (1, 1) 1) ≠ 0 :=
      div_ne_zero (mul_ne_zero hn1 hn2) hd
    have hsol00 : sol X (0, 0) 0 = X (1, 1) 1 := by simp [sol, hpv00.symm]
    have hsol11 : sol X (1, 1) 1 = X (1, 1) 1 := by simp [sol, hpv11.symm]
    have hsolpv0 : sol X pv 0 = X pv 0 := by simp [sol]
    have hsolpv1 : sol X pv 1 = X (1, 1) 1 +
        (X pv' 0 - X (1, 1) 1) * (X pv' 1 - X (1, 1) 1) / (X pv 0 - X (1, 1) 1) := by simp [sol]
    have hsolpv'0 : sol X pv' 0 = X pv' 0 := by simp [sol, hpv_ne.symm, hpv'00]
    have hsolpv'1 : sol X pv' 1 = X pv' 1 := by simp [sol, hpv_ne.symm, hpv'00]
    refine ⟨?_, ?_, ?_⟩
    · rcases hpv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · simp only [mem_todaRegDomain_iff, hsol00, hsolpv0, hsolpv1, hsolpv'0, hsolpv'1, ne_eq]
        refine ⟨h1, ?_, h2, h3⟩
        intro heq; exact hfrac (by linarith)
      · simp only [mem_todaRegDomain_iff, hsol00, hsolpv0, hsolpv1, hsolpv'0, hsolpv'1, ne_eq]
        refine ⟨h2, h3, h1, ?_⟩
        intro heq; exact hfrac (by linarith)
    · ext i
      fin_cases i
      · simp [todaQuad_zero, hsol00, hsol11]
      · rcases hq1_eq (sol X) with hq | hq <;>
        · simp only [Fin.mk_one, Pi.zero_apply, hq, hsol00, hsolpv0, hsolpv1, hsolpv'0, hsolpv'1]
          field_simp [hd]; ring
    · intro ⟨⟨p, q⟩, b⟩ hw
      have h00 : ((p, q), b) ≠ ((0, 0), 0) := fun h ↦ hw (by simp [h])
      have hpvb : ((p, q), b) ≠ (pv, 1) := fun h ↦ hw (by simp [h])
      by_cases hp : (p, q) = pv
      · rw [hp]
        have hb : b ≠ 1 := fun h ↦ hpvb (by simp [hp, h])
        simp [sol, hb]
      · by_cases h0 : (p, q) = (0, 0)
        · rw [h0]
          have hb : b ≠ 0 := fun h ↦ h00 (by simp [h0, h])
          simp [sol, hpv00.symm, hb]
        · simp [sol, hp, h0]
  · intro ⟨⟨p, q⟩, b⟩ hw_app hw
    rw [appearingVars_todaQuad] at hw_app
    rcases hpv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw hw_app
      rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact False.elim (hw (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))
      · refine ⟨X0, hX0_mem, 2, ?_, ⟨((1, 0), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · exact False.elim (hw (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))
      · refine ⟨X0, hX0_mem, 3, ?_, ⟨((1, 0), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 2, ?_, ⟨((1, 0), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 5, ?_, ⟨((0, 0), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw hw_app
      rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact False.elim (hw (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))
      · refine ⟨X0, hX0_mem, 2, ?_, ⟨((0, 1), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 1, ?_, ⟨((0, 1), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 3, ?_, ⟨((0, 1), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · exact False.elim (hw (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))
      · refine ⟨X0, hX0_mem, 5, ?_, ⟨((0, 0), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num

private lemma todaQuad_eliminable_u_v11
    (pu pu' : Fin 2 × Fin 2) (e : QuadEdge)
    (hpu : (pu = (1, 0) ∧ pu' = (0, 1) ∧ e = 1) ∨ (pu = (0, 1) ∧ pu' = (1, 0) ∧ e = 2)) :
    IsEliminableOnEdge todaQuad todaRegDomain e {(pu, 0), ((1, 1), 1)} := by
  have hpu00 : pu ≠ (0, 0) := by rcases hpu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpu11 : pu ≠ (1, 1) := by rcases hpu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpu'00 : pu' ≠ (0, 0) := by rcases hpu with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpu'11 : pu' ≠ (1, 1) := by rcases hpu with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpu_ne : pu ≠ pu' := by rcases hpu with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  have he_on : IsOnEdge 2 e {(pu, 0), ((1, 1), 1)} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;>
      rcases hpu with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> simp
  have hq1_eq : ∀ U : QuadJet 2,
      todaQuad U 1 =
        (U pu 0 - U (0, 0) 0) * (U pu 1 - U (0, 0) 0) -
          (U pu' 0 - U (0, 0) 0) * (U pu' 1 - U (0, 0) 0) ∨
      todaQuad U 1 =
        (U pu' 0 - U (0, 0) 0) * (U pu' 1 - U (0, 0) 0) -
          (U pu 0 - U (0, 0) 0) * (U pu 1 - U (0, 0) 0) := by
    intro U
    rcases hpu with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  let Ω : Set (QuadJet 2) :=
    {X | X pu 1 ≠ X (0, 0) 0 ∧ X pu' 0 ≠ X (0, 0) 0 ∧ X pu' 1 ≠ X (0, 0) 0}
  have hΩ_open : IsOpen Ω := by
    have hc : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun X : QuadJet 2 ↦ X p b) :=
      fun p b ↦ (continuous_apply b).comp (continuous_apply p)
    exact (isOpen_ne_fun (hc pu 1) (hc (0, 0) 0)).inter
      ((isOpen_ne_fun (hc pu' 0) (hc (0, 0) 0)).inter
        (isOpen_ne_fun (hc pu' 1) (hc (0, 0) 0)))
  let X0 : QuadJet 2 := quadSlice todaSampleSol 0 0
  have hX0_mem : X0 ∈ Ω := by
    have hr := todaSampleSol_mem_regDomain 0 0
    rcases hpu with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩
    · exact ⟨hr.2.2.2, hr.1, hr.2.1⟩
  let sol : QuadJet 2 → QuadJet 2 := fun X ↦
    Function.update
      (Function.update X (1, 1) (Function.update (X (1, 1)) 1 (X (0, 0) 0)))
      pu
      (Function.update (X pu) 0
        (X (0, 0) 0 + (X pu' 0 - X (0, 0) 0) * (X pu' 1 - X (0, 0) 0) /
          (X pu 1 - X (0, 0) 0)))
  refine ⟨he_on, ?_, ?_, Ω, hΩ_open, ⟨X0, hX0_mem⟩, sol, ?_, ?_, ?_⟩
  · refine Finset.card_pair fun h ↦ ?_
    have := congrArg Prod.snd h
    simp at this
  · intro U₁ hU₁ U₂ hU₂ hQ₁ hQ₂ hag
    have h00 : U₁ (0, 0) 0 = U₂ (0, 0) 0 := hag ((0, 0), 0) (by simp [hpu00.symm])
    have hpu1 : U₁ pu 1 = U₂ pu 1 := hag (pu, 1) (by simp [hpu11])
    have hpu'0 : U₁ pu' 0 = U₂ pu' 0 := hag (pu', 0) (by simp [hpu_ne.symm])
    have hpu'1 : U₁ pu' 1 = U₂ pu' 1 := hag (pu', 1) (by simp [hpu_ne.symm, hpu'11])
    have hv11_1 : U₁ (1, 1) 1 = U₁ (0, 0) 0 := by
      have h0 := congrFun hQ₁ 0; simp only [todaQuad_zero, Pi.zero_apply] at h0; linarith
    have hv11_2 : U₂ (1, 1) 1 = U₂ (0, 0) 0 := by
      have h0 := congrFun hQ₂ 0; simp only [todaQuad_zero, Pi.zero_apply] at h0; linarith
    have hv11 : U₁ (1, 1) 1 = U₂ (1, 1) 1 := hv11_1.trans (h00.trans hv11_2.symm)
    have hpu_ne0 : U₂ pu 1 - U₂ (0, 0) 0 ≠ 0 := by
      rcases hpu with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact sub_ne_zero.mpr hU₂.2.1
      · exact sub_ne_zero.mpr hU₂.2.2.2
    have hpu0 : U₁ pu 0 = U₂ pu 0 := by
      have e1 := congrFun hQ₁ 1; have e2 := congrFun hQ₂ 1
      simp only [Pi.zero_apply] at e1 e2
      have hprod : (U₁ pu 0 - U₂ (0, 0) 0) * (U₂ pu 1 - U₂ (0, 0) 0) =
          (U₂ pu 0 - U₂ (0, 0) 0) * (U₂ pu 1 - U₂ (0, 0) 0) := by
        rcases hq1_eq U₁ with h1 | h1 <;> rcases hq1_eq U₂ with h2 | h2
        · rw [h1, hpu1, h00, hpu'0, hpu'1] at e1; rw [h2] at e2; linarith
        · rw [h1, hpu1, h00, hpu'0, hpu'1] at e1; rw [h2] at e2; linarith
        · rw [h1, hpu1, h00, hpu'0, hpu'1] at e1; rw [h2] at e2; linarith
        · rw [h1, hpu1, h00, hpu'0, hpu'1] at e1; rw [h2] at e2; linarith
      exact sub_left_inj.mp (mul_right_cancel₀ hpu_ne0 hprod)
    ext ⟨p, q⟩ b
    by_cases hpub : ((p, q), b) = (pu, 0)
    · cases hpub; exact hpu0
    · by_cases h11 : ((p, q), b) = ((1, 1), 1)
      · cases h11; exact hv11
      · exact hag ((p, q), b) (by simp [hpub, h11])
  · intro X Y hXY
    have h00 : X (0, 0) 0 = Y (0, 0) 0 := hXY ((0, 0), 0) (by simp [hpu00.symm])
    have hpu1 : X pu 1 = Y pu 1 := hXY (pu, 1) (by simp [hpu11])
    have hpu'0 : X pu' 0 = Y pu' 0 := hXY (pu', 0) (by simp [hpu_ne.symm])
    have hpu'1 : X pu' 1 = Y pu' 1 := hXY (pu', 1) (by simp [hpu_ne.symm, hpu'11])
    ext ⟨p, q⟩ b
    by_cases hpub : ((p, q), b) = (pu, 0)
    · cases hpub; simp [sol, h00, hpu1, hpu'0, hpu'1]
    · by_cases h11 : ((p, q), b) = ((1, 1), 1)
      · cases h11; simp [sol, hpu11.symm, h00]
      · have hne : ((p, q), b) ∉ ({(pu, 0), ((1, 1), 1)} : Finset _) := by simp [hpub, h11]
        have hxy := hXY ((p, q), b) hne
        by_cases hp : (p, q) = pu
        · rw [hp]
          have hb : b ≠ 0 := fun h ↦ hpub (by simp [hp, h])
          simp only [sol, Function.update_self, Function.update_of_ne hb]
          simpa [hp] using hxy
        · by_cases h1 : (p, q) = (1, 1)
          · rw [h1]
            have hb : b ≠ 1 := fun h ↦ h11 (by simp [h1, h])
            simp only [sol, Function.update_of_ne hpu11.symm, Function.update_self,
              Function.update_of_ne hb]
            simpa [h1] using hxy
          · simp only [sol, Function.update_of_ne hp, Function.update_of_ne h1]
            exact hxy
  · intro X hX
    rcases hX with ⟨h1, h2, h3⟩
    have hd : X pu 1 - X (0, 0) 0 ≠ 0 := sub_ne_zero.mpr h1
    have hn1 : X pu' 0 - X (0, 0) 0 ≠ 0 := sub_ne_zero.mpr h2
    have hn2 : X pu' 1 - X (0, 0) 0 ≠ 0 := sub_ne_zero.mpr h3
    have hfrac : (X pu' 0 - X (0, 0) 0) * (X pu' 1 - X (0, 0) 0) / (X pu 1 - X (0, 0) 0) ≠ 0 :=
      div_ne_zero (mul_ne_zero hn1 hn2) hd
    have hsol00 : sol X (0, 0) 0 = X (0, 0) 0 := by simp [sol, hpu00.symm]
    have hsol11 : sol X (1, 1) 1 = X (0, 0) 0 := by simp [sol, hpu11.symm]
    have hsolpu0 : sol X pu 0 = X (0, 0) 0 +
        (X pu' 0 - X (0, 0) 0) * (X pu' 1 - X (0, 0) 0) / (X pu 1 - X (0, 0) 0) := by simp [sol]
    have hsolpu1 : sol X pu 1 = X pu 1 := by simp [sol]
    have hsolpu'0 : sol X pu' 0 = X pu' 0 := by simp [sol, hpu_ne.symm, hpu'11]
    have hsolpu'1 : sol X pu' 1 = X pu' 1 := by simp [sol, hpu_ne.symm, hpu'11]
    refine ⟨?_, ?_, ?_⟩
    · rcases hpu with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · simp only [mem_todaRegDomain_iff, hsol00, hsolpu0, hsolpu1, hsolpu'0, hsolpu'1, ne_eq]
        refine ⟨?_, h1, h2, h3⟩
        intro heq; exact hfrac (by linarith)
      · simp only [mem_todaRegDomain_iff, hsol00, hsolpu0, hsolpu1, hsolpu'0, hsolpu'1, ne_eq]
        refine ⟨h2, h3, ?_, h1⟩
        intro heq; exact hfrac (by linarith)
    · ext i
      fin_cases i
      · simp [todaQuad_zero, hsol00, hsol11]
      · rcases hq1_eq (sol X) with hq | hq <;>
        · simp only [Fin.mk_one, Pi.zero_apply, hq, hsol00, hsolpu0, hsolpu1, hsolpu'0, hsolpu'1]
          field_simp [hd]; ring
    · intro ⟨⟨p, q⟩, b⟩ hw
      have hpub : ((p, q), b) ≠ (pu, 0) := fun h ↦ hw (by simp [h])
      have h11 : ((p, q), b) ≠ ((1, 1), 1) := fun h ↦ hw (by simp [h])
      by_cases hp : (p, q) = pu
      · rw [hp]
        have hb : b ≠ 0 := fun h ↦ hpub (by simp [hp, h])
        simp [sol, hb]
      · by_cases h1 : (p, q) = (1, 1)
        · rw [h1]
          have hb : b ≠ 1 := fun h ↦ h11 (by simp [h1, h])
          simp [sol, hpu11.symm, hb]
        · simp [sol, hp, h1]
  · intro ⟨⟨p, q⟩, b⟩ hw_app hw
    rw [appearingVars_todaQuad] at hw_app
    rcases hpu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw hw_app
      rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · refine ⟨X0, hX0_mem, 5, ?_, ⟨((1, 1), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]
      · exact False.elim (hw (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))
      · refine ⟨X0, hX0_mem, 1, ?_, ⟨((1, 0), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 3, ?_, ⟨((1, 0), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 2, ?_, ⟨((1, 0), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · exact False.elim (hw (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw hw_app
      rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · refine ⟨X0, hX0_mem, 5, ?_, ⟨((1, 1), 1), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]
      · refine ⟨X0, hX0_mem, 3, ?_, ⟨((0, 1), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · refine ⟨X0, hX0_mem, 1, ?_, ⟨((0, 1), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · exact False.elim (hw (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))
      · refine ⟨X0, hX0_mem, 2, ?_, ⟨((0, 1), 0), by simp, ?_⟩⟩
        · simp [Ω, X0, quadSlice_apply, todaSampleSol]; norm_num
        · simp [sol, X0, quadSlice_apply, todaSampleSol]; norm_num
      · exact False.elim (hw (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))

/-- Pair $(u_{0,0}, v_{1,0})$ is eliminable on edge $E_{12}$ (`e = 0`) (eq. (23)). -/
theorem todaQuad_eliminable_u00_v10 :
    IsEliminableOnEdge todaQuad todaRegDomain 0 todaElim12 :=
  todaQuad_eliminable_u00_v (1, 0) (0, 1) 0 (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Pair $(u_{1,0}, v_{1,1})$ is eliminable on edge $E_{23}$ (`e = 1`) (eq. (23)). -/
theorem todaQuad_eliminable_u10_v11 :
    IsEliminableOnEdge todaQuad todaRegDomain 1 todaElim23 :=
  todaQuad_eliminable_u_v11 (1, 0) (0, 1) 1 (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Pair $(u_{0,1}, v_{1,1})$ is eliminable on edge $E_{34}$ (`e = 2`) (eq. (23)). -/
theorem todaQuad_eliminable_u01_v11 :
    IsEliminableOnEdge todaQuad todaRegDomain 2 todaElim34 :=
  todaQuad_eliminable_u_v11 (0, 1) (1, 0) 2 (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Pair $(u_{0,0}, v_{0,1})$ is eliminable on edge $E_{41}$ (`e = 3`) (eq. (23)). -/
theorem todaQuad_eliminable_u00_v01 :
    IsEliminableOnEdge todaQuad todaRegDomain 3 todaElim41 :=
  todaQuad_eliminable_u00_v (0, 1) (1, 0) 3 (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Every pair in eq. (23) belongs to `eliminableFamily todaQuad todaRegDomain`. -/
theorem todaEliminable_subset_eliminableFamily :
    ({todaElim12, todaElim23, todaElim34, todaElim41} :
      Set (Finset ((Fin 2 × Fin 2) × Fin 2))) ⊆
        eliminableFamily todaQuad todaRegDomain := by
  intro E hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
  rcases hE with rfl | rfl | rfl | rfl
  · exact ⟨0, todaQuad_eliminable_u00_v10⟩
  · exact ⟨1, todaQuad_eliminable_u10_v11⟩
  · exact ⟨2, todaQuad_eliminable_u01_v11⟩
  · exact ⟨3, todaQuad_eliminable_u00_v01⟩

/-- The discrete Toda quad system `todaQuad` belongs to class $\mathcal{Q}$ on `todaRegDomain`
(Section 2.4.3). -/
theorem todaQuad_inClassQ : InClassQ todaQuad todaRegDomain := by
  refine ⟨todaQuad_differentiableOn, ?_, ?_⟩
  · intro p q
    exact ⟨quadSlice todaSampleSol 0 0, todaSampleSol_mem_regDomain 0 0,
      todaQuad_jacobian_ne_zero (todaSampleSol_mem_regDomain 0 0) p q⟩
  · intro e
    fin_cases e
    · exact ⟨todaElim12, todaQuad_eliminable_u00_v10⟩
    · exact ⟨todaElim23, todaQuad_eliminable_u10_v11⟩
    · exact ⟨todaElim34, todaQuad_eliminable_u01_v11⟩
    · exact ⟨todaElim41, todaQuad_eliminable_u00_v01⟩

end ClassQMembership

section ThreeQuadElimination

/-- First-order polynomial symmetry generator of `todaQuad` in the $n$-direction
(Section 2.4.3 and eq. (48)):
$G^{(1)}_{0,0} = (u_{1,0} - u_{0,0})(v_{1,0} - u_{0,0})$,
$G^{(2)}_{0,0} = (u_{-1,0} - v_{0,0})(v_{-1,0} - v_{0,0})$. -/
def todaSym3a : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (0, 0), (1, 0)}
  toFun _ J
    | 0 => (J (1, 0) 0 - J (0, 0) 0) * (J (1, 0) 1 - J (0, 0) 0)
    | 1 => (J (-1, 0) 0 - J (0, 0) 1) * (J (-1, 0) 1 - J (0, 0) 1)
  local_eq _ J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (-1, 0) (by simp), h (0, 0) (by simp), h (1, 0) (by simp)]

@[simp, grind =]
theorem todaSym3a_stencil :
    todaSym3a.stencil = {(-1, 0), (0, 0), (1, 0)} := rfl

@[simp, grind =]
theorem todaSym3a_toFun_zero (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym3a.toFun nm J 0 =
      (J (1, 0) 0 - J (0, 0) 0) * (J (1, 0) 1 - J (0, 0) 0) := rfl

@[simp, grind =]
theorem todaSym3a_toFun_one (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym3a.toFun nm J 1 =
      (J (-1, 0) 0 - J (0, 0) 1) * (J (-1, 0) 1 - J (0, 0) 1) := rfl

@[simp, grind =]
theorem todaSym3a_eval_zero (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym3a.eval u (n, m) 0 =
      (u (n + 1, m) 0 - u (n, m) 0) * (u (n + 1, m) 1 - u (n, m) 0) := by
  simp [JetFn.eval_def, todaSym3a]

@[simp, grind =]
theorem todaSym3a_eval_one (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym3a.eval u (n, m) 1 =
      (u (n - 1, m) 0 - u (n, m) 1) * (u (n - 1, m) 1 - u (n, m) 1) := by
  simp [JetFn.eval_def, todaSym3a, sub_eq_add_neg]

theorem todaSym3a_isFirstOrderInN : IsFirstOrderInN todaSym3a := by
  intro p hp
  simp only [todaSym3a, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Three-quadrilateral elimination identity (Figure 3, Section 2.4.3): eliminating
$(u_{-1,0}, v_{0,0})$ via $\mathcal{S}^{-1}(\boldsymbol{Q}) = \boldsymbol{0}$,
$(u_{0,0}, v_{1,0})$ via $\boldsymbol{Q} = \boldsymbol{0}$, and
$(u_{1,0}, v_{2,0})$ via $\mathcal{S}(\boldsymbol{Q}) = \boldsymbol{0}$ reduces both
components of the determining equations for `todaSym3a` to algebraic identities. -/
theorem todaSym3a_three_quad_elim {u : ℤ × ℤ → Fin 2 → ℝ} {n m : ℤ}
    (hqm1 : todaQuad (quadSlice u (n - 1) m) = 0)
    (hq0 : todaQuad (quadSlice u n m) = 0)
    (hqp1 : todaQuad (quadSlice u (n + 1) m) = 0) :
    todaSym3a.eval u (n, m) 0 - (todaSym3a.shift 1 1).eval u (n, m) 1 = 0 ∧
      todaF00 (quadSlice u n m) * todaSym3a.eval u (n, m) 0 +
        (u (n + 1, m) 1 - u (n, m) 0) * (todaSym3a.shift 1 0).eval u (n, m) 0 +
        (u (n + 1, m) 0 - u (n, m) 0) * (todaSym3a.shift 1 0).eval u (n, m) 1 +
        (u (n, m) 0 - u (n, m + 1) 1) * (todaSym3a.shift 0 1).eval u (n, m) 0 +
        (u (n, m) 0 - u (n, m + 1) 0) * (todaSym3a.shift 0 1).eval u (n, m) 1 = 0 := by
  have qm1_0 := congrFun hqm1 0
  have qm1_1 := congrFun hqm1 1
  have q0_0 := congrFun hq0 0
  have q0_1 := congrFun hq0 1
  have qp1_0 := congrFun hqp1 0
  have qp1_1 := congrFun hqp1 1
  simp only [todaQuad_zero, todaQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, sub_add_cancel, Pi.zero_apply] at qm1_0 qm1_1
  simp only [todaQuad_zero, todaQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, Pi.zero_apply] at q0_0 q0_1 qp1_0 qp1_1
  have ha2 : n + 1 + 1 = n + 2 := by ring
  rw [ha2] at qp1_0 qp1_1
  -- Step 1: eliminate (u_{n-1,m}, v_{n,m}) via S⁻¹(Q) = 0
  have hu_m1 : u (n - 1, m) 0 = u (n, m + 1) 1 := by linarith
  have hG2_01 : (todaSym3a.shift 0 1).eval u (n, m) 1 =
      (u (n, m) 0 - u (n, m + 1) 1) * (u (n, m) 1 - u (n, m + 1) 1) := by
    rw [JetFn.eval_shift, add_zero, todaSym3a_eval_one, ← hu_m1]
    linarith
  -- Step 2: eliminate (u_{n,m}, v_{n+1,m}) via Q = 0
  have hv_11 : u (n + 1, m + 1) 1 = u (n, m) 0 := by linarith
  have hG1_00 : todaSym3a.eval u (n, m) 0 =
      (u (n, m + 1) 0 - u (n, m) 0) * (u (n, m + 1) 1 - u (n, m) 0) := by
    rw [todaSym3a_eval_zero]; linarith
  have hG2_10 : (todaSym3a.shift 1 0).eval u (n, m) 1 =
      (u (n, m) 0 - u (n + 1, m) 1) * (u (n, m) 1 - u (n + 1, m) 1) := by
    rw [JetFn.eval_shift, add_zero, todaSym3a_eval_one, add_sub_cancel_right]
  -- Step 3: eliminate (u_{n+1,m}, v_{n+2,m}) via S(Q) = 0
  have hv_21 : u (n + 2, m + 1) 1 = u (n + 1, m) 0 := by linarith
  have hG1_10 : (todaSym3a.shift 1 0).eval u (n, m) 0 =
      (u (n + 1, m + 1) 0 - u (n + 1, m) 0) * (u (n, m) 0 - u (n + 1, m) 0) := by
    rw [JetFn.eval_shift, add_zero, todaSym3a_eval_zero, ha2]
    rw [hv_11] at qp1_1
    linarith
  have hG1_01 : (todaSym3a.shift 0 1).eval u (n, m) 0 =
      (u (n + 1, m + 1) 0 - u (n, m + 1) 0) * (u (n, m) 0 - u (n, m + 1) 0) := by
    rw [JetFn.eval_shift, add_zero, todaSym3a_eval_zero, hv_11]
  have hG2_11 : (todaSym3a.shift 1 1).eval u (n, m) 1 =
      (u (n, m + 1) 0 - u (n, m) 0) * (u (n, m + 1) 1 - u (n, m) 0) := by
    rw [JetFn.eval_shift, todaSym3a_eval_one, add_sub_cancel_right, hv_11]
  refine ⟨?_, ?_⟩
  · rw [hG1_00, hG2_11, sub_self]
  · rw [hG1_00, hG1_10, hG2_10, hG1_01, hG2_01]
    simp only [todaF00_apply, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, add_zero]
    linear_combination
      (u (n + 1, m) 0 + u (n + 1, m) 1 - u (n, m) 1 - u (n + 1, m + 1) 0) * q0_1

/-- First-order symmetry generator `todaSym3a` satisfies the linearized determining equation on
every solution of `todaQuad` (Section 2.4.3). -/
theorem todaSym3a_isSymmetry : IsSymmetry todaQuad todaRegDomain todaSym3a := by
  rw [isSymmetry_iff_four_terms]
  intro u _ hu n m
  rcases todaSym3a_three_quad_elim (hu (n - 1) m) (hu n m) (hu (n + 1) m) with ⟨hd0, hd1⟩
  ext i
  rw [todaQuad_jacobian_00, todaQuad_jacobian_10, todaQuad_jacobian_01, todaQuad_jacobian_11]
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, one_ne_zero, one_mul, zero_mul,
      add_zero, zero_add]
    linarith
  · simp only [Fin.mk_one, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      add_zero, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, add_zero]
    linarith

end ThreeQuadElimination

section LocalSingularOperators

/-- Lattice Jacobian matrix field $\mathrm{Q}_{(0,0)}(u)$ for `todaQuad`. -/
noncomputable def todaQ00 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ quadJacobian todaQuad (quadSlice u nm.1 nm.2) 0 0 a b

/-- Lattice Jacobian matrix field $\mathrm{Q}_{(1,0)}(u)$ for `todaQuad`. -/
noncomputable def todaQ10 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ quadJacobian todaQuad (quadSlice u nm.1 nm.2) 1 0 a b

/-- Lattice Jacobian matrix field $\mathrm{Q}_{(0,1)}(u)$ for `todaQuad`. -/
noncomputable def todaQ01 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ quadJacobian todaQuad (quadSlice u nm.1 nm.2) 0 1 a b

/-- Lattice Jacobian matrix field $\mathrm{Q}_{(1,1)}(u)$ for `todaQuad`. -/
noncomputable def todaQ11 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ quadJacobian todaQuad (quadSlice u nm.1 nm.2) 1 1 a b

@[simp]
private lemma todaQ00_apply (u : ℤ × ℤ → Fin 2 → ℝ) (a b : Fin 2) (nm : ℤ × ℤ) :
    todaQ00 u a b nm =
      if b = 0 then (if a = 0 then 1 else todaF00 (quadSlice u nm.1 nm.2)) else 0 := by
  rw [todaQ00, Matrix.of_apply, todaQuad_jacobian_00, Matrix.of_apply]

@[simp]
private lemma todaQ10_apply (u : ℤ × ℤ → Fin 2 → ℝ) (a b : Fin 2) (nm : ℤ × ℤ) :
    todaQ10 u a b nm = if a = 0 then 0 else
      if b = 0 then u (nm.1 + 1, nm.2) 1 - u nm 0 else u (nm.1 + 1, nm.2) 0 - u nm 0 := by
  rw [todaQ10, Matrix.of_apply, todaQuad_jacobian_10, Matrix.of_apply]
  simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]

@[simp]
private lemma todaQ01_apply (u : ℤ × ℤ → Fin 2 → ℝ) (a b : Fin 2) (nm : ℤ × ℤ) :
    todaQ01 u a b nm = if a = 0 then 0 else
      if b = 0 then u nm 0 - u (nm.1, nm.2 + 1) 1 else u nm 0 - u (nm.1, nm.2 + 1) 0 := by
  rw [todaQ01, Matrix.of_apply, todaQuad_jacobian_01, Matrix.of_apply]
  simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]

@[simp]
private lemma todaQ11_apply (u : ℤ × ℤ → Fin 2 → ℝ) (a b : Fin 2) (nm : ℤ × ℤ) :
    todaQ11 u a b nm = if a = 0 then (if b = 0 then 0 else -1) else 0 := by
  rw [todaQ11, Matrix.of_apply, todaQuad_jacobian_11, Matrix.of_apply]

/-- Linear difference operator $\mathcal{A} = \mathrm{Q}_{(0,0)} + \mathrm{Q}_{(1,0)}\mathcal{S}$
for `todaQuad` (eq. (24b)). -/
noncomputable def todaOpA (u : ℤ × ℤ → Fin 2 → ℝ) :
    LaurentDiffOp (Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ)) (matShiftS 2) :=
  quadOpALaurent (todaQ00 u) (todaQ10 u)

/-- Linear difference operator $\mathcal{B} = \mathrm{Q}_{(0,1)} + \mathrm{Q}_{(1,1)}\mathcal{S}$
for `todaQuad` (eq. (24b)). -/
noncomputable def todaOpB (u : ℤ × ℤ → Fin 2 → ℝ) :
    LaurentDiffOp (Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ)) (matShiftS 2) :=
  quadOpBLaurent (todaQ01 u) (todaQ11 u)

/-- Leading $\mathcal{S}^{-1}$ matrix coefficient $\mathrm{H}_A$ in $\mathcal{A}^{-1}$
(Section 3.2.2). -/
noncomputable def todaAInvH (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then 0 else if b = 0 then
    todaF00 (quadSlice u (nm.1 - 1) nm.2) / (u (nm.1 - 1, nm.2) 0 - u (nm.1, nm.2) 0)
  else 1 / (u (nm.1, nm.2) 0 - u (nm.1 - 1, nm.2) 0)

/-- Constant matrix coefficient $\mathrm{Z}_A$ in $\mathcal{A}^{-1}$ (Section 3.2.2). -/
noncomputable def todaAInvZ (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then (if b = 0 then 1 else 0) else if b = 0 then
    (u (nm.1, nm.2) 1 - u (nm.1 - 1, nm.2) 0) / (u (nm.1 - 1, nm.2) 0 - u (nm.1, nm.2) 0) else 0

/-- Leading $\mathcal{S}^{-1}$ matrix coefficient $\mathrm{H}_B$ in $\mathcal{B}^{-1}$
(Section 3.2.2). -/
noncomputable def todaBInvH (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if b = 0 then if a = 0 then
    (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 0) / (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 1)
  else -1 else 0

/-- Constant matrix coefficient $\mathrm{Z}_B$ in $\mathcal{B}^{-1}$ (Section 3.2.2). -/
noncomputable def todaBInvZ (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then
    (if b = 0 then 0 else 1 / (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 1)) else 0

/-- Local 2-term inverse $\mathcal{A}^{-1} = \mathrm{H}_A\mathcal{S}^{-1} + \mathrm{Z}_A$
(Section 3.2.2). -/
noncomputable def todaOpAInv (u : ℤ × ℤ → Fin 2 → ℝ) :
    LaurentDiffOp (Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ)) (matShiftS 2) :=
  LaurentDiffOp.C (todaAInvH u) * LaurentDiffOp.shiftInv + LaurentDiffOp.C (todaAInvZ u)

/-- Local 2-term inverse $\mathcal{B}^{-1} = \mathrm{H}_B\mathcal{S}^{-1} + \mathrm{Z}_B$
(Section 3.2.2). -/
noncomputable def todaOpBInv (u : ℤ × ℤ → Fin 2 → ℝ) :
    LaurentDiffOp (Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ)) (matShiftS 2) :=
  LaurentDiffOp.C (todaBInvH u) * LaurentDiffOp.shiftInv + LaurentDiffOp.C (todaBInvZ u)

/-- Verification that $\mathcal{A}^{-1} \circ \mathcal{A} = \mathrm{I}$ on `todaRegDomain`
(eq. (28) and Section 3.2.2). -/
theorem todaOpAInv_mul_todaOpA {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) :
    todaOpAInv u * todaOpA u = 1 := by
  refine LaurentDiffOp.localTwoTermInv_mul (todaAInvH u) (todaAInvZ u) (todaQ00 u) (todaQ10 u)
    ?_ ?_ ?_
  · ext a b ⟨n, m⟩
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, Pi.zero_apply]
    fin_cases a <;> fin_cases b
    · simp [todaAInvH]
    · simp [todaAInvH]
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Pi.add_apply, Pi.mul_apply,
        matShiftS_symm_apply, todaAInvH, todaQ00_apply, todaF00_apply, quadSlice_apply,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, add_zero, Nat.mod_succ,
        Nat.cast_one, sub_add_cancel, Matrix.of_apply, ↓reduceIte, one_ne_zero, mul_one]
      have hneg : u (n - 1, m) 0 - u (n, m) 0 = -(u (n, m) 0 - u (n - 1, m) 0) := by ring
      rw [hneg, div_neg]; ring
    · simp [todaAInvH]
  · ext a b ⟨n, m⟩
    have hd : u (n, m) 0 - u (n - 1, m) 0 ≠ 0 := by
      have h := (hD (n - 1) m).1
      simp only [quadSlice_apply, Fin.val_zero, Nat.cast_zero, add_zero] at h
      have h'' : u (n, m) 0 ≠ u (n - 1, m) 0 := by simpa [sub_add_cancel] using h
      exact sub_ne_zero.mpr h''
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b
    · simp [todaAInvH, todaAInvZ]
    · simp [todaAInvH, todaAInvZ]
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Pi.add_apply, Pi.mul_apply,
        matShiftS_symm_apply, todaAInvH, todaAInvZ, todaQ10_apply, sub_add_cancel, Matrix.of_apply,
        ↓reduceIte, one_ne_zero, mul_zero, zero_add, todaQ00_apply, mul_one, ne_eq,
        not_false_eq_true, Matrix.one_apply_ne, Pi.zero_apply]
      have hneg : u (n - 1, m) 0 - u (n, m) 0 = -(u (n, m) 0 - u (n - 1, m) 0) := by ring
      rw [hneg, div_neg]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.mul_apply, matShiftS_symm_apply,
        todaAInvH, todaAInvZ, todaQ10_apply, sub_add_cancel, Matrix.of_apply, ↓reduceIte,
        one_ne_zero, mul_zero, zero_add, todaQ00_apply, Matrix.one_apply_eq,
        Pi.one_apply]
      rw [add_zero, mul_comm, mul_one_div_cancel hd]
  · ext a b ⟨n, m⟩
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, Pi.zero_apply]
    fin_cases a <;> fin_cases b <;>
      simp [todaAInvZ]

/-- Verification that $\mathcal{B}^{-1} \circ \mathcal{B} = \mathrm{I}$ on `todaRegDomain`
(eq. (28) and Section 3.2.2). -/
theorem todaOpBInv_mul_todaOpB {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) :
    todaOpBInv u * todaOpB u = 1 := by
  refine LaurentDiffOp.localTwoTermInv_mul (todaBInvH u) (todaBInvZ u) (todaQ01 u) (todaQ11 u)
    ?_ ?_ ?_
  · ext a b ⟨n, m⟩
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, Pi.zero_apply]
    fin_cases a <;> fin_cases b <;>
      simp [todaBInvH]
  · ext a b ⟨n, m⟩
    have hd : u (n, m) 0 - u (n, m + 1) 1 ≠ 0 := by
      have h := (hD n m).2.2.2
      simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        add_zero] at h
      exact sub_ne_zero.mpr h.symm
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.mul_apply, matShiftS_symm_apply,
        todaBInvH, todaBInvZ, todaQ11_apply, Matrix.of_apply, ↓reduceIte,
        one_ne_zero, mul_zero, add_zero, todaQ01_apply, zero_add, Matrix.one_apply_eq,
        Pi.one_apply]
      rw [mul_comm, mul_one_div_cancel hd]
    · simp [todaBInvH, todaBInvZ, matShiftS_symm_apply]
      ring
    · simp [todaBInvH, todaBInvZ]
    · simp [todaBInvH, todaBInvZ, matShiftS_symm_apply]
  · ext a b ⟨n, m⟩
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, Pi.zero_apply]
    fin_cases a <;> fin_cases b <;>
      simp [todaBInvZ]

/-- Matrix coefficient $\mathrm{A}_{-1}$ in $\mathcal{B}^{-1} \circ \mathcal{A} =
\mathrm{A}_{-1}\mathcal{S}^{-1} + \mathrm{A}_0 + \mathrm{A}_1\mathcal{S}$ (Section 3.2.2). -/
noncomputable def todaCompAM1 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if b = 0 then if a = 0 then
    (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 0) / (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 1)
  else -1 else 0

/-- Matrix coefficient $\mathrm{A}_0$ in $\mathcal{B}^{-1} \circ \mathcal{A} =
\mathrm{A}_{-1}\mathcal{S}^{-1} + \mathrm{A}_0 + \mathrm{A}_1\mathcal{S}$ (Section 3.2.2). -/
noncomputable def todaCompA0 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then if b = 0 then
    todaF00 (quadSlice u nm.1 nm.2) / (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 1) else 0 else 0

/-- Matrix coefficient $\mathrm{A}_1$ in $\mathcal{B}^{-1} \circ \mathcal{A} =
\mathrm{A}_{-1}\mathcal{S}^{-1} + \mathrm{A}_0 + \mathrm{A}_1\mathcal{S}$ (Section 3.2.2). -/
noncomputable def todaCompA1 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then if b = 0 then
    (u (nm.1 + 1, nm.2) 1 - u (nm.1, nm.2) 0) / (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 1)
  else (u (nm.1 + 1, nm.2) 0 - u (nm.1, nm.2) 0) /
    (u (nm.1, nm.2) 0 - u (nm.1, nm.2 + 1) 1) else 0

/-- Matrix coefficient $\mathrm{B}_{-1}$ in $\mathcal{A}^{-1} \circ \mathcal{B} =
\mathrm{B}_{-1}\mathcal{S}^{-1} + \mathrm{B}_0 + \mathrm{B}_1\mathcal{S}$ (Section 3.2.2). -/
noncomputable def todaCompBM1 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then 0 else if b = 0 then
    (u (nm.1 - 1, nm.2 + 1) 1 - u (nm.1 - 1, nm.2) 0) /
      (u (nm.1 - 1, nm.2) 0 - u (nm.1, nm.2) 0)
  else (u (nm.1 - 1, nm.2 + 1) 0 - u (nm.1 - 1, nm.2) 0) /
    (u (nm.1 - 1, nm.2) 0 - u (nm.1, nm.2) 0)

/-- Matrix coefficient $\mathrm{B}_0$ in $\mathcal{A}^{-1} \circ \mathcal{B} =
\mathrm{B}_{-1}\mathcal{S}^{-1} + \mathrm{B}_0 + \mathrm{B}_1\mathcal{S}$ (Section 3.2.2). -/
noncomputable def todaCompB0 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then 0 else if b = 0 then 0 else
    todaF00 (quadSlice u (nm.1 - 1) nm.2) / (u (nm.1, nm.2) 0 - u (nm.1 - 1, nm.2) 0)

/-- Matrix coefficient $\mathrm{B}_1$ in $\mathcal{A}^{-1} \circ \mathcal{B} =
\mathrm{B}_{-1}\mathcal{S}^{-1} + \mathrm{B}_0 + \mathrm{B}_1\mathcal{S}$ (Section 3.2.2). -/
noncomputable def todaCompB1 (u : ℤ × ℤ → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) (ℤ × ℤ → ℝ) :=
  Matrix.of fun a b nm ↦ if a = 0 then (if b = 0 then 0 else -1) else if b = 0 then 0 else
    (u (nm.1 - 1, nm.2) 0 - u (nm.1, nm.2) 1) / (u (nm.1 - 1, nm.2) 0 - u (nm.1, nm.2) 0)

/-- Local 3-term expansion $\mathcal{B}^{-1} \circ \mathcal{A} =
\mathrm{A}_{-1}\mathcal{S}^{-1} + \mathrm{A}_0 + \mathrm{A}_1\mathcal{S}$ via
`local_two_term_inv_comp_laurent` (Section 3.2.2). -/
theorem toda_comp_BInv_A (u : ℤ × ℤ → Fin 2 → ℝ) :
    let P := todaOpBInv u * todaOpA u
    (∀ i, i < -1 ∨ 1 < i → P.coeff i = 0) ∧
      P.coeff (-1) = todaCompAM1 u ∧
      P.coeff 0 = todaCompA0 u ∧
      P.coeff 1 = todaCompA1 u := by
  have hcomp := local_two_term_inv_comp_laurent (matShiftS 2)
    (todaBInvH u) (todaBInvZ u) (todaQ00 u) (todaQ10 u)
  rcases hcomp with ⟨hout, hcm1, hc0, hc1⟩
  dsimp only [todaOpBInv, todaOpA]
  rw [quadOpALaurent_def]
  refine ⟨hout, ?_, ?_, ?_⟩
  · rw [hcm1]
    ext a b ⟨n, m⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, todaBInvH, todaQ00, todaQuad_jacobian_00,
      todaCompAM1, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp
  · rw [hc0]
    ext a b ⟨n, m⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, matShiftS_symm_apply,
      todaBInvH, todaBInvZ, todaQ10, todaQ00, todaQuad_jacobian_10, todaQuad_jacobian_00,
      todaCompA0, Matrix.of_apply, Pi.add_apply, Pi.mul_apply]
    fin_cases a <;> fin_cases b <;> simp [div_eq_mul_inv, mul_comm]
  · rw [hc1]
    ext a b ⟨n, m⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, todaBInvZ, todaQ10, todaQuad_jacobian_10,
      quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
      todaCompA1, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp [div_eq_mul_inv, mul_comm]

/-- Local 3-term expansion $\mathcal{A}^{-1} \circ \mathcal{B} =
\mathrm{B}_{-1}\mathcal{S}^{-1} + \mathrm{B}_0 + \mathrm{B}_1\mathcal{S}$ via
`local_two_term_inv_comp_laurent` (Section 3.2.2). -/
theorem toda_comp_AInv_B (u : ℤ × ℤ → Fin 2 → ℝ) :
    let P := todaOpAInv u * todaOpB u
    (∀ i, i < -1 ∨ 1 < i → P.coeff i = 0) ∧
      P.coeff (-1) = todaCompBM1 u ∧
      P.coeff 0 = todaCompB0 u ∧
      P.coeff 1 = todaCompB1 u := by
  have hcomp := local_two_term_inv_comp_laurent (matShiftS 2)
    (todaAInvH u) (todaAInvZ u) (todaQ01 u) (todaQ11 u)
  rcases hcomp with ⟨hout, hcm1, hc0, hc1⟩
  dsimp only [todaOpAInv, todaOpB]
  rw [quadOpBLaurent_def]
  refine ⟨hout, ?_, ?_, ?_⟩
  · rw [hcm1]
    ext a b ⟨n, m⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, todaAInvH, todaQ01, todaQuad_jacobian_01,
      quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
      todaCompBM1, Matrix.of_apply]
    fin_cases a <;> fin_cases b
    · simp
    · simp
    · simp only [todaF00_apply, Fin.isValue, quadSlice_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, CharP.cast_eq_zero, add_zero, Nat.mod_succ, Nat.cast_one,
        sub_add_cancel, Prod.mk.eta, Fin.mk_one, Fin.zero_eta, one_div, Pi.add_apply,
        Pi.mul_apply, matShiftS_symm_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero,
        mul_zero, zero_add]
      have hden : u (n, m) 0 - u (n - 1, m) 0 = -(u (n - 1, m) 0 - u (n, m) 0) := by ring
      rw [hden, inv_neg]; ring
    · simp only [todaF00_apply, Fin.isValue, quadSlice_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, CharP.cast_eq_zero, add_zero, Nat.mod_succ, Nat.cast_one,
        sub_add_cancel, Prod.mk.eta, Fin.mk_one, one_div, Pi.add_apply, Pi.mul_apply,
        matShiftS_symm_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero, mul_zero, zero_add]
      have hden : u (n, m) 0 - u (n - 1, m) 0 = -(u (n - 1, m) 0 - u (n, m) 0) := by ring
      rw [hden, inv_neg]; ring
  · rw [hc0]
    ext a b ⟨n, m⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, matShiftS_symm_apply,
      todaAInvH, todaAInvZ, todaQ11, todaQ01, todaQuad_jacobian_11, todaQuad_jacobian_01,
      todaCompB0, Matrix.of_apply, Pi.add_apply, Pi.mul_apply]
    fin_cases a <;> fin_cases b
    · simp
    · simp
    · simp
    · simp only [todaF00_apply, Fin.isValue, quadSlice_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, CharP.cast_eq_zero, add_zero, Nat.mod_succ, Nat.cast_one,
        sub_add_cancel, Fin.mk_one, ↓reduceIte, one_ne_zero, mul_neg, mul_one, one_div,
        mul_zero, zero_mul]
      rw [← div_neg, neg_sub]
  · rw [hc1]
    ext a b ⟨n, m⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, todaAInvZ, todaQ11, todaQuad_jacobian_11,
      todaCompB1, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp
    ring

end LocalSingularOperators

section LatticeTranspose

/-- Under lattice-direction transposition $(u_{i,j}, v_{i,j}) \leftrightarrow (u_{j,i}, v_{j,i})$,
the first component $Q^{(0)} = u_{0,0} - v_{1,1}$ is unchanged and the second component
$Q^{(1)}$ negates, preserving the zero locus `todaQuad U = 0` (Remark 3, line 679). -/
theorem transposeQuad_todaQuad :
    transposeQuad todaQuad = fun U ↦ ![todaQuad U 0, -todaQuad U 1] := by
  ext U i
  fin_cases i
  · simp only [Fin.zero_eta, transposeQuad_apply, todaQuad_zero, Matrix.cons_val_zero]
  · simp only [Fin.mk_one, transposeQuad_apply, todaQuad_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring

theorem transposeQuad_todaQuad_eq_zero_iff (U : QuadJet 2) :
    transposeQuad todaQuad U = 0 ↔ todaQuad U = 0 := by
  rw [transposeQuad_todaQuad]
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa using congrFun h 0
    · have h1 := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_eq_zero] at h1
      exact h1
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    ext i
    fin_cases i <;> simp [h0, h1]

/-- Invariance of `todaRegDomain` under lattice-direction transposition (Remark 3). -/
theorem transpose_todaRegDomain :
    {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ todaRegDomain} = todaRegDomain := by
  ext U
  simp only [Set.mem_ofPred_eq, mem_todaRegDomain_iff]
  tauto

/-- Pointwise Remark 3 transpose theorem: if `F` satisfies the determining equation at `(m, n)`
on `transposeGrid u`, then `transposeJet F` satisfies it at `(n, m)` on `u`. -/
theorem isSymmetry_transposeJet_todaQuad_at (F : JetFn 2 (Fin 2 → ℝ)) (n m : ℤ)
    {u : ℤ × ℤ → Fin 2 → ℝ}
    (hF : (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian todaQuad (quadSlice (transposeGrid u) m n) p q).mulVec
        ((F.shift p.1 q.1).eval (transposeGrid u) (m, n))) = 0) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian todaQuad (quadSlice u n m) p q).mulVec
        (((transposeJet F).shift p.1 q.1).eval u (n, m))) = 0 := by
  have hsym : (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (transposeQuad todaQuad) (quadSlice u n m) p q).mulVec
        (((transposeJet F).shift p.1 q.1).eval u (n, m))) = 0 := by
    have hJ : ∀ p q : Fin 2,
        quadJacobian (transposeQuad todaQuad) (quadSlice u n m) p q =
          quadJacobian todaQuad (quadSlice (transposeGrid u) m n) q p := fun p q ↦ by
      rw [quadJacobian_transposeQuad]; rfl
    have hS : ∀ p q : Fin 2,
        ((transposeJet F).shift p.1 q.1).eval u (n, m) =
          (F.shift q.1 p.1).eval (transposeGrid u) (m, n) := fun p q ↦ by
      rw [JetFn.eval_shift, JetFn.eval_shift]
      have htr := eval_transposeJet F (transposeGrid u) (n + p.1) (m + q.1)
      simp only [transposeGrid_transposeGrid] at htr
      rw [htr, add_comm (m : ℤ) q.1, add_comm (n : ℤ) p.1]
    simp only [hJ, hS]; rw [Finset.sum_comm]; exact hF
  have hdiff_tr : DifferentiableAt ℝ (fun U : QuadJet 2 ↦ ![todaQuad U 0, -todaQuad U 1])
      (quadSlice u n m) := by
    refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact (differentiableAt_pi.mp (todaQuad_differentiableAt _) 0)
    · exact (differentiableAt_pi.mp (todaQuad_differentiableAt _) 1).neg
  have hJ : ∀ p q : Fin 2,
      quadJacobian todaQuad (quadSlice u n m) p q =
        Matrix.diagonal ![1, -1] * quadJacobian (transposeQuad todaQuad) (quadSlice u n m) p q := by
    intro p q; rw [transposeQuad_todaQuad]
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, ↓reduceIte, zero_ne_one, zero_mul, add_zero]
      rw [quadJacobian_eq_deriv todaQuad _ (todaQuad_differentiableAt _),
        quadJacobian_eq_deriv _ _ hdiff_tr]; simp
    · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, zero_mul, add_zero]
      rw [quadJacobian_eq_deriv todaQuad _ (todaQuad_differentiableAt _),
        quadJacobian_eq_deriv _ _ hdiff_tr]; simp
    · simp only [Fin.mk_one, Fin.zero_eta, ↓reduceIte, one_ne_zero, zero_mul, zero_add]
      rw [quadJacobian_eq_deriv todaQuad _ (todaQuad_differentiableAt _),
        quadJacobian_eq_deriv _ _ hdiff_tr]
      have hfn : (fun t : ℝ ↦
            ![todaQuad (quadSlice u n m + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ)
                (p, q) (Pi.single 0 1)) 0,
              -todaQuad (quadSlice u n m + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ)
                (p, q) (Pi.single 0 1)) 1] 1) =
          fun t : ℝ ↦
            -todaQuad (quadSlice u n m + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ)
                (p, q) (Pi.single 0 1)) 1 := rfl
      rw [hfn, deriv.fun_neg]; simp
    · simp only [Fin.mk_one, ↓reduceIte, one_ne_zero, zero_mul, zero_add]
      rw [quadJacobian_eq_deriv todaQuad _ (todaQuad_differentiableAt _),
        quadJacobian_eq_deriv _ _ hdiff_tr]
      have hfn : (fun t : ℝ ↦
            ![todaQuad (quadSlice u n m + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ)
                (p, q) (Pi.single 1 1)) 0,
              -todaQuad (quadSlice u n m + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ)
                (p, q) (Pi.single 1 1)) 1] 1) =
          fun t : ℝ ↦
            -todaQuad (quadSlice u n m + t • Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ)
                (p, q) (Pi.single 1 1)) 1 := rfl
      rw [hfn, deriv.fun_neg]; simp
  ext i
  have hsym_i := congrFun hsym i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.zero_apply] at hsym_i ⊢
  simp only [hJ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, Matrix.mulVec_diagonal]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, one_mul]; exact hsym_i
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul,
      one_mul] at hsym_i ⊢
    linear_combination -hsym_i

/-- Remark 3 for `todaQuad`: if `F` is a symmetry of `todaQuad` on `todaRegDomain`, then its
lattice transpose `transposeJet F` is also a symmetry of `todaQuad` on `todaRegDomain` in the
$m$-direction. -/
theorem isSymmetry_transposeJet_todaQuad (F : JetFn 2 (Fin 2 → ℝ))
    (hF : IsSymmetry todaQuad todaRegDomain F) :
    IsSymmetry todaQuad todaRegDomain (transposeJet F) := by
  intro u hD hu n m
  have hu_tr : IsQuadSolution todaQuad (transposeGrid u) := fun a b ↦ by
    have hq := (transposeQuad_todaQuad_eq_zero_iff (quadSlice u b a)).mpr (hu b a)
    ext i
    rw [quadSlice_transposeGrid, ← transposeQuad_apply todaQuad (quadSlice u b a) i, hq,
      Pi.zero_apply]
  have hD_tr : ∀ a b : ℤ, quadSlice (transposeGrid u) a b ∈ todaRegDomain := fun a b ↦ by
    have hmem : quadSlice u b a ∈ {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ todaRegDomain} := by
      rw [transpose_todaRegDomain]; exact hD b a
    exact hmem
  exact isSymmetry_transposeJet_todaQuad_at F n m (hF (transposeGrid u) hD_tr hu_tr m n)

/-- Induced $m$-direction polynomial symmetry `transposeJet todaSym3a` of `todaQuad`
(Remark 3): $G_m^{(1)} = (u_{0,1} - u_{0,0})(v_{0,1} - u_{0,0})$,
$G_m^{(2)} = (u_{0,-1} - v_{0,0})(v_{0,-1} - v_{0,0})$. -/
def todaSym3aM : JetFn 2 (Fin 2 → ℝ) := transposeJet todaSym3a

theorem todaSym3aM_isSymmetry :
    IsSymmetry todaQuad todaRegDomain todaSym3aM :=
  isSymmetry_transposeJet_todaQuad todaSym3a todaSym3a_isSymmetry

end LatticeTranspose

end Papers.arxiv_2209_00524

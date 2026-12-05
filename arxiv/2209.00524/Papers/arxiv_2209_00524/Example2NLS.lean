module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.QuadSystems
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Example 2: Discrete Nonlinear Schrödinger Quad System, Class $\mathcal{Q}$, and Symmetries

This module formalizes the second main example of Louis Brady and Pavlos Xenitidis, *"Systems of
difference equations, symmetries and integrability conditions"* (`arXiv:2209.00524v1`), under
standard Lean axioms (see `Example2NLSIVP` for the cross-axes initial value problem from Figure 2).

## Main declarations

- `nlsQuad`, `nlsRegDomain`, `nlsSampleSol`: discrete NLS quad system (eq. (18)), regularity
  domain, and non-degenerate plane-wave solution on $\mathbb{Z}^2$.
- `nlsQuad_differentiableAt`, `nlsQuad_jacobian_00`, `nlsQuad_jacobian_10`, `nlsQuad_jacobian_01`,
  `nlsQuad_jacobian_11`: Jacobian matrices (eq. (19)) and determinant splitting.
- `appearingVars_nlsQuad`, `nlsElim12a`, `nlsElim12b`, `nlsElim23`, `nlsElim34`, `nlsElim41a`,
  `nlsElim41b`, `nlsQuad_inClassQ`: class $\mathcal{Q}$ membership and 6-pair family (eq. (20)).
- `nls_log_conservationLaw`, `nls_sym2_isSymmetry`, `nls_masterSym_isExtendedSymmetry`,
  `transposeQuad_nlsQuad`, `nls_sym2M_isSymmetry`: conservation law, symmetry (eq. (45)),
  extended master symmetry (eq. (46)), and lattice-direction transpose (Remark 3).

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`): Section 2.4.2 (eqs.
  `\eqref{eq:sys2}`–`\eqref{eq:elim2}`), Section 3.2.1 (eqs. `\eqref{eq:sym2}`–`\eqref{eq:msysm2}`),
  and Section 3, Remark 3.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

section NLSSystem

/-- Discrete nonlinear Schrödinger quad system (eq. (18)):
$Q^{(0)} = u_{1,0} - u_{0,1} - \frac{\alpha - \beta}{1 + u_{0,0} v_{1,1}} u_{0,0}$,
$Q^{(1)} = v_{1,0} - v_{0,1} + \frac{\alpha - \beta}{1 + u_{0,0} v_{1,1}} v_{1,1}$. -/
noncomputable def nlsQuad (α β : ℝ) (U : QuadJet 2) : Fin 2 → ℝ
  | 0 => U (1, 0) 0 - U (0, 1) 0 - (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (0, 0) 0
  | 1 => U (1, 0) 1 - U (0, 1) 1 + (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (1, 1) 1

@[simp, grind =]
theorem nlsQuad_zero (α β : ℝ) (U : QuadJet 2) :
    nlsQuad α β U 0 =
      U (1, 0) 0 - U (0, 1) 0 - (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (0, 0) 0 := rfl

@[simp, grind =]
theorem nlsQuad_one (α β : ℝ) (U : QuadJet 2) :
    nlsQuad α β U 1 =
      U (1, 0) 1 - U (0, 1) 1 + (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (1, 1) 1 := rfl

/-- Regularity domain $D = \{U \in \mathrm{QuadJet}\; 2 \mid 1 + u_{0,0} v_{1,1} \neq 0\}$ on
which the denominator $1 + u_{0,0} v_{1,1}$ of eq. (18) does not vanish. -/
def nlsRegDomain : Set (QuadJet 2) :=
  {U | 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0}

@[simp, grind =]
theorem mem_nlsRegDomain_iff (U : QuadJet 2) :
    U ∈ nlsRegDomain ↔ 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := Iff.rfl

theorem nlsRegDomain_isOpen : IsOpen nlsRegDomain := by
  have hc1 : Continuous (fun U : QuadJet 2 ↦ U (0, 0) 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply ((0, 0) : Fin 2 × Fin 2))
  have hc2 : Continuous (fun U : QuadJet 2 ↦ U (1, 1) 1) :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply ((1, 1) : Fin 2 × Fin 2))
  exact isOpen_ne_fun (continuous_const.add (hc1.mul hc2)) continuous_const

/-- Explicit non-degenerate plane-wave solution $u(n, m) = 2^n$,
$v(n, m) = 2(\alpha - \beta - 1) 2^{-n}$ of `nlsQuad α β` on $\mathbb{Z}^2$
for $\alpha \neq \beta$. -/
noncomputable def nlsSampleSol (α β : ℝ) (nm : ℤ × ℤ) : Fin 2 → ℝ
  | 0 => (2 : ℝ) ^ nm.1
  | 1 => 2 * (α - β - 1) * (2 : ℝ) ^ (-nm.1)

private lemma nlsSampleSol_prod_eq (α β : ℝ) (n : ℤ) :
    (2 : ℝ) ^ n * (2 * (α - β - 1) * (2 : ℝ) ^ (-(n + 1))) = α - β - 1 := by
  have h1 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n + 1)) = (2 : ℝ) ^ (-1 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  linear_combination 2 * (α - β - 1) * h1

theorem nlsSampleSol_mem_regDomain {α β : ℝ} (hαβ : α ≠ β) (n m : ℤ) :
    quadSlice (nlsSampleSol α β) n m ∈ nlsRegDomain := by
  simp only [mem_nlsRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, nlsSampleSol, nlsSampleSol_prod_eq]
  intro h0; exact hαβ (by linarith)

theorem nlsSampleSol_isQuadSolution {α β : ℝ} (hαβ : α ≠ β) :
    IsQuadSolution (nlsQuad α β) (nlsSampleSol α β) := by
  intro n m
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hprod : 1 + (2 : ℝ) ^ n * (2 * (α - β - 1) * (2 : ℝ) ^ (-(n + 1))) = α - β := by
    linarith [nlsSampleSol_prod_eq α β n]
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  ext i; rcases i with ⟨_ | _ | i, hi⟩
  · dsimp [nlsQuad, nlsSampleSol]
    simp only [add_zero, hprod, div_self hsub, one_mul]
    have hp : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := zpow_add_one₀ h2 n
    linarith
  · dsimp [nlsQuad, nlsSampleSol]
    simp only [add_zero, hprod, div_self hsub, one_mul]
    have hp : (2 : ℝ) ^ (-(n + 1)) = (2 : ℝ) ^ (-n) * (1 / 2) := by
      have h1 : (2 : ℝ) ^ (-(n + 1)) = (2 : ℝ) ^ (-n) * (2 : ℝ) ^ (-1 : ℤ) := by
        rw [← zpow_add₀ h2]; congr 1; ring
      rw [h1]; norm_num
    rw [hp]; ring
  · omega

/-- Scalar factor $f_{0,0} = \frac{\beta - \alpha}{(1 + u_{0,0} v_{1,1})^2}$ in eq. (19). -/
noncomputable def nlsF00 (α β : ℝ) (U : QuadJet 2) : ℝ :=
  (β - α) / (1 + U (0, 0) 0 * U (1, 1) 1) ^ 2

private noncomputable def basisJet (p : Fin 2 × Fin 2) (b : Fin 2) : QuadJet 2 :=
  Pi.single (M := fun _ : Fin 2 × Fin 2 ↦ Fin 2 → ℝ) p (Pi.single b 1)

@[simp]
private lemma basisJet_apply (p q : Fin 2 × Fin 2) (b c : Fin 2) :
    basisJet p b q c = if q = p ∧ c = b then 1 else 0 := by
  simp only [basisJet, Pi.single_apply]
  by_cases hqp : q = p
  · subst hqp
    simp [Pi.single_apply]
  · simp [hqp]

theorem nlsQuad_differentiableAt (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    DifferentiableAt ℝ (nlsQuad α β) U := by
  have hc : ∀ (p : Fin 2 × Fin 2) (b : Fin 2),
      DifferentiableAt ℝ (fun X : QuadJet 2 ↦ X p b) U := fun p b ↦
    ((differentiableAt_pi.mp differentiableAt_id p) |> differentiableAt_pi.mp) b
  have hden : DifferentiableAt ℝ (fun X : QuadJet 2 ↦ 1 + X (0, 0) 0 * X (1, 1) 1) U :=
    (differentiableAt_const (1 : ℝ)).add ((hc (0, 0) 0).mul (hc (1, 1) 1))
  have hq : DifferentiableAt ℝ
      (fun X : QuadJet 2 ↦ (α - β) / (1 + X (0, 0) 0 * X (1, 1) 1)) U := by
    simpa only [div_eq_mul_inv] using (hden.fun_inv hU).const_mul (α - β)
  refine differentiableAt_pi.2 fun i ↦ ?_
  fin_cases i
  · exact ((hc (1, 0) 0).sub (hc (0, 1) 0)).sub (hq.mul (hc (0, 0) 0))
  · exact ((hc (1, 0) 1).sub (hc (0, 1) 1)).add (hq.mul (hc (1, 1) 1))

theorem nlsQuad_differentiableOn (α β : ℝ) :
    DifferentiableOn ℝ (nlsQuad α β) nlsRegDomain :=
  fun _ hU ↦ (nlsQuad_differentiableAt α β hU).differentiableWithinAt

private lemma hasDerivAt_nlsQuad_00_0 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 0) 0) 0)
      (nlsF00 α β U) 0 := by
  have hd0 : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := hU
  let u0 := U (0, 0) 0
  let v1 := U (1, 1) 1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + (u0 + t) * v1) v1 0 := by
    simpa [u0, v1] using
      (((hasDerivAt_id (0 : ℝ)).const_add u0).mul_const v1).const_add (1 : ℝ)
  have hnum : HasDerivAt (fun t : ℝ ↦ (α - β) * (u0 + t)) (α - β) 0 := by
    simpa [u0] using ((hasDerivAt_id (0 : ℝ)).const_add u0).const_mul (α - β)
  have hdiv : HasDerivAt (fun t : ℝ ↦ ((α - β) * (u0 + t)) / (1 + (u0 + t) * v1))
      (((α - β) * (1 + u0 * v1) - ((α - β) * u0) * v1) / (1 + u0 * v1) ^ 2) 0 := by
    simpa [u0, v1] using hnum.fun_div hden (by simpa [u0, v1] using hd0)
  have hval : ((α - β) * (1 + u0 * v1) - ((α - β) * u0) * v1) / (1 + u0 * v1) ^ 2 =
      -nlsF00 α β U := by
    simp only [nlsF00, u0, v1]; ring
  rw [hval] at hdiv
  have htot := (hasDerivAt_const (0 : ℝ) (U (1, 0) 0 - U (0, 1) 0)).fun_sub hdiv
  convert htot using 1
  · ext t; simp [nlsQuad_zero, u0, v1]; ring
  · ring

private lemma hasDerivAt_nlsQuad_00_1 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 0) 0) 1)
      (nlsF00 α β U * (U (1, 1) 1) ^ 2) 0 := by
  have hd0 : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := hU
  let u0 := U (0, 0) 0
  let v1 := U (1, 1) 1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + (u0 + t) * v1) v1 0 := by
    simpa [u0, v1] using
      (((hasDerivAt_id (0 : ℝ)).const_add u0).mul_const v1).const_add (1 : ℝ)
  have hdiv : HasDerivAt (fun t : ℝ ↦ ((α - β) * v1) / (1 + (u0 + t) * v1))
      ((0 * (1 + u0 * v1) - ((α - β) * v1) * v1) / (1 + u0 * v1) ^ 2) 0 := by
    simpa [u0, v1] using
      (hasDerivAt_const (0 : ℝ) ((α - β) * v1)).fun_div hden (by simpa [u0, v1] using hd0)
  have hval : (0 * (1 + u0 * v1) - ((α - β) * v1) * v1) / (1 + u0 * v1) ^ 2 =
      nlsF00 α β U * v1 ^ 2 := by
    simp only [nlsF00, u0, v1]; ring
  rw [hval] at hdiv
  have htot := (hasDerivAt_const (0 : ℝ) (U (1, 0) 1 - U (0, 1) 1)).fun_add hdiv
  convert htot using 1
  · ext t; simp [nlsQuad_one, u0, v1]; ring
  · ring

private lemma hasDerivAt_nlsQuad_11_0 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 1) 1) 0)
      (-nlsF00 α β U * (U (0, 0) 0) ^ 2) 0 := by
  have hd0 : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := hU
  let u0 := U (0, 0) 0
  let v1 := U (1, 1) 1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + u0 * (v1 + t)) u0 0 := by
    simpa [u0, v1] using
      (((hasDerivAt_id (0 : ℝ)).const_add v1).const_mul u0).const_add (1 : ℝ)
  have hdiv : HasDerivAt (fun t : ℝ ↦ ((α - β) * u0) / (1 + u0 * (v1 + t)))
      ((0 * (1 + u0 * v1) - ((α - β) * u0) * u0) / (1 + u0 * v1) ^ 2) 0 := by
    simpa [u0, v1] using
      (hasDerivAt_const (0 : ℝ) ((α - β) * u0)).fun_div hden (by simpa [u0, v1] using hd0)
  have hval : (0 * (1 + u0 * v1) - ((α - β) * u0) * u0) / (1 + u0 * v1) ^ 2 =
      nlsF00 α β U * u0 ^ 2 := by
    simp only [nlsF00, u0, v1]; ring
  rw [hval] at hdiv
  have htot := (hasDerivAt_const (0 : ℝ) (U (1, 0) 0 - U (0, 1) 0)).fun_sub hdiv
  convert htot using 1
  · ext t; simp [nlsQuad_zero, u0, v1]; ring
  · ring

private lemma hasDerivAt_nlsQuad_11_1 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 1) 1) 1)
      (-nlsF00 α β U) 0 := by
  have hd0 : 1 + U (0, 0) 0 * U (1, 1) 1 ≠ 0 := hU
  let u0 := U (0, 0) 0
  let v1 := U (1, 1) 1
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + u0 * (v1 + t)) u0 0 := by
    simpa [u0, v1] using
      (((hasDerivAt_id (0 : ℝ)).const_add v1).const_mul u0).const_add (1 : ℝ)
  have hnum : HasDerivAt (fun t : ℝ ↦ (α - β) * (v1 + t)) (α - β) 0 := by
    simpa [v1] using ((hasDerivAt_id (0 : ℝ)).const_add v1).const_mul (α - β)
  have hdiv : HasDerivAt (fun t : ℝ ↦ ((α - β) * (v1 + t)) / (1 + u0 * (v1 + t)))
      (((α - β) * (1 + u0 * v1) - ((α - β) * v1) * u0) / (1 + u0 * v1) ^ 2) 0 := by
    simpa [u0, v1] using hnum.fun_div hden (by simpa [u0, v1] using hd0)
  have hval : ((α - β) * (1 + u0 * v1) - ((α - β) * v1) * u0) / (1 + u0 * v1) ^ 2 =
      -nlsF00 α β U := by
    simp only [nlsF00, u0, v1]; ring
  rw [hval] at hdiv
  have htot := (hasDerivAt_const (0 : ℝ) (U (1, 0) 1 - U (0, 1) 1)).fun_add hdiv
  convert htot using 1
  · ext t; simp [nlsQuad_one, u0, v1]; ring
  · ring

/-- Jacobian matrix $\mathrm{Q}_{(0,0)}$ of `nlsQuad α β` (eq. (19)). -/
theorem nlsQuad_jacobian_00 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    quadJacobian (nlsQuad α β) U 0 0 = nlsF00 α β U • Matrix.of fun a b ↦
      if b = 0 then (if a = 0 then 1 else (U (1, 1) 1) ^ 2) else 0 := by
  have hdiff := nlsQuad_differentiableAt α β hU
  ext a b
  rw [quadJacobian_eq_deriv (nlsQuad α β) U hdiff]
  fin_cases a <;> fin_cases b
  · simpa [basisJet] using (hasDerivAt_nlsQuad_00_0 α β hU).deriv
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 0) 1) 0) =
        fun _ ↦ nlsQuad α β U 0 := by
      ext t; simp [nlsQuad_zero]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 0) 1) 0) 0 = _
    rw [hconst, deriv_const]; simp
  · simpa [basisJet] using (hasDerivAt_nlsQuad_00_1 α β hU).deriv
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 0) 1) 1) =
        fun _ ↦ nlsQuad α β U 1 := by
      ext t; simp [nlsQuad_one]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 0) 1) 1) 0 = _
    rw [hconst, deriv_const]; simp

/-- Jacobian matrix $\mathrm{Q}_{(1,0)} = \mathrm{I}$ of `nlsQuad α β` (eq. (19)). -/
theorem nlsQuad_jacobian_10 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    quadJacobian (nlsQuad α β) U 1 0 = 1 := by
  have hdiff := nlsQuad_differentiableAt α β hU
  ext a b
  rw [quadJacobian_eq_deriv (nlsQuad α β) U hdiff]
  fin_cases a <;> fin_cases b
  · have hd : HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 0) 0) 1 0 := by
      convert (hasDerivAt_id (0 : ℝ)).const_add (nlsQuad α β U 0) using 1
      ext t; simp [nlsQuad_zero]; ring
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 0) 0) 0 = _
    rw [hd.deriv]; simp
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 1) 0) =
        fun _ ↦ nlsQuad α β U 0 := by
      ext t; simp [nlsQuad_zero]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 1) 0) 0 = _
    rw [hconst, deriv_const]; simp
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 0) 1) =
        fun _ ↦ nlsQuad α β U 1 := by
      ext t; simp [nlsQuad_one]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 0) 1) 0 = _
    rw [hconst, deriv_const]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 1) 1) 1 0 := by
      convert (hasDerivAt_id (0 : ℝ)).const_add (nlsQuad α β U 1) using 1
      ext t; simp [nlsQuad_one]; ring
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 0) 1) 1) 0 = _
    rw [hd.deriv]; simp

/-- Jacobian matrix $\mathrm{Q}_{(0,1)} = -\mathrm{I}$ of `nlsQuad α β` (eq. (19)). -/
theorem nlsQuad_jacobian_01 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    quadJacobian (nlsQuad α β) U 0 1 = -1 := by
  have hdiff := nlsQuad_differentiableAt α β hU
  ext a b
  rw [quadJacobian_eq_deriv (nlsQuad α β) U hdiff]
  fin_cases a <;> fin_cases b
  · have hd : HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 0) 0) (-1) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (nlsQuad α β U 0)).sub (hasDerivAt_id (0 : ℝ)) using 1
      · ext t; simp [nlsQuad_zero]; ring
      · simp
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 0) 0) 0 = _
    rw [hd.deriv]; simp
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 1) 0) =
        fun _ ↦ nlsQuad α β U 0 := by
      ext t; simp [nlsQuad_zero]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 1) 0) 0 = _
    rw [hconst, deriv_const]; simp
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 0) 1) =
        fun _ ↦ nlsQuad α β U 1 := by
      ext t; simp [nlsQuad_one]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 0) 1) 0 = _
    rw [hconst, deriv_const]; simp
  · have hd : HasDerivAt (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 1) 1) (-1) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (nlsQuad α β U 1)).sub (hasDerivAt_id (0 : ℝ)) using 1
      · ext t; simp [nlsQuad_one]; ring
      · simp
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (0, 1) 1) 1) 0 = _
    rw [hd.deriv]; simp

/-- Jacobian matrix $\mathrm{Q}_{(1,1)}$ of `nlsQuad α β` (eq. (19)). -/
theorem nlsQuad_jacobian_11 (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    quadJacobian (nlsQuad α β) U 1 1 = nlsF00 α β U • Matrix.of fun a b ↦
      if b = 0 then 0 else (if a = 0 then -(U (0, 0) 0) ^ 2 else -1) := by
  have hdiff := nlsQuad_differentiableAt α β hU
  ext a b
  rw [quadJacobian_eq_deriv (nlsQuad α β) U hdiff]
  fin_cases a <;> fin_cases b
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 1) 0) 0) =
        fun _ ↦ nlsQuad α β U 0 := by
      ext t; simp [nlsQuad_zero, basisJet]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 1) 0) 0) 0 = _
    rw [hconst, deriv_const]; simp
  · simpa [basisJet] using (hasDerivAt_nlsQuad_11_0 α β hU).deriv
  · have hconst : (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 1) 0) 1) =
        fun _ ↦ nlsQuad α β U 1 := by
      ext t; simp [nlsQuad_one, basisJet]
    change deriv (fun t : ℝ ↦ nlsQuad α β (U + t • basisJet (1, 1) 0) 1) 0 = _
    rw [hconst, deriv_const]; simp
  · simpa [basisJet] using (hasDerivAt_nlsQuad_11_1 α β hU).deriv

theorem nlsQuad_jacobian_00_det (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    (quadJacobian (nlsQuad α β) U 0 0).det = 0 := by
  rw [nlsQuad_jacobian_00 α β hU, Matrix.det_fin_two]
  simp

theorem nlsQuad_jacobian_11_det (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    (quadJacobian (nlsQuad α β) U 1 1).det = 0 := by
  rw [nlsQuad_jacobian_11 α β hU, Matrix.det_fin_two]
  simp

theorem nlsQuad_jacobian_10_det (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    (quadJacobian (nlsQuad α β) U 1 0).det = 1 := by
  rw [nlsQuad_jacobian_10 α β hU, Matrix.det_one]

theorem nlsQuad_jacobian_01_det (α β : ℝ) {U : QuadJet 2} (hU : U ∈ nlsRegDomain) :
    (quadJacobian (nlsQuad α β) U 0 1).det = 1 := by
  rw [nlsQuad_jacobian_01 α β hU, Matrix.det_fin_two]
  simp

theorem nlsQuad_jacobian_ne_zero {α β : ℝ} (hαβ : α ≠ β) {U : QuadJet 2} (hU : U ∈ nlsRegDomain)
    (p q : Fin 2) : quadJacobian (nlsQuad α β) U p q ≠ 0 := by
  have hf : nlsF00 α β U ≠ 0 := div_ne_zero (sub_ne_zero.mpr hαβ.symm) (pow_ne_zero 2 hU)
  fin_cases p <;> fin_cases q <;> dsimp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [nlsQuad_jacobian_00 α β hU] at h00
    simp [hf] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [nlsQuad_jacobian_01 α β hU] at h00
    simp at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [nlsQuad_jacobian_10 α β hU] at h00
    simp at h00
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    rw [nlsQuad_jacobian_11 α β hU] at h11
    simp [hf] at h11

end NLSSystem

section ClassQMembership

/-- When $\alpha \neq \beta$, the appearing variables of `nlsQuad α β` are precisely the six
variables $\mathcal{U} = \{u_{0,0}, u_{1,0}, v_{1,0}, u_{0,1}, v_{0,1}, v_{1,1}\}$;
$u_{1,1}$ and $v_{0,0}$ do not appear. -/
theorem appearingVars_nlsQuad {α β : ℝ} (hαβ : α ≠ β) :
    appearingVars (nlsQuad α β) =
      {((0, 0), 0), ((1, 0), 0), ((1, 0), 1), ((0, 1), 0), ((0, 1), 1), ((1, 1), 1)} := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  ext ⟨⟨p, q⟩, b⟩
  simp only [mem_appearingVars]
  fin_cases p <;> fin_cases q <;> fin_cases b
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, fun h ↦
      hab (by have h0 := congrFun h 0; simp [nlsQuad_zero] at h0; linarith)⟩⟩
  · exact ⟨by rintro ⟨U, t, hne⟩; exact False.elim (hne (by ext i; fin_cases i <;>
      simp [nlsQuad_zero, nlsQuad_one])), by simp⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, fun h ↦
      by have h0 := congrFun h 0; simp [nlsQuad_zero] at h0⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, fun h ↦
      by have h1 := congrFun h 1; simp [nlsQuad_one] at h1⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, fun h ↦
      by have h0 := congrFun h 0; simp [nlsQuad_zero] at h0⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, fun h ↦
      by have h1 := congrFun h 1; simp [nlsQuad_one] at h1⟩⟩
  · exact ⟨by rintro ⟨U, t, hne⟩; exact False.elim (hne (by ext i; fin_cases i <;>
      simp [nlsQuad_zero, nlsQuad_one])), by simp⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, 1, fun h ↦
      hab (by have h1 := congrFun h 1; simp [nlsQuad_one] at h1; linarith)⟩⟩

/-- Eliminable pair $(u_{0,0}, v_{1,0})$ on edge $E_{12}$ (eq. (20)). -/
def nlsElim12a : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 0), 0), ((1, 0), 1)}

/-- Eliminable pair $(u_{1,0}, v_{1,0})$ on edges $E_{12}, E_{23}$ (eq. (20)). -/
def nlsElim12b : Finset ((Fin 2 × Fin 2) × Fin 2) := {((1, 0), 0), ((1, 0), 1)}

/-- Eliminable pair $(u_{1,0}, v_{1,1})$ on edge $E_{23}$ (eq. (20)). -/
def nlsElim23 : Finset ((Fin 2 × Fin 2) × Fin 2) := {((1, 0), 0), ((1, 1), 1)}

/-- Eliminable pair $(u_{0,1}, v_{1,1})$ on edge $E_{34}$ (eq. (20)). -/
def nlsElim34 : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 1), 0), ((1, 1), 1)}

/-- Eliminable pair $(u_{0,1}, v_{0,1})$ on edges $E_{34}, E_{41}$ (eq. (20)). -/
def nlsElim41a : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 1), 0), ((0, 1), 1)}

/-- Eliminable pair $(u_{0,0}, v_{0,1})$ on edge $E_{41}$ (eq. (20)). -/
def nlsElim41b : Finset ((Fin 2 × Fin 2) × Fin 2) := {((0, 0), 0), ((0, 1), 1)}

private lemma nlsQuad_eliminable_vertex {α β : ℝ} (hαβ : α ≠ β)
    (c c' : Fin 2 × Fin 2) (s : ℝ)
    (hcc' : (c = (1, 0) ∧ c' = (0, 1) ∧ s = 1) ∨ (c = (0, 1) ∧ c' = (1, 0) ∧ s = -1))
    (e : QuadEdge)
    (hc_edge : c = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      c = quadVertexCoord (quadEdgeEndpoints e).2) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain e {(c, 0), (c, 1)} := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hc00 : c ≠ (0, 0) := by rcases hcc' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hc11 : c ≠ (1, 1) := by rcases hcc' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hc'00 : c' ≠ (0, 0) := by rcases hcc' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hc'11 : c' ≠ (1, 1) := by rcases hcc' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hcc'_ne : c ≠ c' := by rcases hcc' with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  have h_eq : ∀ U : QuadJet 2,
      nlsQuad α β U 0 =
        s * (U c 0 - U c' 0) - (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (0, 0) 0 ∧
      nlsQuad α β U 1 =
        s * (U c 1 - U c' 1) + (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (1, 1) 1 := by
    intro U; rcases hcc' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by simp [nlsQuad_zero], by simp [nlsQuad_one]⟩
    · exact ⟨by simp [nlsQuad_zero], by simp [nlsQuad_one]⟩
  have hs0 : s ≠ 0 := by rcases hcc' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have hs2 : s * s = 1 := by rcases hcc' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  let sol : QuadJet 2 → QuadJet 2 := fun X ↦
    Function.update X c
      ![X c' 0 + s * ((α - β) / (1 + X (0, 0) 0 * X (1, 1) 1) * X (0, 0) 0),
        X c' 1 - s * ((α - β) / (1 + X (0, 0) 0 * X (1, 1) 1) * X (1, 1) 1)]
  have h0_mem : (0 : QuadJet 2) ∈ nlsRegDomain := by simp [nlsRegDomain]
  refine ⟨?_, ?_, ?_, nlsRegDomain, nlsRegDomain_isOpen, ⟨0, h0_mem⟩, sol, ?_, ?_, ?_⟩
  · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact hc_edge
  · refine Finset.card_pair fun h ↦ by have := congrArg Prod.snd h; simp at this
  · intro U₁ _ U₂ _ hQ₁ hQ₂ hag
    have h00 : U₁ (0, 0) 0 = U₂ (0, 0) 0 := hag ((0, 0), 0) (by simp [hc00.symm])
    have h11 : U₁ (1, 1) 1 = U₂ (1, 1) 1 := hag ((1, 1), 1) (by simp [hc11.symm])
    have hc'_0 : U₁ c' 0 = U₂ c' 0 := hag (c', 0) (by simp [hcc'_ne.symm])
    have hc'_1 : U₁ c' 1 = U₂ c' 1 := hag (c', 1) (by simp [hcc'_ne.symm])
    ext ⟨p, q⟩ b
    by_cases hpq : (p, q) = c
    · fin_cases b
      · have e1 := congrFun hQ₁ 0; have e2 := congrFun hQ₂ 0
        rw [(h_eq U₁).1, h00, h11, hc'_0] at e1; rw [(h_eq U₂).1] at e2
        simp only [Pi.zero_apply] at e1 e2
        have h1 := mul_left_cancel₀ hs0
          (show s * (U₁ (p, q) 0 - U₂ c' 0) = s * (U₂ (p, q) 0 - U₂ c' 0) by rw [hpq]; linarith)
        simp only [Fin.zero_eta]; linarith
      · have e1 := congrFun hQ₁ 1; have e2 := congrFun hQ₂ 1
        rw [(h_eq U₁).2, h00, h11, hc'_1] at e1; rw [(h_eq U₂).2] at e2
        simp only [Pi.zero_apply] at e1 e2
        have h1 := mul_left_cancel₀ hs0
          (show s * (U₁ (p, q) 1 - U₂ c' 1) = s * (U₂ (p, q) 1 - U₂ c' 1) by rw [hpq]; linarith)
        simp only [Fin.mk_one]; linarith
    · exact hag ((p, q), b) (by simp [hpq])
  · intro X Y hXY
    have h00 : X (0, 0) 0 = Y (0, 0) 0 := hXY ((0, 0), 0) (by simp [hc00.symm])
    have h11 : X (1, 1) 1 = Y (1, 1) 1 := hXY ((1, 1), 1) (by simp [hc11.symm])
    have hc'_0 : X c' 0 = Y c' 0 := hXY (c', 0) (by simp [hcc'_ne.symm])
    have hc'_1 : X c' 1 = Y c' 1 := hXY (c', 1) (by simp [hcc'_ne.symm])
    ext ⟨p, q⟩ b
    by_cases hpq : (p, q) = c
    · fin_cases b <;> simp [sol, hpq, h00, h11, hc'_0, hc'_1]
    · simp [sol, hpq, hXY ((p, q), b) (by simp [hpq])]
  · intro X hX
    refine ⟨?_, ?_, ?_⟩
    · simp only [mem_nlsRegDomain_iff, sol, Function.update_of_ne hc00.symm,
        Function.update_of_ne hc11.symm]
      exact hX
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.zero_apply, (h_eq _).1, sol, Function.update_self,
          Function.update_of_ne hcc'_ne.symm, Function.update_of_ne hc00.symm,
          Function.update_of_ne hc11.symm, Matrix.cons_val_zero, add_sub_cancel_left]
        calc
          _ = (s * s) * ((α - β) / (1 + X (0, 0) 0 * X (1, 1) 1) * X (0, 0) 0) -
                (α - β) / (1 + X (0, 0) 0 * X (1, 1) 1) * X (0, 0) 0 := by ring
          _ = 0 := by rw [hs2]; ring
      · simp only [Fin.mk_one, Pi.zero_apply, (h_eq _).2, sol, Function.update_self,
          Function.update_of_ne hcc'_ne.symm, Function.update_of_ne hc00.symm,
          Function.update_of_ne hc11.symm, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_sub_cancel_left]
        calc
          _ = -(s * s) * ((α - β) / (1 + X (0, 0) 0 * X (1, 1) 1) * X (1, 1) 1) +
                (α - β) / (1 + X (0, 0) 0 * X (1, 1) 1) * X (1, 1) 1 := by ring
          _ = 0 := by rw [hs2]; ring
    · intro ⟨⟨p, q⟩, b⟩ hw
      have hpq : (p, q) ≠ c := by
        intro h; fin_cases b <;> simp [h] at hw
      simp [sol, hpq]
  · intro ⟨⟨p, q⟩, b⟩ hw_app hw
    rw [appearingVars_nlsQuad hαβ] at hw_app
    have hpq : (p, q) ≠ c := by
      intro h; fin_cases b <;> simp [h] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw_app
    rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
      ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · refine ⟨0, h0_mem, 1, by simp [nlsRegDomain], ⟨(c, 0), by simp, ?_⟩⟩
      simp only [sol, Function.update_self, Function.update_of_ne hc'00,
        Function.update_of_ne (by decide : ((1, 1) : Fin 2 × Fin 2) ≠ (0, 0)),
        Matrix.cons_val_zero, Pi.zero_apply, mul_one, mul_zero]
      intro h
      exact mul_ne_zero hs0 (div_ne_zero hab (by norm_num : (1 : ℝ) + 1 * 1 ≠ 0)) (by linarith)
    · by_cases h1 : ((1, 0) : Fin 2 × Fin 2) = c
      · exact False.elim (hpq h1)
      · have hc'10 : c' = (1, 0) := by rcases hcc' with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp_all
        exact ⟨0, h0_mem, 1, by simp [nlsRegDomain], ⟨(c, 0), by simp, by simp [sol, hc'10]⟩⟩
    · by_cases h1 : ((1, 0) : Fin 2 × Fin 2) = c
      · exact False.elim (hpq h1)
      · have hc'10 : c' = (1, 0) := by rcases hcc' with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp_all
        exact ⟨0, h0_mem, 1, by simp [nlsRegDomain], ⟨(c, 1), by simp, by simp [sol, hc'10]⟩⟩
    · by_cases h1 : ((0, 1) : Fin 2 × Fin 2) = c
      · exact False.elim (hpq h1)
      · have hc'01 : c' = (0, 1) := by rcases hcc' with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
        exact ⟨0, h0_mem, 1, by simp [nlsRegDomain], ⟨(c, 0), by simp, by simp [sol, hc'01]⟩⟩
    · by_cases h1 : ((0, 1) : Fin 2 × Fin 2) = c
      · exact False.elim (hpq h1)
      · have hc'01 : c' = (0, 1) := by rcases hcc' with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
        exact ⟨0, h0_mem, 1, by simp [nlsRegDomain], ⟨(c, 1), by simp, by simp [sol, hc'01]⟩⟩
    · refine ⟨0, h0_mem, 1, by simp [nlsRegDomain], ⟨(c, 1), by simp, ?_⟩⟩
      simp only [sol, Function.update_self, Function.update_of_ne hc'11,
        Function.update_of_ne (by decide : ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1)),
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, mul_one, mul_zero]
      intro h
      exact mul_ne_zero hs0 (div_ne_zero hab (by norm_num : (1 : ℝ) + 1 * 1 ≠ 0)) (by linarith)

private lemma nlsQuad_eliminable_u00_v {α β : ℝ} (hαβ : α ≠ β)
    (pv pv' : Fin 2 × Fin 2) (s : ℝ)
    (hpv : (pv = (1, 0) ∧ pv' = (0, 1) ∧ s = -1) ∨ (pv = (0, 1) ∧ pv' = (1, 0) ∧ s = 1))
    (e : QuadEdge)
    (he00 : ((0, 0) : Fin 2 × Fin 2) = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      ((0, 0) : Fin 2 × Fin 2) = quadVertexCoord (quadEdgeEndpoints e).2)
    (hepv : pv = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      pv = quadVertexCoord (quadEdgeEndpoints e).2) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain e {((0, 0), 0), (pv, 1)} := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hpv00 : pv ≠ (0, 0) := by rcases hpv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpv11 : pv ≠ (1, 1) := by rcases hpv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpv'00 : pv' ≠ (0, 0) := by rcases hpv with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpv'11 : pv' ≠ (1, 1) := by rcases hpv with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpv_ne : pv ≠ pv' := by rcases hpv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  have hs0 : s ≠ 0 := by rcases hpv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have hs2 : s * s = 1 := by rcases hpv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have h1_eq : ∀ U : QuadJet 2,
      nlsQuad α β U 1 =
        (-s) * (U pv 1 - U pv' 1) + (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (1, 1) 1 := by
    intro U
    rcases hpv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [nlsQuad_one]
    · simp [nlsQuad_one]
  let Δ : QuadJet 2 → ℝ := fun X ↦ (α - β) - (X (1, 0) 0 - X (0, 1) 0) * X (1, 1) 1
  let Ω : Set (QuadJet 2) := {X | Δ X ≠ 0}
  let sol : QuadJet 2 → QuadJet 2 := fun X ↦
    Function.update
      (Function.update X (0, 0) ![(X (1, 0) 0 - X (0, 1) 0) / Δ X, X (0, 0) 1])
      pv ![X pv 0, X pv' 1 + s * (Δ X * X (1, 1) 1)]
  have h0_mem : (0 : QuadJet 2) ∈ Ω := by simp [Ω, Δ, hab]
  refine ⟨?_, ?_, ?_, Ω, ?_, ⟨0, h0_mem⟩, sol, ?_, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact he00
    · exact hepv
  · refine Finset.card_pair fun h ↦ ?_
    have := congrArg Prod.snd h
    simp at this
  · intro U₁ hU₁ U₂ hU₂ hQ₁ hQ₂ hag
    have h10_0 : U₁ (1, 0) 0 = U₂ (1, 0) 0 := hag ((1, 0), 0) (by simp)
    have h01_0 : U₁ (0, 1) 0 = U₂ (0, 1) 0 := hag ((0, 1), 0) (by simp)
    have h11_1 : U₁ (1, 1) 1 = U₂ (1, 1) 1 := hag ((1, 1), 1) (by simp [hpv11.symm])
    have hpv'_1 : U₁ pv' 1 = U₂ pv' 1 := hag (pv', 1) (by simp [hpv_ne.symm])
    have hq1_0 := congrFun hQ₁ 0
    have hq2_0 := congrFun hQ₂ 0
    simp only [nlsQuad_zero, Pi.zero_apply] at hq1_0 hq2_0
    have hd1 : 1 + U₁ (0, 0) 0 * U₁ (1, 1) 1 ≠ 0 := hU₁
    have hd2 : 1 + U₂ (0, 0) 0 * U₂ (1, 1) 1 ≠ 0 := hU₂
    have hlin1 : (U₁ (1, 0) 0 - U₁ (0, 1) 0) * (1 + U₁ (0, 0) 0 * U₁ (1, 1) 1) =
        (α - β) * U₁ (0, 0) 0 := by
      have hmul := congrArg (· * (1 + U₁ (0, 0) 0 * U₁ (1, 1) 1)) hq1_0
      rw [sub_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd1, zero_mul] at hmul
      linarith
    have hlin2 : (U₂ (1, 0) 0 - U₂ (0, 1) 0) * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1) =
        (α - β) * U₂ (0, 0) 0 := by
      have hmul := congrArg (· * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1)) hq2_0
      rw [sub_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd2, zero_mul] at hmul
      linarith
    have hΔ2 : Δ U₂ ≠ 0 := by
      intro h0
      have hmul : Δ U₂ * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1) = 0 := by rw [h0, zero_mul]
      have hid : Δ U₂ * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1) = α - β := by
        dsimp [Δ]; linear_combination -U₂ (1, 1) 1 * hlin2
      exact hab (hid.symm.trans hmul)
    have hu00 : U₁ (0, 0) 0 = U₂ (0, 0) 0 := by
      rw [h10_0, h01_0, h11_1] at hlin1
      have hdiff : Δ U₂ * (U₁ (0, 0) 0 - U₂ (0, 0) 0) = 0 := by
        dsimp [Δ]; linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact False.elim (hΔ2 h0)
      · exact sub_eq_zero.mp h0
    have hq1_1 := congrFun hQ₁ 1
    have hq2_1 := congrFun hQ₂ 1
    rw [h1_eq U₁, hu00, h11_1, hpv'_1] at hq1_1
    rw [h1_eq U₂] at hq2_1
    simp only [Pi.zero_apply] at hq1_1 hq2_1
    have hpv1 : U₁ pv 1 = U₂ pv 1 := by
      have hmul : (-s) * (U₁ pv 1 - U₂ pv' 1) = (-s) * (U₂ pv 1 - U₂ pv' 1) := by linarith
      have h1 := mul_left_cancel₀ (neg_ne_zero.mpr hs0) hmul
      linarith
    ext ⟨p, q⟩ b
    by_cases h0 : ((p, q), b) = ((0, 0), 0)
    · cases h0; exact hu00
    · by_cases h1 : ((p, q), b) = (pv, 1)
      · cases h1; exact hpv1
      · exact hag ((p, q), b) (by simp [h0, h1])
  · have hcoord : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun X : QuadJet 2 ↦ X p b) :=
      fun p b ↦ (continuous_apply b).comp (continuous_apply p)
    exact (isOpen_ne (X := ℝ)).preimage
      (continuous_const.sub (((hcoord (1, 0) 0).sub (hcoord (0, 1) 0)).mul (hcoord (1, 1) 1)))
  · intro X Y hXY
    have h10_0 : X (1, 0) 0 = Y (1, 0) 0 := hXY ((1, 0), 0) (by simp)
    have h01_0 : X (0, 1) 0 = Y (0, 1) 0 := hXY ((0, 1), 0) (by simp)
    have h11_1 : X (1, 1) 1 = Y (1, 1) 1 := hXY ((1, 1), 1) (by simp [hpv11.symm])
    have hpv'_1 : X pv' 1 = Y pv' 1 := hXY (pv', 1) (by simp [hpv_ne.symm])
    have hΔ : Δ X = Δ Y := by simp [Δ, h10_0, h01_0, h11_1]
    ext ⟨p, q⟩ b
    by_cases h0 : ((p, q), b) = ((0, 0), 0)
    · cases h0; simp [sol, Function.update_of_ne hpv00.symm, h10_0, h01_0, hΔ]
    · by_cases h1 : ((p, q), b) = (pv, 1)
      · cases h1; simp [sol, hpv'_1, hΔ, h11_1]
      · have hne : ((p, q), b) ∉ ({((0, 0), 0), (pv, 1)} : Finset _) := by simp [h0, h1]
        have hxy := hXY ((p, q), b) hne
        by_cases hp : (p, q) = pv
        · have hb : b ≠ 1 := fun hb1 ↦ h1 (by rw [hp, hb1])
          fin_cases b
          · simpa [sol, hp] using hxy
          · exact False.elim (hb rfl)
        · by_cases hp0 : (p, q) = (0, 0)
          · have hb : b ≠ 0 := fun hb0 ↦ h0 (by rw [hp0, hb0])
            fin_cases b
            · exact False.elim (hb rfl)
            · simpa [sol, hp0, hpv00.symm] using hxy
          · simp [sol, hp, hp0, hxy]
  · intro X hX
    have hΔX : Δ X ≠ 0 := hX
    have hden : 1 + (sol X) (0, 0) 0 * (sol X) (1, 1) 1 = (α - β) / Δ X := by
      simp only [sol, Function.update_of_ne hpv00.symm, Function.update_of_ne hpv11.symm,
        Function.update_self, Function.update_of_ne (by decide : ((1, 1) : Fin 2 × Fin 2) ≠ (0, 0)),
        Matrix.cons_val_zero]
      field_simp [hΔX]
      dsimp [Δ]; ring
    have hden_ne : 1 + (sol X) (0, 0) 0 * (sol X) (1, 1) 1 ≠ 0 := by
      rw [hden]; exact div_ne_zero hab hΔX
    have hagree : ∀ v, v ∉ ({((0, 0), 0), (pv, 1)} : Finset _) → (sol X) v.1 v.2 = X v.1 v.2 := by
      intro ⟨⟨p, q⟩, b⟩ hw
      have h0 : ((p, q), b) ≠ ((0, 0), 0) := fun h ↦ hw (by simp [h])
      have h1 : ((p, q), b) ≠ (pv, 1) := fun h ↦ hw (by simp [h])
      by_cases hp : (p, q) = pv
      · fin_cases b
        · simp [sol, hp]
        · exact False.elim (h1 (by rw [hp]; rfl))
      · by_cases hp0 : (p, q) = (0, 0)
        · fin_cases b
          · exact False.elim (h0 (by rw [hp0]; rfl))
          · simp [sol, hp0, hpv00.symm]
        · simp [sol, hp, hp0]
    refine ⟨hden_ne, ?_, hagree⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, nlsQuad_zero, Pi.zero_apply, hden]
      have h10 : sol X (1, 0) 0 = X (1, 0) 0 := hagree ((1, 0), 0) (by simp)
      have h01 : sol X (0, 1) 0 = X (0, 1) 0 := hagree ((0, 1), 0) (by simp)
      have h00 : sol X (0, 0) 0 = (X (1, 0) 0 - X (0, 1) 0) / Δ X := by
        simp [sol, Function.update_of_ne hpv00.symm]
      rw [h10, h01, h00, div_div_cancel₀ hab, mul_div_cancel₀ _ hΔX, sub_self]
    · simp only [Fin.mk_one, Pi.zero_apply, h1_eq _, hden]
      have hpv_1 : sol X pv 1 = X pv' 1 + s * (Δ X * X (1, 1) 1) := by simp [sol]
      have hpv'_1 : sol X pv' 1 = X pv' 1 := hagree (pv', 1) (by simp [hpv_ne.symm])
      have h11_1 : sol X (1, 1) 1 = X (1, 1) 1 := hagree ((1, 1), 1) (by simp [hpv11.symm])
      rw [hpv_1, hpv'_1, h11_1, div_div_cancel₀ hab]
      calc
        (-s) * (X pv' 1 + s * (Δ X * X (1, 1) 1) - X pv' 1) + Δ X * X (1, 1) 1
          = -(s * s) * (Δ X * X (1, 1) 1) + Δ X * X (1, 1) 1 := by ring
        _ = 0 := by rw [hs2]; ring
  · intro ⟨⟨p, q⟩, b⟩ hw_app hw
    rw [appearingVars_nlsQuad hαβ] at hw_app
    have h0 : ((p, q), b) ≠ ((0, 0), 0) := fun h ↦ hw (by simp [h])
    have h1 : ((p, q), b) ≠ (pv, 1) := fun h ↦ hw (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw_app
    rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
      ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact False.elim (h0 rfl)
    · refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨((0, 0), 0), by simp, ?_⟩⟩
      simp [sol, Function.update_of_ne hpv00.symm, Δ, hab]
    · by_cases h10 : ((1, 0) : Fin 2 × Fin 2) = pv
      · exact False.elim (h1 (by simp [h10]))
      · have hpv'10 : pv' = (1, 0) := by
          rcases hpv with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
          · exact False.elim (h10 rfl)
          · rfl
        refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨(pv, 1), by simp, ?_⟩⟩
        simp [sol, hpv'10, Δ]
    · refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨((0, 0), 0), by simp, ?_⟩⟩
      simp [sol, Function.update_of_ne hpv00.symm, Δ, hab]
    · by_cases h01 : ((0, 1) : Fin 2 × Fin 2) = pv
      · exact False.elim (h1 (by simp [h01]))
      · have hpv'01 : pv' = (0, 1) := by
          rcases hpv with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact False.elim (h01 rfl)
        refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨(pv, 1), by simp, ?_⟩⟩
        simp [sol, hpv'01, Δ]
    · refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨(pv, 1), by simp, ?_⟩⟩
      simp only [sol, Function.update_self, Function.update_of_ne hpv'11,
        Function.update_of_ne (by decide : ((1, 0) : Fin 2 × Fin 2) ≠ (1, 1)),
        Function.update_of_ne (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 1)),
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Δ, mul_zero,
        sub_zero, mul_one, zero_add, ne_eq]
      exact mul_ne_zero hs0 hab

private lemma nlsQuad_eliminable_u_v11 {α β : ℝ} (hαβ : α ≠ β)
    (pu pu' : Fin 2 × Fin 2) (s : ℝ)
    (hpu : (pu = (1, 0) ∧ pu' = (0, 1) ∧ s = 1) ∨ (pu = (0, 1) ∧ pu' = (1, 0) ∧ s = -1))
    (e : QuadEdge)
    (hepu : pu = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      pu = quadVertexCoord (quadEdgeEndpoints e).2)
    (he11 : ((1, 1) : Fin 2 × Fin 2) = quadVertexCoord (quadEdgeEndpoints e).1 ∨
      ((1, 1) : Fin 2 × Fin 2) = quadVertexCoord (quadEdgeEndpoints e).2) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain e {(pu, 0), ((1, 1), 1)} := by
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hpu00 : pu ≠ (0, 0) := by rcases hpu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpu11 : pu ≠ (1, 1) := by rcases hpu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpu'00 : pu' ≠ (0, 0) := by rcases hpu with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpu'11 : pu' ≠ (1, 1) := by rcases hpu with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hpu_ne : pu ≠ pu' := by rcases hpu with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  have hs0 : s ≠ 0 := by rcases hpu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have hs2 : s * s = 1 := by rcases hpu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have h0_eq : ∀ U : QuadJet 2,
      nlsQuad α β U 0 =
        s * (U pu 0 - U pu' 0) - (α - β) / (1 + U (0, 0) 0 * U (1, 1) 1) * U (0, 0) 0 := by
    intro U
    rcases hpu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [nlsQuad_zero]
    · simp [nlsQuad_zero]
  let Δ : QuadJet 2 → ℝ := fun X ↦ (α - β) + (X (1, 0) 1 - X (0, 1) 1) * X (0, 0) 0
  let Ω : Set (QuadJet 2) := {X | Δ X ≠ 0}
  let sol : QuadJet 2 → QuadJet 2 := fun X ↦
    Function.update
      (Function.update X (1, 1) ![X (1, 1) 0, -(X (1, 0) 1 - X (0, 1) 1) / Δ X])
      pu ![X pu' 0 + s * (Δ X * X (0, 0) 0), X pu 1]
  have h0_mem : (0 : QuadJet 2) ∈ Ω := by simp [Ω, Δ, hab]
  refine ⟨?_, ?_, ?_, Ω, ?_, ⟨0, h0_mem⟩, sol, ?_, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hepu
    · exact he11
  · refine Finset.card_pair fun h ↦ ?_
    have := congrArg Prod.snd h
    simp at this
  · intro U₁ hU₁ U₂ hU₂ hQ₁ hQ₂ hag
    have h10_1 : U₁ (1, 0) 1 = U₂ (1, 0) 1 := hag ((1, 0), 1) (by simp)
    have h01_1 : U₁ (0, 1) 1 = U₂ (0, 1) 1 := hag ((0, 1), 1) (by simp)
    have h00_0 : U₁ (0, 0) 0 = U₂ (0, 0) 0 := hag ((0, 0), 0) (by simp [hpu00.symm])
    have hpu'_0 : U₁ pu' 0 = U₂ pu' 0 := hag (pu', 0) (by simp [hpu_ne.symm])
    have hq1_1 := congrFun hQ₁ 1
    have hq2_1 := congrFun hQ₂ 1
    simp only [nlsQuad_one, Pi.zero_apply] at hq1_1 hq2_1
    have hd1 : 1 + U₁ (0, 0) 0 * U₁ (1, 1) 1 ≠ 0 := hU₁
    have hd2 : 1 + U₂ (0, 0) 0 * U₂ (1, 1) 1 ≠ 0 := hU₂
    have hlin1 : (U₁ (1, 0) 1 - U₁ (0, 1) 1) * (1 + U₁ (0, 0) 0 * U₁ (1, 1) 1) =
        -(α - β) * U₁ (1, 1) 1 := by
      have hmul := congrArg (· * (1 + U₁ (0, 0) 0 * U₁ (1, 1) 1)) hq1_1
      rw [add_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd1, zero_mul] at hmul
      linarith
    have hlin2 : (U₂ (1, 0) 1 - U₂ (0, 1) 1) * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1) =
        -(α - β) * U₂ (1, 1) 1 := by
      have hmul := congrArg (· * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1)) hq2_1
      rw [add_mul, mul_right_comm (_ / _) _ _, div_mul_cancel₀ _ hd2, zero_mul] at hmul
      linarith
    have hΔ2 : Δ U₂ ≠ 0 := by
      intro h0
      have hmul : Δ U₂ * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1) = 0 := by rw [h0, zero_mul]
      have hid : Δ U₂ * (1 + U₂ (0, 0) 0 * U₂ (1, 1) 1) = α - β := by
        dsimp [Δ]; linear_combination U₂ (0, 0) 0 * hlin2
      exact hab (hid.symm.trans hmul)
    have hv11 : U₁ (1, 1) 1 = U₂ (1, 1) 1 := by
      rw [h10_1, h01_1, h00_0] at hlin1
      have hdiff : Δ U₂ * (U₁ (1, 1) 1 - U₂ (1, 1) 1) = 0 := by
        dsimp [Δ]; linarith
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · exact False.elim (hΔ2 h0)
      · exact sub_eq_zero.mp h0
    have hq1_0 := congrFun hQ₁ 0
    have hq2_0 := congrFun hQ₂ 0
    rw [h0_eq U₁, hv11, h00_0, hpu'_0] at hq1_0
    rw [h0_eq U₂] at hq2_0
    simp only [Pi.zero_apply] at hq1_0 hq2_0
    have hpu0 : U₁ pu 0 = U₂ pu 0 := by
      have hmul : s * (U₁ pu 0 - U₂ pu' 0) = s * (U₂ pu 0 - U₂ pu' 0) := by linarith
      have h1 := mul_left_cancel₀ hs0 hmul
      linarith
    ext ⟨p, q⟩ b
    by_cases h0 : ((p, q), b) = (pu, 0)
    · cases h0; exact hpu0
    · by_cases h1 : ((p, q), b) = ((1, 1), 1)
      · cases h1; exact hv11
      · exact hag ((p, q), b) (by simp [h0, h1])
  · have hcoord : ∀ (p : Fin 2 × Fin 2) (b : Fin 2), Continuous (fun X : QuadJet 2 ↦ X p b) :=
      fun p b ↦ (continuous_apply b).comp (continuous_apply p)
    exact (isOpen_ne (X := ℝ)).preimage
      (continuous_const.add (((hcoord (1, 0) 1).sub (hcoord (0, 1) 1)).mul (hcoord (0, 0) 0)))
  · intro X Y hXY
    have h10_1 : X (1, 0) 1 = Y (1, 0) 1 := hXY ((1, 0), 1) (by simp)
    have h01_1 : X (0, 1) 1 = Y (0, 1) 1 := hXY ((0, 1), 1) (by simp)
    have h00_0 : X (0, 0) 0 = Y (0, 0) 0 := hXY ((0, 0), 0) (by simp [hpu00.symm])
    have hpu'_0 : X pu' 0 = Y pu' 0 := hXY (pu', 0) (by simp [hpu_ne.symm])
    have hΔ : Δ X = Δ Y := by simp [Δ, h10_1, h01_1, h00_0]
    ext ⟨p, q⟩ b
    by_cases h0 : ((p, q), b) = (pu, 0)
    · cases h0; simp [sol, hpu'_0, hΔ, h00_0]
    · by_cases h1 : ((p, q), b) = ((1, 1), 1)
      · cases h1; simp [sol, Function.update_of_ne hpu11.symm, h10_1, h01_1, hΔ]
      · have hne : ((p, q), b) ∉ ({(pu, 0), ((1, 1), 1)} : Finset _) := by simp [h0, h1]
        have hxy := hXY ((p, q), b) hne
        by_cases hp : (p, q) = pu
        · have hb : b ≠ 0 := fun hb0 ↦ h0 (by rw [hp, hb0])
          fin_cases b
          · exact False.elim (hb rfl)
          · simpa [sol, hp] using hxy
        · by_cases hp1 : (p, q) = (1, 1)
          · have hb : b ≠ 1 := fun hb1 ↦ h1 (by rw [hp1, hb1])
            fin_cases b
            · simpa [sol, hp1, hpu11.symm] using hxy
            · exact False.elim (hb rfl)
          · simp [sol, hp, hp1, hxy]
  · intro X hX
    have hΔX : Δ X ≠ 0 := hX
    have hden : 1 + (sol X) (0, 0) 0 * (sol X) (1, 1) 1 = (α - β) / Δ X := by
      simp only [sol, Function.update_of_ne hpu00.symm, Function.update_of_ne hpu11.symm,
        Function.update_self, Function.update_of_ne (by decide : ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1)),
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hΔX]; dsimp [Δ]; ring
    have hden_ne : 1 + (sol X) (0, 0) 0 * (sol X) (1, 1) 1 ≠ 0 := by
      rw [hden]; exact div_ne_zero hab hΔX
    have hagree : ∀ v, v ∉ ({(pu, 0), ((1, 1), 1)} : Finset _) → (sol X) v.1 v.2 = X v.1 v.2 := by
      intro ⟨⟨p, q⟩, b⟩ hw
      have h0 : ((p, q), b) ≠ (pu, 0) := fun h ↦ hw (by simp [h])
      have h1 : ((p, q), b) ≠ ((1, 1), 1) := fun h ↦ hw (by simp [h])
      by_cases hp : (p, q) = pu
      · fin_cases b
        · exact False.elim (h0 (by rw [hp]; rfl))
        · simp [sol, hp]
      · by_cases hp1 : (p, q) = (1, 1)
        · fin_cases b
          · simp [sol, hp1, hpu11.symm]
          · exact False.elim (h1 (by rw [hp1]; rfl))
        · simp [sol, hp, hp1]
    refine ⟨hden_ne, ?_, hagree⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply, h0_eq _, hden]
      have hpu_0 : sol X pu 0 = X pu' 0 + s * (Δ X * X (0, 0) 0) := by simp [sol]
      have hpu'_0 := hagree (pu', 0) (by simp [hpu_ne.symm])
      have h00_0 := hagree ((0, 0), 0) (by simp [hpu00.symm])
      rw [hpu_0, hpu'_0, h00_0, div_div_cancel₀ hab]
      calc
        s * (X pu' 0 + s * (Δ X * X (0, 0) 0) - X pu' 0) - Δ X * X (0, 0) 0
          = (s * s) * (Δ X * X (0, 0) 0) - Δ X * X (0, 0) 0 := by ring
        _ = 0 := by rw [hs2]; ring
    · simp only [Fin.mk_one, nlsQuad_one, Pi.zero_apply, hden]
      have h10 : sol X (1, 0) 1 = X (1, 0) 1 := hagree ((1, 0), 1) (by simp)
      have h01 : sol X (0, 1) 1 = X (0, 1) 1 := hagree ((0, 1), 1) (by simp)
      have h11 : sol X (1, 1) 1 = -(X (1, 0) 1 - X (0, 1) 1) / Δ X := by
        simp [sol, Function.update_of_ne hpu11.symm]
      rw [h10, h01, h11, div_div_cancel₀ hab, mul_div_cancel₀ _ hΔX]; ring
  · intro ⟨⟨p, q⟩, b⟩ hw_app hw
    rw [appearingVars_nlsQuad hαβ] at hw_app
    have h0 : ((p, q), b) ≠ (pu, 0) := fun h ↦ hw (by simp [h])
    have h1 : ((p, q), b) ≠ ((1, 1), 1) := fun h ↦ hw (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw_app
    rcases hw_app with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
      ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨(pu, 0), by simp, ?_⟩⟩
      simp only [sol, Function.update_self, Function.update_of_ne hpu'00,
        Function.update_of_ne (by decide : ((1, 0) : Fin 2 × Fin 2) ≠ (0, 0)),
        Function.update_of_ne (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (0, 0)),
        Matrix.cons_val_zero, Pi.zero_apply, Δ, sub_zero, mul_zero, add_zero,
        mul_one, zero_add, ne_eq]
      exact mul_ne_zero hs0 hab
    · by_cases h10 : ((1, 0) : Fin 2 × Fin 2) = pu
      · exact False.elim (h0 (by simp [h10]))
      · have hpu'10 : pu' = (1, 0) := by
          rcases hpu with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
          · exact False.elim (h10 rfl)
          · rfl
        refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨(pu, 0), by simp, ?_⟩⟩
        simp [sol, hpu'10, Δ]
    · refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨((1, 1), 1), by simp, ?_⟩⟩
      simp [sol, Function.update_of_ne hpu11.symm, Δ, hab]
    · by_cases h01 : ((0, 1) : Fin 2 × Fin 2) = pu
      · exact False.elim (h0 (by simp [h01]))
      · have hpu'01 : pu' = (0, 1) := by
          rcases hpu with ⟨_, rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact False.elim (h01 rfl)
        refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨(pu, 0), by simp, ?_⟩⟩
        simp [sol, hpu'01, Δ]
    · refine ⟨0, h0_mem, 1, by simp [Ω, Δ, hab], ⟨((1, 1), 1), by simp, ?_⟩⟩
      simp [sol, Function.update_of_ne hpu11.symm, Δ, hab]
    · exact False.elim (h1 rfl)

/-- Pair $(u_{0,0}, v_{1,0})$ is eliminable on edge $E_{12}$ (`e = 0`) (eq. (20)). -/
theorem nlsQuad_eliminable_u00_v10 {α β : ℝ} (hαβ : α ≠ β) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain 0 nlsElim12a :=
  nlsQuad_eliminable_u00_v hαβ (1, 0) (0, 1) (-1) (Or.inl ⟨rfl, rfl, rfl⟩) 0
    (Or.inl rfl) (Or.inr rfl)

/-- Pair $(u_{1,0}, v_{1,0})$ is eliminable on edges $E_{12}$ (`e = 0`) and $E_{23}$ (`e = 1`)
(eq. (20)). -/
theorem nlsQuad_eliminable_u10_v10 {α β : ℝ} (hαβ : α ≠ β) {e : QuadEdge} (he : e = 0 ∨ e = 1) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain e nlsElim12b := by
  refine nlsQuad_eliminable_vertex hαβ (1, 0) (0, 1) 1 (Or.inl ⟨rfl, rfl, rfl⟩) e ?_
  rcases he with rfl | rfl <;> simp

/-- Pair $(u_{1,0}, v_{1,1})$ is eliminable on edge $E_{23}$ (`e = 1`) (eq. (20)). -/
theorem nlsQuad_eliminable_u10_v11 {α β : ℝ} (hαβ : α ≠ β) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain 1 nlsElim23 :=
  nlsQuad_eliminable_u_v11 hαβ (1, 0) (0, 1) 1 (Or.inl ⟨rfl, rfl, rfl⟩) 1
    (Or.inl rfl) (Or.inr rfl)

/-- Pair $(u_{0,1}, v_{1,1})$ is eliminable on edge $E_{34}$ (`e = 2`) (eq. (20)). -/
theorem nlsQuad_eliminable_u01_v11 {α β : ℝ} (hαβ : α ≠ β) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain 2 nlsElim34 :=
  nlsQuad_eliminable_u_v11 hαβ (0, 1) (1, 0) (-1) (Or.inr ⟨rfl, rfl, rfl⟩) 2
    (Or.inr rfl) (Or.inl rfl)

/-- Pair $(u_{0,1}, v_{0,1})$ is eliminable on edges $E_{34}$ (`e = 2`) and $E_{41}$ (`e = 3`)
(eq. (20)). -/
theorem nlsQuad_eliminable_u01_v01 {α β : ℝ} (hαβ : α ≠ β) {e : QuadEdge} (he : e = 2 ∨ e = 3) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain e nlsElim41a := by
  refine nlsQuad_eliminable_vertex hαβ (0, 1) (1, 0) (-1) (Or.inr ⟨rfl, rfl, rfl⟩) e ?_
  rcases he with rfl | rfl <;> simp

/-- Pair $(u_{0,0}, v_{0,1})$ is eliminable on edge $E_{41}$ (`e = 3`) (eq. (20)). -/
theorem nlsQuad_eliminable_u00_v01 {α β : ℝ} (hαβ : α ≠ β) :
    IsEliminableOnEdge (nlsQuad α β) nlsRegDomain 3 nlsElim41b :=
  nlsQuad_eliminable_u00_v hαβ (0, 1) (1, 0) 1 (Or.inr ⟨rfl, rfl, rfl⟩) 3
    (Or.inr rfl) (Or.inl rfl)

/-- Every pair in eq. (20) belongs to `eliminableFamily (nlsQuad α β) nlsRegDomain` when
$\alpha \neq \beta$. -/
theorem nlsEliminable_subset_eliminableFamily {α β : ℝ} (hαβ : α ≠ β) :
    ({nlsElim12a, nlsElim12b, nlsElim23, nlsElim34, nlsElim41a, nlsElim41b} :
      Set (Finset ((Fin 2 × Fin 2) × Fin 2))) ⊆
        eliminableFamily (nlsQuad α β) nlsRegDomain := by
  intro E hE
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact ⟨0, nlsQuad_eliminable_u00_v10 hαβ⟩
    | exact ⟨0, nlsQuad_eliminable_u10_v10 hαβ (Or.inl rfl)⟩
    | exact ⟨1, nlsQuad_eliminable_u10_v11 hαβ⟩
    | exact ⟨2, nlsQuad_eliminable_u01_v11 hαβ⟩
    | exact ⟨2, nlsQuad_eliminable_u01_v01 hαβ (Or.inl rfl)⟩
    | exact ⟨3, nlsQuad_eliminable_u00_v01 hαβ⟩

/-- The discrete NLS quad system `nlsQuad α β` belongs to class $\mathcal{Q}$ on `nlsRegDomain`
whenever $\alpha \neq \beta$ (Section 2.4.2). -/
theorem nlsQuad_inClassQ {α β : ℝ} (hαβ : α ≠ β) :
    InClassQ (nlsQuad α β) nlsRegDomain := by
  refine ⟨nlsQuad_differentiableOn α β, ?_, ?_⟩
  · intro p q
    exact ⟨0, by simp [nlsRegDomain], nlsQuad_jacobian_ne_zero hαβ (by simp [nlsRegDomain]) p q⟩
  · intro e
    fin_cases e
    · exact ⟨nlsElim12b, nlsQuad_eliminable_u10_v10 hαβ (Or.inl rfl)⟩
    · exact ⟨nlsElim12b, nlsQuad_eliminable_u10_v10 hαβ (Or.inr rfl)⟩
    · exact ⟨nlsElim41a, nlsQuad_eliminable_u01_v01 hαβ (Or.inl rfl)⟩
    · exact ⟨nlsElim41a, nlsQuad_eliminable_u01_v01 hαβ (Or.inr rfl)⟩

end ClassQMembership

section SymmetriesAndLogConservationLaw

/-- Argument $P = 1 + u_{-1,0} v_{1,0}$ of the logarithmic conserved density (Section 3.2.1). -/
def nlsLogArgP : JetFn 2 ℝ where
  stencil := {(-1, 0), (1, 0)}
  toFun _ J := 1 + J (-1, 0) 0 * J (1, 0) 1
  local_eq _ J₁ J₂ h := by
    rw [h (-1, 0) (by simp), h (1, 0) (by simp)]

/-- Argument $G = 1 + u_{-1,0} v_{0,1}$ of the logarithmic conserved flux (Section 3.2.1). -/
def nlsLogArgG : JetFn 2 ℝ where
  stencil := {(-1, 0), (0, 1)}
  toFun _ J := 1 + J (-1, 0) 0 * J (0, 1) 1
  local_eq _ J₁ J₂ h := by
    rw [h (-1, 0) (by simp), h (0, 1) (by simp)]

/-- Logarithmic conserved density $\rho = \ln(1 + u_{-1,0} v_{1,0})$ (Section 3.2.1). -/
noncomputable def nlsLogRho : JetFn 2 ℝ where
  stencil := {(-1, 0), (1, 0)}
  toFun nm J := Real.log (nlsLogArgP.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (nlsLogArgP.local_eq nm J₁ J₂ h)

/-- Logarithmic conserved flux $\sigma = \ln(1 + u_{-1,0} v_{0,1})$ (Section 3.2.1). -/
noncomputable def nlsLogSigma : JetFn 2 ℝ where
  stencil := {(-1, 0), (0, 1)}
  toFun nm J := Real.log (nlsLogArgG.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (nlsLogArgG.local_eq nm J₁ J₂ h)

/-- Multiplicative conservation identity $\mathcal{T}(P) \cdot G = \mathcal{S}(G) \cdot P$ on
regular solutions of `nlsQuad α β` (Section 3.2.1). -/
theorem nlsLogArg_mul_identity (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (n m : ℤ) :
    (nlsLogArgP.shift 0 1).eval u (n, m) * nlsLogArgG.eval u (n, m) =
      (nlsLogArgG.shift 1 0).eval u (n, m) * nlsLogArgP.eval u (n, m) := by
  have hqm1_0 := congrFun (hu (n - 1) m) 0
  have hq00_1 := congrFun (hu n m) 1
  simp only [nlsQuad_zero, nlsQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_add_cancel, Pi.zero_apply] at hqm1_0 hq00_1
  have dm1 := hD (n - 1) m
  have d00 := hD n m
  simp only [mem_nlsRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_add_cancel] at dm1 d00
  have hu_step : u (n - 1, m + 1) 0 =
      u (n, m) 0 - (α - β) / (1 + u (n - 1, m) 0 * u (n, m + 1) 1) * u (n - 1, m) 0 := by
    linarith
  have hv_step : u (n + 1, m) 1 =
      u (n, m + 1) 1 - (α - β) / (1 + u (n, m) 0 * u (n + 1, m + 1) 1) * u (n + 1, m + 1) 1 := by
    linarith
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, nlsLogArgP, nlsLogArgG, JetFn.jetOf_apply]
  have ha1 : (n + -1 : ℤ) = n - 1 := by ring
  have ha2 : (n + 1 + -1 : ℤ) = n := by ring
  rw [ha1, ha2, hu_step, hv_step]
  field_simp [dm1, d00]
  ring

/-- Logarithmic conservation law $(\mathcal{T} - 1)(\rho) = (\mathcal{S} - 1)(\sigma)$ for
$\rho = \ln(1 + u_{-1,0} v_{1,0})$ and $\sigma = \ln(1 + u_{-1,0} v_{0,1})$ on positive regular
solutions of `nlsQuad α β` (Section 3.2.1). -/
theorem nls_log_conservationLaw (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u)
    (hP : ∀ n m : ℤ, 0 < nlsLogArgP.eval u (n, m))
    (hG : ∀ n m : ℤ, 0 < nlsLogArgG.eval u (n, m)) (n m : ℤ) :
    (nlsLogRho.shift 0 1).eval u (n, m) - nlsLogRho.eval u (n, m) =
      (nlsLogSigma.shift 1 0).eval u (n, m) - nlsLogSigma.eval u (n, m) := by
  have hmul := nlsLogArg_mul_identity α β hD hu n m
  have hP0 := hP n m
  have hP1 := hP n (m + 1)
  have hG0 := hG n m
  have hG1 := hG (n + 1) m
  simp only [JetFn.eval_shift, add_zero] at hmul
  have hlog : Real.log (nlsLogArgP.eval u (n, m + 1) * nlsLogArgG.eval u (n, m)) =
      Real.log (nlsLogArgG.eval u (n + 1, m) * nlsLogArgP.eval u (n, m)) :=
    congrArg Real.log hmul
  rw [Real.log_mul hP1.ne' hG0.ne', Real.log_mul hG1.ne' hP0.ne'] at hlog
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, nlsLogRho, nlsLogSigma] at hlog ⊢
  linarith

/-- Non-vacuity witness for the positivity hypotheses of `nls_log_conservationLaw` on
`nlsSampleSol α β` whenever $\alpha > \beta$. -/
theorem nlsSampleSol_logArgs_pos {α β : ℝ} (hαβ : β < α) (n m : ℤ) :
    0 < nlsLogArgP.eval (nlsSampleSol α β) (n, m) ∧
      0 < nlsLogArgG.eval (nlsSampleSol α β) (n, m) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hab : 0 < α - β := sub_pos.mpr hαβ
  simp only [JetFn.eval_def, nlsLogArgP, nlsLogArgG, JetFn.jetOf_apply, nlsSampleSol, add_zero]
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ^ (n + -1) * (2 : ℝ) ^ (-(n + 1)) = (2 : ℝ) ^ (-2 : ℤ) := by
      rw [← zpow_add₀ h2]; congr 1; ring
    have hval : 1 + (2 : ℝ) ^ (n + -1) * (2 * (α - β - 1) * (2 : ℝ) ^ (-(n + 1))) =
        (α - β + 1) / 2 := by
      linear_combination 2 * (α - β - 1) * h1
    linarith
  · have h1 : (2 : ℝ) ^ (n + -1) * (2 : ℝ) ^ (-n) = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [← zpow_add₀ h2]; congr 1; ring
    have hval : 1 + (2 : ℝ) ^ (n + -1) * (2 * (α - β - 1) * (2 : ℝ) ^ (-n)) = α - β := by
      linear_combination 2 * (α - β - 1) * h1
    linarith

/-- Non-degenerate joint witness for `nls_log_conservationLaw` ($\beta < \alpha$). -/
theorem nls_log_conservationLaw_nonvacuous {α β : ℝ} (hαβ : β < α) :
    ∃ u, (∀ n m, quadSlice u n m ∈ nlsRegDomain) ∧ IsQuadSolution (nlsQuad α β) u ∧
      (∀ n m, 0 < nlsLogArgP.eval u (n, m)) ∧ (∀ n m, 0 < nlsLogArgG.eval u (n, m)) ∧
      u (0, 0) 0 = 1 :=
  ⟨nlsSampleSol α β, nlsSampleSol_mem_regDomain hαβ.ne', nlsSampleSol_isQuadSolution hαβ.ne',
    fun n m ↦ (nlsSampleSol_logArgs_pos hαβ n m).1,
    fun n m ↦ (nlsSampleSol_logArgs_pos hαβ n m).2, by simp [nlsSampleSol]⟩

/-- Regularity along horizontal $n$-lines requiring $1 + u_{n-1,m} v_{n+1,m} \neq 0$ for all
$(n, m) \in \mathbb{Z}^2$ (non-vanishing denominator in eqs. (45)–(46)). -/
def IsNLSRegularNLine (u : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ n m : ℤ, 1 + u (n - 1, m) 0 * u (n + 1, m) 1 ≠ 0

/-- Non-degenerate joint witness for `nls_sym2_isSymmetry` and `nls_masterSym_isExtendedSymmetry`.
-/
theorem nls_sym2_nonvacuous {α β : ℝ} (hαβ : β < α) :
    ∃ u, (∀ n m, quadSlice u n m ∈ nlsRegDomain) ∧ IsQuadSolution (nlsQuad α β) u ∧
      IsNLSRegularNLine u ∧ u (0, 0) 0 = 1 :=
  ⟨nlsSampleSol α β, nlsSampleSol_mem_regDomain hαβ.ne', nlsSampleSol_isQuadSolution hαβ.ne',
    fun n m ↦ by simpa [JetFn.eval_def, nlsLogArgP, sub_eq_add_neg] using
      (nlsSampleSol_logArgs_pos hαβ n m).1.ne', by simp [nlsSampleSol]⟩

/-- First-order symmetry generator in the $n$-direction (eq. (45)):
$F^{(0)} = \frac{u_{-1,0}}{1 + u_{-1,0} v_{1,0}}$,
$F^{(1)} = \frac{-v_{1,0}}{1 + u_{-1,0} v_{1,0}}$. -/
noncomputable def nlsSym2 : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (1, 0)}
  toFun _ J
    | 0 => J (-1, 0) 0 / (1 + J (-1, 0) 0 * J (1, 0) 1)
    | 1 => -J (1, 0) 1 / (1 + J (-1, 0) 0 * J (1, 0) 1)
  local_eq _ J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (-1, 0) (by simp), h (1, 0) (by simp)]

theorem nlsSym2_isFirstOrderInN : IsFirstOrderInN nlsSym2 := by
  intro p hp
  simp only [nlsSym2, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

/-- Non-autonomous master symmetry generator in the $n$-direction (eq. (46)):
$M^{(0)} = \frac{n\,u_{-1,0}}{1 + u_{-1,0} v_{1,0}}$,
$M^{(1)} = \frac{-n\,v_{1,0}}{1 + u_{-1,0} v_{1,0}}$. -/
noncomputable def nlsMasterSym : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (1, 0)}
  toFun nm J
    | 0 => (nm.1 : ℝ) * J (-1, 0) 0 / (1 + J (-1, 0) 0 * J (1, 0) 1)
    | 1 => -(nm.1 : ℝ) * J (1, 0) 1 / (1 + J (-1, 0) 0 * J (1, 0) 1)
  local_eq nm J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (-1, 0) (by simp), h (1, 0) (by simp)]

private lemma nls_sym2_left_two_terms (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (hreg : IsNLSRegularNLine u) (n m : ℤ) :
    (quadJacobian (nlsQuad α β) (quadSlice u n m) 0 0).mulVec (nlsSym2.eval u (n, m)) +
      (quadJacobian (nlsQuad α β) (quadSlice u n m) 0 1).mulVec
        ((nlsSym2.shift 0 1).eval u (n, m)) =
      ![-u (n, m) 0 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1),
        u (n + 1, m + 1) 1 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1)] := by
  have d00 : 1 + u (n, m) 0 * u (n + 1, m + 1) 1 ≠ 0 := by
    simpa [mem_nlsRegDomain_iff, quadSlice_apply] using hD n m
  have dm1 : 1 + u (n - 1, m) 0 * u (n, m + 1) 1 ≠ 0 := by
    simpa [mem_nlsRegDomain_iff, quadSlice_apply] using hD (n - 1) m
  have r00 : 1 + u (n - 1, m) 0 * u (n + 1, m) 1 ≠ 0 := hreg n m
  have r01 : 1 + u (n - 1, m + 1) 0 * u (n + 1, m + 1) 1 ≠ 0 := hreg n (m + 1)
  have hqm1_0 := congrFun (hu (n - 1) m) 0
  have hq00_1 := congrFun (hu n m) 1
  simp only [nlsQuad_zero, nlsQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_add_cancel, Pi.zero_apply] at hqm1_0 hq00_1
  have hu_step : u (n - 1, m + 1) 0 =
      u (n, m) 0 - (α - β) / (1 + u (n - 1, m) 0 * u (n, m + 1) 1) * u (n - 1, m) 0 := by
    linarith
  have hv_step : u (n + 1, m) 1 =
      u (n, m + 1) 1 - (α - β) / (1 + u (n, m) 0 * u (n + 1, m + 1) 1) * u (n + 1, m + 1) 1 := by
    linarith
  ext i
  rw [JetFn.eval_shift]
  simp only [Pi.add_apply, nlsQuad_jacobian_00 α β (hD n m), nlsQuad_jacobian_01 α β (hD n m),
    Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
    nlsF00, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
    ↓reduceIte, one_ne_zero, smul_eq_mul, JetFn.eval_def, nlsSym2, JetFn.jetOf_apply]
  have ha1 : (n + -1 : ℤ) = n - 1 := by ring
  rw [ha1, hu_step, hv_step]
  rw [hu_step] at r01
  rw [hv_step] at r00
  generalize u (n, m) 0 = u00 at d00 r00 r01 ⊢
  generalize u (n + 1, m + 1) 1 = v11 at d00 r00 r01 ⊢
  generalize u (n - 1, m) 0 = um10 at dm1 r00 r01 ⊢
  generalize u (n, m + 1) 1 = v01 at dm1 r00 r01 ⊢
  set M := (1 + u00 * v11) * (1 + um10 * v01) - (α - β) * um10 * v11
  have hr00_eq : 1 + um10 * (v01 - (α - β) / (1 + u00 * v11) * v11) = M / (1 + u00 * v11) := by
    dsimp [M]; field_simp [d00]; ring
  have hr01_eq : 1 + (u00 - (α - β) / (1 + um10 * v01) * um10) * v11 = M / (1 + um10 * v01) := by
    dsimp [M]; field_simp [dm1]; ring
  have hM : M ≠ 0 := by
    intro h0; rw [hr00_eq, h0, zero_div] at r00; exact r00 rfl
  have d00' : 1 + v11 * u00 ≠ 0 := by rwa [mul_comm]
  have dm1' : 1 + v01 * um10 ≠ 0 := by rwa [mul_comm]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ↓reduceIte]
    rw [hr00_eq, hr01_eq, div_div_eq_mul_div, div_div_eq_mul_div]
    field_simp [d00', dm1', hM]; dsimp [M]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero]
    rw [hr00_eq, hr01_eq, div_div_eq_mul_div, div_div_eq_mul_div]
    field_simp [d00', dm1', hM]; dsimp [M]; ring

private lemma nls_sym2_right_two_terms (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (hreg : IsNLSRegularNLine u) (n m : ℤ) :
    (quadJacobian (nlsQuad α β) (quadSlice u n m) 1 0).mulVec
        ((nlsSym2.shift 1 0).eval u (n, m)) +
      (quadJacobian (nlsQuad α β) (quadSlice u n m) 1 1).mulVec
        ((nlsSym2.shift 1 1).eval u (n, m)) =
      ![u (n, m) 0 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1),
        -u (n + 1, m + 1) 1 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1)] := by
  have d00 : 1 + u (n, m) 0 * u (n + 1, m + 1) 1 ≠ 0 := by
    simpa [mem_nlsRegDomain_iff, quadSlice_apply] using hD n m
  have d00_sq : (1 + u (n, m) 0 * u (n + 1, m + 1) 1) ^ 2 ≠ 0 := pow_ne_zero 2 d00
  have dp1 : 1 + u (n + 1, m) 0 * u (n + 2, m + 1) 1 ≠ 0 := by
    have h := hD (n + 1) m
    simp only [mem_nlsRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, add_zero] at h
    have ha : n + 1 + 1 = n + 2 := by ring
    rwa [ha] at h
  have r10 : 1 + u (n, m) 0 * u (n + 2, m) 1 ≠ 0 := by
    have h := hreg (n + 1) m
    have ha1 : n + 1 - 1 = n := by ring
    have ha2 : n + 1 + 1 = n + 2 := by ring
    rwa [ha1, ha2] at h
  have r11 : 1 + u (n, m + 1) 0 * u (n + 2, m + 1) 1 ≠ 0 := by
    have h := hreg (n + 1) (m + 1)
    have ha1 : n + 1 - 1 = n := by ring
    have ha2 : n + 1 + 1 = n + 2 := by ring
    rwa [ha1, ha2] at h
  have hq00_0 := congrFun (hu n m) 0
  have hqp1_1 := congrFun (hu (n + 1) m) 1
  simp only [nlsQuad_zero, nlsQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, Pi.zero_apply] at hq00_0 hqp1_1
  have ha2 : n + 1 + 1 = n + 2 := by ring
  rw [ha2] at hqp1_1
  have hu10 : u (n + 1, m) 0 =
      u (n, m + 1) 0 + (α - β) / (1 + u (n, m) 0 * u (n + 1, m + 1) 1) * u (n, m) 0 := by
    linarith
  have hv20 : u (n + 2, m) 1 =
      u (n + 1, m + 1) 1 -
        (α - β) / (1 + u (n + 1, m) 0 * u (n + 2, m + 1) 1) * u (n + 2, m + 1) 1 := by
    linarith
  ext i
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [Pi.add_apply, nlsQuad_jacobian_10 α β (hD n m), nlsQuad_jacobian_11 α β (hD n m),
    Matrix.one_mulVec, nlsF00, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, ↓reduceIte, one_ne_zero, smul_eq_mul, JetFn.eval_def, nlsSym2,
    JetFn.jetOf_apply]
  have ha3 : n + 1 + -1 = n := by ring
  rw [ha3, ha2, hv20, hu10]
  generalize u (n, m) 0 = u00 at d00 d00_sq dp1 hu10 r11 ⊢
  generalize u (n + 1, m + 1) 1 = v11 at d00 d00_sq dp1 hu10 r11 ⊢
  generalize u (n, m + 1) 0 = u01 at hu10 r11 ⊢
  generalize u (n + 2, m + 1) 1 = v21 at dp1 hu10 r11 ⊢
  rw [hu10] at dp1
  set N := (1 + u00 * v11) * (1 + u01 * v21) + (α - β) * u00 * v21
  have hdp1_eq : 1 + (u01 + (α - β) / (1 + u00 * v11) * u00) * v21 = N / (1 + u00 * v11) := by
    dsimp [N]; field_simp [d00]; ring
  have hN : N ≠ 0 := by
    intro h0
    rw [hdp1_eq, h0, zero_div] at dp1
    exact dp1 rfl
  have hr10_simp : 1 + u00 * (v11 - (α - β) / (N / (1 + u00 * v11)) * v21) =
      (1 + u00 * v11) ^ 2 * (1 + u01 * v21) / N := by
    rw [div_div_eq_mul_div, eq_div_iff hN]
    linear_combination -u00 * v21 * div_mul_cancel₀ ((α - β) * (1 + u00 * v11)) hN
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ↓reduceIte]
    rw [hdp1_eq, hr10_simp, div_div_eq_mul_div]
    have d00' : 1 + v11 * u00 ≠ 0 := by rwa [mul_comm]
    field_simp [d00', r11]; dsimp [N]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero]
    rw [hdp1_eq, hr10_simp]
    simp only [div_div_eq_mul_div, neg_div]
    have hnum1 : -(v11 - (α - β) * (1 + u00 * v11) / N * v21) * N =
        -v11 * N + (α - β) * (1 + u00 * v11) * v21 := by
      linear_combination v21 * div_mul_cancel₀ ((α - β) * (1 + u00 * v11)) hN
    rw [hnum1]
    have d00' : 1 + v11 * u00 ≠ 0 := by rwa [mul_comm]
    have r11' : 1 + v21 * u01 ≠ 0 := by rwa [mul_comm]
    field_simp [d00', r11']; dsimp [N]; ring

/-- First-order generator `nlsSym2` satisfies the linearized determining equation on every
regular solution of `nlsQuad α β` (eq. (45)). -/
theorem nls_sym2_isSymmetry (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (hreg : IsNLSRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (nlsQuad α β) (quadSlice u n m) p q).mulVec
        ((nlsSym2.shift p.1 q.1).eval u (n, m))) = 0 := by
  have hL := nls_sym2_left_two_terms α β hD hu hreg n m
  have hR := nls_sym2_right_two_terms α β hD hu hreg n m
  ext i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, JetFn.shift_zero, Pi.zero_apply]
  have hL_i := congrFun hL i
  have hR_i := congrFun hR i
  simp only [Pi.add_apply] at hL_i hR_i ⊢
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hL_i hR_i ⊢
      rw [congrArg₂ (· + ·) hL_i hR_i]
      ring

/-- Extended master symmetry generator `(nlsMasterSym, 1)` satisfies the extended determining
equation $\sum_{p,q} \mathrm{Q}_{(p,q)} \mathcal{S}^p \mathcal{T}^q(\boldsymbol{M}) +
\partial_\alpha \boldsymbol{Q} = \boldsymbol{0}$ on regular solutions (eq. (46)). -/
theorem nls_masterSym_isExtendedSymmetry (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (hreg : IsNLSRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (nlsQuad α β) (quadSlice u n m) p q).mulVec
        ((nlsMasterSym.shift p.1 q.1).eval u (n, m))) +
      (1 : ℝ) • (fun i ↦ deriv (fun a ↦ nlsQuad a β (quadSlice u n m) i) α) = 0 := by
  have hsym := nls_sym2_isSymmetry α β hD hu hreg n m
  have hR := nls_sym2_right_two_terms α β hD hu hreg n m
  have hderiv : ∀ i : Fin 2, deriv (fun a ↦ nlsQuad a β (quadSlice u n m) i) α =
      ![-u (n, m) 0 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1),
        u (n + 1, m + 1) 1 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1)] i := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, nlsQuad_zero, quadSlice_apply, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, add_zero, Matrix.cons_val_zero]
      let c := u (n, m) 0 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1)
      have hd : HasDerivAt (fun a : ℝ ↦
          u (n + 1, m) 0 - u (n, m + 1) 0 - (a - β) * c) (-c) α := by
        have h1 : HasDerivAt (fun a : ℝ ↦ (a - β) * c) c α := by
          simpa using ((hasDerivAt_id α).sub_const β).mul_const c
        simpa using (hasDerivAt_const α (u (n + 1, m) 0 - u (n, m + 1) 0)).fun_sub h1
      convert hd.deriv using 2
      · ext a; dsimp [c]; ring
      · dsimp [c]; ring
    · simp only [Fin.mk_one, nlsQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      let c := u (n + 1, m + 1) 1 / (1 + u (n, m) 0 * u (n + 1, m + 1) 1)
      have hd : HasDerivAt (fun a : ℝ ↦
          u (n + 1, m) 1 - u (n, m + 1) 1 + (a - β) * c) c α := by
        have h1 : HasDerivAt (fun a : ℝ ↦ (a - β) * c) c α := by
          simpa using ((hasDerivAt_id α).sub_const β).mul_const c
        simpa using (hasDerivAt_const α (u (n + 1, m) 1 - u (n, m + 1) 1)).fun_add h1
      convert hd.deriv using 2
      · ext a; dsimp [c]; ring
  have hterm : ∀ (p q : Fin 2) (i : Fin 2),
      (quadJacobian (nlsQuad α β) (quadSlice u n m) p q).mulVec
        ((nlsMasterSym.shift p.1 q.1).eval u (n, m)) i =
      ((n : ℝ) + (p.1 : ℝ)) *
        (quadJacobian (nlsQuad α β) (quadSlice u n m) p q).mulVec
          ((nlsSym2.shift p.1 q.1).eval u (n, m)) i := by
    intro p q i
    have hv : (nlsMasterSym.shift p.1 q.1).eval u (n, m) =
        ((n : ℝ) + (p.1 : ℝ)) • (nlsSym2.shift p.1 q.1).eval u (n, m) := by
      rw [JetFn.eval_shift, JetFn.eval_shift]
      ext b
      fin_cases b <;>
        · simp only [Fin.zero_eta, Fin.mk_one, JetFn.eval_def, nlsMasterSym, nlsSym2,
            Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_natCast]
          ring
    rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ext i
  have hsym_i := congrFun hsym i
  have hR_i := congrFun hR i
  simp only [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    one_mul, hderiv, Pi.zero_apply] at hsym_i hR_i ⊢
  rw [hterm 0 0 i, hterm 0 1 i, hterm 1 0 i, hterm 1 1 i]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at hsym_i ⊢
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hsym_i hR_i ⊢
      linear_combination (n : ℝ) * hsym_i + hR_i

end SymmetriesAndLogConservationLaw

section LatticeTranspose

/-- Under lattice transposition $(n, m) \leftrightarrow (m, n)$, `nlsQuad α β` transforms into
`-nlsQuad β α` (Remark 3: invariance of the zero locus under $(u_{i,j}, v_{i,j}) \leftrightarrow
(u_{j,i}, v_{j,i})$ and $(\alpha, \beta) \leftrightarrow (\beta, \alpha)$). -/
theorem transposeQuad_nlsQuad (α β : ℝ) :
    transposeQuad (nlsQuad α β) = fun U i ↦ -nlsQuad β α U i := by
  ext U i
  fin_cases i
  · simp only [Fin.zero_eta, transposeQuad_apply, nlsQuad_zero]; ring
  · simp only [Fin.mk_one, transposeQuad_apply, nlsQuad_one]; ring

theorem transpose_nlsRegDomain :
    {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ nlsRegDomain} = nlsRegDomain := by
  ext U; simp [nlsRegDomain]

/-- Regularity along vertical $m$-lines requiring $1 + u_{n,m-1} v_{n,m+1} \neq 0$ for all
$(n, m) \in \mathbb{Z}^2$ (Remark 3). -/
def IsNLSRegularMLine (u : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ n m : ℤ, 1 + u (n, m - 1) 0 * u (n, m + 1) 1 ≠ 0

/-- First-order symmetry generator in the $m$-direction obtained by lattice transposition
$F_m^{(0)} = \frac{u_{0,-1}}{1 + u_{0,-1} v_{0,1}}$,
$F_m^{(1)} = \frac{-v_{0,1}}{1 + u_{0,-1} v_{0,1}}$ (Remark 3). -/
noncomputable def nlsSym2M : JetFn 2 (Fin 2 → ℝ) := transposeJet nlsSym2

/-- Deduction of the $m$-direction symmetry `nlsSym2M` of `nlsQuad α β` from the $n$-direction
symmetry `nlsSym2` of `nlsQuad β α` via lattice transposition (Remark 3). -/
theorem nls_sym2M_isSymmetry (α β : ℝ)
    {u : ℤ × ℤ → Fin 2 → ℝ} (hD : ∀ n m : ℤ, quadSlice u n m ∈ nlsRegDomain)
    (hu : IsQuadSolution (nlsQuad α β) u) (hreg_m : IsNLSRegularMLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian (nlsQuad α β) (quadSlice u n m) p q).mulVec
        ((nlsSym2M.shift p.1 q.1).eval u (n, m))) = 0 := by
  have hu_tr : IsQuadSolution (nlsQuad β α) (transposeGrid u) := by
    have htr : IsQuadSolution (transposeQuad (nlsQuad β α)) u := fun x y ↦ by
      rw [transposeQuad_nlsQuad β α]; ext i; simp [hu x y]
    simpa only [transposeGrid_transposeGrid] using
      (isQuadSolution_transposeQuad_iff (nlsQuad β α) (transposeGrid u)).mp htr
  have hD_tr : ∀ a b : ℤ, quadSlice (transposeGrid u) a b ∈ nlsRegDomain := fun a b ↦ by
    change quadSlice u b a ∈ {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ nlsRegDomain}
    rw [transpose_nlsRegDomain]; exact hD b a
  have hsym := nls_sym2_isSymmetry β α hD_tr hu_tr (fun a b ↦ hreg_m b a) m n
  have hJ : ∀ p q : Fin 2, quadJacobian (nlsQuad α β) (quadSlice u n m) p q =
      -quadJacobian (nlsQuad β α) (quadSlice (transposeGrid u) m n) q p := fun p q ↦ by
    have h1 := quadJacobian_transposeQuad (nlsQuad β α) (quadSlice u n m) p q
    have hjac : quadJacobian (transposeQuad (nlsQuad β α)) (quadSlice u n m) p q =
        -quadJacobian (nlsQuad α β) (quadSlice u n m) p q := by
      rw [transposeQuad_nlsQuad β α]
      have hdn : DifferentiableAt ℝ (fun U : QuadJet 2 ↦ fun i ↦ -nlsQuad α β U i)
          (quadSlice u n m) := (nlsQuad_differentiableAt α β (hD n m)).neg
      ext a b; simp only [Matrix.neg_apply]
      rw [quadJacobian_eq_deriv _ _ hdn,
        quadJacobian_eq_deriv _ _ (nlsQuad_differentiableAt α β (hD n m))]
      exact deriv.neg
    rw [hjac] at h1; exact neg_eq_iff_eq_neg.mp h1
  have hS : ∀ p q : Fin 2, (nlsSym2M.shift p.1 q.1).eval u (n, m) =
      (nlsSym2.shift q.1 p.1).eval (transposeGrid u) (m, n) := fun p q ↦ by
    simp only [nlsSym2M, JetFn.eval_shift]
    have htr := eval_transposeJet nlsSym2 (transposeGrid u) (n + p.1) (m + q.1)
    simp only [transposeGrid_transposeGrid] at htr
    rw [htr, add_comm (m : ℤ) q.1, add_comm (n : ℤ) p.1]
  simp only [hJ, hS, Matrix.neg_mulVec, Finset.sum_neg_distrib, neg_eq_zero]
  rw [Finset.sum_comm]; exact hsym

/-- Non-degenerate joint witness for `nls_sym2M_isSymmetry` ($\alpha < \beta$). -/
theorem nls_sym2M_nonvacuous {α β : ℝ} (hαβ : α < β) :
    ∃ u, (∀ n m, quadSlice u n m ∈ nlsRegDomain) ∧ IsQuadSolution (nlsQuad α β) u ∧
      IsNLSRegularMLine u ∧ u (0, 0) 0 = 1 := by
  refine ⟨transposeGrid (nlsSampleSol β α), fun n m ↦ ?_, ?_, fun n m ↦ ?_, by
    simp [transposeGrid_apply, nlsSampleSol]⟩
  · change quadSlice (nlsSampleSol β α) m n ∈
      {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ nlsRegDomain}
    rw [transpose_nlsRegDomain]; exact nlsSampleSol_mem_regDomain hαβ.ne' m n
  · have htr : IsQuadSolution (transposeQuad (nlsQuad α β)) (nlsSampleSol β α) := fun x y ↦ by
      rw [transposeQuad_nlsQuad]; ext i; simp [nlsSampleSol_isQuadSolution hαβ.ne' x y]
    exact (isQuadSolution_transposeQuad_iff (nlsQuad α β) (transposeGrid (nlsSampleSol β α))).mp
      (by simpa only [transposeGrid_transposeGrid] using htr)
  · simpa [transposeGrid_apply, JetFn.eval_def, nlsLogArgP, sub_eq_add_neg] using
      (nlsSampleSol_logArgs_pos hαβ m n).1.ne'

end LatticeTranspose

end Papers.arxiv_2209_00524

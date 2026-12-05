module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ghosh, "Non-hermitian Dirac
   Hamiltonian in the presence of local Fermi velocity", arXiv:2203.00939 (v1),
   https://arxiv.org/abs/2203.00939, DOI: https://doi.org/10.1142/S0217751X22502220. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00939.DiracEquation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-PT-Symmetric Linear LFV and Linear Scalar Potential Model (Section 4.2)

Formalization of Section 4.2 (`main.tex:296--397`, Eqs.
(4.19)--(4.37)) of Rahul Ghosh, "Non-hermitian Dirac Hamiltonian in the presence of local Fermi
velocity" (`arXiv:2203.00939v1`): model potentials, $\mathcal{PT}_3$-breaking vs. global
$\mathcal{PT}_0$ symmetry, scalar-mass constraints, the omitted coupling $\beta = \alpha \gamma$,
Nikiforov--Uvarov (NU) reduction, Rodrigues and Laguerre solutions, Dirac eigenspinor
verification, and refutation of the printed lower spinor formula. This module uses only standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00939.nonPtVf`, `Papers.arxiv_2203_00939.nonPtS`,
  `Papers.arxiv_2203_00939.nonPtW`, `Papers.arxiv_2203_00939.nonPtR`,
  `Papers.arxiv_2203_00939.nonPtV` (and complex-coordinate `nonPtVfZ`, `nonPtWZ`, `nonPtRZ`,
  `nonPtVZ`): model local Fermi velocity and potentials.
* `Papers.arxiv_2203_00939.nonPtModel_not_pt3_symmetric`,
  `Papers.arxiv_2203_00939.nonPtModel_pt0_symmetric`: failure of $\mathcal{PT}_3$-symmetry and
  global $\mathcal{PT}_0$-symmetry on all $C^1$ spinors.
* `Papers.arxiv_2203_00939.nonPtModel_scalar_constraint`,
  `Papers.arxiv_2203_00939.nonPtModel_scalar_ratio`,
  `Papers.arxiv_2203_00939.nonPtModel_scalar_mass_zero`: scalar-mass constraints.
* `Papers.arxiv_2203_00939.nonPtModel_f_eq_gamma_iff`,
  `Papers.arxiv_2203_00939.nonPtModel_f_ne_gamma_of_ne`: characterization and counterexample
  showing $f(z) = \gamma = 2V(z)$ requires $\beta = \alpha \gamma$.
* `Papers.arxiv_2203_00939.nonPt_decoupledODE_iff`,
  `Papers.arxiv_2203_00939.nonPtModel_sigmaBar_eq_iff`,
  `Papers.arxiv_2203_00939.nonPtModel_sigmaBar_eq_k_pm_iff`,
  `Papers.arxiv_2203_00939.nonPtEigenvalue`,
  `Papers.arxiv_2203_00939.nonPtModel_eigenvalue_iff`: NU reduction and real spectrum $E_n$.
* `Papers.arxiv_2203_00939.nonPtY1`, `Papers.arxiv_2203_00939.nonPtXi1Z`,
  `Papers.arxiv_2203_00939.nonPtXi1`, `Papers.arxiv_2203_00939.nonPtModel_y1_eq_genLaguerre`,
  `Papers.arxiv_2203_00939.nonPtModel_xi1_eq_rodrigues`,
  `Papers.arxiv_2203_00939.nonPtModel_xi1_eq_genLaguerre`,
  `Papers.arxiv_2203_00939.nonPtModel_xi1_solves_ode_z`: Rodrigues and Laguerre solutions.
* `Papers.arxiv_2203_00939.nonPtPsi1`, `Papers.arxiv_2203_00939.nonPtPsi2Repaired`,
  `Papers.arxiv_2203_00939.nonPtSpinorRepaired`,
  `Papers.arxiv_2203_00939.nonPtModel_spinorRepaired_solves_dirac`: repaired eigenspinors
  solving $H_D \Psi_n = E_n \Psi_n$ everywhere on $\mathbb{R}$.
* `Papers.arxiv_2203_00939.nonPtPsi2Literal`, `Papers.arxiv_2203_00939.nonPtSpinorLiteral`,
  `Papers.arxiv_2203_00939.nonPtModel_psi2_literal_ne_repaired_zero`,
  `Papers.arxiv_2203_00939.nonPtModel_psi2_literal_ne_repaired`,
  `Papers.arxiv_2203_00939.nonPtModel_spinorLiteral_not_solves_dirac`,
  `Papers.arxiv_2203_00939.nonPtModel_nonvacuity`: refutation of printed Eq. (4.37) and concrete
  non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2203.00939v1`, Section 4.2):
  - `main.tex:299--307` (Eqs. (4.19)--(4.21)): `nonPtVfZ`, `nonPtWZ`, `nonPtRZ`, `nonPtVf`,
    `nonPtS`, `nonPtW`, `nonPtR`, `nonPtV`, `nonPtVZ`, `nonPtV_eq_half_decoupledF`,
    `nonPtVZ_eq_half_decoupledFComplex`, `nonPtModel_not_pt3_symmetric`,
    `nonPtModel_pt0_symmetric`.
  - `main.tex:314--322` (Eqs. (4.22)--(4.23)): `nonPtModel_scalar_constraint`,
    `nonPtModel_scalar_ratio`, `nonPtModel_scalar_mass_zero`.
  - `main.tex:327` (Eq. (4.24)): `nonPtModel_f_eq_gamma_iff`, `nonPtModel_f_ne_gamma_of_ne`.
  - `main.tex:331--333` (Eq. (4.25)): `nonPtEpsSq`, `nonPt_decoupledODE_iff`.
  - `main.tex:339--354` (Eqs. (4.26)--(4.29)): `nonPtSigma`, `nonPtTauTilde`, `nonPtSigmaTilde`,
    `nonPtPi`, `nonPtModel_sigmaBar_eq_iff`, `nonPtModel_sigmaBar_eq_k_pm_iff`, `nonPtTau`,
    `nonPtModel_tau_eval`, `nonPtModel_tau_deriv`, `nonPtModel_tau_deriv_neg_iff`, `nonPtKPlus`.
  - `main.tex:359` (Eq. (4.30)): `nonPtEigenvalue`, `nonPtModel_eigenvalue_iff`.
  - `main.tex:365--367` (Eq. (4.31)): `nonPtDelta1`, `nonPtDelta2`, `nonPtDelta1_eq`,
    `nonPtDelta2_eq`, `nonPtTheta`, `nonPtRho`, `nonPtModel_theta_pearson_logDeriv`.
  - `main.tex:369` (Eq. (4.32)): `nonPtY1`, `nonPtModel_y1_eq_genLaguerre`.
  - `main.tex:373` (Eq. (4.33)): `nonPtXi1Z`, `nonPtModel_xi1_eq_rodrigues`.
  - `main.tex:377` (Eq. (4.34)): `nonPtModel_xi1_eq_genLaguerre`, `nonPtModel_xi1_solves_ode_z`.
  - `main.tex:383` (Eq. (4.35)): `nonPtXi1`, `nonPtXi1_eq_xi1Z`.
  - `main.tex:387` (Eq. (4.36)): `nonPtPsi1`.
  - `main.tex:391--395` (Eq. (4.37)): `nonPtPsi2Bracket`, `nonPtPsi2Literal`, `nonPtPsi2Repaired`,
    `nonPtSpinorRepaired`, `nonPtSpinorLiteral`, `nonPtModel_spinorRepaired_solves_dirac`,
    `nonPtModel_psi2_literal_ne_repaired_zero`, `nonPtModel_psi2_literal_ne_repaired`,
    `nonPtModel_spinorLiteral_not_solves_dirac`.

## Formalization Notes

* `main.tex:327` (Eq. (4.24)): Section 4.2 omits the coupling relation $\beta = \alpha \gamma$
  from the compiled problem setup, whereas $f(z) = \gamma = 2V(z)$ fails at $x = 0$ whenever
  $\alpha \neq 0$ and $\beta \neq \alpha \gamma$ (`nonPtModel_f_ne_gamma_of_ne`,
  `nonPtModel_f_eq_gamma_iff`).
* `main.tex:391--395` (Eq. (4.37)): printed $\psi_{2n}(x)$ contains an extra factor $n!$ and
  exponent $(\delta_1 - \gamma)/(2\gamma)$ instead of $(2\delta_1 - \gamma)/(2\gamma)$,
  failing the Dirac eigenvalue equation whenever $\alpha \neq 0$, $\gamma \neq 0$,
  $\beta = \alpha \gamma$, $A_n \neq 0$, and $2 \le n \vee \delta_1 \neq 0$
  (`nonPtModel_psi2_literal_ne_repaired`, `nonPtModel_spinorLiteral_not_solves_dirac`, repaired
  by `nonPtPsi2Repaired` and `nonPtModel_spinorRepaired_solves_dirac`).
-/

public section

namespace Papers.arxiv_2203_00939

open Complex Filter Polynomial
open scoped Nat Topology

/-! ### Section 4.2.1: Model Potentials and Local Fermi Velocity -/

/-- Real-coordinate linear local Fermi velocity $v_f(x) = 1 - i \gamma x$. -/
@[expose] def nonPtVf (γ x : ℝ) : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
theorem nonPtVf_def (γ x : ℝ) : nonPtVf γ x = 1 - I * (γ : ℂ) * (x : ℂ) := rfl
/-- Complex-coordinate linear local Fermi velocity $v_f(z) = 1 + \gamma z$ ($z = -ix$). -/
@[expose] def nonPtVfZ (γ : ℝ) (z : ℂ) : ℂ := 1 + (γ : ℂ) * z
theorem nonPtVfZ_def (γ : ℝ) (z : ℂ) : nonPtVfZ γ z = 1 + (γ : ℂ) * z := rfl
/-- Principal square root $s(x) = \sqrt{v_f(x)} = (1 - i \gamma x)^{1/2}$. -/
@[expose] noncomputable def nonPtS (γ x : ℝ) : ℂ := (1 - I * (γ : ℂ) * (x : ℂ)) ^ (1 / 2 : ℂ)
theorem nonPtS_def (γ x : ℝ) : nonPtS γ x = (1 - I * (γ : ℂ) * (x : ℂ)) ^ (1 / 2 : ℂ) := rfl
/-- Constant real pseudoscalar potential $W(x) = \alpha$. -/
@[expose] def nonPtW (α : ℝ) : ℝ → ℂ := fun _ ↦ (α : ℂ)
theorem nonPtW_def (α : ℝ) : nonPtW α = fun _ ↦ (α : ℂ) := rfl
/-- Complex-coordinate pseudoscalar potential $W(z) = \alpha$. -/
@[expose] def nonPtWZ (α : ℝ) : ℂ → ℂ := fun _ ↦ (α : ℂ)
theorem nonPtWZ_def (α : ℝ) : nonPtWZ α = fun _ ↦ (α : ℂ) := rfl
/-- Real-coordinate linear effective scalar-mass potential $R(x) = \beta x$. -/
@[expose] def nonPtR (β x : ℝ) : ℂ := (β : ℂ) * (x : ℂ)
theorem nonPtR_def (β x : ℝ) : nonPtR β x = (β : ℂ) * (x : ℂ) := rfl
/-- Complex-coordinate linear effective scalar-mass potential $R(z) = i \beta z$. -/
@[expose] def nonPtRZ (β : ℝ) (z : ℂ) : ℂ := I * (β : ℂ) * z
theorem nonPtRZ_def (β : ℝ) (z : ℂ) : nonPtRZ β z = I * (β : ℂ) * z := rfl
/-- Real-coordinate vector potential
$V(x) = \frac{(1 - i\gamma x)\beta}{2(\alpha - i\beta x)}$. -/
@[expose] noncomputable def nonPtV (α β γ x : ℝ) : ℂ :=
  (1 - I * (γ : ℂ) * (x : ℂ)) * (β : ℂ) / (2 * ((α : ℂ) - I * (β : ℂ) * (x : ℂ)))
theorem nonPtV_def (α β γ x : ℝ) : nonPtV α β γ x =
    (1 - I * (γ : ℂ) * (x : ℂ)) * (β : ℂ) / (2 * ((α : ℂ) - I * (β : ℂ) * (x : ℂ))) := rfl
/-- Complex-coordinate vector potential
$V(z) = \frac{(1 + \gamma z)\beta}{2(\alpha + \beta z)}$. -/
@[expose] noncomputable def nonPtVZ (α β γ : ℝ) (z : ℂ) : ℂ :=
  (1 + (γ : ℂ) * z) * (β : ℂ) / (2 * ((α : ℂ) + (β : ℂ) * z))
theorem nonPtVZ_def (α β γ : ℝ) (z : ℂ) :
    nonPtVZ α β γ z = (1 + (γ : ℂ) * z) * (β : ℂ) / (2 * ((α : ℂ) + (β : ℂ) * z)) := rfl
/-- Substitution $z = -i x$ takes the complex-coordinate Fermi velocity to `nonPtVf γ x`. -/
theorem nonPtVfZ_negI_mul (γ x : ℝ) : nonPtVfZ γ (-I * (x : ℂ)) = nonPtVf γ x := by
  rw [nonPtVfZ_def, nonPtVf_def]; ring
/-- Substitution $z = -i x$ takes the complex-coordinate scalar potential to `nonPtR β x`. -/
theorem nonPtRZ_negI_mul (β x : ℝ) : nonPtRZ β (-I * (x : ℂ)) = nonPtR β x := by
  rw [nonPtRZ_def, nonPtR_def]; ring_nf; simp [I_sq]
/-- Substitution $z = -i x$ takes the complex-coordinate vector potential to `nonPtV α β γ x`. -/
theorem nonPtVZ_negI_mul (α β γ x : ℝ) : nonPtVZ α β γ (-I * (x : ℂ)) = nonPtV α β γ x := by
  rw [nonPtVZ_def, nonPtV_def]; ring
/-- `nonPtVf γ x = 1 - i γ x` has real part `1 > 0` and lies in `Complex.slitPlane`. -/
theorem nonPtVf_mem_slitPlane (γ x : ℝ) : nonPtVf γ x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; simp [nonPtVf_def]
/-- The linear local Fermi velocity `nonPtVf γ x` is everywhere nonzero on $\mathbb{R}$. -/
theorem nonPtVf_ne_zero (γ x : ℝ) : nonPtVf γ x ≠ 0 :=
  Complex.slitPlane_ne_zero (nonPtVf_mem_slitPlane γ x)
/-- Squaring the principal square-root velocity `nonPtS γ x` recovers `nonPtVf γ x`. -/
theorem nonPtS_sq (γ x : ℝ) : nonPtS γ x ^ 2 = nonPtVf γ x := by
  rw [nonPtS_def, ← nonPtVf_def, sq, ← Complex.cpow_add _ _ (nonPtVf_ne_zero γ x)]; norm_num
/-- The square-root velocity `nonPtS γ x` is everywhere nonzero on $\mathbb{R}$. -/
theorem nonPtS_ne_zero (γ x : ℝ) : nonPtS γ x ≠ 0 := fun h ↦
  nonPtVf_ne_zero γ x (by rw [← nonPtS_sq γ x, h]; simp)
/-- Parity-time symmetry $s^*(-x) = s(x)$ of `nonPtS γ`. -/
theorem nonPtS_pt_sym (γ x : ℝ) : star (nonPtS γ (-x)) = nonPtS γ x := by
  have hc := (Complex.cpow_conj (nonPtVf γ x) (1 / 2 : ℂ)
    (Complex.slitPlane_arg_ne_pi (nonPtVf_mem_slitPlane γ x))).symm
  rw [show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp only [one_div, map_inv₀, map_ofNat],
    show starRingEnd ℂ (nonPtVf γ x) = nonPtVf γ (-x) by simp [nonPtVf_def]] at hc
  simpa [Complex.star_def, nonPtS_def, nonPtVf_def] using hc
private lemma hasDerivAt_ofReal_c (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x :=
  Complex.ofRealCLM.hasDerivAt
private lemma hasDerivAt_nonPtVf (γ x : ℝ) : HasDerivAt (nonPtVf γ) (-I * (γ : ℂ)) x := by
  convert (hasDerivAt_const x (1 : ℂ)).fun_sub
    ((hasDerivAt_ofReal_c x).const_mul (I * (γ : ℂ))) using 1 <;> [ext; ring]
  simp [nonPtVf_def, mul_assoc]
/-- Pointwise derivative of `nonPtS γ` on `ℝ`. -/
theorem hasDerivAt_nonPtS (γ x : ℝ) :
    HasDerivAt (nonPtS γ) (-I * (γ : ℂ) / (2 * nonPtS γ x)) x := by
  refine ((((hasDerivAt_id (nonPtVf γ x)).cpow_const (c := 1 / 2) (nonPtVf_mem_slitPlane γ
    x)).scomp x (hasDerivAt_nonPtVf γ x)).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t ↦ by simp [nonPtS_def, nonPtVf_def])).congr_deriv ?_
  rw [id_eq, smul_eq_mul, mul_one, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num,
    Complex.cpow_neg, nonPtVf_def, ← nonPtS_def]; field_simp [nonPtS_ne_zero γ x]
/-- Real differentiability of `nonPtS γ` at every point $x \in \mathbb{R}$. -/
theorem differentiableAt_nonPtS (γ x : ℝ) : DifferentiableAt ℝ (nonPtS γ) x :=
  (hasDerivAt_nonPtS γ x).differentiableAt
/-- Along `ℝ`, $V(x) = f(x) / 2$ identically in $(\alpha, \beta, \gamma, x)$. -/
theorem nonPtV_eq_half_decoupledF (α β γ x : ℝ) :
    nonPtV α β γ x = decoupledF (nonPtS γ) (nonPtR β) (nonPtW α) x / 2 := by
  have hR' : deriv (nonPtR β) x = (β : ℂ) := by
    rw [show nonPtR β = fun t : ℝ ↦ (β : ℂ) * (t : ℂ) from funext (nonPtR_def β)]
    simpa using ((hasDerivAt_ofReal_c x).const_mul (β : ℂ)).deriv
  rw [decoupledF_def, nonPtS_sq, nonPtVf_def, show deriv (nonPtW α) x = 0 by simp [nonPtW_def],
    hR', nonPtW_def, nonPtR_def, nonPtV_def]; simp only [← mul_assoc]
  by_cases h : (α : ℂ) - I * (β : ℂ) * (x : ℂ) = 0
  · simp [h]
  · have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    field_simp [h]
    ring_nf
    simp [I_sq, hI3]
    ring
/-- In complex coordinates, $V(z) = f(z) / 2$ identically in $(\alpha, \beta, \gamma, z)$. -/
theorem nonPtVZ_eq_half_decoupledFComplex (α β γ : ℝ) (z : ℂ) :
    nonPtVZ α β γ z = decoupledFComplex (nonPtVfZ γ) (nonPtRZ β) (nonPtWZ α) z / 2 := by
  have hR' : deriv (nonPtRZ β) z = I * (β : ℂ) := by
    rw [show nonPtRZ β = fun w : ℂ ↦ I * (β : ℂ) * w from funext (nonPtRZ_def β)]; simp
  rw [decoupledFComplex_def, nonPtVfZ_def, show deriv (nonPtWZ α) z = 0 by simp [nonPtWZ_def],
    hR', nonPtWZ_def, nonPtRZ_def, nonPtVZ_def]; simp only [← mul_assoc]
  rw [show 0 - I * I * (β : ℂ) = (β : ℂ) by linear_combination -(β : ℂ) * I_sq, show (α : ℂ) -
    I * I * (β : ℂ) * z = (α : ℂ) + (β : ℂ) * z by linear_combination -((β : ℂ) * z) * I_sq]
  by_cases h : (α : ℂ) + (β : ℂ) * z = 0 <;> [simp [h]; field_simp [h]]

/-! ### Section 4.2.2: PT-Symmetry Analysis and Scalar-Mass Constraint -/

private lemma star_nonPtV_neg (α β γ x : ℝ) : star (nonPtV α β γ (-x)) = nonPtV α β γ x := by
  simp only [nonPtV_def, Complex.star_def, map_div₀, map_mul, map_sub, map_one, Complex.conj_I,
    map_neg, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]; ring_nf
/-- Under $\mathcal{PT}_3 \Psi(x) = \sigma_3 \overline{\Psi(-x)}$, $[H_D, \mathcal{PT}_3] \neq 0$
whenever $\alpha \neq 0$ or $(\beta \neq 0 \wedge x \neq 0)$. -/
theorem nonPtModel_not_pt3_symmetric {α β γ x : ℝ} (h : α ≠ 0 ∨ (β ≠ 0 ∧ x ≠ 0)) :
    ¬ (∀ Ψ : ℝ → (Fin 2 → ℂ), DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) →
      DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) → pt3Transform (diracHamiltonian (nonPtS γ)
        (nonPtR β) (nonPtW α) (nonPtV α β γ) Ψ) x = diracHamiltonian (nonPtS γ) (nonPtR β)
          (nonPtW α) (nonPtV α β γ) (pt3Transform Ψ) x) := by
  rw [diracHamiltonian_pt3_comm_iff x (nonPtS_pt_sym γ) (differentiableAt_nonPtS γ (-x))]
  rintro ⟨_, hR, hW⟩
  simp only [nonPtW_def, nonPtR_def, Complex.star_def, map_mul, Complex.ofReal_neg, map_neg,
    Complex.conj_ofReal] at hR hW
  rcases h with hα | ⟨hβ, hx⟩
  · exact hα (Complex.ofReal_eq_zero.mp (by linear_combination hW / 2))
  · exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp
      (by push_cast; linear_combination -hR / 2))).elim hβ hx
/-- Under $\mathcal{PT}_0 \Psi(x) = \overline{\Psi(-x)}$, $[H_D, \mathcal{PT}_0] = 0$ holds
globally on all $C^1$ spinors for all real $(\alpha, \beta, \gamma)$. -/
theorem nonPtModel_pt0_symmetric (α β γ x : ℝ) :
    ∀ Ψ : ℝ → (Fin 2 → ℂ), DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) →
      DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) → pt0Transform (diracHamiltonian (nonPtS γ)
        (nonPtR β) (nonPtW α) (nonPtV α β γ) Ψ) x = diracHamiltonian (nonPtS γ) (nonPtR β)
          (nonPtW α) (nonPtV α β γ) (pt0Transform Ψ) x := by
  rw [diracHamiltonian_pt0_comm_iff x (nonPtS_pt_sym γ) (differentiableAt_nonPtS γ (-x))]
  exact ⟨star_nonPtV_neg α β γ x, by simp [nonPtW_def], by simp [nonPtR_def]⟩
/-- Real and imaginary scalar-mass constraints for $S = S_R + i S_I$ in the linear LFV
model. -/
theorem nonPtModel_scalar_constraint (S_R S_I m : ℝ → ℝ) (β γ x : ℝ) :
    diracEffectiveScalar (fun t ↦ (S_R t : ℂ) + I * (S_I t : ℂ)) (fun t ↦ (m t : ℂ))
        (nonPtVf γ) x = nonPtR β x ↔
      S_R x = β * x - (1 - γ ^ 2 * x ^ 2) * m x ∧ S_I x = 2 * γ * x * m x := by
  have heq : (S_R x : ℂ) + I * (S_I x : ℂ) + (m x : ℂ) * (1 - I * (γ : ℂ) * (x : ℂ)) ^ 2 =
      ((S_R x + (1 - γ ^ 2 * x ^ 2) * m x : ℝ) : ℂ) +
        I * ((S_I x - 2 * γ * x * m x : ℝ) : ℂ) := by push_cast; ring_nf; simp [I_sq]; ring
  rw [diracEffectiveScalar_def, nonPtVf_def, nonPtR_def, heq, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    one_mul]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Elimination of the mass function $m(x)$ from the scalar-mass constraint when
$\gamma x \neq 0$. -/
theorem nonPtModel_scalar_ratio {S_R S_I m : ℝ → ℝ} {β γ x : ℝ}
    (h : diracEffectiveScalar (fun t ↦ (S_R t : ℂ) + I * (S_I t : ℂ)) (fun t ↦ (m t : ℂ))
      (nonPtVf γ) x = nonPtR β x) (hgx : γ * x ≠ 0) :
    S_R x = β * x + (γ ^ 2 * x ^ 2 - 1) / (2 * γ * x) * S_I x := by
  rcases (nonPtModel_scalar_constraint S_R S_I m β γ x).mp h with ⟨hR, hI⟩
  rw [hR, hI]; field_simp [left_ne_zero_of_mul hgx, right_ne_zero_of_mul hgx]; ring
/-- Massless scalar specialization: $m(x) = 0$ forces $S_I(x) = 0$ and $S_R(x) = \beta x$. -/
theorem nonPtModel_scalar_mass_zero {S_R S_I m : ℝ → ℝ} {β γ x : ℝ}
    (h : diracEffectiveScalar (fun t ↦ (S_R t : ℂ) + I * (S_I t : ℂ)) (fun t ↦ (m t : ℂ))
      (nonPtVf γ) x = nonPtR β x) (hm : m x = 0) : S_I x = 0 ∧ S_R x = β * x := by
  rcases (nonPtModel_scalar_constraint S_R S_I m β γ x).mp h with ⟨hR, hI⟩
  rw [hm, mul_zero] at hR hI; rw [sub_zero] at hR; exact ⟨hI, hR⟩

/-! ### Section 4.2.3: Omitted Coupling $\beta = \alpha \gamma$ and NU Reduction -/

/-- For $\alpha \neq 0$, the vector potential equals $\gamma / 2$ identically iff
$\beta = \alpha \gamma$. -/
theorem nonPtModel_f_eq_gamma_iff {α : ℝ} (hα : α ≠ 0) (β γ : ℝ) :
    (∀ x : ℝ, nonPtV α β γ x = (γ : ℂ) / 2) ↔ β = α * γ := by
  have hαc := Complex.ofReal_ne_zero.mpr hα; refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have h0 := h 0; simp only [nonPtV_def, Complex.ofReal_zero, mul_zero, sub_zero, one_mul] at h0
    field_simp [hαc] at h0; exact_mod_cast h0
  · rw [h, nonPtV_def]; push_cast; rw [show (α : ℂ) - I * ((α : ℂ) * (γ : ℂ)) * (x : ℂ) =
      (α : ℂ) * nonPtVf γ x by rw [nonPtVf_def]; ring, ← nonPtVf_def]
    field_simp [hαc, nonPtVf_ne_zero γ x]
/-- Counterexample at $x = 0$ showing $V(0) \neq \gamma/2$ and $f(0) \neq \gamma$ whenever
$\alpha \neq 0$ and $\beta \neq \alpha \gamma$. -/
theorem nonPtModel_f_ne_gamma_of_ne {α β γ : ℝ} (hα : α ≠ 0) (hne : β ≠ α * γ) :
    nonPtV α β γ 0 ≠ (γ : ℂ) / 2 ∧
      decoupledF (nonPtS γ) (nonPtR β) (nonPtW α) 0 ≠ (γ : ℂ) := by
  have hV : nonPtV α β γ 0 ≠ (γ : ℂ) / 2 := fun h0 ↦ hne (by
    simp only [nonPtV_def, Complex.ofReal_zero, mul_zero, sub_zero, one_mul] at h0
    field_simp [Complex.ofReal_ne_zero.mpr hα] at h0; exact_mod_cast h0)
  exact ⟨hV, fun hf ↦ hV (by rw [nonPtV_eq_half_decoupledF, hf])⟩

/-- Spectral parameter $\epsilon^2 = \alpha^2 + \gamma^2 / 4 - E^2$ of the decoupled ODE. -/
@[expose] noncomputable def nonPtEpsSq (α γ : ℝ) (E : ℂ) : ℂ :=
  (α : ℂ) ^ 2 + (γ : ℂ) ^ 2 / 4 - E ^ 2
theorem nonPtEpsSq_def (α γ : ℝ) (E : ℂ) :
    nonPtEpsSq α γ E = (α : ℂ) ^ 2 + (γ : ℂ) ^ 2 / 4 - E ^ 2 := rfl
/-- Nikiforov--Uvarov polynomial $\sigma(z) = 1 + \gamma z$. -/
@[expose] noncomputable def nonPtSigma (γ : ℝ) : ℂ[X] := 1 + C (γ : ℂ) * X
theorem nonPtSigma_def (γ : ℝ) : nonPtSigma γ = 1 + C (γ : ℂ) * X := rfl
/-- Nikiforov--Uvarov polynomial $\tilde{\tau}(z) = 2\gamma$. -/
@[expose] noncomputable def nonPtTauTilde (γ : ℝ) : ℂ[X] := C (2 * (γ : ℂ))
theorem nonPtTauTilde_def (γ : ℝ) : nonPtTauTilde γ = C (2 * (γ : ℂ)) := rfl
/-- Nikiforov--Uvarov polynomial $\tilde{\sigma}(z) = -\beta^2 z^2 + \epsilon^2$. -/
@[expose] noncomputable def nonPtSigmaTilde (α β γ : ℝ) (E : ℂ) : ℂ[X] :=
  -C ((β : ℂ) ^ 2) * X ^ 2 + C (nonPtEpsSq α γ E)
theorem nonPtSigmaTilde_def (α β γ : ℝ) (E : ℂ) :
    nonPtSigmaTilde α β γ E = -C ((β : ℂ) ^ 2) * X ^ 2 + C (nonPtEpsSq α γ E) := rfl

private lemma nonPtFZ_eventuallyEq_const {α β γ : ℝ} (hα : α ≠ 0) (hβ : β = α * γ) {z : ℂ}
    (hz : 1 + (γ : ℂ) * z ≠ 0) :
    decoupledFComplex (nonPtVfZ γ) (nonPtRZ β) (nonPtWZ α) =ᶠ[𝓝 z] fun _ ↦ (γ : ℂ) := by
  filter_upwards [(isOpen_ne.preimage (by fun_prop : Continuous fun w : ℂ ↦ 1 + (γ : ℂ) *
    w)).mem_nhds hz] with w (hw : 1 + (γ : ℂ) * w ≠ 0)
  have hf2 := nonPtVZ_eq_half_decoupledFComplex α β γ w
  rw [nonPtVZ_def, show (β : ℂ) = (α : ℂ) * (γ : ℂ) from mod_cast hβ] at hf2
  rw [show (α : ℂ) + (α : ℂ) * (γ : ℂ) * w = (α : ℂ) * (1 + (γ : ℂ) * w) by ring] at hf2
  field_simp [Complex.ofReal_ne_zero.mpr hα, hw] at hf2
  exact hf2.symm
private lemma nonPtVZ_eventuallyEq_const {α β γ : ℝ} (hα : α ≠ 0) (hβ : β = α * γ)
    {z : ℂ} (hz : 1 + (γ : ℂ) * z ≠ 0) : nonPtVZ α β γ =ᶠ[𝓝 z] fun _ ↦ (γ : ℂ) / 2 :=
  (nonPtFZ_eventuallyEq_const hα hβ hz).mono fun w hw ↦ by
    rw [nonPtVZ_eq_half_decoupledFComplex, hw]

/-- Under $\beta = \alpha \gamma$ ($\alpha \neq 0$), the complex-coordinate decoupled
second-order ODE reduces away from $1 + \gamma z = 0$ to the Nikiforov--Uvarov form with
$\tilde{\tau} = 2\gamma$. -/
theorem nonPt_decoupledODE_iff {α β γ : ℝ} (hα : α ≠ 0) (hβ : β = α * γ) {E : ℂ}
    {ξz : ℂ → ℂ} {z : ℂ} (hz : 1 + (γ : ℂ) * z ≠ 0) :
    let vfz := nonPtVfZ γ; let Rz := nonPtRZ β; let Wz := nonPtWZ α
    let Vz := nonPtVZ α β γ; let fz := decoupledFComplex vfz Rz Wz
    (iteratedDeriv 2 ξz z + ((deriv vfz z + fz z) / vfz z) * deriv ξz z +
      ((Wz z ^ 2 + Rz z ^ 2 - Vz z ^ 2 + Vz z * fz z - vfz z * (deriv Vz z - deriv fz z) -
        E ^ 2 - E * (fz z - 2 * Vz z)) / vfz z ^ 2) * ξz z = 0) ↔
    (iteratedDeriv 2 ξz z + (2 * (γ : ℂ) / (1 + (γ : ℂ) * z)) * deriv ξz z +
      ((nonPtEpsSq α γ E - (β : ℂ) ^ 2 * z ^ 2) / (1 + (γ : ℂ) * z) ^ 2) * ξz z = 0) := by
  intro vfz Rz Wz Vz fz
  have hf := nonPtFZ_eventuallyEq_const hα hβ hz; have hV := nonPtVZ_eventuallyEq_const hα hβ hz
  have hvfz' : deriv vfz z = (γ : ℂ) := by
    rw [show vfz = fun w : ℂ ↦ 1 + (γ : ℂ) * w from funext (nonPtVfZ_def γ)]
    simp
  have hf' : deriv (decoupledFComplex vfz Rz Wz) z = 0 := by simpa using hf.deriv_eq
  have hV' : deriv (nonPtVZ α β γ) z = 0 := by simpa using hV.deriv_eq
  have hRz2 : Rz z ^ 2 = -((β : ℂ) ^ 2 * z ^ 2) := by
    simp only [Rz, nonPtRZ_def]; ring_nf; simp [I_sq]
  dsimp only [fz, Vz]
  rw [hvfz', hf.self_of_nhds, hV.self_of_nhds, hf', hV', hRz2]
  simp only [vfz, nonPtVfZ_def, Wz, nonPtWZ_def, nonPtEpsSq_def]
  constructor <;> intro h <;> linear_combination h

/-- Nikiforov--Uvarov polynomial $\pi(z) = -\beta z - \frac{k}{2\alpha} - \frac{\gamma}{2}$. -/
@[expose] noncomputable def nonPtPi (α β γ : ℝ) (k : ℂ) : ℂ[X] :=
  -C (β : ℂ) * X - C (k / (2 * (α : ℂ)) + (γ : ℂ) / 2)
theorem nonPtPi_def (α β γ : ℝ) (k : ℂ) :
    nonPtPi α β γ k = -C (β : ℂ) * X - C (k / (2 * (α : ℂ)) + (γ : ℂ) / 2) := rfl

/-- Under $\beta = \alpha \gamma$ ($\alpha \neq 0$), the polynomial factorization
$\bar{\sigma} = (k - \beta)\sigma$ holds iff $(k - 2\alpha^2)^2 = (2\alpha E)^2$. -/
theorem nonPtModel_sigmaBar_eq_iff {α β γ : ℝ} (hα : α ≠ 0) (hβ : β = α * γ) (E k : ℂ) :
    nikiforovUvarovSigmaBar (nonPtSigma γ) (nonPtTauTilde γ) (nonPtSigmaTilde α β γ E)
        (nonPtPi α β γ k) = C (k - (β : ℂ)) * nonPtSigma γ ↔
      (k - 2 * (α : ℂ) ^ 2) ^ 2 = (2 * (α : ℂ) * E) ^ 2 := by
  have hαc := Complex.ofReal_ne_zero.mpr hα
  have hβc : (β : ℂ) = (α : ℂ) * (γ : ℂ) := mod_cast hβ
  have hd1 : (1 + C (γ : ℂ) * X).derivative = C (γ : ℂ) := by simp
  have hd2 : (-C (β : ℂ) * X - C (k / (2 * (α : ℂ)) + (γ : ℂ) / 2)).derivative =
      -C (β : ℂ) := by simp
  rw [nikiforovUvarov_sigmaBar_eq_iff, nonPtSigma_def, nonPtTauTilde_def, nonPtSigmaTilde_def,
    nonPtPi_def, nonPtEpsSq_def, hd1, hd2]
  let r := k / (2 * (α : ℂ)); let g := (γ : ℂ) / 2
  have hk : k = 2 * (α : ℂ) * r := by dsimp only [r]; field_simp [hαc]
  have hg : (γ : ℂ) = 2 * g := by dsimp only [g]; ring
  have hpoly : (-C (β : ℂ) * X - C (r + g)) ^ 2 - (C (2 * g) - C (2 * (2 * g))) *
        (-C (β : ℂ) * X - C (r + g)) +
      (-C ((β : ℂ) ^ 2) * X ^ 2 + C ((α : ℂ) ^ 2 + (2 * g) ^ 2 / 4 - E ^ 2)) -
      (C (2 * (α : ℂ) * r - (β : ℂ)) - -C (β : ℂ)) * (1 + C (2 * g) * X) =
      C (((k - 2 * (α : ℂ) ^ 2) ^ 2 - (2 * (α : ℂ) * E) ^ 2) / (4 * (α : ℂ) ^ 2)) := by
    rw [hβc, hg, show (2 * g) ^ 2 / 4 = g ^ 2 by ring,
      show ((k - 2 * (α : ℂ) ^ 2) ^ 2 - (2 * (α : ℂ) * E) ^ 2) / (4 * (α : ℂ) ^ 2) =
        r ^ 2 + (α : ℂ) ^ 2 - E ^ 2 - 2 * (α : ℂ) * r by rw [hk]; field_simp [hαc]; ring]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [show k / (2 * (α : ℂ)) = r from rfl, show (γ : ℂ) / 2 = g from rfl, hk, hg, hpoly,
    C_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp [mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hαc), ← hk]

/-- Explicit $k_\pm = 2\alpha^2 \pm 2\alpha E$ characterization for
$\bar{\sigma} = (k - \beta)\sigma$. -/
theorem nonPtModel_sigmaBar_eq_k_pm_iff {α β γ : ℝ} (hα : α ≠ 0) (hβ : β = α * γ) (E k : ℂ) :
    nikiforovUvarovSigmaBar (nonPtSigma γ) (nonPtTauTilde γ) (nonPtSigmaTilde α β γ E)
        (nonPtPi α β γ k) = C (k - (β : ℂ)) * nonPtSigma γ ↔
      k = 2 * (α : ℂ) ^ 2 + 2 * (α : ℂ) * E ∨ k = 2 * (α : ℂ) ^ 2 - 2 * (α : ℂ) * E := by
  rw [nonPtModel_sigmaBar_eq_iff hα hβ E k, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linear_combination h

/-- Nikiforov--Uvarov polynomial $\tau(z) = \tilde{\tau}(z) + 2\pi(z)$. -/
@[expose] noncomputable def nonPtTau (α β γ : ℝ) (k : ℂ) : ℂ[X] :=
  nikiforovUvarovTau (nonPtTauTilde γ) (nonPtPi α β γ k)
theorem nonPtTau_def (α β γ : ℝ) (k : ℂ) :
    nonPtTau α β γ k = nikiforovUvarovTau (nonPtTauTilde γ) (nonPtPi α β γ k) := rfl
/-- Pointwise evaluation formula $\tau(z) = -2\beta z - k / \alpha + \gamma$. -/
theorem nonPtModel_tau_eval (α β γ : ℝ) (k z : ℂ) :
    (nonPtTau α β γ k).eval z = -2 * (β : ℂ) * z - k / (α : ℂ) + (γ : ℂ) := by
  rw [nonPtTau_def, nikiforovUvarovTau_def, nonPtTauTilde_def, nonPtPi_def]
  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_ofNat]; ring
/-- Constant derivative $\tau'(z) = -2\beta$ of the Nikiforov--Uvarov polynomial $\tau$. -/
theorem nonPtModel_tau_deriv (α β γ : ℝ) (k : ℂ) :
    (nonPtTau α β γ k).derivative = C (-2 * (β : ℂ)) := by
  rw [nonPtTau_def, nikiforovUvarovTau_def, nonPtTauTilde_def, nonPtPi_def, ← map_ofNat C 2]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_neg, derivative_C,
    derivative_X, mul_one, zero_add, zero_mul, sub_zero, neg_zero]
  rw [← C_neg, ← C_mul]; congr 1; ring
/-- Sign criterion $-2\beta < 0 \iff 0 < \beta$ for a negative derivative of $\tau$. -/
theorem nonPtModel_tau_deriv_neg_iff (β : ℝ) : -2 * β < 0 ↔ 0 < β :=
  ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Selected Nikiforov--Uvarov root $k_+ = 2\alpha^2 + 2\alpha E$. -/
@[expose] noncomputable def nonPtKPlus (α : ℝ) (E : ℂ) : ℂ := 2 * (α : ℂ) ^ 2 + 2 * (α : ℂ) * E
theorem nonPtKPlus_def (α : ℝ) (E : ℂ) :
    nonPtKPlus α E = 2 * (α : ℂ) ^ 2 + 2 * (α : ℂ) * E := rfl
/-- Real energy eigenvalues $E_n = (n + \frac{1}{2})\gamma - \alpha$ of the shifted oscillator
spectrum. -/
@[expose] noncomputable def nonPtEigenvalue (n : ℕ) (α γ : ℝ) : ℝ := ((n : ℝ) + 1 / 2) * γ - α
theorem nonPtEigenvalue_def (n : ℕ) (α γ : ℝ) :
    nonPtEigenvalue n α γ = ((n : ℝ) + 1 / 2) * γ - α := rfl

/-- Under $\beta = \alpha \gamma$ ($\alpha \neq 0$), the quantization condition
$k_+ - \beta = 2 n \beta$ holds iff $E = E_n = (n + 1/2)\gamma - \alpha$. -/
theorem nonPtModel_eigenvalue_iff (n : ℕ) {α β γ : ℝ} (hα : α ≠ 0) (hβ : β = α * γ) (E : ℂ) :
    nonPtKPlus α E - (β : ℂ) = 2 * (n : ℂ) * (β : ℂ) ↔ E = (nonPtEigenvalue n α γ : ℂ) := by
  have hαc := Complex.ofReal_ne_zero.mpr hα
  have hβc : (β : ℂ) = (α : ℂ) * (γ : ℂ) := mod_cast hβ
  rw [nonPtKPlus_def, nonPtEigenvalue_def, hβc]; push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  have h0 : 2 * (α : ℂ) * (E - (((n : ℂ) + 1 / 2) * (γ : ℂ) - (α : ℂ))) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hαc))

/-- Parameter
$\delta_1 = \alpha - \frac{k_+}{2\alpha} - \frac{\gamma}{2} = \alpha - (n+1)\gamma$. -/
@[expose] def nonPtDelta1 (n : ℕ) (α γ : ℝ) : ℝ := α - ((n : ℝ) + 1) * γ
theorem nonPtDelta1_def (n : ℕ) (α γ : ℝ) : nonPtDelta1 n α γ = α - ((n : ℝ) + 1) * γ := rfl
/-- Parameter $\delta_2 = 2\alpha - \frac{k_+}{\alpha} = 2\alpha - (2n+1)\gamma$. -/
@[expose] def nonPtDelta2 (n : ℕ) (α γ : ℝ) : ℝ := 2 * α - (2 * (n : ℝ) + 1) * γ
theorem nonPtDelta2_def (n : ℕ) (α γ : ℝ) :
    nonPtDelta2 n α γ = 2 * α - (2 * (n : ℝ) + 1) * γ := rfl
/-- Algebraic expression for $\delta_1$ in terms of $k_+$ at eigenvalue $E_n$. -/
theorem nonPtDelta1_eq {n : ℕ} {α γ : ℝ} (hα : α ≠ 0) : (nonPtDelta1 n α γ : ℂ) =
    (α : ℂ) - nonPtKPlus α (nonPtEigenvalue n α γ : ℂ) / (2 * (α : ℂ)) - (γ : ℂ) / 2 := by
  rw [nonPtDelta1_def, nonPtKPlus_def, nonPtEigenvalue_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα]; ring
/-- Algebraic expression for $\delta_2$ in terms of $k_+$ at eigenvalue $E_n$. -/
theorem nonPtDelta2_eq {n : ℕ} {α γ : ℝ} (hα : α ≠ 0) : (nonPtDelta2 n α γ : ℂ) =
    2 * (α : ℂ) - nonPtKPlus α (nonPtEigenvalue n α γ : ℂ) / (α : ℂ) := by
  rw [nonPtDelta2_def, nonPtKPlus_def, nonPtEigenvalue_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα]; ring

/-- Gauge factor $\theta(z) = e^{-\alpha z} (1 + \gamma z)^{\delta_1 / \gamma}$. -/
@[expose] noncomputable def nonPtTheta (n : ℕ) (α γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(α : ℂ) * z) * (1 + (γ : ℂ) * z) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ))
theorem nonPtTheta_def (n : ℕ) (α γ : ℝ) (z : ℂ) : nonPtTheta n α γ z =
    Complex.exp (-(α : ℂ) * z) * (1 + (γ : ℂ) * z) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) := rfl
/-- Weight function $\rho(z) = e^{-2\alpha z} (1 + \gamma z)^{\delta_2 / \gamma}$. -/
@[expose] noncomputable def nonPtRho (n : ℕ) (α γ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(2 * (α : ℂ)) * z) * (1 + (γ : ℂ) * z) ^ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ))
theorem nonPtRho_def (n : ℕ) (α γ : ℝ) (z : ℂ) : nonPtRho n α γ z = Complex.exp
    (-(2 * (α : ℂ)) * z) * (1 + (γ : ℂ) * z) ^ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) := rfl

private lemma hasDerivAt_exp_affine_pair {f : ℂ → ℂ} (a γ μ p : ℂ) (hγ : γ ≠ 0) {z : ℂ}
    (hz : 1 + γ * z ∈ Complex.slitPlane)
    (hf : f = fun w ↦ Complex.exp (-a * w) * (1 + γ * w) ^ (μ / γ))
    (hp : p = -a * (1 + γ * z) + μ) :
    HasDerivAt f (p / (1 + γ * z) * f z) z ∧ (1 + γ * z) * deriv f z = p * f z := by
  subst hf hp; have hne := Complex.slitPlane_ne_zero hz
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-a * w)) (-a * Complex.exp (-a * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-a)).cexp
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 + γ * w) γ z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_id z).const_mul γ)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-a * w) * (1 + γ * w) ^ (μ / γ))
      ((-a * (1 + γ * z) + μ) / (1 + γ * z) *
        (Complex.exp (-a * z) * (1 + γ * z) ^ (μ / γ))) z := by
    refine (h1.fun_mul (h2.cpow_const hz)).congr_deriv ?_
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
    linear_combination
      (-a * Complex.exp (-a * z) * (1 + γ * z) ^ (μ / γ)) * (div_self hne).symm +
        (Complex.exp (-a * z) * (1 + γ * z) ^ (μ / γ) * μ / (1 + γ * z)) * div_self hγ
  dsimp only
  exact ⟨hd, by rw [hd.deriv]; field_simp [hne]⟩

/-- Logarithmic derivative identities $\sigma \theta' = \pi \theta$ and
$\sigma \rho' = (\tau - \sigma') \rho$ on $1 + \gamma z \in \mathrm{slitPlane}$. -/
theorem nonPtModel_theta_pearson_logDeriv {n : ℕ} {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hβ : β = α * γ) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    let k := nonPtKPlus α (nonPtEigenvalue n α γ : ℂ)
    HasDerivAt (nonPtTheta n α γ)
        ((nonPtPi α β γ k).eval z / (nonPtSigma γ).eval z * nonPtTheta n α γ z) z ∧
      (nonPtSigma γ).eval z * deriv (nonPtTheta n α γ) z =
        (nonPtPi α β γ k).eval z * nonPtTheta n α γ z ∧
      HasDerivAt (nonPtRho n α γ)
          (((nonPtTau α β γ k).eval z - (nonPtSigma γ).derivative.eval z) /
          (nonPtSigma γ).eval z * nonPtRho n α γ z) z ∧
      (nonPtSigma γ).eval z * deriv (nonPtRho n α γ) z =
        ((nonPtTau α β γ k).eval z - (nonPtSigma γ).derivative.eval z) * nonPtRho n α γ z := by
  intro k; have hγc := Complex.ofReal_ne_zero.mpr hγ
  have hβc : (β : ℂ) = (α : ℂ) * (γ : ℂ) := mod_cast hβ
  have hθ := hasDerivAt_exp_affine_pair (α : ℂ) (γ : ℂ) (nonPtDelta1 n α γ : ℂ)
    ((nonPtPi α β γ k).eval z) hγc hz (funext (nonPtTheta_def n α γ)) (by
      rw [nonPtPi_def, nonPtDelta1_eq hα]; simp only [eval_sub, eval_mul, eval_neg, eval_C,
        eval_X, k]; rw [hβc]; ring)
  have hρ := hasDerivAt_exp_affine_pair (2 * (α : ℂ)) (γ : ℂ) (nonPtDelta2 n α γ : ℂ)
    ((nonPtTau α β γ k).eval z - (nonPtSigma γ).derivative.eval z) hγc hz
    (funext (nonPtRho_def n α γ)) (by
      rw [nonPtModel_tau_eval, show (nonPtSigma γ).derivative.eval z = (γ : ℂ) by
        simp [nonPtSigma_def], nonPtDelta2_eq hα]; dsimp only [k]; rw [hβc]; ring)
  rw [← show (nonPtSigma γ).eval z = 1 + (γ : ℂ) * z by simp [nonPtSigma_def]] at hθ hρ
  exact ⟨hθ.1, hθ.2, hρ.1, hρ.2⟩

/-! ### Section 4.2.4: Rodrigues Formula, Laguerre Solution, Dirac Verification, and Eq. (4.37) -/

/-- Complex-coordinate Rodrigues solution $y_{1n}(z)$. -/
@[expose] noncomputable def nonPtY1 (n : ℕ) (α γ : ℝ) (A_n z : ℂ) : ℂ := A_n * (1 + (γ : ℂ) * z) ^
  (-(nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) * Complex.exp (2 * (α : ℂ) * z) * iteratedDeriv n
    (fun w : ℂ ↦ (1 + (γ : ℂ) * w) ^ ((n : ℂ) + (nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) *
      Complex.exp (-(2 * (α : ℂ) * w))) z
theorem nonPtY1_def (n : ℕ) (α γ : ℝ) (A_n z : ℂ) : nonPtY1 n α γ A_n z = A_n *
    (1 + (γ : ℂ) * z) ^ (-(nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) * Complex.exp (2 * (α : ℂ) * z) *
    iteratedDeriv n (fun w : ℂ ↦ (1 + (γ : ℂ) * w) ^ ((n : ℂ) +
      (nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) * Complex.exp (-(2 * (α : ℂ) * w))) z := rfl
/-- Complex-coordinate transformed function $\xi_{1n}(z) = \theta(z) y_{1n}(z)$. -/
@[expose] noncomputable def nonPtXi1Z (n : ℕ) (α γ : ℝ) (A_n z : ℂ) : ℂ :=
  nonPtTheta n α γ z * nonPtY1 n α γ A_n z
theorem nonPtXi1Z_def (n : ℕ) (α γ : ℝ) (A_n z : ℂ) :
    nonPtXi1Z n α γ A_n z = nonPtTheta n α γ z * nonPtY1 n α γ A_n z := rfl
/-- Real-coordinate transformed function $\xi_{1n}(x)$ in generalized Laguerre form. -/
@[expose] noncomputable def nonPtXi1 (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : ℂ :=
  A_n * (γ : ℂ) ^ n * (n ! : ℂ) * (nonPtVf γ x) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) *
    Complex.exp (I * (α : ℂ) * (x : ℂ)) * (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ))
      n).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x)
theorem nonPtXi1_def (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : nonPtXi1 n α γ A_n x = A_n *
    (γ : ℂ) ^ n * (n ! : ℂ) * (nonPtVf γ x) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) *
    Complex.exp (I * (α : ℂ) * (x : ℂ)) * (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ))
      n).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) := rfl

/-- Generalized Laguerre evaluation of $y_{1n}(z)$ on $1 + \gamma z \in \mathrm{slitPlane}$. -/
theorem nonPtModel_y1_eq_genLaguerre (n : ℕ) {α γ : ℝ} (hγ : γ ≠ 0) (A_n : ℂ) {z : ℂ}
    (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) : nonPtY1 n α γ A_n z = A_n * (γ : ℂ) ^ n *
      (n ! : ℂ) * (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval
        (2 * (α : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z)) := by
  rw [nonPtY1_def, iteratedDeriv_affine_cpow_mul_exp_eq_genLaguerre (α : ℂ) (γ : ℂ)
    ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) (Complex.ofReal_ne_zero.mpr hγ) n hz]
  have h1 : (1 + (γ : ℂ) * z) ^ (-(nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) * (1 + (γ : ℂ) * z) ^
      ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz), neg_div, neg_add_cancel,
      Complex.cpow_zero]
  have h2 : Complex.exp (2 * (α : ℂ) * z) * Complex.exp (-(2 * (α : ℂ) * z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  set L := A_n * (γ : ℂ) ^ n * (n ! : ℂ) * (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ))
    n).eval (2 * (α : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z))
  linear_combination L * (Complex.exp (2 * (α : ℂ) * z) * Complex.exp (-(2 * (α : ℂ) * z)) * h1 +
    h2)
/-- Combined Rodrigues representation of $\xi_{1n}(z) = \theta(z) y_{1n}(z)$ on
$1 + \gamma z \in \mathrm{slitPlane}$. -/
theorem nonPtModel_xi1_eq_rodrigues (n : ℕ) (α γ : ℝ) (A_n : ℂ) {z : ℂ}
    (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    nonPtXi1Z n α γ A_n z = A_n * (1 + (γ : ℂ) * z) ^
        (((nonPtDelta1 n α γ - nonPtDelta2 n α γ : ℝ) : ℂ) / (γ : ℂ)) *
      Complex.exp ((α : ℂ) * z) * iteratedDeriv n (fun w : ℂ ↦
        (1 + (γ : ℂ) * w) ^ ((n : ℂ) + (nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) *
          Complex.exp (-(2 * (α : ℂ) * w))) z := by
  rw [nonPtXi1Z_def, nonPtTheta_def, nonPtY1_def]
  have hexp : Complex.exp (-(α : ℂ) * z) * Complex.exp (2 * (α : ℂ) * z) =
      Complex.exp ((α : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hpow : (1 + (γ : ℂ) * z) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) *
        (1 + (γ : ℂ) * z) ^ (-(nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) =
      (1 + (γ : ℂ) * z) ^ (((nonPtDelta1 n α γ - nonPtDelta2 n α γ : ℝ) : ℂ) / (γ : ℂ)) := by
    rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz)]
    congr 1; push_cast; ring
  rw [← hexp, ← hpow]; ring
/-- Generalized Laguerre representation of $\xi_{1n}(z)$ on
$1 + \gamma z \in \mathrm{slitPlane}$. -/
theorem nonPtModel_xi1_eq_genLaguerre (n : ℕ) {α γ : ℝ} (hγ : γ ≠ 0) (A_n : ℂ) {z : ℂ}
    (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    nonPtXi1Z n α γ A_n z = A_n * (γ : ℂ) ^ n * (n ! : ℂ) * (1 + (γ : ℂ) * z) ^
      ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) * Complex.exp (-(α : ℂ) * z) * (genLaguerre ℂ
        ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval
          (2 * (α : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z)) := by
  rw [nonPtXi1Z_def, nonPtModel_y1_eq_genLaguerre n hγ A_n hz, nonPtTheta_def]; ring
/-- Specialization of $\xi_{1n}(z)$ to $z = -i x$ recovers `nonPtXi1 n α γ A_n x`. -/
theorem nonPtXi1_eq_xi1Z (n : ℕ) {α γ : ℝ} (hγ : γ ≠ 0) (A_n : ℂ) (x : ℝ) :
    nonPtXi1 n α γ A_n x = nonPtXi1Z n α γ A_n (-I * (x : ℂ)) := by
  have hz : 1 + (γ : ℂ) * (-I * (x : ℂ)) ∈ Complex.slitPlane := by
    rw [show 1 + (γ : ℂ) * (-I * (x : ℂ)) = nonPtVf γ x by rw [nonPtVf_def]; ring]
    exact nonPtVf_mem_slitPlane γ x
  rw [nonPtModel_xi1_eq_genLaguerre n hγ A_n hz, nonPtXi1_def, nonPtVf_def, show 1 + (γ : ℂ) *
    (-I * (x : ℂ)) = 1 - I * (γ : ℂ) * (x : ℂ) by ring, show -(α : ℂ) * (-I * (x : ℂ)) =
    I * (α : ℂ) * (x : ℂ) by ring]

private lemma nonPtLaguerre_nu_ode (n : ℕ) {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0) (hβ : β = α * γ)
    (C_n μ u z : ℂ) (hμ : μ = (nonPtDelta2 n α γ : ℂ) / (γ : ℂ))
    (hu : u = 2 * (α : ℂ) / (γ : ℂ) * (nonPtSigma γ).eval z) :
    let k := nonPtKPlus α (nonPtEigenvalue n α γ : ℂ)
    (nonPtSigma γ).eval z * (C_n * (4 * (α : ℂ) ^ 2) *
        (genLaguerre ℂ μ n).derivative.derivative.eval u) + ((nonPtTauTilde γ).eval z + 2 *
        (nonPtPi α β γ k).eval z) * (C_n * (2 * (α : ℂ)) * (genLaguerre ℂ μ n).derivative.eval u)
      + (k - (β : ℂ)) * (C_n * (genLaguerre ℂ μ n).eval u) = 0 := by
  intro k; have hαc := Complex.ofReal_ne_zero.mpr hα; have hγc := Complex.ofReal_ne_zero.mpr hγ
  have hβc : (β : ℂ) = (α : ℂ) * (γ : ℂ) := mod_cast hβ
  have hτu : (nonPtTauTilde γ).eval z + 2 * (nonPtPi α β γ k).eval z = (γ : ℂ) * (μ + 1 - u) := by
    rw [show (nonPtTauTilde γ).eval z + 2 * (nonPtPi α β γ k).eval z = (nonPtTau α β γ k).eval z
        by simp [nonPtTau_def, nikiforovUvarovTau_def], nonPtModel_tau_eval, hμ,
      nonPtDelta2_eq hα, hu, nonPtSigma_def]
    simp only [k, hβc, eval_add, eval_one, eval_mul, eval_C, eval_X]
    field_simp [hαc, hγc]; ring
  have hode := congrArg (eval u) (genLaguerre_ode ℂ μ n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hode
  rw [show (nonPtSigma γ).eval z = (γ : ℂ) / (2 * (α : ℂ)) * u by rw [hu]; field_simp [hαc, hγc],
    hτu, show k - (β : ℂ) = 2 * (n : ℂ) * (α : ℂ) * (γ : ℂ) by
      dsimp only [k]; rw [(nonPtModel_eigenvalue_iff n hα hβ _).mpr rfl, hβc]; ring]
  field_simp [hαc]; linear_combination 4 * (α : ℂ) * (γ : ℂ) * C_n * hode

private lemma nonPtXi1Z_diff_and_ode (n : ℕ) {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hβ : β = α * γ) (A_n : ℂ) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (nonPtXi1Z n α γ A_n) z ∧
      DifferentiableAt ℂ (deriv (nonPtXi1Z n α γ A_n)) z ∧
      (let E : ℂ := (nonPtEigenvalue n α γ : ℂ); let ξz := nonPtXi1Z n α γ A_n
      iteratedDeriv 2 ξz z + (2 * (γ : ℂ) / (1 + (γ : ℂ) * z)) * deriv ξz z +
        ((nonPtEpsSq α γ E - (β : ℂ) ^ 2 * z ^ 2) / (1 + (γ : ℂ) * z) ^ 2) * ξz z = 0) := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ; have hne := Complex.slitPlane_ne_zero hz
  let E : ℂ := (nonPtEigenvalue n α γ : ℂ); let k := nonPtKPlus α E
  let μ : ℂ := (nonPtDelta2 n α γ : ℂ) / (γ : ℂ); let C_n := A_n * (γ : ℂ) ^ n * (n ! : ℂ)
  let σ := (nonPtSigma γ).eval; let tauT := (nonPtTauTilde γ).eval
  let sigT := (nonPtSigmaTilde α β γ E).eval; let π := (nonPtPi α β γ k).eval
  let θ' w := π w / σ w * nonPtTheta n α γ w; let u w := 2 * (α : ℂ) / (γ : ℂ) * σ w
  let y w := C_n * (genLaguerre ℂ μ n).eval (u w)
  let y' w := C_n * (2 * (α : ℂ)) * (genLaguerre ℂ μ n).derivative.eval (u w)
  let y'' := C_n * (4 * (α : ℂ) ^ 2) * (genLaguerre ℂ μ n).derivative.derivative.eval (u z)
  have hopen : IsOpen {w : ℂ | 1 + (γ : ℂ) * w ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hθ_on w (hw : 1 + (γ : ℂ) * w ∈ Complex.slitPlane) : HasDerivAt (nonPtTheta n α γ)
      (θ' w) w := (nonPtModel_theta_pearson_logDeriv hα hγ hβ hw).1
  have hσ_fun : σ = fun w ↦ 1 + (γ : ℂ) * w := by ext w; simp [σ, nonPtSigma_def]
  have hπ_fun : π = fun w ↦ -(β : ℂ) * w - (k / (2 * (α : ℂ)) + (γ : ℂ) / 2) := by
    ext w; simp [π, nonPtPi_def]
  have hσ_all w : HasDerivAt σ (γ : ℂ) w := by
    rw [hσ_fun]
    simpa using (hasDerivAt_const w (1 : ℂ)).fun_add ((hasDerivAt_id w).const_mul (γ : ℂ))
  have hπ_d : HasDerivAt π (-(β : ℂ)) z := by
    rw [hπ_fun]
    simpa using ((hasDerivAt_id z).const_mul (-(β : ℂ))).fun_sub
      (hasDerivAt_const z (k / (2 * (α : ℂ)) + (γ : ℂ) / 2))
  have hσ_ne : σ z ≠ 0 := by rw [hσ_fun]; exact hne
  let θ'' := ((-(β : ℂ) * σ z - π z * (γ : ℂ)) / σ z ^ 2) * nonPtTheta n α γ z +
    π z / σ z * θ' z
  have harg_d w : HasDerivAt u (2 * (α : ℂ)) w := by
    convert (hσ_all w).const_mul (2 * (α : ℂ) / (γ : ℂ)) using 1; field_simp [hγc]
  have hy_on w : HasDerivAt y (y' w) w := ((((genLaguerre ℂ μ n).hasDerivAt (u w)).comp w
    (harg_d w)).const_mul C_n).congr_deriv (by dsimp only [y']; ring)
  have hy'_z : HasDerivAt y' y'' z := ((((genLaguerre ℂ μ n).derivative.hasDerivAt (u z)).comp z
    (harg_d z)).const_mul _).congr_deriv (by dsimp only [y'']; ring)
  have hθ'_z : HasDerivAt θ' θ'' z := (hπ_d.div (hσ_all z) hσ_ne).fun_mul (hθ_on z hz)
  have hlog : σ z * θ' z = π z * nonPtTheta n α γ z := by dsimp only [θ']; field_simp [hσ_ne]
  have hlog' : σ z * θ'' + (γ : ℂ) * θ' z = (-(β : ℂ)) * nonPtTheta n α γ z + π z * θ' z := by
    dsimp only [θ'', θ']; field_simp [hσ_ne]; ring
  have hdiv : sigT z + π z ^ 2 + π z * (tauT z - (γ : ℂ)) + (-(β : ℂ)) * σ z =
      (k - (β : ℂ)) * σ z := by
    simpa [nikiforovUvarovSigmaBar_def, σ, tauT, sigT, π, nonPtSigma_def, nonPtPi_def]
      using congrArg (eval z) ((nonPtModel_sigmaBar_eq_k_pm_iff hα hβ E k).mpr (Or.inl rfl))
  have hred := NikiforovUvarov.hasDerivAt_hypergeometric_reduction (hθ_on z hz) hθ'_z (hy_on z)
    hy'_z hlog hlog' hdiv (nonPtLaguerre_nu_ode n hα hγ hβ C_n μ _ z rfl rfl)
  have hg := (NikiforovUvarov.hasDerivAt_gauge (σ := σ) (tauTilde := tauT) (sigmaTilde := sigT)
    (hθ_on z hz) hθ'_z (hy_on z) hy'_z hlog hlog').2.1
  have hξ_prod w (hw : 1 + (γ : ℂ) * w ∈ Complex.slitPlane) :
      nonPtXi1Z n α γ A_n w = nonPtTheta n α γ w * y w := by
    dsimp only [y, u, C_n, μ, σ]; rw [nonPtModel_xi1_eq_genLaguerre n hγ A_n hw, nonPtTheta_def]
    simp only [nonPtSigma_def, eval_add, eval_one, eval_mul, eval_C, eval_X]; ring
  have hξ_eq : nonPtXi1Z n α γ A_n =ᶠ[𝓝 z] fun w ↦ nonPtTheta n α γ w * y w :=
    Filter.Eventually.mono (hopen.mem_nhds hz) hξ_prod
  have hξ'_eq : deriv (nonPtXi1Z n α γ A_n) =ᶠ[𝓝 z] fun w ↦ θ' w * y w + nonPtTheta n α γ w *
      y' w := Filter.Eventually.mono (hopen.mem_nhds hz) fun w hw ↦ (((hθ_on w hw).fun_mul
    (hy_on w)).congr_of_eventuallyEq (Filter.Eventually.mono (hopen.mem_nhds hw) hξ_prod)).deriv
  refine ⟨(((hθ_on z hz).fun_mul (hy_on z)).congr_of_eventuallyEq hξ_eq).differentiableAt,
    (hg.congr_of_eventuallyEq hξ'_eq).differentiableAt, ?_⟩
  have hξ'' : iteratedDeriv 2 (nonPtXi1Z n α γ A_n) z =
      θ'' * y z + 2 * θ' z * y' z + nonPtTheta n α γ z * y'' := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hg.congr_of_eventuallyEq hξ'_eq).deriv
  have hσz : σ z = 1 + (γ : ℂ) * z := by rw [hσ_fun]
  have htauTz : tauT z = 2 * (γ : ℂ) := by simp [tauT, nonPtTauTilde_def]
  have hsigTz : sigT z = nonPtEpsSq α γ E - (β : ℂ) ^ 2 * z ^ 2 := by
    simp [sigT, nonPtSigmaTilde_def]; ring
  have hξ' : deriv (nonPtXi1Z n α γ A_n) z = θ' z * y z + nonPtTheta n α γ z * y' z :=
    hξ'_eq.self_of_nhds
  have hξ0 : nonPtXi1Z n α γ A_n z = nonPtTheta n α γ z * y z := hξ_eq.self_of_nhds
  dsimp only
  rw [← hξ'', ← hξ', ← hξ0, hσz, htauTz, hsigTz] at hred
  field_simp [hne]; linear_combination hred

/-- Complex-coordinate verification that $\xi_{1n}(z)$ solves the Nikiforov--Uvarov
second-order ODE via `NikiforovUvarov.hasDerivAt_hypergeometric_reduction` and
`Polynomial.genLaguerre_ode`. -/
theorem nonPtModel_xi1_solves_ode_z (n : ℕ) {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hβ : β = α * γ) (A_n : ℂ) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    let E : ℂ := (nonPtEigenvalue n α γ : ℂ); let ξz := nonPtXi1Z n α γ A_n
    iteratedDeriv 2 ξz z + (2 * (γ : ℂ) / (1 + (γ : ℂ) * z)) * deriv ξz z +
      ((nonPtEpsSq α γ E - (β : ℂ) ^ 2 * z ^ 2) / (1 + (γ : ℂ) * z) ^ 2) * ξz z = 0 :=
  (nonPtXi1Z_diff_and_ode n hα hγ hβ A_n hz).2.2

/-- Upper spinor component $\psi_{1n}(x)$ in generalized Laguerre form. -/
@[expose] noncomputable def nonPtPsi1 (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : ℂ := A_n * (α : ℂ) *
  (γ : ℂ) ^ n * (n ! : ℂ) * (nonPtVf γ x) ^ ((2 * (nonPtDelta1 n α γ : ℂ) + (γ : ℂ)) /
  (2 * (γ : ℂ))) * Complex.exp (I * (α : ℂ) * (x : ℂ)) * (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) /
    (γ : ℂ)) n).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x)
theorem nonPtPsi1_def (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : nonPtPsi1 n α γ A_n x = A_n *
    (α : ℂ) * (γ : ℂ) ^ n * (n ! : ℂ) * (nonPtVf γ x) ^ ((2 * (nonPtDelta1 n α γ : ℂ) +
    (γ : ℂ)) / (2 * (γ : ℂ))) * Complex.exp (I * (α : ℂ) * (x : ℂ)) * (genLaguerre ℂ
      ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) := rfl
/-- Generalized Laguerre bracket appearing in the lower spinor component $\psi_{2n}(x)$. -/
@[expose] noncomputable def nonPtPsi2Bracket (n : ℕ) (α γ : ℝ) (x : ℝ) : ℂ := ((γ : ℂ) + (n : ℂ) *
  (γ : ℂ) - (α : ℂ) * (2 - I * (γ : ℂ) * (x : ℂ)) + (nonPtDelta1 n α γ : ℂ)) * (genLaguerre ℂ
    ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) -
  2 * (α : ℂ) * nonPtVf γ x * (if n = 0 then 0 else (genLaguerre ℂ (((nonPtDelta2 n α γ : ℂ) +
    (γ : ℂ)) / (γ : ℂ)) (n - 1)).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x))
theorem nonPtPsi2Bracket_def (n : ℕ) (α γ : ℝ) (x : ℝ) : nonPtPsi2Bracket n α γ x = ((γ : ℂ) +
    (n : ℂ) * (γ : ℂ) - (α : ℂ) * (2 - I * (γ : ℂ) * (x : ℂ)) + (nonPtDelta1 n α γ : ℂ)) *
    (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval (2 * (α : ℂ) / (γ : ℂ) *
      nonPtVf γ x) - 2 * (α : ℂ) * nonPtVf γ x * (if n = 0 then 0 else (genLaguerre ℂ
        (((nonPtDelta2 n α γ : ℂ) + (γ : ℂ)) / (γ : ℂ)) (n - 1)).eval (2 * (α : ℂ) / (γ : ℂ) *
          nonPtVf γ x)) := rfl
/-- Literal printed lower spinor formula $\psi_{2n}^{\mathrm{lit}}(x)$ carrying a stray $n!$
factor and exponent $(\delta_1 - \gamma)/(2\gamma)$. -/
@[expose] noncomputable def nonPtPsi2Literal (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : ℂ :=
  A_n * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (α : ℂ) * (x : ℂ)) * (nonPtVf γ x) ^
    (((nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) * (n ! : ℂ) * nonPtPsi2Bracket n α γ x
theorem nonPtPsi2Literal_def (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : nonPtPsi2Literal n α γ A_n x =
    A_n * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (α : ℂ) * (x : ℂ)) * (nonPtVf γ x) ^
      (((nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) * (n ! : ℂ) *
      nonPtPsi2Bracket n α γ x := rfl
/-- Repaired lower spinor component $\psi_{2n}^{\mathrm{rep}}(x)$ dropping the stray $n!$
factor and fixing the exponent to $(2\delta_1 - \gamma)/(2\gamma)$. -/
@[expose] noncomputable def nonPtPsi2Repaired (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : ℂ :=
  A_n * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (α : ℂ) * (x : ℂ)) * (nonPtVf γ x) ^
    ((2 * (nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) * nonPtPsi2Bracket n α γ x
theorem nonPtPsi2Repaired_def (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) :
    nonPtPsi2Repaired n α γ A_n x = A_n * (γ : ℂ) ^ n * (n ! : ℂ) *
      Complex.exp (I * (α : ℂ) * (x : ℂ)) * (nonPtVf γ x) ^
      ((2 * (nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) *
      nonPtPsi2Bracket n α γ x := rfl
/-- Repaired Dirac eigenspinor $\Psi_n = (\psi_{1n}, \psi_{2n}^{\mathrm{rep}})^T$. -/
@[expose] noncomputable def nonPtSpinorRepaired (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![nonPtPsi1 n α γ A_n x, nonPtPsi2Repaired n α γ A_n x]
theorem nonPtSpinorRepaired_def (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) :
    nonPtSpinorRepaired n α γ A_n x =
      ![nonPtPsi1 n α γ A_n x, nonPtPsi2Repaired n α γ A_n x] := rfl
/-- Literal printed spinor $\Psi_n^{\mathrm{lit}} = (\psi_{1n}, \psi_{2n}^{\mathrm{lit}})^T$. -/
@[expose] noncomputable def nonPtSpinorLiteral (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![nonPtPsi1 n α γ A_n x, nonPtPsi2Literal n α γ A_n x]
theorem nonPtSpinorLiteral_def (n : ℕ) (α γ : ℝ) (A_n : ℂ) (x : ℝ) :
    nonPtSpinorLiteral n α γ A_n x = ![nonPtPsi1 n α γ A_n x, nonPtPsi2Literal n α γ A_n x] := rfl

private lemma nonPtW_sub_I_R {α β γ : ℝ} (hβ : β = α * γ) (x : ℝ) :
    nonPtW α x - I * nonPtR β x = (α : ℂ) * nonPtVf γ x := by
  rw [nonPtW_def, nonPtR_def, nonPtVf_def, show (β : ℂ) = (α : ℂ) * (γ : ℂ) from mod_cast hβ]
  ring

private lemma nonPtPsi1_eq_reconstructed (n : ℕ) {α β γ : ℝ} (hγ : γ ≠ 0) (hβ : β = α * γ)
    (A_n : ℂ) (x : ℝ) :
    (nonPtW α x - I * nonPtR β x) * nonPtXi1 n α γ A_n x / nonPtS γ x =
      nonPtPsi1 n α γ A_n x := by
  have hdiv : nonPtVf γ x / nonPtS γ x = nonPtS γ x := by
    have hs2 := nonPtS_sq γ x
    field_simp [nonPtS_ne_zero γ x]
    exact hs2.symm
  have hcpow : nonPtVf γ x / nonPtS γ x * (nonPtVf γ x) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) =
      (nonPtVf γ x) ^ ((2 * (nonPtDelta1 n α γ : ℂ) + (γ : ℂ)) / (2 * (γ : ℂ))) := by
    rw [hdiv, nonPtS_def, ← nonPtVf_def, ← Complex.cpow_add _ _ (nonPtVf_ne_zero γ x)]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr hγ]; ring
  rw [nonPtW_sub_I_R hβ x, nonPtXi1_def, nonPtPsi1_def]
  set L := A_n * (α : ℂ) * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (α : ℂ) * (x : ℂ)) *
    (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval (2 * (α : ℂ) / (γ : ℂ) *
      nonPtVf γ x)
  linear_combination L * hcpow

private lemma nonPtXi1_hasDerivAt (n : ℕ) {α γ : ℝ} (hγ : γ ≠ 0) (A_n : ℂ) (x : ℝ) :
    HasDerivAt (nonPtXi1 n α γ A_n) (A_n * (γ : ℂ) ^ n * (n ! : ℂ) * (nonPtVf γ x) ^
        ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) * Complex.exp (I * (α : ℂ) * (x : ℂ)) *
      ((-I * (nonPtDelta1 n α γ : ℂ) / nonPtVf γ x + I * (α : ℂ)) * (genLaguerre ℂ
          ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) +
        2 * I * (α : ℂ) * (if n = 0 then 0 else (genLaguerre ℂ (((nonPtDelta2 n α γ : ℂ) +
          (γ : ℂ)) / (γ : ℂ)) (n - 1)).eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x)))) x := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ; have hne := nonPtVf_ne_zero γ x
  let d : ℂ := (nonPtDelta1 n α γ : ℂ) / (γ : ℂ); let μ : ℂ := (nonPtDelta2 n α γ : ℂ) / (γ : ℂ)
  have hcpow : HasDerivAt (fun t : ℝ ↦ (nonPtVf γ t) ^ d)
      ((-I * (nonPtDelta1 n α γ : ℂ) / nonPtVf γ x) * (nonPtVf γ x) ^ d) x := by
    refine (((hasDerivAt_id (nonPtVf γ x)).cpow_const (c := d)
      (nonPtVf_mem_slitPlane γ x)).scomp x (hasDerivAt_nonPtVf γ x)).congr_deriv ?_
    rw [smul_eq_mul, id_eq, mul_one, Complex.cpow_sub _ _ hne, Complex.cpow_one]
    dsimp only [d]; field_simp [hγc, hne]
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (α : ℂ) * (t : ℂ)))
      (I * (α : ℂ) * Complex.exp (I * (α : ℂ) * (x : ℂ))) x := by
    simpa [mul_comm] using ((hasDerivAt_ofReal_c x).const_mul (I * (α : ℂ))).cexp
  have hu : HasDerivAt (fun t ↦ 2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ t) (-2 * I * (α : ℂ)) x := by
    convert (hasDerivAt_nonPtVf γ x).const_mul (2 * (α : ℂ) / (γ : ℂ)) using 1; field_simp [hγc]
  have hlag : HasDerivAt (fun w : ℂ ↦ (genLaguerre ℂ μ n).eval w) (-(if n = 0 then 0 else
      (genLaguerre ℂ (((nonPtDelta2 n α γ : ℂ) + (γ : ℂ)) / (γ : ℂ)) (n - 1)).eval (2 * (α : ℂ) /
        (γ : ℂ) * nonPtVf γ x))) (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) := by
    cases n with
    | zero => simpa using hasDerivAt_const (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) (1 : ℂ)
    | succ m =>
      rw [← show μ + 1 = ((nonPtDelta2 (m + 1) α γ : ℂ) + (γ : ℂ)) / (γ : ℂ) by
        dsimp only [μ]; field_simp [hγc]]; exact hasDerivAt_genLaguerre_eval μ m _
  convert (((hcpow.fun_mul hexp).fun_mul (hlag.scomp x hu)).const_mul
    (A_n * (γ : ℂ) ^ n * (n ! : ℂ))) using 1
  · ext t; simp [nonPtXi1_def, d, μ]; ring
  · dsimp only [Function.comp_def]; rw [smul_eq_mul]; ring

private lemma nonPtPsi2Repaired_eq_reconstructed (n : ℕ) {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hβ : β = α * γ) (A_n : ℂ) (x : ℝ) :
    psi2FromXi1 (nonPtS γ) (nonPtV α β γ) (decoupledF (nonPtS γ) (nonPtR β) (nonPtW α))
        (nonPtEigenvalue n α γ : ℂ) (nonPtXi1 n α γ A_n) (deriv (nonPtXi1 n α γ A_n)) x =
      nonPtPsi2Repaired n α γ A_n x := by
  have hV : nonPtV α β γ x = (γ : ℂ) / 2 := (nonPtModel_f_eq_gamma_iff hα β γ).mpr hβ x
  have hf : decoupledF (nonPtS γ) (nonPtR β) (nonPtW α) x = (γ : ℂ) := by
    have hv := nonPtV_eq_half_decoupledF α β γ x; rw [hV] at hv; linear_combination -2 * hv
  have hcpow : (nonPtVf γ x) ^ ((nonPtDelta1 n α γ : ℂ) / (γ : ℂ)) / nonPtS γ x =
      (nonPtVf γ x) ^ ((2 * (nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) := by
    rw [nonPtS_def, ← nonPtVf_def, ← Complex.cpow_sub _ _ (nonPtVf_ne_zero γ x)]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr hγ]
  have hne : 1 - I * (γ : ℂ) * (x : ℂ) ≠ 0 := by
    simpa [nonPtVf_def] using nonPtVf_ne_zero γ x
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [psi2FromXi1_def, nonPtS_sq, hV, hf, (nonPtXi1_hasDerivAt n (α := α) hγ A_n x).deriv,
    nonPtXi1_def, nonPtEigenvalue_def, nonPtPsi2Repaired_def, nonPtPsi2Bracket_def, ← hcpow,
    nonPtDelta1_def, nonPtVf_def]
  push_cast
  by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte] <;>
    · field_simp [nonPtS_ne_zero γ x, hne]; ring_nf; simp [I_sq, hI3]; ring

private lemma hasDerivAt_negI_comp {g : ℂ → ℂ} {x : ℝ}
    (hg : DifferentiableAt ℂ g (-I * (x : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ g (-I * (t : ℂ))) (-I * deriv g (-I * (x : ℂ))) x := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    hg.hasDerivAt.scomp x ((hasDerivAt_ofReal_c x).const_mul (-I))

/-- **Main positive theorem for the non-$\mathcal{PT}_3$-symmetric linear model**: under
$\beta = \alpha \gamma$ ($\alpha \neq 0$, $\gamma \neq 0$), the repaired spinor
$\Psi_n = (\psi_{1n}, \psi_{2n}^{\mathrm{rep}})^T$ solves $H_D \Psi_n(x) = E_n \Psi_n(x)$ for
every $x \in \mathbb{R}$. -/
theorem nonPtModel_spinorRepaired_solves_dirac {n : ℕ} {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hβ : β = α * γ) (A_n : ℂ) (x : ℝ) :
    diracHamiltonian (nonPtS γ) (nonPtR β) (nonPtW α) (nonPtV α β γ)
        (nonPtSpinorRepaired n α γ A_n) x =
      (nonPtEigenvalue n α γ : ℂ) • nonPtSpinorRepaired n α γ A_n x := by
  let vfz := nonPtVfZ γ; let Rz := nonPtRZ β; let Wz := nonPtWZ α
  let Vz := nonPtVZ α β γ; let fz := decoupledFComplex vfz Rz Wz
  let ξz := nonPtXi1Z n α γ A_n; let ξ₁ := nonPtXi1 n α γ A_n
  have hWR_ne : nonPtW α x - I * nonPtR β x ≠ 0 := by
    rw [nonPtW_sub_I_R hβ x]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (nonPtVf_ne_zero γ x)
  have hV_c : nonPtV α β γ = fun _ ↦ (γ : ℂ) / 2 :=
    funext ((nonPtModel_f_eq_gamma_iff hα β γ).mpr hβ)
  have hf_c : decoupledF (nonPtS γ) (nonPtR β) (nonPtW α) = fun _ ↦ (γ : ℂ) := by
    ext t; have hv := nonPtV_eq_half_decoupledF α β γ t; rw [hV_c] at hv
    linear_combination -2 * hv
  have hR_d : DifferentiableAt ℝ (nonPtR β) x := by
    rw [show nonPtR β = fun t : ℝ ↦ (β : ℂ) * (t : ℂ) from funext (nonPtR_def β)]
    exact ((hasDerivAt_ofReal_c x).const_mul (β : ℂ)).differentiableAt
  have hz_all (t : ℝ) : 1 + (γ : ℂ) * (-I * (t : ℂ)) ∈ Complex.slitPlane := by
    rw [show 1 + (γ : ℂ) * (-I * (t : ℂ)) = nonPtVf γ t by rw [nonPtVf_def]; ring]
    exact nonPtVf_mem_slitPlane γ t
  have hξz_all (t : ℝ) := nonPtXi1Z_diff_and_ode n hα hγ hβ A_n (hz_all t)
  have hode_x := (decoupledODE_x_iff_z (vfz := vfz) (Rz := Rz) (Wz := Wz) (Vz := Vz) (fz := fz)
    (ξz := ξz) (E := (nonPtEigenvalue n α γ : ℂ)) x
    (by rw [show vfz = fun w : ℂ ↦ 1 + (γ : ℂ) * w from funext (nonPtVfZ_def γ)]; fun_prop)
    ((differentiableAt_const _).congr_of_eventuallyEq (nonPtVZ_eventuallyEq_const hα hβ
      (Complex.slitPlane_ne_zero (hz_all x))))
    ((differentiableAt_const _).congr_of_eventuallyEq (nonPtFZ_eventuallyEq_const hα hβ
      (Complex.slitPlane_ne_zero (hz_all x))))
    (Filter.Eventually.mono ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun
      w : ℂ ↦ 1 + (γ : ℂ) * w)).mem_nhds (hz_all x)) fun w hw ↦
      (nonPtXi1Z_diff_and_ode n hα hγ hβ A_n hw).1) (hξz_all x).2.1).mpr
    ((nonPt_decoupledODE_iff hα hβ (Complex.slitPlane_ne_zero (hz_all x))).mpr (hξz_all x).2.2)
  have hξ_fun : (fun t : ℝ ↦ ξz (-I * (t : ℂ))) = ξ₁ :=
    funext fun t ↦ (nonPtXi1_eq_xi1Z n hγ A_n t).symm
  have hfx_eq (t : ℝ) :
      decoupledFComplex (nonPtVfZ γ) (nonPtRZ β) (nonPtWZ α) (-I * (t : ℂ)) =
        decoupledF (nonPtS γ) (nonPtR β) (nonPtW α) t := by
    have h1 := nonPtVZ_eq_half_decoupledFComplex α β γ (-I * (t : ℂ))
    rw [nonPtVZ_negI_mul, nonPtV_eq_half_decoupledF] at h1
    linear_combination -2 * h1
  dsimp only [vfz, fz, Vz, Wz, Rz, ξz] at hode_x
  rw [show (fun t : ℝ ↦ nonPtVfZ γ (-I * (t : ℂ))) = (fun t : ℝ ↦ nonPtS γ t ^ 2) by
      ext t; rw [nonPtS_sq, nonPtVfZ_negI_mul],
    nonPtVfZ_negI_mul, ← nonPtS_sq,
    funext (nonPtVZ_negI_mul α β γ), nonPtVZ_negI_mul,
    funext hfx_eq, hfx_eq,
    show (fun t : ℝ ↦ nonPtXi1Z n α γ A_n (-I * (t : ℂ))) = ξ₁ from hξ_fun,
    ← nonPtXi1_eq_xi1Z n hγ A_n x,
    show nonPtWZ α (-I * (x : ℂ)) ^ 2 + nonPtRZ β (-I * (x : ℂ)) ^ 2 =
        nonPtW α x ^ 2 + nonPtR β x ^ 2 by
      rw [nonPtRZ_negI_mul, nonPtWZ_def, nonPtW_def]] at hode_x
  dsimp only [ξ₁] at hode_x
  have hξ₁'_d : DifferentiableAt ℝ (deriv ξ₁) x := by
    rw [show deriv ξ₁ = fun t : ℝ ↦ -I * deriv ξz (-I * (t : ℂ)) by
      ext t; rw [← hξ_fun]; exact (hasDerivAt_negI_comp (hξz_all t).1).deriv]
    exact ((hasDerivAt_negI_comp (hξz_all x).2.1).const_mul (-I)).differentiableAt
  have hV_d : DifferentiableAt ℝ (nonPtV α β γ) x := by
    rw [hV_c]; exact differentiableAt_const _
  have hf_d : DifferentiableAt ℝ (decoupledF (nonPtS γ) (nonPtR β) (nonPtW α)) x := by
    rw [hf_c]; exact differentiableAt_const _
  have hcoupled := decoupledODE_x_to_diracCoupled (E := (nonPtEigenvalue n α γ : ℂ))
    (nonPtS_ne_zero γ x) hWR_ne (differentiableAt_nonPtS γ x) hR_d
    (by rw [nonPtW_def]; exact differentiableAt_const _) hV_d
    (nonPtXi1_hasDerivAt n hγ A_n x).differentiableAt hξ₁'_d hf_d hode_x
  rw [funext (nonPtPsi1_eq_reconstructed n hγ hβ A_n),
    funext (nonPtPsi2Repaired_eq_reconstructed n hα hγ hβ A_n)] at hcoupled
  exact (diracEigenEq_iff_coupled (nonPtS γ) (nonPtR β) (nonPtW α) (nonPtV α β γ)
    (nonPtSpinorRepaired n α γ A_n) (nonPtEigenvalue n α γ : ℂ) x).mpr (by
      simpa [nonPtSpinorRepaired_def] using hcoupled)

private lemma nonPtPsi2Bracket_eq_poly (n : ℕ) {α γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    let μ : ℂ := (nonPtDelta2 n α γ : ℂ) / (γ : ℂ)
    let Q : ℂ[X] := genLaguerre ℂ μ n + 2 * (if n = 0 then 0 else genLaguerre ℂ (μ + 1) (n - 1))
    nonPtPsi2Bracket n α γ x =
      -(α : ℂ) * nonPtVf γ x * Q.eval (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) := by
  intro μ Q; rw [nonPtPsi2Bracket_def, show (γ : ℂ) + (n : ℂ) * (γ : ℂ) - (α : ℂ) *
      (2 - I * (γ : ℂ) * (x : ℂ)) + (nonPtDelta1 n α γ : ℂ) = -(α : ℂ) * nonPtVf γ x by
      rw [nonPtDelta1_def, nonPtVf_def]; push_cast; ring]
  cases n with
  | zero => simp [Q]
  | succ m =>
    dsimp only [Q]; rw [show ((nonPtDelta2 (m + 1) α γ : ℂ) + (γ : ℂ)) / (γ : ℂ) = μ + 1 by
      dsimp only [μ]; field_simp [Complex.ofReal_ne_zero.mpr hγ]]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_add, eval_mul, eval_ofNat]
    ring

private lemma nonPtPsi2Bracket_poly_ne_zero (n : ℕ) (μ : ℂ) :
    let Q : ℂ[X] := genLaguerre ℂ μ n + 2 * (if n = 0 then 0 else genLaguerre ℂ (μ + 1) (n - 1))
    Q ≠ 0 ∧ Q.natDegree ≤ n := by
  intro Q; cases n with
  | zero => simp [Q]
  | succ m =>
    dsimp only [Q]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := natDegree_genLaguerre ℂ μ (m + 1)
    have h2 : (2 * genLaguerre ℂ (μ + 1) m).natDegree ≤ m := by
      rw [← map_ofNat C 2]
      exact (natDegree_C_mul_le 2 _).trans (natDegree_genLaguerre ℂ (μ + 1) m).le
    have hlt : (2 * genLaguerre ℂ (μ + 1) m).natDegree < m + 1 := Nat.lt_succ_of_le h2
    have hc : (genLaguerre ℂ μ (m + 1) + 2 * genLaguerre ℂ (μ + 1) m).coeff (m + 1) ≠ 0 := by
      have hl := leadingCoeff_genLaguerre ℂ μ (m + 1); rw [leadingCoeff, h1] at hl
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt hlt, add_zero, hl]
      exact div_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr m.succ.factorial_ne_zero)
    exact ⟨fun h0 ↦ hc (by rw [h0, coeff_zero]),
      (natDegree_add_le _ _).trans (max_le h1.le (h2.trans (Nat.le_succ m)))⟩

private lemma nonPtPsi2Repaired_ne_zero {n : ℕ} {α γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    {A_n : ℂ} (hA : A_n ≠ 0) {x : ℝ}
    (hQ : (genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ)) n + 2 * (if n = 0 then 0 else
      genLaguerre ℂ ((nonPtDelta2 n α γ : ℂ) / (γ : ℂ) + 1) (n - 1))).eval
        (2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ x) ≠ 0) : nonPtPsi2Repaired n α γ A_n x ≠ 0 := by
  rw [nonPtPsi2Repaired_def, nonPtPsi2Bracket_eq_poly n hγ x]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA
    (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hγ))) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
    (Complex.exp_ne_zero _)) (Complex.cpow_ne_zero_iff.mpr (Or.inl (nonPtVf_ne_zero γ x))))
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα))
      (nonPtVf_ne_zero γ x)) hQ)

private lemma nonPtPsi2Literal_eq_imp_norm_ratio {n : ℕ} {α γ : ℝ} (hγ : γ ≠ 0) {A_n : ℂ} {x : ℝ}
    (hrep : nonPtPsi2Repaired n α γ A_n x ≠ 0)
    (heq : nonPtPsi2Literal n α γ A_n x = nonPtPsi2Repaired n α γ A_n x) :
    (n ! : ℝ) * ‖nonPtVf γ x‖ ^ (-nonPtDelta1 n α γ / (2 * γ) : ℝ) = 1 := by
  have hmul : nonPtPsi2Literal n α γ A_n x = (n ! : ℂ) * (nonPtVf γ x) ^
      ((-nonPtDelta1 n α γ / (2 * γ) : ℝ) : ℂ) * nonPtPsi2Repaired n α γ A_n x := by
    rw [nonPtPsi2Literal_def, nonPtPsi2Repaired_def, show (nonPtVf γ x) ^
        (((nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) = (nonPtVf γ x) ^
        ((-nonPtDelta1 n α γ / (2 * γ) : ℝ) : ℂ) * (nonPtVf γ x) ^
        ((2 * (nonPtDelta1 n α γ : ℂ) - (γ : ℂ)) / (2 * (γ : ℂ))) by
        rw [← Complex.cpow_add _ _ (nonPtVf_ne_zero γ x)]
        congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hγ]; ring]; ring
  rw [hmul] at heq
  have h1 : (n ! : ℂ) * (nonPtVf γ x) ^ ((-nonPtDelta1 n α γ / (2 * γ) : ℝ) : ℂ) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show ((n ! : ℂ) *
      (nonPtVf γ x) ^ ((-nonPtDelta1 n α γ / (2 * γ) : ℝ) : ℂ) - 1) *
        nonPtPsi2Repaired n α γ A_n x = 0 by linear_combination heq)).resolve_right hrep)
  have hnorm := congrArg norm h1
  rwa [norm_mul, Complex.norm_natCast, Complex.norm_cpow_of_ne_zero (nonPtVf_ne_zero γ x),
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, norm_one] at hnorm

/-- Concrete discrepancy between $\psi_{2,0}^{\mathrm{lit}}$ and $\psi_{2,0}^{\mathrm{rep}}$
at $n = 0$ and $x = 1 / \gamma$ whenever $\delta_1 = \alpha - \gamma \neq 0$. -/
theorem nonPtModel_psi2_literal_ne_repaired_zero {α γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hδ : nonPtDelta1 0 α γ ≠ 0) {A₀ : ℂ} (hA : A₀ ≠ 0) :
    nonPtPsi2Literal 0 α γ A₀ (1 / γ) ≠ nonPtPsi2Repaired 0 α γ A₀ (1 / γ) := by
  intro heq
  have hr := nonPtPsi2Literal_eq_imp_norm_ratio hγ
    (nonPtPsi2Repaired_ne_zero (n := 0) hα hγ hA (x := 1 / γ) (by simp)) heq
  rw [Nat.factorial_zero, Nat.cast_one, one_mul, show nonPtVf γ (1 / γ) = 1 - I by
    rw [nonPtVf_def]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hγ]] at hr
  have hsq : ‖(1 - I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  have h1I : 1 < ‖(1 - I : ℂ)‖ := by nlinarith [norm_nonneg (1 - I : ℂ), hsq]
  have hlog := congrArg Real.log hr; rw [Real.log_rpow (by positivity), Real.log_one] at hlog
  exact (mul_eq_zero.mp hlog).elim (div_ne_zero (neg_ne_zero.mpr hδ) (mul_ne_zero two_ne_zero hγ))
    (Real.log_pos h1I).ne'

/-- General refutation of the literal printed lower spinor formula: whenever $\alpha \neq 0$,
$\gamma \neq 0$, $A_n \neq 0$, and $n \ge 2 \vee \delta_1 \neq 0$, there exists $x \in \mathbb{R}$
where $\psi_{2n}^{\mathrm{lit}}(x) \neq \psi_{2n}^{\mathrm{rep}}(x)$. -/
theorem nonPtModel_psi2_literal_ne_repaired {n : ℕ} {α γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    {A_n : ℂ} (hA : A_n ≠ 0) (hcase : 2 ≤ n ∨ nonPtDelta1 n α γ ≠ 0) :
    ∃ x : ℝ, nonPtPsi2Literal n α γ A_n x ≠ nonPtPsi2Repaired n α γ A_n x := by
  classical
  have hαc := Complex.ofReal_ne_zero.mpr hα; have hγc := Complex.ofReal_ne_zero.mpr hγ
  let μ : ℂ := (nonPtDelta2 n α γ : ℂ) / (γ : ℂ)
  let Q : ℂ[X] := genLaguerre ℂ μ n + 2 * (if n = 0 then 0 else genLaguerre ℂ (μ + 1) (n - 1))
  obtain ⟨hQ_ne, hQ_deg⟩ := nonPtPsi2Bracket_poly_ne_zero n μ
  let xpt : Fin (n + 2) → ℝ := fun m ↦ ((m : ℝ) + 1) / γ
  let u : Fin (n + 2) → ℂ := fun m ↦ 2 * (α : ℂ) / (γ : ℂ) * nonPtVf γ (xpt m)
  have hvf m : nonPtVf γ (xpt m) = 1 - I * (((m : ℝ) + 1 : ℝ) : ℂ) := by
    rw [nonPtVf_def]; push_cast [xpt]; rw [mul_assoc, mul_div_cancel₀ _ hγc]
  have hu_inj : Function.Injective u := fun m₁ m₂ hm ↦ Fin.ext (by
    have h := congrArg Complex.im (mul_left_cancel₀ (div_ne_zero (mul_ne_zero two_ne_zero hαc)
      hγc) hm)
    simp only [hvf, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, neg_inj] at h
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ)))
  let bad := Finset.univ.filter (fun m ↦ u m ∈ Q.roots.toFinset)
  have hsub : bad.image u ⊆ Q.roots.toFinset := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hm).2
  have hbad : bad.card ≤ n := (Finset.card_image_of_injective _ hu_inj).symm.trans_le
    ((Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' Q).trans hQ_deg)))
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_ne⟩ := Finset.one_lt_card.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega :
    1 < (Finset.univ \ bad).card)
  have hrep m (hm : m ∈ Finset.univ \ bad) : nonPtPsi2Repaired n α γ A_n (xpt m) ≠ 0 :=
    nonPtPsi2Repaired_ne_zero hα hγ hA fun hev ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, Multiset.mem_toFinset.mpr ((mem_roots hQ_ne).mpr hev)⟩)
  by_contra hcontra; push Not at hcontra
  have hr1 := nonPtPsi2Literal_eq_imp_norm_ratio hγ (hrep m₁ hm₁) (hcontra (xpt m₁))
  have hr2 := nonPtPsi2Literal_eq_imp_norm_ratio hγ (hrep m₂ hm₂) (hcontra (xpt m₂))
  by_cases hδ : nonPtDelta1 n α γ = 0
  · simp only [hδ, neg_zero, zero_div, Real.rpow_zero, mul_one] at hr1
    have h2 : (2 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast (by
      simpa using Nat.factorial_le (hcase.resolve_right (not_not.mpr hδ)) : 2 ≤ n !)
    linarith
  · have hn1 : 0 < ‖nonPtVf γ (xpt m₁)‖ := norm_pos_iff.mpr (nonPtVf_ne_zero γ (xpt m₁))
    have hn2 : 0 < ‖nonPtVf γ (xpt m₂)‖ := norm_pos_iff.mpr (nonPtVf_ne_zero γ (xpt m₂))
    have hlog := congrArg Real.log (mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (hr1.trans hr2.symm))
    rw [Real.log_rpow hn1, Real.log_rpow hn2] at hlog
    have hneq := Real.log_injOn_pos hn1 hn2
      (mul_left_cancel₀ (div_ne_zero (neg_ne_zero.mpr hδ) (mul_ne_zero two_ne_zero hγ)) hlog)
    have hsq m : ‖nonPtVf γ (xpt m)‖ ^ 2 = 1 + ((m : ℝ) + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hvf]; simp; ring
    exact hm_ne (Fin.ext (by exact_mod_cast (by
      have := hsq m₁ ▸ hsq m₂ ▸ congrArg (· ^ 2) hneq; nlinarith : (m₁ : ℝ) = (m₂ : ℝ))))

/-- The literal printed spinor fails to solve the Dirac eigenvalue equation whenever
$\alpha \neq 0$, $\gamma \neq 0$, $\beta = \alpha \gamma$, $A_n \neq 0$, and
$2 \le n \vee \delta_1 \neq 0$. -/
theorem nonPtModel_spinorLiteral_not_solves_dirac {n : ℕ} {α β γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0)
    (hβ : β = α * γ) {A_n : ℂ} (hA : A_n ≠ 0) (hcase : 2 ≤ n ∨ nonPtDelta1 n α γ ≠ 0) :
    ∃ x : ℝ, diracHamiltonian (nonPtS γ) (nonPtR β) (nonPtW α) (nonPtV α β γ)
        (nonPtSpinorLiteral n α γ A_n) x ≠
      (nonPtEigenvalue n α γ : ℂ) • nonPtSpinorLiteral n α γ A_n x := by
  obtain ⟨x, hx⟩ := nonPtModel_psi2_literal_ne_repaired hα hγ hA hcase
  refine ⟨x, fun hsol ↦ hx ?_⟩
  have h1 := ((diracEigenEq_iff_coupled (nonPtS γ) (nonPtR β) (nonPtW α) (nonPtV α β γ)
    (nonPtSpinorLiteral n α γ A_n) (nonPtEigenvalue n α γ : ℂ) x).mp hsol).1
  have h2 := ((diracEigenEq_iff_coupled (nonPtS γ) (nonPtR β) (nonPtW α) (nonPtV α β γ)
    (nonPtSpinorRepaired n α γ A_n) (nonPtEigenvalue n α γ : ℂ) x).mp
    (nonPtModel_spinorRepaired_solves_dirac (n := n) hα hγ hβ A_n x)).1
  simp only [nonPtSpinorLiteral_def, nonPtSpinorRepaired_def, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h2
  have hmul : (nonPtW α x - I * nonPtR β x) *
      (nonPtPsi2Literal n α γ A_n x - nonPtPsi2Repaired n α γ A_n x) = 0 := by
    linear_combination h1 - h2
  have hWR : nonPtW α x - I * nonPtR β x ≠ 0 := by
    rw [nonPtW_sub_I_R hβ x]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (nonPtVf_ne_zero γ x)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hWR)

/-- Concrete non-vacuity witness at $(n, \alpha, \gamma, \beta, A_n) = (1, 1, 1, 1, 1)$:
$\beta > 0$ ($\tau' < 0$), $[H_D, \mathcal{PT}_3] \neq 0$, $[H_D, \mathcal{PT}_0] = 0$,
$S_I \neq 0$ for $m \equiv 1$, nontriviality and Dirac verification of $\Psi_1$, and refutation of
the literal printed spinor. -/
theorem nonPtModel_nonvacuity : (0 : ℝ) < 1 ∧ (-2 * (1 : ℝ) < 0) ∧
    (¬ ∀ Ψ : ℝ → (Fin 2 → ℂ), DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-1) →
      DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-1) → pt3Transform (diracHamiltonian (nonPtS 1)
        (nonPtR 1) (nonPtW 1) (nonPtV 1 1 1) Ψ) 1 = diracHamiltonian (nonPtS 1) (nonPtR 1)
        (nonPtW 1) (nonPtV 1 1 1) (pt3Transform Ψ) 1) ∧
    (∀ x : ℝ, ∀ Ψ : ℝ → (Fin 2 → ℂ), DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) →
      DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) → pt0Transform (diracHamiltonian (nonPtS 1)
        (nonPtR 1) (nonPtW 1) (nonPtV 1 1 1) Ψ) x = diracHamiltonian (nonPtS 1) (nonPtR 1)
        (nonPtW 1) (nonPtV 1 1 1) (pt0Transform Ψ) x) ∧
    (diracEffectiveScalar (fun t : ℝ ↦ ((t - (1 - t ^ 2) : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ)) (nonPtVf 1) 1 = nonPtR 1 1 ∧ (2 * (1 : ℝ)) ≠ 0) ∧
    (nonPtSpinorRepaired 1 1 1 1 1 ≠ 0) ∧
    (∀ x : ℝ, diracHamiltonian (nonPtS 1) (nonPtR 1) (nonPtW 1) (nonPtV 1 1 1)
      (nonPtSpinorRepaired 1 1 1 1) x = (nonPtEigenvalue 1 1 1 : ℂ) •
        nonPtSpinorRepaired 1 1 1 1 x) ∧
    (∃ x : ℝ, diracHamiltonian (nonPtS 1) (nonPtR 1) (nonPtW 1) (nonPtV 1 1 1)
      (nonPtSpinorLiteral 1 1 1 1) x ≠ (nonPtEigenvalue 1 1 1 : ℂ) •
        nonPtSpinorLiteral 1 1 1 1 x) := by
  refine ⟨by norm_num, by norm_num, nonPtModel_not_pt3_symmetric (Or.inl one_ne_zero),
    fun x ↦ nonPtModel_pt0_symmetric 1 1 1 x, ⟨(nonPtModel_scalar_constraint
      (fun t ↦ t - (1 - t ^ 2)) (fun t ↦ 2 * t) (fun _ ↦ 1) 1 1 1).mpr ⟨by ring, by ring⟩,
      by norm_num⟩, ?_, fun x ↦ nonPtModel_spinorRepaired_solves_dirac one_ne_zero one_ne_zero
      (by ring) 1 x, nonPtModel_spinorLiteral_not_solves_dirac one_ne_zero one_ne_zero (by ring)
      one_ne_zero (Or.inr (by rw [nonPtDelta1_def]; norm_num))⟩
  intro h0; have hc := congrFun h0 1
  simp only [nonPtSpinorRepaired_def, Matrix.cons_val_one, Pi.zero_apply] at hc
  refine nonPtPsi2Repaired_ne_zero (n := 1) one_ne_zero one_ne_zero one_ne_zero (x := 1) ?_ hc
  simp only [nonPtDelta2_def, nonPtVf_def, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
    genLaguerre_zero, genLaguerre_one, eval_add, eval_sub, eval_mul, eval_C,
    eval_X, eval_one, eval_ofNat]
  push_cast
  intro h
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination h)

end Papers.arxiv_2203_00939

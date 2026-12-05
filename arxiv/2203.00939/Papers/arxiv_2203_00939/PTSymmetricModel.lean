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
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: $\mathcal{PT}$-Symmetric Linear LFV and Linear Vector Potential

Formalization of Section 4.1 (`main.tex:183--294`,
Eqs. (4.1)--(4.18)) of Rahul Ghosh, "Non-hermitian Dirac Hamiltonian in the presence of local
Fermi velocity" (`arXiv:2203.00939v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00939.ptModelVf`, `Papers.arxiv_2203_00939.ptModelVfZ`,
  `Papers.arxiv_2203_00939.ptModelS`, `Papers.arxiv_2203_00939.ptModelR`,
  `Papers.arxiv_2203_00939.ptModelW`, `Papers.arxiv_2203_00939.ptModelV`,
  `Papers.arxiv_2203_00939.ptModelS_sq`, `Papers.arxiv_2203_00939.ptModelS_pt_sym`,
  `Papers.arxiv_2203_00939.differentiableAt_ptModelS`: linear local Fermi velocity and model
  potentials in $x$-space and $z = -i x$ coordinates, together with branch regularity and
  conjugation parity.
* `Papers.arxiv_2203_00939.ptModel_pt0_symmetric`,
  `Papers.arxiv_2203_00939.ptModel_not_pt3_symmetric`,
  `Papers.arxiv_2203_00939.ptModel_scalar_constraint`,
  `Papers.arxiv_2203_00939.ptModel_scalar_ratio_and_sym`: exact $[H_D, \mathcal{PT}_0] = 0$
  commutation, refutation of $\mathcal{PT}_3$-symmetry for $\omega \neq 0$, and the complex
  scalar-mass constraint.
* `Papers.arxiv_2203_00939.ptModelC`, `Papers.arxiv_2203_00939.ptModelD`,
  `Papers.arxiv_2203_00939.ptModelSigma`, `Papers.arxiv_2203_00939.ptModelTauTilde`,
  `Papers.arxiv_2203_00939.ptModelSigmaTilde`,
  `Papers.arxiv_2203_00939.ptModel_decoupledODE_iff`,
  `Papers.arxiv_2203_00939.ptModelKPlus`, `Papers.arxiv_2203_00939.ptModelKMinus`,
  `Papers.arxiv_2203_00939.ptModel_sigmaBar_eq_iff`,
  `Papers.arxiv_2203_00939.ptModel_k_eq_kPlus_or_kMinus_iff`,
  `Papers.arxiv_2203_00939.ptModelEigenvalueGeneral`,
  `Papers.arxiv_2203_00939.ptModelEigenvalue`,
  `Papers.arxiv_2203_00939.ptModel_eigenvalue_general_iff`,
  `Papers.arxiv_2203_00939.ptModel_eigenvalue_literal_ne`,
  `Papers.arxiv_2203_00939.ptModel_kPlus_eq_iff`: Nikiforov-Uvarov reduction, quadratic
  discriminant roots, branch selection, and exact eigenvalue characterization.
* `Papers.arxiv_2203_00939.ptModelDelta0`, `Papers.arxiv_2203_00939.ptModelTheta`,
  `Papers.arxiv_2203_00939.ptModelPi`, `Papers.arxiv_2203_00939.ptModelTau`,
  `Papers.arxiv_2203_00939.ptModelTau_deriv_neg_iff`,
  `Papers.arxiv_2203_00939.ptModelDelta0_eq`,
  `Papers.arxiv_2203_00939.ptModel_theta_logDeriv_iff`,
  `Papers.arxiv_2203_00939.ptModelWeight`,
  `Papers.arxiv_2203_00939.ptModelWeight_pearson`, `Papers.arxiv_2203_00939.ptModelY1Literal`,
  `Papers.arxiv_2203_00939.ptModelY1Repaired`, `Papers.arxiv_2203_00939.ptModelXi1Literal`,
  `Papers.arxiv_2203_00939.ptModelXi1Repaired`,
  `Papers.arxiv_2203_00939.ptModel_y1_literal_ne_repaired`,
  `Papers.arxiv_2203_00939.ptModel_y1_repaired_eq_genLaguerre`,
  `Papers.arxiv_2203_00939.ptModel_xi1_repaired_eq_genLaguerre`,
  `Papers.arxiv_2203_00939.ptModel_xi1_solves_ode_z`,
  `Papers.arxiv_2203_00939.ptModel_xi1Repaired_solves_ode_z`: gauge prefactor, Rodrigues and
  generalized Laguerre solutions, and complex ODE verification.
* `Papers.arxiv_2203_00939.ptModelPsi1`, `Papers.arxiv_2203_00939.ptModelPsi2Repaired`,
  `Papers.arxiv_2203_00939.ptModelPsi2Literal`,
  `Papers.arxiv_2203_00939.ptModelSpinorRepaired`,
  `Papers.arxiv_2203_00939.ptModelSpinorLiteral`,
  `Papers.arxiv_2203_00939.ptModel_spinorRepaired_solves_dirac`,
  `Papers.arxiv_2203_00939.ptModel_psi2_literal_ne_repaired`,
  `Papers.arxiv_2203_00939.ptModel_spinorLiteral_not_solves_dirac`,
  `Papers.arxiv_2203_00939.ptModel_psi2Repaired_not_memLp`,
  `Papers.arxiv_2203_00939.ptModel_spinorRepaired_not_memLp`,
  `Papers.arxiv_2203_00939.ptModel_spinorLiteral_not_memLp`,
  `Papers.arxiv_2203_00939.ptModel_standing_nonvacuity`: repaired eigenspinor verification,
  literal spinor refutation, disproof of $L^2(\mathbb{R})$ normalizability, and joint standing
  non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2203.00939v1`, Section 4.1):
  - `main.tex:185--193` (Eqs. (4.1)--(4.2)): `ptModelR`, `ptModelRZ`, `ptModelW`, `ptModelWZ`,
    `ptModelV`, `ptModelVZ`, `ptModelVf`, `ptModelVfZ`, `ptModelS`, `ptModelVfZ_negI_real`,
    `ptModelVZ_negI_real`, `ptModelVf_mem_slitPlane`, `ptModelS_sq`, `ptModelS_ne_zero`,
    `ptModelS_pt_sym`, `differentiableAt_ptModelS`.
  - `main.tex:194--197` (Eq. (4.3), ): `ptModel_pt0_symmetric`,
    `ptModel_not_pt3_symmetric`.
  - `main.tex:198--205` (Eq. (4.4)): `ptModel_scalar_constraint`,
    `ptModel_scalar_ratio_and_sym`.
  - `main.tex:222--236` (Eqs. (4.5)--(4.7), ): `ptModel_decoupledF_eq_zero`,
    `ptModel_decoupledFComplex_eq_zero`, `ptModelC`, `ptModelD`, `ptModelSigma`,
    `ptModelTauTilde`, `ptModelSigmaTilde`, `ptModel_decoupledODE_iff`.
  - `main.tex:237--250` (Eqs. (4.8)--(4.10), , ): `ptModelKPlus`,
    `ptModelKMinus`, `ptModel_sigmaBar_eq_iff`, `ptModel_k_eq_kPlus_or_kMinus_iff`, `ptModelPi`,
    `ptModelTau`, `ptModelTau_deriv`, `ptModelTau_deriv_neg_iff`, `ptModel_kPlus_eq_iff`.
  - `main.tex:251--255` (Eq. (4.11)): `ptModelEigenvalueGeneral`, `ptModelEigenvalue`,
    `ptModel_eigenvalue_general_iff`, `ptModel_eigenvalue_literal_ne`.
  - `main.tex:257--264` (Eqs. (4.12)--(4.13)): `ptModelDelta0`, `ptModelDelta0_eq`, `ptModelTheta`,
    `ptModelWeight`, `ptModel_theta_logDeriv_iff`, `ptModelWeight_pearson`, `ptModelY1Literal`,
    `ptModelY1Repaired`, `ptModel_y1_literal_ne_repaired`.
  - `main.tex:269--280` (Eqs. (4.14)--(4.16)): `ptModelXi1Literal`, `ptModelXi1Repaired`,
    `ptModel_y1_repaired_eq_genLaguerre`, `ptModel_xi1_repaired_eq_genLaguerre`,
    `ptModel_xi1_solves_ode_z`, `ptModel_xi1Repaired_solves_ode_z`.
  - `main.tex:282--292` (Eqs. (4.17)--(4.18)): `ptModelPsi1`, `ptModelPsi2Repaired`,
    `ptModelPsi2Literal`, `ptModelSpinorRepaired`, `ptModelSpinorLiteral`,
    `ptModel_spinorRepaired_solves_dirac`, `ptModel_psi2_literal_ne_repaired`,
    `ptModel_spinorLiteral_not_solves_dirac`.
  - `main.tex:293` (normalizability claim): `ptModel_psi2Repaired_not_memLp`,
    `ptModel_spinorRepaired_not_memLp`, `ptModel_spinorLiteral_not_memLp`,
    `ptModel_standing_nonvacuity`.

## Formalization Notes

* `main.tex:196` (Eq. (4.3), ): the condition $W^*(x) = -W(-x)$ corresponds to
  $\mathcal{PT}_3 = \sigma_3 \mathcal{PT}_0$ rather than $\mathcal{PT}_0$, and fails for
  constant nonzero real $W(x) = \omega$ (`ptModel_not_pt3_symmetric`), whereas
  $[H_D, \mathcal{PT}_0] = 0$ holds identically (`ptModel_pt0_symmetric`).
* `main.tex:185--294` (Eqs. (4.11)--(4.18)): the compiled text of Section 4.1 omits the
  coupling constraint $b = a \gamma$ required for Eqs. (4.11)--(4.18). For general
  $b, \gamma \neq 0$, the Nikiforov-Uvarov eigenvalue is `ptModelEigenvalueGeneral`, so
  Eq. (4.11) (`main.tex:253`) fails whenever $b \neq a\gamma$ (`ptModel_eigenvalue_literal_ne`),
  and $\sigma \theta' = \pi \theta$ (Eq. (4.12), `main.tex:259`) holds iff $b = a\gamma$
  (`ptModel_theta_logDeriv_iff`). Selecting $k_+$ in Eq. (4.10) (`main.tex:246--248`) also
  requires $\omega^2 \le (n + 1)^2 \gamma^2$ alongside $b > 0$ (`ptModel_kPlus_eq_iff`).
* `main.tex:263, 271` (Eqs. (4.13)--(4.14)): the Rodrigues integrand prints
  $(1 + \gamma z)^{(2\delta_0 + n)/\gamma}$ instead of
  $(1 + \gamma z)^{(2\delta_0 + n\gamma)/\gamma}$, omitting the factor $\gamma$ on $n$
  (`ptModel_y1_literal_ne_repaired`).
* `main.tex:288--291` (Eq. (4.18)): the printed lower spinor component $\psi_{2n}(x)$ includes an
  extraneous $n!$ factor, replaces $2\omega^2$ with $(1 + n)^2 \gamma^2 + \omega^2$, and omits
  the $n = 0$ guard on $L_{n-1}$, so the literal spinor fails the Dirac eigenvalue equation at
  $n = 2$ (`ptModel_psi2_literal_ne_repaired`, `ptModel_spinorLiteral_not_solves_dirac`), while
  `ptModelSpinorRepaired` solves $H_D \Psi = E_n \Psi$ (`ptModel_spinorRepaired_solves_dirac`).
* `main.tex:293`: the claim that the Dirac spinor $\Psi(x)$ is normalizable is false for every
  $n \in \mathbb{N}$ and all nonzero $a, \gamma, B$: neither `ptModelSpinorRepaired` nor
  `ptModelSpinorLiteral` belongs to $L^2(\mathbb{R})$ (`ptModel_psi2Repaired_not_memLp`,
  `ptModel_spinorRepaired_not_memLp`, `ptModel_spinorLiteral_not_memLp`).
-/

public section

namespace Papers.arxiv_2203_00939

open Complex Filter MeasureTheory Polynomial
open scoped Nat Topology

/-! ### Model Potentials and Local Fermi Velocity (`main.tex:185--193`, Eqs. (4.1)--(4.2)) -/

/-- Local Fermi velocity $v_f(x) = 1 - i\gamma x$ in $x$-space. -/
@[expose] def ptModelVf (γ x : ℝ) : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
theorem ptModelVf_def (γ x : ℝ) : ptModelVf γ x = 1 - I * (γ : ℂ) * (x : ℂ) := rfl
/-- Local Fermi velocity $v_f(z) = 1 + \gamma z$ in complex coordinate $z = -i x$. -/
@[expose] def ptModelVfZ (γ : ℝ) (z : ℂ) : ℂ := 1 + (γ : ℂ) * z
theorem ptModelVfZ_def (γ : ℝ) (z : ℂ) : ptModelVfZ γ z = 1 + (γ : ℂ) * z := rfl
/-- Square-root local Fermi velocity $s(x) = (1 - i\gamma x)^{1/2}$. -/
@[expose] noncomputable def ptModelS (γ x : ℝ) : ℂ := (1 - I * (γ : ℂ) * (x : ℂ)) ^ (1 / 2 : ℂ)
theorem ptModelS_def (γ x : ℝ) : ptModelS γ x = (1 - I * (γ : ℂ) * (x : ℂ)) ^ (1 / 2 : ℂ) := rfl
/-- Effective scalar-mass potential $R(x) = 0$ in $x$-space. -/
@[expose] def ptModelR : ℝ → ℂ := fun _ ↦ 0
@[simp] theorem ptModelR_apply (x : ℝ) : ptModelR x = 0 := rfl
/-- Effective scalar-mass potential $R(z) = 0$ in $z$-space. -/
@[expose] def ptModelRZ : ℂ → ℂ := fun _ ↦ 0
@[simp] theorem ptModelRZ_apply (z : ℂ) : ptModelRZ z = 0 := rfl
/-- Constant pseudoscalar potential $W(x) = \omega$ in $x$-space. -/
@[expose] def ptModelW (ω : ℝ) : ℝ → ℂ := fun _ ↦ (ω : ℂ)
@[simp] theorem ptModelW_apply (ω x : ℝ) : ptModelW ω x = (ω : ℂ) := rfl
/-- Constant pseudoscalar potential $W(z) = \omega$ in $z$-space. -/
@[expose] def ptModelWZ (ω : ℝ) : ℂ → ℂ := fun _ ↦ (ω : ℂ)
@[simp] theorem ptModelWZ_apply (ω : ℝ) (z : ℂ) : ptModelWZ ω z = (ω : ℂ) := rfl
/-- Linear vector potential $V(x) = a - i b x$ in $x$-space. -/
@[expose] def ptModelV (a b x : ℝ) : ℂ := (a : ℂ) - I * (b : ℂ) * (x : ℂ)
theorem ptModelV_def (a b x : ℝ) : ptModelV a b x = (a : ℂ) - I * (b : ℂ) * (x : ℂ) := rfl
/-- Linear vector potential $V(z) = a + b z$ in complex coordinate $z = -i x$. -/
@[expose] def ptModelVZ (a b : ℝ) (z : ℂ) : ℂ := (a : ℂ) + (b : ℂ) * z
theorem ptModelVZ_def (a b : ℝ) (z : ℂ) : ptModelVZ a b z = (a : ℂ) + (b : ℂ) * z := rfl
/-- Evaluation of `ptModelVfZ` along $z = -i x$ recovers `ptModelVf`. -/
theorem ptModelVfZ_negI_real (γ x : ℝ) :
    ptModelVfZ γ (-I * (x : ℂ)) = ptModelVf γ x := by rw [ptModelVfZ_def, ptModelVf_def]; ring
/-- Evaluation of `ptModelVZ` along $z = -i x$ recovers `ptModelV`. -/
theorem ptModelVZ_negI_real (a b x : ℝ) :
    ptModelVZ a b (-I * (x : ℂ)) = ptModelV a b x := by rw [ptModelVZ_def, ptModelV_def]; ring
/-- $v_f(x) = 1 - i\gamma x$ has real part $1 > 0$ and thus lies in `Complex.slitPlane`. -/
theorem ptModelVf_mem_slitPlane (γ x : ℝ) : ptModelVf γ x ∈ Complex.slitPlane := by
  rw [ptModelVf_def, mem_slitPlane_iff]; simp
private lemma ptModelVf_ne_zero (γ x : ℝ) : ptModelVf γ x ≠ 0 :=
  slitPlane_ne_zero (ptModelVf_mem_slitPlane γ x)
private lemma ptModelVfZ_negI_mem_slitPlane (γ x : ℝ) :
    1 + (γ : ℂ) * (-I * (x : ℂ)) ∈ slitPlane := by rw [mem_slitPlane_iff]; simp
private lemma isOpen_slitLinear (γ : ℝ) : IsOpen {w : ℂ | 1 + (γ : ℂ) * w ∈ slitPlane} :=
  isOpen_slitPlane.preimage (by fun_prop)
private lemma hasDerivAt_linear (a b z : ℂ) : HasDerivAt (fun w : ℂ ↦ a + b * w) b z :=
  (((hasDerivAt_id z).const_mul b).const_add a).congr_deriv (mul_one b)
private lemma hasDerivAt_cexp_mul (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ cexp (c * w)) (c * cexp (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cexp
/-- Squaring `ptModelS γ x` recovers `ptModelVf γ x`. -/
theorem ptModelS_sq (γ x : ℝ) : ptModelS γ x ^ 2 = ptModelVf γ x := by
  rw [ptModelS_def, ← ptModelVf_def, sq, ← cpow_add _ _ (ptModelVf_ne_zero γ x)]; norm_num
/-- `ptModelS γ x` is everywhere nonzero on $\mathbb{R}$. -/
theorem ptModelS_ne_zero (γ x : ℝ) : ptModelS γ x ≠ 0 := fun h ↦
  ptModelVf_ne_zero γ x (by simpa [h] using (ptModelS_sq γ x).symm)
/-- Conjugation parity symmetry $s^*(-t) = s(t)$ for `ptModelS γ`. -/
theorem ptModelS_pt_sym (γ t : ℝ) : star (ptModelS γ (-t)) = ptModelS γ t := by
  have hc := cpow_conj (ptModelVf γ t) (1 / 2 : ℂ) fun hpi ↦ by
    linarith [show (ptModelVf γ t).re = 1 by simp [ptModelVf_def], (arg_eq_pi_iff.mp hpi).1]
  rw [show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by simp [Complex.ext_iff],
    show (starRingEnd ℂ) (ptModelVf γ t) = ptModelVf γ (-t) by simp [ptModelVf_def]] at hc
  simpa only [ptModelS_def, ptModelVf_def, star_def] using hc.symm
/-- Differentiability of `ptModelS γ` at every $x \in \mathbb{R}$. -/
theorem differentiableAt_ptModelS (γ x : ℝ) : DifferentiableAt ℝ (ptModelS γ) x := by
  convert (((hasDerivAt_id (ptModelVf γ x)).cpow_const (c := (1 / 2 : ℂ))
      (ptModelVf_mem_slitPlane γ x)).scomp x
    ((hasDerivAt_const x (1 : ℂ)).fun_sub
      (ofRealCLM.hasDerivAt.const_mul (I * (γ : ℂ))))).differentiableAt using 1
  ext t; simp [ptModelS_def, ptModelVf_def]

/-! ### $\mathcal{PT}$-Symmetry and Eqs. (4.3)--(4.4) (`main.tex:194--205`) -/

/-- Exact $\mathcal{PT}_0$-symmetry: $[H_D, \mathcal{PT}_0] = 0$ holds on all $C^1$ spinors. -/
theorem ptModel_pt0_symmetric (ω a b γ x : ℝ) (Ψ : ℝ → (Fin 2 → ℂ))
    (hΨ0 : DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x))
    (hΨ1 : DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x)) :
    pt0Transform (diracHamiltonian (ptModelS γ) ptModelR (ptModelW ω) (ptModelV a b) Ψ) x =
      diracHamiltonian (ptModelS γ) ptModelR (ptModelW ω) (ptModelV a b) (pt0Transform Ψ) x :=
  (diracHamiltonian_pt0_comm_iff x (ptModelS_pt_sym γ) (differentiableAt_ptModelS γ (-x))).mpr
    ⟨by simp [ptModelV_def]; ring, by simp, by simp⟩ Ψ hΨ0 hΨ1
/-- Failure of $\mathcal{PT}_3$-symmetry ($[H_D, \mathcal{PT}_3] = 0$) whenever
$\omega \neq 0$. -/
theorem ptModel_not_pt3_symmetric {ω : ℝ} (hω : ω ≠ 0) (a b γ x : ℝ) :
    ¬ (∀ Ψ : ℝ → (Fin 2 → ℂ),
      DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) → DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) →
      pt3Transform (diracHamiltonian (ptModelS γ) ptModelR (ptModelW ω) (ptModelV a b) Ψ) x =
        diracHamiltonian (ptModelS γ) ptModelR (ptModelW ω) (ptModelV a b)
          (pt3Transform Ψ) x) := by
  rw [diracHamiltonian_pt3_comm_iff x (ptModelS_pt_sym γ) (differentiableAt_ptModelS γ (-x))]
  rintro ⟨_, _, hW⟩; simp only [ptModelW_apply, star_def, conj_ofReal] at hW
  exact hω (ofReal_eq_zero.mp ((mul_eq_zero.mp
    (show (2 : ℂ) * (ω : ℂ) = 0 by linear_combination hW)).resolve_left two_ne_zero))
/-- Vanishing of `diracEffectiveScalar` characterizes the real and imaginary parts $S_R, S_I$
of the scalar potential in terms of the mass function $m(x)$. -/
theorem ptModel_scalar_constraint (S_R S_I m : ℝ → ℝ) (γ x : ℝ) :
    diracEffectiveScalar (fun t ↦ (S_R t : ℂ) + I * (S_I t : ℂ))
        (fun t ↦ (m t : ℂ)) (ptModelVf γ) x = 0 ↔
      S_R x = -(1 - γ ^ 2 * x ^ 2) * m x ∧ S_I x = 2 * γ * x * m x := by
  rw [diracEffectiveScalar_def, ptModelVf_def, show (S_R x : ℂ) + I * (S_I x : ℂ) +
      (m x : ℂ) * (1 - I * (γ : ℂ) * (x : ℂ)) ^ 2 = (((S_R x + (1 - γ ^ 2 * x ^ 2) * m x : ℝ) :
        ℂ) + ((S_I x - 2 * γ * x * m x : ℝ) : ℂ) * I) by
      push_cast; ring_nf; simp only [I_sq]; ring, Complex.ext_iff]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
    zero_re, add_im, mul_im, mul_one, zero_add, zero_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
/-- Ratio form of the scalar-potential constraint for $\gamma x \neq 0$ together with conjugation
parity $S^*(-x) = S(x)$ when $m(-x) = m(x)$. -/
theorem ptModel_scalar_ratio_and_sym {S_R S_I m : ℝ → ℝ} {γ x : ℝ} (hγx : γ * x ≠ 0)
    (hm : m (-x) = m x)
    (hneg : diracEffectiveScalar (fun t ↦ (S_R t : ℂ) + I * (S_I t : ℂ))
      (fun t ↦ (m t : ℂ)) (ptModelVf γ) (-x) = 0)
    (hpos : diracEffectiveScalar (fun t ↦ (S_R t : ℂ) + I * (S_I t : ℂ))
      (fun t ↦ (m t : ℂ)) (ptModelVf γ) x = 0) :
    S_R x = (γ ^ 2 * x ^ 2 - 1) / (2 * γ * x) * S_I x ∧
      star ((S_R (-x) : ℂ) + I * (S_I (-x) : ℂ)) = (S_R x : ℂ) + I * (S_I x : ℂ) := by
  obtain ⟨hRp, hIp⟩ := (ptModel_scalar_constraint S_R S_I m γ x).mp hpos
  obtain ⟨hRn, hIn⟩ := (ptModel_scalar_constraint S_R S_I m γ (-x)).mp hneg
  exact ⟨by rw [hRp, hIp]; field_simp [left_ne_zero_of_mul hγx, right_ne_zero_of_mul hγx]; ring,
    by simp [show S_R (-x) = S_R x by rw [hRn, hRp, hm]; ring,
      show S_I (-x) = -S_I x by rw [hIn, hIp, hm]; ring]⟩

/-! ### Decoupled NU ODE, Roots $k_\pm$, and Omitted Coupling $b = a \gamma$ -/

/-- Vanishing of the real-coordinate decoupling function $f(x)$ for constant $W = \omega$ and
$R = 0$. -/
theorem ptModel_decoupledF_eq_zero (γ ω x : ℝ) :
    decoupledF (ptModelS γ) ptModelR (ptModelW ω) x = 0 := by
  simp [decoupledF_def, show deriv (ptModelW ω) x = 0 from deriv_const _ _,
    show deriv ptModelR x = 0 from deriv_const _ _]
/-- Vanishing of the complex-coordinate decoupling function $f(z)$ for constant $W = \omega$
and $R = 0$. -/
theorem ptModel_decoupledFComplex_eq_zero (γ ω : ℝ) (z : ℂ) :
    decoupledFComplex (ptModelVfZ γ) ptModelRZ (ptModelWZ ω) z = 0 := by
  simp [decoupledFComplex_def, show deriv (ptModelWZ ω) z = 0 from deriv_const _ _,
    show deriv ptModelRZ z = 0 from deriv_const _ _]
/-- Linear coefficient $c = 2 a b + b \gamma - 2 b E$ in the decoupled complex ODE numerator. -/
@[expose] def ptModelC (a b γ E : ℂ) : ℂ := 2 * a * b + b * γ - 2 * b * E
theorem ptModelC_def (a b γ E : ℂ) : ptModelC a b γ E = 2 * a * b + b * γ - 2 * b * E := rfl
/-- Constant coefficient $d = E^2 + a^2 + b - 2 a E - \omega^2$ in the decoupled complex ODE
numerator. -/
@[expose] def ptModelD (a b ω E : ℂ) : ℂ := E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2
theorem ptModelD_def (a b ω E : ℂ) :
    ptModelD a b ω E = E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2 := rfl
/-- Nikiforov-Uvarov polynomial $\sigma(z) = 1 + \gamma z$. -/
@[expose] noncomputable def ptModelSigma (γ : ℂ) : ℂ[X] := 1 + C γ * X
theorem ptModelSigma_def (γ : ℂ) : ptModelSigma γ = 1 + C γ * X := rfl
/-- Nikiforov-Uvarov polynomial $\tilde{\tau}(z) = \gamma$. -/
@[expose] noncomputable def ptModelTauTilde (γ : ℂ) : ℂ[X] := C γ
theorem ptModelTauTilde_def (γ : ℂ) : ptModelTauTilde γ = C γ := rfl
/-- Nikiforov-Uvarov polynomial $\tilde{\sigma}(z) = -b^2 z^2 - c z - d$. -/
@[expose] noncomputable def ptModelSigmaTilde (a b γ ω E : ℂ) : ℂ[X] :=
  -(C (b ^ 2) * X ^ 2) - C (ptModelC a b γ E) * X - C (ptModelD a b ω E)
theorem ptModelSigmaTilde_def (a b γ ω E : ℂ) : ptModelSigmaTilde a b γ ω E =
    -(C (b ^ 2) * X ^ 2) - C (ptModelC a b γ E) * X - C (ptModelD a b ω E) := rfl
/-- Equivalence between the complex decoupled Dirac ODE and the Nikiforov-Uvarov polynomial
form. -/
theorem ptModel_decoupledODE_iff (a b γ ω : ℝ) (E z : ℂ) (ξz : ℂ → ℂ) :
    (let fz := decoupledFComplex (ptModelVfZ γ) ptModelRZ (ptModelWZ ω)
    iteratedDeriv 2 ξz z + ((deriv (ptModelVfZ γ) z + fz z) / ptModelVfZ γ z) * deriv ξz z +
        ((ptModelWZ ω z ^ 2 + ptModelRZ z ^ 2 - ptModelVZ a b z ^ 2 + ptModelVZ a b z * fz z -
            ptModelVfZ γ z * (deriv (ptModelVZ a b) z - deriv fz z) -
            E ^ 2 - E * (fz z - 2 * ptModelVZ a b z)) / ptModelVfZ γ z ^ 2) * ξz z = 0) ↔
      (iteratedDeriv 2 ξz z +
        ((ptModelTauTilde γ).eval z / (ptModelSigma γ).eval z) * deriv ξz z +
        ((ptModelSigmaTilde a b γ ω E).eval z / (ptModelSigma γ).eval z ^ 2) * ξz z = 0) := by
  dsimp only; simp only [show decoupledFComplex (ptModelVfZ γ) ptModelRZ (ptModelWZ ω) = fun _ ↦ 0
      from funext (ptModel_decoupledFComplex_eq_zero γ ω), deriv_const',
    show deriv (ptModelVfZ γ) z = (γ : ℂ) from (hasDerivAt_linear 1 (γ : ℂ) z).deriv,
    show deriv (ptModelVZ a b) z = (b : ℂ) from (hasDerivAt_linear (a : ℂ) (b : ℂ) z).deriv,
    ptModelWZ_apply, ptModelRZ_apply, ptModelSigma_def, ptModelTauTilde_def,
    ptModelSigmaTilde_def, ptModelC_def, ptModelD_def, ptModelVZ_def, ptModelVfZ_def, eval_add,
    eval_sub, eval_neg, eval_mul, eval_one, eval_C, eval_pow, eval_X]
  exact Iff.of_eq (congrArg (· = 0) (by ring))
/-- Upper root $k_+$ of the Nikiforov-Uvarov discriminant quadratic. -/
@[expose] noncomputable def ptModelKPlus (a b γ ω E : ℝ) : ℝ := (2 * b ^ 2 - b * γ *
  (2 * a - 2 * E + γ) + 2 * b * Real.sqrt ((b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2)) / γ ^ 2
theorem ptModelKPlus_def (a b γ ω E : ℝ) : ptModelKPlus a b γ ω E = (2 * b ^ 2 - b * γ *
    (2 * a - 2 * E + γ) + 2 * b * Real.sqrt ((b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2)) / γ ^ 2 :=
  rfl
/-- Lower root $k_-$ of the Nikiforov-Uvarov discriminant quadratic. -/
@[expose] noncomputable def ptModelKMinus (a b γ ω E : ℝ) : ℝ := (2 * b ^ 2 - b * γ *
  (2 * a - 2 * E + γ) - 2 * b * Real.sqrt ((b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2)) / γ ^ 2
theorem ptModelKMinus_def (a b γ ω E : ℝ) : ptModelKMinus a b γ ω E = (2 * b ^ 2 - b * γ *
    (2 * a - 2 * E + γ) - 2 * b * Real.sqrt ((b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2)) / γ ^ 2 :=
  rfl
/-- Divisibility $\bar{\sigma} = (k - b)\sigma$ holds iff $k$ solves the discriminant
quadratic. -/
theorem ptModel_sigmaBar_eq_iff {a b γ ω E k : ℝ} (hb : b ≠ 0) :
    (let c : ℝ := 2 * a * b + b * γ - 2 * b * E
    let pi : ℂ[X] := -(C (b : ℂ) * X + C (((c + k * γ) / (2 * b) : ℝ) : ℂ))
    Polynomial.nikiforovUvarovSigmaBar (ptModelSigma γ) (ptModelTauTilde γ)
        (ptModelSigmaTilde a b γ ω E) pi = C ((k - b : ℝ) : ℂ) * ptModelSigma γ) ↔
      (let c : ℝ := 2 * a * b + b * γ - 2 * b * E
      let d : ℝ := E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2
      γ ^ 2 * k ^ 2 - (4 * b ^ 2 - 2 * c * γ) * k + (c ^ 2 - 4 * b ^ 2 * d) = 0) := by
  dsimp only; set c := 2 * a * b + b * γ - 2 * b * E
  set d := E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2
  set pi : ℂ[X] := -(C (b : ℂ) * X + C (((c + k * γ) / (2 * b) : ℝ) : ℂ))
  rw [nikiforovUvarov_sigmaBar_eq_iff, show pi ^ 2 - ((ptModelSigma γ).derivative -
      ptModelTauTilde γ) * pi + ptModelSigmaTilde a b γ ω E - (C ((k - b : ℝ) : ℂ) -
        pi.derivative) * ptModelSigma γ =
      C (((((c + k * γ) ^ 2 - 4 * b ^ 2 * (k + d)) / (4 * b ^ 2) : ℝ) : ℂ)) by
    apply Polynomial.funext; intro z
    rw [show (ptModelSigma γ).derivative = ptModelTauTilde γ by
        simp [ptModelSigma_def, ptModelTauTilde_def], sub_self, zero_mul, sub_zero,
      show C ((k - b : ℝ) : ℂ) - pi.derivative = C (k : ℂ) by simp [pi, sub_neg_eq_add]]
    simp only [pi, ptModelSigmaTilde_def, ptModelSigma_def, ptModelC_def, ptModelD_def, eval_add,
      eval_sub, eval_neg, eval_mul, eval_pow, eval_one, eval_C, eval_X]
    dsimp only [c, d]; push_cast; field_simp [ofReal_ne_zero.mpr hb]; ring,
    C_eq_zero, ofReal_eq_zero, div_eq_zero_iff]
  simp only [mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hb), or_false]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
/-- Characterization of the roots of the discriminant quadratic as $k = k_+ \lor k = k_-$. -/
theorem ptModel_k_eq_kPlus_or_kMinus_iff {a b γ ω E k : ℝ} (hγ : γ ≠ 0)
    (hdisc : 0 ≤ (b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2) :
    (let c : ℝ := 2 * a * b + b * γ - 2 * b * E
    let d : ℝ := E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2
    γ ^ 2 * k ^ 2 - (4 * b ^ 2 - 2 * c * γ) * k + (c ^ 2 - 4 * b ^ 2 * d) = 0) ↔
      (k = ptModelKPlus a b γ ω E ∨ k = ptModelKMinus a b γ ω E) := by
  dsimp only
  have hsq : Real.sqrt ((b - γ * a + γ * E) ^ 2 - γ ^ 2 * ω ^ 2) ^ 2 =
      (b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2 := by
    rw [mul_comm γ a, mul_comm γ E]; exact Real.sq_sqrt hdisc
  rw [← show γ ^ 2 * (k - ptModelKPlus a b γ ω E) * (k - ptModelKMinus a b γ ω E) =
      γ ^ 2 * k ^ 2 - (4 * b ^ 2 - 2 * (2 * a * b + b * γ - 2 * b * E) * γ) * k +
        ((2 * a * b + b * γ - 2 * b * E) ^ 2 - 4 * b ^ 2 * (E ^ 2 + a ^ 2 + b - 2 * a * E -
          ω ^ 2)) by
      rw [ptModelKPlus_def, ptModelKMinus_def]; field_simp
      linear_combination -4 * b ^ 2 * hsq, mul_eq_zero, mul_eq_zero]
  simp [pow_ne_zero 2 hγ, sub_eq_zero]
/-- General NU eigenvalue $a - b/\gamma + (n+1)\gamma/2 + \omega^2/(2(n+1)\gamma)$. -/
@[expose] noncomputable def ptModelEigenvalueGeneral (n : ℕ) (a b γ ω : ℝ) : ℝ :=
  a - b / γ + ((n : ℝ) + 1) * γ / 2 + ω ^ 2 / (2 * ((n : ℝ) + 1) * γ)
theorem ptModelEigenvalueGeneral_def (n : ℕ) (a b γ ω : ℝ) : ptModelEigenvalueGeneral n a b γ ω =
    a - b / γ + ((n : ℝ) + 1) * γ / 2 + ω ^ 2 / (2 * ((n : ℝ) + 1) * γ) := rfl
/-- Reduced eigenvalue formula $E_n = (n+1)\gamma/2 + \omega^2/(2(n+1)\gamma)$
(valid under $b = a\gamma$). -/
@[expose] noncomputable def ptModelEigenvalue (n : ℕ) (γ ω : ℝ) : ℝ :=
  ((n : ℝ) + 1) * γ / 2 + ω ^ 2 / (2 * ((n : ℝ) + 1) * γ)
theorem ptModelEigenvalue_def (n : ℕ) (γ ω : ℝ) :
    ptModelEigenvalue n γ ω = ((n : ℝ) + 1) * γ / 2 + ω ^ 2 / (2 * ((n : ℝ) + 1) * γ) := rfl
/-- For $k = (2n + 1)b$, the NU quadratic holds iff $E = \mathtt{ptModelEigenvalueGeneral}$. -/
theorem ptModel_eigenvalue_general_iff (n : ℕ) {a b γ ω E : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0) :
    (let k : ℝ := (2 * (n : ℝ) + 1) * b; let c : ℝ := 2 * a * b + b * γ - 2 * b * E
    let d : ℝ := E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2
    γ ^ 2 * k ^ 2 - (4 * b ^ 2 - 2 * c * γ) * k + (c ^ 2 - 4 * b ^ 2 * d) = 0) ↔
      E = ptModelEigenvalueGeneral n a b γ ω := by
  dsimp only; have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show γ ^ 2 * ((2 * (n : ℝ) + 1) * b) ^ 2 - (4 * b ^ 2 - 2 * (2 * a * b + b * γ -
        2 * b * E) * γ) * ((2 * (n : ℝ) + 1) * b) + ((2 * a * b + b * γ - 2 * b * E) ^ 2 -
        4 * b ^ 2 * (E ^ 2 + a ^ 2 + b - 2 * a * E - ω ^ 2)) =
      -(8 * b ^ 2 * ((n : ℝ) + 1) * γ) * (E - ptModelEigenvalueGeneral n a b γ ω) by
      rw [ptModelEigenvalueGeneral_def]; field_simp; ring, mul_eq_zero, sub_eq_zero]
  simp [hb, hn1, hγ]
/-- Separation between the reduced and general eigenvalue formulas whenever $b \neq a\gamma$
(for $b, \gamma \neq 0$). -/
theorem ptModel_eigenvalue_literal_ne (n : ℕ) {a b γ ω : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    (hba : b ≠ a * γ) :
    ptModelEigenvalue n γ ω ≠ ptModelEigenvalueGeneral n a b γ ω ∧
      ¬ (let E : ℝ := ptModelEigenvalue n γ ω; let k : ℝ := (2 * (n : ℝ) + 1) * b
        let c : ℝ := 2 * a * b + b * γ - 2 * b * E
        let pi : ℂ[X] := -(C (b : ℂ) * X + C (((c + k * γ) / (2 * b) : ℝ) : ℂ))
        Polynomial.nikiforovUvarovSigmaBar (ptModelSigma γ) (ptModelTauTilde γ)
          (ptModelSigmaTilde a b γ ω E) pi = C ((k - b : ℝ) : ℂ) * ptModelSigma γ) := by
  have hne : ptModelEigenvalue n γ ω ≠ ptModelEigenvalueGeneral n a b γ ω := fun heq ↦ by
    rw [ptModelEigenvalue_def, ptModelEigenvalueGeneral_def] at heq
    have h1 := congrArg (· * γ) (show a - b / γ = 0 by linarith)
    field_simp at h1; exact hba (by linarith)
  exact ⟨hne, by
    dsimp only; rwa [ptModel_sigmaBar_eq_iff hb, ptModel_eigenvalue_general_iff n hb hγ]⟩
/-- Branch selection ($b = a\gamma, E = E_n$) for $k_+ = (2n + 1)b$ and $k_- = (2n + 1)b$. -/
theorem ptModel_kPlus_eq_iff (n : ℕ) {a b γ ω : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    (hba : b = a * γ) :
    (ptModelKPlus a b γ ω (ptModelEigenvalue n γ ω) = (2 * (n : ℝ) + 1) * b ↔
        ω ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * γ ^ 2) ∧
      (ptModelKMinus a b γ ω (ptModelEigenvalue n γ ω) = (2 * (n : ℝ) + 1) * b ↔
        ((n : ℝ) + 1) ^ 2 * γ ^ 2 ≤ ω ^ 2) := by
  set E := ptModelEigenvalue n γ ω; set Δ := ((n : ℝ) + 1) ^ 2 * γ ^ 2 - ω ^ 2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt : Real.sqrt ((b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2) =
      |Δ| / (2 * ((n : ℝ) + 1)) := by
    rw [show (b - a * γ + E * γ) ^ 2 - γ ^ 2 * ω ^ 2 = (Δ / (2 * ((n : ℝ) + 1))) ^ 2 by
        rw [hba]; dsimp only [E, Δ]; rw [ptModelEigenvalue_def]; field_simp; ring,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (mul_pos two_pos hn1)]
  have hden : ((n : ℝ) + 1) * γ ^ 2 ≠ 0 := mul_ne_zero hn1.ne' (pow_ne_zero 2 hγ)
  rw [← sub_eq_zero, ← sub_eq_zero (b := (2 * (n : ℝ) + 1) * b),
    show ptModelKPlus a b γ ω E - (2 * (n : ℝ) + 1) * b =
        b * (|Δ| - Δ) / (((n : ℝ) + 1) * γ ^ 2) by
      rw [ptModelKPlus_def, hsqrt, hba]; dsimp only [E, Δ]
      rw [ptModelEigenvalue_def]; field_simp; ring,
    show ptModelKMinus a b γ ω E - (2 * (n : ℝ) + 1) * b = -(b * (|Δ| + Δ) /
        (((n : ℝ) + 1) * γ ^ 2)) by
      rw [ptModelKMinus_def, hsqrt, hba]; dsimp only [E, Δ]
      rw [ptModelEigenvalue_def]; field_simp; ring]
  simp only [hb, hden, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, or_false, false_or,
    sub_eq_zero, add_eq_zero_iff_eq_neg, abs_eq_self, abs_eq_neg_self]
  simp [Δ, sub_nonneg]
/-- Exponent shift $\delta_0 = E_n - (n + 1)\gamma$ for the gauge factor and Laguerre
parameter. -/
@[expose] noncomputable def ptModelDelta0 (n : ℕ) (γ ω : ℝ) : ℝ :=
  ptModelEigenvalue n γ ω - ((n : ℝ) + 1) * γ
theorem ptModelDelta0_def (n : ℕ) (γ ω : ℝ) :
    ptModelDelta0 n γ ω = ptModelEigenvalue n γ ω - ((n : ℝ) + 1) * γ := rfl
/-- Nikiforov-Uvarov gauge prefactor $\theta(z) = e^{-az}(1+\gamma z)^{\delta_0/\gamma}$. -/
@[expose] noncomputable def ptModelTheta (a γ δ₀ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ ((δ₀ / γ : ℝ) : ℂ)
theorem ptModelTheta_def (a γ δ₀ : ℝ) (z : ℂ) : ptModelTheta a γ δ₀ z =
    Complex.exp (-(a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ ((δ₀ / γ : ℝ) : ℂ) := rfl
/-- Linear Nikiforov-Uvarov polynomial $\pi(z) = -b z - \frac{c + k_+ \gamma}{2 b}$. -/
@[expose] noncomputable def ptModelPi (a b γ ω E : ℝ) (z : ℂ) : ℂ := -(b : ℂ) * z -
  (((2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) / (2 * b) : ℝ) : ℂ)
theorem ptModelPi_def (a b γ ω E : ℝ) (z : ℂ) : ptModelPi a b γ ω E z = -(b : ℂ) * z -
    (((2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) / (2 * b) : ℝ) : ℂ) := rfl
/-- Linear Nikiforov-Uvarov polynomial
$\tau(z) = -2 b z - \frac{c + k_+ \gamma}{b} + \gamma$ (`main.tex:248`). -/
@[expose] noncomputable def ptModelTau (a b γ ω E : ℝ) (z : ℂ) : ℂ :=
  (ptModelTauTilde γ).eval z + 2 * ptModelPi a b γ ω E z
theorem ptModelTau_def (a b γ ω E : ℝ) (z : ℂ) : ptModelTau a b γ ω E z =
    (ptModelTauTilde γ).eval z + 2 * ptModelPi a b γ ω E z := rfl
/-- Closed-form evaluation of `ptModelTau` matching Eq. (4.10) (`main.tex:248`). -/
theorem ptModelTau_eval (a b γ ω E : ℝ) (z : ℂ) :
    ptModelTau a b γ ω E z = -2 * (b : ℂ) * z -
      (((2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) / b : ℝ) : ℂ) +
      (γ : ℂ) := by
  rw [ptModelTau_def, ptModelTauTilde_def, ptModelPi_def, eval_C]
  push_cast
  ring
/-- Constant complex derivative $\tau'(z) = -2 b$. -/
theorem ptModelTau_deriv (a b γ ω E : ℝ) (z : ℂ) :
    deriv (ptModelTau a b γ ω E) z = -2 * (b : ℂ) := by
  let c₀ : ℂ := (γ : ℂ) -
    (((2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) / b : ℝ) : ℂ)
  have hf : ptModelTau a b γ ω E = fun w : ℂ ↦ c₀ + (-2 * (b : ℂ)) * w := by
    ext w; rw [ptModelTau_eval]; dsimp only [c₀]; ring
  rw [hf]
  exact (hasDerivAt_linear c₀ (-2 * (b : ℂ)) z).deriv
/-- Sign criterion $-2 b < 0 \iff 0 < b$ for a negative derivative of $\tau$. -/
theorem ptModelTau_deriv_neg_iff (b : ℝ) : -2 * b < 0 ↔ 0 < b :=
  ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
/-- Under $b = a \gamma$, $E = E_n$, and branch condition $\omega^2 \le (n+1)^2 \gamma^2$, the
parameter $\delta_0 = a - \frac{c + k_+ \gamma}{2 b}$ of Eq. (4.12) equals
`ptModelDelta0 n γ ω`. -/
theorem ptModelDelta0_eq (n : ℕ) {a b γ ω : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0) (hba : b = a * γ)
    (hω : ω ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * γ ^ 2) :
    a - (2 * a * b + b * γ - 2 * b * ptModelEigenvalue n γ ω +
        ptModelKPlus a b γ ω (ptModelEigenvalue n γ ω) * γ) / (2 * b) =
      ptModelDelta0 n γ ω := by
  rw [(ptModel_kPlus_eq_iff n hb hγ hba).1.mpr hω, ptModelDelta0_def]
  field_simp [hb]
  ring
private lemma hasDerivAt_ptModelTheta (a γ δ₀ : ℝ) (hγ : γ ≠ 0) {z : ℂ}
    (hz : 1 + (γ : ℂ) * z ∈ slitPlane) : HasDerivAt (ptModelTheta a γ δ₀)
      ((-(a : ℂ) + (δ₀ : ℂ) / (1 + (γ : ℂ) * z)) * ptModelTheta a γ δ₀ z) z := by
  have hv_ne := slitPlane_ne_zero hz
  refine ((hasDerivAt_cexp_mul (-(a : ℂ)) z).fun_mul
    ((hasDerivAt_linear 1 (γ : ℂ) z).cpow_const (c := ((δ₀ / γ : ℝ) : ℂ)) hz)).congr_deriv ?_
  rw [ptModelTheta_def, cpow_sub _ _ hv_ne, cpow_one]
  push_cast; field_simp [hv_ne, ofReal_ne_zero.mpr hγ]
private lemma ptModelTheta_ne_zero (a γ δ₀ : ℝ) {z : ℂ}
    (hz : 1 + (γ : ℂ) * z ∈ slitPlane) : ptModelTheta a γ δ₀ z ≠ 0 := by
  rw [ptModelTheta_def]
  exact mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero hz)))
/-- Log-derivative relation $\sigma\theta' = \pi\theta$: for $b, \gamma, z \neq 0$ and
$\delta_0 = a - \frac{c + k_+ \gamma}{2 b}$, $\sigma\theta' = \pi\theta$ holds iff
$b = a\gamma$. -/
theorem ptModel_theta_logDeriv_iff {a b γ ω E : ℝ} {z : ℂ} (hb : b ≠ 0) (hγ : γ ≠ 0)
    (hz0 : z ≠ 0) (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    (let δ₀ : ℝ := a - (2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) / (2 * b)
    ptModelVfZ γ z * deriv (ptModelTheta a γ δ₀) z =
      ptModelPi a b γ ω E z * ptModelTheta a γ δ₀ z) ↔ b = a * γ := by
  dsimp only; set δ₀ := a - (2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) / (2 * b)
  have h2b : (2 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hb)
  have hcof : (((2 * a * b + b * γ - 2 * b * E + ptModelKPlus a b γ ω E * γ) /
      (2 * b) : ℝ) : ℂ) = (a : ℂ) - (δ₀ : ℂ) := by
    dsimp only [δ₀]; push_cast; field_simp [h2b]; ring
  rw [(hasDerivAt_ptModelTheta a γ δ₀ hγ hz).deriv, ptModelVfZ_def, ptModelPi_def, hcof,
    show (1 + (γ : ℂ) * z) * ((-(a : ℂ) + (δ₀ : ℂ) / (1 + (γ : ℂ) * z)) *
        ptModelTheta a γ δ₀ z) =
      (-(a : ℂ) * (γ : ℂ) * z - ((a : ℂ) - (δ₀ : ℂ))) * ptModelTheta a γ δ₀ z by
        field_simp [slitPlane_ne_zero hz]; ring,
    mul_left_inj' (ptModelTheta_ne_zero a γ δ₀ hz)]
  refine ⟨fun h ↦ ofReal_injective ?_, fun h ↦ by rw [h]; push_cast; ring⟩
  have hz_eq := (mul_eq_zero.mp (show ((b : ℂ) - (a : ℂ) * (γ : ℂ)) * z = 0 by
    linear_combination h)).resolve_right hz0
  push_cast; linear_combination hz_eq

/-! ### Rodrigues Formula, Laguerre Solutions, Errata, and Dirac Verification -/

/-- Rodrigues weight $\rho(z) = e^{-2az}(1+\gamma z)^{2\delta_0/\gamma}$. -/
@[expose] noncomputable def ptModelWeight (a γ δ₀ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(2 * (a : ℂ) * z)) * (1 + (γ : ℂ) * z) ^ ((2 * δ₀ / γ : ℝ) : ℂ)
theorem ptModelWeight_def (a γ δ₀ : ℝ) (z : ℂ) : ptModelWeight a γ δ₀ z =
    Complex.exp (-(2 * (a : ℂ) * z)) * (1 + (γ : ℂ) * z) ^ ((2 * δ₀ / γ : ℝ) : ℂ) := rfl
/-- Pearson equation $\sigma \rho' = (\tau - \sigma') \rho$ for `ptModelWeight` on
$1 + \gamma z \in \mathbb{C} \setminus (-\infty, 0]$ under $b = a\gamma$ and
$\omega^2 \le (n + 1)^2 \gamma^2$. -/
theorem ptModelWeight_pearson (n : ℕ) {a b γ ω : ℝ} (hb : b ≠ 0) (hγ : γ ≠ 0) (hba : b = a * γ)
    (hω : ω ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * γ ^ 2) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    (ptModelSigma γ).eval z * deriv (ptModelWeight a γ (ptModelDelta0 n γ ω)) z =
      (ptModelTau a b γ ω (ptModelEigenvalue n γ ω) z - (ptModelSigma γ).derivative.eval z) *
        ptModelWeight a γ (ptModelDelta0 n γ ω) z := by
  let δ₀ := ptModelDelta0 n γ ω
  have hv_ne := slitPlane_ne_zero hz
  have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  have hd : HasDerivAt (ptModelWeight a γ δ₀)
      ((-(2 * (a : ℂ)) + 2 * (δ₀ : ℂ) / (1 + (γ : ℂ) * z)) * ptModelWeight a γ δ₀ z) z := by
    have hexp : HasDerivAt (fun w : ℂ ↦ cexp (-(2 * (a : ℂ) * w)))
        (-(2 * (a : ℂ)) * cexp (-(2 * (a : ℂ) * z))) z := by
      simpa [mul_assoc] using hasDerivAt_cexp_mul (-(2 * (a : ℂ))) z
    refine (hexp.fun_mul ((hasDerivAt_linear 1 (γ : ℂ) z).cpow_const
      (c := ((2 * δ₀ / γ : ℝ) : ℂ)) hz)).congr_deriv ?_
    rw [ptModelWeight_def, cpow_sub _ _ hv_ne, cpow_one]
    push_cast
    field_simp [hv_ne, hγc]
  have hk := (ptModel_kPlus_eq_iff n hb hγ hba).1.mpr hω
  have hσ_d : (ptModelSigma γ).derivative.eval z = (γ : ℂ) := by
    simp [ptModelSigma_def]
  rw [hd.deriv, ptModelTau_eval, hk, hσ_d, ptModelSigma_def, eval_add, eval_one, eval_mul, eval_C,
    eval_X]
  dsimp only [δ₀]
  rw [ptModelDelta0_def, hba]
  push_cast
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr fun ha ↦ hb (by simp [hba, ha])
  field_simp [hv_ne, hγc, hac]
  ring
/-- Literal Rodrigues expression $y_{1n}^{\mathrm{lit}}(z)$ with exponent
$(2\delta_0 + n)/\gamma$. -/
noncomputable def ptModelY1Literal (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) : ℂ :=
  B * Complex.exp (2 * (a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ) *
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-(2 * (a : ℂ) * w)) *
      (1 + (γ : ℂ) * w) ^ (((2 * δ₀ + (n : ℝ)) / γ : ℝ) : ℂ)) z
theorem ptModelY1Literal_def (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) : ptModelY1Literal n a γ δ₀ B z =
    B * Complex.exp (2 * (a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ) *
      iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-(2 * (a : ℂ) * w)) *
        (1 + (γ : ℂ) * w) ^ (((2 * δ₀ + (n : ℝ)) / γ : ℝ) : ℂ)) z := by rw [ptModelY1Literal]
/-- Repaired Rodrigues factor $y_{1n}^{\mathrm{rep}}(z)$ with exponent
$(2\delta_0 + n\gamma)/\gamma$. -/
noncomputable def ptModelY1Repaired (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) : ℂ :=
  B * Complex.exp (2 * (a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ) *
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-(2 * (a : ℂ) * w)) *
      (1 + (γ : ℂ) * w) ^ (((2 * δ₀ + (n : ℝ) * γ) / γ : ℝ) : ℂ)) z
theorem ptModelY1Repaired_def (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) : ptModelY1Repaired n a γ δ₀ B z =
    B * Complex.exp (2 * (a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ) *
      iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-(2 * (a : ℂ) * w)) *
        (1 + (γ : ℂ) * w) ^ (((2 * δ₀ + (n : ℝ) * γ) / γ : ℝ) : ℂ)) z := by
  rw [ptModelY1Repaired]
/-- Literal upper-component complex solution $\xi_{1n}^{\mathrm{lit}}(z) =
\theta(z) y_{1n}^{\mathrm{lit}}(z)$. -/
@[expose] noncomputable def ptModelXi1Literal (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) : ℂ :=
  ptModelTheta a γ δ₀ z * ptModelY1Literal n a γ δ₀ B z
theorem ptModelXi1Literal_def (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) :
    ptModelXi1Literal n a γ δ₀ B z = ptModelTheta a γ δ₀ z * ptModelY1Literal n a γ δ₀ B z := rfl
/-- Repaired upper-component complex solution $\xi_{1n}^{\mathrm{rep}}(z) =
\theta(z) y_{1n}^{\mathrm{rep}}(z)$. -/
@[expose] noncomputable def ptModelXi1Repaired (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) : ℂ :=
  ptModelTheta a γ δ₀ z * ptModelY1Repaired n a γ δ₀ B z
theorem ptModelXi1Repaired_def (n : ℕ) (a γ δ₀ : ℝ) (B z : ℂ) :
    ptModelXi1Repaired n a γ δ₀ B z =
      ptModelTheta a γ δ₀ z * ptModelY1Repaired n a γ δ₀ B z := rfl
/-- Separation between the literal and repaired Rodrigues formulas for $y_{1n}$ and $\xi_{1n}$
at $n = 1, z = 0$ when $\gamma \neq 0, 1$ and $B \neq 0$. -/
theorem ptModel_y1_literal_ne_repaired (a γ δ₀ : ℝ) (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) {B : ℂ}
    (hB : B ≠ 0) : ptModelY1Literal 1 a γ δ₀ B 0 ≠ ptModelY1Repaired 1 a γ δ₀ B 0 ∧
      ptModelXi1Literal 1 a γ δ₀ B 0 ≠ ptModelXi1Repaired 1 a γ δ₀ B 0 := by
  have hslit : (1 : ℂ) + (γ : ℂ) * 0 ∈ slitPlane := by simp [mem_slitPlane_iff]
  have hderiv : ∀ c : ℂ, deriv (fun w : ℂ ↦ cexp (-(2 * (a : ℂ) * w)) *
      (1 + (γ : ℂ) * w) ^ c) 0 = c * (γ : ℂ) - 2 * (a : ℂ) := fun c ↦ by
    have hexp : HasDerivAt (fun w : ℂ ↦ cexp (-(2 * (a : ℂ) * w))) (-(2 * (a : ℂ))) 0 := by
      simpa [mul_assoc] using hasDerivAt_cexp_mul (-(2 * (a : ℂ))) 0
    rw [(hexp.fun_mul ((hasDerivAt_linear 1 (γ : ℂ) 0).cpow_const (c := c) hslit)).deriv]
    simp; ring
  have hy_ne : ptModelY1Literal 1 a γ δ₀ B 0 ≠ ptModelY1Repaired 1 a γ δ₀ B 0 := fun heq ↦ by
    simp only [ptModelY1Literal_def, ptModelY1Repaired_def, iteratedDeriv_one, hderiv, mul_zero,
      exp_zero, mul_one, add_zero, one_cpow, Nat.cast_one] at heq
    have hc := mul_left_cancel₀ hB heq; push_cast at hc; field_simp [ofReal_ne_zero.mpr hγ] at hc
    exact hγ1 (ofReal_injective (by push_cast; linear_combination -hc))
  exact ⟨hy_ne, fun hxi ↦ hy_ne (mul_left_cancel₀ (ptModelTheta_ne_zero a γ δ₀ hslit) hxi)⟩
/-- Representation of `ptModelY1Repaired` in terms of the generalized Laguerre polynomial. -/
theorem ptModel_y1_repaired_eq_genLaguerre (n : ℕ) (a : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (δ₀ : ℝ)
    (B : ℂ) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    ptModelY1Repaired n a γ δ₀ B z = B * (γ : ℂ) ^ n * (n ! : ℂ) *
      (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval
        (2 * (a : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z)) := by
  have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have hinv : (1 + (γ : ℂ) * z) ^ ((2 * δ₀ / γ : ℝ) : ℂ) *
      (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ) = 1 := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hz), add_neg_cancel, cpow_zero]
  have hexp : cexp (2 * (a : ℂ) * z) * cexp (-(2 * (a : ℂ) * z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [ptModelY1Repaired_def, show (fun w : ℂ ↦ cexp (-(2 * (a : ℂ) * w)) *
        (1 + (γ : ℂ) * w) ^ (((2 * δ₀ + (n : ℝ) * γ) / γ : ℝ) : ℂ)) =
      (fun w : ℂ ↦ (1 + (γ : ℂ) * w) ^ ((n : ℂ) + ((2 * δ₀ / γ : ℝ) : ℂ)) *
        cexp (-(2 * (a : ℂ) * w))) by
      ext w; rw [mul_comm]; congr 2; push_cast; field_simp [hγc]; ring,
    iteratedDeriv_affine_cpow_mul_exp_eq_genLaguerre
      (a : ℂ) (γ : ℂ) ((2 * δ₀ / γ : ℝ) : ℂ) hγc n hz]
  rw [show B * cexp (2 * (a : ℂ) * z) * (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ) *
        ((γ : ℂ) ^ n * (n ! : ℂ) * (1 + (γ : ℂ) * z) ^ ((2 * δ₀ / γ : ℝ) : ℂ) *
          cexp (-(2 * (a : ℂ) * z)) * (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval
            (2 * (a : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z))) =
      B * (γ : ℂ) ^ n * (n ! : ℂ) * (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval
          (2 * (a : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z)) *
        (cexp (2 * (a : ℂ) * z) * cexp (-(2 * (a : ℂ) * z))) *
        ((1 + (γ : ℂ) * z) ^ ((2 * δ₀ / γ : ℝ) : ℂ) *
          (1 + (γ : ℂ) * z) ^ (-(2 * δ₀ / γ : ℝ) : ℂ)) by ring,
    hexp, hinv, mul_one, mul_one]
/-- Laguerre representation of `ptModelXi1Repaired`. -/
theorem ptModel_xi1_repaired_eq_genLaguerre (n : ℕ) (a : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (δ₀ : ℝ)
    (B : ℂ) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    ptModelXi1Repaired n a γ δ₀ B z = B * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (-(a : ℂ) * z) *
      (1 + (γ : ℂ) * z) ^ ((δ₀ / γ : ℝ) : ℂ) *
      (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval
        (2 * (a : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * z)) := by
  rw [ptModelXi1Repaired_def, ptModelTheta_def, ptModel_y1_repaired_eq_genLaguerre n a hγ δ₀ B hz]
  ring
private noncomputable def ptModelXi1Lag (n : ℕ) (a γ ω : ℝ) (B w : ℂ) : ℂ :=
  let δ₀ : ℝ := ptModelDelta0 n γ ω
  B * (γ : ℂ) ^ n * (n ! : ℂ) * cexp (-(a : ℂ) * w) * (1 + (γ : ℂ) * w) ^ ((δ₀ / γ : ℝ) : ℂ) *
    (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * w))
private lemma ptModelXi1Z_deriv_and_ode (n : ℕ) {a b γ ω : ℝ} (hγ : γ ≠ 0) (hb : b = a * γ)
    (B : ℂ) : let δ₀ := ptModelDelta0 n γ ω; let μ : ℂ := ((2 * δ₀ / γ : ℝ) : ℂ)
    let σ := fun w : ℂ ↦ 1 + (γ : ℂ) * w; let s := fun w : ℂ ↦ 2 * (a : ℂ) / (γ : ℂ) * σ w
    (∀ w, σ w ∈ slitPlane → HasDerivAt (ptModelXi1Lag n a γ ω B) (B * (γ : ℂ) ^ n * (n ! : ℂ) *
      cexp (-(a : ℂ) * w) * σ w ^ ((δ₀ / γ : ℝ) : ℂ) * ((-(a : ℂ) + (δ₀ : ℂ) / σ w) *
        (genLaguerre ℂ μ n).eval (s w) + 2 * (a : ℂ) * (genLaguerre ℂ μ n).derivative.eval (s w)))
      w) ∧
    (∀ z, σ z ∈ slitPlane → DifferentiableAt ℂ (deriv (ptModelXi1Lag n a γ ω B)) z ∧
      iteratedDeriv 2 (ptModelXi1Lag n a γ ω B) z +
        ((ptModelTauTilde γ).eval z / (ptModelSigma γ).eval z) *
          deriv (ptModelXi1Lag n a γ ω B) z +
        ((ptModelSigmaTilde a b γ ω (ptModelEigenvalue n γ ω : ℂ)).eval z /
          (ptModelSigma γ).eval z ^ 2) * ptModelXi1Lag n a γ ω B z = 0) := by
  intro δ₀ μ σ sFun; have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  let θ : ℂ → ℂ := fun w ↦ B * (γ : ℂ) ^ n * (n ! : ℂ) * ptModelTheta a γ δ₀ w
  let q : ℂ → ℂ := fun w ↦ -(a : ℂ) + (δ₀ : ℂ) / σ w; let θ' : ℂ → ℂ := fun w ↦ q w * θ w
  let y : ℂ → ℂ := fun w ↦ (genLaguerre ℂ μ n).eval (sFun w)
  let y' : ℂ → ℂ := fun w ↦ 2 * (a : ℂ) * (genLaguerre ℂ μ n).derivative.eval (sFun w)
  let piFun : ℂ → ℂ := fun w ↦ -((a : ℂ) * (γ : ℂ)) * w - ((a : ℂ) - (δ₀ : ℂ))
  have hξ_eq : ptModelXi1Lag n a γ ω B = fun w ↦ θ w * y w := by
    ext w; dsimp only [ptModelXi1Lag, θ, y, sFun, σ]; rw [ptModelTheta_def]; ring
  have hθ_at : ∀ z, σ z ∈ slitPlane → HasDerivAt θ (θ' z) z := fun z hz ↦
    ((hasDerivAt_ptModelTheta a γ δ₀ hγ hz).const_mul (B * (γ : ℂ) ^ n * (n ! : ℂ))).congr_deriv
      (by dsimp only [θ', q, σ]; ring)
  have hs_at : ∀ z, HasDerivAt sFun (2 * (a : ℂ)) z := fun z ↦
    ((hasDerivAt_linear 1 (γ : ℂ) z).const_mul (2 * (a : ℂ) / (γ : ℂ))).congr_deriv
      (by field_simp [hγc])
  have hy_at : ∀ z, HasDerivAt y (y' z) z := fun z ↦ by
    simpa only [y, y', mul_comm, Function.comp_def] using
      ((genLaguerre ℂ μ n).hasDerivAt (sFun z)).comp z (hs_at z)
  refine ⟨fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hξ_eq]; exact ((hθ_at w hw).fun_mul (hy_at w)).congr_deriv
      (by dsimp only [θ', q, θ, y, y']; rw [ptModelTheta_def]; ring)
  · have hv_ne' : 1 + (γ : ℂ) * z ≠ 0 := slitPlane_ne_zero hz; have hv_ne : σ z ≠ 0 := hv_ne'
    have hθ := hθ_at z hz; have hy := hy_at z
    have hq : HasDerivAt q (-((δ₀ : ℂ) * (γ : ℂ)) / σ z ^ 2) z :=
      ((hasDerivAt_const z (-(a : ℂ))).fun_add ((hasDerivAt_const z (δ₀ : ℂ)).fun_div
        (hasDerivAt_linear 1 (γ : ℂ) z) hv_ne')).congr_deriv (by ring)
    have hθ' : HasDerivAt θ' (-((δ₀ : ℂ) * (γ : ℂ)) / σ z ^ 2 * θ z + q z * θ' z) z := by
      simpa only [θ'] using hq.fun_mul hθ
    have hy' : HasDerivAt y' ((2 * (a : ℂ)) ^ 2 *
        (genLaguerre ℂ μ n).derivative.derivative.eval (sFun z)) z :=
      ((((genLaguerre ℂ μ n).derivative.hasDerivAt (sFun z)).comp z (hs_at z)).const_mul
        (2 * (a : ℂ))).congr_deriv (by ring)
    have hlog : σ z * θ' z = piFun z * θ z := by
      dsimp only [σ, θ', q, piFun]; field_simp [hv_ne']; ring
    have hlog' : σ z * (-((δ₀ : ℂ) * (γ : ℂ)) / σ z ^ 2 * θ z + q z * θ' z) + (γ : ℂ) * θ' z =
        -((a : ℂ) * (γ : ℂ)) * θ z + piFun z * θ' z := by
      dsimp only [σ, θ', q, piFun]; field_simp [hv_ne']; ring
    let tauT : ℂ → ℂ := fun w ↦ (ptModelTauTilde γ).eval w
    let sigT : ℂ → ℂ := fun w ↦ (ptModelSigmaTilde a b γ ω (ptModelEigenvalue n γ ω : ℂ)).eval w
    have hdiv : sigT z + piFun z ^ 2 + piFun z * (tauT z - (γ : ℂ)) + -((a : ℂ) * (γ : ℂ)) * σ z =
        (2 * (n : ℂ) * (a : ℂ) * (γ : ℂ)) * σ z := by
      dsimp only [sigT, tauT, δ₀, piFun, σ]; rw [hb, ptModelDelta0_def, ptModelEigenvalue_def,
        ptModelSigmaTilde_def, ptModelC_def, ptModelD_def, ptModelTauTilde_def]
      simp only [eval_sub, eval_neg, eval_mul, eval_C, eval_pow, eval_X]; push_cast
      field_simp [hγc, hn1]; ring
    have hode : σ z * ((2 * (a : ℂ)) ^ 2 * (genLaguerre ℂ μ n).derivative.derivative.eval
          (sFun z)) + (tauT z + 2 * piFun z) * y' z + (2 * (n : ℂ) * (a : ℂ) * (γ : ℂ)) * y z =
        0 := by
      have hlag := congrArg (· * (2 * (a : ℂ) * (γ : ℂ)))
        (congrArg (eval (sFun z)) (genLaguerre_ode ℂ μ n))
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero, zero_mul] at hlag
      rw [show tauT z + 2 * piFun z = (γ : ℂ) * (μ + 1 - sFun z) by
        dsimp only [tauT, piFun, μ, sFun, σ, δ₀]; rw [ptModelTauTilde_def, eval_C,
          ptModelDelta0_def, ptModelEigenvalue_def]; push_cast; field_simp [hγc, hn1]; ring]
      dsimp only [σ, sFun, y', y] at hlag ⊢; rw [← hlag]; field_simp [hγc]
    have hξ_d_ev : deriv (ptModelXi1Lag n a γ ω B) =ᶠ[𝓝 z] (fun w ↦ θ' w * y w + θ w * y' w) := by
      filter_upwards [(isOpen_slitLinear γ).mem_nhds hz] with w hw
      rw [hξ_eq]; exact ((hθ_at w hw).fun_mul (hy_at w)).deriv
    have hξ_d_has := (NikiforovUvarov.hasDerivAt_gauge (σ := σ) (tauTilde := tauT)
      (sigmaTilde := sigT) hθ hθ' hy hy' hlog hlog').2.1.congr_of_eventuallyEq hξ_d_ev
    have h0 := congrArg (· / σ z ^ 2) (NikiforovUvarov.hasDerivAt_hypergeometric_reduction
      (σ := σ) (tauTilde := tauT) (sigmaTilde := sigT) hθ hθ' hy hy' hlog hlog' hdiv hode)
    rw [zero_div] at h0; refine ⟨hξ_d_has.differentiableAt, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, hξ_d_has.deriv, hξ_d_ev.self_of_nhds, hξ_eq,
      show (ptModelSigma γ).eval z = σ z by simp [ptModelSigma_def, σ], ← h0]
    dsimp only [tauT, sigT]; field_simp [hv_ne]
/-- The Laguerre expression $\xi_{1n}(z)$ solves the complex decoupled ODE under $b = a\gamma$
and $E = E_n$. -/
theorem ptModel_xi1_solves_ode_z (n : ℕ) {a b γ ω : ℝ} (hγ : γ ≠ 0) (hb : b = a * γ) (B : ℂ)
    {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    let E : ℂ := (ptModelEigenvalue n γ ω : ℂ); let δ₀ : ℝ := ptModelDelta0 n γ ω
    let ξz : ℂ → ℂ := fun w ↦ B * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (-(a : ℂ) * w) *
      (1 + (γ : ℂ) * w) ^ ((δ₀ / γ : ℝ) : ℂ) *
      (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * (1 + (γ : ℂ) * w))
    iteratedDeriv 2 ξz z + ((ptModelTauTilde γ).eval z / (ptModelSigma γ).eval z) * deriv ξz z +
      ((ptModelSigmaTilde a b γ ω E).eval z / (ptModelSigma γ).eval z ^ 2) * ξz z = 0 :=
  ((ptModelXi1Z_deriv_and_ode n hγ hb B).2 z hz).2
/-- `ptModelXi1Repaired` solves the complex decoupled ODE under $b = a\gamma$ and $E = E_n$. -/
theorem ptModel_xi1Repaired_solves_ode_z (n : ℕ) {a b γ ω : ℝ} (hγ : γ ≠ 0) (hb : b = a * γ)
    (B : ℂ) {z : ℂ} (hz : 1 + (γ : ℂ) * z ∈ Complex.slitPlane) :
    let ξz : ℂ → ℂ := ptModelXi1Repaired n a γ (ptModelDelta0 n γ ω) B
    iteratedDeriv 2 ξz z + ((ptModelTauTilde γ).eval z / (ptModelSigma γ).eval z) * deriv ξz z +
      ((ptModelSigmaTilde a b γ ω (ptModelEigenvalue n γ ω : ℂ)).eval z /
        (ptModelSigma γ).eval z ^ 2) * ξz z = 0 := by
  have hev : ptModelXi1Repaired n a γ (ptModelDelta0 n γ ω) B =ᶠ[𝓝 z]
      ptModelXi1Lag n a γ ω B := by
    filter_upwards [(isOpen_slitLinear γ).mem_nhds hz] with w hw
    exact ptModel_xi1_repaired_eq_genLaguerre n a hγ (ptModelDelta0 n γ ω) B hw
  dsimp only; rw [hev.iteratedDeriv_eq, hev.deriv_eq, hev.self_of_nhds]
  exact ((ptModelXi1Z_deriv_and_ode n hγ hb B).2 z hz).2
/-- Upper spinor component $\psi_{1n}(x)$ in real coordinates. -/
noncomputable def ptModelPsi1 (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) : ℂ :=
  let δ₀ : ℝ := ptModelDelta0 n γ ω; let v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
  B * (ω : ℂ) * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (a : ℂ) * (x : ℂ)) *
    v ^ (((2 * δ₀ - γ) / (2 * γ) : ℝ) : ℂ) *
    (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * v)
theorem ptModelPsi1_def (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) : ptModelPsi1 n a γ ω B x =
    let δ₀ : ℝ := ptModelDelta0 n γ ω; let v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
    B * (ω : ℂ) * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (a : ℂ) * (x : ℂ)) *
      v ^ (((2 * δ₀ - γ) / (2 * γ) : ℝ) : ℂ) *
      (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * v) := by
  rw [ptModelPsi1]
/-- Repaired lower spinor component $\psi_{2n}(x)$ solving the coupled Dirac system. -/
noncomputable def ptModelPsi2Repaired (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) : ℂ :=
  let δ₀ : ℝ := ptModelDelta0 n γ ω; let v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
  (B * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (a : ℂ) * (x : ℂ)) *
      v ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) / 2) *
    ((2 * (ω : ℂ) ^ 2 / (v * ((n : ℂ) + 1) * (γ : ℂ)) - 4 * (a : ℂ)) *
        (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * v) -
      4 * (a : ℂ) * (if n = 0 then 0 else
        (genLaguerre ℂ (((2 * δ₀ + γ) / γ : ℝ) : ℂ) (n - 1)).eval (2 * (a : ℂ) / (γ : ℂ) * v)))
theorem ptModelPsi2Repaired_def (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) :
    ptModelPsi2Repaired n a γ ω B x = let δ₀ : ℝ := ptModelDelta0 n γ ω
      let v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
      (B * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (a : ℂ) * (x : ℂ)) *
          v ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) / 2) *
        ((2 * (ω : ℂ) ^ 2 / (v * ((n : ℂ) + 1) * (γ : ℂ)) - 4 * (a : ℂ)) *
            (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * v) -
          4 * (a : ℂ) * (if n = 0 then 0 else (genLaguerre ℂ (((2 * δ₀ + γ) / γ : ℝ) : ℂ)
            (n - 1)).eval (2 * (a : ℂ) / (γ : ℂ) * v))) := by rw [ptModelPsi2Repaired]
/-- Literal lower spinor component $\psi_{2n}^{\mathrm{lit}}(x)$ with the extra $n!$ factor,
shifted leading coefficient, and unguarded $L_{n-1}$ index. -/
noncomputable def ptModelPsi2Literal (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) : ℂ :=
  let δ₀ : ℝ := ptModelDelta0 n γ ω; let v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
  (B * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (a : ℂ) * (x : ℂ)) *
      v ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) * (n ! : ℂ) / 2) *
    (((((1 + (n : ℂ)) ^ 2 * (γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) / (v * ((n : ℂ) + 1) * (γ : ℂ))) -
          4 * (a : ℂ)) *
        (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * v) -
      4 * (a : ℂ) *
        (genLaguerre ℂ (((2 * δ₀ + γ) / γ : ℝ) : ℂ) (n - 1)).eval (2 * (a : ℂ) / (γ : ℂ) * v))
theorem ptModelPsi2Literal_def (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) :
    ptModelPsi2Literal n a γ ω B x = let δ₀ : ℝ := ptModelDelta0 n γ ω
      let v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
      (B * (γ : ℂ) ^ n * (n ! : ℂ) * Complex.exp (I * (a : ℂ) * (x : ℂ)) *
          v ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) * (n ! : ℂ) / 2) *
        (((((1 + (n : ℂ)) ^ 2 * (γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) / (v * ((n : ℂ) + 1) * (γ : ℂ))) -
              4 * (a : ℂ)) *
            (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval (2 * (a : ℂ) / (γ : ℂ) * v) -
          4 * (a : ℂ) * (genLaguerre ℂ (((2 * δ₀ + γ) / γ : ℝ) : ℂ) (n - 1)).eval
            (2 * (a : ℂ) / (γ : ℂ) * v)) := by rw [ptModelPsi2Literal]
/-- Repaired two-component Dirac eigenspinor $\Psi_n^{\mathrm{rep}}(x)$. -/
@[expose] noncomputable def ptModelSpinorRepaired (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) :
    Fin 2 → ℂ := ![ptModelPsi1 n a γ ω B x, ptModelPsi2Repaired n a γ ω B x]
theorem ptModelSpinorRepaired_def (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) :
    ptModelSpinorRepaired n a γ ω B x =
      ![ptModelPsi1 n a γ ω B x, ptModelPsi2Repaired n a γ ω B x] := rfl
/-- Literal two-component spinor $\Psi_n^{\mathrm{lit}}(x)$ using `ptModelPsi2Literal`. -/
@[expose] noncomputable def ptModelSpinorLiteral (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) :
    Fin 2 → ℂ := ![ptModelPsi1 n a γ ω B x, ptModelPsi2Literal n a γ ω B x]
theorem ptModelSpinorLiteral_def (n : ℕ) (a γ ω : ℝ) (B : ℂ) (x : ℝ) :
    ptModelSpinorLiteral n a γ ω B x =
      ![ptModelPsi1 n a γ ω B x, ptModelPsi2Literal n a γ ω B x] := rfl
/-- Exact Dirac verification: `ptModelSpinorRepaired n a γ ω B` solves $H_D \Psi = E_n \Psi$. -/
theorem ptModel_spinorRepaired_solves_dirac (n : ℕ) {a b γ ω : ℝ} (hγ : γ ≠ 0) (hω : ω ≠ 0)
    (hb : b = a * γ) (B : ℂ) (x : ℝ) :
    diracHamiltonian (ptModelS γ) ptModelR (ptModelW ω) (ptModelV a b)
        (ptModelSpinorRepaired n a γ ω B) x =
      (ptModelEigenvalue n γ ω : ℂ) • ptModelSpinorRepaired n a γ ω B x := by
  set E : ℂ := (ptModelEigenvalue n γ ω : ℂ); set δ₀ : ℝ := ptModelDelta0 n γ ω
  let ξz : ℂ → ℂ := ptModelXi1Lag n a γ ω B; let ξ₁ : ℝ → ℂ := fun t ↦ ξz (-I * (t : ℂ))
  have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨hξz_ev_all, hξz_ode⟩ := ptModelXi1Z_deriv_and_ode n hγ hb B
  have hzx := ptModelVfZ_negI_mem_slitPlane γ x
  have hξz_ev : ∀ᶠ w in 𝓝 (-I * (x : ℂ)), DifferentiableAt ℂ ξz w :=
    eventually_of_mem ((isOpen_slitLinear γ).mem_nhds hzx) fun w hw ↦
      (hξz_ev_all w hw).differentiableAt
  have hξz'' : DifferentiableAt ℂ (deriv ξz) (-I * (x : ℂ)) := (hξz_ode (-I * (x : ℂ)) hzx).1
  have hode_x_aux := (decoupledODE_x_iff_z (vfz := ptModelVfZ γ) (Rz := ptModelRZ)
      (Wz := ptModelWZ ω) (Vz := ptModelVZ a b)
      (fz := decoupledFComplex (ptModelVfZ γ) ptModelRZ (ptModelWZ ω)) (ξz := ξz) (E := E) x
      (by rw [show ptModelVfZ γ = fun w ↦ 1 + (γ : ℂ) * w from rfl]; fun_prop)
      (by rw [show ptModelVZ a b = fun w ↦ (a : ℂ) + (b : ℂ) * w from rfl]; fun_prop)
      (by rw [funext (ptModel_decoupledFComplex_eq_zero γ ω)]; exact differentiableAt_const 0)
      hξz_ev hξz'').mpr
    ((ptModel_decoupledODE_iff a b γ ω E (-I * (x : ℂ)) ξz).mpr (hξz_ode (-I * (x : ℂ)) hzx).2)
  have hmap : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -I * (u : ℂ)) (-I) t := fun t ↦ by
    simpa using ofRealCLM.hasDerivAt.const_mul (-I)
  have hξ₁_d : ∀ t : ℝ, deriv ξ₁ t = -I * deriv ξz (-I * (t : ℂ)) := fun t ↦ by
    have hd := ((hξz_ev_all (-I * (t : ℂ))
      (ptModelVfZ_negI_mem_slitPlane γ t)).differentiableAt.hasDerivAt.scomp t (hmap t)).deriv
    rw [Function.comp_def] at hd; simpa [ξ₁, mul_comm] using hd
  have hξ₁_diff : DifferentiableAt ℝ ξ₁ x := by
    have hd := ((hξz_ev_all (-I * (x : ℂ)) hzx).differentiableAt.hasDerivAt.scomp x
      (hmap x)).differentiableAt
    exact hd
  have hξ₁'_diff : DifferentiableAt ℝ (deriv ξ₁) x := by
    have h_ev : deriv ξ₁ =ᶠ[𝓝 x] (fun t ↦ -I * deriv ξz (-I * (t : ℂ))) := by
      filter_upwards [((by fun_prop : Continuous fun t : ℝ ↦ -I * (t : ℂ)).continuousAt
        (x := x)).eventually hξz_ev] with t ht
      have hd := (ht.hasDerivAt.scomp t (hmap t)).deriv
      rw [Function.comp_def] at hd; simpa [ξ₁, mul_comm] using hd
    exact (((hξz''.hasDerivAt.scomp x (hmap x)).const_mul (-I)).congr_of_eventuallyEq
      h_ev).differentiableAt
  have hV_diff : DifferentiableAt ℝ (ptModelV a b) x := by
    rw [show ptModelV a b = fun t : ℝ ↦ (a : ℂ) - I * (b : ℂ) * (t : ℂ) from rfl]; fun_prop
  have hf_diff : DifferentiableAt ℝ (decoupledF (ptModelS γ) ptModelR (ptModelW ω)) x := by
    rw [funext (ptModel_decoupledF_eq_zero γ ω)]; exact differentiableAt_const 0
  have hWR_ne : ptModelW ω x - I * ptModelR x ≠ 0 := by simp [ofReal_ne_zero.mpr hω]
  have hvf_pt : ∀ t : ℝ, ptModelVfZ γ (-I * (t : ℂ)) = ptModelS γ t ^ 2 :=
    fun t ↦ (ptModelVfZ_negI_real γ t).trans (ptModelS_sq γ t).symm
  have hf_pt : ∀ t : ℝ, decoupledFComplex (ptModelVfZ γ) ptModelRZ (ptModelWZ ω) (-I * (t : ℂ)) =
      decoupledF (ptModelS γ) ptModelR (ptModelW ω) t := fun t ↦
    (ptModel_decoupledFComplex_eq_zero γ ω _).trans (ptModel_decoupledF_eq_zero γ ω t).symm
  have hcoup := decoupledODE_x_to_diracCoupled (R := ptModelR) (W := ptModelW ω)
    (ptModelS_ne_zero γ x) hWR_ne (differentiableAt_ptModelS γ x) (differentiableAt_const 0)
    (differentiableAt_const _) hV_diff hξ₁_diff hξ₁'_diff hf_diff
    (by dsimp only [ξ₁]; simpa only [hvf_pt, ptModelVZ_negI_real a b, hf_pt,
      ptModelWZ_apply, ptModelRZ_apply, ptModelW_apply, ptModelR_apply] using hode_x_aux)
  have hψ₁_fun : (fun t ↦ (ptModelW ω t - I * ptModelR t) * ξ₁ t / ptModelS γ t) =
      ptModelPsi1 n a γ ω B := by
    ext t; simp only [ptModelW_apply, ptModelR_apply, mul_zero, sub_zero, ξ₁, ξz,
      ptModelXi1Lag, ptModelS_def, ptModelPsi1_def]
    have hpow1 : (ptModelVf γ t) ^ ((ptModelDelta0 n γ ω / γ : ℝ) : ℂ) /
        (ptModelVf γ t) ^ (1 / 2 : ℂ) =
        (ptModelVf γ t) ^ (((2 * ptModelDelta0 n γ ω - γ) / (2 * γ) : ℝ) : ℂ) := by
      rw [← cpow_sub _ _ (ptModelVf_ne_zero γ t)]; congr 1; push_cast; field_simp [hγc]
    rw [show -(a : ℂ) * (-I * (t : ℂ)) = I * (a : ℂ) * (t : ℂ) by ring,
      show 1 + (γ : ℂ) * (-I * (t : ℂ)) = 1 - I * (γ : ℂ) * (t : ℂ) by ring, ← ptModelVf_def,
      show (ω : ℂ) * (B * (γ : ℂ) ^ n * (n ! : ℂ) * cexp (I * (a : ℂ) * (t : ℂ)) *
            (ptModelVf γ t) ^ ((ptModelDelta0 n γ ω / γ : ℝ) : ℂ) *
            (genLaguerre ℂ ((2 * ptModelDelta0 n γ ω / γ : ℝ) : ℂ) n).eval
              (2 * (a : ℂ) / (γ : ℂ) * ptModelVf γ t)) / (ptModelVf γ t) ^ (1 / 2 : ℂ) =
          B * (ω : ℂ) * (γ : ℂ) ^ n * (n ! : ℂ) * cexp (I * (a : ℂ) * (t : ℂ)) *
            ((ptModelVf γ t) ^ ((ptModelDelta0 n γ ω / γ : ℝ) : ℂ) /
              (ptModelVf γ t) ^ (1 / 2 : ℂ)) *
            (genLaguerre ℂ ((2 * ptModelDelta0 n γ ω / γ : ℝ) : ℂ) n).eval
              (2 * (a : ℂ) / (γ : ℂ) * ptModelVf γ t) by ring,
      hpow1, ptModelVf_def]
  have hψ₂_fun : psi2FromXi1 (ptModelS γ) (ptModelV a b)
      (decoupledF (ptModelS γ) ptModelR (ptModelW ω)) E ξ₁ (deriv ξ₁) =
      ptModelPsi2Repaired n a γ ω B := by
    ext t; set v : ℂ := 1 - I * (γ : ℂ) * (t : ℂ); set s : ℂ := 2 * (a : ℂ) / (γ : ℂ) * v
    set pre : ℂ := B * (γ : ℂ) ^ n * (n ! : ℂ) * cexp (I * (a : ℂ) * (t : ℂ))
    set L₀ : ℂ := (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).eval s
    set L₁ : ℂ := if n = 0 then 0 else (genLaguerre ℂ (((2 * δ₀ + γ) / γ : ℝ) : ℂ) (n - 1)).eval s
    have hv_ne : v ≠ 0 := slitPlane_ne_zero (ptModelVf_mem_slitPlane γ t)
    have hpow : v ^ ((δ₀ / γ : ℝ) : ℂ) / v ^ (1 / 2 : ℂ) * v =
        v ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) := by
      rw [← cpow_sub _ _ hv_ne]; conv_lhs => rhs; rw [← cpow_one v]
      rw [← cpow_add _ _ hv_ne]; congr 1; push_cast; field_simp [hγc]; ring
    have hlag_d : (genLaguerre ℂ ((2 * δ₀ / γ : ℝ) : ℂ) n).derivative.eval s = -L₁ := by
      cases n with | zero => simp [L₁] | succ m =>
        simp only [L₁, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          derivative_genLaguerre_succ, eval_neg]; congr 2; push_cast; field_simp [hγc]
    rw [psi2FromXi1_def, ptModel_decoupledF_eq_zero, add_zero, hξ₁_d t,
      (hξz_ev_all _ (ptModelVfZ_negI_mem_slitPlane γ t)).deriv, ptModelS_sq γ t,
      show ptModelV a b t = (a : ℂ) * v by rw [ptModelV_def, hb]; dsimp [v]; push_cast; ring,
      ptModelVf_def, ptModelS_def, ptModelPsi2Repaired_def]; dsimp only [ξ₁, ξz, ptModelXi1Lag]
    rw [show -(a : ℂ) * (-I * (t : ℂ)) = I * (a : ℂ) * (t : ℂ) by ring,
      show 1 + (γ : ℂ) * (-I * (t : ℂ)) = v by dsimp [v]; ring,
      show (1 - I * (γ : ℂ) * (t : ℂ)) = v from rfl, show 2 * (a : ℂ) / (γ : ℂ) * v = s from rfl,
      hlag_d, show (I * v * (-I * (pre * v ^ ((δ₀ / γ : ℝ) : ℂ) *
            ((-(a : ℂ) + (δ₀ : ℂ) / v) * L₀ + 2 * (a : ℂ) * -L₁))) +
          (E - (a : ℂ) * v) * (pre * v ^ ((δ₀ / γ : ℝ) : ℂ) * L₀)) / v ^ (1 / 2 : ℂ) =
        (pre * (v ^ ((δ₀ / γ : ℝ) : ℂ) / v ^ (1 / 2 : ℂ) * v) / 2) *
          ((2 * (E + (δ₀ : ℂ)) / v - 4 * (a : ℂ)) * L₀ - 4 * (a : ℂ) * L₁) by
        field_simp [hv_ne]; ring_nf; simp only [I_sq]; ring,
      hpow, show E + (δ₀ : ℂ) = (ω : ℂ) ^ 2 / (((n : ℂ) + 1) * (γ : ℂ)) by
        dsimp only [E, δ₀]; rw [ptModelDelta0_def, ptModelEigenvalue_def]
        push_cast; field_simp [hγc, hn1]; ring]
    dsimp only [δ₀, pre, L₀, L₁]; congr 2; field_simp [hv_ne, hγc, hn1]
  rw [diracEigenEq_iff_coupled]
  simpa only [ptModelSpinorRepaired_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← hψ₁_fun, ← hψ₂_fun] using hcoup

/-! ### Eq. (4.18) Refutation, Non-Normalizability Disproof, and Non-Vacuity -/

private lemma natDegree_sub_C_mul_X (b₀ : ℂ) {a₁ : ℂ} (ha : a₁ ≠ 0) :
    (C b₀ - C a₁ * X).natDegree = 1 := by
  have ha' := neg_ne_zero.mpr ha
  rw [show C b₀ - C a₁ * X = C (-a₁) * X + C b₀ by rw [map_neg]; ring,
    natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_C_mul_X _ ha']; omega),
    natDegree_C_mul_X _ ha']
private lemma ptModel_poly_comp_deg (n : ℕ) {a : ℝ} (ha : a ≠ 0) (b₀ μ μ' : ℂ) (useRep : Bool) :
    let aff := C b₀ - C (2 * I * (a : ℂ)) * X; let Q_L := (genLaguerre ℂ μ n).comp aff
    let P := -C (4 * (a : ℂ)) * Q_L -
      (if useRep ∧ n = 0 then 0 else C (4 * (a : ℂ)) * ((genLaguerre ℂ μ' (n - 1)).comp aff))
    P.natDegree = n ∧ P ≠ 0 ∧ Q_L.natDegree = n := by
  intro aff Q_L P; have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have haff : aff.natDegree = 1 := natDegree_sub_C_mul_X b₀ (by simp [ha', I_ne_zero])
  have hQ : Q_L.natDegree = n := by
    dsimp [Q_L]; rw [natDegree_comp, natDegree_genLaguerre, haff, mul_one]
  cases n with
  | zero =>
    have hP : P = -C ((if useRep then 4 else 8) * (a : ℂ)) := by
      apply Polynomial.funext; intro z; cases useRep <;> simp [P, Q_L]; ring
    exact ⟨by rw [hP, natDegree_neg, natDegree_C], by rw [hP]; cases useRep <;> simp [ha'], hQ⟩
  | succ m =>
    have hT1 : (-C (4 * (a : ℂ)) * Q_L).natDegree = m + 1 := by
      rw [natDegree_mul (by simp [ha']) (fun h0 ↦ by simp [h0] at hQ), natDegree_neg, natDegree_C,
        zero_add, hQ]
    have hlt : (if useRep ∧ m + 1 = 0 then 0 else C (4 * (a : ℂ)) *
        ((genLaguerre ℂ μ' (m + 1 - 1)).comp aff)).natDegree <
        (-C (4 * (a : ℂ)) * Q_L).natDegree := by
      simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have := (natDegree_mul_le (p := C (4 * (a : ℂ))) (q := (genLaguerre ℂ μ' m).comp aff)).trans
        (le_trans (add_le_add (natDegree_C _).le natDegree_comp_le)
          (by rw [natDegree_genLaguerre, haff, mul_one, zero_add])); omega
    have hP : P.natDegree = m + 1 := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hT1
    exact ⟨hP, fun h0 ↦ by simp [h0] at hP, hQ⟩
/-- Separation between `ptModelPsi2Literal` and `ptModelPsi2Repaired` at $n = 2$ for
$a, \gamma, B \neq 0$. -/
theorem ptModel_psi2_literal_ne_repaired {a γ : ℝ} (ha : a ≠ 0) (hγ : γ ≠ 0) (ω : ℝ) {B : ℂ}
    (hB : B ≠ 0) : ptModelPsi2Literal 2 a γ ω B ≠ ptModelPsi2Repaired 2 a γ ω B := by
  intro heq; set δ₀ := ptModelDelta0 2 γ ω; set μ : ℂ := ((2 * δ₀ / γ : ℝ) : ℂ)
  set μ' : ℂ := (((2 * δ₀ + γ) / γ : ℝ) : ℂ)
  set aff : ℂ[X] := C (2 * (a : ℂ) / (γ : ℂ)) - C (2 * I * (a : ℂ)) * X
  set Q_L : ℂ[X] := (genLaguerre ℂ μ 2).comp aff
  set P : ℂ[X] := -C (4 * (a : ℂ)) * Q_L - C (4 * (a : ℂ)) * ((genLaguerre ℂ μ' 1).comp aff)
  obtain ⟨hP_deg, hP_ne, hQ_deg⟩ : P.natDegree = 2 ∧ P ≠ 0 ∧ Q_L.natDegree = 2 :=
    ptModel_poly_comp_deg 2 ha (2 * (a : ℂ) / (γ : ℂ)) μ μ' false
  set lin : ℂ[X] := C 1 - C (I * (γ : ℂ)) * X; set R : ℂ[X] := C (6 * (γ : ℂ)) * Q_L + lin * P
  have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have hlin_deg : lin.natDegree = 1 := natDegree_sub_C_mul_X 1 (by simp [hγc])
  have hR_deg : R.natDegree = 3 := by
    have hlin_ne : lin ≠ 0 := fun h0 ↦ by simp [h0] at hlin_deg
    have hlt : (C (6 * (γ : ℂ)) * Q_L).natDegree < (lin * P).natDegree := by
      have := (natDegree_mul_le (p := C (6 * (γ : ℂ))) (q := Q_L)).trans_eq
        (by rw [natDegree_C, zero_add, hQ_deg])
      rw [natDegree_mul hlin_ne hP_ne, hlin_deg, hP_deg]; omega
    rw [show R = lin * P + C (6 * (γ : ℂ)) * Q_L by dsimp [R]; ring,
      natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_mul hlin_ne hP_ne, hlin_deg, hP_deg]
  have hR_ne : R ≠ 0 := fun h0 ↦ by simp [h0] at hR_deg
  have hroots : ∀ k ∈ Finset.range 4, (k : ℂ) ∈ R.roots := fun k _ ↦ by
    rw [mem_roots hR_ne, IsRoot]; set v : ℂ := 1 - I * (γ : ℂ) * (k : ℂ)
    have hv_ne : v ≠ 0 :=
      slitPlane_ne_zero (by simpa [v, ptModelVf_def] using ptModelVf_mem_slitPlane γ k)
    have hv_ne' : 1 - (γ : ℂ) * I * (k : ℂ) ≠ 0 := by simpa [v, mul_comm, mul_assoc] using hv_ne
    have haff : aff.eval (k : ℂ) = 2 * (a : ℂ) / (γ : ℂ) * v := by
      simp only [aff, v, eval_sub, eval_C, eval_mul, eval_X]; field_simp
    have hfac : ptModelPsi2Literal 2 a γ ω B k - ptModelPsi2Repaired 2 a γ ω B k =
        (B * (γ : ℂ) ^ 2 * ((2 ! : ℕ) : ℂ) * cexp (I * (a : ℂ) * (k : ℂ)) *
            v ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) / (2 * v)) * R.eval (k : ℂ) := by
      rw [ptModelPsi2Literal_def, ptModelPsi2Repaired_def]
      simp only [R, P, Q_L, lin, eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_X,
        eval_comp, haff, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.factorial_two,
        Nat.cast_ofNat, ofReal_natCast]
      dsimp only [v, δ₀, μ, μ']; field_simp [hv_ne', hγc]; ring
    have hz0 : ptModelPsi2Literal 2 a γ ω B k - ptModelPsi2Repaired 2 a γ ω B k = 0 := by
      rw [heq, sub_self]
    rw [hfac, mul_eq_zero] at hz0
    exact hz0.resolve_left (by simp [hB, hγc, hv_ne, exp_ne_zero, cpow_eq_zero_iff])
  have hcard : 4 ≤ R.roots.card := ((Finset.card_image_of_injective (Finset.range 4)
    Nat.cast_injective).trans (Finset.card_range 4)).symm.trans_le ((Finset.card_le_card
      fun c hc ↦ let ⟨k, hk, hkc⟩ := Finset.mem_image.mp hc
      hkc ▸ Multiset.mem_toFinset.mpr (hroots k hk)).trans (Multiset.toFinset_card_le R.roots))
  have := card_roots' R; omega
/-- Failure of `ptModelSpinorLiteral` to solve the Dirac eigenvalue equation at $n = 2$ for
$a, \gamma, \omega, B \neq 0$ and $b = a\gamma$. -/
theorem ptModel_spinorLiteral_not_solves_dirac {a b γ ω : ℝ} (ha : a ≠ 0) (hγ : γ ≠ 0)
    (hω : ω ≠ 0) (hb : b = a * γ) {B : ℂ} (hB : B ≠ 0) :
    ∃ x : ℝ, diracHamiltonian (ptModelS γ) ptModelR (ptModelW ω) (ptModelV a b)
          (ptModelSpinorLiteral 2 a γ ω B) x ≠
        (ptModelEigenvalue 2 γ ω : ℂ) • ptModelSpinorLiteral 2 a γ ω B x := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt funext (ptModel_psi2_literal_ne_repaired ha hγ ω hB))
  refine ⟨x, fun heq ↦ ?_⟩; have hrep := ptModel_spinorRepaired_solves_dirac 2 hγ hω hb B x
  rw [diracEigenEq_iff_coupled] at heq hrep; have hc1 := heq.1; have hc2 := hrep.1
  simp only [ptModelSpinorLiteral_def, ptModelSpinorRepaired_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, ptModelW_apply, ptModelR_apply, mul_zero, sub_zero] at hc1 hc2
  exact (mul_eq_zero.mp (show (ω : ℂ) * (ptModelPsi2Literal 2 a γ ω B x -
      ptModelPsi2Repaired 2 a γ ω B x) = 0 by linear_combination hc1 - hc2)).elim
    (fun h ↦ hω (ofReal_eq_zero.mp h)) (fun h ↦ hx (sub_eq_zero.mp h))
private lemma norm_polynomial_eval_le_of_one_le (p : ℂ[X]) (k : ℕ) (hk : p.natDegree ≤ k)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖p.eval (x : ℂ)‖ ≤ (∑ i ∈ Finset.range (k + 1), ‖p.coeff i‖) * x ^ k := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt hk (Nat.lt_succ_self k)), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
private lemma ptModel_not_memLp_of_poly_tail (n : ℕ) {a γ : ℝ} (hγ : γ ≠ 0) (ω : ℝ)
    {c_fac C₀ : ℂ} (hc : c_fac ≠ 0) (P Q_L : ℂ[X]) (hP_deg : P.natDegree = n) (hP_ne : P ≠ 0)
    (hQ_deg : Q_L.natDegree ≤ n) : ¬ MemLp (fun x : ℝ ↦
      c_fac * cexp (I * (a : ℂ) * (x : ℂ)) *
        (1 - I * (γ : ℂ) * (x : ℂ)) ^ (((2 * ptModelDelta0 n γ ω + γ) / (2 * γ) : ℝ) : ℂ) *
        (P.eval (x : ℂ) + (C₀ / (1 - I * (γ : ℂ) * (x : ℂ))) * Q_L.eval (x : ℂ))) 2 volume := by
  intro hmem; set r : ℝ := (2 * ptModelDelta0 n γ ω + γ) / (2 * γ)
  set f : ℝ → ℂ := fun x ↦ c_fac * cexp (I * (a : ℂ) * (x : ℂ)) * (1 - I * (γ : ℂ) * (x : ℂ)) ^
    (r : ℂ) * (P.eval (x : ℂ) + (C₀ / (1 - I * (γ : ℂ) * (x : ℂ))) * Q_L.eval (x : ℂ))
  set L := ‖P.leadingCoeff‖; set M_P := ∑ i ∈ Finset.range n, ‖P.coeff i‖
  set M_Q := ∑ i ∈ Finset.range (n + 1), ‖Q_L.coeff i‖; set E := M_P + ‖C₀‖ / |γ| * M_Q
  have hL : 0 < L := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP_ne)
  have hr_ge : -((n : ℝ) / 2) ≤ r := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show r = -((n : ℝ) / 2) + ω ^ 2 / (2 * ((n : ℝ) + 1) * γ ^ 2) by
      dsimp only [r]; rw [ptModelDelta0_def, ptModelEigenvalue_def]
      field_simp [hγ, hn1.ne']; ring]
    linarith [show 0 ≤ ω ^ 2 / (2 * ((n : ℝ) + 1) * γ ^ 2) by positivity]
  set ε : ℝ := ‖c_fac‖ * (|γ| + 1) ^ (-((n : ℝ) / 2)) * (L / 2)
  have hε : 0 < ε := mul_pos (mul_pos (norm_pos_iff.mpr hc)
    (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)
  have htail : ∀ᶠ x : ℝ in atTop, ε ≤ ‖f x‖ := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * (E + 1) / L))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx; have hx0 : 0 < x := by positivity
    have hEx : (M_P + ‖C₀‖ / |γ| * M_Q) * x ^ n / x ≤ (L / 2) * x ^ n := by
      have h1 :=
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (by positivity : 0 ≤ L / 2)
      rw [show L / 2 * (2 * (E + 1) / L) = E + 1 by field_simp] at h1
      dsimp only [E] at h1; rw [div_le_iff₀ hx0]; nlinarith [pow_nonneg hx0.le n]
    have hrem : ‖∑ i ∈ Finset.range n, P.coeff i * (x : ℂ) ^ i‖ ≤ M_P * x ^ n / x := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, mul_div_assoc]))
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx0.le]
      exact mul_le_mul_of_nonneg_left (by
        rw [le_div_iff₀ hx0, ← pow_succ]; exact pow_le_pow_right₀ hx1 (Finset.mem_range.mp hi))
        (norm_nonneg _)
    have hP_low : L * x ^ n - M_P * x ^ n / x ≤ ‖P.eval (x : ℂ)‖ := by
      have htri := norm_sub_le (P.eval (x : ℂ)) (∑ i ∈ Finset.range n, P.coeff i * (x : ℂ) ^ i)
      rw [show P.eval (x : ℂ) - ∑ i ∈ Finset.range n, P.coeff i * (x : ℂ) ^ i =
          P.leadingCoeff * (x : ℂ) ^ n by
          rw [eval_eq_sum_range, hP_deg, Finset.sum_range_succ, leadingCoeff, hP_deg]; ring,
        norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hx0.le] at htri; linarith
    set v : ℂ := 1 - I * (γ : ℂ) * (x : ℂ)
    have hQ : ‖(C₀ / v) * Q_L.eval (x : ℂ)‖ ≤ (‖C₀‖ / |γ| * M_Q) * x ^ n / x := by
      rw [norm_mul, norm_div]
      exact (mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (abs_pos.mpr hγ) hx0)
        ((show |v.im| = |γ| * x by simp [v, abs_mul, abs_of_pos hx0]) ▸ abs_im_le_norm _))
        (norm_polynomial_eval_le_of_one_le Q_L n hQ_deg hx1) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hcx : (L / 2) * x ^ n ≤ ‖P.eval (x : ℂ) + (C₀ / v) * Q_L.eval (x : ℂ)‖ := by
      have htri := norm_sub_le (P.eval (x : ℂ) + (C₀ / v) * Q_L.eval (x : ℂ))
        ((C₀ / v) * Q_L.eval (x : ℂ)); simp only [add_sub_cancel_right] at htri
      linarith [show (M_P + ‖C₀‖ / |γ| * M_Q) * x ^ n / x =
        M_P * x ^ n / x + (‖C₀‖ / |γ| * M_Q) * x ^ n / x by ring]
    have hpow_ge : (|γ| + 1) ^ (-((n : ℝ) / 2)) * x ^ (-((n : ℝ) / 2)) ≤ ‖v ^ (r : ℂ)‖ := by
      have hv_ne : v ≠ 0 := slitPlane_ne_zero (ptModelVf_mem_slitPlane γ x)
      have hv_ge1 : 1 ≤ ‖v‖ := (show |v.re| = 1 by simp [v]) ▸ abs_re_le_norm v
      have hv_le : ‖v‖ ≤ (|γ| + 1) * x :=
        (norm_sub_le (1 : ℂ) (I * (γ : ℂ) * (x : ℂ))).trans (by
          simp only [norm_one, norm_mul, Complex.norm_I, one_mul, norm_real, Real.norm_eq_abs,
            abs_of_pos hx0]; linarith)
      rw [norm_cpow_of_ne_zero hv_ne]
      simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
      linarith [Real.rpow_le_rpow_of_exponent_le hv_ge1 hr_ge, Real.rpow_le_rpow_of_nonpos
        (by positivity) hv_le (neg_nonpos.mpr (by positivity : 0 ≤ (n : ℝ) / 2)),
        Real.mul_rpow (by positivity : 0 ≤ |γ| + 1) hx0.le (z := -((n : ℝ) / 2))]
    have hx_pow_ge : 1 ≤ x ^ (-((n : ℝ) / 2)) * x ^ n := by
      rw [← Real.rpow_natCast x n, ← Real.rpow_add hx0,
        show -((n : ℝ) / 2) + (n : ℝ) = (n : ℝ) / 2 by ring]
      exact Real.one_le_rpow hx1 (by positivity)
    rw [show ‖f x‖ = ‖c_fac‖ * ‖v ^ (r : ℂ)‖ * ‖P.eval (x : ℂ) + (C₀ / v) * Q_L.eval (x : ℂ)‖ by
      dsimp only [f, r, v]; rw [norm_mul, norm_mul, norm_mul,
        show ‖cexp (I * (a : ℂ) * (x : ℂ))‖ = 1 by rw [norm_exp]; simp [mul_assoc], mul_one]]
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)) hcx
      (by positivity) (by positivity))
    exact ((mul_le_mul_of_nonneg_left hx_pow_ge (by positivity : 0 ≤ ‖c_fac‖ *
      (|γ| + 1) ^ (-((n : ℝ) / 2)) * (L / 2))).trans_eq (by ring)).trans_eq' (by ring)
  exact TauCeti.MeasureTheory.not_integrableOn_Ioi_of_eventually_le_norm
    (f := fun x : ℝ ↦ ‖f x‖ ^ 2) (pow_pos hε 2) 0 (htail.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hε.le hx 2)
    hmem.norm.integrable_sq.integrableOn
private lemma ptModel_psi2_branch_not_memLp (useRep : Bool) (n : ℕ) {a γ : ℝ} (ha : a ≠ 0)
    (hγ : γ ≠ 0) (ω : ℝ) {B : ℂ} (hB : B ≠ 0) :
    ¬ MemLp (if useRep then ptModelPsi2Repaired n a γ ω B else ptModelPsi2Literal n a γ ω B)
      2 volume := by
  set δ₀ := ptModelDelta0 n γ ω; set μ : ℂ := ((2 * δ₀ / γ : ℝ) : ℂ)
  set μ' : ℂ := (((2 * δ₀ + γ) / γ : ℝ) : ℂ)
  set aff : ℂ[X] := C (2 * (a : ℂ) / (γ : ℂ)) - C (2 * I * (a : ℂ)) * X
  set Q_L : ℂ[X] := (genLaguerre ℂ μ n).comp aff
  set P : ℂ[X] := -C (4 * (a : ℂ)) * Q_L -
    (if useRep ∧ n = 0 then 0 else C (4 * (a : ℂ)) * ((genLaguerre ℂ μ' (n - 1)).comp aff))
  obtain ⟨hP_deg, hP_ne, hQ_deg⟩ := ptModel_poly_comp_deg n ha (2 * (a : ℂ) / (γ : ℂ)) μ μ' useRep
  have hγc : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set c_fac : ℂ := if useRep then B * (γ : ℂ) ^ n * (n ! : ℂ) / 2
    else B * (γ : ℂ) ^ n * (n ! : ℂ) * (n ! : ℂ) / 2
  set C₀ : ℂ := if useRep then 2 * (ω : ℂ) ^ 2 / (((n : ℂ) + 1) * (γ : ℂ))
    else ((1 + (n : ℂ)) ^ 2 * (γ : ℂ) ^ 2 + (ω : ℂ) ^ 2) / (((n : ℂ) + 1) * (γ : ℂ))
  have hc_fac : c_fac ≠ 0 := by cases useRep <;> simp [c_fac, hB, hγc, Nat.factorial_ne_zero]
  have hfun : (if useRep then ptModelPsi2Repaired n a γ ω B else ptModelPsi2Literal n a γ ω B) =
      fun x : ℝ ↦ c_fac * cexp (I * (a : ℂ) * (x : ℂ)) *
        (1 - I * (γ : ℂ) * (x : ℂ)) ^ (((2 * δ₀ + γ) / (2 * γ) : ℝ) : ℂ) *
        (P.eval (x : ℂ) + (C₀ / (1 - I * (γ : ℂ) * (x : ℂ))) * Q_L.eval (x : ℂ)) := by
    ext x
    have hv_ne : 1 - I * (γ : ℂ) * (x : ℂ) ≠ 0 := slitPlane_ne_zero (ptModelVf_mem_slitPlane γ x)
    have haff : aff.eval (x : ℂ) = 2 * (a : ℂ) / (γ : ℂ) * (1 - I * (γ : ℂ) * (x : ℂ)) := by
      simp only [aff, eval_sub, eval_C, eval_mul, eval_X]; field_simp [hγc]
    cases useRep <;> dsimp only [c_fac, C₀, P, Q_L, μ, μ', δ₀]
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, ptModelPsi2Literal_def, eval_sub,
        eval_neg, eval_mul, eval_C, eval_comp, haff]; field_simp [hγc, hv_ne, hn1]; ring
    · by_cases hn : n = 0 <;>
        simp only [hn, ↓reduceIte, true_and, and_false, ptModelPsi2Repaired_def, eval_sub,
          eval_neg, eval_mul, eval_C, sub_zero, eval_comp, haff] <;>
        field_simp [hγc, hv_ne, hn1] <;> ring
  rw [hfun]; exact ptModel_not_memLp_of_poly_tail n hγ ω hc_fac P Q_L hP_deg hP_ne hQ_deg.le
/-- Disproof of square-integrability: `ptModelPsi2Repaired` does not belong to $L^2(\mathbb{R})$
for $a, \gamma, B \neq 0$. -/
theorem ptModel_psi2Repaired_not_memLp (n : ℕ) {a γ : ℝ} (ha : a ≠ 0) (hγ : γ ≠ 0) (ω : ℝ)
    {B : ℂ} (hB : B ≠ 0) : ¬ MemLp (ptModelPsi2Repaired n a γ ω B) 2 volume := by
  simpa using ptModel_psi2_branch_not_memLp true n ha hγ ω hB
/-- Non-normalizability of `ptModelSpinorRepaired`: the repaired spinor fails $L^2(\mathbb{R})$
for $a, \gamma, B \neq 0$. -/
theorem ptModel_spinorRepaired_not_memLp (n : ℕ) {a γ : ℝ} (ha : a ≠ 0) (hγ : γ ≠ 0) (ω : ℝ)
    {B : ℂ} (hB : B ≠ 0) : ¬ MemLp (ptModelSpinorRepaired n a γ ω B) 2 volume := fun hmem ↦
  ptModel_psi2Repaired_not_memLp n ha hγ ω hB
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) 1 : (Fin 2 → ℂ) →L[ℝ] ℂ).comp_memLp' hmem)
/-- Non-normalizability of `ptModelSpinorLiteral`: the literal spinor fails $L^2(\mathbb{R})$
for $a, \gamma, B \neq 0$. -/
theorem ptModel_spinorLiteral_not_memLp (n : ℕ) {a γ : ℝ} (ha : a ≠ 0) (hγ : γ ≠ 0) (ω : ℝ)
    {B : ℂ} (hB : B ≠ 0) : ¬ MemLp (ptModelSpinorLiteral n a γ ω B) 2 volume := fun hmem ↦
  (show ¬ MemLp (ptModelPsi2Literal n a γ ω B) 2 volume by
      simpa using ptModel_psi2_branch_not_memLp false n ha hγ ω hB)
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) 1 : (Fin 2 → ℂ) →L[ℝ] ℂ).comp_memLp' hmem)
/-- Non-degenerate standing witness ($n = a = \gamma = b = \omega = B = 1$) satisfying all
coupling and branch-selection assumptions while verifying nontriviality, the Dirac eigenvalue
equation, $\mathcal{PT}_0$-symmetry, and failure of $L^2(\mathbb{R})$ normalizability for both
the repaired and literal spinors. -/
theorem ptModel_standing_nonvacuity :
    (1 : ℝ) = 1 * 1 ∧ (1 : ℝ) ^ 2 ≤ ((1 : ℝ) + 1) ^ 2 * (1 : ℝ) ^ 2 ∧
      (0 : ℝ) < 1 ∧ (1 : ℂ) ≠ 0 ∧
      ptModelKPlus 1 1 1 1 (ptModelEigenvalue 1 1 1) = (2 * (1 : ℝ) + 1) * 1 ∧
      -2 * (1 : ℝ) < 0 ∧
      ptModelSpinorRepaired 1 1 1 1 1 ≠ 0 ∧
      (∀ x : ℝ, diracHamiltonian (ptModelS 1) ptModelR (ptModelW 1) (ptModelV 1 1)
          (ptModelSpinorRepaired 1 1 1 1 1) x =
        (ptModelEigenvalue 1 1 1 : ℂ) • ptModelSpinorRepaired 1 1 1 1 1 x) ∧
      (∀ (x : ℝ) (Ψ : ℝ → (Fin 2 → ℂ)),
        DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) → DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) →
        pt0Transform (diracHamiltonian (ptModelS 1) ptModelR (ptModelW 1) (ptModelV 1 1) Ψ) x =
          diracHamiltonian (ptModelS 1) ptModelR (ptModelW 1) (ptModelV 1 1)
            (pt0Transform Ψ) x) ∧
      ¬ MemLp (ptModelSpinorRepaired 1 1 1 1 1) 2 volume ∧
      ¬ MemLp (ptModelSpinorLiteral 1 1 1 1 1) 2 volume := by
  refine ⟨by norm_num, by norm_num, by norm_num, one_ne_zero,
    (by simpa using (ptModel_kPlus_eq_iff 1 (a := 1) (b := 1) (γ := 1) (ω := 1)
      one_ne_zero one_ne_zero (by norm_num)).1.mpr (by norm_num)), by norm_num, ?_,
    fun x ↦ ptModel_spinorRepaired_solves_dirac 1 (a := 1) (b := 1) one_ne_zero one_ne_zero
      (by norm_num) 1 x,
    fun x Ψ h0 h1 ↦ ptModel_pt0_symmetric 1 1 1 1 x Ψ h0 h1,
    ptModel_spinorRepaired_not_memLp 1 one_ne_zero one_ne_zero 1 one_ne_zero,
    ptModel_spinorLiteral_not_memLp 1 one_ne_zero one_ne_zero 1 one_ne_zero⟩
  intro h0
  have hpt : ptModelPsi1 1 1 1 1 1 0 = 0 := by
    have hc := congrFun (congrFun h0 0) 0
    simpa only [ptModelSpinorRepaired_def, Matrix.cons_val_zero, Pi.zero_apply] using hc
  simp only [ptModelPsi1_def, ptModelDelta0_def, ptModelEigenvalue_def, genLaguerre_one,
    eval_sub, eval_C, eval_X, Nat.cast_one, Nat.factorial_one, ofReal_zero, mul_zero, exp_zero,
    sub_zero, one_cpow, pow_one, mul_one, one_mul] at hpt
  push_cast at hpt
  norm_num at hpt

end Papers.arxiv_2203_00939

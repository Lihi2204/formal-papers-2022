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

public import PaperLib.Analysis.OrthogonalPolynomials.NikiforovUvarov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# (1+1)-Dimensional Dirac Hamiltonian with Position-Dependent Mass and Local Fermi Velocity

Formalization of Sections 1--3 and the Appendix A gauge erratum of Rahul Ghosh,
"Non-hermitian Dirac Hamiltonian in the presence of local Fermi velocity" (`arXiv:2203.00939v1`).

## Main declarations

* `Papers.arxiv_2203_00939.sigma1`, `Papers.arxiv_2203_00939.sigma2`,
  `Papers.arxiv_2203_00939.sigma3`: Pauli matrices via `TauCeti.pauli`.
* `Papers.arxiv_2203_00939.diracEffectiveScalar`, `Papers.arxiv_2203_00939.diracMomentumOp`,
  `Papers.arxiv_2203_00939.diracHamiltonian`,
  `Papers.arxiv_2203_00939.diracHamiltonian_formal_hermitian`: the (1+1)-dimensional Dirac
  Hamiltonian with position-dependent mass and local Fermi velocity, and its formal symmetry
  (Hermiticity) for real continuous potentials and real $C^1$ square-root Fermi velocity on
  compactly supported $C^1$ spinors.
* `Papers.arxiv_2203_00939.diracEigenEq_iff_coupled`: equivalence of $H_D \Psi = E \Psi$ with
  the coupled first-order spinor differential system.
* `Papers.arxiv_2203_00939.pt0Transform`, `Papers.arxiv_2203_00939.pt3Transform`,
  `Papers.arxiv_2203_00939.pt0_momentum_comm`,
  `Papers.arxiv_2203_00939.diracHamiltonian_pt0_comm_iff`,
  `Papers.arxiv_2203_00939.diracHamiltonian_pt3_comm_iff`: parity-time transformations and
  exact coefficient characterizations of $\mathcal{PT}$-symmetry.
* `Papers.arxiv_2203_00939.decoupledF`, `Papers.arxiv_2203_00939.decoupledFComplex`,
  `Papers.arxiv_2203_00939.xi1FromPsi1`, `Papers.arxiv_2203_00939.xi2FromPsi2`,
  `Papers.arxiv_2203_00939.psi2FromXi1`,
  `Papers.arxiv_2203_00939.diracCoupled_to_xi_coupled`,
  `Papers.arxiv_2203_00939.diracCoupled_to_decoupledODE_x`,
  `Papers.arxiv_2203_00939.decoupledODE_x_to_diracCoupled`,
  `Papers.arxiv_2203_00939.decoupledF_eq_complex`,
  `Papers.arxiv_2203_00939.decoupledODE_x_iff_z`: forward and converse decoupling between the
  coupled Dirac system and the second-order ODE in $x$ and in $z = -i x$.
* `Papers.arxiv_2203_00939.appendixASigmaBarLiteral`,
  `Papers.arxiv_2203_00939.appendixA_sigmaBar_literal_sub`,
  `Papers.arxiv_2203_00939.appendixA_sigmaBar_literal_ne`: counterexample to the printed
  Eq. (A.6) formula (`\tau` in place of `\tilde{\tau}`), paired with the repaired gauge identity
  from `Polynomial.nikiforovUvarov_polynomial_gauge` and `NikiforovUvarov.hasDerivAt_gauge`.

## Source correspondence

* `main.tex` (`arXiv:2203.00939v1`):
  - Section 1 (`main.tex:83--88`, Eq. (1.1)): `pt0Transform`, `pt3Transform`, `pt0_momentum_comm`,
    `diracHamiltonian_pt0_comm_iff`, `diracHamiltonian_pt3_comm_iff`.
  - Section 2 (`main.tex:110--137`, Eqs. (2.1)--(2.5)): `sigma1`, `sigma2`, `sigma3`,
    `diracEffectiveScalar`, `diracMomentumOp`, `diracHamiltonian`,
    `diracHamiltonian_eq_const`, `diracHamiltonian_formal_hermitian`.
  - Section 3 (`main.tex:140--179`, Eqs. (3.1)--(3.9)): `diracEigenEq_iff_coupled`, `decoupledF`,
    `decoupledFComplex`, `xi1FromPsi1`, `xi2FromPsi2`, `psi2FromXi1`,
    `diracCoupled_to_xi_coupled`, `diracCoupled_to_decoupledODE_x`,
    `decoupledODE_x_to_diracCoupled`, `decoupledF_eq_complex`, `decoupledODE_x_iff_z`.
  - Appendix A (`main.tex:416--477`, Eqs. (A.1)--(A.15)): `appendixASigmaBarLiteral`,
    `appendixA_sigmaBar_literal_sub`, `appendixA_sigmaBar_literal_ne`.
-/

public section

namespace Papers.arxiv_2203_00939

open Complex Filter MeasureTheory Matrix Polynomial
open scoped Topology

/-! ### Section 1 & 2: Pauli Matrices, Dirac Hamiltonian, and Formal Hermiticity -/

/-- First Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] noncomputable def sigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Second Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
@[expose] noncomputable def sigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Third Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
@[expose] noncomputable def sigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

@[simp]
theorem sigma1_apply : sigma1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [sigma1, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem sigma2_apply : sigma2 = !![(0 : ℂ), -I; I, 0] := by
  rw [sigma2, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem sigma3_apply : sigma3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [sigma3, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem sigma1_mulVec (v : Fin 2 → ℂ) : sigma1 *ᵥ v = ![v 1, v 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem sigma2_mulVec (v : Fin 2 → ℂ) : sigma2 *ᵥ v = ![-I * v 1, I * v 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem sigma3_mulVec (v : Fin 2 → ℂ) : sigma3 *ᵥ v = ![v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Combined effective scalar-mass potential $R(x) = S(x) + m(x)\, v_f(x)^2$. -/
@[expose] def diracEffectiveScalar (S m vf : ℝ → ℂ) (x : ℝ) : ℂ :=
  S x + m x * vf x ^ 2

theorem diracEffectiveScalar_def (S m vf : ℝ → ℂ) (x : ℝ) :
    diracEffectiveScalar S m vf x = S x + m x * vf x ^ 2 :=
  rfl

/-- Symmetrized LFV momentum differential operator $\sqrt{v_f}\, p_x\, \sqrt{v_f}$ acting on a
scalar component $\varphi$, with $\hbar = 1$ and $p_x = -i\,\partial_x$. -/
@[expose] noncomputable def diracMomentumOp (s : ℝ → ℂ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -I * s x * deriv (fun t ↦ s t * φ t) x

theorem diracMomentumOp_def (s : ℝ → ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    diracMomentumOp s φ x = -I * s x * deriv (fun t ↦ s t * φ t) x :=
  rfl

/-- (1+1)-dimensional Dirac Hamiltonian with local Fermi velocity (via $s = \sqrt{v_f}$),
effective scalar-mass term $R$, pseudoscalar potential $W$, and vector potential $V$:
$H_D \Psi = \sigma_3 (\sqrt{v_f} p_x \sqrt{v_f} \Psi) + R \sigma_2 \Psi + W \sigma_1 \Psi +
V \Psi$. -/
@[expose] noncomputable def diracHamiltonian (s R W V : ℝ → ℂ) (Ψ : ℝ → (Fin 2 → ℂ)) (x : ℝ) :
    Fin 2 → ℂ :=
  sigma3 *ᵥ (fun i ↦ diracMomentumOp s (fun t ↦ Ψ t i) x) +
    R x • (sigma2 *ᵥ Ψ x) + W x • (sigma1 *ᵥ Ψ x) + V x • Ψ x

theorem diracHamiltonian_def (s R W V : ℝ → ℂ) (Ψ : ℝ → (Fin 2 → ℂ)) (x : ℝ) :
    diracHamiltonian s R W V Ψ x =
      sigma3 *ᵥ (fun i ↦ diracMomentumOp s (fun t ↦ Ψ t i) x) +
        R x • (sigma2 *ᵥ Ψ x) + W x • (sigma1 *ᵥ Ψ x) + V x • Ψ x :=
  rfl

/-- Reduction to the constant-Fermi-velocity, constant-mass Dirac Hamiltonian when $s(x) = s_0$
with $v_f = s_0^2$ and $R(x) = S(x) + m_0 v_f^2$. -/
theorem diracHamiltonian_eq_const (s₀ m₀ : ℂ) (S W V : ℝ → ℂ) (Ψ : ℝ → (Fin 2 → ℂ))
    {x : ℝ} (hΨ0 : DifferentiableAt ℝ (fun t ↦ Ψ t 0) x)
    (hΨ1 : DifferentiableAt ℝ (fun t ↦ Ψ t 1) x) :
    diracHamiltonian (fun _ ↦ s₀) (diracEffectiveScalar S (fun _ ↦ m₀) (fun _ ↦ s₀ ^ 2))
        W V Ψ x =
      (s₀ ^ 2) • (sigma3 *ᵥ (fun i ↦ -I * deriv (fun t ↦ Ψ t i) x)) +
        (S x + m₀ * (s₀ ^ 2) ^ 2) • (sigma2 *ᵥ Ψ x) +
        W x • (sigma1 *ᵥ Ψ x) + V x • Ψ x := by
  have h0 : deriv (fun t ↦ s₀ * Ψ t 0) x = s₀ * deriv (fun t ↦ Ψ t 0) x := by
    have hd := hΨ0.hasDerivAt.const_mul s₀
    exact hd.deriv
  have h1 : deriv (fun t ↦ s₀ * Ψ t 1) x = s₀ * deriv (fun t ↦ Ψ t 1) x := by
    have hd := hΨ1.hasDerivAt.const_mul s₀
    exact hd.deriv
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diracHamiltonian_def, diracMomentumOp_def,
      diracEffectiveScalar_def, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_zero, h0]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diracHamiltonian_def, diracMomentumOp_def,
      diracEffectiveScalar_def, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec,
      cons_val_one, cons_val_zero, h1]
    ring

/-- Equivalence of the matrix eigenvalue equation $H_D \Psi = E \Psi$ with the coupled first-order
differential system in spinor components $\psi_1(x) = \Psi(x)_0$ and $\psi_2(x) = \Psi(x)_1$. -/
theorem diracEigenEq_iff_coupled (s R W V : ℝ → ℂ) (Ψ : ℝ → (Fin 2 → ℂ)) (E : ℂ) (x : ℝ) :
    diracHamiltonian s R W V Ψ x = E • Ψ x ↔
      (-I * s x * deriv (fun t ↦ s t * Ψ t 0) x + (W x - I * R x) * Ψ x 1 =
          (E - V x) * Ψ x 0) ∧
      (I * s x * deriv (fun t ↦ s t * Ψ t 1) x + (W x + I * R x) * Ψ x 0 =
          (E - V x) * Ψ x 1) := by
  rw [diracHamiltonian_def]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigma1_mulVec, sigma2_mulVec,
      sigma3_mulVec, diracMomentumOp_def, cons_val_zero, cons_val_one] at h0 h1
    constructor <;> [linear_combination h0; linear_combination h1]
  · rintro ⟨h0, h1⟩
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigma1_mulVec, sigma2_mulVec,
        sigma3_mulVec, diracMomentumOp_def, cons_val_zero]
      linear_combination h0
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigma1_mulVec, sigma2_mulVec,
        sigma3_mulVec, diracMomentumOp_def, cons_val_one, cons_val_zero]
      linear_combination h1

private lemma hasDerivAt_star_complex_mul_left {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ star (f t) * g t)
      (star (deriv f x) * g x + star (f x) * deriv g x) x :=
  (hf.hasDerivAt.star).fun_mul hg.hasDerivAt

private lemma integral_symm_momentum_compact {s : ℝ → ℝ} {φ ψ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hs : ContDiff ℝ 1 s) (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hsuppφ : ∀ x ∉ Set.Ioo a b, φ x = 0) :
    ∫ x in a..b, star (φ x) * (-I * (s x : ℂ) * deriv (fun t ↦ (s t : ℂ) * ψ t) x) =
      ∫ x in a..b, star (-I * (s x : ℂ) * deriv (fun t ↦ (s t : ℂ) * φ t) x) * ψ x := by
  let u : ℝ → ℂ := fun t ↦ (s t : ℂ) * φ t
  let v : ℝ → ℂ := fun t ↦ (s t : ℂ) * ψ t
  have hs_c : ContDiff ℝ 1 (fun t ↦ (s t : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  have hu_c : ContDiff ℝ 1 u := hs_c.mul hφ
  have hv_c : ContDiff ℝ 1 v := hs_c.mul hψ
  have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun x ↦
    (hu_c.differentiable one_ne_zero).differentiableAt
  have hv_diff : ∀ x, DifferentiableAt ℝ v x := fun x ↦
    (hv_c.differentiable one_ne_zero).differentiableAt
  have hu'_cont : Continuous (deriv u) := hu_c.continuous_deriv le_rfl
  have hv'_cont : Continuous (deriv v) := hv_c.continuous_deriv le_rfl
  have huv_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ star (u t) * v t)
        (star (deriv u x) * v x + star (u x) * deriv v x) x :=
    fun x _ ↦ hasDerivAt_star_complex_mul_left (hu_diff x) (hv_diff x)
  have huv_cont : Continuous (fun x ↦ star (deriv u x) * v x + star (u x) * deriv v x) :=
    ((hu'_cont.star).mul hv_c.continuous).add ((hu_c.continuous.star).mul hv'_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt huv_deriv
    (huv_cont.continuousOn.intervalIntegrable_of_Icc hab)
  have ha0 : star (u a) * v a = 0 := by
    have hφa : φ a = 0 := hsuppφ a (fun h ↦ lt_irrefl a h.1)
    simp [u, hφa]
  have hb0 : star (u b) * v b = 0 := by
    have hφb : φ b = 0 := hsuppφ b (fun h ↦ lt_irrefl b h.2)
    simp [u, hφb]
  rw [ha0, hb0, sub_zero] at hftc
  have hsplit :
      ∫ x in a..b, star (deriv u x) * v x + star (u x) * deriv v x =
        (∫ x in a..b, star (deriv u x) * v x) + ∫ x in a..b, star (u x) * deriv v x := by
    have h1 : IntervalIntegrable (fun x ↦ star (deriv u x) * v x) volume a b :=
      ((hu'_cont.star).mul hv_c.continuous).continuousOn.intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun x ↦ star (u x) * deriv v x) volume a b :=
      ((hu_c.continuous.star).mul hv'_cont).continuousOn.intervalIntegrable_of_Icc hab
    exact intervalIntegral.integral_add h1 h2
  rw [hsplit] at hftc
  have hsum0 : (∫ x in a..b, star (u x) * deriv v x) = -(∫ x in a..b, star (deriv u x) * v x) :=
    eq_neg_of_add_eq_zero_right hftc
  have hlhs :
      (∫ x in a..b, star (φ x) * (-I * (s x : ℂ) * deriv v x)) =
        (-I) * ∫ x in a..b, star (u x) * deriv v x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [u, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hrhs :
      (∫ x in a..b, star (-I * (s x : ℂ) * deriv u x) * ψ x) =
        I * ∫ x in a..b, star (deriv u x) * v x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [v, star_mul, Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hlhs, hrhs, hsum0]
  ring

private lemma contDiff_comp_eval {n : ℕ∞} {f : ℝ → (Fin 2 → ℂ)}
    (hf : ContDiff ℝ n f) (i : Fin 2) : ContDiff ℝ n (fun x ↦ f x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i).contDiff.comp hf

/-- **Formal Hermiticity (Symmetry)** of the LFV/PDM Dirac Hamiltonian: when $s = \sqrt{v_f}$ is
real and $C^1$ and the potentials $R, W, V$ are real-valued and continuous on $[a, b]$, $H_D$ is
symmetric on $C^1$ spinors $\Phi, \Psi$ vanishing outside $(a, b)$:
$\int_a^b \langle \Phi(x), (H_D \Psi)(x) \rangle\,\mathrm{d}x =
\int_a^b \langle (H_D \Phi)(x), \Psi(x) \rangle\,\mathrm{d}x$. -/
theorem diracHamiltonian_formal_hermitian {s R W V : ℝ → ℝ} {Φ Ψ : ℝ → (Fin 2 → ℂ)}
    {a b : ℝ} (hab : a ≤ b)
    (hs : ContDiff ℝ 1 s)
    (hR : ContinuousOn R (Set.Icc a b)) (hW : ContinuousOn W (Set.Icc a b))
    (hV : ContinuousOn V (Set.Icc a b))
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hsuppΦ : ∀ x ∉ Set.Ioo a b, Φ x = 0) :
    ∫ x in a..b, (star (Φ x) ⬝ᵥ
        diracHamiltonian (fun t ↦ (s t : ℂ)) (fun t ↦ (R t : ℂ)) (fun t ↦ (W t : ℂ))
          (fun t ↦ (V t : ℂ)) Ψ x) =
      ∫ x in a..b, (star (diracHamiltonian (fun t ↦ (s t : ℂ)) (fun t ↦ (R t : ℂ))
          (fun t ↦ (W t : ℂ)) (fun t ↦ (V t : ℂ)) Φ x) ⬝ᵥ Ψ x) := by
  let sC : ℝ → ℂ := fun t ↦ (s t : ℂ)
  let RC : ℝ → ℂ := fun t ↦ (R t : ℂ)
  let WC : ℝ → ℂ := fun t ↦ (W t : ℂ)
  let VC : ℝ → ℂ := fun t ↦ (V t : ℂ)
  let φ₀ : ℝ → ℂ := fun x ↦ Φ x 0
  let φ₁ : ℝ → ℂ := fun x ↦ Φ x 1
  let ψ₀ : ℝ → ℂ := fun x ↦ Ψ x 0
  let ψ₁ : ℝ → ℂ := fun x ↦ Ψ x 1
  have hφ₀_c : ContDiff ℝ 1 φ₀ := contDiff_comp_eval hΦ 0
  have hφ₁_c : ContDiff ℝ 1 φ₁ := contDiff_comp_eval hΦ 1
  have hψ₀_c : ContDiff ℝ 1 ψ₀ := contDiff_comp_eval hΨ 0
  have hψ₁_c : ContDiff ℝ 1 ψ₁ := contDiff_comp_eval hΨ 1
  have hsupp₀ : ∀ x ∉ Set.Ioo a b, φ₀ x = 0 := fun x hx ↦ congrFun (hsuppΦ x hx) 0
  have hsupp₁ : ∀ x ∉ Set.Ioo a b, φ₁ x = 0 := fun x hx ↦ congrFun (hsuppΦ x hx) 1
  let K0L : ℝ → ℂ := fun x ↦ star (φ₀ x) * (-I * sC x * deriv (fun t ↦ sC t * ψ₀ t) x)
  let K1L : ℝ → ℂ := fun x ↦ star (φ₁ x) * (I * sC x * deriv (fun t ↦ sC t * ψ₁ t) x)
  let K0R : ℝ → ℂ := fun x ↦ star (-I * sC x * deriv (fun t ↦ sC t * φ₀ t) x) * ψ₀ x
  let K1R : ℝ → ℂ := fun x ↦ star (I * sC x * deriv (fun t ↦ sC t * φ₁ t) x) * ψ₁ x
  let Alg : ℝ → ℂ := fun x ↦
    star (φ₀ x) * ((WC x - I * RC x) * ψ₁ x) + star (φ₁ x) * ((WC x + I * RC x) * ψ₀ x) +
      (star (φ₀ x) * (VC x * ψ₀ x) + star (φ₁ x) * (VC x * ψ₁ x))
  have hs_c : ContDiff ℝ 1 sC := Complex.ofRealCLM.contDiff.comp hs
  have hK0L_int : IntervalIntegrable K0L volume a b := by
    have hc : Continuous K0L :=
      (hφ₀_c.continuous.star).mul ((continuous_const.mul hs_c.continuous).mul
        ((hs_c.mul hψ₀_c).continuous_deriv le_rfl))
    exact hc.continuousOn.intervalIntegrable_of_Icc hab
  have hK1L_int : IntervalIntegrable K1L volume a b := by
    have hc : Continuous K1L :=
      (hφ₁_c.continuous.star).mul ((continuous_const.mul hs_c.continuous).mul
        ((hs_c.mul hψ₁_c).continuous_deriv le_rfl))
    exact hc.continuousOn.intervalIntegrable_of_Icc hab
  have hK0R_int : IntervalIntegrable K0R volume a b := by
    have hc : Continuous K0R :=
      (((continuous_const.mul hs_c.continuous).mul
        ((hs_c.mul hφ₀_c).continuous_deriv le_rfl)).star).mul hψ₀_c.continuous
    exact hc.continuousOn.intervalIntegrable_of_Icc hab
  have hK1R_int : IntervalIntegrable K1R volume a b := by
    have hc : Continuous K1R :=
      (((continuous_const.mul hs_c.continuous).mul
        ((hs_c.mul hφ₁_c).continuous_deriv le_rfl)).star).mul hψ₁_c.continuous
    exact hc.continuousOn.intervalIntegrable_of_Icc hab
  have hAlg_int : IntervalIntegrable Alg volume a b := by
    have hRc : ContinuousOn RC (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn hR
    have hWc : ContinuousOn WC (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn hW
    have hVc : ContinuousOn VC (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn hV
    have hc : ContinuousOn Alg (Set.Icc a b) :=
      (((hφ₀_c.continuous.continuousOn.star).mul
        ((hWc.sub (continuousOn_const.mul hRc)).mul hψ₁_c.continuous.continuousOn)).add
        ((hφ₁_c.continuous.continuousOn.star).mul
          ((hWc.add (continuousOn_const.mul hRc)).mul hψ₀_c.continuous.continuousOn))).add
        (((hφ₀_c.continuous.continuousOn.star).mul (hVc.mul hψ₀_c.continuous.continuousOn)).add
          ((hφ₁_c.continuous.continuousOn.star).mul (hVc.mul hψ₁_c.continuous.continuousOn)))
    exact hc.intervalIntegrable_of_Icc hab
  have hLHS_pt : ∀ x,
      star (Φ x) ⬝ᵥ diracHamiltonian sC RC WC VC Ψ x = K0L x + K1L x + Alg x := by
    intro x
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, diracHamiltonian_def, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec,
      diracMomentumOp_def, cons_val_zero, cons_val_one, K0L, K1L, Alg, φ₀, φ₁, ψ₀, ψ₁]
    ring
  have hRHS_pt : ∀ x,
      star (diracHamiltonian sC RC WC VC Φ x) ⬝ᵥ Ψ x = K0R x + K1R x + Alg x := by
    intro x
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, diracHamiltonian_def, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec,
      diracMomentumOp_def, cons_val_zero, cons_val_one, K0R, K1R, Alg, φ₀, φ₁, ψ₀, ψ₁,
      RC, WC, VC, Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h0 : ∫ x in a..b, K0L x = ∫ x in a..b, K0R x :=
    integral_symm_momentum_compact hab hs hφ₀_c hψ₀_c hsupp₀
  have h1 : ∫ x in a..b, K1L x = ∫ x in a..b, K1R x := by
    have hs1 := integral_symm_momentum_compact hab hs hφ₁_c hψ₁_c hsupp₁
    have hl : (fun x ↦ K1L x) =
        (fun x ↦ -(star (φ₁ x) * (-I * sC x * deriv (fun t ↦ sC t * ψ₁ t) x))) := by
      ext x; dsimp [K1L]; ring
    have hr : (fun x ↦ K1R x) =
        (fun x ↦ -(star (-I * sC x * deriv (fun t ↦ sC t * φ₁ t) x) * ψ₁ x)) := by
      ext x
      simp only [K1R, sC, star_mul, Complex.star_def, map_neg, Complex.conj_I]
      ring
    rw [hl, hr, intervalIntegral.integral_neg, intervalIntegral.integral_neg, hs1]
  calc
    ∫ x in a..b, star (Φ x) ⬝ᵥ diracHamiltonian sC RC WC VC Ψ x
        = ∫ x in a..b, (K0L x + K1L x + Alg x) :=
          intervalIntegral.integral_congr fun x _ ↦ hLHS_pt x
    _ = (∫ x in a..b, K0L x) + (∫ x in a..b, K1L x) + (∫ x in a..b, Alg x) := by
          rw [intervalIntegral.integral_add (hK0L_int.add hK1L_int) hAlg_int,
            intervalIntegral.integral_add hK0L_int hK1L_int]
    _ = (∫ x in a..b, K0R x) + (∫ x in a..b, K1R x) + (∫ x in a..b, Alg x) := by
          rw [h0, h1]
    _ = ∫ x in a..b, (K0R x + K1R x + Alg x) := by
          rw [← intervalIntegral.integral_add hK0R_int hK1R_int,
            ← intervalIntegral.integral_add (hK0R_int.add hK1R_int) hAlg_int]
    _ = ∫ x in a..b, star (diracHamiltonian sC RC WC VC Φ x) ⬝ᵥ Ψ x :=
          intervalIntegral.integral_congr fun x _ ↦ (hRHS_pt x).symm

/-! ### Section 1 & 4.1: Parity--Time ($\mathcal{PT}$) Transformations and Commutators -/

/-- Standard scalar-spinor parity-time operator $(\mathcal{PT}_0 \Psi)(x) = \overline{\Psi(-x)}$. -/
@[expose] def pt0Transform (Ψ : ℝ → (Fin 2 → ℂ)) (x : ℝ) : Fin 2 → ℂ :=
  star (Ψ (-x))

theorem pt0Transform_def (Ψ : ℝ → (Fin 2 → ℂ)) (x : ℝ) :
    pt0Transform Ψ x = star (Ψ (-x)) :=
  rfl

/-- Matrix-conjugated parity-time operator
$(\mathcal{PT}_3 \Psi)(x) = \sigma_3\, \overline{\Psi(-x)}$. -/
@[expose] noncomputable def pt3Transform (Ψ : ℝ → (Fin 2 → ℂ)) (x : ℝ) : Fin 2 → ℂ :=
  sigma3 *ᵥ star (Ψ (-x))

theorem pt3Transform_def (Ψ : ℝ → (Fin 2 → ℂ)) (x : ℝ) :
    pt3Transform Ψ x = sigma3 *ᵥ star (Ψ (-x)) :=
  rfl

private lemma deriv_star_comp_neg {φ : ℝ → ℂ} {x : ℝ} (hφ : DifferentiableAt ℝ φ (-x)) :
    deriv (fun t ↦ star (φ (-t))) x = -star (deriv φ (-x)) := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h1 : HasDerivAt (fun t ↦ φ (-t)) (-deriv φ (-x)) x := by
    simpa [Function.comp_def] using hφ.hasDerivAt.scomp x hneg
  simpa using h1.star.deriv

/-- Eq. (1.1) (`main.tex:85`): $\mathcal{PT}_0$ commutes with the momentum operator
$p_x = -i\partial_x$. -/
theorem pt0_momentum_comm (φ : ℝ → ℂ) {x : ℝ} (hφ : DifferentiableAt ℝ φ (-x)) :
    -I * deriv (fun t ↦ star (φ (-t))) x = star (-I * deriv φ (-x)) := by
  rw [deriv_star_comp_neg hφ]
  simp

/-- Exact characterization of $[H_D, \mathcal{PT}_0] = 0$ on $C^1$ spinors when
$s^*(-t) = s(t)$ globally: $\mathcal{PT}_0 (H_D \Psi)(x) = H_D (\mathcal{PT}_0 \Psi)(x)$ holds for
all $C^1$ spinors iff $V^*(-x) = V(x)$, $W^*(-x) = W(x)$, and $R^*(-x) = -R(x)$. -/
theorem diracHamiltonian_pt0_comm_iff {s R W V : ℝ → ℂ} (x : ℝ)
    (hs_sym : ∀ t, star (s (-t)) = s t)
    (hs_diff_neg : DifferentiableAt ℝ s (-x)) :
    (∀ Ψ : ℝ → (Fin 2 → ℂ),
      DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) →
      DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) →
      pt0Transform (diracHamiltonian s R W V Ψ) x =
        diracHamiltonian s R W V (pt0Transform Ψ) x) ↔
      (star (V (-x)) = V x ∧ star (W (-x)) = W x ∧ star (R (-x)) = -R x) := by
  have hmom : ∀ (φ : ℝ → ℂ), DifferentiableAt ℝ φ (-x) →
      diracMomentumOp s (fun t ↦ star (φ (-t))) x = star (diracMomentumOp s φ (-x)) := by
    intro φ hφ
    have hfun : (fun t ↦ s t * star (φ (-t))) = (fun t ↦ star (s (-t) * φ (-t))) := by
      ext t; rw [← hs_sym t, star_mul']
    have hu : DifferentiableAt ℝ (fun t ↦ s t * φ t) (-x) := hs_diff_neg.mul hφ
    have hderiv : deriv (fun t ↦ s t * star (φ (-t))) x =
        -star (deriv (fun t ↦ s t * φ t) (-x)) := by
      rw [hfun]
      exact deriv_star_comp_neg hu
    rw [diracMomentumOp_def, diracMomentumOp_def, hderiv, ← hs_sym x]
    simp only [star_mul, Complex.star_def, map_neg, Complex.conj_I]
    ring
  constructor
  · intro hcomm
    have hc1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℂ)) (-x) := differentiableAt_const _
    have hc0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℂ)) (-x) := differentiableAt_const _
    have hA := hcomm (fun _ ↦ ![1, 0]) hc1 hc0
    have hB := hcomm (fun _ ↦ ![0, 1]) hc0 hc1
    have hA0 := congrFun hA 0
    have hA1 := congrFun hA 1
    have hB0 := congrFun hB 0
    have hm1 : diracMomentumOp s (fun _ : ℝ ↦ (1 : ℂ)) x =
        starRingEnd ℂ (diracMomentumOp s (fun _ : ℝ ↦ (1 : ℂ)) (-x)) := by
      simpa [Complex.star_def] using hmom (fun _ ↦ (1 : ℂ)) hc1
    have hm0 : diracMomentumOp s (fun _ : ℝ ↦ (0 : ℂ)) x = 0 := by
      simp [diracMomentumOp_def]
    have hm0_neg : diracMomentumOp s (fun _ : ℝ ↦ (0 : ℂ)) (-x) = 0 := by
      simp [diracMomentumOp_def]
    simp only [pt0Transform_def, diracHamiltonian_def, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_zero, cons_val_one,
      Complex.star_def, map_one, map_zero, map_add, map_mul, map_neg, Complex.conj_I,
      hm0_neg, hm0, mul_one, mul_zero, add_zero, zero_add, neg_zero] at hA0 hA1 hB0
    have hV : star (V (-x)) = V x := by
      rw [Complex.star_def]
      rw [hm1] at hA0
      linear_combination hA0
    have hW_plus : star (W (-x)) - I * star (R (-x)) = W x + I * R x := by
      simp only [Complex.star_def]
      linear_combination hA1
    have hW_minus : star (W (-x)) + I * star (R (-x)) = W x - I * R x := by
      simp only [Complex.star_def]
      linear_combination hB0
    have hW : star (W (-x)) = W x := by
      linear_combination (hW_plus + hW_minus) / 2
    have hIR : I * star (R (-x)) = -(I * R x) := by
      linear_combination (hW_minus - hW_plus) / 2
    have hR : star (R (-x)) = -R x := by
      calc
        star (R (-x)) = (-I) * (I * star (R (-x))) := by ring_nf; simp
        _ = (-I) * (-(I * R x)) := by rw [hIR]
        _ = -R x := by ring_nf; simp
    exact ⟨hV, hW, hR⟩
  · rintro ⟨hV, hW, hR⟩ Ψ hΨ0 hΨ1
    have hm0 := hmom (fun t ↦ Ψ t 0) hΨ0
    have hm1 := hmom (fun t ↦ Ψ t 1) hΨ1
    have hV' : starRingEnd ℂ (V (-x)) = V x := by simpa [Complex.star_def] using hV
    have hW' : starRingEnd ℂ (W (-x)) = W x := by simpa [Complex.star_def] using hW
    have hR' : starRingEnd ℂ (R (-x)) = -R x := by simpa [Complex.star_def] using hR
    have hm0' : diracMomentumOp s (fun t ↦ starRingEnd ℂ (Ψ (-t) 0)) x =
        starRingEnd ℂ (diracMomentumOp s (fun t ↦ Ψ t 0) (-x)) := by
      simpa [Complex.star_def] using hm0
    have hm1' : diracMomentumOp s (fun t ↦ starRingEnd ℂ (Ψ (-t) 1)) x =
        starRingEnd ℂ (diracMomentumOp s (fun t ↦ Ψ t 1) (-x)) := by
      simpa [Complex.star_def] using hm1
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [pt0Transform_def, diracHamiltonian_def, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_zero,
        Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I, hV', hW', hR', hm0']
      ring
    · simp only [pt0Transform_def, diracHamiltonian_def, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_one, cons_val_zero,
        Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I, hV', hW', hR', hm1']
      ring

/-- Exact characterization of $[H_D, \mathcal{PT}_3] = 0$ (matching Eq. (4.3), `main.tex:196`) on
$C^1$ spinors when $s^*(-t) = s(t)$ globally: $\mathcal{PT}_3 (H_D \Psi)(x) =
H_D (\mathcal{PT}_3 \Psi)(x)$ iff $V^*(-x) = V(x)$, $R^*(-x) = R(x)$, and $W^*(-x) = -W(x)$. -/
theorem diracHamiltonian_pt3_comm_iff {s R W V : ℝ → ℂ} (x : ℝ)
    (hs_sym : ∀ t, star (s (-t)) = s t)
    (hs_diff_neg : DifferentiableAt ℝ s (-x)) :
    (∀ Ψ : ℝ → (Fin 2 → ℂ),
      DifferentiableAt ℝ (fun t ↦ Ψ t 0) (-x) →
      DifferentiableAt ℝ (fun t ↦ Ψ t 1) (-x) →
      pt3Transform (diracHamiltonian s R W V Ψ) x =
        diracHamiltonian s R W V (pt3Transform Ψ) x) ↔
      (star (V (-x)) = V x ∧ star (R (-x)) = R x ∧ star (W (-x)) = -W x) := by
  have hmom : ∀ (φ : ℝ → ℂ), DifferentiableAt ℝ φ (-x) →
      diracMomentumOp s (fun t ↦ star (φ (-t))) x = star (diracMomentumOp s φ (-x)) := by
    intro φ hφ
    have hfun : (fun t ↦ s t * star (φ (-t))) = (fun t ↦ star (s (-t) * φ (-t))) := by
      ext t; rw [← hs_sym t, star_mul']
    have hu : DifferentiableAt ℝ (fun t ↦ s t * φ t) (-x) := hs_diff_neg.mul hφ
    have hderiv : deriv (fun t ↦ s t * star (φ (-t))) x =
        -star (deriv (fun t ↦ s t * φ t) (-x)) := by
      rw [hfun]
      exact deriv_star_comp_neg hu
    rw [diracMomentumOp_def, diracMomentumOp_def, hderiv, ← hs_sym x]
    simp only [star_mul, Complex.star_def, map_neg, Complex.conj_I]
    ring
  have hmom_neg : ∀ (φ : ℝ → ℂ), DifferentiableAt ℝ φ (-x) →
      diracMomentumOp s (fun t ↦ -star (φ (-t))) x = -star (diracMomentumOp s φ (-x)) := by
    intro φ hφ
    have hm : diracMomentumOp s (fun t ↦ star (-φ (-t))) x =
        star (diracMomentumOp s (fun t ↦ -φ t) (-x)) := hmom (fun t ↦ -φ t) hφ.neg
    have hfun1 : (fun t ↦ -star (φ (-t))) = (fun t ↦ star (-φ (-t))) := by
      ext t; simp
    have hd_neg : deriv (fun t ↦ s t * -φ t) (-x) = -deriv (fun t ↦ s t * φ t) (-x) := by
      have hfun2 : (fun t ↦ s t * -φ t) = (fun t ↦ -(s t * φ t)) := by
        ext t; ring
      rw [hfun2]
      exact deriv.neg (f := fun t ↦ s t * φ t)
    rw [hfun1, hm, diracMomentumOp_def, diracMomentumOp_def, hd_neg]
    simp
  constructor
  · intro hcomm
    have hc1 : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℂ)) (-x) := differentiableAt_const _
    have hc0 : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℂ)) (-x) := differentiableAt_const _
    have hA := hcomm (fun _ ↦ ![1, 0]) hc1 hc0
    have hB := hcomm (fun _ ↦ ![0, 1]) hc0 hc1
    have hA0 := congrFun hA 0
    have hA1 := congrFun hA 1
    have hB0 := congrFun hB 0
    have hm1 : diracMomentumOp s (fun _ : ℝ ↦ (1 : ℂ)) x =
        starRingEnd ℂ (diracMomentumOp s (fun _ : ℝ ↦ (1 : ℂ)) (-x)) := by
      simpa [Complex.star_def] using hmom (fun _ ↦ (1 : ℂ)) hc1
    have hm0 : diracMomentumOp s (fun _ : ℝ ↦ (0 : ℂ)) x = 0 := by
      simp [diracMomentumOp_def]
    have hm0_neg : diracMomentumOp s (fun _ : ℝ ↦ (0 : ℂ)) (-x) = 0 := by
      simp [diracMomentumOp_def]
    simp only [pt3Transform_def, diracHamiltonian_def, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_zero, cons_val_one,
      Complex.star_def, map_one, map_zero, map_add, map_mul, map_neg, Complex.conj_I,
      hm0_neg, hm0, mul_one, mul_zero, add_zero, zero_add, neg_zero] at hA0 hA1 hB0
    have hV : star (V (-x)) = V x := by
      rw [Complex.star_def]
      rw [hm1] at hA0
      linear_combination hA0
    have h1 : -(star (W (-x)) - I * star (R (-x))) = W x + I * R x := by
      simp only [Complex.star_def]
      linear_combination hA1
    have h2 : star (W (-x)) + I * star (R (-x)) = -(W x - I * R x) := by
      simp only [Complex.star_def]
      linear_combination hB0
    have hW : star (W (-x)) = -W x := by
      linear_combination (h2 - h1) / 2
    have hIR : I * star (R (-x)) = I * R x := by
      linear_combination (h1 + h2) / 2
    have hR : star (R (-x)) = R x := by
      calc
        star (R (-x)) = (-I) * (I * star (R (-x))) := by ring_nf; simp
        _ = (-I) * (I * R x) := by rw [hIR]
        _ = R x := by ring_nf; simp
    exact ⟨hV, hR, hW⟩
  · rintro ⟨hV, hR, hW⟩ Ψ hΨ0 hΨ1
    have hm0 := hmom (fun t ↦ Ψ t 0) hΨ0
    have hm1 := hmom_neg (fun t ↦ Ψ t 1) hΨ1
    have hV' : starRingEnd ℂ (V (-x)) = V x := by simpa [Complex.star_def] using hV
    have hW' : starRingEnd ℂ (W (-x)) = -W x := by simpa [Complex.star_def] using hW
    have hR' : starRingEnd ℂ (R (-x)) = R x := by simpa [Complex.star_def] using hR
    have hm0' : diracMomentumOp s (fun t ↦ starRingEnd ℂ (Ψ (-t) 0)) x =
        starRingEnd ℂ (diracMomentumOp s (fun t ↦ Ψ t 0) (-x)) := by
      simpa [Complex.star_def] using hm0
    have hm1' : diracMomentumOp s (fun t ↦ -starRingEnd ℂ (Ψ (-t) 1)) x =
        -starRingEnd ℂ (diracMomentumOp s (fun t ↦ Ψ t 1) (-x)) := by
      simpa [Complex.star_def] using hm1
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [pt3Transform_def, diracHamiltonian_def, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_one, cons_val_zero,
        Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I, hV', hW', hR', hm0']
      ring
    · simp only [pt3Transform_def, diracHamiltonian_def, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, sigma1_mulVec, sigma2_mulVec, sigma3_mulVec, cons_val_one, cons_val_zero,
        Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I, hV', hW', hR', hm1']
      ring

/-! ### Section 3: Decoupling the Dirac System and Complex Transformation $z = -i x$ -/

/-- The auxiliary function $f(x) = i\, v_f(x)\, \frac{W'(x) - i R'(x)}{W(x) - i R(x)}$
of Eq. (3.7) (`main.tex:167`), with $v_f(x) = s(x)^2$. -/
@[expose] noncomputable def decoupledF (s R W : ℝ → ℂ) (x : ℝ) : ℂ :=
  I * s x ^ 2 * ((deriv W x - I * deriv R x) / (W x - I * R x))

theorem decoupledF_def (s R W : ℝ → ℂ) (x : ℝ) :
    decoupledF s R W x = I * s x ^ 2 * ((deriv W x - I * deriv R x) / (W x - I * R x)) :=
  rfl

/-- Complex-coordinate form of the auxiliary function in $z = -i x$ (Eq. (3.9), `main.tex:177`):
$f(z) = v_f(z)\, \frac{\dot{W}(z) - i \dot{R}(z)}{W(z) - i R(z)}$. -/
@[expose] noncomputable def decoupledFComplex (vf Rz Wz : ℂ → ℂ) (z : ℂ) : ℂ :=
  vf z * ((deriv Wz z - I * deriv Rz z) / (Wz z - I * Rz z))

theorem decoupledFComplex_def (vf Rz Wz : ℂ → ℂ) (z : ℂ) :
    decoupledFComplex vf Rz Wz z =
      vf z * ((deriv Wz z - I * deriv Rz z) / (Wz z - I * Rz z)) :=
  rfl

/-- Decoupling transformation Eq. (3.5) (`main.tex:158`):
$\xi_1(x) = \frac{\sqrt{v_f(x)}\,\psi_1(x)}{W(x) - i R(x)}$. -/
@[expose] noncomputable def xi1FromPsi1 (s R W ψ₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  s x * ψ₁ x / (W x - I * R x)

theorem xi1FromPsi1_def (s R W ψ₁ : ℝ → ℂ) (x : ℝ) :
    xi1FromPsi1 s R W ψ₁ x = s x * ψ₁ x / (W x - I * R x) :=
  rfl

/-- Decoupling transformation Eq. (3.5) (`main.tex:158`):
$\xi_2(x) = \frac{\sqrt{v_f(x)}\,\psi_2(x)}{W(x) + i R(x)}$. -/
@[expose] noncomputable def xi2FromPsi2 (s R W ψ₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  s x * ψ₂ x / (W x + I * R x)

theorem xi2FromPsi2_def (s R W ψ₂ : ℝ → ℂ) (x : ℝ) :
    xi2FromPsi2 s R W ψ₂ x = s x * ψ₂ x / (W x + I * R x) :=
  rfl

/-- Lower spinor component $\psi_2(x)$ reconstructed from $\xi_1(x)$ and $\xi_1'(x)$ via Eq. (3.3):
$\psi_2(x) = \frac{1}{\sqrt{v_f(x)}}\bigl(i v_f(x)\,\xi_1'(x) +
(E - V(x) + f(x))\,\xi_1(x)\bigr)$. -/
@[expose] noncomputable def psi2FromXi1 (s V f : ℝ → ℂ) (E : ℂ) (ξ₁ ξ₁' : ℝ → ℂ) (x : ℝ) : ℂ :=
  (I * s x ^ 2 * ξ₁' x + (E - V x + f x) * ξ₁ x) / s x

theorem psi2FromXi1_def (s V f : ℝ → ℂ) (E : ℂ) (ξ₁ ξ₁' : ℝ → ℂ) (x : ℝ) :
    psi2FromXi1 s V f E ξ₁ ξ₁' x =
      (I * s x ^ 2 * ξ₁' x + (E - V x + f x) * ξ₁ x) / s x :=
  rfl

/-- Coupled first-order system satisfied by $(\xi_1, \xi_2)$ (`main.tex:160`) induced by the
coupled Dirac system Eqs. (3.3)--(3.4) under Eq. (3.5). -/
theorem diracCoupled_to_xi_coupled {s R W V ψ₁ ψ₂ : ℝ → ℂ} {E : ℂ} {x : ℝ}
    (hs_ne : s x ≠ 0) (hWR_sub : W x - I * R x ≠ 0) (hWR_add : W x + I * R x ≠ 0)
    (hs : DifferentiableAt ℝ s x) (hR : DifferentiableAt ℝ R x) (hW : DifferentiableAt ℝ W x)
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ x)
    (hc1 : -I * s x * deriv (fun t ↦ s t * ψ₁ t) x + (W x - I * R x) * ψ₂ x = (E - V x) * ψ₁ x)
    (hc2 : I * s x * deriv (fun t ↦ s t * ψ₂ t) x + (W x + I * R x) * ψ₁ x = (E - V x) * ψ₂ x) :
    let vf := fun t ↦ s t ^ 2
    let f := decoupledF s R W
    let ξ₁ := xi1FromPsi1 s R W ψ₁
    let ξ₂ := xi2FromPsi2 s R W ψ₂
    (-I * vf x * deriv ξ₁ x - f x * ξ₁ x + (W x + I * R x) * ξ₂ x = (E - V x) * ξ₁ x) ∧
    (I * vf x * deriv ξ₂ x +
        I * vf x * ((deriv W x + I * deriv R x) / (W x + I * R x)) * ξ₂ x +
        (W x - I * R x) * ξ₁ x = (E - V x) * ξ₂ x) := by
  intro vf f ξ₁ ξ₂
  have hWR_sub_ev : ∀ᶠ t in 𝓝 x, W t - I * R t ≠ 0 :=
    (hW.continuousAt.sub (continuousAt_const.mul hR.continuousAt)).eventually_ne hWR_sub
  have hWR_add_ev : ∀ᶠ t in 𝓝 x, W t + I * R t ≠ 0 :=
    (hW.continuousAt.add (continuousAt_const.mul hR.continuousAt)).eventually_ne hWR_add
  have hξ₁ : DifferentiableAt ℝ ξ₁ x :=
    (hs.mul hψ₁).div (hW.sub (hR.const_mul I)) hWR_sub
  have hξ₂ : DifferentiableAt ℝ ξ₂ x :=
    (hs.mul hψ₂).div (hW.add (hR.const_mul I)) hWR_add
  have hloc1 : (fun t ↦ s t * ψ₁ t) =ᶠ[𝓝 x] (fun t ↦ (W t - I * R t) * ξ₁ t) := by
    filter_upwards [hWR_sub_ev] with t ht
    simp only [ξ₁, xi1FromPsi1_def]
    field_simp [ht]
  have hloc2 : (fun t ↦ s t * ψ₂ t) =ᶠ[𝓝 x] (fun t ↦ (W t + I * R t) * ξ₂ t) := by
    filter_upwards [hWR_add_ev] with t ht
    simp only [ξ₂, xi2FromPsi2_def]
    field_simp [ht]
  have hd1 : deriv (fun t ↦ s t * ψ₁ t) x =
      (deriv W x - I * deriv R x) * ξ₁ x + (W x - I * R x) * deriv ξ₁ x := by
    have hd := ((hW.hasDerivAt.sub (hR.hasDerivAt.const_mul I)).fun_mul
      hξ₁.hasDerivAt).congr_of_eventuallyEq hloc1
    simpa using hd.deriv
  have hd2 : deriv (fun t ↦ s t * ψ₂ t) x =
      (deriv W x + I * deriv R x) * ξ₂ x + (W x + I * R x) * deriv ξ₂ x := by
    have hd := ((hW.hasDerivAt.add (hR.hasDerivAt.const_mul I)).fun_mul
      hξ₂.hasDerivAt).congr_of_eventuallyEq hloc2
    simpa using hd.deriv
  have hψ₁_eq : ψ₁ x = (W x - I * R x) * ξ₁ x / s x := by
    simp only [ξ₁, xi1FromPsi1_def]
    field_simp [hs_ne, hWR_sub]
  have hψ₂_eq : ψ₂ x = (W x + I * R x) * ξ₂ x / s x := by
    simp only [ξ₂, xi2FromPsi2_def]
    field_simp [hs_ne, hWR_add]
  refine ⟨?_, ?_⟩
  · have hc1' := congrArg (fun z ↦ s x * z / (W x - I * R x)) hc1
    rw [hd1, hψ₁_eq, hψ₂_eq] at hc1'
    dsimp only [vf, f, decoupledF_def]
    field_simp [hs_ne, hWR_sub] at hc1' ⊢
    linear_combination hc1'
  · have hc2' := congrArg (fun z ↦ s x * z / (W x + I * R x)) hc2
    rw [hd2, hψ₁_eq, hψ₂_eq] at hc2'
    dsimp only [vf]
    field_simp [hs_ne, hWR_add] at hc2' ⊢
    linear_combination hc2'

/-- Forward decoupling (Eqs. (3.3)--(3.7), `main.tex:152--167`): if $(\psi_1, \psi_2)$ solves the
coupled Dirac system near $x$, then $\xi_1 = \sqrt{v_f}\psi_1 / (W - iR)$ solves the second-order
ODE Eq. (3.6) in $x$. -/
theorem diracCoupled_to_decoupledODE_x {s R W V ψ₁ ψ₂ : ℝ → ℂ} {E : ℂ} {x : ℝ}
    (hs_ne : s x ≠ 0) (hWR_ne : W x - I * R x ≠ 0)
    (hs_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ s t)
    (hR_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ R t)
    (hW_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ W t)
    (hV : DifferentiableAt ℝ V x)
    (hf_diff : DifferentiableAt ℝ (decoupledF s R W) x)
    (hψ₁_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ ψ₁ t)
    (hξ₁' : DifferentiableAt ℝ (deriv (xi1FromPsi1 s R W ψ₁)) x)
    (hcoupled1 : ∀ᶠ t in 𝓝 x,
      -I * s t * deriv (fun u ↦ s u * ψ₁ u) t + (W t - I * R t) * ψ₂ t =
        (E - V t) * ψ₁ t)
    (hcoupled2 : I * s x * deriv (fun u ↦ s u * ψ₂ u) x + (W x + I * R x) * ψ₁ x =
      (E - V x) * ψ₂ x) :
    let vf := fun t ↦ s t ^ 2
    let f := decoupledF s R W
    let ξ₁ := xi1FromPsi1 s R W ψ₁
    iteratedDeriv 2 ξ₁ x +
        ((deriv vf x - I * f x) / vf x) * deriv ξ₁ x +
        ((I * vf x * (deriv V x - deriv f x) + E ^ 2 + E * (f x - 2 * V x) -
            (W x ^ 2 + R x ^ 2) + V x ^ 2 - V x * f x) / vf x ^ 2) * ξ₁ x = 0 := by
  let vf : ℝ → ℂ := fun t ↦ s t ^ 2
  let f : ℝ → ℂ := decoupledF s R W
  let ξ₁ : ℝ → ℂ := xi1FromPsi1 s R W ψ₁
  have hs : DifferentiableAt ℝ s x := hs_ev.self_of_nhds
  have hR : DifferentiableAt ℝ R x := hR_ev.self_of_nhds
  have hW : DifferentiableAt ℝ W x := hW_ev.self_of_nhds
  have hψ₁ : DifferentiableAt ℝ ψ₁ x := hψ₁_ev.self_of_nhds
  have hvf_deriv : HasDerivAt vf (2 * s x * deriv s x) x := by
    convert (hs.hasDerivAt.pow 2) using 1
    ring
  have hs_ne_ev : ∀ᶠ t in 𝓝 x, s t ≠ 0 := hs.continuousAt.eventually_ne hs_ne
  have hWR_ne_ev : ∀ᶠ t in 𝓝 x, W t - I * R t ≠ 0 :=
    (hW.continuousAt.sub (continuousAt_const.mul hR.continuousAt)).eventually_ne hWR_ne
  have hξ₁_ev : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ ξ₁ t := by
    filter_upwards [hs_ev, hψ₁_ev, hW_ev, hR_ev, hWR_ne_ev] with t hst hψt hWt hRt hWRt
    exact (hst.mul hψt).div (hWt.sub (hRt.const_mul I)) hWRt
  have hξ₁ : DifferentiableAt ℝ ξ₁ x := hξ₁_ev.self_of_nhds
  have hsψ₂_ev : (fun t ↦ s t * ψ₂ t) =ᶠ[𝓝 x]
      (fun t ↦ I * vf t * deriv ξ₁ t + (E - V t + f t) * ξ₁ t) := by
    have hξ₁_nhds : ∀ᶠ t in 𝓝 x, (fun u ↦ s u * ψ₁ u) =ᶠ[𝓝 t]
        (fun u ↦ (W u - I * R u) * ξ₁ u) := by
      refine eventually_eventually_nhds.mpr ?_
      filter_upwards [hWR_ne_ev] with u hu
      simp only [ξ₁, xi1FromPsi1_def]
      field_simp [hu]
    filter_upwards [hs_ne_ev, hWR_ne_ev, hW_ev, hR_ev, hξ₁_ev, hξ₁_nhds, hcoupled1]
      with t hst hWRt hWt hRt hξt hloc hc1
    have hprod_deriv : deriv (fun u ↦ s u * ψ₁ u) t =
        (deriv W t - I * deriv R t) * ξ₁ t + (W t - I * R t) * deriv ξ₁ t := by
      have hd := ((hWt.hasDerivAt.sub (hRt.hasDerivAt.const_mul I)).fun_mul
        hξt.hasDerivAt).congr_of_eventuallyEq hloc
      simpa using hd.deriv
    have hψ₁_eq : ψ₁ t = (W t - I * R t) * ξ₁ t / s t := by
      simp only [ξ₁, xi1FromPsi1_def]
      field_simp [hst, hWRt]
    rw [hprod_deriv, hψ₁_eq] at hc1
    have hc2 : (W t - I * R t) * (s t * ψ₂ t) =
        (W t - I * R t) * (I * vf t * deriv ξ₁ t + (E - V t + f t) * ξ₁ t) := by
      have hsub := congrArg (fun z ↦ s t * z) hc1
      dsimp only [vf, f, decoupledF_def]
      field_simp [hst, hWRt] at hsub ⊢
      ring_nf at hsub ⊢
      simp only [I_sq] at hsub ⊢
      linear_combination hsub
    exact mul_left_cancel₀ hWRt hc2
  have hsψ₂_deriv : HasDerivAt (fun t ↦ s t * ψ₂ t)
      (I * (2 * s x * deriv s x) * deriv ξ₁ x + I * vf x * iteratedDeriv 2 ξ₁ x +
        ((-deriv V x + deriv f x) * ξ₁ x + (E - V x + f x) * deriv ξ₁ x)) x := by
    have h1 : HasDerivAt (fun t ↦ I * vf t * deriv ξ₁ t)
        (I * (2 * s x * deriv s x) * deriv ξ₁ x + I * vf x * iteratedDeriv 2 ξ₁ x) x := by
      have hd := (hvf_deriv.const_mul I).fun_mul hξ₁'.hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd
    have h2 : HasDerivAt (fun t ↦ (E - V t + f t) * ξ₁ t)
        ((-deriv V x + deriv f x) * ξ₁ x + (E - V x + f x) * deriv ξ₁ x) x := by
      have hd := ((hasDerivAt_const x E).fun_sub hV.hasDerivAt |>.fun_add
        hf_diff.hasDerivAt).fun_mul hξ₁.hasDerivAt
      simpa using hd
    exact (h1.fun_add h2).congr_of_eventuallyEq hsψ₂_ev
  have hψ₂_x : s x * ψ₂ x = I * vf x * deriv ξ₁ x + (E - V x + f x) * ξ₁ x :=
    hsψ₂_ev.self_of_nhds
  have hψ₁_x : ψ₁ x = (W x - I * R x) * ξ₁ x / s x := by
    simp only [ξ₁, xi1FromPsi1_def]
    field_simp [hs_ne, hWR_ne]
  have hc2_scaled := congrArg (fun z ↦ s x * z) hcoupled2
  rw [hsψ₂_deriv.deriv] at hc2_scaled
  have h_cleared :
      vf x ^ 2 * iteratedDeriv 2 ξ₁ x + vf x * (deriv vf x - I * f x) * deriv ξ₁ x +
        (I * vf x * (deriv V x - deriv f x) + E ^ 2 + E * (f x - 2 * V x) -
          (W x ^ 2 + R x ^ 2) + V x ^ 2 - V x * f x) * ξ₁ x = 0 := by
    have hvf_eq : deriv vf x = 2 * s x * deriv s x := hvf_deriv.deriv
    have hm1 : s x * ψ₂ x = I * vf x * deriv ξ₁ x + (E - V x + f x) * ξ₁ x := hψ₂_x
    have halg : (W x + I * R x) * (W x - I * R x) = W x ^ 2 + R x ^ 2 := by
      ring_nf; simp [I_sq]
    have hmul :
        (W x + I * R x) * ((W x - I * R x) * ξ₁ x / s x) = (W x ^ 2 + R x ^ 2) * ξ₁ x / s x := by
      rw [← halg]; ring
    rw [hψ₁_x, hmul] at hc2_scaled
    dsimp only [vf] at hc2_scaled hm1 ⊢
    rw [hvf_eq]
    field_simp [hs_ne] at hc2_scaled
    ring_nf at hc2_scaled hm1 ⊢
    simp only [I_sq] at hc2_scaled hm1 ⊢
    linear_combination -hc2_scaled - (E - V x) * hm1
  have hvf_ne : vf x ≠ 0 := pow_ne_zero 2 hs_ne
  field_simp [hvf_ne]
  linear_combination h_cleared

/-- Converse decoupling (reconstruction of a Dirac eigenspinor from a solution of Eq. (3.6)): if
$\xi_1$ solves the second-order ODE Eq. (3.6) at $x$ with $s(x) \neq 0$ and $W(x) - i R(x) \neq 0$,
then setting $\psi_1 = (W - iR)\xi_1 / s$ and $\psi_2 = \mathtt{psi2FromXi1}\, s\, V\, f\, E\,
\xi_1\, \xi_1'$ satisfies the coupled Dirac system Eqs. (3.3)--(3.4) at $x$. -/
theorem decoupledODE_x_to_diracCoupled {s R W V ξ₁ : ℝ → ℂ} {E : ℂ} {x : ℝ}
    (hs_ne : s x ≠ 0) (hWR_ne : W x - I * R x ≠ 0)
    (hs : DifferentiableAt ℝ s x) (hR : DifferentiableAt ℝ R x) (hW : DifferentiableAt ℝ W x)
    (hV : DifferentiableAt ℝ V x)
    (hξ₁ : DifferentiableAt ℝ ξ₁ x) (hξ₁' : DifferentiableAt ℝ (deriv ξ₁) x)
    (hf_diff : DifferentiableAt ℝ (decoupledF s R W) x)
    (hode :
      let vf := fun t ↦ s t ^ 2
      let f := decoupledF s R W
      iteratedDeriv 2 ξ₁ x +
          ((deriv vf x - I * f x) / vf x) * deriv ξ₁ x +
          ((I * vf x * (deriv V x - deriv f x) + E ^ 2 + E * (f x - 2 * V x) -
              (W x ^ 2 + R x ^ 2) + V x ^ 2 - V x * f x) / vf x ^ 2) * ξ₁ x = 0) :
    let ψ₁ : ℝ → ℂ := fun t ↦ (W t - I * R t) * ξ₁ t / s t
    let ψ₂ : ℝ → ℂ := psi2FromXi1 s V (decoupledF s R W) E ξ₁ (deriv ξ₁)
    (-I * s x * deriv (fun u ↦ s u * ψ₁ u) x + (W x - I * R x) * ψ₂ x =
        (E - V x) * ψ₁ x) ∧
    (I * s x * deriv (fun u ↦ s u * ψ₂ u) x + (W x + I * R x) * ψ₁ x =
        (E - V x) * ψ₂ x) := by
  intro ψ₁ ψ₂
  let vf : ℝ → ℂ := fun t ↦ s t ^ 2
  let f : ℝ → ℂ := decoupledF s R W
  have hs_ne_ev : ∀ᶠ t in 𝓝 x, s t ≠ 0 := hs.continuousAt.eventually_ne hs_ne
  have hsψ₁_ev : (fun u ↦ s u * ψ₁ u) =ᶠ[𝓝 x] (fun u ↦ (W u - I * R u) * ξ₁ u) := by
    filter_upwards [hs_ne_ev] with u hu
    dsimp only [ψ₁]
    field_simp [hu]
  have hsψ₁_deriv : deriv (fun u ↦ s u * ψ₁ u) x =
      (deriv W x - I * deriv R x) * ξ₁ x + (W x - I * R x) * deriv ξ₁ x := by
    have hd := ((hW.hasDerivAt.sub (hR.hasDerivAt.const_mul I)).fun_mul
      hξ₁.hasDerivAt).congr_of_eventuallyEq hsψ₁_ev
    simpa using hd.deriv
  have hc1 : -I * s x * deriv (fun u ↦ s u * ψ₁ u) x + (W x - I * R x) * ψ₂ x =
      (E - V x) * ψ₁ x := by
    rw [hsψ₁_deriv]
    dsimp only [ψ₁, ψ₂]
    rw [psi2FromXi1_def, decoupledF_def]
    field_simp [hs_ne, hWR_ne]
    ring_nf
  have hvf_deriv : HasDerivAt vf (2 * s x * deriv s x) x := by
    convert (hs.hasDerivAt.pow 2) using 1
    ring
  have hsψ₂_ev : (fun u ↦ s u * ψ₂ u) =ᶠ[𝓝 x]
      (fun u ↦ I * vf u * deriv ξ₁ u + (E - V u + f u) * ξ₁ u) := by
    filter_upwards [hs_ne_ev] with u hu
    dsimp only [ψ₂, vf, f]
    rw [psi2FromXi1_def]
    field_simp [hu]
  have hsψ₂_deriv : deriv (fun u ↦ s u * ψ₂ u) x =
      I * (2 * s x * deriv s x) * deriv ξ₁ x + I * vf x * iteratedDeriv 2 ξ₁ x +
        ((-deriv V x + deriv f x) * ξ₁ x + (E - V x + f x) * deriv ξ₁ x) := by
    have h1 : HasDerivAt (fun t ↦ I * vf t * deriv ξ₁ t)
        (I * (2 * s x * deriv s x) * deriv ξ₁ x + I * vf x * iteratedDeriv 2 ξ₁ x) x := by
      have hd := (hvf_deriv.const_mul I).fun_mul hξ₁'.hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd
    have h2 : HasDerivAt (fun t ↦ (E - V t + f t) * ξ₁ t)
        ((-deriv V x + deriv f x) * ξ₁ x + (E - V x + f x) * deriv ξ₁ x) x := by
      have hd := ((hasDerivAt_const x E).fun_sub hV.hasDerivAt |>.fun_add
        hf_diff.hasDerivAt).fun_mul hξ₁.hasDerivAt
      simpa using hd
    exact ((h1.fun_add h2).congr_of_eventuallyEq hsψ₂_ev).deriv
  have hvf_ne : vf x ≠ 0 := pow_ne_zero 2 hs_ne
  have h_cleared :
      (s x ^ 2) ^ 2 * iteratedDeriv 2 ξ₁ x +
        s x ^ 2 * (deriv (fun t ↦ s t ^ 2) x - I * decoupledF s R W x) * deriv ξ₁ x +
        (I * s x ^ 2 * (deriv V x - deriv (decoupledF s R W) x) + E ^ 2 +
          E * (decoupledF s R W x - 2 * V x) - (W x ^ 2 + R x ^ 2) + V x ^ 2 -
          V x * decoupledF s R W x) * ξ₁ x = 0 := by
    dsimp only [vf, f] at hode
    field_simp [hvf_ne] at hode
    linear_combination hode
  have hc2 : I * s x * deriv (fun u ↦ s u * ψ₂ u) x + (W x + I * R x) * ψ₁ x =
      (E - V x) * ψ₂ x := by
    rw [hsψ₂_deriv]
    have hvf_eq : deriv (fun t ↦ s t ^ 2) x = 2 * s x * deriv s x := hvf_deriv.deriv
    have halg : (W x + I * R x) * (W x - I * R x) = W x ^ 2 + R x ^ 2 := by
      ring_nf; simp [I_sq]
    dsimp only [ψ₁, ψ₂, vf, f]
    rw [psi2FromXi1_def]
    field_simp [hs_ne]
    ring_nf at h_cleared hvf_eq halg ⊢
    simp only [I_sq] at h_cleared hvf_eq halg ⊢
    linear_combination -h_cleared - ξ₁ x * halg + s x ^ 2 * deriv ξ₁ x * hvf_eq
  exact ⟨hc1, hc2⟩

private lemma hasDerivAt_comp_negI_real {g : ℂ → ℂ} {x : ℝ}
    (hg : DifferentiableAt ℂ g (-I * (x : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ g (-I * (t : ℂ))) (-I * deriv g (-I * (x : ℂ))) x := by
  have hmap : HasDerivAt (fun t : ℝ ↦ -I * (t : ℂ)) (-I) x := by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x :=
      Complex.ofRealCLM.hasDerivAt
    simpa using hid.const_mul (-I)
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hg.hasDerivAt.scomp x hmap

/-- Relation between real-$x$ and complex-$z = -i x$ auxiliary functions (Eq. (3.7) vs Eq. (3.9)):
for complex-differentiable potentials $W_z, R_z$ at $z = -i x$,
$\mathtt{decoupledF}\, (t \mapsto s_z(-it))\, (t \mapsto R_z(-it))\, (t \mapsto W_z(-it))\, x =
\mathtt{decoupledFComplex}\, (z \mapsto s_z(z)^2)\, R_z\, W_z\, (-i x)$. -/
theorem decoupledF_eq_complex {sz Rz Wz : ℂ → ℂ} (x : ℝ)
    (hRz : DifferentiableAt ℂ Rz (-I * (x : ℂ)))
    (hWz : DifferentiableAt ℂ Wz (-I * (x : ℂ))) :
    decoupledF (fun t : ℝ ↦ sz (-I * (t : ℂ))) (fun t : ℝ ↦ Rz (-I * (t : ℂ)))
        (fun t : ℝ ↦ Wz (-I * (t : ℂ))) x =
      decoupledFComplex (fun z ↦ sz z ^ 2) Rz Wz (-I * (x : ℂ)) := by
  have hR_deriv : deriv (fun t : ℝ ↦ Rz (-I * (t : ℂ))) x = -I * deriv Rz (-I * (x : ℂ)) :=
    (hasDerivAt_comp_negI_real hRz).deriv
  have hW_deriv : deriv (fun t : ℝ ↦ Wz (-I * (t : ℂ))) x = -I * deriv Wz (-I * (x : ℂ)) :=
    (hasDerivAt_comp_negI_real hWz).deriv
  rw [decoupledF_def, decoupledFComplex_def, hR_deriv, hW_deriv]
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  ring_nf
  simp only [I_sq, hI3]
  ring

/-- Equivalence between Eq. (3.6) in $x$ and Eq. (3.8) in $z = -i x$ (`main.tex:163, 173`) for
complex-differentiable coefficient and wave functions evaluated along $z = -i x$. -/
theorem decoupledODE_x_iff_z {vfz Rz Wz Vz fz ξz : ℂ → ℂ} {E : ℂ} (x : ℝ)
    (hvfz : DifferentiableAt ℂ vfz (-I * (x : ℂ)))
    (hVz : DifferentiableAt ℂ Vz (-I * (x : ℂ)))
    (hfz : DifferentiableAt ℂ fz (-I * (x : ℂ)))
    (hξz_ev : ∀ᶠ z in 𝓝 (-I * (x : ℂ)), DifferentiableAt ℂ ξz z)
    (hξz'' : DifferentiableAt ℂ (deriv ξz) (-I * (x : ℂ))) :
    let vf : ℝ → ℂ := fun t ↦ vfz (-I * (t : ℂ))
    let V : ℝ → ℂ := fun t ↦ Vz (-I * (t : ℂ))
    let f : ℝ → ℂ := fun t ↦ fz (-I * (t : ℂ))
    let ξ : ℝ → ℂ := fun t ↦ ξz (-I * (t : ℂ))
    (iteratedDeriv 2 ξ x +
        ((deriv vf x - I * f x) / vf x) * deriv ξ x +
        ((I * vf x * (deriv V x - deriv f x) + E ^ 2 + E * (f x - 2 * V x) -
            (Wz (-I * (x : ℂ)) ^ 2 + Rz (-I * (x : ℂ)) ^ 2) + V x ^ 2 - V x * f x) /
          vf x ^ 2) * ξ x = 0) ↔
      (let z : ℂ := -I * (x : ℂ)
      iteratedDeriv 2 ξz z +
        ((deriv vfz z + fz z) / vfz z) * deriv ξz z +
        ((Wz z ^ 2 + Rz z ^ 2 - Vz z ^ 2 + Vz z * fz z -
            vfz z * (deriv Vz z - deriv fz z) - E ^ 2 - E * (fz z - 2 * Vz z)) /
          vfz z ^ 2) * ξz z = 0) := by
  intro vf V f ξ
  let z : ℂ := -I * (x : ℂ)
  have hvf_d : deriv vf x = -I * deriv vfz z := (hasDerivAt_comp_negI_real hvfz).deriv
  have hV_d : deriv V x = -I * deriv Vz z := (hasDerivAt_comp_negI_real hVz).deriv
  have hf_d : deriv f x = -I * deriv fz z := (hasDerivAt_comp_negI_real hfz).deriv
  have hξ_d : deriv ξ x = -I * deriv ξz z :=
    (hasDerivAt_comp_negI_real hξz_ev.self_of_nhds).deriv
  have hmap_cont : Continuous (fun t : ℝ ↦ -I * (t : ℂ)) := by fun_prop
  have hξ_d_ev : deriv ξ =ᶠ[𝓝 x] (fun t : ℝ ↦ -I * deriv ξz (-I * (t : ℂ))) := by
    have hev : ∀ᶠ t : ℝ in 𝓝 x, DifferentiableAt ℂ ξz (-I * (t : ℂ)) :=
      (hmap_cont.continuousAt (x := x)).eventually hξz_ev
    filter_upwards [hev] with t ht
    exact (hasDerivAt_comp_negI_real ht).deriv
  have hξ_dd : iteratedDeriv 2 ξ x = -iteratedDeriv 2 ξz z := by
    have hd : HasDerivAt (fun t : ℝ ↦ -I * deriv ξz (-I * (t : ℂ)))
        (-I * (-I * deriv (deriv ξz) z)) x :=
      (hasDerivAt_comp_negI_real hξz'').const_mul (-I)
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    rw [(hd.congr_of_eventuallyEq hξ_d_ev).deriv]
    ring_nf
    simp [I_sq]
  have hid :
      (iteratedDeriv 2 ξ x +
          ((deriv vf x - I * f x) / vf x) * deriv ξ x +
          ((I * vf x * (deriv V x - deriv f x) + E ^ 2 + E * (f x - 2 * V x) -
              (Wz z ^ 2 + Rz z ^ 2) + V x ^ 2 - V x * f x) / vf x ^ 2) * ξ x) =
        -(iteratedDeriv 2 ξz z +
          ((deriv vfz z + fz z) / vfz z) * deriv ξz z +
          ((Wz z ^ 2 + Rz z ^ 2 - Vz z ^ 2 + Vz z * fz z -
              vfz z * (deriv Vz z - deriv fz z) - E ^ 2 - E * (fz z - 2 * Vz z)) /
            vfz z ^ 2) * ξz z) := by
    rw [hξ_dd, hξ_d, hvf_d, hV_d, hf_d]
    dsimp only [vf, V, f, ξ, z]
    by_cases hv : vfz (-(I * (x : ℂ))) = 0
    · simp [hv]
    · have hv' : vfz (-I * (x : ℂ)) ≠ 0 := by simpa [neg_mul] using hv
      field_simp [hv']
      ring_nf
      simp only [I_sq]
      ring
  rw [hid, neg_eq_zero]

/-! ### Appendix A Erratum: Eq. (A.6) Printed `\tau` vs `\tilde{\tau}` -/

section AppendixAErratum

variable {R : Type*} [CommRing R]

/-- Literal printed expression in Eq. (A.6) (`main.tex:440`), which writes $\tau(z)$ instead of
$\tilde{\tau}(z)$ inside $\bar{\sigma}(z)$. -/
@[expose] noncomputable def appendixASigmaBarLiteral (sigma tauTilde sigmaTilde pi : R[X]) : R[X] :=
  sigmaTilde + pi ^ 2 + pi * (Polynomial.nikiforovUvarovTau tauTilde pi - sigma.derivative) +
    pi.derivative * sigma

theorem appendixASigmaBarLiteral_def (sigma tauTilde sigmaTilde pi : R[X]) :
    appendixASigmaBarLiteral sigma tauTilde sigmaTilde pi =
      sigmaTilde + pi ^ 2 + pi * (Polynomial.nikiforovUvarovTau tauTilde pi - sigma.derivative) +
        pi.derivative * sigma :=
  rfl

/-- Exact discrepancy of printed Eq. (A.6) (`main.tex:440`) relative to the true Nikiforov--Uvarov
coefficient `Polynomial.nikiforovUvarovSigmaBar`: the literal formula overshoots by $2\pi^2$. -/
theorem appendixA_sigmaBar_literal_sub (sigma tauTilde sigmaTilde pi : R[X]) :
    appendixASigmaBarLiteral sigma tauTilde sigmaTilde pi =
      Polynomial.nikiforovUvarovSigmaBar sigma tauTilde sigmaTilde pi + 2 * pi ^ 2 := by
  rw [appendixASigmaBarLiteral_def, Polynomial.nikiforovUvarovTau_def,
    Polynomial.nikiforovUvarovSigmaBar_def]
  ring

end AppendixAErratum

/-- Over any integral domain of characteristic zero (in particular `ℂ`), printed Eq. (A.6)
(`main.tex:440`) disagrees with the true coefficient `Polynomial.nikiforovUvarovSigmaBar`
whenever $\pi \neq 0$. -/
theorem appendixA_sigmaBar_literal_ne {K : Type*} [Field K] [CharZero K]
    (sigma tauTilde sigmaTilde pi : K[X]) (hpi : pi ≠ 0) :
    appendixASigmaBarLiteral sigma tauTilde sigmaTilde pi ≠
      Polynomial.nikiforovUvarovSigmaBar sigma tauTilde sigmaTilde pi := by
  intro heq
  rw [appendixA_sigmaBar_literal_sub] at heq
  have hzero : (2 : K[X]) * pi ^ 2 = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hzero with h2 | hpi2
  · have h2c : (2 : K) = 0 := by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) h2
    exact two_ne_zero h2c
  · exact hpi (eq_zero_of_pow_eq_zero hpi2)

end Papers.arxiv_2203_00939

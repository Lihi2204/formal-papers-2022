module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2201_08942.ShellVibration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rayleigh–Ritz Modal Discretization, Legendre Modes, and Soedel Shell Frequencies

Formalization of the Rayleigh–Ritz modal approximation in Subsection 3.2 and the breathing-mode
eigenvalue identity in Section 5 (Table I) of Mohamed A. Shabara and Ossama Abdelkhalik,
*On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`,
`bare_jrnl_new_sample4.tex`).

## Main declarations

- **Modal displacements & Legendre shape functions**: `modalMeridionalDisp`, `modalRadialDisp`,
  `modalShapeMatrix`, `modalShapeMatrix_mulVec`, `legendrePoly`, `legendreCos`,
  `hasDerivAt_legendreCos`, `legendreMeridionalMode`, `legendreMeridionalMode_poles_eq_zero`,
  `legendreRadialMode`.
- **Soedel dimensionless & natural frequencies**: `soedelModeParam`, `printedSoedelB`,
  `printedSoedelA`, `printedSoedelDiscriminant`, `printed_soedelDiscriminant_neg_at_mode_three`,
  `soedelCoeffB`, `soedelCoeffA`, `soedelDiscriminant`, `soedelDiscriminant_pos`, `soedelOmegaSq`,
  `soedelBendingOmegaSq`, `soedelNaturalFreqSq`, `soedelOmegaSq_zero_eq_two_div_one_sub`,
  `soedelNaturalFreqSq_zero_eq`.
- **Modal mass, stiffness, Rayleigh damping & Euler–Lagrange**: `modalMassMatrix`,
  `modalZetaPhi`, `modalZetaTheta`, `meridionalStrain_modal`, `circumferentialStrain_modal`,
  `modalStiffnessMatrix`, `transpose_modalMassMatrix`, `transpose_modalStiffnessMatrix`,
  `modalMassMatrix_quadForm_eq_shellDeformKineticEnergy`,
  `modalStiffnessMatrix_quadForm_eq_shellStrainEnergy`, `printedLine597StiffnessMatrix`,
  `printedLine597StiffnessMatrix_ne_modalStiffnessMatrix`, `rayleighDampingMatrix`,
  `modalMassMatrix_breathing_posDef`, `modalMassMatrix_twoMode_posDef`,
  `rayleighRitz_breathing_freqSq_eq_soedel`, `printedSoedelNaturalFreqSq`,
  `printedSoedelNaturalFreqSq_ne_rayleighRitz_breathing`, `modalLagrangian`,
  `hasFDerivAt_modalLagrangian_disp`, `hasFDerivAt_modalLagrangian_rate`,
  `IsModalUndampedEOM`, `IsModalRayleighDampedEOM`, `modal_eulerLagrange_iff_undampedEOM`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (48)–(50): `modalMeridionalDisp`, `modalRadialDisp`, `modalShapeMatrix`,
  `modalShapeMatrix_mulVec`.
- Eqs. (51)–(56): `legendreCos`, `legendreMeridionalMode`,
  `legendreMeridionalMode_poles_eq_zero`, `legendreRadialMode`, `soedelModeParam`,
  `printed_soedelDiscriminant_neg_at_mode_three`, `soedelDiscriminant_pos`, `soedelOmegaSq`,
  `soedelBendingOmegaSq`, `soedelNaturalFreqSq`, `soedelOmegaSq_zero_eq_two_div_one_sub`,
  `soedelNaturalFreqSq_zero_eq`, `printedSoedelNaturalFreqSq_ne_rayleighRitz_breathing`.
- Eqs. (57)–(65) and Section 5 (Table I): `modalMassMatrix`, `modalZetaPhi`, `modalZetaTheta`,
  `meridionalStrain_modal`, `circumferentialStrain_modal`, `modalStiffnessMatrix`,
  `modalMassMatrix_quadForm_eq_shellDeformKineticEnergy`,
  `modalStiffnessMatrix_quadForm_eq_shellStrainEnergy`,
  `printedLine597StiffnessMatrix_ne_modalStiffnessMatrix`, `modalMassMatrix_breathing_posDef`,
  `modalMassMatrix_twoMode_posDef`, `rayleighRitz_breathing_freqSq_eq_soedel`.
- Eqs. (66)–(70) and the unnumbered Rayleigh damping display following Eq. (70):
  `modalLagrangian`, `rayleighDampingMatrix`, `IsModalUndampedEOM`, `IsModalRayleighDampedEOM`,
  `modal_eulerLagrange_iff_undampedEOM`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix MeasureTheory Polynomial
open scoped Matrix

section RayleighRitzAndSoedel

private lemma dotProductCLM_inj_fin {N : ℕ} :
    Function.Injective (dotProductCLM (n := Fin N)) := fun _ _ huv ↦ by
  ext i; simpa using congrArg (fun L : (Fin N → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) huv

private lemma hasFDerivAt_half_quadForm_fin {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : Mᵀ = M) (x : Fin N → ℝ) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * dotProduct y (M *ᵥ y)) (dotProductCLM (M *ᵥ x)) x := by
  let P (i : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  rw [show (fun y : Fin N → ℝ ↦ (1 / 2 : ℝ) * dotProduct y (M *ᵥ y)) =
      fun y ↦ ∑ i, ∑ j, ((1 / 2 : ℝ) * M i j) * (P i y * P j y) from funext fun y ↦ by
    simp only [P, ContinuousLinearMap.proj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasFDerivAt.fun_sum fun j _ ↦
    (((P i).hasFDerivAt (x := x)).mul ((P j).hasFDerivAt (x := x))).const_mul
      ((1 / 2 : ℝ) * M i j)).congr_fderiv ?_
  ext w; simp only [P, FunLike.coe_sum, FunLike.coe_smul, add_apply,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotProductCLM_apply, dotProduct, Matrix.mulVec]
  have hswap : (∑ i, ∑ j, (1 / 2 : ℝ) * M i j * (x i * w j)) =
      ∑ i, ∑ j, (1 / 2 : ℝ) * M i j * (x j * w i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M j i = M i j by simpa using congrFun₂ hM i j]
  simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_sin_zero_pi_rr : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ = 2 := by
  simp only [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

/-- Rayleigh–Ritz modal expansion $u(\phi) = \sum_k \Psi_k^\phi(\phi)\,\eta_k$. -/
def modalMeridionalDisp {N : ℕ} (Ψ_phi : Fin N → ℝ → ℝ) (η : Fin N → ℝ) (φ : ℝ) : ℝ :=
  ∑ k, Ψ_phi k φ * η k
theorem modalMeridionalDisp_def {N : ℕ} (Ψ_phi : Fin N → ℝ → ℝ) (η : Fin N → ℝ) (φ : ℝ) :
    modalMeridionalDisp Ψ_phi η φ = ∑ k, Ψ_phi k φ * η k  := by rfl
@[simp, grind =] theorem modalMeridionalDisp_apply {N : ℕ} (Ψ_phi : Fin N → ℝ → ℝ) (η : Fin N → ℝ)
    (φ : ℝ) : modalMeridionalDisp Ψ_phi η φ = ∑ k, Ψ_phi k φ * η k  := by rfl

/-- Rayleigh–Ritz modal expansion $v(\phi) = \sum_k \Psi_k^r(\phi)\,\eta_k$. -/
def modalRadialDisp {N : ℕ} (Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) (φ : ℝ) : ℝ :=
  ∑ k, Ψ_r k φ * η k
theorem modalRadialDisp_def {N : ℕ} (Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) (φ : ℝ) :
    modalRadialDisp Ψ_r η φ = ∑ k, Ψ_r k φ * η k  := by rfl
@[simp, grind =] theorem modalRadialDisp_apply {N : ℕ} (Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ)
    (φ : ℝ) : modalRadialDisp Ψ_r η φ = ∑ k, Ψ_r k φ * η k  := by rfl

/-- The $3 \times N$ modal shape matrix $\Phi_e(\phi)$ in the surface frame $\hat{e}$. -/
def modalShapeMatrix {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ) : Matrix (Fin 3) (Fin N) ℝ :=
  Matrix.of fun a k ↦ match a with | 0 => Ψ_phi k φ | 1 => 0 | 2 => Ψ_r k φ
theorem modalShapeMatrix_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ) :
    modalShapeMatrix Ψ_phi Ψ_r φ =
      Matrix.of fun a k ↦ match a with | 0 => Ψ_phi k φ | 1 => 0 | 2 => Ψ_r k φ  := by rfl
@[simp, grind =] theorem modalShapeMatrix_zero {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ)
    (k : Fin N) : modalShapeMatrix Ψ_phi Ψ_r φ 0 k = Ψ_phi k φ  := by rfl
/-- Vanishing circumferential row of `modalShapeMatrix`. -/
@[simp, grind =] theorem modalShapeMatrix_one {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ)
    (k : Fin N) : modalShapeMatrix Ψ_phi Ψ_r φ 1 k = 0  := by rfl
@[simp, grind =] theorem modalShapeMatrix_two {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ)
    (k : Fin N) : modalShapeMatrix Ψ_phi Ψ_r φ 2 k = Ψ_r k φ  := by rfl

/-- Action of `modalShapeMatrix` on modal coordinates $\eta$. -/
theorem modalShapeMatrix_mulVec {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) (φ : ℝ) :
    modalShapeMatrix Ψ_phi Ψ_r φ *ᵥ η =
      ![modalMeridionalDisp Ψ_phi η φ, 0, modalRadialDisp Ψ_r η φ] := by
  ext a; fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, modalMeridionalDisp_apply, modalRadialDisp_apply]

/-- Classical Legendre polynomial $P_n \in \mathbb{R}[X]$ defined by Bonnet's three-term
recurrence: $P_0(x) = 1$, $P_1(x) = x$, and
$(n + 2) P_{n+2}(x) = (2n + 3) x P_{n+1}(x) - (n + 1) P_n(x)$. -/
noncomputable def legendrePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
      Polynomial.C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * Polynomial.X * legendrePoly (n + 1) -
        Polynomial.C (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legendrePoly n

@[simp, grind =] theorem legendrePoly_zero : legendrePoly 0 = 1  := by rfl
@[simp, grind =] theorem legendrePoly_one : legendrePoly 1 = Polynomial.X  := by rfl

theorem legendrePoly_two :
    legendrePoly 2 = Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  change Polynomial.C ((2 * ((0 : ℕ) : ℝ) + 3) / (((0 : ℕ) : ℝ) + 2)) * Polynomial.X *
      Polynomial.X - Polynomial.C ((((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 2)) * 1 = _
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
  ring

/-- Classical Legendre polynomial evaluated at $\cos\phi$: $P_n(\cos\phi)$. -/
noncomputable def legendreCos (n : ℕ) (φ : ℝ) : ℝ :=
  Polynomial.aeval (Real.cos φ) (legendrePoly n)
theorem legendreCos_def (n : ℕ) (φ : ℝ) :
    legendreCos n φ = Polynomial.aeval (Real.cos φ) (legendrePoly n)  := by rfl
@[simp, grind =] theorem legendreCos_apply (n : ℕ) (φ : ℝ) :
    legendreCos n φ = Polynomial.aeval (Real.cos φ) (legendrePoly n)  := by rfl

/-- The $n = 0$ Legendre mode satisfies $P_0(\cos\phi) = 1$. -/
theorem legendreCos_zero (φ : ℝ) : legendreCos 0 φ = 1 := by
  rw [legendreCos_apply, legendrePoly_zero, map_one]

/-- The $n = 1$ Legendre mode satisfies $P_1(\cos\phi) = \cos\phi$. -/
theorem legendreCos_one (φ : ℝ) : legendreCos 1 φ = Real.cos φ := by
  rw [legendreCos_apply, legendrePoly_one, Polynomial.aeval_X]

/-- Chain-rule derivative $\frac{d}{d\phi} P_n(\cos\phi) = -\sin\phi\, P_n'(\cos\phi)$. -/
theorem hasDerivAt_legendreCos (n : ℕ) (φ : ℝ) : HasDerivAt (legendreCos n)
    (-Real.sin φ * Polynomial.aeval (Real.cos φ) (Polynomial.derivative (legendrePoly n)))
    φ := ((Polynomial.hasDerivAt_aeval (q := legendrePoly n) (Real.cos φ)).comp φ
      (Real.hasDerivAt_cos φ)).congr_deriv (mul_comm _ _)

/-- Polar derivative of the $n = 0$ Legendre mode vanishes identically. -/
@[simp] theorem deriv_legendreCos_zero (φ : ℝ) : deriv (legendreCos 0) φ = 0 := by
  rw [(hasDerivAt_legendreCos 0 φ).deriv, legendrePoly_zero, Polynomial.derivative_one,
    map_zero, mul_zero]

/-- Meridional Legendre trial function $\Psi_n^\phi(\phi) = A \frac{d}{d\phi} P_n(\cos\phi)$. -/
noncomputable def legendreMeridionalMode (A : ℝ) (n : ℕ) (φ : ℝ) : ℝ := A * deriv (legendreCos n) φ
theorem legendreMeridionalMode_def (A : ℝ) (n : ℕ) (φ : ℝ) :
    legendreMeridionalMode A n φ = A * deriv (legendreCos n) φ  := by rfl
@[simp, grind =] theorem legendreMeridionalMode_apply (A : ℝ) (n : ℕ) (φ : ℝ) :
    legendreMeridionalMode A n φ = A * deriv (legendreCos n) φ  := by rfl

/-- Axisymmetric pole Dirichlet boundary conditions $\Psi_n^\phi(0) = \Psi_n^\phi(\pi) = 0$. -/
theorem legendreMeridionalMode_poles_eq_zero (A : ℝ) (n : ℕ) :
    legendreMeridionalMode A n 0 = 0 ∧ legendreMeridionalMode A n Real.pi = 0 := by
  simp [legendreMeridionalMode_apply, (hasDerivAt_legendreCos n _).deriv]

/-- Radial Legendre trial function $\Psi_n^r(\phi)$. -/
noncomputable def legendreRadialMode (A ν Ω_sq : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  A * ((1 + (1 + ν)) * Ω_sq / (1 - Ω_sq)) * legendreCos n φ
theorem legendreRadialMode_def (A ν Ω_sq : ℝ) (n : ℕ) (φ : ℝ) :
    legendreRadialMode A ν Ω_sq n φ =
      A * ((1 + (1 + ν)) * Ω_sq / (1 - Ω_sq)) * legendreCos n φ  := by rfl
@[simp, grind =] theorem legendreRadialMode_apply (A ν Ω_sq : ℝ) (n : ℕ) (φ : ℝ) :
    legendreRadialMode A ν Ω_sq n φ =
      A * ((1 + (1 + ν)) * Ω_sq / (1 - Ω_sq)) * legendreCos n φ  := by rfl

/-- Soedel spherical-shell eigenvalue parameter $m_n = n(n + 1) - 2$ for $n \in \mathbb{N}$. -/
def soedelModeParam (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + 1) - 2
theorem soedelModeParam_def (n : ℕ) : soedelModeParam n = (n : ℝ) * ((n : ℝ) + 1) - 2  := by rfl
@[simp, grind =] theorem soedelModeParam_apply (n : ℕ) :
    soedelModeParam n = (n : ℝ) * ((n : ℝ) + 1) - 2  := by rfl

/-- Literal coefficient $B = 1 + \nu^2 + \frac{1}{12}((m + 1)^2 - \nu^2)$ omitting $(h/r)^2$. -/
noncomputable def printedSoedelB (ν : ℝ) (n : ℕ) : ℝ :=
  1 + ν ^ 2 + (1 / 12 : ℝ) * ((soedelModeParam n + 1) ^ 2 - ν ^ 2)
theorem printedSoedelB_def (ν : ℝ) (n : ℕ) :
    printedSoedelB ν n = 1 + ν ^ 2 + (1 / 12 : ℝ) * ((soedelModeParam n + 1) ^ 2 - ν ^ 2)  := by rfl

/-- Literal coefficient $A = 3(1 + \nu) + m + \frac{1}{2}(h/r)^2(m + 3)(m + 1 + \nu)$. -/
noncomputable def printedSoedelA (ν h r : ℝ) (n : ℕ) : ℝ :=
  3 * (1 + ν) + soedelModeParam n +
    (1 / 2 : ℝ) * (h / r) ^ 2 * (soedelModeParam n + 3) * (soedelModeParam n + 1 + ν)
theorem printedSoedelA_def (ν h r : ℝ) (n : ℕ) :
    printedSoedelA ν h r n = 3 * (1 + ν) + soedelModeParam n +
      (1 / 2 : ℝ) * (h / r) ^ 2 * (soedelModeParam n + 3) * (soedelModeParam n + 1 + ν)  := by rfl

/-- Discriminant $A^2 - 4 m B$ formed from `printedSoedelA` and `printedSoedelB`. -/
noncomputable def printedSoedelDiscriminant (ν h r : ℝ) (n : ℕ) : ℝ :=
  printedSoedelA ν h r n ^ 2 - 4 * soedelModeParam n * printedSoedelB ν n
theorem printedSoedelDiscriminant_def (ν h r : ℝ) (n : ℕ) :
    printedSoedelDiscriminant ν h r n =
      printedSoedelA ν h r n ^ 2 - 4 * soedelModeParam n * printedSoedelB ν n  := by rfl

/-- **Counterexample to literal Soedel coefficients**: negative discriminant at $n = 3$. -/
theorem printed_soedelDiscriminant_neg_at_mode_three :
    printedSoedelDiscriminant (3 / 10) (1 / 100) 2 3 < 0 := by
  norm_num [printedSoedelDiscriminant, printedSoedelA, printedSoedelB, soedelModeParam]

/-- Repaired Soedel coefficient $B_n = (1 - \nu^2) + \frac{1}{12}(h/r)^2((m_n + 1)^2 - \nu^2)$. -/
noncomputable def soedelCoeffB (ν h r : ℝ) (n : ℕ) : ℝ :=
  (1 - ν ^ 2) + (1 / 12 : ℝ) * (h / r) ^ 2 * ((soedelModeParam n + 1) ^ 2 - ν ^ 2)
theorem soedelCoeffB_def (ν h r : ℝ) (n : ℕ) :
    soedelCoeffB ν h r n =
      (1 - ν ^ 2) + (1 / 12 : ℝ) * (h / r) ^ 2 * ((soedelModeParam n + 1) ^ 2 - ν ^ 2)  := by rfl

/-- Repaired Soedel coefficient $A_n = 3(1+\nu) + m_n + \frac{1}{12}(h/r)^2(m_n+3)(m_n+1+\nu)$. -/
noncomputable def soedelCoeffA (ν h r : ℝ) (n : ℕ) : ℝ :=
  3 * (1 + ν) + soedelModeParam n +
    (1 / 12 : ℝ) * (h / r) ^ 2 * (soedelModeParam n + 3) * (soedelModeParam n + 1 + ν)
theorem soedelCoeffA_def (ν h r : ℝ) (n : ℕ) :
    soedelCoeffA ν h r n = 3 * (1 + ν) + soedelModeParam n +
      (1 / 12 : ℝ) * (h / r) ^ 2 * (soedelModeParam n + 3) * (soedelModeParam n + 1 + ν)  := by rfl

/-- Repaired Soedel quadratic discriminant $\Delta_n = A_n^2 - 4 m_n B_n$. -/
noncomputable def soedelDiscriminant (ν h r : ℝ) (n : ℕ) : ℝ :=
  soedelCoeffA ν h r n ^ 2 - 4 * soedelModeParam n * soedelCoeffB ν h r n
theorem soedelDiscriminant_def (ν h r : ℝ) (n : ℕ) :
    soedelDiscriminant ν h r n =
      soedelCoeffA ν h r n ^ 2 - 4 * soedelModeParam n * soedelCoeffB ν h r n  := by rfl

private lemma soedelDiscriminant_zero_eq_sq (ν h r : ℝ) :
    soedelDiscriminant ν h r 0 = ((3 + ν) + (1 / 12 : ℝ) * (h / r) ^ 2 * (1 - ν)) ^ 2 := by
  simp only [soedelDiscriminant, soedelCoeffA, soedelCoeffB, soedelModeParam, Nat.cast_zero]; ring

/-- **Strict positivity of `soedelDiscriminant`** for all $n \in \mathbb{N}$ and $|\nu| < 1$. -/
theorem soedelDiscriminant_pos {ν : ℝ} (hν : |ν| < 1) (h r : ℝ) (n : ℕ) :
    0 < soedelDiscriminant ν h r n := by
  obtain ⟨hν_gt, hν_lt⟩ := abs_lt.mp hν; rcases n with _ | _ | k
  · rw [soedelDiscriminant_zero_eq_sq]
    exact sq_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)))
  · rw [show soedelDiscriminant ν h r 1 = (3 * (1 + ν) * (1 + (1 / 12 : ℝ) * (h / r) ^ 2)) ^ 2 by
      simp only [soedelDiscriminant, soedelCoeffA, soedelCoeffB, soedelModeParam, Nat.cast_one]
      ring]; exact sq_pos_of_pos (mul_pos (by linarith) (by positivity))
  · let m := soedelModeParam (k + 2); let A₁ := (m + 3) * (m + 1 + ν)
    have hm : 4 ≤ m := by
      dsimp [m, soedelModeParam]; push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hsos : A₁ ^ 2 * soedelDiscriminant ν h r (k + 2) =
        ((1 / 12 : ℝ) * (h / r) ^ 2 * A₁ ^ 2 + (3 * (1 + ν) + m) * A₁ -
          2 * m * ((m + 1) ^ 2 - ν ^ 2)) ^ 2 + (m + 2) * (2 * m * (2 + ν) * (m + 1 + ν)) ^ 2 := by
      dsimp [A₁, m, soedelDiscriminant, soedelCoeffA, soedelCoeffB]; ring
    have hterm2 : 0 < (m + 2) * (2 * m * (2 + ν) * (m + 1 + ν)) ^ 2 := mul_pos (by linarith)
      (sq_pos_of_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))
    exact pos_of_mul_pos_right (by linarith [hsos, sq_nonneg ((1 / 12 : ℝ) * (h / r) ^ 2 * A₁ ^ 2 +
      (3 * (1 + ν) + m) * A₁ - 2 * m * ((m + 1) ^ 2 - ν ^ 2))]) (sq_nonneg A₁)

/-- Dimensionless membrane-branch Soedel frequency parameter $\Omega_n^2$. -/
noncomputable def soedelOmegaSq (ν h r : ℝ) (n : ℕ) : ℝ :=
  (soedelCoeffA ν h r n + Real.sqrt (soedelDiscriminant ν h r n)) / (2 * (1 - ν ^ 2))
theorem soedelOmegaSq_def (ν h r : ℝ) (n : ℕ) :
    soedelOmegaSq ν h r n =
      (soedelCoeffA ν h r n + Real.sqrt (soedelDiscriminant ν h r n)) / (2 * (1 - ν ^ 2))  := by rfl

/-- Dimensionless bending-branch Soedel frequency parameter $\Omega_{n,-}^2$. -/
noncomputable def soedelBendingOmegaSq (ν h r : ℝ) (n : ℕ) : ℝ :=
  (soedelCoeffA ν h r n - Real.sqrt (soedelDiscriminant ν h r n)) / (2 * (1 - ν ^ 2))
theorem soedelBendingOmegaSq_def (ν h r : ℝ) (n : ℕ) :
    soedelBendingOmegaSq ν h r n =
      (soedelCoeffA ν h r n - Real.sqrt (soedelDiscriminant ν h r n)) / (2 * (1 - ν ^ 2))  := by rfl

/-- Repaired squared natural frequency $\omega_n^2 = \frac{E}{r^2 \rho} \Omega_n^2$. -/
noncomputable def soedelNaturalFreqSq (E ρ r ν h : ℝ) (n : ℕ) : ℝ :=
  E / (r ^ 2 * ρ) * soedelOmegaSq ν h r n
theorem soedelNaturalFreqSq_def (E ρ r ν h : ℝ) (n : ℕ) :
    soedelNaturalFreqSq E ρ r ν h n = E / (r ^ 2 * ρ) * soedelOmegaSq ν h r n  := by rfl
@[simp, grind =] theorem soedelNaturalFreqSq_apply (E ρ r ν h : ℝ) (n : ℕ) :
    soedelNaturalFreqSq E ρ r ν h n = E / (r ^ 2 * ρ) * soedelOmegaSq ν h r n  := by rfl

/-- **Exact $(h/r)^2$-cancellation for the breathing mode**: $\Omega_0^2 = 2 / (1 - \nu)$. -/
theorem soedelOmegaSq_zero_eq_two_div_one_sub {ν : ℝ} (hν : |ν| < 1) (h r : ℝ) :
    soedelOmegaSq ν h r 0 = 2 / (1 - ν) := by
  obtain ⟨hν_gt, hν_lt⟩ := abs_lt.mp hν
  have hbase : 0 ≤ (3 + ν) + (1 / 12 : ℝ) * (h / r) ^ 2 * (1 - ν) :=
    add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
  rw [soedelOmegaSq, soedelDiscriminant_zero_eq_sq, Real.sqrt_sq hbase, soedelCoeffA,
    soedelModeParam, Nat.cast_zero, show 1 - ν ^ 2 = (1 - ν) * (1 + ν) by ring]
  field_simp [show 1 - ν ≠ 0 by linarith, show 1 + ν ≠ 0 by linarith]; ring

/-- Closed-form squared natural frequency of the $n = 0$ breathing mode. -/
theorem soedelNaturalFreqSq_zero_eq {ν : ℝ} (hν : |ν| < 1) (E ρ r h : ℝ) :
    soedelNaturalFreqSq E ρ r ν h 0 = 2 * E / (r ^ 2 * ρ * (1 - ν)) := by
  rw [soedelNaturalFreqSq, soedelOmegaSq_zero_eq_two_div_one_sub hν, div_mul_div_comm, mul_comm E 2]

/-- Rayleigh–Ritz $N \times N$ modal mass matrix $M_{ee}$. -/
noncomputable def modalMassMatrix {N : ℕ} (ρ h r : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k ↦ 2 * Real.pi * ρ * h *
      ∫ φ in (0 : ℝ)..Real.pi, (Ψ_phi j φ * Ψ_phi k φ + Ψ_r j φ * Ψ_r k φ) * r ^ 2 * Real.sin φ
theorem modalMassMatrix_def {N : ℕ} (ρ h r : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    modalMassMatrix ρ h r Ψ_phi Ψ_r = Matrix.of fun j k ↦ 2 * Real.pi * ρ * h *
      ∫ φ in (0 : ℝ)..Real.pi, (Ψ_phi j φ * Ψ_phi k φ + Ψ_r j φ * Ψ_r k φ) * r ^ 2 * Real.sin φ :=
  by rfl
@[simp, grind =] theorem modalMassMatrix_apply {N : ℕ} (ρ h r : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ)
    (j k : Fin N) : modalMassMatrix ρ h r Ψ_phi Ψ_r j k = 2 * Real.pi * ρ * h *
      ∫ φ in (0 : ℝ)..Real.pi, (Ψ_phi j φ * Ψ_phi k φ + Ψ_r j φ * Ψ_r k φ) * r ^ 2 * Real.sin φ :=
  by rfl

/-- Meridional dimensionless strain shape vector $\zeta_{\phi\phi,k}(\phi)$. -/
noncomputable def modalZetaPhi {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ) (k : Fin N) : ℝ :=
  deriv (Ψ_phi k) φ + Ψ_r k φ
theorem modalZetaPhi_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ) (k : Fin N) :
    modalZetaPhi Ψ_phi Ψ_r φ k = deriv (Ψ_phi k) φ + Ψ_r k φ  := by rfl
@[simp, grind =] theorem modalZetaPhi_apply {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ)
    (k : Fin N) : modalZetaPhi Ψ_phi Ψ_r φ k = deriv (Ψ_phi k) φ + Ψ_r k φ  := by rfl

/-- Circumferential dimensionless strain shape vector $\zeta_{\theta\theta,k}(\phi)$. -/
noncomputable def modalZetaTheta {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ) (k : Fin N) : ℝ :=
  Ψ_phi k φ * Real.cot φ + Ψ_r k φ
theorem modalZetaTheta_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ) (k : Fin N) :
    modalZetaTheta Ψ_phi Ψ_r φ k = Ψ_phi k φ * Real.cot φ + Ψ_r k φ  := by rfl
@[simp, grind =] theorem modalZetaTheta_apply {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ : ℝ)
    (k : Fin N) : modalZetaTheta Ψ_phi Ψ_r φ k = Ψ_phi k φ * Real.cot φ + Ψ_r k φ  := by rfl

/-- Modal expansion of meridional membrane strain $\varepsilon_{\phi\phi}(\phi) =
\frac{1}{r} \zeta_{\phi\phi}(\phi) \cdot \eta$. -/
theorem meridionalStrain_modal {N : ℕ} (r φ : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ)
    (hdiff : ∀ k, DifferentiableAt ℝ (Ψ_phi k) φ) :
    meridionalStrain r (modalMeridionalDisp Ψ_phi η) (modalRadialDisp Ψ_r η) φ =
      dotProduct (modalZetaPhi Ψ_phi Ψ_r φ) η / r := by
  have hd : deriv (modalMeridionalDisp Ψ_phi η) φ = ∑ k, deriv (Ψ_phi k) φ * η k :=
    (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hdiff k).hasDerivAt.mul_const (η k)).deriv
  rw [meridionalStrain_apply, hd, modalRadialDisp_apply, dotProduct, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [modalZetaPhi_apply]; ring

/-- Modal expansion of circumferential membrane strain $\varepsilon_{\theta\theta}(\phi) =
\frac{1}{r} \zeta_{\theta\theta}(\phi) \cdot \eta$. -/
theorem circumferentialStrain_modal {N : ℕ} (r φ : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) :
    circumferentialStrain r (modalMeridionalDisp Ψ_phi η) (modalRadialDisp Ψ_r η) φ =
      dotProduct (modalZetaTheta Ψ_phi Ψ_r φ) η / r := by
  rw [circumferentialStrain_apply, modalMeridionalDisp_apply, Finset.sum_mul,
    modalRadialDisp_apply, dotProduct, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [modalZetaTheta_apply]; ring

/-- Rayleigh–Ritz $N \times N$ modal stiffness matrix $K_{ee}$ with symmetric cross-strain terms. -/
noncomputable def modalStiffnessMatrix {N : ℕ} (E h ν : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k ↦ (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..Real.pi, (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
        modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
        ν * (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
          modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k)) * Real.sin φ
theorem modalStiffnessMatrix_def {N : ℕ} (E h ν : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    modalStiffnessMatrix E h ν Ψ_phi Ψ_r =
      Matrix.of fun j k ↦ (2 * Real.pi * E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi, (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
          modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
          ν * (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
            modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k)) * Real.sin φ  := by rfl
@[simp, grind =] theorem modalStiffnessMatrix_apply {N : ℕ} (E h ν : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ)
    (j k : Fin N) : modalStiffnessMatrix E h ν Ψ_phi Ψ_r j k = (2 * Real.pi * E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..Real.pi, (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
        modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
        ν * (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
          modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k)) * Real.sin φ  := by rfl

/-- Symmetry of `modalMassMatrix`: $M_{ee}^T = M_{ee}$. -/
theorem transpose_modalMassMatrix {N : ℕ} (ρ h r : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    (modalMassMatrix ρ h r Ψ_phi Ψ_r)ᵀ = modalMassMatrix ρ h r Ψ_phi Ψ_r := by
  ext j k; simp only [Matrix.transpose_apply, modalMassMatrix_apply]; congr 2; ext φ; ring

/-- Symmetry of `modalStiffnessMatrix`: $K_{ee}^T = K_{ee}$. -/
theorem transpose_modalStiffnessMatrix {N : ℕ} (E h ν : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    (modalStiffnessMatrix E h ν Ψ_phi Ψ_r)ᵀ = modalStiffnessMatrix E h ν Ψ_phi Ψ_r := by
  ext j k; simp only [Matrix.transpose_apply, modalStiffnessMatrix_apply]; congr 2; ext φ; ring

private lemma half_quadForm_matrix_integral {N : ℕ} (c : ℝ) (F : Fin N → Fin N → ℝ → ℝ)
    (q : Fin N → ℝ) (hint : ∀ j k, IntervalIntegrable (F j k) volume 0 Real.pi) :
    (1 / 2 : ℝ) * dotProduct q ((Matrix.of fun j k ↦ c * ∫ φ in (0 : ℝ)..Real.pi, F j k φ) *ᵥ q) =
      (1 / 2 : ℝ) * c * ∫ φ in (0 : ℝ)..Real.pi, ∑ j, ∑ k, q j * q k * F j k φ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  simp_rw [show ∀ j k : Fin N,
      (1 / 2 : ℝ) * (q j * (c * (∫ φ in (0 : ℝ)..Real.pi, F j k φ) * q k)) =
        (1 / 2 : ℝ) * c * ∫ φ in (0 : ℝ)..Real.pi, (q j * q k) * F j k φ from fun j k ↦ by
    rw [intervalIntegral.integral_const_mul]; ring, ← Finset.mul_sum]
  congr 1; simp_rw [show ∀ j : Fin N, (∑ k, ∫ φ in (0 : ℝ)..Real.pi, (q j * q k) * F j k φ) =
      ∫ φ in (0 : ℝ)..Real.pi, ∑ k, (q j * q k) * F j k φ from fun j ↦
    (intervalIntegral.integral_finsetSum fun k _ ↦ (hint j k).const_mul _).symm]
  refine (intervalIntegral.integral_finsetSum fun j _ ↦ ?_).symm
  rw [show (fun φ ↦ ∑ k, q j * q k * F j k φ) = ∑ k, fun φ ↦ q j * q k * F j k φ by ext φ; simp]
  exact IntervalIntegrable.sum Finset.univ fun k _ ↦ (hint j k).const_mul (q j * q k)

/-- **Rayleigh–Ritz kinetic energy identity** on the modal velocity fields. -/
theorem modalMassMatrix_quadForm_eq_shellDeformKineticEnergy {N : ℕ} (ρ h r : ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η_dot : Fin N → ℝ)
    (hint : ∀ j k, IntervalIntegrable
      (fun φ ↦ (Ψ_phi j φ * Ψ_phi k φ + Ψ_r j φ * Ψ_r k φ) * r ^ 2 * Real.sin φ)
      volume 0 Real.pi) :
    (1 / 2 : ℝ) * dotProduct η_dot (modalMassMatrix ρ h r Ψ_phi Ψ_r *ᵥ η_dot) =
      shellDeformKineticEnergy ρ h r (modalMeridionalDisp Ψ_phi η_dot)
        (modalRadialDisp Ψ_r η_dot) := by
  rw [modalMassMatrix, half_quadForm_matrix_integral _ _ _ hint, shellDeformKineticEnergy_apply]
  congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [modalMeridionalDisp_apply, modalRadialDisp_apply, sq, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Rayleigh–Ritz strain energy identity** on differentiable modal displacement fields. -/
theorem modalStiffnessMatrix_quadForm_eq_shellStrainEnergy {N : ℕ} (E h ν : ℝ) {r : ℝ}
    (hr : r ≠ 0) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ)
    (hdiff : ∀ k φ, DifferentiableAt ℝ (Ψ_phi k) φ)
    (hint : ∀ j k, IntervalIntegrable
      (fun φ ↦ (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
        modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
        ν * (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
          modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k)) * Real.sin φ)
      volume 0 Real.pi) :
    (1 / 2 : ℝ) * dotProduct η (modalStiffnessMatrix E h ν Ψ_phi Ψ_r *ᵥ η) =
      shellStrainEnergy E h ν r (modalMeridionalDisp Ψ_phi η) (modalRadialDisp Ψ_r η) := by
  rw [modalStiffnessMatrix, half_quadForm_matrix_integral _ _ _ hint,
    shellStrainEnergy_eq_cancelled_radius hr]
  congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  let a := modalZetaPhi Ψ_phi Ψ_r φ; let b := modalZetaTheta Ψ_phi Ψ_r φ
  have hd_u : deriv (modalMeridionalDisp Ψ_phi η) φ = ∑ k, deriv (Ψ_phi k) φ * η k :=
    (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hdiff k φ).hasDerivAt.mul_const (η k)).deriv
  change (∑ j, ∑ k, η j * η k * ((a j * a k + b j * b k + ν * (a j * b k + b j * a k)) *
      Real.sin φ)) = _
  rw [show deriv (modalMeridionalDisp Ψ_phi η) φ + modalRadialDisp Ψ_r η φ = ∑ k, a k * η k by
    rw [hd_u, modalRadialDisp_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [a, modalZetaPhi]; ring,
    show modalMeridionalDisp Ψ_phi η φ * Real.cot φ + modalRadialDisp Ψ_r η φ = ∑ k, b k * η k by
    rw [modalMeridionalDisp_apply, Finset.sum_mul, modalRadialDisp_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [b, modalZetaTheta]; ring,
    show ((∑ k, a k * η k) ^ 2 + (∑ k, b k * η k) ^ 2 +
        2 * ν * (∑ k, a k * η k) * (∑ k, b k * η k)) * Real.sin φ =
      ((∑ j, a j * η j) * (∑ k, a k * η k) + (∑ j, b j * η j) * (∑ k, b k * η k) +
        ν * ((∑ j, a j * η j) * (∑ k, b k * η k) + (∑ j, b j * η j) * (∑ k, a k * η k))) *
        Real.sin φ by ring]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Literal modal stiffness matrix replacing Poisson cross-strain products by diagonal squares. -/
noncomputable def printedLine597StiffnessMatrix {N : ℕ} (E h ν : ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ (2 * Real.pi * E * h / (1 - ν ^ 2)) *
    ∫ φ in (0 : ℝ)..Real.pi, (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
      modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
      ν * (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
        modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k)) * Real.sin φ

theorem printedLine597StiffnessMatrix_def {N : ℕ} (E h ν : ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) :
    printedLine597StiffnessMatrix E h ν Ψ_phi Ψ_r =
      Matrix.of fun j k ↦ (2 * Real.pi * E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi, (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
          modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k +
          ν * (modalZetaPhi Ψ_phi Ψ_r φ j * modalZetaPhi Ψ_phi Ψ_r φ k +
            modalZetaTheta Ψ_phi Ψ_r φ j * modalZetaTheta Ψ_phi Ψ_r φ k)) * Real.sin φ  := by rfl

/-- **Counterexample to `printedLine597StiffnessMatrix`** on the $n = 2$ Legendre mode. -/
theorem printedLine597StiffnessMatrix_ne_modalStiffnessMatrix :
    let Ψ_phi : Fin 1 → ℝ → ℝ := fun _ ↦ legendreMeridionalMode 1 2
    let Ψ_r : Fin 1 → ℝ → ℝ :=
      fun _ ↦ legendreRadialMode 1 (3 / 10) (soedelOmegaSq (3 / 10) (1 / 100) 2 2) 2
    printedLine597StiffnessMatrix (10 ^ 7) (1 / 100) (3 / 10) Ψ_phi Ψ_r ≠
      modalStiffnessMatrix (10 ^ 7) (1 / 100) (3 / 10) Ψ_phi Ψ_r := by
  intro Ψ_phi Ψ_r heq; have h00 := mul_left_cancel₀ (by positivity) (congrFun₂ heq 0 0)
  have hleg2 (φ) : legendreCos 2 φ = (3 / 2 : ℝ) * Real.cos φ ^ 2 - 1 / 2 := by
    simp [legendreCos_apply, legendrePoly_two]
  have hpsi_phi : Ψ_phi 0 = fun φ ↦ -3 * Real.sin φ * Real.cos φ := funext fun φ ↦ by
    dsimp only [Ψ_phi]; rw [legendreMeridionalMode_apply, funext hleg2, one_mul]
    exact (((((Real.hasDerivAt_cos φ).pow 2).const_mul (3 / 2 : ℝ)).sub_const _).congr_deriv
      (by ring)).deriv
  have hd_psi (φ) : deriv (Ψ_phi 0) φ = -3 * (Real.cos φ ^ 2 - Real.sin φ ^ 2) := by
    rw [hpsi_phi]; exact ((((Real.hasDerivAt_sin φ).const_mul (-3)).mul
      (Real.hasDerivAt_cos φ)).congr_deriv (by ring)).deriv
  have hcont_r : Continuous (Ψ_r 0) := by
    let Ω₂ := soedelOmegaSq (3 / 10) (1 / 100) 2 2
    rw [show Ψ_r 0 = fun φ ↦ (1 * ((1 + (1 + (3 / 10 : ℝ))) * Ω₂ / (1 - Ω₂))) *
        ((3 / 2 : ℝ) * Real.cos φ ^ 2 - 1 / 2) from
      funext fun φ ↦ by simp only [Ψ_r, Ω₂, legendreRadialMode_apply, hleg2]]; fun_prop
  let zφ (φ : ℝ) := -3 * (Real.cos φ ^ 2 - Real.sin φ ^ 2) + Ψ_r 0 φ
  let zθ (φ : ℝ) := -3 * Real.cos φ ^ 2 + Ψ_r 0 φ
  have hcg (G : ℝ → ℝ → ℝ) : Set.EqOn
      (fun φ ↦ G (modalZetaPhi Ψ_phi Ψ_r φ 0) (modalZetaTheta Ψ_phi Ψ_r φ 0) * Real.sin φ)
      (fun φ ↦ G (zφ φ) (zθ φ) * Real.sin φ) (Set.uIcc 0 Real.pi) := fun φ _ ↦ by
    dsimp only; by_cases hsin : Real.sin φ = 0
    · simp [hsin]
    · rw [show modalZetaPhi Ψ_phi Ψ_r φ 0 = zφ φ by simp [modalZetaPhi, hd_psi, zφ],
        show modalZetaTheta Ψ_phi Ψ_r φ 0 = zθ φ by
          simp only [modalZetaTheta, hpsi_phi, Real.cot_eq_cos_div_sin, zθ]; field_simp [hsin]]
  let f₂ (φ : ℝ) := (zφ φ * zφ φ + zθ φ * zθ φ +
    (3 / 10 : ℝ) * (zφ φ * zθ φ + zθ φ * zφ φ)) * Real.sin φ
  have hc2 : Continuous f₂ := by dsimp [f₂, zφ, zθ]; fun_prop
  have hc_sin : Continuous fun x : ℝ ↦ (27 / 10 : ℝ) * Real.sin x ^ 5 := by fun_prop
  rw [intervalIntegral.integral_congr
      (hcg fun a b ↦ a * a + b * b + (3 / 10 : ℝ) * (a * a + b * b)),
    intervalIntegral.integral_congr
      (hcg fun a b ↦ a * a + b * b + (3 / 10 : ℝ) * (a * b + b * a)),
    show (fun φ ↦ (zφ φ * zφ φ + zθ φ * zθ φ + (3 / 10 : ℝ) * (zφ φ * zφ φ + zθ φ * zθ φ)) *
        Real.sin φ) = fun φ ↦ f₂ φ + (27 / 10 : ℝ) * Real.sin φ ^ 5 from
      funext fun x ↦ by dsimp [f₂, zφ, zθ]; ring,
    intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hc_sin.intervalIntegrable _ _)]
    at h00
  linarith [intervalIntegral.intervalIntegral_pos_of_pos_on (hc_sin.intervalIntegrable _ _)
    (fun x hx ↦ mul_pos (by norm_num) (pow_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) 5))
    Real.pi_pos]

/-- Proportional Rayleigh modal damping matrix $D_{ee} = \alpha_d M_{ee} + \beta_d K_{ee}$. -/
def rayleighDampingMatrix {N : ℕ} (α_d β_d : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := α_d • M_ee + β_d • K_ee
theorem rayleighDampingMatrix_def {N : ℕ} (α_d β_d : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) :
    rayleighDampingMatrix α_d β_d M_ee K_ee = α_d • M_ee + β_d • K_ee  := by rfl
@[simp, grind =] theorem rayleighDampingMatrix_apply {N : ℕ} (α_d β_d : ℝ)
    (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (j k : Fin N) :
    rayleighDampingMatrix α_d β_d M_ee K_ee j k = α_d * M_ee j k + β_d * K_ee j k := by
  simp [rayleighDampingMatrix]

private lemma breathing_radial_const {A ν h r : ℝ} (hν : |ν| < 1) :
    legendreRadialMode A ν (soedelOmegaSq ν h r 0) 0 = fun _ ↦ -2 * A * (2 + ν) / (1 + ν) := by
  obtain ⟨hν_gt, hν_lt⟩ := abs_lt.mp hν; have h1sub : 1 - ν ≠ 0 := by linarith
  ext φ; rw [legendreRadialMode_apply, legendreCos_zero, soedelOmegaSq_zero_eq_two_div_one_sub hν,
    show 1 - 2 / (1 - ν) = -(1 + ν) / (1 - ν) by field_simp [h1sub]; ring]
  field_simp [h1sub, show 1 + ν ≠ 0 by linarith]; ring

private lemma modalMassMatrix_breathing_entry {ρ h r A ν : ℝ} (hν : |ν| < 1) :
    modalMassMatrix ρ h r (fun _ : Fin 1 ↦ legendreMeridionalMode A 0)
      (fun _ : Fin 1 ↦ legendreRadialMode A ν (soedelOmegaSq ν h r 0) 0) 0 0 =
      4 * Real.pi * ρ * h * r ^ 2 * (-2 * A * (2 + ν) / (1 + ν)) ^ 2 := by
  rw [modalMassMatrix_apply, breathing_radial_const hν, show (fun φ : ℝ ↦
      (legendreMeridionalMode A 0 φ * legendreMeridionalMode A 0 φ +
        (-2 * A * (2 + ν) / (1 + ν)) * (-2 * A * (2 + ν) / (1 + ν))) * r ^ 2 * Real.sin φ) =
      fun φ ↦ ((-2 * A * (2 + ν) / (1 + ν)) ^ 2 * r ^ 2) * Real.sin φ from funext fun _ ↦ by
    simp only [legendreMeridionalMode_apply, deriv_legendreCos_zero, mul_zero]; ring,
    intervalIntegral.integral_const_mul, integral_sin_zero_pi_rr]; ring

/-- **Positive definiteness of the breathing-mode Rayleigh–Ritz mass matrix** for $N = 1, n = 0$. -/
theorem modalMassMatrix_breathing_posDef {ρ h r A ν : ℝ}
    (hA : A ≠ 0) (hρ : 0 < ρ) (hh : 0 < h) (hr : r ≠ 0) (hν : |ν| < 1) :
    (modalMassMatrix ρ h r (fun _ : Fin 1 ↦ legendreMeridionalMode A 0)
      (fun _ : Fin 1 ↦ legendreRadialMode A ν (soedelOmegaSq ν h r 0) 0)).PosDef := by
  obtain ⟨hν_gt, _⟩ := abs_lt.mp hν
  let M := modalMassMatrix ρ h r (fun _ : Fin 1 ↦ legendreMeridionalMode A 0)
    (fun _ : Fin 1 ↦ legendreRadialMode A ν (soedelOmegaSq ν h r 0) 0)
  have hC : -2 * A * (2 + ν) / (1 + ν) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) (by linarith)) (by linarith)
  have hpos : 0 < M 0 0 := by
    rw [show M 0 0 = _ from modalMassMatrix_breathing_entry hν]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hρ) hh)
      (sq_pos_of_ne_zero hr)) (sq_pos_of_ne_zero hC)
  change M.PosDef
  rw [show M = Matrix.diagonal fun _ ↦ M 0 0 by ext i j; fin_cases i; fin_cases j; rfl]
  exact Matrix.PosDef.diagonal fun _ ↦ hpos

/-- **Positive definiteness of the two-mode ($N = 2$, $n = 0, 1$) Legendre Rayleigh–Ritz mass
matrix**: orthogonality of $P_0(\cos\phi)$ and $P_1(\cos\phi)$ on $[0, \pi]$ makes $M_{ee}$
strictly positive definite for all nonzero mode amplitudes $A_0, A_1 \neq 0$. -/
theorem modalMassMatrix_twoMode_posDef {ρ h r A₀ A₁ ν Ω₁_sq : ℝ}
    (hA₀ : A₀ ≠ 0) (hA₁ : A₁ ≠ 0) (hρ : 0 < ρ) (hh : 0 < h) (hr : r ≠ 0) (hν : |ν| < 1) :
    let Ψ_phi : Fin 2 → ℝ → ℝ := ![legendreMeridionalMode A₀ 0, legendreMeridionalMode A₁ 1]
    let Ψ_r : Fin 2 → ℝ → ℝ :=
      ![legendreRadialMode A₀ ν (soedelOmegaSq ν h r 0) 0, legendreRadialMode A₁ ν Ω₁_sq 1]
    (modalMassMatrix ρ h r Ψ_phi Ψ_r).PosDef := by
  intro Ψ_phi Ψ_r
  obtain ⟨hν_gt, _⟩ := abs_lt.mp hν
  let c₀ := -2 * A₀ * (2 + ν) / (1 + ν)
  let c₁ := A₁ * ((1 + (1 + ν)) * Ω₁_sq / (1 - Ω₁_sq))
  have hc₀_ne : c₀ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA₀) (by linarith)) (by linarith)
  have hphi0 : Ψ_phi 0 = fun _ ↦ 0 := by ext φ; simp [Ψ_phi, legendreMeridionalMode_apply]
  have hphi1 : Ψ_phi 1 = fun φ ↦ -A₁ * Real.sin φ := funext fun φ ↦ by
    dsimp [Ψ_phi, legendreMeridionalMode]
    rw [funext legendreCos_one, (Real.hasDerivAt_cos φ).deriv]; ring
  have hr0 : Ψ_r 0 = fun _ ↦ c₀ := breathing_radial_const hν
  have hr1 : Ψ_r 1 = fun φ ↦ c₁ * Real.cos φ := funext fun φ ↦ by
    simp [Ψ_r, c₁, legendreRadialMode_apply]
  have hint_cs : ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin φ = 0 := by
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x ↦ Real.sin x ^ 2 / 2) (Real.cos φ * Real.sin φ) φ := fun φ _ ↦
      (((Real.hasDerivAt_sin φ).pow 2).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]; simp
  have hint_s3 : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 3 = 4 / 3 := by
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x ↦ -Real.cos x + Real.cos x ^ 3 / 3) (Real.sin φ ^ 3) φ := fun φ _ ↦
      ((Real.hasDerivAt_cos φ).neg.add (((Real.hasDerivAt_cos φ).pow 3).div_const 3)).congr_deriv
        (by simp only [Nat.reduceSub, Nat.cast_ofNat]
            linear_combination -(Real.sin φ) * Real.sin_sq_add_cos_sq φ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.pow 3).intervalIntegrable _ _)]; simp; norm_num
  have hint_c2s : ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ 2 * Real.sin φ = 2 / 3 := by
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x ↦ -Real.cos x ^ 3 / 3) (Real.cos φ ^ 2 * Real.sin φ) φ := fun φ _ ↦
      (((Real.hasDerivAt_cos φ).pow 3).neg.div_const 3).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable _ _)]
    simp; norm_num
  let M := modalMassMatrix ρ h r Ψ_phi Ψ_r
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hM01 : M 0 1 = 0 := by
    simp only [M, modalMassMatrix_apply, hphi0, hphi1, hr0, hr1, zero_mul, zero_add]
    rw [show (fun φ : ℝ ↦ c₀ * (c₁ * Real.cos φ) * r ^ 2 * Real.sin φ) =
        fun φ ↦ (c₀ * c₁ * r ^ 2) * (Real.cos φ * Real.sin φ) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, hint_cs, mul_zero, mul_zero]
  have hM10 : M 1 0 = 0 := by
    rw [← Matrix.transpose_apply M 0 1, show Mᵀ = M from transpose_modalMassMatrix _ _ _ _ _, hM01]
  have hM00 : 0 < M 0 0 := by
    simp only [M, modalMassMatrix_apply, hphi0, hr0, zero_mul, zero_add]
    rw [show (fun φ : ℝ ↦ c₀ * c₀ * r ^ 2 * Real.sin φ) = fun φ ↦ (c₀ ^ 2 * r ^ 2) * Real.sin φ
        from funext fun _ ↦ by ring, intervalIntegral.integral_const_mul, integral_sin_zero_pi_rr]
    exact mul_pos (mul_pos (mul_pos hpi hρ) hh)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hc₀_ne) (sq_pos_of_ne_zero hr)) (by norm_num))
  have hM11 : 0 < M 1 1 := by
    simp only [M, modalMassMatrix_apply, hphi1, hr1]
    have hc1 : Continuous fun φ : ℝ ↦ (A₁ ^ 2 * r ^ 2) * Real.sin φ ^ 3 := by fun_prop
    have hc2 : Continuous fun φ : ℝ ↦ (c₁ ^ 2 * r ^ 2) * (Real.cos φ ^ 2 * Real.sin φ) := by
      fun_prop
    rw [show (fun φ : ℝ ↦ (-A₁ * Real.sin φ * (-A₁ * Real.sin φ) +
          c₁ * Real.cos φ * (c₁ * Real.cos φ)) * r ^ 2 * Real.sin φ) =
        fun φ ↦ (A₁ ^ 2 * r ^ 2) * Real.sin φ ^ 3 +
          (c₁ ^ 2 * r ^ 2) * (Real.cos φ ^ 2 * Real.sin φ) from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_s3, hint_c2s]
    have hA1pos : 0 < A₁ ^ 2 * r ^ 2 := mul_pos (sq_pos_of_ne_zero hA₁) (sq_pos_of_ne_zero hr)
    have hc1nn : 0 ≤ c₁ ^ 2 * r ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact mul_pos (mul_pos (mul_pos hpi hρ) hh) (by linarith)
  change M.PosDef
  rw [show M = Matrix.diagonal ![M 0 0, M 1 1] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hM01, hM10]]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption

/-- **Exact Rayleigh–Ritz vs. Soedel frequency identity** for the $n = 0$ breathing mode. -/
theorem rayleighRitz_breathing_freqSq_eq_soedel {E ρ h r A ν : ℝ}
    (hA : A ≠ 0) (hρ : ρ ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0) (hν : |ν| < 1) :
    let Ψ_phi : Fin 1 → ℝ → ℝ := fun _ ↦ legendreMeridionalMode A 0
    let Ψ_r : Fin 1 → ℝ → ℝ := fun _ ↦ legendreRadialMode A ν (soedelOmegaSq ν h r 0) 0
    modalStiffnessMatrix E h ν Ψ_phi Ψ_r 0 0 / modalMassMatrix ρ h r Ψ_phi Ψ_r 0 0 =
      soedelNaturalFreqSq E ρ r ν h 0 := by
  intro Ψ_phi Ψ_r; obtain ⟨hν_gt, hν_lt⟩ := abs_lt.mp hν
  have h1sub : 1 - ν ≠ 0 := by linarith
  have h1add : 1 + ν ≠ 0 := by linarith
  have hpsi0 : Ψ_phi 0 = fun _ ↦ 0 := by ext φ; simp [Ψ_phi, legendreMeridionalMode_apply]
  have hK : modalStiffnessMatrix E h ν Ψ_phi Ψ_r 0 0 =
      8 * Real.pi * E * h * (-2 * A * (2 + ν) / (1 + ν)) ^ 2 / (1 - ν) := by
    rw [modalStiffnessMatrix_apply, show (fun φ : ℝ ↦
        (modalZetaPhi Ψ_phi Ψ_r φ 0 * modalZetaPhi Ψ_phi Ψ_r φ 0 +
          modalZetaTheta Ψ_phi Ψ_r φ 0 * modalZetaTheta Ψ_phi Ψ_r φ 0 +
          ν * (modalZetaPhi Ψ_phi Ψ_r φ 0 * modalZetaTheta Ψ_phi Ψ_r φ 0 +
            modalZetaTheta Ψ_phi Ψ_r φ 0 * modalZetaPhi Ψ_phi Ψ_r φ 0)) * Real.sin φ) =
        fun φ ↦ (2 * (1 + ν) * (-2 * A * (2 + ν) / (1 + ν)) ^ 2) * Real.sin φ from
      funext fun _ ↦ by simp only [modalZetaPhi, modalZetaTheta, hpsi0, deriv_const, zero_mul,
        zero_add, Ψ_r, breathing_radial_const hν]; ring,
      intervalIntegral.integral_const_mul, integral_sin_zero_pi_rr,
      show 1 - ν ^ 2 = (1 - ν) * (1 + ν) by ring]; field_simp [h1sub, h1add]; ring
  rw [hK, modalMassMatrix_breathing_entry hν, soedelNaturalFreqSq_zero_eq hν]
  field_simp [Real.pi_ne_zero, hρ, hh, hr, hA, h1sub, h1add, show 2 + ν ≠ 0 by linarith]; ring

/-- Literal squared natural frequency $\frac{E}{r^2 \rho \Omega_n^2}$ with $\Omega_n^2$ in the
denominator. -/
noncomputable def printedSoedelNaturalFreqSq (E ρ r ν h : ℝ) (n : ℕ) : ℝ :=
  E / (r ^ 2 * ρ * soedelOmegaSq ν h r n)
theorem printedSoedelNaturalFreqSq_def (E ρ r ν h : ℝ) (n : ℕ) :
    printedSoedelNaturalFreqSq E ρ r ν h n = E / (r ^ 2 * ρ * soedelOmegaSq ν h r n)  := by rfl

/-- **Counterexample to `printedSoedelNaturalFreqSq`**: on the $n = 0$ breathing mode with physical
parameters $E = 10^7, \rho = 2700, r = 2, h = 0.01, \nu = 0.3$, placing $\Omega_0^2$ in the
denominator yields $8750 / 27 \neq 500000 / 189$, disagreeing with the Rayleigh–Ritz eigenvalue. -/
theorem printedSoedelNaturalFreqSq_ne_rayleighRitz_breathing :
    let Ψ_phi : Fin 1 → ℝ → ℝ := fun _ ↦ legendreMeridionalMode 1 0
    let Ψ_r : Fin 1 → ℝ → ℝ :=
      fun _ ↦ legendreRadialMode 1 (3 / 10) (soedelOmegaSq (3 / 10) (1 / 100) 2 0) 0
    printedSoedelNaturalFreqSq (10 ^ 7) 2700 2 (3 / 10) (1 / 100) 0 ≠
      modalStiffnessMatrix (10 ^ 7) (1 / 100) (3 / 10) Ψ_phi Ψ_r 0 0 /
        modalMassMatrix 2700 (1 / 100) 2 Ψ_phi Ψ_r 0 0 := by
  intro Ψ_phi Ψ_r
  have hν : |(3 / 10 : ℝ)| < 1 := by norm_num
  rw [rayleighRitz_breathing_freqSq_eq_soedel one_ne_zero (by norm_num) (by norm_num)
      (by norm_num) hν, soedelNaturalFreqSq_zero_eq hν, printedSoedelNaturalFreqSq,
    soedelOmegaSq_zero_eq_two_div_one_sub hν]
  norm_num

/-- Discretized Rayleigh–Ritz shell Lagrangian $\mathcal{L}_s$. -/
noncomputable def modalLagrangian {N : ℕ} (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η η_dot : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct η_dot (M_ee *ᵥ η_dot) - (1 / 2 : ℝ) * dotProduct η (K_ee *ᵥ η)
theorem modalLagrangian_def {N : ℕ} (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (η η_dot : Fin N → ℝ) :
    modalLagrangian M_ee K_ee η η_dot =
      (1 / 2 : ℝ) * dotProduct η_dot (M_ee *ᵥ η_dot) - (1 / 2 : ℝ) * dotProduct η (K_ee *ᵥ η) :=
  by rfl
@[simp, grind =] theorem modalLagrangian_apply {N : ℕ} (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η η_dot : Fin N → ℝ) :
    modalLagrangian M_ee K_ee η η_dot =
      (1 / 2 : ℝ) * dotProduct η_dot (M_ee *ᵥ η_dot) - (1 / 2 : ℝ) * dotProduct η (K_ee *ᵥ η) :=
  by rfl

/-- Fréchet partial derivative of `modalLagrangian` with respect to $\eta$ when
$K_{ee}^T = K_{ee}$. -/
theorem hasFDerivAt_modalLagrangian_disp {N : ℕ} (M_ee : Matrix (Fin N) (Fin N) ℝ)
    {K_ee : Matrix (Fin N) (Fin N) ℝ} (hK : K_eeᵀ = K_ee) (η η_dot : Fin N → ℝ) :
    HasFDerivAt (fun q ↦ modalLagrangian M_ee K_ee q η_dot) (dotProductCLM (-(K_ee *ᵥ η))) η := by
  refine ((hasFDerivAt_half_quadForm_fin hK η).const_sub _).congr_fderiv ?_
  ext w; simp [dotProductCLM_apply]

/-- Fréchet partial derivative of `modalLagrangian` with respect to $\dot{\eta}$ when
$M_{ee}^T = M_{ee}$. -/
theorem hasFDerivAt_modalLagrangian_rate {N : ℕ} {M_ee : Matrix (Fin N) (Fin N) ℝ}
    (hM : M_eeᵀ = M_ee) (K_ee : Matrix (Fin N) (Fin N) ℝ) (η η_dot : Fin N → ℝ) :
    HasFDerivAt (fun q_dot ↦ modalLagrangian M_ee K_ee η q_dot)
      (dotProductCLM (M_ee *ᵥ η_dot)) η_dot :=
  (hasFDerivAt_half_quadForm_fin hM η_dot).sub_const _

/-- Undamped Rayleigh–Ritz modal vibration ODE $M_{ee}\ddot{\eta} + K_{ee}\eta = 0$. -/
def IsModalUndampedEOM {N : ℕ} (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η η_ddot : Fin N → ℝ) : Prop := M_ee *ᵥ η_ddot + K_ee *ᵥ η = 0
theorem isModalUndampedEOM_def {N : ℕ} (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η η_ddot : Fin N → ℝ) :
    IsModalUndampedEOM M_ee K_ee η η_ddot = (M_ee *ᵥ η_ddot + K_ee *ᵥ η = 0)  := by rfl
@[simp, grind =] theorem isModalUndampedEOM_iff {N : ℕ} {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ}
    {η η_ddot : Fin N → ℝ} :
    IsModalUndampedEOM M_ee K_ee η η_ddot ↔ M_ee *ᵥ η_ddot + K_ee *ᵥ η = 0  := by exact Iff.rfl

/-- Rayleigh-damped modal vibration ODE $M_{ee}\ddot{\eta} + D_{ee}\dot{\eta} + K_{ee}\eta = 0$. -/
def IsModalRayleighDampedEOM {N : ℕ} (α_d β_d : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η η_dot η_ddot : Fin N → ℝ) : Prop :=
  M_ee *ᵥ η_ddot + rayleighDampingMatrix α_d β_d M_ee K_ee *ᵥ η_dot + K_ee *ᵥ η = 0
theorem isModalRayleighDampedEOM_def {N : ℕ} (α_d β_d : ℝ) (M_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η η_dot η_ddot : Fin N → ℝ) :
    IsModalRayleighDampedEOM α_d β_d M_ee K_ee η η_dot η_ddot =
      (M_ee *ᵥ η_ddot + rayleighDampingMatrix α_d β_d M_ee K_ee *ᵥ η_dot + K_ee *ᵥ η = 0)  := by rfl
@[simp, grind =] theorem isModalRayleighDampedEOM_iff {N : ℕ} {α_d β_d : ℝ}
    {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ} {η η_dot η_ddot : Fin N → ℝ} :
    IsModalRayleighDampedEOM α_d β_d M_ee K_ee η η_dot η_ddot ↔
      M_ee *ᵥ η_ddot + rayleighDampingMatrix α_d β_d M_ee K_ee *ᵥ η_dot + K_ee *ᵥ η = 0  :=
  by exact Iff.rfl

/-- **Modal Euler–Lagrange equivalence** for symmetric $M_{ee}$ and $K_{ee}$ at time $t$. -/
theorem modal_eulerLagrange_iff_undampedEOM {N : ℕ} {M_ee K_ee : Matrix (Fin N) (Fin N) ℝ}
    {η η_dot p_η : ℝ → Fin N → ℝ} {η_ddot f_η dp_η : Fin N → ℝ} {t : ℝ}
    (hM : M_eeᵀ = M_ee) (hK : K_eeᵀ = K_ee)
    (hp_η : ∀ s, HasFDerivAt (fun q_dot ↦ modalLagrangian M_ee K_ee (η s) q_dot)
      (dotProductCLM (p_η s)) (η_dot s))
    (hf_η : HasFDerivAt (fun q ↦ modalLagrangian M_ee K_ee q (η_dot t))
      (dotProductCLM f_η) (η t))
    (hη_dot : ∀ k, HasDerivAt (fun s ↦ η_dot s k) (η_ddot k) t)
    (hdp_η : ∀ k, HasDerivAt (fun s ↦ p_η s k) (dp_η k) t) :
    dp_η - f_η = 0 ↔ IsModalUndampedEOM M_ee K_ee (η t) η_ddot := by
  have hp_eq : p_η = fun s ↦ M_ee *ᵥ η_dot s := funext fun s ↦ dotProductCLM_inj_fin <|
    (hp_η s).unique (hasFDerivAt_modalLagrangian_rate hM K_ee (η s) (η_dot s))
  have hdp_calc : ∀ k, HasDerivAt (fun s ↦ (M_ee *ᵥ η_dot s) k) ((M_ee *ᵥ η_ddot) k) t := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (show HasDerivAt (fun s ↦ M_ee k j * η_dot s j) _ t from (hη_dot j).const_mul (M_ee k j))
  rw [show dp_η = M_ee *ᵥ η_ddot from funext fun k ↦ (hdp_η k).unique (hp_eq ▸ hdp_calc k),
    dotProductCLM_inj_fin (hf_η.unique (hasFDerivAt_modalLagrangian_disp M_ee hK (η t) _)),
    sub_neg_eq_add, isModalUndampedEOM_iff]

end RayleighRitzAndSoedel

attribute [nolint defsWithUnderscore]
  modalMeridionalDisp modalRadialDisp modalShapeMatrix legendrePoly legendreCos
  legendreMeridionalMode legendreRadialMode soedelModeParam printedSoedelB printedSoedelA
  printedSoedelDiscriminant soedelCoeffB soedelCoeffA soedelDiscriminant soedelOmegaSq
  soedelBendingOmegaSq soedelNaturalFreqSq modalMassMatrix modalZetaPhi modalZetaTheta
  modalStiffnessMatrix printedLine597StiffnessMatrix rayleighDampingMatrix
  printedSoedelNaturalFreqSq modalLagrangian IsModalUndampedEOM IsModalRayleighDampedEOM

end Papers.arxiv_2201_08942

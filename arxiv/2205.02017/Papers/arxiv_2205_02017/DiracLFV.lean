module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Christiane
   Quesne, "So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac
   equation", arXiv:2205.02017 (v1), https://arxiv.org/abs/2205.02017, DOI:
   https://doi.org/10.1088/1751-8121/ac8588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2205_02017.AlgebraAndPDM
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-! # Position-Dependent Mass Dirac Equation with Local Fermi Velocity

Formalization of the one-dimensional Dirac Hamiltonian with position-dependent mass (PDM) and
local Fermi velocity (LFV), its Pauli matrix representation via `TauCeti.pauli`, its coupled
first-order spinor system and disentanglement into the second-order upper- and lower-component
equations, Mustafa's constancy condition, the mass-LFV derivative identity, the Riccati
projection for the pseudoscalar potential, the equivalence with the $\mathrm{so}(2, 1)$ PDM
Schr\"odinger equation, the real-energy bound (including `dirac_energy_sq_le_one_of_mustafa_one`),
and the threshold zero-mode spinor correspondence under standard Lean axioms.

## Source correspondence

Corresponds to `main-bis.tex:173-250,417` (`arXiv:2205.02017v1`):
* Constant-mass / constant-LFV Dirac Hamiltonian and Pauli matrices: `\label{H_D1}`
  (`main-bis.tex:177-183`).
* PDM + LFV Dirac Hamiltonian, matrix representation, and coupled spinor equations:
  `\label{H_D}`, `\label{lowercomponent}` (`main-bis.tex:188-209`).
* Disentangled upper- and lower-component equations: `\label{GSED1}` (`main-bis.tex:210-217`).
* Mustafa's constancy condition, uncoupled Dirac equation, mass-LFV relation, consistency
  relations, real-energy bound (`dirac_energy_sq_le_one_of_mustafa_one`), and Riccati projection:
  `\label{mustafaconstant}`,
  `\label{psedoscalarpotential}` (`main-bis.tex:218-250`), plus the constant-$v_f$ reduction
  (`main-bis.tex:417`).
-/

public section

namespace Papers.arxiv_2205_02017

noncomputable section

open scoped ContDiff Matrix

/-! ### Pauli matrices via `TauCeti.pauli` -/

/-- Explicit `2 × 2` matrix entries of `pauliX`. -/
theorem pauliX_eq : pauliX = !![0, 1; 1, 0] := by
  rw [pauliX_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` matrix entries of `pauliY`. -/
theorem pauliY_eq : pauliY = !![0, -Complex.I; Complex.I, 0] := by
  rw [pauliY_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` matrix entries of `pauliZ`. -/
theorem pauliZ_eq : pauliZ = !![1, 0; 0, -1] := by
  rw [pauliZ_def, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliX` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  rw [pauliX_def]; exact TauCeti.isHermitian_pauli _

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  rw [pauliY_def]; exact TauCeti.isHermitian_pauli _

/-- `pauliZ` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  rw [pauliZ_def]; exact TauCeti.isHermitian_pauli _

/-- `pauliX` squares to the identity matrix. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX_def, TauCeti.pauli_mul_self]
  have h : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  rw [h]; simp

/-- `pauliY` squares to the identity matrix. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY_def, TauCeti.pauli_mul_self]
  have h : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  rw [h]; simp

/-- `pauliZ` squares to the identity matrix. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ_def, TauCeti.pauli_mul_self]
  have h : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  rw [h]; simp

/-- Product relation `pauliX * pauliY = i • pauliZ`. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  rw [pauliX_def, pauliY_def, pauliZ_def, TauCeti.pauli_mul_pauli]
  have hd : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hc : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hd, hc]; simp

/-- Product relation `pauliY * pauliZ = i • pauliX`. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  rw [pauliY_def, pauliZ_def, pauliX_def, TauCeti.pauli_mul_pauli]
  have hd : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hc : (![0, 1, 0] : Fin 3 → ℝ) ⨯₃ ![0, 0, 1] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hd, hc]; simp

/-- Product relation `pauliZ * pauliX = i • pauliY`. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  rw [pauliZ_def, pauliX_def, pauliY_def, TauCeti.pauli_mul_pauli]
  have hd : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hc : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ![1, 0, 0] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hd, hc]; simp

/-- Product relation `pauliY * pauliX = -i • pauliZ`. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = -Complex.I • pauliZ := by
  rw [pauliY_def, pauliX_def, pauliZ_def, TauCeti.pauli_mul_pauli]
  have hd : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hc : (![0, 1, 0] : Fin 3 → ℝ) ⨯₃ ![1, 0, 0] = -![0, 0, 1] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hd, hc, map_neg]; simp

/-- Product relation `pauliZ * pauliY = -i • pauliX`. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -Complex.I • pauliX := by
  rw [pauliZ_def, pauliY_def, pauliX_def, TauCeti.pauli_mul_pauli]
  have hd : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hc : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = -![1, 0, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hd, hc, map_neg]; simp

/-- Product relation `pauliX * pauliZ = -i • pauliY`. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -Complex.I • pauliY := by
  rw [pauliX_def, pauliZ_def, pauliY_def, TauCeti.pauli_mul_pauli]
  have hd : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by simp [dotProduct, Fin.sum_univ_three]
  have hc : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 0, 1] = -![0, 1, 0] := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [hd, hc, map_neg]; simp

/-- `pauliX` and `pauliY` anticommute. -/
theorem pauliX_anticomm_pauliY : pauliX * pauliY + pauliY * pauliX = 0 := by
  rw [pauliX_mul_pauliY, pauliY_mul_pauliX, neg_smul, add_neg_cancel]

/-- `pauliY` and `pauliZ` anticommute. -/
theorem pauliY_anticomm_pauliZ : pauliY * pauliZ + pauliZ * pauliY = 0 := by
  rw [pauliY_mul_pauliZ, pauliZ_mul_pauliY, neg_smul, add_neg_cancel]

/-- `pauliZ` and `pauliX` anticommute. -/
theorem pauliZ_anticomm_pauliX : pauliZ * pauliX + pauliX * pauliZ = 0 := by
  rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, neg_smul, add_neg_cancel]

/-- Action of `pauliX` on a two-component complex spinor. -/
@[simp]
theorem pauliX_mulVec (v : Fin 2 → ℂ) : pauliX.mulVec v = ![v 1, v 0] := by
  rw [pauliX_eq]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Action of `pauliY` on a two-component complex spinor. -/
@[simp]
theorem pauliY_mulVec (v : Fin 2 → ℂ) :
    pauliY.mulVec v = ![-Complex.I * v 1, Complex.I * v 0] := by
  rw [pauliY_eq]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Action of `pauliZ` on a two-component complex spinor. -/
@[simp]
theorem pauliZ_mulVec (v : Fin 2 → ℂ) : pauliZ.mulVec v = ![v 0, -v 1] := by
  rw [pauliZ_eq]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-! ### Constant-mass / constant-LFV and PDM + LFV Dirac Hamiltonians -/

/-- For constant nonnegative Fermi velocity `v0`, constant mass `m0`, and vanishing electrostatic
potential, `diracHamPDM` reduces to `diracHamConst`. -/
theorem diracHamPDM_eq_diracHamConst {v0 m0 : ℝ} (hv0 : 0 ≤ v0) (W : ℝ → ℝ)
    (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    diracHamPDM (fun _ ↦ v0) (fun _ ↦ m0) W ψ x =
      diracHamConst v0 m0 W (fun _ ↦ 0) ψ x := by
  have hderiv : deriv (fun t ↦ (√v0 : ℂ) • ψ t) x = (√v0 : ℂ) • deriv ψ x := by
    by_cases hψ : DifferentiableAt ℝ ψ x
    · exact (hψ.hasDerivAt.const_smul (√v0 : ℂ)).deriv
    · by_cases h0 : (√v0 : ℂ) = 0
      · simp [h0]
      · have hnot : ¬ DifferentiableAt ℝ (fun t ↦ (√v0 : ℂ) • ψ t) x := by
          intro hsmul
          apply hψ
          have hinv : DifferentiableAt ℝ (fun t ↦ (√v0 : ℂ)⁻¹ • ((√v0 : ℂ) • ψ t)) x :=
            hsmul.const_smul (√v0 : ℂ)⁻¹
          have hfun : (fun t ↦ (√v0 : ℂ)⁻¹ • ((√v0 : ℂ) • ψ t)) = ψ := by
            ext t; rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          rwa [hfun] at hinv
        rw [deriv_zero_of_not_differentiableAt hψ, deriv_zero_of_not_differentiableAt hnot,
          smul_zero]
  have hsq : (√v0 : ℂ) * (√v0 : ℂ) = (v0 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
  rw [diracHamPDM_apply, diracHamConst_apply, hderiv, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pauliX_mulVec, pauliY_mulVec,
    pauliZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul,
    add_zero]
  constructor
  · linear_combination (-Complex.I * deriv ψ x 1) * hsq
  · linear_combination (-Complex.I * deriv ψ x 0) * hsq

private theorem deriv_pi_apply {f : ℝ → Fin 2 → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) :
    deriv f x i = deriv (fun t ↦ f t i) x := by
  have hcoord : HasDerivAt (fun t ↦ f t i) (deriv f x i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
      x hf.hasDerivAt
  exact hcoord.deriv.symm

/-- Upper component of `diracHamPDM vf m W ψ x` for a differentiable spinor product. -/
theorem diracHamPDM_apply_zero {vf m W : ℝ → ℝ} {ψ : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hdiff : DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ) • ψ t) x) :
    diracHamPDM vf m W ψ x 0 =
      ((m x * vf x ^ 2 : ℝ) : ℂ) * ψ x 0 +
        (-Complex.I * (√(vf x) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψ t 1) x -
          Complex.I * (W x : ℂ) * ψ x 1) := by
  rw [diracHamPDM_apply]
  have hd1 := deriv_pi_apply hdiff 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pauliX_mulVec, pauliY_mulVec,
    pauliZ_mulVec, Matrix.cons_val_zero] at hd1 ⊢
  rw [hd1]
  ring

/-- Lower component of `diracHamPDM vf m W ψ x` for a differentiable spinor product. -/
theorem diracHamPDM_apply_one {vf m W : ℝ → ℝ} {ψ : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hdiff : DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ) • ψ t) x) :
    diracHamPDM vf m W ψ x 1 =
      (-Complex.I * (√(vf x) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψ t 0) x +
          Complex.I * (W x : ℂ) * ψ x 0) -
        ((m x * vf x ^ 2 : ℝ) : ℂ) * ψ x 1 := by
  rw [diracHamPDM_apply]
  have hd0 := deriv_pi_apply hdiff 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pauliX_mulVec, pauliY_mulVec,
    pauliZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hd0 ⊢
  rw [hd0]
  ring

/-- Equivalence between the matrix PDM Dirac eigenvalue equation
`diracHamPDM vf m W ψ x = E • ψ x` and the coupled first-order spinor system for `ψ x 0` and
`ψ x 1`. -/
theorem diracHamPDM_eigeneq_iff_coupled {vf m W : ℝ → ℝ} {ψ : ℝ → Fin 2 → ℂ} {E x : ℝ}
    (hdiff : DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ) • ψ t) x) :
    diracHamPDM vf m W ψ x = (E : ℂ) • ψ x ↔
      (-Complex.I * (√(vf x) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψ t 1) x -
          Complex.I * (W x : ℂ) * ψ x 1 = ((E - m x * vf x ^ 2 : ℝ) : ℂ) * ψ x 0) ∧
        (-Complex.I * (√(vf x) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψ t 0) x +
          Complex.I * (W x : ℂ) * ψ x 0 = ((E + m x * vf x ^ 2 : ℝ) : ℂ) * ψ x 1) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.smul_apply, smul_eq_mul, diracHamPDM_apply_zero hdiff,
    diracHamPDM_apply_one hdiff]
  constructor
  · rintro ⟨h0, h1⟩
    push_cast at h0 h1
    constructor
    · push_cast; linear_combination h0
    · push_cast; linear_combination h1
  · rintro ⟨h0, h1⟩
    push_cast at h0 h1
    constructor
    · push_cast; linear_combination h0
    · push_cast; linear_combination h1

/-! ### Disentanglement of the coupled spinor system -/

private theorem contDiffOn_sqrt_of_pos {U : Set ℝ} {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf_pos : ∀ y ∈ U, 0 < f y) (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (fun t ↦ √(f t)) U := by
  intro x hx
  have h1 : ContDiffAt ℝ n Real.sqrt (f x) := Real.contDiffAt_sqrt (hf_pos x hx).ne'
  exact h1.comp_contDiffWithinAt x (hf x hx)

private theorem contDiffOn_ofReal_comp {U : Set ℝ} {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (fun t ↦ (f t : ℂ)) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

private theorem contDiffOn_diracDPlus {U : Set ℝ} {E : ℝ} {m vf : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m U) (hvf : ContDiffOn ℝ 1 vf U) :
    ContDiffOn ℝ 1 (diracDPlus E m vf) U := by
  rw [diracDPlus_def]
  exact contDiffOn_const.add (hm.mul (hvf.pow 2))

private theorem hasDerivAt_sqrt_ofReal {U : Set ℝ} (hU : IsOpen U) {vf : ℝ → ℝ}
    (hvf_pos : ∀ y ∈ U, 0 < vf y) (hvf : ContDiffOn ℝ 1 vf U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun t ↦ (√(vf t) : ℂ)) ((deriv vf x / (2 * √(vf x)) : ℝ) : ℂ) x := by
  have hdvf : HasDerivAt vf (deriv vf x) x :=
    ((hvf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  exact (hdvf.sqrt (hvf_pos x hx).ne').ofReal_comp

private theorem deriv_sqrt_mul_apply {U : Set ℝ} (hU : IsOpen U) {vf : ℝ → ℝ}
    (hvf_pos : ∀ y ∈ U, 0 < vf y) (hvf : ContDiffOn ℝ 1 vf U) {ψp : ℝ → ℂ}
    (hψp : ContDiffOn ℝ 1 ψp U) {x : ℝ} (hx : x ∈ U) :
    deriv (fun s ↦ (√(vf s) : ℂ) * ψp s) x =
      ((deriv vf x / (2 * √(vf x)) : ℝ) : ℂ) * ψp x + (√(vf x) : ℂ) * deriv ψp x := by
  have h1 := hasDerivAt_sqrt_ofReal hU hvf_pos hvf hx
  have h2 : HasDerivAt ψp (deriv ψp x) x :=
    ((hψp.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  exact (h1.fun_mul h2).deriv

/-- Regularity of the reconstructed lower spinor component `diracLowerOfUpper`. -/
theorem contDiffOn_diracLowerOfUpper {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψp : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDp_ne : ∀ y ∈ U, diracDPlus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψp : ContDiffOn ℝ 2 ψp U) :
    ContDiffOn ℝ 1 (diracLowerOfUpper E vf m W ψp) U := by
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hψp1 : ContDiffOn ℝ 1 ψp U := hψp.of_le (by norm_num)
  have hsqrt2 : ContDiffOn ℝ 2 (fun t ↦ (√(vf t) : ℂ)) U :=
    contDiffOn_ofReal_comp (contDiffOn_sqrt_of_pos hvf_pos hvf)
  have hprod2 : ContDiffOn ℝ 2 (fun s ↦ (√(vf s) : ℂ) * ψp s) U := hsqrt2.mul hψp
  have hdprod1 : ContDiffOn ℝ 1 (deriv (fun s ↦ (√(vf s) : ℂ) * ψp s)) U :=
    hprod2.deriv_of_isOpen hU (by norm_num)
  have hDp1 : ContDiffOn ℝ 1 (diracDPlus E m vf) U := contDiffOn_diracDPlus hm hvf1
  have hDpinv : ContDiffOn ℝ 1 (fun t ↦ ((diracDPlus E m vf t)⁻¹ : ℂ)) U :=
    (contDiffOn_ofReal_comp hDp1).inv fun y hy ↦ Complex.ofReal_ne_zero.mpr (hDp_ne y hy)
  have hsqrt1 : ContDiffOn ℝ 1 (fun t ↦ (√(vf t) : ℂ)) U := hsqrt2.of_le (by norm_num)
  have hWc : ContDiffOn ℝ 1 (fun t ↦ (W t : ℂ)) U := contDiffOn_ofReal_comp hW
  rw [diracLowerOfUpper_def]
  exact hDpinv.mul (((contDiffOn_const.mul hsqrt1).mul hdprod1).add
    ((contDiffOn_const.mul hWc).mul hψp1))

/-- Exact operator identity showing that substituting `diracLowerOfUpper` into the upper Dirac
row yields `disentangledUpperOp`. -/
theorem dirac_disentangle_op_eq {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψp : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDp_ne : ∀ y ∈ U, diracDPlus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψp : ContDiffOn ℝ 2 ψp U) {x : ℝ} (hx : x ∈ U) :
    -Complex.I * (√(vf x) : ℂ) *
        deriv (fun t ↦ (√(vf t) : ℂ) * diracLowerOfUpper E vf m W ψp t) x -
      Complex.I * (W x : ℂ) * diracLowerOfUpper E vf m W ψp x =
      disentangledUpperOp E vf m W ψp x := by
  let Dp := diracDPlus E m vf
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hψp1 : ContDiffOn ℝ 1 ψp U := hψp.of_le (by norm_num)
  have hDp1 : ContDiffOn ℝ 1 Dp U := contDiffOn_diracDPlus hm hvf1
  have hvf_at := hvf.contDiffAt (hU.mem_nhds hx)
  have hψp_at := hψp.contDiffAt (hU.mem_nhds hx)
  have hdvf : HasDerivAt vf (deriv vf x) x := (hvf_at.differentiableAt (by norm_num)).hasDerivAt
  have hddvf : HasDerivAt (deriv vf) (deriv (deriv vf) x) x :=
    hvf_at.differentiableAt_deriv_two.hasDerivAt
  have hdψp : HasDerivAt ψp (deriv ψp x) x := (hψp_at.differentiableAt (by norm_num)).hasDerivAt
  have hddψp : HasDerivAt (deriv ψp) (deriv (deriv ψp) x) x :=
    hψp_at.differentiableAt_deriv_two.hasDerivAt
  have hdW : HasDerivAt W (deriv W x) x :=
    ((hW.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  have hdDp : HasDerivAt Dp (deriv Dp x) x :=
    ((hDp1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  have hDp_x : Dp x ≠ 0 := hDp_ne x hx
  have hvf_x : 0 < vf x := hvf_pos x hx
  have hsq_x : √(vf x) ≠ 0 := Real.sqrt_ne_zero'.mpr hvf_x
  have hDpinv_deriv : HasDerivAt (fun t ↦ (Dp t)⁻¹) (-(deriv Dp x / Dp x ^ 2)) x := by
    simpa only [neg_div] using hdDp.fun_inv hDp_x
  have hWdiv_deriv : HasDerivAt (fun t ↦ W t / Dp t)
      ((deriv W x * Dp x - W x * deriv Dp x) / Dp x ^ 2) x := hdW.fun_div hdDp hDp_x
  have hvf2div_deriv : HasDerivAt (fun t ↦ (vf t : ℂ) ^ 2 / (Dp t : ℂ))
      (((2 * vf x * deriv vf x * Dp x - vf x ^ 2 * deriv Dp x) / Dp x ^ 2 : ℝ) : ℂ) x := by
    have hsq : HasDerivAt (fun t ↦ vf t ^ 2) (2 * vf x * deriv vf x) x := by
      simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hdvf.fun_pow 2
    simpa [Complex.ofReal_div, Complex.ofReal_pow] using (hsq.fun_div hdDp hDp_x).ofReal_comp
  have hψm_eq : ∀ y ∈ U, diracLowerOfUpper E vf m W ψp y =
      Complex.I * (((Dp y)⁻¹ : ℂ) *
        (((W y - (1 / 2) * deriv vf y : ℝ) : ℂ) * ψp y - (vf y : ℂ) * deriv ψp y)) := by
    intro y hy
    have hvy : 0 < vf y := hvf_pos y hy
    have hsqy : √(vf y) ≠ 0 := Real.sqrt_ne_zero'.mpr hvy
    have hsq_sq : (√(vf y) : ℂ) * (√(vf y) : ℂ) = (vf y : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvy.le]
    have hsq_cancel : (√(vf y) : ℂ) * ((deriv vf y / (2 * √(vf y)) : ℝ) : ℂ) =
        (((1 / 2) * deriv vf y : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp [hsqy]
    rw [diracLowerOfUpper_apply, deriv_sqrt_mul_apply hU hvf_pos hvf1 hψp1 hy]
    change ((Dp y)⁻¹ : ℂ) *
        (-Complex.I * (√(vf y) : ℂ) *
            (((deriv vf y / (2 * √(vf y)) : ℝ) : ℂ) * ψp y + (√(vf y) : ℂ) * deriv ψp y) +
          Complex.I * (W y : ℂ) * ψp y) = _
    calc
      ((Dp y)⁻¹ : ℂ) *
          (-Complex.I * (√(vf y) : ℂ) *
              (((deriv vf y / (2 * √(vf y)) : ℝ) : ℂ) * ψp y + (√(vf y) : ℂ) * deriv ψp y) +
            Complex.I * (W y : ℂ) * ψp y)
        = Complex.I * (((Dp y)⁻¹ : ℂ) *
            (((W y : ℂ) - (√(vf y) : ℂ) * ((deriv vf y / (2 * √(vf y)) : ℝ) : ℂ)) * ψp y -
              ((√(vf y) : ℂ) * (√(vf y) : ℂ)) * deriv ψp y)) := by ring
      _ = _ := by rw [hsq_cancel, hsq_sq]; push_cast; ring
  have hev : (fun t ↦ (√(vf t) : ℂ) * diracLowerOfUpper E vf m W ψp t) =ᶠ[nhds x]
      fun t ↦ Complex.I *
        ((((√(vf t) * (W t - (1 / 2) * deriv vf t) / Dp t : ℝ) : ℂ) * ψp t) -
          (((√(vf t) * vf t / Dp t : ℝ) : ℂ) * deriv ψp t)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hψm_eq y hy]; push_cast; ring
  have hsqrt_x : HasDerivAt (fun t ↦ √(vf t)) (deriv vf x / (2 * √(vf x))) x :=
    hdvf.sqrt hvf_x.ne'
  have hcoef1_r : HasDerivAt (fun t ↦ √(vf t) * (W t - (1 / 2) * deriv vf t) / Dp t)
      (((deriv vf x / (2 * √(vf x)) * (W x - (1 / 2) * deriv vf x) +
          √(vf x) * (deriv W x - (1 / 2) * deriv (deriv vf) x)) * Dp x -
        (√(vf x) * (W x - (1 / 2) * deriv vf x)) * deriv Dp x) / Dp x ^ 2) x := by
    have hnum := hsqrt_x.fun_mul (hdW.sub (hddvf.const_mul (1 / 2)))
    exact hnum.fun_div hdDp hDp_x
  have hcoef2_r : HasDerivAt (fun t ↦ √(vf t) * vf t / Dp t)
      (((deriv vf x / (2 * √(vf x)) * vf x + √(vf x) * deriv vf x) * Dp x -
        (√(vf x) * vf x) * deriv Dp x) / Dp x ^ 2) x := by
    have hnum := hsqrt_x.fun_mul hdvf
    exact hnum.fun_div hdDp hDp_x
  have hfull_deriv :=
    ((hcoef1_r.ofReal_comp.fun_mul hdψp).fun_sub
      (hcoef2_r.ofReal_comp.fun_mul hddψp)).const_mul Complex.I
  rw [hev.deriv_eq, hfull_deriv.deriv, hψm_eq x hx, disentangledUpperOp_apply]
  change -Complex.I * (√(vf x) : ℂ) * _ - Complex.I * (W x : ℂ) * _ =
    -((vf x ^ 2 / Dp x : ℝ) : ℂ) * deriv (deriv ψp) x -
      (deriv (fun t ↦ vf t ^ 2 / Dp t) x : ℂ) * deriv ψp x +
      (((Dp x)⁻¹ *
          (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) +
          vf x * deriv (fun t ↦ W t / Dp t) x -
          (1 / 2) * vf x * deriv vf x * deriv (fun t ↦ (Dp t)⁻¹) x : ℝ) : ℂ) * ψp x
  rw [hDpinv_deriv.deriv, hWdiv_deriv.deriv, hvf2div_deriv.deriv]
  have hsq2 : (√(vf x) : ℂ) ^ 2 = (vf x : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hvf_x.le]
  have hDp_c : (Dp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDp_x
  have hsq_ne_c : (√(vf x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_x
  push_cast
  field_simp [hDp_c, hsq_ne_c]
  rw [hsq2, Complex.I_sq]
  ring

/-- Forward disentanglement: any solution `(ψp, ψm)` of the coupled first-order Dirac system
on an open set `U` satisfies the second-order upper-component equation. -/
theorem dirac_disentangle_upper {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψp ψm : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDp_ne : ∀ y ∈ U, diracDPlus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψp : ContDiffOn ℝ 2 ψp U)
    (hupper : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψm t) y -
        Complex.I * (W y : ℂ) * ψm y = (diracDMinus E m vf y : ℂ) * ψp y)
    (hlower : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψp t) y +
        Complex.I * (W y : ℂ) * ψp y = (diracDPlus E m vf y : ℂ) * ψm y)
    {x : ℝ} (hx : x ∈ U) :
    disentangledUpperOp E vf m W ψp x = (diracDMinus E m vf x : ℂ) * ψp x := by
  have hψm_eq : ∀ y ∈ U, ψm y = diracLowerOfUpper E vf m W ψp y := by
    intro y hy
    have hDp_c : (diracDPlus E m vf y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDp_ne y hy)
    rw [diracLowerOfUpper_apply, hlower y hy, ← mul_assoc, inv_mul_cancel₀ hDp_c, one_mul]
  have hev : (fun t ↦ (√(vf t) : ℂ) * ψm t) =ᶠ[nhds x]
      fun t ↦ (√(vf t) : ℂ) * diracLowerOfUpper E vf m W ψp t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hψm_eq y hy]
  rw [← dirac_disentangle_op_eq hU hvf_pos hDp_ne hvf hm hW hψp hx, ← hev.deriv_eq, ← hψm_eq x hx]
  exact hupper x hx

/-- Full equivalence on an open set `U` between existence of a $C^1$ lower spinor component
solving the PDM Dirac eigenvalue equation and the disentangled second-order equation for `ψp`. -/
theorem dirac_coupled_iff_disentangled {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψp : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDp_ne : ∀ y ∈ U, diracDPlus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψp : ContDiffOn ℝ 2 ψp U) :
    (∃ ψm : ℝ → ℂ, ContDiffOn ℝ 1 ψm U ∧
        ∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, ψm t]) y = (E : ℂ) • ![ψp y, ψm y]) ↔
      ∀ y ∈ U, disentangledUpperOp E vf m W ψp y = (diracDMinus E m vf y : ℂ) * ψp y := by
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hψp1 : ContDiffOn ℝ 1 ψp U := hψp.of_le (by norm_num)
  have hsqrt1 : ContDiffOn ℝ 1 (fun t ↦ (√(vf t) : ℂ)) U :=
    contDiffOn_ofReal_comp (contDiffOn_sqrt_of_pos hvf_pos hvf1)
  have mk_diff : ∀ {ψm : ℝ → ℂ}, ContDiffOn ℝ 1 ψm U → ∀ y ∈ U,
      DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ) • ![ψp t, ψm t]) y := by
    intro ψm hψm y hy
    have hs : DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ)) y :=
      (hsqrt1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    have hp : DifferentiableAt ℝ ψp y :=
      (hψp1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    have hm' : DifferentiableAt ℝ ψm y :=
      (hψm.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    have hvec : DifferentiableAt ℝ (fun t ↦ ![ψp t, ψm t]) y := by
      rw [differentiableAt_pi]
      intro i; fin_cases i
      · simpa using hp
      · simpa using hm'
    exact hs.smul hvec
  constructor
  · rintro ⟨ψm, hψm, heig⟩ y hy
    have hc : ∀ z ∈ U,
        (-Complex.I * (√(vf z) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψm t) z -
            Complex.I * (W z : ℂ) * ψm z = (diracDMinus E m vf z : ℂ) * ψp z) ∧
          (-Complex.I * (√(vf z) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψp t) z +
            Complex.I * (W z : ℂ) * ψp z = (diracDPlus E m vf z : ℂ) * ψm z) := by
      intro z hz
      have h := (diracHamPDM_eigeneq_iff_coupled (mk_diff hψm z hz)).mp (heig z hz)
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, diracDMinus_apply,
        diracDPlus_apply] using h
    exact dirac_disentangle_upper hU hvf_pos hDp_ne hvf hm hW hψp (fun z hz ↦ (hc z hz).1)
      (fun z hz ↦ (hc z hz).2) hy
  · intro hdis
    refine ⟨diracLowerOfUpper E vf m W ψp,
      contDiffOn_diracLowerOfUpper hU hvf_pos hDp_ne hvf hm hW hψp, ?_⟩
    intro y hy
    rw [diracHamPDM_eigeneq_iff_coupled
      (mk_diff (contDiffOn_diracLowerOfUpper hU hvf_pos hDp_ne hvf hm hW hψp) y hy)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [dirac_disentangle_op_eq hU hvf_pos hDp_ne hvf hm hW hψp hy, hdis y hy,
        diracDMinus_apply]
    · have hDp_c : (diracDPlus E m vf y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDp_ne y hy)
      rw [diracLowerOfUpper_apply, ← diracDPlus_apply E m vf y, ← mul_assoc,
        mul_inv_cancel₀ hDp_c, one_mul]

private theorem diracDPlus_neg_mass (E : ℝ) (m vf : ℝ → ℝ) :
    diracDPlus E (-m) vf = diracDMinus E m vf := by
  ext x
  simp only [diracDPlus_apply, diracDMinus_apply, Pi.neg_apply]
  ring

private theorem diracDMinus_neg_mass (E : ℝ) (m vf : ℝ → ℝ) :
    diracDMinus E (-m) vf = diracDPlus E m vf := by
  ext x
  simp only [diracDMinus_apply, diracDPlus_apply, Pi.neg_apply]
  ring

private theorem diracUpperOfLower_eq_diracLowerOfUpper (E : ℝ) (vf m W : ℝ → ℝ)
    (ψm : ℝ → ℂ) :
    diracUpperOfLower E vf m W ψm = diracLowerOfUpper E vf (-m) (-W) ψm := by
  ext x
  simp only [diracUpperOfLower_apply, diracLowerOfUpper_apply, diracDPlus_neg_mass,
    Pi.neg_apply, Complex.ofReal_neg]
  ring

private theorem disentangledLowerOp_eq_disentangledUpperOp (E : ℝ) (vf m W : ℝ → ℝ)
    (ψm : ℝ → ℂ) (x : ℝ) :
    disentangledLowerOp E vf m W ψm x = disentangledUpperOp E vf (-m) (-W) ψm x := by
  rw [disentangledLowerOp_apply, disentangledUpperOp_apply, diracDPlus_neg_mass]
  simp only [Pi.neg_apply, neg_sq, neg_div]
  have hWderiv : deriv (fun t ↦ -(W t / diracDMinus E m vf t)) x =
      -deriv (fun t ↦ W t / diracDMinus E m vf t) x := by
    change deriv (-(fun t ↦ W t / diracDMinus E m vf t)) x = _
    exact deriv.neg
  rw [hWderiv]
  push_cast
  ring

/-- Regularity of the reconstructed upper spinor component `diracUpperOfLower`. -/
theorem contDiffOn_diracUpperOfLower {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψm : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDm_ne : ∀ y ∈ U, diracDMinus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψm : ContDiffOn ℝ 2 ψm U) :
    ContDiffOn ℝ 1 (diracUpperOfLower E vf m W ψm) U := by
  rw [diracUpperOfLower_eq_diracLowerOfUpper]
  have hDp_ne : ∀ y ∈ U, diracDPlus E (-m) vf y ≠ 0 := by
    intro y hy; rw [diracDPlus_neg_mass]; exact hDm_ne y hy
  exact contDiffOn_diracLowerOfUpper hU hvf_pos hDp_ne hvf hm.neg hW.neg hψm

/-- Exact operator identity showing that substituting `diracUpperOfLower` into the lower Dirac
row yields `disentangledLowerOp`. -/
theorem dirac_disentangle_lower_op_eq {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψm : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDm_ne : ∀ y ∈ U, diracDMinus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψm : ContDiffOn ℝ 2 ψm U) {x : ℝ} (hx : x ∈ U) :
    -Complex.I * (√(vf x) : ℂ) *
        deriv (fun t ↦ (√(vf t) : ℂ) * diracUpperOfLower E vf m W ψm t) x +
      Complex.I * (W x : ℂ) * diracUpperOfLower E vf m W ψm x =
      disentangledLowerOp E vf m W ψm x := by
  rw [diracUpperOfLower_eq_diracLowerOfUpper, disentangledLowerOp_eq_disentangledUpperOp]
  have hDp_ne : ∀ y ∈ U, diracDPlus E (-m) vf y ≠ 0 := by
    intro y hy; rw [diracDPlus_neg_mass]; exact hDm_ne y hy
  have h := dirac_disentangle_op_eq hU hvf_pos hDp_ne hvf hm.neg
    (show ContDiffOn ℝ 1 (-W) U from hW.neg) hψm hx
  rw [Pi.neg_apply, Complex.ofReal_neg] at h
  linear_combination h

/-- Forward disentanglement: any solution `(ψp, ψm)` of the coupled first-order Dirac system
on an open set `U` satisfies the second-order lower-component equation. -/
theorem dirac_disentangle_lower {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψp ψm : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDm_ne : ∀ y ∈ U, diracDMinus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψm : ContDiffOn ℝ 2 ψm U)
    (hupper : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψm t) y -
        Complex.I * (W y : ℂ) * ψm y = (diracDMinus E m vf y : ℂ) * ψp y)
    (hlower : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψp t) y +
        Complex.I * (W y : ℂ) * ψp y = (diracDPlus E m vf y : ℂ) * ψm y)
    {x : ℝ} (hx : x ∈ U) :
    disentangledLowerOp E vf m W ψm x = (diracDPlus E m vf x : ℂ) * ψm x := by
  rw [disentangledLowerOp_eq_disentangledUpperOp, ← diracDMinus_neg_mass]
  have hDp_ne : ∀ y ∈ U, diracDPlus E (-m) vf y ≠ 0 := by
    intro y hy; rw [diracDPlus_neg_mass]; exact hDm_ne y hy
  have hupper' : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψp t) y -
        Complex.I * ((-W) y : ℂ) * ψp y = (diracDMinus E (-m) vf y : ℂ) * ψm y := by
    intro y hy
    rw [diracDMinus_neg_mass]
    simpa only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, neg_mul, sub_neg_eq_add] using
      hlower y hy
  have hlower' : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψm t) y +
        Complex.I * ((-W) y : ℂ) * ψm y = (diracDPlus E (-m) vf y : ℂ) * ψp y := by
    intro y hy
    rw [diracDPlus_neg_mass]
    simpa only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, neg_mul, ← sub_eq_add_neg] using
      hupper y hy
  exact dirac_disentangle_upper hU hvf_pos hDp_ne hvf hm.neg hW.neg hψm hupper' hlower' hx

/-- Full equivalence on an open set `U` between existence of a $C^1$ upper spinor component
solving the PDM Dirac eigenvalue equation and the disentangled second-order equation for `ψm`. -/
theorem dirac_coupled_iff_disentangled_lower {U : Set ℝ} (hU : IsOpen U) {E : ℝ} {vf m W : ℝ → ℝ}
    {ψm : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hDm_ne : ∀ y ∈ U, diracDMinus E m vf y ≠ 0)
    (hvf : ContDiffOn ℝ 2 vf U) (hm : ContDiffOn ℝ 1 m U) (hW : ContDiffOn ℝ 1 W U)
    (hψm : ContDiffOn ℝ 2 ψm U) :
    (∃ ψp : ℝ → ℂ, ContDiffOn ℝ 1 ψp U ∧
        ∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, ψm t]) y = (E : ℂ) • ![ψp y, ψm y]) ↔
      ∀ y ∈ U, disentangledLowerOp E vf m W ψm y = (diracDPlus E m vf y : ℂ) * ψm y := by
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hψm1 : ContDiffOn ℝ 1 ψm U := hψm.of_le (by norm_num)
  have hsqrt1 : ContDiffOn ℝ 1 (fun t ↦ (√(vf t) : ℂ)) U :=
    contDiffOn_ofReal_comp (contDiffOn_sqrt_of_pos hvf_pos hvf1)
  have hDp_ne : ∀ y ∈ U, diracDPlus E (-m) vf y ≠ 0 := by
    intro y hy; rw [diracDPlus_neg_mass]; exact hDm_ne y hy
  have hswap : ∀ {ψp : ℝ → ℂ}, ContDiffOn ℝ 1 ψp U →
      ((∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, ψm t]) y = (E : ℂ) • ![ψp y, ψm y]) ↔
        ∀ y ∈ U, diracHamPDM vf (-m) (-W) (fun t ↦ ![ψm t, ψp t]) y =
          (E : ℂ) • ![ψm y, ψp y]) := by
    intro ψp hψp
    have mk_diff : ∀ {a b : ℝ → ℂ}, ContDiffOn ℝ 1 a U → ContDiffOn ℝ 1 b U → ∀ y ∈ U,
        DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ) • ![a t, b t]) y := by
      intro a b ha hb y hy
      have hs : DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ)) y :=
        (hsqrt1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
      have ha' : DifferentiableAt ℝ a y :=
        (ha.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
      have hb' : DifferentiableAt ℝ b y :=
        (hb.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
      have hvec : DifferentiableAt ℝ (fun t ↦ ![a t, b t]) y := by
        rw [differentiableAt_pi]
        intro i; fin_cases i
        · simpa using ha'
        · simpa using hb'
      exact hs.smul hvec
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have hc := (diracHamPDM_eigeneq_iff_coupled (mk_diff hψp hψm1 y hy)).mp (h y hy)
      rw [diracHamPDM_eigeneq_iff_coupled (mk_diff hψm1 hψp y hy)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Complex.ofReal_neg,
        neg_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hc ⊢
      exact ⟨hc.2, hc.1⟩
    · have hc := (diracHamPDM_eigeneq_iff_coupled (mk_diff hψm1 hψp y hy)).mp (h y hy)
      rw [diracHamPDM_eigeneq_iff_coupled (mk_diff hψp hψm1 y hy)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Complex.ofReal_neg,
        neg_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hc ⊢
      exact ⟨hc.2, hc.1⟩
  have hiff := dirac_coupled_iff_disentangled hU hvf_pos hDp_ne hvf hm.neg hW.neg hψm
  calc
    (∃ ψp : ℝ → ℂ, ContDiffOn ℝ 1 ψp U ∧
        ∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, ψm t]) y = (E : ℂ) • ![ψp y, ψm y])
      ↔ ∃ ψp : ℝ → ℂ, ContDiffOn ℝ 1 ψp U ∧
          ∀ y ∈ U, diracHamPDM vf (-m) (-W) (fun t ↦ ![ψm t, ψp t]) y =
            (E : ℂ) • ![ψm y, ψp y] := by
        constructor
        · rintro ⟨ψp, hψp, h⟩; exact ⟨ψp, hψp, (hswap hψp).mp h⟩
        · rintro ⟨ψp, hψp, h⟩; exact ⟨ψp, hψp, (hswap hψp).mpr h⟩
    _ ↔ ∀ y ∈ U, disentangledUpperOp E vf (-m) (-W) ψm y =
          (diracDMinus E (-m) vf y : ℂ) * ψm y := hiff
    _ ↔ ∀ y ∈ U, disentangledLowerOp E vf m W ψm y = (diracDPlus E m vf y : ℂ) * ψm y := by
        simp only [disentangledLowerOp_eq_disentangledUpperOp, diracDMinus_neg_mass]

/-! ### Mustafa's constancy condition, mass-LFV relation, and Riccati projection -/

/-- Under Mustafa's constancy condition `m(y) v_f(y)^2 = A` on an open set `U` with `E + A ≠ 0`,
the disentangled upper-component equation simplifies to the uncoupled PDM Dirac equation. -/
theorem disentangledUpperOp_of_mustafa {U : Set ℝ} (hU : IsOpen U) {E A : ℝ}
    {vf m W : ℝ → ℝ} {ψp : ℝ → ℂ} (hvf : ContDiffOn ℝ 1 vf U) (hψp : ContDiffOn ℝ 2 ψp U)
    (hA : ∀ y ∈ U, m y * vf y ^ 2 = A) (hEA : E + A ≠ 0) {x : ℝ} (hx : x ∈ U) :
    disentangledUpperOp E vf m W ψp x = (diracDMinus E m vf x : ℂ) * ψp x ↔
      -deriv (fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) * deriv ψp t) x +
        ((W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x +
            vf x * deriv W x : ℝ) : ℂ) * ψp x =
        ((E ^ 2 - A ^ 2 : ℝ) : ℂ) * ψp x := by
  have hDp_ev : diracDPlus E m vf =ᶠ[nhds x] fun _ ↦ E + A := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [diracDPlus_apply, hA y hy]
  have hDp_x : diracDPlus E m vf x = E + A := by rw [diracDPlus_apply, hA x hx]
  have hDm_x : diracDMinus E m vf x = E - A := by rw [diracDMinus_apply, hA x hx]
  have hd_inv : deriv (fun t ↦ (diracDPlus E m vf t)⁻¹) x = 0 := by
    have hev : (fun t ↦ (diracDPlus E m vf t)⁻¹) =ᶠ[nhds x] fun _ ↦ (E + A)⁻¹ :=
      hDp_ev.mono fun y hy ↦ by simp only [hy]
    rw [hev.deriv_eq, deriv_const]
  have hd_Wdiv : deriv (fun t ↦ W t / diracDPlus E m vf t) x = deriv W x / (E + A) := by
    have hev : (fun t ↦ W t / diracDPlus E m vf t) =ᶠ[nhds x] fun t ↦ W t / (E + A) :=
      hDp_ev.mono fun y hy ↦ by simp only [hy]
    rw [hev.deriv_eq, deriv_div_const]
  have hdvf2 : HasDerivAt (fun t ↦ ((vf t ^ 2 : ℝ) : ℂ))
      ((deriv (fun t ↦ vf t ^ 2) x : ℝ) : ℂ) x := by
    have hd : DifferentiableAt ℝ (fun t ↦ vf t ^ 2) x :=
      ((hvf.pow 2).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    exact hd.hasDerivAt.ofReal_comp
  have hd_vf2div : deriv (fun t ↦ (vf t : ℂ) ^ 2 / (diracDPlus E m vf t : ℂ)) x =
      ((deriv (fun t ↦ vf t ^ 2) x / (E + A) : ℝ) : ℂ) := by
    have hev : (fun t ↦ (vf t : ℂ) ^ 2 / (diracDPlus E m vf t : ℂ)) =ᶠ[nhds x]
        fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) / ((E + A : ℝ) : ℂ) :=
      hDp_ev.mono fun y hy ↦ by simp only [hy, Complex.ofReal_pow]
    rw [hev.deriv_eq, (hdvf2.div_const ((E + A : ℝ) : ℂ)).deriv, Complex.ofReal_div]
  have hddψp : HasDerivAt (deriv ψp) (deriv (deriv ψp) x) x :=
    (hψp.contDiffAt (hU.mem_nhds hx)).differentiableAt_deriv_two.hasDerivAt
  have hprod_deriv : deriv (fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) * deriv ψp t) x =
      ((deriv (fun t ↦ vf t ^ 2) x : ℝ) : ℂ) * deriv ψp x +
        ((vf x ^ 2 : ℝ) : ℂ) * deriv (deriv ψp) x :=
    (hdvf2.fun_mul hddψp).deriv
  have hEA_c : ((E + A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEA
  rw [disentangledUpperOp_apply, hDp_x, hDm_x, hd_inv, hd_Wdiv, hd_vf2div, hprod_deriv]
  calc
    _ ↔ ((E + A : ℝ) : ℂ) * _ = ((E + A : ℝ) : ℂ) * (((E - A : ℝ) : ℂ) * ψp x) :=
      (mul_right_inj' hEA_c).symm
    _ ↔ _ := by
      have hlhs :
          ((E + A : ℝ) : ℂ) *
            (-((vf x ^ 2 / (E + A) : ℝ) : ℂ) * deriv (deriv ψp) x -
              ((deriv (fun t ↦ vf t ^ 2) x / (E + A) : ℝ) : ℂ) * deriv ψp x +
              (((E + A)⁻¹ *
                  (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) +
                  vf x * (deriv W x / (E + A)) - (1 / 2) * vf x * deriv vf x * 0 : ℝ) : ℂ) *
                ψp x) =
            -(((deriv (fun t ↦ vf t ^ 2) x : ℝ) : ℂ) * deriv ψp x +
                ((vf x ^ 2 : ℝ) : ℂ) * deriv (deriv ψp) x) +
              ((W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x +
                  vf x * deriv W x : ℝ) : ℂ) * ψp x := by
        push_cast at hEA_c ⊢
        field_simp [hEA_c]
        ring
      have hrhs :
          ((E + A : ℝ) : ℂ) * (((E - A : ℝ) : ℂ) * ψp x) = ((E ^ 2 - A ^ 2 : ℝ) : ℂ) * ψp x := by
        push_cast; ring
      rw [hlhs, hrhs]

/-- Under Mustafa's constancy condition `m(y) v_f(y)^2 = A` on an open set `U` with `E - A ≠ 0`,
the disentangled lower-component equation simplifies to the uncoupled PDM Dirac equation. -/
theorem disentangledLowerOp_of_mustafa {U : Set ℝ} (hU : IsOpen U) {E A : ℝ}
    {vf m W : ℝ → ℝ} {ψm : ℝ → ℂ} (hvf : ContDiffOn ℝ 1 vf U) (hψm : ContDiffOn ℝ 2 ψm U)
    (hA : ∀ y ∈ U, m y * vf y ^ 2 = A) (hEA : E - A ≠ 0) {x : ℝ} (hx : x ∈ U) :
    disentangledLowerOp E vf m W ψm x = (diracDPlus E m vf x : ℂ) * ψm x ↔
      -deriv (fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) * deriv ψm t) x +
        ((W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x -
            vf x * deriv W x : ℝ) : ℂ) * ψm x =
        ((E ^ 2 - A ^ 2 : ℝ) : ℂ) * ψm x := by
  rw [disentangledLowerOp_eq_disentangledUpperOp, ← diracDMinus_neg_mass]
  have hA' : ∀ y ∈ U, (-m) y * vf y ^ 2 = -A := fun y hy ↦ by
    simp only [Pi.neg_apply, neg_mul, hA y hy]
  have hEA' : E + -A ≠ 0 := by simpa only [← sub_eq_add_neg] using hEA
  have h := disentangledUpperOp_of_mustafa (W := -W) hU hvf hψm hA' hEA' hx
  have hWd : deriv (-W) x = -deriv W x := deriv.neg
  simpa only [Pi.neg_apply, neg_sq, hWd, mul_neg, ← sub_eq_add_neg] using h

/-- For constant unit Fermi velocity `v_f = 1` and constant mass `m = A` with `E + A ≠ 0`,
the disentangled upper-component equation simplifies to
`-ψp'' + (W^2 + W') ψp = (E^2 - A^2) ψp`. -/
theorem disentangledUpperOp_const_vf {E A : ℝ} (W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ)
    (hEA : E + A ≠ 0) :
    disentangledUpperOp E (fun _ ↦ 1) (fun _ ↦ A) W ψp x =
        (diracDMinus E (fun _ ↦ A) (fun _ ↦ 1) x : ℂ) * ψp x ↔
      -deriv (deriv ψp) x + ((W x ^ 2 + deriv W x : ℝ) : ℂ) * ψp x =
        ((E ^ 2 - A ^ 2 : ℝ) : ℂ) * ψp x := by
  have hDp : diracDPlus E (fun _ ↦ A) (fun _ ↦ 1) = fun _ ↦ E + A := by
    ext t; simp only [diracDPlus_apply, one_pow, mul_one]
  have hDm : diracDMinus E (fun _ ↦ A) (fun _ ↦ 1) x = E - A := by
    simp only [diracDMinus_apply, one_pow, mul_one]
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := deriv_const x (1 : ℝ)
  have hdd1 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) x = 0 := by
    rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) from funext fun t ↦ deriv_const t 1,
      deriv_const]
  have hEA_c : ((E + A : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEA
  rw [disentangledUpperOp_apply, hDp, hDm, hd1, hdd1]
  simp only [deriv_const, deriv_div_const]
  calc
    _ ↔ ((E + A : ℝ) : ℂ) * _ = ((E + A : ℝ) : ℂ) * (((E - A : ℝ) : ℂ) * ψp x) :=
      (mul_right_inj' hEA_c).symm
    _ ↔ _ := by
      have hlhs :
          ((E + A : ℝ) : ℂ) *
            (-((1 ^ 2 / (E + A) : ℝ) : ℂ) * deriv (deriv ψp) x - (0 : ℂ) * deriv ψp x +
              (((E + A)⁻¹ * (W x ^ 2 - 1 / 4 * 0 ^ 2 - 1 / 2 * 1 * 0) +
                  1 * (deriv W x / (E + A)) - 1 / 2 * 1 * 0 * 0 : ℝ) : ℂ) * ψp x) =
            -deriv (deriv ψp) x + ((W x ^ 2 + deriv W x : ℝ) : ℂ) * ψp x := by
        push_cast at hEA_c ⊢
        field_simp [hEA_c]
        ring
      have hrhs :
          ((E + A : ℝ) : ℂ) * (((E - A : ℝ) : ℂ) * ψp x) = ((E ^ 2 - A ^ 2 : ℝ) : ℂ) * ψp x := by
        push_cast; ring
      rw [hlhs, hrhs]

/-- Mass-LFV derivative identity: when `M(y) = (v_f(y)^2)⁻¹` on an open set `U`, the mass
derivative term from the $\mathrm{so}(2, 1)$ Liouville transformation equals the LFV derivative
term from the disentangled Dirac equation. -/
theorem mass_deriv_combo_eq_lfv {U : Set ℝ} (hU : IsOpen U) {vf M : ℝ → ℝ}
    (hvf_pos : ∀ y ∈ U, 0 < vf y) (hvf : ContDiffOn ℝ 2 vf U)
    (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv M) x / (4 * M x ^ 2) - 7 * deriv M x ^ 2 / (16 * M x ^ 3) =
      -(1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x := by
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hvf_at := hvf.contDiffAt (hU.mem_nhds hx)
  have hdvf : HasDerivAt vf (deriv vf x) x := (hvf_at.differentiableAt (by norm_num)).hasDerivAt
  have hddvf : HasDerivAt (deriv vf) (deriv (deriv vf) x) x :=
    hvf_at.differentiableAt_deriv_two.hasDerivAt
  have hM_deriv_on : ∀ y ∈ U, deriv M y = -2 * deriv vf y / vf y ^ 3 := by
    intro y hy
    have hvy : vf y ≠ 0 := (hvf_pos y hy).ne'
    have hev : M =ᶠ[nhds y] fun t ↦ (vf t ^ 2)⁻¹ := by
      filter_upwards [hU.mem_nhds hy] with t ht
      exact hM t ht
    have hdvfy : HasDerivAt vf (deriv vf y) y :=
      ((hvf1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
    have hsq : HasDerivAt (fun t ↦ vf t ^ 2) (2 * vf y * deriv vf y) y := by
      simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hdvfy.fun_pow 2
    have hinv := hsq.fun_inv (pow_ne_zero 2 hvy)
    rw [hev.deriv_eq, hinv.deriv]
    field_simp [hvy]
  have hdM_x : deriv M x = -2 * deriv vf x / vf x ^ 3 := hM_deriv_on x hx
  have hddM_x : deriv (deriv M) x =
      (-2 * deriv (deriv vf) x * vf x + 6 * deriv vf x ^ 2) / vf x ^ 4 := by
    have hvx : vf x ≠ 0 := (hvf_pos x hx).ne'
    have hev : deriv M =ᶠ[nhds x] fun t ↦ -2 * deriv vf t / vf t ^ 3 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hM_deriv_on y hy
    have hnum : HasDerivAt (fun t ↦ -2 * deriv vf t) (-2 * deriv (deriv vf) x) x :=
      hddvf.const_mul (-2)
    have hden : HasDerivAt (fun t ↦ vf t ^ 3) (3 * vf x ^ 2 * deriv vf x) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdvf.fun_pow 3
    have hdiv := hnum.fun_div hden (pow_ne_zero 3 hvx)
    rw [hev.deriv_eq, hdiv.deriv]
    field_simp [hvx]; ring
  have hvx : vf x ≠ 0 := (hvf_pos x hx).ne'
  rw [hM x hx, hdM_x, hddM_x]
  field_simp [hvx]
  ring

/-- Under `M(x) = (v_f(x)^2)⁻¹` and `0 < v_f(x)`, the Liouville prefactor `M(x)^{1/4}` equals
`v_f(x)^{-1/2}`. -/
theorem mass_rpow_quarter_eq_lfv {vf M : ℝ → ℝ} {x : ℝ} (hvf_pos : 0 < vf x)
    (hM : M x = (vf x ^ 2)⁻¹) :
    M x ^ (1 / 4 : ℝ) = vf x ^ (-(1 / 2 : ℝ)) := by
  rw [hM, Real.inv_rpow (sq_nonneg (vf x)), show vf x ^ 2 = vf x ^ (2 : ℝ) by norm_cast,
    ← Real.rpow_mul hvf_pos.le, ← Real.rpow_neg hvf_pos.le]
  congr 1; norm_num

private theorem contDiffOn_mass_of_lfv {U : Set ℝ} {vf M : ℝ → ℝ}
    (hvf_pos : ∀ y ∈ U, 0 < vf y) (hvf : ContDiffOn ℝ 2 vf U)
    (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹) :
    ContDiffOn ℝ 2 M U := by
  have hinv : ContDiffOn ℝ 2 (fun t ↦ (vf t ^ 2)⁻¹) U :=
    (hvf.pow 2).inv fun y hy ↦ pow_ne_zero 2 (hvf_pos y hy).ne'
  exact hinv.congr fun y hy ↦ hM y hy

private theorem contDiffOn_rpow_of_pos {U : Set ℝ} {M : ℝ → ℝ}
    (hM_pos : ∀ y ∈ U, 0 < M y) (hM : ContDiffOn ℝ 2 M U) (p : ℝ) :
    ContDiffOn ℝ 2 (fun t ↦ M t ^ p) U := by
  intro x hx
  have h1 : ContDiffAt ℝ 2 (fun z : ℝ ↦ z ^ p) (M x) :=
    Real.contDiffAt_rpow_const (Or.inl (hM_pos x hx).ne')
  exact h1.comp_contDiffWithinAt x (hM x hx)

/-- Pointwise equivalence between the uncoupled Mustafa-Dirac equation for
`ψp(t) = M(t)^{1/4} χ(t)` and the inverse-square-root PDM Schr\"odinger equation for `χ` under
the mass-LFV relation and Riccati projection. -/
theorem mustafaEq_iff_soInvSqrtSchrodinger {U : Set ℝ} (hU : IsOpen U) {E A k : ℝ}
    {vf M W Vs : ℝ → ℝ} {χ : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y)
    (hvf : ContDiffOn ℝ 2 vf U) (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹)
    (hE : E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2) (hRic : riccatiPotentialEq vf W Vs U)
    (hχ : ContDiffOn ℝ 2 χ U) {x : ℝ} (hx : x ∈ U) :
    let ψp : ℝ → ℂ := fun t ↦ ((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t;
    -deriv (fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) * deriv ψp t) x +
        ((W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x +
            vf x * deriv W x : ℝ) : ℂ) * ψp x =
        ((E ^ 2 - A ^ 2 : ℝ) : ℂ) * ψp x ↔
      soInvSqrtSchrodingerOp M Vs χ x = (soEnergy k : ℂ) * χ x := by
  intro ψp
  have hM_pos : ∀ y ∈ U, 0 < M y := fun y hy ↦ by
    rw [hM y hy]; exact inv_pos.mpr (sq_pos_of_pos (hvf_pos y hy))
  have hM2 : ContDiffOn ℝ 2 M U := contDiffOn_mass_of_lfv hvf_pos hvf hM
  have hψp2 : ContDiffOn ℝ 2 ψp U :=
    (contDiffOn_ofReal_comp (contDiffOn_rpow_of_pos hM_pos hM2 (1 / 4 : ℝ))).mul hχ
  have hcancel : ∀ y ∈ U, ((M y ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψp y = χ y := by
    intro y hy
    simp only [ψp, ← mul_assoc, ← Complex.ofReal_mul]
    rw [← Real.rpow_add (hM_pos y hy), neg_add_cancel, Real.rpow_zero]
    simp
  have hchi_eq :
      soInvSqrtSchrodingerOp M Vs (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψp t) x =
        soInvSqrtSchrodingerOp M Vs χ x := by
    have hev : (fun t ↦ ((M t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψp t) =ᶠ[nhds x] χ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hcancel y hy
    have hd_ev :
        (fun t ↦ (√(M t) : ℂ)⁻¹ *
            deriv (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψp s) t) =ᶠ[nhds x]
          fun t ↦ (√(M t) : ℂ)⁻¹ * deriv χ t := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hevy : (fun s ↦ ((M s ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ψp s) =ᶠ[nhds y] χ := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact hcancel z hz
      rw [hevy.deriv_eq]
    rw [soInvSqrtSchrodingerOp_apply, soInvSqrtSchrodingerOp_apply, hd_ev.deriv_eq, hcancel x hx]
  have hliouv := soLiouville_equiv hU (Vs := Vs) hM_pos hM2 hψp2 (soEnergy k) hx
  rw [hchi_eq, hcancel x hx] at hliouv
  rw [hliouv, pdmSchrodingerOp_apply]
  have hkin : deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψp t) x =
      deriv (fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) * deriv ψp t) x := by
    have hev : (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψp t) =ᶠ[nhds x]
        fun t ↦ ((vf t ^ 2 : ℝ) : ℂ) * deriv ψp t := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hM y hy, Complex.ofReal_inv, inv_inv]
    exact hev.deriv_eq
  have hpot : deriv (deriv M) x / (4 * M x ^ 2) - 7 * deriv M x ^ 2 / (16 * M x ^ 3) + Vs x =
      W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x +
        vf x * deriv W x := by
    rw [mass_deriv_combo_eq_lfv hU hvf_pos hvf hM hx,
      ← (riccatiPotentialEq_iff _ _ _ _).mp hRic x hx]
    ring
  have hEn : E ^ 2 - A ^ 2 = soEnergy k := by
    rw [soEnergy_apply, hE]; ring
  rw [hkin, hpot, hEn]

/-- Main Dirac-to-$\mathrm{so}(2, 1)$ correspondence on an open set `U`: under Mustafa's
constancy condition `m(y) v_f(y)^2 = A`, the mass-LFV relation `M(y) = (v_f(y)^2)⁻¹`, the
energy relation `E^2 = A^2 - (k - 1/2)^2`, and the Riccati projection for `W`, the function
`ψp(t) = M(t)^{1/4} χ(t)` extends to a PDM Dirac eigenspinor with $C^1$ lower component on `U`
if and only if `χ` solves the $\mathrm{so}(2, 1)$ PDM Schr\"odinger equation with potential
`soPotential M F G s` and energy `soEnergy k`. -/
theorem dirac_to_so21_correspondence {U : Set ℝ} (hU : IsOpen U) {E A k s : ℝ}
    {vf m M W F G : ℝ → ℝ} {χ : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y)
    (hvf : ContDiffOn ℝ 2 vf U) (hW : ContDiffOn ℝ 1 W U)
    (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹) (hA : ∀ y ∈ U, m y * vf y ^ 2 = A)
    (hEA : E + A ≠ 0) (hE : E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2)
    (hRic : riccatiPotentialEq vf W (soPotential M F G s) U) (hχ : ContDiffOn ℝ 2 χ U) :
    let ψp : ℝ → ℂ := fun t ↦ ((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t
    (∃ ψm : ℝ → ℂ, ContDiffOn ℝ 1 ψm U ∧
        ∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, ψm t]) y = (E : ℂ) • ![ψp y, ψm y]) ↔
      ∀ y ∈ U, soInvSqrtSchrodingerOp M (soPotential M F G s) χ y = (soEnergy k : ℂ) * χ y := by
  intro ψp
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hM_pos : ∀ y ∈ U, 0 < M y := fun y hy ↦ by
    rw [hM y hy]; exact inv_pos.mpr (sq_pos_of_pos (hvf_pos y hy))
  have hM2 : ContDiffOn ℝ 2 M U := contDiffOn_mass_of_lfv hvf_pos hvf hM
  have hm1 : ContDiffOn ℝ 1 m U := by
    have hconst : ContDiffOn ℝ 1 (fun t ↦ A / vf t ^ 2) U :=
      contDiffOn_const.div (hvf1.pow 2) fun y hy ↦ pow_ne_zero 2 (hvf_pos y hy).ne'
    exact hconst.congr fun y hy ↦ by
      have hsq : vf y ^ 2 ≠ 0 := pow_ne_zero 2 (hvf_pos y hy).ne'
      exact eq_div_of_mul_eq hsq (hA y hy)
  have hDp_ne : ∀ y ∈ U, diracDPlus E m vf y ≠ 0 := fun y hy ↦ by
    rw [diracDPlus_apply, hA y hy]; exact hEA
  have hψp2 : ContDiffOn ℝ 2 ψp U :=
    (contDiffOn_ofReal_comp (contDiffOn_rpow_of_pos hM_pos hM2 (1 / 4 : ℝ))).mul hχ
  rw [dirac_coupled_iff_disentangled hU hvf_pos hDp_ne hvf hm1 hW hψp2]
  constructor
  · intro h y hy
    have h1 := (disentangledUpperOp_of_mustafa hU hvf1 hψp2 hA hEA hy).mp (h y hy)
    exact (mustafaEq_iff_soInvSqrtSchrodinger hU hvf_pos hvf hM hE hRic hχ hy).mp h1
  · intro h y hy
    have h1 := (mustafaEq_iff_soInvSqrtSchrodinger hU hvf_pos hvf hM hE hRic hχ hy).mpr (h y hy)
    exact (disentangledUpperOp_of_mustafa hU hvf1 hψp2 hA hEA hy).mpr h1

/-! ### Real-energy bound and threshold (`k = 1/2`, `E = A`) zero-mode spinor -/

/-- Real-energy criterion: `A^2 - (k - 1/2)^2 ≥ 0` if and only if `|k - 1/2| ≤ |A|`. -/
theorem real_energy_bound_iff (A k : ℝ) :
    0 ≤ A ^ 2 - (k - 1 / 2) ^ 2 ↔ |k - 1 / 2| ≤ |A| := by
  rw [sub_nonneg, ← sq_abs (k - 1 / 2), ← sq_abs A,
    sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]

/-- Existence of a real Dirac energy `E` satisfying `E^2 = A^2 - (k - 1/2)^2` is equivalent to
`|k - 1/2| ≤ |A|`. -/
theorem exists_real_dirac_energy_iff (A k : ℝ) :
    (∃ E : ℝ, E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2) ↔ |k - 1 / 2| ≤ |A| := by
  rw [← real_energy_bound_iff]
  constructor
  · rintro ⟨E, hE⟩; rw [← hE]; exact sq_nonneg E
  · intro h; exact ⟨√(A ^ 2 - (k - 1 / 2) ^ 2), Real.sq_sqrt h⟩

/-- When Mustafa's constant is `A = 1`, the energy relation `E^2 = A^2 - (k - 1/2)^2` restricts
squared energies to `E^2 ≤ 1`. -/
theorem dirac_energy_sq_le_one_of_mustafa_one {A E k : ℝ} (hA : A = 1)
    (hE : E ^ 2 = A ^ 2 - (k - 1 / 2) ^ 2) : E ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (k - 1 / 2)]

/-- Characterization of upper-component threshold eigenspinors `![ψp, 0]` at energy `E = A` under
Mustafa's constancy condition `m(y) v_f(y)^2 = A`. -/
theorem dirac_threshold_spinor_iff {U : Set ℝ} (hU : IsOpen U) {A : ℝ} {vf m W : ℝ → ℝ}
    {ψp : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y) (hvf : ContDiffOn ℝ 1 vf U)
    (hψp : ContDiffOn ℝ 1 ψp U) (hA : ∀ y ∈ U, m y * vf y ^ 2 = A) :
    (∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, 0]) y = (A : ℂ) • ![ψp y, 0]) ↔
      ∀ y ∈ U,
        -Complex.I * (√(vf y) : ℂ) * deriv (fun t ↦ (√(vf t) : ℂ) * ψp t) y +
          Complex.I * (W y : ℂ) * ψp y = 0 := by
  have hsqrt1 : ContDiffOn ℝ 1 (fun t ↦ (√(vf t) : ℂ)) U :=
    contDiffOn_ofReal_comp (contDiffOn_sqrt_of_pos hvf_pos hvf)
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ) • ![ψp t, 0]) y := by
    intro y hy
    have hs : DifferentiableAt ℝ (fun t ↦ (√(vf t) : ℂ)) y :=
      (hsqrt1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    have hp : DifferentiableAt ℝ ψp y :=
      (hψp.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    have hvec : DifferentiableAt ℝ (fun t ↦ ![ψp t, (0 : ℂ)]) y := by
      rw [differentiableAt_pi]
      intro i; fin_cases i
      · simpa using hp
      · simp
    exact hs.smul hvec
  constructor
  · intro h y hy
    have hc := (diracHamPDM_eigeneq_iff_coupled (hdiff y hy)).mp (h y hy)
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] using hc.2
  · intro h y hy
    rw [diracHamPDM_eigeneq_iff_coupled (hdiff y hy)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, deriv_const,
      hA y hy, sub_self, Complex.ofReal_zero, zero_mul, true_and]
    exact h y hy

/-- Threshold zero-mode correspondence at `k = 1/2` and `E = A` (`A > 0`): if `ψp(t) = M(t)^{1/4}
χ(t)` satisfies the first-order zero-mode equation `(-i √v_f ∂ √v_f + i W) ψp = 0` on `U`, then
`![ψp, 0]` is an exact PDM Dirac eigenspinor with eigenvalue `A`, and `χ` solves the zero-energy
inverse-square-root PDM Schr\"odinger equation `soInvSqrtSchrodingerOp M Vs χ = 0`. -/
theorem dirac_threshold_zero_mode {U : Set ℝ} (hU : IsOpen U) {A : ℝ} (hA_pos : 0 < A)
    {vf m M W Vs : ℝ → ℝ} {χ : ℝ → ℂ} (hvf_pos : ∀ y ∈ U, 0 < vf y)
    (hvf : ContDiffOn ℝ 2 vf U) (hW : ContDiffOn ℝ 1 W U)
    (hM : ∀ y ∈ U, M y = (vf y ^ 2)⁻¹) (hA : ∀ y ∈ U, m y * vf y ^ 2 = A)
    (hRic : riccatiPotentialEq vf W Vs U) (hχ : ContDiffOn ℝ 2 χ U)
    (hzm : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) *
          deriv (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) y +
        Complex.I * (W y : ℂ) * (((M y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ y) = 0) :
    let ψp : ℝ → ℂ := fun t ↦ ((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t
    (∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, 0]) y = (A : ℂ) • ![ψp y, 0]) ∧
      (∀ y ∈ U, soInvSqrtSchrodingerOp M Vs χ y = 0) := by
  intro ψp
  have hvf1 : ContDiffOn ℝ 1 vf U := hvf.of_le (by norm_num)
  have hM_pos : ∀ y ∈ U, 0 < M y := fun y hy ↦ by
    rw [hM y hy]; exact inv_pos.mpr (sq_pos_of_pos (hvf_pos y hy))
  have hM2 : ContDiffOn ℝ 2 M U := contDiffOn_mass_of_lfv hvf_pos hvf hM
  have hψp2 : ContDiffOn ℝ 2 ψp U :=
    (contDiffOn_ofReal_comp (contDiffOn_rpow_of_pos hM_pos hM2 (1 / 4 : ℝ))).mul hχ
  have hψp1 : ContDiffOn ℝ 1 ψp U := hψp2.of_le (by norm_num)
  have hdirac : ∀ y ∈ U, diracHamPDM vf m W (fun t ↦ ![ψp t, 0]) y = (A : ℂ) • ![ψp y, 0] :=
    (dirac_threshold_spinor_iff hU hvf_pos hvf1 hψp1 hA).mpr hzm
  refine ⟨hdirac, ?_⟩
  have hm1 : ContDiffOn ℝ 1 m U := by
    have hconst : ContDiffOn ℝ 1 (fun t ↦ A / vf t ^ 2) U :=
      contDiffOn_const.div (hvf1.pow 2) fun y hy ↦ pow_ne_zero 2 (hvf_pos y hy).ne'
    exact hconst.congr fun y hy ↦ eq_div_of_mul_eq (pow_ne_zero 2 (hvf_pos y hy).ne') (hA y hy)
  have hAA : A + A ≠ 0 := by linarith
  have hDp_ne : ∀ y ∈ U, diracDPlus A m vf y ≠ 0 := fun y hy ↦ by
    rw [diracDPlus_apply, hA y hy]; exact hAA
  have hdis : ∀ y ∈ U, disentangledUpperOp A vf m W ψp y = (diracDMinus A m vf y : ℂ) * ψp y :=
    (dirac_coupled_iff_disentangled hU hvf_pos hDp_ne hvf hm1 hW hψp2).mp
      ⟨0, contDiffOn_const, hdirac⟩
  have hE : A ^ 2 = A ^ 2 - (1 / 2 - 1 / 2) ^ 2 := by ring
  intro y hy
  have h1 := (disentangledUpperOp_of_mustafa hU hvf1 hψp2 hA hAA hy).mp (hdis y hy)
  have h2 := (mustafaEq_iff_soInvSqrtSchrodinger hU hvf_pos hvf hM hE hRic hχ hy).mp h1
  simpa only [soEnergy_apply, sub_self, sq, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul]
    using h2

/-- Non-vacuity witness: a genuinely non-constant PDM + LFV Dirac threshold system on `(0, ∞)`
(`v_f(x) = x`, `m(x) = A / x^2`, `M(x) = x⁻²`, `W(x) = 1`, `V_s(x) = 1`, `χ(x) = x`,
`ψp(x) = √x`) satisfying both the PDM Dirac eigenspinor equation at `E = A` and the zero-energy
inverse-square-root PDM Schr\"odinger equation. -/
theorem exists_nonconst_dirac_threshold_witness {A : ℝ} (hA_pos : 0 < A) :
    ∃ (vf m M W Vs : ℝ → ℝ) (χ : ℝ → ℂ),
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < vf x) ∧
      ContDiffOn ℝ 2 vf (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), M x = (vf x ^ 2)⁻¹) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), m x * vf x ^ 2 = A) ∧
      riccatiPotentialEq vf W Vs (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        diracHamPDM vf m W (fun t ↦ ![((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t, 0]) x =
          (A : ℂ) • ![((M x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ x, 0]) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), soInvSqrtSchrodingerOp M Vs χ x = 0) := by
  let U : Set ℝ := Set.Ioi 0
  let vf : ℝ → ℝ := id
  let m : ℝ → ℝ := fun x ↦ A / x ^ 2
  let M : ℝ → ℝ := fun x ↦ (x ^ 2)⁻¹
  let W : ℝ → ℝ := fun _ ↦ 1
  let Vs : ℝ → ℝ := fun _ ↦ 1
  let χ : ℝ → ℂ := fun x ↦ (x : ℂ)
  have hvf_pos : ∀ x ∈ U, 0 < vf x := fun _ hx ↦ Set.mem_Ioi.mp hx
  have hvf2 : ContDiffOn ℝ 2 vf U := contDiffOn_id
  have hW1 : ContDiffOn ℝ 1 W U := contDiffOn_const
  have hM : ∀ x ∈ U, M x = (vf x ^ 2)⁻¹ := fun _ _ ↦ rfl
  have hA : ∀ x ∈ U, m x * vf x ^ 2 = A := fun x hx ↦
    div_mul_cancel₀ A (pow_ne_zero 2 (Set.mem_Ioi.mp hx).ne')
  have hRic : riccatiPotentialEq vf W Vs U := (riccatiPotentialEq_iff _ _ _ _).mpr fun x _ ↦ by
    simp only [W, Vs, deriv_const, mul_zero, add_zero, one_pow]
  have hχ2 : ContDiffOn ℝ 2 χ U := contDiffOn_ofReal_comp contDiffOn_id
  have hzm : ∀ y ∈ U,
      -Complex.I * (√(vf y) : ℂ) *
          deriv (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) y +
        Complex.I * (W y : ℂ) * (((M y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ y) = 0 := by
    intro y hy
    have hy_pos : 0 < y := Set.mem_Ioi.mp hy
    have hprod_ev :
        (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) =ᶠ[nhds y]
          fun t ↦ (t : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hpow : M t ^ (1 / 4 : ℝ) = t ^ (-(1 / 2 : ℝ)) :=
        mass_rpow_quarter_eq_lfv (vf := vf) (M := M) ht_pos rfl
      have hsq : √t * t ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      simp only [vf, id, χ, hpow, ← mul_assoc, ← Complex.ofReal_mul, hsq, one_mul]
    have hderiv :
        deriv (fun t ↦ (√(vf t) : ℂ) * (((M t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ t)) y = 1 := by
      rw [hprod_ev.deriv_eq]
      exact (hasDerivAt_id y).ofReal_comp.deriv
    have hpsi : ((M y ^ (1 / 4 : ℝ) : ℝ) : ℂ) * χ y = (√y : ℂ) := by
      have hpow : M y ^ (1 / 4 : ℝ) = y ^ (-(1 / 2 : ℝ)) :=
        mass_rpow_quarter_eq_lfv (vf := vf) (M := M) hy_pos rfl
      rw [hpow, ← Complex.ofReal_mul]
      congr 1
      calc y ^ (-(1 / 2 : ℝ)) * y = y ^ (-(1 / 2 : ℝ)) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = y ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hy_pos _ _).symm
      _ = y ^ (1 / 2 : ℝ) := by congr 1; norm_num
      _ = √y := (Real.sqrt_eq_rpow y).symm
    rw [hderiv, hpsi]
    simp only [vf, id, W, Complex.ofReal_one]
    ring
  have hmain := dirac_threshold_zero_mode isOpen_Ioi hA_pos hvf_pos hvf2 hW1 hM hA hRic hχ2 hzm
  exact ⟨vf, m, M, W, Vs, χ, hvf_pos, hvf2, hM, hA, hRic, hmain.1, hmain.2⟩

end

end Papers.arxiv_2205_02017

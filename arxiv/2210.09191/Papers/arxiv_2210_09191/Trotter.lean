module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Escaping barren plateaus in approximate quantum compiling",
   arXiv:2210.09191, https://arxiv.org/abs/2210.09191. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2210_09191.Gates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Heisenberg XXX Hamiltonian, Two-Site 3-CNOT Decomposition, and First-Order Trotterization

Formalizes Section 5.2 (Figure 7 and Equations (32)–(34)) of Robertson, Akhriev, Vala, and Zhuk,
*"Escaping barren plateaus in approximate quantum compiling"* (`arXiv:2210.09191`).

## Main definitions

* `timeEvolution`: Schrödinger time-evolution operator `U(t) = exp(-i H t)` (Eq. (32)).
* `twoSiteOp`, `cnotMatrix10`, `twoSiteCircuitMatrix`: the two-site Heisenberg interaction
  `exp(i(α σ^x ⊗ σ^x + β σ^y ⊗ σ^y + γ σ^z ⊗ σ^z))` and its 3-CNOT circuit implementation (Fig. 7).
* `singleQubitOp`, `xxxBond`, `xxxHamOdd`, `xxxHamEven`, `xxxHam`: the 1D Heisenberg XXX chain
  `H_XXX = -∑_ℓ (σ^x_ℓ σ^x_{ℓ+1} + σ^y_ℓ σ^y_{ℓ+1} + σ^z_ℓ σ^z_{ℓ+1})` and its even/odd
  decomposition `H_XXX = H_1 + H_2` (Eq. (33)).
* `xxxTrotterStep`: first-order Trotterized step `U_trot(dt)` (Eq. (34)).

## Main results

* `timeEvolution_mem_unitaryGroup`, `hasDerivAt_timeEvolution`: unitarity and Schrödinger
  ODE `d/dt U(t) = (-i H) U(t)` (Eq. (32)).
* `twoSiteOp_eq_prod`, `twoSiteCircuitMatrix_eq_twoSiteOp`: exact 3-CNOT implementation of the
  two-site interaction up to the global phase `e^{-iπ/4}` (Figure 7), together with
  `fig7_tikz_label_counterexample` documenting the TikZ gate-label typo `R_y(θ₁)` vs `R_z(θ)`.
* `xxxBond_commute_of_disjoint`, `xxxHam_eq_add`, `xxxTrotterStep_eq_timeEvolution_mul`:
  disjoint-bond commutativity and exact factorization of even and odd Trotter layers (Eq. (34)),
  together with `eq33_plus_even_sign_counterexample` noting the missing minus sign on `H_2`.
* `norm_exp_mul_exp_sub_exp_add_le`, `xxxTrotterStep_isBigO`,
  `tendsto_norm_xxxTrotterStep_pow_sub`, `tendsto_xxxTrotterStep_pow`: first-order `O(dt²)`
  Lie–Trotter error bound (Eq. (34)) and `O(t² / N)` convergence of `N`-step Trotterization
  `U_trot(t / N)^N → exp(-i H_XXX t)`.
-/

public section

namespace Papers.arxiv_2210_09191

open Complex Matrix Cslib.Quantum Filter Asymptotics
open scoped Matrix Kronecker Topology Matrix.Norms.Frobenius

/-! ### Schrödinger time evolution (Equation (32)) -/

/-- Equation (32) (`schrod_eq`): Exact time-evolution operator `U(t) = exp(-i H t)`. -/
noncomputable def timeEvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- For any Hermitian Hamiltonian `H` and real time `t`, `exp(-i H t)` is unitary. -/
theorem timeEvolution_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvolution H t ∈ Matrix.unitaryGroup ι ℂ :=
  exp_neg_I_smul_mem_unitaryGroup hH t

/-- `timeEvolution H 0 = 1`. -/
@[simp] theorem timeEvolution_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) : timeEvolution H 0 = 1 := by
  simp [timeEvolution, NormedSpace.exp_zero]

/-- Equation (32): Matrix-level Schrödinger equation `d/dt U(t) = (-i H) U(t)`. -/
theorem hasDerivAt_timeEvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (timeEvolution H) ((-Complex.I • H) * timeEvolution H t) t := by
  have hfun : timeEvolution H = fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H)) := by
    ext s i j
    unfold timeEvolution
    have hsmul : (-Complex.I * (s : ℂ)) • H = s • (-Complex.I • H) := by
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      ring
    rw [hsmul]
  rw [hfun]
  exact hasDerivAt_exp_smul_const' (-Complex.I • H) t

/-! ### Two-site Heisenberg operator and 3-CNOT circuit (Figure 7) -/

/-- Figure 7: Two-site operator `exp(i(α σ^x ⊗ σ^x + β σ^y ⊗ σ^y + γ σ^z ⊗ σ^z))`. -/
noncomputable def twoSiteOp (α β γ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  NormedSpace.exp
    ((Complex.I * (α : ℂ)) • (pauliX ⊗ₖ pauliX) +
      (Complex.I * (β : ℂ)) • (pauliY ⊗ₖ pauliY) +
      (Complex.I * (γ : ℂ)) • (pauliZ ⊗ₖ pauliZ))

/-- Bottom-control CNOT gate `CNOT_{1→0}` on `Bool × Bool`
(control = second wire, target = first). -/
noncomputable def cnotMatrix10 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q ↦ if p.2 = q.2 ∧ p.1 = (xor q.1 q.2) then 1 else 0

@[simp] theorem cnotMatrix10_apply (p q : Bool × Bool) :
    cnotMatrix10 p q = if p.2 = q.2 ∧ p.1 = (xor q.1 q.2) then 1 else 0 := by
  rfl

/-- Figure 7 (Vatan–Williams / Smith et al. 3-CNOT decomposition): Two-qubit circuit with
parameters `(θ, φ, λ)` implementing `twoSiteOp α β γ` up to global phase `e^{-iπ/4}`. -/
noncomputable def twoSiteCircuitMatrix (θ φ lam : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (rotZ (Real.pi / 2) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
    cnotMatrix10 *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ rotY lam) *
    Gate.cnotMatrix *
    (rotZ θ ⊗ₖ rotY φ) *
    cnotMatrix10 *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ rotZ (-(Real.pi / 2)))

private theorem pauliXX_mul_self :
    (pauliX ⊗ₖ pauliX) * (pauliX ⊗ₖ pauliX) = 1 := by
  rw [← Matrix.mul_kronecker_mul, pauliX_mul_self, Matrix.one_kronecker_one]

private theorem pauliYY_mul_self :
    (pauliY ⊗ₖ pauliY) * (pauliY ⊗ₖ pauliY) = 1 := by
  rw [← Matrix.mul_kronecker_mul, pauliY_mul_self, Matrix.one_kronecker_one]

private theorem pauliZZ_mul_self :
    (pauliZ ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliZ) = 1 := by
  rw [← Matrix.mul_kronecker_mul, pauliZ_mul_self, Matrix.one_kronecker_one]

private theorem commute_pauliXX_pauliYY :
    Commute (pauliX ⊗ₖ pauliX) (pauliY ⊗ₖ pauliY) := by
  change (pauliX ⊗ₖ pauliX) * (pauliY ⊗ₖ pauliY) = (pauliY ⊗ₖ pauliY) * (pauliX ⊗ₖ pauliX)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliX_mul_pauliY]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

private theorem commute_pauliXX_pauliZZ :
    Commute (pauliX ⊗ₖ pauliX) (pauliZ ⊗ₖ pauliZ) := by
  change (pauliX ⊗ₖ pauliX) * (pauliZ ⊗ₖ pauliZ) = (pauliZ ⊗ₖ pauliZ) * (pauliX ⊗ₖ pauliX)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliX]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

private theorem commute_pauliYY_pauliZZ :
    Commute (pauliY ⊗ₖ pauliY) (pauliZ ⊗ₖ pauliZ) := by
  change (pauliY ⊗ₖ pauliY) * (pauliZ ⊗ₖ pauliZ) = (pauliZ ⊗ₖ pauliZ) * (pauliY ⊗ₖ pauliY)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliZ_mul_pauliY]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

/-- Closed-form product factorization of `twoSiteOp α β γ` using pairwise commutativity of
`σ^x ⊗ σ^x`, `σ^y ⊗ σ^y`, `σ^z ⊗ σ^z`. -/
theorem twoSiteOp_eq_prod (α β γ : ℝ) :
    twoSiteOp α β γ =
      ((Real.cos α : ℂ) • 1 + (Complex.I * (Real.sin α : ℂ)) • (pauliX ⊗ₖ pauliX)) *
      ((Real.cos β : ℂ) • 1 + (Complex.I * (Real.sin β : ℂ)) • (pauliY ⊗ₖ pauliY)) *
      ((Real.cos γ : ℂ) • 1 + (Complex.I * (Real.sin γ : ℂ)) • (pauliZ ⊗ₖ pauliZ)) := by
  unfold twoSiteOp
  have h12 : Commute ((Complex.I * (α : ℂ)) • (pauliX ⊗ₖ pauliX))
      ((Complex.I * (β : ℂ)) • (pauliY ⊗ₖ pauliY)) :=
    (commute_pauliXX_pauliYY.smul_left _).smul_right _
  have h13 : Commute ((Complex.I * (α : ℂ)) • (pauliX ⊗ₖ pauliX))
      ((Complex.I * (γ : ℂ)) • (pauliZ ⊗ₖ pauliZ)) :=
    (commute_pauliXX_pauliZZ.smul_left _).smul_right _
  have h23 : Commute ((Complex.I * (β : ℂ)) • (pauliY ⊗ₖ pauliY))
      ((Complex.I * (γ : ℂ)) • (pauliZ ⊗ₖ pauliZ)) :=
    (commute_pauliYY_pauliZZ.smul_left _).smul_right _
  rw [Matrix.exp_add_of_commute _ _ (h13.add_left h23),
    Matrix.exp_add_of_commute _ _ h12,
    exp_I_smul_of_sq_eq_one _ pauliXX_mul_self α,
    exp_I_smul_of_sq_eq_one _ pauliYY_mul_self β,
    exp_I_smul_of_sq_eq_one _ pauliZZ_mul_self γ]

/-- **Figure 7 Exact Circuit Identity**: With `θ = π/2 - 2γ`, `φ = 2α - π/2`, `λ = π/2 - 2β`,
the 3-CNOT circuit `twoSiteCircuitMatrix θ φ λ` equals `e^{-iπ/4} twoSiteOp α β γ`. -/
theorem twoSiteCircuitMatrix_eq_twoSiteOp (α β γ : ℝ) :
    twoSiteCircuitMatrix (Real.pi / 2 - 2 * γ) (2 * α - Real.pi / 2) (Real.pi / 2 - 2 * β) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • twoSiteOp α β γ := by
  rw [twoSiteOp_eq_prod]
  unfold twoSiteCircuitMatrix
  -- Simplify trig values at shifted angles.
  have hθ_div : (Real.pi / 2 - 2 * γ) / 2 = Real.pi / 4 - γ := by ring
  have hφ_div : (2 * α - Real.pi / 2) / 2 = α - Real.pi / 4 := by ring
  have hlam_div : (Real.pi / 2 - 2 * β) / 2 = Real.pi / 4 - β := by ring
  have hcos_φ : Real.cos (α - Real.pi / 4) =
      (Real.cos α + Real.sin α) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin_φ : Real.sin (α - Real.pi / 4) =
      (Real.sin α - Real.cos α) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hcos_lam : Real.cos (Real.pi / 4 - β) =
      (Real.cos β + Real.sin β) * (Real.sqrt 2 / 2) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin_lam : Real.sin (Real.pi / 4 - β) =
      (Real.cos β - Real.sin β) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [show Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hexp_θ_pos : Complex.exp (Complex.I * (((Real.pi / 4 - γ : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ)) := by
    rw [show Complex.I * ((Real.pi / 4 - γ : ℝ) : ℂ) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_θ_neg : Complex.exp (-Complex.I * (((Real.pi / 4 - γ : ℝ)) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.cos γ : ℂ) + Complex.I * (Real.sin γ : ℂ)) := by
    rw [show -Complex.I * ((Real.pi / 4 - γ : ℝ) : ℂ) =
        -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + ((γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hpi4_div : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  have hpi4_pos : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_cast
  have hsq2_5 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 5 = 4 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 5
        = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by ring
      _ = 4 * ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hsq2]; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = -1 := by rw [Complex.I_sq]; norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  -- Expand all `4 × 4` matrix products over `Bool × Bool` and reduce modulo `I² = -1`, `√2² = 2`.
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool,
    rotZ_apply, rotY_apply, cnotMatrix10_apply, Gate.cnotMatrix_apply,
    pauliX_apply, pauliY_apply, pauliZ_apply,
    hθ_div, hφ_div, hlam_div, hpi4_div, hpi4_pos, hcos_φ, hsin_φ, hcos_lam, hsin_lam]
  have hneg_I_neg : -Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) =
      Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  have hpos_I_neg : Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) =
      -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.xor_false, Bool.xor_true,
      and_self, and_true, and_false, Prod.mk.injEq,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
      hneg_I_neg, hpos_I_neg, hexp_θ_pos, hexp_θ_neg, hexp_pos, hexp_neg] <;>
    (push_cast
     ring_nf
     simp only [Complex.I_sq, hI3, hI4, hI5, hI6, hsq2_5]
     ring)

/-- Counterexample showing that replacing the top-wire gate `R_z(θ)` by `R_y(θ)` (as mislabeled
in Figure 7's TikZ diagram) does not implement `twoSiteOp α β γ` even up to a global phase:
at `α = 0, β = 0, γ = 0` (`θ = π/2, φ = -π/2, λ = π/2`), `twoSiteOp 0 0 0 = 1` is diagonal
whereas the `R_y(π/2)` circuit has a nonzero off-diagonal `(false, false), (true, false)` entry. -/
theorem fig7_tikz_label_counterexample :
    let badCircuit :=
      (rotZ (Real.pi / 2) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        cnotMatrix10 *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ rotY (Real.pi / 2)) *
        Gate.cnotMatrix *
        (rotY (Real.pi / 2) ⊗ₖ rotY (-(Real.pi / 2))) *
        cnotMatrix10 *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ rotZ (-(Real.pi / 2)))
    ¬∃ c : ℂ, badCircuit = c • twoSiteOp 0 0 0 := by
  intro badCircuit ⟨c, hc⟩
  have h00 : twoSiteOp 0 0 0 = 1 := by
    simp [twoSiteOp, NormedSpace.exp_zero]
  rw [h00] at hc
  have hentry := congrFun (congrFun hc (false, false)) (true, false)
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Bool.false_eq_true, and_true,
    ↓reduceIte, smul_eq_mul, mul_zero] at hentry
  dsimp only [badCircuit] at hentry
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, rotZ_apply, rotY_apply, cnotMatrix10_apply,
    Gate.cnotMatrix_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Bool.xor_false, Bool.xor_true, and_self, and_false, true_and, false_and,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at hentry
  have hpi4_pos : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hpi4_neg : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  rw [hpi4_pos, hpi4_neg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at hentry
  have hne : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hfact : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      ((-(Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) -
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = 0 := by
    have hsimp : -Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hsimp] at hentry
    push_cast at hentry ⊢
    linear_combination hentry
  have hval : (-(Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) -
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    intro hzero
    have hreal : (-(Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) -
        (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) : ℝ) = 0 := by
      exact_mod_cast hzero
    nlinarith [mul_pos hpos hpos]
  exact mul_ne_zero (mul_ne_zero hne hval) hne2 hfact

/-! ### Heisenberg XXX Hamiltonian and even/odd Trotterization (Equations (33)–(34)) -/

/-- Lift a single-qubit matrix `A : Matrix Bool Bool ℂ` to qubit `j` of an `n`-qubit register. -/
def singleQubitOp {n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x ↦ if ∀ m, m ≠ j → y m = x m then A (y j) (x j) else 0

@[simp] theorem singleQubitOp_apply {n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ)
    (y x : Fin n → Bool) :
    singleQubitOp j A y x = if ∀ m, m ≠ j → y m = x m then A (y j) (x j) else 0 := by
  rfl

theorem singleQubitOp_isHermitian {n : ℕ} (j : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (singleQubitOp j A).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, singleQubitOp_apply]
  have hiff : (∀ m, m ≠ j → x m = y m) ↔ (∀ m, m ≠ j → y m = x m) :=
    forall_congr' fun m ↦ imp_congr_right fun _ ↦ eq_comm
  simp only [hiff]
  split_ifs
  · have h := congrFun (congrFun hA (y j)) (x j)
    simpa [Matrix.conjTranspose_apply] using h
  · simp

/-- Single-qubit operators on distinct qubits `j ≠ k` commute. -/
theorem singleQubitOp_commute {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A B : Matrix Bool Bool ℂ) :
    Commute (singleQubitOp j A) (singleQubitOp k B) := by
  change singleQubitOp j A * singleQubitOp k B = singleQubitOp k B * singleQubitOp j A
  ext y x
  simp only [Matrix.mul_apply, singleQubitOp_apply]
  let z1 : Fin n → Bool := Function.update x k (y k)
  let z2 : Fin n → Bool := Function.update x j (y j)
  have hLHS : ∀ z : Fin n → Bool,
      (if ∀ m, m ≠ j → y m = z m then A (y j) (z j) else 0) *
        (if ∀ m, m ≠ k → z m = x m then B (z k) (x k) else 0) =
      if z = z1 then
        if ∀ m, m ≠ j → m ≠ k → y m = x m then A (y j) (x j) * B (y k) (x k) else 0
      else 0 := by
    intro z
    by_cases hz : z = z1
    · subst hz
      have h2 : ∀ m, m ≠ k → z1 m = x m := fun m hm ↦ Function.update_of_ne hm _ _
      have h1_iff : (∀ m, m ≠ j → y m = z1 m) ↔ (∀ m, m ≠ j → m ≠ k → y m = x m) := by
        constructor
        · intro h m hmj hmk
          rw [h m hmj, h2 m hmk]
        · intro h m hmj
          by_cases hmk : m = k
          · subst hmk; simp [z1]
          · rw [h2 m hmk]; exact h m hmj hmk
      simp only [↓reduceIte, h1_iff, z1, Function.update_self, Function.update_of_ne hjk]
      split_ifs <;> simp
    · simp only [hz, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; apply hz; ext m
        by_cases hmk : m = k
        · rw [hmk]; simp only [z1, Function.update_self]; exact (h1 k hjk.symm).symm
        · rw [h2 m hmk]; simp [z1, Function.update_of_ne hmk]
      · simp
      · simp
      · simp
  have hRHS : ∀ z : Fin n → Bool,
      (if ∀ m, m ≠ k → y m = z m then B (y k) (z k) else 0) *
        (if ∀ m, m ≠ j → z m = x m then A (z j) (x j) else 0) =
      if z = z2 then
        if ∀ m, m ≠ j → m ≠ k → y m = x m then A (y j) (x j) * B (y k) (x k) else 0
      else 0 := by
    intro z
    by_cases hz : z = z2
    · subst hz
      have h2 : ∀ m, m ≠ j → z2 m = x m := fun m hm ↦ Function.update_of_ne hm _ _
      have h1_iff : (∀ m, m ≠ k → y m = z2 m) ↔ (∀ m, m ≠ j → m ≠ k → y m = x m) := by
        constructor
        · intro h m hmj hmk
          rw [h m hmk, h2 m hmj]
        · intro h m hmk
          by_cases hmj : m = j
          · subst hmj; simp [z2]
          · rw [h2 m hmj]; exact h m hmj hmk
      simp only [↓reduceIte, h1_iff, z2, Function.update_self, Function.update_of_ne hjk.symm]
      split_ifs <;> ring
    · simp only [hz, ↓reduceIte]
      split_ifs with h1 h2
      · exfalso; apply hz; ext m
        by_cases hmj : m = j
        · rw [hmj]; simp only [z2, Function.update_self]; exact (h1 j hjk).symm
        · rw [h2 m hmj]; simp [z2, Function.update_of_ne hmj]
      · simp
      · simp
      · simp
  simp only [hLHS, hRHS, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Equation (33): Two-site Heisenberg bond term
`h_{jk} = σ^x_j σ^x_k + σ^y_j σ^y_k + σ^z_j σ^z_k`. -/
noncomputable def xxxBond {n : ℕ} (j k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  singleQubitOp j pauliX * singleQubitOp k pauliX +
    singleQubitOp j pauliY * singleQubitOp k pauliY +
    singleQubitOp j pauliZ * singleQubitOp k pauliZ

/-- `h_{jk}` is Hermitian whenever `j ≠ k`. -/
theorem xxxBond_isHermitian {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (xxxBond j k).IsHermitian := by
  unfold xxxBond
  have hterm : ∀ {A : Matrix Bool Bool ℂ}, A.IsHermitian →
      (singleQubitOp j A * singleQubitOp k A).IsHermitian := by
    intro A hA
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (singleQubitOp_isHermitian k hA).eq, (singleQubitOp_isHermitian j hA).eq]
    exact (singleQubitOp_commute hjk A A).symm.eq
  exact ((hterm pauliX_isHermitian).add (hterm pauliY_isHermitian)).add (hterm pauliZ_isHermitian)

/-- Section 5.2 (line 596): Bond terms `h_{j₁ k₁}` and `h_{j₂ k₂}` on disjoint pairs commute. -/
theorem xxxBond_commute_of_disjoint {n : ℕ} {j₁ k₁ j₂ k₂ : Fin n}
    (h1 : j₁ ≠ j₂) (h2 : j₁ ≠ k₂) (h3 : k₁ ≠ j₂) (h4 : k₁ ≠ k₂) :
    Commute (xxxBond j₁ k₁) (xxxBond j₂ k₂) := by
  unfold xxxBond
  have hprod : ∀ A B : Matrix Bool Bool ℂ,
      Commute (singleQubitOp j₁ A * singleQubitOp k₁ A)
        (singleQubitOp j₂ B * singleQubitOp k₂ B) := fun A B ↦
    ((singleQubitOp_commute h1 A B).mul_right (singleQubitOp_commute h2 A B)).mul_left
      ((singleQubitOp_commute h3 A B).mul_right (singleQubitOp_commute h4 A B))
  exact (((hprod _ _).add_right (hprod _ _)).add_right (hprod _ _)).add_left
    (((hprod _ _).add_right (hprod _ _)).add_right (hprod _ _)) |>.add_left
    (((hprod _ _).add_right (hprod _ _)).add_right (hprod _ _))

/-- Even-bond Hamiltonian `H_2 = -∑_{j=0}^{m-1} h_{2j, 2j+1}` on a `2m`-qubit open chain
(with the corrected minus sign relative to Section 5.2 / Equation (33)). -/
noncomputable def xxxHamEven (m : ℕ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  -∑ j : Fin m, xxxBond ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩

/-- Odd-bond Hamiltonian `H_1 = -∑_{j=0}^{m-2} h_{2j+1, 2j+2}` on a `2m`-qubit open chain. -/
noncomputable def xxxHamOdd (m : ℕ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  -∑ j : Fin (m - 1), xxxBond ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 2, by omega⟩

/-- Equation (33) (`hxxz`): Open-chain `2m`-qubit Heisenberg XXX Hamiltonian
`H_XXX = -∑_{ℓ=0}^{2m-2} h_{ℓ, ℓ+1}`. -/
noncomputable def xxxHam (m : ℕ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  -∑ ℓ : Fin (2 * m - 1), xxxBond ⟨ℓ.1, by omega⟩ ⟨ℓ.1 + 1, by omega⟩

theorem xxxHamEven_isHermitian (m : ℕ) : (xxxHamEven m).IsHermitian := by
  unfold xxxHamEven
  rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (xxxBond_isHermitian (by simp [Fin.ext_iff])).eq

theorem xxxHamOdd_isHermitian (m : ℕ) : (xxxHamOdd m).IsHermitian := by
  unfold xxxHamOdd
  rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (xxxBond_isHermitian (by simp [Fin.ext_iff])).eq

/-- `H_XXX = H_1 + H_2` for every even chain length `2m`. -/
theorem xxxHam_eq_add (m : ℕ) : xxxHam m = xxxHamOdd m + xxxHamEven m := by
  unfold xxxHam xxxHamOdd xxxHamEven
  rw [← neg_add]
  congr 1
  -- Partition `Fin (2*m - 1)` into even indices `2*j` and odd indices `2*j + 1`.
  let f : Fin (2 * m - 1) → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
    fun ℓ ↦ xxxBond ⟨ℓ.1, by omega⟩ ⟨ℓ.1 + 1, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * m - 1)))
    (fun ℓ ↦ ℓ.1 % 2 = 1)]
  congr 1
  · refine Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.1 / 2, by
      have hmod : ℓ.1 % 2 = 1 := (Finset.mem_filter.mp hℓ).2
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have h1 : a.1 % 2 = 1 := (Finset.mem_filter.mp ha).2
      have h2 : b.1 % 2 = 1 := (Finset.mem_filter.mp hb).2
      have hd : a.1 / 2 = b.1 / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨2 * j.1 + 1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩
    · intro ℓ hℓ
      have hmod : ℓ.1 % 2 = 1 := (Finset.mem_filter.mp hℓ).2
      dsimp only [f]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
  · refine Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.1 / 2, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have h1 : a.1 % 2 ≠ 1 := (Finset.mem_filter.mp ha).2
      have h2 : b.1 % 2 ≠ 1 := (Finset.mem_filter.mp hb).2
      have hd : a.1 / 2 = b.1 / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨2 * j.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩
    · intro ℓ hℓ
      have hmod : ℓ.1 % 2 ≠ 1 := (Finset.mem_filter.mp hℓ).2
      dsimp only [f]
      congr 1 <;> exact Fin.ext (by dsimp; omega)

theorem xxxHam_isHermitian (m : ℕ) : (xxxHam m).IsHermitian := by
  rw [xxxHam_eq_add]
  exact (xxxHamOdd_isHermitian m).add (xxxHamEven_isHermitian m)

/-- Counterexample showing that the literal sign `+∑_{ℓ even} h_{ℓ,ℓ+1}` on `H_2` in Section 5.2
(line 596) fails to sum to `H_XXX = -∑_ℓ h_{ℓ,ℓ+1}`: for `m = 1` (`L = 2`), `H_XXX = -h_{0,1} ≠
h_{0,1} = H_1 + (+h_{0,1})`. -/
theorem eq33_plus_even_sign_counterexample :
    xxxHam 1 ≠ xxxHamOdd 1 + (-xxxHamEven 1) := by
  intro heq
  rw [xxxHam_eq_add] at heq
  have h2 : xxxHamEven 1 + xxxHamEven 1 = 0 := by
    have h1 := congrArg (fun M ↦ M - xxxHamOdd 1) heq
    simp only [add_sub_cancel_left] at h1
    have h3 : xxxHamEven 1 = -xxxHamEven 1 := h1
    calc xxxHamEven 1 + xxxHamEven 1 = xxxHamEven 1 + (-xxxHamEven 1) := by nth_rw 2 [h3]
      _ = 0 := add_neg_cancel _
  have hEntry := congrFun (congrFun h2 (fun _ ↦ false)) (fun _ ↦ false)
  simp only [Matrix.add_apply, Matrix.zero_apply] at hEntry
  -- At `(false, false), (false, false)`, `xxxHamEven 1` has entry `-1`.
  have hval : xxxHamEven 1 (fun _ ↦ false) (fun _ ↦ false) = -1 := by
    simp only [xxxHamEven, xxxBond, Matrix.neg_apply, Fin.sum_univ_one,
      Fin.val_zero, mul_zero, zero_add, Matrix.add_apply, Matrix.mul_apply, singleQubitOp_apply]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    have hsumZ : ∀ x : Fin 2 → Bool,
        (if ∀ m : Fin 2, m ≠ 0 → false = x m then pauliZ false (x 0) else 0) *
          (if ∀ m : Fin 2, m ≠ 1 → x m = false then pauliZ (x 1) false else 0) =
        if x = (fun _ ↦ false) then 1 else 0 := by
      intro x
      by_cases hx : x = (fun _ ↦ false)
      · subst hx; simp [pauliZ_apply]
      · simp only [hx, ↓reduceIte]
        split_ifs with ha hb
        · exfalso; apply hx; ext i
          fin_cases i
          · exact hb 0 (by decide)
          · exact (ha 1 (by decide)).symm
        · simp
        · simp
        · simp
    have hsumX : ∀ x : Fin 2 → Bool,
        (if ∀ m : Fin 2, m ≠ 0 → false = x m then pauliX false (x 0) else 0) *
          (if ∀ m : Fin 2, m ≠ 1 → x m = false then pauliX (x 1) false else 0) = 0 := by
      intro x
      split_ifs with ha hb
      · have hx0 : x 0 = false := hb 0 (by decide)
        simp [hx0, pauliX_apply]
      · simp
      · simp
      · simp
    have hsumY : ∀ x : Fin 2 → Bool,
        (if ∀ m : Fin 2, m ≠ 0 → false = x m then pauliY false (x 0) else 0) *
          (if ∀ m : Fin 2, m ≠ 1 → x m = false then pauliY (x 1) false else 0) = 0 := by
      intro x
      split_ifs with ha hb
      · have hx0 : x 0 = false := hb 0 (by decide)
        simp [hx0, pauliY_apply]
      · simp
      · simp
      · simp
    simp only [h0, h1, hsumZ, hsumX, hsumY, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, zero_add]
  rw [hval] at hEntry
  norm_num at hEntry

/-- Equation (34) (`utrott`): First-order Trotter step
`U_trot(dt) = (∏_{j=0}^{m-1} exp(i dt h_{2j, 2j+1})) * (∏_{j=0}^{m-2} exp(i dt h_{2j+1, 2j+2}))`,
using the sign-consistent two-site gates `exp(i dt h_{jk}) = exp(-i dt (-h_{jk}))`. -/
noncomputable def xxxTrotterStep (m : ℕ) (dt : ℝ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  ((List.finRange m).map fun j ↦
      NormedSpace.exp ((Complex.I * (dt : ℂ)) •
        xxxBond ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩)).prod *
  ((List.finRange (m - 1)).map fun j ↦
      NormedSpace.exp ((Complex.I * (dt : ℂ)) •
        xxxBond ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 2, by omega⟩)).prod

/-- Helper: exponential of a commuting list sum equals the list product of exponentials. -/
private theorem exp_listSum_of_pairwise_commute {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (l : List (Matrix ι ι ℂ)),
      l.Pairwise Commute →
      NormedSpace.exp l.sum = (l.map NormedSpace.exp).prod
  | [], _ => by simp [NormedSpace.exp_zero]
  | A :: l, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rw [List.sum_cons, List.map_cons, List.prod_cons, ← exp_listSum_of_pairwise_commute l htail]
    have hcomm : Commute A l.sum := by
      clear exp_listSum_of_pairwise_commute hpw htail
      induction l with
      | nil => simp [Commute.zero_right]
      | cons B t ih =>
        rw [List.sum_cons]
        exact (hhead B List.mem_cons_self).add_right
          (ih fun C hC ↦ hhead C (List.mem_cons_of_mem B hC))
    exact Matrix.exp_add_of_commute A l.sum hcomm

/-- Equation (34): Because disjoint bond terms pairwise commute, the Trotter circuit product
equals `exp(-i H_2 dt) * exp(-i H_1 dt)`. -/
theorem xxxTrotterStep_eq_timeEvolution_mul (m : ℕ) (dt : ℝ) :
    xxxTrotterStep m dt = timeEvolution (xxxHamEven m) dt * timeEvolution (xxxHamOdd m) dt := by
  unfold xxxTrotterStep timeEvolution xxxHamEven xxxHamOdd
  congr 1
  · have hsum : (-Complex.I * (dt : ℂ)) •
        (-∑ j : Fin m, xxxBond (n := 2 * m) ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩) =
        ((List.finRange m).map fun j ↦
          (Complex.I * (dt : ℂ)) •
            xxxBond (n := 2 * m) ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩).sum := by
      rw [smul_neg, ← neg_smul, neg_mul, neg_neg, Finset.smul_sum, Fin.sum_univ_def]
    rw [hsum, exp_listSum_of_pairwise_commute]
    · simp [List.map_map, Function.comp_def]
    · rw [List.pairwise_map]
      refine (List.nodup_finRange m).imp ?_
      intro a b hab
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      exact ((xxxBond_commute_of_disjoint
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).smul_left _).smul_right _
  · have hsum : (-Complex.I * (dt : ℂ)) •
        (-∑ j : Fin (m - 1),
          xxxBond (n := 2 * m) ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 2, by omega⟩) =
        ((List.finRange (m - 1)).map fun j ↦
          (Complex.I * (dt : ℂ)) •
            xxxBond (n := 2 * m) ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 2, by omega⟩).sum := by
      rw [smul_neg, ← neg_smul, neg_mul, neg_neg, Finset.smul_sum, Fin.sum_univ_def]
    rw [hsum, exp_listSum_of_pairwise_commute]
    · simp [List.map_map, Function.comp_def]
    · rw [List.pairwise_map]
      refine (List.nodup_finRange (m - 1)).imp ?_
      intro a b hab
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      exact ((xxxBond_commute_of_disjoint
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).smul_left _).smul_right _

/-! ### First-order Lie–Trotter error bound `O(dt²)` and `m`-step convergence (Eq. (34)) -/

/-- Quadratic Taylor bound for the matrix exponential in any complete normed `ℝ`-algebra:
`‖exp x - (1 + x)‖ ≤ (1 / 2) * ‖x‖² * Real.exp ‖x‖`. -/
private theorem norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hhasSum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) x).hasSum
  have hshift := (hasSum_nat_add_iff' 2).mpr hhasSum
  have hsum2 : ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹) • x ^ i = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum2] at hshift
  have hsumm_rhs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖x‖).mul_left _
  have hle : ∀ k : ℕ, ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ ≤
      (1 / 2 : ℝ) * ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
    have hfac : 2 * k.factorial ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      have : 2 ≤ (k + 1 + 1) * (k + 1) := by nlinarith
      exact Nat.mul_le_mul_right k.factorial this
    have hfacR : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast hfac
    have hpos : (0 : ℝ) < (2 : ℝ) * (k.factorial : ℝ) := by positivity
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ ((2 : ℝ) * (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hpos hfacR
    calc (((k + 2).factorial : ℝ)⁻¹) * ‖x ^ (k + 2)‖
        ≤ ((2 : ℝ) * (k.factorial : ℝ))⁻¹ * ‖x‖ ^ (k + 2) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) := by
          rw [pow_add]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hnorm_sum : ‖NormedSpace.exp x - (1 + x)‖ ≤
      ∑' k : ℕ, (1 / 2 : ℝ) * ‖x‖ ^ 2 * (‖x‖ ^ k / (k.factorial : ℝ)) := by
    rw [← hshift.tsum_eq]
    have hsumm_lhs : Summable (fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsumm_rhs
    exact (norm_tsum_le_tsum_norm hsumm_lhs).trans (hsumm_lhs.tsum_le_tsum hle hsumm_rhs)
  rw [tsum_mul_left] at hnorm_sum
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact hnorm_sum

/-- Coarse norm bound `‖exp x‖ ≤ ‖(1 : 𝔸)‖ + ‖x‖ + (1/2) ‖x‖² exp ‖x‖`. -/
private theorem norm_exp_le_coarse {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ ‖(1 : 𝔸)‖ + ‖x‖ + (1 / 2 : ℝ) * ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  calc ‖NormedSpace.exp x‖
      = ‖(NormedSpace.exp x - (1 + x)) + (1 + x)‖ := by abel_nf
    _ ≤ ‖NormedSpace.exp x - (1 + x)‖ + ‖1 + x‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 * Real.exp ‖x‖ + (‖(1 : 𝔸)‖ + ‖x‖) :=
        add_le_add (norm_exp_sub_one_sub_le x) (norm_add_le _ _)
    _ = _ := by ring

/-- Explicit quadratic first-order Lie–Trotter error bound for any two matrices `A, B` and
`|t| ≤ R` under the Frobenius norm. -/
theorem norm_exp_mul_exp_sub_exp_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ R →
      ‖NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))‖ ≤
        C * t ^ 2 := by
  let M_B : ℝ := ‖(1 : Matrix ι ι ℂ)‖ + R * ‖B‖ + (1 / 2 : ℝ) * (R * ‖B‖) ^ 2 * Real.exp (R * ‖B‖)
  let M_1A : ℝ := ‖(1 : Matrix ι ι ℂ)‖ + R * ‖A‖
  let C : ℝ :=
    (1 / 2 : ℝ) * ‖A‖ ^ 2 * Real.exp (R * ‖A‖) * M_B +
    M_1A * ((1 / 2 : ℝ) * ‖B‖ ^ 2 * Real.exp (R * ‖B‖)) +
    ‖A * B‖ +
    (1 / 2 : ℝ) * ‖A + B‖ ^ 2 * Real.exp (R * ‖A + B‖)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hId : NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B)) =
      (NormedSpace.exp (t • A) - (1 + t • A)) * NormedSpace.exp (t • B) +
      (1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B)) +
      (t ^ 2) • (A * B) -
      (NormedSpace.exp (t • (A + B)) - (1 + t • (A + B))) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, sq]
    abel
  rw [hId]
  have hA : ‖NormedSpace.exp (t • A) - (1 + t • A)‖ ≤
      ((1 / 2 : ℝ) * ‖A‖ ^ 2 * Real.exp (R * ‖A‖)) * t ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le (t • A)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hexp : Real.exp (|t| * ‖A‖) ≤ Real.exp (R * ‖A‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg A))
    have h2 : (1 / 2 : ℝ) * (t ^ 2 * ‖A‖ ^ 2) * Real.exp (|t| * ‖A‖) ≤
        ((1 / 2 : ℝ) * ‖A‖ ^ 2 * Real.exp (R * ‖A‖)) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ (1 / 2 : ℝ) * (t ^ 2 * ‖A‖ ^ 2) by positivity)
      linarith
    exact h1.trans h2
  have hB : ‖NormedSpace.exp (t • B) - (1 + t • B)‖ ≤
      ((1 / 2 : ℝ) * ‖B‖ ^ 2 * Real.exp (R * ‖B‖)) * t ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le (t • B)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hexp : Real.exp (|t| * ‖B‖) ≤ Real.exp (R * ‖B‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg B))
    have h2 : (1 / 2 : ℝ) * (t ^ 2 * ‖B‖ ^ 2) * Real.exp (|t| * ‖B‖) ≤
        ((1 / 2 : ℝ) * ‖B‖ ^ 2 * Real.exp (R * ‖B‖)) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ (1 / 2 : ℝ) * (t ^ 2 * ‖B‖ ^ 2) by positivity)
      linarith
    exact h1.trans h2
  have hAB : ‖NormedSpace.exp (t • (A + B)) - (1 + t • (A + B))‖ ≤
      ((1 / 2 : ℝ) * ‖A + B‖ ^ 2 * Real.exp (R * ‖A + B‖)) * t ^ 2 := by
    have h1 := norm_exp_sub_one_sub_le (t • (A + B))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hexp : Real.exp (|t| * ‖A + B‖) ≤ Real.exp (R * ‖A + B‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    have h2 : (1 / 2 : ℝ) * (t ^ 2 * ‖A + B‖ ^ 2) * Real.exp (|t| * ‖A + B‖) ≤
        ((1 / 2 : ℝ) * ‖A + B‖ ^ 2 * Real.exp (R * ‖A + B‖)) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ (1 / 2 : ℝ) * (t ^ 2 * ‖A + B‖ ^ 2) by positivity)
      linarith
    exact h1.trans h2
  have hBnorm : ‖NormedSpace.exp (t • B)‖ ≤ M_B := by
    have h1 := norm_exp_le_coarse (t • B)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have htB : |t| * ‖B‖ ≤ R * ‖B‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg B)
    have hprod : (1 / 2 : ℝ) * (|t| * ‖B‖) ^ 2 * Real.exp (|t| * ‖B‖) ≤
        (1 / 2 : ℝ) * (R * ‖B‖) ^ 2 * Real.exp (R * ‖B‖) := by
      gcongr
    exact h1.trans (add_le_add (add_le_add le_rfl htB) hprod)
  have h1Anorm : ‖(1 : Matrix ι ι ℂ) + t • A‖ ≤ M_1A := by
    calc ‖(1 : Matrix ι ι ℂ) + t • A‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖t • A‖ := norm_add_le _ _
      _ = ‖(1 : Matrix ι ι ℂ)‖ + |t| * ‖A‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + R * ‖A‖ := by gcongr
  have ht2AB : ‖(t ^ 2) • (A * B)‖ = ‖A * B‖ * t ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t), mul_comm]
  have hterm1 : ‖(NormedSpace.exp (t • A) - (1 + t • A)) * NormedSpace.exp (t • B)‖ ≤
      ((1 / 2 : ℝ) * ‖A‖ ^ 2 * Real.exp (R * ‖A‖) * M_B) * t ^ 2 := by
    calc ‖(NormedSpace.exp (t • A) - (1 + t • A)) * NormedSpace.exp (t • B)‖
        ≤ ‖NormedSpace.exp (t • A) - (1 + t • A)‖ * ‖NormedSpace.exp (t • B)‖ := norm_mul_le _ _
      _ ≤ (((1 / 2 : ℝ) * ‖A‖ ^ 2 * Real.exp (R * ‖A‖)) * t ^ 2) * M_B :=
          mul_le_mul hA hBnorm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hterm2 : ‖(1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B))‖ ≤
      (M_1A * ((1 / 2 : ℝ) * ‖B‖ ^ 2 * Real.exp (R * ‖B‖))) * t ^ 2 := by
    calc ‖(1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B))‖
        ≤ ‖(1 : Matrix ι ι ℂ) + t • A‖ * ‖NormedSpace.exp (t • B) - (1 + t • B)‖ :=
          norm_mul_le _ _
      _ ≤ M_1A * (((1 / 2 : ℝ) * ‖B‖ ^ 2 * Real.exp (R * ‖B‖)) * t ^ 2) :=
          mul_le_mul h1Anorm hB (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc ‖(NormedSpace.exp (t • A) - (1 + t • A)) * NormedSpace.exp (t • B) +
          (1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B)) +
          (t ^ 2) • (A * B) -
          (NormedSpace.exp (t • (A + B)) - (1 + t • (A + B)))‖
      ≤ ‖(NormedSpace.exp (t • A) - (1 + t • A)) * NormedSpace.exp (t • B) +
          (1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B)) +
          (t ^ 2) • (A * B)‖ +
        ‖NormedSpace.exp (t • (A + B)) - (1 + t • (A + B))‖ := norm_sub_le _ _
    _ ≤ (‖(NormedSpace.exp (t • A) - (1 + t • A)) * NormedSpace.exp (t • B)‖ +
          ‖(1 + t • A) * (NormedSpace.exp (t • B) - (1 + t • B))‖ +
          ‖(t ^ 2) • (A * B)‖) +
        ‖NormedSpace.exp (t • (A + B)) - (1 + t • (A + B))‖ := by
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ C * t ^ 2 := by
        dsimp only [C]
        linarith

/-- **Equation (34) (`utrott`)**: First-order Trotter step satisfies
`U_trot(dt) - exp(-i H_XXX dt) = O(dt²)` as `dt → 0` in Frobenius norm. -/
theorem xxxTrotterStep_isBigO (m : ℕ) :
    (fun dt : ℝ ↦ xxxTrotterStep m dt - timeEvolution (xxxHam m) dt) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) := by
  let A : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := -Complex.I • xxxHamEven m
  let B : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := -Complex.I • xxxHamOdd m
  obtain ⟨C, hC0, hC⟩ := norm_exp_mul_exp_sub_exp_add_le A B (show (0 : ℝ) ≤ 1 by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with dt hdt
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hdt
  have heq : xxxTrotterStep m dt - timeEvolution (xxxHam m) dt =
      NormedSpace.exp (dt • A) * NormedSpace.exp (dt • B) - NormedSpace.exp (dt • (A + B)) := by
    rw [xxxTrotterStep_eq_timeEvolution_mul, xxxHam_eq_add]
    unfold timeEvolution
    have hsmul : ∀ M : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ,
        (-Complex.I * (dt : ℂ)) • M = dt • (-Complex.I • M) := fun M ↦ by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    rw [hsmul, hsmul, hsmul, add_comm (xxxHamOdd m), smul_add]
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)]
  exact hC dt hdt.le

/-- Left-unitary invariance of the Frobenius norm. -/
private theorem frobenius_norm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    ‖U * X‖ = ‖X‖ := by
  have hsq : ‖U * X‖ ^ 2 = ‖X‖ ^ 2 := by
    have hdef : ∀ M : Matrix ι ι ℂ, ‖M‖ ^ 2 = ((Mᴴ * M).trace).re := fun M ↦ by
      rw [Matrix.frobenius_norm_def]
      have hnn : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdef, hdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U X]
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * X), norm_nonneg X]

/-- Right-unitary invariance of the Frobenius norm. -/
private theorem frobenius_norm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    ‖X * U‖ = ‖X‖ := by
  have hsq : ‖X * U‖ ^ 2 = ‖X‖ ^ 2 := by
    have hdef : ∀ M : Matrix ι ι ℂ, ‖M‖ ^ 2 = ((Mᴴ * M).trace).re := fun M ↦ by
      rw [Matrix.frobenius_norm_def]
      have hnn : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdef, hdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
  nlinarith [norm_nonneg (X * U), norm_nonneg X]

/-- Telescoping bound for powers of unitary matrices: `‖V^N - W^N‖_F ≤ N * ‖V - W‖_F`. -/
private theorem frobenius_norm_pow_sub_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ)
    (N : ℕ) :
    ‖V ^ N - W ^ N‖ ≤ (N : ℝ) * ‖V - W‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : V ^ (N + 1) - W ^ (N + 1) = V * (V ^ N - W ^ N) + (V - W) * W ^ N := by
      rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit]
    have h1 : ‖V * (V ^ N - W ^ N)‖ = ‖V ^ N - W ^ N‖ := frobenius_norm_unitary_mul hV _
    have h2 : ‖(V - W) * W ^ N‖ = ‖V - W‖ :=
      frobenius_norm_mul_unitary (pow_mem hW N) _
    calc ‖V * (V ^ N - W ^ N) + (V - W) * W ^ N‖
        ≤ ‖V * (V ^ N - W ^ N)‖ + ‖(V - W) * W ^ N‖ := norm_add_le _ _
      _ = ‖V ^ N - W ^ N‖ + ‖V - W‖ := by rw [h1, h2]
      _ ≤ (N : ℝ) * ‖V - W‖ + ‖V - W‖ := by gcongr
      _ = ((N + 1 : ℕ) : ℝ) * ‖V - W‖ := by push_cast; ring

/-- **Section 5.2 (`U(t) ≈ U_trot^N(t / N)`)**: `N`-step first-order Trotterization of the
`2m`-qubit Heisenberg XXX chain converges to `exp(-i H_XXX t)` at rate `O(t² / N)` in Frobenius
norm as `N → ∞`. -/
theorem tendsto_norm_xxxTrotterStep_pow_sub (m : ℕ) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ ‖(xxxTrotterStep m (t / (N : ℝ))) ^ N - timeEvolution (xxxHam m) t‖)
      atTop (𝓝 0) := by
  let A : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := -Complex.I • xxxHamEven m
  let B : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := -Complex.I • xxxHamOdd m
  obtain ⟨C, hC0, hC⟩ := norm_exp_mul_exp_sub_exp_add_le A B (abs_nonneg t)
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ C * t ^ 2 / (N : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hV_unit : xxxTrotterStep m (t / (N : ℝ)) ∈
        Matrix.unitaryGroup (Fin (2 * m) → Bool) ℂ := by
      rw [xxxTrotterStep_eq_timeEvolution_mul]
      exact Submonoid.mul_mem _
        (timeEvolution_mem_unitaryGroup (xxxHamEven_isHermitian m) _)
        (timeEvolution_mem_unitaryGroup (xxxHamOdd_isHermitian m) _)
    have hW_unit : timeEvolution (xxxHam m) (t / (N : ℝ)) ∈
        Matrix.unitaryGroup (Fin (2 * m) → Bool) ℂ :=
      timeEvolution_mem_unitaryGroup (xxxHam_isHermitian m) _
    have hpowW : (timeEvolution (xxxHam m) (t / (N : ℝ))) ^ N = timeEvolution (xxxHam m) t := by
      unfold timeEvolution
      rw [← Matrix.exp_nsmul]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hNne]
    rw [← hpowW]
    have htele := frobenius_norm_pow_sub_pow_le hV_unit hW_unit N
    have hdt_le : |t / (N : ℝ)| ≤ |t| := by
      rw [abs_div, abs_of_pos hNpos]
      exact div_le_self (abs_nonneg t) hN1
    have hstep : ‖xxxTrotterStep m (t / (N : ℝ)) - timeEvolution (xxxHam m) (t / (N : ℝ))‖ ≤
        C * (t / (N : ℝ)) ^ 2 := by
      have heq : xxxTrotterStep m (t / (N : ℝ)) - timeEvolution (xxxHam m) (t / (N : ℝ)) =
          NormedSpace.exp ((t / (N : ℝ)) • A) * NormedSpace.exp ((t / (N : ℝ)) • B) -
            NormedSpace.exp ((t / (N : ℝ)) • (A + B)) := by
        rw [xxxTrotterStep_eq_timeEvolution_mul, xxxHam_eq_add]
        unfold timeEvolution
        have hsmul : ∀ M : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ,
            (-Complex.I * ((t / (N : ℝ) : ℝ) : ℂ)) • M = (t / (N : ℝ)) • (-Complex.I • M) :=
          fun M ↦ by ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
        rw [hsmul, hsmul, hsmul, add_comm (xxxHamOdd m), smul_add]
      rw [heq]
      exact hC (t / (N : ℝ)) hdt_le
    calc ‖xxxTrotterStep m (t / (N : ℝ)) ^ N - timeEvolution (xxxHam m) (t / (N : ℝ)) ^ N‖
        ≤ (N : ℝ) * ‖xxxTrotterStep m (t / (N : ℝ)) - timeEvolution (xxxHam m) (t / (N : ℝ))‖ :=
          htele
      _ ≤ (N : ℝ) * (C * (t / (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hstep hNpos.le
      _ = C * t ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']
  · exact tendsto_const_div_atTop_nhds_zero_nat (C * t ^ 2)

/-- **Section 5.2**: Matrix convergence `U_trot(t / N)^N → exp(-i H_XXX t)` as `N → ∞`. -/
theorem tendsto_xxxTrotterStep_pow (m : ℕ) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ (xxxTrotterStep m (t / (N : ℝ))) ^ N) atTop
      (𝓝 (timeEvolution (xxxHam m) t)) := by
  have hnorm := tendsto_norm_xxxTrotterStep_pow_sub m t
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ Matrix.norm_apply_le_frobenius_norm
      ((xxxTrotterStep m (t / (N : ℝ))) ^ N - timeEvolution (xxxHam m) t) i j) hnorm

end Papers.arxiv_2210_09191

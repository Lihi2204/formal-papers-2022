module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2212_13859.Model
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous `Y-Y` Twisted Quantum Walk and Dispersion Emergence

Formalization of Section 3 (`sec:app1`, `main.tex:155-285`) of Nicolas Jolly and
Giuseppe Di Molfetta, *Twisted quantum walks, generalised Dirac equation and Fermion doubling*
(`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.coinAlphaYY`, `coinBetaYY`, `twistY`, `walkGY`, `walkYY`:
  homogeneous `Y-Y` twist parameterization and evolution operator `U_{YY} = M G_Y²` (Eq. 163,
  180-190).
- `Papers.arxiv_2212_13859.d0YY`: exact trace half `tr(U_{YY}) / 2` in the massless case
  (repaired Eq. 217-222 with `sin(4α)`).
- `Papers.arxiv_2212_13859.walkYYScaled`, `hamiltonianYY`: `ε`-scaled walk operator and
  generalized Dirac-Schrödinger continuous-limit Hamiltonian
  `H_c = -(m/2) σ_z + k (-2 α₁ + k sin θ) σ_y` (Eq. 239-265).

## Main results

- `coinAlphaYY_entries`, `coinAlphaYY_eq_sigmaY_mul_rotX_neg`,
  `coinAlphaYY_eq_sigmaY_mul_rotX_false`: matrix entries, repaired identity `C_α = σ_y R_x(-2α)`,
  and counterexample to literal Eq. 183 (`σ_y R_x(2α)`).
- `trace_half_walkYY_eq`, `d0YY_literal_sqrt_false`: exact trace formula, coincidence with Eq. 220
  when `sin(4α) ≥ 0`, and counterexample when `sin(4α) < 0`.
- `d0YY_add_pi`, `d0YY_symmetric_iff`: Brillouin-zone `π`-periodicity and exact `k`-symmetry
  characterization `sin(4α) sin(θ) = 0`.
- `tendsto_arccos_one_sub_div_sqrt`, `tendsto_one_sub_d0YY_div_sq`,
  `tendsto_effectiveSpectrum_walkYY`, `tendsto_continuousHamiltonian_walkYY`: rigorous `ε → 0⁺`
  continuous limits for `d_0`, effective spectrum, and matrix Hamiltonian (Eq. 252-265).
- `hasDerivAt_continuousEvolutionYY`: exact unitary solution of `i ∂_t Ψ = H_c Ψ` (Eq. 269).
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Filter Matrix Topology

private theorem cos_two_mul_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  linarith [Real.cos_two_mul' x, Real.cos_sq_add_sin_sq x]

/-- Coin operator `C_α = C(π/2, -π - 2α, π/2, -3π/2)` for the homogeneous `Y-Y` walk
(Section 3, Eq. 180). -/
noncomputable def coinAlphaYY (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  coinOp (Real.pi / 2) (-Real.pi - 2 * α) (Real.pi / 2) (-3 * Real.pi / 2)

/-- Coin operator `C_β = C(0, -2π - 2α, π/2, -π/2)` for the homogeneous `Y-Y` walk
(Section 3, Eq. 184). -/
noncomputable def coinBetaYY (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  coinOp 0 (-2 * Real.pi - 2 * α) (Real.pi / 2) (-Real.pi / 2)

/-- Homogeneous `Y`-twist operator `T = R_y(θ)` (Section 3, Eq. 189). -/
noncomputable def twistY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotY θ

/-- One-period operator `G_Y = W_β W_α` for the homogeneous `Y-Y` walk. -/
noncomputable def walkGY (α θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twistedWalkG (twistY θ) (coinAlphaYY α) (coinBetaYY α) k

/-- Full two-step evolution operator `U_{YY} = M(μ) G_Y²` (Section 3, Eq. 163). -/
noncomputable def walkYY (μ α θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  massOp μ * (walkGY α θ k) ^ 2

private theorem cexp_I_mul_pi_div_two :
    Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
  have h : I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I := mul_comm _ _
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem cexp_I_mul_pi :
    Complex.exp (I * (Real.pi : ℂ)) = -1 := by
  have h : I * (Real.pi : ℂ) = (Real.pi : ℂ) * I := mul_comm _ _
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi, Real.sin_pi]
  simp

private theorem cexp_neg_I_mul_pi_div_two :
    Complex.exp (-I * ((Real.pi / 2 : ℝ) : ℂ)) = -I := by
  have h : -I * ((Real.pi / 2 : ℝ) : ℂ) = (-(Real.pi / 2) : ℝ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem cexp_neg_I_mul_pi :
    Complex.exp (-I * (Real.pi : ℂ)) = -1 := by
  have h : -I * (Real.pi : ℂ) = (-Real.pi : ℝ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  simp

/-- Explicit matrix entries of `coinAlphaYY α` (Section 3, Eq. 180-181). -/
theorem coinAlphaYY_entries (α : ℝ) :
    coinAlphaYY α = Matrix.of
      ![![(Real.sin α : ℂ), -I * (Real.cos α : ℂ)],
        ![I * (Real.cos α : ℂ), -(Real.sin α : ℂ)]] := by
  rw [coinAlphaYY, coinOp_entries]
  have h1 : (-Real.pi - 2 * α) / 2 = -(α + Real.pi / 2) := by ring
  have h2 : (Real.pi / 2 + -3 * Real.pi / 2) / 2 = -(Real.pi / 2) := by ring
  have h3 : (Real.pi / 2 - -3 * Real.pi / 2) / 2 = Real.pi := by ring
  have h4 : (-(Real.pi / 2) + -3 * Real.pi / 2) / 2 = -Real.pi := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_neg, Real.sin_add_pi_div_two]
  have he1 : Complex.exp (-I * ((-(Real.pi / 2) : ℝ) : ℂ)) = I := by
    have : -I * ((-(Real.pi / 2) : ℝ) : ℂ) = I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, cexp_I_mul_pi_div_two]
  have he2 : Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
    have : I * ((-(Real.pi / 2) : ℝ) : ℂ) = -I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, cexp_neg_I_mul_pi_div_two]
  have he3 : Complex.exp (I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have : I * ((-Real.pi : ℝ) : ℂ) = -I * (Real.pi : ℂ) := by push_cast; ring
    rw [this, cexp_neg_I_mul_pi]
  rw [cexp_I_mul_pi_div_two, cexp_I_mul_pi, he1, he2, he3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_neg]
  · calc I * (-(Real.sin α : ℂ) * I) = -(I ^ 2) * (Real.sin α : ℂ) := by ring
      _ = (Real.sin α : ℂ) := by rw [I_sq]; ring
  · ring
  · ring
  · calc I * (-(Real.sin α : ℂ) * -I) = I ^ 2 * (Real.sin α : ℂ) := by ring
      _ = -(Real.sin α : ℂ) := by rw [I_sq]; ring

/-- Repaired identity for Section 3, Eq. 183: `C_α(α) = σ_y R_x(-2α)`. -/
theorem coinAlphaYY_eq_sigmaY_mul_rotX_neg (α : ℝ) :
    coinAlphaYY α = sigmaY * rotX (-2 * α) := by
  have hdiv : -2 * α / 2 = -α := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, coinAlphaYY_entries, sigmaY_entries, rotX_entries, hdiv,
      Real.cos_neg, Real.sin_neg, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, zero_mul, add_zero, zero_add, Complex.ofReal_neg]
  · calc (Real.sin α : ℂ) = -(I ^ 2) * (Real.sin α : ℂ) := by rw [I_sq]; ring
      _ = -I * (-I * -(Real.sin α : ℂ)) := by ring
  · calc -(Real.sin α : ℂ) = I ^ 2 * (Real.sin α : ℂ) := by rw [I_sq]; ring
      _ = I * (-I * -(Real.sin α : ℂ)) := by ring

/-- Counterexample to the literal sign in Section 3, Eq. 183 (`C_α = σ_y R_x(2α)`):
at `α = π / 4`, `C_α(π/4) ≠ σ_y R_x(2 * (π/4))`. -/
theorem coinAlphaYY_eq_sigmaY_mul_rotX_false :
    coinAlphaYY (Real.pi / 4) ≠ sigmaY * rotX (2 * (Real.pi / 4)) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
  have hdiv : 2 * (Real.pi / 4) / 2 = Real.pi / 4 := by ring
  simp only [coinAlphaYY_entries, sigmaY_entries, rotX_entries, hdiv, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, zero_mul,
    zero_add] at h00
  have hrhs : (-I * (-I * (Real.sin (Real.pi / 4) : ℂ))).re = -Real.sin (Real.pi / 4) := by
    have : -I * (-I * (Real.sin (Real.pi / 4) : ℂ)) = -(Real.sin (Real.pi / 4) : ℂ) := by
      calc -I * (-I * (Real.sin (Real.pi / 4) : ℂ)) = I ^ 2 * (Real.sin (Real.pi / 4) : ℂ) := by
            ring
        _ = -(Real.sin (Real.pi / 4) : ℂ) := by rw [I_sq]; ring
    rw [this]
    simp
  rw [hrhs, Complex.ofReal_re, Real.sin_pi_div_four] at h00
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  linarith

/-- Explicit matrix entries of `coinBetaYY α` (Section 3, Eq. 184-185). -/
theorem coinBetaYY_entries (α : ℝ) :
    coinBetaYY α = Matrix.of
      ![![-(Real.cos α : ℂ), -I * (Real.sin α : ℂ)],
        ![-I * (Real.sin α : ℂ), -(Real.cos α : ℂ)]] := by
  rw [coinBetaYY, coinOp_entries]
  have h1 : (-2 * Real.pi - 2 * α) / 2 = -(α + Real.pi) := by ring
  have h2 : (Real.pi / 2 + -Real.pi / 2) / 2 = 0 := by ring
  have h3 : (Real.pi / 2 - -Real.pi / 2) / 2 = Real.pi / 2 := by ring
  have h4 : (-(Real.pi / 2) + -Real.pi / 2) / 2 = -(Real.pi / 2) := by ring
  rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_add_pi, Real.sin_neg, Real.sin_add_pi]
  have he4 : Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
    have : I * ((-(Real.pi / 2) : ℝ) : ℂ) = -I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, cexp_neg_I_mul_pi_div_two]
  rw [cexp_I_mul_pi_div_two, he4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      Complex.ofReal_neg, neg_neg] <;> ring

/-- Exact identity for Section 3, Eq. 187: `C_β(α) = -R_x(-2α)`. -/
theorem coinBetaYY_eq_neg_rotX_neg (α : ℝ) :
    coinBetaYY α = -rotX (-2 * α) := by
  have hdiv : -2 * α / 2 = -α := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, coinBetaYY_entries, rotX_entries, Matrix.neg_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiv, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg] <;> ring

/-- `coinAlphaYY α ∈ U(2)`. -/
theorem coinAlphaYY_mem_unitaryGroup (α : ℝ) :
    coinAlphaYY α ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  coinOp_mem_unitaryGroup _ _ _ _

/-- `coinBetaYY α ∈ U(2)`. -/
theorem coinBetaYY_mem_unitaryGroup (α : ℝ) :
    coinBetaYY α ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  coinOp_mem_unitaryGroup _ _ _ _

/-- `det(coinAlphaYY α) = -1`. -/
@[simp] theorem det_coinAlphaYY (α : ℝ) : (coinAlphaYY α).det = -1 := by
  rw [coinAlphaYY, det_coinOp]
  have hpi : 2 * I * ((Real.pi / 2 : ℝ) : ℂ) = I * (Real.pi : ℂ) := by push_cast; ring
  rw [hpi, cexp_I_mul_pi]

/-- `det(coinBetaYY α) = 1`. -/
@[simp] theorem det_coinBetaYY (α : ℝ) : (coinBetaYY α).det = 1 := by
  rw [coinBetaYY, det_coinOp]
  simp

/-- Expansion of `walkGY` as `twistedWalkG (rotY θ) (coinAlphaYY α) (coinBetaYY α) k`. -/
theorem walkGY_eq (α θ k : ℝ) :
    walkGY α θ k = twistedWalkG (rotY θ) (coinAlphaYY α) (coinBetaYY α) k := by rfl

/-- Expansion of `walkYY` as `massOp μ * (walkGY α θ k) ^ 2`. -/
theorem walkYY_eq (μ α θ k : ℝ) :
    walkYY μ α θ k = massOp μ * (walkGY α θ k) ^ 2 := by rfl

/-- `walkYY μ α θ k ∈ U(2)`. -/
theorem walkYY_mem_unitaryGroup (μ α θ k : ℝ) :
    walkYY μ α θ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hG : walkGY α θ k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    twistedWalkG_mem_unitaryGroup (rotY_mem_unitaryGroup θ) (coinOp_mem_unitaryGroup _ _ _ _)
      (coinOp_mem_unitaryGroup _ _ _ _) k
  exact Submonoid.mul_mem _ (massOp_mem_unitaryGroup μ) (Submonoid.pow_mem _ hG 2)

/-- `det(G_Y) = -1`. -/
@[simp] theorem det_walkGY (α θ k : ℝ) : (walkGY α θ k).det = -1 := by
  rw [walkGY, twistY, det_twistedWalkG (rotY_mem_unitaryGroup θ) k, coinAlphaYY, coinBetaYY,
    det_coinOp, det_coinOp]
  have hpi : 2 * I * ((Real.pi / 2 : ℝ) : ℂ) = I * (Real.pi : ℂ) := by push_cast; ring
  rw [hpi, cexp_I_mul_pi]
  simp

/-- `det(U_{YY}) = 1` (Section 3, line 210). -/
@[simp] theorem det_walkYY (μ α θ k : ℝ) : (walkYY μ α θ k).det = 1 := by
  simp [walkYY, Matrix.det_mul, Matrix.det_pow, det_walkGY]

/-- Cayley–Hamilton identity for any `2 × 2` complex matrix: `M² = tr(M) • M - det(M) • 1`. -/
theorem matrix_fin_two_sq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Exact identity `G_Y² - 1 = tr(G_Y) • G_Y` following from Cayley–Hamilton and `det G_Y = -1`. -/
theorem walkGY_sq_sub_one (α θ k : ℝ) :
    (walkGY α θ k) ^ 2 - 1 = (walkGY α θ k).trace • walkGY α θ k := by
  rw [matrix_fin_two_sq, det_walkGY]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- At `α = 0, k = 0`, `G_Y(0, θ, 0) = -σ_y`. -/
theorem walkGY_zero (θ : ℝ) : walkGY 0 θ 0 = -sigmaY := by
  rw [walkGY, twistY, twistedWalkG_zero (rotY_mem_unitaryGroup θ)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coinBetaYY_entries, coinAlphaYY_entries, sigmaY_entries, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Product of `coinBetaYY 0` and `coinAlphaYY 0` equals `-σ_y`. -/
theorem coinBetaYY_zero_mul_coinAlphaYY_zero :
    coinBetaYY 0 * coinAlphaYY 0 = -sigmaY := by
  have h := walkGY_zero 0
  rwa [walkGY, twistY, twistedWalkG_zero (rotY_mem_unitaryGroup 0)] at h

/-- Explicit trace of the one-period operator `G_Y`:
`tr(G_Y) = 2 i sin k (-sin(2α) cos k + cos(2α) sin θ sin k)`. -/
theorem trace_walkGY (α θ k : ℝ) :
    (walkGY α θ k).trace =
      2 * I * ((Real.sin k *
        (-Real.sin (2 * α) * Real.cos k +
          Real.cos (2 * α) * Real.sin θ * Real.sin k) : ℝ) : ℂ) := by
  have hshift := shiftOp_eq_cos_add_sin k
  have hrot : (twistY θ)ᴴ * shiftOp k * twistY θ =
      (Real.cos k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (I * (Real.sin k : ℂ)) •
        ((Real.cos θ : ℂ) • sigmaZ - (Real.sin θ : ℂ) • sigmaX) := by
    rw [twistY, rotY_conjTranspose, hshift, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, rotY_mul, neg_add_cancel, rotY_zero,
      rotY_neg_mul_sigmaZ_mul_rotY]
  have hGY : walkGY α θ k =
      ((Real.cos k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (I * (Real.sin k : ℂ)) •
          ((Real.cos θ : ℂ) • sigmaZ - (Real.sin θ : ℂ) • sigmaX)) *
      coinBetaYY α *
      (((Real.cos k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (I * (Real.sin k : ℂ)) • sigmaZ) * coinAlphaYY α) := by
    rw [walkGY, twistedWalkG_eq_mul, hrot, hshift]
  rw [hGY, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    sigmaZ_entries, sigmaX_entries, coinAlphaYY_entries, coinBetaYY_entries, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub]
  apply Complex.ext
  · simp [-Complex.ofReal_pow, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · simp [-Complex.ofReal_pow, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Real.sin_two_mul, Real.cos_two_mul']
    ring

/-- Repaired exact formula for `d_0 = tr(U_{YY}) / 2` at `m = 0` (Section 3, Eq. 217-222,
replacing `√(1 - cos²(4α))` by `sin(4α)` so the identity holds for all `α ∈ ℝ`). -/
noncomputable def d0YY (α θ k : ℝ) : ℝ :=
  let A := Real.cos (4 * α)
  let B := Real.sin θ
  (11 - A) / 16 + Real.cos (2 * k) * ((1 + A) / 4) +
    Real.cos (4 * k) * ((1 - 3 * A) / 16) +
    Real.sin k ^ 4 * ((1 + A) / 2) * (1 - 2 * B ^ 2) +
    Real.sin k ^ 3 * Real.cos k * (2 * B * Real.sin (4 * α))

/-- Exact factored form `1 - d_0^{YY}(α, θ, k) = 2 sin²k (sin(2α) cos k - cos(2α) sin θ sin k)²`.
-/
theorem one_sub_d0YY_eq (α θ k : ℝ) :
    1 - d0YY α θ k =
      2 * Real.sin k ^ 2 *
        (Real.sin (2 * α) * Real.cos k - Real.cos (2 * α) * Real.sin θ * Real.sin k) ^ 2 := by
  dsimp only [d0YY]
  have h4a : Real.cos (4 * α) = 2 * Real.cos (2 * α) ^ 2 - 1 := by
    rw [show (4 : ℝ) * α = 2 * (2 * α) by ring, Real.cos_two_mul]
  have hs4a : Real.sin (4 * α) = 2 * Real.sin (2 * α) * Real.cos (2 * α) := by
    rw [show (4 : ℝ) * α = 2 * (2 * α) by ring, Real.sin_two_mul]
  have hc2k : Real.cos (2 * k) = 1 - 2 * Real.sin k ^ 2 := cos_two_mul_eq_one_sub_two_sin_sq k
  have hc4k : Real.cos (4 * k) = 1 - 8 * Real.sin k ^ 2 + 8 * Real.sin k ^ 4 := by
    rw [show (4 : ℝ) * k = 2 * (2 * k) by ring, Real.cos_two_mul, hc2k]
    ring
  have hcsa : Real.cos (2 * α) ^ 2 + Real.sin (2 * α) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * α)
  have hcsk : Real.cos k ^ 2 + Real.sin k ^ 2 = 1 := Real.cos_sq_add_sin_sq k
  rw [h4a, hs4a, hc2k, hc4k]
  linear_combination
    -2 * Real.sin k ^ 2 * Real.cos k ^ 2 * hcsa -
    2 * Real.sin k ^ 2 * (1 - Real.cos (2 * α) ^ 2) * hcsk

/-- Exact trace identity for the massless homogeneous `Y-Y` walk (repaired Section 3, Eq. 217-222):
`tr(U_{YY}) / 2 = d0YY α θ k`. -/
theorem trace_half_walkYY_eq (α θ k : ℝ) :
    (walkYY 0 α θ k).trace / 2 = (d0YY α θ k : ℂ) := by
  have hsq : (walkGY α θ k) ^ 2 = (walkGY α θ k).trace • walkGY α θ k + 1 := by
    have h := walkGY_sq_sub_one α θ k
    calc (walkGY α θ k) ^ 2 = ((walkGY α θ k) ^ 2 - 1) + 1 := by abel
      _ = (walkGY α θ k).trace • walkGY α θ k + 1 := by rw [h]
  rw [walkYY, massOp_zero, one_mul, hsq, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, trace_walkGY]
  have hd : d0YY α θ k = 1 - 2 * Real.sin k ^ 2 *
      (Real.sin (2 * α) * Real.cos k - Real.cos (2 * α) * Real.sin θ * Real.sin k) ^ 2 := by
    linarith [one_sub_d0YY_eq α θ k]
  rw [hd]
  set y : ℝ := Real.sin k *
    (-Real.sin (2 * α) * Real.cos k + Real.cos (2 * α) * Real.sin θ * Real.sin k)
  have hy2 : 1 - 2 * Real.sin k ^ 2 *
      (Real.sin (2 * α) * Real.cos k - Real.cos (2 * α) * Real.sin θ * Real.sin k) ^ 2 =
      1 - 2 * y ^ 2 := by
    dsimp only [y]; ring
  rw [hy2]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  calc (2 * I * (y : ℂ) * (2 * I * (y : ℂ)) + 2) / 2
      = 2 * (I ^ 2) * (y : ℂ) ^ 2 + 1 := by ring
    _ = 1 - 2 * (y : ℂ) ^ 2 := by rw [I_sq]; ring

/-- When `sin(4α) ≥ 0`, `d0YY` coincides with the literal square-root expression of Eq. 220
in Section 3. -/
theorem trace_half_walkYY_eq_literal_sqrt {α : ℝ} (hα : 0 ≤ Real.sin (4 * α)) (θ k : ℝ) :
    (walkYY 0 α θ k).trace / 2 =
      (((11 - Real.cos (4 * α)) / 16 +
        Real.cos (2 * k) * ((1 + Real.cos (4 * α)) / 4) +
        Real.cos (4 * k) * ((1 - 3 * Real.cos (4 * α)) / 16) +
        Real.sin k ^ 4 * ((1 + Real.cos (4 * α)) / 2) * (1 - 2 * Real.sin θ ^ 2) +
        Real.sin k ^ 3 * Real.cos k *
          (2 * Real.sin θ * Real.sqrt (1 - Real.cos (4 * α) ^ 2)) : ℝ) : ℂ) := by
  rw [trace_half_walkYY_eq]
  congr 1
  have hsq : 1 - Real.cos (4 * α) ^ 2 = Real.sin (4 * α) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (4 * α)]
  rw [hsq, Real.sqrt_sq hα]
  rfl

/-- Counterexample to the literal square-root formula of Section 3, Eq. 220 when `sin(4α) < 0`:
at `α = 3π/8, θ = π/2, k = π/4`, `√(1 - cos²(4α)) = +1 ≠ -1 = sin(4α)`. -/
theorem d0YY_literal_sqrt_false :
    let α := 3 * Real.pi / 8
    let θ := Real.pi / 2
    let k := Real.pi / 4
    (walkYY 0 α θ k).trace / 2 ≠
      (((11 - Real.cos (4 * α)) / 16 +
        Real.cos (2 * k) * ((1 + Real.cos (4 * α)) / 4) +
        Real.cos (4 * k) * ((1 - 3 * Real.cos (4 * α)) / 16) +
        Real.sin k ^ 4 * ((1 + Real.cos (4 * α)) / 2) * (1 - 2 * Real.sin θ ^ 2) +
        Real.sin k ^ 3 * Real.cos k *
          (2 * Real.sin θ * Real.sqrt (1 - Real.cos (4 * α) ^ 2)) : ℝ) : ℂ) := by
  intro α θ k h
  rw [trace_half_walkYY_eq] at h
  have hreal : d0YY α θ k =
      (11 - Real.cos (4 * α)) / 16 +
        Real.cos (2 * k) * ((1 + Real.cos (4 * α)) / 4) +
        Real.cos (4 * k) * ((1 - 3 * Real.cos (4 * α)) / 16) +
        Real.sin k ^ 4 * ((1 + Real.cos (4 * α)) / 2) * (1 - 2 * Real.sin θ ^ 2) +
        Real.sin k ^ 3 * Real.cos k *
          (2 * Real.sin θ * Real.sqrt (1 - Real.cos (4 * α) ^ 2)) :=
    Complex.ofReal_injective h
  dsimp only [d0YY] at hreal
  have h4a : 4 * α = 3 * Real.pi / 2 := by dsimp only [α]; ring
  have hsin4a : Real.sin (4 * α) = -1 := by
    rw [h4a, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hcos4a : Real.cos (4 * α) = 0 := by
    rw [h4a, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsinth : Real.sin θ = 1 := Real.sin_pi_div_two
  have hsink : Real.sin k = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcosk : Real.cos k = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  rw [hsin4a, hcos4a, hsinth, hsink, hcosk] at hreal
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (Real.sqrt 2 / 2) ^ 3 * (Real.sqrt 2 / 2) = 1 / 4 := by
    calc (Real.sqrt 2 / 2) ^ 3 * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
      _ = 2 ^ 2 / 16 := by rw [hsq2]
      _ = 1 / 4 := by norm_num
  simp only [sq, mul_zero, sub_zero, Real.sqrt_one] at hreal
  linarith [hprod]

/-! ### Brillouin zone periodicity and `k`-symmetry (Section 3, lines 226-227) -/

/-- Trigonometric identity from Section 3, line 226:
`sin⁴ u = (1/8) (3 - 4 cos(2u) + cos(4u))`. -/
theorem sin_pow_four_eq (u : ℝ) :
    Real.sin u ^ 4 = (1 / 8 : ℝ) * (3 - 4 * Real.cos (2 * u) + Real.cos (4 * u)) := by
  have hc2 := cos_two_mul_eq_one_sub_two_sin_sq u
  have hc4 : Real.cos (4 * u) = 2 * Real.cos (2 * u) ^ 2 - 1 := by
    rw [show (4 : ℝ) * u = 2 * (2 * u) by ring, Real.cos_two_mul]
  rw [hc4, hc2]
  ring

/-- Trigonometric identity from Section 3, line 226:
`sin³ u cos u = (1/8) (2 sin(2u) - sin(4u))`. -/
theorem sin_cube_mul_cos_eq (u : ℝ) :
    Real.sin u ^ 3 * Real.cos u = (1 / 8 : ℝ) * (2 * Real.sin (2 * u) - Real.sin (4 * u)) := by
  have hs2 := Real.sin_two_mul u
  have hc2 := cos_two_mul_eq_one_sub_two_sin_sq u
  have hs4 : Real.sin (4 * u) = 2 * Real.sin (2 * u) * Real.cos (2 * u) := by
    rw [show (4 : ℝ) * u = 2 * (2 * u) by ring, Real.sin_two_mul]
  rw [hs4, hs2, hc2]
  ring

/-- Brillouin zone `π`-periodicity of `d0YY` (Section 3, line 226):
`d0YY α θ (k + π) = d0YY α θ k`, so the Brillouin zone is `[-π/2, π/2]`. -/
theorem d0YY_add_pi (α θ k : ℝ) : d0YY α θ (k + Real.pi) = d0YY α θ k := by
  dsimp only [d0YY]
  have h2 : Real.cos (2 * (k + Real.pi)) = Real.cos (2 * k) := by
    rw [show 2 * (k + Real.pi) = 2 * k + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have h4 : Real.cos (4 * (k + Real.pi)) = Real.cos (4 * k) := by
    rw [show 4 * (k + Real.pi) = 4 * k + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  rw [h2, h4, Real.sin_add_pi, Real.cos_add_pi]
  ring

/-- Exact `k`-symmetry characterization for the homogeneous `Y-Y` walk (Section 3, lines 226-227):
`d0YY` is symmetric under `k ↦ -k` if and only if `sin(4α) sin(θ) = 0`. -/
theorem d0YY_symmetric_iff (α θ : ℝ) :
    (∀ k : ℝ, d0YY α θ (-k) = d0YY α θ k) ↔ Real.sin (4 * α) * Real.sin θ = 0 := by
  have hdiff : ∀ k : ℝ,
      d0YY α θ k - d0YY α θ (-k) =
        4 * Real.sin k ^ 3 * Real.cos k * (Real.sin (4 * α) * Real.sin θ) := by
    intro k
    dsimp only [d0YY]
    rw [show 2 * -k = -(2 * k) by ring, show 4 * -k = -(4 * k) by ring,
      Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.cos_neg]
    ring
  constructor
  · intro hsym
    have h := hdiff (Real.pi / 4)
    rw [hsym (Real.pi / 4), sub_self, Real.sin_pi_div_four, Real.cos_pi_div_four] at h
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod : 4 * (Real.sqrt 2 / 2) ^ 3 * (Real.sqrt 2 / 2) = 1 := by
      calc 4 * (Real.sqrt 2 / 2) ^ 3 * (Real.sqrt 2 / 2)
          = (Real.sqrt 2 ^ 2) ^ 2 / 4 := by ring
        _ = 2 ^ 2 / 4 := by rw [hsq2]
        _ = 1 := by norm_num
    rw [hprod, one_mul] at h
    exact h.symm
  · intro h0 k
    have h := hdiff k
    rw [h0, mul_zero] at h
    linarith

/-! ### Continuous limit `ε → 0⁺` (Section 3, Eq. 239-271) -/

/-- `ε`-scaled homogeneous `Y-Y` walk operator (Section 3, Eq. 239-246):
`Δ_t = ε`, `k_disc = √ε k`, `α = √ε α₁`, `μ = m ε`. -/
noncomputable def walkYYScaled (m α₁ θ k ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  walkYY (m * ε) (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)

/-- Expansion of `walkYYScaled` in terms of `walkYY`. -/
theorem walkYYScaled_eq (m α₁ θ k ε : ℝ) :
    walkYYScaled m α₁ θ k ε = walkYY (m * ε) (Real.sqrt ε * α₁) θ (Real.sqrt ε * k) := by rfl

/-- Generalized Dirac–Schrödinger continuous-limit Hamiltonian of the homogeneous `Y-Y` walk
(Section 3, Eq. 261-265):
`H_c = -(m/2) σ_z + k (-2 α₁ + k sin θ) σ_y`. -/
noncomputable def hamiltonianYY (m α₁ θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(m / 2 : ℝ) : ℂ) • sigmaZ + ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) • sigmaY

/-- Expansion of `hamiltonianYY` in the Pauli basis. -/
theorem hamiltonianYY_eq (m α₁ θ k : ℝ) :
    hamiltonianYY m α₁ θ k =
      (-(m / 2 : ℝ) : ℂ) • sigmaZ + ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) • sigmaY := by
  rfl

/-- Explicit matrix entries of `hamiltonianYY` matching Section 3, Eq. 261-262. -/
theorem hamiltonianYY_entries (m α₁ θ k : ℝ) :
    hamiltonianYY m α₁ θ k = Matrix.of
      ![![(-(m / 2 : ℝ) : ℂ), -I * ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ)],
        ![I * ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ), ((m / 2 : ℝ) : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hamiltonianYY, sigmaZ_entries, sigmaY_entries] <;> ring

/-- `hamiltonianYY` is Hermitian. -/
theorem isHermitian_hamiltonianYY (m α₁ θ k : ℝ) :
    (hamiltonianYY m α₁ θ k).IsHermitian := by
  have h : hamiltonianYY m α₁ θ k =
      TauCeti.pauli ![0, k * (-2 * α₁ + k * Real.sin θ), -(m / 2)] := by
    rw [pauli_eq_linear_comb]
    simp only [hamiltonianYY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, Complex.ofReal_neg,
      zero_smul, zero_add]
    abel
  rw [h]
  exact TauCeti.isHermitian_pauli _

/-- Squared dispersion relation of `hamiltonianYY`:
`H_c² = ((m/2)² + k² (-2 α₁ + k sin θ)²) I₂`, giving eigenvalues
`± √((m/2)² + k² (2 α₁ - k sin θ)²)` (Section 3, Eq. 254, 273). -/
theorem hamiltonianYY_sq (m α₁ θ k : ℝ) :
    (hamiltonianYY m α₁ θ k) ^ 2 =
      ((((m / 2) ^ 2 + (k * (-2 * α₁ + k * Real.sin θ)) ^ 2 : ℝ) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : hamiltonianYY m α₁ θ k =
      TauCeti.pauli ![0, k * (-2 * α₁ + k * Real.sin θ), -(m / 2)] := by
    rw [pauli_eq_linear_comb]
    simp only [hamiltonianYY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, Complex.ofReal_neg,
      zero_smul, zero_add]
    abel
  rw [sq, h, TauCeti.pauli_mul_self]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  ring

/-- Limit `arccos(1 - u) / √(2u) → 1` as `u → 0⁺` (Section 3, Eq. 253). -/
theorem tendsto_arccos_one_sub_div_sqrt :
    Tendsto (fun u : ℝ ↦ Real.arccos (1 - u) / Real.sqrt (2 * u)) (𝓝[>] 0) (𝓝 1) := by
  have hsin_div : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
    have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
    simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using hderiv
  have hhalf : Tendsto (fun u : ℝ ↦ Real.arccos (1 - u) / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun u : ℝ ↦ Real.arccos (1 - u) / 2) 0 := by fun_prop
      have ht : Tendsto (fun u : ℝ ↦ Real.arccos (1 - u) / 2) (𝓝[>] 0)
          (𝓝 (Real.arccos (1 - (0 : ℝ)) / 2)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with u hu
      have hpos : 0 < Real.arccos (1 - u) := by
        have hlt : 1 - u < 1 := by linarith [hu.1]
        have hle : -1 ≤ 1 - u := by linarith [hu.2]
        rw [← Real.arccos_one]
        exact Real.arccos_lt_arccos hle hlt le_rfl
      change 0 < Real.arccos (1 - u) / 2
      linarith
  have hinv : Tendsto (fun u : ℝ ↦ (Real.sin (Real.arccos (1 - u) / 2) /
      (Real.arccos (1 - u) / 2))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hsin_div.comp hhalf).inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with u hu
  have hcos : Real.cos (Real.arccos (1 - u)) = 1 - u :=
    Real.cos_arccos (by linarith [hu.2]) (by linarith [hu.1])
  have h2u : 2 * u = (2 * Real.sin (Real.arccos (1 - u) / 2)) ^ 2 := by
    have hdouble := cos_two_mul_eq_one_sub_two_sin_sq (Real.arccos (1 - u) / 2)
    rw [show 2 * (Real.arccos (1 - u) / 2) = Real.arccos (1 - u) by ring, hcos] at hdouble
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos (1 - u) / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith [Real.arccos_nonneg (1 - u)]
    · linarith [Real.arccos_le_pi (1 - u), Real.pi_pos]
  rw [h2u, Real.sqrt_sq (by linarith)]
  field_simp

/-- Helper: `sin(c * √ε) / √ε → c` as `ε → 0⁺`. -/
theorem tendsto_sin_mul_sqrt_div_sqrt (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.sin (c * Real.sqrt ε) / Real.sqrt ε) (𝓝[>] 0) (𝓝 c) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.mpr hε
  have hslope : Tendsto (fun s : ℝ ↦ Real.sin (c * s) / s) (𝓝[>] 0) (𝓝 c) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) c 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have h2 := (Real.hasDerivAt_sin (c * 0)).comp 0 h1
      simpa [Function.comp_def] using h2
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  exact hslope.comp hsqrt

/-- Exact leading-order Taylor expansion of `1 - d_0^{YY}` as `ε → 0⁺` (Section 3, Eq. 252):
`(1 - d_0^{YY}(√ε α₁, θ, √ε k)) / ε² → 2 k² (2 α₁ - k sin θ)²`. -/
theorem tendsto_one_sub_d0YY_div_sq (α₁ θ k : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2)) := by
  have hsk := tendsto_sin_mul_sqrt_div_sqrt k
  have hsa := tendsto_sin_mul_sqrt_div_sqrt (2 * α₁)
  have hck : Tendsto (fun ε : ℝ ↦ Real.cos (Real.sqrt ε * k)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.cos (Real.sqrt ε * k)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hca : Tendsto (fun ε : ℝ ↦ Real.cos (2 * (Real.sqrt ε * α₁))) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.cos (2 * (Real.sqrt ε * α₁))) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun ε : ℝ ↦
      2 * (Real.sin (k * Real.sqrt ε) / Real.sqrt ε) ^ 2 *
        ((Real.sin (2 * α₁ * Real.sqrt ε) / Real.sqrt ε) * Real.cos (Real.sqrt ε * k) -
          Real.cos (2 * (Real.sqrt ε * α₁)) * Real.sin θ *
            (Real.sin (k * Real.sqrt ε) / Real.sqrt ε)) ^ 2)
      (𝓝[>] 0) (𝓝 (2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2)) := by
    have h1 := ((hsa.mul hck).sub
      ((hca.mul (tendsto_const_nhds (x := Real.sin θ))).mul hsk)).pow 2
    have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hsk.pow 2)).mul h1
    simpa [mul_one, one_mul, mul_comm (Real.sin θ)] using h2
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [one_sub_d0YY_eq]
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
  have hsq4 : Real.sqrt ε ^ 4 = ε ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have harg1 : Real.sqrt ε * k = k * Real.sqrt ε := mul_comm _ _
  have harg2 : 2 * (Real.sqrt ε * α₁) = 2 * α₁ * Real.sqrt ε := by ring
  rw [harg1, harg2]
  have hs0 : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
  field_simp [hs0, hε0]
  rw [hsq4]
  ring

/-- Continuous-limit energy spectrum of the massless homogeneous `Y-Y` walk (Section 3, Eq. 254):
`λ_eff(U_{YY}(ε), ε) → |k (2 α₁ - k sin θ)|` as `ε → 0⁺`. -/
theorem tendsto_effectiveSpectrum_walkYY (α₁ θ k : ℝ) :
    Tendsto (fun ε : ℝ ↦ effectiveSpectrum (walkYYScaled 0 α₁ θ k ε) ε)
      (𝓝[>] 0) (𝓝 |k * (2 * α₁ - k * Real.sin θ)|) := by
  set L : ℝ := |k * (2 * α₁ - k * Real.sin θ)|
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      effectiveSpectrum (walkYYScaled 0 α₁ θ k ε) ε =
        Real.arccos (d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / (2 * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [effectiveSpectrum_eq, walkYYScaled, zero_mul, trace_half_walkYY_eq, Complex.ofReal_re]
  rw [tendsto_congr' hrew]
  by_cases hL : L = 0
  · have hzero : k * (2 * α₁ - k * Real.sin θ) = 0 := abs_eq_zero.mp hL
    have hd := tendsto_one_sub_d0YY_div_sq α₁ θ k
    have hlim0 : 2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2 = 0 := by
      have : 2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2 =
          2 * (k * (2 * α₁ - k * Real.sin θ)) ^ 2 := by ring
      rw [this, hzero]; ring
    rw [hlim0] at hd
    rw [hL]
    have hsqrt_lim : Tendsto (fun ε : ℝ ↦
        Real.sqrt (2 * ((1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / ε ^ 2)) / 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hd).sqrt.div_const 2
      simpa using h1
    have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 ≤ Real.arccos (d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / (2 * ε) ∧
        Real.arccos (d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / (2 * ε) ≤
          (Real.pi / 2) *
            (Real.sqrt (2 * ((1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / ε ^ 2)) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      set d := d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)
      have hge0 : 0 ≤ Real.arccos d / (2 * ε) :=
        div_nonneg (Real.arccos_nonneg d) (by linarith)
      refine ⟨hge0, ?_⟩
      have hd_mem : d ∈ Set.Icc (-1 : ℝ) 1 := by
        have h := su2_trace_real_and_bound (walkYY_mem_unitaryGroup 0 (Real.sqrt ε * α₁) θ
          (Real.sqrt ε * k)) (det_walkYY 0 _ _ _)
        simpa [trace_half_walkYY_eq] using h.2
      have hcos : Real.cos (Real.arccos d) = d := Real.cos_arccos hd_mem.1 hd_mem.2
      have h2u : 2 * (1 - d) = (2 * Real.sin (Real.arccos d / 2)) ^ 2 := by
        have := cos_two_mul_eq_one_sub_two_sin_sq (Real.arccos d / 2)
        rw [show 2 * (Real.arccos d / 2) = Real.arccos d by ring, hcos] at this
        linarith
      have hsin_nn : 0 ≤ Real.sin (Real.arccos d / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg d])
          (by linarith [Real.arccos_le_pi d, Real.pi_pos])
      have hsq : Real.sqrt (2 * ((1 - d) / ε ^ 2)) =
          2 * Real.sin (Real.arccos d / 2) / ε := by
        rw [show 2 * ((1 - d) / ε ^ 2) = (2 * Real.sin (Real.arccos d / 2) / ε) ^ 2 by
          rw [div_pow, ← h2u]; ring]
        exact Real.sqrt_sq (div_nonneg (by linarith) (le_of_lt hε_pos))
      rw [hsq]
      have hjordan : Real.arccos d / 2 ≤ (Real.pi / 2) * Real.sin (Real.arccos d / 2) := by
        have hle := Real.mul_le_sin (x := Real.arccos d / 2) (by linarith [Real.arccos_nonneg d])
          (by linarith [Real.arccos_le_pi d])
        have hpi : 0 < Real.pi := Real.pi_pos
        have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
        have hcancel : Real.pi / 2 * (2 / Real.pi * (Real.arccos d / 2)) = Real.arccos d / 2 := by
          field_simp [ne_of_gt hpi]
        linarith
      have hdiv := div_le_div_of_nonneg_right hjordan (le_of_lt hε_pos)
      have hlhs : Real.arccos d / (2 * ε) = Real.arccos d / 2 / ε := by ring
      have hrhs : Real.pi / 2 * (2 * Real.sin (Real.arccos d / 2) / ε / 2) =
          Real.pi / 2 * Real.sin (Real.arccos d / 2) / ε := by ring
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsqrt_lim.const_mul (Real.pi / 2))
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  · have hLpos : 0 < L := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hL)
    have hL2pos : 0 < 2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2 := by
      have hsqL : L ^ 2 = (k * (2 * α₁ - k * Real.sin θ)) ^ 2 := sq_abs _
      have : 2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2 = 2 * L ^ 2 := by
        rw [hsqL]; ring
      rw [this]; positivity
    have hd := tendsto_one_sub_d0YY_div_sq α₁ θ k
    have hu_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < 1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k) := by
      have hev := hd.eventually (Ioi_mem_nhds hL2pos)
      filter_upwards [hev, self_mem_nhdsWithin] with ε h1 hε
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      exact (div_pos_iff_of_pos_right hε2).mp h1
    have hu_zero : Tendsto (fun ε : ℝ ↦ 1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k))
        (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hu_pos⟩
      have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ ε ^ 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hprod := hd.mul hε2
      simp only [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hε))
    have hratio := tendsto_arccos_one_sub_div_sqrt.comp hu_zero
    have hsqrt_term : Tendsto (fun ε : ℝ ↦
        Real.sqrt (2 * ((1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / ε ^ 2)) / 2)
        (𝓝[>] 0) (𝓝 L) := by
      have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hd).sqrt.div_const 2
      have hval : Real.sqrt (2 * (2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2)) / 2 = L := by
        have hsqL : L ^ 2 = (k * (2 * α₁ - k * Real.sin θ)) ^ 2 := sq_abs _
        rw [show 2 * (2 * k ^ 2 * (2 * α₁ - k * Real.sin θ) ^ 2) = (2 * L) ^ 2 by
          rw [mul_pow, hsqL]; ring, Real.sqrt_sq (by linarith)]
        ring
      rwa [hval] at h1
    have hprod := hratio.mul hsqrt_term
    simp only [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hu_pos, self_mem_nhdsWithin] with ε hu hε
    simp only [Function.comp_apply, sub_sub_cancel]
    have hsq_pos : 0 < Real.sqrt (2 * (1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k))) :=
      Real.sqrt_pos.mpr (by linarith)
    have hrew_sq :
        Real.sqrt (2 * ((1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / ε ^ 2)) =
        Real.sqrt (2 * (1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k))) / ε := by
      rw [show 2 * ((1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) / ε ^ 2) =
          (2 * (1 - d0YY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k))) / ε ^ 2 by ring,
        Real.sqrt_div (by linarith), Real.sqrt_sq (le_of_lt hε)]
    rw [hrew_sq]
    field_simp [ne_of_gt hsq_pos, ne_of_gt hε]

/-- Full matrix continuous limit of the homogeneous `Y-Y` walk (Section 3, Eq. 261-265):
`(i / (2ε)) (U_{YY}(ε) - I₂) → H_c = -(m/2) σ_z + k (-2 α₁ + k sin θ) σ_y` as `ε → 0⁺`. -/
theorem tendsto_continuousHamiltonian_walkYY (m α₁ θ k : ℝ) :
    Tendsto (fun ε : ℝ ↦ (I / (2 * (ε : ℂ))) • (walkYYScaled m α₁ θ k ε - 1))
      (𝓝[>] 0) (𝓝 (hamiltonianYY m α₁ θ k)) := by
  have hmass_lim : Tendsto (fun ε : ℝ ↦ (I / (2 * (ε : ℂ))) • (massOp (m * ε) - 1))
      (𝓝[>] 0) (𝓝 ((-(m / 2 : ℝ) : ℂ) • sigmaZ)) := by
    have hexp_pos : Tendsto (fun ε : ℝ ↦ (Complex.exp (I * ((m * ε : ℝ) : ℂ)) - 1) / (ε : ℂ))
        (𝓝[>] 0) (𝓝 (I * (m : ℂ))) := by
      have hd : HasDerivAt (fun ε : ℝ ↦ Complex.exp (I * ((m * ε : ℝ) : ℂ))) (I * (m : ℂ)) 0 := by
        have hlin : HasDerivAt (fun ε : ℝ ↦ I * ((m * ε : ℝ) : ℂ)) (I * (m : ℂ)) 0 := by
          have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 :=
            (hasDerivAt_id (0 : ℝ)).ofReal_comp
          have h2 := h1.const_mul (I * (m : ℂ))
          have hfun : (fun ε : ℝ ↦ I * (m : ℂ) * (ε : ℂ)) =
              fun ε : ℝ ↦ I * ((m * ε : ℝ) : ℂ) := by
            ext ε; simp only [Complex.ofReal_mul]; ring
          rw [hfun, mul_one] at h2
          exact h2
        simpa using hlin.cexp
      have hs := hd.tendsto_slope_zero_right
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [Complex.real_smul, div_eq_inv_mul]
    have hexp_neg : Tendsto (fun ε : ℝ ↦ (Complex.exp (-I * ((m * ε : ℝ) : ℂ)) - 1) / (ε : ℂ))
        (𝓝[>] 0) (𝓝 (-I * (m : ℂ))) := by
      have hd : HasDerivAt (fun ε : ℝ ↦ Complex.exp (-I * ((m * ε : ℝ) : ℂ)))
          (-I * (m : ℂ)) 0 := by
        have hlin : HasDerivAt (fun ε : ℝ ↦ -I * ((m * ε : ℝ) : ℂ)) (-I * (m : ℂ)) 0 := by
          have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 :=
            (hasDerivAt_id (0 : ℝ)).ofReal_comp
          have h2 := h1.const_mul (-I * (m : ℂ))
          have hfun : (fun ε : ℝ ↦ -I * (m : ℂ) * (ε : ℂ)) =
              fun ε : ℝ ↦ -I * ((m * ε : ℝ) : ℂ) := by
            ext ε; simp only [Complex.ofReal_mul]; ring
          rw [hfun, mul_one] at h2
          exact h2
        simpa using hlin.cexp
      have hs := hd.tendsto_slope_zero_right
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [Complex.real_smul, div_eq_inv_mul]
    change Tendsto (fun (ε : ℝ) i j ↦ ((I / (2 * (ε : ℂ))) • (massOp (m * ε) - 1)) i j)
      (𝓝[>] 0) (𝓝 (fun i j ↦ (((-(m / 2 : ℝ) : ℂ) • sigmaZ) i j)))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    fin_cases i <;> fin_cases j
    · have h00 := hexp_pos.const_mul (I / 2)
      have hval : I / 2 * (I * (m : ℂ)) = (-(m / 2 : ℝ) : ℂ) := by
        push_cast
        calc I / 2 * (I * (m : ℂ)) = I ^ 2 * ((m : ℂ) / 2) := by ring
          _ = -((m : ℂ) / 2) := by rw [I_sq]; ring
      rw [hval] at h00
      simpa [massOp_entries, sigmaZ_entries, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        using h00
    · simp [massOp_entries, sigmaZ_entries]
    · simp [massOp_entries, sigmaZ_entries]
    · have h11 := hexp_neg.const_mul (I / 2)
      have hval : I / 2 * (-I * (m : ℂ)) = ((m / 2 : ℝ) : ℂ) := by
        push_cast
        calc I / 2 * (-I * (m : ℂ)) = -(I ^ 2) * ((m : ℂ) / 2) := by ring
          _ = (m : ℂ) / 2 := by rw [I_sq]; ring
      rw [hval] at h11
      simpa [massOp_entries, sigmaZ_entries, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        using h11
  have hGY_cont : Tendsto (fun ε : ℝ ↦ walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k))
      (𝓝[>] 0) (𝓝 (-sigmaY)) := by
    rw [← walkGY_zero θ]
    have hcont : Continuous (fun ε : ℝ ↦ walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) := by
      have hrew : (fun ε : ℝ ↦ walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) =
          fun ε : ℝ ↦ (twistY θ)ᴴ * shiftOp (Real.sqrt ε * k) * twistY θ *
            coinBetaYY (Real.sqrt ε * α₁) *
            (shiftOp (Real.sqrt ε * k) * coinAlphaYY (Real.sqrt ε * α₁)) := by
        ext ε i j; rw [walkGY, twistedWalkG_eq_mul]
      rw [hrew]
      have hcont_shift : Continuous (fun ε : ℝ ↦ shiftOp (Real.sqrt ε * k)) := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, shiftOp_entries, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
      have hcont_ca : Continuous (fun ε : ℝ ↦ coinAlphaYY (Real.sqrt ε * α₁)) := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, coinAlphaYY_entries, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
      have hcont_cb : Continuous (fun ε : ℝ ↦ coinBetaYY (Real.sqrt ε * α₁)) := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, coinBetaYY_entries, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
      exact ((((continuous_const.mul hcont_shift).mul continuous_const).mul hcont_cb).mul
        (hcont_shift.mul hcont_ca))
    have ht := hcont.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Real.sqrt_zero, zero_mul] using ht
  have hGY2_lim : Tendsto (fun ε : ℝ ↦ (walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) ^ 2)
      (𝓝[>] 0) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have h := hGY_cont.pow 2
    simpa [sq, sigmaY_mul_self] using h
  have htr_lim : Tendsto (fun ε : ℝ ↦
      (walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)).trace / (ε : ℂ))
      (𝓝[>] 0) (𝓝 (2 * I * ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ))) := by
    have hsk := tendsto_sin_mul_sqrt_div_sqrt k
    have hsa := tendsto_sin_mul_sqrt_div_sqrt (2 * α₁)
    have hck : Tendsto (fun ε : ℝ ↦ Real.cos (Real.sqrt ε * k)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.cos (Real.sqrt ε * k)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hca : Tendsto (fun ε : ℝ ↦ Real.cos (2 * (Real.sqrt ε * α₁))) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.cos (2 * (Real.sqrt ε * α₁))) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hreal : Tendsto (fun ε : ℝ ↦
        (Real.sin (k * Real.sqrt ε) / Real.sqrt ε) *
          (-(Real.sin (2 * α₁ * Real.sqrt ε) / Real.sqrt ε) * Real.cos (Real.sqrt ε * k) +
            Real.cos (2 * (Real.sqrt ε * α₁)) * Real.sin θ *
              (Real.sin (k * Real.sqrt ε) / Real.sqrt ε)))
        (𝓝[>] 0) (𝓝 (k * (-2 * α₁ + k * Real.sin θ))) := by
      have h1 := ((hsa.neg.mul hck).add
        ((hca.mul (tendsto_const_nhds (x := Real.sin θ))).mul hsk))
      simpa [mul_one, one_mul, mul_comm (Real.sin θ)] using hsk.mul h1
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul (2 * I)
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [trace_walkGY]
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hs0 : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
    have harg1 : Real.sqrt ε * k = k * Real.sqrt ε := mul_comm _ _
    have harg2 : 2 * (Real.sqrt ε * α₁) = 2 * α₁ * Real.sqrt ε := by ring
    simp only [Function.comp_apply, harg1, harg2]
    have hrew : ((Real.sin (k * Real.sqrt ε) / Real.sqrt ε *
          (-(Real.sin (2 * α₁ * Real.sqrt ε) / Real.sqrt ε) * Real.cos (k * Real.sqrt ε) +
            Real.cos (2 * α₁ * Real.sqrt ε) * Real.sin θ *
              (Real.sin (k * Real.sqrt ε) / Real.sqrt ε)) : ℝ) : ℂ) =
        ((Real.sin (k * Real.sqrt ε) *
          (-Real.sin (2 * α₁ * Real.sqrt ε) * Real.cos (k * Real.sqrt ε) +
            Real.cos (2 * α₁ * Real.sqrt ε) * Real.sin θ * Real.sin (k * Real.sqrt ε)) : ℝ) : ℂ) /
          (ε : ℂ) := by
      rw [← Complex.ofReal_div]
      congr 1
      field_simp [hs0, hε0]
      rw [hsq]
      ring
    rw [hrew]
    ring
  have hterm1 : Tendsto (fun ε : ℝ ↦
      ((I / (2 * (ε : ℂ))) • (massOp (m * ε) - 1)) *
        (walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) ^ 2)
      (𝓝[>] 0) (𝓝 ((-(m / 2 : ℝ) : ℂ) • sigmaZ)) := by
    simpa [mul_one] using hmass_lim.mul hGY2_lim
  have hterm2 : Tendsto (fun ε : ℝ ↦
      ((I / 2) * ((walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)).trace / (ε : ℂ))) •
        walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k))
      (𝓝[>] 0) (𝓝 (((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) • sigmaY)) := by
    have h := (htr_lim.const_mul (I / 2)).smul hGY_cont
    have hval : (I / 2 * (2 * I * ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ))) • (-sigmaY) =
        ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) • sigmaY := by
      rw [smul_neg, ← neg_smul]
      congr 1
      calc -(I / 2 * (2 * I * ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ)))
          = -(I ^ 2) * ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) := by ring
        _ = ((k * (-2 * α₁ + k * Real.sin θ) : ℝ) : ℂ) := by rw [I_sq]; ring
    rwa [hval] at h
  have htot := hterm1.add hterm2
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
  simp only [walkYYScaled, walkYY]
  have hsplit : massOp (m * ε) * (walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) ^ 2 - 1 =
      (massOp (m * ε) - 1) * (walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) ^ 2 +
      ((walkGY (Real.sqrt ε * α₁) θ (Real.sqrt ε * k)) ^ 2 - 1) := by
    rw [sub_mul, one_mul]; abel
  rw [hsplit, smul_add, walkGY_sq_sub_one, Matrix.smul_mul, smul_smul]
  congr 2
  field_simp [hεc]

/-- Continuous-limit unitary evolution operator `exp(-i t H_c)` for a time-independent
Hamiltonian `H_c` (Section 3, Eq. 269). -/
noncomputable def continuousEvolution (H : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-I * (t : ℂ)) • H)

/-- Expansion of `continuousEvolution H t` as `NormedSpace.exp ((-I * t) • H)`. -/
theorem continuousEvolution_eq (H : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    continuousEvolution H t = NormedSpace.exp ((-I * (t : ℂ)) • H) := by rfl

/-- The continuous-limit evolution satisfies the generalized Dirac/Schrödinger equation
`i ∂_t Ψ(t) = H_c Ψ(t)` (Section 3, Eq. 269 `eq:master_eq_homo`). -/
theorem hasDerivAt_continuousEvolution (H : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (continuousEvolution H τ).mulVec ψ₀)
      ((-I) • (H.mulVec ((continuousEvolution H t).mulVec ψ₀))) t := by
  have harg : ∀ τ : ℝ, τ • (-I • H) = (-I * (τ : ℂ)) • H := fun τ ↦ by
    rw [← Complex.coe_smul, smul_smul]; congr 1; ring
  have hcomm : continuousEvolution H t * (-I • H) = (-I • H) * continuousEvolution H t := by
    have h1 : Commute ((-I * (t : ℂ)) • H) (-I • H) :=
      ((Commute.refl H).smul_left _).smul_right _
    exact h1.exp_left
  have hvec : HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp (τ • (-I • H))).mulVec ψ₀)
      ((NormedSpace.exp (t • (-I • H)) * (-I • H)).mulVec ψ₀) t := by
    open scoped Matrix.Norms.Operator in
    have hmat : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • (-I • H)))
        (NormedSpace.exp (t • (-I • H)) * (-I • H)) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-I • H) t
    open scoped Matrix.Norms.Operator in
    let Llin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 2 → ℂ) :=
      { toFun := fun M ↦ M.mulVec ψ₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N ψ₀
        map_smul' := fun r M ↦ by
          ext i; simp [Matrix.mulVec, dotProduct, mul_assoc] }
    open scoped Matrix.Norms.Operator in
    let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (Fin 2 → ℂ) :=
      Llin.mkContinuous ‖ψ₀‖ fun M ↦ by
        simpa [Llin, mul_comm] using Matrix.linfty_opNorm_mulVec M ψ₀
    open scoped Matrix.Norms.Operator in
    exact L.hasFDerivAt.comp_hasDerivAt t hmat
  have hfun : (fun τ : ℝ ↦ (NormedSpace.exp (τ • (-I • H))).mulVec ψ₀) =
      fun τ : ℝ ↦ (continuousEvolution H τ).mulVec ψ₀ := by
    ext τ i; rw [continuousEvolution, harg τ]
  rw [hfun, harg t, show NormedSpace.exp ((-I * (t : ℂ)) • H) = continuousEvolution H t from rfl,
    hcomm, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hvec
  exact hvec

/-- Specialization of `hasDerivAt_continuousEvolution` to `hamiltonianYY`, verifying
`i ∂_t Ψ = H_c^{YY} Ψ` (Section 3, Eq. 269). -/
theorem hasDerivAt_continuousEvolutionYY (m α₁ θ k : ℝ) (ψ₀ : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (continuousEvolution (hamiltonianYY m α₁ θ k) τ).mulVec ψ₀)
      ((-I) • ((hamiltonianYY m α₁ θ k).mulVec
        ((continuousEvolution (hamiltonianYY m α₁ θ k) t).mulVec ψ₀))) t :=
  hasDerivAt_continuousEvolution (hamiltonianYY m α₁ θ k) ψ₀ t

end Papers.arxiv_2212_13859

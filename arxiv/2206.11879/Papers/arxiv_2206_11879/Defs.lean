/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikashkali Midya, "Topological directed
   amplification", arXiv:2206.11879 (v2), https://arxiv.org/abs/2206.11879, DOI:
   https://doi.org/10.1103/PhysRevA.106.053513. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.ToeplitzIndex
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Definitions for *Topological directed amplification* (`arXiv:2206.11879v2`)

Canonical definitions and evaluation APIs for the Hatano--Nelson lattice, gauge transformation,
OBC/PBC spectral objects, semi-infinite Hardy Toeplitz operator, Schrödinger propagator and optical
power, spectral/numerical/pseudospectral ordinates, Kreiss constant, group velocity and transient
time, saturable nonlinear laser array, and passive PT-symmetric lattice from Bikashkali Midya,
*Topological directed amplification* (`arXiv:2206.11879v2`, Physical Review A 106, 053513, 2022).

## Main declarations

- `Papers.arxiv_2206_11879.hatanoNelson`, `gaugeMatrix`, `obcEigenvalue`, `obcEigenvector`.
- `Papers.arxiv_2206_11879.pbcCurve`, `pbcEllipseInterior`, `hatanoSymbol`, `hatanoToeplitz`.
- `Papers.arxiv_2206_11879.propagator`, `power`, `maxPower`, `spectralOrdinate`,
  `numericalOrdinate`, `pseudospectralOrdinate`, `kreissConstHN`.
- `Papers.arxiv_2206_11879.groupVelocity`, `transientTime`.
- `Papers.arxiv_2206_11879.laserGainMatrix`, `laserRhs`, `ptLattice`.

## Source correspondence

- `manuscript.tex` (`arXiv:2206.11879v2`):
  - Eqs. (1)–(2), Sec. II: `hatanoNelson`, `gaugeMatrix`, `obcEigenvalue`,
    `obcEigenvector`, `pbcCurve`, `pbcEllipseInterior`, `hatanoSymbol`, `hatanoToeplitz`.
  - Eqs. (3), (9)–(13), Sec. III: `propagator`, `power`, `maxPower`,
    `spectralOrdinate`, `numericalOrdinate`, `pseudospectralOrdinate`, `kreissConstHN`.
  - Eqs. (14)–(15), Sec. V: `groupVelocity`, `transientTime`.
  - Eq. (16), Sec. VI–VII: `laserGainMatrix`, `laserRhs`, `ptLattice`.
-/

public section

noncomputable section

open Matrix NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_11879

/-! ### Hatano--Nelson Lattice, Gauge Similarity, and Spectral Objects -/

/-- The `N × N` nonreciprocal Hatano--Nelson lattice Hamiltonian `H_g` with open boundary
conditions, subdiagonal `e^{-g}`, superdiagonal `e^g`, and diagonal `-i γ`. -/
def hatanoNelson (N : ℕ) (g γ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.tridiagToeplitz N (Real.exp (-g) : ℂ) (-Complex.I * (γ : ℂ)) (Real.exp g : ℂ)

theorem hatanoNelson_def (N : ℕ) (g γ : ℝ) :
    hatanoNelson N g γ =
      Matrix.tridiagToeplitz N (Real.exp (-g) : ℂ) (-Complex.I * (γ : ℂ)) (Real.exp g : ℂ) := by
  rfl

@[simp, grind =]
theorem hatanoNelson_apply_self (N : ℕ) (g γ : ℝ) (i : Fin N) :
    hatanoNelson N g γ i i = -Complex.I * (γ : ℂ) :=
  Matrix.tridiagToeplitz_apply_self N _ _ _ i

theorem hatanoNelson_apply_upper {N : ℕ} (g γ : ℝ) {i j : Fin N} (hij : i.1 + 1 = j.1) :
    hatanoNelson N g γ i j = (Real.exp g : ℂ) :=
  Matrix.tridiagToeplitz_apply_upper _ _ _ hij

theorem hatanoNelson_apply_lower {N : ℕ} (g γ : ℝ) {i j : Fin N} (hij : j.1 + 1 = i.1) :
    hatanoNelson N g γ i j = (Real.exp (-g) : ℂ) :=
  Matrix.tridiagToeplitz_apply_lower _ _ _ hij

theorem hatanoNelson_apply_of_dist_gt {N : ℕ} (g γ : ℝ) {i j : Fin N}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    hatanoNelson N g γ i j = 0 :=
  Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hij

@[simp]
theorem hatanoNelson_transpose (N : ℕ) (g γ : ℝ) :
    (hatanoNelson N g γ)ᵀ = hatanoNelson N (-g) γ := by
  simp [hatanoNelson_def, neg_neg]

@[simp]
theorem hatanoNelson_conjTranspose (N : ℕ) (g γ : ℝ) :
    (hatanoNelson N g γ)ᴴ =
      Matrix.tridiagToeplitz N (Real.exp g : ℂ) (Complex.I * (γ : ℂ)) (Real.exp (-g) : ℂ) := by
  ext i j
  rw [Matrix.conjTranspose_apply, hatanoNelson_def]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases h1 : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ h1,
        Matrix.tridiagToeplitz_apply_upper _ _ _ h1, RCLike.star_def, Complex.conj_ofReal]
    · rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by omega)),
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega)), star_zero]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp
  · by_cases h1 : j.1 + 1 = i.1
    · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ h1,
        Matrix.tridiagToeplitz_apply_lower _ _ _ h1, RCLike.star_def, Complex.conj_ofReal]
    · rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega)),
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by omega)), star_zero]

/-- Diagonal gauge similarity matrix `S_{ij} = e^{-g (i + 1)} δ_{ij}` mapping `H_0` to `H_g`. -/
def gaugeMatrix (N : ℕ) (g : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N ↦ (Real.exp (-g * ((i.1 : ℝ) + 1)) : ℂ))

theorem gaugeMatrix_def (N : ℕ) (g : ℝ) :
    gaugeMatrix N g =
      Matrix.diagonal (fun i : Fin N ↦ (Real.exp (-g * ((i.1 : ℝ) + 1)) : ℂ)) := by
  rfl

@[simp, grind =]
theorem gaugeMatrix_apply (N : ℕ) (g : ℝ) (i j : Fin N) :
    gaugeMatrix N g i j =
      if i = j then (Real.exp (-g * ((i.1 : ℝ) + 1)) : ℂ) else 0 := by
  simp [gaugeMatrix_def, Matrix.diagonal_apply]

/-- Explicit OBC eigenvalue `2 cos((j + 1) π / (N + 1)) - i γ`. -/
def obcEigenvalue (N : ℕ) (γ : ℝ) (j : Fin N) : ℂ :=
  2 * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ) -
    Complex.I * (γ : ℂ)

theorem obcEigenvalue_def (N : ℕ) (γ : ℝ) (j : Fin N) :
    obcEigenvalue N γ j =
      2 * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ) -
        Complex.I * (γ : ℂ) := by
  rfl

/-- Exact OBC right eigenvector `φ_{i, l} = e^{-g (i + 1)} sin((l + 1)(i + 1) π / (N + 1))`. -/
def obcEigenvector (N : ℕ) (g : ℝ) (l : Fin N) : Fin N → ℂ :=
  fun i ↦
    (Real.exp (-g * ((i.1 : ℝ) + 1)) *
      Real.sin (((l.1 + 1 : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ)

@[simp, grind =]
theorem obcEigenvector_apply (N : ℕ) (g : ℝ) (l i : Fin N) :
    obcEigenvector N g l i =
      (Real.exp (-g * ((i.1 : ℝ) + 1)) *
        Real.sin (((l.1 + 1 : ℕ) : ℝ) * ((i.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℂ) := by
  rfl

/-- PBC Bloch energy dispersion `σ^{PBC}(k) = 2 cos(k - i g) - i γ`. -/
def pbcCurve (g γ k : ℝ) : ℂ :=
  2 * Complex.cos ((k : ℂ) - Complex.I * (g : ℂ)) - Complex.I * (γ : ℂ)

theorem pbcCurve_def (g γ k : ℝ) :
    pbcCurve g γ k = 2 * Complex.cos ((k : ℂ) - Complex.I * (g : ℂ)) - Complex.I * (γ : ℂ) := by
  rfl

theorem pbcCurve_eq_re_add_im (g γ k : ℝ) :
    pbcCurve g γ k =
      ((2 * Real.cosh g * Real.cos k : ℝ) : ℂ) +
        ((2 * Real.sinh g * Real.sin k - γ : ℝ) : ℂ) * Complex.I := by
  rw [pbcCurve_def, Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : Complex.cos (Complex.I * (g : ℂ)) = (Real.cosh g : ℂ) := by
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have h2 : Complex.sin (Complex.I * (g : ℂ)) = Complex.I * (Real.sinh g : ℂ) := by
    rw [mul_comm, Complex.sin_mul_I, ← Complex.ofReal_sinh]; ring
  rw [h1, h2]
  push_cast
  ring

@[simp]
theorem pbcCurve_re (g γ k : ℝ) : (pbcCurve g γ k).re = 2 * Real.cosh g * Real.cos k := by
  rw [pbcCurve_eq_re_add_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

@[simp]
theorem pbcCurve_im (g γ k : ℝ) : (pbcCurve g γ k).im = 2 * Real.sinh g * Real.sin k - γ := by
  rw [pbcCurve_eq_re_add_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]

/-- Open interior of the PBC spectral ellipse for `g ≠ 0` (empty when `g = 0`). -/
def pbcEllipseInterior (g γ : ℝ) : Set ℂ :=
  {z : ℂ | g ≠ 0 ∧ (z.re / (2 * Real.cosh g)) ^ 2 + ((z.im + γ) / (2 * Real.sinh g)) ^ 2 < 1}

@[simp, grind =]
theorem mem_pbcEllipseInterior_iff {g γ : ℝ} {z : ℂ} :
    z ∈ pbcEllipseInterior g γ ↔
      g ≠ 0 ∧ (z.re / (2 * Real.cosh g)) ^ 2 + ((z.im + γ) / (2 * Real.sinh g)) ^ 2 < 1 := by rfl

/-- Continuous circle symbol `e^{-g} e^{2π i t} + e^g e^{-2π i t} - i γ` generating the
semi-infinite Hatano--Nelson Toeplitz operator on `TauCeti.HardySpace`. -/
def hatanoSymbol (g γ : ℝ) : C(UnitAddCircle, ℂ) :=
  (Real.exp (-g) : ℂ) • fourier (T := 1) 1 +
    (Real.exp g : ℂ) • fourier (T := 1) (-1) -
    ContinuousMap.const UnitAddCircle (Complex.I * (γ : ℂ))

theorem hatanoSymbol_def (g γ : ℝ) :
    hatanoSymbol g γ =
      (Real.exp (-g) : ℂ) • fourier (T := 1) 1 +
        (Real.exp g : ℂ) • fourier (T := 1) (-1) -
        ContinuousMap.const UnitAddCircle (Complex.I * (γ : ℂ)) := by
  rfl

@[simp, grind =]
theorem hatanoSymbol_apply (g γ : ℝ) (t : UnitAddCircle) :
    hatanoSymbol g γ t =
      (Real.exp (-g) : ℂ) * fourier (T := 1) 1 t +
        (Real.exp g : ℂ) * fourier (T := 1) (-1) t - Complex.I * (γ : ℂ) := by
  simp [hatanoSymbol_def, smul_eq_mul]

/-- Semi-infinite Hatano--Nelson Toeplitz operator on `TauCeti.HardySpace`. -/
def hatanoToeplitz (g γ : ℝ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.continuousToeplitz (hatanoSymbol g γ)

theorem hatanoToeplitz_def (g γ : ℝ) :
    hatanoToeplitz g γ = TauCeti.continuousToeplitz (hatanoSymbol g γ) := by
  rfl

/-! ### Propagator, Power, Spectral/Numerical Ordinates, and Kreiss Constant -/

/-- Schrödinger propagator `G(t) = exp(-i t H_g)`. -/
def propagator (N : ℕ) (g γ t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  exp ((-Complex.I * (t : ℂ)) • hatanoNelson N g γ)

theorem propagator_def (N : ℕ) (g γ t : ℝ) :
    propagator N g γ t = exp ((-Complex.I * (t : ℂ)) • hatanoNelson N g γ) := by
  rfl

theorem propagator_eq_exp_smul_neg_I (N : ℕ) (g γ t : ℝ) :
    propagator N g γ t = exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ)) := by
  rw [propagator_def, smul_smul, mul_comm (t : ℂ) (-Complex.I)]

/-- Optical power `P(t) = ‖G(t) ψ₀‖₂` of a state `ψ₀` evolving under `H_g`. -/
def power (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) (t : ℝ) : ℝ :=
  ‖(propagator N g γ t).toEuclideanLin ψ₀‖

theorem power_def (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    power N g γ ψ₀ t = ‖(propagator N g γ t).toEuclideanLin ψ₀‖ := by
  rfl

/-- Maximum power envelope `P_{max}(t) = ‖G(t)‖_{2 → 2}`. -/
def maxPower (N : ℕ) (g γ t : ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (propagator N g γ t)‖

theorem maxPower_def (N : ℕ) (g γ t : ℝ) :
    maxPower N g γ t = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (propagator N g γ t)‖ := by
  rfl

theorem maxPower_eq_l2_opNorm (N : ℕ) (g γ t : ℝ) :
    maxPower N g γ t = ‖propagator N g γ t‖ := by
  rw [maxPower_def, Matrix.l2_opNorm_toEuclideanCLM]

@[simp]
theorem maxPower_zero {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    maxPower N g γ 0 = 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [maxPower_def, propagator_def, Complex.ofReal_zero, mul_zero, zero_smul, exp_zero, map_one]
  exact ContinuousLinearMap.norm_id

/-- Spectral ordinate `α(H) = sup_{λ ∈ σ(H)} Im λ = (-i H).spectralAbscissa`. -/
def spectralOrdinate {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (-Complex.I • H).spectralAbscissa

theorem spectralOrdinate_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    spectralOrdinate H = (-Complex.I • H).spectralAbscissa := by
  rfl

/-- Numerical ordinate `ω(H) = sup_{z ∈ W(H)} Im z = (-i H).reactivity`. -/
def numericalOrdinate {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (-Complex.I • H).reactivity

theorem numericalOrdinate_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    numericalOrdinate H = (-Complex.I • H).reactivity := by
  rfl

/-- Pseudospectral ordinate `α_ε(H) = sup_{z ∈ σ_ε(H)} Im z = (-i H).pseudospectralAbscissa ε`. -/
def pseudospectralOrdinate {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : ℝ :=
  (-Complex.I • H).pseudospectralAbscissa ε

theorem pseudospectralOrdinate_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    pseudospectralOrdinate H ε = (-Complex.I • H).pseudospectralAbscissa ε := by
  rfl

/-- Kreiss constant `K(H) = sup_{ε > 0} α_ε(H) / ε = (-i H).kreissConst`. -/
def kreissConstHN {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (-Complex.I • H).kreissConst

theorem kreissConstHN_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    kreissConstHN H = (-Complex.I • H).kreissConst := by
  rfl

/-! ### Group Velocity, Transient Time, Nonlinear Laser Array, and PT Lattice -/

/-- Floquet--Bloch group velocity `v(k, g) = Re(d σ^{PBC} / dk) = -2 cosh g sin k`. -/
def groupVelocity (k g : ℝ) : ℝ :=
  -2 * Real.cosh g * Real.sin k

theorem groupVelocity_def (k g : ℝ) :
    groupVelocity k g = -2 * Real.cosh g * Real.sin k := by
  rfl

/-- Transient amplification time estimate `τ(N, g) = (N - 1) / (2 cosh |g|)`. -/
def transientTime (N : ℕ) (g : ℝ) : ℝ :=
  ((N : ℝ) - 1) / (2 * Real.cosh |g|)

theorem transientTime_def (N : ℕ) (g : ℝ) :
    transientTime N g = ((N : ℝ) - 1) / (2 * Real.cosh |g|) := by
  rfl

/-- Saturable diagonal nonlinear gain matrix `[H_{NL}(ψ)]_{nn} = i Γ_n / (1 + |ψ_n|^2)`. -/
def laserGainMatrix (N : ℕ) (Γ : Fin N → ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N ↦
    Complex.I * (Γ i : ℂ) / ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ))

theorem laserGainMatrix_def (N : ℕ) (Γ : Fin N → ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    laserGainMatrix N Γ ψ = Matrix.diagonal (fun i : Fin N ↦
      Complex.I * (Γ i : ℂ) / ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem laserGainMatrix_apply (N : ℕ) (Γ : Fin N → ℝ) (ψ : EuclideanSpace ℂ (Fin N))
    (i j : Fin N) :
    laserGainMatrix N Γ ψ i j =
      if i = j then Complex.I * (Γ i : ℂ) / ((1 + ‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simp [laserGainMatrix_def, Matrix.diagonal_apply]

/-- Right-hand side `-i (H_g + H_{NL}(ψ)) ψ` of the saturable nonlinear laser array ODE. -/
def laserRhs (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  -Complex.I • ((hatanoNelson N g γ + laserGainMatrix N Γ ψ).toEuclideanLin ψ)

theorem laserRhs_def (N : ℕ) (g γ : ℝ) (Γ : Fin N → ℝ) (ψ : EuclideanSpace ℂ (Fin N)) :
    laserRhs N g γ Γ ψ =
      -Complex.I • ((hatanoNelson N g γ + laserGainMatrix N Γ ψ).toEuclideanLin ψ) := by
  rfl

/-- Passive parity-time symmetric reciprocal lattice `H_{PT}` with 1-based site loss
`-i γ (1 + (-1)^{i + 1})` (`0` on odd sites `1, 3, ...` and `-2 i γ` on even sites `2, 4, ...`). -/
def ptLattice (N : ℕ) (κ γ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.tridiagToeplitz N (κ : ℂ) 0 (κ : ℂ) +
    Matrix.diagonal (fun i : Fin N ↦ -Complex.I * (γ : ℂ) * (1 + (-1 : ℂ) ^ (i.1 + 1)))

theorem ptLattice_def (N : ℕ) (κ γ : ℝ) :
    ptLattice N κ γ =
      Matrix.tridiagToeplitz N (κ : ℂ) 0 (κ : ℂ) +
        Matrix.diagonal (fun i : Fin N ↦ -Complex.I * (γ : ℂ) * (1 + (-1 : ℂ) ^ (i.1 + 1))) := by
  rfl

@[simp, grind =]
theorem ptLattice_apply_self (N : ℕ) (κ γ : ℝ) (i : Fin N) :
    ptLattice N κ γ i i = -Complex.I * (γ : ℂ) * (1 + (-1 : ℂ) ^ (i.1 + 1)) := by
  simp [ptLattice_def]

theorem ptLattice_apply_upper {N : ℕ} (κ γ : ℝ) {i j : Fin N} (hij : i.1 + 1 = j.1) :
    ptLattice N κ γ i j = (κ : ℂ) := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [ptLattice_def, Matrix.tridiagToeplitz_apply_upper _ _ _ hij, hne]

theorem ptLattice_apply_lower {N : ℕ} (κ γ : ℝ) {i j : Fin N} (hij : j.1 + 1 = i.1) :
    ptLattice N κ γ i j = (κ : ℂ) := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [ptLattice_def, Matrix.tridiagToeplitz_apply_lower _ _ _ hij, hne]

theorem ptLattice_apply_of_dist_gt {N : ℕ} (κ γ : ℝ) {i j : Fin N}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    ptLattice N κ γ i j = 0 := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [ptLattice_def, Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hij, hne]

end Papers.arxiv_2206_11879

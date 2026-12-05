module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2211_00084.FaberApproximation
public import Papers.arxiv_2211_00084.FourierSymbols
public import Papers.arxiv_2211_00084.TestCases

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Pointwise
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fourier Stability, Numerical Dispersion, and Time-Step Efficiency

Formalization of von Neumann stability analysis, CFL thresholds, exact 2D $\sqrt{2}$ scaling,
numerical dispersion and phase-velocity convergence, and time-step efficiency from Ravelo,
Peixoto, and Schreiber (`arXiv:2211.00084`), verified under standard Lean axioms.

## Source correspondence
* `manuscript_Faber_polynomials.tex`:
  - Section 5.1 (`\label{sec_stab}`, ll. 750–855).
  - Section 5.2 (`\label{sec_disp}`,
    ll. 858–904).
  - Section 6 (`\label{sec_convergence_efficiency}`, ll. 906–1007).

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Metric Polynomial Set Topology
open scoped Matrix Pointwise

namespace Papers.arxiv_2211_00084
open Complex (I)

/-! ### 1. Multi-Mode Fourier Superposition and Faber Amplification Matrix -/
section AmplificationAndSpectra

/-- Single-mode staggered Fourier vector at wavenumber `k`, spacing `dx`, and position `x`. -/
def staggeredModeVec (k dx x : ℝ) (A B : ℂ) : Fin 2 → ℂ :=
  ![A * Complex.exp (I * ↑k * ↑x), B * Complex.exp (I * ↑k * ↑(x + dx / 2))]
/-- Definitional unfolding of `staggeredModeVec`. -/
theorem staggeredModeVec_def (k dx x : ℝ) (A B : ℂ) : staggeredModeVec k dx x A B =
    ![A * Complex.exp (I * ↑k * ↑x), B * Complex.exp (I * ↑k * ↑(x + dx / 2))] := by rfl
/-- Coordinate-wise evaluation of `staggeredModeVec`. -/
@[simp, grind =] theorem staggeredModeVec_apply (k dx x : ℝ) (A B : ℂ) (i : Fin 2) :
    staggeredModeVec k dx x A B i =
      ![A * Complex.exp (I * ↑k * ↑x), B * Complex.exp (I * ↑k * ↑(x + dx / 2))] i := by rfl

/-- Finite multi-mode staggered Fourier superposition over a mode index set `s`. -/
def fourierModeSum {ι : Type*} (s : Finset ι) (k : ι → ℝ) (dx x : ℝ) (A B : ι → ℂ) :
    Fin 2 → ℂ := ∑ m ∈ s, staggeredModeVec (k m) dx x (A m) (B m)
/-- Definitional unfolding of `fourierModeSum`. -/
theorem fourierModeSum_def {ι : Type*} (s : Finset ι) (k : ι → ℝ) (dx x : ℝ) (A B : ι → ℂ) :
    fourierModeSum s k dx x A B = ∑ m ∈ s, staggeredModeVec (k m) dx x (A m) (B m) := by rfl
/-- Coordinate-wise evaluation of `fourierModeSum`. -/
@[simp, grind =] theorem fourierModeSum_apply {ι : Type*} (s : Finset ι) (k : ι → ℝ) (dx x : ℝ)
    (A B : ι → ℂ) (i : Fin 2) :
    fourierModeSum s k dx x A B i = ∑ m ∈ s, staggeredModeVec (k m) dx x (A m) (B m) i :=
  Finset.sum_apply i s _

/-- Mode-wise linear evolution of `fourierModeSum` when each Fourier mode updates by `G m`. -/
theorem fourierModeSum_step {ι : Type*} (s : Finset ι) (k : ι → ℝ) (dx x : ℝ)
    (A B A' B' : ι → ℂ) (G : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ m ∈ s, staggeredModeVec (k m) dx x (A' m) (B' m) =
      (G m).mulVec (staggeredModeVec (k m) dx x (A m) (B m))) :
    fourierModeSum s k dx x A' B' =
      ∑ m ∈ s, (G m).mulVec (staggeredModeVec (k m) dx x (A m) (B m)) :=
  Finset.sum_congr rfl h

/-- Mode-independent amplification step for `fourierModeSum` under a common matrix `G`. -/
theorem fourierModeSum_step_const {ι : Type*} (s : Finset ι) (k : ι → ℝ) (dx x : ℝ)
    (A B A' B' : ι → ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ m ∈ s, staggeredModeVec (k m) dx x (A' m) (B' m) =
      G.mulVec (staggeredModeVec (k m) dx x (A m) (B m))) :
    fourierModeSum s k dx x A' B' = G.mulVec (fourierModeSum s k dx x A B) := by
  rw [fourierModeSum_step s k dx x A B A' B' (fun _ ↦ G) h, fourierModeSum_def]
  simpa only [Matrix.mulVecLin_apply] using
    (map_sum G.mulVecLin (fun m ↦ staggeredModeVec (k m) dx x (A m) (B m)) s).symm

/-- Degree-`m` Faber amplification matrix $\boldsymbol{G} = \boldsymbol{S}_m(\Delta t
\boldsymbol{H})$ for ellipse `(d, a, b)`. -/
def faberAmplificationMatrix {n : Type*} [Fintype n] [DecidableEq n] (d a b : ℝ) (m : ℕ)
    (dtH : Matrix n n ℂ) : Matrix n n ℂ := faberExpMatrixSum d a b m dtH
/-- Definitional unfolding of `faberAmplificationMatrix`. -/
theorem faberAmplificationMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (d a b : ℝ)
    (m : ℕ) (dtH : Matrix n n ℂ) :
    faberAmplificationMatrix d a b m dtH = faberExpMatrixSum d a b m dtH := by rfl
/-- Entrywise evaluation of `faberAmplificationMatrix`. -/
@[simp, grind =] theorem faberAmplificationMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (d a b : ℝ) (m : ℕ) (dtH : Matrix n n ℂ) (i j : n) :
    faberAmplificationMatrix d a b m dtH i j = faberExpMatrixSum d a b m dtH i j := by rfl
/-- Basis expansion $\boldsymbol{G} = \sum_{j=0}^m a_j \boldsymbol{F}_j(\Delta t\boldsymbol{H})$
of `faberAmplificationMatrix`. -/
theorem faberAmplificationMatrix_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (d a b : ℝ)
    (m : ℕ) (dtH : Matrix n n ℂ) :
    faberAmplificationMatrix d a b m dtH = ∑ j ∈ Finset.range (m + 1), faberExpCoeff d a b j •
      faberMatrix d (Complex.faberCapacity a b) (Complex.faberC1 a b) dtH j := by
  rw [faberAmplificationMatrix_def, faberExpMatrixSum_eq_sum]

private def conjMatrixAlgEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ where
  toFun A := ↑u⁻¹ * A * ↑u
  invFun A := ↑u * A * ↑u⁻¹
  left_inv A := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]
  map_mul' A B := by simp [mul_assoc]
  map_add' A B := by simp [mul_add, add_mul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

/-- Similarity equivariance $P^{-1}\boldsymbol{G}(\Delta t\boldsymbol{H})P =
\boldsymbol{G}(P^{-1}\Delta t\boldsymbol{H}P)$ for invertible `P`. -/
theorem faberAmplificationMatrix_conj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsUnit P) (d a b : ℝ) (m : ℕ) (dtH : Matrix n n ℂ) :
    P⁻¹ * faberAmplificationMatrix d a b m dtH * P =
      faberAmplificationMatrix d a b m (P⁻¹ * dtH * P) := by
  let u := hP.unit; have hu : (↑u : Matrix n n ℂ) = P := IsUnit.unit_spec hP
  have hu_inv : (↑u⁻¹ : Matrix n n ℂ) = P⁻¹ := (Matrix.inv_eq_left_inv (hu ▸ u.inv_mul)).symm
  simpa [faberAmplificationMatrix_def, faberExpMatrixSum_def, conjMatrixAlgEquiv, hu, hu_inv]
    using (Polynomial.aeval_algHom_apply (conjMatrixAlgEquiv u).toAlgHom dtH
      (faberExpPartialSum d a b m)).symm

private theorem spec_conj_of_sim {x : ℂ} (hx : x ≠ 0) {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hAB : (Matrix.diagonal ![x, 1])⁻¹ * A * Matrix.diagonal ![x, 1] = B)
    (d a b : ℝ) (m : ℕ) :
    spectrum ℂ (faberAmplificationMatrix d a b m A) =
        spectrum ℂ (faberAmplificationMatrix d a b m B) ∧
      spectralRadius ℂ (faberAmplificationMatrix d a b m A) =
        spectralRadius ℂ (faberAmplificationMatrix d a b m B) := by
  have hP : IsUnit (Matrix.diagonal ![x, 1]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    simpa using isUnit_iff_ne_zero.mpr hx
  let u := hP.unit; have hu : (↑u : Matrix (Fin 2) (Fin 2) ℂ) = _ := IsUnit.unit_spec hP
  have hu_inv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = _ :=
    (Matrix.inv_eq_left_inv (hu ▸ u.inv_mul)).symm
  have hspec : spectrum ℂ (faberAmplificationMatrix d a b m B) =
      spectrum ℂ (faberAmplificationMatrix d a b m A) := by
    rw [← hAB, ← faberAmplificationMatrix_conj_of_isUnit hP]
    simpa [conjMatrixAlgEquiv, hu, hu_inv] using
      AlgEquiv.spectrum_eq (conjMatrixAlgEquiv u) (faberAmplificationMatrix d a b m A)
  exact ⟨hspec.symm, by rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]⟩

/-- Similarity invariance of `spectrum ℂ` and `spectralRadius ℂ` between physical and
dimensionless 1D 1SD Faber amplification matrices (`c ≠ 0`). -/
theorem spectrum_faberAmplificationMatrix_symbol1D1SDPhys {c : ℝ} (hc : c ≠ 0) (dt dx : ℝ)
    (g11 g21 : ℂ) (d a b : ℝ) (m : ℕ) :
    spectrum ℂ (faberAmplificationMatrix d a b m (symbol1D1SDPhys c dt dx g11 g21)) =
        spectrum ℂ (faberAmplificationMatrix d a b m (symbol1D1SD (cflAlpha c dt dx) g11 g21)) ∧
      spectralRadius ℂ (faberAmplificationMatrix d a b m (symbol1D1SDPhys c dt dx g11 g21)) =
        spectralRadius ℂ
          (faberAmplificationMatrix d a b m (symbol1D1SD (cflAlpha c dt dx) g11 g21)) :=
  spec_conj_of_sim (Complex.ofReal_ne_zero.mpr hc)
    (symbol1D1SDPhys_similar hc dt dx g11 g21) d a b m

/-- Similarity invariance of `spectrum ℂ` and `spectralRadius ℂ` between physical and
dimensionless 1D 2SD Faber amplification matrices (`c, dx ≠ 0`). -/
theorem spectrum_faberAmplificationMatrix_symbol1D2SDPhys {c dx : ℝ} (hc : c ≠ 0)
    (hdx : dx ≠ 0) (dt h11 : ℝ) (d a b : ℝ) (m : ℕ) :
    spectrum ℂ (faberAmplificationMatrix d a b m (symbol1D2SDPhys c dt dx h11)) =
        spectrum ℂ (faberAmplificationMatrix d a b m (symbol1D2SD (cflAlpha c dt dx) h11)) ∧
      spectralRadius ℂ (faberAmplificationMatrix d a b m (symbol1D2SDPhys c dt dx h11)) =
        spectralRadius ℂ
          (faberAmplificationMatrix d a b m (symbol1D2SD (cflAlpha c dt dx) h11)) :=
  spec_conj_of_sim (Complex.ofReal_ne_zero.mpr (div_ne_zero hdx hc))
    (symbol1D2SDPhys_similar hc hdx dt h11) d a b m

/-- Exact polynomial spectral mapping $\sigma(\boldsymbol{G}) = S_m(\sigma(\Delta t
\boldsymbol{H}))$ for `faberAmplificationMatrix` on any nonempty finite index type. -/
theorem spectrum_faberAmplificationMatrix {n : Type*} [Nonempty n] [Fintype n] [DecidableEq n]
    (d a b : ℝ) (m : ℕ) (dtH : Matrix n n ℂ) :
    spectrum ℂ (faberAmplificationMatrix d a b m dtH) =
      (fun z ↦ (faberExpPartialSum d a b m).eval z) '' spectrum ℂ dtH := by
  rw [faberAmplificationMatrix_def, faberExpMatrixSum_def]
  exact spectrum.map_polynomial_aeval_of_nonempty dtH (faberExpPartialSum d a b m)
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ dtH)

/-- Closed-form spectrum `{S_m(i α σ), S_m(-i α σ)}` of the 1D 1SD Faber amplification
matrix. -/
theorem spectrum_faberAmplificationMatrix_symbol1D1SD (d a b : ℝ) (m : ℕ) (α : ℝ)
    {g11 g21 : ℂ} {σ : ℝ} (hg : g11 * g21 = -((σ : ℂ) ^ 2)) :
    spectrum ℂ (faberAmplificationMatrix d a b m (symbol1D1SD α g11 g21)) =
      {(faberExpPartialSum d a b m).eval (I * ↑(α * σ)),
        (faberExpPartialSum d a b m).eval (-(I * ↑(α * σ)))} := by
  rw [spectrum_faberAmplificationMatrix, spectrum_symbol1D1SD α hg, Set.image_pair]

/-- Closed-form spectrum `{S_m(± i α √(-h11))}` of the 1D 2SD Faber amplification matrix. -/
theorem spectrum_faberAmplificationMatrix_symbol1D2SD (d a b : ℝ) (m : ℕ) (α : ℝ) {h11 : ℝ}
    (hh : h11 ≤ 0) :
    spectrum ℂ (faberAmplificationMatrix d a b m (symbol1D2SD α h11)) =
      {(faberExpPartialSum d a b m).eval (I * ↑(α * Real.sqrt (-h11))),
        (faberExpPartialSum d a b m).eval (-(I * ↑(α * Real.sqrt (-h11))))} := by
  rw [spectrum_faberAmplificationMatrix, spectrum_symbol1D2SD α hh, Set.image_pair]

/-- Closed-form spectrum `{S_m(0), S_m(± i α √(σx^2 + σy^2))}` of the 2D 1SD Faber
amplification matrix. -/
theorem spectrum_faberAmplificationMatrix_symbol2D1SD (d a b : ℝ) (m : ℕ) (α : ℝ)
    {g11 g12 g21 g22 : ℂ} {σx σy : ℝ}
    (hgx : g11 * g21 = -((σx : ℂ) ^ 2)) (hgy : g12 * g22 = -((σy : ℂ) ^ 2)) :
    spectrum ℂ (faberAmplificationMatrix d a b m (symbol2D1SD α g11 g12 g21 g22)) =
      {(faberExpPartialSum d a b m).eval 0,
        (faberExpPartialSum d a b m).eval (I * ↑(α * Real.sqrt (σx ^ 2 + σy ^ 2))),
        (faberExpPartialSum d a b m).eval (-(I * ↑(α * Real.sqrt (σx ^ 2 + σy ^ 2))))} := by
  rw [spectrum_faberAmplificationMatrix, spectrum_symbol2D1SD α hgx hgy, Set.image_insert_eq,
    Set.image_pair]

/-- Closed-form spectrum `{S_m(± i α √(-(h11 + h22)))}` of the 2D 2SD Faber amplification
matrix when `h11, h22 ≤ 0`. -/
theorem spectrum_faberAmplificationMatrix_symbol2D2SD (d a b : ℝ) (m : ℕ) (α : ℝ)
    {h11 h22 : ℝ} (hh1 : h11 ≤ 0) (hh2 : h22 ≤ 0) :
    spectrum ℂ (faberAmplificationMatrix d a b m (symbol2D2SD α h11 h22)) =
      {(faberExpPartialSum d a b m).eval (I * ↑(α * Real.sqrt (-(h11 + h22)))),
        (faberExpPartialSum d a b m).eval (-(I * ↑(α * Real.sqrt (-(h11 + h22)))))} := by
  rw [spectrum_faberAmplificationMatrix, spectrum_symbol2D2SD α hh1 hh2, Set.image_pair]

/-- Closed-form P- and S-wave spectrum of the 2D elastic Faber amplification matrix. -/
theorem spectrum_faberAmplificationMatrix_symbol2DElastic (d a b : ℝ) (m : ℕ) (dt dx : ℝ)
    {ρ μ lam : ℝ} (hρ : 0 < ρ) (hμ : 0 ≤ μ) (h2mulam0 : 0 ≤ 2 * μ + lam)
    (h2mulam : 2 * μ + lam ≠ 0) {g11 g12 g21 g22 : ℂ} {σx σy : ℝ}
    (hgx : g11 * g21 = -((σx : ℂ) ^ 2)) (hgy : g12 * g22 = -((σy : ℂ) ^ 2)) :
    spectrum ℂ (faberAmplificationMatrix d a b m
        (symbol2DElastic dt dx ρ μ lam g11 g12 g21 g22)) =
      {(faberExpPartialSum d a b m).eval 0,
        (faberExpPartialSum d a b m).eval
          (I * ↑((dt / dx) * Real.sqrt ((2 * μ + lam) / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2))),
        (faberExpPartialSum d a b m).eval
          (-(I * ↑((dt / dx) * Real.sqrt ((2 * μ + lam) / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2)))),
        (faberExpPartialSum d a b m).eval
          (I * ↑((dt / dx) * Real.sqrt (μ / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2))),
        (faberExpPartialSum d a b m).eval
          (-(I * ↑((dt / dx) * Real.sqrt (μ / ρ) * Real.sqrt (σx ^ 2 + σy ^ 2))))} := by
  rw [spectrum_faberAmplificationMatrix,
    spectrum_symbol2DElastic dt dx hρ hμ h2mulam0 h2mulam hgx hgy]
  simp only [Set.image_insert_eq, Set.image_singleton]

/-- Real-symmetry $\overline{a_j} = a_j$ of the exponential Faber coefficients (`a + b ≠ 0`). -/
theorem star_faberExpCoeff (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0) (j : ℕ) :
    star (faberExpCoeff d a b j) = faberExpCoeff d a b j := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp ((d : ℂ) + ↑(a * Real.cos (2 * Real.pi * θ)) +
      I * ↑(b * Real.sin (2 * Real.pi * θ))) * Complex.exp (-I * ↑j * ↑(2 * Real.pi * θ))
  have hg : faberExpCoeff d a b j = ∫ θ in (0 : ℝ)..1, g θ := by
    rw [faberExpCoeff_def]
    exact Complex.faberCoeff_ellipseExteriorMap_eq_integral d hab Complex.exp j
  have hsymm (θ : ℝ) : (starRingEnd ℂ) (g θ) = g (1 - θ) := by
    have hcos : Real.cos (2 * Real.pi * (1 - θ)) = Real.cos (2 * Real.pi * θ) := by
      rw [show 2 * Real.pi * (1 - θ) = -(2 * Real.pi * θ) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    have hsin : Real.sin (2 * Real.pi * (1 - θ)) = -Real.sin (2 * Real.pi * θ) := by
      rw [show 2 * Real.pi * (1 - θ) = -(2 * Real.pi * θ) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg]
    have hexp1 : Complex.exp (-(↑j * (2 * ↑Real.pi * I))) = 1 := by
      rw [Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
    have hper : Complex.exp (-I * ↑j * ↑(2 * Real.pi * (1 - θ))) =
        Complex.exp (I * ↑j * ↑(2 * Real.pi * θ)) := by
      rw [show -I * (j : ℂ) * ↑(2 * Real.pi * (1 - θ)) =
          I * ↑j * ↑(2 * Real.pi * θ) + -(↑j * (2 * ↑Real.pi * I)) by push_cast; ring,
        Complex.exp_add, hexp1, mul_one]
    dsimp only [g]; rw [hcos, hsin, hper]
    simp only [map_mul, ← Complex.exp_conj, map_add, map_neg, Complex.conj_ofReal,
      Complex.conj_I, map_natCast, Complex.ofReal_mul, Complex.ofReal_neg]; ring_nf
  rw [hg, Complex.star_def, ← intervalIntegral.intervalIntegral_conj,
    intervalIntegral.integral_congr fun θ _ ↦ hsymm θ,
    intervalIntegral.integral_comp_sub_left g 1]; norm_num

/-- Schwarz reflection $S_m(\overline{z}) = \overline{S_m(z)}$ of `faberExpPartialSum`
(`a + b ≠ 0`). -/
theorem eval_faberExpPartialSum_star (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0) (m : ℕ) (z : ℂ) :
    (faberExpPartialSum d a b m).eval (star z) =
      star ((faberExpPartialSum d a b m).eval z) := by
  rw [eval_faberExpPartialSum, eval_faberExpPartialSum, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp := Polynomial.aeval_algHom_apply Complex.conjAe.toAlgHom z
    (Polynomial.faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j)
  rw [map_mul, show (starRingEnd ℂ) (faberExpCoeff d a b j) = faberExpCoeff d a b j from
    star_faberExpCoeff d hab j]
  exact congrArg (faberExpCoeff d a b j * ·) hp

/-- Equal amplification modulus $|S_m(-i\omega)| = |S_m(i\omega)|$ at conjugate imaginary
eigenvalues (`a + b ≠ 0`). -/
theorem norm_eval_faberExpPartialSum_neg_I_mul (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0) (m : ℕ)
    (ω : ℝ) :
    ‖(faberExpPartialSum d a b m).eval (-(I * ↑ω))‖ =
      ‖(faberExpPartialSum d a b m).eval (I * ↑ω)‖ := by
  rw [show -(I * (ω : ℂ)) = star (I * (ω : ℂ)) by simp,
    eval_faberExpPartialSum_star d hab m, norm_star]

end AmplificationAndSpectra

/-! ### 2. Von Neumann Stability, CFL Threshold, and 1D-to-2D $\sqrt{2}$ Scaling -/
section VonNeumannStability

private theorem forall_mem_pair {α : Type*} {p : α → Prop} {a b : α} :
    (∀ x ∈ ({a, b} : Set α), p x) ↔ p a ∧ p b := by simp

/-- Von Neumann spectral-radius stability predicate $\rho(\boldsymbol{G}) \le 1 + \epsilon$. -/
def IsVonNeumannStable {n : Type*} [Fintype n] (ε : ℝ)
    (G : Matrix n n ℂ) : Prop := spectralRadius ℂ G ≤ ENNReal.ofReal (1 + ε)
/-- Definitional unfolding of `IsVonNeumannStable`. -/
theorem isVonNeumannStable_def {n : Type*} [Fintype n] (ε : ℝ)
    (G : Matrix n n ℂ) :
    IsVonNeumannStable ε G = (spectralRadius ℂ G ≤ ENNReal.ofReal (1 + ε)) := by rfl
/-- Characterization of `IsVonNeumannStable` via `spectralRadius ℂ`. -/
@[simp, grind =] theorem isVonNeumannStable_iff {n : Type*} [Fintype n] (ε : ℝ)
    (G : Matrix n n ℂ) :
    IsVonNeumannStable ε G ↔ spectralRadius ℂ G ≤ ENNReal.ofReal (1 + ε) := by rfl

/-- Pointwise eigenvalue characterization of `IsVonNeumannStable` when `0 ≤ 1 + ε`. -/
theorem isVonNeumannStable_iff_forall_mem_spectrum {n : Type*} [Fintype n]
    [DecidableEq n] {ε : ℝ} (hε : 0 ≤ 1 + ε) (G : Matrix n n ℂ) :
    IsVonNeumannStable ε G ↔ ∀ μ ∈ spectrum ℂ G, ‖μ‖ ≤ 1 + ε := by
  rw [isVonNeumannStable_iff, spectralRadius_eq_of_unital, iSup₂_le_iff]
  refine forall_congr' fun μ ↦ forall_congr' fun _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hε, coe_nnNorm]

/-- Single-mode modulus criterion for von Neumann stability of the 1D 1SD Faber amplification
matrix (`0 ≤ 1 + ε`, `a + b ≠ 0`, `g11 * g21 = -σ^2`). -/
theorem isVonNeumannStable_symbol1D1SD_iff {ε d a b : ℝ} (hε : 0 ≤ 1 + ε) (hab : a + b ≠ 0)
    (m : ℕ) (α : ℝ) {g11 g21 : ℂ} {σ : ℝ} (hg : g11 * g21 = -((σ : ℂ) ^ 2)) :
    IsVonNeumannStable ε (faberAmplificationMatrix d a b m (symbol1D1SD α g11 g21)) ↔
      ‖(faberExpPartialSum d a b m).eval (I * ↑(α * σ))‖ ≤ 1 + ε := by
  rw [isVonNeumannStable_iff_forall_mem_spectrum hε,
    spectrum_faberAmplificationMatrix_symbol1D1SD d a b m α hg, forall_mem_pair,
    norm_eval_faberExpPartialSum_neg_I_mul d hab m (α * σ), and_self]

/-- Courant–Friedrichs–Lewy stability threshold $c_{\mathrm{CFL}} = \sup\{\alpha \ge 0 \mid
\forall \theta \in W,\; \rho(\boldsymbol{G}(\alpha, \theta)) \le 1 + \epsilon\}$. -/
def cflThreshold {Θ : Type*} (W : Set Θ) (ε : ℝ) {n : Type*} [Fintype n]
    (G : ℝ → Θ → Matrix n n ℂ) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ ∀ θ ∈ W, IsVonNeumannStable ε (G α θ)}
/-- Definitional unfolding of `cflThreshold`. -/
theorem cflThreshold_def {Θ : Type*} (W : Set Θ) (ε : ℝ) {n : Type*} [Fintype n]
    (G : ℝ → Θ → Matrix n n ℂ) :
    cflThreshold W ε G = sSup {α : ℝ | 0 ≤ α ∧ ∀ θ ∈ W, IsVonNeumannStable ε (G α θ)} := by rfl
/-- Evaluation formula for `cflThreshold`. -/
@[simp, grind =] theorem cflThreshold_apply {Θ : Type*} (W : Set Θ) (ε : ℝ) {n : Type*}
    [Fintype n] (G : ℝ → Θ → Matrix n n ℂ) :
    cflThreshold W ε G = sSup {α : ℝ | 0 ≤ α ∧ ∀ θ ∈ W, IsVonNeumannStable ε (G α θ)} := by rfl

/-- Computational stability cost $\mathrm{N}^{\mathrm{CFL}}_{\mathrm{op}} =
\text{\#MVOs} / c_{\mathrm{CFL}}$. -/
def cflOpCount (mvos cCFL : ℝ) : ℝ := mvos / cCFL
/-- Definitional unfolding of `cflOpCount`. -/
theorem cflOpCount_def (mvos cCFL : ℝ) : cflOpCount mvos cCFL = mvos / cCFL := by rfl
/-- Evaluation formula for `cflOpCount`. -/
@[simp, grind =] theorem cflOpCount_apply (mvos cCFL : ℝ) :
    cflOpCount mvos cCFL = mvos / cCFL := by rfl
/-- Strict positivity of `cflOpCount` when `0 < mvos` and `0 < cCFL`. -/
theorem cflOpCount_pos {mvos cCFL : ℝ} (hm : 0 < mvos) (hc : 0 < cCFL) :
    0 < cflOpCount mvos cCFL := by rw [cflOpCount_def]; exact div_pos hm hc
/-- Specialization of `cflOpCount` to `s`-step scaling-and-squaring of degree `m`. -/
theorem cflOpCount_scalingSquaring (s m : ℕ) (cCFL : ℝ) :
    cflOpCount ((s * m : ℕ) : ℝ) cCFL = (s : ℝ) * (m : ℝ) / cCFL := by
  rw [cflOpCount_def, Nat.cast_mul]

/-- Asymptotic degree enhancement of von Neumann stability on centered ellipses `(0, a, b)`
for `|α * σ| ≤ L ≤ b` and tolerance `ε > 0`. -/
theorem exists_degree_isVonNeumannStable_symbol1D1SD {a b ε L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (hL0 : 0 ≤ L) (hLb : L ≤ b) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (α σ : ℝ) (g11 g21 : ℂ), |α * σ| ≤ L →
      g11 * g21 = -((σ : ℂ) ^ 2) →
      IsVonNeumannStable ε (faberAmplificationMatrix 0 a b m (symbol1D1SD α g11 g21)) := by
  have hunif :=
    (Complex.hasUniformFaberSeries_exp_closedFaberEllipse 0 ha hb).tendstoUniformlyOn
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
  refine ⟨K, fun m hm α σ g11 g21 hασ hg ↦ ?_⟩
  have hb0 : 0 ≤ b := hL0.trans hLb
  rw [isVonNeumannStable_symbol1D1SD_iff (by linarith) (add_pos ha hb).ne' m α hg]
  have hz : I * ↑(α * σ) ∈ Complex.closedFaberEllipse (0 : ℂ) a b := by
    rw [Complex.mem_closedFaberEllipse_iff]
    have hsq := pow_le_one₀ (div_nonneg (abs_nonneg (α * σ)) hb0)
      ((div_le_one hb).mpr (hασ.trans hLb)) (n := 2)
    rw [div_pow, sq_abs, ← div_pow] at hsq; simpa using hsq
  have hsum : (faberExpPartialSum 0 a b m).eval (I * ↑(α * σ)) = ∑ j ∈ Finset.range (m + 1),
      Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap 0 a b) 1 j *
      ((Polynomial.faberEllipsePoly 0 (Complex.faberCapacity a b)
        (Complex.faberC1 a b) j).map (algebraMap ℝ ℂ)).eval (I * ↑(α * σ)) := by
    rw [faberExpPartialSum_def, Complex.eval_faberPartialSum]; simp_rw [faberExpCoeff_def]
  have hdist := hK (m + 1) (by omega) (I * ↑(α * σ)) hz
  rw [dist_eq_norm, norm_sub_rev, ← hsum] at hdist
  have hexp : ‖Complex.exp (I * ↑(α * σ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  linarith [norm_le_norm_add_norm_sub' ((faberExpPartialSum 0 a b m).eval (I * ↑(α * σ)))
    (Complex.exp (I * ↑(α * σ)))]

private theorem image_amp_Icc {σ : ℝ → ℝ} (hcont : ContinuousOn σ (Set.Icc 0 Real.pi))
    (h0 : σ 0 = 0) (hbds : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ σ θ ∧ σ θ ≤ σ Real.pi) :
    σ '' Set.Icc 0 Real.pi = Set.Icc 0 (σ Real.pi) :=
  Subset.antisymm (by rintro _ ⟨θ, hθ, rfl⟩; exact hbds θ hθ)
    (by simpa only [h0] using intermediate_value_Icc Real.pi_nonneg hcont)

private theorem image_sqrt_add_sq_Icc_prod {σ : ℝ → ℝ}
    (hcont : ContinuousOn σ (Set.Icc 0 Real.pi)) (h0 : σ 0 = 0)
    (hbds : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ σ θ ∧ σ θ ≤ σ Real.pi) :
    (fun p : ℝ × ℝ ↦ Real.sqrt (σ p.1 ^ 2 + σ p.2 ^ 2)) ''
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) = Set.Icc 0 (Real.sqrt 2 * σ Real.pi) := by
  have hpi : 0 ≤ σ Real.pi := (hbds Real.pi ⟨Real.pi_nonneg, le_rfl⟩).1
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨⟨θx, θy⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hpi)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [pow_le_pow_left₀ (hbds θx hx).1 (hbds θx hx).2 2,
      pow_le_pow_left₀ (hbds θy hy).1 (hbds θy hy).2 2]
  · obtain ⟨θ, hθ, hθy⟩ := intermediate_value_Icc Real.pi_nonneg (continuousOn_const.mul hcont)
      (show y ∈ Set.Icc (Real.sqrt 2 * σ 0) (Real.sqrt 2 * σ Real.pi) by simpa [h0] using hy)
    refine ⟨(θ, θ), ⟨hθ, hθ⟩, ?_⟩; dsimp only
    rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (hbds θ hθ).1]
    exact hθy

private theorem forall_2d_iff_forall_1d {σ : ℝ → ℝ}
    (hc : ContinuousOn σ (Set.Icc 0 Real.pi)) (h0 : σ 0 = 0)
    (hb : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ σ θ ∧ σ θ ≤ σ Real.pi) (P : ℝ → Prop) :
    (∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi, P (Real.sqrt (σ p.1 ^ 2 + σ p.2 ^ 2))) ↔
      (∀ θ ∈ Set.Icc 0 Real.pi, P (Real.sqrt 2 * σ θ)) := by
  have him1 : (fun θ ↦ Real.sqrt 2 * σ θ) '' Set.Icc 0 Real.pi =
      Set.Icc 0 (Real.sqrt 2 * σ Real.pi) :=
    image_amp_Icc (continuousOn_const.mul hc) (by simp [h0]) fun θ hθ ↦
      ⟨mul_nonneg (Real.sqrt_nonneg 2) (hb θ hθ).1,
        mul_le_mul_of_nonneg_left (hb θ hθ).2 (Real.sqrt_nonneg 2)⟩
  rw [← Set.forall_mem_image, image_sqrt_add_sq_Icc_prod hc h0 hb, ← him1, Set.forall_mem_image]

private theorem sin_half_bounds {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 ≤ Real.sin (θ / 2) ∧ Real.sin (θ / 2) ≤ 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]),
    Real.sin_le_one _⟩

private theorem staggered4Amp_bounds_Icc : ContinuousOn staggered4Amp (Set.Icc 0 Real.pi) ∧
    staggered4Amp 0 = 0 ∧
    ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ staggered4Amp θ ∧ staggered4Amp θ ≤ staggered4Amp Real.pi := by
  refine ⟨?_, staggered4Amp_zero, fun θ hθ ↦ ?_⟩
  · rw [show staggered4Amp = fun θ ↦ (27 * Real.sin (θ / 2) - Real.sin (3 * θ / 2)) / 12
      from funext staggered4Amp_def]; fun_prop
  · obtain ⟨hs0, hs1⟩ := sin_half_bounds hθ
    rw [staggered4Amp_eq_sin, staggered4Amp_pi]
    exact ⟨by positivity, by linarith [pow_le_one₀ hs0 hs1 (n := 3)]⟩

private theorem staggered8Amp_bounds_Icc : ContinuousOn staggered8Amp (Set.Icc 0 Real.pi) ∧
    staggered8Amp 0 = 0 ∧
    ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ staggered8Amp θ ∧ staggered8Amp θ ≤ staggered8Amp Real.pi := by
  refine ⟨?_, staggered8Amp_zero, fun θ hθ ↦ ?_⟩
  · rw [show staggered8Amp = fun θ ↦ (1225 / 512) * (Real.sin (θ / 2) -
        Real.sin (3 * θ / 2) / 15 + Real.sin (5 * θ / 2) / 125 -
        Real.sin (7 * θ / 2) / 1715) from funext staggered8Amp_def]; fun_prop
  · obtain ⟨hs0, hs1⟩ := sin_half_bounds hθ
    have h3 : Real.sin (θ / 2) ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
    have h5 : Real.sin (θ / 2) ^ 5 ≤ 1 := pow_le_one₀ hs0 hs1
    have h7 : Real.sin (θ / 2) ^ 7 ≤ 1 := pow_le_one₀ hs0 hs1
    rw [staggered8Amp_eq_sin, staggered8Amp_pi]; exact ⟨by positivity, by linarith⟩

private theorem sqrt_neg_centered_bounds {h : ℝ → ℝ} (hc : Continuous h) (h0 : h 0 = 0)
    (hge : ∀ θ, h Real.pi ≤ h θ) :
    ContinuousOn (fun θ ↦ Real.sqrt (-h θ)) (Set.Icc 0 Real.pi) ∧ Real.sqrt (-h 0) = 0 ∧
      ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ Real.sqrt (-h θ) ∧
        Real.sqrt (-h θ) ≤ Real.sqrt (-h Real.pi) :=
  ⟨(Real.continuous_sqrt.comp hc.neg).continuousOn, by simp [h0], fun θ _ ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (neg_le_neg (hge θ))⟩⟩

private theorem sqrt_neg_centered4H_bounds_Icc :
    ContinuousOn (fun θ ↦ Real.sqrt (-centered4H θ)) (Set.Icc 0 Real.pi) ∧
      Real.sqrt (-centered4H 0) = 0 ∧ ∀ θ ∈ Set.Icc 0 Real.pi,
        0 ≤ Real.sqrt (-centered4H θ) ∧
          Real.sqrt (-centered4H θ) ≤ Real.sqrt (-centered4H Real.pi) := by
  have hc : Continuous centered4H := by
    rw [show centered4H = fun θ ↦ -(1 / 6) * Real.cos (2 * θ) + (8 / 3) * Real.cos θ - 5 / 2
      from funext centered4H_def]; fun_prop
  exact sqrt_neg_centered_bounds hc centered4H_zero
    fun θ ↦ by rw [centered4H_pi]; exact centered4H_ge θ

private theorem sqrt_neg_centered8H_bounds_Icc :
    ContinuousOn (fun θ ↦ Real.sqrt (-centered8H θ)) (Set.Icc 0 Real.pi) ∧
      Real.sqrt (-centered8H 0) = 0 ∧ ∀ θ ∈ Set.Icc 0 Real.pi,
        0 ≤ Real.sqrt (-centered8H θ) ∧
          Real.sqrt (-centered8H θ) ≤ Real.sqrt (-centered8H Real.pi) := by
  have hc : Continuous centered8H := by
    rw [show centered8H = fun θ ↦ -(1 / 280) * Real.cos (4 * θ) +
        (16 / 315) * Real.cos (3 * θ) - (2 / 5) * Real.cos (2 * θ) +
        (16 / 5) * Real.cos θ - 205 / 72 from funext centered8H_def]; fun_prop
  exact sqrt_neg_centered_bounds hc centered8H_zero
    fun θ ↦ by rw [centered8H_pi]; exact centered8H_ge θ

/-- One-dimensional frequency range `staggered4Amp '' [0, π] = [0, 7 / 3]`. -/
theorem image_staggered4Amp_Icc :
    staggered4Amp '' Set.Icc 0 Real.pi = Set.Icc 0 (staggered4Amp Real.pi) :=
  let ⟨hc, h0, hb⟩ := staggered4Amp_bounds_Icc; image_amp_Icc hc h0 hb

/-- Two-dimensional frequency range `[0, √2 * (7 / 3)]` of `staggered4Amp` on `[0, π]²`. -/
theorem image_sqrt_staggered4Amp_sq_Icc_prod :
    (fun p : ℝ × ℝ ↦ Real.sqrt (staggered4Amp p.1 ^ 2 + staggered4Amp p.2 ^ 2)) ''
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) =
      Set.Icc 0 (Real.sqrt 2 * staggered4Amp Real.pi) :=
  let ⟨hc, h0, hb⟩ := staggered4Amp_bounds_Icc; image_sqrt_add_sq_Icc_prod hc h0 hb

/-- One-dimensional frequency range `(θ ↦ √(-centered4H θ)) '' [0, π] = [0, √(16 / 3)]`. -/
theorem image_sqrt_neg_centered4H_Icc :
    (fun θ ↦ Real.sqrt (-centered4H θ)) '' Set.Icc 0 Real.pi =
      Set.Icc 0 (Real.sqrt (-centered4H Real.pi)) :=
  let ⟨hc, h0, hb⟩ := sqrt_neg_centered4H_bounds_Icc; image_amp_Icc hc h0 hb

/-- Two-dimensional frequency range `[0, √2 * √(16 / 3)]` of `centered4H` on `[0, π]²`. -/
theorem image_sqrt_neg_add_centered4H_Icc_prod :
    (fun p : ℝ × ℝ ↦ Real.sqrt (-(centered4H p.1 + centered4H p.2))) ''
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) =
      Set.Icc 0 (Real.sqrt 2 * Real.sqrt (-centered4H Real.pi)) := by
  let ⟨hc, h0, hb⟩ := sqrt_neg_centered4H_bounds_Icc
  rw [← image_sqrt_add_sq_Icc_prod hc h0 hb]
  refine Set.image_congr fun p _ ↦ congrArg Real.sqrt ?_
  rw [Real.sq_sqrt (neg_nonneg.mpr (centered4H_nonpos p.1)),
    Real.sq_sqrt (neg_nonneg.mpr (centered4H_nonpos p.2))]; ring

private theorem sSup_div_sqrt_two_eq {P1 P2 : ℝ → Prop}
    (heq : ∀ α : ℝ, P2 α ↔ P1 (Real.sqrt 2 * α)) :
    sSup {α : ℝ | 0 ≤ α ∧ P2 α} = sSup {β : ℝ | 0 ≤ β ∧ P1 β} / Real.sqrt 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hset : {α : ℝ | 0 ≤ α ∧ P2 α} = (Real.sqrt 2)⁻¹ • {β : ℝ | 0 ≤ β ∧ P1 β} := by
    ext α; constructor
    · rintro ⟨hα, hp2⟩
      exact ⟨Real.sqrt 2 * α, ⟨mul_nonneg hs2.le hα, (heq α).mp hp2⟩,
        by dsimp only; rw [smul_eq_mul, inv_mul_cancel_left₀ hs2.ne']⟩
    · rintro ⟨β, ⟨hβ, hp1⟩, rfl⟩
      exact ⟨mul_nonneg (inv_nonneg.mpr hs2.le) hβ,
        (heq _).mpr (by simpa [smul_eq_mul, mul_inv_cancel_left₀ hs2.ne'] using hp1)⟩
  rw [hset, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hs2.le), smul_eq_mul, div_eq_inv_mul]

private theorem isVonNeumannStable_2d2sd_iff_1d2sd {h : ℝ → ℝ} (hh : ∀ θ, h θ ≤ 0)
    (hc : ContinuousOn (fun θ ↦ Real.sqrt (-h θ)) (Set.Icc 0 Real.pi))
    (h0 : Real.sqrt (-h 0) = 0)
    (hb : ∀ θ ∈ Set.Icc 0 Real.pi,
      0 ≤ Real.sqrt (-h θ) ∧ Real.sqrt (-h θ) ≤ Real.sqrt (-h Real.pi))
    (d a b α : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε) (m : ℕ) :
    (∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi, IsVonNeumannStable ε
        (faberAmplificationMatrix d a b m (symbol2D2SD α (h p.1) (h p.2)))) ↔
      (∀ θ ∈ Set.Icc 0 Real.pi, IsVonNeumannStable ε
        (faberAmplificationMatrix d a b m (symbol1D2SD (Real.sqrt 2 * α) (h θ)))) := by
  let Q : ℝ → Prop := fun r ↦ ‖(faberExpPartialSum d a b m).eval (I * ↑(α * r))‖ ≤ 1 + ε ∧
    ‖(faberExpPartialSum d a b m).eval (-(I * ↑(α * r)))‖ ≤ 1 + ε
  refine (forall₂_congr fun p _ ↦ ?_).trans
    ((forall_2d_iff_forall_1d hc h0 hb Q).trans (forall₂_congr fun θ _ ↦ ?_))
  · rw [isVonNeumannStable_iff_forall_mem_spectrum hε,
      spectrum_faberAmplificationMatrix_symbol2D2SD d a b m α (hh p.1) (hh p.2),
      forall_mem_pair]
    have hsq : -(h p.1 + h p.2) = Real.sqrt (-h p.1) ^ 2 + Real.sqrt (-h p.2) ^ 2 := by
      rw [Real.sq_sqrt (neg_nonneg.mpr (hh p.1)), Real.sq_sqrt (neg_nonneg.mpr (hh p.2))]; ring
    dsimp only [Q]; rw [hsq]
  · rw [isVonNeumannStable_iff_forall_mem_spectrum hε,
      spectrum_faberAmplificationMatrix_symbol1D2SD d a b m (Real.sqrt 2 * α) (hh θ),
      forall_mem_pair]
    dsimp only [Q]
    rw [show α * (Real.sqrt 2 * Real.sqrt (-h θ)) = Real.sqrt 2 * α * Real.sqrt (-h θ) by ring]

/-- Exact 1D-to-2D $\sqrt{2}$ von Neumann stability equivalence for fourth-order 2SD
acoustics. -/
theorem isVonNeumannStable_symbol2D2SD_centered4H_iff (d a b α : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (m : ℕ) :
    (∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi,
        IsVonNeumannStable ε (faberAmplificationMatrix d a b m
          (symbol2D2SD α (centered4H p.1) (centered4H p.2)))) ↔
      (∀ θ ∈ Set.Icc 0 Real.pi, IsVonNeumannStable ε (faberAmplificationMatrix d a b m
        (symbol1D2SD (Real.sqrt 2 * α) (centered4H θ)))) :=
  let ⟨hc, h0, hb⟩ := sqrt_neg_centered4H_bounds_Icc
  isVonNeumannStable_2d2sd_iff_1d2sd centered4H_nonpos hc h0 hb d a b α hε m

/-- Exact 1D-to-2D $\sqrt{2}$ CFL threshold identity for fourth-order 2SD acoustics. -/
theorem cflThreshold_symbol2D2SD_centered4H (d a b : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε) (m : ℕ) :
    cflThreshold (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) ε
        (fun α p ↦ faberAmplificationMatrix d a b m
          (symbol2D2SD α (centered4H p.1) (centered4H p.2))) =
      cflThreshold (Set.Icc 0 Real.pi) ε
        (fun α θ ↦ faberAmplificationMatrix d a b m
          (symbol1D2SD α (centered4H θ))) / Real.sqrt 2 := by
  rw [cflThreshold_def, cflThreshold_def]
  exact sSup_div_sqrt_two_eq fun α ↦ isVonNeumannStable_symbol2D2SD_centered4H_iff d a b α hε m

/-- Exact 1D-to-2D $\sqrt{2}$ CFL threshold identity for eighth-order 2SD acoustics. -/
theorem cflThreshold_symbol2D2SD_centered8H (d a b : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε) (m : ℕ) :
    cflThreshold (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) ε
        (fun α p ↦ faberAmplificationMatrix d a b m
          (symbol2D2SD α (centered8H p.1) (centered8H p.2))) =
      cflThreshold (Set.Icc 0 Real.pi) ε
        (fun α θ ↦ faberAmplificationMatrix d a b m
          (symbol1D2SD α (centered8H θ))) / Real.sqrt 2 := by
  let ⟨hc, h0, hb⟩ := sqrt_neg_centered8H_bounds_Icc
  rw [cflThreshold_def, cflThreshold_def]
  exact sSup_div_sqrt_two_eq fun α ↦
    isVonNeumannStable_2d2sd_iff_1d2sd centered8H_nonpos hc h0 hb d a b α hε m

private theorem isVonNeumannStable_2d1sd_iff_1d1sd {g1 g2 : ℝ → ℂ} {σ : ℝ → ℝ}
    (hg : ∀ θ, g1 θ * g2 θ = -((σ θ : ℂ) ^ 2))
    (hc : ContinuousOn σ (Set.Icc 0 Real.pi)) (h0 : σ 0 = 0)
    (hb : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ σ θ ∧ σ θ ≤ σ Real.pi)
    (d a b α : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε) (m : ℕ) :
    (∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi, IsVonNeumannStable ε
        (faberAmplificationMatrix d a b m
          (symbol2D1SD α (g1 p.1) (g1 p.2) (g2 p.1) (g2 p.2)))) ↔
      (∀ θ ∈ Set.Icc 0 Real.pi, IsVonNeumannStable ε
        (faberAmplificationMatrix d a b m (symbol1D1SD (Real.sqrt 2 * α) (g1 θ) (g2 θ)))) := by
  let Q : ℝ → Prop := fun r ↦ ‖(faberExpPartialSum d a b m).eval (I * ↑(α * r))‖ ≤ 1 + ε ∧
    ‖(faberExpPartialSum d a b m).eval (-(I * ↑(α * r)))‖ ≤ 1 + ε
  have h1d : (∀ θ ∈ Set.Icc 0 Real.pi, IsVonNeumannStable ε (faberAmplificationMatrix d a b m
        (symbol1D1SD (Real.sqrt 2 * α) (g1 θ) (g2 θ)))) ↔
      (∀ θ ∈ Set.Icc 0 Real.pi, Q (Real.sqrt 2 * σ θ)) := forall₂_congr fun θ _ ↦ by
    rw [isVonNeumannStable_iff_forall_mem_spectrum hε,
      spectrum_faberAmplificationMatrix_symbol1D1SD d a b m (Real.sqrt 2 * α) (hg θ),
      forall_mem_pair]
    dsimp only [Q]; rw [show Real.sqrt 2 * α * σ θ = α * (Real.sqrt 2 * σ θ) by ring]
  rw [h1d, ← forall_2d_iff_forall_1d hc h0 hb Q]
  constructor
  · intro h2 p hp
    have hst := (isVonNeumannStable_iff_forall_mem_spectrum hε _).mp (h2 p hp)
    rw [spectrum_faberAmplificationMatrix_symbol2D1SD d a b m α (hg p.1) (hg p.2)] at hst
    exact ⟨hst _ (Or.inr (Or.inl rfl)), hst _ (Or.inr (Or.inr rfl))⟩
  · intro hQ p hp
    rw [isVonNeumannStable_iff_forall_mem_spectrum hε,
      spectrum_faberAmplificationMatrix_symbol2D1SD d a b m α (hg p.1) (hg p.2)]
    have h00 := (hQ (0, 0) ⟨⟨le_rfl, Real.pi_nonneg⟩, ⟨le_rfl, Real.pi_nonneg⟩⟩).1
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero, mul_zero, Complex.ofReal_zero] at h00
    rintro z (rfl | rfl | rfl); exacts [h00, (hQ p hp).1, (hQ p hp).2]

/-- Exact 1D-to-2D $\sqrt{2}$ von Neumann stability equivalence for fourth-order 1SD
acoustics. -/
theorem isVonNeumannStable_symbol2D1SD_staggered4_iff (d a b α : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε)
    (m : ℕ) :
    (∀ p ∈ Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi,
        IsVonNeumannStable ε (faberAmplificationMatrix d a b m
          (symbol2D1SD α (staggered4G11 p.1) (staggered4G11 p.2)
            (staggered4G21 p.1) (staggered4G21 p.2)))) ↔
      (∀ θ ∈ Set.Icc 0 Real.pi, IsVonNeumannStable ε (faberAmplificationMatrix d a b m
        (symbol1D1SD (Real.sqrt 2 * α) (staggered4G11 θ) (staggered4G21 θ)))) :=
  let ⟨hc, h0, hb⟩ := staggered4Amp_bounds_Icc
  isVonNeumannStable_2d1sd_iff_1d1sd staggered4G11_mul_staggered4G21 hc h0 hb d a b α hε m

/-- Exact 1D-to-2D $\sqrt{2}$ CFL threshold identity for fourth-order staggered 1SD
acoustics. -/
theorem cflThreshold_symbol2D1SD_staggered4 (d a b : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε) (m : ℕ) :
    cflThreshold (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) ε
        (fun α p ↦ faberAmplificationMatrix d a b m
          (symbol2D1SD α (staggered4G11 p.1) (staggered4G11 p.2)
            (staggered4G21 p.1) (staggered4G21 p.2))) =
      cflThreshold (Set.Icc 0 Real.pi) ε
        (fun α θ ↦ faberAmplificationMatrix d a b m
          (symbol1D1SD α (staggered4G11 θ) (staggered4G21 θ))) / Real.sqrt 2 := by
  rw [cflThreshold_def, cflThreshold_def]
  exact sSup_div_sqrt_two_eq fun α ↦ isVonNeumannStable_symbol2D1SD_staggered4_iff d a b α hε m

/-- Exact 1D-to-2D $\sqrt{2}$ CFL threshold identity for eighth-order staggered 1SD
acoustics. -/
theorem cflThreshold_symbol2D1SD_staggered8 (d a b : ℝ) {ε : ℝ} (hε : 0 ≤ 1 + ε) (m : ℕ) :
    cflThreshold (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) ε
        (fun α p ↦ faberAmplificationMatrix d a b m
          (symbol2D1SD α (staggered8G11 p.1) (staggered8G11 p.2)
            (staggered8G21 p.1) (staggered8G21 p.2))) =
      cflThreshold (Set.Icc 0 Real.pi) ε
        (fun α θ ↦ faberAmplificationMatrix d a b m
          (symbol1D1SD α (staggered8G11 θ) (staggered8G21 θ))) / Real.sqrt 2 := by
  let ⟨hc, h0, hb⟩ := staggered8Amp_bounds_Icc
  rw [cflThreshold_def, cflThreshold_def]
  exact sSup_div_sqrt_two_eq fun α ↦
    isVonNeumannStable_2d1sd_iff_1d1sd staggered8G11_mul_staggered8G21 hc h0 hb d a b α hε m

end VonNeumannStability

/-! ### 3. Numerical Dispersion, Asymptotic Consistency, and Dispersion Efficiency -/
section NumericalDispersion

/-- Numerical angular frequency $w_{\mathrm{num}} = |\arg(\mu)| / \Delta t$. -/
def numericalAngularFreq (dt : ℝ) (μ : ℂ) : ℝ := |Complex.arg μ| / dt
/-- Definitional unfolding of `numericalAngularFreq`. -/
theorem numericalAngularFreq_def (dt : ℝ) (μ : ℂ) :
    numericalAngularFreq dt μ = |Complex.arg μ| / dt := by rfl
/-- Evaluation formula for `numericalAngularFreq`. -/
@[simp, grind =] theorem numericalAngularFreq_apply (dt : ℝ) (μ : ℂ) :
    numericalAngularFreq dt μ = |Complex.arg μ| / dt := by rfl

/-- Numerical phase velocity $c_{\mathrm{num}} = w_{\mathrm{num}} / k$. -/
def numericalPhaseVelocity (k dt : ℝ) (μ : ℂ) : ℝ := numericalAngularFreq dt μ / k
/-- Definitional unfolding of `numericalPhaseVelocity`. -/
theorem numericalPhaseVelocity_def (k dt : ℝ) (μ : ℂ) :
    numericalPhaseVelocity k dt μ = numericalAngularFreq dt μ / k := by rfl
/-- Evaluation formula for `numericalPhaseVelocity`. -/
@[simp, grind =] theorem numericalPhaseVelocity_apply (k dt : ℝ) (μ : ℂ) :
    numericalPhaseVelocity k dt μ = numericalAngularFreq dt μ / k := by rfl

/-- Numerical dispersion ratio $R = w_{\mathrm{num}} / (k c)$. -/
def dispersionRatio (c k wNum : ℝ) : ℝ := wNum / (k * c)
/-- Definitional unfolding of `dispersionRatio`. -/
theorem dispersionRatio_def (c k wNum : ℝ) : dispersionRatio c k wNum = wNum / (k * c) := by rfl
/-- Evaluation formula for `dispersionRatio`. -/
@[simp, grind =] theorem dispersionRatio_apply (c k wNum : ℝ) :
    dispersionRatio c k wNum = wNum / (k * c) := by rfl

/-- Numerical dispersion error $|R - 1|$. -/
def dispersionError (R : ℝ) : ℝ := |R - 1|
/-- Definitional unfolding of `dispersionError`. -/
theorem dispersionError_def (R : ℝ) : dispersionError R = |R - 1| := by rfl
/-- Evaluation formula for `dispersionError`. -/
@[simp, grind =] theorem dispersionError_apply (R : ℝ) : dispersionError R = |R - 1| := by rfl

/-- Quotient identity $c_{\mathrm{num}} / c = R$ relating `numericalPhaseVelocity` and
`dispersionRatio`. -/
theorem numericalPhaseVelocity_div_eq_dispersionRatio (c k dt : ℝ) (μ : ℂ) :
    numericalPhaseVelocity k dt μ / c = dispersionRatio c k (numericalAngularFreq dt μ) := by
  rw [numericalPhaseVelocity_def, dispersionRatio_def, div_div]

/-- Vanishing of `dispersionError R` characterizes dispersionless propagation $R = 1$. -/
theorem dispersionError_eq_zero_iff (R : ℝ) :
    dispersionError R = 0 ↔ R = 1 := by
  rw [dispersionError_def, abs_eq_zero, sub_eq_zero]

/-- Conjugate invariance $w_{\mathrm{num}}(\overline{\mu}) = w_{\mathrm{num}}(\mu)$ of the
numerical angular frequency. -/
theorem numericalAngularFreq_star (dt : ℝ) (μ : ℂ) :
    numericalAngularFreq dt (star μ) = numericalAngularFreq dt μ := by
  rw [numericalAngularFreq_def, numericalAngularFreq_def, Complex.star_def, Complex.arg_conj]
  split_ifs with h <;> simp [h]

private theorem arg_exp_I_mul_of_mem_Icc {φ : ℝ} (h0 : 0 ≤ φ) (hpi : φ ≤ Real.pi) :
    Complex.arg (Complex.exp (I * ↑φ)) = φ := by
  rw [mul_comm, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- Exact-exponential dispersion ratio $R = \sigma / (k \Delta x)$ when `0 ≤ σ` and
`cflAlpha c dt dx * σ ≤ π`. -/
theorem dispersionRatio_exact_exp {dt dx c : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hc : 0 < c)
    (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (hφ : cflAlpha c dt dx * σ ≤ Real.pi) :
    dispersionRatio c k
      (numericalAngularFreq dt (Complex.exp (I * ↑(cflAlpha c dt dx * σ)))) = σ / (k * dx) := by
  have hφ0 : 0 ≤ cflAlpha c dt dx * σ := by
    rw [cflAlpha_def]; exact mul_nonneg (div_nonneg (mul_nonneg hc.le hdt.le) hdx.le) hσ
  rw [dispersionRatio_def, numericalAngularFreq_def, arg_exp_I_mul_of_mem_Icc hφ0 hφ,
    abs_of_nonneg hφ0, cflAlpha_def]
  field_simp [hdt.ne', hdx.ne', hc.ne']

private theorem hasDerivAt_sin_mul_div_two (a : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ Real.sin (a * θ / 2)) (a / 2) 0 := by
  have hlin : HasDerivAt (fun θ : ℝ ↦ a * θ / 2) (a / 2) 0 := by
    simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).const_mul a).div_const 2
  have hsin := hlin.sin; rwa [mul_zero, zero_div, Real.cos_zero, one_mul] at hsin

/-- Long-wave spatial consistency $\lim_{\theta \to 0, \theta \neq 0} \sigma_4(\theta)/\theta
= 1$ of `staggered4Amp`. -/
theorem tendsto_staggered4Amp_div_nhdsWithin_zero :
    Tendsto (fun θ : ℝ ↦ staggered4Amp θ / θ) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt staggered4Amp 1 0 := by
    rw [show staggered4Amp = fun θ : ℝ ↦
        (27 * Real.sin (1 * θ / 2) - Real.sin (3 * θ / 2)) / 12
      from funext fun θ ↦ by rw [staggered4Amp_def, one_mul]]
    have h := (((hasDerivAt_sin_mul_div_two 1).const_mul 27).sub
      (hasDerivAt_sin_mul_div_two 3)).div_const 12
    rw [show (27 * (1 / 2) - 3 / 2) / 12 = (1 : ℝ) by norm_num] at h; exact h
  simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd

/-- Long-wave spatial consistency $\lim_{\theta \to 0, \theta \neq 0} \sigma_8(\theta)/\theta
= 1$ of `staggered8Amp`. -/
theorem tendsto_staggered8Amp_div_nhdsWithin_zero :
    Tendsto (fun θ : ℝ ↦ staggered8Amp θ / θ) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt staggered8Amp 1 0 := by
    rw [show staggered8Amp = fun θ : ℝ ↦ (1225 / 512) * (Real.sin (1 * θ / 2) -
        Real.sin (3 * θ / 2) / 15 + Real.sin (5 * θ / 2) / 125 - Real.sin (7 * θ / 2) / 1715)
      from funext fun θ ↦ by rw [staggered8Amp_def, one_mul]]
    have h1 := (hasDerivAt_sin_mul_div_two 1).sub ((hasDerivAt_sin_mul_div_two 3).div_const 15)
    have h := ((h1.add ((hasDerivAt_sin_mul_div_two 5).div_const 125)).sub
      ((hasDerivAt_sin_mul_div_two 7).div_const 1715)).const_mul (1225 / 512)
    rw [show (1225 / 512 : ℝ) * (1 / 2 - 3 / 2 / 15 + 5 / 2 / 125 - 7 / 2 / 1715) = 1
      by norm_num] at h; exact h
  simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd

/-- Polynomial-degree convergence of the Faber numerical dispersion ratio at `I * (α * σ)` to
$\sigma / (k \Delta x)$ as $m \to \infty$. -/
theorem tendsto_dispersionRatio_faber_atTop (d : ℝ) {a b dt dx c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdt : 0 < dt) (hdx : 0 < dx) (hc : 0 < c) (k : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hφ : cflAlpha c dt dx * σ < Real.pi)
    (hel : I * ↑(cflAlpha c dt dx * σ) ∈ Complex.closedFaberEllipse (d : ℂ) a b) :
    Tendsto (fun m : ℕ ↦ dispersionRatio c k (numericalAngularFreq dt
      ((faberExpPartialSum d a b m).eval (I * ↑(cflAlpha c dt dx * σ)))))
      atTop (𝓝 (σ / (k * dx))) := by
  set φ := cflAlpha c dt dx * σ
  have hφ0 : 0 ≤ φ := by
    dsimp only [φ]; rw [cflAlpha_def]
    exact mul_nonneg (div_nonneg (mul_nonneg hc.le hdt.le) hdx.le) hσ
  have heval : Tendsto (fun m : ℕ ↦ (faberExpPartialSum d a b m).eval (I * ↑φ))
      atTop (𝓝 (Complex.exp (I * ↑φ))) := by
    refine (((Complex.hasUniformFaberSeries_exp_closedFaberEllipse d ha hb).tendsto_at
      hel).comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
    rw [Function.comp_apply, faberExpPartialSum_def, Complex.eval_faberPartialSum]
    simp_rw [faberExpCoeff_def]
  have hslit : Complex.exp (I * ↑φ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨by rw [arg_exp_I_mul_of_mem_Icc hφ0 hφ.le]; exact hφ.ne, Complex.exp_ne_zero _⟩
  have harg := (Complex.continuousAt_arg hslit).tendsto.comp heval
  have hw : Tendsto (fun m : ℕ ↦ dispersionRatio c k (numericalAngularFreq dt
      ((faberExpPartialSum d a b m).eval (I * ↑φ)))) atTop
      (𝓝 (dispersionRatio c k (numericalAngularFreq dt (Complex.exp (I * ↑φ))))) := by
    simp only [dispersionRatio_def, numericalAngularFreq_def]
    exact ((continuous_abs.tendsto _).comp harg |>.div_const dt).div_const (k * c)
  rwa [dispersionRatio_exact_exp hdt hdx hc k hσ hφ.le] at hw

/-- Maximum Courant number $\alpha_R = \sup\{\alpha \ge 0 \mid \forall \theta \in W,\;
\mathrm{err}(\alpha, \theta) \le \epsilon_R\}$ maintaining dispersion error within `εR`. -/
def dispersionAlphaThreshold {Θ : Type*} (W : Set Θ) (εR : ℝ) (err : ℝ → Θ → ℝ) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ ∀ θ ∈ W, err α θ ≤ εR}
/-- Definitional unfolding of `dispersionAlphaThreshold`. -/
theorem dispersionAlphaThreshold_def {Θ : Type*} (W : Set Θ) (εR : ℝ) (err : ℝ → Θ → ℝ) :
    dispersionAlphaThreshold W εR err = sSup {α : ℝ | 0 ≤ α ∧ ∀ θ ∈ W, err α θ ≤ εR} := by rfl
/-- Evaluation formula for `dispersionAlphaThreshold`. -/
@[simp, grind =] theorem dispersionAlphaThreshold_apply {Θ : Type*} (W : Set Θ) (εR : ℝ)
    (err : ℝ → Θ → ℝ) :
    dispersionAlphaThreshold W εR err = sSup {α : ℝ | 0 ≤ α ∧ ∀ θ ∈ W, err α θ ≤ εR} := by rfl

/-- Computational dispersion cost
$\mathrm{N}^{\alpha}_{\mathrm{op}} = \text{\#MVOs} / \alpha_R$. -/
def dispersionOpCount (mvos αR : ℝ) : ℝ := mvos / αR
/-- Definitional unfolding of `dispersionOpCount`. -/
theorem dispersionOpCount_def (mvos αR : ℝ) : dispersionOpCount mvos αR = mvos / αR := by rfl
/-- Evaluation formula for `dispersionOpCount`. -/
@[simp, grind =] theorem dispersionOpCount_apply (mvos αR : ℝ) :
    dispersionOpCount mvos αR = mvos / αR := by rfl
/-- Strict positivity of `dispersionOpCount` when `0 < mvos` and `0 < αR`. -/
theorem dispersionOpCount_pos {mvos αR : ℝ} (hm : 0 < mvos) (hα : 0 < αR) :
    0 < dispersionOpCount mvos αR := by rw [dispersionOpCount_def]; exact div_pos hm hα
/-- Antitonicity of `dispersionOpCount` in $\alpha_R$ when `0 ≤ mvos`. -/
theorem dispersionOpCount_antitone_alphaR {mvos α₁ α₂ : ℝ} (hm : 0 ≤ mvos) (hα₁ : 0 < α₁)
    (hle : α₁ ≤ α₂) : dispersionOpCount mvos α₂ ≤ dispersionOpCount mvos α₁ := by
  rw [dispersionOpCount_def, dispersionOpCount_def]; exact div_le_div_of_nonneg_left hm hα₁ hle

end NumericalDispersion

/-! ### 4. Convergence Time-Step Cost, Reference RK(9,7) Step, and Concrete Witnesses -/
section ConvergenceEfficiencyAndWitnesses

/-- Reference explicit Runge–Kutta RK(9,7) time-step size
$\Delta t = \Delta x / (8 c_{\max})$. -/
def rkReferenceTimeStep (dx cMax : ℝ) : ℝ := dx / (8 * cMax)
/-- Definitional unfolding of `rkReferenceTimeStep`. -/
theorem rkReferenceTimeStep_def (dx cMax : ℝ) :
    rkReferenceTimeStep dx cMax = dx / (8 * cMax) := by rfl
/-- Evaluation formula for `rkReferenceTimeStep`. -/
@[simp, grind =] theorem rkReferenceTimeStep_apply (dx cMax : ℝ) :
    rkReferenceTimeStep dx cMax = dx / (8 * cMax) := by rfl
/-- Strict positivity of `rkReferenceTimeStep` when `0 < dx` and `0 < cMax`. -/
theorem rkReferenceTimeStep_pos {dx cMax : ℝ} (hdx : 0 < dx) (hc : 0 < cMax) :
    0 < rkReferenceTimeStep dx cMax := by
  rw [rkReferenceTimeStep_def]; exact div_pos hdx (mul_pos (by norm_num) hc)
/-- Factor-of-two relation between the reference time-steps for the `1.524` and `3.048`
benchmark maximum velocities. -/
theorem rkReferenceTimeStep_tc1_eq_two_mul_tc3 (dx : ℝ) :
    rkReferenceTimeStep dx 1.524 = 2 * rkReferenceTimeStep dx 3.048 := by
  rw [rkReferenceTimeStep_def, rkReferenceTimeStep_def, tc3Velocity_max_eq_two_mul_tc1]; ring

/-- Maximum time-step size $\Delta t_{\max} = \sup\{\Delta t \ge 0 \mid
\mathrm{err}(\Delta t) \le \epsilon_{\Delta t}\}$ maintaining error within `εDt`. -/
def maxAdmissibleTimeStep (εDt : ℝ) (err : ℝ → ℝ) : ℝ :=
  sSup {dt : ℝ | 0 ≤ dt ∧ err dt ≤ εDt}
/-- Definitional unfolding of `maxAdmissibleTimeStep`. -/
theorem maxAdmissibleTimeStep_def (εDt : ℝ) (err : ℝ → ℝ) :
    maxAdmissibleTimeStep εDt err = sSup {dt : ℝ | 0 ≤ dt ∧ err dt ≤ εDt} := by rfl
/-- Evaluation formula for `maxAdmissibleTimeStep`. -/
@[simp, grind =] theorem maxAdmissibleTimeStep_apply (εDt : ℝ) (err : ℝ → ℝ) :
    maxAdmissibleTimeStep εDt err = sSup {dt : ℝ | 0 ≤ dt ∧ err dt ≤ εDt} := by rfl

/-- Computational operation count per unit physical time
$\mathrm{N}^{\Delta t}_{\mathrm{op}} = \text{\#MVOs} / \Delta t_{\max}$. -/
def timeStepOpCount (mvos dtMax : ℝ) : ℝ := mvos / dtMax
/-- Definitional unfolding of `timeStepOpCount`. -/
theorem timeStepOpCount_def (mvos dtMax : ℝ) :
    timeStepOpCount mvos dtMax = mvos / dtMax := by rfl
/-- Evaluation formula for `timeStepOpCount`. -/
@[simp, grind =] theorem timeStepOpCount_apply (mvos dtMax : ℝ) :
    timeStepOpCount mvos dtMax = mvos / dtMax := by rfl
/-- Antitonicity of `timeStepOpCount` in $\Delta t_{\max}$ when `0 ≤ mvos`. -/
theorem timeStepOpCount_antitone_dtMax {mvos dt₁ dt₂ : ℝ} (hm : 0 ≤ mvos) (hdt₁ : 0 < dt₁)
    (hle : dt₁ ≤ dt₂) : timeStepOpCount mvos dt₂ ≤ timeStepOpCount mvos dt₁ := by
  rw [timeStepOpCount_def, timeStepOpCount_def]; exact div_le_div_of_nonneg_left hm hdt₁ hle

/-- Degree-`1` unit-disk amplification spectrum `{1 + i α (7/3), 1 - i α (7/3)}` of the
fourth-order staggered 1D 1SD symbol at the Nyquist wavenumber `π`. -/
theorem spectrum_degree_one_unitDisk_symbol1D1SD_nyquist4 (α : ℝ) :
    spectrum ℂ (faberAmplificationMatrix 0 1 1 1
        (symbol1D1SD α (staggered4G11 Real.pi) (staggered4G21 Real.pi))) =
      {1 + I * ↑(α * (7 / 3)), 1 - I * ↑(α * (7 / 3))} := by
  have hg : staggered4G11 Real.pi * staggered4G21 Real.pi = -(((7 / 3 : ℝ) : ℂ) ^ 2) := by
    rw [staggered4G11_mul_staggered4G21, staggered4Amp_pi]
  rw [spectrum_faberAmplificationMatrix_symbol1D1SD 0 1 1 1 α hg,
    unitCircle_order_one_lt_bergamaschiVianello.1,
    unitCircle_order_one_lt_bergamaschiVianello.1, sub_eq_add_neg]

private theorem norm_one_add_I_mul_nyquist4 (α : ℝ) :
    ‖(1 : ℂ) + I * ↑(α * (7 / 3))‖ = Real.sqrt (1 + (49 / 9) * α ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hre : ((1 : ℂ) + I * ↑(α * (7 / 3))).re = 1 := by simp
  have him : ((1 : ℂ) + I * ↑(α * (7 / 3))).im = α * (7 / 3) := by simp
  rw [hre, him]; exact congrArg Real.sqrt (by ring)

/-- Strict zero-tolerance von Neumann instability ($\epsilon = 0$) of the degree-`1` unit-disk
Faber integrator on the fourth-order staggered Nyquist mode for `α > 0`. -/
theorem not_isVonNeumannStable_zero_degree_one_nyquist4 {α : ℝ} (hα : 0 < α) :
    ¬ IsVonNeumannStable 0 (faberAmplificationMatrix 0 1 1 1
      (symbol1D1SD α (staggered4G11 Real.pi) (staggered4G21 Real.pi))) := by
  have hg : staggered4G11 Real.pi * staggered4G21 Real.pi = -(((7 / 3 : ℝ) : ℂ) ^ 2) := by
    rw [staggered4G11_mul_staggered4G21, staggered4Amp_pi]
  rw [isVonNeumannStable_symbol1D1SD_iff (by norm_num) (by norm_num) 1 α hg,
    unitCircle_order_one_lt_bergamaschiVianello.1, norm_one_add_I_mul_nyquist4, add_zero,
    not_le, Real.lt_sqrt zero_le_one]
  nlinarith [sq_pos_of_pos hα]

/-- Sharp tolerance threshold $\epsilon \ge \sqrt{1 + (49/9)\alpha^2} - 1$ ensuring von Neumann
stability of the degree-`1` unit-disk Faber integrator at the Nyquist wavenumber `π`. -/
theorem isVonNeumannStable_degree_one_nyquist4_of_le (α : ℝ) {ε : ℝ}
    (hε : Real.sqrt (1 + (49 / 9) * α ^ 2) - 1 ≤ ε) :
    IsVonNeumannStable ε (faberAmplificationMatrix 0 1 1 1
      (symbol1D1SD α (staggered4G11 Real.pi) (staggered4G21 Real.pi))) := by
  have hg : staggered4G11 Real.pi * staggered4G21 Real.pi = -(((7 / 3 : ℝ) : ℂ) ^ 2) := by
    rw [staggered4G11_mul_staggered4G21, staggered4Amp_pi]
  have h1ε : 0 ≤ 1 + ε := by linarith [Real.sqrt_nonneg (1 + (49 / 9) * α ^ 2)]
  rw [isVonNeumannStable_symbol1D1SD_iff h1ε (by norm_num) 1 α hg,
    unitCircle_order_one_lt_bergamaschiVianello.1, norm_one_add_I_mul_nyquist4]
  linarith

end ConvergenceEfficiencyAndWitnesses
end Papers.arxiv_2211_00084

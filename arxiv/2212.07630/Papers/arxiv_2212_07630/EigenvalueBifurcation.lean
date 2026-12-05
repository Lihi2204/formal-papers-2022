module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud Soufbaf, Gholam Reza Rokni Lamouki,
   Khosro Tajbakhsh, "Dynamics of Performances in a Competitive Model", arXiv:2212.07630,
   https://arxiv.org/abs/2212.07630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2212_07630.Equilibria

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ClusterPt

/-!
# Eigenvalue Bifurcation Analysis (Hopf and Zero-Hopf Loci)

This module formalizes the characteristic polynomial expansion, Hopf locus $\Omega_0$, repaired
Hopf eigenvalue-splitting lemma (`lem1`) and theorem (`th1`), zero-Hopf locus $\Omega^0$,
zero-Hopf eigenvalue-splitting lemma (`lem2`), nonexistence of interior zero-Hopf equilibria for
positive parameters, and repaired zero-Hopf eigenvalue-splitting theorem (`th2`) from Section 2
of `RO_LV-RM.tex` (`arXiv:2212.07630`, L289–353 and L738–783) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_07630.charpolyCoeffA`, `Papers.arxiv_2212_07630.charpolyCoeffB`,
  `Papers.arxiv_2212_07630.charpolyCoeffC`: cubic characteristic polynomial coefficients
  $\mathrm{a}(\delta)$, $\mathrm{b}(\delta)$, $\mathrm{c}(\delta)$ of $J_1(\delta)$ (L303–304),
  linked to `-(jacobianMatrix δ).trace`, `(jacobianMatrix δ).principalMinorSum 2`, and
  `-(jacobianMatrix δ).det` via `charpoly_jacobianMatrix_eq`.
* `Papers.arxiv_2212_07630.shiftedNonlinearField`,
  `Papers.arxiv_2212_07630.shiftedPolyField_eq_linear_add_nonlinear`: nonlinear remainder
  $\hat{F}_\phi(\chi) = F_\phi(\chi) - J_1(\delta)\chi$ (L307–310).
* `Papers.arxiv_2212_07630.hopfLocus`, `Papers.arxiv_2212_07630.HasHopfSpectrum`,
  `Papers.arxiv_2212_07630.lem1_repaired`: Hopf parameter locus $\Omega_0$ and repaired Lemma
  `lem1` (L312–327), establishing $\lambda_3 = -\mathrm{a}(\delta)$ and $\omega_0 =
  \sqrt{\mathrm{b}(\delta)}$ with complex roots $\pm i \omega_0$ and $-\mathrm{a}(\delta)$.
* `Papers.arxiv_2212_07630.universal_cubic_hopf_splitting`,
  `Papers.arxiv_2212_07630.LinearizationEntries.ContinuousAt`,
  `Papers.arxiv_2212_07630.th1_repaired`: $C^\infty$ implicit-function cubic root splitting
  near $(\mathrm{a}_0, \mathrm{b}_0, \mathrm{a}_0 \mathrm{b}_0)$ for $\mathrm{b}_0 > 0$,
  yielding repaired Theorem `th1` (L332–347) including differentiability and the exact
  transversality condition $\mu'(0) \neq 0 \iff \mathrm{c}'(0) - \mathrm{a}_0 \mathrm{b}'(0) -
  \mathrm{b}_0 \mathrm{a}'(0) \neq 0$.
* `Papers.arxiv_2212_07630.IsIsolatedEquilibrium`,
  `Papers.arxiv_2212_07630.HasZeroHopfSpectrum`,
  `Papers.arxiv_2212_07630.IsZeroHopfEquilibrium`, `Papers.arxiv_2212_07630.zeroHopfLocus`,
  `Papers.arxiv_2212_07630.lem2`,
  `Papers.arxiv_2212_07630.not_mem_zeroHopfLocus_of_isStrictPositiveEquilibrium`,
  `Papers.arxiv_2212_07630.th2_repaired`: zero-Hopf equilibrium definition, parameter locus
  $\Omega^0$, Lemma `lem2` (L741–760), nonexistence of interior zero-Hopf equilibria for strictly
  positive parameters, and repaired Theorem `th2` (L765–780).

## Source correspondence

- `RO_LV-RM.tex` (`arXiv:2212.07630`, Section 2):
  - Eq. (L303–310): `charpolyCoeffA`, `charpolyCoeffB`, `charpolyCoeffC`,
    `charpoly_jacobianMatrix_eq`, `shiftedNonlinearField`,
    `shiftedPolyField_eq_linear_add_nonlinear`.
  - Lemma `lem1` & Eq. `(eq10)` (L312–327): `hopfLocus`, `HasHopfSpectrum`, `lem1_repaired`.
  - Theorem `th1` & Eq. `(eq10-2)` (L332–347): `universal_cubic_hopf_splitting`, `th1_repaired`.
  - Definition (L741–743): `IsIsolatedEquilibrium`, `HasZeroHopfSpectrum`,
    `IsZeroHopfEquilibrium`.
  - Lemma `lem2` & Eq. `(eq102)` (L745–760): `zeroHopfLocus`, `lem2`,
    `not_mem_zeroHopfLocus_of_isStrictPositiveEquilibrium`.
  - Theorem `th2` & Eq. `(eq102-2)` (L765–780): `th2_repaired`.

See `Papers/arxiv_2212_07630/README.md` (`## Formalization Notes`) for detailed notes on the
amended statements of `lem1`, `th1`, and `th2` and the boundary realization of `lem2`.
-/

noncomputable section

public section

namespace Papers.arxiv_2212_07630

open Filter Topology
open scoped ContDiff

/-! ### 1. Characteristic Polynomial Coefficients and Nonlinear Remainder (L303–310) -/

/-- Quadratic coefficient `a(δ) = -(b_1 + c_1 + d_1)` of the characteristic polynomial `P(λ)` of
`J_1(δ)` in L303–304. -/
@[expose] def charpolyCoeffA (δ : LinearizationEntries) : ℝ :=
  -(δ.b1 + δ.c1 + δ.d1)

/-- Definitional equality for `charpolyCoeffA`. -/
lemma charpolyCoeffA_def :
    charpolyCoeffA = fun δ ↦ -(δ.b1 + δ.c1 + δ.d1) :=
  rfl

/-- Evaluation lemma for `charpolyCoeffA`. -/
@[simp, grind =]
lemma charpolyCoeffA_apply (δ : LinearizationEntries) :
    charpolyCoeffA δ = -(δ.b1 + δ.c1 + δ.d1) :=
  rfl

/-- Linear coefficient `b(δ) = b_1 c_1 - b_5 c_2 + b_1 d_1 - b_6 d_2 + c_1 d_1 - c_{10} d_6` of the
characteristic polynomial `P(λ)` of `J_1(δ)` in L303–304. -/
@[expose] def charpolyCoeffB (δ : LinearizationEntries) : ℝ :=
  δ.b1 * δ.c1 - δ.b5 * δ.c2 + δ.b1 * δ.d1 - δ.b6 * δ.d2 + δ.c1 * δ.d1 - δ.c10 * δ.d6

/-- Definitional equality for `charpolyCoeffB`. -/
lemma charpolyCoeffB_def :
    charpolyCoeffB = fun δ ↦
      δ.b1 * δ.c1 - δ.b5 * δ.c2 + δ.b1 * δ.d1 - δ.b6 * δ.d2 + δ.c1 * δ.d1 - δ.c10 * δ.d6 :=
  rfl

/-- Evaluation lemma for `charpolyCoeffB`. -/
@[simp, grind =]
lemma charpolyCoeffB_apply (δ : LinearizationEntries) :
    charpolyCoeffB δ =
      δ.b1 * δ.c1 - δ.b5 * δ.c2 + δ.b1 * δ.d1 - δ.b6 * δ.d2 + δ.c1 * δ.d1 - δ.c10 * δ.d6 :=
  rfl

/-- Constant coefficient
`c(δ) = -(b_1 c_1 d_1 - b_5 c_2 d_1 - b_6 c_1 d_2 + b_5 c_{10} d_2 + b_6 c_2 d_6 - b_1 c_{10} d_6)`
of the characteristic polynomial `P(λ)` of `J_1(δ)` in L303–304. -/
@[expose] def charpolyCoeffC (δ : LinearizationEntries) : ℝ :=
  -(δ.b1 * δ.c1 * δ.d1 - δ.b5 * δ.c2 * δ.d1 - δ.b6 * δ.c1 * δ.d2 +
    δ.b5 * δ.c10 * δ.d2 + δ.b6 * δ.c2 * δ.d6 - δ.b1 * δ.c10 * δ.d6)

/-- Definitional equality for `charpolyCoeffC`. -/
lemma charpolyCoeffC_def :
    charpolyCoeffC = fun δ ↦
      -(δ.b1 * δ.c1 * δ.d1 - δ.b5 * δ.c2 * δ.d1 - δ.b6 * δ.c1 * δ.d2 +
        δ.b5 * δ.c10 * δ.d2 + δ.b6 * δ.c2 * δ.d6 - δ.b1 * δ.c10 * δ.d6) :=
  rfl

/-- Evaluation lemma for `charpolyCoeffC`. -/
@[simp, grind =]
lemma charpolyCoeffC_apply (δ : LinearizationEntries) :
    charpolyCoeffC δ =
      -(δ.b1 * δ.c1 * δ.d1 - δ.b5 * δ.c2 * δ.d1 - δ.b6 * δ.c1 * δ.d2 +
        δ.b5 * δ.c10 * δ.d2 + δ.b6 * δ.c2 * δ.d6 - δ.b1 * δ.c10 * δ.d6) :=
  rfl

/-- `charpolyCoeffA δ` equals `-(jacobianMatrix δ).trace`. -/
theorem charpolyCoeffA_eq_neg_trace (δ : LinearizationEntries) :
    charpolyCoeffA δ = -(jacobianMatrix δ).trace := by
  simp [Matrix.trace_fin_three, add_assoc]

/-- `charpolyCoeffB δ` equals `(jacobianMatrix δ).principalMinorSum 2`. -/
theorem charpolyCoeffB_eq_principalMinorSum (δ : LinearizationEntries) :
    charpolyCoeffB δ = (jacobianMatrix δ).principalMinorSum 2 := by
  rw [Matrix.principalMinorSum_two_fin_three]
  simp only [jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_02, jacobianMatrix_10,
    jacobianMatrix_11, jacobianMatrix_12, jacobianMatrix_20, jacobianMatrix_21, jacobianMatrix_22,
    charpolyCoeffB_apply]
  ring

/-- `charpolyCoeffC δ` equals `-(jacobianMatrix δ).det`. -/
theorem charpolyCoeffC_eq_neg_det (δ : LinearizationEntries) :
    charpolyCoeffC δ = -(jacobianMatrix δ).det := by
  rw [Matrix.det_fin_three]
  simp only [jacobianMatrix_00, jacobianMatrix_01, jacobianMatrix_02, jacobianMatrix_10,
    jacobianMatrix_11, jacobianMatrix_12, jacobianMatrix_20, jacobianMatrix_21, jacobianMatrix_22,
    charpolyCoeffC_apply]
  ring

/-- Expanded characteristic polynomial `P(λ) = λ^3 + a(δ) λ^2 + b(δ) λ + c(δ)` of `J_1(δ)`
matching L303–304. -/
theorem charpoly_jacobianMatrix_eq (δ : LinearizationEntries) :
    (jacobianMatrix δ).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (charpolyCoeffA δ) * Polynomial.X ^ 2 +
        Polynomial.C (charpolyCoeffB δ) * Polynomial.X + Polynomial.C (charpolyCoeffC δ) := by
  rw [charpoly_jacobianMatrix, charpolyCoeffA_apply, charpolyCoeffB_apply, charpolyCoeffC_apply]

/-- Evaluation of `(jacobianMatrix δ).charpoly` at `r : ℝ`. -/
theorem eval_charpoly_jacobianMatrix (δ : LinearizationEntries) (r : ℝ) :
    (jacobianMatrix δ).charpoly.eval r =
      r ^ 3 + charpolyCoeffA δ * r ^ 2 + charpolyCoeffB δ * r + charpolyCoeffC δ := by
  rw [charpoly_jacobianMatrix_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Algebra evaluation `Polynomial.aeval z (jacobianMatrix δ).charpoly` over `ℂ`. -/
theorem aeval_charpoly_jacobianMatrix (δ : LinearizationEntries) (z : ℂ) :
    Polynomial.aeval z (jacobianMatrix δ).charpoly =
      z ^ 3 + (charpolyCoeffA δ : ℂ) * z ^ 2 + (charpolyCoeffB δ : ℂ) * z +
        (charpolyCoeffC δ : ℂ) := by
  rw [charpoly_jacobianMatrix_eq]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- Nonlinear remainder `\hat{F}_φ(χ) = F_φ(χ) - J_1(P φ) χ` of the 4th-order shifted polynomial
vector field in L307–310. -/
@[expose] def shiftedNonlinearField (ψ : ShiftCoefficients) (xyz : Fin 3 → ℝ) : Fin 3 → ℝ :=
  shiftedPolyField ψ xyz - (jacobianMatrix (projLinearization ψ)).mulVec xyz

/-- Definitional equality for `shiftedNonlinearField`. -/
lemma shiftedNonlinearField_def (ψ : ShiftCoefficients) :
    shiftedNonlinearField ψ = fun xyz ↦
      shiftedPolyField ψ xyz - (jacobianMatrix (projLinearization ψ)).mulVec xyz :=
  rfl

/-- Evaluation lemma for `shiftedNonlinearField`. -/
@[simp, grind =]
lemma shiftedNonlinearField_apply (ψ : ShiftCoefficients) (xyz : Fin 3 → ℝ) :
    shiftedNonlinearField ψ xyz =
      shiftedPolyField ψ xyz - (jacobianMatrix (projLinearization ψ)).mulVec xyz :=
  rfl

/-- Decomposition `F_φ(χ) = J_1(P φ) χ + \hat{F}_φ(χ)` from L308–310. -/
theorem shiftedPolyField_eq_linear_add_nonlinear (ψ : ShiftCoefficients) (xyz : Fin 3 → ℝ) :
    shiftedPolyField ψ xyz =
      (jacobianMatrix (projLinearization ψ)).mulVec xyz + shiftedNonlinearField ψ xyz := by
  rw [shiftedNonlinearField_apply, add_sub_cancel]

/-! ### 2. Hopf Locus `Ω_0` and Repaired Lemma `lem1` (L312–327) -/

/-- Hopf bifurcation parameter locus
`Ω_0 = {δ | a(δ) ≠ 0 ∧ 0 < b(δ) ∧ c(δ) - a(δ) b(δ) = 0}` from `\eqref{eq10}` (L316). -/
@[expose] def hopfLocus : Set LinearizationEntries :=
  {δ | charpolyCoeffA δ ≠ 0 ∧ 0 < charpolyCoeffB δ ∧
    charpolyCoeffC δ - charpolyCoeffA δ * charpolyCoeffB δ = 0}

/-- Definitional equality for `hopfLocus`. -/
lemma hopfLocus_def :
    hopfLocus = {δ : LinearizationEntries | charpolyCoeffA δ ≠ 0 ∧ 0 < charpolyCoeffB δ ∧
      charpolyCoeffC δ - charpolyCoeffA δ * charpolyCoeffB δ = 0} :=
  rfl

/-- Membership characterization for `hopfLocus`. -/
@[simp, grind =]
lemma mem_hopfLocus_iff {δ : LinearizationEntries} :
    δ ∈ hopfLocus ↔ charpolyCoeffA δ ≠ 0 ∧ 0 < charpolyCoeffB δ ∧
      charpolyCoeffC δ - charpolyCoeffA δ * charpolyCoeffB δ = 0 :=
  Iff.rfl

/-- Spectral characterization of a `3 × 3` real matrix having a pair of nonzero purely imaginary
eigenvalues `± i ω_0` (`ω_0 > 0`) and one nonzero real eigenvalue `lam3 ≠ 0`. -/
@[expose] def HasHopfSpectrum (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (ω₀ lam3 : ℝ), 0 < ω₀ ∧ lam3 ≠ 0 ∧
    M.charpoly = (Polynomial.X - Polynomial.C lam3) * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2))

/-- Definitional equality for `HasHopfSpectrum`. -/
lemma hasHopfSpectrum_def :
    HasHopfSpectrum = fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
      ∃ (ω₀ lam3 : ℝ), 0 < ω₀ ∧ lam3 ≠ 0 ∧
        M.charpoly =
          (Polynomial.X - Polynomial.C lam3) * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) :=
  rfl

/-- Characterization of `HasHopfSpectrum`. -/
@[simp, grind =]
lemma hasHopfSpectrum_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    HasHopfSpectrum M ↔
      ∃ (ω₀ lam3 : ℝ), 0 < ω₀ ∧ lam3 ≠ 0 ∧
        M.charpoly =
          (Polynomial.X - Polynomial.C lam3) * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) :=
  Iff.rfl

private lemma poly_eq_mul_quad_coeffs {a b c ω₀ lam3 : ℝ}
    (h : Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C c =
      (Polynomial.X - Polynomial.C lam3) * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2))) :
    a = -lam3 ∧ b = ω₀ ^ 2 ∧ c = -lam3 * ω₀ ^ 2 := by
  have h' : Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c =
      Polynomial.X ^ 3 + Polynomial.C (-lam3) * Polynomial.X ^ 2 +
      Polynomial.C (ω₀ ^ 2) * Polynomial.X + Polynomial.C (-lam3 * ω₀ ^ 2) := by
    rw [h]
    simp only [map_neg, map_mul]
    ring
  have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h'
  have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h'
  have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h'
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Repaired Lemma `lem1` (`\label{lem1}`, L312–327)**:
`J_1(δ)` has a pair of nonzero purely imaginary eigenvalues `± i ω_0` (`ω_0 > 0`) and one nonzero
real eigenvalue `lam3` if and only if `δ ∈ hopfLocus` (`Ω_0`), in which case
`ω_0 = √(b(δ))` and `lam3 = -a(δ)` (correcting the sign `+a_0` written in L313/L326), with complex
eigenvalues `± I * ω_0` and `-a(δ)`. -/
theorem lem1_repaired (δ : LinearizationEntries) :
    HasHopfSpectrum (jacobianMatrix δ) ↔ δ ∈ hopfLocus := by
  constructor
  · rintro ⟨ω₀, lam3, hω₀, hlam3, hchar⟩
    rw [charpoly_jacobianMatrix_eq] at hchar
    obtain ⟨ha, hb, hc⟩ := poly_eq_mul_quad_coeffs hchar
    rw [mem_hopfLocus_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha]; exact neg_ne_zero.mpr hlam3
    · rw [hb]; exact sq_pos_of_pos hω₀
    · rw [ha, hb, hc]; ring
  · rintro ⟨ha, hb, hc⟩
    refine ⟨Real.sqrt (charpolyCoeffB δ), -charpolyCoeffA δ, Real.sqrt_pos.mpr hb,
      neg_ne_zero.mpr ha, ?_⟩
    rw [charpoly_jacobianMatrix_eq, Real.sq_sqrt hb.le]
    have hc' : charpolyCoeffC δ = charpolyCoeffA δ * charpolyCoeffB δ := sub_eq_zero.mp hc
    rw [hc']
    simp only [map_neg, map_mul]
    ring

/-- Explicit frequency `ω_0 = √(b(δ))`, real eigenvalue `lam3 = -a(δ)`, and complex roots
`± I * ω_0` and `-a(δ)` on `hopfLocus`. -/
theorem lem1_repaired_roots {δ : LinearizationEntries} (hδ : δ ∈ hopfLocus) :
    let ω₀ := Real.sqrt (charpolyCoeffB δ)
    0 < ω₀ ∧
      (jacobianMatrix δ).charpoly =
        (Polynomial.X - Polynomial.C (-charpolyCoeffA δ)) *
          (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) ∧
      Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (jacobianMatrix δ).charpoly = 0 ∧
      Polynomial.aeval (-Complex.I * (ω₀ : ℂ)) (jacobianMatrix δ).charpoly = 0 ∧
      Polynomial.aeval ((-charpolyCoeffA δ : ℝ) : ℂ) (jacobianMatrix δ).charpoly = 0 := by
  rcases hδ with ⟨_, hb, hc⟩
  dsimp only
  set ω₀ := Real.sqrt (charpolyCoeffB δ)
  have hω₀ : 0 < ω₀ := Real.sqrt_pos.mpr hb
  have hω₀_sq : ω₀ ^ 2 = charpolyCoeffB δ := Real.sq_sqrt hb.le
  have hc' : charpolyCoeffC δ = charpolyCoeffA δ * charpolyCoeffB δ := sub_eq_zero.mp hc
  have hfac : (jacobianMatrix δ).charpoly =
      (Polynomial.X - Polynomial.C (-charpolyCoeffA δ)) *
        (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) := by
    rw [charpoly_jacobianMatrix_eq, hω₀_sq, hc']
    simp only [map_neg, map_mul]
    ring
  refine ⟨hω₀, hfac, ?_, ?_, ?_⟩
  · rw [hfac]
    simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change (Complex.I * (ω₀ : ℂ) - ((-charpolyCoeffA δ : ℝ) : ℂ)) *
      ((Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2) = 0
    have hI2 : (Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 = 0 := by
      calc (Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2
          = Complex.I ^ 2 * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by ring
        _ = (-1 : ℂ) * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 0 := by ring
    rw [hI2, mul_zero]
  · rw [hfac]
    simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change (-Complex.I * (ω₀ : ℂ) - ((-charpolyCoeffA δ : ℝ) : ℂ)) *
      ((-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2) = 0
    have hI2 : (-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 = 0 := by
      calc (-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2
          = Complex.I ^ 2 * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by ring
        _ = (-1 : ℂ) * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 0 := by ring
    rw [hI2, mul_zero]
  · rw [hfac]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have h0 : ((-charpolyCoeffA δ : ℝ) : ℂ) - algebraMap ℝ ℂ (-charpolyCoeffA δ) = 0 := sub_self _
    rw [h0, zero_mul]

/-! ### 3. Universal Implicit-Function Cubic Root Splitting & Repaired Theorem `th1` (L332–347) -/

private def cubicFactorMap : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun u ↦
  (-2 * u.2.1 - u.2.2.2 - u.1.1,
    u.2.1 ^ 2 + u.2.2.1 ^ 2 + 2 * u.2.1 * u.2.2.2 - u.1.2.1,
    -u.2.2.2 * (u.2.1 ^ 2 + u.2.2.1 ^ 2) - u.1.2.2)

private def cubicDerivLeft (a₀ b₀ ω₀ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let pa : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pb : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let pc : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let dmu : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ((2 * (a₀ ^ 2 + b₀))⁻¹) • (pc - a₀ • pb - b₀ • pa)
  let dom : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ((2 * ω₀)⁻¹) • (pb + (2 * a₀) • dmu)
  let dlam : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    -pa - (2 : ℝ) • dmu
  dmu.prod (dom.prod dlam)

private def cubicDerivRight (a₀ b₀ ω₀ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let pmu : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pom : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let plam : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  ((-2 : ℝ) • pmu - plam).prod
    (((-2 * a₀) • pmu + (2 * ω₀) • pom).prod ((2 * a₀ * ω₀) • pom - b₀ • plam))

private lemma cubicDerivRight_isInvertible {a₀ b₀ ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0) (hab₀ : a₀ ^ 2 + b₀ ≠ 0) :
    (cubicDerivRight a₀ b₀ ω₀).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := cubicDerivLeft a₀ b₀ ω₀) ?_ ?_
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    ext <;> simp [cubicDerivRight, cubicDerivLeft] <;> field_simp [hω₀, hab₀] <;> ring
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    ext <;> simp [cubicDerivRight, cubicDerivLeft] <;> field_simp [hω₀, hab₀] <;> ring

private lemma contDiffAt_cubicFactorMap (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) cubicFactorMap u := by
  let E := ℝ × ℝ × ℝ
  let pa : (E × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.fst ℝ E E
  let pb : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.fst ℝ E E
  let pc : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.fst ℝ E E
  let pmu : (E × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ E E
  let pom : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.snd ℝ E E
  let plam : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.snd ℝ E E
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : E × E ↦ -2 * pmu x - plam x - pa x) :=
    ((contDiff_const.mul pmu.contDiff).sub plam.contDiff).sub pa.contDiff
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : E × E ↦ pmu x ^ 2 + pom x ^ 2 + 2 * pmu x * plam x - pb x) :=
    (((pmu.contDiff.pow 2).add (pom.contDiff.pow 2)).add
      ((contDiff_const.mul pmu.contDiff).mul plam.contDiff)).sub pb.contDiff
  have h3 : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : E × E ↦ -plam x * (pmu x ^ 2 + pom x ^ 2) - pc x) :=
    (plam.contDiff.neg.mul ((pmu.contDiff.pow 2).add (pom.contDiff.pow 2))).sub pc.contDiff
  exact (h1.prodMk (h2.prodMk h3)).contDiffAt

private lemma hasFDerivAt_cubicFactorMap {a₀ b₀ : ℝ} (hb₀ : 0 < b₀) :
    let ω₀ := Real.sqrt b₀
    let u₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((a₀, b₀, a₀ * b₀), (0, ω₀, -a₀))
    HasFDerivAt cubicFactorMap
      (-ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) +
        cubicDerivRight a₀ b₀ ω₀ ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) u₀ := by
  dsimp only
  set ω₀ := Real.sqrt b₀
  have hω₀_sq : ω₀ ^ 2 = b₀ := Real.sq_sqrt hb₀.le
  let E := ℝ × ℝ × ℝ
  let pa : (E × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.fst ℝ E E
  let pb : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.fst ℝ E E
  let pc : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.fst ℝ E E
  let pmu : (E × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) ∘L ContinuousLinearMap.snd ℝ E E
  let pom : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.snd ℝ E E
  let plam : (E × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) ∘L
      ContinuousLinearMap.snd ℝ E E
  let u₀ : E × E := ((a₀, b₀, a₀ * b₀), (0, ω₀, -a₀))
  have d1 : HasFDerivAt (fun x : E × E ↦ -2 * pmu x - plam x - pa x)
      ((-2 : ℝ) • pmu - plam - pa) u₀ :=
    ((pmu.hasFDerivAt.const_mul (-2 : ℝ)).sub plam.hasFDerivAt).sub pa.hasFDerivAt
  have hsq1 : HasFDerivAt (fun x : E × E ↦ pmu x ^ 2) (0 : (E × E) →L[ℝ] ℝ) u₀ := by
    convert pmu.hasFDerivAt.mul pmu.hasFDerivAt using 1
    · funext x; dsimp only [Pi.mul_apply]; ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [u₀, pmu]
  have hsq2 : HasFDerivAt (fun x : E × E ↦ pom x ^ 2) ((2 * ω₀) • pom) u₀ := by
    convert pom.hasFDerivAt.mul pom.hasFDerivAt using 1
    · funext x; dsimp only [Pi.mul_apply]; ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [u₀, pom, smul_eq_mul]; ring
  have d2 : HasFDerivAt (fun x : E × E ↦ pmu x ^ 2 + pom x ^ 2 + 2 * pmu x * plam x - pb x)
      ((-2 * a₀) • pmu + (2 * ω₀) • pom - pb) u₀ := by
    have hmul :=
      ((pmu.hasFDerivAt (x := u₀)).const_mul (2 : ℝ)).mul (plam.hasFDerivAt (x := u₀))
    convert ((hsq1.add hsq2).add hmul).sub pb.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [u₀, pmu, pom, plam, pb, smul_eq_mul]; ring
  have d3 : HasFDerivAt (fun x : E × E ↦ -plam x * (pmu x ^ 2 + pom x ^ 2) - pc x)
      ((2 * a₀ * ω₀) • pom - b₀ • plam - pc) u₀ := by
    have hmul := plam.hasFDerivAt.neg.mul (hsq1.add hsq2)
    convert hmul.sub pc.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sub_apply, smul_apply, smul_eq_mul, Pi.neg_apply, zero_add, neg_smul,
      Pi.add_apply, smul_neg, add_apply, neg_apply, sub_left_inj]
    dsimp only [u₀, pmu, pom, plam, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [hω₀_sq]; ring
  convert d1.prodMk (d2.prodMk d3) using 1
  · ext v <;> simp [cubicFactorMap, pa, pb, pc, pmu, pom, plam]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    ext <;> simp [cubicDerivRight, pa, pb, pc, pmu, pom, plam] <;> ring

private lemma cubic_factor_of_cubicFactorMap_eq_zero {p q : ℝ × ℝ × ℝ}
    (h : cubicFactorMap (p, q) = 0) :
    Polynomial.X ^ 3 + Polynomial.C p.1 * Polynomial.X ^ 2 + Polynomial.C p.2.1 * Polynomial.X +
        Polynomial.C p.2.2 =
      (Polynomial.X - Polynomial.C q.2.2) *
        ((Polynomial.X - Polynomial.C q.1) ^ 2 + Polynomial.C (q.2.1 ^ 2)) := by
  have h1 : p.1 = -2 * q.1 - q.2.2 := by
    have := congrArg Prod.fst h; simp only [cubicFactorMap, Prod.fst_zero] at this; linarith
  have h2 : p.2.1 = q.1 ^ 2 + q.2.1 ^ 2 + 2 * q.1 * q.2.2 := by
    have := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) h
    simp only [cubicFactorMap, Prod.snd_zero, Prod.fst_zero] at this; linarith
  have h3 : p.2.2 = -q.2.2 * (q.1 ^ 2 + q.2.1 ^ 2) := by
    have := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) h
    simp only [cubicFactorMap, Prod.snd_zero] at this; linarith
  rw [h1, h2, h3]
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat]
  ring

/-- **Universal Implicit-Function Cubic Root Splitting**:
For any `(a_0, b_0)` with `0 < b_0`, in a neighborhood of `(a_0, b_0, a_0 b_0)` there exist
`C^∞` functions `(μ_u, ω_u, lam3_u) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ` factoring
`X^3 + a X^2 + b X + c = (X - lam3)((X - μ)^2 + ω^2)` with base values
`μ_u(a_0, b_0, a_0 b_0) = 0`, `ω_u(a_0, b_0, a_0 b_0) = √b_0`, `lam3_u(a_0, b_0, a_0 b_0) = -a_0`,
and exact Fréchet derivative of `μ_u` at `(a_0, b_0, a_0 b_0)` given by
`(da, db, dc) ↦ (dc - a_0 db - b_0 da) / (2 (a_0^2 + b_0))`. -/
theorem universal_cubic_hopf_splitting {a₀ b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ (μ_u ω_u lam3_u : ℝ × ℝ × ℝ → ℝ),
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun p ↦ (μ_u p, ω_u p, lam3_u p)) (a₀, b₀, a₀ * b₀) ∧
      μ_u (a₀, b₀, a₀ * b₀) = 0 ∧
      ω_u (a₀, b₀, a₀ * b₀) = Real.sqrt b₀ ∧
      lam3_u (a₀, b₀, a₀ * b₀) = -a₀ ∧
      (∀ᶠ p in 𝓝 (a₀, b₀, a₀ * b₀),
        Polynomial.X ^ 3 + Polynomial.C p.1 * Polynomial.X ^ 2 +
          Polynomial.C p.2.1 * Polynomial.X + Polynomial.C p.2.2 =
          (Polynomial.X - Polynomial.C (lam3_u p)) *
            ((Polynomial.X - Polynomial.C (μ_u p)) ^ 2 + Polynomial.C (ω_u p ^ 2))) ∧
      HasFDerivAt μ_u
        (((2 * (a₀ ^ 2 + b₀))⁻¹) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            a₀ • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            b₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
        (a₀, b₀, a₀ * b₀) := by
  set ω₀ := Real.sqrt b₀
  have hω₀ : ω₀ ≠ 0 := (Real.sqrt_pos.mpr hb₀).ne'
  have hab₀ : a₀ ^ 2 + b₀ ≠ 0 := by positivity
  let p₀ : ℝ × ℝ × ℝ := (a₀, b₀, a₀ * b₀)
  let q₀ : ℝ × ℝ × ℝ := (0, ω₀, -a₀)
  let u₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := (p₀, q₀)
  have hu₀_val : cubicFactorMap u₀ = 0 := by
    have hω₀_sq : ω₀ ^ 2 = b₀ := Real.sq_sqrt hb₀.le
    ext <;> simp [cubicFactorMap, u₀, p₀, q₀, hω₀_sq]
  have cdf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) cubicFactorMap u₀ := contDiffAt_cubicFactorMap u₀
  have hdf := hasFDerivAt_cubicFactorMap (a₀ := a₀) hb₀
  have hfderiv_eq : fderiv ℝ cubicFactorMap u₀ =
      -ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) +
        cubicDerivRight a₀ b₀ ω₀ ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
    hdf.fderiv
  have h_inl : fderiv ℝ cubicFactorMap u₀ ∘L
      ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) =
      -ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    rw [hfderiv_eq]; ext <;> simp
  have h_inr : fderiv ℝ cubicFactorMap u₀ ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) =
      cubicDerivRight a₀ b₀ ω₀ := by
    rw [hfderiv_eq]; ext <;> simp
  have if₂ : (fderiv ℝ cubicFactorMap u₀ ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)).IsInvertible := by
    rw [h_inr]; exact cubicDerivRight_isInvertible hω₀ hab₀
  have hinv_eq : (fderiv ℝ cubicFactorMap u₀ ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)).inverse =
      cubicDerivLeft a₀ b₀ ω₀ := by
    rw [h_inr]
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      ext <;> simp [cubicDerivRight, cubicDerivLeft] <;> field_simp [hω₀, hab₀] <;> ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      ext <;> simp [cubicDerivRight, cubicDerivLeft] <;> field_simp [hω₀, hab₀] <;> ring
  have pn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := cdf.implicitFunction pn if₂
  refine ⟨fun p ↦ (ψ p).1, fun p ↦ (ψ p).2.1, fun p ↦ (ψ p).2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ψ, u₀] using cdf.contDiffAt_implicitFunction pn if₂
  · exact congrArg Prod.fst (cdf.implicitFunction_apply_self pn if₂)
  · exact congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (cdf.implicitFunction_apply_self pn if₂)
  · exact congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (cdf.implicitFunction_apply_self pn if₂)
  · filter_upwards [cdf.eventually_apply_implicitFunction pn if₂] with p hp
    rw [hu₀_val] at hp
    exact cubic_factor_of_cubicFactorMap_eq_zero hp
  · have hstrict := (cdf.hasStrictFDerivAt_implicitFunction pn if₂).hasFDerivAt
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp p₀ hstrict
    convert hcomp using 1
    · rfl
    · rw [hinv_eq, h_inl]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [cubicDerivLeft, smul_eq_mul]

/-- Componentwise continuity of a curve `δ : ℝ → LinearizationEntries` at `t₀ : ℝ`. -/
@[expose] def LinearizationEntries.ContinuousAt (δ : ℝ → LinearizationEntries) (t₀ : ℝ) : Prop :=
  _root_.ContinuousAt (fun t ↦ (δ t).b1) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).b5) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).b6) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).c1) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).c2) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).c10) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).d1) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).d2) t₀ ∧
  _root_.ContinuousAt (fun t ↦ (δ t).d6) t₀

/-- Definitional equality for `LinearizationEntries.ContinuousAt`. -/
lemma LinearizationEntries.continuousAt_def :
    LinearizationEntries.ContinuousAt = fun (δ : ℝ → LinearizationEntries) (t₀ : ℝ) ↦
      _root_.ContinuousAt (fun t ↦ (δ t).b1) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).b5) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).b6) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).c1) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).c2) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).c10) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).d1) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).d2) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).d6) t₀ :=
  rfl

/-- Characterization of `LinearizationEntries.ContinuousAt`. -/
@[simp, grind =]
lemma LinearizationEntries.continuousAt_iff (δ : ℝ → LinearizationEntries) (t₀ : ℝ) :
    LinearizationEntries.ContinuousAt δ t₀ ↔
      _root_.ContinuousAt (fun t ↦ (δ t).b1) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).b5) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).b6) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).c1) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).c2) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).c10) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).d1) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).d2) t₀ ∧
      _root_.ContinuousAt (fun t ↦ (δ t).d6) t₀ :=
  Iff.rfl

private lemma continuousAt_charpolyCoeffs {δ : ℝ → LinearizationEntries} {t₀ : ℝ}
    (hδ : LinearizationEntries.ContinuousAt δ t₀) :
    _root_.ContinuousAt
      (fun t ↦ (charpolyCoeffA (δ t), charpolyCoeffB (δ t), charpolyCoeffC (δ t))) t₀ := by
  rcases hδ with ⟨hb1, hb5, hb6, hc1, hc2, hc10, hd1, hd2, hd6⟩
  have ha : _root_.ContinuousAt (fun t ↦ charpolyCoeffA (δ t)) t₀ :=
    ((hb1.add hc1).add hd1).neg
  have hb : _root_.ContinuousAt (fun t ↦ charpolyCoeffB (δ t)) t₀ :=
    (((((hb1.mul hc1).sub (hb5.mul hc2)).add (hb1.mul hd1)).sub (hb6.mul hd2)).add
      (hc1.mul hd1)).sub (hc10.mul hd6)
  have hc : _root_.ContinuousAt (fun t ↦ charpolyCoeffC (δ t)) t₀ :=
    ((((((hb1.mul hc1).mul hd1).sub ((hb5.mul hc2).mul hd1)).sub ((hb6.mul hc1).mul hd2)).add
      ((hb5.mul hc10).mul hd2)).add ((hb6.mul hc2).mul hd6)).sub ((hb1.mul hc10).mul hd6) |>.neg
  exact ha.prodMk (hb.prodMk hc)

/-- **Repaired Theorem `th1` (`\label{th1}`, L332–347)**:
For any perturbation curve `δ : ℝ → LinearizationEntries` continuous at `0` with
`δ 0 ∈ hopfLocus`, there exist a neighborhood `U ∈ 𝓝 (0 : ℝ)` and functions `μ, ω, lam3 : ℝ → ℝ`
factoring `(jacobianMatrix (δ ε)).charpoly = (X - C (lam3 ε)) * ((X - C (μ ε))^2 + C (ω ε)^2)`
with `0 < ω ε` and `lam3 ε ≠ 0` for all `ε ∈ U`, `μ 0 = 0`, `ω 0 = √(b(δ 0)) > 0`, and
`lam3 0 = -a(δ 0) ≠ 0`. Moreover, when `(a(δ ε), b(δ ε), c(δ ε))` is differentiable at `0` with
derivatives `(a', b', c')`, `μ` is differentiable at `0` with
`2 (a(δ 0)^2 + b(δ 0)) μ'(0) = c' - a(δ 0) b' - b(δ 0) a'`, so
`μ'(0) ≠ 0 ↔ c' - a(δ 0) b' - b(δ 0) a' ≠ 0`. -/
theorem th1_repaired {δ : ℝ → LinearizationEntries}
    (hδ₀ : δ 0 ∈ hopfLocus) (hcont : LinearizationEntries.ContinuousAt δ 0) :
    ∃ (U : Set ℝ) (μ om lam3 : ℝ → ℝ),
      U ∈ 𝓝 (0 : ℝ) ∧
      (∀ ε ∈ U,
        (jacobianMatrix (δ ε)).charpoly =
          (Polynomial.X - Polynomial.C (lam3 ε)) *
            ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) ∧
        0 < om ε ∧ lam3 ε ≠ 0) ∧
      μ 0 = 0 ∧
      om 0 = Real.sqrt (charpolyCoeffB (δ 0)) ∧
      0 < om 0 ∧
      lam3 0 = -charpolyCoeffA (δ 0) ∧
      lam3 0 ≠ 0 ∧
      (∀ {a' b' c' : ℝ},
        HasDerivAt (fun ε ↦ charpolyCoeffA (δ ε)) a' 0 →
        HasDerivAt (fun ε ↦ charpolyCoeffB (δ ε)) b' 0 →
        HasDerivAt (fun ε ↦ charpolyCoeffC (δ ε)) c' 0 →
        ∃ μ' : ℝ, HasDerivAt μ μ' 0 ∧
          2 * (charpolyCoeffA (δ 0) ^ 2 + charpolyCoeffB (δ 0)) * μ' =
            c' - charpolyCoeffA (δ 0) * b' - charpolyCoeffB (δ 0) * a' ∧
          (μ' ≠ 0 ↔ c' - charpolyCoeffA (δ 0) * b' - charpolyCoeffB (δ 0) * a' ≠ 0)) := by
  rcases hδ₀ with ⟨ha₀, hb₀, hc₀⟩
  set a₀ := charpolyCoeffA (δ 0)
  set b₀ := charpolyCoeffB (δ 0)
  have hc₀_eq : charpolyCoeffC (δ 0) = a₀ * b₀ := sub_eq_zero.mp hc₀
  obtain ⟨μ_u, ω_u, lam3_u, hcd, hμ₀, hω₀, hlam₀, hev_fac, hμ_fderiv⟩ :=
    universal_cubic_hopf_splitting (a₀ := a₀) hb₀
  let p : ℝ → ℝ × ℝ × ℝ := fun ε ↦
    (charpolyCoeffA (δ ε), charpolyCoeffB (δ ε), charpolyCoeffC (δ ε))
  have hp₀ : p 0 = (a₀, b₀, a₀ * b₀) := Prod.ext rfl (Prod.ext rfl hc₀_eq)
  have hp_cont : _root_.ContinuousAt p 0 := continuousAt_charpolyCoeffs hcont
  let μ : ℝ → ℝ := μ_u ∘ p
  let om : ℝ → ℝ := ω_u ∘ p
  let lam3 : ℝ → ℝ := lam3_u ∘ p
  have hω_pos₀ : 0 < om 0 := by
    simp only [om, Function.comp_apply, hp₀, hω₀]; exact Real.sqrt_pos.mpr hb₀
  have hlam_ne₀ : lam3 0 ≠ 0 := by
    simp only [lam3, Function.comp_apply, hp₀, hlam₀]; exact neg_ne_zero.mpr ha₀
  have hcd₀ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q ↦ (μ_u q, ω_u q, lam3_u q)) (p 0) := by
    rwa [hp₀]
  have hω_cont : _root_.ContinuousAt om 0 :=
    ((continuousAt_fst.comp continuousAt_snd).comp hcd₀.continuousAt).comp hp_cont
  have hlam_cont : _root_.ContinuousAt lam3 0 :=
    ((continuousAt_snd.comp continuousAt_snd).comp hcd₀.continuousAt).comp hp_cont
  have hev_p : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (jacobianMatrix (δ ε)).charpoly =
        (Polynomial.X - Polynomial.C (lam3 ε)) *
          ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) := by
    have hp_tendsto : Tendsto p (𝓝 (0 : ℝ)) (𝓝 (a₀, b₀, a₀ * b₀)) := hp₀ ▸ hp_cont.tendsto
    filter_upwards [hp_tendsto hev_fac] with ε hε
    rw [charpoly_jacobianMatrix_eq]
    exact hε
  have hev_ω : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < om ε := continuousAt_const.eventually_lt hω_cont hω_pos₀
  have hev_lam : ∀ᶠ ε in 𝓝 (0 : ℝ), lam3 ε ≠ 0 := hlam_cont.eventually_ne hlam_ne₀
  refine ⟨{ε | (jacobianMatrix (δ ε)).charpoly =
      (Polynomial.X - Polynomial.C (lam3 ε)) *
        ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) ∧
      0 < om ε ∧ lam3 ε ≠ 0}, μ, om, lam3,
    hev_p.and (hev_ω.and hev_lam), fun _ hε ↦ hε,
    by simp [μ, hp₀, hμ₀], by simp [om, hp₀, hω₀], hω_pos₀,
    by simp [lam3, hp₀, hlam₀], hlam_ne₀, ?_⟩
  intro a' b' c' ha' hb' hc'
  have hp_deriv : HasDerivAt p (a', b', c') 0 := ha'.prodMk (hb'.prodMk hc')
  have hμ_fderiv₀ : HasFDerivAt μ_u
      (((2 * (a₀ ^ 2 + b₀))⁻¹) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          a₀ • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          b₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (p 0) := hp₀ ▸ hμ_fderiv
  have hμ_deriv := hμ_fderiv₀.comp_hasDerivAt 0 hp_deriv
  set μ' := (((2 * (a₀ ^ 2 + b₀))⁻¹) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        a₀ • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        b₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (a', b', c')
  have hab_pos : 0 < a₀ ^ 2 + b₀ := by positivity
  have hrel : 2 * (a₀ ^ 2 + b₀) * μ' = c' - a₀ * b' - b₀ * a' := by
    simp [μ']
    field_simp [hab_pos.ne']
  refine ⟨μ', hμ_deriv, hrel, ?_⟩
  constructor
  · intro hμ' hrhs
    apply hμ'
    have hmul0 : 2 * (a₀ ^ 2 + b₀) * μ' = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  · intro hrhs hμ'
    apply hrhs
    rw [← hrel, hμ', mul_zero]

/-! ### 4. Zero-Hopf Locus `Ω^0`, Lemma `lem2`, No-Interior-Zero-Hopf, and Theorem `th2` -/

/-- Isolated equilibrium predicate: `E` is an equilibrium of `lvrmField φ` that is not an
accumulation point of `{x | IsEquilibrium φ x}` (equivalently, `E` is the unique equilibrium in
some neighborhood of `E`). -/
@[expose] def IsIsolatedEquilibrium (φ : LVRMCoefficients) (E : Fin 3 → ℝ) : Prop :=
  IsEquilibrium φ E ∧ ¬AccPt E (𝓟 {x | IsEquilibrium φ x})

/-- Definitional equality for `IsIsolatedEquilibrium`. -/
lemma isIsolatedEquilibrium_def (φ : LVRMCoefficients) :
    IsIsolatedEquilibrium φ =
      fun E ↦ IsEquilibrium φ E ∧ ¬AccPt E (𝓟 {x | IsEquilibrium φ x}) :=
  rfl

/-- Characterization of `IsIsolatedEquilibrium`. -/
@[simp, grind =]
lemma isIsolatedEquilibrium_iff (φ : LVRMCoefficients) (E : Fin 3 → ℝ) :
    IsIsolatedEquilibrium φ E ↔ IsEquilibrium φ E ∧ ¬AccPt E (𝓟 {x | IsEquilibrium φ x}) :=
  Iff.rfl

/-- Neighborhood isolation characterization of `IsIsolatedEquilibrium`. -/
theorem isIsolatedEquilibrium_iff_exists_nhds (φ : LVRMCoefficients) (E : Fin 3 → ℝ) :
    IsIsolatedEquilibrium φ E ↔
      IsEquilibrium φ E ∧ ∃ U ∈ 𝓝 E, U ∩ {x | IsEquilibrium φ x} = {E} := by
  rw [isIsolatedEquilibrium_iff, accPt_iff_nhds]
  push Not
  refine and_congr_right fun hE ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, huniq⟩
    exact ⟨U, hU, Set.Subset.antisymm (fun x hx ↦ huniq x hx)
      (Set.singleton_subset_iff.mpr ⟨mem_of_mem_nhds hU, hE⟩)⟩
  · rintro ⟨U, hU, hset⟩
    refine ⟨U, hU, fun x hx ↦ ?_⟩
    have hx' : x ∈ ({E} : Set (Fin 3 → ℝ)) := hset ▸ hx
    exact hx'

/-- Spectral characterization of a `3 × 3` real matrix having one zero eigenvalue and a pair of
nonzero purely imaginary eigenvalues `± i ω_0` (`ω_0 > 0`). -/
@[expose] def HasZeroHopfSpectrum (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ ω₀ : ℝ, 0 < ω₀ ∧
    M.charpoly = Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2))

/-- Definitional equality for `HasZeroHopfSpectrum`. -/
lemma hasZeroHopfSpectrum_def :
    HasZeroHopfSpectrum = fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
      ∃ ω₀ : ℝ, 0 < ω₀ ∧
        M.charpoly = Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) :=
  rfl

/-- Characterization of `HasZeroHopfSpectrum`. -/
@[simp, grind =]
lemma hasZeroHopfSpectrum_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    HasZeroHopfSpectrum M ↔
      ∃ ω₀ : ℝ, 0 < ω₀ ∧
        M.charpoly = Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) :=
  Iff.rfl

/-- Zero-Hopf equilibrium definition (L741–743): an isolated equilibrium `E` whose linearization
`J_1(lvrmLinearizationAt φ E)` has one zero and two purely imaginary eigenvalues. -/
@[expose] def IsZeroHopfEquilibrium (φ : LVRMCoefficients) (E : Fin 3 → ℝ) : Prop :=
  IsIsolatedEquilibrium φ E ∧ HasZeroHopfSpectrum (jacobianMatrix (lvrmLinearizationAt φ E))

/-- Definitional equality for `IsZeroHopfEquilibrium`. -/
lemma isZeroHopfEquilibrium_def (φ : LVRMCoefficients) :
    IsZeroHopfEquilibrium φ = fun E ↦
      IsIsolatedEquilibrium φ E ∧ HasZeroHopfSpectrum (jacobianMatrix (lvrmLinearizationAt φ E)) :=
  rfl

/-- Characterization of `IsZeroHopfEquilibrium`. -/
@[simp, grind =]
lemma isZeroHopfEquilibrium_iff (φ : LVRMCoefficients) (E : Fin 3 → ℝ) :
    IsZeroHopfEquilibrium φ E ↔
      IsIsolatedEquilibrium φ E ∧ HasZeroHopfSpectrum (jacobianMatrix (lvrmLinearizationAt φ E)) :=
  Iff.rfl

/-- Zero-Hopf parameter locus
`Ω^0 = {δ | a(δ) = 0 ∧ 0 < b(δ) ∧ c(δ) = 0}` from `\eqref{eq102}` (L749). -/
@[expose] def zeroHopfLocus : Set LinearizationEntries :=
  {δ | charpolyCoeffA δ = 0 ∧ 0 < charpolyCoeffB δ ∧ charpolyCoeffC δ = 0}

/-- Definitional equality for `zeroHopfLocus`. -/
lemma zeroHopfLocus_def :
    zeroHopfLocus = {δ : LinearizationEntries |
      charpolyCoeffA δ = 0 ∧ 0 < charpolyCoeffB δ ∧ charpolyCoeffC δ = 0} :=
  rfl

/-- Membership characterization for `zeroHopfLocus`. -/
@[simp, grind =]
lemma mem_zeroHopfLocus_iff {δ : LinearizationEntries} :
    δ ∈ zeroHopfLocus ↔ charpolyCoeffA δ = 0 ∧ 0 < charpolyCoeffB δ ∧ charpolyCoeffC δ = 0 :=
  Iff.rfl

/-- **Lemma `lem2` (`\label{lem2}`, L745–760)**:
`J_1(δ)` has a pair of nonzero purely imaginary eigenvalues `± i ω_0` (`ω_0 > 0`) and a zero
eigenvalue `0` if and only if `δ ∈ zeroHopfLocus` (`Ω^0`), in which case `ω_0 = √(b(δ))`. -/
theorem lem2 (δ : LinearizationEntries) :
    HasZeroHopfSpectrum (jacobianMatrix δ) ↔ δ ∈ zeroHopfLocus := by
  constructor
  · rintro ⟨ω₀, hω₀, hchar⟩
    rw [charpoly_jacobianMatrix_eq] at hchar
    have hchar' : Polynomial.X ^ 3 + Polynomial.C (charpolyCoeffA δ) * Polynomial.X ^ 2 +
        Polynomial.C (charpolyCoeffB δ) * Polynomial.X + Polynomial.C (charpolyCoeffC δ) =
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) := by
      simpa using hchar
    obtain ⟨ha, hb, hc⟩ := poly_eq_mul_quad_coeffs hchar'
    rw [mem_zeroHopfLocus_iff]
    exact ⟨by linarith, by rw [hb]; exact sq_pos_of_pos hω₀, by linarith⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨Real.sqrt (charpolyCoeffB δ), Real.sqrt_pos.mpr hb, ?_⟩
    rw [charpoly_jacobianMatrix_eq, ha, hc, Real.sq_sqrt hb.le]
    simp only [map_zero, zero_mul, add_zero]
    ring

/-- Explicit frequency `ω_0 = √(b(δ))` and complex roots `0` and `± I * ω_0` on `zeroHopfLocus`. -/
theorem lem2_roots {δ : LinearizationEntries} (hδ : δ ∈ zeroHopfLocus) :
    let ω₀ := Real.sqrt (charpolyCoeffB δ)
    0 < ω₀ ∧
      (jacobianMatrix δ).charpoly =
        Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) ∧
      Polynomial.aeval (Complex.I * (ω₀ : ℂ)) (jacobianMatrix δ).charpoly = 0 ∧
      Polynomial.aeval (-Complex.I * (ω₀ : ℂ)) (jacobianMatrix δ).charpoly = 0 ∧
      Polynomial.aeval (0 : ℂ) (jacobianMatrix δ).charpoly = 0 := by
  rcases hδ with ⟨ha, hb, hc⟩
  dsimp only
  set ω₀ := Real.sqrt (charpolyCoeffB δ)
  have hω₀ : 0 < ω₀ := Real.sqrt_pos.mpr hb
  have hω₀_sq : ω₀ ^ 2 = charpolyCoeffB δ := Real.sq_sqrt hb.le
  have hfac : (jacobianMatrix δ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (ω₀ ^ 2)) := by
    rw [charpoly_jacobianMatrix_eq, ha, hc, hω₀_sq]
    simp only [map_zero, zero_mul, add_zero]
    ring
  refine ⟨hω₀, hfac, ?_, ?_, ?_⟩
  · rw [hfac]
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change Complex.I * (ω₀ : ℂ) * ((Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2) = 0
    have hI2 : (Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 = 0 := by
      calc (Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2
          = Complex.I ^ 2 * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by ring
        _ = (-1 : ℂ) * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 0 := by ring
    rw [hI2, mul_zero]
  · rw [hfac]
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change -Complex.I * (ω₀ : ℂ) * ((-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2) = 0
    have hI2 : (-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2 = 0 := by
      calc (-Complex.I * (ω₀ : ℂ)) ^ 2 + (ω₀ : ℂ) ^ 2
          = Complex.I ^ 2 * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by ring
        _ = (-1 : ℂ) * (ω₀ : ℂ) ^ 2 + (ω₀ : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 0 := by ring
    rw [hI2, mul_zero]
  · rw [hfac]
    simp only [map_mul, Polynomial.aeval_X, zero_mul]

/-- **Nonexistence of strictly positive interior zero-Hopf equilibria**:
For strictly positive parameters `φ.IsPositive` (`a, b, c, d, μ, ν, α, β > 0`), no strictly
positive equilibrium `E` has `lvrmLinearizationAt φ E ∈ zeroHopfLocus` (and consequently no
strictly positive equilibrium is a zero-Hopf equilibrium). Indeed, `c_1 = d_1 = 0` at `E`, so
`a(δ) = 0` forces `b_1 = 0`, which gives `c(δ) = -(b_5 c_{10} d_2 + b_6 c_2 d_6) < 0`. -/
theorem not_mem_zeroHopfLocus_of_isStrictPositiveEquilibrium {φ : LVRMCoefficients}
    {E : Fin 3 → ℝ} (hφ : φ.IsPositive) (hE : IsStrictPositiveEquilibrium φ E) :
    lvrmLinearizationAt φ E ∉ zeroHopfLocus := by
  rcases hφ with ⟨ha_pos, hb_pos, hc_pos, hd_pos, _, _, hα_pos, hβ_pos⟩
  rcases hE with ⟨⟨hden, hfield⟩, hpos⟩
  have hE0 : 0 < E 0 := hpos 0
  have hE1 : 0 < E 1 := hpos 1
  have hE2 : 0 < E 2 := hpos 2
  have hc1 : (lvrmLinearizationAt φ E).c1 = 0 :=
    lvrmLinearizationAt_c1_eq_zero hfield hE1.ne'
  have hd1 : (lvrmLinearizationAt φ E).d1 = 0 :=
    lvrmLinearizationAt_d1_eq_zero hfield hE2.ne'
  rintro ⟨ha0, _, hc0⟩
  have hb1 : (lvrmLinearizationAt φ E).b1 = 0 := by
    rw [charpolyCoeffA_apply, hc1, hd1] at ha0
    linarith
  have hA_pos : 0 < 1 + φ.a * E 0 := by positivity
  have hB_pos : 0 < 1 + φ.b * E 0 := by positivity
  have hterm1 : 0 < (lvrmLinearizationAt φ E).b5 * (lvrmLinearizationAt φ E).c10 *
      (lvrmLinearizationAt φ E).d2 := by
    rw [lvrmLinearizationAt_b5, lvrmLinearizationAt_c10, lvrmLinearizationAt_d2]
    have hpos1 : 0 < (E 0 / (1 + φ.a * E 0)) * (φ.alpha * E 1) *
        (φ.d * E 2 / (1 + φ.b * E 0) ^ 2) := by positivity
    linarith [show (-E 0 / (1 + φ.a * E 0)) * (-φ.alpha * E 1) *
        (φ.d * E 2 / (1 + φ.b * E 0) ^ 2) =
      (E 0 / (1 + φ.a * E 0)) * (φ.alpha * E 1) *
        (φ.d * E 2 / (1 + φ.b * E 0) ^ 2) by ring]
  have hterm2 : 0 < (lvrmLinearizationAt φ E).b6 * (lvrmLinearizationAt φ E).c2 *
      (lvrmLinearizationAt φ E).d6 := by
    rw [lvrmLinearizationAt_b6, lvrmLinearizationAt_c2, lvrmLinearizationAt_d6]
    have hpos2 : 0 < (E 0 / (1 + φ.b * E 0)) * (φ.c * E 1 / (1 + φ.a * E 0) ^ 2) *
        (φ.beta * E 2) := by positivity
    linarith [show (-E 0 / (1 + φ.b * E 0)) * (φ.c * E 1 / (1 + φ.a * E 0) ^ 2) *
        (-φ.beta * E 2) =
      (E 0 / (1 + φ.b * E 0)) * (φ.c * E 1 / (1 + φ.a * E 0) ^ 2) *
        (φ.beta * E 2) by ring]
  rw [charpolyCoeffC_apply, hb1, hc1, hd1] at hc0
  linarith

/-- Corollary: no strictly positive equilibrium of `lvrmField φ` is a zero-Hopf equilibrium when
`φ.IsPositive`. -/
theorem not_isZeroHopfEquilibrium_of_isStrictPositiveEquilibrium {φ : LVRMCoefficients}
    {E : Fin 3 → ℝ} (hφ : φ.IsPositive) (hE : IsStrictPositiveEquilibrium φ E) :
    ¬IsZeroHopfEquilibrium φ E := fun hZH ↦
  not_mem_zeroHopfLocus_of_isStrictPositiveEquilibrium hφ hE ((lem2 _).mp hZH.2)

/-- **Repaired Theorem `th2` (`\label{th2}`, L765–780)**:
For any perturbation curve `δ : ℝ → LinearizationEntries` continuous at `0` with
`δ 0 ∈ zeroHopfLocus`, there exist a neighborhood `U ∈ 𝓝 (0 : ℝ)` and functions `μ, ω, lam3 : ℝ → ℝ`
factoring
`(jacobianMatrix (δ ε)).charpoly = (X - C (lam3 ε)) * ((X - C (μ ε))^2 + C (ω ε)^2)`
(note `lam3 ε = -(a(δ ε) + 2 μ ε)`, correcting the factor `λ + 2μ` in L773 when `a(δ ε) ≠ 0`)
with `0 < ω ε` for all `ε ∈ U`, `μ 0 = 0`, `ω 0 = √(b(δ 0)) > 0`, and `lam3 0 = 0`. Moreover, when
`(a(δ ε), b(δ ε), c(δ ε))` is differentiable at `0` with derivatives `(a', b', c')`, `μ` is
differentiable at `0` with `2 b(δ 0) μ'(0) = c' - b(δ 0) a'`, so
`μ'(0) ≠ 0 ↔ c' - b(δ 0) a' ≠ 0`. -/
theorem th2_repaired {δ : ℝ → LinearizationEntries}
    (hδ₀ : δ 0 ∈ zeroHopfLocus) (hcont : LinearizationEntries.ContinuousAt δ 0) :
    ∃ (U : Set ℝ) (μ om lam3 : ℝ → ℝ),
      U ∈ 𝓝 (0 : ℝ) ∧
      (∀ ε ∈ U,
        (jacobianMatrix (δ ε)).charpoly =
          (Polynomial.X - Polynomial.C (lam3 ε)) *
            ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) ∧
        0 < om ε ∧
        lam3 ε = -(charpolyCoeffA (δ ε) + 2 * μ ε)) ∧
      μ 0 = 0 ∧
      om 0 = Real.sqrt (charpolyCoeffB (δ 0)) ∧
      0 < om 0 ∧
      lam3 0 = 0 ∧
      (∀ {a' b' c' : ℝ},
        HasDerivAt (fun ε ↦ charpolyCoeffA (δ ε)) a' 0 →
        HasDerivAt (fun ε ↦ charpolyCoeffB (δ ε)) b' 0 →
        HasDerivAt (fun ε ↦ charpolyCoeffC (δ ε)) c' 0 →
        ∃ μ' : ℝ, HasDerivAt μ μ' 0 ∧
          2 * charpolyCoeffB (δ 0) * μ' = c' - charpolyCoeffB (δ 0) * a' ∧
          (μ' ≠ 0 ↔ c' - charpolyCoeffB (δ 0) * a' ≠ 0)) := by
  rcases hδ₀ with ⟨ha₀, hb₀, hc₀⟩
  set b₀ := charpolyCoeffB (δ 0)
  obtain ⟨μ_u, ω_u, lam3_u, hcd, hμ₀, hω₀, hlam₀, hev_fac, hμ_fderiv⟩ :=
    universal_cubic_hopf_splitting (a₀ := 0) hb₀
  let p : ℝ → ℝ × ℝ × ℝ := fun ε ↦
    (charpolyCoeffA (δ ε), charpolyCoeffB (δ ε), charpolyCoeffC (δ ε))
  have hp₀ : p 0 = (0, b₀, 0 * b₀) :=
    Prod.ext ha₀ (Prod.ext rfl (by change charpolyCoeffC (δ 0) = 0 * b₀; rw [hc₀, zero_mul]))
  have hp_cont : _root_.ContinuousAt p 0 := continuousAt_charpolyCoeffs hcont
  let μ : ℝ → ℝ := μ_u ∘ p
  let om : ℝ → ℝ := ω_u ∘ p
  let lam3 : ℝ → ℝ := lam3_u ∘ p
  have hω_pos₀ : 0 < om 0 := by
    simp only [om, Function.comp_apply, hp₀, hω₀]; exact Real.sqrt_pos.mpr hb₀
  have hcd₀ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q ↦ (μ_u q, ω_u q, lam3_u q)) (p 0) := by
    rwa [hp₀]
  have hω_cont : _root_.ContinuousAt om 0 :=
    ((continuousAt_fst.comp continuousAt_snd).comp hcd₀.continuousAt).comp hp_cont
  have hev_p : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (jacobianMatrix (δ ε)).charpoly =
        (Polynomial.X - Polynomial.C (lam3 ε)) *
          ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) := by
    have hp_tendsto : Tendsto p (𝓝 (0 : ℝ)) (𝓝 (0, b₀, 0 * b₀)) := hp₀ ▸ hp_cont.tendsto
    filter_upwards [hp_tendsto hev_fac] with ε hε
    rw [charpoly_jacobianMatrix_eq]
    exact hε
  have hev_ω : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < om ε := continuousAt_const.eventually_lt hω_cont hω_pos₀
  refine ⟨{ε | (jacobianMatrix (δ ε)).charpoly =
      (Polynomial.X - Polynomial.C (lam3 ε)) *
        ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) ∧
      0 < om ε}, μ, om, lam3,
    hev_p.and hev_ω, ?_,
    by simpa [μ, hp₀] using hμ₀, by simpa [om, hp₀] using hω₀, hω_pos₀,
    by simpa [lam3, hp₀] using hlam₀, ?_⟩
  · rintro ε ⟨hfac, hωε⟩
    refine ⟨hfac, hωε, ?_⟩
    rw [charpoly_jacobianMatrix_eq] at hfac
    have hfac' : Polynomial.X ^ 3 + Polynomial.C (charpolyCoeffA (δ ε)) * Polynomial.X ^ 2 +
        Polynomial.C (charpolyCoeffB (δ ε)) * Polynomial.X +
        Polynomial.C (charpolyCoeffC (δ ε)) =
        Polynomial.X ^ 3 + Polynomial.C (-2 * μ ε - lam3 ε) * Polynomial.X ^ 2 +
        Polynomial.C (μ ε ^ 2 + om ε ^ 2 + 2 * μ ε * lam3 ε) * Polynomial.X +
        Polynomial.C (-lam3 ε * (μ ε ^ 2 + om ε ^ 2)) := by
      rw [hfac]
      simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat]
      ring
    have hc2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hfac'
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc2
    norm_num at hc2
    rw [charpolyCoeffA_apply]
    linarith
  · intro a' b' c' ha' hb' hc'
    have hp_deriv : HasDerivAt p (a', b', c') 0 := ha'.prodMk (hb'.prodMk hc')
    have hμ_fderiv₀ : HasFDerivAt μ_u
        (((2 * ((0 : ℝ) ^ 2 + b₀))⁻¹) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            (0 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            b₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (p 0) := hp₀ ▸ hμ_fderiv
    have hμ_deriv := hμ_fderiv₀.comp_hasDerivAt 0 hp_deriv
    set μ' := (((2 * ((0 : ℝ) ^ 2 + b₀))⁻¹) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          (0 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          b₀ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (a', b', c')
    have hrel : 2 * b₀ * μ' = c' - b₀ * a' := by
      simp [μ']
      field_simp [hb₀.ne']
    refine ⟨μ', hμ_deriv, hrel, ?_⟩
    constructor
    · intro hμ' hrhs
      apply hμ'
      have hmul0 : 2 * b₀ * μ' = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
    · intro hrhs hμ'
      apply hrhs
      rw [← hrel, hμ', mul_zero]

end Papers.arxiv_2212_07630

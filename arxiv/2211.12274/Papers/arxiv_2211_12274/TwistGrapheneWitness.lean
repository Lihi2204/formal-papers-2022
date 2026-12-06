module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v1), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.TwistEstimate
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Twisted Bilayer Graphene Witness, Negative-Sine Counterexample, and Numerical Discretization

This module formalizes:
1. The twisted graphene moiré superlattice constant $a_M = a_0 / (2\sin(\theta/2))$
   (`twistedGrapheneMoireMatrix_col_norm_sq`, `twistedGrapheneMoireMatrix_col_norm`) and a
   concrete twisted bilayer graphene witness (`grapheneTwistedBilayer_witness`) for Section 4.1
   (`Revision.tex`, $\theta = \pi / 180$, $\lambda = 37950$, $\mu = 47352$), establishing joint
   non-vacuity of all hypotheses of Theorem `\ref{thm:est}` and strict non-trivial relaxation
   $\mathbf{u}^* \neq \mathbf{0}$.
2. The negative-sine counterexample (`twistedBilayer_unabs_bound_counterexample`) showing that at
   $\theta = -\pi / 180$ ($\theta \notin \pi\mathbb{Z}$ with $\sin(\theta/2) < 0$), the literal
   un-absoluted right-hand side of `Revision.tex:546` is strictly negative, whereas the bound
   with $2|\sin(\theta/2)|$ holds (`exists_twistedBilayerMinimizer_and_norm_le_of_not_int_mul_pi`).
3. Section 5.1 (`Revision.tex:757--830`) numerical graphene basis `grapheneNumericalBasis`,
   3-harmonic GSFE kernel `grapheneGSFEKernel`, interlayer symmetry
   `grapheneLayerGSFE_disregistry_symm`, exact 2D DFT nodal interpolation
   `fourierInterp2D_gridNode` with Bravais periodicity `isLatticePeriodic_fourierInterp2D`,
   the printed uniform $N \times N$ misfit quadrature `discreteMisfitQuadrature`, the
   sign-repaired cell-averaged quadrature `discreteMisfitQuadratureRepaired` with its exact
   continuum-at-grid-nodes identity `discreteMisfitQuadratureRepaired_eq_sum_layerGSFE` and
   moiré cell-area relation `abs_det_moireMatrix_mul_discreteMisfitQuadratureRepaired`, and the
   explicit twisted bilayer graphene counterexample
   `discreteMisfitQuadrature_printed_sign_counterexample` to the printed sign convention, all
   proved under standard Lean axioms.

## Main declarations

* `twistedGrapheneMoireMatrix_col_norm_sq`, `twistedGrapheneMoireMatrix_col_norm`,
  `grapheneTestPotential`, `grapheneTwistedBilayer_witness`,
  `exists_twistedBilayerMinimizer_and_norm_le_of_not_int_mul_pi`,
  `twistedBilayer_unabs_bound_counterexample`: moiré lattice constant $a_M = a_0/(2\sin(\theta/2))$,
  nontrivial twisted graphene witness at $\theta = \pi / 180$, general $\theta \notin \pi\mathbb{Z}$
  corollary, and negative-sine counterexample at $\theta = -\pi / 180$.
* `grapheneNumericalBasis`, `det_grapheneNumericalBasis`, `inv_grapheneNumericalBasis`,
  `grapheneGSFEKernel`, `grapheneGSFEKernel_periodic`, `contDiff_grapheneGSFEKernel`,
  `grapheneGSFEKernel_neg`, `grapheneGSFEKernel_swap`, `grapheneLayerGSFE`,
  `isLatticePeriodic_grapheneLayerGSFE`, `grapheneLayerGSFE_disregistry_symm`: Section 5.1
  numerical graphene basis, 3-harmonic GSFE kernel symmetries, and interlayer disregistry symmetry.
* `gridNode`, `dftCoeff2D`, `fourierInterp2D`, `fourierInterp2D_gridNode`,
  `isLatticePeriodic_fourierInterp2D`, `discreteMisfitQuadrature`,
  `discreteMisfitQuadrature_zero`, `grapheneLayerGSFE_moireGridNode_add_eq`,
  `discreteMisfitQuadrature_neg_eq_sum_layerGSFE`, `discreteMisfitQuadratureRepaired`,
  `discreteMisfitQuadratureRepaired_zero`, `discreteMisfitQuadratureRepaired_eq_sum_layerGSFE`,
  `abs_det_moireMatrix_mul_discreteMisfitQuadratureRepaired`,
  `discreteMisfitQuadrature_printed_sign_counterexample`: exact 2D DFT nodal interpolation on
  uniform $N \times N$ moiré grids, Bravais lattice periodicity, printed vs. sign-repaired
  uniform misfit quadrature, cell-area scaling, and printed-sign counterexample.

## Source correspondence

* `Revision.tex`, Section 1 (`Revision.tex:103`) & Section 4.1
  (`\label{sec:4types}`, Theorem `\ref{thm:est}`): `twistedGrapheneMoireMatrix_col_norm_sq`,
  `twistedGrapheneMoireMatrix_col_norm`, `grapheneTestPotential`, `grapheneTwistedBilayer_witness`,
  `exists_twistedBilayerMinimizer_and_norm_le_of_not_int_mul_pi`,
  `twistedBilayer_unabs_bound_counterexample`.
* `Revision.tex`, Section 5.1 (`\label{sec:numerical}`,
  `Revision.tex:757--830`): `grapheneNumericalBasis`, `grapheneGSFEKernel`, `grapheneLayerGSFE`,
  `grapheneLayerGSFE_disregistry_symm`, `gridNode`, `dftCoeff2D` (using the plane-wave wavenumber
  set $\mathbf{k} \in \mathcal{G}_N^*$ rather than the printed index typo
  $\mathbf{k} \in \mathcal{G}_N$ at `Revision.tex:818`), `fourierInterp2D`,
  `fourierInterp2D_gridNode`, `isLatticePeriodic_fourierInterp2D`, `discreteMisfitQuadrature`,
  `discreteMisfitQuadrature_zero`, `grapheneLayerGSFE_moireGridNode_add_eq`,
  `discreteMisfitQuadrature_neg_eq_sum_layerGSFE`, `discreteMisfitQuadratureRepaired`,
  `discreteMisfitQuadratureRepaired_eq_sum_layerGSFE`,
  `abs_det_moireMatrix_mul_discreteMisfitQuadratureRepaired`,
  `discreteMisfitQuadrature_printed_sign_counterexample`.

## Formalization Notes

* In `Revision.tex` Section 4.1 Theorem `\ref{thm:est}` (`Revision.tex:546`), the prefactor on
  the right-hand side of the Sobolev norm estimate is written $(2\sin(\theta/2))^{-1}$ for any
  angle $\theta$ not an integer multiple of $\pi$. At $\theta = -\pi / 180$ (which satisfies
  $\theta \notin \pi\mathbb{Z}$), $\sin(\theta/2) < 0$, so the literal right-hand side
  $(2\sin(\theta/2))^{-1}(\cdots)^{1/2}$ is strictly negative while $\|\mathbf{u}^*\|_{1,2} \ge 0$
  (`twistedBilayer_unabs_bound_counterexample`). Replacing $2\sin(\theta/2)$ by
  $2|\sin(\theta/2)|$ yields the valid bound for all $\theta \notin \pi\mathbb{Z}$
  (`exists_twistedBilayerMinimizer_and_norm_le_of_not_int_mul_pi`).
* In `Revision.tex` Section 5.1 (`Revision.tex:825--828`) vs. Eq. `\eqref{eq:misfitEnergy}`
  (`Revision.tex:287--289`, `arXiv:2211.12274v1`), the uniform $N \times N$ misfit quadrature
  prints plus signs $\phi(2\pi(\boldsymbol{\xi} + A_2^{-1}(\mathbf{u}_1^N - \mathbf{u}_2^N))) +
  \phi(2\pi(\boldsymbol{\xi} + A_1^{-1}(\mathbf{u}_1^N - \mathbf{u}_2^N)))$, which evaluates the
  continuum integrand at $-\mathbf{v} = \mathbf{u}_2^N - \mathbf{u}_1^N$ rather than
  $\mathbf{v} = \mathbf{u}_1^N - \mathbf{u}_2^N$ (`discreteMisfitQuadrature_neg_eq_sum_layerGSFE`).
  For twisted bilayer graphene with Table 1 GSFE parameters ($N = 4$, $\theta = \pi/3$), the
  printed formula `discreteMisfitQuadrature` differs strictly from both
  `discreteMisfitQuadratureRepaired` (with $-A_2^{-1}\mathbf{v}$ and $-A_1^{-1}\mathbf{v}$) and
  the continuum grid-node average (`discreteMisfitQuadrature_printed_sign_counterexample`).
  Moreover, the prefactor $\frac{1}{2N^2}$ in `Revision.tex:825--828` omits the moiré cell area
  $|\Gamma_{\mathcal{M}}| = |\det A_{\mathcal{M}}|$, so `discreteMisfitQuadratureRepaired`
  computes the cell-averaged Riemann sum
  $\frac{1}{|\Gamma_{\mathcal{M}}|}\mathcal{E}_{\mathrm{inter}}$
  (`discreteMisfitQuadratureRepaired_eq_sum_layerGSFE`,
  `abs_det_moireMatrix_mul_discreteMisfitQuadratureRepaired`). Note also that `Revision.tex:818`
  writes $\mathbf{k} \in \mathcal{G}_N$ for the plane-wave wavenumber set $\mathbf{k} \in
  \mathcal{G}_N^* = \{0, \dots, N-1\}^2$ (`dftCoeff2D`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### 1. Twisted Graphene Moiré Lattice Constant & Concrete Relaxation Witness -/

section GrapheneWitness

/-- Both primitive columns of the twisted graphene moiré fundamental matrix
$A_{\mathcal{M}} = (A_1(\theta)^{-1} - A_2(\theta)^{-1})^{-1}$ have squared Euclidean length
$(a_0 / (2\sin(\theta/2)))^2$ whenever $\sin(\theta/2) \neq 0$. -/
theorem twistedGrapheneMoireMatrix_col_norm_sq (a₀ θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0)
    (j : Fin 2) :
    ∑ i : Fin 2,
      (moireMatrix (twistedLayer1 (grapheneLatticeMatrix a₀) θ)
        (twistedLayer2 (grapheneLatticeMatrix a₀) θ) i j) ^ 2 =
      (a₀ / (2 * Real.sin (θ / 2))) ^ 2 := by
  rcases eq_or_ne a₀ 0 with rfl | ha
  · have hG0 : grapheneLatticeMatrix 0 = 0 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [hG0, twistedLayer1_def, mul_zero, twistedLayer2_def, mul_zero, moireMatrix_def,
      Matrix.inv_zero, sub_self, Matrix.inv_zero]
    simp
  · rw [twistedMoireMatrix_eq (grapheneLatticeMatrix a₀) (det_grapheneLatticeMatrix_ne_zero ha) θ
      hsin, twistedRefMatrix_eq_matrix]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j
    · rw [Fin.sum_univ_two]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, grapheneLatticeMatrix_apply_zero_zero,
        grapheneLatticeMatrix_apply_one_zero, zero_mul, one_mul, add_zero, zero_add, neg_mul]
      calc
        ((2 * Real.sin (θ / 2))⁻¹ * (a₀ * (-1 / 2))) ^ 2 +
            ((2 * Real.sin (θ / 2))⁻¹ * -(a₀ * (Real.sqrt 3 / 2))) ^ 2
            = (a₀ * (2 * Real.sin (θ / 2))⁻¹) ^ 2 * ((1 + Real.sqrt 3 ^ 2) / 4) := by ring
        _ = (a₀ / (2 * Real.sin (θ / 2))) ^ 2 := by rw [hsq3, div_eq_mul_inv]; ring
    · rw [Fin.sum_univ_two]
      simp only [Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, grapheneLatticeMatrix_apply_zero_one,
        grapheneLatticeMatrix_apply_one_one, zero_mul, one_mul, add_zero, zero_add, mul_zero]
      rw [div_eq_mul_inv]; ring

/-- Moiré lattice constant $a_M = a_0 / (2\sin(\theta/2))$: for $a_0 \ge 0$ and
$\sin(\theta/2) > 0$, both primitive columns of the twisted graphene moiré matrix have Euclidean
length $a_0 / (2\sin(\theta/2))$. -/
theorem twistedGrapheneMoireMatrix_col_norm {a₀ θ : ℝ} (ha : 0 ≤ a₀)
    (hsin : 0 < Real.sin (θ / 2)) (j : Fin 2) :
    Real.sqrt (∑ i : Fin 2,
      (moireMatrix (twistedLayer1 (grapheneLatticeMatrix a₀) θ)
        (twistedLayer2 (grapheneLatticeMatrix a₀) θ) i j) ^ 2) =
      a₀ / (2 * Real.sin (θ / 2)) := by
  rw [twistedGrapheneMoireMatrix_col_norm_sq a₀ θ hsin.ne' j,
    Real.sqrt_sq (div_nonneg ha (by positivity))]

/-- Smooth $A_0$-periodic generalized stacking fault test potential on $\mathbb{R}^2$
for twisted bilayer graphene with $A = \mathrm{grapheneLatticeMatrix}\, 1$ and $A_0 = J A$. -/
def grapheneTestPotential (x : Fin 2 → ℝ) : ℝ :=
  1 - Real.cos (2 * Real.pi * ((twistedRefMatrix (grapheneLatticeMatrix 1))⁻¹.mulVec x 0))

/-- Definitional unfolding of `grapheneTestPotential`. -/
theorem grapheneTestPotential_def (x : Fin 2 → ℝ) :
    grapheneTestPotential x =
      1 - Real.cos (2 * Real.pi * ((twistedRefMatrix (grapheneLatticeMatrix 1))⁻¹.mulVec x 0)) := by
  rfl

private lemma inv_twistedRefMatrix_mul_rotNegHalfPi (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) :
    (twistedRefMatrix A)⁻¹ * rotNegHalfPi = A⁻¹ := by
  have hinv : (twistedRefMatrix A)⁻¹ = A⁻¹ * (-rotNegHalfPi) := by
    refine Matrix.inv_eq_right_inv (A := twistedRefMatrix A) ?_
    rw [twistedRefMatrix_def, mul_assoc, ← mul_assoc A A⁻¹,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul,
      mul_neg, rotNegHalfPi_mul_self, neg_neg]
  rw [hinv, mul_assoc, neg_mul, rotNegHalfPi_mul_self, neg_neg, mul_one]

private lemma contDiff_grapheneTestPotential : ContDiff ℝ 2 grapheneTestPotential := by
  let A₀ := twistedRefMatrix (grapheneLatticeMatrix 1)
  let coord₀ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp A₀⁻¹.mulVecLin.toContinuousLinearMap
  have hcoord : ContDiff ℝ 2 (fun x : Fin 2 → ℝ ↦ 2 * Real.pi * coord₀ x) :=
    (coord₀.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).const_smul (2 * Real.pi)
  exact (contDiff_const (c := (1 : ℝ))).sub hcoord.cos

private lemma isLatticePeriodic_grapheneTestPotential :
    IsLatticePeriodic (twistedRefMatrix (grapheneLatticeMatrix 1)) grapheneTestPotential := by
  rw [isLatticePeriodic_iff_int]
  let A₀ := twistedRefMatrix (grapheneLatticeMatrix 1)
  have hA₀ : A₀.det ≠ 0 :=
    det_twistedRefMatrix_ne_zero (det_grapheneLatticeMatrix_ne_zero one_ne_zero)
  intro x n; rw [grapheneTestPotential_def, grapheneTestPotential_def]
  rw [show A₀⁻¹.mulVec (x + A₀.mulVec (fun i ↦ (n i : ℝ))) 0 =
      A₀⁻¹.mulVec x 0 + (n 0 : ℝ) by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A₀ (isUnit_iff_ne_zero.mpr hA₀), Matrix.one_mulVec, Pi.add_apply],
    mul_add, mul_comm (2 * Real.pi) (n 0 : ℝ), Real.cos_add_int_mul_two_pi]

private lemma periodicBoxMeasure_two_one_eq_volume :
    UnitAddTorus.periodicBoxMeasure 2 1 = volume := by
  rw [UnitAddTorus.periodicBoxMeasure_def, one_pow, ENNReal.ofReal_one, one_smul]

private lemma mFourier_single_zero_apply (k : ℤ) (z : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier (Pi.single 0 k) z =
      Complex.exp (((2 * Real.pi * (k : ℝ) * (AddCircle.equivIco 1 0 (z 0) : ℝ) : ℝ) : ℂ) *
        Complex.I) := by
  have hz0 : z 0 = ((AddCircle.equivIco 1 0 (z 0) : ℝ) : UnitAddCircle) :=
    (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))).symm
  have hp1 : (Pi.single (0 : Fin 2) k : Fin 2 → ℤ) 1 = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ ℤ) one_ne_zero k
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.single_eq_same, hp1,
    fourier_zero, mul_one]
  conv_lhs => rw [hz0]
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  congr 1; ring

private lemma integral_mFourier_ne_zero {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier n z = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let δ : UnitAddTorus (Fin 2) := Pi.single i (((1 : ℝ) / 2 / (n i : ℝ) : ℝ) : UnitAddCircle)
  have hneg : ∀ z : UnitAddTorus (Fin 2),
      UnitAddTorus.mFourier n (z + δ) = -UnitAddTorus.mFourier n z := fun z ↦ by
    rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Fin.prod_univ_two]
    fin_cases i
    · have hni : n 0 ≠ 0 := hi
      rw [show (z + δ) 0 = z 0 + (((1 : ℝ) / 2 / (n 0 : ℝ) : ℝ) : UnitAddCircle) by simp [δ],
        show (z + δ) 1 = z 1 by simp [δ], fourier_add_half_inv_index hni zero_lt_one, neg_mul]
    · have hni : n 1 ≠ 0 := hi
      rw [show (z + δ) 0 = z 0 by simp [δ],
        show (z + δ) 1 = z 1 + (((1 : ℝ) / 2 / (n 1 : ℝ) : ℝ) : UnitAddCircle) by simp [δ],
        fourier_add_half_inv_index hni zero_lt_one, mul_neg]
  have hinv := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 2))))
    (fun z : UnitAddTorus (Fin 2) ↦ UnitAddTorus.mFourier n z) δ
  simp_rw [hneg, integral_neg] at hinv
  apply Complex.ext <;> [have h := congrArg Complex.re hinv; have h := congrArg Complex.im hinv] <;>
    simp at h ⊢ <;> linarith

private lemma integral_re_mFourier_ne_zero {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    ∫ z : UnitAddTorus (Fin 2), (UnitAddTorus.mFourier n z).re = 0 := by
  have hint : Integrable (fun z : UnitAddTorus (Fin 2) ↦ UnitAddTorus.mFourier n z) volume :=
    (UnitAddTorus.mFourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := Complex.reCLM.integral_comp_comm hint
  change ∫ z : UnitAddTorus (Fin 2), (UnitAddTorus.mFourier n z).re =
    (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier n z).re at hcomm
  rw [hcomm, integral_mFourier_ne_zero hn, Complex.zero_re]

private lemma integral_im_mFourier_single_sq :
    ∫ z : UnitAddTorus (Fin 2),
      (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) z).im ^ 2 = 1 / 2 := by
  let e₁ := UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ)
  let e₂ := UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ) : Fin 2 → ℤ)
  have he₂_eq : e₂ = e₁ * e₁ := by
    ext z; rw [ContinuousMap.mul_apply]
    change UnitAddTorus.mFourier (Pi.single 0 (2 : ℤ) : Fin 2 → ℤ) z = e₁ z * e₁ z
    rw [← show (Pi.single 0 (1 : ℤ) + Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) = Pi.single 0 2 by
      ext i; fin_cases i <;> simp, UnitAddTorus.mFourier_add]
  have hsq : ∀ z : UnitAddTorus (Fin 2), (e₁ z).im ^ 2 = (1 / 2 : ℝ) * (1 - (e₂ z).re) := fun z ↦ by
    have hnorm : (e₁ z).re ^ 2 + (e₁ z).im ^ 2 = 1 := by
      dsimp only [e₁]
      rw [mFourier_single_zero_apply 1 z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact Real.cos_sq_add_sin_sq _
    rw [he₂_eq, ContinuousMap.mul_apply, Complex.mul_re, ← sq, ← sq]; linarith
  dsimp only [e₁] at hsq; simp_rw [hsq]
  have hint2 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (e₂ z).re) volume :=
    (Complex.continuous_re.comp e₂.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hne2 : (Pi.single 0 (2 : ℤ) : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hint2, integral_const,
    MeasureTheory.probReal_univ, one_smul, integral_re_mFourier_ne_zero hne2]; ring

private lemma exists_graphene_sine_mode :
    ∃ w : UnitAddTorus.PeriodicSobolev 2 1 1,
      UnitAddTorus.IsPeriodicZeroMean w.val ∧
      (w.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
        fun z ↦ (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) z).im := by
  let k1 : Fin 2 → ℤ := Pi.single 0 1
  have hk1_ne0 : k1 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [k1] at h0
  let f : C(UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun z ↦ (UnitAddTorus.mFourier k1 z).im,
      Complex.continuous_im.comp (UnitAddTorus.mFourier k1).continuous⟩
  let w_lp := ContinuousMap.toLp (E := ℝ) 2 (UnitAddTorus.periodicBoxMeasure 2 1) ℝ f
  have hwae : (w_lp : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] f := by
    simpa only [periodicBoxMeasure_two_one_eq_volume] using
      ContinuousMap.coeFn_toLp (UnitAddTorus.periodicBoxMeasure 2 1) f
  have hcoeff_zero : ∀ k : Fin 2 → ℤ, k ∉ ({k1, -k1} : Finset (Fin 2 → ℤ)) →
      UnitAddTorus.torusCosCoeff w_lp k = 0 ∧ UnitAddTorus.torusSinCoeff w_lp k = 0 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hint_c : Integrable (fun z ↦ ((UnitAddTorus.mFourier (-k) z).re * f z : ℝ)) volume :=
      ((Complex.continuous_re.comp (UnitAddTorus.mFourier (-k)).continuous).mul
        f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_s : Integrable (fun z ↦ ((UnitAddTorus.mFourier (-k) z).im * f z : ℝ)) volume :=
      ((Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous).mul
        f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomb : ((UnitAddTorus.torusCosCoeff w_lp k : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff w_lp k : ℝ) : ℂ) * Complex.I = 0 := by
      rw [UnitAddTorus.torusCosCoeff_congr_ae hwae k, UnitAddTorus.torusSinCoeff_congr_ae hwae k,
        UnitAddTorus.torusCosCoeff_def, UnitAddTorus.torusSinCoeff_def]; simp only [smul_eq_mul]
      change Complex.ofRealCLM (∫ x, (UnitAddTorus.mFourier (-k) x).re * f x) +
        Complex.ofRealCLM (∫ x, (UnitAddTorus.mFourier (-k) x).im * f x) * Complex.I = 0
      rw [← Complex.ofRealCLM.integral_comp_comm hint_c,
        ← Complex.ofRealCLM.integral_comp_comm hint_s, ← integral_mul_const,
        ← integral_add (Complex.ofRealCLM.integrable_comp hint_c)
          ((Complex.ofRealCLM.integrable_comp hint_s).mul_const Complex.I)]
      have hint_p : Integrable (fun z ↦ UnitAddTorus.mFourier (k1 - k) z) volume :=
        (UnitAddTorus.mFourier (k1 - k)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_m : Integrable (fun z ↦ UnitAddTorus.mFourier (-k1 - k) z) volume :=
        (UnitAddTorus.mFourier (-k1 - k)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_eq : ∫ z : UnitAddTorus (Fin 2),
          Complex.ofRealCLM ((UnitAddTorus.mFourier (-k) z).re * f z) +
            Complex.ofRealCLM ((UnitAddTorus.mFourier (-k) z).im * f z) * Complex.I =
          (1 / (2 * Complex.I)) * ((∫ z, UnitAddTorus.mFourier (k1 - k) z) -
            (∫ z, UnitAddTorus.mFourier (-k1 - k) z)) := by
        rw [← integral_sub hint_p hint_m, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [f, ContinuousMap.coe_mk, Complex.ofRealCLM_apply]
        have him : ((UnitAddTorus.mFourier k1 z).im : ℂ) =
            (UnitAddTorus.mFourier k1 z - UnitAddTorus.mFourier (-k1) z) / (2 * Complex.I) := by
          rw [UnitAddTorus.mFourier_neg, show UnitAddTorus.mFourier k1 z -
              starRingEnd ℂ (UnitAddTorus.mFourier k1 z) =
              2 * ((UnitAddTorus.mFourier k1 z).im : ℂ) * Complex.I by
            apply Complex.ext <;> simp; ring]
          field_simp [(by simp : (2 * Complex.I : ℂ) ≠ 0)]
        calc
          (((UnitAddTorus.mFourier (-k) z).re * (UnitAddTorus.mFourier k1 z).im : ℝ) : ℂ) +
              (((UnitAddTorus.mFourier (-k) z).im * (UnitAddTorus.mFourier k1 z).im : ℝ) : ℂ) *
                Complex.I
              = ((((UnitAddTorus.mFourier (-k) z).re : ℝ) : ℂ) +
                  (((UnitAddTorus.mFourier (-k) z).im : ℝ) : ℂ) * Complex.I) *
                ((UnitAddTorus.mFourier k1 z).im : ℂ) := by push_cast; ring
          _ = UnitAddTorus.mFourier (-k) z *
                ((UnitAddTorus.mFourier k1 z - UnitAddTorus.mFourier (-k1) z) /
                  (2 * Complex.I)) := by rw [Complex.re_add_im, him]
          _ = (1 / (2 * Complex.I)) *
                (UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier k1 z -
                  UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier (-k1) z) := by ring
          _ = (1 / (2 * Complex.I)) *
                (UnitAddTorus.mFourier (k1 - k) z - UnitAddTorus.mFourier (-k1 - k) z) := by
                rw [show k1 - k = -k + k1 by abel, show -k1 - k = -k + -k1 by abel,
                  UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]
      rw [hint_eq, integral_mFourier_ne_zero (sub_ne_zero.mpr (Ne.symm hk.1)),
        integral_mFourier_ne_zero (sub_ne_zero.mpr (Ne.symm hk.2)), sub_zero, mul_zero]
    exact ⟨by simpa using congrArg Complex.re hcomb, by simpa using congrArg Complex.im hcomb⟩
  have hmem : UnitAddTorus.MemPeriodicSobolev 1 1 w_lp := by
    rw [UnitAddTorus.memPeriodicSobolev_iff]
    refine summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ ?_
    obtain ⟨hc0, hs0⟩ := hcoeff_zero k hk; simp [hc0, hs0]
  have hzm : UnitAddTorus.IsPeriodicZeroMean w_lp := by
    rw [UnitAddTorus.isPeriodicZeroMean_iff]
    exact (hcoeff_zero 0 (by simp [Ne.symm hk1_ne0, Ne.symm (neg_ne_zero.2 hk1_ne0)])).1
  exact ⟨⟨w_lp, hmem⟩, hzm, hwae⟩

private lemma real_mul_sin_ge_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    (2 / Real.pi) * y ^ 2 ≤ y * Real.sin y := by
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  rcases le_or_gt 0 y with hy0 | hy0
  · have hsin := Real.mul_le_sin hy0 ((abs_of_nonneg hy0 ▸ hy).trans hpi2)
    have hmul := mul_le_mul_of_nonneg_left hsin hy0
    linarith [show y * (2 / Real.pi * y) = (2 / Real.pi) * y ^ 2 by ring]
  · have hsin := Real.sin_le_mul (by linarith [neg_le_of_abs_le hy, hpi2]) hy0.le
    have hmul := mul_le_mul_of_nonpos_right hsin hy0.le
    linarith [show 2 / Real.pi * y * y = (2 / Real.pi) * y ^ 2 by ring]

private lemma torusPotential_graphene_eval (φ c : ℝ) (z : UnitAddTorus (Fin 2)) :
    let A := grapheneLatticeMatrix 1
    let A₀ := twistedRefMatrix A
    torusPotential A₀ grapheneTestPotential
      (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec ![c, 0] i : UnitAddCircle)) =
      1 - Real.cos (2 * Real.pi * (AddCircle.equivIco 1 0 (z 0) : ℝ) -
        2 * Real.pi * ((2 / Real.sqrt 3) * Real.cos φ * c)) := by
  dsimp only
  let A := grapheneLatticeMatrix 1
  let A₀ := twistedRefMatrix A
  have hA : A.det ≠ 0 := det_grapheneLatticeMatrix_ne_zero one_ne_zero
  have hA₀ : A₀.det ≠ 0 := det_twistedRefMatrix_ne_zero hA
  have hinvA : A⁻¹ = !![2 / Real.sqrt 3, 0; 1 / Real.sqrt 3, 1] := by
    simpa only [A, inv_one, one_smul] using inv_grapheneLatticeMatrix one_ne_zero
  have hrow0 : ((A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec ![c, 0]) 0 =
      (2 / Real.sqrt 3) * Real.cos φ * c := by
    rw [← mul_assoc, inv_twistedRefMatrix_mul_rotNegHalfPi A hA, hinvA]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, rot2D_apply_zero_zero, rot2D_apply_zero_one,
      rot2D_apply_one_zero, rot2D_apply_one_one]
    ring
  let ξ : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ)
  let wvec := (A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec ![c, 0]
  have hsub_coe : (z - fun i ↦ (wvec i : UnitAddCircle)) =
      fun i ↦ ((ξ i - wvec i : ℝ) : UnitAddCircle) := by
    ext i
    rw [Pi.sub_apply, show z i = (ξ i : UnitAddCircle) from
      (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))).symm]; rfl
  change torusPotential A₀ grapheneTestPotential (z - fun i ↦ (wvec i : UnitAddCircle)) = _
  rw [hsub_coe, torusPotential_coe A₀ isLatticePeriodic_grapheneTestPotential,
    grapheneTestPotential_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A₀ (isUnit_iff_ne_zero.mpr hA₀), Matrix.one_mulVec]
  rw [mul_sub]; dsimp only [ξ, wvec]; rw [hrow0]

private lemma integral_torusPotential_graphene :
    ∫ z : UnitAddTorus (Fin 2),
      torusPotential (twistedRefMatrix (grapheneLatticeMatrix 1)) grapheneTestPotential z = 1 := by
  let A₀ := twistedRefMatrix (grapheneLatticeMatrix 1)
  let e₁ := UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ)
  have hint_re0 : ∫ z : UnitAddTorus (Fin 2), (e₁ z).re = 0 :=
    integral_re_mFourier_ne_zero fun h ↦ by simpa using congrFun h 0
  have hint_re : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (e₁ z).re) volume :=
    (Complex.continuous_re.comp e₁.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpot_eq : ∀ z : UnitAddTorus (Fin 2),
      torusPotential A₀ grapheneTestPotential z = 1 - (e₁ z).re := fun z ↦ by
    have h0 := torusPotential_graphene_eval 0 0 z
    dsimp only at h0
    have hvec0 : (A₀⁻¹ * (rotNegHalfPi * rot2D 0)).mulVec ![0, 0] = 0 := by
      rw [show (![0, 0] : Fin 2 → ℝ) = 0 by ext j; fin_cases j <;> rfl, Matrix.mulVec_zero]
    have hzero : (fun i : Fin 2 ↦
        ((A₀⁻¹ * (rotNegHalfPi * rot2D 0)).mulVec ![0, 0] i : UnitAddCircle)) = 0 := by
      rw [hvec0]; ext i; simp
    have hz := mFourier_single_zero_apply 1 z
    simp only [Int.cast_one, mul_one] at hz
    change torusPotential A₀ grapheneTestPotential
        (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D 0)).mulVec ![0, 0] i : UnitAddCircle)) = _ at h0
    rw [hzero, sub_zero, mul_zero, mul_zero, sub_zero] at h0
    rw [h0]; dsimp only [e₁]; rw [hz, Complex.exp_ofReal_mul_I_re]
  dsimp only [A₀] at hpot_eq
  simp_rw [hpot_eq]
  rw [integral_sub (integrable_const (1 : ℝ)) hint_re, integral_const,
    MeasureTheory.probReal_univ, one_smul, hint_re0, sub_zero]

private lemma sInf_range_grapheneTestPotential :
    sInf (Set.range grapheneTestPotential) = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨0, by simp [grapheneTestPotential_def]⟩
    rintro _ ⟨x, rfl⟩
    rw [grapheneTestPotential_def]
    linarith [Real.cos_le_one (2 * Real.pi *
      ((twistedRefMatrix (grapheneLatticeMatrix 1))⁻¹.mulVec x 0))]
  · refine le_csInf ⟨grapheneTestPotential 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    rw [grapheneTestPotential_def]
    linarith [Real.cos_le_one (2 * Real.pi *
      ((twistedRefMatrix (grapheneLatticeMatrix 1))⁻¹.mulVec x 0))]

private lemma grapheneWitness_energy_lt :
    let A := grapheneLatticeMatrix 1
    let θ : ℝ := Real.pi / 180
    let lam : ℝ := 37950
    let mu : ℝ := 47352
    ∃ u ∈ PeriodicVecZeroMeanH1,
      twistedTotalEnergy A lam mu θ grapheneTestPotential u <
        twistedTotalEnergy A lam mu θ grapheneTestPotential 0 := by
  let A := grapheneLatticeMatrix 1
  let A₀ := twistedRefMatrix A
  let θ : ℝ := Real.pi / 180
  let lam : ℝ := 37950
  let mu : ℝ := 47352
  have hA : A.det ≠ 0 := det_grapheneLatticeMatrix_ne_zero one_ne_zero
  have hmu : (0 : ℝ) < mu := by norm_num [mu]
  have hlam : (0 : ℝ) ≤ lam + mu := by norm_num [lam, mu]
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity [θ])
      (by linarith [Real.pi_pos, show θ = Real.pi / 180 from rfl])
  obtain ⟨w, hw_zm, hw_ae⟩ := exists_graphene_sine_mode
  let u₁ : PeriodicVecH1 := WithLp.toLp 2 (w, 0)
  have hu₁_mem : u₁ ∈ PeriodicVecZeroMeanH1 :=
    (mem_periodicVecZeroMeanH1_iff u₁).mpr ⟨hw_zm, UnitAddTorus.isPeriodicZeroMean_zero zero_lt_one⟩
  let C_intra : ℝ := 2 * latticeIntralayerEnergy A₀ lam mu u₁
  have hC_pos : 0 < C_intra + 1 := by
    have h0 := latticeIntralayerEnergy_nonneg A₀ hmu hlam u₁
    dsimp only [C_intra]; linarith
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show θ = Real.pi / 180 from rfl],
      by linarith [Real.pi_pos, show θ = Real.pi / 180 from rfl]⟩
  let α : ℝ := (4 / Real.sqrt 3) * Real.cos (θ / 2)
  have hα_pos : 0 < α := mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) hcos_pos
  have hdet_pos : 0 < |A.det| / (4 * Real.sin (θ / 2) ^ 2) :=
    div_pos (abs_pos.2 hA) (mul_pos (by norm_num) (sq_pos_of_ne_zero hsin.ne'))
  let C_inter : ℝ := (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) * α
  have hC_inter_pos : 0 < C_inter := mul_pos hdet_pos hα_pos
  let ε : ℝ := min ((2 * Real.pi ^ 2 * α)⁻¹) (C_inter / (2 * (C_intra + 1)))
  have hε_pos : 0 < ε :=
    lt_min (inv_pos.2 (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hα_pos))
      (div_pos hC_inter_pos (by linarith))
  let η : ℝ := 2 * Real.pi * α * ε
  have hη_pos : 0 < η := mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hα_pos) hε_pos
  have hη_le_one : η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left _ _ : ε ≤ (2 * Real.pi ^ 2 * α)⁻¹)
      (by positivity : 0 ≤ 2 * Real.pi * α)
    have h2 : (2 * Real.pi * α) * (2 * Real.pi ^ 2 * α)⁻¹ = Real.pi⁻¹ := by
      field_simp [Real.pi_pos.ne', hα_pos.ne']
    exact (h1.trans_eq h2).trans (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
  have hintra_scale : 2 * latticeIntralayerEnergy A₀ lam mu (ε • u₁) = ε ^ 2 * C_intra := by
    have hgrad := fun i j ↦ latticeGradEntry_smul A₀ ε u₁ i j
    have hdiv : latticeDiv A₀ (ε • u₁) = ε • latticeDiv A₀ u₁ := by
      rw [latticeDiv_def, latticeDiv_def, hgrad 0 0, hgrad 1 1, smul_add]
    have hstrain : ∀ i j, latticeStrainEntry A₀ (ε • u₁) i j =
        ε • latticeStrainEntry A₀ u₁ i j := fun i j ↦ by
      rw [latticeStrainEntry_def, latticeStrainEntry_def, hgrad i j, hgrad j i,
        ← smul_add, smul_comm (1 / 2 : ℝ) ε]
    simp only [C_intra, latticeIntralayerEnergy_def, hdiv, hstrain, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← Finset.mul_sum]; ring
  have hinter_gain : twistedInterlayerEnergy A θ grapheneTestPotential ((2 : ℝ) • (ε • u₁)) ≤
      twistedInterlayerEnergy A θ grapheneTestPotential 0 - C_inter * ε := by
    let e₁ := UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ)
    let fstL := WithLp.fstL 2 ℝ (UnitAddTorus.PeriodicSobolev 2 1 1)
      (UnitAddTorus.PeriodicSobolev 2 1 1)
    have hfst_ae : (((2 : ℝ) • (ε • u₁)).fst.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
        fun z ↦ 2 * ε * (e₁ z).im := by
      have hu₁_fst : fstL u₁ = w := rfl
      have h2 : ((2 : ℝ) • (ε • u₁)).fst.val = (2 * ε) • w.val := by
        change (fstL ((2 : ℝ) • (ε • u₁))).val = (2 * ε) • w.val
        rw [fstL.map_smul, fstL.map_smul, hu₁_fst,
          UnitAddTorus.PeriodicSobolev.val_smul, UnitAddTorus.PeriodicSobolev.val_smul, smul_smul]
      have hsmul_ae : (((2 * ε) • w.val : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
          UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] (2 * ε) • (w.val : UnitAddTorus (Fin 2) → ℝ) := by
        simpa only [periodicBoxMeasure_two_one_eq_volume] using Lp.coeFn_smul (2 * ε) w.val
      rw [h2]
      filter_upwards [hsmul_ae, hw_ae] with z hz1 hz2
      rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
    have hsnd_ae : (((2 : ℝ) • (ε • u₁)).snd.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      have h0 : ((2 : ℝ) • (ε • u₁)).snd.val = 0 := by simp [u₁]
      rw [h0, ← periodicBoxMeasure_two_one_eq_volume]
      exact Lp.coeFn_zero ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)
    let g_eval : UnitAddTorus (Fin 2) → ℝ := fun z ↦
      1 - Real.cos (2 * Real.pi * (AddCircle.equivIco 1 0 (z 0) : ℝ) - η * (e₁ z).im)
    have hae_integrand :
        (fun z : UnitAddTorus (Fin 2) ↦ (1 / 2 : ℝ) *
          (torusPotential A₀ grapheneTestPotential
            (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D (θ / 2))).mulVec
              ![((2 : ℝ) • (ε • u₁)).fst.val z, ((2 : ℝ) • (ε • u₁)).snd.val z] i :
              UnitAddCircle)) +
           torusPotential A₀ grapheneTestPotential
            (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D (-θ / 2))).mulVec
              ![((2 : ℝ) • (ε • u₁)).fst.val z, ((2 : ℝ) • (ε • u₁)).snd.val z] i :
              UnitAddCircle)))) =ᵐ[volume] g_eval := by
      filter_upwards [hfst_ae, hsnd_ae] with z hfz hsz
      have hvec : ![((2 : ℝ) • (ε • u₁)).fst.val z, ((2 : ℝ) • (ε • u₁)).snd.val z] =
          ![2 * ε * (e₁ z).im, 0] := by ext i; fin_cases i <;> [exact hfz; exact hsz]
      rw [hvec, torusPotential_graphene_eval (θ / 2), torusPotential_graphene_eval (-θ / 2),
        show (-θ / 2 : ℝ) = -(θ / 2) by ring, Real.cos_neg]
      have harg_eq : 2 * Real.pi * ((2 / Real.sqrt 3) * Real.cos (θ / 2) * (2 * ε * (e₁ z).im)) =
          η * (e₁ z).im := by dsimp only [η, α]; ring
      rw [harg_eq]; dsimp only [g_eval]; ring
    have he1_re : ∀ z : UnitAddTorus (Fin 2),
        (e₁ z).re = Real.cos (2 * Real.pi * (AddCircle.equivIco 1 0 (z 0) : ℝ)) := fun z ↦ by
      have hz := mFourier_single_zero_apply 1 z; simp only [Int.cast_one, mul_one] at hz
      dsimp only [e₁]; rw [hz]; exact Complex.exp_ofReal_mul_I_re _
    have he1_im : ∀ z : UnitAddTorus (Fin 2),
        (e₁ z).im = Real.sin (2 * Real.pi * (AddCircle.equivIco 1 0 (z 0) : ℝ)) := fun z ↦ by
      have hz := mFourier_single_zero_apply 1 z; simp only [Int.cast_one, mul_one] at hz
      dsimp only [e₁]; rw [hz]; exact Complex.exp_ofReal_mul_I_im _
    have hgeval_eq : g_eval = fun z : UnitAddTorus (Fin 2) ↦
        1 - ((e₁ z).re * Real.cos (η * (e₁ z).im) + (e₁ z).im * Real.sin (η * (e₁ z).im)) := by
      ext z; dsimp only [g_eval]; rw [Real.cos_sub, ← he1_re z, ← he1_im z]
    have hpoint : ∀ z : UnitAddTorus (Fin 2),
        g_eval z ≤ (1 - (e₁ z).re) + (η ^ 2 / 2 - (2 / Real.pi) * η * (e₁ z).im ^ 2) := by
      intro z
      have hre := he1_re z; have him := he1_im z
      have habs_y : |η * (e₁ z).im| ≤ 1 := by
        rw [abs_mul, abs_of_pos hη_pos]
        have him_le : |(e₁ z).im| ≤ 1 := by rw [him]; exact Real.abs_sin_le_one _
        nlinarith
      have hsin_low : (2 / Real.pi) * η * (e₁ z).im ^ 2 ≤
          (e₁ z).im * Real.sin (η * (e₁ z).im) := by
        have h := real_mul_sin_ge_of_abs_le_one habs_y
        have hmul : η * ((2 / Real.pi) * η * (e₁ z).im ^ 2) ≤
            η * ((e₁ z).im * Real.sin (η * (e₁ z).im)) := by nlinarith
        exact le_of_mul_le_mul_left hmul hη_pos
      have hcos_low : -(η ^ 2 / 2) ≤ (e₁ z).re * (Real.cos (η * (e₁ z).im) - 1) := by
        have h1 : 0 ≤ 1 - Real.cos (η * (e₁ z).im) := sub_nonneg.2 (Real.cos_le_one _)
        have h2 : 1 - Real.cos (η * (e₁ z).im) ≤ (η * (e₁ z).im) ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := η * (e₁ z).im)]
        have him_sq : (η * (e₁ z).im) ^ 2 / 2 ≤ η ^ 2 / 2 := by
          have hsq : (e₁ z).im ^ 2 ≤ 1 := by rw [him]; exact Real.sin_sq_le_one _
          nlinarith [sq_nonneg η]
        have habs_c : |(e₁ z).re * (Real.cos (η * (e₁ z).im) - 1)| ≤ η ^ 2 / 2 := by
          rw [abs_mul, abs_sub_comm, abs_of_nonneg h1]
          have hre_le : |(e₁ z).re| ≤ 1 := by rw [hre]; exact Real.abs_cos_le_one _
          nlinarith
        linarith [neg_abs_le ((e₁ z).re * (Real.cos (η * (e₁ z).im) - 1))]
      dsimp only [g_eval]; rw [Real.cos_sub, ← hre, ← him]; linarith
    have hint_re0 : ∫ z : UnitAddTorus (Fin 2), (e₁ z).re = 0 :=
      integral_re_mFourier_ne_zero fun h ↦ by simpa using congrFun h 0
    have hint_re : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (e₁ z).re) volume :=
      (Complex.continuous_re.comp e₁.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_im2 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (e₁ z).im ^ 2) volume :=
      ((Complex.continuous_im.comp e₁.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h12 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ 1 - (e₁ z).re) volume :=
      (integrable_const (1 : ℝ)).sub hint_re
    have h34 : Integrable
        (fun z : UnitAddTorus (Fin 2) ↦ η ^ 2 / 2 - (2 / Real.pi) * η * (e₁ z).im ^ 2) volume :=
      (integrable_const (η ^ 2 / 2)).sub (hint_im2.const_mul ((2 / Real.pi) * η))
    have hint_geval : Integrable g_eval volume := by
      rw [hgeval_eq]
      have hcre : Continuous fun z : UnitAddTorus (Fin 2) ↦ (e₁ z).re :=
        Complex.continuous_re.comp e₁.continuous
      have hcim : Continuous fun z : UnitAddTorus (Fin 2) ↦ (e₁ z).im :=
        Complex.continuous_im.comp e₁.continuous
      have hc1 : Continuous fun z : UnitAddTorus (Fin 2) ↦
          (e₁ z).re * Real.cos (η * (e₁ z).im) :=
        hcre.mul (Real.continuous_cos.comp ((continuous_const (y := η)).mul hcim))
      have hc2 : Continuous fun z : UnitAddTorus (Fin 2) ↦
          (e₁ z).im * Real.sin (η * (e₁ z).im) :=
        hcim.mul (Real.continuous_sin.comp ((continuous_const (y := η)).mul hcim))
      exact ((continuous_const (y := (1 : ℝ))).sub
        (hc1.add hc2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_upper : ∫ z : UnitAddTorus (Fin 2), g_eval z ≤ 1 - α * ε := by
      have hmono : ∫ z : UnitAddTorus (Fin 2), g_eval z ≤
          ∫ z : UnitAddTorus (Fin 2),
            ((1 - (e₁ z).re) + (η ^ 2 / 2 - (2 / Real.pi) * η * (e₁ z).im ^ 2)) :=
        integral_mono hint_geval (h12.add h34) hpoint
      have hrhs_val : ∫ z : UnitAddTorus (Fin 2),
          ((1 - (e₁ z).re) + (η ^ 2 / 2 - (2 / Real.pi) * η * (e₁ z).im ^ 2)) =
          1 + η ^ 2 / 2 - 2 * α * ε := by
        rw [integral_add h12 h34, integral_sub (integrable_const (1 : ℝ)) hint_re,
          integral_sub (integrable_const (η ^ 2 / 2)) (hint_im2.const_mul ((2 / Real.pi) * η)),
          integral_const_mul, integral_const, integral_const,
          MeasureTheory.probReal_univ, one_smul, hint_re0, integral_im_mFourier_single_sq]
        dsimp only [η]; field_simp [Real.pi_pos.ne']; ring
      have hquad_le : η ^ 2 / 2 ≤ α * ε := by
        have h2 : 2 * Real.pi ^ 2 * α * ε ≤ 1 :=
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
            (mul_inv_cancel₀ (by positivity))
        nlinarith [show η ^ 2 / 2 = (2 * Real.pi ^ 2 * α * ε) * (α * ε) by dsimp only [η]; ring,
          show (0 : ℝ) ≤ α * ε by positivity]
      linarith
    rw [twistedInterlayerEnergy_def, twistedInterlayerEnergy_zero,
      integral_torusPotential_graphene, integral_congr_ae hae_integrand]
    have hmul := mul_le_mul_of_nonneg_left hint_upper hdet_pos.le
    have hsub : (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) * (1 - α * ε) =
        (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) * 1 - C_inter * ε := by
      dsimp only [C_inter]; ring
    exact hmul.trans_eq hsub
  refine ⟨ε • u₁, PeriodicVecZeroMeanH1.smul_mem ε hu₁_mem, ?_⟩
  have hquad_lt : ε ^ 2 * C_intra < C_inter * ε := by
    have h1 : (C_intra + 1) * ε ≤ C_inter / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq
        (by field_simp [hC_pos.ne'])
    nlinarith [sq_nonneg ε]
  rw [twistedTotalEnergy_def, hintra_scale, twistedTotalEnergy_zero,
    ← twistedInterlayerEnergy_zero A θ grapheneTestPotential]
  linarith

/-- Concrete intended-domain witness for twisted bilayer graphene ($a_0 = 1$, $\theta = \pi / 180$,
$\lambda = 37950$, $\mu = 47352$, and $C^2$ $A_0$-periodic potential `grapheneTestPotential`),
verifying jointly that all hypotheses hold and an explicit nonzero minimizer exists satisfying
the inverse-sine $W^{1,2}(\Gamma_0)$ estimate. -/
theorem grapheneTwistedBilayer_witness :
    let A := grapheneLatticeMatrix 1
    let θ : ℝ := Real.pi / 180
    let lam : ℝ := 37950
    let mu : ℝ := 47352
    A.det ≠ 0 ∧ 0 < mu ∧ 0 ≤ lam + mu ∧ 0 < Real.sin (θ / 2) ∧
      ContDiff ℝ 2 grapheneTestPotential ∧
      IsLatticePeriodic (twistedRefMatrix A) grapheneTestPotential ∧
      ∃ u_star ∈ PeriodicVecZeroMeanH1,
        u_star ≠ 0 ∧
        0 < latticeH1Norm (twistedRefMatrix A) u_star ∧
        IsMinOn (twistedTotalEnergy A lam mu θ grapheneTestPotential)
          (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star ∧
        latticeH1Norm (twistedRefMatrix A) u_star ≤
          (2 * Real.sin (θ / 2))⁻¹ *
            Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
              (|A.det| * ∫ z : UnitAddTorus (Fin 2),
                (torusPotential (twistedRefMatrix A) grapheneTestPotential z -
                  sInf (Set.range grapheneTestPotential)))) := by
  let A := grapheneLatticeMatrix 1
  let A₀ := twistedRefMatrix A
  let θ : ℝ := Real.pi / 180
  let lam : ℝ := 37950
  let mu : ℝ := 47352
  have hA : A.det ≠ 0 := det_grapheneLatticeMatrix_ne_zero one_ne_zero
  have hA₀ : A₀.det ≠ 0 := det_twistedRefMatrix_ne_zero hA
  have hmu : (0 : ℝ) < mu := by norm_num [mu]
  have hlam : (0 : ℝ) ≤ lam + mu := by norm_num [lam, mu]
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity [θ])
      (by linarith [Real.pi_pos, show θ = Real.pi / 180 from rfl])
  have hΨ₀ := contDiff_grapheneTestPotential
  have hper := isLatticePeriodic_grapheneTestPotential
  obtain ⟨u_star, hu_mem, hu_min, hbound⟩ :=
    exists_twistedBilayerMinimizer_and_norm_le_of_sin_pos A hA lam mu θ hmu hlam hsin hΨ₀ hper
  have hu_ne : u_star ≠ 0 := by
    obtain ⟨u_test, hu_test_mem, hu_test_lt⟩ := grapheneWitness_energy_lt
    intro hu0
    have hmin_le := isMinOn_iff.mp hu_min u_test hu_test_mem
    rw [hu0] at hmin_le; linarith
  have hnorm_pos : 0 < latticeH1Norm A₀ u_star := by
    obtain ⟨c₁, _, hc₁, _, hnorm⟩ := exists_norm_equiv_latticeH1Norm A₀ hA₀
    exact lt_of_lt_of_le (mul_pos hc₁ (norm_pos_iff.mpr hu_ne)) (hnorm u_star).1
  exact ⟨hA, hmu, hlam, hsin, hΨ₀, hper, u_star, hu_mem, hu_ne, hnorm_pos, hu_min, hbound⟩

end GrapheneWitness

/-! ### 2. Negative-Sine Counterexample for Un-Absoluted Estimate -/

section ErrataCounterexample

/-- Existence of a zero-mean periodic minimizer satisfying the absolute-value inverse-sine
Sobolev norm estimate for any twist angle $\theta \notin \pi\mathbb{Z}$. -/
theorem exists_twistedBilayerMinimizer_and_norm_le_of_not_int_mul_pi
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu θ : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (hθ : ∀ k : ℤ, θ ≠ (k : ℝ) * Real.pi)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (twistedTotalEnergy A lam mu θ Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star ∧
      latticeH1Norm (twistedRefMatrix A) u_star ≤
        (2 * |Real.sin (θ / 2)|)⁻¹ *
          Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
            (|A.det| * ∫ z : UnitAddTorus (Fin 2),
              (torusPotential (twistedRefMatrix A) Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  have hsin : Real.sin (θ / 2) ≠ 0 := by
    intro hzero
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hzero
    refine hθ (2 * n) ?_; push_cast; linarith
  exact exists_twistedBilayerMinimizer_and_norm_le A hA lam mu θ hmu hlam hsin hΨ₀ hper

/-- Negative-sine counterexample: for graphene ($A = \mathrm{grapheneLatticeMatrix}\, 1$),
$\mu = 47352$, and $\theta = -\pi / 180 \notin \pi\mathbb{Z}$, $\sin(\theta/2) < 0$ makes the
un-absoluted expression $(2\sin(\theta/2))^{-1} \sqrt{\dots}$ strictly negative, so no
displacement $\mathbf{u}^* \in W^{1,2}_0(\Gamma_0)$ satisfies the un-absoluted inequality. -/
theorem twistedBilayer_unabs_bound_counterexample :
    let A := grapheneLatticeMatrix 1; let θ : ℝ := -Real.pi / 180; let mu : ℝ := 47352
    (∀ k : ℤ, θ ≠ (k : ℝ) * Real.pi) ∧ Real.sin (θ / 2) < 0 ∧
      (2 * Real.sin (θ / 2))⁻¹ * Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
        (|A.det| * ∫ z : UnitAddTorus (Fin 2),
          (torusPotential (twistedRefMatrix A) grapheneTestPotential z -
            sInf (Set.range grapheneTestPotential)))) < 0 ∧
      ∀ u_star ∈ PeriodicVecZeroMeanH1, ¬ (latticeH1Norm (twistedRefMatrix A) u_star ≤
        (2 * Real.sin (θ / 2))⁻¹ * Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
          (|A.det| * ∫ z : UnitAddTorus (Fin 2),
            (torusPotential (twistedRefMatrix A) grapheneTestPotential z -
              sInf (Set.range grapheneTestPotential))))) := by
  let A := grapheneLatticeMatrix 1; let θ : ℝ := -Real.pi / 180; let mu : ℝ := 47352
  have hθ_not_pi : ∀ k : ℤ, θ ≠ (k : ℝ) * Real.pi := fun k hk ↦ by
    have hk1 : k < 0 := (Int.cast_lt (R := ℝ)).mp
      (by rw [Int.cast_zero]; nlinarith [Real.pi_pos, show θ = -Real.pi / 180 from rfl])
    have hk2 : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by
      rw [Int.cast_neg, Int.cast_one]; nlinarith [Real.pi_pos, show θ = -Real.pi / 180 from rfl])
    omega
  have hsin_neg : Real.sin (θ / 2) < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -(θ / 2))
      (by linarith [Real.pi_pos, show θ = -Real.pi / 180 from rfl])
      (by linarith [Real.pi_pos, show θ = -Real.pi / 180 from rfl])
    rw [Real.sin_neg] at hpos; linarith
  have hsqrt_pos : 0 < Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
      (|A.det| * ∫ z : UnitAddTorus (Fin 2),
        (torusPotential (twistedRefMatrix A) grapheneTestPotential z -
          sInf (Set.range grapheneTestPotential)))) := by
    simp_rw [sInf_range_grapheneTestPotential, sub_zero]
    rw [integral_torusPotential_graphene, mul_one]
    exact Real.sqrt_pos.2 (mul_pos
      (inv_pos.2 (mul_pos (by norm_num [mu]) (kornPoincareConst_pos A)))
      (abs_pos.2 (det_grapheneLatticeMatrix_ne_zero one_ne_zero)))
  have hrhs_neg := mul_neg_of_neg_of_pos (a := (2 * Real.sin (θ / 2))⁻¹)
    (inv_lt_zero.2 (by linarith)) hsqrt_pos
  exact ⟨hθ_not_pi, hsin_neg, hrhs_neg,
    fun u_star _ hle ↦ by linarith [latticeH1Norm_nonneg (twistedRefMatrix A) u_star]⟩

end ErrataCounterexample

/-! ### 3. Numerical Graphene Basis, 3-Harmonic GSFE & Interlayer Symmetry -/

section NumericalGSFE

/-- Numerical graphene triangular multilattice basis matrix
$A = \sqrt{3}\, a_0 \begin{pmatrix} \sqrt{3}/2 & \sqrt{3}/2 \\ -1/2 & 1/2 \end{pmatrix}$. -/
def grapheneNumericalBasis (a₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 3 * a₀) • !![Real.sqrt 3 / 2, Real.sqrt 3 / 2; -1 / 2, 1 / 2]

/-- Definitional unfolding of `grapheneNumericalBasis`. -/
theorem grapheneNumericalBasis_def (a₀ : ℝ) :
    grapheneNumericalBasis a₀ =
      (Real.sqrt 3 * a₀) • !![Real.sqrt 3 / 2, Real.sqrt 3 / 2; -1 / 2, 1 / 2] := by rfl

/-- Determinant of `grapheneNumericalBasis a₀` equals $\frac{3\sqrt{3}}{2} a_0^2$. -/
@[simp] theorem det_grapheneNumericalBasis (a₀ : ℝ) :
    (grapheneNumericalBasis a₀).det = (3 * Real.sqrt 3 / 2) * a₀ ^ 2 := by
  rw [grapheneNumericalBasis_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  calc (Real.sqrt 3 * a₀) ^ 2 * (Real.sqrt 3 / 2 * (1 / 2) - Real.sqrt 3 / 2 * (-1 / 2))
      = Real.sqrt 3 ^ 2 * a₀ ^ 2 * (Real.sqrt 3 / 2) := by ring
    _ = (3 * Real.sqrt 3 / 2) * a₀ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring

/-- `grapheneNumericalBasis a₀` has nonzero determinant whenever $a_0 \neq 0$. -/
theorem det_grapheneNumericalBasis_ne_zero {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (grapheneNumericalBasis a₀).det ≠ 0 := by rw [det_grapheneNumericalBasis]; positivity

/-- Explicit matrix inverse of `grapheneNumericalBasis a₀` for $a_0 \neq 0$. -/
theorem inv_grapheneNumericalBasis {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (grapheneNumericalBasis a₀)⁻¹ =
      (Real.sqrt 3 * a₀)⁻¹ • !![1 / Real.sqrt 3, -1; 1 / Real.sqrt 3, 1] := by
  refine Matrix.inv_eq_right_inv (A := grapheneNumericalBasis a₀) ?_
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  rw [grapheneNumericalBasis_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero h3 ha), one_smul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    field_simp [h3] <;> ring

/-- Three-harmonic Fourier generalized stacking fault kernel $\phi(v, w)$ on $[0, 2\pi)^2$. -/
def grapheneGSFEKernel (c₀ c₁ c₂ c₃ : ℝ) (vw : Fin 2 → ℝ) : ℝ :=
  let v := vw 0; let w := vw 1
  c₀ + c₁ * (Real.cos v + Real.cos w + Real.cos (v + w)) +
    c₂ * (Real.cos (v + 2 * w) + Real.cos (v - w) + Real.cos (2 * v + w)) +
    c₃ * (Real.cos (2 * v) + Real.cos (2 * w) + Real.cos (2 * v + 2 * w))

/-- Definitional unfolding of `grapheneGSFEKernel`. -/
theorem grapheneGSFEKernel_def (c₀ c₁ c₂ c₃ : ℝ) (vw : Fin 2 → ℝ) :
    grapheneGSFEKernel c₀ c₁ c₂ c₃ vw =
      c₀ + c₁ * (Real.cos (vw 0) + Real.cos (vw 1) + Real.cos (vw 0 + vw 1)) +
        c₂ * (Real.cos (vw 0 + 2 * vw 1) + Real.cos (vw 0 - vw 1) + Real.cos (2 * vw 0 + vw 1)) +
        c₃ * (Real.cos (2 * vw 0) + Real.cos (2 * vw 1) + Real.cos (2 * vw 0 + 2 * vw 1)) := by
  rfl

/-- $2\pi\mathbb{Z}^2$-periodicity of `grapheneGSFEKernel`. -/
theorem grapheneGSFEKernel_periodic (c₀ c₁ c₂ c₃ : ℝ) (vw : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    grapheneGSFEKernel c₀ c₁ c₂ c₃ (fun i ↦ vw i + (n i : ℝ) * (2 * Real.pi)) =
      grapheneGSFEKernel c₀ c₁ c₂ c₃ vw := by
  rw [grapheneGSFEKernel_def, grapheneGSFEKernel_def,
    show vw 0 + (n 0 : ℝ) * (2 * Real.pi) + (vw 1 + (n 1 : ℝ) * (2 * Real.pi)) =
      (vw 0 + vw 1) + ((n 0 + n 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show vw 0 + (n 0 : ℝ) * (2 * Real.pi) + 2 * (vw 1 + (n 1 : ℝ) * (2 * Real.pi)) =
      (vw 0 + 2 * vw 1) + ((n 0 + 2 * n 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show vw 0 + (n 0 : ℝ) * (2 * Real.pi) - (vw 1 + (n 1 : ℝ) * (2 * Real.pi)) =
      (vw 0 - vw 1) + ((n 0 - n 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * (vw 0 + (n 0 : ℝ) * (2 * Real.pi)) + (vw 1 + (n 1 : ℝ) * (2 * Real.pi)) =
      (2 * vw 0 + vw 1) + ((2 * n 0 + n 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * (vw 0 + (n 0 : ℝ) * (2 * Real.pi)) + 2 * (vw 1 + (n 1 : ℝ) * (2 * Real.pi)) =
      (2 * vw 0 + 2 * vw 1) + ((2 * n 0 + 2 * n 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * (vw 0 + (n 0 : ℝ) * (2 * Real.pi)) =
      2 * vw 0 + ((2 * n 0 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 2 * (vw 1 + (n 1 : ℝ) * (2 * Real.pi)) =
      2 * vw 1 + ((2 * n 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  simp only [Real.cos_add_int_mul_two_pi]

/-- Smoothness (`ContDiff ℝ ⊤`) of `grapheneGSFEKernel`. -/
theorem contDiff_grapheneGSFEKernel (c₀ c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ ⊤ (grapheneGSFEKernel c₀ c₁ c₂ c₃) := by
  have hv : ContDiff ℝ ⊤ (fun vw : Fin 2 → ℝ ↦ vw 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hw : ContDiff ℝ ⊤ (fun vw : Fin 2 → ℝ ↦ vw 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  unfold grapheneGSFEKernel; fun_prop

/-- Inversion symmetry $\phi(-v, -w) = \phi(v, w)$ of `grapheneGSFEKernel`. -/
theorem grapheneGSFEKernel_neg (c₀ c₁ c₂ c₃ : ℝ) (vw : Fin 2 → ℝ) :
    grapheneGSFEKernel c₀ c₁ c₂ c₃ (-vw) = grapheneGSFEKernel c₀ c₁ c₂ c₃ vw := by
  rw [grapheneGSFEKernel_def, grapheneGSFEKernel_def]; simp only [Pi.neg_apply]
  rw [show -vw 0 + -vw 1 = -(vw 0 + vw 1) by ring,
    show -vw 0 + 2 * -vw 1 = -(vw 0 + 2 * vw 1) by ring,
    show -vw 0 - -vw 1 = -(vw 0 - vw 1) by ring,
    show 2 * -vw 0 + -vw 1 = -(2 * vw 0 + vw 1) by ring,
    show 2 * -vw 0 + 2 * -vw 1 = -(2 * vw 0 + 2 * vw 1) by ring,
    show 2 * -vw 0 = -(2 * vw 0) by ring, show 2 * -vw 1 = -(2 * vw 1) by ring]
  simp only [Real.cos_neg]

/-- Coordinate-swap symmetry $\phi(w, v) = \phi(v, w)$ of `grapheneGSFEKernel`. -/
theorem grapheneGSFEKernel_swap (c₀ c₁ c₂ c₃ : ℝ) (vw : Fin 2 → ℝ) :
    grapheneGSFEKernel c₀ c₁ c₂ c₃ ![vw 1, vw 0] = grapheneGSFEKernel c₀ c₁ c₂ c₃ vw := by
  rw [grapheneGSFEKernel_def, grapheneGSFEKernel_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show vw 1 + vw 0 = vw 0 + vw 1 by ring, show vw 1 + 2 * vw 0 = 2 * vw 0 + vw 1 by ring,
    show 2 * vw 1 + vw 0 = vw 0 + 2 * vw 1 by ring,
    show 2 * vw 1 + 2 * vw 0 = 2 * vw 0 + 2 * vw 1 by ring,
    show vw 1 - vw 0 = -(vw 0 - vw 1) by ring, Real.cos_neg]; ring

/-- Layer generalized stacking fault potential
$\Phi_B(\boldsymbol{\gamma}) = \phi(2\pi B^{-1} \boldsymbol{\gamma})$. -/
def grapheneLayerGSFE (B : Matrix (Fin 2) (Fin 2) ℝ) (c₀ c₁ c₂ c₃ : ℝ) (γ : Fin 2 → ℝ) : ℝ :=
  grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • B⁻¹.mulVec γ)

/-- Definitional unfolding of `grapheneLayerGSFE`. -/
theorem grapheneLayerGSFE_def (B : Matrix (Fin 2) (Fin 2) ℝ) (c₀ c₁ c₂ c₃ : ℝ) (γ : Fin 2 → ℝ) :
    grapheneLayerGSFE B c₀ c₁ c₂ c₃ γ =
      grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • B⁻¹.mulVec γ) := by rfl

/-- Bravais lattice periodicity of `grapheneLayerGSFE B` with respect to $B\mathbb{Z}^2$
when $\det B \neq 0$. -/
theorem isLatticePeriodic_grapheneLayerGSFE {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) :
    IsLatticePeriodic B (grapheneLayerGSFE B c₀ c₁ c₂ c₃) := by
  rw [isLatticePeriodic_iff_int]; intro x n
  rw [grapheneLayerGSFE_def, grapheneLayerGSFE_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec,
    show ((2 * Real.pi) • (B⁻¹.mulVec x + fun i ↦ (n i : ℝ))) =
      fun i ↦ ((2 * Real.pi) • B⁻¹.mulVec x) i + (n i : ℝ) * (2 * Real.pi) by
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring,
    grapheneGSFEKernel_periodic]

/-- Exact unrelaxed interlayer GSFE symmetry:
$\Phi_1(\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x})) =
\Phi_2(\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x}))$. -/
theorem grapheneLayerGSFE_disregistry_symm {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) (x : Fin 2 → ℝ) :
    grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃ (disregistryLin12 A₁ A₂ x) =
      grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃ (disregistryLin21 A₁ A₂ x) := by
  rw [grapheneLayerGSFE_def, grapheneLayerGSFE_def, disregistryLin12_apply, disregistryLin21_apply,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr h₂), Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), Matrix.one_mul,
    show A₂⁻¹ - A₁⁻¹ = -(A₁⁻¹ - A₂⁻¹) by abel, Matrix.neg_mulVec, smul_neg,
    grapheneGSFEKernel_neg]

end NumericalGSFE

/-! ### 4. Exact 2D DFT Nodal Interpolation, Bravais Periodicity & Uniform Quadrature -/

section SpectralInterpolation

/-- Uniform grid coordinate $(\xi_1 / N, \xi_2 / N) \in [0, 1)^2$ for
$\xi \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N$. -/
def gridNode (N : ℕ) (ξ : Fin N × Fin N) : Fin 2 → ℝ :=
  ![(ξ.1 : ℝ) / (N : ℝ), (ξ.2 : ℝ) / (N : ℝ)]

/-- Definitional unfolding of `gridNode`. -/
theorem gridNode_def (N : ℕ) (ξ : Fin N × Fin N) :
    gridNode N ξ = ![(ξ.1 : ℝ) / (N : ℝ), (ξ.2 : ℝ) / (N : ℝ)] := by rfl

/-- Two-dimensional discrete Fourier coefficient $\hat{u}_{\mathbf{k}}$ on the uniform
$N \times N$ grid. -/
def dftCoeff2D (N : ℕ) (u : Fin N × Fin N → ℂ) (k : Fin N × Fin N) : ℂ :=
  ((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : Fin N × Fin N, u ξ *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((k.1 : ℝ) * (ξ.1 : ℝ) + (k.2 : ℝ) * (ξ.2 : ℝ)) / (N : ℝ)))

/-- Definitional unfolding of `dftCoeff2D`. -/
theorem dftCoeff2D_def (N : ℕ) (u : Fin N × Fin N → ℂ) (k : Fin N × Fin N) :
    dftCoeff2D N u k = ((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : Fin N × Fin N, u ξ *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((k.1 : ℝ) * (ξ.1 : ℝ) + (k.2 : ℝ) * (ξ.2 : ℝ)) / (N : ℝ))) := by rfl

/-- Two-dimensional trigonometric Fourier interpolant $u^N(\mathbf{x})$ over the moiré cell. -/
def fourierInterp2D (A_M : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (u : Fin N × Fin N → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ∑ k : Fin N × Fin N, dftCoeff2D N u k * Complex.exp (2 * Real.pi * Complex.I *
    ((k.1 : ℝ) * A_M⁻¹.mulVec x 0 + (k.2 : ℝ) * A_M⁻¹.mulVec x 1))

/-- Definitional unfolding of `fourierInterp2D`. -/
theorem fourierInterp2D_def (A_M : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (u : Fin N × Fin N → ℂ) (x : Fin 2 → ℝ) :
    fourierInterp2D A_M N u x = ∑ k : Fin N × Fin N, dftCoeff2D N u k *
      Complex.exp (2 * Real.pi * Complex.I *
        ((k.1 : ℝ) * A_M⁻¹.mulVec x 0 + (k.2 : ℝ) * A_M⁻¹.mulVec x 1)) := by rfl

private def rootOfUnity (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) / (N : ℝ))

private lemma rootOfUnity_add (N : ℕ) (m n : ℤ) :
    rootOfUnity N (m + n) = rootOfUnity N m * rootOfUnity N n := by
  dsimp only [rootOfUnity]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma rootOfUnity_mul_nat (N : ℕ) (m : ℤ) (j : ℕ) :
    rootOfUnity N (m * (j : ℤ)) = (rootOfUnity N m) ^ j := by
  induction j with
  | zero => simp [rootOfUnity]
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, rootOfUnity_add, ih, pow_succ]

private lemma geom_sum_mul_sub_one (ζ : ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = ζ ^ N - 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma sum_rootOfUnity_fin {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm_lo : -(N : ℤ) < m) (hm_hi : m < (N : ℤ)) :
    ∑ j : Fin N, rootOfUnity N (m * (j : ℤ)) = if m = 0 then (N : ℂ) else 0 := by
  split_ifs with hm0
  · simp [hm0, rootOfUnity]
  · let ζ : ℂ := rootOfUnity N m
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hζN : ζ ^ N = 1 := by
      dsimp only [ζ]; rw [← rootOfUnity_mul_nat, rootOfUnity]
      rw [show 2 * Real.pi * Complex.I * ((m * (N : ℤ) : ℤ) : ℝ) / (N : ℝ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn' : 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by simpa using hn
      have hmul : 2 * Real.pi * Complex.I * (m : ℂ) =
          (2 * Real.pi * Complex.I) * ((n : ℂ) * (N : ℂ)) := by
        calc 2 * Real.pi * Complex.I * (m : ℂ)
            = (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hNne]
          _ = (2 * Real.pi * Complex.I) * ((n : ℂ) * (N : ℂ)) := by rw [hn']; ring
      have hmn_c : ((m : ℤ) : ℂ) = ((n * (N : ℤ) : ℤ) : ℂ) := by
        push_cast; exact mul_left_cancel₀ hpi hmul
      have hmn : m = n * (N : ℤ) := Int.cast_injective hmn_c
      have hn0 : n = 0 := by nlinarith
      exact hm0 (by simp [hmn, hn0])
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ rootOfUnity N (m * (j : ℤ))),
      Finset.sum_congr rfl fun j _ ↦ rootOfUnity_mul_nat N m j]
    have hgeom := geom_sum_mul_sub_one ζ N
    rw [hζN, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Exact nodal interpolation $u^N(A_{\mathcal{M}} (\xi_1/N, \xi_2/N)) = u(\xi)$ at every
uniform grid node $\xi \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N$. -/
theorem fourierInterp2D_gridNode {A_M : Matrix (Fin 2) (Fin 2) ℝ} (hM : A_M.det ≠ 0)
    {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N → ℂ) (η : Fin N × Fin N) :
    fourierInterp2D A_M N u (A_M.mulVec (gridNode N η)) = u η := by
  rw [fourierInterp2D_def]
  have hinv : A_M⁻¹.mulVec (A_M.mulVec (gridNode N η)) = gridNode N η := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A_M (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec]
  have hg0 : gridNode N η 0 = (η.1 : ℝ) / (N : ℝ) := rfl
  have hg1 : gridNode N η 1 = (η.2 : ℝ) / (N : ℝ) := rfl
  simp_rw [hinv, hg0, hg1, dftCoeff2D_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  trans ∑ ξ : Fin N × Fin N, if ξ = η then u η else 0
  · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    trans ∑ k : Fin N × Fin N, (((1 : ℂ) / (N : ℂ) ^ 2) * u ξ) *
        (rootOfUnity N (((η.1 : ℤ) - (ξ.1 : ℤ)) * (k.1 : ℤ)) *
         rootOfUnity N (((η.2 : ℤ) - (ξ.2 : ℤ)) * (k.2 : ℤ)))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← rootOfUnity_add]; dsimp only [rootOfUnity]
      rw [mul_assoc ((1 : ℂ) / (N : ℂ) ^ 2), mul_assoc (u ξ), ← mul_assoc ((1 : ℂ) / (N : ℂ) ^ 2),
        ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_rootOfUnity_fin hN (by omega) (by omega),
        sum_rootOfUnity_fin hN (by omega) (by omega)]
      by_cases h1 : (η.1 : ℤ) - (ξ.1 : ℤ) = 0 <;> by_cases h2 : (η.2 : ℤ) - (ξ.2 : ℤ) = 0
      · have hξ : ξ = η := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        simp only [hξ, sub_self, ↓reduceIte]; field_simp [hN_ne]
      · have hξ : ξ ≠ η := fun h ↦ h2 (by simp [h]); simp [h1, h2, hξ]
      · have hξ : ξ ≠ η := fun h ↦ h1 (by simp [h]); simp [h1, h2, hξ]
      · have hξ : ξ ≠ η := fun h ↦ h1 (by simp [h]); simp [h1, h2, hξ]
  · simp

/-- Bravais lattice periodicity of `fourierInterp2D A_M N u` with respect to
$\mathcal{R}_{\mathcal{M}} = A_{\mathcal{M}}\mathbb{Z}^2$ when $\det A_{\mathcal{M}} \neq 0$. -/
theorem isLatticePeriodic_fourierInterp2D {A_M : Matrix (Fin 2) (Fin 2) ℝ} (hM : A_M.det ≠ 0)
    (N : ℕ) (u : Fin N × Fin N → ℂ) :
    IsLatticePeriodic A_M (fourierInterp2D A_M N u) := by
  rw [isLatticePeriodic_iff_int]; intro x n
  rw [fourierInterp2D_def, fourierInterp2D_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [show A_M⁻¹.mulVec (x + A_M.mulVec (fun i ↦ (n i : ℝ))) =
      A_M⁻¹.mulVec x + fun i ↦ (n i : ℝ) by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A_M (isUnit_iff_ne_zero.mpr hM), Matrix.one_mulVec],
    Pi.add_apply, Pi.add_apply]
  let m : ℤ := (k.1 : ℤ) * n 0 + (k.2 : ℤ) * n 1
  have harg : 2 * (Real.pi : ℂ) * Complex.I *
      ((k.1 : ℂ) * ((A_M⁻¹.mulVec x 0 : ℂ) + (n 0 : ℂ)) +
       (k.2 : ℂ) * ((A_M⁻¹.mulVec x 1 : ℂ) + (n 1 : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I *
        ((k.1 : ℂ) * (A_M⁻¹.mulVec x 0 : ℂ) + (k.2 : ℂ) * (A_M⁻¹.mulVec x 1 : ℂ)) +
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by dsimp only [m]; push_cast; ring
  push_cast; rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Uniform $N \times N$ quadrature rule approximating the interlayer misfit energy on the
moiré grid. -/
def discreteMisfitQuadrature (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) : ℝ :=
  (2 * (N : ℝ) ^ 2)⁻¹ * ∑ ξ : Fin N × Fin N,
    (grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ + A₂⁻¹.mulVec (v ξ))) +
     grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ + A₁⁻¹.mulVec (v ξ))))

/-- Definitional unfolding of `discreteMisfitQuadrature`. -/
theorem discreteMisfitQuadrature_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) :
    discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N v =
      (2 * (N : ℝ) ^ 2)⁻¹ * ∑ ξ : Fin N × Fin N,
        (grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ + A₂⁻¹.mulVec (v ξ))) +
         grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ + A₁⁻¹.mulVec (v ξ)))) := by
  rfl

/-- At zero nodal displacement, `discreteMisfitQuadrature` reduces to the uniform grid average of
`grapheneGSFEKernel`. -/
theorem discreteMisfitQuadrature_zero (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) :
    discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N 0 =
      ((N : ℝ) ^ 2)⁻¹ *
        ∑ ξ : Fin N × Fin N, grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • gridNode N ξ) := by
  rw [discreteMisfitQuadrature_def]
  simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, ← two_mul, ← Finset.mul_sum, mul_inv_rev]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp [two_ne_zero]

/-- Exact continuum-at-grid-nodes interlayer GSFE identity on the uniform moiré grid:
evaluating $\Phi_1(\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(A_{\mathcal{M}}\boldsymbol{\xi}) +
\mathbf{v}) + \Phi_2(\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(A_{\mathcal{M}}\boldsymbol{\xi}) -
\mathbf{v})$ yields $\phi(2\pi(\boldsymbol{\xi} - A_2^{-1}\mathbf{v})) +
\phi(2\pi(\boldsymbol{\xi} - A_1^{-1}\mathbf{v}))$. -/
theorem grapheneLayerGSFE_moireGridNode_add_eq {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (ξ : Fin N × Fin N) (v : Fin 2 → ℝ) :
    grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃
        (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v) +
      grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃
        (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v) =
      grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ - A₂⁻¹.mulVec v)) +
        grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ - A₁⁻¹.mulVec v)) := by
  have hb12 : A₂⁻¹.mulVec
      (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v) =
      -(gridNode N ξ - A₂⁻¹.mulVec v) := by
    rw [disregistryLin12_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc, one_sub_mul_inv_mul_moireMatrix A₁ A₂ h₂ hM, Matrix.mul_neg,
      Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr h₂), Matrix.neg_mulVec, Matrix.one_mulVec]
    abel
  have hb21 : A₁⁻¹.mulVec
      (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v) =
      gridNode N ξ - A₁⁻¹.mulVec v := by
    rw [disregistryLin21_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc, one_sub_mul_inv_mul_moireMatrix' A₁ A₂ h₁ hM,
      Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr h₁), Matrix.one_mulVec]
  rw [grapheneLayerGSFE_def, grapheneLayerGSFE_def, hb12, hb21, smul_neg, grapheneGSFEKernel_neg]

/-- Evaluating `discreteMisfitQuadrature` at $-\mathbf{v}$ equals the uniform Riemann-sum average
of the continuum relaxed interlayer GSFE integrand over the moiré grid nodes. -/
theorem discreteMisfitQuadrature_neg_eq_sum_layerGSFE {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) :
    discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N (-v) =
      (2 * (N : ℝ) ^ 2)⁻¹ *
        ∑ ξ : Fin N × Fin N,
          (grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃
            (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v ξ) +
           grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃
            (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v ξ)) := by
  rw [discreteMisfitQuadrature_def]
  congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [grapheneLayerGSFE_moireGridNode_add_eq h₁ h₂ hM c₀ c₁ c₂ c₃ N ξ (v ξ),
    Pi.neg_apply, Matrix.mulVec_neg, Matrix.mulVec_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Sign-repaired uniform $N \times N$ quadrature rule approximating the cell-averaged interlayer
misfit energy on the moiré grid (`Revision.tex:825--828` repaired to match
`Revision.tex:287--289`):
$\frac{1}{2N^2}\sum_{\boldsymbol{\xi}\in\mathcal{G}_N}
[\phi(2\pi(\boldsymbol{\xi} - A_2^{-1}\mathbf{v}(\boldsymbol{\xi}))) +
\phi(2\pi(\boldsymbol{\xi} - A_1^{-1}\mathbf{v}(\boldsymbol{\xi})))]$. -/
def discreteMisfitQuadratureRepaired (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) : ℝ :=
  (2 * (N : ℝ) ^ 2)⁻¹ * ∑ ξ : Fin N × Fin N,
    (grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ - A₂⁻¹.mulVec (v ξ))) +
     grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • (gridNode N ξ - A₁⁻¹.mulVec (v ξ))))

/-- Definitional unfolding of `discreteMisfitQuadratureRepaired`. -/
theorem discreteMisfitQuadratureRepaired_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) :
    discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N v =
      (2 * (N : ℝ) ^ 2)⁻¹ * ∑ ξ : Fin N × Fin N,
        (grapheneGSFEKernel c₀ c₁ c₂ c₃
          ((2 * Real.pi) • (gridNode N ξ - A₂⁻¹.mulVec (v ξ))) +
         grapheneGSFEKernel c₀ c₁ c₂ c₃
          ((2 * Real.pi) • (gridNode N ξ - A₁⁻¹.mulVec (v ξ)))) := by
  rfl

/-- At zero nodal displacement, `discreteMisfitQuadratureRepaired` reduces to the uniform grid
average of `grapheneGSFEKernel`. -/
theorem discreteMisfitQuadratureRepaired_zero (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) :
    discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N 0 =
      ((N : ℝ) ^ 2)⁻¹ *
        ∑ ξ : Fin N × Fin N, grapheneGSFEKernel c₀ c₁ c₂ c₃ ((2 * Real.pi) • gridNode N ξ) := by
  rw [discreteMisfitQuadratureRepaired_def]
  simp only [Pi.zero_apply, Matrix.mulVec_zero, sub_zero, ← two_mul, ← Finset.mul_sum,
    mul_inv_rev]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp [two_ne_zero]

/-- The sign-repaired uniform quadrature `discreteMisfitQuadratureRepaired` at $+\mathbf{v}$
equals the cell-averaged Riemann sum
$\frac{1}{|\Gamma_{\mathcal{M}}|}\mathcal{E}_{\mathrm{inter}}^N[\mathbf{v}]$ of the continuum
relaxed interlayer GSFE integrand over the moiré grid nodes. -/
theorem discreteMisfitQuadratureRepaired_eq_sum_layerGSFE {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) :
    discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N v =
      (2 * (N : ℝ) ^ 2)⁻¹ *
        ∑ ξ : Fin N × Fin N,
          (grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃
            (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v ξ) +
           grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃
            (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v ξ)) := by
  rw [discreteMisfitQuadratureRepaired_def]
  congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [grapheneLayerGSFE_moireGridNode_add_eq h₁ h₂ hM c₀ c₁ c₂ c₃ N ξ (v ξ)]

/-- Cell-area relation for the sign-repaired uniform quadrature: multiplying
`discreteMisfitQuadratureRepaired` by $|\Gamma_{\mathcal{M}}| = |\det A_{\mathcal{M}}|$ recovers
the unnormalized Riemann-sum approximation to $\mathcal{E}_{\mathrm{inter}}[\mathbf{v}]$ of
Eq. `(eq:misfitEnergy)`, noting that `Revision.tex:825--828` computes the cell-averaged Riemann
sum $\frac{1}{|\Gamma_{\mathcal{M}}|}\mathcal{E}_{\mathrm{inter}}$. -/
theorem abs_det_moireMatrix_mul_discreteMisfitQuadratureRepaired
    {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    (c₀ c₁ c₂ c₃ : ℝ) (N : ℕ) (v : Fin N × Fin N → Fin 2 → ℝ) :
    |(moireMatrix A₁ A₂).det| * discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N v =
      (|(moireMatrix A₁ A₂).det| / (2 * (N : ℝ) ^ 2)) *
        ∑ ξ : Fin N × Fin N,
          (grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃
            (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v ξ) +
           grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃
            (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v ξ)) := by
  rw [discreteMisfitQuadratureRepaired_eq_sum_layerGSFE h₁ h₂ hM, ← mul_assoc, div_eq_mul_inv]

private lemma inv_twistedLayer1_mul_twistedLayer2_graphene_pi_div_three :
    let A := grapheneNumericalBasis 1
    let θ : ℝ := Real.pi / 3
    (twistedLayer1 A θ)⁻¹ * twistedLayer2 A θ = !![0, -1; 1, 1] := by
  intro A θ
  have hA : A.det ≠ 0 := det_grapheneNumericalBasis_ne_zero one_ne_zero
  have hinv1 : (twistedLayer1 A θ)⁻¹ = A⁻¹ * rot2D (θ / 2) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [twistedLayer1_def, mul_assoc, ← mul_assoc A A⁻¹,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul,
      ← rot2D_add, show -θ / 2 + θ / 2 = 0 by ring, rot2D_zero]
  rw [hinv1, twistedLayer2_def, mul_assoc, ← mul_assoc (rot2D (θ / 2)) (rot2D (θ / 2)) A,
    ← rot2D_add, add_halves]
  have hrot : rot2D θ = !![1 / 2, -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [θ]
  rw [inv_grapheneNumericalBasis one_ne_zero, hrot]
  dsimp only [A]
  rw [grapheneNumericalBasis_def]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero h3 one_ne_zero), one_smul]
  have hrotA : !![1 / 2, -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, 1 / 2] *
      !![Real.sqrt 3 / 2, Real.sqrt 3 / 2; -1 / 2, 1 / 2] =
      !![Real.sqrt 3 / 2, 0; 1 / 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · ring
    · ring
    · rw [show (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) + (1 / 2) * (-1 / 2) =
        (Real.sqrt 3 ^ 2 - 1) / 4 by ring, hsq3]; norm_num
    · rw [show (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) + (1 / 2) * (1 / 2) =
        (Real.sqrt 3 ^ 2 + 1) / 4 by ring, hsq3]; norm_num
  rw [hrotA]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    (field_simp [h3]; ring)

/-- Concrete twisted bilayer graphene counterexample to the printed `+` signs in the §5.1
uniform misfit quadrature (`Revision.tex:825--828` vs. `Revision.tex:287--289`,
`arXiv:2211.12274v1`): using `grapheneNumericalBasis 1`, twist angle $\theta = \pi / 3$,
Table 1 GSFE parameters ($c_0 = 7.076$, $c_1 = 4.064$, $c_2 = -0.374$, $c_3 = -0.095$),
$N = 4$, and nodal displacement
$\mathbf{v}(\boldsymbol{\xi}) = \mathbf{1}_{\boldsymbol{\xi}=(1,0)}\, A_2 (1/4, 0)^T$, the printed
quadrature `discreteMisfitQuadrature` differs strictly from both `discreteMisfitQuadratureRepaired`
and the continuum grid-node average. -/
theorem discreteMisfitQuadrature_printed_sign_counterexample :
    let A := grapheneNumericalBasis 1
    let θ : ℝ := Real.pi / 3
    let A₁ := twistedLayer1 A θ
    let A₂ := twistedLayer2 A θ
    let c₀ : ℝ := 7.076
    let c₁ : ℝ := 4.064
    let c₂ : ℝ := -0.374
    let c₃ : ℝ := -0.095
    let N : ℕ := 4
    let v : Fin N × Fin N → Fin 2 → ℝ :=
      fun ξ ↦ if ξ = (1, 0) then A₂.mulVec ![1 / 4, 0] else 0
    A₁.det ≠ 0 ∧ A₂.det ≠ 0 ∧ (A₁⁻¹ - A₂⁻¹).det ≠ 0 ∧
      discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N v ≠
        discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N v ∧
      discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N v ≠
        (2 * (N : ℝ) ^ 2)⁻¹ *
          ∑ ξ : Fin N × Fin N,
            (grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃
              (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v ξ) +
             grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃
              (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v ξ)) := by
  intro A θ A₁ A₂ c₀ c₁ c₂ c₃ N v
  have hA : A.det ≠ 0 := det_grapheneNumericalBasis_ne_zero one_ne_zero
  have hA₁ : A₁.det ≠ 0 := by dsimp only [A₁]; rw [det_twistedLayer1]; exact hA
  have hA₂ : A₂.det ≠ 0 := by dsimp only [A₂]; rw [det_twistedLayer2]; exact hA
  have hsin_half : Real.sin (θ / 2) = 1 / 2 := by
    rw [show θ / 2 = Real.pi / 6 by dsimp only [θ]; ring, Real.sin_pi_div_six]
  have hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0 := by
    dsimp only [A₁, A₂]
    rw [twistedLayer1_inv_sub_twistedLayer2_inv A hA θ, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, rotNegHalfPi_def, det_rot2D,
      mul_one, hsin_half, show ((-2 * (1 / 2 : ℝ)) ^ 2 : ℝ) = 1 by norm_num, one_mul]
    exact inv_ne_zero hA
  have hv2 : A₂⁻¹.mulVec (v (1, 0)) = ![1 / 4, 0] := by
    simp only [v, ↓reduceIte, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr hA₂), Matrix.one_mulVec]
  have hv1 : A₁⁻¹.mulVec (v (1, 0)) = ![0, 1 / 4] := by
    simp only [v, ↓reduceIte, Matrix.mulVec_mulVec]
    rw [show A₁⁻¹ * A₂ = !![0, -1; 1, 1] from
      inv_twistedLayer1_mul_twistedLayer2_graphene_pi_div_three]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have harg_p2 : (2 * Real.pi) • (gridNode N (1, 0) + A₂⁻¹.mulVec (v (1, 0))) = ![Real.pi, 0] :=
    by rw [hv2, gridNode_def]; ext i; fin_cases i <;> simp [N]; ring
  have harg_p1 :
      (2 * Real.pi) • (gridNode N (1, 0) + A₁⁻¹.mulVec (v (1, 0))) =
        ![Real.pi / 2, Real.pi / 2] := by
    rw [hv1, gridNode_def]; ext i; fin_cases i <;> simp [N] <;> ring
  have harg_m2 : (2 * Real.pi) • (gridNode N (1, 0) - A₂⁻¹.mulVec (v (1, 0))) = ![0, 0] := by
    rw [hv2, gridNode_def]; ext i; fin_cases i <;> simp [N]
  have harg_m1 :
      (2 * Real.pi) • (gridNode N (1, 0) - A₁⁻¹.mulVec (v (1, 0))) =
        ![Real.pi / 2, -(Real.pi / 2)] := by
    rw [hv1, gridNode_def]; ext i; fin_cases i <;> simp [N] <;> ring
  have hφ_p2 : grapheneGSFEKernel c₀ c₁ c₂ c₃ ![Real.pi, 0] = c₀ - c₁ - c₂ + 3 * c₃ := by
    rw [grapheneGSFEKernel_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero, mul_zero,
      Real.cos_pi, Real.cos_zero, Real.cos_two_pi]; ring
  have hφ_p1 : grapheneGSFEKernel c₀ c₁ c₂ c₃ ![Real.pi / 2, Real.pi / 2] = c₀ - c₁ + c₂ - c₃ := by
    rw [grapheneGSFEKernel_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_halves, sub_self,
      show Real.pi / 2 + 2 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      show 2 * (Real.pi / 2) + Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      show 2 * (Real.pi / 2) = Real.pi by ring, show Real.pi + Real.pi = 2 * Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, Real.cos_pi, Real.cos_zero, Real.cos_two_pi]; ring
  have hφ_m2 : grapheneGSFEKernel c₀ c₁ c₂ c₃ ![0, 0] = c₀ + 3 * c₁ + 3 * c₂ + 3 * c₃ := by
    rw [grapheneGSFEKernel_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero, mul_zero,
      Real.cos_zero]; ring
  have hφ_m1 :
      grapheneGSFEKernel c₀ c₁ c₂ c₃ ![Real.pi / 2, -(Real.pi / 2)] = c₀ + c₁ - c₂ - c₃ := by
    rw [grapheneGSFEKernel_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.pi / 2 + -(Real.pi / 2) = 0 by ring,
      show Real.pi / 2 + 2 * -(Real.pi / 2) = -(Real.pi / 2) by ring,
      show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring,
      show 2 * (Real.pi / 2) + -(Real.pi / 2) = Real.pi / 2 by ring,
      show 2 * (Real.pi / 2) = Real.pi by ring, show 2 * -(Real.pi / 2) = -Real.pi by ring,
      show Real.pi + -Real.pi = 0 by ring]
    simp only [Real.cos_neg, Real.cos_pi_div_two, Real.cos_zero, Real.cos_pi]; ring
  have hdiff :
      discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N v -
        discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N v =
      (2 * (N : ℝ) ^ 2)⁻¹ * (-6 * c₁ - 2 * c₂) := by
    rw [discreteMisfitQuadrature_def, discreteMisfitQuadratureRepaired_def, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; rw [Finset.sum_eq_single (1, 0)]
    · rw [harg_p2, harg_p1, harg_m2, harg_m1, hφ_p2, hφ_p1, hφ_m2, hφ_m1]; ring
    · intro ξ _ hξ
      simp only [v, hξ, ↓reduceIte, Matrix.mulVec_zero, add_zero, sub_zero, sub_self]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hne_rep : discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N v ≠
      discreteMisfitQuadratureRepaired A₁ A₂ c₀ c₁ c₂ c₃ N v := by
    intro heq; rw [heq, sub_self] at hdiff; dsimp only [N, c₁, c₂] at hdiff; norm_num at hdiff
  have hne_sum :
      discreteMisfitQuadrature A₁ A₂ c₀ c₁ c₂ c₃ N v ≠
        (2 * (N : ℝ) ^ 2)⁻¹ *
          ∑ ξ : Fin N × Fin N,
            (grapheneLayerGSFE A₂ c₀ c₁ c₂ c₃
              (disregistryLin12 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) + v ξ) +
             grapheneLayerGSFE A₁ c₀ c₁ c₂ c₃
              (disregistryLin21 A₁ A₂ ((moireMatrix A₁ A₂).mulVec (gridNode N ξ)) - v ξ)) := by
    rw [← discreteMisfitQuadratureRepaired_eq_sum_layerGSFE hA₁ hA₂ hM]; exact hne_rep
  exact ⟨hA₁, hA₂, hM, hne_rep, hne_sum⟩

end SpectralInterpolation

end Papers.arxiv_2211_12274

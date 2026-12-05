/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.MaxwellFictitiousWave
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.NormalConjugateGradient
public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Regularized Adjoint Source Estimation and Basis-Function Expansion

This module formalizes Subsections 3.2–3.4 (`\label{eq:leastsquareadjsrc}`–`\label{eq:fact}`) of
Pengliang Yang's *3D fictitious wave domain CSEM inversion by adjoint source estimation*
(`arXiv:2211.16665`), bridging the discrete fictitious-wave DTFT inverse problem directly to
`ContinuousLinearMap.tikhonovOp`, `ContinuousLinearMap.normalCGIter`,
`ContinuousLinearMap.tendsto_tikhonovOp_apply`, `ContinuousLinearMap.moorePenrose`, and
`Matrix.pinv`.

## Main declarations

* Discrete fictitious-wave DTFT operator and underdetermination (`\label{eq:leastsquareadjsrc}`):
  `dampedDTFTMatrix`, `dampedDTFTRealVec`, `adjointSourceMisfit`,
  `adjointSourceMisfit_eq_real_imag_sum`, `adjointSourceMisfit_eq_tikhonovQuadObjective`,
  `exists_nonzero_ker_dampedDTFTMatrix`.
* Variational minimization and CGNR termination (lines 275–281, 317–318): `adjointSourceOpt`,
  `existsUnique_isMinOn_adjointSourceMisfit`, `posDef_dampedNormalMatrix`,
  `cgnrAugmentedMatrix`, `exists_normalCGIter_adjointSourceOpt`.
* Damped normal inverse vs Moore–Penrose pseudoinverse and basis functions (`\label{eq:mpinv}`,
  `\label{eq:basis}`): `dampedNormalInverse`, `dampedNormalInverse_mulVec_eq_tikhonovOp`,
  `adjointBasisFun`, `adjointSourceOpt_eq_basis_expansion`,
  `tendsto_dampedNormalInverse_mulVec_pinv`, `erratum_mpinv_damped_ne_pinv`.
* Green's function superposition, DFT orthogonality vs damped non-orthogonality, and failure of
  inverse Laplace/DTFT formula (`\label{eq:conjadj}`, `\label{eq:sirgue1}`, `\label{eq:fact}`):
  `greenAdjointSuperposition`, `dftMode_inner_eq`, `dampedMode_inner_pos_of_eq`,
  `dampedMode_inner_ne_zero_witness`, `not_integrableOn_invDTFT_const`,
  `exists_ne_invDTFT_finite`.

## Source correspondence

Corresponds to `CSEM_inversion.tex`:
* `\label{eq:leastsquareadjsrc}` & underdetermination (lines 237–281): `dampedDTFTMatrix`,
  `dampedDTFTRealVec`, `adjointSourceMisfit`, `adjointSourceMisfit_eq_real_imag_sum`,
  `adjointSourceMisfit_eq_tikhonovQuadObjective`, `exists_nonzero_ker_dampedDTFTMatrix`,
  `adjointSourceOpt`, `existsUnique_isMinOn_adjointSourceMisfit`,
  `exists_normalCGIter_adjointSourceOpt`.
* `\label{eq:mpinv}` & `\label{eq:basis}` (lines 284–323): `dampedNormalInverse`,
  `adjointBasisFun`, `adjointSourceOpt_eq_basis_expansion`,
  `tendsto_dampedNormalInverse_mulVec_pinv`, `erratum_mpinv_damped_ne_pinv`.
* `\label{eq:conjadj}`, `\label{eq:sirgue1}`, `\label{eq:fact}` (lines 343–371):
  `greenAdjointSuperposition`, `dftMode_inner_eq`, `dampedMode_inner_pos_of_eq`,
  `dampedMode_inner_ne_zero_witness`, `not_integrableOn_invDTFT_const`,
  `exists_ne_invDTFT_finite`.

## Formalization notes

* Lines 289–290 (`\label{eq:mpinv}`) identify
  $\mathbf{B}^+_\gamma = (\mathbf{B}^{\mathrm{T}}\mathbf{B} + \gamma \mathbf{I})^{-1}
  \mathbf{B}^{\mathrm{T}}$ with the Moore–Penrose pseudoinverse of $\mathbf{B}$. For $\gamma > 0$
  and any nonzero $\mathbf{B}$ (specifically an invertible $2 \times 2$ `dampedDTFTMatrix`),
  $\mathbf{B}\mathbf{B}^+_\gamma\mathbf{B} \ne \mathbf{B}$ (`erratum_mpinv_damped_ne_pinv`);
  $\mathbf{B}^+_\gamma$ converges to `Matrix.pinv` as $\gamma \to 0^+$
  (`tendsto_dampedNormalInverse_mulVec_pinv`).
-/

@[expose] public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology ContinuousLinearMap
open scoped Matrix ComplexConjugate InnerProductSpace

/-! ### Discrete Fictitious-Wave DTFT Matrix and Underdetermination -/

section DTFTMatrix

/-- Discrete fictitious-wave DTFT matrix $\mathbf{B} \in \mathbb{R}^{2 N_\omega \times N_t}$ from
`\label{eq:leastsquareadjsrc}` (rows `Sum.inl k` store cosine coefficients and rows `Sum.inr k`
store sine coefficients, with $t'_n = n \Delta t$). -/
noncomputable def dampedDTFTMatrix (dt ω₀ : ℝ) {N_ω : ℕ} (ωs : Fin N_ω → ℝ) (N_t : ℕ) :
    Matrix (Fin N_ω ⊕ Fin N_ω) (Fin N_t) ℝ :=
  Matrix.of fun r (n : Fin N_t) ↦
    let t : ℝ := (n : ℝ) * dt
    match r with
    | Sum.inl k =>
        Real.exp (-Real.sqrt (ωs k * ω₀) * t) * Real.cos (Real.sqrt (ωs k * ω₀) * t)
    | Sum.inr k =>
        Real.exp (-Real.sqrt (ωs k * ω₀) * t) * Real.sin (Real.sqrt (ωs k * ω₀) * t)

theorem dampedDTFTMatrix_def (dt ω₀ : ℝ) {N_ω : ℕ} (ωs : Fin N_ω → ℝ) (N_t : ℕ) :
    dampedDTFTMatrix dt ω₀ ωs N_t = Matrix.of fun r (n : Fin N_t) ↦
      let t : ℝ := (n : ℝ) * dt
      match r with
      | Sum.inl k =>
          Real.exp (-Real.sqrt (ωs k * ω₀) * t) * Real.cos (Real.sqrt (ωs k * ω₀) * t)
      | Sum.inr k =>
          Real.exp (-Real.sqrt (ωs k * ω₀) * t) * Real.sin (Real.sqrt (ωs k * ω₀) * t) := rfl

@[simp, grind =]
theorem dampedDTFTMatrix_inl (dt ω₀ : ℝ) {N_ω : ℕ} (ωs : Fin N_ω → ℝ) (N_t : ℕ)
    (k : Fin N_ω) (n : Fin N_t) :
    dampedDTFTMatrix dt ω₀ ωs N_t (Sum.inl k) n =
      Real.exp (-Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) *
        Real.cos (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) := rfl

@[simp, grind =]
theorem dampedDTFTMatrix_inr (dt ω₀ : ℝ) {N_ω : ℕ} (ωs : Fin N_ω → ℝ) (N_t : ℕ)
    (k : Fin N_ω) (n : Fin N_t) :
    dampedDTFTMatrix dt ω₀ ωs N_t (Sum.inr k) n =
      Real.exp (-Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) *
        Real.sin (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) := rfl

/-- Bounded Euclidean linear operator induced by `dampedDTFTMatrix`. -/
noncomputable def dampedDTFTOp (dt ω₀ : ℝ) {N_ω : ℕ} (ωs : Fin N_ω → ℝ) (N_t : ℕ) :
    EuclideanSpace ℝ (Fin N_t) →L[ℝ] EuclideanSpace ℝ (Fin N_ω ⊕ Fin N_ω) :=
  (dampedDTFTMatrix dt ω₀ ωs N_t).toEuclideanLin.toContinuousLinearMap

@[simp, grind =]
theorem dampedDTFTOp_apply (dt ω₀ : ℝ) {N_ω : ℕ} (ωs : Fin N_ω → ℝ) (N_t : ℕ)
    (v : EuclideanSpace ℝ (Fin N_t)) (r : Fin N_ω ⊕ Fin N_ω) :
    dampedDTFTOp dt ω₀ ωs N_t v r = (dampedDTFTMatrix dt ω₀ ωs N_t *ᵥ v) r := by
  simp [dampedDTFTOp]

/-- Real/imaginary stacked vector $\mathbf{s}(\omega) \in \mathbb{R}^{2 N_\omega}$ representing a
complex frequency spectrum $s : \mathrm{Fin}\, N_\omega \to \mathbb{C}$. -/
noncomputable def dampedDTFTRealVec {N_ω : ℕ} (s : Fin N_ω → ℂ) :
    EuclideanSpace ℝ (Fin N_ω ⊕ Fin N_ω) :=
  WithLp.toLp 2 fun r ↦ match r with
    | Sum.inl k => (s k).re
    | Sum.inr k => (s k).im

@[simp, grind =]
theorem dampedDTFTRealVec_inl {N_ω : ℕ} (s : Fin N_ω → ℂ) (k : Fin N_ω) :
    dampedDTFTRealVec s (Sum.inl k) = (s k).re := rfl

@[simp, grind =]
theorem dampedDTFTRealVec_inr {N_ω : ℕ} (s : Fin N_ω → ℂ) (k : Fin N_ω) :
    dampedDTFTRealVec s (Sum.inr k) = (s k).im := rfl

/-- Zero-padded complex extension of a finite real time series $s \in \mathbb{R}^{N_t}$ for
evaluating `discreteFictitiousDTFT`. -/
def timeSeriesComplex {N_t : ℕ} (s_t : Fin N_t → ℝ) (n : ℕ) : ℂ :=
  if hn : n < N_t then (s_t ⟨n, hn⟩ : ℂ) else 0

private lemma discreteFictitiousDTFT_timeSeries_re_im (dt ω₀ : ℝ) {N_ω N_t : ℕ}
    (ωs : Fin N_ω → ℝ) (s_t : Fin N_t → ℝ) (k : Fin N_ω) :
    (discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k)).re =
        (dampedDTFTMatrix dt ω₀ ωs N_t *ᵥ s_t) (Sum.inl k) ∧
      (discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k)).im =
        (dampedDTFTMatrix dt ω₀ ωs N_t *ᵥ s_t) (Sum.inr k) := by
  have hsum : discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k) =
      ∑ n : Fin N_t,
        ((Real.exp (-Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) : ℂ) *
          Complex.exp (Complex.I * ((Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt) : ℝ) : ℂ))) *
          (s_t n : ℂ) := by
    rw [discreteFictitiousDTFT_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [timeSeriesComplex, n.isLt, ↓reduceDIte, smul_eq_mul, Complex.ofReal_mul]
    rw [mul_assoc Complex.I]
  have hre : (discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k)).re =
      ∑ n : Fin N_t,
        Real.exp (-Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) *
          Real.cos (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) * s_t n := by
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt) : ℝ) : ℂ)) =
        (Real.cos (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) : ℂ) +
          (Real.sin (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    rw [hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k)).im =
      ∑ n : Fin N_t,
        Real.exp (-Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) *
          Real.sin (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) * s_t n := by
    rw [hsum, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt) : ℝ) : ℂ)) =
        (Real.cos (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) : ℂ) +
          (Real.sin (Real.sqrt (ωs k * ω₀) * ((n : ℝ) * dt)) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    rw [hexp]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero]
  exact ⟨by simpa [Matrix.mulVec, dotProduct] using hre,
    by simpa [Matrix.mulVec, dotProduct] using him⟩

/-- Regularized DTFT least-squares misfit functional `\Psi` from `\label{eq:leastsquareadjsrc}`:
$\Psi(s_t) = \sum_{k=0}^{N_\omega - 1} |s(\omega_k) - \mathrm{DTFT}(s_t)(\omega_k)|^2 +
\gamma \sum_{n=0}^{N_t - 1} |s_t(n)|^2$. -/
noncomputable def adjointSourceMisfit (dt ω₀ γ : ℝ) {N_ω N_t : ℕ}
    (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) (s_t : Fin N_t → ℝ) : ℝ :=
  ∑ k : Fin N_ω, ‖s k - discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k)‖ ^ 2 +
    γ * ∑ n : Fin N_t, s_t n ^ 2

theorem adjointSourceMisfit_def (dt ω₀ γ : ℝ) {N_ω N_t : ℕ}
    (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) (s_t : Fin N_t → ℝ) :
    adjointSourceMisfit dt ω₀ γ ωs s s_t =
      ∑ k : Fin N_ω, ‖s k - discreteFictitiousDTFT dt ω₀ N_t (timeSeriesComplex s_t) (ωs k)‖ ^ 2 +
        γ * ∑ n : Fin N_t, s_t n ^ 2 := rfl

/-- Exact equivalence between the complex sum-of-squares misfit (line 242) and the split
real/imaginary sum-of-squares misfit (lines 243–244). -/
theorem adjointSourceMisfit_eq_real_imag_sum (dt ω₀ γ : ℝ) {N_ω N_t : ℕ}
    (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) (s_t : Fin N_t → ℝ) :
    adjointSourceMisfit dt ω₀ γ ωs s s_t =
      ∑ k : Fin N_ω,
        (((s k).re - (dampedDTFTMatrix dt ω₀ ωs N_t *ᵥ s_t) (Sum.inl k)) ^ 2 +
          ((s k).im - (dampedDTFTMatrix dt ω₀ ωs N_t *ᵥ s_t) (Sum.inr k)) ^ 2) +
        γ * ∑ n : Fin N_t, s_t n ^ 2 := by
  rw [adjointSourceMisfit_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hri := discreteFictitiousDTFT_timeSeries_re_im dt ω₀ ωs s_t k
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hri.1, hri.2,
    sq, sq]

/-- Exact bridge identifying `adjointSourceMisfit` with
`(dampedDTFTOp dt ω₀ ωs N_t).tikhonovQuadObjective γ (dampedDTFTRealVec s) (WithLp.toLp 2 s_t)`
(line 276). -/
theorem adjointSourceMisfit_eq_tikhonovQuadObjective (dt ω₀ γ : ℝ) {N_ω N_t : ℕ}
    (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) (s_t : EuclideanSpace ℝ (Fin N_t)) :
    adjointSourceMisfit dt ω₀ γ ωs s s_t =
      (dampedDTFTOp dt ω₀ ωs N_t).tikhonovQuadObjective γ (dampedDTFTRealVec s) s_t := by
  rw [adjointSourceMisfit_eq_real_imag_sum, ContinuousLinearMap.tikhonovQuadObjective_def,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    dampedDTFTRealVec_inl, dampedDTFTRealVec_inr, dampedDTFTOp_apply]
  rw [Finset.sum_add_distrib]
  congr 2 <;> refine Finset.sum_congr rfl fun k _ ↦ sub_sq_comm _ _

/-- Underdetermination of the discrete DTFT system (`2 N_\omega < N_t`, line 237): when there are
more time steps than real frequency-data constraints, `dampedDTFTMatrix` has a nontrivial kernel
and every consistent system admits multiple distinct solutions. -/
theorem exists_nonzero_ker_dampedDTFTMatrix (dt ω₀ : ℝ) {N_ω N_t : ℕ}
    (ωs : Fin N_ω → ℝ) (hdim : 2 * N_ω < N_t) :
    ∃ v : Fin N_t → ℝ, v ≠ 0 ∧ dampedDTFTMatrix dt ω₀ ωs N_t *ᵥ v = 0 := by
  let L := (dampedDTFTMatrix dt ω₀ ωs N_t).mulVecLin
  have hcard : Module.finrank ℝ (Fin N_ω ⊕ Fin N_ω → ℝ) < Module.finrank ℝ (Fin N_t → ℝ) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

end DTFTMatrix

/-! ### Tikhonov Minimization and CGNR Termination -/

section OptimizationAndCGNR

/-- Unique regularized adjoint source time series (`\label{eq:leastsquareadjsrc}`) via
`ContinuousLinearMap.tikhonovOp`. -/
noncomputable def adjointSourceOpt (dt ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) {N_ω : ℕ} (N_t : ℕ)
    (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) : EuclideanSpace ℝ (Fin N_t) :=
  (dampedDTFTOp dt ω₀ ωs N_t).tikhonovOp hγ (dampedDTFTRealVec s)

/-- Existence and uniqueness of the global minimizer of `adjointSourceMisfit` on $\mathbb{R}^{N_t}$
for $\gamma > 0$. -/
theorem existsUnique_isMinOn_adjointSourceMisfit (dt ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {N_ω N_t : ℕ} (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) :
    ∃! s_t : Fin N_t → ℝ,
      ∀ z : Fin N_t → ℝ,
        adjointSourceMisfit dt ω₀ γ ωs s s_t ≤ adjointSourceMisfit dt ω₀ γ ωs s z := by
  have heu := (dampedDTFTOp dt ω₀ ωs N_t).existsUnique_isMinOn_tikhonovQuadObjective hγ
    (dampedDTFTRealVec s)
  rcases heu with ⟨s_opt, hmin, huniq⟩
  refine ⟨s_opt, fun z ↦ ?_, fun y hy ↦ ?_⟩
  · have hm := hmin (Set.mem_univ (WithLp.toLp 2 z))
    simpa [← adjointSourceMisfit_eq_tikhonovQuadObjective] using hm
  · have hy_min : IsMinOn
        ((dampedDTFTOp dt ω₀ ωs N_t).tikhonovQuadObjective γ (dampedDTFTRealVec s)) Set.univ
        (WithLp.toLp 2 y) := by
      intro z _
      change _ ≤ _
      simpa only [← adjointSourceMisfit_eq_tikhonovQuadObjective] using hy z
    have heq := huniq (WithLp.toLp 2 y) hy_min
    exact congrArg (fun v : EuclideanSpace ℝ (Fin N_t) ↦ (v : Fin N_t → ℝ)) heq

/-- Positive definiteness of the regularized normal matrix
$\mathbf{B}^{\mathrm{T}}\mathbf{B} + \gamma \mathbf{I}$ for any real matrix $\mathbf{B}$ and
$\gamma > 0$. -/
theorem posDef_dampedNormalMatrix {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (B : Matrix m n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (Bᵀ * B + γ • (1 : Matrix n n ℝ)).PosDef := by
  have := Fintype.ofFinite n
  have hsym : (Bᵀ * B + γ • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_smul,
      conjTranspose_one, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    Matrix.vecMul_transpose]
  have hBx : 0 ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hxx : 0 < x ⬝ᵥ x := by
    have : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    rcases this with ⟨i, hi⟩
    calc 0 < x i * x i := mul_self_pos.mpr hi
      _ ≤ ∑ j : n, x j * x j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
  linarith [mul_pos hγ hxx]

/-- Block-augmented CGNR matrix $\tilde{\mathbf{B}} = \begin{bmatrix} \mathbf{B} \\
\sqrt{\gamma}\,\mathbf{I} \end{bmatrix}$ converting damped Tikhonov minimization into unregularized
least squares for `NormalConjugateGradient`. -/
noncomputable def cgnrAugmentedMatrix {m n : Type*} [DecidableEq n] (B : Matrix m n ℝ)
    (γ : ℝ) : Matrix (m ⊕ n) n ℝ :=
  Matrix.of (Sum.elim B (Real.sqrt γ • (1 : Matrix n n ℝ)))

@[simp, grind =]
theorem cgnrAugmentedMatrix_inl {m n : Type*} [DecidableEq n] (B : Matrix m n ℝ) (γ : ℝ)
    (i : m) (j : n) : cgnrAugmentedMatrix B γ (Sum.inl i) j = B i j := rfl

@[simp, grind =]
theorem cgnrAugmentedMatrix_inr {m n : Type*} [DecidableEq n] (B : Matrix m n ℝ) (γ : ℝ)
    (i j : n) : cgnrAugmentedMatrix B γ (Sum.inr i) j = if i = j then Real.sqrt γ else 0 := by
  change (Real.sqrt γ • (1 : Matrix n n ℝ)) i j = _
  simp [Matrix.one_apply]

theorem cgnrAugmentedMatrix_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (cgnrAugmentedMatrix B γ)ᵀ * cgnrAugmentedMatrix B γ = Bᵀ * B + γ • (1 : Matrix n n ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    cgnrAugmentedMatrix_inl, cgnrAugmentedMatrix_inr, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  congr 1
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt hγ]
  · simp [hij, Ne.symm hij]

/-- **CGNR finite termination on the adjoint-source inverse problem** (lines 280, 317–318):
applying `ContinuousLinearMap.normalCGIter` to the augmented matrix
`cgnrAugmentedMatrix B γ` from any initial iterate `x₀` terminates in at most $N_t$ iterations
at the exact global minimizer `adjointSourceOpt`. -/
theorem exists_normalCGIter_adjointSourceOpt (dt ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {N_ω N_t : ℕ} (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) (x₀ : EuclideanSpace ℝ (Fin N_t)) :
    let B := dampedDTFTMatrix dt ω₀ ωs N_t
    let A : EuclideanSpace ℝ (Fin N_t) →L[ℝ]
        EuclideanSpace ℝ ((Fin N_ω ⊕ Fin N_ω) ⊕ Fin N_t) :=
      (cgnrAugmentedMatrix B γ).toEuclideanLin.toContinuousLinearMap
    let rhs : EuclideanSpace ℝ ((Fin N_ω ⊕ Fin N_ω) ⊕ Fin N_t) :=
      WithLp.toLp 2 (Sum.elim (dampedDTFTRealVec s) 0)
    ∃ k ≤ N_t, (A.normalCGIter rhs x₀ k).x = adjointSourceOpt dt ω₀ hγ N_t ωs s := by
  intro B A rhs
  have hfin := A.exists_normalCGIter_normal_eq_of_finiteDimensional rhs x₀
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin N_t)) = N_t := by
    simp
  rw [hrank] at hfin
  rcases hfin with ⟨k, hk_le, hnorm, _⟩
  refine ⟨k, hk_le, ?_⟩
  let T := dampedDTFTOp dt ω₀ ωs N_t
  refine ((T.eq_tikhonovOp_iff_normal_eq hγ (dampedDTFTRealVec s) _).mpr ?_)
  have hAdj_A : A.adjoint = (cgnrAugmentedMatrix B γ)ᵀ.toEuclideanLin.toContinuousLinearMap := by
    dsimp [A]
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hAdj_T : T.adjoint = Bᵀ.toEuclideanLin.toContinuousLinearMap := by
    dsimp [T, dampedDTFTOp]
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hA_gram : (A.adjoint (A (A.normalCGIter rhs x₀ k).x)) =
      T.tikhonovNormalOp γ (A.normalCGIter rhs x₀ k).x := by
    rw [ContinuousLinearMap.tikhonovNormalOp_apply, hAdj_A, hAdj_T]
    ext i
    dsimp [A, T, dampedDTFTOp]
    change ((cgnrAugmentedMatrix B γ)ᵀ *ᵥ (cgnrAugmentedMatrix B γ *ᵥ
        (A.normalCGIter rhs x₀ k).x)) i =
      (Bᵀ *ᵥ (B *ᵥ (A.normalCGIter rhs x₀ k).x)) i +
        γ * ((A.normalCGIter rhs x₀ k).x i)
    rw [Matrix.mulVec_mulVec, cgnrAugmentedMatrix_conjTranspose_mul_self B hγ.le,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hA_rhs : A.adjoint rhs = T.adjoint (dampedDTFTRealVec s) := by
    rw [hAdj_A, hAdj_T]
    ext i
    dsimp [rhs]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cgnrAugmentedMatrix,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rfl
  rw [← hA_gram, ← hA_rhs, hnorm]

end OptimizationAndCGNR

/-! ### Matrix-Free Basis Expansion, Moore–Penrose Limit, and Erratum #4 -/

section BasisAndMoorePenrose

/-- Damped normal-equation inverse matrix $\mathbf{B}^+_\gamma =
(\mathbf{B}^{\mathrm{T}}\mathbf{B} + \gamma \mathbf{I})^{-1}\mathbf{B}^{\mathrm{T}}$
from `\label{eq:mpinv}`. -/
noncomputable def dampedNormalInverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (γ : ℝ) : Matrix n m ℝ :=
  (Bᵀ * B + γ • (1 : Matrix n n ℝ))⁻¹ * Bᵀ

theorem dampedNormalInverse_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (γ : ℝ) :
    dampedNormalInverse B γ = (Bᵀ * B + γ • (1 : Matrix n n ℝ))⁻¹ * Bᵀ := rfl

/-- Exact identification between matrix multiplication by `dampedNormalInverse B γ` and
`ContinuousLinearMap.tikhonovOp`. -/
theorem dampedNormalInverse_mulVec_eq_tikhonovOp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) {γ : ℝ} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ m) :
    dampedNormalInverse B γ *ᵥ (y : m → ℝ) =
      (B.toEuclideanLin.toContinuousLinearMap.tikhonovOp hγ y : n → ℝ) := by
  classical
  let T := B.toEuclideanLin.toContinuousLinearMap
  have hAdj_T : T.adjoint = Bᵀ.toEuclideanLin.toContinuousLinearMap := by
    dsimp [T]
    rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpos := posDef_dampedNormalMatrix B hγ
  have hdet : IsUnit (Bᵀ * B + γ • (1 : Matrix n n ℝ)).det :=
    isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  have hnorm : T.tikhonovNormalOp γ (WithLp.toLp 2 (dampedNormalInverse B γ *ᵥ (y : m → ℝ))) =
      T.adjoint y := by
    rw [ContinuousLinearMap.tikhonovNormalOp_apply, hAdj_T]
    ext i
    change (Bᵀ *ᵥ (B *ᵥ (dampedNormalInverse B γ *ᵥ (y : m → ℝ)))) i +
        γ * (dampedNormalInverse B γ *ᵥ (y : m → ℝ)) i =
      (Bᵀ *ᵥ (y : m → ℝ)) i
    have hmul : (Bᵀ * B + γ • (1 : Matrix n n ℝ)) *ᵥ (dampedNormalInverse B γ *ᵥ (y : m → ℝ)) =
        Bᵀ *ᵥ (y : m → ℝ) := by
      rw [dampedNormalInverse_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hmul_lhs : (Bᵀ *ᵥ (B *ᵥ (dampedNormalInverse B γ *ᵥ (y : m → ℝ)))) i +
        γ * (dampedNormalInverse B γ *ᵥ (y : m → ℝ)) i =
        ((Bᵀ * B + γ • (1 : Matrix n n ℝ)) *ᵥ (dampedNormalInverse B γ *ᵥ (y : m → ℝ))) i := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ← Matrix.mulVec_mulVec]
    rw [hmul_lhs, hmul]
  have heq := (T.eq_tikhonovOp_iff_normal_eq hγ y _).mpr hnorm
  exact congrArg (fun v : EuclideanSpace ℝ n ↦ (v : n → ℝ)) heq

/-- Basis function $\mathbf{b}_j \in \mathbb{R}^{N_t}$ associated with the $j$-th real/imaginary
Dirac delta frequency input (`\label{eq:basis}`, lines 307–314), independent of the spectrum. -/
noncomputable def adjointBasisFun (dt ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) {N_ω : ℕ} (N_t : ℕ)
    (ωs : Fin N_ω → ℝ) (j : Fin N_ω ⊕ Fin N_ω) : EuclideanSpace ℝ (Fin N_t) :=
  (dampedDTFTOp dt ω₀ ωs N_t).tikhonovOp hγ (EuclideanSpace.single j 1)

/-- Each basis function `adjointBasisFun` equals the $j$-th column of
`dampedNormalInverse (dampedDTFTMatrix dt ω₀ ωs N_t) γ`. -/
theorem adjointBasisFun_eq_dampedNormalInverse_col (dt ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {N_ω N_t : ℕ} (ωs : Fin N_ω → ℝ) (j : Fin N_ω ⊕ Fin N_ω) (n : Fin N_t) :
    adjointBasisFun dt ω₀ hγ N_t ωs j n =
      dampedNormalInverse (dampedDTFTMatrix dt ω₀ ωs N_t) γ n j := by
  rw [adjointBasisFun, dampedDTFTOp,
    ← dampedNormalInverse_mulVec_eq_tikhonovOp _ hγ (EuclideanSpace.single j 1)]
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- **Matrix-free basis-function expansion (`\label{eq:basis}`, lines 300–305)**:
for any spectrum $s : \mathrm{Fin}\, N_\omega \to \mathbb{C}$, the optimal adjoint source time
function equals
$\sum_{k=0}^{N_\omega - 1} \Re(s_k) \mathbf{b}_k + \Im(s_k) \mathbf{b}_{k+N_\omega}$. -/
theorem adjointSourceOpt_eq_basis_expansion (dt ω₀ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {N_ω N_t : ℕ} (ωs : Fin N_ω → ℝ) (s : Fin N_ω → ℂ) :
    adjointSourceOpt dt ω₀ hγ N_t ωs s =
      ∑ k : Fin N_ω,
        ((s k).re • adjointBasisFun dt ω₀ hγ N_t ωs (Sum.inl k) +
          (s k).im • adjointBasisFun dt ω₀ hγ N_t ωs (Sum.inr k)) := by
  have hs_decomp : dampedDTFTRealVec s =
      ∑ k : Fin N_ω, ((s k).re • EuclideanSpace.single (Sum.inl k) 1 +
        (s k).im • EuclideanSpace.single (Sum.inr k) 1) := by
    ext r
    cases r with
    | inl j => simp [Pi.single_apply]
    | inr j => simp [Pi.single_apply]
  rw [adjointSourceOpt, hs_decomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  rfl

/-- **Zero-damping limit to Moore–Penrose (`\label{eq:mpinv}`, line 284)**: for every real matrix
$\mathbf{B}$ and every right-hand vector $y$, `dampedNormalInverse B γ *ᵥ y` converges as
$\gamma \to 0^+$ to $\mathbf{B}^+ y = (\mathbf{B}.\mathrm{pinv}) *ᵥ y$. -/
theorem tendsto_dampedNormalInverse_mulVec_pinv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    Tendsto (fun γ : ℝ ↦ if 0 < γ then dampedNormalInverse B γ *ᵥ (y : m → ℝ)
        else B.pinv *ᵥ (y : m → ℝ)) (𝓝[>] 0) (𝓝 (B.pinv *ᵥ (y : m → ℝ))) := by
  classical
  let T := B.toEuclideanLin.toContinuousLinearMap
  have hclosed : IsClosed (T.range : Set (EuclideanSpace ℝ m)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hmp_lin : LinearMap.IsMoorePenroseInverse (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m)
      (B.pinv.toEuclideanLin) := by
    have hmp := Matrix.isMoorePenroseInverse_pinv B
    exact Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2
  have hmp_eq : (T.moorePenrose hclosed : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n) =
      B.pinv.toEuclideanLin :=
    ((T.moorePenrose_eq_linearMap_moorePenroseInverse hclosed).trans
      ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hmp_lin).symm)
  let y_ran : EuclideanSpace ℝ m := T.range.starProjection y
  have hy_ran_mem : y_ran ∈ T.range := T.range.starProjection_apply_mem y
  rcases hy_ran_mem with ⟨x, hx⟩
  have hy_orth : y - y_ran ∈ T.rangeᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have hy_ker : y - y_ran ∈ T.adjoint.ker := by rwa [← T.orthogonal_range]
  have hAdj_eq : T.adjoint y = T.adjoint (T x) := by
    have hsub : T.adjoint (y - T x) = 0 := by
      have hx' : T x = y_ran := hx
      simpa [y_ran, ← hx'] using hy_ker
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  have hpinv_eq : (B.pinv *ᵥ (y : m → ℝ)) =
      (T.kerᗮ.starProjection x : n → ℝ) := by
    have h1 : (B.pinv.toEuclideanLin y : n → ℝ) =
        ((T.moorePenrose hclosed : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n) y : n → ℝ) := by
      rw [hmp_eq]
    have hy_orth' : y - T x ∈ T.rangeᗮ := by
      have hx' : T x = y_ran := hx
      rwa [hx']
    have h2 : T.moorePenrose hclosed (y - T x) = 0 :=
      T.moorePenrose_apply_of_mem_orthogonal_range hclosed hy_orth'
    have h3 : T.moorePenrose hclosed y = T.moorePenrose hclosed (T x) := by
      have := map_sub (T.moorePenrose hclosed) y (T x)
      rw [h2] at this
      exact sub_eq_zero.mp this.symm
    have h4 : T.moorePenrose hclosed (T x) = T.kerᗮ.starProjection x :=
      DFunLike.congr_fun (T.moorePenrose_comp_eq_starProjection_ker_orthogonal hclosed) x
    change (B.pinv.toEuclideanLin y : n → ℝ) = (T.moorePenrose hclosed y : n → ℝ) at h1
    rw [h3, h4] at h1
    simpa [Matrix.toLpLin_apply] using h1
  have htend := T.tendsto_tikhonovOp_apply x
  have hcoe_cont : Continuous (fun v : EuclideanSpace ℝ n ↦ (v : n → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)
  have htend_pi := (hcoe_cont.tendsto _).comp htend
  rw [← hpinv_eq] at htend_pi
  refine htend_pi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hpos : 0 < γ := hγ
  simp only [Function.comp_apply, hpos, ↓reduceIte, ↓reduceDIte]
  rw [dampedNormalInverse_mulVec_eq_tikhonovOp B hpos y]
  have htikh : T.tikhonovOp hpos y = T.tikhonovOp hpos (T x) := by
    simp only [ContinuousLinearMap.tikhonovOp_apply, hAdj_eq]
  rw [htikh]

/-- **Source erratum witness (`\label{eq:mpinv}`, lines 289–290)**: on the invertible $2 \times 2$
`dampedDTFTMatrix` ($N_\omega = 1, N_t = 2, \Delta t = \omega_0 = \omega_1 = 1$,
$\det \mathbf{B} = e^{-1}\sin 1 \ne 0$), for every $\gamma > 0$, `dampedNormalInverse B γ` fails
the first Penrose equation $\mathbf{B}\mathbf{G}\mathbf{B} = \mathbf{B}$ and differs from
$\mathbf{B}.\mathrm{pinv}$. -/
theorem erratum_mpinv_damped_ne_pinv {γ : ℝ} (hγ : 0 < γ) :
    let B := dampedDTFTMatrix 1 1 (fun _ : Fin 1 ↦ 1) 2
    let G := dampedNormalInverse B γ
    IsUnit (Bᵀ * B).det ∧ Function.Bijective B.mulVec ∧
      ¬ Matrix.IsMoorePenroseInverse B G ∧ G ≠ B.pinv := by
  intro B G
  let heqv : (Fin 1 ⊕ Fin 1) ≃ Fin 2 :=
    { toFun := fun r ↦ match r with | Sum.inl _ => 0 | Sum.inr _ => 1
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      left_inv := fun r ↦ by rcases r with k | k <;> fin_cases k <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let Bsq : Matrix (Fin 2) (Fin 2) ℝ := B.reindex heqv (Equiv.refl _)
  have hBsq_det : Bsq.det = Real.exp (-1) * Real.sin 1 := by
    simp only [Bsq, B, Matrix.det_fin_two, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.coe_refl, id_eq]
    have hs0 : heqv.symm 0 = Sum.inl 0 := rfl
    have hs1 : heqv.symm 1 = Sum.inr 0 := rfl
    rw [hs0, hs1]
    simp [dampedDTFTMatrix]
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hdet_ne : Bsq.det ≠ 0 := by
    rw [hBsq_det]
    exact mul_ne_zero (Real.exp_pos _).ne' hsin_pos.ne'
  have hB_unit : IsUnit Bsq.det := isUnit_iff_ne_zero.mpr hdet_ne
  let S : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ * B
  have hS_eq : S = Bsqᵀ * Bsq := by
    ext i j
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Bsq, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
    exact (Equiv.sum_comp heqv.symm fun r ↦ B r i * B r j).symm
  have hS_det : IsUnit S.det := by
    rw [hS_eq, Matrix.det_mul, Matrix.det_transpose]
    exact hB_unit.mul hB_unit
  have hBij : Function.Bijective B.mulVec := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hsq : Bsq *ᵥ x = Bsq *ᵥ y := by
        ext i
        simpa [Bsq, Matrix.mulVec, dotProduct] using congr_fun hxy (heqv.symm i)
      have hmul := congr_arg (fun v ↦ Bsq⁻¹ *ᵥ v) hsq
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_unit] using hmul
    · refine ⟨Bsq⁻¹ *ᵥ (fun i ↦ y (heqv.symm i)), ?_⟩
      ext r
      have hsq : Bsq *ᵥ (Bsq⁻¹ *ᵥ (fun i ↦ y (heqv.symm i))) = fun i ↦ y (heqv.symm i) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mulVec]
      have hi := congr_fun hsq (heqv r)
      simpa [Bsq, Matrix.mulVec, dotProduct] using hi
  have hnot_mp : ¬ Matrix.IsMoorePenroseInverse B G := by
    intro hmp
    have h1 : B * G * B = B := hmp.1
    have hS1 : S * (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * S = S := by
      calc S * (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * S
          = Bᵀ * (B * G * B) := by
              simp only [S, G, dampedNormalInverse_def, Matrix.mul_assoc]
        _ = S := by rw [h1]
    have hinv_eq : (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = S⁻¹ := by
      calc (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
          = (S⁻¹ * S) * (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (S * S⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul,
                Matrix.mul_one]
        _ = S⁻¹ * (S * (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * S) * S⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = S⁻¹ * S * S⁻¹ := by rw [hS1]
        _ = S⁻¹ := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    have hD_det : IsUnit (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (posDef_dampedNormalMatrix B hγ).det_pos.ne'
    have hmat_eq : S = S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      calc S
          = (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * S := by
              rw [Matrix.mul_nonsing_inv _ hD_det, Matrix.one_mul]
        _ = (S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (S⁻¹ * S) := by
              rw [hinv_eq, Matrix.mul_assoc]
        _ = S + γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one]
    have h00 := congr_fun (congr_fun hmat_eq 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      at h00
    linarith
  refine ⟨hS_det, hBij, hnot_mp, fun heq ↦ hnot_mp ?_⟩
  rw [heq]
  exact Matrix.isMoorePenroseInverse_pinv B

end BasisAndMoorePenrose

/-! ### Green's Function Superposition and Fourier vs Laplace/DTFT Non-Invertibility -/

section SuperpositionAndLaplace

/-- **Green's function superposition (`\label{eq:conjadj}`, line 349)**: for linear integral
Green's kernels $G^{EE}, G^{EH}$ on $(X, \mu_{\mathrm{vol}})$, the adjoint field generated by the
combined residual source equals the superposition of the separate electric and magnetic residual
responses. -/
theorem greenAdjointSuperposition {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (G_EE G_EH : Vec3R → X → Mat3C) (δdE δdH : X → Vec3C) (x : Vec3R)
    (hE_int : Integrable (fun x_r ↦ G_EE x x_r *ᵥ star (δdE x_r)) μ)
    (hH_int : Integrable (fun x_r ↦ G_EH x x_r *ᵥ star (δdH x_r)) μ) :
    (∫ x_r, (G_EE x x_r *ᵥ star (δdE x_r) + G_EH x x_r *ᵥ star (δdH x_r)) ∂μ) =
      (∫ x_r, G_EE x x_r *ᵥ star (δdE x_r) ∂μ) +
        (∫ x_r, G_EH x x_r *ᵥ star (δdH x_r) ∂μ) :=
  integral_add hE_int hH_int

/-- Undamped DFT row orthogonality (`\label{eq:sirgue1}`, line 359): for distinct discrete
frequencies $0 \le k, l < N_t$,
$\sum_{n=0}^{N_t - 1} e^{i 2\pi k n / N_t} e^{-i 2\pi l n / N_t} = N_t \delta_{kl}$. -/
theorem dftMode_inner_eq (N_t : ℕ) {k l : ℕ} (hk : k < N_t) (hl : l < N_t) :
    (∑ n ∈ Finset.range N_t,
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * (n : ℝ) / (N_t : ℝ))) *
        star (Complex.exp (Complex.I * (2 * Real.pi * (l : ℝ) * (n : ℝ) / (N_t : ℝ))))) =
      if k = l then (N_t : ℂ) else 0 := by
  let z : ℂ :=
    Complex.exp (Complex.I * (((2 * Real.pi * ((k : ℝ) - (l : ℝ)) / (N_t : ℝ) : ℝ) : ℂ)))
  have hterm : ∀ n : ℕ,
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * (n : ℝ) / (N_t : ℝ))) *
        star (Complex.exp (Complex.I * (2 * Real.pi * (l : ℝ) * (n : ℝ) / (N_t : ℝ)))) =
      z ^ n := fun n ↦ by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hkl
  · subst hkl
    have hz1 : z = 1 := by simp [z]
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨m, hm⟩
      have hre : (2 * Real.pi * ((k : ℝ) - (l : ℝ)) / (N_t : ℝ)) = m * (2 * Real.pi) := by
        have hm' : (((2 * Real.pi * ((k : ℝ) - (l : ℝ)) / (N_t : ℝ) : ℝ) : ℂ)) * Complex.I =
            (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          calc (((2 * Real.pi * ((k : ℝ) - (l : ℝ)) / (N_t : ℝ) : ℝ) : ℂ)) * Complex.I
              = Complex.I * (((2 * Real.pi * ((k : ℝ) - (l : ℝ)) / (N_t : ℝ) : ℝ) : ℂ)) := by
                  ring
            _ = ↑m * (2 * ↑Real.pi * Complex.I) := hm
            _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hm')
      have hN : (N_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiff : (k : ℤ) - (l : ℤ) = m * (N_t : ℤ) := by
        have hR : ((k : ℝ) - (l : ℝ)) = (m : ℝ) * (N_t : ℝ) := by
          field_simp [hN, Real.pi_ne_zero] at hre
          linarith
        exact_mod_cast hR
      have hmod : |((k : ℤ) - (l : ℤ))| < (N_t : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      rw [hdiff, abs_mul, abs_of_nonneg (Int.natCast_nonneg N_t)] at hmod
      have hm0 : m = 0 := by nlinarith [show |m| ≥ 0 from abs_nonneg m]
      subst hm0
      omega
    rw [geom_sum_eq hz_ne]
    have hpow : z ^ N_t = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN : (N_t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul :
          (N_t : ℂ) *
              (Complex.I * (((2 * Real.pi * ((k : ℝ) - (l : ℝ)) / (N_t : ℝ) : ℝ) : ℂ))) =
            ((k - l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN]
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    simp [hpow]

/-- Non-orthogonality of damped fictitious-wave DTFT basis functions (lines 364–366): for
$N_t \ge 1$, the discrete self-inner product of any damped mode has strictly positive real part. -/
theorem dampedMode_inner_pos_of_eq {N_t : ℕ} (hN : 1 ≤ N_t) (dt ω₀ ω : ℝ) :
    0 < (∑ n ∈ Finset.range N_t,
      Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (((n : ℝ) * dt : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * fictitiousFrequency ω ω₀ *
          (((n : ℝ) * dt : ℝ) : ℂ)))).re := by
  have hterm : ∀ n : ℕ,
      (Complex.exp (Complex.I * fictitiousFrequency ω ω₀ * (((n : ℝ) * dt : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * fictitiousFrequency ω ω₀ *
          (((n : ℝ) * dt : ℝ) : ℂ)))).re =
      Real.exp (-2 * Real.sqrt (ω * ω₀) * ((n : ℝ) * dt)) := fun n ↦ by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hn : ‖Complex.exp (Complex.I * fictitiousFrequency ω ω₀ *
        (((n : ℝ) * dt : ℝ) : ℂ))‖ = Real.exp (-Real.sqrt (ω * ω₀) * ((n : ℝ) * dt)) := by
      simpa only [smul_eq_mul, mul_one, norm_one] using
        norm_exp_fictitiousFrequency_mul ω ω₀ ((n : ℝ) * dt) (1 : ℂ)
    rw [hn, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [Complex.re_sum]
  simp_rw [hterm]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr hN⟩

/-- Non-orthogonality of distinct damped modes (lines 364–366): at $\omega_1 = 1, \omega_2 = 4,
\omega_0 = 1, \Delta t = 1, N_t = 2$, the inner product of the two distinct damped DTFT modes is
nonzero. -/
theorem dampedMode_inner_ne_zero_witness :
    (∑ n ∈ Finset.range 2,
      Complex.exp (Complex.I * fictitiousFrequency 1 1 * (((n : ℝ) * 1 : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * fictitiousFrequency 4 1 *
          (((n : ℝ) * 1 : ℝ) : ℂ)))) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hre
  simp only [Nat.cast_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, star_one,
    mul_one, Nat.cast_one, Complex.ofReal_one, Complex.add_re, Complex.one_re,
    Complex.zero_re] at hre
  have hnorm : ‖Complex.exp (Complex.I * fictitiousFrequency 1 1) *
      star (Complex.exp (Complex.I * fictitiousFrequency 4 1))‖ =
      Real.exp (-3) := by
    rw [norm_mul, norm_star]
    have h1 : ‖Complex.exp (Complex.I * fictitiousFrequency 1 1)‖ = Real.exp (-Real.sqrt 1) := by
      simpa only [smul_eq_mul, mul_one, norm_one, Complex.ofReal_one] using
        norm_exp_fictitiousFrequency_mul 1 1 1 (1 : ℂ)
    have h2 : ‖Complex.exp (Complex.I * fictitiousFrequency 4 1)‖ = Real.exp (-Real.sqrt 4) := by
      simpa only [smul_eq_mul, mul_one, norm_one, Complex.ofReal_one] using
        norm_exp_fictitiousFrequency_mul 4 1 1 (1 : ℂ)
    rw [h1, h2, show Real.sqrt 1 = 1 by norm_num,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.exp_add]
    congr 1; ring
  have hle : |((Complex.exp (Complex.I * fictitiousFrequency 1 1) *
      star (Complex.exp (Complex.I * fictitiousFrequency 4 1))).re)| ≤ Real.exp (-3) :=
    (Complex.abs_re_le_norm _).trans_eq hnorm
  have hexp : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [(abs_le.mp hle).1]

/-- **Ill-definedness of the continuous inverse fictitious transform (`\label{eq:fact}`,
lines 367–370)**: for the unit boxcar signal $u(t) = 1$ on $[0, 1]$ ($T_{\max} = 1$,
$\omega_0 = 1$), at any $t' > 0$, the inverse transform integrand
$\omega \mapsto \hat{u}(\omega) e^{-i \omega' t'}$ grows as
$\Omega(e^{\sqrt{\omega} t'} / \sqrt{\omega})$ and is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_invDTFT_const {t' : ℝ} (ht' : 0 < t') :
    let u : ℝ → ℂ := fun _ ↦ 1
    ¬ IntegrableOn (fun ω : ℝ ↦
      fictitiousWaveDTFT 1 1 ω u *
        Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))) (Set.Ioi 0) := by
  intro u hint
  have hhat : ∀ ω : ℝ, 0 < ω →
      fictitiousWaveDTFT 1 1 ω u =
        (Complex.exp (Complex.I * fictitiousFrequency ω 1) - 1) /
          (Complex.I * fictitiousFrequency ω 1) := by
    intro ω hω
    let c : ℂ := Complex.I * fictitiousFrequency ω 1
    have hc_ne : c ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      dsimp [c] at hre
      rw [I_mul_fictitiousFrequency_eq, mul_one] at hre
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at hre
      linarith [Real.sqrt_pos.mpr hω]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := fun t ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa only [mul_one, mul_div_cancel_right₀ _ hc_ne] using hl.cexp.div_const c
    rw [fictitiousWaveDTFT_def]
    simp only [u, smul_eq_mul, mul_one]
    have hc_int : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 1 := by
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hc_int]
    simp [c, sub_div]
  have hnorm_grow : ∀ ω : ℝ, 1 ≤ ω →
      (1 - Real.exp (-1)) / (Real.sqrt 2 * Real.sqrt ω) * Real.exp (Real.sqrt ω * t') ≤
        ‖fictitiousWaveDTFT 1 1 ω u *
          Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖ := by
    intro ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
    have hsq_ge : 1 ≤ Real.sqrt ω := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hω
    rw [hhat ω hω_pos, norm_mul, norm_div]
    have hnum : 1 - Real.exp (-1) ≤ ‖Complex.exp (Complex.I * fictitiousFrequency ω 1) - 1‖ := by
      have hn1 : ‖Complex.exp (Complex.I * fictitiousFrequency ω 1)‖ = Real.exp (-Real.sqrt ω) := by
        have hn := norm_exp_fictitiousFrequency_mul ω 1 1 (1 : ℂ)
        simpa using hn
      have hle_exp : Real.exp (-Real.sqrt ω) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      calc 1 - Real.exp (-1) ≤ 1 - Real.exp (-Real.sqrt ω) := by linarith
        _ = ‖(1 : ℂ)‖ - ‖Complex.exp (Complex.I * fictitiousFrequency ω 1)‖ := by rw [norm_one, hn1]
        _ ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * fictitiousFrequency ω 1)‖ := norm_sub_norm_le _ _
        _ = ‖Complex.exp (Complex.I * fictitiousFrequency ω 1) - 1‖ := norm_sub_rev _ _
    have hden : ‖Complex.I * fictitiousFrequency ω 1‖ = Real.sqrt 2 * Real.sqrt ω := by
      rw [I_mul_fictitiousFrequency_eq, mul_one, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.mul_im, mul_zero,
        mul_one, neg_zero, zero_add, sub_zero, add_zero]
      rw [neg_sq, Real.sq_sqrt hω_pos.le, ← two_mul, Real.sqrt_mul zero_le_two]
    have hexp_inv : ‖Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖ =
        Real.exp (Real.sqrt ω * t') := by
      have heq : -Complex.I * fictitiousFrequency ω 1 * (t' : ℂ) =
          ((Real.sqrt ω * t' : ℝ) : ℂ) + (((-(Real.sqrt ω * t') : ℝ) : ℂ) * Complex.I) := by
        rw [fictitiousFrequency_def, mul_one]
        calc -Complex.I * ((1 + Complex.I) * (Real.sqrt ω : ℂ)) * (t' : ℂ)
            = (-Complex.I ^ 2 - Complex.I) * (Real.sqrt ω : ℂ) * (t' : ℂ) := by ring
          _ = (1 - Complex.I) * (Real.sqrt ω : ℂ) * (t' : ℂ) := by rw [Complex.I_sq]; ring
          _ = ((Real.sqrt ω * t' : ℝ) : ℂ) +
                ((-(Real.sqrt ω * t') : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
      rw [heq, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hden, hexp_inv]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hnum (by positivity)) (Real.exp_pos _).le
  have hlim_top : Tendsto (fun ω : ℝ ↦ ‖fictitiousWaveDTFT 1 1 ω u *
      Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖) atTop atTop := by
    let c : ℝ := (1 - Real.exp (-1)) / Real.sqrt 2 * t'
    have hc_pos : 0 < c := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      dsimp [c]
      positivity
    have harg : Tendsto (fun ω : ℝ ↦ Real.sqrt ω * t') atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨(max (B / t') 0) ^ 2, fun ω hω ↦ ?_⟩
      have hle : max (B / t') 0 ≤ Real.sqrt ω := by
        calc max (B / t') 0 = Real.sqrt ((max (B / t') 0) ^ 2) :=
              (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt ω := Real.sqrt_le_sqrt hω
      calc B = (B / t') * t' := by field_simp [ht'.ne']
        _ ≤ max (B / t') 0 * t' := mul_le_mul_of_nonneg_right (le_max_left _ _) ht'.le
        _ ≤ Real.sqrt ω * t' := mul_le_mul_of_nonneg_right hle ht'.le
    have hexp_id : Tendsto (fun x : ℝ ↦ Real.exp x / x) atTop atTop := by
      simpa using Real.tendsto_exp_div_pow_atTop 1
    have hratio : Tendsto (fun ω : ℝ ↦ Real.exp (Real.sqrt ω * t') / (Real.sqrt ω * t'))
        atTop atTop := hexp_id.comp harg
    have hsub_tend : Tendsto (fun ω : ℝ ↦
        (1 - Real.exp (-1)) / (Real.sqrt 2 * Real.sqrt ω) * Real.exp (Real.sqrt ω * t'))
        atTop atTop := by
      refine (hratio.const_mul_atTop hc_pos).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
      have hsq : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hω)).ne'
      dsimp [c]
      field_simp [ht'.ne', hsq]
    exact tendsto_atTop_mono' atTop
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun ω hω ↦ hnorm_grow ω hω) hsub_tend
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim_top.eventually_ge_atTop (1 : ℝ))
  let N : ℝ := max M 1
  have hN_sub : Set.Ici N ⊆ Set.Ioi 0 := fun ω hω ↦
    lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hω)
  have hfin : (∫⁻ ω in Set.Ioi (0 : ℝ), ‖fictitiousWaveDTFT 1 1 ω u *
      Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖ₑ) < ⊤ := hint.2
  have htop_le : ⊤ ≤ ∫⁻ ω in Set.Ioi (0 : ℝ), ‖fictitiousWaveDTFT 1 1 ω u *
      Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖ₑ := by
    calc (⊤ : ENNReal) = volume (Set.Ici N) := Real.volume_Ici.symm
      _ = ∫⁻ _ in Set.Ici N, (1 : ENNReal) := by rw [MeasureTheory.setLIntegral_const, one_mul]
      _ ≤ ∫⁻ ω in Set.Ici N, ‖fictitiousWaveDTFT 1 1 ω u *
            Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖ₑ := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with ω hω
          have hle := hM ω ((le_max_left M 1).trans hω)
          simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] using
            ENNReal.ofReal_le_ofReal hle
      _ ≤ ∫⁻ ω in Set.Ioi (0 : ℝ), ‖fictitiousWaveDTFT 1 1 ω u *
            Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ))‖ₑ :=
          MeasureTheory.lintegral_mono_set hN_sub
  exact lt_irrefl ⊤ (lt_of_le_of_lt htop_le hfin)

/-- Finite/truncated failure of the inverse transform formula (`\label{eq:fact}`, line 369):
for the constant unit signal $u(t) = 1$ on $[0, 1]$, integrating over $[0, 1]$ at $t' = 0$ fails
to recover $u(0) = 1$. -/
theorem exists_ne_invDTFT_finite :
    ∃ (u : ℝ → ℂ) (W t' : ℝ),
      u t' ≠ (2 * Real.pi)⁻¹ • ∫ ω in (0 : ℝ)..W,
        fictitiousWaveDTFT 1 1 ω u *
          Complex.exp (-Complex.I * fictitiousFrequency ω 1 * (t' : ℂ)) := by
  let u : ℝ → ℂ := fun _ ↦ 1
  refine ⟨u, 1, 0, ?_⟩
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.real_smul]
  intro h
  have hbd : ∀ ω ∈ Set.uIcc (0 : ℝ) 1, ‖fictitiousWaveDTFT 1 1 ω u‖ ≤ 1 := by
    intro ω _
    rw [fictitiousWaveDTFT_def]
    calc ‖∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * fictitiousFrequency ω 1 * (t : ℂ)) • u t‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖Complex.exp (Complex.I * fictitiousFrequency ω 1 * (t : ℂ)) • u t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_
            continuousOn_const.intervalIntegrable ?_
          · exact (continuous_norm.comp
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
                continuous_const)).intervalIntegrable 0 1
          · intro t ht
            rw [norm_exp_fictitiousFrequency_mul]
            simp only [u, norm_one, mul_one, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) ht.1
      _ = 1 := by simp
  have hle : ‖∫ ω in (0 : ℝ)..1, fictitiousWaveDTFT 1 1 ω u‖ ≤ 1 := by
    simpa [sub_zero, abs_one] using intervalIntegral.norm_integral_le_of_norm_le_const
      (fun ω hω ↦ hbd ω (Set.uIoc_subset_uIcc hω))
  have h1 := congrArg (‖·‖) h
  simp only [u, norm_one, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le))] at h1
  have hnorm : (1 : ℝ) ≤ (2 * Real.pi)⁻¹ := by
    calc (1 : ℝ) = (2 * Real.pi)⁻¹ * ‖∫ ω in (0 : ℝ)..1, fictitiousWaveDTFT 1 1 ω u‖ := h1
      _ ≤ (2 * Real.pi)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le))
      _ = (2 * Real.pi)⁻¹ := mul_one _
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hinv_lt : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi
  linarith

end SuperpositionAndLaplace

end Papers.arxiv_2211_16665

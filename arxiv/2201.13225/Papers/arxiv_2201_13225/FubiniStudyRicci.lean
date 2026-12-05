module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Di Scala, Martin Sombra, "A note
   on the determinant 308 in Proskuryakov's linear algebra book", arXiv:2201.13225 (v1),
   https://arxiv.org/abs/2201.13225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2201_13225.ProskuryakovDeterminant

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCharts
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicciFormula
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph

/-!
# Fubini–Study Ricci Form and Kähler–Einstein Property of $\mathbb{P}^n$

Formalization of the application of Proskuryakov's determinant formula (`\eqref{eq:1}`) to prove
that the Fubini–Study Kähler metric on complex projective space `ℙ ℂ (Fin (n + 1) → ℂ)` is
Kähler–Einstein, following Antonio J. Di Scala and Martín Sombra, *A note on the determinant 308 in
Proskuryakov's linear algebra book* (`arXiv:2201.13225v1`).

## Main declarations

- `Papers.arxiv_2201_13225.fubiniStudyPotential`: the local Kähler potential
  `z ↦ log(1 + ∑ j, ‖z j‖ ^ 2)` on `Fin n → ℂ`.
- `Papers.arxiv_2201_13225.fubiniStudyHermitianMatrix`: the complex Hessian matrix
  `H_{i j}(z) = ((1 + ‖z‖²) δ_{i j} - \bar{z}_i z_j) / (1 + ‖z‖²)²`.
- `Papers.arxiv_2201_13225.wirtingerDel_wirtingerDelBar_fubiniStudyPotential`: identity
  `∂_i ∂_{j̄} log(1 + ‖z‖²) = H_{i j}(z)`.
- `Papers.arxiv_2201_13225.mpullback_affineChart_symm_fubiniStudyKahlerForm_eq_realIDelDelBar`:
  local chart identity `((affineChart k).symm)^* ω_FS = i∂∂̄ log(1 + ‖z‖²)`.
- `Papers.arxiv_2201_13225.det_fubiniStudyHermitianMatrix`: specialization of
  `det_proskuryakovMatrix_div` giving `det H(z) = (1 + ‖z‖²) ^ (-(n + 1))`.
- `Papers.arxiv_2201_13225.ricciForm_mpullback_affineChart_symm`: local Ricci identity
  `ρ = (n + 1) ω` on each affine chart `U_k`.
- `Papers.arxiv_2201_13225.isKahlerEinstein_fubiniStudyKahlerForm`: global Kähler–Einstein theorem
  `(TauCeti.isKahler_fubiniStudyKahlerForm n).IsKahlerEinstein ((n : ℝ) + 1)` on
  `ℙ ℂ (Fin (n + 1) → ℂ)`.

## Source correspondence

From `Proskuryakov308-2022-01-18.tex` (`arXiv:2201.13225v1`):

- Local Fubini–Study Kähler potential on `U_k` (lines 151–162):
  `fubiniStudyPotential`, `mpullback_affineChart_symm_fubiniStudyKahlerForm_eq_realIDelDelBar`.
- Complex Hessian matrix `H` of `log(1 + ‖z‖²)` (lines 162–178):
  `fubiniStudyHermitianMatrix`, `wirtingerDel_wirtingerDelBar_fubiniStudyPotential`.
- Determinant `det H = (1 + ‖z‖²)^(-n-1)` via `\eqref{eq:1}` (lines 183–190):
  `fubiniStudyHermitianMatrix_eq_proskuryakovMatrix`, `det_fubiniStudyHermitianMatrix`.
- Ricci form and Kähler–Einstein conclusion on `ℙ^n` (lines 179–182, 189–194):
  `ricciForm_mpullback_affineChart_symm`, `isKahlerEinstein_fubiniStudyKahlerForm`.

## Formalization Notes

The compiled preprint `arXiv:2201.13225v1` writes overall denominator `(1 + ‖z‖²)` instead of
`(1 + ‖z‖²)²` at line 171, includes `(1 + ‖z‖²)⁻²` in `b_i` at line 187, and writes `r + 1`
instead of `n + 1` at lines 192 and 194. The declarations here use the corrected mathematical
expressions; see `Papers/arxiv_2201_13225/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open scoped ContDiff ComplexConjugate LinearAlgebra.Projectivization Manifold Matrix
open scoped TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

/-- A Kähler form `σ` is Kähler–Einstein with constant `c` if `ricciForm = c • σ`. -/
def IsKahlerEinstein {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (c : ℝ) : Prop :=
  hσ.ricciForm = c • σ

/-- Definitional characterization of `IsKahlerEinstein`. -/
theorem isKahlerEinstein_iff {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (c : ℝ) :
    hσ.IsKahlerEinstein c ↔ hσ.ricciForm = c • σ :=
  Iff.rfl

end TauCeti.SmoothTwoForm.IsKahler

namespace Papers.arxiv_2201_13225

noncomputable section

section PotentialAndHessian

private lemma contDiff_fsR2 (n : ℕ) :
    ContDiff ℝ (∞ : ℕ∞ω) (TauCeti.fsR2 (d := n)) := by
  have heq : (TauCeti.fsR2 (d := n)) =
      fun z : Fin n → ℂ ↦ 1 + ∑ j : Fin n, ((z j).re * (z j).re + (z j).im * (z j).im) := by
    funext z
    rw [TauCeti.fsR2_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  refine contDiff_const.add (ContDiff.sum fun j _ ↦ ?_)
  have hj : ContDiff ℝ (∞ : ℕ∞ω) (fun z : Fin n → ℂ ↦ z j) :=
    contDiff_apply ℝ (fun _ ↦ ℂ) j
  have hre : ContDiff ℝ (∞ : ℕ∞ω) (fun z : Fin n → ℂ ↦ (z j).re) :=
    Complex.reCLM.contDiff.comp hj
  have him : ContDiff ℝ (∞ : ℕ∞ω) (fun z : Fin n → ℂ ↦ (z j).im) :=
    Complex.imCLM.contDiff.comp hj
  exact (hre.mul hre).add (him.mul him)

/-- The local Kähler potential `φ(z) = log(1 + ∑ j, ‖z j‖ ^ 2)` of the Fubini–Study form on
`Fin n → ℂ`. -/
def fubiniStudyPotential (n : ℕ) : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Real.log (TauCeti.fsR2 z), by
    intro z
    have hlog : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) Real.log (TauCeti.fsR2 z) :=
      (Real.contDiffAt_log.mpr (TauCeti.fsR2_ne_zero z)).contMDiffAt
    exact hlog.comp z (contDiff_fsR2 n).contMDiff.contMDiffAt⟩

/-- Definitional unfolding of `fubiniStudyPotential`. -/
theorem fubiniStudyPotential_def (n : ℕ) :
    ⇑(fubiniStudyPotential n) = fun z ↦ Real.log (TauCeti.fsR2 z) := by
  rfl

@[simp]
theorem fubiniStudyPotential_apply (n : ℕ) (z : Fin n → ℂ) :
    fubiniStudyPotential n z = Real.log (TauCeti.fsR2 z) := by
  rfl

/-- The complex Hessian matrix `H` of `log(1 + ‖z‖²)` in coordinates `z₁, …, zₙ`:
`H_{i j}(z) = ((1 + ‖z‖²) δ_{i j} - \bar{z}_i z_j) / (1 + ‖z‖²)²`. -/
def fubiniStudyHermitianMatrix (n : ℕ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ((if i = j then (TauCeti.fsR2 z : ℂ) else 0) - star (z i) * z j) /
      (TauCeti.fsR2 z : ℂ) ^ 2

/-- Definitional unfolding of `fubiniStudyHermitianMatrix`. -/
theorem fubiniStudyHermitianMatrix_def (n : ℕ) (z : Fin n → ℂ) :
    fubiniStudyHermitianMatrix n z =
      Matrix.of fun i j ↦
        ((if i = j then (TauCeti.fsR2 z : ℂ) else 0) - star (z i) * z j) /
          (TauCeti.fsR2 z : ℂ) ^ 2 := by
  rw [fubiniStudyHermitianMatrix]

@[simp]
theorem fubiniStudyHermitianMatrix_apply (n : ℕ) (z : Fin n → ℂ) (i j : Fin n) :
    fubiniStudyHermitianMatrix n z i j =
      ((if i = j then (TauCeti.fsR2 z : ℂ) else 0) - star (z i) * z j) /
        (TauCeti.fsR2 z : ℂ) ^ 2 := by
  simp [fubiniStudyHermitianMatrix_def]

private lemma basisFun_eq_stdReVec {n : ℕ} (i : Fin n) :
    (Pi.basisFun ℂ (Fin n) i : Fin n → ℂ) = TauCeti.stdReVec i := by
  ext k
  rw [Pi.basisFun_apply, Pi.single_apply, TauCeti.stdReVec_apply]

private lemma wirtingerDel_eq_wirtDel {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin n)) i f z = TauCeti.wirtDel f z i := by
  rw [TauCeti.wirtingerDel_def, TauCeti.wirtDel_def, basisFun_eq_stdReVec,
    TauCeti.I_smul_stdReVec, smul_eq_mul, smul_eq_mul]

private lemma wirtingerDelBar_eq_wirtDelBar {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) :
    TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin n)) i f z = TauCeti.wirtDelBar f z i := by
  rw [TauCeti.wirtingerDelBar_def, TauCeti.wirtDelBar_def, basisFun_eq_stdReVec,
    TauCeti.I_smul_stdReVec, smul_eq_mul, smul_eq_mul]

private lemma fderiv_coord_apply {n : ℕ} (k : Fin n) (z v : Fin n → ℂ) :
    fderiv ℝ (fun w : Fin n → ℂ ↦ w k) z v = v k := by
  let p : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) k
  change fderiv ℝ p z v = v k
  rw [p.fderiv]
  rfl

private lemma fderiv_conj_coord_apply {n : ℕ} (k : Fin n) (z v : Fin n → ℂ) :
    fderiv ℝ (fun w : Fin n → ℂ ↦ star (w k)) z v = star (v k) := by
  let p : (Fin n → ℂ) →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) k)
  change fderiv ℝ p z v = star (v k)
  rw [p.fderiv]
  rfl

private lemma wirtingerDel_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin n)) i (fun w ↦ w j) z =
      if j = i then 1 else 0 := by
  rw [wirtingerDel_eq_wirtDel, TauCeti.wirtDel_def, fderiv_coord_apply, fderiv_coord_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  · simp [h]

private lemma wirtingerDelBar_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin n)) i (fun w ↦ w j) z = 0 := by
  rw [wirtingerDelBar_eq_wirtDelBar, TauCeti.wirtDelBar_def, fderiv_coord_apply, fderiv_coord_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
    ring_nf
    simp [Complex.I_sq]
  · simp [h]

private lemma wirtingerDel_conj_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin n)) i (fun w ↦ star (w j)) z = 0 := by
  rw [wirtingerDel_eq_wirtDel, TauCeti.wirtDel_def, fderiv_conj_coord_apply,
    fderiv_conj_coord_apply, TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte, Complex.star_def, map_one, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  · simp [h]

private lemma wirtingerDelBar_conj_coord {n : ℕ} (i j : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin n)) i (fun w ↦ star (w j)) z =
      if j = i then 1 else 0 := by
  rw [wirtingerDelBar_eq_wirtDelBar, TauCeti.wirtDelBar_def, fderiv_conj_coord_apply,
    fderiv_conj_coord_apply, TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte, Complex.star_def, map_one, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  · simp [h]

private lemma differentiableAt_fsR2_complex {n : ℕ} (z : Fin n → ℂ) :
    DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ (TauCeti.fsR2 w : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z ((contDiff_fsR2 n).differentiable (by simp) z)

private lemma differentiableAt_fsR2_inv_complex {n : ℕ} (z : Fin n → ℂ) :
    DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ (TauCeti.fsR2 w : ℂ)⁻¹) z := by
  have hne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
  have hinv : DifferentiableAt ℝ (fun t : ℂ ↦ t⁻¹) (TauCeti.fsR2 z : ℂ) :=
    (hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ |>.differentiableAt
  exact hinv.comp z (differentiableAt_fsR2_complex z)

private lemma wirtingerDel_fsR2_complex {n : ℕ} (i : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin n)) i
      (fun w ↦ (TauCeti.fsR2 w : ℂ)) z = star (z i) := by
  let b := Pi.basisFun ℂ (Fin n)
  have hcoord (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) k).differentiableAt
  have hconj (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ star (w k)) z :=
    Complex.conjCLE.differentiableAt.comp z (hcoord k)
  have hsum : (fun w : Fin n → ℂ ↦ (TauCeti.fsR2 w : ℂ)) =
      fun w ↦ (1 : ℂ) + ∑ k : Fin n, w k * star (w k) := by
    funext w
    simp [TauCeti.fsR2_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfdiff : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ ∑ k : Fin n, w k * star (w k)) z :=
    DifferentiableAt.fun_sum fun k _ ↦ (hcoord k).fun_mul (hconj k)
  rw [hsum, TauCeti.wirtingerDel_add b i (differentiableAt_const (1 : ℂ)) hfdiff,
    TauCeti.wirtingerDel_const, zero_add,
    TauCeti.wirtingerDel_sum b i Finset.univ (fun k _ ↦ (hcoord k).fun_mul (hconj k))]
  have hterm (k : Fin n) :
      TauCeti.wirtingerDel b i (fun w ↦ w k * star (w k)) z =
        (if k = i then 1 else 0) * star (z k) := by
    rw [TauCeti.wirtingerDel_mul b i (hcoord k) (hconj k), wirtingerDel_coord,
      wirtingerDel_conj_coord, mul_zero, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma wirtingerDelBar_fsR2_complex {n : ℕ} (j : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin n)) j
      (fun w ↦ (TauCeti.fsR2 w : ℂ)) z = z j := by
  let b := Pi.basisFun ℂ (Fin n)
  have hdiff := differentiableAt_fsR2_complex z
  have hre : (fun w : Fin n → ℂ ↦ star ((TauCeti.fsR2 w : ℂ))) =
      fun w ↦ (TauCeti.fsR2 w : ℂ) := by
    funext w; simp
  have hstar := TauCeti.star_wirtingerDel b j hdiff
  rw [hre, wirtingerDel_fsR2_complex] at hstar
  simpa using hstar.symm

private lemma wirtingerDelBar_log_fsR2 {n : ℕ} (j : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin n)) j
      (fun w ↦ (fubiniStudyPotential n w : ℂ)) z = z j / (TauCeti.fsR2 z : ℂ) := by
  let b := Pi.basisFun ℂ (Fin n)
  have hlog : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ (fubiniStudyPotential n w : ℂ)) z :=
    ((fubiniStudyPotential n).contMDiff.mdifferentiable (by simp) z |>
      mdifferentiableAt_iff_differentiableAt.mp |> Complex.ofRealCLM.differentiableAt.comp z)
  have hst := TauCeti.star_wirtingerDel b j hlog
  have hconj : (fun w : Fin n → ℂ ↦ star (fubiniStudyPotential n w : ℂ)) =
      fun w ↦ (fubiniStudyPotential n w : ℂ) := by
    funext w; simp
  rw [hconj] at hst
  have hdel : TauCeti.wirtingerDel b j (fun w ↦ (fubiniStudyPotential n w : ℂ)) z =
      star (z j) / (TauCeti.fsR2 z : ℂ) := by
    have hr := (contDiff_fsR2 n).differentiable (by simp) z
    rw [wirtingerDel_eq_wirtDel, fubiniStudyPotential_def]
    rw [TauCeti.wirtDel_ofReal_log hr (TauCeti.fsR2_pos z) j]
    rw [← wirtingerDel_eq_wirtDel, wirtingerDel_fsR2_complex, div_eq_mul_inv, mul_comm]
  rw [← hst, hdel]
  simp [div_eq_mul_inv]

private lemma wirtingerDel_fsR2_inv_complex {n : ℕ} (i : Fin n) (z : Fin n → ℂ) :
    TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin n)) i
      (fun w ↦ (TauCeti.fsR2 w : ℂ)⁻¹) z =
      -star (z i) / (TauCeti.fsR2 z : ℂ) ^ 2 := by
  let b := Pi.basisFun ℂ (Fin n)
  have hdiff := differentiableAt_fsR2_complex z
  have hinv := differentiableAt_fsR2_inv_complex z
  have hmul_one : (fun w : Fin n → ℂ ↦ (TauCeti.fsR2 w : ℂ) * (TauCeti.fsR2 w : ℂ)⁻¹) =
      fun _ ↦ (1 : ℂ) := by
    funext w
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero w))
  have h0 : TauCeti.wirtingerDel b i
      (fun w ↦ (TauCeti.fsR2 w : ℂ) * (TauCeti.fsR2 w : ℂ)⁻¹) z = 0 := by
    rw [hmul_one, TauCeti.wirtingerDel_const]
  rw [TauCeti.wirtingerDel_mul b i hdiff hinv, wirtingerDel_fsR2_complex] at h0
  have hne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
  have hsol : (TauCeti.fsR2 z : ℂ) *
      TauCeti.wirtingerDel b i (fun w ↦ (TauCeti.fsR2 w : ℂ)⁻¹) z =
      -(star (z i) * (TauCeti.fsR2 z : ℂ)⁻¹) :=
    eq_neg_of_add_eq_zero_right h0
  calc TauCeti.wirtingerDel b i (fun w ↦ (TauCeti.fsR2 w : ℂ)⁻¹) z
      = ((TauCeti.fsR2 z : ℂ)⁻¹) *
          ((TauCeti.fsR2 z : ℂ) *
            TauCeti.wirtingerDel b i (fun w ↦ (TauCeti.fsR2 w : ℂ)⁻¹) z) := by
        field_simp [hne]
    _ = ((TauCeti.fsR2 z : ℂ)⁻¹) * (-(star (z i) * (TauCeti.fsR2 z : ℂ)⁻¹)) := by rw [hsol]
    _ = -star (z i) / (TauCeti.fsR2 z : ℂ) ^ 2 := by
        field_simp [hne]

/-- Second-order mixed Wirtinger derivative of the local Fubini–Study Kähler potential
`log(1 + ‖z‖²)` equals `fubiniStudyHermitianMatrix n z i j`. -/
theorem wirtingerDel_wirtingerDelBar_fubiniStudyPotential (n : ℕ) (z : Fin n → ℂ)
    (i j : Fin n) :
    TauCeti.wirtingerDel (Pi.basisFun ℂ (Fin n)) i
      (TauCeti.wirtingerDelBar (Pi.basisFun ℂ (Fin n)) j
        (fun w ↦ (fubiniStudyPotential n w : ℂ))) z =
      fubiniStudyHermitianMatrix n z i j := by
  let b := Pi.basisFun ℂ (Fin n)
  have hbar_eq : TauCeti.wirtingerDelBar b j (fun w ↦ (fubiniStudyPotential n w : ℂ)) =
      fun w ↦ w j * (TauCeti.fsR2 w : ℂ)⁻¹ := by
    funext w
    rw [wirtingerDelBar_log_fsR2, div_eq_mul_inv]
  have hcoord : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w j) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt
  have hinv := differentiableAt_fsR2_inv_complex z
  have hne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
  rw [hbar_eq, TauCeti.wirtingerDel_mul b i hcoord hinv, wirtingerDel_coord,
    wirtingerDel_fsR2_inv_complex, fubiniStudyHermitianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    field_simp [hne]
    ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, zero_mul, zero_add, zero_sub]
    field_simp [hne]

end PotentialAndHessian

section LocalKahlerAndRicci

/-- On every standard affine chart `(affineChart k).symm : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ)`,
the pullback of `TauCeti.fubiniStudyKahlerForm n` equals `TauCeti.realIDelDelBar` applied to the
local Kähler potential `z ↦ log(1 + ‖z‖²)`. -/
theorem mpullback_affineChart_symm_fubiniStudyKahlerForm_eq_realIDelDelBar (n : ℕ)
    (k : Fin (n + 1)) :
    TauCeti.SmoothForm.mpullback (Projectivization.affineChart (K := ℂ) k).symm
        (TauCeti.contMDiff_affineChart_symm_real k (∞ : ℕ∞ω)) (TauCeti.fubiniStudyKahlerForm n) =
      TauCeti.realIDelDelBar (Fin n → ℂ) (fubiniStudyPotential n) := by
  let ψ : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) := (Projectivization.affineChart (K := ℂ) k).symm
  let ωk : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) :=
    TauCeti.SmoothForm.mpullback ψ
      (TauCeti.contMDiff_affineChart_symm_real k (∞ : ℕ∞ω)) (TauCeti.fubiniStudyKahlerForm n)
  let σk : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) :=
    TauCeti.realIDelDelBar (Fin n → ℂ) (fubiniStudyPotential n)
  have hψ_hol : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) ψ :=
    TauCeti.isLocalDiffeomorph_affineChart_symm k
  have hωk_kahler : ωk.IsKahler (Fin n → ℂ) :=
    (TauCeti.isKahler_fubiniStudyKahlerForm n).mpullback_of_isLocalDiffeomorph hψ_hol
  have hωk_inv (z : Fin n → ℂ) (u v : Fin n → ℂ) :
      ωk.1 z ![Complex.I • u, Complex.I • v] = ωk.1 z ![u, v] :=
    TauCeti.SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant hωk_kahler.invariant z u v
  have hσk_inv (z : Fin n → ℂ) (u v : Fin n → ℂ) :
      σk.1 z ![Complex.I • u, Complex.I • v] = σk.1 z ![u, v] :=
    TauCeti.SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant
      (TauCeti.invariant_realIDelDelBar (fubiniStudyPotential n)) z u v
  let b := Pi.basisFun ℂ (Fin n)
  refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
  let ηω : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := ωk.1 z
  let ησ : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := σk.1 z
  change ηω v = ησ v
  refine DFunLike.congr_fun
    (TauCeti.eq_of_hermMatrixOfForm_eq b (hωk_inv z) (hσk_inv z) ?_) v
  ext i j
  have hz_target : z ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) z).target := by
    simp
  have hω_herm : TauCeti.hermMatrixOfForm b (ωk.1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) i j =
      2 * fubiniStudyHermitianMatrix n z i j := by
    have h1 : TauCeti.hermMatrixOfForm b (ωk.1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) i j =
        (ηω ![b i, Complex.I • b j] : ℂ) - Complex.I * (ηω ![b i, b j] : ℂ) := rfl
    rw [h1]
    have heval (u w : Fin n → ℂ) :
        (ηω ![u, w] : ℂ) =
          (ωk.eval₂ z ((NormedSpace.fromTangentSpace z).symm u)
            ((NormedSpace.fromTangentSpace z).symm w) : ℂ) := by
      rw [TauCeti.SmoothBundleForm.eval₂_apply]
      rfl
    rw [heval, heval]
    rw [TauCeti.mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂,
      TauCeti.mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂]
    have hft (u : Fin n → ℂ) :
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) = u := rfl
    rw [hft, hft, hft]
    rw [TauCeti.fsHerm_smul_right, Complex.conj_I]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, zero_add, neg_neg, Complex.ofReal_neg, mul_neg,
      sub_neg_eq_add]
    have hfs : TauCeti.fsHerm z (b i) (b j) =
        2 * (((if i = j then (TauCeti.fsR2 z : ℂ) else 0) - star (z i) * z j) /
          (TauCeti.fsR2 z : ℂ) ^ 2) := by
      rw [TauCeti.fsHerm_def]
      have hii : TauCeti.fsHinner (b i) (b j) = if i = j then 1 else 0 := by
        rw [TauCeti.fsHinner_def]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp [b]
          · intro r _ hri; simp [b, hri]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [b, hij]
          · simp [b, hri]
      have hiz : TauCeti.fsHinner (b i) z = star (z i) := by
        rw [TauCeti.fsHinner_def, Finset.sum_eq_single i]
        · simp [b]
        · intro r _ hri; simp [b, hri]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hzj : TauCeti.fsHinner z (b j) = z j := by
        rw [TauCeti.fsHinner_def, Finset.sum_eq_single j]
        · simp [b]
        · intro r _ hrj; simp [b, hrj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hii, hiz, hzj]
      have hne : (TauCeti.fsR2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> field_simp [hne]; ring
    rw [mul_comm Complex.I, Complex.re_add_im, hfs]
    rfl
  have hσ_herm : TauCeti.hermMatrixOfForm b (σk.1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) i j =
      2 * fubiniStudyHermitianMatrix n z i j := by
    have hself : TauCeti.hermMatrixOfForm b (σk.1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) i j =
        TauCeti.chartHerm b σk z z i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j)
        (by simpa using (TauCeti.chartHerm_self b σk z).symm)
    rw [hself]
    have hdd := TauCeti.chartHerm_realIDelDelBar b (fubiniStudyPotential n) z hz_target i j
    have hsymm : (fun y ↦ ((fubiniStudyPotential n ((extChartAt 𝓘(ℝ, Fin n → ℂ) z).symm y) : ℝ) :
        ℂ)) = fun y ↦ (fubiniStudyPotential n y : ℂ) := by
      simp
    rw [hsymm] at hdd
    rw [hdd, wirtingerDel_wirtingerDelBar_fubiniStudyPotential]
  exact hω_herm.trans hσ_herm.symm

/-- Specialization of `proskuryakovMatrix` giving `fubiniStudyHermitianMatrix n z`:
`x i = (1 + ‖z‖² - |z_i|²) / (1 + ‖z‖²)²`, `a i = -conj(z_i) / (1 + ‖z‖²)²`, and `b j = z_j`.
Note that unlike `arXiv:2201.13225v1` lines 185–187, only `a i` (not `b j`) carries the
denominator `(1 + ‖z‖²)²`. -/
theorem fubiniStudyHermitianMatrix_eq_proskuryakovMatrix (n : ℕ) (z : Fin n → ℂ) :
    fubiniStudyHermitianMatrix n z =
      proskuryakovMatrix
        (fun i ↦ ((TauCeti.fsR2 z : ℂ) - star (z i) * z i) / (TauCeti.fsR2 z : ℂ) ^ 2)
        (fun i ↦ -star (z i) / (TauCeti.fsR2 z : ℂ) ^ 2)
        z := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [fubiniStudyHermitianMatrix_apply, proskuryakovMatrix_apply_same]
  · simp [fubiniStudyHermitianMatrix_apply, proskuryakovMatrix_apply_of_ne, hij, neg_div]
    ring

/-- Determinant of the Fubini–Study coordinate Hermitian matrix via Proskuryakov's Formula
`\eqref{eq:1}` (`det_proskuryakovMatrix_div`): `det H(z) = (1 + ‖z‖²) ^ (-(n + 1))`. -/
theorem det_fubiniStudyHermitianMatrix (n : ℕ) (z : Fin n → ℂ) :
    (fubiniStudyHermitianMatrix n z).det = ((TauCeti.fsR2 z : ℂ) ^ (n + 1))⁻¹ := by
  let r : ℂ := (TauCeti.fsR2 z : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (TauCeti.fsR2_ne_zero z)
  let x : Fin n → ℂ := fun i ↦ (r - star (z i) * z i) / r ^ 2
  let a : Fin n → ℂ := fun i ↦ -star (z i) / r ^ 2
  have hdiag (k : Fin n) : x k - a k * z k = r⁻¹ := by
    dsimp only [x, a]
    field_simp [hr]
    ring
  have hx : ∀ k : Fin n, x k - a k * z k ≠ 0 := fun k ↦ by
    rw [hdiag k]
    exact inv_ne_zero hr
  rw [fubiniStudyHermitianMatrix_eq_proskuryakovMatrix]
  change (proskuryakovMatrix x a z).det = _
  rw [det_proskuryakovMatrix_div hx]
  have hprod : ∏ k : Fin n, (x k - a k * z k) = (r ^ n)⁻¹ := by
    simp_rw [hdiag]
    rw [Finset.prod_const, Finset.card_fin, inv_pow]
  have hsum : ∑ k : Fin n, (a k * z k) / (x k - a k * z k) =
      -(∑ k : Fin n, ((‖z k‖ ^ 2 : ℝ) : ℂ)) / r := by
    have hterm (k : Fin n) : (a k * z k) / (x k - a k * z k) =
        -((‖z k‖ ^ 2 : ℝ) : ℂ) / r := by
      rw [hdiag k]
      dsimp only [a]
      have hsq : star (z k) * z k = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (-star (z k) / r ^ 2 * z k) / r⁻¹
          = -(star (z k) * z k) / r := by field_simp [hr]
        _ = -((‖z k‖ ^ 2 : ℝ) : ℂ) / r := by rw [hsq]
    simp_rw [hterm, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  have hr_eq : r = 1 + ∑ k : Fin n, ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [r, TauCeti.fsR2_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum]
  rw [hprod, hsum]
  have hone : 1 + -(∑ k : Fin n, ((‖z k‖ ^ 2 : ℝ) : ℂ)) / r = r⁻¹ := by
    have hs : ∑ k : Fin n, ((‖z k‖ ^ 2 : ℝ) : ℂ) = r - 1 := by
      rw [hr_eq]
      ring
    rw [hs]
    field_simp [hr]
    ring
  rw [hone, pow_succ, mul_inv]

/-- Local Ricci identity on each standard affine chart `U_k`: pulling back
`fubiniStudyKahlerForm n` along `(affineChart k).symm` satisfies `ricciForm = (n + 1) • ωk`,
obtained via `chartHerm_ricciForm` and `det_fubiniStudyHermitianMatrix`. -/
theorem ricciForm_mpullback_affineChart_symm (n : ℕ) (k : Fin (n + 1)) :
    let ωk : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) :=
      TauCeti.SmoothForm.mpullback (Projectivization.affineChart (K := ℂ) k).symm
        (TauCeti.contMDiff_affineChart_symm_real k (∞ : ℕ∞ω)) (TauCeti.fubiniStudyKahlerForm n)
    have hωk : TauCeti.SmoothTwoForm.IsKahler (Fin n → ℂ) ωk :=
      (TauCeti.isKahler_fubiniStudyKahlerForm n).mpullback_of_isLocalDiffeomorph
        (TauCeti.isLocalDiffeomorph_affineChart_symm k)
    hωk.ricciForm = ((n : ℝ) + 1) • ωk := by
  intro ωk hωk
  let b := Pi.basisFun ℂ (Fin n)
  have hρ_inv (z : Fin n → ℂ) (u v : Fin n → ℂ) :
      hωk.ricciForm.1 z ![Complex.I • u, Complex.I • v] = hωk.ricciForm.1 z ![u, v] :=
    TauCeti.SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant hωk.invariant_ricciForm z u v
  have hω_inv (z : Fin n → ℂ) (u v : Fin n → ℂ) :
      (((n : ℝ) + 1) • ωk).1 z ![Complex.I • u, Complex.I • v] =
        (((n : ℝ) + 1) • ωk).1 z ![u, v] :=
    TauCeti.SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant
      (hωk.invariant.smul ((n : ℝ) + 1)) z u v
  have hchart_eq (z w : Fin n → ℂ) :
      TauCeti.chartHerm b ωk z w = (2 : ℂ) • fubiniStudyHermitianMatrix n w := by
    have hω_eq : ωk = TauCeti.realIDelDelBar (Fin n → ℂ) (fubiniStudyPotential n) :=
      mpullback_affineChart_symm_fubiniStudyKahlerForm_eq_realIDelDelBar n k
    have hw_target : w ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) z).target := by
      simp
    ext i j
    rw [hω_eq, TauCeti.chartHerm_realIDelDelBar b (fubiniStudyPotential n) z hw_target i j]
    have hsymm : (fun y ↦ ((fubiniStudyPotential n ((extChartAt 𝓘(ℝ, Fin n → ℂ) z).symm y) : ℝ) :
        ℂ)) = fun y ↦ (fubiniStudyPotential n y : ℂ) := by
      simp
    rw [hsymm, wirtingerDel_wirtingerDelBar_fubiniStudyPotential]
    simp [Matrix.smul_apply]
  have hdet_re (z w : Fin n → ℂ) :
      (TauCeti.chartHerm b ωk z w).det.re =
        (2 : ℝ) ^ n * ((TauCeti.fsR2 w) ^ (n + 1))⁻¹ := by
    rw [hchart_eq z w, Matrix.det_smul, Fintype.card_fin, det_fubiniStudyHermitianMatrix]
    have hcoe : (2 : ℂ) ^ n * ((TauCeti.fsR2 w : ℂ) ^ (n + 1))⁻¹ =
        (((2 : ℝ) ^ n * ((TauCeti.fsR2 w) ^ (n + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoe, Complex.ofReal_re]
  refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
  change (hωk.ricciForm.1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) v =
    ((((n : ℝ) + 1) • ωk).1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) v
  refine DFunLike.congr_fun
    (TauCeti.eq_of_hermMatrixOfForm_eq b (hρ_inv z) (hω_inv z) ?_) v
  ext i j
  have hz_target : z ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) z).target := by
    simp
  have hselfL :
      TauCeti.hermMatrixOfForm b (hωk.ricciForm.1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) i j =
        TauCeti.chartHerm b hωk.ricciForm z z i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j)
      (by simpa using (TauCeti.chartHerm_self b hωk.ricciForm z).symm)
  have hselfR :
      TauCeti.hermMatrixOfForm b
          ((((n : ℝ) + 1) • ωk).1 z : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) i j =
        TauCeti.chartHerm b (((n : ℝ) + 1) • ωk) z z i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j)
      (by simpa using (TauCeti.chartHerm_self b (((n : ℝ) + 1) • ωk) z).symm)
  rw [hselfL, hselfR, TauCeti.chartHerm_smul, Matrix.smul_apply, smul_eq_mul,
    hchart_eq z z, Matrix.smul_apply, smul_eq_mul,
    hωk.chartHerm_ricciForm b z hz_target i j]
  have hlog_eq (w : Fin n → ℂ) :
      (Real.log (TauCeti.chartHerm b ωk z w).det.re : ℂ) =
        ((n : ℂ) * (Real.log 2 : ℂ)) +
          (-((n : ℂ) + 1)) * (fubiniStudyPotential n w : ℂ) := by
    rw [hdet_re z w]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfs_pos : (0 : ℝ) < (TauCeti.fsR2 w) ^ (n + 1) := pow_pos (TauCeti.fsR2_pos w) (n + 1)
    rw [Real.log_mul h2pos.ne' (inv_ne_zero hfs_pos.ne'), Real.log_pow, Real.log_inv, Real.log_pow]
    push_cast
    rw [fubiniStudyPotential_apply]
    ring
  have hlog_fn : (fun w ↦ (Real.log (TauCeti.chartHerm b ωk z w).det.re : ℂ)) =
      fun w ↦ ((n : ℂ) * (Real.log 2 : ℂ)) +
        (-((n : ℂ) + 1)) * (fubiniStudyPotential n w : ℂ) :=
    funext hlog_eq
  have hpot_diff (w : Fin n → ℂ) :
      DifferentiableAt ℝ (fun y : Fin n → ℂ ↦ (fubiniStudyPotential n y : ℂ)) w :=
    Complex.ofRealCLM.differentiableAt.comp w
      (mdifferentiableAt_iff_differentiableAt.mp
        ((fubiniStudyPotential n).contMDiff.mdifferentiable (by simp) w))
  have hbar_fn :
      TauCeti.wirtingerDelBar b j
          (fun w ↦ (Real.log (TauCeti.chartHerm b ωk z w).det.re : ℂ)) =
        fun w ↦ (-((n : ℂ) + 1)) *
          TauCeti.wirtingerDelBar b j (fun y ↦ (fubiniStudyPotential n y : ℂ)) w := by
    funext w
    rw [hlog_fn, TauCeti.wirtingerDelBar_add b j (differentiableAt_const _)
        ((hpot_diff w).const_mul _),
      TauCeti.wirtingerDelBar_const, zero_add,
      TauCeti.wirtingerDelBar_const_mul b j _ (hpot_diff w)]
  have hbar_diff : DifferentiableAt ℝ
      (TauCeti.wirtingerDelBar b j (fun y ↦ (fubiniStudyPotential n y : ℂ))) z := by
    have hrew : TauCeti.wirtingerDelBar b j (fun y ↦ (fubiniStudyPotential n y : ℂ)) =
        fun y ↦ y j * (TauCeti.fsR2 y : ℂ)⁻¹ := by
      funext y
      rw [wirtingerDelBar_log_fsR2, div_eq_mul_inv]
    rw [hrew]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) j).differentiableAt.mul
      (differentiableAt_fsR2_inv_complex z)
  rw [hbar_fn, TauCeti.wirtingerDel_const_mul b i _ hbar_diff,
    wirtingerDel_wirtingerDelBar_fubiniStudyPotential]
  push_cast
  ring

end LocalKahlerAndRicci

section GlobalKahlerEinstein

/-- **Main theorem (`arXiv:2201.13225v1`)**: Complex projective space `ℙ ℂ (Fin (n + 1) → ℂ)`
equipped with the Fubini–Study Kähler form `TauCeti.fubiniStudyKahlerForm n` is Kähler–Einstein with
Einstein constant `n + 1`. -/
theorem isKahlerEinstein_fubiniStudyKahlerForm (n : ℕ) :
    (TauCeti.isKahler_fubiniStudyKahlerForm n).IsKahlerEinstein ((n : ℝ) + 1) := by
  rw [TauCeti.SmoothTwoForm.IsKahler.isKahlerEinstein_iff]
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  obtain ⟨k, hx⟩ := Projectivization.exists_mem_affineOpen x
  let ψ : (Fin n → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ) := (Projectivization.affineChart (K := ℂ) k).symm
  let z : Fin n → ℂ := Projectivization.affineChart k x
  have hzx : ψ z = x := (Projectivization.affineChart (K := ℂ) k).left_inv
    (by simpa [Projectivization.affineChart_source] using hx)
  have hψ_hol : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (∞ : ℕ∞ω) ψ :=
    TauCeti.isLocalDiffeomorph_affineChart_symm k
  have hψR : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (∞ : ℕ∞ω) ψ :=
    hψ_hol.restrictScalars ℝ
  let ωk : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) :=
    TauCeti.SmoothForm.mpullback ψ
      (TauCeti.contMDiff_affineChart_symm_real k (∞ : ℕ∞ω)) (TauCeti.fubiniStudyKahlerForm n)
  have hωk : TauCeti.SmoothTwoForm.IsKahler (Fin n → ℂ) ωk :=
    (TauCeti.isKahler_fubiniStudyKahlerForm n).mpullback_of_isLocalDiffeomorph hψ_hol
  have hric_nat : hωk.ricciForm =
      TauCeti.SmoothForm.mpullback ψ (TauCeti.contMDiff_affineChart_symm_real k (∞ : ℕ∞ω))
        (TauCeti.isKahler_fubiniStudyKahlerForm n).ricciForm :=
    (TauCeti.isKahler_fubiniStudyKahlerForm n).ricciForm_mpullback_of_isLocalDiffeomorph hψ_hol
  have hloc : hωk.ricciForm = ((n : ℝ) + 1) • ωk := ricciForm_mpullback_affineChart_symm n k
  have hchart (y : ℙ ℂ (Fin (n + 1) → ℂ)) (hy : ψ z = y)
      (u₁ v₁ : TangentSpace 𝓘(ℝ, Fin n → ℂ) y) :
      (TauCeti.isKahler_fubiniStudyKahlerForm n).ricciForm.eval₂ y u₁ v₁ =
        (((n : ℝ) + 1) • TauCeti.fubiniStudyKahlerForm n).eval₂ y u₁ v₁ := by
    subst hy
    have hinv := hψR.isInvertible_mfderiv (by simp) z
    obtain ⟨u₀, rfl⟩ := hinv.surjective u₁
    obtain ⟨v₀, rfl⟩ := hinv.surjective v₁
    have hev := congrArg (fun α : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ↦
        α.eval₂ z u₀ v₀) hloc
    rw [hric_nat, TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothForm.eval₂_smul,
      TauCeti.SmoothForm.eval₂_mpullback, smul_eq_mul] at hev
    rw [TauCeti.SmoothForm.eval₂_smul, smul_eq_mul]
    exact hev
  exact hchart x hzx u v

end GlobalKahlerEinstein

end

end Papers.arxiv_2201_13225

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Kumar Vijay Mishra,
   Arian Eamaz, Mojtaba Soltanalian, "Cramer-Rao Lower Bound Optimization for Hidden Moving
   Target Sensing via Multi-IRS-Aided Radar", arXiv:2210.05812 (v1),
   https://arxiv.org/abs/2210.05812, DOI: https://doi.org/10.1109/LSP.2022.3224681. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2210_05812.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Slepian–Bangs Formula and Mean Observation Derivatives

This module formalizes the first half of Section III (`\label{sec_2}`, lines 213–263) of
Esmaeilbeig, Mishra, Eamaz, and Soltanalian (`arXiv:2210.05812v1`), defining the real-to-complex
back-scattering parameterization `\boldsymbol{\alpha} = \boldsymbol{\alpha}_R + \mathrm{j}
\boldsymbol{\alpha}_I`, the general and constant-covariance Slepian–Bangs Fisher information
matrix (FIM) entries, the exact entrywise partial derivatives of the mean
observation vector `\boldsymbol{\mu} = \mathbf{A}(\boldsymbol{\nu})\boldsymbol{\alpha}` with
respect to `\alpha_{R_k}`, `\alpha_{I_k}`, and `\nu_k`,
and the Kronecker-product factorization of the Doppler partial derivatives via the horizontal
block derivative matrix `\dot{\mathbf{A}}`.

## Main declarations

- `Papers.arxiv_2210_05812.complexParam`: real-to-complex back-scattering vector
  `\boldsymbol{\alpha} = \boldsymbol{\alpha}_R + \mathrm{j}\boldsymbol{\alpha}_I`.
- `Papers.arxiv_2210_05812.slepianBangsGeneralEntry`,
  `Papers.arxiv_2210_05812.slepianBangsEntry`: general Slepian–Bangs FIM entry and its
  constant-covariance specialization.
- `Papers.arxiv_2210_05812.sensingDerivCol`,
  `Papers.arxiv_2210_05812.hasDerivAt_mean_alphaRe`,
  `Papers.arxiv_2210_05812.hasDerivAt_mean_alphaIm`,
  `Papers.arxiv_2210_05812.hasDerivAt_mean_nu`: exact entrywise partial derivatives of
  `\boldsymbol{\mu}(\boldsymbol{\alpha}_R, \boldsymbol{\alpha}_I, \boldsymbol{\nu})`.
- `Papers.arxiv_2210_05812.sensingDerivMatrix`,
  `Papers.arxiv_2210_05812.meanDerivNu_eq_sensingDerivMatrix_mulVec`,
  `Papers.arxiv_2210_05812.meanDerivNu_eq_sensingDerivMatrix_mulVec_comm`: horizontal block
  derivative matrix `\dot{\mathbf{A}}` and Kronecker representations of
  `\partial\boldsymbol{\mu}/\partial\nu_k`.

## Source correspondence

Corresponds to `CRLB_IRS.tex` (`\label{sec_2}`, lines 219–263):
- Line 220: `complexParam`.
- `\label{eq:slepian}` (lines 247–251, 271): `slepianBangsGeneralEntry`, `slepianBangsEntry`,
  `slepianBangsGeneralEntry_of_derivR_zero`.
- `\label{eq::ai}` (lines 253–256): `hasDerivAt_mean_alphaRe`, `hasDerivAt_mean_alphaIm`.
- `\label{eq::nu}` (lines 258–262): `sensingDerivCol`, `hasDerivAt_mean_nu`, `sensingDerivMatrix`,
  `meanDerivNu_eq_sensingDerivMatrix_mulVec`, `meanDerivNu_eq_sensingDerivMatrix_mulVec_comm`.

## Formalization notes

None in the formulas formalized in this module; see `FisherInformation.lean` and
`Papers/arxiv_2210_05812/README.md` (`## Formalization Notes`) for dimension and subscript notes
on Theorem 1.
-/

public section

open Complex Matrix
open scoped BigOperators

namespace Papers.arxiv_2210_05812

/-! ### 1. Parameter Encoding and Slepian–Bangs FIM Formula -/

/-- Complex target back-scattering vector `\boldsymbol{\alpha} = \boldsymbol{\alpha}_R +
\mathrm{j} \boldsymbol{\alpha}_I` reconstructed from its real and imaginary parts. -/
def complexParam {K : ℕ} (αR αI : Fin (K + 1) → ℝ) : Fin (K + 1) → ℂ :=
  fun k ↦ (αR k : ℂ) + Complex.I * (αI k : ℂ)

/-- Definitional expansion of `complexParam`. -/
lemma complexParam_def {K : ℕ} (αR αI : Fin (K + 1) → ℝ) :
    complexParam αR αI = fun k ↦ (αR k : ℂ) + Complex.I * (αI k : ℂ) := by
  unfold complexParam; rfl

/-- Entrywise evaluation of `complexParam`. -/
@[simp, grind =]
lemma complexParam_apply {K : ℕ} (αR αI : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    complexParam αR αI k = (αR k : ℂ) + Complex.I * (αI k : ℂ) := by
  unfold complexParam; rfl

/-- General Slepian–Bangs Fisher information matrix entry (`\label{eq:slepian}`, lines 249–250):
`[\mathbf{F}]_{mn} = \mathrm{Tr}(\mathbf{R}^{-1}(\partial\mathbf{R}/\partial\zeta_m)
\mathbf{R}^{-1}(\partial\mathbf{R}/\partial\zeta_n)) +
2\Re\{(\partial\boldsymbol{\mu}/\partial\zeta_m)^{\mathrm{H}} \mathbf{R}^{-1}
(\partial\boldsymbol{\mu}/\partial\zeta_n)\}`. -/
noncomputable def slepianBangsGeneralEntry {N : ℕ} (R dR_m dR_n : Matrix (Fin N) (Fin N) ℂ)
    (dμ_m dμ_n : Fin N → ℂ) : ℝ :=
  (R⁻¹ * dR_m * R⁻¹ * dR_n).trace.re + 2 * (star dμ_m ⬝ᵥ (R⁻¹ *ᵥ dμ_n)).re

/-- Definitional expansion of `slepianBangsGeneralEntry`. -/
lemma slepianBangsGeneralEntry_def {N : ℕ} (R dR_m dR_n : Matrix (Fin N) (Fin N) ℂ)
    (dμ_m dμ_n : Fin N → ℂ) :
    slepianBangsGeneralEntry R dR_m dR_n dμ_m dμ_n =
      (R⁻¹ * dR_m * R⁻¹ * dR_n).trace.re + 2 * (star dμ_m ⬝ᵥ (R⁻¹ *ᵥ dμ_n)).re := by
  unfold slepianBangsGeneralEntry; rfl

/-- Constant-covariance Slepian–Bangs Fisher information entry
`[\mathbf{F}]_{mn} = 2 \Re \{ (\partial \boldsymbol{\mu} / \partial \zeta_m)^{\mathrm{H}}
\mathbf{R}^{-1} (\partial \boldsymbol{\mu} / \partial \zeta_n) \}` (line 271). -/
noncomputable def slepianBangsEntry {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (dμ_m dμ_n : Fin N → ℂ) : ℝ :=
  2 * (star dμ_m ⬝ᵥ (R⁻¹ *ᵥ dμ_n)).re

/-- Definitional expansion of `slepianBangsEntry`. -/
lemma slepianBangsEntry_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) (dμ_m dμ_n : Fin N → ℂ) :
    slepianBangsEntry R dμ_m dμ_n = 2 * (star dμ_m ⬝ᵥ (R⁻¹ *ᵥ dμ_n)).re := by
  unfold slepianBangsEntry; rfl

/-- When the noise covariance does not depend on the unknown parameters (`\partial\mathbf{R} /
\partial\zeta_m = 0`, line 271), `slepianBangsGeneralEntry` reduces to `slepianBangsEntry`. -/
theorem slepianBangsGeneralEntry_of_derivR_zero {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (dμ_m dμ_n : Fin N → ℂ) :
    slepianBangsGeneralEntry R 0 0 dμ_m dμ_n = slepianBangsEntry R dμ_m dμ_n := by
  simp [slepianBangsGeneralEntry_def, slepianBangsEntry_def]

private lemma isHermitian_inv_of_isHermitian {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R.IsHermitian) : R⁻¹.IsHermitian := by
  rw [Matrix.IsHermitian]
  by_cases hdet : IsUnit R.det
  · have hmul : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
    have hconj : R⁻¹ᴴ * R = 1 := by
      have h1 := congrArg Matrix.conjTranspose hmul
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hR.eq] at h1
    calc
      R⁻¹ᴴ = R⁻¹ᴴ * (R * R⁻¹) := by rw [hmul, Matrix.mul_one]
      _ = (R⁻¹ᴴ * R) * R⁻¹ := by rw [Matrix.mul_assoc]
      _ = R⁻¹ := by rw [hconj, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit R hdet, Matrix.conjTranspose_zero]

/-- Symmetry of the constant-covariance Slepian–Bangs entry when the noise covariance matrix
`\mathbf{R}` is Hermitian. -/
theorem slepianBangsEntry_symm {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (dμ_m dμ_n : Fin N → ℂ) :
    slepianBangsEntry R dμ_m dμ_n = slepianBangsEntry R dμ_n dμ_m := by
  have hRinv : R⁻¹.IsHermitian := isHermitian_inv_of_isHermitian hR
  rw [slepianBangsEntry_def, slepianBangsEntry_def]
  congr 1
  have hconj : star (star dμ_m ⬝ᵥ (R⁻¹ *ᵥ dμ_n)) = star dμ_n ⬝ᵥ (R⁻¹ *ᵥ dμ_m) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (R⁻¹ j i) = R⁻¹ i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hRinv.eq i j
    rw [hij]
    ring
  rw [← hconj, RCLike.star_def, Complex.conj_re]

/-! ### 2. Exact Partial Derivatives of the Mean Observation Vector -/

/-- Doppler-derivative sensing column
`\dot{\mathbf{a}}_k = h_k (\mathbf{x} \odot \dot{\mathbf{p}}(\nu_k))`. -/
noncomputable def sensingDerivCol {N : ℕ} (x : Fin N → ℂ) (h : ℂ) (ν : ℝ) : Fin N → ℂ :=
  fun n ↦ h * (x n * dopplerSteeringDeriv N ν n)

/-- Entrywise evaluation of `sensingDerivCol`. -/
@[simp, grind =]
lemma sensingDerivCol_apply {N : ℕ} (x : Fin N → ℂ) (h : ℂ) (ν : ℝ) (n : Fin N) :
    sensingDerivCol x h ν n = h * (x n * dopplerSteeringDeriv N ν n) := by
  unfold sensingDerivCol; rfl

/-- Exact partial derivative `\partial \boldsymbol{\mu} / \partial \alpha_{R_k} = \mathbf{a}_k`
of `\boldsymbol{\mu} = \mathbf{A}(\boldsymbol{\nu})(\boldsymbol{\alpha}_R + \mathrm{j}
\boldsymbol{\alpha}_I)` with respect to the `k`-th real back-scattering coefficient. -/
theorem hasDerivAt_mean_alphaRe {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν αR αI : Fin (K + 1) → ℝ) (k : Fin (K + 1)) (n : Fin N) :
    HasDerivAt
      (fun u : ℝ ↦
        (sensingMatrix x h ν *ᵥ complexParam (Function.update αR k u) αI) n)
      (sensingCol x (h k) (ν k) n) (αR k) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (K + 1))),
      HasDerivAt
        (fun u : ℝ ↦
          sensingMatrix x h ν n j * complexParam (Function.update αR k u) αI j)
        (if j = k then sensingCol x (h k) (ν k) n else 0) (αR k) := by
    intro j _
    by_cases hjk : j = k
    · subst hjk
      have hu : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) + Complex.I * (αI j : ℂ))) 1 (αR j) := by
        simpa using ((hasDerivAt_id (αR j)).ofReal_comp).add_const (Complex.I * (αI j : ℂ))
      have hm := hu.const_mul (sensingCol x (h j) (ν j) n)
      simpa [sensingMatrix_apply, complexParam_apply] using hm
    · simp only [hjk, ↓reduceIte, complexParam_apply, Function.update_of_ne hjk]
      exact hasDerivAt_const (αR k) _
  have hsum := HasDerivAt.fun_sum hterm
  simpa [Matrix.mulVec, dotProduct] using hsum

/-- Exact partial derivative `\partial \boldsymbol{\mu} / \partial \alpha_{I_k} =
\mathrm{j} \mathbf{a}_k` of `\boldsymbol{\mu} = \mathbf{A}(\boldsymbol{\nu})
(\boldsymbol{\alpha}_R + \mathrm{j} \boldsymbol{\alpha}_I)` with respect to the `k`-th imaginary
back-scattering coefficient. -/
theorem hasDerivAt_mean_alphaIm {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν αR αI : Fin (K + 1) → ℝ) (k : Fin (K + 1)) (n : Fin N) :
    HasDerivAt
      (fun u : ℝ ↦
        (sensingMatrix x h ν *ᵥ complexParam αR (Function.update αI k u)) n)
      ((Complex.I • sensingCol x (h k) (ν k)) n) (αI k) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (K + 1))),
      HasDerivAt
        (fun u : ℝ ↦
          sensingMatrix x h ν n j * complexParam αR (Function.update αI k u) j)
        (if j = k then (Complex.I • sensingCol x (h k) (ν k)) n else 0) (αI k) := by
    intro j _
    by_cases hjk : j = k
    · subst hjk
      have hu1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I (αI j) := by
        simpa using ((hasDerivAt_id (αI j)).ofReal_comp).const_mul Complex.I
      have hu : HasDerivAt (fun u : ℝ ↦ ((αR j : ℂ) + Complex.I * (u : ℂ)))
          Complex.I (αI j) :=
        hu1.const_add (αR j : ℂ)
      have hm := hu.const_mul (sensingCol x (h j) (ν j) n)
      simpa [sensingMatrix_apply, complexParam_apply, smul_eq_mul, mul_comm] using hm
    · simp only [hjk, ↓reduceIte, complexParam_apply, Function.update_of_ne hjk]
      exact hasDerivAt_const (αI k) _
  have hsum := HasDerivAt.fun_sum hterm
  simpa [Matrix.mulVec, dotProduct] using hsum

/-- Exact partial derivative `\partial \boldsymbol{\mu} / \partial \nu_k =
\alpha_k \dot{\mathbf{a}}_k` of `\boldsymbol{\mu}(\boldsymbol{\nu}) =
\mathbf{A}(\boldsymbol{\nu}) \boldsymbol{\alpha}` with respect to the `k`-th normalized Doppler
shift. -/
theorem hasDerivAt_mean_nu {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) (k : Fin (K + 1)) (n : Fin N) :
    HasDerivAt
      (fun u : ℝ ↦ (sensingMatrix x h (Function.update ν k u) *ᵥ α) n)
      ((α k • sensingDerivCol x (h k) (ν k)) n) (ν k) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (K + 1))),
      HasDerivAt
        (fun u : ℝ ↦ sensingMatrix x h (Function.update ν k u) n j * α j)
        (if j = k then (α k • sensingDerivCol x (h k) (ν k)) n else 0) (ν k) := by
    intro j _
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, sensingMatrix_apply, Function.update_self, sensingCol_apply]
      have hp := hasDerivAt_dopplerSteeringVec N (ν j) n
      have hcol : HasDerivAt
          (fun u : ℝ ↦ (h j * (x n * dopplerSteeringVec N u n)) * α j)
          ((h j * (x n * dopplerSteeringDeriv N (ν j) n)) * α j) (ν j) :=
        (((hp.const_mul (x n)).const_mul (h j)).mul_const (α j))
      simpa [sensingDerivCol_apply, smul_eq_mul, mul_comm, mul_left_comm] using hcol
    · simp only [hjk, ↓reduceIte, sensingMatrix_apply, Function.update_of_ne hjk]
      exact hasDerivAt_const (ν k) _
  have hsum := HasDerivAt.fun_sum hterm
  simpa [Matrix.mulVec, dotProduct] using hsum

/-- Horizontal block derivative matrix
`\dot{\mathbf{A}} = [\partial \mathbf{A} / \partial \nu_0, \dots,
\partial \mathbf{A} / \partial \nu_K]` of size `N \times (K + 1)^2`. -/
noncomputable def sensingDerivMatrix {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) : Matrix (Fin N) (Fin (K + 1) × Fin (K + 1)) ℂ :=
  fun n p ↦ if p.1 = p.2 then sensingDerivCol x (h p.2) (ν p.2) n else 0

/-- Definitional expansion of `sensingDerivMatrix`. -/
lemma sensingDerivMatrix_def {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) :
    sensingDerivMatrix x h ν =
      fun n p ↦ if p.1 = p.2 then sensingDerivCol x (h p.2) (ν p.2) n else 0 := by
  unfold sensingDerivMatrix; rfl

/-- Entrywise evaluation of `sensingDerivMatrix`. -/
@[simp, grind =]
lemma sensingDerivMatrix_apply {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (n : Fin N) (j k : Fin (K + 1)) :
    sensingDerivMatrix x h ν n (j, k) =
      if j = k then sensingDerivCol x (h k) (ν k) n else 0 := by
  unfold sensingDerivMatrix; rfl

/-- Kronecker-product factorization of the Doppler partial derivative:
`\alpha_k \dot{\mathbf{a}}_k = \dot{\mathbf{A}} (\mathbf{e}_k \otimes \boldsymbol{\alpha})`. -/
theorem meanDerivNu_eq_sensingDerivMatrix_mulVec {N K : ℕ} (x : Fin N → ℂ)
    (h α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    α k • sensingDerivCol x (h k) (ν k) =
      sensingDerivMatrix x h ν *ᵥ
        (fun p : Fin (K + 1) × Fin (K + 1) ↦
          (Pi.single (M := fun _ ↦ ℂ) k 1) p.1 * α p.2) := by
  ext n
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sensingDerivMatrix_apply, Pi.single_apply]
  have hinner : ∀ j : Fin (K + 1),
      (∑ l : Fin (K + 1),
        (if j = l then sensingDerivCol x (h l) (ν l) n else 0) *
          ((if j = k then (1 : ℂ) else 0) * α l)) =
      if j = k then sensingDerivCol x (h k) (ν k) n * α k else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp [ite_mul, zero_mul]
    · simp [hjk]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Commuted Kronecker-product factorization of the Doppler partial derivative:
`\alpha_k \dot{\mathbf{a}}_k = \dot{\mathbf{A}} (\boldsymbol{\alpha} \otimes \mathbf{e}_k)`. -/
theorem meanDerivNu_eq_sensingDerivMatrix_mulVec_comm {N K : ℕ} (x : Fin N → ℂ)
    (h α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    α k • sensingDerivCol x (h k) (ν k) =
      sensingDerivMatrix x h ν *ᵥ
        (fun p : Fin (K + 1) × Fin (K + 1) ↦
          α p.1 * (Pi.single (M := fun _ ↦ ℂ) k 1) p.2) := by
  ext n
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sensingDerivMatrix_apply, Pi.single_apply]
  have hinner : ∀ j : Fin (K + 1),
      (∑ l : Fin (K + 1),
        (if j = l then sensingDerivCol x (h l) (ν l) n else 0) *
          (α j * (if l = k then (1 : ℂ) else 0))) =
      if j = k then sensingDerivCol x (h k) (ν k) n * α k else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp [ite_mul, zero_mul]
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlk : l = k
      · subst hlk
        simp [hjk]
      · simp [hlk]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end Papers.arxiv_2210_05812

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Bucataru, Oana Constantinescu,
   Georgeta Cretu, "First integrals for Finsler metrics with vanishing $\chi$-curvature",
   arXiv:2204.05678, https://arxiv.org/abs/2204.05678, DOI:
   https://doi.org/10.1007/s10455-022-09872-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.FirstIntegrals

/-!
# Definitions for `arXiv:2204.05678`

Transparent paper-level definitions and abbreviations in `namespace Papers.arxiv_2204_05678`
mapping the notation of Bucataru, Constantinescu, and Crețu, *First integrals for Finsler metrics
with vanishing $\chi$-curvature* (`arXiv:2204.05678`, Ann. Global Anal. Geom. 62 (2022), 815–827)
onto canonical `PaperLib.Geometry.Finsler` and `PaperLib.LinearAlgebra.Matrix` carriers.

## Main declarations

- `meanBerwaldTensorEndo`, `charpolyCoeff`, `powerTraceIntegral`: the $(1,1)$-tensor
  $\mathcal{E}^i_j = 2 F g^{ik} E_{kj}$ (`\eqref{eij}`), characteristic polynomial coefficients
  $g_a$ (`\eqref{pl}`), and trace powers $f_a = \mathrm{Tr}(\mathcal{E}^a)$ (`\eqref{fa}`).
- `dualSymmetryAlpha`, `invariantSphereForm`, `invariantBundleForm`: the $1$-form $\alpha$
  (`\eqref{alpha}`), $(2n-1)$-forms $\Omega_a$ (`\eqref{oa}`), and repaired $2n$-forms $\Omega'_a$.
- `cartanLandsbergHalfTrace`, `cartanLandsbergTrace`: the contracted Cartan–Landsberg expressions
  appearing in Section 4.2 (`\eqref{f1}`) and its repaired form with the factor $F$.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05678

open FinslerGeometry

/-- The $0$-homogeneous $(1,1)$-tensor $\mathcal{E}^i_j = 2 F g^{ik} E_{kj}$ (`\eqref{eij}`). -/
abbrev meanBerwaldTensorEndo {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  FinslerGeometry.meanBerwaldEndomorphism F x y

/-- Coordinate matrix of $\mathcal{E}^i_j = 2 F g^{ik} E_{kj}$ (`\eqref{eij}`). -/
abbrev meanBerwaldTensorMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  FinslerGeometry.scaledMeanBerwaldEndoMatrix F x y

/-- Definitional equation for `meanBerwaldTensorMatrix`. -/
theorem meanBerwaldTensorMatrix_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldTensorMatrix F x y = FinslerGeometry.scaledMeanBerwaldEndoMatrix F x y := by rfl

/-- The $a$-th trace first integral $f_a = \mathrm{Tr}(\mathcal{E}^a)$ (`\eqref{fa}`). -/
abbrev powerTraceIntegral {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  FinslerGeometry.firstIntegralPowerTrace F x y a

/-- Definitional equation for `powerTraceIntegral`. -/
theorem powerTraceIntegral_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    powerTraceIntegral F a x y = FinslerGeometry.firstIntegralPowerTrace F x y a := by rfl

/-- The $a$-th coefficient $g_a$ of $P(\Lambda) = \det(\mathcal{E} + \Lambda I)$
(`\eqref{pl}`). -/
abbrev charpolyCoeff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  FinslerGeometry.firstIntegralCharpolyCoeff F x y a

/-- Definitional equation for `charpolyCoeff`. -/
theorem charpolyCoeff_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    charpolyCoeff F a x y = FinslerGeometry.firstIntegralCharpolyCoeff F x y a := by rfl

/-- The dual symmetry $1$-form $\alpha = d_J S - d\tau = \nabla I_k\,dx^k - I_k\,\delta y^k$
(`\eqref{alpha}`). -/
abbrev dualSymmetryAlpha {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin 1]→L[ℝ] ℝ :=
  FinslerGeometry.frolicherNijenhuisAlphaWith σ F x y

/-- The $(2n-1)$-form $\Omega_a$ on $T_0 U$ / $SM$ (`\eqref{oa}`). -/
abbrev invariantSphereForm {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin (2 * n - 1)]→L[ℝ] ℝ :=
  FinslerGeometry.invariantTopSphereForm σ F x y a

/-- Definitional equation for `invariantSphereForm`. -/
theorem invariantSphereForm_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    invariantSphereForm σ F a x y = FinslerGeometry.invariantTopSphereForm σ F x y a := by rfl

/-- The $2n$-form $\Omega'_a = -F^{n-1} dF \wedge \Omega_a$ (repaired sign for `\eqref{o'a}`). -/
abbrev invariantBundleForm {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  FinslerGeometry.invariantTopBundleForm σ F x y a

/-- The paper's displayed right-hand side $\frac{1}{2} g^{ij}(I_{j;i} + J_{i\cdot j})$ of
`\eqref{f1}` (`main.tex:458`), which omits the factor $2 F$ from $\mathcal{E}^i_j =
  2 F g^{ik} E_{kj}$. -/
def cartanLandsbergHalfTrace {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
    (berwaldHorizCovDerivCartan F x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (meanLandsbergCovector σ F x) y
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))

/-- Definitional expansion of `cartanLandsbergHalfTrace`. -/
theorem cartanLandsbergHalfTrace_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    cartanLandsbergHalfTrace σ F x y =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
        (berwaldHorizCovDerivCartan F x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (meanLandsbergCovector σ F x) y
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := by rfl

/-- The repaired Cartan–Landsberg expression $F g^{ij}(I_{j;i} + J_{i\cdot j})$ for $g_1 = f_1$. -/
def cartanLandsbergTrace {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F x y * ∑ i : Fin n, ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
    (berwaldHorizCovDerivCartan F x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (meanLandsbergCovector σ F x) y
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))

/-- Definitional expansion of `cartanLandsbergTrace`. -/
theorem cartanLandsbergTrace_def {n : ℕ} (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    cartanLandsbergTrace σ F x y =
      F x y * ∑ i : Fin n, ∑ j : Fin n, (fundamentalMatrix (F x) y)⁻¹ i j *
        (berwaldHorizCovDerivCartan F x y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (meanLandsbergCovector σ F x) y
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) := by rfl

end Papers.arxiv_2204_05678

end

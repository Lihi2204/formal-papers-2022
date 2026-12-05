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

public import Papers.arxiv_2210_05812.MeanDerivatives

/-!
# Fisher Information Matrix Submatrices and Theorem 1

This module formalizes the second half of Section III (`\label{sec_2}`, lines 223–325) of
Esmaeilbeig, Mishra, Eamaz, and Soltanalian (`arXiv:2210.05812v1`), constructing the Slepian–Bangs
Fisher information matrix (FIM) submatrices `\mathbf{F}_{\tilde{\boldsymbol{\alpha}},
\tilde{\boldsymbol{\alpha}}}`, `\mathbf{F}_{\tilde{\boldsymbol{\alpha}},\boldsymbol{\nu}}`,
`\mathbf{F}_{\boldsymbol{\nu},\tilde{\boldsymbol{\alpha}}}`, and
`\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}`, the full `3(K + 1) × 3(K + 1)` FIM
`\mathbf{F}`, the closed-form Kronecker factorizations of Theorem 1, and
the no-IRS line-of-sight (LoS) specialization under isotropic white Gaussian noise.

## Main declarations

- `Papers.arxiv_2210_05812.rowOneI`, `Papers.arxiv_2210_05812.sumFinTwoEquiv`:
  quadrature row vector `[1, \mathrm{j}]` and block index equivalence `Fin 2 × ι ≃ ι ⊕ ι`.
- `Papers.arxiv_2210_05812.fimAlphaAlpha`, `Papers.arxiv_2210_05812.fimAlphaNu`,
  `Papers.arxiv_2210_05812.fimNuAlpha`, `Papers.arxiv_2210_05812.fimNuNu`,
  `Papers.arxiv_2210_05812.fullFim`: FIM submatrices and full `3(K + 1) × 3(K + 1)` FIM.
- `Papers.arxiv_2210_05812.fimAlphaAlpha_eq_kronecker`,
  `Papers.arxiv_2210_05812.fimAlphaNu_eq_kronecker`,
  `Papers.arxiv_2210_05812.fimNuNu_eq_kronecker`: Theorem 1.
- `Papers.arxiv_2210_05812.noIrs_fimAlpha0_eq`, `Papers.arxiv_2210_05812.noIrs_fimNu0_eq`:
  no-IRS (`K = 0`) LoS-only FIM specialization.

## Source correspondence

Corresponds to `CRLB_IRS.tex` (`\label{sec_2}`, lines 223–325):
- `\label{eq:fisher-submatrices}` (lines 224–233): `fullFim`.
- `\label{eq::fisher-submatrices_alpha}` & `\label{eq::J-alpha}` (lines 264–292):
  `fimAlphaReRe`, `fimAlphaReIm`, `fimAlphaImRe`, `fimAlphaImIm`, `fimAlphaAlpha`,
  `fimAlphaReRe_eq`, `fimAlphaImIm_eq`, `fimAlphaReIm_eq`, `fimAlphaImRe_eq`.
- `\label{eq::alpha-nu}` (lines 304–309): `fimAlphaNu`, `fimAlphaNu_apply_inl_eq`,
  `fimAlphaNu_apply_inr_eq`.
- `\label{eq:fisher-nu-nu}` (lines 312–317): `fimNuNu`, `fimNuNu_apply_eq`.
- Theorem 1 (`\label{lem:submat}`, lines 235–245):
  `fimAlphaAlpha_eq_kronecker`, `fimAlphaNu_eq_kronecker`, `fimNuNu_eq_kronecker`.
- LoS-only FIM formulas (lines 319–324): `noIrs_fimAlpha0_eq`, `noIrs_fimNu0_eq`.

## Formalization Notes

In `CRLB_IRS.tex` lines 238–244 and 305–306, the matrix dimensions and identity subscript are
written `2K \times 2K`, `2K \times K`, `K \times K`, and `\mathbf{I}_K` instead of
`2(K + 1) \times 2(K + 1)`, `2(K + 1) \times (K + 1)`, `(K + 1) \times (K + 1)`, and
`\mathbf{I}_{K+1}` (indices `0, …, K` include the LoS path `0` plus `K` IRS paths, matching
`\boldsymbol{\zeta} \in \mathbb{R}^{3(K+1)}` at line 219 and `(K + 1)^2` at line 317).
-/

public section

open Complex Matrix
open scoped BigOperators Kronecker

namespace Papers.arxiv_2210_05812

/-! ### 1. Block Reindexing and FIM Submatrix Definitions -/

/-- Canonical equivalence `(Fin 2 × ι) ≃ ι ⊕ ι` mapping `(0, i)` to `Sum.inl i` and `(1, i)` to
`Sum.inr i`. -/
def sumFinTwoEquiv (ι : Type*) : Fin 2 × ι ≃ ι ⊕ ι where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun
    | Sum.inl i => (0, i)
    | Sum.inr i => (1, i)
  left_inv p := by
    rcases p with ⟨i, x⟩
    fin_cases i <;> rfl
  right_inv x := by
    cases x <;> rfl

/-- Evaluation of `sumFinTwoEquiv` at index `0`. -/
@[simp]
lemma sumFinTwoEquiv_zero {ι : Type*} (x : ι) :
    sumFinTwoEquiv ι (0, x) = Sum.inl x := by
  unfold sumFinTwoEquiv; rfl

/-- Evaluation of `sumFinTwoEquiv` at index `1`. -/
@[simp]
lemma sumFinTwoEquiv_one {ι : Type*} (x : ι) :
    sumFinTwoEquiv ι (1, x) = Sum.inr x := by
  unfold sumFinTwoEquiv; rfl

/-- Evaluation of `(sumFinTwoEquiv ι).symm` at `Sum.inl x`. -/
@[simp]
lemma sumFinTwoEquiv_symm_inl {ι : Type*} (x : ι) :
    (sumFinTwoEquiv ι).symm (Sum.inl x) = (0, x) := by
  unfold sumFinTwoEquiv; rfl

/-- Evaluation of `(sumFinTwoEquiv ι).symm` at `Sum.inr x`. -/
@[simp]
lemma sumFinTwoEquiv_symm_inr {ι : Type*} (x : ι) :
    (sumFinTwoEquiv ι).symm (Sum.inr x) = (1, x) := by
  unfold sumFinTwoEquiv; rfl

/-- Two-element row vector `[1, \mathrm{j}]` used in the Kronecker factorization of the FIM. -/
def rowOneI : Matrix (Fin 1) (Fin 2) ℂ :=
  !![1, Complex.I]

/-- Definitional expansion of `rowOneI`. -/
lemma rowOneI_def : rowOneI = !![1, Complex.I] := by
  unfold rowOneI; rfl

/-- First entry of `rowOneI`. -/
@[simp, grind =]
lemma rowOneI_zero_zero : rowOneI 0 0 = 1 := by
  unfold rowOneI; rfl

/-- Second entry of `rowOneI`. -/
@[simp, grind =]
lemma rowOneI_zero_one : rowOneI 0 1 = Complex.I := by
  unfold rowOneI; rfl

/-- Real–real back-scattering FIM block `\mathbf{F}_{\boldsymbol{\alpha}_R,
\boldsymbol{\alpha}_R}`. -/
noncomputable def fimAlphaReRe {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun m n ↦ slepianBangsEntry R (sensingCol x (h m) (ν m)) (sensingCol x (h n) (ν n))

/-- Entrywise evaluation of `fimAlphaReRe`. -/
@[simp, grind =]
lemma fimAlphaReRe_apply {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaReRe x h ν R m n =
      slepianBangsEntry R (sensingCol x (h m) (ν m)) (sensingCol x (h n) (ν n)) := by
  unfold fimAlphaReRe; rfl

/-- Real–imaginary back-scattering FIM block `\mathbf{F}_{\boldsymbol{\alpha}_R,
\boldsymbol{\alpha}_I}`. -/
noncomputable def fimAlphaReIm {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun m n ↦
    slepianBangsEntry R (sensingCol x (h m) (ν m)) (Complex.I • sensingCol x (h n) (ν n))

/-- Entrywise evaluation of `fimAlphaReIm`. -/
@[simp, grind =]
lemma fimAlphaReIm_apply {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaReIm x h ν R m n =
      slepianBangsEntry R (sensingCol x (h m) (ν m))
        (Complex.I • sensingCol x (h n) (ν n)) := by
  unfold fimAlphaReIm; rfl

/-- Imaginary–real back-scattering FIM block `\mathbf{F}_{\boldsymbol{\alpha}_I,
\boldsymbol{\alpha}_R}`. -/
noncomputable def fimAlphaImRe {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun m n ↦
    slepianBangsEntry R (Complex.I • sensingCol x (h m) (ν m)) (sensingCol x (h n) (ν n))

/-- Entrywise evaluation of `fimAlphaImRe`. -/
@[simp, grind =]
lemma fimAlphaImRe_apply {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaImRe x h ν R m n =
      slepianBangsEntry R (Complex.I • sensingCol x (h m) (ν m))
        (sensingCol x (h n) (ν n)) := by
  unfold fimAlphaImRe; rfl

/-- Imaginary–imaginary back-scattering FIM block `\mathbf{F}_{\boldsymbol{\alpha}_I,
\boldsymbol{\alpha}_I}`. -/
noncomputable def fimAlphaImIm {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun m n ↦
    slepianBangsEntry R (Complex.I • sensingCol x (h m) (ν m))
      (Complex.I • sensingCol x (h n) (ν n))

/-- Entrywise evaluation of `fimAlphaImIm`. -/
@[simp, grind =]
lemma fimAlphaImIm_apply {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaImIm x h ν R m n =
      slepianBangsEntry R (Complex.I • sensingCol x (h m) (ν m))
        (Complex.I • sensingCol x (h n) (ν n)) := by
  unfold fimAlphaImIm; rfl

/-- Combined back-scattering FIM submatrix `\mathbf{F}_{\tilde{\boldsymbol{\alpha}},
\tilde{\boldsymbol{\alpha}}}` of size `2(K + 1) \times 2(K + 1)`. -/
noncomputable def fimAlphaAlpha {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1) ⊕ Fin (K + 1)) (Fin (K + 1) ⊕ Fin (K + 1)) ℝ :=
  Matrix.fromBlocks
    (fimAlphaReRe x h ν R) (fimAlphaReIm x h ν R)
    (fimAlphaImRe x h ν R) (fimAlphaImIm x h ν R)

/-- Top-left block evaluation of `fimAlphaAlpha`. -/
@[simp, grind =]
lemma fimAlphaAlpha_inl_inl {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaAlpha x h ν R (Sum.inl m) (Sum.inl n) = fimAlphaReRe x h ν R m n := by
  unfold fimAlphaAlpha; rfl

/-- Top-right block evaluation of `fimAlphaAlpha`. -/
@[simp, grind =]
lemma fimAlphaAlpha_inl_inr {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaAlpha x h ν R (Sum.inl m) (Sum.inr n) = fimAlphaReIm x h ν R m n := by
  unfold fimAlphaAlpha; rfl

/-- Bottom-left block evaluation of `fimAlphaAlpha`. -/
@[simp, grind =]
lemma fimAlphaAlpha_inr_inl {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaAlpha x h ν R (Sum.inr m) (Sum.inl n) = fimAlphaImRe x h ν R m n := by
  unfold fimAlphaAlpha; rfl

/-- Bottom-right block evaluation of `fimAlphaAlpha`. -/
@[simp, grind =]
lemma fimAlphaAlpha_inr_inr {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaAlpha x h ν R (Sum.inr m) (Sum.inr n) = fimAlphaImIm x h ν R m n := by
  unfold fimAlphaAlpha; rfl

/-- Cross-parameter FIM submatrix `\mathbf{F}_{\tilde{\boldsymbol{\alpha}}, \boldsymbol{\nu}}`
of size `2(K + 1) \times (K + 1)`. -/
noncomputable def fimAlphaNu {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1) ⊕ Fin (K + 1)) (Fin (K + 1)) ℝ
  | Sum.inl m, n =>
      slepianBangsEntry R (sensingCol x (h m) (ν m)) (α n • sensingDerivCol x (h n) (ν n))
  | Sum.inr m, n =>
      slepianBangsEntry R (Complex.I • sensingCol x (h m) (ν m))
        (α n • sensingDerivCol x (h n) (ν n))

/-- Upper-block evaluation of `fimAlphaNu`. -/
@[simp, grind =]
lemma fimAlphaNu_inl {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaNu x h α ν R (Sum.inl m) n =
      slepianBangsEntry R (sensingCol x (h m) (ν m))
        (α n • sensingDerivCol x (h n) (ν n)) := by
  unfold fimAlphaNu; rfl

/-- Lower-block evaluation of `fimAlphaNu`. -/
@[simp, grind =]
lemma fimAlphaNu_inr {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimAlphaNu x h α ν R (Sum.inr m) n =
      slepianBangsEntry R (Complex.I • sensingCol x (h m) (ν m))
        (α n • sensingDerivCol x (h n) (ν n)) := by
  unfold fimAlphaNu; rfl

/-- Transpose cross-parameter FIM submatrix
`\mathbf{F}_{\boldsymbol{\nu}, \tilde{\boldsymbol{\alpha}}} =
\mathbf{F}_{\tilde{\boldsymbol{\alpha}}, \boldsymbol{\nu}}^{\top}`. -/
noncomputable def fimNuAlpha {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1) ⊕ Fin (K + 1)) ℝ :=
  (fimAlphaNu x h α ν R)ᵀ

/-- Definitional expansion of `fimNuAlpha`. -/
lemma fimNuAlpha_def {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    fimNuAlpha x h α ν R = (fimAlphaNu x h α ν R)ᵀ := by
  unfold fimNuAlpha; rfl

/-- Doppler-shift FIM submatrix `\mathbf{F}_{\boldsymbol{\nu}, \boldsymbol{\nu}}` of size
`(K + 1) \times (K + 1)`. -/
noncomputable def fimNuNu {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun m n ↦
    slepianBangsEntry R (α m • sensingDerivCol x (h m) (ν m))
      (α n • sensingDerivCol x (h n) (ν n))

/-- Entrywise evaluation of `fimNuNu`. -/
@[simp, grind =]
lemma fimNuNu_apply {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    fimNuNu x h α ν R m n =
      slepianBangsEntry R (α m • sensingDerivCol x (h m) (ν m))
        (α n • sensingDerivCol x (h n) (ν n)) := by
  unfold fimNuNu; rfl

/-- Full `3(K + 1) × 3(K + 1)` Fisher information matrix (`\label{eq:fisher-submatrices}`,
lines 224–233). -/
noncomputable def fullFim {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix ((Fin (K + 1) ⊕ Fin (K + 1)) ⊕ Fin (K + 1))
      ((Fin (K + 1) ⊕ Fin (K + 1)) ⊕ Fin (K + 1)) ℝ :=
  Matrix.fromBlocks
    (fimAlphaAlpha x h ν R) (fimAlphaNu x h α ν R)
    (fimNuAlpha x h α ν R) (fimNuNu x h α ν R)

/-- Definitional expansion of `fullFim`. -/
lemma fullFim_def {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    fullFim x h α ν R =
      Matrix.fromBlocks
        (fimAlphaAlpha x h ν R) (fimAlphaNu x h α ν R)
        (fimNuAlpha x h α ν R) (fimNuNu x h α ν R) := by
  unfold fullFim; rfl

/-- Transpose identity `\mathbf{F}_{\tilde{\boldsymbol{\alpha}}, \boldsymbol{\nu}} =
\mathbf{F}_{\boldsymbol{\nu}, \tilde{\boldsymbol{\alpha}}}^{\top}` (`\label{lem:submat}`,
line 241). -/
theorem fimAlphaNu_eq_transpose_fimNuAlpha {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    fimAlphaNu x h α ν R = (fimNuAlpha x h α ν R)ᵀ := by
  rw [fimNuAlpha_def, Matrix.transpose_transpose]

/-- When `\mathbf{R}` is Hermitian, the left block of `fimNuAlpha` equals the direct
Slepian–Bangs entry `[\mathbf{F}_{\boldsymbol{\nu}, \boldsymbol{\alpha}_R}]_{m, n}`. -/
theorem fimNuAlpha_apply_inl_eq_slepianBangs {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m n : Fin (K + 1)) :
    fimNuAlpha x h α ν R m (Sum.inl n) =
      slepianBangsEntry R (α m • sensingDerivCol x (h m) (ν m))
        (sensingCol x (h n) (ν n)) := by
  rw [fimNuAlpha_def, Matrix.transpose_apply, fimAlphaNu_inl]
  exact slepianBangsEntry_symm hR _ _

/-- When `\mathbf{R}` is Hermitian, the right block of `fimNuAlpha` equals the direct
Slepian–Bangs entry `[\mathbf{F}_{\boldsymbol{\nu}, \boldsymbol{\alpha}_I}]_{m, n}`. -/
theorem fimNuAlpha_apply_inr_eq_slepianBangs {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian)
    (m n : Fin (K + 1)) :
    fimNuAlpha x h α ν R m (Sum.inr n) =
      slepianBangsEntry R (α m • sensingDerivCol x (h m) (ν m))
        (Complex.I • sensingCol x (h n) (ν n)) := by
  rw [fimNuAlpha_def, Matrix.transpose_apply, fimAlphaNu_inr]
  exact slepianBangsEntry_symm hR _ _

/-- When `\mathbf{R}` is Hermitian, the full `3(K + 1) × 3(K + 1)` Fisher information matrix
`fullFim` is symmetric (Hermitian). -/
theorem fullFim_isHermitian {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) :
    (fullFim x h α ν R).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, fullFim_def]
  rcases p with (m | m) | m <;> rcases q with (n | n) | n <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, fimAlphaAlpha_inl_inl, fimAlphaAlpha_inl_inr,
      fimAlphaAlpha_inr_inl, fimAlphaAlpha_inr_inr, fimAlphaReRe_apply, fimAlphaReIm_apply,
      fimAlphaImRe_apply, fimAlphaImIm_apply, fimAlphaNu_inl, fimAlphaNu_inr, fimNuAlpha_def,
      Matrix.transpose_apply, fimNuNu_apply]
  · exact slepianBangsEntry_symm hR _ _
  · exact slepianBangsEntry_symm hR _ _
  · exact slepianBangsEntry_symm hR _ _
  · exact slepianBangsEntry_symm hR _ _
  · exact slepianBangsEntry_symm hR _ _

/-! ### 2. Intermediate Block Identities and Theorem 1 -/

private lemma quad_sensingCol_eq {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    star (sensingCol x (h m) (ν m)) ⬝ᵥ (R⁻¹ *ᵥ sensingCol x (h n) (ν n)) =
      ((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingMatrix x h ν) m n := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply,
    Matrix.conjTranspose_apply, sensingMatrix_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Intermediate identity `\mathbf{F}_{\boldsymbol{\alpha}_R, \boldsymbol{\alpha}_R} =
2 \Re \{ \mathbf{A}^{\mathrm{H}} \mathbf{R}^{-1} \mathbf{A} \}`. -/
theorem fimAlphaReRe_eq {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let A := sensingMatrix x h ν
    fimAlphaReRe x h ν R = (2 : ℝ) • (Aᴴ * R⁻¹ * A).map Complex.re := by
  ext m n
  simp [fimAlphaReRe_apply, slepianBangsEntry_def, quad_sensingCol_eq]

/-- Intermediate identity `\mathbf{F}_{\boldsymbol{\alpha}_I, \boldsymbol{\alpha}_I} =
2 \Re \{ \mathbf{A}^{\mathrm{H}} \mathbf{R}^{-1} \mathbf{A} \}`. -/
theorem fimAlphaImIm_eq {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let A := sensingMatrix x h ν
    fimAlphaImIm x h ν R = (2 : ℝ) • (Aᴴ * R⁻¹ * A).map Complex.re := by
  ext m n
  have hstar : star (Complex.I • sensingCol x (h m) (ν m)) ⬝ᵥ
      (R⁻¹ *ᵥ (Complex.I • sensingCol x (h n) (ν n))) =
      star (sensingCol x (h m) (ν m)) ⬝ᵥ (R⁻¹ *ᵥ sensingCol x (h n) (ν n)) := by
    simp only [star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc
      Complex.I * (-Complex.I *
          (star (sensingCol x (h m) (ν m)) ⬝ᵥ (R⁻¹ *ᵥ sensingCol x (h n) (ν n))))
        = (-Complex.I * Complex.I) *
          (star (sensingCol x (h m) (ν m)) ⬝ᵥ (R⁻¹ *ᵥ sensingCol x (h n) (ν n))) := by ring
      _ = star (sensingCol x (h m) (ν m)) ⬝ᵥ (R⁻¹ *ᵥ sensingCol x (h n) (ν n)) := by
          simp
  rw [fimAlphaImIm_apply, slepianBangsEntry_def, hstar, quad_sensingCol_eq]
  simp

/-- Intermediate identity `\mathbf{F}_{\boldsymbol{\alpha}_R, \boldsymbol{\alpha}_I} =
-2 \Im \{ \mathbf{A}^{\mathrm{H}} \mathbf{R}^{-1} \mathbf{A} \}`. -/
theorem fimAlphaReIm_eq {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let A := sensingMatrix x h ν
    fimAlphaReIm x h ν R = -(2 : ℝ) • (Aᴴ * R⁻¹ * A).map Complex.im := by
  ext m n
  have hstar : (star (sensingCol x (h m) (ν m)) ⬝ᵥ
      (R⁻¹ *ᵥ (Complex.I • sensingCol x (h n) (ν n)))).re =
      -(((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingMatrix x h ν) m n).im := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, quad_sensingCol_eq]
  simp [fimAlphaReIm_apply, slepianBangsEntry_def, hstar]

/-- Intermediate identity `\mathbf{F}_{\boldsymbol{\alpha}_I, \boldsymbol{\alpha}_R} =
2 \Im \{ \mathbf{A}^{\mathrm{H}} \mathbf{R}^{-1} \mathbf{A} \}`. -/
theorem fimAlphaImRe_eq {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let A := sensingMatrix x h ν
    fimAlphaImRe x h ν R = (2 : ℝ) • (Aᴴ * R⁻¹ * A).map Complex.im := by
  ext m n
  have hstar : (star (Complex.I • sensingCol x (h m) (ν m)) ⬝ᵥ
      (R⁻¹ *ᵥ sensingCol x (h n) (ν n))).re =
      (((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingMatrix x h ν) m n).im := by
    simp only [star_smul, Complex.star_def, Complex.conj_I, smul_dotProduct, smul_eq_mul,
      Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul, Complex.I_im, neg_mul,
      one_mul, zero_sub, neg_neg, quad_sensingCol_eq]
  rw [fimAlphaImRe_apply, slepianBangsEntry_def, hstar]
  simp

private lemma quad_sensingCol_deriv_eq {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    star (sensingCol x (h m) (ν m)) ⬝ᵥ
        (R⁻¹ *ᵥ (α n • sensingDerivCol x (h n) (ν n))) =
      ∑ j : Fin (K + 1),
        ((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν) m (j, n) * α j := by
  have hsingle : ∀ j : Fin (K + 1),
      ((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν) m (j, n) * α j =
        if j = n then
          star (sensingCol x (h m) (ν m)) ⬝ᵥ
            (R⁻¹ *ᵥ (α n • sensingDerivCol x (h n) (ν n)))
        else 0 := by
    intro j
    by_cases hjn : j = n
    · subst hjn
      simp only [↓reduceIte, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, sensingMatrix_apply,
        sensingDerivMatrix_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    · simp only [hjn, ↓reduceIte, Matrix.mul_apply, sensingDerivMatrix_apply, mul_zero,
        Finset.sum_const_zero, zero_mul]
  simp [hsingle]

/-- Entrywise expansion of the upper block of `\mathbf{F}_{\tilde{\boldsymbol{\alpha}},
\boldsymbol{\nu}}`. -/
theorem fimAlphaNu_apply_inl_eq {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    let A := sensingMatrix x h ν
    let Adot := sensingDerivMatrix x h ν
    fimAlphaNu x h α ν R (Sum.inl m) n =
      2 * (∑ j : Fin (K + 1), (Aᴴ * R⁻¹ * Adot) m (j, n) * α j).re := by
  simp [fimAlphaNu_inl, slepianBangsEntry_def, quad_sensingCol_deriv_eq]

/-- Entrywise expansion of the lower block of `\mathbf{F}_{\tilde{\boldsymbol{\alpha}},
\boldsymbol{\nu}}`. -/
theorem fimAlphaNu_apply_inr_eq {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    let A := sensingMatrix x h ν
    let Adot := sensingDerivMatrix x h ν
    fimAlphaNu x h α ν R (Sum.inr m) n =
      2 * (-Complex.I * ∑ j : Fin (K + 1), (Aᴴ * R⁻¹ * Adot) m (j, n) * α j).re := by
  simp [fimAlphaNu_inr, slepianBangsEntry_def, star_smul, smul_dotProduct, smul_eq_mul,
    quad_sensingCol_deriv_eq]

/-- Entrywise expansion of `\mathbf{F}_{\boldsymbol{\nu}, \boldsymbol{\nu}}`. -/
theorem fimNuNu_apply_eq {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (m n : Fin (K + 1)) :
    let Adot := sensingDerivMatrix x h ν
    fimNuNu x h α ν R m n =
      2 * (star (α m) * ((Adotᴴ * R⁻¹ * Adot) (m, m) (n, n)) * α n).re := by
  simp only [fimNuNu_apply, slepianBangsEntry_def]
  congr 2
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, sensingDerivMatrix_apply,
    ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Theorem 1**: closed-form
Kronecker factorization of the back-scattering FIM submatrix
`\mathbf{F}_{\tilde{\boldsymbol{\alpha}}, \tilde{\boldsymbol{\alpha}}} =
2 \Re \{ [1 \; \mathrm{j}]^{\mathrm{H}} [1 \; \mathrm{j}] \otimes
(\mathbf{A}^{\mathrm{H}} \mathbf{R}^{-1} \mathbf{A}) \}`. -/
theorem fimAlphaAlpha_eq_kronecker {N K : ℕ} (x : Fin N → ℂ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let A := sensingMatrix x h ν
    fimAlphaAlpha x h ν R =
      Matrix.reindex (sumFinTwoEquiv (Fin (K + 1))) (sumFinTwoEquiv (Fin (K + 1)))
        ((2 : ℝ) • ((rowOneIᴴ * rowOneI) ⊗ₖ (Aᴴ * R⁻¹ * A)).map Complex.re) := by
  dsimp only
  ext p q
  rcases p with m | m <;> rcases q with n | n
  · have hre := congrFun (congrFun (fimAlphaReRe_eq x h ν R) m) n
    simpa [Matrix.reindex_apply, Matrix.kronecker_apply, Matrix.mul_apply] using hre
  · have hreim := congrFun (congrFun (fimAlphaReIm_eq x h ν R) m) n
    simpa [Matrix.reindex_apply, Matrix.kronecker_apply, Matrix.mul_apply, Complex.mul_re,
      sub_eq_add_neg] using hreim
  · have himre := congrFun (congrFun (fimAlphaImRe_eq x h ν R) m) n
    simpa [Matrix.reindex_apply, Matrix.kronecker_apply, Matrix.mul_apply, Complex.mul_re]
      using himre
  · have himim := congrFun (congrFun (fimAlphaImIm_eq x h ν R) m) n
    simpa [Matrix.reindex_apply, Matrix.kronecker_apply, Matrix.mul_apply, Complex.mul_re]
      using himim

/-- Canonical equivalence `(Fin 1 × ι) ≃ ι` mapping `(0, i)` to `i`. -/
def unitProdEquiv (ι : Type*) : Fin 1 × ι ≃ ι where
  toFun p := p.2
  invFun x := (0, x)
  left_inv p := by
    rcases p with ⟨i, x⟩
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rfl
  right_inv _ := rfl

/-- Evaluation of `(unitProdEquiv ι).symm`. -/
@[simp]
lemma unitProdEquiv_symm_apply {ι : Type*} (x : ι) :
    (unitProdEquiv ι).symm x = (0, x) := by
  unfold unitProdEquiv; rfl

/-- **Theorem 1**: closed-form
Kronecker factorization of the cross-parameter FIM submatrix
`\mathbf{F}_{\tilde{\boldsymbol{\alpha}}, \boldsymbol{\nu}} =
2 \Re \{ ([1 \; \mathrm{j}]^{\mathrm{H}} \otimes (\mathbf{A}^{\mathrm{H}} \mathbf{R}^{-1}
\dot{\mathbf{A}})) (\boldsymbol{\alpha} \otimes \mathbf{I}_{K+1}) \}`. -/
theorem fimAlphaNu_eq_kronecker {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let A := sensingMatrix x h ν
    let Adot := sensingDerivMatrix x h ν
    let kronAlphaId :=
      Matrix.reindex (unitProdEquiv (Fin (K + 1) × Fin (K + 1))).symm
        (Equiv.refl (Fin 1 × Fin (K + 1)))
        (Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))
    fimAlphaNu x h α ν R =
      Matrix.reindex (sumFinTwoEquiv (Fin (K + 1))) (unitProdEquiv (Fin (K + 1)))
        ((2 : ℝ) • ((rowOneIᴴ ⊗ₖ (Aᴴ * R⁻¹ * Adot)) * kronAlphaId).map Complex.re) := by
  dsimp only
  ext p n
  have hprod : ∀ (i : Fin 2) (m : Fin (K + 1)),
      ((rowOneIᴴ ⊗ₖ ((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν)) *
        Matrix.reindex (unitProdEquiv (Fin (K + 1) × Fin (K + 1))).symm
          (Equiv.refl (Fin 1 × Fin (K + 1)))
          (Matrix.replicateCol (Fin 1) α ⊗ₖ
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))) (i, m) (0, n) =
        rowOneIᴴ i 0 *
          ∑ j : Fin (K + 1),
            ((sensingMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν) m (j, n) * α j := by
    intro i m
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.kronecker_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, unitProdEquiv,
      Equiv.coe_fn_mk, Equiv.refl_symm, Equiv.refl_apply]
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.replicateCol_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum, mul_assoc]
  rcases p with m | m
  · have hinl := fimAlphaNu_apply_inl_eq x h α ν R m n
    dsimp only at hinl
    rw [hinl, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, sumFinTwoEquiv_symm_inl, unitProdEquiv_symm_apply,
      hprod 0 m]
    simp
  · have hinr := fimAlphaNu_apply_inr_eq x h α ν R m n
    dsimp only at hinr
    rw [hinr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, sumFinTwoEquiv_symm_inr, unitProdEquiv_symm_apply,
      hprod 1 m]
    simp

/-- **Theorem 1**: closed-form Kronecker
factorization of the Doppler FIM submatrix
`\mathbf{F}_{\boldsymbol{\nu}, \boldsymbol{\nu}} =
2 \Re \{ (\boldsymbol{\alpha} \otimes \mathbf{I}_{K+1})^{\mathrm{H}}
(\dot{\mathbf{A}}^{\mathrm{H}} \mathbf{R}^{-1} \dot{\mathbf{A}})
(\boldsymbol{\alpha} \otimes \mathbf{I}_{K+1}) \}`. -/
theorem fimNuNu_eq_kronecker {N K : ℕ} (x : Fin N → ℂ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) (R : Matrix (Fin N) (Fin N) ℂ) :
    let Adot := sensingDerivMatrix x h ν
    let kronAlphaId :=
      Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)
    fimNuNu x h α ν R =
      Matrix.reindex (unitProdEquiv (Fin (K + 1))) (unitProdEquiv (Fin (K + 1)))
        ((2 : ℝ) •
          (kronAlphaIdᴴ * (Adotᴴ * R⁻¹ * Adot) * kronAlphaId).map Complex.re) := by
  dsimp only
  ext m n
  have hdiag : ∀ (j k : Fin (K + 1)),
      ((sensingDerivMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν) (j, k) (n, n) =
        if j = k then
          ((sensingDerivMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν) (k, k) (n, n)
        else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Matrix.mul_apply, Matrix.conjTranspose_apply, sensingDerivMatrix_apply]
  rw [fimNuNu_apply_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
    unitProdEquiv_symm_apply, unitProdEquiv_symm_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  refine congrArg (fun z : ℂ ↦ 2 * z.re) ?_
  set M := (sensingDerivMatrix x h ν)ᴴ * R⁻¹ * sensingDerivMatrix x h ν
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.replicateCol_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hrow_inner : ∀ (x_0 y_0 : Fin (K + 1)),
      (∑ x_1 : Fin (K + 1), ∑ y_1 : Fin (K + 1),
        star (α x_1 * (if y_1 = m then (1 : ℂ) else 0)) * M (x_1, y_1) (x_0, y_0)) =
      star (α m) * M (m, m) (x_0, y_0) := by
    intro x_0 y_0
    have hinner : ∀ x_1 : Fin (K + 1),
        (∑ y_1 : Fin (K + 1),
          star (α x_1 * (if y_1 = m then (1 : ℂ) else 0)) * M (x_1, y_1) (x_0, y_0)) =
        star (α x_1) * M (x_1, m) (x_0, y_0) := by
      intro x_1
      have hterm : ∀ y_1 : Fin (K + 1),
          star (α x_1 * (if y_1 = m then (1 : ℂ) else 0)) * M (x_1, y_1) (x_0, y_0) =
          if y_1 = m then star (α x_1) * M (x_1, m) (x_0, y_0) else 0 := by
        intro y_1
        by_cases hym : y_1 = m
        · subst hym; simp
        · simp [hym]
      rw [Finset.sum_congr rfl fun y_1 _ ↦ hterm y_1, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl fun x_1 _ ↦ hinner x_1]
    have houter : ∀ x_1 : Fin (K + 1),
        star (α x_1) * M (x_1, m) (x_0, y_0) =
        if x_1 = m then star (α m) * M (m, m) (x_0, y_0) else 0 := by
      intro x_1
      by_cases hxm : x_1 = m
      · subst hxm; simp
      · simp only [M, hxm, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
          sensingDerivMatrix_apply, star_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [Finset.sum_congr rfl fun x_1 _ ↦ houter x_1, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x_0 _ ↦ Finset.sum_congr rfl fun y_0 _ ↦ by
    rw [hrow_inner x_0 y_0]]
  have hcol_inner : ∀ x_0 : Fin (K + 1),
      (∑ y_0 : Fin (K + 1),
        (star (α m) * M (m, m) (x_0, y_0)) * (α x_0 * (if y_0 = n then (1 : ℂ) else 0))) =
      (star (α m) * M (m, m) (x_0, n)) * α x_0 := by
    intro x_0
    have hterm : ∀ y_0 : Fin (K + 1),
        (star (α m) * M (m, m) (x_0, y_0)) * (α x_0 * (if y_0 = n then (1 : ℂ) else 0)) =
        if y_0 = n then (star (α m) * M (m, m) (x_0, n)) * α x_0 else 0 := by
      intro y_0
      by_cases hyn : y_0 = n
      · subst hyn; simp
      · simp [hyn]
    rw [Finset.sum_congr rfl fun y_0 _ ↦ hterm y_0, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun x_0 _ ↦ hcol_inner x_0]
  have hcol_outer : ∀ x_0 : Fin (K + 1),
      (star (α m) * M (m, m) (x_0, n)) * α x_0 =
      if x_0 = n then star (α m) * M (m, m) (n, n) * α n else 0 := by
    intro x_0
    by_cases hxn : x_0 = n
    · subst hxn; simp [mul_assoc]
    · simp only [M, hxn, ↓reduceIte, Matrix.mul_apply, sensingDerivMatrix_apply, mul_zero,
        Finset.sum_const_zero, zero_mul]
  rw [Finset.sum_congr rfl fun x_0 _ ↦ hcol_outer x_0, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-! ### 3. No-IRS / Line-of-Sight Specialization -/

private lemma inv_smul_one_complex {N : ℕ} (c : ℂ) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ = c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma sum_star_mul_self_re {N : ℕ} (v : Fin N → ℂ) :
    (∑ n : Fin N, star (v n) * v n).re = ∑ n : Fin N, ‖v n‖ ^ 2 := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma sum_star_mul_self_im {N : ℕ} (v : Fin N → ℂ) :
    (∑ n : Fin N, star (v n) * v n).im = 0 := by
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

/-- No-IRS (`K = 0`) LoS-only back-scattering FIM submatrix
`\mathbf{F}_{\tilde{\alpha}_0, \tilde{\alpha}_0} =
\frac{2 |h_{\mathrm{LoS}}|^2 \|\mathbf{x} \odot \mathbf{p}(\nu_0)\|^2}{\sigma^2} \mathbf{I}_2`
under isotropic white Gaussian noise `\mathbf{R} = \sigma^2 \mathbf{I}_N`. -/
theorem noIrs_fimAlpha0_eq {N : ℕ} (x : Fin N → ℂ) (h : Fin 1 → ℂ)
    (ν : Fin 1 → ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    fimAlphaAlpha x h ν (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      ((2 * ‖h 0‖ ^ 2 * ∑ n : Fin N, ‖x n * dopplerSteeringVec N (ν 0) n‖ ^ 2) / σ ^ 2) •
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  have hc : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hσ)
  have hinv := inv_smul_one_complex (N := N) ((σ ^ 2 : ℝ) : ℂ) hc
  have hquad : star (sensingCol x (h 0) (ν 0)) ⬝ᵥ
      ((((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *ᵥ
        sensingCol x (h 0) (ν 0)) =
      (((σ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ n : Fin N, star (sensingCol x (h 0) (ν 0) n) * sensingCol x (h 0) (ν 0) n := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
    rfl
  ext p q
  rcases p with m | m <;> rcases q with n | n
  · obtain rfl : m = 0 := Fin.ext (Nat.lt_one_iff.mp m.isLt)
    obtain rfl : n = 0 := Fin.ext (Nat.lt_one_iff.mp n.isLt)
    simp only [fimAlphaAlpha_inl_inl, fimAlphaReRe_apply, slepianBangsEntry_def, hquad,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have hre : ((((σ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ i : Fin N, star (sensingCol x (h 0) (ν 0) i) * sensingCol x (h 0) (ν 0) i).re =
        (σ ^ 2)⁻¹ *
          (‖h 0‖ ^ 2 * ∑ i : Fin N, ‖x i * dopplerSteeringVec N (ν 0) i‖ ^ 2) := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, sum_star_mul_self_re]
      congr 1
      simp only [sensingCol_apply, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [hre]
    ring
  · obtain rfl : m = 0 := Fin.ext (Nat.lt_one_iff.mp m.isLt)
    obtain rfl : n = 0 := Fin.ext (Nat.lt_one_iff.mp n.isLt)
    simp only [fimAlphaAlpha_inl_inr, fimAlphaReIm_apply, slepianBangsEntry_def,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hquad, Matrix.smul_apply,
      Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    have him : (Complex.I * ((((σ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ i : Fin N, star (sensingCol x (h 0) (ν 0) i) * sensingCol x (h 0) (ν 0) i)).re = 0 := by
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.im_ofReal_mul, sum_star_mul_self_im]
      ring
    rw [him]
    ring
  · obtain rfl : m = 0 := Fin.ext (Nat.lt_one_iff.mp m.isLt)
    obtain rfl : n = 0 := Fin.ext (Nat.lt_one_iff.mp n.isLt)
    simp only [fimAlphaAlpha_inr_inl, fimAlphaImRe_apply, slepianBangsEntry_def,
      star_smul, smul_dotProduct, smul_eq_mul, hquad, Matrix.smul_apply, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte]
    have him : (star Complex.I * ((((σ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ i : Fin N, star (sensingCol x (h 0) (ν 0) i) * sensingCol x (h 0) (ν 0) i)).re = 0 := by
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.im_ofReal_mul, sum_star_mul_self_im]
      simp
    rw [him]
    ring
  · obtain rfl : m = 0 := Fin.ext (Nat.lt_one_iff.mp m.isLt)
    obtain rfl : n = 0 := Fin.ext (Nat.lt_one_iff.mp n.isLt)
    simp only [fimAlphaAlpha_inr_inr, fimAlphaImIm_apply, slepianBangsEntry_def,
      star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hquad,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    have hunit : Complex.I * (star Complex.I * ((((σ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ i : Fin N, star (sensingCol x (h 0) (ν 0) i) * sensingCol x (h 0) (ν 0) i)) =
        (((σ ^ 2 : ℝ) : ℂ))⁻¹ *
          ∑ i : Fin N, star (sensingCol x (h 0) (ν 0) i) * sensingCol x (h 0) (ν 0) i := by
      rw [Complex.star_def, Complex.conj_I, ← mul_assoc]
      simp
    rw [hunit]
    have hre : ((((σ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ i : Fin N, star (sensingCol x (h 0) (ν 0) i) * sensingCol x (h 0) (ν 0) i).re =
        (σ ^ 2)⁻¹ *
          (‖h 0‖ ^ 2 * ∑ i : Fin N, ‖x i * dopplerSteeringVec N (ν 0) i‖ ^ 2) := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, sum_star_mul_self_re]
      congr 1
      simp only [sensingCol_apply, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [hre]
    ring

/-- No-IRS (`K = 0`) LoS-only Doppler FIM scalar
`\mathbf{F}_{\nu_0, \nu_0} =
\frac{2 |\alpha_0 h_{\mathrm{LoS}}|^2 \|\mathbf{x} \odot \dot{\mathbf{p}}(\nu_0)\|^2}{\sigma^2}`
under isotropic white Gaussian noise `\mathbf{R} = \sigma^2 \mathbf{I}_N`. -/
theorem noIrs_fimNu0_eq {N : ℕ} (x : Fin N → ℂ) (h α : Fin 1 → ℂ)
    (ν : Fin 1 → ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    fimNuNu x h α ν (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) 0 0 =
      (2 * ‖α 0 * h 0‖ ^ 2 * ∑ n : Fin N, ‖x n * dopplerSteeringDeriv N (ν 0) n‖ ^ 2) /
        σ ^ 2 := by
  have hc : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hσ)
  have hinv := inv_smul_one_complex (N := N) ((σ ^ 2 : ℝ) : ℂ) hc
  simp only [fimNuNu_apply, slepianBangsEntry_def, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [dotProduct_smul, smul_eq_mul, dotProduct]
  have hre : ((((σ ^ 2 : ℝ) : ℂ))⁻¹ *
      ∑ i : Fin N,
        star ((α 0 • sensingDerivCol x (h 0) (ν 0)) i) *
          (α 0 • sensingDerivCol x (h 0) (ν 0)) i).re =
      (σ ^ 2)⁻¹ *
        (‖α 0 * h 0‖ ^ 2 * ∑ i : Fin N, ‖x i * dopplerSteeringDeriv N (ν 0) i‖ ^ 2) := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, sum_star_mul_self_re]
    congr 1
    simp only [Pi.smul_apply, sensingDerivCol_apply, smul_eq_mul, norm_mul, mul_pow,
      mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Pi.star_apply]
  rw [hre]
  ring

end Papers.arxiv_2210_05812

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v3), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13372.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.OperatorInterpolation
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Accardi–Cecchini Stinespring Dilations and the Key Marginal Operator Inequality

This module formalizes the Stinespring dilation construction, tensor-network contraction, and key
marginal operator inequality of Lin, Kim, and Hsieh (*Lett. Math. Phys.* 113, 68 (2023),
`arXiv:2211.13372v3`, Section 2):

1. `stinespringCopyLeft` and `stinespringCopyRight`: general Stinespring copy-isometry lifts
   $\hat{X}|\psi\rangle_A = \sum_k (X|\psi\rangle_A \otimes |k\rangle_B) \otimes |k\rangle_{B^*}$
   satisfying $\hat{X}^\dagger \hat{X} = \mathrm{Tr}_B(X^\dagger X)$.
2. `accardiCecchiniLeft`, `accardiCecchiniRight`, `accardiCecchiniLeftDilated`, and
   `accardiCecchiniCoarseGraining`: the Stinespring dilations $V^{\rho}_{A \to ABB^*}$,
   $V^{\sigma}_{C \to BB^*C}$, and $V^{\rho}_{A \to AB'B^*}$ of the Accardi–Cecchini
   coarse-graining operator, together with isometry and Stinespring dilation identities.
3. `twoIsometryDiagram`, `twoIsometryDiagram_eq`, `threeIsometryProduct`,
   `l2_opNorm_threeIsometryProduct_le_one`, and `threeIsometryProduct_eq`: the diagrammatic
   straightening identity and three-isometry tensor-network contraction
   $$(I_A \otimes V_{B \to B'}^\dagger \otimes I_C)(I_A \otimes I_{B'} \otimes (V^\sigma)^\dagger)
     (V^\rho_{A \to AB'B^*} \otimes I_B \otimes I_C) =
     (\rho_{AB}^{1/2} \otimes \sigma_C^{-1/2})(\rho_A^{-1/2} \otimes \sigma_{BC}^{1/2}).$$
4. `l2_opNorm_half_factor_product_le_one` and `conj_kron_inv_le_one`: the operator-norm contraction
   bound and conjugated sandwich inequality.
5. `key_marginal_inequality`: Lemma 1, establishing
   $\rho_A^{-1} \otimes \sigma_{BC} \leq \rho_{AB}^{-1} \otimes \sigma_C$ for all strictly positive
   definite density matrices $\rho_{AB} \in \mathcal{S}(\mathcal{H}_A \otimes \mathcal{H}_B)_{++}$
   and $\sigma_{BC} \in \mathcal{S}(\mathcal{H}_B \otimes \mathcal{H}_C)_{++}$.

## Main declarations

- `Papers.arxiv_2211_13372.stinespringCopyLeft`,
  `Papers.arxiv_2211_13372.stinespringCopyRight`,
  `Papers.arxiv_2211_13372.stinespringCopyLeft_conjTranspose_mul_self`,
  `Papers.arxiv_2211_13372.stinespringCopyRight_conjTranspose_mul_self`.
- `Papers.arxiv_2211_13372.accardiCecchiniLeft`,
  `Papers.arxiv_2211_13372.accardiCecchiniRight`,
  `Papers.arxiv_2211_13372.accardiCecchiniLeftDilated`,
  `Papers.arxiv_2211_13372.accardiCecchiniCoarseGraining`,
  `Papers.arxiv_2211_13372.accardiCecchiniLeft_stinespring_dilation`,
  `Papers.arxiv_2211_13372.accardiCecchiniLeft_isometry`,
  `Papers.arxiv_2211_13372.accardiCecchiniRight_isometry`,
  `Papers.arxiv_2211_13372.accardiCecchiniLeftDilated_isometry`.
- `Papers.arxiv_2211_13372.twoIsometryDiagram`,
  `Papers.arxiv_2211_13372.twoIsometryDiagram_eq`,
  `Papers.arxiv_2211_13372.threeIsometryProduct`,
  `Papers.arxiv_2211_13372.l2_opNorm_threeIsometryProduct_le_one`,
  `Papers.arxiv_2211_13372.threeIsometryProduct_eq`,
  `Papers.arxiv_2211_13372.l2_opNorm_half_factor_product_le_one`,
  `Papers.arxiv_2211_13372.conj_kron_inv_le_one`.
- `Papers.arxiv_2211_13372.key_marginal_inequality`: Lemma 1.

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v3`, lines 84–247):
  - Lemma 1 (`\label{lemma:key}`, lines 85–91): `key_marginal_inequality`.
  - Accardi–Cecchini Stinespring dilations $V^{\rho}_{A \to ABB^*}$ (line 95),
    $V^{\sigma}_{C \to BB^*C}$ (line 99), and $V^{\rho}_{A \to AB'B^*}$ (line 105):
    `accardiCecchiniLeft`, `accardiCecchiniRight`, `accardiCecchiniLeftDilated`.
  - Parenthetical partial-trace identity $\hat{X}^\dagger \hat{X} = \mathrm{Tr}_B(X^\dagger X)$
    (line 97): `stinespringCopyLeft_conjTranspose_mul_self`.
  - Remark on Stinespring dilation of the Accardi–Cecchini coarse-graining operator (lines
    245–247): `accardiCecchiniCoarseGraining` and `accardiCecchiniLeft_stinespring_dilation`.
  - Tensor-network contraction (`\label{eq:calculation}`, lines 107–121, and diagrammatic
    straightening, lines 169–243): `twoIsometryDiagram`, `twoIsometryDiagram_eq`,
    `threeIsometryProduct`, `l2_opNorm_threeIsometryProduct_le_one`, and
    `threeIsometryProduct_eq`.
  - Contraction bound and conjugated sandwich inequality (lines 123–129):
    `l2_opNorm_half_factor_product_le_one` and `conj_kron_inv_le_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### Stinespring Copy-Isometry Lifts and Accardi–Cecchini Dilations -/

section CopyLifts

variable {R A B C : Type*}

/-- Stinespring copy-isometry lift on the right subsystem: given `X : Matrix (A × B) (A × B) R`,
defines $\hat{X} : \mathcal{H}_A \to \mathcal{H}_A \otimes \mathcal{H}_B \otimes \mathcal{H}_{B^*}$
by $\hat{X}|\psi\rangle_A = \sum_k (X(|\psi\rangle_A \otimes |k\rangle_B)) \otimes |k\rangle_{B^*}$,
with matrix entries $\hat{X}_{(a, b'), k; a'} = X_{(a, b'), (a', k)}$. -/
def stinespringCopyLeft (X : Matrix (A × B) (A × B) R) : Matrix ((A × B) × B) A R :=
  fun p a' ↦ X p.1 (a', p.2)

/-- Symmetrical Stinespring copy-isometry lift on the left subsystem: given
`Y : Matrix (B × C) (B × C) R`, defines
$\hat{Y} : \mathcal{H}_C \to \mathcal{H}_{B^*} \otimes \mathcal{H}_B \otimes \mathcal{H}_C$ by
$\hat{Y}|\phi\rangle_C = \sum_k |k\rangle_{B^*} \otimes (Y(|k\rangle_B \otimes |\phi\rangle_C))$,
with matrix entries $\hat{Y}_{k, (b', c); c'} = Y_{(b', c), (k, c')}$. -/
def stinespringCopyRight (Y : Matrix (B × C) (B × C) R) : Matrix (B × (B × C)) C R :=
  fun p c' ↦ Y p.2 (p.1, c')

/-- Definitional expansion of `stinespringCopyLeft`. -/
theorem stinespringCopyLeft_def (X : Matrix (A × B) (A × B) R) :
    stinespringCopyLeft X = fun p a' ↦ X p.1 (a', p.2) := by
  rfl

/-- Definitional expansion of `stinespringCopyRight`. -/
theorem stinespringCopyRight_def (Y : Matrix (B × C) (B × C) R) :
    stinespringCopyRight Y = fun p c' ↦ Y p.2 (p.1, c') := by
  rfl

/-- Entrywise evaluation of `stinespringCopyLeft`. -/
@[simp, grind =]
theorem stinespringCopyLeft_apply (X : Matrix (A × B) (A × B) R) (a a' : A) (b k : B) :
    stinespringCopyLeft X ((a, b), k) a' = X (a, b) (a', k) := by
  rfl

/-- Entrywise evaluation of `stinespringCopyRight`. -/
@[simp, grind =]
theorem stinespringCopyRight_apply (Y : Matrix (B × C) (B × C) R) (k b : B) (c c' : C) :
    stinespringCopyRight Y (k, (b, c)) c' = Y (b, c) (k, c') := by
  rfl

/-- General bilinear Stinespring copy contraction on the right subsystem:
$\hat{X}^\dagger \hat{Z} = \mathrm{Tr}_B(X^\dagger Z)$. -/
theorem stinespringCopyLeft_conjTranspose_mul [Semiring R] [StarAddMonoid R] [Fintype A] [Fintype B]
    (X Z : Matrix (A × B) (A × B) R) :
    (stinespringCopyLeft X)ᴴ * stinespringCopyLeft Z = Matrix.partialTraceRight (Xᴴ * Z) := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringCopyLeft_apply,
    Matrix.partialTraceRight_apply, Fintype.sum_prod_type]
  calc ∑ x : A, ∑ y : B, ∑ k : B, star (X (x, y) (a₁, k)) * Z (x, y) (a₂, k)
      = ∑ x : A, ∑ k : B, ∑ y : B, star (X (x, y) (a₁, k)) * Z (x, y) (a₂, k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : B, ∑ x : A, ∑ y : B, star (X (x, y) (a₁, k)) * Z (x, y) (a₂, k) :=
        Finset.sum_comm

/-- General Stinespring copy identity:
$\hat{X}^\dagger \hat{X} = \mathrm{Tr}_B(X^\dagger X)$. -/
theorem stinespringCopyLeft_conjTranspose_mul_self [Semiring R] [StarAddMonoid R]
    [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) R) :
    (stinespringCopyLeft X)ᴴ * stinespringCopyLeft X = Matrix.partialTraceRight (Xᴴ * X) :=
  stinespringCopyLeft_conjTranspose_mul X X

/-- Symmetrical Stinespring copy identity:
$\hat{Y}^\dagger \hat{Y} = \mathrm{Tr}_B(Y^\dagger Y)$. -/
theorem stinespringCopyRight_conjTranspose_mul_self [Semiring R] [StarAddMonoid R]
    [Fintype B] [Fintype C] (Y : Matrix (B × C) (B × C) R) :
    (stinespringCopyRight Y)ᴴ * stinespringCopyRight Y = Matrix.partialTraceLeft (Yᴴ * Y) := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringCopyRight_apply,
    Matrix.partialTraceLeft_apply, Fintype.sum_prod_type]

/-- Action of `M ⊗ₖ 1` on `stinespringCopyLeft X`. -/
theorem kronecker_one_mul_stinespringCopyLeft [CommSemiring R] [Fintype A] [Fintype B]
    [DecidableEq B] (M X : Matrix (A × B) (A × B) R) :
    (M ⊗ₖ (1 : Matrix B B R)) * stinespringCopyLeft X = stinespringCopyLeft (M * X) := by
  ext ⟨⟨a, b⟩, k⟩ a'
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, stinespringCopyLeft_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end CopyLifts

section StinespringDilations

variable {𝕜 A B C B' : Type*} [RCLike 𝕜]

/-- The Stinespring dilation $V^\rho_{A \to ABB^*} = \rho_{AB}^{1/2} \rho_A^{-1/2}
\sum_k |k\rangle_B |k\rangle_{B^*}$ of the Accardi–Cecchini coarse-graining operator for
$\rho_{AB}$. -/
def accardiCecchiniLeft [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) 𝕜) : Matrix ((A × B) × B) A 𝕜 :=
  stinespringCopyLeft
    ((ρ ^ ((1 / 2 : ℝ))) * (((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) ⊗ₖ (1 : Matrix B B 𝕜)))

/-- Definitional expansion of `accardiCecchiniLeft`. -/
theorem accardiCecchiniLeft_def [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) 𝕜) :
    accardiCecchiniLeft ρ = stinespringCopyLeft
      ((ρ ^ ((1 / 2 : ℝ))) *
        (((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) ⊗ₖ (1 : Matrix B B 𝕜))) := by
  rfl

/-- The Stinespring dilation $V^\sigma_{C \to BB^*C} = \sigma_{BC}^{1/2} \sigma_C^{-1/2}
\sum_k |k\rangle_B |k\rangle_{B^*}$ of the Accardi–Cecchini coarse-graining operator for
$\sigma_{BC}$. -/
def accardiCecchiniRight [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (σ : Matrix (B × C) (B × C) 𝕜) : Matrix (B × (B × C)) C 𝕜 :=
  stinespringCopyRight
    ((σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ)))))

/-- Definitional expansion of `accardiCecchiniRight`. -/
theorem accardiCecchiniRight_def [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (σ : Matrix (B × C) (B × C) 𝕜) :
    accardiCecchiniRight σ = stinespringCopyRight
      ((σ ^ ((1 / 2 : ℝ))) *
        ((1 : Matrix B B 𝕜) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ))))) := by
  rfl

/-- Dilated Stinespring operator $V^\rho_{A \to AB'B^*} = (I_A \otimes V_{B \to B'} \otimes I_{B^*})
V^\rho_{A \to ABB^*}$ associated with an auxiliary operator $V_{B \to B'}$. -/
def accardiCecchiniLeftDilated [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : Matrix B' B 𝕜) (ρ : Matrix (A × B) (A × B) 𝕜) : Matrix ((A × B') × B) A 𝕜 :=
  (((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix B B 𝕜)) * accardiCecchiniLeft ρ

/-- Definitional expansion of `accardiCecchiniLeftDilated`. -/
theorem accardiCecchiniLeftDilated_def [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (V : Matrix B' B 𝕜) (ρ : Matrix (A × B) (A × B) 𝕜) :
    accardiCecchiniLeftDilated V ρ =
      (((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix B B 𝕜)) * accardiCecchiniLeft ρ := by
  rfl

/-- The Accardi–Cecchini coarse-graining (generalized conditional expectation) operator
$\mathcal{E}^\rho_{AB \to A}(M) = \rho_A^{-1/2} \mathrm{Tr}_B(\rho_{AB}^{1/2} M \rho_{AB}^{1/2})
\rho_A^{-1/2}$. -/
def accardiCecchiniCoarseGraining [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ M : Matrix (A × B) (A × B) 𝕜) : Matrix A A 𝕜 :=
  ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) *
    Matrix.partialTraceRight ((ρ ^ ((1 / 2 : ℝ))) * M * (ρ ^ ((1 / 2 : ℝ)))) *
    ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ)))

/-- Definitional expansion of `accardiCecchiniCoarseGraining`. -/
theorem accardiCecchiniCoarseGraining_def [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ M : Matrix (A × B) (A × B) 𝕜) :
    accardiCecchiniCoarseGraining ρ M =
      ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) *
        Matrix.partialTraceRight ((ρ ^ ((1 / 2 : ℝ))) * M * (ρ ^ ((1 / 2 : ℝ)))) *
        ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) := by
  rfl

private lemma rpow_half_mul_rpow_half_eq_self {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.PosDef) :
    (P ^ ((1 / 2 : ℝ))) * (P ^ ((1 / 2 : ℝ))) = P := by
  have h1 : (P ^ ((1 / 2 : ℝ))) * (P ^ ((1 / 2 : ℝ))) = P ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by
    simp_rw [CFC.rpow_eq_cfc_real hP.posSemidef.nonneg]
    rw [← cfc_mul _ _ P (P.finite_real_spectrum.continuousOn _)
      (P.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun r hr ↦ ?_
    have hrpos : 0 < r := (isStrictlyPositive_iff_posDef.2 hP).spectrum_pos hr
    exact (Real.rpow_add hrpos (1 / 2) (1 / 2)).symm
  rw [h1, add_halves, CFC.rpow_one P hP.posSemidef.nonneg]

private lemma rpow_neg_half_mul_rpow_half {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.PosDef) :
    (P ^ (-(1 / 2 : ℝ))) * (P ^ ((1 / 2 : ℝ))) = 1 := by
  have hfin := P.finite_real_spectrum
  simp_rw [CFC.rpow_eq_cfc_real hP.posSemidef.nonneg]
  rw [← cfc_mul _ _ P (hfin.continuousOn _) (hfin.continuousOn _)]
  have hconst : (1 : Matrix m m 𝕜) = cfc (fun _ : ℝ ↦ (1 : ℝ)) P := by
    rw [cfc_const (1 : ℝ) P, Algebra.algebraMap_eq_smul_one, one_smul]
  rw [hconst]
  refine cfc_congr fun r hr ↦ ?_
  have hrpos : 0 < r := (isStrictlyPositive_iff_posDef.2 hP).spectrum_pos hr
  rw [← Real.rpow_add hrpos, neg_add_cancel, Real.rpow_zero]

private lemma rpow_half_mul_rpow_neg_half {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.PosDef) :
    (P ^ ((1 / 2 : ℝ))) * (P ^ (-(1 / 2 : ℝ))) = 1 := by
  have hfin := P.finite_real_spectrum
  simp_rw [CFC.rpow_eq_cfc_real hP.posSemidef.nonneg]
  rw [← cfc_mul _ _ P (hfin.continuousOn _) (hfin.continuousOn _)]
  have hconst : (1 : Matrix m m 𝕜) = cfc (fun _ : ℝ ↦ (1 : ℝ)) P := by
    rw [cfc_const (1 : ℝ) P, Algebra.algebraMap_eq_smul_one, one_smul]
  rw [hconst]
  refine cfc_congr fun r hr ↦ ?_
  have hrpos : 0 < r := (isStrictlyPositive_iff_posDef.2 hP).spectrum_pos hr
  rw [← Real.rpow_add hrpos, add_neg_cancel, Real.rpow_zero]

private lemma rpow_neg_half_mul_self_mul_rpow_neg_half {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.PosDef) :
    (P ^ (-(1 / 2 : ℝ))) * P * (P ^ (-(1 / 2 : ℝ))) = 1 := by
  have hsq := (rpow_half_mul_rpow_half_eq_self hP).symm
  calc (P ^ (-(1 / 2 : ℝ))) * P * (P ^ (-(1 / 2 : ℝ)))
      = (P ^ (-(1 / 2 : ℝ))) * ((P ^ ((1 / 2 : ℝ))) * (P ^ ((1 / 2 : ℝ)))) *
          (P ^ (-(1 / 2 : ℝ))) :=
        congrArg (fun M ↦ (P ^ (-(1 / 2 : ℝ))) * M * (P ^ (-(1 / 2 : ℝ)))) hsq
    _ = ((P ^ (-(1 / 2 : ℝ))) * (P ^ ((1 / 2 : ℝ)))) *
          ((P ^ ((1 / 2 : ℝ))) * (P ^ (-(1 / 2 : ℝ)))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [rpow_neg_half_mul_rpow_half hP, rpow_half_mul_rpow_neg_half hP, Matrix.one_mul]

private lemma isHermitian_rpow_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : P.PosSemidef) (s : ℝ) : (P ^ s).IsHermitian := by
  rw [CFC.rpow_eq_cfc_real hP.nonneg]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ P)

/-- `accardiCecchiniLeft ρ` is the Stinespring dilation of the Accardi–Cecchini coarse-graining
operator `accardiCecchiniCoarseGraining ρ`:
$(V^\rho_{A \to ABB^*})^\dagger (M \otimes I_{B^*}) V^\rho_{A \to ABB^*} =
\mathcal{E}^\rho_{AB \to A}(M)$. -/
theorem accardiCecchiniLeft_stinespring_dilation [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    (M : Matrix (A × B) (A × B) 𝕜) :
    (accardiCecchiniLeft ρ)ᴴ * (M ⊗ₖ (1 : Matrix B B 𝕜)) * accardiCecchiniLeft ρ =
      accardiCecchiniCoarseGraining ρ M := by
  have hρA : (Matrix.partialTraceRight ρ).PosDef := hρ.partialTraceRight.posDef
  set P : Matrix A A 𝕜 := (Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))
  have hP_herm : P.IsHermitian := isHermitian_rpow_of_posSemidef hρA.posSemidef _
  have hhalf_herm : (ρ ^ ((1 / 2 : ℝ))).IsHermitian :=
    isHermitian_rpow_of_posSemidef hρ.posDef.posSemidef _
  rw [accardiCecchiniLeft_def, Matrix.mul_assoc, kronecker_one_mul_stinespringCopyLeft,
    stinespringCopyLeft_conjTranspose_mul]
  have hprod :
      ((ρ ^ ((1 / 2 : ℝ))) * (P ⊗ₖ (1 : Matrix B B 𝕜)))ᴴ *
          (M * ((ρ ^ ((1 / 2 : ℝ))) * (P ⊗ₖ (1 : Matrix B B 𝕜)))) =
        (P ⊗ₖ (1 : Matrix B B 𝕜)) * ((ρ ^ ((1 / 2 : ℝ))) * M * (ρ ^ ((1 / 2 : ℝ)))) *
          (P ⊗ₖ (1 : Matrix B B 𝕜)) := by
    rw [conjTranspose_mul, conjTranspose_kronecker, hP_herm.eq, conjTranspose_one, hhalf_herm.eq]
    simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.partialTraceRight_mul_kronecker_one, Matrix.partialTraceRight_kronecker_one_mul,
    accardiCecchiniCoarseGraining_def]

/-- `accardiCecchiniLeft ρ` is an isometry: `(V^ρ)ᴴ * V^ρ = 1`. -/
theorem accardiCecchiniLeft_isometry [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    (accardiCecchiniLeft ρ)ᴴ * accardiCecchiniLeft ρ = 1 := by
  have hρA : (Matrix.partialTraceRight ρ).PosDef := hρ.partialTraceRight.posDef
  have hdil := accardiCecchiniLeft_stinespring_dilation hρ (1 : Matrix (A × B) (A × B) 𝕜)
  rw [Matrix.one_kronecker_one, Matrix.mul_one, accardiCecchiniCoarseGraining_def, Matrix.mul_one,
    rpow_half_mul_rpow_half_eq_self hρ.posDef, rpow_neg_half_mul_self_mul_rpow_neg_half hρA] at hdil
  exact hdil

/-- `accardiCecchiniRight σ` is an isometry: `(V^σ)ᴴ * V^σ = 1`. -/
theorem accardiCecchiniRight_isometry [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : IsStrictDensityMatrix σ) :
    (accardiCecchiniRight σ)ᴴ * accardiCecchiniRight σ = 1 := by
  have hσC : (Matrix.partialTraceLeft σ).PosDef := hσ.partialTraceLeft.posDef
  set Q : Matrix C C 𝕜 := (Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ))
  have hQ_herm : Q.IsHermitian := isHermitian_rpow_of_posSemidef hσC.posSemidef _
  have hhalf_herm : (σ ^ ((1 / 2 : ℝ))).IsHermitian :=
    isHermitian_rpow_of_posSemidef hσ.posDef.posSemidef _
  rw [accardiCecchiniRight_def, stinespringCopyRight_conjTranspose_mul_self]
  have hprod :
      ((σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ Q))ᴴ *
          ((σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ Q)) =
        ((1 : Matrix B B 𝕜) ⊗ₖ Q) * σ * ((1 : Matrix B B 𝕜) ⊗ₖ Q) := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQ_herm.eq, hhalf_herm.eq]
    calc ((1 : Matrix B B 𝕜) ⊗ₖ Q) * (σ ^ ((1 / 2 : ℝ))) *
            ((σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ Q))
        = ((1 : Matrix B B 𝕜) ⊗ₖ Q) * ((σ ^ ((1 / 2 : ℝ))) * (σ ^ ((1 / 2 : ℝ)))) *
            ((1 : Matrix B B 𝕜) ⊗ₖ Q) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix B B 𝕜) ⊗ₖ Q) * σ * ((1 : Matrix B B 𝕜) ⊗ₖ Q) := by
          rw [rpow_half_mul_rpow_half_eq_self hσ.posDef]
  change (((σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ Q))ᴴ *
      ((σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ Q))).partialTraceLeft = 1
  rw [hprod, Matrix.partialTraceLeft_mul_one_kronecker,
    Matrix.partialTraceLeft_one_kronecker_mul, rpow_neg_half_mul_self_mul_rpow_neg_half hσC]

/-- `accardiCecchiniLeftDilated V ρ` is an isometry whenever `V` is an isometry (`Vᴴ * V = 1`). -/
theorem accardiCecchiniLeftDilated_isometry [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] {V : Matrix B' B 𝕜} (hV : Vᴴ * V = 1)
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    (accardiCecchiniLeftDilated V ρ)ᴴ * accardiCecchiniLeftDilated V ρ = 1 := by
  have hmid :
      (((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix B B 𝕜))ᴴ *
        (((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix B B 𝕜)) = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, hV, Matrix.one_kronecker_one]
  calc (accardiCecchiniLeftDilated V ρ)ᴴ * accardiCecchiniLeftDilated V ρ
      = (accardiCecchiniLeft ρ)ᴴ *
          ((((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix B B 𝕜))ᴴ *
            (((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix B B 𝕜))) *
          accardiCecchiniLeft ρ := by
        rw [accardiCecchiniLeftDilated_def, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hmid, Matrix.mul_one, accardiCecchiniLeft_isometry hρ]

end StinespringDilations

/-! ### Tensor-Network Contraction and the Key Marginal Operator Inequality -/

section Contraction

variable {𝕜 A B C B' : Type*} [RCLike 𝕜]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The two-operator composition
`(I_A ⊗ I_{B'} ⊗ (V^σ_{C → BB*C})ᴴ) * (V^ρ_{A → AB'B*} ⊗ I_B ⊗ I_C)`
in the tripartite Stinespring tensor-network contraction. -/
def twoIsometryDiagram [Fintype B'] [DecidableEq B'] (V : Matrix B' B 𝕜)
    (ρ : Matrix (A × B) (A × B) 𝕜) (σ : Matrix (B × C) (B × C) 𝕜) :
    Matrix ((A × B') × C) ((A × B) × C) 𝕜 :=
  let op₂ : Matrix ((A × B') × C) (((A × B') × B) × (B × C)) 𝕜 :=
    ((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ).submatrix
      id (Equiv.prodAssoc (A × B') B (B × C))
  let op₃ : Matrix (((A × B') × B) × (B × C)) ((A × B) × C) 𝕜 :=
    ((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜)).submatrix
      id (Equiv.prodAssoc A B C)
  op₂ * op₃

/-- Definitional expansion of `twoIsometryDiagram`. -/
theorem twoIsometryDiagram_def [Fintype B'] [DecidableEq B'] (V : Matrix B' B 𝕜)
    (ρ : Matrix (A × B) (A × B) 𝕜) (σ : Matrix (B × C) (B × C) 𝕜) :
    twoIsometryDiagram V ρ σ =
      (((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ).submatrix
        id (Equiv.prodAssoc (A × B') B (B × C))) *
      (((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜)).submatrix
        id (Equiv.prodAssoc A B C)) := by
  rfl

/-- The three-isometry product
`(I_A ⊗ V_{B → B'}ᴴ ⊗ I_C) * (I_A ⊗ I_{B'} ⊗ (V^σ)ᴴ) * (V^ρ_{A → AB'B*} ⊗ I_B ⊗ I_C)`
on `(A × B) × C`. -/
def threeIsometryProduct [Fintype B'] [DecidableEq B'] (V : Matrix B' B 𝕜)
    (ρ : Matrix (A × B) (A × B) 𝕜) (σ : Matrix (B × C) (B × C) 𝕜) :
    Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
  (((1 : Matrix A A 𝕜) ⊗ₖ Vᴴ) ⊗ₖ (1 : Matrix C C 𝕜)) * twoIsometryDiagram V ρ σ

/-- Definitional expansion of `threeIsometryProduct`. -/
theorem threeIsometryProduct_def [Fintype B'] [DecidableEq B'] (V : Matrix B' B 𝕜)
    (ρ : Matrix (A × B) (A × B) 𝕜) (σ : Matrix (B × C) (B × C) 𝕜) :
    threeIsometryProduct V ρ σ =
      (((1 : Matrix A A 𝕜) ⊗ₖ Vᴴ) ⊗ₖ (1 : Matrix C C 𝕜)) * twoIsometryDiagram V ρ σ := by
  rfl

private lemma finset_sum_ite_zero {ι : Type*} (P : Prop) [Decidable P] (s : Finset ι)
    (f : ι → 𝕜) : (∑ i ∈ s, if P then f i else 0) = if P then ∑ i ∈ s, f i else 0 := by
  split_ifs <;> simp

/-- Straightening the contracted $B$–$B^*$ leg identifies `twoIsometryDiagram V ρ σ` with
`(I_A ⊗ V_{B → B'} ⊗ I_C) * (ρ_{AB}^{1/2} ⊗ σ_C^{-1/2}) * (ρ_A^{-1/2} ⊗ σ_{BC}^{1/2})`
for any matrix `ρ` on `A × B` and positive semidefinite matrix `σ` on `B × C`. -/
theorem twoIsometryDiagram_eq [Fintype B'] [DecidableEq B'] (V : Matrix B' B 𝕜)
    (ρ : Matrix (A × B) (A × B) 𝕜)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : σ.PosSemidef) :
    twoIsometryDiagram V ρ σ =
      (((1 : Matrix A A 𝕜) ⊗ₖ V) ⊗ₖ (1 : Matrix C C 𝕜)) *
        (((ρ ^ ((1 / 2 : ℝ))) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ)))) *
          kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ)))) := by
  set X : Matrix (A × B) (A × B) 𝕜 :=
    (ρ ^ ((1 / 2 : ℝ))) * (((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) ⊗ₖ (1 : Matrix B B 𝕜))
  set Y : Matrix (B × C) (B × C) 𝕜 :=
    (σ ^ ((1 / 2 : ℝ))) * ((1 : Matrix B B 𝕜) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ))))
  have hY_herm : (σ ^ ((1 / 2 : ℝ))).IsHermitian := isHermitian_rpow_of_posSemidef hσ _
  have hQ_herm : ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ))).IsHermitian :=
    isHermitian_rpow_of_posSemidef hσ.partialTraceLeft _
  have hY_adj : Yᴴ =
      ((1 : Matrix B B 𝕜) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ)))) *
        (σ ^ ((1 / 2 : ℝ))) := by
    simp only [Y, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQ_herm.eq,
      hY_herm.eq]
  have hX_def : accardiCecchiniLeft ρ = stinespringCopyLeft X := accardiCecchiniLeft_def ρ
  have hY_def : accardiCecchiniRight σ = stinespringCopyRight Y := accardiCecchiniRight_def σ
  rw [twoIsometryDiagram_def, accardiCecchiniLeftDilated_def, hX_def, hY_def]
  ext ⟨⟨a, b'⟩, c⟩ ⟨⟨a', b''⟩, c'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    stinespringCopyLeft_apply, stinespringCopyRight_apply, kronAssocLeft_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    finset_sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hlhs :
      (∑ k : B, star (Y (b'', c') (k, c)) * (∑ k' : B, V b' k' * X (a, k') (a', k))) =
      ∑ k' : B, V b' k' * (∑ k : B, X (a, k') (a', k) * Yᴴ (k, c) (b'', c')) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    ring
  rw [hlhs, hY_adj]
  refine Finset.sum_congr rfl fun k' _ ↦ congrArg (V b' k' * ·) ?_
  simp only [Fintype.sum_prod_type, X, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, finset_sum_ite_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ by ring

/-- Tensor-network contraction identity: for any isometry `V : Matrix B' B 𝕜` (`Vᴴ * V = 1`),
any matrix `ρ` on `A × B`, and any positive semidefinite matrix `σ` on `B × C`,
`threeIsometryProduct V ρ σ = (ρ_{AB}^{1/2} ⊗ σ_C^{-1/2}) * (ρ_A^{-1/2} ⊗ σ_{BC}^{1/2})`. -/
theorem threeIsometryProduct_eq [Fintype B'] [DecidableEq B'] {V : Matrix B' B 𝕜}
    (hV : Vᴴ * V = 1) (ρ : Matrix (A × B) (A × B) 𝕜)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : σ.PosSemidef) :
    threeIsometryProduct V ρ σ =
      ((ρ ^ ((1 / 2 : ℝ))) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ)))) *
        kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ))) := by
  rw [threeIsometryProduct_def, twoIsometryDiagram_eq V ρ hσ, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul]

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {M : Matrix m n 𝕜} (hM : Mᴴ * M = 1) : ‖M‖ ≤ 1 := by
  have hpsd : (((1 ^ 2 : ℝ) : 𝕜) • ((1 : Matrix n n 𝕜)ᴴ * 1) - Mᴴ * M).PosSemidef := by
    simp [hM, PosSemidef.zero]
  obtain ⟨M', hM'norm, hM'eq⟩ := (isNormBoundedInterpolable_iff 1 (1 : Matrix n n 𝕜) M).mp
    ((isNormBoundedInterpolable_iff_posSemidef zero_le_one (1 : Matrix n n 𝕜) M).mpr hpsd)
  rw [Matrix.mul_one] at hM'eq
  rwa [← hM'eq]

private lemma l2_opNorm_le_one_of_mul_conjTranspose_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix m n 𝕜} (hM : M * Mᴴ = 1) : ‖M‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_conjTranspose]
  apply l2_opNorm_le_one_of_conjTranspose_mul_self
  simpa using hM

/-- Three-isometry operator-norm bound: for any auxiliary finite type `B'`, any isometry
`V : Matrix B' B 𝕜` (`Vᴴ * V = 1`), and any strictly positive definite density matrices `ρ` and
`σ`, `‖threeIsometryProduct V ρ σ‖ ≤ 1`. -/
theorem l2_opNorm_threeIsometryProduct_le_one [Fintype B'] [DecidableEq B'] {V : Matrix B' B 𝕜}
    (hV : Vᴴ * V = 1) {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : IsStrictDensityMatrix σ) :
    ‖threeIsometryProduct V ρ σ‖ ≤ 1 := by
  rw [threeIsometryProduct_def, twoIsometryDiagram_def]
  set op₁ : Matrix ((A × B) × C) ((A × B') × C) 𝕜 :=
    ((1 : Matrix A A 𝕜) ⊗ₖ Vᴴ) ⊗ₖ (1 : Matrix C C 𝕜)
  set op₂ : Matrix ((A × B') × C) (((A × B') × B) × (B × C)) 𝕜 :=
    ((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ).submatrix
      id (Equiv.prodAssoc (A × B') B (B × C))
  set op₃ : Matrix (((A × B') × B) × (B × C)) ((A × B) × C) 𝕜 :=
    ((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜)).submatrix
      id (Equiv.prodAssoc A B C)
  have hop₁ : ‖op₁‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_mul_conjTranspose_self
    simp only [op₁, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      ← mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_kronecker_one]
  have hop₂ : ‖op₂‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_mul_conjTranspose_self
    ext p q
    simp only [op₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp (Equiv.prodAssoc (A × B') B (B × C))
      fun x ↦ ((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ) p x *
        star (((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ) q x)]
    have hmul :
        ((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ) *
            ((1 : Matrix (A × B') (A × B') 𝕜) ⊗ₖ (accardiCecchiniRight σ)ᴴ)ᴴ = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
        ← mul_kronecker_mul, Matrix.one_mul, accardiCecchiniRight_isometry hσ,
        Matrix.one_kronecker_one]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_fun₂ hmul p q
  have hop₃ : ‖op₃‖ ≤ 1 := by
    apply l2_opNorm_le_one_of_conjTranspose_mul_self
    let e := Equiv.prodAssoc A B C
    have hsub : op₃ᴴ * op₃ =
        (((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜))ᴴ *
          ((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜))).submatrix e e := by
      ext p q
      simp [op₃, Matrix.mul_apply, Matrix.conjTranspose_apply, e]
    have hmul :
        ((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜))ᴴ *
          ((accardiCecchiniLeftDilated V ρ) ⊗ₖ (1 : Matrix (B × C) (B × C) 𝕜)) = 1 := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        accardiCecchiniLeftDilated_isometry hV hρ, Matrix.one_mul, Matrix.one_kronecker_one]
    rw [hsub, hmul]
    ext p q
    simp [Matrix.one_apply, e.injective.eq_iff]
  calc ‖op₁ * (op₂ * op₃)‖
      ≤ ‖op₁‖ * ‖op₂ * op₃‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖op₁‖ * (‖op₂‖ * ‖op₃‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul hop₁ (mul_le_mul hop₂ hop₃ (norm_nonneg _) zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = 1 := by norm_num

/-- Operator-norm contraction bound: for any strictly positive definite density matrices `ρ` on
`A × B` and `σ` on `B × C`,
`‖(ρ_{AB}^{1/2} ⊗ σ_C^{-1/2}) * (ρ_A^{-1/2} ⊗ σ_{BC}^{1/2})‖ ≤ 1`. -/
theorem l2_opNorm_half_factor_product_le_one {ρ : Matrix (A × B) (A × B) 𝕜}
    (hρ : IsStrictDensityMatrix ρ) {σ : Matrix (B × C) (B × C) 𝕜}
    (hσ : IsStrictDensityMatrix σ) :
    ‖((ρ ^ ((1 / 2 : ℝ))) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ)))) *
      kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ)))‖ ≤ 1 := by
  have hV : (1 : Matrix B B 𝕜)ᴴ * 1 = 1 := by rw [conjTranspose_one, Matrix.one_mul]
  rw [← threeIsometryProduct_eq hV ρ hσ.posDef.posSemidef]
  exact l2_opNorm_threeIsometryProduct_le_one hV hρ hσ

/-- Conjugated sandwich inequality: for any strictly positive definite density matrices `ρ` on
`A × B` and `σ` on `B × C`,
`(\rho_A^{-1/2} \otimes \sigma_{BC}^{1/2}) (\rho_{AB} \otimes \sigma_C^{-1})
 (\rho_A^{-1/2} \otimes \sigma_{BC}^{1/2}) \leq I_{ABC}`. -/
theorem conj_kron_inv_le_one {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : IsStrictDensityMatrix σ) :
    kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ))) *
        (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) *
        kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ))) ≤ 1 := by
  have hσC : (Matrix.partialTraceLeft σ).PosDef := hσ.partialTraceLeft.posDef
  set L : Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
    (ρ ^ ((1 / 2 : ℝ))) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ)))
  set R : Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
    kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ)))
  have hW_norm : ‖L * R‖ ≤ 1 := l2_opNorm_half_factor_product_le_one hρ hσ
  have hpsd : (1 - (L * R)ᴴ * (L * R)).PosSemidef := by
    have h := (isNormBoundedInterpolable_iff_posSemidef zero_le_one
      (1 : Matrix ((A × B) × C) ((A × B) × C) 𝕜) (L * R)).mp
        ((isNormBoundedInterpolable_iff 1 _ _).mpr ⟨L * R, hW_norm, Matrix.mul_one _⟩)
    simpa only [one_pow, RCLike.ofReal_one, one_smul, conjTranspose_one, Matrix.one_mul] using h
  have hL_herm : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker,
      (isHermitian_rpow_of_posSemidef hρ.posDef.posSemidef _).eq,
      (isHermitian_rpow_of_posSemidef hσC.posSemidef _).eq]
  have hR_herm : R.IsHermitian :=
    isHermitian_kronAssocLeft
      (isHermitian_rpow_of_posSemidef hρ.partialTraceRight.posDef.posSemidef _)
      (isHermitian_rpow_of_posSemidef hσ.posDef.posSemidef _)
  have hLL : L * L = ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹ := by
    have hσ_sq :
        ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ))) *
          ((Matrix.partialTraceLeft σ) ^ (-(1 / 2 : ℝ))) =
          (Matrix.partialTraceLeft σ)⁻¹ := by
      rw [← posDef_rpow_inv hσC (1 / 2), rpow_half_mul_rpow_half_eq_self hσC.inv]
    simp only [L, ← mul_kronecker_mul, rpow_half_mul_rpow_half_eq_self hρ.posDef, hσ_sq]
  have hW_eq : (L * R)ᴴ * (L * R) = R * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * R := by
    calc (L * R)ᴴ * (L * R)
        = R * (L * L) * R := by
          rw [conjTranspose_mul, hL_herm.eq, hR_herm.eq]
          simp only [Matrix.mul_assoc]
      _ = R * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * R := by rw [hLL]
  rw [hW_eq] at hpsd
  exact Matrix.le_iff.mpr hpsd

end Contraction

section MainKeyLemma

variable {𝕜 A B C : Type*} [RCLike 𝕜]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]

/-- Key marginal operator inequality: for any strictly positive definite density matrices
`ρ : Matrix (A × B) (A × B) 𝕜` and `σ : Matrix (B × C) (B × C) 𝕜` over an `RCLike` scalar field
`𝕜`,
$$\rho_A^{-1} \otimes \sigma_{BC} \leq \rho_{AB}^{-1} \otimes \sigma_C.$$ -/
theorem key_marginal_inequality {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : IsStrictDensityMatrix σ) :
    kronAssocLeft (Matrix.partialTraceRight ρ)⁻¹ σ ≤
      ρ⁻¹ ⊗ₖ Matrix.partialTraceLeft σ := by
  classical
  have hρA : (Matrix.partialTraceRight ρ).PosDef := hρ.partialTraceRight.posDef
  have hσC : (Matrix.partialTraceLeft σ).PosDef := hσ.partialTraceLeft.posDef
  set R : Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
    kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-(1 / 2 : ℝ))) (σ ^ ((1 / 2 : ℝ)))
  set S : Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
    kronAssocLeft ((Matrix.partialTraceRight ρ) ^ ((1 / 2 : ℝ))) (σ ^ (-(1 / 2 : ℝ)))
  have hS_herm : S.IsHermitian :=
    isHermitian_kronAssocLeft (isHermitian_rpow_of_posSemidef hρA.posSemidef _)
      (isHermitian_rpow_of_posSemidef hσ.posDef.posSemidef _)
  have hRS : R * S = 1 := by
    simp only [R, S, kronAssocLeft_mul_kronAssocLeft, rpow_neg_half_mul_rpow_half hρA,
      rpow_half_mul_rpow_neg_half hσ.posDef, kronAssocLeft_one_one]
  have hSR : S * R = 1 := by
    simp only [R, S, kronAssocLeft_mul_kronAssocLeft, rpow_half_mul_rpow_neg_half hρA,
      rpow_neg_half_mul_rpow_half hσ.posDef, kronAssocLeft_one_one]
  have hSS : S * S = kronAssocLeft (Matrix.partialTraceRight ρ) σ⁻¹ := by
    have hσ_sq : (σ ^ (-(1 / 2 : ℝ))) * (σ ^ (-(1 / 2 : ℝ))) = σ⁻¹ := by
      rw [← posDef_rpow_inv hσ.posDef (1 / 2), rpow_half_mul_rpow_half_eq_self hσ.posDef.inv]
    simp only [S, kronAssocLeft_mul_kronAssocLeft, rpow_half_mul_rpow_half_eq_self hρA, hσ_sq]
  have hconj_psd :
      (Sᴴ * (1 - R * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * R) * S).PosSemidef :=
    (Matrix.le_iff.mp (conj_kron_inv_le_one hρ hσ)).conjTranspose_mul_mul_same S
  have hconj_eq :
      Sᴴ * (1 - R * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * R) * S =
        kronAssocLeft (Matrix.partialTraceRight ρ) σ⁻¹ -
          (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) := by
    rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS]
    have hmid :
        S * (R * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * R) * S =
          ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹ := by
      calc S * (R * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * R) * S
          = (S * R) * (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹) * (R * S) := by
            simp only [Matrix.mul_assoc]
        _ = ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹ := by
            rw [hSR, hRS, Matrix.one_mul, Matrix.mul_one]
    rw [hmid]
  rw [hconj_eq] at hconj_psd
  have hpre : ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹ ≤
      kronAssocLeft (Matrix.partialTraceRight ρ) σ⁻¹ :=
    Matrix.le_iff.mpr hconj_psd
  have hlhs_pd : (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹).PosDef :=
    hρ.posDef.kronecker hσC.inv
  have hinv := hlhs_pd.inv_le_inv hpre
  have hinv_rhs : (ρ ⊗ₖ (Matrix.partialTraceLeft σ)⁻¹)⁻¹ = ρ⁻¹ ⊗ₖ Matrix.partialTraceLeft σ := by
    rw [inv_kronecker, Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hσC.isUnit)]
  have hinv_lhs : (kronAssocLeft (Matrix.partialTraceRight ρ) σ⁻¹)⁻¹ =
      kronAssocLeft (Matrix.partialTraceRight ρ)⁻¹ σ := by
    rw [kronAssocLeft_inv hρA.isUnit hσ.posDef.inv.isUnit,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hσ.posDef.isUnit)]
  rwa [hinv_lhs, hinv_rhs] at hinv

/-- Concrete non-vacuity witness for `key_marginal_inequality` on three qubits (`Fin 2`), with
correlated (non-product) strictly positive definite two-qubit density matrices `ρ` and `σ`. -/
theorem key_marginal_inequality_witness_fin_two :
    ∃ (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsStrictDensityMatrix ρ ∧ IsStrictDensityMatrix σ ∧
      ρ ≠ ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft ∧
      kronAssocLeft (Matrix.partialTraceRight ρ)⁻¹ σ ≤
        ρ⁻¹ ⊗ₖ Matrix.partialTraceLeft σ := by
  let ψ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
  set P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := vecMulVec ψ (star ψ)
  set U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  set ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • P
  have hP_psd : P.PosSemidef := posSemidef_vecMulVec_self_star ψ
  have hP_tr : P.trace = 1 := by
    simp only [P, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ψ, Pi.star_apply, Prod.mk.injEq]
    norm_num
  have hU : IsStrictDensityMatrix U := isStrictDensityMatrix_inv_card_smul_one
  have hρ : IsStrictDensityMatrix ρ := by
    refine isStrictDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · exact (hU.posDef.smul (by norm_num : (0 : ℝ) < 1 / 2)).add_posSemidef
        (hP_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    · calc ρ.trace = ((1 / 2 : ℝ) • U).trace + ((1 / 2 : ℝ) • P).trace := trace_add _ _
        _ = (1 / 2 : ℝ) • U.trace + (1 / 2 : ℝ) • P.trace := by
          rw [trace_smul (1 / 2 : ℝ) U, trace_smul (1 / 2 : ℝ) P]
        _ = 1 := by
          rw [hU.trace, hP_tr]
          simp [RCLike.real_smul_eq_coe_mul]
          norm_num
  have hcorr : ρ ≠ ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft := by
    intro h
    have h00 := congr_fun₂ h (0, 0) (0, 0)
    simp only [ρ, U, P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
      kroneckerMap_apply, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Fin.sum_univ_two, Fintype.card_prod, Fintype.card_fin, ψ, Pi.star_apply, Prod.mk.injEq,
      RCLike.real_smul_eq_coe_mul] at h00
    norm_num at h00
  exact ⟨ρ, ρ, hρ, hρ, hcorr, key_marginal_inequality hρ hρ⟩

end MainKeyLemma

end Papers.arxiv_2211_13372

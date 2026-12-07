module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v3), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.PolarDecomposition

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2204_13033.ContinuousTime
import Papers.arxiv_2204_13033.DiscreteTime
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cayley Transformations Between Continuous-Time and Discrete-Time Linear Systems

Bilinear Cayley and inverse Cayley transformations, Lyapunov stability preservation, defect-kernel
congruences, and equality of hypocoercivity and hypocontractivity indices from Section 4 of
`arXiv:2204.13033v3` (`AAM-2022-HCIndex_rev.tex`), proved under standard Lean axioms:

1. **Cayley, inverse Cayley, and scaled Cayley transformations**: definitions, factor commutation,
   resolvent identities, and mutual inverse identities on nonsingular domains.
2. **Forward and inverse Cayley preservation properties**: invertibility of `1 - Ac` and
   preservation of Lyapunov stability under forward and inverse Cayley transformations, spectral
   preservation between negative hypocoercivity and hypocontractivity, congruence identities
   relating `-Ac_H` and `1 - Adᴴ * Ad`, linear equivalences and equalities of dimension and rank
   between `ker Ac_H` and `ker (1 - Adᴴ * Ad)`, and existence of unimodular complex shifts avoiding
   `spectrum ℂ Ad`.
3. **Equality of hypocoercivity and hypocontractivity indices and lower bounds**: horizon-by-horizon
   Gramian positivity equivalence, finite-index Gramian positive definiteness, index equality
   `hypocontractivityIndex Ad = hypocoercivityIndex (-Ac)` under both transformations, and
   matching `(n - rank) / rank` defect-index lower bounds.

## Main declarations

- Cayley, inverse Cayley, and scaled Cayley transformations:
  `cayleyTransformMatrix`, `cayleyTransformMatrix_eq_inv_mul`,
  `cayleyTransformMatrix_eq_two_smul_inv_sub_one`, `invCayleyTransformMatrix`,
  `invCayleyTransformMatrix_eq_inv_mul`, `invCayleyTransformMatrix_cayleyTransformMatrix`,
  `cayleyTransformMatrix_invCayleyTransformMatrix`, `scaledCayleyTransformMatrix`.
- Forward and inverse Cayley preservation and kernel equivalences:
  `isUnit_one_sub_of_isLyapunovStableODE`, `isUnit_one_sub_conjTranspose_of_isLyapunovStableODE`,
  `IsLyapunovStableODE.isLyapunovStableDDE_cayleyTransformMatrix`,
  `IsNegHypocoercive.isHypocontractive_cayleyTransformMatrix`,
  `one_sub_conjTranspose_mul_cayleyTransformMatrix`,
  `IsSemiDissipative.isSemiContractive_cayleyTransformMatrix`, `kerSelfAdjointPartEquivCayley`,
  `finrank_ker_selfAdjointPart_eq_ker_cayleyTransformMatrix`,
  `rank_selfAdjointPart_eq_rank_one_sub_cayleyTransformMatrix`, `lem_cayley`,
  `isUnit_add_one_of_notMem_spectrum`,
  `IsLyapunovStableDDE.isLyapunovStableODE_invCayleyTransformMatrix`,
  `IsHypocontractive.isNegHypocoercive_invCayleyTransformMatrix`,
  `selfAdjointPart_invCayleyTransformMatrix`,
  `IsSemiContractive.isSemiDissipative_invCayleyTransformMatrix`,
  `kerOneSubConjTransposeMulEquivInvCayley`, `lem_cayley_inverse`,
  `exists_norm_eq_one_neg_notMem_spectrum`.
- Index preservation and defect-rank lower bounds:
  `posDef_hypocontractivityGram_cayleyTransformMatrix_iff`, `thm_cayley_i`, `thm_cayley_ii`,
  `hypocoercivityIndex_ge_card_sub_rank_div_rank`,
  `hypocontractivityIndex_ge_card_sub_rank_div_rank`, `rem_cayley_defect_lower_bounds`.

## Source correspondence

- `arXiv:2204.13033v3`, `\eqref{cayley}`, `\eqref{I-AhA}`, Remark 4.2:
  `cayleyTransformMatrix`, `isUnit_one_sub_of_isLyapunovStableODE`,
  `IsLyapunovStableODE.isLyapunovStableDDE_cayleyTransformMatrix`,
  `one_sub_conjTranspose_mul_cayleyTransformMatrix`, `kerSelfAdjointPartEquivCayley`,
  `rank_selfAdjointPart_eq_rank_one_sub_cayleyTransformMatrix`, `lem_cayley`.
- `\eqref{inv-cayley}`, `\eqref{mAH}`,
  `\label{invcayley}`:
  `invCayleyTransformMatrix`, `isUnit_add_one_of_notMem_spectrum`,
  `IsLyapunovStableDDE.isLyapunovStableODE_invCayleyTransformMatrix`,
  `selfAdjointPart_invCayleyTransformMatrix`, `kerOneSubConjTransposeMulEquivInvCayley`,
  `lem_cayley_inverse`, `exists_norm_eq_one_neg_notMem_spectrum`.
- `\label{thm:Cayley}`, Remark 4.2, `\eqref{sc-cayley}`:
  `posDef_hypocontractivityGram_cayleyTransformMatrix_iff`, `thm_cayley_i`, `thm_cayley_ii`,
  `hypocoercivityIndex_ge_card_sub_rank_div_rank`,
  `hypocontractivityIndex_ge_card_sub_rank_div_rank`, `rem_cayley_defect_lower_bounds`,
  `scaledCayleyTransformMatrix`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder

/-! ### 1. Cayley, Inverse Cayley, and Scaled Cayley Transformations -/

section CayleyDefs
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma nonsing_inv_eq_of_mul_eq_one {B C : Matrix n n ℂ} (h : B * C = 1) :
    IsUnit B ∧ B⁻¹ = C := by
  have hdet : IsUnit B.det :=
    isUnit_of_mul_isUnit_left (by rw [← det_mul, h, det_one]; exact isUnit_one)
  refine ⟨(isUnit_iff_isUnit_det B).mpr hdet, ?_⟩
  calc B⁻¹ = B⁻¹ * (B * C) := by rw [h, Matrix.mul_one]
    _ = (B⁻¹ * B) * C := (Matrix.mul_assoc _ _ _).symm
    _ = C := by rw [nonsing_inv_mul B hdet, Matrix.one_mul]

/-- The Cayley transformation `(1 + Ac) * (1 - Ac)⁻¹` mapping a continuous-time generator `Ac` to a
discrete-time system matrix. -/
def cayleyTransformMatrix (Ac : Matrix n n ℂ) : Matrix n n ℂ := (1 + Ac) * (1 - Ac)⁻¹

/-- Definitional unfolding of `cayleyTransformMatrix`. -/
theorem cayleyTransformMatrix_def (Ac : Matrix n n ℂ) :
    cayleyTransformMatrix Ac = (1 + Ac) * (1 - Ac)⁻¹ := rfl

/-- The factors `1 + Ac` and `(1 - Ac)⁻¹` commute whenever `1 - Ac` is invertible. -/
theorem cayleyTransformMatrix_eq_inv_mul {Ac : Matrix n n ℂ} (h : IsUnit (1 - Ac)) :
    (1 + Ac) * (1 - Ac)⁻¹ = (1 - Ac)⁻¹ * (1 + Ac) := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp h
  have hcomm : (1 - Ac) * (1 + Ac) = (1 + Ac) * (1 - Ac) :=
    ((Commute.one_left (1 + Ac)).sub_left ((Commute.one_right Ac).add_right (.refl Ac))).eq
  calc (1 + Ac) * (1 - Ac)⁻¹
      = ((1 - Ac)⁻¹ * (1 - Ac)) * (1 + Ac) * (1 - Ac)⁻¹ := by
          rw [nonsing_inv_mul _ hd, Matrix.one_mul]
    _ = (1 - Ac)⁻¹ * ((1 - Ac) * (1 + Ac)) * (1 - Ac)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 - Ac)⁻¹ * (1 + Ac) * ((1 - Ac) * (1 - Ac)⁻¹) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (1 - Ac)⁻¹ * (1 + Ac) := by rw [mul_nonsing_inv _ hd, Matrix.mul_one]

/-- Resolvent form `cayleyTransformMatrix Ac = (2 : ℂ) • (1 - Ac)⁻¹ - 1` when `IsUnit (1 - Ac)`. -/
theorem cayleyTransformMatrix_eq_two_smul_inv_sub_one {Ac : Matrix n n ℂ} (h : IsUnit (1 - Ac)) :
    cayleyTransformMatrix Ac = (2 : ℂ) • (1 - Ac)⁻¹ - 1 := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp h
  have hsplit : 1 + Ac = (2 : ℂ) • (1 : Matrix n n ℂ) - (1 - Ac) := by ext i j; simp; ring
  rw [cayleyTransformMatrix_def, hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    mul_nonsing_inv _ hd]

/-- When `1 - Ac` is invertible, `cayleyTransformMatrix Ac + 1` is invertible with inverse
`(2⁻¹ : ℂ) • (1 - Ac)`. -/
theorem isUnit_cayleyTransformMatrix_add_one {Ac : Matrix n n ℂ} (h : IsUnit (1 - Ac)) :
    IsUnit (cayleyTransformMatrix Ac + 1) ∧
      (cayleyTransformMatrix Ac + 1)⁻¹ = (2⁻¹ : ℂ) • (1 - Ac) := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp h
  apply nonsing_inv_eq_of_mul_eq_one
  rw [cayleyTransformMatrix_eq_two_smul_inv_sub_one h, sub_add_cancel, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hd]; norm_num

/-- The inverse Cayley transformation `(Ad - 1) * (Ad + 1)⁻¹` mapping a discrete-time system matrix
`Ad` to a continuous-time generator. -/
def invCayleyTransformMatrix (Ad : Matrix n n ℂ) : Matrix n n ℂ := (Ad - 1) * (Ad + 1)⁻¹

/-- Definitional unfolding of `invCayleyTransformMatrix`. -/
theorem invCayleyTransformMatrix_def (Ad : Matrix n n ℂ) :
    invCayleyTransformMatrix Ad = (Ad - 1) * (Ad + 1)⁻¹ := rfl

/-- The factors `Ad - 1` and `(Ad + 1)⁻¹` commute whenever `Ad + 1` is invertible. -/
theorem invCayleyTransformMatrix_eq_inv_mul {Ad : Matrix n n ℂ} (h : IsUnit (Ad + 1)) :
    (Ad - 1) * (Ad + 1)⁻¹ = (Ad + 1)⁻¹ * (Ad - 1) := by
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp h
  have hcomm : (Ad + 1) * (Ad - 1) = (Ad - 1) * (Ad + 1) :=
    (((Commute.refl Ad).sub_right (Commute.one_right Ad)).add_left (Commute.one_left (Ad - 1))).eq
  calc (Ad - 1) * (Ad + 1)⁻¹
      = ((Ad + 1)⁻¹ * (Ad + 1)) * (Ad - 1) * (Ad + 1)⁻¹ := by
          rw [nonsing_inv_mul _ hd, Matrix.one_mul]
    _ = (Ad + 1)⁻¹ * ((Ad + 1) * (Ad - 1)) * (Ad + 1)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Ad + 1)⁻¹ * (Ad - 1) * ((Ad + 1) * (Ad + 1)⁻¹) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (Ad + 1)⁻¹ * (Ad - 1) := by rw [mul_nonsing_inv _ hd, Matrix.mul_one]

/-- Resolvent form `invCayleyTransformMatrix Ad = 1 - (2 : ℂ) • (Ad + 1)⁻¹` when
`IsUnit (Ad + 1)`. -/
theorem invCayleyTransformMatrix_eq_one_sub_two_smul_inv {Ad : Matrix n n ℂ}
    (h : IsUnit (Ad + 1)) :
    invCayleyTransformMatrix Ad = 1 - (2 : ℂ) • (Ad + 1)⁻¹ := by
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp h
  have hsplit : Ad - 1 = (Ad + 1) - (2 : ℂ) • (1 : Matrix n n ℂ) := by ext i j; simp; ring
  rw [invCayleyTransformMatrix_def, hsplit, Matrix.sub_mul, mul_nonsing_inv _ hd,
    Matrix.smul_mul, Matrix.one_mul]

/-- When `Ad + 1` is invertible, `1 - invCayleyTransformMatrix Ad` is invertible with inverse
`(2⁻¹ : ℂ) • (Ad + 1)`. -/
theorem isUnit_one_sub_invCayleyTransformMatrix {Ad : Matrix n n ℂ} (h : IsUnit (Ad + 1)) :
    IsUnit (1 - invCayleyTransformMatrix Ad) ∧
      (1 - invCayleyTransformMatrix Ad)⁻¹ = (2⁻¹ : ℂ) • (Ad + 1) := by
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp h
  apply nonsing_inv_eq_of_mul_eq_one
  rw [invCayleyTransformMatrix_eq_one_sub_two_smul_inv h, sub_sub_cancel, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hd]; norm_num

/-- Left-inverse identity: `invCayleyTransformMatrix (cayleyTransformMatrix Ac) = Ac` whenever
`1 - Ac` is invertible. -/
theorem invCayleyTransformMatrix_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (h : IsUnit (1 - Ac)) :
    invCayleyTransformMatrix (cayleyTransformMatrix Ac) = Ac := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp h
  have hsub : cayleyTransformMatrix Ac - 1 = (2 : ℂ) • (Ac * (1 - Ac)⁻¹) := by
    have hnum : (1 + Ac) - (1 - Ac) = (2 : ℂ) • Ac := by ext i j; simp; ring
    rw [cayleyTransformMatrix_def]
    calc (1 + Ac) * (1 - Ac)⁻¹ - 1
        = ((1 + Ac) - (1 - Ac)) * (1 - Ac)⁻¹ := by rw [Matrix.sub_mul, mul_nonsing_inv _ hd]
      _ = (2 : ℂ) • (Ac * (1 - Ac)⁻¹) := by rw [hnum, Matrix.smul_mul]
  rw [invCayleyTransformMatrix_def, hsub, (isUnit_cayleyTransformMatrix_add_one h).2,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, nonsing_inv_mul _ hd,
    Matrix.mul_one]; norm_num

/-- Right-inverse identity: `cayleyTransformMatrix (invCayleyTransformMatrix Ad) = Ad` whenever
`Ad + 1` is invertible. -/
theorem cayleyTransformMatrix_invCayleyTransformMatrix {Ad : Matrix n n ℂ}
    (h : IsUnit (Ad + 1)) :
    cayleyTransformMatrix (invCayleyTransformMatrix Ad) = Ad := by
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp h
  have hadd : 1 + invCayleyTransformMatrix Ad = (2 : ℂ) • (Ad * (Ad + 1)⁻¹) := by
    have hnum : (Ad + 1) + (Ad - 1) = (2 : ℂ) • Ad := by ext i j; simp; ring
    rw [invCayleyTransformMatrix_def]
    calc 1 + (Ad - 1) * (Ad + 1)⁻¹
        = ((Ad + 1) + (Ad - 1)) * (Ad + 1)⁻¹ := by rw [Matrix.add_mul, mul_nonsing_inv _ hd]
      _ = (2 : ℂ) • (Ad * (Ad + 1)⁻¹) := by rw [hnum, Matrix.smul_mul]
  rw [cayleyTransformMatrix_def, hadd, (isUnit_one_sub_invCayleyTransformMatrix h).2,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, nonsing_inv_mul _ hd,
    Matrix.mul_one]; norm_num

/-- The scaled Cayley transformation `(1 + (t / 2) • Ac) * (1 - (t / 2) • Ac)⁻¹`. -/
def scaledCayleyTransformMatrix (Ac : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (1 + ((t / 2 : ℝ) : ℂ) • Ac) * (1 - ((t / 2 : ℝ) : ℂ) • Ac)⁻¹

/-- Definitional unfolding of `scaledCayleyTransformMatrix`. -/
theorem scaledCayleyTransformMatrix_def (Ac : Matrix n n ℂ) (t : ℝ) :
    scaledCayleyTransformMatrix Ac t =
      (1 + ((t / 2 : ℝ) : ℂ) • Ac) * (1 - ((t / 2 : ℝ) : ℂ) • Ac)⁻¹ := rfl

/-- `scaledCayleyTransformMatrix Ac t` is `cayleyTransformMatrix` evaluated at `(t / 2) • Ac`. -/
theorem scaledCayleyTransformMatrix_eq_cayleyTransformMatrix (Ac : Matrix n n ℂ) (t : ℝ) :
    scaledCayleyTransformMatrix Ac t = cayleyTransformMatrix (((t / 2 : ℝ) : ℂ) • Ac) := rfl

end CayleyDefs

/-! ### 2. Forward and Inverse Cayley Preservation Properties -/

section CayleyProperties
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma not_one_mem_spectrum_of_isLyapunovStableODE {Ac : Matrix n n ℂ}
    (hStab : IsLyapunovStableODE Ac) : (1 : ℂ) ∉ spectrum ℂ Ac := fun h1 ↦ by
  have hle := re_nonpos_of_isLyapunovStableODE hStab h1
  norm_num at hle

/-- If the continuous-time system `Ac` is Lyapunov stable, then `1 - Ac` is invertible. -/
theorem isUnit_one_sub_of_isLyapunovStableODE {Ac : Matrix n n ℂ}
    (hStab : IsLyapunovStableODE Ac) : IsUnit (1 - Ac) := by
  have h1 := not_one_mem_spectrum_of_isLyapunovStableODE hStab
  rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, one_smul] at h1

/-- If the continuous-time system `Ac` is Lyapunov stable, then `1 - Acᴴ` is invertible. -/
theorem isUnit_one_sub_conjTranspose_of_isLyapunovStableODE {Ac : Matrix n n ℂ}
    (hStab : IsLyapunovStableODE Ac) : IsUnit (1 - Acᴴ) := by
  have h : 1 - Acᴴ = star (1 - Ac) := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one]
  rw [h]; exact (isUnit_one_sub_of_isLyapunovStableODE hStab).star

private lemma exists_ker_and_ker_sq_of_commute_isUnit {Y V X : Matrix n n ℂ} {c : ℂ}
    (hV : IsUnit V) (hcomm : Y * V = V * Y) (hc : c ≠ 0) (hYV : Y * V = c • X) :
    ((∃ u : n → ℂ, u ≠ 0 ∧ Y *ᵥ u = 0) → ∃ w : n → ℂ, w ≠ 0 ∧ X *ᵥ w = 0) ∧
      (LinearMap.ker ((X ^ 2).mulVecLin) = LinearMap.ker X.mulVecLin →
        LinearMap.ker ((Y ^ 2).mulVecLin) = LinearMap.ker Y.mulVecLin) := by
  have hd : IsUnit V.det := (isUnit_iff_isUnit_det _).mp hV
  have hd2 : IsUnit (V ^ 2).det := (isUnit_iff_isUnit_det _).mp (hV.pow 2)
  refine ⟨fun ⟨u, hu, hYu⟩ ↦ ⟨V⁻¹ *ᵥ u, fun h0 ↦ hu ?_, ?_⟩,
    fun hker ↦ le_antisymm (fun u hu ↦ ?_) fun u hu ↦ ?_⟩
  · rw [← one_mulVec u, ← mul_nonsing_inv V hd, ← mulVec_mulVec, h0, mulVec_zero]
  · have hVu : V *ᵥ (V⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
    have h1 : (c • X) *ᵥ (V⁻¹ *ᵥ u) = 0 := by rw [← hYV, ← mulVec_mulVec, hVu, hYu]
    exact (smul_eq_zero.mp (by rwa [smul_mulVec] at h1)).resolve_left hc
  · let z : n → ℂ := (V ^ 2)⁻¹ *ᵥ u
    have hVz : (V ^ 2) *ᵥ z = u := by
      dsimp only [z]; rw [mulVec_mulVec, mul_nonsing_inv _ hd2, one_mulVec]
    have hY2V2 : (Y ^ 2) * (V ^ 2) = (c ^ 2) • (X ^ 2) := by
      calc (Y ^ 2) * (V ^ 2) = Y * ((Y * V) * V) := by simp only [sq, Matrix.mul_assoc]
        _ = Y * ((V * Y) * V) := by rw [hcomm]
        _ = (Y * V) * (Y * V) := by simp only [Matrix.mul_assoc]
        _ = (c ^ 2) • (X ^ 2) := by
            rw [hYV, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
    have hXz2 : (X ^ 2) *ᵥ z = 0 := by
      have h2 : ((c ^ 2) • (X ^ 2)) *ᵥ z = 0 := by rw [← hY2V2, ← mulVec_mulVec, hVz]; exact hu
      exact (smul_eq_zero.mp (by rwa [smul_mulVec] at h2)).resolve_left (pow_ne_zero 2 hc)
    have hXz : X *ᵥ z = 0 := by
      have hz : z ∈ LinearMap.ker ((X ^ 2).mulVecLin) := hXz2
      rwa [hker] at hz
    have hYV2 : Y * (V ^ 2) = c • (V * X) := by
      calc Y * (V ^ 2) = (Y * V) * V := by simp only [sq, Matrix.mul_assoc]
        _ = (V * Y) * V := by rw [hcomm]
        _ = V * (Y * V) := by rw [Matrix.mul_assoc]
        _ = c • (V * X) := by rw [hYV, Matrix.mul_smul]
    change Y *ᵥ u = 0
    rw [← hVz, mulVec_mulVec, hYV2, smul_mulVec, ← mulVec_mulVec, hXz, mulVec_zero, smul_zero]
  · change (Y ^ 2) *ᵥ u = 0
    have hu0 : Y *ᵥ u = 0 := hu
    rw [sq, ← mulVec_mulVec, hu0, mulVec_zero]

/-- If the continuous-time system `Ac` is Lyapunov stable, then its Cayley transform is
discrete-time Lyapunov stable. -/
theorem IsLyapunovStableODE.isLyapunovStableDDE_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (hStab : IsLyapunovStableODE Ac) : IsLyapunovStableDDE (cayleyTransformMatrix Ac) := by
  obtain ⟨hre, hsemi⟩ := isLyapunovStableODE_iff_re_nonpos_and_semisimple.mp hStab
  have hU : IsUnit (1 - Ac) := isUnit_one_sub_of_isLyapunovStableODE hStab
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp hU
  let Ad := cayleyTransformMatrix Ac
  have hAd_mul : Ad * (1 - Ac) = 1 + Ac := by
    dsimp only [Ad]; rw [cayleyTransformMatrix_def, Matrix.mul_assoc, nonsing_inv_mul _ hd,
      Matrix.mul_one]
  have hmul_Ad : (1 - Ac) * Ad = 1 + Ac := by
    dsimp only [Ad]; rw [cayleyTransformMatrix_def, cayleyTransformMatrix_eq_inv_mul hU,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
  have hAd_comm : Commute Ad (1 - Ac) := hAd_mul.trans hmul_Ad.symm
  have hstep {μ : ℂ} (hμ : μ ∈ spectrum ℂ Ad) :
      ‖μ‖ ≤ 1 ∧ (‖μ‖ = 1 →
        LinearMap.ker (((Ad - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
          LinearMap.ker ((Ad - μ • (1 : Matrix n n ℂ)).mulVecLin)) := by
    obtain ⟨u, hu, hAdu⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hμ1 : μ + 1 ≠ 0 := fun h0 ↦ hu <| mulVec_injective_of_isUnit
      (isUnit_cayleyTransformMatrix_add_one hU).1 <| by
        rw [add_mulVec, one_mulVec, hAdu, mulVec_zero]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        linear_combination u i * h0
    let lam : ℂ := (μ - 1) / (μ + 1)
    have hYV : (Ad - μ • (1 : Matrix n n ℂ)) * (1 - Ac) =
        (μ + 1) • (Ac - lam • (1 : Matrix n n ℂ)) := by
      have hml : (μ + 1) * lam = μ - 1 := mul_div_cancel₀ (μ - 1) hμ1
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hAd_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((1 : Matrix n n ℂ) i j) * hml
    have hcomm : (Ad - μ • (1 : Matrix n n ℂ)) * (1 - Ac) =
        (1 - Ac) * (Ad - μ • (1 : Matrix n n ℂ)) :=
      (hAd_comm.sub_left ((Commute.one_left (1 - Ac)).smul_left μ)).eq
    have htr := exists_ker_and_ker_sq_of_commute_isUnit hU hcomm hμ1 hYV
    obtain ⟨w, hw, hAcw⟩ := htr.1
      ⟨u, hu, by rw [sub_mulVec, smul_mulVec, one_mulVec, hAdu, sub_self]⟩
    have hlam_spec : lam ∈ spectrum ℂ Ac := mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨w, hw, sub_eq_zero.mp (by rwa [sub_mulVec, smul_mulVec, one_mulVec] at hAcw)⟩
    have hlam_eq : lam.re = (‖μ‖ ^ 2 - 1) / Complex.normSq (μ + 1) := by
      dsimp only [lam]; rw [Complex.div_re, ← add_div]
      congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hden_pos : 0 < Complex.normSq (μ + 1) := Complex.normSq_pos.mpr hμ1
    have hre_le : (‖μ‖ ^ 2 - 1) / Complex.normSq (μ + 1) ≤ 0 := hlam_eq ▸ hre lam hlam_spec
    have hsq_le : ‖μ‖ ^ 2 - 1 ≤ 0 := ((div_nonpos_iff.mp hre_le).resolve_left
      fun ⟨_, hle⟩ ↦ absurd hle hden_pos.not_ge).1
    exact ⟨by nlinarith [norm_nonneg μ], fun h1 ↦ htr.2 (hsemi lam hlam_spec
      (by rw [hlam_eq, h1, one_pow, sub_self, zero_div]))⟩
  exact isLyapunovStableDDE_iff_norm_le_one_and_semisimple.mpr
    ⟨fun _ hμ ↦ (hstep hμ).1, fun _ hμ h1 ↦ (hstep hμ).2 h1⟩

/-- If `Ac` is negative hypocoercive, then `1 - Ac` is invertible. -/
theorem IsNegHypocoercive.isUnit_one_sub {Ac : Matrix n n ℂ} (hAc : IsNegHypocoercive Ac) :
    IsUnit (1 - Ac) := by
  have h1 : (1 : ℂ) ∉ spectrum ℂ Ac := fun hmem ↦ by have hlt := hAc 1 hmem; norm_num at hlt
  rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, one_smul] at h1

/-- If `Ac` is negative hypocoercive, then its Cayley transform is hypocontractive. -/
theorem IsNegHypocoercive.isHypocontractive_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (hAc : IsNegHypocoercive Ac) : IsHypocontractive (cayleyTransformMatrix Ac) := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp hAc.isUnit_one_sub
  intro μ hμ
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let w : n → ℂ := (1 - Ac)⁻¹ *ᵥ v
  have hw_eq : (1 - Ac) *ᵥ w = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by rw [← hw_eq, h0, mulVec_zero])
  have hrel : (μ + 1) • (Ac *ᵥ w) = (μ - 1) • w := by
    have h1 : (1 + Ac) *ᵥ w = μ • ((1 - Ac) *ᵥ w) := by
      rw [hw_eq, ← hAv, cayleyTransformMatrix_def, ← mulVec_mulVec]
    rw [add_mulVec, one_mulVec, sub_mulVec, one_mulVec, smul_sub] at h1
    ext i; have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hμ1 : μ + 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, show μ - 1 = -2 by linear_combination h0] at hrel
    exact hw_ne ((smul_eq_zero.mp hrel.symm).resolve_left (by norm_num))
  have hAcw : Ac *ᵥ w = ((μ - 1) / (μ + 1)) • w := by
    rw [div_eq_inv_mul, mul_smul, ← hrel, inv_smul_smul₀ hμ1]
  have hlt := hAc _ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hAcw⟩)
  rw [Complex.div_re, ← add_div, div_lt_iff₀ (Complex.normSq_pos.mpr hμ1), zero_mul] at hlt
  have hsq : (μ - 1).re * (μ + 1).re + (μ - 1).im * (μ + 1).im = ‖μ‖ ^ 2 - 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hsq] at hlt; nlinarith [norm_nonneg μ]

/-- Congruence identity `1 - Adᴴ * Ad = (-4 : ℂ) • (((1 - Ac)ᴴ)⁻¹ * Ac_H * (1 - Ac)⁻¹)` for
`Ad = cayleyTransformMatrix Ac` whenever `1 - Ac` is invertible. -/
theorem one_sub_conjTranspose_mul_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (hU : IsUnit (1 - Ac)) :
    1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac =
      (-4 : ℂ) • (((1 - Ac)ᴴ)⁻¹ * (selfAdjointPart ℝ Ac : Matrix n n ℂ) * (1 - Ac)⁻¹) := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp hU
  have hdH : IsUnit (1 - Ac)ᴴ.det := (isUnit_iff_isUnit_det _).mp hU.star
  have hone : (1 : Matrix n n ℂ) = ((1 - Ac)ᴴ)⁻¹ * ((1 - Ac)ᴴ * (1 - Ac)) * (1 - Ac)⁻¹ := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdH, Matrix.one_mul, mul_nonsing_inv _ hd]
  have hprod : (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac =
      ((1 - Ac)ᴴ)⁻¹ * ((1 + Ac)ᴴ * (1 + Ac)) * (1 - Ac)⁻¹ := by
    rw [cayleyTransformMatrix_def, conjTranspose_mul, conjTranspose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hdiff : (1 - Ac)ᴴ * (1 - Ac) - (1 + Ac)ᴴ * (1 + Ac) =
      (-4 : ℂ) • (selfAdjointPart ℝ Ac : Matrix n n ℂ) := by
    rw [selfAdjointPart_eq_half_smul_add_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ),
      conjTranspose_sub, conjTranspose_add, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    ext i j; simp; ring
  conv_lhs => rw [hone, hprod]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff, Matrix.mul_smul, Matrix.smul_mul]

/-- If `Ac` is semi-dissipative, then its Cayley transform is semi-contractive. -/
theorem IsSemiDissipative.isSemiContractive_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (hAc : IsSemiDissipative Ac) : IsSemiContractive (cayleyTransformMatrix Ac) := by
  have hU : IsUnit (1 - Ac) := isUnit_one_sub_of_isLyapunovStableODE hAc.isLyapunovStableODE
  rw [isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self,
    one_sub_conjTranspose_mul_cayleyTransformMatrix hU]
  have hrw : (-4 : ℂ) • (((1 - Ac)ᴴ)⁻¹ * (selfAdjointPart ℝ Ac : Matrix n n ℂ) * (1 - Ac)⁻¹) =
      (4 : ℝ) • (((1 - Ac)⁻¹)ᴴ * (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)) * (1 - Ac)⁻¹) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), conjTranspose_nonsing_inv, Matrix.mul_neg,
      Matrix.neg_mul, smul_neg]; ext i j; simp
  rw [hrw]; exact (hAc.conjTranspose_mul_mul_same (1 - Ac)⁻¹).smul (by positivity : (0 : ℝ) ≤ 4)

/-- Kernel relation `(1 - Adᴴ * Ad) *ᵥ w = 0 ↔ Ac_H *ᵥ ((1 - Ac)⁻¹ *ᵥ w) = 0` for
`Ad = cayleyTransformMatrix Ac` when `IsUnit (1 - Ac)`. -/
theorem mulVec_one_sub_cayleyTransformMatrix_eq_zero_iff {Ac : Matrix n n ℂ}
    (hU : IsUnit (1 - Ac)) (w : n → ℂ) :
    (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac) *ᵥ w = 0 ↔
      (selfAdjointPart ℝ Ac : Matrix n n ℂ) *ᵥ ((1 - Ac)⁻¹ *ᵥ w) = 0 := by
  rw [one_sub_conjTranspose_mul_cayleyTransformMatrix hU, smul_mulVec,
    smul_eq_zero_iff_right (by norm_num : (-4 : ℂ) ≠ 0), Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec]
  have hUH_inv : IsUnit ((1 - Ac)ᴴ)⁻¹ := isUnit_nonsing_inv_iff.mpr hU.star
  exact ⟨fun h ↦ mulVec_injective_of_isUnit hUH_inv (by simpa using h),
    fun h ↦ by rw [h, mulVec_zero]⟩

/-- Linear equivalence `(1 - Ac)` from `ker Ac_H` onto `ker (1 - Adᴴ * Ad)` for
`Ad = cayleyTransformMatrix Ac` when `IsUnit (1 - Ac)`. -/
def kerSelfAdjointPartEquivCayley {Ac : Matrix n n ℂ} (hU : IsUnit (1 - Ac)) :
    LinearMap.ker (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin := by
  have hd : IsUnit (1 - Ac).det := (isUnit_iff_isUnit_det _).mp hU
  refine LinearEquiv.ofLinearMap
    (((1 - Ac).mulVecLin.comp (Submodule.subtype _)).codRestrict _ fun x ↦ ?_)
    (((1 - Ac)⁻¹.mulVecLin.comp (Submodule.subtype _)).codRestrict _ fun y ↦ ?_)
    (LinearMap.ext fun y ↦ Subtype.ext ?_) (LinearMap.ext fun x ↦ Subtype.ext ?_)
  · rw [LinearMap.mem_ker, coe_mulVecLin, LinearMap.comp_apply, Submodule.coe_subtype,
      coe_mulVecLin, mulVec_one_sub_cayleyTransformMatrix_eq_zero_iff hU,
      mulVec_mulVec _ (1 - Ac)⁻¹ (1 - Ac), nonsing_inv_mul _ hd, one_mulVec]
    exact LinearMap.mem_ker.mp x.2
  · rw [LinearMap.mem_ker, coe_mulVecLin, LinearMap.comp_apply, Submodule.coe_subtype,
      coe_mulVecLin, ← mulVec_one_sub_cayleyTransformMatrix_eq_zero_iff hU]
    exact LinearMap.mem_ker.mp y.2
  · simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
      coe_mulVecLin, LinearMap.id_apply, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  · simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
      coe_mulVecLin, LinearMap.id_apply, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]

/-- Forward action of `kerSelfAdjointPartEquivCayley` is multiplication by `1 - Ac`. -/
@[simp, grind =] theorem coe_kerSelfAdjointPartEquivCayley_apply {Ac : Matrix n n ℂ}
    (hU : IsUnit (1 - Ac))
    (x : LinearMap.ker (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin) :
    (kerSelfAdjointPartEquivCayley hU x : n → ℂ) = (1 - Ac) *ᵥ (x : n → ℂ) := rfl

/-- Inverse action of `kerSelfAdjointPartEquivCayley` is multiplication by `(1 - Ac)⁻¹`. -/
@[simp, grind =] theorem coe_kerSelfAdjointPartEquivCayley_symm_apply {Ac : Matrix n n ℂ}
    (hU : IsUnit (1 - Ac))
    (y : LinearMap.ker (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin) :
    ((kerSelfAdjointPartEquivCayley hU).symm y : n → ℂ) = (1 - Ac)⁻¹ *ᵥ (y : n → ℂ) := rfl

/-- Equality of kernel dimensions `finrank ℂ (ker Ac_H) = finrank ℂ (ker (1 - Adᴴ * Ad))` for
`Ad = cayleyTransformMatrix Ac` when `IsUnit (1 - Ac)`. -/
theorem finrank_ker_selfAdjointPart_eq_ker_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (hU : IsUnit (1 - Ac)) :
    Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin) =
      Module.finrank ℂ
        (LinearMap.ker (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin) :=
  (kerSelfAdjointPartEquivCayley hU).finrank_eq

/-- Equality of matrix ranks `Ac_H.rank = (1 - Adᴴ * Ad).rank` (the defect index of
`Ad = cayleyTransformMatrix Ac`) when `IsUnit (1 - Ac)`. -/
theorem rank_selfAdjointPart_eq_rank_one_sub_cayleyTransformMatrix {Ac : Matrix n n ℂ}
    (hU : IsUnit (1 - Ac)) :
    (selfAdjointPart ℝ Ac : Matrix n n ℂ).rank =
      (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin
  have hker := finrank_ker_selfAdjointPart_eq_ker_cayleyTransformMatrix hU
  change Module.finrank ℂ (LinearMap.range (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin) =
    Module.finrank ℂ
      (LinearMap.range (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin)
  omega

/-- Forward Cayley transformation properties under continuous-time Lyapunov stability: `1 - Ac` and
`1 - Acᴴ` are invertible, discrete-time Lyapunov stability is preserved, negative hypocoercivity
maps to hypocontractivity, and semi-dissipativity maps to semi-contractivity with `1 - Ac` inducing
a linear equivalence between `ker Ac_H` and `ker (1 - Adᴴ * Ad)` of equal dimension and defect
rank. -/
theorem lem_cayley {Ac : Matrix n n ℂ} (hStab : IsLyapunovStableODE Ac) :
    IsUnit (1 - Ac) ∧ IsUnit (1 - Acᴴ) ∧
      IsLyapunovStableDDE (cayleyTransformMatrix Ac) ∧
      (IsNegHypocoercive Ac → IsHypocontractive (cayleyTransformMatrix Ac)) ∧
      (IsSemiDissipative Ac →
        IsSemiContractive (cayleyTransformMatrix Ac) ∧
          Nonempty (LinearMap.ker (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin ≃ₗ[ℂ]
            LinearMap.ker
              (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin) ∧
          Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ Ac : Matrix n n ℂ).mulVecLin) =
            Module.finrank ℂ (LinearMap.ker
              (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).mulVecLin) ∧
          (selfAdjointPart ℝ Ac : Matrix n n ℂ).rank =
            (1 - (cayleyTransformMatrix Ac)ᴴ * cayleyTransformMatrix Ac).rank) := by
  have hU := isUnit_one_sub_of_isLyapunovStableODE hStab
  exact ⟨hU, isUnit_one_sub_conjTranspose_of_isLyapunovStableODE hStab,
    hStab.isLyapunovStableDDE_cayleyTransformMatrix,
    fun hNHC ↦ hNHC.isHypocontractive_cayleyTransformMatrix,
    fun hSD ↦ ⟨hSD.isSemiContractive_cayleyTransformMatrix,
      ⟨kerSelfAdjointPartEquivCayley hU⟩,
      finrank_ker_selfAdjointPart_eq_ker_cayleyTransformMatrix hU,
      rank_selfAdjointPart_eq_rank_one_sub_cayleyTransformMatrix hU⟩⟩

/-- `Ad + 1` is invertible if and only if `-1 ∉ spectrum ℂ Ad`. -/
theorem isUnit_add_one_iff_notMem_spectrum {Ad : Matrix n n ℂ} :
    IsUnit (Ad + 1) ↔ (-1 : ℂ) ∉ spectrum ℂ Ad := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one]
  have hneg : (-1 : ℂ) • (1 : Matrix n n ℂ) - Ad = -(Ad + 1) := by ext i j; simp; ring
  rw [hneg]; exact ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩

/-- If `-1 ∉ spectrum ℂ Ad`, then `Ad + 1` is invertible. -/
theorem isUnit_add_one_of_notMem_spectrum {Ad : Matrix n n ℂ}
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) : IsUnit (Ad + 1) :=
  isUnit_add_one_iff_notMem_spectrum.mpr hSpec

/-- If `-1 ∉ spectrum ℂ Ad`, then `(Ad + 1)ᴴ` is invertible. -/
theorem isUnit_add_one_conjTranspose_of_notMem_spectrum {Ad : Matrix n n ℂ}
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) : IsUnit (Ad + 1)ᴴ :=
  (isUnit_add_one_of_notMem_spectrum hSpec).star

/-- If `Ad` is hypocontractive, then `-1 ∉ spectrum ℂ Ad`. -/
theorem IsHypocontractive.neg_one_notMem_spectrum {Ad : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) : (-1 : ℂ) ∉ spectrum ℂ Ad := fun hmem ↦ by
  have hlt := hAd (-1) hmem; norm_num at hlt

/-- If `Ad` is hypocontractive, then its inverse Cayley transform is negative hypocoercive. -/
theorem IsHypocontractive.isNegHypocoercive_invCayleyTransformMatrix {Ad : Matrix n n ℂ}
    (hAd : IsHypocontractive Ad) : IsNegHypocoercive (invCayleyTransformMatrix Ad) := by
  have hd : IsUnit (Ad + 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_add_one_of_notMem_spectrum hAd.neg_one_notMem_spectrum)
  intro lam hlam
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  let w : n → ℂ := (Ad + 1)⁻¹ *ᵥ v
  have hw_eq : (Ad + 1) *ᵥ w = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by rw [← hw_eq, h0, mulVec_zero])
  have hrel : (1 - lam) • (Ad *ᵥ w) = (1 + lam) • w := by
    have h1 : (Ad - 1) *ᵥ w = lam • ((Ad + 1) *ᵥ w) := by
      rw [hw_eq, ← hAv, invCayleyTransformMatrix_def, ← mulVec_mulVec]
    rw [sub_mulVec, one_mulVec, add_mulVec, one_mulVec, smul_add] at h1
    ext i; have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have h1lam : 1 - lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, show 1 + lam = 2 by linear_combination -h0] at hrel
    exact hw_ne ((smul_eq_zero.mp hrel.symm).resolve_left (by norm_num))
  have hAdw : Ad *ᵥ w = ((1 + lam) / (1 - lam)) • w := by
    rw [div_eq_inv_mul, mul_smul, ← hrel, inv_smul_smul₀ h1lam]
  have hlt := hAd _ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hAdw⟩)
  rw [norm_div, div_lt_one (norm_pos_iff.mpr h1lam)] at hlt
  have hsq : Complex.normSq (1 + lam) < Complex.normSq (1 - lam) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (1 + lam), norm_nonneg (1 - lam)]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.sub_re,
    Complex.add_im, Complex.one_im, Complex.sub_im] at hsq
  linarith

/-- Congruence identity `Ac_H = -(((Ad + 1)ᴴ)⁻¹ * (1 - Adᴴ * Ad) * (Ad + 1)⁻¹)` for
`Ac = invCayleyTransformMatrix Ad` whenever `-1 ∉ spectrum ℂ Ad`. -/
theorem selfAdjointPart_invCayleyTransformMatrix {Ad : Matrix n n ℂ}
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) :
    (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ) =
      -(((Ad + 1)ᴴ)⁻¹ * (1 - Adᴴ * Ad) * (Ad + 1)⁻¹) := by
  have hU : IsUnit (Ad + 1) := isUnit_add_one_of_notMem_spectrum hSpec
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp hU
  have hdH : IsUnit (Ad + 1)ᴴ.det := (isUnit_iff_isUnit_det _).mp hU.star
  have hAc : invCayleyTransformMatrix Ad =
      ((Ad + 1)ᴴ)⁻¹ * ((Ad + 1)ᴴ * (Ad - 1)) * (Ad + 1)⁻¹ := by
    rw [invCayleyTransformMatrix_def, ← Matrix.mul_assoc ((Ad + 1)ᴴ)⁻¹, nonsing_inv_mul _ hdH,
      Matrix.one_mul]
  have hAcH : (invCayleyTransformMatrix Ad)ᴴ =
      ((Ad + 1)ᴴ)⁻¹ * ((Ad - 1)ᴴ * (Ad + 1)) * (Ad + 1)⁻¹ := by
    calc (invCayleyTransformMatrix Ad)ᴴ
        = ((Ad + 1)ᴴ)⁻¹ * ((Ad - 1)ᴴ * ((Ad + 1) * (Ad + 1)⁻¹)) := by
            rw [invCayleyTransformMatrix_def, conjTranspose_mul, conjTranspose_nonsing_inv,
              mul_nonsing_inv _ hd, Matrix.mul_one]
      _ = ((Ad + 1)ᴴ)⁻¹ * ((Ad - 1)ᴴ * (Ad + 1)) * (Ad + 1)⁻¹ := by simp only [Matrix.mul_assoc]
  have hmid : (Ad + 1)ᴴ * (Ad - 1) + (Ad - 1)ᴴ * (Ad + 1) = (-2 : ℂ) • (1 - Adᴴ * Ad) := by
    rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]; ext i j; simp; ring
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ),
    hAcH, hAc, ← Matrix.add_mul, ← Matrix.mul_add, hmid, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]; ext i j; simp

/-- If `Ad` is semi-contractive and `-1 ∉ spectrum ℂ Ad`, then `invCayleyTransformMatrix Ad` is
semi-dissipative. -/
theorem IsSemiContractive.isSemiDissipative_invCayleyTransformMatrix {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) :
    IsSemiDissipative (invCayleyTransformMatrix Ad) := by
  rw [isSemiDissipative_iff, selfAdjointPart_invCayleyTransformMatrix hSpec, neg_neg,
    ← conjTranspose_nonsing_inv]
  exact (isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp
    hAd).conjTranspose_mul_mul_same (Ad + 1)⁻¹

/-- Kernel relation `Ac_H *ᵥ v = 0 ↔ (1 - Adᴴ * Ad) *ᵥ ((Ad + 1)⁻¹ *ᵥ v) = 0` for
`Ac = invCayleyTransformMatrix Ad` when `IsUnit (Ad + 1)`. -/
theorem mulVec_selfAdjointPart_invCayleyTransformMatrix_eq_zero_iff {Ad : Matrix n n ℂ}
    (hU : IsUnit (Ad + 1)) (v : n → ℂ) :
    (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ) *ᵥ v = 0 ↔
      (1 - Adᴴ * Ad) *ᵥ ((Ad + 1)⁻¹ *ᵥ v) = 0 := by
  have hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad := isUnit_add_one_iff_notMem_spectrum.mp hU
  rw [selfAdjointPart_invCayleyTransformMatrix hSpec, neg_mulVec, neg_eq_zero, Matrix.mul_assoc,
    ← mulVec_mulVec, ← mulVec_mulVec]
  have hUH_inv : IsUnit ((Ad + 1)ᴴ)⁻¹ := isUnit_nonsing_inv_iff.mpr hU.star
  exact ⟨fun h ↦ mulVec_injective_of_isUnit hUH_inv (by simpa using h),
    fun h ↦ by rw [h, mulVec_zero]⟩

/-- Linear equivalence `Ad + 1` from `ker (1 - Adᴴ * Ad)` onto `ker Ac_H` for
`Ac = invCayleyTransformMatrix Ad` when `IsUnit (Ad + 1)`. -/
def kerOneSubConjTransposeMulEquivInvCayley {Ad : Matrix n n ℂ} (hU : IsUnit (Ad + 1)) :
    LinearMap.ker (1 - Adᴴ * Ad).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ).mulVecLin := by
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp hU
  refine LinearEquiv.ofLinearMap
    (((Ad + 1).mulVecLin.comp (Submodule.subtype _)).codRestrict _ fun w ↦ ?_)
    (((Ad + 1)⁻¹.mulVecLin.comp (Submodule.subtype _)).codRestrict _ fun v ↦ ?_)
    (LinearMap.ext fun v ↦ Subtype.ext ?_) (LinearMap.ext fun w ↦ Subtype.ext ?_)
  · rw [LinearMap.mem_ker, coe_mulVecLin, LinearMap.comp_apply, Submodule.coe_subtype,
      coe_mulVecLin, mulVec_selfAdjointPart_invCayleyTransformMatrix_eq_zero_iff hU,
      mulVec_mulVec _ (Ad + 1)⁻¹ (Ad + 1), nonsing_inv_mul _ hd, one_mulVec]
    exact LinearMap.mem_ker.mp w.2
  · rw [LinearMap.mem_ker, coe_mulVecLin, LinearMap.comp_apply, Submodule.coe_subtype,
      coe_mulVecLin, ← mulVec_selfAdjointPart_invCayleyTransformMatrix_eq_zero_iff hU]
    exact LinearMap.mem_ker.mp v.2
  · simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
      coe_mulVecLin, LinearMap.id_apply, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  · simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
      coe_mulVecLin, LinearMap.id_apply, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]

/-- Forward action of `kerOneSubConjTransposeMulEquivInvCayley` is multiplication by `Ad + 1`. -/
@[simp, grind =] theorem coe_kerOneSubConjTransposeMulEquivInvCayley_apply {Ad : Matrix n n ℂ}
    (hU : IsUnit (Ad + 1)) (w : LinearMap.ker (1 - Adᴴ * Ad).mulVecLin) :
    (kerOneSubConjTransposeMulEquivInvCayley hU w : n → ℂ) = (Ad + 1) *ᵥ (w : n → ℂ) := rfl

/-- Inverse action of `kerOneSubConjTransposeMulEquivInvCayley` is multiplication by
`(Ad + 1)⁻¹`. -/
@[simp, grind =] theorem coe_kerOneSubConjTransposeMulEquivInvCayley_symm_apply {Ad : Matrix n n ℂ}
    (hU : IsUnit (Ad + 1))
    (v : LinearMap.ker
      (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ).mulVecLin) :
    ((kerOneSubConjTransposeMulEquivInvCayley hU).symm v : n → ℂ) =
      (Ad + 1)⁻¹ *ᵥ (v : n → ℂ) := rfl

/-- Equality of kernel dimensions `finrank ℂ (ker Ac_H) = finrank ℂ (ker (1 - Adᴴ * Ad))` for
`Ac = invCayleyTransformMatrix Ad` when `-1 ∉ spectrum ℂ Ad`. -/
theorem finrank_ker_selfAdjointPart_invCayleyTransformMatrix {Ad : Matrix n n ℂ}
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) :
    Module.finrank ℂ
        (LinearMap.ker
          (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (1 - Adᴴ * Ad).mulVecLin) :=
  (kerOneSubConjTransposeMulEquivInvCayley
    (isUnit_add_one_of_notMem_spectrum hSpec)).finrank_eq.symm

/-- If `Ad` is discrete-time Lyapunov stable and `-1 ∉ spectrum ℂ Ad`, then its inverse Cayley
transform is continuous-time Lyapunov stable. -/
theorem IsLyapunovStableDDE.isLyapunovStableODE_invCayleyTransformMatrix {Ad : Matrix n n ℂ}
    (hStab : IsLyapunovStableDDE Ad) (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) :
    IsLyapunovStableODE (invCayleyTransformMatrix Ad) := by
  obtain ⟨hle, hsemi⟩ := isLyapunovStableDDE_iff_norm_le_one_and_semisimple.mp hStab
  have hU : IsUnit (Ad + 1) := isUnit_add_one_of_notMem_spectrum hSpec
  have hd : IsUnit (Ad + 1).det := (isUnit_iff_isUnit_det _).mp hU
  let Ac := invCayleyTransformMatrix Ad
  have hAc_mul : Ac * (Ad + 1) = Ad - 1 := by
    dsimp only [Ac]; rw [invCayleyTransformMatrix_def, Matrix.mul_assoc, nonsing_inv_mul _ hd,
      Matrix.mul_one]
  have hmul_Ac : (Ad + 1) * Ac = Ad - 1 := by
    dsimp only [Ac]; rw [invCayleyTransformMatrix_def, invCayleyTransformMatrix_eq_inv_mul hU,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
  have hAc_comm : Commute Ac (Ad + 1) := hAc_mul.trans hmul_Ac.symm
  have hstep {lam : ℂ} (hlam : lam ∈ spectrum ℂ Ac) :
      lam.re ≤ 0 ∧ (lam.re = 0 →
        LinearMap.ker (((Ac - lam • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
          LinearMap.ker ((Ac - lam • (1 : Matrix n n ℂ)).mulVecLin)) := by
    obtain ⟨u, hu, hAcu⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    have h1lam : 1 - lam ≠ 0 := fun h0 ↦ hu <| mulVec_injective_of_isUnit
      (isUnit_one_sub_invCayleyTransformMatrix hU).1 <| by
        rw [sub_mulVec, one_mulVec, hAcu, mulVec_zero]
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        linear_combination u i * h0
    let μ : ℂ := (1 + lam) / (1 - lam)
    have hYV : (Ac - lam • (1 : Matrix n n ℂ)) * (Ad + 1) =
        (1 - lam) • (Ad - μ • (1 : Matrix n n ℂ)) := by
      have hml : (1 - lam) * μ = 1 + lam := mul_div_cancel₀ (1 + lam) h1lam
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hAc_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((1 : Matrix n n ℂ) i j) * hml
    have hcomm : (Ac - lam • (1 : Matrix n n ℂ)) * (Ad + 1) =
        (Ad + 1) * (Ac - lam • (1 : Matrix n n ℂ)) :=
      (hAc_comm.sub_left ((Commute.one_left (Ad + 1)).smul_left lam)).eq
    have htr := exists_ker_and_ker_sq_of_commute_isUnit hU hcomm h1lam hYV
    obtain ⟨w, hw, hAdw⟩ := htr.1
      ⟨u, hu, by rw [sub_mulVec, smul_mulVec, one_mulVec, hAcu, sub_self]⟩
    have hμ_spec : μ ∈ spectrum ℂ Ad := mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨w, hw, sub_eq_zero.mp (by rwa [sub_mulVec, smul_mulVec, one_mulVec] at hAdw)⟩
    have hpos : 0 < ‖1 - lam‖ := norm_pos_iff.mpr h1lam
    have hnorm_le : ‖1 + lam‖ ≤ ‖1 - lam‖ :=
      (div_le_one hpos).mp (by simpa only [μ, norm_div] using hle μ hμ_spec)
    have hnsq : ‖1 + lam‖ ^ 2 - ‖1 - lam‖ ^ 2 = 4 * lam.re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]; ring
    have hsq_le : ‖1 + lam‖ ^ 2 ≤ ‖1 - lam‖ ^ 2 :=
      by nlinarith [norm_nonneg (1 + lam), norm_nonneg (1 - lam)]
    refine ⟨by linarith, fun hre0 ↦ htr.2 (hsemi μ hμ_spec ?_)⟩
    have heq_norm : ‖1 + lam‖ = ‖1 - lam‖ :=
      by nlinarith [norm_nonneg (1 + lam), norm_nonneg (1 - lam)]
    dsimp only [μ]; rw [norm_div, heq_norm, div_self hpos.ne']
  exact isLyapunovStableODE_iff_re_nonpos_and_semisimple.mpr
    ⟨fun _ hlam ↦ (hstep hlam).1, fun _ hlam h0 ↦ (hstep hlam).2 h0⟩

/-- Inverse Cayley transformation properties for a Lyapunov-stable discrete-time matrix `Ad` with
`-1 ∉ spectrum ℂ Ad`: `Ad + 1` and `(Ad + 1)ᴴ` are invertible, continuous-time Lyapunov stability
is preserved, hypocontractivity maps to negative hypocoercivity, and semi-contractivity maps to
semi-dissipativity with `Ad + 1` inducing a linear equivalence from `ker (1 - Adᴴ * Ad)` onto
`ker Ac_H` of equal dimension. -/
theorem lem_cayley_inverse {Ad : Matrix n n ℂ} (hStab : IsLyapunovStableDDE Ad)
    (hSpec : (-1 : ℂ) ∉ spectrum ℂ Ad) :
    IsUnit (Ad + 1) ∧ IsUnit (Ad + 1)ᴴ ∧
      IsLyapunovStableODE (invCayleyTransformMatrix Ad) ∧
      (IsHypocontractive Ad → IsNegHypocoercive (invCayleyTransformMatrix Ad)) ∧
      (IsSemiContractive Ad →
        IsSemiDissipative (invCayleyTransformMatrix Ad) ∧
          Nonempty (LinearMap.ker (1 - Adᴴ * Ad).mulVecLin ≃ₗ[ℂ]
            LinearMap.ker
              (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ).mulVecLin) ∧
          Module.finrank ℂ
              (LinearMap.ker
                (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ).mulVecLin) =
            Module.finrank ℂ (LinearMap.ker (1 - Adᴴ * Ad).mulVecLin)) := by
  have hU := isUnit_add_one_of_notMem_spectrum hSpec
  exact ⟨hU, isUnit_add_one_conjTranspose_of_notMem_spectrum hSpec,
    hStab.isLyapunovStableODE_invCayleyTransformMatrix hSpec,
    fun hHC ↦ hHC.isNegHypocoercive_invCayleyTransformMatrix,
    fun hSC ↦ ⟨hSC.isSemiDissipative_invCayleyTransformMatrix hSpec,
      ⟨kerOneSubConjTransposeMulEquivInvCayley hU⟩,
      finrank_ker_selfAdjointPart_invCayleyTransformMatrix hSpec⟩⟩

/-- For every complex square matrix `Ad`, there exists a unimodular shift `α : ℂ` (`‖α‖ = 1`) such
that `-α ∉ spectrum ℂ Ad`. -/
theorem exists_norm_eq_one_neg_notMem_spectrum (Ad : Matrix n n ℂ) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ -α ∉ spectrum ℂ Ad := by
  classical
  have hfin : (spectrum ℂ Ad).Finite := by
    rw [← Matrix.spectrum_toLin']; exact Module.End.finite_spectrum _
  let g : ℕ → ℂ := fun k ↦ (1 + (k : ℂ) * Complex.I) / (1 - (k : ℂ) * Complex.I)
  have hden (k : ℕ) : (1 : ℂ) - (k : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hnorm (k : ℕ) : ‖g k‖ = 1 := by
    have hconj : (1 : ℂ) + (k : ℂ) * Complex.I = star ((1 : ℂ) - (k : ℂ) * Complex.I) := by simp
    dsimp only [g]; rw [hconj, norm_div, norm_star, div_self (norm_pos_iff.mpr (hden k)).ne']
  have hinj : Function.Injective (fun k : ℕ ↦ -g k) := fun k m hkm ↦ by
    have hcross := (div_eq_div_iff (hden k) (hden m)).mp (neg_inj.mp hkm)
    have him := congrArg Complex.im hcross
    simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.natCast_re,
      Complex.I_re, mul_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.natCast_im,
      Complex.I_im, mul_one, zero_sub, mul_neg, Complex.add_im, zero_add, Complex.sub_re] at him
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let S : Finset ℂ := hfin.toFinset
  let T : Finset ℕ := Finset.range (S.card + 1)
  have hcard : S.card < (T.image (fun k : ℕ ↦ -g k)).card := by
    rw [Finset.card_image_of_injective T hinj, Finset.card_range]; exact Nat.lt_succ_self S.card
  obtain ⟨z, hzT, hzS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzT
  exact ⟨g k, hnorm k, fun hmem ↦ hzS (hfin.mem_toFinset.mpr hmem)⟩

end CayleyProperties

/-! ### 3. Equality of Hypocoercivity and Hypocontractivity Indices -/

section CayleyIndexEquality
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma ker_pow_affine_step {M D : Matrix n n ℂ} {a b : ℂ} {d : ℕ} {v : n → ℂ}
    (hv : ∀ k ≤ d + 1, D *ᵥ ((M ^ k) *ᵥ v) = 0) :
    ∀ k ≤ d, D *ᵥ ((M ^ k) *ᵥ (((a • (1 : Matrix n n ℂ) + b • M)) *ᵥ v)) = 0 := fun k hk ↦ by
  have hmul : (M ^ k) *ᵥ (((a • (1 : Matrix n n ℂ) + b • M)) *ᵥ v) =
      a • ((M ^ k) *ᵥ v) + b • ((M ^ (k + 1)) *ᵥ v) := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_smul,
      mulVec_mulVec, ← pow_succ]
  rw [hmul, mulVec_add, mulVec_smul, mulVec_smul, hv k (Nat.le_succ_of_le hk),
    hv (k + 1) (Nat.succ_le_succ hk), smul_zero, smul_zero, add_zero]

private lemma ker_pow_affine_iter {M D : Matrix n n ℂ} (a b : ℂ) :
    ∀ (s d : ℕ) {v : n → ℂ}, (∀ k ≤ d + s, D *ᵥ ((M ^ k) *ᵥ v) = 0) →
      ∀ k ≤ d, D *ᵥ ((M ^ k) *ᵥ ((((a • (1 : Matrix n n ℂ) + b • M)) ^ s) *ᵥ v)) = 0
  | 0, _, _, hv => by simpa using hv
  | s + 1, d, _, hv => fun k hk ↦ by
      rw [pow_succ', ← mulVec_mulVec]
      exact ker_pow_affine_step
        (ker_pow_affine_iter a b s (d + 1) fun j hj ↦ hv j (by omega)) k hk

private lemma ker_mulVec_two_affine_pows {M D : Matrix n n ℂ} (a₁ b₁ a₂ b₂ : ℂ) {m j : ℕ}
    (hj : j ≤ m) {v : n → ℂ} (hv : ∀ k ≤ m, D *ᵥ ((M ^ k) *ᵥ v) = 0) :
    D *ᵥ ((((a₁ • (1 : Matrix n n ℂ) + b₁ • M) ^ j *
      (a₂ • (1 : Matrix n n ℂ) + b₂ • M) ^ (m - j))) *ᵥ v) = 0 := by
  have hstep1 := ker_pow_affine_iter a₂ b₂ (m - j) j fun k hk ↦ hv k (by omega)
  have hstep2 := ker_pow_affine_iter a₁ b₁ j 0 (fun k hk ↦ hstep1 k (by omega)) 0 le_rfl
  rw [← mulVec_mulVec]
  simpa only [pow_zero, one_mulVec] using hstep2

private lemma ratio_pow_mul_den_pow {P Q : Matrix n n ℂ} (hQ : IsUnit Q)
    (hcommPQ : Commute P Q) (hcommPQi : Commute P Q⁻¹) :
    ∀ {j k : ℕ}, j ≤ k → (P * Q⁻¹) ^ j * Q ^ k = P ^ j * Q ^ (k - j)
  | 0, _, _ => by simp
  | j + 1, k, hjk => by
      have hd : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ
      have ih := ratio_pow_mul_den_pow hQ hcommPQ hcommPQi (Nat.le_of_succ_le hjk)
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hQiPj : Q⁻¹ * P ^ j = P ^ j * Q⁻¹ := (hcommPQi.symm.pow_right j).eq
      calc (P * Q⁻¹) ^ (j + 1) * Q ^ k
          = P * (Q⁻¹ * P ^ j) * Q ^ (k - j) := by
              rw [pow_succ', Matrix.mul_assoc, ih]; simp only [Matrix.mul_assoc]
        _ = P * P ^ j * (Q⁻¹ * Q ^ ((k - (j + 1)) + 1)) := by
              rw [hQiPj, hsub]; simp only [Matrix.mul_assoc]
        _ = P ^ (j + 1) * Q ^ (k - (j + 1)) := by
              rw [← pow_succ', pow_succ' Q, ← Matrix.mul_assoc Q⁻¹, nonsing_inv_mul _ hd,
                Matrix.one_mul]

/-- Pointwise Gramian positivity equivalence under the Cayley transformation: for every
semi-dissipative `Ac` and every horizon `m : ℕ`, `(hypocontractivityGram Ad m).PosDef` holds if and
only if `(hypocoercivityGram (-Ac) m).PosDef` holds, where `Ad = cayleyTransformMatrix Ac`. -/
theorem posDef_hypocontractivityGram_cayleyTransformMatrix_iff {Ac : Matrix n n ℂ}
    (hAc : IsSemiDissipative Ac) (m : ℕ) :
    (hypocontractivityGram (cayleyTransformMatrix Ac) m).PosDef ↔
      (hypocoercivityGram (-Ac) m).PosDef := by
  let Ad := cayleyTransformMatrix Ac
  let AH := (selfAdjointPart ℝ Ac : Matrix n n ℂ)
  have hU : IsUnit (1 - Ac) := isUnit_one_sub_of_isLyapunovStableODE hAc.isLyapunovStableODE
  rw [posDef_hypocontractivityGram_iff_forall_pow hAc.isSemiContractive_cayleyTransformMatrix m,
    posDef_hypocoercivityGram_iff_forall_pow (isSemiDissipative_iff_neg_isAccretive.mp hAc) m]
  have hneg_pow (j : ℕ) (v : n → ℂ) :
      (selfAdjointPart ℝ (-Ac) : Matrix n n ℂ) *ᵥ (((-Ac) ^ j) *ᵥ v) = 0 ↔
        AH *ᵥ ((Ac ^ j) *ᵥ v) = 0 := by
    rw [map_neg, AddSubgroup.coe_neg, show -Ac = (-1 : ℂ) • Ac by simp, smul_pow, smul_mulVec,
      mulVec_smul, smul_eq_zero_iff_right (pow_ne_zero j (by norm_num)), neg_mulVec, neg_eq_zero]
  simp_rw [hneg_pow]
  refine ⟨fun hAd_ker v₀ hv₀ ↦ ?_, fun hAc_ker w₀ hw₀ ↦ ?_⟩
  · let w₀ : n → ℂ := ((1 - Ac) ^ (m + 1)) *ᵥ v₀
    have hw₀ : ∀ j ≤ m, (1 - Adᴴ * Ad) *ᵥ ((Ad ^ j) *ᵥ w₀) = 0 := fun j hj ↦ by
      have hcomm1 : Commute (1 + Ac) (1 - Ac) :=
        (Commute.one_left (1 - Ac)).add_left ((Commute.one_right Ac).sub_right (.refl Ac))
      have hpow := ratio_pow_mul_den_pow hU hcomm1 (cayleyTransformMatrix_eq_inv_mul hU)
        (Nat.le_succ_of_le hj)
      have hcomm_j : (1 + Ac) ^ j * (1 - Ac) ^ ((m - j) + 1) =
          (1 - Ac) * ((1 + Ac) ^ j * (1 - Ac) ^ (m - j)) := by
        rw [pow_succ' (1 - Ac) (m - j), ← Matrix.mul_assoc, (hcomm1.pow_left j).eq,
          Matrix.mul_assoc]
      have hAdw : (Ad ^ j) *ᵥ w₀ =
          (1 - Ac) *ᵥ (((1 + Ac) ^ j * (1 - Ac) ^ (m - j)) *ᵥ v₀) := by
        dsimp only [w₀, Ad]
        rw [cayleyTransformMatrix_def, mulVec_mulVec, hpow, show m + 1 - j = (m - j) + 1 by omega,
          hcomm_j, ← mulVec_mulVec]
      have hkerAH : AH *ᵥ (((1 + Ac) ^ j * (1 - Ac) ^ (m - j)) *ᵥ v₀) = 0 := by
        rw [show 1 + Ac = (1 : ℂ) • (1 : Matrix n n ℂ) + (1 : ℂ) • Ac by simp,
          show 1 - Ac = (1 : ℂ) • (1 : Matrix n n ℂ) + (-1 : ℂ) • Ac by ext; simp [sub_eq_add_neg]]
        exact ker_mulVec_two_affine_pows 1 1 1 (-1) hj hv₀
      rw [hAdw, mulVec_one_sub_cayleyTransformMatrix_eq_zero_iff hU,
        mulVec_mulVec _ (1 - Ac)⁻¹ (1 - Ac), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU),
        one_mulVec]
      exact hkerAH
    exact mulVec_injective_of_isUnit (hU.pow (m + 1)) (by simpa [w₀] using hAd_ker w₀ hw₀)
  · have hUAd : IsUnit (Ad + 1) := (isUnit_cayleyTransformMatrix_add_one hU).1
    have hInv : invCayleyTransformMatrix Ad = Ac :=
      invCayleyTransformMatrix_cayleyTransformMatrix hU
    let v₀ : n → ℂ := ((Ad + 1) ^ (m + 1)) *ᵥ w₀
    have hv₀ : ∀ j ≤ m, AH *ᵥ ((Ac ^ j) *ᵥ v₀) = 0 := fun j hj ↦ by
      have hcomm1 : Commute (Ad - 1) (Ad + 1) :=
        ((Commute.refl Ad).add_right (Commute.one_right Ad)).sub_left
          ((Commute.one_left Ad).add_right (Commute.one_left 1))
      have hpow := ratio_pow_mul_den_pow hUAd hcomm1 (invCayleyTransformMatrix_eq_inv_mul hUAd)
        (Nat.le_succ_of_le hj)
      have hcomm_j : (Ad - 1) ^ j * (Ad + 1) ^ ((m - j) + 1) =
          (Ad + 1) * ((Ad - 1) ^ j * (Ad + 1) ^ (m - j)) := by
        rw [pow_succ' (Ad + 1) (m - j), ← Matrix.mul_assoc, (hcomm1.pow_left j).eq,
          Matrix.mul_assoc]
      have hAcv : (Ac ^ j) *ᵥ v₀ =
          (Ad + 1) *ᵥ (((Ad - 1) ^ j * (Ad + 1) ^ (m - j)) *ᵥ w₀) := by
        dsimp only [v₀]
        rw [← hInv, invCayleyTransformMatrix_def, mulVec_mulVec, hpow,
          show m + 1 - j = (m - j) + 1 by omega, hcomm_j, ← mulVec_mulVec]
      have hkerAd : (1 - Adᴴ * Ad) *ᵥ (((Ad - 1) ^ j * (Ad + 1) ^ (m - j)) *ᵥ w₀) = 0 := by
        rw [show Ad - 1 = (-1 : ℂ) • (1 : Matrix n n ℂ) + (1 : ℂ) • Ad by ext; simp; ring,
          show Ad + 1 = (1 : ℂ) • (1 : Matrix n n ℂ) + (1 : ℂ) • Ad by ext; simp; ring]
        exact ker_mulVec_two_affine_pows (-1) 1 1 1 hj hw₀
      rw [hAcv, show AH = (selfAdjointPart ℝ (invCayleyTransformMatrix Ad) : Matrix n n ℂ) by
          rw [hInv],
        mulVec_selfAdjointPart_invCayleyTransformMatrix_eq_zero_iff hUAd,
        mulVec_mulVec _ (Ad + 1)⁻¹ (Ad + 1), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hUAd),
        one_mulVec]
      exact hkerAd
    exact mulVec_injective_of_isUnit (hUAd.pow (m + 1)) (by simpa [v₀] using hAc_ker v₀ hv₀)

/-- Equality and finiteness of indices under the Cayley transformation: for semi-dissipative and
negative hypocoercive `Ac`, both `hypocoercivityGram (-Ac) (hypocoercivityIndex (-Ac))` and
`hypocontractivityGram (cayleyTransformMatrix Ac)
  (hypocontractivityIndex (cayleyTransformMatrix Ac))` are positive definite, and
`hypocontractivityIndex (cayleyTransformMatrix Ac) = hypocoercivityIndex (-Ac)`. -/
theorem thm_cayley_i {Ac : Matrix n n ℂ} (hSD : IsSemiDissipative Ac)
    (hNHC : IsNegHypocoercive Ac) :
    (hypocoercivityGram (-Ac) (hypocoercivityIndex (-Ac))).PosDef ∧
      (hypocontractivityGram (cayleyTransformMatrix Ac)
        (hypocontractivityIndex (cayleyTransformMatrix Ac))).PosDef ∧
      hypocontractivityIndex (cayleyTransformMatrix Ac) = hypocoercivityIndex (-Ac) := by
  have hAcc : (-Ac).IsAccretive := isSemiDissipative_iff_neg_isAccretive.mp hSD
  have hex : ∃ m : ℕ, (hypocoercivityGram (-Ac) m).PosDef :=
    ((lem_hc_equivalence hAcc).1.out 1 3).mp (isNegHypocoercive_iff_neg_isHypocoercive.mp hNHC)
  have hpd_c := hypocoercivityGram_hypocoercivityIndex_posDef hex
  have heq : hypocontractivityIndex (cayleyTransformMatrix Ac) = hypocoercivityIndex (-Ac) := by
    rw [hypocontractivityIndex_def, hypocoercivityIndex_def]
    exact congrArg sInf (Set.ext (posDef_hypocontractivityGram_cayleyTransformMatrix_iff hSD))
  exact ⟨hpd_c,
    heq ▸ (posDef_hypocontractivityGram_cayleyTransformMatrix_iff hSD _).mpr hpd_c, heq⟩

/-- Equality and finiteness of indices under the inverse Cayley transformation: for
semi-contractive and hypocontractive `Ad`, both
`hypocontractivityGram Ad (hypocontractivityIndex Ad)` and
`hypocoercivityGram (-invCayleyTransformMatrix Ad)
  (hypocoercivityIndex (-invCayleyTransformMatrix Ad))` are positive definite, and
`hypocoercivityIndex (-invCayleyTransformMatrix Ad) = hypocontractivityIndex Ad`. -/
theorem thm_cayley_ii {Ad : Matrix n n ℂ} (hSC : IsSemiContractive Ad)
    (hHC : IsHypocontractive Ad) :
    (hypocontractivityGram Ad (hypocontractivityIndex Ad)).PosDef ∧
      (hypocoercivityGram (-invCayleyTransformMatrix Ad)
        (hypocoercivityIndex (-invCayleyTransformMatrix Ad))).PosDef ∧
      hypocoercivityIndex (-invCayleyTransformMatrix Ad) = hypocontractivityIndex Ad := by
  have hSpec := hHC.neg_one_notMem_spectrum
  obtain ⟨hpd_c, hpd_d, heq⟩ := thm_cayley_i
    (hSC.isSemiDissipative_invCayleyTransformMatrix hSpec)
    hHC.isNegHypocoercive_invCayleyTransformMatrix
  rw [cayleyTransformMatrix_invCayleyTransformMatrix
    (isUnit_add_one_of_notMem_spectrum hSpec)] at hpd_d heq
  exact ⟨hpd_d, hpd_c, heq.symm⟩

/-- Continuous-time defect-rank lower bound: on a nonempty index type, for accretive hypocoercive
`B`, `(selfAdjointPart ℝ B).rank > 0` and `(n - rank B_H) / rank B_H ≤ hypocoercivityIndex B`. -/
theorem hypocoercivityIndex_ge_card_sub_rank_div_rank [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    0 < (selfAdjointPart ℝ B : Matrix n n ℂ).rank ∧
      ((Fintype.card n : ℝ) - ((selfAdjointPart ℝ B : Matrix n n ℂ).rank : ℝ)) /
          ((selfAdjointPart ℝ B : Matrix n n ℂ).rank : ℝ) ≤
        (hypocoercivityIndex B : ℝ) := by
  have hex : ∃ m : ℕ, (hypocoercivityGram B m).PosDef :=
    ((lem_hc_equivalence hB).1.out 1 3).mp hHC
  have hpd := hypocoercivityGram_hypocoercivityIndex_posDef hex
  rw [hypocoercivityGram_eq_kalmanGramianSum] at hpd
  have hle := card_le_succ_mul_rank_of_posDef_kalmanGramianSum
    (isAccretive_iff_posSemidef_selfAdjointPart.mp hB) hpd
  have hrank_pos : 0 < (selfAdjointPart ℝ B : Matrix n n ℂ).rank := by
    by_contra h0
    have hr0 : (selfAdjointPart ℝ B : Matrix n n ℂ).rank = 0 := Nat.le_zero.mp (not_lt.mp h0)
    rw [hr0, mul_zero] at hle
    exact (Fintype.card_pos : 0 < Fintype.card n).not_ge hle
  have hr_pos_real : (0 : ℝ) < ((selfAdjointPart ℝ B : Matrix n n ℂ).rank : ℝ) := by
    exact_mod_cast hrank_pos
  have hle_real : (Fintype.card n : ℝ) ≤
      ((hypocoercivityIndex B : ℝ) + 1) * ((selfAdjointPart ℝ B : Matrix n n ℂ).rank : ℝ) := by
    exact_mod_cast hle
  refine ⟨hrank_pos, (div_le_iff₀ hr_pos_real).mpr ?_⟩
  linarith

/-- Discrete-time Gau–Wu defect-index lower bound: on a nonempty index type, for semi-contractive
hypocontractive `Ad`, `(1 - Adᴴ * Ad).rank` is positive and
`(n - d(Ad)) / d(Ad) ≤ hypocontractivityIndex Ad`. -/
theorem hypocontractivityIndex_ge_card_sub_rank_div_rank [Nonempty n] {Ad : Matrix n n ℂ}
    (hAd : IsSemiContractive Ad) (hHC : IsHypocontractive Ad) :
    0 < (1 - Adᴴ * Ad).rank ∧
      ((Fintype.card n : ℝ) - ((1 - Adᴴ * Ad).rank : ℝ)) / ((1 - Adᴴ * Ad).rank : ℝ) ≤
        (hypocontractivityIndex Ad : ℝ) := by
  have hex : ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef :=
    ((lem_mdhc_equivalence hAd).1.out 1 3).mp hHC
  have hpd := hypocontractivityGram_hypocontractivityIndex_posDef hex
  rw [hypocontractivityGram_eq_kalmanGramianSum] at hpd
  have hle := card_le_succ_mul_rank_of_posDef_kalmanGramianSum
    (isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd) hpd
  have hrank_pos : 0 < (1 - Adᴴ * Ad).rank := by
    by_contra h0
    have hr0 : (1 - Adᴴ * Ad).rank = 0 := Nat.le_zero.mp (not_lt.mp h0)
    rw [hr0, mul_zero] at hle
    exact (Fintype.card_pos : 0 < Fintype.card n).not_ge hle
  have hr_pos_real : (0 : ℝ) < ((1 - Adᴴ * Ad).rank : ℝ) := by exact_mod_cast hrank_pos
  have hle_real : (Fintype.card n : ℝ) ≤
      ((hypocontractivityIndex Ad : ℝ) + 1) * ((1 - Adᴴ * Ad).rank : ℝ) := by
    exact_mod_cast hle
  refine ⟨hrank_pos, (div_le_iff₀ hr_pos_real).mpr ?_⟩
  linarith

/-- Equality of continuous- and discrete-time defect-rank lower bounds under the Cayley
transformation `Ad = (1 + Ac)(1 - Ac)⁻¹`: for semi-dissipative negative hypocoercive `Ac` on a
nonempty index type, `Ac_H.rank = (1 - Adᴴ * Ad).rank` is positive,
`(n - d(Ad)) / d(Ad) = (n - rank Ac_H) / rank Ac_H`, and both equal quantities bound
`hypocontractivityIndex Ad = hypocoercivityIndex (-Ac)` from below. -/
theorem rem_cayley_defect_lower_bounds [Nonempty n] {Ac : Matrix n n ℂ}
    (hSD : IsSemiDissipative Ac) (hNHC : IsNegHypocoercive Ac) :
    let Ad := cayleyTransformMatrix Ac
    0 < (selfAdjointPart ℝ Ac : Matrix n n ℂ).rank ∧
      (selfAdjointPart ℝ Ac : Matrix n n ℂ).rank = (1 - Adᴴ * Ad).rank ∧
      ((Fintype.card n : ℝ) - ((1 - Adᴴ * Ad).rank : ℝ)) / ((1 - Adᴴ * Ad).rank : ℝ) =
        ((Fintype.card n : ℝ) - ((selfAdjointPart ℝ Ac : Matrix n n ℂ).rank : ℝ)) /
          ((selfAdjointPart ℝ Ac : Matrix n n ℂ).rank : ℝ) ∧
      ((Fintype.card n : ℝ) - ((selfAdjointPart ℝ Ac : Matrix n n ℂ).rank : ℝ)) /
          ((selfAdjointPart ℝ Ac : Matrix n n ℂ).rank : ℝ) ≤
        (hypocontractivityIndex Ad : ℝ) ∧
      ((Fintype.card n : ℝ) - ((selfAdjointPart ℝ (-Ac) : Matrix n n ℂ).rank : ℝ)) /
          ((selfAdjointPart ℝ (-Ac) : Matrix n n ℂ).rank : ℝ) ≤
        (hypocoercivityIndex (-Ac) : ℝ) := by
  intro Ad
  have hU := isUnit_one_sub_of_isLyapunovStableODE hSD.isLyapunovStableODE
  have hrank_eq := rank_selfAdjointPart_eq_rank_one_sub_cayleyTransformMatrix hU
  have hSC := hSD.isSemiContractive_cayleyTransformMatrix
  have hHC := hNHC.isHypocontractive_cayleyTransformMatrix
  obtain ⟨hrank_d_pos, hlb_d⟩ := hypocontractivityIndex_ge_card_sub_rank_div_rank hSC hHC
  have hrank_c_pos : 0 < (selfAdjointPart ℝ Ac : Matrix n n ℂ).rank := hrank_eq ▸ hrank_d_pos
  have hrank_neg : (selfAdjointPart ℝ (-Ac) : Matrix n n ℂ).rank =
      (selfAdjointPart ℝ Ac : Matrix n n ℂ).rank := by
    rw [map_neg, AddSubgroup.coe_neg, rank_neg]
  have hlb_eq : ((Fintype.card n : ℝ) - ((1 - Adᴴ * Ad).rank : ℝ)) / ((1 - Adᴴ * Ad).rank : ℝ) =
      ((Fintype.card n : ℝ) - ((selfAdjointPart ℝ Ac : Matrix n n ℂ).rank : ℝ)) /
        ((selfAdjointPart ℝ Ac : Matrix n n ℂ).rank : ℝ) := by
    rw [← hrank_eq]
  have hlb_c := hlb_eq ▸ hlb_d
  have heq := (thm_cayley_i hSD hNHC).2.2
  exact ⟨hrank_c_pos, hrank_eq, hlb_eq, hlb_c, by rwa [hrank_neg, ← heq]⟩

end CayleyIndexEquality

end Papers.arxiv_2204_13033

end

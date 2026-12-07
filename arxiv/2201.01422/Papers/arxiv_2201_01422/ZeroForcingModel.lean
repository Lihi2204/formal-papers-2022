module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uplink ISAC Zero-Forcing Combining, Signal Model, SINRs, and Rates

Formalization in Lean 4 under standard Lean axioms of the uplink NOMA-ISAC communication user
indexing, channel submatrices, zero-forcing (ZF) receive beamforming, orthogonal-complement
projection identity, inter-group interference (IGI) cancellation, and successive interference
cancellation (SIC) SINRs and achievable rates for Ouyang, Liu, and Yang, "On the Performance of
Uplink ISAC Systems" (`arXiv:2201.01422v2`).

## Main declarations
- **ZF combining & projection**: `nearIdx`, `edgeIdx`, `nearSubIdx`, `nearChannel`, `edgeChannel`,
  `subChannelCol`, `otherChannelCol`, `subChannelMatrix`, `otherChannelMatrix`, `zfPseudoInv`,
  `zfRawVector`, `vecNorm`, `zfCombiner`, `orthProjComplement`,
  `conjTranspose_subChannelMatrix_mul_zfPseudoInv`, `vecNorm_zfCombiner_of_rank_eq`,
  `norm_sq_star_zfCombiner_dotProduct_nearChannel_eq_vecNorm_sq`.
- **Received signal, SINRs & rates**: `targetResponseConjTranspose`, `receivedSignalMatrix`,
  `radarInterference`, `filteredNoise`, `filteredStream`, `filteredStream_eq_of_rank_eq`,
  `nearGain`, `edgeGain`, `sigmaSq`, `effSNR`, `sinrNear`, `sinrEdge`, `sinrGroup`, `rateNear`,
  `rateEdge`, `rateGroup`, `one_add_sinrGroup_eq_mul`, `rateGroup_eq_rateNear_add_rateEdge`,
  `antennaExcess`, `antennaExcessSucc`.

## Source correspondence
- Section II, eq. (1) (`\label{RadCom_Signal_Matrix}`): `targetResponseConjTranspose`,
  `receivedSignalMatrix`.
- Section III-A, eqs. (2)–(3) (`\label{CU_Signal}`): `zfPseudoInv`, `zfCombiner`,
  `filteredStream_eq_of_rank_eq`, `sinrNear`, `sinrEdge`, `sinrGroup`, `rateNear`, `rateEdge`,
  `rateGroup`, `rateGroup_eq_rateNear_add_rateEdge`.
- Appendix A (`\label{Proof_Theorem_CR_OP}`): `orthProjComplement`,
  `norm_sq_star_zfCombiner_dotProduct_nearChannel_eq_vecNorm_sq`.

-/

public section

noncomputable section

open Complex Filter Finset Function Real Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. CU Indexing, Channel Submatrices, and Zero-Forcing Combining -/

section ZFCombining

/-- Column index `2 * k` of the `k`-th near communication user in `Fin (2 * K)`. -/
def nearIdx {K : ℕ} (k : Fin K) : Fin (2 * K) := ⟨2 * k.val, by omega⟩

/-- Definitional unfolding of `nearIdx`. -/
theorem nearIdx_def {K : ℕ} (k : Fin K) : nearIdx k = ⟨2 * k.val, by omega⟩ := by rfl

/-- Underlying natural-number value of `nearIdx k`. -/
@[simp]
theorem val_nearIdx {K : ℕ} (k : Fin K) : (nearIdx k).val = 2 * k.val := by rfl

/-- Column index `2 * k + 1` of the `k`-th cell-edge communication user in `Fin (2 * K)`. -/
def edgeIdx {K : ℕ} (k : Fin K) : Fin (2 * K) := ⟨2 * k.val + 1, by omega⟩

/-- Definitional unfolding of `edgeIdx`. -/
theorem edgeIdx_def {K : ℕ} (k : Fin K) : edgeIdx k = ⟨2 * k.val + 1, by omega⟩ := by rfl

/-- Underlying natural-number value of `edgeIdx k`. -/
@[simp]
theorem val_edgeIdx {K : ℕ} (k : Fin K) : (edgeIdx k).val = 2 * k.val + 1 := by rfl

/-- Column index `2 * k` of the `k`-th near user inside the `(2 * K - 1)`-column submatrix
obtained by deleting column `edgeIdx k`. -/
def nearSubIdx {K : ℕ} (k : Fin K) : Fin (2 * K - 1) := ⟨2 * k.val, by omega⟩

/-- Definitional unfolding of `nearSubIdx`. -/
theorem nearSubIdx_def {K : ℕ} (k : Fin K) : nearSubIdx k = ⟨2 * k.val, by omega⟩ := by rfl

/-- Underlying natural-number value of `nearSubIdx k`. -/
@[simp]
theorem val_nearSubIdx {K : ℕ} (k : Fin K) : (nearSubIdx k).val = 2 * k.val := by rfl

private lemma fin_val_injective {n m : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f)
    (g : Fin n → Fin m) (hg : ∀ i, (g i).val = f i) : Function.Injective g :=
  fun a b h ↦ hf (by rw [← hg a, ← hg b]; exact congrArg Fin.val h)

/-- Injectivity of `nearIdx`. -/
theorem nearIdx_injective {K : ℕ} : Function.Injective (nearIdx (K := K)) :=
  fin_val_injective (fun _ _ h ↦ by omega) nearIdx val_nearIdx

/-- Injectivity of `edgeIdx`. -/
theorem edgeIdx_injective {K : ℕ} : Function.Injective (edgeIdx (K := K)) :=
  fin_val_injective (fun _ _ h ↦ by omega) edgeIdx val_edgeIdx

/-- Injectivity of `nearSubIdx`. -/
theorem nearSubIdx_injective {K : ℕ} : Function.Injective (nearSubIdx (K := K)) :=
  fin_val_injective (fun _ _ h ↦ by omega) nearSubIdx val_nearSubIdx

/-- Near-user column indices and cell-edge column indices are disjoint. -/
theorem nearIdx_ne_edgeIdx {K : ℕ} (j k : Fin K) : nearIdx j ≠ edgeIdx k := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [val_nearIdx, val_edgeIdx] at hv; omega

/-- Cell-edge column indices and near-user column indices are disjoint. -/
theorem edgeIdx_ne_nearIdx {K : ℕ} (j k : Fin K) : edgeIdx j ≠ nearIdx k :=
  (nearIdx_ne_edgeIdx k j).symm

/-- Channel vector `h_k ∈ ℂ^N` of the `k`-th near user. -/
def nearChannel {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ H n (nearIdx k)

/-- Definitional unfolding of `nearChannel`. -/
theorem nearChannel_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    nearChannel H k = fun n ↦ H n (nearIdx k) := by rfl

/-- Coordinate evaluation of `nearChannel`. -/
@[simp]
theorem nearChannel_apply {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (k : Fin K) (n : Fin N) : nearChannel H k n = H n (nearIdx k) := by rfl

/-- Channel vector `h_{k'} ∈ ℂ^N` of the `k`-th cell-edge user. -/
def edgeChannel {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ H n (edgeIdx k)

/-- Definitional unfolding of `edgeChannel`. -/
theorem edgeChannel_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    edgeChannel H k = fun n ↦ H n (edgeIdx k) := by rfl

/-- Coordinate evaluation of `edgeChannel`. -/
@[simp]
theorem edgeChannel_apply {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (k : Fin K) (n : Fin N) : edgeChannel H k n = H n (edgeIdx k) := by rfl

/-- Column embedding `Fin (2 * K - 1) → Fin (2 * K)` skipping `edgeIdx k`. -/
def subChannelCol {K : ℕ} (k : Fin K) (j : Fin (2 * K - 1)) : Fin (2 * K) :=
  (Fin.succAbove ((edgeIdx k).cast (by have := k.isLt; omega)) j).cast (by have := k.isLt; omega)

/-- Definitional unfolding of `subChannelCol`. -/
theorem subChannelCol_def {K : ℕ} (k : Fin K) (j : Fin (2 * K - 1)) :
    subChannelCol k j =
      (Fin.succAbove ((edgeIdx k).cast (by have := k.isLt; omega)) j).cast
        (by have := k.isLt; omega) := by rfl

/-- Column embedding `Fin (2 * K - 2) → Fin (2 * K - 1)` skipping `nearSubIdx k`. -/
def otherChannelCol {K : ℕ} (k : Fin K) (j : Fin (2 * K - 2)) : Fin (2 * K - 1) :=
  (Fin.succAbove ((nearSubIdx k).cast (by have := k.isLt; omega)) j).cast (by have := k.isLt; omega)

/-- Definitional unfolding of `otherChannelCol`. -/
theorem otherChannelCol_def {K : ℕ} (k : Fin K) (j : Fin (2 * K - 2)) :
    otherChannelCol k j =
      (Fin.succAbove ((nearSubIdx k).cast (by have := k.isLt; omega)) j).cast
        (by have := k.isLt; omega) := by rfl

/-- Injectivity of the column embedding `subChannelCol k`. -/
theorem subChannelCol_injective {K : ℕ} (k : Fin K) : Function.Injective (subChannelCol k) :=
  fun _ _ h ↦ Fin.succAbove_right_injective
    (Fin.ext (congrArg Fin.val h : (subChannelCol k _).val = (subChannelCol k _).val))

private lemma otherChannelCol_injective {K : ℕ} (k : Fin K) :
    Function.Injective (otherChannelCol k) := fun _ _ h ↦ Fin.succAbove_right_injective
  (Fin.ext (congrArg Fin.val h : (otherChannelCol k _).val = (otherChannelCol k _).val))

private lemma subChannelCol_nearSubIdx {K : ℕ} (k : Fin K) :
    subChannelCol k (nearSubIdx k) = nearIdx k := by
  have hlt : (nearSubIdx k).castSucc < (edgeIdx k).cast (by have := k.isLt; omega) := by
    rw [Fin.lt_def]; simp
  exact Fin.ext (by simp [subChannelCol, Fin.succAbove_of_castSucc_lt _ _ hlt])

private lemma exists_subChannelCol_eq {K : ℕ} (k : Fin K) {m : Fin (2 * K)}
    (hm : m ≠ edgeIdx k) : ∃ j : Fin (2 * K - 1), subChannelCol k j = m := by
  let m' : Fin ((2 * K - 1) + 1) := m.cast (by have := k.isLt; omega)
  let p' : Fin ((2 * K - 1) + 1) := (edgeIdx k).cast (by have := k.isLt; omega)
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
    (fun h : m' = p' ↦ hm (Fin.ext (congrArg Fin.val h : m'.val = p'.val)))
  exact ⟨j, Fin.ext (congrArg Fin.val hj : (p'.succAbove j).val = m'.val)⟩

private lemma otherChannelCol_ne_nearSubIdx {K : ℕ} (k : Fin K) (j : Fin (2 * K - 2)) :
    otherChannelCol k j ≠ nearSubIdx k := fun h ↦
  Fin.succAbove_ne _ _ (Fin.ext (congrArg Fin.val h : (otherChannelCol k j).val = _))

/-- `N × (2 * K - 1)` channel submatrix `H_k` obtained from `H` by deleting column `edgeIdx k`. -/
def subChannelMatrix {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    Matrix (Fin N) (Fin (2 * K - 1)) ℂ := H.submatrix id (subChannelCol k)

/-- Definitional unfolding of `subChannelMatrix`. -/
theorem subChannelMatrix_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    subChannelMatrix H k = H.submatrix id (subChannelCol k) := by rfl

/-- Column `nearSubIdx k` of `subChannelMatrix H k` is `nearChannel H k`. -/
@[simp]
theorem subChannelMatrix_col_nearSubIdx {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (k : Fin K) (n : Fin N) : subChannelMatrix H k n (nearSubIdx k) = nearChannel H k n := by
  simp [subChannelMatrix, subChannelCol_nearSubIdx]

/-- `N × (2 * K - 2)` channel submatrix obtained from `subChannelMatrix H k` by deleting
`nearSubIdx k`. -/
def otherChannelMatrix {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    Matrix (Fin N) (Fin (2 * K - 2)) ℂ := (subChannelMatrix H k).submatrix id (otherChannelCol k)

/-- Definitional unfolding of `otherChannelMatrix`. -/
theorem otherChannelMatrix_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    otherChannelMatrix H k = (subChannelMatrix H k).submatrix id (otherChannelCol k) := by rfl

/-- Zero-forcing pseudo-inverse matrix `P_k = H_k (H_kᴴ H_k)⁻¹` for the `k`-th user pair. -/
def zfPseudoInv {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    Matrix (Fin N) (Fin (2 * K - 1)) ℂ :=
  subChannelMatrix H k * ((subChannelMatrix H k)ᴴ * subChannelMatrix H k)⁻¹

/-- Definitional unfolding of `zfPseudoInv`. -/
theorem zfPseudoInv_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    zfPseudoInv H k =
      subChannelMatrix H k * ((subChannelMatrix H k)ᴴ * subChannelMatrix H k)⁻¹ := by rfl

/-- Unnormalized ZF receive beamforming vector `p_k`, the `nearSubIdx k` column of `P_k`. -/
def zfRawVector {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ zfPseudoInv H k n (nearSubIdx k)

/-- Definitional unfolding of `zfRawVector`. -/
theorem zfRawVector_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    zfRawVector H k = fun n ↦ zfPseudoInv H k n (nearSubIdx k) := by rfl

/-- Euclidean `ℓ₂` norm `‖v‖ = √((vᴴ v).re)` of a complex vector `v : Fin N → ℂ`. -/
def vecNorm {N : ℕ} (v : Fin N → ℂ) : ℝ := Real.sqrt (star v ⬝ᵥ v).re

/-- Definitional unfolding of `vecNorm`. -/
theorem vecNorm_def {N : ℕ} (v : Fin N → ℂ) : vecNorm v = Real.sqrt (star v ⬝ᵥ v).re := by rfl

/-- Nonnegativity of `vecNorm v`. -/
theorem vecNorm_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

/-- Real part of the Hermitian self-pairing `star v ⬝ᵥ v` equals `∑ n, ‖v n‖ ^ 2`. -/
theorem re_star_dotProduct_self {N : ℕ} (v : Fin N → ℂ) :
    (star v ⬝ᵥ v).re = ∑ n : Fin N, ‖v n‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_star_dotProduct_self_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Hermitian self-pairing `star v ⬝ᵥ v` as the complex coercion of `vecNorm v ^ 2`. -/
theorem star_dotProduct_self_eq_vecNorm_sq {N : ℕ} (v : Fin N → ℂ) :
    star v ⬝ᵥ v = ((vecNorm v ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [vecNorm, Real.sq_sqrt (re_star_dotProduct_self_nonneg v)]
  · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]

/-- Squared Euclidean norm `vecNorm v ^ 2` equals `∑ n, ‖v n‖ ^ 2`. -/
theorem vecNorm_sq {N : ℕ} (v : Fin N → ℂ) : vecNorm v ^ 2 = ∑ n : Fin N, ‖v n‖ ^ 2 := by
  rw [vecNorm, Real.sq_sqrt (re_star_dotProduct_self_nonneg v), re_star_dotProduct_self]

/-- Normalized zero-forcing combining vector `w_k = p_k / ‖p_k‖` for the `k`-th user pair. -/
def zfCombiner {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : Fin N → ℂ :=
  ((vecNorm (zfRawVector H k))⁻¹ : ℂ) • zfRawVector H k

/-- Definitional unfolding of `zfCombiner`. -/
theorem zfCombiner_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    zfCombiner H k = ((vecNorm (zfRawVector H k))⁻¹ : ℂ) • zfRawVector H k := by rfl

/-- Squared Euclidean norm of `zfCombiner H k` is at most `1` for all `H` (including rank-deficient
`H_k` where `zfCombiner H k = 0`). -/
theorem vecNorm_zfCombiner_sq_le_one {N K : ℕ}
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : vecNorm (zfCombiner H k) ^ 2 ≤ 1 := by
  rw [vecNorm_sq, zfCombiner_def]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vecNorm_nonneg _), mul_pow, ← Finset.mul_sum, ← vecNorm_sq]
  by_cases h0 : vecNorm (zfRawVector H k) = 0
  · simp [h0]
  · rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]

/-- Orthogonal projector `I_N - A (Aᴴ A)⁻¹ Aᴴ` onto the orthogonal complement of the column space
of `A`. -/
def orthProjComplement {N R : ℕ} (A : Matrix (Fin N) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 - A * (Aᴴ * A)⁻¹ * Aᴴ

/-- Definitional unfolding of `orthProjComplement`. -/
theorem orthProjComplement_def {N R : ℕ} (A : Matrix (Fin N) (Fin R) ℂ) :
    orthProjComplement A = 1 - A * (Aᴴ * A)⁻¹ * Aᴴ := by rfl

/-- When `H_k = subChannelMatrix H k` has full column rank `2 * K - 1`, its Gram matrix
`H_kᴴ H_k` is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_subChannelMatrix {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    ((subChannelMatrix H k)ᴴ * subChannelMatrix H k).PosDef := by
  simpa only [Matrix.mul_one, Matrix.conjTranspose_conjTranspose] using
    ((Matrix.PosDef.one (n := Fin N)).mul_mul_conjTranspose_same_iff_rank_eq_card
      (subChannelMatrix H k)ᴴ).mpr
      (by rw [Matrix.rank_conjTranspose_of_field, hrank, Fintype.card_fin])

/-- Left-inverse property `H_kᴴ P_k = I_{2K - 1}` when `H_k` has full column rank. -/
theorem conjTranspose_subChannelMatrix_mul_zfPseudoInv {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    (subChannelMatrix H k)ᴴ * zfPseudoInv H k = 1 := by
  have hdet : IsUnit ((subChannelMatrix H k)ᴴ * subChannelMatrix H k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_subChannelMatrix hrank).isUnit
  rw [zfPseudoInv_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

private lemma star_zfRawVector_dotProduct_col {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) (r : Fin (2 * K - 1)) :
    star (zfRawVector H k) ⬝ᵥ (fun n ↦ subChannelMatrix H k n r) =
      (1 : Matrix (Fin (2 * K - 1)) (Fin (2 * K - 1)) ℂ) (nearSubIdx k) r := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    dotProduct, Pi.star_apply, zfRawVector_def, mul_comm, Matrix.one_apply, apply_ite star,
    star_one, star_zero, eq_comm] using
    congrArg star (congrFun (congrFun (conjTranspose_subChannelMatrix_mul_zfPseudoInv hrank) r)
      (nearSubIdx k))

/-- Zero-forcing unit response `p_kᴴ h_k = 1` on the target near user. -/
theorem star_zfRawVector_dotProduct_nearChannel {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    star (zfRawVector H k) ⬝ᵥ nearChannel H k = 1 := by
  simpa only [subChannelMatrix_col_nearSubIdx, Matrix.one_apply_eq] using
    star_zfRawVector_dotProduct_col hrank (nearSubIdx k)

private lemma star_zfRawVector_dotProduct_col_of_ne {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} {m : Fin (2 * K)} (hrank : (subChannelMatrix H k).rank = 2 * K - 1)
    (hm_edge : m ≠ edgeIdx k) (hm_near : m ≠ nearIdx k) :
    star (zfRawVector H k) ⬝ᵥ (fun n ↦ H n m) = 0 := by
  obtain ⟨r, hr⟩ := exists_subChannelCol_eq k hm_edge
  have hr_ne : nearSubIdx k ≠ r := fun heq ↦ hm_near
    (hr.symm.trans ((congrArg (subChannelCol k) heq.symm).trans (subChannelCol_nearSubIdx k)))
  rw [show (fun n ↦ H n m) = fun n ↦ subChannelMatrix H k n r from
      funext fun n ↦ by simp [subChannelMatrix, hr],
    star_zfRawVector_dotProduct_col hrank r, Matrix.one_apply_ne hr_ne]

/-- Inter-group interference nulling `p_kᴴ h_j = 0` for every near user `j ≠ k`. -/
theorem star_zfRawVector_dotProduct_nearChannel_of_ne {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {j k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) (hjk : j ≠ k) :
    star (zfRawVector H k) ⬝ᵥ nearChannel H j = 0 :=
  star_zfRawVector_dotProduct_col_of_ne hrank (nearIdx_ne_edgeIdx j k)
    (fun h ↦ hjk (nearIdx_injective h))

/-- Inter-group interference nulling `p_kᴴ h_{j'} = 0` for every cell-edge user `j ≠ k`. -/
theorem star_zfRawVector_dotProduct_edgeChannel_of_ne {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {j k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) (hjk : j ≠ k) :
    star (zfRawVector H k) ⬝ᵥ edgeChannel H j = 0 :=
  star_zfRawVector_dotProduct_col_of_ne hrank (fun h ↦ hjk (edgeIdx_injective h))
    (edgeIdx_ne_nearIdx j k)

private lemma vecNorm_zfRawVector_pos {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) : 0 < vecNorm (zfRawVector H k) := by
  refine lt_of_le_of_ne (vecNorm_nonneg _) (fun h ↦ ?_)
  have hsq : ∑ n : Fin N, ‖zfRawVector H k n‖ ^ 2 = 0 := by rw [← vecNorm_sq, ← h]; norm_num
  have hzero : zfRawVector H k = 0 := funext fun n ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq n (Finset.mem_univ n)))
  have h1 := star_zfRawVector_dotProduct_nearChannel hrank
  rw [hzero, star_zero, zero_dotProduct] at h1; exact zero_ne_one h1

/-- Unit Euclidean norm `‖w_k‖ = 1` of the normalized ZF combining vector. -/
theorem vecNorm_zfCombiner_of_rank_eq {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) : vecNorm (zfCombiner H k) = 1 := by
  have hpos := vecNorm_zfRawVector_pos hrank
  have hsq : vecNorm (zfCombiner H k) ^ 2 = 1 := by
    rw [vecNorm_sq, zfCombiner_def]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, mul_pow, ← Finset.mul_sum, ← vecNorm_sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
  nlinarith [vecNorm_nonneg (zfCombiner H k)]

/-- Unit Hermitian self-pairing `w_kᴴ w_k = 1` of the normalized ZF combining vector. -/
theorem star_zfCombiner_dotProduct_self_of_rank_eq {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    star (zfCombiner H k) ⬝ᵥ zfCombiner H k = 1 := by
  rw [star_dotProduct_self_eq_vecNorm_sq, vecNorm_zfCombiner_of_rank_eq hrank]; norm_num

/-- Normalized ZF combiner nulls every other near user `j ≠ k`. -/
theorem star_zfCombiner_dotProduct_nearChannel_of_ne {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {j k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) (hjk : j ≠ k) :
    star (zfCombiner H k) ⬝ᵥ nearChannel H j = 0 := by
  rw [zfCombiner_def, star_smul, smul_dotProduct, smul_eq_mul,
    star_zfRawVector_dotProduct_nearChannel_of_ne hrank hjk, mul_zero]

/-- Normalized ZF combiner nulls every other cell-edge user `j ≠ k`. -/
theorem star_zfCombiner_dotProduct_edgeChannel_of_ne {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {j k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) (hjk : j ≠ k) :
    star (zfCombiner H k) ⬝ᵥ edgeChannel H j = 0 := by
  rw [zfCombiner_def, star_smul, smul_dotProduct, smul_eq_mul,
    star_zfRawVector_dotProduct_edgeChannel_of_ne hrank hjk, mul_zero]

/-- Deleting column `nearSubIdx k` from full-column-rank `subChannelMatrix H k` yields a matrix
of full column rank `2 * K - 2`. -/
theorem rank_otherChannelMatrix_of_rank_eq {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    (otherChannelMatrix H k).rank = 2 * K - 2 := by
  have hinj_sub : Function.Injective (subChannelMatrix H k).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (subChannelMatrix H k)).mp
      (by rw [hrank, Fintype.card_fin])
  have hinj_other : Function.Injective (otherChannelMatrix H k).mulVec := by
    intro x y hxy
    have hmul : ∀ z : Fin (2 * K - 2) → ℂ,
        ((subChannelMatrix H k) *ᵥ Function.extend (otherChannelCol k) z 0) =
          (otherChannelMatrix H k) *ᵥ z := fun z ↦ funext fun n ↦ by
      simp only [Matrix.mulVec, dotProduct, otherChannelMatrix, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (otherChannelCol k)))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ otherChannelCol_injective k h)]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [(otherChannelCol_injective k).extend_apply]
      · intro r _ hr; rw [Finset.mem_image] at hr
        rw [Function.extend_apply' _ _ _ (fun ⟨s, hs⟩ ↦ hr ⟨s, Finset.mem_univ s, hs⟩)]
        simp only [Pi.zero_apply, mul_zero]
    have hext : Function.extend (otherChannelCol k) x 0 =
        Function.extend (otherChannelCol k) y 0 :=
      hinj_sub (by rw [hmul x, hmul y, hxy])
    ext s; have hs := congrFun hext (otherChannelCol k s)
    rwa [(otherChannelCol_injective k).extend_apply,
      (otherChannelCol_injective k).extend_apply] at hs
  rw [(Matrix.rank_eq_card_iff_mulVec_injective (otherChannelMatrix H k)).mpr hinj_other,
    Fintype.card_fin]

private lemma posDef_conjTranspose_mul_otherChannelMatrix {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    ((otherChannelMatrix H k)ᴴ * otherChannelMatrix H k).PosDef := by
  simpa only [Matrix.mul_one, Matrix.conjTranspose_conjTranspose] using
    ((Matrix.PosDef.one (n := Fin N)).mul_mul_conjTranspose_same_iff_rank_eq_card
      (otherChannelMatrix H k)ᴴ).mpr
      (by rw [Matrix.rank_conjTranspose_of_field, rank_otherChannelMatrix_of_rank_eq hrank,
        Fintype.card_fin])

/-- `orthProjComplement A` is Hermitian for every matrix `A`. -/
theorem isHermitian_orthProjComplement {N R : ℕ} (A : Matrix (Fin N) (Fin R) ℂ) :
    (orthProjComplement A).IsHermitian := by
  rw [orthProjComplement_def, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one]
  congr 1; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `orthProjComplement (otherChannelMatrix H k)` is idempotent when `H_k` has full column
rank. -/
theorem orthProjComplement_mul_self_of_rank_eq {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    orthProjComplement (otherChannelMatrix H k) * orthProjComplement (otherChannelMatrix H k) =
      orthProjComplement (otherChannelMatrix H k) := by
  set A := otherChannelMatrix H k
  have hdet : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_otherChannelMatrix hrank).isUnit
  have hmid : (A * (Aᴴ * A)⁻¹ * Aᴴ) * (A * (Aᴴ * A)⁻¹ * Aᴴ) = A * (Aᴴ * A)⁻¹ * Aᴴ := by
    calc (A * (Aᴴ * A)⁻¹ * Aᴴ) * (A * (Aᴴ * A)⁻¹ * Aᴴ)
        = A * (Aᴴ * A)⁻¹ * ((Aᴴ * A) * (Aᴴ * A)⁻¹) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * (Aᴴ * A)⁻¹ * Aᴴ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [orthProjComplement_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hmid]; abel_nf; simp only [one_mul]

/-- Trace of `orthProjComplement (otherChannelMatrix H k)` equals `N - (2 * K - 2)`. -/
theorem trace_orthProjComplement_of_rank_eq {N K : ℕ} {H : Matrix (Fin N) (Fin (2 * K)) ℂ}
    {k : Fin K} (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    (orthProjComplement (otherChannelMatrix H k)).trace = (N : ℂ) - ((2 * K - 2 : ℕ) : ℂ) := by
  set A := otherChannelMatrix H k
  have hdet : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_otherChannelMatrix hrank).isUnit
  rw [orthProjComplement_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]; congr 1
  rw [Matrix.trace_mul_comm (A * (Aᴴ * A)⁻¹) Aᴴ, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.trace_one, Fintype.card_fin]

/-- Orthogonal projection identity: when `H_k` has full column rank `2 * K - 1`, the squared
ZF near-user channel gain equals the squared norm of `h_k` projected onto the orthogonal
complement of the column space of `otherChannelMatrix H k`. -/
theorem norm_sq_star_zfCombiner_dotProduct_nearChannel_eq_vecNorm_sq {N K : ℕ}
    {H : Matrix (Fin N) (Fin (2 * K)) ℂ} {k : Fin K}
    (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    ‖star (zfCombiner H k) ⬝ᵥ nearChannel H k‖ ^ 2 =
      vecNorm (orthProjComplement (otherChannelMatrix H k) *ᵥ nearChannel H k) ^ 2 := by
  set Hk := subChannelMatrix H k; set Htilde := otherChannelMatrix H k
  set Qk := orthProjComplement Htilde; set hk := nearChannel H k; set pk := zfRawVector H k
  have hQk_Htilde : Qk * Htilde = 0 := by
    rw [show Qk = 1 - Htilde * (Htildeᴴ * Htilde)⁻¹ * Htildeᴴ from rfl, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc Htilde, Matrix.mul_assoc Htilde,
      Matrix.mul_assoc (Htildeᴴ * Htilde)⁻¹, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_conjTranspose_mul_otherChannelMatrix hrank).isUnit),
      Matrix.mul_one, sub_self]
  have hHtilde_pk : Htildeᴴ *ᵥ pk = 0 := by
    ext s
    have hinv := congrFun (congrFun (conjTranspose_subChannelMatrix_mul_zfPseudoInv hrank)
      (otherChannelCol k s)) (nearSubIdx k)
    rw [Matrix.one_apply_ne (otherChannelCol_ne_nearSubIdx k s), Matrix.mul_apply] at hinv
    simpa only [Matrix.mulVec, dotProduct, Htilde, otherChannelMatrix, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, pk, zfRawVector_def, Pi.zero_apply] using hinv
  have hQk_pk : Qk *ᵥ pk = pk := by
    rw [show Qk = 1 - Htilde * (Htildeᴴ * Htilde)⁻¹ * Htildeᴴ from rfl, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHtilde_pk,
      Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
  let c : Fin (2 * K - 1) → ℂ := fun r ↦ ((Hkᴴ * Hk)⁻¹ r (nearSubIdx k))
  let c₀ : ℂ := c (nearSubIdx k); let d : Fin (2 * K - 2) → ℂ := fun s ↦ c (otherChannelCol k s)
  have hpk_decomp : pk = c₀ • hk + Htilde *ᵥ d := by
    ext n
    let e : Fin ((2 * K - 2) + 1) ≃ Fin (2 * K - 1) := finCongr (by have := k.isLt; omega)
    let p₀ : Fin ((2 * K - 2) + 1) := (nearSubIdx k).cast (by have := k.isLt; omega)
    have hsum := Fin.sum_univ_succAbove (fun r : Fin ((2 * K - 2) + 1) ↦ Hk n (e r) * c (e r)) p₀
    rw [show e p₀ = nearSubIdx k from Fin.ext rfl] at hsum
    simp_rw [show ∀ s : Fin (2 * K - 2), e (p₀.succAbove s) = otherChannelCol k s from
      fun _ ↦ Fin.ext rfl] at hsum
    change ∑ r : Fin (2 * K - 1), Hk n r * c r = c₀ * hk n + ∑ s : Fin (2 * K - 2), Htilde n s * d s
    rw [← e.sum_comp (fun r ↦ Hk n r * c r), hsum]
    dsimp only [hk, Htilde, Hk, otherChannelMatrix, c₀, d]
    rw [subChannelMatrix_col_nearSubIdx, mul_comm (c (nearSubIdx k))]
    simp only [Matrix.submatrix_apply, id_eq, mul_comm]
  have hpk_eq : pk = c₀ • (Qk *ᵥ hk) := by
    rw [← hQk_pk, hpk_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hQk_Htilde, Matrix.zero_mulVec, add_zero]
  have hQk_her : Qkᴴ = Qk := (isHermitian_orthProjComplement Htilde).eq
  have hc₀_eq : star pk ⬝ᵥ pk = c₀ := by
    calc star pk ⬝ᵥ pk = c₀ * (star pk ⬝ᵥ (Qk *ᵥ hk)) := by
          nth_rw 2 [hpk_eq]; rw [dotProduct_smul, smul_eq_mul]
      _ = c₀ := by rw [← hQk_her, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hQk_pk,
          star_zfRawVector_dotProduct_nearChannel hrank, mul_one]
  have hprod_one : vecNorm pk ^ 2 * vecNorm (Qk *ᵥ hk) ^ 2 = 1 := by
    have h1 : (1 : ℂ) = star c₀ * (star (Qk *ᵥ hk) ⬝ᵥ (Qk *ᵥ hk)) := by
      calc (1 : ℂ) = star (c₀ • (Qk *ᵥ hk)) ⬝ᵥ hk := by
            rw [← hpk_eq, star_zfRawVector_dotProduct_nearChannel hrank]
        _ = star c₀ * (star (Qk *ᵥ hk) ⬝ᵥ (Qk *ᵥ hk)) := by
            rw [star_smul, smul_dotProduct, smul_eq_mul, Matrix.star_mulVec,
              ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              hQk_her, orthProjComplement_mul_self_of_rank_eq hrank]
    rw [← hc₀_eq, star_dotProduct_self_eq_vecNorm_sq, star_dotProduct_self_eq_vecNorm_sq,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] at h1
    exact (Complex.ofReal_inj.mp h1).symm
  rw [show star (zfCombiner H k) ⬝ᵥ hk = ((vecNorm pk)⁻¹ : ℂ) from by
      rw [zfCombiner_def, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
        map_inv₀, Complex.conj_ofReal, star_zfRawVector_dotProduct_nearChannel hrank, mul_one],
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg pk), inv_pow]
  exact inv_eq_of_mul_eq_one_right hprod_one

end ZFCombining

/-! ### 2. Received Signal, Target Response, IGI Cancellation, SINRs, and Rates -/

section SignalAndRates

/-- Target response matrix `Gᴴ = Q R_T^{1/2}` with `Q` i.i.d. `ℂN(0, 1)` and `R_T ≥ 0`. -/
def targetResponseConjTranspose {N M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ := Q * CFC.sqrt R_T

/-- Definitional unfolding of `targetResponseConjTranspose`. -/
theorem targetResponseConjTranspose_def {N M : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) : targetResponseConjTranspose R_T Q = Q * CFC.sqrt R_T := by rfl

/-- Uplink received signal matrix `Y ∈ ℂ^{N × L}` over `L` channel uses. -/
def receivedSignalMatrix {N M L K : ℕ} (α α' : Fin K → ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (xNear xEdge : Fin K → Fin L → ℂ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (Q : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (N_mat : Matrix (Fin N) (Fin L) ℂ) : Matrix (Fin N) (Fin L) ℂ :=
  (∑ k : Fin K, ((Real.sqrt (α k) : ℂ) • Matrix.of (fun n l ↦ nearChannel H k n * xNear k l) +
    (Real.sqrt (α' k) : ℂ) • Matrix.of (fun n l ↦ edgeChannel H k n * xEdge k l))) +
    targetResponseConjTranspose R_T Q * S + N_mat

/-- Definitional unfolding of `receivedSignalMatrix`. -/
theorem receivedSignalMatrix_def {N M L K : ℕ} (α α' : Fin K → ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (xNear xEdge : Fin K → Fin L → ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin N) (Fin L) ℂ) :
    receivedSignalMatrix α α' H xNear xEdge R_T Q S N_mat =
      (∑ k : Fin K, ((Real.sqrt (α k) : ℂ) • Matrix.of (fun n l ↦ nearChannel H k n * xNear k l) +
        (Real.sqrt (α' k) : ℂ) • Matrix.of (fun n l ↦ edgeChannel H k n * xEdge k l))) +
        targetResponseConjTranspose R_T Q * S + N_mat := by rfl

/-- Post-combining radar interference `r_{k,i} = w_kᴴ Gᴴ s_i` at group `k`, symbol `i`. -/
def radarInterference {N M L K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (k : Fin K) (i : Fin L) : ℂ :=
  star (zfCombiner H k) ⬝ᵥ fun n ↦ (targetResponseConjTranspose R_T Q * S) n i

/-- Definitional unfolding of `radarInterference`. -/
theorem radarInterference_def {N M L K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (k : Fin K) (i : Fin L) :
    radarInterference H R_T Q S k i =
      star (zfCombiner H k) ⬝ᵥ fun n ↦ (targetResponseConjTranspose R_T Q * S) n i := by rfl

/-- Post-combining additive noise `n_{k,i} = w_kᴴ n_i` at group `k`, symbol `i`. -/
def filteredNoise {N L K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (N_mat : Matrix (Fin N) (Fin L) ℂ) (k : Fin K) (i : Fin L) : ℂ :=
  star (zfCombiner H k) ⬝ᵥ fun n ↦ N_mat n i

/-- Definitional unfolding of `filteredNoise`. -/
theorem filteredNoise_def {N L K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (N_mat : Matrix (Fin N) (Fin L) ℂ) (k : Fin K) (i : Fin L) :
    filteredNoise H N_mat k i = star (zfCombiner H k) ⬝ᵥ fun n ↦ N_mat n i := by rfl

/-- Post-combining scalar observation `y_{k,i} = w_kᴴ y_i` at group `k`, symbol `i`. -/
def filteredStream {N L K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin K) (i : Fin L) : ℂ :=
  star (zfCombiner H k) ⬝ᵥ fun n ↦ Y n i

/-- Definitional unfolding of `filteredStream`. -/
theorem filteredStream_def {N L K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ)
    (Y : Matrix (Fin N) (Fin L) ℂ) (k : Fin K) (i : Fin L) :
    filteredStream H Y k i = star (zfCombiner H k) ⬝ᵥ fun n ↦ Y n i := by rfl

/-- Pre-cancellation data-stream expansion (eq. (2)): decomposes `y_{k,i}` into radar interference,
desired intra-group signal, inter-group interference over `j ≠ k`, and additive noise. -/
theorem filteredStream_preCancellation_eq {N M L K : ℕ} (α α' : Fin K → ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (xNear xEdge : Fin K → Fin L → ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin N) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) :
    filteredStream H (receivedSignalMatrix α α' H xNear xEdge R_T Q S N_mat) k i =
      radarInterference H R_T Q S k i +
        star (zfCombiner H k) ⬝ᵥ
          ((Real.sqrt (α k) : ℂ) • (xNear k i • nearChannel H k) +
            (Real.sqrt (α' k) : ℂ) • (xEdge k i • edgeChannel H k)) +
        (∑ j ∈ Finset.univ.erase k,
          star (zfCombiner H k) ⬝ᵥ
            ((Real.sqrt (α j) : ℂ) • (xNear j i • nearChannel H j) +
              (Real.sqrt (α' j) : ℂ) • (xEdge j i • edgeChannel H j))) +
        filteredNoise H N_mat k i := by
  rw [filteredStream_def, show (fun n : Fin N ↦
        receivedSignalMatrix α α' H xNear xEdge R_T Q S N_mat n i) =
      (∑ j : Fin K, ((Real.sqrt (α j) : ℂ) • (xNear j i • nearChannel H j) +
        (Real.sqrt (α' j) : ℂ) • (xEdge j i • edgeChannel H j))) +
      (fun n : Fin N ↦ (targetResponseConjTranspose R_T Q * S) n i) +
      (fun n : Fin N ↦ N_mat n i) from by
        ext n
        simp only [receivedSignalMatrix_def, Matrix.add_apply, Matrix.sum_apply, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; simp_rw [mul_left_comm]; ac_rfl,
    dotProduct_add, dotProduct_add, dotProduct_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    radarInterference_def, filteredNoise_def]
  ring

/-- Exact inter-group interference (IGI) cancellation when `H_k` has rank `2 * K - 1` (eq. (3)). -/
theorem filteredStream_eq_of_rank_eq {N M L K : ℕ} (α α' : Fin K → ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (xNear xEdge : Fin K → Fin L → ℂ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (Q : Matrix (Fin N) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (N_mat : Matrix (Fin N) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hrank : (subChannelMatrix H k).rank = 2 * K - 1) :
    filteredStream H (receivedSignalMatrix α α' H xNear xEdge R_T Q S N_mat) k i =
      star (zfCombiner H k) ⬝ᵥ
        ((Real.sqrt (α k) : ℂ) • (xNear k i • nearChannel H k) +
          (Real.sqrt (α' k) : ℂ) • (xEdge k i • edgeChannel H k)) +
        radarInterference H R_T Q S k i + filteredNoise H N_mat k i := by
  rw [filteredStream_preCancellation_eq, Finset.sum_eq_zero fun j hj ↦ by
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      star_zfCombiner_dotProduct_nearChannel_of_ne hrank hjk,
      star_zfCombiner_dotProduct_edgeChannel_of_ne hrank hjk]; simp]
  ring

/-- Effective squared channel gain `|w_kᴴ h_k|^2` of the `k`-th near user. -/
def nearGain {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : ℝ :=
  ‖star (zfCombiner H k) ⬝ᵥ nearChannel H k‖ ^ 2

/-- Definitional unfolding of `nearGain`. -/
theorem nearGain_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    nearGain H k = ‖star (zfCombiner H k) ⬝ᵥ nearChannel H k‖ ^ 2 := by rfl

/-- Nonnegativity of `nearGain H k`. -/
theorem nearGain_nonneg {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    0 ≤ nearGain H k := by rw [nearGain_def]; exact sq_nonneg _

/-- Effective squared channel gain `|w_kᴴ h_{k'}|^2` of the `k`-th cell-edge user. -/
def edgeGain {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) : ℝ :=
  ‖star (zfCombiner H k) ⬝ᵥ edgeChannel H k‖ ^ 2

/-- Definitional unfolding of `edgeGain`. -/
theorem edgeGain_def {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    edgeGain H k = ‖star (zfCombiner H k) ⬝ᵥ edgeChannel H k‖ ^ 2 := by rfl

/-- Nonnegativity of `edgeGain H k`. -/
theorem edgeGain_nonneg {N K : ℕ} (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    0 ≤ edgeGain H k := by rw [edgeGain_def]; exact sq_nonneg _

/-- Total interference-plus-noise variance `σ_i^2 = 1 + ‖s_iᴴ R_T s_i‖` at channel use `i`. -/
def sigmaSq {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (i : Fin L) : ℝ := 1 + ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖

/-- Definitional unfolding of `sigmaSq`. -/
theorem sigmaSq_def {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (i : Fin L) :
    sigmaSq R_T S i = 1 + ‖star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i))‖ := by rfl

/-- Lower bound `1 ≤ sigmaSq R_T S i` from unit additive noise variance. -/
theorem one_le_sigmaSq {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (i : Fin L) : 1 ≤ sigmaSq R_T S i := by
  rw [sigmaSq_def]; linarith [norm_nonneg (star (fun m ↦ S m i) ⬝ᵥ (R_T *ᵥ (fun m ↦ S m i)))]

/-- Strict positivity `0 < sigmaSq R_T S i`. -/
theorem sigmaSq_pos {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (i : Fin L) : 0 < sigmaSq R_T S i := lt_of_lt_of_le zero_lt_one (one_le_sigmaSq R_T S i)

/-- Effective per-symbol SNR `ρ_i = p_c / σ_i^2` at channel use `i`. -/
def effSNR {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (i : Fin L) : ℝ := pc / sigmaSq R_T S i

/-- Definitional unfolding of `effSNR`. -/
theorem effSNR_def {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (i : Fin L) : effSNR R_T S pc i = pc / sigmaSq R_T S i := by rfl

/-- SIC decoding SINR `γ_{k,i}` of the `k`-th near user (decoded first). -/
def sinrNear {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ := (α k * pc * nearGain H k) / (α' k * pc * edgeGain H k + sigmaSq R_T S i)

/-- Definitional unfolding of `sinrNear`. -/
theorem sinrNear_def {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : sinrNear α α' R_T S pc H k i =
      (α k * pc * nearGain H k) / (α' k * pc * edgeGain H k + sigmaSq R_T S i) := by rfl

/-- Post-SIC decoding SINR `γ_{k',i}` of the `k`-th cell-edge user. -/
def sinrEdge {N M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ := (α' k * pc * edgeGain H k) / sigmaSq R_T S i

/-- Definitional unfolding of `sinrEdge`. -/
theorem sinrEdge_def {N M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) :
    sinrEdge α' R_T S pc H k i = (α' k * pc * edgeGain H k) / sigmaSq R_T S i := by rfl

/-- Combined group SNR `(α_k |w_kᴴ h_k|^2 + α_{k'} |w_kᴴ h_{k'}|^2) / (p_c⁻¹ σ_i^2)`. -/
def sinrGroup {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ := (α k * nearGain H k + α' k * edgeGain H k) / (pc⁻¹ * sigmaSq R_T S i)

/-- Definitional unfolding of `sinrGroup`. -/
theorem sinrGroup_def {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : sinrGroup α α' R_T S pc H k i =
      (α k * nearGain H k + α' k * edgeGain H k) / (pc⁻¹ * sigmaSq R_T S i) := by rfl

/-- Achievable rate `R_{k,i} = log₂(1 + γ_{k,i})` of the `k`-th near user at symbol `i`. -/
def rateNear {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ := Real.logb 2 (1 + sinrNear α α' R_T S pc H k i)

/-- Definitional unfolding of `rateNear`. -/
theorem rateNear_def {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : rateNear α α' R_T S pc H k i =
      Real.logb 2 (1 + sinrNear α α' R_T S pc H k i) := by rfl

/-- Achievable rate `R_{k',i} = log₂(1 + γ_{k',i})` of the `k`-th cell-edge user at symbol `i`. -/
def rateEdge {N M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ := Real.logb 2 (1 + sinrEdge α' R_T S pc H k i)

/-- Definitional unfolding of `rateEdge`. -/
theorem rateEdge_def {N M L K : ℕ} (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) :
    rateEdge α' R_T S pc H k i = Real.logb 2 (1 + sinrEdge α' R_T S pc H k i) := by rfl

/-- Group sum rate `log₂(1 + sinrGroup ...)` of the `k`-th NOMA user pair at symbol `i`. -/
def rateGroup {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ := Real.logb 2 (1 + sinrGroup α α' R_T S pc H k i)

/-- Definitional unfolding of `rateGroup`. -/
theorem rateGroup_def {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : rateGroup α α' R_T S pc H k i =
      Real.logb 2 (1 + sinrGroup α α' R_T S pc H k i) := by rfl

/-- SIC SINR telescoping identity `(1 + γ_{k,i}) * (1 + γ_{k',i}) = 1 + sinrGroup`. -/
theorem one_add_sinrGroup_eq_mul {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) (i : Fin L)
    (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    (1 + sinrNear α α' R_T S pc H k i) * (1 + sinrEdge α' R_T S pc H k i) =
      1 + sinrGroup α α' R_T S pc H k i := by
  rcases eq_or_lt_of_le hpc with rfl | hpc_pos
  · simp [sinrNear_def, sinrEdge_def, sinrGroup_def]
  · have hσ : 0 < sigmaSq R_T S i := sigmaSq_pos R_T S i
    have hden : 0 < α' k * pc * edgeGain H k + sigmaSq R_T S i := by
      linarith [mul_nonneg (mul_nonneg hα' hpc_pos.le) (edgeGain_nonneg H k)]
    have hinv_σ : pc⁻¹ * sigmaSq R_T S i ≠ 0 := mul_ne_zero (inv_ne_zero hpc_pos.ne') hσ.ne'
    rw [sinrNear_def, sinrEdge_def, sinrGroup_def, one_add_div hden.ne', one_add_div hσ.ne',
      one_add_div hinv_σ, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden.ne' hσ.ne') hinv_σ]
    have h1 : (α' k * pc * edgeGain H k + sigmaSq R_T S i + α k * pc * nearGain H k) *
        (pc⁻¹ * sigmaSq R_T S i) =
        (pc⁻¹ * sigmaSq R_T S i + (α k * nearGain H k + α' k * edgeGain H k)) *
          sigmaSq R_T S i := by
      calc _ = ((α' k * edgeGain H k + α k * nearGain H k) * (pc * pc⁻¹) +
                pc⁻¹ * sigmaSq R_T S i) * sigmaSq R_T S i := by ring
        _ = _ := by rw [mul_inv_cancel₀ hpc_pos.ne', mul_one]; ring
    calc _ = ((α' k * pc * edgeGain H k + sigmaSq R_T S i + α k * pc * nearGain H k) *
              (pc⁻¹ * sigmaSq R_T S i)) * (sigmaSq R_T S i + α' k * pc * edgeGain H k) := by ring
      _ = _ := by rw [h1]; ring

/-- NOMA group sum-rate identity `rateGroup = rateNear + rateEdge`. -/
theorem rateGroup_eq_rateNear_add_rateEdge {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    rateGroup α α' R_T S pc H k i = rateNear α α' R_T S pc H k i + rateEdge α' R_T S pc H k i := by
  have hσ := (sigmaSq_pos R_T S i).le
  have hnear_nn : 0 ≤ sinrNear α α' R_T S pc H k i := div_nonneg
    (mul_nonneg (mul_nonneg hα hpc) (nearGain_nonneg H k))
    (add_nonneg (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg H k)) hσ)
  have hedge_nn : 0 ≤ sinrEdge α' R_T S pc H k i :=
    div_nonneg (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg H k)) hσ
  rw [rateGroup_def, rateNear_def, rateEdge_def,
    ← one_add_sinrGroup_eq_mul α α' R_T S pc H k i hα' hpc,
    Real.logb_mul (by linarith) (by linarith)]

/-- Antenna excess parameter `N_K = N - 2 * K + 1`. -/
def antennaExcess (N K : ℕ) : ℕ := N - 2 * K + 1

/-- Definitional unfolding of `antennaExcess`. -/
theorem antennaExcess_def (N K : ℕ) : antennaExcess N K = N - 2 * K + 1 := by rfl

/-- Shifted antenna excess parameter `N̄_K = N - 2 * K + 2`, the Gamma shape parameter of
`nearGain`. -/
def antennaExcessSucc (N K : ℕ) : ℕ := N - 2 * K + 2

/-- Definitional unfolding of `antennaExcessSucc`. -/
theorem antennaExcessSucc_def (N K : ℕ) : antennaExcessSucc N K = N - 2 * K + 2 := by rfl

/-- Relation `antennaExcessSucc N K = antennaExcess N K + 1`. -/
theorem antennaExcessSucc_eq_antennaExcess_add_one (N K : ℕ) :
    antennaExcessSucc N K = antennaExcess N K + 1 := by
  rw [antennaExcessSucc_def, antennaExcess_def]

end SignalAndRates

end Papers.arxiv_2201_01422

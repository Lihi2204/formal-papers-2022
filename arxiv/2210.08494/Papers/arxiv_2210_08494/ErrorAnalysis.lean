module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Brand New
   K-FACs: Speeding up K-FAC with Online Decomposition Updates", arXiv:2210.08494 (v1),
   https://arxiv.org/abs/2210.08494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08494.Processes
public import PaperLib.Analysis.Matrix.MirskyOptimality
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order

/-!
# Error Analysis: Approximate K-Factor Inverse Updates

Formalizes Section 4.1 of Constantin Octavian Puiu's *Brand New K-FACs: Speeding up K-FAC with
Online Decomposition Updates* (`B_KFAC_arxiv_V2.tex`, lines 519–575):

1. **Proposition 4.1 (`prop5_1_general_err_form`, `err_with_no_update_performed`,
   `err_with_B_update_performed`)**: exponential-average decomposition of the EA K-factor error
   `eaKFactorRec Mseq ρ k - M~_k` after an initial rank-`r` SVD approximation at `k = 0`, both for
   performing no further updates (`noUpdateProcess`, `noUpdateErr`, `prop_4_1_no_update`) and for
   performing Brand updates at every subsequent step (`bUpdateErr`, `prop_4_1_b_update`).
2. **Proposition 4.2 (`eqn_1_to_prove_in_prop_4_2`, `eqn_2_to_prove_in_prop_4_2`)**:
   - Universal Frobenius upper bound `‖noUpdateErr Mseq ρ r j‖ ≤ √(‖M_j M_jᵀ‖^2 + ‖R_0‖^2)`
     (`prop_4_2_no_update_le`), exact attainment under orthogonality `(M_j)ᵀ * R_0 = 0`
     (`prop_4_2_no_update_eq_of_orth`), and worst-case sequence existence whenever `1 ≤ nBS` and
     `r + nBS ≤ d` (`prop_4_2_exists_worst_case_no_update`).
   - Uniform per-step Brand-update error bound `‖bUpdateErr Mseq ρ r k j‖ ≤ ‖M_j M_jᵀ‖`
     for `1 ≤ j < k` via Mirsky optimality in Frobenius norm, together with
     `bUpdateErr Mseq ρ r k k = 0` (`prop_4_2_b_update_bound`).
3. **Overall Error Bound (`eq. 573`) & Worst-Case Comparison**:
   - General triangle-inequality bound (`ea_error_norm_triangle_bound`), overall B-update bound
     (`b_update_overall_bound`), overall no-update bound (`no_update_overall_bound`), and strict
     worst-case superiority of B-updates over no updates (`b_update_strictly_better_worst_case`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_08494

open Matrix

/-! ### 1. Proposition 4.1: Error Expansions for No-Update and B-Update -/

section Proposition4_1

/-- K-factor approximation obtained by performing a rank-`r` SVD update `rProcess Mseq ρ r 0` at
`k = 0` and no updates thereafter. -/
noncomputable def noUpdateProcess {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r _ : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  rProcess Mseq ρ r 0

/-- Unfolding lemma for `noUpdateProcess`. -/
theorem noUpdateProcess_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) :
    noUpdateProcess Mseq ρ r = fun _ ↦ rProcess Mseq ρ r 0 := by
  rfl

/-- Evaluation lemma for `noUpdateProcess`. -/
@[simp, grind =]
theorem noUpdateProcess_apply {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    noUpdateProcess Mseq ρ r k = rProcess Mseq ρ r 0 := by
  rfl

/-- Per-step error term `E_j = M_j M_jᵀ - M~_{R; 0, r}` when performing an initial SVD update at
`k = 0` and no updates thereafter (`err_with_no_update_performed`). -/
noncomputable def noUpdateErr {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r j : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Mseq j * (Mseq j)ᵀ - rProcess Mseq ρ r 0

/-- Unfolding lemma for `noUpdateErr`. -/
theorem noUpdateErr_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r j : ℕ) :
    noUpdateErr Mseq ρ r j = Mseq j * (Mseq j)ᵀ - rProcess Mseq ρ r 0 := by
  rfl

/-- **Proposition 4.1 (No-update case)**: `noUpdateErr Mseq ρ r 0 = M_0 - M~_{R; 0, r}`, and for
all `k : ℕ`, `M_k - noUpdateProcess Mseq ρ r k = ∑ i ∈ Finset.range (k + 1), κ(i) ρ^{k-i} E_i`. -/
theorem prop_4_1_no_update {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) :
    noUpdateErr Mseq ρ r 0 = eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0 ∧
    ∀ k : ℕ, eaKFactorRec Mseq ρ k - noUpdateProcess Mseq ρ r k =
      ∑ i ∈ Finset.range (k + 1), (eaWeight ρ i * ρ ^ (k - i)) • noUpdateErr Mseq ρ r i := by
  refine ⟨by rw [noUpdateErr_def, eaKFactorRec_zero], fun k ↦ ?_⟩
  rw [← eaKFactorClosed_eq_eaKFactorRec, eaKFactorClosed_def, noUpdateProcess_apply]
  have hR : rProcess Mseq ρ r 0 =
      ∑ i ∈ Finset.range (k + 1), (eaWeight ρ i * ρ ^ (k - i)) • rProcess Mseq ρ r 0 := by
    rw [← Finset.sum_smul, sum_eaWeight_mul_pow_eq_one ρ k, one_smul]
  conv_lhs => rhs; rw [hR]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [noUpdateErr_def, smul_sub, smul_smul]

/-- Per-step error term `E_i` at horizon `k` when performing an initial SVD update at `k = 0` and
B-updates thereafter: `E_0 = M_0 - M~_{R; 0, r}`, `E_i = (1 - ρ)⁻¹ (M~_{B, i} - B_i)` for
`1 ≤ i < k`, and `E_k = 0` (`err_with_B_update_performed`). -/
noncomputable def bUpdateErr {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k i : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if i = 0 then eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0
  else if i < k then (1 - ρ)⁻¹ • (bTildeProcess Mseq ρ r i - bTruncProcess Mseq ρ r i)
  else 0

/-- Unfolding lemma for `bUpdateErr`. -/
theorem bUpdateErr_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k i : ℕ) :
    bUpdateErr Mseq ρ r k i =
      if i = 0 then eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0
      else if i < k then (1 - ρ)⁻¹ • (bTildeProcess Mseq ρ r i - bTruncProcess Mseq ρ r i)
      else 0 := by
  rfl

/-- Base-step (`i = 0`) value of `bUpdateErr`. -/
@[simp, grind =]
theorem bUpdateErr_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    bUpdateErr Mseq ρ r k 0 = eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0 := by
  simp [bUpdateErr_def]

/-- Intermediate-step (`1 ≤ i < k`) value of `bUpdateErr`. -/
@[simp, grind =]
theorem bUpdateErr_lt {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k i : ℕ) (hi : 1 ≤ i) (hik : i < k) :
    bUpdateErr Mseq ρ r k i =
      (1 - ρ)⁻¹ • (bTildeProcess Mseq ρ r i - bTruncProcess Mseq ρ r i) := by
  have hi0 : i ≠ 0 := by omega
  simp [bUpdateErr_def, hi0, hik]

/-- Terminal and tail (`1 ≤ i`, `k ≤ i`) vanishing of `bUpdateErr`. -/
@[simp, grind =]
theorem bUpdateErr_ge {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k i : ℕ) (hi : 1 ≤ i) (hki : k ≤ i) :
    bUpdateErr Mseq ρ r k i = 0 := by
  have hi0 : i ≠ 0 := by omega
  have hnot : ¬ i < k := not_lt.mpr hki
  simp [bUpdateErr_def, hi0, hnot]

/- Note on source notation: in Proposition 4.1 (line 538 of `B_KFAC_arxiv_V2.tex`),
`\tilde{\mathcal{M}}_j` is a minor typographical slip for `\tilde{\mathcal{M}}_i`, as
confirmed by line 547. -/

/-- **Proposition 4.1 (B-update case)**: for `1 ≤ k` and `ρ ≠ 1`,
`M_k - M~_{B, k} = ∑ i ∈ Finset.range (k + 1), κ(i) ρ^{k-i} E_i` where `E = bUpdateErr Mseq ρ r k`,
`E_k = 0`, and `E_i = (1 - ρ)⁻¹ • (M~_{B, i} - B_i)` for `1 ≤ i < k`. -/
theorem prop_4_1_b_update {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 1) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k =
      ∑ i ∈ Finset.range (k + 1), (eaWeight ρ i * ρ ^ (k - i)) • bUpdateErr Mseq ρ r k i ∧
    bUpdateErr Mseq ρ r k k = 0 ∧
    ∀ i : ℕ, 1 ≤ i → i < k →
      bUpdateErr Mseq ρ r k i =
        (1 - ρ)⁻¹ • (bTildeProcess Mseq ρ r i - bTruncProcess Mseq ρ r i) := by
  refine ⟨?_, bUpdateErr_ge Mseq ρ r k k hk le_rfl,
    fun i hi hik ↦ bUpdateErr_lt Mseq ρ r k i hi hik⟩
  have hpure := prop_3_2_pure_err Mseq ρ r 0 k hk
  simp only [Nat.zero_add] at hpure
  have hb0 : bTruncProcess Mseq ρ r 0 = rProcess Mseq ρ r 0 := by
    rw [bTruncProcess_zero, rProcess_def, eaKFactorRec_zero]
  rw [hpure, hb0]
  rw [Finset.sum_range_succ, bUpdateErr_ge Mseq ρ r k k hk le_rfl, smul_zero, add_zero]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
  rw [Nat.sub_zero, eaWeight_zero, one_mul, bUpdateErr_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hik : i < k := (Finset.mem_Ico.mp hi).2
  have hea : eaWeight ρ i = 1 - ρ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact eaWeight_succ ρ m
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [bUpdateErr_lt Mseq ρ r k i hi1 hik, hea, smul_smul]
  congr 1
  symm
  calc
    (1 - ρ) * ρ ^ (k - i) * (1 - ρ)⁻¹
        = (1 - ρ) * (1 - ρ)⁻¹ * ρ ^ (k - i) := by ring
    _ = ρ ^ (k - i) := by rw [mul_inv_cancel₀ h1ρ, one_mul]

end Proposition4_1

/-! ### 2. Proposition 4.2: Per-Step Error Bounds and Worst-Case Attainment -/

section Proposition4_2

open scoped Matrix.Norms.Frobenius

private lemma mul_transpose_self_posSemidef {d nBS : ℕ} (A : Matrix (Fin d) (Fin nBS) ℝ) :
    (A * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

private lemma rProcess_zero_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) : (rProcess Mseq ρ r 0).PosSemidef := by
  rw [rProcess_def, eaKFactorRec_zero]
  exact Matrix.posSemidef_symmPosSemidefTruncSVD (mul_transpose_self_posSemidef (Mseq 0)) r

private lemma trace_transpose_mul_nonneg_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Aᵀ * B).trace := by
  let D := Matrix.canonicalThinSVD B
  have hD : D.IsOrderedThinSVD B := Matrix.isOrderedThinSVD_canonicalThinSVD B
  have hB_eq : D.U * Matrix.diagonal D.s * D.Uᵀ = B :=
    hB.mul_diagonal_mul_transpose_eq hD.1
  rw [← hB_eq, show Aᵀ * (D.U * Matrix.diagonal D.s * D.Uᵀ) =
      (Aᵀ * D.U) * (Matrix.diagonal D.s * D.Uᵀ) from by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  rw [show Matrix.diagonal D.s * D.Uᵀ * (Aᵀ * D.U) =
      Matrix.diagonal D.s * (D.Uᵀ * Aᵀ * D.U) from by simp only [Matrix.mul_assoc],
    Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD.1.2.2.1 i) ?_
  have hquad : (D.Uᵀ * Aᵀ * D.U) i i =
      star (fun j ↦ D.U j i) ⬝ᵥ (A *ᵥ fun j ↦ D.U j i) := by
    have hAt : Aᵀ = A := hA.isHermitian
    rw [hAt, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hquad]
  exact hA.dotProduct_mulVec_nonneg (fun j ↦ D.U j i)

private lemma frobenius_norm_sub_sq_eq_trace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (Aᵀ * B).trace := by
  have hinner : inner ℝ A B = (Aᵀ * B).trace := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [norm_sub_sq_real, hinner]
  ring

private lemma mul_transpose_self_ne_zero_of_ne_zero {d nBS : ℕ}
    {A : Matrix (Fin d) (Fin nBS) ℝ} (hA : A ≠ 0) : A * Aᵀ ≠ 0 := by
  intro hzero
  apply hA
  ext i t
  have hdiag : (A * Aᵀ) i i = 0 := by rw [hzero, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply, ← sq] at hdiag
  have hsq : (A i t) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg (A i s)).mp hdiag t (Finset.mem_univ t)
  exact sq_eq_zero_iff.mp hsq

/-- **Proposition 4.2 (Universal no-update upper bound)**: for all `Mseq`, `ρ : ℝ`, `r j : ℕ`,
`‖noUpdateErr Mseq ρ r j‖ ≤ √(‖M_j M_jᵀ‖^2 + ‖M~_{R; 0, r}‖^2)`. -/
theorem prop_4_2_no_update_le {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r j : ℕ) :
    ‖noUpdateErr Mseq ρ r j‖ ≤
      Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
  rw [noUpdateErr_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [frobenius_norm_sub_sq_eq_trace]
  have htr : 0 ≤ ((Mseq j * (Mseq j)ᵀ)ᵀ * rProcess Mseq ρ r 0).trace :=
    trace_transpose_mul_nonneg_of_posSemidef (mul_transpose_self_posSemidef (Mseq j))
      (rProcess_zero_posSemidef Mseq ρ r)
  linarith

/-- **Proposition 4.2 (Exact attainment under orthogonality)**: whenever
`(Mseq j)ᵀ * rProcess Mseq ρ r 0 = 0`, the no-update Frobenius error equals
`√(‖M_j M_jᵀ‖^2 + ‖M~_{R; 0, r}‖^2)`. -/
theorem prop_4_2_no_update_eq_of_orth {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r j : ℕ) (horth : (Mseq j)ᵀ * rProcess Mseq ρ r 0 = 0) :
    ‖noUpdateErr Mseq ρ r j‖ =
      Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
  rw [noUpdateErr_def]
  have hprod : (Mseq j * (Mseq j)ᵀ)ᵀ * rProcess Mseq ρ r 0 = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, horth,
      Matrix.mul_zero]
  have hsq : ‖Mseq j * (Mseq j)ᵀ - rProcess Mseq ρ r 0‖ ^ 2 =
      ‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2 := by
    rw [frobenius_norm_sub_sq_eq_trace, hprod, Matrix.trace_zero]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Non-triviality of `rProcess Mseq ρ r 0`**: when `1 ≤ r` and `Mseq 0 ≠ 0`, the rank-`r`
initial SVD approximation `rProcess Mseq ρ r 0` is nonzero. -/
theorem rProcess_zero_ne_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) {r : ℕ} (hr : 1 ≤ r) (hM0 : Mseq 0 ≠ 0) :
    rProcess Mseq ρ r 0 ≠ 0 := by
  have hd : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    apply hM0
    ext i
    exact Fin.elim0 i
  let M0 := Mseq 0 * (Mseq 0)ᵀ
  have hM0_ne : M0 ≠ 0 := mul_transpose_self_ne_zero_of_ne_zero hM0
  let D := Matrix.canonicalThinSVD M0
  have hD : D.IsOrderedThinSVD M0 := Matrix.isOrderedThinSVD_canonicalThinSVD M0
  have hmin_pos : 0 < min d d := by omega
  let i0 : Fin (min d d) := ⟨0, hmin_pos⟩
  have hs0_pos : 0 < D.s i0 := by
    rcases lt_or_ge 0 (D.s i0) with hpos | hle
    · exact hpos
    · have hs0 : D.s i0 = 0 := le_antisymm hle (hD.1.2.2.1 i0)
      have hall : ∀ t : Fin (min d d), D.s t = 0 := fun t ↦ by
        have hanti : D.s t ≤ D.s i0 := hD.2 (Nat.zero_le t.1)
        linarith [hD.1.2.2.1 t]
      have hzero : M0 = 0 := by
        rw [hD.1.2.2.2, Matrix.CompactSVD.eval_def]
        have hdiag : Matrix.diagonal D.s = 0 := by
          ext a b; by_cases hab : a = b <;> simp [hab, hall]
        rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
      exact absurd hzero hM0_ne
  let hle : min r (min d d) ≤ min d d := min_le_right r (min d d)
  let Ur : Matrix (Fin d) (Fin (min r (min d d))) ℝ :=
    D.U.submatrix id (Fin.castLE hle)
  have hUr_orth : Urᵀ * Ur = 1 := by
    have hUgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
    ext a b
    have hent := congrFun (congrFun hUgram (Fin.castLE hle a)) (Fin.castLE hle b)
    simpa only [Ur, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hle).eq_iff] using hent
  have hrmin : 1 ≤ min r (min d d) := by omega
  let j0 : Fin (min r (min d d)) := ⟨0, hrmin⟩
  have hproj : rProcess Mseq ρ r 0 = Ur * Urᵀ * M0 * Ur * Urᵀ := by
    rw [rProcess_def, eaKFactorRec_zero, Matrix.symmPosSemidefTruncSVD_def, Matrix.projCompress_def]
  intro hR0
  have hcomp : Urᵀ * rProcess Mseq ρ r 0 * Ur = 0 := by
    rw [hR0, Matrix.mul_zero, Matrix.zero_mul]
  have hcomp_eq : Urᵀ * rProcess Mseq ρ r 0 * Ur = Urᵀ * M0 * Ur := by
    rw [hproj]
    calc
      Urᵀ * (Ur * Urᵀ * M0 * Ur * Urᵀ) * Ur
          = (Urᵀ * Ur) * (Urᵀ * M0 * Ur) * (Urᵀ * Ur) := by simp only [Matrix.mul_assoc]
      _ = Urᵀ * M0 * Ur := by rw [hUr_orth, Matrix.one_mul, Matrix.mul_one]
  have hentry : (Urᵀ * M0 * Ur) j0 j0 = D.s i0 := by
    have hM0_sym : M0 = D.U * Matrix.diagonal D.s * D.Uᵀ :=
      ((mul_transpose_self_posSemidef (Mseq 0)).mul_diagonal_mul_transpose_eq hD.1).symm
    rw [hM0_sym]
    have hUgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
    have hUL : Urᵀ * D.U * Matrix.diagonal D.s * (D.Uᵀ * Ur) =
        Urᵀ * (D.U * Matrix.diagonal D.s * D.Uᵀ) * Ur := by
      simp only [Matrix.mul_assoc]
    rw [← hUL]
    have hL : ∀ x : Fin (min d d), (Urᵀ * D.U) j0 x =
        if Fin.castLE hle j0 = x then 1 else 0 := fun x ↦ by
      have hent := congrFun (congrFun hUgram (Fin.castLE hle j0)) x
      simpa only [Ur, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply] using hent
    have hR : ∀ x : Fin (min d d), (D.Uᵀ * Ur) x j0 =
        if x = Fin.castLE hle j0 then 1 else 0 := fun x ↦ by
      have hent := congrFun (congrFun hUgram x) (Fin.castLE hle j0)
      simpa only [Ur, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply] using hent
    rw [Matrix.mul_apply]
    have hcast : Fin.castLE hle j0 = i0 := Fin.ext rfl
    simp only [Matrix.mul_apply, hL, hR, hcast]
    simp
  rw [hcomp_eq] at hcomp
  have hzero : D.s i0 = 0 := by
    have h0 := congrFun (congrFun hcomp j0) j0
    simpa [hentry] using h0
  linarith

/-- **Proposition 4.2 (Worst-case no-update attainment)**: for any dimensions `d, nBS, r` with
`1 ≤ nBS` and `r + nBS ≤ d`, any `ρ : ℝ`, and any initial factor `M₀ : Matrix (Fin d) (Fin nBS) ℝ`,
there exists a sequence `Mseq` with `Mseq 0 = M₀` such that for every `j ≥ 1`, `Mseq j ≠ 0`,
`(Mseq j)ᵀ * rProcess Mseq ρ r 0 = 0`, and
`‖noUpdateErr Mseq ρ r j‖ = √(‖M_j M_jᵀ‖^2 + ‖M~_{R; 0, r}‖^2)`. -/
theorem prop_4_2_exists_worst_case_no_update {d nBS r : ℕ}
    (hn : 1 ≤ nBS) (hrn : r + nBS ≤ d) (ρ : ℝ) (M₀ : Matrix (Fin d) (Fin nBS) ℝ) :
    ∃ Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ,
      Mseq 0 = M₀ ∧
      ∀ j : ℕ, 1 ≤ j →
        Mseq j ≠ 0 ∧
        (Mseq j)ᵀ * rProcess Mseq ρ r 0 = 0 ∧
        ‖noUpdateErr Mseq ρ r j‖ =
          Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
  let M0 := M₀ * M₀ᵀ
  let D := Matrix.canonicalThinSVD M0
  have hD : D.IsOrderedThinSVD M0 := Matrix.isOrderedThinSVD_canonicalThinSVD M0
  let hle : min r (min d d) ≤ min d d := min_le_right r (min d d)
  let Ur : Matrix (Fin d) (Fin (min r (min d d))) ℝ :=
    D.U.submatrix id (Fin.castLE hle)
  have hUr_orth : Ur.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hUgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
    ext a b
    have hent := congrFun (congrFun hUgram (Fin.castLE hle a)) (Fin.castLE hle b)
    simpa only [Ur, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hle).eq_iff] using hent
  obtain ⟨Uperp, hUp_orth, hUr_Up, _⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hUr_orth
  have hn_le : nBS ≤ Fintype.card (Fin d) - Fintype.card (Fin (min r (min d d))) := by
    simp only [Fintype.card_fin]
    omega
  let M_orth : Matrix (Fin d) (Fin nBS) ℝ :=
    Uperp.submatrix id (fun t : Fin nBS ↦ ⟨t.1, lt_of_lt_of_le t.2 hn_le⟩)
  have hM_orth_ne : M_orth ≠ 0 := by
    intro hzero
    let t0 : Fin nBS := ⟨0, hn⟩
    let c0 : Fin (Fintype.card (Fin d) - Fintype.card (Fin (min r (min d d)))) :=
      ⟨0, lt_of_lt_of_le hn hn_le⟩
    have hdiag : (M_orthᵀ * M_orth) t0 t0 = 0 := by
      rw [hzero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_apply]
    have h1 : (M_orthᵀ * M_orth) t0 t0 = (Uperpᵀ * Uperp) c0 c0 := by
      simp only [M_orth, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rfl
    have hUp_gram : (Uperpᵀ * Uperp) c0 c0 = 1 := by
      rw [Matrix.isOrthonormalCols_iff.mp hUp_orth, Matrix.one_apply_eq]
    linarith
  have hUr_M : Urᵀ * M_orth = 0 := by
    ext a b
    have hent : (Urᵀ * Uperp) a ⟨b.1, lt_of_lt_of_le b.2 hn_le⟩ = 0 := by
      rw [hUr_Up, Matrix.zero_apply]
    simpa only [M_orth, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.zero_apply] using hent
  have hM_Ur : M_orthᵀ * Ur = 0 := by
    have hT := congrArg Matrix.transpose hUr_M
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using hT
  let Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ := fun j ↦ if j = 0 then M₀ else M_orth
  refine ⟨Mseq, rfl, fun j hj ↦ ?_⟩
  have hj0 : j ≠ 0 := by omega
  have hMj : Mseq j = M_orth := ite_eq_right_iff.mpr fun h ↦ absurd h hj0
  have hR0 : rProcess Mseq ρ r 0 = Ur * Urᵀ * M0 * Ur * Urᵀ := by
    rw [rProcess_def, eaKFactorRec_zero, show Mseq 0 = M₀ from rfl,
      Matrix.symmPosSemidefTruncSVD_def, Matrix.projCompress_def]
  have horth : (Mseq j)ᵀ * rProcess Mseq ρ r 0 = 0 := by
    rw [hMj, hR0]
    calc
      M_orthᵀ * (Ur * Urᵀ * M0 * Ur * Urᵀ)
          = (M_orthᵀ * Ur) * (Urᵀ * M0 * Ur * Urᵀ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hM_Ur, Matrix.zero_mul]
  exact ⟨hMj ▸ hM_orth_ne, horth, prop_4_2_no_update_eq_of_orth Mseq ρ r j horth⟩

/-- Finite-horizon `{1, ..., k}` formulation of `prop_4_2_exists_worst_case_no_update`
matching eq. `(eqn_1_to_prove_in_prop_4_2)`. -/
theorem prop_4_2_exists_worst_case_no_update_Icc {d nBS r k : ℕ}
    (hn : 1 ≤ nBS) (hrn : r + nBS ≤ d) (ρ : ℝ) (M₀ : Matrix (Fin d) (Fin nBS) ℝ) :
    ∃ Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ,
      Mseq 0 = M₀ ∧
      ∀ j ∈ Finset.Icc 1 k,
        Mseq j ≠ 0 ∧
        (Mseq j)ᵀ * rProcess Mseq ρ r 0 = 0 ∧
        ‖noUpdateErr Mseq ρ r j‖ =
          Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
  obtain ⟨Mseq, h0, hseq⟩ := prop_4_2_exists_worst_case_no_update hn hrn ρ M₀
  exact ⟨Mseq, h0, fun j hj ↦ hseq j (Finset.mem_Icc.mp hj).1⟩

private lemma rank_smul_le_rank {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

/-- **Proposition 4.2 (B-update error bound)**: for `0 ≤ ρ < 1` and `1 ≤ k`, every intermediate
B-update error term (`1 ≤ j < k`) satisfies `‖bUpdateErr Mseq ρ r k j‖ ≤ ‖M_j M_jᵀ‖`, and the
terminal error term vanishes (`bUpdateErr Mseq ρ r k k = 0`). -/
theorem prop_4_2_b_update_bound {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∀ j : ℕ, 1 ≤ j → j < k → ‖bUpdateErr Mseq ρ r k j‖ ≤ ‖Mseq j * (Mseq j)ᵀ‖) ∧
    bUpdateErr Mseq ρ r k k = 0 := by
  refine ⟨fun j hj1 hjk ↦ ?_, bUpdateErr_ge Mseq ρ r k k hk le_rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [bUpdateErr_lt Mseq ρ r k (m + 1) hj1 hjk]
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1ρ_pos.le)]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let NF := TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hF : ∀ A : Matrix (Fin d) (Fin d) ℝ, ‖A‖ = NF (toEuclideanLin A) := fun A ↦ by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hpsd : (bTildeProcess Mseq ρ r (m + 1)).PosSemidef :=
    bTildeProcess_posSemidef Mseq hρ0 hρ1.le r (m + 1)
  have hrank : (ρ • bTruncProcess Mseq ρ r m).rank ≤ r :=
    (rank_smul_le_rank ρ _).trans (rank_bTruncProcess_le Mseq ρ r m)
  have hmirsky :
      ‖bTildeProcess Mseq ρ r (m + 1) - bTruncProcess Mseq ρ r (m + 1)‖ ≤
        ‖bTildeProcess Mseq ρ r (m + 1) - ρ • bTruncProcess Mseq ρ r m‖ := by
    rw [hF, hF, bTruncProcess_succ]
    exact Matrix.mirsky_symmPosSemidefTruncSVD hpsd hrank NF
  have hdiff :
      bTildeProcess Mseq ρ r (m + 1) - ρ • bTruncProcess Mseq ρ r m =
        (1 - ρ) • (Mseq (m + 1) * (Mseq (m + 1))ᵀ) := by
    rw [bTildeProcess_succ, add_sub_cancel_left]
  rw [hdiff, norm_smul, Real.norm_of_nonneg h1ρ_pos.le] at hmirsky
  calc
    (1 - ρ)⁻¹ * ‖bTildeProcess Mseq ρ r (m + 1) - bTruncProcess Mseq ρ r (m + 1)‖
        ≤ (1 - ρ)⁻¹ * ((1 - ρ) * ‖Mseq (m + 1) * (Mseq (m + 1))ᵀ‖) :=
          mul_le_mul_of_nonneg_left hmirsky (inv_nonneg.mpr h1ρ_pos.le)
    _ = ‖Mseq (m + 1) * (Mseq (m + 1))ᵀ‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ h1ρ_pos.ne', one_mul]

end Proposition4_2

/-! ### 3. Overall Error Bound (`eq. 573`) and Worst-Case Comparison -/

section OverallError

open scoped Matrix.Norms.Frobenius

/-- **Overall EA K-factor error triangle-inequality bound (`eq. 573`)**: whenever
`M - Mtilde = ∑ i ∈ Finset.range (k + 1), (eaWeight ρ i * ρ ^ (k - i)) • E i` and `0 ≤ ρ ≤ 1`,
`‖M - Mtilde‖ ≤ ρ ^ k * ‖E 0‖ + (1 - ρ) * ∑ j ∈ Finset.Ico 1 (k + 1), ρ ^ (k - j) * ‖E j‖`. -/
theorem ea_error_norm_triangle_bound {d : ℕ}
    (M Mtilde : Matrix (Fin d) (Fin d) ℝ) (E : ℕ → Matrix (Fin d) (Fin d) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ)
    (hdecomp : M - Mtilde =
      ∑ i ∈ Finset.range (k + 1), (eaWeight ρ i * ρ ^ (k - i)) • E i) :
    ‖M - Mtilde‖ ≤
      ρ ^ k * ‖E 0‖ +
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 (k + 1), ρ ^ (k - j) * ‖E j‖ := by
  rw [hdecomp]
  refine (norm_sum_le _ _).trans_eq ?_
  have hterm :
      ∑ i ∈ Finset.range (k + 1), ‖(eaWeight ρ i * ρ ^ (k - i)) • E i‖ =
        ∑ i ∈ Finset.range (k + 1), eaWeight ρ i * ρ ^ (k - i) * ‖E i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw : 0 ≤ eaWeight ρ i := by
      rw [eaWeight_def]
      split_ifs
      · exact zero_le_one
      · exact sub_nonneg.mpr hρ1
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hw (pow_nonneg hρ0 _))]
  rw [hterm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  rw [Nat.sub_zero, eaWeight_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hea : eaWeight ρ j = 1 - ρ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact eaWeight_succ ρ m
  rw [hea, mul_assoc]

/-- **Overall B-update error bound (`eq. 573` + Proposition 4.2)**: for `0 ≤ ρ < 1` and `1 ≤ k`,
`‖M_k - M~_{B, k}‖ ≤ ρ^k ‖M_0 - M~_{R; 0, r}‖ + (1 - ρ) ∑_{j=1}^{k-1} ρ^{k-j} ‖M_j M_jᵀ‖`. -/
theorem b_update_overall_bound {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ‖eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k‖ ≤
      ρ ^ k * ‖eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0‖ +
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 k, ρ ^ (k - j) * ‖Mseq j * (Mseq j)ᵀ‖ := by
  have hprop1 := prop_4_1_b_update Mseq hρ1.ne r hk
  have hprop2 := prop_4_2_b_update_bound Mseq hρ0 hρ1 r hk
  have htri := ea_error_norm_triangle_bound (eaKFactorRec Mseq ρ k)
    (bTildeProcess Mseq ρ r k) (bUpdateErr Mseq ρ r k) hρ0 hρ1.le k hprop1.1
  rw [bUpdateErr_zero, Finset.sum_Ico_succ_top hk, hprop2.2, norm_zero, mul_zero, add_zero] at htri
  refine htri.trans ?_
  gcongr with j hj
  exact hprop2.1 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2

/-- **Overall no-update error bound (`eq. 573` + Proposition 4.2)**: for `0 ≤ ρ ≤ 1` and all
`k : ℕ`,
`‖M_k - M~_{R; 0, r}‖ ≤ ρ^k ‖M_0 - M~_{R; 0, r}‖ +`
`(1 - ρ) ∑_{j=1}^k ρ^{k-j} √(‖M_j M_jᵀ‖^2 + ‖M~_{R; 0, r}‖^2)`. -/
theorem no_update_overall_bound {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k : ℕ) :
    ‖eaKFactorRec Mseq ρ k - noUpdateProcess Mseq ρ r k‖ ≤
      ρ ^ k * ‖eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0‖ +
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 (k + 1),
          ρ ^ (k - j) * Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
  have hprop1 := prop_4_1_no_update Mseq ρ r
  have htri := ea_error_norm_triangle_bound (eaKFactorRec Mseq ρ k)
    (noUpdateProcess Mseq ρ r k) (noUpdateErr Mseq ρ r) hρ0 hρ1 k (hprop1.2 k)
  rw [hprop1.1] at htri
  refine htri.trans ?_
  gcongr with j _
  exact prop_4_2_no_update_le Mseq ρ r j

/-- **Strict worst-case superiority of B-updates over no updates**: for `0 ≤ ρ < 1` and `1 ≤ k`,
whenever `rProcess Mseq ρ r 0 ≠ 0 ∨ Mseq k ≠ 0`, the B-update overall upper bound is strictly
smaller than the worst-case no-update bound. -/
theorem b_update_strictly_better_worst_case {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (r : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hnonzero : rProcess Mseq ρ r 0 ≠ 0 ∨ Mseq k ≠ 0) :
    ρ ^ k * ‖eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0‖ +
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 k, ρ ^ (k - j) * ‖Mseq j * (Mseq j)ᵀ‖ <
      ρ ^ k * ‖eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0‖ +
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 (k + 1),
          ρ ^ (k - j) *
            Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
  rw [Finset.sum_Ico_succ_top hk, Nat.sub_self, pow_zero, one_mul, mul_add]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum_le :
      (1 - ρ) * ∑ j ∈ Finset.Ico 1 k, ρ ^ (k - j) * ‖Mseq j * (Mseq j)ᵀ‖ ≤
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 k,
          ρ ^ (k - j) * Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) := by
    gcongr with j _
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hpos_sq : 0 < ‖Mseq k * (Mseq k)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2 := by
    rcases hnonzero with hR0 | hMk
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hR0))
    · have hMkT : Mseq k * (Mseq k)ᵀ ≠ 0 := mul_transpose_self_ne_zero_of_ne_zero hMk
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hMkT)) (sq_nonneg _)
  have hlast :
      0 < (1 - ρ) * Real.sqrt (‖Mseq k * (Mseq k)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) :=
    mul_pos h1ρ (Real.sqrt_pos.mpr hpos_sq)
  linarith

/-- Combining `b_update_overall_bound` and `b_update_strictly_better_worst_case`, the actual
B-update Frobenius error is strictly below the worst-case no-update bound whenever `0 ≤ ρ < 1`,
`1 ≤ k`, and `rProcess Mseq ρ r 0 ≠ 0 ∨ Mseq k ≠ 0`. -/
theorem b_update_err_lt_worst_case_no_update {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (r : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hnonzero : rProcess Mseq ρ r 0 ≠ 0 ∨ Mseq k ≠ 0) :
    ‖eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k‖ <
      ρ ^ k * ‖eaKFactorRec Mseq ρ 0 - rProcess Mseq ρ r 0‖ +
        (1 - ρ) * ∑ j ∈ Finset.Ico 1 (k + 1),
          ρ ^ (k - j) *
            Real.sqrt (‖Mseq j * (Mseq j)ᵀ‖ ^ 2 + ‖rProcess Mseq ρ r 0‖ ^ 2) :=
  (b_update_overall_bound Mseq hρ0 hρ1 r hk).trans_lt
    (b_update_strictly_better_worst_case Mseq hρ0 hρ1 r hk hnonzero)

end OverallError

end Papers.arxiv_2210_08494

end

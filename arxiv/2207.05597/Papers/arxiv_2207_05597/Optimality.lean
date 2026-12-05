module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05597.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Identities and Global Optimality Characterization for (TRS)

Spectral quadratic-form identities for real symmetric matrices, eigenvalue bounds, and the
Gay–Moré–Sorensen necessary and sufficient global optimality characterization for `(TRS)`
(Lemma 2.1), together with structural properties of the easy/hard case split (Section 2.1).

## Main declarations

- **Spectral & quadratic-form tools**: `dotProduct_mulVec_comm`, `isHermitian_spectral_real`,
  `quadForm_spectral`, `minEig_le_eigenvalues`, `exists_eigenvalue_eq_minEig`,
  `exists_eigenvector_minEig`, `shifted_posSemidef_iff_ge_neg_minEig`,
  `shifted_posDef_iff_gt_neg_minEig`, `eigenvalues_abs_le_opNormMat`, `norm_trsGrad_sub_le`,
  `trsObj_sub_eq`, `trsObj_descent_of_smooth`, `trsObj_sub_eq_of_kkt`.
- **Global optimality & case structure**: `IsTrsKKT.unique_lam`,
  `isTrsGlobalMin_of_kkt_ge_neg_minEig`, `exists_kkt_ge_neg_minEig_of_isTrsGlobalMin`,
  `isTrsGlobalMin_iff_existsUnique_kkt`, `easyCase_imp_gt_neg_minEig`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597`):
  - `\label{le:global}`: `isTrsGlobalMin_iff_existsUnique_kkt`.
  - Section 2.1: `easyCase_imp_gt_neg_minEig`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

/-! ### Spectral Identities and Quadratic Expansions -/

section SpectralAndQuadratic

variable {ι : Type*} [Fintype ι]

lemma norm_euclidean_sq (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, pow_two]

lemma inner_euclidean_eq_dotProduct (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = dotProduct x.ofLp y.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

omit [Fintype ι] in
private lemma isHermitian_transpose {H : Matrix ι ι ℝ} (hH : H.IsHermitian) : Hᵀ = H := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq

lemma dotProduct_mulVec_comm {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u v : ι → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  have hHt := isHermitian_transpose hH
  calc
    dotProduct u (H.mulVec v) = dotProduct (H.mulVec v) u := dotProduct_comm u _
    _ = dotProduct (v ᵥ* Hᵀ) u := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct (v ᵥ* H) u := by rw [hHt]
    _ = dotProduct v (H.mulVec u) := (dotProduct_mulVec v H u).symm

lemma dotProduct_orthogonal_mulVec [DecidableEq ι] {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (v : ι → ℝ) :
    dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
  calc
    dotProduct (U.mulVec v) (U.mulVec v)
        = dotProduct (v ᵥ* Uᵀ) (U.mulVec v) := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct v (Uᵀ.mulVec (U.mulVec v)) := (dotProduct_mulVec v Uᵀ _).symm
    _ = dotProduct v ((Uᵀ * U).mulVec v) := by rw [mulVec_mulVec]
    _ = dotProduct v v := by rw [hU, one_mulVec]

lemma trsObj_sub_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    trsObj H c y - trsObj H c x =
      inner ℝ (trsGrad H c x) (y - x) +
        (1 / 2) * dotProduct (y.ofLp - x.ofLp) (H.mulVec (y.ofLp - x.ofLp)) := by
  rw [trsObj_def, trsObj_def,
    ← Optimization.trQuadModel_def, ← Optimization.trQuadModel_def,
    Optimization.trQuadModel_sub_eq_of_isHermitian hH c x.ofLp y.ofLp,
    inner_euclidean_eq_dotProduct]
  rfl

lemma continuous_trsObj (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    Continuous (trsObj H c) := by
  rw [funext fun x ↦ trsObj_def H c x]
  have heval : ∀ i : ι, Continuous (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) :=
    fun i ↦ (continuous_apply i).comp (EuclideanSpace.equiv ι ℝ).continuous
  simp only [dotProduct, mulVec]
  fun_prop

lemma trsObj_sub_eq_of_kkt [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ} (hKKT : IsTrsKKT H c x lam)
    (y : EuclideanSpace ℝ ι) :
    trsObj H c y - trsObj H c x =
      (1 / 2) * dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) +
        (lam / 2) * (1 - ‖y‖ ^ 2) := by
  rw [trsObj_def, trsObj_def,
    ← Optimization.trQuadModel_def, ← Optimization.trQuadModel_def,
    Optimization.trQuadModel_sub_eq_of_isTrBallKKT hH hKKT y.ofLp]
  simp

section DecidableSpectral

variable [DecidableEq ι]

lemma norm_trsGrad_sub_le (H : Matrix ι ι ℝ) (c : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    ‖trsGrad H c x - trsGrad H c y‖ ≤ opNormMat H * ‖x - y‖ := by
  have hsub : trsGrad H c x - trsGrad H c y =
      (EuclideanSpace.equiv ι ℝ).symm (H.mulVec (x - y)) := by
    ext i
    simp [trsGrad_apply, mulVec_sub]
  rw [hsub, opNormMat_def]
  exact H.l2_opNorm_mulVec (x - y)

lemma dotProduct_mulVec_le_opNormMat (H : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    dotProduct v.ofLp (H.mulVec v.ofLp) ≤ opNormMat H * ‖v‖ ^ 2 := by
  have hinner : dotProduct v.ofLp (H.mulVec v.ofLp) =
      inner ℝ v ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec v)) := by
    rw [inner_euclidean_eq_dotProduct]
    rfl
  rw [hinner]
  calc
    inner ℝ v ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec v))
        ≤ ‖v‖ * ‖(EuclideanSpace.equiv ι ℝ).symm (H.mulVec v)‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (opNormMat H * ‖v‖) :=
        mul_le_mul_of_nonneg_left (H.l2_opNorm_mulVec v) (norm_nonneg v)
    _ = opNormMat H * ‖v‖ ^ 2 := by ring

lemma trsObj_descent_of_smooth {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    trsObj H c y - trsObj H c x ≤
      inner ℝ (trsGrad H c x) (y - x) + (opNormMat H / 2) * ‖y - x‖ ^ 2 := by
  rw [trsObj_sub_eq hH c x y]
  have hq := dotProduct_mulVec_le_opNormMat H (y - x)
  rw [WithLp.ofLp_sub] at hq
  linarith

lemma isHermitian_spectral_real {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
  intro U
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_, ?_⟩
  · have hmem := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, hstar] using hmem
  · have hmem := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, hstar] using hmem
  · have hspec := hH.spectral_theorem
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec

lemma quadForm_spectral {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x : ι → ℝ) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    dotProduct x (H.mulVec x) = ∑ i, hH.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 := by
  intro U
  obtain ⟨_, _, hdecomp⟩ := isHermitian_spectral_real hH
  have hmul : H.mulVec x = U.mulVec (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec x)) := by
    calc
      H.mulVec x = (U * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec x := by rw [← hdecomp]
      _ = U.mulVec (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec x)) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul]
  calc
    dotProduct x (U.mulVec (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec x)))
        = dotProduct (x ᵥ* U) (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec x)) := by
          rw [dotProduct_mulVec]
    _ = dotProduct (Uᵀ.mulVec x) (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec x)) := by
          rw [mulVec_transpose]
    _ = ∑ i, hH.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal, pow_two]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma minEig_le_eigenvalues {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    minEig H ≤ hH.eigenvalues i := by
  rw [minEig_eq_ciInf hH]
  exact ciInf_le (Set.toFinite _).bddBelow i

lemma exists_eigenvalue_eq_minEig [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ i₀ : ι, hH.eigenvalues i₀ = minEig H := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨i₀, le_antisymm ?_ (minEig_le_eigenvalues hH i₀)⟩
  rw [minEig_eq_ciInf hH]
  exact le_ciInf fun j ↦ hi₀ j (Finset.mem_univ j)

lemma exists_eigenvector_minEig [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ H.mulVec v = minEig H • v := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hH
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨hUtU, _, hdecomp⟩ := isHermitian_spectral_real hH
  let v : ι → ℝ := U.col i₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hUtU' : Uᵀ * U = 1 := hUtU
    have hdiag := congrFun (congrFun hUtU' i₀) i₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    simp only [Matrix.transpose_apply] at hdiag
    have hsum0 : ∑ k : ι, U k i₀ * U k i₀ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun hv0 k
      simp [v, col_apply] at hk
      simp [hk]
    linarith
  refine ⟨v, hv_ne, ?_⟩
  have hcol : v = U.mulVec (Pi.single i₀ 1) := by
    ext k
    simp [v, col_apply, mulVec, dotProduct, Pi.single_apply]
  calc
    H.mulVec v = (U * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec (U.mulVec (Pi.single i₀ 1)) := by
      rw [← hdecomp, ← hcol]
    _ = U.mulVec (Matrix.diagonal hH.eigenvalues *ᵥ ((Uᵀ * U).mulVec (Pi.single i₀ 1))) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = U.mulVec (Matrix.diagonal hH.eigenvalues *ᵥ Pi.single i₀ 1) := by
      rw [hUtU, one_mulVec]
    _ = U.mulVec (hH.eigenvalues i₀ • Pi.single i₀ 1) := by
      congr 1
      ext k
      by_cases hki : k = i₀ <;> simp [Matrix.mulVec_diagonal, hki]
    _ = minEig H • v := by
      rw [hi₀, mulVec_smul, ← hcol]

omit [Fintype ι] in
lemma shifted_isHermitian {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (lam : ℝ) :
    (H + lam • 1).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    star_trivial, hH.eq]

lemma shifted_posSemidef_iff_ge_neg_minEig [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (lam : ℝ) :
    (H + lam • 1).PosSemidef ↔ -minEig H ≤ lam := by
  constructor
  · intro hpsd
    obtain ⟨v, hv_ne, hv⟩ := exists_eigenvector_minEig hH
    have hnonneg : 0 ≤ dotProduct v ((H + lam • 1).mulVec v) := by
      simpa using hpsd.dotProduct_mulVec_nonneg v
    have hmul : (H + lam • 1).mulVec v = (minEig H + lam) • v := by
      rw [add_mulVec, smul_mulVec, one_mulVec, hv, add_smul]
    rw [hmul, dotProduct_smul, smul_eq_mul] at hnonneg
    have hvv : 0 < dotProduct v v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) ?_
      intro h0
      apply hv_ne
      ext i
      have hi : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0.symm i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    have hsum : 0 ≤ minEig H + lam := nonneg_of_mul_nonneg_left hnonneg hvv
    linarith
  · intro hlam
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (shifted_isHermitian hH lam) fun x ↦ ?_
    rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    have hspec : dotProduct x (H.mulVec x) = ∑ i, hH.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 :=
      quadForm_spectral hH x
    obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hH
    have hnorm : dotProduct x x = ∑ i, (Uᵀ.mulVec x i) ^ 2 := by
      have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec x)
      rw [mulVec_mulVec, hUUt, one_mulVec] at ho
      rw [ho]
      simp [dotProduct, pow_two]
    rw [hspec, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← add_mul]
    have hi : 0 ≤ hH.eigenvalues i + lam := by
      linarith [minEig_le_eigenvalues hH i]
    exact mul_nonneg hi (sq_nonneg _)

lemma shifted_posDef_iff_gt_neg_minEig [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (lam : ℝ) :
    (H + lam • 1).PosDef ↔ -minEig H < lam := by
  constructor
  · intro hpd
    obtain ⟨v, hv_ne, hv⟩ := exists_eigenvector_minEig hH
    have hpos : 0 < dotProduct v ((H + lam • 1).mulVec v) := by
      simpa using hpd.dotProduct_mulVec_pos hv_ne
    have hmul : (H + lam • 1).mulVec v = (minEig H + lam) • v := by
      rw [add_mulVec, smul_mulVec, one_mulVec, hv, add_smul]
    rw [hmul, dotProduct_smul, smul_eq_mul] at hpos
    have hvv : 0 < dotProduct v v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) ?_
      intro h0
      apply hv_ne
      ext i
      have hi : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0.symm i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    have hsum : 0 < minEig H + lam := pos_of_mul_pos_left hpos hvv.le
    linarith
  · intro hlam
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (shifted_isHermitian hH lam) fun x hx ↦ ?_
    rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    have hspec : dotProduct x (H.mulVec x) = ∑ i, hH.eigenvalues i * (Uᵀ.mulVec x i) ^ 2 :=
      quadForm_spectral hH x
    obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hH
    have hnorm : dotProduct x x = ∑ i, (Uᵀ.mulVec x i) ^ 2 := by
      have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec x)
      rw [mulVec_mulVec, hUUt, one_mulVec] at ho
      rw [ho]
      simp [dotProduct, pow_two]
    rw [hspec, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_pos : 0 < ∑ i, (Uᵀ.mulVec x i) ^ 2 := by
      rw [← hnorm]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) ?_
      intro h0
      apply hx
      ext i
      have hi : x i * x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h0.symm i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [← add_mul]
      have hi : 0 ≤ hH.eigenvalues i + lam := by linarith [minEig_le_eigenvalues hH i]
      exact mul_nonneg hi (sq_nonneg _)
    · rw [← add_mul]
      have hi : 0 < hH.eigenvalues i₀ + lam := by linarith [minEig_le_eigenvalues hH i₀]
      exact mul_pos hi (lt_of_le_of_ne (sq_nonneg _) hi₀.symm)

lemma eigenvalues_abs_le_opNormMat {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ opNormMat H := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  obtain ⟨hUtU, _, hdecomp⟩ := isHermitian_spectral_real hH
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (U.col i)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      have hUtU' : Uᵀ * U = 1 := hUtU
      have hdiag := congrFun (congrFun hUtU' i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
      simp only [Matrix.transpose_apply] at hdiag
      simpa [v, dotProduct, col_apply] using hdiag
    nlinarith [norm_nonneg v]
  have hmul : H.mulVec v.ofLp = hH.eigenvalues i • v.ofLp := by
    have hcol : v.ofLp = U.mulVec (Pi.single i 1) := by
      ext k; simp [v, col_apply, mulVec, dotProduct, Pi.single_apply]
    calc
      H.mulVec v.ofLp =
          (U * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec (U.mulVec (Pi.single i 1)) := by
        rw [← hdecomp, ← hcol]
      _ = U.mulVec (Matrix.diagonal hH.eigenvalues *ᵥ ((Uᵀ * U).mulVec (Pi.single i 1))) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec (hH.eigenvalues i • Pi.single i 1) := by
        rw [hUtU, one_mulVec]
        congr 1; ext k; by_cases hki : k = i <;> simp [Matrix.mulVec_diagonal, hki]
      _ = hH.eigenvalues i • v.ofLp := by rw [mulVec_smul, ← hcol]
  have hq := dotProduct_mulVec_le_opNormMat H v
  rw [hmul, dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq, hv_norm] at hq
  have hneg := dotProduct_mulVec_le_opNormMat (-H) v
  have hneg_norm : opNormMat (-H) = opNormMat H := norm_neg H
  rw [neg_mulVec, hmul, dotProduct_neg, dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq,
    hv_norm, hneg_norm] at hneg
  rw [abs_le]
  constructor <;> linarith

end DecidableSpectral

end SpectralAndQuadratic

/-! ### Lemma 2.1: Necessary and Sufficient Global Optimality Condition for (TRS) -/

section GlobalOptimalityCondition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniqueness of the KKT multiplier `lam` at any fixed point `x` of `(TRS)`. -/
lemma IsTrsKKT.unique_lam {H : Matrix ι ι ℝ} {c : ι → ℝ} {x : EuclideanSpace ℝ ι}
    {lam₁ lam₂ : ℝ} (h₁ : IsTrsKKT H c x lam₁) (h₂ : IsTrsKKT H c x lam₂) :
    lam₁ = lam₂ := by
  rw [isTrsKKT_iff] at h₁ h₂
  by_cases hx : x = 0
  · subst hx
    simp at h₁ h₂
    linarith
  · have hsub : ((H + lam₁ • 1) - (H + lam₂ • 1)).mulVec x.ofLp = 0 := by
      rw [sub_mulVec, h₁.2.1, h₂.2.1, sub_self]
    have hsmul : (lam₁ - lam₂) • x.ofLp = 0 := by
      ext i
      have hi := congrFun hsub i
      simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith only [hi]
    have hdiff : lam₁ - lam₂ = 0 := by
      rcases smul_eq_zero.mp hsmul with h | hx0
      · exact h
      · exfalso; apply hx; ext i; exact congrFun hx0 i
    linarith

/-- Sufficiency direction of Lemma 2.1. -/
lemma isTrsGlobalMin_of_kkt_ge_neg_minEig [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hKKT : IsTrsKKT H c x lam) (hlam : -minEig H ≤ lam) :
    IsTrsGlobalMin H c x := by
  refine ⟨by simp [hKKT.norm_le], fun y hy ↦ ?_⟩
  simp only [mem_unitBall_iff] at hy
  have hdiff := trsObj_sub_eq_of_kkt hH hKKT y
  have hpsd : (H + lam • 1).PosSemidef :=
    (shifted_posSemidef_iff_ge_neg_minEig hH lam).mpr hlam
  have hquad : 0 ≤ dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (y.ofLp - x.ofLp)
  have hball : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hcompl : 0 ≤ (lam / 2) * (1 - ‖y‖ ^ 2) :=
    mul_nonneg (div_nonneg hKKT.lam_nonneg (by norm_num)) hball
  linarith

private lemma trsObj_sub_eq_of_shifted_stationarity {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hstat : (H + lam • 1).mulVec x.ofLp = -c) (hx_norm : ‖x‖ = 1)
    (y : EuclideanSpace ℝ ι) :
    trsObj H c y - trsObj H c x =
      (1 / 2) * dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) +
        (lam / 2) * (1 - ‖y‖ ^ 2) := by
  have h1 := trsObj_sub_eq hH c x y
  have hgrad : inner ℝ (trsGrad H c x) (y - x) = -lam * inner ℝ x (y - x) := by
    rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]
    have hg : (trsGrad H c x).ofLp = (-lam) • x.ofLp := by
      ext i
      have hi := congrFun hstat i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply] at hi
      rw [trsGrad_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith only [hi]
    rw [hg, smul_dotProduct, smul_eq_mul]
  have hquad : dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) =
      dotProduct (y.ofLp - x.ofLp) (H.mulVec (y.ofLp - x.ofLp)) + lam * ‖y - x‖ ^ 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      norm_euclidean_sq]
    rfl
  have hnorm_id : -‖y - x‖ ^ 2 - 2 * inner ℝ x (y - x) = 1 - ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm, real_inner_comm]
    ring
  have hlam_norm : lam * (-‖y - x‖ ^ 2 - 2 * inner ℝ x (y - x)) = lam * (1 - ‖y‖ ^ 2) :=
    congrArg (lam * ·) hnorm_id
  rw [hgrad] at h1
  linarith

private lemma interior_globalMin_kkt [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} (hx_lt : ‖x‖ < 1)
    (hmin : ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y) :
    IsTrsKKT H c x 0 ∧ -minEig H ≤ 0 := by
  have hgrad_zero : trsGrad H c x = 0 := by
    by_contra hg
    let g := trsGrad H c x
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let d := -(‖g‖⁻¹ • g)
    have hd_norm : ‖d‖ = 1 := by
      simp [d, norm_smul, inv_mul_cancel₀ hg_pos.ne']
    let r := min ((1 - ‖x‖) / 2) (‖g‖ / (opNormMat H + 1))
    have hr_pos : 0 < r :=
      lt_min (by linarith) (div_pos hg_pos (by linarith [opNormMat_nonneg H]))
    let y := x + r • d
    have hy_ball : y ∈ unitBall ι := by
      simp only [mem_unitBall_iff]
      calc
        ‖x + r • d‖ ≤ ‖x‖ + ‖r • d‖ := norm_add_le _ _
        _ = ‖x‖ + r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hd_norm, mul_one]
        _ ≤ 1 := by linarith [min_le_left ((1 - ‖x‖) / 2) (‖g‖ / (opNormMat H + 1))]
    have hdesc := trsObj_descent_of_smooth hH c x y
    have hyx : y - x = r • d := add_sub_cancel_left x _
    have hgd : inner ℝ g d = -‖g‖ := by
      simp only [d, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hg_pos.ne']
    rw [hyx, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hd_norm, mul_one,
      show inner ℝ (trsGrad H c x) d = -‖g‖ from hgd] at hdesc
    have hstep_lt : r * (-‖g‖) + (opNormMat H / 2) * r ^ 2 < 0 := by
      have hr_le : r ≤ ‖g‖ / (opNormMat H + 1) := min_le_right _ _
      have h1 : r * (opNormMat H + 1) ≤ ‖g‖ :=
        (le_div_iff₀ (by linarith [opNormMat_nonneg H])).mp hr_le
      have h2 : (opNormMat H / 2) * r < ‖g‖ := by nlinarith [opNormMat_nonneg H, hr_pos]
      nlinarith
    have hmin_y := hmin y hy_ball
    dsimp only [y] at hmin_y
    linarith only [hdesc, hstep_lt, hmin_y]
  have hstat : (H + (0 : ℝ) • 1).mulVec x.ofLp = -c := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hgrad_zero) i
    rw [trsGrad_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
    simp only [zero_smul, add_zero, Pi.neg_apply]
    linarith only [hi]
  have hpsd : H.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    rw [star_trivial]
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    by_cases hu : u = 0
    · have hv0 : v = 0 := by ext i; exact congrFun (congrArg WithLp.ofLp hu) i
      simp [hv0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let r := (1 - ‖x‖) / (2 * ‖u‖)
      have hr_pos : 0 < r := div_pos (by linarith) (by positivity)
      let y := x + r • u
      have hy_ball : y ∈ unitBall ι := by
        simp only [mem_unitBall_iff]
        calc
          ‖x + r • u‖ ≤ ‖x‖ + ‖r • u‖ := norm_add_le _ _
          _ = ‖x‖ + r * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          _ = ‖x‖ + (1 - ‖x‖) / 2 := by
            have : r * ‖u‖ = (1 - ‖x‖) / 2 := by dsimp [r]; field_simp [hu_pos.ne']
            rw [this]
          _ ≤ 1 := by linarith
      have hsub := trsObj_sub_eq hH c x y
      have hyx : y - x = r • u := add_sub_cancel_left x _
      rw [hyx, hgrad_zero, inner_zero_left, zero_add] at hsub
      have hyx_of : y.ofLp - x.ofLp = r • v := by ext i; simp [y, u]
      rw [hyx_of, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsub
      have hmin_y := hmin y hy_ball
      have hnonneg : 0 ≤ (1 / 2) * (r * (r * dotProduct v (H.mulVec v))) := by
        linarith only [hsub, hmin_y]
      have hr2_pos : 0 < (1 / 2) * (r * r) := by positivity
      nlinarith
  refine ⟨?_, ?_⟩
  · rw [isTrsKKT_iff]
    exact ⟨le_refl 0, hstat, hx_lt.le, zero_mul _⟩
  · have hmin_nonneg : 0 ≤ minEig H := by
      have hiff := (shifted_posSemidef_iff_ge_neg_minEig hH 0).mp (by simpa using hpsd)
      linarith
    linarith

private lemma boundary_globalMin_stationarity {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} (hx_eq : ‖x‖ = 1)
    (hmin : ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y) :
    let lam : ℝ := -inner ℝ (trsGrad H c x) x
    (H + lam • 1).mulVec x.ofLp = -c := by
  intro lam
  have hgrad_proj : trsGrad H c x + lam • x = 0 := by
    let r := trsGrad H c x + lam • x
    have hrx : inner ℝ r x = 0 := by
      simp [r, lam, inner_add_left, real_inner_smul_left, hx_eq]
    by_cases hr0 : r = 0
    · exact hr0
    · exfalso
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      have hop_nn : 0 ≤ opNormMat H := opNormMat_nonneg H
      let M := opNormMat H + |lam| + 1
      have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg lam]
      let C := (‖r‖ ^ 2 + 1) * M + 1
      have hC_pos : 0 < C := by positivity
      let t := -‖r‖ / C
      have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hr_pos) hC_pos
      have hr_le_C : ‖r‖ ≤ C := by
        dsimp [C]
        nlinarith [sq_nonneg (‖r‖ - 1), sq_nonneg ‖r‖, hM_ge1]
      have hxt_norm_sq : ‖x + t • r‖ ^ 2 = 1 + t ^ 2 * ‖r‖ ^ 2 := by
        rw [norm_add_sq_real, hx_eq, real_inner_smul_right, real_inner_comm, hrx,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hxt_ge1 : 1 ≤ ‖x + t • r‖ := by
        nlinarith [hxt_norm_sq, sq_nonneg t, sq_nonneg ‖r‖, norm_nonneg (x + t • r)]
      have hxt_pos : 0 < ‖x + t • r‖ := zero_lt_one.trans_le hxt_ge1
      let α := ‖x + t • r‖⁻¹
      have hα_pos : 0 < α := inv_pos.mpr hxt_pos
      have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hxt_ge1
      let y := α • (x + t • r)
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        exact inv_mul_cancel₀ hxt_pos.ne'
      have hy_ball : y ∈ unitBall ι := by simp [hy_norm]
      have hdesc := trsObj_descent_of_smooth hH c x y
      have hgrad_eq : trsGrad H c x = r - lam • x := by simp [r]
      have hyx_inner : inner ℝ y x = α := by
        simp [y, real_inner_smul_left, inner_add_left, hx_eq, hrx]
      have hyr_inner : inner ℝ y r = α * t * ‖r‖ ^ 2 := by
        have hxr : inner ℝ x r = 0 := by rw [real_inner_comm]; exact hrx
        simp [y, real_inner_smul_left, inner_add_left, hxr]; ring
      have hxy_sq : ‖y - x‖ ^ 2 = 2 * (1 - α) := by
        rw [norm_sub_sq_real, hy_norm, hx_eq, hyx_inner]; ring
      have h1_sub_α : 1 - α ≤ α * (t ^ 2 * ‖r‖ ^ 2) := by
        have hsub_eq : 1 - α = (‖x + t • r‖ - 1) * α := by
          dsimp [α]; field_simp [hxt_pos.ne']
        have hnorm_diff : ‖x + t • r‖ - 1 ≤ t ^ 2 * ‖r‖ ^ 2 := by
          nlinarith [hxt_norm_sq, hxt_ge1]
        rw [hsub_eq, mul_comm]
        exact mul_le_mul_of_nonneg_left hnorm_diff hα_pos.le
      have hlin_term : inner ℝ (trsGrad H c x) (y - x) =
          α * t * ‖r‖ ^ 2 + lam * (1 - α) := by
        have hyx' : inner ℝ x y = α := by rw [real_inner_comm]; exact hyx_inner
        have hyr' : inner ℝ r y = α * t * ‖r‖ ^ 2 := by rw [real_inner_comm]; exact hyr_inner
        rw [hgrad_eq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hx_eq, hyx', hyr', hrx]
        ring
      have hquad_bound : lam * (1 - α) + (opNormMat H / 2) * ‖y - x‖ ^ 2 ≤
          α * ((|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) := by
        rw [hxy_sq]
        have hnonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le1
        have h1 : lam * (1 - α) ≤ |lam| * (1 - α) :=
          mul_le_mul_of_nonneg_right (le_abs_self lam) hnonneg
        have h2 : (lam + opNormMat H) * (1 - α) ≤ (|lam| + opNormMat H) * (1 - α) := by
          nlinarith [hop_nn]
        have h3 : (|lam| + opNormMat H) * (1 - α) ≤
            (|lam| + opNormMat H) * (α * (t ^ 2 * ‖r‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1_sub_α (by positivity)
        linarith only [h2, h3]
      have hstrict : t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2) < 0 := by
        have hfac : t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2) =
            t * ‖r‖ ^ 2 * (1 - (|lam| + opNormMat H) * ‖r‖ / C) := by
          dsimp [t]; ring
        rw [hfac]
        have hpos_bracket : 0 < 1 - (|lam| + opNormMat H) * ‖r‖ / C := by
          rw [sub_pos, div_lt_one hC_pos]
          have h1 : |lam| + opNormMat H ≤ M := by dsimp [M]; linarith
          have h2 : ‖r‖ ≤ ‖r‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖r‖ - 1)]
          have hprod : (|lam| + opNormMat H) * ‖r‖ ≤ M * (‖r‖ ^ 2 + 1) :=
            mul_le_mul h1 h2 hr_pos.le (by positivity)
          dsimp [C]
          linarith only [hprod]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht_neg (sq_pos_of_pos hr_pos))
          hpos_bracket
      have hobj_lt : trsObj H c y - trsObj H c x < 0 := by
        rw [hlin_term] at hdesc
        have hexp : α * (t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) =
            α * t * ‖r‖ ^ 2 + α * ((|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) := by ring
        have h1 : trsObj H c y - trsObj H c x ≤
            α * (t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) := by
          linarith only [hdesc, hquad_bound, hexp]
        have h2 := mul_neg_of_pos_of_neg hα_pos hstrict
        linarith only [h1, h2]
      have hmin_y := hmin y hy_ball
      dsimp only [y] at hobj_lt
      linarith only [hobj_lt, hmin_y]
  ext i
  have hi : (trsGrad H c x + lam • x).ofLp i = 0 := congrFun (congrArg WithLp.ofLp hgrad_proj) i
  have hi' : (H.mulVec x.ofLp) i + c i + lam * x.ofLp i = 0 := by
    simpa [trsGrad_apply] using hi
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply]
  linarith only [hi']

private lemma boundary_globalMin_lam_nonneg {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hstat : (H + lam • 1).mulVec x.ofLp = -c) (hx_eq : ‖x‖ = 1)
    (hmin : ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y) :
    0 ≤ lam := by
  by_contra hlam_lt
  push Not at hlam_lt
  let qxx := dotProduct x.ofLp (H.mulVec x.ofLp)
  let ε := min (1 / 2) ((-lam) / (|qxx| + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (neg_pos.mpr hlam_lt) (by positivity))
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y := (1 - ε) • x
  have hy_ball : y ∈ unitBall ι := by
    simp only [mem_unitBall_iff, y, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hε_lt1),
      hx_eq, mul_one]
    linarith
  have hsub := trsObj_sub_eq_of_shifted_stationarity hH hstat hx_eq y
  have hy_norm_sq : ‖y‖ ^ 2 = (1 - ε) ^ 2 := by
    simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hε_lt1), hx_eq]
  have hyx_of : y.ofLp - x.ofLp = (-ε) • x.ofLp := by
    ext i; simp [y]; ring
  have hquad_id : dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) =
      ε ^ 2 * (qxx + lam) := by
    rw [hyx_of, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← norm_euclidean_sq, hx_eq]
    dsimp [qxx]
    ring
  rw [hy_norm_sq, hquad_id] at hsub
  have hε_bound : (ε / 2) * qxx ≤ -lam / 2 := by
    have hε_le : ε ≤ (-lam) / (|qxx| + 1) := min_le_right _ _
    have h1 : ε * (|qxx| + 1) ≤ -lam := (le_div_iff₀ (by positivity)).mp hε_le
    have h2 : ε * qxx ≤ ε * |qxx| := mul_le_mul_of_nonneg_left (le_abs_self qxx) hε_pos.le
    nlinarith only [h1, h2, hε_pos, abs_nonneg qxx]
  have hneg_diff : trsObj H c y - trsObj H c x < 0 := by
    have h_id : (1 / 2) * (ε ^ 2 * (qxx + lam)) + (lam / 2) * (1 - (1 - ε) ^ 2) =
        ε * (lam + (ε / 2) * qxx) := by ring
    rw [h_id] at hsub
    nlinarith only [hsub, hε_pos, hlam_lt, hε_bound]
  have hmin_y := hmin y hy_ball
  linarith only [hneg_diff, hmin_y]

private lemma boundary_globalMin_tangent_second_order {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hstat : (H + lam • 1).mulVec x.ofLp = -c) (hx_eq : ‖x‖ = 1)
    (hmin : ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y)
    (u : EuclideanSpace ℝ ι) (hux : inner ℝ u x = 0) :
    0 ≤ dotProduct u.ofLp ((H + lam • 1).mulVec u.ofLp) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let B := H + lam • 1
    have hB : B.IsHermitian := shifted_isHermitian hH lam
    let qxx := dotProduct x.ofLp (B.mulVec x.ofLp)
    let qxu := dotProduct x.ofLp (B.mulVec u.ofLp)
    let quu := dotProduct u.ofLp (B.mulVec u.ofLp)
    by_contra hquu_neg
    push Not at hquu_neg
    let D := ‖u‖ ^ 4 * |qxx| + ‖u‖ ^ 2 * |qxu| + 1
    have hD_pos : 0 < D := by positivity
    let t := min (1 / (‖u‖ + 1)) ((-quu) / (16 * D))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos (neg_pos.mpr hquu_neg) (by positivity))
    have ht_le1 : t ≤ 1 := by
      have h1 : t * (‖u‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      nlinarith [norm_nonneg u]
    have htu_le1 : t ^ 2 * ‖u‖ ^ 2 ≤ 1 := by
      have h1 : t * (‖u‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      have htu : t * ‖u‖ ≤ 1 := by nlinarith
      nlinarith [mul_nonneg ht_pos.le (norm_nonneg u)]
    let s := Real.sqrt (1 + t ^ 2 * ‖u‖ ^ 2)
    have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
    have hs_le2 : s ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    let α := s⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (zero_lt_one.trans_le hs_ge1)
    have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
    have hα_ge_half : 1 / 2 ≤ α := by
      rw [one_div]
      exact inv_anti₀ (zero_lt_one.trans_le hs_ge1) hs_le2
    let y := α • (x + t • u)
    have hy_norm : ‖y‖ = 1 := by
      have hnorm_sq : ‖x + t • u‖ ^ 2 = s ^ 2 := by
        rw [norm_add_sq_real, hx_eq, real_inner_smul_right, real_inner_comm, hux,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
        ring
      have hnorm_eq : ‖x + t • u‖ = s := by nlinarith [norm_nonneg (x + t • u)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hnorm_eq]
      exact inv_mul_cancel₀ (zero_lt_one.trans_le hs_ge1).ne'
    have hy_ball : y ∈ unitBall ι := by simp [hy_norm]
    have hsub := trsObj_sub_eq_of_shifted_stationarity hH hstat hx_eq y
    rw [hy_norm] at hsub
    have hyx_of : y.ofLp - x.ofLp = (α - 1) • x.ofLp + (α * t) • u.ofLp := by
      ext i; simp [y]; ring
    have hquad_exp : dotProduct (y.ofLp - x.ofLp) (B.mulVec (y.ofLp - x.ofLp)) =
        (α - 1) ^ 2 * qxx + 2 * (α - 1) * (α * t) * qxu + (α * t) ^ 2 * quu := by
      have hcomm : dotProduct u.ofLp (B.mulVec x.ofLp) = qxu :=
        dotProduct_mulVec_comm hB u.ofLp x.ofLp
      rw [hyx_of, mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hcomm]
      dsimp [qxx, quu]
      ring
    have h1_sub_α : 1 - α ≤ t ^ 2 * ‖u‖ ^ 2 := by
      have hsub_eq : 1 - α = (s - 1) * α := by
        dsimp [α]; field_simp [(zero_lt_one.trans_le hs_ge1).ne']
      have hs_diff : s - 1 ≤ t ^ 2 * ‖u‖ ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 * ‖u‖ ^ 2 by positivity), hs_ge1]
      rw [hsub_eq]
      nlinarith only [hs_diff, hα_le1, hs_ge1]
    have hterm1 : (α - 1) ^ 2 * qxx ≤ t ^ 3 * D := by
      have hsq : (α - 1) ^ 2 ≤ t ^ 4 * ‖u‖ ^ 4 := by
        have : (α - 1) ^ 2 = (1 - α) ^ 2 := by ring
        rw [this]
        nlinarith only [sub_nonneg.mpr hα_le1, h1_sub_α]
      have hq1 : (α - 1) ^ 2 * qxx ≤ (t ^ 4 * ‖u‖ ^ 4) * |qxx| := by
        have hqxx_le : qxx ≤ |qxx| := le_abs_self qxx
        nlinarith only [hsq, hqxx_le, sq_nonneg (α - 1), abs_nonneg qxx]
      have hq2 : (t ^ 4 * ‖u‖ ^ 4) * |qxx| ≤ t ^ 3 * (‖u‖ ^ 4 * |qxx|) := by
        have ht4 : t ^ 4 ≤ t ^ 3 := by
          have : t ^ 4 = t ^ 3 * t := by ring
          rw [this]
          nlinarith only [ht_pos, ht_le1, pow_pos ht_pos 3]
        have hfac : 0 ≤ ‖u‖ ^ 4 * |qxx| := by positivity
        nlinarith only [ht4, hfac]
      have hq3 : t ^ 3 * (‖u‖ ^ 4 * |qxx|) ≤ t ^ 3 * D := by
        have hleD : ‖u‖ ^ 4 * |qxx| ≤ D := by
          dsimp [D]
          linarith only [mul_nonneg (sq_nonneg ‖u‖) (abs_nonneg qxu)]
        exact mul_le_mul_of_nonneg_left hleD (pow_pos ht_pos 3).le
      linarith only [hq1, hq2, hq3]
    have hterm2 : 2 * (α - 1) * (α * t) * qxu ≤ 2 * t ^ 3 * D := by
      have habs : 2 * (α - 1) * (α * t) * qxu ≤ 2 * (1 - α) * (α * t) * |qxu| := by
        have : 2 * (α - 1) * (α * t) * qxu = -(2 * (1 - α) * (α * t) * qxu) := by ring
        rw [this]
        have hnn : 0 ≤ 2 * (1 - α) * (α * t) := by positivity
        nlinarith only [hnn, neg_abs_le qxu]
      have hq1 : 2 * (1 - α) * (α * t) * |qxu| ≤ 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| := by
        have h1 : (1 - α) * α ≤ t ^ 2 * ‖u‖ ^ 2 := by
          nlinarith only [h1_sub_α, hα_le1, sub_nonneg.mpr hα_le1]
        have hfac : 0 ≤ 2 * t * |qxu| := by positivity
        have heq : 2 * (1 - α) * (α * t) * |qxu| = (2 * t * |qxu|) * ((1 - α) * α) := by ring
        have heq' : 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| =
            (2 * t * |qxu|) * (t ^ 2 * ‖u‖ ^ 2) := by ring
        rw [heq, heq']
        nlinarith only [h1, hfac]
      have hq2 : 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| ≤ 2 * t ^ 3 * D := by
        have hleD : ‖u‖ ^ 2 * |qxu| ≤ D := by
          dsimp [D]
          linarith only [mul_nonneg (pow_nonneg (norm_nonneg u) 4) (abs_nonneg qxx)]
        have heq : 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| = 2 * t ^ 3 * (‖u‖ ^ 2 * |qxu|) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hleD (by positivity)
      linarith only [habs, hq1, hq2]
    have hterm3 : (α * t) ^ 2 * quu ≤ (1 / 4) * t ^ 2 * quu := by
      have hsq : (1 / 4) * t ^ 2 ≤ (α * t) ^ 2 := by
        have h1 : (1 / 4 : ℝ) ≤ α ^ 2 := by nlinarith only [hα_ge_half]
        have h2 : (α * t) ^ 2 = α ^ 2 * t ^ 2 := by ring
        rw [h2]
        nlinarith only [h1, sq_pos_of_pos ht_pos]
      nlinarith only [hsq, hquu_neg]
    have htD : t * D ≤ (-quu) / 16 := by
      have hmin_r : t ≤ (-quu) / (16 * D) := min_le_right _ _
      have h1 : t * (16 * D) ≤ -quu := (le_div_iff₀ (by positivity)).mp hmin_r
      linarith only [h1]
    have hneg_quad : dotProduct (y.ofLp - x.ofLp) (B.mulVec (y.ofLp - x.ofLp)) < 0 := by
      rw [hquad_exp]
      have hsum : (α - 1) ^ 2 * qxx + 2 * (α - 1) * (α * t) * qxu + (α * t) ^ 2 * quu ≤
          t ^ 2 * (3 * (t * D) + (1 / 4) * quu) := by linarith only [hterm1, hterm2, hterm3]
      have hbr : 3 * (t * D) + (1 / 4) * quu < 0 := by
        have h3 : 3 * (t * D) ≤ 3 * (-quu / 16) := mul_le_mul_of_nonneg_left htD (by norm_num)
        have h4 : 3 * (-quu / 16) + (1 / 4) * quu = quu / 16 := by ring
        have h5 : quu / 16 < 0 := by
          change quu < 0 at hquu_neg
          exact div_neg_of_neg_of_pos hquu_neg (by norm_num)
        linarith only [h3, h4, h5]
      have hprod_neg : t ^ 2 * (3 * (t * D) + (1 / 4) * quu) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hbr
      linarith only [hsum, hprod_neg]
    have hmin_y := hmin y hy_ball
    dsimp only [y] at hsub
    linarith only [hsub, hneg_quad, hmin_y]

/-- Necessity direction of Lemma 2.1. -/
lemma exists_kkt_ge_neg_minEig_of_isTrsGlobalMin [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {c : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : IsTrsGlobalMin H c x) :
    ∃ lam : ℝ, IsTrsKKT H c x lam ∧ -minEig H ≤ lam := by
  rcases hx with ⟨hx_ball, hmin⟩
  simp only [mem_unitBall_iff] at hx_ball
  rcases lt_or_eq_of_le hx_ball with hx_lt | hx_eq
  · exact ⟨0, interior_globalMin_kkt hH hx_lt hmin⟩
  · let lam : ℝ := -inner ℝ (trsGrad H c x) x
    have hstat : (H + lam • 1).mulVec x.ofLp = -c :=
      boundary_globalMin_stationarity hH hx_eq hmin
    have hlam_nonneg : 0 ≤ lam :=
      boundary_globalMin_lam_nonneg hH hstat hx_eq hmin
    refine ⟨lam, ?_, ?_⟩
    · rw [isTrsKKT_iff]
      exact ⟨hlam_nonneg, hstat, hx_eq.le, by simp [hx_eq]⟩
    · obtain ⟨v, hv_ne, hv⟩ := exists_eigenvector_minEig hH
      let w₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0
        apply hv_ne
        ext i; exact congrFun (congrArg WithLp.ofLp h0) i
      have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
      have hBv : (H + lam • 1).mulVec v = (minEig H + lam) • v := by
        rw [add_mulVec, smul_mulVec, one_mulVec, hv, add_smul]
      by_cases hwx : inner ℝ w₀ x = 0
      · have hnonneg := boundary_globalMin_tangent_second_order hH hstat hx_eq hmin w₀ hwx
        have hw₀_of : w₀.ofLp = v := rfl
        rw [hw₀_of, hBv, dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq] at hnonneg
        have hsum : 0 ≤ minEig H + lam := nonneg_of_mul_nonneg_left hnonneg (sq_pos_of_pos hw₀_pos)
        linarith
      · let β := (2 * inner ℝ w₀ x) / ‖w₀‖ ^ 2
        let y := x - β • w₀
        have hy_norm : ‖y‖ = 1 := by
          have hsq : ‖y‖ ^ 2 = 1 := by
            rw [norm_sub_sq_real, hx_eq, real_inner_smul_right, real_inner_comm, norm_smul,
              Real.norm_eq_abs, mul_pow, sq_abs]
            dsimp [β]
            field_simp [hw₀_pos.ne']
            ring
          nlinarith [norm_nonneg y]
        have hy_ball : y ∈ unitBall ι := by simp [hy_norm]
        have hsub := trsObj_sub_eq_of_shifted_stationarity hH hstat hx_eq y
        rw [hy_norm] at hsub
        have hyx_of : y.ofLp - x.ofLp = (-β) • v := by
          ext i; simp [y, w₀]
        rw [hyx_of, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hBv, dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq] at hsub
        have hβ_ne : β ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hwx) (sq_pos_of_pos hw₀_pos).ne'
        have hnn : 0 ≤ ((1 / 2) * β ^ 2 * ‖w₀‖ ^ 2) * (minEig H + lam) := by
          have : (1 / 2) * (-β * (-β * ((minEig H + lam) * ‖w₀‖ ^ 2))) =
              ((1 / 2) * β ^ 2 * ‖w₀‖ ^ 2) * (minEig H + lam) := by ring
          linarith [hmin y hy_ball]
        have hsum : 0 ≤ minEig H + lam := nonneg_of_mul_nonneg_right hnn (by positivity)
        linarith

/-- **Lemma 2.1**: `x*` is a global minimizer of `(TRS)` if and only if
there exists a unique `λ*` such that `(x*, λ*/2)` is a KKT point and `λ* ≥ -λ₁`. -/
theorem isTrsGlobalMin_iff_existsUnique_kkt [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrsGlobalMin H c x ↔ ∃! lam : ℝ, IsTrsKKT H c x lam ∧ -minEig H ≤ lam := by
  constructor
  · intro hx
    obtain ⟨lam, hKKT, hlam⟩ := exists_kkt_ge_neg_minEig_of_isTrsGlobalMin hH hx
    exact ⟨lam, ⟨hKKT, hlam⟩, fun lam' h' ↦ h'.1.unique_lam hKKT⟩
  · rintro ⟨lam, ⟨hKKT, hlam⟩, _⟩
    exact isTrsGlobalMin_of_kkt_ge_neg_minEig hH hKKT hlam

/-- In the easy case `c ∉ Range(H - λ₁ I)`, any global minimizer has KKT multiplier
strictly greater than `-λ₁` (Section 2.1). -/
theorem easyCase_imp_gt_neg_minEig [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} (heasy : IsEasyCase H c) {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hgmin : IsTrsGlobalMin H c x) (hKKT : IsTrsKKT H c x lam) :
    -minEig H < lam := by
  obtain ⟨lam₀, ⟨hKKT₀, hge⟩, _⟩ := (isTrsGlobalMin_iff_existsUnique_kkt hH c x).mp hgmin
  have hle : -minEig H ≤ lam := by
    have heq : lam = lam₀ := hKKT.unique_lam hKKT₀
    linarith
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    apply heasy
    refine ⟨-x.ofLp, ?_⟩
    have hstat := hKKT.stationarity
    rw [← heq] at hstat
    ext i
    have hi := congrFun hstat i
    simp only [add_mulVec, smul_mulVec, one_mulVec, neg_smul, neg_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hi
    simp only [sub_mulVec, smul_mulVec, one_mulVec, mulVec_neg, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith only [hi]
  · exact hlt

end GlobalOptimalityCondition

end Papers.arxiv_2207_05597

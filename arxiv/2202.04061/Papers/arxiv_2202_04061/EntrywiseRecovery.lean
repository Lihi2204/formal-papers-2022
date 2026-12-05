module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.BlockTermBounds
public import Papers.arxiv_2202_04061.ContourBound
public import Papers.arxiv_2202_04061.OrthogonalSeries
public import Papers.arxiv_2202_04061.ResidualBounds

/-!
# Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms

Main finite-sample and asymptotic $(2 \to \infty)$ subspace recovery guarantees for Joshua
Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent
Algorithms* (`arXiv:2202.04061v1`), formalized in Lean under standard Lean axioms:

1. **General five-error-term recovery (`thm1_finite_sample`, `thm1`)**: under dimension,
   sparsistency, sub-Gaussian noise, and eigenvalue-gap assumptions, the debiased two-stage
   estimator $\tilde U$ satisfies $\|\tilde U - U W_*\|_{2 \to \infty} \le C_K (\mathcal{E}_1 +
   \mathcal{E}_2 + \mathcal{E}_3 + \mathcal{E}_4 + \mathcal{E}_5)$ for the Frobenius-optimal
   Procrustes aligner $W_* \in \mathbb{O}(k)$ with failure probability at most
   $\delta + 19 p^{-4}$ (hence at most $\delta + p^{-2}$ for $p \ge 5$ and eventually along any
   high-dimensional sequence satisfying `SeqAssumptionDimensions`).
2. **Incoherent and well-conditioned specialization (`errTerms_sum_le_of_clarity`,
   `cor_finite_sample`, `cor`, `cor_bounded_cond`)**: under `AssumptionClarity`, the sum
   $\mathcal{E}_1 + \dots + \mathcal{E}_5$ simplifies to
   $O(\kappa^2 \sqrt{k \log(p) / n} + \kappa^3 s \log(p) / n)$, and to
   $O(\sqrt{k \log(p) / n} + s \log(p) / n)$ when $\kappa$ is bounded.

## Main declarations

* `Papers.arxiv_2202_04061.thm1Const`, `Papers.arxiv_2202_04061.thm1_finite_sample`,
  `Papers.arxiv_2202_04061.thm1`: general $(2 \to \infty)$ entrywise recovery bounds.
* `Papers.arxiv_2202_04061.clarityConst`, `Papers.arxiv_2202_04061.corConst`,
  `Papers.arxiv_2202_04061.errTerms_sum_le_of_clarity`,
  `Papers.arxiv_2202_04061.cor_finite_sample`, `Papers.arxiv_2202_04061.cor`,
  `Papers.arxiv_2202_04061.cor_bounded_cond`: incoherence/conditioning simplifications and main
  entrywise recovery theorems.

## Source correspondence

* `main.tex`,  (lines 423--436),
  (lines 601--616), assembly of  (lines 948--960), and deduction of
  (lines 1022--1063).

## Formalization Notes

* None in this module (note that in lines 426 and 432 of `main.tex`, the row index range of
  $\tilde U - U W_* \in \mathbb{R}^{p \times k}$ is printed as $1 \le i \le n$ rather than
  $1 \le i \le p$ as in line 604; `Matrix.maxRowEuclideanNorm` ranges over all `Fin p` rows).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Matrix $(2 \to \infty)$ Triangle Helpers and Asymptotic Sequence Lemmas -/

section Helpers

private lemma maxRowEuclideanNorm_add_le_aux {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm :=
  ((A + B).maxRowEuclideanNorm_le_iff_rowL2Norm
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)).mpr fun i ↦
    (Matrix.rowL2Norm_add_le A B i).trans
      (add_le_add (A.rowL2Norm_le_maxRowEuclideanNorm i) (B.rowL2Norm_le_maxRowEuclideanNorm i))

private lemma maxRowEuclideanNorm_neg_eq_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (-A).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  have hrow : ∀ i : m, (-A).rowL2Norm i = A.rowL2Norm i := fun i ↦ by
    refine (sq_eq_sq₀ ((-A).rowL2Norm_nonneg i) (A.rowL2Norm_nonneg i)).mp ?_
    rw [(-A).rowL2Norm_sq i, A.rowL2Norm_sq i]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  refine le_antisymm
    (((-A).maxRowEuclideanNorm_le_iff_rowL2Norm A.maxRowEuclideanNorm_nonneg).mpr fun i ↦
      (hrow i).trans_le (A.rowL2Norm_le_maxRowEuclideanNorm i))
    ((A.maxRowEuclideanNorm_le_iff_rowL2Norm (-A).maxRowEuclideanNorm_nonneg).mpr fun i ↦
      (hrow i).symm.trans_le ((-A).rowL2Norm_le_maxRowEuclideanNorm i))

private lemma maxRowEuclideanNorm_sub_le_aux {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A - B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [sub_eq_add_neg]
  exact (maxRowEuclideanNorm_add_le_aux A (-B)).trans_eq (by rw [maxRowEuclideanNorm_neg_eq_aux])

private lemma nineteen_inv_pow_four_le_inv_sq {p : ℕ} (hp5 : 5 ≤ p) :
    19 * ((p : ℝ) ^ 4)⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp5_r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have h19 : (19 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  calc 19 * ((p : ℝ) ^ 4)⁻¹
      ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 4)⁻¹ := mul_le_mul_of_nonneg_right h19 (by positivity)
    _ = ((p : ℝ) ^ 2)⁻¹ := by field_simp [hp_pos.ne']

/-- Under `SeqAssumptionDimensions n p k (fun m ↦ (J m).card)`, eventually $5 \le p_m$ and the
finite-sample `AssumptionDimensions (n m) (p m) (k m) (J m).card` holds. -/
theorem seqAssumptionDimensions_eventually_finite {n p k : ℕ → ℕ}
    (J : ∀ m, Finset (Fin (p m)))
    (hseq : SeqAssumptionDimensions n p k (fun m ↦ (J m).card)) :
    ∀ᶠ m in atTop, 5 ≤ p m ∧ AssumptionDimensions (n m) (p m) (k m) (J m).card := by
  obtain ⟨hbasic, hslog, hks⟩ := hseq
  have hev_ks : ∀ᶠ m in atTop, (k m : ℝ) / ((J m).card : ℝ) < 1 / 5 :=
    hks.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))
  have hev_slog : ∀ᶠ m in atTop, ((J m).card : ℝ) * Real.log (p m : ℝ) / (n m : ℝ) < 1 :=
    hslog.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev_ks, hev_slog] with m hkm hslm
  obtain ⟨hn, hp, hk1, hkle, hsle⟩ := hbasic m
  have hs_pos_nat : 0 < (J m).card := lt_of_lt_of_le (by omega) hkle
  have hs_pos : (0 : ℝ) < (J m).card := Nat.cast_pos.mpr hs_pos_nat
  have hk_ge1 : (1 : ℝ) ≤ k m := by exact_mod_cast hk1
  have hs_gt5 : (5 : ℝ) < (J m).card := by
    have h1 := (div_lt_iff₀ hs_pos).mp hkm
    linarith
  have hs_ge5 : 5 ≤ (J m).card := by
    have : 5 < (J m).card := by exact_mod_cast hs_gt5
    omega
  have hs_le_p : (J m).card ≤ p m := (J m).card_le_univ.trans_eq (Fintype.card_fin (p m))
  have hp5 : 5 ≤ p m := hs_ge5.trans hs_le_p
  have hn_pos : (0 : ℝ) < n m := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (p m : ℝ) := by linarith [half_le_log_of_two_le hp]
  have hs_ge4_r : (4 : ℝ) ≤ (J m).card := by exact_mod_cast (by omega : 4 ≤ (J m).card)
  have h4log : 4 * Real.log (p m : ℝ) ≤ (n m : ℝ) := by
    have hmul : 4 * Real.log (p m : ℝ) ≤ ((J m).card : ℝ) * Real.log (p m : ℝ) :=
      mul_le_mul_of_nonneg_right hs_ge4_r hlog_nn
    have hlt : ((J m).card : ℝ) * Real.log (p m : ℝ) < (n m : ℝ) :=
      (div_lt_one hn_pos).mp hslm
    linarith
  exact ⟨hp5, hn, hp, hk1, hkle, hsle, h4log⟩

end Helpers

/-! ### 2. Five-Error-Term Recovery Bounds (`thm1_finite_sample` and `thm1`) -/

section TheoremTwoGeneral

/-- Closed-form prefactor $C_K$ depending only on the sub-Gaussian parameter $K$ in the five-term
$(2 \to \infty)$ recovery bound (`thm1_finite_sample` and `thm1`). -/
def thm1Const (K : ℝ) : ℝ :=
  resBoundConstT1 K + 384 * specConcConst K ^ 2 + 336 * specConcConst K +
    4 * perpBoundConst K +
    4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K)

theorem thm1Const_def (K : ℝ) :
    thm1Const K =
      resBoundConstT1 K + 384 * specConcConst K ^ 2 + 336 * specConcConst K +
        4 * perpBoundConst K +
        4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) := by
  rw [thm1Const]

/-- Nonnegativity of `thm1Const K`. -/
theorem thm1Const_nonneg (K : ℝ) : 0 ≤ thm1Const K := by
  have hspec_nn : 0 ≤ specConcConst K := by rw [specConcConst_def]; positivity
  rw [thm1Const_def]
  linarith [resBoundConstT1_nonneg K, sq_nonneg (specConcConst K), perpBoundConst_nonneg K,
    blockBoundConstK1_nonneg K, blockBoundConstK2_nonneg K, blockBoundConstK3_nonneg K]

/-- Strict positivity of `thm1Const K` when $K > 0$. -/
theorem thm1Const_pos {K : ℝ} (hK : 0 < K) : 0 < thm1Const K := by
  have hspec_pos : 0 < specConcConst K := specConcConst_pos hK
  rw [thm1Const_def]
  linarith [resBoundConstT1_pos hK, sq_nonneg (specConcConst K), perpBoundConst_pos hK,
    blockBoundConstK1_pos hK, blockBoundConstK2_pos hK, blockBoundConstK3_pos hK]

private lemma errTerms_nonneg_of_gaps {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {n k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hp : 2 ≤ p) (hS : S.PosSemidef) (hlamk : 0 < eigenval S (k - 1))
    (hgap : 0 < eigenval S (k - 1) - eigenval S k) :
    0 ≤ errTerm1 S J n k U ∧ 0 ≤ errTerm2 S J n k U ∧ 0 ≤ errTerm3 S J n k U ∧
      0 ≤ errTerm4 S J n k ∧ 0 ≤ errTerm5 S J n k := by
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hS 0
  have hSk_nn : 0 ≤ eigenval S k := eigenval_nonneg_of_posSemidef hS k
  have hκ_nn : 0 ≤ reducedCondNum S k := by rw [reducedCondNum_def]; positivity
  have hU_nn : 0 ≤ U.maxRowEuclideanNorm := U.maxRowEuclideanNorm_nonneg
  have hmin_nn : 0 ≤ min (Real.sqrt (maxEntryNorm S))
      (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm) :=
    le_min (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hU_nn)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [errTerm1_def]; positivity
  · rw [errTerm2_def]; positivity
  · rw [errTerm3_def]; positivity
  · rw [errTerm4_def]; positivity
  · rw [errTerm5_def]; positivity

/-- **Finite-sample five-error-term $(2 \to \infty)$ recovery bound**: under
`AssumptionDimensions`, `AssumptionSparsistency`, `AssumptionRandomness`, and
`AssumptionEigenvalues`, there exists a measurable failure set `bad` of probability at most
$\delta + 19 p^{-4}$ (and at most $\delta + p^{-2}$ whenever $5 \le p$) outside which the
Frobenius-optimal Procrustes aligner $W_* = \mathrm{procrustesAligner}\,U_J\,\tilde U_J(\omega)
\in \mathbb{O}(k)$ satisfies
$\|\tilde U(\omega) - U W_*\|_{2 \to \infty} \le C_K (\mathcal{E}_1 + \mathcal{E}_2 +
\mathcal{E}_3 + \mathcal{E}_4 + \mathcal{E}_5)$, proved under standard Lean axioms. -/
theorem thm1_finite_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {δ K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hsp : AssumptionSparsistency P sparsePCA S Y J δ)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    ∃ bad : Set Ω, MeasurableSet bad ∧
      P.real bad ≤ δ + 19 * ((p : ℝ) ^ 4)⁻¹ ∧
      (5 ≤ p → P.real bad ≤ δ + ((p : ℝ) ^ 2)⁻¹ ∧ 1 - δ - ((p : ℝ) ^ 2)⁻¹ ≤ P.real badᶜ) ∧
      ∀ ω ∉ bad,
        let Wstar := procrustesAligner (restrictRows J U) (tildeUJ S Y J k ω)
        Wstar ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
          (tildeU sparsePCA S Y k ω - U * Wstar).maxRowEuclideanNorm ≤
            thm1Const K * (errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
              errTerm4 S J n k + errTerm5 S J n k) ∧
          subspaceDistTwoInfty (tildeU sparsePCA S Y k ω) U ≤
            thm1Const K * (errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
              errTerm4 S J n k + errTerm5 S J n k) := by
  have : IsProbabilityMeasure P := hrand.2.isProbabilityMeasure
  have ⟨hn, hp, hk1, hks, _, _⟩ := hdim
  obtain ⟨bad_T1, hm_T1, hp_T1, hbd_T1⟩ := lem_T1 hdim hrand heig
  have ⟨_, _, hbd_T2⟩ := lem_T2 hdim hrand heig
  have ⟨_, _, hbd_J1⟩ := lem_J1 hdim hrand heig
  have ⟨hm_perp, hp_perp, _, hbd_perp⟩ := lem_perp_bound_event hdim hrand heig
  obtain ⟨bad_K1, hm_K1, hp_K1, hbd_K1⟩ := lem_K1 hdim hrand heig
  obtain ⟨bad_K2, hm_K2, hp_K2, hbd_K2⟩ := lem_K2 hdim hrand heig
  obtain ⟨bad_K3, hm_K3, hp_K3, hbd_K3⟩ := lem_K3 hdim hrand heig
  let bad_sp : Set Ω := {ω | sparsePCA (sampleCov S Y ω) ≠ J}
  let bad_p := perpBadEvent K S Y J k U
  let bad : Set Ω := bad_sp ∪ bad_T1 ∪ bad_p ∪ bad_K1 ∪ bad_K2 ∪ bad_K3
  have hm_bad : MeasurableSet bad :=
    ((((hsp.1.union hm_T1).union hm_perp).union hm_K1).union hm_K2).union hm_K3
  have hp_bad : P.real bad ≤ δ + 19 * ((p : ℝ) ^ 4)⁻¹ := by
    have u5 := measureReal_union_le (μ := P)
      (bad_sp ∪ bad_T1 ∪ bad_p ∪ bad_K1 ∪ bad_K2) bad_K3
    have u4 := measureReal_union_le (μ := P)
      (bad_sp ∪ bad_T1 ∪ bad_p ∪ bad_K1) bad_K2
    have u3 := measureReal_union_le (μ := P) (bad_sp ∪ bad_T1 ∪ bad_p) bad_K1
    have u2 := measureReal_union_le (μ := P) (bad_sp ∪ bad_T1) bad_p
    have u1 := measureReal_union_le (μ := P) bad_sp bad_T1
    linarith [hsp.2]
  have hp5_imp : 5 ≤ p →
      P.real bad ≤ δ + ((p : ℝ) ^ 2)⁻¹ ∧ 1 - δ - ((p : ℝ) ^ 2)⁻¹ ≤ P.real badᶜ := fun hp5 ↦ by
    have hle2 : P.real bad ≤ δ + ((p : ℝ) ^ 2)⁻¹ :=
      hp_bad.trans (add_le_add le_rfl (nineteen_inv_pow_four_le_inv_sq hp5))
    have hc : P.real badᶜ = 1 - P.real bad := by
      rw [Measure.real, Measure.real, prob_compl_eq_one_sub hm_bad,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    exact ⟨hle2, by linarith⟩
  refine ⟨bad, hm_bad, hp_bad, hp5_imp, fun ω hω ↦ ?_⟩
  intro Wstar
  have hω_sp : ω ∉ bad_sp := fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hω_T1 : ω ∉ bad_T1 := fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hω_perp : ω ∉ bad_p := fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hω_K1 : ω ∉ bad_K1 := fun h ↦ hω (Or.inl (Or.inl (Or.inr h)))
  have hω_K2 : ω ∉ bad_K2 := fun h ↦ hω (Or.inl (Or.inr h))
  have hω_K3 : ω ∉ bad_K3 := fun h ↦ hω (Or.inr h)
  have hω_spec : ω ∉ spectralBadEvent K S Y J := (notMem_perpBadEvent_iff.mp hω_perp).1
  have hJ_eq : sparsePCA (sampleCov S Y ω) = J := not_ne_iff.mp hω_sp
  have hW_orth : Wstar ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    procrustesAligner_mem_orthogonalGroup (restrictRows J U) (tildeUJ S Y J k ω)
  have hrow_eq : (tildeU sparsePCA S Y k ω - U * Wstar).maxRowEuclideanNorm =
      (tildeUJ S Y J k ω - restrictRows J U * Wstar).maxRowEuclideanNorm := by
    rw [tildeU_eq_embedRows_of_support_eq sparsePCA S Y k hJ_eq,
      embedRows_sub_mul_maxRowEuclideanNorm hrand.1 (tildeUJ S Y J k ω) Wstar]
  let U_J := restrictRows J U
  let S_JJ := S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
  let hatS_JJ := (sampleCov S Y ω).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
  let Lam := topEigenDiag S k
  let tildeLam := topEigenDiag hatS_JJ k
  let S_perp := sigmaSubmatrixPerp S J k U
  have hdet := eigengaps_deterministic hk1 hrand.1 (sampleCov_isHermitian S Y ω)
    (notMem_spectralBadEvent_iff.mp hω_spec) heig.1 heig.2.1 heig.2.2
  have hgap_pos : 0 < eigenval S (k - 1) - eigenval S k := hdet.1
  have hlamk_pos : 0 < eigenval S (k - 1) := hdet.2.2.1
  have hhatJJ_psd : hatS_JJ.PosSemidef := (sampleCov_posSemidef S Y ω).submatrix Subtype.val
  have hlb : ∀ j : Fin k, eigenval S (k - 1) / 4 ≤ eigenval hatS_JJ j.val := fun j ↦
    hdet.2.2.2.2.2.1.trans (eigenval_antitone hhatJJ_psd (by have := j.isLt; omega))
  obtain ⟨htilde_unit, htilde_inv_norm, _⟩ :=
    topEigenDiag_inv_props (k := k) (A := hatS_JJ) (by positivity : 0 < eigenval S (k - 1) / 4) hlb
  have hUt_eig : hatS_JJ * tildeUJ S Y J k ω = tildeUJ S Y J k ω * tildeLam := by
    rw [tildeUJ_def]
    exact (isLeadingEigenframe_leadingEigenframe hhatJJ_psd.isHermitian
      (k := k) (by rw [Fintype.card_coe]; exact hks)).2.2
  have hdecomp := tildeU_sub_mul_procrustes_eq
    (hrand.1.1.isHermitian.submatrix (Subtype.val : J → Fin p))
    (restrictRows_isOrthonormalCols hrand.1)
    (by dsimp only [Lam]; rw [topEigenDiag_def, Matrix.diagonal_transpose] : Lamᵀ = Lam)
    (submatrix_mul_restrictRows_eq hrand.1) hUt_eig htilde_unit
  let T₁ := U_J * (Lam * U_Jᵀ * tildeUJ S Y J k ω - U_Jᵀ * tildeUJ S Y J k ω * tildeLam) *
    tildeLam⁻¹
  let T₂ := U_J * (Wstar - U_Jᵀ * tildeUJ S Y J k ω)
  let T₃ := U_J * U_Jᵀ * S_JJ * (tildeUJ S Y J k ω - U_J * U_Jᵀ * tildeUJ S Y J k ω) * tildeLam⁻¹
  let T₄ := (hatS_JJ - U_J * U_Jᵀ * S_JJ) * tildeUJ S Y J k ω * tildeLam⁻¹
  have htri_main : (tildeUJ S Y J k ω - U_J * Wstar).maxRowEuclideanNorm ≤
      T₃.maxRowEuclideanNorm + T₄.maxRowEuclideanNorm +
        T₁.maxRowEuclideanNorm + T₂.maxRowEuclideanNorm := by
    change (tildeUJ S Y J k ω -
      U_J * procrustesAligner U_J (tildeUJ S Y J k ω)).maxRowEuclideanNorm ≤ _
    rw [hdecomp]
    exact (maxRowEuclideanNorm_sub_le_aux (T₃ + T₄ + T₁) T₂).trans
      (add_le_add
        ((maxRowEuclideanNorm_add_le_aux (T₃ + T₄) T₁).trans
          (add_le_add (maxRowEuclideanNorm_add_le_aux T₃ T₄) le_rfl))
        le_rfl)
  have hSJJ_split : S_JJ = U_J * Lam * U_Jᵀ + S_perp := by
    dsimp only [S_JJ, U_J, Lam, S_perp]; rw [sigmaSubmatrixPerp_def]; abel
  have hT4_split := maxRowEuclideanNorm_T4_le (hatS_JJ := hatS_JJ)
    (Utilde_J := tildeUJ S Y J k ω) hSJJ_split (restrictRows_isOrthonormalCols hrand.1)
    (sigmaSubmatrixPerp_props hrand.1).2.2.1 (by positivity : 0 < eigenval S (k - 1) / 4)
    htilde_inv_norm
  have hJ1_blocks : (hatS_JJ - S_JJ) * tildeUJ S Y J k ω =
      blockTermK1 S Y J k ω + blockTermK2 S Y J k ω +
        blockTermK3 S Y J k ω + blockTermK4 S Y J k ω := by
    have hsub_eq : hatS_JJ - S_JJ =
        (sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) := by
      ext i j; simp [hatS_JJ, S_JJ]
    rw [hsub_eq]
    exact submatrix_sampleCov_sub_mul_tildeUJ_eq_sum_blocks hrand.1.1 Y J k ω
  have hJ1_tri : ((hatS_JJ - S_JJ) * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
      (blockTermK1 S Y J k ω).maxRowEuclideanNorm +
        (blockTermK2 S Y J k ω).maxRowEuclideanNorm +
        (blockTermK3 S Y J k ω).maxRowEuclideanNorm +
        (blockTermK4 S Y J k ω).maxRowEuclideanNorm := by
    rw [hJ1_blocks]
    exact (maxRowEuclideanNorm_add_le_aux _ _).trans
      (add_le_add
        ((maxRowEuclideanNorm_add_le_aux _ _).trans
          (add_le_add (maxRowEuclideanNorm_add_le_aux _ _) le_rfl))
        le_rfl)
  have hb_T1 : T₁.maxRowEuclideanNorm ≤ resBoundConstT1 K * errTerm1 S J n k U := hbd_T1 ω hω_T1
  have hb_T2 : T₂.maxRowEuclideanNorm ≤ 384 * specConcConst K ^ 2 * errTerm2 S J n k U :=
    hbd_T2 ω hω_spec
  have hb_T3 : T₃.maxRowEuclideanNorm ≤ 336 * specConcConst K * errTerm3 S J n k U :=
    hbd_J1 ω hω_spec
  have hb_perp : (S_perp * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
      perpBoundConst K * (errTerm4 S J n k * eigenval S (k - 1)) := hbd_perp ω hω_perp
  have hb_K1 := (hbd_K1 ω hω_K1).2
  have hb_K2 := (hbd_K2 ω hω_K2).2
  have hb_K3 := (hbd_K3 ω hω_K3).2.2.1
  have hb_K4 := (hbd_K3 ω hω_K3).2.2.2
  have hJ1_le : ((hatS_JJ - S_JJ) * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
      (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) *
        (errTerm5 S J n k * eigenval S (k - 1)) := by
    linarith
  have hb_T4 : T₄.maxRowEuclideanNorm ≤
      4 * perpBoundConst K * errTerm4 S J n k +
        4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) *
          errTerm5 S J n k := by
    have hsum_le : ((hatS_JJ - S_JJ) * tildeUJ S Y J k ω).maxRowEuclideanNorm +
          (S_perp * tildeUJ S Y J k ω).maxRowEuclideanNorm ≤
        ((blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) * errTerm5 S J n k +
          perpBoundConst K * errTerm4 S J n k) * eigenval S (k - 1) := by
      linarith
    calc T₄.maxRowEuclideanNorm
        ≤ (eigenval S (k - 1) / 4)⁻¹ *
            (((hatS_JJ - S_JJ) * tildeUJ S Y J k ω).maxRowEuclideanNorm +
              (S_perp * tildeUJ S Y J k ω).maxRowEuclideanNorm) := hT4_split
      _ ≤ (eigenval S (k - 1) / 4)⁻¹ *
            (((blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) *
                errTerm5 S J n k + perpBoundConst K * errTerm4 S J n k) *
              eigenval S (k - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * perpBoundConst K * errTerm4 S J n k +
            4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) *
              errTerm5 S J n k := by
          field_simp [hlamk_pos.ne']; ring
  obtain ⟨he1, he2, he3, he4, he5⟩ := errTerms_nonneg_of_gaps hp hrand.1.1 hlamk_pos hgap_pos
  have hspec_nn : 0 ≤ specConcConst K := by rw [specConcConst_def]; positivity
  have h1_nn := resBoundConstT1_nonneg K
  have h2_nn : 0 ≤ 384 * specConcConst K ^ 2 := by positivity
  have h3_nn : 0 ≤ 336 * specConcConst K := by positivity
  have h4_nn : 0 ≤ 4 * perpBoundConst K := by linarith [perpBoundConst_nonneg K]
  have h5_nn : 0 ≤ 4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) := by
    linarith [blockBoundConstK1_nonneg K, blockBoundConstK2_nonneg K, blockBoundConstK3_nonneg K]
  have hfinal : (tildeU sparsePCA S Y k ω - U * Wstar).maxRowEuclideanNorm ≤
      thm1Const K * (errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
        errTerm4 S J n k + errTerm5 S J n k) := by
    rw [hrow_eq, thm1Const_def]
    have hsum4 : T₃.maxRowEuclideanNorm + T₄.maxRowEuclideanNorm +
          T₁.maxRowEuclideanNorm + T₂.maxRowEuclideanNorm ≤
        resBoundConstT1 K * errTerm1 S J n k U +
          384 * specConcConst K ^ 2 * errTerm2 S J n k U +
          336 * specConcConst K * errTerm3 S J n k U +
          4 * perpBoundConst K * errTerm4 S J n k +
          4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) *
            errTerm5 S J n k := by linarith
    refine htri_main.trans (hsum4.trans ?_)
    have hc1 : resBoundConstT1 K ≤ thm1Const K := by rw [thm1Const_def]; linarith
    have hc2 : 384 * specConcConst K ^ 2 ≤ thm1Const K := by rw [thm1Const_def]; linarith
    have hc3 : 336 * specConcConst K ≤ thm1Const K := by rw [thm1Const_def]; linarith
    have hc4 : 4 * perpBoundConst K ≤ thm1Const K := by rw [thm1Const_def]; linarith
    have hc5 : 4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) ≤
        thm1Const K := by rw [thm1Const_def]; linarith
    rw [← thm1Const_def]
    calc resBoundConstT1 K * errTerm1 S J n k U +
            384 * specConcConst K ^ 2 * errTerm2 S J n k U +
            336 * specConcConst K * errTerm3 S J n k U +
            4 * perpBoundConst K * errTerm4 S J n k +
            4 * (blockBoundConstK1 K + blockBoundConstK2 K + 2 * blockBoundConstK3 K) *
              errTerm5 S J n k
        ≤ thm1Const K * errTerm1 S J n k U +
            thm1Const K * errTerm2 S J n k U +
            thm1Const K * errTerm3 S J n k U +
            thm1Const K * errTerm4 S J n k +
            thm1Const K * errTerm5 S J n k :=
          add_le_add
            (add_le_add
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_right hc1 he1)
                  (mul_le_mul_of_nonneg_right hc2 he2))
                (mul_le_mul_of_nonneg_right hc3 he3))
              (mul_le_mul_of_nonneg_right hc4 he4))
            (mul_le_mul_of_nonneg_right hc5 he5)
      _ = thm1Const K * (errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
            errTerm4 S J n k + errTerm5 S J n k) := by ring
  have hdist : subspaceDistTwoInfty (tildeU sparsePCA S Y k ω) U ≤
      (tildeU sparsePCA S Y k ω - U * Wstar).maxRowEuclideanNorm :=
    csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact Matrix.maxRowEuclideanNorm_nonneg _⟩
      ⟨Wstar, hW_orth, rfl⟩
  exact ⟨hW_orth, hfinal, hdist.trans hfinal⟩

/-- **Asymptotic sequence five-error-term $(2 \to \infty)$ recovery bound**: along any sequence of
Sparse PCA problems satisfying `SeqAssumptionDimensions`, `AssumptionSparsistency`,
`AssumptionRandomness` (with uniform sub-Gaussian parameter $K$), and `AssumptionEigenvalues`, for
all sufficiently large $m$, with probability at least $1 - \delta_m - p_m^{-2}$ there exists an
orthogonal matrix $W_* \in \mathbb{O}(k_m)$ such that
$\|\tilde U_m - U_m W_*\|_{2 \to \infty} \le C_K (\mathcal{E}_1 + \mathcal{E}_2 + \mathcal{E}_3 +
\mathcal{E}_4 + \mathcal{E}_5)$, proved under standard Lean axioms. -/
theorem thm1 {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p k : ℕ → ℕ}
    {sparsePCA : ∀ m, Matrix (Fin (p m)) (Fin (p m)) ℝ → Finset (Fin (p m))}
    {S : ∀ m, Matrix (Fin (p m)) (Fin (p m)) ℝ}
    {J : ∀ m, Finset (Fin (p m))}
    {U : ∀ m, Matrix (Fin (p m)) (Fin (k m)) ℝ}
    {Y : ∀ m, Fin (n m) → Fin (p m) → Ω m → ℝ}
    {δ : ℕ → ℝ} {K ε : ℝ}
    (hdim : SeqAssumptionDimensions n p k (fun m ↦ (J m).card))
    (hsp : ∀ᶠ m in atTop, AssumptionSparsistency (P m) (sparsePCA m) (S m) (Y m) (J m) (δ m))
    (hrand : ∀ᶠ m in atTop, AssumptionRandomness (P m) K (S m) (J m) (k m) (U m) (Y m))
    (heig : ∀ᶠ m in atTop,
      AssumptionEigenvalues (S m) (k m) (spectralConcRadius K (S m) (J m) (n m)) ε) :
    ∀ᶠ m in atTop, ∃ bad : Set (Ω m), MeasurableSet bad ∧
      (P m).real bad ≤ δ m + ((p m : ℝ) ^ 2)⁻¹ ∧
      1 - δ m - ((p m : ℝ) ^ 2)⁻¹ ≤ (P m).real badᶜ ∧
      ∀ ω ∉ bad, ∃ Wstar ∈ Matrix.orthogonalGroup (Fin (k m)) ℝ,
        (tildeU (sparsePCA m) (S m) (Y m) (k m) ω - U m * Wstar).maxRowEuclideanNorm ≤
          thm1Const K * (errTerm1 (S m) (J m) (n m) (k m) (U m) +
            errTerm2 (S m) (J m) (n m) (k m) (U m) +
            errTerm3 (S m) (J m) (n m) (k m) (U m) +
            errTerm4 (S m) (J m) (n m) (k m) +
            errTerm5 (S m) (J m) (n m) (k m)) := by
  filter_upwards [seqAssumptionDimensions_eventually_finite J hdim, hsp, hrand, heig]
    with m ⟨hp5, hdim_m⟩ hsp_m hrand_m heig_m
  obtain ⟨bad, hm, _, hp5_imp, hbd⟩ := thm1_finite_sample hdim_m hsp_m hrand_m heig_m
  obtain ⟨hle2, hcompl⟩ := hp5_imp hp5
  refine ⟨bad, hm, hle2, hcompl, fun ω hω ↦ ?_⟩
  obtain ⟨hW, hrow, _⟩ := hbd ω hω
  exact ⟨procrustesAligner (restrictRows (J m) (U m)) (tildeUJ (S m) (Y m) (J m) (k m) ω),
    hW, hrow⟩

end TheoremTwoGeneral

/-! ### 3. Incoherence & Conditioning Simplification and Main Recovery Theorems -/

section TheoremOneMain

/-- Polynomial prefactor $c_{\mathrm{inc}}^2 + 6 c_{\mathrm{inc}} + 3$ simplifying
$\mathcal{E}_1 + \dots + \mathcal{E}_5$ under `AssumptionClarity`. -/
def clarityConst (c_inc : ℝ) : ℝ := c_inc ^ 2 + 6 * c_inc + 3

theorem clarityConst_def (c_inc : ℝ) : clarityConst c_inc = c_inc ^ 2 + 6 * c_inc + 3 := by
  rw [clarityConst]

/-- Closed-form prefactor `thm1Const K * clarityConst c_inc` for the main $(2 \to \infty)$
recovery bound under `AssumptionClarity` (`cor_finite_sample` and `cor`). -/
def corConst (K c_inc : ℝ) : ℝ := thm1Const K * clarityConst c_inc

theorem corConst_def (K c_inc : ℝ) : corConst K c_inc = thm1Const K * clarityConst c_inc := by
  rw [corConst]

/-- Strict positivity of `corConst K c_inc` whenever $K > 0$ and $c_{\mathrm{inc}} > 0$. -/
theorem corConst_pos {K c_inc : ℝ} (hK : 0 < K) (hc : 0 < c_inc) : 0 < corConst K c_inc := by
  rw [corConst_def, clarityConst_def]
  exact mul_pos (thm1Const_pos hK) (by positivity)

/-- Under `AssumptionDimensions`, `IsSparseLeadingEigenframe`, and `AssumptionClarity`, the
reduced condition number satisfies $1 \le \mathrm{reducedCondNum}\,\Sigma\,k \le \kappa$ (hence
$1 \le \kappa$), and the five error terms satisfy
$\mathcal{E}_1 + \mathcal{E}_2 + \mathcal{E}_3 + \mathcal{E}_4 + \mathcal{E}_5 \le
\mathrm{clarityConst}(c_{\mathrm{inc}}) (\kappa^2 \sqrt{k \log(p)/n} + \kappa^3 |J| \log(p)/n)$,
proved under standard Lean axioms. -/
theorem errTerms_sum_le_of_clarity {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {c_inc lam κ : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hU : IsSparseLeadingEigenframe S J k U)
    (hclar : AssumptionClarity S J k U c_inc lam κ) :
    1 ≤ κ ∧
      errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
          errTerm4 S J n k + errTerm5 S J n k ≤
        clarityConst c_inc *
          (κ ^ 2 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
            κ ^ 3 * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
  obtain ⟨hn, hp, hk1, hks, _, _⟩ := hdim
  obtain ⟨hlam_pos, hc_pos, hU_inc, hk_le_s, hSk_le, hlam_le_Skm1, hS0_le⟩ := hclar
  have hSkm1_le_S0 : eigenval S (k - 1) ≤ eigenval S 0 :=
    eigenval_antitone hU.1 (Nat.zero_le _)
  have hSkm1_pos : 0 < eigenval S (k - 1) := lt_of_lt_of_le hlam_pos hlam_le_Skm1
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hU.1 0
  have hSk_nn : 0 ≤ eigenval S k := eigenval_nonneg_of_posSemidef hU.1 k
  have hκ_ge1 : 1 ≤ κ := by
    have : lam ≤ κ * lam := hlam_le_Skm1.trans (hSkm1_le_S0.trans hS0_le)
    nlinarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge1
  have hrc_nn : 0 ≤ reducedCondNum S k := by rw [reducedCondNum_def]; positivity
  have hrc_le : reducedCondNum S k ≤ κ := by
    rw [reducedCondNum_def, div_le_iff₀ hSkm1_pos]
    exact hS0_le.trans (mul_le_mul_of_nonneg_left hlam_le_Skm1 hκ_pos.le)
  have hgap_ge : lam / 2 ≤ eigenval S (k - 1) - eigenval S k := by linarith
  have hgap_pos : 0 < eigenval S (k - 1) - eigenval S k := by linarith
  have hratio_gap : eigenval S 0 / (eigenval S (k - 1) - eigenval S k) ≤ 2 * κ := by
    rw [div_le_iff₀ hgap_pos]
    calc eigenval S 0 ≤ κ * lam := hS0_le
      _ = 2 * κ * (lam / 2) := by ring
      _ ≤ 2 * κ * (eigenval S (k - 1) - eigenval S k) :=
          mul_le_mul_of_nonneg_left hgap_ge (by positivity)
  have hratio_k : eigenval S k / eigenval S (k - 1) ≤ 1 := by
    rw [div_le_one hSkm1_pos]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr (lt_of_lt_of_le hk1 hks)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := by linarith [half_le_log_of_two_le hp]
  set r_root : ℝ := Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  set r_lin : ℝ := (J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)
  have hr_root_nn : 0 ≤ r_root := Real.sqrt_nonneg _
  have hr_lin_nn : 0 ≤ r_lin := by dsimp only [r_lin]; positivity
  have hks_sqrt_le1 : Real.sqrt ((k : ℝ) / (J.card : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one hs_pos).mpr (by exact_mod_cast hks)
  have hU_le_c : U.maxRowEuclideanNorm ≤ c_inc :=
    hU_inc.trans ((mul_le_mul_of_nonneg_left hks_sqrt_le1 hc_pos.le).trans_eq (mul_one _))
  have hκ2_le_κ3 : κ ^ 2 ≤ κ ^ 3 := by nlinarith [sq_nonneg κ]
  have hκ1_le_κ2 : κ ≤ κ ^ 2 := by nlinarith
  have he1 : errTerm1 S J n k U ≤
      2 * c_inc * κ ^ 3 * r_lin + c_inc ^ 2 * κ ^ 2 * r_root := by
    rw [errTerm1_def]
    have hp1 : (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          r_lin * U.maxRowEuclideanNorm ≤ 2 * c_inc * κ ^ 3 * r_lin := by
      have hfac : reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k) ≤
          2 * κ ^ 2 := by
        rw [mul_div_assoc]
        calc reducedCondNum S k * (eigenval S 0 / (eigenval S (k - 1) - eigenval S k))
            ≤ κ * (2 * κ) := mul_le_mul hrc_le hratio_gap (by positivity) hκ_pos.le
          _ = 2 * κ ^ 2 := by ring
      calc (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
              r_lin * U.maxRowEuclideanNorm
          ≤ (2 * κ ^ 2) * r_lin * c_inc :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hr_lin_nn) hU_le_c
              U.maxRowEuclideanNorm_nonneg (by positivity)
        _ = 2 * c_inc * κ ^ 2 * r_lin := by ring
        _ ≤ 2 * c_inc * κ ^ 3 * r_lin :=
            mul_le_mul_of_nonneg_right (by nlinarith) hr_lin_nn
    have hp2 : reducedCondNum S k * (k : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) *
          U.maxRowEuclideanNorm ≤ c_inc ^ 2 * κ ^ 2 * r_root := by
      have hkU : (k : ℝ) * U.maxRowEuclideanNorm ≤ c_inc ^ 2 * Real.sqrt (k : ℝ) := by
        have hdiv_s : (k : ℝ) / Real.sqrt (J.card : ℝ) ≤ c_inc :=
          (div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)).mpr hk_le_s
        have hks_split : Real.sqrt ((k : ℝ) / (J.card : ℝ)) =
            Real.sqrt (k : ℝ) / Real.sqrt (J.card : ℝ) := Real.sqrt_div hk_pos.le _
        have hku1 : (k : ℝ) * U.maxRowEuclideanNorm ≤
            c_inc * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.sqrt (J.card : ℝ)) := by
          calc (k : ℝ) * U.maxRowEuclideanNorm
              ≤ (k : ℝ) * (c_inc * (Real.sqrt (k : ℝ) / Real.sqrt (J.card : ℝ))) :=
                mul_le_mul_of_nonneg_left (hks_split ▸ hU_inc) hk_pos.le
            _ = c_inc * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.sqrt (J.card : ℝ)) := by ring
        calc (k : ℝ) * U.maxRowEuclideanNorm
            ≤ c_inc * Real.sqrt (k : ℝ) * c_inc :=
              hku1.trans (mul_le_mul_of_nonneg_left hdiv_s (by positivity))
          _ = c_inc ^ 2 * Real.sqrt (k : ℝ) := by ring
      have hsqrt_k : Real.sqrt (k : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) = r_root := by
        dsimp only [r_root]
        rw [← Real.sqrt_mul hk_pos.le, mul_div_assoc]
      calc reducedCondNum S k * (k : ℝ) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) *
              U.maxRowEuclideanNorm
          = reducedCondNum S k * ((k : ℝ) * U.maxRowEuclideanNorm) *
              Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) := by ring
        _ ≤ κ * (c_inc ^ 2 * Real.sqrt (k : ℝ)) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hrc_le hkU (mul_nonneg hk_pos.le U.maxRowEuclideanNorm_nonneg) hκ_pos.le)
              (Real.sqrt_nonneg _)
        _ = c_inc ^ 2 * κ * r_root := by rw [← hsqrt_k]; ring
        _ ≤ c_inc ^ 2 * κ ^ 2 * r_root :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c_inc]) hr_root_nn
    linarith
  have he2 : errTerm2 S J n k U ≤ 4 * c_inc * κ ^ 3 * r_lin := by
    rw [errTerm2_def, ← div_pow]
    have hsq_gap : (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) ^ 2 ≤ 4 * κ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hratio_gap 2).trans_eq (by ring)
    calc (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) ^ 2 * r_lin * U.maxRowEuclideanNorm
        ≤ (4 * κ ^ 2) * r_lin * c_inc :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsq_gap hr_lin_nn) hU_le_c
            U.maxRowEuclideanNorm_nonneg (by positivity)
      _ = 4 * c_inc * κ ^ 2 * r_lin := by ring
      _ ≤ 4 * c_inc * κ ^ 3 * r_lin :=
          mul_le_mul_of_nonneg_right (by nlinarith) hr_lin_nn
  have he3 : errTerm3 S J n k U ≤ 2 * c_inc * κ ^ 2 * r_root := by
    rw [errTerm3_def]
    have hmin_le : min (Real.sqrt (maxEntryNorm S))
        (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm) ≤
        Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm := min_le_right _ _
    have hprod_sqrt : Real.sqrt r_lin * Real.sqrt ((k : ℝ) / (J.card : ℝ)) = r_root := by
      dsimp only [r_lin, r_root]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hs_pos.ne']
    have hmid : (reducedCondNum S k * Real.sqrt (eigenval S 0) /
          (eigenval S (k - 1) - eigenval S k)) *
          (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm) =
        reducedCondNum S k * (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          U.maxRowEuclideanNorm := by
      have hsq0 : Real.sqrt (eigenval S 0) * Real.sqrt (eigenval S 0) = eigenval S 0 :=
        Real.mul_self_sqrt hS0_nn
      calc (reducedCondNum S k * Real.sqrt (eigenval S 0) /
              (eigenval S (k - 1) - eigenval S k)) *
              (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm)
          = reducedCondNum S k *
              ((Real.sqrt (eigenval S 0) * Real.sqrt (eigenval S 0)) /
                (eigenval S (k - 1) - eigenval S k)) * U.maxRowEuclideanNorm := by ring
        _ = reducedCondNum S k * (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
              U.maxRowEuclideanNorm := by rw [hsq0]
    have hfac2 : reducedCondNum S k * (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
          U.maxRowEuclideanNorm ≤ 2 * c_inc * κ ^ 2 * Real.sqrt ((k : ℝ) / (J.card : ℝ)) := by
      calc reducedCondNum S k * (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
              U.maxRowEuclideanNorm
          ≤ (κ * (2 * κ)) * (c_inc * Real.sqrt ((k : ℝ) / (J.card : ℝ))) :=
            mul_le_mul (mul_le_mul hrc_le hratio_gap (by positivity) hκ_pos.le) hU_inc
              U.maxRowEuclideanNorm_nonneg (by positivity)
        _ = 2 * c_inc * κ ^ 2 * Real.sqrt ((k : ℝ) / (J.card : ℝ)) := by ring
    calc Real.sqrt r_lin *
            (reducedCondNum S k * Real.sqrt (eigenval S 0) /
              (eigenval S (k - 1) - eigenval S k)) *
            min (Real.sqrt (maxEntryNorm S))
              (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm)
        ≤ Real.sqrt r_lin *
            ((reducedCondNum S k * Real.sqrt (eigenval S 0) /
                (eigenval S (k - 1) - eigenval S k)) *
              (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmin_le (by positivity)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt r_lin * (2 * c_inc * κ ^ 2 * Real.sqrt ((k : ℝ) / (J.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmid ▸ hfac2) (Real.sqrt_nonneg _)
      _ = 2 * c_inc * κ ^ 2 * (Real.sqrt r_lin * Real.sqrt ((k : ℝ) / (J.card : ℝ))) := by ring
      _ = 2 * c_inc * κ ^ 2 * r_root := by rw [hprod_sqrt]
  have he4 : errTerm4 S J n k ≤ κ ^ 2 * r_root + κ ^ 3 * r_lin := by
    rw [errTerm4_def]
    have hp4a : (eigenval S k / eigenval S (k - 1)) * reducedCondNum S k ^ 2 * r_root ≤
        κ ^ 2 * r_root :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul hratio_k (pow_le_pow_left₀ hrc_nn hrc_le 2) (sq_nonneg _) zero_le_one).trans_eq
          (one_mul _)) hr_root_nn
    have hp4b : (eigenval S k / eigenval S (k - 1)) * reducedCondNum S k ^ 3 * r_lin ≤
        κ ^ 3 * r_lin :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul hratio_k (pow_le_pow_left₀ hrc_nn hrc_le 3) (pow_nonneg hrc_nn 3)
          zero_le_one).trans_eq (one_mul _)) hr_lin_nn
    linarith
  have he5 : errTerm5 S J n k ≤ 2 * κ ^ 3 * r_lin + κ ^ 2 * r_root := by
    rw [errTerm5_def]
    have hp5a : (reducedCondNum S k * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) * r_lin ≤
        2 * κ ^ 3 * r_lin := by
      rw [mul_div_assoc]
      calc reducedCondNum S k * (eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) * r_lin
          ≤ (κ * (2 * κ)) * r_lin :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hrc_le hratio_gap (by positivity) hκ_pos.le) hr_lin_nn
        _ = 2 * κ ^ 2 * r_lin := by ring
        _ ≤ 2 * κ ^ 3 * r_lin := mul_le_mul_of_nonneg_right (by nlinarith) hr_lin_nn
    have hp5b : reducedCondNum S k * r_root ≤ κ ^ 2 * r_root :=
      mul_le_mul_of_nonneg_right (hrc_le.trans hκ1_le_κ2) hr_root_nn
    linarith
  refine ⟨hκ_ge1, ?_⟩
  rw [clarityConst_def]
  have hsum : errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
        errTerm4 S J n k + errTerm5 S J n k ≤
      (c_inc ^ 2 + 2 * c_inc + 2) * (κ ^ 2 * r_root) +
        (6 * c_inc + 3) * (κ ^ 3 * r_lin) := by linarith
  refine hsum.trans ?_
  have hc_a : c_inc ^ 2 + 2 * c_inc + 2 ≤ c_inc ^ 2 + 6 * c_inc + 3 := by linarith
  have hc_b : 6 * c_inc + 3 ≤ c_inc ^ 2 + 6 * c_inc + 3 := by linarith [sq_nonneg c_inc]
  calc (c_inc ^ 2 + 2 * c_inc + 2) * (κ ^ 2 * r_root) + (6 * c_inc + 3) * (κ ^ 3 * r_lin)
      ≤ (c_inc ^ 2 + 6 * c_inc + 3) * (κ ^ 2 * r_root) +
          (c_inc ^ 2 + 6 * c_inc + 3) * (κ ^ 3 * r_lin) :=
        add_le_add (mul_le_mul_of_nonneg_right hc_a (mul_nonneg (sq_nonneg κ) hr_root_nn))
          (mul_le_mul_of_nonneg_right hc_b (mul_nonneg (pow_nonneg hκ_pos.le 3) hr_lin_nn))
    _ = (c_inc ^ 2 + 6 * c_inc + 3) * (κ ^ 2 * r_root + κ ^ 3 * r_lin) := by ring

/-- **Main finite-sample $(2 \to \infty)$ recovery theorem**: under `AssumptionDimensions`,
`AssumptionSparsistency`, `AssumptionRandomness`, `AssumptionEigenvalues`, and `AssumptionClarity`,
outside a measurable failure set of probability at most $\delta + 19 p^{-4}$ (hence at most
$\delta + p^{-2}$ whenever $5 \le p$), the Frobenius-optimal Procrustes aligner
$W_* \in \mathbb{O}(k)$ satisfies
$\|\tilde U(\omega) - U W_*\|_{2 \to \infty} \le \mathrm{corConst}(K, c_{\mathrm{inc}})
(\kappa^2 \sqrt{k \log(p)/n} + \kappa^3 |J| \log(p)/n)$, proved under standard Lean axioms. -/
theorem cor_finite_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p k : ℕ}
    {sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ}
    {Y : Fin n → Fin p → Ω → ℝ} {δ K ε c_inc lam κ : ℝ}
    (hdim : AssumptionDimensions n p k J.card)
    (hsp : AssumptionSparsistency P sparsePCA S Y J δ)
    (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε)
    (hclar : AssumptionClarity S J k U c_inc lam κ) :
    ∃ bad : Set Ω, MeasurableSet bad ∧
      P.real bad ≤ δ + 19 * ((p : ℝ) ^ 4)⁻¹ ∧
      (5 ≤ p → P.real bad ≤ δ + ((p : ℝ) ^ 2)⁻¹ ∧ 1 - δ - ((p : ℝ) ^ 2)⁻¹ ≤ P.real badᶜ) ∧
      ∀ ω ∉ bad,
        let Wstar := procrustesAligner (restrictRows J U) (tildeUJ S Y J k ω)
        Wstar ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
          (tildeU sparsePCA S Y k ω - U * Wstar).maxRowEuclideanNorm ≤
            corConst K c_inc *
              (κ ^ 2 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
                κ ^ 3 * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ∧
          subspaceDistTwoInfty (tildeU sparsePCA S Y k ω) U ≤
            corConst K c_inc *
              (κ ^ 2 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
                κ ^ 3 * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
  obtain ⟨bad, hm, hp4, hp5, hbd⟩ := thm1_finite_sample hdim hsp hrand heig
  have hclar_bd := (errTerms_sum_le_of_clarity hdim hrand.1 hclar).2
  refine ⟨bad, hm, hp4, hp5, fun ω hω ↦ ?_⟩
  obtain ⟨hW, hrow, hdist⟩ := hbd ω hω
  have hstep : thm1Const K * (errTerm1 S J n k U + errTerm2 S J n k U + errTerm3 S J n k U +
        errTerm4 S J n k + errTerm5 S J n k) ≤
      corConst K c_inc *
        (κ ^ 2 * Real.sqrt ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
          κ ^ 3 * ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))) := by
    rw [corConst_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hclar_bd (thm1Const_nonneg K)
  exact ⟨hW, hrow.trans hstep, hdist.trans hstep⟩

/-- **Main asymptotic $(2 \to \infty)$ recovery theorem**: along any sequence satisfying
`SeqAssumptionDimensions`, `AssumptionSparsistency`, `AssumptionRandomness` (with uniform
sub-Gaussian parameter $K$), `AssumptionEigenvalues`, and `AssumptionClarity` (with uniform
incoherence constant $c_{\mathrm{inc}}$), eventually with probability at least
$1 - \delta_m - p_m^{-2}$ there exists $W_* \in \mathbb{O}(k_m)$ such that
$\|\tilde U_m - U_m W_*\|_{2 \to \infty} \le \mathrm{corConst}(K, c_{\mathrm{inc}})
(\kappa_m^2 \sqrt{k_m \log(p_m)/n_m} + \kappa_m^3 |J_m| \log(p_m)/n_m)$, proved under standard
Lean axioms. -/
theorem cor {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p k : ℕ → ℕ}
    {sparsePCA : ∀ m, Matrix (Fin (p m)) (Fin (p m)) ℝ → Finset (Fin (p m))}
    {S : ∀ m, Matrix (Fin (p m)) (Fin (p m)) ℝ}
    {J : ∀ m, Finset (Fin (p m))}
    {U : ∀ m, Matrix (Fin (p m)) (Fin (k m)) ℝ}
    {Y : ∀ m, Fin (n m) → Fin (p m) → Ω m → ℝ}
    {δ lam κ : ℕ → ℝ} {K ε c_inc : ℝ}
    (hdim : SeqAssumptionDimensions n p k (fun m ↦ (J m).card))
    (hsp : ∀ᶠ m in atTop, AssumptionSparsistency (P m) (sparsePCA m) (S m) (Y m) (J m) (δ m))
    (hrand : ∀ᶠ m in atTop, AssumptionRandomness (P m) K (S m) (J m) (k m) (U m) (Y m))
    (heig : ∀ᶠ m in atTop,
      AssumptionEigenvalues (S m) (k m) (spectralConcRadius K (S m) (J m) (n m)) ε)
    (hclar : ∀ᶠ m in atTop, AssumptionClarity (S m) (J m) (k m) (U m) c_inc (lam m) (κ m)) :
    ∀ᶠ m in atTop, ∃ bad : Set (Ω m), MeasurableSet bad ∧
      (P m).real bad ≤ δ m + ((p m : ℝ) ^ 2)⁻¹ ∧
      1 - δ m - ((p m : ℝ) ^ 2)⁻¹ ≤ (P m).real badᶜ ∧
      ∀ ω ∉ bad, ∃ Wstar ∈ Matrix.orthogonalGroup (Fin (k m)) ℝ,
        (tildeU (sparsePCA m) (S m) (Y m) (k m) ω - U m * Wstar).maxRowEuclideanNorm ≤
          corConst K c_inc *
            (κ m ^ 2 * Real.sqrt ((k m : ℝ) * Real.log (p m : ℝ) / (n m : ℝ)) +
              κ m ^ 3 * (((J m).card : ℝ) * Real.log (p m : ℝ) / (n m : ℝ))) := by
  filter_upwards [seqAssumptionDimensions_eventually_finite J hdim, hsp, hrand, heig, hclar]
    with m ⟨hp5, hdim_m⟩ hsp_m hrand_m heig_m hclar_m
  obtain ⟨bad, hm, _, hp5_imp, hbd⟩ := cor_finite_sample hdim_m hsp_m hrand_m heig_m hclar_m
  obtain ⟨hle2, hcompl⟩ := hp5_imp hp5
  refine ⟨bad, hm, hle2, hcompl, fun ω hω ↦ ?_⟩
  obtain ⟨hW, hrow, _⟩ := hbd ω hω
  exact ⟨procrustesAligner (restrictRows (J m) (U m)) (tildeUJ (S m) (Y m) (J m) (k m) ω),
    hW, hrow⟩

/-- **Bounded-condition-number $(2 \to \infty)$ recovery rate** ($\kappa_m = O(1)$): when in
addition $\kappa_m \le \kappa_{\max}$ eventually, eventually with probability at least
$1 - \delta_m - p_m^{-2}$ there exists $W_* \in \mathbb{O}(k_m)$ such that
$\|\tilde U_m - U_m W_*\|_{2 \to \infty} \le \mathrm{corConst}(K, c_{\mathrm{inc}}) \kappa_{\max}^3
(\sqrt{k_m \log(p_m)/n_m} + |J_m| \log(p_m)/n_m)$, proved under standard Lean axioms. -/
theorem cor_bounded_cond {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p k : ℕ → ℕ}
    {sparsePCA : ∀ m, Matrix (Fin (p m)) (Fin (p m)) ℝ → Finset (Fin (p m))}
    {S : ∀ m, Matrix (Fin (p m)) (Fin (p m)) ℝ}
    {J : ∀ m, Finset (Fin (p m))}
    {U : ∀ m, Matrix (Fin (p m)) (Fin (k m)) ℝ}
    {Y : ∀ m, Fin (n m) → Fin (p m) → Ω m → ℝ}
    {δ lam κ : ℕ → ℝ} {K ε c_inc κ_max : ℝ}
    (hdim : SeqAssumptionDimensions n p k (fun m ↦ (J m).card))
    (hsp : ∀ᶠ m in atTop, AssumptionSparsistency (P m) (sparsePCA m) (S m) (Y m) (J m) (δ m))
    (hrand : ∀ᶠ m in atTop, AssumptionRandomness (P m) K (S m) (J m) (k m) (U m) (Y m))
    (heig : ∀ᶠ m in atTop,
      AssumptionEigenvalues (S m) (k m) (spectralConcRadius K (S m) (J m) (n m)) ε)
    (hclar : ∀ᶠ m in atTop, AssumptionClarity (S m) (J m) (k m) (U m) c_inc (lam m) (κ m))
    (hκ_bdd : ∀ᶠ m in atTop, κ m ≤ κ_max) :
    ∀ᶠ m in atTop, ∃ bad : Set (Ω m), MeasurableSet bad ∧
      (P m).real bad ≤ δ m + ((p m : ℝ) ^ 2)⁻¹ ∧
      1 - δ m - ((p m : ℝ) ^ 2)⁻¹ ≤ (P m).real badᶜ ∧
      ∀ ω ∉ bad, ∃ Wstar ∈ Matrix.orthogonalGroup (Fin (k m)) ℝ,
        (tildeU (sparsePCA m) (S m) (Y m) (k m) ω - U m * Wstar).maxRowEuclideanNorm ≤
          (corConst K c_inc * κ_max ^ 3) *
            (Real.sqrt ((k m : ℝ) * Real.log (p m : ℝ) / (n m : ℝ)) +
              (((J m).card : ℝ) * Real.log (p m : ℝ) / (n m : ℝ))) := by
  filter_upwards [seqAssumptionDimensions_eventually_finite J hdim,
    cor hdim hsp hrand heig hclar, hrand, hclar, hκ_bdd]
    with m ⟨_, hdim_m⟩ ⟨bad, hm, hle2, hcompl, hbd⟩ hrand_m hclar_m hκ_m
  refine ⟨bad, hm, hle2, hcompl, fun ω hω ↦ ?_⟩
  obtain ⟨Wstar, hW, hrow⟩ := hbd ω hω
  have hκ_ge1 : 1 ≤ κ m := (errTerms_sum_le_of_clarity hdim_m hrand_m.1 hclar_m).1
  have hκmax_ge1 : 1 ≤ κ_max := hκ_ge1.trans hκ_m
  have hκ2 : κ m ^ 2 ≤ κ_max ^ 3 :=
    (pow_le_pow_left₀ (by linarith) hκ_m 2).trans (by nlinarith [sq_nonneg κ_max])
  have hκ3 : κ m ^ 3 ≤ κ_max ^ 3 := pow_le_pow_left₀ (by linarith) hκ_m 3
  have hlog_nn : 0 ≤ Real.log (p m : ℝ) := by linarith [half_le_log_of_two_le hdim_m.2.1]
  have hr1_nn : 0 ≤ Real.sqrt ((k m : ℝ) * Real.log (p m : ℝ) / (n m : ℝ)) := Real.sqrt_nonneg _
  have hr2_nn : 0 ≤ ((J m).card : ℝ) * Real.log (p m : ℝ) / (n m : ℝ) := by positivity
  have hc_nn : 0 ≤ corConst K c_inc := by
    rw [corConst_def, clarityConst_def]
    exact mul_nonneg (thm1Const_nonneg K) (by linarith [hclar_m.2.1, sq_nonneg c_inc])
  refine ⟨Wstar, hW, hrow.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add (mul_le_mul_of_nonneg_right hκ2 hr1_nn)
      (mul_le_mul_of_nonneg_right hκ3 hr2_nn)).trans_eq (by ring))
    hc_nn

end TheoremOneMain

end Papers.arxiv_2202_04061

end

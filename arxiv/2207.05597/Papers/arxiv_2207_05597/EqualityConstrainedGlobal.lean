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

public import Papers.arxiv_2207_05597.EqualityConstrained

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equality-Constrained Trust-Region Subproblem (TRSe): Global Convergence, Example 4.1, and Shift

Formalization of the main global convergence theorem, Jain–Kar counterexample, and trace-shifted
`(TRS)` reformulation in Section 4 of Song, Xia, and Zheng (`arXiv:2207.05597v1`):

1. **Almost-Sure Global Convergence of `(PGe2)` (Theorem 4.3)**:
   exact optimal-value equivalence between `(TRSe)` and lifted `(De)`
   (`trseOptVal_eq_liftedTrseOptVal`)
   and probability-one convergence of `(PGe2)` to a global minimizer of `(De)` under uniform random
   initialization on `∂B_{2n}` (`ae_tendsto_liftedTrseGlobalMin`).
2. **Counterexample to Jain–Kar (2017) Theorem 3.3 (Example 4.1)**:
   explicit `2 × 2` instance with `27`-restricted strong convexity and `53`-restricted strong
   smoothness (`53 / 27 < 2`) possessing a strict local non-global minimizer that is fixed by
   `(PGe)` with step size `η_e = 1 / 53` (`example3_restricted_smooth_convex`,
   `example3_exists_local_nonGlobal_min_and_fixed`).
3. **Trace-Shifted `(TRS)` Reformulation of `(TRSe)` (Lemma 4.4 `(4.16)`, Theorem 4.5 `(4.17)`, and
   lines 917–927)**: shifting `H` by `τ I` with `τ = tr(H) / n` yields
   an indefinite `(TRS)` with identical global minimizers, optimal value shifted by `τ / 2`, and
   strictly larger allowable step sizes (`not_posSemidef_sub_traceAvg`,
   `opNormMat_sub_traceAvg_lt_two_mul`, `isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg`,
   `trseOptVal_eq_trsOptVal_sub_traceAvg_add`, `stepsize_sub_traceAvg_gt`,
   `stepsize_sub_traceAvg_gt_two_mul_of_posSemidef`).

## Main declarations

- **Theorem 4.3**: `trseOptVal_eq_liftedTrseOptVal`,
  `ae_tendsto_liftedTrseGlobalMin`.
- **Example 4.1**: `example3H`, `example3c`,
  `example3_restricted_smooth_convex`, `example3_exists_local_nonGlobal_min_and_fixed`.
- **Lemma 4.4, Theorem 4.5, and stepsize bounds (lines 917–927)**:
  `traceAvg`, `not_posSemidef_sub_traceAvg`, `opNormMat_sub_traceAvg_lt_two_mul`,
  `isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg`, `trseOptVal_eq_trsOptVal_sub_traceAvg_add`,
  `stepsize_sub_traceAvg_gt`, `stepsize_sub_traceAvg_gt_two_mul_of_posSemidef`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`, Section 4):
  - Theorem 4.3 (lines 816–841): `trseOptVal_eq_liftedTrseOptVal`,
    `ae_tendsto_liftedTrseGlobalMin`.
  - Example 4.1 (lines 869–877): `example3H`, `example3c`,
    `example3_restricted_smooth_convex`, `example3_exists_local_nonGlobal_min_and_fixed`.
  - Lemma 4.4 & Theorem 4.5 (lines 888–912): `traceAvg`,
    `not_posSemidef_sub_traceAvg`, `opNormMat_sub_traceAvg_lt_two_mul`,
    `isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg`, `trseOptVal_eq_trsOptVal_sub_traceAvg_add`,
    `stepsize_sub_traceAvg_gt`, `stepsize_sub_traceAvg_gt_two_mul_of_posSemidef`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Pointwise Topology

namespace Papers.arxiv_2207_05597

section DefLemmas

private lemma trseOptVal_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    trseOptVal H c = sInf (trsObj H c '' unitSphere ι) := rfl

private lemma isTrseStationary_def {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrseStationary H c x = ∃ lam : ℝ, IsTrseKKT H c x lam := rfl

private lemma liftedPgeSeq_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) :
    liftedPgeSeq H c η z₀ = pgeSeq (liftMat H) (liftVec c) η z₀ := rfl

private lemma continuous_trsGrad {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    Continuous (trsGrad H c) := by
  classical
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp ?_
  exact ((Matrix.mulVecLin H).continuous_of_finiteDimensional.comp
    (EuclideanSpace.equiv ι ℝ).continuous).add continuous_const

end DefLemmas

section EqualityGlobalConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma nonempty_unitSphere_of_nonempty [Nonempty ι] : (unitSphere ι).Nonempty := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  refine ⟨v, ?_⟩
  rw [mem_unitSphere_iff]
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [v]
  nlinarith [norm_nonneg v]

omit [DecidableEq ι] in
/-- Exact optimal-value equivalence `v(TRSe) = v(De)`. -/
theorem trseOptVal_eq_liftedTrseOptVal [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    trseOptVal H c = trseOptVal (liftMat H) (liftVec c) := by
  classical
  have hA := liftMat_isHermitian hH
  have hne_s := nonempty_unitSphere_of_nonempty (ι := ι)
  have hne_s2 := nonempty_unitSphere_of_nonempty (ι := ι ⊕ ι)
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_unitSphere ι).exists_isMinOn hne_s (continuous_trsObj H c).continuousOn
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    (isCompact_unitSphere (ι ⊕ ι)).exists_isMinOn hne_s2
      (continuous_trsObj (liftMat H) (liftVec c)).continuousOn
  have hval1 : trseOptVal H c = trsObj H c xStar := by
    rw [trseOptVal_def]
    exact le_antisymm
      (csInf_le ((isCompact_unitSphere ι).image (continuous_trsObj H c)).bddBelow
        ⟨xStar, hxStar_mem, rfl⟩)
      (le_csInf (hne_s.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxStar_min hy))
  have hval2 : trseOptVal (liftMat H) (liftVec c) = trsObj (liftMat H) (liftVec c) zStar := by
    rw [trseOptVal_def]
    exact le_antisymm
      (csInf_le ((isCompact_unitSphere (ι ⊕ ι)).image
        (continuous_trsObj (liftMat H) (liftVec c))).bddBelow ⟨zStar, hzStar_mem, rfl⟩)
      (le_csInf (hne_s2.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hzStar_min hw))
  rw [hval1, hval2]
  refine le_antisymm ?_ ?_
  · let xTilde := liftedFst zStar
    let yTilde := liftedSnd zStar
    have hz_eq : pairToLifted xTilde yTilde = zStar := pairToLifted_liftedFst_liftedSnd zStar
    have hz_gmin : IsTrseGlobalMin (liftMat H) (liftVec c) (pairToLifted xTilde yTilde) := by
      rw [hz_eq, isTrseGlobalMin_iff]; exact ⟨hzStar_mem, fun w hw ↦ hzStar_min hw⟩
    have hxRec_gmin := isTrseGlobalMin_recoverTrsSol_sphere hH hz_gmin
    have hle1 : trsObj H c xStar ≤ trsObj H c (recoverTrsSol xTilde yTilde) :=
      hxStar_min ((isTrseGlobalMin_iff H c _).mp hxRec_gmin).1
    obtain ⟨lamTilde, ⟨hKKT_z, _⟩, _⟩ :=
      (isTrseGlobalMin_iff_existsUnique_kkt hA (liftVec c) (pairToLifted xTilde yTilde)).mp hz_gmin
    rw [isTrseKKT_iff] at hKKT_z
    have hstat_x : (H + lamTilde • 1).mulVec xTilde.ofLp = -c := by
      ext i; have hi := congrFun hKKT_z.1 (Sum.inl i)
      rw [liftVec_def, pairToLifted_def, add_mulVec, smul_mulVec, one_mulVec,
        liftMat_mulVec_sum] at hi
      simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
    have hstat_y : (H + lamTilde • 1).mulVec yTilde.ofLp = 0 := by
      ext i; have hi := congrFun hKKT_z.1 (Sum.inr i)
      rw [liftVec_def, pairToLifted_def, add_mulVec, smul_mulVec, one_mulVec,
        liftMat_mulVec_sum] at hi
      simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
    have hobj_z : trsObj (liftMat H) (liftVec c) zStar = trsObj H c xTilde + trsObj H 0 yTilde := by
      rw [← hz_eq, ← liftedObj_def, liftedObj_pairToLifted]
    have hy_val : trsObj H 0 yTilde = -(lamTilde / 2) * ‖yTilde‖ ^ 2 := by
      have h1 : dotProduct yTilde.ofLp ((H + lamTilde • 1).mulVec yTilde.ofLp) = 0 := by
        rw [hstat_y, dotProduct_zero]
      rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← norm_euclidean_sq] at h1
      rw [trsObj_def, zero_dotProduct, zero_add]; linarith
    have hx_val : trsObj H c xTilde =
        (1 / 2) * dotProduct c xTilde.ofLp - (lamTilde / 2) * ‖xTilde‖ ^ 2 := by
      have h1 := congrArg (dotProduct xTilde.ofLp) hstat_x
      rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← norm_euclidean_sq, dotProduct_neg, dotProduct_comm xTilde.ofLp c] at h1
      rw [trsObj_def]; linarith
    have hsum_sq : ‖xTilde‖ ^ 2 + ‖yTilde‖ ^ 2 = 1 := by
      rw [← norm_pairToLifted_sq, hz_eq, (mem_unitSphere_iff (ι ⊕ ι) zStar).mp hzStar_mem, one_pow]
    have hobj_rec_simpl : trsObj H c (recoverTrsSol xTilde yTilde) =
        (1 / 2) * dotProduct c xTilde.ofLp - lamTilde / 2 := by
      by_cases hy0 : yTilde = 0
      · rw [recoverTrsSol_of_eq_zero hy0]
        have hx_sq1 : ‖xTilde‖ ^ 2 = 1 := by
          rw [hy0, norm_zero, zero_pow two_ne_zero, add_zero] at hsum_sq; exact hsum_sq
        rw [hx_val, hx_sq1, mul_one]
      · have hx_le1 : ‖xTilde‖ ≤ 1 := by nlinarith [norm_nonneg xTilde, sq_nonneg ‖yTilde‖]
        have hxRec_norm := recoverTrsSol_norm_eq_one hx_le1 hy0
        have hcy0 : dotProduct c yTilde.ofLp = 0 := by
          have h1 := congrArg (dotProduct yTilde.ofLp) hstat_x
          rw [dotProduct_mulVec_comm (shifted_isHermitian hH lamTilde) yTilde.ofLp xTilde.ofLp,
            hstat_y, dotProduct_zero, dotProduct_neg, dotProduct_comm yTilde.ofLp c] at h1
          linarith
        have hxRec_stat : (H + lamTilde • 1).mulVec (recoverTrsSol xTilde yTilde).ofLp = -c := by
          rw [recoverTrsSol_of_ne_zero hy0]
          set θ := (Real.sqrt ((inner ℝ xTilde yTilde) ^ 2 +
            inner ℝ yTilde yTilde * (1 - inner ℝ xTilde xTilde)) -
            inner ℝ xTilde yTilde) / inner ℝ yTilde yTilde
          have hof : (xTilde + θ • yTilde).ofLp = xTilde.ofLp + θ • yTilde.ofLp := rfl
          rw [hof, mulVec_add, mulVec_smul, hstat_x, hstat_y, smul_zero, add_zero]
        have h1 := congrArg (dotProduct (recoverTrsSol xTilde yTilde).ofLp) hxRec_stat
        rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          ← norm_euclidean_sq, hxRec_norm, one_pow, mul_one, dotProduct_neg,
          dotProduct_comm _ c] at h1
        have hc_rec :
            dotProduct c (recoverTrsSol xTilde yTilde).ofLp = dotProduct c xTilde.ofLp := by
          rw [recoverTrsSol_of_ne_zero hy0]
          set θ := (Real.sqrt ((inner ℝ xTilde yTilde) ^ 2 +
            inner ℝ yTilde yTilde * (1 - inner ℝ xTilde xTilde)) -
            inner ℝ xTilde yTilde) / inner ℝ yTilde yTilde
          have hof : (xTilde + θ • yTilde).ofLp = xTilde.ofLp + θ • yTilde.ofLp := rfl
          rw [hof, dotProduct_add, dotProduct_smul, smul_eq_mul, hcy0, mul_zero, add_zero]
        rw [trsObj_def, hc_rec]
        rw [hc_rec] at h1
        linarith only [h1]
    have hsum_lam :
        -(lamTilde / 2) * ‖xTilde‖ ^ 2 + -(lamTilde / 2) * ‖yTilde‖ ^ 2 = -(lamTilde / 2) := by
      linear_combination -(lamTilde / 2) * hsum_sq
    linarith only [hle1, hobj_z, hx_val, hy_val, hobj_rec_simpl, hsum_lam]
  · have hp_mem : pairToLifted xStar 0 ∈ unitSphere (ι ⊕ ι) := by
      rw [mem_unitSphere_iff]
      have hsq : ‖pairToLifted xStar 0‖ ^ 2 = 1 := by
        rw [norm_pairToLifted_sq, (mem_unitSphere_iff ι xStar).mp hxStar_mem,
          norm_zero, zero_pow two_ne_zero, add_zero, one_pow]
      nlinarith [norm_nonneg (pairToLifted xStar 0)]
    have hle : trsObj (liftMat H) (liftVec c) zStar ≤
        trsObj (liftMat H) (liftVec c) (pairToLifted xStar 0) := hzStar_min hp_mem
    rw [← liftedObj_def H c (pairToLifted xStar 0), liftedObj_pairToLifted,
      trsObj_zero, add_zero] at hle
    exact hle

private lemma exists_lifted_minEig_orth_dir [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    ∃ vBar : EuclideanSpace ℝ (ι ⊕ ι), vBar ≠ 0 ∧
      (liftMat H).mulVec vBar.ofLp = minEig (liftMat H) • vBar.ofLp ∧
      dotProduct vBar.ofLp (liftVec c) = 0 := by
  obtain ⟨w₀, hw₀_ne, hw₀_eig⟩ := exists_eigenvector_minEig hH
  let u₁ : EuclideanSpace ℝ (ι ⊕ ι) := pairToLifted (WithLp.toLp 2 w₀) 0
  let u₂ : EuclideanSpace ℝ (ι ⊕ ι) := pairToLifted 0 (WithLp.toLp 2 w₀)
  by_cases hc₁ : dotProduct w₀ c = 0
  · refine ⟨u₁, ?_, ?_, ?_⟩
    · intro h0; apply hw₀_ne; ext i
      simpa [u₁, pairToLifted_def] using congrFun (congrArg WithLp.ofLp h0) (Sum.inl i)
    · rw [minEig_liftMat hH]; ext s; rcases s with i | i
      · simpa [u₁, pairToLifted_def, liftMat_mulVec_sum] using congrFun hw₀_eig i
      · simp [u₁, pairToLifted_def, liftMat_mulVec_sum]
    · simpa [u₁, pairToLifted_def, liftVec_def, dotProduct, Fintype.sum_sum_type] using hc₁
  · refine ⟨u₂, ?_, ?_, ?_⟩
    · intro h0; apply hw₀_ne; ext i
      simpa [u₂, pairToLifted_def] using congrFun (congrArg WithLp.ofLp h0) (Sum.inr i)
    · rw [minEig_liftMat hH]; ext s; rcases s with i | i
      · simp [u₂, pairToLifted_def, liftMat_mulVec_sum]
      · simpa [u₂, pairToLifted_def, liftMat_mulVec_sum] using congrFun hw₀_eig i
    · simp [u₂, pairToLifted_def, liftVec_def, dotProduct, Fintype.sum_sum_type]

private lemma not_bad_of_inner_ne_zero [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {ηe : ℝ} (hηe0 : 0 < ηe) (hstrict : 0 < 1 - ηe * minEig H)
    {vBar : EuclideanSpace ℝ (ι ⊕ ι)}
    (hv_eig : (liftMat H).mulVec vBar.ofLp = minEig (liftMat H) • vBar.ofLp)
    (hv_orth : dotProduct vBar.ofLp (liftVec c) = 0)
    {z₀ : EuclideanSpace ℝ (ι ⊕ ι)} (hz₀_in : inner ℝ vBar z₀ ≠ 0) :
    (∀ k : ℕ, liftedPgeSeq H c ηe z₀ k -
      ηe • trsGrad (liftMat H) (liftVec c) (liftedPgeSeq H c ηe z₀ k) ≠ 0) ∧
    ∀ {zBar : EuclideanSpace ℝ (ι ⊕ ι)} {lamBar : ℝ},
      IsTrseKKT (liftMat H) (liftVec c) zBar lamBar → lamBar < -minEig (liftMat H) →
      ¬ Tendsto (liftedPgeSeq H c ηe z₀) atTop (𝓝 zBar) := by
  let A := liftMat H
  let a := liftVec c
  have hA := liftMat_isHermitian hH
  let z := liftedPgeSeq H c ηe z₀
  let s : ℕ → EuclideanSpace ℝ (ι ⊕ ι) := fun k ↦ z k - ηe • trsGrad A a (z k)
  have hminA : minEig A = minEig H := minEig_liftMat hH
  have hinner_s : ∀ w : EuclideanSpace ℝ (ι ⊕ ι),
      inner ℝ vBar (w - ηe • trsGrad A a w) = (1 - ηe * minEig H) * inner ℝ vBar w := by
    intro w
    rw [inner_sub_right, real_inner_smul_right, inner_euclidean_eq_dotProduct,
      inner_euclidean_eq_dotProduct]
    have hg :
        dotProduct vBar.ofLp (trsGrad A a w).ofLp = minEig H * dotProduct vBar.ofLp w.ofLp := by
      have h1 : (trsGrad A a w).ofLp = A.mulVec w.ofLp + a := rfl
      rw [h1, dotProduct_add, hv_orth, add_zero,
        dotProduct_mulVec_comm hA vBar.ofLp w.ofLp, hv_eig, hminA, dotProduct_smul,
        dotProduct_comm w.ofLp vBar.ofLp, smul_eq_mul]
    rw [hg]; ring
  have hstep_recur : ∀ k : ℕ, s k ≠ 0 →
      inner ℝ vBar (z (k + 1)) = ((1 - ηe * minEig H) / ‖s k‖) * inner ℝ vBar (z k) := by
    intro k hsk
    have hzk1 : z (k + 1) = ‖s k‖⁻¹ • s k := by
      have hk : z (k + 1) = pgeStep A a ηe (z k) := by dsimp [z]; rw [liftedPgeSeq_def, pgeSeq_succ]
      rw [hk, pgeStep_def]; dsimp only [s]; rw [ite_eq_right hsk]
    rw [hzk1, real_inner_smul_right, hinner_s (z k)]; ring
  have hs_ne_all : ∀ k : ℕ, s k ≠ 0 := by
    by_contra hex; push Not at hex
    let K := Nat.find hex
    have hK0 : s K = 0 := Nat.find_spec hex
    have hlt_ne : ∀ m < K, s m ≠ 0 := fun m hm ↦ Nat.find_min hex hm
    have hne_K : inner ℝ vBar (z K) ≠ 0 := by
      have hind : ∀ m ≤ K, inner ℝ vBar (z m) ≠ 0 := by
        intro m; induction m with
        | zero => intro _; simpa [z, liftedPgeSeq_def] using hz₀_in
        | succ m ih =>
          intro hm; rw [hstep_recur m (hlt_ne m (Nat.lt_of_succ_le hm))]
          exact mul_ne_zero (div_ne_zero hstrict.ne' (norm_pos_iff.mpr
            (hlt_ne m (Nat.lt_of_succ_le hm))).ne') (ih (Nat.le_of_succ_le hm))
      exact hind K (le_refl K)
    have h0 := hinner_s (z K)
    change inner ℝ vBar (s K) = (1 - ηe * minEig H) * inner ℝ vBar (z K) at h0
    rw [hK0, inner_zero_right] at h0
    exact mul_ne_zero hstrict.ne' hne_K h0.symm
  refine ⟨hs_ne_all, ?_⟩
  intro zBar lamBar hKKT hlam_lt hlim
  rw [isTrseKKT_iff] at hKKT
  have hinner_zBar : inner ℝ vBar zBar = 0 := by
    have h1 := congrArg (dotProduct vBar.ofLp) hKKT.1
    rw [dotProduct_mulVec_comm (shifted_isHermitian hA lamBar) vBar.ofLp zBar.ofLp,
      add_mulVec, smul_mulVec, one_mulVec, hv_eig, hminA] at h1
    simp only [dotProduct_add, dotProduct_smul, dotProduct_comm zBar.ofLp vBar.ofLp,
      smul_eq_mul, dotProduct_neg, hv_orth, neg_zero, ← inner_euclidean_eq_dotProduct] at h1
    exact (mul_eq_zero.mp
      (by linear_combination h1 : (minEig H + lamBar) * inner ℝ vBar zBar = 0)).resolve_left
      (by linarith)
  let sBar := zBar - ηe • trsGrad A a zBar
  have hsBar_eq : sBar = (1 + ηe * lamBar) • zBar := by
    ext j; have hj := congrFun hKKT.1 j
    simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.neg_apply] at hj
    simp only [sBar, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, trsGrad_apply]
    dsimp [A, a]; linear_combination -ηe * hj
  have hsBar_norm : ‖sBar‖ = |1 + ηe * lamBar| := by
    rw [hsBar_eq, norm_smul, Real.norm_eq_abs, hKKT.2, mul_one]
  have hs_lim : Tendsto s atTop (𝓝 sBar) :=
    hlim.sub (((continuous_trsGrad A a).tendsto zBar |>.comp hlim).const_smul ηe)
  have hsnorm_lim : Tendsto (fun k ↦ ‖s k‖) atTop (𝓝 |1 + ηe * lamBar|) := by
    rw [← hsBar_norm]; exact hs_lim.norm
  have hsnorm_lt : |1 + ηe * lamBar| < 1 - ηe * minEig H := by
    by_cases hnonneg : 0 ≤ 1 + ηe * lamBar
    · rw [abs_of_nonneg hnonneg]
      linarith [mul_lt_mul_of_pos_left (show lamBar < -minEig H by linarith) hηe0]
    · push Not at hnonneg; exfalso
      have hsBar_ne : sBar ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hsBar_norm, abs_of_neg hnonneg]; linarith)
      have hz_succ_lim : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 (‖sBar‖⁻¹ • sBar)) := by
        have h1 : ∀ k : ℕ, z (k + 1) = ‖s k‖⁻¹ • s k := fun k ↦ by
          have hk : z (k + 1) = pgeStep A a ηe (z k) := by
            dsimp [z]; rw [liftedPgeSeq_def, pgeSeq_succ]
          rw [hk, pgeStep_def]; dsimp only [s]; rw [ite_eq_right (hs_ne_all k)]
        simp_rw [h1]; exact (hs_lim.norm.inv₀ (norm_ne_zero_iff.mpr hsBar_ne)).smul hs_lim
      have heq_neg := tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) hz_succ_lim
      rw [hsBar_norm, hsBar_eq, abs_of_neg hnonneg, smul_smul,
        show (-(1 + ηe * lamBar))⁻¹ * (1 + ηe * lamBar) = -1 by field_simp [hnonneg.ne]] at heq_neg
      have h2z : (2 : ℝ) • zBar = 0 := by
        have h1 : zBar - (-1 : ℝ) • zBar = 0 := sub_eq_zero.mpr heq_neg
        rwa [neg_smul, one_smul, sub_neg_eq_add, ← two_smul ℝ zBar] at h1
      have hnorm0 : ‖(2 : ℝ) • zBar‖ = 0 := by rw [h2z, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hKKT.2, mul_one] at hnorm0
      norm_num at hnorm0
  let r := (|1 + ηe * lamBar| + (1 - ηe * minEig H)) / 2
  have hev_r : ∀ᶠ k in atTop, ‖s k‖ ≤ r :=
    hsnorm_lim.eventually (ge_mem_nhds
      (show |1 + ηe * lamBar| < (|1 + ηe * lamBar| + (1 - ηe * minEig H)) / 2 by linarith))
  rw [eventually_atTop] at hev_r
  obtain ⟨K₀, hK₀⟩ := hev_r
  have hnondec : ∀ m : ℕ, |inner ℝ vBar (z K₀)| ≤ |inner ℝ vBar (z (K₀ + m))| := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, hstep_recur (K₀ + m) (hs_ne_all (K₀ + m)), abs_mul,
        abs_of_pos (div_pos hstrict (norm_pos_iff.mpr (hs_ne_all (K₀ + m))))]
      have hratio : 1 ≤ (1 - ηe * minEig H) / ‖s (K₀ + m)‖ := by
        rw [one_le_div (norm_pos_iff.mpr (hs_ne_all (K₀ + m)))]
        exact (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).trans (by dsimp [r]; linarith)
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) hratio)
  have hne_K₀ : |inner ℝ vBar (z K₀)| ≠ 0 := by
    have hind : ∀ m : ℕ, inner ℝ vBar (z m) ≠ 0 := by
      intro m; induction m with
      | zero => simpa [z, liftedPgeSeq_def] using hz₀_in
      | succ m ih =>
        rw [hstep_recur m (hs_ne_all m)]
        exact mul_ne_zero (div_ne_zero hstrict.ne' (norm_pos_iff.mpr (hs_ne_all m)).ne') ih
    exact abs_ne_zero.mpr (hind K₀)
  have hlim_abs : Tendsto (fun m ↦ |inner ℝ vBar (z (K₀ + m))|) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun m ↦ z (K₀ + m)) atTop (𝓝 zBar) := by
      convert hlim.comp (tendsto_add_atTop_nat K₀) using 1
      ext m; dsimp [z]; rw [Nat.add_comm]
    have h1 : Tendsto (fun m ↦ ‖inner ℝ vBar (z (K₀ + m))‖) atTop (𝓝 ‖inner ℝ vBar zBar‖) :=
      ((tendsto_const_nhds (x := vBar)).inner hlim').norm
    simp only [Real.norm_eq_abs, hinner_zBar, abs_zero] at h1
    exact h1
  linarith [ge_of_tendsto' hlim_abs hnondec, lt_of_le_of_ne (abs_nonneg _) hne_K₀.symm]

omit [DecidableEq ι] in
private lemma toSphere_hyperplane_null {v : EuclideanSpace ℝ (ι ⊕ ι)} (hv : v ≠ 0) :
    Measure.toSphere (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι)))
      {z : unitSphere (ι ⊕ ι) | inner ℝ v z.1 = 0} = 0 := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (ι ⊕ ι)) 1) := {z | inner ℝ v z.1 = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const
  change Measure.toSphere (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))) S = 0
  rw [Measure.toSphere_apply' _ hS_closed.measurableSet]
  let K : Submodule ℝ (EuclideanSpace ℝ (ι ⊕ ι)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hv_mem : v ∈ K := htop ▸ Submodule.mem_top
    have hv0 : (innerSL ℝ v).toLinearMap v = 0 := LinearMap.mem_ker.mp hv_mem
    rw [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_self_eq_zero] at hv0
    exact hv hv0
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' S) ⊆ (K : Set (EuclideanSpace ℝ (ι ⊕ ι))) := by
    rintro _ ⟨r, _, _, ⟨z, hz, rfl⟩, rfl⟩
    change inner ℝ v (r • (z : EuclideanSpace ℝ (ι ⊕ ι))) = 0
    rw [real_inner_smul_right, hz, mul_zero]
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume K hK_ne_top), mul_zero]

/-- **Theorem 4.3**: initialized with a point `z₀` drawn from the uniform
spherical measure on `∂B_{2n}`, the sequence generated by `(PGe2)` with step size `ηe ∈ (0, 1/L]`
converges almost surely to a global minimizer of `(De)`. -/
theorem ae_tendsto_liftedTrseGlobalMin [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) {L ηe : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hηe0 : 0 < ηe)
    (hηeL : ηe ≤ 1 / L) :
    ∀ᵐ z₀ : unitSphere (ι ⊕ ι) ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (ι ⊕ ι))),
      ∃ zStar : EuclideanSpace ℝ (ι ⊕ ι), IsTrseGlobalMin (liftMat H) (liftVec c) zStar ∧
        Tendsto (liftedPgeSeq H c ηe z₀.1) atTop (𝓝 zStar) := by
  let A := liftMat H
  let a := liftVec c
  have hA := liftMat_isHermitian hH
  by_cases hscalar : ηe = 1 / L ∧ H = L • 1
  · rcases hscalar with ⟨hη_eq, hH_eq⟩
    have hA_eq : A = L • 1 := by
      ext s t; rcases s with i | i <;> rcases t with j | j <;>
        simp [A, liftMat_def, hH_eq, Matrix.smul_apply, Matrix.one_apply]
    have hminA : minEig A = L := by
      refine le_antisymm ?_ ?_
      · obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_minEig hA
        have hopA : opNormMat A ≤ L := by
          rw [opNormMat_def, Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun x ↦ ?_
          change ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ≤ L * ‖x‖
          have h1 : WithLp.toLp 2 (A.mulVec x.ofLp) = L • x := by
            ext j; rw [hA_eq, smul_mulVec, one_mulVec]; rfl
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
        linarith [hj₀, (abs_le.mp (eigenvalues_abs_le_opNormMat hA j₀)).2, hopA]
      · rw [← neg_le_neg_iff, ← shifted_posSemidef_iff_ge_neg_minEig hA (-L)]
        have hzero : A + (-L) • 1 = 0 := by rw [hA_eq, neg_smul, add_neg_cancel]
        rw [hzero]; exact Matrix.PosSemidef.zero
    refine Eventually.of_forall fun z₀ ↦ ?_
    let aVec : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 a
    by_cases ha0 : aVec = 0
    · have ha_eq0 : a = 0 := by ext j; exact congrFun (congrArg WithLp.ofLp ha0) j
      have hstep0 : ∀ w : EuclideanSpace ℝ (ι ⊕ ι), w - ηe • trsGrad A a w = 0 := by
        intro w; ext j
        have hAj : (A.mulVec w.ofLp) j = L * w.ofLp j := by
          rw [hA_eq, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, trsGrad_apply, ha_eq0, Pi.zero_apply, add_zero, hAj, hη_eq]
        field_simp [hL.ne']; ring
      have hseq_const : ∀ k : ℕ, liftedPgeSeq H c ηe z₀.1 k = z₀.1 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [liftedPgeSeq_def, pgeSeq_succ, ← liftedPgeSeq_def, ih, pgeStep_def]
          dsimp only; rw [ite_eq_left (hstep0 z₀.1)]
      refine ⟨z₀.1, isTrseGlobalMin_of_trseKKT_ge_neg_minEig hA
        ((isTrseKKT_iff A a z₀.1 (-L)).mpr ⟨?_, (mem_unitSphere_iff (ι ⊕ ι) z₀.1).mp z₀.2⟩)
        (by linarith), ?_⟩
      · rw [hA_eq, ha_eq0, neg_zero]; ext j; simp
      · exact tendsto_const_nhds.congr fun k ↦ (hseq_const k).symm
    · have ha_pos : 0 < ‖aVec‖ := norm_pos_iff.mpr ha0
      let z₁ : EuclideanSpace ℝ (ι ⊕ ι) := -(‖aVec‖⁻¹ • aVec)
      have hz₁_norm : ‖z₁‖ = 1 := by simp [z₁, norm_smul, inv_mul_cancel₀ ha_pos.ne']
      have hstep_all : ∀ w : EuclideanSpace ℝ (ι ⊕ ι),
          w - ηe • trsGrad A a w = -(L⁻¹ • aVec) := by
        intro w; ext j
        have hAj : (A.mulVec w.ofLp) j = L * w.ofLp j := by
          rw [hA_eq, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply, Pi.smul_apply,
          Pi.neg_apply, smul_eq_mul, trsGrad_apply, hAj, hη_eq, aVec]
        field_simp [hL.ne']; ring
      have hs_ne : -(L⁻¹ • aVec) ≠ 0 := by
        intro h0; apply ha0
        have hnorm0 : ‖-(L⁻¹ • aVec)‖ = 0 := by rw [h0, norm_zero]
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
          mul_eq_zero] at hnorm0
        exact norm_eq_zero.mp (hnorm0.resolve_left (inv_pos.mpr hL).ne')
      have hsnorm : ‖-(L⁻¹ • aVec)‖ = L⁻¹ * ‖aVec‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      have hseq_succ : ∀ k : ℕ, liftedPgeSeq H c ηe z₀.1 (k + 1) = z₁ := fun k ↦ by
        rw [liftedPgeSeq_def, pgeSeq_succ, ← liftedPgeSeq_def, pgeStep_def]
        dsimp only
        rw [hstep_all _, ite_eq_right hs_ne, hsnorm, smul_neg, smul_smul, _root_.mul_inv_rev,
          inv_inv, mul_assoc ‖aVec‖⁻¹ L L⁻¹, mul_inv_cancel₀ hL.ne', mul_one]
      refine ⟨z₁, isTrseGlobalMin_of_trseKKT_ge_neg_minEig (lam := -L + ‖aVec‖) hA
        ((isTrseKKT_iff A a z₁ (-L + ‖aVec‖)).mpr ⟨?_, hz₁_norm⟩) (by linarith), ?_⟩
      · ext j
        have hsum_mat : A + (-L + ‖aVec‖) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = ‖aVec‖ • 1 := by
          rw [hA_eq, ← add_smul]; congr 1; ring
        rw [hsum_mat, smul_mulVec, one_mulVec]
        simp only [z₁, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        have ha_j : aVec.ofLp j = a j := rfl
        rw [ha_j]
        field_simp [ha_pos.ne']
      · rw [← tendsto_add_atTop_iff_nat 1]
        exact tendsto_const_nhds.congr fun k ↦ (hseq_succ k).symm
  · have hstrict : 0 < 1 - ηe * minEig H := by
      have hmin_le_L : minEig H ≤ L := by
        obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hH
        linarith [hi₀, (abs_le.mp (eigenvalues_abs_le_opNormMat hH i₀)).2]
      rcases lt_or_eq_of_le hηeL with hlt | heq
      · have h1 : ηe * L < 1 := (lt_div_iff₀ hL).mp hlt
        linarith [mul_le_mul_of_nonneg_left hmin_le_L hηe0.le]
      · by_contra hle0
        push Not at hle0
        apply hscalar
        refine ⟨heq, ?_⟩
        have hmin_eq : minEig H = L := by
          have h1 : 1 ≤ ηe * minEig H := by linarith
          rw [heq, one_div, inv_mul_eq_div, one_le_div hL] at h1
          linarith
        obtain ⟨_, hUUt, hdecomp⟩ := isHermitian_spectral_real hH
        have hall_eig : ∀ i : ι, hH.eigenvalues i = L := fun i ↦
          le_antisymm (le_trans (abs_le.mp (eigenvalues_abs_le_opNormMat hH i)).2 hHL)
            (hmin_eq ▸ minEig_le_eigenvalues hH i)
        have hdiag : Matrix.diagonal hH.eigenvalues = L • (1 : Matrix ι ι ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij, hall_eig]
        rw [hdecomp, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
    obtain ⟨vBar, hvBar_ne, hvBar_eig, hvBar_orth⟩ := exists_lifted_minEig_orth_dir hH c
    filter_upwards [compl_mem_ae_iff.mpr (toSphere_hyperplane_null hvBar_ne)] with z₀ hz₀_good
    change inner ℝ vBar z₀.1 ≠ 0 at hz₀_good
    obtain ⟨hs_ne_all, hno_bad_lim⟩ :=
      not_bad_of_inner_ne_zero hH hηe0 hstrict hvBar_eig hvBar_orth hz₀_good
    rcases tendsto_liftedPgeSeq_stationary hH c hL hHL hηe0 hηeL z₀.2 with
      ⟨K, hKKT_K⟩ | ⟨zStar, hstat, hlim⟩
    · rw [isTrseStationary_def] at hKKT_K
      obtain ⟨lamK, hKKT_K⟩ := hKKT_K
      have hKKT_K' := (isTrseKKT_iff A a _ lamK).mp hKKT_K
      have hsK : liftedPgeSeq H c ηe z₀.1 K -
          ηe • trsGrad A a (liftedPgeSeq H c ηe z₀.1 K) =
          (1 + ηe * lamK) • liftedPgeSeq H c ηe z₀.1 K := by
        ext j; have hj := congrFun hKKT_K'.1 j
        dsimp [A, a] at hj ⊢
        simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hj
        simp only [trsGrad_apply]
        linear_combination -ηe * hj
      have hlamK_ge : -minEig A ≤ lamK := by
        by_contra hlt; push Not at hlt
        have hinner_zK : inner ℝ vBar (liftedPgeSeq H c ηe z₀.1 K) = 0 := by
          have h1 := congrArg (dotProduct vBar.ofLp) hKKT_K'.1
          dsimp [A, a] at h1
          rw [dotProduct_mulVec_comm (shifted_isHermitian hA lamK) vBar.ofLp _,
            add_mulVec, smul_mulVec, one_mulVec, hvBar_eig] at h1
          simp only [dotProduct_add, dotProduct_smul,
            dotProduct_comm (liftedPgeSeq H c ηe z₀.1 K).ofLp vBar.ofLp,
            smul_eq_mul, dotProduct_neg, hvBar_orth, neg_zero,
            ← inner_euclidean_eq_dotProduct] at h1
          have hprod0 :
              (minEig (liftMat H) + lamK) * inner ℝ vBar (liftedPgeSeq H c ηe z₀.1 K) = 0 := by
            linear_combination h1
          exact (mul_eq_zero.mp hprod0).resolve_left (by dsimp [A] at hlt; linarith)
        have hne_K : inner ℝ vBar (liftedPgeSeq H c ηe z₀.1 K) ≠ 0 := by
          have hinner_s : ∀ w : EuclideanSpace ℝ (ι ⊕ ι),
              inner ℝ vBar (w - ηe • trsGrad A a w) = (1 - ηe * minEig H) * inner ℝ vBar w := by
            intro w
            rw [inner_sub_right, real_inner_smul_right, inner_euclidean_eq_dotProduct,
              inner_euclidean_eq_dotProduct]
            have hg : dotProduct vBar.ofLp (trsGrad A a w).ofLp =
                minEig H * dotProduct vBar.ofLp w.ofLp := by
              have h1 : (trsGrad A a w).ofLp = A.mulVec w.ofLp + a := rfl
              rw [h1, dotProduct_add, hvBar_orth, add_zero,
                dotProduct_mulVec_comm hA vBar.ofLp w.ofLp, hvBar_eig, minEig_liftMat hH,
                dotProduct_smul, dotProduct_comm w.ofLp vBar.ofLp, smul_eq_mul]
            rw [hg]; ring
          have hne_all : ∀ m : ℕ, inner ℝ vBar (liftedPgeSeq H c ηe z₀.1 m) ≠ 0 := by
            intro m; induction m with
            | zero => exact hz₀_good
            | succ m ih =>
              have hsm := hs_ne_all m
              have hzm1 : liftedPgeSeq H c ηe z₀.1 (m + 1) =
                  ‖liftedPgeSeq H c ηe z₀.1 m -
                      ηe • trsGrad A a (liftedPgeSeq H c ηe z₀.1 m)‖⁻¹ •
                    (liftedPgeSeq H c ηe z₀.1 m -
                      ηe • trsGrad A a (liftedPgeSeq H c ηe z₀.1 m)) := by
                rw [liftedPgeSeq_def, pgeSeq_succ, ← liftedPgeSeq_def, pgeStep_def]
                dsimp only; rw [ite_eq_right hsm]
              rw [hzm1, real_inner_smul_right, hinner_s]
              exact mul_ne_zero (inv_ne_zero (norm_pos_iff.mpr hsm).ne')
                (mul_ne_zero hstrict.ne' ih)
          exact hne_all K
        exact hne_K hinner_zK
      have hpos_scale : 0 < 1 + ηe * lamK := by
        rw [minEig_liftMat hH] at hlamK_ge
        linarith [mul_le_mul_of_nonneg_left hlamK_ge hηe0.le]
      have hfix_K : ∀ m : ℕ, liftedPgeSeq H c ηe z₀.1 (m + K) = liftedPgeSeq H c ηe z₀.1 K := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.add_right_comm, liftedPgeSeq_def, pgeSeq_succ, ← liftedPgeSeq_def, ih]
          have hsK_norm : ‖liftedPgeSeq H c ηe z₀.1 K -
              ηe • trsGrad A a (liftedPgeSeq H c ηe z₀.1 K)‖ = 1 + ηe * lamK := by
            rw [hsK, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_scale, hKKT_K'.2, mul_one]
          rw [pgeStep_def]; dsimp only
          rw [ite_eq_right (hs_ne_all K), hsK_norm, hsK, smul_smul, inv_mul_cancel₀ hpos_scale.ne',
            one_smul]
      refine ⟨liftedPgeSeq H c ηe z₀.1 K,
        isTrseGlobalMin_of_trseKKT_ge_neg_minEig hA hKKT_K hlamK_ge, ?_⟩
      rw [← tendsto_add_atTop_iff_nat K]
      exact tendsto_const_nhds.congr fun m ↦ (hfix_K m).symm
    · rw [isTrseStationary_def] at hstat
      obtain ⟨lamStar, hKKT_star⟩ := hstat
      have hlam_ge : -minEig A ≤ lamStar := by
        by_contra hlt; push Not at hlt; exact hno_bad_lim hKKT_star hlt hlim
      exact ⟨zStar, isTrseGlobalMin_of_trseKKT_ge_neg_minEig hA hKKT_star hlam_ge, hlim⟩

end EqualityGlobalConvergence

/-! ### Example 4.1: Counterexample to Jain–Kar (2017) Theorem 3.3 -/

section JainKarCounterexample

/-- Hessian `H = diag(27, 53)` in Example 4.1. -/
@[expose] def example3H : Matrix (Fin 2) (Fin 2) ℝ :=
  !![27, 0; 0, 53]

/-- Linear vector `c = (-4, 9)` in Example 4.1. -/
@[expose] def example3c : Fin 2 → ℝ :=
  ![-4, 9]

private lemma example3H_isHermitian : example3H.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example3H]

/-- The quadratic objective in Example 4.1 satisfies `27`-restricted strong convexity and
`53`-restricted strong smoothness on `ℝ²` (`53 / 27 < 2`). -/
theorem example3_restricted_smooth_convex (x y : EuclideanSpace ℝ (Fin 2)) :
    (27 / 2) * ‖x - y‖ ^ 2 ≤
      trsObj example3H example3c x - trsObj example3H example3c y -
        inner ℝ (trsGrad example3H example3c y) (x - y) ∧
    trsObj example3H example3c x - trsObj example3H example3c y -
      inner ℝ (trsGrad example3H example3c y) (x - y) ≤
      (53 / 2) * ‖x - y‖ ^ 2 := by
  rw [trsObj_sub_eq example3H_isHermitian example3c y x]
  have hnorm : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    rw [norm_euclidean_sq]; simp [dotProduct, Fin.sum_univ_two, pow_two]
  have hquad : dotProduct (x.ofLp - y.ofLp) (example3H.mulVec (x.ofLp - y.ofLp)) =
      27 * (x.ofLp 0 - y.ofLp 0) ^ 2 + 53 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    simp [dotProduct, mulVec, example3H, Fin.sum_univ_two]; ring
  rw [hnorm, hquad]
  constructor <;> nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]

private lemma minEig_example3H : minEig example3H = 27 := by
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    let μ := (27 + minEig example3H) / 2
    have hpsd : (example3H + (-μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      (shifted_posSemidef_iff_ge_neg_minEig example3H_isHermitian (-μ)).mpr
        (by dsimp [μ]; linarith)
    have hq := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [example3H, dotProduct, mulVec, Fin.sum_univ_two] at hq
    dsimp [μ] at hq; linarith
  · rw [← neg_le_neg_iff, ← shifted_posSemidef_iff_ge_neg_minEig example3H_isHermitian (-27)]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (shifted_isHermitian example3H_isHermitian (-27)) fun v ↦ ?_
    simp [example3H, dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma example3_kkt_of_secular_root {lam : ℝ} (hne1 : 27 + lam ≠ 0) (hne2 : 53 + lam ≠ 0)
    (hroot : (4 / (27 + lam)) ^ 2 + (-9 / (53 + lam)) ^ 2 - 1 = 0) :
    IsTrseKKT example3H example3c
      (WithLp.toLp 2 ![4 / (27 + lam), -9 / (53 + lam)]) lam := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / (27 + lam), -9 / (53 + lam)]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      simp only [x, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← pow_two]
      linarith
    nlinarith [norm_nonneg x]
  rw [isTrseKKT_iff]
  refine ⟨?_, hx_norm⟩
  ext i; fin_cases i
  · simp [example3H, example3c, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hne1]
  · simp [example3H, example3c, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hne2]

/-- **Example 4.1**: the sphere-constrained problem `(4.15)` admits both
a global minimizer `xGlobal` and a strict local non-global minimizer `xLocal` that is a fixed point
of `(PGe)` with step size `ηe = 1 / 53`, refuting Jain–Kar (2017) Theorem 3.3. -/
theorem example3_exists_local_nonGlobal_min_and_fixed :
    ∃ xLocal xGlobal : EuclideanSpace ℝ (Fin 2),
      xLocal ∈ unitSphere (Fin 2) ∧
      IsLocalMinOn (trsObj example3H example3c) (unitSphere (Fin 2)) xLocal ∧
      ¬ IsTrseGlobalMin example3H example3c xLocal ∧
      IsTrseGlobalMin example3H example3c xGlobal ∧
      pgeStep example3H example3c (1 / 53) xLocal = xLocal := by
  let φ : ℝ → ℝ := fun lam ↦ (4 / (27 + lam)) ^ 2 + (-9 / (53 + lam)) ^ 2 - 1
  have hcont_loc : ContinuousOn φ (Icc (-31.5) (-31.1)) :=
    ((ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ by dsimp; linarith [hx.1, hx.2]).pow 2).add
      ((ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ by dsimp; linarith [hx.1, hx.2]).pow 2) |>.sub continuousOn_const
  have h0_mem_loc : (0 : ℝ) ∈ Icc (φ (-31.5)) (φ (-31.1)) :=
    ⟨by dsimp [φ]; norm_num, by dsimp [φ]; norm_num⟩
  obtain ⟨lamLoc, hlamLoc_mem, hlamLoc_eq⟩ :=
    intermediate_value_Icc (by norm_num) hcont_loc h0_mem_loc
  have hcont_glob : ContinuousOn φ (Icc (-23) (-20)) :=
    ((ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ by dsimp; linarith [hx.1, hx.2]).pow 2).add
      ((ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun _ hx ↦ by dsimp; linarith [hx.1, hx.2]).pow 2) |>.sub continuousOn_const
  have h0_mem_glob : (0 : ℝ) ∈ Icc (φ (-20)) (φ (-23)) :=
    ⟨by dsimp [φ]; norm_num, by dsimp [φ]; norm_num⟩
  obtain ⟨lamGlob, hlamGlob_mem, hlamGlob_eq⟩ :=
    intermediate_value_Icc' (by norm_num) hcont_glob h0_mem_glob
  let xLocal : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![4 / (27 + lamLoc), -9 / (53 + lamLoc)]
  let xGlobal : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![4 / (27 + lamGlob), -9 / (53 + lamGlob)]
  have hxLoc_kkt := example3_kkt_of_secular_root
    (by linarith [hlamLoc_mem.2]) (by linarith [hlamLoc_mem.1]) hlamLoc_eq
  have hxGlob_kkt := example3_kkt_of_secular_root
    (by linarith [hlamGlob_mem.1]) (by linarith [hlamGlob_mem.1]) hlamGlob_eq
  have hxLoc_norm : ‖xLocal‖ = 1 := ((isTrseKKT_iff _ _ _ _).mp hxLoc_kkt).2
  refine ⟨xLocal, xGlobal, (mem_unitSphere_iff (Fin 2) xLocal).mpr hxLoc_norm, ?_, ?_, ?_, ?_⟩
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds xLocal (show (0 : ℝ) < 1 / 10 by norm_num)] with
      y hy hy_sphere
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hy_norm : ‖y‖ = 1 := (mem_unitSphere_iff (Fin 2) y).mp hy_sphere
    have hsub := trsObj_sub_eq_of_trseKKT example3H_isHermitian hxLoc_kkt y
    rw [hy_norm, one_pow, sub_self, mul_zero, add_zero] at hsub
    set d₀ := y.ofLp 0 - xLocal.ofLp 0
    set d₁ := y.ofLp 1 - xLocal.ofLp 1
    have hquad : dotProduct (y.ofLp - xLocal.ofLp)
        ((example3H + lamLoc • 1).mulVec (y.ofLp - xLocal.ofLp)) =
        (27 + lamLoc) * d₀ ^ 2 + (53 + lamLoc) * d₁ ^ 2 := by
      simp [d₀, d₁, dotProduct, mulVec, example3H, Fin.sum_univ_two]; ring
    have hx₀_le : xLocal.ofLp 0 ≤ -8 / 9 := by
      change 4 / (27 + lamLoc) ≤ -8 / 9
      rw [div_le_iff_of_neg (by linarith [hlamLoc_mem.2])]; linarith [hlamLoc_mem.1]
    have hx₁_bounds : -9 / 21.5 ≤ xLocal.ofLp 1 ∧ xLocal.ofLp 1 ≤ 0 := by
      change -9 / 21.5 ≤ -9 / (53 + lamLoc) ∧ -9 / (53 + lamLoc) ≤ 0
      exact ⟨(le_div_iff₀ (by linarith [hlamLoc_mem.1])).mpr (by linarith [hlamLoc_mem.1]),
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith [hlamLoc_mem.1])⟩
    have hd₀_abs : |d₀| ≤ 1 / 10 :=
      le_trans (by simpa [d₀] using PiLp.norm_apply_le (y - xLocal) 0) hy.le
    have hd₁_abs : |d₁| ≤ 1 / 10 :=
      le_trans (by simpa [d₁] using PiLp.norm_apply_le (y - xLocal) 1) hy.le
    have hcirc_x : xLocal.ofLp 0 ^ 2 + xLocal.ofLp 1 ^ 2 = 1 := by
      have h1 : ‖xLocal‖ ^ 2 = 1 := by rw [hxLoc_norm, one_pow]
      rw [norm_euclidean_sq] at h1; simpa [dotProduct, Fin.sum_univ_two, pow_two] using h1
    have hcirc_y : (xLocal.ofLp 0 + d₀) ^ 2 + (xLocal.ofLp 1 + d₁) ^ 2 = 1 := by
      have h1 : ‖y‖ ^ 2 = 1 := by rw [hy_norm, one_pow]
      rw [norm_euclidean_sq] at h1
      rw [dotProduct, Fin.sum_univ_two, show y.ofLp 0 = xLocal.ofLp 0 + d₀ by dsimp [d₀]; ring,
        show y.ofLp 1 = xLocal.ofLp 1 + d₁ by dsimp [d₁]; ring] at h1
      linarith only [h1]
    have htang : 2 * xLocal.ofLp 0 * d₀ + 2 * xLocal.ofLp 1 * d₁ + (d₀ ^ 2 + d₁ ^ 2) = 0 := by
      linarith only [hcirc_x, hcirc_y,
        show (xLocal.ofLp 0 + d₀) ^ 2 + (xLocal.ofLp 1 + d₁) ^ 2 =
          (xLocal.ofLp 0 ^ 2 + xLocal.ofLp 1 ^ 2) + 2 * xLocal.ofLp 0 * d₀ +
            2 * xLocal.ofLp 1 * d₁ + (d₀ ^ 2 + d₁ ^ 2) by ring]
    have hd₀_le_d₁ : |d₀| ≤ (2 / 3) * |d₁| := by
      have habs_x₁ : |xLocal.ofLp 1| ≤ 9 / 21.5 := by
        rw [abs_of_nonpos hx₁_bounds.2]; linarith only [hx₁_bounds.1]
      have h1 : (16 / 9) * |d₀| ≤ 2 * (-xLocal.ofLp 0) * |d₀| := by
        nlinarith only [hx₀_le, abs_nonneg d₀]
      have h2 : 2 * (-xLocal.ofLp 0) * |d₀| = |2 * xLocal.ofLp 0 * d₀| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_neg (by linarith only [hx₀_le] : xLocal.ofLp 0 < 0)]
      have h3 : |2 * xLocal.ofLp 0 * d₀| ≤
          2 * |xLocal.ofLp 1| * |d₁| + (|d₀| ^ 2 + |d₁| ^ 2) := by
        rw [show 2 * xLocal.ofLp 0 * d₀ = -(2 * xLocal.ofLp 1 * d₁) - (d₀ ^ 2 + d₁ ^ 2) by
          linarith only [htang]]
        calc
          |-(2 * xLocal.ofLp 1 * d₁) - (d₀ ^ 2 + d₁ ^ 2)|
              ≤ |-(2 * xLocal.ofLp 1 * d₁)| + |d₀ ^ 2 + d₁ ^ 2| := abs_sub _ _
          _ ≤ 2 * |xLocal.ofLp 1| * |d₁| + (|d₀| ^ 2 + |d₁| ^ 2) := by
              rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_nonneg (add_nonneg (sq_nonneg d₀) (sq_nonneg d₁)), sq_abs, sq_abs]
      have h4 : 2 * |xLocal.ofLp 1| * |d₁| ≤ (18 / 21.5) * |d₁| := by
        nlinarith only [habs_x₁, abs_nonneg d₁]
      have h5 : |d₀| ^ 2 ≤ (1 / 10) * |d₀| := by nlinarith only [hd₀_abs, abs_nonneg d₀]
      have h6 : |d₁| ^ 2 ≤ (1 / 10) * |d₁| := by nlinarith only [hd₁_abs, abs_nonneg d₁]
      linarith only [h1, h2, h3, h4, h5, h6, abs_nonneg d₁]
    have hd₀_sq_le : d₀ ^ 2 ≤ (4 / 9) * d₁ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hd₀_le_d₁ 2
      rw [sq_abs, mul_pow, sq_abs] at h1
      linarith only [h1]
    have hquad_nonneg : 0 ≤ (27 + lamLoc) * d₀ ^ 2 + (53 + lamLoc) * d₁ ^ 2 := by
      nlinarith only [hlamLoc_mem.1, hd₀_sq_le, sq_nonneg d₀, sq_nonneg d₁]
    linarith only [hsub, hquad, hquad_nonneg]
  · intro hgmin
    obtain ⟨lam', ⟨hKKT', hge'⟩, _⟩ :=
      (isTrseGlobalMin_iff_existsUnique_kkt example3H_isHermitian example3c xLocal).mp hgmin
    have hlam_eq := hxLoc_kkt.unique_lam hKKT'
    rw [minEig_example3H] at hge'
    linarith [hlamLoc_mem.2]
  · refine isTrseGlobalMin_of_trseKKT_ge_neg_minEig example3H_isHermitian hxGlob_kkt ?_
    rw [minEig_example3H]; linarith [hlamGlob_mem.1]
  · have hstep_vec : xLocal - (1 / (53 : ℝ)) • trsGrad example3H example3c xLocal =
        (1 + (1 / 53) * lamLoc) • xLocal := by
      have hstat := ((isTrseKKT_iff example3H example3c xLocal lamLoc).mp hxLoc_kkt).1
      ext i; have hi := congrFun hstat i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply] at hi
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        trsGrad_apply]
      linear_combination -(1 / (53 : ℝ)) * hi
    have hscale_pos : 0 < 1 + (1 / (53 : ℝ)) * lamLoc := by linarith [hlamLoc_mem.1]
    have hstep_norm : ‖xLocal - (1 / (53 : ℝ)) • trsGrad example3H example3c xLocal‖ =
        1 + (1 / (53 : ℝ)) * lamLoc := by
      rw [hstep_vec, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos, hxLoc_norm, mul_one]
    have hstep_ne : xLocal - (1 / (53 : ℝ)) • trsGrad example3H example3c xLocal ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith)
    rw [pgeStep_def]; dsimp only
    rw [ite_eq_right hstep_ne, hstep_norm, hstep_vec, smul_smul, inv_mul_cancel₀ hscale_pos.ne',
      one_smul]

end JainKarCounterexample

/-! ### Lemma 4.4, Theorem 4.5, and Stepsize Bounds -/

section TraceShiftReformulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalized trace `τ = tr(H) / n` of an `n × n` real matrix `H`. -/
@[expose] noncomputable def traceAvg (H : Matrix ι ι ℝ) : ℝ :=
  Matrix.trace H / (Fintype.card ι : ℝ)

omit [DecidableEq ι] in
lemma traceAvg_def (H : Matrix ι ι ℝ) :
    traceAvg H = Matrix.trace H / (Fintype.card ι : ℝ) := rfl

private lemma trace_eq_sum_eigenvalues {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    Matrix.trace H = ∑ i, hH.eigenvalues i := by
  obtain ⟨hUtU, _, hdecomp⟩ := isHermitian_spectral_real hH
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  calc
    Matrix.trace H = Matrix.trace ((U * Matrix.diagonal hH.eigenvalues) * Uᵀ) := by
          conv_lhs => rw [hdecomp]
    _ = Matrix.trace (Uᵀ * (U * Matrix.diagonal hH.eigenvalues)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Uᵀ * U) * Matrix.diagonal hH.eigenvalues) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (Matrix.diagonal hH.eigenvalues) := by rw [hUtU, Matrix.one_mul]
    _ = ∑ i, hH.eigenvalues i := Matrix.trace_diagonal hH.eigenvalues

private lemma minEig_lt_traceAvg_and_lt_opNormMat [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    minEig H < traceAvg H ∧ traceAvg H < opNormMat H := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr : Matrix.trace H = ∑ i, hH.eigenvalues i := trace_eq_sum_eigenvalues hH
  obtain ⟨_, hUUt, hdecomp⟩ := isHermitian_spectral_real hH
  have hex_gt : ∃ i₁ : ι, minEig H < hH.eigenvalues i₁ := by
    by_contra hall; push Not at hall
    apply h_not_scalar; refine ⟨minEig H, ?_⟩
    have hdiag : Matrix.diagonal hH.eigenvalues = minEig H • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact le_antisymm (hall i) (minEig_le_eigenvalues hH i)
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.one_apply_ne hij,
          smul_eq_mul, mul_zero]
    conv_lhs => rw [hdecomp, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
  have hsum_gt : ∑ _i : ι, minEig H < ∑ i : ι, hH.eigenvalues i :=
    Finset.sum_lt_sum (fun i _ ↦ minEig_le_eigenvalues hH i)
      (by obtain ⟨i₁, hi₁⟩ := hex_gt; exact ⟨i₁, Finset.mem_univ i₁, hi₁⟩)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← htr] at hsum_gt
  have hex_lt : ∃ i₂ : ι, hH.eigenvalues i₂ < opNormMat H := by
    by_contra hall; push Not at hall
    apply h_not_scalar; refine ⟨opNormMat H, ?_⟩
    have hdiag : Matrix.diagonal hH.eigenvalues = opNormMat H • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact le_antisymm (abs_le.mp (eigenvalues_abs_le_opNormMat hH i)).2 (hall i)
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.one_apply_ne hij,
          smul_eq_mul, mul_zero]
    conv_lhs => rw [hdecomp, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
  have hsum_lt : ∑ i : ι, hH.eigenvalues i < ∑ _i : ι, opNormMat H :=
    Finset.sum_lt_sum (fun i _ ↦ (abs_le.mp (eigenvalues_abs_le_opNormMat hH i)).2)
      (by obtain ⟨i₂, hi₂⟩ := hex_lt; exact ⟨i₂, Finset.mem_univ i₂, hi₂⟩)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← htr] at hsum_lt
  exact ⟨by rw [traceAvg_def, lt_div_iff₀ hcard_pos]; linarith,
    by rw [traceAvg_def, div_lt_iff₀ hcard_pos]; linarith⟩

private lemma opNormMat_one_le : opNormMat (1 : Matrix ι ι ℝ) ≤ 1 := by
  rw [opNormMat_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(EuclideanSpace.equiv ι ℝ).symm ((1 : Matrix ι ι ℝ).mulVec x.ofLp)‖ ≤ 1 * ‖x‖
  have h1 : (EuclideanSpace.equiv ι ℝ).symm ((1 : Matrix ι ι ℝ).mulVec x.ofLp) = x := by ext i; simp
  rw [h1, one_mul]

/-- **Lemma 4.4, part 1**: if `H` is real symmetric and not a scalar multiple of
`I`, then `H - (tr(H) / n) I` is not positive semidefinite. -/
theorem not_posSemidef_sub_traceAvg [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    ¬ (H - traceAvg H • 1).PosSemidef := by
  obtain ⟨hmin_lt, _⟩ := minEig_lt_traceAvg_and_lt_opNormMat hH h_not_scalar
  intro hpsd
  have hpsd' : (H + (-traceAvg H) • 1).PosSemidef := by
    simpa [sub_eq_add_neg, neg_smul] using hpsd
  linarith [(shifted_posSemidef_iff_ge_neg_minEig hH (-traceAvg H)).mp hpsd']

/-- **Lemma 4.4, part 2 (`(4.16)`)**: if `H` is real symmetric and not a scalar multiple of
`I`, then `‖H - (tr(H) / n) I‖₂ < 2 ‖H‖₂`. -/
theorem opNormMat_sub_traceAvg_lt_two_mul [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    opNormMat (H - traceAvg H • 1) < 2 * opNormMat H := by
  obtain ⟨hmin_lt, hmax_lt⟩ := minEig_lt_traceAvg_and_lt_opNormMat hH h_not_scalar
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hH
  have hmin_ge : -opNormMat H ≤ minEig H := by
    linarith [hi₀, (abs_le.mp (eigenvalues_abs_le_opNormMat hH i₀)).1]
  have habs_tau : |traceAvg H| < opNormMat H := abs_lt.mpr ⟨by linarith, hmax_lt⟩
  rw [opNormMat_def] at habs_tau
  calc
    opNormMat (H - traceAvg H • 1)
        = ‖H - traceAvg H • (1 : Matrix ι ι ℝ)‖ := opNormMat_def _
    _ ≤ ‖H‖ + ‖traceAvg H • (1 : Matrix ι ι ℝ)‖ := norm_sub_le _ _
    _ = ‖H‖ + |traceAvg H| * opNormMat (1 : Matrix ι ι ℝ) := by
          rw [opNormMat_def, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖H‖ + |traceAvg H| * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left opNormMat_one_le (abs_nonneg _)) _
    _ < 2 * ‖H‖ := by linarith
    _ = 2 * opNormMat H := by rw [opNormMat_def]

private lemma minEig_sub_traceAvg [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    minEig (H - traceAvg H • 1) = minEig H - traceAvg H := by
  have hH' : (H - traceAvg H • 1).IsHermitian := by
    simpa [sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-traceAvg H)
  refine le_antisymm ?_ ?_
  · have heq2 : H + (-(minEig (H - traceAvg H • 1) + traceAvg H)) • 1 =
        (H - traceAvg H • 1) + (-minEig (H - traceAvg H • 1)) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    have hpsd2 : (H + (-(minEig (H - traceAvg H • 1) + traceAvg H)) • 1).PosSemidef := by
      rw [heq2]
      exact (shifted_posSemidef_iff_ge_neg_minEig hH' (-minEig (H - traceAvg H • 1))).mpr
        (le_refl _)
    have h2 :=
      (shifted_posSemidef_iff_ge_neg_minEig hH (-(minEig (H - traceAvg H • 1) + traceAvg H))).mp
        hpsd2
    linarith [neg_le_neg_iff.mp h2]
  · have heq : (H - traceAvg H • 1) + (-(minEig H - traceAvg H)) • 1 = H + (-minEig H) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    have hpsd1 : ((H - traceAvg H • 1) + (-(minEig H - traceAvg H)) • 1).PosSemidef := by
      rw [heq]; exact (shifted_posSemidef_iff_ge_neg_minEig hH (-minEig H)).mpr (le_refl _)
    have h1 := (shifted_posSemidef_iff_ge_neg_minEig hH' (-(minEig H - traceAvg H))).mp hpsd1
    linarith [neg_le_neg_iff.mp h1]

private lemma trsObj_eq_sub_traceAvg_add (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    trsObj H c x = trsObj (H - traceAvg H • 1) c x + (traceAvg H / 2) * ‖x‖ ^ 2 := by
  rw [trsObj_def, trsObj_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, norm_euclidean_sq]
  ring

/-- **Theorem 4.5, part 1**: when `H` is not a scalar matrix, `(TRSe)` and
the indefinite trust-region subproblem `(4.17)` with Hessian `H - (tr(H) / n) I` have the exact
same global minimizers. -/
theorem isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ))
    (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrseGlobalMin H c x ↔ IsTrsGlobalMin (H - traceAvg H • 1) c x := by
  have hH' : (H - traceAvg H • 1).IsHermitian := by
    simpa [sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-traceAvg H)
  constructor
  · intro hgmin
    obtain ⟨lam, ⟨hKKT, hlam_ge⟩, _⟩ := (isTrseGlobalMin_iff_existsUnique_kkt hH c x).mp hgmin
    rw [isTrseKKT_iff] at hKKT
    obtain ⟨hmin_lt, _⟩ := minEig_lt_traceAvg_and_lt_opNormMat hH h_not_scalar
    let lam' := lam + traceAvg H
    have hstat' : ((H - traceAvg H • 1) + lam' • 1).mulVec x.ofLp = -c := by
      have heq : (H - traceAvg H • 1) + lam' • 1 = H + lam • 1 := by
        ext i j; by_cases hij : i = j <;> simp [lam', hij]
      rw [heq]; exact hKKT.1
    have hKKT' : IsTrsKKT (H - traceAvg H • 1) c x lam' :=
      (isTrsKKT_iff _ c x lam').mpr ⟨by dsimp [lam']; linarith, hstat', hKKT.2.le, by simp [hKKT.2]⟩
    have hlam'_ge : -minEig (H - traceAvg H • 1) ≤ lam' := by
      rw [minEig_sub_traceAvg hH]; dsimp [lam']; linarith
    exact isTrsGlobalMin_of_kkt_ge_neg_minEig hH' hKKT' hlam'_ge
  · intro hgmin
    obtain ⟨lam', ⟨hKKT', hlam'_ge⟩, _⟩ := (isTrsGlobalMin_iff_existsUnique_kkt hH' c x).mp hgmin
    rw [isTrsKKT_iff] at hKKT'
    have hx_norm1 : ‖x‖ = 1 := by
      by_contra hne
      have hx_lt1 : ‖x‖ < 1 := lt_of_le_of_ne hKKT'.2.2.1 hne
      have hlam'0 : lam' = 0 := (mul_eq_zero.mp hKKT'.2.2.2).resolve_right (by linarith)
      rw [hlam'0] at hlam'_ge
      exact not_posSemidef_sub_traceAvg hH h_not_scalar
        (by simpa using (shifted_posSemidef_iff_ge_neg_minEig hH' 0).mpr hlam'_ge)
    rw [isTrseGlobalMin_iff]
    refine ⟨(mem_unitSphere_iff ι x).mpr hx_norm1, fun y hy ↦ ?_⟩
    have hy_norm1 : ‖y‖ = 1 := (mem_unitSphere_iff ι y).mp hy
    have hmin_y := ((isTrsGlobalMin_iff (H - traceAvg H • 1) c x).mp hgmin).2 y
      ((mem_unitBall_iff ι y).mpr hy_norm1.le)
    rw [trsObj_eq_sub_traceAvg_add H c x, trsObj_eq_sub_traceAvg_add H c y, hx_norm1, hy_norm1]
    linarith

/-- **Theorem 4.5, part 2**: when `H` is not a scalar matrix, the optimal
value of `(TRSe)` equals the optimal value of the shifted `(TRS)` plus `tr(H) / (2n)`. -/
theorem trseOptVal_eq_trsOptVal_sub_traceAvg_add [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ))
    (c : ι → ℝ) :
    trseOptVal H c = trsOptVal (H - traceAvg H • 1) c + traceAvg H / 2 := by
  have hne_s : (unitSphere ι).Nonempty := nonempty_unitSphere_of_nonempty
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_unitSphere ι).exists_isMinOn hne_s (continuous_trsObj H c).continuousOn
  have hxStar_gmin_b := (isTrseGlobalMin_iff_isTrsGlobalMin_sub_traceAvg hH h_not_scalar c xStar).mp
    ((isTrseGlobalMin_iff H c xStar).mp ⟨hxStar_mem, fun y hy ↦ hxStar_min hy⟩)
  have hval_e : trseOptVal H c = trsObj H c xStar := by
    rw [trseOptVal_def]
    exact le_antisymm
      (csInf_le ((isCompact_unitSphere ι).image (continuous_trsObj H c)).bddBelow
        ⟨xStar, hxStar_mem, rfl⟩)
      (le_csInf (hne_s.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxStar_min hy))
  have hval_b : trsOptVal (H - traceAvg H • 1) c = trsObj (H - traceAvg H • 1) c xStar := by
    rw [trsOptVal_def]
    exact le_antisymm
      (csInf_le ((isCompact_unitBall ι).image (continuous_trsObj (H - traceAvg H • 1) c)).bddBelow
        ⟨xStar, ((isTrsGlobalMin_iff _ c xStar).mp hxStar_gmin_b).1, rfl⟩)
      (le_csInf ((nonempty_unitBall ι).image _)
        (by rintro _ ⟨y, hy, rfl⟩; exact ((isTrsGlobalMin_iff _ c xStar).mp hxStar_gmin_b).2 y hy))
  rw [hval_e, hval_b, trsObj_eq_sub_traceAvg_add H c xStar,
    (mem_unitSphere_iff ι xStar).mp hxStar_mem]
  ring

private lemma opNormMat_pos_of_not_scalar [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    0 < opNormMat H := by
  obtain ⟨hmin_lt, hmax_lt⟩ := minEig_lt_traceAvg_and_lt_opNormMat hH h_not_scalar
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEig hH
  linarith [hi₀, (abs_le.mp (eigenvalues_abs_le_opNormMat hH i₀)).1]

private lemma opNormMat_sub_traceAvg_pos [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    0 < opNormMat (H - traceAvg H • 1) := by
  have hH' : (H - traceAvg H • 1).IsHermitian := by
    simpa [sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-traceAvg H)
  refine opNormMat_pos_of_not_scalar hH' ?_
  rintro ⟨α, hα⟩; apply h_not_scalar; refine ⟨α + traceAvg H, ?_⟩
  ext i j; have hij := congrFun (congrFun hα i) j
  by_cases h : i = j <;>
    simp [h, Matrix.sub_apply, Matrix.smul_apply] at hij ⊢ <;>
    linarith

/-- **Stepsize comparison (`TRS_Solving_0711.tex:918-921`)**: for any non-scalar symmetric `H`,
the `(TRS)` stepsize upper bound `2 / ‖H - (tr(H) / n) I‖₂` strictly exceeds the `(TRSe)` bound
`1 / ‖H‖₂`. -/
theorem stepsize_sub_traceAvg_gt [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    1 / opNormMat H < 2 / opNormMat (H - traceAvg H • 1) := by
  rw [div_lt_div_iff₀ (opNormMat_pos_of_not_scalar hH h_not_scalar)
    (opNormMat_sub_traceAvg_pos hH h_not_scalar)]
  linarith [opNormMat_sub_traceAvg_lt_two_mul hH h_not_scalar]

/-- **Stepsize comparison (`TRS_Solving_0711.tex:923-927`)**: when `H` is positive semidefinite
and non-scalar, `1 / ‖H‖₂ < 1 / ‖H - (tr(H) / n) I‖₂`, so
`2 / ‖H - (tr(H) / n) I‖₂ > 2 * (1 / ‖H‖₂)`. -/
theorem stepsize_sub_traceAvg_gt_two_mul_of_posSemidef [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (hpsd : H.PosSemidef)
    (h_not_scalar : ¬ ∃ α : ℝ, H = α • (1 : Matrix ι ι ℝ)) :
    1 / opNormMat H < 1 / opNormMat (H - traceAvg H • 1) := by
  have hL := opNormMat_pos_of_not_scalar hH h_not_scalar
  have hL' := opNormMat_sub_traceAvg_pos hH h_not_scalar
  obtain ⟨hmin_lt, hmax_lt⟩ := minEig_lt_traceAvg_and_lt_opNormMat hH h_not_scalar
  have hmin_nn : 0 ≤ minEig H := by
    linarith [(shifted_posSemidef_iff_ge_neg_minEig hH 0).mp (by simpa using hpsd)]
  let δ := min (traceAvg H) (opNormMat H - traceAvg H)
  have hδ_pos : 0 < δ := lt_min (lt_of_le_of_lt hmin_nn hmin_lt) (sub_pos.mpr hmax_lt)
  have hδ1 : δ ≤ traceAvg H := min_le_left _ _
  have hδ2 : δ ≤ opNormMat H - traceAvg H := min_le_right _ _
  have hnorm_lt : opNormMat (H - traceAvg H • 1) < opNormMat H := by
    rw [opNormMat_def, Matrix.l2_opNorm_def]
    refine (ContinuousLinearMap.opNorm_le_bound _ (M := opNormMat H - δ)
      (by linarith only [hδ2, hmin_nn, hmin_lt]) fun x ↦ ?_).trans_lt
      (by linarith only [hδ_pos])
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    obtain ⟨hUtU, hUUt, hdecomp⟩ := isHermitian_spectral_real hH
    let y : ι → ℝ := Uᵀ.mulVec x.ofLp
    have hy_norm : ∑ i, y i ^ 2 = ‖x‖ ^ 2 := by
      have ho := dotProduct_orthogonal_mulVec hUtU y
      rw [mulVec_mulVec, hUUt, one_mulVec, ← norm_euclidean_sq] at ho
      simpa [dotProduct, pow_two] using ho.symm
    have hmul : (H - traceAvg H • 1).mulVec x.ofLp =
        U.mulVec (fun i ↦ (hH.eigenvalues i - traceAvg H) * y i) := by
      have h1 : H - traceAvg H • 1 =
          U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - traceAvg H) * Uᵀ := by
        calc
          H - traceAvg H • 1
              = U * Matrix.diagonal hH.eigenvalues * Uᵀ - traceAvg H • (U * Uᵀ) := by
                  rw [← hdecomp, hUUt]
          _ = U * (Matrix.diagonal hH.eigenvalues - traceAvg H • 1) * Uᵀ := by
                  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                    Matrix.mul_one]
          _ = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - traceAvg H) * Uᵀ := by
                  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h1, ← mulVec_mulVec, ← mulVec_mulVec]
      congr 1; ext i; simp [y, Matrix.mulVec_diagonal]
    have hsq_out : ‖(EuclideanSpace.equiv ι ℝ).symm ((H - traceAvg H • 1).mulVec x.ofLp)‖ ^ 2 ≤
        ((opNormMat H - δ) * ‖x‖) ^ 2 := by
      rw [hmul, norm_euclidean_sq]
      change (U.mulVec fun i ↦ (hH.eigenvalues i - traceAvg H) * y i) ⬝ᵥ
          (U.mulVec fun i ↦ (hH.eigenvalues i - traceAvg H) * y i) ≤
        ((opNormMat H - δ) * ‖x‖) ^ 2
      have ho := dotProduct_orthogonal_mulVec hUtU (fun i ↦ (hH.eigenvalues i - traceAvg H) * y i)
      rw [ho]; simp only [dotProduct]
      have hterm : ∀ i : ι,
          (hH.eigenvalues i - traceAvg H) * y i * ((hH.eigenvalues i - traceAvg H) * y i) ≤
            (opNormMat H - δ) ^ 2 * (y i * y i) := by
        intro i
        have hdiff_le : |hH.eigenvalues i - traceAvg H| ≤ opNormMat H - δ :=
          abs_le.mpr ⟨by linarith only [hδ1, hδ2, hmin_nn, minEig_le_eigenvalues hH i],
            by linarith only [hδ1, hδ2, (abs_le.mp (eigenvalues_abs_le_opNormMat hH i)).2]⟩
        have hsq_le : (hH.eigenvalues i - traceAvg H) ^ 2 ≤ (opNormMat H - δ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2; rwa [sq_abs] at h1
        calc
          (hH.eigenvalues i - traceAvg H) * y i * ((hH.eigenvalues i - traceAvg H) * y i)
              = (hH.eigenvalues i - traceAvg H) ^ 2 * (y i * y i) := by ring
          _ ≤ (opNormMat H - δ) ^ 2 * (y i * y i) :=
              mul_le_mul_of_nonneg_right hsq_le (mul_self_nonneg _)
      calc
        ∑ i, (hH.eigenvalues i - traceAvg H) * y i * ((hH.eigenvalues i - traceAvg H) * y i)
            ≤ ∑ i, (opNormMat H - δ) ^ 2 * (y i * y i) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (opNormMat H - δ) ^ 2 * ∑ i, y i ^ 2 := by
              rw [← Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
        _ = ((opNormMat H - δ) * ‖x‖) ^ 2 := by rw [hy_norm]; ring
    change ‖(EuclideanSpace.equiv ι ℝ).symm ((H - traceAvg H • 1).mulVec x.ofLp)‖ ≤
      (opNormMat H - δ) * ‖x‖
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (by linarith only [hδ2, hmin_nn, hmin_lt]) (norm_nonneg x))).mp hsq_out
  rw [div_lt_div_iff₀ hL hL']
  linarith

end TraceShiftReformulation

end Papers.arxiv_2207_05597

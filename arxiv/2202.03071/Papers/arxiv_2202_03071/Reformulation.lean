module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Vu, Toan Tran, Man-Chung Yue, Viet Anh
   Nguyen, "Distributionally Robust Fair Principal Components via Geodesic Descents",
   arXiv:2202.03071 (v1), https://arxiv.org/abs/2202.03071. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03071.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Analysis.Matrix.KyFan
import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Closed-Form Reformulations of Distributionally Robust Fair PCA

This module formalizes the single-subgroup Wasserstein supremum (`prop:Wass-refor`), the binary
distributionally robust fair PCA reformulation (`thm:Wass-refor`), and the non-binary generalized
fair PCA reformulation (`thm:refor-gen`) from Section 3.2, Appendix A.2, and Appendix B of Hieu Vu,
Toan Tran, Man-Chung Yue, and Viet Anh Nguyen, "Distributionally Robust Fair Principal Components
via Geodesic Descents" (`arXiv:2202.03071v1`).

## Main declarations

* `Papers.arxiv_2202_03071.wassSingleSup`, `Papers.arxiv_2202_03071.wassSingleSup_eq_of_nonneg`,
  `Papers.arxiv_2202_03071.wassSingleSup_eq_of_neg_ge`,
  `Papers.arxiv_2202_03071.wassSingleSup_eq_of_neg_lt`,
  `Papers.arxiv_2202_03071.wassSingleSup_eq`: closed-form evaluation of the single-subgroup
  Bures–Wasserstein worst-case reconstruction error (`prop:Wass-refor`, Proposition 3.3).
* `Papers.arxiv_2202_03071.reparamKappa`, `Papers.arxiv_2202_03071.reparamTheta`,
  `Papers.arxiv_2202_03071.reparamVartheta`, `Papers.arxiv_2202_03071.reparamCostMatrix`,
  `Papers.arxiv_2202_03071.reparamSubObj`, `Papers.arxiv_2202_03071.reparamObj`,
  `Papers.arxiv_2202_03071.secondMomentMatrix_isHermitian`,
  `Papers.arxiv_2202_03071.wassReformulation_eq`: binary DRO reformulation (`thm:Wass-refor`,
  Theorem 3.2).
* `Papers.arxiv_2202_03071.genReparamCoeff`, `Papers.arxiv_2202_03071.genReparamObj`,
  `Papers.arxiv_2202_03071.genPaperEq14Obj`, `Papers.arxiv_2202_03071.genReformulation_eq`,
  `Papers.arxiv_2202_03071.genReformulation_paper_eq_14_counterexample`: non-binary DRO
  reformulation (`thm:refor-gen`, Theorem 7.2) and counterexample to the unnumbered display in
  Theorem 7.2 of `arXiv:2202.03071v1`.

## Source correspondence

* `iclr2022_conference.tex` Proposition 3.3 `prop:Wass-refor` (lines 252–263, proof lines 501–558):
  `wassSingleSup`, `wassSingleSup_eq_of_nonneg`, `wassSingleSup_eq_of_neg_ge`,
  `wassSingleSup_eq_of_neg_lt`, `wassSingleSup_eq`.
* `iclr2022_conference.tex` Theorem 3.2 `thm:Wass-refor` (lines 204–227, proof lines 560–576):
  `reparamKappa`, `reparamTheta`, `reparamVartheta`, `reparamCostMatrix`, `reparamSubObj`,
  `reparamObj`, `wassReformulation_eq`.
* `iclr2022_conference.tex` Theorem 7.2 `thm:refor-gen` (lines 675–708):
  `genReparamCoeff`, `genReparamObj`, `genPaperEq14Obj`, `genReformulation_eq`,
  `genReformulation_paper_eq_14_counterexample`.
  Note: the unnumbered display in Theorem 7.2 (line 683) omits the $V$-dependent baseline term
  $\sum_{b \in \mathcal{A}} \widehat{p}_b (\langle I_d - V V^\top, \widehat{M}_b \rangle +
  \varepsilon_b)$ present on line 704 of the proof; `genReformulation_eq` restores this term in
  `genReparamObj`, and `genReformulation_paper_eq_14_counterexample` refutes the literal display
  (`genPaperEq14Obj`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2202_03071

/-! ### 1. Single-subgroup Wasserstein supremum (`prop:Wass-refor`) -/

section SingleSubgroup

/-- Single-subgroup Bures–Wasserstein worst-case scaled reconstruction error
`sup {υ * E_{Q_a}[ℓ(V, X)] | W(Q_a, Phat_a) ≤ ε_a}`. -/
@[expose] def wassSingleSup {d k : ℕ} (Phat_a : Measure (EuclideanSpace ℝ (Fin d)))
    (upsilon eps_a : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup ((fun Q_a : Measure (EuclideanSpace ℝ (Fin d)) ↦
    upsilon * ∫ x, reconstructionError V x ∂Q_a) ''
      {Q_a | IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧ wassersteinDiv Q_a Phat_a ≤ eps_a})

/-- Definitional expansion of `wassSingleSup`. -/
theorem wassSingleSup_def {d k : ℕ} (Phat_a : Measure (EuclideanSpace ℝ (Fin d)))
    (upsilon eps_a : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    wassSingleSup Phat_a upsilon eps_a V =
      sSup ((fun Q_a : Measure (EuclideanSpace ℝ (Fin d)) ↦
        upsilon * ∫ x, reconstructionError V x ∂Q_a) ''
          {Q_a | IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧
            wassersteinDiv Q_a Phat_a ≤ eps_a}) := rfl

/-- Evaluation lemma for `wassSingleSup`. -/
@[simp, grind =]
theorem wassSingleSup_apply {d k : ℕ} (Phat_a : Measure (EuclideanSpace ℝ (Fin d)))
    (upsilon eps_a : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    wassSingleSup Phat_a upsilon eps_a V =
      sSup ((fun Q_a : Measure (EuclideanSpace ℝ (Fin d)) ↦
        upsilon * ∫ x, reconstructionError V x ∂Q_a) ''
          {Q_a | IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧
            wassersteinDiv Q_a Phat_a ≤ eps_a}) := rfl

private lemma sqrt_mul_transpose_self' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [hT]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

private lemma inner_complProj_eq_norm_sq_add_frobenius {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (m : EuclideanSpace ℝ (Fin d)) (L : Matrix (Fin d) (Fin d) ℝ) :
    ⟪complProj V, L * Lᵀ + Matrix.vecMulVec m.ofLp m.ofLp⟫ =
      ‖(complProj V).toEuclideanLin m‖ ^ 2 + ‖complProj V * L‖ ^ 2 := by
  let P := complProj V
  have hPt : Pᵀ = P := complProj_transpose V
  have hPP : P * P = P := complProj_mul_self hV
  have h1 : ⟪P, L * Lᵀ⟫ = ‖P * L‖ ^ 2 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hPt,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.transpose_mul, hPt, Matrix.mul_assoc, ← Matrix.mul_assoc P P L, hPP,
      Matrix.trace_mul_comm Lᵀ (P * L), ← Matrix.mul_assoc]
  have h2 : ⟪P, Matrix.vecMulVec m.ofLp m.ofLp⟫ = ‖P.toEuclideanLin m‖ ^ 2 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hPt,
      ← real_inner_self_eq_norm_sq]
    have hinner_id : ⟪P.toEuclideanLin m, P.toEuclideanLin m⟫ = ⟪m, P.toEuclideanLin m⟫ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hPt, ← LinearMap.comp_apply,
        Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hPP]
    rw [hinner_id, PiLp.inner_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hPji : P j i = P i j := (congr_fun (congr_fun hPt j) i).symm
    rw [hPji]
    ring
  rw [inner_add_right, h1, h2, add_comm]

private lemma inner_complProj_secondMoment_nonneg {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MemLp id 2 μ) :
    0 ≤ ⟪complProj V, ProbabilityTheory.secondMomentMatrix μ id⟫ := by
  rw [← integral_reconstructionError_eq_inner_secondMoment hV hμ]
  exact integral_nonneg fun x ↦ reconstructionError_nonneg V x

private lemma wassSingleSup_upper {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) (upsilon : ℝ) {eps_a : ℝ} (_heps : 0 ≤ eps_a)
    {Q_a : Measure (EuclideanSpace ℝ (Fin d))}
    (hQ_a : Q_a ∈ {Q_a | IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧
      wassersteinDiv Q_a Phat_a ≤ eps_a}) :
    upsilon * ∫ x, reconstructionError V x ∂Q_a ≤
      if 0 ≤ upsilon then
        upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ +
          Real.sqrt eps_a) ^ 2
      else if eps_a ≤ ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ then
        upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ -
          Real.sqrt eps_a) ^ 2
      else 0 := by
  rcases hQ_a with ⟨hprob, hmem, hwass⟩
  set e := ∫ x, reconstructionError V x ∂Q_a
  set s := ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫
  have he_nn : 0 ≤ e := integral_nonneg fun x ↦ reconstructionError_nonneg V x
  have hgap : |Real.sqrt e - Real.sqrt s| ≤ Real.sqrt eps_a := by
    have h1 := abs_sqrt_integral_reconstructionError_sub_le hV hmem hPhat_a
    rw [integral_reconstructionError_eq_inner_secondMoment hV hPhat_a] at h1
    exact h1.trans (Real.sqrt_le_sqrt hwass)
  split_ifs with hups hle
  · have hsqrt : Real.sqrt e ≤ Real.sqrt s + Real.sqrt eps_a := by
      linarith [(le_abs_self _).trans hgap]
    have hsq : e ≤ (Real.sqrt s + Real.sqrt eps_a) ^ 2 := by
      calc e = (Real.sqrt e) ^ 2 := (Real.sq_sqrt he_nn).symm
        _ ≤ (Real.sqrt s + Real.sqrt eps_a) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg e) hsqrt 2
    exact mul_le_mul_of_nonneg_left hsq hups
  · have hsqrt : Real.sqrt s - Real.sqrt eps_a ≤ Real.sqrt e := by
      linarith [(neg_le_abs _).trans hgap]
    have hdiff_nn : 0 ≤ Real.sqrt s - Real.sqrt eps_a :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hle)
    have hsq : (Real.sqrt s - Real.sqrt eps_a) ^ 2 ≤ e := by
      calc (Real.sqrt s - Real.sqrt eps_a) ^ 2 ≤ (Real.sqrt e) ^ 2 :=
            pow_le_pow_left₀ hdiff_nn hsqrt 2
        _ = e := Real.sq_sqrt he_nn
    exact mul_le_mul_of_nonpos_left hsq (le_of_lt (not_le.mp hups))
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hups)) he_nn

private lemma exists_unit_mem_ker_transpose {d k : ℕ} (hkd : k < d)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ (complProj V).toEuclideanLin u = u := by
  have hrank : Module.finrank ℝ (LinearMap.range Vᵀ.toEuclideanLin) ≤ k := by
    calc Module.finrank ℝ (LinearMap.range Vᵀ.toEuclideanLin)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
          Submodule.finrank_le (LinearMap.range Vᵀ.toEuclideanLin)
      _ = k := finrank_euclideanSpace_fin
  have hnull := LinearMap.finrank_range_add_finrank_ker Vᵀ.toEuclideanLin
  rw [finrank_euclideanSpace_fin] at hnull
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Vᵀ.toEuclideanLin) := by omega
  obtain ⟨w, hw_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos
  refine ⟨‖w.1‖⁻¹ • w.1, norm_smul_inv_norm fun h ↦ hw_ne (Subtype.ext h), ?_⟩
  rw [complProj_apply, map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  change ‖w.1‖⁻¹ • w.1 - V.toEuclideanLin (Vᵀ.toEuclideanLin (‖w.1‖⁻¹ • w.1)) = ‖w.1‖⁻¹ • w.1
  rw [map_smul, LinearMap.mem_ker.mp w.2, smul_zero, map_zero, sub_zero]

private lemma gaussian_shift_witness {d k : ℕ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    let m₀ := ∫ x, x ∂Phat_a
    let S₀ := TauCeti.covMatrix Phat_a
    let L₀ := CFC.sqrt S₀
    let Q := multivariateGaussian (A.toEuclideanLin m₀ + v) ((A * L₀) * (A * L₀)ᵀ)
    IsProbabilityMeasure Q ∧ MemLp id 2 Q ∧
      wassersteinDiv Q Phat_a ≤ ‖A.toEuclideanLin m₀ + v - m₀‖ ^ 2 + ‖A * L₀ - L₀‖ ^ 2 ∧
      ∫ x, reconstructionError V x ∂Q =
        ‖(complProj V).toEuclideanLin (A.toEuclideanLin m₀ + v)‖ ^ 2 +
          ‖complProj V * (A * L₀)‖ ^ 2 := by
  intro m₀ S₀ L₀ Q
  have hS₀ : S₀.PosSemidef := TauCeti.posSemidef_covMatrix Phat_a hPhat_a
  have hL₀ : L₀ * L₀ᵀ = S₀ := sqrt_mul_transpose_self' hS₀
  have hSQ : ((A * L₀) * (A * L₀)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (A * L₀)
  refine ⟨inferInstance, IsGaussian.memLp_two_id, ?_, ?_⟩
  · have h1 : (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1 = 1 := by simp
    let π := MeasureTheory.gaussianOrthogonalCoupling (A.toEuclideanLin m₀ + v) m₀ (A * L₀) L₀ 1
    have hπ : TauCeti.IsCoupling π Q (multivariateGaussian m₀ S₀) := by
      simpa only [Q, hL₀] using
        MeasureTheory.isCoupling_gaussianOrthogonalCoupling
          (A.toEuclideanLin m₀ + v) m₀ (A * L₀) L₀ h1
    have hgel := MeasureTheory.gelbrich_le_integral_norm_sub_sq hπ
      (IsGaussian.memLp_two_id (μ := Q))
      (IsGaussian.memLp_two_id (μ := multivariateGaussian m₀ S₀))
    have hcost := MeasureTheory.integral_norm_sub_sq_gaussianOrthogonalCoupling
      (A.toEuclideanLin m₀ + v) m₀ (A * L₀) L₀ h1
    rw [Matrix.mul_one] at hcost
    rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSQ,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS₀, hcost] at hgel
    rw [wassersteinDiv_def]
    dsimp only [Q]
    rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian _ hSQ]
    exact hgel
  · have hcov : TauCeti.covMatrix Q = (A * L₀) * (A * L₀)ᵀ :=
      TauCeti.Probability.covMatrix_multivariateGaussian _ hSQ
    have hmean : ∫ x, x ∂Q = A.toEuclideanLin m₀ + v := integral_id_multivariateGaussian
    rw [integral_reconstructionError_eq_inner_secondMoment hV IsGaussian.memLp_two_id,
      ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer IsGaussian.memLp_two_id]
    simp only [Measure.map_id, id_def]
    rw [hcov, hmean]
    exact inner_complProj_eq_norm_sq_add_frobenius hV (A.toEuclideanLin m₀ + v) (A * L₀)

private lemma exists_mem_ambiguityBall_eq_wassSingleSup {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) (upsilon : ℝ) {eps_a : ℝ} (heps : 0 ≤ eps_a) :
    ∃ Q_a : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧ wassersteinDiv Q_a Phat_a ≤ eps_a ∧
      upsilon * ∫ x, reconstructionError V x ∂Q_a =
        if 0 ≤ upsilon then
          upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ +
            Real.sqrt eps_a) ^ 2
        else if eps_a ≤ ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ then
          upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ -
            Real.sqrt eps_a) ^ 2
        else 0 := by
  let m₀ := ∫ x, x ∂Phat_a
  let S₀ := TauCeti.covMatrix Phat_a
  let L₀ := CFC.sqrt S₀
  let P := complProj V
  have hS₀ : S₀.PosSemidef := TauCeti.posSemidef_covMatrix Phat_a hPhat_a
  have hL₀ : L₀ * L₀ᵀ = S₀ := sqrt_mul_transpose_self' hS₀
  have hPP : P * P = P := complProj_mul_self hV
  set s := ⟪P, ProbabilityTheory.secondMomentMatrix Phat_a id⟫
  have hs_nn : 0 ≤ s := inner_complProj_secondMoment_nonneg hV hPhat_a
  have hs_decomp : ‖P.toEuclideanLin m₀‖ ^ 2 + ‖P * L₀‖ ^ 2 = s := by
    have hmom := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hPhat_a
    simp only [Measure.map_id, id_def] at hmom
    rw [← inner_complProj_eq_norm_sq_add_frobenius hV m₀ L₀, hL₀, ← hmom]
  have hscale : ∀ α : ℝ,
      let Q_a := multivariateGaussian ((1 + α • P).toEuclideanLin m₀ + 0)
        (((1 + α • P) * L₀) * ((1 + α • P) * L₀)ᵀ)
      IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧
        wassersteinDiv Q_a Phat_a ≤ α ^ 2 * s ∧
        ∫ x, reconstructionError V x ∂Q_a = (1 + α) ^ 2 * s := by
    intro α
    obtain ⟨hprob, hmem, hwass, hint⟩ := gaussian_shift_witness hV hPhat_a (1 + α • P) 0
    have hm_diff : (1 + α • P).toEuclideanLin m₀ + 0 - m₀ = α • P.toEuclideanLin m₀ := by
      rw [add_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, add_sub_cancel_left]
    have hL_diff : (1 + α • P) * L₀ - L₀ = α • (P * L₀) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, add_sub_cancel_left]
    have hPm : P.toEuclideanLin ((1 + α • P).toEuclideanLin m₀ + 0) =
        (1 + α) • P.toEuclideanLin m₀ := by
      rw [add_zero, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, map_add, map_smul,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hPP, add_smul, one_smul]
    have hPL : P * ((1 + α • P) * L₀) = (1 + α) • (P * L₀) := by
      rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hPP,
        Matrix.add_mul, Matrix.smul_mul, add_smul, one_smul]
    rw [hm_diff, hL_diff, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at hwass
    rw [hPm, hPL, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at hint
    refine ⟨hprob, hmem, hwass.trans_eq ?_, hint.trans ?_⟩
    · rw [← hs_decomp]; ring
    · rw [← hs_decomp]; ring
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hPm0 : P.toEuclideanLin m₀ = 0 := by
      have hle : ‖P.toEuclideanLin m₀‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖P * L₀‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hPL0 : P * L₀ = 0 := by
      have hle : ‖P * L₀‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖P.toEuclideanLin m₀‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    split_ifs with hups hle
    · obtain ⟨u, hu_norm, hu_proj⟩ := exists_unit_mem_ker_transpose hkd V
      obtain ⟨hprob, hmem, hwass, hint⟩ :=
        gaussian_shift_witness hV hPhat_a 1 (Real.sqrt eps_a • u)
      have hQ_m : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin m₀ + Real.sqrt eps_a • u =
          m₀ + Real.sqrt eps_a • u := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      have hQ_L : (1 : Matrix (Fin d) (Fin d) ℝ) * L₀ = L₀ := Matrix.one_mul L₀
      rw [hQ_m, hQ_L] at hprob hmem hwass hint
      refine ⟨_, hprob, hmem, ?_, ?_⟩
      · rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, add_sub_cancel_left, norm_smul,
          hu_norm, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt heps] at hwass
        exact hwass
      · rw [map_add, hPm0, zero_add, map_smul, hu_proj, norm_smul, hu_norm, mul_one,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt heps, hPL0, norm_zero, zero_pow two_ne_zero,
          add_zero] at hint
        rw [hint, ← hs0, Real.sqrt_zero, zero_add, Real.sq_sqrt heps]
    · have heps0 : eps_a = 0 := le_antisymm (hle.trans hs0.symm.le) heps
      obtain ⟨hprob, hmem, hwass, hint⟩ := hscale 0
      refine ⟨_, hprob, hmem, by linarith, ?_⟩
      rw [hint, ← hs0, heps0, Real.sqrt_zero, sub_zero]
      ring
    · obtain ⟨hprob, hmem, hwass, hint⟩ := hscale 0
      refine ⟨_, hprob, hmem, by linarith, ?_⟩
      rw [hint, ← hs0]
      ring
  · split_ifs with hups hle
    · obtain ⟨hprob, hmem, hwass, hint⟩ := hscale (Real.sqrt (eps_a / s))
      refine ⟨_, hprob, hmem, ?_, ?_⟩
      · rw [Real.sq_sqrt (div_nonneg heps hs_pos.le), div_mul_cancel₀ _ hs_pos.ne'] at hwass
        exact hwass
      · have hsqrt : (1 + Real.sqrt (eps_a / s)) ^ 2 * s =
            (Real.sqrt s + Real.sqrt eps_a) ^ 2 := by
          rw [Real.sqrt_div heps]
          have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          field_simp [hs_ne]
          rw [Real.sq_sqrt hs_pos.le]
        rw [hint, hsqrt]
    · obtain ⟨hprob, hmem, hwass, hint⟩ := hscale (-Real.sqrt (eps_a / s))
      refine ⟨_, hprob, hmem, ?_, ?_⟩
      · rw [neg_sq, Real.sq_sqrt (div_nonneg heps hs_pos.le),
          div_mul_cancel₀ _ hs_pos.ne'] at hwass
        exact hwass
      · have hsqrt : (1 + -Real.sqrt (eps_a / s)) ^ 2 * s =
            (Real.sqrt s - Real.sqrt eps_a) ^ 2 := by
          rw [Real.sqrt_div heps]
          have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          field_simp [hs_ne]
          rw [Real.sq_sqrt hs_pos.le]
          ring
        rw [hint, hsqrt]
    · obtain ⟨hprob, hmem, hwass, hint⟩ := hscale (-1)
      refine ⟨_, hprob, hmem, ?_, ?_⟩
      · rw [neg_one_sq, one_mul] at hwass
        exact hwass.trans (not_le.mp hle).le
      · rw [hint]
        ring

/-- Unified analytical formula for the single-subgroup Wasserstein supremum (`prop:Wass-refor`). -/
theorem wassSingleSup_eq {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) (upsilon : ℝ) {eps_a : ℝ} (heps : 0 ≤ eps_a) :
    wassSingleSup Phat_a upsilon eps_a V =
      if 0 ≤ upsilon then
        upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ +
          Real.sqrt eps_a) ^ 2
      else if eps_a ≤ ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ then
        upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ -
          Real.sqrt eps_a) ^ 2
      else 0 := by
  rw [wassSingleSup_def]
  obtain ⟨Q_a, hprob, hmem, hwass, hint⟩ :=
    exists_mem_ambiguityBall_eq_wassSingleSup hkd hV hPhat_a upsilon heps
  have hmem_set : Q_a ∈ {Q_a | IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧
      wassersteinDiv Q_a Phat_a ≤ eps_a} := ⟨hprob, hmem, hwass⟩
  let M : ℝ :=
    if 0 ≤ upsilon then
      upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ +
        Real.sqrt eps_a) ^ 2
    else if eps_a ≤ ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ then
      upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ -
        Real.sqrt eps_a) ^ 2
    else 0
  have hbdd : BddAbove ((fun Q_a : Measure (EuclideanSpace ℝ (Fin d)) ↦
      upsilon * ∫ x, reconstructionError V x ∂Q_a) ''
        {Q_a | IsProbabilityMeasure Q_a ∧ MemLp id 2 Q_a ∧
          wassersteinDiv Q_a Phat_a ≤ eps_a}) := by
    refine ⟨M, ?_⟩
    rintro y ⟨Q, hQ, rfl⟩
    exact wassSingleSup_upper hV hPhat_a upsilon heps hQ
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨Q_a, hmem_set, rfl⟩⟩ ?_
    rintro y ⟨Q, hQ, rfl⟩
    exact wassSingleSup_upper hV hPhat_a upsilon heps hQ
  · rw [← hint]
    exact le_csSup hbdd ⟨Q_a, hmem_set, rfl⟩

/-- Case 1 of `prop:Wass-refor`: `0 ≤ υ`. -/
theorem wassSingleSup_eq_of_nonneg {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) {upsilon eps_a : ℝ} (hups : 0 ≤ upsilon) (heps : 0 ≤ eps_a) :
    wassSingleSup Phat_a upsilon eps_a V =
      upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ +
        Real.sqrt eps_a) ^ 2 := by
  rw [wassSingleSup_eq hkd hV hPhat_a upsilon heps, ite_eq_left_iff.mpr fun h ↦ (h hups).elim]

/-- Case 2 of `prop:Wass-refor`: `υ < 0` and `ε_a ≤ ⟨I_d - V Vᵀ, M_a⟩`. -/
theorem wassSingleSup_eq_of_neg_ge {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) {upsilon eps_a : ℝ} (hups : upsilon < 0) (heps : 0 ≤ eps_a)
    (hle : eps_a ≤ ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫) :
    wassSingleSup Phat_a upsilon eps_a V =
      upsilon * (Real.sqrt ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ -
        Real.sqrt eps_a) ^ 2 := by
  rw [wassSingleSup_eq hkd hV hPhat_a upsilon heps,
    ite_eq_right_iff.mpr fun h ↦ absurd hups (not_lt.mpr h),
    ite_eq_left_iff.mpr fun h ↦ (h hle).elim]

/-- Case 3 of `prop:Wass-refor`: `υ < 0` and `⟨I_d - V Vᵀ, M_a⟩ < ε_a`. -/
theorem wassSingleSup_eq_of_neg_lt {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    {Phat_a : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Phat_a]
    (hPhat_a : MemLp id 2 Phat_a) {upsilon eps_a : ℝ} (hups : upsilon < 0) (heps : 0 ≤ eps_a)
    (hlt : ⟪complProj V, ProbabilityTheory.secondMomentMatrix Phat_a id⟫ < eps_a) :
    wassSingleSup Phat_a upsilon eps_a V = 0 := by
  rw [wassSingleSup_eq hkd hV hPhat_a upsilon heps,
    ite_eq_right_iff.mpr fun h ↦ absurd hups (not_lt.mpr h),
    ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]

end SingleSubgroup

/-! ### 2. Binary DRO reformulation (`thm:Wass-refor`) -/

section BinaryReformulation

/-- Scalar parameter `κ_a = (p_a + λ) ε_a + (p_{1-a} - λ) ε_{1-a}` in `eq:fair3`. -/
@[expose] def reparamKappa (p eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) : ℝ :=
  (p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a)

/-- Definitional expansion of `reparamKappa`. -/
theorem reparamKappa_def (p eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) :
    reparamKappa p eps lam a = (p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a) := rfl

/-- Evaluation lemma for `reparamKappa`. -/
@[simp, grind =]
theorem reparamKappa_apply (p eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) :
    reparamKappa p eps lam a = (p a + lam) * eps a + (p (1 - a) - lam) * eps (1 - a) := rfl

/-- Scalar parameter `θ_a = 2 |p_a + λ| √ε_a` in `eq:fair3`. -/
@[expose] def reparamTheta (p eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) : ℝ :=
  2 * |p a + lam| * Real.sqrt (eps a)

/-- Definitional expansion of `reparamTheta`. -/
theorem reparamTheta_def (p eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) :
    reparamTheta p eps lam a = 2 * |p a + lam| * Real.sqrt (eps a) := rfl

/-- Evaluation lemma for `reparamTheta`. -/
@[simp, grind =]
theorem reparamTheta_apply (p eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) :
    reparamTheta p eps lam a = 2 * |p a + lam| * Real.sqrt (eps a) := rfl

/-- Scalar parameter `ϑ_b = 2 |p_b - λ| √ε_b` in `eq:fair3`. -/
@[expose] def reparamVartheta (p eps : Fin 2 → ℝ) (lam : ℝ) (b : Fin 2) : ℝ :=
  2 * |p b - lam| * Real.sqrt (eps b)

/-- Definitional expansion of `reparamVartheta`. -/
theorem reparamVartheta_def (p eps : Fin 2 → ℝ) (lam : ℝ) (b : Fin 2) :
    reparamVartheta p eps lam b = 2 * |p b - lam| * Real.sqrt (eps b) := rfl

/-- Evaluation lemma for `reparamVartheta`. -/
@[simp, grind =]
theorem reparamVartheta_apply (p eps : Fin 2 → ℝ) (lam : ℝ) (b : Fin 2) :
    reparamVartheta p eps lam b = 2 * |p b - lam| * Real.sqrt (eps b) := rfl

/-- Cost matrix `C_a = (p_a + λ) M_a + (p_{1-a} - λ) M_{1-a}` in `eq:fair3`. -/
@[expose] def reparamCostMatrix {d : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (lam : ℝ) (a : Fin 2) : Matrix (Fin d) (Fin d) ℝ :=
  (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a)

/-- Definitional expansion of `reparamCostMatrix`. -/
theorem reparamCostMatrix_def {d : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (lam : ℝ) (a : Fin 2) :
    reparamCostMatrix p M lam a = (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a) := rfl

/-- Evaluation lemma for `reparamCostMatrix`. -/
@[simp, grind =]
theorem reparamCostMatrix_apply {d : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (lam : ℝ) (a : Fin 2) :
    reparamCostMatrix p M lam a = (p a + lam) • M a + (p (1 - a) - lam) • M (1 - a) := rfl

/-- Branch objective `J_a(V)` in `eq:fair2`. -/
@[expose] def reparamSubObj {d k : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  reparamKappa p eps lam a +
    reparamTheta p eps lam a * Real.sqrt ⟪complProj V, M a⟫ +
    reparamVartheta p eps lam (1 - a) * Real.sqrt ⟪complProj V, M (1 - a)⟫ +
    ⟪complProj V, reparamCostMatrix p M lam a⟫

/-- Definitional expansion of `reparamSubObj`. -/
theorem reparamSubObj_def {d k : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) (V : Matrix (Fin d) (Fin k) ℝ) :
    reparamSubObj p M eps lam a V =
      reparamKappa p eps lam a +
        reparamTheta p eps lam a * Real.sqrt ⟪complProj V, M a⟫ +
        reparamVartheta p eps lam (1 - a) * Real.sqrt ⟪complProj V, M (1 - a)⟫ +
        ⟪complProj V, reparamCostMatrix p M lam a⟫ := rfl

/-- Evaluation lemma for `reparamSubObj`. -/
@[simp, grind =]
theorem reparamSubObj_apply {d k : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (a : Fin 2) (V : Matrix (Fin d) (Fin k) ℝ) :
    reparamSubObj p M eps lam a V =
      reparamKappa p eps lam a +
        reparamTheta p eps lam a * Real.sqrt ⟪complProj V, M a⟫ +
        reparamVartheta p eps lam (1 - a) * Real.sqrt ⟪complProj V, M (1 - a)⟫ +
        ⟪complProj V, reparamCostMatrix p M lam a⟫ := rfl

/-- Reformulated binary DRO objective `max (J_0 V) (J_1 V)` in `eq:fair1`. -/
@[expose] def reparamObj {d k : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  max (reparamSubObj p M eps lam 0 V) (reparamSubObj p M eps lam 1 V)

/-- Definitional expansion of `reparamObj`. -/
theorem reparamObj_def {d k : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    reparamObj p M eps lam V =
      max (reparamSubObj p M eps lam 0 V) (reparamSubObj p M eps lam 1 V) := rfl

/-- Evaluation lemma for `reparamObj`. -/
@[simp, grind =]
theorem reparamObj_apply {d k : ℕ} (p : Fin 2 → ℝ) (M : Fin 2 → Matrix (Fin d) (Fin d) ℝ)
    (eps : Fin 2 → ℝ) (lam : ℝ) (V : Matrix (Fin d) (Fin k) ℝ) :
    reparamObj p M eps lam V =
      max (reparamSubObj p M eps lam 0 V) (reparamSubObj p M eps lam 1 V) := rfl

/-- The raw second-moment matrix `secondMomentMatrix μ id` is Hermitian (`IsSymm`). -/
theorem secondMomentMatrix_isHermitian {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (ProbabilityTheory.secondMomentMatrix μ id).IsHermitian :=
  ProbabilityTheory.isHermitian_secondMomentMatrix μ id

private lemma sum_bottom_eigenvalues₀_le_inner_complProj {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∑ j : Fin (d - k),
        (secondMomentMatrix_isHermitian μ).eigenvalues₀
          ⟨k + j, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩ ≤
      ⟪complProj V, ProbabilityTheory.secondMomentMatrix μ id⟫ := by
  let M := ProbabilityTheory.secondMomentMatrix μ id
  let hM := secondMomentMatrix_isHermitian μ
  have hk : k ≤ Fintype.card (Fin d) := by simp; omega
  have hky : (Vᵀ * M * V).trace ≤ ∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i) :=
    hM.trace_transpose_mul_le_sum_eigenvalues₀ hk hV
  have htr : M.trace =
      (∑ i : Fin k, hM.eigenvalues₀ (Fin.castLE hk i)) +
        ∑ j : Fin (d - k), hM.eigenvalues₀
          ⟨k + j, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩ := by
    rw [hM.trace_eq_sum_eigenvalues]
    let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    rw [← e₁.sum_comp]
    have hcongr : ∀ i : Fin (Fintype.card (Fin d)),
        (hM.eigenvalues (e₁ i) : ℝ) = hM.eigenvalues₀ i :=
      fun i ↦ hM.eigenvalues_apply_equivOfCardEq i
    simp_rw [hcongr]
    let e₂ : Fin k ⊕ Fin (d - k) ≃ Fin (Fintype.card (Fin d)) :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by simp; omega⟩)
          (fun j ↦ ⟨k + j.1, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩)
        invFun := fun i ↦ if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else
          Sum.inr ⟨i.1 - k, by have := i.2; simp at this; omega⟩
        left_inv := fun x ↦ by
          rcases x with i | j
          · simp
          · have hnot : ¬ (k + j.1 < k) := by omega
            simp [hnot]
        right_inv := fun i ↦ by
          by_cases h : i.1 < k
          · simp [h]
          · have hsub : k + (i.1 - k) = i.1 := by omega
            simp [h, hsub] }
    rw [← e₂.sum_comp, Fintype.sum_sum_type]
    rfl
  have hinner : ⟪complProj V, M⟫ = M.trace - (Vᵀ * M * V).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, complProj_transpose, complProj_apply,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc V Vᵀ M,
      Matrix.trace_mul_comm V (Vᵀ * M)]
  linarith

private lemma sum_subgroupProb_eq_one {d : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Phat : Measure (EuclideanSpace ℝ (Fin d) × α))
    [IsProbabilityMeasure Phat] (hp : ∀ a : α, 0 < subgroupProb Phat a) :
    ∑ a : α, subgroupProb Phat a = 1 := by
  have h := integral_fst_eq_sum_subgroupProb_condDist Phat (f := fun _ ↦ (1 : ℝ))
    (integrable_const 1)
  have hprob : ∀ a : α, ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂(condDist Phat a) = 1 := by
    intro a
    have _ := isProbabilityMeasure_condDist Phat a (hp a)
    simp
  simp only [integral_const, probReal_univ, one_smul, hprob, mul_one] at h
  exact h.symm

private lemma sSup_sup'_ambiguitySet {d k : ℕ} {α ι : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype ι] (hι : (Finset.univ : Finset ι).Nonempty)
    (hkd : k < d) (Phat : Measure (EuclideanSpace ℝ (Fin d) × α)) [IsProbabilityMeasure Phat]
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × α → EuclideanSpace ℝ (Fin d)) 2 Phat)
    (hp : ∀ a : α, 0 < subgroupProb Phat a) {eps : α → ℝ} (heps : ∀ a : α, 0 ≤ eps a)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (w : ι → α → ℝ) :
    sSup ((fun Q : Measure (EuclideanSpace ℝ (Fin d) × α) ↦
      Finset.univ.sup' hι fun i ↦ ∑ b : α, w i b * condExpectedLoss Q V b) ''
        ambiguitySet Phat eps) =
      Finset.univ.sup' hι fun i ↦
        ∑ b : α, wassSingleSup (condDist Phat b) (w i b) (eps b) V := by
  classical
  have hprob_cond : ∀ b : α, IsProbabilityMeasure (condDist Phat b) :=
    fun b ↦ isProbabilityMeasure_condDist Phat b (hp b)
  have hmem_cond : ∀ b : α, MemLp id 2 (condDist Phat b) :=
    fun b ↦ memLp_two_condDist hPhat b (hp b)
  have h_le : ∀ Q ∈ ambiguitySet Phat eps,
      (Finset.univ.sup' hι fun i ↦ ∑ b : α, w i b * condExpectedLoss Q V b) ≤
        Finset.univ.sup' hι fun i ↦
          ∑ b : α, wassSingleSup (condDist Phat b) (w i b) (eps b) V := by
    intro Q hQ
    rcases exists_jointMeasure_of_mem_ambiguitySet hp hQ with ⟨Qsub, rfl, hQsub, hQwass⟩
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    refine le_trans (Finset.sum_le_sum fun b _ ↦ ?_)
      (Finset.le_sup' (fun j : ι ↦ ∑ c : α, wassSingleSup (condDist Phat c) (w j c) (eps c) V)
        (Finset.mem_univ i))
    rw [condExpectedLoss_jointMeasure (hp b) (hQsub b).1 V]
    have hmem_b : Qsub b ∈ {Q_b | IsProbabilityMeasure Q_b ∧ MemLp id 2 Q_b ∧
        wassersteinDiv Q_b (condDist Phat b) ≤ eps b} :=
      ⟨(hQsub b).1, (hQsub b).2, hQwass b⟩
    have _ := hprob_cond b
    rw [wassSingleSup_eq hkd hV (hmem_cond b) (w i b) (heps b)]
    exact wassSingleSup_upper hV (hmem_cond b) (w i b) (heps b) hmem_b
  have h_att : ∀ i : ι, ∃ Q ∈ ambiguitySet Phat eps,
      ∑ b : α, wassSingleSup (condDist Phat b) (w i b) (eps b) V ≤
        Finset.univ.sup' hι fun j ↦ ∑ b : α, w j b * condExpectedLoss Q V b := by
    intro i
    have hex : ∀ b : α, ∃ Q_b : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure Q_b ∧ MemLp id 2 Q_b ∧
        wassersteinDiv Q_b (condDist Phat b) ≤ eps b ∧
        w i b * ∫ x, reconstructionError V x ∂Q_b =
          wassSingleSup (condDist Phat b) (w i b) (eps b) V := by
      intro b
      have _ := hprob_cond b
      obtain ⟨Q_b, h1, h2, h3, h4⟩ :=
        exists_mem_ambiguityBall_eq_wassSingleSup hkd hV (hmem_cond b) (w i b) (heps b)
      refine ⟨Q_b, h1, h2, h3, h4.trans ?_⟩
      exact (wassSingleSup_eq hkd hV (hmem_cond b) (w i b) (heps b)).symm
    choose Qsub hQprob hQmem hQwass hQval using hex
    let Q := jointMeasure (subgroupProb Phat) Qsub
    have hQ_mem : Q ∈ ambiguitySet Phat eps := by
      refine ⟨isProbabilityMeasure_jointMeasure (subgroupProb_nonneg Phat)
          (sum_subgroupProb_eq_one Phat hp) hQprob, Qsub, fun b ↦ ⟨hQprob b, hQmem b⟩, ?_, hQwass⟩
      intro S hS b
      exact jointMeasure_prod_singleton (subgroupProb Phat) Qsub hS b
    refine ⟨Q, hQ_mem, ?_⟩
    have heq : ∑ b : α, wassSingleSup (condDist Phat b) (w i b) (eps b) V =
        ∑ b : α, w i b * condExpectedLoss Q V b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [condExpectedLoss_jointMeasure (hp b) (hQprob b) V, hQval b]
    rw [heq]
    exact Finset.le_sup' (fun j : ι ↦ ∑ b : α, w j b * condExpectedLoss Q V b) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hι
    (fun i ↦ ∑ b : α, wassSingleSup (condDist Phat b) (w i b) (eps b) V)
  obtain ⟨Q₀, hQ₀_mem, hQ₀_le⟩ := h_att i₀
  have hbdd : BddAbove ((fun Q : Measure (EuclideanSpace ℝ (Fin d) × α) ↦
      Finset.univ.sup' hι fun i ↦ ∑ b : α, w i b * condExpectedLoss Q V b) ''
        ambiguitySet Phat eps) := by
    refine ⟨Finset.univ.sup' hι fun i ↦
        ∑ b : α, wassSingleSup (condDist Phat b) (w i b) (eps b) V, ?_⟩
    rintro y ⟨Q, hQ, rfl⟩
    exact h_le Q hQ
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨Q₀, hQ₀_mem, rfl⟩⟩ ?_
    rintro y ⟨Q, hQ, rfl⟩
    exact h_le Q hQ
  · rw [hi₀]
    exact hQ₀_le.trans (le_csSup hbdd ⟨Q₀, hQ₀_mem, rfl⟩)

private lemma binary_branch_simplification {d k : ℕ} (hkd : k < d)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × Fin 2))
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2
      Phat)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Phat a)
    {eps : Fin 2 → ℝ} (heps : ∀ a : Fin 2, 0 ≤ eps a)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : ∀ a : Fin 2, lam ≤ subgroupProb Phat a ∨
      eps a ≤ ∑ j : Fin (d - k),
        (secondMomentMatrix_isHermitian (condDist Phat a)).eigenvalues₀
          ⟨k + j, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩)
    (a : Fin 2) :
    wassSingleSup (condDist Phat a) (subgroupProb Phat a + lam) (eps a) V +
      wassSingleSup (condDist Phat (1 - a)) (subgroupProb Phat (1 - a) - lam) (eps (1 - a)) V =
      reparamSubObj (subgroupProb Phat)
        (fun b ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat b) id) eps lam a V := by
  let p := subgroupProb Phat
  let M : Fin 2 → Matrix (Fin d) (Fin d) ℝ :=
    fun b ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat b) id
  have hprob : ∀ b : Fin 2, IsProbabilityMeasure (condDist Phat b) :=
    fun b ↦ isProbabilityMeasure_condDist Phat b (hp b)
  have hmem : ∀ b : Fin 2, MemLp id 2 (condDist Phat b) :=
    fun b ↦ memLp_two_condDist hPhat b (hp b)
  have _ := hprob a
  have _ := hprob (1 - a)
  have hpos_a : 0 ≤ p a + lam := by linarith [hp a, hlam]
  have hw1 : wassSingleSup (condDist Phat a) (p a + lam) (eps a) V =
      (p a + lam) * eps a + 2 * |p a + lam| * Real.sqrt (eps a) * Real.sqrt ⟪complProj V, M a⟫ +
        (p a + lam) * ⟪complProj V, M a⟫ := by
    rw [wassSingleSup_eq_of_nonneg hkd hV (hmem a) hpos_a (heps a), add_sq,
      Real.sq_sqrt (inner_complProj_secondMoment_nonneg hV (hmem a)), Real.sq_sqrt (heps a),
      abs_of_nonneg hpos_a]
    ring
  have hw2 : wassSingleSup (condDist Phat (1 - a)) (p (1 - a) - lam) (eps (1 - a)) V =
      (p (1 - a) - lam) * eps (1 - a) +
        2 * |p (1 - a) - lam| * Real.sqrt (eps (1 - a)) * Real.sqrt ⟪complProj V, M (1 - a)⟫ +
        (p (1 - a) - lam) * ⟪complProj V, M (1 - a)⟫ := by
    by_cases hle : 0 ≤ p (1 - a) - lam
    · rw [wassSingleSup_eq_of_nonneg hkd hV (hmem (1 - a)) hle (heps (1 - a)), add_sq,
        Real.sq_sqrt (inner_complProj_secondMoment_nonneg hV (hmem (1 - a))),
        Real.sq_sqrt (heps (1 - a)), abs_of_nonneg hle]
      ring
    · have hlt : p (1 - a) - lam < 0 := not_le.mp hle
      have heig : eps (1 - a) ≤ ⟪complProj V, M (1 - a)⟫ := by
        rcases hcond (1 - a) with hlam_le | heig_le
        · exact absurd (sub_nonneg.mpr hlam_le) hle
        · exact heig_le.trans
            (sum_bottom_eigenvalues₀_le_inner_complProj hkd hV (condDist Phat (1 - a)))
      rw [wassSingleSup_eq_of_neg_ge hkd hV (hmem (1 - a)) hlt (heps (1 - a)) heig, sub_sq,
        Real.sq_sqrt (inner_complProj_secondMoment_nonneg hV (hmem (1 - a))),
        Real.sq_sqrt (heps (1 - a)), abs_of_neg hlt]
      ring
  have hinner_smul : ∀ (r : ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      ⟪complProj V, r • B⟫ = r * ⟪complProj V, B⟫ := fun r B ↦ by
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
  rw [hw1, hw2, reparamSubObj_apply, reparamKappa_apply, reparamTheta_apply, reparamVartheta_apply,
    reparamCostMatrix_apply, inner_add_right, hinner_smul, hinner_smul]
  ring

private lemma sup'_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- **Binary DRO reformulation** (`thm:Wass-refor`, `iclr2022_conference.tex:204-227`): under the
marginal probability bound `λ ≤ p_a` or eigenvalue tail bound `ε_a ≤ ∑_{j=1}^{d-k} σ_j(M_a)`,
the infinite-dimensional Bures–Wasserstein inner supremum `droInnerVal Phat eps lam V` equals
the finite-dimensional two-branch maximum `reparamObj`. -/
theorem wassReformulation_eq {d k : ℕ} (hkd : k < d)
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × Fin 2)) [IsProbabilityMeasure Phat]
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × Fin 2 → EuclideanSpace ℝ (Fin d)) 2
      Phat)
    (hp : ∀ a : Fin 2, 0 < subgroupProb Phat a)
    {eps : Fin 2 → ℝ} (heps : ∀ a : Fin 2, 0 ≤ eps a)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : ∀ a : Fin 2, lam ≤ subgroupProb Phat a ∨
      eps a ≤ ∑ j : Fin (d - k),
        (secondMomentMatrix_isHermitian (condDist Phat a)).eigenvalues₀
          ⟨k + j, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    droInnerVal Phat eps lam V =
      reparamObj (subgroupProb Phat)
        (fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id) eps lam V := by
  let p := subgroupProb Phat
  let w : Fin 2 → Fin 2 → ℝ := fun a b ↦ if b = a then p a + lam else p (1 - a) - lam
  have hobj_congr : ∀ Q ∈ ambiguitySet Phat eps,
      fairPCAObj Q lam V = Finset.univ.sup' Finset.univ_nonempty
        (fun a : Fin 2 ↦ ∑ b : Fin 2, w a b * condExpectedLoss Q V b) := by
    intro Q hQ
    rcases exists_jointMeasure_of_mem_ambiguitySet hp hQ with ⟨Qsub, rfl, hQsub, _⟩
    have hce0 : condExpectedLoss (jointMeasure p Qsub) V 0 =
        ∫ x, reconstructionError V x ∂(Qsub 0) :=
      condExpectedLoss_jointMeasure (hp 0) (hQsub 0).1 V
    have hce1 : condExpectedLoss (jointMeasure p Qsub) V 1 =
        ∫ x, reconstructionError V x ∂(Qsub 1) :=
      condExpectedLoss_jointMeasure (hp 1) (hQsub 1).1 V
    set E₀ := ∫ x, reconstructionError V x ∂(Qsub 0)
    set E₁ := ∫ x, reconstructionError V x ∂(Qsub 1)
    rw [fairPCAObj_jointMeasure hp hQsub lam V, sup'_univ_fin_two]
    change p 0 * E₀ + p 1 * E₁ + lam * |E₀ - E₁| =
      max (∑ b : Fin 2, w 0 b * condExpectedLoss (jointMeasure p Qsub) V b)
          (∑ b : Fin 2, w 1 b * condExpectedLoss (jointMeasure p Qsub) V b)
    simp_rw [Fin.sum_univ_two, hce0, hce1]
    simp only [w, ite_true]
    norm_num [Fin.reduceEq]
    rw [abs_eq_max_neg, neg_sub, mul_max_of_nonneg _ _ hlam]
    rcases le_total (lam * (E₀ - E₁)) (lam * (E₁ - E₀)) with hle | hle
    · rw [max_eq_right hle, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left hle, max_eq_left (by linarith)]
      ring
  have himg : ((fun Q ↦ fairPCAObj Q lam V) '' ambiguitySet Phat eps) =
      ((fun Q ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a : Fin 2 ↦ ∑ b : Fin 2, w a b * condExpectedLoss Q V b)) ''
        ambiguitySet Phat eps) := by
    ext y
    constructor <;> rintro ⟨Q, hQ, rfl⟩
    · exact ⟨Q, hQ, (hobj_congr Q hQ).symm⟩
    · exact ⟨Q, hQ, hobj_congr Q hQ⟩
  rw [droInnerVal_def, himg,
    sSup_sup'_ambiguitySet Finset.univ_nonempty hkd Phat hPhat hp heps hV w,
    sup'_univ_fin_two, reparamObj_apply]
  have h0 : (∑ b : Fin 2, wassSingleSup (condDist Phat b) (w 0 b) (eps b) V) =
      reparamSubObj p (fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id)
        eps lam 0 V := by
    rw [Fin.sum_univ_two]
    have hw00 : w 0 0 = p 0 + lam := by simp [w]
    have hw01 : w 0 1 = p (1 - 0) - lam := by simp [w]
    rw [hw00, hw01]
    exact binary_branch_simplification hkd hV Phat hPhat hp heps hlam hcond 0
  have h1 : (∑ b : Fin 2, wassSingleSup (condDist Phat b) (w 1 b) (eps b) V) =
      reparamSubObj p (fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id)
        eps lam 1 V := by
    rw [Fin.sum_univ_two]
    have hw10 : w 1 0 = p (1 - 1) - lam := by simp [w]
    have hw11 : w 1 1 = p 1 + lam := by simp [w]
    rw [hw10, hw11, add_comm]
    exact binary_branch_simplification hkd hV Phat hPhat hp heps hlam hcond 1
  rw [h0, h1]

end BinaryReformulation

/-! ### 3. Non-binary generalized DRO reformulation (`thm:refor-gen`) -/

section GeneralizedReformulation

/-- Coefficient `c_{a, a', b}` in Theorem `thm:refor-gen` (`iclr2022_conference.tex:687-693`). -/
@[expose] def genReparamCoeff {α : Type*} [DecidableEq α] (p : α → ℝ) (lam : ℝ) (a a' b : α) : ℝ :=
  if b = a then p a + lam else if b = a' then |p a' - lam| else p b

/-- Definitional expansion of `genReparamCoeff`. -/
theorem genReparamCoeff_def {α : Type*} [DecidableEq α] (p : α → ℝ) (lam : ℝ) (a a' b : α) :
    genReparamCoeff p lam a a' b =
      if b = a then p a + lam else if b = a' then |p a' - lam| else p b := rfl

/-- Evaluation lemma for `genReparamCoeff`. -/
@[simp, grind =]
theorem genReparamCoeff_apply {α : Type*} [DecidableEq α] (p : α → ℝ) (lam : ℝ) (a a' b : α) :
    genReparamCoeff p lam a a' b =
      if b = a then p a + lam else if b = a' then |p a' - lam| else p b := rfl

/-- Repaired non-binary generalized DRO reformulated objective (`thm:refor-gen`, restoring the
$V$-dependent baseline sum `∑ b, p b * (⟪complProj V, M b⟫ + eps b)` from line 704). -/
@[expose] def genReparamObj {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (M : α → Matrix (Fin d) (Fin d) ℝ) (eps : α → ℝ) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup ((fun q : α × α ↦
    (∑ b : α, p b * (⟪complProj V, M b⟫ + eps b)) +
    (∑ b : α, 2 * genReparamCoeff p lam q.1 q.2 b *
      Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
    lam * ⟪complProj V, M q.1 - M q.2⟫ + lam * (eps q.1 - eps q.2)) ''
      {q : α × α | q.1 ≠ q.2})

/-- Definitional expansion of `genReparamObj`. -/
theorem genReparamObj_def {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (M : α → Matrix (Fin d) (Fin d) ℝ) (eps : α → ℝ) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    genReparamObj p M eps lam V =
      sSup ((fun q : α × α ↦
        (∑ b : α, p b * (⟪complProj V, M b⟫ + eps b)) +
        (∑ b : α, 2 * genReparamCoeff p lam q.1 q.2 b *
          Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
        lam * ⟪complProj V, M q.1 - M q.2⟫ + lam * (eps q.1 - eps q.2)) ''
          {q : α × α | q.1 ≠ q.2}) := rfl

/-- Evaluation lemma for `genReparamObj`. -/
@[simp, grind =]
theorem genReparamObj_apply {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (M : α → Matrix (Fin d) (Fin d) ℝ) (eps : α → ℝ) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    genReparamObj p M eps lam V =
      sSup ((fun q : α × α ↦
        (∑ b : α, p b * (⟪complProj V, M b⟫ + eps b)) +
        (∑ b : α, 2 * genReparamCoeff p lam q.1 q.2 b *
          Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
        lam * ⟪complProj V, M q.1 - M q.2⟫ + lam * (eps q.1 - eps q.2)) ''
          {q : α × α | q.1 ≠ q.2}) := rfl

/-- Literal objective written in the unnumbered display of Theorem 7.2
(`iclr2022_conference.tex:683`, omitting the $V$-dependent baseline sum
`∑ b, p b * (⟪complProj V, M b⟫ + eps b)`). -/
@[expose] def genPaperEq14Obj {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (M : α → Matrix (Fin d) (Fin d) ℝ) (eps : α → ℝ) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup ((fun q : α × α ↦
    (∑ b : α, 2 * genReparamCoeff p lam q.1 q.2 b *
      Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
    lam * ⟪complProj V, M q.1 - M q.2⟫ + lam * (eps q.1 - eps q.2)) ''
      {q : α × α | q.1 ≠ q.2})

/-- Definitional expansion of `genPaperEq14Obj`. -/
theorem genPaperEq14Obj_def {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (M : α → Matrix (Fin d) (Fin d) ℝ) (eps : α → ℝ) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    genPaperEq14Obj p M eps lam V =
      sSup ((fun q : α × α ↦
        (∑ b : α, 2 * genReparamCoeff p lam q.1 q.2 b *
          Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
        lam * ⟪complProj V, M q.1 - M q.2⟫ + lam * (eps q.1 - eps q.2)) ''
          {q : α × α | q.1 ≠ q.2}) := rfl

/-- Evaluation lemma for `genPaperEq14Obj`. -/
@[simp, grind =]
theorem genPaperEq14Obj_apply {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (M : α → Matrix (Fin d) (Fin d) ℝ) (eps : α → ℝ) (lam : ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) :
    genPaperEq14Obj p M eps lam V =
      sSup ((fun q : α × α ↦
        (∑ b : α, 2 * genReparamCoeff p lam q.1 q.2 b *
          Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
        lam * ⟪complProj V, M q.1 - M q.2⟫ + lam * (eps q.1 - eps q.2)) ''
          {q : α × α | q.1 ≠ q.2}) := rfl

private lemma sSup_image_offDiag_eq_sup' {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (f : α × α → ℝ) :
    let T := Finset.univ.filter (fun q : α × α ↦ q.1 ≠ q.2)
    have hT : T.Nonempty := by
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, a', haa'⟩ := exists_pair_ne α
      exact ⟨(a, a'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, haa'⟩⟩
    sSup (f '' {q : α × α | q.1 ≠ q.2}) = T.sup' hT f := by
  intro T hT
  have hset : {q : α × α | q.1 ≠ q.2} = (T : Set (α × α)) := by
    ext q
    simp [T]
  rw [hset, ← Finset.sup'_eq_csSup_image T hT f]

private lemma gen_branch_simplification {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hkd : k < d) {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k))
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α))
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × α → EuclideanSpace ℝ (Fin d)) 2 Phat)
    (hp : ∀ a : α, 0 < subgroupProb Phat a)
    {eps : α → ℝ} (heps : ∀ a : α, 0 ≤ eps a)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : ∀ a : α, lam ≤ subgroupProb Phat a ∨
      eps a ≤ ∑ j : Fin (d - k),
        (secondMomentMatrix_isHermitian (condDist Phat a)).eigenvalues₀
          ⟨k + j, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩)
    {a a' : α} (haa' : a ≠ a') :
    let p := subgroupProb Phat
    let M : α → Matrix (Fin d) (Fin d) ℝ :=
      fun b ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat b) id
    let w : α → ℝ := fun b ↦ if b = a then p a + lam else if b = a' then p a' - lam else p b
    (∑ b : α, wassSingleSup (condDist Phat b) (w b) (eps b) V) =
      (∑ b : α, p b * (⟪complProj V, M b⟫ + eps b)) +
      (∑ b : α, 2 * genReparamCoeff p lam a a' b *
        Real.sqrt (eps b * ⟪complProj V, M b⟫)) +
      lam * ⟪complProj V, M a - M a'⟫ + lam * (eps a - eps a') := by
  intro p M w
  have hprob : ∀ b : α, IsProbabilityMeasure (condDist Phat b) :=
    fun b ↦ isProbabilityMeasure_condDist Phat b (hp b)
  have hmem : ∀ b : α, MemLp id 2 (condDist Phat b) :=
    fun b ↦ memLp_two_condDist hPhat b (hp b)
  have hterm : ∀ b : α,
      wassSingleSup (condDist Phat b) (w b) (eps b) V =
        p b * (⟪complProj V, M b⟫ + eps b) +
        2 * genReparamCoeff p lam a a' b * Real.sqrt (eps b * ⟪complProj V, M b⟫) +
        (if b = a then lam * (⟪complProj V, M a⟫ + eps a) else 0) -
        (if b = a' then lam * (⟪complProj V, M a'⟫ + eps a') else 0) := by
    intro b
    have _ := hprob b
    have hs_nn : 0 ≤ ⟪complProj V, M b⟫ := inner_complProj_secondMoment_nonneg hV (hmem b)
    have hsqrt_mul : Real.sqrt (eps b) * Real.sqrt ⟪complProj V, M b⟫ =
        Real.sqrt (eps b * ⟪complProj V, M b⟫) := (Real.sqrt_mul (heps b) _).symm
    by_cases hba : b = a
    · subst hba
      have hpos : 0 ≤ p b + lam := by linarith [hp b, hlam]
      simp only [w, genReparamCoeff_apply, ite_true, haa', ite_false, sub_zero]
      rw [wassSingleSup_eq_of_nonneg hkd hV (hmem b) hpos (heps b), add_sq,
        Real.sq_sqrt hs_nn, Real.sq_sqrt (heps b), ← hsqrt_mul]
      ring
    · by_cases hba' : b = a'
      · subst hba'
        simp only [w, genReparamCoeff_apply, hba, ite_false, ite_true]
        have hval : wassSingleSup (condDist Phat b) (p b - lam) (eps b) V =
            (p b - lam) * (⟪complProj V, M b⟫ + eps b) +
              2 * |p b - lam| * Real.sqrt (eps b * ⟪complProj V, M b⟫) := by
          by_cases hle : 0 ≤ p b - lam
          · rw [wassSingleSup_eq_of_nonneg hkd hV (hmem b) hle (heps b), add_sq,
              Real.sq_sqrt hs_nn, Real.sq_sqrt (heps b), abs_of_nonneg hle, ← hsqrt_mul]
            ring
          · have hlt : p b - lam < 0 := not_le.mp hle
            have heig : eps b ≤ ⟪complProj V, M b⟫ := by
              rcases hcond b with hlam_le | heig_le
              · exact absurd (sub_nonneg.mpr hlam_le) hle
              · exact heig_le.trans
                  (sum_bottom_eigenvalues₀_le_inner_complProj hkd hV (condDist Phat b))
            rw [wassSingleSup_eq_of_neg_ge hkd hV (hmem b) hlt (heps b) heig, sub_sq,
              Real.sq_sqrt hs_nn, Real.sq_sqrt (heps b), abs_of_neg hlt, ← hsqrt_mul]
            ring
        rw [hval]
        ring
      · have hpos : 0 ≤ p b := (hp b).le
        simp only [w, genReparamCoeff_apply, hba, hba', ite_false, add_zero, sub_zero]
        rw [wassSingleSup_eq_of_nonneg hkd hV (hmem b) hpos (heps b), add_sq,
          Real.sq_sqrt hs_nn, Real.sq_sqrt (heps b), ← hsqrt_mul]
        ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, inner_sub_right]
  ring

/-- **Repaired non-binary generalized DRO reformulation** (`thm:refor-gen`, Theorem 7.2): restores
the $V$-dependent baseline sum `∑ b, p b * (⟪complProj V, M b⟫ + eps b)` omitted from the
unnumbered display of `arXiv:2202.03071v1`. -/
theorem genReformulation_eq {d k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hcard : 2 ≤ Fintype.card α) (hkd : k < d)
    (Phat : Measure (EuclideanSpace ℝ (Fin d) × α)) [IsProbabilityMeasure Phat]
    (hPhat : MemLp (Prod.fst : EuclideanSpace ℝ (Fin d) × α → EuclideanSpace ℝ (Fin d)) 2 Phat)
    (hp : ∀ a : α, 0 < subgroupProb Phat a)
    {eps : α → ℝ} (heps : ∀ a : α, 0 ≤ eps a)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : ∀ a : α, lam ≤ subgroupProb Phat a ∨
      eps a ≤ ∑ j : Fin (d - k),
        (secondMomentMatrix_isHermitian (condDist Phat a)).eigenvalues₀
          ⟨k + j, by have := j.isLt; simp only [Fintype.card_fin]; omega⟩)
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) :
    let _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    genDroInnerVal Phat eps lam V =
      genReparamObj (subgroupProb Phat)
        (fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id) eps lam V := by
  intro _
  let p := subgroupProb Phat
  let T := Finset.univ.filter (fun q : α × α ↦ q.1 ≠ q.2)
  have hT : T.Nonempty := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, a', haa'⟩ := exists_pair_ne α
    exact ⟨(a, a'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, haa'⟩⟩
  have hT_ne : (Finset.univ : Finset T).Nonempty := by
    rcases hT with ⟨q₀, hq₀⟩
    exact ⟨⟨q₀, hq₀⟩, Finset.mem_univ _⟩
  let w : T → α → ℝ := fun q b ↦
    if b = q.1.1 then p q.1.1 + lam else if b = q.1.2 then p q.1.2 - lam else p b
  have hobj_congr : ∀ Q ∈ ambiguitySet Phat eps,
      (∫ z, reconstructionError V z.1 ∂Q) + lam * genUnfairness V Q =
        Finset.univ.sup' hT_ne (fun q : T ↦ ∑ b : α, w q b * condExpectedLoss Q V b) := by
    intro Q hQ
    rcases exists_jointMeasure_of_mem_ambiguitySet hp hQ with ⟨Qsub, rfl, hQsub, _⟩
    have _ : ∀ b, IsProbabilityMeasure (Qsub b) := fun b ↦ (hQsub b).1
    have hint : ∀ b, Integrable (reconstructionError V) (Qsub b) :=
      fun b ↦ integrable_reconstructionError V (hQsub b).2
    rw [integral_fst_jointMeasure (subgroupProb_nonneg Phat) hint, genUnfairness_def]
    simp_rw [condExpectedLoss_jointMeasure (hp _) (hQsub _).1 V]
    set E : α → ℝ := fun b ↦ ∫ x, reconstructionError V x ∂(Qsub b)
    have hunfair : Finset.univ.sup' Finset.univ_nonempty (fun q : α × α ↦ |E q.1 - E q.2|) =
        Finset.univ.sup' hT_ne (fun q : T ↦ E q.1.1 - E q.1.2) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun ⟨a, a'⟩ _ ↦ ?_
        by_cases haa' : a = a'
        · subst haa'
          rw [sub_self, abs_zero]
          obtain ⟨q₀, hq₀⟩ := hT
          rcases le_total (E q₀.1) (E q₀.2) with hle | hle
          · have hmem : (q₀.2, q₀.1) ∈ T :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq₀).2.symm⟩
            exact (sub_nonneg.mpr hle).trans
              (Finset.le_sup' (fun q : T ↦ E q.1.1 - E q.1.2)
                (Finset.mem_univ ⟨(q₀.2, q₀.1), hmem⟩))
          · exact (sub_nonneg.mpr hle).trans
              (Finset.le_sup' (fun q : T ↦ E q.1.1 - E q.1.2) (Finset.mem_univ ⟨q₀, hq₀⟩))
        · have hmem1 : (a, a') ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haa'⟩
          have hmem2 : (a', a) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm haa'⟩
          rw [abs_eq_max_neg, neg_sub]
          exact max_le
            (Finset.le_sup' (fun q : T ↦ E q.1.1 - E q.1.2) (Finset.mem_univ ⟨(a, a'), hmem1⟩))
            (Finset.le_sup' (fun q : T ↦ E q.1.1 - E q.1.2) (Finset.mem_univ ⟨(a', a), hmem2⟩))
      · refine Finset.sup'_le _ _ fun q _ ↦ ?_
        exact (le_abs_self _).trans
          (Finset.le_sup' (fun x : α × α ↦ |E x.1 - E x.2|) (Finset.mem_univ q.1))
    rw [hunfair]
    have hshift : (∑ b : α, p b * E b) +
        lam * Finset.univ.sup' hT_ne (fun q : T ↦ E q.1.1 - E q.1.2) =
        Finset.univ.sup' hT_ne
          (fun q : T ↦ (∑ b : α, p b * E b) + lam * (E q.1.1 - E q.1.2)) := by
      obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' hT_ne (fun q : T ↦ E q.1.1 - E q.1.2)
      refine le_antisymm ?_ ?_
      · rw [hq₀]
        exact Finset.le_sup'
          (fun q : T ↦ (∑ b : α, p b * E b) + lam * (E q.1.1 - E q.1.2))
          (Finset.mem_univ q₀)
      · refine Finset.sup'_le _ _ fun q _ ↦ ?_
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun q : T ↦ E q.1.1 - E q.1.2)
            (Finset.mem_univ q)) hlam) _
    rw [hshift]
    congr 1
    ext q
    have haa' : q.1.1 ≠ q.1.2 := (Finset.mem_filter.mp q.2).2
    have hsum_w : ∀ b : α, w q b * E b =
        p b * E b + (if b = q.1.1 then lam * E q.1.1 else 0) -
          (if b = q.1.2 then lam * E q.1.2 else 0) := by
      intro b
      by_cases hb1 : b = q.1.1
      · subst hb1
        simp only [w, ite_true, haa', ite_false, sub_zero]
        ring
      · by_cases hb2 : b = q.1.2
        · subst hb2
          simp only [w, hb1, ite_false, ite_true]
          ring
        · simp only [w, hb1, hb2, ite_false, add_zero, sub_zero]
    rw [Finset.sum_congr rfl fun b _ ↦ hsum_w b]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have himg : ((fun Q ↦ (∫ z, reconstructionError V z.1 ∂Q) + lam * genUnfairness V Q) ''
      ambiguitySet Phat eps) =
      ((fun Q ↦ Finset.univ.sup' hT_ne
        (fun q : T ↦ ∑ b : α, w q b * condExpectedLoss Q V b)) ''
        ambiguitySet Phat eps) := by
    ext y
    constructor <;> rintro ⟨Q, hQ, rfl⟩
    · exact ⟨Q, hQ, (hobj_congr Q hQ).symm⟩
    · exact ⟨Q, hQ, hobj_congr Q hQ⟩
  rw [genDroInnerVal_def, himg, sSup_sup'_ambiguitySet hT_ne hkd Phat hPhat hp heps hV w,
    genReparamObj_apply, sSup_image_offDiag_eq_sup' hcard]
  refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) (Finset.sup'_le _ _ fun x hx ↦ ?_)
  · refine le_trans ?_ (Finset.le_sup' _ q.2)
    exact le_of_eq (gen_branch_simplification hkd hV Phat hPhat hp heps hlam hcond
      (Finset.mem_filter.mp q.2).2)
  · refine le_trans ?_ (Finset.le_sup'
      (fun q : T ↦ ∑ b : α, wassSingleSup (condDist Phat b) (w q b) (eps b) V)
      (Finset.mem_univ (⟨x, hx⟩ : T)))
    exact le_of_eq (gen_branch_simplification hkd hV Phat hPhat hp heps hlam hcond
      (Finset.mem_filter.mp hx).2).symm

/-- Explicit `Fin 2` counterexample showing that the literal unnumbered display in Theorem 7.2
(`iclr2022_conference.tex:683`, `genPaperEq14Obj`) differs from `genDroInnerVal` when `λ = 0`
and `ε = 0` because of the omitted $V$-dependent baseline sum. -/
theorem genReformulation_paper_eq_14_counterexample :
    ∃ (Phat : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2))
      (_ : IsProbabilityMeasure Phat)
      (V : Matrix (Fin 2) (Fin 1) ℝ),
      MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2)) 2 Phat ∧
      (∀ a : Fin 2, 0 < subgroupProb Phat a) ∧
      V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      genDroInnerVal Phat (fun _ ↦ 0) 0 V ≠
        genPaperEq14Obj (subgroupProb Phat)
          (fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id)
          (fun _ ↦ 0) 0 V := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let p₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Qsub₀ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Measure.dirac e₁
  let Phat : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2) := jointMeasure p₀ Qsub₀
  have hprob : IsProbabilityMeasure Phat :=
    isProbabilityMeasure_jointMeasure (fun _ ↦ by norm_num) (by simp [p₀])
      (fun _ ↦ inferInstance)
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simp [V, Matrix.mul_apply]
  have hp_pos : ∀ a : Fin 2, 0 < subgroupProb Phat a := fun a ↦ by
    rw [subgroupProb_jointMeasure (by norm_num) inferInstance]
    norm_num [p₀]
  have hcond_eq : ∀ a : Fin 2, condDist Phat a = Measure.dirac e₁ := fun a ↦
    condDist_jointMeasure (by norm_num) inferInstance
  have hmem : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2)) 2
      Phat := by
    have hPhat_eq : Phat =
        (ENNReal.ofReal (1 / 2)) • Measure.dirac (e₁, (0 : Fin 2)) +
          (ENNReal.ofReal (1 / 2)) • Measure.dirac (e₁, (1 : Fin 2)) := by
      have hm0 : (Measure.dirac e₁).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, (0 : Fin 2))) =
          Measure.dirac (e₁, (0 : Fin 2)) := Measure.map_dirac' (by fun_prop) e₁
      have hm1 : (Measure.dirac e₁).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, (1 : Fin 2))) =
          Measure.dirac (e₁, (1 : Fin 2)) := Measure.map_dirac' (by fun_prop) e₁
      rw [show Phat = jointMeasure p₀ Qsub₀ from rfl, jointMeasure_def, Measure.sum_fintype,
        Fin.sum_univ_two]
      simp only [Qsub₀, p₀, hm0, hm1]
    have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) × Fin 2 | ‖z.1‖ ≤ 1} :=
      measurableSet_le continuous_fst.norm.measurable measurable_const
    have h0 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2)) 2
        ((ENNReal.ofReal (1 / 2)) • Measure.dirac (e₁, (0 : Fin 2))) :=
      (MemLp.of_bound continuous_fst.aestronglyMeasurable 1
        ((ae_dirac_iff hmeas).2 (by simp [e₁]))).smul_measure ENNReal.ofReal_ne_top
    have h1 : MemLp (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2)) 2
        ((ENNReal.ofReal (1 / 2)) • Measure.dirac (e₁, (1 : Fin 2))) :=
      (MemLp.of_bound continuous_fst.aestronglyMeasurable 1
        ((ae_dirac_iff hmeas).2 (by simp [e₁]))).smul_measure ENNReal.ofReal_ne_top
    rw [hPhat_eq]
    exact h0.add_measure h1
  refine ⟨Phat, hprob, V, hmem, hp_pos, hV, ?_⟩
  have hre_e₁ : reconstructionError V e₁ = 1 := by
    have hVVt : (V * Vᵀ).toEuclideanLin e₁ = 0 := by
      ext i
      fin_cases i <;> simp [V, e₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single]
    rw [reconstructionError_apply, hVVt, sub_zero, PiLp.norm_single, norm_one, one_pow]
  have hdro : genDroInnerVal Phat (fun _ ↦ 0) 0 V = 1 := by
    have href := genReformulation_eq (by decide : 2 ≤ Fintype.card (Fin 2)) (by decide : 1 < 2)
      Phat hmem hp_pos (fun _ ↦ le_rfl) le_rfl
      (fun a ↦ Or.inl (hp_pos a).le) hV
    dsimp only at href
    rw [href, genReparamObj_apply,
      sSup_image_offDiag_eq_sup' (by decide : 2 ≤ Fintype.card (Fin 2))]
    have hinner : ∀ b : Fin 2,
        ⟪complProj V, ProbabilityTheory.secondMomentMatrix (condDist Phat b) id⟫ = 1 := by
      intro b
      rw [← integral_reconstructionError_eq_inner_secondMoment hV
          (memLp_two_condDist hmem b (hp_pos b)),
        hcond_eq b, integral_dirac, hre_e₁]
    have hsum : (∑ b : Fin 2, subgroupProb Phat b) = 1 := by
      rw [Fin.sum_univ_two, subgroupProb_jointMeasure (by norm_num) inferInstance,
        subgroupProb_jointMeasure (by norm_num) inferInstance]
      norm_num [p₀]
    simp only [hinner, add_zero, zero_mul, mul_one, hsum, Real.sqrt_zero, mul_zero,
      Finset.sum_const_zero, sub_self, Finset.sup'_const]
  have heq14 : genPaperEq14Obj (subgroupProb Phat)
      (fun a ↦ ProbabilityTheory.secondMomentMatrix (condDist Phat a) id)
      (fun _ ↦ 0) 0 V = 0 := by
    rw [genPaperEq14Obj_apply,
      sSup_image_offDiag_eq_sup' (by decide : 2 ≤ Fintype.card (Fin 2))]
    simp
  rw [hdro, heq14]
  norm_num

end GeneralizedReformulation

end Papers.arxiv_2202_03071

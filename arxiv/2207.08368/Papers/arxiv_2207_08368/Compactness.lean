/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2207_08368.Boundedness
public import Papers.arxiv_2207_08368.Defs
public import Papers.arxiv_2207_08368.WellDefined

import PaperLib.Analysis.HarmonicAnalysis.HilbertOperator.SequenceLp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2207_08368.CarlesonMoments

/-!
# Compactness of the Derivative-Hilbert Operator on Dirichlet Spaces

This module proves Theorem 2.3 of `arXiv:2207.08368`, characterizing compactness of
$\mathcal{DH}_\mu : \mathcal{D}_\alpha \to \mathcal{D}_\beta$ ($0 < \alpha \le 2$,
$2 \le \beta < 4$) via vanishing $(2 - (\beta - \alpha)/2)$-Carleson measures and vanishing moment
decay $\mu_n = o(n^{-(2 - (\beta - \alpha)/2)})$. Concrete non-vacuity and sharpness witnesses
live in `Papers.arxiv_2207_08368.Witnesses`.

## Main declarations

* `Papers.arxiv_2207_08368.isCompactOperator_sOp`,
  `Papers.arxiv_2207_08368.isCompactDerivHilbert_of_moment_isLittleO`: finite-rank truncation
  approximation proving $(ii) \Rightarrow (iii)$ of Theorem 2.3.
* `Papers.arxiv_2207_08368.testFunTotal`,
  `Papers.arxiv_2207_08368.tendsto_clm_testFunTotal_zero`,
  `Papers.arxiv_2207_08368.isVanishingCarlesonMeasure_of_isCompactDerivHilbert`: weak
  convergence of $g_t \to 0$ as $t \to 1^-$ and implication $(iii) \Rightarrow (i)$ of
  Theorem 2.3.
* `Papers.arxiv_2207_08368.derivHilbert_compact_tfae`,
  `Papers.arxiv_2207_08368.isCompactDerivHilbert_iff_isVanishingCarlesonMeasure`,
  `Papers.arxiv_2207_08368.isCompactDerivHilbert_iff_moment_isLittleO`: Theorem 2.3.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 2 (`main.tex:254-326`): Theorem 2.3 (vanishing Carleson characterization of compactness),
  finite-rank truncations $S_{\mu,m}$ and $\mathcal{DH}_{\mu,m}$, and weak-convergence test
  argument using the uniform family
  $g_t(z) = (1 - t^2)^{2 - \alpha/2} \sum_{n=0}^\infty (n + 1) t^n z^n \rightharpoonup 0$ in
  $\mathcal{D}_\alpha$ as $t \to 1^-$ for all $0 < \alpha \le 2$.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2207_08368

/-! ### Section 1: Sequence-Space Bridge to $\ell^2(\mathbb{N}_+)$ -/

private def pnatEquivNat : ℕ+ ≃ ℕ where
  toFun m := (m : ℕ) - 1
  invFun n := n.succPNat
  left_inv m := PNat.eq (Nat.sub_add_cancel m.pos)
  right_inv n := by simp [Nat.succPNat]

private def lpNatEquivPNat : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 where
  toFun x :=
    ⟨fun m : ℕ+ ↦ x (pnatEquivNat m), by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hx := (memℓp_gen_iff h2).mp (lp.memℓp x)
      exact (memℓp_gen_iff h2).mpr (pnatEquivNat.summable_iff.mpr hx)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun y :=
    ⟨fun n : ℕ ↦ y (pnatEquivNat.symm n), by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hy := (memℓp_gen_iff h2).mp (lp.memℓp y)
      exact (memℓp_gen_iff h2).mpr (pnatEquivNat.symm.summable_iff.mpr hy)⟩
  left_inv x := by
    ext n
    change x (pnatEquivNat (pnatEquivNat.symm n)) = x n
    rw [pnatEquivNat.apply_symm_apply]
  right_inv y := by
    ext m
    change y (pnatEquivNat.symm (pnatEquivNat m)) = y m
    rw [pnatEquivNat.symm_apply_apply]
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum h2 x
    let y : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
      ⟨fun m : ℕ+ ↦ x (pnatEquivNat m),
        (memℓp_gen_iff h2).mpr (pnatEquivNat.summable_iff.mpr ((memℓp_gen_iff h2).mp (lp.memℓp x)))⟩
    have h2' := lp.norm_rpow_eq_tsum h2 y
    have htsum : ∑' m : ℕ+, ‖y m‖ ^ (2 : ℝ≥0∞).toReal =
        ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
      pnatEquivNat.tsum_eq (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal)
    have hsq : ‖y‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat] using h2'.trans (htsum.trans h1.symm)
    rw [Real.rpow_two, Real.rpow_two] at hsq
    change ‖y‖ = ‖x‖
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hsq

private def weightedHardyToLpPNat (β : ℕ → ℝ) [Complex.IsDiscWeight β] :
    Complex.WeightedHardySpace β ≃ₗᵢ[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  (Complex.WeightedHardySpace.weightedEll2Iso β).trans lpNatEquivPNat

private lemma weightedHardyToLpPNat_apply (β : ℕ → ℝ) [Complex.IsDiscWeight β]
    (f : Complex.WeightedHardySpace β) (m : ℕ+) :
    weightedHardyToLpPNat β f m =
      f.coeff ((m : ℕ) - 1) * (Real.sqrt (β ((m : ℕ) - 1)) : ℂ) := by
  change (Complex.WeightedHardySpace.weightedEll2Iso β f) ((m : ℕ) - 1) = _
  rw [Complex.WeightedHardySpace.weightedEll2Iso_apply_apply]

private lemma lpPNat_norm_sq_eq_tsum (x : lp (fun _ : ℕ+ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n.succPNat‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum h2 x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1]
  exact (pnatEquivNat.symm.tsum_eq (fun m : ℕ+ ↦ ‖x m‖ ^ 2)).symm

/-! ### Section 2: Finite-Rank Truncations and $(ii) \Rightarrow (iii)$ of Theorem 2.3 -/

/-- Under vanishing moment decay $\mu_n = o(n^{-(2 - (\beta - \alpha)/2)})$, the auxiliary
operator $S_\mu : H^2 \to H^2$ is compact, as the operator-norm limit of its finite-rank
truncations $S_{\mu, m}$. -/
theorem isCompactOperator_sOp {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (ho : (fun n : ℕ ↦ moment μ n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    IsCompactOperator (sOp hα₀ hα₂ hβ₂ hβ₄ ho.isBigO) := by
  let e := weightedHardyToLpPNat (fun _ : ℕ ↦ (1 : ℝ))
  let U : HardySpaceTwo →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
    e.toLinearIsometry.toContinuousLinearMap.comp (sOp hα₀ hα₂ hβ₂ hβ₄ ho.isBigO)
  have hU_compact : IsCompactOperator U := by
    refine PaperLib.MeasureTheory.isCompactOperator_of_forall_norm_sub_lpTruncCLM_le
      ℂ 2 U fun ε hε ↦ ?_
    have hB : 0 < realBeta (2 - β / 2) (α / 2) := realBeta_pos (by linarith) (by linarith)
    let δ : ℝ := ε / realBeta (2 - β / 2) (α / 2)
    have hδ : 0 < δ := div_pos hε hB
    obtain ⟨N, hN⟩ := (moment_isLittleO_iff_add_two.mp ho) δ hδ
    refine ⟨N, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun f ↦ ?_
    have hsq :
        ‖(U - (PaperLib.MeasureTheory.lpTruncCLM ℂ 2 N).comp U) f‖ ^ 2 ≤ (ε * ‖f‖) ^ 2 := by
      have hsub_eq : (U - (PaperLib.MeasureTheory.lpTruncCLM ℂ 2 N).comp U) f =
          U f - PaperLib.MeasureTheory.lpTruncCLM ℂ 2 N (U f) := rfl
      rw [hsub_eq, lpPNat_norm_sq_eq_tsum]
      have hrew : (fun n : ℕ ↦
          ‖(U f - PaperLib.MeasureTheory.lpTruncCLM ℂ 2 N (U f)) n.succPNat‖ ^ 2) =
          fun n : ℕ ↦ if N ≤ n then ‖sOpCoeff μ α β f.coeff n‖ ^ 2 else 0 := by
        ext n
        rw [lp.coeFn_sub, Pi.sub_apply, PaperLib.MeasureTheory.lpTruncCLM_apply]
        have hsucc : (n.succPNat : ℕ) = n + 1 := rfl
        have hU_eq : U f n.succPNat = sOpCoeff μ α β f.coeff n := by
          change e (sOp hα₀ hα₂ hβ₂ hβ₄ ho.isBigO f) n.succPNat = _
          rw [weightedHardyToLpPNat_apply]
          simp [hsucc]
        rw [hU_eq, hsucc]
        by_cases hn : n + 1 ≤ N
        · have hnot : ¬ N ≤ n := by omega
          simp [hn, hnot]
        · have hge : N ≤ n := by omega
          simp [hn, hge]
      rw [hrew]
      have htail := (sOp_tail_bound hα₀ hα₂ hβ₂ hβ₄ hδ.le hN f).2.2
      have hδB : δ * realBeta (2 - β / 2) (α / 2) = ε := div_mul_cancel₀ ε hB.ne'
      rw [hδB, ← mul_pow] at htail
      exact htail
    have hrhs : 0 ≤ ε * ‖f‖ := mul_nonneg hε.le (norm_nonneg f)
    nlinarith [norm_nonneg ((U - (PaperLib.MeasureTheory.lpTruncCLM ℂ 2 N).comp U) f)]
  have hcomp : IsCompactOperator
      (e.symm.toLinearIsometry.toContinuousLinearMap.comp U) :=
    hU_compact.clm_comp e.symm.toLinearIsometry.toContinuousLinearMap
  have heq : (e.symm.toLinearIsometry.toContinuousLinearMap.comp U :
      HardySpaceTwo → HardySpaceTwo) = sOp hα₀ hα₂ hβ₂ hβ₄ ho.isBigO := by
    funext f
    change e.symm (e (sOp hα₀ hα₂ hβ₂ hβ₄ ho.isBigO f)) = _
    exact e.symm_apply_apply _
  rwa [heq] at hcomp

/-- **Implication $(ii) \Rightarrow (iii)$ of Theorem 2.3**: vanishing moment decay
$\mu_n = o(n^{-(2 - (\beta - \alpha)/2)})$ implies compactness of
$\mathcal{DH}_\mu : \mathcal{D}_\alpha \to \mathcal{D}_\beta$. -/
theorem isCompactDerivHilbert_of_moment_isLittleO {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (ho : (fun n : ℕ ↦ moment μ n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :
    IsCompactDerivHilbert μ α β := by
  rw [isCompactDerivHilbert_iff]
  refine ⟨derivHilbertCLM hα₀ hα₂ hβ₂ hβ₄ ho.isBigO, ?_,
    fun f _ hz ↦ derivHilbertCLM_apply_of_mem hα₀ hα₂ hβ₂ hβ₄ ho.isBigO f hz⟩
  rw [derivHilbertCLM_eq_comp]
  have hs := isCompactOperator_sOp hα₀ hα₂ hβ₂ hβ₄ ho
  exact (hs.comp_clm (vOp α).toLinearIsometry.toContinuousLinearMap).clm_comp
    (tOp β).toLinearIsometry.toContinuousLinearMap

/-! ### Section 3: Weak Convergence of $g_t \to 0$ and $(iii) \Rightarrow (i)$ of Theorem 2.3 -/

/-- Totalized version of the uniform test family `testFun`, equal to `testFun α ht₀ ht₁` on
$(0, 1)$ and $0$ elsewhere. -/
def testFunTotal (α : ℝ) (t : ℝ) : DirichletSpace α :=
  if h : 0 < t ∧ t < 1 then testFun α h.1 h.2 else 0

/-- Definitional equality for `testFunTotal`. -/
theorem testFunTotal_def (α : ℝ) (t : ℝ) :
    testFunTotal α t = if h : 0 < t ∧ t < 1 then testFun α h.1 h.2 else 0 := by rfl

/-- Evaluation of `testFunTotal` on $(0, 1)$. -/
theorem testFunTotal_of_mem (α : ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    testFunTotal α t = testFun α ht₀ ht₁ := by
  simp [testFunTotal_def, ht₀, ht₁]

private lemma eventually_mem_Ioo_sq_ge_half :
    ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (0 < t ∧ t < 1) ∧ 1 / 2 ≤ t ^ 2 := by
  have hmem : Set.Ioo (Real.sqrt (1 / 2)) 1 ∈ 𝓝[<] (1 : ℝ) := by
    have hlt : Real.sqrt (1 / 2) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    exact Ioo_mem_nhdsLT hlt
  filter_upwards [hmem] with t ht
  have hs_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have ht₀ : 0 < t := hs_pos.trans ht.1
  have hsq : 1 / 2 ≤ t ^ 2 := by
    have h1 := (Real.sqrt_lt' ht₀).mp ht.1
    exact h1.le
  exact ⟨⟨ht₀, ht.2⟩, hsq⟩

private lemma tendsto_coeff_testFunTotal_zero {α : ℝ} (hα₂ : α ≤ 2) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ (testFunTotal α t).coeff k) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1t : Tendsto (fun t : ℝ ↦ 1 - t ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ 1 - t ^ 2) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 ^ 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousAt.tendsto
    simpa only [one_pow, sub_self] using h.mono_left nhdsWithin_le_nhds
  have hexp_pos : 0 < 2 - α / 2 := by linarith
  have hrpow : Tendsto (fun t : ℝ ↦ (1 - t ^ 2) ^ (2 - α / 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (2 - α / 2)) 0 :=
      Real.continuousAt_rpow_const 0 (2 - α / 2) (Or.inr hexp_pos.le)
    simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcont.tendsto.comp h1t
  have htk : Tendsto (fun t : ℝ ↦ ((k : ℝ) + 1) * t ^ k) (𝓝[<] (1 : ℝ))
      (𝓝 (((k : ℝ) + 1) * 1 ^ k)) :=
    ((continuous_const.mul (continuous_pow k)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun t : ℝ ↦ (1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hmul := hrpow.mul htk
    rw [zero_mul] at hmul
    exact hmul.congr fun t ↦ by ring
  have hcomplex : Tendsto
      (fun t : ℝ ↦ (((1 - t ^ 2) ^ (2 - α / 2) * ((k : ℝ) + 1) * t ^ k : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hreal
  refine hcomplex.congr' ?_
  filter_upwards [eventually_mem_Ioo_sq_ge_half] with t ht
  rw [testFunTotal_of_mem α ht.1.1 ht.1.2, coeff_testFun]

/-- Weak convergence $g_t \rightharpoonup 0$ in $\mathcal{D}_\alpha$ as $t \to 1^-$ for all
$\alpha \le 2$: every continuous linear functional $\varphi : \mathcal{D}_\alpha \to \mathbb{C}$
satisfies $\varphi(g_t) \to 0$ as $t \to 1^-$. -/
theorem tendsto_clm_testFunTotal_zero {α : ℝ} (hα₂ : α ≤ 2) (φ : DirichletSpace α →L[ℂ] ℂ) :
    Tendsto (fun t : ℝ ↦ φ (testFunTotal α t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let h : DirichletSpace α := (InnerProductSpace.toDual ℂ (DirichletSpace α)).symm φ
  have hφ : ∀ f : DirichletSpace α, φ f = ⟪h, f⟫_ℂ := fun f ↦ by
    have heq := (InnerProductSpace.toDual ℂ (DirichletSpace α)).apply_symm_apply φ
    exact (congrFun (congrArg DFunLike.coe heq) f).symm
  let M : ℝ := max 1 (Real.sqrt (Real.exp 2 * Real.Gamma (4 - α)))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_ev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), ‖testFunTotal α t‖ ≤ M := by
    filter_upwards [eventually_mem_Ioo_sq_ge_half] with t ht
    rw [testFunTotal_of_mem α ht.1.1 ht.1.2]
    exact (norm_testFun_le hα₂ ht.1.1 ht.1.2).trans (le_max_right 1 _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum := h.summable_norm_sq_mul
  have htend_tail : Tendsto
      (fun K : ℕ ↦ ∑' k : ℕ, ‖h.coeff k‖ ^ 2 * dirichletWeight α k -
        ∑ k ∈ Finset.range K, ‖h.coeff k‖ ^ 2 * dirichletWeight α k)
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds
      (x := ∑' k : ℕ, ‖h.coeff k‖ ^ 2 * dirichletWeight α k)).sub hsum.hasSum.tendsto_sum_nat
    rwa [sub_self] at h1
  have hδ2 : 0 < (ε / (2 * M)) ^ 2 := sq_pos_of_pos (div_pos hε (mul_pos zero_lt_two hM))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend_tail.eventually (gt_mem_nhds hδ2))
  let hK_elem : DirichletSpace α :=
    Complex.WeightedHardySpace.ofCoeff (fun k ↦ if k < K then h.coeff k else 0) (by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (sq_nonneg _) (dirichletWeight_nonneg α k)) (fun k ↦ ?_) hsum
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        exact mul_nonneg (sq_nonneg _) (dirichletWeight_nonneg α k))
  have hdiff_norm : ‖h - hK_elem‖ ≤ ε / (2 * M) := by
    have hsq : ‖h - hK_elem‖ ^ 2 =
        ∑' k : ℕ, ‖h.coeff k‖ ^ 2 * dirichletWeight α k -
        ∑ k ∈ Finset.range K, ‖h.coeff k‖ ^ 2 * dirichletWeight α k := by
      rw [Complex.WeightedHardySpace.norm_sq_eq_tsum]
      have hterm : (fun k : ℕ ↦ ‖(h - hK_elem).coeff k‖ ^ 2 * dirichletWeight α k) =
          fun k : ℕ ↦ if k ∈ Finset.range K then 0 else ‖h.coeff k‖ ^ 2 * dirichletWeight α k := by
        ext k
        rw [Complex.WeightedHardySpace.coeff_sub]
        change ‖h.coeff k - (if k < K then h.coeff k else 0)‖ ^ 2 * dirichletWeight α k = _
        by_cases hk : k < K
        · simp [hk, Finset.mem_range.mpr hk]
        · simp [hk, Finset.mem_range]
      rw [hterm]
      have hsplit := hsum.sum_add_tsum_compl (s := Finset.range K)
      have hcompl : ∑' x : ↑((Finset.range K : Set ℕ)ᶜ),
          ‖h.coeff x.1‖ ^ 2 * dirichletWeight α x.1 =
          ∑' k : ℕ, if k ∈ Finset.range K then 0 else ‖h.coeff k‖ ^ 2 * dirichletWeight α k := by
        rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range K : Set ℕ)ᶜ) (by
          intro k hk
          simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hk
          exact Set.mem_compl hk.1)]
        refine tsum_congr fun ⟨k, hk⟩ ↦ ?_
        have hk' : k ∉ Finset.range K := hk
        simp [hk']
      rw [← hcompl]
      linarith
    have hlt : ‖h - hK_elem‖ ^ 2 < (ε / (2 * M)) ^ 2 := by
      rw [hsq]
      exact hK K le_rfl
    have hpos : 0 < ε / (2 * M) := div_pos hε (mul_pos zero_lt_two hM)
    nlinarith [norm_nonneg (h - hK_elem)]
  have hfin_lim : Tendsto (fun t : ℝ ↦ ⟪hK_elem, testFunTotal α t⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hrew : (fun t : ℝ ↦ ⟪hK_elem, testFunTotal α t⟫_ℂ) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range K,
          starRingEnd ℂ (h.coeff k) * (testFunTotal α t).coeff k * (dirichletWeight α k : ℂ) := by
      ext t
      rw [Complex.WeightedHardySpace.inner_def]
      rw [tsum_eq_sum (s := Finset.range K)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < K := Finset.mem_range.mp hk
        change starRingEnd ℂ (if k < K then h.coeff k else 0) * _ * _ = _
        simp [hk']
      · intro k hk
        have hk' : ¬ k < K := by simpa [Finset.mem_range] using hk
        change starRingEnd ℂ (if k < K then h.coeff k else 0) * _ * _ = 0
        simp [hk']
    rw [hrew]
    rw [show (0 : ℂ) = ∑ k ∈ Finset.range K,
        starRingEnd ℂ (h.coeff k) * (0 : ℂ) * (dirichletWeight α k : ℂ) by simp]
    exact tendsto_finsetSum (Finset.range K) fun k _ ↦
      ((tendsto_const_nhds.mul (tendsto_coeff_testFunTotal_zero hα₂ k)).mul tendsto_const_nhds)
  have hfin_ev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), ‖⟪hK_elem, testFunTotal α t⟫_ℂ‖ < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hfin_lim) (ε / 2) (half_pos hε)] with t ht
    simpa only [dist_zero_right] using ht
  filter_upwards [hnorm_ev, hfin_ev] with t htM htfin
  rw [dist_zero_right, hφ]
  have hdecomp : ⟪h, testFunTotal α t⟫_ℂ =
      ⟪hK_elem, testFunTotal α t⟫_ℂ + ⟪h - hK_elem, testFunTotal α t⟫_ℂ := by
    rw [← inner_add_left, add_sub_cancel]
  rw [hdecomp]
  have hcs : ‖⟪h - hK_elem, testFunTotal α t⟫_ℂ‖ ≤ ε / 2 := by
    calc ‖⟪h - hK_elem, testFunTotal α t⟫_ℂ‖
        ≤ ‖h - hK_elem‖ * ‖testFunTotal α t‖ := norm_inner_le_norm _ _
      _ ≤ (ε / (2 * M)) * M :=
          mul_le_mul hdiff_norm htM (norm_nonneg _)
            (div_nonneg hε.le (mul_nonneg zero_le_two hM.le))
      _ = ε / 2 := by field_simp [hM.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Implication $(iii) \Rightarrow (i)$ of Theorem 2.3**: if $\mathcal{DH}_\mu$ is compact from
$\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ ($0 < \alpha \le 2$, $2 \le \beta < 4$), then $\mu$
is a vanishing $(2 - (\beta - \alpha)/2)$-Carleson measure. -/
theorem isVanishingCarlesonMeasure_of_isCompactDerivHilbert {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) (hcpt : IsCompactDerivHilbert μ α β) :
    IsVanishingCarlesonMeasure μ (2 - (β - α) / 2) := by
  rw [isCompactDerivHilbert_iff] at hcpt
  obtain ⟨T, hTcpt, hT⟩ := hcpt
  let e := weightedHardyToLpPNat (dirichletWeight β)
  let U : DirichletSpace α →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
    e.toLinearIsometry.toContinuousLinearMap.comp T
  have hU_cpt : IsCompactOperator U := hTcpt.clm_comp e.toLinearIsometry.toContinuousLinearMap
  have hM : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      ‖testFunTotal α t‖ ≤ Real.sqrt (Real.exp 2 * Real.Gamma (4 - α)) := by
    filter_upwards [eventually_mem_Ioo_sq_ge_half] with t ht
    rw [testFunTotal_of_mem α ht.1.1 ht.1.2]
    exact norm_testFun_le hα₂ ht.1.1 ht.1.2
  have hcoord : ∀ m : ℕ+, Tendsto (fun t : ℝ ↦ U (testFunTotal α t) m) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    intro m
    let φ : DirichletSpace α →L[ℂ] ℂ :=
      (Real.sqrt (dirichletWeight β ((m : ℕ) - 1)) : ℂ) •
        ((Complex.WeightedHardySpace.coeffCLM (dirichletWeight β) ((m : ℕ) - 1)).comp T)
    refine (tendsto_clm_testFunTotal_zero hα₂ φ).congr fun t ↦ ?_
    change ((Real.sqrt (dirichletWeight β ((m : ℕ) - 1)) : ℂ) *
        (T (testFunTotal α t)).coeff ((m : ℕ) - 1)) = e (T (testFunTotal α t)) m
    rw [weightedHardyToLpPNat_apply, mul_comm]
  have hUtend : Tendsto (fun t : ℝ ↦ U (testFunTotal α t)) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    PaperLib.MeasureTheory.tendsto_lp_of_isCompactOperator_of_tendsto_coord
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) U hU_cpt hM hcoord
  have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖T (testFunTotal α t)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 := hUtend.norm
    rw [norm_zero] at h1
    refine h1.congr fun t ↦ ?_
    change ‖e (T (testFunTotal α t))‖ = ‖T (testFunTotal α t)‖
    exact e.norm_map _
  obtain ⟨C, _, htail⟩ := tail_le_mul_norm_apply_testFun hα₀ hβ₄ hμ T hT
  rw [isVanishingCarlesonMeasure_iff]
  have hupper : Tendsto (fun t : ℝ ↦ C * ‖T (testFunTotal α t)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hnorm_tend.const_mul C
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_mem_Ioo_sq_ge_half] with t ht
    exact div_nonneg measureReal_nonneg (Real.rpow_nonneg (by linarith [ht.1.2]) _)
  · filter_upwards [eventually_mem_Ioo_sq_ge_half] with t ht
    have hpos : 0 < (1 - t) ^ (2 - (β - α) / 2) :=
      Real.rpow_pos_of_pos (by linarith [ht.1.2]) _
    rw [div_le_iff₀ hpos]
    have hle := htail ht.1.1 ht.1.2 ht.2
    rw [testFunTotal_of_mem α ht.1.1 ht.1.2]
    linarith

/-! ### Section 4: Theorem 2.3 -/

/-- **Theorem 2.3**: Suppose $0 < \alpha \le 2$, $2 \le \beta < 4$, and $\mu$ is a finite positive
Borel measure on $[0, 1)$ satisfying the moment-decay condition of Theorem 2.1. Then the following
are equivalent:
1. $\mu$ is a vanishing $(2 - (\beta - \alpha)/2)$-Carleson measure;
2. $\mu_n = o(n^{-(2 - (\beta - \alpha)/2)})$;
3. $\mathcal{DH}_\mu$ is a compact operator from $\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$. -/
theorem derivHilbert_compact_tfae {μ : Measure ℝ} [IsFiniteMeasure μ] {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) :
    List.TFAE [
      IsVanishingCarlesonMeasure μ (2 - (β - α) / 2),
      (fun n : ℕ ↦ moment μ n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))),
      IsCompactDerivHilbert μ α β
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.moment_isLittleO (by linarith)
  tfae_have 2 → 3 := fun h ↦ isCompactDerivHilbert_of_moment_isLittleO hα₀ hα₂ hβ₂ hβ₄ h
  tfae_have 3 → 1 := fun h ↦ isVanishingCarlesonMeasure_of_isCompactDerivHilbert hα₀ hα₂ hβ₄ hμ h
  tfae_finish

/-- Equivalence $(iii) \Leftrightarrow (i)$ of Theorem 2.3: $\mathcal{DH}_\mu$ is compact from
$\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ if and only if $\mu$ is a vanishing
$(2 - (\beta - \alpha)/2)$-Carleson measure. -/
theorem isCompactDerivHilbert_iff_isVanishingCarlesonMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) :
    IsCompactDerivHilbert μ α β ↔ IsVanishingCarlesonMeasure μ (2 - (β - α) / 2) :=
  (derivHilbert_compact_tfae hα₀ hα₂ hβ₂ hβ₄ hμ).out 3 1

/-- Equivalence $(iii) \Leftrightarrow (ii)$ of Theorem 2.3: $\mathcal{DH}_\mu$ is compact from
$\mathcal{D}_\alpha$ into $\mathcal{D}_\beta$ if and only if
$\mu_n = o(n^{-(2 - (\beta - \alpha)/2)})$. -/
theorem isCompactDerivHilbert_iff_moment_isLittleO {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ₂ : 2 ≤ β) (hβ₄ : β < 4)
    (hμ : SatisfiesMomentDecay μ α) :
    IsCompactDerivHilbert μ α β ↔
      (fun n : ℕ ↦ moment μ n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 - (β - α) / 2))) :=
  (derivHilbert_compact_tfae hα₀ hα₂ hβ₂ hβ₄ hμ).out 3 2

end Papers.arxiv_2207_08368

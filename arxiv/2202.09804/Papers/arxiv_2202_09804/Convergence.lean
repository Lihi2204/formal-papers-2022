/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Gradient
   Tracking: A Unified Approach to Smooth Distributed Optimization", arXiv:2202.09804v1,
   https://arxiv.org/abs/2202.09804v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09804.ConsensusAndSmoothness
public import Papers.arxiv_2202_09804.SpectralRadius3x3

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Linear Convergence of CTA-UGT and ATC-UGT

This module formalizes Section III and the Appendix of
Li and Su (`arXiv:2202.09804`), establishing R-linear convergence of both Combine-Then-Adapt
Unified Gradient Tracking (CTA-UGT) and Adapt-Then-Combine Unified Gradient Tracking (ATC-UGT)
over strongly connected digraphs with doubly stochastic weight matrices:

* Automatic parameter ordering `μ ≤ avgSmoothConst l` and `μ ≤ maxSmoothConst l` on
  nontrivial spaces (`mu_le_avgSmoothConst_of_neZero`, `mu_le_maxSmoothConst_of_neZero`).
* Stepwise $3 \times 3$ error-system inequalities (`ctaUGT_errorVec_succ_le`,
  `atcUGT_errorVec_succ_le`).
* Iterated nonnegative matrix comparison and R-linear convergence extraction
  (`errorVec_le_pow_mulVec`, `norm_sub_consensusVec_le_of_errorVec_le_pow`,
  `norm_sub_consensusVec_le_perronRoot_pow_of_isIrreducible`).
* **Theorem 1**: `ctaUGT_linear_convergence_of_perronRoot_lt_one` and
  `ctaUGT_linear_convergence`.
* **Theorem 2**: `atcUGT_linear_convergence_of_perronRoot_lt_one` and
  `atcUGT_linear_convergence`.
* Concrete non-degenerate quadratic witness (`ugt_concrete_quadratic_witness`) verifying joint
  satisfiability of all hypotheses and R-linear convergence on a 2-agent heterogeneous quadratic
  problem.

## Main declarations

* `Papers.arxiv_2202_09804.mu_le_avgSmoothConst_of_neZero`,
  `Papers.arxiv_2202_09804.mu_le_maxSmoothConst_of_neZero`.
* `Papers.arxiv_2202_09804.ctaUGT_errorVec_succ_le`,
  `Papers.arxiv_2202_09804.atcUGT_errorVec_succ_le`.
* `Papers.arxiv_2202_09804.errorVec_nonneg`,
  `Papers.arxiv_2202_09804.errorVec_le_pow_mulVec`,
  `Papers.arxiv_2202_09804.norm_sub_consensusVec_le_of_errorVec_le_pow`,
  `Papers.arxiv_2202_09804.norm_sub_consensusVec_le_perronRoot_pow_of_isIrreducible`.
* `Papers.arxiv_2202_09804.ctaUGT_linear_convergence_of_perronRoot_lt_one`,
  `Papers.arxiv_2202_09804.ctaUGT_linear_convergence`.
* `Papers.arxiv_2202_09804.atcUGT_linear_convergence_of_perronRoot_lt_one`,
  `Papers.arxiv_2202_09804.atcUGT_linear_convergence`.
* `Papers.arxiv_2202_09804.ugt_concrete_quadratic_witness`.

## Source correspondence

* `work8.tex` (`arXiv:2202.09804`):
  - Section III, Theorem 1:
    `ctaUGT_linear_convergence_of_perronRoot_lt_one`, `ctaUGT_linear_convergence`.
  - Section III, Theorem 2:
    `atcUGT_linear_convergence_of_perronRoot_lt_one`, `atcUGT_linear_convergence`.
  - Appendix, equations (14)–(20):
    `ctaUGT_errorVec_succ_le`, `atcUGT_errorVec_succ_le`, `errorVec_le_pow_mulVec`,
    `norm_sub_consensusVec_le_perronRoot_pow_of_isIrreducible`.
  - Note: Theorems 1 and 2 use `maxSmoothConst l` and `gdContractFactor α μ (avgSmoothConst l)`;
    see `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2202_09804

open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

public section

noncomputable section

section ParameterOrdering

private lemma hasGradientAt_globalObj' {n m : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (globalObj f) (globalGrad grad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i x)
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, f i y)
      (∑ i : Fin n, innerSL ℝ (grad i x)) x := by
    convert hsum_raw using 1
    ext z; simp
  have hsmul := hsum.const_smul ((n : ℝ)⁻¹)
  have hlin : ((n : ℝ)⁻¹) • ∑ i : Fin n, innerSL ℝ (grad i x) =
      innerSL ℝ (globalGrad grad x) := by
    ext w
    simp [globalGrad_def]
  rw [hlin] at hsmul
  convert hsmul using 1
  ext y
  simp [globalObj_def]

/-- On a nontrivial ambient space (`[NeZero m]`), strong convexity of
$F(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ with parameter $\mu$ and $l_i$-smoothness of each $f_i$
automatically imply $\mu \le \bar{l} = \frac{1}{n} \sum_{i=1}^n l_i$. -/
theorem mu_le_avgSmoothConst_of_neZero {n m : ℕ} [NeZero m]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0}
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i)) :
    μ ≤ avgSmoothConst l := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ if j = i₀ then 1 else 0
  have he_norm : ‖e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, one_pow, Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hji
      simp [e, hji]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_globalObj' hf z)).mp hF 0 (Set.mem_univ _) e (Set.mem_univ _)
  rw [sub_zero, he_norm, one_pow, mul_one] at hmono
  have hlip : ‖globalGrad grad e - globalGrad grad 0‖ ≤ avgSmoothConst l := by
    have h := (lipschitzWith_globalGrad_avg hl).dist_le_mul e 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero, he_norm, mul_one] at h
    exact h
  have hcs : ⟪globalGrad grad e - globalGrad grad 0, e⟫_ℝ ≤
      ‖globalGrad grad e - globalGrad grad 0‖ * ‖e‖ :=
    real_inner_le_norm _ _
  rw [he_norm, mul_one] at hcs
  linarith

/-- On nontrivial agent and ambient spaces (`[NeZero n]`, `[NeZero m]`), strong convexity of
$F(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ with parameter $\mu$ and $l_i$-smoothness of each $f_i$
automatically imply $\mu \le \max_{i \in \mathcal{V}} l_i$. -/
theorem mu_le_maxSmoothConst_of_neZero {n m : ℕ} [NeZero n] [NeZero m]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0}
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i)) :
    μ ≤ maxSmoothConst l :=
  (mu_le_avgSmoothConst_of_neZero hF hf hl).trans (avgSmoothConst_le_maxSmoothConst l)

end ParameterOrdering

section StepwiseErrorBounds

private lemma norm_networkGrad_sub_le {n m : ℕ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : Fin n → ℝ≥0} (hl : ∀ i, LipschitzWith (l i) (grad i))
    (x y : AgentState n m) :
    ‖Optimization.networkGrad grad x - Optimization.networkGrad grad y‖ ≤
      maxSmoothConst l * ‖x - y‖ := by
  have hlip := Optimization.lipschitzWith_networkGrad hl
    (fun i ↦ Finset.le_sup (Finset.mem_univ i))
  simpa [dist_eq_norm, maxSmoothConst_def] using hlip.dist_le_mul x y

private lemma norm_globalGrad_le_of_isMinOn {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0}
    (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    {xstar : EuclideanSpace ℝ (Fin m)} (hxstar : IsMinOn (globalObj f) Set.univ xstar)
    (z : EuclideanSpace ℝ (Fin m)) :
    ‖globalGrad grad z‖ ≤ maxSmoothConst l * ‖z - xstar‖ := by
  have hF_conv : ConvexOn ℝ Set.univ (globalObj f) :=
    hF.convexOn (fun r ↦ mul_nonneg (half_pos hμ).le (sq_nonneg r))
  have hg_star : globalGrad grad xstar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hF_conv (hasGradientAt_globalObj' hf) xstar).mp hxstar
  have hlip := (lipschitzWith_globalGrad hl).dist_le_mul z xstar
  rw [dist_eq_norm, dist_eq_norm, hg_star, sub_zero] at hlip
  exact hlip

private lemma norm_snd_le_of_agentAvg_eq {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0}
    (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    {xstar : EuclideanSpace ℝ (Fin m)} (hxstar : IsMinOn (globalObj f) Set.univ xstar)
    {α : ℝ} (hα : 0 ≤ α)
    (st : AgentState n m × AgentState n m)
    (havg : agentAvg st.2 = α • avgNetworkGrad grad st.1) :
    ‖st.2‖ ≤ errorVec xstar st 1 +
      α * maxSmoothConst l * errorVec xstar st 0 +
      α * maxSmoothConst l * errorVec xstar st 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsplit : st.2 = (st.2 - consensusVec n (agentAvg st.2)) +
      consensusVec n (agentAvg st.2) := (sub_add_cancel _ _).symm
  have hcons : ‖consensusVec n (agentAvg st.2)‖ ≤
      α * maxSmoothConst l * errorVec xstar st 0 +
      α * maxSmoothConst l * errorVec xstar st 2 := by
    rw [havg, norm_consensusVec_eq, norm_smul, Real.norm_of_nonneg hα]
    have hgrad_split : avgNetworkGrad grad st.1 =
        (avgNetworkGrad grad st.1 - globalGrad grad (agentAvg st.1)) +
          globalGrad grad (agentAvg st.1) := (sub_add_cancel _ _).symm
    have hgrad_norm : ‖avgNetworkGrad grad st.1‖ ≤
        (maxSmoothConst l / Real.sqrt n) * errorVec xstar st 0 +
        maxSmoothConst l * ‖agentAvg st.1 - xstar‖ := by
      calc
        ‖avgNetworkGrad grad st.1‖
            ≤ ‖avgNetworkGrad grad st.1 - globalGrad grad (agentAvg st.1)‖ +
              ‖globalGrad grad (agentAvg st.1)‖ := by
                conv_lhs => rw [hgrad_split]
                exact norm_add_le _ _
        _ ≤ (maxSmoothConst l / Real.sqrt n) * errorVec xstar st 0 +
              maxSmoothConst l * ‖agentAvg st.1 - xstar‖ :=
            add_le_add (norm_avgNetworkGrad_sub_globalGrad_le hl st.1)
              (norm_globalGrad_le_of_isMinOn hμ hF hf hl hxstar (agentAvg st.1))
    calc
      Real.sqrt n * (α * ‖avgNetworkGrad grad st.1‖)
          ≤ Real.sqrt n * (α * ((maxSmoothConst l / Real.sqrt n) * errorVec xstar st 0 +
              maxSmoothConst l * ‖agentAvg st.1 - xstar‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_norm hα)
              (Real.sqrt_nonneg _)
      _ = α * maxSmoothConst l * errorVec xstar st 0 +
            α * maxSmoothConst l * errorVec xstar st 2 := by
            rw [errorVec_two_apply]
            field_simp [hsqrt_ne]
  calc
    ‖st.2‖ ≤ ‖st.2 - consensusVec n (agentAvg st.2)‖ + ‖consensusVec n (agentAvg st.2)‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le (st.2 - consensusVec n (agentAvg st.2))
            (consensusVec n (agentAvg st.2))
    _ ≤ errorVec xstar st 1 +
          (α * maxSmoothConst l * errorVec xstar st 0 +
            α * maxSmoothConst l * errorVec xstar st 2) :=
        add_le_add_right hcons (errorVec xstar st 1)
    _ = errorVec xstar st 1 +
          α * maxSmoothConst l * errorVec xstar st 0 +
          α * maxSmoothConst l * errorVec xstar st 2 := by ring

private lemma errorVec_two_succ_le_of_avg_eq {n m : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0}
    (hμ : 0 < μ) (hμlBar : μ ≤ avgSmoothConst l)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    {xstar : EuclideanSpace ℝ (Fin m)} (hxstar : IsMinOn (globalObj f) Set.univ xstar)
    {α : ℝ} (hα : 0 ≤ α)
    (st st' : AgentState n m × AgentState n m)
    (havg1 : agentAvg st'.1 = agentAvg st.1 - agentAvg st.2)
    (havg2 : agentAvg st.2 = α • avgNetworkGrad grad st.1) :
    errorVec xstar st' 2 ≤
      α * maxSmoothConst l * errorVec xstar st 0 +
      gdContractFactor α μ (avgSmoothConst l) * errorVec xstar st 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  let lBarNN : ℝ≥0 := ⟨avgSmoothConst l, avgSmoothConst_nonneg l⟩
  have hdiff : agentAvg st'.1 - xstar =
      ((agentAvg st.1 - α • globalGrad grad (agentAvg st.1)) - xstar) -
        α • (avgNetworkGrad grad st.1 - globalGrad grad (agentAvg st.1)) := by
    rw [havg1, havg2, smul_sub]
    abel
  have hgd := norm_grad_step_sub_minimizer_le (L := lBarNN) hμ hF (hasGradientAt_globalObj' hf)
    (lipschitzWith_globalGrad_avg hl) hμlBar hxstar hα (agentAvg st.1)
  have htrk := norm_avgNetworkGrad_sub_globalGrad_le hl st.1
  have hnorm : ‖agentAvg st'.1 - xstar‖ ≤
      gdContractFactor α μ (avgSmoothConst l) * ‖agentAvg st.1 - xstar‖ +
      α * ((maxSmoothConst l / Real.sqrt n) * errorVec xstar st 0) := by
    calc
      ‖agentAvg st'.1 - xstar‖
          ≤ ‖(agentAvg st.1 - α • globalGrad grad (agentAvg st.1)) - xstar‖ +
            ‖α • (avgNetworkGrad grad st.1 - globalGrad grad (agentAvg st.1))‖ := by
              rw [hdiff]
              exact norm_sub_le _ _
      _ ≤ gdContractFactor α μ (avgSmoothConst l) * ‖agentAvg st.1 - xstar‖ +
            α * ((maxSmoothConst l / Real.sqrt n) * errorVec xstar st 0) := by
          rw [norm_smul, Real.norm_of_nonneg hα]
          exact add_le_add hgd (mul_le_mul_of_nonneg_left htrk hα)
  rw [errorVec_two_apply]
  calc
    Real.sqrt n * ‖agentAvg st'.1 - xstar‖
        ≤ Real.sqrt n * (gdContractFactor α μ (avgSmoothConst l) * ‖agentAvg st.1 - xstar‖ +
            α * ((maxSmoothConst l / Real.sqrt n) * errorVec xstar st 0)) := by
          gcongr
    _ = α * maxSmoothConst l * errorVec xstar st 0 +
          gdContractFactor α μ (avgSmoothConst l) * errorVec xstar st 2 := by
          rw [errorVec_two_apply]
          field_simp [hsqrt_ne]
          ring

private lemma norm_grad_diff_sub_consensusVec_le {n m : ℕ} [NeZero n]
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : Fin n → ℝ≥0} (hl : ∀ i, LipschitzWith (l i) (grad i))
    {α : ℝ} (hα : 0 ≤ α)
    (st st' : AgentState n m × AgentState n m)
    (havg2 : agentAvg st'.2 - agentAvg st.2 =
      α • (avgNetworkGrad grad st'.1 - avgNetworkGrad grad st.1)) :
    ‖α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
      consensusVec n (agentAvg st'.2 - agentAvg st.2)‖ ≤
      α * maxSmoothConst l * ‖st'.1 - st.1‖ := by
  let Δ : AgentState n m :=
    α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1)
  have havg_Δ : agentAvg Δ = agentAvg st'.2 - agentAvg st.2 := by
    rw [havg2]
    simp only [Δ, agentAvg_smul, agentAvg_sub, avgNetworkGrad_def]
  calc
    ‖Δ - consensusVec n (agentAvg st'.2 - agentAvg st.2)‖
        = ‖Δ - consensusVec n (agentAvg Δ)‖ := by rw [havg_Δ]
    _ ≤ ‖Δ‖ := norm_sub_consensusVec_agentAvg_le Δ
    _ = α * ‖Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1‖ := by
        simp only [Δ, norm_smul, Real.norm_of_nonneg hα]
    _ ≤ α * (maxSmoothConst l * ‖st'.1 - st.1‖) :=
        mul_le_mul_of_nonneg_left (norm_networkGrad_sub_le hl st'.1 st.1) hα
    _ = α * maxSmoothConst l * ‖st'.1 - st.1‖ := by ring

/-- **Stepwise error inequality for CTA-UGT (equations (14)–(20) of Li and Su)**:
at every iteration $k$, the three-component error vector
$\mathbf{e}^{k+1} = (\|\mathbf{x}^{k+1} - \mathbf{1}\bar{\mathbf{x}}^{k+1}\|,
\|\mathbf{g}^{k+1} - \mathbf{1}\bar{\mathbf{g}}^{k+1}\|,
\sqrt{n}\|\bar{\mathbf{x}}^{k+1} - x^*\|)^\top$
satisfies $\mathbf{e}^{k+1} \le G_1(\alpha, \beta) \mathbf{e}^k$ componentwise. -/
theorem ctaUGT_errorVec_succ_le {n m : ℕ} [NeZero n]
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0} {α β : ℝ}
    (hμ : 0 < μ) (hμlBar : μ ≤ avgSmoothConst l)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    {xstar : EuclideanSpace ℝ (Fin m)} (hxstar : IsMinOn (globalObj f) Set.univ xstar)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (x₀ : AgentState n m) (k : ℕ) (i : Fin 3) :
    errorVec xstar (ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1)) i ≤
      Matrix.mulVec (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
        (maxSmoothConst l) (avgSmoothConst l) μ α β)
        (errorVec xstar (ctaUGTSeq W₁ W₂ grad α β x₀ k)) i := by
  have havg1_raw : agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1)).1 =
      agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ k).1 -
        agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ k).2 :=
    ctaUGTSeq_agentAvg_fst hW₁ grad α β x₀ k
  have havg2_k_raw : agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ k).2 =
      α • avgNetworkGrad grad (ctaUGTSeq W₁ W₂ grad α β x₀ k).1 :=
    ctaUGTSeq_agentAvg_snd hW₂ grad α β x₀ k
  have havg2_k1_raw : agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1)).2 =
      α • avgNetworkGrad grad (ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1)).1 :=
    ctaUGTSeq_agentAvg_snd hW₂ grad α β x₀ (k + 1)
  have hstep_raw : ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1) =
      ctaUGTStep W₁ W₂ grad α β (ctaUGTSeq W₁ W₂ grad α β x₀ k) :=
    ctaUGTSeq_succ W₁ W₂ grad α β x₀ k
  generalize hst : ctaUGTSeq W₁ W₂ grad α β x₀ k = st at havg1_raw havg2_k_raw hstep_raw ⊢
  generalize hst' : ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1) = st' at havg1_raw havg2_k1_raw hstep_raw ⊢
  have hσ₁ : 0 ≤ ‖W₁ - avgMat n‖ := norm_nonneg _
  have hσ₂ : 0 ≤ ‖W₂ - avgMat n‖ := norm_nonneg _
  have hlMax : 0 ≤ maxSmoothConst l := maxSmoothConst_nonneg l
  generalize hσ₁_eq : ‖W₁ - avgMat n‖ = σ₁ at hσ₁ ⊢
  generalize hσ₂_eq : ‖W₂ - avgMat n‖ = σ₂ at hσ₂ ⊢
  generalize hlMax_eq : maxSmoothConst l = lMax at hlMax ⊢
  generalize hlBar_eq : avgSmoothConst l = lBar at hμlBar ⊢
  have hx' : st'.1 = kroneckerAction W₁ st.1 - st.2 := by
    rw [hstep_raw, ctaUGTStep_def]
  have hg' : st'.2 = kroneckerAction W₂ st.2 +
      β • kroneckerAction ((1 - W₂) * W₁) st.1 +
      α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) := by
    rw [hstep_raw, ctaUGTStep_def, ← hx']
  have havg2_diff : agentAvg st'.2 - agentAvg st.2 =
      α • (avgNetworkGrad grad st'.1 - avgNetworkGrad grad st.1) := by
    rw [havg2_k1_raw, havg2_k_raw, smul_sub]
  have hsnd_le : ‖st.2‖ ≤ errorVec xstar st 1 +
      α * lMax * errorVec xstar st 0 + α * lMax * errorVec xstar st 2 := by
    rw [← hlMax_eq]
    exact norm_snd_le_of_agentAvg_eq hμ hF hf hl hxstar hα st havg2_k_raw
  have hW₁_bound : ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ ≤
      σ₁ * errorVec xstar st 0 := by
    rw [← hσ₁_eq, errorVec_zero_apply]
    exact norm_kroneckerAction_sub_consensusVec_le hW₁ st.1
  have hW₂_bound : ‖kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)‖ ≤
      σ₂ * errorVec xstar st 1 := by
    rw [← hσ₂_eq, errorVec_one_apply]
    exact norm_kroneckerAction_sub_consensusVec_le hW₂ st.2
  fin_cases i
  · have hsplit : st'.1 - consensusVec n (agentAvg st'.1) =
        (kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)) -
          (st.2 - consensusVec n (agentAvg st.2)) := by
      rw [havg1_raw, hx']
      ext r
      simp [sub_eq_add_neg]
      abel
    have h0 : errorVec xstar st' 0 ≤ σ₁ * errorVec xstar st 0 + errorVec xstar st 1 := by
      rw [errorVec_zero_apply, hsplit]
      have htri : ‖(kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)) -
          (st.2 - consensusVec n (agentAvg st.2))‖ ≤
          ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ +
            ‖st.2 - consensusVec n (agentAvg st.2)‖ :=
        norm_sub_le (kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)) _
      rw [← errorVec_one_apply xstar st] at htri
      linarith
    change errorVec xstar st' 0 ≤ _
    simp only [matrixG1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    linarith
  · have hβ_term : ‖kroneckerAction ((1 - W₂) * W₁) st.1‖ ≤
        σ₁ * (1 + σ₂) * errorVec xstar st 0 := by
      have havg_W₁ : agentAvg (kroneckerAction W₁ st.1) = agentAvg st.1 :=
        agentAvg_kroneckerAction_of_mem_doublyStochastic hW₁ st.1
      have hdecomp : kroneckerAction ((1 - W₂) * W₁) st.1 =
          (kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)) -
            (kroneckerAction W₂ (kroneckerAction W₁ st.1) -
              consensusVec n (agentAvg (kroneckerAction W₁ st.1))) := by
        rw [kroneckerAction_mul, kroneckerAction_sub, kroneckerAction_one, havg_W₁]
        abel
      have h1 : ‖kroneckerAction W₂ (kroneckerAction W₁ st.1) -
          consensusVec n (agentAvg (kroneckerAction W₁ st.1))‖ ≤
          σ₂ * ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ := by
        rw [← hσ₂_eq]
        have h := norm_kroneckerAction_sub_consensusVec_le hW₂ (kroneckerAction W₁ st.1)
        conv_rhs at h => rw [havg_W₁]
        exact h
      have hsub_tri : ‖kroneckerAction ((1 - W₂) * W₁) st.1‖ ≤
          ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ +
            ‖kroneckerAction W₂ (kroneckerAction W₁ st.1) -
              consensusVec n (agentAvg (kroneckerAction W₁ st.1))‖ := by
        rw [hdecomp]
        exact norm_sub_le (kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)) _
      generalize hdW₁ : ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ = dW₁
        at hW₁_bound h1 hsub_tri
      generalize hdW₂ : ‖kroneckerAction W₂ (kroneckerAction W₁ st.1) -
          consensusVec n (agentAvg (kroneckerAction W₁ st.1))‖ = dW₂ at h1 hsub_tri
      nlinarith
    have hxdiff : ‖st'.1 - st.1‖ ≤
        (1 + σ₁ + α * lMax) * errorVec xstar st 0 +
        errorVec xstar st 1 + α * lMax * errorVec xstar st 2 := by
      set a : AgentState n m := kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)
      set b : AgentState n m := st.1 - consensusVec n (agentAvg st.1)
      have hxd : st'.1 - st.1 = a - b - st.2 := by
        dsimp only [a, b]
        rw [hx']
        abel
      have hxd1 : ‖st'.1 - st.1‖ ≤ ‖a‖ + ‖b‖ + ‖st.2‖ := by
        rw [hxd]
        linarith [norm_sub_le (a - b) st.2, norm_sub_le a b]
      dsimp only [a, b] at hxd1
      rw [← errorVec_zero_apply xstar st] at hxd1
      generalize hdW₁ : ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ = dW₁
        at hW₁_bound hxd1
      generalize hdsnd : ‖st.2‖ = dsnd at hsnd_le hxd1
      linarith
    have hg_split : st'.2 - consensusVec n (agentAvg st'.2) =
        (kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)) +
          β • kroneckerAction ((1 - W₂) * W₁) st.1 +
          (α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
            consensusVec n (agentAvg st'.2 - agentAvg st.2)) := by
      have hc : consensusVec n (agentAvg st'.2) =
          consensusVec n (agentAvg st.2) + consensusVec n (agentAvg st'.2 - agentAvg st.2) := by
        ext r
        simp
      rw [hc]
      conv_lhs => arg 1; rw [hg']
      abel
    have hg_norm : errorVec xstar st' 1 ≤
        σ₂ * errorVec xstar st 1 +
        β * (σ₁ * (1 + σ₂) * errorVec xstar st 0) +
        α * lMax * ((1 + σ₁ + α * lMax) * errorVec xstar st 0 +
          errorVec xstar st 1 + α * lMax * errorVec xstar st 2) := by
      rw [errorVec_one_apply, hg_split]
      set u1 : AgentState n m := kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)
      set u2 : AgentState n m := β • kroneckerAction ((1 - W₂) * W₁) st.1
      set u3 : AgentState n m :=
        α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
          consensusVec n (agentAvg st'.2 - agentAvg st.2)
      have htri : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ := by
        linarith [norm_add_le (u1 + u2) u3, norm_add_le u1 u2]
      dsimp only [u1, u2, u3] at htri
      have hb2 : ‖β • kroneckerAction ((1 - W₂) * W₁) st.1‖ ≤
          β * (σ₁ * (1 + σ₂) * errorVec xstar st 0) := by
        rw [norm_smul, Real.norm_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left hβ_term hβ
      have hb3 : ‖α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
          consensusVec n (agentAvg st'.2 - agentAvg st.2)‖ ≤
          α * lMax * ((1 + σ₁ + α * lMax) * errorVec xstar st 0 +
            errorVec xstar st 1 + α * lMax * errorVec xstar st 2) := by
        have hraw := norm_grad_diff_sub_consensusVec_le hl hα st st' havg2_diff
        rw [hlMax_eq] at hraw
        exact hraw.trans (mul_le_mul_of_nonneg_left hxdiff (mul_nonneg hα hlMax))
      generalize hdW₂ : ‖kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)‖ = dW₂
        at hW₂_bound htri
      generalize hdb2 : ‖β • kroneckerAction ((1 - W₂) * W₁) st.1‖ = db2 at hb2 htri
      generalize hdb3 : ‖α • (Optimization.networkGrad grad st'.1 -
          Optimization.networkGrad grad st.1) -
          consensusVec n (agentAvg st'.2 - agentAvg st.2)‖ = db3 at hb3 htri
      linarith
    change errorVec xstar st' 1 ≤ _
    simp only [matrixG1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    linarith
  · have h2 : errorVec xstar st' 2 ≤
        α * lMax * errorVec xstar st 0 +
        gdContractFactor α μ lBar * errorVec xstar st 2 := by
      rw [← hlMax_eq, ← hlBar_eq]
      exact errorVec_two_succ_le_of_avg_eq hμ (hlBar_eq ▸ hμlBar) hF hf hl hxstar hα
        st st' havg1_raw havg2_k_raw
    change errorVec xstar st' 2 ≤ _
    simp only [matrixG1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    linarith

/-- **Stepwise error inequality for ATC-UGT**:
at every iteration $k$, the three-component error vector
$\mathbf{e}^{k+1}$ satisfies $\mathbf{e}^{k+1} \le G_2(\alpha, \beta) \mathbf{e}^k$
componentwise. -/
theorem atcUGT_errorVec_succ_le {n m : ℕ} [NeZero n]
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0} {α β : ℝ}
    (hμ : 0 < μ) (hμlBar : μ ≤ avgSmoothConst l)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    {xstar : EuclideanSpace ℝ (Fin m)} (hxstar : IsMinOn (globalObj f) Set.univ xstar)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (x₀ : AgentState n m) (k : ℕ) (i : Fin 3) :
    errorVec xstar (atcUGTSeq W₁ W₂ grad α β x₀ (k + 1)) i ≤
      Matrix.mulVec (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
        (maxSmoothConst l) (avgSmoothConst l) μ α β)
        (errorVec xstar (atcUGTSeq W₁ W₂ grad α β x₀ k)) i := by
  have havg1_raw : agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ (k + 1)).1 =
      agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ k).1 -
        agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ k).2 :=
    atcUGTSeq_agentAvg_fst hW₁ grad α β x₀ k
  have havg2_k_raw : agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ k).2 =
      α • avgNetworkGrad grad (atcUGTSeq W₁ W₂ grad α β x₀ k).1 :=
    atcUGTSeq_agentAvg_snd hW₂ grad α β x₀ k
  have havg2_k1_raw : agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ (k + 1)).2 =
      α • avgNetworkGrad grad (atcUGTSeq W₁ W₂ grad α β x₀ (k + 1)).1 :=
    atcUGTSeq_agentAvg_snd hW₂ grad α β x₀ (k + 1)
  have hstep_raw : atcUGTSeq W₁ W₂ grad α β x₀ (k + 1) =
      atcUGTStep W₁ W₂ grad α β (atcUGTSeq W₁ W₂ grad α β x₀ k) :=
    atcUGTSeq_succ W₁ W₂ grad α β x₀ k
  generalize hst : atcUGTSeq W₁ W₂ grad α β x₀ k = st at havg1_raw havg2_k_raw hstep_raw ⊢
  generalize hst' : atcUGTSeq W₁ W₂ grad α β x₀ (k + 1) = st' at havg1_raw havg2_k1_raw hstep_raw ⊢
  have hσ₁ : 0 ≤ ‖W₁ - avgMat n‖ := norm_nonneg _
  have hσ₂ : 0 ≤ ‖W₂ - avgMat n‖ := norm_nonneg _
  have hlMax : 0 ≤ maxSmoothConst l := maxSmoothConst_nonneg l
  generalize hσ₁_eq : ‖W₁ - avgMat n‖ = σ₁ at hσ₁ ⊢
  generalize hσ₂_eq : ‖W₂ - avgMat n‖ = σ₂ at hσ₂ ⊢
  generalize hlMax_eq : maxSmoothConst l = lMax at hlMax ⊢
  generalize hlBar_eq : avgSmoothConst l = lBar at hμlBar ⊢
  have hx' : st'.1 = kroneckerAction W₁ (st.1 - st.2) := by
    rw [hstep_raw, atcUGTStep_def]
  have hg' : st'.2 = kroneckerAction W₂ st.2 +
      β • kroneckerAction (1 - W₂) st.1 +
      α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) := by
    rw [hstep_raw, atcUGTStep_def, ← hx']
  have havg2_diff : agentAvg st'.2 - agentAvg st.2 =
      α • (avgNetworkGrad grad st'.1 - avgNetworkGrad grad st.1) := by
    rw [havg2_k1_raw, havg2_k_raw, smul_sub]
  have hsnd_le : ‖st.2‖ ≤ errorVec xstar st 1 +
      α * lMax * errorVec xstar st 0 + α * lMax * errorVec xstar st 2 := by
    rw [← hlMax_eq]
    exact norm_snd_le_of_agentAvg_eq hμ hF hf hl hxstar hα st havg2_k_raw
  have hW₁_bound : ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ ≤
      σ₁ * errorVec xstar st 0 := by
    rw [← hσ₁_eq, errorVec_zero_apply]
    exact norm_kroneckerAction_sub_consensusVec_le hW₁ st.1
  have hW₂_bound1 : ‖kroneckerAction W₂ st.1 - consensusVec n (agentAvg st.1)‖ ≤
      σ₂ * errorVec xstar st 0 := by
    rw [← hσ₂_eq, errorVec_zero_apply]
    exact norm_kroneckerAction_sub_consensusVec_le hW₂ st.1
  have hW₂_bound2 : ‖kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)‖ ≤
      σ₂ * errorVec xstar st 1 := by
    rw [← hσ₂_eq, errorVec_one_apply]
    exact norm_kroneckerAction_sub_consensusVec_le hW₂ st.2
  fin_cases i
  · have h0_bound : errorVec xstar st' 0 ≤ σ₁ * (errorVec xstar st 0 + errorVec xstar st 1) := by
      rw [errorVec_zero_apply, hx', agentAvg_kroneckerAction_of_mem_doublyStochastic hW₁]
      have h1 : ‖kroneckerAction W₁ (st.1 - st.2) - consensusVec n (agentAvg (st.1 - st.2))‖ ≤
          σ₁ * ‖(st.1 - st.2) - consensusVec n (agentAvg (st.1 - st.2))‖ := by
        rw [← hσ₁_eq]
        exact norm_kroneckerAction_sub_consensusVec_le hW₁ (st.1 - st.2)
      have hsplit : (st.1 - st.2) - consensusVec n (agentAvg (st.1 - st.2)) =
          (st.1 - consensusVec n (agentAvg st.1)) - (st.2 - consensusVec n (agentAvg st.2)) := by
        rw [agentAvg_sub]
        ext r
        simp [sub_eq_add_neg]
        abel
      have h2 : ‖(st.1 - st.2) - consensusVec n (agentAvg (st.1 - st.2))‖ ≤
          errorVec xstar st 0 + errorVec xstar st 1 := by
        rw [hsplit]
        exact norm_sub_le (st.1 - consensusVec n (agentAvg st.1)) _
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hσ₁)
    change errorVec xstar st' 0 ≤ _
    simp only [matrixG2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    linarith
  · have hβ_term : ‖kroneckerAction (1 - W₂) st.1‖ ≤ (1 + σ₂) * errorVec xstar st 0 := by
      have hdecomp : kroneckerAction (1 - W₂) st.1 =
          (st.1 - consensusVec n (agentAvg st.1)) -
            (kroneckerAction W₂ st.1 - consensusVec n (agentAvg st.1)) := by
        rw [kroneckerAction_sub, kroneckerAction_one]
        abel
      have hsub_tri : ‖kroneckerAction (1 - W₂) st.1‖ ≤
          ‖st.1 - consensusVec n (agentAvg st.1)‖ +
            ‖kroneckerAction W₂ st.1 - consensusVec n (agentAvg st.1)‖ := by
        rw [hdecomp]
        exact norm_sub_le (st.1 - consensusVec n (agentAvg st.1)) _
      rw [← errorVec_zero_apply xstar st] at hsub_tri
      generalize hdW₂ : ‖kroneckerAction W₂ st.1 - consensusVec n (agentAvg st.1)‖ = dW₂
        at hW₂_bound1 hsub_tri
      linarith
    have hxdiff : ‖st'.1 - st.1‖ ≤
        (1 + σ₁ + α * lMax) * errorVec xstar st 0 +
        errorVec xstar st 1 + α * lMax * errorVec xstar st 2 := by
      set a : AgentState n m := kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)
      set b : AgentState n m := st.1 - consensusVec n (agentAvg st.1)
      set c : AgentState n m := kroneckerAction W₁ st.2
      have hxd : st'.1 - st.1 = a - b - c := by
        dsimp only [a, b, c]
        rw [hx', kroneckerAction_map_sub]
        abel
      have hxd1 : ‖st'.1 - st.1‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
        rw [hxd]
        linarith [norm_sub_le (a - b) c, norm_sub_le a b]
      dsimp only [a, b, c] at hxd1
      have hW₁_snd := norm_kroneckerAction_le_of_mem_doublyStochastic hW₁ st.2
      rw [← errorVec_zero_apply xstar st] at hxd1
      generalize hdW₁ : ‖kroneckerAction W₁ st.1 - consensusVec n (agentAvg st.1)‖ = dW₁
        at hW₁_bound hxd1
      generalize hdW₁s : ‖kroneckerAction W₁ st.2‖ = dW₁s at hW₁_snd hxd1
      generalize hdsnd : ‖st.2‖ = dsnd at hsnd_le hW₁_snd
      linarith
    have hg_split : st'.2 - consensusVec n (agentAvg st'.2) =
        (kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)) +
          β • kroneckerAction (1 - W₂) st.1 +
          (α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
            consensusVec n (agentAvg st'.2 - agentAvg st.2)) := by
      have hc : consensusVec n (agentAvg st'.2) =
          consensusVec n (agentAvg st.2) + consensusVec n (agentAvg st'.2 - agentAvg st.2) := by
        ext r
        simp
      rw [hc]
      conv_lhs => arg 1; rw [hg']
      abel
    have hg_norm : errorVec xstar st' 1 ≤
        σ₂ * errorVec xstar st 1 +
        β * ((1 + σ₂) * errorVec xstar st 0) +
        α * lMax * ((1 + σ₁ + α * lMax) * errorVec xstar st 0 +
          errorVec xstar st 1 + α * lMax * errorVec xstar st 2) := by
      rw [errorVec_one_apply, hg_split]
      set u1 : AgentState n m := kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)
      set u2 : AgentState n m := β • kroneckerAction (1 - W₂) st.1
      set u3 : AgentState n m :=
        α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
          consensusVec n (agentAvg st'.2 - agentAvg st.2)
      have htri : ‖u1 + u2 + u3‖ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ := by
        linarith [norm_add_le (u1 + u2) u3, norm_add_le u1 u2]
      dsimp only [u1, u2, u3] at htri
      have hb2 : ‖β • kroneckerAction (1 - W₂) st.1‖ ≤ β * ((1 + σ₂) * errorVec xstar st 0) := by
        rw [norm_smul, Real.norm_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left hβ_term hβ
      have hb3 : ‖α • (Optimization.networkGrad grad st'.1 - Optimization.networkGrad grad st.1) -
          consensusVec n (agentAvg st'.2 - agentAvg st.2)‖ ≤
          α * lMax * ((1 + σ₁ + α * lMax) * errorVec xstar st 0 +
            errorVec xstar st 1 + α * lMax * errorVec xstar st 2) := by
        have hraw := norm_grad_diff_sub_consensusVec_le hl hα st st' havg2_diff
        rw [hlMax_eq] at hraw
        exact hraw.trans (mul_le_mul_of_nonneg_left hxdiff (mul_nonneg hα hlMax))
      generalize hdW₂ : ‖kroneckerAction W₂ st.2 - consensusVec n (agentAvg st.2)‖ = dW₂
        at hW₂_bound2 htri
      generalize hdb2 : ‖β • kroneckerAction (1 - W₂) st.1‖ = db2 at hb2 htri
      generalize hdb3 : ‖α • (Optimization.networkGrad grad st'.1 -
          Optimization.networkGrad grad st.1) -
          consensusVec n (agentAvg st'.2 - agentAvg st.2)‖ = db3 at hb3 htri
      linarith
    change errorVec xstar st' 1 ≤ _
    simp only [matrixG2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    linarith
  · have h2 : errorVec xstar st' 2 ≤
        α * lMax * errorVec xstar st 0 +
        gdContractFactor α μ lBar * errorVec xstar st 2 := by
      rw [← hlMax_eq, ← hlBar_eq]
      exact errorVec_two_succ_le_of_avg_eq hμ (hlBar_eq ▸ hμlBar) hF hf hl hxstar hα
        st st' havg1_raw havg2_k_raw
    change errorVec xstar st' 2 ≤ _
    simp only [matrixG2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    linarith

end StepwiseErrorBounds

section IteratedConvergence

/-- Every coordinate of `errorVec` is nonnegative. -/
theorem errorVec_nonneg {n m : ℕ} (xstar : EuclideanSpace ℝ (Fin m))
    (st : AgentState n m × AgentState n m) (i : Fin 3) :
    0 ≤ errorVec xstar st i := by
  fin_cases i
  · exact norm_nonneg _
  · exact norm_nonneg _
  · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Iterated comparison bound for a nonnegative vector sequence governed by a nonnegative matrix
$G$: if $0 \le \mathbf{e}^k$ and $\mathbf{e}^{k+1} \le G \mathbf{e}^k$ componentwise for all $k$,
then $0 \le \mathbf{e}^k \le G^k \mathbf{e}^0$ componentwise for all $k \ge 0$. -/
theorem errorVec_le_pow_mulVec {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ i j, 0 ≤ G i j) {e : ℕ → Fin d → ℝ}
    (he_nonneg : ∀ k i, 0 ≤ e k i)
    (hstep : ∀ k i, e (k + 1) i ≤ Matrix.mulVec G (e k) i) (k : ℕ) (i : Fin d) :
    0 ≤ e k i ∧ e k i ≤ Matrix.mulVec (G ^ k) (e 0) i := by
  refine ⟨he_nonneg k i, ?_⟩
  induction k generalizing i with
  | zero =>
    simp
  | succ k ih =>
    calc
      e (k + 1) i ≤ Matrix.mulVec G (e k) i := hstep k i
      _ = ∑ j : Fin d, G i j * e k j := rfl
      _ ≤ ∑ j : Fin d, G i j * Matrix.mulVec (G ^ k) (e 0) j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (ih j) (hG i j)
      _ = Matrix.mulVec G (Matrix.mulVec (G ^ k) (e 0)) i := rfl
      _ = Matrix.mulVec (G ^ (k + 1)) (e 0) i := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]

/-- Total consensus-optimality gap bound
$\|\mathbf{x} - \mathbf{1}_n \otimes x^*\| \le e_0 + e_2$. -/
theorem norm_sub_consensusVec_le_errorVec_add {n m : ℕ}
    (xstar : EuclideanSpace ℝ (Fin m)) (st : AgentState n m × AgentState n m) :
    ‖st.1 - consensusVec n xstar‖ ≤ errorVec xstar st 0 + errorVec xstar st 2 := by
  have hsplit : st.1 - consensusVec n xstar =
      (st.1 - consensusVec n (agentAvg st.1)) +
        consensusVec n (agentAvg st.1 - xstar) := by
    ext r
    simp [sub_eq_add_neg]
  calc
    ‖st.1 - consensusVec n xstar‖
        ≤ ‖st.1 - consensusVec n (agentAvg st.1)‖ +
          ‖consensusVec n (agentAvg st.1 - xstar)‖ := by
            rw [hsplit]
            exact norm_add_le _ _
    _ = errorVec xstar st 0 + errorVec xstar st 2 := by
        rw [errorVec_zero_apply, errorVec_two_apply, norm_consensusVec_eq]

/-- **R-linear convergence from a $3 \times 3$ comparison matrix with $\rho(G) < 1$**:
if $0 \le \mathbf{e}^k \le G^k \mathbf{e}^0$ for all $k$ and $\rho(G) < 1$, then
$\|\mathbf{x}^k - \mathbf{1}_n \otimes x^*\| = O(\theta^k)$ for every $\theta > \rho(G)$, and in
particular $\|\mathbf{x}^k - \mathbf{1}_n \otimes x^*\| \le C \rho^k$ for some $\rho \in (0, 1)$
and $C \ge 0$. -/
theorem norm_sub_consensusVec_le_of_errorVec_le_pow {n m : ℕ}
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG_lt : G.perronRoot < 1)
    {xstar : EuclideanSpace ℝ (Fin m)}
    {seq : ℕ → AgentState n m × AgentState n m}
    (hbound : ∀ k i, 0 ≤ errorVec xstar (seq k) i ∧
      errorVec xstar (seq k) i ≤ Matrix.mulVec (G ^ k) (errorVec xstar (seq 0)) i) :
    (∀ θ > G.perronRoot, ∃ C ≥ 0, ∀ k : ℕ,
      ‖(seq k).1 - consensusVec n xstar‖ ≤ C * θ ^ k) ∧
    (∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ k : ℕ,
      ‖(seq k).1 - consensusVec n xstar‖ ≤ C * ρ ^ k) := by
  have hrate : ∀ θ > G.perronRoot, ∃ C ≥ 0, ∀ k : ℕ,
      ‖(seq k).1 - consensusVec n xstar‖ ≤ C * θ ^ k := by
    intro θ hθ
    obtain ⟨C₀, hC₀_pos, ρ₀, hρ₀, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
    let S₀ : ℝ := ∑ j : Fin 3, errorVec xstar (seq 0) j
    have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun j _ ↦ errorVec_nonneg xstar (seq 0) j
    refine ⟨2 * C₀ * S₀, by positivity, fun k ↦ ?_⟩
    have hρ_pow : ρ₀ ^ k ≤ θ ^ k := pow_le_pow_left₀ hρ₀.1.le hρ₀.2.le k
    have hcoord : ∀ i : Fin 3, errorVec xstar (seq k) i ≤ (C₀ * S₀) * θ ^ k := fun i ↦ by
      calc
        errorVec xstar (seq k) i ≤ Matrix.mulVec (G ^ k) (errorVec xstar (seq 0)) i :=
          (hbound k i).2
        _ = ∑ j : Fin 3, (G ^ k) i j * errorVec xstar (seq 0) j := rfl
        _ ≤ ∑ j : Fin 3, |(G ^ k) i j| * errorVec xstar (seq 0) j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (errorVec_nonneg xstar (seq 0) j)
        _ ≤ ∑ j : Fin 3, (C₀ * ρ₀ ^ k) * errorVec xstar (seq 0) j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (hpow k i j) (errorVec_nonneg xstar (seq 0) j)
        _ = (C₀ * S₀) * ρ₀ ^ k := by
            rw [← Finset.mul_sum]
            dsimp only [S₀]
            ring
        _ ≤ (C₀ * S₀) * θ ^ k :=
            mul_le_mul_of_nonneg_left hρ_pow (mul_nonneg hC₀_pos.le hS₀)
    calc
      ‖(seq k).1 - consensusVec n xstar‖
          ≤ errorVec xstar (seq k) 0 + errorVec xstar (seq k) 2 :=
            norm_sub_consensusVec_le_errorVec_add xstar (seq k)
      _ ≤ (C₀ * S₀) * θ ^ k + (C₀ * S₀) * θ ^ k := add_le_add (hcoord 0) (hcoord 2)
      _ = (2 * C₀ * S₀) * θ ^ k := by ring
  let θ₁ : ℝ := (G.perronRoot + 1) / 2
  have hρ_nonneg : 0 ≤ G.perronRoot := Matrix.perronRoot_nonneg G
  have hθ₁_gt : G.perronRoot < θ₁ := by dsimp only [θ₁]; linarith
  have hθ₁_mem : θ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [θ₁]; linarith, by dsimp only [θ₁]; linarith⟩
  obtain ⟨C₁, hC₁, hbound₁⟩ := hrate θ₁ hθ₁_gt
  exact ⟨hrate, ⟨θ₁, hθ₁_mem, C₁, hC₁, hbound₁⟩⟩

/-- **Direct Perron-root R-linear convergence for irreducible $3 \times 3$ comparison matrices**:
if $G$ is entrywise nonnegative and irreducible, and $0 \le \mathbf{e}^k \le G^k \mathbf{e}^0$ for
all $k$, then $\rho(G) > 0$ and there exists $C \ge 0$ such that
$\|\mathbf{x}^k - \mathbf{1}_n \otimes x^*\| \le C \rho(G)^k$ for all $k \ge 0$. -/
theorem norm_sub_consensusVec_le_perronRoot_pow_of_isIrreducible {n m : ℕ}
    {G : Matrix (Fin 3) (Fin 3) ℝ}
    (hG_nonneg : ∀ i j, 0 ≤ G i j) (hG_irr : G.IsIrreducible)
    {xstar : EuclideanSpace ℝ (Fin m)}
    {seq : ℕ → AgentState n m × AgentState n m}
    (hbound : ∀ k i, 0 ≤ errorVec xstar (seq k) i ∧
      errorVec xstar (seq k) i ≤ Matrix.mulVec (G ^ k) (errorVec xstar (seq 0)) i) :
    0 < G.perronRoot ∧
    ∃ C ≥ 0, ∀ k : ℕ,
      ‖(seq k).1 - consensusVec n xstar‖ ≤ C * G.perronRoot ^ k := by
  obtain ⟨r, hr_pos, hr_eq, v, _, hv_pos, _, hGv, _, _⟩ :=
    hG_irr.exists_normalized_perron_eigenvectors
  have hG_pow_v : ∀ k : ℕ, Matrix.mulVec (G ^ k) v = (r ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hGv, smul_smul, ← pow_succ]
  have hG_pow_nonneg : ∀ k : ℕ, ∀ i j : Fin 3, 0 ≤ (G ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hG_nonneg m j)
  let c : ℝ := ∑ j : Fin 3, errorVec xstar (seq 0) j / v j
  have hc_nonneg : 0 ≤ c :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (errorVec_nonneg xstar (seq 0) j) (hv_pos j).le
  have he0_le : ∀ j : Fin 3, errorVec xstar (seq 0) j ≤ c * v j := fun j ↦ by
    have hj_le : errorVec xstar (seq 0) j / v j ≤ c :=
      Finset.single_le_sum (fun m _ ↦ div_nonneg (errorVec_nonneg xstar (seq 0) m) (hv_pos m).le)
        (Finset.mem_univ j)
    calc
      errorVec xstar (seq 0) j
          = (errorVec xstar (seq 0) j / v j) * v j := by
            field_simp [(hv_pos j).ne']
      _ ≤ c * v j := mul_le_mul_of_nonneg_right hj_le (hv_pos j).le
  have hcoord : ∀ (k : ℕ) (i : Fin 3),
      errorVec xstar (seq k) i ≤ c * (r ^ k * v i) := fun k i ↦ by
    calc
      errorVec xstar (seq k) i
          ≤ Matrix.mulVec (G ^ k) (errorVec xstar (seq 0)) i := (hbound k i).2
      _ = ∑ j : Fin 3, (G ^ k) i j * errorVec xstar (seq 0) j := rfl
      _ ≤ ∑ j : Fin 3, (G ^ k) i j * (c * v j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (he0_le j) (hG_pow_nonneg k i j)
      _ = c * Matrix.mulVec (G ^ k) v i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = c * (r ^ k * v i) := by rw [hG_pow_v k]; rfl
  refine ⟨hr_eq ▸ hr_pos, c * (v 0 + v 2),
    mul_nonneg hc_nonneg (add_pos (hv_pos 0) (hv_pos 2)).le, fun k ↦ ?_⟩
  calc
    ‖(seq k).1 - consensusVec n xstar‖
        ≤ errorVec xstar (seq k) 0 + errorVec xstar (seq k) 2 :=
          norm_sub_consensusVec_le_errorVec_add xstar (seq k)
    _ ≤ c * (r ^ k * v 0) + c * (r ^ k * v 2) := add_le_add (hcoord k 0) (hcoord k 2)
    _ = (c * (v 0 + v 2)) * G.perronRoot ^ k := by
        rw [← hr_eq]
        ring

end IteratedConvergence

section MainConvergenceTheorems

/-- **Theorem 1 (spectral-radius form)**:
suppose $W_1, W_2$ are primitive and doubly stochastic with
$\sigma_1 = \|W_1 - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| \in (0, 1)$ and
$\sigma_2 = \|W_2 - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| \in (0, 1)$, $F$ is $\mu$-strongly
convex ($\mu > 0$), each $f_i$ has $l_i$-Lipschitz gradient, and $\alpha > 0$, $\beta \ge 0$
satisfy $\rho(G_1(\alpha, \beta)) < 1$. Then $F$ has a unique global minimizer $x^*$,
$\rho(G_1(\alpha, \beta)) \in (0, 1)$, and for every initialization $\mathbf{x}^0$, the CTA-UGT
iterates $\mathbf{x}^k$ converge R-linearly to $\mathbf{1}_n \otimes x^*$ at rate
$O(\rho(G_1(\alpha, \beta))^k)$. -/
theorem ctaUGT_linear_convergence_of_perronRoot_lt_one {n m : ℕ} [NeZero n] [NeZero m]
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (_hW₁_prim : W₁.IsPrimitive)
    (_hW₂_prim : W₂.IsPrimitive)
    (hσ₁ : ‖W₁ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    (_hσ₂ : ‖W₂ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0} {α β : ℝ}
    (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hρ : (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot < 1) :
    (∃! xstar, IsMinOn (globalObj f) Set.univ xstar) ∧
    (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ xstar, IsMinOn (globalObj f) Set.univ xstar →
      ∀ x₀ : AgentState n m,
        ∃ C ≥ 0, ∀ k : ℕ,
          ‖(ctaUGTSeq W₁ W₂ grad α β x₀ k).1 - consensusVec n xstar‖ ≤
            C * (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
              (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ^ k := by
  have hμlBar : μ ≤ avgSmoothConst l := mu_le_avgSmoothConst_of_neZero hF hf hl
  have hμl : μ ≤ maxSmoothConst l := hμlBar.trans (avgSmoothConst_le_maxSmoothConst l)
  have hlMax_pos : 0 < maxSmoothConst l := lt_of_lt_of_le hμ hμl
  have hG_nonneg := matrixG1_nonneg (lBar := avgSmoothConst l) (μ := μ)
    (norm_nonneg (W₁ - avgMat n)) (norm_nonneg (W₂ - avgMat n)) hlMax_pos.le hα.le hβ
  have hG_irr := matrixG1_isIrreducible (lBar := avgSmoothConst l) (μ := μ)
    hσ₁.1 (norm_nonneg (W₂ - avgMat n)) hlMax_pos hα hβ
  have hρ_pos : 0 < (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot :=
    Matrix.perronRoot_pos_of_isIrreducible hG_irr
  refine ⟨existsUnique_isMinOn_of_strongConvexOn hμ hF, ⟨hρ_pos, hρ⟩, fun xstar hxstar x₀ ↦ ?_⟩
  have hpow := errorVec_le_pow_mulVec hG_nonneg
    (fun k i ↦ errorVec_nonneg xstar (ctaUGTSeq W₁ W₂ grad α β x₀ k) i)
    (fun k i ↦ ctaUGT_errorVec_succ_le hW₁ hW₂ hμ hμlBar hF hf hl hxstar hα.le hβ x₀ k i)
  exact (norm_sub_consensusVec_le_perronRoot_pow_of_isIrreducible hG_nonneg hG_irr hpow).2

/-- **Theorem 1 (explicit step-size form)**:
under Assumption 1 and Assumption 2, whenever
$0 \le \beta < \frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$ and
$0 < \alpha < \mathrm{ctaAlphaUpperBound}(\sigma_1, \sigma_2, l, \mu, \beta)$, we have
$\rho(G_1(\alpha, \beta)) < 1$ and the CTA-UGT iterates $\mathbf{x}^k$ converge R-linearly to
$\mathbf{1}_n \otimes x^*$ at rate $O(\rho(G_1(\alpha, \beta))^k)$. -/
theorem ctaUGT_linear_convergence {n m : ℕ} [NeZero n] [NeZero m]
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (hW₁_prim : W₁.IsPrimitive)
    (hW₂_prim : W₂.IsPrimitive)
    (hσ₁ : ‖W₁ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    (hσ₂ : ‖W₂ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0} {α β : ℝ}
    (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    (hβ₀ : 0 ≤ β)
    (hβ : β < betaUpperBound ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖)
    (hα₀ : 0 < α)
    (hα : α < ctaAlphaUpperBound ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖ (maxSmoothConst l) μ β) :
    (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot < 1 ∧
    (∃! xstar, IsMinOn (globalObj f) Set.univ xstar) ∧
    (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ xstar, IsMinOn (globalObj f) Set.univ xstar →
      ∀ x₀ : AgentState n m,
        ∃ C ≥ 0, ∀ k : ℕ,
          ‖(ctaUGTSeq W₁ W₂ grad α β x₀ k).1 - consensusVec n xstar‖ ≤
            C * (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
              (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ^ k := by
  have hμlBar : μ ≤ avgSmoothConst l := mu_le_avgSmoothConst_of_neZero hF hf hl
  have hlBarl : avgSmoothConst l ≤ maxSmoothConst l := avgSmoothConst_le_maxSmoothConst l
  have hρ : (matrixG1 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot < 1 :=
    matrixG1_perronRoot_lt_one hσ₁ hσ₂ hμ hμlBar hlBarl hβ₀ hβ hα₀ hα
  exact ⟨hρ, ctaUGT_linear_convergence_of_perronRoot_lt_one hW₁ hW₂ hW₁_prim hW₂_prim
    hσ₁ hσ₂ hμ hF hf hl hα₀ hβ₀ hρ⟩

/-- **Theorem 2 (spectral-radius form)**:
suppose $W_1, W_2$ are primitive and doubly stochastic with
$\sigma_1 = \|W_1 - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| \in (0, 1)$ and
$\sigma_2 = \|W_2 - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| \in (0, 1)$, $F$ is $\mu$-strongly
convex ($\mu > 0$), each $f_i$ has $l_i$-Lipschitz gradient, and $\alpha > 0$, $\beta \ge 0$
satisfy $\rho(G_2(\alpha, \beta)) < 1$. Then $F$ has a unique global minimizer $x^*$,
$\rho(G_2(\alpha, \beta)) \in (0, 1)$, and for every initialization $\mathbf{x}^0$, the ATC-UGT
iterates $\mathbf{x}^k$ converge R-linearly to $\mathbf{1}_n \otimes x^*$ at rate
$O(\rho(G_2(\alpha, \beta))^k)$. -/
theorem atcUGT_linear_convergence_of_perronRoot_lt_one {n m : ℕ} [NeZero n] [NeZero m]
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (_hW₁_prim : W₁.IsPrimitive)
    (_hW₂_prim : W₂.IsPrimitive)
    (hσ₁ : ‖W₁ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    (_hσ₂ : ‖W₂ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0} {α β : ℝ}
    (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hρ : (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot < 1) :
    (∃! xstar, IsMinOn (globalObj f) Set.univ xstar) ∧
    (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ xstar, IsMinOn (globalObj f) Set.univ xstar →
      ∀ x₀ : AgentState n m,
        ∃ C ≥ 0, ∀ k : ℕ,
          ‖(atcUGTSeq W₁ W₂ grad α β x₀ k).1 - consensusVec n xstar‖ ≤
            C * (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
              (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ^ k := by
  have hμlBar : μ ≤ avgSmoothConst l := mu_le_avgSmoothConst_of_neZero hF hf hl
  have hμl : μ ≤ maxSmoothConst l := hμlBar.trans (avgSmoothConst_le_maxSmoothConst l)
  have hlMax_pos : 0 < maxSmoothConst l := lt_of_lt_of_le hμ hμl
  have hG_nonneg := matrixG2_nonneg (lBar := avgSmoothConst l) (μ := μ)
    (norm_nonneg (W₁ - avgMat n)) (norm_nonneg (W₂ - avgMat n)) hlMax_pos.le hα.le hβ
  have hG_irr := matrixG2_isIrreducible (lBar := avgSmoothConst l) (μ := μ)
    hσ₁.1 (norm_nonneg (W₂ - avgMat n)) hlMax_pos hα hβ
  have hρ_pos : 0 < (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot :=
    Matrix.perronRoot_pos_of_isIrreducible hG_irr
  refine ⟨existsUnique_isMinOn_of_strongConvexOn hμ hF, ⟨hρ_pos, hρ⟩, fun xstar hxstar x₀ ↦ ?_⟩
  have hpow := errorVec_le_pow_mulVec hG_nonneg
    (fun k i ↦ errorVec_nonneg xstar (atcUGTSeq W₁ W₂ grad α β x₀ k) i)
    (fun k i ↦ atcUGT_errorVec_succ_le hW₁ hW₂ hμ hμlBar hF hf hl hxstar hα.le hβ x₀ k i)
  exact (norm_sub_consensusVec_le_perronRoot_pow_of_isIrreducible hG_nonneg hG_irr hpow).2

/-- **Theorem 2 (explicit step-size form)**:
under Assumption 1 and Assumption 2, whenever
$0 \le \beta < \frac{(1-\sigma_1)(1-\sigma_2)}{\sigma_1(1+\sigma_2)}$ and
$0 < \alpha < \mathrm{atcAlphaUpperBound}(\sigma_1, \sigma_2, l, \mu, \beta)$, we have
$\rho(G_2(\alpha, \beta)) < 1$ and the ATC-UGT iterates $\mathbf{x}^k$ converge R-linearly to
$\mathbf{1}_n \otimes x^*$ at rate $O(\rho(G_2(\alpha, \beta))^k)$. -/
theorem atcUGT_linear_convergence {n m : ℕ} [NeZero n] [NeZero m]
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (hW₁_prim : W₁.IsPrimitive)
    (hW₂_prim : W₂.IsPrimitive)
    (hσ₁ : ‖W₁ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    (hσ₂ : ‖W₂ - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : ℝ} {l : Fin n → ℝ≥0} {α β : ℝ}
    (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ (globalObj f))
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x)
    (hl : ∀ i, LipschitzWith (l i) (grad i))
    (hβ₀ : 0 ≤ β)
    (hβ : β < betaUpperBound ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖)
    (hα₀ : 0 < α)
    (hα : α < atcAlphaUpperBound ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖ (maxSmoothConst l) μ β) :
    (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot < 1 ∧
    (∃! xstar, IsMinOn (globalObj f) Set.univ xstar) ∧
    (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ xstar, IsMinOn (globalObj f) Set.univ xstar →
      ∀ x₀ : AgentState n m,
        ∃ C ≥ 0, ∀ k : ℕ,
          ‖(atcUGTSeq W₁ W₂ grad α β x₀ k).1 - consensusVec n xstar‖ ≤
            C * (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
              (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot ^ k := by
  have hμlBar : μ ≤ avgSmoothConst l := mu_le_avgSmoothConst_of_neZero hF hf hl
  have hlBarl : avgSmoothConst l ≤ maxSmoothConst l := avgSmoothConst_le_maxSmoothConst l
  have hρ : (matrixG2 ‖W₁ - avgMat n‖ ‖W₂ - avgMat n‖
      (maxSmoothConst l) (avgSmoothConst l) μ α β).perronRoot < 1 :=
    matrixG2_perronRoot_lt_one hσ₁ hσ₂ hμ hμlBar hlBarl hβ₀ hβ hα₀ hα
  exact ⟨hρ, atcUGT_linear_convergence_of_perronRoot_lt_one hW₁ hW₂ hW₁_prim hW₂_prim
    hσ₁ hσ₂ hμ hF hf hl hα₀ hβ₀ hρ⟩

end MainConvergenceTheorems

section ConcreteWitness

private lemma opNorm_fin_two_symmetric_diff :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    ‖W - avgMat 2‖ = 1 / 2 := by
  intro W
  set D : Matrix (Fin 2) (Fin 2) ℝ := W - avgMat 2
  have hD_entries : D 0 0 = 1 / 4 ∧ D 0 1 = -(1 / 4) ∧
      D 1 0 = -(1 / 4) ∧ D 1 1 = 1 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [D, W, avgMat_apply]
  have hupper : ‖D‖ ≤ 1 / 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hD_entries.1, hD_entries.2.1, hD_entries.2.2.1, hD_entries.2.2.2,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hlower : 1 / 2 ≤ ‖D‖ := by
    let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    have hv0_norm : ‖v0‖ = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      norm_num [v0]
    have hDv0_norm :
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (Matrix.mulVec D v0)‖ = (1 / 2) * Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      change ‖Matrix.mulVec D (WithLp.ofLp v0) 0‖ ^ 2 +
        ‖Matrix.mulVec D (WithLp.ofLp v0) 1‖ ^ 2 = (1 / 2) ^ 2 * 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hD_entries.1, hD_entries.2.1, hD_entries.2.2.1, hD_entries.2.2.2, v0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hbound := Matrix.l2_opNorm_mulVec D v0
    rw [hDv0_norm, hv0_norm] at hbound
    exact le_of_mul_le_mul_right hbound (Real.sqrt_pos.mpr (by norm_num))
  exact le_antisymm hupper hlower

/-- **Non-degenerate intended-domain witness**:
on the $n = 2$ agent network with $m = 2$ ambient dimension, primitive doubly stochastic mixing
matrix $W_1 = W_2 = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ ($\sigma_1 = \sigma_2 =
1/2 \in (0, 1)$), heterogeneous quadratic local costs $f_0(x) = \frac{1}{2}\|x\|^2$ and
$f_1(x) = \|x - e_0\|^2$ ($\mu = 1$, $l = \max\{1, 2\} = 2$), and explicit step sizes
$\beta = 1/8$, $\alpha = 1/32$, every hypothesis of Theorems 1 and 2 holds simultaneously and
both CTA-UGT and ATC-UGT converge R-linearly to the unique minimizer $x^* = \frac{2}{3} e_0$. -/
theorem ugt_concrete_quadratic_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
      if i = 0 then (1 / 2 : ℝ) * ‖x‖ ^ 2 else ‖x - e₀‖ ^ 2
    let grad : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
      if i = 0 then x else (2 : ℝ) • (x - e₀)
    let l : Fin 2 → ℝ≥0 := ![1, 2]
    let β : ℝ := 1 / 8
    let α : ℝ := 1 / 32
    W ∈ doublyStochastic ℝ (Fin 2) ∧
    W.IsPrimitive ∧
    ‖W - avgMat 2‖ = 1 / 2 ∧
    ‖W - avgMat 2‖ ∈ Set.Ioo (0 : ℝ) 1 ∧
    StrongConvexOn Set.univ 1 (globalObj f) ∧
    (∀ i x, HasGradientAt (f i) (grad i x) x) ∧
    (∀ i, LipschitzWith (l i) (grad i)) ∧
    β < betaUpperBound (1 / 2) (1 / 2) ∧
    α < min (ctaAlphaUpperBound (1 / 2) (1 / 2) 2 1 (1 / 8))
      (atcAlphaUpperBound (1 / 2) (1 / 2) 2 1 (1 / 8)) ∧
    (∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ k : ℕ,
      ‖(ctaUGTSeq W W grad α β 0 k).1 - consensusVec 2 ((2 / 3 : ℝ) • e₀)‖ ≤ C * ρ ^ k) ∧
    (∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ k : ℕ,
      ‖(atcUGTSeq W W grad α β 0 k).1 - consensusVec 2 ((2 / 3 : ℝ) • e₀)‖ ≤ C * ρ ^ k) := by
  intro W e₀ f grad l β α
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W]
    · fin_cases i <;> norm_num [W, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [W, Fin.sum_univ_two]
  have hW_prim : W.IsPrimitive := by
    refine ⟨fun i j ↦ ?_, 1, by omega, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W]
    · fin_cases i <;> fin_cases j <;> norm_num [W]
  have hσ_eq : ‖W - avgMat 2‖ = 1 / 2 := opNorm_fin_two_symmetric_diff
  have hσ_mem : ‖W - avgMat 2‖ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hσ_eq]
    exact ⟨by norm_num, by norm_num⟩
  have hgrad : ∀ i x, HasGradientAt (f i) (grad i x) x := by
    intro i x
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, f, grad]
      exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq x)
    · simp only [Fin.mk_one, h10, ↓reduceIte, f, grad]
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - e₀)
          (ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id x).sub_const e₀
      have hhalf : HasFDerivAt
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘
            fun y : EuclideanSpace ℝ (Fin 2) ↦ y - e₀)
          ((innerSL ℝ (x - e₀)).comp (ContinuousLinearMap.id ℝ _)) x :=
        (hasFDerivAt_half_norm_sq (x - e₀)).comp x hsub
      have hmul := hhalf.const_smul (2 : ℝ)
      have hfn : (2 : ℝ) • ((fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘
          fun y : EuclideanSpace ℝ (Fin 2) ↦ y - e₀) =
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - e₀‖ ^ 2) := by
        ext y
        simp
      have hclm : (2 : ℝ) • ((innerSL ℝ (x - e₀)).comp (ContinuousLinearMap.id ℝ _)) =
          innerSL ℝ ((2 : ℝ) • (x - e₀)) := by
        ext v
        simp
      rw [hfn, hclm] at hmul
      exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hmul
  have hlip : ∀ i, LipschitzWith (l i) (grad i) := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, l, grad, Matrix.cons_val_zero]
      exact LipschitzWith.id
    · simp only [Fin.mk_one, h10, ↓reduceIte, l, grad,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      norm_num
  have hF_sc : StrongConvexOn Set.univ 1 (globalObj f) := by
    refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hasGradientAt_globalObj' hgrad z)).mpr fun x _ y _ ↦ ?_
    have hgdiff : globalGrad grad y - globalGrad grad x = (3 / 2 : ℝ) • (y - x) := by
      simp only [globalGrad_def, Fin.sum_univ_two, grad, h10, ↓reduceIte]
      module
    rw [hgdiff, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, one_mul]
    nlinarith [sq_nonneg ‖y - x‖]
  have hl_max : maxSmoothConst l = 2 := by
    rw [maxSmoothConst_def]
    have hsup : (Finset.univ.sup l) = 2 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · fin_cases i <;> norm_num [l]
      · exact Finset.le_sup (f := l) (Finset.mem_univ (1 : Fin 2))
    rw [hsup]
    norm_num
  have hβ_lt : β < betaUpperBound (1 / 2) (1 / 2) := by
    norm_num [β, betaUpperBound_def]
  have hα_lt : α < min (ctaAlphaUpperBound (1 / 2) (1 / 2) 2 1 (1 / 8))
      (atcAlphaUpperBound (1 / 2) (1 / 2) 2 1 (1 / 8)) := by
    refine lt_min ?_ ?_
    · rw [ctaAlphaUpperBound_def]
      refine lt_min (by norm_num [α]) ?_
      have hsqrt : (19 / 4 : ℝ) < Real.sqrt (47 / 2) :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      dsimp only [α]
      linarith
    · rw [atcAlphaUpperBound_def]
      refine lt_min (by norm_num [α]) ?_
      have hsqrt : (23 / 8 : ℝ) < Real.sqrt 10 :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      dsimp only [α]
      linarith
  have hβ_lt_W : β < betaUpperBound ‖W - avgMat 2‖ ‖W - avgMat 2‖ := by
    rw [hσ_eq]; exact hβ_lt
  have hα_cta : α < ctaAlphaUpperBound ‖W - avgMat 2‖ ‖W - avgMat 2‖ (maxSmoothConst l) 1 β := by
    rw [hσ_eq, hl_max]
    exact lt_of_lt_of_le hα_lt (min_le_left _ _)
  have hα_atc : α < atcAlphaUpperBound ‖W - avgMat 2‖ ‖W - avgMat 2‖ (maxSmoothConst l) 1 β := by
    rw [hσ_eq, hl_max]
    exact lt_of_lt_of_le hα_lt (min_le_right _ _)
  have hxstar_min : IsMinOn (globalObj f) Set.univ ((2 / 3 : ℝ) • e₀) := by
    have hF_conv : ConvexOn ℝ Set.univ (globalObj f) :=
      hF_sc.convexOn (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r))
    refine (isMinOn_iff_gradient_eq_zero_of_convexOn hF_conv
      (hasGradientAt_globalObj' hgrad) ((2 / 3 : ℝ) • e₀)).mpr ?_
    simp only [globalGrad_def, Fin.sum_univ_two, grad, h10, ↓reduceIte]
    module
  obtain ⟨_, _, hcta_mem, hcta_conv⟩ := ctaUGT_linear_convergence hW_ds hW_ds hW_prim hW_prim
    hσ_mem hσ_mem zero_lt_one hF_sc hgrad hlip (by norm_num [β]) hβ_lt_W (by norm_num [α]) hα_cta
  obtain ⟨_, _, hatc_mem, hatc_conv⟩ := atcUGT_linear_convergence hW_ds hW_ds hW_prim hW_prim
    hσ_mem hσ_mem zero_lt_one hF_sc hgrad hlip (by norm_num [β]) hβ_lt_W (by norm_num [α]) hα_atc
  exact ⟨hW_ds, hW_prim, hσ_eq, hσ_mem, hF_sc, hgrad, hlip, hβ_lt, hα_lt,
    ⟨_, hcta_mem, hcta_conv _ hxstar_min 0⟩, ⟨_, hatc_mem, hatc_conv _ hxstar_min 0⟩⟩

end ConcreteWitness

end

end

end Papers.arxiv_2202_09804

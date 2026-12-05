module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957, https://arxiv.org/abs/2203.02957. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02957.Defs
public import Papers.arxiv_2203_02957.SubdiffKL
public import Papers.arxiv_2203_02957.AlgorithmProps
public import Papers.arxiv_2203_02957.NewtonBounds
public import Papers.arxiv_2203_02957.ObjectiveConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global and $R$-Linear Iterate Convergence and Regularization Bound (`arXiv:2203.02957`)

Formalization of Section 4.3 (Theorem 4.1 and Lemma 4.6) of Yuqia Wu, Shaohua Pan, and
Xiaoqi Yang, *"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957`:
- Theorem 4.1: finite length $\sum_{k=0}^\infty \|x^{k+1} - x^k\| < \infty$,
  global convergence of $\{x^k\}$ to an $L$-type stationary point $x^*$ under Assumptions 1–2 and
  the KL property, and $R$-linear convergence rate under the KL property of exponent $1/2$ at $x^*$.
- Lemma 4.6: regularization shift bound $\zeta_k \le c_H \mathrm{dist}(u^k,
  \mathcal{U}^*)$ for all sufficiently large $k$ when $\nabla^2 F_{S_*}(u^*) \succeq 0$.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology Set

/-! ### Helper: Summable Step-Lengths Imply Convergence and Tail Bound -/

/-- A sequence with summable step-lengths in a complete space converges with tail bound. -/
theorem cauchySeq_of_summable_norm_sub {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℕ → E} (hsum : Summable fun k ↦ ‖x (k + 1) - x k‖) :
    ∃ xStar : E, Tendsto x atTop (𝓝 xStar) ∧
      ∀ k : ℕ, ‖x k - xStar‖ ≤ ∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖ := by
  have hcs : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa only [dist_eq_norm, norm_sub_rev] using hsum)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨xStar, hxStar, fun k ↦ ?_⟩
  have hshift : Summable fun j : ℕ ↦ ‖x (k + j + 1) - x (k + j)‖ := by
    have := hsum.comp_injective (add_right_injective k)
    simpa only [Function.comp_def, Nat.add_comm k] using this
  have hpart : ∀ N : ℕ, ‖x k - x (k + N)‖ ≤ ∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      calc ‖x k - x (k + (N + 1))‖
          = ‖(x k - x (k + N)) + (x (k + N) - x (k + N + 1))‖ := by
            congr 1; rw [Nat.add_assoc]; abel
        _ ≤ ‖x k - x (k + N)‖ + ‖x (k + N) - x (k + N + 1)‖ := norm_add_le _ _
        _ = ‖x k - x (k + N)‖ + ‖x (k + N + 1) - x (k + N)‖ := by rw [norm_sub_rev (x (k + N))]
        _ ≤ (∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖) +
              ‖x (k + N + 1) - x (k + N)‖ := by linarith [ih]
        _ = ∑ j ∈ Finset.range (N + 1), ‖x (k + j + 1) - x (k + j)‖ :=
            (Finset.sum_range_succ _ N).symm
  have hlhs : Tendsto (fun N ↦ ‖x k - x (k + N)‖) atTop (𝓝 ‖x k - xStar‖) := by
    have h1 : Tendsto (fun N ↦ x (k + N)) atTop (𝓝 xStar) := by
      simpa only [Function.comp_def, Nat.add_comm k] using hxStar.comp (tendsto_add_atTop_nat k)
    exact (tendsto_const_nhds.sub h1).norm
  have hrhs : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖)
      atTop (𝓝 (∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖)) :=
    hshift.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hpart)

/-! ### Theorem 4.1 (`gconverge`) -/

/-- Theorem 4.1 (i) (`gconverge`): under Assumptions 4.1 and 4.2, if $F$ is a KL function,
then $\sum_{k=0}^\infty \|x^{k+1} - x^k\| < \infty$ and $\{x^k\}_{k \in \mathbb{N}}$ converges
to an $L$-type stationary point $x^*$ of problem (1.1). -/
theorem iterate_summable_and_tendsto_isLStationary {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (hAss2 : seq.CurveRatioCondition)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (fun z ↦ (objective A f q lam z : EReal))) :
    Summable (fun k : ℕ ↦ ‖seq.x (k + 1) - seq.x k‖) ∧
      ∃ xStar : EuclideanSpace ℝ (Fin n),
        Tendsto seq.x atTop (𝓝 xStar) ∧ IsLStationary A f q lam xStar := by
  obtain ⟨FStar, hFStar⟩ := exists_tendsto_objective_seq seq hbdd hq hlam
  obtain ⟨gammaHat, hgamma_pos, hdec⟩ := exists_sufficient_decrease hf hbdd hq hlam hAss1 seq
  obtain ⟨_, _, ⟨K_supp, hK_supp⟩, _⟩ :=
    exists_stable_support_and_eventually_K2 hf hbdd hq hlam hAss1 seq
  rw [HpgSRNSequence.curveRatioCondition_def] at hAss2
  obtain ⟨cMin, hcMin_pos, K_ass2, hK_ass2⟩ := hAss2
  -- Strict decrease F(x^(k+1)) < F(x^k) and Δ_k = F(x^k) - F* > 0
  have hstrict : ∀ k, objective A f q lam (seq.x (k + 1)) < objective A f q lam (seq.x k) := by
    intro k
    have hpos : 0 < ‖seq.x k - seq.xBar k‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (seq.hne k)))
    nlinarith [hdec k]
  have hDelta_pos : ∀ k, 0 < objective A f q lam (seq.x k) - FStar := fun k ↦ by
    have hanti := antitone_objective_seq seq hq
    have hle : FStar ≤ objective A f q lam (seq.x (k + 1)) :=
      le_of_tendsto hFStar ((Filter.eventually_ge_atTop (k + 1)).mono fun j hj ↦ hanti hj)
    linarith [hstrict k]
  -- Uniform KL property on compact clusterSet
  have hΩ_comp := isCompact_clusterSet seq hf hbdd hq hlam
  have hΩ_ne := clusterSet_nonempty seq hf hbdd hq hlam
  have hΩ_const : ∀ x ∈ seq.clusterSet,
      (objective A f q lam x : EReal) = (FStar : EReal) :=
    fun x hx ↦ congrArg ((↑) : ℝ → EReal) (objective_eq_on_clusterSet seq hf hq hFStar x hx)
  have hΩ_kl : ∀ x ∈ seq.clusterSet,
      VariationalAnalysis.HasLocalSubdiffKLAt (fun z ↦ (objective A f q lam z : EReal)) x :=
    fun x _ ↦ hKL x (limitingSubdiff_objective_nonempty (A := A) hf hq hlam x)
  obtain ⟨ε, hε_pos, η, ψ, hKL_unif⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hΩ_const hΩ_kl
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hKL_unif
  obtain ⟨hψ_des, hKL_ineq⟩ := hKL_unif
  have hη_pos : 0 < η := hψ_des.eta_pos
  have hdist_tend := tendsto_infDist_clusterSet hf hbdd hq hlam seq
  obtain ⟨K_d, hK_d⟩ := Metric.tendsto_atTop.1 hdist_tend ε hε_pos
  obtain ⟨K_f, hK_f⟩ := Metric.tendsto_atTop.1 hFStar η hη_pos
  let K₀ : ℕ := max (max K_supp K_ass2) (max K_d K_f)
  -- Key telescoping bound for all k ≥ K₀:
  -- varrho * cMin * ‖x^(k+1) - x^k‖ ≤ ψ(Δ_k) - ψ(Δ_(k+1))
  have htele : ∀ k ≥ K₀,
      varrho * cMin * ‖seq.x (k + 1) - seq.x k‖ ≤
        ψ (objective A f q lam (seq.x k) - FStar) -
          ψ (objective A f q lam (seq.x (k + 1)) - FStar) := by
    intro k hk
    have hk2 : k ∈ seq.K2 := (hK_supp k ((le_max_left K_supp K_ass2).trans
      ((le_max_left _ _).trans hk))).2.2
    have hsw := (seq.mem_K2_iff).1 hk2
    have hcurv := hK_ass2 k ((le_max_right K_supp K_ass2).trans ((le_max_left _ _).trans hk)) hk2
    have hdist_lt : Metric.infDist (seq.x k) seq.clusterSet < ε := by
      have h := hK_d k ((le_max_left K_d K_f).trans ((le_max_right _ _).trans hk))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
    have hΔ_pos := hDelta_pos k
    have hΔ1_pos := hDelta_pos (k + 1)
    have hΔ_lt : objective A f q lam (seq.x k) - FStar < η := by
      have h := hK_f k ((le_max_right K_d K_f).trans ((le_max_right _ _).trans hk))
      rwa [Real.dist_eq, abs_of_pos hΔ_pos] at h
    have hΔ_mem : objective A f q lam (seq.x k) - FStar ∈ Set.Ioo 0 η := ⟨hΔ_pos, hΔ_lt⟩
    have hderiv_pos : 0 < deriv ψ (objective A f q lam (seq.x k) - FStar) :=
      hψ_des.deriv_pos hΔ_mem
    -- KL inequality: 1 ≤ deriv ψ (Δ_k) * ‖r^k‖
    have hKL_k : 1 ≤ deriv ψ (objective A f q lam (seq.x k) - FStar) * ‖seq.r k‖ := by
      have hsub_ne := limitingSubdiff_objective_nonempty (A := A) hf hq hlam (seq.x k)
      have hfor_all : ∀ ξ ∈ VariationalAnalysis.limitingSubdiff
          (fun z ↦ (objective A f q lam z : EReal)) (seq.x k),
          1 ≤ deriv ψ (objective A f q lam (seq.x k) - FStar) * ‖ξ‖ := by
        intro ξ hξ
        have h1 := hKL_ineq (seq.x k) hdist_lt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          (by rw [EReal.toReal_coe]; exact ⟨by linarith, by linarith⟩) ξ hξ
        rwa [EReal.toReal_coe] at h1
      have hinf := (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hsub_ne
        hderiv_pos.le).1 hfor_all
      rwa [infDist_zero_limitingSubdiff_objective (A := A) hf hq hlam (seq.x k)] at hinf
    -- Armijo + Assumption 2: varrho * cMin * ‖r^k‖ * ‖x^(k+1) - x^k‖ ≤ F(x^k) - F(x^(k+1))
    have harm := seq.harmijo k hsw
    dsimp only at harm
    have hstep2 := seq.hstep2 k hsw
    have hx_emb : embedSubspace (seq.supp k) (seq.u k) = seq.x k :=
      embedSubspace_restrictSubspace_eq Subset.rfl
    have hd_emb : embedSubspace (seq.supp k) (seq.dSub k) = seq.d k :=
      embedSubspace_restrictSubspace_eq (seq.hd_supp k hsw)
    have hx1_emb : embedSubspace (seq.supp k) (seq.u k + seq.alpha k • seq.dSub k) =
        seq.x (k + 1) := by
      rw [map_add, map_smul, hx_emb, hd_emb, seq.alpha_def, hstep2]
    have hF_dec : varrho * seq.alpha k * (-⟪seq.r k, seq.dSub k⟫) ≤
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := by
      rw [← hx1_emb, ← hx_emb, objective_embedSubspace A f hq.1 lam,
        objective_embedSubspace A f hq.1 lam, seq.alpha_def]
      linarith
    have hstep_norm : ‖seq.x (k + 1) - seq.x k‖ = seq.alpha k * ‖seq.dSub k‖ := by
      rw [hstep2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (pow_nonneg seq.hβ.1.le _),
        ← seq.alpha_def, (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hk2).1]
    have hF_step : varrho * cMin * ‖seq.x (k + 1) - seq.x k‖ * ‖seq.r k‖ ≤
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := by
      have h1 : varrho * seq.alpha k * (cMin * (‖seq.r k‖ * ‖seq.dSub k‖)) ≤
          varrho * seq.alpha k * (-⟪seq.r k, seq.dSub k⟫) :=
        mul_le_mul_of_nonneg_left hcurv (mul_nonneg seq.hvarrho.1.le (seq.alpha_pos k).le)
      have h2 : varrho * seq.alpha k * (cMin * (‖seq.r k‖ * ‖seq.dSub k‖)) =
          varrho * cMin * (seq.alpha k * ‖seq.dSub k‖) * ‖seq.r k‖ := by ring
      rw [hstep_norm]; linarith
    -- Concavity of ψ: deriv ψ (Δ_k) * (Δ_k - Δ_(k+1)) ≤ ψ(Δ_k) - ψ(Δ_(k+1))
    have hconc := hψ_des.mul_sub_le_sub hΔ1_pos.le (by linarith [hstrict k]) hΔ_lt hΔ_pos
    have hdiff_eq : (objective A f q lam (seq.x k) - FStar) -
        (objective A f q lam (seq.x (k + 1)) - FStar) =
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := by ring
    rw [hdiff_eq] at hconc
    have hr_pos : 0 < ‖seq.r k‖ := norm_r_pos_of_mem_K2 seq hf hbdd hq hlam hk2
    have hdiv : varrho * cMin * ‖seq.x (k + 1) - seq.x k‖ ≤
        (objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1))) / ‖seq.r k‖ :=
      (le_div_iff₀ hr_pos).2 hF_step
    have hinv_le : (‖seq.r k‖)⁻¹ ≤ deriv ψ (objective A f q lam (seq.x k) - FStar) := by
      rw [inv_le_iff_one_le_mul₀' hr_pos]; linarith
    calc varrho * cMin * ‖seq.x (k + 1) - seq.x k‖
        ≤ (objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1))) / ‖seq.r k‖ := hdiv
      _ = (‖seq.r k‖)⁻¹ * (objective A f q lam (seq.x k) - objective A f q lam (seq.x (k +
        1))) := by
          rw [div_eq_inv_mul]
      _ ≤ deriv ψ (objective A f q lam (seq.x k) - FStar) *
            (objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1))) :=
          mul_le_mul_of_nonneg_right hinv_le (by linarith [hstrict k])
      _ ≤ ψ (objective A f q lam (seq.x k) - FStar) -
            ψ (objective A f q lam (seq.x (k + 1)) - FStar) := hconc
  -- Summability of shifted sequence (k ↦ ‖x^(K₀ + k + 1) - x^(K₀ + k)‖)
  have hrc_pos : 0 < varrho * cMin := mul_pos seq.hvarrho.1 hcMin_pos
  have hsum_shift : Summable (fun j : ℕ ↦ ‖seq.x (K₀ + j + 1) - seq.x (K₀ + j)‖) := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c :=
      ψ (objective A f q lam (seq.x K₀) - FStar) / (varrho * cMin)) fun N ↦ ?_
    have hmul_sum : varrho * cMin * ∑ j ∈ Finset.range N, ‖seq.x (K₀ + j + 1) - seq.x (K₀ + j)‖ ≤
        ψ (objective A f q lam (seq.x K₀) - FStar) := by
      rw [Finset.mul_sum]
      have htel : ∑ j ∈ Finset.range N, (ψ (objective A f q lam (seq.x (K₀ + j)) - FStar) -
            ψ (objective A f q lam (seq.x (K₀ + j + 1)) - FStar)) =
          ψ (objective A f q lam (seq.x K₀) - FStar) -
            ψ (objective A f q lam (seq.x (K₀ + N)) - FStar) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring
      have h1 : ∑ j ∈ Finset.range N, varrho * cMin * ‖seq.x (K₀ + j + 1) - seq.x (K₀ + j)‖ ≤
          ∑ j ∈ Finset.range N, (ψ (objective A f q lam (seq.x (K₀ + j)) - FStar) -
            ψ (objective A f q lam (seq.x (K₀ + j + 1)) - FStar)) :=
        Finset.sum_le_sum fun j _ ↦ htele (K₀ + j) (Nat.le_add_right K₀ j)
      have hψ_nn : 0 ≤ ψ (objective A f q lam (seq.x (K₀ + N)) - FStar) := by
        have hΔN_pos := hDelta_pos (K₀ + N)
        have hΔN_lt : objective A f q lam (seq.x (K₀ + N)) - FStar < η := by
          have h := hK_f (K₀ + N) (le_trans (le_max_right K_d K_f)
            (le_trans (le_max_right _ _) (Nat.le_add_right K₀ N)))
          rwa [Real.dist_eq, abs_of_pos hΔN_pos] at h
        exact hψ_des.nonneg ⟨hΔN_pos.le, hΔN_lt⟩
      linarith
    exact (le_div_iff₀' hrc_pos).2 hmul_sum
  have hsum : Summable (fun k : ℕ ↦ ‖seq.x (k + 1) - seq.x k‖) := by
    rw [← summable_nat_add_iff K₀]
    simpa only [Nat.add_comm _ K₀, Nat.add_assoc] using hsum_shift
  obtain ⟨xStar, hxStar_tend, _⟩ := cauchySeq_of_summable_norm_sub hsum
  have hxStar_mem : xStar ∈ seq.clusterSet := by
    rw [seq.mem_clusterSet_iff]
    exact ClusterPt.of_le_nhds hxStar_tend
  exact ⟨hsum, xStar, hxStar_tend, isLStationary_of_mem_clusterSet hf hbdd hq hlam hAss1 seq
    hxStar_mem⟩

/-- Theorem 4.1 (ii) (`gconverge`): under Assumption 4.1, if $\{x^k\}_{k \in \mathbb{N}}$
converges to $x^*$ (e.g. via Theorem 4.1 (i) under Assumption 4.2 and KL) and $F$ has the KL
property of exponent $1/2$ at $x^*$, then $\{x^k\}_{k \in \mathbb{N}}$ converges $R$-linearly
to $x^*$. -/
theorem iterate_rLinear_of_kl_half {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_tend : Tendsto seq.x atTop (𝓝 xStar))
    (hKL_half : VariationalAnalysis.HasSubdiffLojasiewiczAt
      (fun z ↦ (objective A f q lam z : EReal)) xStar (1 / 2)) :
    ∃ C > (0 : ℝ), ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ kHat : ℕ, ∀ k ≥ kHat,
      ‖seq.x k - xStar‖ ≤ C * τ ^ k := by
  -- Every cluster point equals xStar, so clusterSet = {xStar}
  have hcl_singleton : ∀ x ∈ seq.clusterSet, x = xStar := fun x hx ↦ by
    rw [seq.mem_clusterSet_iff] at hx
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := subseq_tendsto_of_neBot hx.neBot
    exact tendsto_nhds_unique hφ_tend (hxStar_tend.comp hφ_mono.tendsto_atTop)
  have hKL_cl : ∀ x ∈ seq.clusterSet,
      VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun z ↦ (objective A f q lam z : EReal)) x (1 / 2) :=
    fun x hx ↦ hcl_singleton x hx ▸ hKL_half
  obtain ⟨FStar, _, ρ, hρ, K_q, hK_q⟩ :=
    objective_qLinear_of_kl_half_on_clusterSet hf hbdd hq hlam hAss1 seq hKL_cl
  obtain ⟨gammaHat, hgamma_pos, hdec⟩ := exists_sufficient_decrease hf hbdd hq hlam hAss1 seq
  obtain ⟨cTilde2, hcTilde2_pos, hr_bd⟩ := exists_norm_r_le_mul_norm_sub hf hbdd hq hlam seq
  obtain ⟨_, _, ⟨K_s, hK_s⟩, _⟩ :=
    exists_stable_support_and_eventually_K2 hf hbdd hq hlam hAss1 seq
  let kHat : ℕ := max K_q K_s
  have hΔ_geom : ∀ j ≥ kHat,
      objective A f q lam (seq.x j) - FStar ≤
        (objective A f q lam (seq.x kHat) - FStar) * ρ ^ (j - kHat) := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      have hstep := (hK_q (kHat + m) (le_trans (le_max_left K_q K_s) (Nat.le_add_right _ _))).2
      calc objective A f q lam (seq.x (kHat + m + 1)) - FStar
          ≤ ρ * (objective A f q lam (seq.x (kHat + m)) - FStar) := hstep
        _ ≤ ρ * ((objective A f q lam (seq.x kHat) - FStar) * ρ ^ m) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_add_right _ _)) hρ.1.le
        _ = (objective A f q lam (seq.x kHat) - FStar) * ρ ^ m * ρ := by ring
  let e : ℝ := (1 - σ) / 2
  have he_pos : 0 < e := by dsimp [e]; linarith [seq.hσ.2]
  have he_ge : (1 / 4 : ℝ) ≤ e := by dsimp [e]; linarith [seq.hσ.2]
  let τ : ℝ := ρ ^ e
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hρ.1 e
  have hτ_lt1 : τ < 1 := Real.rpow_lt_one hρ.1.le hρ.2 he_pos
  have hΔ0_pos : 0 < objective A f q lam (seq.x kHat) - FStar :=
    (hK_q kHat (le_max_left K_q K_s)).1
  let B : ℝ := b₂⁻¹ * cTilde2 ^ (1 - σ) *
    (2 * (objective A f q lam (seq.x kHat) - FStar) / (gammaHat * ρ ^ kHat)) ^ e
  have hB_pos : 0 < B := by
    have hb2 : 0 < b₂ := seq.hb₂
    have hρk : 0 < ρ ^ kHat := pow_pos hρ.1 kHat
    positivity
  -- Bound each step for j ≥ kHat: ‖x^(j+1) - x^j‖ ≤ B * τ^j
  have hstep_le : ∀ j ≥ kHat, ‖seq.x (j + 1) - seq.x j‖ ≤ B * τ ^ j := by
    intro j hj
    have hj2 : j ∈ seq.K2 := (hK_s j ((le_max_right K_q K_s).trans hj)).2.2
    have hsw := (seq.mem_K2_iff).1 hj2
    have hstep2 := seq.hstep2 j hsw
    have hstep_d : ‖seq.x (j + 1) - seq.x j‖ ≤ ‖seq.d j‖ := by
      rw [hstep2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (pow_nonneg seq.hβ.1.le _),
        ← seq.alpha_def]
      calc seq.alpha j * ‖seq.d j‖ ≤ 1 * ‖seq.d j‖ :=
            mul_le_mul_of_nonneg_right (seq.alpha_le_one j) (norm_nonneg _)
        _ = ‖seq.d j‖ := one_mul _
    have hd_r := (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hj2).2
    have hr_x := hr_bd j hj2
    have h1σ_pos : 0 < 1 - σ := by linarith [seq.hσ.2]
    have hd_x : ‖seq.d j‖ ≤ b₂⁻¹ * cTilde2 ^ (1 - σ) * ‖seq.x j - seq.xBar j‖ ^ (1 - σ) := by
      calc ‖seq.d j‖ ≤ b₂⁻¹ * ‖seq.r j‖ ^ (1 - σ) := hd_r
        _ ≤ b₂⁻¹ * (cTilde2 * ‖seq.x j - seq.xBar j‖) ^ (1 - σ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hr_x h1σ_pos.le) (inv_nonneg.2 seq.hb₂.le)
        _ = b₂⁻¹ * cTilde2 ^ (1 - σ) * ‖seq.x j - seq.xBar j‖ ^ (1 - σ) := by
            rw [Real.mul_rpow hcTilde2_pos.le (norm_nonneg _)]; ring
    have hΔj_pos : 0 < objective A f q lam (seq.x j) - FStar :=
      (hK_q j ((le_max_left K_q K_s).trans hj)).1
    have hΔj1_pos : 0 < objective A f q lam (seq.x (j + 1)) - FStar :=
      (hK_q (j + 1) (le_trans (le_max_left K_q K_s) (hj.trans (Nat.le_succ j)))).1
    have hnorm_sq : ‖seq.x j - seq.xBar j‖ ^ 2 ≤
        2 * (objective A f q lam (seq.x j) - FStar) / gammaHat := by
      have h1 := hdec j
      rw [le_div_iff₀ hgamma_pos]; linarith
    have hΔ_ratio : objective A f q lam (seq.x j) - FStar ≤
        (objective A f q lam (seq.x kHat) - FStar) / ρ ^ kHat * ρ ^ j := by
      have h1 := hΔ_geom j hj
      have hpow : ρ ^ (j - kHat) = ρ ^ j / ρ ^ kHat := by
        rw [eq_div_iff (pow_pos hρ.1 kHat).ne', ← pow_add, Nat.sub_add_cancel hj]
      rw [hpow] at h1
      linarith [show (objective A f q lam (seq.x kHat) - FStar) * (ρ ^ j / ρ ^ kHat) =
        (objective A f q lam (seq.x kHat) - FStar) / ρ ^ kHat * ρ ^ j by ring]
    have hnorm_rpow : ‖seq.x j - seq.xBar j‖ ^ (1 - σ) ≤
        (2 * (objective A f q lam (seq.x kHat) - FStar) / (gammaHat * ρ ^ kHat)) ^ e * τ ^ j := by
      have hsq_le : ‖seq.x j - seq.xBar j‖ ^ 2 ≤
          (2 * (objective A f q lam (seq.x kHat) - FStar) / (gammaHat * ρ ^ kHat)) * ρ ^ j := by
        calc ‖seq.x j - seq.xBar j‖ ^ 2
            ≤ 2 * (objective A f q lam (seq.x j) - FStar) / gammaHat := hnorm_sq
          _ ≤ 2 * ((objective A f q lam (seq.x kHat) - FStar) / ρ ^ kHat * ρ ^ j) / gammaHat :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_ratio zero_le_two)
                hgamma_pos.le
          _ = (2 * (objective A f q lam (seq.x kHat) - FStar) / (gammaHat * ρ ^ kHat)) * ρ ^ j := by
              field_simp [hgamma_pos.ne', (pow_pos hρ.1 kHat).ne']
      have hrp := Real.rpow_le_rpow (sq_nonneg _) hsq_le he_pos.le
      have hlhs_eq : (‖seq.x j - seq.xBar j‖ ^ 2) ^ e = ‖seq.x j - seq.xBar j‖ ^ (1 - σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; dsimp [e]; ring
      have hrhs_eq : ((2 * (objective A f q lam (seq.x kHat) - FStar) /
            (gammaHat * ρ ^ kHat)) * ρ ^ j) ^ e =
          (2 * (objective A f q lam (seq.x kHat) - FStar) / (gammaHat * ρ ^ kHat)) ^ e * τ ^ j := by
        have hρk : 0 < ρ ^ kHat := pow_pos hρ.1 kHat
        rw [Real.mul_rpow (by positivity) (pow_nonneg hρ.1.le j)]
        congr 1
        dsimp [τ]
        rw [← Real.rpow_natCast ρ j, ← Real.rpow_mul hρ.1.le, mul_comm (j : ℝ) e,
          Real.rpow_mul hρ.1.le, Real.rpow_natCast]
      rwa [hlhs_eq, hrhs_eq] at hrp
    calc ‖seq.x (j + 1) - seq.x j‖
        ≤ ‖seq.d j‖ := hstep_d
      _ ≤ b₂⁻¹ * cTilde2 ^ (1 - σ) * ‖seq.x j - seq.xBar j‖ ^ (1 - σ) := hd_x
      _ ≤ b₂⁻¹ * cTilde2 ^ (1 - σ) *
            ((2 * (objective A f q lam (seq.x kHat) - FStar) / (gammaHat * ρ ^ kHat)) ^ e *
              τ ^ j) :=
          mul_le_mul_of_nonneg_left hnorm_rpow (by have := seq.hb₂; positivity)
      _ = B * τ ^ j := by dsimp [B]; ring
  -- Summability + geometric tail bound
  have hsum_tail : Summable (fun j : ℕ ↦ ‖seq.x (kHat + j + 1) - seq.x (kHat + j)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ hstep_le (kHat + j) (Nat.le_add_right kHat j)) ?_
    have hgeom : Summable fun j : ℕ ↦ τ ^ j := summable_geometric_of_lt_one hτ_pos.le hτ_lt1
    have hpow : (fun j : ℕ ↦ B * τ ^ (kHat + j)) = fun j : ℕ ↦ (B * τ ^ kHat) * τ ^ j :=
      funext fun j ↦ by rw [pow_add]; ring
    rw [hpow]
    exact hgeom.mul_left _
  have hsum_all : Summable (fun k : ℕ ↦ ‖seq.x (k + 1) - seq.x k‖) := by
    rw [← summable_nat_add_iff kHat]
    simpa only [Nat.add_comm _ kHat, Nat.add_assoc] using hsum_tail
  obtain ⟨xStar', hxStar'_tend, htail_bd⟩ := cauchySeq_of_summable_norm_sub hsum_all
  have hxEq : xStar' = xStar := tendsto_nhds_unique hxStar'_tend hxStar_tend
  subst hxEq
  refine ⟨B / (1 - τ), div_pos hB_pos (sub_pos.2 hτ_lt1), τ, ⟨hτ_pos, hτ_lt1⟩, kHat, fun k hk ↦ ?_⟩
  have hgeom : Summable fun j : ℕ ↦ τ ^ j := summable_geometric_of_lt_one hτ_pos.le hτ_lt1
  have htsum_eq : ∑' j : ℕ, (B * τ ^ k) * τ ^ j = (B / (1 - τ)) * τ ^ k := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hτ_pos.le hτ_lt1]
    ring
  have hle_tsum : ∑' j : ℕ, ‖seq.x (k + j + 1) - seq.x (k + j)‖ ≤
      ∑' j : ℕ, (B * τ ^ k) * τ ^ j := by
    have hshift : Summable fun j : ℕ ↦ ‖seq.x (k + j + 1) - seq.x (k + j)‖ := by
      have := hsum_all.comp_injective (add_right_injective k)
      simpa only [Function.comp_def, Nat.add_comm k] using this
    refine hshift.tsum_le_tsum (fun j ↦ ?_) (hgeom.mul_left _)
    calc ‖seq.x (k + j + 1) - seq.x (k + j)‖
        ≤ B * τ ^ (k + j) := hstep_le (k + j) (hk.trans (Nat.le_add_right k j))
      _ = (B * τ ^ k) * τ ^ j := by rw [pow_add]; ring
  exact (htail_bd k).trans (hle_tsum.trans_eq htsum_eq)

/-! ### Lemma 4.6 (`lemma-zetak`) -/

/-- Projection existence onto the second-order stationary set $\mathcal{U}^*$ inside a small ball
around $u^* \in \mathcal{U}^*$ (helper for Lemma 4.6 and Theorem 4.2). -/
theorem exists_proj_secondOrderStationarySub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    {SStar : Finset (Fin n)} {uStar : EuclideanSpace ℝ SStar}
    (huStar_mem : uStar ∈ secondOrderStationarySub A f q lam SStar)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hball_ne : ∀ u ∈ Metric.closedBall uStar ε, ∀ i : SStar, u.ofLp i ≠ 0)
    {u : EuclideanSpace ℝ SStar} (hu : u ∈ Metric.ball uStar (ε / 2)) :
    ∃ uTilde ∈ secondOrderStationarySub A f q lam SStar,
      uTilde ∈ Metric.closedBall uStar ε ∧
      ‖u - uTilde‖ = Metric.infDist u (secondOrderStationarySub A f q lam SStar) := by
  let UStar := secondOrderStationarySub A f q lam SStar
  let K : Set (EuclideanSpace ℝ SStar) := UStar ∩ Metric.closedBall uStar ε
  have hK_ne : K.Nonempty := ⟨uStar, huStar_mem, Metric.mem_closedBall_self hε_pos.le⟩
  -- K is closed inside the compact closedBall uStar ε
  have hK_closed : IsClosed K := by
    -- Continuity of gradient and hessian on closedBall uStar ε
    have hgrad_cont : ContinuousOn (gradient (objectiveSub A f q lam SStar))
        (Metric.closedBall uStar ε) := fun w hw ↦ by
      have hc2 := contDiffAt_objectiveSub (A := A) hf (q := q) lam SStar (hball_ne w hw)
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam SStar)) w :=
        hc2.fderiv_right (m := 1) (by decide)
      exact (ContinuousAt.comp
        (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SStar)).symm)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SStar)).symm.continuous.continuousAt
        h1.continuousAt).continuousWithinAt
    have hhess_cont : ContinuousOn (hessianSub A f q lam SStar) (Metric.closedBall uStar ε) := by
      intro w hw
      have hc2 := contDiffAt_objectiveSub (A := A) hf (q := q) lam SStar (hball_ne w hw)
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam SStar)) w :=
        hc2.fderiv_right (m := 1) (by decide)
      let e : StrongDual ℝ (EuclideanSpace ℝ SStar) →L[ℝ] EuclideanSpace ℝ SStar :=
        LinearMap.toContinuousLinearMap
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SStar)).symm.toLinearMap
      have hcomp : gradient (objectiveSub A f q lam SStar) =
          e ∘ fderiv ℝ (objectiveSub A f q lam SStar) := rfl
      have hg1 : ContDiffAt ℝ 1 (gradient (objectiveSub A f q lam SStar)) w := by
        rw [hcomp]; exact e.contDiff.contDiffAt.comp w h1
      have hcont : ContinuousAt (hessianSub A f q lam SStar) w := by
        rw [show hessianSub A f q lam SStar = fderiv ℝ (gradient (objectiveSub A f q lam SStar))
          from funext (hessianSub_def A f q lam SStar)]
        exact hg1.continuousAt_fderiv one_ne_zero
      exact hcont.continuousWithinAt
    -- K = {w ∈ closedBall uStar ε | grad w = 0 ∧ ∀ v, 0 ≤ ⟪hess w v, v⟫}
    have hK_eq : K =
        Metric.closedBall uStar ε ∩
          {w | gradient (objectiveSub A f q lam SStar) w = 0} ∩
          ⋂ v : EuclideanSpace ℝ SStar, {w | 0 ≤ ⟪hessianSub A f q lam SStar w v, v⟫} := by
      ext w
      simp only [K, UStar, secondOrderStationarySub_def, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · rintro ⟨⟨_, hg, hh⟩, hcb⟩; exact ⟨⟨hcb, hg⟩, hh⟩
      · rintro ⟨⟨hcb, hg⟩, hh⟩; exact ⟨⟨hball_ne w hcb, hg, hh⟩, hcb⟩
    rw [hK_eq]
    have hcb_cl : IsClosed (Metric.closedBall uStar ε) := Metric.isClosed_closedBall
    -- Use sequential closure inside closedBall
    rw [← isSeqClosed_iff_isClosed]
    intro xs x hxs hx_tend
    have hcb_mem : ∀ j, xs j ∈ Metric.closedBall uStar ε := fun j ↦ (hxs j).1.1
    have hx_cb : x ∈ Metric.closedBall uStar ε :=
      hcb_cl.mem_of_tendsto hx_tend (Eventually.of_forall hcb_mem)
    have hgrad_x : gradient (objectiveSub A f q lam SStar) x = 0 := by
      have ht := (hgrad_cont x hx_cb).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
          (Eventually.of_forall hcb_mem))
      have h0 : Tendsto (fun j ↦ gradient (objectiveSub A f q lam SStar) (xs j)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun j ↦ (hxs j).1.2.symm
      exact tendsto_nhds_unique ht h0
    have hhess_x : ∀ v, 0 ≤ ⟪hessianSub A f q lam SStar x v, v⟫ := fun v ↦ by
      have ht := (hhess_cont x hx_cb).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
          (Eventually.of_forall hcb_mem))
      have hinner_t : Tendsto (fun j ↦ ⟪hessianSub A f q lam SStar (xs j) v, v⟫) atTop
          (𝓝 ⟪hessianSub A f q lam SStar x v, v⟫) :=
        (Tendsto.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ SStar) v).continuous.continuousAt.tendsto)
          ht).inner tendsto_const_nhds
      exact ge_of_tendsto hinner_t (Eventually.of_forall fun j ↦ (Set.mem_iInter.1 (hxs j).2 v))
    exact ⟨⟨hx_cb, hgrad_x⟩, Set.mem_iInter.2 hhess_x⟩
  have hK_comp : IsCompact K := (isCompact_closedBall uStar ε).of_isClosed_subset hK_closed
    Set.inter_subset_right
  obtain ⟨uTilde, huTilde_K, hmin_K⟩ := hK_comp.exists_isMinOn hK_ne
    (continuous_const.dist continuous_id).continuousOn
  refine ⟨uTilde, huTilde_K.1, huTilde_K.2, ?_⟩
  rw [← dist_eq_norm]
  apply le_antisymm
  · rw [Metric.le_infDist ⟨uStar, huStar_mem⟩]
    intro w hw
    by_cases hw_cb : w ∈ Metric.closedBall uStar ε
    · exact hmin_K ⟨hw, hw_cb⟩
    · have hu_dist : dist u uStar < ε / 2 := Metric.mem_ball.1 hu
      have hw_gt : ε < dist w uStar := by
        simpa only [Metric.mem_closedBall, not_le] using hw_cb
      have htri : dist w uStar ≤ dist w u + dist u uStar := dist_triangle w u uStar
      have huT_le : dist u uTilde ≤ dist u uStar :=
        hmin_K ⟨huStar_mem, Metric.mem_closedBall_self hε_pos.le⟩
      rw [dist_comm w u] at htri
      linarith
  · exact Metric.infDist_le_dist_of_mem huTilde_K.1

/-- Lemma 4.6 (`lemma-zetak`): under Assumptions 4.1 and 4.2, if $F$ is a KL function and
$x^*$ is the limit of $\{x^k\}$ with $S_* = \mathrm{supp}(x^*)$, $u^* = x^*_{S_*}$, and
$\nabla^2 F_{S_*}(u^*) \succeq 0$, then there exists $c_H > 0$ such that for all sufficiently
large $k$, $\zeta_k \le c_H \mathrm{dist}(u^k, \mathcal{U}^*)$. -/
theorem exists_zeta_le_mul_infDist {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_tend : Tendsto seq.x atTop (𝓝 xStar))
    (hpsd : ∀ v : EuclideanSpace ℝ (support xStar),
      0 ≤ ⟪hessianSub A f q lam (support xStar) (restrictSubspace (support xStar) xStar) v, v⟫) :
    ∃ cH > (0 : ℝ), ∃ kHat : ℕ, ∀ k ≥ kHat,
      seq.zeta k ≤
        cH * Metric.infDist (restrictSubspace (support xStar) (seq.x k))
          (secondOrderStationarySub A f q lam (support xStar)) := by
  let SStar : Finset (Fin n) := support xStar
  let uStar : EuclideanSpace ℝ SStar := restrictSubspace SStar xStar
  have hxStar_cl : xStar ∈ seq.clusterSet := by
    rw [seq.mem_clusterSet_iff]; exact ClusterPt.of_le_nhds hxStar_tend
  obtain ⟨S0, hS0_ne, ⟨K_supp, hK_supp⟩, hS0_cl⟩ :=
    exists_stable_support_and_eventually_K2 hf hbdd hq hlam hAss1 seq
  have hS_eq : SStar = S0 := hS0_cl xStar hxStar_cl
  have hSStar_ne : SStar.Nonempty := hS_eq ▸ hS0_ne
  have hxStar_ne : xStar ≠ 0 := support_nonempty_iff.1 hSStar_ne
  have hmin_pos : 0 < minAbsNonzero xStar := minAbsNonzero_pos hxStar_ne
  -- xStar is L-stationary, hence 0 ∈ ∂F(x*), hence ∇F_{S*}(u*) = 0, hence u* ∈ U*
  have hxStar_stat : IsLStationary A f q lam xStar :=
    isLStationary_of_mem_clusterSet hf hbdd hq hlam hAss1 seq hxStar_cl
  have hcrit : IsCriticalPoint A f q lam xStar :=
    (isLStationary_iff_isCriticalPoint hf hq hlam xStar).1 hxStar_stat
  have hgrad_uStar : gradient (objectiveSub A f q lam SStar) uStar = 0 := by
    have hinf0 : Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff (fun z ↦ (objective A f q lam z : EReal)) xStar) =
        0 := by
      rw [isCriticalPoint_def] at hcrit
      exact Metric.infDist_zero_of_mem hcrit
    rw [infDist_zero_limitingSubdiff_objective (A := A) hf hq hlam xStar] at hinf0
    exact norm_eq_zero.1 hinf0
  have huStar_mem : uStar ∈ secondOrderStationarySub A f q lam SStar := by
    rw [secondOrderStationarySub_def]
    exact ⟨fun i ↦ by rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2, hgrad_uStar, hpsd⟩
  -- Pick ε = minAbsNonzero xStar / 4 so every point in closedBall uStar ε has |u_i| ≥ minAbs / 2
  let ε : ℝ := minAbsNonzero xStar / 4
  have hε_pos : 0 < ε := by positivity
  have hκ_pos : 0 < minAbsNonzero xStar / 2 := by positivity
  have hball_lb : ∀ u ∈ Metric.closedBall uStar ε, ∀ i : SStar,
      minAbsNonzero xStar / 2 ≤ |u.ofLp i| := fun u hu i ↦ by
    have hdiff : |u.ofLp i - uStar.ofLp i| ≤ ε := by
      have h1 : ‖u - uStar‖ ≤ ε := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
      have h2 := PiLp.norm_apply_le (u - uStar) i
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
      exact h2.trans h1
    have huStar_i : minAbsNonzero xStar ≤ |uStar.ofLp i| := by
      rw [restrictSubspace_apply]; exact minAbsNonzero_le i.2
    have htri := abs_sub_abs_le_abs_sub (uStar.ofLp i) (u.ofLp i)
    rw [abs_sub_comm] at htri
    dsimp [ε] at hdiff; linarith
  have hball_ne : ∀ u ∈ Metric.closedBall uStar ε, ∀ i : SStar, u.ofLp i ≠ 0 := fun u hu i ↦
    abs_pos.1 (lt_of_lt_of_le hκ_pos (hball_lb u hu i))
  -- Hessian Lipschitz constant cH on closedBall uStar ε
  let C_emb : Set (EuclideanSpace ℝ (Fin n)) :=
    embedSubspace SStar '' Metric.closedBall uStar ε
  have hC_emb_comp : IsCompact C_emb :=
    (isCompact_closedBall uStar ε).image (embedSubspace SStar).continuous
  obtain ⟨cH, hcH_pos, hcH_lip⟩ :=
    hessianSub_lipschitz_on_ball (A := A) hf hAss1 hq hlam hκ_pos hC_emb_comp
  have hH_lip_ball : ∀ u₁ ∈ Metric.closedBall uStar ε, ∀ u₂ ∈ Metric.closedBall uStar ε,
      ‖hessianSub A f q lam SStar u₁ - hessianSub A f q lam SStar u₂‖ ≤ cH * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine hcH_lip SStar u₁ u₂ fun τ hτ ↦ ?_
    have hz_cb : u₁ + τ • (u₂ - u₁) ∈ Metric.closedBall uStar ε := by
      have heq : u₁ + τ • (u₂ - u₁) = (1 - τ) • u₁ + τ • u₂ := by module
      rw [heq]
      exact convex_closedBall uStar ε hu₁ hu₂ (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    exact ⟨⟨_, hz_cb, rfl⟩, hball_lb _ hz_cb⟩
  -- Eventually seq.x k is in ball xStar (ε / 2) and supp k = SStar
  have hu_tend : Tendsto (fun k ↦ restrictSubspace SStar (seq.x k)) atTop (𝓝 uStar) :=
    (restrictSubspace SStar).continuous.continuousAt.tendsto.comp hxStar_tend
  obtain ⟨K_b, hK_b⟩ := Metric.tendsto_atTop.1 hu_tend (ε / 2) (half_pos hε_pos)
  let kHat : ℕ := max K_supp K_b
  refine ⟨cH, hcH_pos, kHat, fun k hk ↦ ?_⟩
  have hsupp_k : seq.supp k = SStar := (hK_supp k ((le_max_left _ _).trans hk)).1.trans hS_eq.symm
  let uk : EuclideanSpace ℝ SStar := restrictSubspace SStar (seq.x k)
  have huk_ball : uk ∈ Metric.ball uStar (ε / 2) :=
    Metric.mem_ball.2 (hK_b k ((le_max_right _ _).trans hk))
  have huk_cb : uk ∈ Metric.closedBall uStar ε :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) huk_ball)
  -- Rewrite seq.zeta k to zetaSub ... SStar uk using hsupp_k
  have hzeta_eq : seq.zeta k = zetaSub A f q lam SStar uk := by
    have heq : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (w : EuclideanSpace ℝ (Fin n)),
        zetaSub A f q lam S₁ (restrictSubspace S₁ w) =
          zetaSub A f q lam S₂ (restrictSubspace S₂ w) := by
      rintro S₁ _ rfl _; rfl
    exact heq (seq.supp k) SStar hsupp_k (seq.x k)
  rw [hzeta_eq, zetaSub_def]
  have hrhs_nn : 0 ≤ cH * Metric.infDist uk (secondOrderStationarySub A f q lam SStar) :=
    mul_nonneg hcH_pos.le Metric.infDist_nonneg
  refine max_le ?_ hrhs_nn
  by_cases hneg : minEig (hessianSub A f q lam SStar uk) < 0
  · obtain ⟨uTilde, huTilde_U, huTilde_cb, hdist_eq⟩ :=
      exists_proj_secondOrderStationarySub hf huStar_mem hε_pos hball_ne huk_ball
    have : Nonempty SStar := hSStar_ne.to_subtype
    -- minEig at uTilde is ≥ 0 since uTilde ∈ U*
    have hmin_uTilde : 0 ≤ minEig (hessianSub A f q lam SStar uTilde) := by
      rw [secondOrderStationarySub_def] at huTilde_U
      rw [minEig_def]
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ SStar)
      set w := ‖v₀‖⁻¹ • v₀
      have hw : ‖w‖ = 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hv₀).ne']
      refine le_csInf ⟨⟪hessianSub A f q lam SStar uTilde w, w⟫, w, hw, rfl⟩ ?_
      rintro _ ⟨v, _, rfl⟩
      exact huTilde_U.2.2 v
    -- Direct Weyl bound! No even IVT needed:
    -- Since minEig(H(ũ)) ≥ 0 and minEig(H(uk)) < 0:
    -- -minEig(H(uk)) ≤ minEig(H(ũ)) - minEig(H(uk)) ≤ |minEig(H(ũ)) - minEig(H(uk))| ≤ ‖H(ũ) -
    -- H(uk)‖!
    have hweyl := abs_minEig_sub_le (hessianSub A f q lam SStar uTilde)
      (hessianSub A f q lam SStar uk)
    have hlip := hH_lip_ball uTilde huTilde_cb uk huk_cb
    rw [norm_sub_rev uTilde uk] at hlip
    calc -minEig (hessianSub A f q lam SStar uk)
        ≤ minEig (hessianSub A f q lam SStar uTilde) - minEig (hessianSub A f q lam SStar uk) := by
          linarith
      _ ≤ |minEig (hessianSub A f q lam SStar uTilde) - minEig (hessianSub A f q lam SStar uk)| :=
          le_abs_self _
      _ ≤ ‖hessianSub A f q lam SStar uTilde - hessianSub A f q lam SStar uk‖ := hweyl
      _ ≤ cH * ‖uk - uTilde‖ := hlip
      _ = cH * Metric.infDist uk (secondOrderStationarySub A f q lam SStar) := by rw [hdist_eq]
  · push Not at hneg
    linarith


end Papers.arxiv_2203_02957

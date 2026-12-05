module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "DWIFOB: A Dynamically Weighted Inertial Forward-Backward Algorithm for Monotone
   Inclusions", arXiv:2203.00028 (v1), https://arxiv.org/abs/2203.00028. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00028.Defs
import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import PaperLib.Optimization.GameTheory.InverseVariationalInequality
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Forward-Backward Splitting with Deviations (`PFOB`)

Properties of the $M^{-1}$-induced inner product and $(1 / \beta)$-cocoercivity, maximal
monotonicity of $A + C$, stepwise Lyapunov descent, asymptotic regularity, and weak convergence
(Theorem 1) for the preconditioned forward-backward algorithm with deviations (`PFOB`).

## Main declarations

- Metric inverse norm and cocoercivity: `metricInvInner_symm`, `metricInvNormSq_eq_metricNorm_sq`,
  `metricInvInner_nonneg`, `norm_sq_le_mul_metricInvNormSq`, `metricInvNormSq_le_div_norm_sq`,
  `IsMetricCocoercive.isMonotoneOperator`, `IsMetricCocoercive.lipschitzWith`,
  `MonotoneInclusionAssumptions.isMaximalMonotone_opAdd`.
- Stepwise Lyapunov descent: `pfobLyapunov_succ_le`, `pfobLyapunov_antitone`,
  `chambollePockLyapunov_antitone`.
- Asymptotic regularity and weak convergence: `summable_pfob_dissipation`, `tendsto_pfob_u_zero`,
  `tendsto_pfob_p_sub_x_zero`, `tendsto_pfob_p_sub_y_zero`, `tendsto_pfob_x_succ_sub_x_zero`,
  `exists_tendsto_metricNorm_sub`, `isBounded_range_of_isPFOBSeq`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_isPFOBSeq`,
  `tendsto_of_isPFOBSeq_of_finiteDimensional`.
- Non-vacuity: `exists_isPFOBSeq_zero_deviations`, `exists_nontrivial_pfob_witness`.

## Source correspondence

- `ms.tex` (`arXiv:2203.00028v1`):
  - Section 2.1 (`ms.tex:203-207`): `metricInvInner_symm`, `metricInvNormSq_eq_metricNorm_sq`,
    `norm_sq_le_mul_metricInvNormSq`, `metricInvNormSq_le_div_norm_sq`,
    `IsMetricCocoercive.isMonotoneOperator`, `IsMetricCocoercive.lipschitzWith`.
  - Section 2.2 (`ms.tex:227`, Bauschke--Combettes Cor. 25.5):
    `MonotoneInclusionAssumptions.isMaximalMonotone_opAdd`.
  - Section 2.3 (, , `ms.tex:237-277`): `pfobLyapunov_succ_le`,
    `summable_pfob_dissipation`, `tendsto_pfob_u_zero`, `tendsto_pfob_p_sub_y_zero`,
    `tendsto_pfob_x_succ_sub_x_zero`, `tendsto_pfob_p_sub_x_zero`,
    `existsUnique_mem_and_tendsto_toWeakSpace_of_isPFOBSeq`.
  - Section 5 (, `ms.tex:884-890`):
    `chambollePockLyapunov_antitone`.

## Formalization Notes

- None in Section 2 (`PFOB` convergence).
-/

public section

open Filter MonotoneOperator
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_00028

/-! ### Metric Inverse Inner Product and Cocoercivity -/

section MetricInverseAndCocoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}

private lemma apply_metricEquiv_symm (hM : IsMetricOperator M lMin lMax) (u : H) :
    M (hM.toContinuousLinearEquiv.symm u) = u :=
  hM.toContinuousLinearEquiv.apply_symm_apply u

/-- Symmetry of the $M^{-1}$-induced inner product $\langle u, v \rangle_{M^{-1}}$. -/
theorem metricInvInner_symm (hM : IsMetricOperator M lMin lMax) (u v : H) :
    metricInvInner hM u v = metricInvInner hM v u := by
  let x := hM.toContinuousLinearEquiv.symm u
  let y := hM.toContinuousLinearEquiv.symm v
  rw [metricInvInner_apply, metricInvInner_apply]
  calc ⟪u, y⟫_ℝ = ⟪M x, y⟫_ℝ := by rw [apply_metricEquiv_symm]
    _ = ⟪x, M y⟫_ℝ := hM.inner_symm x y
    _ = ⟪x, v⟫_ℝ := by rw [apply_metricEquiv_symm]
    _ = ⟪v, x⟫_ℝ := real_inner_comm v x

/-- Identity $\|u\|_{M^{-1}}^2 = \|M^{-1} u\|_M^2$. -/
theorem metricInvNormSq_eq_metricNorm_sq (hM : IsMetricOperator M lMin lMax) (u : H) :
    metricInvNormSq hM u = metricNorm M (hM.toContinuousLinearEquiv.symm u) ^ 2 := by
  let x := hM.toContinuousLinearEquiv.symm u
  rw [metricInvNormSq_apply, metricNorm_sq hM x]
  calc ⟪u, x⟫_ℝ = ⟪M x, x⟫_ℝ := by rw [apply_metricEquiv_symm]
    _ = ⟪x, M x⟫_ℝ := hM.inner_symm x x

/-- Nonnegativity of $\langle u, u \rangle_{M^{-1}}$. -/
theorem metricInvInner_nonneg (hM : IsMetricOperator M lMin lMax) (u : H) :
    0 ≤ metricInvInner hM u u := by
  rw [← metricInvNormSq_def, metricInvNormSq_eq_metricNorm_sq]
  exact sq_nonneg _

/-- Nonnegativity of $\|u\|_{M^{-1}}^2$. -/
theorem metricInvNormSq_nonneg (hM : IsMetricOperator M lMin lMax) (u : H) :
    0 ≤ metricInvNormSq hM u :=
  metricInvInner_nonneg hM u

/-- Upper Euclidean-to-$M^{-1}$ norm comparison $\|u\|^2 \le l_{\max} \|u\|_{M^{-1}}^2$. -/
theorem norm_sq_le_mul_metricInvNormSq (hM : IsMetricOperator M lMin lMax) (u : H) :
    ‖u‖ ^ 2 ≤ lMax * metricInvNormSq hM u := by
  by_cases hu : u = 0
  · subst hu; simp [metricInvNormSq_apply]
  · have hlMax : 0 < lMax := pos_of_mul_pos_left
      ((mul_pos hM.pos_lower (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le
        ((hM.lower_le u).trans (hM.le_upper u))) (sq_nonneg _)
    let x := hM.toContinuousLinearEquiv.symm u
    have hx : ‖u‖ ≤ Real.sqrt lMax * metricNorm M x := by
      simpa only [x, apply_metricEquiv_symm] using norm_apply_le_sqrt_upper_mul_metricNorm hM x
    calc ‖u‖ ^ 2 ≤ (Real.sqrt lMax * metricNorm M x) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hx 2
      _ = Real.sqrt lMax ^ 2 * metricNorm M x ^ 2 := mul_pow _ _ 2
      _ = lMax * metricInvNormSq hM u := by
          rw [Real.sq_sqrt hlMax.le, metricInvNormSq_eq_metricNorm_sq]

/-- Lower $M^{-1}$-to-Euclidean norm comparison $\|u\|_{M^{-1}}^2 \le (1 / l_{\min}) \|u\|^2$. -/
theorem metricInvNormSq_le_div_norm_sq (hM : IsMetricOperator M lMin lMax) (u : H) :
    metricInvNormSq hM u ≤ (1 / lMin) * ‖u‖ ^ 2 := by
  let x := hM.toContinuousLinearEquiv.symm u
  have ha_le : metricInvNormSq hM u ≤ ‖u‖ * ‖x‖ := by
    rw [metricInvNormSq_apply]; exact real_inner_le_norm u x
  have hlow : lMin * ‖x‖ ^ 2 ≤ metricInvNormSq hM u := by
    rw [metricInvNormSq_eq_metricNorm_sq, metricNorm_sq hM x]; exact hM.lower_le x
  by_cases hx : ‖x‖ = 0
  · calc metricInvNormSq hM u ≤ ‖u‖ * ‖x‖ := ha_le
      _ = 0 := by rw [hx, mul_zero]
      _ ≤ (1 / lMin) * ‖u‖ ^ 2 := mul_nonneg (one_div_nonneg.mpr hM.pos_lower.le) (sq_nonneg _)
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hmul : lMin * ‖x‖ ≤ ‖u‖ := by nlinarith [hlow.trans ha_le]
    have hx_le : ‖x‖ ≤ ‖u‖ / lMin := (le_div_iff₀' hM.pos_lower).mpr hmul
    calc metricInvNormSq hM u ≤ ‖u‖ * ‖x‖ := ha_le
      _ ≤ ‖u‖ * (‖u‖ / lMin) := mul_le_mul_of_nonneg_left hx_le (norm_nonneg u)
      _ = (1 / lMin) * ‖u‖ ^ 2 := by ring

/-- Every $(1 / \beta)$-cocoercive operator with respect to $\|\cdot\|_M$ is monotone. -/
theorem IsMetricCocoercive.isMonotoneOperator {β : ℝ} {T : H → H}
    (hT : IsMetricCocoercive hM β T) : IsMonotoneOperator T := by
  rw [isMonotoneOperator_iff]; intro x y
  exact (mul_nonneg (one_div_nonneg.mpr hT.1.le) (metricInvNormSq_nonneg hM _)).trans (hT.2 x y)

/-- Every $(1 / \beta)$-cocoercive operator with respect to $\|\cdot\|_M$ is
$(\beta l_{\max})$-Lipschitz. -/
theorem IsMetricCocoercive.lipschitzWith_toNNReal {β : ℝ} {T : H → H}
    (hT : IsMetricCocoercive hM β T) : LipschitzWith (Real.toNNReal (β * lMax)) T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hxy : T x - T y = 0
  · rw [hxy, norm_zero]
    exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  · have h1 : ‖T x - T y‖ ^ 2 ≤ lMax * metricInvNormSq hM (T x - T y) :=
      norm_sq_le_mul_metricInvNormSq hM (T x - T y)
    have h2 : metricInvNormSq hM (T x - T y) ≤ β * (‖T x - T y‖ * ‖x - y‖) := by
      have hc : (1 / β) * metricInvNormSq hM (T x - T y) ≤ ‖T x - T y‖ * ‖x - y‖ :=
        (hT.2 x y).trans (real_inner_le_norm (T x - T y) (x - y))
      have := mul_le_mul_of_nonneg_left hc hT.1.le
      rwa [← mul_assoc, mul_one_div_cancel hT.1.ne', one_mul] at this
    have hlMax_pos : 0 < lMax := pos_of_mul_pos_left
      ((sq_pos_of_pos (norm_pos_iff.mpr hxy)).trans_le h1) (metricInvNormSq_nonneg hM _)
    have h3 : ‖T x - T y‖ ^ 2 ≤ (β * lMax * ‖x - y‖) * ‖T x - T y‖ := by
      calc ‖T x - T y‖ ^ 2 ≤ lMax * metricInvNormSq hM (T x - T y) := h1
        _ ≤ lMax * (β * (‖T x - T y‖ * ‖x - y‖)) := mul_le_mul_of_nonneg_left h2 hlMax_pos.le
        _ = (β * lMax * ‖x - y‖) * ‖T x - T y‖ := by ring
    have h4 : ‖T x - T y‖ ≤ (β * lMax) * ‖x - y‖ := by nlinarith [norm_pos_iff.mpr hxy]
    rwa [Real.coe_toNNReal (β * lMax) (mul_nonneg hT.1.le hlMax_pos.le)]

/-- Existence of a Lipschitz constant for any $(1 / \beta)$-cocoercive operator with respect to
$\|\cdot\|_M$. -/
theorem IsMetricCocoercive.lipschitzWith {β : ℝ} {T : H → H}
    (hT : IsMetricCocoercive hM β T) : ∃ K : ℝ≥0, LipschitzWith K T :=
  ⟨Real.toNNReal (β * lMax), hT.lipschitzWith_toNNReal⟩

/-- Under standing assumptions on $A$ and $C$, the sum $A + C$ is maximally monotone
(Bauschke--Combettes, Corollary 25.5). -/
theorem MonotoneInclusionAssumptions.isMaximalMonotone_opAdd {A : H → Set H} {C : H → H} {β : ℝ}
    (ha : MonotoneInclusionAssumptions hM A C β) :
    IsMaximalMonotone (opAdd A (ofFun C)) := by
  obtain ⟨K, hLip⟩ := ha.isMetricCocoercive_C.lipschitzWith
  exact ha.isMaximalMonotone_A.add_ofFun_of_lipschitzWith
    ha.isMetricCocoercive_C.isMonotoneOperator hLip

end MetricInverseAndCocoercive

/-! ### Stepwise Lyapunov Descent for Algorithm 1 -/

section LyapunovDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}

omit [CompleteSpace H] in
private lemma metricNorm_add_smul_sq (hM : IsMetricOperator M lMin lMax) (a b : H) (c : ℝ) :
    metricNorm M (a + c • b) ^ 2 =
      metricNorm M a ^ 2 + 2 * c * ⟪a, M b⟫_ℝ + c ^ 2 * metricNorm M b ^ 2 := by
  rw [metricNorm_add_sq hM a (c • b), map_smul, real_inner_smul_right,
    metricNorm_smul, mul_pow, sq_abs]
  ring

/-- Along any `PFOB` sequence, $y_n = x_n + u_n$ for all $n \in \mathbb{N}$. -/
theorem IsPFOBSeq.y_eq_x_add_u {A : H → Set H} {C : H → H} {β : ℝ} {γ lam zeta : ℕ → ℝ}
    {x₀ : H} {x y p u : ℕ → H}
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) (n : ℕ) :
    y n = x n + u n := by
  obtain ⟨hx0, hy0, hu0, hstep⟩ := isPFOBSeq_iff.mp hseq
  cases n with
  | zero => rw [hx0, hy0, hu0, add_zero]
  | succ k => exact (hstep k).2.2.2

/-- Inclusion characterization of the forward-backward step $p_n$:
$\gamma_n^{-1} M (y_n - p_n) - C y_n \in A p_n$. -/
theorem IsPFOBSeq.pfobStep_mem {A : H → Set H} {C : H → H} {β : ℝ} {γ lam zeta : ℕ → ℝ}
    {x₀ : H} {x y p u : ℕ → H}
    (hA : IsMaximalMonotone A) (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {n : ℕ} (hγ : 0 < γ n) :
    (1 / γ n) • M (y n - p n) - C (y n) ∈ A (p n) := by
  obtain ⟨_, _, _, hstep⟩ := isPFOBSeq_iff.mp hseq
  have hmem := hA.precondResolvent_mem hM hγ
    (y n - γ n • hM.toContinuousLinearEquiv.symm (C (y n)))
  rw [← pfobStepPoint_apply, ← (hstep n).1] at hmem
  have hvec : (1 / γ n) • M ((y n - γ n • hM.toContinuousLinearEquiv.symm (C (y n))) - p n) =
      (1 / γ n) • M (y n - p n) - C (y n) := by
    have hsub : (y n - γ n • hM.toContinuousLinearEquiv.symm (C (y n))) - p n =
        (y n - p n) - γ n • hM.toContinuousLinearEquiv.symm (C (y n)) := by abel
    rw [hsub, map_sub, map_smul, apply_metricEquiv_symm, smul_sub, smul_smul,
      one_div_mul_cancel hγ.ne', one_smul]
  rwa [hvec] at hmem

private lemma pfob_inner_step_bound {A : H → Set H} {C : H → H} {β : ℝ} {γ lam zeta : ℕ → ℝ}
    {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun C)))
    {n : ℕ} (hγ : 0 < γ n) :
    2 * ⟪p n - xStar, M (p n - y n)⟫_ℝ ≤ (γ n * β / 2) * metricNorm M (p n - y n) ^ 2 := by
  have hβ : 0 < β := ha.isMetricCocoercive_C.1
  obtain ⟨vStar, hvStar, wStar, hwStar, hsumStar⟩ := mem_opAdd_iff.mp (mem_zeroSet_iff.mp hxStar)
  rw [mem_ofFun_iff] at hwStar
  have hAxStar : -C xStar ∈ A xStar :=
    (eq_neg_of_add_eq_zero_left (hwStar ▸ hsumStar)) ▸ hvStar
  have hmono := ha.isMaximalMonotone_A.isSetMonotone
    (hseq.pfobStep_mem ha.isMaximalMonotone_A hγ) hAxStar
  have hdiff : ((1 / γ n) • M (y n - p n) - C (y n)) - (-C xStar) =
      (1 / γ n) • M (y n - p n) - (C (y n) - C xStar) := by abel
  rw [hdiff, inner_sub_right, real_inner_smul_right] at hmono
  have hmono_mul : γ n * ⟪p n - xStar, C (y n) - C xStar⟫_ℝ ≤ ⟪p n - xStar, M (y n - p n)⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left hmono hγ.le
    rw [mul_zero, mul_sub, ← mul_assoc, mul_one_div_cancel hγ.ne', one_mul] at this
    linarith
  let q := hM.toContinuousLinearEquiv.symm (C (y n) - C xStar)
  have hq_sq : metricNorm M q ^ 2 = metricInvNormSq hM (C (y n) - C xStar) :=
    (metricInvNormSq_eq_metricNorm_sq hM _).symm
  have hcs : -((1 / β) * metricNorm M q ^ 2 + (β / 4) * metricNorm M (p n - y n) ^ 2) ≤
      ⟪q, M (p n - y n)⟫_ℝ := by
    have habs := abs_inner_metric_le hM q (p n - y n)
    have hyoung : β * (metricNorm M q * metricNorm M (p n - y n)) ≤
        metricNorm M q ^ 2 + (β ^ 2 / 4) * metricNorm M (p n - y n) ^ 2 := by
      nlinarith [sq_nonneg (metricNorm M q - (β / 2) * metricNorm M (p n - y n))]
    have hyoung_div := mul_le_mul_of_nonneg_left hyoung (one_div_nonneg.mpr hβ.le)
    have h1 : (1 / β) * (β * (metricNorm M q * metricNorm M (p n - y n))) =
        metricNorm M q * metricNorm M (p n - y n) := by
      rw [← mul_assoc, one_div_mul_cancel hβ.ne', one_mul]
    have h2 : (1 / β) * (metricNorm M q ^ 2 + (β ^ 2 / 4) * metricNorm M (p n - y n) ^ 2) =
        (1 / β) * metricNorm M q ^ 2 + (β / 4) * metricNorm M (p n - y n) ^ 2 := by
      field_simp [hβ.ne']
    linarith [neg_abs_le ⟪q, M (p n - y n)⟫_ℝ]
  have hcoco : (1 / β) * metricNorm M q ^ 2 ≤ ⟪C (y n) - C xStar, y n - xStar⟫_ℝ := by
    rw [hq_sq]; exact ha.isMetricCocoercive_C.2 (y n) xStar
  have hC_inner : -((β / 4) * metricNorm M (p n - y n) ^ 2) ≤
      ⟪p n - xStar, C (y n) - C xStar⟫_ℝ := by
    have hsplit : p n - xStar = (y n - xStar) + (p n - y n) := by abel
    rw [real_inner_comm, hsplit, inner_add_right,
      show ⟪C (y n) - C xStar, p n - y n⟫_ℝ = ⟪q, M (p n - y n)⟫_ℝ by
        rw [← apply_metricEquiv_symm hM (C (y n) - C xStar), hM.inner_symm]]
    linarith
  have hγC := mul_le_mul_of_nonneg_left hC_inner hγ.le
  have hneg : ⟪p n - xStar, M (p n - y n)⟫_ℝ = -⟪p n - xStar, M (y n - p n)⟫_ℝ := by
    rw [show p n - y n = -(y n - p n) by abel, map_neg, inner_neg_right]
  nlinarith

private lemma pfob_lyapunov_one_step_of_inner_bound {A : H → Set H} {C : H → H} {β : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) {xStar : H}
    (hlam_pos : ∀ n, 0 < lam n) (hd_pos : ∀ n, 0 < 4 - 2 * lam n - γ n * β)
    (hinner : ∀ n, 2 * ⟪p n - xStar, M (p n - y n)⟫_ℝ ≤
      (γ n * β / 2) * metricNorm M (p n - y n) ^ 2)
    (n : ℕ) :
    pfobLyapunov M β γ lam p x u xStar n ≤
      metricNorm M (x n - xStar) ^ 2 +
        (2 * lam n / (4 - 2 * lam n - γ n * β)) * metricNorm M (u n) ^ 2 := by
  obtain ⟨_, _, _, hstep⟩ := isPFOBSeq_iff.mp hseq
  have hx_succ : x (n + 1) - xStar = (x n - xStar) + lam n • (p n - y n) := by
    rw [(hstep n).2.1]; abel
  have hx_norm := metricNorm_add_smul_sq hM (x n - xStar) (p n - y n) (lam n)
  rw [← hx_succ] at hx_norm
  have hx_split : x n - xStar = (p n - xStar) - (p n - y n) - u n := by
    rw [hseq.y_eq_x_add_u n]; abel
  have hinner_x : ⟪x n - xStar, M (p n - y n)⟫_ℝ =
      ⟪p n - xStar, M (p n - y n)⟫_ℝ - metricNorm M (p n - y n) ^ 2 - ⟪u n, M (p n - y n)⟫_ℝ := by
    rw [hx_split, inner_sub_left, inner_sub_left, metricNorm_sq hM]
  let d := 4 - 2 * lam n - γ n * β
  have hd : 0 < d := hd_pos n
  have hx_bound : metricNorm M (x (n + 1) - xStar) ^ 2 ≤
      metricNorm M (x n - xStar) ^ 2 - (lam n * d / 2) * metricNorm M (p n - y n) ^ 2 -
        2 * lam n * ⟪u n, M (p n - y n)⟫_ℝ := by
    have hmul : 2 * lam n * ⟪p n - xStar, M (p n - y n)⟫_ℝ ≤
        (lam n * γ n * β / 2) * metricNorm M (p n - y n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hinner n) (hlam_pos n).le
      linarith
    have hcoeff : lam n * d / 2 = 2 * lam n - lam n ^ 2 - lam n * γ n * β / 2 := by
      dsimp only [d]; ring
    rw [hinner_x, mul_sub, mul_sub] at hx_norm
    linarith [hx_norm, hmul, hcoeff]
  let c := (2 * lam n + γ n * β - 2) / d
  have hc_one : 1 + c = 2 / d := by
    dsimp only [c, d]
    rw [one_add_div hd.ne']
    ring
  have hr_eq : p n - x n + c • u n = (p n - y n) + (2 / d) • u n := by
    rw [hseq.y_eq_x_add_u n, ← hc_one, add_smul, one_smul]; abel
  have hr_norm : (lam n * d / 2) * metricNorm M (p n - x n + c • u n) ^ 2 =
      (lam n * d / 2) * metricNorm M (p n - y n) ^ 2 +
        2 * lam n * ⟪u n, M (p n - y n)⟫_ℝ + (2 * lam n / d) * metricNorm M (u n) ^ 2 := by
    rw [hr_eq, metricNorm_add_smul_sq hM, hM.inner_comm (p n - y n) (u n)]
    field_simp [hd.ne']
  rw [pfobLyapunov_apply]; dsimp only [d, c] at hr_norm hx_bound; linarith

private lemma pfob_lyapunov_succ_le_of_inner_bound {A : H → Set H} {C : H → H} {β : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) {xStar : H}
    (hlam_pos : ∀ n, 0 < lam n) (hd_pos : ∀ n, 0 < 4 - 2 * lam n - γ n * β)
    (hinner : ∀ n, 2 * ⟪p n - xStar, M (p n - y n)⟫_ℝ ≤
      (γ n * β / 2) * metricNorm M (p n - y n) ^ 2)
    (n : ℕ) :
    pfobLyapunov M β γ lam p x u xStar (n + 1) ≤
      pfobLyapunov M β γ lam p x u xStar n -
        (1 - zeta n ^ 2) * (lam n * (4 - 2 * lam n - γ n * β) / 2) *
          metricNorm M
            (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 := by
  obtain ⟨_, _, _, hstep⟩ := isPFOBSeq_iff.mp hseq
  have h1 := pfob_lyapunov_one_step_of_inner_bound hseq hlam_pos hd_pos hinner (n + 1)
  let d0 := 4 - 2 * lam n - γ n * β
  let d1 := 4 - 2 * lam (n + 1) - γ (n + 1) * β
  let r0 := p n - x n + ((2 * lam n + γ n * β - 2) / d0) • u n
  have h2 : (2 * lam (n + 1) / d1) * metricNorm M (u (n + 1)) ^ 2 ≤
      zeta n ^ 2 * (lam n * d0 / 2) * metricNorm M r0 ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hstep n).2.2.1
      (div_nonneg (mul_nonneg zero_le_two (hlam_pos (n + 1)).le) (hd_pos (n + 1)).le)
    rw [pfobNormBoundSq_apply] at hmul
    have hid : (2 * lam (n + 1) / d1) *
        (zeta n ^ 2 * (lam n * d0 * d1 / (4 * lam (n + 1))) * metricNorm M r0 ^ 2) =
        zeta n ^ 2 * (lam n * d0 / 2) * metricNorm M r0 ^ 2 := by
      have hd1_ne : d1 ≠ 0 := (hd_pos (n + 1)).ne'
      have hlam1_ne : lam (n + 1) ≠ 0 := (hlam_pos (n + 1)).ne'
      field_simp [hd1_ne, hlam1_ne]; ring
    exact hmul.trans_eq hid
  have hsub_zeta : (1 - zeta n ^ 2) * (lam n * d0 / 2) * metricNorm M r0 ^ 2 =
      (lam n * d0 / 2) * metricNorm M r0 ^ 2 -
        zeta n ^ 2 * (lam n * d0 / 2) * metricNorm M r0 ^ 2 := by ring
  rw [pfobLyapunov_apply] at h1
  rw [pfobLyapunov_apply, pfobLyapunov_apply]
  dsimp only [d0, d1, r0] at h1 h2 hsub_zeta
  linarith

omit [CompleteSpace H] in
/-- Nonnegativity of the `PFOB` Lyapunov energy $W_n(x^\star)$ under parameter assumptions. -/
theorem pfobLyapunov_nonneg {β eps : ℝ} {γ lam zeta : ℕ → ℝ}
    (hp : ParamAssumptions β eps γ lam zeta) (p x u : ℕ → H) (xStar : H) (n : ℕ) :
    0 ≤ pfobLyapunov M β γ lam p x u xStar n := by
  rw [pfobLyapunov_apply]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (div_nonneg (mul_nonneg (hp.lam_pos n).le (hp.four_sub_pos n).le) zero_le_two)
      (sq_nonneg _))

/-- Stepwise Lyapunov descent for Algorithm 1 (`alg:PFOB`). -/
theorem pfobLyapunov_succ_le {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β)
    (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    pfobLyapunov M β γ lam p x u xStar (n + 1) ≤
      pfobLyapunov M β γ lam p x u xStar n -
        (1 - zeta n ^ 2) * (lam n * (4 - 2 * lam n - γ n * β) / 2) *
          metricNorm M
            (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
  pfob_lyapunov_succ_le_of_inner_bound hseq hp.lam_pos hp.four_sub_pos
    (fun k ↦ pfob_inner_step_bound ha hseq hxStar (hp.gamma_pos k)) n

/-- Monotonicity of the `PFOB` Lyapunov sequence $W_n(x^\star)$. -/
theorem pfobLyapunov_antitone {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β)
    (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun C))) :
    Antitone (pfobLyapunov M β γ lam p x u xStar) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdiss : 0 ≤ (1 - zeta n ^ 2) * (lam n * (4 - 2 * lam n - γ n * β) / 2) *
      metricNorm M
        (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2 :=
    mul_nonneg
      (mul_nonneg (hp.one_sub_zeta_sq_pos n).le
        (div_nonneg (mul_nonneg (hp.lam_pos n).le (hp.four_sub_pos n).le) zero_le_two))
      (sq_nonneg _)
  linarith [pfobLyapunov_succ_le ha hp hseq hxStar n]

omit [CompleteSpace H] in
/-- Identification of $V_n(x^\star)$ as the $\beta = 0$ specialization of $W_n(x^\star)$. -/
theorem chambollePockLyapunov_eq_pfobLyapunov_zero (γ lam : ℕ → ℝ) (p x u : ℕ → H)
    (xStar : H) (n : ℕ) :
    chambollePockLyapunov M lam p x u xStar n =
      pfobLyapunov M 0 γ lam p x u xStar n := by
  rw [chambollePockLyapunov_apply, pfobLyapunov_apply]
  have h1 : lam n * (4 - 2 * lam n - γ n * 0) / 2 = lam n * (2 - lam n) := by ring
  have h2 : (2 * lam n + γ n * 0 - 2) / (4 - 2 * lam n - γ n * 0) = (lam n - 1) / (2 - lam n) := by
    by_cases hlam : 2 - lam n = 0
    · have hlam2 : lam n = 2 := by linarith
      simp [hlam2]; norm_num
    · rw [show 4 - 2 * lam n - γ n * 0 = 2 * (2 - lam n) by ring]
      field_simp [hlam]; ring
  rw [h1, h2]

/-- Monotonicity of the $\beta = 0$ Lyapunov quantity $V_n(x^\star)$ in `eq:decreasing-quantity`
when $C = 0$, $0 < \gamma_n$, $0 < \lambda_n < 2$, and $0 \le \zeta_n \le 1$. -/
theorem chambollePockLyapunov_antitone {A : H → Set H} {γ lam zeta : ℕ → ℝ}
    {x₀ : H} {x y p u : ℕ → H}
    (hA : IsMaximalMonotone A)
    (hseq : IsPFOBSeq hM A (fun _ ↦ 0) 0 γ lam zeta x₀ x y p u)
    (hγ : ∀ n, 0 < γ n) (hlam_pos : ∀ n, 0 < lam n) (hlam_lt : ∀ n, lam n < 2)
    (hzeta_nn : ∀ n, 0 ≤ zeta n) (hzeta_le : ∀ n, zeta n ≤ 1)
    {xStar : H} (hxStar : xStar ∈ zeroSet A) :
    Antitone (chambollePockLyapunov M lam p x u xStar) := by
  have hd_pos : ∀ n, 0 < 4 - 2 * lam n - γ n * 0 := fun n ↦ by linarith [hlam_lt n]
  have hinner : ∀ n, 2 * ⟪p n - xStar, M (p n - y n)⟫_ℝ ≤
      (γ n * 0 / 2) * metricNorm M (p n - y n) ^ 2 := by
    intro n
    have hAp : (1 / γ n) • M (y n - p n) - 0 ∈ A (p n) := hseq.pfobStep_mem hA (hγ n)
    rw [sub_zero] at hAp
    have hmono := hA.isSetMonotone hAp (mem_zeroSet_iff.mp hxStar)
    rw [sub_zero, real_inner_smul_right] at hmono
    have hnonneg : 0 ≤ ⟪p n - xStar, M (y n - p n)⟫_ℝ :=
      nonneg_of_mul_nonneg_right hmono (one_div_pos.mpr (hγ n))
    have hneg : ⟪p n - xStar, M (p n - y n)⟫_ℝ = -⟪p n - xStar, M (y n - p n)⟫_ℝ := by
      rw [show p n - y n = -(y n - p n) by abel, map_neg, inner_neg_right]
    linarith
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [chambollePockLyapunov_eq_pfobLyapunov_zero γ, chambollePockLyapunov_eq_pfobLyapunov_zero γ]
  have hstep := pfob_lyapunov_succ_le_of_inner_bound hseq hlam_pos hd_pos hinner n
  have hzeta_sq : 0 ≤ 1 - zeta n ^ 2 := by
    have := pow_le_pow_left₀ (hzeta_nn n) (hzeta_le n) 2; linarith
  have hdiss : 0 ≤ (1 - zeta n ^ 2) * (lam n * (4 - 2 * lam n - γ n * 0) / 2) *
      metricNorm M
        (p n - x n + ((2 * lam n + γ n * 0 - 2) / (4 - 2 * lam n - γ n * 0)) • u n) ^ 2 :=
    mul_nonneg
      (mul_nonneg hzeta_sq (div_nonneg (mul_nonneg (hlam_pos n).le (hd_pos n).le) zero_le_two))
      (sq_nonneg _)
  linarith

end LyapunovDescent

/-! ### Asymptotic Regularity and Weak Convergence (Theorem 1) -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}

private noncomputable def pfobResidual (β : ℝ) (γ lam : ℕ → ℝ) (p x u : ℕ → H) (n : ℕ) : H :=
  p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n

private noncomputable def pfobDissipation (M : H →L[ℝ] H) (β : ℝ) (γ lam zeta : ℕ → ℝ)
    (p x u : ℕ → H) (n : ℕ) : ℝ :=
  (1 - zeta n ^ 2) * (lam n * (4 - 2 * lam n - γ n * β) / 2) *
    metricNorm M (pfobResidual β γ lam p x u n) ^ 2

omit [CompleteSpace H] in
private lemma pfobDissipation_nonneg {β eps : ℝ} {γ lam zeta : ℕ → ℝ}
    (hp : ParamAssumptions β eps γ lam zeta) (p x u : ℕ → H) (n : ℕ) :
    0 ≤ pfobDissipation M β γ lam zeta p x u n :=
  mul_nonneg
    (mul_nonneg (hp.one_sub_zeta_sq_pos n).le
      (div_nonneg (mul_nonneg (hp.lam_pos n).le (hp.four_sub_pos n).le) zero_le_two))
    (sq_nonneg _)

private lemma pfob_quasi_fejer_bundle {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun C))) :
    Summable (pfobDissipation M β γ lam zeta p x u) ∧
      Tendsto (pfobDissipation M β γ lam zeta p x u) atTop (𝓝 0) ∧
      ∃ L ≥ 0, Tendsto (pfobLyapunov M β γ lam p x u xStar) atTop (𝓝 L) := by
  refine quasi_fejer_additive
    (fun n ↦ pfobLyapunov_nonneg hp p x u xStar n)
    (fun n ↦ pfobDissipation_nonneg hp p x u n) (fun _ ↦ le_rfl) (fun n ↦ ?_) summable_zero
  dsimp only [pfobDissipation, pfobResidual]
  simpa only [add_zero] using pfobLyapunov_succ_le ha hp hseq hxStar n

/-- Summability of the stepwise Lyapunov dissipation along any `PFOB` trajectory. -/
theorem summable_pfob_dissipation {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Summable (fun n ↦
      (1 - zeta n ^ 2) * (lam n * (4 - 2 * lam n - γ n * β) / 2) *
        metricNorm M
          (p n - x n + ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • u n) ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := ha.nonempty_zeroSet
  exact (pfob_quasi_fejer_bundle ha hp hseq hxStar).1

private lemma tendsto_pfobResidual_metricNorm_sq {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Tendsto (fun n ↦ metricNorm M (pfobResidual β γ lam p x u n) ^ 2) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := ha.nonempty_zeroSet
  have hdiss := (pfob_quasi_fejer_bundle ha hp hseq hxStar).2.1
  let κ : ℝ := eps ^ 2 * (eps * eps / 2)
  have hκ_pos : 0 < κ := by
    have heps := hp.eps_pos
    positivity
  have hle : ∀ n, κ * metricNorm M (pfobResidual β γ lam p x u n) ^ 2 ≤
      pfobDissipation M β γ lam zeta p x u n := by
    intro n; dsimp only [pfobDissipation, κ]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul (hp.eps_sq_le_one_sub_zeta_sq n)
        (div_le_div_of_nonneg_right
          (mul_le_mul (hp.lam_ge n) (hp.four_sub_ge_eps n) hp.eps_pos.le (hp.lam_pos n).le)
          zero_le_two)
        (div_nonneg (mul_nonneg hp.eps_pos.le hp.eps_pos.le) zero_le_two)
        (hp.one_sub_zeta_sq_pos n).le) (sq_nonneg _)
  have hmul_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiss
    (fun n ↦ mul_nonneg hκ_pos.le (sq_nonneg _)) hle
  simpa only [inv_mul_cancel_left₀ hκ_pos.ne', mul_zero] using hmul_lim.const_mul κ⁻¹

omit [CompleteSpace H] in
private lemma tendsto_zero_of_metricNorm_sq_tendsto_zero
    (hM : IsMetricOperator M lMin lMax) {z : ℕ → H}
    (h : Tendsto (fun n ↦ metricNorm M (z n) ^ 2) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n ↦ metricNorm M (z n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (metricNorm_nonneg M _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h
  have hnorm : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 0) := by
    have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (fun n ↦ sqrt_lower_mul_norm_le_metricNorm hM (z n))
    have hs_ne : Real.sqrt lMin ≠ 0 := (Real.sqrt_pos.mpr hM.pos_lower).ne'
    simpa only [inv_mul_cancel_left₀ hs_ne, mul_zero] using hlim.const_mul (Real.sqrt lMin)⁻¹
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Convergence $u_n \to 0$ of the deviation vectors along any `PFOB` trajectory. -/
theorem tendsto_pfob_u_zero {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨_, _, _, hstep⟩ := isPFOBSeq_iff.mp hseq
  have hr := tendsto_pfobResidual_metricNorm_sq ha hp hseq
  have hβ : 0 < β := ha.isMetricCocoercive_C.1
  have hu_succ : Tendsto (fun n ↦ metricNorm M (u (n + 1)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hr.const_mul (8 / eps))
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have h1 := (hstep n).2.2.1
    rw [pfobNormBoundSq_apply] at h1
    have hzeta_sq : zeta n ^ 2 ≤ 1 := by
      have hle : zeta n ≤ 1 := by linarith [hp.zeta_le n, hp.eps_pos]
      nlinarith [hp.zeta_nonneg n]
    have hd0_le : 4 - 2 * lam n - γ n * β ≤ 4 := by nlinarith [hp.lam_pos n, hp.gamma_pos n]
    have hd1_le : 4 - 2 * lam (n + 1) - γ (n + 1) * β ≤ 4 := by
      nlinarith [hp.lam_pos (n + 1), hp.gamma_pos (n + 1)]
    have h01 : lam n * (4 - 2 * lam n - γ n * β) ≤ 2 * 4 :=
      mul_le_mul (hp.lam_lt_two hβ n).le hd0_le (hp.four_sub_pos n).le zero_le_two
    have hnum := mul_le_mul h01 hd1_le (hp.four_sub_pos (n + 1)).le (by norm_num)
    have hden : 4 * eps ≤ 4 * lam (n + 1) := by linarith [hp.lam_ge (n + 1)]
    have hfrac : lam n * (4 - 2 * lam n - γ n * β) *
        (4 - 2 * lam (n + 1) - γ (n + 1) * β) / (4 * lam (n + 1)) ≤ 8 / eps := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (hp.lam_pos (n + 1))) hp.eps_pos]
      nlinarith [hp.eps_pos]
    have hfrac_nn : 0 ≤ lam n * (4 - 2 * lam n - γ n * β) *
        (4 - 2 * lam (n + 1) - γ (n + 1) * β) / (4 * lam (n + 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (hp.lam_pos n).le (hp.four_sub_pos n).le)
        (hp.four_sub_pos (n + 1)).le) (mul_nonneg (by norm_num) (hp.lam_pos (n + 1)).le)
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (zeta n)]) (sq_nonneg _))
  exact tendsto_zero_of_metricNorm_sq_tendsto_zero hM ((tendsto_add_atTop_iff_nat 1).mp hu_succ)

/-- Convergence $p_n - x_n \to 0$ along any `PFOB` trajectory. -/
theorem tendsto_pfob_p_sub_x_zero {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Tendsto (fun n ↦ p n - x n) atTop (𝓝 0) := by
  have hr := tendsto_zero_of_metricNorm_sq_tendsto_zero hM
    (tendsto_pfobResidual_metricNorm_sq ha hp hseq)
  have hu := tendsto_pfob_u_zero ha hp hseq
  let c : ℕ → ℝ := fun n ↦ (2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)
  have hc_lim : Tendsto (fun n ↦ c n • u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [norm_zero, mul_zero] using hu.norm.const_mul (6 / eps))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp only [c]
    rw [abs_div, abs_of_pos (hp.four_sub_pos n), div_le_div_iff₀ (hp.four_sub_pos n) hp.eps_pos]
    have hnum_abs : |2 * lam n + γ n * β - 2| ≤ 6 := by
      have hβ := ha.isMetricCocoercive_C.1
      have hd_pos := hp.four_sub_pos n
      have hlam_pos := hp.lam_pos n
      have hgamma_pos := hp.gamma_pos n
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [hp.four_sub_ge_eps n, hp.eps_pos]
  have hsub : (fun n ↦ p n - x n) = (fun n ↦ pfobResidual β γ lam p x u n - c n • u n) := by
    ext n; dsimp only [pfobResidual, c]; abel
  rw [hsub]; simpa only [sub_zero] using hr.sub hc_lim

/-- Convergence $p_n - y_n \to 0$ along any `PFOB` trajectory. -/
theorem tendsto_pfob_p_sub_y_zero {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Tendsto (fun n ↦ p n - y n) atTop (𝓝 0) := by
  have hsub : (fun n ↦ p n - y n) = (fun n ↦ (p n - x n) - u n) := by
    ext n; rw [hseq.y_eq_x_add_u n]; abel
  rw [hsub]
  simpa only [sub_zero] using
    (tendsto_pfob_p_sub_x_zero ha hp hseq).sub (tendsto_pfob_u_zero ha hp hseq)

/-- Asymptotic regularity $x_{n+1} - x_n \to 0$ along any `PFOB` trajectory. -/
theorem tendsto_pfob_x_succ_sub_x_zero {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hstep⟩ := isPFOBSeq_iff.mp hseq
  have hpy := tendsto_pfob_p_sub_y_zero ha hp hseq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [norm_zero, mul_zero] using hpy.norm.const_mul 2)
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [(hstep n).2.1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hp.lam_pos n).le]
  exact mul_le_mul_of_nonneg_right (hp.lam_lt_two ha.isMetricCocoercive_C.1 n).le (norm_nonneg _)

/-- Convergence of the $M$-distance $\|x_n - x^\star\|_M$ to a finite nonnegative limit for every
solution $x^\star \in \mathrm{zer}(A + C)$. -/
theorem exists_tendsto_metricNorm_sub {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {xStar : H} (hxStar : xStar ∈ zeroSet (opAdd A (ofFun C))) :
    ∃ l ≥ 0, Tendsto (fun n ↦ metricNorm M (x n - xStar)) atTop (𝓝 l) := by
  obtain ⟨_, hdiss, L, _, hW⟩ := pfob_quasi_fejer_bundle ha hp hseq hxStar
  have hsecond : Tendsto (fun n ↦
      (lam n * (4 - 2 * lam n - γ n * β) / 2) *
        metricNorm M (pfobResidual β γ lam p x u n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hdiss.const_mul (eps ^ 2)⁻¹)
      (fun n ↦ mul_nonneg
        (div_nonneg (mul_nonneg (hp.lam_pos n).le (hp.four_sub_pos n).le) zero_le_two)
        (sq_nonneg _)) fun n ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hp.eps_sq_le_one_sub_zeta_sq n)
      (mul_nonneg (div_nonneg (mul_nonneg (hp.lam_pos n).le (hp.four_sub_pos n).le) zero_le_two)
        (sq_nonneg (metricNorm M (pfobResidual β γ lam p x u n))))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg eps))
    rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hp.eps_pos).ne', one_mul] at h2
    exact h2.trans_eq (by dsimp only [pfobDissipation]; ring)
  have hfirst_succ : Tendsto (fun n ↦ metricNorm M (x (n + 1) - xStar) ^ 2) atTop (𝓝 L) := by
    have heq : (fun n ↦ metricNorm M (x (n + 1) - xStar) ^ 2) =
        (fun n ↦ pfobLyapunov M β γ lam p x u xStar n -
          (lam n * (4 - 2 * lam n - γ n * β) / 2) *
            metricNorm M (pfobResidual β γ lam p x u n) ^ 2) := by
      ext n; rw [pfobLyapunov_apply]; dsimp only [pfobResidual]; ring
    rw [heq]; simpa only [sub_zero] using hW.sub hsecond
  have hfirst : Tendsto (fun n ↦ metricNorm M (x n - xStar) ^ 2) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1 (f := fun n ↦ metricNorm M (x n - xStar) ^ 2)).mp hfirst_succ
  refine ⟨Real.sqrt L, Real.sqrt_nonneg L, ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq (metricNorm_nonneg M _)] using
    (Real.continuous_sqrt.tendsto L).comp hfirst

/-- Boundedness of the sequence of iterates $(x_n)_{n \in \mathbb{N}}$. -/
theorem isBounded_range_of_isPFOBSeq {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨xStar, hxStar⟩ := ha.nonempty_zeroSet
  obtain ⟨l, _, hl⟩ := exists_tendsto_metricNorm_sub ha hp hseq hxStar
  obtain ⟨R, hR⟩ := hl.bddAbove_range
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖xStar‖ + max R 0 / Real.sqrt lMin, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hm_le : metricNorm M (x n - xStar) ≤ max R 0 :=
    (hR (Set.mem_range_self n)).trans (le_max_left R 0)
  have hnorm_sub : ‖x n - xStar‖ ≤ max R 0 / Real.sqrt lMin := by
    rw [le_div_iff₀' (Real.sqrt_pos.mpr hM.pos_lower)]
    exact (sqrt_lower_mul_norm_le_metricNorm hM (x n - xStar)).trans hm_le
  calc ‖x n‖ = ‖(x n - xStar) + xStar‖ := by congr 1; abel
    _ ≤ ‖x n - xStar‖ + ‖xStar‖ := norm_add_le _ _
    _ ≤ ‖xStar‖ + max R 0 / Real.sqrt lMin := by linarith

omit [CompleteSpace H] in
private lemma tendsto_toWeakSpace_of_tendsto {z : ℕ → H} {z₀ : H}
    (h : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (𝓝 (toWeakSpace ℝ H z₀)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ (f.continuous.tendsto z₀).comp h

/-- Weak-strong cluster inclusion: any weak subsequential limit of $(x_n)_{n \in \mathbb{N}}$
lies in $\mathrm{zer}(A + C)$. -/
theorem mem_zeroSet_of_tendsto_subseq_toWeakSpace {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : H}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z))) :
    z ∈ zeroSet (opAdd A (ofFun C)) := by
  have hpx : Tendsto (fun k ↦ p (φ k) - x (φ k)) atTop (𝓝 0) :=
    (tendsto_pfob_p_sub_x_zero ha hp hseq).comp hφ.tendsto_atTop
  have hpy : Tendsto (fun k ↦ p (φ k) - y (φ k)) atTop (𝓝 0) :=
    (tendsto_pfob_p_sub_y_zero ha hp hseq).comp hφ.tendsto_atTop
  have hp_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (p (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    have hpx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (p (φ k) - x (φ k))) atTop (𝓝 0) := by
      simpa only [map_zero] using tendsto_toWeakSpace_of_tendsto hpx
    have heq : (fun k ↦ toWeakSpace ℝ H (p (φ k))) =
        (fun k ↦ toWeakSpace ℝ H (p (φ k) - x (φ k)) + toWeakSpace ℝ H (x (φ k))) := by
      ext k; rw [← map_add, sub_add_cancel]
    rw [heq]; simpa only [zero_add] using hpx_weak.add hlim
  let v : ℕ → H := fun k ↦
    (1 / γ (φ k)) • M (y (φ k) - p (φ k)) + (C (p (φ k)) - C (y (φ k)))
  have hv_mem : ∀ k, v k ∈ opAdd A (ofFun C) (p (φ k)) := by
    intro k
    refine mem_opAdd_iff.mpr ⟨(1 / γ (φ k)) • M (y (φ k) - p (φ k)) - C (y (φ k)),
      hseq.pfobStep_mem ha.isMaximalMonotone_A (hp.gamma_pos (φ k)), C (p (φ k)),
      mem_ofFun_iff.mpr rfl, ?_⟩
    dsimp only [v]; abel
  obtain ⟨K, hLip⟩ := ha.isMetricCocoercive_C.lipschitzWith
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (1 / γ (φ k)) • M (y (φ k) - p (φ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [norm_zero, mul_zero] using hpy.norm.const_mul ((1 / eps) * ‖M‖))
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hp.gamma_pos (φ k)).le),
        show y (φ k) - p (φ k) = -(p (φ k) - y (φ k)) by abel, map_neg, norm_neg]
      have hγ_le := one_div_le_one_div_of_le hp.eps_pos (hp.gamma_ge (φ k))
      calc (1 / γ (φ k)) * ‖M (p (φ k) - y (φ k))‖
          ≤ (1 / γ (φ k)) * (‖M‖ * ‖p (φ k) - y (φ k)‖) :=
            mul_le_mul_of_nonneg_left (M.le_opNorm _) (one_div_nonneg.mpr (hp.gamma_pos (φ k)).le)
        _ ≤ (1 / eps) * (‖M‖ * ‖p (φ k) - y (φ k)‖) :=
            mul_le_mul_of_nonneg_right hγ_le (mul_nonneg (norm_nonneg M) (norm_nonneg _))
        _ = ((1 / eps) * ‖M‖) * ‖p (φ k) - y (φ k)‖ := by ring
    have h2 : Tendsto (fun k ↦ C (p (φ k)) - C (y (φ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [norm_zero, mul_zero] using hpy.norm.const_mul (K : ℝ))
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      simpa only [dist_eq_norm] using hLip.dist_le_mul (p (φ k)) (y (φ k))
    simpa only [v, add_zero] using h1.add h2
  exact mem_zeroSet_iff.mpr
    (ha.isMaximalMonotone_opAdd.mem_of_tendsto_toWeakSpace_of_tendsto hp_weak hv_lim hv_mem)

/-- $M$-metric Opial uniqueness: any two weak cluster points of $(x_n)_{n \in \mathbb{N}}$ lying
in $\mathrm{zer}(A + C)$ coincide. -/
theorem eq_of_tendsto_subseq_toWeakSpace {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u)
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ zeroSet (opAdd A (ofFun C)))
    (hz₂ : z₂ ∈ zeroSet (opAdd A (ofFun C)))
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, _, hl₁⟩ := exists_tendsto_metricNorm_sub ha hp hseq hz₁
  obtain ⟨l₂, _, hl₂⟩ := exists_tendsto_metricNorm_sub ha hp hseq hz₂
  have hsq₁ := hl₁.pow 2
  have hsq₂ := hl₂.pow 2
  have hdiff_id : ∀ a b n, metricNorm M (x n - b) ^ 2 =
      metricNorm M (x n - a) ^ 2 + 2 * ⟪M (a - b), x n - a⟫_ℝ +
        metricNorm M (a - b) ^ 2 := by
    intro a b n
    rw [show x n - b = (x n - a) + (a - b) by abel, metricNorm_add_sq hM,
      real_inner_comm (x n - a) (M (a - b))]
  have hinner₁ : Tendsto (fun k ↦ ⟪M (z₁ - z₂), x (φ k) - z₁⟫_ℝ) atTop (𝓝 0) := by
    simpa only [inner_sub_right, sub_self] using
      (tendsto_inner_of_tendsto_toWeakSpace hlim₁ (M (z₁ - z₂))).sub_const ⟪M (z₁ - z₂), z₁⟫_ℝ
  have hsq₁_sub : Tendsto (fun k ↦ metricNorm M (x (φ k) - z₁) ^ 2) atTop (𝓝 (l₁ ^ 2)) :=
    hsq₁.comp hφ.tendsto_atTop
  have hrel₁ : l₂ ^ 2 = l₁ ^ 2 + metricNorm M (z₁ - z₂) ^ 2 := by
    have hlim_rhs := (hsq₁_sub.add (hinner₁.const_mul 2)).add_const (metricNorm M (z₁ - z₂) ^ 2)
    simp only [← hdiff_id z₁ z₂, mul_zero, add_zero] at hlim_rhs
    exact tendsto_nhds_unique (hsq₂.comp hφ.tendsto_atTop) hlim_rhs
  have hinner₂ : Tendsto (fun k ↦ ⟪M (z₂ - z₁), x (ψ k) - z₂⟫_ℝ) atTop (𝓝 0) := by
    simpa only [inner_sub_right, sub_self] using
      (tendsto_inner_of_tendsto_toWeakSpace hlim₂ (M (z₂ - z₁))).sub_const ⟪M (z₂ - z₁), z₂⟫_ℝ
  have hsq₂_sub : Tendsto (fun k ↦ metricNorm M (x (ψ k) - z₂) ^ 2) atTop (𝓝 (l₂ ^ 2)) :=
    hsq₂.comp hψ.tendsto_atTop
  have hrel₂ : l₁ ^ 2 = l₂ ^ 2 + metricNorm M (z₂ - z₁) ^ 2 := by
    have hlim_rhs := (hsq₂_sub.add (hinner₂.const_mul 2)).add_const (metricNorm M (z₂ - z₁) ^ 2)
    simp only [← hdiff_id z₂ z₁, mul_zero, add_zero] at hlim_rhs
    exact tendsto_nhds_unique (hsq₁.comp hψ.tendsto_atTop) hlim_rhs
  rw [show z₂ - z₁ = -(z₁ - z₂) by abel, metricNorm_neg] at hrel₂
  exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hM).mp (sq_eq_zero_iff.mp (by linarith)))

/-- **Theorem 1**: Under standing assumptions on the monotone inclusion
$0 \in A x + C x$ and the algorithmic parameters $(\gamma_n, \lambda_n, \zeta_n)$, the iterate
sequence $(x_n)_{n \in \mathbb{N}}$ generated by forward-backward splitting with deviations
(`alg:PFOB`) converges weakly to a unique point in $\mathrm{zer}(A + C)$. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_isPFOBSeq
    {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun C)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hbnd := isBounded_range_of_isPFOBSeq ha hp hseq
  obtain ⟨xStar, φ, hφ, hlim⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hbnd
  have hxStar := mem_zeroSet_of_tendsto_subseq_toWeakSpace ha hp hseq hφ hlim
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
    tendsto_toWeakSpace_of_isBounded_of_subseq_eq hbnd fun ψ hψ z hz ↦
      eq_of_tendsto_subseq_toWeakSpace ha hp hseq hψ hφ
        (mem_zeroSet_of_tendsto_subseq_toWeakSpace ha hp hseq hψ hz) hxStar hz hlim
  exact ⟨xStar, ⟨hxStar, hweak⟩, fun z ⟨_, hz⟩ ↦
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz hweak)⟩

/-- In finite dimensions, the iterate sequence $(x_n)_{n \in \mathbb{N}}$ generated by
forward-backward splitting with deviations converges strongly to a point in
$\mathrm{zer}(A + C)$. -/
theorem tendsto_of_isPFOBSeq_of_finiteDimensional [FiniteDimensional ℝ H]
    {A : H → Set H} {C : H → H} {β eps : ℝ}
    {γ lam zeta : ℕ → ℝ} {x₀ : H} {x y p u : ℕ → H}
    (ha : MonotoneInclusionAssumptions hM A C β) (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsPFOBSeq hM A C β γ lam zeta x₀ x y p u) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun C)) ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hxStar, hweak⟩, hunique⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_isPFOBSeq ha hp hseq
  refine ⟨xStar, ⟨hxStar, tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hweak⟩, ?_⟩
  rintro z ⟨hz_mem, hz_lim⟩
  exact hunique z ⟨hz_mem, tendsto_toWeakSpace_of_tendsto hz_lim⟩

end WeakConvergence

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Existence of a valid `PFOB` trajectory with zero deviations ($u_n = 0$) from any initial point
$x_0 \in H$. -/
theorem exists_isPFOBSeq_zero_deviations (hM : IsMetricOperator M lMin lMax)
    (A : H → Set H) (C : H → H) (β : ℝ) (γ lam zeta : ℕ → ℝ)
    (hlam : ∀ n, 0 < lam n) (hd : ∀ n, 0 < 4 - 2 * lam n - γ n * β) (x₀ : H) :
    ∃ x y p u : ℕ → H, IsPFOBSeq hM A C β γ lam zeta x₀ x y p u := by
  let x : ℕ → H := Nat.rec x₀ fun n xn ↦
    xn + lam n • (pfobStepPoint hM A C (γ n) xn - xn)
  let p : ℕ → H := fun n ↦ pfobStepPoint hM A C (γ n) (x n)
  let u : ℕ → H := fun _ ↦ 0
  refine ⟨x, x, p, u, rfl, rfl, rfl, fun n ↦ ⟨rfl, rfl, ?_, (add_zero _).symm⟩⟩
  rw [pfobNormBoundSq_apply]
  simp only [u, metricNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  refine mul_nonneg (mul_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
  exact div_nonneg (mul_nonneg (mul_nonneg (hlam n).le (hd n).le) (hd (n + 1)).le)
    (mul_nonneg (by norm_num) (hlam (n + 1)).le)

/-- Nontrivial witness on $\mathbb{R}$ satisfying `MonotoneInclusionAssumptions`,
`ParamAssumptions`, and `IsPFOBSeq` with nonzero initial point $x_0 = 1$ converging to $0$. -/
theorem exists_nontrivial_pfob_witness :
    ∃ (A : ℝ → Set ℝ) (C : ℝ → ℝ) (β eps : ℝ) (γ lam zeta : ℕ → ℝ)
      (x y p u : ℕ → ℝ),
      MonotoneInclusionAssumptions (isMetricOperator_id (H := ℝ)) A C β ∧
      ParamAssumptions β eps γ lam zeta ∧
      IsPFOBSeq (isMetricOperator_id (H := ℝ)) A C β γ lam zeta 1 x y p u ∧
      (0 : ℝ) ∈ zeroSet (opAdd A (ofFun C)) := by
  let A : ℝ → Set ℝ := ofFun (fun _ : ℝ ↦ (0 : ℝ))
  let C : ℝ → ℝ := fun t ↦ t
  have hC : IsMetricCocoercive (isMetricOperator_id (H := ℝ)) 1 C := by
    rw [isMetricCocoercive_iff]
    refine ⟨zero_lt_one, fun a b ↦ ?_⟩
    have hle := metricInvNormSq_le_div_norm_sq (isMetricOperator_id (H := ℝ)) (C a - C b)
    rw [real_inner_self_eq_norm_sq]
    linarith
  have hzero : (0 : ℝ) ∈ zeroSet (opAdd A (ofFun C)) :=
    mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, mem_ofFun_iff.mpr rfl, 0,
      mem_ofFun_iff.mpr rfl, add_zero 0⟩)
  have hp : ParamAssumptions 1 (1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) :=
    ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ le_rfl, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  obtain ⟨x, y, p, u, hseq⟩ := exists_isPFOBSeq_zero_deviations (isMetricOperator_id (H := ℝ))
    A C 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) 1
  exact ⟨A, C, 1, 1 / 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, x, y, p, u,
    ⟨isMaximalMonotone_zero, hC, ⟨0, hzero⟩⟩, hp, hseq, hzero⟩

end NonVacuity

end Papers.arxiv_2203_00028

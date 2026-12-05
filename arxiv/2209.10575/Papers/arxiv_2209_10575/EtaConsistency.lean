module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.LogBarrierObjective
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.WeakConvexity

import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2209_10575.BasicExistence
import Papers.arxiv_2209_10575.LikelihoodDerivatives

/-!
# Consistency of the Relaxation Formulation as $\eta \to \infty$

Formalization under standard Lean axioms of Theorem 6 (`\label{thm:eta consistency}`) from
Section 5.2 of Aravkin, Burke, Sholokhov, and Zheng (`arXiv:2209.10575v1`): as $\eta_k \to
\infty$, global minimizers $z^k = (x^k, w^k)$ of the relaxed joint objective `\eqref{eq:relax2}`
satisfy $x^k - w^k \to 0$, and every cluster point $(\bar x, \bar w)$ satisfies $\bar x = \bar w
\in \mathcal{C}$ and globally minimizes the log-barrier LME problem
`\eqref{eq:log-barrier problem}` (`eta_consistency`, `eta_consistency_monotone_sequences`).

## Main declarations

- `eta_consistency`: cluster-point consistency for any sequence $\eta_k \to +\infty$.
- `eta_consistency_monotone_sequences`: monotone convergence of $a_k$, $b_k$, and
  $\|x^k - w^k\|_2$, boundedness of $\{z^k\}$, and cluster-point attainment of $v_\mu$.

## Source correspondence

Read against `FS-Theory.tex` (`arXiv:2209.10575v1`), Section 5.2
(`\label{ssec:existence and consistency}`): Theorem 6 (`\label{thm:eta consistency}`).
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology ComplexOrder

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Private Algebraic, Coercivity, and Asymptotic Helpers -/

private lemma sum_le_card_mul_norm_of_nonneg {q : ℕ} {γ : Euc q} (hγ : ∀ i, 0 ≤ γ i) :
    ∑ i, γ i ≤ (q : ℝ) * ‖γ‖ := by
  calc
    ∑ i : Fin q, γ i ≤ ∑ _i : Fin q, ‖γ‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.norm_of_nonneg (hγ i)] using PiLp.norm_apply_le γ i
    _ = (q : ℝ) * ‖γ‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma norm_sq_le_prod_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E × F) : ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg ‖x.1‖]
  · rw [max_eq_left h]; linarith [sq_nonneg ‖x.2‖]

private lemma prod_norm_le_l2_norm {p q : ℕ} (v : Euc p × Euc q) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact norm_sq_le_prod_norm_sq v
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma real_log_barrier_linear_lower_bound {q : ℕ} {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    {γ : Euc q} (hγ : ∀ j, 0 < γ j) :
    (q : ℝ) * (μ * (1 + Real.log a)) - a * ∑ j : Fin q, γ j ≤
      -μ * ∑ j : Fin q, Real.log (γ j / μ) := by
  have hterm : ∀ j : Fin q, μ * (1 + Real.log a) - a * γ j ≤ -(μ * Real.log (γ j / μ)) :=
    fun j ↦ by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha (hγ j)) hμ)
      have hdiv : γ j / μ = (a * γ j / μ) / a := by field_simp [ha.ne']
      have h1 : Real.log (γ j / μ) ≤ a * γ j / μ - 1 - Real.log a := by
        rw [hdiv, Real.log_div (div_pos (mul_pos ha (hγ j)) hμ).ne' ha.ne']; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hμ.le
      have hcancel : μ * (a * γ j / μ - 1 - Real.log a) = a * γ j - μ * (1 + Real.log a) := by
        field_simp [hμ.ne']; ring
      linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  linarith

private lemma exists_lower_bound_of_isLevelCompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {R : E → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (hR_lsc : LowerSemicontinuous R) (hR_lc : IsLevelCompact R) (hproper : ∃ w₀, R w₀ ≠ ⊤) :
    ∃ R₀ : ℝ, ∀ w : E, (R₀ : EReal) ≤ R w := by
  obtain ⟨w₀, hw₀_top⟩ := hproper
  let c₀ : ℝ := (R w₀).toReal
  let S₀ : Set E := {w | R w ≤ (c₀ : EReal)}
  have hw₀_mem : w₀ ∈ S₀ := show R w₀ ≤ (c₀ : EReal) from
    (EReal.coe_toReal hw₀_top (hR_bot w₀)).symm.le
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := (hR_lsc.lowerSemicontinuousOn S₀).exists_isMinOn
    ⟨w₀, hw₀_mem⟩ (hR_lc.isCompact_sublevel c₀)
  refine ⟨(R w₁).toReal, fun w ↦ ?_⟩
  rw [EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top c₀) hw₁_mem) (hR_bot w₁)]
  by_cases hw : w ∈ S₀
  · exact hw₁_min hw
  · exact (show R w₁ ≤ (c₀ : EReal) from hw₁_mem).trans
      (not_le.mp (show ¬ R w ≤ (c₀ : EReal) from hw)).le

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hbd : ∀ᶠ x : ℝ in atTop, ‖Real.log x / x‖ ≤ 2 / Real.sqrt x := by
    refine Filter.eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
    have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have h1 := Real.log_pow (Real.sqrt x) 2
      rw [Real.sq_sqrt hx_pos.le] at h1; simpa using h1
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hx) hx_pos.le)]
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog_le hx_pos.le
      _ = 2 / Real.sqrt x := by
        have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
        nth_rw 2 [hx_eq]; field_simp [hs_pos.ne']
  have hsqrt : Tendsto (fun x : ℝ ↦ (2 : ℝ) / Real.sqrt x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨(2 / ε) ^ 2 + 1, fun x hx ↦ ?_⟩
    have hsq : (2 / ε) ^ 2 < x := by linarith
    have hx_pos : 0 < x := lt_of_le_of_lt (sq_nonneg _) hsq
    have hs_gt : 2 / ε < Real.sqrt x := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    exact (div_lt_iff₀ hs_pos).mpr (mul_comm ε _ ▸ (div_lt_iff₀ hε).mp hs_gt)
  exact squeeze_zero_norm' hbd hsqrt

private lemma exists_minOn_lmeDiag_bound {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    ∃ B : ℝ, ∀ w : Euc p × Euc q, (∀ j, 0 ≤ w.2 j) →
      B ≤ lmeDiagNegLogLik n X Z Y Λ w.1 w.2 := by
  obtain ⟨wMin, -, hwMin⟩ := exists_minOn_lmeNegLogLik n X Z Y Λ hΛ
  refine ⟨lmeNegLogLik n X Z Y Λ wMin.1 wMin.2, fun w hw ↦ ?_⟩
  rw [lmeDiagNegLogLik_def]
  exact @hwMin (w.1, Matrix.diagonal w.2.ofLp) (Matrix.PosSemidef.diagonal hw)

/-! ### Theorem 6: Consistency as `η → ∞` -/

section EtaConsistency

private lemma relaxedJointObj_lower_bound_of_pos {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) (hR_coer : IsOneCoercive R)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (B b α a : ℝ), 0 < α ∧ 0 < a ∧
      ∀ {η : ℝ}, 0 < η → ∀ z : (Euc p × Euc q) × (Euc p × Euc q),
        relaxedJointObj n X Z Y Λ R η μ z ≠ ⊤ →
          z.2 ∈ nonnegCone p q ∧ z.1 ∈ nonnegCone p q ∧
            B + (q : ℝ) * (μ * (1 + Real.log a)) + b - α ^ 2 / (4 * η) +
                (η / 4) * ‖z.1 - z.2‖ ^ 2 ≤
              (relaxedJointObj n X Z Y Λ R η μ z).toReal := by
  obtain ⟨B, hB_le⟩ := exists_minOn_lmeDiag_bound n X Z Y Λ hΛ
  obtain ⟨α, hα, b, hR_lin⟩ := hR_coer.linear_lower_bound hR_bot hR_lsc
  let Q : ℝ := (q : ℝ) + 1
  have hQ_pos : 0 < Q := by positivity
  let a : ℝ := α / (2 * Q)
  have ha : 0 < a := div_pos hα (by positivity)
  refine ⟨B, b, α, a, hα, ha, fun {η} hη z hz_top ↦ ?_⟩
  have hz₂_cone : z.2 ∈ nonnegCone p q := by
    by_contra hnot
    exact hz_top (relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot η μ hnot)
  have hz₁_pos : ∀ j, 0 < z.1.2 j := by
    by_contra hnot; apply hz_top
    rw [relaxedJointObj_def, relaxedInnerObj_eq_top_of_pos n X Z Y Λ η hμ z.2 hnot,
      EReal.top_add_of_ne_bot (hR_bot z.2),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have hRz_top : R z.2 ≠ ⊤ := fun htop ↦ hz_top <| by
    rw [relaxedJointObj_def, htop,
      EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ η μ z.1 z.2),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have hval : (relaxedJointObj n X Z Y Λ R η μ z).toReal =
      lmeDiagNegLogLik n X Z Y Λ z.1.1 z.1.2 + (-μ * ∑ j : Fin q, Real.log (z.1.2 j / μ)) +
        couplingQuad η (z.1.1 - z.2.1) (z.1.2 - z.2.2) + (R z.2).toReal := by
    rw [relaxedJointObj_eq_coe_of_pos n X Z Y Λ η hμ hz₁_pos hz₂_cone (hR_bot z.2) hRz_top,
      EReal.toReal_coe]
  have hRz_lin : α * ‖z.2‖ + b ≤ (R z.2).toReal := by
    have h := hR_lin z.2
    rwa [← EReal.coe_toReal hRz_top (hR_bot z.2), EReal.coe_le_coe_iff] at h
  have hsum_le : a * ∑ j : Fin q, z.1.2 j ≤ (α / 2) * (‖z.2‖ + ‖z.1 - z.2‖) := by
    have h1 := sum_le_card_mul_norm_of_nonneg fun j ↦ (hz₁_pos j).le
    have h2 : ‖z.1.2‖ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := (le_max_right ‖z.1.1‖ ‖z.1.2‖).trans
      (by calc ‖z.1‖ = ‖z.2 + (z.1 - z.2)‖ := by simp
          _ ≤ ‖z.2‖ + ‖z.1 - z.2‖ := norm_add_le _ _)
    have hq_le_Q : (q : ℝ) ≤ Q := by dsimp [Q]; linarith
    have h3 := (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q))).trans
      (mul_le_mul_of_nonneg_right hq_le_Q (by positivity))
    have hmul := mul_le_mul_of_nonneg_left h3 ha.le
    have hcancel : a * (Q * (‖z.2‖ + ‖z.1 - z.2‖)) = (α / 2) * (‖z.2‖ + ‖z.1 - z.2‖) := by
      dsimp [a]; field_simp [hQ_pos.ne']
    rwa [hcancel] at hmul
  have hbar_lb : (q : ℝ) * (μ * (1 + Real.log a)) - (α / 2) * (‖z.2‖ + ‖z.1 - z.2‖) ≤
      -μ * ∑ j : Fin q, Real.log (z.1.2 j / μ) := by
    linarith [real_log_barrier_linear_lower_bound hμ ha hz₁_pos]
  have hquad_lb : (η / 2) * ‖z.1 - z.2‖ ^ 2 ≤ couplingQuad η (z.1.1 - z.2.1) (z.1.2 - z.2.2) := by
    rw [couplingQuad_def]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq (z.1 - z.2))
      (div_nonneg hη.le zero_le_two)
  have hsq_comp : -(α ^ 2 / (4 * η)) ≤ (η / 4) * ‖z.1 - z.2‖ ^ 2 - (α / 2) * ‖z.1 - z.2‖ := by
    have hpos : 0 ≤ (η / 4) * (‖z.1 - z.2‖ - α / η) ^ 2 := by positivity
    have hid : (η / 4) * (‖z.1 - z.2‖ - α / η) ^ 2 =
        (η / 4) * ‖z.1 - z.2‖ ^ 2 - (α / 2) * ‖z.1 - z.2‖ + α ^ 2 / (4 * η) := by
      field_simp [hη.ne']; ring
    linarith
  have hB := hB_le z.1 fun j ↦ (hz₁_pos j).le
  have hα_nn : 0 ≤ (α / 2) * ‖z.2‖ := mul_nonneg (half_pos hα).le (norm_nonneg _)
  refine ⟨hz₂_cone, fun j ↦ (hz₁_pos j).le, by linarith⟩

private lemma relaxedJointObj_eta_diff_tendsto_zero {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ}
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    {η : ℕ → ℝ} (hη_lim : Tendsto η atTop atTop)
    {z : ℕ → (Euc p × Euc q) × (Euc p × Euc q)}
    (hz_min : ∀ k, weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η k →
      IsMinOn (relaxedJointObj n X Z Y Λ R (η k) μ) Set.univ (z k)) :
    (∀ᶠ k in atTop, (z k).2 ∈ nonnegCone p q) ∧
      Tendsto (fun k ↦ (z k).1 - (z k).2) atTop (𝓝 0) := by
  obtain ⟨w₀, hw₀_cone, hw₀_top⟩ := hR_proper
  have hw₀_ge : ∀ j, 0 ≤ w₀.2 j := (mem_nonnegCone_iff w₀).mp hw₀_cone
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  have hbarEta_nn : 0 ≤ barEta := weakConvexityBarEta_nonneg n Z Λ _
  have hev_η : ∀ᶠ k in atTop, max barEta 1 < η k :=
    hη_lim.eventually (Filter.eventually_gt_atTop (max barEta 1))
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · obtain ⟨B, hB_le⟩ := exists_minOn_lmeDiag_bound n X Z Y Λ hΛ
    obtain ⟨R₀, hR₀_le⟩ := exists_lower_bound_of_isLevelCompact hR_bot hR_lsc (hR_cond.1 rfl)
      ⟨w₀, hw₀_top⟩
    let c₀ : ℝ := lmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2 + (R w₀).toReal
    have hev_prop : ∀ᶠ k in atTop, (z k).2 ∈ nonnegCone p q ∧
        ‖(z k).1 - (z k).2‖ ^ 2 ≤ 2 * max 0 (c₀ - B - R₀) / η k := by
      refine hev_η.mono fun k hk ↦ ?_
      have hk_bar : barEta < η k := (le_max_left _ _).trans_lt hk
      have hk_pos : 0 < η k := hbarEta_nn.trans_lt hk_bar
      have hz_le_w₀ : relaxedJointObj n X Z Y Λ R (η k) 0 (z k) ≤
          relaxedJointObj n X Z Y Λ R (η k) 0 (w₀, w₀) := hz_min k hk_bar (Set.mem_univ (w₀, w₀))
      have hmin_le : relaxedJointObj n X Z Y Λ R (η k) 0 (z k) ≤ (c₀ : EReal) := by
        refine hz_le_w₀.trans_eq ?_
        rw [relaxedJointObj_eq_coe_of_zero n X Z Y Λ (η k) hw₀_ge hw₀_cone (hR_bot w₀) hw₀_top]
        simp [c₀]
      have hz_top : relaxedJointObj n X Z Y Λ R (η k) 0 (z k) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top c₀) hmin_le
      have hz₂_cone : (z k).2 ∈ nonnegCone p q := by
        by_contra hnot
        exact hz_top (relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot (η k) 0 hnot)
      have hz₁_cone : (z k).1 ∈ nonnegCone p q := by
        by_contra hnot; apply hz_top
        rw [relaxedJointObj_def, relaxedInnerObj_eq_top_of_zero n X Z Y Λ (η k) (z k).2 hnot,
          EReal.top_add_of_ne_bot (hR_bot (z k).2),
          EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
      have hRz_top : R (z k).2 ≠ ⊤ := fun htop ↦ hz_top <| by
        rw [relaxedJointObj_def, htop,
          EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ (η k) 0 (z k).1 (z k).2),
          EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
      rw [relaxedJointObj_eq_coe_of_zero n X Z Y Λ (η k) ((mem_nonnegCone_iff _).mp hz₁_cone)
        hz₂_cone (hR_bot _) hRz_top, EReal.coe_le_coe_iff] at hmin_le
      have hR₀_z : R₀ ≤ (R (z k).2).toReal := by
        have h := hR₀_le (z k).2
        rwa [← EReal.coe_toReal hRz_top (hR_bot _), EReal.coe_le_coe_iff] at h
      have hquad : (η k / 2) * ‖(z k).1 - (z k).2‖ ^ 2 ≤
          couplingQuad (η k) ((z k).1.1 - (z k).2.1) ((z k).1.2 - (z k).2.2) := by
        rw [couplingQuad_def]
        exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq ((z k).1 - (z k).2))
          (div_nonneg hk_pos.le zero_le_two)
      have hdiff_le : (η k / 2) * ‖(z k).1 - (z k).2‖ ^ 2 ≤ max 0 (c₀ - B - R₀) :=
        (by linarith [hB_le (z k).1 ((mem_nonnegCone_iff _).mp hz₁_cone)] :
          (η k / 2) * ‖(z k).1 - (z k).2‖ ^ 2 ≤ c₀ - B - R₀).trans (le_max_right 0 _)
      exact ⟨hz₂_cone, (le_div_iff₀ hk_pos).mpr (by linarith)⟩
    refine ⟨hev_prop.mono fun k hk ↦ hk.1, ?_⟩
    have hup : Tendsto (fun k ↦ 2 * max 0 (c₀ - B - R₀) / η k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hη_lim).const_mul
        (2 * max 0 (c₀ - B - R₀))
    have hsq := squeeze_zero' (Filter.Eventually.of_forall fun k ↦ sq_nonneg _)
      (hev_prop.mono fun k hk ↦ hk.2) hup
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  · obtain ⟨B, b, α, a, hα, ha, hlow⟩ :=
      relaxedJointObj_lower_bound_of_pos n X Z Y Λ hΛ hR_bot hR_lsc (hR_cond.2 hμ_pos) hμ_pos
    let u : ℕ → Euc p × Euc q := fun k ↦
      (w₀.1, WithLp.toLp 2 fun j ↦ max (w₀.2 j) (1 / η k))
    have hu_tend : Tendsto u atTop (𝓝 w₀) := by
      have h2 : Tendsto (fun k ↦ WithLp.toLp 2 fun j ↦ max (w₀.2 j) (1 / η k)) atTop (𝓝 w₀.2) := by
        have hcomp : Tendsto (fun k (j : Fin q) ↦ max (w₀.2 j) (1 / η k)) atTop (𝓝 w₀.2.ofLp) := by
          rw [tendsto_pi_nhds]
          intro j
          have hinv : Tendsto (fun k ↦ 1 / η k) atTop (𝓝 0) := by
            simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hη_lim
          simpa [max_eq_left (hw₀_ge j)] using (tendsto_const_nhds (x := w₀.2 j)).max hinv
        simpa [Function.comp_def] using
          (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).continuousAt.tendsto.comp hcomp
      exact tendsto_const_nhds.prodMk_nhds h2
    have hL_tend : Tendsto (fun k ↦ lmeDiagNegLogLik n X Z Y Λ (u k).1 (u k).2) atTop
        (𝓝 (lmeDiagNegLogLik n X Z Y Λ w₀.1 w₀.2)) :=
      ((contDiffOn_lmeDiagNegLogLik (r := 0) n X Z Y Λ).continuousOn.continuousAt
        ((isOpen_lmePosDefDomain n Z Λ).mem_nhds
          (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hw₀_cone))).tendsto.comp hu_tend
    obtain ⟨L₀, hL₀⟩ := hL_tend.isBoundedUnder_le
    rw [Filter.eventually_map] at hL₀
    let C₁ : ℝ := L₀ + (q : ℝ) / 2 + (q : ℝ) * μ * Real.log μ + (R w₀).toReal
    let C₂ : ℝ := C₁ - (B + (q : ℝ) * (μ * (1 + Real.log a)) + b)
    have hev_prop : ∀ᶠ k in atTop, (z k).2 ∈ nonnegCone p q ∧
        ‖(z k).1 - (z k).2‖ ^ 2 ≤
          4 * max 0 C₂ / η k + 4 * (q : ℝ) * μ * (Real.log (η k) / η k) + α ^ 2 / (η k) ^ 2 := by
      refine (hev_η.and hL₀).mono fun k ⟨hk, hLk⟩ ↦ ?_
      have hk_bar : barEta < η k := (le_max_left _ _).trans_lt hk
      have hk_gt1 : 1 < η k := (le_max_right _ _).trans_lt hk
      have hk_pos : 0 < η k := zero_lt_one.trans hk_gt1
      have hu_pos : ∀ j, 0 < (u k).2 j := fun j ↦
        lt_of_lt_of_le (one_div_pos.mpr hk_pos) (le_max_right _ _)
      have hlog_ub : -μ * ∑ j : Fin q, Real.log ((u k).2 j / μ) ≤
          (q : ℝ) * μ * Real.log μ + (q : ℝ) * μ * Real.log (η k) := by
        have hterm : ∀ j : Fin q, -μ * Real.log ((u k).2 j / μ) ≤
            μ * Real.log μ + μ * Real.log (η k) := fun j ↦ by
          have hlog : Real.log ((1 / η k) / μ) ≤ Real.log ((u k).2 j / μ) :=
            Real.log_le_log (div_pos (one_div_pos.mpr hk_pos) hμ_pos)
              (div_le_div_of_nonneg_right (le_max_right (w₀.2 j) (1 / η k)) hμ_pos.le)
          have heq : Real.log ((1 / η k) / μ) = -(Real.log μ + Real.log (η k)) := by
            rw [Real.log_div (one_div_pos.mpr hk_pos).ne' hμ_pos.ne', one_div, Real.log_inv]; ring
          rw [heq] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hμ_pos.le
          have hneg : -(μ * Real.log ((u k).2 j / μ)) ≤ -(μ * -(Real.log μ + Real.log (η k))) :=
            neg_le_neg hmul
          linarith [show -μ * Real.log ((u k).2 j / μ) = -(μ * Real.log ((u k).2 j / μ)) by ring,
            show -(μ * -(Real.log μ + Real.log (η k))) = μ * Real.log μ + μ * Real.log (η k) by
              ring]
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        rw [Finset.mul_sum]
        calc ∑ j : Fin q, -μ * Real.log ((u k).2 j / μ)
            ≤ (q : ℝ) * (μ * Real.log μ + μ * Real.log (η k)) := hsum
          _ = (q : ℝ) * μ * Real.log μ + (q : ℝ) * μ * Real.log (η k) := by ring
      have hquad_ub : couplingQuad (η k) ((u k).1 - w₀.1) ((u k).2 - w₀.2) ≤ (q : ℝ) / 2 := by
        rw [couplingQuad_def]
        have h1 : ‖(u k).1 - w₀.1‖ ^ 2 = 0 := by simp [u]
        have h2 : ‖(u k).2 - w₀.2‖ ^ 2 ≤ (q : ℝ) / (η k) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin q, ‖(u k).2 j - w₀.2 j‖ ^ 2
              ≤ ∑ _j : Fin q, (1 / η k) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                have hnn : 0 ≤ max (w₀.2 j) (1 / η k) - w₀.2 j := sub_nonneg.mpr (le_max_left _ _)
                have hle : max (w₀.2 j) (1 / η k) - w₀.2 j ≤ 1 / η k := by
                  rcases le_total (w₀.2 j) (1 / η k) with h | h
                  · rw [max_eq_right h]; linarith [hw₀_ge j]
                  · rw [max_eq_left h, sub_self]; positivity
                rw [Real.norm_of_nonneg hnn]; exact pow_le_pow_left₀ hnn hle 2
            _ = (q : ℝ) / (η k) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                one_div, inv_pow, div_eq_mul_inv]
        have hmul := mul_le_mul_of_nonneg_left (by linarith : ‖(u k).1 - w₀.1‖ ^ 2 +
          ‖(u k).2 - w₀.2‖ ^ 2 ≤ (q : ℝ) / (η k) ^ 2) (div_nonneg hk_pos.le zero_le_two)
        have hle1 : (η k / 2) * ((q : ℝ) / (η k) ^ 2) = (q : ℝ) / (2 * η k) := by
          field_simp [hk_pos.ne']
        exact hmul.trans (hle1.le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg q) two_pos
          (by linarith)))
      have hz_le_u : relaxedJointObj n X Z Y Λ R (η k) μ (z k) ≤
          relaxedJointObj n X Z Y Λ R (η k) μ (u k, w₀) := hz_min k hk_bar (Set.mem_univ (u k, w₀))
      conv_rhs at hz_le_u =>
        rw [relaxedJointObj_eq_coe_of_pos n X Z Y Λ (η k) hμ_pos hu_pos hw₀_cone (hR_bot w₀)
          hw₀_top]
      have hz_top : relaxedJointObj n X Z Y Λ R (η k) μ (z k) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hz_le_u
      obtain ⟨hz₂_cone, -, hlow_k⟩ := hlow hk_pos (z k) hz_top
      rw [← EReal.coe_toReal hz_top (relaxedJointObj_ne_bot n X Z Y Λ hR_bot _ _ _),
        EReal.coe_le_coe_iff] at hz_le_u
      have hdiff_mul : (η k / 4) * ‖(z k).1 - (z k).2‖ ^ 2 ≤
          max 0 C₂ + (q : ℝ) * μ * Real.log (η k) + α ^ 2 / (4 * η k) := by
        have h1 : (η k / 4) * ‖(z k).1 - (z k).2‖ ^ 2 ≤
            C₂ + (q : ℝ) * μ * Real.log (η k) + α ^ 2 / (4 * η k) := by
          dsimp [C₁, C₂] at *; linarith
        linarith [le_max_right (0 : ℝ) C₂]
      refine ⟨hz₂_cone, ?_⟩
      have hdiv := div_le_div_of_nonneg_right hdiff_mul
        (div_pos hk_pos (by norm_num : (0 : ℝ) < 4)).le
      have hlhs : ((η k / 4) * ‖(z k).1 - (z k).2‖ ^ 2) / (η k / 4) = ‖(z k).1 - (z k).2‖ ^ 2 := by
        field_simp [hk_pos.ne']
      have hrhs : (max 0 C₂ + (q : ℝ) * μ * Real.log (η k) + α ^ 2 / (4 * η k)) / (η k / 4) =
          4 * max 0 C₂ / η k + 4 * (q : ℝ) * μ * (Real.log (η k) / η k) + α ^ 2 / (η k) ^ 2 := by
        field_simp [hk_pos.ne']
      rwa [hlhs, hrhs] at hdiv
    refine ⟨hev_prop.mono fun k hk ↦ hk.1, ?_⟩
    have h1 : Tendsto (fun k ↦ 4 * max 0 C₂ / η k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hη_lim).const_mul (4 * max 0 C₂)
    have h2 : Tendsto (fun k ↦ 4 * (q : ℝ) * μ * (Real.log (η k) / η k)) atTop (𝓝 0) := by
      simpa using (tendsto_log_div_self_atTop.comp hη_lim).const_mul (4 * (q : ℝ) * μ)
    have h3 : Tendsto (fun k ↦ α ^ 2 / (η k) ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k ↦ (η k) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hη_lim
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul (α ^ 2)
    have hsq := squeeze_zero' (Filter.Eventually.of_forall fun k ↦ sq_nonneg _)
      (hev_prop.mono fun k hk ↦ hk.2) (by simpa using (h1.add h2).add h3)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-- **Theorem 6 (Consistency as $\eta \to \infty$)**: for any sequence $\eta_k \to +\infty$ and
sequence of global minimizers $z_k = (x_k, w_k)$ of the relaxed joint objective
`\eqref{eq:relax2}`, every cluster point $\bar z = (\bar x, \bar w)$ satisfies
$\bar x = \bar w \in \mathcal{C}$ and minimizes the log-barrier LME objective
`\eqref{eq:log-barrier problem}` globally. -/
theorem eta_consistency {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ}
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_proper : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    {η : ℕ → ℝ} (hη_lim : Tendsto η atTop atTop)
    {z : ℕ → (Euc p × Euc q) × (Euc p × Euc q)}
    (hz_min : ∀ k, weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η k →
      IsMinOn (relaxedJointObj n X Z Y Λ R (η k) μ) Set.univ (z k))
    {zBar : (Euc p × Euc q) × (Euc p × Euc q)}
    (hz_clust : MapClusterPt zBar atTop z) :
    zBar.1 = zBar.2 ∧ zBar.1 ∈ nonnegCone p q ∧
      IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) Set.univ zBar.1 := by
  obtain ⟨hev_cone, hdiff_lim⟩ :=
    relaxedJointObj_eta_diff_tendsto_zero n X Z Y Λ hΛ hμ hR_bot hR_lsc hR_cond hR_proper
      hη_lim hz_min
  obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hz_clust.tendsto_subseq
  have hdiff_sub := hdiff_lim.comp hψ_mono.tendsto_atTop
  have hdiff_sub2 : Tendsto (fun j ↦ (z (ψ j)).1 - (z (ψ j)).2) atTop (𝓝 (zBar.1 - zBar.2)) :=
    (continuous_fst.continuousAt.tendsto.comp hψ_tend).sub
      (continuous_snd.continuousAt.tendsto.comp hψ_tend)
  have hxy : zBar.1 = zBar.2 := sub_eq_zero.mp (tendsto_nhds_unique hdiff_sub2 hdiff_sub)
  have hev_cone_sub : ∀ᶠ j in atTop, (z (ψ j)).2 ∈ nonnegCone p q :=
    hψ_mono.tendsto_atTop.eventually hev_cone
  have hzBar1_cone : zBar.1 ∈ nonnegCone p q := hxy ▸
    (isClosed_nonnegCone p q).mem_of_tendsto (continuous_snd.continuousAt.tendsto.comp hψ_tend)
      hev_cone_sub
  refine ⟨hxy, hzBar1_cone, fun u _ ↦ ?_⟩
  change logBarrierLmeObj n X Z Y Λ R μ zBar.1 ≤ logBarrierLmeObj n X Z Y Λ R μ u
  by_cases hu_top : logBarrierLmeObj n X Z Y Λ R μ u = ⊤
  · rw [hu_top]; exact le_top
  let f : (Euc p × Euc q) × (Euc p × Euc q) → EReal := fun p ↦
    ((lmeDiagNegLogLik n X Z Y Λ p.1.1 p.1.2 : ℝ) : EReal) + logBarrier q μ p.1.2 + R p.2
  have hf_lsc : LowerSemicontinuousAt f zBar := by
    have hcont_L1 : ContinuousAt (fun x : Euc p × Euc q ↦
        ((lmeDiagNegLogLik n X Z Y Λ x.1 x.2 : ℝ) : EReal)) zBar.1 :=
      continuous_coe_real_ereal.continuousAt.comp
        ((contDiffOn_lmeDiagNegLogLik (r := 0) n X Z Y Λ).continuousOn.continuousAt
          ((isOpen_lmePosDefDomain n Z Λ).mem_nhds
            (nonnegCone_subset_lmePosDefDomain n Z Λ hΛ hzBar1_cone)))
    have hcont_L : ContinuousAt (fun p : (Euc p × Euc q) × (Euc p × Euc q) ↦
        ((lmeDiagNegLogLik n X Z Y Λ p.1.1 p.1.2 : ℝ) : EReal)) zBar :=
      hcont_L1.comp continuous_fst.continuousAt
    have hlsc_B : LowerSemicontinuousAt (fun p : (Euc p × Euc q) × (Euc p × Euc q) ↦
        logBarrier q μ p.1.2) zBar :=
      ((lowerSemicontinuous_logBarrier hμ).comp
        (continuous_snd.comp continuous_fst)).lowerSemicontinuousAt zBar
    have hlsc_R : LowerSemicontinuousAt (fun p : (Euc p × Euc q) × (Euc p × Euc q) ↦ R p.2) zBar :=
      (hR_lsc.comp continuous_snd).lowerSemicontinuousAt zBar
    have hlsc_LB := hcont_L.lowerSemicontinuousAt.add' hlsc_B
      (EReal.continuousAt_add (.inr (logBarrier_ne_bot q μ zBar.1.2)) (.inl (EReal.coe_ne_bot _)))
    have hLB_bot : ((lmeDiagNegLogLik n X Z Y Λ zBar.1.1 zBar.1.2 : ℝ) : EReal) +
        logBarrier q μ zBar.1.2 ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, logBarrier_ne_bot q μ zBar.1.2⟩
    exact hlsc_LB.add' hlsc_R (EReal.continuousAt_add (.inr (hR_bot zBar.2)) (.inl hLB_bot))
  have hf_zBar : f zBar = logBarrierLmeObj n X Z Y Λ R μ zBar.1 := by
    dsimp [f]
    rw [← hxy, logBarrierLmeObj_def, regularizedLmeObj_def,
      VariationalAnalysis.charIndicator_of_mem hzBar1_cone, add_zero]
    abel
  have hev_η : ∀ᶠ j in atTop,
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η (ψ j) :=
    (hη_lim.comp hψ_mono.tendsto_atTop).eventually (Filter.eventually_gt_atTop _)
  have hev_le : ∀ᶠ j in atTop, f (z (ψ j)) ≤ logBarrierLmeObj n X Z Y Λ R μ u := by
    refine (hev_η.and hev_cone_sub).mono fun j ⟨hjη, hjcone⟩ ↦ ?_
    have hj_pos : 0 ≤ η (ψ j) :=
      (weakConvexityBarEta_nonneg n Z Λ fun i ↦ (hΛ i).isHermitian).trans hjη.le
    have hq_nn : (0 : EReal) ≤
        ((couplingQuad (η (ψ j)) ((z (ψ j)).1.1 - (z (ψ j)).2.1)
          ((z (ψ j)).1.2 - (z (ψ j)).2.2) : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (couplingQuad_nonneg hj_pos _ _)
    have hf_le_r : f (z (ψ j)) ≤ relaxedJointObj n X Z Y Λ R (η (ψ j)) μ (z (ψ j)) := by
      dsimp [f]
      rw [relaxedJointObj_def, relaxedInnerObj_def,
        VariationalAnalysis.charIndicator_of_mem hjcone, add_zero]
      calc f (z (ψ j)) = f (z (ψ j)) + 0 := (add_zero _).symm
        _ ≤ f (z (ψ j)) + ((couplingQuad (η (ψ j)) ((z (ψ j)).1.1 - (z (ψ j)).2.1)
            ((z (ψ j)).1.2 - (z (ψ j)).2.2) : ℝ) : EReal) := add_le_add le_rfl hq_nn
        _ = _ := by dsimp [f]; abel
    have hmin_u : relaxedJointObj n X Z Y Λ R (η (ψ j)) μ (z (ψ j)) ≤
        relaxedJointObj n X Z Y Λ R (η (ψ j)) μ (u, u) := hz_min (ψ j) hjη (Set.mem_univ (u, u))
    rw [relaxedJointObj_diag_eq_logBarrierLmeObj] at hmin_u
    exact hf_le_r.trans hmin_u
  rw [← hf_zBar]
  by_contra! hgt
  obtain ⟨j, hj1, hj2⟩ := (hev_le.and (hψ_tend.eventually (hf_lsc _ hgt))).exists
  exact not_le_of_gt hj2 hj1

/-- **Theorem 6 (Monotone-Sequence Proof of Consistency as $\eta \to \infty$)**: when
$\{\eta_k\}$ is strictly increasing with $\bar\eta < \eta_0$ and $\eta_k \to +\infty$, and
`R` is interior proper, the objective sequence $a_k$, the uncoupled sequence $b_k$, and the
Euclidean gap $\|x^k - w^k\|_2$ are monotone, bounded, and convergent, $\{z^k\}$ is bounded
and admits cluster points, and every cluster point $\bar z = (\bar x, \bar w)$ satisfies
$\bar x = \bar w \in \mathcal{C}$ and attains the optimal value $v_\mu$. -/
theorem eta_consistency_monotone_sequences {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, EuclideanSpace ℝ (Fin (n i))) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {μ : ℝ}
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_int : ∃ w₀ ∈ nonnegCone p q, (0 < μ → ∀ j, 0 < w₀.2 j) ∧ R w₀ ≠ ⊤)
    {η : ℕ → ℝ} (hη_mono : StrictMono η)
    (hη_gt : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η 0)
    (hη_lim : Tendsto η atTop atTop)
    {z : ℕ → (Euc p × Euc q) × (Euc p × Euc q)}
    (hz_min : ∀ k, IsMinOn (relaxedJointObj n X Z Y Λ R (η k) μ) Set.univ (z k)) :
    ∃ xOpt ∈ nonnegCone p q, (0 < μ → ∀ j, 0 < xOpt.2 j) ∧
      logBarrierLmeObj n X Z Y Λ R μ xOpt ≠ ⊤ ∧
      IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) Set.univ xOpt ∧
      let vMu := (logBarrierLmeObj n X Z Y Λ R μ xOpt).toReal
      let a : ℕ → ℝ := fun k ↦ (relaxedJointObj n X Z Y Λ R (η k) μ (z k)).toReal
      let b : ℕ → ℝ := fun k ↦
        (((lmeDiagNegLogLik n X Z Y Λ (z k).1.1 (z k).1.2 : ℝ) : EReal) +
          logBarrier q μ (z k).1.2 + R (z k).2).toReal
      Monotone a ∧ Monotone b ∧ (∀ k, b k ≤ a k ∧ a k ≤ vMu) ∧
        Antitone (fun k ↦ ‖WithLp.toLp 2 ((z k).1 - (z k).2)‖) ∧
        Tendsto (fun k ↦ ‖WithLp.toLp 2 ((z k).1 - (z k).2)‖) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖(z k).1 - (z k).2‖) atTop (𝓝 0) ∧
        Bornology.IsBounded (Set.range z) ∧
        (∃ zBar, MapClusterPt zBar atTop z) ∧
        ∀ zBar, MapClusterPt zBar atTop z →
          zBar.1 = zBar.2 ∧ zBar.1 ∈ nonnegCone p q ∧
            IsMinOn (logBarrierLmeObj n X Z Y Λ R μ) Set.univ zBar.1 ∧
            logBarrierLmeObj n X Z Y Λ R μ zBar.1 = (vMu : EReal) := by
  obtain ⟨xOpt, hxOpt_cone, hxOpt_pos, hxOpt_top, hxOpt_min, -⟩ :=
    exists_finite_minOn_logBarrierLme n X Z Y Λ hΛ hμ hR_bot hR_lsc hR_cond hR_int
  let vMu : ℝ := (logBarrierLmeObj n X Z Y Λ R μ xOpt).toReal
  have hvMu_eq : (vMu : EReal) = logBarrierLmeObj n X Z Y Λ R μ xOpt :=
    EReal.coe_toReal hxOpt_top (logBarrierLmeObj_ne_bot n X Z Y Λ hR_bot μ xOpt)
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    (weakConvexityBarEta_nonneg n Z Λ _).trans_lt
      (hη_gt.trans_le (hη_mono.monotone (Nat.zero_le k)))
  let a : ℕ → ℝ := fun k ↦ (relaxedJointObj n X Z Y Λ R (η k) μ (z k)).toReal
  let b : ℕ → ℝ := fun k ↦
    (((lmeDiagNegLogLik n X Z Y Λ (z k).1.1 (z k).1.2 : ℝ) : EReal) +
      logBarrier q μ (z k).1.2 + R (z k).2).toReal
  let d : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 ((z k).1 - (z k).2)‖
  have hle_vMu : ∀ k, relaxedJointObj n X Z Y Λ R (η k) μ (z k) ≤ (vMu : EReal) := fun k ↦ by
    have h1 : relaxedJointObj n X Z Y Λ R (η k) μ (z k) ≤
        relaxedJointObj n X Z Y Λ R (η k) μ (xOpt, xOpt) := hz_min k (Set.mem_univ (xOpt, xOpt))
    rwa [relaxedJointObj_diag_eq_logBarrierLmeObj, ← hvMu_eq] at h1
  have hz_top : ∀ k, relaxedJointObj n X Z Y Λ R (η k) μ (z k) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top vMu) (hle_vMu k)
  have hz₂_cone : ∀ k, (z k).2 ∈ nonnegCone p q := fun k ↦ by
    by_contra hnot
    exact hz_top k (relaxedJointObj_eq_top_of_not_nonneg_right n X Z Y Λ hR_bot (η k) μ hnot)
  have hlog_top : ∀ k, logBarrier q μ (z k).1.2 ≠ ⊤ := fun k htop ↦ hz_top k <| by
    rw [relaxedJointObj_def, relaxedInnerObj_def, htop, EReal.coe_add_top, EReal.top_add_coe,
      EReal.top_add_of_ne_bot (hR_bot (z k).2),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have hR_top : ∀ k, R (z k).2 ≠ ⊤ := fun k htop ↦ hz_top k <| by
    rw [relaxedJointObj_def, htop,
      EReal.add_top_of_ne_bot (relaxedInnerObj_ne_bot n X Z Y Λ (η k) μ (z k).1 (z k).2),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have ha_eq : ∀ k, (a k : EReal) = relaxedJointObj n X Z Y Λ R (η k) μ (z k) := fun k ↦
    EReal.coe_toReal (hz_top k) (relaxedJointObj_ne_bot n X Z Y Λ hR_bot (η k) μ (z k))
  have hfb_eq : ∀ k j,
      relaxedJointObj n X Z Y Λ R (η j) μ (z k) =
        ((b k + (η j / 2) * d k ^ 2 : ℝ) : EReal) := fun k j ↦ by
    have hquad_eq : couplingQuad (η j) ((z k).1.1 - (z k).2.1) ((z k).1.2 - (z k).2.2) =
        (η j / 2) * d k ^ 2 := by
      dsimp [d]; rw [couplingQuad_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hb_eq : (b k : EReal) = ((lmeDiagNegLogLik n X Z Y Λ (z k).1.1 (z k).1.2 : ℝ) : EReal) +
        logBarrier q μ (z k).1.2 + R (z k).2 := EReal.coe_toReal
      (EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) (hlog_top k)) (hR_top k))
      (EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
        ⟨EReal.coe_ne_bot _, logBarrier_ne_bot q μ _⟩, hR_bot _⟩)
    rw [relaxedJointObj_def, relaxedInnerObj_def, VariationalAnalysis.charIndicator_of_mem
      (hz₂_cone k), add_zero, hquad_eq]
    have hrearr :
        ((lmeDiagNegLogLik n X Z Y Λ (z k).1.1 (z k).1.2 : ℝ) : EReal) +
            logBarrier q μ (z k).1.2 + (((η j / 2) * d k ^ 2 : ℝ) : EReal) + R (z k).2 =
          (((lmeDiagNegLogLik n X Z Y Λ (z k).1.1 (z k).1.2 : ℝ) : EReal) +
            logBarrier q μ (z k).1.2 + R (z k).2) + (((η j / 2) * d k ^ 2 : ℝ) : EReal) := by
      abel
    rw [hrearr, ← hb_eq, ← EReal.coe_add]
  have ha_split : ∀ k, a k = b k + (η k / 2) * d k ^ 2 := fun k ↦ by
    have h := (ha_eq k).trans (hfb_eq k k); rwa [EReal.coe_eq_coe_iff] at h
  have hmin_real : ∀ k l, b k + (η k / 2) * d k ^ 2 ≤ b l + (η k / 2) * d l ^ 2 := fun k l ↦ by
    have h : relaxedJointObj n X Z Y Λ R (η k) μ (z k) ≤
        relaxedJointObj n X Z Y Λ R (η k) μ (z l) := hz_min k (Set.mem_univ (z l))
    rwa [hfb_eq k k, hfb_eq l k, EReal.coe_le_coe_iff] at h
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    have h1 := hmin_real k (k + 1)
    have h2 : (η k / 2) * d (k + 1) ^ 2 ≤ (η (k + 1) / 2) * d (k + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hη_mono.monotone (Nat.le_succ k))
        zero_le_two) (sq_nonneg _)
    rw [ha_split k, ha_split (k + 1)]; linarith
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun k ↦ by
    have h1 := hmin_real k (k + 1); have h2 := hmin_real (k + 1) k
    have hη_lt : 0 < (η (k + 1) - η k) / 2 := div_pos (sub_pos.mpr (hη_mono (Nat.lt_succ_self k)))
      two_pos
    have hsq : d (k + 1) ^ 2 ≤ d k ^ 2 := le_of_mul_le_mul_left (by linarith) hη_lt
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦ by
    have h1 := hmin_real k (k + 1)
    have hquad_le := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd_anti (Nat.le_succ k)) 2)
      (div_nonneg (hη_pos k).le zero_le_two)
    linarith
  have hba_le : ∀ k, b k ≤ a k ∧ a k ≤ vMu := fun k ↦
    ⟨by rw [ha_split k]; exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (hη_pos k).le
        zero_le_two) (sq_nonneg _)),
      by have h := hle_vMu k; rwa [← ha_eq k, EReal.coe_le_coe_iff] at h⟩
  have hd_tend : Tendsto d atTop (𝓝 0) := by
    have hsq_le : ∀ k, d k ^ 2 ≤ 2 * max 0 (vMu - b 0) / η k := fun k ↦ by
      have hb0 := hb_mono (Nat.zero_le k); have hba := hba_le k; rw [ha_split k] at hba
      rw [le_div_iff₀ (hη_pos k)]
      linarith [(by linarith : (η k / 2) * d k ^ 2 ≤ vMu - b 0).trans (le_max_right 0 _)]
    have hup : Tendsto (fun k ↦ 2 * max 0 (vMu - b 0) / η k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hη_lim).const_mul
        (2 * max 0 (vMu - b 0))
    have hsq := squeeze_zero (fun k ↦ sq_nonneg _) hsq_le hup
    dsimp [d] at hsq ⊢
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hprod_tend : Tendsto (fun k ↦ ‖(z k).1 - (z k).2‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ prod_norm_le_l2_norm ((z k).1 - (z k).2)) hd_tend
  let S : Set ((Euc p × Euc q) × (Euc p × Euc q)) :=
    {w | relaxedJointObj n X Z Y Λ R (η 0) μ w ≤ (vMu : EReal)}
  have hz_mem_S : ∀ k, z k ∈ S := fun k ↦ by
    change relaxedJointObj n X Z Y Λ R (η 0) μ (z k) ≤ (vMu : EReal)
    rw [hfb_eq k 0, EReal.coe_le_coe_iff]
    have hquad_le := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hη_mono.monotone (Nat.zero_le k)) zero_le_two) (sq_nonneg (d k))
    have h1 := (hba_le k).2; rw [ha_split k] at h1; linarith
  have hS_compact : IsCompact S :=
    (isLevelCompact_relaxedJointObj n X Z Y Λ hΛ hη_gt hμ hR_bot hR_lsc hR_cond).isCompact_sublevel
      vMu
  have hex_clust : ∃ zBar, MapClusterPt zBar atTop z := by
    obtain ⟨zBar, -, hzBar⟩ := hS_compact.exists_mapClusterPt (f := (atTop : Filter ℕ)) (u := z)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hz_mem_S))
    exact ⟨zBar, hzBar⟩
  have hRxOpt_top : R xOpt ≠ ⊤ := fun htop ↦ hxOpt_top <| by
    rw [logBarrierLmeObj_def, regularizedLmeObj_def, htop,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _),
      EReal.top_add_of_ne_bot (logBarrier_ne_bot q μ xOpt.2)]
  refine ⟨xOpt, hxOpt_cone, hxOpt_pos, hxOpt_top, hxOpt_min, ha_mono, hb_mono, hba_le,
    hd_anti, hd_tend, hprod_tend,
    hS_compact.isBounded.subset (Set.range_subset_iff.mpr hz_mem_S), hex_clust, fun zBar hcl ↦ ?_⟩
  have hcons := eta_consistency n X Z Y Λ hΛ hμ hR_bot hR_lsc hR_cond ⟨xOpt, hxOpt_cone, hRxOpt_top⟩
    hη_lim (fun k _ ↦ hz_min k) hcl
  exact ⟨hcons.1, hcons.2.1, hcons.2.2, le_antisymm (hcons.2.2 (Set.mem_univ xOpt) |>.trans_eq
    hvMu_eq.symm) (hvMu_eq.symm ▸ hxOpt_min (Set.mem_univ zBar.1))⟩

end EtaConsistency

end Papers.arxiv_2209_10575

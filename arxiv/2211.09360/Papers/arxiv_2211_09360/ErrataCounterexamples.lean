module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Achieving
   Social Optimality for Energy Communities via Dynamic NEM Pricing", arXiv:2211.09360 (v1),
   https://arxiv.org/abs/2211.09360v1, DOI: https://doi.org/10.1109/PESGM52003.2023.10253295.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09360.DynamicNem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Appendix A Cost-Causation Edge Cases

Formalization of explicit standing-assumption-compliant counterexamples for the two Appendix A/B
cost-causation statement discrepancies in Ahmed S. Alahmed and Lang Tong, *Achieving Social
Optimality for Energy Communities via Dynamic NEM Pricing* (`arXiv:2211.09360v1`):

1. **Unadjusted payment monotonicity under positive fixed charges**: Using a two-member,
   single-device community with strictly concave, strictly increasing quadratic utilities
   $U_{i,0}(d) = 3d - d^2$ on $[0, 1]$, admissible tariff $\pi = (1, 1, 2)$ ($\pi^- = 1 > 0$,
   $\pi^0 = 2 > 0$), and renewable generation $(2, 11/10)$, optimal Dynamic NEM net consumptions
   satisfy $z_0^* = -1$ and $z_1^* = -1/10$ ($|z_1^*| \le |z_0^*|$ and $z_0^* z_1^* > 0$), whereas
   unadjusted payments satisfy $P_0^* = 0$ and $P_1^* = 9/10$ ($|P_0^*| < |P_1^*|$). Thus
   `IsMonotonicRule` fails even though the outcome is the unique social-welfare and
   individual-surplus optimum, while fixed-charge-adjusted monotonicity (`IsAdjustedMonotonicRule`)
   holds (and unadjusted monotonicity is restored when $\pi^0 = 0$).
2. **Strict cost-causation penalty and cost-mitigation reward under zero export rate**: Using a
   two-member, single-device community with strictly concave, strictly increasing quadratic
   utilities $U_{0,0}(d) = 4d - d^2$ on $[0, 3/2]$ and $U_{1,0}(d) = 4d - d^2$ on $[0, 1]$,
   admissible tariff $\pi = (1, 0, 0)$ ($\pi^- = 0$), and generation $(0, 3)$, aggregate generation
   $g_{\mathcal{H}} = 3 > 5/2 = d_{\mathcal{H}}^-$ places the community in the net-producing zone
   with Dynamic NEM rate $\pi^- = 0$. Optimal net consumptions are $z_0^* = 3/2 > 0$ (cost-causing)
   and $z_1^* = -2 < 0$ (cost-mitigating), while fixed-charge-adjusted payments vanish
   ($\tilde{P}_0^* = \tilde{P}_1^* = 0$). Thus both strict `IsCostCausingPenaltyRule` and strict
   `IsCostMitigatingRewardRule` fail, whereas their weak counterparts
   (`IsWeakCostCausingPenaltyRule` and `IsWeakCostMitigatingRewardRule`) hold.

## Main declarations

- `adjustedPayment_dynamicNemPayment_of_gt_of_sellRate_zero`: vanishing of fixed-charge-adjusted
  Dynamic NEM payments in the net-producing zone whenever $\pi^- = 0$.
- `exists_counterexample_unadjusted_monotonicity`: standing-assumption-compliant counterexample
  refuting unadjusted `IsMonotonicRule` under $\pi^0 > 0$ while confirming
  `IsAdjustedMonotonicRule`.
- `counterexample_unadjusted_monotonicity_optimality`: verification that the unadjusted-monotonicity
  counterexample achieves centralized welfare optimality, individual surplus optimality,
  profit-neutrality, equity, adjusted monotonicity, and strict cost-causation penalty/reward.
- `exists_monotonicity_restored_of_zero_fixedCharge`: restoration of unadjusted `IsMonotonicRule`
  on the same utility and generation profile when $\pi^0 = 0$.
- `exists_counterexample_strict_cost_causation_zero_sellRate`: standing-assumption-compliant
  counterexample refuting both strict `IsCostCausingPenaltyRule` and strict
  `IsCostMitigatingRewardRule` when $\pi^- = 0$, while confirming weak penalty and reward rules.
- `counterexample_strict_cost_causation_optimality`: verification that the zero-export-rate
  counterexample achieves centralized welfare optimality, individual surplus optimality,
  profit-neutrality, equity, monotonicity, and weak cost-causation compliance.

## Source correspondence

Anchored to `Appendix_Axioms_v3.tex` (Appendix A:
`\label{ax:monotonicity}`, Axioms 5–6),
`AppendixProofs_v3.tex` (Appendix B, Section B-C),
`formulation_v3.tex` (Section II-A–D), and
`Models_v3.tex` (Section III-A–B) in `arXiv:2211.09360v1`.

## Formalization Notes

Two compiled-source statement discrepancies in `arXiv:2211.09360v1` are witnessed here under
standard Lean axioms:

1. **Unadjusted payment monotonicity under positive fixed charges** (`\label{ax:monotonicity}`,
   `Appendix_Axioms_v3.tex` line 21; `AppendixProofs_v3.tex` line 189): stated for unadjusted
   payments $|P_i^{\pi_c}| \ge |P_j^{\pi_c}|$ rather than fixed-charge-adjusted payments
   $|\tilde{P}_i^{\pi_c}| \ge |\tilde{P}_j^{\pi_c}|$, which fails for net-producing members when
   $\pi^0 > 0$.
2. **Strict inequalities in cost-causation penalty and cost-mitigation reward under zero export
   rate** (`Appendix_Axioms_v3.tex` lines 27–28; `AppendixProofs_v3.tex` lines 190–191): stated with
   strict inequalities $\tilde{P}_i^{\pi_c} > 0$ ($z_i > 0$) and $\tilde{P}_i^{\pi_c} < 0$
   ($z_i < 0$), which fail when $\pi^- = 0$ in the net-producing zone
   $g_{\mathcal{H}} > d_{\mathcal{H}}^-$ where $\tilde{P}_i^{\pi_c} = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_09360

/-! ### Quadratic Utility Standing-Assumption Helpers -/

private lemma strictConcaveOn_quad (a : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    StrictConcaveOn ℝ s (fun d => a * d - d ^ 2) := by
  refine ⟨hs, fun x _ y _ hxy u v hu hv huv => ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hpos : 0 < u * v * (x - y) ^ 2 := by
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have hid :
      a * (u * x + v * y) - (u * x + v * y) ^ 2 =
        u * (a * x - x ^ 2) + v * (a * y - y ^ 2) + u * v * (x - y) ^ 2 := by
    rw [show v = 1 - u by linarith]
    ring
  linarith

private lemma hasDerivAt_quad (a x : ℝ) :
    HasDerivAt (fun d => a * d - d ^ 2) (a - 2 * x) x := by
  have h1 : HasDerivAt (fun d : ℝ => a * d) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  have h2 : HasDerivAt (fun d : ℝ => d ^ 2) (2 * x) x := by
    simpa only [sq, Pi.mul_def] using
      ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring)
  exact h1.sub h2

private lemma continuousOn_quadDeriv (a : ℝ) (s : Set ℝ) :
    ContinuousOn (fun d : ℝ => a - 2 * d) s :=
  (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn

private lemma strictAntiOn_quadDeriv (a : ℝ) (s : Set ℝ) :
    StrictAntiOn (fun d : ℝ => a - 2 * d) s := by
  intro x _ y _ hxy
  linarith

private lemma strictMonoOn_quad {a dLo dHi : ℝ} (hhi : 2 * dHi < a) :
    StrictMonoOn (fun d => a * d - d ^ 2) (Set.Icc dLo dHi) := by
  intro x _ y hy hxy
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < a - (x + y) := by linarith [hy.2]
  have hprod : 0 < (y - x) * (a - (x + y)) := mul_pos h1 h2
  have hid : (a * y - y ^ 2) - (a * x - x ^ 2) = (y - x) * (a - (x + y)) := by ring
  linarith

private lemma clampedDemand_quad_of_eq {a dLo dHi dStar μ : ℝ}
    (hdStar : dStar ∈ Set.Icc dLo dHi) (hμ : a - 2 * dStar = μ) :
    clampedDemand dLo dHi (fun d => a - 2 * d) μ = dStar :=
  clampedDemand_of_eq (strictAntiOn_quadDeriv a (Set.Icc dLo dHi)) hdStar hμ

private lemma clampedDemand_quad_of_le_right {a dLo dHi μ : ℝ}
    (hd : dLo ≤ dHi) (hμ : μ ≤ a - 2 * dHi) :
    clampedDemand dLo dHi (fun d => a - 2 * d) μ = dHi :=
  clampedDemand_of_le_right hd hμ

private lemma quadCommunity_standing_assumptions {H K : ℕ} (a dLo dHi : Fin H → Fin K → ℝ)
    (hlo : ∀ i k, 0 ≤ dLo i k) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (ha : ∀ i k, 2 * dHi i k < a i k) :
    (∀ i k, 0 ≤ dLo i k) ∧
      (∀ i k, dLo i k ≤ dHi i k) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (fun d => a i k * d - d ^ 2)) ∧
      (∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k),
        HasDerivAt (fun d => a i k * d - d ^ 2) (a i k - 2 * x) x) ∧
      (∀ i k, ContinuousOn (fun d => a i k - 2 * d) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i k, StrictMonoOn (fun d => a i k * d - d ^ 2) (Set.Icc (dLo i k) (dHi i k))) :=
  ⟨hlo, hd, fun i k => strictConcaveOn_quad (a i k) _ (convex_Icc _ _),
    fun i k x _ => hasDerivAt_quad (a i k) x,
    fun i k => continuousOn_quadDeriv (a i k) _,
    fun i k => strictMonoOn_quad (ha i k)⟩

private lemma dynamicNem_optimality_and_weak_axioms {H K : ℕ} (hH : H ≠ 0)
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsCentralizedWelfareOpt π U dLo dHi g (optimalConsumption dLo dHi L π (aggGeneration g)) ∧
      (∀ i, IsIndividualSurplusOpt (U i) (dynamicNemPayment dLo dHi L π (aggGeneration g))
        (dLo i) (dHi i) (g i) (optimalConsumption dLo dHi L π (aggGeneration g) i)) ∧
      IsProfitNeutralRule π (optimalNetConsumption dLo dHi L π g)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) ∧
      IsEquitableRule (optimalNetConsumption dLo dHi L π g)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) ∧
      IsAdjustedMonotonicRule (π.fixedCharge / H) (optimalNetConsumption dLo dHi L π g)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) ∧
      IsWeakCostCausingPenaltyRule (π.fixedCharge / H) (optimalNetConsumption dLo dHi L π g)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) ∧
      IsWeakCostMitigatingRewardRule (π.fixedCharge / H) (optimalNetConsumption dLo dHi L π g)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) := by
  have hrate : 0 ≤ dynamicNemRate dLo dHi L π (aggGeneration g) :=
    hπ.sellRate_nonneg.trans (dynamicNemRate_mem_Icc dLo dHi L hπ.sellRate_le_buyRate _).1
  refine ⟨centralized_welfare_maximization hπ g hd hU hderiv hL_cont,
    fun i => individual_surplus_maximization π g i (hd i) (hU i) (hderiv i), ?_, ?_, ?_, ?_, ?_⟩
  · have heq_z : optimalNetConsumption dLo dHi L π g = fun i =>
        netConsumption (optimalConsumption dLo dHi L π (aggGeneration g) i) (g i) := by
      ext i
      exact optimalNetConsumption_apply dLo dHi L π g i
    rw [heq_z, isProfitNeutralRule_iff_isProfitNeutral]
    exact isProfitNeutral_dynamicNem hH hπ.sellRate_le_buyRate g hd hU hderiv hL_cont
  · simpa only [dynamicNemPayment_apply] using
      isEquitableRule_linearPolicyPayment (π.fixedCharge / H)
        (dynamicNemRate dLo dHi L π (aggGeneration g)) (optimalNetConsumption dLo dHi L π g)
  · simpa only [dynamicNemPayment_apply] using
      isAdjustedMonotonicRule_linearPolicyPayment (π.fixedCharge / H) hrate
        (optimalNetConsumption dLo dHi L π g)
  · simpa only [dynamicNemPayment_apply] using
      isWeakCostCausingPenaltyRule_linearPolicyPayment (π.fixedCharge / H) hrate
        (optimalNetConsumption dLo dHi L π g)
  · simpa only [dynamicNemPayment_apply] using
      isWeakCostMitigatingRewardRule_linearPolicyPayment (π.fixedCharge / H) hrate
        (optimalNetConsumption dLo dHi L π g)

/-! ### Structural Vanishing of Adjusted Payments at Zero Export Rate -/

/-- In the community net-producing zone $g_{\mathcal{H}} > d_{\mathcal{H}}^-$, whenever the
utility export rate vanishes ($\pi^- = 0$), every member's fixed-charge-adjusted Dynamic NEM
payment equals zero regardless of net consumption or fixed charge $\pi^0$. -/
theorem adjustedPayment_dynamicNemPayment_of_gt_of_sellRate_zero {H K : ℕ}
    (dLo dHi : Fin H → Fin K → ℝ) (L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff}
    (hπ_le : π.sellRate ≤ π.buyRate) (hπ_zero : π.sellRate = 0) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) :
    adjustedPayment (π.fixedCharge / H)
      (dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) = 0 := by
  rw [adjustedPayment_apply, dynamicNemPayment_optimal_of_gt dLo dHi L hπ_le g hg i, hπ_zero,
    zero_mul, zero_add, sub_self]

/-! ### Counterexample 1: Unadjusted Monotonicity Under Positive Fixed Charges -/

private def cx1Tariff (fixedCharge : ℝ) : NemTariff :=
  { buyRate := 1, sellRate := 1, fixedCharge := fixedCharge }

private def cx1DLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0

private def cx1DHi : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

private def cx1U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 * d - d ^ 2

private def cx1L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 - 2 * d

private def cx1Gen : Fin 2 → ℝ := fun i => if i = 0 then 2 else 11 / 10

private lemma cx1_standing_assumptions (fixedCharge : ℝ) (hfc : 0 ≤ fixedCharge) :
    (cx1Tariff fixedCharge).IsAdmissible ∧
      (∀ i k, 0 ≤ cx1DLo i k) ∧
      (∀ i k, cx1DLo i k ≤ cx1DHi i k) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (cx1DLo i k) (cx1DHi i k)) (cx1U i k)) ∧
      (∀ i k, ∀ x ∈ Set.Icc (cx1DLo i k) (cx1DHi i k), HasDerivAt (cx1U i k) (cx1L i k x) x) ∧
      (∀ i k, ContinuousOn (cx1L i k) (Set.Icc (cx1DLo i k) (cx1DHi i k))) ∧
      (∀ i k, StrictMonoOn (cx1U i k) (Set.Icc (cx1DLo i k) (cx1DHi i k))) ∧
      (∀ i, 0 ≤ cx1Gen i) := by
  have hπ : (cx1Tariff fixedCharge).IsAdmissible := by
    rw [NemTariff.isAdmissible_iff]
    exact ⟨by norm_num [cx1Tariff], by norm_num [cx1Tariff], hfc⟩
  obtain ⟨hlo, hd, hU, hderiv, hL_cont, hmonoU⟩ :=
    quadCommunity_standing_assumptions (fun _ _ => (3 : ℝ)) cx1DLo cx1DHi
      (fun _ _ => le_rfl) (fun _ _ => zero_le_one) (fun _ _ => by norm_num [cx1DHi])
  have hg : ∀ i, 0 ≤ cx1Gen i := by
    intro i
    fin_cases i <;> change (0 : ℝ) ≤ if _ then _ else _ <;> split_ifs <;> norm_num
  exact ⟨hπ, hlo, hd, hU, hderiv, hL_cont, hmonoU, hg⟩

private lemma cx1_zone_and_values (fixedCharge : ℝ) :
    aggGeneration cx1Gen = 31 / 10 ∧
      netProducingThreshold cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) = 2 ∧
      netProducingThreshold cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) < aggGeneration cx1Gen ∧
      dynamicNemRate cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) (aggGeneration cx1Gen) = 1 ∧
      optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 0 = -1 ∧
      optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 1 = -1 / 10 ∧
      dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) (aggGeneration cx1Gen)
        (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 0) =
        -1 + fixedCharge / 2 ∧
      dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) (aggGeneration cx1Gen)
        (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 1) =
        -1 / 10 + fixedCharge / 2 := by
  have hπ_le : (cx1Tariff fixedCharge).sellRate ≤ (cx1Tariff fixedCharge).buyRate := le_rfl
  have hg_tot : aggGeneration cx1Gen = 31 / 10 := by
    rw [aggGeneration_apply, Fin.sum_univ_two]
    change (if (0 : Fin 2) = 0 then (2 : ℝ) else 11 / 10) +
      (if (1 : Fin 2) = 0 then 2 else 11 / 10) = 31 / 10
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hclamp : ∀ i : Fin 2, clampedDemand (cx1DLo i 0) (cx1DHi i 0) (cx1L i 0) 1 = 1 := fun _ =>
    clampedDemand_quad_of_eq ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have hthresh : netProducingThreshold cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) = 2 := by
    rw [netProducingThreshold_apply, totalOptimalDemand_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, memberOptimalDemand_apply, memberOptimalDemand_apply]
    change clampedDemand (cx1DLo 0 0) (cx1DHi 0 0) (cx1L 0 0) 1 +
      clampedDemand (cx1DLo 1 0) (cx1DHi 1 0) (cx1L 1 0) 1 = 2
    rw [hclamp 0, hclamp 1]
    norm_num
  have hzone :
      netProducingThreshold cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) < aggGeneration cx1Gen := by
    rw [hthresh, hg_tot]
    norm_num
  have hrate :
      dynamicNemRate cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) (aggGeneration cx1Gen) = 1 :=
    dynamicNemRate_of_gt cx1DLo cx1DHi cx1L hπ_le hzone
  have hz0 : optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 0 = -1 := by
    rw [optimalNetConsumption_of_gt cx1DLo cx1DHi cx1L hπ_le cx1Gen hzone 0,
      Fin.sum_univ_one, netProducingMemberDemand_apply, memberOptimalDemand_apply]
    change clampedDemand (cx1DLo 0 0) (cx1DHi 0 0) (cx1L 0 0) 1 -
      (if (0 : Fin 2) = 0 then (2 : ℝ) else 11 / 10) = -1
    rw [hclamp 0]
    simp only [Fin.isValue, ↓reduceIte]
    norm_num
  have hz1 :
      optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 1 = -1 / 10 := by
    rw [optimalNetConsumption_of_gt cx1DLo cx1DHi cx1L hπ_le cx1Gen hzone 1,
      Fin.sum_univ_one, netProducingMemberDemand_apply, memberOptimalDemand_apply]
    change clampedDemand (cx1DLo 1 0) (cx1DHi 1 0) (cx1L 1 0) 1 -
      (if (1 : Fin 2) = 0 then (2 : ℝ) else 11 / 10) = -1 / 10
    rw [hclamp 1]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    norm_num
  have hpay0 : dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) (aggGeneration cx1Gen)
      (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 0) =
      -1 + fixedCharge / 2 := by
    rw [dynamicNemPayment_optimal_of_gt cx1DLo cx1DHi cx1L hπ_le cx1Gen hzone 0, hz0]
    change (1 : ℝ) * (-1) + fixedCharge / (2 : ℕ) = -1 + fixedCharge / 2
    norm_num
  have hpay1 : dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) (aggGeneration cx1Gen)
      (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff fixedCharge) cx1Gen 1) =
      -1 / 10 + fixedCharge / 2 := by
    rw [dynamicNemPayment_optimal_of_gt cx1DLo cx1DHi cx1L hπ_le cx1Gen hzone 1, hz1]
    change (1 : ℝ) * (-1 / 10) + fixedCharge / (2 : ℕ) = -1 / 10 + fixedCharge / 2
    norm_num
  exact ⟨hg_tot, hthresh, hzone, hrate, hz0, hz1, hpay0, hpay1⟩

/-- Explicit two-member quadratic-utility counterexample showing that unadjusted payment
monotonicity (`IsMonotonicRule`) fails under positive fixed charges ($\pi^0 = 2 > 0$) even when
all standing model assumptions hold and $\pi^- > 0$, whereas fixed-charge-adjusted monotonicity
(`IsAdjustedMonotonicRule`) holds. -/
theorem exists_counterexample_unadjusted_monotonicity :
    let π : NemTariff := { buyRate := 1, sellRate := 1, fixedCharge := 2 }
    let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
    let dHi : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 * d - d ^ 2
    let L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 - 2 * d
    let g : Fin 2 → ℝ := fun i => if i = 0 then 2 else 11 / 10
    let zStar : Fin 2 → ℝ := optimalNetConsumption dLo dHi L π g
    let payStar : Fin 2 → ℝ := fun i =>
      dynamicNemPayment dLo dHi L π (aggGeneration g) (zStar i)
    π.IsAdmissible ∧ 0 < π.sellRate ∧ 0 < π.fixedCharge ∧
      (∀ i k, 0 ≤ dLo i k) ∧
      (∀ i k, dLo i k ≤ dHi i k) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k)) ∧
      (∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) ∧
      (∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i k, StrictMonoOn (U i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i, 0 ≤ g i) ∧
      zStar 0 = -1 ∧ zStar 1 = -1 / 10 ∧
      |zStar 1| ≤ |zStar 0| ∧ 0 < zStar 0 * zStar 1 ∧
      payStar 0 = 0 ∧ payStar 1 = 9 / 10 ∧
      |payStar 0| < |payStar 1| ∧
      ¬ IsMonotonicRule zStar payStar ∧
      IsAdjustedMonotonicRule (π.fixedCharge / 2) zStar payStar := by
  dsimp only
  change (cx1Tariff 2).IsAdmissible ∧ 0 < (cx1Tariff 2).sellRate ∧ 0 < (cx1Tariff 2).fixedCharge ∧
    (∀ i k, 0 ≤ cx1DLo i k) ∧ (∀ i k, cx1DLo i k ≤ cx1DHi i k) ∧
    (∀ i k, StrictConcaveOn ℝ (Set.Icc (cx1DLo i k) (cx1DHi i k)) (cx1U i k)) ∧
    (∀ i k, ∀ x ∈ Set.Icc (cx1DLo i k) (cx1DHi i k), HasDerivAt (cx1U i k) (cx1L i k x) x) ∧
    (∀ i k, ContinuousOn (cx1L i k) (Set.Icc (cx1DLo i k) (cx1DHi i k))) ∧
    (∀ i k, StrictMonoOn (cx1U i k) (Set.Icc (cx1DLo i k) (cx1DHi i k))) ∧
    (∀ i, 0 ≤ cx1Gen i) ∧ _
  obtain ⟨hπ, hlo, hd, hU, hderiv, hL_cont, hmonoU, hg_nonneg⟩ :=
    cx1_standing_assumptions 2 (by norm_num)
  obtain ⟨_, _, _, hrate, hz0, hz1, hpay0_raw, hpay1_raw⟩ := cx1_zone_and_values 2
  set zStar := optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen
  set payStar := fun i =>
    dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff 2) (aggGeneration cx1Gen) (zStar i)
  have hz_abs : |zStar 1| ≤ |zStar 0| := by
    rw [hz0, hz1]
    norm_num
  have hz_prod : 0 < zStar 0 * zStar 1 := by
    rw [hz0, hz1]
    norm_num
  have hpay0 : payStar 0 = 0 := by
    linarith [hpay0_raw]
  have hpay1 : payStar 1 = 9 / 10 := by
    linarith [hpay1_raw]
  have hpay_lt : |payStar 0| < |payStar 1| := by
    rw [hpay0, hpay1]
    norm_num
  have hnot_mono : ¬ IsMonotonicRule zStar payStar := by
    intro hmono
    rw [isMonotonicRule_iff] at hmono
    have hle := hmono 0 1 (by decide) hz_abs hz_prod.le
    linarith
  have hadj : IsAdjustedMonotonicRule ((cx1Tariff 2).fixedCharge / 2) zStar payStar := by
    simpa only [payStar, dynamicNemPayment_apply, Nat.cast_ofNat] using
      isAdjustedMonotonicRule_linearPolicyPayment ((cx1Tariff 2).fixedCharge / 2)
        (by rw [hrate]; exact zero_le_one) zStar
  exact ⟨hπ, by norm_num [cx1Tariff], by norm_num [cx1Tariff], hlo, hd, hU, hderiv, hL_cont,
    hmonoU, hg_nonneg, hz0, hz1, hz_abs, hz_prod, hpay0, hpay1, hpay_lt, hnot_mono, hadj⟩

/-- In the unadjusted-monotonicity counterexample community, the Dynamic NEM outcome simultaneously
achieves centralized social welfare optimality, decentralized individual surplus optimality,
profit-neutrality, equity, fixed-charge-adjusted monotonicity, strict cost-causation penalty, and
strict cost-mitigation reward, while failing only unadjusted monotonicity. -/
theorem counterexample_unadjusted_monotonicity_optimality :
    let π : NemTariff := { buyRate := 1, sellRate := 1, fixedCharge := 2 }
    let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
    let dHi : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 * d - d ^ 2
    let L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 - 2 * d
    let g : Fin 2 → ℝ := fun i => if i = 0 then 2 else 11 / 10
    let dStar := optimalConsumption dLo dHi L π (aggGeneration g)
    let zStar := optimalNetConsumption dLo dHi L π g
    let payStar := fun i => dynamicNemPayment dLo dHi L π (aggGeneration g) (zStar i)
    IsCentralizedWelfareOpt π U dLo dHi g dStar ∧
      (∀ i, IsIndividualSurplusOpt (U i) (dynamicNemPayment dLo dHi L π (aggGeneration g))
        (dLo i) (dHi i) (g i) (dStar i)) ∧
      IsProfitNeutralRule π zStar payStar ∧
      IsEquitableRule zStar payStar ∧
      IsAdjustedMonotonicRule (π.fixedCharge / 2) zStar payStar ∧
      IsCostCausingPenaltyRule (π.fixedCharge / 2) zStar payStar ∧
      IsCostMitigatingRewardRule (π.fixedCharge / 2) zStar payStar ∧
      ¬ IsMonotonicRule zStar payStar := by
  dsimp only
  obtain ⟨hπ, _, hd, hU, hderiv, hL_cont, _, _⟩ := cx1_standing_assumptions 2 (by norm_num)
  obtain ⟨hcw, hind, hpn, heq, hadj, _, _⟩ := dynamicNem_optimality_and_weak_axioms
    (by decide : (2 : ℕ) ≠ 0) hπ cx1Gen hd hU hderiv hL_cont
  obtain ⟨_, _, _, hrate, _, _, _, _⟩ := cx1_zone_and_values 2
  have hrate_pos :
      0 < dynamicNemRate cx1DLo cx1DHi cx1L (cx1Tariff 2) (aggGeneration cx1Gen) := by
    rw [hrate]
    exact zero_lt_one
  have hpen : IsCostCausingPenaltyRule ((cx1Tariff 2).fixedCharge / 2)
      (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen)
      (fun i => dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff 2) (aggGeneration cx1Gen)
        (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen i)) := by
    simpa only [dynamicNemPayment_apply, Nat.cast_ofNat] using
      isCostCausingPenaltyRule_linearPolicyPayment ((cx1Tariff 2).fixedCharge / 2) hrate_pos
        (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen)
  have hrew : IsCostMitigatingRewardRule ((cx1Tariff 2).fixedCharge / 2)
      (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen)
      (fun i => dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff 2) (aggGeneration cx1Gen)
        (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen i)) := by
    simpa only [dynamicNemPayment_apply, Nat.cast_ofNat] using
      isCostMitigatingRewardRule_linearPolicyPayment ((cx1Tariff 2).fixedCharge / 2) hrate_pos
        (optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 2) cx1Gen)
  have hnot_mono :=
    exists_counterexample_unadjusted_monotonicity.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hcw, hind, hpn, heq, hadj, hpen, hrew, hnot_mono⟩

/-- Setting the fixed charge to zero ($\pi^0 = 0$) on the same utility and generation profile
restores unadjusted payment monotonicity (`IsMonotonicRule`). -/
theorem exists_monotonicity_restored_of_zero_fixedCharge :
    let π : NemTariff := { buyRate := 1, sellRate := 1, fixedCharge := 0 }
    let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
    let dHi : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 3 - 2 * d
    let g : Fin 2 → ℝ := fun i => if i = 0 then 2 else 11 / 10
    let zStar : Fin 2 → ℝ := optimalNetConsumption dLo dHi L π g
    let payStar : Fin 2 → ℝ := fun i =>
      dynamicNemPayment dLo dHi L π (aggGeneration g) (zStar i)
    π.IsAdmissible ∧
      zStar 0 = -1 ∧ zStar 1 = -1 / 10 ∧
      payStar 0 = -1 ∧ payStar 1 = -1 / 10 ∧
      IsMonotonicRule zStar payStar := by
  dsimp only
  obtain ⟨hπ, _, _, _, _, _, _, _⟩ := cx1_standing_assumptions 0 le_rfl
  obtain ⟨_, _, _, hrate, hz0, hz1, hpay0_raw, hpay1_raw⟩ := cx1_zone_and_values 0
  set zStar := optimalNetConsumption cx1DLo cx1DHi cx1L (cx1Tariff 0) cx1Gen
  set payStar := fun i =>
    dynamicNemPayment cx1DLo cx1DHi cx1L (cx1Tariff 0) (aggGeneration cx1Gen) (zStar i)
  have hpay0 : payStar 0 = -1 := by
    linarith [hpay0_raw]
  have hpay1 : payStar 1 = -1 / 10 := by
    linarith [hpay1_raw]
  have hadj : IsAdjustedMonotonicRule 0 zStar payStar := by
    have hshare : ((cx1Tariff 0).fixedCharge / 2 : ℝ) = 0 := by norm_num [cx1Tariff]
    rw [← hshare]
    simpa only [payStar, dynamicNemPayment_apply, Nat.cast_ofNat] using
      isAdjustedMonotonicRule_linearPolicyPayment ((cx1Tariff 0).fixedCharge / 2)
        (by rw [hrate]; exact zero_le_one) zStar
  exact ⟨hπ, hz0, hz1, hpay0, hpay1, (isAdjustedMonotonicRule_zero_iff zStar payStar).mp hadj⟩

/-! ### Counterexample 2: Strict Cost-Causation Penalty and Reward at Zero Export Rate -/

private def cx2Tariff : NemTariff :=
  { buyRate := 1, sellRate := 0, fixedCharge := 0 }

private def cx2DLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0

private def cx2DHi : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 3 / 2 else 1

private def cx2U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 4 * d - d ^ 2

private def cx2L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 4 - 2 * d

private def cx2Gen : Fin 2 → ℝ := fun i => if i = 0 then 0 else 3

private lemma cx2_standing_assumptions :
    cx2Tariff.IsAdmissible ∧
      (∀ i k, 0 ≤ cx2DLo i k) ∧
      (∀ i k, cx2DLo i k ≤ cx2DHi i k) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (cx2DLo i k) (cx2DHi i k)) (cx2U i k)) ∧
      (∀ i k, ∀ x ∈ Set.Icc (cx2DLo i k) (cx2DHi i k), HasDerivAt (cx2U i k) (cx2L i k x) x) ∧
      (∀ i k, ContinuousOn (cx2L i k) (Set.Icc (cx2DLo i k) (cx2DHi i k))) ∧
      (∀ i k, StrictMonoOn (cx2U i k) (Set.Icc (cx2DLo i k) (cx2DHi i k))) ∧
      (∀ i, 0 ≤ cx2Gen i) := by
  have hπ : cx2Tariff.IsAdmissible := by
    rw [NemTariff.isAdmissible_iff]
    exact ⟨by norm_num [cx2Tariff], by norm_num [cx2Tariff], by norm_num [cx2Tariff]⟩
  have hd : ∀ i k, cx2DLo i k ≤ cx2DHi i k := by
    intro i _
    fin_cases i <;> change (0 : ℝ) ≤ if _ then _ else _ <;> split_ifs <;> norm_num
  have ha : ∀ i k, 2 * cx2DHi i k < (4 : ℝ) := by
    intro i _
    fin_cases i <;> change 2 * (if _ then _ else _) < (4 : ℝ) <;> split_ifs <;> norm_num
  obtain ⟨hlo, _, hU, hderiv, hL_cont, hmonoU⟩ :=
    quadCommunity_standing_assumptions (fun _ _ => (4 : ℝ)) cx2DLo cx2DHi
      (fun _ _ => le_rfl) hd ha
  have hg : ∀ i, 0 ≤ cx2Gen i := by
    intro i
    fin_cases i <;> change (0 : ℝ) ≤ if _ then _ else _ <;> split_ifs <;> norm_num
  exact ⟨hπ, hlo, hd, hU, hderiv, hL_cont, hmonoU, hg⟩

private lemma cx2_zone_and_values :
    aggGeneration cx2Gen = 3 ∧
      netProducingThreshold cx2DLo cx2DHi cx2L cx2Tariff = 5 / 2 ∧
      netProducingThreshold cx2DLo cx2DHi cx2L cx2Tariff < aggGeneration cx2Gen ∧
      dynamicNemRate cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen) = 0 ∧
      optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 0 = 3 / 2 ∧
      optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 1 = -2 ∧
      adjustedPayment (cx2Tariff.fixedCharge / 2)
        (dynamicNemPayment cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen)
          (optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 0)) = 0 ∧
      adjustedPayment (cx2Tariff.fixedCharge / 2)
        (dynamicNemPayment cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen)
          (optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 1)) = 0 := by
  have hπ_le : cx2Tariff.sellRate ≤ cx2Tariff.buyRate := by norm_num [cx2Tariff]
  have hg_tot : aggGeneration cx2Gen = 3 := by
    rw [aggGeneration_apply, Fin.sum_univ_two]
    change (if (0 : Fin 2) = 0 then (0 : ℝ) else 3) +
      (if (1 : Fin 2) = 0 then 0 else 3) = 3
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hclamp0 : clampedDemand (cx2DLo 0 0) (cx2DHi 0 0) (cx2L 0 0) 0 = 3 / 2 := by
    change clampedDemand 0 (if (0 : Fin 2) = 0 then (3 / 2 : ℝ) else 1) (fun d => 4 - 2 * d) 0 =
      3 / 2
    simp only [Fin.isValue, ↓reduceIte]
    exact clampedDemand_quad_of_le_right (by norm_num) (by norm_num)
  have hclamp1 : clampedDemand (cx2DLo 1 0) (cx2DHi 1 0) (cx2L 1 0) 0 = 1 := by
    change clampedDemand 0 (if (1 : Fin 2) = 0 then (3 / 2 : ℝ) else 1) (fun d => 4 - 2 * d) 0 = 1
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact clampedDemand_quad_of_le_right zero_le_one (by norm_num)
  have hthresh : netProducingThreshold cx2DLo cx2DHi cx2L cx2Tariff = 5 / 2 := by
    rw [netProducingThreshold_apply, totalOptimalDemand_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, memberOptimalDemand_apply, memberOptimalDemand_apply]
    change clampedDemand (cx2DLo 0 0) (cx2DHi 0 0) (cx2L 0 0) 0 +
      clampedDemand (cx2DLo 1 0) (cx2DHi 1 0) (cx2L 1 0) 0 = 5 / 2
    rw [hclamp0, hclamp1]
    norm_num
  have hzone : netProducingThreshold cx2DLo cx2DHi cx2L cx2Tariff < aggGeneration cx2Gen := by
    rw [hthresh, hg_tot]
    norm_num
  have hrate : dynamicNemRate cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen) = 0 :=
    dynamicNemRate_of_gt cx2DLo cx2DHi cx2L hπ_le hzone
  have hz0 : optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 0 = 3 / 2 := by
    rw [optimalNetConsumption_of_gt cx2DLo cx2DHi cx2L hπ_le cx2Gen hzone 0,
      Fin.sum_univ_one, netProducingMemberDemand_apply, memberOptimalDemand_apply]
    change clampedDemand (cx2DLo 0 0) (cx2DHi 0 0) (cx2L 0 0) 0 -
      (if (0 : Fin 2) = 0 then (0 : ℝ) else 3) = 3 / 2
    rw [hclamp0]
    simp only [Fin.isValue, ↓reduceIte]
    norm_num
  have hz1 : optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 1 = -2 := by
    rw [optimalNetConsumption_of_gt cx2DLo cx2DHi cx2L hπ_le cx2Gen hzone 1,
      Fin.sum_univ_one, netProducingMemberDemand_apply, memberOptimalDemand_apply]
    change clampedDemand (cx2DLo 1 0) (cx2DHi 1 0) (cx2L 1 0) 0 -
      (if (1 : Fin 2) = 0 then (0 : ℝ) else 3) = -2
    rw [hclamp1]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    norm_num
  have hadj0 : adjustedPayment (cx2Tariff.fixedCharge / 2)
      (dynamicNemPayment cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen)
        (optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 0)) = 0 :=
    adjustedPayment_dynamicNemPayment_of_gt_of_sellRate_zero cx2DLo cx2DHi cx2L
      hπ_le rfl cx2Gen hzone 0
  have hadj1 : adjustedPayment (cx2Tariff.fixedCharge / 2)
      (dynamicNemPayment cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen)
        (optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen 1)) = 0 :=
    adjustedPayment_dynamicNemPayment_of_gt_of_sellRate_zero cx2DLo cx2DHi cx2L
      hπ_le rfl cx2Gen hzone 1
  exact ⟨hg_tot, hthresh, hzone, hrate, hz0, hz1, hadj0, hadj1⟩

/-- Explicit two-member quadratic-utility counterexample showing that both strict cost-causation
penalty (`IsCostCausingPenaltyRule`) and strict cost-mitigation reward
(`IsCostMitigatingRewardRule`) fail when $\pi^- = 0$ in the net-producing zone
($g_{\mathcal{H}} > d_{\mathcal{H}}^-$), whereas the weak penalty and reward rules
(`IsWeakCostCausingPenaltyRule` and `IsWeakCostMitigatingRewardRule`) hold. -/
theorem exists_counterexample_strict_cost_causation_zero_sellRate :
    let π : NemTariff := { buyRate := 1, sellRate := 0, fixedCharge := 0 }
    let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
    let dHi : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 3 / 2 else 1
    let U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 4 * d - d ^ 2
    let L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 4 - 2 * d
    let g : Fin 2 → ℝ := fun i => if i = 0 then 0 else 3
    let zStar : Fin 2 → ℝ := optimalNetConsumption dLo dHi L π g
    let payStar : Fin 2 → ℝ := fun i =>
      dynamicNemPayment dLo dHi L π (aggGeneration g) (zStar i)
    π.IsAdmissible ∧
      (∀ i k, 0 ≤ dLo i k) ∧
      (∀ i k, dLo i k ≤ dHi i k) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k)) ∧
      (∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) ∧
      (∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i k, StrictMonoOn (U i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i, 0 ≤ g i) ∧
      aggGeneration g = 3 ∧
      netProducingThreshold dLo dHi L π = 5 / 2 ∧
      netProducingThreshold dLo dHi L π < aggGeneration g ∧
      dynamicNemRate dLo dHi L π (aggGeneration g) = 0 ∧
      zStar 0 = 3 / 2 ∧ CausesCost (zStar 0) ∧
      zStar 1 = -2 ∧ MitigatesCost (zStar 1) ∧
      adjustedPayment (π.fixedCharge / 2) (payStar 0) = 0 ∧
      adjustedPayment (π.fixedCharge / 2) (payStar 1) = 0 ∧
      ¬ IsCostCausingPenaltyRule (π.fixedCharge / 2) zStar payStar ∧
      ¬ IsCostMitigatingRewardRule (π.fixedCharge / 2) zStar payStar ∧
      IsWeakCostCausingPenaltyRule (π.fixedCharge / 2) zStar payStar ∧
      IsWeakCostMitigatingRewardRule (π.fixedCharge / 2) zStar payStar := by
  dsimp only
  change cx2Tariff.IsAdmissible ∧ (∀ i k, 0 ≤ cx2DLo i k) ∧ (∀ i k, cx2DLo i k ≤ cx2DHi i k) ∧
    (∀ i k, StrictConcaveOn ℝ (Set.Icc (cx2DLo i k) (cx2DHi i k)) (cx2U i k)) ∧
    (∀ i k, ∀ x ∈ Set.Icc (cx2DLo i k) (cx2DHi i k), HasDerivAt (cx2U i k) (cx2L i k x) x) ∧
    (∀ i k, ContinuousOn (cx2L i k) (Set.Icc (cx2DLo i k) (cx2DHi i k))) ∧
    (∀ i k, StrictMonoOn (cx2U i k) (Set.Icc (cx2DLo i k) (cx2DHi i k))) ∧
    (∀ i, 0 ≤ cx2Gen i) ∧ _
  obtain ⟨hπ, hlo, hd, hU, hderiv, hL_cont, hmonoU, hg_nonneg⟩ := cx2_standing_assumptions
  obtain ⟨hg_tot, hthresh, hzone, hrate, hz0, hz1, hadj0, hadj1⟩ := cx2_zone_and_values
  set zStar := optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen
  set payStar := fun i =>
    dynamicNemPayment cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen) (zStar i)
  have hcause0 : CausesCost (zStar 0) := by
    rw [causesCost_iff, hz0]
    norm_num
  have hmit1 : MitigatesCost (zStar 1) := by
    rw [mitigatesCost_iff, hz1]
    norm_num
  have hnot_pen : ¬ IsCostCausingPenaltyRule (cx2Tariff.fixedCharge / 2) zStar payStar := by
    intro hpen
    rw [isCostCausingPenaltyRule_iff] at hpen
    have h0 := hpen 0 hcause0
    linarith [hadj0]
  have hnot_rew : ¬ IsCostMitigatingRewardRule (cx2Tariff.fixedCharge / 2) zStar payStar := by
    intro hrew
    rw [isCostMitigatingRewardRule_iff] at hrew
    have h1 := hrew 1 hmit1
    linarith [hadj1]
  have hwpen : IsWeakCostCausingPenaltyRule (cx2Tariff.fixedCharge / 2) zStar payStar := by
    simpa only [payStar, dynamicNemPayment_apply, Nat.cast_ofNat] using
      isWeakCostCausingPenaltyRule_linearPolicyPayment (cx2Tariff.fixedCharge / 2)
        (by rw [hrate]) zStar
  have hwrew : IsWeakCostMitigatingRewardRule (cx2Tariff.fixedCharge / 2) zStar payStar := by
    simpa only [payStar, dynamicNemPayment_apply, Nat.cast_ofNat] using
      isWeakCostMitigatingRewardRule_linearPolicyPayment (cx2Tariff.fixedCharge / 2)
        (by rw [hrate]) zStar
  exact ⟨hπ, hlo, hd, hU, hderiv, hL_cont, hmonoU, hg_nonneg, hg_tot, hthresh, hzone, hrate,
    hz0, hcause0, hz1, hmit1, hadj0, hadj1, hnot_pen, hnot_rew, hwpen, hwrew⟩

/-- In the zero-export-rate counterexample community, the Dynamic NEM outcome achieves centralized
social welfare optimality, decentralized individual surplus optimality, profit-neutrality, equity,
monotonicity, and weak cost-causation compliance, while failing both strict cost-causation penalty
and strict cost-mitigation reward. -/
theorem counterexample_strict_cost_causation_optimality :
    let π : NemTariff := { buyRate := 1, sellRate := 0, fixedCharge := 0 }
    let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
    let dHi : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 3 / 2 else 1
    let U : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 4 * d - d ^ 2
    let L : Fin 2 → Fin 1 → ℝ → ℝ := fun _ _ d => 4 - 2 * d
    let g : Fin 2 → ℝ := fun i => if i = 0 then 0 else 3
    let dStar := optimalConsumption dLo dHi L π (aggGeneration g)
    let zStar := optimalNetConsumption dLo dHi L π g
    let payStar := fun i => dynamicNemPayment dLo dHi L π (aggGeneration g) (zStar i)
    IsCentralizedWelfareOpt π U dLo dHi g dStar ∧
      (∀ i, IsIndividualSurplusOpt (U i) (dynamicNemPayment dLo dHi L π (aggGeneration g))
        (dLo i) (dHi i) (g i) (dStar i)) ∧
      IsProfitNeutralRule π zStar payStar ∧
      IsEquitableRule zStar payStar ∧
      IsMonotonicRule zStar payStar ∧
      IsAdjustedMonotonicRule (π.fixedCharge / 2) zStar payStar ∧
      IsWeakCostCausingPenaltyRule (π.fixedCharge / 2) zStar payStar ∧
      IsWeakCostMitigatingRewardRule (π.fixedCharge / 2) zStar payStar ∧
      ¬ IsCostCausingPenaltyRule (π.fixedCharge / 2) zStar payStar ∧
      ¬ IsCostMitigatingRewardRule (π.fixedCharge / 2) zStar payStar := by
  dsimp only
  obtain ⟨hπ, _, hd, hU, hderiv, hL_cont, _, _⟩ := cx2_standing_assumptions
  obtain ⟨hcw, hind, hpn, heq, hadj, hwpen, hwrew⟩ := dynamicNem_optimality_and_weak_axioms
    (by decide : (2 : ℕ) ≠ 0) hπ cx2Gen hd hU hderiv hL_cont
  have hmono : IsMonotonicRule (optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen)
      (fun i => dynamicNemPayment cx2DLo cx2DHi cx2L cx2Tariff (aggGeneration cx2Gen)
        (optimalNetConsumption cx2DLo cx2DHi cx2L cx2Tariff cx2Gen i)) := by
    have hshare : (cx2Tariff.fixedCharge / 2 : ℝ) = 0 := by norm_num [cx2Tariff]
    rw [← isAdjustedMonotonicRule_zero_iff, ← hshare]
    exact hadj
  have hrest := exists_counterexample_strict_cost_causation_zero_sellRate
  dsimp only at hrest
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnot_pen, hnot_rew, _, _⟩ :=
    hrest
  exact ⟨hcw, hind, hpn, heq, hmono, hadj, hwpen, hwrew, hnot_pen, hnot_rew⟩

end Papers.arxiv_2211_09360

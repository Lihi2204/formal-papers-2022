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

public import PaperLib.Optimization.Convex.SeparableTariff.Basic
public import Papers.arxiv_2211_09360.DynamicNem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Individual Rationality, Cost-Causation Conformity, and Surplus Decomposition

Formalization of standalone customer benchmark optimization, individual rationality under Dynamic
Net Energy Metering (Dynamic NEM), the nine-piece surplus gain decomposition via strict concavity,
conformity with the six cost-causation principle axioms, and an explicit quadratic-utility
non-vacuity witness from Ahmed S. Alahmed and Lang Tong, *Achieving Social Optimality for Energy
Communities via Dynamic NEM Pricing* (`arXiv:2211.09360v1`).

## Main declarations

- **Standalone customer benchmark optimization**: `benchmarkTariff`,
  `NemTariff.IsAdmissible.benchmarkTariff`, `benchmarkOptimalConsumption`,
  `benchmarkOptimalConsumption_mem_memberFeasibleSet`, `benchmarkOptimalSurplus`,
  `benchmarkOptimalConsumption_isBenchmarkSurplusOpt`,
  `eq_benchmarkOptimalConsumption_of_isBenchmarkSurplusOpt`,
  `benchmarkSurplus_le_benchmarkOptimalSurplus`, `benchmarkNetZeroPrice`,
  `benchmarkNetZeroDemand`, `benchmarkOptimalSurplus_of_lt`,
  `benchmarkOptimalSurplus_of_lt_zero`, `benchmarkOptimalSurplus_of_mem_Icc`,
  `benchmarkOptimalSurplus_of_mem_Icc_zero`, `benchmarkOptimalSurplus_of_gt`,
  `benchmarkOptimalSurplus_of_gt_zero`.
- **Individual rationality and surplus decomposition**: `memberOptimalSurplus`,
  `memberOptimalSurplus_of_lt`, `memberOptimalSurplus_of_lt_zero`,
  `memberOptimalSurplus_of_mem_Icc`, `memberOptimalSurplus_of_mem_Icc_zero`,
  `memberOptimalSurplus_of_gt`, `memberOptimalSurplus_of_gt_zero`,
  `individual_rationality_dynamicNem`, `non_adopter_individual_rationality`,
  `community_welfare_ge_sum_benchmark`, `rooftop_concavity_ineq`, `surplusGainNinePiece`,
  `memberOptimalSurplus_sub_benchmarkOptimalSurplus_eq_ninePiece`,
  `surplus_gain_nine_piece_decomposition`.
- **Cost-causation principle conformity**: `isIndividuallyRational_dynamicNem`,
  `isProfitNeutralRule_dynamicNem`, `isEquitableRule_dynamicNem`,
  `isAdjustedMonotonicRule_dynamicNem`, `isMonotonicRule_dynamicNem`,
  `isCostCausingPenaltyRule_dynamicNem`, `isWeakCostCausingPenaltyRule_dynamicNem`,
  `isCostMitigatingRewardRule_dynamicNem`, `isWeakCostMitigatingRewardRule_dynamicNem`,
  `dynamicNem_cost_causation_conformity`, `dynamicNem_weak_cost_causation_conformity`,
  `dynamicNem_unadjusted_cost_causation_conformity`.
- **Quadratic-utility non-vacuity witness**: `exists_quadratic_community_strict_gain`.

## Source correspondence

Anchored to `Models_v3.tex` (Section III-B),
`Appendix_Axioms_v3.tex` (Appendix A), and
`AppendixProofs_v3.tex` (Sections B.2–B.3) in `arXiv:2211.09360v1`:

- Section III-B (`\label{thm:MemberSurplus_Model2}`, line 104) and Appendix B.2
  (`\label{eq:explicitSbench}`–`\label{eq:ConcavityPropoerty}`): `benchmarkTariff`,
  `benchmarkOptimalConsumption`, `benchmarkOptimalSurplus`, `individual_rationality_dynamicNem`,
  `non_adopter_individual_rationality`, `community_welfare_ge_sum_benchmark`,
  `rooftop_concavity_ineq`, `surplusGainNinePiece`, `surplus_gain_nine_piece_decomposition`.
- Section III-B, Appendix A, and Appendix B.3:
  `isIndividuallyRational_dynamicNem`, `isProfitNeutralRule_dynamicNem`,
  `isEquitableRule_dynamicNem`, `isAdjustedMonotonicRule_dynamicNem`,
  `isMonotonicRule_dynamicNem`, `isCostCausingPenaltyRule_dynamicNem`,
  `isWeakCostCausingPenaltyRule_dynamicNem`, `isCostMitigatingRewardRule_dynamicNem`,
  `isWeakCostMitigatingRewardRule_dynamicNem`, `dynamicNem_cost_causation_conformity`,
  `dynamicNem_weak_cost_causation_conformity`, `dynamicNem_unadjusted_cost_causation_conformity`.

## Formalization Notes

For the two compiled-source discrepancies in Appendix A (`Appendix_Axioms_v3.tex` lines 21,
27–28) and Appendix B.3 (`AppendixProofs_v3.tex` lines 189–191) regarding unadjusted payment
monotonicity under $\pi^0 > 0$ and strict penalty/reward inequalities when $\pi^- = 0$, see
`Papers/arxiv_2211_09360/Formulation.lean`. Both the adjusted/weak conformity theorems (valid
for all admissible tariffs) and the unadjusted/strict conformity theorems (valid under $\pi^0 = 0$
and $\pi^- > 0$, respectively) are proved below.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_09360

attribute [local instance 10] Classical.propDecidable

/-! ### Standalone Customer Benchmark Optimal Consumption and Surplus -/

/-- Utility NEM X tariff scaled to a single standalone customer sharing the fixed charge
uniformly across $H$ customers: $\pi_i = (\pi^+, \pi^-, \pi^0 / H)$. -/
def benchmarkTariff (H : ℕ) (π : NemTariff) : NemTariff where
  buyRate := π.buyRate
  sellRate := π.sellRate
  fixedCharge := π.fixedCharge / H

/-- Unfolding lemma for `benchmarkTariff`. -/
theorem benchmarkTariff_def (H : ℕ) (π : NemTariff) :
    benchmarkTariff H π = ⟨π.buyRate, π.sellRate, π.fixedCharge / H⟩ :=
  rfl

/-- Retail rate projection of `benchmarkTariff`. -/
@[simp, grind =] theorem benchmarkTariff_buyRate (H : ℕ) (π : NemTariff) :
    (benchmarkTariff H π).buyRate = π.buyRate :=
  rfl

/-- Export rate projection of `benchmarkTariff`. -/
@[simp, grind =] theorem benchmarkTariff_sellRate (H : ℕ) (π : NemTariff) :
    (benchmarkTariff H π).sellRate = π.sellRate :=
  rfl

/-- Fixed charge projection of `benchmarkTariff`. -/
@[simp, grind =] theorem benchmarkTariff_fixedCharge (H : ℕ) (π : NemTariff) :
    (benchmarkTariff H π).fixedCharge = π.fixedCharge / H :=
  rfl

/-- Scaling the fixed charge by $1/H$ preserves tariff admissibility. -/
theorem NemTariff.IsAdmissible.benchmarkTariff {π : NemTariff} (hπ : π.IsAdmissible) (H : ℕ) :
    (benchmarkTariff H π).IsAdmissible :=
  ⟨hπ.sellRate_nonneg, hπ.sellRate_le_buyRate, div_nonneg hπ.fixedCharge_nonneg (Nat.cast_nonneg H)⟩

private lemma aggGeneration_fin1 (g_i : ℝ) :
    aggGeneration (fun _ : Fin 1 => g_i) = g_i := by
  simp [aggGeneration_apply]

private lemma communityPayment_benchmarkTariff (H : ℕ) (π : NemTariff) (z : ℝ) :
    communityPayment (benchmarkTariff H π) z = benchmarkPayment H π z := by
  rw [communityPayment_apply, nemCharge_apply, benchmarkTariff_buyRate, benchmarkTariff_sellRate,
    benchmarkTariff_fixedCharge, benchmarkPayment_apply, nemCharge_apply]

private lemma singleton_welfare_eq_benchmarkSurplus (H : ℕ) (π : NemTariff) {K : ℕ}
    (U_i : Fin K → ℝ → ℝ) (g_i : ℝ) (d : Fin 1 → Fin K → ℝ) :
    (∑ j : Fin 1, memberUtility U_i (d j)) -
        communityPayment (benchmarkTariff H π) (aggNetConsumption d (fun _ : Fin 1 => g_i)) =
      benchmarkSurplus H π U_i g_i (d 0) := by
  rw [Fin.sum_univ_one, aggNetConsumption_apply, Fin.sum_univ_one,
    communityPayment_benchmarkTariff, benchmarkSurplus_apply, memberSurplus_apply]

private lemma netConsumingThreshold_fin1 {K : ℕ} (H : ℕ)
    (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ) (π : NemTariff) :
    netConsumingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π) =
      memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate) := by
  rw [netConsumingThreshold_apply, totalOptimalDemand_apply, Fin.sum_univ_one,
    memberConsumption_apply, benchmarkTariff_buyRate]

private lemma netProducingThreshold_fin1 {K : ℕ} (H : ℕ)
    (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ) (π : NemTariff) :
    netProducingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π) =
      memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) := by
  rw [netProducingThreshold_apply, totalOptimalDemand_apply, Fin.sum_univ_one,
    memberConsumption_apply, benchmarkTariff_sellRate]

/-- Optimal consumption schedule $\boldsymbol{d}_i^{\ast,\pi}(g_i)$ of a standalone customer
facing the utility's NEM X tariff $\pi$. -/
def benchmarkOptimalConsumption {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) : Fin K → ℝ :=
  optimalConsumption (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
    (fun _ : Fin 1 => L_i) (benchmarkTariff H π) g_i 0

/-- Unfolding lemma for `benchmarkOptimalConsumption`. -/
theorem benchmarkOptimalConsumption_def {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) :
    benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i =
      optimalConsumption (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π) g_i 0 :=
  rfl

/-- Simplification lemma for `benchmarkOptimalConsumption`. -/
@[simp, grind =] theorem benchmarkOptimalConsumption_apply {K : ℕ} (H : ℕ)
    (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) (k : Fin K) :
    benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i k =
      optimalConsumption (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π) g_i 0 k :=
  rfl

/-- Standalone optimal consumption lies in the member feasible consumption set $\mathcal{D}_i$. -/
theorem benchmarkOptimalConsumption_mem_memberFeasibleSet {K : ℕ} (H : ℕ)
    {dLo_i dHi_i : Fin K → ℝ} (hd : ∀ k, dLo_i k ≤ dHi_i k) (L_i : Fin K → ℝ → ℝ)
    (π : NemTariff) (g_i : ℝ) :
    benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i ∈ memberFeasibleSet dLo_i dHi_i := by
  have hmem := optimalConsumption_mem_communityFeasibleSet (fun _ : Fin 1 => hd)
    (fun _ : Fin 1 => L_i) (benchmarkTariff H π) g_i
  rw [mem_communityFeasibleSet_iff] at hmem
  exact hmem 0

/-- Maximum standalone customer surplus $S_i^{\ast,\pi}(g_i)$ under the utility's NEM X tariff. -/
def benchmarkOptimalSurplus {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (U_i L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) : ℝ :=
  benchmarkSurplus H π U_i g_i (benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i)

/-- Unfolding lemma for `benchmarkOptimalSurplus`. -/
theorem benchmarkOptimalSurplus_def {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (U_i L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      benchmarkSurplus H π U_i g_i (benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i) :=
  rfl

/-- Simplification lemma for `benchmarkOptimalSurplus`. -/
@[simp, grind =] theorem benchmarkOptimalSurplus_apply {K : ℕ} (H : ℕ)
    (dLo_i dHi_i : Fin K → ℝ) (U_i L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      benchmarkSurplus H π U_i g_i (benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i) :=
  rfl

/-- `benchmarkOptimalConsumption` solves the standalone customer NEM X surplus maximization
problem `IsBenchmarkSurplusOpt`. -/
theorem benchmarkOptimalConsumption_isBenchmarkSurplusOpt {K : ℕ} (H : ℕ)
    {dLo_i dHi_i : Fin K → ℝ} {U_i L_i : Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (hd : ∀ k, dLo_i k ≤ dHi_i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo_i k) (dHi_i k)) (U_i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo_i k) (dHi_i k), HasDerivAt (U_i k) (L_i k x) x)
    (hL_cont : ∀ k, ContinuousOn (L_i k) (Set.Icc (dLo_i k) (dHi_i k))) (g_i : ℝ) :
    IsBenchmarkSurplusOpt H π U_i dLo_i dHi_i g_i
      (benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i) := by
  have hopt := centralized_welfare_maximization (hπ.benchmarkTariff H) (fun _ : Fin 1 => g_i)
    (fun _ => hd) (fun _ => hU) (fun _ => hderiv) (fun _ => hL_cont)
  rw [aggGeneration_fin1] at hopt
  rw [isCentralizedWelfareOpt_iff] at hopt
  rw [isBenchmarkSurplusOpt_iff]
  refine ⟨benchmarkOptimalConsumption_mem_memberFeasibleSet H hd L_i π g_i, ?_⟩
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal] at hopt ⊢
  intro d hd_mem
  have hd1 : (fun _ : Fin 1 => d) ∈
      communityFeasibleSet (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i) := by
    rw [mem_communityFeasibleSet_iff]
    exact fun _ => hd_mem
  have hle := hopt.2 (fun _ => d) hd1
  rw [singleton_welfare_eq_benchmarkSurplus H π U_i g_i (fun _ => d),
    singleton_welfare_eq_benchmarkSurplus H π U_i g_i] at hle
  exact hle

/-- Uniqueness of the standalone customer NEM X surplus-maximizing consumption bundle. -/
theorem eq_benchmarkOptimalConsumption_of_isBenchmarkSurplusOpt {K : ℕ} (H : ℕ)
    {dLo_i dHi_i : Fin K → ℝ} {U_i L_i : Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (hd : ∀ k, dLo_i k ≤ dHi_i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo_i k) (dHi_i k)) (U_i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo_i k) (dHi_i k), HasDerivAt (U_i k) (L_i k x) x)
    (hL_cont : ∀ k, ContinuousOn (L_i k) (Set.Icc (dLo_i k) (dHi_i k))) {g_i : ℝ}
    {d_i : Fin K → ℝ} (hopt : IsBenchmarkSurplusOpt H π U_i dLo_i dHi_i g_i d_i) :
    d_i = benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i := by
  rw [isBenchmarkSurplusOpt_iff] at hopt
  have hcent : IsCentralizedWelfareOpt (benchmarkTariff H π) (fun _ : Fin 1 => U_i)
      (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i) (fun _ : Fin 1 => g_i)
      (fun _ : Fin 1 => d_i) := by
    rw [isCentralizedWelfareOpt_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_communityFeasibleSet_iff]; exact fun _ => hopt.1
    · simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal] at hopt ⊢
      intro d1 hd1
      rw [mem_communityFeasibleSet_iff] at hd1
      rw [singleton_welfare_eq_benchmarkSurplus H π U_i g_i d1,
        singleton_welfare_eq_benchmarkSurplus H π U_i g_i (fun _ => d_i)]
      exact hopt.2 (d1 0) (hd1 0)
  have heq := eq_optimalConsumption_of_isCentralizedWelfareOpt (hπ.benchmarkTariff H)
    (fun _ : Fin 1 => g_i) (fun _ => hd) (fun _ => hU) (fun _ => hderiv) (fun _ => hL_cont) hcent
  rw [aggGeneration_fin1] at heq
  exact congrFun heq 0

/-- Any feasible consumption bundle yields standalone surplus at most `benchmarkOptimalSurplus`. -/
theorem benchmarkSurplus_le_benchmarkOptimalSurplus {K : ℕ} (H : ℕ) {dLo_i dHi_i : Fin K → ℝ}
    {U_i L_i : Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible)
    (hd : ∀ k, dLo_i k ≤ dHi_i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo_i k) (dHi_i k)) (U_i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo_i k) (dHi_i k), HasDerivAt (U_i k) (L_i k x) x)
    (hL_cont : ∀ k, ContinuousOn (L_i k) (Set.Icc (dLo_i k) (dHi_i k))) (g_i : ℝ)
    {d_i : Fin K → ℝ} (hd_mem : d_i ∈ memberFeasibleSet dLo_i dHi_i) :
    benchmarkSurplus H π U_i g_i d_i ≤ benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i :=
  (benchmarkOptimalConsumption_isBenchmarkSurplusOpt H hπ hd hU hderiv hL_cont g_i).2 hd_mem

/-- Standalone net-zero clearing price $\mu_i^o(g_i)$ equating standalone optimal demand to $g_i$
in the customer's net-zero zone. -/
def benchmarkNetZeroPrice {K : ℕ} (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ)
    (π : NemTariff) (g_i : ℝ) : ℝ :=
  netZeroPrice (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i) (fun _ : Fin 1 => L_i) π g_i

/-- Unfolding lemma for `benchmarkNetZeroPrice`. -/
theorem benchmarkNetZeroPrice_def {K : ℕ} (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ)
    (π : NemTariff) (g_i : ℝ) :
    benchmarkNetZeroPrice dLo_i dHi_i L_i π g_i =
      netZeroPrice (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) π g_i :=
  rfl

/-- Simplification lemma for `benchmarkNetZeroPrice`. -/
@[simp, grind =] theorem benchmarkNetZeroPrice_apply {K : ℕ} (dLo_i dHi_i : Fin K → ℝ)
    (L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) :
    benchmarkNetZeroPrice dLo_i dHi_i L_i π g_i =
      netZeroPrice (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) π g_i :=
  rfl

private lemma netZeroPrice_fin1_benchmarkTariff {K : ℕ} (H : ℕ)
    (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) :
    netZeroPrice (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i) (fun _ : Fin 1 => L_i)
        (benchmarkTariff H π) g_i =
      benchmarkNetZeroPrice dLo_i dHi_i L_i π g_i := by
  have h1 : netConsumingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
      (fun _ : Fin 1 => L_i) (benchmarkTariff H π) =
      netConsumingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) π := by
    rw [netConsumingThreshold_def, netConsumingThreshold_def, benchmarkTariff_buyRate]
  have h2 : netProducingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
      (fun _ : Fin 1 => L_i) (benchmarkTariff H π) =
      netProducingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) π := by
    rw [netProducingThreshold_def, netProducingThreshold_def, benchmarkTariff_sellRate]
  rw [benchmarkNetZeroPrice_def, netZeroPrice_def, netZeroPrice_def,
    benchmarkTariff_sellRate, benchmarkTariff_buyRate, h1, h2]

/-- Standalone net-zero zone optimal consumption vector $\boldsymbol{d}_i^o(g_i)$. -/
def benchmarkNetZeroDemand {K : ℕ} (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ)
    (π : NemTariff) (g_i : ℝ) : Fin K → ℝ :=
  memberOptimalDemand dLo_i dHi_i L_i (benchmarkNetZeroPrice dLo_i dHi_i L_i π g_i)

/-- Unfolding lemma for `benchmarkNetZeroDemand`. -/
theorem benchmarkNetZeroDemand_def {K : ℕ} (dLo_i dHi_i : Fin K → ℝ) (L_i : Fin K → ℝ → ℝ)
    (π : NemTariff) (g_i : ℝ) :
    benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i =
      memberOptimalDemand dLo_i dHi_i L_i (benchmarkNetZeroPrice dLo_i dHi_i L_i π g_i) :=
  rfl

/-- Simplification lemma for `benchmarkNetZeroDemand`. -/
@[simp, grind =] theorem benchmarkNetZeroDemand_apply {K : ℕ} (dLo_i dHi_i : Fin K → ℝ)
    (L_i : Fin K → ℝ → ℝ) (π : NemTariff) (g_i : ℝ) (k : Fin K) :
    benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i k =
      memberOptimalDemand dLo_i dHi_i L_i (benchmarkNetZeroPrice dLo_i dHi_i L_i π g_i) k :=
  rfl

private lemma memberConsumption_benchmarkNetZeroDemand {K : ℕ} {dLo_i dHi_i : Fin K → ℝ}
    {U_i L_i : Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ k, dLo_i k ≤ dHi_i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo_i k) (dHi_i k)) (U_i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo_i k) (dHi_i k), HasDerivAt (U_i k) (L_i k x) x)
    (hL_cont : ∀ k, ContinuousOn (L_i k) (Set.Icc (dLo_i k) (dHi_i k))) {g_i : ℝ}
    (hg : g_i ∈ Set.Icc
      (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate))
      (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate))) :
    memberConsumption (benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i) = g_i := by
  have hg' : g_i ∈ Set.Icc
      (netConsumingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) π)
      (netProducingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) π) := by
    rw [netConsumingThreshold_apply, totalOptimalDemand_apply, Fin.sum_univ_one,
      ← memberConsumption_apply, netProducingThreshold_apply, totalOptimalDemand_apply,
      Fin.sum_univ_one, ← memberConsumption_apply]
    exact hg
  have heq := totalOptimalDemand_netZeroPrice_eq hπ (fun _ : Fin 1 => hd) (fun _ => hU)
    (fun _ => hderiv) (fun _ => hL_cont) hg'
  rw [totalOptimalDemand_apply, Fin.sum_univ_one] at heq
  rw [memberConsumption_apply, benchmarkNetZeroDemand_def, benchmarkNetZeroPrice_def]
  exact heq

/-- Standalone optimal surplus in the net-consuming zone
$g_i < \mathbf{1}^\top \boldsymbol{d}_i^+$. -/
theorem benchmarkOptimalSurplus_of_lt {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (U_i L_i : Fin K → ℝ → ℝ) (π : NemTariff) {g_i : ℝ}
    (hg : g_i < memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate)) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      memberUtility U_i (memberOptimalDemand dLo_i dHi_i L_i π.buyRate) -
        π.buyRate * (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate) - g_i) -
        π.fixedCharge / H := by
  have hg' : g_i < netConsumingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
      (fun _ : Fin 1 => L_i) (benchmarkTariff H π) := by
    rwa [netConsumingThreshold_fin1]
  have hd_eq : benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i =
      memberOptimalDemand dLo_i dHi_i L_i π.buyRate := by
    rw [benchmarkOptimalConsumption_def,
      optimalConsumption_of_lt (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π) hg' 0,
      netConsumingMemberDemand_def, benchmarkTariff_buyRate]
  rw [benchmarkOptimalSurplus_def, benchmarkSurplus_def, hd_eq, memberSurplus_def,
    netConsumption_apply, benchmarkPayment_of_nonneg H π (sub_pos.mpr hg).le]
  ring

/-- Standalone optimal surplus in the net-consuming zone when $\pi^0 = 0$. -/
theorem benchmarkOptimalSurplus_of_lt_zero {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (U_i L_i : Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) {g_i : ℝ}
    (hg : g_i < memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate)) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      memberUtility U_i (memberOptimalDemand dLo_i dHi_i L_i π.buyRate) -
        π.buyRate * (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate) - g_i) := by
  rw [benchmarkOptimalSurplus_of_lt H dLo_i dHi_i U_i L_i π hg, hπ0, zero_div, sub_zero]

/-- Standalone optimal surplus in the net-zero zone
$g_i \in [\mathbf{1}^\top \boldsymbol{d}_i^+, \mathbf{1}^\top \boldsymbol{d}_i^-]$. -/
theorem benchmarkOptimalSurplus_of_mem_Icc {K : ℕ} (H : ℕ) {dLo_i dHi_i : Fin K → ℝ}
    {U_i L_i : Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hd : ∀ k, dLo_i k ≤ dHi_i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo_i k) (dHi_i k)) (U_i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo_i k) (dHi_i k), HasDerivAt (U_i k) (L_i k x) x)
    (hL_cont : ∀ k, ContinuousOn (L_i k) (Set.Icc (dLo_i k) (dHi_i k))) {g_i : ℝ}
    (hg : g_i ∈ Set.Icc
      (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate))
      (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate))) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      memberUtility U_i (benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i) - π.fixedCharge / H := by
  have hg' : g_i ∈ Set.Icc
      (netConsumingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π))
      (netProducingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π)) := by
    rwa [netConsumingThreshold_fin1, netProducingThreshold_fin1]
  have hd_eq : benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i =
      benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i := by
    rw [benchmarkOptimalConsumption_def,
      optimalConsumption_of_mem_Icc (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) (benchmarkTariff H π) hg' 0,
      netZeroMemberDemand_def, netZeroPrice_fin1_benchmarkTariff,
      benchmarkNetZeroDemand_def]
  have hz_eq : netConsumption (benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i) g_i = 0 := by
    rw [netConsumption_apply,
      memberConsumption_benchmarkNetZeroDemand hπ hd hU hderiv hL_cont hg, sub_self]
  rw [benchmarkOptimalSurplus_def, benchmarkSurplus_def, hd_eq, hz_eq,
    benchmarkPayment_zero, memberSurplus_def]

/-- Standalone optimal surplus in the net-zero zone when $\pi^0 = 0$. -/
theorem benchmarkOptimalSurplus_of_mem_Icc_zero {K : ℕ} (H : ℕ) {dLo_i dHi_i : Fin K → ℝ}
    {U_i L_i : Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) (hd : ∀ k, dLo_i k ≤ dHi_i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo_i k) (dHi_i k)) (U_i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo_i k) (dHi_i k), HasDerivAt (U_i k) (L_i k x) x)
    (hL_cont : ∀ k, ContinuousOn (L_i k) (Set.Icc (dLo_i k) (dHi_i k))) {g_i : ℝ}
    (hg : g_i ∈ Set.Icc
      (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.buyRate))
      (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate))) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      memberUtility U_i (benchmarkNetZeroDemand dLo_i dHi_i L_i π g_i) := by
  rw [benchmarkOptimalSurplus_of_mem_Icc H hπ hd hU hderiv hL_cont hg, hπ0, zero_div, sub_zero]

/-- Standalone optimal surplus in the net-producing zone
$g_i > \mathbf{1}^\top \boldsymbol{d}_i^-$. -/
theorem benchmarkOptimalSurplus_of_gt {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (U_i L_i : Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) {g_i : ℝ}
    (hg : memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) < g_i) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      memberUtility U_i (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) -
        π.sellRate * (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) - g_i) -
        π.fixedCharge / H := by
  have hπ' : (benchmarkTariff H π).sellRate ≤ (benchmarkTariff H π).buyRate := hπ
  have hg' : netProducingThreshold (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
      (fun _ : Fin 1 => L_i) (benchmarkTariff H π) < g_i := by
    rwa [netProducingThreshold_fin1]
  have hd_eq : benchmarkOptimalConsumption H dLo_i dHi_i L_i π g_i =
      memberOptimalDemand dLo_i dHi_i L_i π.sellRate := by
    rw [benchmarkOptimalConsumption_def,
      optimalConsumption_of_gt (fun _ : Fin 1 => dLo_i) (fun _ : Fin 1 => dHi_i)
        (fun _ : Fin 1 => L_i) hπ' hg' 0,
      netProducingMemberDemand_def, benchmarkTariff_sellRate]
  rw [benchmarkOptimalSurplus_def, benchmarkSurplus_def, hd_eq, memberSurplus_def,
    netConsumption_apply, benchmarkPayment_of_nonpos H π (sub_neg.mpr hg).le]
  ring

/-- Standalone optimal surplus in the net-producing zone when $\pi^0 = 0$. -/
theorem benchmarkOptimalSurplus_of_gt_zero {K : ℕ} (H : ℕ) (dLo_i dHi_i : Fin K → ℝ)
    (U_i L_i : Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) {g_i : ℝ}
    (hg : memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) < g_i) :
    benchmarkOptimalSurplus H dLo_i dHi_i U_i L_i π g_i =
      memberUtility U_i (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) -
        π.sellRate *
          (memberConsumption (memberOptimalDemand dLo_i dHi_i L_i π.sellRate) - g_i) := by
  rw [benchmarkOptimalSurplus_of_gt H dLo_i dHi_i U_i L_i hπ hg, hπ0, zero_div, sub_zero]

/-! ### Individual Rationality and Surplus Decomposition -/

/-- Optimal member surplus $S_i^{\ast,\pi_c}(z_i^*, g_{\mathcal{H}})$ under Dynamic NEM. -/
def memberOptimalSurplus {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) : ℝ :=
  memberSurplus (U i)
    (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
    (optimalConsumption dLo dHi L π (aggGeneration g) i)

/-- Unfolding lemma for `memberOptimalSurplus`. -/
theorem memberOptimalSurplus_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberSurplus (U i)
        (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
        (optimalConsumption dLo dHi L π (aggGeneration g) i) :=
  rfl

/-- Simplification lemma for `memberOptimalSurplus`. -/
@[simp, grind =] theorem memberOptimalSurplus_apply {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberSurplus (U i)
        (dynamicNemPayment dLo dHi L π (aggGeneration g) (optimalNetConsumption dLo dHi L π g i))
        (optimalConsumption dLo dHi L π (aggGeneration g) i) :=
  rfl

/-- Optimal member surplus under Dynamic NEM in the net-consuming zone. -/
theorem memberOptimalSurplus_of_lt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberUtility (U i) (netConsumingMemberDemand dLo dHi L π i) -
        π.buyRate * optimalNetConsumption dLo dHi L π g i - π.fixedCharge / H :=
  memberSurplus_optimal_of_lt dLo dHi U L π g hg i

/-- Optimal member surplus under Dynamic NEM in the net-consuming zone when $\pi^0 = 0$. -/
theorem memberOptimalSurplus_of_lt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g < netConsumingThreshold dLo dHi L π) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberUtility (U i) (netConsumingMemberDemand dLo dHi L π i) -
        π.buyRate * optimalNetConsumption dLo dHi L π g i :=
  memberSurplus_optimal_of_lt_zero dLo dHi U L hπ0 g hg i

/-- Optimal member surplus under Dynamic NEM in the net-zero zone. -/
theorem memberOptimalSurplus_of_mem_Icc {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberUtility (U i) (netZeroMemberDemand dLo dHi L π (aggGeneration g) i) -
        netZeroPrice dLo dHi L π (aggGeneration g) * optimalNetConsumption dLo dHi L π g i -
        π.fixedCharge / H :=
  memberSurplus_optimal_of_mem_Icc dLo dHi U L π g hg i

/-- Optimal member surplus under Dynamic NEM in the net-zero zone when $\pi^0 = 0$. -/
theorem memberOptimalSurplus_of_mem_Icc_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
      (netProducingThreshold dLo dHi L π)) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberUtility (U i) (netZeroMemberDemand dLo dHi L π (aggGeneration g) i) -
        netZeroPrice dLo dHi L π (aggGeneration g) * optimalNetConsumption dLo dHi L π g i :=
  memberSurplus_optimal_of_mem_Icc_zero dLo dHi U L hπ0 g hg i

/-- Optimal member surplus under Dynamic NEM in the net-producing zone. -/
theorem memberOptimalSurplus_of_gt {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberUtility (U i) (netProducingMemberDemand dLo dHi L π i) -
        π.sellRate * optimalNetConsumption dLo dHi L π g i - π.fixedCharge / H :=
  memberSurplus_optimal_of_gt dLo dHi U L hπ g hg i

/-- Optimal member surplus under Dynamic NEM in the net-producing zone when $\pi^0 = 0$. -/
theorem memberOptimalSurplus_of_gt_zero {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (U L : Fin H → Fin K → ℝ → ℝ) {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ)
    (hg : netProducingThreshold dLo dHi L π < aggGeneration g) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i =
      memberUtility (U i) (netProducingMemberDemand dLo dHi L π i) -
        π.sellRate * optimalNetConsumption dLo dHi L π g i :=
  memberSurplus_optimal_of_gt_zero dLo dHi U L hπ hπ0 g hg i

/-- Individual rationality under Dynamic NEM: for arbitrary $H, K$, box constraints, and fixed
charge $\pi^0 \ge 0$, every community member achieves surplus at least their optimal standalone
benchmark surplus under the utility's NEM X tariff. -/
theorem individual_rationality_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (i : Fin H) (hd : ∀ k, dLo i k ≤ dHi i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) :
    benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) ≤
      memberOptimalSurplus dLo dHi U L π g i := by
  set dBench := benchmarkOptimalConsumption H (dLo i) (dHi i) (L i) π (g i)
  have hdBench : dBench ∈ memberFeasibleSet (dLo i) (dHi i) :=
    benchmarkOptimalConsumption_mem_memberFeasibleSet H hd (L i) π (g i)
  have hrate := dynamicNemRate_mem_Icc dLo dHi L hπ.sellRate_le_buyRate (aggGeneration g)
  have h1 : benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) ≤
      memberSurplus (U i)
        (dynamicNemPayment dLo dHi L π (aggGeneration g) (netConsumption dBench (g i)))
        dBench := by
    rw [benchmarkOptimalSurplus_def, dynamicNemPayment_def]
    exact benchmarkSurplus_le_memberSurplus_linearPolicyPayment hπ H (U i) (g i) dBench
      hrate.1 hrate.2
  have h2 := (individual_surplus_maximization π g i hd hU hderiv).2 hdBench
  exact h1.trans h2

/-- Non-adopter individual rationality: a community member without renewable generation ($g_i = 0$)
achieves surplus at least their standalone benchmark surplus at zero generation. -/
theorem non_adopter_individual_rationality {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (i : Fin H) (hg : g i = 0) (hd : ∀ k, dLo i k ≤ dHi i k)
    (hU : ∀ k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) :
    benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π 0 ≤
      memberOptimalSurplus dLo dHi U L π g i := by
  rw [← hg]
  exact individual_rationality_dynamicNem hπ g i hd hU hderiv

/-- Community welfare dominance: for $H \neq 0$, optimal centralized community social welfare is
at least the sum of the $H$ members' optimal standalone benchmark surpluses. -/
theorem community_welfare_ge_sum_benchmark {H K : ℕ} (hH : H ≠ 0) {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    (∑ i, benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i)) ≤
      (∑ i, memberUtility (U i) (optimalConsumption dLo dHi L π (aggGeneration g) i)) -
        communityPayment π
          (aggNetConsumption (optimalConsumption dLo dHi L π (aggGeneration g)) g) := by
  have hsum : (∑ i, benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i)) ≤
      ∑ i, memberOptimalSurplus dLo dHi U L π g i :=
    Finset.sum_le_sum fun i _ => individual_rationality_dynamicNem hπ g i (hd i) (hU i) (hderiv i)
  rw [← sum_optimal_memberSurplus_eq_centralized_welfare hH hπ.sellRate_le_buyRate g hd hU hderiv
    hL_cont]
  exact hsum

/-- Rooftop concavity secant inequality: for a strictly concave differentiable function $u$ with
derivative $l$ on $I$ and $x < y$ in $I$, the secant slope lies strictly between $l(y)$ and
$l(x)$. -/
theorem rooftop_concavity_ineq {I : Set ℝ} {u l : ℝ → ℝ} (hu : StrictConcaveOn ℝ I u)
    (hderiv : ∀ z ∈ I, HasDerivAt u (l z) z) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
    l y < (u y - u x) / (y - x) ∧ (u y - u x) / (y - x) < l x := by
  have h1 := hu.lt_slope_of_hasDerivAt hx hy hxy (hderiv y hy)
  have h2 := hu.slope_lt_of_hasDerivAt hx hy hxy (hderiv x hx)
  rw [slope_def_field] at h1 h2
  exact ⟨h1, h2⟩

private lemma concave_secant_bounds {I : Set ℝ} {u l : ℝ → ℝ} (hu : StrictConcaveOn ℝ I u)
    (hderiv : ∀ z ∈ I, HasDerivAt u (l z) z) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    l y * (y - x) ≤ u y - u x ∧ u y - u x ≤ l x * (y - x) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨h1, h2⟩ := rooftop_concavity_ineq hu hderiv hx hy hlt
    have hpos : 0 < y - x := sub_pos.mpr hlt
    exact ⟨((lt_div_iff₀ hpos).mp h1).le, ((div_lt_iff₀ hpos).mp h2).le⟩
  · simp
  · obtain ⟨h1, h2⟩ := rooftop_concavity_ineq hu hderiv hy hx hgt
    have hpos : 0 < x - y := sub_pos.mpr hgt
    have h1' := ((lt_div_iff₀ hpos).mp h1).le
    have h2' := ((div_lt_iff₀ hpos).mp h2).le
    have hneg1 : l x * (x - y) = -(l x * (y - x)) := by ring
    have hneg2 : l y * (x - y) = -(l y * (y - x)) := by ring
    exact ⟨by linarith, by linarith⟩

private lemma deriv_clampedDemand_eq_of_mem_Icc {dLo dHi μ : ℝ} {u l : ℝ → ℝ} (hd : dLo ≤ dHi)
    (hu : StrictConcaveOn ℝ (Set.Icc dLo dHi) u)
    (hderiv : ∀ x ∈ Set.Icc dLo dHi, HasDerivAt u (l x) x)
    (hl_cont : ContinuousOn l (Set.Icc dLo dHi)) (hlo : l dHi ≤ μ) (hhi : μ ≤ l dLo) :
    l (clampedDemand dLo dHi l μ) = μ := by
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hd hl_cont ⟨hlo, hhi⟩
  have hAnti : StrictAntiOn l (Set.Icc dLo dHi) := fun x hx y hy hxy =>
    (hu.lt_slope_of_hasDerivAt hx hy hxy (hderiv y hy)).trans
      (hu.slope_lt_of_hasDerivAt hx hy hxy (hderiv x hx))
  rw [clampedDemand_of_eq hAnti hc_mem hc_eq, hc_eq]

/-- Nine-piece surplus gain expression $S_i^{\ast,\pi_c}(z_i^*, g_{\mathcal{H}}) -
S_i^{\ast,\pi}(g_i)$ for $K = 1$ and $\pi^0 = 0$ across the $3 \times 3$ product of community and
standalone customer operational zones. -/
def surplusGainNinePiece {H : ℕ} (dLo dHi : Fin H → Fin 1 → ℝ)
    (U L : Fin H → Fin 1 → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) : ℝ :=
  let gTot := aggGeneration g
  let dH_pos := netConsumingThreshold dLo dHi L π
  let dH_neg := netProducingThreshold dLo dHi L π
  let d_pos := netConsumingMemberDemand dLo dHi L π i 0
  let d_zero := netZeroMemberDemand dLo dHi L π gTot i 0
  let d_neg := netProducingMemberDemand dLo dHi L π i 0
  let piz := netZeroPrice dLo dHi L π gTot
  let u := U i 0
  let gi := g i
  if gTot < dH_pos then
    if gi < d_pos then 0
    else if gi ≤ d_neg then u d_pos - u gi - π.buyRate * (d_pos - gi)
    else u d_pos - u d_neg - π.buyRate * (d_pos - gi) + π.sellRate * (d_neg - gi)
  else if gTot ≤ dH_neg then
    if gi < d_pos then
      u d_zero - u d_pos - piz * (d_zero - gi) + π.buyRate * (d_pos - gi)
    else if gi ≤ d_neg then u d_zero - u gi - piz * (d_zero - gi)
    else u d_zero - u d_neg - piz * (d_zero - gi) + π.sellRate * (d_neg - gi)
  else
    if gi < d_pos then
      u d_neg - u d_pos - π.sellRate * (d_neg - gi) + π.buyRate * (d_pos - gi)
    else if gi ≤ d_neg then u d_neg - u gi - π.sellRate * (d_neg - gi)
    else 0

/-- Unfolding lemma for `surplusGainNinePiece`. -/
theorem surplusGainNinePiece_def {H : ℕ} (dLo dHi : Fin H → Fin 1 → ℝ)
    (U L : Fin H → Fin 1 → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) :
    surplusGainNinePiece dLo dHi U L π g i =
      let gTot := aggGeneration g
      let dH_pos := netConsumingThreshold dLo dHi L π
      let dH_neg := netProducingThreshold dLo dHi L π
      let d_pos := netConsumingMemberDemand dLo dHi L π i 0
      let d_zero := netZeroMemberDemand dLo dHi L π gTot i 0
      let d_neg := netProducingMemberDemand dLo dHi L π i 0
      let piz := netZeroPrice dLo dHi L π gTot
      let u := U i 0
      let gi := g i
      if gTot < dH_pos then
        if gi < d_pos then 0
        else if gi ≤ d_neg then u d_pos - u gi - π.buyRate * (d_pos - gi)
        else u d_pos - u d_neg - π.buyRate * (d_pos - gi) + π.sellRate * (d_neg - gi)
      else if gTot ≤ dH_neg then
        if gi < d_pos then
          u d_zero - u d_pos - piz * (d_zero - gi) + π.buyRate * (d_pos - gi)
        else if gi ≤ d_neg then u d_zero - u gi - piz * (d_zero - gi)
        else u d_zero - u d_neg - piz * (d_zero - gi) + π.sellRate * (d_neg - gi)
      else
        if gi < d_pos then
          u d_neg - u d_pos - π.sellRate * (d_neg - gi) + π.buyRate * (d_pos - gi)
        else if gi ≤ d_neg then u d_neg - u gi - π.sellRate * (d_neg - gi)
        else 0 :=
  rfl

/-- Simplification lemma for `surplusGainNinePiece`. -/
@[simp, grind =] theorem surplusGainNinePiece_apply {H : ℕ} (dLo dHi : Fin H → Fin 1 → ℝ)
    (U L : Fin H → Fin 1 → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) (i : Fin H) :
    surplusGainNinePiece dLo dHi U L π g i =
      let gTot := aggGeneration g
      let dH_pos := netConsumingThreshold dLo dHi L π
      let dH_neg := netProducingThreshold dLo dHi L π
      let d_pos := netConsumingMemberDemand dLo dHi L π i 0
      let d_zero := netZeroMemberDemand dLo dHi L π gTot i 0
      let d_neg := netProducingMemberDemand dLo dHi L π i 0
      let piz := netZeroPrice dLo dHi L π gTot
      let u := U i 0
      let gi := g i
      if gTot < dH_pos then
        if gi < d_pos then 0
        else if gi ≤ d_neg then u d_pos - u gi - π.buyRate * (d_pos - gi)
        else u d_pos - u d_neg - π.buyRate * (d_pos - gi) + π.sellRate * (d_neg - gi)
      else if gTot ≤ dH_neg then
        if gi < d_pos then
          u d_zero - u d_pos - piz * (d_zero - gi) + π.buyRate * (d_pos - gi)
        else if gi ≤ d_neg then u d_zero - u gi - piz * (d_zero - gi)
        else u d_zero - u d_neg - piz * (d_zero - gi) + π.sellRate * (d_neg - gi)
      else
        if gi < d_pos then
          u d_neg - u d_pos - π.sellRate * (d_neg - gi) + π.buyRate * (d_pos - gi)
        else if gi ≤ d_neg then u d_neg - u gi - π.sellRate * (d_neg - gi)
        else 0 :=
  rfl

private lemma memberConsumption_fin1 (d : Fin 1 → ℝ) :
    memberConsumption d = d 0 := by
  rw [memberConsumption_apply, Fin.sum_univ_one]

private lemma memberUtility_fin1 (U_i : Fin 1 → ℝ → ℝ) (d : Fin 1 → ℝ) :
    memberUtility U_i d = U_i 0 (d 0) := by
  rw [memberUtility_apply, Fin.sum_univ_one]

/-- Exact nine-piece expansion of the surplus gain $S_i^{\ast,\pi_c}(z_i^*, g_{\mathcal{H}}) -
S_i^{\ast,\pi}(g_i)$ for $K = 1$ and $\pi^0 = 0$. -/
theorem memberOptimalSurplus_sub_benchmarkOptimalSurplus_eq_ninePiece {H : ℕ}
    {dLo dHi : Fin H → Fin 1 → ℝ} {U L : Fin H → Fin 1 → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (hπ0 : π.fixedCharge = 0) (hd : ∀ j, dLo j 0 ≤ dHi j 0)
    (hU : ∀ j, StrictConcaveOn ℝ (Set.Icc (dLo j 0) (dHi j 0)) (U j 0))
    (hderiv : ∀ j, ∀ x ∈ Set.Icc (dLo j 0) (dHi j 0), HasDerivAt (U j 0) (L j 0 x) x)
    (hL_cont : ∀ j, ContinuousOn (L j 0) (Set.Icc (dLo j 0) (dHi j 0)))
    (g : Fin H → ℝ) (i : Fin H) :
    memberOptimalSurplus dLo dHi U L π g i -
        benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) =
      surplusGainNinePiece dLo dHi U L π g i := by
  have hd' : ∀ j k, dLo j k ≤ dHi j k := fun j k => by fin_cases k; exact hd j
  have hU' : ∀ j k, StrictConcaveOn ℝ (Set.Icc (dLo j k) (dHi j k)) (U j k) :=
    fun j k => by fin_cases k; exact hU j
  have hderiv' : ∀ j k, ∀ x ∈ Set.Icc (dLo j k) (dHi j k), HasDerivAt (U j k) (L j k x) x :=
    fun j k => by fin_cases k; exact hderiv j
  have hL_cont' : ∀ j k, ContinuousOn (L j k) (Set.Icc (dLo j k) (dHi j k)) :=
    fun j k => by fin_cases k; exact hL_cont j
  have hbench_zone :
      benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) =
        if g i < netConsumingMemberDemand dLo dHi L π i 0 then
          U i 0 (netConsumingMemberDemand dLo dHi L π i 0) -
            π.buyRate * (netConsumingMemberDemand dLo dHi L π i 0 - g i)
        else if g i ≤ netProducingMemberDemand dLo dHi L π i 0 then
          U i 0 (g i)
        else
          U i 0 (netProducingMemberDemand dLo dHi L π i 0) -
            π.sellRate * (netProducingMemberDemand dLo dHi L π i 0 - g i) := by
    have hmc_pos : memberConsumption (memberOptimalDemand (dLo i) (dHi i) (L i) π.buyRate) =
        netConsumingMemberDemand dLo dHi L π i 0 := by
      rw [memberConsumption_fin1, netConsumingMemberDemand_apply]
    have hmc_neg : memberConsumption (memberOptimalDemand (dLo i) (dHi i) (L i) π.sellRate) =
        netProducingMemberDemand dLo dHi L π i 0 := by
      rw [memberConsumption_fin1, netProducingMemberDemand_apply]
    split_ifs with hlt hle
    · have hlt' : g i < memberConsumption (memberOptimalDemand (dLo i) (dHi i) (L i) π.buyRate) :=
        by rwa [hmc_pos]
      rw [benchmarkOptimalSurplus_of_lt_zero H (dLo i) (dHi i) (U i) (L i) hπ0 hlt',
        memberUtility_fin1, hmc_pos, netConsumingMemberDemand_apply]
    · have hg_icc : g i ∈ Set.Icc
          (memberConsumption (memberOptimalDemand (dLo i) (dHi i) (L i) π.buyRate))
          (memberConsumption (memberOptimalDemand (dLo i) (dHi i) (L i) π.sellRate)) := by
        rw [hmc_pos, hmc_neg]; exact ⟨not_lt.mp hlt, hle⟩
      have hd0 : benchmarkNetZeroDemand (dLo i) (dHi i) (L i) π (g i) 0 = g i := by
        rw [← memberConsumption_fin1 (benchmarkNetZeroDemand (dLo i) (dHi i) (L i) π (g i))]
        exact memberConsumption_benchmarkNetZeroDemand hπ.sellRate_le_buyRate (hd' i) (hU' i)
          (hderiv' i) (hL_cont' i) hg_icc
      rw [benchmarkOptimalSurplus_of_mem_Icc_zero H hπ.sellRate_le_buyRate hπ0 (hd' i) (hU' i)
        (hderiv' i) (hL_cont' i) hg_icc, memberUtility_fin1, hd0]
    · have hgt' : memberConsumption (memberOptimalDemand (dLo i) (dHi i) (L i) π.sellRate) < g i :=
        by rw [hmc_neg]; exact not_le.mp hle
      rw [benchmarkOptimalSurplus_of_gt_zero H (dLo i) (dHi i) (U i) (L i) hπ.sellRate_le_buyRate
        hπ0 hgt', memberUtility_fin1, hmc_neg, netProducingMemberDemand_apply]
  rw [surplusGainNinePiece_def]
  dsimp only
  by_cases hg_lt : aggGeneration g < netConsumingThreshold dLo dHi L π
  · simp only [hg_lt, ↓reduceIte]
    rw [memberOptimalSurplus_of_lt_zero dLo dHi U L hπ0 g hg_lt i,
      optimalNetConsumption_of_lt dLo dHi L π g hg_lt i, Fin.sum_univ_one,
      memberUtility_fin1, hbench_zone]
    split_ifs <;> ring
  · simp only [hg_lt, ↓reduceIte]
    by_cases hg_le : aggGeneration g ≤ netProducingThreshold dLo dHi L π
    · have hg_icc : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
          (netProducingThreshold dLo dHi L π) := ⟨not_lt.mp hg_lt, hg_le⟩
      simp only [hg_le, ↓reduceIte]
      rw [memberOptimalSurplus_of_mem_Icc_zero dLo dHi U L hπ0 g hg_icc i,
        optimalNetConsumption_of_mem_Icc dLo dHi L π g hg_icc i,
        Fin.sum_univ_one, memberUtility_fin1, hbench_zone]
      split_ifs <;> ring
    · have hg_gt : netProducingThreshold dLo dHi L π < aggGeneration g := not_le.mp hg_le
      simp only [hg_le, ↓reduceIte]
      rw [memberOptimalSurplus_of_gt_zero dLo dHi U L hπ.sellRate_le_buyRate
        hπ0 g hg_gt i, optimalNetConsumption_of_gt dLo dHi L hπ.sellRate_le_buyRate g hg_gt i,
        Fin.sum_univ_one, memberUtility_fin1, hbench_zone]
      split_ifs <;> ring

/-- Nine-piece surplus gain decomposition and non-negativity via rooftop concavity: for $K = 1$,
$\pi^0 = 0$, and interior marginal utility bounds
$L_{i,0}(\overline{d}_{i,0}) \le \pi^- \le \pi^+ \le L_{i,0}(\underline{d}_{i,0})$, the surplus
gain equals `surplusGainNinePiece` and is nonnegative in every one of the nine zone pairs. -/
theorem surplus_gain_nine_piece_decomposition {H : ℕ} {dLo dHi : Fin H → Fin 1 → ℝ}
    {U L : Fin H → Fin 1 → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible)
    (hπ0 : π.fixedCharge = 0) (hd : ∀ j, dLo j 0 ≤ dHi j 0)
    (hU : ∀ j, StrictConcaveOn ℝ (Set.Icc (dLo j 0) (dHi j 0)) (U j 0))
    (hderiv : ∀ j, ∀ x ∈ Set.Icc (dLo j 0) (dHi j 0), HasDerivAt (U j 0) (L j 0 x) x)
    (hL_cont : ∀ j, ContinuousOn (L j 0) (Set.Icc (dLo j 0) (dHi j 0)))
    (g : Fin H → ℝ) (i : Fin H)
    (hlo_bd : L i 0 (dHi i 0) ≤ π.sellRate) (hhi_bd : π.buyRate ≤ L i 0 (dLo i 0)) :
    memberOptimalSurplus dLo dHi U L π g i -
        benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) =
      surplusGainNinePiece dLo dHi U L π g i ∧
      0 ≤ surplusGainNinePiece dLo dHi U L π g i := by
  refine ⟨memberOptimalSurplus_sub_benchmarkOptimalSurplus_eq_ninePiece
    hπ hπ0 hd hU hderiv hL_cont g i, ?_⟩
  set I := Set.Icc (dLo i 0) (dHi i 0)
  set d_pos := netConsumingMemberDemand dLo dHi L π i 0
  set d_zero := netZeroMemberDemand dLo dHi L π (aggGeneration g) i 0
  set d_neg := netProducingMemberDemand dLo dHi L π i 0
  set piz := netZeroPrice dLo dHi L π (aggGeneration g)
  have hpiz : π.sellRate ≤ piz ∧ piz ≤ π.buyRate :=
    netZeroPrice_mem_Icc dLo dHi L hπ.sellRate_le_buyRate (aggGeneration g)
  have hd_pos_mem : d_pos ∈ I := clampedDemand_mem_Icc (hd i) (L i 0) π.buyRate
  have hd_zero_mem : d_zero ∈ I := clampedDemand_mem_Icc (hd i) (L i 0) piz
  have hd_neg_mem : d_neg ∈ I := clampedDemand_mem_Icc (hd i) (L i 0) π.sellRate
  have hL_pos : L i 0 d_pos = π.buyRate := deriv_clampedDemand_eq_of_mem_Icc (hd i) (hU i)
    (hderiv i) (hL_cont i) (hlo_bd.trans hπ.sellRate_le_buyRate) hhi_bd
  have hL_zero : L i 0 d_zero = piz := deriv_clampedDemand_eq_of_mem_Icc (hd i) (hU i)
    (hderiv i) (hL_cont i) (hlo_bd.trans hpiz.1) (hpiz.2.trans hhi_bd)
  have hL_neg : L i 0 d_neg = π.sellRate := deriv_clampedDemand_eq_of_mem_Icc (hd i) (hU i)
    (hderiv i) (hL_cont i) hlo_bd (hπ.sellRate_le_buyRate.trans hhi_bd)
  rw [surplusGainNinePiece_def]
  dsimp only
  split_ifs with hg_lt h1 h2 hg_le h3 h4 h5 h6
  · exact le_rfl
  · have hgi_mem : g i ∈ I := ⟨hd_pos_mem.1.trans (not_lt.mp h1), h2.trans hd_neg_mem.2⟩
    have hsec := (concave_secant_bounds (hU i) (hderiv i) hgi_mem hd_pos_mem).1
    rw [hL_pos] at hsec
    linarith
  · have hsec := (concave_secant_bounds (hU i) (hderiv i) hd_neg_mem hd_pos_mem).1
    rw [hL_pos] at hsec
    have hgt : d_neg < g i := not_le.mp h2
    have hprod : 0 ≤ (π.buyRate - π.sellRate) * (g i - d_neg) :=
      mul_nonneg (sub_nonneg.mpr hπ.sellRate_le_buyRate) (sub_pos.mpr hgt).le
    linarith [show π.buyRate * (d_pos - d_neg) - π.buyRate * (d_pos - g i) +
      π.sellRate * (d_neg - g i) = (π.buyRate - π.sellRate) * (g i - d_neg) by ring]
  · have hsec := (concave_secant_bounds (hU i) (hderiv i) hd_pos_mem hd_zero_mem).1
    rw [hL_zero] at hsec
    have hprod : 0 ≤ (π.buyRate - piz) * (d_pos - g i) :=
      mul_nonneg (sub_nonneg.mpr hpiz.2) (sub_pos.mpr h3).le
    linarith [show piz * (d_zero - d_pos) - piz * (d_zero - g i) +
      π.buyRate * (d_pos - g i) = (π.buyRate - piz) * (d_pos - g i) by ring]
  · have hgi_mem : g i ∈ I := ⟨hd_pos_mem.1.trans (not_lt.mp h3), h4.trans hd_neg_mem.2⟩
    have hsec := (concave_secant_bounds (hU i) (hderiv i) hgi_mem hd_zero_mem).1
    rw [hL_zero] at hsec
    linarith
  · have hsec := (concave_secant_bounds (hU i) (hderiv i) hd_neg_mem hd_zero_mem).1
    rw [hL_zero] at hsec
    have hgt : d_neg < g i := not_le.mp h4
    have hprod : 0 ≤ (piz - π.sellRate) * (g i - d_neg) :=
      mul_nonneg (sub_nonneg.mpr hpiz.1) (sub_pos.mpr hgt).le
    linarith [show piz * (d_zero - d_neg) - piz * (d_zero - g i) +
      π.sellRate * (d_neg - g i) = (piz - π.sellRate) * (g i - d_neg) by ring]
  · have hsec := (concave_secant_bounds (hU i) (hderiv i) hd_pos_mem hd_neg_mem).1
    rw [hL_neg] at hsec
    have hprod : 0 ≤ (π.buyRate - π.sellRate) * (d_pos - g i) :=
      mul_nonneg (sub_nonneg.mpr hπ.sellRate_le_buyRate) (sub_pos.mpr h5).le
    linarith [show π.sellRate * (d_neg - d_pos) - π.sellRate * (d_neg - g i) +
      π.buyRate * (d_pos - g i) = (π.buyRate - π.sellRate) * (d_pos - g i) by ring]
  · have hgi_mem : g i ∈ I := ⟨hd_pos_mem.1.trans (not_lt.mp h5), h6.trans hd_neg_mem.2⟩
    have hsec := (concave_secant_bounds (hU i) (hderiv i) hgi_mem hd_neg_mem).1
    rw [hL_neg] at hsec
    linarith
  · exact le_rfl

/-! ### Cost-Causation Principle Conformity -/

/-- Dynamic NEM satisfies Axiom 1 (individual rationality) at optimal decisions. -/
theorem isIndividuallyRational_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (g : Fin H → ℝ)
    (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) :
    IsIndividuallyRational
      (fun i => memberOptimalSurplus dLo dHi U L π g i)
      (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i)) :=
  fun i => individual_rationality_dynamicNem hπ g i (hd i) (hU i) (hderiv i)

/-- Dynamic NEM satisfies Axiom 2 (profit-neutrality / budget-balance) at optimal decisions when
$H \neq 0$. -/
theorem isProfitNeutralRule_dynamicNem {H K : ℕ} (hH : H ≠ 0) {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.sellRate ≤ π.buyRate)
    (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsProfitNeutralRule π
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) := by
  have hpn := isProfitNeutral_dynamicNem hH hπ g hd hU hderiv hL_cont
  exact (isProfitNeutralRule_iff_isProfitNeutral π
    (optimalConsumption dLo dHi L π (aggGeneration g)) g _).mpr hpn

/-- Dynamic NEM satisfies Axiom 3 (equity) at optimal decisions. -/
theorem isEquitableRule_dynamicNem {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ)
    (L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ) :
    IsEquitableRule
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  isEquitableRule_linearPolicyPayment (π.fixedCharge / H)
    (dynamicNemRate dLo dHi L π (aggGeneration g)) (fun i => optimalNetConsumption dLo dHi L π g i)

/-- Dynamic NEM satisfies Axiom 4 (fixed-charge-adjusted monotonicity) at optimal decisions for all
tariffs with $0 \le \pi^- \le \pi^+$. -/
theorem isAdjustedMonotonicRule_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hsell : 0 ≤ π.sellRate)
    (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ) :
    IsAdjustedMonotonicRule (π.fixedCharge / H)
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  isAdjustedMonotonicRule_linearPolicyPayment (π.fixedCharge / H)
    (hsell.trans (dynamicNemRate_mem_Icc dLo dHi L hπ (aggGeneration g)).1)
    (fun i => optimalNetConsumption dLo dHi L π g i)

/-- Dynamic NEM satisfies unadjusted payment monotonicity at optimal decisions when $\pi^0 = 0$. -/
theorem isMonotonicRule_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hsell : 0 ≤ π.sellRate)
    (hπ : π.sellRate ≤ π.buyRate) (hπ0 : π.fixedCharge = 0) (g : Fin H → ℝ) :
    IsMonotonicRule
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) := by
  have hadj := isAdjustedMonotonicRule_dynamicNem (dLo := dLo) (dHi := dHi) (L := L) hsell hπ g
  have hzero : π.fixedCharge / H = 0 := by rw [hπ0, zero_div]
  rwa [hzero, isAdjustedMonotonicRule_zero_iff] at hadj

/-- Dynamic NEM satisfies strict Axiom 5 (cost-causation penalty) at optimal decisions when
$0 < \pi^- \le \pi^+$. -/
theorem isCostCausingPenaltyRule_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hsell : 0 < π.sellRate)
    (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ) :
    IsCostCausingPenaltyRule (π.fixedCharge / H)
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  isCostCausingPenaltyRule_linearPolicyPayment (π.fixedCharge / H)
    (hsell.trans_le (dynamicNemRate_mem_Icc dLo dHi L hπ (aggGeneration g)).1)
    (fun i => optimalNetConsumption dLo dHi L π g i)

/-- Dynamic NEM satisfies weak Axiom 5 (nonnegative cost-causation penalty) at optimal decisions
for all tariffs with $0 \le \pi^- \le \pi^+$. -/
theorem isWeakCostCausingPenaltyRule_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hsell : 0 ≤ π.sellRate)
    (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ) :
    IsWeakCostCausingPenaltyRule (π.fixedCharge / H)
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  isWeakCostCausingPenaltyRule_linearPolicyPayment (π.fixedCharge / H)
    (hsell.trans (dynamicNemRate_mem_Icc dLo dHi L hπ (aggGeneration g)).1)
    (fun i => optimalNetConsumption dLo dHi L π g i)

/-- Dynamic NEM satisfies strict Axiom 6 (cost-mitigation reward) at optimal decisions when
$0 < \pi^- \le \pi^+$. -/
theorem isCostMitigatingRewardRule_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hsell : 0 < π.sellRate)
    (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ) :
    IsCostMitigatingRewardRule (π.fixedCharge / H)
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  isCostMitigatingRewardRule_linearPolicyPayment (π.fixedCharge / H)
    (hsell.trans_le (dynamicNemRate_mem_Icc dLo dHi L hπ (aggGeneration g)).1)
    (fun i => optimalNetConsumption dLo dHi L π g i)

/-- Dynamic NEM satisfies weak Axiom 6 (nonpositive cost-mitigation reward) at optimal decisions
for all tariffs with $0 \le \pi^- \le \pi^+$. -/
theorem isWeakCostMitigatingRewardRule_dynamicNem {H K : ℕ} {dLo dHi : Fin H → Fin K → ℝ}
    {L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hsell : 0 ≤ π.sellRate)
    (hπ : π.sellRate ≤ π.buyRate) (g : Fin H → ℝ) :
    IsWeakCostMitigatingRewardRule (π.fixedCharge / H)
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  isWeakCostMitigatingRewardRule_linearPolicyPayment (π.fixedCharge / H)
    (hsell.trans (dynamicNemRate_mem_Icc dLo dHi L hπ (aggGeneration g)).1)
    (fun i => optimalNetConsumption dLo dHi L π g i)

/-- Cost-causation principle conformity: under $H \neq 0$, an admissible tariff $\pi$, and strictly
positive export rate $\pi^- > 0$, Dynamic NEM satisfies all six cost-causation axioms at optimal
community decisions. -/
theorem dynamicNem_cost_causation_conformity {H K : ℕ} (hH : H ≠ 0) {dLo dHi : Fin H → Fin K → ℝ}
    {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff} (hπ : π.IsAdmissible) (hsell : 0 < π.sellRate)
    (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsCostCausationCompliant π (π.fixedCharge / H)
      (fun i => memberOptimalSurplus dLo dHi U L π g i)
      (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i))
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  ⟨isIndividuallyRational_dynamicNem hπ g hd hU hderiv,
    isProfitNeutralRule_dynamicNem hH hπ.sellRate_le_buyRate g hd hU hderiv hL_cont,
    isEquitableRule_dynamicNem dLo dHi L π g,
    isAdjustedMonotonicRule_dynamicNem hπ.sellRate_nonneg hπ.sellRate_le_buyRate g,
    isCostCausingPenaltyRule_dynamicNem hsell hπ.sellRate_le_buyRate g,
    isCostMitigatingRewardRule_dynamicNem hsell hπ.sellRate_le_buyRate g⟩

/-- Weak cost-causation principle conformity: under $H \neq 0$ and any admissible tariff $\pi$
(including $\pi^- = 0$), Dynamic NEM satisfies individual rationality, profit-neutrality, equity,
fixed-charge-adjusted monotonicity, and weak cost-causation penalty and cost-mitigation reward. -/
theorem dynamicNem_weak_cost_causation_conformity {H K : ℕ} (hH : H ≠ 0)
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsWeakCostCausationCompliant π (π.fixedCharge / H)
      (fun i => memberOptimalSurplus dLo dHi U L π g i)
      (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i))
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) :=
  ⟨isIndividuallyRational_dynamicNem hπ g hd hU hderiv,
    isProfitNeutralRule_dynamicNem hH hπ.sellRate_le_buyRate g hd hU hderiv hL_cont,
    isEquitableRule_dynamicNem dLo dHi L π g,
    isAdjustedMonotonicRule_dynamicNem hπ.sellRate_nonneg hπ.sellRate_le_buyRate g,
    isWeakCostCausingPenaltyRule_dynamicNem hπ.sellRate_nonneg hπ.sellRate_le_buyRate g,
    isWeakCostMitigatingRewardRule_dynamicNem hπ.sellRate_nonneg hπ.sellRate_le_buyRate g⟩

/-- Unadjusted cost-causation principle conformity: when $\pi^0 = 0$ and $\pi^- > 0$, Dynamic NEM
satisfies literal unadjusted cost-causation compliance at optimal community decisions. -/
theorem dynamicNem_unadjusted_cost_causation_conformity {H K : ℕ} (hH : H ≠ 0)
    {dLo dHi : Fin H → Fin K → ℝ} {U L : Fin H → Fin K → ℝ → ℝ} {π : NemTariff}
    (hπ : π.IsAdmissible) (hsell : 0 < π.sellRate) (hπ0 : π.fixedCharge = 0)
    (g : Fin H → ℝ) (hd : ∀ i k, dLo i k ≤ dHi i k)
    (hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k))
    (hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x)
    (hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) :
    IsUnadjustedCostCausationCompliant π (π.fixedCharge / H)
      (fun i => memberOptimalSurplus dLo dHi U L π g i)
      (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i))
      (fun i => optimalNetConsumption dLo dHi L π g i)
      (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
        (optimalNetConsumption dLo dHi L π g i)) := by
  have h := dynamicNem_cost_causation_conformity hH hπ hsell g hd hU hderiv hL_cont
  have hzero : π.fixedCharge / H = 0 := by rw [hπ0, zero_div]
  rw [hzero] at h ⊢
  exact (isCostCausationCompliant_zero_iff π _ _ _ _).mp h

/-! ### Quadratic-Utility Non-Vacuity Witness -/

private lemma strictConcaveOn_quadratic (c a b : ℝ) :
    StrictConcaveOn ℝ (Set.Icc a b) (fun d => c * d - d ^ 2) := by
  refine ⟨convex_Icc a b, fun x _ y _ hxy α β hα hβ hsum => ?_⟩
  simp only [smul_eq_mul]
  have hid : (c * (α * x + β * y) - (α * x + β * y) ^ 2) -
      (α * (c * x - x ^ 2) + β * (c * y - y ^ 2)) =
      α * β * (x - y) ^ 2 + (1 - (α + β)) * (α * x ^ 2 + β * y ^ 2) := by
    ring
  have hpos : 0 < α * β * (x - y) ^ 2 :=
    mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  rw [hsum, sub_self, zero_mul, add_zero] at hid
  linarith

private lemma hasDerivAt_quadratic (c d : ℝ) :
    HasDerivAt (fun x : ℝ => c * x - x ^ 2) (c - 2 * d) d := by
  have h1 : HasDerivAt (fun x : ℝ => c * x) c d := by
    simpa using (hasDerivAt_id d).const_mul c
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
    simpa using hasDerivAt_pow 2 d
  exact h1.sub h2

private lemma strictAntiOn_linear_sub (c a b : ℝ) :
    StrictAntiOn (fun x : ℝ => c - 2 * x) (Set.Icc a b) := by
  intro x _ y _ hxy
  linarith

private lemma strictMonoOn_quad {c a b : ℝ} (hhi : 2 * b < c) :
    StrictMonoOn (fun d => c * d - d ^ 2) (Set.Icc a b) := by
  intro x _ y hy hxy
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < c - (x + y) := by linarith [hy.2]
  have hprod : 0 < (y - x) * (c - (x + y)) := mul_pos h1 h2
  have hid : (c * y - y ^ 2) - (c * x - x ^ 2) = (y - x) * (c - (x + y)) := by ring
  linarith

/-- Concrete two-member quadratic-utility non-vacuity witness ($H = 2, K = 1$,
$U_{1,0}(d) = 4 d - d^2$ on $[0, 7/4]$, $U_{2,0}(d) = 3 d - d^2$ on $[0, 11/8]$,
$\pi = (3/2, 1/2, 0)$, non-adopter $g_1 = 0$, solar adopter $g_2 = 5/2$): all standing convexity,
strict monotonicity, differentiability, nonnegativity, admissibility, and interior marginal utility
hypotheses hold simultaneously, both members achieve strictly higher surplus under Dynamic NEM
than under their standalone NEM X benchmarks ($25/16 < 36/16$ and $45/16 < 56/16$), and Dynamic
NEM satisfies both `IsCostCausationCompliant` and `IsUnadjustedCostCausationCompliant`. -/
theorem exists_quadratic_community_strict_gain :
    ∃ (H K : ℕ) (dLo dHi : Fin H → Fin K → ℝ)
      (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ),
      H ≠ 0 ∧ π.IsAdmissible ∧ 0 < π.sellRate ∧ π.fixedCharge = 0 ∧
      (∀ i k, 0 ≤ dLo i k) ∧
      (∀ i k, dLo i k ≤ dHi i k) ∧
      (∀ i, 0 ≤ g i) ∧
      (∀ i k, L i k (dHi i k) ≤ π.sellRate ∧ π.buyRate ≤ L i k (dLo i k)) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k)) ∧
      (∀ i k, StrictMonoOn (U i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) ∧
      (∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i, benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) <
        memberOptimalSurplus dLo dHi U L π g i) ∧
      IsCostCausationCompliant π (π.fixedCharge / H)
        (fun i => memberOptimalSurplus dLo dHi U L π g i)
        (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i))
        (fun i => optimalNetConsumption dLo dHi L π g i)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) ∧
      IsUnadjustedCostCausationCompliant π (π.fixedCharge / H)
        (fun i => memberOptimalSurplus dLo dHi U L π g i)
        (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i))
        (fun i => optimalNetConsumption dLo dHi L π g i)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) := by
  let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
  let dHi : Fin 2 → Fin 1 → ℝ := fun i _ => match i with | 0 => 7 / 4 | 1 => 11 / 8
  let U : Fin 2 → Fin 1 → ℝ → ℝ := fun i _ d =>
    match i with | 0 => 4 * d - d ^ 2 | 1 => 3 * d - d ^ 2
  let L : Fin 2 → Fin 1 → ℝ → ℝ := fun i _ d =>
    match i with | 0 => 4 - 2 * d | 1 => 3 - 2 * d
  let π : NemTariff := { buyRate := 3 / 2, sellRate := 1 / 2, fixedCharge := 0 }
  let g : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => 5 / 2
  have hπ : π.IsAdmissible := by rw [NemTariff.isAdmissible_iff]; dsimp [π]; norm_num
  have hlo : ∀ i k, 0 ≤ dLo i k := fun _ _ => le_rfl
  have hd : ∀ i k, dLo i k ≤ dHi i k := by
    intro i k; fin_cases i <;> fin_cases k <;> dsimp [dLo, dHi] <;> norm_num
  have hg_nonneg : ∀ i, 0 ≤ g i := by
    intro i; fin_cases i <;> dsimp [g] <;> norm_num
  have hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k) := by
    intro i k; fin_cases i <;> fin_cases k
    · exact strictConcaveOn_quadratic 4 _ _
    · exact strictConcaveOn_quadratic 3 _ _
  have hmono : ∀ i k, StrictMonoOn (U i k) (Set.Icc (dLo i k) (dHi i k)) := by
    intro i k; fin_cases i <;> fin_cases k
    · exact strictMonoOn_quad (by dsimp [dHi]; norm_num)
    · exact strictMonoOn_quad (by dsimp [dHi]; norm_num)
  have hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x := by
    intro i k x _; fin_cases i <;> fin_cases k
    · exact hasDerivAt_quadratic 4 x
    · exact hasDerivAt_quadratic 3 x
  have hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k)) := by
    intro i k; fin_cases i <;> fin_cases k
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  refine ⟨2, 1, dLo, dHi, U, L, π, g, by decide, hπ, by dsimp [π]; norm_num, rfl,
    hlo, hd, hg_nonneg, ?_, hU, hmono, hderiv, hL_cont, ?_,
    dynamicNem_cost_causation_conformity (by decide) hπ (by dsimp [π]; norm_num) g
      hd hU hderiv hL_cont,
    dynamicNem_unadjusted_cost_causation_conformity (by decide) hπ (by dsimp [π]; norm_num)
      rfl g hd hU hderiv hL_cont⟩
  · intro i k; fin_cases i <;> fin_cases k
    · constructor <;> dsimp [L, dLo, dHi, π] <;> norm_num
    · constructor <;> dsimp [L, dLo, dHi, π] <;> norm_num
  · have hcl0 : ∀ μ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        clampedDemand (dLo 0 0) (dHi 0 0) (L 0 0) μ = (4 - μ) / 2 := by
      intro μ hμ
      apply clampedDemand_of_eq (strictAntiOn_linear_sub 4 _ _)
      · dsimp [dLo, dHi]; exact ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
      · ring
    have hcl1 : ∀ μ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        clampedDemand (dLo 1 0) (dHi 1 0) (L 1 0) μ = (3 - μ) / 2 := by
      intro μ hμ
      apply clampedDemand_of_eq (strictAntiOn_linear_sub 3 _ _)
      · dsimp [dLo, dHi]; exact ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
      · ring
    have htot_eq : ∀ μ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        totalOptimalDemand dLo dHi L μ = (7 - 2 * μ) / 2 := by
      intro μ hμ
      rw [totalOptimalDemand_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
        memberOptimalDemand_apply, memberOptimalDemand_apply, hcl0 μ hμ, hcl1 μ hμ]
      ring
    have hdH_pos : netConsumingThreshold dLo dHi L π = 2 := by
      rw [netConsumingThreshold_apply, htot_eq (3 / 2) ⟨by norm_num, le_rfl⟩]
      norm_num
    have hdH_neg : netProducingThreshold dLo dHi L π = 3 := by
      rw [netProducingThreshold_apply, htot_eq (1 / 2) ⟨le_rfl, by norm_num⟩]
      norm_num
    have hg_tot : aggGeneration g = 5 / 2 := by
      rw [aggGeneration_apply, Fin.sum_univ_two]; dsimp [g]; norm_num
    have hg_icc : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
        (netProducingThreshold dLo dHi L π) := by
      rw [hg_tot, hdH_pos, hdH_neg]; exact ⟨by norm_num, by norm_num⟩
    have hpiz_mem : netZeroPrice dLo dHi L π (aggGeneration g) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
      netZeroPrice_mem_Icc dLo dHi L hπ.sellRate_le_buyRate (aggGeneration g)
    have hpiz_eq : netZeroPrice dLo dHi L π (aggGeneration g) = 1 := by
      have htot := totalOptimalDemand_netZeroPrice_eq hπ.sellRate_le_buyRate hd hU hderiv hL_cont
        hg_icc
      rw [htot_eq _ hpiz_mem] at htot
      rw [hg_tot] at htot ⊢
      linarith
    intro i; fin_cases i
    · change benchmarkOptimalSurplus 2 (dLo 0) (dHi 0) (U 0) (L 0) π (g 0) <
        memberOptimalSurplus dLo dHi U L π g 0
      have hmc0 : memberConsumption (memberOptimalDemand (dLo 0) (dHi 0) (L 0) π.buyRate) =
          5 / 4 := by
        rw [memberConsumption_fin1, memberOptimalDemand_apply,
          hcl0 (3 / 2) ⟨by norm_num, le_rfl⟩]
        norm_num
      have hbench0 : benchmarkOptimalSurplus 2 (dLo 0) (dHi 0) (U 0) (L 0) π (g 0) = 25 / 16 := by
        have hlt : g 0 < memberConsumption
            (memberOptimalDemand (dLo 0) (dHi 0) (L 0) π.buyRate) := by
          rw [hmc0]; dsimp [g]; norm_num
        rw [benchmarkOptimalSurplus_of_lt_zero 2 (dLo 0) (dHi 0) (U 0) (L 0) rfl hlt,
          memberUtility_fin1, memberOptimalDemand_apply, hcl0 (3 / 2) ⟨by norm_num, le_rfl⟩,
          hmc0]
        dsimp [U, π, g]; norm_num
      have hcomm0 : memberOptimalSurplus dLo dHi U L π g 0 = 36 / 16 := by
        rw [memberOptimalSurplus_of_mem_Icc_zero dLo dHi U L rfl g hg_icc 0,
          optimalNetConsumption_of_mem_Icc dLo dHi L π g hg_icc 0,
          Fin.sum_univ_one, memberUtility_fin1, netZeroMemberDemand_apply,
          memberOptimalDemand_apply, hpiz_eq, hcl0 1 ⟨by norm_num, by norm_num⟩]
        dsimp [U, g]; norm_num
      rw [hbench0, hcomm0]; norm_num
    · change benchmarkOptimalSurplus 2 (dLo 1) (dHi 1) (U 1) (L 1) π (g 1) <
        memberOptimalSurplus dLo dHi U L π g 1
      have hmc1 : memberConsumption (memberOptimalDemand (dLo 1) (dHi 1) (L 1) π.sellRate) =
          5 / 4 := by
        rw [memberConsumption_fin1, memberOptimalDemand_apply,
          hcl1 (1 / 2) ⟨le_rfl, by norm_num⟩]
        norm_num
      have hbench1 : benchmarkOptimalSurplus 2 (dLo 1) (dHi 1) (U 1) (L 1) π (g 1) = 45 / 16 := by
        have hgt : memberConsumption
            (memberOptimalDemand (dLo 1) (dHi 1) (L 1) π.sellRate) < g 1 := by
          rw [hmc1]; dsimp [g]; norm_num
        rw [benchmarkOptimalSurplus_of_gt_zero 2 (dLo 1) (dHi 1) (U 1) (L 1)
          hπ.sellRate_le_buyRate rfl hgt, memberUtility_fin1, memberOptimalDemand_apply,
          hcl1 (1 / 2) ⟨le_rfl, by norm_num⟩, hmc1]
        dsimp [U, π, g]; norm_num
      have hcomm1 : memberOptimalSurplus dLo dHi U L π g 1 = 56 / 16 := by
        rw [memberOptimalSurplus_of_mem_Icc_zero dLo dHi U L rfl g hg_icc 1,
          optimalNetConsumption_of_mem_Icc dLo dHi L π g hg_icc 1,
          Fin.sum_univ_one, memberUtility_fin1, netZeroMemberDemand_apply,
          memberOptimalDemand_apply, hpiz_eq, hcl1 1 ⟨by norm_num, by norm_num⟩]
        dsimp [U, g]; norm_num
      rw [hbench1, hcomm1]; norm_num

open PaperLib

/-- Clamped device demand in terms of an inverse marginal utility function coincides with the
canonical `SeparableTariff.clampBox` projection onto $[\underline{d}_{ik}, \overline{d}_{ik}]$. -/
theorem clampedDemand_eq_clampBox_inv {dLo dHi μ : ℝ} {I : Set ℝ} {U L f : ℝ → ℝ}
    (hd : dLo ≤ dHi) (hsub : Set.Icc dLo dHi ⊆ I) (hU : StrictConcaveOn ℝ I U)
    (hderiv : ∀ x ∈ I, HasDerivAt U (L x) x) (hf : f μ ∈ I ∧ L (f μ) = μ) :
    clampedDemand dLo dHi L μ = SeparableTariff.clampBox dLo dHi (f μ) := by
  rw [clampedDemand_eq_max_min_inv hd hsub hU hderiv hf, SeparableTariff.clampBox_apply, min_comm]

/-- Positive-fixed-charge two-member quadratic-utility non-vacuity witness ($H = 2, K = 1$,
$U_{1,0}(d) = 4 d - d^2$ on $[0, 7/4]$, $U_{2,0}(d) = 3 d - d^2$ on $[0, 11/8]$,
$\pi = (3/2, 1/2, 2)$ with $\pi^0 = 2 > 0$, non-adopter $g_1 = 0$, solar adopter $g_2 = 5/2$):
all standing convexity, strict monotonicity, differentiability, nonnegativity, admissibility, and
interior marginal utility hypotheses hold simultaneously with $\pi^0 > 0$, both members achieve
strictly higher surplus under Dynamic NEM than under their standalone NEM X benchmarks ($9/16 <
20/16$ and $29/16 < 40/16$), centralized and decentralized welfare optimality hold, and Dynamic NEM
satisfies `IsCostCausationCompliant`. -/
theorem exists_quadratic_community_strict_gain_pos_fixedCharge :
    ∃ (H K : ℕ) (dLo dHi : Fin H → Fin K → ℝ)
      (U L : Fin H → Fin K → ℝ → ℝ) (π : NemTariff) (g : Fin H → ℝ),
      H ≠ 0 ∧ π.IsAdmissible ∧ 0 < π.sellRate ∧ 0 < π.fixedCharge ∧
      (∀ i k, 0 ≤ dLo i k) ∧
      (∀ i k, dLo i k ≤ dHi i k) ∧
      (∀ i, 0 ≤ g i) ∧
      (∀ i k, L i k (dHi i k) ≤ π.sellRate ∧ π.buyRate ≤ L i k (dLo i k)) ∧
      (∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k)) ∧
      (∀ i k, StrictMonoOn (U i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x) ∧
      (∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k))) ∧
      (∀ i, benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i) <
        memberOptimalSurplus dLo dHi U L π g i) ∧
      IsCentralizedWelfareOpt π U dLo dHi g
        (optimalConsumption dLo dHi L π (aggGeneration g)) ∧
      IsCostCausationCompliant π (π.fixedCharge / H)
        (fun i => memberOptimalSurplus dLo dHi U L π g i)
        (fun i => benchmarkOptimalSurplus H (dLo i) (dHi i) (U i) (L i) π (g i))
        (fun i => optimalNetConsumption dLo dHi L π g i)
        (fun i => dynamicNemPayment dLo dHi L π (aggGeneration g)
          (optimalNetConsumption dLo dHi L π g i)) := by
  let dLo : Fin 2 → Fin 1 → ℝ := fun _ _ => 0
  let dHi : Fin 2 → Fin 1 → ℝ := fun i _ => match i with | 0 => 7 / 4 | 1 => 11 / 8
  let U : Fin 2 → Fin 1 → ℝ → ℝ := fun i _ d =>
    match i with | 0 => 4 * d - d ^ 2 | 1 => 3 * d - d ^ 2
  let L : Fin 2 → Fin 1 → ℝ → ℝ := fun i _ d =>
    match i with | 0 => 4 - 2 * d | 1 => 3 - 2 * d
  let π : NemTariff := { buyRate := 3 / 2, sellRate := 1 / 2, fixedCharge := 2 }
  let g : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => 5 / 2
  have hπ : π.IsAdmissible := by rw [NemTariff.isAdmissible_iff]; dsimp [π]; norm_num
  have hlo : ∀ i k, 0 ≤ dLo i k := fun _ _ => le_rfl
  have hd : ∀ i k, dLo i k ≤ dHi i k := by
    intro i k; fin_cases i <;> fin_cases k <;> dsimp [dLo, dHi] <;> norm_num
  have hg_nonneg : ∀ i, 0 ≤ g i := by
    intro i; fin_cases i <;> dsimp [g] <;> norm_num
  have hU : ∀ i k, StrictConcaveOn ℝ (Set.Icc (dLo i k) (dHi i k)) (U i k) := by
    intro i k; fin_cases i <;> fin_cases k
    · exact strictConcaveOn_quadratic 4 _ _
    · exact strictConcaveOn_quadratic 3 _ _
  have hmono : ∀ i k, StrictMonoOn (U i k) (Set.Icc (dLo i k) (dHi i k)) := by
    intro i k; fin_cases i <;> fin_cases k
    · exact strictMonoOn_quad (by dsimp [dHi]; norm_num)
    · exact strictMonoOn_quad (by dsimp [dHi]; norm_num)
  have hderiv : ∀ i k, ∀ x ∈ Set.Icc (dLo i k) (dHi i k), HasDerivAt (U i k) (L i k x) x := by
    intro i k x _; fin_cases i <;> fin_cases k
    · exact hasDerivAt_quadratic 4 x
    · exact hasDerivAt_quadratic 3 x
  have hL_cont : ∀ i k, ContinuousOn (L i k) (Set.Icc (dLo i k) (dHi i k)) := by
    intro i k; fin_cases i <;> fin_cases k
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  refine ⟨2, 1, dLo, dHi, U, L, π, g, by decide, hπ, by dsimp [π]; norm_num,
    by dsimp [π]; norm_num, hlo, hd, hg_nonneg, ?_, hU, hmono, hderiv, hL_cont, ?_,
    centralized_welfare_maximization hπ g hd hU hderiv hL_cont,
    dynamicNem_cost_causation_conformity (by decide) hπ (by dsimp [π]; norm_num) g
      hd hU hderiv hL_cont⟩
  · intro i k; fin_cases i <;> fin_cases k
    · constructor <;> dsimp [L, dLo, dHi, π] <;> norm_num
    · constructor <;> dsimp [L, dLo, dHi, π] <;> norm_num
  · have hcl0 : ∀ μ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        clampedDemand (dLo 0 0) (dHi 0 0) (L 0 0) μ = (4 - μ) / 2 := by
      intro μ hμ
      apply clampedDemand_of_eq (strictAntiOn_linear_sub 4 _ _)
      · dsimp [dLo, dHi]; exact ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
      · ring
    have hcl1 : ∀ μ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        clampedDemand (dLo 1 0) (dHi 1 0) (L 1 0) μ = (3 - μ) / 2 := by
      intro μ hμ
      apply clampedDemand_of_eq (strictAntiOn_linear_sub 3 _ _)
      · dsimp [dLo, dHi]; exact ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
      · ring
    have htot_eq : ∀ μ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        totalOptimalDemand dLo dHi L μ = (7 - 2 * μ) / 2 := by
      intro μ hμ
      rw [totalOptimalDemand_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
        memberOptimalDemand_apply, memberOptimalDemand_apply, hcl0 μ hμ, hcl1 μ hμ]
      ring
    have hdH_pos : netConsumingThreshold dLo dHi L π = 2 := by
      rw [netConsumingThreshold_apply, htot_eq (3 / 2) ⟨by norm_num, le_rfl⟩]; norm_num
    have hdH_neg : netProducingThreshold dLo dHi L π = 3 := by
      rw [netProducingThreshold_apply, htot_eq (1 / 2) ⟨le_rfl, by norm_num⟩]; norm_num
    have hg_tot : aggGeneration g = 5 / 2 := by
      rw [aggGeneration_apply, Fin.sum_univ_two]; dsimp [g]; norm_num
    have hg_icc : aggGeneration g ∈ Set.Icc (netConsumingThreshold dLo dHi L π)
        (netProducingThreshold dLo dHi L π) := by
      rw [hg_tot, hdH_pos, hdH_neg]; exact ⟨by norm_num, by norm_num⟩
    have hpiz_mem : netZeroPrice dLo dHi L π (aggGeneration g) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
      netZeroPrice_mem_Icc dLo dHi L hπ.sellRate_le_buyRate (aggGeneration g)
    have hpiz_eq : netZeroPrice dLo dHi L π (aggGeneration g) = 1 := by
      have htot := totalOptimalDemand_netZeroPrice_eq hπ.sellRate_le_buyRate hd hU hderiv hL_cont
        hg_icc
      rw [htot_eq _ hpiz_mem] at htot
      rw [hg_tot] at htot ⊢
      linarith
    intro i; fin_cases i
    · change benchmarkOptimalSurplus 2 (dLo 0) (dHi 0) (U 0) (L 0) π (g 0) <
        memberOptimalSurplus dLo dHi U L π g 0
      have hmc0 : memberConsumption (memberOptimalDemand (dLo 0) (dHi 0) (L 0) π.buyRate) =
          5 / 4 := by
        rw [memberConsumption_fin1, memberOptimalDemand_apply,
          hcl0 (3 / 2) ⟨by norm_num, le_rfl⟩]
        norm_num
      have hbench0 : benchmarkOptimalSurplus 2 (dLo 0) (dHi 0) (U 0) (L 0) π (g 0) = 9 / 16 := by
        have hlt : g 0 < memberConsumption
            (memberOptimalDemand (dLo 0) (dHi 0) (L 0) π.buyRate) := by
          rw [hmc0]; dsimp [g]; norm_num
        rw [benchmarkOptimalSurplus_of_lt 2 (dLo 0) (dHi 0) (U 0) (L 0) π hlt,
          memberUtility_fin1, memberOptimalDemand_apply, hcl0 (3 / 2) ⟨by norm_num, le_rfl⟩,
          hmc0]
        dsimp [U, π, g]; norm_num
      have hcomm0 : memberOptimalSurplus dLo dHi U L π g 0 = 20 / 16 := by
        rw [memberOptimalSurplus_of_mem_Icc dLo dHi U L π g hg_icc 0,
          optimalNetConsumption_of_mem_Icc dLo dHi L π g hg_icc 0,
          Fin.sum_univ_one, memberUtility_fin1, netZeroMemberDemand_apply,
          memberOptimalDemand_apply, hpiz_eq, hcl0 1 ⟨by norm_num, by norm_num⟩]
        dsimp [U, π, g]; norm_num
      rw [hbench0, hcomm0]; norm_num
    · change benchmarkOptimalSurplus 2 (dLo 1) (dHi 1) (U 1) (L 1) π (g 1) <
        memberOptimalSurplus dLo dHi U L π g 1
      have hmc1 : memberConsumption (memberOptimalDemand (dLo 1) (dHi 1) (L 1) π.sellRate) =
          5 / 4 := by
        rw [memberConsumption_fin1, memberOptimalDemand_apply,
          hcl1 (1 / 2) ⟨le_rfl, by norm_num⟩]
        norm_num
      have hbench1 : benchmarkOptimalSurplus 2 (dLo 1) (dHi 1) (U 1) (L 1) π (g 1) = 29 / 16 := by
        have hgt : memberConsumption
            (memberOptimalDemand (dLo 1) (dHi 1) (L 1) π.sellRate) < g 1 := by
          rw [hmc1]; dsimp [g]; norm_num
        rw [benchmarkOptimalSurplus_of_gt 2 (dLo 1) (dHi 1) (U 1) (L 1)
          hπ.sellRate_le_buyRate hgt, memberUtility_fin1, memberOptimalDemand_apply,
          hcl1 (1 / 2) ⟨le_rfl, by norm_num⟩, hmc1]
        dsimp [U, π, g]; norm_num
      have hcomm1 : memberOptimalSurplus dLo dHi U L π g 1 = 40 / 16 := by
        rw [memberOptimalSurplus_of_mem_Icc dLo dHi U L π g hg_icc 1,
          optimalNetConsumption_of_mem_Icc dLo dHi L π g hg_icc 1,
          Fin.sum_univ_one, memberUtility_fin1, netZeroMemberDemand_apply,
          memberOptimalDemand_apply, hpiz_eq, hcl1 1 ⟨by norm_num, by norm_num⟩]
        dsimp [U, π, g]; norm_num
      rw [hbench1, hcomm1]; norm_num

end Papers.arxiv_2211_09360

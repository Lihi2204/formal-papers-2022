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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions

/-!
# Energy Community Formulation, NEM X Tariffs, and Cost-Causation Axioms

Formalization of the energy community resource model, Net Energy Metering (NEM X) utility tariffs,
Dynamic NEM pricing policies, community surplus and social welfare optimization programs, and the
six cost-causation axioms from Ahmed S. Alahmed and Lang Tong, *Achieving Social Optimality for
Energy Communities via Dynamic NEM Pricing* (`arXiv:2211.09360v1`).

## Main declarations

- **Tariffs and pricing policies**: `NemTariff`, `NemTariff.IsAdmissible`, `DynamicNemPolicy`,
  `DynamicNemPolicy.IsAdmissible`, `DynamicNemPolicy.ofRates`,
  `DynamicNemPolicy.isAdmissible_ofRates`.
- **Community resources and feasible sets**: `memberConsumption`, `aggConsumption`,
  `aggGeneration`, `netConsumption`, `aggNetConsumption`, `aggNetConsumption_eq_sub`,
  `memberFeasibleSet`, `convex_memberFeasibleSet`, `isCompact_memberFeasibleSet`,
  `nonempty_memberFeasibleSet_iff`, `communityFeasibleSet`, `convex_communityFeasibleSet`,
  `isCompact_communityFeasibleSet`, `nonempty_communityFeasibleSet_iff`.
- **NEM X charges, payments, surplus, and welfare**: `posPart`, `negPart`, `posPart_add_negPart`,
  `nemCharge`, `nemCharge_eq_max`, `mul_le_nemCharge`, `convexOn_nemCharge`,
  `communityPayment`, `benchmarkPayment`, `linearPolicyPayment`,
  `linearPolicyPayment_le_benchmarkPayment`, `sum_linearPolicyPayment`, `memberUtility`,
  `memberSurplus`, `benchmarkSurplus`, `communityWelfare`, `IsProfitNeutral`,
  `communityWelfare_of_isProfitNeutral`, `IsCentralizedWelfareOpt`,
  `isCentralizedWelfareOpt_iff_welfare_isMaxOn`, `IsIndividualSurplusOpt`,
  `IsBenchmarkSurplusOpt`, `isBenchmarkSurplusOpt_iff_isIndividualSurplusOpt`.
- **Cost-causation axioms and compliance**: `operatorProfit`, `CausesCost`, `MitigatesCost`,
  `adjustedPayment`, `IsIndividuallyRational`, `IsProfitNeutralRule`,
  `isProfitNeutralRule_iff_isProfitNeutral`, `IsEquitableRule`, `IsMonotonicRule`,
  `IsAdjustedMonotonicRule`, `isAdjustedMonotonicRule_zero_iff`, `IsCostCausingPenaltyRule`,
  `IsWeakCostCausingPenaltyRule`, `IsCostMitigatingRewardRule`,
  `IsWeakCostMitigatingRewardRule`, `IsCostCausationCompliant`,
  `IsWeakCostCausationCompliant`, `IsUnadjustedCostCausationCompliant`,
  `IsCostCausationCompliant.toWeak`, `isCostCausationCompliant_zero_iff`.

## Source correspondence

Anchored to `formulation_v3.tex` (Section II) and
`Appendix_Axioms_v3.tex` (Appendix A) in `arXiv:2211.09360v1`:

- Section II-A: `memberFeasibleSet`,
  `communityFeasibleSet`, `memberConsumption`, `aggConsumption`, `aggGeneration`,
  `netConsumption`, `aggNetConsumption`, `aggNetConsumption_eq_sub`.
- Section II-B: `NemTariff`,
  `NemTariff.IsAdmissible`, `posPart`, `negPart`, `nemCharge`, `communityPayment`,
  `benchmarkPayment`.
- Section II-C: `IsCostCausationCompliant`,
  `IsWeakCostCausationCompliant`, `IsUnadjustedCostCausationCompliant`.
- Section II-D:
  `memberUtility`, `memberSurplus`, `benchmarkSurplus`, `communityWelfare`, `IsProfitNeutral`,
  `communityWelfare_of_isProfitNeutral`, `IsCentralizedWelfareOpt`, `IsIndividualSurplusOpt`,
  `IsBenchmarkSurplusOpt`.
- Section III-A: `DynamicNemPolicy`,
  `DynamicNemPolicy.IsAdmissible`, `DynamicNemPolicy.ofRates`, `linearPolicyPayment`.
- Appendix A (`\label{ax:rationality}`–`\label{ax:monotonicity}`, Axioms 5–6):
  `IsIndividuallyRational`, `operatorProfit`, `IsProfitNeutralRule`, `IsEquitableRule`,
  `IsMonotonicRule`, `IsAdjustedMonotonicRule`, `CausesCost`, `MitigatesCost`,
  `adjustedPayment`, `IsCostCausingPenaltyRule`, `IsWeakCostCausingPenaltyRule`,
  `IsCostMitigatingRewardRule`, `IsWeakCostMitigatingRewardRule`.

## Formalization Notes

Two statement discrepancies appear in Appendix A (`Appendix_Axioms_v3.tex`) and the corresponding
proof steps in Appendix B (`AppendixProofs_v3.tex`) of `arXiv:2211.09360v1`:

1. **Unadjusted payment monotonicity under positive fixed charges** (`\label{ax:monotonicity}`,
   `Appendix_Axioms_v3.tex` line 21; `AppendixProofs_v3.tex` line 189): Axiom 4 is stated for
   unadjusted member payments $|P_i^{\pi_c}| \ge |P_j^{\pi_c}|$ when $|z_i| \ge |z_j|$ and
   $z_i z_j \ge 0$, whereas Axioms 5 and 6 use fixed-charge-adjusted payments
   $\tilde{P}_i^{\pi_c} = P_i^{\pi_c} - \pi^0 / H$. When $\pi^0 > 0$, net-producing members
   ($z_i \le z_j < 0$) can have $P_i^{\pi_c} = 0$ and $P_j^{\pi_c} > 0$, violating
   $|P_i^{\pi_c}| \ge |P_j^{\pi_c}|$. Monotonicity holds when $\pi^0 = 0$ or when stated in terms
   of fixed-charge-adjusted payments (`IsAdjustedMonotonicRule`).
2. **Strict inequalities in Axioms 5 and 6 under zero export rate** (`Appendix_Axioms_v3.tex`
   lines 27–28; `AppendixProofs_v3.tex` lines 190–191): Axioms 5 and 6 require strict inequalities
   $\tilde{P}_i^{\pi_c} > 0$ for $z_i > 0$ and $\tilde{P}_i^{\pi_c} < 0$ for $z_i < 0$. Because
   $\pi^- \in \mathbb{R}_+$ allows $\pi^- = 0$, in the net-producing zone $g_{\mathcal{H}} >
   d_{\mathcal{H}}^-$ the Dynamic NEM volumetric rate equals $\pi^- = 0$, giving
   $\tilde{P}_i^{\pi_c} = 0$. The weak inequalities (`IsWeakCostCausingPenaltyRule` and
   `IsWeakCostMitigatingRewardRule`) hold for all $\pi^- \ge 0$, and the strict inequalities hold
   whenever $\pi^- > 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_09360

open PaperLib

/-! ### Tariffs and Dynamic NEM Policies -/

/-- A utility Net Energy Metering (NEM X) tariff parameterized by volumetric retail (buy) rate,
volumetric export (sell) rate, and fixed charge per billing period. -/
@[ext] structure NemTariff where
  /-- Volumetric retail (buy) rate $\pi^+$ charged for net imports. -/
  buyRate : ℝ
  /-- Volumetric export (sell) rate $\pi^-$ credited for net exports. -/
  sellRate : ℝ
  /-- Fixed charge $\pi^0$ levied per billing period. -/
  fixedCharge : ℝ

/-- Admissibility condition on a utility NEM X tariff: $0 \le \pi^- \le \pi^+$ and
$0 \le \pi^0$. -/
def NemTariff.IsAdmissible (π : NemTariff) : Prop :=
  0 ≤ π.sellRate ∧ π.sellRate ≤ π.buyRate ∧ 0 ≤ π.fixedCharge

/-- Unfolding lemma for `NemTariff.IsAdmissible`. -/
theorem NemTariff.isAdmissible_def (π : NemTariff) :
    π.IsAdmissible ↔ 0 ≤ π.sellRate ∧ π.sellRate ≤ π.buyRate ∧ 0 ≤ π.fixedCharge :=
  Iff.rfl

/-- Simplification lemma for `NemTariff.IsAdmissible`. -/
@[simp, grind =] theorem NemTariff.isAdmissible_iff (π : NemTariff) :
    π.IsAdmissible ↔ 0 ≤ π.sellRate ∧ π.sellRate ≤ π.buyRate ∧ 0 ≤ π.fixedCharge :=
  Iff.rfl

/-- An admissible NEM X tariff has a nonnegative export (sell) rate. -/
theorem NemTariff.IsAdmissible.sellRate_nonneg {π : NemTariff} (hπ : π.IsAdmissible) :
    0 ≤ π.sellRate :=
  hπ.1

/-- An admissible NEM X tariff has export rate at most retail rate. -/
theorem NemTariff.IsAdmissible.sellRate_le_buyRate {π : NemTariff} (hπ : π.IsAdmissible) :
    π.sellRate ≤ π.buyRate :=
  hπ.2.1

/-- An admissible NEM X tariff has a nonnegative fixed charge. -/
theorem NemTariff.IsAdmissible.fixedCharge_nonneg {π : NemTariff} (hπ : π.IsAdmissible) :
    0 ≤ π.fixedCharge :=
  hπ.2.2

/-- An admissible NEM X tariff has a nonnegative retail (buy) rate. -/
theorem NemTariff.IsAdmissible.buyRate_nonneg {π : NemTariff} (hπ : π.IsAdmissible) :
    0 ≤ π.buyRate :=
  hπ.1.trans hπ.2.1

/-- A Dynamic NEM community pricing policy parameterized by the three zone volumetric rates
$(\pi^+, \pi^z, \pi^-)$ and the per-member fixed charge share $\pi^0_c$. -/
@[ext] structure DynamicNemPolicy where
  /-- Volumetric rate $\pi^+$ in the community net-consumption zone. -/
  buyRate : ℝ
  /-- Volumetric rate $\pi^z$ in the community net-zero zone. -/
  netZeroRate : ℝ
  /-- Volumetric rate $\pi^-$ in the community net-production zone. -/
  sellRate : ℝ
  /-- Uniform per-member fixed charge share $\pi^0_c$. -/
  memberFixedCharge : ℝ

/-- Admissibility condition on a Dynamic NEM policy: $0 \le \pi^- \le \pi^z \le \pi^+$ and
$0 \le \pi^0_c$. -/
def DynamicNemPolicy.IsAdmissible (πc : DynamicNemPolicy) : Prop :=
  0 ≤ πc.sellRate ∧ πc.sellRate ≤ πc.netZeroRate ∧ πc.netZeroRate ≤ πc.buyRate ∧
    0 ≤ πc.memberFixedCharge

/-- Unfolding lemma for `DynamicNemPolicy.IsAdmissible`. -/
theorem DynamicNemPolicy.isAdmissible_def (πc : DynamicNemPolicy) :
    πc.IsAdmissible ↔
      0 ≤ πc.sellRate ∧ πc.sellRate ≤ πc.netZeroRate ∧ πc.netZeroRate ≤ πc.buyRate ∧
        0 ≤ πc.memberFixedCharge :=
  Iff.rfl

/-- Simplification lemma for `DynamicNemPolicy.IsAdmissible`. -/
@[simp, grind =] theorem DynamicNemPolicy.isAdmissible_iff (πc : DynamicNemPolicy) :
    πc.IsAdmissible ↔
      0 ≤ πc.sellRate ∧ πc.sellRate ≤ πc.netZeroRate ∧ πc.netZeroRate ≤ πc.buyRate ∧
        0 ≤ πc.memberFixedCharge :=
  Iff.rfl

/-- An admissible Dynamic NEM policy has a nonnegative export rate. -/
theorem DynamicNemPolicy.IsAdmissible.sellRate_nonneg {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : 0 ≤ πc.sellRate :=
  hπc.1

/-- An admissible Dynamic NEM policy satisfies $\pi^- \le \pi^z$. -/
theorem DynamicNemPolicy.IsAdmissible.sellRate_le_netZeroRate {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : πc.sellRate ≤ πc.netZeroRate :=
  hπc.2.1

/-- An admissible Dynamic NEM policy satisfies $\pi^z \le \pi^+$. -/
theorem DynamicNemPolicy.IsAdmissible.netZeroRate_le_buyRate {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : πc.netZeroRate ≤ πc.buyRate :=
  hπc.2.2.1

/-- An admissible Dynamic NEM policy has a nonnegative per-member fixed charge. -/
theorem DynamicNemPolicy.IsAdmissible.memberFixedCharge_nonneg {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : 0 ≤ πc.memberFixedCharge :=
  hπc.2.2.2

/-- An admissible Dynamic NEM policy satisfies $\pi^- \le \pi^+$. -/
theorem DynamicNemPolicy.IsAdmissible.sellRate_le_buyRate {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : πc.sellRate ≤ πc.buyRate :=
  hπc.2.1.trans hπc.2.2.1

/-- An admissible Dynamic NEM policy has a nonnegative net-zero zone rate. -/
theorem DynamicNemPolicy.IsAdmissible.netZeroRate_nonneg {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : 0 ≤ πc.netZeroRate :=
  hπc.1.trans hπc.2.1

/-- An admissible Dynamic NEM policy has a nonnegative retail rate. -/
theorem DynamicNemPolicy.IsAdmissible.buyRate_nonneg {πc : DynamicNemPolicy}
    (hπc : πc.IsAdmissible) : 0 ≤ πc.buyRate :=
  hπc.1.trans (hπc.2.1.trans hπc.2.2.1)

/-- Constructs a `DynamicNemPolicy` from a utility `NemTariff`, community size `H`, and net-zero
zone volumetric rate `rate`, allocating the fixed charge uniformly as $\pi^0 / H$. -/
def DynamicNemPolicy.ofRates (π : NemTariff) (H : ℕ) (rate : ℝ) : DynamicNemPolicy where
  buyRate := π.buyRate
  netZeroRate := rate
  sellRate := π.sellRate
  memberFixedCharge := π.fixedCharge / H

/-- Unfolding lemma for `DynamicNemPolicy.ofRates`. -/
theorem DynamicNemPolicy.ofRates_def (π : NemTariff) (H : ℕ) (rate : ℝ) :
    DynamicNemPolicy.ofRates π H rate = ⟨π.buyRate, rate, π.sellRate, π.fixedCharge / H⟩ :=
  rfl

/-- Retail rate projection of `DynamicNemPolicy.ofRates`. -/
@[simp, grind =] theorem DynamicNemPolicy.ofRates_buyRate (π : NemTariff) (H : ℕ) (rate : ℝ) :
    (DynamicNemPolicy.ofRates π H rate).buyRate = π.buyRate :=
  rfl

/-- Net-zero zone rate projection of `DynamicNemPolicy.ofRates`. -/
@[simp, grind =] theorem DynamicNemPolicy.ofRates_netZeroRate (π : NemTariff) (H : ℕ) (rate : ℝ) :
    (DynamicNemPolicy.ofRates π H rate).netZeroRate = rate :=
  rfl

/-- Export rate projection of `DynamicNemPolicy.ofRates`. -/
@[simp, grind =] theorem DynamicNemPolicy.ofRates_sellRate (π : NemTariff) (H : ℕ) (rate : ℝ) :
    (DynamicNemPolicy.ofRates π H rate).sellRate = π.sellRate :=
  rfl

/-- Per-member fixed charge projection of `DynamicNemPolicy.ofRates`. -/
@[simp, grind =] theorem DynamicNemPolicy.ofRates_memberFixedCharge (π : NemTariff) (H : ℕ)
    (rate : ℝ) : (DynamicNemPolicy.ofRates π H rate).memberFixedCharge = π.fixedCharge / H :=
  rfl

/-- `DynamicNemPolicy.ofRates` produces an admissible policy whenever `π` is admissible and `rate`
lies in $[\pi^-, \pi^+]$. -/
theorem DynamicNemPolicy.isAdmissible_ofRates {π : NemTariff} (hπ : π.IsAdmissible) (H : ℕ)
    {rate : ℝ} (hlo : π.sellRate ≤ rate) (hhi : rate ≤ π.buyRate) :
    (DynamicNemPolicy.ofRates π H rate).IsAdmissible :=
  ⟨hπ.sellRate_nonneg, hlo, hhi, div_nonneg hπ.fixedCharge_nonneg (Nat.cast_nonneg H)⟩

/-! ### Community Resources and Feasible Consumption Sets -/

/-- Total energy consumption $\mathbf{1}^\top \boldsymbol{d}_i = \sum_{k=1}^K d_{ik}$ of a single
member across $K$ controllable devices. -/
def memberConsumption {K : ℕ} (d : Fin K → ℝ) : ℝ :=
  ∑ k, d k

/-- Unfolding lemma for `memberConsumption`. -/
theorem memberConsumption_def {K : ℕ} (d : Fin K → ℝ) :
    memberConsumption d = ∑ k, d k :=
  rfl

/-- Simplification lemma for `memberConsumption`. -/
@[simp, grind =] theorem memberConsumption_apply {K : ℕ} (d : Fin K → ℝ) :
    memberConsumption d = ∑ k, d k :=
  rfl

/-- Aggregate community energy consumption $d_{\mathcal{H}} = \sum_{i=1}^H \mathbf{1}^\top
\boldsymbol{d}_i$. -/
def aggConsumption {H K : ℕ} (d : Fin H → Fin K → ℝ) : ℝ :=
  ∑ i, memberConsumption (d i)

/-- Unfolding lemma for `aggConsumption`. -/
theorem aggConsumption_def {H K : ℕ} (d : Fin H → Fin K → ℝ) :
    aggConsumption d = ∑ i, memberConsumption (d i) :=
  rfl

/-- Simplification lemma for `aggConsumption`. -/
@[simp, grind =] theorem aggConsumption_apply {H K : ℕ} (d : Fin H → Fin K → ℝ) :
    aggConsumption d = ∑ i, memberConsumption (d i) :=
  rfl

/-- Aggregate community gross renewable generation $g_{\mathcal{H}} = \sum_{i=1}^H g_i$. -/
def aggGeneration {H : ℕ} (g : Fin H → ℝ) : ℝ :=
  ∑ i, g i

/-- Unfolding lemma for `aggGeneration`. -/
theorem aggGeneration_def {H : ℕ} (g : Fin H → ℝ) :
    aggGeneration g = ∑ i, g i :=
  rfl

/-- Simplification lemma for `aggGeneration`. -/
@[simp, grind =] theorem aggGeneration_apply {H : ℕ} (g : Fin H → ℝ) :
    aggGeneration g = ∑ i, g i :=
  rfl

/-- Member net consumption $z_i = \mathbf{1}^\top \boldsymbol{d}_i - g_i$. -/
def netConsumption {K : ℕ} (d : Fin K → ℝ) (g_i : ℝ) : ℝ :=
  memberConsumption d - g_i

/-- Unfolding lemma for `netConsumption`. -/
theorem netConsumption_def {K : ℕ} (d : Fin K → ℝ) (g_i : ℝ) :
    netConsumption d g_i = memberConsumption d - g_i :=
  rfl

/-- Simplification lemma for `netConsumption`. -/
@[simp, grind =] theorem netConsumption_apply {K : ℕ} (d : Fin K → ℝ) (g_i : ℝ) :
    netConsumption d g_i = memberConsumption d - g_i :=
  rfl

/-- Aggregate community net consumption $z_{\mathcal{H}} = \sum_{i=1}^H z_i$. -/
def aggNetConsumption {H K : ℕ} (d : Fin H → Fin K → ℝ) (g : Fin H → ℝ) : ℝ :=
  ∑ i, netConsumption (d i) (g i)

/-- Unfolding lemma for `aggNetConsumption`. -/
theorem aggNetConsumption_def {H K : ℕ} (d : Fin H → Fin K → ℝ) (g : Fin H → ℝ) :
    aggNetConsumption d g = ∑ i, netConsumption (d i) (g i) :=
  rfl

/-- Simplification lemma for `aggNetConsumption`. -/
@[simp, grind =] theorem aggNetConsumption_apply {H K : ℕ} (d : Fin H → Fin K → ℝ) (g : Fin H → ℝ) :
    aggNetConsumption d g = ∑ i, netConsumption (d i) (g i) :=
  rfl

/-- Aggregate net consumption equals aggregate consumption minus aggregate generation. -/
theorem aggNetConsumption_eq_sub {H K : ℕ} (d : Fin H → Fin K → ℝ) (g : Fin H → ℝ) :
    aggNetConsumption d g = aggConsumption d - aggGeneration g := by
  simp only [aggNetConsumption_apply, netConsumption_apply, aggConsumption_apply,
    aggGeneration_apply, Finset.sum_sub_distrib]

/-- Box-constrained feasible consumption set
$\mathcal{D}_i = \{\boldsymbol{d}_i : \underline{\boldsymbol{d}}_i \preceq \boldsymbol{d}_i
\preceq \overline{\boldsymbol{d}}_i\}$ of a single community member. -/
def memberFeasibleSet {K : ℕ} (dLo dHi : Fin K → ℝ) : Set (Fin K → ℝ) :=
  {d | ∀ k, dLo k ≤ d k ∧ d k ≤ dHi k}

/-- Unfolding lemma for `memberFeasibleSet`. -/
theorem memberFeasibleSet_def {K : ℕ} (dLo dHi : Fin K → ℝ) :
    memberFeasibleSet dLo dHi = {d | ∀ k, dLo k ≤ d k ∧ d k ≤ dHi k} :=
  rfl

/-- Membership characterization for `memberFeasibleSet`. -/
@[simp, grind =] theorem mem_memberFeasibleSet_iff {K : ℕ} {dLo dHi d : Fin K → ℝ} :
    d ∈ memberFeasibleSet dLo dHi ↔ ∀ k, dLo k ≤ d k ∧ d k ≤ dHi k :=
  Iff.rfl

/-- The member feasible consumption set is convex. -/
theorem convex_memberFeasibleSet {K : ℕ} (dLo dHi : Fin K → ℝ) :
    Convex ℝ (memberFeasibleSet dLo dHi) := by
  intro x hx y hy a b ha hb hab k
  simp only [mem_memberFeasibleSet_iff] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlo : a * dLo k + b * dLo k = dLo k := by rw [← add_mul, hab, one_mul]
  have hhi : a * dHi k + b * dHi k = dHi k := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hx k).1, (hy k).1], by nlinarith [(hx k).2, (hy k).2]⟩

/-- The member feasible consumption set is compact in the product topology on `Fin K → ℝ`. -/
theorem isCompact_memberFeasibleSet {K : ℕ} (dLo dHi : Fin K → ℝ) :
    IsCompact (memberFeasibleSet dLo dHi) := by
  have heq : memberFeasibleSet dLo dHi = Set.univ.pi fun k => Set.Icc (dLo k) (dHi k) := by
    ext d
    simp only [mem_memberFeasibleSet_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The member feasible consumption set is nonempty if and only if $\underline{d}_{ik} \le
\overline{d}_{ik}$ for all $k$. -/
theorem nonempty_memberFeasibleSet_iff {K : ℕ} (dLo dHi : Fin K → ℝ) :
    (memberFeasibleSet dLo dHi).Nonempty ↔ ∀ k, dLo k ≤ dHi k := by
  constructor
  · rintro ⟨d, hd⟩ k
    exact (hd k).1.trans (hd k).2
  · intro h
    exact ⟨dLo, fun k => ⟨le_rfl, h k⟩⟩

/-- Joint feasible consumption set $\prod_{i=1}^H \mathcal{D}_i$ across all community members. -/
def communityFeasibleSet {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) : Set (Fin H → Fin K → ℝ) :=
  {d | ∀ i, d i ∈ memberFeasibleSet (dLo i) (dHi i)}

/-- Unfolding lemma for `communityFeasibleSet`. -/
theorem communityFeasibleSet_def {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) :
    communityFeasibleSet dLo dHi = {d | ∀ i, d i ∈ memberFeasibleSet (dLo i) (dHi i)} :=
  rfl

/-- Membership characterization for `communityFeasibleSet`. -/
@[simp, grind =] theorem mem_communityFeasibleSet_iff {H K : ℕ} {dLo dHi d : Fin H → Fin K → ℝ} :
    d ∈ communityFeasibleSet dLo dHi ↔ ∀ i, d i ∈ memberFeasibleSet (dLo i) (dHi i) :=
  Iff.rfl

/-- The joint community feasible consumption set is convex. -/
theorem convex_communityFeasibleSet {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) :
    Convex ℝ (communityFeasibleSet dLo dHi) := by
  intro x hx y hy a b ha hb hab i
  exact convex_memberFeasibleSet (dLo i) (dHi i) (hx i) (hy i) ha hb hab

/-- The joint community feasible consumption set is compact in the product topology. -/
theorem isCompact_communityFeasibleSet {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) :
    IsCompact (communityFeasibleSet dLo dHi) := by
  have heq : communityFeasibleSet dLo dHi =
      Set.univ.pi fun i => memberFeasibleSet (dLo i) (dHi i) := by
    ext d
    simp [communityFeasibleSet]
  rw [heq]
  exact isCompact_univ_pi fun i => isCompact_memberFeasibleSet (dLo i) (dHi i)

/-- The joint community feasible consumption set is nonempty if and only if
$\underline{d}_{ik} \le \overline{d}_{ik}$ for all $i, k$. -/
theorem nonempty_communityFeasibleSet_iff {H K : ℕ} (dLo dHi : Fin H → Fin K → ℝ) :
    (communityFeasibleSet dLo dHi).Nonempty ↔ ∀ i k, dLo i k ≤ dHi i k := by
  constructor
  · rintro ⟨d, hd⟩ i k
    exact ((hd i) k).1.trans ((hd i) k).2
  · intro h
    exact ⟨dLo, fun i k => ⟨le_rfl, h i k⟩⟩

/-! ### NEM X Charges, Linear Policy Payments, Surplus, and Welfare -/

/-- Positive part $[x]^+ = \max\{0, x\}$ of a real number. -/
def posPart (x : ℝ) : ℝ :=
  max 0 x

/-- Unfolding lemma for `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max 0 x :=
  rfl

/-- Simplification lemma for `posPart`. -/
@[simp, grind =] theorem posPart_apply (x : ℝ) : posPart x = max 0 x :=
  rfl

/-- The positive part is always nonnegative. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_left 0 x

/-- For nonnegative $x$, $[x]^+ = x$. -/
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_right hx

/-- For nonpositive $x$, $[x]^+ = 0$. -/
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_left hx

/-- Positive part at zero is zero. -/
theorem posPart_zero : posPart 0 = 0 :=
  max_self 0

/-- Negative part $[x]^- = \min\{0, x\}$ of a real number (nonpositive convention). -/
def negPart (x : ℝ) : ℝ :=
  min 0 x

/-- Unfolding lemma for `negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = min 0 x :=
  rfl

/-- Simplification lemma for `negPart`. -/
@[simp, grind =] theorem negPart_apply (x : ℝ) : negPart x = min 0 x :=
  rfl

/-- The negative part is always nonpositive. -/
theorem negPart_nonpos (x : ℝ) : negPart x ≤ 0 :=
  min_le_left 0 x

/-- For nonnegative $x$, $[x]^- = 0$. -/
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 :=
  min_eq_left hx

/-- For nonpositive $x$, $[x]^- = x$. -/
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = x :=
  min_eq_right hx

/-- Negative part at zero is zero. -/
theorem negPart_zero : negPart 0 = 0 :=
  min_self 0

/-- Decomposition $x = [x]^+ + [x]^-$. -/
theorem posPart_add_negPart (x : ℝ) : posPart x + negPart x = x := by
  rcases le_total 0 x with hx | hx
  · rw [posPart_of_nonneg hx, negPart_of_nonneg hx, add_zero]
  · rw [posPart_of_nonpos hx, negPart_of_nonpos hx, zero_add]

/-- Volumetric NEM X charge $\pi^+ [z]^+ + \pi^- [z]^-$ at net consumption $z$. -/
def nemCharge (π : NemTariff) (z : ℝ) : ℝ :=
  π.buyRate * posPart z + π.sellRate * negPart z

/-- Unfolding lemma for `nemCharge`. -/
theorem nemCharge_def (π : NemTariff) (z : ℝ) :
    nemCharge π z = π.buyRate * posPart z + π.sellRate * negPart z :=
  rfl

/-- Simplification lemma for `nemCharge`. -/
@[simp, grind =] theorem nemCharge_apply (π : NemTariff) (z : ℝ) :
    nemCharge π z = π.buyRate * posPart z + π.sellRate * negPart z :=
  rfl

/-- For net-consuming $z \ge 0$, the volumetric NEM X charge equals $\pi^+ z$. -/
theorem nemCharge_of_nonneg (π : NemTariff) {z : ℝ} (hz : 0 ≤ z) :
    nemCharge π z = π.buyRate * z := by
  rw [nemCharge_def, posPart_of_nonneg hz, negPart_of_nonneg hz, mul_zero, add_zero]

/-- For net-producing $z \le 0$, the volumetric NEM X charge equals $\pi^- z$. -/
theorem nemCharge_of_nonpos (π : NemTariff) {z : ℝ} (hz : z ≤ 0) :
    nemCharge π z = π.sellRate * z := by
  rw [nemCharge_def, posPart_of_nonpos hz, negPart_of_nonpos hz, mul_zero, zero_add]

/-- Volumetric NEM X charge at zero net consumption is zero. -/
theorem nemCharge_zero (π : NemTariff) : nemCharge π 0 = 0 := by
  simp

/-- Volumetric NEM X charge coincides with the canonical `SeparableTariff.twoThresholdCost`
piecewise-linear two-rate tariff. -/
theorem nemCharge_eq_twoThresholdCost (π : NemTariff) (z : ℝ) :
    nemCharge π z = SeparableTariff.twoThresholdCost π.buyRate π.sellRate z := by
  rw [SeparableTariff.twoThresholdCost_apply, SeparableTariff.twoThresholdRate_apply]
  split_ifs with hz
  · exact nemCharge_of_nonneg π hz
  · exact nemCharge_of_nonpos π (le_of_not_ge hz)

/-- For an admissible tariff ($\pi^- \le \pi^+$), the volumetric NEM X charge equals
$\max\{\pi^+ z, \pi^- z\}$. -/
theorem nemCharge_eq_max {π : NemTariff} (hπ : π.IsAdmissible) (z : ℝ) :
    nemCharge π z = max (π.buyRate * z) (π.sellRate * z) := by
  rcases le_total 0 z with hz | hz
  · rw [nemCharge_of_nonneg π hz,
      max_eq_left (mul_le_mul_of_nonneg_right hπ.sellRate_le_buyRate hz)]
  · rw [nemCharge_of_nonpos π hz,
      max_eq_right (mul_le_mul_of_nonpos_right hπ.sellRate_le_buyRate hz)]

/-- Any linear rate in $[\pi^-, \pi^+]$ yields a volumetric charge at most the NEM X charge. -/
theorem mul_le_nemCharge {π : NemTariff} (hπ : π.IsAdmissible) {rate : ℝ}
    (hlo : π.sellRate ≤ rate) (hhi : rate ≤ π.buyRate) (z : ℝ) :
    rate * z ≤ nemCharge π z := by
  rw [nemCharge_eq_max hπ z]
  rcases le_total 0 z with hz | hz
  · exact (mul_le_mul_of_nonneg_right hhi hz).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonpos_right hlo hz).trans (le_max_right _ _)

/-- The NEM X volumetric charge is convex on `ℝ` whenever the tariff is admissible. -/
theorem convexOn_nemCharge {π : NemTariff} (hπ : π.IsAdmissible) :
    ConvexOn ℝ Set.univ (nemCharge π) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  rw [nemCharge_eq_max hπ, nemCharge_eq_max hπ, nemCharge_eq_max hπ]
  simp only [smul_eq_mul]
  have h1 : π.buyRate * (a * x + b * y) ≤
      a * max (π.buyRate * x) (π.sellRate * x) + b * max (π.buyRate * y) (π.sellRate * y) := by
    have hx : π.buyRate * x ≤ max (π.buyRate * x) (π.sellRate * x) := le_max_left _ _
    have hy : π.buyRate * y ≤ max (π.buyRate * y) (π.sellRate * y) := le_max_left _ _
    calc
      π.buyRate * (a * x + b * y) = a * (π.buyRate * x) + b * (π.buyRate * y) := by ring
      _ ≤ a * max (π.buyRate * x) (π.sellRate * x) +
            b * max (π.buyRate * y) (π.sellRate * y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have h2 : π.sellRate * (a * x + b * y) ≤
      a * max (π.buyRate * x) (π.sellRate * x) + b * max (π.buyRate * y) (π.sellRate * y) := by
    have hx : π.sellRate * x ≤ max (π.buyRate * x) (π.sellRate * x) := le_max_right _ _
    have hy : π.sellRate * y ≤ max (π.buyRate * y) (π.sellRate * y) := le_max_right _ _
    calc
      π.sellRate * (a * x + b * y) = a * (π.sellRate * x) + b * (π.sellRate * y) := by ring
      _ ≤ a * max (π.buyRate * x) (π.sellRate * x) +
            b * max (π.buyRate * y) (π.sellRate * y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact max_le h1 h2

/-- Community payment to the utility at the point of common coupling,
$P_{\mathcal{H}}^\pi(z_{\mathcal{H}}) = \pi^+ [z_{\mathcal{H}}]^+ + \pi^- [z_{\mathcal{H}}]^- +
\pi^0$. -/
def communityPayment (π : NemTariff) (zTot : ℝ) : ℝ :=
  nemCharge π zTot + π.fixedCharge

/-- Unfolding lemma for `communityPayment`. -/
theorem communityPayment_def (π : NemTariff) (zTot : ℝ) :
    communityPayment π zTot = nemCharge π zTot + π.fixedCharge :=
  rfl

/-- Simplification lemma for `communityPayment`. -/
@[simp, grind =] theorem communityPayment_apply (π : NemTariff) (zTot : ℝ) :
    communityPayment π zTot = nemCharge π zTot + π.fixedCharge :=
  rfl

/-- Community payment when aggregate net consumption is nonnegative. -/
theorem communityPayment_of_nonneg (π : NemTariff) {zTot : ℝ} (hz : 0 ≤ zTot) :
    communityPayment π zTot = π.buyRate * zTot + π.fixedCharge := by
  rw [communityPayment_def, nemCharge_of_nonneg π hz]

/-- Community payment when aggregate net consumption is nonpositive. -/
theorem communityPayment_of_nonpos (π : NemTariff) {zTot : ℝ} (hz : zTot ≤ 0) :
    communityPayment π zTot = π.sellRate * zTot + π.fixedCharge := by
  rw [communityPayment_def, nemCharge_of_nonpos π hz]

/-- Community payment at zero aggregate net consumption equals the fixed charge $\pi^0$. -/
theorem communityPayment_zero (π : NemTariff) :
    communityPayment π 0 = π.fixedCharge := by
  simp

/-- Standalone benchmark payment $P_i^\pi(z_i) = \pi^+ [z_i]^+ + \pi^- [z_i]^- + \pi^0 / H$ of
a customer under the utility's NEM X tariff outside the community. -/
def benchmarkPayment (H : ℕ) (π : NemTariff) (z_i : ℝ) : ℝ :=
  nemCharge π z_i + π.fixedCharge / H

/-- Unfolding lemma for `benchmarkPayment`. -/
theorem benchmarkPayment_def (H : ℕ) (π : NemTariff) (z_i : ℝ) :
    benchmarkPayment H π z_i = nemCharge π z_i + π.fixedCharge / H :=
  rfl

/-- Simplification lemma for `benchmarkPayment`. -/
@[simp, grind =] theorem benchmarkPayment_apply (H : ℕ) (π : NemTariff) (z_i : ℝ) :
    benchmarkPayment H π z_i = nemCharge π z_i + π.fixedCharge / H :=
  rfl

/-- Benchmark payment when member net consumption is nonnegative. -/
theorem benchmarkPayment_of_nonneg (H : ℕ) (π : NemTariff) {z_i : ℝ} (hz : 0 ≤ z_i) :
    benchmarkPayment H π z_i = π.buyRate * z_i + π.fixedCharge / H := by
  rw [benchmarkPayment_def, nemCharge_of_nonneg π hz]

/-- Benchmark payment when member net consumption is nonpositive. -/
theorem benchmarkPayment_of_nonpos (H : ℕ) (π : NemTariff) {z_i : ℝ} (hz : z_i ≤ 0) :
    benchmarkPayment H π z_i = π.sellRate * z_i + π.fixedCharge / H := by
  rw [benchmarkPayment_def, nemCharge_of_nonpos π hz]

/-- Benchmark payment at zero net consumption equals $\pi^0 / H$. -/
theorem benchmarkPayment_zero (H : ℕ) (π : NemTariff) :
    benchmarkPayment H π 0 = π.fixedCharge / H := by
  simp

/-- Linear (NEM 1.0) member payment rule $\lambda z_i + \pi^0_c$ with uniform volumetric rate
$\lambda$ and fixed-charge share $\pi^0_c$. -/
def linearPolicyPayment (fixedShare rate z : ℝ) : ℝ :=
  rate * z + fixedShare

/-- Unfolding lemma for `linearPolicyPayment`. -/
theorem linearPolicyPayment_def (fixedShare rate z : ℝ) :
    linearPolicyPayment fixedShare rate z = rate * z + fixedShare :=
  rfl

/-- Simplification lemma for `linearPolicyPayment`. -/
@[simp, grind =] theorem linearPolicyPayment_apply (fixedShare rate z : ℝ) :
    linearPolicyPayment fixedShare rate z = rate * z + fixedShare :=
  rfl

/-- Any linear payment rule with fixed share $\pi^0 / H$ and rate in $[\pi^-, \pi^+]$ charges
at most the standalone benchmark payment. -/
theorem linearPolicyPayment_le_benchmarkPayment {π : NemTariff} (hπ : π.IsAdmissible) (H : ℕ)
    {rate : ℝ} (hlo : π.sellRate ≤ rate) (hhi : rate ≤ π.buyRate) (z : ℝ) :
    linearPolicyPayment (π.fixedCharge / H) rate z ≤ benchmarkPayment H π z := by
  rw [linearPolicyPayment_def, benchmarkPayment_def]
  exact add_le_add (mul_le_nemCharge hπ hlo hhi z) le_rfl

/-- Summing uniform linear payments with fixed share `fixedCharge / H` over `H ≠ 0` members
recovers `rate * (∑ i, z i) + fixedCharge`. -/
theorem sum_linearPolicyPayment {H : ℕ} (hH : H ≠ 0) (fixedCharge rate : ℝ) (z : Fin H → ℝ) :
    ∑ i : Fin H, linearPolicyPayment (fixedCharge / H) rate (z i) =
      rate * (∑ i, z i) + fixedCharge := by
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH
  simp only [linearPolicyPayment_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hH_ne]

/-- Additive utility $U_i(\boldsymbol{d}_i) = \sum_{k=1}^K U_{ik}(d_{ik})$ of a community
member. -/
def memberUtility {K : ℕ} (U : Fin K → ℝ → ℝ) (d : Fin K → ℝ) : ℝ :=
  ∑ k, U k (d k)

/-- Unfolding lemma for `memberUtility`. -/
theorem memberUtility_def {K : ℕ} (U : Fin K → ℝ → ℝ) (d : Fin K → ℝ) :
    memberUtility U d = ∑ k, U k (d k) :=
  rfl

/-- Simplification lemma for `memberUtility`. -/
@[simp, grind =] theorem memberUtility_apply {K : ℕ} (U : Fin K → ℝ → ℝ) (d : Fin K → ℝ) :
    memberUtility U d = ∑ k, U k (d k) :=
  rfl

/-- Community member surplus $S_i^{\pi_c} = U_i(\boldsymbol{d}_i) - P_i^{\pi_c}$ given utility
functions `U`, payment `pay`, and consumption bundle `d`. -/
def memberSurplus {K : ℕ} (U : Fin K → ℝ → ℝ) (pay : ℝ) (d : Fin K → ℝ) : ℝ :=
  memberUtility U d - pay

/-- Unfolding lemma for `memberSurplus`. -/
theorem memberSurplus_def {K : ℕ} (U : Fin K → ℝ → ℝ) (pay : ℝ) (d : Fin K → ℝ) :
    memberSurplus U pay d = memberUtility U d - pay :=
  rfl

/-- Simplification lemma for `memberSurplus`. -/
@[simp, grind =] theorem memberSurplus_apply {K : ℕ} (U : Fin K → ℝ → ℝ) (pay : ℝ) (d : Fin K → ℝ) :
    memberSurplus U pay d = memberUtility U d - pay :=
  rfl

/-- Standalone benchmark surplus $S_i^\pi(z_i) = U_i(\boldsymbol{d}_i) - P_i^\pi(z_i)$ under
the utility NEM X tariff. -/
def benchmarkSurplus (H : ℕ) (π : NemTariff) {K : ℕ} (U : Fin K → ℝ → ℝ) (g_i : ℝ)
    (d : Fin K → ℝ) : ℝ :=
  memberSurplus U (benchmarkPayment H π (netConsumption d g_i)) d

/-- Unfolding lemma for `benchmarkSurplus`. -/
theorem benchmarkSurplus_def (H : ℕ) (π : NemTariff) {K : ℕ} (U : Fin K → ℝ → ℝ) (g_i : ℝ)
    (d : Fin K → ℝ) :
    benchmarkSurplus H π U g_i d =
      memberSurplus U (benchmarkPayment H π (netConsumption d g_i)) d :=
  rfl

/-- Simplification lemma for `benchmarkSurplus`. -/
@[simp, grind =] theorem benchmarkSurplus_apply (H : ℕ) (π : NemTariff) {K : ℕ}
    (U : Fin K → ℝ → ℝ) (g_i : ℝ) (d : Fin K → ℝ) :
    benchmarkSurplus H π U g_i d =
      memberSurplus U (benchmarkPayment H π (netConsumption d g_i)) d :=
  rfl

/-- For any consumption bundle `d`, a linear payment rule with fixed share $\pi^0 / H$ and rate
in $[\pi^-, \pi^+]$ yields at least the standalone benchmark surplus. -/
theorem benchmarkSurplus_le_memberSurplus_linearPolicyPayment {π : NemTariff}
    (hπ : π.IsAdmissible) (H : ℕ) {K : ℕ} (U : Fin K → ℝ → ℝ) (g_i : ℝ) (d : Fin K → ℝ)
    {rate : ℝ} (hlo : π.sellRate ≤ rate) (hhi : rate ≤ π.buyRate) :
    benchmarkSurplus H π U g_i d ≤
      memberSurplus U (linearPolicyPayment (π.fixedCharge / H) rate (netConsumption d g_i)) d := by
  rw [benchmarkSurplus_def, memberSurplus_def, memberSurplus_def]
  exact sub_le_sub_left
    (linearPolicyPayment_le_benchmarkPayment hπ H hlo hhi (netConsumption d g_i)) _

/-- Aggregate community social welfare $W_{\mathcal{H}}^\pi = \sum_{i=1}^H S_i^{\pi_c}$. -/
def communityWelfare {H K : ℕ} (U : Fin H → Fin K → ℝ → ℝ) (pay : Fin H → ℝ)
    (d : Fin H → Fin K → ℝ) : ℝ :=
  ∑ i, memberSurplus (U i) (pay i) (d i)

/-- Unfolding lemma for `communityWelfare`. -/
theorem communityWelfare_def {H K : ℕ} (U : Fin H → Fin K → ℝ → ℝ) (pay : Fin H → ℝ)
    (d : Fin H → Fin K → ℝ) :
    communityWelfare U pay d = ∑ i, memberSurplus (U i) (pay i) (d i) :=
  rfl

/-- Simplification lemma for `communityWelfare`. -/
@[simp, grind =] theorem communityWelfare_apply {H K : ℕ} (U : Fin H → Fin K → ℝ → ℝ)
    (pay : Fin H → ℝ) (d : Fin H → Fin K → ℝ) :
    communityWelfare U pay d = ∑ i, memberSurplus (U i) (pay i) (d i) :=
  rfl

/-- Budget-balance / profit-neutrality condition $\sum_{i=1}^H P_i^{\pi_c} =
P_{\mathcal{H}}^\pi(z_{\mathcal{H}})$ on member payments and consumption decisions. -/
def IsProfitNeutral {H K : ℕ} (π : NemTariff) (g : Fin H → ℝ) (d : Fin H → Fin K → ℝ)
    (pay : Fin H → ℝ) : Prop :=
  ∑ i, pay i = communityPayment π (aggNetConsumption d g)

/-- Unfolding lemma for `IsProfitNeutral`. -/
theorem isProfitNeutral_def {H K : ℕ} (π : NemTariff) (g : Fin H → ℝ) (d : Fin H → Fin K → ℝ)
    (pay : Fin H → ℝ) :
    IsProfitNeutral π g d pay ↔ ∑ i, pay i = communityPayment π (aggNetConsumption d g) :=
  Iff.rfl

/-- Simplification lemma for `IsProfitNeutral`. -/
@[simp, grind =] theorem isProfitNeutral_iff {H K : ℕ} (π : NemTariff) (g : Fin H → ℝ)
    (d : Fin H → Fin K → ℝ) (pay : Fin H → ℝ) :
    IsProfitNeutral π g d pay ↔ ∑ i, pay i = communityPayment π (aggNetConsumption d g) :=
  Iff.rfl

/-- Under profit-neutrality, community welfare reduces to aggregate member utility minus the
community payment to the utility at the point of common coupling. -/
theorem communityWelfare_of_isProfitNeutral {H K : ℕ} {π : NemTariff} {g : Fin H → ℝ}
    {d : Fin H → Fin K → ℝ} {pay : Fin H → ℝ} (U : Fin H → Fin K → ℝ → ℝ)
    (hpn : IsProfitNeutral π g d pay) :
    communityWelfare U pay d =
      (∑ i, memberUtility (U i) (d i)) - communityPayment π (aggNetConsumption d g) := by
  rw [communityWelfare_def]
  simp only [memberSurplus_def, Finset.sum_sub_distrib]
  rw [(isProfitNeutral_iff π g d pay).mp hpn]

/-- Centralized community social welfare optimality predicate: `dStar` lies in the joint
feasible consumption set and maximizes aggregate utility minus community utility payment. -/
def IsCentralizedWelfareOpt {H K : ℕ} (π : NemTariff) (U : Fin H → Fin K → ℝ → ℝ)
    (dLo dHi : Fin H → Fin K → ℝ) (g : Fin H → ℝ) (dStar : Fin H → Fin K → ℝ) : Prop :=
  dStar ∈ communityFeasibleSet dLo dHi ∧
    IsMaxOn
      (fun d => (∑ i, memberUtility (U i) (d i)) - communityPayment π (aggNetConsumption d g))
      (communityFeasibleSet dLo dHi) dStar

/-- Unfolding lemma for `IsCentralizedWelfareOpt`. -/
theorem isCentralizedWelfareOpt_def {H K : ℕ} (π : NemTariff) (U : Fin H → Fin K → ℝ → ℝ)
    (dLo dHi : Fin H → Fin K → ℝ) (g : Fin H → ℝ) (dStar : Fin H → Fin K → ℝ) :
    IsCentralizedWelfareOpt π U dLo dHi g dStar ↔
      dStar ∈ communityFeasibleSet dLo dHi ∧
        IsMaxOn
          (fun d => (∑ i, memberUtility (U i) (d i)) - communityPayment π (aggNetConsumption d g))
          (communityFeasibleSet dLo dHi) dStar :=
  Iff.rfl

/-- Simplification lemma for `IsCentralizedWelfareOpt`. -/
@[simp, grind =] theorem isCentralizedWelfareOpt_iff {H K : ℕ} (π : NemTariff)
    (U : Fin H → Fin K → ℝ → ℝ) (dLo dHi : Fin H → Fin K → ℝ) (g : Fin H → ℝ)
    (dStar : Fin H → Fin K → ℝ) :
    IsCentralizedWelfareOpt π U dLo dHi g dStar ↔
      dStar ∈ communityFeasibleSet dLo dHi ∧
        IsMaxOn
          (fun d => (∑ i, memberUtility (U i) (d i)) - communityPayment π (aggNetConsumption d g))
          (communityFeasibleSet dLo dHi) dStar :=
  Iff.rfl

/-- For any feasible payment allocation rule `pay` that is profit-neutral on the joint feasible
set, centralized welfare optimality is equivalent to maximizing `communityWelfare U (pay d) d`. -/
theorem isCentralizedWelfareOpt_iff_welfare_isMaxOn {H K : ℕ} (π : NemTariff)
    (U : Fin H → Fin K → ℝ → ℝ) (dLo dHi : Fin H → Fin K → ℝ) (g : Fin H → ℝ)
    (pay : (Fin H → Fin K → ℝ) → Fin H → ℝ)
    (hpn : ∀ d ∈ communityFeasibleSet dLo dHi, IsProfitNeutral π g d (pay d))
    (dStar : Fin H → Fin K → ℝ) :
    IsCentralizedWelfareOpt π U dLo dHi g dStar ↔
      dStar ∈ communityFeasibleSet dLo dHi ∧
        IsMaxOn (fun d => communityWelfare U (pay d) d) (communityFeasibleSet dLo dHi) dStar := by
  rw [isCentralizedWelfareOpt_iff]
  refine and_congr_right fun hdStar => ?_
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  constructor
  · intro hmax d hd
    rw [communityWelfare_of_isProfitNeutral U (hpn d hd),
      communityWelfare_of_isProfitNeutral U (hpn dStar hdStar)]
    exact hmax d hd
  · intro hmax d hd
    have h := hmax d hd
    rwa [communityWelfare_of_isProfitNeutral U (hpn d hd),
      communityWelfare_of_isProfitNeutral U (hpn dStar hdStar)] at h

/-- Individual community member surplus optimality predicate under a payment rule `payRule`:
`dStar` lies in `memberFeasibleSet dLo dHi` and maximizes `memberSurplus U (payRule z_i) d`. -/
def IsIndividualSurplusOpt {K : ℕ} (U : Fin K → ℝ → ℝ) (payRule : ℝ → ℝ)
    (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) : Prop :=
  dStar ∈ memberFeasibleSet dLo dHi ∧
    IsMaxOn (fun d => memberSurplus U (payRule (netConsumption d g_i)) d)
      (memberFeasibleSet dLo dHi) dStar

/-- Unfolding lemma for `IsIndividualSurplusOpt`. -/
theorem isIndividualSurplusOpt_def {K : ℕ} (U : Fin K → ℝ → ℝ) (payRule : ℝ → ℝ)
    (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) :
    IsIndividualSurplusOpt U payRule dLo dHi g_i dStar ↔
      dStar ∈ memberFeasibleSet dLo dHi ∧
        IsMaxOn (fun d => memberSurplus U (payRule (netConsumption d g_i)) d)
          (memberFeasibleSet dLo dHi) dStar :=
  Iff.rfl

/-- Simplification lemma for `IsIndividualSurplusOpt`. -/
@[simp, grind =] theorem isIndividualSurplusOpt_iff {K : ℕ} (U : Fin K → ℝ → ℝ)
    (payRule : ℝ → ℝ) (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) :
    IsIndividualSurplusOpt U payRule dLo dHi g_i dStar ↔
      dStar ∈ memberFeasibleSet dLo dHi ∧
        IsMaxOn (fun d => memberSurplus U (payRule (netConsumption d g_i)) d)
          (memberFeasibleSet dLo dHi) dStar :=
  Iff.rfl

/-- Standalone customer benchmark surplus optimality predicate under the utility NEM X tariff. -/
def IsBenchmarkSurplusOpt (H : ℕ) (π : NemTariff) {K : ℕ} (U : Fin K → ℝ → ℝ)
    (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) : Prop :=
  dStar ∈ memberFeasibleSet dLo dHi ∧
    IsMaxOn (benchmarkSurplus H π U g_i) (memberFeasibleSet dLo dHi) dStar

/-- Unfolding lemma for `IsBenchmarkSurplusOpt`. -/
theorem isBenchmarkSurplusOpt_def (H : ℕ) (π : NemTariff) {K : ℕ} (U : Fin K → ℝ → ℝ)
    (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) :
    IsBenchmarkSurplusOpt H π U dLo dHi g_i dStar ↔
      dStar ∈ memberFeasibleSet dLo dHi ∧
        IsMaxOn (benchmarkSurplus H π U g_i) (memberFeasibleSet dLo dHi) dStar :=
  Iff.rfl

/-- Simplification lemma for `IsBenchmarkSurplusOpt`. -/
@[simp, grind =] theorem isBenchmarkSurplusOpt_iff (H : ℕ) (π : NemTariff) {K : ℕ}
    (U : Fin K → ℝ → ℝ) (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) :
    IsBenchmarkSurplusOpt H π U dLo dHi g_i dStar ↔
      dStar ∈ memberFeasibleSet dLo dHi ∧
        IsMaxOn (benchmarkSurplus H π U g_i) (memberFeasibleSet dLo dHi) dStar :=
  Iff.rfl

/-- Standalone benchmark optimality is `IsIndividualSurplusOpt` specialized to
`benchmarkPayment H π`. -/
theorem isBenchmarkSurplusOpt_iff_isIndividualSurplusOpt (H : ℕ) (π : NemTariff) {K : ℕ}
    (U : Fin K → ℝ → ℝ) (dLo dHi : Fin K → ℝ) (g_i : ℝ) (dStar : Fin K → ℝ) :
    IsBenchmarkSurplusOpt H π U dLo dHi g_i dStar ↔
      IsIndividualSurplusOpt U (benchmarkPayment H π) dLo dHi g_i dStar :=
  Iff.rfl

/-! ### Cost-Causation Axioms -/

/-- Community operator profit $\Psi^{\pi,\pi_c} = \sum_{i=1}^H P_i^{\pi_c} -
P_{\mathcal{H}}^\pi(z_{\mathcal{H}})$. -/
def operatorProfit {H : ℕ} (π : NemTariff) (zTot : ℝ) (pay : Fin H → ℝ) : ℝ :=
  (∑ i, pay i) - communityPayment π zTot

/-- Unfolding lemma for `operatorProfit`. -/
theorem operatorProfit_def {H : ℕ} (π : NemTariff) (zTot : ℝ) (pay : Fin H → ℝ) :
    operatorProfit π zTot pay = (∑ i, pay i) - communityPayment π zTot :=
  rfl

/-- Simplification lemma for `operatorProfit`. -/
@[simp, grind =] theorem operatorProfit_apply {H : ℕ} (π : NemTariff) (zTot : ℝ)
    (pay : Fin H → ℝ) :
    operatorProfit π zTot pay = (∑ i, pay i) - communityPayment π zTot :=
  rfl

/-- A net-consuming member ($z_i > 0$) causes cost to the community. -/
def CausesCost (z : ℝ) : Prop :=
  0 < z

/-- Unfolding lemma for `CausesCost`. -/
theorem causesCost_def (z : ℝ) : CausesCost z ↔ 0 < z :=
  Iff.rfl

/-- Simplification lemma for `CausesCost`. -/
@[simp, grind =] theorem causesCost_iff (z : ℝ) : CausesCost z ↔ 0 < z :=
  Iff.rfl

/-- A net-producing member ($z_i < 0$) mitigates cost for the community. -/
def MitigatesCost (z : ℝ) : Prop :=
  z < 0

/-- Unfolding lemma for `MitigatesCost`. -/
theorem mitigatesCost_def (z : ℝ) : MitigatesCost z ↔ z < 0 :=
  Iff.rfl

/-- Simplification lemma for `MitigatesCost`. -/
@[simp, grind =] theorem mitigatesCost_iff (z : ℝ) : MitigatesCost z ↔ z < 0 :=
  Iff.rfl

/-- Fixed-charge-adjusted member payment $\tilde{P}_i^{\pi_c} = P_i^{\pi_c} - \pi^0_c$. -/
def adjustedPayment (fixedShare p : ℝ) : ℝ :=
  p - fixedShare

/-- Unfolding lemma for `adjustedPayment`. -/
theorem adjustedPayment_def (fixedShare p : ℝ) : adjustedPayment fixedShare p = p - fixedShare :=
  rfl

/-- Simplification lemma for `adjustedPayment`. -/
@[simp, grind =] theorem adjustedPayment_apply (fixedShare p : ℝ) :
    adjustedPayment fixedShare p = p - fixedShare :=
  rfl

/-- Individual rationality: every member's surplus in the community is at least their benchmark
surplus outside the community. -/
def IsIndividuallyRational {H : ℕ} (sComm sBench : Fin H → ℝ) : Prop :=
  ∀ i, sBench i ≤ sComm i

/-- Unfolding lemma for `IsIndividuallyRational`. -/
theorem isIndividuallyRational_def {H : ℕ} (sComm sBench : Fin H → ℝ) :
    IsIndividuallyRational sComm sBench ↔ ∀ i, sBench i ≤ sComm i :=
  Iff.rfl

/-- Simplification lemma for `IsIndividuallyRational`. -/
@[simp, grind =] theorem isIndividuallyRational_iff {H : ℕ} (sComm sBench : Fin H → ℝ) :
    IsIndividuallyRational sComm sBench ↔ ∀ i, sBench i ≤ sComm i :=
  Iff.rfl

/-- Profit-neutrality: the community operator's profit $\Psi^{\pi,\pi_c}$ is zero. -/
def IsProfitNeutralRule {H : ℕ} (π : NemTariff) (z pay : Fin H → ℝ) : Prop :=
  operatorProfit π (∑ i, z i) pay = 0

/-- Unfolding lemma for `IsProfitNeutralRule`. -/
theorem isProfitNeutralRule_def {H : ℕ} (π : NemTariff) (z pay : Fin H → ℝ) :
    IsProfitNeutralRule π z pay ↔ operatorProfit π (∑ i, z i) pay = 0 :=
  Iff.rfl

/-- Simplification lemma for `IsProfitNeutralRule`. -/
@[simp, grind =] theorem isProfitNeutralRule_iff {H : ℕ} (π : NemTariff) (z pay : Fin H → ℝ) :
    IsProfitNeutralRule π z pay ↔ operatorProfit π (∑ i, z i) pay = 0 :=
  Iff.rfl

/-- Equivalence between `IsProfitNeutralRule` on net consumptions and `IsProfitNeutral` on
consumption bundles and generation. -/
theorem isProfitNeutralRule_iff_isProfitNeutral {H K : ℕ} (π : NemTariff)
    (d : Fin H → Fin K → ℝ) (g pay : Fin H → ℝ) :
    IsProfitNeutralRule π (fun i => netConsumption (d i) (g i)) pay ↔
      IsProfitNeutral π g d pay := by
  rw [isProfitNeutralRule_iff, operatorProfit_apply, isProfitNeutral_iff, sub_eq_zero,
    aggNetConsumption_def]

/-- Equity: any two distinct members with equal net consumption receive identical payments. -/
def IsEquitableRule {H : ℕ} (z pay : Fin H → ℝ) : Prop :=
  ∀ i j, i ≠ j → z i = z j → pay i = pay j

/-- Unfolding lemma for `IsEquitableRule`. -/
theorem isEquitableRule_def {H : ℕ} (z pay : Fin H → ℝ) :
    IsEquitableRule z pay ↔ ∀ i j, i ≠ j → z i = z j → pay i = pay j :=
  Iff.rfl

/-- Simplification lemma for `IsEquitableRule`. -/
@[simp, grind =] theorem isEquitableRule_iff {H : ℕ} (z pay : Fin H → ℝ) :
    IsEquitableRule z pay ↔ ∀ i j, i ≠ j → z i = z j → pay i = pay j :=
  Iff.rfl

/-- Unadjusted payment monotonicity: for any two distinct members with the same net-consumption
sign ($z_i z_j \ge 0$) and $|z_i| \ge |z_j|$, their unadjusted payments satisfy
$|P_i^{\pi_c}| \ge |P_j^{\pi_c}|$. -/
def IsMonotonicRule {H : ℕ} (z pay : Fin H → ℝ) : Prop :=
  ∀ i j, i ≠ j → |z j| ≤ |z i| → 0 ≤ z i * z j → |pay j| ≤ |pay i|

/-- Unfolding lemma for `IsMonotonicRule`. -/
theorem isMonotonicRule_def {H : ℕ} (z pay : Fin H → ℝ) :
    IsMonotonicRule z pay ↔
      ∀ i j, i ≠ j → |z j| ≤ |z i| → 0 ≤ z i * z j → |pay j| ≤ |pay i| :=
  Iff.rfl

/-- Simplification lemma for `IsMonotonicRule`. -/
@[simp, grind =] theorem isMonotonicRule_iff {H : ℕ} (z pay : Fin H → ℝ) :
    IsMonotonicRule z pay ↔
      ∀ i j, i ≠ j → |z j| ≤ |z i| → 0 ≤ z i * z j → |pay j| ≤ |pay i| :=
  Iff.rfl

/-- Fixed-charge-adjusted payment monotonicity: for any two distinct members with $z_i z_j \ge 0$
and $|z_i| \ge |z_j|$, their fixed-charge-adjusted payments satisfy
$|\tilde{P}_i^{\pi_c}| \ge |\tilde{P}_j^{\pi_c}|$. -/
def IsAdjustedMonotonicRule {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) : Prop :=
  ∀ i j, i ≠ j → |z j| ≤ |z i| → 0 ≤ z i * z j →
    |adjustedPayment fixedShare (pay j)| ≤ |adjustedPayment fixedShare (pay i)|

/-- Unfolding lemma for `IsAdjustedMonotonicRule`. -/
theorem isAdjustedMonotonicRule_def {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) :
    IsAdjustedMonotonicRule fixedShare z pay ↔
      ∀ i j, i ≠ j → |z j| ≤ |z i| → 0 ≤ z i * z j →
        |adjustedPayment fixedShare (pay j)| ≤ |adjustedPayment fixedShare (pay i)| :=
  Iff.rfl

/-- Simplification lemma for `IsAdjustedMonotonicRule`. -/
@[simp, grind =] theorem isAdjustedMonotonicRule_iff {H : ℕ} (fixedShare : ℝ)
    (z pay : Fin H → ℝ) :
    IsAdjustedMonotonicRule fixedShare z pay ↔
      ∀ i j, i ≠ j → |z j| ≤ |z i| → 0 ≤ z i * z j →
        |adjustedPayment fixedShare (pay j)| ≤ |adjustedPayment fixedShare (pay i)| :=
  Iff.rfl

/-- When the fixed-charge share is zero, fixed-charge-adjusted monotonicity coincides with
unadjusted monotonicity. -/
theorem isAdjustedMonotonicRule_zero_iff {H : ℕ} (z pay : Fin H → ℝ) :
    IsAdjustedMonotonicRule 0 z pay ↔ IsMonotonicRule z pay := by
  simp [IsAdjustedMonotonicRule, IsMonotonicRule, adjustedPayment]

/-- Strict cost-causation penalty: every cost-causing member ($z_i > 0$) has a strictly positive
fixed-charge-adjusted payment $\tilde{P}_i^{\pi_c} > 0$. -/
def IsCostCausingPenaltyRule {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) : Prop :=
  ∀ i, CausesCost (z i) → 0 < adjustedPayment fixedShare (pay i)

/-- Unfolding lemma for `IsCostCausingPenaltyRule`. -/
theorem isCostCausingPenaltyRule_def {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) :
    IsCostCausingPenaltyRule fixedShare z pay ↔
      ∀ i, CausesCost (z i) → 0 < adjustedPayment fixedShare (pay i) :=
  Iff.rfl

/-- Simplification lemma for `IsCostCausingPenaltyRule`. -/
@[simp, grind =] theorem isCostCausingPenaltyRule_iff {H : ℕ} (fixedShare : ℝ)
    (z pay : Fin H → ℝ) :
    IsCostCausingPenaltyRule fixedShare z pay ↔
      ∀ i, CausesCost (z i) → 0 < adjustedPayment fixedShare (pay i) :=
  Iff.rfl

/-- Weak cost-causation penalty: every cost-causing member ($z_i > 0$) has a nonnegative
fixed-charge-adjusted payment $\tilde{P}_i^{\pi_c} \ge 0$. -/
def IsWeakCostCausingPenaltyRule {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) : Prop :=
  ∀ i, CausesCost (z i) → 0 ≤ adjustedPayment fixedShare (pay i)

/-- Unfolding lemma for `IsWeakCostCausingPenaltyRule`. -/
theorem isWeakCostCausingPenaltyRule_def {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) :
    IsWeakCostCausingPenaltyRule fixedShare z pay ↔
      ∀ i, CausesCost (z i) → 0 ≤ adjustedPayment fixedShare (pay i) :=
  Iff.rfl

/-- Simplification lemma for `IsWeakCostCausingPenaltyRule`. -/
@[simp, grind =] theorem isWeakCostCausingPenaltyRule_iff {H : ℕ} (fixedShare : ℝ)
    (z pay : Fin H → ℝ) :
    IsWeakCostCausingPenaltyRule fixedShare z pay ↔
      ∀ i, CausesCost (z i) → 0 ≤ adjustedPayment fixedShare (pay i) :=
  Iff.rfl

/-- Strict cost-mitigation reward: every cost-mitigating member ($z_i < 0$) has a strictly
negative fixed-charge-adjusted payment $\tilde{P}_i^{\pi_c} < 0$. -/
def IsCostMitigatingRewardRule {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) : Prop :=
  ∀ i, MitigatesCost (z i) → adjustedPayment fixedShare (pay i) < 0

/-- Unfolding lemma for `IsCostMitigatingRewardRule`. -/
theorem isCostMitigatingRewardRule_def {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) :
    IsCostMitigatingRewardRule fixedShare z pay ↔
      ∀ i, MitigatesCost (z i) → adjustedPayment fixedShare (pay i) < 0 :=
  Iff.rfl

/-- Simplification lemma for `IsCostMitigatingRewardRule`. -/
@[simp, grind =] theorem isCostMitigatingRewardRule_iff {H : ℕ} (fixedShare : ℝ)
    (z pay : Fin H → ℝ) :
    IsCostMitigatingRewardRule fixedShare z pay ↔
      ∀ i, MitigatesCost (z i) → adjustedPayment fixedShare (pay i) < 0 :=
  Iff.rfl

/-- Weak cost-mitigation reward: every cost-mitigating member ($z_i < 0$) has a nonpositive
fixed-charge-adjusted payment $\tilde{P}_i^{\pi_c} \le 0$. -/
def IsWeakCostMitigatingRewardRule {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) : Prop :=
  ∀ i, MitigatesCost (z i) → adjustedPayment fixedShare (pay i) ≤ 0

/-- Unfolding lemma for `IsWeakCostMitigatingRewardRule`. -/
theorem isWeakCostMitigatingRewardRule_def {H : ℕ} (fixedShare : ℝ) (z pay : Fin H → ℝ) :
    IsWeakCostMitigatingRewardRule fixedShare z pay ↔
      ∀ i, MitigatesCost (z i) → adjustedPayment fixedShare (pay i) ≤ 0 :=
  Iff.rfl

/-- Simplification lemma for `IsWeakCostMitigatingRewardRule`. -/
@[simp, grind =] theorem isWeakCostMitigatingRewardRule_iff {H : ℕ} (fixedShare : ℝ)
    (z pay : Fin H → ℝ) :
    IsWeakCostMitigatingRewardRule fixedShare z pay ↔
      ∀ i, MitigatesCost (z i) → adjustedPayment fixedShare (pay i) ≤ 0 :=
  Iff.rfl

/-- Strict cost-causation principle conformity using fixed-charge-adjusted monotonicity and
strict cost-causation penalty and cost-mitigation reward. -/
def IsCostCausationCompliant {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) : Prop :=
  IsIndividuallyRational sComm sBench ∧
    IsProfitNeutralRule π z pay ∧
    IsEquitableRule z pay ∧
    IsAdjustedMonotonicRule fixedShare z pay ∧
    IsCostCausingPenaltyRule fixedShare z pay ∧
    IsCostMitigatingRewardRule fixedShare z pay

/-- Unfolding lemma for `IsCostCausationCompliant`. -/
theorem isCostCausationCompliant_def {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) :
    IsCostCausationCompliant π fixedShare sComm sBench z pay ↔
      IsIndividuallyRational sComm sBench ∧
        IsProfitNeutralRule π z pay ∧
        IsEquitableRule z pay ∧
        IsAdjustedMonotonicRule fixedShare z pay ∧
        IsCostCausingPenaltyRule fixedShare z pay ∧
        IsCostMitigatingRewardRule fixedShare z pay :=
  Iff.rfl

/-- Simplification lemma for `IsCostCausationCompliant`. -/
@[simp, grind =] theorem isCostCausationCompliant_iff {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) :
    IsCostCausationCompliant π fixedShare sComm sBench z pay ↔
      IsIndividuallyRational sComm sBench ∧
        IsProfitNeutralRule π z pay ∧
        IsEquitableRule z pay ∧
        IsAdjustedMonotonicRule fixedShare z pay ∧
        IsCostCausingPenaltyRule fixedShare z pay ∧
        IsCostMitigatingRewardRule fixedShare z pay :=
  Iff.rfl

/-- Weak cost-causation principle conformity using fixed-charge-adjusted monotonicity and
weak cost-causation penalty and cost-mitigation reward (valid for all $\pi^- \ge 0$). -/
def IsWeakCostCausationCompliant {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) : Prop :=
  IsIndividuallyRational sComm sBench ∧
    IsProfitNeutralRule π z pay ∧
    IsEquitableRule z pay ∧
    IsAdjustedMonotonicRule fixedShare z pay ∧
    IsWeakCostCausingPenaltyRule fixedShare z pay ∧
    IsWeakCostMitigatingRewardRule fixedShare z pay

/-- Unfolding lemma for `IsWeakCostCausationCompliant`. -/
theorem isWeakCostCausationCompliant_def {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) :
    IsWeakCostCausationCompliant π fixedShare sComm sBench z pay ↔
      IsIndividuallyRational sComm sBench ∧
        IsProfitNeutralRule π z pay ∧
        IsEquitableRule z pay ∧
        IsAdjustedMonotonicRule fixedShare z pay ∧
        IsWeakCostCausingPenaltyRule fixedShare z pay ∧
        IsWeakCostMitigatingRewardRule fixedShare z pay :=
  Iff.rfl

/-- Simplification lemma for `IsWeakCostCausationCompliant`. -/
@[simp, grind =] theorem isWeakCostCausationCompliant_iff {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) :
    IsWeakCostCausationCompliant π fixedShare sComm sBench z pay ↔
      IsIndividuallyRational sComm sBench ∧
        IsProfitNeutralRule π z pay ∧
        IsEquitableRule z pay ∧
        IsAdjustedMonotonicRule fixedShare z pay ∧
        IsWeakCostCausingPenaltyRule fixedShare z pay ∧
        IsWeakCostMitigatingRewardRule fixedShare z pay :=
  Iff.rfl

/-- Literal cost-causation principle conformity combining unadjusted payment monotonicity with
strict cost-causation penalty and strict cost-mitigation reward. -/
def IsUnadjustedCostCausationCompliant {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) : Prop :=
  IsIndividuallyRational sComm sBench ∧
    IsProfitNeutralRule π z pay ∧
    IsEquitableRule z pay ∧
    IsMonotonicRule z pay ∧
    IsCostCausingPenaltyRule fixedShare z pay ∧
    IsCostMitigatingRewardRule fixedShare z pay

/-- Unfolding lemma for `IsUnadjustedCostCausationCompliant`. -/
theorem isUnadjustedCostCausationCompliant_def {H : ℕ} (π : NemTariff) (fixedShare : ℝ)
    (sComm sBench z pay : Fin H → ℝ) :
    IsUnadjustedCostCausationCompliant π fixedShare sComm sBench z pay ↔
      IsIndividuallyRational sComm sBench ∧
        IsProfitNeutralRule π z pay ∧
        IsEquitableRule z pay ∧
        IsMonotonicRule z pay ∧
        IsCostCausingPenaltyRule fixedShare z pay ∧
        IsCostMitigatingRewardRule fixedShare z pay :=
  Iff.rfl

/-- Simplification lemma for `IsUnadjustedCostCausationCompliant`. -/
@[simp, grind =] theorem isUnadjustedCostCausationCompliant_iff {H : ℕ} (π : NemTariff)
    (fixedShare : ℝ) (sComm sBench z pay : Fin H → ℝ) :
    IsUnadjustedCostCausationCompliant π fixedShare sComm sBench z pay ↔
      IsIndividuallyRational sComm sBench ∧
        IsProfitNeutralRule π z pay ∧
        IsEquitableRule z pay ∧
        IsMonotonicRule z pay ∧
        IsCostCausingPenaltyRule fixedShare z pay ∧
        IsCostMitigatingRewardRule fixedShare z pay :=
  Iff.rfl

/-- Strict cost-causation compliance implies weak cost-causation compliance. -/
theorem IsCostCausationCompliant.toWeak {H : ℕ} {π : NemTariff} {fixedShare : ℝ}
    {sComm sBench z pay : Fin H → ℝ}
    (h : IsCostCausationCompliant π fixedShare sComm sBench z pay) :
    IsWeakCostCausationCompliant π fixedShare sComm sBench z pay := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, fun i hi => (h5 i hi).le, fun i hi => (h6 i hi).le⟩

/-- When the fixed-charge share is zero, strict cost-causation compliance coincides with literal
unadjusted cost-causation compliance. -/
theorem isCostCausationCompliant_zero_iff {H : ℕ} (π : NemTariff)
    (sComm sBench z pay : Fin H → ℝ) :
    IsCostCausationCompliant π 0 sComm sBench z pay ↔
      IsUnadjustedCostCausationCompliant π 0 sComm sBench z pay := by
  simp only [isCostCausationCompliant_iff, isUnadjustedCostCausationCompliant_iff,
    isAdjustedMonotonicRule_zero_iff]

/-! ### Linear Payment Rule Axiom Properties -/

/-- Any uniform linear payment rule is equitable. -/
theorem isEquitableRule_linearPolicyPayment (fixedShare rate : ℝ) {H : ℕ} (z : Fin H → ℝ) :
    IsEquitableRule z (fun i => linearPolicyPayment fixedShare rate (z i)) := by
  intro i j _ hij
  simp [linearPolicyPayment, hij]

/-- Any uniform linear payment rule with nonnegative volumetric rate satisfies
fixed-charge-adjusted monotonicity. -/
theorem isAdjustedMonotonicRule_linearPolicyPayment (fixedShare : ℝ) {rate : ℝ} (hr : 0 ≤ rate)
    {H : ℕ} (z : Fin H → ℝ) :
    IsAdjustedMonotonicRule fixedShare z (fun i => linearPolicyPayment fixedShare rate (z i)) := by
  intro i j _ hle _
  simp only [adjustedPayment_apply, linearPolicyPayment_apply, add_sub_cancel_right, abs_mul,
    abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hle hr

/-- Any uniform linear payment rule with strictly positive volumetric rate satisfies strict
cost-causation penalty. -/
theorem isCostCausingPenaltyRule_linearPolicyPayment (fixedShare : ℝ) {rate : ℝ} (hr : 0 < rate)
    {H : ℕ} (z : Fin H → ℝ) :
    IsCostCausingPenaltyRule fixedShare z (fun i => linearPolicyPayment fixedShare rate (z i)) := by
  intro i hi
  simp only [adjustedPayment_apply, linearPolicyPayment_apply, add_sub_cancel_right,
    causesCost_iff] at hi ⊢
  exact mul_pos hr hi

/-- Any uniform linear payment rule with nonnegative volumetric rate satisfies weak
cost-causation penalty. -/
theorem isWeakCostCausingPenaltyRule_linearPolicyPayment (fixedShare : ℝ) {rate : ℝ}
    (hr : 0 ≤ rate) {H : ℕ} (z : Fin H → ℝ) :
    IsWeakCostCausingPenaltyRule fixedShare z
      (fun i => linearPolicyPayment fixedShare rate (z i)) := by
  intro i hi
  simp only [adjustedPayment_apply, linearPolicyPayment_apply, add_sub_cancel_right,
    causesCost_iff] at hi ⊢
  exact mul_nonneg hr hi.le

/-- Any uniform linear payment rule with strictly positive volumetric rate satisfies strict
cost-mitigation reward. -/
theorem isCostMitigatingRewardRule_linearPolicyPayment (fixedShare : ℝ) {rate : ℝ}
    (hr : 0 < rate) {H : ℕ} (z : Fin H → ℝ) :
    IsCostMitigatingRewardRule fixedShare z
      (fun i => linearPolicyPayment fixedShare rate (z i)) := by
  intro i hi
  simp only [adjustedPayment_apply, linearPolicyPayment_apply, add_sub_cancel_right,
    mitigatesCost_iff] at hi ⊢
  exact mul_neg_of_pos_of_neg hr hi

/-- Any uniform linear payment rule with nonnegative volumetric rate satisfies weak
cost-mitigation reward. -/
theorem isWeakCostMitigatingRewardRule_linearPolicyPayment (fixedShare : ℝ) {rate : ℝ}
    (hr : 0 ≤ rate) {H : ℕ} (z : Fin H → ℝ) :
    IsWeakCostMitigatingRewardRule fixedShare z
      (fun i => linearPolicyPayment fixedShare rate (z i)) := by
  intro i hi
  simp only [adjustedPayment_apply, linearPolicyPayment_apply, add_sub_cancel_right,
    mitigatesCost_iff] at hi ⊢
  exact mul_nonpos_of_nonneg_of_nonpos hr hi.le

/-- A uniform linear payment rule with fixed share $\pi^0 / H$ ($H \neq 0$) is profit-neutral
whenever the rate matches $\pi^+$ on net-consuming aggregates and $\pi^-$ on net-producing
aggregates. -/
theorem isProfitNeutralRule_linearPolicyPayment {π : NemTariff} {H : ℕ} (hH : H ≠ 0) {rate : ℝ}
    {z : Fin H → ℝ} (hpos : 0 < ∑ i, z i → rate = π.buyRate)
    (hneg : ∑ i, z i < 0 → rate = π.sellRate) :
    IsProfitNeutralRule π z (fun i => linearPolicyPayment (π.fixedCharge / H) rate (z i)) := by
  rw [isProfitNeutralRule_iff, operatorProfit_apply,
    sum_linearPolicyPayment hH π.fixedCharge rate z, sub_eq_zero]
  rcases lt_trichotomy (∑ i, z i) 0 with hlt | heq | hgt
  · rw [hneg hlt, communityPayment_of_nonpos π hlt.le]
  · rw [heq, mul_zero, zero_add, communityPayment_zero]
  · rw [hpos hgt, communityPayment_of_nonneg π hgt.le]

/-! ### Benchmark Instantiation and Non-Vacuity Witness -/

/-- Canonical three-member community benchmark tariff ($\pi^+ = 3/10$, $\pi^- = 1/10$,
$\pi^0 = 6$) and net-zero zone Dynamic NEM policy ($\pi^z = 2/10$, $\pi^0_c = 2$) are jointly
admissible and satisfy strict cost-causation compliance on a balanced three-member net
consumption vector $(2, 0, -2)$. -/
theorem exists_benchmark_costCausationCompliant :
    let π : NemTariff := { buyRate := 3 / 10, sellRate := 1 / 10, fixedCharge := 6 }
    let πc := DynamicNemPolicy.ofRates π 3 (2 / 10)
    let z : Fin 3 → ℝ := fun i => match i with | 0 => 2 | 1 => 0 | 2 => -2
    let pay : Fin 3 → ℝ := fun i => linearPolicyPayment πc.memberFixedCharge πc.netZeroRate (z i)
    let sComm : Fin 3 → ℝ := fun i => match i with | 0 => 10 | 1 => 8 | 2 => 9
    let sBench : Fin 3 → ℝ := fun i => match i with | 0 => 9 | 1 => 8 | 2 => 8
    π.IsAdmissible ∧ πc.IsAdmissible ∧
      IsCostCausationCompliant π πc.memberFixedCharge sComm sBench z pay := by
  dsimp only
  set π : NemTariff := { buyRate := 3 / 10, sellRate := 1 / 10, fixedCharge := 6 }
  set πc := DynamicNemPolicy.ofRates π 3 (2 / 10)
  set z : Fin 3 → ℝ := fun i => match i with | 0 => 2 | 1 => 0 | 2 => -2
  set pay : Fin 3 → ℝ := fun i => linearPolicyPayment πc.memberFixedCharge πc.netZeroRate (z i)
  set sComm : Fin 3 → ℝ := fun i => match i with | 0 => 10 | 1 => 8 | 2 => 9
  set sBench : Fin 3 → ℝ := fun i => match i with | 0 => 9 | 1 => 8 | 2 => 8
  have hπ : π.IsAdmissible := by
    simp only [NemTariff.isAdmissible_iff, π]
    norm_num
  have hπc : πc.IsAdmissible :=
    DynamicNemPolicy.isAdmissible_ofRates hπ 3 (by simp [π]; norm_num) (by simp [π]; norm_num)
  have hz_sum : ∑ i, z i = 0 := by
    simp [Fin.sum_univ_three, z]
  have h_ir : IsIndividuallyRational sComm sBench := by
    intro i
    fin_cases i <;> simp [sComm, sBench] <;> norm_num
  have h_pn : IsProfitNeutralRule π z pay := by
    simpa [pay, πc] using isProfitNeutralRule_linearPolicyPayment (by decide : (3 : ℕ) ≠ 0)
      (fun h => absurd hz_sum h.ne') (fun h => absurd hz_sum h.ne)
  have h_eq : IsEquitableRule z pay :=
    isEquitableRule_linearPolicyPayment πc.memberFixedCharge πc.netZeroRate z
  have h_mono : IsAdjustedMonotonicRule πc.memberFixedCharge z pay :=
    isAdjustedMonotonicRule_linearPolicyPayment πc.memberFixedCharge
      (by simp [πc]; norm_num) z
  have h_pen : IsCostCausingPenaltyRule πc.memberFixedCharge z pay :=
    isCostCausingPenaltyRule_linearPolicyPayment πc.memberFixedCharge (by simp [πc]) z
  have h_rew : IsCostMitigatingRewardRule πc.memberFixedCharge z pay :=
    isCostMitigatingRewardRule_linearPolicyPayment πc.memberFixedCharge (by simp [πc]) z
  exact ⟨hπ, hπc, h_ir, h_pn, h_eq, h_mono, h_pen, h_rew⟩

end Papers.arxiv_2211_09360

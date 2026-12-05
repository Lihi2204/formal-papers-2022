module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "Quantification of Market Power Mitigation via Efficient Aggregation of Distributed
   Energy Resources", arXiv:2209.07020, https://arxiv.org/abs/2209.07020. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07020.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No-Participation Truthful Equilibrium and Aggregate Consumption Utility (`arxiv-2209.07020`)

Formalization of Section IV.A and the aggregate consumption utility and entry-threshold theory
of Section IV.B from `arXiv:2209.07020` (with proofs from the appendix).

## Main declarations

- `PowerMarket.noPartProsumerDemand`, `PowerMarket.activeProsumersAtPrice`: optimal prosumer
  response and active set $\mathcal{S}(\lambda) = \{i \mid 2 a_i C_i + b_i > \lambda\}$.
- `PowerMarket.IsTruthfulNoPartFeasible`, `PowerMarket.IsTruthfulNoPartKKT`,
  `PowerMarket.truthfulNoPart_optimal`, `PowerMarket.truthfulNoPart_kkt`,
  `PowerMarket.eq_truthfulNoPart_of_kkt`, `PowerMarket.welfareTruthfulNoPart_eq`: truthful
  no-participation optimality, KKT conditions, and closed-form welfare $\mathcal{W}^{TN}$.
- `PowerMarket.totalDemandAtPrice`, `PowerMarket.noPartClearingPrice`,
  `PowerMarket.noPartOptAllocation`, `PowerMarket.noPartAggUtility`: continuous, strictly
  decreasing clearing price $\lambda(y)$ for $y \ge 0$, inverse demand formula
  `noPartClearingPrice_eq_priceCurveNoPart`, and variational attainment of $u(C + y)$.
- `PowerMarket.noPartOptAllocation_pos_iff_supplyThreshold_lt`: entry-threshold equivalence
  $z_i(y) > 0 \iff y > y^i$, both order-invariantly and under a decreasing permutation
  (`Tuple.sortDesc`).
- `PowerMarket.hasDerivWithinAt_noPartAggUtility`, `PowerMarket.continuousOn_noPartAggUtility`,
  `PowerMarket.hasDerivAt_noPartAggUtility`: continuity on $[0, \infty)$ and differentiability
  of $u(C + y)$.

## Source correspondence

- `\label{eq:disn}` (`CDC22-arXiv.tex:347-355`): `noPartProsumerDemand`,
  `activeProsumersAtPrice`, `exists_perm_antitone_marginalAtCapacity`.
- `\label{eq:sopn}`, `\label{prop:power1n}` (`CDC22-arXiv.tex:362-394`), `\label{eq:wkktn}`
  (`appendix.tex:99-131`), `\label{fig:sw}` (`CDC22-arXiv.tex:467-468`):
  `IsTruthfulNoPartFeasible`, `IsTruthfulNoPartKKT`, `truthfulNoPart_optimal`,
  `truthfulNoPart_kkt`, `eq_truthfulNoPart_of_kkt`, `welfareTruthfulNoPart_eq`.
- `\label{eq:uc+yn}`, `\label{lem:ucondiff}` (`CDC22-arXiv.tex:411-418`,
  `appendix.tex:135-205`): `noPartClearingPrice`, `noPartOptAllocation`, `noPartAggUtility`,
  `noPartOptAllocation_isMaxOn`, `continuousOn_noPartAggUtility`,
  `hasDerivWithinAt_noPartAggUtility`, `hasDerivAt_noPartAggUtility`,
  `noPartClearingPrice_eq_priceCurveNoPart`.
- `\label{lem:yi}` (`CDC22-arXiv.tex:449-459`, `appendix.tex:174-190`):
  `noPartOptAllocation_pos_iff_supplyThreshold_lt`,
  `noPartOptAllocation_pos_iff_prefix_lt_of_antitone`.
-/

namespace Papers.arxiv_2209_07020

public section

noncomputable section

open scoped BigOperators

namespace PowerMarket

variable {n N : ℕ} (M : PowerMarket n N)

/-! ### 1. No-Participation Prosumer Optimization -/

/-- Optimal no-participation purchase `z_i(λ) = [(2 a_i C_i + b_i - λ) / (-2 a_i)]^+` at `λ`. -/
def noPartProsumerDemand (lam : ℝ) (i : Fin n) : ℝ :=
  max ((M.marginalAtCapacity i - lam) * M.sensitivity i) 0

theorem noPartProsumerDemand_def :
    M.noPartProsumerDemand =
      fun lam i ↦ max ((M.marginalAtCapacity i - lam) * M.sensitivity i) 0 := by rfl

@[simp]
theorem noPartProsumerDemand_apply (lam : ℝ) (i : Fin n) :
    M.noPartProsumerDemand lam i =
      max ((M.marginalAtCapacity i - lam) * M.sensitivity i) 0 := by rfl

theorem noPartProsumerDemand_nonneg (lam : ℝ) (i : Fin n) :
    0 ≤ M.noPartProsumerDemand lam i := by
  rw [noPartProsumerDemand_apply]; exact le_max_right _ _

theorem noPartProsumerDemand_eq_formula (lam : ℝ) {i : Fin n} (ha : M.a i ≠ 0) :
    M.noPartProsumerDemand lam i = max (-M.C i + (lam - M.b i) / (2 * M.a i)) 0 := by
  rw [noPartProsumerDemand_apply, marginalAtCapacity_apply, sensitivity_apply]
  congr 1; field_simp [ha]; ring

theorem noPartProsumerDemand_alpha {i : Fin n} (ha : M.a i ≠ 0) :
    M.noPartProsumerDemand M.α i = M.zTruthfulNoPart i := by
  rw [noPartProsumerDemand_apply, zTruthfulNoPart_apply, M.zTruthfulFull_eq_sensitivity_mul ha]

theorem noPartProsumerDemand_antitone {i : Fin n} (ha : M.a i < 0) :
    Antitone (fun lam ↦ M.noPartProsumerDemand lam i) := fun _ _ hle ↦ by
  dsimp only; rw [noPartProsumerDemand_apply, noPartProsumerDemand_apply]
  exact max_le_max_right 0
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hle _) (le_of_lt (M.sensitivity_pos ha)))

theorem noPartProsumerDemand_pos_iff (lam : ℝ) {i : Fin n} (ha : M.a i < 0) :
    0 < M.noPartProsumerDemand lam i ↔ lam < M.marginalAtCapacity i := by
  have hs := M.sensitivity_pos ha; rw [noPartProsumerDemand_apply, lt_max_iff]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ by linarith [(mul_pos_iff_of_pos_right hs).mp h1])
    (fun h2 ↦ absurd h2 (lt_irrefl 0)), fun h ↦ Or.inl (mul_pos (sub_pos.mpr h) hs)⟩

/-- Global optimality of `noPartProsumerDemand M lam i` for `max_{z ≥ 0} u_i(C_i + z) - λ z`. -/
theorem noPartProsumerDemand_optimal (lam : ℝ) {i : Fin n} (ha : M.a i < 0) {z : ℝ} (hz : 0 ≤ z) :
    M.prosumerUtility i (M.C i + z) - lam * z ≤
      M.prosumerUtility i (M.C i + M.noPartProsumerDemand lam i) -
        lam * M.noPartProsumerDemand lam i := by
  have hrew : ∀ w : ℝ, M.prosumerUtility i (M.C i + w) - lam * w =
      M.prosumerUtility i (M.C i) + (M.a i * w ^ 2 + (M.marginalAtCapacity i - lam) * w) := by
    intro w; rw [prosumerUtility_apply, prosumerUtility_apply, marginalAtCapacity_apply]; ring
  rw [hrew z, hrew (M.noPartProsumerDemand lam i), noPartProsumerDemand_apply]
  have ha0 := ne_of_lt ha
  have hstat : 2 * M.a i * ((M.marginalAtCapacity i - lam) * M.sensitivity i) +
      (M.marginalAtCapacity i - lam) = 0 := by
    rw [sensitivity_apply]; field_simp [ha0]; ring
  exact add_le_add (le_refl _) (quadratic_le_max_nonneg ha hstat hz)

theorem noPartProsumerDemand_isMaxOn (lam : ℝ) {i : Fin n} (ha : M.a i < 0) :
    IsMaxOn (fun z ↦ M.prosumerUtility i (M.C i + z) - lam * z)
      (Set.Ici 0) (M.noPartProsumerDemand lam i) :=
  fun _ hz ↦ M.noPartProsumerDemand_optimal lam ha hz

/-- Set `𝒮(λ) = {i | 2 a_i C_i + b_i > λ}` of prosumers purchasing strictly positively at `λ`. -/
def activeProsumersAtPrice (lam : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i ↦ lam < M.marginalAtCapacity i)

theorem activeProsumersAtPrice_def (lam : ℝ) :
    M.activeProsumersAtPrice lam =
      @Finset.filter (Fin n) (fun i ↦ lam < M.marginalAtCapacity i) (Classical.decPred _)
        Finset.univ := by rfl

@[simp]
theorem mem_activeProsumersAtPrice_iff (lam : ℝ) (i : Fin n) :
    i ∈ M.activeProsumersAtPrice lam ↔ lam < M.marginalAtCapacity i := by
  classical simp [activeProsumersAtPrice_def]

theorem mem_activeProsumersAtPrice_iff_demand_pos (lam : ℝ) {i : Fin n} (ha : M.a i < 0) :
    i ∈ M.activeProsumersAtPrice lam ↔ 0 < M.noPartProsumerDemand lam i := by
  rw [mem_activeProsumersAtPrice_iff, M.noPartProsumerDemand_pos_iff lam ha]

theorem noPartProsumerDemand_pos_of_le_of_antitone (lam : ℝ)
    (hanti : Antitone M.marginalAtCapacity) (ha : ∀ k, M.a k < 0) {i i' : Fin n} (hle : i ≤ i')
    (hpos : 0 < M.noPartProsumerDemand lam i') : 0 < M.noPartProsumerDemand lam i := by
  rw [M.noPartProsumerDemand_pos_iff lam (ha i)]
  rw [M.noPartProsumerDemand_pos_iff lam (ha i')] at hpos
  exact lt_of_lt_of_le hpos (hanti hle)

/-! ### 2. Truthful No-Participation Economic Dispatch -/

/-- Feasibility of `(z, y)` for the truthful no-participation economic dispatch problem. -/
def IsTruthfulNoPartFeasible (M : PowerMarket n N) (z : Fin n → ℝ) (y : Fin N → ℝ) : Prop :=
  let _ := M
  (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j : Fin N, y j = ∑ i : Fin n, z i

theorem isTruthfulNoPartFeasible_def (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.IsTruthfulNoPartFeasible z y =
      ((∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j : Fin N, y j = ∑ i : Fin n, z i) := by rfl

@[simp]
theorem isTruthfulNoPartFeasible_iff (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.IsTruthfulNoPartFeasible z y ↔
      (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ ∑ j : Fin N, y j = ∑ i : Fin n, z i := by
  rw [isTruthfulNoPartFeasible_def]

/-- KKT optimality system for the truthful no-participation economic dispatch problem. -/
def IsTruthfulNoPartKKT (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (μ : Fin n → ℝ) (ν : Fin N → ℝ) : Prop :=
  (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + μ i = 0) ∧
    (∀ j, -M.α + lam + ν j = 0) ∧ lam * (∑ j : Fin N, y j - ∑ i : Fin n, z i) = 0 ∧
    (∀ i, μ i * z i = 0) ∧ (∀ j, ν j * y j = 0) ∧ ∑ j : Fin N, y j - ∑ i : Fin n, z i = 0 ∧
    (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j)

theorem isTruthfulNoPartKKT_def (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (μ : Fin n → ℝ) (ν : Fin N → ℝ) :
    M.IsTruthfulNoPartKKT z y lam μ ν =
      ((∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + μ i = 0) ∧
        (∀ j, -M.α + lam + ν j = 0) ∧ lam * (∑ j : Fin N, y j - ∑ i : Fin n, z i) = 0 ∧
        (∀ i, μ i * z i = 0) ∧ (∀ j, ν j * y j = 0) ∧ ∑ j : Fin N, y j - ∑ i : Fin n, z i = 0 ∧
        (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j)) := by rfl

private lemma zTruthfulFull_nonpos_of_le {i : Fin n} (ha : M.a i < 0)
    (hle : M.marginalAtCapacity i ≤ M.α) : M.zTruthfulFull i ≤ 0 :=
  not_lt.mp fun hlt ↦ not_lt.mpr hle ((M.zTruthfulFull_pos_iff ha).mp hlt)

theorem totalSupplyTruthfulNoPart_pos (h : M.IsAdmissible) : 0 < M.totalSupplyTruthfulNoPart := by
  obtain ⟨i₀, hi₀⟩ := h.exists_marginalAtCapacity_gt
  have hpos : 0 < M.zTruthfulNoPart i₀ := by
    rw [zTruthfulNoPart_apply, lt_max_iff]
    exact Or.inl ((M.zTruthfulFull_pos_iff (h.a_neg i₀)).mpr hi₀)
  rw [totalSupplyTruthfulNoPart_def]
  exact Finset.sum_pos' (fun i _ ↦ M.zTruthfulNoPart_nonneg i) ⟨i₀, Finset.mem_univ _, hpos⟩

theorem yTruthfulNoPart_pos (h : M.IsAdmissible) (j : Fin N) : 0 < M.yTruthfulNoPart j := by
  rw [yTruthfulNoPart_apply]
  exact div_pos (M.totalSupplyTruthfulNoPart_pos h) (Nat.cast_pos.mpr h.N_pos)

theorem truthfulNoPart_feasible (h : M.IsAdmissible) :
    M.IsTruthfulNoPartFeasible M.zTruthfulNoPart M.yTruthfulNoPart := by
  rw [isTruthfulNoPartFeasible_iff]
  refine ⟨M.zTruthfulNoPart_nonneg, fun j ↦ le_of_lt (M.yTruthfulNoPart_pos h j), ?_⟩
  rw [M.sum_yTruthfulNoPart h.N_pos, totalSupplyTruthfulNoPart_def]

/-- Under `IsAdmissible`, `(z^{TN}, y^{TN})` globally maximizes social welfare over all feasible
no-participation allocations. -/
theorem truthfulNoPart_optimal (h : M.IsAdmissible) {z : Fin n → ℝ} {y : Fin N → ℝ}
    (hfeas : M.IsTruthfulNoPartFeasible z y) : M.socialWelfare z y ≤ M.welfareTruthfulNoPart := by
  rw [isTruthfulNoPartFeasible_iff] at hfeas; rcases hfeas with ⟨hz, _, hbal⟩
  have hcost : ∀ (z' : Fin n → ℝ) (y' : Fin N → ℝ), ∑ j : Fin N, y' j = ∑ i : Fin n, z' i →
      M.socialWelfare z' y' = ∑ i : Fin n, (M.prosumerUtility i (M.C i + z' i) - M.α * z' i) := by
    intro z' y' hsum
    rw [socialWelfare_apply, totalProsumerUtility_apply, totalGeneratorCost_apply]
    simp_rw [generatorCost_apply]
    rw [← Finset.mul_sum, hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [welfareTruthfulNoPart_def, hcost z y hbal, hcost M.zTruthfulNoPart M.yTruthfulNoPart
    (by rw [M.sum_yTruthfulNoPart h.N_pos, totalSupplyTruthfulNoPart_def])]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← M.noPartProsumerDemand_alpha (h.a_ne_zero i)]
  exact M.noPartProsumerDemand_optimal M.α (h.a_neg i) (hz i)

theorem truthfulNoPart_isMaxOn (h : M.IsAdmissible) :
    IsMaxOn (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦ M.socialWelfare p.1 p.2)
      {p | M.IsTruthfulNoPartFeasible p.1 p.2} (M.zTruthfulNoPart, M.yTruthfulNoPart) := by
  intro p hp; dsimp only; rw [← M.welfareTruthfulNoPart_def]; exact M.truthfulNoPart_optimal h hp

/-- Existence of KKT multipliers witnessing optimality at `(z^{TN}, y^{TN}, λ^{TN})`. -/
theorem truthfulNoPart_kkt (h : M.IsAdmissible) :
    ∃ (μ : Fin n → ℝ) (ν : Fin N → ℝ),
      M.IsTruthfulNoPartKKT M.zTruthfulNoPart M.yTruthfulNoPart M.priceTruthful μ ν := by
  refine ⟨fun i ↦ max (M.α - M.marginalAtCapacity i) 0, fun _ ↦ 0, ?_⟩
  rw [isTruthfulNoPartKKT_def, priceTruthful_def]
  have hbal : ∑ j : Fin N, M.yTruthfulNoPart j - ∑ i : Fin n, M.zTruthfulNoPart i = 0 := by
    rw [M.sum_yTruthfulNoPart h.N_pos, totalSupplyTruthfulNoPart_def, sub_self]
  refine ⟨fun i ↦ ?_, fun _ ↦ by ring, by rw [hbal, mul_zero], fun i ↦ ?_,
    fun _ ↦ zero_mul _, hbal, M.zTruthfulNoPart_nonneg,
    fun j ↦ le_of_lt (M.yTruthfulNoPart_pos h j), le_of_lt h.α_pos,
    fun _ ↦ le_max_right _ _, fun _ ↦ le_refl 0⟩
  · by_cases hi : M.α < M.marginalAtCapacity i
    · have hzp := (M.zTruthfulFull_pos_iff (h.a_neg i)).mpr hi
      rw [zTruthfulNoPart_apply, max_eq_left (le_of_lt hzp), max_eq_right (by linarith),
        zTruthfulFull_apply]; have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
    · rw [not_lt] at hi
      rw [zTruthfulNoPart_apply, max_eq_right (M.zTruthfulFull_nonpos_of_le (h.a_neg i) hi),
        max_eq_left (sub_nonneg.mpr hi), marginalAtCapacity_apply]; ring
  · by_cases hi : M.α < M.marginalAtCapacity i
    · rw [max_eq_right (by linarith), zero_mul]
    · rw [not_lt] at hi
      rw [zTruthfulNoPart_apply,
        max_eq_right (M.zTruthfulFull_nonpos_of_le (h.a_neg i) hi), mul_zero]

/-- Converse KKT characterization: any KKT tuple for `IsTruthfulNoPartKKT` with positive
generator outputs satisfies `λ = λ^{TN}`, `z = z^{TN}`, and (for uniform `y`) `y = y^{TN}`. -/
theorem eq_truthfulNoPart_of_kkt (h : M.IsAdmissible) {z : Fin n → ℝ} {y : Fin N → ℝ}
    {lam : ℝ} {μ : Fin n → ℝ} {ν : Fin N → ℝ} (hkkt : M.IsTruthfulNoPartKKT z y lam μ ν)
    (hy_pos : ∀ j, 0 < y j) : lam = M.priceTruthful ∧ z = M.zTruthfulNoPart ∧
      ((∀ j j', y j = y j') → y = M.yTruthfulNoPart) := by
  rw [isTruthfulNoPartKKT_def] at hkkt
  rcases hkkt with ⟨hstat, hgen, _, hcompz, hcompy, hbal, hz0, _, _, hμ0, _⟩
  let j₀ : Fin N := ⟨0, h.N_pos⟩
  have hν0 : ν j₀ = 0 := (mul_eq_zero.mp (hcompy j₀)).resolve_right (ne_of_gt (hy_pos j₀))
  have hlam : lam = M.α := by linarith [hgen j₀]
  have hz_eq : z = M.zTruthfulNoPart := by
    ext i; have ha0 := h.a_ne_zero i
    have hsi : 2 * M.a i * (M.C i + z i) + M.b i - M.α + μ i = 0 := by simpa [hlam] using hstat i
    rcases lt_or_eq_of_le (hz0 i) with hzi | hzi
    · have hμi : μ i = 0 := (mul_eq_zero.mp (hcompz i)).resolve_right (ne_of_gt hzi)
      have hzfull : z i = M.zTruthfulFull i := by
        rw [zTruthfulFull_apply]; field_simp [ha0]; linarith
      rw [zTruthfulNoPart_apply, ← hzfull, max_eq_left (le_of_lt hzi)]
    · rw [← hzi, add_zero] at hsi
      have hmar : M.marginalAtCapacity i ≤ M.α := by rw [marginalAtCapacity_apply]; linarith [hμ0 i]
      rw [← hzi, zTruthfulNoPart_apply,
        max_eq_right (M.zTruthfulFull_nonpos_of_le (h.a_neg i) hmar)]
  refine ⟨by rw [hlam, priceTruthful_def], hz_eq, fun hyunif ↦ ?_⟩; ext j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.N_pos)
  have hsumy : ∑ k : Fin N, y k = (N : ℝ) * y j := by
    calc ∑ k : Fin N, y k = ∑ _k : Fin N, y j := Finset.sum_congr rfl fun k _ ↦ hyunif k j
      _ = (N : ℝ) * y j := by simp [nsmul_eq_mul]
  have hsumz : ∑ k : Fin N, y k = M.totalSupplyTruthfulNoPart := by
    rw [sub_eq_zero.mp hbal, hz_eq, totalSupplyTruthfulNoPart_def]
  rw [yTruthfulNoPart_apply]; field_simp [hN0]; linarith

/-- Closed-form expression for truthful no-participation optimal social welfare `𝒲^{TN}`. -/
theorem welfareTruthfulNoPart_eq (h : M.IsAdmissible) :
    M.welfareTruthfulNoPart =
      ∑ i ∈ M.activeProsumersAtPrice M.α, (M.α * M.C i - (M.b i - M.α) ^ 2 / (4 * M.a i)) +
      ∑ i ∈ Finset.univ \ M.activeProsumersAtPrice M.α, (M.a i * M.C i ^ 2 + M.b i * M.C i) := by
  rw [welfareTruthfulNoPart_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply]; simp_rw [generatorCost_apply]
  rw [← Finset.mul_sum, M.sum_yTruthfulNoPart h.N_pos, totalSupplyTruthfulNoPart_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sdiff (Finset.subset_univ (M.activeProsumersAtPrice M.α)), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_activeProsumersAtPrice_iff] at hi
    have hzp := (M.zTruthfulFull_pos_iff (h.a_neg i)).mpr hi
    rw [zTruthfulNoPart_apply, max_eq_left (le_of_lt hzp), zTruthfulFull_apply,
      prosumerUtility_apply]; have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : M.marginalAtCapacity i ≤ M.α := by
      have hnot := (Finset.mem_sdiff.mp hi).2; rwa [mem_activeProsumersAtPrice_iff, not_lt] at hnot
    rw [zTruthfulNoPart_apply, max_eq_right (M.zTruthfulFull_nonpos_of_le (h.a_neg i) hle),
      add_zero, mul_zero, sub_zero, prosumerUtility_apply]

/-! ### 3. Aggregate Demand Curve, Market-Clearing Price, and `u(C + y)` (`eq:uc+yn`) -/

/-- Aggregate no-participation demand `∑_i [(2 a_i C_i + b_i - λ) / (-2 a_i)]^+` at price `λ`. -/
def totalDemandAtPrice (lam : ℝ) : ℝ := ∑ i : Fin n, M.noPartProsumerDemand lam i

theorem totalDemandAtPrice_def :
    M.totalDemandAtPrice = fun lam ↦ ∑ i : Fin n, M.noPartProsumerDemand lam i := by rfl

@[simp]
theorem totalDemandAtPrice_apply (lam : ℝ) :
    M.totalDemandAtPrice lam = ∑ i : Fin n, M.noPartProsumerDemand lam i := by rfl

theorem totalDemandAtPrice_nonneg (lam : ℝ) : 0 ≤ M.totalDemandAtPrice lam := by
  rw [totalDemandAtPrice_apply]
  exact Finset.sum_nonneg fun i _ ↦ M.noPartProsumerDemand_nonneg lam i

theorem continuous_totalDemandAtPrice : Continuous M.totalDemandAtPrice := by
  rw [totalDemandAtPrice_def]
  have hcont : Continuous (∑ i : Fin n, fun lam : ℝ ↦ M.noPartProsumerDemand lam i) :=
    Finset.sum_induction _ (fun g : ℝ → ℝ ↦ Continuous g) (fun _ _ hg hh ↦ hg.add hh)
      continuous_const fun i _ ↦ by
        simp_rw [noPartProsumerDemand_apply]
        exact ((continuous_const.sub continuous_id).mul continuous_const).max continuous_const
  have hfn : (fun lam ↦ ∑ i : Fin n, M.noPartProsumerDemand lam i) =
      ∑ i : Fin n, fun lam : ℝ ↦ M.noPartProsumerDemand lam i := by ext lam; simp
  rwa [hfn]

theorem totalDemandAtPrice_antitone (ha : ∀ i, M.a i < 0) : Antitone M.totalDemandAtPrice := by
  intro _ _ hle; rw [totalDemandAtPrice_apply, totalDemandAtPrice_apply]
  exact Finset.sum_le_sum fun i _ ↦ M.noPartProsumerDemand_antitone (ha i) hle

theorem totalDemandAtPrice_strictAnti (ha : ∀ i, M.a i < 0) {lam₁ lam₂ : ℝ}
    (hlt : lam₁ < lam₂) (hbound : ∃ i, lam₂ ≤ M.marginalAtCapacity i) :
    M.totalDemandAtPrice lam₂ < M.totalDemandAtPrice lam₁ := by
  obtain ⟨i₀, hi₀⟩ := hbound; rw [totalDemandAtPrice_apply, totalDemandAtPrice_apply]
  refine Finset.sum_lt_sum (fun i _ ↦ M.noPartProsumerDemand_antitone (ha i) (le_of_lt hlt))
    ⟨i₀, Finset.mem_univ _, ?_⟩
  have hs := M.sensitivity_pos (ha i₀)
  have h1 := mul_nonneg (sub_nonneg.mpr hi₀) (le_of_lt hs)
  have h2 := mul_lt_mul_of_pos_right (sub_lt_sub_left hlt (M.marginalAtCapacity i₀)) hs
  rw [noPartProsumerDemand_apply, noPartProsumerDemand_apply, max_eq_left h1,
    max_eq_left (le_of_lt (lt_of_le_of_lt h1 h2))]; exact h2

theorem totalDemandAtPrice_eq_zero_iff (ha : ∀ i, M.a i < 0) (lam : ℝ) :
    M.totalDemandAtPrice lam = 0 ↔ ∀ i, M.marginalAtCapacity i ≤ lam := by
  rw [totalDemandAtPrice_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ M.noPartProsumerDemand_nonneg lam i)]
  refine ⟨fun hz i ↦ ?_, fun hle i _ ↦ ?_⟩
  · have hi := hz i (Finset.mem_univ i); rw [noPartProsumerDemand_apply, max_eq_right_iff] at hi
    linarith [nonpos_of_mul_nonpos_left hi (M.sensitivity_pos (ha i))]
  · rw [noPartProsumerDemand_apply]
    exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle i))
      (le_of_lt (M.sensitivity_pos (ha i))))

theorem totalDemandAtPrice_marginalAtCapacity (i : Fin n) :
    M.totalDemandAtPrice (M.marginalAtCapacity i) = M.supplyThreshold i := by
  rw [totalDemandAtPrice_apply, supplyThreshold_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [noPartProsumerDemand_apply, sensitivity_apply, one_div, div_eq_mul_inv, neg_inv]

theorem totalDemandAtPrice_alpha (ha : ∀ i, M.a i ≠ 0) :
    M.totalDemandAtPrice M.α = M.totalSupplyTruthfulNoPart := by
  rw [totalDemandAtPrice_apply, totalSupplyTruthfulNoPart_def]
  exact Finset.sum_congr rfl fun i _ ↦ M.noPartProsumerDemand_alpha (ha i)

/-- For every `y ≥ 0`, there exists a clearing price `λ` bounded above by
`max_i (2 a_i C_i + b_i)` satisfying `totalDemandAtPrice M λ = y`. -/
theorem exists_clearingPrice (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y) :
    ∃ lam : ℝ, (∃ i, lam ≤ M.marginalAtCapacity i) ∧ M.totalDemandAtPrice lam = y := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ M.marginalAtCapacity ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let v₀ : ℝ := M.marginalAtCapacity i₀; let lamLo : ℝ := v₀ - y / M.sensitivity i₀
  have hs := M.sensitivity_pos (ha i₀)
  have hlo : lamLo ≤ v₀ := by linarith [div_nonneg hy (le_of_lt hs)]
  have hdLo : y ≤ M.totalDemandAtPrice lamLo := by
    have hterm : y ≤ M.noPartProsumerDemand lamLo i₀ := by
      rw [noPartProsumerDemand_apply]
      have hcalc : (v₀ - lamLo) * M.sensitivity i₀ = y := by
        dsimp [lamLo]; have hs0 := ne_of_gt hs; field_simp [hs0]; ring
      rw [show M.marginalAtCapacity i₀ = v₀ from rfl, hcalc]; exact le_max_left _ _
    rw [totalDemandAtPrice_apply]
    exact le_trans hterm (Finset.single_le_sum (fun i _ ↦ M.noPartProsumerDemand_nonneg lamLo i)
      (Finset.mem_univ i₀))
  have hdHi : M.totalDemandAtPrice v₀ = 0 :=
    (M.totalDemandAtPrice_eq_zero_iff ha v₀).mpr fun i ↦ hi₀ i (Finset.mem_univ i)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlo
    M.continuous_totalDemandAtPrice.continuousOn (by rw [hdHi]; exact ⟨hy, hdLo⟩)
  exact ⟨lam, ⟨i₀, hlam_mem.2⟩, hlam_eq⟩

private lemma exists_clearingPrice_aux (y : ℝ) :
    ∃ lam : ℝ, (0 < n ∧ (∀ i, M.a i < 0) ∧ 0 ≤ y →
      (∃ i, lam ≤ M.marginalAtCapacity i) ∧ M.totalDemandAtPrice lam = y) := by
  by_cases h : 0 < n ∧ (∀ i, M.a i < 0) ∧ 0 ≤ y
  · obtain ⟨lam, hlam⟩ := M.exists_clearingPrice h.1 h.2.1 h.2.2; exact ⟨lam, fun _ ↦ hlam⟩
  · exact ⟨0, fun h' ↦ absurd h' h⟩

/-- Market-clearing price `λ(y)` inverting `totalDemandAtPrice M λ = y` for `y ≥ 0`. -/
def noPartClearingPrice (y : ℝ) : ℝ := Classical.choose (exists_clearingPrice_aux M y)

private lemma noPartClearingPrice_spec (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y) :
    (∃ i, M.noPartClearingPrice y ≤ M.marginalAtCapacity i) ∧
      M.totalDemandAtPrice (M.noPartClearingPrice y) = y :=
  Classical.choose_spec (exists_clearingPrice_aux M y) ⟨hn, ha, hy⟩

theorem noPartClearingPrice_le_exists (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y) :
    ∃ i, M.noPartClearingPrice y ≤ M.marginalAtCapacity i :=
  (M.noPartClearingPrice_spec hn ha hy).1

theorem totalDemandAtPrice_noPartClearingPrice (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) : M.totalDemandAtPrice (M.noPartClearingPrice y) = y :=
  (M.noPartClearingPrice_spec hn ha hy).2

theorem noPartClearingPrice_eq_of_totalDemandAtPrice_eq (ha : ∀ i, M.a i < 0)
    {lam y : ℝ} (hbound : ∃ i, lam ≤ M.marginalAtCapacity i) (hd : M.totalDemandAtPrice lam = y) :
    M.noPartClearingPrice y = lam := by
  obtain ⟨i₀, hi₀⟩ := hbound
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hy : 0 ≤ y := by rw [← hd]; exact M.totalDemandAtPrice_nonneg lam
  have hspec := M.totalDemandAtPrice_noPartClearingPrice hn ha hy
  have hle := M.noPartClearingPrice_le_exists hn ha hy
  rcases lt_trichotomy (M.noPartClearingPrice y) lam with hlt | heq | hgt
  · linarith [M.totalDemandAtPrice_strictAnti ha hlt ⟨i₀, hi₀⟩]
  · exact heq
  · linarith [M.totalDemandAtPrice_strictAnti ha hgt hle]

theorem noPartClearingPrice_zero_isGreatest (hn : 0 < n) (ha : ∀ i, M.a i < 0) (i : Fin n) :
    M.marginalAtCapacity i ≤ M.noPartClearingPrice 0 :=
  (M.totalDemandAtPrice_eq_zero_iff ha (M.noPartClearingPrice 0)).mp
    (M.totalDemandAtPrice_noPartClearingPrice hn ha (le_refl 0)) i

theorem noPartClearingPrice_le_zero_eval (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) : M.noPartClearingPrice y ≤ M.noPartClearingPrice 0 := by
  obtain ⟨i, hi⟩ := M.noPartClearingPrice_le_exists hn ha hy
  exact le_trans hi (M.noPartClearingPrice_zero_isGreatest hn ha i)

theorem noPartClearingPrice_lt_exists_of_pos (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 < y) : ∃ i, M.noPartClearingPrice y < M.marginalAtCapacity i := by
  by_contra h; push Not at h
  have hz := (M.totalDemandAtPrice_eq_zero_iff ha (M.noPartClearingPrice y)).mpr h
  rw [M.totalDemandAtPrice_noPartClearingPrice hn ha (le_of_lt hy)] at hz; linarith

theorem noPartClearingPrice_strictAntiOn (hn : 0 < n) (ha : ∀ i, M.a i < 0) :
    StrictAntiOn M.noPartClearingPrice (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hle; rw [not_lt] at hle
  have hd := M.totalDemandAtPrice_antitone ha hle
  rw [M.totalDemandAtPrice_noPartClearingPrice hn ha hy₂,
    M.totalDemandAtPrice_noPartClearingPrice hn ha hy₁] at hd
  exact absurd hd (not_le.mpr hlt)

theorem noPartClearingPrice_antitoneOn (hn : 0 < n) (ha : ∀ i, M.a i < 0) :
    AntitoneOn M.noPartClearingPrice (Set.Ici 0) :=
  (M.noPartClearingPrice_strictAntiOn hn ha).antitoneOn

theorem continuousOn_noPartClearingPrice (hn : 0 < n) (ha : ∀ i, M.a i < 0) :
    ContinuousOn M.noPartClearingPrice (Set.Ici 0) := by
  intro y hy; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let lam : ℝ := M.noPartClearingPrice y
  have hanti_lt : ∀ {y' μ : ℝ}, 0 ≤ y' → y' < M.totalDemandAtPrice μ →
      μ < M.noPartClearingPrice y' := fun hy'0 hlt ↦ by
    by_contra hle; rw [not_lt] at hle; have hd := M.totalDemandAtPrice_antitone ha hle
    rw [M.totalDemandAtPrice_noPartClearingPrice hn ha hy'0] at hd; linarith
  have hanti_gt : ∀ {y' μ : ℝ}, 0 ≤ y' → M.totalDemandAtPrice μ < y' →
      M.noPartClearingPrice y' < μ := fun hy'0 hlt ↦ by
    by_contra hle; rw [not_lt] at hle; have hd := M.totalDemandAtPrice_antitone ha hle
    rw [M.totalDemandAtPrice_noPartClearingPrice hn ha hy'0] at hd; linarith
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with hy0 | hypos
  · have hy0' : y = 0 := hy0.symm; subst hy0'
    obtain ⟨i₀, hi₀⟩ := M.noPartClearingPrice_le_exists hn ha (le_refl 0)
    have hpos : 0 < M.totalDemandAtPrice (lam - ε) := by
      have hlt := M.totalDemandAtPrice_strictAnti ha (by linarith : lam - ε < lam) ⟨i₀, hi₀⟩
      linarith [M.totalDemandAtPrice_noPartClearingPrice hn ha (le_refl 0)]
    refine ⟨M.totalDemandAtPrice (lam - ε), hpos, fun y' hy' hdist ↦ ?_⟩
    have hy'0 : 0 ≤ y' := Set.mem_Ici.mp hy'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy'0] at hdist
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hanti_lt hy'0 hdist],
      by linarith [M.noPartClearingPrice_le_zero_eval hn ha hy'0]⟩
  · obtain ⟨i₀, hi₀⟩ := M.noPartClearingPrice_lt_exists_of_pos hn ha hypos
    let lamLo : ℝ := lam - ε; let lamHi : ℝ := min (M.marginalAtCapacity i₀) (lam + ε)
    have hlam_hi : lam < lamHi := lt_min hi₀ (by dsimp [lam]; linarith)
    have hdLo : y < M.totalDemandAtPrice lamLo := by
      have hlt := M.totalDemandAtPrice_strictAnti ha (by linarith : lamLo < lam) ⟨i₀, le_of_lt hi₀⟩
      rwa [M.totalDemandAtPrice_noPartClearingPrice hn ha (le_of_lt hypos)] at hlt
    have hdHi : M.totalDemandAtPrice lamHi < y := by
      have hlt := M.totalDemandAtPrice_strictAnti ha hlam_hi ⟨i₀, min_le_left _ _⟩
      rwa [M.totalDemandAtPrice_noPartClearingPrice hn ha (le_of_lt hypos)] at hlt
    let d := min (M.totalDemandAtPrice lamLo - y) (y - M.totalDemandAtPrice lamHi)
    refine ⟨d, lt_min (sub_pos.mpr hdLo) (sub_pos.mpr hdHi), fun y' hy' hdist ↦ ?_⟩
    have hy'0 : 0 ≤ y' := Set.mem_Ici.mp hy'; rw [Real.dist_eq, abs_lt] at hdist
    have hd1 : d ≤ M.totalDemandAtPrice lamLo - y := min_le_left _ _
    have hd2 : d ≤ y - M.totalDemandAtPrice lamHi := min_le_right _ _
    have hlo' := hanti_lt (μ := lamLo) hy'0 (by linarith)
    have hhi' := hanti_gt (μ := lamHi) hy'0 (by linarith)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [min_le_right (M.marginalAtCapacity i₀) (lam + ε)]⟩

theorem noPartClearingPrice_totalSupplyTruthfulNoPart (h : M.IsAdmissible) :
    M.noPartClearingPrice M.totalSupplyTruthfulNoPart = M.α := by
  obtain ⟨i₀, hi₀⟩ := h.exists_marginalAtCapacity_gt
  exact M.noPartClearingPrice_eq_of_totalDemandAtPrice_eq h.a_neg
    ⟨i₀, le_of_lt hi₀⟩ (M.totalDemandAtPrice_alpha h.a_ne_zero)

/-- Optimal no-participation consumption allocation `z_i(y)` maximizing aggregate prosumer
utility at total supply `y`. -/
def noPartOptAllocation (y : ℝ) (i : Fin n) : ℝ :=
  M.noPartProsumerDemand (M.noPartClearingPrice y) i

theorem noPartOptAllocation_def :
    M.noPartOptAllocation = fun y i ↦ M.noPartProsumerDemand (M.noPartClearingPrice y) i := by rfl

@[simp]
theorem noPartOptAllocation_apply (y : ℝ) (i : Fin n) :
    M.noPartOptAllocation y i = M.noPartProsumerDemand (M.noPartClearingPrice y) i := by rfl

theorem noPartOptAllocation_nonneg (y : ℝ) (i : Fin n) : 0 ≤ M.noPartOptAllocation y i :=
  M.noPartProsumerDemand_nonneg _ i

theorem sum_noPartOptAllocation (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y) :
    ∑ i : Fin n, M.noPartOptAllocation y i = y := by
  simp_rw [noPartOptAllocation_apply]; rw [← totalDemandAtPrice_apply]
  exact M.totalDemandAtPrice_noPartClearingPrice hn ha hy

theorem noPartOptAllocation_zero (hn : 0 < n) (ha : ∀ i, M.a i < 0) (i : Fin n) :
    M.noPartOptAllocation 0 i = 0 := by
  rw [noPartOptAllocation_apply, noPartProsumerDemand_apply]
  exact max_eq_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (M.noPartClearingPrice_zero_isGreatest hn ha i))
    (le_of_lt (M.sensitivity_pos (ha i))))

theorem noPartOptAllocation_at_totalSupplyTruthfulNoPart (h : M.IsAdmissible) :
    M.noPartOptAllocation M.totalSupplyTruthfulNoPart = M.zTruthfulNoPart := by
  ext i; rw [noPartOptAllocation_apply, M.noPartClearingPrice_totalSupplyTruthfulNoPart h]
  exact M.noPartProsumerDemand_alpha (h.a_ne_zero i)

/-- Aggregate no-participation consumption utility `u(C + y)`. -/
def noPartAggUtility (y : ℝ) : ℝ := M.totalProsumerUtility (M.noPartOptAllocation y)

theorem noPartAggUtility_def :
    M.noPartAggUtility = fun y ↦ M.totalProsumerUtility (M.noPartOptAllocation y) := by rfl

@[simp]
theorem noPartAggUtility_apply (y : ℝ) :
    M.noPartAggUtility y = M.totalProsumerUtility (M.noPartOptAllocation y) := by rfl

theorem noPartAggUtility_zero (hn : 0 < n) (ha : ∀ i, M.a i < 0) :
    M.noPartAggUtility 0 = M.welfareZero := by
  rw [noPartAggUtility_apply, totalProsumerUtility_apply, welfareZero_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [M.noPartOptAllocation_zero hn ha i, add_zero]

/-- Variational attainment of aggregate utility: `noPartOptAllocation M y` maximizes
`∑_i u_i(C_i + z_i)` over `{z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = y}` for every `y ≥ 0`. -/
theorem noPartAggUtility_ge_of_feasible (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y)
    {z : Fin n → ℝ} (hz_nonneg : ∀ i, 0 ≤ z i) (hz_sum : ∑ i : Fin n, z i = y) :
    M.totalProsumerUtility z ≤ M.noPartAggUtility y := by
  let lam := M.noPartClearingPrice y; have hsum_y := M.sum_noPartOptAllocation hn ha hy
  have hopt : ∑ i : Fin n, (M.prosumerUtility i (M.C i + z i) - lam * z i) ≤
      ∑ i : Fin n, (M.prosumerUtility i (M.C i + M.noPartOptAllocation y i) -
        lam * M.noPartOptAllocation y i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := M.noPartProsumerDemand_optimal lam (ha i) (hz_nonneg i)
    rwa [← M.noPartOptAllocation_apply y i] at hi
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hopt
  rw [← totalProsumerUtility_apply, ← totalProsumerUtility_apply, hz_sum, hsum_y] at hopt
  rw [noPartAggUtility_apply]; linarith

theorem noPartOptAllocation_isMaxOn (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y) :
    IsMaxOn M.totalProsumerUtility {z | (∀ i, 0 ≤ z i) ∧ ∑ i : Fin n, z i = y}
      (M.noPartOptAllocation y) :=
  fun _ hz ↦ M.noPartAggUtility_ge_of_feasible hn ha hy hz.1 hz.2

theorem noPartAggUtility_eq_sSup (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 ≤ y) :
    M.noPartAggUtility y =
      sSup (M.totalProsumerUtility '' {z | (∀ i, 0 ≤ z i) ∧ ∑ i : Fin n, z i = y}) := by
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨⟨M.noPartOptAllocation y, ⟨M.noPartOptAllocation_nonneg y,
    M.sum_noPartOptAllocation hn ha hy⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; exact M.noPartAggUtility_ge_of_feasible hn ha hy hz.1 hz.2

/-! ### 4. Entry Thresholds and Inverse Demand Formula -/

theorem noPartOptAllocation_pos_iff_price_lt (ha : ∀ i, M.a i < 0) (y : ℝ) (i : Fin n) :
    0 < M.noPartOptAllocation y i ↔ M.noPartClearingPrice y < M.marginalAtCapacity i := by
  rw [noPartOptAllocation_apply]; exact M.noPartProsumerDemand_pos_iff _ (ha i)

theorem noPartClearingPrice_lt_iff_supplyThreshold_lt (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) (i : Fin n) :
    M.noPartClearingPrice y < M.marginalAtCapacity i ↔ M.supplyThreshold i < y := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hd := M.totalDemandAtPrice_strictAnti ha hlt ⟨i, le_refl _⟩
    rwa [M.totalDemandAtPrice_noPartClearingPrice hn ha hy,
      M.totalDemandAtPrice_marginalAtCapacity] at hd
  · by_contra hle; rw [not_lt] at hle; have hd := M.totalDemandAtPrice_antitone ha hle
    rw [M.totalDemandAtPrice_noPartClearingPrice hn ha hy,
      M.totalDemandAtPrice_marginalAtCapacity] at hd; linarith

/-- For any `y ≥ 0` and any prosumer `i`, optimal purchase `z_i(y) > 0` holds if and only if
total supply exceeds the entry threshold `y > y^i`. -/
theorem noPartOptAllocation_pos_iff_supplyThreshold_lt (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) (i : Fin n) :
    0 < M.noPartOptAllocation y i ↔ M.supplyThreshold i < y :=
  (M.noPartOptAllocation_pos_iff_price_lt ha y i).trans
    (M.noPartClearingPrice_lt_iff_supplyThreshold_lt hn ha hy i)

theorem noPartOptAllocation_pos_iff_mem_activeProsumers (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) (i : Fin n) :
    0 < M.noPartOptAllocation y i ↔ i ∈ M.activeProsumers y := by
  rw [M.noPartOptAllocation_pos_iff_supplyThreshold_lt hn ha hy i, mem_activeProsumers_iff]

theorem activeProsumers_eq_activeProsumersAtPrice (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) :
    M.activeProsumers y = M.activeProsumersAtPrice (M.noPartClearingPrice y) := by
  ext i; rw [mem_activeProsumers_iff, mem_activeProsumersAtPrice_iff,
    M.noPartClearingPrice_lt_iff_supplyThreshold_lt hn ha hy i]

/-- Closed-form inverse demand curve: `noPartClearingPrice M y` equals `priceCurveNoPart M y`
for all `y > 0`. -/
theorem noPartClearingPrice_eq_priceCurveNoPart (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 < y) : M.noPartClearingPrice y = M.priceCurveNoPart y := by
  have hy0 := le_of_lt hy
  have hne := M.activeProsumers_nonempty_of_pos hn ha hy
  have hsum_inv : ∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i) < 0 :=
    Finset.sum_neg (fun i _ ↦ div_neg_of_pos_of_neg one_pos (by linarith [ha i])) hne
  have hzero : ∀ i ∉ M.activeProsumers y, M.noPartOptAllocation y i = 0 := fun i hi ↦ by
    have hnot : ¬ 0 < M.noPartOptAllocation y i := by
      rwa [M.noPartOptAllocation_pos_iff_mem_activeProsumers hn ha hy0 i]
    exact le_antisymm (not_lt.mp hnot) (M.noPartOptAllocation_nonneg y i)
  have hmem : ∀ i ∈ M.activeProsumers y, M.noPartOptAllocation y i =
      M.noPartClearingPrice y * (1 / (2 * M.a i)) - (M.C i + M.b i / (2 * M.a i)) := by
    intro i hi
    have hpos := (M.noPartOptAllocation_pos_iff_mem_activeProsumers hn ha hy0 i).mpr hi
    have ha0 := ne_of_lt (ha i)
    rw [noPartOptAllocation_apply, M.noPartProsumerDemand_eq_formula _ ha0,
      max_eq_left (by
        rw [noPartOptAllocation_apply, M.noPartProsumerDemand_eq_formula _ ha0, lt_max_iff] at hpos
        exact hpos.elim le_of_lt (fun h ↦ absurd h (lt_irrefl 0)))]; ring
  have hy_eq : y = M.noPartClearingPrice y * (∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i)) -
      ∑ i ∈ M.activeProsumers y, (M.C i + M.b i / (2 * M.a i)) := by
    calc y = ∑ i : Fin n, M.noPartOptAllocation y i := (M.sum_noPartOptAllocation hn ha hy0).symm
      _ = ∑ i ∈ M.activeProsumers y, M.noPartOptAllocation y i := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (M.activeProsumers y)),
            Finset.sum_eq_zero (fun i hi ↦ hzero i (Finset.mem_sdiff.mp hi).2), zero_add]
      _ = ∑ i ∈ M.activeProsumers y, (M.noPartClearingPrice y * (1 / (2 * M.a i)) -
            (M.C i + M.b i / (2 * M.a i))) := Finset.sum_congr rfl hmem
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [priceCurveNoPart_def, eq_div_iff (ne_of_lt hsum_inv)]; linarith

theorem exists_perm_antitone_marginalAtCapacity :
    ∃ σ : Equiv.Perm (Fin n), Antitone (M.marginalAtCapacity ∘ σ) :=
  ⟨Tuple.sortDesc M.marginalAtCapacity, Tuple.antitone_sortDesc M.marginalAtCapacity⟩

theorem supplyThreshold_mono_of_antitone (hanti : Antitone M.marginalAtCapacity)
    (ha : ∀ i, M.a i < 0) : Monotone M.supplyThreshold := fun i₁ i₂ hle ↦ by
  rw [← M.totalDemandAtPrice_marginalAtCapacity i₁, ← M.totalDemandAtPrice_marginalAtCapacity i₂]
  exact M.totalDemandAtPrice_antitone ha (hanti hle)

theorem noPartOptAllocation_pos_of_le_of_antitone (hanti : Antitone M.marginalAtCapacity)
    (hn : 0 < n) (ha : ∀ k, M.a k < 0) {y : ℝ} (hy : 0 ≤ y) {i i' : Fin n} (hle : i ≤ i')
    (hpos : 0 < M.noPartOptAllocation y i') : 0 < M.noPartOptAllocation y i := by
  rw [M.noPartOptAllocation_pos_iff_supplyThreshold_lt hn ha hy i]
  rw [M.noPartOptAllocation_pos_iff_supplyThreshold_lt hn ha hy i'] at hpos
  exact lt_of_le_of_lt (M.supplyThreshold_mono_of_antitone hanti ha hle) hpos

theorem noPartOptAllocation_pos_iff_prefix_lt_of_antitone
    (hanti : Antitone M.marginalAtCapacity) (hn : 0 < n) (ha : ∀ k, M.a k < 0)
    {y : ℝ} (hy : 0 ≤ y) (i : Fin n) :
    0 < M.noPartOptAllocation y i ↔
      M.marginalAtCapacity i * (∑ i' ∈ Finset.Iio i, 1 / (2 * M.a i')) -
        ∑ i' ∈ Finset.Iio i, (M.C i' + M.b i' / (2 * M.a i')) < y := by
  rw [M.noPartOptAllocation_pos_iff_supplyThreshold_lt hn ha hy i,
    M.supplyThreshold_eq_prefix_of_antitone hanti ha i]

/-! ### 5. Continuity and Differentiability of `u(C + y)` -/

theorem noPartAggUtility_sub_le (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y y' : ℝ} (hy : 0 ≤ y)
    (hy' : 0 ≤ y') :
    M.noPartAggUtility y' - M.noPartAggUtility y ≤ M.noPartClearingPrice y * (y' - y) := by
  let lam := M.noPartClearingPrice y
  have hsum_y := M.sum_noPartOptAllocation hn ha hy
  have hsum_y' := M.sum_noPartOptAllocation hn ha hy'
  have hopt : ∑ i : Fin n, (M.prosumerUtility i (M.C i + M.noPartOptAllocation y' i) -
        lam * M.noPartOptAllocation y' i) ≤
      ∑ i : Fin n, (M.prosumerUtility i (M.C i + M.noPartOptAllocation y i) -
        lam * M.noPartOptAllocation y i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := M.noPartProsumerDemand_optimal lam (ha i) (M.noPartOptAllocation_nonneg y' i)
    rwa [← M.noPartOptAllocation_apply y i] at hi
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hopt
  rw [← totalProsumerUtility_apply, ← totalProsumerUtility_apply, hsum_y, hsum_y'] at hopt
  rw [noPartAggUtility_apply, noPartAggUtility_apply]; linarith

theorem noPartAggUtility_sandwich (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y y' : ℝ} (hy : 0 ≤ y)
    (hy' : 0 ≤ y') :
    M.noPartClearingPrice y' * (y' - y) ≤ M.noPartAggUtility y' - M.noPartAggUtility y ∧
      M.noPartAggUtility y' - M.noPartAggUtility y ≤ M.noPartClearingPrice y * (y' - y) :=
  ⟨by linarith [M.noPartAggUtility_sub_le hn ha hy' hy], M.noPartAggUtility_sub_le hn ha hy hy'⟩

private lemma abs_slope_noPartAggUtility_sub_le (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hne : y' ≠ y) :
    |slope M.noPartAggUtility y y' - M.noPartClearingPrice y| ≤
      |M.noPartClearingPrice y' - M.noPartClearingPrice y| := by
  rw [slope_def_field]; obtain ⟨hlo, hhi⟩ := M.noPartAggUtility_sandwich hn ha hy hy'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg := sub_neg.mpr hlt
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff_of_neg hneg).mpr hhi))]
    linarith [(div_le_iff_of_neg hneg).mpr hlo,
      le_abs_self (M.noPartClearingPrice y' - M.noPartClearingPrice y)]
  · have hpos := sub_pos.mpr hgt
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hpos).mpr hhi)), neg_sub, abs_sub_comm]
    linarith [(le_div_iff₀ hpos).mpr hlo,
      le_abs_self (M.noPartClearingPrice y - M.noPartClearingPrice y')]

/-- Right-hand differentiability of aggregate utility: `u(C + y)` has right-hand derivative
`noPartClearingPrice M y` within `[0, ∞)` at every `y ≥ 0`. -/
theorem hasDerivWithinAt_noPartAggUtility (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt M.noPartAggUtility (M.noPartClearingPrice y) (Set.Ici 0) y := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ :=
    Metric.continuousWithinAt_iff.mp ((M.continuousOn_noPartClearingPrice hn ha) y hy) ε hε
  refine ⟨δ, hδ, fun {y'} hy' hdy ↦ ?_⟩
  have hbound := M.abs_slope_noPartAggUtility_sub_le hn ha hy (Set.mem_Ici.mp hy'.1) hy'.2
  have hd := hdist hy'.1 hdy; rw [Real.dist_eq] at hd ⊢; exact lt_of_le_of_lt hbound hd

/-- Continuity of aggregate utility: `u(C + y)` is continuous on `[0, ∞)`. -/
theorem continuousOn_noPartAggUtility (hn : 0 < n) (ha : ∀ i, M.a i < 0) :
    ContinuousOn M.noPartAggUtility (Set.Ici 0) :=
  fun _ hy ↦ (M.hasDerivWithinAt_noPartAggUtility hn ha hy).continuousWithinAt

/-- Interior differentiability of aggregate utility: `u(C + y)` is differentiable at every
`y > 0` with derivative `noPartClearingPrice M y`. -/
theorem hasDerivAt_noPartAggUtility (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 < y) :
    HasDerivAt M.noPartAggUtility (M.noPartClearingPrice y) y :=
  (M.hasDerivWithinAt_noPartAggUtility hn ha (le_of_lt hy)).hasDerivAt (Ici_mem_nhds hy)

theorem hasDerivAt_noPartAggUtility_priceCurve (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 < y) : HasDerivAt M.noPartAggUtility (M.priceCurveNoPart y) y := by
  rw [← M.noPartClearingPrice_eq_priceCurveNoPart hn ha hy]
  exact M.hasDerivAt_noPartAggUtility hn ha hy

theorem differentiableAt_noPartAggUtility (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ M.noPartAggUtility y :=
  (M.hasDerivAt_noPartAggUtility hn ha hy).differentiableAt

theorem deriv_noPartAggUtility (hn : 0 < n) (ha : ∀ i, M.a i < 0) {y : ℝ} (hy : 0 < y) :
    deriv M.noPartAggUtility y = M.noPartClearingPrice y :=
  (M.hasDerivAt_noPartAggUtility hn ha hy).deriv

theorem deriv_noPartAggUtility_eq_priceCurveNoPart (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 < y) : deriv M.noPartAggUtility y = M.priceCurveNoPart y := by
  rw [M.deriv_noPartAggUtility hn ha hy, M.noPartClearingPrice_eq_priceCurveNoPart hn ha hy]

end PowerMarket

end
end
end Papers.arxiv_2209_07020

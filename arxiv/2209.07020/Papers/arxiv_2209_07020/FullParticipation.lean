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
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Prosumer Participation (`arxiv-2209.07020`, Section III)

Formalization of Section III (Full Prosumer Participation) and the corresponding appendix proofs
of `arXiv:2209.07020`.

## Main declarations

- Prosumers (`prosumerPayoff`, `IsProsumerBestFull`, `isProsumerBestFull_of_eq`) and feasible
  allocations (`fullFeasibleSet`).
- Truthful dispatch (`IsTruthfulFullOptimal`, `IsTruthfulFullKKT`, `prop_power1_feasible`,
  `prop_power1_prosumer`, `prop_power1_optimal`, `prop_power1_kkt`, `prop_power1_welfare_closed`).
- Aggregate utility and strategic bids (`fullDemandPrice`, `fullAggUtility`, `strategicFullBid`,
  `fullAggUtility_isMaxOn`, `hasDerivAt_fullAggUtility`, `lem_bids_deriv_match`,
  `lem_bids_so_assigns`, `lem_bids_so_assigns_feasible`).
- Competitive equilibrium and Cournot game (`apparentSocialWelfareFull`, `fullCournotIntercept`,
  `fullCournotSlope`, `IsStrategicFullKKT`, `prop_power2_so_optimal`, `prop_power2_kkt`,
  `prop_power2_prosumer`, `prop_power2_generator_bestResponse`, `prop_power2_generator_nash`,
  `prop_power2_welfare_closed`).

## Source correspondence

- `CDC22-arXiv.tex:162-171`: `prosumerPayoff`, `IsProsumerBestFull`, `isProsumerBestFull_of_eq`.
- `\label{eq:sop}` (`CDC22-arXiv.tex:177-182`): `fullFeasibleSet`, `IsTruthfulFullOptimal`.
- `\label{prop:power1}` (`CDC22-arXiv.tex:187-214`), `\label{eq:wkkt}` (`appendix.tex:5-31`),
  `\label{fig:sw}` (`CDC22-arXiv.tex:465`): `IsTruthfulFullKKT`, `prop_power1_*`.
- `\label{eq:sops}` (`CDC22-arXiv.tex:227-232`), `\label{eq:u}` (`CDC22-arXiv.tex:239`),
  `CDC22-arXiv.tex:271` (`\lambda^S(y)`): `apparentSocialWelfareFull`, `fullDemandPrice`,
  `fullAggUtility`, `fullAggUtility_isMaxOn`, `hasDerivAt_fullAggUtility`.
- `\label{lem:bids}`, `\label{eq:bidscon}`, `\label{eq:bids}` (`CDC22-arXiv.tex:289-302`,
  `appendix.tex:34-66`): `strategicFullBid`, `lem_bids_deriv_match`, `lem_bids_so_assigns`.
- `\label{prop:power2}` (`CDC22-arXiv.tex:305-336`), `\label{eq:wkkts}` (`appendix.tex:68-96`),
  `\label{fig:sw}` (`CDC22-arXiv.tex:466`): `fullCournotIntercept`, `fullCournotSlope`,
  `IsStrategicFullKKT`, `prop_power2_*`.
-/

namespace Papers.arxiv_2209_07020

public section

noncomputable section

open scoped BigOperators

namespace PowerMarket

variable {n N : ℕ} (M : PowerMarket n N)

/-! ### 1. Prosumer Payoff Maximization -/

/-- Net payoff `u_i(C_i + z_i) - λ z_i` of prosumer `i` at market price `λ` under full
participation. -/
def prosumerPayoff (lam : ℝ) (i : Fin n) (zi : ℝ) : ℝ :=
  M.prosumerUtility i (M.C i + zi) - lam * zi

/-- Definitional equality for `prosumerPayoff`. -/
theorem prosumerPayoff_def (lam : ℝ) (i : Fin n) :
    M.prosumerPayoff lam i = fun zi ↦ M.prosumerUtility i (M.C i + zi) - lam * zi := by rfl

/-- Pointwise evaluation of `prosumerPayoff`. -/
@[simp]
theorem prosumerPayoff_apply (lam : ℝ) (i : Fin n) (zi : ℝ) :
    M.prosumerPayoff lam i zi = M.prosumerUtility i (M.C i + zi) - lam * zi := by rfl

/-- Predicate stating that `zi` is strictly feasible (`-C_i < zi`) and maximizes prosumer `i`'s
full-participation payoff at price `λ`. -/
def IsProsumerBestFull (lam : ℝ) (i : Fin n) (zi : ℝ) : Prop :=
  -M.C i < zi ∧ IsMaxOn (M.prosumerPayoff lam i) (Set.Ioi (-M.C i)) zi

/-- Definitional equality for `IsProsumerBestFull`. -/
theorem isProsumerBestFull_def (lam : ℝ) (i : Fin n) (zi : ℝ) :
    M.IsProsumerBestFull lam i zi =
      (-M.C i < zi ∧ IsMaxOn (M.prosumerPayoff lam i) (Set.Ioi (-M.C i)) zi) := by rfl

/-- Logical characterization of `IsProsumerBestFull`. -/
@[simp]
theorem isProsumerBestFull_iff (lam : ℝ) (i : Fin n) (zi : ℝ) :
    M.IsProsumerBestFull lam i zi ↔
      -M.C i < zi ∧ IsMaxOn (M.prosumerPayoff lam i) (Set.Ioi (-M.C i)) zi := Iff.rfl

/-- Exact quadratic excess identity around the unconstrained stationary point of
`prosumerPayoff`. -/
theorem prosumerPayoff_sub_eq {lam : ℝ} {i : Fin n} (ha : M.a i ≠ 0) (z z₀ : ℝ)
    (hz₀ : z₀ = -M.C i + (lam - M.b i) / (2 * M.a i)) :
    M.prosumerPayoff lam i z - M.prosumerPayoff lam i z₀ = M.a i * (z - z₀) ^ 2 := by
  rw [prosumerPayoff_apply, prosumerPayoff_apply, prosumerUtility_apply, prosumerUtility_apply]
  subst hz₀
  field_simp [ha]
  ring

/-- Global optimality of `prosumerPayoff` at the unconstrained stationary point when `a_i < 0`. -/
theorem prosumerPayoff_le_of_eq {lam : ℝ} {i : Fin n} (ha : M.a i < 0) (z z₀ : ℝ)
    (hz₀ : z₀ = -M.C i + (lam - M.b i) / (2 * M.a i)) :
    M.prosumerPayoff lam i z ≤ M.prosumerPayoff lam i z₀ := by
  have hsub := M.prosumerPayoff_sub_eq (ne_of_lt ha) z z₀ hz₀
  have hsq : M.a i * (z - z₀) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sq_nonneg _)
  linarith

/-- Under strict concavity `a_i < 0` and `λ < b_i`, `z_i = -C_i + (λ - b_i)/(2 a_i)` is strictly
feasible and uniquely maximizes prosumer `i`'s full-participation payoff. -/
theorem isProsumerBestFull_of_eq {lam : ℝ} {i : Fin n} (ha : M.a i < 0) (hlam : lam < M.b i)
    {zi : ℝ} (hzi : zi = -M.C i + (lam - M.b i) / (2 * M.a i)) :
    M.IsProsumerBestFull lam i zi := by
  rw [isProsumerBestFull_iff]
  refine ⟨?_, fun z _ ↦ M.prosumerPayoff_le_of_eq ha z zi hzi⟩
  have hpos : 0 < (lam - M.b i) / (2 * M.a i) :=
    div_pos_of_neg_of_neg (sub_neg.mpr hlam) (by linarith)
  linarith

/-! ### 2. Truthful Full Participation -/

/-- Feasible allocation set `{(z, y) | (∀ i, -C_i < z_i) ∧ (∀ j, 0 ≤ y_j) ∧ ∑ y_j = ∑ z_i}`
for the full-participation system operator dispatch problem. -/
def fullFeasibleSet : Set ((Fin n → ℝ) × (Fin N → ℝ)) :=
  {p | (∀ i, -M.C i < p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, p.2 j = ∑ i, p.1 i}

/-- Definitional equality for `fullFeasibleSet`. -/
theorem fullFeasibleSet_def :
    M.fullFeasibleSet =
      {p : (Fin n → ℝ) × (Fin N → ℝ) |
        (∀ i, -M.C i < p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, p.2 j = ∑ i, p.1 i} := by rfl

/-- Membership characterization for `fullFeasibleSet`. -/
@[simp]
theorem mem_fullFeasibleSet_iff (p : (Fin n → ℝ) × (Fin N → ℝ)) :
    p ∈ M.fullFeasibleSet ↔
      (∀ i, -M.C i < p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, p.2 j = ∑ i, p.1 i := Iff.rfl

/-- Optimality predicate for the truthful full-participation system operator problem. -/
def IsTruthfulFullOptimal (z : Fin n → ℝ) (y : Fin N → ℝ) : Prop :=
  (z, y) ∈ M.fullFeasibleSet ∧ IsMaxOn (fun p ↦ M.socialWelfare p.1 p.2) M.fullFeasibleSet (z, y)

/-- Definitional equality for `IsTruthfulFullOptimal`. -/
theorem isTruthfulFullOptimal_def (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.IsTruthfulFullOptimal z y =
      ((z, y) ∈ M.fullFeasibleSet ∧
        IsMaxOn (fun p ↦ M.socialWelfare p.1 p.2) M.fullFeasibleSet (z, y)) := by rfl

/-- Logical characterization of `IsTruthfulFullOptimal`. -/
@[simp]
theorem isTruthfulFullOptimal_iff (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.IsTruthfulFullOptimal z y ↔
      (z, y) ∈ M.fullFeasibleSet ∧
        IsMaxOn (fun p ↦ M.socialWelfare p.1 p.2) M.fullFeasibleSet (z, y) := Iff.rfl

/-- Explicit KKT optimality conditions for the truthful full-participation dispatch problem with
multipliers `λ` (supply-demand balance), `μ_i` (`z_i + C_i > 0`), and `ν_j` (`y_j ≥ 0`). -/
def IsTruthfulFullKKT (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (mu : Fin n → ℝ) (nu : Fin N → ℝ) : Prop :=
  (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + mu i = 0) ∧
    (∀ j, -M.α + lam + nu j = 0) ∧ lam * (∑ j, y j - ∑ i, z i) = 0 ∧
    (∀ i, mu i * (z i + M.C i) = 0) ∧ (∀ j, nu j * y j = 0) ∧
    ∑ j, y j - ∑ i, z i = 0 ∧ (∀ i, -M.C i < z i) ∧ (∀ j, 0 ≤ y j) ∧
    0 ≤ lam ∧ (∀ i, 0 ≤ mu i) ∧ (∀ j, 0 ≤ nu j)

/-- Definitional equality for `IsTruthfulFullKKT`. -/
theorem isTruthfulFullKKT_def (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (mu : Fin n → ℝ) (nu : Fin N → ℝ) :
    M.IsTruthfulFullKKT z y lam mu nu =
      ((∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + mu i = 0) ∧
        (∀ j, -M.α + lam + nu j = 0) ∧ lam * (∑ j, y j - ∑ i, z i) = 0 ∧
        (∀ i, mu i * (z i + M.C i) = 0) ∧ (∀ j, nu j * y j = 0) ∧
        ∑ j, y j - ∑ i, z i = 0 ∧ (∀ i, -M.C i < z i) ∧ (∀ j, 0 ≤ y j) ∧
        0 ≤ lam ∧ (∀ i, 0 ≤ mu i) ∧ (∀ j, 0 ≤ nu j)) := by rfl

/-- Logical characterization of `IsTruthfulFullKKT`. -/
theorem isTruthfulFullKKT_iff (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (mu : Fin n → ℝ) (nu : Fin N → ℝ) :
    M.IsTruthfulFullKKT z y lam mu nu ↔
      (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + mu i = 0) ∧
        (∀ j, -M.α + lam + nu j = 0) ∧ lam * (∑ j, y j - ∑ i, z i) = 0 ∧
        (∀ i, mu i * (z i + M.C i) = 0) ∧ (∀ j, nu j * y j = 0) ∧
        ∑ j, y j - ∑ i, z i = 0 ∧ (∀ i, -M.C i < z i) ∧ (∀ j, 0 ≤ y j) ∧
        0 ≤ lam ∧ (∀ i, 0 ≤ mu i) ∧ (∀ j, 0 ≤ nu j) := Iff.rfl

/-- Under `IsAdmissible`, `(z^T, y^T)` is strictly interior-feasible for the truthful dispatch
problem with `y_j^T > 0` for all `j`. -/
theorem prop_power1_feasible (h : M.IsAdmissible) :
    (M.zTruthfulFull, M.yTruthfulFull) ∈ M.fullFeasibleSet ∧ ∀ j, 0 < M.yTruthfulFull j := by
  have hypos : ∀ j : Fin N, 0 < M.yTruthfulFull j := fun j ↦ by
    rw [yTruthfulFull_apply]
    exact div_pos h.totalSupplyTruthfulFull_pos (Nat.cast_pos.mpr h.N_pos)
  refine ⟨?_, hypos⟩
  rw [mem_fullFeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ le_of_lt (hypos j), ?_⟩
  · dsimp only; rw [zTruthfulFull_apply]
    have hpos : 0 < (M.α - M.b i) / (2 * M.a i) :=
      div_pos_of_neg_of_neg (sub_neg.mpr (IsAdmissible.α_lt_b M h i)) (by linarith [h.a_neg i])
    linarith
  · dsimp only; rw [M.sum_yTruthfulFull h.N_pos, M.sum_zTruthfulFull]

/-- Under `IsAdmissible`, `z_i^T` solves prosumer `i`'s payoff maximization problem at market price
`λ^T = α`. -/
theorem prop_power1_prosumer (h : M.IsAdmissible) :
    ∀ i, M.IsProsumerBestFull M.priceTruthful i (M.zTruthfulFull i) := fun i ↦ by
  rw [priceTruthful_def]
  exact M.isProsumerBestFull_of_eq (h.a_neg i) (IsAdmissible.α_lt_b M h i)
    (M.zTruthfulFull_apply i)

/-- Under `IsAdmissible`, `(z^T, y^T)` maximizes social welfare over `fullFeasibleSet`. -/
theorem prop_power1_optimal (h : M.IsAdmissible) :
    M.IsTruthfulFullOptimal M.zTruthfulFull M.yTruthfulFull := by
  obtain ⟨hfeas, _⟩ := M.prop_power1_feasible h
  rw [isTruthfulFullOptimal_iff, isMaxOn_iff]
  refine ⟨hfeas, fun p hp ↦ ?_⟩
  rw [mem_fullFeasibleSet_iff] at hp
  have hbalT : ∑ j, M.yTruthfulFull j = ∑ i, M.zTruthfulFull i := by
    rw [M.sum_yTruthfulFull h.N_pos, M.sum_zTruthfulFull]
  have hsw (z : Fin n → ℝ) (y : Fin N → ℝ) (hzy : ∑ j, y j = ∑ i, z i) :
      M.socialWelfare z y = ∑ i : Fin n, M.prosumerPayoff M.α i (z i) := by
    rw [socialWelfare_apply, totalProsumerUtility_apply, totalGeneratorCost_apply]
    simp_rw [generatorCost_apply, ← Finset.mul_sum, hzy, Finset.mul_sum, prosumerPayoff_apply,
      Finset.sum_sub_distrib]
  rw [hsw p.1 p.2 hp.2.2, hsw M.zTruthfulFull M.yTruthfulFull hbalT]
  exact Finset.sum_le_sum fun i _ ↦
    M.prosumerPayoff_le_of_eq (h.a_neg i) (p.1 i) (M.zTruthfulFull i) (M.zTruthfulFull_apply i)

/-- Under `IsAdmissible`, `(z^T, y^T)` satisfies the KKT optimality conditions with `λ = λ^T`,
`μ = 0`, and `ν = 0`. -/
theorem prop_power1_kkt (h : M.IsAdmissible) :
    M.IsTruthfulFullKKT M.zTruthfulFull M.yTruthfulFull M.priceTruthful
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  obtain ⟨hfeas, _⟩ := M.prop_power1_feasible h
  rw [mem_fullFeasibleSet_iff] at hfeas; dsimp only at hfeas
  rw [isTruthfulFullKKT_iff, priceTruthful_def]
  refine ⟨fun i ↦ ?_, fun j ↦ by ring, by rw [sub_eq_zero.mpr hfeas.2.2, mul_zero],
    fun _ ↦ by ring, fun _ ↦ by ring, sub_eq_zero.mpr hfeas.2.2, hfeas.1, hfeas.2.1,
    le_of_lt h.α_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · rw [zTruthfulFull_apply]; have ha0 := h.a_ne_zero i; field_simp [ha0]; ring

/-- Closed-form optimal social welfare under truthful full participation. -/
theorem welfareTruthfulFull_eq_of_ne_zero (hN : 0 < N) (ha : ∀ i, M.a i ≠ 0) :
    M.welfareTruthfulFull =
      M.α * M.totalCapacity - ∑ i : Fin n, (M.b i - M.α) ^ 2 / (4 * M.a i) := by
  rw [welfareTruthfulFull_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply]
  simp_rw [generatorCost_apply, ← Finset.mul_sum, M.sum_yTruthfulFull hN, ← M.sum_zTruthfulFull]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      M.prosumerUtility i (M.C i + M.zTruthfulFull i) - M.α * M.zTruthfulFull i =
        M.α * M.C i - (M.b i - M.α) ^ 2 / (4 * M.a i) := fun i ↦ by
    rw [prosumerUtility_apply, zTruthfulFull_apply]; have ha0 := ha i; field_simp [ha0]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, totalCapacity_def]

/-- Under `IsAdmissible`, `𝒲^T` equals `α C - ∑_i (b_i - α)^2 / (4 a_i)`. -/
theorem prop_power1_welfare_closed (h : M.IsAdmissible) :
    M.welfareTruthfulFull =
      M.α * M.totalCapacity - ∑ i : Fin n, (M.b i - M.α) ^ 2 / (4 * M.a i) :=
  M.welfareTruthfulFull_eq_of_ne_zero h.N_pos h.a_ne_zero

/-! ### 3. Strategic Bidding, Aggregate Utility, and Optimal Generator Bids -/

/-- Inverse demand market-clearing price `λ^S(y)` as a function of total supply `y`. -/
def fullDemandPrice (y : ℝ) : ℝ :=
  (y + M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) / ∑ i : Fin n, 1 / (2 * M.a i)

/-- Definitional equality for `fullDemandPrice`. -/
theorem fullDemandPrice_def :
    M.fullDemandPrice = fun y ↦
      (y + M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) /
        ∑ i : Fin n, 1 / (2 * M.a i) := by rfl

/-- Pointwise evaluation of `fullDemandPrice`. -/
@[simp]
theorem fullDemandPrice_apply (y : ℝ) :
    M.fullDemandPrice y =
      (y + M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) /
        ∑ i : Fin n, 1 / (2 * M.a i) := by rfl

/-- Aggregate prosumer consumption utility `u(C + y)` evaluated at the optimal demand allocation
induced by `fullDemandPrice M y`. -/
def fullAggUtility (y : ℝ) : ℝ :=
  ∑ i : Fin n, M.prosumerUtility i ((M.fullDemandPrice y - M.b i) / (2 * M.a i))

/-- Definitional equality for `fullAggUtility`. -/
theorem fullAggUtility_def :
    M.fullAggUtility = fun y ↦
      ∑ i : Fin n, M.prosumerUtility i ((M.fullDemandPrice y - M.b i) / (2 * M.a i)) := by rfl

/-- Pointwise evaluation of `fullAggUtility`. -/
@[simp]
theorem fullAggUtility_apply (y : ℝ) :
    M.fullAggUtility y =
      ∑ i : Fin n, M.prosumerUtility i ((M.fullDemandPrice y - M.b i) / (2 * M.a i)) := by rfl

/-- Linear strategic bid cost function `c̃_j(y_j)` submitted by generator `j` under full
participation. -/
def strategicFullBid (yj : ℝ) : ℝ :=
  (((N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) + M.totalCapacity +
      ∑ i : Fin n, M.b i / (2 * M.a i)) /
    (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) * yj

/-- Definitional equality for `strategicFullBid`. -/
theorem strategicFullBid_def :
    M.strategicFullBid = fun yj ↦
      (((N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) + M.totalCapacity +
          ∑ i : Fin n, M.b i / (2 * M.a i)) /
        (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) * yj := by rfl

/-- Pointwise evaluation of `strategicFullBid`. -/
@[simp]
theorem strategicFullBid_apply (yj : ℝ) :
    M.strategicFullBid yj =
      (((N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) + M.totalCapacity +
          ∑ i : Fin n, M.b i / (2 * M.a i)) /
        (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) * yj := by rfl

/-- The marginal cost slope of `strategicFullBid` equals `priceStrategicFull`. -/
theorem strategicFullBid_eq_priceStrategicFull_mul (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0)
    (yj : ℝ) :
    M.strategicFullBid yj = M.priceStrategicFull * yj := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [strategicFullBid_apply, priceStrategicFull_def]
  congr 1
  field_simp [hS, hN1]
  ring

/-- The primal allocation `-C_i + (λ^S(y) - b_i) / (2 a_i)` clears total supply `y`. -/
theorem sum_fullAggAllocation (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0) (y : ℝ) :
    ∑ i : Fin n, (-M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) = y := by
  have hdiv : ∀ i : Fin n,
      (M.fullDemandPrice y - M.b i) / (2 * M.a i) =
        M.fullDemandPrice y * (1 / (2 * M.a i)) - M.b i / (2 * M.a i) := fun i ↦ by ring
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← totalCapacity_def, hdiv,
    Finset.sum_sub_distrib, ← Finset.mul_sum, fullDemandPrice_apply]
  field_simp [hS]
  ring

/-- Any supply-balanced profile `z` has total consumption utility bounded above by `u(C + y)`. -/
theorem totalProsumerUtility_le_fullAggUtility (ha : ∀ i, M.a i < 0)
    (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0) {y : ℝ} {z : Fin n → ℝ} (hz : ∑ i, z i = y) :
    M.totalProsumerUtility z ≤ M.fullAggUtility y := by
  let zStar : Fin n → ℝ := fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)
  have hsumStar : ∑ i : Fin n, zStar i = y := M.sum_fullAggAllocation hS y
  have hagg : M.fullAggUtility y = ∑ i : Fin n, M.prosumerUtility i (M.C i + zStar i) := by
    rw [fullAggUtility_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [zStar]; ring_nf
  have hdiff : M.totalProsumerUtility z - M.fullAggUtility y =
      ∑ i : Fin n, (M.prosumerPayoff (M.fullDemandPrice y) i (z i) -
        M.prosumerPayoff (M.fullDemandPrice y) i (zStar i)) := by
    rw [totalProsumerUtility_apply, hagg, ← Finset.sum_sub_distrib]
    have hlam : M.fullDemandPrice y * (∑ i : Fin n, z i - ∑ i : Fin n, zStar i) = 0 := by
      rw [hz, hsumStar, sub_self, mul_zero]
    simp_rw [prosumerPayoff_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [show ∑ i : Fin n, (M.prosumerUtility i (M.C i + z i) - M.fullDemandPrice y * z i) -
        ∑ i : Fin n, (M.prosumerUtility i (M.C i + zStar i) - M.fullDemandPrice y * zStar i) =
      (∑ i : Fin n, M.prosumerUtility i (M.C i + z i) -
        ∑ i : Fin n, M.prosumerUtility i (M.C i + zStar i)) -
        M.fullDemandPrice y * (∑ i : Fin n, z i - ∑ i : Fin n, zStar i) by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring]
  have hle : ∑ i : Fin n, (M.prosumerPayoff (M.fullDemandPrice y) i (z i) -
      M.prosumerPayoff (M.fullDemandPrice y) i (zStar i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      sub_nonpos.mpr (M.prosumerPayoff_le_of_eq (ha i) (z i) (zStar i) rfl)
  linarith

/-- Whenever `λ^S(y) < b_i` for all `i`, the primal allocation `-C_i + (λ^S(y) - b_i)/(2 a_i)`
is strictly feasible (`-C_i < z_i`) and maximizes total prosumer utility subject to
`∑ z_i = y`, achieving `fullAggUtility M y`. -/
theorem fullAggUtility_isMaxOn (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hlam : ∀ i, M.fullDemandPrice y < M.b i) :
    (fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) ∈
        {z : Fin n → ℝ | (∀ i, -M.C i < z i) ∧ ∑ i, z i = y} ∧
      M.totalProsumerUtility (fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) =
        M.fullAggUtility y ∧
      IsMaxOn M.totalProsumerUtility
        {z : Fin n → ℝ | (∀ i, -M.C i < z i) ∧ ∑ i, z i = y}
        (fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) := by
  have hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0 := ne_of_lt <|
    Finset.sum_neg (fun i _ ↦ div_neg_of_pos_of_neg one_pos (by linarith [ha i]))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmem : (fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) ∈
      {z : Fin n → ℝ | (∀ i, -M.C i < z i) ∧ ∑ i, z i = y} := by
    refine ⟨fun i ↦ ?_, M.sum_fullAggAllocation hS y⟩
    have hpos : 0 < (M.fullDemandPrice y - M.b i) / (2 * M.a i) :=
      div_pos_of_neg_of_neg (sub_neg.mpr (hlam i)) (by linarith [ha i])
    linarith
  have heq : M.totalProsumerUtility
      (fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) = M.fullAggUtility y := by
    rw [totalProsumerUtility_apply, fullAggUtility_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  refine ⟨hmem, heq, fun z hz ↦ ?_⟩
  rw [heq]; exact M.totalProsumerUtility_le_fullAggUtility ha hS hz.2

/-- Envelope derivative of the aggregate utility function: `d/dy u(C + y) = λ^S(y)`. -/
theorem hasDerivAt_fullAggUtility (ha : ∀ i, M.a i ≠ 0)
    (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0) (y : ℝ) :
    HasDerivAt M.fullAggUtility (M.fullDemandPrice y) y := by
  let Sinv : ℝ := ∑ i : Fin n, 1 / (2 * M.a i)
  have hlam : HasDerivAt M.fullDemandPrice (1 / Sinv) y := by
    have hnum : HasDerivAt
        (fun t ↦ t + M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) 1 y := by
      simpa using ((hasDerivAt_id y).add_const M.totalCapacity).add_const
        (∑ i : Fin n, M.b i / (2 * M.a i))
    simpa only [fullDemandPrice_def] using hnum.div_const Sinv
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t ↦ M.prosumerUtility i ((M.fullDemandPrice t - M.b i) / (2 * M.a i)))
        (M.fullDemandPrice y * ((1 / Sinv) / (2 * M.a i))) y := fun i ↦ by
    let x : ℝ := (M.fullDemandPrice y - M.b i) / (2 * M.a i)
    have hpoly : HasDerivAt (fun t ↦ M.a i * t ^ 2 + M.b i * t)
        (M.a i * (2 * x ^ (2 - 1)) + M.b i * 1) x :=
      ((hasDerivAt_pow 2 x).const_mul (M.a i)).add ((hasDerivAt_id' x).const_mul (M.b i))
    have houter : HasDerivAt (M.prosumerUtility i) (M.fullDemandPrice y) x := by
      have hdiv : 2 * M.a i * x = M.fullDemandPrice y - M.b i :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (ha i))
      have hderiv : M.a i * (2 * x ^ (2 - 1)) + M.b i * 1 = M.fullDemandPrice y := by
        calc M.a i * (2 * x ^ (2 - 1)) + M.b i * 1
            = 2 * M.a i * x + M.b i := by ring
          _ = M.fullDemandPrice y := by rw [hdiv]; ring
      rw [hderiv] at hpoly
      simpa only [prosumerUtility_def] using hpoly
    exact HasDerivAt.comp y houter ((hlam.sub_const (M.b i)).div_const (2 * M.a i))
  have hsum : HasDerivAt M.fullAggUtility
      (∑ i : Fin n, M.fullDemandPrice y * ((1 / Sinv) / (2 * M.a i))) y := by
    simpa only [fullAggUtility_def] using HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hderiv_eq : ∑ i : Fin n, M.fullDemandPrice y * ((1 / Sinv) / (2 * M.a i)) =
      M.fullDemandPrice y := by
    have hterm_eq : ∀ i : Fin n, M.fullDemandPrice y * ((1 / Sinv) / (2 * M.a i)) =
        (M.fullDemandPrice y * (1 / Sinv)) * (1 / (2 * M.a i)) := fun i ↦ by ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    change M.fullDemandPrice y * (1 / Sinv) * Sinv = M.fullDemandPrice y
    have hS' : Sinv ≠ 0 := hS; field_simp [hS']
  rwa [hderiv_eq] at hsum

/-- Evaluating the inverse demand curve at `y^S` recovers `λ^S`. -/
theorem fullDemandPrice_totalSupplyStrategicFull (ha : ∀ i, M.a i ≠ 0)
    (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0) :
    M.fullDemandPrice M.totalSupplyStrategicFull = M.priceStrategicFull := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [fullDemandPrice_apply, add_assoc, totalSupplyStrategicFull_def, priceStrategicFull_def,
    M.sum_cap_add_b_div ha]
  field_simp [hS, hN1]; ring

/-- Derivative-matching optimality condition for generator `j`'s strategic bid `c̃_j` at
`y^S = N y_j^S`. -/
theorem lem_bids_deriv_match (h : M.IsAdmissible) (j : Fin N) :
    HasDerivAt M.fullAggUtility M.priceStrategicFull M.totalSupplyStrategicFull ∧
      HasDerivAt M.strategicFullBid M.priceStrategicFull (M.yStrategicFull j) := by
  refine ⟨?_, ?_⟩
  · have hd := M.hasDerivAt_fullAggUtility h.a_ne_zero h.sum_inv_two_mul_a_ne_zero
      M.totalSupplyStrategicFull
    rwa [M.fullDemandPrice_totalSupplyStrategicFull h.a_ne_zero h.sum_inv_two_mul_a_ne_zero] at hd
  · have hlin : M.strategicFullBid = fun yj ↦ M.priceStrategicFull * yj :=
      funext (M.strategicFullBid_eq_priceStrategicFull_mul h.sum_inv_two_mul_a_ne_zero)
    rw [hlin]
    have hd := (hasDerivAt_id' (M.yStrategicFull j)).const_mul M.priceStrategicFull
    rwa [mul_one] at hd

/-- Under strategic linear bidding `c̃_j`, `y^S` maximizes the system operator's reduced objective
`u(C + y) - ∑_j c̃_j(y / N)` over all `y : ℝ`. -/
theorem lem_bids_so_assigns (h : M.IsAdmissible) :
    IsMaxOn (fun y ↦ M.fullAggUtility y - ∑ _j : Fin N, M.strategicFullBid (y / (N : ℝ)))
      Set.univ M.totalSupplyStrategicFull := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.N_pos)
  have hsum_bid : ∀ y : ℝ,
      ∑ _j : Fin N, M.strategicFullBid (y / (N : ℝ)) = M.priceStrategicFull * y := fun y ↦ by
    simp_rw [M.strategicFullBid_eq_priceStrategicFull_mul h.sum_inv_two_mul_a_ne_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  have hrewrite : ∀ y : ℝ,
      M.fullAggUtility y - ∑ _j : Fin N, M.strategicFullBid (y / (N : ℝ)) =
        ∑ i : Fin n, M.prosumerPayoff M.priceStrategicFull i
          (-M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)) := fun y ↦ by
    rw [hsum_bid y, fullAggUtility_apply]
    let zStar : Fin n → ℝ := fun i ↦ -M.C i + (M.fullDemandPrice y - M.b i) / (2 * M.a i)
    have hsum : ∑ i : Fin n, zStar i = y := M.sum_fullAggAllocation h.sum_inv_two_mul_a_ne_zero y
    have hC : ∀ i : Fin n, M.C i + zStar i = (M.fullDemandPrice y - M.b i) / (2 * M.a i) :=
      fun i ↦ by dsimp only [zStar]; ring
    conv_rhs => arg 2; ext i; rw [prosumerPayoff_apply, hC i]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  rw [isMaxOn_iff]; intro y _
  rw [hrewrite y, hrewrite M.totalSupplyStrategicFull]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hfull : -M.C i + (M.fullDemandPrice M.totalSupplyStrategicFull - M.b i) / (2 * M.a i) =
      M.zStrategicFull i := by
    rw [M.fullDemandPrice_totalSupplyStrategicFull h.a_ne_zero h.sum_inv_two_mul_a_ne_zero,
      zStrategicFull_apply]
  rw [hfull]
  exact M.prosumerPayoff_le_of_eq (h.a_neg i) _ (M.zStrategicFull i) (M.zStrategicFull_apply i)

/-- Under `IsAdmissible`, `y^S` lies in the interior aggregate-demand domain and maximizes the
system operator's reduced objective over that domain as well. -/
theorem lem_bids_so_assigns_feasible (h : M.IsAdmissible) :
    M.totalSupplyStrategicFull ∈ {y : ℝ | ∃ z : Fin n → ℝ, (∀ i, -M.C i < z i) ∧ ∑ i, z i = y} ∧
      IsMaxOn (fun y ↦ M.fullAggUtility y - ∑ _j : Fin N, M.strategicFullBid (y / (N : ℝ)))
        {y : ℝ | ∃ z : Fin n → ℝ, (∀ i, -M.C i < z i) ∧ ∑ i, z i = y}
        M.totalSupplyStrategicFull := by
  refine ⟨⟨M.zStrategicFull, fun i ↦ ?_, M.sum_zStrategicFull h⟩,
    isMaxOn_iff.mpr fun y _ ↦ M.lem_bids_so_assigns h (Set.mem_univ y)⟩
  rw [zStrategicFull_apply]
  have hpos : 0 < (M.priceStrategicFull - M.b i) / (2 * M.a i) :=
    div_pos_of_neg_of_neg (sub_neg.mpr (h.priceStrategicFull_lt_b i)) (by linarith [h.a_neg i])
  linarith

/-! ### 4. Strategic Competitive Equilibrium and Cournot Nash Game -/

/-- Apparent social welfare `∑_i u_i(C_i + z_i) - ∑_j bid_j(y_j)` used by the system operator
under generator bid functions `bid`. -/
def apparentSocialWelfareFull (bid : Fin N → ℝ → ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) : ℝ :=
  M.totalProsumerUtility z - ∑ j : Fin N, bid j (y j)

/-- Definitional equality for `apparentSocialWelfareFull`. -/
theorem apparentSocialWelfareFull_def (bid : Fin N → ℝ → ℝ) :
    M.apparentSocialWelfareFull bid =
      fun z y ↦ M.totalProsumerUtility z - ∑ j : Fin N, bid j (y j) := by rfl

/-- Pointwise evaluation of `apparentSocialWelfareFull`. -/
@[simp]
theorem apparentSocialWelfareFull_apply (bid : Fin N → ℝ → ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.apparentSocialWelfareFull bid z y =
      M.totalProsumerUtility z - ∑ j : Fin N, bid j (y j) := by rfl

/-- Zero-supply price intercept `P₀ = λ^S(0)` in the generators' linear-demand Cournot game. -/
def fullCournotIntercept : ℝ :=
  (M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) / ∑ i : Fin n, 1 / (2 * M.a i)

/-- Definitional equality for `fullCournotIntercept`. -/
theorem fullCournotIntercept_def :
    M.fullCournotIntercept =
      (M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) /
        ∑ i : Fin n, 1 / (2 * M.a i) := by rfl

/-- Positive inverse-demand slope `-1 / (∑_i 1/(2 a_i))` in the generators' Cournot game. -/
def fullCournotSlope : ℝ := -(1 / ∑ i : Fin n, 1 / (2 * M.a i))

/-- Definitional equality for `fullCournotSlope`. -/
theorem fullCournotSlope_def :
    M.fullCournotSlope = -(1 / ∑ i : Fin n, 1 / (2 * M.a i)) := by rfl

/-- The inverse demand curve `λ^S(y)` equals the affine form `P₀ - b y`. -/
theorem fullDemandPrice_eq_cournot (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0) (y : ℝ) :
    M.fullDemandPrice y = M.fullCournotIntercept - M.fullCournotSlope * y := by
  rw [fullDemandPrice_apply, fullCournotIntercept_def, fullCournotSlope_def]
  field_simp [hS]
  ring

/-- Canonical `GameTheory.cournotPayoff` coincides with generator `j`'s strategic market profit
`λ^S(∑_k y_k) y_j - c_j(y_j)`. -/
theorem cournotPayoff_eq_fullDemandPrice (hS : ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0)
    (j : Fin N) (y : Fin N → ℝ) :
    GameTheory.cournotPayoff M.fullCournotIntercept M.fullCournotSlope
        (fun _ yj ↦ M.generatorCost yj) j y =
      M.fullDemandPrice (∑ k, y k) * y j - M.generatorCost (y j) := by
  rw [GameTheory.cournotPayoff_apply, M.fullDemandPrice_eq_cournot hS (∑ k, y k), mul_comm]

/-- Explicit KKT optimality conditions for the strategic system operator dispatch problem under
the linear bids `c̃_j`. -/
def IsStrategicFullKKT (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (mu : Fin n → ℝ) (nu : Fin N → ℝ) : Prop :=
  (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + mu i = 0) ∧
    (∀ j, -(((N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) + M.totalCapacity +
        ∑ i : Fin n, M.b i / (2 * M.a i)) /
        (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) + lam + nu j = 0) ∧
    lam * (∑ j, y j - ∑ i, z i) = 0 ∧ (∀ i, mu i * (z i + M.C i) = 0) ∧
    (∀ j, nu j * y j = 0) ∧ ∑ j, y j - ∑ i, z i = 0 ∧ (∀ i, -M.C i < z i) ∧
    (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ mu i) ∧ (∀ j, 0 ≤ nu j)

/-- Definitional equality for `IsStrategicFullKKT`. -/
theorem isStrategicFullKKT_def (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (mu : Fin n → ℝ) (nu : Fin N → ℝ) :
    M.IsStrategicFullKKT z y lam mu nu =
      ((∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + mu i = 0) ∧
        (∀ j, -(((N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) + M.totalCapacity +
            ∑ i : Fin n, M.b i / (2 * M.a i)) /
            (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) + lam + nu j = 0) ∧
        lam * (∑ j, y j - ∑ i, z i) = 0 ∧ (∀ i, mu i * (z i + M.C i) = 0) ∧
        (∀ j, nu j * y j = 0) ∧ ∑ j, y j - ∑ i, z i = 0 ∧ (∀ i, -M.C i < z i) ∧
        (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ mu i) ∧ (∀ j, 0 ≤ nu j)) := by rfl

/-- Logical characterization of `IsStrategicFullKKT`. -/
theorem isStrategicFullKKT_iff (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (mu : Fin n → ℝ) (nu : Fin N → ℝ) :
    M.IsStrategicFullKKT z y lam mu nu ↔
      (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + mu i = 0) ∧
        (∀ j, -(((N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) + M.totalCapacity +
            ∑ i : Fin n, M.b i / (2 * M.a i)) /
            (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) + lam + nu j = 0) ∧
        lam * (∑ j, y j - ∑ i, z i) = 0 ∧ (∀ i, mu i * (z i + M.C i) = 0) ∧
        (∀ j, nu j * y j = 0) ∧ ∑ j, y j - ∑ i, z i = 0 ∧ (∀ i, -M.C i < z i) ∧
        (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ mu i) ∧ (∀ j, 0 ≤ nu j) := Iff.rfl

/-- Under `IsAdmissible`, if all generators submit the linear bid `strategicFullBid`, then
`(z^S, y^S)` is strictly feasible (`y_j^S > 0`) and maximizes apparent social welfare. -/
theorem prop_power2_so_optimal (h : M.IsAdmissible) {bid : Fin N → ℝ → ℝ}
    (hbid : ∀ j yj, bid j yj = M.strategicFullBid yj) :
    (M.zStrategicFull, M.yStrategicFull) ∈ M.fullFeasibleSet ∧
      (∀ j, 0 < M.yStrategicFull j) ∧
      IsMaxOn (fun p ↦ M.apparentSocialWelfareFull bid p.1 p.2)
        M.fullFeasibleSet (M.zStrategicFull, M.yStrategicFull) := by
  have hypos : ∀ j : Fin N, 0 < M.yStrategicFull j := fun j ↦ by
    rw [yStrategicFull_apply]; exact div_pos h.totalSupplyTruthfulFull_pos (by positivity)
  have hfeas : (M.zStrategicFull, M.yStrategicFull) ∈ M.fullFeasibleSet := by
    rw [mem_fullFeasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ le_of_lt (hypos j), ?_⟩
    · dsimp only; rw [zStrategicFull_apply]
      have hpos : 0 < (M.priceStrategicFull - M.b i) / (2 * M.a i) :=
        div_pos_of_neg_of_neg (sub_neg.mpr (h.priceStrategicFull_lt_b i))
          (by linarith [h.a_neg i])
      linarith
    · dsimp only; rw [sum_yStrategicFull, M.sum_zStrategicFull h]
  refine ⟨hfeas, hypos, isMaxOn_iff.mpr fun p hp ↦ ?_⟩
  rw [mem_fullFeasibleSet_iff] at hp
  have happ (z : Fin n → ℝ) (y : Fin N → ℝ) (hzy : ∑ j, y j = ∑ i, z i) :
      M.apparentSocialWelfareFull bid z y =
        ∑ i : Fin n, M.prosumerPayoff M.priceStrategicFull i (z i) := by
    rw [apparentSocialWelfareFull_apply, totalProsumerUtility_apply]
    simp_rw [hbid, M.strategicFullBid_eq_priceStrategicFull_mul h.sum_inv_two_mul_a_ne_zero,
      ← Finset.mul_sum, hzy, Finset.mul_sum, prosumerPayoff_apply, Finset.sum_sub_distrib]
  have hbalS : ∑ j, M.yStrategicFull j = ∑ i, M.zStrategicFull i := by
    rw [sum_yStrategicFull, M.sum_zStrategicFull h]
  rw [happ p.1 p.2 hp.2.2, happ M.zStrategicFull M.yStrategicFull hbalS]
  exact Finset.sum_le_sum fun i _ ↦
    M.prosumerPayoff_le_of_eq (h.a_neg i) (p.1 i) (M.zStrategicFull i) (M.zStrategicFull_apply i)

/-- Under `IsAdmissible`, `(z^S, y^S)` satisfies the KKT optimality conditions for the strategic
dispatch problem with `λ = λ^S`, `μ = 0`, and `ν = 0`. -/
theorem prop_power2_kkt (h : M.IsAdmissible) :
    M.IsStrategicFullKKT M.zStrategicFull M.yStrategicFull M.priceStrategicFull
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hfeas := (M.prop_power2_so_optimal h fun _ _ ↦ rfl).1
  rw [mem_fullFeasibleSet_iff] at hfeas; dsimp only at hfeas
  have hS := h.sum_inv_two_mul_a_ne_zero
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [isStrategicFullKKT_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, by rw [sub_eq_zero.mpr hfeas.2.2, mul_zero],
    fun _ ↦ by ring, fun _ ↦ by ring, sub_eq_zero.mpr hfeas.2.2, hfeas.1, hfeas.2.1,
    le_of_lt (lt_trans h.α_pos (IsAdmissible.α_lt_priceStrategicFull M h)),
    fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · rw [zStrategicFull_apply]; have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
  · rw [priceStrategicFull_def]; field_simp [hS, hN1]; ring

/-- Under `IsAdmissible`, `z_i^S` solves prosumer `i`'s payoff maximization problem at `λ = λ^S`. -/
theorem prop_power2_prosumer (h : M.IsAdmissible) :
    ∀ i, M.IsProsumerBestFull M.priceStrategicFull i (M.zStrategicFull i) :=
  fun i ↦ M.isProsumerBestFull_of_eq (h.a_neg i) (h.priceStrategicFull_lt_b i)
    (M.zStrategicFull_apply i)

/-- Under `IsAdmissible`, `y_j^S` is a constrained best response for generator `j` on `[0, ∞)` in
the Cournot profit maximization game. -/
theorem prop_power2_generator_bestResponse (h : M.IsAdmissible) (j : Fin N) :
    GameTheory.IsBestResponseOn (fun _ : Fin N ↦ Set.Ici 0)
      (GameTheory.cournotPayoff M.fullCournotIntercept M.fullCournotSlope
        (fun _ yj ↦ M.generatorCost yj)) j M.yStrategicFull (M.yStrategicFull j) := by
  have hS := h.sum_inv_two_mul_a_ne_zero
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hP0 : M.fullCournotIntercept = M.α + M.fullCournotSlope * M.totalSupplyTruthfulFull := by
    rw [fullCournotIntercept_def, fullCournotSlope_def, M.sum_cap_add_b_div h.a_ne_zero]
    field_simp [hS]; ring
  have hslope : 0 < M.fullCournotSlope := by
    rw [fullCournotSlope_def]
    exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos h.sum_inv_two_mul_a_lt_zero)
  have hy_nonneg : 0 ≤ M.yStrategicFull j := by
    rw [yStrategicFull_apply]
    exact le_of_lt (div_pos h.totalSupplyTruthfulFull_pos (by positivity))
  rw [GameTheory.isBestResponseOn_iff, Function.update_eq_self]
  refine ⟨Set.mem_Ici.mpr hy_nonneg, fun yj _ ↦ ?_⟩
  have hsum_upd : ∑ k : Fin N, Function.update M.yStrategicFull j yj k =
      yj - M.yStrategicFull j + ∑ k : Fin N, M.yStrategicFull k := by
    have h1 := (Finset.add_sum_erase Finset.univ (Function.update M.yStrategicFull j yj)
      (Finset.mem_univ j)).symm
    have h2 := (Finset.add_sum_erase Finset.univ M.yStrategicFull (Finset.mem_univ j)).symm
    have her : ∑ k ∈ Finset.univ.erase j, Function.update M.yStrategicFull j yj k =
        ∑ k ∈ Finset.univ.erase j, M.yStrategicFull k :=
      Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [Function.update_self, her] at h1; linarith
  have hsub :
      GameTheory.cournotPayoff M.fullCournotIntercept M.fullCournotSlope
          (fun _ x ↦ M.generatorCost x) j (Function.update M.yStrategicFull j yj) -
        GameTheory.cournotPayoff M.fullCournotIntercept M.fullCournotSlope
          (fun _ x ↦ M.generatorCost x) j M.yStrategicFull =
        -M.fullCournotSlope * (yj - M.yStrategicFull j) ^ 2 := by
    rw [GameTheory.cournotPayoff_apply, GameTheory.cournotPayoff_apply, Function.update_self,
      hsum_upd, sum_yStrategicFull, totalSupplyStrategicFull_def, yStrategicFull_apply,
      generatorCost_apply, generatorCost_apply, hP0]
    field_simp [hN1]; ring
  have hnonpos : -M.fullCournotSlope * (yj - M.yStrategicFull j) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Under `IsAdmissible`, `y^S` is a pure Cournot–Nash equilibrium on `[0, ∞)^N` for the
generators' strategic profit maximization game. -/
theorem prop_power2_generator_nash (h : M.IsAdmissible) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ Set.Ici 0)
      (GameTheory.cournotPayoff M.fullCournotIntercept M.fullCournotSlope
        (fun _ yj ↦ M.generatorCost yj)) M.yStrategicFull :=
  GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mpr
    (M.prop_power2_generator_bestResponse h)

/-- Closed-form expression for the strategic full-participation social welfare `𝒲^S`. -/
theorem prop_power2_welfare_closed (h : M.IsAdmissible) :
    M.welfareStrategicFull =
      ((∑ i : Fin n, ((M.α * (N : ℝ) + M.b i) / (2 * M.a i) + M.C i)) /
        (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))) ^ 2 *
        (∑ i : Fin n, 1 / (4 * M.a i)) -
      (∑ i : Fin n, M.b i ^ 2 / (4 * M.a i)) +
      M.α * (((N : ℝ) * ∑ i : Fin n, (M.C i - (M.α - M.b i) / (2 * M.a i))) / ((N : ℝ) + 1)) := by
  have hS := h.sum_inv_two_mul_a_ne_zero
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hlam : M.priceStrategicFull =
      (∑ i : Fin n, ((M.α * (N : ℝ) + M.b i) / (2 * M.a i) + M.C i)) /
        (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i)) := by
    have hnum : ∑ i : Fin n, ((M.α * (N : ℝ) + M.b i) / (2 * M.a i) + M.C i) =
        (N : ℝ) * M.α * ∑ i : Fin n, 1 / (2 * M.a i) +
          (M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) := by
      have hterm : ∀ i : Fin n, (M.α * (N : ℝ) + M.b i) / (2 * M.a i) + M.C i =
          ((N : ℝ) * M.α) * (1 / (2 * M.a i)) + (M.C i + M.b i / (2 * M.a i)) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← totalCapacity_def]
    rw [hnum, priceStrategicFull_def]; field_simp [hS, hN1]
  have hcost : M.α * M.totalSupplyStrategicFull = -(M.α * (((N : ℝ) *
      ∑ i : Fin n, (M.C i - (M.α - M.b i) / (2 * M.a i))) / ((N : ℝ) + 1))) := by
    rw [totalSupplyStrategicFull_def, totalSupplyTruthfulFull_def, totalCapacity_def,
      Finset.sum_sub_distrib]; ring
  rw [welfareStrategicFull_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply]
  simp_rw [generatorCost_apply, ← Finset.mul_sum, sum_yStrategicFull, hcost]
  have hutil : ∀ i : Fin n, M.prosumerUtility i (M.C i + M.zStrategicFull i) =
      M.priceStrategicFull ^ 2 * (1 / (4 * M.a i)) - M.b i ^ 2 / (4 * M.a i) := fun i ↦ by
    rw [prosumerUtility_apply, zStrategicFull_apply]; have ha0 := h.a_ne_zero i
    field_simp [ha0]; ring
  simp_rw [hutil, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← hlam]; ring

end PowerMarket

end
end
end Papers.arxiv_2209_07020

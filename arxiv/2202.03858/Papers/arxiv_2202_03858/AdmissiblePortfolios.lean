module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2202_03858.PortfolioDynamics

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Admissible Portfolio Weight Sets, Survival Constraints, and Strict Solvency

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
long-short leverage, worst-case survival, and diversification constraints, convexity and compactness
of the admissible weight set $\mathcal{K}$, strict scenario solvency, and uniform compact-domain
return bounds from Section 2.4 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A
Supporting Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `netWeight`, `posWeight`, `negWeight`, `netWeight_posWeight_negWeight`,
  `posWeight_sub_negWeight_eq_abs`.
- `IsSplitLeverageFeasible`, `survivalLossExpr`, `IsSplitSurvivalFeasible`,
  `IsDiversifiedFeasible`, `splitAdmissibleSet`, `admissibleWeightSet`,
  `mem_admissibleWeightSet_iff`.
- `convex_splitAdmissibleSet`, `isClosed_splitAdmissibleSet`, `convex_admissibleWeightSet`,
  `isClosed_admissibleWeightSet`, `isCompact_admissibleWeightSet`, `zero_mem_admissibleWeightSet`.
- `nonstrict_survival_zero_wealth_counterexample`, `IsStrictlySolventOn`,
  `isStrictlySolventOn_of_survivalLossExpr_lt_one`,
  `exists_return_bounds_of_isCompact_isStrictlySolventOn`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 2.4 (, `lines 413–476`):
    `IsSplitLeverageFeasible`, `survivalLossExpr`, `IsSplitSurvivalFeasible`,
    `IsDiversifiedFeasible`, `splitAdmissibleSet`, `admissibleWeightSet`,
    `mem_admissibleWeightSet_iff`, `convex_admissibleWeightSet`, `isClosed_admissibleWeightSet`,
    `isCompact_admissibleWeightSet`, `nonstrict_survival_zero_wealth_counterexample`,
    `IsStrictlySolventOn`, `isStrictlySolventOn_of_survivalLossExpr_lt_one`,
    `exists_return_bounds_of_isCompact_isStrictlySolventOn`.

## Formalization Notes

- `main.tex:454` states the survival inequality with a non-strict bound `$\le 1$`, permitting
  boundary zero wealth `$1 + K^T x^j = 0$` (`nonstrict_survival_zero_wealth_counterexample`),
  whereas logarithmic objectives require strict scenario solvency `IsStrictlySolventOn`.
-/

open Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 3. Leverage, Survival, Diversification, and Strict Solvency -/

/-- Net portfolio weight vector `kL + kS` formed from long and short weight vectors. -/
def netWeight {n : ℕ} (kL kS : Fin n → ℝ) : Fin n → ℝ := kL + kS

theorem netWeight_def {n : ℕ} (kL kS : Fin n → ℝ) : netWeight kL kS = kL + kS := rfl

@[simp, grind =] theorem netWeight_apply {n : ℕ} (kL kS : Fin n → ℝ) (i : Fin n) :
    netWeight kL kS i = kL i + kS i := rfl

/-- Positive (long) part `max (K i) 0` of a portfolio weight vector `K`. -/
noncomputable def posWeight {n : ℕ} (K : Fin n → ℝ) : Fin n → ℝ := fun i ↦ max (K i) 0

theorem posWeight_def {n : ℕ} (K : Fin n → ℝ) : posWeight K = fun i ↦ max (K i) 0 := rfl

@[simp, grind =] theorem posWeight_apply {n : ℕ} (K : Fin n → ℝ) (i : Fin n) :
    posWeight K i = max (K i) 0 := rfl

/-- Every coordinate of `posWeight K` is nonnegative. -/
theorem posWeight_nonneg {n : ℕ} (K : Fin n → ℝ) (i : Fin n) : 0 ≤ posWeight K i :=
  le_max_right (K i) 0

/-- Negative (short) part `min (K i) 0` of a portfolio weight vector `K`. -/
noncomputable def negWeight {n : ℕ} (K : Fin n → ℝ) : Fin n → ℝ := fun i ↦ min (K i) 0

theorem negWeight_def {n : ℕ} (K : Fin n → ℝ) : negWeight K = fun i ↦ min (K i) 0 := rfl

@[simp, grind =] theorem negWeight_apply {n : ℕ} (K : Fin n → ℝ) (i : Fin n) :
    negWeight K i = min (K i) 0 := rfl

/-- Every coordinate of `negWeight K` is nonpositive. -/
theorem negWeight_nonpos {n : ℕ} (K : Fin n → ℝ) (i : Fin n) : negWeight K i ≤ 0 :=
  min_le_right (K i) 0

@[simp, grind =] theorem netWeight_posWeight_negWeight {n : ℕ} (K : Fin n → ℝ) :
    netWeight (posWeight K) (negWeight K) = K := by ext i; simp [max_add_min]

/-- Coordinatewise difference `posWeight K i - negWeight K i = |K i|`. -/
theorem posWeight_sub_negWeight_eq_abs {n : ℕ} (K : Fin n → ℝ) (i : Fin n) :
    posWeight K i - negWeight K i = |K i| := by
  simp only [posWeight_apply, negWeight_apply]
  rcases le_total 0 (K i) with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h, sub_zero]
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h, zero_sub]

/-- Split long-short leverage feasibility: `0 ≤ kL`, `kS ≤ 0`, and `∑ i, |kL i + kS i| ≤ L`. -/
def IsSplitLeverageFeasible {n : ℕ} (L : ℝ) (kL kS : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ kL i) ∧ (∀ i, kS i ≤ 0) ∧ ∑ i, |kL i + kS i| ≤ L

theorem isSplitLeverageFeasible_def {n : ℕ} (L : ℝ) (kL kS : Fin n → ℝ) :
    IsSplitLeverageFeasible L kL kS =
      ((∀ i, 0 ≤ kL i) ∧ (∀ i, kS i ≤ 0) ∧ ∑ i, |kL i + kS i| ≤ L) := rfl

@[simp, grind =] theorem isSplitLeverageFeasible_iff {n : ℕ} {L : ℝ} {kL kS : Fin n → ℝ} :
    IsSplitLeverageFeasible L kL kS ↔
      (∀ i, 0 ≤ kL i) ∧ (∀ i, kS i ≤ 0) ∧ ∑ i, |kL i + kS i| ≤ L := Iff.rfl

/-- Worst-case one-period loss functional
`(∑ i, kL i * |min (scenarioMin hm x i) 0|) - ∑ i, kS i * max 0 (scenarioMax hm x i)`. -/
noncomputable def survivalLossExpr {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (kL kS : Fin n → ℝ) : ℝ :=
  (∑ i, kL i * |min (scenarioMin hm x i) 0|) - ∑ i, kS i * max 0 (scenarioMax hm x i)

theorem survivalLossExpr_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (kL kS : Fin n → ℝ) :
    survivalLossExpr hm x kL kS =
      (∑ i, kL i * |min (scenarioMin hm x i) 0|) -
        ∑ i, kS i * max 0 (scenarioMax hm x i) := rfl

/-- Algebraic identity equating `survivalLossExpr` with the negation of
`(∑ i, kL i * min (scenarioMin hm x i) 0) + ∑ i, kS i * max (scenarioMax hm x i) 0`. -/
theorem survivalLossExpr_eq_neg_sum {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (kL kS : Fin n → ℝ) :
    survivalLossExpr hm x kL kS =
      -((∑ i, kL i * min (scenarioMin hm x i) 0) +
        ∑ i, kS i * max (scenarioMax hm x i) 0) := by
  rw [survivalLossExpr_def]
  have h1 : ∑ i, kL i * |min (scenarioMin hm x i) 0| =
      -∑ i, kL i * min (scenarioMin hm x i) 0 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonpos (min_le_right _ 0), mul_neg]
  have h2 : ∑ i, kS i * max 0 (scenarioMax hm x i) =
      ∑ i, kS i * max (scenarioMax hm x i) 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [max_comm]
  rw [h1, h2]; ring

/-- For `0 ≤ kL` and `kS ≤ 0`, `-survivalLossExpr hm x kL kS` bounds `∑ i, (kL i + kS i) * x j i`
from below in every scenario `j`. -/
theorem neg_survivalLossExpr_le_sum_mul {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    {kL kS : Fin n → ℝ} (hkL : ∀ i, 0 ≤ kL i) (hkS : ∀ i, kS i ≤ 0) (j : Fin m) :
    -survivalLossExpr hm x kL kS ≤ ∑ i, (kL i + kS i) * x j i := by
  rw [survivalLossExpr_eq_neg_sum, neg_neg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hL := mul_le_mul_of_nonneg_left ((min_le_left _ 0).trans (scenarioMin_le hm x j i)) (hkL i)
  have hS := mul_le_mul_of_nonpos_left ((le_scenarioMax hm x j i).trans (le_max_left _ 0)) (hkS i)
  linarith

/-- Eliminating simultaneous co-holdings via `(posWeight (kL + kS), negWeight (kL + kS))` never
increases `survivalLossExpr` when `0 ≤ kL` and `kS ≤ 0`. -/
theorem survivalLossExpr_posWeight_negWeight_le {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    {kL kS : Fin n → ℝ} (hkL : ∀ i, 0 ≤ kL i) (hkS : ∀ i, kS i ≤ 0) :
    survivalLossExpr hm x (posWeight (netWeight kL kS)) (negWeight (netWeight kL kS)) ≤
      survivalLossExpr hm x kL kS := by
  rw [survivalLossExpr_def, survivalLossExpr_def]
  have hL : ∑ i, posWeight (netWeight kL kS) i * |min (scenarioMin hm x i) 0| ≤
      ∑ i, kL i * |min (scenarioMin hm x i) 0| :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (max_le (by rw [netWeight_apply]; linarith [hkS i]) (hkL i)) (abs_nonneg _)
  have hS : ∑ i, kS i * max 0 (scenarioMax hm x i) ≤
      ∑ i, negWeight (netWeight kL kS) i * max 0 (scenarioMax hm x i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (le_min (by rw [netWeight_apply]; linarith [hkL i]) (hkS i)) (le_max_left 0 _)
  linarith

/-- Split survival constraint `survivalLossExpr hm x kL kS ≤ 1`. -/
def IsSplitSurvivalFeasible {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (kL kS : Fin n → ℝ) : Prop := survivalLossExpr hm x kL kS ≤ 1

theorem isSplitSurvivalFeasible_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (kL kS : Fin n → ℝ) :
    IsSplitSurvivalFeasible hm x kL kS = (survivalLossExpr hm x kL kS ≤ 1) := rfl

@[simp, grind =] theorem isSplitSurvivalFeasible_iff {m n : ℕ} {hm : 0 < m} {x : Fin m → Fin n → ℝ}
    {kL kS : Fin n → ℝ} :
    IsSplitSurvivalFeasible hm x kL kS ↔ survivalLossExpr hm x kL kS ≤ 1 := Iff.rfl

/-- Equivalence between `IsSplitSurvivalFeasible` and
`-1 ≤ (∑ i, kL i * min (scenarioMin hm x i) 0) + ∑ i, kS i * max (scenarioMax hm x i) 0`. -/
theorem isSplitSurvivalFeasible_iff_neg_one_le_sum {m n : ℕ} {hm : 0 < m}
    {x : Fin m → Fin n → ℝ} {kL kS : Fin n → ℝ} :
    IsSplitSurvivalFeasible hm x kL kS ↔
      -1 ≤ (∑ i, kL i * min (scenarioMin hm x i) 0) +
        ∑ i, kS i * max (scenarioMax hm x i) 0 := by
  rw [isSplitSurvivalFeasible_iff, survivalLossExpr_eq_neg_sum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under `0 ≤ kL`, `kS ≤ 0`, and `IsSplitSurvivalFeasible hm x kL kS`, every scenario gross return
`1 + ∑ i, (kL i + kS i) * x j i` is nonnegative. -/
theorem one_add_sum_mul_nonneg_of_isSplitSurvivalFeasible {m n : ℕ} {hm : 0 < m}
    {x : Fin m → Fin n → ℝ} {kL kS : Fin n → ℝ}
    (hkL : ∀ i, 0 ≤ kL i) (hkS : ∀ i, kS i ≤ 0) (hsurv : IsSplitSurvivalFeasible hm x kL kS)
    (j : Fin m) : 0 ≤ 1 + ∑ i, (kL i + kS i) * x j i := by
  linarith [neg_survivalLossExpr_le_sum_mul hm x hkL hkS j, isSplitSurvivalFeasible_iff.mp hsurv]

/-- Under `0 ≤ kL`, `kS ≤ 0`, and `IsSplitSurvivalFeasible hm x kL kS`, zero-cost account wealth
`accountValue 0 (netWeight kL kS) v₀ X N` remains nonnegative along every return trajectory
supported on `Set.range x` whenever `0 ≤ v₀`. -/
theorem accountValue_zero_cost_nonneg_of_isSplitSurvivalFeasible {m n : ℕ} {hm : 0 < m}
    {x : Fin m → Fin n → ℝ} {kL kS : Fin n → ℝ} {v₀ : ℝ} {X : ℕ → Fin n → ℝ} (N : ℕ)
    (hkL : ∀ i, 0 ≤ kL i) (hkS : ∀ i, kS i ≤ 0) (hsurv : IsSplitSurvivalFeasible hm x kL kS)
    (hv₀ : 0 ≤ v₀) (hX : ∀ k < N, X k ∈ Set.range x) :
    0 ≤ accountValue 0 (netWeight kL kS) v₀ X N := by
  refine accountValue_nonneg hv₀ fun k hk ↦ ?_
  rcases hX k hk with ⟨j, hj⟩; rw [← hj]
  simpa using one_add_sum_mul_nonneg_of_isSplitSurvivalFeasible hkL hkS hsurv j

/-- Diversified holding box constraint `kMin i ≤ kL i + kS i ≤ kMax i` for every asset `i`. -/
def IsDiversifiedFeasible {n : ℕ} (kMin kMax kL kS : Fin n → ℝ) : Prop :=
  ∀ i, kMin i ≤ kL i + kS i ∧ kL i + kS i ≤ kMax i

theorem isDiversifiedFeasible_def {n : ℕ} (kMin kMax kL kS : Fin n → ℝ) :
    IsDiversifiedFeasible kMin kMax kL kS =
      ∀ i, kMin i ≤ kL i + kS i ∧ kL i + kS i ≤ kMax i := rfl

@[simp, grind =] theorem isDiversifiedFeasible_iff {n : ℕ} {kMin kMax kL kS : Fin n → ℝ} :
    IsDiversifiedFeasible kMin kMax kL kS ↔
      ∀ i, kMin i ≤ kL i + kS i ∧ kL i + kS i ≤ kMax i := Iff.rfl

/-- Admissible set of split long-short portfolio pairs `(kL, kS)` satisfying leverage, survival,
and diversified holding constraints. -/
def splitAdmissibleSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | IsSplitLeverageFeasible L p.1 p.2 ∧ IsSplitSurvivalFeasible hm x p.1 p.2 ∧
    IsDiversifiedFeasible kMin kMax p.1 p.2}

theorem splitAdmissibleSet_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    splitAdmissibleSet hm x L kMin kMax =
      {p | IsSplitLeverageFeasible L p.1 p.2 ∧ IsSplitSurvivalFeasible hm x p.1 p.2 ∧
        IsDiversifiedFeasible kMin kMax p.1 p.2} := rfl

@[simp, grind =] theorem mem_splitAdmissibleSet_iff {m n : ℕ} {hm : 0 < m} {x : Fin m → Fin n → ℝ}
    {L : ℝ} {kMin kMax : Fin n → ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ splitAdmissibleSet hm x L kMin kMax ↔
      IsSplitLeverageFeasible L p.1 p.2 ∧ IsSplitSurvivalFeasible hm x p.1 p.2 ∧
        IsDiversifiedFeasible kMin kMax p.1 p.2 := Iff.rfl

/-- Admissible net weight set obtained by projecting `splitAdmissibleSet` along `netWeight`. -/
def admissibleWeightSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) : Set (Fin n → ℝ) :=
  (fun p ↦ netWeight p.1 p.2) '' splitAdmissibleSet hm x L kMin kMax

theorem admissibleWeightSet_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    admissibleWeightSet hm x L kMin kMax =
      (fun p ↦ netWeight p.1 p.2) '' splitAdmissibleSet hm x L kMin kMax := rfl

/-- Exact single-vector characterization of `admissibleWeightSet`: `K` belongs to
`admissibleWeightSet` iff it satisfies the `ℓ₁` leverage bound, box holding bounds, and survival
inequality evaluated at `(posWeight K, negWeight K)`. -/
@[simp, grind =]
theorem mem_admissibleWeightSet_iff {m n : ℕ} {hm : 0 < m} {x : Fin m → Fin n → ℝ} {L : ℝ}
    {kMin kMax K : Fin n → ℝ} :
    K ∈ admissibleWeightSet hm x L kMin kMax ↔
      (∑ i, |K i| ≤ L) ∧
        (∀ i, kMin i ≤ K i ∧ K i ≤ kMax i) ∧
        survivalLossExpr hm x (posWeight K) (negWeight K) ≤ 1 := by
  rw [admissibleWeightSet_def]
  constructor
  · rintro ⟨⟨kL, kS⟩, ⟨⟨hkL, hkS, hL⟩, hsurv, hdiv⟩, rfl⟩
    exact ⟨hL, hdiv, (survivalLossExpr_posWeight_negWeight_le hm x hkL hkS).trans hsurv⟩
  · rintro ⟨hL, hdiv, hsurv⟩
    refine ⟨(posWeight K, negWeight K), ⟨⟨posWeight_nonneg K, negWeight_nonpos K, ?_⟩,
      hsurv, ?_⟩, netWeight_posWeight_negWeight K⟩
    · simpa [max_add_min] using hL
    · intro i; simpa [max_add_min] using hdiv i

/-- `splitAdmissibleSet` is convex in `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem convex_splitAdmissibleSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    Convex ℝ (splitAdmissibleSet hm x L kMin kMax) := by
  rintro ⟨kL₁, kS₁⟩ ⟨⟨hkL₁, hkS₁, hL₁⟩, hsurv₁, hdiv₁⟩
    ⟨kL₂, kS₂⟩ ⟨⟨hkL₂, hkS₂, hL₂⟩, hsurv₂, hdiv₂⟩ a b ha hb hab
  change (a • kL₁ + b • kL₂, a • kS₁ + b • kS₂) ∈ splitAdmissibleSet hm x L kMin kMax
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hkL₁ i)) (mul_nonneg hb (hkL₂ i)),
    fun i ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hkS₁ i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hkS₂ i)), ?_⟩, ?_, ?_⟩
  · calc
      ∑ i, |(a • kL₁ + b • kL₂) i + (a • kS₁ + b • kS₂) i|
          = ∑ i, |a * (kL₁ i + kS₁ i) + b * (kL₂ i + kS₂ i)| :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf
      _ ≤ ∑ i, (a * |kL₁ i + kS₁ i| + b * |kL₂ i + kS₂ i|) :=
            Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * (∑ i, |kL₁ i + kS₁ i|) + b * ∑ i, |kL₂ i + kS₂ i| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * L + b * L :=
            add_le_add (mul_le_mul_of_nonneg_left hL₁ ha) (mul_le_mul_of_nonneg_left hL₂ hb)
      _ = L := by rw [← add_mul, hab, one_mul]
  · rw [isSplitSurvivalFeasible_iff, survivalLossExpr_def] at hsurv₁ hsurv₂ ⊢
    have hL_lin : ∑ i, (a • kL₁ + b • kL₂) i * |min (scenarioMin hm x i) 0| =
        a * (∑ i, kL₁ i * |min (scenarioMin hm x i) 0|) +
          b * ∑ i, kL₂ i * |min (scenarioMin hm x i) 0| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hS_lin : ∑ i, (a • kS₁ + b • kS₂) i * max 0 (scenarioMax hm x i) =
        a * (∑ i, kS₁ i * max 0 (scenarioMax hm x i)) +
          b * ∑ i, kS₂ i * max 0 (scenarioMax hm x i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL_lin, hS_lin]
    linarith [mul_le_mul_of_nonneg_left hsurv₁ ha, mul_le_mul_of_nonneg_left hsurv₂ hb]
  · intro i
    have h1 := mul_le_mul_of_nonneg_left (show kMin i ≤ kL₁ i + kS₁ i from (hdiv₁ i).1) ha
    have h2 := mul_le_mul_of_nonneg_left (show kMin i ≤ kL₂ i + kS₂ i from (hdiv₂ i).1) hb
    have h3 := mul_le_mul_of_nonneg_left (show kL₁ i + kS₁ i ≤ kMax i from (hdiv₁ i).2) ha
    have h4 := mul_le_mul_of_nonneg_left (show kL₂ i + kS₂ i ≤ kMax i from (hdiv₂ i).2) hb
    have hlow : a * kMin i + b * kMin i = kMin i := by rw [← add_mul, hab, one_mul]
    have hhigh : a * kMax i + b * kMax i = kMax i := by rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith

/-- `splitAdmissibleSet` is closed in `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem isClosed_splitAdmissibleSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    IsClosed (splitAdmissibleSet hm x L kMin kMax) := by
  have hf1 : ∀ i : Fin n, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 i) :=
    fun i ↦ (continuous_apply i).comp continuous_fst
  have hf2 : ∀ i : Fin n, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i) :=
    fun i ↦ (continuous_apply i).comp continuous_snd
  have hc1 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, 0 ≤ p.1 i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hf1 i)
  have hc2 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, p.2 i ≤ 0} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦ isClosed_le (hf2 i) continuous_const
  have hc3 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, |p.1 i + p.2 i| ≤ L} :=
    isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_abs.comp ((hf1 i).add (hf2 i)))
      continuous_const
  have hc4 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) |
      IsSplitSurvivalFeasible hm x p.1 p.2} := by
    simp only [isSplitSurvivalFeasible_iff, survivalLossExpr_def]
    exact isClosed_le
      ((continuous_finsetSum _ fun i _ ↦ (hf1 i).mul continuous_const).sub
        (continuous_finsetSum _ fun i _ ↦ (hf2 i).mul continuous_const))
      continuous_const
  have hc5 : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) |
      ∀ i, kMin i ≤ p.1 i + p.2 i ∧ p.1 i + p.2 i ≤ kMax i} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ ?_
    change IsClosed ({p : (Fin n → ℝ) × (Fin n → ℝ) | kMin i ≤ p.1 i + p.2 i} ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 i + p.2 i ≤ kMax i})
    exact (isClosed_le continuous_const ((hf1 i).add (hf2 i))).inter
      (isClosed_le ((hf1 i).add (hf2 i)) continuous_const)
  have heq : splitAdmissibleSet hm x L kMin kMax =
      {p | ∀ i, 0 ≤ p.1 i} ∩ ({p | ∀ i, p.2 i ≤ 0} ∩ ({p | ∑ i, |p.1 i + p.2 i| ≤ L} ∩
        ({p | IsSplitSurvivalFeasible hm x p.1 p.2} ∩
          {p | ∀ i, kMin i ≤ p.1 i + p.2 i ∧ p.1 i + p.2 i ≤ kMax i}))) := by
    ext p; simp [splitAdmissibleSet_def, and_assoc]
  rw [heq]; exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))

/-- `admissibleWeightSet` is convex in `Fin n → ℝ`. -/
theorem convex_admissibleWeightSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    Convex ℝ (admissibleWeightSet hm x L kMin kMax) := by
  rw [admissibleWeightSet_def]
  exact (convex_splitAdmissibleSet hm x L kMin kMax).linear_image
    (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ) + LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- `admissibleWeightSet` is closed in `Fin n → ℝ`. -/
theorem isClosed_admissibleWeightSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    IsClosed (admissibleWeightSet hm x L kMin kMax) := by
  have hc1 : IsClosed {K : Fin n → ℝ | ∑ i, |K i| ≤ L} :=
    isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_abs.comp (continuous_apply i))
      continuous_const
  have hc2 : IsClosed {K : Fin n → ℝ | ∀ i, kMin i ≤ K i ∧ K i ≤ kMax i} := by
    have hIcc : {K : Fin n → ℝ | ∀ i, kMin i ≤ K i ∧ K i ≤ kMax i} = Set.Icc kMin kMax := by
      ext K
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
    rw [hIcc]; exact isClosed_Icc
  have hc3 : IsClosed {K : Fin n → ℝ |
      survivalLossExpr hm x (posWeight K) (negWeight K) ≤ 1} := by
    simp only [survivalLossExpr_def, posWeight_def, negWeight_def]
    exact isClosed_le
      ((continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).max continuous_const).mul continuous_const).sub
        (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).min continuous_const).mul continuous_const))
      continuous_const
  have heq : admissibleWeightSet hm x L kMin kMax =
      {K | ∑ i, |K i| ≤ L} ∩ ({K | ∀ i, kMin i ≤ K i ∧ K i ≤ kMax i} ∩
        {K | survivalLossExpr hm x (posWeight K) (negWeight K) ≤ 1}) := by
    ext K; simp
  rw [heq]; exact hc1.inter (hc2.inter hc3)

/-- `admissibleWeightSet` is compact in `Fin n → ℝ` (bounded inside `Set.Icc kMin kMax` and
closed). -/
theorem isCompact_admissibleWeightSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (L : ℝ)
    (kMin kMax : Fin n → ℝ) :
    IsCompact (admissibleWeightSet hm x L kMin kMax) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := kMin) (b := kMax))
    (isClosed_admissibleWeightSet hm x L kMin kMax) fun K hK ↦ ?_
  rw [mem_admissibleWeightSet_iff] at hK
  exact ⟨fun i ↦ (hK.2.1 i).1, fun i ↦ (hK.2.1 i).2⟩

/-- The zero weight vector belongs to `admissibleWeightSet` whenever `0 ≤ L`, `kMin ≤ 0`, and
`0 ≤ kMax`. -/
theorem zero_mem_admissibleWeightSet {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) {L : ℝ}
    {kMin kMax : Fin n → ℝ} (hL : 0 ≤ L) (hkMin : ∀ i, kMin i ≤ 0) (hkMax : ∀ i, 0 ≤ kMax i) :
    (0 : Fin n → ℝ) ∈ admissibleWeightSet hm x L kMin kMax := by
  rw [mem_admissibleWeightSet_iff]
  exact ⟨by simpa using hL, fun i ↦ ⟨hkMin i, hkMax i⟩, by simp [survivalLossExpr_def]⟩

/-- Boundary zero-wealth witness for the non-strict survival inequality: in a single-asset
two-scenario market with returns `-1/2 > -1` and `1/2 > -1`, leverage limit `L = 2 ≥ 1`, and box
bounds `[0, 2]`, `K = fun _ ↦ 2` lies in `admissibleWeightSet`, yet yields `1 + ∑ i, K i * x₀ i = 0`
and `accountValue 0 K 1 (fun _ ↦ x 0) 1 = 0`. -/
theorem nonstrict_survival_zero_wealth_counterexample :
    let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1 / 2, fun _ ↦ 1 / 2]
    let hm : 0 < 2 := Nat.zero_lt_two
    let K : Fin 1 → ℝ := fun _ ↦ 2
    (∀ j i, -1 < x j i) ∧
      K ∈ admissibleWeightSet hm x 2 0 (fun _ ↦ 2) ∧
      1 + ∑ i, K i * x 0 i = 0 ∧
      accountValue 0 K 1 (fun _ ↦ x 0) 1 = 0 := by
  dsimp only
  let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1 / 2, fun _ ↦ 1 / 2]
  have hmin : scenarioMin Nat.zero_lt_two x 0 = -1 / 2 := by
    refine le_antisymm (scenarioMin_le _ _ 0 0) ?_
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x]
  refine ⟨fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [x], ?_, ?_, ?_⟩
  · rw [mem_admissibleWeightSet_iff]
    refine ⟨by simp, fun _ ↦ by norm_num, ?_⟩
    rw [survivalLossExpr_def, Fin.sum_univ_one, Fin.sum_univ_one, hmin]
    dsimp [posWeight, negWeight]; norm_num
  · rw [Fin.sum_univ_one]; norm_num [x]
  · rw [accountValue_zero_cost_eq_prod]; norm_num [x]

/-- Strict solvency of `Kset` across all `m` scenarios: `0 < 1 + ∑ i, K i * x j i`. -/
def IsStrictlySolventOn {m n : ℕ} (x : Fin m → Fin n → ℝ) (Kset : Set (Fin n → ℝ)) : Prop :=
  ∀ K ∈ Kset, ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i

theorem isStrictlySolventOn_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (Kset : Set (Fin n → ℝ)) :
    IsStrictlySolventOn x Kset = ∀ K ∈ Kset, ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i := rfl

@[simp, grind =]
theorem isStrictlySolventOn_iff {m n : ℕ} {x : Fin m → Fin n → ℝ} {Kset : Set (Fin n → ℝ)} :
    IsStrictlySolventOn x Kset ↔ ∀ K ∈ Kset, ∀ j : Fin m, 0 < 1 + ∑ i, K i * x j i := Iff.rfl

/-- Strict survival margin `survivalLossExpr hm x (posWeight K) (negWeight K) < 1` for all
`K ∈ Kset` implies `IsStrictlySolventOn x Kset`. -/
theorem isStrictlySolventOn_of_survivalLossExpr_lt_one {m n : ℕ} {hm : 0 < m}
    {x : Fin m → Fin n → ℝ} {Kset : Set (Fin n → ℝ)}
    (hstrict : ∀ K ∈ Kset, survivalLossExpr hm x (posWeight K) (negWeight K) < 1) :
    IsStrictlySolventOn x Kset := by
  intro K hK j
  have hle := neg_survivalLossExpr_le_sum_mul hm x (posWeight_nonneg K) (negWeight_nonpos K) j
  have hsum : ∑ i, (posWeight K i + negWeight K i) * x j i = ∑ i, K i * x j i := by
    simp [max_add_min]
  rw [hsum] at hle
  linarith [hstrict K hK]

/-- On any nonempty compact strictly solvent portfolio set `Kset` (`0 < m`), all realized scenario
portfolio returns `∑ i, K i * x j i` lie uniformly inside `[xMin, xMax]` with
`-1 < xMin ≤ 0 ≤ xMax`. -/
theorem exists_return_bounds_of_isCompact_isStrictlySolventOn {m n : ℕ}
    {x : Fin m → Fin n → ℝ} {Kset : Set (Fin n → ℝ)} (hm : 0 < m) (hKne : Kset.Nonempty)
    (hKcomp : IsCompact Kset) (hsolv : IsStrictlySolventOn x Kset) :
    ∃ xMin xMax : ℝ,
      -1 < xMin ∧ xMin ≤ 0 ∧ 0 ≤ xMax ∧
        ∀ K ∈ Kset, ∀ j : Fin m, ∑ i, K i * x j i ∈ Set.Icc xMin xMax := by
  let R : Set ℝ := ⋃ j : Fin m, (fun K : Fin n → ℝ ↦ ∑ i, K i * x j i) '' Kset
  have hRcomp : IsCompact R :=
    isCompact_iUnion fun j ↦ hKcomp.image
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
  rcases hKne with ⟨K₀, hK₀⟩
  have hRne : R.Nonempty := ⟨∑ i, K₀ i * x ⟨0, hm⟩ i, Set.mem_iUnion.mpr ⟨⟨0, hm⟩, K₀, hK₀, rfl⟩⟩
  rcases Set.mem_iUnion.mp (hRcomp.sInf_mem hRne) with ⟨j₀, K₁, hK₁, hK₁_eq⟩
  have hgt : -1 < sInf R := by linarith [hsolv K₁ hK₁ j₀, hK₁_eq]
  refine ⟨min (sInf R) 0, max (sSup R) 0, lt_min hgt (by norm_num), min_le_right _ _,
    le_max_right _ _, fun K hK j ↦ ?_⟩
  have hmem : ∑ i, K i * x j i ∈ R := Set.mem_iUnion.mpr ⟨j, K, hK, rfl⟩
  exact ⟨(min_le_left _ _).trans (csInf_le hRcomp.bddBelow hmem),
    (le_csSup hRcomp.bddAbove hmem).trans (le_max_left _ _)⟩

end Papers.arxiv_2202_03858

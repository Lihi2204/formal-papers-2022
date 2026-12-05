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

public import Papers.arxiv_2202_03858.BoxAmbiguity
public import Papers.arxiv_2202_03858.OptimalHyperplanes

/-!
# Supporting Hyperplane Linear Program and End-to-End $\varepsilon$-Optimality

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
supporting hyperplane linear programming reformulation of the distributionally robust log-optimal
portfolio problem, equivalence with the pure-linear split-weight LP, uniform
$\varepsilon$-optimality
guarantees when paired with Algorithm 1, and the two-asset joint non-vacuity benchmark from
Sections 3.2 and 4.2 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting
Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `approxScenarioReturn`, `approxExpectedLogGrowth`, `approxWorstCaseLogGrowth`,
  `HyperplaneLPVars`, `hyperplaneLPObj`, `IsHyperplaneLPFeasible`,
  `IsPureLinearHyperplaneLPFeasible`.
- `isMaxOn_pureLinearHyperplaneLP_iff`,
  `isMaxOn_hyperplaneLP_iff_isMaxOn_approxWorstCaseLogGrowth`, `exists_isMaxOn_hyperplaneLP`.
- `worstCaseLogGrowth_sub_le_of_hyperplaneLP_max`,
  `exists_clampedAlgPartition_hyperplaneLP_eps_optimal`,
  `exists_clampedAlgPartition_singleton_eps_optimal`.
- `toyExampleScenarios`, `toyExampleNominalProb`, `toyExample_joint_nonvacuity`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 3.2 (, `lines 741–806`, and , `lines 822–980`) and
    Section 4.2 (`lines 1352–1355`): `IsHyperplaneLPFeasible`,
    `IsPureLinearHyperplaneLPFeasible`, `isMaxOn_hyperplaneLP_iff_isMaxOn_approxWorstCaseLogGrowth`,
    `exists_isMaxOn_hyperplaneLP`, `worstCaseLogGrowth_sub_le_of_hyperplaneLP_max`,
    `exists_clampedAlgPartition_hyperplaneLP_eps_optimal`,
    `exists_clampedAlgPartition_singleton_eps_optimal`, `toyExample_joint_nonvacuity`.
-/

open Set
open scoped Matrix Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 4. Supporting Hyperplane LP, ε-Optimality, and Example 3.1 -/

/-- Supporting hyperplane approximation `hyperplaneEnvelope hM z (∑ i, K i * x j i)` of the
scenario logarithmic gross return `log (1 + ∑ i, K i * x j i)`. -/
noncomputable def approxScenarioReturn {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ) (j : Fin m) : ℝ :=
  hyperplaneEnvelope hM z (∑ i, K i * x j i)

theorem approxScenarioReturn_def {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ) (j : Fin m) :
    approxScenarioReturn hM z x K j = hyperplaneEnvelope hM z (∑ i, K i * x j i) := rfl

@[simp, grind =] theorem approxScenarioReturn_apply {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ) (j : Fin m) :
    approxScenarioReturn hM z x K j = hyperplaneEnvelope hM z (∑ i, K i * x j i) := rfl

/-- Approximate expected logarithmic growth rate `∑ j, p j * approxScenarioReturn hM z x K j`. -/
noncomputable def approxExpectedLogGrowth {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (K : Fin n → ℝ) : ℝ :=
  ∑ j, p j * approxScenarioReturn hM z x K j

theorem approxExpectedLogGrowth_def {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (K : Fin n → ℝ) :
    approxExpectedLogGrowth hM z x p K = ∑ j, p j * approxScenarioReturn hM z x K j := rfl

@[simp, grind =] theorem approxExpectedLogGrowth_apply {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (K : Fin n → ℝ) :
    approxExpectedLogGrowth hM z x p K = ∑ j, p j * approxScenarioReturn hM z x K j := rfl

/-- Worst-case approximate expected logarithmic growth rate over `Pset`. -/
noncomputable def approxWorstCaseLogGrowth {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (Pset : Set (Fin m → ℝ)) (K : Fin n → ℝ) : ℝ :=
  sInf ((fun p ↦ approxExpectedLogGrowth hM z x p K) '' Pset)

theorem approxWorstCaseLogGrowth_def {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (Pset : Set (Fin m → ℝ)) (K : Fin n → ℝ) :
    approxWorstCaseLogGrowth hM z x Pset K =
      sInf ((fun p ↦ approxExpectedLogGrowth hM z x p K) '' Pset) := rfl

/-- Decision variable type `(kL, kS, v, lam, Z, W)` for the supporting hyperplane LP. -/
abbrev HyperplaneLPVars (n m₀ m₁ m : ℕ) : Type :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ) × (Fin m → ℝ) × ℝ

/-- Objective `W - v ⬝ᵥ d₀ - lam ⬝ᵥ d₁` of the supporting hyperplane LP. -/
def hyperplaneLPObj {n m₀ m₁ m : ℕ} (d₀ : Fin m₀ → ℝ) (d₁ : Fin m₁ → ℝ)
    (sol : HyperplaneLPVars n m₀ m₁ m) : ℝ :=
  sol.2.2.2.2.2 - dotProduct sol.2.2.1 d₀ - dotProduct sol.2.2.2.1 d₁

theorem hyperplaneLPObj_def {n m₀ m₁ m : ℕ} (d₀ : Fin m₀ → ℝ) (d₁ : Fin m₁ → ℝ)
    (sol : HyperplaneLPVars n m₀ m₁ m) : hyperplaneLPObj d₀ d₁ sol =
      sol.2.2.2.2.2 - dotProduct sol.2.2.1 d₀ - dotProduct sol.2.2.2.1 d₁ := rfl

@[simp, grind =] theorem hyperplaneLPObj_apply {n m₀ m₁ m : ℕ} (d₀ : Fin m₀ → ℝ) (d₁ : Fin m₁ → ℝ)
    (sol : HyperplaneLPVars n m₀ m₁ m) : hyperplaneLPObj d₀ d₁ sol =
      sol.2.2.2.2.2 - dotProduct sol.2.2.1 d₀ - dotProduct sol.2.2.2.1 d₁ := rfl

/-- Feasibility predicate for the supporting hyperplane LP matching every constraint:
`lam ≥ 0`, `0 ≤ kL`, `kS ≤ 0`, `IsDiversifiedFeasible kMin kMax kL kS`, `∑ i, |kL i + kS i| ≤ L`,
`IsSplitSurvivalFeasible hm x kL kS`, hyperplane epigraph bounds on `Z`, and dual epigraph bounds
on `W`. -/
def IsHyperplaneLPFeasible {m n M m₀ m₁ : ℕ} (hm : 0 < m) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (L : ℝ) (kMin kMax : Fin n → ℝ) (sol : HyperplaneLPVars n m₀ m₁ m) : Prop :=
  let (kL, kS, v, lam, Z, W) := sol; (∀ r, 0 ≤ lam r) ∧ (∀ i, 0 ≤ kL i) ∧ (∀ i, kS i ≤ 0) ∧
    IsDiversifiedFeasible kMin kMax kL kS ∧ ∑ i, |kL i + kS i| ≤ L ∧
    IsSplitSurvivalFeasible hm x kL kS ∧
    (∀ j l, Z j ≤ logSupportingHyperplane (z l) (∑ i, (kL i + kS i) * x j i)) ∧
    (∀ j, W ≤ Z j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j)

theorem isHyperplaneLPFeasible_def {m n M m₀ m₁ : ℕ} (hm : 0 < m) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (L : ℝ) (kMin kMax : Fin n → ℝ) (sol : HyperplaneLPVars n m₀ m₁ m) :
    IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol = ((∀ r, 0 ≤ sol.2.2.2.1 r) ∧
      (∀ i, 0 ≤ sol.1 i) ∧ (∀ i, sol.2.1 i ≤ 0) ∧
      IsDiversifiedFeasible kMin kMax sol.1 sol.2.1 ∧ ∑ i, |sol.1 i + sol.2.1 i| ≤ L ∧
      IsSplitSurvivalFeasible hm x sol.1 sol.2.1 ∧ (∀ j l, sol.2.2.2.2.1 j ≤
        logSupportingHyperplane (z l) (∑ i, (sol.1 i + sol.2.1 i) * x j i)) ∧ (∀ j,
        sol.2.2.2.2.2 ≤ sol.2.2.2.2.1 j + (A₀ᵀ *ᵥ sol.2.2.1) j + (A₁ᵀ *ᵥ sol.2.2.2.1) j)) := rfl

@[simp, grind =] theorem isHyperplaneLPFeasible_iff {m n M m₀ m₁ : ℕ} {hm : 0 < m}
    {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ}
    {sol : HyperplaneLPVars n m₀ m₁ m} :
    IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol ↔ ((∀ r, 0 ≤ sol.2.2.2.1 r) ∧
      (∀ i, 0 ≤ sol.1 i) ∧ (∀ i, sol.2.1 i ≤ 0) ∧
      IsDiversifiedFeasible kMin kMax sol.1 sol.2.1 ∧ ∑ i, |sol.1 i + sol.2.1 i| ≤ L ∧
      IsSplitSurvivalFeasible hm x sol.1 sol.2.1 ∧ (∀ j l, sol.2.2.2.2.1 j ≤
        logSupportingHyperplane (z l) (∑ i, (sol.1 i + sol.2.1 i) * x j i)) ∧ (∀ j,
        sol.2.2.2.2.2 ≤ sol.2.2.2.2.1 j + (A₀ᵀ *ᵥ sol.2.2.1) j + (A₁ᵀ *ᵥ sol.2.2.2.1) j)) := Iff.rfl

/-- Purely linear feasibility variant of the supporting hyperplane LP replacing `∑ i, |kL i + kS i|
≤ L` by the linear inequality `∑ i, (kL i - kS i) ≤ L`. -/
def IsPureLinearHyperplaneLPFeasible {m n M m₀ m₁ : ℕ} (hm : 0 < m) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (L : ℝ) (kMin kMax : Fin n → ℝ) (sol : HyperplaneLPVars n m₀ m₁ m) : Prop :=
  let (kL, kS, v, lam, Z, W) := sol; (∀ r, 0 ≤ lam r) ∧ (∀ i, 0 ≤ kL i) ∧ (∀ i, kS i ≤ 0) ∧
    IsDiversifiedFeasible kMin kMax kL kS ∧ ∑ i, (kL i - kS i) ≤ L ∧
    IsSplitSurvivalFeasible hm x kL kS ∧
    (∀ j l, Z j ≤ logSupportingHyperplane (z l) (∑ i, (kL i + kS i) * x j i)) ∧
    (∀ j, W ≤ Z j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j)

theorem isPureLinearHyperplaneLPFeasible_def {m n M m₀ m₁ : ℕ} (hm : 0 < m) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (L : ℝ) (kMin kMax : Fin n → ℝ) (sol : HyperplaneLPVars n m₀ m₁ m) :
    IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol = ((∀ r, 0 ≤ sol.2.2.2.1 r) ∧
      (∀ i, 0 ≤ sol.1 i) ∧ (∀ i, sol.2.1 i ≤ 0) ∧
      IsDiversifiedFeasible kMin kMax sol.1 sol.2.1 ∧ ∑ i, (sol.1 i - sol.2.1 i) ≤ L ∧
      IsSplitSurvivalFeasible hm x sol.1 sol.2.1 ∧ (∀ j l, sol.2.2.2.2.1 j ≤
        logSupportingHyperplane (z l) (∑ i, (sol.1 i + sol.2.1 i) * x j i)) ∧ (∀ j,
        sol.2.2.2.2.2 ≤ sol.2.2.2.2.1 j + (A₀ᵀ *ᵥ sol.2.2.1) j + (A₁ᵀ *ᵥ sol.2.2.2.1) j)) := rfl

@[simp, grind =] theorem isPureLinearHyperplaneLPFeasible_iff {m n M m₀ m₁ : ℕ} {hm : 0 < m}
    {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ}
    {sol : HyperplaneLPVars n m₀ m₁ m} :
    IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol ↔ ((∀ r, 0 ≤ sol.2.2.2.1 r) ∧
      (∀ i, 0 ≤ sol.1 i) ∧ (∀ i, sol.2.1 i ≤ 0) ∧
      IsDiversifiedFeasible kMin kMax sol.1 sol.2.1 ∧ ∑ i, (sol.1 i - sol.2.1 i) ≤ L ∧
      IsSplitSurvivalFeasible hm x sol.1 sol.2.1 ∧ (∀ j l, sol.2.2.2.2.1 j ≤
        logSupportingHyperplane (z l) (∑ i, (sol.1 i + sol.2.1 i) * x j i)) ∧ (∀ j,
        sol.2.2.2.2.2 ≤ sol.2.2.2.2.1 j + (A₀ᵀ *ᵥ sol.2.2.1) j + (A₁ᵀ *ᵥ sol.2.2.2.1) j)) := Iff.rfl

private lemma isPureLinear_imp_isHyperplaneLPFeasible {m n M m₀ m₁ : ℕ} {hm : 0 < m}
    {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ}
    {sol : HyperplaneLPVars n m₀ m₁ m}
    (h : IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol) :
    IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol := by
  rcases h with ⟨hlam, hkL, hkS, hdiv, hL, hsurv, hZ, hW⟩
  exact ⟨hlam, hkL, hkS, hdiv, (Finset.sum_le_sum fun i _ ↦ abs_le.mpr
    ⟨by linarith [hkL i, hkS i], by linarith [hkL i, hkS i]⟩).trans hL, hsurv, hZ, hW⟩

private lemma split_pureLinear_of_isHyperplaneLPFeasible {m n M m₀ m₁ : ℕ} {hm : 0 < m}
    {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ}
    {sol : HyperplaneLPVars n m₀ m₁ m}
    (h : IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol) :
    IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax
        (posWeight (netWeight sol.1 sol.2.1), negWeight (netWeight sol.1 sol.2.1),
          sol.2.2.1, sol.2.2.2.1, sol.2.2.2.2.1, sol.2.2.2.2.2) ∧
      netWeight (posWeight (netWeight sol.1 sol.2.1)) (negWeight (netWeight sol.1 sol.2.1)) =
        netWeight sol.1 sol.2.1 ∧
      ∀ d₀ d₁, hyperplaneLPObj d₀ d₁
        (posWeight (netWeight sol.1 sol.2.1), negWeight (netWeight sol.1 sol.2.1),
          sol.2.2.1, sol.2.2.2.1, sol.2.2.2.2.1, sol.2.2.2.2.2) = hyperplaneLPObj d₀ d₁ sol := by
  rcases h with ⟨hlam, hkL, hkS, hdiv, hL, hsurv, hZ, hW⟩; let K := netWeight sol.1 sol.2.1
  have hnet : ∀ i, posWeight K i + negWeight K i = sol.1 i + sol.2.1 i := fun i ↦
    (congrFun (netWeight_posWeight_negWeight K) i).trans (netWeight_apply sol.1 sol.2.1 i)
  refine ⟨⟨hlam, posWeight_nonneg K, negWeight_nonpos K, fun i ↦ ?_, ?_, ?_, fun j l ↦ ?_, hW⟩,
    netWeight_posWeight_negWeight K, fun _ _ ↦ rfl⟩
  · have hi := (isDiversifiedFeasible_iff.mp hdiv) i
    rw [show posWeight K i + negWeight K i = sol.1 i + sol.2.1 i from hnet i]; exact hi
  · calc ∑ i, (posWeight K i - negWeight K i) = ∑ i, |K i| :=
        Finset.sum_congr rfl fun i _ ↦ posWeight_sub_negWeight_eq_abs K i
      _ = ∑ i, |sol.1 i + sol.2.1 i| := rfl
      _ ≤ L := hL
  · rw [isSplitSurvivalFeasible_iff] at hsurv ⊢
    exact (survivalLossExpr_posWeight_negWeight_le hm x hkL hkS).trans hsurv
  · have hsum : ∑ i, (posWeight K i + negWeight K i) * x j i =
        ∑ i, (sol.1 i + sol.2.1 i) * x j i := Finset.sum_congr rfl fun i _ ↦ by rw [hnet i]
    change sol.2.2.2.2.1 j ≤
      logSupportingHyperplane (z l) (∑ i, (posWeight K i + negWeight K i) * x j i)
    rw [hsum]; exact hZ j l

/-- Equivalence between pure-linear (`∑ i, (kL i - kS i) ≤ L`) and `ℓ₁`-split (`∑ i, |kL i +
kS i| ≤ L`) formulations of the supporting hyperplane LP. -/
theorem isMaxOn_pureLinearHyperplaneLP_iff {m n M m₀ m₁ : ℕ} (hm : 0 < m)
    (z : Fin M → ℝ) (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) (L : ℝ) (kMin kMax : Fin n → ℝ) :
    (∀ sol, IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol →
      (IsMaxOn (hyperplaneLPObj d₀ d₁)
        {s | IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol ↔
      IsMaxOn (hyperplaneLPObj d₀ d₁)
        {s | IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol)) ∧
    (∀ sol, IsMaxOn (hyperplaneLPObj d₀ d₁)
      {s | IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol →
      IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol →
      ∃ sol', IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol' ∧
        IsMaxOn (hyperplaneLPObj d₀ d₁)
          {s | IsPureLinearHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol' ∧
        netWeight sol'.1 sol'.2.1 = netWeight sol.1 sol.2.1 ∧
        hyperplaneLPObj d₀ d₁ sol' = hyperplaneLPObj d₀ d₁ sol) := by
  refine ⟨fun sol _ ↦ ⟨fun hmax s hs ↦ ?_, fun hmax s hs ↦
      hmax (isPureLinear_imp_isHyperplaneLPFeasible hs)⟩, fun sol hmax hs ↦ ?_⟩
  · obtain ⟨hs', -, heq⟩ := split_pureLinear_of_isHyperplaneLPFeasible hs
    have hle : hyperplaneLPObj d₀ d₁
        (posWeight (netWeight s.1 s.2.1), negWeight (netWeight s.1 s.2.1),
          s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2) ≤ hyperplaneLPObj d₀ d₁ sol := hmax hs'
    change hyperplaneLPObj d₀ d₁ s ≤ hyperplaneLPObj d₀ d₁ sol; linarith [heq d₀ d₁]
  · obtain ⟨hlin, hnet, heq⟩ := split_pureLinear_of_isHyperplaneLPFeasible hs
    refine ⟨_, hlin, fun s hs ↦ ?_, hnet, heq d₀ d₁⟩
    have hle : hyperplaneLPObj d₀ d₁ s ≤ hyperplaneLPObj d₀ d₁ sol :=
      hmax (isPureLinear_imp_isHyperplaneLPFeasible hs)
    change hyperplaneLPObj d₀ d₁ s ≤ hyperplaneLPObj d₀ d₁ _; linarith [heq d₀ d₁]

private lemma hyperplaneLPObj_le_approxWorstCaseLogGrowth {m n M m₀ m₁ : ℕ} {hm : 0 < m}
    (hM : 0 < M) {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ} {L : ℝ}
    {kMin kMax : Fin n → ℝ} (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    {sol : HyperplaneLPVars n m₀ m₁ m}
    (hfeas : IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol) :
    netWeight sol.1 sol.2.1 ∈ admissibleWeightSet hm x L kMin kMax ∧
      hyperplaneLPObj d₀ d₁ sol ≤
        approxWorstCaseLogGrowth hM z x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁)
          (netWeight sol.1 sol.2.1) := by
  rcases hfeas with ⟨hlam, hkL, hkS, hdiv, hL, hsurv, hZ, hW⟩
  refine ⟨⟨(sol.1, sol.2.1), ⟨⟨hkL, hkS, hL⟩, hsurv, hdiv⟩, rfl⟩, ?_⟩
  rw [approxWorstCaseLogGrowth_def]; refine le_csInf (hPne.image _) ?_; rintro _ ⟨p, hp, rfl⟩
  have hZ_le : ∀ j, sol.2.2.2.2.1 j ≤ approxScenarioReturn hM z x (netWeight sol.1 sol.2.1) j :=
    fun j ↦ by
      rw [approxScenarioReturn_apply, hyperplaneEnvelope_apply]
      exact Finset.le_inf' _ _ fun l _ ↦ by simpa [netWeight_apply] using hZ j l
  have hdual : hyperplaneLPObj d₀ d₁ sol ≤ worstCaseDualObj hm
      (approxScenarioReturn hM z x (netWeight sol.1 sol.2.1))
      A₀ d₀ A₁ d₁ sol.2.2.1 sol.2.2.2.1 := by
    rw [hyperplaneLPObj_apply, worstCaseDualObj_apply]
    have hinf : sol.2.2.2.2.2 ≤ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j ↦ approxScenarioReturn hM z x (netWeight sol.1 sol.2.1) j +
          (A₀ᵀ *ᵥ sol.2.2.1) j + (A₁ᵀ *ᵥ sol.2.2.2.1) j) :=
      Finset.le_inf' _ _ fun j _ ↦ by linarith [hW j, hZ_le j]
    linarith
  have hweak := worstCaseDualObj_le_dotProduct hm
    (approxScenarioReturn hM z x (netWeight sol.1 sol.2.1)) hp sol.2.2.1 hlam
  have hdot : dotProduct p (approxScenarioReturn hM z x (netWeight sol.1 sol.2.1)) =
      approxExpectedLogGrowth hM z x p (netWeight sol.1 sol.2.1) := by
    rw [approxExpectedLogGrowth_def]; rfl
  linarith

private lemma lift_admissible_to_hyperplaneLP {m n M m₀ m₁ : ℕ} {hm : 0 < m}
    (hM : 0 < M) {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ} {L : ℝ}
    {kMin kMax : Fin n → ℝ} (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    {K : Fin n → ℝ} (hK : K ∈ admissibleWeightSet hm x L kMin kMax) :
    ∃ sol : HyperplaneLPVars n m₀ m₁ m,
      IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol ∧ netWeight sol.1 sol.2.1 = K ∧
      hyperplaneLPObj d₀ d₁ sol =
        approxWorstCaseLogGrowth hM z x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) K := by
  rw [mem_admissibleWeightSet_iff] at hK; rcases hK with ⟨hL, hdiv, hsurv⟩
  let q : Fin m → ℝ := approxScenarioReturn hM z x K
  obtain ⟨v, lam, hlam, -, heq⟩ := exists_dual_maximizer_worstCaseDualObj hm q hPne
  let W := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j)
  let sol : HyperplaneLPVars n m₀ m₁ m := (posWeight K, negWeight K, v, lam, q, W)
  have hnet : ∀ i, posWeight K i + negWeight K i = K i := fun i ↦ by
    have := congrFun (netWeight_posWeight_negWeight K) i; rwa [netWeight_apply] at this
  have hfeas : IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol := by
    refine ⟨hlam, posWeight_nonneg K, negWeight_nonpos K, fun i ↦ ?_, ?_, hsurv, ?_, ?_⟩
    · simpa [sol, hnet i] using hdiv i
    · simpa [sol, hnet] using hL
    · intro j l; change approxScenarioReturn hM z x K j ≤
        logSupportingHyperplane (z l) (∑ i, (posWeight K i + negWeight K i) * x j i)
      simp_rw [hnet]; exact hyperplaneEnvelope_le_logSupportingHyperplane hM z l (∑ i, K i * x j i)
    · exact fun j ↦ Finset.inf'_le (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j)
        (Finset.mem_univ j)
  have hobj : hyperplaneLPObj d₀ d₁ sol =
      approxWorstCaseLogGrowth hM z x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) K := by
    have hfun : (fun p : Fin m → ℝ ↦ approxExpectedLogGrowth hM z x p K) =
        fun p ↦ dotProduct p q := by ext p; rw [approxExpectedLogGrowth_def]; rfl
    rw [hyperplaneLPObj_apply, approxWorstCaseLogGrowth_def, hfun, ← heq, worstCaseDualObj_apply]
  exact ⟨sol, hfeas, netWeight_posWeight_negWeight K, hobj⟩

/-- Exact correspondence between maximizers of the supporting hyperplane LP
(`IsHyperplaneLPFeasible`) and maximizers of `approxWorstCaseLogGrowth` over
`admissibleWeightSet hm x L kMin kMax`, with identical optimal objective values. -/
theorem isMaxOn_hyperplaneLP_iff_isMaxOn_approxWorstCaseLogGrowth {m n M m₀ m₁ : ℕ}
    (hm : 0 < m) (hM : 0 < M) (z : Fin M → ℝ) (x : Fin m → Fin n → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (L : ℝ) (kMin kMax : Fin n → ℝ)
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) {sol : HyperplaneLPVars n m₀ m₁ m}
    (hsol : IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol) :
    IsMaxOn (hyperplaneLPObj d₀ d₁)
        {s | IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol ↔
      IsMaxOn (approxWorstCaseLogGrowth hM z x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁))
          (admissibleWeightSet hm x L kMin kMax) (netWeight sol.1 sol.2.1) ∧
        hyperplaneLPObj d₀ d₁ sol = approxWorstCaseLogGrowth hM z x
          (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) (netWeight sol.1 sol.2.1) := by
  obtain ⟨hKmem, hle⟩ := hyperplaneLPObj_le_approxWorstCaseLogGrowth hM hPne hsol; constructor
  · intro hmax
    obtain ⟨sol', hfeas', hnet', hobj'⟩ :=
      lift_admissible_to_hyperplaneLP hM hPne (d₀ := d₀) (d₁ := d₁) hKmem
    have hEq := le_antisymm hle (hobj'.symm.trans_le (hmax hfeas'))
    refine ⟨fun K hK ↦ ?_, hEq⟩
    obtain ⟨s', hs', -, hsObj⟩ := lift_admissible_to_hyperplaneLP hM hPne (d₀ := d₀) (d₁ := d₁) hK
    exact hsObj.symm.trans_le ((hmax hs').trans_eq hEq)
  · rintro ⟨hmaxK, hEq⟩ s hs
    obtain ⟨hsK, hsle⟩ := hyperplaneLPObj_le_approxWorstCaseLogGrowth hM hPne hs
    exact hsle.trans ((hmaxK hsK).trans_eq hEq.symm)

private lemma continuous_approxWorstCaseLogGrowth {m n M : ℕ} (hM : 0 < M) (z : Fin M → ℝ)
    (x : Fin m → Fin n → ℝ) {Pset : Set (Fin m → ℝ)} (hPne : Pset.Nonempty)
    (hPsub : Pset ⊆ Optimization.probSimplex m) :
    Continuous (approxWorstCaseLogGrowth hM z x Pset) := by
  have hcont_env : Continuous (hyperplaneEnvelope hM z) := by
    rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
    let Lmax := Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun l ↦ |logTangentSlope (z l)|)
    have hLmax : ∀ l, |logTangentSlope (z l)| ≤ Lmax :=
      fun l ↦ Finset.le_sup' (fun l ↦ |logTangentSlope (z l)|) (Finset.mem_univ l)
    have hLpos : 0 < Lmax + 1 := by
      linarith [abs_nonneg (logTangentSlope (z ⟨0, hM⟩)), hLmax ⟨0, hM⟩]
    refine ⟨ε / (Lmax + 1), div_pos hε hLpos, fun {u} hu ↦ ?_⟩
    have hlip : ∀ a b : ℝ,
        hyperplaneEnvelope hM z a - hyperplaneEnvelope hM z b ≤ (Lmax + 1) * |a - b| :=
      fun a b ↦ by
        rw [hyperplaneEnvelope_apply, hyperplaneEnvelope_apply]
        obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun l ↦ logSupportingHyperplane (z l) b)
        have ha := Finset.inf'_le (fun l ↦ logSupportingHyperplane (z l) a) (Finset.mem_univ l)
        have hdiff : logSupportingHyperplane (z l) a - logSupportingHyperplane (z l) b =
            logTangentSlope (z l) * (a - b) := by simp only [logSupportingHyperplane_apply]; ring
        have hmul : logTangentSlope (z l) * (a - b) ≤ |logTangentSlope (z l)| * |a - b| := by
          rw [← abs_mul]; exact le_abs_self _
        have hmul2 : |logTangentSlope (z l)| * |a - b| ≤ (Lmax + 1) * |a - b| :=
          mul_le_mul_of_nonneg_right (by linarith [hLmax l]) (abs_nonneg (a - b))
        rw [hl]; linarith
    rw [Real.dist_eq, abs_lt]; rw [Real.dist_eq] at hu
    have hlt : (Lmax + 1) * |u - u₀| < ε := by rw [mul_comm]; exact (lt_div_iff₀ hLpos).mp hu
    have h1 := hlip u u₀; have h2 := hlip u₀ u; rw [abs_sub_comm] at h2
    exact ⟨by linarith, by linarith⟩
  have hcont_ret : ∀ j, Continuous (fun K : Fin n → ℝ ↦ approxScenarioReturn hM z x K j) :=
    fun j ↦ hcont_env.comp
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
  rw [continuous_iff_continuousAt]; intro K₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hupper : Continuous
      (fun K ↦ ∑ j, |approxScenarioReturn hM z x K j - approxScenarioReturn hM z x K₀ j|) :=
    continuous_finsetSum _ fun j _ ↦ ((hcont_ret j).sub continuous_const).abs
  rcases Metric.continuousAt_iff.mp (hupper.continuousAt (x := K₀)) ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun {K} hdist ↦ ?_⟩; have hbound := hball hdist
  have h0 : ∑ j, |approxScenarioReturn hM z x K₀ j - approxScenarioReturn hM z x K₀ j| = 0 := by
    simp
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    at hbound
  have hbdd : ∀ A, BddBelow ((fun p ↦ approxExpectedLogGrowth hM z x p A) '' Pset) := fun A ↦
    ⟨-∑ j, |approxScenarioReturn hM z x A j|, by
      rintro _ ⟨p, hp, rfl⟩; have hp_mem := hPsub hp
      refine neg_le_of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, abs_of_nonneg (hp_mem.1 j)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Optimization.probSimplex_le_one hp_mem j)⟩
  have hhalf : ∀ A B : Fin n → ℝ, approxWorstCaseLogGrowth hM z x Pset A -
      ∑ j, |approxScenarioReturn hM z x A j - approxScenarioReturn hM z x B j| ≤
      approxWorstCaseLogGrowth hM z x Pset B := fun A B ↦ by
    rw [approxWorstCaseLogGrowth_def, approxWorstCaseLogGrowth_def]
    refine le_csInf (hPne.image _) ?_; rintro _ ⟨p, hp, rfl⟩; have hp_mem := hPsub hp
    have hexp : approxExpectedLogGrowth hM z x p A - approxExpectedLogGrowth hM z x p B ≤
        ∑ j, |approxScenarioReturn hM z x A j - approxScenarioReturn hM z x B j| := by
      simp only [approxExpectedLogGrowth_def, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg (hp_mem.1 j)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Optimization.probSimplex_le_one hp_mem j)
    linarith [csInf_le (hbdd A) ⟨p, hp, rfl⟩]
  have hsymm : ∑ j, |approxScenarioReturn hM z x K₀ j - approxScenarioReturn hM z x K j| =
      ∑ j, |approxScenarioReturn hM z x K j - approxScenarioReturn hM z x K₀ j| :=
    Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hhalf K₀ K, hsymm], by linarith [hhalf K K₀]⟩

/-- Attainment for the supporting hyperplane LP whenever `polyhedralAmbiguitySet` and
`admissibleWeightSet` are nonempty. -/
theorem exists_isMaxOn_hyperplaneLP {m n M m₀ m₁ : ℕ} (hm : 0 < m) (hM : 0 < M)
    (z : Fin M → ℝ) (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) (L : ℝ) (kMin kMax : Fin n → ℝ)
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    (hKne : (admissibleWeightSet hm x L kMin kMax).Nonempty) :
    ∃ sol : HyperplaneLPVars n m₀ m₁ m, IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol ∧
      IsMaxOn (hyperplaneLPObj d₀ d₁)
        {s | IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol ∧
      IsMaxOn (approxWorstCaseLogGrowth hM z x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁))
        (admissibleWeightSet hm x L kMin kMax) (netWeight sol.1 sol.2.1) ∧
      hyperplaneLPObj d₀ d₁ sol = approxWorstCaseLogGrowth hM z x
        (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) (netWeight sol.1 sol.2.1) := by
  have hcont := continuous_approxWorstCaseLogGrowth hM z x hPne
    (polyhedralAmbiguitySet_subset_probSimplex A₀ d₀ A₁ d₁)
  obtain ⟨Kstar, hKstar, hmaxK⟩ :=
    (isCompact_admissibleWeightSet hm x L kMin kMax).exists_isMaxOn hKne hcont.continuousOn
  obtain ⟨sol, hfeas, hnet, hobj⟩ :=
    lift_admissible_to_hyperplaneLP hM hPne (d₀ := d₀) (d₁ := d₁) hKstar
  rw [← hnet] at hmaxK hobj
  exact ⟨sol, hfeas, (isMaxOn_hyperplaneLP_iff_isMaxOn_approxWorstCaseLogGrowth hm hM z x A₀ d₀ A₁
    d₁ L kMin kMax hPne hfeas).mpr ⟨hmaxK, hobj⟩, hmaxK, hobj⟩

/-- Uniform `ε`-optimality bound for any maximizer `sol` of the supporting hyperplane LP. -/
theorem worstCaseLogGrowth_sub_le_of_hyperplaneLP_max {m n M m₀ m₁ : ℕ}
    (hm : 0 < m) (hM : 0 < M) {z : Fin M → ℝ} {x : Fin m → Fin n → ℝ}
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ} {xMin xMax ε : ℝ}
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    (hsolv : IsStrictlySolventOn x (admissibleWeightSet hm x L kMin kMax))
    (hz : ∀ l, -1 < z l)
    (hret : ∀ K ∈ admissibleWeightSet hm x L kMin kMax, ∀ j, ∑ i, K i * x j i ∈ Set.Icc xMin xMax)
    (herr : ∀ u ∈ Set.Icc xMin xMax, |Real.log (1 + u) - hyperplaneEnvelope hM z u| ≤ ε)
    {sol : HyperplaneLPVars n m₀ m₁ m}
    (hfeas : IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol)
    (hmaxLP : IsMaxOn (hyperplaneLPObj d₀ d₁)
      {s | IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol)
    {Kstar : Fin n → ℝ} (hKstar : Kstar ∈ admissibleWeightSet hm x L kMin kMax)
    (hmaxTrue : IsMaxOn (worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁))
      (admissibleWeightSet hm x L kMin kMax) Kstar) :
    let P := polyhedralAmbiguitySet A₀ d₀ A₁ d₁; let K_h := netWeight sol.1 sol.2.1
    (0 ≤ worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P K_h ∧
      worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P K_h ≤ ε) ∧
    (0 ≤ hyperplaneLPObj d₀ d₁ sol - worstCaseLogGrowth x P Kstar ∧
      hyperplaneLPObj d₀ d₁ sol - worstCaseLogGrowth x P Kstar ≤ ε) := by
  let P := polyhedralAmbiguitySet A₀ d₀ A₁ d₁; let Kset := admissibleWeightSet hm x L kMin kMax
  let K_h := netWeight sol.1 sol.2.1
  have hPsub := polyhedralAmbiguitySet_subset_probSimplex A₀ d₀ A₁ d₁
  have hKh_mem : K_h ∈ Kset := (hyperplaneLPObj_le_approxWorstCaseLogGrowth hM hPne hfeas).1
  obtain ⟨hmaxApprox, hobjEq⟩ := (isMaxOn_hyperplaneLP_iff_isMaxOn_approxWorstCaseLogGrowth
    hm hM z x A₀ d₀ A₁ d₁ L kMin kMax hPne hfeas).mp hmaxLP
  have hbound_pt : ∀ K ∈ Kset, worstCaseLogGrowth x P K ≤ approxWorstCaseLogGrowth hM z x P K ∧
      approxWorstCaseLogGrowth hM z x P K ≤ worstCaseLogGrowth x P K + ε := fun K hK ↦ by
    have hpoint : ∀ p ∈ P, expectedLogGrowthRate x p K ≤ approxExpectedLogGrowth hM z x p K ∧
        approxExpectedLogGrowth hM z x p K ≤ expectedLogGrowthRate x p K + ε := fun p hp ↦ by
      obtain ⟨hp_nn, hp_sum⟩ := Optimization.mem_probSimplex_iff.mp (hPsub hp)
      rw [expectedLogGrowthRate_def, approxExpectedLogGrowth_def]
      have hterm : ∀ j : Fin m, scenarioLogReturn x K j ≤ approxScenarioReturn hM z x K j ∧
          approxScenarioReturn hM z x K j ≤ scenarioLogReturn x K j + ε := fun j ↦ by
        rw [scenarioLogReturn_def, approxScenarioReturn_apply]
        have h1 : Real.log (1 + ∑ i, K i * x j i) ≤ hyperplaneEnvelope hM z (∑ i, K i * x j i) :=
          log_one_add_le_hyperplaneEnvelope hM hz
            (by linarith [isStrictlySolventOn_iff.mp hsolv K hK j])
        have h2 := herr _ (hret K hK j)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)] at h2; exact ⟨h1, by linarith⟩
      refine ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j).1 (hp_nn j), ?_⟩
      calc ∑ j, p j * approxScenarioReturn hM z x K j
            ≤ ∑ j, p j * (scenarioLogReturn x K j + ε) := Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hterm j).2 (hp_nn j)
        _ = (∑ j, p j * scenarioLogReturn x K j) + (∑ j, p j) * ε := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ j, p j * scenarioLogReturn x K j) + ε := by rw [hp_sum, one_mul]
    refine ⟨le_csInf (hPne.image _) ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact (worstCaseLogGrowth_le_of_mem hPsub hp K).trans (hpoint p hp).1
    · rw [approxWorstCaseLogGrowth_def]
      obtain ⟨pStar, hpStar, -, hpEq⟩ := exists_isMinOn_worstCaseELG x K A₀ d₀ A₁ d₁ hPne
      have hbdd_app : BddBelow ((fun p ↦ approxExpectedLogGrowth hM z x p K) '' P) :=
        ⟨worstCaseLogGrowth x P K, by
          rintro _ ⟨p, hp, rfl⟩
          exact (worstCaseLogGrowth_le_of_mem hPsub hp K).trans (hpoint p hp).1⟩
      linarith [csInf_le hbdd_app ⟨pStar, hpStar, rfl⟩, (hpoint pStar hpStar).2]
  have h1 := hbound_pt Kstar hKstar; have h2 := hbound_pt K_h hKh_mem
  have hopt_true : worstCaseLogGrowth x P K_h ≤ worstCaseLogGrowth x P Kstar := hmaxTrue hKh_mem
  have hopt_app : approxWorstCaseLogGrowth hM z x P Kstar ≤
      approxWorstCaseLogGrowth hM z x P K_h := hmaxApprox hKstar
  have hobj_eq : hyperplaneLPObj d₀ d₁ sol = approxWorstCaseLogGrowth hM z x P K_h := hobjEq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- End-to-end Algorithm 1 convergence theorem: for every `ε > 0`, nonempty polyhedral ambiguity
set `P`, and nonempty strictly solvent `Kset = admissibleWeightSet hm x L kMin kMax`, Algorithm 1's
clamped supporting hyperplane partition produces a solvable supporting hyperplane LP whose optimal
portfolio `K_h` satisfies `0 ≤ worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P K_h ≤ ε`. -/
theorem exists_clampedAlgPartition_hyperplaneLP_eps_optimal {m n m₀ m₁ : ℕ} (hm : 0 < m)
    {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    (hKne : (admissibleWeightSet hm x L kMin kMax).Nonempty)
    (hsolv : IsStrictlySolventOn x (admissibleWeightSet hm x L kMin kMax)) :
    ∃ (M : ℕ) (z : Fin M → ℝ) (sol : HyperplaneLPVars n m₀ m₁ m) (Kstar : Fin n → ℝ),
      0 < M ∧ (∀ l, -1 < z l) ∧ IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax sol ∧
      IsMaxOn (hyperplaneLPObj d₀ d₁)
        {s | IsHyperplaneLPFeasible hm z x A₀ A₁ L kMin kMax s} sol ∧
      Kstar ∈ admissibleWeightSet hm x L kMin kMax ∧
      IsMaxOn (worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁))
        (admissibleWeightSet hm x L kMin kMax) Kstar ∧
      let P := polyhedralAmbiguitySet A₀ d₀ A₁ d₁; let K_h := netWeight sol.1 sol.2.1
      (0 ≤ worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P K_h ∧
        worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P K_h ≤ ε) ∧
      (0 ≤ hyperplaneLPObj d₀ d₁ sol - worstCaseLogGrowth x P Kstar ∧
        hyperplaneLPObj d₀ d₁ sol - worstCaseLogGrowth x P Kstar ≤ ε) := by
  obtain ⟨xMin, xMax, hxMin, _, _, hret⟩ :=
    exists_return_bounds_of_isCompact_isStrictlySolventOn hm hKne
      (isCompact_admissibleWeightSet hm x L kMin kMax) hsolv
  let xMax' := max xMax (xMin + 1)
  have hxMax'_gt : xMin < xMax' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let M := optimalSubintervalCount ε xMin xMax' hε hxMin hxMax'_gt + 1
  have hM : 0 < M := Nat.succ_pos _; let z := clampedAlgPartition ε xMin xMax' hε hxMin hxMax'_gt
  have hz : ∀ l, -1 < z l := fun l ↦ by
    have h0 := clampedAlgPartition_zero hε hxMin hxMax'_gt
    linarith [(strictMono_clampedAlgPartition hε hxMin hxMax'_gt).monotone (Fin.zero_le l)]
  obtain ⟨sol, hfeas, hmaxLP, -, -⟩ :=
    exists_isMaxOn_hyperplaneLP hm hM z x A₀ d₀ A₁ d₁ L kMin kMax hPne hKne
  obtain ⟨Kstar, hKstar, hmaxTrue⟩ := exists_isMaxOn_worstCaseLogGrowth hKne
    (isCompact_admissibleWeightSet hm x L kMin kMax) hsolv hPne
    (polyhedralAmbiguitySet_subset_probSimplex A₀ d₀ A₁ d₁)
  exact ⟨M, z, sol, Kstar, hM, hz, hfeas, hmaxLP, hKstar, hmaxTrue,
    worstCaseLogGrowth_sub_le_of_hyperplaneLP_max hm hM hPne hsolv hz
      (fun K hK j ↦ ⟨(hret K hK j).1, (hret K hK j).2.trans (le_max_left _ _)⟩)
      (abs_log_sub_hyperplaneEnvelope_clampedAlgPartition_le hε hxMin hxMax'_gt)
      hfeas hmaxLP hKstar hmaxTrue⟩

/-- No-ambiguity singleton specialization of `exists_clampedAlgPartition_hyperplaneLP_eps_optimal`
for a known distribution `p ∈ Optimization.probSimplex m`. -/
theorem exists_clampedAlgPartition_singleton_eps_optimal {m n : ℕ} (hm : 0 < m)
    {x : Fin m → Fin n → ℝ} {p : Fin m → ℝ} {L : ℝ} {kMin kMax : Fin n → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hp : p ∈ Optimization.probSimplex m)
    (hKne : (admissibleWeightSet hm x L kMin kMax).Nonempty)
    (hsolv : IsStrictlySolventOn x (admissibleWeightSet hm x L kMin kMax)) :
    ∃ (M : ℕ) (z : Fin M → ℝ) (sol : HyperplaneLPVars n 0 (m + m) m) (Kstar : Fin n → ℝ),
      0 < M ∧ (∀ l, -1 < z l) ∧
      IsHyperplaneLPFeasible hm z x (Matrix.of ![]) (boxConstraintMatrix m) L kMin kMax sol ∧
      IsMaxOn (hyperplaneLPObj ![] (boxConstraintRHS p 0))
        {s | IsHyperplaneLPFeasible hm z x (Matrix.of ![]) (boxConstraintMatrix m) L kMin kMax s}
        sol ∧
      Kstar ∈ admissibleWeightSet hm x L kMin kMax ∧
      IsMaxOn (expectedLogGrowthRate x p) (admissibleWeightSet hm x L kMin kMax) Kstar ∧
      let K_h := netWeight sol.1 sol.2.1
      0 ≤ expectedLogGrowthRate x p Kstar - expectedLogGrowthRate x p K_h ∧
      expectedLogGrowthRate x p Kstar - expectedLogGrowthRate x p K_h ≤ ε := by
  have hbox_eq : boxAmbiguitySet p 0 = ({p} : Set (Fin m → ℝ)) := by
    ext q; rw [mem_boxAmbiguitySet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hq⟩ ↦ funext fun j ↦ ?_, fun hq ↦ by subst hq; exact ⟨hp, fun j ↦ by simp⟩⟩
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hq j))
  have hPeq : polyhedralAmbiguitySet (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ) (![] : Fin 0 → ℝ)
      (boxConstraintMatrix m) (boxConstraintRHS p 0) = ({p} : Set (Fin m → ℝ)) := by
    rw [← boxAmbiguitySet_eq_polyhedralAmbiguitySet, hbox_eq]
  have hPne : (polyhedralAmbiguitySet (Matrix.of ![] : Matrix (Fin 0) (Fin m) ℝ)
      (![] : Fin 0 → ℝ) (boxConstraintMatrix m) (boxConstraintRHS p 0)).Nonempty := by
    rw [hPeq]; exact ⟨p, rfl⟩
  have hworst : ∀ K, worstCaseLogGrowth x (polyhedralAmbiguitySet (Matrix.of ![]) ![]
      (boxConstraintMatrix m) (boxConstraintRHS p 0)) K = expectedLogGrowthRate x p K := fun K ↦ by
    rw [worstCaseLogGrowth_def, hPeq, Set.image_singleton, csInf_singleton]
  obtain ⟨M, z, sol, Kstar, hM, hz, hfeas, hmaxLP, hKstar, hmaxTrue, hgap, _⟩ :=
    exists_clampedAlgPartition_hyperplaneLP_eps_optimal hm hε hPne hKne hsolv
  exact ⟨M, z, sol, Kstar, hM, hz, hfeas, hmaxLP, hKstar,
    fun K hK ↦ by simpa only [hworst] using hmaxTrue hK, by simpa only [hworst] using hgap⟩

/-- Scenario return matrix `![![1/10, -1/10], ![-1/4, 3/10]]` of the two-asset toy example. -/
noncomputable def toyExampleScenarios : Fin 2 → Fin 2 → ℝ :=
  ![![1 / 10, -1 / 10], ![-1 / 4, 3 / 10]]

theorem toyExampleScenarios_def :
    toyExampleScenarios = ![![1 / 10, -1 / 10], ![-1 / 4, 3 / 10]] := rfl

/-- Nominal probability distribution `![7/10, 3/10]` of the two-asset toy example. -/
noncomputable def toyExampleNominalProb : Fin 2 → ℝ := ![7 / 10, 3 / 10]

theorem toyExampleNominalProb_def : toyExampleNominalProb = ![7 / 10, 3 / 10] := rfl

/-- Joint non-vacuity verification on the Section 3.2 two-asset toy example (`γ = 1/10`, `L = 1`,
`kMin = ![0, 0]`, `kMax = ![1/2, 1/2]`): `relativeBoxAmbiguitySet` contains multiple distinct
distributions, `admissibleWeightSet` contains interior portfolio `![3/10, 1/2]` and is strictly
solvent, and both the polyhedral dual reformulation and Algorithm 1 `ε`-optimal hyperplane LP
convergence apply simultaneously. -/
theorem toyExample_joint_nonvacuity {ε : ℝ} (hε : 0 < ε) :
    let hm : 0 < 2 := Nat.zero_lt_two; let x := toyExampleScenarios
    let pBar := toyExampleNominalProb; let P := relativeBoxAmbiguitySet pBar (1 / 10)
    let Kset := admissibleWeightSet hm x 1 ![0, 0] ![1 / 2, 1 / 2]
    let pAlt : Fin 2 → ℝ := ![73 / 100, 27 / 100]
    (∀ j i, -1 < x j i) ∧ pBar ∈ P ∧ pAlt ∈ P ∧ pAlt ≠ pBar ∧
      (![3 / 10, 1 / 2] : Fin 2 → ℝ) ∈ Kset ∧ IsStrictlySolventOn x Kset ∧
      (∃ zStar ∈ boxPortfolioDualFeasible Kset,
        IsMaxOn (boxPortfolioDualObj hm x pBar ((1 / 10 : ℝ) • pBar))
          (boxPortfolioDualFeasible Kset) zStar ∧
        boxPortfolioDualObj hm x pBar ((1 / 10 : ℝ) • pBar) zStar =
          worstCaseLogGrowth x P zStar.1) ∧
      (∃ (M : ℕ) (z : Fin M → ℝ) (sol : HyperplaneLPVars 2 0 4 2) (Kstar : Fin 2 → ℝ),
        0 < M ∧ (∀ l, -1 < z l) ∧ IsHyperplaneLPFeasible hm z x (Matrix.of ![])
          (boxConstraintMatrix 2) 1 ![0, 0] ![1 / 2, 1 / 2] sol ∧
        IsMaxOn (hyperplaneLPObj ![] (boxConstraintRHS pBar ((1 / 10 : ℝ) • pBar)))
          {s | IsHyperplaneLPFeasible hm z x (Matrix.of ![]) (boxConstraintMatrix 2)
            1 ![0, 0] ![1 / 2, 1 / 2] s} sol ∧
        Kstar ∈ Kset ∧ IsMaxOn (worstCaseLogGrowth x P) Kset Kstar ∧
        0 ≤ worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P (netWeight sol.1 sol.2.1) ∧
        worstCaseLogGrowth x P Kstar - worstCaseLogGrowth x P (netWeight sol.1 sol.2.1) ≤ ε) := by
  dsimp only
  let hm : 0 < 2 := Nat.zero_lt_two; let x := toyExampleScenarios
  let pBar := toyExampleNominalProb; let P := relativeBoxAmbiguitySet pBar (1 / 10)
  let Kset := admissibleWeightSet hm x 1 ![0, 0] ![1 / 2, 1 / 2]
  let pAlt : Fin 2 → ℝ := ![73 / 100, 27 / 100]
  have hx : ∀ j i, -1 < x j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [x, toyExampleScenarios_def]
  have hpBar_simp : pBar ∈ Optimization.probSimplex 2 := by
    rw [Optimization.mem_probSimplex_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [pBar, toyExampleNominalProb_def],
      by rw [Fin.sum_univ_two]; norm_num [pBar, toyExampleNominalProb_def]⟩
  have hpBar_mem : pBar ∈ P := self_mem_relativeBoxAmbiguitySet hpBar_simp (by norm_num)
  have hpAlt_mem : pAlt ∈ P := by
    rw [mem_relativeBoxAmbiguitySet_iff, Optimization.mem_probSimplex_iff]
    refine ⟨⟨fun j ↦ by fin_cases j <;> norm_num [pAlt],
      by rw [Fin.sum_univ_two]; norm_num [pAlt]⟩, fun j ↦ ?_⟩
    fin_cases j <;> norm_num [pAlt, pBar, toyExampleNominalProb_def]
  have hp_ne : pAlt ≠ pBar := fun h ↦ by
    have h0 := congrFun h 0; norm_num [pAlt, pBar, toyExampleNominalProb_def] at h0
  have hmin0 : -1 / 4 ≤ scenarioMin hm x 0 := by
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x, toyExampleScenarios_def]
  have hmin1 : -1 / 10 ≤ scenarioMin hm x 1 := by
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x, toyExampleScenarios_def]
  have hK_mem : (![3 / 10, 1 / 2] : Fin 2 → ℝ) ∈ Kset := by
    rw [mem_admissibleWeightSet_iff]
    refine ⟨by rw [Fin.sum_univ_two]; norm_num, fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [survivalLossExpr_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [posWeight_apply, negWeight_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha : |min (scenarioMin hm x 0) 0| ≤ 1 / 4 := by
      rw [abs_of_nonpos (min_le_right _ 0)]
      linarith [le_min hmin0 (by norm_num : (-1 / 4 : ℝ) ≤ 0)]
    have hb : |min (scenarioMin hm x 1) 0| ≤ 1 / 10 := by
      rw [abs_of_nonpos (min_le_right _ 0)]
      linarith [le_min hmin1 (by norm_num : (-1 / 10 : ℝ) ≤ 0)]
    have h0 : max (3 / 10 : ℝ) 0 = 3 / 10 ∧ max (1 / 2 : ℝ) 0 = 1 / 2 ∧
        min (3 / 10 : ℝ) 0 = 0 ∧ min (1 / 2 : ℝ) 0 = 0 := by norm_num
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; linarith
  have hsolv : IsStrictlySolventOn x Kset := fun K hK j ↦ by
    have hbox := (mem_admissibleWeightSet_iff.mp hK).2.1
    have hb0 := hbox 0; have hb1 := hbox 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
    fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [x, toyExampleScenarios_def] <;> linarith
  have hPne_box : (boxAmbiguitySet pBar ((1 / 10 : ℝ) • pBar)).Nonempty := ⟨pBar, hpBar_mem⟩
  have hPeq_poly : P = polyhedralAmbiguitySet (Matrix.of ![] : Matrix (Fin 0) (Fin 2) ℝ)
      (![] : Fin 0 → ℝ) (boxConstraintMatrix 2) (boxConstraintRHS pBar ((1 / 10 : ℝ) • pBar)) :=
    boxAmbiguitySet_eq_polyhedralAmbiguitySet pBar ((1 / 10 : ℝ) • pBar)
  have hPne_poly : (polyhedralAmbiguitySet (Matrix.of ![] : Matrix (Fin 0) (Fin 2) ℝ)
      (![] : Fin 0 → ℝ) (boxConstraintMatrix 2)
      (boxConstraintRHS pBar ((1 / 10 : ℝ) • pBar))).Nonempty := by
    rw [← hPeq_poly]; exact ⟨pBar, hpBar_mem⟩
  obtain ⟨Kstar₀, hKstar₀, hmax₀⟩ := exists_isMaxOn_worstCaseLogGrowth ⟨![3 / 10, 1 / 2], hK_mem⟩
    (isCompact_admissibleWeightSet hm x _ _ _) hsolv hPne_poly
    (polyhedralAmbiguitySet_subset_probSimplex _ _ _ _)
  have hmax₀' : IsMaxOn (worstCaseLogGrowth x (boxAmbiguitySet pBar ((1 / 10 : ℝ) • pBar)))
      Kset Kstar₀ := by change IsMaxOn (worstCaseLogGrowth x P) Kset Kstar₀; rwa [hPeq_poly]
  obtain ⟨lamStar, hfeas_box, hmax_box, hEq_box⟩ :=
    (isMaxOn_boxAmbiguitySet_iff_exists_dual_isMaxOn hm x hPne_box hKstar₀).mp hmax₀'
  obtain ⟨M, z, sol, Kstar, hM, hz, hfeas, hmaxLP, hKstar, hmaxTrue, hgap, _⟩ :=
    exists_clampedAlgPartition_hyperplaneLP_eps_optimal hm hε hPne_poly
      ⟨![3 / 10, 1 / 2], hK_mem⟩ hsolv
  exact ⟨hx, hpBar_mem, hpAlt_mem, hp_ne, hK_mem, hsolv,
    ⟨(Kstar₀, lamStar), hfeas_box, hmax_box, hEq_box⟩, M, z, sol, Kstar, hM, hz, hfeas, hmaxLP,
    hKstar, by simpa only [← hPeq_poly] using hmaxTrue, by simpa only [← hPeq_poly] using hgap⟩

end Papers.arxiv_2202_03858

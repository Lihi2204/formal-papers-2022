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

public import Papers.arxiv_2202_03858.ExpectedLogGrowth

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Polyhedral Distributional Ambiguity and Strong Linear Programming Duality

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
polyhedral ambiguity sets $\mathcal{P} = \{p \in S_m : A_0 p = d_0,\; A_1 p \le d_1\}$, primal
attainment of worst-case expected logarithmic growth, unconditional strong linear programming
duality with dual attainment, and concavity of the joint dual portfolio problem from Section 2.6 of
Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting Hyperplane Approximation
Approach* (`arXiv:2202.03858v1`, `main.tex`).

## Main declarations

- `polyhedralAmbiguitySet`, `polyhedralAmbiguitySet_eq_simplexLPEqIneqFeasible`,
  `polyhedralAmbiguitySet_subset_probSimplex`, `isCompact_polyhedralAmbiguitySet`,
  `isClosed_polyhedralAmbiguitySet`, `convex_polyhedralAmbiguitySet`,
  `pos_of_polyhedralAmbiguitySet_nonempty`, `exists_isMinOn_dotProduct_polyhedralAmbiguitySet`,
  `exists_isMinOn_worstCaseELG`.
- `worstCaseLagrangian`, `worstCaseDualObj`, `sInf_worstCaseLagrangian_probSimplex`,
  `worstCaseDualObj_le_dotProduct`, `exists_dual_maximizer_worstCaseDualObj`,
  `sInf_dotProduct_eq_sSup_worstCaseDualObj`.
- `robustPortfolioDualObj`, `robustPortfolioDualFeasible`, `worstCaseLogGrowth_eq_sSup_dual`,
  `isMaxOn_worstCaseLogGrowth_iff_exists_dual_isMaxOn`,
  `sSup_worstCaseLogGrowth_eq_sSup_robustPortfolioDualObj`,
  `exists_isMaxOn_robustPortfolioDualObj`, `convex_robustPortfolioDualFeasible`,
  `concaveOn_robustPortfolioDualObj`, `unbounded_worstCaseDualObj_of_empty_witness`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 2.6 (,
    , and
    , `lines 520–604`):
    `polyhedralAmbiguitySet`, `exists_isMinOn_worstCaseELG`, `worstCaseLagrangian`,
    `worstCaseDualObj`, `sInf_dotProduct_eq_sSup_worstCaseDualObj`, `robustPortfolioDualObj`,
    `robustPortfolioDualFeasible`, `isMaxOn_worstCaseLogGrowth_iff_exists_dual_isMaxOn`,
    `sSup_worstCaseLogGrowth_eq_sSup_robustPortfolioDualObj`, `concaveOn_robustPortfolioDualObj`.

## Formalization Notes

- Problem 2.1 (`main.tex:537`) prints `$\sum_{i=1}^n p_j = 1$` for `$\sum_{j=1}^m p_j = 1$`, and
  concavity in Theorem 2.1 (`main.tex:545–555`) requires strict scenario solvency
  `IsStrictlySolventOn` and nonemptiness of `polyhedralAmbiguitySet`
  (`unbounded_worstCaseDualObj_of_empty_witness`).
-/

open Set
open scoped Matrix Topology

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 1. Polyhedral Ambiguity Set and Primal Attainment of Worst-Case Expected Log-Growth -/

/-- Polyhedral ambiguity set of discrete distributions `p ∈ Optimization.probSimplex m` satisfying
`A₀ *ᵥ p = d₀` and `A₁ *ᵥ p ≤ d₁`. -/
def polyhedralAmbiguitySet {m m₀ m₁ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) : Set (Fin m → ℝ) :=
  {p ∈ Optimization.probSimplex m | A₀ *ᵥ p = d₀ ∧ A₁ *ᵥ p ≤ d₁}

theorem polyhedralAmbiguitySet_def {m m₀ m₁ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) : polyhedralAmbiguitySet A₀ d₀ A₁ d₁ =
      {p ∈ Optimization.probSimplex m | A₀ *ᵥ p = d₀ ∧ A₁ *ᵥ p ≤ d₁} := rfl

@[simp, grind =] theorem mem_polyhedralAmbiguitySet_iff {m m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} {p : Fin m → ℝ} : p ∈ polyhedralAmbiguitySet A₀ d₀ A₁ d₁ ↔
      p ∈ Optimization.probSimplex m ∧ A₀ *ᵥ p = d₀ ∧ A₁ *ᵥ p ≤ d₁ := Iff.rfl

/-- Exact equality between `polyhedralAmbiguitySet A₀ d₀ A₁ d₁` and
`Optimization.simplexLPEqIneqFeasible A₁ d₁ A₀ d₀`. -/
theorem polyhedralAmbiguitySet_eq_simplexLPEqIneqFeasible {m m₀ m₁ : ℕ}
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) :
    polyhedralAmbiguitySet A₀ d₀ A₁ d₁ = Optimization.simplexLPEqIneqFeasible A₁ d₁ A₀ d₀ := by
  ext p
  have hmem : p ∈ Optimization.simplexLPEqIneqFeasible A₁ d₁ A₀ d₀ ↔
      p ∈ Optimization.probSimplex m ∧ (∀ r, ∑ j, A₁ r j * p j ≤ d₁ r) ∧
      ∀ k, ∑ j, A₀ k j * p j = d₀ k := Optimization.mem_simplexLPEqIneqFeasible_iff
  rw [mem_polyhedralAmbiguitySet_iff, hmem, funext_iff]
  simp only [Matrix.mulVec, dotProduct, Pi.le_def]; tauto

/-- Every distribution in `polyhedralAmbiguitySet A₀ d₀ A₁ d₁` lies in `probSimplex m`. -/
theorem polyhedralAmbiguitySet_subset_probSimplex {m m₀ m₁ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ)
    (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) :
    polyhedralAmbiguitySet A₀ d₀ A₁ d₁ ⊆ Optimization.probSimplex m :=
  fun _ hp ↦ (mem_polyhedralAmbiguitySet_iff.mp hp).1

/-- Compactness of `polyhedralAmbiguitySet A₀ d₀ A₁ d₁`. -/
theorem isCompact_polyhedralAmbiguitySet {m m₀ m₁ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ)
    (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) :
    IsCompact (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) := by
  have h := Optimization.isCompact_simplexLPEqIneqFeasible A₁ d₁ A₀ d₀
  rwa [polyhedralAmbiguitySet_eq_simplexLPEqIneqFeasible]

/-- Closedness of `polyhedralAmbiguitySet A₀ d₀ A₁ d₁`. -/
theorem isClosed_polyhedralAmbiguitySet {m m₀ m₁ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ)
    (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) :
    IsClosed (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) :=
  (isCompact_polyhedralAmbiguitySet A₀ d₀ A₁ d₁).isClosed

/-- Convexity of `polyhedralAmbiguitySet A₀ d₀ A₁ d₁`. -/
theorem convex_polyhedralAmbiguitySet {m m₀ m₁ : ℕ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ)
    (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) :
    Convex ℝ (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) := by
  have h := Optimization.convex_simplexLPEqIneqFeasible A₁ d₁ A₀ d₀
  rwa [polyhedralAmbiguitySet_eq_simplexLPEqIneqFeasible]

/-- Nonemptiness of `polyhedralAmbiguitySet A₀ d₀ A₁ d₁` implies `0 < m`. -/
theorem pos_of_polyhedralAmbiguitySet_nonempty {m m₀ m₁ : ℕ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ}
    {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ}
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) : 0 < m :=
  Optimization.pos_of_probSimplex_nonempty
    (hPne.mono (polyhedralAmbiguitySet_subset_probSimplex A₀ d₀ A₁ d₁))

/-- Attainment of `p ↦ dotProduct p q` over any nonempty `polyhedralAmbiguitySet`. -/
theorem exists_isMinOn_dotProduct_polyhedralAmbiguitySet {m m₀ m₁ : ℕ} (q : Fin m → ℝ)
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) :
    ∃ pStar ∈ polyhedralAmbiguitySet A₀ d₀ A₁ d₁,
      IsMinOn (fun p ↦ dotProduct p q) (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) pStar ∧
      dotProduct pStar q =
        sInf ((fun p ↦ dotProduct p q) '' polyhedralAmbiguitySet A₀ d₀ A₁ d₁) := by
  have hcont : Continuous (fun p : Fin m → ℝ ↦ dotProduct p q) := by
    simp only [dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const
  obtain ⟨pStar, hpStar, hmin⟩ :=
    (isCompact_polyhedralAmbiguitySet A₀ d₀ A₁ d₁).exists_isMinOn hPne hcont.continuousOn
  exact ⟨pStar, hpStar, hmin, (show IsLeast ((fun p ↦ dotProduct p q) ''
    polyhedralAmbiguitySet A₀ d₀ A₁ d₁) (dotProduct pStar q) from
    ⟨⟨pStar, hpStar, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hmin hp⟩).csInf_eq.symm⟩

/-- Primal attainment for worst-case expected logarithmic growth over any nonempty
`polyhedralAmbiguitySet A₀ d₀ A₁ d₁`. -/
theorem exists_isMinOn_worstCaseELG {m n m₀ m₁ : ℕ} (x : Fin m → Fin n → ℝ) (K : Fin n → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) :
    ∃ pStar ∈ polyhedralAmbiguitySet A₀ d₀ A₁ d₁, IsMinOn (fun p ↦ expectedLogGrowthRate x p K)
        (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) pStar ∧
      expectedLogGrowthRate x pStar K =
        worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) K := by
  have hfun : (fun p : Fin m → ℝ ↦ expectedLogGrowthRate x p K) =
      fun p ↦ dotProduct p (scenarioLogReturn x K) := by ext p; rw [expectedLogGrowthRate_def]; rfl
  obtain ⟨pStar, hpStar, hmin, hsInf⟩ :=
    exists_isMinOn_dotProduct_polyhedralAmbiguitySet (scenarioLogReturn x K) hPne
  exact ⟨pStar, hpStar, by rwa [hfun], by rw [worstCaseLogGrowth_def, hfun]; exact hsInf⟩

/-! ### 2. Dual Reformulation, Unconditional Polyhedral Strong Duality, and Concavity -/

/-- Lagrangian `p ⬝ᵥ q + v ⬝ᵥ (A₀ *ᵥ p - d₀) + lam ⬝ᵥ (A₁ *ᵥ p - d₁)` for worst-case linear
minimization over `polyhedralAmbiguitySet A₀ d₀ A₁ d₁`. -/
def worstCaseLagrangian {m m₀ m₁ : ℕ} (q : Fin m → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ)
    (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ)
    (lam : Fin m₁ → ℝ) (p : Fin m → ℝ) : ℝ :=
  dotProduct p q + dotProduct v (A₀ *ᵥ p - d₀) + dotProduct lam (A₁ *ᵥ p - d₁)

theorem worstCaseLagrangian_def {m m₀ m₁ : ℕ} (q : Fin m → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ)
    (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ)
    (lam : Fin m₁ → ℝ) : worstCaseLagrangian q A₀ d₀ A₁ d₁ v lam =
      fun p ↦ dotProduct p q + dotProduct v (A₀ *ᵥ p - d₀) + dotProduct lam (A₁ *ᵥ p - d₁) := rfl

@[simp, grind =] theorem worstCaseLagrangian_apply {m m₀ m₁ : ℕ} (q : Fin m → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ) (p : Fin m → ℝ) :
    worstCaseLagrangian q A₀ d₀ A₁ d₁ v lam p =
      dotProduct p q + dotProduct v (A₀ *ᵥ p - d₀) + dotProduct lam (A₁ *ᵥ p - d₁) := rfl

/-- Rearrangement of `worstCaseLagrangian` grouping terms linear in `p`. -/
theorem worstCaseLagrangian_eq_dotProduct_sub {m m₀ m₁ : ℕ} (q : Fin m → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ) (p : Fin m → ℝ) :
    worstCaseLagrangian q A₀ d₀ A₁ d₁ v lam p =
      dotProduct p (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j) -
        dotProduct v d₀ - dotProduct lam d₁ := by
  have hv : dotProduct v (A₀ *ᵥ p) = dotProduct p (A₀ᵀ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hlam : dotProduct lam (A₁ *ᵥ p) = dotProduct p (A₁ᵀ *ᵥ lam) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hadd : dotProduct p (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j) =
      dotProduct p q + dotProduct p (A₀ᵀ *ᵥ v) + dotProduct p (A₁ᵀ *ᵥ lam) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  rw [worstCaseLagrangian_apply, dotProduct_sub, dotProduct_sub, hv, hlam, hadd]; ring

/-- Closed-form Lagrange dual objective
`(min_j (q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j)) - v ⬝ᵥ d₀ - lam ⬝ᵥ d₁` for `0 < m`. -/
noncomputable def worstCaseDualObj {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j) - dotProduct v d₀ - dotProduct lam d₁

theorem worstCaseDualObj_def {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ) :
    worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j) - dotProduct v d₀ - dotProduct lam d₁ := rfl

@[simp, grind =] theorem worstCaseDualObj_apply {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ) :
    worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j) - dotProduct v d₀ - dotProduct lam d₁ := rfl

private lemma inf_le_dotProduct_probSimplex {m : ℕ} (hm : 0 < m) {p u : Fin m → ℝ}
    (hp : p ∈ Optimization.probSimplex m) :
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u ≤ dotProduct p u := by
  obtain ⟨hp_nn, hp_sum⟩ := Optimization.mem_probSimplex_iff.mp hp
  calc Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u
        = (∑ j, p j) * Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u := by rw [hp_sum, one_mul]
    _ = ∑ j, p j * Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u := Finset.sum_mul _ _ _
    _ ≤ ∑ j, p j * u j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le u (Finset.mem_univ j)) (hp_nn j)

/-- Minimizing `worstCaseLagrangian` over `Optimization.probSimplex m` (`0 < m`) yields
`worstCaseDualObj`. -/
theorem sInf_worstCaseLagrangian_probSimplex {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ) :
    sInf ((worstCaseLagrangian q A₀ d₀ A₁ d₁ v lam) '' Optimization.probSimplex m) =
      worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam := by
  let u := fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ u
  refine IsLeast.csInf_eq ⟨⟨Pi.single j₀ 1, Optimization.single_mem_probSimplex j₀, ?_⟩, ?_⟩
  · rw [worstCaseLagrangian_eq_dotProduct_sub, worstCaseDualObj_apply, hj₀,
      dotProduct_comm, dotProduct_single, mul_one]
  · rintro _ ⟨p, hp, rfl⟩; rw [worstCaseLagrangian_eq_dotProduct_sub, worstCaseDualObj_apply]
    linarith [inf_le_dotProduct_probSimplex hm (u := u) hp]

/-- Weak duality for worst-case linear minimization over `polyhedralAmbiguitySet`. -/
theorem worstCaseDualObj_le_dotProduct {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} {p : Fin m → ℝ} (hp : p ∈ polyhedralAmbiguitySet A₀ d₀ A₁ d₁)
    (v : Fin m₀ → ℝ) {lam : Fin m₁ → ℝ} (hlam : ∀ r, 0 ≤ lam r) :
    worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam ≤ dotProduct p q := by
  obtain ⟨hp_simp, hA₀, hA₁⟩ := mem_polyhedralAmbiguitySet_iff.mp hp
  let u : Fin m → ℝ := fun j ↦ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j
  have hinf := inf_le_dotProduct_probSimplex hm (u := u) hp_simp
  have hlag := (worstCaseLagrangian_eq_dotProduct_sub q A₀ d₀ A₁ d₁ v lam p).symm
  have hv_zero : dotProduct v (A₀ *ᵥ p - d₀) = 0 := by rw [hA₀, sub_self, dotProduct_zero]
  have hlam_nonpos : dotProduct lam (A₁ *ᵥ p - d₁) ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam r) (sub_nonpos.mpr (hA₁ r))
  rw [worstCaseDualObj_apply]; linarith [worstCaseLagrangian_apply q A₀ d₀ A₁ d₁ v lam p]

private def polyhedralSlackMatrix {m m₀ m₁ : ℕ}
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ) :
    Matrix (Unit ⊕ Fin m₀ ⊕ Fin m₁) (Fin m ⊕ Fin m₁) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl (), .inl _ => 1 | .inl (), .inr _ => 0
    | .inr (.inl k), .inl j => A₀ k j | .inr (.inl _), .inr _ => 0
    | .inr (.inr r), .inl j => A₁ r j | .inr (.inr r), .inr r' => if r' = r then 1 else 0

private def polyhedralSlackRHS {m₀ m₁ : ℕ} (d₀ : Fin m₀ → ℝ) (d₁ : Fin m₁ → ℝ) :
    Unit ⊕ Fin m₀ ⊕ Fin m₁ → ℝ := Sum.elim (fun _ ↦ 1) (Sum.elim d₀ d₁)

private lemma isPrimalFeasible_polyhedralSlack_of_mem {m m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} {p : Fin m → ℝ} (hp : p ∈ polyhedralAmbiguitySet A₀ d₀ A₁ d₁) :
    LinearProgramming.IsPrimalFeasible (polyhedralSlackMatrix A₀ A₁)
      (polyhedralSlackRHS d₀ d₁) (Sum.elim p (d₁ - A₁ *ᵥ p)) := by
  obtain ⟨hp_simp, hA₀, hA₁⟩ := mem_polyhedralAmbiguitySet_iff.mp hp
  obtain ⟨hp_nn, hp_sum⟩ := Optimization.mem_probSimplex_iff.mp hp_simp
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun row ↦ ?_, Sum.rec hp_nn fun r ↦ sub_nonneg.mpr (hA₁ r)⟩
  rcases row with ⟨⟩ | (k | r)
  · simp [polyhedralSlackMatrix, polyhedralSlackRHS, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, hp_sum]
  · simpa [polyhedralSlackMatrix, polyhedralSlackRHS, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrFun hA₀ k
  · simp [polyhedralSlackMatrix, polyhedralSlackRHS, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]

private lemma mem_polyhedralAmbiguitySet_of_isPrimalFeasible_polyhedralSlack {m m₀ m₁ : ℕ}
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} {z : Fin m ⊕ Fin m₁ → ℝ}
    (hz : LinearProgramming.IsPrimalFeasible (polyhedralSlackMatrix A₀ A₁)
      (polyhedralSlackRHS d₀ d₁) z) :
    (fun j ↦ z (.inl j)) ∈ polyhedralAmbiguitySet A₀ d₀ A₁ d₁ := by
  rw [LinearProgramming.isPrimalFeasible_iff] at hz; rcases hz with ⟨hEq, hnn⟩
  rw [mem_polyhedralAmbiguitySet_iff, Optimization.mem_probSimplex_iff]
  refine ⟨⟨fun j ↦ hnn (.inl j), ?_⟩, funext fun k ↦ ?_, fun r ↦ ?_⟩
  · simpa [polyhedralSlackMatrix, polyhedralSlackRHS, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrFun hEq (.inl ())
  · simpa [polyhedralSlackMatrix, polyhedralSlackRHS, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congrFun hEq (.inr (.inl k))
  · have hr := congrFun hEq (.inr (.inr r))
    simp only [polyhedralSlackMatrix, polyhedralSlackRHS, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inr, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
    have hsr : 0 ≤ z (.inr r) := hnn (.inr r); change ∑ j, A₁ r j * z (.inl j) ≤ d₁ r; linarith

/-- Unconditional polyhedral strong linear programming duality with dual attainment: whenever
`polyhedralAmbiguitySet A₀ d₀ A₁ d₁` is nonempty (`0 < m`), there exist dual multipliers `v` and
`lam ≥ 0` maximizing `worstCaseDualObj` and matching `inf_{p ∈ P} (p ⬝ᵥ q)`. -/
theorem exists_dual_maximizer_worstCaseDualObj {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) :
    ∃ (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ), (∀ r, 0 ≤ lam r) ∧
      IsMaxOn (fun pair : (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦
          worstCaseDualObj hm q A₀ d₀ A₁ d₁ pair.1 pair.2) {pair | ∀ r, 0 ≤ pair.2 r} (v, lam) ∧
      worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam =
        sInf ((fun p ↦ dotProduct p q) '' polyhedralAmbiguitySet A₀ d₀ A₁ d₁) := by
  obtain ⟨pStar, hpStar, hmin, hsInf⟩ := exists_isMinOn_dotProduct_polyhedralAmbiguitySet q hPne
  let cStd : Fin m ⊕ Fin m₁ → ℝ := Sum.elim q 0
  have hcStd : ∀ z : Fin m ⊕ Fin m₁ → ℝ,
      dotProduct cStd z = dotProduct (fun j ↦ z (.inl j)) q := fun z ↦ by
    simp [cStd, dotProduct, Fintype.sum_sum_type, mul_comm]
  have hzOpt : LinearProgramming.IsPrimalOptimal (polyhedralSlackMatrix A₀ A₁)
      (polyhedralSlackRHS d₀ d₁) cStd (Sum.elim pStar (d₁ - A₁ *ᵥ pStar)) := by
    rw [LinearProgramming.isPrimalOptimal_iff]
    exact ⟨isPrimalFeasible_polyhedralSlack_of_mem hpStar, fun z hz ↦ by
      rw [hcStd, hcStd]
      exact hmin (mem_polyhedralAmbiguitySet_of_isPrimalFeasible_polyhedralSlack hz)⟩
  obtain ⟨y, hy, hEqVal⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hzOpt
  rw [LinearProgramming.isDualFeasible_iff] at hy
  let η := y (.inl ()); let v := fun k ↦ -y (.inr (.inl k)); let lam := fun r ↦ -y (.inr (.inr r))
  have hlam : ∀ r, 0 ≤ lam r := fun r ↦ by
    have hr := hy (.inr r)
    simp only [cStd, polyhedralSlackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      zero_add] at hr
    dsimp only [lam]; linarith
  have hη_le : ∀ j : Fin m, η ≤ q j + (A₀ᵀ *ᵥ v) j + (A₁ᵀ *ᵥ lam) j := fun j ↦ by
    have hj := hy (.inl j)
    simp only [cStd, polyhedralSlackMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, one_mul] at hj
    have hv_mul : (A₀ᵀ *ᵥ v) j = -∑ k, A₀ k j * y (.inr (.inl k)) := by
      simp [v, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    have hlam_mul : (A₁ᵀ *ᵥ lam) j = -∑ r, A₁ r j * y (.inr (.inr r)) := by
      simp [lam, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    dsimp only [η]; linarith
  have hb_eq : dotProduct (polyhedralSlackRHS d₀ d₁) y =
      η - dotProduct v d₀ - dotProduct lam d₁ := by
    simp only [polyhedralSlackRHS, η, v, lam, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib]
    have hd₀ : ∑ k, d₀ k * y (.inr (.inl k)) = ∑ k, y (.inr (.inl k)) * d₀ k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hd₁ : ∑ r, d₁ r * y (.inr (.inr r)) = ∑ r, y (.inr (.inr r)) * d₁ r :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hinf_ge := Finset.le_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _ fun j _ ↦ hη_le j
  have hval_ge : dotProduct pStar q ≤ worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam := by
    rw [hcStd] at hEqVal; simp only [Sum.elim_inl] at hEqVal; rw [worstCaseDualObj_apply]; linarith
  have hval_eq : worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam = dotProduct pStar q :=
    le_antisymm (worstCaseDualObj_le_dotProduct hm q hpStar v hlam) hval_ge
  exact ⟨v, lam, hlam, fun pair hpair ↦
    (worstCaseDualObj_le_dotProduct hm q hpStar pair.1 hpair).trans_eq hval_eq.symm,
    hval_eq.trans hsInf⟩

/-- Strong LP duality identity between `sInf` of `dotProduct · q` on `polyhedralAmbiguitySet` and
`sSup` of `worstCaseDualObj` over `lam ≥ 0`. -/
theorem sInf_dotProduct_eq_sSup_worstCaseDualObj {m m₀ m₁ : ℕ} (hm : 0 < m) (q : Fin m → ℝ)
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) :
    sInf ((fun p ↦ dotProduct p q) '' polyhedralAmbiguitySet A₀ d₀ A₁ d₁) =
      sSup ((fun pair : (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦
          worstCaseDualObj hm q A₀ d₀ A₁ d₁ pair.1 pair.2) '' {pair | ∀ r, 0 ≤ pair.2 r}) := by
  obtain ⟨v, lam, hlam, hmax, heq⟩ := exists_dual_maximizer_worstCaseDualObj hm q hPne; rw [← heq]
  exact (show IsGreatest ((fun pair : (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦
      worstCaseDualObj hm q A₀ d₀ A₁ d₁ pair.1 pair.2) '' {pair | ∀ r, 0 ≤ pair.2 r})
      (worstCaseDualObj hm q A₀ d₀ A₁ d₁ v lam) from
    ⟨⟨(v, lam), hlam, rfl⟩, by rintro _ ⟨pair, hpair, rfl⟩; exact hmax hpair⟩).csSup_eq.symm

/-- Joint primal-dual objective of the distributionally robust log-optimal portfolio problem. -/
noncomputable def robustPortfolioDualObj {m n m₀ m₁ : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) (z : (Fin n → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ)) : ℝ :=
  worstCaseDualObj hm (scenarioLogReturn x z.1) A₀ d₀ A₁ d₁ z.2.1 z.2.2

theorem robustPortfolioDualObj_def {m n m₀ m₁ : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ) (A₁ : Matrix (Fin m₁) (Fin m) ℝ)
    (d₁ : Fin m₁ → ℝ) : robustPortfolioDualObj hm x A₀ d₀ A₁ d₁ =
      fun z ↦ worstCaseDualObj hm (scenarioLogReturn x z.1) A₀ d₀ A₁ d₁ z.2.1 z.2.2 := rfl

@[simp, grind =] theorem robustPortfolioDualObj_apply {m n m₀ m₁ : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ)
    (z : (Fin n → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ)) : robustPortfolioDualObj hm x A₀ d₀ A₁ d₁ z =
      worstCaseDualObj hm (scenarioLogReturn x z.1) A₀ d₀ A₁ d₁ z.2.1 z.2.2 := rfl

/-- Joint constraint set `{ (K, v, lam) | K ∈ Kset ∧ ∀ r, 0 ≤ lam r }` for the dual-reformulated
distributionally robust log-optimal portfolio problem. -/
def robustPortfolioDualFeasible {n m₀ m₁ : ℕ} (Kset : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ)) := {z | z.1 ∈ Kset ∧ ∀ r, 0 ≤ z.2.2 r}

theorem robustPortfolioDualFeasible_def {n m₀ m₁ : ℕ} (Kset : Set (Fin n → ℝ)) :
    robustPortfolioDualFeasible (m₀ := m₀) (m₁ := m₁) Kset =
      {z | z.1 ∈ Kset ∧ ∀ r, 0 ≤ z.2.2 r} := rfl

@[simp, grind =] theorem mem_robustPortfolioDualFeasible_iff {n m₀ m₁ : ℕ} {Kset : Set (Fin n → ℝ)}
    {z : (Fin n → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ)} :
    z ∈ robustPortfolioDualFeasible (m₀ := m₀) (m₁ := m₁) Kset ↔
      z.1 ∈ Kset ∧ ∀ r, 0 ≤ z.2.2 r := Iff.rfl

/-- Pointwise inner duality identity expressing `worstCaseLogGrowth` over a nonempty
`polyhedralAmbiguitySet` as the supremum of `worstCaseDualObj` over `lam ≥ 0`. -/
theorem worstCaseLogGrowth_eq_sSup_dual {m n m₀ m₁ : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ)
    {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ} {A₁ : Matrix (Fin m₁) (Fin m) ℝ}
    {d₁ : Fin m₁ → ℝ} (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) (K : Fin n → ℝ) :
    worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) K =
      sSup ((fun pair : (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦
          worstCaseDualObj hm (scenarioLogReturn x K) A₀ d₀ A₁ d₁ pair.1 pair.2) ''
        {pair | ∀ r, 0 ≤ pair.2 r}) := by
  have hfun : (fun p : Fin m → ℝ ↦ expectedLogGrowthRate x p K) =
      fun p ↦ dotProduct p (scenarioLogReturn x K) := by
    ext p; rw [expectedLogGrowthRate_def]; rfl
  rw [worstCaseLogGrowth_def, hfun]
  exact sInf_dotProduct_eq_sSup_worstCaseDualObj hm (scenarioLogReturn x K) hPne

private lemma robustPortfolioDualObj_le_worstCaseLogGrowth {m n m₀ m₁ : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ}
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    {z : (Fin n → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ)} (hlam : ∀ r, 0 ≤ z.2.2 r) :
    robustPortfolioDualObj hm x A₀ d₀ A₁ d₁ z ≤
      worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) z.1 := by
  refine le_worstCaseLogGrowth hPne fun p hp ↦ ?_
  rw [robustPortfolioDualObj_apply, expectedLogGrowthRate_def]
  exact worstCaseDualObj_le_dotProduct hm (scenarioLogReturn x z.1) hp z.2.1 hlam

private lemma exists_dual_eq_worstCaseLogGrowth {m n m₀ m₁ : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ}
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) (K : Fin n → ℝ) :
    ∃ (v : Fin m₀ → ℝ) (lam : Fin m₁ → ℝ), (∀ r, 0 ≤ lam r) ∧
      robustPortfolioDualObj hm x A₀ d₀ A₁ d₁ (K, v, lam) =
        worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) K := by
  obtain ⟨v, lam, hlam, -, heq⟩ :=
    exists_dual_maximizer_worstCaseDualObj hm (scenarioLogReturn x K) hPne
  have hfun : (fun p : Fin m → ℝ ↦ expectedLogGrowthRate x p K) =
      fun p ↦ dotProduct p (scenarioLogReturn x K) := by
    ext p; rw [expectedLogGrowthRate_def]; rfl
  exact ⟨v, lam, hlam, by rw [robustPortfolioDualObj_apply, heq, worstCaseLogGrowth_def, hfun]⟩

/-- Exact maximizer equivalence between `max_{K ∈ Kset} worstCaseLogGrowth x P K` and the joint
dual maximization `max_{(K, v, lam)} robustPortfolioDualObj` over `robustPortfolioDualFeasible Kset`
when `P = polyhedralAmbiguitySet A₀ d₀ A₁ d₁` is nonempty. -/
theorem isMaxOn_worstCaseLogGrowth_iff_exists_dual_isMaxOn {m n m₀ m₁ : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ}
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty)
    {Kset : Set (Fin n → ℝ)} {Kstar : Fin n → ℝ} (hKstar : Kstar ∈ Kset) :
    IsMaxOn (worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁)) Kset Kstar ↔
      ∃ (vStar : Fin m₀ → ℝ) (lamStar : Fin m₁ → ℝ),
        (Kstar, vStar, lamStar) ∈ robustPortfolioDualFeasible Kset ∧
        IsMaxOn (robustPortfolioDualObj hm x A₀ d₀ A₁ d₁)
          (robustPortfolioDualFeasible Kset) (Kstar, vStar, lamStar) ∧
        robustPortfolioDualObj hm x A₀ d₀ A₁ d₁ (Kstar, vStar, lamStar) =
          worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) Kstar := by
  constructor
  · intro hmax
    obtain ⟨vStar, lamStar, hlamStar, hval⟩ := exists_dual_eq_worstCaseLogGrowth hm x hPne Kstar
    refine ⟨vStar, lamStar, ⟨hKstar, hlamStar⟩, fun z hz ↦ ?_, hval⟩
    obtain ⟨hzK, hzlam⟩ := mem_robustPortfolioDualFeasible_iff.mp hz
    exact (robustPortfolioDualObj_le_worstCaseLogGrowth hm x hPne hzlam).trans
      ((hmax hzK).trans_eq hval.symm)
  · rintro ⟨vStar, lamStar, hfeas, hmax, hEq⟩ K hK
    obtain ⟨v, lam, hlam, hval⟩ := exists_dual_eq_worstCaseLogGrowth hm x hPne K
    exact hval.symm.trans_le ((hmax ⟨hK, hlam⟩).trans_eq hEq)

/-- Equality of optimal values (`sSup`) between the min–max worst-case log-growth problem on
`Kset` and the joint dual maximization over `robustPortfolioDualFeasible Kset`. -/
theorem sSup_worstCaseLogGrowth_eq_sSup_robustPortfolioDualObj {m n m₀ m₁ : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → ℝ) {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ} {Kset : Set (Fin n → ℝ)}
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) (hKne : Kset.Nonempty)
    (hbdd : BddAbove ((worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁)) '' Kset)) :
    sSup ((worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁)) '' Kset) =
      sSup ((robustPortfolioDualObj hm x A₀ d₀ A₁ d₁) '' robustPortfolioDualFeasible Kset) := by
  rcases hKne with ⟨K₀, hK₀⟩
  have hDne : (robustPortfolioDualFeasible (m₀ := m₀) (m₁ := m₁) Kset).Nonempty :=
    ⟨(K₀, 0, 0), hK₀, fun _ ↦ le_rfl⟩
  have hDbdd : BddAbove
      ((robustPortfolioDualObj hm x A₀ d₀ A₁ d₁) '' robustPortfolioDualFeasible Kset) := by
    rcases hbdd with ⟨M, hM⟩; refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨hzK, hzlam⟩ := mem_robustPortfolioDualFeasible_iff.mp hz
    exact (robustPortfolioDualObj_le_worstCaseLogGrowth hm x hPne hzlam).trans
      (hM ⟨z.1, hzK, rfl⟩)
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨K₀, hK₀, rfl⟩⟩ ?_; rintro _ ⟨K, hK, rfl⟩
    obtain ⟨v, lam, hlam, hval⟩ := exists_dual_eq_worstCaseLogGrowth hm x hPne K
    rw [← hval]; exact le_csSup hDbdd ⟨(K, v, lam), ⟨hK, hlam⟩, rfl⟩
  · refine csSup_le (hDne.image _) ?_; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzK, hzlam⟩ := mem_robustPortfolioDualFeasible_iff.mp hz
    exact (robustPortfolioDualObj_le_worstCaseLogGrowth hm x hPne hzlam).trans
      (le_csSup hbdd ⟨z.1, hzK, rfl⟩)

/-- Joint primal-dual attainment of `robustPortfolioDualObj` on `robustPortfolioDualFeasible Kset`.
-/
theorem exists_isMaxOn_robustPortfolioDualObj {m n m₀ m₁ : ℕ} (hm : 0 < m)
    {x : Fin m → Fin n → ℝ} {A₀ : Matrix (Fin m₀) (Fin m) ℝ} {d₀ : Fin m₀ → ℝ}
    {A₁ : Matrix (Fin m₁) (Fin m) ℝ} {d₁ : Fin m₁ → ℝ} {Kset : Set (Fin n → ℝ)}
    (hKne : Kset.Nonempty) (hKcomp : IsCompact Kset) (hsolv : IsStrictlySolventOn x Kset)
    (hPne : (polyhedralAmbiguitySet A₀ d₀ A₁ d₁).Nonempty) :
    ∃ zStar ∈ robustPortfolioDualFeasible (m₀ := m₀) (m₁ := m₁) Kset,
      IsMaxOn (robustPortfolioDualObj hm x A₀ d₀ A₁ d₁)
        (robustPortfolioDualFeasible Kset) zStar ∧
      robustPortfolioDualObj hm x A₀ d₀ A₁ d₁ zStar =
        worstCaseLogGrowth x (polyhedralAmbiguitySet A₀ d₀ A₁ d₁) zStar.1 := by
  obtain ⟨Kstar, hKstar, hmaxK⟩ := exists_isMaxOn_worstCaseLogGrowth hKne hKcomp hsolv hPne
    (polyhedralAmbiguitySet_subset_probSimplex A₀ d₀ A₁ d₁)
  obtain ⟨vStar, lamStar, hfeas, hmaxD, hEq⟩ :=
    (isMaxOn_worstCaseLogGrowth_iff_exists_dual_isMaxOn hm x hPne hKstar).mp hmaxK
  exact ⟨(Kstar, vStar, lamStar), hfeas, hmaxD, hEq⟩

/-- Convexity of `robustPortfolioDualFeasible Kset` whenever `Kset` is convex. -/
theorem convex_robustPortfolioDualFeasible {n m₀ m₁ : ℕ} {Kset : Set (Fin n → ℝ)}
    (hKconv : Convex ℝ Kset) :
    Convex ℝ (robustPortfolioDualFeasible (m₀ := m₀) (m₁ := m₁) Kset) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab; rw [mem_robustPortfolioDualFeasible_iff] at hz₁ hz₂ ⊢
  exact ⟨hKconv hz₁.1 hz₂.1 ha hb hab,
    fun r ↦ add_nonneg (mul_nonneg ha (hz₁.2 r)) (mul_nonneg hb (hz₂.2 r))⟩

/-- Concavity of `robustPortfolioDualObj` on `robustPortfolioDualFeasible Kset` whenever `Kset` is
convex and strictly solvent (`IsStrictlySolventOn x Kset`). -/
theorem concaveOn_robustPortfolioDualObj {m n m₀ m₁ : ℕ} (hm : 0 < m)
    {x : Fin m → Fin n → ℝ} (A₀ : Matrix (Fin m₀) (Fin m) ℝ) (d₀ : Fin m₀ → ℝ)
    (A₁ : Matrix (Fin m₁) (Fin m) ℝ) (d₁ : Fin m₁ → ℝ) {Kset : Set (Fin n → ℝ)}
    (hKconv : Convex ℝ Kset) (hsolv : IsStrictlySolventOn x Kset) :
    ConcaveOn ℝ (robustPortfolioDualFeasible Kset)
      (robustPortfolioDualObj hm x A₀ d₀ A₁ d₁) := by
  refine ⟨convex_robustPortfolioDualFeasible hKconv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨hz₁K, _⟩ := mem_robustPortfolioDualFeasible_iff.mp hz₁
  obtain ⟨hz₂K, _⟩ := mem_robustPortfolioDualFeasible_iff.mp hz₂
  simp only [smul_eq_mul, robustPortfolioDualObj_apply, worstCaseDualObj_apply]
  have hv_lin : dotProduct (a • z₁.2.1 + b • z₂.2.1) d₀ =
      a * dotProduct z₁.2.1 d₀ + b * dotProduct z₂.2.1 d₀ := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hlam_lin : dotProduct (a • z₁.2.2 + b • z₂.2.2) d₁ =
      a * dotProduct z₁.2.2 d₁ + b * dotProduct z₂.2.2 d₁ := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f₁ := fun j ↦ scenarioLogReturn x z₁.1 j + (A₀ᵀ *ᵥ z₁.2.1) j + (A₁ᵀ *ᵥ z₁.2.2) j
  let f₂ := fun j ↦ scenarioLogReturn x z₂.1 j + (A₀ᵀ *ᵥ z₂.2.1) j + (A₁ᵀ *ᵥ z₂.2.2) j
  have hinf : a * Finset.univ.inf' hne f₁ + b * Finset.univ.inf' hne f₂ ≤
      Finset.univ.inf' hne (fun j ↦ scenarioLogReturn x (a • z₁.1 + b • z₂.1) j +
        (A₀ᵀ *ᵥ (a • z₁.2.1 + b • z₂.2.1)) j + (A₁ᵀ *ᵥ (a • z₁.2.2 + b • z₂.2.2)) j) := by
    refine Finset.le_inf' hne _ fun j _ ↦ ?_
    have hj₁ := Finset.inf'_le f₁ (Finset.mem_univ j)
    have hj₂ := Finset.inf'_le f₂ (Finset.mem_univ j)
    have hlog := (concaveOn_scenarioLogReturn x hKconv j
      (fun K hK ↦ isStrictlySolventOn_iff.mp hsolv K hK j)).2 hz₁K hz₂K ha hb hab
    simp only [smul_eq_mul] at hlog
    have hA₀_lin : (A₀ᵀ *ᵥ (a • z₁.2.1 + b • z₂.2.1)) j =
        a * (A₀ᵀ *ᵥ z₁.2.1) j + b * (A₀ᵀ *ᵥ z₂.2.1) j := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp [smul_eq_mul]
    have hA₁_lin : (A₁ᵀ *ᵥ (a • z₁.2.2 + b • z₂.2.2)) j =
        a * (A₁ᵀ *ᵥ z₁.2.2) j + b * (A₁ᵀ *ᵥ z₂.2.2) j := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp [smul_eq_mul]
    rw [hA₀_lin, hA₁_lin]; dsimp only [f₁, f₂] at hj₁ hj₂
    linarith [mul_le_mul_of_nonneg_left hj₁ ha, mul_le_mul_of_nonneg_left hj₂ hb]
  change a * (Finset.univ.inf' hne f₁ - dotProduct z₁.2.1 d₀ - dotProduct z₁.2.2 d₁) +
      b * (Finset.univ.inf' hne f₂ - dotProduct z₂.2.1 d₀ - dotProduct z₂.2.2 d₁) ≤
    Finset.univ.inf' hne (fun j ↦ scenarioLogReturn x (a • z₁.1 + b • z₂.1) j +
      (A₀ᵀ *ᵥ (a • z₁.2.1 + b • z₂.2.1)) j + (A₁ᵀ *ᵥ (a • z₁.2.2 + b • z₂.2.2)) j) -
      dotProduct (a • z₁.2.1 + b • z₂.2.1) d₀ - dotProduct (a • z₁.2.2 + b • z₂.2.2) d₁
  rw [hv_lin, hlam_lin]; linarith

/-- Sharpness witness for nonemptiness of `polyhedralAmbiguitySet`: when empty,
`worstCaseDualObj` is unbounded above on `{lam | ∀ r, 0 ≤ lam r}` for every `q : Fin 2 → ℝ`. -/
theorem unbounded_worstCaseDualObj_of_empty_witness :
    let A₀ : Matrix (Fin 0) (Fin 2) ℝ := Matrix.of ![]; let d₀ : Fin 0 → ℝ := ![]
    let A₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1; let d₁ : Fin 1 → ℝ := fun _ ↦ 0
    polyhedralAmbiguitySet A₀ d₀ A₁ d₁ = ∅ ∧
      ∀ (q : Fin 2 → ℝ) (B : ℝ), ∃ lam : Fin 1 → ℝ, (∀ r, 0 ≤ lam r) ∧
        B < worstCaseDualObj Nat.zero_lt_two q A₀ d₀ A₁ d₁ ![] lam := by
  dsimp only
  let A₀ : Matrix (Fin 0) (Fin 2) ℝ := Matrix.of ![]; let d₀ : Fin 0 → ℝ := ![]
  let A₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1; let d₁ : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨Set.eq_empty_of_forall_notMem fun p hp ↦ ?_, fun q B ↦ ?_⟩
  · obtain ⟨hp_simp, -, hA₁⟩ := mem_polyhedralAmbiguitySet_iff.mp hp
    obtain ⟨_, hp_sum⟩ := Optimization.mem_probSimplex_iff.mp hp_simp
    have h0 := hA₁ 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, hp_sum] at h0
    change (1 : ℝ) ≤ d₁ 0 at h0; dsimp only [d₁] at h0; linarith
  · let qMin := min (q 0) (q 1); let t := max 0 (B - qMin + 1)
    refine ⟨fun _ ↦ t, fun _ ↦ le_max_left 0 _, ?_⟩; rw [worstCaseDualObj_apply]
    have hv0 : dotProduct (![] : Fin 0 → ℝ) d₀ = 0 := by simp [dotProduct]
    have hd1 : dotProduct (fun _ : Fin 1 ↦ t) d₁ = 0 := by simp [d₁, dotProduct]
    have hinf : qMin + t ≤ Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
        (fun j : Fin 2 ↦ q j + (A₀ᵀ *ᵥ ![]) j + (A₁ᵀ *ᵥ fun _ ↦ t) j) := by
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      have hA₀v : (A₀ᵀ *ᵥ (![] : Fin 0 → ℝ)) j = 0 := by simp [Matrix.mulVec, dotProduct]
      have hA₁t : (A₁ᵀ *ᵥ fun _ : Fin 1 ↦ t) j = t := by simp [A₁, Matrix.mulVec, dotProduct]
      rw [hA₀v, hA₁t]; fin_cases j
      · change qMin + t ≤ q 0 + 0 + t; linarith [min_le_left (q 0) (q 1)]
      · change qMin + t ≤ q 1 + 0 + t; linarith [min_le_right (q 0) (q 1)]
    have ht : B - qMin + 1 ≤ t := le_max_right 0 _; linarith

end Papers.arxiv_2202_03858

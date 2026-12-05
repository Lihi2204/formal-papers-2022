module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Río, Matthew England, "New
   heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by
   complexity analysis", arXiv:2206.13480, https://arxiv.org/abs/2206.13480, DOI:
   https://doi.org/10.1007/978-3-031-14788-3_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13480.ComplexityBound
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Ordering Heuristics, Projection Complexity, and Worked Example `S_3` (`arXiv:2206.13480`)

This module formalizes the variable-ordering heuristics, projection-step counts, `logmods`
properties, and complete worked example `S_3 = {x_3^3 + x_2^3 + x_2 - x_1^4, x_2^3 - x_1}` from
Sections 2 and 3 of del Río and England (`arXiv:2206.13480`):

* **Heuristic selectors** (`subsec:brown`, `subsec:sotd`, `subsec:heuristicbycomplexity`,
  `subsec:proposedgreedyheuristic`, `main.tex:99-208`): `pickMinVar` (lowest-subindex tie
  breaking), `brownSelect`, `gmodsSelect`, `greedySotdSelect`, and optimality predicates
  `IsSotdOptimal`, `IsModsOptimal`, `IsLogmodsOptimal`, `IsLogmodsBaseOptimal`.
* **Projection-step counts** (`main.tex:56, 112, 130-132, 189`): `singleCADProjections`,
  `greedySotdProjections n = n * (n + 1) / 2`, `fullSearchProjections`, and
  `prefixSharedProjections n ≤ 3 * n!`.
* **Analytical properties of `logmods`** (`main.tex:198-205`): zero-root artifact of unshifted
  `log` on linear polynomials (`log 1 = 0`), positivity and monotonicity of `logmodsOfDeg` and
  `logmodsBaseOfDeg`, and domination `logmodsOfDeg d ≤ maxCellsBoundOfDeg d`.
* **Worked running example `S_3`** (`main.tex:114-116, 128, 177-181, 191, 207`): exact
  algebraic McCallum resultant/discriminant factorizations for `S_3 → S_2 → S_1`, feature
  tables proving Brown selects `x_3 ≻ x_2 ≻ x_1` whereas `gmods` selects `x_3 ≻ x_1 ≻ x_2`,
  exact evaluations `sotd = 43` and `maxCellsBound = 2233`, and rigorous witnesses for the
  two compiled-source numerical/typographic discrepancies (`main.tex:177-180` and `main.tex:207`).

## Main results

* `Papers.arxiv_2206_13480.pickMinVar_eq_iff`, `brownSelect`, `gmodsSelect`, `greedySotdSelect`
* `Papers.arxiv_2206_13480.greedySotdProjections_eq`,
  `prefixSharedProjections_le_three_mul_factorial`
* `Papers.arxiv_2206_13480.logmodsOfDeg_le_maxCellsBound`,
  `logmodsBaseOfDeg_le_maxCellsBound`
* `Papers.arxiv_2206_13480.brownSelect_exampleS₃`, `brownSelect_exampleS₂`,
  `gmodsSelect_exampleS₃`, `gmodsSelect_exampleS₂`, `sotd_exampleChain`,
  `maxCellsBound_exampleChain`, `exampleS₃_degreeSum_x1_ne_three`, `logmods_exampleChain_bounds`
* `Papers.arxiv_2206_13480.delineableChain_nonvacuity_witness`
-/

public section

open scoped BigOperators Polynomial
open MvPolynomial

namespace Papers.arxiv_2206_13480

/-! ### Variable-Ordering Heuristic Selectors -/

section Selectors

/-- Select the index `i : Fin (n + 1)` minimizing `score i`, breaking ties by picking the lowest
subindex (`main.tex:110, 175, 191`). -/
def pickMinVar {α : Type*} [LinearOrder α] : {n : ℕ} → (Fin (n + 1) → α) → Fin (n + 1)
  | 0, _ => 0
  | n + 1, score =>
    let best := pickMinVar (fun i : Fin (n + 1) ↦ score i.castSucc)
    if score (Fin.last (n + 1)) < score best.castSucc then Fin.last (n + 1) else best.castSucc

/-- `pickMinVar` achieves the minimum value of `score` over `Fin (n + 1)`. -/
theorem pickMinVar_le {α : Type*} [LinearOrder α] :
    {n : ℕ} → (score : Fin (n + 1) → α) → ∀ j : Fin (n + 1), score (pickMinVar score) ≤ score j
  | 0, _, j => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact le_rfl
  | n + 1, score, j => by
    dsimp only [pickMinVar]
    set best := pickMinVar (fun i : Fin (n + 1) ↦ score i.castSucc)
    have hbest : ∀ i : Fin (n + 1), score best.castSucc ≤ score i.castSucc :=
      pickMinVar_le (fun i : Fin (n + 1) ↦ score i.castSucc)
    split_ifs with hlt
    · refine Fin.lastCases le_rfl (fun i ↦ ?_) j
      exact le_trans hlt.le (hbest i)
    · refine Fin.lastCases (le_of_not_gt hlt) (fun i ↦ hbest i) j

/-- Tie-breaking property of `pickMinVar`: any index attaining the same minimum score has subindex
`≥ pickMinVar score` (`main.tex:110, 175`). -/
theorem pickMinVar_tie_le {α : Type*} [LinearOrder α] :
    {n : ℕ} → (score : Fin (n + 1) → α) →
      ∀ j : Fin (n + 1), score j = score (pickMinVar score) → pickMinVar score ≤ j
  | 0, _, j, _ => by
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact le_rfl
  | n + 1, score, j, htie => by
    dsimp only [pickMinVar] at htie ⊢
    set best := pickMinVar (fun i : Fin (n + 1) ↦ score i.castSucc)
    have hbest_le : ∀ i : Fin (n + 1), score best.castSucc ≤ score i.castSucc :=
      pickMinVar_le (fun i : Fin (n + 1) ↦ score i.castSucc)
    have hbest_tie : ∀ i : Fin (n + 1), score i.castSucc = score best.castSucc → best ≤ i :=
      pickMinVar_tie_le (fun i : Fin (n + 1) ↦ score i.castSucc)
    split_ifs at htie ⊢ with hlt
    · revert htie
      refine Fin.lastCases (fun _ ↦ le_rfl) (fun i htie ↦ ?_) j
      exfalso
      have := hbest_le i
      exact not_lt_of_ge this (htie ▸ hlt)
    · revert htie
      refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun i htie ↦ ?_) j
      exact Fin.castSucc_le_castSucc_iff.mpr (hbest_tie i htie)

/-- Complete characterization of `pickMinVar score = i`: `i` attains the minimum score and is the
smallest subindex to do so. -/
theorem pickMinVar_eq_iff {n : ℕ} {α : Type*} [LinearOrder α]
    {score : Fin (n + 1) → α} {i : Fin (n + 1)} :
    pickMinVar score = i ↔
      (∀ j, score i ≤ score j) ∧ (∀ j, score j = score i → i ≤ j) := by
  constructor
  · rintro rfl
    exact ⟨pickMinVar_le score, pickMinVar_tie_le score⟩
  · rintro ⟨hmin, htie⟩
    have hle1 : score (pickMinVar score) ≤ score i := pickMinVar_le score i
    have hle2 : score i ≤ score (pickMinVar score) := hmin (pickMinVar score)
    have heq : score (pickMinVar score) = score i := le_antisymm hle1 hle2
    exact le_antisymm (pickMinVar_tie_le score i heq.symm) (htie (pickMinVar score) heq)

/-- If `i` has strictly smaller score than every other index, then `pickMinVar score = i`. -/
theorem pickMinVar_eq_of_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {score : Fin (n + 1) → α} {i : Fin (n + 1)} (h : ∀ j, j ≠ i → score i < score j) :
    pickMinVar score = i := by
  rw [pickMinVar_eq_iff]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact (h j hji).le
  · by_contra hlt
    have hji : j ≠ i := fun hEq ↦ hlt (hEq ▸ le_rfl)
    exact (ne_of_lt (h j hji)) hj.symm

/-- Lexicographic encoding of `brownKey` for linear-order comparison (`subsec:brown`,
`main.tex:106-108`). -/
noncomputable def brownLexKey {σ R : Type*} [CommSemiring R] (x : σ)
    (S : Finset (MvPolynomial σ R)) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (maxVarDegree x S, toLex (maxTotalDegreeContaining x S, numTermsContaining x S))

/-- Single-step Brown heuristic variable selector (`subsec:brown`, `main.tex:103-112`): selects
the variable minimizing `(maxVarDegree, maxTotalDegreeContaining, numTermsContaining)`
lexicographically, breaking ties by lowest subindex. -/
noncomputable def brownSelect {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (MvPolynomial (Fin (n + 1)) R)) : Fin (n + 1) :=
  pickMinVar fun x ↦ brownLexKey x S

/-- Single-step `gmods` heuristic variable selector (`subsec:proposedgreedyheuristic`,
`main.tex:187-190`): selects the variable minimizing the degree sum `D_x(S)` (Eq. 1), breaking
ties by lowest subindex. -/
noncomputable def gmodsSelect {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (MvPolynomial (Fin (n + 1)) R)) : Fin (n + 1) :=
  pickMinVar fun x ↦ degreeSum x S

/-- Single-step `greedy-sotd` variable selector (`subsec:sotd`, `main.tex:132`): given the result
`proj x` of projecting `S` with respect to each candidate variable `x`, selects the variable
minimizing `sotdSet (proj x)`, breaking ties by lowest subindex. -/
def greedySotdSelect {n : ℕ} {R : Type*} [CommSemiring R]
    (proj : Fin (n + 1) → Finset (MvPolynomial (Fin n) R)) : Fin (n + 1) :=
  pickMinVar fun x ↦ sotdSet (proj x)

/-- Optimality predicate for the full `sotd` heuristic (`subsec:sotd`, `main.tex:126`): `π`
minimizes `sotdChain (chains π)` over all `n!` variable orderings. -/
def IsSotdOptimal {n : ℕ} {R : Type*} [CommSemiring R]
    (chains : Equiv.Perm (Fin n) → ProjChain n R) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), sotdChain (chains π) ≤ sotdChain (chains σ)

/-- Optimality predicate for the full `mods` heuristic (`subsec:heuristicbycomplexity`,
`main.tex:169-175`): `π` minimizes the cell upper bound Eq. 2 `maxCellsBound (chains π)` over
all `n!` variable orderings. -/
def IsModsOptimal {n : ℕ} {R : Type*} [CommSemiring R]
    (chains : Equiv.Perm (Fin n) → ProjChain n R) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), maxCellsBound (chains π) ≤ maxCellsBound (chains σ)

/-- Optimality predicate for the `logmods` heuristic in base `b` (`main.tex:202-205`). -/
def IsLogmodsBaseOptimal (b : ℝ) {n : ℕ} {R : Type*} [CommSemiring R]
    (chains : Equiv.Perm (Fin n) → ProjChain n R) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), logmodsScoreBase b (chains π) ≤ logmodsScoreBase b (chains σ)

/-- Optimality predicate for natural-log `logmods` (`main.tex:202-205`). -/
def IsLogmodsOptimal {n : ℕ} {R : Type*} [CommSemiring R]
    (chains : Equiv.Perm (Fin n) → ProjChain n R) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), logmodsScore (chains π) ≤ logmodsScore (chains σ)

/-- If variable `i` has strictly smaller degree sum than all other variables, `gmodsSelect`
picks `i`. -/
theorem gmodsSelect_eq_of_lt {n : ℕ} {R : Type*} [CommSemiring R]
    {S : Finset (MvPolynomial (Fin (n + 1)) R)} {i : Fin (n + 1)}
    (h : ∀ j, j ≠ i → degreeSum i S < degreeSum j S) :
    gmodsSelect S = i :=
  pickMinVar_eq_of_lt h

end Selectors

/-! ### Projection-Step Complexity Counts (`main.tex:56, 112, 130-132, 189`) -/

section ProjectionCounts

/-- Number of projection steps needed to build a single CAD (`main.tex:56, 112, 131, 189`),
matched by both `brown` and `gmods`. -/
def singleCADProjections (n : ℕ) : ℕ :=
  n

/-- Number of projection steps performed by `greedy-sotd` (`subsec:sotd`, `main.tex:132`):
`n + (n - 1) + ⋯ + 1`. -/
def greedySotdProjections (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (k + 1)

/-- Exact closed form `greedySotdProjections n = n * (n + 1) / 2` (`main.tex:132`). -/
theorem greedySotdProjections_eq (n : ℕ) :
    greedySotdProjections n = n * (n + 1) / 2 := by
  unfold greedySotdProjections
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hmul' : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    have halg : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

/-- For `n ≥ 2`, `greedy-sotd` requires strictly more projections than building a single CAD
(`main.tex:132`). -/
theorem singleCADProjections_lt_greedySotdProjections {n : ℕ} (hn : 2 ≤ n) :
    singleCADProjections n < greedySotdProjections n := by
  rw [singleCADProjections, greedySotdProjections_eq]
  have hmul : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hgt : 2 * n < n * (n + 1) := by nlinarith
  omega

/-- Number of projection steps when computing full projections for all `n!` orderings with
shared prefixes across the permutation tree (`main.tex:130`): `∑_{k=0}^{n-1} n! / (n - 1 - k)!`. -/
def prefixSharedProjections (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, n.factorial / (n - 1 - k).factorial

/-- Helper: `∑_{j=0}^{m} 1 / j! ≤ 3` expressed in integer arithmetic by clearing `(m)!`. -/
private lemma sum_factorial_div_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.factorial / j.factorial ≤ 3 * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos _)]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (m + 1).factorial / j.factorial = (m + 1) * (m.factorial / j.factorial) := by
      intro j hj
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hjle)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range (m + 1), m.factorial / j.factorial =
        m.factorial + ∑ j ∈ Finset.range m, m.factorial / (j + 1).factorial := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    -- Use `(m + 1) * S_m + 1 ≤ 3 * (m + 1)!`? Better: prove the sharper bound `2 * m! + ...`.
    -- Actually, prove `∑_{j=0}^m m! / j! ≤ 3 * m! - 1` for `m ≥ 1`!
    cases m with
    | zero => simp
    | succ m' =>
      -- We prove the stronger inequality `S_k ≤ 3 * k! - 1` for `k ≥ 1` directly below.
      have hstrong : ∀ k : ℕ, 1 ≤ k →
          ∑ j ∈ Finset.range (k + 1), k.factorial / j.factorial + 1 ≤ 3 * k.factorial := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero => decide
          | succ k' =>
            rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos _)]
            have hterm' : ∀ j ∈ Finset.range (k' + 2),
                (k' + 2).factorial / j.factorial =
                  (k' + 2) * ((k' + 1).factorial / j.factorial) := by
              intro j hj
              have hjle : j ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hjle)]
            rw [Finset.sum_congr rfl hterm', ← Finset.mul_sum]
            have hprev := ihk (Nat.succ_pos k')
            have hfac : (k' + 2).factorial = (k' + 2) * (k' + 1).factorial :=
              Nat.factorial_succ (k' + 1)
            rw [hfac]
            nlinarith
      have hprev := hstrong (m' + 1) (Nat.succ_pos m')
      have hfac : (m' + 2).factorial = (m' + 2) * (m' + 1).factorial :=
        Nat.factorial_succ (m' + 1)
      rw [hfac]
      nlinarith

/-- Prefix-shared full-projection heuristics (`sotd`, `mods`, `logmods`) perform `O(n!)`
projection steps (`main.tex:130`): specifically at most `3 * n!`. -/
theorem prefixSharedProjections_le_three_mul_factorial (n : ℕ) :
    prefixSharedProjections n ≤ 3 * n.factorial := by
  cases n with
  | zero => simp [prefixSharedProjections]
  | succ m =>
    unfold prefixSharedProjections
    have hrev : ∑ k ∈ Finset.range (m + 1), (m + 1).factorial / (m - k).factorial =
        ∑ j ∈ Finset.range (m + 1), (m + 1).factorial / j.factorial := by
      simpa using Finset.sum_range_reflect (fun j ↦ (m + 1).factorial / j.factorial) (m + 1)
    have hclean : ∑ k ∈ Finset.range (m + 1), (m + 1).factorial / (m + 1 - 1 - k).factorial =
        ∑ j ∈ Finset.range (m + 1), (m + 1).factorial / j.factorial := by
      simpa only [Nat.add_sub_cancel] using hrev
    rw [hclean]
    have hsub : ∑ j ∈ Finset.range (m + 1), (m + 1).factorial / j.factorial ≤
        ∑ j ∈ Finset.range (m + 2), (m + 1).factorial / j.factorial := by
      rw [Finset.sum_range_succ (n := m + 1)]
      exact Nat.le_add_right _ _
    exact le_trans hsub (sum_factorial_div_le (m + 1))

end ProjectionCounts

/-! ### Analytical Properties of `logmods` (Section 3.3, `main.tex:194-208`) -/

section LogmodsProperties

/-- Motivation for adding `+ 1` inside the logarithm (`main.tex:199`): for a linear polynomial
(`d = 1`), the unshifted logarithm vanishes (`log 1 = 0` and `log_b 1 = 0`), whereas shifting by
`+ 1` yields a strictly positive root estimate for every `d ≥ 1` (and `0` for `d = 0`). -/
theorem logmods_shift_motivation (b : ℝ) (hb : 1 < b) :
    Real.log (1 : ℝ) = 0 ∧ Real.logb b (1 : ℝ) = 0 ∧
      (∀ d : ℕ, 1 ≤ d → 0 < Real.log ((d : ℝ) + 1) ∧ 0 < Real.logb b ((d : ℝ) + 1)) ∧
      2 * Real.log ((0 : ℕ) + 1 : ℝ) + 1 = 1 := by
  refine ⟨Real.log_one, Real.logb_one, fun d hd ↦ ?_, by simp⟩
  have hgt : (1 : ℝ) < (d : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  exact ⟨Real.log_pos hgt, Real.logb_pos hb hgt⟩

/-- `logmodsOfDeg d` is strictly positive for all degree tuples `d`. -/
theorem logmodsOfDeg_pos {n : ℕ} (d : Fin n → ℕ) : 0 < logmodsOfDeg d := by
  rw [logmodsOfDeg_eq_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  have h1 : (1 : ℝ) ≤ (d i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d i)]
  have hlog : 0 ≤ Real.log ((d i : ℝ) + 1) := Real.log_nonneg h1
  linarith

/-- `logmodsBaseOfDeg b d` is strictly positive for all `b > 1` and all degree tuples `d`. -/
theorem logmodsBaseOfDeg_pos {b : ℝ} (hb : 1 < b) {n : ℕ} (d : Fin n → ℕ) :
    0 < logmodsBaseOfDeg b d := by
  rw [logmodsBaseOfDeg_eq_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  have h1 : (1 : ℝ) ≤ (d i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d i)]
  have hlog : 0 ≤ Real.logb b ((d i : ℝ) + 1) := Real.logb_nonneg hb h1
  linarith

/-- Monotonicity of natural-log `logmodsOfDeg` in the degree tuple. -/
@[gcongr]
theorem logmodsOfDeg_mono {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : ∀ i, d₁ i ≤ d₂ i) :
    logmodsOfDeg d₁ ≤ logmodsOfDeg d₂ := by
  rw [logmodsOfDeg_eq_prod, logmodsOfDeg_eq_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have h1 : (1 : ℝ) ≤ (d₁ i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d₁ i)]
    have : 0 ≤ Real.log ((d₁ i : ℝ) + 1) := Real.log_nonneg h1
    linarith
  · have hle : (d₁ i : ℝ) + 1 ≤ (d₂ i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (h i) 1
    have hlog := Real.log_le_log (by positivity) hle
    linarith

/-- Monotonicity of base-`b` `logmodsBaseOfDeg` for `b > 1`. -/
theorem logmodsBaseOfDeg_mono {b : ℝ} (hb : 1 < b) {n : ℕ} {d₁ d₂ : Fin n → ℕ}
    (h : ∀ i, d₁ i ≤ d₂ i) :
    logmodsBaseOfDeg b d₁ ≤ logmodsBaseOfDeg b d₂ := by
  rw [logmodsBaseOfDeg_eq_prod, logmodsBaseOfDeg_eq_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have h1 : (1 : ℝ) ≤ (d₁ i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d₁ i)]
    have : 0 ≤ Real.logb b ((d₁ i : ℝ) + 1) := Real.logb_nonneg hb h1
    linarith
  · have hle : (d₁ i : ℝ) + 1 ≤ (d₂ i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (h i) 1
    have hlog := Real.logb_le_logb_of_le hb (by positivity) hle
    linarith

/-- The expected-cell estimate `logmods` never exceeds the worst-case upper bound Eq. 2
(`maxCellsBound`), because `log(D + 1) ≤ D` for all `D ≥ 0`. -/
theorem logmodsOfDeg_le_maxCellsBound {n : ℕ} (d : Fin n → ℕ) :
    logmodsOfDeg d ≤ (maxCellsBoundOfDeg d : ℝ) := by
  rw [logmodsOfDeg_eq_prod, maxCellsBoundOfDeg_eq_prod]
  push_cast
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have h1 : (1 : ℝ) ≤ (d i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d i)]
    have : 0 ≤ Real.log ((d i : ℝ) + 1) := Real.log_nonneg h1
    linarith
  · have hlog : Real.log ((d i : ℝ) + 1) ≤ (d i : ℝ) := by
      have := Real.log_le_sub_one_of_pos (x := (d i : ℝ) + 1) (by positivity)
      linarith
    linarith

/-- Base-`b` `logmods` is bounded above by natural-log `logmods` (and hence by Eq. 2) whenever
`e ≤ b` (in particular for base `10`). -/
theorem logmodsBaseOfDeg_le_logmodsOfDeg {b : ℝ} (hb : Real.exp 1 ≤ b) {n : ℕ} (d : Fin n → ℕ) :
    logmodsBaseOfDeg b d ≤ logmodsOfDeg d := by
  have hb1 : 1 < b := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hb
  have hlogb_ge : 1 ≤ Real.log b := by
    have := Real.log_le_log (Real.exp_pos 1) hb
    rwa [Real.log_exp] at this
  rw [logmodsBaseOfDeg_eq_prod, logmodsOfDeg_eq_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have h1 : (1 : ℝ) ≤ (d i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d i)]
    have : 0 ≤ Real.logb b ((d i : ℝ) + 1) := Real.logb_nonneg hb1 h1
    linarith
  · have h1 : (1 : ℝ) ≤ (d i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (d i)]
    have hlog_nn : 0 ≤ Real.log ((d i : ℝ) + 1) := Real.log_nonneg h1
    have hdiv : Real.logb b ((d i : ℝ) + 1) ≤ Real.log ((d i : ℝ) + 1) := by
      rw [← Real.log_div_log]
      exact div_le_self hlog_nn hlogb_ge
    linarith

/-- Base-10 `logmods` never exceeds `maxCellsBound`. -/
theorem logmodsBaseOfDeg_ten_le_maxCellsBound {n : ℕ} (d : Fin n → ℕ) :
    logmodsBaseOfDeg 10 d ≤ (maxCellsBoundOfDeg d : ℝ) := by
  have he10 : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
  exact le_trans (logmodsBaseOfDeg_le_logmodsOfDeg he10 d) (logmodsOfDeg_le_maxCellsBound d)

end LogmodsProperties

/-! ### Complete Running Example `S_3` (`main.tex:114-116, 128, 177-181, 191, 207`) -/

section RunningExample

/-- First polynomial of the running example (`main.tex:115`):
`p₁(x₁, x₂, x₃) = x₃³ + x₂³ + x₂ - x₁⁴` (with `X 0 = x₁`, `X 1 = x₂`, `X 2 = x₃`). -/
noncomputable def exampleP₁ : MvPolynomial (Fin 3) ℚ :=
  X 2 ^ 3 + X 1 ^ 3 + X 1 - X 0 ^ 4

/-- Second polynomial of the running example (`main.tex:115`): `p₂(x₁, x₂, x₃) = x₂³ - x₁`. -/
noncomputable def exampleP₂ : MvPolynomial (Fin 3) ℚ :=
  X 1 ^ 3 - X 0

/-- The running example polynomial set `S₃ = {x₃³ + x₂³ + x₂ - x₁⁴, x₂³ - x₁}`
(`main.tex:115, 128, 177, 191, 207`). -/
noncomputable def exampleS₃ : Finset (MvPolynomial (Fin 3) ℚ) := by
  classical
  exact {exampleP₁, exampleP₂}

/-- First polynomial of `S₂` after projecting `x₃` (`main.tex:116`): `x₂³ + x₂ - x₁⁴`. -/
noncomputable def exampleQ₁ : MvPolynomial (Fin 2) ℚ :=
  X 1 ^ 3 + X 1 - X 0 ^ 4

/-- Second polynomial of `S₂` after projecting `x₃` (`main.tex:116`): `x₂³ - x₁`. -/
noncomputable def exampleQ₂ : MvPolynomial (Fin 2) ℚ :=
  X 1 ^ 3 - X 0

/-- Projected set `S₂ = {x₂³ + x₂ - x₁⁴, x₂³ - x₁}` (`main.tex:116, 181`). -/
noncomputable def exampleS₂ : Finset (MvPolynomial (Fin 2) ℚ) := by
  classical
  exact {exampleQ₁, exampleQ₂}

/-- Univariate projected set `S₁ = {x₂, x₂² + 1, x₂¹¹ - x₂² - 1}` after projecting `x₁` from `S₂`
under ordering `x₃ ≻ x₁ ≻ x₂` (`main.tex:128, 181`). -/
noncomputable def exampleS₁ : Finset (MvPolynomial (Fin 1) ℚ) := by
  classical
  exact {X 0, X 0 ^ 2 + 1, X 0 ^ 11 - X 0 ^ 2 - 1}

/-- Univariate projected set `S₁^{\text{brown}} = {x₁, 27 x₁⁸ + 4, x₁¹¹ - 3 x₁⁸ + 3 x₁⁵ - x₁² - 1}`
after projecting `x₂` from `S₂` under Brown's ordering `x₃ ≻ x₂ ≻ x₁`. -/
noncomputable def exampleS₁Brown : Finset (MvPolynomial (Fin 1) ℚ) := by
  classical
  exact {X 0, C 27 * X 0 ^ 8 + C 4, X 0 ^ 11 - C 3 * X 0 ^ 8 + C 3 * X 0 ^ 5 - X 0 ^ 2 - 1}

/-! #### Algebraic McCallum Projection Verification (`S₃ → S₂ → S₁`) -/

/-- Exact discriminant identity for projecting `p₁ = x₃³ + (x₂³ + x₂ - x₁⁴)` with respect to `x₃`:
its discriminant is `-27 * (x₂³ + x₂ - x₁⁴)²`, whose irreducible factor is `exampleQ₁`. -/
theorem example_proj_x3_discr :
    let f : (MvPolynomial (Fin 2) ℚ)[X] := Polynomial.X ^ 3 + Polynomial.C exampleQ₁
    f.discr = -(27 : MvPolynomial (Fin 2) ℚ) * exampleQ₁ ^ 2 := by
  intro f
  have hdeg : f.degree = 3 := by
    have h1 : (Polynomial.X ^ 3 : (MvPolynomial (Fin 2) ℚ)[X]).degree = 3 := by simp
    have h2 : (Polynomial.C exampleQ₁ : (MvPolynomial (Fin 2) ℚ)[X]).degree < 3 :=
      lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact Polynomial.degree_add_eq_left_of_degree_lt (h1.symm ▸ h2) |>.trans h1
  rw [Polynomial.discr_of_degree_eq_three hdeg]
  have hc0 : f.coeff 0 = exampleQ₁ := by simp [f, Polynomial.coeff_X_pow]
  have hc1 : f.coeff 1 = 0 := by simp [f, Polynomial.coeff_X_pow]
  have hc2 : f.coeff 2 = 0 := by simp [f, Polynomial.coeff_X_pow]
  have hc3 : f.coeff 3 = 1 := by simp [f, Polynomial.coeff_X_pow]
  rw [hc0, hc1, hc2, hc3]
  ring

/-- Exact resultant identity for projecting `S₂ = {x₂³ + x₂ - x₁⁴, x₂³ - x₁}` with respect to
`x₁`: `Res_{x₁}(x₂³ + x₂ - x₁⁴, x₂³ - x₁) = -x₂ * (x₂¹¹ - x₂² - 1)` (`main.tex:128, 181`). -/
theorem example_proj_x1_resultant :
    let q₁ : (MvPolynomial (Fin 1) ℚ)[X] :=
      -Polynomial.X ^ 4 + Polynomial.C (X 0 ^ 3 + X 0)
    let q₂ : (MvPolynomial (Fin 1) ℚ)[X] :=
      -Polynomial.X + Polynomial.C (X 0 ^ 3)
    Polynomial.resultant q₁ q₂ 4 1 = -(X 0) * (X 0 ^ 11 - X 0 ^ 2 - 1) := by
  intro q₁ q₂
  have hq₂ : q₂ = Polynomial.C (-1 : MvPolynomial (Fin 1) ℚ) *
      (Polynomial.X - Polynomial.C (X 0 ^ 3)) := by
    simp only [q₂, map_neg, map_one]
    ring
  have hdeg₁ : q₁.natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_C]
  rw [hq₂, Polynomial.resultant_C_mul_right,
    Polynomial.resultant_X_sub_C_right (f := q₁) (m := 4) (X 0 ^ 3) hdeg₁]
  simp only [q₁, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-! #### Monomial Support & Degree Computations on `S₃`, `S₂`, `S₁` -/

private lemma mv_coeff_add {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma mv_coeff_sub {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, ← sub_eq_add_neg]

private lemma support_exampleP₁ :
    exampleP₁.support =
      {Finsupp.single (2 : Fin 3) 3, Finsupp.single 1 3, Finsupp.single 1 1,
        Finsupp.single 0 4} := by
  classical
  have hcoeff : ∀ m : Fin 3 →₀ ℕ,
      exampleP₁.coeff m =
        (if m = Finsupp.single 2 3 then 1 else 0) +
        (if m = Finsupp.single 1 3 then 1 else 0) +
        (if m = Finsupp.single 1 1 then 1 else 0) -
        (if m = Finsupp.single 0 4 then 1 else 0) := by
    intro m
    unfold exampleP₁
    simp only [mv_coeff_sub, mv_coeff_add, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, eq_comm]
  have hne : ∀ (a b : Fin 3) (ea eb : ℕ), (a ≠ b ∨ ea ≠ eb) → ea ≠ 0 → eb ≠ 0 →
      Finsupp.single a ea ≠ Finsupp.single b eb := by
    intro a b ea eb hor hea heb hEq
    rcases hor with hab | he
    · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f a) hEq
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab] at this
      exact hea this
    · have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f a) hEq
      by_cases hab : a = b
      · subst hab
        simp only [Finsupp.single_eq_same] at this
        exact he this
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab] at this
        exact hea this
  ext m
  rw [MvPolynomial.mem_support_iff, hcoeff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : m = Finsupp.single (2 : Fin 3) 3
  · subst h1
    have n2 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 1 3 :=
      hne 2 1 3 3 (Or.inl (by decide)) (by decide) (by decide)
    have n3 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 1 1 :=
      hne 2 1 3 1 (Or.inl (by decide)) (by decide) (by decide)
    have n4 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 0 4 :=
      hne 2 0 3 4 (Or.inl (by decide)) (by decide) (by decide)
    simp [n2, n3, n4]
  · by_cases h2 : m = Finsupp.single (1 : Fin 3) 3
    · subst h2
      have n3 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 1 1 :=
        hne 1 1 3 1 (Or.inr (by decide)) (by decide) (by decide)
      have n4 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 0 4 :=
        hne 1 0 3 4 (Or.inl (by decide)) (by decide) (by decide)
      simp [h1, n3, n4]
    · by_cases h3 : m = Finsupp.single (1 : Fin 3) 1
      · subst h3
        have n4 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 4 :=
          hne 1 0 1 4 (Or.inl (by decide)) (by decide) (by decide)
        simp [h1, h2, n4]
      · by_cases h4 : m = Finsupp.single (0 : Fin 3) 4
        · subst h4
          simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

private lemma support_exampleP₂ :
    exampleP₂.support = {Finsupp.single (1 : Fin 3) 3, Finsupp.single 0 1} := by
  classical
  have hne : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    simp at this
  ext m
  rw [MvPolynomial.mem_support_iff]
  unfold exampleP₂
  simp only [mv_coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
    Finset.mem_insert, Finset.mem_singleton, eq_comm]
  by_cases h1 : m = Finsupp.single (1 : Fin 3) 3
  · subst h1; simp [hne]
  · by_cases h2 : m = Finsupp.single (0 : Fin 3) 1
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma support_exampleQ₁ :
    exampleQ₁.support =
      {Finsupp.single (1 : Fin 2) 3, Finsupp.single 1 1, Finsupp.single 0 4} := by
  classical
  have n12 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  have n13 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 4 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  have n23 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 4 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  ext m
  rw [MvPolynomial.mem_support_iff]
  unfold exampleQ₁
  simp only [mv_coeff_sub, mv_coeff_add, MvPolynomial.coeff_X_pow,
    MvPolynomial.coeff_X, Finset.mem_insert, Finset.mem_singleton, eq_comm]
  by_cases h1 : m = Finsupp.single (1 : Fin 2) 3
  · subst h1; simp [n12, n13]
  · by_cases h2 : m = Finsupp.single (1 : Fin 2) 1
    · subst h2; simp [h1, n23]
    · by_cases h3 : m = Finsupp.single (0 : Fin 2) 4
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

private lemma support_exampleQ₂ :
    exampleQ₂.support = {Finsupp.single (1 : Fin 2) 3, Finsupp.single 0 1} := by
  classical
  have hne : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
  ext m
  rw [MvPolynomial.mem_support_iff]
  unfold exampleQ₂
  simp only [mv_coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
    Finset.mem_insert, Finset.mem_singleton, eq_comm]
  by_cases h1 : m = Finsupp.single (1 : Fin 2) 3
  · subst h1; simp [hne]
  · by_cases h2 : m = Finsupp.single (0 : Fin 2) 1
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma degreeOf_eq_sup_support {σ R : Type*} [CommSemiring R] (x : σ)
    (p : MvPolynomial σ R) : p.degreeOf x = p.support.sup fun m ↦ m x := by
  rw [MvPolynomial.degreeOf_eq_sup]

private lemma exampleP₁_ne_exampleP₂ : exampleP₁ ≠ exampleP₂ := by
  intro h
  have := congrArg (MvPolynomial.eval ![0, 0, 1]) h
  simp [exampleP₁, exampleP₂] at this

private lemma exampleQ₁_ne_exampleQ₂ : exampleQ₁ ≠ exampleQ₂ := by
  intro h
  have := congrArg (MvPolynomial.eval ![0, 1]) h
  simp [exampleQ₁, exampleQ₂] at this

/-- Exact variable degrees of `exampleP₁` and `exampleP₂` (`main.tex:115, 191`). -/
theorem degreeOf_exampleP₁_P₂ :
    exampleP₁.degreeOf 0 = 4 ∧ exampleP₁.degreeOf 1 = 3 ∧ exampleP₁.degreeOf 2 = 3 ∧
      exampleP₂.degreeOf 0 = 1 ∧ exampleP₂.degreeOf 1 = 3 ∧ exampleP₂.degreeOf 2 = 0 := by
  simp only [degreeOf_eq_sup_support, support_exampleP₁, support_exampleP₂, Finset.sup_insert,
    Finset.sup_singleton, Finsupp.single_apply]
  decide

/-- Exact variable degrees of `exampleQ₁` and `exampleQ₂` (`main.tex:116, 181, 191`). -/
theorem degreeOf_exampleQ₁_Q₂ :
    exampleQ₁.degreeOf 0 = 4 ∧ exampleQ₁.degreeOf 1 = 3 ∧
      exampleQ₂.degreeOf 0 = 1 ∧ exampleQ₂.degreeOf 1 = 3 := by
  simp only [degreeOf_eq_sup_support, support_exampleQ₁, support_exampleQ₂, Finset.sup_insert,
    Finset.sup_singleton, Finsupp.single_apply]
  decide

/-- Exact degree sums in `S₃` (`main.tex:191`): `D_{x₁}(S₃) = 5`, `D_{x₂}(S₃) = 6`,
`D_{x₃}(S₃) = 3`. -/
theorem degreeSum_exampleS₃ :
    degreeSum 0 exampleS₃ = 5 ∧ degreeSum 1 exampleS₃ = 6 ∧ degreeSum 2 exampleS₃ = 3 := by
  classical
  obtain ⟨h10, h11, h12, h20, h21, h22⟩ := degreeOf_exampleP₁_P₂
  have hS : exampleS₃ = insert exampleP₁ {exampleP₂} := rfl
  have hnm : exampleP₁ ∉ ({exampleP₂} : Finset _) :=
    Finset.notMem_singleton.mpr exampleP₁_ne_exampleP₂
  refine ⟨?_, ?_, ?_⟩
  · rw [hS, degreeSum_insert 0 hnm, degreeSum_singleton, h10, h20]
  · rw [hS, degreeSum_insert 1 hnm, degreeSum_singleton, h11, h21]
  · rw [hS, degreeSum_insert 2 hnm, degreeSum_singleton, h12, h22]

/-- Source formalization-note witness (`main.tex:177-180`): the prose printed `D_{x_1}(S_3)` and
`D_{x_e}(S_3) = 3 + 0 = 3`, whereas `D_{x_1}(S_3) = 5 ≠ 3` and the variable with degree sum
`3 + 0 = 3` is `x_3` (matching `main.tex:191`). -/
theorem exampleS₃_degreeSum_x1_ne_three :
    degreeSum 0 exampleS₃ = 5 ∧ degreeSum 0 exampleS₃ ≠ 3 ∧ degreeSum 2 exampleS₃ = 3 := by
  obtain ⟨h0, -, h2⟩ := degreeSum_exampleS₃
  exact ⟨h0, by omega, h2⟩

/-- Exact degree sums in `S₂` (`main.tex:181, 191`): `D_{x₁}(S₂) = 5`, `D_{x₂}(S₂) = 6`. -/
theorem degreeSum_exampleS₂ :
    degreeSum 0 exampleS₂ = 5 ∧ degreeSum 1 exampleS₂ = 6 := by
  classical
  obtain ⟨h10, h11, h20, h21⟩ := degreeOf_exampleQ₁_Q₂
  have hS : exampleS₂ = insert exampleQ₁ {exampleQ₂} := rfl
  have hnm : exampleQ₁ ∉ ({exampleQ₂} : Finset _) :=
    Finset.notMem_singleton.mpr exampleQ₁_ne_exampleQ₂
  exact ⟨by rw [hS, degreeSum_insert 0 hnm, degreeSum_singleton, h10, h20],
    by rw [hS, degreeSum_insert 1 hnm, degreeSum_singleton, h11, h21]⟩

private lemma support_exampleS1_polys :
    ((X 0 : MvPolynomial (Fin 1) ℚ)).support = {Finsupp.single 0 1} ∧
    ((X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℚ)).support = {Finsupp.single 0 2, 0} ∧
    ((X 0 ^ 11 - X 0 ^ 2 - 1 : MvPolynomial (Fin 1) ℚ)).support =
      {Finsupp.single 0 11, Finsupp.single 0 2, 0} := by
  classical
  refine ⟨MvPolynomial.support_X, ?_, ?_⟩
  · have hne : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    ext m
    rw [MvPolynomial.mem_support_iff]
    simp only [mv_coeff_add, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one,
      Finset.mem_insert, Finset.mem_singleton, eq_comm]
    by_cases h1 : m = Finsupp.single (0 : Fin 1) 2
    · subst h1; simp [hne]
    · by_cases h2 : m = (0 : Fin 1 →₀ ℕ)
      · subst h2; simp [h1]
      · simp [h1, h2]
  · have n12 : Finsupp.single (0 : Fin 1) 11 ≠ Finsupp.single 0 2 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    have n13 : Finsupp.single (0 : Fin 1) 11 ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    have n23 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    ext m
    rw [MvPolynomial.mem_support_iff]
    simp only [mv_coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one,
      Finset.mem_insert, Finset.mem_singleton, eq_comm]
    by_cases h1 : m = Finsupp.single (0 : Fin 1) 11
    · subst h1; simp [n12, n13]
    · by_cases h2 : m = Finsupp.single (0 : Fin 1) 2
      · subst h2; simp [h1, n23]
      · by_cases h3 : m = (0 : Fin 1 →₀ ℕ)
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

/-- Exact degree sum in `S₁ = {x₂, x₂² + 1, x₂¹¹ - x₂² - 1}` (`main.tex:181`):
`D_{x₂}(S₁) = 1 + 2 + 11 = 14`. -/
theorem degreeSum_exampleS₁ : degreeSum 0 exampleS₁ = 14 := by
  classical
  obtain ⟨hs1, hs2, hs3⟩ := support_exampleS1_polys
  have h12 : (X 0 : MvPolynomial (Fin 1) ℚ) ≠ X 0 ^ 2 + 1 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h; simp at this
  have h13 : (X 0 : MvPolynomial (Fin 1) ℚ) ≠ X 0 ^ 11 - X 0 ^ 2 - 1 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h; simp at this
  have h23 : (X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℚ) ≠ X 0 ^ 11 - X 0 ^ 2 - 1 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h; norm_num at this
  have hS : exampleS₁ =
      insert (X 0) (insert (X 0 ^ 2 + 1) {X 0 ^ 11 - X 0 ^ 2 - 1}) := rfl
  rw [hS, degreeSum_insert 0 (by simp [h12, h13]),
    degreeSum_insert 0 (by simp [h23]), degreeSum_singleton]
  simp only [degreeOf_eq_sup_support, hs1, hs2, hs3, Finset.sup_insert, Finset.sup_singleton,
    Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
  decide

/-! #### Brown vs. `gmods` vs. `sotd` vs. `mods` on `S₃` -/

/-- Exact Brown feature keys on `S₃` (`main.tex:115-116`):
`x₁ ↦ (4, 4, 2)`, `x₂ ↦ (3, 3, 3)` (with 2 max-total-degree terms), `x₃ ↦ (3, 3, 1)` (with 1
max-total-degree term). -/
theorem brownKey_exampleS₃ :
    brownKey 0 exampleS₃ = (4, 4, 2) ∧
    brownKey 1 exampleS₃ = (3, 3, 3) ∧
    brownKey 2 exampleS₃ = (3, 3, 1) ∧
    numMaxTotalDegreeTermsContaining 1 exampleS₃ = 2 ∧
    numMaxTotalDegreeTermsContaining 2 exampleS₃ = 1 := by
  classical
  have hS : exampleS₃ = insert exampleP₁ {exampleP₂} := rfl
  have hnm : exampleP₁ ∉ ({exampleP₂} : Finset _) :=
    Finset.notMem_singleton.mpr exampleP₁_ne_exampleP₂
  obtain ⟨h10, h11, h12, h20, h21, h22⟩ := degreeOf_exampleP₁_P₂
  have hmv : maxVarDegree 0 exampleS₃ = 4 ∧ maxVarDegree 1 exampleS₃ = 3 ∧
      maxVarDegree 2 exampleS₃ = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [hS, maxVarDegree_insert, maxVarDegree_singleton, h10, h11, h12, h20, h21, h22]
  have h13_ne_11 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 1 1 := by
    intro h
    have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    simp at this
  have hmt : maxTotalDegreeContaining 0 exampleS₃ = 4 ∧
      maxTotalDegreeContaining 1 exampleS₃ = 3 ∧
      maxTotalDegreeContaining 2 exampleS₃ = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [hS, maxTotalDegreeContaining_insert, maxTotalDegreeContaining_singleton,
          support_exampleP₁, support_exampleP₂]
        simp [Finset.filter_insert, Finset.filter_singleton, monomialTotalDegree_single]
  have hnt : numTermsContaining 0 exampleS₃ = 2 ∧
      numTermsContaining 1 exampleS₃ = 3 ∧
      numTermsContaining 2 exampleS₃ = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hS, numTermsContaining_insert _ hnm, numTermsContaining_singleton,
        support_exampleP₁, support_exampleP₂]
      simp [Finset.filter_insert, Finset.filter_singleton]
    · rw [hS, numTermsContaining_insert _ hnm, numTermsContaining_singleton,
        support_exampleP₁, support_exampleP₂]
      simp [Finset.filter_insert, Finset.filter_singleton, h13_ne_11]
    · rw [hS, numTermsContaining_insert _ hnm, numTermsContaining_singleton,
        support_exampleP₁, support_exampleP₂]
      simp [Finset.filter_insert, Finset.filter_singleton]
  have hmax1 : numMaxTotalDegreeTermsContaining 1 exampleS₃ = 2 := by
    rw [numMaxTotalDegreeTermsContaining_eq_sum, hmt.2.1, hS, Finset.sum_insert hnm,
      Finset.sum_singleton, support_exampleP₁, support_exampleP₂]
    simp [Finset.filter_insert, Finset.filter_singleton, monomialTotalDegree_single]
  have hmax2 : numMaxTotalDegreeTermsContaining 2 exampleS₃ = 1 := by
    rw [numMaxTotalDegreeTermsContaining_eq_sum, hmt.2.2, hS, Finset.sum_insert hnm,
      Finset.sum_singleton, support_exampleP₁, support_exampleP₂]
    simp [Finset.filter_insert, Finset.filter_singleton, monomialTotalDegree_single]
  refine ⟨?_, ?_, ?_, hmax1, hmax2⟩ <;>
    simp [brownKey_eq, hmv, hmt, hnt]

/-- Brown heuristic step 1 on `S₃` (`main.tex:116`): selects `x₃` (index `2`). -/
theorem brownSelect_exampleS₃ : brownSelect exampleS₃ = 2 := by
  obtain ⟨hk0, hk1, hk2, -, -⟩ := brownKey_exampleS₃
  have h0 : brownLexKey 0 exampleS₃ = toLex (4, toLex (4, 2)) := by
    simpa [brownLexKey, brownKey_eq] using
      congrArg (fun t : ℕ × ℕ × ℕ ↦ toLex (t.1, toLex t.2)) hk0
  have h1 : brownLexKey 1 exampleS₃ = toLex (3, toLex (3, 3)) := by
    simpa [brownLexKey, brownKey_eq] using
      congrArg (fun t : ℕ × ℕ × ℕ ↦ toLex (t.1, toLex t.2)) hk1
  have h2 : brownLexKey 2 exampleS₃ = toLex (3, toLex (3, 1)) := by
    simpa [brownLexKey, brownKey_eq] using
      congrArg (fun t : ℕ × ℕ × ℕ ↦ toLex (t.1, toLex t.2)) hk2
  refine pickMinVar_eq_of_lt fun j hj ↦ ?_
  fin_cases j
  · change brownLexKey 2 exampleS₃ < brownLexKey 0 exampleS₃
    rw [h2, h0]; exact Prod.Lex.left _ _ (by decide)
  · change brownLexKey 2 exampleS₃ < brownLexKey 1 exampleS₃
    rw [h2, h1]; exact Prod.Lex.right _ (Prod.Lex.right _ (by decide))
  · exact absurd rfl hj

/-- Brown heuristic step 2 on `S₂` (`main.tex:116`): selects `x₂` (index `1`), completing the
Brown ordering `x₃ ≻ x₂ ≻ x₁`. -/
theorem brownSelect_exampleS₂ : brownSelect exampleS₂ = 1 := by
  obtain ⟨h10, h11, h20, h21⟩ := degreeOf_exampleQ₁_Q₂
  have hS : exampleS₂ = insert exampleQ₁ {exampleQ₂} := rfl
  have hm0 : maxVarDegree 0 exampleS₂ = 4 := by
    simp [hS, maxVarDegree_insert, maxVarDegree_singleton, h10, h20]
  have hm1 : maxVarDegree 1 exampleS₂ = 3 := by
    simp [hS, maxVarDegree_insert, maxVarDegree_singleton, h11, h21]
  refine pickMinVar_eq_of_lt fun j hj ↦ ?_
  fin_cases j
  · change brownLexKey 1 exampleS₂ < brownLexKey 0 exampleS₂
    simp only [brownLexKey, hm0, hm1]
    exact Prod.Lex.left _ _ (by decide)
  · exact absurd rfl hj

/-- `gmods` heuristic step 1 on `S₃` (`main.tex:191`): selects `x₃` (index `2`). -/
theorem gmodsSelect_exampleS₃ : gmodsSelect exampleS₃ = 2 := by
  obtain ⟨h0, h1, h2⟩ := degreeSum_exampleS₃
  refine gmodsSelect_eq_of_lt fun j hj ↦ ?_
  fin_cases j
  · change degreeSum 2 exampleS₃ < degreeSum 0 exampleS₃; omega
  · change degreeSum 2 exampleS₃ < degreeSum 1 exampleS₃; omega
  · exact absurd rfl hj

/-- `gmods` heuristic step 2 on `S₂` (`main.tex:191`): selects `x₁` (index `0`), completing the
`gmods` ordering `x₃ ≻ x₁ ≻ x₂` and strictly differing from Brown's `x₃ ≻ x₂ ≻ x₁`. -/
theorem gmodsSelect_exampleS₂ : gmodsSelect exampleS₂ = 0 := by
  obtain ⟨h0, h1⟩ := degreeSum_exampleS₂
  refine gmodsSelect_eq_of_lt fun j hj ↦ ?_
  fin_cases j
  · exact absurd rfl hj
  · change degreeSum 0 exampleS₂ < degreeSum 1 exampleS₂; omega

/-- Exact `sotd` evaluation on the `x₃ ≻ x₁ ≻ x₂` projection chain (`main.tex:128`):
`sotd(S₃) = 15`, `sotd(S₂) = 12`, `sotd(S₁) = 16`, total `sotd = 43`. -/
theorem sotd_example_sets :
    sotdSet exampleS₃ = 15 ∧ sotdSet exampleS₂ = 12 ∧ sotdSet exampleS₁ = 16 ∧
      sotdSet exampleS₃ + sotdSet exampleS₂ + sotdSet exampleS₁ = 43 := by
  classical
  have hS3 : exampleS₃ = insert exampleP₁ {exampleP₂} := rfl
  have hS2 : exampleS₂ = insert exampleQ₁ {exampleQ₂} := rfl
  have hS1 : exampleS₁ =
      insert (X 0) (insert (X 0 ^ 2 + 1) {X 0 ^ 11 - X 0 ^ 2 - 1}) := rfl
  have hnm3 : exampleP₁ ∉ ({exampleP₂} : Finset _) :=
    Finset.notMem_singleton.mpr exampleP₁_ne_exampleP₂
  have hnm2 : exampleQ₁ ∉ ({exampleQ₂} : Finset _) :=
    Finset.notMem_singleton.mpr exampleQ₁_ne_exampleQ₂
  have h12 : (X 0 : MvPolynomial (Fin 1) ℚ) ≠ X 0 ^ 2 + 1 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h; simp at this
  have h13 : (X 0 : MvPolynomial (Fin 1) ℚ) ≠ X 0 ^ 11 - X 0 ^ 2 - 1 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h; simp at this
  have h23 : (X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℚ) ≠ X 0 ^ 11 - X 0 ^ 2 - 1 := by
    intro h; have := congrArg (MvPolynomial.eval (fun _ ↦ 0)) h; norm_num at this
  obtain ⟨hs1, hs2, hs3⟩ := support_exampleS1_polys
  have hsotd3 : sotdSet exampleS₃ = 15 := by
    rw [hS3, sotdSet_insert hnm3, sotdSet_singleton, sotdPoly_eq_sum, sotdPoly_eq_sum,
      support_exampleP₁, support_exampleP₂]
    have n213 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 1 3 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this
    have n211 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this
    have n204 : Finsupp.single (2 : Fin 3) 3 ≠ Finsupp.single 0 4 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this
    have n1311 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
    have n1304 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 0 4 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
    have n1104 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 0 4 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
    have n1301 : Finsupp.single (1 : Fin 3) 3 ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
    rw [Finset.sum_insert (by simp [n213, n211, n204]),
      Finset.sum_insert (by simp [n1311, n1304]), Finset.sum_insert (by simp [n1104]),
      Finset.sum_singleton, Finset.sum_insert (by simp [n1301]), Finset.sum_singleton]
    simp [monomialTotalDegree_single]
  have hsotd2 : sotdSet exampleS₂ = 12 := by
    rw [hS2, sotdSet_insert hnm2, sotdSet_singleton, sotdPoly_eq_sum, sotdPoly_eq_sum,
      support_exampleQ₁, support_exampleQ₂]
    have n1311 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    have n1304 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 4 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    have n1104 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 4 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    have n1301 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    rw [Finset.sum_insert (by simp [n1311, n1304]), Finset.sum_insert (by simp [n1104]),
      Finset.sum_singleton, Finset.sum_insert (by simp [n1301]), Finset.sum_singleton]
    simp [monomialTotalDegree_single]
  have hsotd1 : sotdSet exampleS₁ = 16 := by
    rw [hS1, sotdSet_insert (by simp [h12, h13]), sotdSet_insert (by simp [h23]), sotdSet_singleton,
      sotdPoly_eq_sum, sotdPoly_eq_sum, sotdPoly_eq_sum, hs1, hs2, hs3]
    have n112 : Finsupp.single (0 : Fin 1) 11 ≠ Finsupp.single 0 2 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    have n110 : Finsupp.single (0 : Fin 1) 11 ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    have n20 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
    rw [Finset.sum_singleton, Finset.sum_insert (by simp [n20]), Finset.sum_singleton,
      Finset.sum_insert (by simp [n112, n110]), Finset.sum_insert (by simp [n20]),
      Finset.sum_singleton]
    simp [monomialTotalDegree_single, monomialTotalDegree_zero]
  exact ⟨hsotd3, hsotd2, hsotd1, by omega⟩

/-- Exact Eq. (2) (`maxCellsBound`) and Eq. (3) (`mods`) evaluations on the `x₃ ≻ x₁ ≻ x₂`
projection chain (`main.tex:181`): `(2*3+1) * (2*5+1) * (2*14+1) = 2233` and `3 * 5 * 14 = 210`,
strictly beating Brown's ordering `x₃ ≻ x₂ ≻ x₁` with degree sums `(3, 6, 20)` (`3731`). -/
theorem maxCellsBound_exampleS₃_chain :
    maxCellsBoundOfDeg ![14, 5, 3] = 2233 ∧
    modsOfDeg ![14, 5, 3] = 210 ∧
    maxCellsBoundOfDeg ![14, 5, 3] < maxCellsBoundOfDeg ![20, 6, 3] := by
  simp only [maxCellsBoundOfDeg_eq_prod, modsOfDeg_eq_prod]
  decide

/-! #### Rigorous `logmods` Bounds & Source Discrepancy Witness (`main.tex:207`) -/

private lemma rat_lt_logb_ten {a b n : ℕ} (hb : 0 < b) (h : (10 : ℝ) ^ a < (n : ℝ) ^ b) :
    (a : ℝ) / (b : ℝ) < Real.logb 10 (n : ℝ) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpos_a : (0 : ℝ) < (10 : ℝ) ^ a := by positivity
  have hlog := Real.logb_lt_logb h10 hpos_a h
  have hpos_n : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg n)
    rw [hn0, zero_pow (Nat.ne_of_gt hb)] at h
    linarith
  rw [Real.logb_pow, Real.logb_self_eq_one h10, mul_one, Real.logb_pow] at hlog
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact (div_lt_iff₀ hbpos).mpr (by linarith)

private lemma logb_ten_lt_rat {a b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (h : (n : ℝ) ^ b < (10 : ℝ) ^ a) :
    Real.logb 10 (n : ℝ) < (a : ℝ) / (b : ℝ) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpos_nb : (0 : ℝ) < (n : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr hn) b
  have hlog := Real.logb_lt_logb h10 hpos_nb h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h10, mul_one] at hlog
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  exact (lt_div_iff₀ hbpos).mpr (by linarith)

/-- Source formalization-note witness for `main.tex:207`:
on `(D_{x₃}, D_{x₁}, D_{x₂}) = (3, 5, 14)`:
1. Literal Eq. (4) (`∏ (2 log_10(D_i + 1) + 1)`) lies strictly in `(18.87, 18.91)` (not `15.43`).
2. Literal Eq. (4) with natural logarithm (`∏ (2 ln(D_i + 1) + 1)`) exceeds `110` (not `15.43`).
3. The unshifted base-10 product `∏ (2 log_10(D_i) + 1)` lies strictly in `(15.425, 15.435)`,
   rounding to `15.43` — explaining the numerical figure reported in `main.tex:207`. -/
theorem logmods_exampleChain_bounds :
    (1887 / 100 : ℝ) < logmodsBaseOfDeg 10 ![14, 5, 3] ∧
    logmodsBaseOfDeg 10 ![14, 5, 3] < 1891 / 100 ∧
    (110 : ℝ) < logmodsOfDeg ![14, 5, 3] ∧
    (15425 / 1000 : ℝ) < logmodsUnshiftedBaseOfDeg 10 ![14, 5, 3] ∧
    logmodsUnshiftedBaseOfDeg 10 ![14, 5, 3] < 15435 / 1000 := by
  -- Tight small-exponent rational enclosures for `log₁₀` at `3, 4, 5, 6, 14, 15`.
  have h3_lo : (52 : ℝ) / 109 < Real.logb 10 3 :=
    rat_lt_logb_ten (by decide) (by norm_num)
  have h3_hi : Real.logb 10 3 < (73 : ℝ) / 153 :=
    logb_ten_lt_rat (by decide) (by decide) (by norm_num)
  have h4_lo : (59 : ℝ) / 98 < Real.logb 10 4 :=
    rat_lt_logb_ten (by decide) (by norm_num)
  have h4_hi : Real.logb 10 4 < (56 : ℝ) / 93 :=
    logb_ten_lt_rat (by decide) (by decide) (by norm_num)
  have h5_lo : (65 : ℝ) / 93 < Real.logb 10 5 :=
    rat_lt_logb_ten (by decide) (by norm_num)
  have h5_hi : Real.logb 10 5 < (100 : ℝ) / 143 :=
    logb_ten_lt_rat (by decide) (by decide) (by norm_num)
  have h6_lo : (7 : ℝ) / 9 < Real.logb 10 6 :=
    rat_lt_logb_ten (by decide) (by norm_num)
  have h6_hi : Real.logb 10 6 < (74 : ℝ) / 95 :=
    logb_ten_lt_rat (by decide) (by decide) (by norm_num)
  have h14_lo : (102 : ℝ) / 89 < Real.logb 10 14 :=
    rat_lt_logb_ten (by decide) (by norm_num)
  have h14_hi : Real.logb 10 14 < (47 : ℝ) / 41 :=
    logb_ten_lt_rat (by decide) (by decide) (by norm_num)
  have h15_lo : (107 : ℝ) / 91 < Real.logb 10 15 :=
    rat_lt_logb_ten (by decide) (by norm_num)
  have h15_hi : Real.logb 10 15 < (20 : ℝ) / 17 :=
    logb_ten_lt_rat (by decide) (by decide) (by norm_num)
  have hbase_eq : logmodsBaseOfDeg 10 ![14, 5, 3] =
      (2 * Real.logb 10 15 + 1) * (2 * Real.logb 10 6 + 1) * (2 * Real.logb 10 4 + 1) := by
    rw [logmodsBaseOfDeg_eq_prod, Fin.prod_univ_three]
    norm_num
  have hunsh_eq : logmodsUnshiftedBaseOfDeg 10 ![14, 5, 3] =
      (2 * Real.logb 10 14 + 1) * (2 * Real.logb 10 5 + 1) * (2 * Real.logb 10 3 + 1) := by
    rw [logmodsUnshiftedBaseOfDeg_eq_prod, Fin.prod_univ_three]
    norm_num
  have hnat_eq : logmodsOfDeg ![14, 5, 3] =
      (2 * Real.log 15 + 1) * (2 * Real.log 6 + 1) * (2 * Real.log 4 + 1) := by
    rw [logmodsOfDeg_eq_prod, Fin.prod_univ_three]
    norm_num
  have hlog10_lo : (23 / 10 : ℝ) < Real.log 10 := by
    have he : Real.exp (23 / 10 : ℝ) < 10 := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hpow : (Real.exp 1) ^ (23 : ℕ) < (10 : ℝ) ^ (10 : ℕ) := by
        calc
          (Real.exp 1) ^ (23 : ℕ) < (2.7182818286 : ℝ) ^ (23 : ℕ) :=
            pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
          _ < (10 : ℝ) ^ (10 : ℕ) := by norm_num
      have hexp : Real.exp (23 / 10 : ℝ) ^ (10 : ℕ) = (Real.exp 1) ^ (23 : ℕ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        norm_num
      have h10pos : (0 : ℝ) ≤ Real.exp (23 / 10 : ℝ) := (Real.exp_pos _).le
      have hpow' : Real.exp (23 / 10 : ℝ) ^ (10 : ℕ) < (10 : ℝ) ^ (10 : ℕ) := by
        rw [hexp]; exact hpow
      by_contra hge
      have hle : (10 : ℝ) ≤ Real.exp (23 / 10 : ℝ) := not_lt.mp hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hle 10
      linarith
    have := Real.log_lt_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  have hlog_mul : ∀ x : ℝ, Real.log x = Real.logb 10 x * Real.log 10 := fun x ↦ by
    rw [← Real.log_div_log, div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hbase_eq]
    have a1 : (2 * (107 / 91 : ℝ) + 1) < 2 * Real.logb 10 15 + 1 := by linarith
    have a2 : (2 * (7 / 9 : ℝ) + 1) < 2 * Real.logb 10 6 + 1 := by linarith
    have a3 : (2 * (59 / 98 : ℝ) + 1) < 2 * Real.logb 10 4 + 1 := by linarith
    have p12 : (2 * (107 / 91 : ℝ) + 1) * (2 * (7 / 9 : ℝ) + 1) <
        (2 * Real.logb 10 15 + 1) * (2 * Real.logb 10 6 + 1) :=
      mul_lt_mul'' a1 a2 (by norm_num) (by norm_num)
    have p123 := mul_lt_mul'' p12 a3 (by norm_num) (by norm_num)
    linarith
  · rw [hbase_eq]
    have b1 : 2 * Real.logb 10 15 + 1 < 2 * (20 / 17 : ℝ) + 1 := by linarith
    have b2 : 2 * Real.logb 10 6 + 1 < 2 * (74 / 95 : ℝ) + 1 := by linarith
    have b3 : 2 * Real.logb 10 4 + 1 < 2 * (56 / 93 : ℝ) + 1 := by linarith
    have p1 : 0 < 2 * Real.logb 10 15 + 1 := by linarith
    have p2 : 0 < 2 * Real.logb 10 6 + 1 := by linarith
    have p3 : 0 < 2 * Real.logb 10 4 + 1 := by linarith
    have p12 := mul_lt_mul'' b1 b2 p1.le p2.le
    have p123 := mul_lt_mul'' p12 b3 (mul_nonneg p1.le p2.le) p3.le
    linarith
  · rw [hnat_eq, hlog_mul 15, hlog_mul 6, hlog_mul 4]
    have l15 : (107 / 91 : ℝ) * (23 / 10) < Real.logb 10 15 * Real.log 10 :=
      mul_lt_mul'' h15_lo hlog10_lo (by norm_num) (by norm_num)
    have l6 : (7 / 9 : ℝ) * (23 / 10) < Real.logb 10 6 * Real.log 10 :=
      mul_lt_mul'' h6_lo hlog10_lo (by norm_num) (by norm_num)
    have l4 : (59 / 98 : ℝ) * (23 / 10) < Real.logb 10 4 * Real.log 10 :=
      mul_lt_mul'' h4_lo hlog10_lo (by norm_num) (by norm_num)
    have p12 : (2 * ((107 / 91 : ℝ) * (23 / 10)) + 1) * (2 * ((7 / 9 : ℝ) * (23 / 10)) + 1) <
        (2 * (Real.logb 10 15 * Real.log 10) + 1) * (2 * (Real.logb 10 6 * Real.log 10) + 1) :=
      mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
    have p123 := mul_lt_mul'' p12 (by linarith :
      2 * ((59 / 98 : ℝ) * (23 / 10)) + 1 < 2 * (Real.logb 10 4 * Real.log 10) + 1)
      (by norm_num) (by norm_num)
    linarith
  · rw [hunsh_eq]
    have a1 : (2 * (102 / 89 : ℝ) + 1) < 2 * Real.logb 10 14 + 1 := by linarith
    have a2 : (2 * (65 / 93 : ℝ) + 1) < 2 * Real.logb 10 5 + 1 := by linarith
    have a3 : (2 * (52 / 109 : ℝ) + 1) < 2 * Real.logb 10 3 + 1 := by linarith
    have p12 := mul_lt_mul'' a1 a2 (by norm_num) (by norm_num)
    have p123 := mul_lt_mul'' p12 a3 (by norm_num) (by norm_num)
    linarith
  · rw [hunsh_eq]
    have b1 : 2 * Real.logb 10 14 + 1 < 2 * (47 / 41 : ℝ) + 1 := by linarith
    have b2 : 2 * Real.logb 10 5 + 1 < 2 * (100 / 143 : ℝ) + 1 := by linarith
    have b3 : 2 * Real.logb 10 3 + 1 < 2 * (73 / 153 : ℝ) + 1 := by linarith
    have p1 : 0 < 2 * Real.logb 10 14 + 1 := by linarith
    have p2 : 0 < 2 * Real.logb 10 5 + 1 := by linarith
    have p3 : 0 < 2 * Real.logb 10 3 + 1 := by linarith
    have p12 := mul_lt_mul'' b1 b2 p1.le p2.le
    have p123 := mul_lt_mul'' p12 b3 (mul_nonneg p1.le p2.le) p3.le
    linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for `IsDelineableChain` and
`exists_isCAD_signInvariant_ncard_le_of_delineableChain` on the 2-variable parabola `{x² - y}`:
the Collins projection chain is delineable, non-constant (`degreeSum > 0`), and yields a
sign-invariant CAD satisfying Eq. (2). -/
theorem delineableChain_nonvacuity_witness :
    let F : Finset (MvPolynomial (Fin 2) ℝ) := {X 0 ^ 2 - X 1}
    let S : ProjChain 2 ℝ := collinsProjChain F (Equiv.refl (Fin 2))
    IsDelineableChain S ∧
      0 < degreeSum 0 (S (Fin.last 1)) ∧
      ∃ 𝒞, TauCeti.IsCAD 2 𝒞 ∧
        (∀ f ∈ S (Fin.last 1), ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) ∧
        𝒞.ncard ≤ maxCellsBound S := by
  classical
  let F : Finset (MvPolynomial (Fin 2) ℝ) := {X 0 ^ 2 - X 1}
  let S : ProjChain 2 ℝ := collinsProjChain F (Equiv.refl (Fin 2))
  have hdel : IsDelineableChain S := isDelineableChain_collinsProjChain F (Equiv.refl (Fin 2))
  have htop : S (Fin.last 1) = F := by
    simp [S, collinsProjChain_apply, MvPolynomial.rename_id]
  have hdeg : 0 < degreeSum 0 (S (Fin.last 1)) := by
    rw [htop, degreeSum_singleton]
    have hcoeff : (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 2) = 1 := by
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, hne]
    have hmem : Finsupp.single (0 : Fin 2) 2 ∈
        (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℝ).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact one_ne_zero
    have hle := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 2) hmem
    simp at hle
    omega
  exact ⟨hdel, hdeg, exists_isCAD_signInvariant_ncard_le_of_delineableChain hdel⟩

end RunningExample

end Papers.arxiv_2206_13480

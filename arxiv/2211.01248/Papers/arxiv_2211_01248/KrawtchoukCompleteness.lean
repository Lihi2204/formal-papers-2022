module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01248.Integrality
public import Papers.arxiv_2211_01248.MassTransfer
public import Papers.arxiv_2211_01248.Pseudoprobability

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact Completeness of the Krawtchouk LP Hierarchy

This module formalizes the arbitrary-level relaxation bounds, pseudoprobability value equivalence
and dimension relaxation, exact completeness at hierarchy level $\ell \ge n$, integrality of
$\mathrm{GL}_\ell(F)$-invariant optimal solutions, approximate completeness beyond level
$\Omega_{\varepsilon, q}(n^2)$, and a concrete intended-domain binary parity-check witness for the
higher-order Krawtchouk linear programming hierarchy in Leonardo Nagami Coregliano, Fernando Granha
Jeronimo, and Chris Jones, *Exact Completeness of LP Hierarchies for Linear Codes*
(`arXiv:2211.01248v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.maxLinearCodeSize_pow_le_krawtchoukLPVal`,
  `Papers.arxiv_2211_01248.krawtchoukLPVal_nonneg`,
  `Papers.arxiv_2211_01248.maxLinearCodeSize_le_krawtchoukLPVal_rpow`: arbitrary-level lower
  bounds $A_q^{\mathrm{Lin}}(n, d)^\ell \le \mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n,
  d, \ell))$ and $A_q^{\mathrm{Lin}}(n, d) \le \mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}
  (n, d, \ell))^{1/\ell}$ for $\ell \ge 1$.
- `Papers.arxiv_2211_01248.isIntegralTupleSolution_iff_isSubspaceProbDist`,
  `Papers.arxiv_2211_01248.krawtchoukLPVal_eq_krawtchoukPseudoprobOrigVal`,
  `Papers.arxiv_2211_01248.krawtchoukLPVal_le_krawtchoukPseudoprobDimVal`: Möbius-transform
  integrality characterization for $\mathrm{GL}_\ell(F)$-invariant tuple assignments, value-level
  equivalence with the distance-constrained pseudoprobability LP, and value-level relaxation to the
  dimension-weakened pseudoprobability LP for $\ell \ge n$.
- `Papers.arxiv_2211_01248.krawtchoukLPObj_le_of_isIntegralTupleSolution`,
  `Papers.arxiv_2211_01248.IsKrawtchoukLPOptimal.glSymmetrize`,
  `Papers.arxiv_2211_01248.krawtchoukLPVal_eq_pow_maxLinearCodeSize`,
  `Papers.arxiv_2211_01248.maxLinearCodeSize_eq_krawtchoukLPVal_rpow`,
  `Papers.arxiv_2211_01248.maxLinearCodeSize_eq_krawtchoukLPVal_rpow_of_pos`,
  `Papers.arxiv_2211_01248.isKrawtchoukLPOptimal_iff_obj_eq`,
  `Papers.arxiv_2211_01248.isIntegralTupleSolution_of_krawtchoukLPOptimal`,
  `Papers.arxiv_2211_01248.exists_isGLInvariant_krawtchoukLPOptimal_and_integral`: exact
  completeness $A_q^{\mathrm{Lin}}(n, d) = \mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n,
  d, \ell))^{1/\ell}$ and integrality of every $\mathrm{GL}_\ell(F)$-invariant optimal solution for
  $\ell \ge n$.
- `Papers.arxiv_2211_01248.approx_completeness_krawtchoukLP`: approximate completeness beyond
  level $\Omega_{\varepsilon, q}(n^2)$ as an immediate consequence of exact completeness at level
  $\ell \ge n$.
- `Papers.arxiv_2211_01248.krawtchoukLPVal_zmod2_three_two_three`,
  `Papers.arxiv_2211_01248.isKrawtchoukLPOptimal_parityCheckCode`,
  `Papers.arxiv_2211_01248.exists_krawtchoukLPFeasible_not_integral_zmod2_three_two_three`:
  concrete $[3, 2, 2]_2$ binary parity-check code witness at $(n, d, \ell) = (3, 2, 3)$ verifying
  $\mathsf{val} = 64$, $\mathsf{val}^{1/3} = 4$, joint satisfiability of the optimality and
  integrality theorems, and sharpness of the optimality hypothesis.

## Source correspondence

- `prelim.tex` lines 60–61, Figure `\ref{lp:klp}` (lines 95–96), and `intro.tex` line 112
  (`arXiv:2211.01248v1`): arbitrary-level relaxation bound
  $A_q^{\mathrm{Lin}}(n, d) \le \mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d,
  \ell))^{1/\ell}$.
- `kraw_completeness.tex` Lemma `\ref{lem:mobius}` (lines 77–97), Lemma `\ref{lem:pseudoprob}`
  (lines 190–200), and Lemma `\ref{lemma:kraw_pseudoprob}` (lines 316–324): tuple-level Möbius
  integrality characterization, pseudoprobability LP value equivalence, and dimension-weakened
  relaxation bound.
- `intro.tex` Theorem `\ref{thm:completeness_kraw}` (lines 120–122) and `kraw_completeness.tex`
  Theorem `\ref{thm:completeness}` (lines 349–429): exact completeness at level $\ell \ge n$ and
  integrality of every $\mathrm{GL}_\ell(F)$-invariant optimal solution.
- `intro.tex` Theorem `\ref{theo:completeness_informal}` (lines 109–115): approximate completeness
  for $\ell \ge \Omega_{\varepsilon, q}(n^2)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. Arbitrary-Level Relaxation Bounds -/

section RelaxationBounds

private theorem pow_rpow_one_div {x : ℝ} (hx : 0 ≤ x) {ℓ : ℕ} (hℓ₀ : 0 < ℓ) :
    (x ^ ℓ) ^ (1 / (ℓ : ℝ)) = x := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ₀.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hℓ_ne, Real.rpow_one]

/-- At every hierarchy level $\ell \in \mathbb{N}$, the optimal value of
$\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$ is at least $A_q^{\mathrm{Lin}}(n, d)^\ell$,
witnessed by the true tuple solution of an optimal linear code. -/
theorem maxLinearCodeSize_pow_le_krawtchoukLPVal (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n d ℓ : ℕ) :
    (maxLinearCodeSize F n d : ℝ) ^ ℓ ≤ krawtchoukLPVal F n d ℓ := by
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have hcard : Nat.card C = maxLinearCodeSize F n d := by
    rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  rw [krawtchoukLPVal_def, ← hcard, ← krawtchoukLPObj_trueSolution C ℓ]
  exact le_csSup (bddAbove_krawtchoukLP F n d ℓ) ⟨trueSolution C ℓ,
    hC_dist.isKrawtchoukLPFeasible_trueSolution, rfl⟩

/-- The optimal value of $\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$ is nonnegative for
all parameters $n, d, \ell \in \mathbb{N}$. -/
theorem krawtchoukLPVal_nonneg (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d ℓ : ℕ) :
    0 ≤ krawtchoukLPVal F n d ℓ :=
  (pow_nonneg (Nat.cast_nonneg _) ℓ).trans (maxLinearCodeSize_pow_le_krawtchoukLPVal F n d ℓ)

/-- At every positive hierarchy level $\ell \ge 1$, the normalized LP value
$\mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))^{1/\ell}$ upper-bounds the
maximum linear code size $A_q^{\mathrm{Lin}}(n, d)$. -/
theorem maxLinearCodeSize_le_krawtchoukLPVal_rpow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ₀ : 0 < ℓ) :
    (maxLinearCodeSize F n d : ℝ) ≤ krawtchoukLPVal F n d ℓ ^ (1 / (ℓ : ℝ)) := by
  calc
    (maxLinearCodeSize F n d : ℝ)
        = ((maxLinearCodeSize F n d : ℝ) ^ ℓ) ^ (1 / (ℓ : ℝ)) :=
      (pow_rpow_one_div (Nat.cast_nonneg _) hℓ₀).symm
    _ ≤ krawtchoukLPVal F n d ℓ ^ (1 / (ℓ : ℝ)) :=
      Real.rpow_le_rpow (by positivity)
        (maxLinearCodeSize_pow_le_krawtchoukLPVal F n d ℓ) (by positivity)

end RelaxationBounds

/-! ### 2. Tuple-Level Möbius Integrality and Value-Level Pseudoprobability Reductions -/

section PseudoprobabilityValueReductions

/-- For $\ell \ge n$, a $\mathrm{GL}_\ell(F)$-invariant tuple assignment $a : (F^n)^\ell \to
\mathbb{R}$ is an integral tuple solution for minimum distance $d$ if and only if the Möbius
transform of its subspace parameterization is a subspace probability distribution supported on
linear codes of minimum distance at least $d$. -/
theorem isIntegralTupleSolution_iff_isSubspaceProbDist {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) {a : (Fin ℓ → Fin n → F) → ℝ}
    (hinv : IsGLInvariant a) :
    IsIntegralTupleSolution d a ↔
      IsSubspaceProbDist (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) ∧
        ∀ C : LinearCode F (Fin n),
          moebiusSubspaceTransform (subspaceValOfTuple hℓ a) C ≠ 0 → HasMinDistAtLeast d C := by
  constructor
  · intro ha
    rw [isIntegralTupleSolution_def] at ha
    rcases ha with ⟨w, hw_prob, hw_dist, ha_eq⟩
    have hsub : subspaceValOfTuple hℓ a = upperSubspaceSum w := by
      ext S
      obtain ⟨x, hx⟩ := exists_tupleSpan_eq hℓ S
      rw [← hx, subspaceValOfTuple_tupleSpan hinv hℓ x, ha_eq x,
        upperSubspaceSum_eq_sum_subspaceTrueSolution]
      simp_rw [subspaceTrueSolution_tupleSpan]
    have hmob : moebiusSubspaceTransform (subspaceValOfTuple hℓ a) = w := by
      rw [hsub, moebiusSubspaceTransform_upperSubspaceSum]
    rw [hmob]
    exact ⟨hw_prob, hw_dist⟩
  · rintro ⟨hp_prob, hp_dist⟩
    refine isIntegralTupleSolution_of_isSubspaceProbDist hp_prob (fun S hw ↦ ?_) (fun x ↦ ?_)
    · by_contra hpS
      exact not_hasMinDistAtLeast_iff.mpr hw (hp_dist S hpS)
    · rw [upperSubspaceSum_moebiusSubspaceTransform, subspaceValOfTuple_tupleSpan hinv hℓ]

/-- For $\ell \ge n$, the unsymmetrized Krawtchouk LP and the distance-constrained Krawtchouk
pseudoprobability LP have the exact same optimal value. -/
theorem krawtchoukLPVal_eq_krawtchoukPseudoprobOrigVal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    krawtchoukLPVal F n d ℓ = krawtchoukPseudoprobOrigVal F n d ℓ := by
  rw [krawtchoukLPVal_def, krawtchoukPseudoprobOrigVal_def]
  congr 1
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact exists_origFeasible_of_krawtchoukLPFeasible hℓ ha
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨ha, -, hobj⟩ := krawtchoukLP_of_krawtchoukPseudoprobOrig hp
    exact ⟨_, ha, hobj⟩

/-- For $\ell \ge n$, the dimension-weakened Krawtchouk pseudoprobability LP is a value-level
relaxation of the unsymmetrized Krawtchouk LP. -/
theorem krawtchoukLPVal_le_krawtchoukPseudoprobDimVal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    krawtchoukLPVal F n d ℓ ≤ krawtchoukPseudoprobDimVal F n d ℓ := by
  rw [krawtchoukLPVal_def, krawtchoukPseudoprobDimVal_def]
  have hne : {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsKrawtchoukLPFeasible d a ∧ krawtchoukLPObj a = v}.Nonempty :=
    ⟨_, trueSolution (⊥ : LinearCode F (Fin n)) ℓ,
      (hasMinDistAtLeast_bot d).isKrawtchoukLPFeasible_trueSolution, rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ p : LinearCode F (Fin n) → ℝ,
      IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧ krawtchoukPseudoprobObj ℓ p = v} := by
    refine ⟨(maxLinearCodeSize F n d : ℝ) ^ ℓ, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    exact krawtchoukPseudoprobObj_le_of_dimFeasible hℓ hp
  refine csSup_le_csSup hbdd hne ?_
  rintro v ⟨a, ha, rfl⟩
  exact exists_dimFeasible_of_krawtchoukLPFeasible hℓ ha

end PseudoprobabilityValueReductions

/-! ### 3. Exact Completeness and Integrality of Optimal Solutions -/

section ExactCompleteness

/-- Every integral tuple solution $a$ for minimum distance $d$ has unsymmetrized Krawtchouk LP
objective value at most $A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem krawtchoukLPObj_le_of_isIntegralTupleSolution {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ}
    (ha : IsIntegralTupleSolution d a) :
    krawtchoukLPObj a ≤ (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
  rw [isIntegralTupleSolution_def] at ha
  rcases ha with ⟨w, hw_prob, hw_dist, ha_eq⟩
  obtain ⟨hw_nonneg, hw_sum⟩ := isSubspaceProbDist_iff.mp hw_prob
  have hsum : krawtchoukLPObj a =
      ∑ C : LinearCode F (Fin n), w C * (Nat.card C : ℝ) ^ ℓ := by
    rw [krawtchoukLPObj_def]
    simp_rw [ha_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Finset.mul_sum, ← krawtchoukLPObj_def, krawtchoukLPObj_trueSolution]
  rw [hsum]
  calc
    ∑ C : LinearCode F (Fin n), w C * (Nat.card C : ℝ) ^ ℓ
        ≤ ∑ C : LinearCode F (Fin n), w C * (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
      refine Finset.sum_le_sum fun C _ ↦ ?_
      by_cases hwC : w C = 0
      · simp [hwC]
      · have hcard : (Nat.card C : ℝ) ≤ maxLinearCodeSize F n d := by
          exact_mod_cast (hw_dist C hwC).natCard_le_maxLinearCodeSize
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard ℓ) (hw_nonneg C)
    _ = (∑ C : LinearCode F (Fin n), w C) * (maxLinearCodeSize F n d : ℝ) ^ ℓ :=
      (Finset.sum_mul _ _ _).symm
    _ = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by rw [hw_sum, one_mul]

/-- Reynolds symmetrization over $\mathrm{GL}_\ell(F)$ preserves optimality for
$\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$. -/
theorem IsKrawtchoukLPOptimal.glSymmetrize {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsKrawtchoukLPOptimal d a) :
    IsKrawtchoukLPOptimal d (Papers.arxiv_2211_01248.glSymmetrize a) := by
  rw [isKrawtchoukLPOptimal_def] at ha ⊢
  rcases ha with ⟨ha_feas, ha_opt⟩
  refine ⟨ha_feas.glSymmetrize, fun b hb ↦ ?_⟩
  rw [krawtchoukLPObj_glSymmetrize]
  exact ha_opt b hb

/-- Exact completeness of the Krawtchouk LP hierarchy in unnormalized form: for $\ell \ge n$,
$\mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)) =
A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem krawtchoukLPVal_eq_pow_maxLinearCodeSize {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    krawtchoukLPVal F n d ℓ = (maxLinearCodeSize F n d : ℝ) ^ ℓ :=
  le_antisymm
    ((krawtchoukLPVal_le_krawtchoukPseudoprobDimVal hℓ).trans_eq
      (krawtchoukPseudoprobDimVal_eq hℓ))
    (maxLinearCodeSize_pow_le_krawtchoukLPVal F n d ℓ)

/-- Exact completeness of the Krawtchouk LP hierarchy in $1/\ell$-normalized form: for $\ell > 0$
with $\ell \ge n$, $A_q^{\mathrm{Lin}}(n, d) =
\mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))^{1/\ell}$. -/
theorem maxLinearCodeSize_eq_krawtchoukLPVal_rpow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ₀ : 0 < ℓ) (hℓ : n ≤ ℓ) :
    (maxLinearCodeSize F n d : ℝ) = krawtchoukLPVal F n d ℓ ^ (1 / (ℓ : ℝ)) := by
  rw [krawtchoukLPVal_eq_pow_maxLinearCodeSize hℓ, pow_rpow_one_div (Nat.cast_nonneg _) hℓ₀]

/-- Exact completeness of the Krawtchouk LP hierarchy for positive blocklength $n > 0$ and
$\ell \ge n$: $A_q^{\mathrm{Lin}}(n, d) =
\mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell))^{1/\ell}$. -/
theorem maxLinearCodeSize_eq_krawtchoukLPVal_rpow_of_pos {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hn : 0 < n) (hℓ : n ≤ ℓ) :
    (maxLinearCodeSize F n d : ℝ) = krawtchoukLPVal F n d ℓ ^ (1 / (ℓ : ℝ)) :=
  maxLinearCodeSize_eq_krawtchoukLPVal_rpow (hn.trans_le hℓ) hℓ

/-- For $\ell \ge n$, a tuple assignment $a$ is optimal for
$\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$ if and only if $a$ is feasible and its
objective value equals $A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem isKrawtchoukLPOptimal_iff_obj_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} (hℓ : n ≤ ℓ) {a : (Fin ℓ → Fin n → F) → ℝ} :
    IsKrawtchoukLPOptimal d a ↔
      IsKrawtchoukLPFeasible d a ∧ krawtchoukLPObj a = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
  rw [isKrawtchoukLPOptimal_def]
  constructor
  · rintro ⟨ha_feas, ha_opt⟩
    refine ⟨ha_feas, le_antisymm ?_ ?_⟩
    · rw [← krawtchoukLPVal_eq_pow_maxLinearCodeSize hℓ, krawtchoukLPVal_def]
      exact le_csSup (bddAbove_krawtchoukLP F n d ℓ) ⟨a, ha_feas, rfl⟩
    · obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
      have hcard : Nat.card C = maxLinearCodeSize F n d := by
        rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]
      simpa [hcard] using ha_opt (trueSolution C ℓ) hC_dist.isKrawtchoukLPFeasible_trueSolution
  · rintro ⟨ha_feas, ha_obj⟩
    refine ⟨ha_feas, fun b hb ↦ ?_⟩
    rw [ha_obj, ← krawtchoukLPVal_eq_pow_maxLinearCodeSize hℓ, krawtchoukLPVal_def]
    exact le_csSup (bddAbove_krawtchoukLP F n d ℓ) ⟨b, hb, rfl⟩

/-- For $\ell \ge n$, every $\mathrm{GL}_\ell(F)$-invariant optimal solution $a$ of
$\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$ is an integral tuple solution, i.e., a convex
combination of true solutions of linear codes of minimum distance at least $d$. -/
theorem isIntegralTupleSolution_of_krawtchoukLPOptimal {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (hinv : IsGLInvariant a) (ha : IsKrawtchoukLPOptimal d a) :
    IsIntegralTupleSolution d a := by
  rw [isKrawtchoukLPOptimal_def] at ha
  rcases ha with ⟨ha_feas, ha_opt⟩
  obtain ⟨hp_feas, hp_obj, ha_up⟩ :=
    krawtchoukPseudoprobOrig_of_krawtchoukLP hℓ ha_feas hinv
  let p := moebiusSubspaceTransform (subspaceValOfTuple hℓ a)
  have hp_opt : IsKrawtchoukPseudoprobOrigOptimal d ℓ p := by
    rw [isKrawtchoukPseudoprobOrigOptimal_def]
    refine ⟨hp_feas, fun q hq ↦ ?_⟩
    obtain ⟨hb_feas, -, hb_obj⟩ := krawtchoukLP_of_krawtchoukPseudoprobOrig hq
    calc
      krawtchoukPseudoprobObj ℓ q
          = krawtchoukLPObj (fun x ↦ upperSubspaceSum q (tupleSpan x)) := hb_obj.symm
      _ ≤ krawtchoukLPObj a := ha_opt _ hb_feas
      _ = krawtchoukPseudoprobObj ℓ p := hp_obj.symm
  have hp_prob : IsSubspaceProbDist p :=
    (isSubspaceProbDist_of_krawtchoukPseudoprobOrigOptimal hℓ hp_opt).1
  have hp_dist : ∀ S : LinearCode F (Fin n),
      (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0 := by
    rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp_feas
    exact hp_feas.2.1
  exact isIntegralTupleSolution_of_isSubspaceProbDist hp_prob hp_dist ha_up

/-- For $\ell \ge n$, there exists a $\mathrm{GL}_\ell(F)$-invariant optimal and integral tuple
solution of $\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n, d, \ell)$ attaining objective value
$A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem exists_isGLInvariant_krawtchoukLPOptimal_and_integral {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsGLInvariant a ∧ IsKrawtchoukLPOptimal d a ∧ IsIntegralTupleSolution d a ∧
        krawtchoukLPObj a = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  have hobj : krawtchoukLPObj (trueSolution C ℓ) = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
    rw [krawtchoukLPObj_trueSolution, natCard_linearCode, hC_dim,
      maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  have hinv : IsGLInvariant (trueSolution C ℓ) := isGLInvariant_trueSolution C ℓ
  have hopt : IsKrawtchoukLPOptimal d (trueSolution C ℓ) :=
    (isKrawtchoukLPOptimal_iff_obj_eq hℓ).mpr
      ⟨hC_dist.isKrawtchoukLPFeasible_trueSolution, hobj⟩
  exact ⟨trueSolution C ℓ, hinv, hopt,
    isIntegralTupleSolution_of_krawtchoukLPOptimal hℓ hinv hopt, hobj⟩

end ExactCompleteness

/-! ### 4. Approximate Completeness Beyond Level $\Omega_{\varepsilon, q}(n^2)$ -/

section ApproximateCompleteness

/-- Approximate completeness of the Krawtchouk LP hierarchy beyond level
$\Omega_{\varepsilon, q}(n^2)$: for every finite field $F$ and $\varepsilon > 0$, there exists a
positive constant $C \in \mathbb{N}$ such that for all $n \ge 1$, $d \in \mathbb{N}$, and
$\ell \ge C n^2$, the normalized LP value $\mathsf{val}(\mathrm{KrawtchoukLP}^F_{\mathrm{Lin}}(n,
d, \ell))^{1/\ell}$ lies between $A_q^{\mathrm{Lin}}(n, d)$ and
$(1 + \varepsilon) A_q^{\mathrm{Lin}}(n, d)$. -/
theorem approx_completeness_krawtchoukLP (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ (d : ℕ) {ℓ : ℕ}, C * n ^ 2 ≤ ℓ →
      (maxLinearCodeSize F n d : ℝ) ≤ krawtchoukLPVal F n d ℓ ^ (1 / (ℓ : ℝ)) ∧
      krawtchoukLPVal F n d ℓ ^ (1 / (ℓ : ℝ)) ≤ (1 + ε) * maxLinearCodeSize F n d := by
  refine ⟨1, Nat.one_pos, fun {n} hn d {ℓ} hCℓ ↦ ?_⟩
  have hn2 : n ≤ 1 * n ^ 2 := by
    rw [one_mul, sq]
    exact Nat.le_mul_self n
  have hℓ : n ≤ ℓ := hn2.trans hCℓ
  have hℓ₀ : 0 < ℓ := hn.trans_le hℓ
  have heq := maxLinearCodeSize_eq_krawtchoukLPVal_rpow (F := F) (d := d) hℓ₀ hℓ
  refine ⟨heq.le, ?_⟩
  rw [← heq]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right hε.le)

end ApproximateCompleteness

/-! ### 5. Concrete Intended-Domain Binary Parity-Check Code Witness -/

section ConcreteWitness

/-- At blocklength $n = 3$, minimum distance $d = 2$, and hierarchy level $\ell = 3$ over
$\mathbb{F}_2$, the unsymmetrized Krawtchouk LP has exact optimal value $64$ and cube-root
normalized value $4 = A_2^{\mathrm{Lin}}(3, 2)$. -/
theorem krawtchoukLPVal_zmod2_three_two_three :
    krawtchoukLPVal (ZMod 2) 3 2 3 = 64 ∧
      krawtchoukLPVal (ZMod 2) 3 2 3 ^ (1 / (3 : ℝ)) = 4 := by
  refine ⟨?_, ?_⟩
  · rw [krawtchoukLPVal_eq_pow_maxLinearCodeSize (le_refl 3), maxLinearCodeSize_zmod2_three_two]
    norm_num
  · have h := maxLinearCodeSize_eq_krawtchoukLPVal_rpow (F := ZMod 2) (n := 3) (d := 2) (ℓ := 3)
      (by decide) (le_refl 3)
    rw [maxLinearCodeSize_zmod2_three_two] at h
    simpa using h.symm

/-- On the $[3, 2, 2]_2$ binary even-weight parity-check code at hierarchy level $\ell = 3$, the
true tuple solution $a^{\mathcal{C}}$ jointly satisfies $\mathrm{GL}_3(\mathbb{F}_2)$-invariance,
Krawtchouk LP optimality, and tuple integrality. -/
theorem isKrawtchoukLPOptimal_parityCheckCode :
    IsGLInvariant (trueSolution parityCheckCode 3) ∧
      IsKrawtchoukLPOptimal 2 (trueSolution parityCheckCode 3) ∧
      IsIntegralTupleSolution 2 (trueSolution parityCheckCode 3) := by
  have hinv : IsGLInvariant (trueSolution parityCheckCode 3) :=
    isGLInvariant_trueSolution parityCheckCode 3
  have hobj : krawtchoukLPObj (trueSolution parityCheckCode 3) =
      (maxLinearCodeSize (ZMod 2) 3 2 : ℝ) ^ 3 := by
    rw [krawtchoukLPObj_trueSolution, natCard_linearCode, finrank_parityCheckCode, ZMod.card,
      maxLinearCodeSize_zmod2_three_two]
    norm_num
  have hopt : IsKrawtchoukLPOptimal 2 (trueSolution parityCheckCode 3) :=
    (isKrawtchoukLPOptimal_iff_obj_eq (le_refl 3)).mpr
      ⟨hasMinDistAtLeast_parityCheckCode.isKrawtchoukLPFeasible_trueSolution, hobj⟩
  exact ⟨hinv, hopt, isIntegralTupleSolution_of_krawtchoukLPOptimal (le_refl 3) hinv hopt⟩

/-- Sharpness witness for optimality in `isIntegralTupleSolution_of_krawtchoukLPOptimal`: at the
same parameters $(F, n, d, \ell) = (\mathbb{F}_2, 3, 2, 3)$, there exists a
$\mathrm{GL}_3(\mathbb{F}_2)$-invariant feasible solution of $\mathrm{KrawtchoukLP}$ that is not an
integral tuple solution. -/
theorem exists_krawtchoukLPFeasible_not_integral_zmod2_three_two_three :
    ∃ b : (Fin 3 → Fin 3 → ZMod 2) → ℝ,
      IsGLInvariant b ∧ IsKrawtchoukLPFeasible 2 b ∧ ¬ IsIntegralTupleSolution 2 b := by
  obtain ⟨p, hp, hnot_prob⟩ := exists_not_integral_zmod2_three_two
  obtain ⟨hb_feas, hb_inv, -⟩ := krawtchoukLP_of_krawtchoukPseudoprobOrig hp
  refine ⟨fun x ↦ upperSubspaceSum p (tupleSpan x), hb_inv, hb_feas, fun hb_int ↦ ?_⟩
  have hprob := ((isIntegralTupleSolution_iff_isSubspaceProbDist (le_refl 3) hb_inv).mp hb_int).1
  have hsub : subspaceValOfTuple (le_refl 3) (fun x ↦ upperSubspaceSum p (tupleSpan x)) =
      upperSubspaceSum p := by
    ext S
    obtain ⟨x, rfl⟩ := exists_tupleSpan_eq (le_refl 3) S
    exact subspaceValOfTuple_tupleSpan hb_inv (le_refl 3) x
  rw [hsub, moebiusSubspaceTransform_upperSubspaceSum] at hprob
  exact hnot_prob hprob

end ConcreteWitness

end Papers.arxiv_2211_01248

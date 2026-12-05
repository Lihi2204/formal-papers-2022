module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06132.ComplexityNP
public import Papers.arxiv_2205_06132.ComplexityReduction
import Papers.arxiv_2205_06132.RigidBudget
import Papers.arxiv_2205_06132.ComplexitySound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complexity of Welfare-Maximizing Core-Stable Outcomes (Section 5.2, Theorem 3)

This module completes the unconditional proof of **Theorem 3 (`thm:mbsbm-compl`, `main.tex:897`)**:
both general `MBSBM` and balanced zero-reserve `MBSBMZeroReserve` are **NP-complete**
(`Cslib.Complexity.NPComplete`) under `encMBSBM`.

Combining `ComplexityNP.lean` (`MBSBM ∈ NP`, `MBSBMZeroReserve ∈ NP`),
`ComplexityReduction.lean` (`independentSetToMBSBM` polynomial-time reduction + rigid-budget
hypotheses with `K = 10`), `ComplexitySound.lean`, and `RigidBudget.lean`
(`exists_corePrice_iff_isBudgetStable`), we prove
`independentSetToMBSBM x ∈ MBSBM ↔ x ∈ Cslib.Complexity.IndependentSet` and deduce
NP-completeness without relying on the false Lemma 5 (`Lemma5Disproof.lean`).

## Main results

* `Papers.arxiv_2205_06132.independentSetToMBSBM_mem_iff`,
  `Papers.arxiv_2205_06132.independentSetToMBSBM_mem_zeroReserve_iff`: correctness of the
  rigid-budget reduction from `Cslib.Complexity.IndependentSet`.
* `Papers.arxiv_2205_06132.polyTimeReducible_IndependentSet_MBSBM`,
  `Papers.arxiv_2205_06132.polyTimeReducible_IndependentSet_MBSBMZeroReserve`: polynomial-time
  reductions.
* `Papers.arxiv_2205_06132.mbsbm_npHard`, `Papers.arxiv_2205_06132.mbsbmZeroReserve_npHard`:
  NP-hardness.
* `Papers.arxiv_2205_06132.mbsbm_npComplete`,
  `Papers.arxiv_2205_06132.mbsbmZeroReserve_npComplete`: **Theorem 3 (`thm:mbsbm-compl`)**.
* `Papers.arxiv_2205_06132.mbsbm_yes_witness`,
  `Papers.arxiv_2205_06132.mbsbm_no_witness`: concrete non-degenerate YES and NO witnesses.
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators
open Cslib.Complexity

/-! ### Section 2: Completeness of `independentSetToMBSBM` (`IndependentSet → MBSBM`) -/

private def reducedAssignIdx (n : ℕ) (E : List (ℕ × ℕ)) (inI : ℕ → Bool) (i : ℕ) : ℕ :=
  if i < 3 * n then
    let u := i / 3
    if inI u then
      match i % 3 with | 0 => 3 * u + 2 | 1 => 3 * u | _ => 3 * u + 1
    else
      match i % 3 with | 0 => 3 * u + 1 | 1 => 3 * u + 2 | _ => 3 * u
  else
    let r := (i - 3 * n) / 3
    let e := E.getD r (0, 0)
    if inI e.1 then
      match (i - 3 * n) % 3 with
      | 0 => 3 * n + 3 * r + 1
      | 1 => 3 * n + 3 * r + 2
      | _ => 3 * n + 3 * r
    else
      match (i - 3 * n) % 3 with
      | 0 => 3 * n + 3 * r + 2
      | 1 => 3 * n + 3 * r
      | _ => 3 * n + 3 * r + 1

private theorem reducedAssignIdx_lt (n m : ℕ) (E : List (ℕ × ℕ)) (inI : ℕ → Bool)
    {i : ℕ} (hi : i < 3 * n + 3 * m) : reducedAssignIdx n E inI i < 3 * n + 3 * m := by
  unfold reducedAssignIdx; dsimp only; split_ifs <;> split <;> omega

private theorem reducedAssignIdx_inj (n : ℕ) (E : List (ℕ × ℕ)) (inI : ℕ → Bool)
    {i₁ i₂ : ℕ} (heq : reducedAssignIdx n E inI i₁ = reducedAssignIdx n E inI i₂) :
    i₁ = i₂ := by
  unfold reducedAssignIdx at heq
  dsimp only at heq
  by_cases h1V : i₁ < 3 * n <;> by_cases h2V : i₂ < 3 * n
  · simp only [h1V, h2V, ↓reduceIte] at heq
    have hu : i₁ / 3 = i₂ / 3 := by
      split_ifs at heq <;> split at heq <;> split at heq <;> omega
    rw [hu] at heq
    have hm1 : i₁ % 3 = 0 ∨ i₁ % 3 = 1 ∨ i₁ % 3 = 2 := by omega
    have hm2 : i₂ % 3 = 0 ∨ i₂ % 3 = 1 ∨ i₂ % 3 = 2 := by omega
    split_ifs at heq <;> rcases hm1 with a | a | a <;> rcases hm2 with b | b | b <;>
      simp only [a, b] at heq <;> omega
  · simp only [h1V, h2V, ↓reduceIte] at heq
    split_ifs at heq <;> split at heq <;> split at heq <;> omega
  · simp only [h1V, h2V, ↓reduceIte] at heq
    split_ifs at heq <;> split at heq <;> split at heq <;> omega
  · simp only [h1V, h2V, ↓reduceIte] at heq
    have hr : (i₁ - 3 * n) / 3 = (i₂ - 3 * n) / 3 := by
      split_ifs at heq <;> split at heq <;> split at heq <;> omega
    rw [hr] at heq
    have hm1 : (i₁ - 3 * n) % 3 = 0 ∨ (i₁ - 3 * n) % 3 = 1 ∨ (i₁ - 3 * n) % 3 = 2 := by omega
    have hm2 : (i₂ - 3 * n) % 3 = 0 ∨ (i₂ - 3 * n) % 3 = 1 ∨ (i₂ - 3 * n) % 3 = 2 := by omega
    split_ifs at heq <;> rcases hm1 with a | a | a <;> rcases hm2 with b | b | b <;>
      simp only [a, b] at heq <;> omega

private theorem reduced_complete_bs_vertex (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (inI : ℕ → Bool)
    (hIndep : ∀ r < (distinctEdges x.graph).length,
      let e := (distinctEdges x.graph).getD r (0, 0)
      ¬(inI e.1 = true ∧ inI e.2 = true))
    (i : Fin (independentSetToMBSBM x).budgets.length)
    (s : Fin (independentSetToMBSBM x).reserves.length)
    (hiV : i.val < 3 * x.graph.distinctVertices.length) :
    let n := x.graph.distinctVertices.length
    let E := distinctEdges x.graph
    let m := E.length
    let M := (independentSetToMBSBM x).toMarket
    let hBLen := (reduced_lengths hk).2.1
    let hRLen := (reduced_lengths hk).2.2.1
    let μ : Fin (independentSetToMBSBM x).budgets.length →
        Option (Fin (independentSetToMBSBM x).reserves.length) := fun k =>
      some ⟨reducedAssignIdx n E inI k.val,
        hRLen.symm ▸ reducedAssignIdx_lt n m E inI (hBLen ▸ k.isLt)⟩
    M.itemVal i (μ i) < M.val i s →
      ∃ i', μ i' = some s ∧ 0 < M.val i' s ∧ M.budget i ≤ M.budget i' := by
  intro n E m M hBLen hRLen μ hpref
  have hBLen' : (independentSetToMBSBM x).budgets.length = 3 * n + 3 * m := hBLen
  have hRLen' : (independentSetToMBSBM x).reserves.length = 3 * n + 3 * m := hRLen
  have hiLt : i.val < 3 * n + 3 * m := hBLen' ▸ i.isLt
  have hsLt : s.val < 3 * n + 3 * m := hRLen' ▸ s.isLt
  have hValEq : ∀ a b, M.val a b = reducedValFormula n m E a.val b.val := reducedMarket_val_eq hk
  have hBudEq : ∀ a, M.budget a = reducedBudgetFormula n a.val := reducedMarket_budget_eq hk
  simp only [μ, AssignmentMarket.itemVal_some] at hpref
  rw [hValEq, hValEq] at hpref
  dsimp only at hpref
  have hiV' : i.val < 3 * n := hiV
  let u := i.val / 3
  have huLt : u < n := by omega
  have hm : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hm with hi0 | hi1 | hi2
  · -- `i = ε_u` (`budget = 2`)
    by_cases hIn : inI u = true
    · have hμu : reducedAssignIdx n E inI i.val = 3 * u + 2 := by
        unfold reducedAssignIdx
        simp only [hiV', hi0, ↓reduceIte]; dsimp only [u] at hIn; rw [hIn]; rfl
      rw [hμu] at hpref
      by_cases hsV : s.val < 3 * n
      · have hs_eq : s.val = 3 * u + 1 := by
          have h3u2 : 3 * u + 2 < 3 * n := by omega
          have hdiv1 : (3 * u + 2) / 3 = i.val / 3 := by omega
          have hmod1 : (3 * u + 2) % 3 = 2 := by omega
          rw [reducedValFormula_of_lt_lt hiV' h3u2, reducedValFormula_of_lt_lt hiV' hsV] at hpref
          simp only [hi0, hdiv1, hmod1, Nat.reduceEqDiff, ↓reduceIte] at hpref
          by_cases hu' : s.val / 3 = i.val / 3
          · simp only [hu', ↓reduceIte] at hpref
            have hsm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
            rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
          · simp only [hu', ↓reduceIte] at hpref; omega
        refine ⟨⟨3 * u + 2, by omega⟩, ?_, ?_, ?_⟩
        · apply congrArg some; apply Fin.ext; dsimp only
          have h3u2 : 3 * u + 2 < 3 * n := by omega
          have hd : (3 * u + 2) / 3 = u := by omega
          have hm' : (3 * u + 2) % 3 = 2 := by omega
          unfold reducedAssignIdx; simp only [h3u2, hd, hm', hIn, ↓reduceIte]; omega
        · rw [hValEq]
          have h3u2 : 3 * u + 2 < 3 * n := by omega
          have hd1 : (3 * u + 2) / 3 = u := by omega
          have hm1 : (3 * u + 2) % 3 = 2 := by omega
          have hd2 : s.val / 3 = u := by omega
          have hm2 : s.val % 3 = 1 := by omega
          rw [reducedValFormula_of_lt_lt h3u2 hsV]
          simp only [hd1, hm1, hd2, hm2, Nat.reduceEqDiff, ↓reduceIte]; omega
        · rw [hBudEq, hBudEq]
          have h3u2 : 3 * u + 2 < 3 * n := by omega
          have hm2 : (3 * u + 2) % 3 = 2 := by omega
          rw [reducedBudgetFormula_of_lt hiV', reducedBudgetFormula_of_lt h3u2]
          simp only [hi0, hm2, Nat.reduceEqDiff, ↓reduceIte]; omega
      · let r := (s.val - 3 * n) / 3
        have hrLt : r < m := by omega
        have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 2 := by
          have h3u2 : 3 * u + 2 < 3 * n := by omega
          have hdiv1 : (3 * u + 2) / 3 = i.val / 3 := by omega
          have hmod1 : (3 * u + 2) % 3 = 2 := by omega
          rw [reducedValFormula_of_lt_lt hiV' h3u2, reducedValFormula_of_lt_ge hiV' hsV] at hpref
          simp only [hi0, hdiv1, hmod1, Nat.reduceEqDiff, ↓reduceIte] at hpref
          have h3 : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
              (s.val - 3 * n) % 3 = 2 := by omega
          rcases h3 with a | a | a <;> simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref
          · exact Or.inl a
          · omega
          · exact Or.inr a
        rcases hsm with hs0 | hs2
        · have he1 : (E.getD r (0, 0)).1 = u := by
            have h3u2 : 3 * u + 2 < 3 * n := by omega
            have hdiv1 : (3 * u + 2) / 3 = i.val / 3 := by omega
            have hmod1 : (3 * u + 2) % 3 = 2 := by omega
            rw [reducedValFormula_of_lt_lt hiV' h3u2, reducedValFormula_of_lt_ge hiV' hsV] at hpref
            simp only [hi0, hdiv1, hmod1, hs0, Nat.reduceEqDiff, ↓reduceIte] at hpref
            by_contra hne
            dsimp only [r, u] at hne
            simp only [hne, ↓reduceIte] at hpref
            omega
          refine ⟨⟨3 * n + 3 * r + 2, by omega⟩, ?_, ?_, ?_⟩
          · apply congrArg some; apply Fin.ext; dsimp only
            have hge : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
            have hd : (3 * n + 3 * r + 2 - 3 * n) / 3 = r := by omega
            have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
            unfold reducedAssignIdx
            simp only [hge, hd, hm', he1, hIn, ↓reduceIte]; omega
          · rw [hValEq]
            have hge : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
            have hd : (3 * n + 3 * r + 2 - 3 * n) / 3 = r := by omega
            have hr_eq : (s.val - 3 * n) / 3 = r := rfl
            have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
            rw [reducedValFormula_of_ge_ge hge hsV]
            simp only [hd, hr_eq, hm', hs0, Nat.reduceEqDiff, ↓reduceIte]; omega
          · rw [hBudEq, hBudEq]
            have hge : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
            have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
            rw [reducedBudgetFormula_of_lt hiV', reducedBudgetFormula_of_ge hge]
            simp only [hi0, hm', Nat.reduceEqDiff, ↓reduceIte]; omega
        · have he2 : (E.getD r (0, 0)).2 = u := by
            have h3u2 : 3 * u + 2 < 3 * n := by omega
            have hdiv1 : (3 * u + 2) / 3 = i.val / 3 := by omega
            have hmod1 : (3 * u + 2) % 3 = 2 := by omega
            rw [reducedValFormula_of_lt_lt hiV' h3u2, reducedValFormula_of_lt_ge hiV' hsV] at hpref
            simp only [hi0, hdiv1, hmod1, hs2, Nat.reduceEqDiff, ↓reduceIte] at hpref
            by_contra hne
            dsimp only [r, u] at hne
            simp only [hne, ↓reduceIte] at hpref
            omega
          have he1Not : inI (E.getD r (0, 0)).1 = false := by
            apply Bool.eq_false_iff.mpr
            intro h1In
            exact hIndep r hrLt ⟨h1In, he2 ▸ hIn⟩
          refine ⟨⟨3 * n + 3 * r, by omega⟩, ?_, ?_, ?_⟩
          · apply congrArg some; apply Fin.ext; dsimp only
            have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
            have hd : (3 * n + 3 * r - 3 * n) / 3 = r := by omega
            have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
            unfold reducedAssignIdx
            simp only [hge, hd, hm', he1Not, Bool.false_eq_true, ↓reduceIte]; omega
          · rw [hValEq]
            have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
            have hd : (3 * n + 3 * r - 3 * n) / 3 = r := by omega
            have hr_eq : (s.val - 3 * n) / 3 = r := rfl
            have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
            rw [reducedValFormula_of_ge_ge hge hsV]
            simp only [hd, hr_eq, hm', hs2, Nat.reduceEqDiff, ↓reduceIte]; omega
          · rw [hBudEq, hBudEq]
            have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
            have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
            rw [reducedBudgetFormula_of_lt hiV', reducedBudgetFormula_of_ge hge]
            simp only [hi0, hm', Nat.reduceEqDiff, ↓reduceIte]; omega
    · have hInF : inI u = false := Bool.eq_false_iff.mpr hIn
      have hμu : reducedAssignIdx n E inI i.val = 3 * u + 1 := by
        unfold reducedAssignIdx
        simp only [hiV', hi0, ↓reduceIte]; dsimp only [u] at hInF; rw [hInF]; rfl
      rw [hμu] at hpref
      have h3u1 : 3 * u + 1 < 3 * n := by omega
      have hd : (3 * u + 1) / 3 = i.val / 3 := by omega
      have hm' : (3 * u + 1) % 3 = 1 := by omega
      rw [reducedValFormula_of_lt_lt hiV' h3u1, reducedValFormula_of_lt hiV'] at hpref
      dsimp only at hpref
      simp only [hd, hi0, hm', ↓reduceIte] at hpref
      by_cases hsV : s.val < 3 * n
      · simp only [hsV, ↓reduceIte] at hpref
        by_cases hu' : s.val / 3 = i.val / 3
        · simp only [hu', ↓reduceIte] at hpref
          have hsm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
          rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
        · simp only [hu', ↓reduceIte] at hpref; omega
      · simp only [hsV, ↓reduceIte] at hpref
        have : (s.val - 3 * n) / 3 < m := by omega
        have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
            (s.val - 3 * n) % 3 = 2 := by omega
        rcases hsm with a | a | a <;> simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref
        · split_ifs at hpref <;> omega
        · omega
        · split_ifs at hpref <;> omega
  · -- `i = ζ_u` (`budget = 1`)
    by_cases hIn : inI u = true
    · have hμu : reducedAssignIdx n E inI i.val = 3 * u := by
        unfold reducedAssignIdx
        simp only [hiV', hi1, ↓reduceIte]; dsimp only [u] at hIn; rw [hIn]; rfl
      rw [hμu] at hpref
      have hs_eq : s.val = 3 * u + 2 := by
        have h3u : 3 * u < 3 * n := by omega
        have hd : (3 * u) / 3 = i.val / 3 := by omega
        have hm' : (3 * u) % 3 = 0 := by omega
        rw [reducedValFormula_of_lt_lt hiV' h3u, reducedValFormula_of_lt hiV'] at hpref
        dsimp only at hpref
        simp only [hd, hi1, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
        by_cases hsV : s.val < 3 * n
        · simp only [hsV, ↓reduceIte] at hpref
          by_cases hu' : s.val / 3 = i.val / 3
          · simp only [hu', ↓reduceIte] at hpref
            have hsm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
            rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
          · simp only [hu', ↓reduceIte] at hpref; omega
        · simp only [hsV, ↓reduceIte] at hpref; omega
      refine ⟨⟨3 * u, by omega⟩, ?_, ?_, ?_⟩
      · apply congrArg some; apply Fin.ext; dsimp only
        have h3u : 3 * u < 3 * n := by omega
        have hd : (3 * u) / 3 = u := by omega
        have hm' : (3 * u) % 3 = 0 := by omega
        unfold reducedAssignIdx; simp only [h3u, hd, hm', hIn, ↓reduceIte]; omega
      · rw [hValEq]
        have h3u : 3 * u < 3 * n := by omega
        have hsV : s.val < 3 * n := by omega
        have hd1 : (3 * u) / 3 = u := by omega
        have hm1 : (3 * u) % 3 = 0 := by omega
        have hd2 : s.val / 3 = u := by omega
        have hm2 : s.val % 3 = 2 := by omega
        rw [reducedValFormula_of_lt_lt h3u hsV]
        simp only [hd1, hm1, hd2, hm2, Nat.reduceEqDiff, ↓reduceIte]; omega
      · rw [hBudEq, hBudEq]
        have h3u : 3 * u < 3 * n := by omega
        have hm1 : (3 * u) % 3 = 0 := by omega
        rw [reducedBudgetFormula_of_lt hiV', reducedBudgetFormula_of_lt h3u]
        simp only [hi1, hm1, Nat.reduceEqDiff, ↓reduceIte]; omega
    · have hInF : inI u = false := Bool.eq_false_iff.mpr hIn
      have hμu : reducedAssignIdx n E inI i.val = 3 * u + 2 := by
        unfold reducedAssignIdx
        simp only [hiV', hi1, ↓reduceIte]; dsimp only [u] at hInF; rw [hInF]; rfl
      rw [hμu] at hpref
      have h3u2 : 3 * u + 2 < 3 * n := by omega
      have hd : (3 * u + 2) / 3 = i.val / 3 := by omega
      have hm' : (3 * u + 2) % 3 = 2 := by omega
      rw [reducedValFormula_of_lt_lt hiV' h3u2, reducedValFormula_of_lt hiV'] at hpref
      dsimp only at hpref
      simp only [hd, hi1, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
      by_cases hsV : s.val < 3 * n
      · simp only [hsV, ↓reduceIte] at hpref
        by_cases hu' : s.val / 3 = i.val / 3
        · simp only [hu', ↓reduceIte] at hpref
          have hsm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
          rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
        · simp only [hu', ↓reduceIte] at hpref; omega
      · simp only [hsV, ↓reduceIte] at hpref; omega
  · -- `i = θ_u` (`budget = 2`)
    by_cases hIn : inI u = true
    · have hμu : reducedAssignIdx n E inI i.val = 3 * u + 1 := by
        unfold reducedAssignIdx
        simp only [hiV', hi2, ↓reduceIte]; dsimp only [u] at hIn; rw [hIn]; rfl
      rw [hμu] at hpref
      have h3u1 : 3 * u + 1 < 3 * n := by omega
      have hd : (3 * u + 1) / 3 = i.val / 3 := by omega
      have hm' : (3 * u + 1) % 3 = 1 := by omega
      rw [reducedValFormula_of_lt_lt hiV' h3u1, reducedValFormula_of_lt hiV'] at hpref
      dsimp only at hpref
      simp only [hd, hi2, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
      by_cases hsV : s.val < 3 * n
      · simp only [hsV, ↓reduceIte] at hpref
        by_cases hu' : s.val / 3 = i.val / 3
        · simp only [hu', ↓reduceIte] at hpref
          have hsm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
          rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
        · simp only [hu', ↓reduceIte] at hpref; omega
      · simp only [hsV, ↓reduceIte] at hpref; omega
    · have hInF : inI u = false := Bool.eq_false_iff.mpr hIn
      have hμu : reducedAssignIdx n E inI i.val = 3 * u := by
        unfold reducedAssignIdx
        simp only [hiV', hi2, ↓reduceIte]; dsimp only [u] at hInF; rw [hInF]; rfl
      rw [hμu] at hpref
      have hs_eq : s.val = 3 * u + 1 := by
        have h3u : 3 * u < 3 * n := by omega
        have hd : (3 * u) / 3 = i.val / 3 := by omega
        have hm' : (3 * u) % 3 = 0 := by omega
        rw [reducedValFormula_of_lt_lt hiV' h3u, reducedValFormula_of_lt hiV'] at hpref
        dsimp only at hpref
        simp only [hd, hi2, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
        by_cases hsV : s.val < 3 * n
        · simp only [hsV, ↓reduceIte] at hpref
          by_cases hu' : s.val / 3 = i.val / 3
          · simp only [hu', ↓reduceIte] at hpref
            have hsm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
            rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
          · simp only [hu', ↓reduceIte] at hpref; omega
        · simp only [hsV, ↓reduceIte] at hpref; omega
      refine ⟨⟨3 * u, by omega⟩, ?_, ?_, ?_⟩
      · apply congrArg some; apply Fin.ext; dsimp only
        have h3u : 3 * u < 3 * n := by omega
        have hd : (3 * u) / 3 = u := by omega
        have hm' : (3 * u) % 3 = 0 := by omega
        unfold reducedAssignIdx
        simp only [h3u, hd, hm', hInF, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hValEq]
        have h3u : 3 * u < 3 * n := by omega
        have hsV : s.val < 3 * n := by omega
        have hd1 : (3 * u) / 3 = u := by omega
        have hm1 : (3 * u) % 3 = 0 := by omega
        have hd2 : s.val / 3 = u := by omega
        have hm2 : s.val % 3 = 1 := by omega
        rw [reducedValFormula_of_lt_lt h3u hsV]
        simp only [hd1, hm1, hd2, hm2, ↓reduceIte]; omega
      · rw [hBudEq, hBudEq]
        have h3u : 3 * u < 3 * n := by omega
        have hm1 : (3 * u) % 3 = 0 := by omega
        rw [reducedBudgetFormula_of_lt hiV', reducedBudgetFormula_of_lt h3u]
        simp only [hi2, hm1, Nat.reduceEqDiff, ↓reduceIte]; omega

private theorem reduced_complete_bs_edge (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (inI : ℕ → Bool)
    (i : Fin (independentSetToMBSBM x).budgets.length)
    (s : Fin (independentSetToMBSBM x).reserves.length)
    (hiV : ¬i.val < 3 * x.graph.distinctVertices.length) :
    let n := x.graph.distinctVertices.length
    let E := distinctEdges x.graph
    let m := E.length
    let M := (independentSetToMBSBM x).toMarket
    let hBLen := (reduced_lengths hk).2.1
    let hRLen := (reduced_lengths hk).2.2.1
    let μ : Fin (independentSetToMBSBM x).budgets.length →
        Option (Fin (independentSetToMBSBM x).reserves.length) := fun k =>
      some ⟨reducedAssignIdx n E inI k.val,
        hRLen.symm ▸ reducedAssignIdx_lt n m E inI (hBLen ▸ k.isLt)⟩
    M.itemVal i (μ i) < M.val i s →
      ∃ i', μ i' = some s ∧ 0 < M.val i' s ∧ M.budget i ≤ M.budget i' := by
  intro n E m M hBLen hRLen μ hpref
  have hBLen' : (independentSetToMBSBM x).budgets.length = 3 * n + 3 * m := hBLen
  have hRLen' : (independentSetToMBSBM x).reserves.length = 3 * n + 3 * m := hRLen
  have hiLt : i.val < 3 * n + 3 * m := hBLen' ▸ i.isLt
  have hsLt : s.val < 3 * n + 3 * m := hRLen' ▸ s.isLt
  have hValEq : ∀ a b, M.val a b = reducedValFormula n m E a.val b.val := reducedMarket_val_eq hk
  have hBudEq : ∀ a, M.budget a = reducedBudgetFormula n a.val := reducedMarket_budget_eq hk
  simp only [μ, AssignmentMarket.itemVal_some] at hpref
  rw [hValEq, hValEq] at hpref
  dsimp only at hpref
  have hiV' : ¬i.val < 3 * n := hiV
  let r := (i.val - 3 * n) / 3
  have hrLt : r < m := by omega
  have hm : (i.val - 3 * n) % 3 = 0 ∨ (i.val - 3 * n) % 3 = 1 ∨
      (i.val - 3 * n) % 3 = 2 := by omega
  rcases hm with hi0 | hi1 | hi2
  · -- `i = β_r`
    by_cases hIn : inI (E.getD r (0, 0)).1 = true
    · have hμr : reducedAssignIdx n E inI i.val = 3 * n + 3 * r + 1 := by
        unfold reducedAssignIdx
        simp only [hiV', hi0, ↓reduceIte]; dsimp only [r] at hIn; rw [hIn]; rfl
      rw [hμr] at hpref
      have hge1 : ¬(3 * n + 3 * r + 1 < 3 * n) := by omega
      have hd : (3 * n + 3 * r + 1 - 3 * n) / 3 = (i.val - 3 * n) / 3 := by omega
      have hm' : (3 * n + 3 * r + 1 - 3 * n) % 3 = 1 := by omega
      rw [reducedValFormula_of_ge_ge hiV' hge1, reducedValFormula_of_ge hiV'] at hpref
      simp only [hd, hi0, hm', ↓reduceIte] at hpref
      by_cases hsV : s.val < 3 * n
      · simp only [hsV, ↓reduceIte] at hpref; omega
      · simp only [hsV, ↓reduceIte] at hpref
        by_cases hr' : (s.val - 3 * n) / 3 = (i.val - 3 * n) / 3
        · simp only [hr', ↓reduceIte] at hpref
          have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
              (s.val - 3 * n) % 3 = 2 := by omega
          rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
        · simp only [hr', ↓reduceIte] at hpref; omega
    · have hInF : inI (E.getD r (0, 0)).1 = false := Bool.eq_false_iff.mpr hIn
      have hμr : reducedAssignIdx n E inI i.val = 3 * n + 3 * r + 2 := by
        unfold reducedAssignIdx
        simp only [hiV', hi0, ↓reduceIte]; dsimp only [r] at hInF; rw [hInF]; rfl
      rw [hμr] at hpref
      have hs_eq : s.val = 3 * n + 3 * r + 1 := by
        have hge1 : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
        have hd : (3 * n + 3 * r + 2 - 3 * n) / 3 = (i.val - 3 * n) / 3 := by omega
        have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
        rw [reducedValFormula_of_ge_ge hiV' hge1, reducedValFormula_of_ge hiV'] at hpref
        simp only [hd, hi0, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
        by_cases hsV : s.val < 3 * n
        · simp only [hsV, ↓reduceIte] at hpref; omega
        · simp only [hsV, ↓reduceIte] at hpref
          by_cases hr' : (s.val - 3 * n) / 3 = (i.val - 3 * n) / 3
          · simp only [hr', ↓reduceIte] at hpref
            have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
                (s.val - 3 * n) % 3 = 2 := by omega
            rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
          · simp only [hr', ↓reduceIte] at hpref; omega
      refine ⟨⟨3 * n + 3 * r + 2, by omega⟩, ?_, ?_, ?_⟩
      · apply congrArg some; apply Fin.ext; dsimp only
        have hge : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
        have hd : (3 * n + 3 * r + 2 - 3 * n) / 3 = r := by omega
        have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
        unfold reducedAssignIdx
        simp only [hge, hd, hm', hInF, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hValEq]
        have hge : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
        have hsV : ¬(s.val < 3 * n) := by omega
        have hd1 : (3 * n + 3 * r + 2 - 3 * n) / 3 = r := by omega
        have hm1 : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
        have hd2 : (s.val - 3 * n) / 3 = r := by omega
        have hm2 : (s.val - 3 * n) % 3 = 1 := by omega
        rw [reducedValFormula_of_ge_ge hge hsV]
        simp only [hd1, hm1, hd2, hm2, Nat.reduceEqDiff, ↓reduceIte]; omega
      · rw [hBudEq, hBudEq]
        have hge : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
        have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
        rw [reducedBudgetFormula_of_ge hiV', reducedBudgetFormula_of_ge hge]
        simp only [hi0, hm', Nat.reduceEqDiff, ↓reduceIte]; omega
  · -- `i = γ_r`
    by_cases hIn : inI (E.getD r (0, 0)).1 = true
    · have hμr : reducedAssignIdx n E inI i.val = 3 * n + 3 * r + 2 := by
        unfold reducedAssignIdx
        simp only [hiV', hi1, ↓reduceIte]; dsimp only [r] at hIn; rw [hIn]; rfl
      rw [hμr] at hpref
      have hge1 : ¬(3 * n + 3 * r + 2 < 3 * n) := by omega
      have hd : (3 * n + 3 * r + 2 - 3 * n) / 3 = (i.val - 3 * n) / 3 := by omega
      have hm' : (3 * n + 3 * r + 2 - 3 * n) % 3 = 2 := by omega
      rw [reducedValFormula_of_ge_ge hiV' hge1, reducedValFormula_of_ge hiV'] at hpref
      simp only [hd, hi1, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
      by_cases hsV : s.val < 3 * n
      · simp only [hsV, ↓reduceIte] at hpref; omega
      · simp only [hsV, ↓reduceIte] at hpref
        by_cases hr' : (s.val - 3 * n) / 3 = (i.val - 3 * n) / 3
        · simp only [hr', ↓reduceIte] at hpref
          have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
              (s.val - 3 * n) % 3 = 2 := by omega
          rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
        · simp only [hr', ↓reduceIte] at hpref; omega
    · have hInF : inI (E.getD r (0, 0)).1 = false := Bool.eq_false_iff.mpr hIn
      have hμr : reducedAssignIdx n E inI i.val = 3 * n + 3 * r := by
        unfold reducedAssignIdx
        simp only [hiV', hi1, ↓reduceIte]; dsimp only [r] at hInF; rw [hInF]; rfl
      rw [hμr] at hpref
      have hs_eq : s.val = 3 * n + 3 * r + 2 := by
        have hge1 : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hd : (3 * n + 3 * r - 3 * n) / 3 = (i.val - 3 * n) / 3 := by omega
        have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        rw [reducedValFormula_of_ge_ge hiV' hge1, reducedValFormula_of_ge hiV'] at hpref
        simp only [hd, hi1, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
        by_cases hsV : s.val < 3 * n
        · simp only [hsV, ↓reduceIte] at hpref; omega
        · simp only [hsV, ↓reduceIte] at hpref
          by_cases hr' : (s.val - 3 * n) / 3 = (i.val - 3 * n) / 3
          · simp only [hr', ↓reduceIte] at hpref
            have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
                (s.val - 3 * n) % 3 = 2 := by omega
            rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
          · simp only [hr', ↓reduceIte] at hpref; omega
      refine ⟨⟨3 * n + 3 * r, by omega⟩, ?_, ?_, ?_⟩
      · apply congrArg some; apply Fin.ext; dsimp only
        have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hd : (3 * n + 3 * r - 3 * n) / 3 = r := by omega
        have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        unfold reducedAssignIdx
        simp only [hge, hd, hm', hInF, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hValEq]
        have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hsV : ¬(s.val < 3 * n) := by omega
        have hd1 : (3 * n + 3 * r - 3 * n) / 3 = r := by omega
        have hm1 : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        have hd2 : (s.val - 3 * n) / 3 = r := by omega
        have hm2 : (s.val - 3 * n) % 3 = 2 := by omega
        rw [reducedValFormula_of_ge_ge hge hsV]
        simp only [hd1, hm1, hd2, hm2, Nat.reduceEqDiff, ↓reduceIte]; omega
      · rw [hBudEq, hBudEq]
        have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        rw [reducedBudgetFormula_of_ge hiV', reducedBudgetFormula_of_ge hge]
        simp only [hi1, hm', Nat.reduceEqDiff, ↓reduceIte]; omega
  · -- `i = δ_r`
    by_cases hIn : inI (E.getD r (0, 0)).1 = true
    · have hμr : reducedAssignIdx n E inI i.val = 3 * n + 3 * r := by
        unfold reducedAssignIdx
        simp only [hiV', hi2, ↓reduceIte]; dsimp only [r] at hIn; rw [hIn]; rfl
      rw [hμr] at hpref
      have hs_eq : s.val = 3 * n + 3 * r + 1 := by
        have hge1 : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hd : (3 * n + 3 * r - 3 * n) / 3 = (i.val - 3 * n) / 3 := by omega
        have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        rw [reducedValFormula_of_ge_ge hiV' hge1, reducedValFormula_of_ge hiV'] at hpref
        simp only [hd, hi2, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
        by_cases hsV : s.val < 3 * n
        · simp only [hsV, ↓reduceIte] at hpref; omega
        · simp only [hsV, ↓reduceIte] at hpref
          by_cases hr' : (s.val - 3 * n) / 3 = (i.val - 3 * n) / 3
          · simp only [hr', ↓reduceIte] at hpref
            have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
                (s.val - 3 * n) % 3 = 2 := by omega
            rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
          · simp only [hr', ↓reduceIte] at hpref; omega
      refine ⟨⟨3 * n + 3 * r, by omega⟩, ?_, ?_, ?_⟩
      · apply congrArg some; apply Fin.ext; dsimp only
        have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hd : (3 * n + 3 * r - 3 * n) / 3 = r := by omega
        have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        unfold reducedAssignIdx; simp only [hge, hd, hm', hIn, ↓reduceIte]; omega
      · rw [hValEq]
        have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hsV : ¬(s.val < 3 * n) := by omega
        have hd1 : (3 * n + 3 * r - 3 * n) / 3 = r := by omega
        have hm1 : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        have hd2 : (s.val - 3 * n) / 3 = r := by omega
        have hm2 : (s.val - 3 * n) % 3 = 1 := by omega
        rw [reducedValFormula_of_ge_ge hge hsV]
        simp only [hd1, hm1, hd2, hm2, ↓reduceIte]; omega
      · rw [hBudEq, hBudEq]
        have hge : ¬(3 * n + 3 * r < 3 * n) := by omega
        have hm' : (3 * n + 3 * r - 3 * n) % 3 = 0 := by omega
        rw [reducedBudgetFormula_of_ge hiV', reducedBudgetFormula_of_ge hge]
        simp only [hi2, hm', Nat.reduceEqDiff, ↓reduceIte]; omega
    · have hInF : inI (E.getD r (0, 0)).1 = false := Bool.eq_false_iff.mpr hIn
      have hμr : reducedAssignIdx n E inI i.val = 3 * n + 3 * r + 1 := by
        unfold reducedAssignIdx
        simp only [hiV', hi2, ↓reduceIte]; dsimp only [r] at hInF; rw [hInF]; rfl
      rw [hμr] at hpref
      have hge1 : ¬(3 * n + 3 * r + 1 < 3 * n) := by omega
      have hd : (3 * n + 3 * r + 1 - 3 * n) / 3 = (i.val - 3 * n) / 3 := by omega
      have hm' : (3 * n + 3 * r + 1 - 3 * n) % 3 = 1 := by omega
      rw [reducedValFormula_of_ge_ge hiV' hge1, reducedValFormula_of_ge hiV'] at hpref
      simp only [hd, hi2, hm', Nat.reduceEqDiff, ↓reduceIte] at hpref
      by_cases hsV : s.val < 3 * n
      · simp only [hsV, ↓reduceIte] at hpref; omega
      · simp only [hsV, ↓reduceIte] at hpref
        by_cases hr' : (s.val - 3 * n) / 3 = (i.val - 3 * n) / 3
        · simp only [hr', ↓reduceIte] at hpref
          have hsm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
              (s.val - 3 * n) % 3 = 2 := by omega
          rcases hsm with a | a | a <;>
              simp only [a, Nat.reduceEqDiff, ↓reduceIte] at hpref <;> omega
        · simp only [hr', ↓reduceIte] at hpref; omega

private theorem reduced_complete (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (hxIS : x ∈ IndependentSet) : independentSetToMBSBM x ∈ MBSBM := by
  let V := x.graph.distinctVertices
  let n := V.length
  let E := distinctEdges x.graph
  let m := E.length
  let inst := independentSetToMBSBM x
  let M := inst.toMarket
  let bv := 100 * (m + 10)
  let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
  obtain ⟨hwf, hBLen, hRLen, _⟩ := reduced_lengths hk
  have hBLen' : inst.budgets.length = 3 * n + 3 * m := hBLen
  obtain ⟨hMres, hMbud, hMdiv, hMdist⟩ := reducedMarket_rigid_hyps hk
  have hValEq : ∀ i j, M.val i j = reducedValFormula n m E i.val j.val := reducedMarket_val_eq hk
  have hTarget : inst.target = n * (3 * bv + 10 * m + 50) + 10 * x.m + m * (3 * bigM + 50) :=
    reduced_target_eq hk
  rw [mem_IndependentSet_iff] at hxIS
  rcases hxIS with ⟨S, hSV, hSIndep, hSCard⟩
  let I_idx : Finset (Fin n) := Finset.univ.filter fun u => (x.graph.vertexEquiv u : ℕ) ∈ S
  have hICard : I_idx.card = x.m := by
    have hbij : I_idx.image (fun u => (x.graph.vertexEquiv u : ℕ)) = S := by
      ext v
      simp only [Finset.mem_image, I_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hv
        refine ⟨x.graph.vertexEquiv.symm ⟨v, hSV v hv⟩, ?_, ?_⟩
        · simpa using hv
        · simp
    rw [← hSCard, ← hbij, Finset.card_image_of_injective]
    intro u₁ u₂ heq
    exact x.graph.vertexEquiv.injective (Subtype.ext heq)
  let inI : ℕ → Bool := fun u => if h : u < n then decide (⟨u, h⟩ ∈ I_idx) else false
  have hIndepBool : ∀ r < m,
      let e := E.getD r (0, 0)
      ¬(inI e.1 = true ∧ inI e.2 = true) := by
    intro r hr e ⟨h1, h2⟩
    have hprop := getD_distinctEdges_prop x.graph hr
    have h1Lt : e.1 < n := hprop.1.trans hprop.2.1
    have h2Lt : e.2 < n := hprop.2.1
    have hu1 : ⟨e.1, h1Lt⟩ ∈ I_idx := by
      simpa only [inI, h1Lt, ↓reduceDIte, decide_eq_true_eq] using h1
    have hu2 : ⟨e.2, h2Lt⟩ ∈ I_idx := by
      simpa only [inI, h2Lt, ↓reduceDIte, decide_eq_true_eq] using h2
    have hv1 : (x.graph.vertexEquiv ⟨e.1, h1Lt⟩ : ℕ) ∈ S := (Finset.mem_filter.mp hu1).2
    have hv2 : (x.graph.vertexEquiv ⟨e.2, h2Lt⟩ : ℕ) ∈ S := (Finset.mem_filter.mp hu2).2
    have hadj : x.graph.toSimpleGraph.Adj (x.graph.vertexEquiv ⟨e.1, h1Lt⟩ : ℕ)
        (x.graph.vertexEquiv ⟨e.2, h2Lt⟩ : ℕ) := by
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
      exact hprop.2.2
    exact hSIndep hv1 hv2 hadj.ne hadj
  let μ : Fin inst.budgets.length → Option (Fin inst.reserves.length) := fun i =>
    some ⟨reducedAssignIdx n E inI i.val,
      hRLen.symm ▸ reducedAssignIdx_lt n m E inI (hBLen ▸ i.isLt)⟩
  have hAssign : AssignmentMarket.IsAssignment μ := by
    intro i₁ i₂ s h1 h2
    exact Fin.ext (reducedAssignIdx_inj n E inI
      (congrArg Fin.val (Option.some.inj (h1.trans h2.symm))))
  have hBS : M.IsBudgetStable μ := by
    refine ⟨hAssign, fun i s hpref => ?_⟩
    by_cases hiV : i.val < 3 * x.graph.distinctVertices.length
    · exact reduced_complete_bs_vertex x hk inI hIndepBool i s hiV hpref
    · exact reduced_complete_bs_edge x hk inI i s hiV hpref
  obtain ⟨p, hcore⟩ :=
    (AssignmentMarket.exists_corePrice_iff_isBudgetStable M hMres hMbud hMdiv hMdist μ).mpr hBS
  have hSW_eq : M.socialWelfare μ = ∑ i : Fin inst.budgets.length, (M.itemVal i (μ i) : ℤ) :=
    M.socialWelfare_eq_sum_val hMres μ
  refine ⟨hwf, μ, p, hcore, ?_⟩
  rw [hSW_eq, sum_fin_three_blocks hBLen']
  have hVTerm : ∀ u : Fin n,
      (M.itemVal ⟨3 * u.val, by omega⟩ (μ ⟨3 * u.val, by omega⟩) : ℤ) +
      (M.itemVal ⟨3 * u.val + 1, by omega⟩ (μ ⟨3 * u.val + 1, by omega⟩) : ℤ) +
      (M.itemVal ⟨3 * u.val + 2, by omega⟩ (μ ⟨3 * u.val + 2, by omega⟩) : ℤ) =
      (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + if u ∈ I_idx then 10 else 0 := by
    intro u
    simp only [μ, AssignmentMarket.itemVal_some]
    rw [hValEq, hValEq, hValEq]
    dsimp only
    have ⟨ha, hb, hc⟩ : 3 * u.val < 3 * n ∧ 3 * u.val + 1 < 3 * n ∧ 3 * u.val + 2 < 3 * n := by
      omega
    have ⟨hd0, hd1, hd2⟩ : (3 * u.val) / 3 = u.val ∧ (3 * u.val + 1) / 3 = u.val ∧
        (3 * u.val + 2) / 3 = u.val := by omega
    have ⟨hm0, hm1, hm2⟩ : (3 * u.val) % 3 = 0 ∧ (3 * u.val + 1) % 3 = 1 ∧
        (3 * u.val + 2) % 3 = 2 := by omega
    by_cases hu : u ∈ I_idx
    · have hIn : inI u.val = true := by simp [inI, u.isLt, hu]
      have h0 : reducedAssignIdx n E inI (3 * u.val) = 3 * u.val + 2 := by
        unfold reducedAssignIdx; simp only [ha, hd0, hm0, hIn, ↓reduceIte]
      have h1 : reducedAssignIdx n E inI (3 * u.val + 1) = 3 * u.val := by
        unfold reducedAssignIdx; simp only [hb, hd1, hm1, hIn, ↓reduceIte]
      have h2 : reducedAssignIdx n E inI (3 * u.val + 2) = 3 * u.val + 1 := by
        unfold reducedAssignIdx; simp only [hc, hd2, hm2, hIn, ↓reduceIte]
      rw [h0, h1, h2, reducedValFormula_of_lt_lt ha hc, reducedValFormula_of_lt_lt hb ha,
        reducedValFormula_of_lt_lt hc hb]
      simp only [hd0, hd1, hd2, hm0, hm1, hm2, hu, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; dsimp [bv]; ring
    · have hIn : inI u.val = false := by simp [inI, u.isLt, hu]
      have h0 : reducedAssignIdx n E inI (3 * u.val) = 3 * u.val + 1 := by
        unfold reducedAssignIdx; simp only [ha, hd0, hm0, hIn, Bool.false_eq_true, ↓reduceIte]
      have h1 : reducedAssignIdx n E inI (3 * u.val + 1) = 3 * u.val + 2 := by
        unfold reducedAssignIdx; simp only [hb, hd1, hm1, hIn, Bool.false_eq_true, ↓reduceIte]
      have h2 : reducedAssignIdx n E inI (3 * u.val + 2) = 3 * u.val := by
        unfold reducedAssignIdx; simp only [hc, hd2, hm2, hIn, Bool.false_eq_true, ↓reduceIte]
      rw [h0, h1, h2, reducedValFormula_of_lt_lt ha hb, reducedValFormula_of_lt_lt hb hc,
        reducedValFormula_of_lt_lt hc ha]
      simp only [hd0, hd1, hd2, hm0, hm1, hm2, hu, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; dsimp [bv]; ring
  have hETerm : ∀ r : Fin m,
      (M.itemVal ⟨3 * n + 3 * r.val, by omega⟩ (μ ⟨3 * n + 3 * r.val, by omega⟩) : ℤ) +
      (M.itemVal ⟨3 * n + 3 * r.val + 1, by omega⟩
        (μ ⟨3 * n + 3 * r.val + 1, by omega⟩) : ℤ) +
      (M.itemVal ⟨3 * n + 3 * r.val + 2, by omega⟩
        (μ ⟨3 * n + 3 * r.val + 2, by omega⟩) : ℤ) =
      3 * (bigM : ℤ) + 50 := by
    intro r
    simp only [μ, AssignmentMarket.itemVal_some]
    rw [hValEq, hValEq, hValEq]
    dsimp only
    have ⟨ha, hb, hc⟩ : ¬(3 * n + 3 * r.val < 3 * n) ∧ ¬(3 * n + 3 * r.val + 1 < 3 * n) ∧
        ¬(3 * n + 3 * r.val + 2 < 3 * n) := by omega
    have ⟨hd0, hd1, hd2⟩ : (3 * n + 3 * r.val - 3 * n) / 3 = r.val ∧
        (3 * n + 3 * r.val + 1 - 3 * n) / 3 = r.val ∧
        (3 * n + 3 * r.val + 2 - 3 * n) / 3 = r.val := by omega
    have ⟨hm0, hm1, hm2⟩ : (3 * n + 3 * r.val - 3 * n) % 3 = 0 ∧
        (3 * n + 3 * r.val + 1 - 3 * n) % 3 = 1 ∧
        (3 * n + 3 * r.val + 2 - 3 * n) % 3 = 2 := by omega
    by_cases hIn : inI (E.getD r.val (0, 0)).1 = true
    · have h0 : reducedAssignIdx n E inI (3 * n + 3 * r.val) = 3 * n + 3 * r.val + 1 := by
        unfold reducedAssignIdx; simp only [ha, hd0, hm0, hIn, ↓reduceIte]
      have h1 : reducedAssignIdx n E inI (3 * n + 3 * r.val + 1) = 3 * n + 3 * r.val + 2 := by
        unfold reducedAssignIdx; simp only [hb, hd1, hm1, hIn, ↓reduceIte]
      have h2 : reducedAssignIdx n E inI (3 * n + 3 * r.val + 2) = 3 * n + 3 * r.val := by
        unfold reducedAssignIdx; simp only [hc, hd2, hm2, hIn, ↓reduceIte]
      rw [h0, h1, h2, reducedValFormula_of_ge_ge ha hb, reducedValFormula_of_ge_ge hb hc,
        reducedValFormula_of_ge_ge hc ha]
      simp only [hd0, hd1, hd2, hm0, hm1, hm2, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; dsimp [bigM, bv]; ring
    · have hInF : inI (E.getD r.val (0, 0)).1 = false := Bool.eq_false_iff.mpr hIn
      have h0 : reducedAssignIdx n E inI (3 * n + 3 * r.val) = 3 * n + 3 * r.val + 2 := by
        unfold reducedAssignIdx; simp only [ha, hd0, hm0, hInF, Bool.false_eq_true, ↓reduceIte]
      have h1 : reducedAssignIdx n E inI (3 * n + 3 * r.val + 1) = 3 * n + 3 * r.val := by
        unfold reducedAssignIdx; simp only [hb, hd1, hm1, hInF, Bool.false_eq_true, ↓reduceIte]
      have h2 : reducedAssignIdx n E inI (3 * n + 3 * r.val + 2) = 3 * n + 3 * r.val + 1 := by
        unfold reducedAssignIdx; simp only [hc, hd2, hm2, hInF, Bool.false_eq_true, ↓reduceIte]
      rw [h0, h1, h2, reducedValFormula_of_ge_ge ha hc, reducedValFormula_of_ge_ge hb ha,
        reducedValFormula_of_ge_ge hc hb]
      simp only [hd0, hd1, hd2, hm0, hm1, hm2, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; dsimp [bigM, bv]; ring
  have hSumV :
      ∑ u : Fin n,
        ((M.itemVal ⟨3 * u.val, by omega⟩ (μ ⟨3 * u.val, by omega⟩) : ℤ) +
         (M.itemVal ⟨3 * u.val + 1, by omega⟩ (μ ⟨3 * u.val + 1, by omega⟩) : ℤ) +
         (M.itemVal ⟨3 * u.val + 2, by omega⟩ (μ ⟨3 * u.val + 2, by omega⟩) : ℤ)) =
      (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (x.m : ℤ) := by
    calc _ = ∑ u : Fin n, ((3 * (bv : ℤ) + 10 * (m : ℤ) + 50) +
          if u ∈ I_idx then 10 else 0) := Finset.sum_congr rfl fun u _ => hVTerm u
      _ = (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (I_idx.card : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_filter]
          simp [mul_comm]
      _ = (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (x.m : ℤ) := by rw [hICard]
  have hSumE :
      ∑ r : Fin m,
        ((M.itemVal ⟨3 * n + 3 * r.val, by omega⟩
            (μ ⟨3 * n + 3 * r.val, by omega⟩) : ℤ) +
         (M.itemVal ⟨3 * n + 3 * r.val + 1, by omega⟩
            (μ ⟨3 * n + 3 * r.val + 1, by omega⟩) : ℤ) +
         (M.itemVal ⟨3 * n + 3 * r.val + 2, by omega⟩
            (μ ⟨3 * n + 3 * r.val + 2, by omega⟩) : ℤ)) =
      (m : ℤ) * (3 * (bigM : ℤ) + 50) := by
    calc _ = ∑ _r : Fin m, (3 * (bigM : ℤ) + 50) := Finset.sum_congr rfl fun r _ => hETerm r
      _ = (m : ℤ) * (3 * (bigM : ℤ) + 50) := by simp
  rw [hSumV, hSumE, hTarget]
  push_cast; linarith only

/-! ### Section 3: Theorem 3 (`thm:mbsbm-compl`) and Concrete Witnesses -/

/-- **Correctness of the rigid-budget reduction**: `x` has an independent set of size `x.m` if and
only if `independentSetToMBSBM x ∈ MBSBM`. -/
theorem independentSetToMBSBM_mem_iff (x : IndependentSetInstance) :
    independentSetToMBSBM x ∈ MBSBM ↔ x ∈ IndependentSet := by
  by_cases hk : x.m ≤ x.graph.distinctVertices.length
  · exact ⟨reduced_sound x hk, reduced_complete x hk⟩
  · rw [reduced_of_gt hk]
    constructor
    · rintro ⟨_, μ, _, _, hwelf⟩
      rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve] at hwelf
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, sub_self,
        Nat.cast_one] at hwelf
      omega
    · intro hxIS
      have hle : x.m ≤ x.graph.distinctVertices.length := by
        have h1 := Graph.le_card_of_mem_IndependentSet hxIS
        rwa [← Graph.length_distinctVertices x.graph] at h1
      exact absurd hle hk

/-- Every instance produced by `independentSetToMBSBM` is balanced with zero reserves. -/
theorem independentSetToMBSBM_mem_zeroReserve_iff (x : IndependentSetInstance) :
    independentSetToMBSBM x ∈ MBSBMZeroReserve ↔ x ∈ IndependentSet := by
  rw [← independentSetToMBSBM_mem_iff x]
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, ?_⟩
    · by_cases hk : x.m ≤ x.graph.distinctVertices.length
      · obtain ⟨_, hB, hR, _⟩ := reduced_lengths hk; exact hR.trans hB.symm
      · rw [reduced_of_gt hk]
    · by_cases hk : x.m ≤ x.graph.distinctVertices.length
      · obtain ⟨_, _, _, hZR⟩ := reduced_lengths hk; exact hZR
      · rw [reduced_of_gt hk]; simp

/-- `IndependentSet` reduces in polynomial time to `MBSBM`. -/
theorem polyTimeReducible_IndependentSet_MBSBM :
    PolyTimeReducible encIndependentSetInstance encMBSBM IndependentSet MBSBM :=
  ⟨independentSetToMBSBM, computableInPolyTime_independentSetToMBSBM,
    fun x => (independentSetToMBSBM_mem_iff x).symm⟩

/-- `IndependentSet` reduces in polynomial time to balanced zero-reserve `MBSBMZeroReserve`. -/
theorem polyTimeReducible_IndependentSet_MBSBMZeroReserve :
    PolyTimeReducible encIndependentSetInstance encMBSBM IndependentSet MBSBMZeroReserve :=
  ⟨independentSetToMBSBM, computableInPolyTime_independentSetToMBSBM,
    fun x => (independentSetToMBSBM_mem_zeroReserve_iff x).symm⟩

/-- `MBSBM` is `NP`-hard. -/
theorem mbsbm_npHard : NPHard encMBSBM MBSBM :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_MBSBM

/-- `MBSBMZeroReserve` is `NP`-hard. -/
theorem mbsbmZeroReserve_npHard : NPHard encMBSBM MBSBMZeroReserve :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_MBSBMZeroReserve

/-- **Theorem 3 (`thm:mbsbm-compl`, `main.tex:897`)**: **MBSBM** is **NP-complete** under the
binary-framed encoding `encMBSBM` (`Cslib.Complexity.NPComplete`), proved unconditionally under
standard Lean axioms. -/
theorem mbsbm_npComplete : NPComplete encMBSBM MBSBM :=
  ⟨mbsbm_mem_NP, mbsbm_npHard⟩

/-- **Theorem 3, zero-reserve balanced form (`main.tex:767, 773, 897`)**: balanced zero-reserve
**MBSBM** (`|B| = |S|`, `r_j = 0`) is **NP-complete**. -/
theorem mbsbmZeroReserve_npComplete : NPComplete encMBSBM MBSBMZeroReserve :=
  ⟨mbsbmZeroReserve_mem_NP, mbsbmZeroReserve_npHard⟩

/-- Non-degenerate concrete YES-instance of `MBSBMZeroReserve` (and `MBSBM`): 2 buyers, 2 items,
positive binding budgets, target welfare 16. -/
theorem mbsbm_yes_witness :
    (⟨[[10, 4], [4, 10]], [5, 5], [0, 0], 16⟩ : MBSBMInstance) ∈ MBSBMZeroReserve := by
  let x : MBSBMInstance := ⟨[[10, 4], [4, 10]], [5, 5], [0, 0], 16⟩
  have hwf : x.IsWellFormed := by
    refine ⟨?_, rfl, ?_⟩
    · intro b hb; simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
    · intro row hrow; simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl <;> rfl
  let μ : Fin 2 → Option (Fin 2) := fun i => some i
  let p : Option (Fin 2) → ℝ := fun j => match j with | none => 0 | some _ => 5
  have hBud : ∀ i : Fin 2, p (μ i) ≤ (x.toMarket.budget i : ℝ) := fun i => by
    rw [toMarket_budget_eq hwf]
    fin_cases i <;> norm_num [μ, p, x]
  refine ⟨⟨hwf, μ, p, ⟨⟨?_, ?_, hBud, ?_⟩, ?_⟩, ?_⟩, rfl, ?_⟩
  · intro i₁ i₂ s h1 h2; exact Option.some.inj (h1.trans h2.symm)
  · refine ⟨rfl, fun s => ?_⟩
    rw [toMarket_reserve_eq]
    fin_cases s <;> norm_num [p, x]
  · intro s hun; exact absurd rfl (hun s)
  · intro i j ⟨hutil, hlt⟩
    rw [x.toMarket.utility_lt_utility_iff_of_le (hBud i) (le_of_lt hlt)] at hutil
    cases j with
    | none =>
      dsimp only [μ] at hutil
      rw [AssignmentMarket.itemVal_some, AssignmentMarket.itemVal_none, toMarket_val_eq] at hutil
      fin_cases i <;> norm_num [p, x] at hutil
    | some s =>
      rw [toMarket_budget_eq hwf] at hlt
      fin_cases i <;> fin_cases s <;> norm_num [p, x] at hlt
  · rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve]
    change (16 : ℤ) ≤ ∑ i : Fin 2, _ - ∑ i : Fin 2, _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [μ, AssignmentMarket.itemVal_some, AssignmentMarket.itemReserve_some,
      toMarket_val_eq, toMarket_reserve_eq]
    norm_num
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl

/-- Non-degenerate concrete NO-instance of `MBSBM`: 2 buyers, 2 items, valuations at most 10 each,
unreachable target welfare 25. -/
theorem mbsbm_no_witness :
    (⟨[[10, 4], [4, 10]], [5, 5], [0, 0], 25⟩ : MBSBMInstance) ∉ MBSBM := by
  let x : MBSBMInstance := ⟨[[10, 4], [4, 10]], [5, 5], [0, 0], 25⟩
  rintro ⟨_, μ, _, _, hwelf⟩
  have hle : ∀ i : Fin 2,
      (x.toMarket.itemVal i (μ i) : ℤ) - (x.toMarket.itemReserve (μ i) : ℤ) ≤ 10 := by
    intro i
    cases μ i with
    | none => simp
    | some s =>
      rw [AssignmentMarket.itemVal_some, AssignmentMarket.itemReserve_some,
        toMarket_val_eq, toMarket_reserve_eq]
      fin_cases i <;> fin_cases s <;> norm_num [x]
  change (25 : ℤ) ≤ x.toMarket.socialWelfare μ at hwelf
  rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve,
    ← Finset.sum_sub_distrib] at hwelf
  change (25 : ℤ) ≤ ∑ i : Fin 2, _ at hwelf
  rw [Fin.sum_univ_two] at hwelf
  have h0 := hle 0
  have h1 := hle 1
  omega

end Papers.arxiv_2205_06132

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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Soundness of the Rigid-Budget Reduction (`MBSBM → IndependentSet`)

This module proves soundness of the polynomial-time reduction `independentSetToMBSBM` from
`Cslib.Complexity.IndependentSet` to `MBSBM`: any core-stable outcome achieving the target social
welfare yields an independent set of size at least `x.m`.

## Main results

* `Papers.arxiv_2205_06132.reduced_sound`: soundness direction (`MBSBM → IndependentSet`).
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators
open Cslib.Complexity

/-! ### Section 1: Soundness of `independentSetToMBSBM` (`MBSBM → IndependentSet`) -/

private theorem reduced_sound_edgeBound (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (μ : Fin (independentSetToMBSBM x).budgets.length →
      Option (Fin (independentSetToMBSBM x).reserves.length))
    (hAssign : AssignmentMarket.IsAssignment μ)
    (r : Fin (distinctEdges x.graph).length) :
    let n := x.graph.distinctVertices.length
    let m := (distinctEdges x.graph).length
    let bv := 100 * (m + 10)
    let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
    let M := (independentSetToMBSBM x).toMarket
    let hBLen := (reduced_lengths hk).2.1
    let hRLen := (reduced_lengths hk).2.2.1
    let mkB : (k : ℕ) → k < 3 * n + 3 * m → Fin (independentSetToMBSBM x).budgets.length :=
      fun k h => ⟨k, hBLen.symm ▸ h⟩
    let mkS : (k : ℕ) → k < 3 * n + 3 * m → Fin (independentSetToMBSBM x).reserves.length :=
      fun k h => ⟨k, hRLen.symm ▸ h⟩
    let b0 := mkB (3 * n + 3 * r.val) (by omega)
    let b1 := mkB (3 * n + 3 * r.val + 1) (by omega)
    let b2 := mkB (3 * n + 3 * r.val + 2) (by omega)
    let s0 := mkS (3 * n + 3 * r.val) (by omega)
    let s1 := mkS (3 * n + 3 * r.val + 1) (by omega)
    let s2 := mkS (3 * n + 3 * r.val + 2) (by omega)
    let wE := M.itemVal b0 (μ b0) + M.itemVal b1 (μ b1) + M.itemVal b2 (μ b2)
    wE ≤ 3 * bigM + 50 ∧
      (wE ≤ 2 * bigM + 50 ∨
        (μ b0 = some s1 ∧ μ b1 = some s2 ∧ μ b2 = some s0) ∨
        (μ b0 = some s2 ∧ μ b1 = some s0 ∧ μ b2 = some s1)) := by
  intro n m bv bigM M hBLen hRLen mkB mkS b0 b1 b2 s0 s1 s2 wE
  let E := distinctEdges x.graph
  have hValEq : ∀ i j, M.val i j = reducedValFormula n m E i.val j.val := reducedMarket_val_eq hk
  have hVal0 : ∀ s : Fin (independentSetToMBSBM x).reserves.length,
      M.val b0 s = if s = s1 then bigM + 20 else if s = s2 then bigM + 10 else 0 := by
    intro s
    have h1 : ¬(b0.val < 3 * n) := by dsimp [b0, mkB]; omega
    have hdiv : (b0.val - 3 * n) / 3 = r.val := by dsimp [b0, mkB]; omega
    have hmod : (b0.val - 3 * n) % 3 = 0 := by dsimp [b0, mkB]; omega
    rw [hValEq b0 s, reducedValFormula_of_ge h1]
    simp only [hdiv, hmod]
    by_cases hs : s.val < 3 * n
    · have hne1 : s ≠ s1 := fun h => by subst h; dsimp [s1, mkS] at hs; omega
      have hne2 : s ≠ s2 := fun h => by subst h; dsimp [s2, mkS] at hs; omega
      simp [hs, hne1, hne2]
    · simp only [hs, ↓reduceIte]
      by_cases h1e : s = s1
      · subst h1e
        have hd : (s1.val - 3 * n) / 3 = r.val := by dsimp [s1, mkS]; omega
        have hm : (s1.val - 3 * n) % 3 = 1 := by dsimp [s1, mkS]; omega
        simp [hd, hm, bigM, bv]
      · by_cases h2e : s = s2
        · subst h2e
          have hd : (s2.val - 3 * n) / 3 = r.val := by dsimp [s2, mkS]; omega
          have hm : (s2.val - 3 * n) % 3 = 2 := by dsimp [s2, mkS]; omega
          simp [h1e, hd, hm, bigM, bv]
        · simp only [h1e, h2e, ↓reduceIte]
          by_cases hr' : (s.val - 3 * n) / 3 = r.val
          · simp only [hr', ↓reduceIte]
            have hm : (s.val - 3 * n) % 3 = 0 := by
              have : s.val ≠ 3 * n + 3 * r.val + 1 := fun h => h1e (Fin.ext h)
              have : s.val ≠ 3 * n + 3 * r.val + 2 := fun h => h2e (Fin.ext h)
              omega
            simp [hm]
          · simp [hr']
  have hVal1 : ∀ s : Fin (independentSetToMBSBM x).reserves.length,
      M.val b1 s = if s = s0 then bigM + 10 else if s = s2 then bigM + 20 else 0 := by
    intro s
    have h1 : ¬(b1.val < 3 * n) := by dsimp [b1, mkB]; omega
    have hdiv : (b1.val - 3 * n) / 3 = r.val := by dsimp [b1, mkB]; omega
    have hmod : (b1.val - 3 * n) % 3 = 1 := by dsimp [b1, mkB]; omega
    rw [hValEq b1 s, reducedValFormula_of_ge h1]
    simp only [hdiv, hmod]
    by_cases hs : s.val < 3 * n
    · have hne0 : s ≠ s0 := fun h => by subst h; dsimp [s0, mkS] at hs; omega
      have hne2 : s ≠ s2 := fun h => by subst h; dsimp [s2, mkS] at hs; omega
      simp [hs, hne0, hne2]
    · simp only [hs, ↓reduceIte]
      by_cases h0e : s = s0
      · subst h0e
        have hd : (s0.val - 3 * n) / 3 = r.val := by dsimp [s0, mkS]; omega
        have hm : (s0.val - 3 * n) % 3 = 0 := by dsimp [s0, mkS]; omega
        simp [hd, hm, bigM, bv]
      · by_cases h2e : s = s2
        · subst h2e
          have hd : (s2.val - 3 * n) / 3 = r.val := by dsimp [s2, mkS]; omega
          have hm : (s2.val - 3 * n) % 3 = 2 := by dsimp [s2, mkS]; omega
          simp [h0e, hd, hm, bigM, bv]
        · simp only [h0e, h2e, ↓reduceIte]
          by_cases hr' : (s.val - 3 * n) / 3 = r.val
          · simp only [hr', ↓reduceIte]
            have hm : (s.val - 3 * n) % 3 = 1 := by
              have : s.val ≠ 3 * n + 3 * r.val := fun h => h0e (Fin.ext h)
              have : s.val ≠ 3 * n + 3 * r.val + 2 := fun h => h2e (Fin.ext h)
              omega
            simp [hm]
          · simp [hr']
  have hVal2 : ∀ s : Fin (independentSetToMBSBM x).reserves.length,
      M.val b2 s = if s = s0 then bigM + 10 else if s = s1 then bigM + 30 else 0 := by
    intro s
    have h1 : ¬(b2.val < 3 * n) := by dsimp [b2, mkB]; omega
    have hdiv : (b2.val - 3 * n) / 3 = r.val := by dsimp [b2, mkB]; omega
    have hmod : (b2.val - 3 * n) % 3 = 2 := by dsimp [b2, mkB]; omega
    rw [hValEq b2 s, reducedValFormula_of_ge h1]
    simp only [hdiv, hmod]
    by_cases hs : s.val < 3 * n
    · have hne0 : s ≠ s0 := fun h => by subst h; dsimp [s0, mkS] at hs; omega
      have hne1 : s ≠ s1 := fun h => by subst h; dsimp [s1, mkS] at hs; omega
      simp [hs, hne0, hne1]
    · simp only [hs, ↓reduceIte]
      by_cases h0e : s = s0
      · subst h0e
        have hd : (s0.val - 3 * n) / 3 = r.val := by dsimp [s0, mkS]; omega
        have hm : (s0.val - 3 * n) % 3 = 0 := by dsimp [s0, mkS]; omega
        simp [hd, hm, bigM, bv]
      · by_cases h1e : s = s1
        · subst h1e
          have hd : (s1.val - 3 * n) / 3 = r.val := by dsimp [s1, mkS]; omega
          have hm : (s1.val - 3 * n) % 3 = 1 := by dsimp [s1, mkS]; omega
          simp [h0e, hd, hm, bigM, bv]
        · simp only [h0e, h1e, ↓reduceIte]
          by_cases hr' : (s.val - 3 * n) / 3 = r.val
          · simp only [hr', ↓reduceIte]
            have hm : (s.val - 3 * n) % 3 = 2 := by
              have : s.val ≠ 3 * n + 3 * r.val := fun h => h0e (Fin.ext h)
              have : s.val ≠ 3 * n + 3 * r.val + 1 := fun h => h1e (Fin.ext h)
              omega
            simp [hm]
          · simp [hr']
  have hLe0 : M.itemVal b0 (μ b0) ≤ bigM + 20 := by
    cases μ b0 with
    | none => simp
    | some s => simp only [AssignmentMarket.itemVal_some, hVal0 s]; split_ifs <;> omega
  have hLe1 : M.itemVal b1 (μ b1) ≤ bigM + 20 := by
    cases μ b1 with
    | none => simp
    | some s => simp only [AssignmentMarket.itemVal_some, hVal1 s]; split_ifs <;> omega
  have hLe2 : M.itemVal b2 (μ b2) ≤ bigM + 30 := by
    cases μ b2 with
    | none => simp
    | some s => simp only [AssignmentMarket.itemVal_some, hVal2 s]; split_ifs <;> omega
  have hC0 : (μ b0 = some s1) ∨ (μ b0 = some s2) ∨ M.itemVal b0 (μ b0) = 0 := by
    cases h : μ b0 with
    | none => exact Or.inr (Or.inr rfl)
    | some s =>
      by_cases h1 : s = s1
      · exact Or.inl (by rw [h1])
      · by_cases h2 : s = s2
        · exact Or.inr (Or.inl (by rw [h2]))
        · exact Or.inr (Or.inr (by simp [AssignmentMarket.itemVal_some, hVal0 s, h1, h2]))
  have hC1 : (μ b1 = some s0) ∨ (μ b1 = some s2) ∨ M.itemVal b1 (μ b1) = 0 := by
    cases h : μ b1 with
    | none => exact Or.inr (Or.inr rfl)
    | some s =>
      by_cases h0 : s = s0
      · exact Or.inl (by rw [h0])
      · by_cases h2 : s = s2
        · exact Or.inr (Or.inl (by rw [h2]))
        · exact Or.inr (Or.inr (by simp [AssignmentMarket.itemVal_some, hVal1 s, h0, h2]))
  have hC2 : (μ b2 = some s0) ∨ (μ b2 = some s1) ∨ M.itemVal b2 (μ b2) = 0 := by
    cases h : μ b2 with
    | none => exact Or.inr (Or.inr rfl)
    | some s =>
      by_cases h0 : s = s0
      · exact Or.inl (by rw [h0])
      · by_cases h1 : s = s1
        · exact Or.inr (Or.inl (by rw [h1]))
        · exact Or.inr (Or.inr (by simp [AssignmentMarket.itemVal_some, hVal2 s, h0, h1]))
  have hne01 : b0 ≠ b1 := fun h => by
    have := congrArg Fin.val h; dsimp [b0, b1, mkB] at this; omega
  have hne02 : b0 ≠ b2 := fun h => by
    have := congrArg Fin.val h; dsimp [b0, b2, mkB] at this; omega
  have hne12 : b1 ≠ b2 := fun h => by
    have := congrArg Fin.val h; dsimp [b1, b2, mkB] at this; omega
  dsimp only [wE]
  rcases hC0 with hb0 | hb0 | hb0
  · rcases hC1 with hb1 | hb1 | hb1
    · rcases hC2 with hb2 | hb2 | hb2
      · exact absurd (hAssign b1 b2 s0 hb1 hb2) hne12
      · exact absurd (hAssign b0 b2 s1 hb0 hb2) hne02
      · exact ⟨by linarith only [hLe0, hLe1, hb2], Or.inl (by linarith only [hLe0, hLe1, hb2])⟩
    · rcases hC2 with hb2 | hb2 | hb2
      · have hv0 : M.itemVal b0 (μ b0) = bigM + 20 := by
          rw [hb0, AssignmentMarket.itemVal_some, hVal0]; simp
        have hv1 : M.itemVal b1 (μ b1) = bigM + 20 := by
          rw [hb1, AssignmentMarket.itemVal_some, hVal1]
          have : s2 ≠ s0 := fun h => by
            have := congrArg Fin.val h; dsimp [s0, s2, mkS] at this; omega
          simp [this]
        have hv2 : M.itemVal b2 (μ b2) = bigM + 10 := by
          rw [hb2, AssignmentMarket.itemVal_some, hVal2]; simp
        exact ⟨by linarith only [hv0, hv1, hv2], Or.inr (Or.inl ⟨hb0, hb1, hb2⟩)⟩
      · exact absurd (hAssign b0 b2 s1 hb0 hb2) hne02
      · exact ⟨by linarith only [hLe0, hLe1, hb2], Or.inl (by linarith only [hLe0, hLe1, hb2])⟩
    · exact ⟨by linarith only [hLe0, hb1, hLe2], Or.inl (by linarith only [hLe0, hb1, hLe2])⟩
  · rcases hC1 with hb1 | hb1 | hb1
    · rcases hC2 with hb2 | hb2 | hb2
      · exact absurd (hAssign b1 b2 s0 hb1 hb2) hne12
      · have hv0 : M.itemVal b0 (μ b0) = bigM + 10 := by
          rw [hb0, AssignmentMarket.itemVal_some, hVal0]
          have : s2 ≠ s1 := fun h => by
            have := congrArg Fin.val h; dsimp [s1, s2, mkS] at this; omega
          simp [this]
        have hv1 : M.itemVal b1 (μ b1) = bigM + 10 := by
          rw [hb1, AssignmentMarket.itemVal_some, hVal1]; simp
        have hv2 : M.itemVal b2 (μ b2) = bigM + 30 := by
          rw [hb2, AssignmentMarket.itemVal_some, hVal2]
          have : s1 ≠ s0 := fun h => by
            have := congrArg Fin.val h; dsimp [s0, s1, mkS] at this; omega
          simp [this]
        exact ⟨by linarith only [hv0, hv1, hv2], Or.inr (Or.inr ⟨hb0, hb1, hb2⟩)⟩
      · exact ⟨by linarith only [hLe0, hLe1, hb2], Or.inl (by linarith only [hLe0, hLe1, hb2])⟩
    · exact absurd (hAssign b0 b1 s2 hb0 hb1) hne01
    · exact ⟨by linarith only [hLe0, hb1, hLe2], Or.inl (by linarith only [hLe0, hb1, hLe2])⟩
  · exact ⟨by linarith only [hb0, hLe1, hLe2], Or.inl (by linarith only [hb0, hLe1, hLe2])⟩

private theorem reduced_sound_vertCoarse (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (μ : Fin (independentSetToMBSBM x).budgets.length →
      Option (Fin (independentSetToMBSBM x).reserves.length))
    (u : Fin x.graph.distinctVertices.length) :
    let n := x.graph.distinctVertices.length
    let m := (distinctEdges x.graph).length
    let bv := 100 * (m + 10)
    let M := (independentSetToMBSBM x).toMarket
    let hBLen := (reduced_lengths hk).2.1
    let mkB : (k : ℕ) → k < 3 * n + 3 * m → Fin (independentSetToMBSBM x).budgets.length :=
      fun k h => ⟨k, hBLen.symm ▸ h⟩
    M.itemVal (mkB (3 * u.val) (by omega)) (μ (mkB (3 * u.val) (by omega))) +
    M.itemVal (mkB (3 * u.val + 1) (by omega)) (μ (mkB (3 * u.val + 1) (by omega))) +
    M.itemVal (mkB (3 * u.val + 2) (by omega)) (μ (mkB (3 * u.val + 2) (by omega))) ≤
      3 * bv + 20 * m + 80 := by
  intro n m bv M hBLen mkB
  let E := distinctEdges x.graph
  have hRLen := (reduced_lengths hk).2.2.1
  have hValEq : ∀ i j, M.val i j = reducedValFormula n m E i.val j.val := reducedMarket_val_eq hk
  have h0 : M.itemVal (mkB (3 * u.val) (by omega))
      (μ (mkB (3 * u.val) (by omega))) ≤ bv + 10 * m + 20 := by
    cases μ (mkB (3 * u.val) (by omega)) with
    | none => simp
    | some s =>
      simp only [AssignmentMarket.itemVal_some]
      have h1 : 3 * u.val < 3 * n := by omega
      have h2 : (3 * u.val) % 3 = 0 := by omega
      have hsLt : s.val < 3 * n + 3 * m := hRLen ▸ s.isLt
      rw [hValEq _ s, reducedValFormula_of_lt h1]; dsimp only
      simp only [h2, ↓reduceIte]
      by_cases hs : s.val < 3 * n
      · simp only [hs, ↓reduceIte]
        by_cases hu' : s.val / 3 = (3 * u.val) / 3
        · simp only [hu', ↓reduceIte]
          have hm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
          rcases hm with a | a | a <;> simp only [a, Nat.reduceEqDiff, ↓reduceIte] <;> omega
        · simp only [hu', ↓reduceIte]; omega
      · simp only [hs, ↓reduceIte]
        have hm : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
            (s.val - 3 * n) % 3 = 2 := by omega
        rcases hm with a | a | a <;> simp only [a, Nat.reduceEqDiff, ↓reduceIte]
        · split_ifs <;> omega
        · omega
        · split_ifs <;> omega
  have h1 : M.itemVal (mkB (3 * u.val + 1) (by omega))
      (μ (mkB (3 * u.val + 1) (by omega))) ≤ bv + 20 := by
    cases μ (mkB (3 * u.val + 1) (by omega)) with
    | none => simp
    | some s =>
      simp only [AssignmentMarket.itemVal_some]
      have ha : 3 * u.val + 1 < 3 * n := by omega
      have hb : (3 * u.val + 1) % 3 = 1 := by omega
      rw [hValEq _ s, reducedValFormula_of_lt ha]; dsimp only
      simp only [hb, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hs : s.val < 3 * n
      · simp only [hs, ↓reduceIte]
        by_cases hu' : s.val / 3 = (3 * u.val + 1) / 3
        · simp only [hu', ↓reduceIte]
          have hm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
          rcases hm with a | a | a <;> simp only [a, Nat.reduceEqDiff, ↓reduceIte] <;> omega
        · simp only [hu', ↓reduceIte]; omega
      · simp only [hs, ↓reduceIte]; omega
  have h2 : M.itemVal (mkB (3 * u.val + 2) (by omega))
      (μ (mkB (3 * u.val + 2) (by omega))) ≤ bv + 10 * m + 40 := by
    cases μ (mkB (3 * u.val + 2) (by omega)) with
    | none => simp
    | some s =>
      simp only [AssignmentMarket.itemVal_some]
      have ha : 3 * u.val + 2 < 3 * n := by omega
      have hb : (3 * u.val + 2) % 3 = 2 := by omega
      rw [hValEq _ s, reducedValFormula_of_lt ha]; dsimp only
      simp only [hb, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hs : s.val < 3 * n
      · simp only [hs, ↓reduceIte]
        by_cases hu' : s.val / 3 = (3 * u.val + 2) / 3
        · simp only [hu', ↓reduceIte]
          have hm : s.val % 3 = 0 ∨ s.val % 3 = 1 ∨ s.val % 3 = 2 := by omega
          rcases hm with a | a | a <;> simp only [a, Nat.reduceEqDiff, ↓reduceIte] <;> omega
        · simp only [hu', ↓reduceIte]; omega
      · simp only [hs, ↓reduceIte]; omega
  linarith only [h0, h1, h2]

private theorem reduced_sound_vertSharp (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (μ : Fin (independentSetToMBSBM x).budgets.length →
      Option (Fin (independentSetToMBSBM x).reserves.length))
    (hAssign : AssignmentMarket.IsAssignment μ)
    (u : Fin x.graph.distinctVertices.length)
    (hNoGate : ∀ s : Fin (independentSetToMBSBM x).reserves.length,
      μ ⟨3 * u.val, (reduced_lengths hk).2.1.symm ▸ by omega⟩ = some s →
      s.val < 3 * x.graph.distinctVertices.length) :
    let n := x.graph.distinctVertices.length
    let m := (distinctEdges x.graph).length
    let bv := 100 * (m + 10)
    let M := (independentSetToMBSBM x).toMarket
    let hBLen := (reduced_lengths hk).2.1
    let hRLen := (reduced_lengths hk).2.2.1
    let mkB : (k : ℕ) → k < 3 * n + 3 * m → Fin (independentSetToMBSBM x).budgets.length :=
      fun k h => ⟨k, hBLen.symm ▸ h⟩
    let mkS : (k : ℕ) → k < 3 * n + 3 * m → Fin (independentSetToMBSBM x).reserves.length :=
      fun k h => ⟨k, hRLen.symm ▸ h⟩
    let b0 := mkB (3 * u.val) (by omega)
    let b1 := mkB (3 * u.val + 1) (by omega)
    let b2 := mkB (3 * u.val + 2) (by omega)
    let s2 := mkS (3 * u.val + 2) (by omega)
    M.itemVal b0 (μ b0) + M.itemVal b1 (μ b1) + M.itemVal b2 (μ b2) ≤
      3 * bv + 10 * m + 50 + if μ b0 = some s2 then 10 else 0 := by
  intro n m bv M hBLen hRLen mkB mkS b0 b1 b2 s2
  let E := distinctEdges x.graph
  let s0 := mkS (3 * u.val) (by omega)
  let s1 := mkS (3 * u.val + 1) (by omega)
  have hValEq : ∀ i j, M.val i j = reducedValFormula n m E i.val j.val := reducedMarket_val_eq hk
  have hVal1 : ∀ s : Fin (independentSetToMBSBM x).reserves.length,
      M.val b1 s = if s = s0 then bv + 10 else if s = s2 then bv + 20 else 0 := by
    intro s
    have h1 : b1.val < 3 * n := by dsimp [b1, mkB]; omega
    have hdiv : b1.val / 3 = u.val := by dsimp [b1, mkB]; omega
    have hmod : b1.val % 3 = 1 := by dsimp [b1, mkB]; omega
    rw [hValEq b1 s, reducedValFormula_of_lt h1]
    simp only [hdiv, hmod]
    by_cases hs : s.val < 3 * n
    · simp only [hs, ↓reduceIte]
      by_cases h0e : s = s0
      · subst h0e
        have hd : s0.val / 3 = u.val := by dsimp [s0, mkS]; omega
        have hm : s0.val % 3 = 0 := by dsimp [s0, mkS]; omega
        simp [hd, hm, bv]
      · by_cases h2e : s = s2
        · subst h2e
          have hd : s2.val / 3 = u.val := by dsimp [s2, mkS]; omega
          have hm : s2.val % 3 = 2 := by dsimp [s2, mkS]; omega
          simp [h0e, hd, hm, bv]
        · simp only [h0e, h2e, ↓reduceIte]
          by_cases hu' : s.val / 3 = u.val
          · simp only [hu', ↓reduceIte]
            have hm : s.val % 3 = 1 := by
              have : s.val ≠ 3 * u.val := fun h => h0e (Fin.ext h)
              have : s.val ≠ 3 * u.val + 2 := fun h => h2e (Fin.ext h)
              omega
            simp [hm]
          · simp [hu']
    · have hne0 : s ≠ s0 := fun h => by subst h; dsimp [s0, mkS] at hs; omega
      have hne2 : s ≠ s2 := fun h => by subst h; dsimp [s2, mkS] at hs; omega
      simp [hs, hne0, hne2]
  have hVal2 : ∀ s : Fin (independentSetToMBSBM x).reserves.length,
      M.val b2 s = if s = s0 then bv + 10 else if s = s1 then bv + 10 * m + 40 else 0 := by
    intro s
    have h1 : b2.val < 3 * n := by dsimp [b2, mkB]; omega
    have hdiv : b2.val / 3 = u.val := by dsimp [b2, mkB]; omega
    have hmod : b2.val % 3 = 2 := by dsimp [b2, mkB]; omega
    rw [hValEq b2 s, reducedValFormula_of_lt h1]
    simp only [hdiv, hmod]
    by_cases hs : s.val < 3 * n
    · simp only [hs, ↓reduceIte]
      by_cases h0e : s = s0
      · subst h0e
        have hd : s0.val / 3 = u.val := by dsimp [s0, mkS]; omega
        have hm : s0.val % 3 = 0 := by dsimp [s0, mkS]; omega
        simp [hd, hm, bv]
      · by_cases h1e : s = s1
        · subst h1e
          have hd : s1.val / 3 = u.val := by dsimp [s1, mkS]; omega
          have hm : s1.val % 3 = 1 := by dsimp [s1, mkS]; omega
          simp [h0e, hd, hm, bv]
        · simp only [h0e, h1e, ↓reduceIte]
          by_cases hu' : s.val / 3 = u.val
          · simp only [hu', ↓reduceIte]
            have hm : s.val % 3 = 2 := by
              have : s.val ≠ 3 * u.val := fun h => h0e (Fin.ext h)
              have : s.val ≠ 3 * u.val + 1 := fun h => h1e (Fin.ext h)
              omega
            simp [hm]
          · simp [hu']
    · have hne0 : s ≠ s0 := fun h => by subst h; dsimp [s0, mkS] at hs; omega
      have hne1 : s ≠ s1 := fun h => by subst h; dsimp [s1, mkS] at hs; omega
      simp [hs, hne0, hne1]
  have hLe1 : M.itemVal b1 (μ b1) ≤ bv + 20 := by
    cases μ b1 with
    | none => simp
    | some s => simp only [AssignmentMarket.itemVal_some, hVal1 s]; split_ifs <;> omega
  have hLe2 : M.itemVal b2 (μ b2) ≤ bv + 10 * m + 40 := by
    cases μ b2 with
    | none => simp
    | some s => simp only [AssignmentMarket.itemVal_some, hVal2 s]; split_ifs <;> omega
  have hne01 : b0 ≠ b1 := fun h => by
    have := congrArg Fin.val h; dsimp [b0, b1, mkB] at this; omega
  have hne02 : b0 ≠ b2 := fun h => by
    have := congrArg Fin.val h; dsimp [b0, b2, mkB] at this; omega
  cases hμ0 : μ b0 with
  | none =>
    have hbv_big : 10 ≤ bv := by dsimp [bv]; omega
    simp only [AssignmentMarket.itemVal_none, reduceCtorEq, ↓reduceIte]
    linarith only [hLe1, hLe2, hbv_big]
  | some s =>
    have hsV := hNoGate s hμ0
    by_cases hs2 : s = s2
    · subst hs2
      have hv0 : M.itemVal b0 (some s2) = bv + 10 := by
        simp only [AssignmentMarket.itemVal_some]
        have h1 : b0.val < 3 * n := by dsimp [b0, mkB]; omega
        have h2 : s2.val < 3 * n := by dsimp [s2, mkS]; omega
        have hdiv : s2.val / 3 = b0.val / 3 := by dsimp [b0, s2, mkB, mkS]; omega
        have hm1 : b0.val % 3 = 0 := by dsimp [b0, mkB]; omega
        have hm2 : s2.val % 3 = 2 := by dsimp [s2, mkS]; omega
        rw [hValEq b0 s2, reducedValFormula_of_lt_lt h1 h2]
        simp [hdiv, hm1, hm2, bv]
      have h1No2 : M.itemVal b1 (μ b1) ≤ bv + 10 := by
        cases hμ1 : μ b1 with
        | none => simp
        | some t =>
          have hne : t ≠ s2 := fun ht => hne01 (hAssign b0 b1 s2 hμ0 (ht ▸ hμ1))
          simp only [AssignmentMarket.itemVal_some, hVal1 t, hne, ↓reduceIte]
          split_ifs <;> omega
      simp only [hv0, ↓reduceIte]
      linarith only [h1No2, hLe2]
    · by_cases hs1 : s = s1
      · subst hs1
        have hv0 : M.itemVal b0 (some s1) = bv + 10 * m + 20 := by
          simp only [AssignmentMarket.itemVal_some]
          have h1 : b0.val < 3 * n := by dsimp [b0, mkB]; omega
          have h2 : s1.val < 3 * n := by dsimp [s1, mkS]; omega
          have hdiv : s1.val / 3 = b0.val / 3 := by dsimp [b0, s1, mkB, mkS]; omega
          have hm1 : b0.val % 3 = 0 := by dsimp [b0, mkB]; omega
          have hm2 : s1.val % 3 = 1 := by dsimp [s1, mkS]; omega
          rw [hValEq b0 s1, reducedValFormula_of_lt_lt h1 h2]
          simp [hdiv, hm1, hm2, bv]
        have h2No1 : M.itemVal b2 (μ b2) ≤ bv + 10 := by
          cases hμ2 : μ b2 with
          | none => simp
          | some t =>
            have hne : t ≠ s1 := fun ht => hne02 (hAssign b0 b2 s1 hμ0 (ht ▸ hμ2))
            simp only [AssignmentMarket.itemVal_some, hVal2 t, hne, ↓reduceIte]
            split_ifs <;> omega
        simp only [hv0, Option.some.injEq, hs2, ↓reduceIte]
        linarith only [hLe1, h2No1]
      · have hv0 : M.itemVal b0 (some s) = 0 := by
          simp only [AssignmentMarket.itemVal_some]
          have h1 : b0.val < 3 * n := by dsimp [b0, mkB]; omega
          have hm1 : b0.val % 3 = 0 := by dsimp [b0, mkB]; omega
          have hsV' : s.val < 3 * n := hsV
          rw [hValEq b0 s, reducedValFormula_of_lt_lt h1 hsV']
          by_cases hu' : s.val / 3 = b0.val / 3
          · simp only [hu', hm1, ↓reduceIte]
            have hm2 : s.val % 3 = 0 := by
              have : s.val ≠ 3 * u.val + 1 := fun h => hs1 (Fin.ext h)
              have : s.val ≠ 3 * u.val + 2 := fun h => hs2 (Fin.ext h)
              dsimp [b0, mkB] at hu'; omega
            simp [hm2]
          · simp [hu']
        have hbv_big : 10 ≤ bv := by dsimp [bv]; omega
        simp only [hv0, Option.some.injEq, hs2, ↓reduceIte]
        linarith only [hLe1, hLe2, hbv_big]

/-- Soundness of `independentSetToMBSBM`: `independentSetToMBSBM x ∈ MBSBM` implies
`x ∈ IndependentSet`. -/
theorem reduced_sound (x : IndependentSetInstance)
    (hk : x.m ≤ x.graph.distinctVertices.length)
    (hMem : independentSetToMBSBM x ∈ MBSBM) : x ∈ IndependentSet := by
  let V := x.graph.distinctVertices
  let n := V.length
  let E := distinctEdges x.graph
  let m := E.length
  let inst := independentSetToMBSBM x
  let M := inst.toMarket
  let bv := 100 * (m + 10)
  let bigM := 100 * (n + 1) * (bv + 10 * m + 100)
  obtain ⟨_, hBLen, hRLen, _⟩ := reduced_lengths hk
  have hBLen' : inst.budgets.length = 3 * n + 3 * m := hBLen
  obtain ⟨hMres, hMbud, hMdiv, hMdist⟩ := reducedMarket_rigid_hyps hk
  have hValEq : ∀ i j, M.val i j = reducedValFormula n m E i.val j.val := reducedMarket_val_eq hk
  have hBudEq : ∀ i, M.budget i = reducedBudgetFormula n i.val := reducedMarket_budget_eq hk
  have hTarget : inst.target = n * (3 * bv + 10 * m + 50) + 10 * x.m + m * (3 * bigM + 50) :=
    reduced_target_eq hk
  rcases hMem with ⟨_, μ, p, hcore, hwelf⟩
  have hSW_eq : M.socialWelfare μ = ∑ i : Fin inst.budgets.length, (M.itemVal i (μ i) : ℤ) :=
    M.socialWelfare_eq_sum_val hMres μ
  have hBS : M.IsBudgetStable μ :=
    (AssignmentMarket.exists_corePrice_iff_isBudgetStable M hMres hMbud hMdiv hMdist μ).mp
      ⟨p, hcore⟩
  let mkB : (k : ℕ) → k < 3 * n + 3 * m → Fin inst.budgets.length :=
    fun k h => ⟨k, hBLen.symm ▸ h⟩
  let mkS : (k : ℕ) → k < 3 * n + 3 * m → Fin inst.reserves.length :=
    fun k h => ⟨k, hRLen.symm ▸ h⟩
  have hEdgeBound := fun r => reduced_sound_edgeBound x hk μ hBS.1 r
  have hVertCoarse := fun u => reduced_sound_vertCoarse x hk μ u
  -- Every edge gadget must be in its solid or dashed 3-matching
  have hAllEdgesFull : ∀ r : Fin m,
      (μ (mkB (3 * n + 3 * r.val) (by omega)) =
          some (mkS (3 * n + 3 * r.val + 1) (by omega)) ∧
        μ (mkB (3 * n + 3 * r.val + 1) (by omega)) =
          some (mkS (3 * n + 3 * r.val + 2) (by omega)) ∧
        μ (mkB (3 * n + 3 * r.val + 2) (by omega)) =
          some (mkS (3 * n + 3 * r.val) (by omega))) ∨
      (μ (mkB (3 * n + 3 * r.val) (by omega)) =
          some (mkS (3 * n + 3 * r.val + 2) (by omega)) ∧
        μ (mkB (3 * n + 3 * r.val + 1) (by omega)) =
          some (mkS (3 * n + 3 * r.val) (by omega)) ∧
        μ (mkB (3 * n + 3 * r.val + 2) (by omega)) =
          some (mkS (3 * n + 3 * r.val + 1) (by omega))) := by
    intro r₀
    rcases (hEdgeBound r₀).2 with hDrop | hFull
    · exfalso
      have hVSum :
          ∑ u : Fin n,
            ((M.itemVal (mkB (3 * u.val) (by omega))
                (μ (mkB (3 * u.val) (by omega))) : ℤ) +
             (M.itemVal (mkB (3 * u.val + 1) (by omega))
                (μ (mkB (3 * u.val + 1) (by omega))) : ℤ) +
             (M.itemVal (mkB (3 * u.val + 2) (by omega))
                (μ (mkB (3 * u.val + 2) (by omega))) : ℤ)) ≤
          (n : ℤ) * (3 * (bv : ℤ) + 20 * (m : ℤ) + 80) := by
        calc _ ≤ ∑ _u : Fin n, (3 * (bv : ℤ) + 20 * (m : ℤ) + 80) :=
              Finset.sum_le_sum fun u _ => by exact_mod_cast hVertCoarse u
          _ = (n : ℤ) * (3 * (bv : ℤ) + 20 * (m : ℤ) + 80) := by simp
      have hESum :
          ∑ r : Fin m,
            ((M.itemVal (mkB (3 * n + 3 * r.val) (by omega))
                (μ (mkB (3 * n + 3 * r.val) (by omega))) : ℤ) +
             (M.itemVal (mkB (3 * n + 3 * r.val + 1) (by omega))
                (μ (mkB (3 * n + 3 * r.val + 1) (by omega))) : ℤ) +
             (M.itemVal (mkB (3 * n + 3 * r.val + 2) (by omega))
                (μ (mkB (3 * n + 3 * r.val + 2) (by omega))) : ℤ)) ≤
          (m : ℤ) * (3 * (bigM : ℤ) + 50) - (bigM : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
        have hRest :
            ∑ r ∈ Finset.univ.erase r₀,
              ((M.itemVal (mkB (3 * n + 3 * r.val) (by omega))
                  (μ (mkB (3 * n + 3 * r.val) (by omega))) : ℤ) +
               (M.itemVal (mkB (3 * n + 3 * r.val + 1) (by omega))
                  (μ (mkB (3 * n + 3 * r.val + 1) (by omega))) : ℤ) +
               (M.itemVal (mkB (3 * n + 3 * r.val + 2) (by omega))
                  (μ (mkB (3 * n + 3 * r.val + 2) (by omega))) : ℤ)) ≤
            ((m : ℤ) - 1) * (3 * (bigM : ℤ) + 50) := by
          calc _ ≤ ∑ _r ∈ Finset.univ.erase r₀, (3 * (bigM : ℤ) + 50) :=
                Finset.sum_le_sum fun r _ => by exact_mod_cast (hEdgeBound r).1
            _ = ((Finset.univ.erase r₀).card : ℤ) * (3 * (bigM : ℤ) + 50) := by simp
            _ = ((m : ℤ) - 1) * (3 * (bigM : ℤ) + 50) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
                  Fintype.card_fin]
                have hm1 : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
                rw [Nat.cast_sub hm1, Nat.cast_one]
        have hDropZ :
            (M.itemVal (mkB (3 * n + 3 * r₀.val) (by omega))
                (μ (mkB (3 * n + 3 * r₀.val) (by omega))) : ℤ) +
            (M.itemVal (mkB (3 * n + 3 * r₀.val + 1) (by omega))
                (μ (mkB (3 * n + 3 * r₀.val + 1) (by omega))) : ℤ) +
            (M.itemVal (mkB (3 * n + 3 * r₀.val + 2) (by omega))
                (μ (mkB (3 * n + 3 * r₀.val + 2) (by omega))) : ℤ) ≤
              2 * (bigM : ℤ) + 50 := by exact_mod_cast hDrop
        linarith only [hRest, hDropZ]
      have hTot : M.socialWelfare μ ≤
          (n : ℤ) * (3 * (bv : ℤ) + 20 * (m : ℤ) + 80) +
            (m : ℤ) * (3 * (bigM : ℤ) + 50) - (bigM : ℤ) := by
        rw [hSW_eq, sum_fin_three_blocks hBLen']
        linarith only [hVSum, hESum]
      have hBig : (n : ℤ) * (10 * (m : ℤ) + 30) < (bigM : ℤ) := by
        have h1 : n * (10 * m + 30) < bigM :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self n) (by omega) (by omega))
            (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
        exact_mod_cast h1
      have hTgtZ : (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) +
          (m : ℤ) * (3 * (bigM : ℤ) + 50) ≤ M.socialWelfare μ := by
        have hle : n * (3 * bv + 10 * m + 50) + m * (3 * bigM + 50) ≤ inst.target := by
          rw [hTarget]; omega
        exact le_trans (by exact_mod_cast hle) hwelf
      linarith only [hTot, hBig, hTgtZ]
    · exact hFull
  -- No `ε_u` matches any edge seller `j ≥ 3 * n`
  have hNoGate : ∀ u : Fin n, ∀ s : Fin inst.reserves.length,
      μ (mkB (3 * u.val) (by omega)) = some s → s.val < 3 * n := by
    intro u s hμu
    by_contra hge
    have hsLt : s.val < 3 * n + 3 * m := hRLen ▸ s.isLt
    let r : Fin m := ⟨(s.val - 3 * n) / 3, by omega⟩
    have hmod : (s.val - 3 * n) % 3 = 0 ∨ (s.val - 3 * n) % 3 = 1 ∨
        (s.val - 3 * n) % 3 = 2 := by omega
    have hkill : ∀ (k : ℕ) (hk1 : k < 3 * n + 3 * m),
        3 * n ≤ k → μ (mkB k hk1) = some s → False := fun k hk1 hge hμk => by
      have := congrArg Fin.val (hBS.1 _ _ _ hμu hμk); dsimp [mkB] at this; omega
    rcases hAllEdgesFull r with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rcases hmod with hm0 | hm1 | hm2
      · have hs : mkS (3 * n + 3 * r.val) (by omega) = s := Fin.ext (by dsimp [mkS, r]; omega)
        exact hkill (3 * n + 3 * r.val + 2) (by omega) (by omega) (hs ▸ h2)
      · have hs : mkS (3 * n + 3 * r.val + 1) (by omega) = s := Fin.ext (by dsimp [mkS, r]; omega)
        exact hkill (3 * n + 3 * r.val) (by omega) (by omega) (hs ▸ h0)
      · have hs : mkS (3 * n + 3 * r.val + 2) (by omega) = s := Fin.ext (by dsimp [mkS, r]; omega)
        exact hkill (3 * n + 3 * r.val + 1) (by omega) (by omega) (hs ▸ h1)
    · rcases hmod with hm0 | hm1 | hm2
      · have hs : mkS (3 * n + 3 * r.val) (by omega) = s := Fin.ext (by dsimp [mkS, r]; omega)
        exact hkill (3 * n + 3 * r.val + 1) (by omega) (by omega) (hs ▸ h1)
      · have hs : mkS (3 * n + 3 * r.val + 1) (by omega) = s := Fin.ext (by dsimp [mkS, r]; omega)
        exact hkill (3 * n + 3 * r.val + 2) (by omega) (by omega) (hs ▸ h2)
      · have hs : mkS (3 * n + 3 * r.val + 2) (by omega) = s := Fin.ext (by dsimp [mkS, r]; omega)
        exact hkill (3 * n + 3 * r.val) (by omega) (by omega) (hs ▸ h0)
  have hVertSharp := fun u => reduced_sound_vertSharp x hk μ hBS.1 u (hNoGate u)
  -- Selected vertex indices `I_idx`
  let I_idx : Finset (Fin n) := Finset.univ.filter fun u =>
    μ (mkB (3 * u.val) (by omega)) = some (mkS (3 * u.val + 2) (by omega))
  have hCard : x.m ≤ I_idx.card := by
    have hVSum :
        ∑ u : Fin n,
          ((M.itemVal (mkB (3 * u.val) (by omega))
              (μ (mkB (3 * u.val) (by omega))) : ℤ) +
           (M.itemVal (mkB (3 * u.val + 1) (by omega))
              (μ (mkB (3 * u.val + 1) (by omega))) : ℤ) +
           (M.itemVal (mkB (3 * u.val + 2) (by omega))
              (μ (mkB (3 * u.val + 2) (by omega))) : ℤ)) ≤
        (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (I_idx.card : ℤ) := by
      calc _ ≤ ∑ u : Fin n,
            ((3 * (bv : ℤ) + 10 * (m : ℤ) + 50) +
              if μ (mkB (3 * u.val) (by omega)) = some (mkS (3 * u.val + 2) (by omega))
              then (10 : ℤ) else 0) :=
            Finset.sum_le_sum fun u _ => by
              have h := hVertSharp u
              dsimp only at h
              split_ifs at h ⊢ <;> exact_mod_cast h
        _ = (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (I_idx.card : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_filter]
            simp [I_idx, mul_comm]
    have hESum :
        ∑ r : Fin m,
          ((M.itemVal (mkB (3 * n + 3 * r.val) (by omega))
              (μ (mkB (3 * n + 3 * r.val) (by omega))) : ℤ) +
           (M.itemVal (mkB (3 * n + 3 * r.val + 1) (by omega))
              (μ (mkB (3 * n + 3 * r.val + 1) (by omega))) : ℤ) +
           (M.itemVal (mkB (3 * n + 3 * r.val + 2) (by omega))
              (μ (mkB (3 * n + 3 * r.val + 2) (by omega))) : ℤ)) ≤
        (m : ℤ) * (3 * (bigM : ℤ) + 50) := by
      calc _ ≤ ∑ _r : Fin m, (3 * (bigM : ℤ) + 50) :=
            Finset.sum_le_sum fun r _ => by exact_mod_cast (hEdgeBound r).1
        _ = (m : ℤ) * (3 * (bigM : ℤ) + 50) := by simp
    have hTot : M.socialWelfare μ ≤
        (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (I_idx.card : ℤ) +
          (m : ℤ) * (3 * (bigM : ℤ) + 50) := by
      rw [hSW_eq, sum_fin_three_blocks hBLen']; linarith only [hVSum, hESum]
    have hwelf' : (n : ℤ) * (3 * (bv : ℤ) + 10 * (m : ℤ) + 50) + 10 * (x.m : ℤ) +
        (m : ℤ) * (3 * (bigM : ℤ) + 50) ≤ M.socialWelfare μ := by
      have hT := hTarget; dsimp only [inst] at hT
      rw [hT] at hwelf; push_cast at hwelf; exact hwelf
    have : (x.m : ℤ) ≤ (I_idx.card : ℤ) := by linarith only [hTot, hwelf']
    exact_mod_cast this
  -- Independence: no edge `r < m` has both endpoints in `I_idx`
  have hNoEdgeBoth : ∀ r : Fin m,
      let e := E.getD r.val (0, 0)
      ¬(∃ u1 : Fin n, u1.val = e.1 ∧ u1 ∈ I_idx ∧
        ∃ u2 : Fin n, u2.val = e.2 ∧ u2 ∈ I_idx) := by
    intro r e
    rintro ⟨u1, hu1e, hu1I, u2, hu2e, hu2I⟩
    have hμ1 : μ (mkB (3 * u1.val) (by omega)) = some (mkS (3 * u1.val + 2) (by omega)) :=
      (Finset.mem_filter.mp hu1I).2
    have hμ2 : μ (mkB (3 * u2.val) (by omega)) = some (mkS (3 * u2.val + 2) (by omega)) :=
      (Finset.mem_filter.mp hu2I).2
    have hPref1 : M.itemVal (mkB (3 * u1.val) (by omega)) (μ (mkB (3 * u1.val) (by omega))) <
        M.val (mkB (3 * u1.val) (by omega)) (mkS (3 * n + 3 * r.val) (by omega)) := by
      rw [hμ1, AssignmentMarket.itemVal_some, hValEq, hValEq]
      have h1 : 3 * u1.val < 3 * n := by omega
      have h2 : 3 * u1.val + 2 < 3 * n := by omega
      have h3 : ¬(3 * n + 3 * r.val < 3 * n) := by omega
      have h4 : (3 * u1.val + 2) / 3 = (3 * u1.val) / 3 := by omega
      have h5 : (3 * u1.val) % 3 = 0 := by omega
      have h6 : (3 * u1.val + 2) % 3 = 2 := by omega
      have h7 : (3 * n + 3 * r.val - 3 * n) / 3 = r.val := by omega
      have h8 : (3 * n + 3 * r.val - 3 * n) % 3 = 0 := by omega
      have h9 : (E.getD r.val (0, 0)).1 = (3 * u1.val) / 3 := by
        dsimp only [e] at hu1e; omega
      dsimp only [mkB, mkS]
      rw [reducedValFormula_of_lt_lt h1 h2, reducedValFormula_of_lt_ge h1 h3]
      simp only [h4, h5, h6, h7, h8, ↓reduceIte]
      change bv + 10 < if (E.getD r.val (0, 0)).1 = (3 * u1.val) / 3 then
        bv + 20 + 10 * r.val else 0
      simp only [h9, ↓reduceIte]; omega
    obtain ⟨i1', hi1', _, hbud1⟩ := hBS.2 _ _ hPref1
    have hPref2 : M.itemVal (mkB (3 * u2.val) (by omega)) (μ (mkB (3 * u2.val) (by omega))) <
        M.val (mkB (3 * u2.val) (by omega)) (mkS (3 * n + 3 * r.val + 2) (by omega)) := by
      rw [hμ2, AssignmentMarket.itemVal_some, hValEq, hValEq]
      have h1 : 3 * u2.val < 3 * n := by omega
      have h2 : 3 * u2.val + 2 < 3 * n := by omega
      have h3 : ¬(3 * n + 3 * r.val + 2 < 3 * n) := by omega
      have h4 : (3 * u2.val + 2) / 3 = (3 * u2.val) / 3 := by omega
      have h5 : (3 * u2.val) % 3 = 0 := by omega
      have h6 : (3 * u2.val + 2) % 3 = 2 := by omega
      have h7 : (3 * n + 3 * r.val + 2 - 3 * n) / 3 = r.val := by omega
      have h8 : (3 * n + 3 * r.val + 2 - 3 * n) % 3 = 2 := by omega
      have h9 : (E.getD r.val (0, 0)).2 = (3 * u2.val) / 3 := by
        dsimp only [e] at hu2e; omega
      dsimp only [mkB, mkS]
      rw [reducedValFormula_of_lt_lt h1 h2, reducedValFormula_of_lt_ge h1 h3]
      simp only [h4, h5, h6, h7, h8, ↓reduceIte]
      change bv + 10 < if (E.getD r.val (0, 0)).2 = (3 * u2.val) / 3 then
        bv + 20 + 10 * r.val else 0
      simp only [h9, ↓reduceIte]; omega
    obtain ⟨i2', hi2', _, hbud2⟩ := hBS.2 _ _ hPref2
    rcases hAllEdgesFull r with ⟨_, hγ, _⟩ | ⟨_, hγ, _⟩
    · have heq := hBS.1 i2' (mkB (3 * n + 3 * r.val + 1) (by omega))
        (mkS (3 * n + 3 * r.val + 2) (by omega)) hi2' hγ
      rw [heq] at hbud2
      rw [hBudEq, hBudEq] at hbud2
      have h1 : 3 * u2.val < 3 * n := by omega
      have h2 : (3 * u2.val) % 3 = 0 := by omega
      have h3 : ¬(3 * n + 3 * r.val + 1 < 3 * n) := by omega
      have h4 : (3 * n + 3 * r.val + 1 - 3 * n) % 3 = 1 := by omega
      dsimp only [mkB] at hbud2
      rw [reducedBudgetFormula_of_lt h1, reducedBudgetFormula_of_ge h3] at hbud2
      simp only [h2, h4, Nat.reduceEqDiff, ↓reduceIte] at hbud2
      omega
    · have heq := hBS.1 i1' (mkB (3 * n + 3 * r.val + 1) (by omega))
        (mkS (3 * n + 3 * r.val) (by omega)) hi1' hγ
      rw [heq] at hbud1
      rw [hBudEq, hBudEq] at hbud1
      have h1 : 3 * u1.val < 3 * n := by omega
      have h2 : (3 * u1.val) % 3 = 0 := by omega
      have h3 : ¬(3 * n + 3 * r.val + 1 < 3 * n) := by omega
      have h4 : (3 * n + 3 * r.val + 1 - 3 * n) % 3 = 1 := by omega
      dsimp only [mkB] at hbud1
      rw [reducedBudgetFormula_of_lt h1, reducedBudgetFormula_of_ge h3] at hbud1
      simp only [h2, h4, Nat.reduceEqDiff, ↓reduceIte] at hbud1
      omega
  -- Transport `I_idx` through `x.graph.vertexEquiv` and shrink to exact size `x.m`
  let S : Finset ℕ := I_idx.image fun u => (x.graph.vertexEquiv u : ℕ)
  have hS_mem : (⟨x.graph, I_idx.card⟩ : IndependentSetInstance) ∈ IndependentSet := by
    rw [mem_IndependentSet_iff]
    refine ⟨S, ?_, ⟨?_, ?_⟩⟩
    · intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact (x.graph.vertexEquiv u).2
    · intro v₁ hv₁ v₂ hv₂ hne hadj
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hv₂
      have hu_ne : u₁.val ≠ u₂.val := fun h => hne (by rw [Fin.ext h])
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at hadj
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · have hmemE : (u₁.val, u₂.val) ∈ E :=
          (mem_distinctEdges_iff x.graph u₁.val u₂.val).mpr ⟨hlt, u₂.isLt, hadj⟩
        obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmemE
        have hgetD : E.getD r (0, 0) = (u₁.val, u₂.val) := by
          rw [List.getD_eq_getElem _ _ hr, hget]
        exact hNoEdgeBoth ⟨r, hr⟩ ⟨u₁, by rw [hgetD], hu₁, u₂, by rw [hgetD], hu₂⟩
      · have hmemE : (u₂.val, u₁.val) ∈ E :=
          (mem_distinctEdges_iff x.graph u₂.val u₁.val).mpr ⟨hgt, u₁.isLt, hadj.symm⟩
        obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmemE
        have hgetD : E.getD r (0, 0) = (u₂.val, u₁.val) := by
          rw [List.getD_eq_getElem _ _ hr, hget]
        exact hNoEdgeBoth ⟨r, hr⟩ ⟨u₂, by rw [hgetD], hu₂, u₁, by rw [hgetD], hu₁⟩
    · rw [Finset.card_image_of_injective]
      intro u₁ u₂ heq
      exact x.graph.vertexEquiv.injective (Subtype.ext heq)
  exact Graph.mem_IndependentSet_of_le hS_mem hCard

end Papers.arxiv_2205_06132

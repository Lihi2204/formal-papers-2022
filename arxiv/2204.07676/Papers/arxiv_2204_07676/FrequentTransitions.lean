module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentPartition
public import Papers.arxiv_2204_07676.FrequentStepDelta
public import Papers.arxiv_2204_07676.MomentLimits
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Polynomial Transition Kernel and Mean Step Sums

Formalizes the complete one-step polynomial transition kernel over the `28` reachable `(Δa, Δb, Δc)`
outcomes (Tables 7–9 – for `(c-i)` and the parallel tables for
`(c-ii)`), transforms `(a, b, c, d)` to `(Y, X, T, n)`, and proves the exact conditional one-step
mean identities for `countOverlapC1`, `countC1`, `countOverlapC2`, and `countC2` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2204_07676.FreqPart.Lin4`, `Papers.arxiv_2204_07676.FreqPart.Poly4`,
  `Papers.arxiv_2204_07676.FreqPart.evalLin4`, `Papers.arxiv_2204_07676.FreqPart.evalPoly4`,
  `Papers.arxiv_2204_07676.FreqPart.keys28ABC`,
  `Papers.arxiv_2204_07676.FreqPart.diagPoly`,
  `Papers.arxiv_2204_07676.FreqPart.offDiagPoly`,
  `Papers.arxiv_2204_07676.FreqPart.stepPoly`,
  `Papers.arxiv_2204_07676.FreqPart.deltaYXT`,
  `Papers.arxiv_2204_07676.FreqPart.substYXT`,
  `Papers.arxiv_2204_07676.FreqPart.weightedStepYXT`.
* `Papers.arxiv_2204_07676.sum_step_diag_cCounts`,
  `Papers.arxiv_2204_07676.sum_step_offDiag_cCounts`,
  `Papers.arxiv_2204_07676.sum_step_yxt_cCounts`.
* `Papers.arxiv_2204_07676.sum_step_countOverlapC1_eq`,
  `Papers.arxiv_2204_07676.sum_step_countC1_eq`,
  `Papers.arxiv_2204_07676.sum_step_countOverlapC2_eq`,
  `Papers.arxiv_2204_07676.sum_step_countC2_eq`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
(Tables 7–9 –, proof of Lemma 8 , and the
`28`-outcome transition kernel used in Lemma 9 ).

## Formalization Notes

None in the transition tables (`Tables 7–9`); the relation `c = T_n - X_n + Y_n` (`f - e + d`
rather than `f + e - d` on line 615 of `pattern-RTCN-sub.tex`) is formalized cleanly in
`cCount_eq_sub_add`.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory
open scoped BigOperators

namespace FreqPart

variable {n : ℕ}

/-! ### 1. `4`-Variable Polynomial Transition Weights and Step Summation -/

/-- Linear form in `(a, b, c, d)` over `ℤ` for macro-class counts. -/
structure Lin4 where
  /-- Constant term. -/ c : ℤ
  /-- Coefficient of `a`. -/ x0 : ℤ
  /-- Coefficient of `b`. -/ x1 : ℤ
  /-- Coefficient of `c`. -/ x2 : ℤ
  /-- Coefficient of `d`. -/ x3 : ℤ
  deriving DecidableEq

/-- Degree-`≤ 2` polynomial in `(a, b, c, d)` over `ℤ` for one-step transition counts. -/
structure Poly4 where
  /-- Constant term. -/ c : ℤ
  /-- Linear `a` coefficient. -/ x0 : ℤ
  /-- Linear `b` coefficient. -/ x1 : ℤ
  /-- Linear `c` coefficient. -/ x2 : ℤ
  /-- Linear `d` coefficient. -/ x3 : ℤ
  /-- Quadratic `a^2` coefficient. -/ x00 : ℤ
  /-- Quadratic `a * b` coefficient. -/ x01 : ℤ
  /-- Quadratic `a * c` coefficient. -/ x02 : ℤ
  /-- Quadratic `a * d` coefficient. -/ x03 : ℤ
  /-- Quadratic `b^2` coefficient. -/ x11 : ℤ
  /-- Quadratic `b * c` coefficient. -/ x12 : ℤ
  /-- Quadratic `b * d` coefficient. -/ x13 : ℤ
  /-- Quadratic `c^2` coefficient. -/ x22 : ℤ
  /-- Quadratic `c * d` coefficient. -/ x23 : ℤ
  /-- Quadratic `d^2` coefficient. -/ x33 : ℤ
  deriving DecidableEq

/-- Evaluation of a `Lin4` at `(a, b, c, d) : ℤ⁴`. -/
@[expose] def evalLin4 (l : Lin4) (a b c d : ℤ) : ℤ :=
  l.c + l.x0 * a + l.x1 * b + l.x2 * c + l.x3 * d

/-- Evaluation of a `Poly4` at `(a, b, c, d) : ℤ⁴`. -/
@[expose] def evalPoly4 (p : Poly4) (a b c d : ℤ) : ℤ :=
  p.c + p.x0 * a + p.x1 * b + p.x2 * c + p.x3 * d +
    p.x00 * a * a + p.x01 * a * b + p.x02 * a * c + p.x03 * a * d +
    p.x11 * b * b + p.x12 * b * c + p.x13 * b * d +
    p.x22 * c * c + p.x23 * c * d + p.x33 * d * d

/-- Zero polynomial in `Poly4`. -/
@[expose] def polyZero : Poly4 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Sum of two `Poly4` polynomials. -/
@[expose] def polyAdd (p q : Poly4) : Poly4 :=
  ⟨p.c + q.c, p.x0 + q.x0, p.x1 + q.x1, p.x2 + q.x2, p.x3 + q.x3,
   p.x00 + q.x00, p.x01 + q.x01, p.x02 + q.x02, p.x03 + q.x03,
   p.x11 + q.x11, p.x12 + q.x12, p.x13 + q.x13,
   p.x22 + q.x22, p.x23 + q.x23, p.x33 + q.x33⟩

/-- Difference of two `Poly4` polynomials. -/
@[expose] def polySub (p q : Poly4) : Poly4 :=
  ⟨p.c - q.c, p.x0 - q.x0, p.x1 - q.x1, p.x2 - q.x2, p.x3 - q.x3,
   p.x00 - q.x00, p.x01 - q.x01, p.x02 - q.x02, p.x03 - q.x03,
   p.x11 - q.x11, p.x12 - q.x12, p.x13 - q.x13,
   p.x22 - q.x22, p.x23 - q.x23, p.x33 - q.x33⟩

/-- Scalar multiplication of a `Poly4` polynomial by `k : ℤ`. -/
@[expose] def polySMul (k : ℤ) (p : Poly4) : Poly4 :=
  ⟨k * p.c, k * p.x0, k * p.x1, k * p.x2, k * p.x3,
   k * p.x00, k * p.x01, k * p.x02, k * p.x03,
   k * p.x11, k * p.x12, k * p.x13,
   k * p.x22, k * p.x23, k * p.x33⟩

/-- Product of two `Lin4` linear forms as a `Poly4`. -/
@[expose] def linMul (l r : Lin4) : Poly4 :=
  ⟨l.c * r.c, l.c * r.x0 + l.x0 * r.c, l.c * r.x1 + l.x1 * r.c,
   l.c * r.x2 + l.x2 * r.c, l.c * r.x3 + l.x3 * r.c,
   l.x0 * r.x0, l.x0 * r.x1 + l.x1 * r.x0, l.x0 * r.x2 + l.x2 * r.x0, l.x0 * r.x3 + l.x3 * r.x0,
   l.x1 * r.x1, l.x1 * r.x2 + l.x2 * r.x1, l.x1 * r.x3 + l.x3 * r.x1,
   l.x2 * r.x2, l.x2 * r.x3 + l.x3 * r.x2, l.x3 * r.x3⟩

/-- Embedding of a `Lin4` linear form into `Poly4`. -/
@[expose] def linToPoly (l : Lin4) : Poly4 :=
  ⟨l.c, l.x0, l.x1, l.x2, l.x3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem eval_polyZero (a b c d : ℤ) : evalPoly4 polyZero a b c d = 0 := by
  simp [evalPoly4, polyZero]

theorem eval_polyAdd (p q : Poly4) (a b c d : ℤ) :
    evalPoly4 (polyAdd p q) a b c d = evalPoly4 p a b c d + evalPoly4 q a b c d := by
  simp [evalPoly4, polyAdd]; ring

theorem eval_polySub (p q : Poly4) (a b c d : ℤ) :
    evalPoly4 (polySub p q) a b c d = evalPoly4 p a b c d - evalPoly4 q a b c d := by
  simp [evalPoly4, polySub]; ring

theorem eval_polySMul (k : ℤ) (p : Poly4) (a b c d : ℤ) :
    evalPoly4 (polySMul k p) a b c d = k * evalPoly4 p a b c d := by
  simp [evalPoly4, polySMul]; ring

theorem eval_linMul (l r : Lin4) (a b c d : ℤ) :
    evalPoly4 (linMul l r) a b c d = evalLin4 l a b c d * evalLin4 r a b c d := by
  simp [evalPoly4, linMul, evalLin4]; ring

theorem eval_linToPoly (l : Lin4) (a b c d : ℤ) :
    evalPoly4 (linToPoly l) a b c d = evalLin4 l a b c d := by
  simp [evalPoly4, linToPoly, evalLin4]

/-- Linear count of external lineages in `MacroClass` as a `Lin4` in `(a, b, c, d)`. -/
@[expose] def macroLin (q : ℤ) : MacroClass → Lin4
  | .aUp => ⟨0, 4, 0, 0, 0⟩ | .aQual => ⟨0, q, 0, 0, 0⟩ | .aNqual => ⟨0, 3 - q, 0, 0, 0⟩
  | .bUp => ⟨0, 0, 2, 0, 0⟩ | .bQual => ⟨0, 0, q, 0, 0⟩ | .bNqual => ⟨0, 0, 3 - q, 0, 0⟩
  | .cQual => ⟨0, 0, 0, q, 0⟩ | .cNqual => ⟨0, 0, 0, 3 - q, 0⟩ | .dSlot => ⟨0, 0, 0, 0, 1⟩

/-- Slot multiplicities `(macroClass, upperPairSide, count)` inside each type-`A` block. -/
@[expose] def aSlotsSpec (q : ℤ) : List (MacroClass × Bool × ℤ) :=
  [(.aUp, false, 2), (.aUp, true, 2), (.aQual, false, q), (.aNqual, false, 3 - q)]

/-- Slot multiplicities `(macroClass, count)` inside each type-`B` block. -/
@[expose] def bSlotsSpec (q : ℤ) : List (MacroClass × ℤ) :=
  [(.bUp, 2), (.bQual, q), (.bNqual, 3 - q)]

/-- Slot multiplicities `(macroClass, count)` inside each type-`C` block. -/
@[expose] def cSlotsSpec (q : ℤ) : List (MacroClass × ℤ) :=
  [(.cQual, q), (.cNqual, 3 - q)]

/-- Off-diagonal (reticulation) weight polynomial in `(a, b, c, d)` for `(Δa, Δb, Δc) = k`. -/
@[expose] def offDiagPoly (q : ℤ) (k : ℤ × ℤ × ℤ) : Poly4 :=
  let sumProd := macroClassList.foldl (fun acc m1 ↦
    macroClassList.foldl (fun acc2 m2 ↦
      if distDelta m1 m2 = k then polyAdd acc2 (linMul (macroLin q m1) (macroLin q m2)) else acc2)
      acc) polyZero
  let subDiag := macroClassList.foldl (fun acc m ↦
    if distDelta m m = k then polySub acc (linToPoly (macroLin q m)) else acc) sumProd
  let corrA := (aSlotsSpec q).foldl (fun acc (m1, s1, n1) ↦
    (aSlotsSpec q).foldl (fun acc2 (m2, s2, n2) ↦
      let pairs := n1 * n2 - (if m1 = m2 ∧ s1 = s2 then n1 else 0)
      let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0⟩ else acc2
      if sameBlockDelta m1 m2 (decide (s1 = s2)) = k then
        polyAdd p1 ⟨0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) acc) subDiag
  let corrB := (bSlotsSpec q).foldl (fun acc (m1, n1) ↦
    (bSlotsSpec q).foldl (fun acc2 (m2, n2) ↦
      let pairs := n1 * n2 - (if m1 = m2 then n1 else 0)
      let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0⟩ else acc2
      if sameBlockDelta m1 m2 true = k then
        polyAdd p1 ⟨0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) acc) corrA
  (cSlotsSpec q).foldl (fun acc (m1, n1) ↦
    (cSlotsSpec q).foldl (fun acc2 (m2, n2) ↦
      let pairs := n1 * n2 - (if m1 = m2 then n1 else 0)
      let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, 0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0⟩ else acc2
      if sameBlockDelta m1 m2 true = k then
        polyAdd p1 ⟨0, 0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) acc) corrB

/-- All `28` reachable `(Δa, Δb, Δc)` one-step change triples. -/
@[expose] def keys28ABC : List (ℤ × ℤ × ℤ) :=
  [(-2, 0, 1), (-2, 1, 0), (-2, 1, 1), (-2, 2, 0), (-2, 2, 1),
   (-1, -1, 1), (-1, -1, 2), (-1, 0, 0), (-1, 0, 1), (-1, 0, 2),
   (-1, 1, -1), (-1, 1, 0), (-1, 1, 1), (-1, 2, -1),
   (0, -2, 1), (0, -2, 2), (0, -2, 3), (0, -1, 0), (0, -1, 1), (0, -1, 2),
   (0, 0, -1), (0, 0, 0), (0, 0, 1), (0, 1, -2), (0, 1, -1),
   (1, -2, 0), (1, -1, -1), (1, 0, -2)]

/-- Diagonal (branching) weight polynomial in `(a, b, c, d)` for `(Δa, Δb, Δc) = k`. -/
@[expose] def diagPoly (k : ℤ × ℤ × ℤ) : Poly4 :=
  if k = (-1, 0, 0) then ⟨0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else if k = (-1, 1, 0) then ⟨0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else if k = (0, -1, 0) then ⟨0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else if k = (0, -1, 1) then ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else if k = (0, 0, -1) then ⟨0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else if k = (0, 0, 0) then ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else polyZero

/-- Combined (branching + reticulation) step weight polynomial for `(Δa, Δb, Δc) = k`. -/
@[expose] def stepPoly (q : ℤ) (k : ℤ × ℤ × ℤ) : Poly4 :=
  polyAdd (diagPoly k) (offDiagPoly q k)

/-- Linear change from `(Δa, Δb, Δc)` to `(ΔY, ΔX, ΔT)` where `X = b + 2a` and `T = a + b + c`. -/
@[expose] def deltaYXT (k : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (k.1, k.2.1 + 2 * k.1, k.1 + k.2.1 + k.2.2)

private lemma countOverlapC_add_nonOverlapC_le (mode : CMode) (h : ForwardHistory n) :
    countOverlapC mode h + countNonOverlapC mode h ≤ tridentCount h := by
  rw [countOverlapC_def, countNonOverlapC_def]
  simp only [tridentCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [isOverlapC_def, isNonOverlapC_def]
  cases h0 : isPatternCOn mode h e 0 <;> cases h1 : isPatternCOn mode h e 1
  · simp
  · simp [isPatternCOn_imp_isTrident h1]
  · simp [isPatternCOn_imp_isTrident h0]
  · simp [isPatternCOn_imp_isTrident h0]

private lemma countOverlapC_add_nonOverlapC_add_cCount (mode : CMode) (h : ForwardHistory n) :
    countOverlapC mode h + countNonOverlapC mode h + cCount mode h = tridentCount h := by
  have hle := countOverlapC_add_nonOverlapC_le mode h
  have hc := cCount_eq mode h
  omega

theorem deltaYXT_deltaABC (mode : CMode) (h : ForwardHistory n) (i j : Fin n) :
    deltaYXT (deltaABC mode h i j) =
      ((countOverlapC mode (h.step (i, j)) : ℤ) - countOverlapC mode h,
       (countC mode (h.step (i, j)) : ℤ) - countC mode h,
       (tridentCount (h.step (i, j)) : ℤ) - tridentCount h) := by
  have h1 := countC_eq mode h; have h2 := countC_eq mode (h.step (i, j))
  have hs1 := countOverlapC_add_nonOverlapC_add_cCount mode h
  have hs2 := countOverlapC_add_nonOverlapC_add_cCount mode (h.step (i, j))
  dsimp only [deltaYXT]
  rw [deltaABC_def]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega

private lemma eval_diagPoly_eq (k : ℤ × ℤ × ℤ) (a b c d : ℤ) :
    evalPoly4 (diagPoly k) a b c d =
      (if k = (-1, 0, 0) then 3 * a else 0) + (if k = (-1, 1, 0) then 4 * a else 0) +
      (if k = (0, -1, 0) then 3 * b else 0) + (if k = (0, -1, 1) then 2 * b else 0) +
      (if k = (0, 0, -1) then 3 * c else 0) + (if k = (0, 0, 0) then d else 0) := by
  dsimp only [diagPoly]
  by_cases h1 : k = (-1, 0, 0)
  · subst h1; simp [evalPoly4]
  by_cases h2 : k = (-1, 1, 0)
  · subst h2; simp [h1, evalPoly4]
  by_cases h3 : k = (0, -1, 0)
  · subst h3; simp [h1, h2, evalPoly4]
  by_cases h4 : k = (0, -1, 1)
  · subst h4; simp [h1, h2, h3, evalPoly4]
  by_cases h5 : k = (0, 0, -1)
  · subst h5; simp [h1, h2, h3, h4, evalPoly4]
  by_cases h6 : k = (0, 0, 0)
  · subst h6; simp [h1, h2, h3, h4, h5, evalPoly4]
  simp [h1, h2, h3, h4, h5, h6, evalPoly4, polyZero]

private lemma sum_macro_blockRole (mode : CMode) (h : ForwardHistory n) (f : MacroClass → ℝ) :
    (∑ u : BlockRole mode h, f (macroOfB u)) =
      4 * (countOverlapC mode h : ℝ) * f .aUp +
      (qualCount mode : ℝ) * (countOverlapC mode h : ℝ) * f .aQual +
      (3 - qualCount mode : ℝ) * (countOverlapC mode h : ℝ) * f .aNqual +
      2 * (countNonOverlapC mode h : ℝ) * f .bUp +
      (qualCount mode : ℝ) * (countNonOverlapC mode h : ℝ) * f .bQual +
      (3 - qualCount mode : ℝ) * (countNonOverlapC mode h : ℝ) * f .bNqual +
      (qualCount mode : ℝ) * (cCount mode h : ℝ) * f .cQual +
      (3 - qualCount mode : ℝ) * (cCount mode h : ℝ) * f .cNqual +
      ((#(dSet mode h) : ℕ) : ℝ) * f .dSlot := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [macroOfB_a, macroOfB_b, macroOfB_c, macroOfB_d, macroOfA_inl, macroOfA_inr_inl,
    macroOfA_inr_inr, macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl, macroOfTrid_inr,
    Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
    card_aSet, card_bSet, card_cSet, nsmul_eq_mul]
  have hq : (qualCount mode : ℝ) + ((3 - qualCount mode : ℕ) : ℝ) = 3 := by
    cases mode <;> norm_num [qualCount_def]
  rw [show ((3 - qualCount mode : ℕ) : ℝ) = 3 - qualCount mode by linarith]
  push_cast
  ring

private lemma sum_macro_evalLin (mode : CMode) (h : ForwardHistory n) (f : MacroClass → ℝ) :
    (∑ u : BlockRole mode h, f (macroOfB u)) =
      (macroClassList.map fun m ↦
        (evalLin4 (macroLin (qualCount mode) m) (countOverlapC mode h) (countNonOverlapC mode h)
          (cCount mode h) #(dSet mode h) : ℝ) * f m).sum := by
  rw [sum_macro_blockRole, macroClassList_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, macroLin, evalLin4]
  push_cast
  ring

private lemma foldl_poly_eval {α : Type*} (l : List α) (f : α → Poly4 → Poly4)
    (g : α → ℝ) (a b c d : ℤ)
    (hf : ∀ x acc, (evalPoly4 (f x acc) a b c d : ℝ) = evalPoly4 acc a b c d + g x)
    (init : Poly4) :
    (evalPoly4 (l.foldl (fun acc x ↦ f x acc) init) a b c d : ℝ) =
      evalPoly4 init a b c d + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih => rw [List.foldl_cons, ih, hf, List.map_cons, List.sum_cons]; ring

private lemma sum_macro_diag_eval (mode : CMode) (h : ForwardHistory n) (k : ℤ × ℤ × ℤ) :
    (∑ u : BlockRole mode h, if singleDelta (macroOfB u) = k then (1 : ℝ) else 0) =
      (evalPoly4 (diagPoly k) (countOverlapC mode h) (countNonOverlapC mode h) (cCount mode h)
        #(dSet mode h) : ℝ) := by
  have hmul (P : Prop) [Decidable P] (x : ℝ) :
      (if P then x else 0) = x * if P then (1 : ℝ) else 0 := by
    split_ifs <;> ring
  have hsd (m : MacroClass) (v : ℤ × ℤ × ℤ) (hv : singleDelta m = v) :
      (if singleDelta m = k then (1 : ℝ) else 0) = if k = v then 1 else 0 := by
    by_cases hk : k = v
    · have h1 : singleDelta m = k := hv.trans hk.symm
      simp only [h1, hk, ↓reduceIte]
    · have h1 : singleDelta m ≠ k := fun hc ↦ hk (hc.symm.trans hv)
      simp only [h1, hk, ↓reduceIte]
  rw [sum_macro_blockRole (f := fun m ↦ if singleDelta m = k then (1 : ℝ) else 0), eval_diagPoly_eq]
  push_cast
  rw [hmul (k = (-1, 0, 0)), hmul (k = (-1, 1, 0)), hmul (k = (0, -1, 0)),
    hmul (k = (0, -1, 1)), hmul (k = (0, 0, -1)), hmul (k = (0, 0, 0)),
    hsd .aUp (-1, 1, 0) rfl, hsd .aQual (-1, 0, 0) rfl, hsd .aNqual (-1, 0, 0) rfl,
    hsd .bUp (0, -1, 1) rfl, hsd .bQual (0, -1, 0) rfl, hsd .bNqual (0, -1, 0) rfl,
    hsd .cQual (0, 0, -1) rfl, hsd .cNqual (0, 0, -1) rfl, hsd .dSlot (0, 0, 0) rfl]
  ring

private lemma list_sum_map_mul {α : Type*} (r : ℝ) (l : List α) (g : α → ℝ) :
    (l.map fun x ↦ r * g x).sum = r * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

private lemma foldl_offDiag_eval (q a b c d : ℤ) (k : ℤ × ℤ × ℤ) :
    (evalPoly4 (offDiagPoly q k) a b c d : ℝ) =
      (macroClassList.map fun m1 ↦ (macroClassList.map fun m2 ↦
        if distDelta m1 m2 = k then
          (evalLin4 (macroLin q m1) a b c d : ℝ) * (evalLin4 (macroLin q m2) a b c d : ℝ)
        else 0).sum).sum -
      (macroClassList.map fun m ↦
        if distDelta m m = k then (evalLin4 (macroLin q m) a b c d : ℝ) else 0).sum +
      (a : ℝ) * ((aSlotsSpec q).map fun (m1, s1, n1) ↦ ((aSlotsSpec q).map fun (m2, s2, n2) ↦
        ((n1 * n2 - (if m1 = m2 ∧ s1 = s2 then n1 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta m1 m2 (decide (s1 = s2)) = k then (1 : ℝ) else 0) -
           (if distDelta m1 m2 = k then (1 : ℝ) else 0))).sum).sum +
      (b : ℝ) * ((bSlotsSpec q).map fun (m1, n1) ↦ ((bSlotsSpec q).map fun (m2, n2) ↦
        ((n1 * n2 - (if m1 = m2 then n1 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta m1 m2 true = k then (1 : ℝ) else 0) -
           (if distDelta m1 m2 = k then (1 : ℝ) else 0))).sum).sum +
      (c : ℝ) * ((cSlotsSpec q).map fun (m1, n1) ↦ ((cSlotsSpec q).map fun (m2, n2) ↦
        ((n1 * n2 - (if m1 = m2 then n1 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta m1 m2 true = k then (1 : ℝ) else 0) -
           (if distDelta m1 m2 = k then (1 : ℝ) else 0))).sum).sum := by
  let sumProd := macroClassList.foldl (fun acc m1 ↦
    macroClassList.foldl (fun acc2 m2 ↦
      if distDelta m1 m2 = k then polyAdd acc2 (linMul (macroLin q m1) (macroLin q m2)) else acc2)
      acc) polyZero
  let subDiag := macroClassList.foldl (fun acc m ↦
    if distDelta m m = k then polySub acc (linToPoly (macroLin q m)) else acc) sumProd
  let stepA : MacroClass × Bool × ℤ → Poly4 → Poly4 := fun (m1, s1, n1) acc ↦
    (aSlotsSpec q).foldl (fun acc2 (m2, s2, n2) ↦
      let pairs := n1 * n2 - (if m1 = m2 ∧ s1 = s2 then n1 else 0)
      let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0⟩ else acc2
      if sameBlockDelta m1 m2 (decide (s1 = s2)) = k then
        polyAdd p1 ⟨0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) acc
  let corrA := (aSlotsSpec q).foldl (fun acc p1 ↦ stepA p1 acc) subDiag
  let stepB : MacroClass × ℤ → Poly4 → Poly4 := fun (m1, n1) acc ↦
    (bSlotsSpec q).foldl (fun acc2 (m2, n2) ↦
      let pairs := n1 * n2 - (if m1 = m2 then n1 else 0)
      let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0⟩ else acc2
      if sameBlockDelta m1 m2 true = k then
        polyAdd p1 ⟨0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) acc
  let corrB := (bSlotsSpec q).foldl (fun acc p1 ↦ stepB p1 acc) corrA
  let stepC : MacroClass × ℤ → Poly4 → Poly4 := fun (m1, n1) acc ↦
    (cSlotsSpec q).foldl (fun acc2 (m2, n2) ↦
      let pairs := n1 * n2 - (if m1 = m2 then n1 else 0)
      let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, 0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0⟩ else acc2
      if sameBlockDelta m1 m2 true = k then
        polyAdd p1 ⟨0, 0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) acc
  have hf_sumProd : ∀ m1 acc,
      (evalPoly4 (macroClassList.foldl (fun acc2 m2 ↦
        if distDelta m1 m2 = k then polyAdd acc2 (linMul (macroLin q m1) (macroLin q m2))
        else acc2) acc) a b c d : ℝ) =
      evalPoly4 acc a b c d + (macroClassList.map fun m2 ↦
        if distDelta m1 m2 = k then
          (evalLin4 (macroLin q m1) a b c d : ℝ) * (evalLin4 (macroLin q m2) a b c d : ℝ)
        else 0).sum := fun m1 acc ↦ foldl_poly_eval _ _ _ a b c d (fun m2 acc2 ↦ by
    by_cases hd : distDelta m1 m2 = k
    · simp only [hd, ↓reduceIte, eval_polyAdd, eval_linMul, Int.cast_add, Int.cast_mul]
    · simp only [hd, ↓reduceIte, add_zero]) acc
  have hf_A_in (m1 : MacroClass) (s1 : Bool) (n1 : ℤ) : ∀ p2 acc2,
      (evalPoly4 (let (m2, s2, n2) := p2
        let pairs := n1 * n2 - (if m1 = m2 ∧ s1 = s2 then n1 else 0)
        let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0⟩ else acc2
        if sameBlockDelta m1 m2 (decide (s1 = s2)) = k then
          polyAdd p1 ⟨0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) a b c d : ℝ) =
      evalPoly4 acc2 a b c d + (a : ℝ) *
        (((n1 * p2.2.2 - (if m1 = p2.1 ∧ s1 = p2.2.1 then n1 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta m1 p2.1 (decide (s1 = p2.2.1)) = k then (1 : ℝ) else 0) -
           (if distDelta m1 p2.1 = k then (1 : ℝ) else 0))) := by
    rintro ⟨m2, s2, n2⟩ acc2; dsimp only
    have hev (t : ℤ) : evalPoly4 ⟨0, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ a b c d = t * a := by
      simp [evalPoly4]
    by_cases hd : distDelta m1 m2 = k <;> by_cases hs : sameBlockDelta m1 m2 (decide (s1 = s2)) = k
    · simp only [hd, hs, ↓reduceIte, eval_polyAdd, eval_polySub, Int.cast_add, Int.cast_sub, hev]
      push_cast; ring
    · simp only [hd, hs, ↓reduceIte, eval_polySub, Int.cast_sub, hev]; push_cast; ring
    · simp only [hd, hs, ↓reduceIte, eval_polyAdd, Int.cast_add, hev]; push_cast; ring
    · simp only [hd, hs, ↓reduceIte]; ring
  have hf_B_in (m1 : MacroClass) (n1 : ℤ) : ∀ p2 acc2,
      (evalPoly4 (let (m2, n2) := p2
        let pairs := n1 * n2 - (if m1 = m2 then n1 else 0)
        let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0⟩ else acc2
        if sameBlockDelta m1 m2 true = k then
          polyAdd p1 ⟨0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) a b c d : ℝ) =
      evalPoly4 acc2 a b c d + (b : ℝ) *
        (((n1 * p2.2 - (if m1 = p2.1 then n1 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta m1 p2.1 true = k then (1 : ℝ) else 0) -
           (if distDelta m1 p2.1 = k then (1 : ℝ) else 0))) := by
    rintro ⟨m2, n2⟩ acc2; dsimp only
    have hev (t : ℤ) : evalPoly4 ⟨0, 0, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ a b c d = t * b := by
      simp [evalPoly4]
    by_cases hd : distDelta m1 m2 = k <;> by_cases hs : sameBlockDelta m1 m2 true = k
    · simp only [hd, hs, ↓reduceIte, eval_polyAdd, eval_polySub, Int.cast_add, Int.cast_sub, hev]
      push_cast; ring
    · simp only [hd, hs, ↓reduceIte, eval_polySub, Int.cast_sub, hev]; push_cast; ring
    · simp only [hd, hs, ↓reduceIte, eval_polyAdd, Int.cast_add, hev]; push_cast; ring
    · simp only [hd, hs, ↓reduceIte]; ring
  have hf_C_in (m1 : MacroClass) (n1 : ℤ) : ∀ p2 acc2,
      (evalPoly4 (let (m2, n2) := p2
        let pairs := n1 * n2 - (if m1 = m2 then n1 else 0)
        let p1 := if distDelta m1 m2 = k then polySub acc2 ⟨0, 0, 0, pairs, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0⟩ else acc2
        if sameBlockDelta m1 m2 true = k then
          polyAdd p1 ⟨0, 0, 0, pairs, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else p1) a b c d : ℝ) =
      evalPoly4 acc2 a b c d + (c : ℝ) *
        (((n1 * p2.2 - (if m1 = p2.1 then n1 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta m1 p2.1 true = k then (1 : ℝ) else 0) -
           (if distDelta m1 p2.1 = k then (1 : ℝ) else 0))) := by
    rintro ⟨m2, n2⟩ acc2; dsimp only
    have hev (t : ℤ) : evalPoly4 ⟨0, 0, 0, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ a b c d = t * c := by
      simp [evalPoly4]
    by_cases hd : distDelta m1 m2 = k <;> by_cases hs : sameBlockDelta m1 m2 true = k
    · simp only [hd, hs, ↓reduceIte, eval_polyAdd, eval_polySub, Int.cast_add, Int.cast_sub, hev]
      push_cast; ring
    · simp only [hd, hs, ↓reduceIte, eval_polySub, Int.cast_sub, hev]; push_cast; ring
    · simp only [hd, hs, ↓reduceIte, eval_polyAdd, Int.cast_add, hev]; push_cast; ring
    · simp only [hd, hs, ↓reduceIte]; ring
  have h1 : (evalPoly4 sumProd a b c d : ℝ) = (macroClassList.map fun m1 ↦
      (macroClassList.map fun m2 ↦ if distDelta m1 m2 = k then
        (evalLin4 (macroLin q m1) a b c d : ℝ) * (evalLin4 (macroLin q m2) a b c d : ℝ)
      else 0).sum).sum := by
    have hf := foldl_poly_eval macroClassList (fun m1 acc ↦ macroClassList.foldl (fun acc2 m2 ↦
      if distDelta m1 m2 = k then polyAdd acc2 (linMul (macroLin q m1) (macroLin q m2)) else acc2)
      acc) (fun m1 ↦ (macroClassList.map fun m2 ↦ if distDelta m1 m2 = k then
        (evalLin4 (macroLin q m1) a b c d : ℝ) * (evalLin4 (macroLin q m2) a b c d : ℝ)
      else 0).sum) a b c d (fun m1 acc ↦ hf_sumProd m1 acc) polyZero
    rw [hf, eval_polyZero, Int.cast_zero, zero_add]
  have h2 : (evalPoly4 subDiag a b c d : ℝ) = (evalPoly4 sumProd a b c d : ℝ) +
      (macroClassList.map fun m ↦
        -(if distDelta m m = k then (evalLin4 (macroLin q m) a b c d : ℝ) else 0)).sum :=
    foldl_poly_eval macroClassList (fun m acc ↦
      if distDelta m m = k then polySub acc (linToPoly (macroLin q m)) else acc)
      (fun m ↦ -(if distDelta m m = k then (evalLin4 (macroLin q m) a b c d : ℝ) else 0))
      a b c d (fun m acc ↦ by
        by_cases hd : distDelta m m = k
        · simp only [hd, ↓reduceIte, eval_polySub, eval_linToPoly, Int.cast_sub]; ring
        · simp only [hd, ↓reduceIte]; ring) sumProd
  have h3 : (evalPoly4 corrA a b c d : ℝ) = (evalPoly4 subDiag a b c d : ℝ) +
      ((aSlotsSpec q).map fun p1 ↦ (a : ℝ) * ((aSlotsSpec q).map fun (m2, s2, n2) ↦
        ((p1.2.2 * n2 - (if p1.1 = m2 ∧ p1.2.1 = s2 then p1.2.2 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta p1.1 m2 (decide (p1.2.1 = s2)) = k then (1 : ℝ) else 0) -
           (if distDelta p1.1 m2 = k then (1 : ℝ) else 0))).sum).sum :=
    foldl_poly_eval (aSlotsSpec q) stepA _ a b c d
      (fun ⟨m1, s1, n1⟩ acc ↦ by
        dsimp only [stepA]
        rw [foldl_poly_eval (aSlotsSpec q) _ _ a b c d (hf_A_in m1 s1 n1) acc, list_sum_map_mul])
      subDiag
  have h4 : (evalPoly4 corrB a b c d : ℝ) = (evalPoly4 corrA a b c d : ℝ) +
      ((bSlotsSpec q).map fun p1 ↦ (b : ℝ) * ((bSlotsSpec q).map fun (m2, n2) ↦
        ((p1.2 * n2 - (if p1.1 = m2 then p1.2 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta p1.1 m2 true = k then (1 : ℝ) else 0) -
           (if distDelta p1.1 m2 = k then (1 : ℝ) else 0))).sum).sum :=
    foldl_poly_eval (bSlotsSpec q) stepB _ a b c d
      (fun ⟨m1, n1⟩ acc ↦ by
        dsimp only [stepB]
        rw [foldl_poly_eval (bSlotsSpec q) _ _ a b c d (hf_B_in m1 n1) acc, list_sum_map_mul])
      corrA
  have h5 : (evalPoly4 (offDiagPoly q k) a b c d : ℝ) = (evalPoly4 corrB a b c d : ℝ) +
      ((cSlotsSpec q).map fun p1 ↦ (c : ℝ) * ((cSlotsSpec q).map fun (m2, n2) ↦
        ((p1.2 * n2 - (if p1.1 = m2 then p1.2 else 0) : ℤ) : ℝ) *
          ((if sameBlockDelta p1.1 m2 true = k then (1 : ℝ) else 0) -
           (if distDelta p1.1 m2 = k then (1 : ℝ) else 0))).sum).sum :=
    foldl_poly_eval (cSlotsSpec q) stepC _ a b c d
      (fun ⟨m1, n1⟩ acc ↦ by
        dsimp only [stepC]
        rw [foldl_poly_eval (cSlotsSpec q) _ _ a b c d (hf_C_in m1 n1) acc, list_sum_map_mul])
      corrB
  have hneg : (macroClassList.map fun m ↦
      -(if distDelta m m = k then (evalLin4 (macroLin q m) a b c d : ℝ) else 0)).sum =
      -(macroClassList.map fun m ↦
        if distDelta m m = k then (evalLin4 (macroLin q m) a b c d : ℝ) else 0).sum := by
    rw [macroClassList_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [h5, h4, h3, h2, h1, hneg, list_sum_map_mul (a : ℝ), list_sum_map_mul (b : ℝ),
    list_sum_map_mul (c : ℝ)]
  simp only [← sub_eq_add_neg]

private lemma singleDelta_mem_keys28 (m : MacroClass) : singleDelta m ∈ keys28ABC := by
  cases m <;> decide

private lemma distDelta_mem_keys28 (m1 m2 : MacroClass) : distDelta m1 m2 ∈ keys28ABC := by
  cases m1 <;> cases m2 <;> decide

private lemma sameBlockDelta_A_mem_keys28 :
    ∀ m1 m2 : MacroClass, (m1 = .aUp ∨ m1 = .aQual ∨ m1 = .aNqual) →
      (m2 = .aUp ∨ m2 = .aQual ∨ m2 = .aNqual) →
      ∀ sd : Bool, sameBlockDelta m1 m2 sd ∈ keys28ABC := by
  intro m1 m2 h1 h2 sd
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> cases sd <;> decide

private lemma sameBlockDelta_B_mem_keys28 :
    ∀ m1 m2 : MacroClass, (m1 = .bUp ∨ m1 = .bQual ∨ m1 = .bNqual) →
      (m2 = .bUp ∨ m2 = .bQual ∨ m2 = .bNqual) →
      sameBlockDelta m1 m2 true ∈ keys28ABC := by
  intro m1 m2 h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide

private lemma sameBlockDelta_C_mem_keys28 :
    ∀ m1 m2 : MacroClass, (m1 = .cQual ∨ m1 = .cNqual) → (m2 = .cQual ∨ m2 = .cNqual) →
      sameBlockDelta m1 m2 true ∈ keys28ABC := by
  intro m1 m2 h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private lemma keys28ABC_nodup : keys28ABC.Nodup := by decide

private lemma deltaABC_diag_mem_keys28 (mode : CMode) (h : ForwardHistory n) (i : Fin n) :
    deltaABC mode h i i ∈ keys28ABC := by
  obtain ⟨u, rfl⟩ := (embedB_bijective mode h).2 i
  rw [deltaABC_embedB_diag]; exact singleDelta_mem_keys28 _

private lemma deltaABC_ne_mem_keys28 (mode : CMode) (h : ForwardHistory n) {i j : Fin n}
    (hij : i ≠ j) : deltaABC mode h i j ∈ keys28ABC := by
  obtain ⟨u1, rfl⟩ := (embedB_bijective mode h).2 i
  obtain ⟨u2, rfl⟩ := (embedB_bijective mode h).2 j
  have hne : u1 ≠ u2 := fun hEq ↦ hij (congrArg (embedB mode h) hEq)
  rw [deltaABC_embedB_ne mode h hne]
  by_cases hsame : blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true
  · simp only [eq_true hsame, ↓reduceIte]
    rcases u1 with ⟨⟨x1, s1⟩ | ⟨y1, s1⟩ | ⟨z1, t1⟩⟩ | d1 <;>
      rcases u2 with ⟨⟨x2, s2⟩ | ⟨y2, s2⟩ | ⟨z2, t2⟩⟩ | d2 <;>
      simp only [blockOfB_a, blockOfB_b, blockOfB_c, blockOfB_eq_none_of_d,
        Option.isSome_some, Option.isSome_none, Option.some.injEq, reduceCtorEq,
        and_true, and_false, Bool.false_eq_true] at hsame
    · rw [macroOfB_a, macroOfB_a]
      have hmA (s : ASlot mode) :
          macroOfA s = .aUp ∨ macroOfA s = .aQual ∨ macroOfA s = .aNqual := by
        rcases s with _ | _ | (_ | _) <;>
          simp [macroOfA_inl, macroOfA_inr_inl, macroOfA_inr_inr, macroOfTrid_inl, macroOfTrid_inr]
      exact sameBlockDelta_A_mem_keys28 _ _ (hmA s1) (hmA s2) _
    · exact absurd hsame (disj_ab x1 y2)
    · exact absurd hsame (disj_ac (x := x1) (z := z2))
    · exact absurd hsame.symm (disj_ab x2 y1)
    · rw [macroOfB_b, macroOfB_b, sameBlockDelta_bSlot y1 y2 hsame]
      have hmB (s : BSlot mode) :
          macroOfBSlot s = .bUp ∨ macroOfBSlot s = .bQual ∨ macroOfBSlot s = .bNqual := by
        rcases s with _ | (_ | _) <;>
          simp [macroOfBSlot_inl, macroOfBSlot_inr, macroOfTrid_inl, macroOfTrid_inr]
      exact sameBlockDelta_B_mem_keys28 _ _ (hmB s1) (hmB s2)
    · exact absurd hsame (disj_bc (y := y1) (z := z2))
    · exact absurd hsame.symm (disj_ac (x := x2) (z := z1))
    · exact absurd hsame.symm (disj_bc (y := y2) (z := z1))
    · rw [macroOfB_c, macroOfB_c]
      have hmC (t : CSlot mode) :
          macroOfTrid MacroClass.cQual .cNqual t = .cQual ∨
            macroOfTrid MacroClass.cQual .cNqual t = .cNqual := by
        rcases t with _ | _ <;> simp [macroOfTrid_inl, macroOfTrid_inr]
      have heq : sameBlockDelta (macroOfTrid .cQual .cNqual t1) (macroOfTrid .cQual .cNqual t2)
          (decide (upSide (.inl (.inr (.inr (z1, t1)))) =
            upSide (.inl (.inr (.inr (z2, t2)))))) =
          sameBlockDelta (macroOfTrid .cQual .cNqual t1) (macroOfTrid .cQual .cNqual t2) true := by
        simp [upSide_c]
      rw [heq]; exact sameBlockDelta_C_mem_keys28 _ _ (hmC t1) (hmC t2)
  · simp only [eq_false hsame, ↓reduceIte]
    exact distDelta_mem_keys28 _ _

private def upSideA : {mode : CMode} → ASlot mode → Option (Fin 2)
  | _, .inl _ => some 0 | _, .inr (.inl _) => some 1 | _, .inr (.inr _) => none

private def corrAInt (mode : CMode) (k : ℤ × ℤ × ℤ) : ℤ :=
  ∑ s1 : ASlot mode, ∑ s2 : ASlot mode, if s1 = s2 then 0 else
    (if sameBlockDelta (macroOfA s1) (macroOfA s2) (decide (upSideA s1 = upSideA s2)) = k
       then 1 else 0) - (if distDelta (macroOfA s1) (macroOfA s2) = k then 1 else 0)

private def corrASpecInt (q : ℤ) (k : ℤ × ℤ × ℤ) : ℤ :=
  ((aSlotsSpec q).map fun (m1, s1, n1) ↦ ((aSlotsSpec q).map fun (m2, s2, n2) ↦
    (n1 * n2 - (if m1 = m2 ∧ s1 = s2 then n1 else 0)) *
      ((if sameBlockDelta m1 m2 (decide (s1 = s2)) = k then 1 else 0) -
       (if distDelta m1 m2 = k then 1 else 0))).sum).sum

private def corrBInt (mode : CMode) (k : ℤ × ℤ × ℤ) : ℤ :=
  ∑ s1 : BSlot mode, ∑ s2 : BSlot mode, if s1 = s2 then 0 else
    (if sameBlockDelta (macroOfBSlot s1) (macroOfBSlot s2) true = k then 1 else 0) -
    (if distDelta (macroOfBSlot s1) (macroOfBSlot s2) = k then 1 else 0)

private def corrBSpecInt (q : ℤ) (k : ℤ × ℤ × ℤ) : ℤ :=
  ((bSlotsSpec q).map fun (m1, n1) ↦ ((bSlotsSpec q).map fun (m2, n2) ↦
    (n1 * n2 - (if m1 = m2 then n1 else 0)) *
      ((if sameBlockDelta m1 m2 true = k then 1 else 0) -
       (if distDelta m1 m2 = k then 1 else 0))).sum).sum

private def corrCInt (mode : CMode) (k : ℤ × ℤ × ℤ) : ℤ :=
  ∑ t1 : CSlot mode, ∑ t2 : CSlot mode, if t1 = t2 then 0 else
    (if sameBlockDelta (macroOfTrid .cQual .cNqual t1) (macroOfTrid .cQual .cNqual t2) true = k
       then 1 else 0) -
    (if distDelta (macroOfTrid .cQual .cNqual t1) (macroOfTrid .cQual .cNqual t2) = k
       then 1 else 0)

private def corrCSpecInt (q : ℤ) (k : ℤ × ℤ × ℤ) : ℤ :=
  ((cSlotsSpec q).map fun (m1, n1) ↦ ((cSlotsSpec q).map fun (m2, n2) ↦
    (n1 * n2 - (if m1 = m2 then n1 else 0)) *
      ((if sameBlockDelta m1 m2 true = k then 1 else 0) -
       (if distDelta m1 m2 = k then 1 else 0))).sum).sum

private lemma corrAInt_eq_spec (mode : CMode) {k : ℤ × ℤ × ℤ} (hk : k ∈ keys28ABC) :
    corrAInt mode k = corrASpecInt (qualCount mode) k := by
  cases mode <;> revert k hk <;> decide

private lemma corrBInt_eq_spec (mode : CMode) {k : ℤ × ℤ × ℤ} (hk : k ∈ keys28ABC) :
    corrBInt mode k = corrBSpecInt (qualCount mode) k := by
  cases mode <;> revert k hk <;> decide

private lemma corrCInt_eq_spec (mode : CMode) {k : ℤ × ℤ × ℤ} (hk : k ∈ keys28ABC) :
    corrCInt mode k = corrCSpecInt (qualCount mode) k := by
  cases mode <;> revert k hk <;> decide

private lemma sum_list_map_cast {α : Type*} (l : List α) (f : α → ℤ) :
    ((l.map f).sum : ℝ) = (l.map fun x ↦ (f x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih]

private lemma sum_step_diag_indicator (mode : CMode) (h : ForwardHistory n)
    (k : ℤ × ℤ × ℤ) :
    (∑ i : Fin n, if deltaABC mode h i i = k then (1 : ℝ) else 0) =
      (evalPoly4 (diagPoly k) (countOverlapC mode h) (countNonOverlapC mode h) (cCount mode h)
        #(dSet mode h) : ℝ) := by
  rw [← (embedB_bijective mode h).sum_comp]
  simp only [deltaABC_embedB_diag]
  exact sum_macro_diag_eval mode h k

private lemma sum_single_ite {α β : Type} [Fintype α] [Fintype β] (x1 : α)
    (d : ∀ x2 : α, Decidable (x1 = x2)) (g : β → ℝ) :
    (∑ x2 : α, ∑ s2 : β, @ite ℝ (x1 = x2) (d x2) (g s2) 0) = ∑ s2 : β, g s2 := by
  rw [Finset.sum_eq_single x1 (fun x2 _ hx2 ↦ by
      have hne : ¬(x1 = x2) := hx2.symm; simp [hne])
    (fun hm ↦ absurd (Finset.mem_univ x1) hm)]
  simp

private lemma sum_step_offDiag_indicator (mode : CMode) (h : ForwardHistory n)
    {k : ℤ × ℤ × ℤ} (hk : k ∈ keys28ABC) :
    (∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else if deltaABC mode h i j = k then 1 else 0) =
      (evalPoly4 (offDiagPoly (qualCount mode) k) (countOverlapC mode h)
        (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) := by
  classical
  rw [← (embedB_bijective mode h).sum_comp]
  have hinner (u1 : BlockRole mode h) :
      (∑ j : Fin n, if embedB mode h u1 = j then (0 : ℝ)
        else if deltaABC mode h (embedB mode h u1) j = k then 1 else 0) =
      ∑ u2 : BlockRole mode h, if u1 = u2 then (0 : ℝ)
        else if deltaABC mode h (embedB mode h u1) (embedB mode h u2) = k then 1 else 0 := by
    rw [← (embedB_bijective mode h).sum_comp]
    refine Finset.sum_congr rfl fun u2 _ ↦ ?_
    simp [(embedB_bijective mode h).1.eq_iff]
  simp_rw [hinner]
  have hrewrite :
      (∑ u1 : BlockRole mode h, ∑ u2 : BlockRole mode h, if u1 = u2 then (0 : ℝ)
        else if deltaABC mode h (embedB mode h u1) (embedB mode h u2) = k then 1 else 0) =
      ((∑ u1 : BlockRole mode h, ∑ u2 : BlockRole mode h,
          if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0) -
        ∑ u : BlockRole mode h,
          if distDelta (macroOfB u) (macroOfB u) = k then (1 : ℝ) else 0) +
      ∑ u1 : BlockRole mode h, ∑ u2 : BlockRole mode h,
        if u1 ≠ u2 ∧ blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true then
          ((if sameBlockDelta (macroOfB u1) (macroOfB u2) (decide (upSide u1 = upSide u2)) = k
              then (1 : ℝ) else 0) -
           (if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0))
        else 0 := by
    have hsplit_u (u1 u2 : BlockRole mode h) :
        (if u1 = u2 then (0 : ℝ)
          else if deltaABC mode h (embedB mode h u1) (embedB mode h u2) = k then 1 else 0) =
        ((if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0) -
          (if u1 = u2 then if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0
           else 0)) +
        (if u1 ≠ u2 ∧ blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true then
          ((if sameBlockDelta (macroOfB u1) (macroOfB u2) (decide (upSide u1 = upSide u2)) = k
              then (1 : ℝ) else 0) -
           (if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0))
        else 0) := by
      by_cases heq : u1 = u2
      · simp [heq]
      · simp only [heq, ↓reduceIte, deltaABC_embedB_ne mode h heq, ne_eq, not_false_eq_true,
          true_and]
        by_cases hsame : blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true
        · simp only [eq_true hsame, ↓reduceIte]; ring
        · simp only [eq_false hsame, ↓reduceIte]; ring
    simp_rw [hsplit_u, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdiag_drop :
        (∑ x : BlockRole mode h, ∑ x_1 : BlockRole mode h,
          if x = x_1 then if distDelta (macroOfB x) (macroOfB x_1) = k then (1 : ℝ) else 0
          else 0) =
        ∑ u : BlockRole mode h,
          if distDelta (macroOfB u) (macroOfB u) = k then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag_drop]
  rw [hrewrite, foldl_offDiag_eval]
  have hprod_eq :
      (∑ u1 : BlockRole mode h, ∑ u2 : BlockRole mode h,
          if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0) =
      (macroClassList.map fun m1 ↦ (macroClassList.map fun m2 ↦
        if distDelta m1 m2 = k then
          (evalLin4 (macroLin (qualCount mode) m1) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
          (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ)
        else 0).sum).sum := by
    have hinner2 (u1 : BlockRole mode h) :
        (∑ u2 : BlockRole mode h,
          if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0) =
        (macroClassList.map fun m2 ↦
          (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
          (if distDelta (macroOfB u1) m2 = k then (1 : ℝ) else 0)).sum :=
      sum_macro_evalLin mode h (fun m2 ↦ if distDelta (macroOfB u1) m2 = k then (1 : ℝ) else 0)
    simp_rw [hinner2]
    have hcomm_list (l : List MacroClass) (g : BlockRole mode h → MacroClass → ℝ) :
        (∑ x : BlockRole mode h, (l.map fun m ↦ g x m).sum) =
          (l.map fun m ↦ ∑ x : BlockRole mode h, g x m).sum := by
      induction l with
      | nil => simp
      | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
    rw [hcomm_list]
    have h1 :
        (macroClassList.map fun m2 ↦ ∑ x : BlockRole mode h,
          (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
          (if distDelta (macroOfB x) m2 = k then 1 else 0)).sum =
        (macroClassList.map fun m1 ↦
          (evalLin4 (macroLin (qualCount mode) m1) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
          (macroClassList.map fun m2 ↦
            (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
              (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
            (if distDelta m1 m2 = k then 1 else 0)).sum).sum := by
      rw [← hcomm_list]
      exact sum_macro_evalLin mode h (fun m1 ↦ (macroClassList.map fun m2 ↦
        (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
        (if distDelta m1 m2 = k then 1 else 0)).sum)
    rw [h1]
    congr 1; apply List.map_congr_left; intro m1 _
    have hmul_l (l : List MacroClass) (c0 : ℝ) :
        c0 * (l.map fun m2 ↦ (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
          (if distDelta m1 m2 = k then 1 else 0)).sum =
        (l.map fun m2 ↦ if distDelta m1 m2 = k then
          c0 * (evalLin4 (macroLin (qualCount mode) m2) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ)
        else 0).sum := by
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, ← ih]
        by_cases hd_k : distDelta m1 hd = k <;> simp [hd_k]
    exact hmul_l macroClassList _
  have hdiag_eq :
      (∑ u : BlockRole mode h,
        if distDelta (macroOfB u) (macroOfB u) = k then (1 : ℝ) else 0) =
      (macroClassList.map fun m ↦
        if distDelta m m = k then
          (evalLin4 (macroLin (qualCount mode) m) (countOverlapC mode h)
            (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ)
        else 0).sum := by
    rw [sum_macro_evalLin mode h (fun m ↦ if distDelta m m = k then (1 : ℝ) else 0)]
    congr 1; apply List.map_congr_left; intro m _
    by_cases hm : distDelta m m = k <;> simp [hm]
  have hsame_eq :
      (∑ u1 : BlockRole mode h, ∑ u2 : BlockRole mode h,
        if u1 ≠ u2 ∧ blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true then
          ((if sameBlockDelta (macroOfB u1) (macroOfB u2) (decide (upSide u1 = upSide u2)) = k
              then (1 : ℝ) else 0) -
           (if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0))
        else 0) =
      (countOverlapC mode h : ℝ) * ((aSlotsSpec (qualCount mode)).map fun (m1, s1, n1) ↦
        ((aSlotsSpec (qualCount mode)).map fun (m2, s2, n2) ↦
          ((n1 * n2 - (if m1 = m2 ∧ s1 = s2 then n1 else 0) : ℤ) : ℝ) *
            ((if sameBlockDelta m1 m2 (decide (s1 = s2)) = k then (1 : ℝ) else 0) -
             (if distDelta m1 m2 = k then (1 : ℝ) else 0))).sum).sum +
      (countNonOverlapC mode h : ℝ) * ((bSlotsSpec (qualCount mode)).map fun (m1, n1) ↦
        ((bSlotsSpec (qualCount mode)).map fun (m2, n2) ↦
          ((n1 * n2 - (if m1 = m2 then n1 else 0) : ℤ) : ℝ) *
            ((if sameBlockDelta m1 m2 true = k then (1 : ℝ) else 0) -
             (if distDelta m1 m2 = k then (1 : ℝ) else 0))).sum).sum +
      (cCount mode h : ℝ) * ((cSlotsSpec (qualCount mode)).map fun (m1, n1) ↦
        ((cSlotsSpec (qualCount mode)).map fun (m2, n2) ↦
          ((n1 * n2 - (if m1 = m2 then n1 else 0) : ℤ) : ℝ) *
            ((if sameBlockDelta m1 m2 true = k then (1 : ℝ) else 0) -
             (if distDelta m1 m2 = k then (1 : ℝ) else 0))).sum).sum := by
    let term (u1 u2 : BlockRole mode h) : ℝ :=
      if u1 ≠ u2 ∧ blockOfB u1 = blockOfB u2 ∧ (blockOfB u1).isSome = true then
        ((if sameBlockDelta (macroOfB u1) (macroOfB u2) (decide (upSide u1 = upSide u2)) = k
            then (1 : ℝ) else 0) -
         (if distDelta (macroOfB u1) (macroOfB u2) = k then (1 : ℝ) else 0))
      else 0
    change (∑ u1 : BlockRole mode h, ∑ u2 : BlockRole mode h, term u1 u2) = _
    have hD1 (u1 : BlockRole mode h) (d2 : dSet mode h) : term u1 (.inr d2) = 0 := by
      dsimp only [term]; rw [ite_eq_right_iff]; rintro ⟨_, h1, h2⟩
      rw [blockOfB_eq_none_of_d] at h1; rw [h1] at h2; cases h2
    have hD2 (d1 : dSet mode h) (u2 : BlockRole mode h) : term (.inr d1) u2 = 0 := by
      simp [term, blockOfB_eq_none_of_d]
    have hAB (x : aSet mode h) (s1 : ASlot mode) (y : bSet mode h) (s2 : BSlot mode) :
        term (.inl (.inl (x, s1))) (.inl (.inr (.inl (y, s2)))) = 0 := by
      simp [term, blockOfB_a, blockOfB_b, disj_ab x y]
    have hBA (y : bSet mode h) (s1 : BSlot mode) (x : aSet mode h) (s2 : ASlot mode) :
        term (.inl (.inr (.inl (y, s1)))) (.inl (.inl (x, s2))) = 0 := by
      simp [term, blockOfB_a, blockOfB_b, (disj_ab x y).symm]
    have hAC (x : aSet mode h) (s1 : ASlot mode) (z : cSet mode h) (t2 : CSlot mode) :
        term (.inl (.inl (x, s1))) (.inl (.inr (.inr (z, t2)))) = 0 := by
      simp only [term, blockOfB_a, blockOfB_c, Option.isSome_some, Option.some.injEq, and_true,
        ite_eq_right_iff, and_imp]
      intro _ hEq; exact absurd hEq (disj_ac (x := x) (z := z))
    have hCA (z : cSet mode h) (t1 : CSlot mode) (x : aSet mode h) (s2 : ASlot mode) :
        term (.inl (.inr (.inr (z, t1)))) (.inl (.inl (x, s2))) = 0 := by
      simp only [term, blockOfB_a, blockOfB_c, Option.isSome_some, Option.some.injEq, and_true,
        ite_eq_right_iff, and_imp]
      intro _ hEq; exact absurd hEq.symm (disj_ac (x := x) (z := z))
    have hBC (y : bSet mode h) (s1 : BSlot mode) (z : cSet mode h) (t2 : CSlot mode) :
        term (.inl (.inr (.inl (y, s1)))) (.inl (.inr (.inr (z, t2)))) = 0 := by
      simp only [term, blockOfB_b, blockOfB_c, Option.isSome_some, Option.some.injEq, and_true,
        ite_eq_right_iff, and_imp]
      intro _ hEq; exact absurd hEq (disj_bc (y := y) (z := z))
    have hCB (z : cSet mode h) (t1 : CSlot mode) (y : bSet mode h) (s2 : BSlot mode) :
        term (.inl (.inr (.inr (z, t1)))) (.inl (.inr (.inl (y, s2)))) = 0 := by
      simp only [term, blockOfB_b, blockOfB_c, Option.isSome_some, Option.some.injEq, and_true,
        ite_eq_right_iff, and_imp]
      intro _ hEq; exact absurd hEq.symm (disj_bc (y := y) (z := z))
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type, hD1, hD2, hAB, hBA, hAC, hCA, hBC, hCB,
      Finset.sum_const_zero, add_zero, zero_add]
    simp only [Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have ite_congr_eq {a b : ℤ × ℤ × ℤ} (hab : a = b) :
        (if a = k then (1 : ℝ) else 0) = if b = k then 1 else 0 := by
      subst hab; rfl
    have sumA :
        (∑ x1 : aSet mode h, ∑ s1 : ASlot mode, ∑ x2 : aSet mode h, ∑ s2 : ASlot mode,
          term (.inl (.inl (x1, s1))) (.inl (.inl (x2, s2)))) =
        (countOverlapC mode h : ℝ) * (corrAInt mode k : ℝ) := by
      have htermA (x1 x2 : aSet mode h) (s1 s2 : ASlot mode) :
          term (.inl (.inl (x1, s1))) (.inl (.inl (x2, s2))) =
          if x1 = x2 then if s1 = s2 then (0 : ℝ) else
            ((if sameBlockDelta (macroOfA s1) (macroOfA s2) (decide (upSideA s1 = upSideA s2)) = k
                then (1 : ℝ) else 0) -
             (if distDelta (macroOfA s1) (macroOfA s2) = k then (1 : ℝ) else 0))
          else 0 := by
        by_cases hx : x1 = x2
        · subst hx
          have hup1 : upSide (mode := mode) (h := h) (.inl (.inl (x1, s1))) = upSideA s1 := by
            rcases s1 with _ | _ | _ <;> rfl
          have hup2 : upSide (mode := mode) (h := h) (.inl (.inl (x1, s2))) = upSideA s2 := by
            rcases s2 with _ | _ | _ <;> rfl
          by_cases hs : s1 = s2
          · simp [term, hs]
          · have h1 := ite_congr_eq (show sameBlockDelta
                (macroOfB (mode := mode) (h := h) (.inl (.inl (x1, s1))))
                (macroOfB (mode := mode) (h := h) (.inl (.inl (x1, s2))))
                (decide (upSide (mode := mode) (h := h) (.inl (.inl (x1, s1))) =
                  upSide (mode := mode) (h := h) (.inl (.inl (x1, s2))))) =
                sameBlockDelta (macroOfA s1) (macroOfA s2) (decide (upSideA s1 = upSideA s2)) from
                by rw [macroOfB_a, macroOfB_a, hup1, hup2])
            have h2 := ite_congr_eq (show distDelta
                (macroOfB (mode := mode) (h := h) (.inl (.inl (x1, s1))))
                (macroOfB (mode := mode) (h := h) (.inl (.inl (x1, s2)))) =
                distDelta (macroOfA s1) (macroOfA s2) from rfl)
            have hc : (.inl (.inl (x1, s1)) : BlockRole mode h) ≠ .inl (.inl (x1, s2)) ∧
                blockOfB (mode := mode) (h := h) (.inl (.inl (x1, s1))) =
                  blockOfB (mode := mode) (h := h) (.inl (.inl (x1, s2))) ∧
                (blockOfB (mode := mode) (h := h) (.inl (.inl (x1, s1)))).isSome = true :=
              ⟨by simp [hs], by rw [blockOfB_a, blockOfB_a], by rw [blockOfB_a]; rfl⟩
            dsimp only [term]
            simp only [eq_true hc, hs, ↓reduceIte, h1, h2]
        · have hx1 : x1.1 ≠ x2.1 := fun hc ↦ hx (Subtype.ext hc)
          simp [term, hx, hx1, blockOfB_a]
      simp_rw [htermA]
      rw [Finset.sum_congr rfl fun x1 _ ↦ Finset.sum_congr rfl fun s1 _ ↦
        sum_single_ite x1 _ _]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_aSet, nsmul_eq_mul,
        corrAInt, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_sub, Int.cast_one]
    have sumB :
        (∑ y1 : bSet mode h, ∑ s1 : BSlot mode, ∑ y2 : bSet mode h, ∑ s2 : BSlot mode,
          term (.inl (.inr (.inl (y1, s1)))) (.inl (.inr (.inl (y2, s2))))) =
        (countNonOverlapC mode h : ℝ) * (corrBInt mode k : ℝ) := by
      have htermB (y1 y2 : bSet mode h) (s1 s2 : BSlot mode) :
          term (.inl (.inr (.inl (y1, s1)))) (.inl (.inr (.inl (y2, s2)))) =
          if y1 = y2 then if s1 = s2 then (0 : ℝ) else
            ((if sameBlockDelta (macroOfBSlot s1) (macroOfBSlot s2) true = k
                then (1 : ℝ) else 0) -
             (if distDelta (macroOfBSlot s1) (macroOfBSlot s2) = k then (1 : ℝ) else 0))
          else 0 := by
        by_cases hy : y1 = y2
        · subst hy
          by_cases hs : s1 = s2
          · simp [term, hs]
          · have hsb := sameBlockDelta_bSlot y1 y1 rfl s1 s2
            have h1 := ite_congr_eq (show sameBlockDelta
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s1)))))
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s2)))))
                (decide (upSide (mode := mode) (h := h) (.inl (.inr (.inl (y1, s1)))) =
                  upSide (mode := mode) (h := h) (.inl (.inr (.inl (y1, s2)))))) =
                sameBlockDelta (macroOfBSlot s1) (macroOfBSlot s2) true from
                by rw [macroOfB_b, macroOfB_b, hsb])
            have h2 := ite_congr_eq (show distDelta
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s1)))))
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s2))))) =
                distDelta (macroOfBSlot s1) (macroOfBSlot s2) from rfl)
            have hc : (.inl (.inr (.inl (y1, s1))) : BlockRole mode h) ≠
                  .inl (.inr (.inl (y1, s2))) ∧
                blockOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s1)))) =
                  blockOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s2)))) ∧
                (blockOfB (mode := mode) (h := h) (.inl (.inr (.inl (y1, s1))))).isSome = true :=
              ⟨by simp [hs], by rw [blockOfB_b, blockOfB_b], by rw [blockOfB_b]; rfl⟩
            dsimp only [term]
            simp only [eq_true hc, hs, ↓reduceIte, h1, h2]
        · have hy1 : y1.1 ≠ y2.1 := fun hc ↦ hy (Subtype.ext hc)
          simp [term, hy, hy1, blockOfB_b]
      simp_rw [htermB]
      rw [Finset.sum_congr rfl fun y1 _ ↦ Finset.sum_congr rfl fun s1 _ ↦
        sum_single_ite y1 _ _]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_bSet, nsmul_eq_mul,
        corrBInt, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_sub, Int.cast_one]
    have sumC :
        (∑ z1 : cSet mode h, ∑ t1 : CSlot mode, ∑ z2 : cSet mode h, ∑ t2 : CSlot mode,
          term (.inl (.inr (.inr (z1, t1)))) (.inl (.inr (.inr (z2, t2))))) =
        (cCount mode h : ℝ) * (corrCInt mode k : ℝ) := by
      have htermC (z1 z2 : cSet mode h) (t1 t2 : CSlot mode) :
          term (.inl (.inr (.inr (z1, t1)))) (.inl (.inr (.inr (z2, t2)))) =
          if z1 = z2 then if t1 = t2 then (0 : ℝ) else
            ((if sameBlockDelta (macroOfTrid .cQual .cNqual t1)
                  (macroOfTrid .cQual .cNqual t2) true = k then (1 : ℝ) else 0) -
             (if distDelta (macroOfTrid .cQual .cNqual t1)
                  (macroOfTrid .cQual .cNqual t2) = k then (1 : ℝ) else 0))
          else 0 := by
        by_cases hz : z1 = z2
        · subst hz
          by_cases ht : t1 = t2
          · simp [term, ht]
          · have h1 := ite_congr_eq (show sameBlockDelta
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t1)))))
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t2)))))
                (decide (upSide (mode := mode) (h := h) (.inl (.inr (.inr (z1, t1)))) =
                  upSide (mode := mode) (h := h) (.inl (.inr (.inr (z1, t2)))))) =
                sameBlockDelta (macroOfTrid .cQual .cNqual t1)
                  (macroOfTrid .cQual .cNqual t2) true from rfl)
            have h2 := ite_congr_eq (show distDelta
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t1)))))
                (macroOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t2))))) =
                distDelta (macroOfTrid .cQual .cNqual t1)
                  (macroOfTrid .cQual .cNqual t2) from rfl)
            have hc : (.inl (.inr (.inr (z1, t1))) : BlockRole mode h) ≠
                  .inl (.inr (.inr (z1, t2))) ∧
                blockOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t1)))) =
                  blockOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t2)))) ∧
                (blockOfB (mode := mode) (h := h) (.inl (.inr (.inr (z1, t1))))).isSome = true :=
              ⟨by simp [ht], by rw [blockOfB_c, blockOfB_c], by rw [blockOfB_c]; rfl⟩
            dsimp only [term]
            simp only [eq_true hc, ht, ↓reduceIte, h1, h2]
        · have hz1 : z1.1 ≠ z2.1 := fun hc ↦ hz (Subtype.ext hc)
          simp [term, hz, hz1, blockOfB_c]
      simp_rw [htermC]
      rw [Finset.sum_congr rfl fun z1 _ ↦ Finset.sum_congr rfl fun t1 _ ↦
        sum_single_ite z1 _ _]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_cSet, nsmul_eq_mul,
        corrCInt, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_sub, Int.cast_one]
    rw [sumA, sumB, sumC, corrAInt_eq_spec mode hk, corrBInt_eq_spec mode hk,
      corrCInt_eq_spec mode hk]
    simp only [corrASpecInt, corrBSpecInt, corrCSpecInt, sum_list_map_cast]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [← add_assoc]
  rw [hprod_eq, hdiag_eq, hsame_eq]
  simp only [Int.cast_natCast, add_assoc]

private lemma indicator_sum_of_mem_nodup {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) (hnod : l.Nodup) (g : α → ℝ) :
    g x = (l.map fun k ↦ (if x = k then (1 : ℝ) else 0) * g k).sum := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.mem_cons] at hx
    simp only [List.nodup_cons] at hnod
    simp only [List.map_cons, List.sum_cons]
    by_cases hxhd : x = hd
    · subst hxhd
      have hzero : (tl.map fun k ↦ (if x = k then (1 : ℝ) else 0) * g k).sum = 0 := by
        refine List.sum_eq_zero fun r hr ↦ ?_
        rcases List.mem_map.mp hr with ⟨k, hk, rfl⟩
        have hne : x ≠ k := fun hEq ↦ hnod.1 (hEq ▸ hk)
        simp [hne]
      simp only [↓reduceIte, one_mul, hzero, add_zero]
    · simp only [hxhd, ↓reduceIte, zero_mul, zero_add]
      exact ih (hx.resolve_left hxhd) hnod.2

end FreqPart

open FreqPart

/-- **Diagonal (branching) step-transition sum** for any real-valued function of `(Δa, Δb, Δc)`. -/
theorem sum_step_diag_cCounts {n : ℕ} (mode : CMode) (h : ForwardHistory n) (f : ℤ × ℤ × ℤ → ℝ) :
    (∑ i : Fin n, f (deltaABC mode h i i)) =
      (keys28ABC.map fun k ↦
        (evalPoly4 (diagPoly k) (countOverlapC mode h) (countNonOverlapC mode h) (cCount mode h)
          #(dSet mode h) : ℝ) * f k).sum := by
  have hterm (i : Fin n) : f (deltaABC mode h i i) =
      (keys28ABC.map fun k ↦ (if deltaABC mode h i i = k then (1 : ℝ) else 0) * f k).sum :=
    indicator_sum_of_mem_nodup (deltaABC_diag_mem_keys28 mode h i) keys28ABC_nodup f
  simp_rw [hterm]
  have hcomm (l : List (ℤ × ℤ × ℤ)) (g : Fin n → (ℤ × ℤ × ℤ) → ℝ) :
      (∑ i : Fin n, (l.map fun k ↦ g i k).sum) = (l.map fun k ↦ ∑ i : Fin n, g i k).sum := by
    induction l with | nil => simp | cons hd tl ih => simp [Finset.sum_add_distrib, ih]
  rw [hcomm]
  congr 1; apply List.map_congr_left; intro k _
  rw [← Finset.sum_mul, sum_step_diag_indicator]

/-- **Off-diagonal (reticulation) step-transition sum** for any function of `(Δa, Δb, Δc)`. -/
theorem sum_step_offDiag_cCounts {n : ℕ} (mode : CMode) (h : ForwardHistory n)
    (f : ℤ × ℤ × ℤ → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else f (deltaABC mode h i j)) =
      (keys28ABC.map fun k ↦
        (evalPoly4 (offDiagPoly (qualCount mode) k) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) * f k).sum := by
  have hterm (i j : Fin n) :
      (if i = j then (0 : ℝ) else f (deltaABC mode h i j)) =
        (keys28ABC.map fun k ↦
          (if i = j then (0 : ℝ)
           else if deltaABC mode h i j = k then (1 : ℝ) else 0) * f k).sum := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact indicator_sum_of_mem_nodup (deltaABC_ne_mem_keys28 mode h hij) keys28ABC_nodup f
  simp_rw [hterm]
  have hcomm2 (l : List (ℤ × ℤ × ℤ)) (g : Fin n → Fin n → (ℤ × ℤ × ℤ) → ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, (l.map fun k ↦ g i j k).sum) =
        (l.map fun k ↦ ∑ i : Fin n, ∑ j : Fin n, g i j k).sum := by
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hcomm2]
  congr 1; apply List.map_congr_left; intro k hk
  simp_rw [← Finset.sum_mul]
  rw [sum_step_offDiag_indicator mode h hk]

/-- **Full one-step `(Y_n, X_n, T_n)` transition sum** over all `n^2` step choices
`p : Fin n × Fin n` expressed via the `28` reachable triples in `keys28ABC`. -/
theorem sum_step_yxt_cCounts {n : ℕ} (mode : CMode) (h : ForwardHistory n) (f : ℤ × ℤ × ℤ → ℝ) :
    (∑ p : Fin n × Fin n,
        f ((countOverlapC mode (h.step p) : ℤ) - countOverlapC mode h,
           (countC mode (h.step p) : ℤ) - countC mode h,
           (tridentCount (h.step p) : ℤ) - tridentCount h)) =
      (keys28ABC.map fun k ↦
        (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) * f (deltaYXT k)).sum := by
  have hdecomp :
      (∑ p : Fin n × Fin n,
          f ((countOverlapC mode (h.step p) : ℤ) - countOverlapC mode h,
             (countC mode (h.step p) : ℤ) - countC mode h,
             (tridentCount (h.step p) : ℤ) - tridentCount h)) =
        (∑ i : Fin n, f (deltaYXT (deltaABC mode h i i))) +
        (∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℝ) else f (deltaYXT (deltaABC mode h i j))) := by
    rw [Fintype.sum_prod_type]
    have hsplit (i : Fin n) :
        (∑ j : Fin n,
          f ((countOverlapC mode (h.step (i, j)) : ℤ) - countOverlapC mode h,
             (countC mode (h.step (i, j)) : ℤ) - countC mode h,
             (tridentCount (h.step (i, j)) : ℤ) - tridentCount h)) =
        f (deltaYXT (deltaABC mode h i i)) +
          ∑ j : Fin n, if i = j then (0 : ℝ) else f (deltaYXT (deltaABC mode h i j)) := by
      let g (j : Fin n) : ℝ :=
        f ((countOverlapC mode (h.step (i, j)) : ℤ) - countOverlapC mode h,
           (countC mode (h.step (i, j)) : ℤ) - countC mode h,
           (tridentCount (h.step (i, j)) : ℤ) - tridentCount h)
      have hg_ite (j : Fin n) :
          (if i = j then (0 : ℝ) else f (deltaYXT (deltaABC mode h i j))) =
            if j = i then 0 else g j := by
        by_cases hj : j = i
        · subst hj; simp
        · simp [Ne.symm hj, hj, g, deltaYXT_deltaABC]
      calc (∑ j : Fin n, g j)
        _ = (∑ j : Fin n, if j = i then g j else 0) +
              (∑ j : Fin n, if j = i then 0 else g j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]
        _ = g i + ∑ j : Fin n, if j = i then 0 else g j := by simp
        _ = f (deltaYXT (deltaABC mode h i i)) +
              ∑ j : Fin n, if i = j then (0 : ℝ) else f (deltaYXT (deltaABC mode h i j)) := by
          simp_rw [hg_ite, g, deltaYXT_deltaABC]
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hdecomp, sum_step_diag_cCounts mode h (fun k ↦ f (deltaYXT k)),
    sum_step_offDiag_cCounts mode h (fun k ↦ f (deltaYXT k))]
  have hsum_add (l : List (ℤ × ℤ × ℤ)) :
      (l.map fun k ↦ (evalPoly4 (diagPoly k) (countOverlapC mode h) (countNonOverlapC mode h)
        (cCount mode h) #(dSet mode h) : ℝ) * f (deltaYXT k)).sum +
      (l.map fun k ↦ (evalPoly4 (offDiagPoly (qualCount mode) k) (countOverlapC mode h)
        (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) * f (deltaYXT k)).sum =
      (l.map fun k ↦ (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
        (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) * f (deltaYXT k)).sum := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        stepPoly, eval_polyAdd, Int.cast_add, add_mul]
      linarith [ih]
  exact hsum_add keys28ABC

/-! ### 2. Polynomial Variable Change `(a, b, c, d) ↔ (Y, X, T, n)` and Mean Step Sums -/

namespace FreqPart

variable {n : ℕ}

/-- Expresses `cCount mode h` in `(T, X, Y)`:
`cCount mode h = tridentCount h - countC mode h + countOverlapC mode h` (correcting the printed
sign `f + e - d` on line 615 of `pattern-RTCN-sub.tex`). -/
theorem cCount_eq_sub_add (mode : CMode) (h : ForwardHistory n) :
    (cCount mode h : ℤ) = (tridentCount h : ℤ) - countC mode h + countOverlapC mode h := by
  have hc := countC_eq mode h
  have hs := countOverlapC_add_nonOverlapC_add_cCount mode h
  omega

/-- Expresses `countNonOverlapC mode h` in terms of `countC mode h` and `countOverlapC mode h`. -/
theorem countNonOverlapC_eq_sub (mode : CMode) (h : ForwardHistory n) :
    (countNonOverlapC mode h : ℤ) = (countC mode h : ℤ) - 2 * countOverlapC mode h := by
  have hc := countC_eq mode h; omega

/-- Expresses `#(dSet mode h)` directly in terms of `n`, `countC mode h`, and `tridentCount h`:
`d = n - 2 * X - 3 * T`. -/
theorem card_dSet_eq_sub (mode : CMode) (h : ForwardHistory n) :
    (#(dSet mode h) : ℤ) = (n : ℤ) - 2 * countC mode h - 3 * tridentCount h := by
  have hd := card_dSet mode h
  have hc := countC_eq mode h
  have hs := countOverlapC_add_nonOverlapC_add_cCount mode h
  have hle := seven_overlapC_add_five_nonOverlapC_le mode h
  omega

/-- Affine substitution of `(a, b, c, d) = (Y, X - 2Y, T - X + Y, n - 2X - 3T)` into a `Poly4`,
represented in `(Y, X, T, n)`. -/
@[expose] def substYXT (p : Poly4) : Poly4 :=
  { c := p.c
    x0 := p.x0 - 2 * p.x1 + p.x2
    x1 := p.x1 - p.x2 - 2 * p.x3
    x2 := p.x2 - 3 * p.x3
    x3 := p.x3
    x00 := p.x00 - 2 * p.x01 + p.x02 + 4 * p.x11 - 2 * p.x12 + p.x22
    x01 := p.x01 - p.x02 - 2 * p.x03 - 4 * p.x11 + 3 * p.x12 + 4 * p.x13 - 2 * p.x22 - 2 * p.x23
    x02 := p.x02 - 3 * p.x03 - 2 * p.x12 + 6 * p.x13 + 2 * p.x22 - 3 * p.x23
    x03 := p.x03 - 2 * p.x13 + p.x23
    x11 := p.x11 - p.x12 - 2 * p.x13 + p.x22 + 2 * p.x23 + 4 * p.x33
    x12 := p.x12 - 3 * p.x13 - 2 * p.x22 + p.x23 + 12 * p.x33
    x13 := p.x13 - p.x23 - 4 * p.x33
    x22 := p.x22 - 3 * p.x23 + 9 * p.x33
    x23 := p.x23 - 6 * p.x33
    x33 := p.x33 }

theorem eval_substYXT (p : Poly4) (Y X T m : ℤ) :
    evalPoly4 (substYXT p) Y X T m =
      evalPoly4 p Y (X - 2 * Y) (T - X + Y) (m - 2 * X - 3 * T) := by
  simp only [substYXT, evalPoly4]
  ring

theorem eval_stepPoly_eq_substYXT (mode : CMode) (h : ForwardHistory n) (k : ℤ × ℤ × ℤ) :
    evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h) (countNonOverlapC mode h)
        (cCount mode h) #(dSet mode h) =
      evalPoly4 (substYXT (stepPoly (qualCount mode) k)) (countOverlapC mode h) (countC mode h)
        (tridentCount h) n := by
  rw [eval_substYXT, countNonOverlapC_eq_sub, cCount_eq_sub_add, card_dSet_eq_sub]

/-- Explicit constant lookup table matching `stepPoly 2 k` and `stepPoly 1 k` on `keys28ABC`. -/
@[expose] def stepPolySpec (q : ℤ) (k : ℤ × ℤ × ℤ) : Poly4 :=
  if q = 2 then
    match k with
    | (-2, 0, 1) => ⟨0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 1, 0) => ⟨0, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 1, 1) => ⟨0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 2, 0) => ⟨0, -16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 2, 1) => ⟨0, -16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, -1, 1) => ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, -1, 2) => ⟨0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 0, 0) => ⟨0, -1, 0, 0, 0, 4, 8, 2, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 0, 1) => ⟨0, 14, 0, 0, 0, 0, 16, 0, 2, 0, 0, 0, 0, 0, 0⟩
    | (-1, 0, 2) => ⟨0, 8, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 1, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 1, 0) => ⟨0, 20, 0, 0, 0, 0, 16, 8, 4, 0, 0, 0, 0, 0, 0⟩
    | (-1, 1, 1) => ⟨0, 4, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0⟩
    | (-1, 2, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0⟩
    | (0, -2, 1) => ⟨0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
    | (0, -2, 2) => ⟨0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩
    | (0, -2, 3) => ⟨0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩
    | (0, -1, 0) => ⟨0, 0, -1, 0, 0, 0, 8, 0, 0, 4, 2, 0, 0, 0, 0⟩
    | (0, -1, 1) => ⟨0, 0, 4, 0, 0, 0, 0, 0, 0, 8, 4, 2, 0, 0, 0⟩
    | (0, -1, 2) => ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0⟩
    | (0, 0, -1) => ⟨0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 8, 0, 1, 0, 0⟩
    | (0, 0, 0) => ⟨0, 0, 8, 6, 1, 0, 0, 0, 0, 0, 8, 4, 0, 2, 0⟩
    | (0, 0, 1) => ⟨0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
    | (0, 1, -2) => ⟨0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0⟩
    | (0, 1, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0⟩
    | (1, -2, 0) => ⟨0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩
    | (1, -1, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0⟩
    | (1, 0, -2) => ⟨0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0⟩
    | _ => polyZero
  else if q = 1 then
    match k with
    | (-2, 0, 1) => ⟨0, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 1, 0) => ⟨0, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 1, 1) => ⟨0, -16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 2, 0) => ⟨0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-2, 2, 1) => ⟨0, -16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, -1, 1) => ⟨0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, -1, 2) => ⟨0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 0, 0) => ⟨0, 2, 0, 0, 0, 1, 8, 8, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 0, 1) => ⟨0, 22, 0, 0, 0, 0, 20, 0, 4, 0, 0, 0, 0, 0, 0⟩
    | (-1, 0, 2) => ⟨0, 8, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 1, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0⟩
    | (-1, 1, 0) => ⟨0, 12, 0, 0, 0, 0, 8, 16, 2, 0, 0, 0, 0, 0, 0⟩
    | (-1, 1, 1) => ⟨0, 4, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0⟩
    | (-1, 2, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0⟩
    | (0, -2, 1) => ⟨0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩
    | (0, -2, 2) => ⟨0, 0, -8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0⟩
    | (0, -2, 3) => ⟨0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0⟩
    | (0, -1, 0) => ⟨0, 0, -1, 0, 0, 0, 2, 0, 0, 4, 8, 0, 0, 0, 0⟩
    | (0, -1, 1) => ⟨0, 0, 12, 0, 0, 0, 0, 0, 0, 4, 8, 4, 0, 0, 0⟩
    | (0, -1, 2) => ⟨0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0⟩
    | (0, 0, -1) => ⟨0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 8, 0, 4, 0, 0⟩
    | (0, 0, 0) => ⟨0, 0, 4, 6, 1, 0, 0, 0, 0, 0, 4, 2, 0, 4, 0⟩
    | (0, 0, 1) => ⟨0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
    | (0, 1, -2) => ⟨0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0⟩
    | (0, 1, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0⟩
    | (1, -2, 0) => ⟨0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
    | (1, -1, -1) => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0⟩
    | (1, 0, -2) => ⟨0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
    | _ => polyZero
  else polyZero

private lemma stepPoly_2_chunk1 :
    ∀ k ∈ [(-2, 0, 1), (-2, 1, 0), (-2, 1, 1), (-2, 2, 0), (-2, 2, 1), (-1, -1, 1),
      (-1, -1, 2)], stepPoly 2 k = stepPolySpec 2 k := by decide
private lemma stepPoly_2_chunk2 :
    ∀ k ∈ [(-1, 0, 0), (-1, 0, 1), (-1, 0, 2), (-1, 1, -1), (-1, 1, 0), (-1, 1, 1),
      (-1, 2, -1)], stepPoly 2 k = stepPolySpec 2 k := by decide
private lemma stepPoly_2_chunk3 :
    ∀ k ∈ [(0, -2, 1), (0, -2, 2), (0, -2, 3), (0, -1, 0), (0, -1, 1), (0, -1, 2),
      (0, 0, -1)], stepPoly 2 k = stepPolySpec 2 k := by decide
private lemma stepPoly_2_chunk4 :
    ∀ k ∈ [(0, 0, 0), (0, 0, 1), (0, 1, -2), (0, 1, -1), (1, -2, 0), (1, -1, -1),
      (1, 0, -2)], stepPoly 2 k = stepPolySpec 2 k := by decide
private lemma stepPoly_1_chunk1 :
    ∀ k ∈ [(-2, 0, 1), (-2, 1, 0), (-2, 1, 1), (-2, 2, 0), (-2, 2, 1), (-1, -1, 1),
      (-1, -1, 2)], stepPoly 1 k = stepPolySpec 1 k := by decide
private lemma stepPoly_1_chunk2 :
    ∀ k ∈ [(-1, 0, 0), (-1, 0, 1), (-1, 0, 2), (-1, 1, -1), (-1, 1, 0), (-1, 1, 1),
      (-1, 2, -1)], stepPoly 1 k = stepPolySpec 1 k := by decide
private lemma stepPoly_1_chunk3 :
    ∀ k ∈ [(0, -2, 1), (0, -2, 2), (0, -2, 3), (0, -1, 0), (0, -1, 1), (0, -1, 2),
      (0, 0, -1)], stepPoly 1 k = stepPolySpec 1 k := by decide
private lemma stepPoly_1_chunk4 :
    ∀ k ∈ [(0, 0, 0), (0, 0, 1), (0, 1, -2), (0, 1, -1), (1, -2, 0), (1, -1, -1),
      (1, 0, -2)], stepPoly 1 k = stepPolySpec 1 k := by decide

theorem stepPoly_eq_stepPolySpec (mode : CMode) {k : ℤ × ℤ × ℤ} (hk : k ∈ keys28ABC) :
    stepPoly (qualCount mode) k = stepPolySpec (qualCount mode) k := by
  cases mode <;> simp only [qualCount_def] <;>
    simp only [keys28ABC, List.mem_cons, List.not_mem_nil, or_false] at hk
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;>
      first
      | exact stepPoly_2_chunk1 _ (by decide) | exact stepPoly_2_chunk2 _ (by decide)
      | exact stepPoly_2_chunk3 _ (by decide) | exact stepPoly_2_chunk4 _ (by decide)
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;>
      first
      | exact stepPoly_1_chunk1 _ (by decide) | exact stepPoly_1_chunk2 _ (by decide)
      | exact stepPoly_1_chunk3 _ (by decide) | exact stepPoly_1_chunk4 _ (by decide)

/-- Weighted sum of `Poly4` polynomials over `keys28ABC` in `(Y, X, T, n)` variables using
the fast explicit table `stepPolySpec`. -/
@[expose] def weightedStepYXT (q : ℤ) (w : ℤ × ℤ × ℤ → ℤ) : Poly4 :=
  keys28ABC.foldl
    (fun acc k ↦ polyAdd acc (polySMul (w (deltaYXT k)) (substYXT (stepPolySpec q k)))) polyZero

theorem eval_weightedStepYXT (mode : CMode) (h : ForwardHistory n) (w : ℤ × ℤ × ℤ → ℤ) :
    (keys28ABC.map fun k ↦
      (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
        (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
      (w (deltaYXT k) : ℝ)).sum =
      (evalPoly4 (weightedStepYXT (qualCount mode) w) (countOverlapC mode h) (countC mode h)
        (tridentCount h) n : ℝ) := by
  dsimp only [weightedStepYXT]
  have hfold := foldl_poly_eval keys28ABC
    (fun k acc ↦
      polyAdd acc (polySMul (w (deltaYXT k)) (substYXT (stepPolySpec (qualCount mode) k))))
    (fun k ↦ (w (deltaYXT k) : ℝ) *
      (evalPoly4 (substYXT (stepPolySpec (qualCount mode) k)) (countOverlapC mode h) (countC mode h)
        (tridentCount h) n : ℝ))
    (countOverlapC mode h) (countC mode h) (tridentCount h) n
    (fun k acc ↦ by simp only [eval_polyAdd, eval_polySMul, Int.cast_add, Int.cast_mul])
    polyZero
  rw [hfold, eval_polyZero, Int.cast_zero, zero_add]
  congr 1; apply List.map_congr_left; intro k hk
  rw [← stepPoly_eq_stepPolySpec mode hk, eval_stepPoly_eq_substYXT, mul_comm]

private lemma weightedStepYXT_const_c1 :
    weightedStepYXT 2 (fun _ ↦ 1) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ := by decide
private lemma weightedStepYXT_const_c2 :
    weightedStepYXT 1 (fun _ ↦ 1) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩ := by decide
private lemma weightedStepYXT_dY_c1 :
    weightedStepYXT 2 (fun d ↦ d.1) = ⟨0, 49, 0, -4, 0, 0, 0, 0, -14, 0, 0, 0, 4, 0, 0⟩ := by decide
private lemma weightedStepYXT_dX_c1 :
    weightedStepYXT 2 (fun d ↦ d.2.1) =
      ⟨0, 0, 25, -12, 0, 0, 0, 0, 0, 0, 0, -10, 0, 4, 0⟩ := by decide
private lemma weightedStepYXT_dY_c2 :
    weightedStepYXT 1 (fun d ↦ d.1) = ⟨0, 49, 0, -1, 0, 0, 0, 0, -14, 0, 0, 0, 1, 0, 0⟩ := by decide
private lemma weightedStepYXT_dX_c2 :
    weightedStepYXT 1 (fun d ↦ d.2.1) =
      ⟨0, 0, 25, -6, 0, 0, 0, 0, 0, 0, 0, -10, 0, 2, 0⟩ := by decide

private lemma sum_step_yxt_affine {n : ℕ} (mode : CMode) (h : ForwardHistory n) (x0 : ℝ)
    (proj : ℤ × ℤ × ℤ → ℤ) :
    (keys28ABC.map fun k ↦
      (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
        (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
      (x0 + (proj (deltaYXT k) : ℝ))).sum =
    x0 * (evalPoly4 (weightedStepYXT (qualCount mode) (fun _ ↦ 1))
      (countOverlapC mode h) (countC mode h) (tridentCount h) n : ℝ) +
    (evalPoly4 (weightedStepYXT (qualCount mode) proj)
      (countOverlapC mode h) (countC mode h) (tridentCount h) n : ℝ) := by
  have hsplit_l (l : List (ℤ × ℤ × ℤ)) :
      (l.map fun k ↦
        (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
        (x0 + (proj (deltaYXT k) : ℝ))).sum =
      x0 * (l.map fun k ↦
        (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) * ((1 : ℤ) : ℝ)).sum +
      (l.map fun k ↦
        (evalPoly4 (stepPoly (qualCount mode) k) (countOverlapC mode h)
          (countNonOverlapC mode h) (cCount mode h) #(dSet mode h) : ℝ) *
        (proj (deltaYXT k) : ℝ)).sum := by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; simp only [Int.cast_one]; ring
  rw [hsplit_l keys28ABC, eval_weightedStepYXT mode h (fun _ ↦ 1), eval_weightedStepYXT mode h proj]

end FreqPart

/-- Exact one-step sum of `countOverlapC1` over all `n^2` step choices
(`Lemma 8`, ). -/
theorem sum_step_countOverlapC1_eq {n : ℕ} (h : ForwardHistory n) :
    (∑ p : Fin n × Fin n, (countOverlapC1 (h.step p) : ℝ)) =
      ((n : ℝ) - 7) ^ 2 * (countOverlapC1 h : ℝ) +
        4 * (tridentCount h : ℝ) ^ 2 - 4 * (tridentCount h : ℝ) := by
  have h1 := sum_step_yxt_cCounts .c1 h (fun d ↦ ((countOverlapC1 h : ℝ) + (d.1 : ℝ)))
  have h2 : (∑ p : Fin n × Fin n, (countOverlapC1 (h.step p) : ℝ)) =
      (keys28ABC.map fun k ↦ (evalPoly4 (stepPoly (qualCount .c1) k) (countOverlapC .c1 h)
        (countNonOverlapC .c1 h) (cCount .c1 h) #(dSet .c1 h) : ℝ) *
        ((countOverlapC1 h : ℝ) + ((deltaYXT k).1 : ℝ))).sum :=
    (Finset.sum_congr rfl fun p _ ↦ by simp [countOverlapC_c1]).trans h1
  rw [h2, sum_step_yxt_affine .c1 h (countOverlapC1 h : ℝ) (fun d ↦ d.1),
    show (qualCount .c1 : ℤ) = 2 from rfl, weightedStepYXT_const_c1, weightedStepYXT_dY_c1]
  simp only [evalPoly4, countOverlapC_c1, countC_c1]; push_cast; ring

/-- Exact one-step sum of `countC1` over all `n^2` step choices
(`Lemma 8`, ). -/
theorem sum_step_countC1_eq {n : ℕ} (h : ForwardHistory n) :
    (∑ p : Fin n × Fin n, (countC1 (h.step p) : ℝ)) =
      ((n : ℝ) - 5) ^ 2 * (countC1 h : ℝ) +
        (4 * (n : ℝ) - 12) * (tridentCount h : ℝ) := by
  have h1 := sum_step_yxt_cCounts .c1 h (fun d ↦ ((countC1 h : ℝ) + (d.2.1 : ℝ)))
  have h2 : (∑ p : Fin n × Fin n, (countC1 (h.step p) : ℝ)) =
      (keys28ABC.map fun k ↦ (evalPoly4 (stepPoly (qualCount .c1) k) (countOverlapC .c1 h)
        (countNonOverlapC .c1 h) (cCount .c1 h) #(dSet .c1 h) : ℝ) *
        ((countC1 h : ℝ) + ((deltaYXT k).2.1 : ℝ))).sum :=
    (Finset.sum_congr rfl fun p _ ↦ by simp [countC_c1]).trans h1
  rw [h2, sum_step_yxt_affine .c1 h (countC1 h : ℝ) (fun d ↦ d.2.1),
    show (qualCount .c1 : ℤ) = 2 from rfl, weightedStepYXT_const_c1, weightedStepYXT_dX_c1]
  simp only [evalPoly4, countOverlapC_c1, countC_c1]; push_cast; ring

/-- Exact one-step sum of `countOverlapC2` over all `n^2` step choices
(`(c-ii)` analog of `Lemma 8`). -/
theorem sum_step_countOverlapC2_eq {n : ℕ} (h : ForwardHistory n) :
    (∑ p : Fin n × Fin n, (countOverlapC2 (h.step p) : ℝ)) =
      ((n : ℝ) - 7) ^ 2 * (countOverlapC2 h : ℝ) +
        (tridentCount h : ℝ) ^ 2 - (tridentCount h : ℝ) := by
  have h1 := sum_step_yxt_cCounts .c2 h (fun d ↦ ((countOverlapC2 h : ℝ) + (d.1 : ℝ)))
  have h2 : (∑ p : Fin n × Fin n, (countOverlapC2 (h.step p) : ℝ)) =
      (keys28ABC.map fun k ↦ (evalPoly4 (stepPoly (qualCount .c2) k) (countOverlapC .c2 h)
        (countNonOverlapC .c2 h) (cCount .c2 h) #(dSet .c2 h) : ℝ) *
        ((countOverlapC2 h : ℝ) + ((deltaYXT k).1 : ℝ))).sum :=
    (Finset.sum_congr rfl fun p _ ↦ by simp [countOverlapC_c2]).trans h1
  rw [h2, sum_step_yxt_affine .c2 h (countOverlapC2 h : ℝ) (fun d ↦ d.1),
    show (qualCount .c2 : ℤ) = 1 from rfl, weightedStepYXT_const_c2, weightedStepYXT_dY_c2]
  simp only [evalPoly4, countOverlapC_c2, countC_c2]; push_cast; ring

/-- Exact one-step sum of `countC2` over all `n^2` step choices
(`(c-ii)` analog of `Lemma 8`). -/
theorem sum_step_countC2_eq {n : ℕ} (h : ForwardHistory n) :
    (∑ p : Fin n × Fin n, (countC2 (h.step p) : ℝ)) =
      ((n : ℝ) - 5) ^ 2 * (countC2 h : ℝ) +
        (2 * (n : ℝ) - 6) * (tridentCount h : ℝ) := by
  have h1 := sum_step_yxt_cCounts .c2 h (fun d ↦ ((countC2 h : ℝ) + (d.2.1 : ℝ)))
  have h2 : (∑ p : Fin n × Fin n, (countC2 (h.step p) : ℝ)) =
      (keys28ABC.map fun k ↦ (evalPoly4 (stepPoly (qualCount .c2) k) (countOverlapC .c2 h)
        (countNonOverlapC .c2 h) (cCount .c2 h) #(dSet .c2 h) : ℝ) *
        ((countC2 h : ℝ) + ((deltaYXT k).2.1 : ℝ))).sum :=
    (Finset.sum_congr rfl fun p _ ↦ by simp [countC_c2]).trans h1
  rw [h2, sum_step_yxt_affine .c2 h (countC2 h : ℝ) (fun d ↦ d.2.1),
    show (qualCount .c2 : ℤ) = 1 from rfl, weightedStepYXT_const_c2, weightedStepYXT_dX_c2]
  simp only [evalPoly4, countOverlapC_c2, countC_c2]; push_cast; ring

end Papers.arxiv_2204_07676

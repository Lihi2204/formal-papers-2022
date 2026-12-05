module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.SexticCells
public import Papers.arxiv_2206_06675.SexticQuadrature

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kernel-Verified 320-Trapezoid Sextic Period-Cell Certificate (Section 4)

Implements the decidable integer certificate checker `verifyAllTraps` over the $320$ trapezoids
`verifiedTraps40`, proves `verifyAllTraps_eq_true` by kernel reduction (`decide`), and proves
analytic soundness: the union `verifiedTrapsUnion` is a closed subset of $(-2, 2)^2$ covered by
the $40$ sextic period cells with margin $\varepsilon = 10^{-16}$, whose symmetric lift on
`UnitAddTorus (Fin 2)` has Haar measure strictly greater than $1/2$.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Real

section ExecutableCertificate

/-- Scaled evaluation of $A + B(x + y) + C(xy + 2)$ at $(x, y) = (ax/S, ay/S)$
in units of $1/S^2$. -/
def evalTripleScaled (A B C ax ay : ℤ) : ℤ :=
  A * gridScale ^ 2 + B * (ax + ay) * gridScale + C * (ax * ay + 2 * gridScale ^ 2)

/-- Lower bound (in units of $1/S^2$) on $A + B(x + y) + C(xy + 2)$ along a trapezoid edge
from $(ax_0, ya_0)$ to $(ax_0 + dx, ya_1)$, accounting for quadratic curvature. -/
def edgeMinScaled (A B C ax0 dx ya0 ya1 : ℤ) : ℤ :=
  let L0 := evalTripleScaled A B C ax0 ya0
  let L1 := evalTripleScaled A B C (ax0 + dx) ya1
  let q := C * dx * (ya1 - ya0)
  let pen := if 0 < q then divCeil q 4 else 0
  min L0 L1 - pen

/-- Lower bound (in units of $1/S^2$) on $A + B(x + y) + C(xy + 2)$ over `trapSet t`. -/
def trapMinScaled (t : VerifiedTrapezoid) (A B C : ℤ) : ℤ :=
  min (edgeMinScaled A B C t.ax0 t.dx t.ay00 t.ay10)
    (edgeMinScaled A B C t.ax0 t.dx t.ay01 t.ay11)

/-- Check cell inequality `j` of `ts` on `trapSet t` with interior margin
$\varepsilon = 1 / S^2$. -/
def checkCellEntry (t : VerifiedTrapezoid) (ts : List (ℤ × ℤ × ℤ)) (j : ℕ)
    (tr : ℤ × ℤ × ℤ) : Bool :=
  if tr == (1, 0, 0) then
    let g1 := ts.getD 0 (1, 0, 0)
    let tp := if 0 < j then ts.getD (j - 1) (1, 0, 0) else (1, 0, 0)
    let tn := if j + 1 < ts.length then ts.getD (j + 1) (1, 0, 0) else (1, 0, 0)
    decide (1 < trapMinScaled t (tp.1 + tn.1 - g1.1)
      (tp.2.1 + tn.2.1 - g1.2.1) (tp.2.2 + tn.2.2 - g1.2.2)) ||
      (decide (g1 = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2)) &&
        decide (1 < trapMinScaled t (g1.1 - tn.1) (g1.2.1 - tn.2.1) (g1.2.2 - tn.2.2)))
  else
    decide (1 < trapMinScaled t tr.1 tr.2.1 tr.2.2) &&
      decide (1 < trapMinScaled t (1 - tr.1) (-tr.2.1) (-tr.2.2))

/-- Helper checking all indexed entries of a triple list. -/
def checkCellList (t : VerifiedTrapezoid) (ts : List (ℤ × ℤ × ℤ)) :
    ℕ → List (ℤ × ℤ × ℤ) → Bool
  | _, [] => true
  | j, tr :: rest => checkCellEntry t ts j tr && checkCellList t ts (j + 1) rest

/-- Check one rational lower bound `pLo / Q ≤ arccos(-a / (2 S))`. -/
def checkArccosLo (pLo a : ℤ) : Bool :=
  decide (0 ≤ pLo) && decide (pLo ≤ 3140000000) &&
    decide (-a * taylorScale ≤ 2 * gridScale * (cosBoundsScaled pLo).1)

/-- Check one rational upper bound `arccos(-a / (2 S)) ≤ pHi / Q`. -/
def checkArccosHi (pHi a : ℤ) : Bool :=
  decide (0 ≤ pHi) && decide (pHi ≤ 3140000000) &&
    decide (2 * gridScale * (cosBoundsScaled pHi).2 ≤ -a * taylorScale)

/-- Check rational lower and upper bounds on $\sqrt{4 - (a/S)^2}$. -/
def checkSqrtBoth (sLo sHi a : ℤ) : Bool :=
  decide (0 < sLo) && decide (sLo ≤ sHi) &&
    decide (sLo ^ 2 * gridScale ^ 2 ≤ (4 * gridScale ^ 2 - a ^ 2) * angleScale ^ 2) &&
    decide ((4 * gridScale ^ 2 - a ^ 2) * angleScale ^ 2 ≤ sHi ^ 2 * gridScale ^ 2)

/-- Complete decidable validity check for a single `VerifiedTrapezoid`. -/
def checkTrap (t : VerifiedTrapezoid) : Bool :=
  let S := gridScale
  let Q := angleScale
  let W := weightScale
  let domOk :=
    decide (-2 * S < t.ay00) && decide (t.ay00 ≤ t.ay01) && decide (t.ay01 < t.ax0) &&
    decide (-2 * S < t.ay10) && decide (t.ay10 ≤ t.ay11) && decide (t.ay11 < t.ax0 + t.dx) &&
    decide (0 < t.dx) && decide (t.ax0 + t.dx < 2 * S) && decide (t.rk < 40)
  let angOk :=
    checkArccosLo t.px0Lo t.ax0 && checkArccosHi t.px0Hi t.ax0 &&
    checkArccosLo t.px1Lo (t.ax0 + t.dx) && checkArccosHi t.px1Hi (t.ax0 + t.dx) &&
    checkArccosHi t.py00Hi t.ay00 && checkArccosLo t.py01Lo t.ay01 &&
    checkArccosHi t.py10Hi t.ay10 && checkArccosLo t.py11Lo t.ay11 &&
    decide (t.px0Hi ≤ t.px1Lo) && decide (t.py00Hi ≤ t.py01Lo) && decide (t.py10Hi ≤ t.py11Lo)
  let sqrtOk :=
    checkSqrtBoth t.sx0Lo t.sx0Hi t.ax0 &&
    checkSqrtBoth t.sx1Lo t.sx1Hi (t.ax0 + t.dx) &&
    decide (0 < t.sYLo) &&
    decide (t.sYLo ^ 2 * S ^ 2 ≤ (4 * S ^ 2 - max (|t.ay00|) (|t.ay10|) ^ 2) * Q ^ 2) &&
    decide (0 < t.sYHi) &&
    decide (t.sYHi ^ 2 * S ^ 2 ≤ (4 * S ^ 2 - max (|t.ay01|) (|t.ay11|) ^ 2) * Q ^ 2)
  let H0 := t.py01Lo - t.py00Hi
  let H1 := t.py11Lo - t.py10Hi
  let dpxLo := t.px1Lo - t.px0Hi
  let dpxHi := t.px1Hi - t.px0Lo
  let dsxLo := t.sx0Lo - t.sx1Hi
  let dsxHi := t.sx0Hi - t.sx1Lo
  let A := H0 * t.dx - (H1 - H0) * t.ax0
  let B := (H1 - H0) * S
  let N_const := if 0 ≤ A then A * dpxLo else A * dpxHi
  let N_slope := if 0 ≤ B then B * dsxLo else B * dsxHi
  let Y0max := max (|t.ay00|) (|t.ay10|)
  let Y1max := max (|t.ay01|) (|t.ay11|)
  let c0Q2 := divCeil (Y0max * (t.ay10 - t.ay00) ^ 2 * Q ^ 5) (8 * S ^ 3 * t.sYLo ^ 3)
  let c1Q2 := divCeil (Y1max * (t.ay11 - t.ay01) ^ 2 * Q ^ 5) (8 * S ^ 3 * t.sYHi ^ 3)
  let curvN := divCeil ((c0Q2 + c1Q2) * dpxHi * t.dx) Q
  let wtOk := decide ((t.wt : ℤ) * (Q ^ 2 * t.dx) ≤ W * (N_const + N_slope - curvN))
  let ts := buildTriples (coeffsRLList.getD t.rk [])
  domOk && angOk && sqrtOk && wtOk && checkCellList t ts 0 ts

/-- Check that two trapezoids overlap in at most a $1$-dimensional boundary line
(zero $2$-volume). -/
def trapNonOverlap (t₁ t₂ : VerifiedTrapezoid) : Bool :=
  let x1_0 := t₁.ax0
  let x1_1 := t₁.ax0 + t₁.dx
  let x2_0 := t₂.ax0
  let x2_1 := t₂.ax0 + t₂.dx
  let xlo := max x1_0 x2_0
  let xhi := min x1_1 x2_1
  if xhi ≤ xlo then
    true
  else
    let y1_hi_lo := t₁.ay01 * t₁.dx + (t₁.ay11 - t₁.ay01) * (xlo - x1_0)
    let y2_lo_lo := t₂.ay00 * t₂.dx + (t₂.ay10 - t₂.ay00) * (xlo - x2_0)
    let y1_hi_hi := t₁.ay01 * t₁.dx + (t₁.ay11 - t₁.ay01) * (xhi - x1_0)
    let y2_lo_hi := t₂.ay00 * t₂.dx + (t₂.ay10 - t₂.ay00) * (xhi - x2_0)
    let y2_hi_lo := t₂.ay01 * t₂.dx + (t₂.ay11 - t₂.ay01) * (xlo - x2_0)
    let y1_lo_lo := t₁.ay00 * t₁.dx + (t₁.ay10 - t₁.ay00) * (xlo - x1_0)
    let y2_hi_hi := t₂.ay01 * t₂.dx + (t₂.ay11 - t₂.ay01) * (xhi - x2_0)
    let y1_lo_hi := t₁.ay00 * t₁.dx + (t₁.ay10 - t₁.ay00) * (xhi - x1_0)
    (decide (y1_hi_lo * t₂.dx ≤ y2_lo_lo * t₁.dx) &&
      decide (y1_hi_hi * t₂.dx ≤ y2_lo_hi * t₁.dx)) ||
    (decide (y2_hi_lo * t₁.dx ≤ y1_lo_lo * t₂.dx) &&
      decide (y2_hi_hi * t₁.dx ≤ y1_lo_hi * t₂.dx))

/-- Pairwise non-overlap across a list of trapezoids. -/
def allPairsNonOverlap : List VerifiedTrapezoid → Bool
  | [] => true
  | t :: rest => rest.all (trapNonOverlap t) && allPairsNonOverlap rest

/-- Pairwise non-overlap between two disjoint lists of trapezoids. -/
def allCrossNonOverlap : List VerifiedTrapezoid → List VerifiedTrapezoid → Bool
  | [], _ => true
  | t :: rest, ys => ys.all (trapNonOverlap t) && allCrossNonOverlap rest ys

private lemma list_all_append (p : VerifiedTrapezoid → Bool) :
    ∀ (L₁ L₂ : List VerifiedTrapezoid),
      (L₁ ++ L₂).all p = (L₁.all p && L₂.all p)
  | [], _ => rfl
  | x :: xs, L₂ => by simp [List.all_cons, list_all_append p xs L₂, Bool.and_assoc]

private lemma allPairsNonOverlap_append :
    ∀ (L₁ L₂ : List VerifiedTrapezoid),
      allPairsNonOverlap L₁ = true →
      allPairsNonOverlap L₂ = true →
      allCrossNonOverlap L₁ L₂ = true →
      allPairsNonOverlap (L₁ ++ L₂) = true
  | [], _, _, h2, _ => h2
  | t :: rest, L₂, h1, h2, hc => by
    rw [List.cons_append]
    dsimp only [allPairsNonOverlap, allCrossNonOverlap] at h1 hc ⊢
    rw [list_all_append, Bool.and_eq_true, Bool.and_eq_true]
    rw [Bool.and_eq_true] at h1 hc
    exact ⟨⟨h1.1, hc.1⟩, allPairsNonOverlap_append rest L₂ h1.2 h2 hc.2⟩

private lemma allCrossNonOverlap_append_left (L₁ L₂ L₃ : List VerifiedTrapezoid)
    (h13 : allCrossNonOverlap L₁ L₃ = true) (h23 : allCrossNonOverlap L₂ L₃ = true) :
    allCrossNonOverlap (L₁ ++ L₂) L₃ = true := by
  induction L₁ with
  | nil => exact h23
  | cons t rest ih =>
    rw [List.cons_append]
    dsimp only [allCrossNonOverlap] at h13 ⊢
    rw [Bool.and_eq_true] at h13 ⊢
    exact ⟨h13.1, ih h13.2⟩

/-- Sum of certified scaled integral weights across all $320$ trapezoids. -/
def trapWeightSum : ℕ :=
  (verifiedTraps40.map (·.wt)).sum

/-- Master decidable certificate predicate verifying all $320$ trapezoids, pairwise
null-measure intersections, and half-domain integral weight $> \pi^2 / 4$. -/
def verifyAllTraps : Bool :=
  verifiedTraps40.all checkTrap &&
    allPairsNonOverlap verifiedTraps40 &&
    decide ((3927 * 3927 * weightScale : ℤ) < 4 * (trapWeightSum : ℤ) * 1250 * 1250)

private lemma checkTrapsPart1_ok : verifiedTrapsPart1.all checkTrap = true := by decide
private lemma checkTrapsPart2_ok : verifiedTrapsPart2.all checkTrap = true := by decide
private lemma checkTrapsPart3_ok : verifiedTrapsPart3.all checkTrap = true := by decide
private lemma checkTrapsPart4_ok : verifiedTrapsPart4.all checkTrap = true := by decide
private lemma checkTrapsPart5_ok : verifiedTrapsPart5.all checkTrap = true := by decide
private lemma checkTrapsPart6_ok : verifiedTrapsPart6.all checkTrap = true := by decide

private lemma nonOverlapPart1_ok : allPairsNonOverlap verifiedTrapsPart1 = true := by decide
private lemma nonOverlapPart2_ok : allPairsNonOverlap verifiedTrapsPart2 = true := by decide
private lemma nonOverlapPart3_ok : allPairsNonOverlap verifiedTrapsPart3 = true := by decide
private lemma nonOverlapPart4_ok : allPairsNonOverlap verifiedTrapsPart4 = true := by decide
private lemma nonOverlapPart5_ok : allPairsNonOverlap verifiedTrapsPart5 = true := by decide
private lemma nonOverlapPart6_ok : allPairsNonOverlap verifiedTrapsPart6 = true := by decide

private lemma crossNonOverlap12_ok :
    allCrossNonOverlap verifiedTrapsPart1 verifiedTrapsPart2 = true := by decide
private lemma crossNonOverlap13_ok :
    allCrossNonOverlap verifiedTrapsPart1 verifiedTrapsPart3 = true := by decide
private lemma crossNonOverlap14_ok :
    allCrossNonOverlap verifiedTrapsPart1 verifiedTrapsPart4 = true := by decide
private lemma crossNonOverlap15_ok :
    allCrossNonOverlap verifiedTrapsPart1 verifiedTrapsPart5 = true := by decide
private lemma crossNonOverlap16_ok :
    allCrossNonOverlap verifiedTrapsPart1 verifiedTrapsPart6 = true := by decide
private lemma crossNonOverlap23_ok :
    allCrossNonOverlap verifiedTrapsPart2 verifiedTrapsPart3 = true := by decide
private lemma crossNonOverlap24_ok :
    allCrossNonOverlap verifiedTrapsPart2 verifiedTrapsPart4 = true := by decide
private lemma crossNonOverlap25_ok :
    allCrossNonOverlap verifiedTrapsPart2 verifiedTrapsPart5 = true := by decide
private lemma crossNonOverlap26_ok :
    allCrossNonOverlap verifiedTrapsPart2 verifiedTrapsPart6 = true := by decide
private lemma crossNonOverlap34_ok :
    allCrossNonOverlap verifiedTrapsPart3 verifiedTrapsPart4 = true := by decide
private lemma crossNonOverlap35_ok :
    allCrossNonOverlap verifiedTrapsPart3 verifiedTrapsPart5 = true := by decide
private lemma crossNonOverlap36_ok :
    allCrossNonOverlap verifiedTrapsPart3 verifiedTrapsPart6 = true := by decide
private lemma crossNonOverlap45_ok :
    allCrossNonOverlap verifiedTrapsPart4 verifiedTrapsPart5 = true := by decide
private lemma crossNonOverlap46_ok :
    allCrossNonOverlap verifiedTrapsPart4 verifiedTrapsPart6 = true := by decide
private lemma crossNonOverlap56_ok :
    allCrossNonOverlap verifiedTrapsPart5 verifiedTrapsPart6 = true := by decide

private lemma weightSumPart1 : (verifiedTrapsPart1.map (·.wt)).sum = 183726585948 := by decide
private lemma weightSumPart2 : (verifiedTrapsPart2.map (·.wt)).sum = 380342940434 := by decide
private lemma weightSumPart3 : (verifiedTrapsPart3.map (·.wt)).sum = 412506255133 := by decide
private lemma weightSumPart4 : (verifiedTrapsPart4.map (·.wt)).sum = 589066298601 := by decide
private lemma weightSumPart5 : (verifiedTrapsPart5.map (·.wt)).sum = 421981702505 := by decide
private lemma weightSumPart6 : (verifiedTrapsPart6.map (·.wt)).sum = 487236945994 := by decide

/-- Kernel verification of `verifyAllTraps = true`. -/
theorem verifyAllTraps_eq_true : verifyAllTraps = true := by
  have hall_ok : verifiedTraps40.all checkTrap = true := by
    rw [verifiedTraps40_def]
    simp only [list_all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨checkTrapsPart1_ok, checkTrapsPart2_ok⟩, checkTrapsPart3_ok⟩,
      checkTrapsPart4_ok⟩, checkTrapsPart5_ok⟩, checkTrapsPart6_ok⟩
  have hp12 : allPairsNonOverlap (verifiedTrapsPart1 ++ verifiedTrapsPart2) = true :=
    allPairsNonOverlap_append _ _ nonOverlapPart1_ok nonOverlapPart2_ok crossNonOverlap12_ok
  have hp123 : allPairsNonOverlap
      (verifiedTrapsPart1 ++ verifiedTrapsPart2 ++ verifiedTrapsPart3) = true :=
    allPairsNonOverlap_append _ _ hp12 nonOverlapPart3_ok
      (allCrossNonOverlap_append_left _ _ _ crossNonOverlap13_ok crossNonOverlap23_ok)
  have hp1234 : allPairsNonOverlap
      (verifiedTrapsPart1 ++ verifiedTrapsPart2 ++ verifiedTrapsPart3 ++
        verifiedTrapsPart4) = true :=
    allPairsNonOverlap_append _ _ hp123 nonOverlapPart4_ok
      (allCrossNonOverlap_append_left _ _ _
        (allCrossNonOverlap_append_left _ _ _ crossNonOverlap14_ok crossNonOverlap24_ok)
        crossNonOverlap34_ok)
  have hp12345 : allPairsNonOverlap
      (verifiedTrapsPart1 ++ verifiedTrapsPart2 ++ verifiedTrapsPart3 ++
        verifiedTrapsPart4 ++ verifiedTrapsPart5) = true :=
    allPairsNonOverlap_append _ _ hp1234 nonOverlapPart5_ok
      (allCrossNonOverlap_append_left _ _ _
        (allCrossNonOverlap_append_left _ _ _
          (allCrossNonOverlap_append_left _ _ _ crossNonOverlap15_ok crossNonOverlap25_ok)
          crossNonOverlap35_ok)
        crossNonOverlap45_ok)
  have hnonov : allPairsNonOverlap verifiedTraps40 = true := by
    rw [verifiedTraps40_def]
    exact allPairsNonOverlap_append _ _ hp12345 nonOverlapPart6_ok
      (allCrossNonOverlap_append_left _ _ _
        (allCrossNonOverlap_append_left _ _ _
          (allCrossNonOverlap_append_left _ _ _
            (allCrossNonOverlap_append_left _ _ _ crossNonOverlap16_ok crossNonOverlap26_ok)
            crossNonOverlap36_ok)
          crossNonOverlap46_ok)
        crossNonOverlap56_ok)
  have hsum_val : trapWeightSum = 2474860728615 := by
    dsimp only [trapWeightSum]
    rw [verifiedTraps40_def]
    simp only [List.map_append, List.sum_append, weightSumPart1, weightSumPart2, weightSumPart3,
      weightSumPart4, weightSumPart5, weightSumPart6]
  have hsum_ok :
      decide ((3927 * 3927 * weightScale : ℤ) < 4 * (trapWeightSum : ℤ) * 1250 * 1250) = true := by
    rw [hsum_val]; decide
  dsimp only [verifyAllTraps]
  rw [hall_ok, hnonov, hsum_ok]
  rfl

/-- Half-domain union of the $320$ verified trapezoids in
$\{(\alpha_1, \alpha_2) \in (-2, 2)^2 : \alpha_2 < \alpha_1\}$. -/
noncomputable def verifiedTrapsHalfUnion : Set (ℝ × ℝ) :=
  ⋃ t ∈ verifiedTraps40, trapSet t

/-- Symmetric union of the $320$ verified trapezoids and their reflections across
$\alpha_1 = \alpha_2$ in $(-2, 2)^2$. -/
noncomputable def verifiedTrapsUnion : Set (ℝ × ℝ) :=
  verifiedTrapsHalfUnion ∪ (Prod.swap '' verifiedTrapsHalfUnion)

end ExecutableCertificate

end Papers.arxiv_2206_06675

end

public section

namespace Papers.arxiv_2206_06675

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Real

section CertificateSoundness

private lemma evalTripleScaled_eq {A B C ax ay : ℤ} :
    ((evalTripleScaled A B C ax ay : ℤ) : ℝ) / (gridScale : ℝ) ^ 2 =
      sexticTripleEval (A, B, C) ((ax : ℝ) / (gridScale : ℝ)) ((ay : ℝ) / (gridScale : ℝ)) := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  dsimp only [evalTripleScaled]
  rw [sexticTripleEval_def]
  push_cast; field_simp [hS.ne']

private lemma edgeMinScaled_sound {A B C ax0 dx ya0 ya1 : ℤ} (_hdx : 0 < dx)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((edgeMinScaled A B C ax0 dx ya0 ya1 : ℤ) : ℝ) / (gridScale : ℝ) ^ 2 ≤
      sexticTripleEval (A, B, C)
        ((1 - u) * ((ax0 : ℝ) / (gridScale : ℝ)) +
          u * (((ax0 + dx : ℤ) : ℝ) / (gridScale : ℝ)))
        ((1 - u) * ((ya0 : ℝ) / (gridScale : ℝ)) + u * ((ya1 : ℝ) / (gridScale : ℝ))) := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  set S : ℝ := (gridScale : ℝ)
  set x₀ : ℝ := (ax0 : ℝ) / S
  set x₁ : ℝ := ((ax0 + dx : ℤ) : ℝ) / S
  set y₀ : ℝ := (ya0 : ℝ) / S
  set y₁ : ℝ := (ya1 : ℝ) / S
  have hquad_id :
      sexticTripleEval (A, B, C) ((1 - u) * x₀ + u * x₁) ((1 - u) * y₀ + u * y₁) =
        (1 - u) * sexticTripleEval (A, B, C) x₀ y₀ +
          u * sexticTripleEval (A, B, C) x₁ y₁ -
          u * (1 - u) * (C : ℝ) * (x₁ - x₀) * (y₁ - y₀) := by
    simp only [sexticTripleEval_def]; ring
  have hu_prod : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 / 4 :=
    ⟨mul_nonneg hu.1 (by linarith [hu.2]), by nlinarith [sq_nonneg (2 * u - 1)]⟩
  have hconv : ((min (evalTripleScaled A B C ax0 ya0)
        (evalTripleScaled A B C (ax0 + dx) ya1) : ℤ) : ℝ) / S ^ 2 ≤
      (1 - u) * sexticTripleEval (A, B, C) x₀ y₀ +
        u * sexticTripleEval (A, B, C) x₁ y₁ := by
    have h0 : ((min (evalTripleScaled A B C ax0 ya0)
          (evalTripleScaled A B C (ax0 + dx) ya1) : ℤ) : ℝ) / S ^ 2 ≤
        sexticTripleEval (A, B, C) x₀ y₀ := by
      rw [← evalTripleScaled_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by positivity)
    have h1 : ((min (evalTripleScaled A B C ax0 ya0)
          (evalTripleScaled A B C (ax0 + dx) ya1) : ℤ) : ℝ) / S ^ 2 ≤
        sexticTripleEval (A, B, C) x₁ y₁ := by
      rw [← evalTripleScaled_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by positivity)
    nlinarith [hu.1, hu.2]
  have hpen : u * (1 - u) * (C : ℝ) * (x₁ - x₀) * (y₁ - y₀) ≤
      ((if 0 < C * dx * (ya1 - ya0) then divCeil (C * dx * (ya1 - ya0)) 4 else 0 : ℤ) : ℝ) /
        S ^ 2 := by
    have hq_eq : (C : ℝ) * (x₁ - x₀) * (y₁ - y₀) =
        ((C * dx * (ya1 - ya0) : ℤ) : ℝ) / S ^ 2 := by
      dsimp [x₀, x₁, y₀, y₁, S]; push_cast; field_simp [hS.ne']; ring
    split_ifs with hq
    · have hceil := le_divCeil (a := C * dx * (ya1 - ya0)) (by omega : (0 : ℤ) < 4)
      rw [mul_assoc (u * (1 - u)), mul_assoc (u * (1 - u)), hq_eq]
      calc u * (1 - u) * (((C * dx * (ya1 - ya0) : ℤ) : ℝ) / S ^ 2)
          ≤ (1 / 4) * (((C * dx * (ya1 - ya0) : ℤ) : ℝ) / S ^ 2) :=
            mul_le_mul_of_nonneg_right hu_prod.2
              (div_nonneg (by exact_mod_cast hq.le) (by positivity))
        _ = (((C * dx * (ya1 - ya0) : ℤ) : ℝ) / (4 : ℝ)) / S ^ 2 := by ring
        _ ≤ ((divCeil (C * dx * (ya1 - ya0)) 4 : ℤ) : ℝ) / S ^ 2 :=
            div_le_div_of_nonneg_right hceil (by positivity)
    · rw [mul_assoc (u * (1 - u)), mul_assoc (u * (1 - u)), hq_eq, Int.cast_zero, zero_div]
      exact mul_nonpos_of_nonneg_of_nonpos hu_prod.1
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : C * dx * (ya1 - ya0) ≤ 0))
          (by positivity))
  dsimp [edgeMinScaled]
  rw [Int.cast_sub, sub_div, hquad_id]
  linarith

private lemma trapMinScaled_sound {t : VerifiedTrapezoid} (hdx : 0 < t.dx) (A B C : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ trapSet t) :
    ((trapMinScaled t A B C : ℤ) : ℝ) / (gridScale : ℝ) ^ 2 ≤
      sexticTripleEval (A, B, C) p.1 p.2 := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  obtain ⟨u, hu, hp1, hp2⟩ := hp
  set x₀ : ℝ := (t.ax0 : ℝ) / (gridScale : ℝ)
  set x₁ : ℝ := ((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ)
  set y₀₀ : ℝ := (t.ay00 : ℝ) / (gridScale : ℝ)
  set y₀₁ : ℝ := (t.ay01 : ℝ) / (gridScale : ℝ)
  set y₁₀ : ℝ := (t.ay10 : ℝ) / (gridScale : ℝ)
  set y₁₁ : ℝ := (t.ay11 : ℝ) / (gridScale : ℝ)
  set ybot : ℝ := (1 - u) * y₀₀ + u * y₁₀
  set ytop : ℝ := (1 - u) * y₀₁ + u * y₁₁
  have hbot := edgeMinScaled_sound (A := A) (B := B) (C := C)
    (ax0 := t.ax0) (ya0 := t.ay00) (ya1 := t.ay10) hdx hu
  have htop := edgeMinScaled_sound (A := A) (B := B) (C := C)
    (ax0 := t.ax0) (ya0 := t.ay01) (ya1 := t.ay11) hdx hu
  have hm_le_bot : ((trapMinScaled t A B C : ℤ) : ℝ) / (gridScale : ℝ) ^ 2 ≤
      sexticTripleEval (A, B, C) p.1 ybot := by
    rw [hp1]
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by positivity))
      hbot
  have hm_le_top : ((trapMinScaled t A B C : ℤ) : ℝ) / (gridScale : ℝ) ^ 2 ≤
      sexticTripleEval (A, B, C) p.1 ytop := by
    rw [hp1]
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by positivity))
      htop
  have haff : sexticTripleEval (A, B, C) p.1 p.2 - sexticTripleEval (A, B, C) p.1 ybot =
      ((B : ℝ) + (C : ℝ) * p.1) * (p.2 - ybot) := by
    simp only [sexticTripleEval_def]; ring
  have haff_top : sexticTripleEval (A, B, C) p.1 ytop - sexticTripleEval (A, B, C) p.1 ybot =
      ((B : ℝ) + (C : ℝ) * p.1) * (ytop - ybot) := by
    simp only [sexticTripleEval_def]; ring
  by_cases hslope : 0 ≤ (B : ℝ) + (C : ℝ) * p.1
  · have : 0 ≤ ((B : ℝ) + (C : ℝ) * p.1) * (p.2 - ybot) :=
      mul_nonneg hslope (sub_nonneg.mpr hp2.1)
    linarith [hm_le_bot, haff]
  · push Not at hslope
    have : ((B : ℝ) + (C : ℝ) * p.1) * (ytop - p.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hslope.le (sub_nonneg.mpr hp2.2)
    have hdiff : sexticTripleEval (A, B, C) p.1 ytop - sexticTripleEval (A, B, C) p.1 p.2 =
        ((B : ℝ) + (C : ℝ) * p.1) * (ytop - p.2) := by linarith [haff, haff_top]
    linarith [hm_le_top, hdiff]

private lemma trapMinScaled_gt_one_imp {t : VerifiedTrapezoid} (hdx : 0 < t.dx) {A B C : ℤ}
    (h : 1 < trapMinScaled t A B C) {p : ℝ × ℝ} (hp : p ∈ trapSet t) :
    1 / (gridScale : ℝ) ^ 2 < sexticTripleEval (A, B, C) p.1 p.2 := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hlt : 1 / (gridScale : ℝ) ^ 2 <
      ((trapMinScaled t A B C : ℤ) : ℝ) / (gridScale : ℝ) ^ 2 := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    exact_mod_cast h
  exact lt_of_lt_of_le hlt (trapMinScaled_sound hdx A B C hp)

private lemma checkCellList_sound {t : VerifiedTrapezoid} (hdx : 0 < t.dx)
    (ts : List (ℤ × ℤ × ℤ)) (k : ℕ) (rest : List (ℤ × ℤ × ℤ))
    (hdrop : ts.drop k = rest)
    (hok : checkCellList t ts k rest = true)
    {p : ℝ × ℝ} (hp : p ∈ trapSet t) :
    ∀ idx : Fin rest.length,
      let tr := rest[idx]
      let gi := sexticTripleEval tr p.1 p.2
      let ε := 1 / (gridScale : ℝ) ^ 2
      let g1 := sexticTripleEval (ts.getD 0 (1, 0, 0)) p.1 p.2
      (ε < gi ∧ gi < 1 - ε) ∨
        (tr = (1, 0, 0) ∧
          let tp := if 0 < k + idx.1 then ts.getD (k + idx.1 - 1) (1, 0, 0) else (1, 0, 0)
          let tn := if k + idx.1 + 1 < ts.length then
            ts.getD (k + idx.1 + 1) (1, 0, 0) else (1, 0, 0)
          let gp := sexticTripleEval tp p.1 p.2
          let gn := sexticTripleEval tn p.1 p.2
          (g1 + ε < gp + gn ∨
            (ts.getD 0 (1, 0, 0) = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2) ∧
              ε < g1 - gn))) := by
  induction rest generalizing k with
  | nil => intro idx; exact Fin.elim0 idx
  | cons tr rest ih =>
    simp only [checkCellList, Bool.and_eq_true] at hok
    intro idx
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Nat.add_zero]
      have h1 := hok.1
      dsimp only [checkCellEntry] at h1
      by_cases htr : (tr == (1, 0, 0)) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h htr).elim)] at h1
        simp only [beq_iff_eq] at htr
        right; refine ⟨htr, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with h1a | ⟨h1b, h1c⟩
        · left
          have hgt := trapMinScaled_gt_one_imp hdx h1a hp
          set g1 := ts.getD 0 (1, 0, 0)
          set tp := if 0 < k then ts.getD (k - 1) (1, 0, 0) else (1, 0, 0)
          set tn := if k + 1 < ts.length then ts.getD (k + 1) (1, 0, 0) else (1, 0, 0)
          have heval : sexticTripleEval (tp.1 + tn.1 - g1.1,
              tp.2.1 + tn.2.1 - g1.2.1, tp.2.2 + tn.2.2 - g1.2.2) p.1 p.2 =
              sexticTripleEval tp p.1 p.2 + sexticTripleEval tn p.1 p.2 -
                sexticTripleEval g1 p.1 p.2 := by
            simp only [sexticTripleEval_def]; push_cast; ring
          exact lt_sub_iff_add_lt'.mp (heval ▸ hgt)
        · right; refine ⟨h1b, ?_⟩
          have hgt := trapMinScaled_gt_one_imp hdx h1c hp
          set g1 := ts.getD 0 (1, 0, 0)
          set tn := if k + 1 < ts.length then ts.getD (k + 1) (1, 0, 0) else (1, 0, 0)
          have heval : sexticTripleEval (g1.1 - tn.1,
              g1.2.1 - tn.2.1, g1.2.2 - tn.2.2) p.1 p.2 =
              sexticTripleEval g1 p.1 p.2 - sexticTripleEval tn p.1 p.2 := by
            simp only [sexticTripleEval_def]; push_cast; ring
          exact heval ▸ hgt
      · rw [ite_eq_right_iff.mpr (fun h ↦ (htr h).elim)] at h1
        left
        obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
        rw [decide_eq_true_eq] at h1a h1b
        have hgt1 := trapMinScaled_gt_one_imp hdx h1a hp
        have hgt2 := trapMinScaled_gt_one_imp hdx h1b hp
        have heq2 : sexticTripleEval (1 - tr.1, -tr.2.1, -tr.2.2) p.1 p.2 =
            1 - sexticTripleEval tr p.1 p.2 := by
          simp only [sexticTripleEval_def]; push_cast; ring
        exact ⟨hgt1, by linarith only [hgt2, heq2]⟩
    | succ idx' =>
      have hdrop' : ts.drop (k + 1) = rest := by
        rw [← List.drop_drop, hdrop]; rfl
      have hrec := ih (k + 1) hdrop' hok.2 idx'
      have hidx_val : (idx'.succ : ℕ) = idx'.1 + 1 := rfl
      simpa only [Fin.getElem_fin, List.getElem_cons_succ, hidx_val, Nat.add_assoc,
        Nat.add_left_comm 1, Nat.add_comm 1] using hrec

private lemma checkArccosLo_sound {pLo a : ℤ} (h : checkArccosLo pLo a = true) :
    (pLo : ℝ) / (angleScale : ℝ) ≤ Real.arccos (-((a : ℝ) / (gridScale : ℝ)) / 2) := by
  simp only [checkArccosLo, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := arccos_lower_of_cos_ge h.1.1 h.1.2 h.2
  have heq : -(a : ℝ) / (2 * (gridScale : ℝ)) = -((a : ℝ) / (gridScale : ℝ)) / 2 := by ring
  rwa [heq] at h1

private lemma checkArccosHi_sound {pHi a : ℤ} (h : checkArccosHi pHi a = true) :
    Real.arccos (-((a : ℝ) / (gridScale : ℝ)) / 2) ≤ (pHi : ℝ) / (angleScale : ℝ) := by
  simp only [checkArccosHi, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := arccos_upper_of_cos_le h.1.1 h.1.2 h.2
  have heq : -(a : ℝ) / (2 * (gridScale : ℝ)) = -((a : ℝ) / (gridScale : ℝ)) / 2 := by ring
  rwa [heq] at h1

private lemma checkSqrtBoth_sound {sLo sHi a : ℤ} (h : checkSqrtBoth sLo sHi a = true) :
    (sLo : ℝ) / (angleScale : ℝ) ≤ Real.sqrt (4 - ((a : ℝ) / (gridScale : ℝ)) ^ 2) ∧
      Real.sqrt (4 - ((a : ℝ) / (gridScale : ℝ)) ^ 2) ≤ (sHi : ℝ) / (angleScale : ℝ) := by
  simp only [checkSqrtBoth, Bool.and_eq_true, decide_eq_true_eq] at h
  exact sqrt_four_sub_bounds h.1.1.1.le h.1.1.2 h.1.2 h.2

/-- Soundness of `checkTrap`: a verified trapezoid is contained in `inStr2Cell` with margin
$\varepsilon = 1/S^2$ and its pushforward Lebesgue integral is at least `t.wt / weightScale`. -/
theorem checkTrap_sound {t : VerifiedTrapezoid} (h : checkTrap t = true) :
    ∃ (hk : t.rk < 40),
      (∀ p ∈ trapSet t, inStr2Cell ⟨t.rk, hk⟩ (1 / (gridScale : ℝ) ^ 2) p.1 p.2) ∧
      ENNReal.ofReal ((t.wt : ℝ) / (weightScale : ℝ)) ≤
        ∫⁻ α in trapSet t, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
  dsimp only [checkTrap] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hdom, hang⟩, hsqrt⟩, hwt⟩, hcell⟩ := h
  simp only [decide_eq_true_eq] at hdom hang hsqrt hwt
  rcases hdom with ⟨⟨⟨⟨⟨⟨⟨⟨hay00, hay01⟩, hax0⟩, hay10⟩, hay11⟩, hax1y⟩, hdx⟩, hax1⟩, hrk⟩
  have hdom' : -2 * gridScale < t.ay00 ∧ t.ay00 ≤ t.ay01 ∧ t.ay01 < t.ax0 ∧
      -2 * gridScale < t.ay10 ∧ t.ay10 ≤ t.ay11 ∧ t.ay11 < t.ax0 + t.dx ∧
      0 < t.dx ∧ t.ax0 + t.dx < 2 * gridScale :=
    ⟨hay00, hay01, hax0, hay10, hay11, hax1y, hdx, hax1⟩
  refine ⟨hrk, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨hp1_gt, hp1_lt, hp2_gt, hp2_lt, _⟩ := trapSet_mem_bounds hdom' hp
    refine ⟨hp1_gt, hp1_lt, hp2_gt, hp2_lt, ?_⟩
    have hlist := checkCellList_sound hdx (sexticTriples ⟨t.rk, hrk⟩) 0
      (sexticTriples ⟨t.rk, hrk⟩) rfl hcell hp
    simpa using hlist
  · rcases hang with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpx0l, hpx0h⟩, hpx1l⟩, hpx1h⟩, hpy00⟩, hpy01⟩, hpy10⟩, hpy11⟩,
        hpxo⟩, hpyo0⟩, hpyo1⟩
    rcases hsqrt with ⟨⟨⟨⟨⟨hsx0, hsx1⟩, hsY0_pos⟩, hsY0_sq⟩, hsY1_pos⟩, hsY1_sq⟩
    have hsx0' := checkSqrtBoth_sound hsx0
    have hsx1' := checkSqrtBoth_sound hsx1
    have hsY0_hi : (4 * gridScale ^ 2 - max (|t.ay00|) (|t.ay10|) ^ 2) * angleScale ^ 2 ≤
        (2 * angleScale) ^ 2 * gridScale ^ 2 := by
      have h1 : (2 * angleScale) ^ 2 * gridScale ^ 2 = 4 * gridScale ^ 2 * angleScale ^ 2 := by ring
      have h2 : (4 * gridScale ^ 2 - max (|t.ay00|) (|t.ay10|) ^ 2) * angleScale ^ 2 =
          4 * gridScale ^ 2 * angleScale ^ 2 - max (|t.ay00|) (|t.ay10|) ^ 2 * angleScale ^ 2 := by
        ring
      have h3 : 0 ≤ max (|t.ay00|) (|t.ay10|) ^ 2 * angleScale ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith only [h1, h2, h3]
    have hsY1_hi : (4 * gridScale ^ 2 - max (|t.ay01|) (|t.ay11|) ^ 2) * angleScale ^ 2 ≤
        (2 * angleScale) ^ 2 * gridScale ^ 2 := by
      have h1 : (2 * angleScale) ^ 2 * gridScale ^ 2 = 4 * gridScale ^ 2 * angleScale ^ 2 := by ring
      have h2 : (4 * gridScale ^ 2 - max (|t.ay01|) (|t.ay11|) ^ 2) * angleScale ^ 2 =
          4 * gridScale ^ 2 * angleScale ^ 2 - max (|t.ay01|) (|t.ay11|) ^ 2 * angleScale ^ 2 := by
        ring
      have h3 : 0 ≤ max (|t.ay01|) (|t.ay11|) ^ 2 * angleScale ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith only [h1, h2, h3]
    have hsY0_le_2Q : t.sYLo ≤ 2 * angleScale := by
      have hG : (0 : ℤ) < gridScale := by rw [gridScale_def]; norm_num
      have hQ : (0 : ℤ) < angleScale := by rw [angleScale_def]; norm_num
      have hmul_sq : (t.sYLo * gridScale) ^ 2 ≤ (2 * angleScale * gridScale) ^ 2 := by
        have h1 : (t.sYLo * gridScale) ^ 2 = t.sYLo ^ 2 * gridScale ^ 2 := by ring
        have h2 : (2 * angleScale * gridScale) ^ 2 = (2 * angleScale) ^ 2 * gridScale ^ 2 := by ring
        linarith only [hsY0_sq, hsY0_hi, h1, h2]
      have habs := abs_le_of_sq_le_sq' hmul_sq (by positivity)
      exact le_of_mul_le_mul_right habs.2 hG
    have hsY1_le_2Q : t.sYHi ≤ 2 * angleScale := by
      have hG : (0 : ℤ) < gridScale := by rw [gridScale_def]; norm_num
      have hQ : (0 : ℤ) < angleScale := by rw [angleScale_def]; norm_num
      have hmul_sq : (t.sYHi * gridScale) ^ 2 ≤ (2 * angleScale * gridScale) ^ 2 := by
        have h1 : (t.sYHi * gridScale) ^ 2 = t.sYHi ^ 2 * gridScale ^ 2 := by ring
        have h2 : (2 * angleScale * gridScale) ^ 2 = (2 * angleScale) ^ 2 * gridScale ^ 2 := by ring
        linarith only [hsY1_sq, hsY1_hi, h1, h2]
      have habs := abs_le_of_sq_le_sq' hmul_sq (by positivity)
      exact le_of_mul_le_mul_right habs.2 hG
    have hsY0_raw : (t.sYLo : ℝ) / (angleScale : ℝ) ≤
        Real.sqrt (4 - ((max (|t.ay00|) (|t.ay10|) : ℤ) : ℝ) ^ 2 / (gridScale : ℝ) ^ 2) := by
      have h0 := (sqrt_four_sub_bounds (sHi := 2 * angleScale) hsY0_pos.le hsY0_le_2Q
        hsY0_sq hsY0_hi).1
      rwa [div_pow] at h0
    have hsY1_raw : (t.sYHi : ℝ) / (angleScale : ℝ) ≤
        Real.sqrt (4 - ((max (|t.ay01|) (|t.ay11|) : ℤ) : ℝ) ^ 2 / (gridScale : ℝ) ^ 2) := by
      have h1 := (sqrt_four_sub_bounds (sHi := 2 * angleScale) hsY1_pos.le hsY1_le_2Q
        hsY1_sq hsY1_hi).1
      rwa [div_pow] at h1
    exact trapSet_lintegral_ge hdom' ⟨hpxo, hpyo0, hpyo1⟩
      ⟨checkArccosLo_sound hpx0l, checkArccosHi_sound hpx0h,
        checkArccosLo_sound hpx1l, checkArccosHi_sound hpx1h⟩
      ⟨hsx0'.1, hsx0'.2, hsx1'.1, hsx1'.2⟩
      ⟨checkArccosHi_sound hpy00, checkArccosLo_sound hpy01,
        checkArccosHi_sound hpy10, checkArccosLo_sound hpy11⟩
      ⟨hsY0_pos, hsY1_pos, hsY0_raw, hsY1_raw⟩ hwt

/-- Soundness of `trapNonOverlap`: verified non-overlapping trapezoids intersect in a set of
$2$-dimensional Lebesgue measure zero. -/
theorem trapNonOverlap_sound {t₁ t₂ : VerifiedTrapezoid}
    (hdx1 : 0 < t₁.dx) (hdx2 : 0 < t₂.dx) (h : trapNonOverlap t₁ t₂ = true) :
    (volume : Measure (ℝ × ℝ)) (trapSet t₁ ∩ trapSet t₂) = 0 := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hdx1_r : (0 : ℝ) < (t₁.dx : ℝ) := by exact_mod_cast hdx1
  have hdx2_r : (0 : ℝ) < (t₂.dx : ℝ) := by exact_mod_cast hdx2
  rw [Measure.volume_eq_prod,
    Measure.prod_apply ((measurableSet_trapSet t₁).inter (measurableSet_trapSet t₂))]
  set xlo : ℤ := max t₁.ax0 t₂.ax0
  set xhi : ℤ := min (t₁.ax0 + t₁.dx) (t₂.ax0 + t₂.dx)
  have hslice_mem : ∀ (t : VerifiedTrapezoid) (ht : 0 < t.dx) (x y : ℝ),
      (x, y) ∈ trapSet t →
        (t.ax0 : ℝ) / (gridScale : ℝ) ≤ x ∧
        x ≤ ((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ) ∧
        ((t.ay00 : ℝ) * (t.dx : ℝ) +
          ((t.ay10 : ℝ) - (t.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t.ax0 : ℝ))) /
          ((gridScale : ℝ) * (t.dx : ℝ)) ≤ y ∧
        y ≤ ((t.ay01 : ℝ) * (t.dx : ℝ) +
          ((t.ay11 : ℝ) - (t.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t.ax0 : ℝ))) /
          ((gridScale : ℝ) * (t.dx : ℝ)) := by
    intro t ht x y hmem
    obtain ⟨u, hu, hx_eq, hy_mem⟩ := hmem
    dsimp only at hx_eq hy_mem
    have htdx : (0 : ℝ) < (t.dx : ℝ) := by exact_mod_cast ht
    have hx_ord : (t.ax0 : ℝ) / (gridScale : ℝ) ≤ ((t.ax0 + t.dx : ℤ) : ℝ) / (gridScale : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : t.ax0 ≤ t.ax0 + t.dx)) hS.le
    have hu_eq : u = ((gridScale : ℝ) * x - (t.ax0 : ℝ)) / (t.dx : ℝ) := by
      rw [hx_eq]; push_cast; field_simp [hS.ne', htdx.ne']; ring
    have hy_lo_eq : (1 - u) * ((t.ay00 : ℝ) / (gridScale : ℝ)) +
        u * ((t.ay10 : ℝ) / (gridScale : ℝ)) =
        ((t.ay00 : ℝ) * (t.dx : ℝ) +
          ((t.ay10 : ℝ) - (t.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t.ax0 : ℝ))) /
          ((gridScale : ℝ) * (t.dx : ℝ)) := by
      rw [hu_eq]; field_simp [hS.ne', htdx.ne']; ring
    have hy_hi_eq : (1 - u) * ((t.ay01 : ℝ) / (gridScale : ℝ)) +
        u * ((t.ay11 : ℝ) / (gridScale : ℝ)) =
        ((t.ay01 : ℝ) * (t.dx : ℝ) +
          ((t.ay11 : ℝ) - (t.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t.ax0 : ℝ))) /
          ((gridScale : ℝ) * (t.dx : ℝ)) := by
      rw [hu_eq]; field_simp [hS.ne', htdx.ne']; ring
    exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2],
      hy_lo_eq ▸ hy_mem.1, hy_hi_eq ▸ hy_mem.2⟩
  dsimp only [trapNonOverlap] at h
  split_ifs at h with hx_disj
  · refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := {(xlo : ℝ) / (gridScale : ℝ)}) (fun x hx ↦ ?_)
      (measure_singleton _)
    simp only [mem_ofPred_eq, mem_singleton_iff] at hx ⊢
    by_contra hne
    apply hx
    have hemp : Prod.mk x ⁻¹' (trapSet t₁ ∩ trapSet t₂) = ∅ := by
      ext y; simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      obtain ⟨hx1_lo, hx1_hi, _, _⟩ := hslice_mem t₁ hdx1 x y h1
      obtain ⟨hx2_lo, hx2_hi, _, _⟩ := hslice_mem t₂ hdx2 x y h2
      have hxlo_le : (xlo : ℝ) / (gridScale : ℝ) ≤ x := by
        dsimp [xlo]; rw [Int.cast_max, ← max_div_div_right hS.le]; exact max_le hx1_lo hx2_lo
      have hxhi_le : x ≤ (xhi : ℝ) / (gridScale : ℝ) := by
        dsimp [xhi]; rw [Int.cast_min, ← min_div_div_right hS.le]; exact le_min hx1_hi hx2_hi
      have hxhi_le_xlo : (xhi : ℝ) / (gridScale : ℝ) ≤ (xlo : ℝ) / (gridScale : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hx_disj) hS.le
      exact hne (le_antisymm (le_trans hxhi_le hxhi_le_xlo) hxlo_le)
    rw [hemp, measure_empty, Pi.zero_apply]
  · push Not at hx_disj
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
    by_cases hex : ∃ y, y ∈ Prod.mk x ⁻¹' (trapSet t₁ ∩ trapSet t₂)
    · obtain ⟨y₀, hy₀⟩ := hex
      obtain ⟨hx1_lo, hx1_hi, _, _⟩ := hslice_mem t₁ hdx1 x y₀ hy₀.1
      obtain ⟨hx2_lo, hx2_hi, _, _⟩ := hslice_mem t₂ hdx2 x y₀ hy₀.2
      have hxlo_le : (xlo : ℝ) / (gridScale : ℝ) ≤ x := by
        dsimp [xlo]; rw [Int.cast_max, ← max_div_div_right hS.le]; exact max_le hx1_lo hx2_lo
      have hxhi_le : x ≤ (xhi : ℝ) / (gridScale : ℝ) := by
        dsimp [xhi]; rw [Int.cast_min, ← min_div_div_right hS.le]; exact le_min hx1_hi hx2_hi
      have hsub_aff : ∀ (a₀ b₀ c₀ d₀ : ℝ),
          a₀ ≤ c₀ → b₀ ≤ d₀ →
          a₀ * ((xhi : ℝ) / (gridScale : ℝ) - x) + b₀ * (x - (xlo : ℝ) / (gridScale : ℝ)) ≤
            c₀ * ((xhi : ℝ) / (gridScale : ℝ) - x) + d₀ * (x - (xlo : ℝ) / (gridScale : ℝ)) := by
        intro a₀ b₀ c₀ d₀ hac hbd
        have h1 : 0 ≤ (xhi : ℝ) / (gridScale : ℝ) - x := sub_nonneg.mpr hxhi_le
        have h2 : 0 ≤ x - (xlo : ℝ) / (gridScale : ℝ) := sub_nonneg.mpr hxlo_le
        exact add_le_add (mul_le_mul_of_nonneg_right hac h1) (mul_le_mul_of_nonneg_right hbd h2)
      have hspan : (0 : ℝ) < (xhi : ℝ) / (gridScale : ℝ) - (xlo : ℝ) / (gridScale : ℝ) := by
        rw [← sub_div]; exact div_pos (by exact_mod_cast (by omega : 0 < xhi - xlo)) hS
      rcases h with ⟨hlo_le, hhi_le⟩ | ⟨hlo_le, hhi_le⟩
      · set ycut : ℝ := ((t₁.ay01 : ℝ) * (t₁.dx : ℝ) +
          ((t₁.ay11 : ℝ) - (t₁.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t₁.ax0 : ℝ))) /
          ((gridScale : ℝ) * (t₁.dx : ℝ))
        refine measure_mono_null (t := {ycut}) (fun y hy ↦ ?_) (measure_singleton _)
        obtain ⟨_, _, _, hy1⟩ := hslice_mem t₁ hdx1 x y hy.1
        obtain ⟨_, _, hy2, _⟩ := hslice_mem t₂ hdx2 x y hy.2
        have hycut_le : ycut ≤ ((t₂.ay00 : ℝ) * (t₂.dx : ℝ) +
            ((t₂.ay10 : ℝ) - (t₂.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t₂.ax0 : ℝ))) /
            ((gridScale : ℝ) * (t₂.dx : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hlo_r :
              (((t₁.ay01 * t₁.dx + (t₁.ay11 - t₁.ay01) * (xlo - t₁.ax0)) * t₂.dx : ℤ) : ℝ) ≤
              (((t₂.ay00 * t₂.dx + (t₂.ay10 - t₂.ay00) * (xlo - t₂.ax0)) * t₁.dx : ℤ) : ℝ) := by
            exact_mod_cast hlo_le
          have hhi_r :
              (((t₁.ay01 * t₁.dx + (t₁.ay11 - t₁.ay01) * (xhi - t₁.ax0)) * t₂.dx : ℤ) : ℝ) ≤
              (((t₂.ay00 * t₂.dx + (t₂.ay10 - t₂.ay00) * (xhi - t₂.ax0)) * t₁.dx : ℤ) : ℝ) := by
            exact_mod_cast hhi_le
          push_cast at hlo_r hhi_r
          have hcomb := hsub_aff _ _ _ _ hlo_r hhi_r
          have hid : (((t₁.ay01 : ℝ) * (t₁.dx : ℝ) +
              ((t₁.ay11 : ℝ) - (t₁.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t₁.ax0 : ℝ))) *
              (t₂.dx : ℝ) -
              ((t₂.ay00 : ℝ) * (t₂.dx : ℝ) +
              ((t₂.ay10 : ℝ) - (t₂.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t₂.ax0 : ℝ))) *
              (t₁.dx : ℝ)) * ((xhi : ℝ) / (gridScale : ℝ) - (xlo : ℝ) / (gridScale : ℝ)) =
              ((((t₁.ay01 : ℝ) * (t₁.dx : ℝ) +
                ((t₁.ay11 : ℝ) - (t₁.ay01 : ℝ)) * ((xlo : ℝ) - (t₁.ax0 : ℝ))) * (t₂.dx : ℝ) *
                ((xhi : ℝ) / (gridScale : ℝ) - x) +
                ((t₁.ay01 : ℝ) * (t₁.dx : ℝ) +
                ((t₁.ay11 : ℝ) - (t₁.ay01 : ℝ)) * ((xhi : ℝ) - (t₁.ax0 : ℝ))) * (t₂.dx : ℝ) *
                (x - (xlo : ℝ) / (gridScale : ℝ))) -
              (((t₂.ay00 : ℝ) * (t₂.dx : ℝ) +
                ((t₂.ay10 : ℝ) - (t₂.ay00 : ℝ)) * ((xlo : ℝ) - (t₂.ax0 : ℝ))) * (t₁.dx : ℝ) *
                ((xhi : ℝ) / (gridScale : ℝ) - x) +
                ((t₂.ay00 : ℝ) * (t₂.dx : ℝ) +
                ((t₂.ay10 : ℝ) - (t₂.ay00 : ℝ)) * ((xhi : ℝ) - (t₂.ax0 : ℝ))) * (t₁.dx : ℝ) *
                (x - (xlo : ℝ) / (gridScale : ℝ)))) := by
            field_simp [hS.ne']; ring
          have hmul_le : (((t₁.ay01 : ℝ) * (t₁.dx : ℝ) +
              ((t₁.ay11 : ℝ) - (t₁.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t₁.ax0 : ℝ))) *
              (t₂.dx : ℝ) -
              ((t₂.ay00 : ℝ) * (t₂.dx : ℝ) +
              ((t₂.ay10 : ℝ) - (t₂.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t₂.ax0 : ℝ))) *
              (t₁.dx : ℝ)) * ((xhi : ℝ) / (gridScale : ℝ) - (xlo : ℝ) / (gridScale : ℝ)) ≤ 0 := by
            linarith only [hcomb, hid]
          have hdiff_le := nonpos_of_mul_nonpos_left hmul_le hspan
          have hdiff_scaled := mul_nonpos_of_nonpos_of_nonneg hdiff_le hS.le
          linarith only [hdiff_scaled]
        exact mem_singleton_iff.mpr (le_antisymm hy1 (le_trans hycut_le hy2))
      · set ycut : ℝ := ((t₂.ay01 : ℝ) * (t₂.dx : ℝ) +
          ((t₂.ay11 : ℝ) - (t₂.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t₂.ax0 : ℝ))) /
          ((gridScale : ℝ) * (t₂.dx : ℝ))
        refine measure_mono_null (t := {ycut}) (fun y hy ↦ ?_) (measure_singleton _)
        obtain ⟨_, _, hy1, _⟩ := hslice_mem t₁ hdx1 x y hy.1
        obtain ⟨_, _, _, hy2⟩ := hslice_mem t₂ hdx2 x y hy.2
        have hycut_le : ycut ≤ ((t₁.ay00 : ℝ) * (t₁.dx : ℝ) +
            ((t₁.ay10 : ℝ) - (t₁.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t₁.ax0 : ℝ))) /
            ((gridScale : ℝ) * (t₁.dx : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hlo_r :
              (((t₂.ay01 * t₂.dx + (t₂.ay11 - t₂.ay01) * (xlo - t₂.ax0)) * t₁.dx : ℤ) : ℝ) ≤
              (((t₁.ay00 * t₁.dx + (t₁.ay10 - t₁.ay00) * (xlo - t₁.ax0)) * t₂.dx : ℤ) : ℝ) := by
            exact_mod_cast hlo_le
          have hhi_r :
              (((t₂.ay01 * t₂.dx + (t₂.ay11 - t₂.ay01) * (xhi - t₂.ax0)) * t₁.dx : ℤ) : ℝ) ≤
              (((t₁.ay00 * t₁.dx + (t₁.ay10 - t₁.ay00) * (xhi - t₁.ax0)) * t₂.dx : ℤ) : ℝ) := by
            exact_mod_cast hhi_le
          push_cast at hlo_r hhi_r
          have hcomb := hsub_aff _ _ _ _ hlo_r hhi_r
          have hid : (((t₂.ay01 : ℝ) * (t₂.dx : ℝ) +
              ((t₂.ay11 : ℝ) - (t₂.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t₂.ax0 : ℝ))) *
              (t₁.dx : ℝ) -
              ((t₁.ay00 : ℝ) * (t₁.dx : ℝ) +
              ((t₁.ay10 : ℝ) - (t₁.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t₁.ax0 : ℝ))) *
              (t₂.dx : ℝ)) * ((xhi : ℝ) / (gridScale : ℝ) - (xlo : ℝ) / (gridScale : ℝ)) =
              ((((t₂.ay01 : ℝ) * (t₂.dx : ℝ) +
                ((t₂.ay11 : ℝ) - (t₂.ay01 : ℝ)) * ((xlo : ℝ) - (t₂.ax0 : ℝ))) * (t₁.dx : ℝ) *
                ((xhi : ℝ) / (gridScale : ℝ) - x) +
                ((t₂.ay01 : ℝ) * (t₂.dx : ℝ) +
                ((t₂.ay11 : ℝ) - (t₂.ay01 : ℝ)) * ((xhi : ℝ) - (t₂.ax0 : ℝ))) * (t₁.dx : ℝ) *
                (x - (xlo : ℝ) / (gridScale : ℝ))) -
              (((t₁.ay00 : ℝ) * (t₁.dx : ℝ) +
                ((t₁.ay10 : ℝ) - (t₁.ay00 : ℝ)) * ((xlo : ℝ) - (t₁.ax0 : ℝ))) * (t₂.dx : ℝ) *
                ((xhi : ℝ) / (gridScale : ℝ) - x) +
                ((t₁.ay00 : ℝ) * (t₁.dx : ℝ) +
                ((t₁.ay10 : ℝ) - (t₁.ay00 : ℝ)) * ((xhi : ℝ) - (t₁.ax0 : ℝ))) * (t₂.dx : ℝ) *
                (x - (xlo : ℝ) / (gridScale : ℝ)))) := by
            field_simp [hS.ne']; ring
          have hmul_le : (((t₂.ay01 : ℝ) * (t₂.dx : ℝ) +
              ((t₂.ay11 : ℝ) - (t₂.ay01 : ℝ)) * ((gridScale : ℝ) * x - (t₂.ax0 : ℝ))) *
              (t₁.dx : ℝ) -
              ((t₁.ay00 : ℝ) * (t₁.dx : ℝ) +
              ((t₁.ay10 : ℝ) - (t₁.ay00 : ℝ)) * ((gridScale : ℝ) * x - (t₁.ax0 : ℝ))) *
              (t₂.dx : ℝ)) * ((xhi : ℝ) / (gridScale : ℝ) - (xlo : ℝ) / (gridScale : ℝ)) ≤ 0 := by
            linarith only [hcomb, hid]
          have hdiff_le := nonpos_of_mul_nonpos_left hmul_le hspan
          have hdiff_scaled := mul_nonpos_of_nonpos_of_nonneg hdiff_le hS.le
          linarith only [hdiff_scaled]
        exact mem_singleton_iff.mpr (le_antisymm hy2 (le_trans hycut_le hy1))
    · push Not at hex
      have hemp : Prod.mk x ⁻¹' (trapSet t₁ ∩ trapSet t₂) = ∅ :=
        Set.eq_empty_of_forall_notMem hex
      dsimp only
      rw [hemp, measure_empty]
      rfl

private lemma checkTrap_dom {t : VerifiedTrapezoid} (ht : checkTrap t = true) :
    -2 * gridScale < t.ay00 ∧ t.ay00 ≤ t.ay01 ∧ t.ay01 < t.ax0 ∧
      -2 * gridScale < t.ay10 ∧ t.ay10 ≤ t.ay11 ∧ t.ay11 < t.ax0 + t.dx ∧
      0 < t.dx ∧ t.ax0 + t.dx < 2 * gridScale := by
  dsimp only [checkTrap] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht.1.1.1.1 with ⟨⟨⟨⟨⟨⟨⟨⟨hay00, hay01⟩, hax0⟩, hay10⟩, hay11⟩, hax1y⟩, hdx⟩, hax1⟩, _⟩
  exact ⟨hay00, hay01, hax0, hay10, hay11, hax1y, hdx, hax1⟩

private lemma lintegral_biUnion_traps_ge :
    ∀ (L : List VerifiedTrapezoid),
      (∀ t ∈ L, checkTrap t = true) →
      allPairsNonOverlap L = true →
      ENNReal.ofReal (((L.map (·.wt)).sum : ℝ) / (weightScale : ℝ)) ≤
        ∫⁻ α in ⋃ t ∈ L, trapSet t,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2)))
  | [], _, _ => by simp
  | t :: rest, hcheck, hnonov => by
    simp only [allPairsNonOverlap, Bool.and_eq_true, List.all_eq_true] at hnonov
    have ht_ok := hcheck t (List.mem_cons_self ..)
    have hrest_ok : ∀ s ∈ rest, checkTrap s = true := fun s hs ↦
      hcheck s (List.mem_cons_of_mem _ hs)
    have hdx_t : 0 < t.dx := (checkTrap_dom ht_ok).2.2.2.2.2.2.1
    have hmeas_t : MeasurableSet (trapSet t) := measurableSet_trapSet t
    have hmeas_rest : MeasurableSet (⋃ s ∈ rest, trapSet s) := by
      clear hcheck hnonov ht_ok hrest_ok
      induction rest with
      | nil => simp
      | cons s rs ih =>
        have hcons : (⋃ u ∈ s :: rs, trapSet u) =
            trapSet s ∪ ⋃ u ∈ rs, trapSet u := by ext p; simp
        rw [hcons]
        exact (measurableSet_trapSet s).union ih
    have hinter_null : (volume : Measure (ℝ × ℝ))
        (trapSet t ∩ ⋃ s ∈ rest, trapSet s) = 0 := by
      obtain ⟨hnonov_t, hnonov_rest⟩ := hnonov
      clear hcheck ht_ok hmeas_rest
      induction rest with
      | nil => simp
      | cons s rs ih =>
        have hcons : (⋃ u ∈ s :: rs, trapSet u) =
            trapSet s ∪ ⋃ u ∈ rs, trapSet u := by ext p; simp
        rw [hcons, Set.inter_union_distrib_left]
        have hdx_s : 0 < s.dx := (checkTrap_dom (hrest_ok s (List.mem_cons_self ..))).2.2.2.2.2.2.1
        have hnull_s : (volume : Measure (ℝ × ℝ)) (trapSet t ∩ trapSet s) = 0 :=
          trapNonOverlap_sound hdx_t hdx_s (hnonov_t s (List.mem_cons_self ..))
        have hnull_rs : (volume : Measure (ℝ × ℝ))
            (trapSet t ∩ ⋃ u ∈ rs, trapSet u) = 0 :=
          ih (fun u hu ↦ hrest_ok u (List.mem_cons_of_mem _ hu))
            (fun u hu ↦ hnonov_t u (List.mem_cons_of_mem _ hu))
            (by
              simp only [allPairsNonOverlap, Bool.and_eq_true] at hnonov_rest
              exact hnonov_rest.2)
        exact measure_union_null hnull_s hnull_rs
    have hunion_eq : (⋃ s ∈ t :: rest, trapSet s) =
        trapSet t ∪ ⋃ s ∈ rest, trapSet s := by ext p; simp
    have hadd : ∫⁻ α in trapSet t ∪ ⋃ s ∈ rest, trapSet s,
        ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) =
        (∫⁻ α in trapSet t,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2)))) +
        (∫⁻ α in ⋃ s ∈ rest, trapSet s,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2)))) := by
      set A := trapSet t
      set B := ⋃ s ∈ rest, trapSet s
      have h1 : ∫⁻ α in A ∪ B,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) =
          (∫⁻ α in A, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2)))) +
          ∫⁻ α in B \ A, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
        rw [← Set.union_sdiff_self]
        exact lintegral_union (hmeas_rest.diff hmeas_t) disjoint_sdiff_self_right
      have h2 : ∫⁻ α in B,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) =
          (∫⁻ α in B \ A, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2)))) +
          ∫⁻ α in B ∩ A, ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
        conv_lhs => rw [← Set.sdiff_union_inter B A]
        exact lintegral_union (hmeas_rest.inter hmeas_t) Set.disjoint_sdiff_inter
      have h3 : ∫⁻ α in B ∩ A,
          ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) = 0 :=
        setLIntegral_measure_zero _ _ (by rwa [Set.inter_comm])
      rw [h1, h2, h3, add_zero]
    rw [hunion_eq, hadd, List.map_cons, List.sum_cons, add_div]
    exact le_trans ENNReal.ofReal_add_le
      (add_le_add (checkTrap_sound ht_ok).2.2 (lintegral_biUnion_traps_ge rest hrest_ok hnonov.2))

/-- `verifiedTrapsHalfUnion` is closed in $\mathbb{R}^2$. -/
private theorem isClosed_verifiedTrapsHalfUnion : IsClosed verifiedTrapsHalfUnion := by
  dsimp only [verifiedTrapsHalfUnion]
  suffices h : ∀ L : List VerifiedTrapezoid, IsClosed (⋃ t ∈ L, trapSet t) from h verifiedTraps40
  intro L
  induction L with
  | nil => simp
  | cons t rest ih =>
    have hcons : (⋃ u ∈ t :: rest, trapSet u) =
        trapSet t ∪ ⋃ u ∈ rest, trapSet u := by ext p; simp
    rw [hcons]
    exact (isClosed_trapSet t).union ih

/-- `verifiedTrapsUnion` is closed in $\mathbb{R}^2$. -/
theorem isClosed_verifiedTrapsUnion : IsClosed verifiedTrapsUnion :=
  isClosed_verifiedTrapsHalfUnion.union
    ((Homeomorph.prodComm ℝ ℝ).isClosed_image.mpr isClosed_verifiedTrapsHalfUnion)

private lemma sexticTripleEval_swap (tr : ℤ × ℤ × ℤ) (x y : ℝ) :
    sexticTripleEval tr x y = sexticTripleEval tr y x := by
  simp only [sexticTripleEval_def]; ring

private lemma inStr2Cell_swap {k : Fin 40} {ε α₁ α₂ : ℝ} (h : inStr2Cell k ε α₁ α₂) :
    inStr2Cell k ε α₂ α₁ := by
  refine ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, fun idx ↦ ?_⟩
  have hidx := h.2.2.2.2 idx
  dsimp only at hidx ⊢
  rw [sexticTripleEval_swap] at hidx
  by_cases htr : (sexticTriples k)[idx] = (1, 0, 0)
  · simp only [htr, true_and] at hidx ⊢
    rcases hidx with h1 | h2 | ⟨h3a, h3b⟩
    · exact Or.inl h1
    · right; left; simp only [sexticTripleEval_swap _ α₁ α₂] at h2; exact h2
    · right; right; refine ⟨h3a, ?_⟩; simp only [sexticTripleEval_swap _ α₁ α₂] at h3b; exact h3b
  · simp only [htr, false_and, or_false] at hidx ⊢
    exact hidx

/-- Every point of `verifiedTrapsHalfUnion` lies in $(-2, 2)^2$ with $\alpha_2 < \alpha_1$
and belongs to `inStr2Cell k (1/S^2)` for one of the $40$ sextic multiplier polynomials. -/
private theorem verifiedTrapsHalfUnion_mem_inStr2Cell {α : ℝ × ℝ}
    (hα : α ∈ verifiedTrapsHalfUnion) :
    -2 < α.1 ∧ α.1 < 2 ∧ -2 < α.2 ∧ α.2 < 2 ∧ α.2 < α.1 ∧
      ∃ k : Fin 40, inStr2Cell k (1 / (gridScale : ℝ) ^ 2) α.1 α.2 := by
  dsimp only [verifiedTrapsHalfUnion] at hα
  simp only [mem_iUnion, exists_prop] at hα
  obtain ⟨t, ht_mem, hαt⟩ := hα
  have hcert := verifyAllTraps_eq_true
  dsimp only [verifyAllTraps] at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  obtain ⟨hk, hcell, _⟩ := checkTrap_sound (hcert.1.1 t ht_mem)
  have hmem := hcell α hαt
  obtain ⟨_, _, _, _, hord⟩ := trapSet_mem_bounds (checkTrap_dom (hcert.1.1 t ht_mem)) hαt
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hord, ⟨t.rk, hk⟩, hmem⟩

/-- Every point of `verifiedTrapsUnion` lies in $(-2, 2)^2$ and belongs to `inStr2Cell k (1/S^2)`
for one of the $40$ sextic multiplier polynomials. -/
theorem verifiedTrapsUnion_mem_inStr2Cell {α : ℝ × ℝ} (hα : α ∈ verifiedTrapsUnion) :
    -2 < α.1 ∧ α.1 < 2 ∧ -2 < α.2 ∧ α.2 < 2 ∧
      ∃ k : Fin 40, inStr2Cell k (1 / (gridScale : ℝ) ^ 2) α.1 α.2 := by
  rcases hα with hα | ⟨p, hp, rfl⟩
  · obtain ⟨h1, h2, h3, h4, _, hk⟩ := verifiedTrapsHalfUnion_mem_inStr2Cell hα
    exact ⟨h1, h2, h3, h4, hk⟩
  · obtain ⟨h1, h2, h3, h4, _, k, hk⟩ := verifiedTrapsHalfUnion_mem_inStr2Cell hp
    exact ⟨h3, h4, h1, h2, k, inStr2Cell_swap hk⟩

/-- **Main torus coverage theorem (`SalemParryFRev.tex:730–1000`)**: the closed symmetric lift
of `verifiedTrapsUnion` on `UnitAddTorus (Fin 2)` has Haar measure strictly greater than $1/2$. -/
theorem verifiedTraps_torus_volume_gt_half :
    let E : Set (ℝ × ℝ) :=
      cosParam2 ⁻¹' verifiedTrapsUnion ∩ (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2))
    IsClosed E ∧
      ENNReal.ofReal (1 / 2) <
        (volume : Measure (UnitAddTorus (Fin 2)))
          {x : UnitAddTorus (Fin 2) | foldHalf2 (torusCoord2 x) ∈ E} := by
  intro E
  have hcos_cont : Continuous cosParam2 := by
    change Continuous (fun p : ℝ × ℝ ↦
      (-2 * Real.cos (2 * Real.pi * p.1), -2 * Real.cos (2 * Real.pi * p.2)))
    fun_prop
  have hE_closed : IsClosed E :=
    (isClosed_verifiedTrapsUnion.preimage hcos_cont).inter
      (isClosed_Icc.prod isClosed_Icc)
  have hE_sub : E ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2) :=
    inter_subset_right
  have himg : cosParam2 '' E = verifiedTrapsUnion := by
    ext α
    simp only [mem_image, E, mem_inter_iff, mem_preimage, mem_prod]
    constructor
    · rintro ⟨p, ⟨hp, _⟩, rfl⟩; exact hp
    · intro hα
      obtain ⟨h1a, h1b, h2a, h2b, _⟩ := verifiedTrapsUnion_mem_inStr2Cell hα
      have hpi : 0 < Real.pi := Real.pi_pos
      have hb1 : -1 ≤ -α.1 / 2 ∧ -α.1 / 2 ≤ 1 := ⟨by linarith, by linarith⟩
      have hb2 : -1 ≤ -α.2 / 2 ∧ -α.2 / 2 ≤ 1 := ⟨by linarith, by linarith⟩
      have hc1 : cosParam (Real.arccos (-α.1 / 2) / (2 * Real.pi)) = α.1 := by
        simp only [cosParam_def, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0),
          Real.cos_arccos hb1.1 hb1.2]
        ring
      have hc2 : cosParam (Real.arccos (-α.2 / 2) / (2 * Real.pi)) = α.2 := by
        simp only [cosParam_def, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0),
          Real.cos_arccos hb2.1 hb2.2]
        ring
      have hcos_eq : cosParam2 (Real.arccos (-α.1 / 2) / (2 * Real.pi),
          Real.arccos (-α.2 / 2) / (2 * Real.pi)) = α := Prod.ext hc1 hc2
      refine ⟨(Real.arccos (-α.1 / 2) / (2 * Real.pi),
        Real.arccos (-α.2 / 2) / (2 * Real.pi)), ?_, hcos_eq⟩
      rw [hcos_eq]
      refine ⟨hα, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact div_nonneg (Real.arccos_nonneg _) (by positivity)
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.arccos_le_pi (-α.1 / 2)]
      · exact div_nonneg (Real.arccos_nonneg _) (by positivity)
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.arccos_le_pi (-α.2 / 2)]
  refine ⟨hE_closed, ?_⟩
  rw [volume_torus_symmetric_subset_eq_lintegral_cosParam hE_closed.measurableSet hE_sub, himg]
  have hcert := verifyAllTraps_eq_true
  dsimp only [verifyAllTraps] at hcert
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨hall_ok, hnonov⟩, hsum_gt⟩ := hcert
  have hlist_cast : ∀ (L : List VerifiedTrapezoid),
      ((L.map (fun t : VerifiedTrapezoid ↦ (t.wt : ℝ))).sum) =
        (((L.map (fun t : VerifiedTrapezoid ↦ t.wt)).sum : ℕ) : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons t rest ih => simp [ih]
  have hlint : ENNReal.ofReal ((trapWeightSum : ℝ) / (weightScale : ℝ)) ≤
      ∫⁻ α in verifiedTrapsHalfUnion,
        ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
    have h0 := lintegral_biUnion_traps_ge verifiedTraps40 hall_ok hnonov
    have hsum_eq : ((verifiedTraps40.map (fun t : VerifiedTrapezoid ↦ (t.wt : ℝ))).sum) =
        (trapWeightSum : ℝ) := by
      rw [hlist_cast verifiedTraps40]; rfl
    rwa [hsum_eq] at h0
  have hunion_pre : verifiedTrapsUnion =
      verifiedTrapsHalfUnion ∪ (Prod.swap ⁻¹' verifiedTrapsHalfUnion) := by
    ext p
    simp only [verifiedTrapsUnion, mem_union, mem_image, mem_preimage]
    constructor
    · rintro (hp | ⟨q, hq, rfl⟩)
      · exact Or.inl hp
      · exact Or.inr (by simpa using hq)
    · rintro (hp | hp)
      · exact Or.inl hp
      · exact Or.inr ⟨Prod.swap p, hp, Prod.swap_swap p⟩
  have hdisj_half : Disjoint verifiedTrapsHalfUnion (Prod.swap ⁻¹' verifiedTrapsHalfUnion) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 := (verifiedTrapsHalfUnion_mem_inStr2Cell hp1).2.2.2.2.1
    have h2 := (verifiedTrapsHalfUnion_mem_inStr2Cell hp2).2.2.2.2.1
    simp only [Prod.fst_swap, Prod.snd_swap] at h2
    linarith
  have hmeas_half : MeasurableSet verifiedTrapsHalfUnion :=
    isClosed_verifiedTrapsHalfUnion.measurableSet
  have hmeas_swap : MeasurableSet (Prod.swap ⁻¹' verifiedTrapsHalfUnion) :=
    (isClosed_verifiedTrapsHalfUnion.preimage continuous_swap).measurableSet
  let f : ℝ × ℝ → ℝ≥0∞ := fun α ↦
    ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2)))
  have hf_swap : ∀ α : ℝ × ℝ, f (Prod.swap α) = f α := by
    intro α
    dsimp [f]
    rw [mul_comm (4 - α.2 ^ 2)]
  have hswap_lint :
      (∫⁻ α in Prod.swap ⁻¹' verifiedTrapsHalfUnion, f α) =
        ∫⁻ α in verifiedTrapsHalfUnion, f α := by
    rw [← lintegral_indicator hmeas_swap, ← lintegral_indicator hmeas_half, Measure.volume_eq_prod]
    have hind_eq : (Prod.swap ⁻¹' verifiedTrapsHalfUnion).indicator f =
        fun α : ℝ × ℝ ↦ (verifiedTrapsHalfUnion.indicator f) α.swap := by
      ext α
      by_cases hα : α.swap ∈ verifiedTrapsHalfUnion
      · simp [Set.indicator_of_mem, hα, hf_swap]
      · simp [Set.indicator_of_notMem, hα]
    rw [hind_eq]
    exact lintegral_prod_swap (verifiedTrapsHalfUnion.indicator f)
  have hW : (0 : ℝ) < (weightScale : ℝ) := by rw [weightScale_def]; norm_num
  have hwt_nn : 0 ≤ (trapWeightSum : ℝ) / (weightScale : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hW.le
  have hlint_symm : ENNReal.ofReal (2 * ((trapWeightSum : ℝ) / (weightScale : ℝ))) ≤
      ∫⁻ α in verifiedTrapsUnion,
        ENNReal.ofReal (1 / Real.sqrt ((4 - α.1 ^ 2) * (4 - α.2 ^ 2))) := by
    rw [two_mul, ENNReal.ofReal_add hwt_nn hwt_nn,
      hunion_pre, lintegral_union hmeas_swap hdisj_half, hswap_lint]
    exact add_le_add hlint hlint
  have hpi_lt : Real.pi < 3927 / 1250 := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hgt_real : (1 / 2 : ℝ) <
      (1 / Real.pi ^ 2) * (2 * ((trapWeightSum : ℝ) / (weightScale : ℝ))) := by
    have hsum_r : ((3927 * 3927 * weightScale : ℤ) : ℝ) <
        ((4 * (trapWeightSum : ℤ) * 1250 * 1250 : ℤ) : ℝ) := by exact_mod_cast hsum_gt
    push_cast at hsum_r
    set Wsum : ℝ := (trapWeightSum : ℝ)
    clear_value Wsum
    have hpi_sq : Real.pi ^ 2 < (3927 / 1250 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hpi_lt hpi_pos.le (by norm_num)
    have h1 : (weightScale : ℝ) * Real.pi ^ 2 <
        (weightScale : ℝ) * (15421329 / 1562500 : ℝ) := by
      have h1' := mul_lt_mul_of_pos_left hpi_sq hW
      norm_num at h1'
      exact h1'
    have h2 : (weightScale : ℝ) * (15421329 / 1562500 : ℝ) < 4 * Wsum := by
      linarith only [hsum_r]
    have h3 : (weightScale : ℝ) * Real.pi ^ 2 < 4 * Wsum := lt_trans h1 h2
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h4 : 1 * Real.pi ^ 2 * (weightScale : ℝ) <
        2 * (Wsum / (weightScale : ℝ)) * 2 * (weightScale : ℝ) := by
      have heq : 2 * (Wsum / (weightScale : ℝ)) * 2 * (weightScale : ℝ) = 4 * Wsum := by
        field_simp [hW.ne']; ring
      rw [heq]; linarith only [h3]
    exact lt_of_mul_lt_mul_right h4 hW.le
  refine lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hgt_real])).mpr hgt_real) ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left hlint_symm (by positivity)

end CertificateSoundness

end Papers.arxiv_2206_06675

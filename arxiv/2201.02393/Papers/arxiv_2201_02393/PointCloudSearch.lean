module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommarivaa, Marco Vianello, "InRS:
   implementing the indicator function of NURBS-shaped planar domains", arXiv:2201.02393,
   https://arxiv.org/abs/2201.02393. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2201_02393.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Basic

/-!
# Sorted Point-Cloud Binary Search and Polygonal Boundary Approximation

This module formalizes the sorted point-cloud binary-search localization strategy (`inRS2`), its
comparison-count and mean box-membership bounds, and the piecewise-linear polygonal approximation
error and side-count scaling analysis for rational spline boundaries from Section 2 of Alvise
Sommariva and Marco Vianello, *"inRS: implementing the indicator function of NURBS-shaped planar
domains"*, `arXiv:2201.02393v1` (`inrs0.tex`, lines 586–628 and
695–733), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02393.bisectSteps`, `Papers.arxiv_2201_02393.lowerBoundIdx`,
  `Papers.arxiv_2201_02393.upperBoundIdx`,
  `Papers.arxiv_2201_02393.mem_Ico_lowerBoundIdx_upperBoundIdx_iff`,
  `Papers.arxiv_2201_02393.totalBinarySearchSteps_le`: midpoint binary search on real arrays,
  exact index-slice characterization on `x`-sorted planar point clouds, and ceiling-logarithm
  comparison bounds.
* `Papers.arxiv_2201_02393.sortedBoxCandidates`, `Papers.arxiv_2201_02393.sortPointsByRe`,
  `Papers.arxiv_2201_02393.inBoxCount`, `Papers.arxiv_2201_02393.meanInBoxCount`:
  equivalence of box-outer sorted-slice filtering (`inRS2`) with point-outer scanning (`inRS1`),
  point sorting by real part, and the mean box-membership identity for root-solve pairs.
* `Papers.arxiv_2201_02393.spanNode`, `Papers.arxiv_2201_02393.RationalSplineSpan.linearApprox`,
  `Papers.arxiv_2201_02393.abs_sub_linearInterp_le_div_eight`,
  `Papers.arxiv_2201_02393.abs_sub_linearInterp_le`,
  `Papers.arxiv_2201_02393.exists_span_linearApprox_error_sq`,
  `Papers.arxiv_2201_02393.exists_polygonal_side_count_inv_sqrt`: uniform piecewise-linear
  boundary interpolation, quadratic step-size error bounds, and `O(ε⁻¹/²)` side-count bounds.

## Source correspondence

* Section 2, `inRS1` vs. `inRS2` sorted binary-search localization (`inrs0.tex:586-628`,
  Equations (7) , (9) , Table 1 ):
  `bisectSteps`, `lowerBoundIdx`, `upperBoundIdx`, `mem_Ico_lowerBoundIdx_upperBoundIdx_iff`,
  `totalBinarySearchSteps_le`, `sortedBoxCandidates`, `sortedBoxCandidates_eq_filter`,
  `sortPointsByRe`, `inBoxCount`, `meanInBoxCount`, `sum_inBoxCount_eq_mul_meanInBoxCount`.
* Section 2, Remark on polygonal approximation (`inrs0.tex:695-733`, Table 2 ):
  `spanNode`, `RationalSplineSpan.linearApprox`, `abs_sub_linearInterp_le_div_eight`,
  `abs_sub_linearInterp_le`, `exists_span_linearApprox_error_sq`,
  `exists_polygonal_side_count_inv_sqrt`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_02393

/-! ### 1. Midpoint Binary Search on Real Arrays and Step-Count Bounds -/

/-- Exact worst-case midpoint-bisection step count on a half-open index range of width `len`. -/
def bisectSteps (len : ℕ) : ℕ := if len = 0 then 0 else 1 + bisectSteps (len / 2)
termination_by len
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)
/-- Definitional unfolding equation for `bisectSteps`. -/
theorem bisectSteps_def (len : ℕ) :
    bisectSteps len = if len = 0 then 0 else 1 + bisectSteps (len / 2) := by rw [bisectSteps]
/-- On an empty index range of width `0`, `bisectSteps` performs `0` midpoint comparisons. -/
@[simp, grind =] theorem bisectSteps_zero : bisectSteps 0 = 0 := by rw [bisectSteps_def]; simp
/-- On a nonempty range of width `len > 0`, `bisectSteps len = 1 + bisectSteps (len / 2)`. -/
theorem bisectSteps_pos_eq {len : ℕ} (hlen : 0 < len) :
    bisectSteps len = 1 + bisectSteps (len / 2) := by
  rw [bisectSteps_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hlen.ne')]

/-- Exact identity `bisectSteps M = Nat.clog 2 (M + 1)`. -/
theorem bisectSteps_eq_clog (M : ℕ) : bisectSteps M = Nat.clog 2 (M + 1) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · rw [bisectSteps_pos_eq hM, Nat.clog_of_one_lt (by decide) (by omega : 1 < M + 1),
        show (M + 1 + 2 - 1) / 2 = M / 2 + 1 by omega,
        ih (M / 2) (Nat.div_lt_self hM (by decide)), Nat.add_comm]
/-- Monotonicity of `bisectSteps` with respect to interval width. -/
theorem bisectSteps_mono : Monotone bisectSteps := fun _ _ h ↦ by
  simpa only [bisectSteps_eq_clog] using Nat.clog_mono_right 2 (Nat.add_le_add_right h 1)
/-- Upper bound `bisectSteps M ≤ Nat.clog 2 (M + 1)` on midpoint-bisection depth over `M` points. -/
theorem bisectSteps_le_clog (M : ℕ) : bisectSteps M ≤ Nat.clog 2 (M + 1) :=
  (bisectSteps_eq_clog M).le

/-- Midpoint binary search on `[lo, hi)` within `xs : Array ℝ` for `pred : ℝ → Bool`, returning
`(partitionIndex, comparisonCount)`. -/
def bisectRange (xs : Array ℝ) (pred : ℝ → Bool) (lo hi : ℕ) (hhi : hi ≤ xs.size) : ℕ × ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    have hmid_lt : mid < hi := by omega
    if pred (xs[mid]'(hmid_lt.trans_le hhi)) then
      let res := bisectRange xs pred lo mid (hmid_lt.le.trans hhi); (res.1, 1 + res.2)
    else
      let res := bisectRange xs pred (mid + 1) hi hhi; (res.1, 1 + res.2)
  else (lo, 0)
termination_by hi - lo
decreasing_by all_goals omega

private lemma bisectRange_bounds (xs : Array ℝ) (pred : ℝ → Bool) (lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi ≤ xs.size) :
    lo ≤ (bisectRange xs pred lo hi hhi).1 ∧ (bisectRange xs pred lo hi hhi).1 ≤ hi ∧
    (bisectRange xs pred lo hi hhi).2 ≤ bisectSteps (hi - lo) := by
  fun_induction bisectRange xs pred lo hi hhi with
  | case1 lo hi hhi h mid hmid_lt _ res ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine ⟨h1, h2.trans hmid_lt.le, ?_⟩; rw [bisectSteps_pos_eq (by omega : 0 < hi - lo)]
    exact Nat.add_le_add_left (h3.trans (bisectSteps_mono (by omega))) 1
  | case2 lo hi hhi h mid hmid_lt _ res ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine ⟨(by omega : lo ≤ mid + 1).trans h1, h2, ?_⟩
    rw [bisectSteps_pos_eq (by omega : 0 < hi - lo)]
    exact Nat.add_le_add_left (h3.trans (bisectSteps_mono (by omega))) 1
  | case3 lo hi hhi h => simp [show hi - lo = 0 by omega, hlo]

private lemma bisectRange_spec {xs : Array ℝ} {pred : ℝ → Bool}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size),
      i ≤ j → pred xs[i] = true → pred xs[j] = true)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ xs.size)
    (hleft : ∀ j (hj : j < xs.size), j < lo → pred xs[j] = false)
    (hright : ∀ j (hj : j < xs.size), hi ≤ j → pred xs[j] = true) :
    (∀ j (hj : j < xs.size), j < (bisectRange xs pred lo hi hhi).1 → pred xs[j] = false) ∧
    (∀ j (hj : j < xs.size), (bisectRange xs pred lo hi hhi).1 ≤ j → pred xs[j] = true) := by
  fun_induction bisectRange xs pred lo hi hhi with
  | case1 lo hi hhi h mid hmid_lt hpred res ih =>
    exact ih (by omega) hleft fun j hj hmj ↦ hmono mid j (hmid_lt.trans_le hhi) hj hmj hpred
  | case2 lo hi hhi h mid hmid_lt hpred res ih =>
    refine ih (by omega) (fun j hj hjm ↦ Bool.eq_false_iff.mpr fun hpj ↦ ?_) hright
    exact hpred (hmono j mid hj (hmid_lt.trans_le hhi) (by omega) hpj)
  | case3 lo hi hhi h =>
    have heq : lo = hi := by omega
    subst heq; exact ⟨hleft, hright⟩

/-- Lower-bound midpoint binary search on `xs : Array ℝ` for `a ≤ xs[mid]`. -/
def lowerBoundIdx (xs : Array ℝ) (a : ℝ) : ℕ :=
  (bisectRange xs (fun x ↦ decide (a ≤ x)) 0 xs.size le_rfl).1
/-- Definitional formula for `lowerBoundIdx`. -/
theorem lowerBoundIdx_def (xs : Array ℝ) (a : ℝ) :
    lowerBoundIdx xs a = (bisectRange xs (fun x ↦ decide (a ≤ x)) 0 xs.size le_rfl).1 := by rfl
/-- Upper-bound midpoint binary search on `xs : Array ℝ` for `b < xs[mid]`. -/
def upperBoundIdx (xs : Array ℝ) (b : ℝ) : ℕ :=
  (bisectRange xs (fun x ↦ decide (b < x)) 0 xs.size le_rfl).1
/-- Definitional formula for `upperBoundIdx`. -/
theorem upperBoundIdx_def (xs : Array ℝ) (b : ℝ) :
    upperBoundIdx xs b = (bisectRange xs (fun x ↦ decide (b < x)) 0 xs.size le_rfl).1 := by rfl

/-- `lowerBoundIdx xs a` never exceeds `xs.size`. -/
theorem lowerBoundIdx_le_size (xs : Array ℝ) (a : ℝ) : lowerBoundIdx xs a ≤ xs.size :=
  (bisectRange_bounds xs (fun x ↦ decide (a ≤ x)) 0 xs.size (Nat.zero_le _) le_rfl).2.1
/-- `upperBoundIdx xs b` never exceeds `xs.size`. -/
theorem upperBoundIdx_le_size (xs : Array ℝ) (b : ℝ) : upperBoundIdx xs b ≤ xs.size :=
  (bisectRange_bounds xs (fun x ↦ decide (b < x)) 0 xs.size (Nat.zero_le _) le_rfl).2.1
/-- Every call to `bisectRange` on `[0, xs.size)` executes at most `bisectSteps xs.size` midpoint
comparisons. -/
theorem bisectRange_steps_le_bisectSteps (xs : Array ℝ) (pred : ℝ → Bool) :
    (bisectRange xs pred 0 xs.size le_rfl).2 ≤ bisectSteps xs.size := by
  simpa using (bisectRange_bounds xs pred 0 xs.size (Nat.zero_le _) le_rfl).2.2

private lemma lowerBoundIdx_spec {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j]) (a : ℝ) :
    (∀ j (hj : j < xs.size), j < lowerBoundIdx xs a → decide (a ≤ xs[j]) = false) ∧
    (∀ j (hj : j < xs.size), lowerBoundIdx xs a ≤ j → decide (a ≤ xs[j]) = true) :=
  bisectRange_spec (pred := fun x ↦ decide (a ≤ x))
    (fun _ _ hi hj hij ha ↦ decide_eq_true ((of_decide_eq_true ha).trans (hmono _ _ hi hj hij)))
    0 xs.size (Nat.zero_le _) le_rfl (by simp) (fun _ hj hge ↦ absurd hj (not_lt_of_ge hge))

private lemma upperBoundIdx_spec {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j]) (b : ℝ) :
    (∀ j (hj : j < xs.size), j < upperBoundIdx xs b → decide (b < xs[j]) = false) ∧
    (∀ j (hj : j < xs.size), upperBoundIdx xs b ≤ j → decide (b < xs[j]) = true) :=
  bisectRange_spec (pred := fun x ↦ decide (b < x))
    (fun _ _ hi hj hij hb ↦ decide_eq_true ((of_decide_eq_true hb).trans_le (hmono _ _ hi hj hij)))
    0 xs.size (Nat.zero_le _) le_rfl (by simp) (fun _ hj hge ↦ absurd hj (not_lt_of_ge hge))

/-- On a nondecreasing array `xs`, every entry at `j ≥ lowerBoundIdx xs a` satisfies `a ≤ xs[j]`. -/
theorem le_getElem_of_lowerBoundIdx_le {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    (a : ℝ) {j : ℕ} (hj : j < xs.size) (hij : lowerBoundIdx xs a ≤ j) : a ≤ xs[j] :=
  of_decide_eq_true ((lowerBoundIdx_spec hmono a).2 j hj hij)
/-- On a nondecreasing array `xs`, every entry before `lowerBoundIdx xs a` satisfies `xs[j] < a`. -/
theorem getElem_lt_of_lt_lowerBoundIdx {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    (a : ℝ) {j : ℕ} (hj : j < lowerBoundIdx xs a) :
    xs[j]'(hj.trans_le (lowerBoundIdx_le_size xs a)) < a :=
  lt_of_not_ge <| of_decide_eq_false <|
    (lowerBoundIdx_spec hmono a).1 j (hj.trans_le (lowerBoundIdx_le_size xs a)) hj
/-- Minimality characterization of `lowerBoundIdx` on a nondecreasing array `xs`. -/
theorem lowerBoundIdx_le_iff_forall {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j]) (a : ℝ) (i : ℕ) :
    lowerBoundIdx xs a ≤ i ↔ ∀ j (hj : j < xs.size), i ≤ j → a ≤ xs[j] :=
  ⟨fun hle j hj hij ↦ le_getElem_of_lowerBoundIdx_le hmono a hj (hle.trans hij), fun hall ↦ by
    by_contra hlt; have hi_lt := Nat.lt_of_not_ge hlt
    exact not_le_of_gt (getElem_lt_of_lt_lowerBoundIdx hmono a hi_lt)
      (hall i (hi_lt.trans_le (lowerBoundIdx_le_size xs a)) le_rfl)⟩
/-- Pointwise index characterization `lowerBoundIdx xs a ≤ k ↔ a ≤ xs[k]` on nondecreasing `xs`. -/
theorem lowerBoundIdx_le_iff {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    (a : ℝ) {k : ℕ} (hk : k < xs.size) : lowerBoundIdx xs a ≤ k ↔ a ≤ xs[k] :=
  ⟨le_getElem_of_lowerBoundIdx_le hmono a hk,
    fun hak ↦ not_lt.mp fun hlt ↦ not_le_of_gt (getElem_lt_of_lt_lowerBoundIdx hmono a hlt) hak⟩

/-- On a nondecreasing array `xs`, every entry at `j ≥ upperBoundIdx xs b` satisfies `b < xs[j]`. -/
theorem lt_getElem_of_upperBoundIdx_le {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    (b : ℝ) {j : ℕ} (hj : j < xs.size) (hij : upperBoundIdx xs b ≤ j) : b < xs[j] :=
  of_decide_eq_true ((upperBoundIdx_spec hmono b).2 j hj hij)
/-- On a nondecreasing array `xs`, every entry before `upperBoundIdx xs b` satisfies `xs[j] ≤ b`. -/
theorem getElem_le_of_lt_upperBoundIdx {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    (b : ℝ) {j : ℕ} (hj : j < upperBoundIdx xs b) :
    xs[j]'(hj.trans_le (upperBoundIdx_le_size xs b)) ≤ b :=
  not_lt.mp <| of_decide_eq_false <|
    (upperBoundIdx_spec hmono b).1 j (hj.trans_le (upperBoundIdx_le_size xs b)) hj
/-- Minimality characterization of `upperBoundIdx` on a nondecreasing array `xs`. -/
theorem upperBoundIdx_le_iff_forall {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j]) (b : ℝ) (i : ℕ) :
    upperBoundIdx xs b ≤ i ↔ ∀ j (hj : j < xs.size), i ≤ j → b < xs[j] :=
  ⟨fun hle j hj hij ↦ lt_getElem_of_upperBoundIdx_le hmono b hj (hle.trans hij), fun hall ↦ by
    by_contra hlt; have hi_lt := Nat.lt_of_not_ge hlt
    exact not_lt_of_ge (getElem_le_of_lt_upperBoundIdx hmono b hi_lt)
      (hall i (hi_lt.trans_le (upperBoundIdx_le_size xs b)) le_rfl)⟩
/-- Pointwise index characterization `k < upperBoundIdx xs b ↔ xs[k] ≤ b` on nondecreasing `xs`. -/
theorem lt_upperBoundIdx_iff {xs : Array ℝ}
    (hmono : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    (b : ℝ) {k : ℕ} (hk : k < xs.size) : k < upperBoundIdx xs b ↔ xs[k] ≤ b :=
  ⟨getElem_le_of_lt_upperBoundIdx hmono b,
    fun hkb ↦ not_le.mp fun hle ↦ not_lt_of_ge hkb (lt_getElem_of_upperBoundIdx_le hmono b hk hle)⟩

/-- Exact index-interval characterization for planar point clouds ordered by real part: `pts[k]`
lies in `[lowerBoundIdx (pts.map Complex.re) a, upperBoundIdx (pts.map Complex.re) b)` if and only
if `a ≤ pts[k].re ∧ pts[k].re ≤ b`. -/
theorem mem_Ico_lowerBoundIdx_upperBoundIdx_iff {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (a b : ℝ) (k : Fin pts.size) :
    lowerBoundIdx (pts.map Complex.re) a ≤ k.val ∧
      k.val < upperBoundIdx (pts.map Complex.re) b ↔
      a ≤ pts[k].re ∧ pts[k].re ≤ b := by
  have hmono : ∀ i j (hi : i < (pts.map Complex.re).size) (hj : j < (pts.map Complex.re).size),
      i ≤ j → (pts.map Complex.re)[i] ≤ (pts.map Complex.re)[j] := fun i j hi hj hij ↦ by
    simp only [Array.size_map] at hi hj; simpa [Array.getElem_map] using hsorted i j hi hj hij
  have hk_map : k.val < (pts.map Complex.re).size := by simp [k.isLt]
  rw [lowerBoundIdx_le_iff hmono a hk_map, lt_upperBoundIdx_iff hmono b hk_map]
  simp [Array.getElem_map]

/-- Total worst-case midpoint binary-search comparisons across `N` boxes on `M` sorted points. -/
def totalBinarySearchSteps (N M : ℕ) : ℕ := 2 * N * bisectSteps M
/-- Definitional formula for `totalBinarySearchSteps`. -/
theorem totalBinarySearchSteps_def (N M : ℕ) :
    totalBinarySearchSteps N M = 2 * N * bisectSteps M := by rfl
/-- Across `N` boxes on `M` sorted points, `2 * N * bisectSteps M ≤ 2 * N * Nat.clog 2 (M + 1)`. -/
theorem totalBinarySearchSteps_le (N M : ℕ) :
    2 * N * bisectSteps M ≤ 2 * N * Nat.clog 2 (M + 1) :=
  Nat.mul_le_mul_left (2 * N) (bisectSteps_le_clog M)

/-! ### 2. Sorted-Slice Candidate Equivalence, Point Sorting, and Mean Box Membership -/

/-- Candidate boxes collected for `pts[k]` via box-outer binary-search index bounds
`[lowerBoundIdx, upperBoundIdx)` combined with `c B ≤ pts[k].im`. -/
def sortedBoxCandidates {β : Type*} (a b c : β → ℝ) (boxes : List β) (pts : Array ℂ)
    (k : Fin pts.size) : List β :=
  boxes.filter fun B ↦
    decide (lowerBoundIdx (pts.map Complex.re) (a B) ≤ k.val ∧
      k.val < upperBoundIdx (pts.map Complex.re) (b B) ∧ c B ≤ pts[k].im)
/-- Definitional formula for `sortedBoxCandidates`. -/
theorem sortedBoxCandidates_def {β : Type*} (a b c : β → ℝ) (boxes : List β) (pts : Array ℂ)
    (k : Fin pts.size) :
    sortedBoxCandidates a b c boxes pts k =
      boxes.filter fun B ↦
        decide (lowerBoundIdx (pts.map Complex.re) (a B) ≤ k.val ∧
          k.val < upperBoundIdx (pts.map Complex.re) (b B) ∧ c B ≤ pts[k].im) := by rfl

/-- Equivalence between box-outer sorted-slice candidate selection and point-outer box filtering on
any planar point cloud `pts` ordered by real part. -/
theorem sortedBoxCandidates_eq_filter {β : Type*} (a b c : β → ℝ) (boxes : List β)
    {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (k : Fin pts.size) :
    sortedBoxCandidates a b c boxes pts k =
      boxes.filter fun B ↦ decide (a B ≤ pts[k].re ∧ pts[k].re ≤ b B ∧ c B ≤ pts[k].im) := by
  rw [sortedBoxCandidates_def]; refine List.filter_congr fun B _ ↦ ?_
  simp only [← and_assoc, mem_Ico_lowerBoundIdx_upperBoundIdx_iff hsorted (a B) (b B) k]
/-- Membership characterization for `sortedBoxCandidates` on an `x`-sorted point cloud. -/
@[simp] theorem mem_sortedBoxCandidates_iff {β : Type*} (a b c : β → ℝ) (boxes : List β)
    {pts : Array ℂ}
    (hsorted : ∀ i j (hi : i < pts.size) (hj : j < pts.size), i ≤ j → pts[i].re ≤ pts[j].re)
    (k : Fin pts.size) (B : β) :
    B ∈ sortedBoxCandidates a b c boxes pts k ↔
      B ∈ boxes ∧ a B ≤ pts[k].re ∧ pts[k].re ≤ b B ∧ c B ≤ pts[k].im := by
  rw [sortedBoxCandidates_eq_filter a b c boxes hsorted k, List.mem_filter, decide_eq_true_eq]

/-- Sort a planar point cloud `S : List ℂ` in nondecreasing order of real part via merge sort. -/
def sortPointsByRe (S : List ℂ) : Array ℂ :=
  (S.mergeSort (fun p q ↦ decide (p.re ≤ q.re))).toArray
/-- Definitional formula for `sortPointsByRe`. -/
theorem sortPointsByRe_def (S : List ℂ) :
    sortPointsByRe S = (S.mergeSort (fun p q ↦ decide (p.re ≤ q.re))).toArray := by rfl
/-- `sortPointsByRe S` preserves the cardinality of `S`. -/
@[simp, grind =] theorem sortPointsByRe_size (S : List ℂ) :
    (sortPointsByRe S).size = S.length := by simp [sortPointsByRe_def]
/-- `(sortPointsByRe S).toList` is a permutation of `S`. -/
theorem sortPointsByRe_toList_perm (S : List ℂ) : (sortPointsByRe S).toList.Perm S := by
  simpa [sortPointsByRe_def] using List.mergeSort_perm S (fun p q ↦ decide (p.re ≤ q.re))

/-- `sortPointsByRe S` is nondecreasing in `Complex.re`. -/
theorem sortPointsByRe_re_mono (S : List ℂ) :
    ∀ i j (hi : i < (sortPointsByRe S).size) (hj : j < (sortPointsByRe S).size),
      i ≤ j → (sortPointsByRe S)[i].re ≤ (sortPointsByRe S)[j].re := by
  intro i j hi hj hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hpw := List.pairwise_mergeSort (le := fun p q : ℂ ↦ decide (p.re ≤ q.re))
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.re b.re) S
    set L := S.mergeSort (fun p q ↦ decide (p.re ≤ q.re))
    have hiL : i < L.length := by simpa [sortPointsByRe_def, L] using hi
    have hjL : j < L.length := by simpa [sortPointsByRe_def, L] using hj
    simpa [sortPointsByRe_def, L] using
      of_decide_eq_true (List.pairwise_iff_getElem.mp hpw i j hiL hjL hlt)

/-- Number of boxes in `boxes` containing the planar query point `P`. -/
def inBoxCount {β : Type*} (a b c d : β → ℝ) (boxes : List β) (P : ℂ) : ℕ :=
  (boxes.filter fun B ↦ decide (a B ≤ P.re ∧ P.re ≤ b B ∧ c B ≤ P.im ∧ P.im ≤ d B)).length
/-- Definitional formula for `inBoxCount`. -/
theorem inBoxCount_def {β : Type*} (a b c d : β → ℝ) (boxes : List β) (P : ℂ) :
    inBoxCount a b c d boxes P =
      (boxes.filter fun B ↦ decide (a B ≤ P.re ∧ P.re ≤ b B ∧ c B ≤ P.im ∧ P.im ≤ d B)).length := by
  rfl
/-- For every query point `P`, `inBoxCount a b c d boxes P ≤ boxes.length`. -/
theorem inBoxCount_le_length {β : Type*} (a b c d : β → ℝ) (boxes : List β) (P : ℂ) :
    inBoxCount a b c d boxes P ≤ boxes.length := by
  rw [inBoxCount_def]; exact List.length_filter_le _ boxes

/-- Mean number of boxes to which a point of `pts` belongs. -/
def meanInBoxCount {β : Type*} (a b c d : β → ℝ) (boxes : List β) (pts : List ℂ) : ℝ :=
  (pts.map fun P ↦ (inBoxCount a b c d boxes P : ℝ)).sum / (pts.length : ℝ)
/-- Definitional formula for `meanInBoxCount`. -/
theorem meanInBoxCount_def {β : Type*} (a b c d : β → ℝ) (boxes : List β) (pts : List ℂ) :
    meanInBoxCount a b c d boxes pts =
      (pts.map fun P ↦ (inBoxCount a b c d boxes P : ℝ)).sum / (pts.length : ℝ) := by rfl

private lemma sum_map_natCast {α : Type*} (f : α → ℕ) :
    ∀ xs : List α, (xs.map fun x ↦ (f x : ℝ)).sum = ((xs.map f).sum : ℝ)
  | [] => by simp
  | _ :: rest => by simp [sum_map_natCast f rest]

/-- Nonnegativity of `meanInBoxCount`. -/
theorem meanInBoxCount_nonneg {β : Type*} (a b c d : β → ℝ) (boxes : List β) (pts : List ℂ) :
    0 ≤ meanInBoxCount a b c d boxes pts := by rw [meanInBoxCount_def, sum_map_natCast]; positivity
/-- Total in-box root-solve pairs across `pts` never exceeds `pts.length * boxes.length`. -/
theorem sum_inBoxCount_le_mul_length {β : Type*} (a b c d : β → ℝ) (boxes : List β)
    (pts : List ℂ) :
    (pts.map (inBoxCount a b c d boxes)).sum ≤ pts.length * boxes.length := by
  induction pts with
  | nil => simp
  | cons P rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc inBoxCount a b c d boxes P + (rest.map (inBoxCount a b c d boxes)).sum
      _ ≤ boxes.length + rest.length * boxes.length :=
          Nat.add_le_add (inBoxCount_le_length a b c d boxes P) ih
      _ = (rest.length + 1) * boxes.length := by ring

/-- Upper bound `meanInBoxCount a b c d boxes pts ≤ boxes.length`. -/
theorem meanInBoxCount_le_length {β : Type*} (a b c d : β → ℝ) (boxes : List β) (pts : List ℂ) :
    meanInBoxCount a b c d boxes pts ≤ (boxes.length : ℝ) := by
  rcases pts with _ | ⟨P, rest⟩
  · simp [meanInBoxCount_def]
  · rw [meanInBoxCount_def, sum_map_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr (List.length_pos_of_ne_nil (List.cons_ne_nil P rest))),
      mul_comm]
    exact_mod_cast sum_inBoxCount_le_mul_length a b c d boxes (P :: rest)
/-- For nonempty `pts`, total in-box root-solve pairs equals `pts.length * meanInBoxCount`. -/
theorem sum_inBoxCount_eq_mul_meanInBoxCount {β : Type*} (a b c d : β → ℝ) (boxes : List β)
    {pts : List ℂ} (hpts : pts ≠ []) :
    ((pts.map (inBoxCount a b c d boxes)).sum : ℝ) =
      (pts.length : ℝ) * meanInBoxCount a b c d boxes pts := by
  have hlen : (pts.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hpts).ne'
  rw [meanInBoxCount_def, sum_map_natCast, mul_div_cancel₀ _ hlen]
/-- Sorting a planar point cloud by real part preserves `meanInBoxCount`. -/
theorem meanInBoxCount_sortPointsByRe {β : Type*} (a b c d : β → ℝ) (boxes : List β)
    (S : List ℂ) :
    meanInBoxCount a b c d boxes (sortPointsByRe S).toList =
      meanInBoxCount a b c d boxes S := by
  have hperm := sortPointsByRe_toList_perm S
  rw [meanInBoxCount_def, meanInBoxCount_def, hperm.length_eq,
    (hperm.map (fun P ↦ (inBoxCount a b c d boxes P : ℝ))).sum_eq]

/-! ### 3. Piecewise-Linear Polygonal Approximation Error and Side-Count Scaling -/

/-- Uniform subdivision node `s.t0 + k * ((s.t1 - s.t0) / N)` on a rational spline span `s`. -/
def spanNode (s : RationalSplineSpan) (N k : ℕ) : ℝ :=
  s.t0 + (k : ℝ) * ((s.t1 - s.t0) / (N : ℝ))
/-- Definitional formula for `spanNode`. -/
theorem spanNode_def (s : RationalSplineSpan) (N k : ℕ) :
    spanNode s N k = s.t0 + (k : ℝ) * ((s.t1 - s.t0) / (N : ℝ)) := by rfl
/-- Left endpoint identity `spanNode s N 0 = s.t0`. -/
@[simp, grind =] theorem spanNode_zero (s : RationalSplineSpan) (N : ℕ) :
    spanNode s N 0 = s.t0 := by simp [spanNode_def]
/-- Right endpoint identity `spanNode s N N = s.t1` when `1 ≤ N`. -/
@[simp] theorem spanNode_self (s : RationalSplineSpan) {N : ℕ} (hN : 1 ≤ N) :
    spanNode s N N = s.t1 := by
  rw [spanNode_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]; ring
/-- Uniform subinterval width `spanNode s N (k + 1) - spanNode s N k = (s.t1 - s.t0) / N`. -/
theorem spanNode_succ_sub (s : RationalSplineSpan) (N k : ℕ) :
    spanNode s N (k + 1) - spanNode s N k = (s.t1 - s.t0) / (N : ℝ) := by
  simp only [spanNode_def, Nat.cast_add, Nat.cast_one]; ring
/-- Strict monotonicity of `k ↦ spanNode s N k` when `1 ≤ N`. -/
theorem spanNode_strictMono (s : RationalSplineSpan) {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (spanNode s N) := by
  have hstep := div_pos (sub_pos.mpr s.ht) (Nat.cast_pos.mpr (show 0 < N by omega) : (0 : ℝ) < N)
  exact strictMono_nat_of_lt_succ fun k ↦ by linarith [spanNode_succ_sub s N k]
/-- Every node `spanNode s N k` with `k ≤ N` (`1 ≤ N`) lies in `[s.t0, s.t1]`. -/
theorem spanNode_mem_Icc (s : RationalSplineSpan) {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    spanNode s N k ∈ Set.Icc s.t0 s.t1 :=
  ⟨by simpa only [spanNode_zero] using (spanNode_strictMono s hN).monotone (Nat.zero_le k),
   by simpa only [spanNode_self s hN] using (spanNode_strictMono s hN).monotone hk⟩

namespace RationalSplineSpan

/-- Affine segment interpolant of `s.eval` across `[spanNode s N k, spanNode s N (k + 1)]`. -/
def linearSegment (s : RationalSplineSpan) (N k : ℕ) (t : ℝ) : ℂ :=
  let a := spanNode s N k; let b := spanNode s N (k + 1)
  (((b - t) / (b - a) : ℝ) : ℂ) * s.eval a + (((t - a) / (b - a) : ℝ) : ℂ) * s.eval b

private lemma linearSegment_left (s : RationalSplineSpan) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    linearSegment s N k (spanNode s N k) = s.eval (spanNode s N k) := by
  have hne := sub_ne_zero.mpr (spanNode_strictMono s hN (Nat.lt_succ_self k)).ne'
  simp [linearSegment, div_self hne]
private lemma linearSegment_right (s : RationalSplineSpan) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    linearSegment s N k (spanNode s N (k + 1)) = s.eval (spanNode s N (k + 1)) := by
  have hne := sub_ne_zero.mpr (spanNode_strictMono s hN (Nat.lt_succ_self k)).ne'
  simp [linearSegment, div_self hne]

/-- Tail-scan evaluator selecting the active uniform subinterval `[spanNode s N k,
spanNode s N (k + 1)]` for `0 ≤ k < N`. -/
def linearApproxAux (s : RationalSplineSpan) (N k : ℕ) (t : ℝ) : ℂ :=
  if k + 1 < N then
    if t ≤ spanNode s N (k + 1) then linearSegment s N k t else linearApproxAux s N (k + 1) t
  else linearSegment s N k t
termination_by N - k

private lemma linearApproxAux_eq_of_mem_Icc (s : RationalSplineSpan) {N k : ℕ} (hN : 1 ≤ N)
    (hk : k < N) {t : ℝ} (ht : t ∈ Set.Icc (spanNode s N k) (spanNode s N (k + 1))) :
    ∀ m ≤ k, linearApproxAux s N m t = linearSegment s N k t := by
  intro m hmk; induction hdiff : k - m generalizing m with
  | zero =>
    have hmk_eq : m = k := by omega
    subst hmk_eq; rw [linearApproxAux]
    by_cases hk1 : m + 1 < N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
  | succ d ih =>
    have hm1 : m + 1 < N := by omega
    rw [linearApproxAux, ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h)]
    by_cases htle : t ≤ spanNode s N (m + 1)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htle h)]
      have hle_node := (spanNode_strictMono s hN).monotone (show m + 1 ≤ k by omega)
      have hmk1 : m + 1 = k := by
        by_contra hne; linarith [ht.1, spanNode_strictMono s hN (show m + 1 < k by omega)]
      rw [le_antisymm (htle.trans hle_node) ht.1, ← hmk1, linearSegment_right s hN m,
        linearSegment_left s hN (m + 1)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htle)]; exact ih (m + 1) (by omega) (by omega)

/-- Uniform `N`-segment piecewise-linear interpolant of `s.eval` on `[s.t0, s.t1]`. -/
def linearApprox (s : RationalSplineSpan) (N : ℕ) (t : ℝ) : ℂ :=
  if N = 0 then s.eval s.t0 else linearApproxAux s N 0 t
/-- Definitional formula for `RationalSplineSpan.linearApprox`. -/
theorem linearApprox_def (s : RationalSplineSpan) (N : ℕ) (t : ℝ) :
    s.linearApprox N t = if N = 0 then s.eval s.t0 else linearApproxAux s N 0 t := by rfl
/-- On `[spanNode s N k, spanNode s N (k + 1)]` (`k < N`, `1 ≤ N`), `s.linearApprox N` agrees with
the affine endpoint interpolant. -/
theorem linearApprox_eq_of_mem_Icc (s : RationalSplineSpan) {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    {t : ℝ} (ht : t ∈ Set.Icc (spanNode s N k) (spanNode s N (k + 1))) :
    s.linearApprox N t =
      (((spanNode s N (k + 1) - t) / (spanNode s N (k + 1) - spanNode s N k) : ℝ) : ℂ) *
        s.eval (spanNode s N k) +
      (((t - spanNode s N k) / (spanNode s N (k + 1) - spanNode s N k) : ℝ) : ℂ) *
        s.eval (spanNode s N (k + 1)) := by
  rw [linearApprox_def, ite_eq_right_iff.mpr (by omega)]
  exact linearApproxAux_eq_of_mem_Icc s hN hk ht 0 (Nat.zero_le k)
/-- Exact nodal interpolation `s.linearApprox N (spanNode s N k) = s.eval (spanNode s N k)`. -/
@[simp] theorem linearApprox_spanNode (s : RationalSplineSpan) {N k : ℕ} (hN : 1 ≤ N)
    (hk : k ≤ N) : s.linearApprox N (spanNode s N k) = s.eval (spanNode s N k) := by
  rcases eq_or_lt_of_le hk with hk_eq | hlt
  · rw [hk_eq]
    have hm : spanNode s N N ∈ Set.Icc (spanNode s N (N - 1)) (spanNode s N (N - 1 + 1)) := by
      rw [show N - 1 + 1 = N by omega]
      exact ⟨(spanNode_strictMono s hN).monotone (by omega), le_rfl⟩
    have heq := s.linearApprox_eq_of_mem_Icc hN (k := N - 1) (by omega) hm
    have hright := linearSegment_right s hN (N - 1); unfold linearSegment at hright
    rw [show N - 1 + 1 = N by omega] at heq hright; exact heq.trans hright
  · have hm : spanNode s N k ∈ Set.Icc (spanNode s N k) (spanNode s N (k + 1)) :=
      ⟨le_rfl, (spanNode_strictMono s hN (Nat.lt_succ_self k)).le⟩
    exact (s.linearApprox_eq_of_mem_Icc hN hlt hm).trans (linearSegment_left s hN k)
/-- Left-endpoint interpolation `s.linearApprox N s.t0 = s.eval s.t0`. -/
@[simp] theorem linearApprox_t0 (s : RationalSplineSpan) (N : ℕ) :
    s.linearApprox N s.t0 = s.eval s.t0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [linearApprox_def]
  · simpa using s.linearApprox_spanNode hN (Nat.zero_le N)
/-- Right-endpoint interpolation `s.linearApprox N s.t1 = s.eval s.t1` when `1 ≤ N`. -/
@[simp] theorem linearApprox_t1 (s : RationalSplineSpan) {N : ℕ} (hN : 1 ≤ N) :
    s.linearApprox N s.t1 = s.eval s.t1 := by
  simpa [spanNode_self s hN] using s.linearApprox_spanNode hN le_rfl

private lemma continuous_linearApproxAux (s : RationalSplineSpan) (N : ℕ) :
    ∀ k, Continuous (fun t ↦ linearApproxAux s N k t) := by
  intro k; induction hd : N - k generalizing k with
  | zero =>
    have hk : ¬ (k + 1 < N) := by omega
    rw [show (fun t ↦ linearApproxAux s N k t) = linearSegment s N k by
      ext t; rw [linearApproxAux, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]]
    unfold linearSegment; fun_prop
  | succ d ih =>
    by_cases hk : k + 1 < N
    · have hN : 1 ≤ N := by omega
      rw [show (fun t ↦ linearApproxAux s N k t) =
          fun t ↦ if t ≤ spanNode s N (k + 1) then linearSegment s N k t
            else linearApproxAux s N (k + 1) t by
        ext t; rw [linearApproxAux, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]]
      refine Continuous.if_le (by unfold linearSegment; fun_prop) (ih (k + 1) (by omega))
        continuous_id continuous_const fun t ht ↦ ?_
      subst ht
      have hm : spanNode s N (k + 1) ∈ Set.Icc (spanNode s N (k + 1)) (spanNode s N (k + 2)) :=
        ⟨le_rfl, (spanNode_strictMono s hN (Nat.lt_succ_self (k + 1))).le⟩
      rw [linearSegment_right s hN k, linearApproxAux_eq_of_mem_Icc s hN hk hm (k + 1) le_rfl,
        linearSegment_left s hN (k + 1)]
    · rw [show (fun t ↦ linearApproxAux s N k t) = linearSegment s N k by
        ext t; rw [linearApproxAux, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]]
      unfold linearSegment; fun_prop

/-- Continuity of `s.linearApprox N` on `[s.t0, s.t1]`. -/
theorem continuousOn_linearApprox (s : RationalSplineSpan) (N : ℕ) :
    ContinuousOn (s.linearApprox N) (Set.Icc s.t0 s.t1) := by
  by_cases hN : N = 0
  · rw [show s.linearApprox N = fun _ ↦ s.eval s.t0 by ext t; simp [linearApprox_def, hN]]
    exact continuousOn_const
  · rw [show s.linearApprox N = fun t ↦ linearApproxAux s N 0 t by
      ext t; simp [linearApprox_def, hN]]
    exact (continuous_linearApproxAux s N 0).continuousOn

end RationalSplineSpan

private lemma exists_spanNode_subinterval (s : RationalSplineSpan) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc s.t0 s.t1) :
    ∃ k < N, t ∈ Set.Icc (spanNode s N k) (spanNode s N (k + 1)) := by
  let S := Finset.univ.filter fun k : Fin N ↦ t ≤ spanNode s N (k.val + 1)
  have hne : S.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [show N - 1 + 1 = N by omega, spanNode_self s hN] using ht.2⟩⟩
  let k := S.min' hne
  refine ⟨k.val, k.isLt, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
  by_cases hk0 : k.val = 0
  · simpa [hk0] using ht.1
  · let k' : Fin N := ⟨k.val - 1, by omega⟩
    have hnot : ¬ t ≤ spanNode s N (k'.val + 1) := fun hle ↦
      not_le_of_gt (show k' < k from by change k.val - 1 < k.val; omega)
        (Finset.min'_le S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    simpa [k', show k.val - 1 + 1 = k.val by omega] using (lt_of_not_ge hnot).le

private lemma abs_sub_linearInterp_le_of_Ioo {f : ℝ → ℝ} {t_a t_b M₂ : ℝ} (hab : t_a < t_b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t_a t_b)) (hM0 : 0 ≤ M₂)
    (hM : ∀ η ∈ Set.Ioo t_a t_b, |iteratedDeriv 2 f η| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc t_a t_b) :
    |f t - (((t_b - t) / (t_b - t_a)) * f t_a + ((t - t_a) / (t_b - t_a)) * f t_b)| ≤
      (M₂ / 8) * (t_b - t_a) ^ 2 := by
  have hba_ne : t_b - t_a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · rw [sub_self, zero_div, zero_mul, add_zero, div_self hba_ne, one_mul, sub_self, abs_zero]
    positivity
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · rw [sub_self, zero_div, zero_mul, zero_add, div_self hba_ne, one_mul, sub_self, abs_zero]
      positivity
    · let L : ℝ → ℝ := fun s ↦
        ((t_b - s) / (t_b - t_a)) * f t_a + ((s - t_a) / (t_b - t_a)) * f t_b
      let w : ℝ → ℝ := fun s ↦ (s - t_a) * (s - t_b)
      have hwt_ne : w t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hta.ne') (sub_ne_zero.mpr htb.ne)
      let c : ℝ := (f t - L t) / w t; let g : ℝ → ℝ := fun s ↦ f s - L s - c * w s
      have hga : g t_a = 0 := by simp [g, w, L, div_self hba_ne]
      have hgb : g t_b = 0 := by simp [g, w, L, div_self hba_ne]
      have hgt : g t = 0 := by simp [g, c, div_mul_cancel₀ _ hwt_ne]
      have hg_cont : ContinuousOn g (Set.Icc t_a t_b) :=
        (hf.continuousOn.sub (by fun_prop : Continuous L).continuousOn).sub
          (by fun_prop : Continuous fun s ↦ c * w s).continuousOn
      obtain ⟨ξ₁, hξ₁, hdξ₁⟩ := exists_deriv_eq_zero hta
        (hg_cont.mono (Set.Icc_subset_Icc_right htb.le)) (hga.trans hgt.symm)
      obtain ⟨ξ₂, hξ₂, hdξ₂⟩ := exists_deriv_eq_zero htb
        (hg_cont.mono (Set.Icc_subset_Icc_left hta.le)) (hgt.trans hgb.symm)
      have hsub_Ioo : Set.Icc ξ₁ ξ₂ ⊆ Set.Ioo t_a t_b :=
        fun s hs ↦ ⟨lt_of_lt_of_le hξ₁.1 hs.1, lt_of_le_of_lt hs.2 hξ₂.2⟩
      have hdL : ∀ s : ℝ, HasDerivAt L ((f t_b - f t_a) / (t_b - t_a)) s := fun s ↦ by
        have h1 := (((hasDerivAt_id s).const_sub t_b).div_const (t_b - t_a)).mul_const (f t_a)
        have h2 := (((hasDerivAt_id s).sub_const t_a).div_const (t_b - t_a)).mul_const (f t_b)
        convert h1.add h2 using 1
        · ext y; simp [L]
        · ring
      have hdw : ∀ s : ℝ, HasDerivAt (fun x ↦ c * w x) (c * (2 * s - t_a - t_b)) s := fun s ↦ by
        have hw' := ((hasDerivAt_id s).sub_const t_a).mul ((hasDerivAt_id s).sub_const t_b)
        convert hw'.const_mul c using 1
        · ext y; simp [w]
        · dsimp only [id]; ring
      have hdg_eq : ∀ s ∈ Set.Ioo t_a t_b,
          deriv g s = deriv f s - (f t_b - f t_a) / (t_b - t_a) - c * (2 * s - t_a - t_b) :=
        fun s hs ↦ ((((hf.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt
          (by decide)).hasDerivAt.sub (hdL s)).sub (hdw s)).deriv
      have hdf_eq_within : ∀ s ∈ Set.Ioo t_a t_b,
          deriv f s = iteratedDerivWithin 1 f (Set.Icc t_a t_b) s := fun s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
          ((hf.contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le (by norm_num))
          (Set.Ioo_subset_Icc_self hs), iteratedDeriv_one]
      have hdg_cont : ContinuousOn (deriv g) (Set.Icc ξ₁ ξ₂) := by
        have hdf_cont : ContinuousOn (deriv f) (Set.Icc ξ₁ ξ₂) :=
          ((hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num)
            (uniqueDiffOn_Icc hab)).mono (hsub_Ioo.trans Set.Ioo_subset_Icc_self)).congr
            fun s hs ↦ hdf_eq_within s (hsub_Ioo hs)
        exact ((hdf_cont.sub continuousOn_const).sub
          (by fun_prop : Continuous fun s ↦ c * (2 * s - t_a - t_b)).continuousOn).congr
          fun s hs ↦ hdg_eq s (hsub_Ioo hs)
      obtain ⟨η, hη_sub, hd2g⟩ :=
        exists_deriv_eq_zero (hξ₁.2.trans hξ₂.1) hdg_cont (hdξ₁.trans hdξ₂.symm)
      have hη : η ∈ Set.Ioo t_a t_b := hsub_Ioo (Set.Ioo_subset_Icc_self hη_sub)
      have hdf_diff : DifferentiableAt ℝ (deriv f) η := by
        have hdw1 := hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
          (uniqueDiffOn_Icc hab) η (Set.Ioo_subset_Icc_self hη)
        refine (hdw1.differentiableAt (Icc_mem_nhds hη.1 hη.2)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hη.1 hη.2] with s hs using hdf_eq_within s hs
      have hd2_expr : HasDerivAt (deriv g) (deriv (deriv f) η - 2 * c) η := by
        have hc_lin : HasDerivAt (fun s ↦ c * (2 * s - t_a - t_b)) (2 * c) η := by
          convert ((((hasDerivAt_id η).const_mul 2).sub_const t_a).sub_const t_b).const_mul c
            using 1
          · ext y; simp
          · ring
        refine ((hdf_diff.hasDerivAt.sub_const ((f t_b - f t_a) / (t_b - t_a))).sub
          hc_lin).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hη.1 hη.2] with s hs using hdg_eq s hs
      have hc_abs : |c| ≤ M₂ / 2 := by
        have hc_eq : 2 * c = iteratedDeriv 2 f η := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]; linarith [hd2_expr.deriv.symm.trans hd2g]
        have h2c : |2 * c| ≤ M₂ := hc_eq ▸ hM η hη
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2c; linarith
      have hw_abs : |w t| ≤ (t_b - t_a) ^ 2 / 4 := by
        have hw_neg : w t = -((t - t_a) * (t_b - t)) := by dsimp [w]; ring
        rw [hw_neg, abs_neg, abs_of_nonneg
          (mul_nonneg (sub_nonneg.mpr hta.le) (sub_nonneg.mpr htb.le))]
        linarith [sq_nonneg (2 * t - t_a - t_b)]
      have hdiff_eq : f t - L t = c * w t := (div_mul_cancel₀ (f t - L t) hwt_ne).symm
      change |f t - L t| ≤ (M₂ / 8) * (t_b - t_a) ^ 2
      calc |f t - L t| = |c| * |w t| := by rw [hdiff_eq, abs_mul]
        _ ≤ (M₂ / 2) * ((t_b - t_a) ^ 2 / 4) :=
            mul_le_mul hc_abs hw_abs (abs_nonneg _) (by positivity)
        _ = (M₂ / 8) * (t_b - t_a) ^ 2 := by ring

/-- Sharp `C²` linear interpolation error bound `(M₂ / 8) * (t_b - t_a) ^ 2` on `[t_a, t_b]`. -/
theorem abs_sub_linearInterp_le_div_eight {f : ℝ → ℝ} {t_a t_b M₂ : ℝ} (hab : t_a < t_b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t_a t_b)) (hM0 : 0 ≤ M₂)
    (hM : ∀ t ∈ Set.Icc t_a t_b, ‖iteratedDerivWithin 2 f (Set.Icc t_a t_b) t‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc t_a t_b) :
    |f t - (((t_b - t) / (t_b - t_a)) * f t_a + ((t - t_a) / (t_b - t_a)) * f t_b)| ≤
      (M₂ / 8) * (t_b - t_a) ^ 2 := by
  refine abs_sub_linearInterp_le_of_Ioo hab hf hM0 (fun η hη ↦ ?_) ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (hf.contDiffAt (Icc_mem_nhds hη.1 hη.2)) (Set.Ioo_subset_Icc_self hη), ← Real.norm_eq_abs]
  exact hM η (Set.Ioo_subset_Icc_self hη)
/-- Standard `(M₂ / 2) * (t_b - t_a) ^ 2` linear interpolation error bound for `C²` functions on
`[t_a, t_b]` (`t_a < t_b`). -/
theorem abs_sub_linearInterp_le {f : ℝ → ℝ} {t_a t_b M₂ : ℝ} (hab : t_a < t_b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t_a t_b)) (hM0 : 0 ≤ M₂)
    (hM : ∀ t ∈ Set.Icc t_a t_b, ‖iteratedDerivWithin 2 f (Set.Icc t_a t_b) t‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc t_a t_b) :
    |f t - (((t_b - t) / (t_b - t_a)) * f t_a + ((t - t_a) / (t_b - t_a)) * f t_b)| ≤
      (M₂ / 2) * (t_b - t_a) ^ 2 :=
  (abs_sub_linearInterp_le_div_eight hab hf hM0 hM ht).trans (by nlinarith [sq_nonneg (t_b - t_a)])

/-- Quadratic `O(Δt²)` uniform approximation error for `RationalSplineSpan.linearApprox` on `s`. -/
theorem exists_span_linearApprox_error_sq (s : RationalSplineSpan) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t ∈ Set.Icc s.t0 s.t1,
      ‖s.eval t - s.linearApprox N t‖ ≤ K * ((s.t1 - s.t0) / (N : ℝ)) ^ 2 := by
  have hud : UniqueDiffOn ℝ (Set.Icc s.t0 s.t1) := uniqueDiffOn_Icc s.ht
  obtain ⟨Mα0, hMα0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s.contDiffOn_alpha.continuousOn_iteratedDerivWithin le_rfl hud)
  obtain ⟨Mβ0, hMβ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s.contDiffOn_beta.continuousOn_iteratedDerivWithin le_rfl hud)
  let Mα := max Mα0 0; let Mβ := max Mβ0 0
  refine ⟨(Mα + Mβ) / 8, by positivity, fun N hN t ht ↦ ?_⟩
  obtain ⟨k, hk, htk⟩ := exists_spanNode_subinterval s hN ht
  set a := spanNode s N k; set b := spanNode s N (k + 1)
  have hab : a < b := spanNode_strictMono s hN (Nat.lt_succ_self k)
  have hsub : Set.Icc a b ⊆ Set.Icc s.t0 s.t1 :=
    Set.Icc_subset_Icc (spanNode_mem_Icc s hN (by omega)).1 (spanNode_mem_Icc s hN (by omega)).2
  have hsub_Ioo : Set.Ioo a b ⊆ Set.Ioo s.t0 s.t1 :=
    Set.Ioo_subset_Ioo (spanNode_mem_Icc s hN (by omega)).1 (spanNode_mem_Icc s hN (by omega)).2
  let w₁ : ℝ := (b - t) / (b - a); let w₂ : ℝ := (t - a) / (b - a)
  have hcoord : ∀ {f : ℝ → ℝ} {M0 : ℝ}, ContDiffOn ℝ 2 f (Set.Icc s.t0 s.t1) →
      (∀ x ∈ Set.Icc s.t0 s.t1, ‖iteratedDerivWithin 2 f (Set.Icc s.t0 s.t1) x‖ ≤ M0) →
      |f t - (w₁ * f a + w₂ * f b)| ≤ (max M0 0 / 8) * (b - a) ^ 2 :=
    fun hf hM0 ↦ abs_sub_linearInterp_le_of_Ioo hab (hf.mono hsub) (le_max_right _ _)
      (fun η hη ↦ by
        have hη_full := hsub_Ioo hη
        rw [← iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt
          (Icc_mem_nhds hη_full.1 hη_full.2)) (Set.Ioo_subset_Icc_self hη_full), ← Real.norm_eq_abs]
        exact (hM0 η (Set.Ioo_subset_Icc_self hη_full)).trans (le_max_left _ _)) htk
  rw [s.linearApprox_eq_of_mem_Icc hN hk htk]
  set z : ℂ := s.eval t - ((w₁ : ℂ) * s.eval a + (w₂ : ℂ) * s.eval b)
  have hz_re : z.re = s.alpha t - (w₁ * s.alpha a + w₂ * s.alpha b) := by simp [z]
  have hz_im : z.im = s.beta t - (w₁ * s.beta a + w₂ * s.beta b) := by simp [z]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ (Mα / 8) * (b - a) ^ 2 + (Mβ / 8) * (b - a) ^ 2 := by
        rw [hz_re, hz_im]
        exact add_le_add (hcoord s.contDiffOn_alpha hMα0) (hcoord s.contDiffOn_beta hMβ0)
    _ = ((Mα + Mβ) / 8) * ((s.t1 - s.t0) / (N : ℝ)) ^ 2 := by rw [spanNode_succ_sub s N k]; ring

/-- Inverse-square-root side-count scaling for piecewise-linear polygonal boundary approximation of
a closed rational spline curve `c`. -/
theorem exists_polygonal_side_count_inv_sqrt (c : RationalSplineCurve) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ N : Fin c.allSpans.length → ℕ,
        (∀ j, 1 ≤ N j) ∧
        (∑ j : Fin c.allSpans.length, (N j : ℝ)) ≤
          A * Real.sqrt (1 / ε) + (c.allSpans.length : ℝ) ∧
        ∀ (j : Fin c.allSpans.length) (t : ℝ),
          t ∈ Set.Icc c.allSpans[j].t0 c.allSpans[j].t1 →
          ‖c.allSpans[j].eval t - c.allSpans[j].linearApprox (N j) t‖ ≤ ε := by
  let K : Fin c.allSpans.length → ℝ := fun j ↦
    Classical.choose (exists_span_linearApprox_error_sq c.allSpans[j])
  have hK : ∀ j : Fin c.allSpans.length,
      0 ≤ K j ∧ ∀ (n : ℕ), 1 ≤ n → ∀ t ∈ Set.Icc c.allSpans[j].t0 c.allSpans[j].t1,
        ‖c.allSpans[j].eval t - c.allSpans[j].linearApprox n t‖ ≤
          K j * ((c.allSpans[j].t1 - c.allSpans[j].t0) / (n : ℝ)) ^ 2 :=
    fun j ↦ Classical.choose_spec (exists_span_linearApprox_error_sq c.allSpans[j])
  let a : Fin c.allSpans.length → ℝ :=
    fun j ↦ Real.sqrt (K j) * (c.allSpans[j].t1 - c.allSpans[j].t0)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr c.allSpans[j].ht.le)
  refine ⟨∑ j : Fin c.allSpans.length, a j, Finset.sum_nonneg fun j _ ↦ ha_nonneg j, fun hε ↦ ?_⟩
  rename_i ε
  let N : Fin c.allSpans.length → ℕ := fun j ↦ Nat.floor (a j * Real.sqrt (1 / ε)) + 1
  have hN1 : ∀ j, 1 ≤ N j := fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)
  have hsum : (∑ j : Fin c.allSpans.length, (N j : ℝ)) ≤
      (∑ j : Fin c.allSpans.length, a j) * Real.sqrt (1 / ε) + (c.allSpans.length : ℝ) := by
    calc ∑ j : Fin c.allSpans.length, (N j : ℝ)
      _ ≤ ∑ j : Fin c.allSpans.length, (a j * Real.sqrt (1 / ε) + 1) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hfl : (Nat.floor (a j * Real.sqrt (1 / ε)) : ℝ) ≤ a j * Real.sqrt (1 / ε) :=
              Nat.floor_le (mul_nonneg (ha_nonneg j) (Real.sqrt_nonneg (1 / ε)))
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
      _ = (∑ j : Fin c.allSpans.length, a j) * Real.sqrt (1 / ε) + (c.allSpans.length : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
  refine ⟨N, hN1, hsum, fun j t ht ↦ ?_⟩
  have hlt : a j * Real.sqrt (1 / ε) < (N j : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (a j * Real.sqrt (1 / ε))
  have hsq_le : (a j * Real.sqrt (1 / ε)) ^ 2 ≤ (N j : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (ha_nonneg j) (Real.sqrt_nonneg (1 / ε))) hlt.le 2
  have ha_sq : a j ^ 2 = K j * (c.allSpans[j].t1 - c.allSpans[j].t0) ^ 2 := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (hK j).1]
  have hbound : K j * ((c.allSpans[j].t1 - c.allSpans[j].t0) / (N j : ℝ)) ^ 2 ≤ ε := by
    rw [div_pow, ← mul_div_assoc, ← ha_sq,
      div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (hN1 j)))]
    have hmul := mul_le_mul_of_nonneg_left hsq_le hε.le
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hmul
    calc a j ^ 2 = ε * (a j ^ 2 * (1 / ε)) := by field_simp [hε.ne']
      _ ≤ ε * (N j : ℝ) ^ 2 := hmul
  exact ((hK j).2 (N j) (hN1 j) t ht).trans hbound

end Papers.arxiv_2201_02393

end

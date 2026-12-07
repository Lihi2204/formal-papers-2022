module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v2),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2204_07383.HorizProfile

import Mathlib.Tactic.Ring

/-!
# Bounding Rectangle `ABCD` and `YoungDiagram` Complementarity in `cK`

This module formalizes the vertical bounding interval $[y_{\min}, y_{\max}]$ of the bounding
rectangle $ABCD$, lattice polyline heights along geodesic words, genuine Mathlib `YoungDiagram`
complements in both the monotone and general parameter regimes, pairwise non-inclusion of the
anchored diagrams, and the injectivity criterion of Oleg Chistov and Ruslan Magdiev
(`arXiv:2204.07383v2`) under standard Lean axioms.

## Main declarations

* `yMin`, `yMax`, `yMin_yMax_regimes`, `yMin_yMax_quadrants`, `polylineHeights`,
  `polylineHeights_mem_bounds`, `yMin_le_polylineHeights_and_le_yMax`,
  `monotone_polylineHeights_of_monotone_regime`: bounding rectangle $ABCD$ vertical limits for all
  $k, m \in \mathbb{Z}$ and lattice heights along signed geodesic words.
* `youngDiagramOfColLens`, `upperMonotoneDiagram`, `lowerMonotoneDiagram`,
  `card_upperMonotoneDiagram_add_card_lowerMonotoneDiagram`: monotone-regime Mathlib
  `YoungDiagram` complements and area conservation $n \cdot m$.
* `AnchoredYoungDiagram`, `embedAnchoredYoungDiagram`, `ABCDYoungDecomposition`,
  `abcdYoungDecomposition`, `abcdYoungDecomposition_incomparable`,
  `mem_biUnion_abcdYoungDecomposition_upper`, `mem_biUnion_abcdYoungDecomposition_lower`: ordered
  non-nested `YoungDiagram` decomposition inside $ABCD$ for all $k, m \in \mathbb{Z}$ and
  $1 \le n$.
* `geodesic_eq_iff_youngDiagrams_eq`: distinct geodesic representatives of $(k, m, n)$ ($1 \le n$)
  determine distinct `YoungDiagram` decompositions for all $k, m \in \mathbb{Z}$.
* `abcd_literal_rectangle_counterexamples`: machine-checked counterexamples to the literal
  $y$-interval bullets in Definition 5.13(3) (`\label{kok}`).

## Source correspondence

Corresponds to `main.tex`, Subsection 5.2:
* Definition 5.13(3), `\label{kok}` (lines 471–490) and Figures 5–9 (lines 495–631, 712–756):
  bounding rectangle $ABCD$ and its ordered non-nested `YoungDiagram` complements.
* Lemma 5.14 (lines 639–650): distinct geodesic polylines yield distinct `YoungDiagram`
  decompositions (`geodesic_eq_iff_youngDiagrams_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2204_07383

/-! ### 2. Bounding Rectangle `ABCD` and Genuine `YoungDiagram` Complementarity -/

/-- Lower vertical bound $y_{\min}(k, m) = \min(0, k + m) + \min(0, -k)$ of the bounding rectangle
$ABCD$ for $(k, m, n)$ across all $k, m \in \mathbb{Z}$. -/
def yMin (k m : ℤ) : ℤ := min 0 (k + m) + min 0 (-k)
theorem yMin_def (k m : ℤ) : yMin k m = min 0 (k + m) + min 0 (-k) := rfl

/-- Upper vertical bound $y_{\max}(k, m) = \max(0, k + m) + \max(0, -k)$ of the bounding rectangle
$ABCD$ for $(k, m, n)$ across all $k, m \in \mathbb{Z}$. -/
def yMax (k m : ℤ) : ℤ := max 0 (k + m) + max 0 (-k)
theorem yMax_def (k m : ℤ) : yMax k m = max 0 (k + m) + max 0 (-k) := rfl

/-- Equivalence with $\min(0, \min(-k, k + m))$ when $0 \le m$. -/
theorem yMin_eq_min_of_nonneg {k m : ℤ} (hm : 0 ≤ m) :
    yMin k m = min 0 (min (-k) (k + m)) := by
  rw [yMin_def]; omega

/-- Equivalence with $\max(m, \max(-k, k + m))$ when $0 \le m$. -/
theorem yMax_eq_max_of_nonneg {k m : ℤ} (hm : 0 ≤ m) :
    yMax k m = max m (max (-k) (k + m)) := by
  rw [yMax_def]; omega

/-- Regime formulas for `[yMin k m, yMax k m]` when `0 ≤ m`:
- `[k + m, -k]` when `k + m < 0`
- `[0, m]` when `-m ≤ k ∧ k ≤ 0` (monotone regime)
- `[-k, k + m]` when `0 < k`. -/
theorem yMin_yMax_regimes {k m : ℤ} (hm : 0 ≤ m) :
    (k + m < 0 → yMin k m = k + m ∧ yMax k m = -k) ∧
      (-m ≤ k ∧ k ≤ 0 → yMin k m = 0 ∧ yMax k m = m) ∧
      (0 < k → yMin k m = -k ∧ yMax k m = k + m) := by
  rw [yMin_def, yMax_def]
  exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩⟩

/-- Explicit four-quadrant formulas for `[yMin k m, yMax k m]` across all `k, m : ℤ`:
- `[k + m, -k]` when `k + m ≤ 0 ∧ k ≤ 0`
- `[0, m]` when `0 ≤ k + m ∧ k ≤ 0`
- `[m, 0]` when `k + m ≤ 0 ∧ 0 ≤ k`
- `[-k, k + m]` when `0 ≤ k + m ∧ 0 ≤ k`. -/
theorem yMin_yMax_quadrants (k m : ℤ) :
    (k + m ≤ 0 ∧ k ≤ 0 → yMin k m = k + m ∧ yMax k m = -k) ∧
      (0 ≤ k + m ∧ k ≤ 0 → yMin k m = 0 ∧ yMax k m = m) ∧
      (k + m ≤ 0 ∧ 0 ≤ k → yMin k m = m ∧ yMax k m = 0) ∧
      (0 ≤ k + m ∧ 0 ≤ k → yMin k m = -k ∧ yMax k m = k + m) := by
  rw [yMin_def, yMax_def]
  exact ⟨fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩,
    fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ ⟨by omega, by omega⟩⟩

theorem yMin_eq_add_min (k m : ℤ) :
    yMin k m = min 0 (k + m) + min 0 (-k) := rfl

theorem yMax_eq_add_max (k m : ℤ) :
    yMax k m = max 0 (k + m) + max 0 (-k) := rfl

theorem yMin_le_yMax (k m : ℤ) : yMin k m ≤ yMax k m := by
  rw [yMin_def, yMax_def]; omega

/-- Recursive helper tracking the list of horizontal-edge vertical heights along a signed word
starting from Cayley-grid lattice coordinates `(m₀, n₀)`. -/
def polylineHeightsAux (m₀ n₀ : ℤ) : List (Gen × Bool) → List ℤ
  | [] => []
  | (.a, true) :: w => m₀ :: polylineHeightsAux m₀ (n₀ + 1) w
  | (.a, false) :: w => m₀ :: polylineHeightsAux m₀ (n₀ - 1) w
  | (.b, true) :: w => polylineHeightsAux (m₀ + gridStepSign n₀) n₀ w
  | (.b, false) :: w => polylineHeightsAux (m₀ - gridStepSign n₀) n₀ w

/-- Ordered list of lattice vertical heights $y_0, y_1, \dots, y_{|n|-1} \in \mathbb{Z}$ of the
horizontal generator edges traversed along a signed word `w` starting at `(0, 0)` in the Cayley
grid of $\pi_1(K)$. -/
def polylineHeights (w : List (Gen × Bool)) : List ℤ := polylineHeightsAux 0 0 w
theorem polylineHeights_def (w : List (Gen × Bool)) :
    polylineHeights w = polylineHeightsAux 0 0 w := rfl

@[simp, grind =] theorem polylineHeights_nil : polylineHeights [] = [] := by
  rfl

@[simp, grind =] theorem polylineHeightsAux_nil (m₀ n₀ : ℤ) :
    polylineHeightsAux m₀ n₀ [] = [] := rfl
@[simp, grind =] theorem polylineHeightsAux_cons_a_true (m₀ n₀ : ℤ) (xs : List (Gen × Bool)) :
    polylineHeightsAux m₀ n₀ ((.a, true) :: xs) = m₀ :: polylineHeightsAux m₀ (n₀ + 1) xs := rfl
@[simp, grind =] theorem polylineHeightsAux_cons_a_false (m₀ n₀ : ℤ) (xs : List (Gen × Bool)) :
    polylineHeightsAux m₀ n₀ ((.a, false) :: xs) = m₀ :: polylineHeightsAux m₀ (n₀ - 1) xs := rfl
@[simp, grind =] theorem polylineHeightsAux_cons_b_true (m₀ n₀ : ℤ) (xs : List (Gen × Bool)) :
    polylineHeightsAux m₀ n₀ ((.b, true) :: xs) =
      polylineHeightsAux (m₀ + gridStepSign n₀) n₀ xs := rfl
@[simp, grind =] theorem polylineHeightsAux_cons_b_false (m₀ n₀ : ℤ) (xs : List (Gen × Bool)) :
    polylineHeightsAux m₀ n₀ ((.b, false) :: xs) =
      polylineHeightsAux (m₀ - gridStepSign n₀) n₀ xs := rfl

theorem polylineHeightsAux_append (w₁ w₂ : List (Gen × Bool)) (m₀ n₀ : ℤ) :
    let endPt := (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval w₁)
    polylineHeightsAux m₀ n₀ (w₁ ++ w₂) =
      polylineHeightsAux m₀ n₀ w₁ ++ polylineHeightsAux endPt.m endPt.n w₂ := by
  induction w₁ generalizing m₀ n₀ with
  | nil => simp [polylineHeightsAux]
  | cons x xs ih =>
    have hmul : (⟨m₀, n₀⟩ : KleinNormalForm) * kleinNormalFormEquiv (kleinEval (x :: xs)) =
        (⟨m₀, n₀⟩ * kleinNormalFormEquiv (kleinLetter x)) *
          kleinNormalFormEquiv (kleinEval xs) := by
      rw [kleinEval_cons, map_mul, mul_assoc]
    rcases x with ⟨_ | _, _ | _⟩
    · have hx : kleinNormalFormEquiv (kleinLetter (.a, false)) = ⟨0, -1⟩ := by
        change kleinNormalFormEquiv kleinA⁻¹ = ⟨0, -1⟩
        rw [map_inv, kleinNormalFormEquiv_kleinA]; decide
      simp only [List.cons_append, polylineHeightsAux, hmul, hx, KleinNormalForm.mul_m,
        KleinNormalForm.mul_n, sub_eq_add_neg]
      have hm0 : (m₀ + if Even n₀ then 0 else -0) = m₀ := by simp
      simp only [hm0]
      exact congrArg (m₀ :: ·) (ih m₀ (n₀ + -1))
    · have hx : kleinNormalFormEquiv (kleinLetter (.a, true)) = ⟨0, 1⟩ := rfl
      simp only [List.cons_append, polylineHeightsAux, hmul, hx, KleinNormalForm.mul_m,
        KleinNormalForm.mul_n]
      have hm0 : (m₀ + if Even n₀ then 0 else -0) = m₀ := by simp
      simp only [hm0]
      exact congrArg (m₀ :: ·) (ih m₀ (n₀ + 1))
    · have hx : kleinNormalFormEquiv (kleinLetter (.b, false)) = ⟨-1, 0⟩ := by
        change kleinNormalFormEquiv kleinB⁻¹ = ⟨-1, 0⟩
        rw [map_inv, kleinNormalFormEquiv_kleinB]; decide
      simp only [List.cons_append, polylineHeightsAux, hmul, hx, KleinNormalForm.mul_m,
        KleinNormalForm.mul_n, add_zero, gridStepSign_def]
      have heq_m : (m₀ - if Even n₀ then (1 : ℤ) else -1) = (m₀ + if Even n₀ then -1 else 1) := by
        split_ifs <;> ring
      rw [heq_m]
      exact ih _ n₀
    · have hx : kleinNormalFormEquiv (kleinLetter (.b, true)) = ⟨1, 0⟩ := rfl
      simp only [List.cons_append, polylineHeightsAux, hmul, hx, KleinNormalForm.mul_m,
        KleinNormalForm.mul_n, add_zero, gridStepSign_def]
      exact ih _ n₀

private lemma polylineHeightsAux_genPowWord_b (z m₀ n₀ : ℤ) :
    polylineHeightsAux m₀ n₀ (genPowWord .b z) = [] := by
  rw [genPowWord_def]
  have hrep : ∀ (k : ℕ) (sb : Bool) (m₁ : ℤ),
      polylineHeightsAux m₁ n₀ (List.replicate k (.b, sb)) = [] := by
    intro k sb; induction k with
    | zero => intro _; rfl
    | succ k ih => intro m₁; cases sb <;> exact ih _
  split_ifs <;> exact hrep _ _ _

private lemma evenIndexSum_sub_oddIndexSum_cons (r₀ : ℤ) (rs : List ℤ) :
    evenIndexSum (r₀ :: rs) - oddIndexSum (r₀ :: rs) =
      r₀ - (evenIndexSum rs - oddIndexSum rs) := by
  rw [evenIndexSum_cons, oddIndexSum_cons]; ring

private lemma polylineHeightsAux_horizProfileWord_length :
    ∀ (r : List ℤ) (m₀ n₀ : ℤ),
      (polylineHeightsAux m₀ n₀ (horizProfileWord r)).length = r.length - 1
  | [], _, _ => rfl
  | [r₀], _, _ => by simp [polylineHeightsAux_genPowWord_b]
  | r₀ :: r₁ :: rs, m₀, n₀ => by
    have hsplit : horizProfileWord (r₀ :: r₁ :: rs) =
        (genPowWord .b r₀ ++ [(.a, true)]) ++ horizProfileWord (r₁ :: rs) := by
      simp [List.append_assoc]
    have hlen1 : (polylineHeightsAux m₀ n₀ (genPowWord .b r₀ ++ [(.a, true)])).length = 1 := by
      rw [polylineHeightsAux_append, polylineHeightsAux_genPowWord_b]; rfl
    rw [hsplit, polylineHeightsAux_append, List.length_append, hlen1]
    have ih := polylineHeightsAux_horizProfileWord_length (r₁ :: rs)
    simp only [List.length_cons] at ih ⊢
    rw [ih]; omega

private lemma polylineHeightsAux_horizProfileWord_getElem :
    ∀ (r : List ℤ) (m₀ n₀ : ℤ) (x : ℕ) (hx : x < r.length - 1),
      (polylineHeightsAux m₀ n₀ (horizProfileWord r))[x]'
        (by rw [polylineHeightsAux_horizProfileWord_length]; exact hx) =
        m₀ + gridStepSign n₀ *
          (evenIndexSum (r.take (x + 1)) - oddIndexSum (r.take (x + 1)))
  | [], _, _, _, hx => by simp at hx
  | [r₀], _, _, _, hx => by simp at hx
  | r₀ :: r₁ :: rs, m₀, n₀, x, hx => by
    have hsplit : horizProfileWord (r₀ :: r₁ :: rs) =
        (genPowWord .b r₀ ++ [(.a, true)]) ++ horizProfileWord (r₁ :: rs) := by
      simp [List.append_assoc]
    have hend1 : (⟨m₀, n₀⟩ : KleinNormalForm) *
        kleinNormalFormEquiv (kleinEval (genPowWord .b r₀)) = ⟨m₀ + gridStepSign n₀ * r₀, n₀⟩ := by
      rw [kleinEval_genPowWord_b, map_zpow, kleinNormalFormEquiv_kleinB, KleinNormalForm.zpow_genB]
      ext <;> simp [gridStepSign_def]
    have hend2 : (⟨m₀, n₀⟩ : KleinNormalForm) *
        kleinNormalFormEquiv (kleinEval (genPowWord .b r₀ ++ [(.a, true)])) =
        ⟨m₀ + gridStepSign n₀ * r₀, n₀ + 1⟩ := by
      have hka : kleinEval [(.a, true)] = kleinA := kleinEval_singleton (.a, true)
      rw [kleinEval_append, map_mul, ← mul_assoc, hend1, hka,
        kleinNormalFormEquiv_kleinA]
      ext <;> simp
    have hpref : polylineHeightsAux m₀ n₀ (genPowWord .b r₀ ++ [(.a, true)]) =
        [m₀ + gridStepSign n₀ * r₀] := by
      rw [polylineHeightsAux_append, polylineHeightsAux_genPowWord_b, hend1]
      rfl
    have hcat : polylineHeightsAux m₀ n₀ (horizProfileWord (r₀ :: r₁ :: rs)) =
        (m₀ + gridStepSign n₀ * r₀) ::
          polylineHeightsAux (m₀ + gridStepSign n₀ * r₀) (n₀ + 1)
            (horizProfileWord (r₁ :: rs)) := by
      rw [hsplit, polylineHeightsAux_append, hpref, hend2]; rfl
    have hpar : gridStepSign (n₀ + 1) = -gridStepSign n₀ := by
      have hp : Even (n₀ + 1) ↔ ¬ Even n₀ := by
        rw [Int.even_add, show Even (1 : ℤ) ↔ False by decide]; tauto
      by_cases hn₀ : Even n₀ <;> simp [gridStepSign_def, hp, hn₀]
    cases x with
    | zero =>
      simp only [hcat, List.getElem_cons_zero, Nat.zero_add, List.take_succ_cons, List.take_zero,
        evenIndexSum_singleton, oddIndexSum_singleton, sub_zero]
    | succ x' =>
      have hx' : x' < (r₁ :: rs).length - 1 := by simp only [List.length_cons] at hx ⊢; omega
      have ih := polylineHeightsAux_horizProfileWord_getElem (r₁ :: rs)
        (m₀ + gridStepSign n₀ * r₀) (n₀ + 1) x' hx'
      simp only [hcat, List.getElem_cons_succ, hpar] at ih ⊢
      have htk1 : (r₀ :: r₁ :: rs).take (x' + 1 + 1) = r₀ :: (r₁ :: rs).take (x' + 1) :=
        List.take_succ_cons
      have htk2 : (r₁ :: rs).take (x' + 1) = r₁ :: rs.take x' := List.take_succ_cons
      rw [ih, htk1, evenIndexSum_sub_oddIndexSum_cons]
      rw [htk2, evenIndexSum_sub_oddIndexSum_cons]
      ring

/-- Height formula for `polylineHeights (horizProfileWord r)`: at column `0 ≤ x < r.length - 1`,
`y_x = ∑_{j ≤ x} (-1)^j r_j`. -/
theorem polylineHeights_horizProfileWord_getElem (r : List ℤ) (x : ℕ)
    (hx : x < (polylineHeights (horizProfileWord r)).length) :
    (polylineHeights (horizProfileWord r))[x] =
      evenIndexSum (r.take (x + 1)) - oddIndexSum (r.take (x + 1)) := by
  have hx' : x < r.length - 1 := by
    simpa [polylineHeights_def, polylineHeightsAux_horizProfileWord_length] using hx
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have h := polylineHeightsAux_horizProfileWord_getElem r 0 0 x hx'
  simpa [polylineHeights_def, gridStepSign_def, hev0] using h

@[simp, grind =] theorem length_polylineHeights_horizProfileWord (r : List ℤ) :
    (polylineHeights (horizProfileWord r)).length = r.length - 1 := by
  rw [polylineHeights_def]
  exact polylineHeightsAux_horizProfileWord_length r 0 0

private lemma evenIndexSum_nonneg_of_even_nonneg :
    ∀ {L : List ℤ}, (∀ i : ℕ, (h : 2 * i < L.length) → 0 ≤ L[2 * i]) → 0 ≤ evenIndexSum L
  | [], _ => le_rfl
  | [a], h => h 0 (by simp)
  | a :: b :: tl, h => by
    have h0 : 0 ≤ a := h 0 (by simp)
    have htl := evenIndexSum_nonneg_of_even_nonneg (L := tl) fun i hi ↦ by
      have hi2 : 2 * (i + 1) < (a :: b :: tl).length := by simp at hi ⊢; omega
      simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using h (i + 1) hi2
    simp only [evenIndexSum_cons_cons]; omega

private lemma evenIndexSum_take_add_drop (L : List ℤ) (t : ℕ) :
    evenIndexSum (L.take t) +
        (if Even t then evenIndexSum (L.drop t) else oddIndexSum (L.drop t)) =
      evenIndexSum L := by
  match L with
  | [] => simp
  | [a] =>
    cases t with
    | zero => have h0 : Even (0 : ℕ) := ⟨0, rfl⟩; simp [h0]
    | succ _ => simp
  | a :: b :: tl' =>
    cases t with
    | zero => have h0 : Even (0 : ℕ) := ⟨0, rfl⟩; simp [h0]
    | succ t' =>
      cases t' with
      | zero =>
        have h1 : ¬ Even (1 : ℕ) := by decide
        simp [h1, oddIndexSum_cons]
      | succ t'' =>
        have hpar2 : Even (t'' + 1 + 1) ↔ Even t'' := by
          rw [Nat.even_add_one, Nat.even_add_one, not_not]
        simp only [List.take_succ_cons, List.drop_succ_cons, evenIndexSum_cons_cons]
        have ih2 := evenIndexSum_take_add_drop tl' t''
        have heq : (if Even (t'' + 1 + 1) then evenIndexSum (tl'.drop t'')
            else oddIndexSum (tl'.drop t'')) =
            (if Even t'' then evenIndexSum (tl'.drop t'')
            else oddIndexSum (tl'.drop t'')) := by simp [hpar2]
        rw [heq]; omega

private lemma evenIndexSum_drop_if_nonneg (L : List ℤ) (t : ℕ)
    (hL : ∀ i : ℕ, (h : 2 * i < L.length) → 0 ≤ L[2 * i]) :
    0 ≤ (if Even t then evenIndexSum (L.drop t) else oddIndexSum (L.drop t)) := by
  match L with
  | [] => simp
  | [a] =>
    cases t with
    | zero => simpa using hL 0 (by simp)
    | succ _ => simp
  | a :: b :: tl' =>
    cases t with
    | zero =>
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simpa [h0] using evenIndexSum_nonneg_of_even_nonneg hL
    | succ t' =>
      cases t' with
      | zero =>
        have h1 : ¬ Even (1 : ℕ) := by decide
        simp only [List.drop_succ_cons, List.drop_zero, h1, ↓reduceIte, oddIndexSum_cons]
        exact evenIndexSum_nonneg_of_even_nonneg fun i hi ↦ by
          have hi2 : 2 * (i + 1) < (a :: b :: tl').length := by simp at hi ⊢; omega
          simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using hL (i + 1) hi2
      | succ t'' =>
        have hpar2 : Even (t'' + 1 + 1) ↔ Even t'' := by
          rw [Nat.even_add_one, Nat.even_add_one, not_not]
        simp only [List.drop_succ_cons, hpar2]
        exact evenIndexSum_drop_if_nonneg tl' t'' fun i hi ↦ by
          have hi2 : 2 * (i + 1) < (a :: b :: tl').length := by simp at hi ⊢; omega
          have hgot := hL (i + 1) hi2
          simpa [show 2 * (i + 1) = 2 * i + 2 by omega] using hgot

private lemma evenIndexSum_take_nonneg (L : List ℤ) (t : ℕ)
    (hL : ∀ i : ℕ, (h : 2 * i < L.length) → 0 ≤ L[2 * i]) :
    0 ≤ evenIndexSum (L.take t) :=
  evenIndexSum_nonneg_of_even_nonneg fun i hi ↦ by
    have hlt : 2 * i < L.length := by
      rw [List.length_take] at hi; omega
    simpa [List.getElem_take] using hL i hlt

private lemma evenIndexSum_map_neg (M : List ℤ) :
    evenIndexSum (M.map Neg.neg) = -evenIndexSum M := by
  match M with
  | [] => simp
  | [a] => simp
  | a :: _ :: tl' =>
    have ihM := evenIndexSum_map_neg tl'
    simp only [List.map_cons, evenIndexSum_cons_cons] at ihM ⊢; omega

private lemma evenIndexSum_take_bounds {L : List ℤ}
    (hE : ∀ i : ℕ, (h : 2 * i < L.length) →
      (0 ≤ evenIndexSum L → 0 ≤ L[2 * i]) ∧ (evenIndexSum L ≤ 0 → L[2 * i] ≤ 0))
    (t : ℕ) :
    min 0 (evenIndexSum L) ≤ evenIndexSum (L.take t) ∧
      evenIndexSum (L.take t) ≤ max 0 (evenIndexSum L) := by
  have hsplit := evenIndexSum_take_add_drop L t
  rcases le_total 0 (evenIndexSum L) with hpos | hneg
  · have h1 := evenIndexSum_take_nonneg L t fun i hi ↦ (hE i hi).1 hpos
    have h2 := evenIndexSum_drop_if_nonneg L t fun i hi ↦ (hE i hi).1 hpos
    omega
  · have hE_neg : ∀ i : ℕ, (h : 2 * i < (L.map Neg.neg).length) → 0 ≤ (L.map Neg.neg)[2 * i] := by
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have := (hE i hi).2 hneg; omega
    have hmap_ev := evenIndexSum_map_neg
    have hmap_odd : ∀ M : List ℤ, oddIndexSum (M.map Neg.neg) = -oddIndexSum M := by
      intro M; cases M with
      | nil => simp
      | cons a tl =>
        simp only [List.map_cons, oddIndexSum_cons, hmap_ev]
    have h1 := evenIndexSum_take_nonneg (L.map Neg.neg) t hE_neg
    have h2 := evenIndexSum_drop_if_nonneg (L.map Neg.neg) t hE_neg
    rw [← List.map_take, hmap_ev] at h1
    rw [← List.map_drop] at h2
    have h2' : (if Even t then -evenIndexSum (L.drop t) else -oddIndexSum (L.drop t)) ≥ 0 := by
      split_ifs at h2 ⊢
      · rw [hmap_ev] at h2; exact h2
      · rw [hmap_odd] at h2; exact h2
    have h2'' : (if Even t then evenIndexSum (L.drop t) else oddIndexSum (L.drop t)) ≤ 0 := by
      split_ifs at h2' ⊢ <;> omega
    omega

private lemma monotone_even_odd_take_bounds {r : List ℤ}
    (hev_s : ∀ i : ℕ, (h : 2 * i < r.length) →
      (0 ≤ evenIndexSum r → 0 ≤ r[2 * i]) ∧ (evenIndexSum r ≤ 0 → r[2 * i] ≤ 0))
    (hodd_s : ∀ i : ℕ, (h : 2 * i + 1 < r.length) →
      (0 ≤ oddIndexSum r → 0 ≤ r[2 * i + 1]) ∧ (oddIndexSum r ≤ 0 → r[2 * i + 1] ≤ 0))
    (t : ℕ) :
    (min 0 (evenIndexSum r) ≤ evenIndexSum (r.take t) ∧
      evenIndexSum (r.take t) ≤ max 0 (evenIndexSum r)) ∧
    (min 0 (oddIndexSum r) ≤ oddIndexSum (r.take t) ∧
      oddIndexSum (r.take t) ≤ max 0 (oddIndexSum r)) := by
  refine ⟨evenIndexSum_take_bounds hev_s t, ?_⟩
  cases r with
  | nil => simp
  | cons r₀ tl =>
    cases t with
    | zero => simp
    | succ t' =>
      have htl := evenIndexSum_take_bounds (L := tl) (fun i hi ↦ by
        have hi' : 2 * i + 1 < (r₀ :: tl).length := by simp at hi ⊢; omega
        simpa [oddIndexSum_cons] using hodd_s i hi') t'
      simpa [List.take_succ_cons, oddIndexSum_cons] using htl

/-- Bounding-rectangle height invariant: for every geodesic word `w` representing `(k, m, n)` with
`1 ≤ n`, every lattice height `y` in `polylineHeights w` satisfies
`yMin k m ≤ y ≤ yMax k m` across all `k, m : ℤ`. -/
theorem polylineHeights_mem_bounds {k m n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    {y : ℤ} (hy : y ∈ polylineHeights w) :
    yMin k m ≤ y ∧ y ≤ yMax k m := by
  obtain ⟨_, _, _, r, ⟨hr_len, hr_eq, hev_sum, hodd_sum, _, _, hev_s, hodd_s⟩, _⟩ :=
    existsUnique_horizProfileWord_of_isGeodesic k m hn hw heval
  rw [hr_eq] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [polylineHeights_horizProfileWord_getElem r x hx]
  have htake := monotone_even_odd_take_bounds
    (r := r) (fun i hi ↦ by rw [hev_sum]; exact hev_s i hi)
    (fun i hi ↦ by rw [hodd_sum]; exact hodd_s i hi) (x + 1)
  rw [hev_sum, hodd_sum] at htake
  rw [yMin_def, yMax_def]
  omega

/-- Index form of `polylineHeights_mem_bounds`: every height `(polylineHeights w)[x]` lies in
`[yMin k m, yMax k m]` across all `k, m : ℤ` and `1 ≤ n`. -/
theorem yMin_le_polylineHeights_and_le_yMax {k m n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (x : ℕ) (hx : x < (polylineHeights w).length) :
    yMin k m ≤ (polylineHeights w)[x] ∧ (polylineHeights w)[x] ≤ yMax k m :=
  polylineHeights_mem_bounds hn hw heval (List.getElem_mem hx)

/-- Monotonicity of `polylineHeights` in the monotone regime `-m ≤ k ∧ k ≤ 0`: heights satisfy
`0 ≤ y_0 ≤ y_1 ≤ ... ≤ y_{n-1} ≤ m`. -/
theorem monotone_polylineHeights_of_monotone_regime {k m n : ℤ}
    (hk1 : -m ≤ k) (hk2 : k ≤ 0) (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    (polylineHeights w).SortedLE := by
  obtain ⟨_, _, _, r, ⟨hr_len, hr_eq, hev_sum, hodd_sum, _, _, hev_s, hodd_s⟩, _⟩ :=
    existsUnique_horizProfileWord_of_isGeodesic k m hn hw heval
  rw [hr_eq, List.sortedLE_iff_getElem_le_getElem_of_le]
  have hdiff_gen : ∀ (L : List ℤ) (t : ℕ) (ht : t < L.length),
      (evenIndexSum (L.take (t + 1)) - oddIndexSum (L.take (t + 1))) -
        (evenIndexSum (L.take t) - oddIndexSum (L.take t)) =
        (if Even t then L[t] else -L[t]) := by
    intro L
    induction L with
    | nil => intro t ht; simp at ht
    | cons a tl ihL =>
      intro t ht
      cases t with
      | zero => simp
      | succ t' =>
        have ht' : t' < tl.length := by simp at ht; omega
        have hpar : Even (t' + 1) ↔ ¬ Even t' := by rw [Nat.even_add_one]
        have ih := ihL t' ht'
        have hget_cons : (a :: tl)[t' + 1] = tl[t'] := rfl
        simp only [List.take_succ_cons, evenIndexSum_sub_oddIndexSum_cons, hpar,
          hget_cons] at ih ⊢
        split_ifs at ih ⊢ <;> omega
  have hstep : ∀ u : ℕ, (hu1 : u + 1 < (polylineHeights (horizProfileWord r)).length) →
      (polylineHeights (horizProfileWord r))[u]'(by omega) ≤
        (polylineHeights (horizProfileWord r))[u + 1]'hu1 := by
    intro u hu1
    have hu : u < (polylineHeights (horizProfileWord r)).length := by omega
    rw [polylineHeights_horizProfileWord_getElem r u hu,
      polylineHeights_horizProfileWord_getElem r (u + 1) hu1]
    have hu1_lt : u + 1 < r.length := by
      rw [length_polylineHeights_horizProfileWord] at hu1; omega
    have hdiff := hdiff_gen r (u + 1) hu1_lt
    have hval : 0 ≤ if Even (u + 1) then r[u + 1] else -r[u + 1] := by
      split_ifs with hev
      · obtain ⟨q, hq⟩ := hev
        have hq' : 2 * q < r.length := by omega
        have hkm : 0 ≤ k + m := by omega
        simpa [hq, two_mul] using (hev_s q hq').1 hkm
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hev
        have hq' : 2 * q + 1 < r.length := by omega
        have hle := (hodd_s q hq').2 hk2
        simpa [hq] using Int.neg_nonneg.mpr hle
    omega
  intro i j hi hj hij
  clear heval hw hr_eq hr_len hev_sum hodd_sum hev_s hodd_s hk1 hk2 hn
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ j' ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (hj := by omega) (by omega)).trans (hstep j' hj)

/-- Construct a genuine Mathlib `YoungDiagram` from a finite column-height profile
`cols : List ℕ` that is antitone (`cols.SortedGE`). Cell `(row, col)` belongs to the diagram iff
`col < cols.length ∧ row < cols[col]`. -/
def youngDiagramOfColLens (cols : List ℕ) (hcols : cols.SortedGE) : YoungDiagram :=
  (YoungDiagram.ofRowLens cols hcols).transpose

theorem youngDiagramOfColLens_def (cols : List ℕ) (hcols : cols.SortedGE) :
    youngDiagramOfColLens cols hcols = (YoungDiagram.ofRowLens cols hcols).transpose := rfl

@[simp, grind =] theorem mem_youngDiagramOfColLens {cols : List ℕ} {hcols : cols.SortedGE}
    {c : ℕ × ℕ} :
    c ∈ youngDiagramOfColLens cols hcols ↔ ∃ h : c.2 < cols.length, c.1 < cols[c.2] := by
  simp [youngDiagramOfColLens_def, YoungDiagram.mem_transpose, YoungDiagram.mem_ofRowLens]

/-- Column lengths of `youngDiagramOfColLens cols hcols` match the nonzero prefix of `cols`. -/
theorem colLen_youngDiagramOfColLens {cols : List ℕ} (hcols : cols.SortedGE)
    (j : ℕ) (hj : j < cols.length) :
    (youngDiagramOfColLens cols hcols).colLen j = cols[j] := by
  rw [youngDiagramOfColLens_def, YoungDiagram.colLen_transpose]
  exact YoungDiagram.rowLen_ofRowLens ⟨j, hj⟩

/-- In the monotone regime `-m ≤ k ≤ 0` (`0 ≤ m`, `1 ≤ n`), the upper complement of the
polyline in the rectangle `[0, n] × [0, m]` forms a genuine Mathlib `YoungDiagram` with column
heights `m - y_0 ≥ m - y_1 ≥ ... ≥ m - y_{n-1}`. -/
def upperMonotoneDiagram (m : ℤ) (w : List (Gen × Bool)) (hsort : (polylineHeights w).SortedLE) :
    YoungDiagram :=
  youngDiagramOfColLens ((polylineHeights w).map fun y ↦ (m - y).toNat) (by
    rw [List.sortedGE_iff_pairwise]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.length_map] at hj
    simp only [List.getElem_map]
    have hle := (List.sortedLE_iff_getElem_le_getElem_of_le.mp hsort)
      (i := i) (j := j) (hi := by omega) (hj := hj) hij.le
    omega)

theorem mem_upperMonotoneDiagram {m : ℤ} {w : List (Gen × Bool)}
    {hsort : (polylineHeights w).SortedLE} {c : ℕ × ℕ} :
    c ∈ upperMonotoneDiagram m w hsort ↔
      ∃ h : c.2 < (polylineHeights w).length, (c.1 : ℤ) < m - (polylineHeights w)[c.2] := by
  simp only [upperMonotoneDiagram, mem_youngDiagramOfColLens, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨h, hc⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, hc⟩; exact ⟨h, by omega⟩

/-- In the monotone regime `-m ≤ k ≤ 0` (`0 ≤ m`, `1 ≤ n`), the lower complement of the
polyline in the rectangle `[0, n] × [0, m]` (viewed from the bottom-right corner under horizontal
reflection `x ↦ n - 1 - x`) forms a genuine Mathlib `YoungDiagram` with column heights
`y_{n-1} ≥ y_{n-2} ≥ ... ≥ y_0`. -/
def lowerMonotoneDiagram (w : List (Gen × Bool)) (hsort : (polylineHeights w).SortedLE) :
    YoungDiagram :=
  youngDiagramOfColLens (((polylineHeights w).reverse).map Int.toNat) (by
    rw [List.sortedGE_iff_pairwise]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.length_map, List.length_reverse] at hj
    simp only [List.getElem_map, List.getElem_reverse]
    have hle := (List.sortedLE_iff_getElem_le_getElem_of_le.mp hsort)
      (i := (polylineHeights w).length - 1 - j) (j := (polylineHeights w).length - 1 - i)
      (hi := by omega) (hj := by omega) (by omega)
    omega)

theorem mem_lowerMonotoneDiagram {w : List (Gen × Bool)}
    {hsort : (polylineHeights w).SortedLE} {c : ℕ × ℕ} :
    c ∈ lowerMonotoneDiagram w hsort ↔
      ∃ h : c.2 < (polylineHeights w).length,
        (c.1 : ℤ) < (polylineHeights w)[(polylineHeights w).length - 1 - c.2] := by
  simp only [lowerMonotoneDiagram, mem_youngDiagramOfColLens, List.length_map,
    List.length_reverse, List.getElem_map, List.getElem_reverse]
  constructor
  · rintro ⟨h, hc⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, hc⟩; exact ⟨h, by omega⟩

/-- Cardinality of `youngDiagramOfColLens cols hc` equals `cols.sum`. -/
theorem card_youngDiagramOfColLens (cols : List ℕ) (hc : cols.SortedGE) :
    (youngDiagramOfColLens cols hc).card = cols.sum := by
  rw [youngDiagramOfColLens_def, YoungDiagram.card_transpose, YoungDiagram.card]
  induction cols with
  | nil => simp [YoungDiagram.ofRowLens, YoungDiagram.cellsOfRowLens]
  | cons c cs ih =>
    have hcs : cs.SortedGE := by
      rw [List.sortedGE_iff_pairwise] at hc ⊢
      exact hc.tail
    have ih' := ih hcs
    simp only [YoungDiagram.ofRowLens, YoungDiagram.cellsOfRowLens, List.sum_cons]
    rw [Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_range,
        Finset.card_map]
      change c + (YoungDiagram.ofRowLens cs hcs).cells.card = c + cs.sum
      rw [ih']
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      simp only [Finset.mem_product, Finset.mem_singleton] at ha
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Function.Embedding.prodMap]
        at hb
      rcases hb with ⟨⟨a', b'⟩, _, hab⟩
      have : a = a' + 1 := (Prod.ext_iff.mp hab).1.symm
      omega

/-- Cardinality of `upperMonotoneDiagram m w hsort` as the column-height sum. -/
theorem card_upperMonotoneDiagram (m : ℤ) (w : List (Gen × Bool))
    (hsort : (polylineHeights w).SortedLE) :
    (upperMonotoneDiagram m w hsort).card =
      ((polylineHeights w).map fun y ↦ (m - y).toNat).sum := by
  dsimp only [upperMonotoneDiagram]
  exact card_youngDiagramOfColLens _ _

/-- Total cell count conservation in the monotone regime: the sum of the cardinalities of
`upperMonotoneDiagram m w hsort` and `lowerMonotoneDiagram w hsort` equals the area
`n.natAbs * m.toNat` of the bounding rectangle `ABCD`. -/
theorem card_upperMonotoneDiagram_add_card_lowerMonotoneDiagram {k m n : ℤ} (hm : 0 ≤ m)
    (hk1 : -m ≤ k) (hk2 : k ≤ 0) (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (hsort : (polylineHeights w).SortedLE) :
    (upperMonotoneDiagram m w hsort).card + (lowerMonotoneDiagram w hsort).card =
      n.natAbs * m.toNat := by
  have hlen_prof : (polylineHeights w).length = n.natAbs := by
    obtain ⟨_, _, _, r, ⟨hr_len, hr_eq, _⟩, _⟩ :=
      existsUnique_horizProfileWord_of_isGeodesic k m hn hw heval
    rw [hr_eq, length_polylineHeights_horizProfileWord, hr_len]; omega
  have hbounds : ∀ y ∈ polylineHeights w, 0 ≤ y ∧ y ≤ m := by
    intro y hy
    have hb := polylineHeights_mem_bounds hn hw heval hy
    obtain ⟨_, hmid, _⟩ := yMin_yMax_regimes hm
    obtain ⟨h0, hm'⟩ := hmid ⟨hk1, hk2⟩
    omega
  have hsum_eq : ∀ L : List ℤ, (∀ y ∈ L, 0 ≤ y ∧ y ≤ m) →
      (L.map fun y ↦ (m - y).toNat).sum + (L.reverse.map Int.toNat).sum =
        L.length * m.toNat := by
    intro L hL
    rw [List.map_reverse, List.sum_reverse]
    induction L with
    | nil => simp
    | cons y ys ih =>
      have hy := hL y List.mem_cons_self
      have hys := ih (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  dsimp only [upperMonotoneDiagram, lowerMonotoneDiagram]
  rw [card_youngDiagramOfColLens _ _, card_youngDiagramOfColLens _ _]
  simpa [hlen_prof] using hsum_eq (polylineHeights w) hbounds

/-! #### General-Regime `YoungDiagram` Decomposition (`ABCD` Complementarity for ALL `k, m : ℤ`) -/

/-- Decidable equality on `YoungDiagram` via finite-set equality of `cells`. -/
local instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram := fun a b ↦
  decidable_of_iff (a.cells = b.cells) YoungDiagram.ext_iff.symm

/-- Anchored `YoungDiagram` in the bounding rectangle `[0, n] × [yMin, yMax]`: embeds a
Mathlib `YoungDiagram` at horizontal anchor `anchorCol` and vertical bound `yRef` as a
finite set of unit lattice squares `(col, yBotCell) ∈ ℕ × ℤ`, representing the unit square
`[col, col + 1] × [yBotCell, yBotCell + 1]`. -/
structure AnchoredYoungDiagram where
  /-- Starting horizontal column index of the anchored Young diagram. -/
  anchorCol : ℕ
  /-- Orientation: `true` for an upper complement (rows descending from `yRef`), `false` for a
  lower complement (rows ascending from `yRef`, indexed right-to-left). -/
  isUpper : Bool
  /-- Vertical reference boundary (`yMax` for upper diagrams, `yMin` for lower diagrams). -/
  yRef : ℤ
  /-- Genuine Mathlib `YoungDiagram` capturing the monotone partition shape. -/
  diagram : YoungDiagram
  deriving DecidableEq

/-- The explicit set of lattice unit squares `[col, col + 1] × [y, y + 1]` in `ℕ × ℤ`
occupied by an `AnchoredYoungDiagram`. -/
def embedAnchoredYoungDiagram (d : AnchoredYoungDiagram) : Finset (ℕ × ℤ) :=
  d.diagram.cells.image fun ⟨row, col⟩ ↦
    if d.isUpper then (d.anchorCol + col, d.yRef - 1 - (row : ℤ))
    else (d.anchorCol + col, d.yRef + (row : ℤ))

theorem embedAnchoredYoungDiagram_def (d : AnchoredYoungDiagram) :
    embedAnchoredYoungDiagram d =
      d.diagram.cells.image fun ⟨row, col⟩ ↦
        if d.isUpper then (d.anchorCol + col, d.yRef - 1 - (row : ℤ))
        else (d.anchorCol + col, d.yRef + (row : ℤ)) := rfl

private theorem embedAnchoredYoungDiagram_injective_aux (d : AnchoredYoungDiagram) :
    Function.Injective fun p : ℕ × ℕ ↦
      if d.isUpper then (d.anchorCol + p.2, d.yRef - 1 - (p.1 : ℤ))
      else (d.anchorCol + p.2, d.yRef + (p.1 : ℤ)) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  cases hb : d.isUpper <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h <;>
    [exact Prod.ext (by omega) (by omega); exact Prod.ext (by omega) (by omega)]

@[simp, grind =] theorem mem_embedAnchoredYoungDiagram {d : AnchoredYoungDiagram}
    {p : ℕ × ℤ} :
    p ∈ embedAnchoredYoungDiagram d ↔
      ∃ row col : ℕ, (row, col) ∈ d.diagram ∧
        p = if d.isUpper then (d.anchorCol + col, d.yRef - 1 - (row : ℤ))
            else (d.anchorCol + col, d.yRef + (row : ℤ)) := by
  simp only [embedAnchoredYoungDiagram_def, Finset.mem_image, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨row, col⟩, hmem, rfl⟩; exact ⟨row, col, hmem, rfl⟩
  · rintro ⟨row, col, hmem, rfl⟩; exact ⟨(row, col), hmem, rfl⟩

@[simp, grind =] theorem card_embedAnchoredYoungDiagram (d : AnchoredYoungDiagram) :
    (embedAnchoredYoungDiagram d).card = d.diagram.card := by
  rw [embedAnchoredYoungDiagram_def, YoungDiagram.card]
  exact Finset.card_image_of_injective _ (embedAnchoredYoungDiagram_injective_aux d)

/-- Bounding-rectangle Young-diagram decomposition of a geodesic polyline in `[0, n] × [yMin,
yMax]`:
for each column `x ∈ [0, n)`, an upper and lower complement `YoungDiagram` piece capturing every
unit square strictly above and strictly below the polyline height `y_x`, packaged together as an
ordered list of non-nested `YoungDiagram`s (none is a subdiagram of another). -/
structure ABCDYoungDecomposition where
  /-- Horizontal width `n` of the bounding rectangle. -/
  width : ℕ
  /-- Lower vertical boundary `yMin`. -/
  yBot : ℤ
  /-- Upper vertical boundary `yMax`. -/
  yTop : ℤ
  /-- Ordered list of upper-complement anchored `YoungDiagram`s (one per column or monotone run). -/
  upperDiagrams : List AnchoredYoungDiagram
  /-- Ordered list of lower-complement anchored `YoungDiagram`s (one per column or monotone run). -/
  lowerDiagrams : List AnchoredYoungDiagram
  deriving DecidableEq

private lemma list_getElem!_eq {α : Type*} [Inhabited α] (L : List α) {i : ℕ}
    (hi : i < L.length) : L[i]! = L[i] := by
  exact getElem!_pos L i hi

/-- Single-column `YoungDiagram` of height `h` (empty when `h = 0`). -/
def singleColDiagram (h : ℕ) : YoungDiagram :=
  youngDiagramOfColLens (if h = 0 then [] else [h]) (by
    split_ifs <;> simp [List.sortedGE_iff_pairwise])

@[simp, grind =] theorem mem_singleColDiagram (h : ℕ) (c : ℕ × ℕ) :
    c ∈ singleColDiagram h ↔ c.2 = 0 ∧ c.1 < h := by
  rw [singleColDiagram, mem_youngDiagramOfColLens]
  split_ifs with hh
  · subst hh; simp
  · simp only [List.length_singleton, Nat.lt_one_iff]
    constructor
    · rintro ⟨hc2, hc1⟩; refine ⟨hc2, ?_⟩; simpa using hc1
    · rintro ⟨hc2, hc1⟩; refine ⟨hc2, ?_⟩; simpa using hc1

/-- Construct the canonical `ABCDYoungDecomposition` of a word `w` inside the bounding rectangle
`[0, n] × [yMin k m, yMax k m]` using genuine Mathlib `YoungDiagram`s. -/
def abcdYoungDecomposition (k m : ℤ) (w : List (Gen × Bool)) : ABCDYoungDecomposition :=
  let hs := polylineHeights w
  let yB := yMin k m
  let yT := yMax k m
  { width := hs.length
    yBot := yB
    yTop := yT
    upperDiagrams := (List.range hs.length).map fun x ↦
      { anchorCol := x
        isUpper := true
        yRef := yT
        diagram := singleColDiagram (yT - hs[x]!).toNat }
    lowerDiagrams := (List.range hs.length).map fun x ↦
      { anchorCol := x
        isUpper := false
        yRef := yB
        diagram := singleColDiagram (hs[x]! - yB).toNat } }

/-- No anchored diagram in the upper list of `abcdYoungDecomposition` has the same embedded lattice
cells as any other at a distinct index, and similarly for the lower list; moreover at distinct
column anchors no embedded cell set is a subset of another whenever the diagram is nonempty. -/
theorem abcdYoungDecomposition_incomparable (k m : ℤ) (w : List (Gen × Bool)) :
    let D := abcdYoungDecomposition k m w
    (∀ i j, (hi : i < D.upperDiagrams.length) → (hj : j < D.upperDiagrams.length) → i ≠ j →
      D.upperDiagrams[i].diagram ≠ ⊥ →
      ¬ (embedAnchoredYoungDiagram D.upperDiagrams[i] ⊆
          embedAnchoredYoungDiagram D.upperDiagrams[j])) ∧
    (∀ i j, (hi : i < D.lowerDiagrams.length) → (hj : j < D.lowerDiagrams.length) → i ≠ j →
      D.lowerDiagrams[i].diagram ≠ ⊥ →
      ¬ (embedAnchoredYoungDiagram D.lowerDiagrams[i] ⊆
          embedAnchoredYoungDiagram D.lowerDiagrams[j])) := by
  dsimp only [abcdYoungDecomposition]
  refine ⟨?_, ?_⟩
  · intro i j hi hj hne hbot hsub
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range] at hbot hsub
    have hne_bot :
        (singleColDiagram (yMax k m - (polylineHeights w)[i]!).toNat).cells.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hbot
      apply YoungDiagram.ext; rw [hemp]; rfl
    obtain ⟨⟨r, c⟩, hrc⟩ := hne_bot
    have hmem : (r, c) ∈ singleColDiagram (yMax k m - (polylineHeights w)[i]!).toNat := hrc
    have hc0 : c = 0 := ((mem_singleColDiagram _ _).mp hmem).1
    have hmem_emb : (i + c, yMax k m - 1 - (r : ℤ)) ∈
        embedAnchoredYoungDiagram
          { anchorCol := i, isUpper := true, yRef := yMax k m,
            diagram := singleColDiagram (yMax k m - (polylineHeights w)[i]!).toNat } :=
      mem_embedAnchoredYoungDiagram.mpr ⟨r, c, hmem, rfl⟩
    obtain ⟨r', c', hrc', hpt⟩ := mem_embedAnchoredYoungDiagram.mp (hsub hmem_emb)
    have hc'0 : c' = 0 := ((mem_singleColDiagram _ _).mp hrc').1
    simp only [↓reduceIte, Prod.mk.injEq] at hpt
    omega
  · intro i j hi hj hne hbot hsub
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range] at hbot hsub
    have hne_bot :
        (singleColDiagram ((polylineHeights w)[i]! - yMin k m).toNat).cells.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hbot
      apply YoungDiagram.ext; rw [hemp]; rfl
    obtain ⟨⟨r, c⟩, hrc⟩ := hne_bot
    have hmem : (r, c) ∈ singleColDiagram ((polylineHeights w)[i]! - yMin k m).toNat := hrc
    have hc0 : c = 0 := ((mem_singleColDiagram _ _).mp hmem).1
    have hmem_emb : (i + c, yMin k m + (r : ℤ)) ∈
        embedAnchoredYoungDiagram
          { anchorCol := i, isUpper := false, yRef := yMin k m,
            diagram := singleColDiagram ((polylineHeights w)[i]! - yMin k m).toNat } :=
      mem_embedAnchoredYoungDiagram.mpr ⟨r, c, hmem, rfl⟩
    obtain ⟨r', c', hrc', hpt⟩ := mem_embedAnchoredYoungDiagram.mp (hsub hmem_emb)
    have hc'0 : c' = 0 := ((mem_singleColDiagram _ _).mp hrc').1
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpt
    omega

/-- The union of the embedded upper diagrams of `abcdYoungDecomposition k m w` equals the exact
upper complement `{ (x, y) | 0 ≤ x < n ∧ y_x ≤ y < yMax k m }` inside `ABCD` for all
`k, m : ℤ` and `1 ≤ n`. -/
theorem mem_biUnion_abcdYoungDecomposition_upper {k m n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (x : ℕ) (y : ℤ) :
    (x, y) ∈ ((abcdYoungDecomposition k m w).upperDiagrams.toFinset.biUnion
        embedAnchoredYoungDiagram) ↔
      ∃ hx : x < (polylineHeights w).length, (polylineHeights w)[x] ≤ y ∧ y < yMax k m := by
  have hb := yMin_le_polylineHeights_and_le_yMax hn hw heval
  simp only [abcdYoungDecomposition, List.mem_toFinset, Finset.mem_biUnion, List.mem_map,
    List.mem_range, mem_embedAnchoredYoungDiagram]
  constructor
  · rintro ⟨d, ⟨x', hx', rfl⟩, r, c, hrc, hxy⟩
    rw [mem_singleColDiagram] at hrc
    obtain ⟨hc0, hr⟩ := hrc
    simp only [↓reduceIte, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    subst hc0; rw [add_zero] at *
    have hlt := (hb x' hx').2
    rw [list_getElem!_eq _ hx'] at hr
    exact ⟨hx', by omega, by omega⟩
  · rintro ⟨hx, hyl, hyu⟩
    refine ⟨_, ⟨x, hx, rfl⟩, (yMax k m - 1 - y).toNat, 0, ?_, ?_⟩
    · rw [mem_singleColDiagram]
      refine ⟨rfl, ?_⟩
      have hlt := (hb x hx).2
      rw [list_getElem!_eq _ hx]; omega
    · simp only [↓reduceIte, add_zero, Prod.mk.injEq, true_and]; omega

/-- The union of the embedded lower diagrams of `abcdYoungDecomposition k m w` equals the exact
lower complement `{ (x, y) | 0 ≤ x < n ∧ yMin k m ≤ y < y_x }` inside `ABCD` for all
`k, m : ℤ` and `1 ≤ n`. -/
theorem mem_biUnion_abcdYoungDecomposition_lower {k m n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (x : ℕ) (y : ℤ) :
    (x, y) ∈ ((abcdYoungDecomposition k m w).lowerDiagrams.toFinset.biUnion
        embedAnchoredYoungDiagram) ↔
      ∃ hx : x < (polylineHeights w).length, yMin k m ≤ y ∧ y < (polylineHeights w)[x] := by
  have hb := yMin_le_polylineHeights_and_le_yMax hn hw heval
  simp only [abcdYoungDecomposition, List.mem_toFinset, Finset.mem_biUnion, List.mem_map,
    List.mem_range, mem_embedAnchoredYoungDiagram]
  constructor
  · rintro ⟨d, ⟨x', hx', rfl⟩, r, c, hrc, hxy⟩
    rw [mem_singleColDiagram] at hrc
    obtain ⟨hc0, hr⟩ := hrc
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    subst hc0; rw [add_zero] at *
    rw [list_getElem!_eq _ hx'] at hr
    exact ⟨hx', by omega, by omega⟩
  · rintro ⟨hx, hyl, hyu⟩
    refine ⟨_, ⟨x, hx, rfl⟩, (y - yMin k m).toNat, 0, ?_, ?_⟩
    · rw [mem_singleColDiagram]
      refine ⟨rfl, ?_⟩
      have hlt := (hb x hx).1
      rw [list_getElem!_eq _ hx]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Prod.mk.injEq, true_and]; omega

private lemma evenIndexSum_sub_oddIndexSum_append_singleton (L : List ℤ) (z : ℤ) :
    evenIndexSum (L ++ [z]) - oddIndexSum (L ++ [z]) =
      (evenIndexSum L - oddIndexSum L) + (if Even L.length then z else -z) := by
  match L with
  | [] => simp
  | [a] =>
    have h1 : ¬ Even (1 : ℕ) := by decide
    simp [h1]; omega
  | a :: b :: tl' =>
    have ihL := evenIndexSum_sub_oddIndexSum_append_singleton tl' z
    have hpar : Even ((a :: b :: tl').length) ↔ Even tl'.length := by
      simp only [List.length_cons, Nat.even_add_one, not_not]
    simp only [List.cons_append, evenIndexSum_cons_cons, oddIndexSum_cons_cons, hpar] at ihL ⊢
    omega

/-- Two geodesic signed words representing `(k, m, n)` (`1 ≤ n`) are equal if and only if their
`ABCDYoungDecomposition`s in the bounding rectangle `[0, n] × [yMin k m, yMax k m]` coincide,
across all `k, m : ℤ`. -/
theorem geodesic_eq_iff_youngDiagrams_eq {k m n : ℤ} (hn : 1 ≤ n)
    {w₁ w₂ : List (Gen × Bool)}
    (hw₁ : ckGenerators.IsGeodesic w₁) (heval₁ : ckEval w₁ = ckNormalFormEquiv.symm ⟨k, m, n⟩)
    (hw₂ : ckGenerators.IsGeodesic w₂) (heval₂ : ckEval w₂ = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    w₁ = w₂ ↔ abcdYoungDecomposition k m w₁ = abcdYoungDecomposition k m w₂ := by
  refine ⟨fun h ↦ h ▸ rfl, fun hd ↦ ?_⟩
  have hlen_w : (polylineHeights w₁).length = (polylineHeights w₂).length :=
    congrArg ABCDYoungDecomposition.width hd
  have hy_eq : polylineHeights w₁ = polylineHeights w₂ := by
    apply List.ext_getElem hlen_w
    intro x hx₁ hx₂
    have hu₁ := congrArg ABCDYoungDecomposition.upperDiagrams hd
    have hx₁' : x < (abcdYoungDecomposition k m w₁).upperDiagrams.length := by
      simpa [abcdYoungDecomposition] using hx₁
    have hx₂' : x < (abcdYoungDecomposition k m w₂).upperDiagrams.length := by
      simpa [abcdYoungDecomposition] using hx₂
    have hget : (abcdYoungDecomposition k m w₁).upperDiagrams[x]'hx₁' =
        (abcdYoungDecomposition k m w₂).upperDiagrams[x]'hx₂' := by
      have := congrArg (fun L ↦ L[x]?) hu₁
      rwa [List.getElem?_eq_getElem hx₁', List.getElem?_eq_getElem hx₂', Option.some.injEq] at this
    simp only [abcdYoungDecomposition, List.getElem_map, List.getElem_range] at hget
    have hdiag := congrArg AnchoredYoungDiagram.diagram hget
    have hb₁ := (yMin_le_polylineHeights_and_le_yMax hn hw₁ heval₁ x hx₁).2
    have hb₂ := (yMin_le_polylineHeights_and_le_yMax hn hw₂ heval₂ x hx₂).2
    rw [list_getElem!_eq _ hx₁, list_getElem!_eq _ hx₂] at hdiag
    have hcol : ∀ (a b : ℕ), singleColDiagram a = singleColDiagram b → a = b := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (a, 0) ∈ singleColDiagram b := (mem_singleColDiagram b (a, 0)).mpr ⟨rfl, hlt⟩
        rw [← hab] at hmem; simp at hmem
      · have hmem : (b, 0) ∈ singleColDiagram a := (mem_singleColDiagram a (b, 0)).mpr ⟨rfl, hgt⟩
        rw [hab] at hmem; simp at hmem
    have hto := hcol _ _ hdiag
    omega
  obtain ⟨_, _, _, r₁, ⟨hr₁_len, hr₁_eq, hev₁, _⟩, _⟩ :=
    existsUnique_horizProfileWord_of_isGeodesic k m hn hw₁ heval₁
  obtain ⟨_, _, _, r₂, ⟨hr₂_len, hr₂_eq, hev₂, _⟩, _⟩ :=
    existsUnique_horizProfileWord_of_isGeodesic k m hn hw₂ heval₂
  rw [hr₁_eq, hr₂_eq] at hy_eq ⊢
  have hr_len : r₁.length = r₂.length := by omega
  have hr_pref : ∀ t ≤ r₁.length - 1,
      evenIndexSum (r₁.take t) - oddIndexSum (r₁.take t) =
        evenIndexSum (r₂.take t) - oddIndexSum (r₂.take t) := by
    intro t ht
    cases t with
    | zero => simp
    | succ t' =>
      have ht'₁ : t' < (polylineHeights (horizProfileWord r₁)).length := by
        rw [length_polylineHeights_horizProfileWord]; omega
      have ht'₂ : t' < (polylineHeights (horizProfileWord r₂)).length := by
        rw [length_polylineHeights_horizProfileWord]; omega
      have hget := congrArg (fun L ↦ L[t']?) hy_eq
      rw [List.getElem?_eq_getElem ht'₁, List.getElem?_eq_getElem ht'₂, Option.some.injEq] at hget
      rwa [polylineHeights_horizProfileWord_getElem r₁ t' ht'₁,
        polylineHeights_horizProfileWord_getElem r₂ t' ht'₂] at hget
  have hr_eq : r₁ = r₂ := by
    have helts : ∀ j : ℕ, (hj₁ : j < r₁.length) → (hj₂ : j < r₂.length) → r₁[j] = r₂[j] := by
      intro j hj₁ hj₂
      by_cases hlast : j = r₁.length - 1
      · have heven_or_odd : Even j ∨ Odd j := Nat.even_or_odd j
        have hpref := hr_pref j (by omega)
        have hdrop₁ : r₁.take j ++ [r₁[j]] = r₁ := by
          have htake1 := List.take_concat_get' r₁ j hj₁
          have hlen1 : r₁.take (j + 1) = r₁ := List.take_of_length_le (by omega)
          rwa [hlen1] at htake1
        have hdrop₂ : r₂.take j ++ [r₂[j]] = r₂ := by
          have htake2 := List.take_concat_get' r₂ j hj₂
          have hlen2 : r₂.take (j + 1) = r₂ := List.take_of_length_le (by omega)
          rwa [hlen2] at htake2
        have hs₁ := congrArg (fun M ↦ evenIndexSum M - oddIndexSum M) hdrop₁
        have hs₂ := congrArg (fun M ↦ evenIndexSum M - oddIndexSum M) hdrop₂
        rw [evenIndexSum_sub_oddIndexSum_append_singleton, List.length_take_of_le (by omega)] at hs₁
        rw [evenIndexSum_sub_oddIndexSum_append_singleton, List.length_take_of_le (by omega)] at hs₂
        have hev_tot₁ : evenIndexSum r₁ - oddIndexSum r₁ = (k + m) - k := by omega
        have hev_tot₂ : evenIndexSum r₂ - oddIndexSum r₂ = (k + m) - k := by omega
        rw [hev_tot₁] at hs₁; rw [hev_tot₂] at hs₂
        split_ifs at hs₁ hs₂ <;> omega
      · have hlt : j + 1 ≤ r₁.length - 1 := by omega
        have hp1 := hr_pref (j + 1) hlt
        have hp0 := hr_pref j (by omega)
        have hstep : ∀ (L : List ℤ) (t : ℕ) (ht : t < L.length),
            (evenIndexSum (L.take (t + 1)) - oddIndexSum (L.take (t + 1))) -
              (evenIndexSum (L.take t) - oddIndexSum (L.take t)) =
              (if Even t then L[t] else -L[t]) := by
          intro L
          induction L with
          | nil => intro t ht; simp at ht
          | cons a tl ihL =>
            intro t ht
            cases t with
            | zero => simp
            | succ t' =>
              have ht' : t' < tl.length := by simp at ht; omega
              have hpar : Even (t' + 1) ↔ ¬ Even t' := by rw [Nat.even_add_one]
              have ih := ihL t' ht'
              have hget_cons : (a :: tl)[t' + 1] = tl[t'] := rfl
              simp only [List.take_succ_cons, evenIndexSum_sub_oddIndexSum_cons, hpar,
                hget_cons] at ih ⊢
              split_ifs at ih ⊢ <;> omega
        have hs₁ := hstep r₁ j hj₁
        have hs₂ := hstep r₂ j hj₂
        rw [hp1, hp0] at hs₁
        split_ifs at hs₁ hs₂ <;> omega
    exact List.ext_getElem hr_len fun j hj₁ hj₂ ↦ helts j hj₁ hj₂
  rw [hr_eq]

/-- Counterexamples to the literal vertical $y$-intervals in `ABCD`:
1. At `(-1, 3, 4)` (`k < 0 ∧ m > 0`), `horizProfileWord [0, -1, 0, 0, 2]` (`a b⁻¹ a³ b²`) is
   geodesic with heights `[0, 1, 1, 1]`, which escape `[k + m, -k] = [2, 1]`.
2. At `(-1, -2, 2)` (`k < 0 ∧ m < 0`), `horizProfileWord [0, -1, -3]` (`a b⁻¹ a b⁻³`) is geodesic
   with heights `[0, 1]`, which escape `[m + k, m - k] = [-3, -1]`.
3. At `(1, -2, 2)` (`k > 0 ∧ m < 0`), `horizProfileWord [0, 1, -1]` (`a b a b⁻¹`) is geodesic with
   heights `[0, -1]`, where `0` escapes `[m, k + m] = [-2, -1]`. -/
theorem abcd_literal_rectangle_counterexamples :
    let w₁ := horizProfileWord [0, -1, 0, 0, 2]
    let w₂ := horizProfileWord [0, -1, -3]
    let w₃ := horizProfileWord [0, 1, -1]
    (ckGenerators.IsGeodesic w₁ ∧ ckEval w₁ = ckNormalFormEquiv.symm ⟨-1, 3, 4⟩ ∧
      polylineHeights w₁ = [0, 1, 1, 1] ∧ ¬ ∀ y ∈ polylineHeights w₁, (-1 + 3 : ℤ) ≤ y ∧ y ≤ 1) ∧
    (ckGenerators.IsGeodesic w₂ ∧ ckEval w₂ = ckNormalFormEquiv.symm ⟨-1, -2, 2⟩ ∧
      polylineHeights w₂ = [0, 1] ∧ ¬ ∀ y ∈ polylineHeights w₂, (-2 + -1 : ℤ) ≤ y ∧ y ≤ -2 - -1) ∧
    (ckGenerators.IsGeodesic w₃ ∧ ckEval w₃ = ckNormalFormEquiv.symm ⟨1, -2, 2⟩ ∧
      polylineHeights w₃ = [0, -1] ∧ ¬ ∀ y ∈ polylineHeights w₃, (-2 : ℤ) ≤ y ∧ y ≤ 1 + -2) := by
  have hev₁ : ckEval (horizProfileWord [0, -1, 0, 0, 2]) = ckNormalFormEquiv.symm ⟨-1, 3, 4⟩ := by
    apply ckNormalFormEquiv.injective
    rw [ckNormalFormEquiv_ckEval_horizProfileWord (by simp), ckNormalFormEquiv.apply_symm_apply]
    decide
  have hg₁ : ckGenerators.IsGeodesic (horizProfileWord [0, -1, 0, 0, 2]) := by
    rw [ckGenerators_isGeodesic_iff, hev₁, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero (-1) 3 (by omega),
      length_horizProfileWord (r := [0, -1, 0, 0, 2]) (by simp)]
    decide
  have hev₂ : ckEval (horizProfileWord [0, -1, -3]) = ckNormalFormEquiv.symm ⟨-1, -2, 2⟩ := by
    apply ckNormalFormEquiv.injective
    rw [ckNormalFormEquiv_ckEval_horizProfileWord (by simp), ckNormalFormEquiv.apply_symm_apply]
    decide
  have hg₂ : ckGenerators.IsGeodesic (horizProfileWord [0, -1, -3]) := by
    rw [ckGenerators_isGeodesic_iff, hev₂, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero (-1) (-2) (by omega),
      length_horizProfileWord (r := [0, -1, -3]) (by simp)]
    decide
  have hev₃ : ckEval (horizProfileWord [0, 1, -1]) = ckNormalFormEquiv.symm ⟨1, -2, 2⟩ := by
    apply ckNormalFormEquiv.injective
    rw [ckNormalFormEquiv_ckEval_horizProfileWord (by simp), ckNormalFormEquiv.apply_symm_apply]
    decide
  have hg₃ : ckGenerators.IsGeodesic (horizProfileWord [0, 1, -1]) := by
    rw [ckGenerators_isGeodesic_iff, hev₃, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero 1 (-2) (by omega),
      length_horizProfileWord (r := [0, 1, -1]) (by simp)]
    decide
  exact ⟨⟨hg₁, hev₁, by decide, by decide⟩, ⟨hg₂, hev₂, by decide, by decide⟩,
    ⟨hg₃, hev₃, by decide, by decide⟩⟩

end Papers.arxiv_2204_07383

end

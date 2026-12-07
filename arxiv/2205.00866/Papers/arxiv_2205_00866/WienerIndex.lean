module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Lu-Lu Fang, Qian Zheng,
   Xin-Bei Peng, "The Laplacians, Kirchhoff index and complexity of linear M\"obius and cylinder
   octagonal-quadrilateral networks", arXiv:2205.00866 (v2), https://arxiv.org/abs/2205.00866.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import Papers.arxiv_2205_00866.Defs

import Mathlib.Tactic.Ring

/-!
# Wiener Index of Möbius and Cylinder Octagonal-Quadrilateral Networks

Vertex transmissions, automorphism orbits, degree-stratified transmission sums, and closed-form
Wiener indices under standard Lean axioms for the Möbius octagonal-quadrilateral network
$Q_n(8,4)$ (`mobiusOctQuadGraph n`) and cylinder octagonal-quadrilateral network $Q'_n(8,4)$
(`cylinderOctQuadGraph n`).

## Main declarations

- **Rung-vertex classification and degrees**:
  - `Papers.arxiv_2205_00866.isRungVertex`, `isRungVertex_def`, `isRungVertex_inl`,
    `isRungVertex_inr`
  - `Papers.arxiv_2205_00866.degree_mobiusOctQuadGraph_eq_three_iff`,
    `degree_mobiusOctQuadGraph_eq_two_iff`,
    `degree_cylinderOctQuadGraph_eq_three_iff`,
    `degree_cylinderOctQuadGraph_eq_two_iff`
- **Vertex transmissions and degree-stratified sums**:
  - `Papers.arxiv_2205_00866.transmission_mobiusOctQuadGraph_of_isRungIdx`,
    `transmission_mobiusOctQuadGraph_of_not_isRungIdx`,
    `transmission_mobiusOctQuadGraph_one_of_not_isRungIdx`
  - `Papers.arxiv_2205_00866.transmission_cylinderOctQuadGraph_of_isRungIdx`,
    `transmission_cylinderOctQuadGraph_of_not_isRungIdx`
  - `Papers.arxiv_2205_00866.mobiusOmega1_eq`, `mobiusOmega2_eq`,
    `sum_transmission_mobiusOctQuadGraph_degree_two`,
    `sum_transmission_mobiusOctQuadGraph_degree_three`
  - `Papers.arxiv_2205_00866.cylinderOmega1_eq`, `cylinderOmega2_eq`,
    `sum_transmission_cylinderOctQuadGraph_degree_two`,
    `sum_transmission_cylinderOctQuadGraph_degree_three`
- **Wiener index closed forms and boundary/errata evaluations**:
  - `Papers.arxiv_2205_00866.wienerIndex_mobiusOctQuadGraph`,
    `wienerIndex_mobiusOctQuadGraph_one`,
    `wienerIndex_mobiusOctQuadGraph_one_ne_formula`,
    `wienerIndex_mobiusOctQuadGraph_one_counterexample`
  - `Papers.arxiv_2205_00866.wienerIndex_cylinderOctQuadGraph`,
    `wienerIndex_cylinderOctQuadGraph_ne_sub_eight_mul`,
    `Papers.arxiv_2205_00866.wienerIndex_cylinderOctQuadGraph_one_counterexample`,
    `wienerIndex_cylinderOctQuadGraph_two_counterexample`

## Source correspondence

- `arXiv:2205.00866v2`, Section 4, Theorem 4.1 and Equations (4.12)–(4.14): degree-`2` total
  transmission $\omega_1 = 4n(8n^2 + 4n + 3)$ (`2 ≤ n`), degree-`3` total transmission
  $\omega_2 = 4n(8n^2 + 4n - 1)$ (`1 ≤ n`), and Möbius Wiener index
  $W(Q_n(8,4)) = 32n^3 + 16n^2 + 4n$ (`2 ≤ n`).
- `arXiv:2205.00866v2`, Section 4, Theorem 4.2 and Equations (4.15)–(4.17): degree-`2` total
  transmission $\omega_1 = 4n(8n^2 + 4n + 4)$ (`1 ≤ n`), degree-`3` total transmission
  $\omega_2 = 4n(8n^2 + 4n)$ (`1 ≤ n`), and cylinder Wiener index
  $W(Q'_n(8,4)) = 32n^3 + 16n^2 + 8n$ (`1 ≤ n`).

## Formalization Notes

- In `arXiv:2205.00866v2`, Section 4, Theorem 4.1 states $W(Q_n(8,4)) = 32n^3 + 16n^2 + 4n$
  without writing a lower bound on $n$ in the theorem display, while line 809 of its proof notes
  $(n \ge 2)$. At $n = 1$, each degree-`2` vertex of $Q_1(8,4)$ has transmission $14$ rather than
  $15$, giving $W(Q_1(8,4)) = 50 \neq 52 = 32(1)^3 + 16(1)^2 + 4(1)$
  (`wienerIndex_mobiusOctQuadGraph_one`, `wienerIndex_mobiusOctQuadGraph_one_ne_formula`). Making
  the proof's condition `2 ≤ n` explicit yields `wienerIndex_mobiusOctQuadGraph`.
- In `arXiv:2205.00866v2`, Section 4, Theorem 4.2 and Equation (4.17) display
  $W(Q'_n(8,4)) = 32n^3 + 16n^2 - 8n$. However, the paper's displayed degree-`2` and degree-`3`
  sums in Equations (4.15) and (4.16) evaluate to $\omega_1 = 4n(8n^2 + 4n + 4)$ and
  $\omega_2 = 4n(8n^2 + 4n)$ (`cylinderOmega1_eq`, `cylinderOmega2_eq`), whose half-sum is
  $32n^3 + 16n^2 + 8n$ with $+8n$ rather than $-8n$ (`wienerIndex_cylinderOctQuadGraph`,
  `wienerIndex_cylinderOctQuadGraph_ne_sub_eight_mul`,
  `wienerIndex_cylinderOctQuadGraph_two_counterexample`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2205_00866

/-! ### 1. Rung-Vertex Classification and Degrees -/

/-- Predicate selecting the rung vertices of `OctQuadVertex n` (rail indices congruent to `0` or
`3` modulo `4` on either rail). -/
def isRungVertex {n : ℕ} : OctQuadVertex n → Prop
  | .inl i => isRungIdx i
  | .inr i => isRungIdx i

/-- Definitional expansion of `isRungVertex`. -/
theorem isRungVertex_def {n : ℕ} (v : OctQuadVertex n) :
    isRungVertex v = Sum.elim isRungIdx isRungIdx v := by
  cases v <;> rfl

/-- Evaluation of `isRungVertex` on top-rail vertices. -/
@[simp, grind =]
theorem isRungVertex_inl {n : ℕ} (i : Fin (4 * n)) :
    isRungVertex (.inl i) ↔ isRungIdx i := Iff.rfl

/-- Evaluation of `isRungVertex` on bottom-rail vertices. -/
@[simp, grind =]
theorem isRungVertex_inr {n : ℕ} (i : Fin (4 * n)) :
    isRungVertex (.inr i) ↔ isRungIdx i := Iff.rfl

/-- Decidable predicate instance for `isRungVertex`. -/
instance instDecidablePredIsRungVertex {n : ℕ} : DecidablePred (@isRungVertex n)
  | .inl i => inferInstanceAs (Decidable (isRungIdx i))
  | .inr i => inferInstanceAs (Decidable (isRungIdx i))

/-- For `1 ≤ n`, a vertex of `mobiusOctQuadGraph n` has degree `3` if and only if it is a rung
vertex. -/
theorem degree_mobiusOctQuadGraph_eq_three_iff {n : ℕ} (hn : 1 ≤ n) (v : OctQuadVertex n) :
    (mobiusOctQuadGraph n).degree v = 3 ↔ isRungVertex v := by
  rcases v with i | i
  · rw [degree_mobiusOctQuadGraph_inl hn i, isRungVertex_inl]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h
  · rw [degree_mobiusOctQuadGraph_inr hn i, isRungVertex_inr]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h

/-- For `1 ≤ n`, a vertex of `mobiusOctQuadGraph n` has degree `2` if and only if it is not a rung
vertex. -/
theorem degree_mobiusOctQuadGraph_eq_two_iff {n : ℕ} (hn : 1 ≤ n) (v : OctQuadVertex n) :
    (mobiusOctQuadGraph n).degree v = 2 ↔ ¬ isRungVertex v := by
  rcases v with i | i
  · rw [degree_mobiusOctQuadGraph_inl hn i, isRungVertex_inl]
    split_ifs with h
    · exact iff_of_false (by decide) (not_not.mpr h)
    · exact iff_of_true rfl h
  · rw [degree_mobiusOctQuadGraph_inr hn i, isRungVertex_inr]
    split_ifs with h
    · exact iff_of_false (by decide) (not_not.mpr h)
    · exact iff_of_true rfl h

/-- For `1 ≤ n`, a vertex of `cylinderOctQuadGraph n` has degree `3` if and only if it is a rung
vertex. -/
theorem degree_cylinderOctQuadGraph_eq_three_iff {n : ℕ} (hn : 1 ≤ n) (v : OctQuadVertex n) :
    (cylinderOctQuadGraph n).degree v = 3 ↔ isRungVertex v := by
  rcases v with i | i
  · rw [degree_cylinderOctQuadGraph_inl hn i, isRungVertex_inl]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h
  · rw [degree_cylinderOctQuadGraph_inr hn i, isRungVertex_inr]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h

/-- For `1 ≤ n`, a vertex of `cylinderOctQuadGraph n` has degree `2` if and only if it is not a
rung vertex. -/
theorem degree_cylinderOctQuadGraph_eq_two_iff {n : ℕ} (hn : 1 ≤ n) (v : OctQuadVertex n) :
    (cylinderOctQuadGraph n).degree v = 2 ↔ ¬ isRungVertex v := by
  rcases v with i | i
  · rw [degree_cylinderOctQuadGraph_inl hn i, isRungVertex_inl]
    split_ifs with h
    · exact iff_of_false (by decide) (not_not.mpr h)
    · exact iff_of_true rfl h
  · rw [degree_cylinderOctQuadGraph_inr hn i, isRungVertex_inr]
    split_ifs with h
    · exact iff_of_false (by decide) (not_not.mpr h)
    · exact iff_of_true rfl h

/-! ### 2. Distance Characterization via 1-Lipschitz Bounds and Greedy Descent -/

private theorem walk_lipschitz {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hlip : ∀ u w, G.Adj u w → f u ≤ f w + 1) :
    ∀ {x y : V} (p : G.Walk x y), f y ≤ f x + p.length
  | _, _, .nil => by simp
  | _, _, .cons hxz q => by
    have hzx := hlip _ _ hxz.symm
    have hq := walk_lipschitz hlip q
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_walk_of_descent {V : Type*} {G : SimpleGraph V} {s : V} {f : V → ℕ}
    (hs : f s = 0) (hlip : ∀ u w, G.Adj u w → f u ≤ f w + 1)
    (hdesc : ∀ u, u ≠ s → ∃ w, G.Adj u w ∧ f w + 1 ≤ f u) :
    ∀ k u, f u = k → ∃ p : G.Walk s u, p.length = k
  | 0, u, hu => by
    by_cases hus : u = s
    · subst hus; exact ⟨.nil, rfl⟩
    · obtain ⟨w, _, hw⟩ := hdesc u hus
      omega
  | k + 1, u, hu => by
    have hus : u ≠ s := by rintro rfl; omega
    obtain ⟨w, huw, hw⟩ := hdesc u hus
    have huw' := hlip u w huw
    have hfw : f w = k := by omega
    obtain ⟨p, hp⟩ := exists_walk_of_descent hs hlip hdesc k w hfw
    exact ⟨p.concat huw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩

private theorem dist_eq_of_lipschitz_and_descent {V : Type*} (G : SimpleGraph V) (s : V)
    (f : V → ℕ) (hs : f s = 0) (hlip : ∀ u w, G.Adj u w → f u ≤ f w + 1)
    (hdesc : ∀ u, u ≠ s → ∃ w, G.Adj u w ∧ f w + 1 ≤ f u) (u : V) :
    G.dist s u = f u := by
  obtain ⟨p, hp⟩ := exists_walk_of_descent hs hlip hdesc (f u) u rfl
  have hle : G.dist s u ≤ f u := hp ▸ G.dist_le p
  have hr : G.Reachable s u := ⟨p⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have hge : f u ≤ G.dist s u := by
    have hqlip := walk_lipschitz hlip q
    omega
  exact Nat.le_antisymm hle hge

/-! ### 3. Cyclic Adjacency, Cyclic Distance, and Shift/Reflection Symmetries on `Fin M` -/

private def cycAdj {M : ℕ} (u v : Fin M) : Prop :=
  (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
    ((u.val = 0 ∧ v.val + 1 = M) ∨ (v.val = 0 ∧ u.val + 1 = M))

private theorem cycAdj_symm {M : ℕ} {u v : Fin M} (h : cycAdj u v) : cycAdj v u := by
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem cycAdj_irrefl {M : ℕ} (hM : 2 ≤ M) (u : Fin M) : ¬ cycAdj u u := by
  simp only [cycAdj]; omega

private def cycDist (M a b : ℕ) : ℕ :=
  if a ≤ b then min (b - a) (M + a - b) else min (a - b) (M + b - a)

private theorem cycDist_self (M a : ℕ) : cycDist M a a = 0 := by
  unfold cycDist; split_ifs <;> omega

private theorem cycDist_lipschitz {M : ℕ} {a : ℕ} (ha : a < M) {u w : Fin M}
    (huw : cycAdj u w) :
    cycDist M a u.val ≤ cycDist M a w.val + 1 := by
  have hu := u.isLt
  have hw := w.isLt
  unfold cycDist
  simp only [cycAdj] at huw
  split_ifs <;> omega

private theorem cycDist_descent {M : ℕ} (hM : 2 ≤ M) {a : ℕ} (ha : a < M) (u : Fin M)
    (hne : u.val ≠ a) :
    ∃ w : Fin M, cycAdj u w ∧ cycDist M a w.val + 1 = cycDist M a u.val := by
  have hu := u.isLt
  let nextVal : ℕ := if u.val + 1 < M then u.val + 1 else 0
  let prevVal : ℕ := if u.val = 0 then M - 1 else u.val - 1
  let wNext : Fin M := ⟨nextVal, by dsimp [nextVal]; split_ifs <;> omega⟩
  let wPrev : Fin M := ⟨prevVal, by dsimp [prevVal]; split_ifs <;> omega⟩
  have hadjNext : cycAdj u wNext := by
    simp only [cycAdj, wNext, nextVal]
    split_ifs <;> omega
  have hadjPrev : cycAdj u wPrev := by
    simp only [cycAdj, wPrev, prevVal]
    split_ifs <;> omega
  have hor : cycDist M a nextVal + 1 = cycDist M a u.val ∨
      cycDist M a prevVal + 1 = cycDist M a u.val := by
    dsimp [cycDist, nextVal, prevVal]
    split_ifs <;> omega
  rcases hor with h1 | h2
  · exact ⟨wNext, hadjNext, h1⟩
  · exact ⟨wPrev, hadjPrev, h2⟩

private theorem cycDist_shift_four_mul {n : ℕ} {a : ℕ} (ha : a < 4 * n) {u w : ℕ}
    (hu : u < 8 * n) (hw : w < 8 * n) (hshift : u + 4 * n = w ∨ w + 4 * n = u) :
    cycDist (8 * n) a w = cycDist (8 * n) (4 * n + a) u ∧
      cycDist (8 * n) (4 * n + a) w = cycDist (8 * n) a u := by
  unfold cycDist; split_ifs <;> omega

private def shiftVal (M s x : ℕ) : ℕ :=
  if x + s < M then x + s else x + s - M

private def unshiftVal (M s x : ℕ) : ℕ :=
  if s ≤ x then x - s else x + M - s

private def finShiftEquiv {M : ℕ} (s : ℕ) (hs : s < M) : Fin M ≃ Fin M where
  toFun i := ⟨shiftVal M s i.val, by have := i.isLt; dsimp [shiftVal]; split_ifs <;> omega⟩
  invFun j := ⟨unshiftVal M s j.val, by have := j.isLt; dsimp [unshiftVal]; split_ifs <;> omega⟩
  left_inv i := by have := i.isLt; ext; dsimp [shiftVal, unshiftVal]; split_ifs <;> omega
  right_inv j := by have := j.isLt; ext; dsimp [shiftVal, unshiftVal]; split_ifs <;> omega

@[simp]
private theorem val_finShiftEquiv {M : ℕ} {s : ℕ} (hs : s < M) (i : Fin M) :
    (finShiftEquiv s hs i).val = shiftVal M s i.val := rfl

private theorem cycAdj_finShiftEquiv {M : ℕ} {s : ℕ} (hs : s < M) (i j : Fin M) :
    cycAdj (finShiftEquiv s hs i) (finShiftEquiv s hs j) ↔ cycAdj i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [cycAdj, val_finShiftEquiv, shiftVal]
  split_ifs <;> omega

private theorem mod_four_finShiftEquiv {M : ℕ} (hM4 : M % 4 = 0) {s : ℕ} (hs : s < M)
    (hs4 : s % 4 = 0) (i : Fin M) :
    (finShiftEquiv s hs i).val % 4 = i.val % 4 := by
  have hi := i.isLt
  simp only [val_finShiftEquiv, shiftVal]
  split_ifs <;> omega

private theorem half_shift_finShiftEquiv {K : ℕ} {s : ℕ} (hs : s < 2 * K) (i j : Fin (2 * K)) :
    ((finShiftEquiv s hs i).val + K = (finShiftEquiv s hs j).val ∨
        (finShiftEquiv s hs j).val + K = (finShiftEquiv s hs i).val) ↔
      (i.val + K = j.val ∨ j.val + K = i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [val_finShiftEquiv, shiftVal]
  split_ifs <;> omega

private def reflVal (M x : ℕ) : ℕ :=
  if x ≤ 3 then 3 - x else M + 3 - x

private def finReflEquiv {M : ℕ} (hM : 4 ≤ M) : Fin M ≃ Fin M where
  toFun i := ⟨reflVal M i.val, by have := i.isLt; dsimp [reflVal]; split_ifs <;> omega⟩
  invFun i := ⟨reflVal M i.val, by have := i.isLt; dsimp [reflVal]; split_ifs <;> omega⟩
  left_inv i := by have := i.isLt; ext; dsimp [reflVal]; split_ifs <;> omega
  right_inv i := by have := i.isLt; ext; dsimp [reflVal]; split_ifs <;> omega

@[simp]
private theorem val_finReflEquiv {M : ℕ} (hM : 4 ≤ M) (i : Fin M) :
    (finReflEquiv hM i).val = reflVal M i.val := rfl

private theorem cycAdj_finReflEquiv {M : ℕ} (hM : 4 ≤ M) (i j : Fin M) :
    cycAdj (finReflEquiv hM i) (finReflEquiv hM j) ↔ cycAdj i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [cycAdj, val_finReflEquiv, reflVal]
  split_ifs <;> omega

private theorem isRung_finReflEquiv {M : ℕ} (hM : 4 ≤ M) (hM4 : M % 4 = 0) (i : Fin M) :
    ((finReflEquiv hM i).val % 4 = 0 ∨ (finReflEquiv hM i).val % 4 = 3) ↔
      (i.val % 4 = 0 ∨ i.val % 4 = 3) := by
  have hi := i.isLt
  simp only [val_finReflEquiv, reflVal]
  split_ifs <;> omega

private theorem half_shift_finReflEquiv {K : ℕ} (hM : 4 ≤ 2 * K) (i j : Fin (2 * K)) :
    ((finReflEquiv hM i).val + K = (finReflEquiv hM j).val ∨
        (finReflEquiv hM j).val + K = (finReflEquiv hM i).val) ↔
      (i.val + K = j.val ∨ j.val + K = i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [val_finReflEquiv, reflVal]
  split_ifs <;> omega

private theorem exists_shift_or_refl {M : ℕ} (hM : 4 ≤ M) (hM4 : M % 4 = 0) (u : Fin M) :
    (u.val % 4 = 0 ∨ u.val % 4 = 3 →
      ∃ e : Fin M ≃ Fin M,
        (∀ a b, cycAdj (e a) (e b) ↔ cycAdj a b) ∧
        (∀ a, ((e a).val % 4 = 0 ∨ (e a).val % 4 = 3) ↔ (a.val % 4 = 0 ∨ a.val % 4 = 3)) ∧
        (∀ K, M = 2 * K → ∀ a b,
          ((e a).val + K = (e b).val ∨ (e b).val + K = (e a).val) ↔
            (a.val + K = b.val ∨ b.val + K = a.val)) ∧
        e ⟨0, by omega⟩ = u) ∧
    (¬ (u.val % 4 = 0 ∨ u.val % 4 = 3) →
      ∃ e : Fin M ≃ Fin M,
        (∀ a b, cycAdj (e a) (e b) ↔ cycAdj a b) ∧
        (∀ a, ((e a).val % 4 = 0 ∨ (e a).val % 4 = 3) ↔ (a.val % 4 = 0 ∨ a.val % 4 = 3)) ∧
        (∀ K, M = 2 * K → ∀ a b,
          ((e a).val + K = (e b).val ∨ (e b).val + K = (e a).val) ↔
            (a.val + K = b.val ∨ b.val + K = a.val)) ∧
        e ⟨1, by omega⟩ = u) := by
  have hu := u.isLt
  let s : ℕ := 4 * (u.val / 4)
  have hs : s < M := by omega
  have hs4 : s % 4 = 0 := by omega
  let es := finShiftEquiv s hs
  let er := finReflEquiv hM
  have hes_cyc : ∀ a b, cycAdj (es a) (es b) ↔ cycAdj a b := cycAdj_finShiftEquiv hs
  have hes_rung : ∀ a, ((es a).val % 4 = 0 ∨ (es a).val % 4 = 3) ↔
      (a.val % 4 = 0 ∨ a.val % 4 = 3) := fun a ↦ by
    rw [mod_four_finShiftEquiv hM4 hs hs4 a]
  have hes_half : ∀ K, M = 2 * K → ∀ a b,
      ((es a).val + K = (es b).val ∨ (es b).val + K = (es a).val) ↔
        (a.val + K = b.val ∨ b.val + K = a.val) := by
    rintro K rfl a b; exact half_shift_finShiftEquiv hs a b
  have her_cyc : ∀ a b, cycAdj (er a) (er b) ↔ cycAdj a b := cycAdj_finReflEquiv hM
  have her_rung : ∀ a, ((er a).val % 4 = 0 ∨ (er a).val % 4 = 3) ↔
      (a.val % 4 = 0 ∨ a.val % 4 = 3) := isRung_finReflEquiv hM hM4
  have her_half : ∀ K, M = 2 * K → ∀ a b,
      ((er a).val + K = (er b).val ∨ (er b).val + K = (er a).val) ↔
        (a.val + K = b.val ∨ b.val + K = a.val) := by
    rintro K rfl a b; exact half_shift_finReflEquiv hM a b
  constructor
  · intro hr
    rcases hr with h0 | h3
    · refine ⟨es, hes_cyc, hes_rung, hes_half, ?_⟩
      ext; simp only [es, val_finShiftEquiv, shiftVal, s]; split_ifs <;> omega
    · refine ⟨er.trans es, fun a b ↦ (hes_cyc _ _).trans (her_cyc a b),
        fun a ↦ (hes_rung _).trans (her_rung a),
        fun K hMK a b ↦ (hes_half K hMK _ _).trans (her_half K hMK a b), ?_⟩
      ext; simp only [Equiv.trans_apply, es, er, val_finShiftEquiv, val_finReflEquiv,
        shiftVal, reflVal, s]
      split_ifs <;> omega
  · intro hnr
    have h12 : u.val % 4 = 1 ∨ u.val % 4 = 2 := by omega
    rcases h12 with h1 | h2
    · refine ⟨es, hes_cyc, hes_rung, hes_half, ?_⟩
      ext; simp only [es, val_finShiftEquiv, shiftVal, s]; split_ifs <;> omega
    · refine ⟨er.trans es, fun a b ↦ (hes_cyc _ _).trans (her_cyc a b),
        fun a ↦ (hes_rung _).trans (her_rung a),
        fun K hMK a b ↦ (hes_half K hMK _ _).trans (her_half K hMK a b), ?_⟩
      ext; simp only [Equiv.trans_apply, es, er, val_finShiftEquiv, val_finReflEquiv,
        shiftVal, reflVal, s]
      split_ifs <;> omega

/-! ### 4. Summation Identities (Range Block Splits and Interval Sums) -/

private theorem sum_range_two_blocks (k : ℕ) (h : ℕ → ℕ) :
    ∑ j ∈ Finset.range (2 * k), h j = ∑ v ∈ Finset.range k, (h v + h (k + v)) := by
  have h2k : 2 * k = k + k := by omega
  rw [h2k, Finset.sum_range_add, Finset.sum_add_distrib]

private theorem sum_range_four_blocks (k : ℕ) (h : ℕ → ℕ) :
    ∑ u ∈ Finset.range (4 * k), h u =
      ∑ v ∈ Finset.range k, (h v + h (k + v) + h (2 * k + v) + h (3 * k + v)) := by
  have h4k : 4 * k = 2 * (2 * k) := by omega
  rw [h4k, sum_range_two_blocks (2 * k) h, sum_range_two_blocks k]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h3 : 2 * k + (k + v) = 3 * k + v := by omega
  rw [h3]
  omega

private theorem sum_range_single_eq (m c val : ℕ) (hc : c < m) :
    (∑ v ∈ Finset.range m, if v = c then val else 0) = val := by
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hc]

private theorem sum_rail_ite_isRungIdx (a b : ℕ) :
    ∀ k : ℕ, (∑ i : Fin (4 * k), if isRungIdx i then a else b) = 2 * k * (a + b)
  | 0 => by simp
  | k + 1 => by
    have heq : 4 * k + 4 = 4 * (k + 1) := by ring
    let e : Fin (4 * k + 4) ≃ Fin (4 * (k + 1)) := finCongr heq
    have hcongr : (∑ i : Fin (4 * k + 4), if isRungIdx i then a else b) =
        ∑ i : Fin (4 * (k + 1)), if isRungIdx i then a else b :=
      Fintype.sum_equiv e (fun i ↦ if isRungIdx i then a else b)
        (fun i ↦ if isRungIdx i then a else b) (fun x ↦ by simp [e, isRungIdx_iff])
    rw [← hcongr, Fin.sum_univ_add]
    have hleft : (∑ i : Fin (4 * k), if isRungIdx (Fin.castAdd 4 i) then a else b) =
        ∑ i : Fin (4 * k), if isRungIdx i then a else b :=
      Finset.sum_congr rfl fun i _ ↦ by simp [isRungIdx_iff]
    have hright : (∑ i : Fin 4, if isRungIdx (Fin.natAdd (4 * k) i) then a else b) =
        2 * (a + b) := by
      rw [Fin.sum_univ_four]
      have h0 : isRungIdx (Fin.natAdd (4 * k) (0 : Fin 4)) := by simp [isRungIdx_iff]
      have h1 : ¬ isRungIdx (Fin.natAdd (4 * k) (1 : Fin 4)) := by simp [isRungIdx_iff]
      have h2 : ¬ isRungIdx (Fin.natAdd (4 * k) (2 : Fin 4)) := by simp [isRungIdx_iff]
      have h3 : isRungIdx (Fin.natAdd (4 * k) (3 : Fin 4)) := by simp [isRungIdx_iff]
      simp only [h0, h1, h2, h3, ↓reduceIte]
      ring
    rw [hleft, sum_rail_ite_isRungIdx a b k, hright]
    ring

private theorem two_mul_sum_Icc_one :
    ∀ m : ℕ, 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, two_mul_sum_Icc_one m]
    ring

private theorem two_mul_sum_Icc_two {m : ℕ} (hm : 1 ≤ m) :
    2 * ∑ k ∈ Finset.Icc 2 m, k = m * (m + 1) - 2 := by
  have hins : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 := two_mul_sum_Icc_one m
  rw [hins, Finset.sum_insert (by simp)] at h1
  omega

private theorem two_mul_sum_Icc_three {m : ℕ} (hm : 2 ≤ m) :
    2 * ∑ k ∈ Finset.Icc 3 m, k = m * (m + 1) - 6 := by
  have hins : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 := two_mul_sum_Icc_two (by omega : 1 ≤ m)
  rw [hins, Finset.sum_insert (by simp)] at h2
  omega

/-! ### 5. Cylinder Network $Q'_n(8,4)$: Automorphisms, Distances, and Wiener Index -/

private def cylinderLiftIso {n : ℕ} (e : Fin (4 * n) ≃ Fin (4 * n))
    (hcyc : ∀ a b, cycAdj (e a) (e b) ↔ cycAdj a b)
    (hrung : ∀ a, ((e a).val % 4 = 0 ∨ (e a).val % 4 = 3) ↔ (a.val % 4 = 0 ∨ a.val % 4 = 3)) :
    cylinderOctQuadGraph n ≃g cylinderOctQuadGraph n where
  toEquiv := Equiv.sumCongr e e
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · exact hcyc i j
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        cylinderOctQuadGraph_adj_inl_inr, e.injective.eq_iff, isRungIdx_iff, hrung i]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        cylinderOctQuadGraph_adj_inr_inl, e.injective.eq_iff, isRungIdx_iff, hrung i]
    · exact hcyc i j

private def cylDist0 (n : ℕ) : OctQuadVertex n → ℕ
  | .inl j => cycDist (4 * n) 0 j.val
  | .inr j => 1 + cycDist (4 * n) 0 j.val

private theorem dist_cylinderOctQuadGraph_inl_zero {n : ℕ} (hn : 1 ≤ n) (u : OctQuadVertex n) :
    (cylinderOctQuadGraph n).dist (.inl ⟨0, by omega⟩) u = cylDist0 n u := by
  refine dist_eq_of_lipschitz_and_descent (cylinderOctQuadGraph n) (.inl ⟨0, by omega⟩)
    (cylDist0 n) (cycDist_self (4 * n) 0) ?_ ?_ u
  · rintro (a | a) (b | b) hab
    · exact cycDist_lipschitz (by omega) hab
    · simp only [cylinderOctQuadGraph_adj_inl_inr] at hab
      rcases hab with ⟨rfl, _⟩
      dsimp [cylDist0]; omega
    · simp only [cylinderOctQuadGraph_adj_inr_inl] at hab
      rcases hab with ⟨rfl, _⟩
      dsimp [cylDist0]; omega
    · have h := cycDist_lipschitz (a := 0) (by omega) hab
      dsimp [cylDist0]; omega
  · rintro (j | j) hne
    · have hj0 : j.val ≠ 0 := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
      obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) j hj0
      exact ⟨.inl w, hcw, by dsimp [cylDist0]; omega⟩
    · by_cases hj0 : j.val = 0
      · refine ⟨.inl j, ?_, ?_⟩
        · rw [cylinderOctQuadGraph_adj_inr_inl, isRungIdx_iff]; exact ⟨rfl, by omega⟩
        · dsimp [cylDist0]; rw [hj0, cycDist_self]
      · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) j hj0
        exact ⟨.inr w, hcw, by dsimp [cylDist0]; omega⟩

private def cylDist1 (n : ℕ) : OctQuadVertex n → ℕ
  | .inl j => cycDist (4 * n) 1 j.val
  | .inr j => if j.val = 1 then 3 else if j.val = 2 then 4 else 1 + cycDist (4 * n) 1 j.val

private theorem dist_cylinderOctQuadGraph_inl_one {n : ℕ} (hn : 1 ≤ n) (u : OctQuadVertex n) :
    (cylinderOctQuadGraph n).dist (.inl ⟨1, by omega⟩) u = cylDist1 n u := by
  refine dist_eq_of_lipschitz_and_descent (cylinderOctQuadGraph n) (.inl ⟨1, by omega⟩)
    (cylDist1 n) (cycDist_self (4 * n) 1) ?_ ?_ u
  · rintro (a | a) (b | b) hab
    · exact cycDist_lipschitz (by omega) hab
    · simp only [cylinderOctQuadGraph_adj_inl_inr, isRungIdx_iff] at hab
      rcases hab with ⟨rfl, hr⟩
      dsimp [cylDist1]; split_ifs <;> omega
    · simp only [cylinderOctQuadGraph_adj_inr_inl, isRungIdx_iff] at hab
      rcases hab with ⟨rfl, hr⟩
      dsimp [cylDist1]; split_ifs <;> omega
    · have ha := a.isLt
      have hb := b.isLt
      dsimp [cylDist1]
      simp only [cylinderOctQuadGraph_adj_inr_inr, pathAdj_iff, isWrapPair_iff] at hab
      unfold cycDist
      split_ifs <;> omega
  · rintro (j | j) hne
    · have hj1 : j.val ≠ 1 := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
      obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) j hj1
      exact ⟨.inl w, hcw, by dsimp [cylDist1]; omega⟩
    · have hj := j.isLt
      by_cases hj0 : j.val = 0
      · refine ⟨.inl j, ⟨rfl, by rw [isRungIdx_iff]; omega⟩, ?_⟩
        dsimp [cylDist1]; rw [hj0]; unfold cycDist; split_ifs <;> omega
      · by_cases hj1 : j.val = 1
        · refine ⟨.inr ⟨0, by omega⟩, Or.inl (Or.inr (by dsimp; omega)), ?_⟩
          dsimp [cylDist1]; rw [hj1]; unfold cycDist; split_ifs <;> omega
        · by_cases hj2 : j.val = 2
          · refine ⟨.inr ⟨1, by omega⟩, Or.inl (Or.inr (by dsimp; omega)), ?_⟩
            dsimp [cylDist1]; split_ifs; omega
          · by_cases hj3 : j.val = 3
            · refine ⟨.inl j, ⟨rfl, by rw [isRungIdx_iff]; omega⟩, ?_⟩
              dsimp [cylDist1]; rw [hj3]; unfold cycDist; split_ifs <;> omega
            · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) j hj1
              have hw12 : w.val ≠ 1 ∧ w.val ≠ 2 := by
                have hw := w.isLt
                simp only [cycAdj] at hcw
                omega
              refine ⟨.inr w, hcw, ?_⟩
              dsimp [cylDist1]; split_ifs <;> omega

private theorem sum_cycDist_zero_four_mul (n : ℕ) :
    (∑ j : Fin (4 * n), cycDist (4 * n) 0 j.val) = 4 * n ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ cycDist (4 * n) 0 j) (4 * n)]
  have h4n : 4 * n = 2 * (2 * n) := by omega
  rw [h4n, sum_range_two_blocks (2 * n)]
  have hpair : ∀ v ∈ Finset.range (2 * n),
      cycDist (2 * (2 * n)) 0 v + cycDist (2 * (2 * n)) 0 (2 * n + v) = 2 * n := by
    intro v hv
    rw [Finset.mem_range] at hv
    unfold cycDist; split_ifs <;> omega
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private theorem sum_cycDist_one_four_mul (n : ℕ) :
    (∑ j : Fin (4 * n), cycDist (4 * n) 1 j.val) = 4 * n ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ cycDist (4 * n) 1 j) (4 * n)]
  have h4n : 4 * n = 2 * (2 * n) := by omega
  rw [h4n, sum_range_two_blocks (2 * n)]
  have hpair : ∀ v ∈ Finset.range (2 * n),
      cycDist (2 * (2 * n)) 1 v + cycDist (2 * (2 * n)) 1 (2 * n + v) = 2 * n := by
    intro v hv
    rw [Finset.mem_range] at hv
    unfold cycDist; split_ifs <;> omega
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- For `1 ≤ n`, every rung vertex of `cylinderOctQuadGraph n` has transmission
`8 * n ^ 2 + 4 * n`. -/
theorem transmission_cylinderOctQuadGraph_of_isRungIdx {n : ℕ} (hn : 1 ≤ n)
    {v : OctQuadVertex n} (hv : isRungVertex v) :
    (cylinderOctQuadGraph n).transmission v = 8 * n ^ 2 + 4 * n := by
  have hbase : (cylinderOctQuadGraph n).transmission (.inl ⟨0, by omega⟩) = 8 * n ^ 2 + 4 * n := by
    rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
    simp_rw [dist_cylinderOctQuadGraph_inl_zero hn, cylDist0]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, sum_cycDist_zero_four_mul n]
    ring
  rcases v with i | i
  · obtain ⟨e, hcyc, hrung, _, he0⟩ :=
      (exists_shift_or_refl (by omega : 4 ≤ 4 * n) (by omega) i).1 hv
    let iso : cylinderOctQuadGraph n ≃g cylinderOctQuadGraph n := cylinderLiftIso e hcyc hrung
    have hiso := iso.transmission_eq (.inl ⟨0, by omega⟩)
    have happly : iso (.inl ⟨0, by omega⟩) = .inl i := congrArg Sum.inl he0
    rw [← happly, hiso, hbase]
  · obtain ⟨e, hcyc, hrung, _, he0⟩ :=
      (exists_shift_or_refl (by omega : 4 ≤ 4 * n) (by omega) i).1 hv
    let iso : cylinderOctQuadGraph n ≃g cylinderOctQuadGraph n :=
      (cylinderRailSwapIso n).comp (cylinderLiftIso e hcyc hrung)
    have hiso := iso.transmission_eq (.inl ⟨0, by omega⟩)
    have happly : iso (.inl ⟨0, by omega⟩) = .inr i := congrArg Sum.inr he0
    rw [← happly, hiso, hbase]

/-- For `1 ≤ n`, every non-rung vertex of `cylinderOctQuadGraph n` has transmission
`8 * n ^ 2 + 4 * n + 4`. -/
theorem transmission_cylinderOctQuadGraph_of_not_isRungIdx {n : ℕ} (hn : 1 ≤ n)
    {v : OctQuadVertex n} (hv : ¬ isRungVertex v) :
    (cylinderOctQuadGraph n).transmission v = 8 * n ^ 2 + 4 * n + 4 := by
  have hbase :
      (cylinderOctQuadGraph n).transmission (.inl ⟨1, by omega⟩) = 8 * n ^ 2 + 4 * n + 4 := by
    rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
    simp_rw [dist_cylinderOctQuadGraph_inl_one hn, cylDist1]
    have hsplit : ∀ j : Fin (4 * n),
        (if j.val = 1 then 3 else if j.val = 2 then 4 else 1 + cycDist (4 * n) 1 j.val) =
          (1 + cycDist (4 * n) 1 j.val) + (if j.val = 1 then 2 else 0) +
            (if j.val = 2 then 2 else 0) := by
      intro j
      have hj := j.isLt
      unfold cycDist; split_ifs <;> omega
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_cycDist_one_four_mul n,
      Fin.sum_univ_eq_sum_range (fun v ↦ if v = 1 then 2 else 0) (4 * n),
      Fin.sum_univ_eq_sum_range (fun v ↦ if v = 2 then 2 else 0) (4 * n),
      sum_range_single_eq (4 * n) 1 2 (by omega),
      sum_range_single_eq (4 * n) 2 2 (by omega)]
    ring
  rcases v with i | i
  · obtain ⟨e, hcyc, hrung, _, he1⟩ :=
      (exists_shift_or_refl (by omega : 4 ≤ 4 * n) (by omega) i).2 hv
    let iso : cylinderOctQuadGraph n ≃g cylinderOctQuadGraph n := cylinderLiftIso e hcyc hrung
    have hiso := iso.transmission_eq (.inl ⟨1, by omega⟩)
    have happly : iso (.inl ⟨1, by omega⟩) = .inl i := congrArg Sum.inl he1
    rw [← happly, hiso, hbase]
  · obtain ⟨e, hcyc, hrung, _, he1⟩ :=
      (exists_shift_or_refl (by omega : 4 ≤ 4 * n) (by omega) i).2 hv
    let iso : cylinderOctQuadGraph n ≃g cylinderOctQuadGraph n :=
      (cylinderRailSwapIso n).comp (cylinderLiftIso e hcyc hrung)
    have hiso := iso.transmission_eq (.inl ⟨1, by omega⟩)
    have happly : iso (.inl ⟨1, by omega⟩) = .inr i := congrArg Sum.inr he1
    rw [← happly, hiso, hbase]

/-- Closed-form evaluation of the degree-`2` interval-sum expression $\omega_1$ for
`cylinderOctQuadGraph n` (`1 ≤ n`). -/
theorem cylinderOmega1_eq {n : ℕ} (hn : 1 ≤ n) :
    4 * n * ((∑ k ∈ Finset.Icc 1 (2 * n - 1), k + ∑ k ∈ Finset.Icc 1 (2 * n), k +
      ∑ k ∈ Finset.Icc 2 (2 * n), k + ∑ k ∈ Finset.Icc 3 (2 * n + 1), k) + 3 + 4) =
      4 * n * (8 * n ^ 2 + 4 * n + 4) := by
  congr 1
  have h1 := two_mul_sum_Icc_one (2 * n - 1)
  have h2 := two_mul_sum_Icc_one (2 * n)
  have h3 := two_mul_sum_Icc_two (by omega : 1 ≤ 2 * n)
  have h4 := two_mul_sum_Icc_three (by omega : 2 ≤ 2 * n + 1)
  have hring : (2 * n - 1) * (2 * n - 1 + 1) + 2 * n * (2 * n + 1) +
      (2 * n * (2 * n + 1) - 2) + ((2 * n + 1) * (2 * n + 1 + 1) - 6) + 14 =
      2 * (8 * n ^ 2 + 4 * n + 4) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hs1 : 2 * (m + 1) * (2 * (m + 1) + 1) - 2 = 4 * m ^ 2 + 10 * m + 4 := by
      have : 2 * (m + 1) * (2 * (m + 1) + 1) = 4 * m ^ 2 + 10 * m + 6 := by ring
      omega
    have hs2 : (2 * (m + 1) + 1) * (2 * (m + 1) + 1 + 1) - 6 = 4 * m ^ 2 + 14 * m + 6 := by
      have : (2 * (m + 1) + 1) * (2 * (m + 1) + 1 + 1) = 4 * m ^ 2 + 14 * m + 12 := by ring
      omega
    rw [hsub, hs1, hs2]
    ring
  omega

/-- Closed-form evaluation of the degree-`3` interval-sum expression $\omega_2$ for
`cylinderOctQuadGraph n` (`1 ≤ n`). -/
theorem cylinderOmega2_eq {n : ℕ} (hn : 1 ≤ n) :
    4 * n * (1 + (∑ k ∈ Finset.Icc 1 (2 * n - 1), k + ∑ k ∈ Finset.Icc 1 (2 * n), k +
      ∑ k ∈ Finset.Icc 2 (2 * n), k + ∑ k ∈ Finset.Icc 2 (2 * n + 1), k)) =
      4 * n * (8 * n ^ 2 + 4 * n) := by
  congr 1
  have h1 := two_mul_sum_Icc_one (2 * n - 1)
  have h2 := two_mul_sum_Icc_one (2 * n)
  have h3 := two_mul_sum_Icc_two (by omega : 1 ≤ 2 * n)
  have h4 := two_mul_sum_Icc_two (by omega : 1 ≤ 2 * n + 1)
  have hring : 2 + (2 * n - 1) * (2 * n - 1 + 1) + 2 * n * (2 * n + 1) +
      (2 * n * (2 * n + 1) - 2) + ((2 * n + 1) * (2 * n + 1 + 1) - 2) =
      2 * (8 * n ^ 2 + 4 * n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hs1 : 2 * (m + 1) * (2 * (m + 1) + 1) - 2 = 4 * m ^ 2 + 10 * m + 4 := by
      have : 2 * (m + 1) * (2 * (m + 1) + 1) = 4 * m ^ 2 + 10 * m + 6 := by ring
      omega
    have hs2 : (2 * (m + 1) + 1) * (2 * (m + 1) + 1 + 1) - 2 = 4 * m ^ 2 + 14 * m + 10 := by
      have : (2 * (m + 1) + 1) * (2 * (m + 1) + 1 + 1) = 4 * m ^ 2 + 14 * m + 12 := by ring
      omega
    rw [hsub, hs1, hs2]
    ring
  omega

/-- Total transmission over all degree-`2` vertices of `cylinderOctQuadGraph n` for `1 ≤ n`. -/
theorem sum_transmission_cylinderOctQuadGraph_degree_two {n : ℕ} (hn : 1 ≤ n) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ (cylinderOctQuadGraph n).degree v = 2),
      (cylinderOctQuadGraph n).transmission v) = 4 * n * (8 * n ^ 2 + 4 * n + 4) := by
  rw [Finset.sum_filter]
  have hcongr : ∀ v : OctQuadVertex n,
      (if (cylinderOctQuadGraph n).degree v = 2 then
        (cylinderOctQuadGraph n).transmission v else 0) =
      if isRungVertex v then 0 else 8 * n ^ 2 + 4 * n + 4 := by
    intro v
    by_cases hv : isRungVertex v
    · have hdeg : (cylinderOctQuadGraph n).degree v ≠ 2 :=
        fun h2 ↦ ((degree_cylinderOctQuadGraph_eq_two_iff hn v).mp h2) hv
      simp [hv, hdeg]
    · have hdeg : (cylinderOctQuadGraph n).degree v = 2 :=
        (degree_cylinderOctQuadGraph_eq_two_iff hn v).mpr hv
      simp [hv, hdeg, transmission_cylinderOctQuadGraph_of_not_isRungIdx hn hv]
  simp_rw [hcongr]
  rw [Fintype.sum_sum_type]
  simp_rw [isRungVertex_inl, isRungVertex_inr, sum_rail_ite_isRungIdx 0 (8 * n ^ 2 + 4 * n + 4) n]
  ring

/-- Total transmission over all degree-`3` vertices of `cylinderOctQuadGraph n` for `1 ≤ n`. -/
theorem sum_transmission_cylinderOctQuadGraph_degree_three {n : ℕ} (hn : 1 ≤ n) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ (cylinderOctQuadGraph n).degree v = 3),
      (cylinderOctQuadGraph n).transmission v) = 4 * n * (8 * n ^ 2 + 4 * n) := by
  rw [Finset.sum_filter]
  have hcongr : ∀ v : OctQuadVertex n,
      (if (cylinderOctQuadGraph n).degree v = 3 then
        (cylinderOctQuadGraph n).transmission v else 0) =
      if isRungVertex v then 8 * n ^ 2 + 4 * n else 0 := by
    intro v
    by_cases hv : isRungVertex v
    · have hdeg : (cylinderOctQuadGraph n).degree v = 3 :=
        (degree_cylinderOctQuadGraph_eq_three_iff hn v).mpr hv
      simp [hv, hdeg, transmission_cylinderOctQuadGraph_of_isRungIdx hn hv]
    · have hdeg : (cylinderOctQuadGraph n).degree v ≠ 3 :=
        fun h3 ↦ hv ((degree_cylinderOctQuadGraph_eq_three_iff hn v).mp h3)
      simp [hv, hdeg]
  simp_rw [hcongr]
  rw [Fintype.sum_sum_type]
  simp_rw [isRungVertex_inl, isRungVertex_inr, sum_rail_ite_isRungIdx (8 * n ^ 2 + 4 * n) 0 n]
  ring

/-- The Wiener index of the cylinder octagonal-quadrilateral network `cylinderOctQuadGraph n` is
`32 * n ^ 3 + 16 * n ^ 2 + 8 * n` for every `1 ≤ n`. -/
theorem wienerIndex_cylinderOctQuadGraph {n : ℕ} (hn : 1 ≤ n) :
    (cylinderOctQuadGraph n).wienerIndex = 32 * n ^ 3 + 16 * n ^ 2 + 8 * n := by
  have h2 := (cylinderOctQuadGraph n).two_mul_wienerIndex
  have hterm : ∀ v : OctQuadVertex n,
      (cylinderOctQuadGraph n).transmission v =
        if isRungVertex v then 8 * n ^ 2 + 4 * n else 8 * n ^ 2 + 4 * n + 4 := by
    intro v
    by_cases hv : isRungVertex v
    · simp [hv, transmission_cylinderOctQuadGraph_of_isRungIdx hn hv]
    · simp [hv, transmission_cylinderOctQuadGraph_of_not_isRungIdx hn hv]
  simp_rw [hterm] at h2
  rw [Fintype.sum_sum_type] at h2
  simp_rw [isRungVertex_inl, isRungVertex_inr,
    sum_rail_ite_isRungIdx (8 * n ^ 2 + 4 * n) (8 * n ^ 2 + 4 * n + 4) n] at h2
  have hring : 2 * n * (8 * n ^ 2 + 4 * n + (8 * n ^ 2 + 4 * n + 4)) +
      2 * n * (8 * n ^ 2 + 4 * n + (8 * n ^ 2 + 4 * n + 4)) =
      2 * (32 * n ^ 3 + 16 * n ^ 2 + 8 * n) := by ring
  omega

/-- For every `1 ≤ n`, the Wiener index of `cylinderOctQuadGraph n` is strictly larger than the
expression `32 * n ^ 3 + 16 * n ^ 2 - 8 * n` with a negative linear term. -/
theorem wienerIndex_cylinderOctQuadGraph_ne_sub_eight_mul {n : ℕ} (hn : 1 ≤ n) :
    (cylinderOctQuadGraph n).wienerIndex ≠ 32 * n ^ 3 + 16 * n ^ 2 - 8 * n := by
  rw [wienerIndex_cylinderOctQuadGraph hn]
  have hpos : 8 * n ≤ 32 * n ^ 3 + 16 * n ^ 2 := by nlinarith
  omega

/-- Concrete `n = 1` evaluation and discrepancy witness for `cylinderOctQuadGraph 1`: the graph is
connected and has Wiener index `56`, whereas `32 * 1 ^ 3 + 16 * 1 ^ 2 - 8 * 1 = 40`. -/
theorem wienerIndex_cylinderOctQuadGraph_one_counterexample :
    (cylinderOctQuadGraph 1).Connected ∧
      (cylinderOctQuadGraph 1).wienerIndex = 56 ∧
      32 * 1 ^ 3 + 16 * 1 ^ 2 - 8 * 1 = 40 ∧
      (cylinderOctQuadGraph 1).wienerIndex ≠ 32 * 1 ^ 3 + 16 * 1 ^ 2 - 8 * 1 := by
  have hconn := connected_cylinderOctQuadGraph (by decide : 1 ≤ 1)
  have hw : (cylinderOctQuadGraph 1).wienerIndex = 56 := by
    simpa using wienerIndex_cylinderOctQuadGraph (by decide : 1 ≤ 1)
  exact ⟨hconn, hw, by decide, by rw [hw]; decide⟩

/-- Concrete `n = 2` evaluation and discrepancy witness for `cylinderOctQuadGraph 2`: the graph is
connected and has Wiener index `336`, whereas `32 * 2 ^ 3 + 16 * 2 ^ 2 - 8 * 2 = 304`. -/
theorem wienerIndex_cylinderOctQuadGraph_two_counterexample :
    (cylinderOctQuadGraph 2).Connected ∧
      (cylinderOctQuadGraph 2).wienerIndex = 336 ∧
      32 * 2 ^ 3 + 16 * 2 ^ 2 - 8 * 2 = 304 ∧
      (cylinderOctQuadGraph 2).wienerIndex ≠ 32 * 2 ^ 3 + 16 * 2 ^ 2 - 8 * 2 := by
  have hconn := connected_cylinderOctQuadGraph (by decide : 1 ≤ 2)
  have hw : (cylinderOctQuadGraph 2).wienerIndex = 336 := by
    simpa using wienerIndex_cylinderOctQuadGraph (by decide : 1 ≤ 2)
  exact ⟨hconn, hw, by decide, by rw [hw]; decide⟩

/-! ### 6. Möbius Network $Q_n(8,4)$: Hamiltonian $8n$-Cycle Model, Distances, and Wiener Index -/

private def chordAdj {n : ℕ} (u v : Fin (8 * n)) : Prop :=
  (u.val % 4 = 0 ∨ u.val % 4 = 3) ∧ (u.val + 4 * n = v.val ∨ v.val + 4 * n = u.val)

private theorem chordAdj_symm {n : ℕ} {u v : Fin (8 * n)} (h : chordAdj u v) : chordAdj v u := by
  rcases h with ⟨hr, h1 | h2⟩
  · exact ⟨by omega, Or.inr h1⟩
  · exact ⟨by omega, Or.inl h2⟩

private theorem chordAdj_irrefl {n : ℕ} (u : Fin (8 * n)) : ¬ chordAdj u u := by
  have hu := u.isLt
  simp only [chordAdj]
  omega

private def mobiusFinGraph (n : ℕ) : SimpleGraph (Fin (8 * n)) where
  Adj u v := cycAdj u v ∨ chordAdj u v
  symm := ⟨fun _ _ h ↦ h.imp cycAdj_symm chordAdj_symm⟩
  loopless := ⟨fun u h ↦ by
    have hu := u.isLt
    exact h.elim (cycAdj_irrefl (by omega) u) (chordAdj_irrefl u)⟩

private def octQuadToFin8Equiv (n : ℕ) : OctQuadVertex n ≃ Fin (8 * n) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨4 * n + i.val, by omega⟩
  invFun u := if h : u.val < 4 * n then .inl ⟨u.val, h⟩ else .inr ⟨u.val - 4 * n, by omega⟩
  left_inv := by
    rintro (i | i)
    · simp [i.isLt]
    · have hi : ¬ 4 * n + i.val < 4 * n := by omega
      simp [hi]
  right_inv u := by
    have hu := u.isLt
    dsimp
    split_ifs
    · ext; dsimp
    · ext; dsimp; omega

private def mobiusFinIso (n : ℕ) : mobiusOctQuadGraph n ≃g mobiusFinGraph n where
  toEquiv := octQuadToFin8Equiv n
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · have hi := i.isLt
      have hj := j.isLt
      simp only [octQuadToFin8Equiv, Equiv.coe_fn_mk, mobiusFinGraph, cycAdj, chordAdj,
        mobiusOctQuadGraph_adj_inl_inl, pathAdj_iff]
      omega
    · have hi := i.isLt
      have hj := j.isLt
      simp only [octQuadToFin8Equiv, Equiv.coe_fn_mk, mobiusFinGraph, cycAdj, chordAdj,
        mobiusOctQuadGraph_adj_inl_inr, isRungIdx_iff, isWrapPair_iff, Fin.ext_iff]
      omega
    · have hi := i.isLt
      have hj := j.isLt
      simp only [octQuadToFin8Equiv, Equiv.coe_fn_mk, mobiusFinGraph, cycAdj, chordAdj,
        mobiusOctQuadGraph_adj_inr_inl, isRungIdx_iff, isWrapPair_iff, Fin.ext_iff]
      omega
    · have hi := i.isLt
      have hj := j.isLt
      simp only [octQuadToFin8Equiv, Equiv.coe_fn_mk, mobiusFinGraph, cycAdj, chordAdj,
        mobiusOctQuadGraph_adj_inr_inr, pathAdj_iff]
      omega

private def mobiusFinLiftIso {n : ℕ} (e : Fin (8 * n) ≃ Fin (8 * n))
    (hcyc : ∀ a b, cycAdj (e a) (e b) ↔ cycAdj a b)
    (hrung : ∀ a, ((e a).val % 4 = 0 ∨ (e a).val % 4 = 3) ↔ (a.val % 4 = 0 ∨ a.val % 4 = 3))
    (hhalf : ∀ a b, ((e a).val + 4 * n = (e b).val ∨ (e b).val + 4 * n = (e a).val) ↔
      (a.val + 4 * n = b.val ∨ b.val + 4 * n = a.val)) :
    mobiusFinGraph n ≃g mobiusFinGraph n where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (cycAdj (e a) (e b) ∨ chordAdj (e a) (e b)) ↔ (cycAdj a b ∨ chordAdj a b)
    simp only [chordAdj, hcyc a b, hrung a, hhalf a b]

private def mobiusDist0 (n : ℕ) (u : Fin (8 * n)) : ℕ :=
  min (cycDist (8 * n) 0 u.val) (1 + cycDist (8 * n) (4 * n) u.val)

private theorem dist_mobiusFinGraph_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin (8 * n)) :
    (mobiusFinGraph n).dist ⟨0, by omega⟩ u = mobiusDist0 n u := by
  have h0 : mobiusDist0 n ⟨0, by omega⟩ = 0 := by
    simp [mobiusDist0, cycDist_self]
  refine dist_eq_of_lipschitz_and_descent (mobiusFinGraph n) ⟨0, by omega⟩ (mobiusDist0 n) h0
    ?_ ?_ u
  · intro a b hab
    rcases hab with hcyc | ⟨_, hshift⟩
    · have h1 := cycDist_lipschitz (a := 0) (by omega) hcyc
      have h2 := cycDist_lipschitz (a := 4 * n) (by omega) hcyc
      dsimp [mobiusDist0]; omega
    · obtain ⟨hs1, hs2⟩ :=
        cycDist_shift_four_mul (n := n) (a := 0) (by omega) a.isLt b.isLt hshift
      simp only [add_zero] at hs1 hs2
      dsimp [mobiusDist0]
      rw [hs1, hs2]; omega
  · intro x hx0
    have hxval0 : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
    by_cases hcase : cycDist (8 * n) 0 x.val ≤ 1 + cycDist (8 * n) (4 * n) x.val
    · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) x hxval0
      refine ⟨w, Or.inl hcw, ?_⟩
      dsimp [mobiusDist0]; omega
    · by_cases hx4n : x.val = 4 * n
      · refine ⟨⟨0, by omega⟩, Or.inr ⟨by omega, Or.inr (by dsimp; omega)⟩, ?_⟩
        rw [h0]
        dsimp [mobiusDist0]
        rw [hx4n, cycDist_self]
        unfold cycDist; split_ifs <;> omega
      · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) x hx4n
        refine ⟨w, Or.inl hcw, ?_⟩
        dsimp [mobiusDist0]; omega

private def mobiusDist1 (n : ℕ) (u : Fin (8 * n)) : ℕ :=
  min (cycDist (8 * n) 1 u.val)
    (min (2 + cycDist (8 * n) (4 * n) u.val) (3 + cycDist (8 * n) (4 * n + 3) u.val))

private theorem dist_mobiusFinGraph_one {n : ℕ} (hn : 1 ≤ n) (u : Fin (8 * n)) :
    (mobiusFinGraph n).dist ⟨1, by omega⟩ u = mobiusDist1 n u := by
  have h1 : mobiusDist1 n ⟨1, by omega⟩ = 0 := by
    simp [mobiusDist1, cycDist_self]
  refine dist_eq_of_lipschitz_and_descent (mobiusFinGraph n) ⟨1, by omega⟩ (mobiusDist1 n) h1
    ?_ ?_ u
  · intro a b hab
    rcases hab with hcyc | ⟨hr, hshift⟩
    · have hc1 := cycDist_lipschitz (a := 1) (by omega) hcyc
      have hc2 := cycDist_lipschitz (a := 4 * n) (by omega) hcyc
      have hc3 := cycDist_lipschitz (a := 4 * n + 3) (by omega) hcyc
      dsimp [mobiusDist1]; omega
    · have ha := a.isLt
      obtain ⟨_, hs0⟩ := cycDist_shift_four_mul (n := n) (a := 0) (by omega) ha b.isLt hshift
      obtain ⟨hs1, _⟩ := cycDist_shift_four_mul (n := n) (a := 1) (by omega) ha b.isLt hshift
      obtain ⟨_, hs3⟩ := cycDist_shift_four_mul (n := n) (a := 3) (by omega) ha b.isLt hshift
      simp only [add_zero] at hs0
      have hne1 : a.val ≠ 4 * n + 1 := by omega
      have hne2 : a.val ≠ 4 * n + 2 := by omega
      have hchord : min (2 + cycDist (8 * n) (4 * n) a.val)
          (3 + cycDist (8 * n) (4 * n + 3) a.val) ≤
          cycDist (8 * n) (4 * n + 1) a.val + 1 := by
        unfold cycDist; split_ifs <;> omega
      have htri0 : cycDist (8 * n) 1 a.val ≤ 1 + cycDist (8 * n) 0 a.val := by
        unfold cycDist; split_ifs <;> omega
      have htri3 : cycDist (8 * n) 1 a.val ≤ 2 + cycDist (8 * n) 3 a.val := by
        unfold cycDist; split_ifs <;> omega
      dsimp [mobiusDist1]
      rw [hs1, hs0, hs3]
      omega
  · intro x hx1
    have hxval1 : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
    by_cases hc1 : mobiusDist1 n x = cycDist (8 * n) 1 x.val
    · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) x hxval1
      refine ⟨w, Or.inl hcw, ?_⟩
      have hle : mobiusDist1 n w ≤ cycDist (8 * n) 1 w.val := by dsimp [mobiusDist1]; omega
      omega
    · by_cases hc2 : mobiusDist1 n x = 2 + cycDist (8 * n) (4 * n) x.val
      · by_cases hx4n : x.val = 4 * n
        · refine ⟨⟨0, by omega⟩, Or.inr ⟨by omega, Or.inr (by dsimp; omega)⟩, ?_⟩
          have hw0 : mobiusDist1 n ⟨0, by omega⟩ ≤ 1 := by
            have hle : mobiusDist1 n ⟨0, by omega⟩ ≤ cycDist (8 * n) 1 0 := by
              dsimp [mobiusDist1]; omega
            have hc10 : cycDist (8 * n) 1 0 = 1 := by unfold cycDist; split_ifs <;> omega
            omega
          rw [hc2, hx4n, cycDist_self]
          omega
        · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) x hx4n
          refine ⟨w, Or.inl hcw, ?_⟩
          have hle : mobiusDist1 n w ≤ 2 + cycDist (8 * n) (4 * n) w.val := by
            dsimp [mobiusDist1]; omega
          omega
      · have hc3 : mobiusDist1 n x = 3 + cycDist (8 * n) (4 * n + 3) x.val := by
          dsimp [mobiusDist1] at hc1 hc2 ⊢; omega
        by_cases hx4n3 : x.val = 4 * n + 3
        · refine ⟨⟨3, by omega⟩, Or.inr ⟨by omega, Or.inr (by dsimp; omega)⟩, ?_⟩
          have hw3 : mobiusDist1 n ⟨3, by omega⟩ ≤ 2 := by
            have hle : mobiusDist1 n ⟨3, by omega⟩ ≤ cycDist (8 * n) 1 3 := by
              dsimp [mobiusDist1]; omega
            have hc13 : cycDist (8 * n) 1 3 = 2 := by unfold cycDist; split_ifs <;> omega
            omega
          rw [hc3, hx4n3, cycDist_self]
          omega
        · obtain ⟨w, hcw, hdw⟩ := cycDist_descent (by omega) (by omega) x hx4n3
          refine ⟨w, Or.inl hcw, ?_⟩
          have hle : mobiusDist1 n w ≤ 3 + cycDist (8 * n) (4 * n + 3) w.val := by
            dsimp [mobiusDist1]; omega
          omega

private theorem sum_mobiusDist0 {n : ℕ} (hn : 1 ≤ n) :
    (∑ u : Fin (8 * n), mobiusDist0 n u) = 8 * n ^ 2 + 4 * n - 1 := by
  let f : ℕ → ℕ := fun u ↦ min (cycDist (8 * n) 0 u) (1 + cycDist (8 * n) (4 * n) u)
  change (∑ u : Fin (8 * n), f u.val) = 8 * n ^ 2 + 4 * n - 1
  rw [Fin.sum_univ_eq_sum_range f (8 * n)]
  have h8n : 8 * n = 4 * (2 * n) := by omega
  rw [h8n, sum_range_four_blocks (2 * n) f]
  have hquad : ∀ v ∈ Finset.range (2 * n),
      f v + f (2 * n + v) + f (2 * (2 * n) + v) + f (3 * (2 * n) + v) =
        if v = 0 then 4 * n + 1 else 4 * n + 2 := by
    intro v hv
    rw [Finset.mem_range] at hv
    have q1 : f v = v := by dsimp [f]; unfold cycDist; split_ifs <;> omega
    have q2 : f (2 * n + v) = if v = 0 then 2 * n else 1 + 2 * n - v := by
      dsimp [f]; unfold cycDist; split_ifs <;> omega
    have q3 : f (2 * (2 * n) + v) = 1 + v := by dsimp [f]; unfold cycDist; split_ifs <;> omega
    have q4 : f (3 * (2 * n) + v) = 2 * n - v := by dsimp [f]; unfold cycDist; split_ifs <;> omega
    rw [q1, q2, q3, q4]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hquad]
  have hsplit : ∀ v : ℕ,
      (if v = 0 then 4 * n + 1 else 4 * n + 2) + (if v = 0 then 1 else 0) = 4 * n + 2 := by
    intro v; split_ifs <;> omega
  have hsum_add :
      (∑ v ∈ Finset.range (2 * n), if v = 0 then 4 * n + 1 else 4 * n + 2) +
        (∑ v ∈ Finset.range (2 * n), if v = 0 then 1 else 0) =
        ∑ _v ∈ Finset.range (2 * n), (4 * n + 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hsplit v
  rw [sum_range_single_eq (2 * n) 0 1 (by omega), Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hsum_add
  have hring : 2 * n * (4 * n + 2) = 8 * n ^ 2 + 4 * n := by ring
  omega

private theorem sum_mobiusDist1 {n : ℕ} (hn : 2 ≤ n) :
    (∑ u : Fin (8 * n), mobiusDist1 n u) = 8 * n ^ 2 + 4 * n + 3 := by
  let f : ℕ → ℕ := fun u ↦
    min (cycDist (8 * n) 1 u)
      (min (2 + cycDist (8 * n) (4 * n) u) (3 + cycDist (8 * n) (4 * n + 3) u))
  change (∑ u : Fin (8 * n), f u.val) = 8 * n ^ 2 + 4 * n + 3
  rw [Fin.sum_univ_eq_sum_range f (8 * n)]
  have h8n : 8 * n = 4 * (2 * n) := by omega
  rw [h8n, sum_range_four_blocks (2 * n) f]
  have hquad : ∀ v ∈ Finset.range (2 * n),
      f v + f (2 * n + v) + f (2 * (2 * n) + v) + f (3 * (2 * n) + v) =
        (4 * n + 2) + (if v = 1 then 1 else 0) + (if v = 2 then 2 else 0) := by
    intro v hv
    rw [Finset.mem_range] at hv
    have q1 : f v = if v = 0 then 1 else v - 1 := by
      dsimp [f]; unfold cycDist; split_ifs <;> omega
    have q2 : f (2 * n + v) =
        if v = 0 then 2 * n - 1 else if v ≤ 2 then 2 * n else 2 * n + 2 - v := by
      dsimp [f]; unfold cycDist; split_ifs <;> omega
    have q3 : f (2 * (2 * n) + v) =
        if v = 0 then 2 else if v = 1 then 3 else if v = 2 then 4 else v := by
      dsimp [f]; unfold cycDist; split_ifs <;> omega
    have q4 : f (3 * (2 * n) + v) = if v ≤ 1 then 2 * n else 2 * n + 1 - v := by
      dsimp [f]; unfold cycDist; split_ifs <;> omega
    rw [q1, q2, q3, q4]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hquad, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul,
    sum_range_single_eq (2 * n) 1 1 (by omega),
    sum_range_single_eq (2 * n) 2 2 (by omega)]
  ring

private theorem isRung_octQuadToFin8Equiv {n : ℕ} (v : OctQuadVertex n) :
    ((octQuadToFin8Equiv n v).val % 4 = 0 ∨ (octQuadToFin8Equiv n v).val % 4 = 3) ↔
      isRungVertex v := by
  rcases v with i | i
  · simp [octQuadToFin8Equiv, isRungIdx_iff]
  · simp only [octQuadToFin8Equiv, Equiv.coe_fn_mk, isRungVertex_inr, isRungIdx_iff]
    omega

/-- For `1 ≤ n`, every rung vertex of `mobiusOctQuadGraph n` has transmission
`8 * n ^ 2 + 4 * n - 1`. -/
theorem transmission_mobiusOctQuadGraph_of_isRungIdx {n : ℕ} (hn : 1 ≤ n)
    {v : OctQuadVertex n} (hv : isRungVertex v) :
    (mobiusOctQuadGraph n).transmission v = 8 * n ^ 2 + 4 * n - 1 := by
  have h0 : (mobiusFinGraph n).transmission ⟨0, by omega⟩ = 8 * n ^ 2 + 4 * n - 1 := by
    rw [SimpleGraph.transmission_def]
    simp_rw [dist_mobiusFinGraph_zero hn]
    exact sum_mobiusDist0 hn
  let u := octQuadToFin8Equiv n v
  have hu : u.val % 4 = 0 ∨ u.val % 4 = 3 := (isRung_octQuadToFin8Equiv v).mpr hv
  obtain ⟨e, hcyc, hrung, hhalf, he0⟩ :=
    (exists_shift_or_refl (by omega : 4 ≤ 8 * n) (by omega) u).1 hu
  let iso : mobiusFinGraph n ≃g mobiusFinGraph n :=
    mobiusFinLiftIso e hcyc hrung (hhalf (4 * n) (by omega))
  have htr1 := (mobiusFinIso n).transmission_eq v
  have htr2 := iso.transmission_eq ⟨0, by omega⟩
  change (mobiusFinGraph n).transmission u = (mobiusOctQuadGraph n).transmission v at htr1
  have happly : iso ⟨0, by omega⟩ = u := he0
  rw [← htr1, ← happly, htr2, h0]

/-- For `2 ≤ n`, every non-rung vertex of `mobiusOctQuadGraph n` has transmission
`8 * n ^ 2 + 4 * n + 3`. -/
theorem transmission_mobiusOctQuadGraph_of_not_isRungIdx {n : ℕ} (hn : 2 ≤ n)
    {v : OctQuadVertex n} (hv : ¬ isRungVertex v) :
    (mobiusOctQuadGraph n).transmission v = 8 * n ^ 2 + 4 * n + 3 := by
  have hn1 : 1 ≤ n := by omega
  have h1 : (mobiusFinGraph n).transmission ⟨1, by omega⟩ = 8 * n ^ 2 + 4 * n + 3 := by
    rw [SimpleGraph.transmission_def]
    simp_rw [dist_mobiusFinGraph_one hn1]
    exact sum_mobiusDist1 hn
  let u := octQuadToFin8Equiv n v
  have hu : ¬ (u.val % 4 = 0 ∨ u.val % 4 = 3) :=
    fun h ↦ hv ((isRung_octQuadToFin8Equiv v).mp h)
  obtain ⟨e, hcyc, hrung, hhalf, he1⟩ :=
    (exists_shift_or_refl (by omega : 4 ≤ 8 * n) (by omega) u).2 hu
  let iso : mobiusFinGraph n ≃g mobiusFinGraph n :=
    mobiusFinLiftIso e hcyc hrung (hhalf (4 * n) (by omega))
  have htr1 := (mobiusFinIso n).transmission_eq v
  have htr2 := iso.transmission_eq ⟨1, by omega⟩
  change (mobiusFinGraph n).transmission u = (mobiusOctQuadGraph n).transmission v at htr1
  have happly : iso ⟨1, by omega⟩ = u := he1
  rw [← htr1, ← happly, htr2, h1]

/-- At the boundary value `n = 1`, every non-rung vertex of `mobiusOctQuadGraph 1` has transmission
`14` (one less than `8 * 1 ^ 2 + 4 * 1 + 3 = 15`). -/
theorem transmission_mobiusOctQuadGraph_one_of_not_isRungIdx
    {v : OctQuadVertex 1} (hv : ¬ isRungVertex v) :
    (mobiusOctQuadGraph 1).transmission v = 14 := by
  have h1 : (mobiusFinGraph 1).transmission ⟨1, by decide⟩ = 14 := by
    rw [SimpleGraph.transmission_def]
    simp_rw [dist_mobiusFinGraph_one (by decide : 1 ≤ 1)]
    decide
  let u := octQuadToFin8Equiv 1 v
  have hu : ¬ (u.val % 4 = 0 ∨ u.val % 4 = 3) :=
    fun h ↦ hv ((isRung_octQuadToFin8Equiv v).mp h)
  obtain ⟨e, hcyc, hrung, hhalf, he1⟩ :=
    (exists_shift_or_refl (by decide : 4 ≤ 8 * 1) (by decide) u).2 hu
  let iso : mobiusFinGraph 1 ≃g mobiusFinGraph 1 :=
    mobiusFinLiftIso e hcyc hrung (hhalf (4 * 1) rfl)
  have htr1 := (mobiusFinIso 1).transmission_eq v
  have htr2 := iso.transmission_eq ⟨1, by decide⟩
  change (mobiusFinGraph 1).transmission u = (mobiusOctQuadGraph 1).transmission v at htr1
  have happly : iso ⟨1, by decide⟩ = u := he1
  rw [← htr1, ← happly, htr2, h1]

/-- Closed-form evaluation of the degree-`2` interval-sum expression $\omega_1$ for
`mobiusOctQuadGraph n` (`2 ≤ n`). -/
theorem mobiusOmega1_eq {n : ℕ} (hn : 2 ≤ n) :
    4 * n * ((∑ k ∈ Finset.Icc 1 (2 * n), k + ∑ k ∈ Finset.Icc 1 (2 * n), k +
      ∑ k ∈ Finset.Icc 2 (2 * n), k + ∑ k ∈ Finset.Icc 3 (2 * n), k) + 3 + 4) =
      4 * n * (8 * n ^ 2 + 4 * n + 3) := by
  congr 1
  have h1 := two_mul_sum_Icc_one (2 * n)
  have h2 := two_mul_sum_Icc_two (by omega : 1 ≤ 2 * n)
  have h3 := two_mul_sum_Icc_three (by omega : 2 ≤ 2 * n)
  have hge6 : 6 ≤ 2 * n * (2 * n + 1) := by nlinarith
  have hring : 2 * n * (2 * n + 1) + 2 * n * (2 * n + 1) +
      2 * n * (2 * n + 1) + 2 * n * (2 * n + 1) + 6 =
      2 * (8 * n ^ 2 + 4 * n + 3) := by ring
  omega

/-- Closed-form evaluation of the degree-`3` interval-sum expression $\omega_2$ for
`mobiusOctQuadGraph n` (`1 ≤ n`). -/
theorem mobiusOmega2_eq {n : ℕ} (hn : 1 ≤ n) :
    4 * n * (∑ k ∈ Finset.Icc 1 (2 * n), k + ∑ k ∈ Finset.Icc 1 (2 * n), k +
      ∑ k ∈ Finset.Icc 1 (2 * n), k + ∑ k ∈ Finset.Icc 2 (2 * n), k) =
      4 * n * (8 * n ^ 2 + 4 * n - 1) := by
  congr 1
  have h1 := two_mul_sum_Icc_one (2 * n)
  have h2 := two_mul_sum_Icc_two (by omega : 1 ≤ 2 * n)
  have hge2 : 2 ≤ 2 * n * (2 * n + 1) := by nlinarith
  have hge1 : 1 ≤ 8 * n ^ 2 + 4 * n := by nlinarith
  have hring : 2 * n * (2 * n + 1) + 2 * n * (2 * n + 1) + 2 * n * (2 * n + 1) +
      2 * n * (2 * n + 1) = 2 * (8 * n ^ 2 + 4 * n) := by ring
  omega

/-- Total transmission over all degree-`2` vertices of `mobiusOctQuadGraph n` for `2 ≤ n`. -/
theorem sum_transmission_mobiusOctQuadGraph_degree_two {n : ℕ} (hn : 2 ≤ n) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ (mobiusOctQuadGraph n).degree v = 2),
      (mobiusOctQuadGraph n).transmission v) = 4 * n * (8 * n ^ 2 + 4 * n + 3) := by
  have hn1 : 1 ≤ n := by omega
  rw [Finset.sum_filter]
  have hcongr : ∀ v : OctQuadVertex n,
      (if (mobiusOctQuadGraph n).degree v = 2 then
        (mobiusOctQuadGraph n).transmission v else 0) =
      if isRungVertex v then 0 else 8 * n ^ 2 + 4 * n + 3 := by
    intro v
    by_cases hv : isRungVertex v
    · have hdeg : (mobiusOctQuadGraph n).degree v ≠ 2 :=
        fun h2 ↦ ((degree_mobiusOctQuadGraph_eq_two_iff hn1 v).mp h2) hv
      simp [hv, hdeg]
    · have hdeg : (mobiusOctQuadGraph n).degree v = 2 :=
        (degree_mobiusOctQuadGraph_eq_two_iff hn1 v).mpr hv
      simp [hv, hdeg, transmission_mobiusOctQuadGraph_of_not_isRungIdx hn hv]
  simp_rw [hcongr]
  rw [Fintype.sum_sum_type]
  simp_rw [isRungVertex_inl, isRungVertex_inr, sum_rail_ite_isRungIdx 0 (8 * n ^ 2 + 4 * n + 3) n]
  ring

/-- Total transmission over all degree-`3` vertices of `mobiusOctQuadGraph n` for `1 ≤ n`. -/
theorem sum_transmission_mobiusOctQuadGraph_degree_three {n : ℕ} (hn : 1 ≤ n) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ (mobiusOctQuadGraph n).degree v = 3),
      (mobiusOctQuadGraph n).transmission v) = 4 * n * (8 * n ^ 2 + 4 * n - 1) := by
  rw [Finset.sum_filter]
  have hcongr : ∀ v : OctQuadVertex n,
      (if (mobiusOctQuadGraph n).degree v = 3 then
        (mobiusOctQuadGraph n).transmission v else 0) =
      if isRungVertex v then 8 * n ^ 2 + 4 * n - 1 else 0 := by
    intro v
    by_cases hv : isRungVertex v
    · have hdeg : (mobiusOctQuadGraph n).degree v = 3 :=
        (degree_mobiusOctQuadGraph_eq_three_iff hn v).mpr hv
      simp [hv, hdeg, transmission_mobiusOctQuadGraph_of_isRungIdx hn hv]
    · have hdeg : (mobiusOctQuadGraph n).degree v ≠ 3 :=
        fun h3 ↦ hv ((degree_mobiusOctQuadGraph_eq_three_iff hn v).mp h3)
      simp [hv, hdeg]
  simp_rw [hcongr]
  rw [Fintype.sum_sum_type]
  simp_rw [isRungVertex_inl, isRungVertex_inr, sum_rail_ite_isRungIdx (8 * n ^ 2 + 4 * n - 1) 0 n]
  ring

/-- The Wiener index of the Möbius octagonal-quadrilateral network `mobiusOctQuadGraph n` is
`32 * n ^ 3 + 16 * n ^ 2 + 4 * n` for every `2 ≤ n`. -/
theorem wienerIndex_mobiusOctQuadGraph {n : ℕ} (hn : 2 ≤ n) :
    (mobiusOctQuadGraph n).wienerIndex = 32 * n ^ 3 + 16 * n ^ 2 + 4 * n := by
  have hn1 : 1 ≤ n := by omega
  have h2 := (mobiusOctQuadGraph n).two_mul_wienerIndex
  have hterm : ∀ v : OctQuadVertex n,
      (mobiusOctQuadGraph n).transmission v =
        if isRungVertex v then 8 * n ^ 2 + 4 * n - 1 else 8 * n ^ 2 + 4 * n + 3 := by
    intro v
    by_cases hv : isRungVertex v
    · simp [hv, transmission_mobiusOctQuadGraph_of_isRungIdx hn1 hv]
    · simp [hv, transmission_mobiusOctQuadGraph_of_not_isRungIdx hn hv]
  simp_rw [hterm] at h2
  rw [Fintype.sum_sum_type] at h2
  simp_rw [isRungVertex_inl, isRungVertex_inr,
    sum_rail_ite_isRungIdx (8 * n ^ 2 + 4 * n - 1) (8 * n ^ 2 + 4 * n + 3) n] at h2
  have hsum_pair : (8 * n ^ 2 + 4 * n - 1) + (8 * n ^ 2 + 4 * n + 3) =
      16 * n ^ 2 + 8 * n + 2 := by
    have hge : 1 ≤ 8 * n ^ 2 + 4 * n := by nlinarith
    omega
  rw [hsum_pair] at h2
  have hring : 2 * n * (16 * n ^ 2 + 8 * n + 2) + 2 * n * (16 * n ^ 2 + 8 * n + 2) =
      2 * (32 * n ^ 3 + 16 * n ^ 2 + 4 * n) := by ring
  omega

/-- At `n = 1`, the Möbius octagonal-quadrilateral network `mobiusOctQuadGraph 1` has Wiener index
`50`. -/
theorem wienerIndex_mobiusOctQuadGraph_one :
    (mobiusOctQuadGraph 1).wienerIndex = 50 := by
  have h2 := (mobiusOctQuadGraph 1).two_mul_wienerIndex
  have hterm : ∀ v : OctQuadVertex 1,
      (mobiusOctQuadGraph 1).transmission v = if isRungVertex v then 11 else 14 := by
    intro v
    by_cases hv : isRungVertex v
    · simp [hv, transmission_mobiusOctQuadGraph_of_isRungIdx (by decide : 1 ≤ 1) hv]
    · simp [hv, transmission_mobiusOctQuadGraph_one_of_not_isRungIdx hv]
  simp_rw [hterm] at h2
  rw [Fintype.sum_sum_type] at h2
  simp_rw [isRungVertex_inl, isRungVertex_inr, sum_rail_ite_isRungIdx 11 14 1] at h2
  omega

/-- At `n = 1`, `mobiusOctQuadGraph 1` does not satisfy the `2 ≤ n` polynomial formula
`32 * 1 ^ 3 + 16 * 1 ^ 2 + 4 * 1 = 52`. -/
theorem wienerIndex_mobiusOctQuadGraph_one_ne_formula :
    (mobiusOctQuadGraph 1).wienerIndex ≠ 32 * 1 ^ 3 + 16 * 1 ^ 2 + 4 * 1 := by
  rw [wienerIndex_mobiusOctQuadGraph_one]
  decide

/-- Bundled `n = 1` boundary evaluation and sharpness witness for `2 ≤ n` in
`wienerIndex_mobiusOctQuadGraph`: `mobiusOctQuadGraph 1` is connected and has Wiener index `50`,
whereas `32 * 1 ^ 3 + 16 * 1 ^ 2 + 4 * 1 = 52`. -/
theorem wienerIndex_mobiusOctQuadGraph_one_counterexample :
    (mobiusOctQuadGraph 1).Connected ∧
      (mobiusOctQuadGraph 1).wienerIndex = 50 ∧
      32 * 1 ^ 3 + 16 * 1 ^ 2 + 4 * 1 = 52 ∧
      (mobiusOctQuadGraph 1).wienerIndex ≠ 32 * 1 ^ 3 + 16 * 1 ^ 2 + 4 * 1 :=
  ⟨connected_mobiusOctQuadGraph (by decide : 1 ≤ 1),
    wienerIndex_mobiusOctQuadGraph_one, by decide,
    wienerIndex_mobiusOctQuadGraph_one_ne_formula⟩

end Papers.arxiv_2205_00866

end

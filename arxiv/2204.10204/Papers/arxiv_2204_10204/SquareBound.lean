/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srečko Brlek, Shuo Li, "On the number of
   squares in a finite word", arXiv:2204.10204v2, https://arxiv.org/abs/2204.10204, DOI:
   https://doi.org/10.5070/c65165014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10204.CircuitBound
public import Papers.arxiv_2204_10204.Preliminaries

/-!
# Square Classes, Index Analysis, Injection to Small Circuits, and the Main Square Bound

Formalizes Section 4 (`Injection from nonempty squares to small circuits`) and Theorem 1 of S.
Brlek and S. Li, *"On the number of squares in a finite word"*
(`arXiv:2204.10204v2`, `Introduction.tex`,
`number-of-squares-2.tex:206-249`) under standard Lean axioms:
primitive-root square classes $\mathrm{Class}(v)$, class indices $\mathrm{Index}(v)$, parametrized
squares $v(i, j) = v_s(i) v^{2j-1} v_p(i)$, local injections into canonical small circuits
$C(v, r)$ for $\mathrm{Index}(v) \ge 2$ and $\mathrm{Index}(v) = 1$, the global injection from
nonempty squares of $w$ to small circuits, and $S(w) \le |w| - |\mathrm{Alph}(w)| + 1$.

## Main declarations

* `Papers.arxiv_2204_10204.wordSquareClass`,
  `Papers.arxiv_2204_10204.exists_wordPrimitiveFactors_mem_wordSquareClass`,
  `Papers.arxiv_2204_10204.isRotated_of_mem_wordSquareClass_inter`,
  `Papers.arxiv_2204_10204.wordSquareClass_empty_counterexample`,
  `Papers.arxiv_2204_10204.isRotated_of_wordSquareClass_eq`
* `Papers.arxiv_2204_10204.wordClassExponents`, `Papers.arxiv_2204_10204.wordClassIndex`,
  `Papers.arxiv_2204_10204.wordClassElem`, `Papers.arxiv_2204_10204.wordClassElem_injOn`,
  `Papers.arxiv_2204_10204.mem_wordSquareClass_iff_exists_wordClassElem`
* `Papers.arxiv_2204_10204.smallCircuit_of_le_wordClassIndex`,
  `Papers.arxiv_2204_10204.smallCircuit_of_two_le_wordClassIndex`,
  `Papers.arxiv_2204_10204.exists_injOn_wordSquareClass_of_two_le_wordClassIndex`
* `Papers.arxiv_2204_10204.ncard_wordSquareClass_le_length_of_wordClassIndex_eq_one`,
  `Papers.arxiv_2204_10204.smallCircuit_of_wordClassIndex_eq_one`,
  `Papers.arxiv_2204_10204.exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one`
* `Papers.arxiv_2204_10204.exists_injOn_wordNonemptySquares_rauzyTotalSmallCircuits`,
  `Papers.arxiv_2204_10204.wordNonemptySquares_ncard_le_totalSmallCircuits`,
  `Papers.arxiv_2204_10204.wordSquareCount_le`,
  `Papers.arxiv_2204_10204.wordSquareCount_le_int`,
  `Papers.arxiv_2204_10204.wordSquareCount_le_card_toFinset`

## Source correspondence

* `number-of-squares-2.tex:208` — `wordSquareClass`, `wordSquareClass_congr_isRotated`,
  `exists_wordPrimitiveFactors_mem_wordSquareClass`, `isRotated_of_mem_wordSquareClass_inter`,
  `wordSquareClass_empty_counterexample`, `isRotated_of_wordSquareClass_eq`.
* `number-of-squares-2.tex:210` — `wordClassExponents`, `wordClassIndex`, `wordClassElem`,
  `wordClassElem_eq_wordConj_wordPow_two_mul`, `wordClassElem_injOn`,
  `mem_wordSquareClass_iff_exists_wordClassElem`.
* `number-of-squares-2.tex:216-225` — `smallCircuit_of_le_wordClassIndex`,
  `smallCircuit_of_two_le_wordClassIndex`, `exists_injOn_wordSquareClass_of_two_le_wordClassIndex`.
* `number-of-squares-2.tex:227-233` — `ncard_wordSquareClass_le_length_of_wordClassIndex_eq_one`,
  `smallCircuit_of_wordClassIndex_eq_one`, `exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one`.
* `number-of-squares-2.tex:235-244` —
  `exists_injOn_wordNonemptySquares_rauzyTotalSmallCircuits`,
  `wordNonemptySquares_ncard_le_totalSmallCircuits`.
* `Introduction.tex:43-46`, `number-of-squares-2.tex:246-249` —
  `wordSquareCount_le`, `wordSquareCount_le_int`, `wordSquareCount_le_card_toFinset`,
  `wordNonemptySquares_ncard_le_sub`, `wordNonemptySquares_ncard_le_length`,
  `wordSquareCount_le_length_add_one`.

## Formalization Notes

See `README.md#formalization-notes`:
* `number-of-squares-2.tex:208`: equality $\mathrm{Class}(u) = \mathrm{Class}(v)$ fails to imply
  conjugacy when both classes are empty (`wordSquareClass_empty_counterexample`); adding
  `(wordSquareClass w u).Nonempty` yields the sharp repair (`isRotated_of_wordSquareClass_eq`).
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Square Classes $\mathrm{Class}(v)$ and Conjugacy Uniqueness -/

section SquareClasses

variable {α : Type*}

/-- The square class $\mathrm{Class}(v)$ in a finite word `w : List α`: all nonempty square
factors `x <:+: w` of the form `t.wordPow (2 * n)` for some primitive word `t ~r v` and `1 ≤ n`. -/
def wordSquareClass (w v : List α) : Set (List α) :=
  {x : List α | x <:+: w ∧ ∃ t : List α, t.IsPrimitive ∧ t ~r v ∧
    ∃ n : ℕ, 1 ≤ n ∧ x = t.wordPow (2 * n)}
/-- Unfolding characterization of `wordSquareClass`. -/
theorem wordSquareClass_def (w v : List α) :
    wordSquareClass w v =
      {x : List α | x <:+: w ∧ ∃ t : List α, t.IsPrimitive ∧ t ~r v ∧
        ∃ n : ℕ, 1 ≤ n ∧ x = t.wordPow (2 * n)} := by rfl
/-- Membership characterization of `wordSquareClass`. -/
@[simp, grind =] theorem mem_wordSquareClass {w v x : List α} :
    x ∈ wordSquareClass w v ↔
      x <:+: w ∧ ∃ t : List α, t.IsPrimitive ∧ t ~r v ∧
        ∃ n : ℕ, 1 ≤ n ∧ x = t.wordPow (2 * n) := by rfl

/-- Every element of `wordSquareClass w v` is a nonempty square factor of `w`. -/
theorem mem_wordNonemptySquares_of_mem_wordSquareClass {w v x : List α}
    (hx : x ∈ wordSquareClass w v) : x ∈ wordNonemptySquares w := by
  obtain ⟨hxw, t, ht, _, n, hn, rfl⟩ := hx
  refine mem_wordNonemptySquares.mpr ⟨hxw, isSquareWord_iff.mpr ⟨t.wordPow n, ?_⟩, ?_⟩
  · rw [two_mul, wordPow_add]
  · simp [ht.ne_nil, Nat.ne_of_gt hn]

/-- For every finite word `w` and word `v`, `wordSquareClass w v` is finite. -/
theorem finite_wordSquareClass (w v : List α) : (wordSquareClass w v).Finite :=
  (finite_wordNonemptySquares w).subset fun _ h ↦
    mem_wordNonemptySquares_of_mem_wordSquareClass h

/-- Simplified membership criterion in `wordSquareClass w v` when `v` is primitive. -/
theorem mem_wordSquareClass_of_isPrimitive {w v x : List α} (hv : v.IsPrimitive) :
    x ∈ wordSquareClass w v ↔
      x <:+: w ∧ ∃ t : List α, t ~r v ∧ ∃ n : ℕ, 1 ≤ n ∧ x = t.wordPow (2 * n) := by
  rw [mem_wordSquareClass]
  refine and_congr_right fun _ ↦ ⟨fun ⟨t, _, htv, n, hn, hx⟩ ↦ ⟨t, htv, n, hn, hx⟩, ?_⟩
  exact fun ⟨t, htv, n, hn, hx⟩ ↦ ⟨t, hv.isRotated htv.symm, htv, n, hn, hx⟩

/-- Cyclic conjugates define the same square class in `w`. -/
theorem wordSquareClass_congr_isRotated (w : List α) {u v : List α} (h : u ~r v) :
    wordSquareClass w u = wordSquareClass w v := by
  ext x; simp only [mem_wordSquareClass]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨t, ht, htu, hpow⟩ ↦ ⟨t, ht, htu.trans h, hpow⟩,
      fun ⟨t, ht, htv, hpow⟩ ↦ ⟨t, ht, htv.trans h.symm, hpow⟩⟩

/-- If `v` is primitive and `(wordSquareClass w v).Nonempty`, then `v ∈ wordPrimitiveFactors w`. -/
theorem mem_wordPrimitiveFactors_of_nonempty_wordSquareClass {w v : List α} (hv : v.IsPrimitive)
    (hne : (wordSquareClass w v).Nonempty) : v ∈ wordPrimitiveFactors w := by
  obtain ⟨x, hxw, t, _, htv, n, hn, rfl⟩ := hne
  have hvt2 : v <:+: t.wordPow 2 := by
    obtain ⟨a, b, rfl, rfl⟩ := isRotated_iff_exists_append.mp htv
    refine ⟨a, b, ?_⟩; rw [wordPow_succ, wordPow_one]; simp only [append_assoc]
  have ht2n : t.wordPow 2 <:+: t.wordPow (2 * n) := wordPow_isInfix_of_le t (by omega)
  exact mem_wordPrimitiveFactors.mpr ⟨hvt2.trans (ht2n.trans hxw), hv⟩

/-- Every nonempty square factor `x ∈ wordNonemptySquares w` belongs to `wordSquareClass w v` for
some primitive factor `v ∈ wordPrimitiveFactors w`. -/
theorem exists_wordPrimitiveFactors_mem_wordSquareClass {w x : List α}
    (hx : x ∈ wordNonemptySquares w) :
    ∃ v ∈ wordPrimitiveFactors w, x ∈ wordSquareClass w v := by
  obtain ⟨hxw, hxsq, hxne⟩ := mem_wordNonemptySquares.mp hx
  obtain ⟨v, hv, n, hn, rfl⟩ := hxsq.exists_isPrimitive_wordPow_two_mul hxne
  have hxmem : v.wordPow (2 * n) ∈ wordSquareClass w v :=
    ⟨hxw, v, hv, IsRotated.refl v, n, hn, rfl⟩
  exact ⟨v, mem_wordPrimitiveFactors_of_nonempty_wordSquareClass hv ⟨_, hxmem⟩, hxmem⟩

/-- If `wordSquareClass w u` and `wordSquareClass w v` share a common element `x`, then `u ~r v`. -/
theorem isRotated_of_mem_wordSquareClass_inter {w u v x : List α}
    (hu : x ∈ wordSquareClass w u) (hv : x ∈ wordSquareClass w v) : u ~r v := by
  obtain ⟨_, t₁, ht₁, ht₁u, n₁, hn₁, hx₁⟩ := hu
  obtain ⟨_, t₂, ht₂, ht₂v, n₂, hn₂, hx₂⟩ := hv
  have hteq := (ht₁.eq_of_wordPow_eq_wordPow ht₂ (by omega) (by omega) (hx₁.symm.trans hx₂)).1
  exact ht₁u.symm.trans (hteq ▸ ht₂v)

/-- Disproof of the unguarded implication `wordSquareClass w u = wordSquareClass w v → u ~r v`:
on `w = [false, false, true, false, true, false]`, both `u = [true]` and `v = [false, false, true]`
belong to `wordPrimitiveFactors w` with `wordSquareClass w u = wordSquareClass w v = ∅`, yet
`¬ (u ~r v)`. -/
theorem wordSquareClass_empty_counterexample :
    let w : List Bool := [false, false, true, false, true, false]
    let u : List Bool := [true]
    let v : List Bool := [false, false, true]
    u ∈ wordPrimitiveFactors w ∧ v ∈ wordPrimitiveFactors w ∧
      wordSquareClass w u = ∅ ∧ wordSquareClass w v = ∅ ∧
      wordSquareClass w u = wordSquareClass w v ∧ ¬ (u ~r v) := by
  dsimp only
  set w : List Bool := [false, false, true, false, true, false]
  set u : List Bool := [true]; set v : List Bool := [false, false, true]
  have hu_prim : u.IsPrimitive :=
    isPrimitive_iff.mpr ⟨by decide, fun d hd0 hdl _ ↦ by simp [u] at hdl; omega⟩
  have hv_prim : v.IsPrimitive := isPrimitive_iff.mpr ⟨by decide, fun d hd0 hdl hrot ↦ by
    rcases (by simp [v] at hdl; omega : d = 1 ∨ d = 2) with rfl | rfl <;> revert hrot <;> decide⟩
  have hu_mem : u ∈ wordPrimitiveFactors w :=
    mem_wordPrimitiveFactors.mpr ⟨⟨[false, false], [false, true, false], rfl⟩, hu_prim⟩
  have hv_mem : v ∈ wordPrimitiveFactors w :=
    mem_wordPrimitiveFactors.mpr ⟨⟨[], [false, true, false], rfl⟩, hv_prim⟩
  have hu_emp : wordSquareClass w u = ∅ := by
    ext x; simp only [mem_wordSquareClass, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxw, t, _, htu, n, hn, rfl⟩
    obtain rfl : t = [true] := List.perm_singleton.mp htu.perm
    have hinf := (wordPow_isInfix_of_le [true] (by omega : 2 ≤ 2 * n)).trans hxw
    revert hinf; decide
  have hv_emp : wordSquareClass w v = ∅ := by
    ext x; simp only [mem_wordSquareClass, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨p, s, hps⟩, t, _, htv, n, hn, rfl⟩
    have ht_len : t.length = 3 := htv.perm.length_eq
    have hlen := congrArg length hps; simp only [length_append, length_wordPow, ht_len] at hlen
    rw [show w.length = 6 from rfl] at hlen
    obtain rfl : p = [] := length_eq_zero_iff.mp (by omega)
    obtain rfl : s = [] := length_eq_zero_iff.mp (by omega)
    obtain rfl : n = 1 := by omega
    simp only [nil_append, append_nil, Nat.mul_one, wordPow_succ, wordPow_zero] at hps
    have hw_eq : w.take 3 = w.drop 3 := by rw [← hps, take_left' ht_len, drop_left' ht_len]
    revert hw_eq; decide
  refine ⟨hu_mem, hv_mem, hu_emp, hv_emp, hu_emp.trans hv_emp.symm, fun hrot ↦ ?_⟩
  have hlen := hrot.perm.length_eq; simp [u, v] at hlen

/-- Sharp repaired conjugacy uniqueness for nonempty square classes: if
`(wordSquareClass w u).Nonempty` and `wordSquareClass w u = wordSquareClass w v`, then `u ~r v`. -/
theorem isRotated_of_wordSquareClass_eq {w u v : List α}
    (hne : (wordSquareClass w u).Nonempty)
    (heq : wordSquareClass w u = wordSquareClass w v) : u ~r v :=
  let ⟨_, hx⟩ := hne; isRotated_of_mem_wordSquareClass_inter hx (heq ▸ hx)

end SquareClasses

/-! ### 2. Class Index $\mathrm{Index}(v)$ and Parametrized Elements $v(i, j)$ -/

section ClassIndexAndElements

variable {α : Type*}

/-- The set $\{n \ge 1 \mid \exists u \sim_r v,\, u^{2n} \in \mathrm{Fac}(w)\}$ of positive
half-exponents realized by cyclic conjugates of `v` inside `w`. -/
def wordClassExponents (w v : List α) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ u : List α, u ~r v ∧ u.wordPow (2 * n) <:+: w}
/-- Unfolding characterization of `wordClassExponents`. -/
theorem wordClassExponents_def (w v : List α) :
    wordClassExponents w v =
      {n : ℕ | 1 ≤ n ∧ ∃ u : List α, u ~r v ∧ u.wordPow (2 * n) <:+: w} := by rfl
/-- Membership characterization of `wordClassExponents`. -/
@[simp, grind =] theorem mem_wordClassExponents {w v : List α} {n : ℕ} :
    n ∈ wordClassExponents w v ↔
      1 ≤ n ∧ ∃ u : List α, u ~r v ∧ u.wordPow (2 * n) <:+: w := by rfl

/-- Whenever `v ≠ []`, the exponent set `wordClassExponents w v` is finite. -/
theorem finite_wordClassExponents (w : List α) {v : List α} (hv : v ≠ []) :
    (wordClassExponents w v).Finite := by
  refine (Set.finite_Icc 1 w.length).subset fun n ⟨hn1, u, huv, huw⟩ ↦ ⟨hn1, ?_⟩
  have hu_pos : 0 < u.length := huv.perm.length_eq ▸ length_pos_of_ne_nil hv
  have hlen : 2 * n * u.length ≤ w.length := by simpa [length_wordPow] using huw.length_le
  nlinarith

/-- For primitive `v`, `wordClassExponents w v` is nonempty iff `wordSquareClass w v` is
nonempty. -/
theorem nonempty_wordClassExponents_iff {w v : List α} (hv : v.IsPrimitive) :
    (wordClassExponents w v).Nonempty ↔ (wordSquareClass w v).Nonempty := by
  refine ⟨fun ⟨n, hn, u, huv, huw⟩ ↦ ⟨u.wordPow (2 * n),
    (mem_wordSquareClass_of_isPrimitive hv).mpr ⟨huw, u, huv, n, hn, rfl⟩⟩, ?_⟩
  rintro ⟨_, hxw, u, _, huv, n, hn, rfl⟩; exact ⟨n, hn, u, huv, hxw⟩

/-- The class index $\mathrm{Index}(v) = \sup\{n \ge 1 \mid \exists u \sim_r v,\, u^{2n} <:+: w\}$
of `v` in `w`, equal to `0` when `wordClassExponents w v` is empty. -/
noncomputable def wordClassIndex (w v : List α) : ℕ :=
  sSup (wordClassExponents w v)
/-- Unfolding characterization of `wordClassIndex`. -/
theorem wordClassIndex_def (w v : List α) :
    wordClassIndex w v = sSup (wordClassExponents w v) := by rfl

/-- Cyclic conjugates have the same class index in `w`. -/
theorem wordClassIndex_congr_isRotated (w : List α) {u v : List α} (h : u ~r v) :
    wordClassIndex w u = wordClassIndex w v := by
  have heq : wordClassExponents w u = wordClassExponents w v := by
    ext n; simp only [mem_wordClassExponents]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨t, htu, hw⟩ ↦ ⟨t, htu.trans h, hw⟩, fun ⟨t, htv, hw⟩ ↦ ⟨t, htv.trans h.symm, hw⟩⟩
  rw [wordClassIndex_def, wordClassIndex_def, heq]

/-- For primitive `v`, an empty square class `wordSquareClass w v = ∅` has index `0`. -/
theorem wordClassIndex_eq_zero_of_empty {w v : List α} (hv : v.IsPrimitive)
    (hemp : wordSquareClass w v = ∅) : wordClassIndex w v = 0 := by
  have hnot : ¬ (wordSquareClass w v).Nonempty := by simp [hemp]
  have he : wordClassExponents w v = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (mt (nonempty_wordClassExponents_iff hv).mp hnot)
  rw [wordClassIndex_def, he, csSup_empty, Nat.bot_eq_zero]

private lemma nonempty_wordSquareClass_of_pos_wordClassIndex {w v : List α} (hv : v.IsPrimitive)
    (hpos : 0 < wordClassIndex w v) : (wordSquareClass w v).Nonempty := by
  by_contra hnot
  have hz := wordClassIndex_eq_zero_of_empty hv (Set.not_nonempty_iff_eq_empty.mp hnot)
  omega

/-- Whenever `v` is primitive and `(wordSquareClass w v).Nonempty`, `wordClassIndex w v` belongs
to `wordClassExponents w v`. -/
theorem wordClassIndex_mem_wordClassExponents {w v : List α} (hv : v.IsPrimitive)
    (hne : (wordSquareClass w v).Nonempty) : wordClassIndex w v ∈ wordClassExponents w v :=
  Nat.sSup_mem ((nonempty_wordClassExponents_iff hv).mpr hne)
    (finite_wordClassExponents w hv.ne_nil).bddAbove

/-- Whenever `v` is primitive and `(wordSquareClass w v).Nonempty`, `1 ≤ wordClassIndex w v`. -/
theorem one_le_wordClassIndex_of_nonempty {w v : List α} (hv : v.IsPrimitive)
    (hne : (wordSquareClass w v).Nonempty) : 1 ≤ wordClassIndex w v :=
  (wordClassIndex_mem_wordClassExponents hv hne).1

/-- Whenever `v` is primitive and `(wordSquareClass w v).Nonempty`, there exists `u ~r v` with
`u.wordPow (2 * wordClassIndex w v) <:+: w`. -/
theorem exists_isRotated_wordPow_two_mul_wordClassIndex {w v : List α} (hv : v.IsPrimitive)
    (hne : (wordSquareClass w v).Nonempty) :
    ∃ u : List α, u ~r v ∧ u.wordPow (2 * wordClassIndex w v) <:+: w :=
  (wordClassIndex_mem_wordClassExponents hv hne).2

/-- Maximality of `wordClassIndex w v`: for primitive `v`, any `u ~r v` with
`u.wordPow (2 * n) <:+: w` satisfies `n ≤ wordClassIndex w v`. -/
theorem le_wordClassIndex {w v u : List α} (hv : v.IsPrimitive) (hu : u ~r v) {n : ℕ}
    (huw : u.wordPow (2 * n) <:+: w) : n ≤ wordClassIndex w v := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  · exact le_csSup (finite_wordClassExponents w hv.ne_nil).bddAbove ⟨hpos, u, hu, huw⟩

/-- Length bound `2 * wordClassIndex w v * v.length ≤ w.length` for primitive `v`. -/
theorem two_mul_wordClassIndex_mul_length_le {w v : List α} (hv : v.IsPrimitive) :
    2 * wordClassIndex w v * v.length ≤ w.length := by
  by_cases hne : (wordSquareClass w v).Nonempty
  · obtain ⟨u, huv, huw⟩ := exists_isRotated_wordPow_two_mul_wordClassIndex hv hne
    have hlen : (u.wordPow (2 * wordClassIndex w v)).length ≤ w.length := huw.length_le
    rwa [length_wordPow, huv.perm.length_eq] at hlen
  · rw [wordClassIndex_eq_zero_of_empty hv (Set.not_nonempty_iff_eq_empty.mp hne)]; simp

/-- Canonical-representative selection: if `v` is primitive and `(wordSquareClass w v).Nonempty`,
some `u ∈ wordPrimitiveFactors w` with `u ~r v` realizes `u^(2 * wordClassIndex w u)` in the
class. -/
theorem exists_wordPrimitiveFactors_wordPow_mem_wordSquareClass {w v : List α}
    (hv : v.IsPrimitive) (hne : (wordSquareClass w v).Nonempty) :
    ∃ u ∈ wordPrimitiveFactors w, u ~r v ∧
      wordSquareClass w u = wordSquareClass w v ∧
      wordClassIndex w u = wordClassIndex w v ∧
      u.wordPow (2 * wordClassIndex w u) ∈ wordSquareClass w u := by
  obtain ⟨u, huv, huw⟩ := exists_isRotated_wordPow_two_mul_wordClassIndex hv hne
  have hu_prim : u.IsPrimitive := hv.isRotated huv.symm
  have hidx : wordClassIndex w u = wordClassIndex w v := wordClassIndex_congr_isRotated w huv
  have hpow : u.wordPow (2 * wordClassIndex w u) ∈ wordSquareClass w u :=
    ⟨hidx ▸ huw, u, hu_prim, IsRotated.refl u, wordClassIndex w u,
      hidx ▸ one_le_wordClassIndex_of_nonempty hv hne, rfl⟩
  exact ⟨u, mem_wordPrimitiveFactors_of_nonempty_wordSquareClass hu_prim ⟨_, hpow⟩,
    huv, wordSquareClass_congr_isRotated w huv, hidx, hpow⟩

/-- The parametrized word $v(i, j) = v_s(i) v^{2j - 1} v_p(i)$ associated with `v : List α` and
indices `i, j : ℕ`. -/
def wordClassElem (v : List α) (i j : ℕ) : List α :=
  wordConjSuffix v i ++ v.wordPow (2 * j - 1) ++ wordConjPrefix v i
/-- Unfolding characterization of `wordClassElem`. -/
theorem wordClassElem_def (v : List α) (i j : ℕ) :
    wordClassElem v i j =
      wordConjSuffix v i ++ v.wordPow (2 * j - 1) ++ wordConjPrefix v i := by rfl

private lemma append_wordPow_succ_eq (x y : List α) (k : ℕ) :
    (y ++ x).wordPow (k + 1) = y ++ (x ++ y).wordPow k ++ x := by
  induction k with
  | zero => simp [wordPow_succ, wordPow_zero]
  | succ k ih => rw [wordPow_succ, ih, wordPow_succ]; simp only [append_assoc]

/-- For every `1 ≤ j`, `wordClassElem v i j = (wordConj v i).wordPow (2 * j)`. -/
theorem wordClassElem_eq_wordConj_wordPow_two_mul (v : List α) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    wordClassElem v i j = (wordConj v i).wordPow (2 * j) := by
  have hj_eq : 2 * j = (2 * j - 1) + 1 := by omega
  rw [wordClassElem_def]
  conv_rhs =>
    rw [hj_eq, wordConj_def,
      append_wordPow_succ_eq (wordConjPrefix v i) (wordConjSuffix v i) (2 * j - 1),
      wordConjPrefix_append_wordConjSuffix]

/-- For primitive `v`, the parametrization `(i, j) ↦ wordClassElem v i j` is injective on
`{1, ..., v.length} × {1, ...}`. -/
theorem wordClassElem_injOn {v : List α} (hv : v.IsPrimitive) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hi₁' : i₁ ≤ v.length) (hi₂ : 1 ≤ i₂) (hi₂' : i₂ ≤ v.length)
    (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (heq : wordClassElem v i₁ j₁ = wordClassElem v i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rw [wordClassElem_eq_wordConj_wordPow_two_mul v i₁ hj₁,
    wordClassElem_eq_wordConj_wordPow_two_mul v i₂ hj₂] at heq
  have hp₁ : (wordConj v i₁).IsPrimitive := hv.isRotated (wordConj_isRotated v i₁).symm
  have hp₂ : (wordConj v i₂).IsPrimitive := hv.isRotated (wordConj_isRotated v i₂).symm
  obtain ⟨hc, hexp⟩ := hp₁.eq_of_wordPow_eq_wordPow hp₂ (by omega) (by omega) heq
  exact ⟨wordConj_injOn_Icc hv ⟨hi₁, hi₁'⟩ ⟨hi₂, hi₂'⟩ hc, by omega⟩

/-- When `v` is primitive, `x ∈ wordSquareClass w v` iff `x <:+: w` and `x = wordClassElem v i j`
for some `1 ≤ i ≤ v.length` and `1 ≤ j ≤ wordClassIndex w v`. -/
theorem mem_wordSquareClass_iff_exists_wordClassElem {w v x : List α} (hv : v.IsPrimitive) :
    x ∈ wordSquareClass w v ↔
      x <:+: w ∧ ∃ i j : ℕ, 1 ≤ i ∧ i ≤ v.length ∧ 1 ≤ j ∧ j ≤ wordClassIndex w v ∧
        x = wordClassElem v i j := by
  rw [mem_wordSquareClass_of_isPrimitive hv]
  refine and_congr_right fun hxw ↦ ⟨?_, ?_⟩
  · rintro ⟨t, htv, j, hj, rfl⟩
    have hj_idx : j ≤ wordClassIndex w v := le_wordClassIndex hv htv hxw
    have ht_mem : t ∈ wordConj v '' Set.Icc 1 v.length := by
      rw [← conjugacyClass_eq_image_wordConj hv.ne_nil]; exact htv
    obtain ⟨i, ⟨hi1, hil⟩, rfl⟩ := ht_mem
    exact ⟨i, j, hi1, hil, hj, hj_idx, (wordClassElem_eq_wordConj_wordPow_two_mul v i hj).symm⟩
  · rintro ⟨i, j, _, _, hj, _, rfl⟩
    exact ⟨wordConj v i, wordConj_isRotated v i, j, hj,
      wordClassElem_eq_wordConj_wordPow_two_mul v i hj⟩

end ClassIndexAndElements

/-! ### 3. Local Injections for $\mathrm{Index}(v) \ge 2$ and $\mathrm{Index}(v) = 1$ -/

section ClassInjections

variable {α : Type*}

private lemma periodicPrefix_isInfix_wordPow_add_two_of_isRotated {p v : List α} (hpv : p ~r v)
    {j m : ℕ} (hm : m ≤ (j + 1) * v.length) :
    p.periodicPrefix m <:+: v.wordPow (j + 2) := by
  have hm_p : m ≤ (j + 1) * p.length := by rwa [hpv.perm.length_eq]
  refine (periodicPrefix_isInfix_wordPow hm_p).trans ?_
  obtain ⟨y, x, rfl, rfl⟩ := isRotated_iff_exists_append.mp hpv
  refine ⟨x, y, ?_⟩
  rw [append_wordPow_succ_eq x y j, show j + 2 = (j + 1) + 1 by omega, wordPow_succ, wordPow_succ']
  simp only [append_assoc]

/-- Canonical-representative small-circuit existence for higher-index classes: if
`v ∈ wordPrimitiveFactors w`, `2 ≤ wordClassIndex w v`, and
`v.wordPow (2 * wordClassIndex w v) ∈ wordSquareClass w v`, then for all `1 ≤ i ≤ v.length` and
`1 ≤ j ≤ wordClassIndex w v`, `rauzySmallCircuit v (j * v.length + i - 1)` is a small circuit of
`w` at order `j * v.length + i - 1`. -/
theorem smallCircuit_of_le_wordClassIndex {w v : List α} (hv : v ∈ wordPrimitiveFactors w)
    (hidx : 2 ≤ wordClassIndex w v)
    (hpow : v.wordPow (2 * wordClassIndex w v) ∈ wordSquareClass w v)
    {i j : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ v.length) (hj1 : 1 ≤ j)
    (hj_idx : j ≤ wordClassIndex w v) :
    IsRauzySmallCircuit w (j * v.length + i - 1)
      (rauzySmallCircuit v (j * v.length + i - 1)) := by
  have hvp : v.IsPrimitive := (mem_wordPrimitiveFactors.mp hv).2
  have hr_ge : v.length ≤ j * v.length + i - 1 := by
    have : 1 * v.length ≤ j * v.length := Nat.mul_le_mul_right v.length hj1; omega
  rw [isRauzySmallCircuit_rauzySmallCircuit_iff hvp hr_ge]
  intro p hpv
  rw [show j * v.length + i - 1 + 1 = j * v.length + i by omega]
  have hm : j * v.length + i ≤ (j + 1) * v.length := by
    rw [Nat.succ_mul]; exact Nat.add_le_add_left hil (j * v.length)
  exact (periodicPrefix_isInfix_wordPow_add_two_of_isRotated hpv hm).trans
    ((wordPow_isInfix_of_le v (by omega : j + 2 ≤ 2 * wordClassIndex w v)).trans hpow.1)

/-- General small-circuit existence for any primitive factor `v ∈ wordPrimitiveFactors w` with
`2 ≤ wordClassIndex w v` and any `1 ≤ i ≤ v.length`, `1 ≤ j ≤ wordClassIndex w v`. -/
theorem smallCircuit_of_two_le_wordClassIndex {w v : List α} (hv : v ∈ wordPrimitiveFactors w)
    (hidx : 2 ≤ wordClassIndex w v) {i j : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ v.length) (hj1 : 1 ≤ j)
    (hj_idx : j ≤ wordClassIndex w v) :
    IsRauzySmallCircuit w (j * v.length + i - 1)
      (rauzySmallCircuit v (j * v.length + i - 1)) := by
  have hvp : v.IsPrimitive := (mem_wordPrimitiveFactors.mp hv).2
  have hne := nonempty_wordSquareClass_of_pos_wordClassIndex hvp (Nat.zero_lt_of_lt hidx)
  obtain ⟨u, hu, huv, _, hidx_u, hpow_u⟩ :=
    exists_wordPrimitiveFactors_wordPow_mem_wordSquareClass hvp hne
  have hu_len : u.length = v.length := huv.perm.length_eq
  have hsc := smallCircuit_of_le_wordClassIndex hu (hidx_u.symm ▸ hidx) hpow_u hi1
    (hu_len.symm ▸ hil) hj1 (hidx_u.symm ▸ hj_idx)
  rwa [hu_len, rauzySmallCircuit_congr_isRotated huv] at hsc

/-- If `v ∈ wordPrimitiveFactors w` and `2 ≤ wordClassIndex w v`, there exists an injective map
`f_v` on `wordSquareClass w v` sending every square `wordClassElem v i j ∈ wordSquareClass w v`
(`1 ≤ i ≤ v.length`, `1 ≤ j ≤ wordClassIndex w v`) to the small circuit
`rauzySmallCircuit v (j * v.length + i - 1)`. -/
theorem exists_injOn_wordSquareClass_of_two_le_wordClassIndex {w v : List α}
    (hv : v ∈ wordPrimitiveFactors w) (hidx : 2 ≤ wordClassIndex w v) :
    ∃ f_v : List α → Graph (List α) (List α),
      Set.MapsTo f_v (wordSquareClass w v)
        {rauzySmallCircuit v (j * v.length + i - 1) | (i ∈ Set.Icc 1 v.length)
          (j ∈ Set.Icc 1 (wordClassIndex w v))} ∧
      Set.InjOn f_v (wordSquareClass w v) ∧
      (∀ i ∈ Set.Icc 1 v.length, ∀ j ∈ Set.Icc 1 (wordClassIndex w v),
        wordClassElem v i j ∈ wordSquareClass w v →
          f_v (wordClassElem v i j) = rauzySmallCircuit v (j * v.length + i - 1)) ∧
      (∀ x ∈ wordSquareClass w v, ∃ i ∈ Set.Icc 1 v.length, ∃ j ∈ Set.Icc 1 (wordClassIndex w v),
        x = wordClassElem v i j ∧
        f_v x = rauzySmallCircuit v (j * v.length + i - 1) ∧
        IsRauzySmallCircuit w (j * v.length + i - 1) (f_v x)) := by
  classical
  have hvp : v.IsPrimitive := (mem_wordPrimitiveFactors.mp hv).2
  have hex : ∀ x : wordSquareClass w v,
      ∃ p : ℕ × ℕ, 1 ≤ p.1 ∧ p.1 ≤ v.length ∧ 1 ≤ p.2 ∧ p.2 ≤ wordClassIndex w v ∧
        x.1 = wordClassElem v p.1 p.2 := fun x ↦ by
    obtain ⟨_, i, j, hi1, hil, hj1, hj_idx, hx⟩ :=
      (mem_wordSquareClass_iff_exists_wordClassElem hvp).mp x.2
    exact ⟨(i, j), hi1, hil, hj1, hj_idx, hx⟩
  choose param hparam using hex
  let f_v : List α → Graph (List α) (List α) := fun x ↦
    if hx : x ∈ wordSquareClass w v then
      let p := param ⟨x, hx⟩; rauzySmallCircuit v (p.2 * v.length + p.1 - 1)
    else ⊥
  refine ⟨f_v, fun x hx ↦ ?_, fun x hx y hy heq ↦ ?_, fun i hi j hj hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hp := hparam ⟨x, hx⟩
    exact ⟨(param ⟨x, hx⟩).1, ⟨hp.1, hp.2.1⟩, (param ⟨x, hx⟩).2, ⟨hp.2.2.1, hp.2.2.2.1⟩,
      by simp only [f_v, hx, ↓reduceDIte]⟩
  · have hpx := hparam ⟨x, hx⟩; have hpy := hparam ⟨y, hy⟩
    set p₁ := param ⟨x, hx⟩; set p₂ := param ⟨y, hy⟩
    have hf_eq : rauzySmallCircuit v (p₁.2 * v.length + p₁.1 - 1) =
        rauzySmallCircuit v (p₂.2 * v.length + p₂.1 - 1) := by
      simpa only [f_v, hx, hy, ↓reduceDIte, p₁, p₂] using heq
    have hl1 : v.length ≤ p₁.2 * v.length + p₁.1 - 1 := by
      have := Nat.mul_le_mul_right v.length hpx.2.2.1; omega
    have hl2 : v.length ≤ p₂.2 * v.length + p₂.1 - 1 := by
      have := Nat.mul_le_mul_right v.length hpy.2.2.1; omega
    have hr_eq : p₁.2 * v.length + p₁.1 - 1 = p₂.2 * v.length + p₂.1 - 1 :=
      ((rauzySmallCircuit_eq_iff hvp hvp hl1 hl2).mp hf_eq).2
    have hmul_eq : p₁.2 * v.length + p₁.1 = p₂.2 * v.length + p₂.1 := by omega
    have hj_eq : p₁.2 = p₂.2 := by
      rcases lt_trichotomy p₁.2 p₂.2 with hlt | heq' | hgt
      · have hstep := Nat.mul_le_mul_right v.length hlt; rw [Nat.succ_mul] at hstep; omega
      · exact heq'
      · have hstep := Nat.mul_le_mul_right v.length hgt; rw [Nat.succ_mul] at hstep; omega
    have hi_eq : p₁.1 = p₂.1 := by rw [hj_eq] at hmul_eq; omega
    exact hpx.2.2.2.2.trans (by rw [hi_eq, hj_eq]; exact hpy.2.2.2.2.symm)
  · have hp := hparam ⟨wordClassElem v i j, hx⟩
    obtain ⟨hi_eq, hj_eq⟩ :=
      wordClassElem_injOn hvp hp.1 hp.2.1 hi.1 hi.2 hp.2.2.1 hj.1 hp.2.2.2.2.symm
    simp only [f_v, hx, ↓reduceDIte, hi_eq, hj_eq]
  · have hp := hparam ⟨x, hx⟩
    have hsc := smallCircuit_of_two_le_wordClassIndex hv hidx hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    exact ⟨(param ⟨x, hx⟩).1, ⟨hp.1, hp.2.1⟩, (param ⟨x, hx⟩).2, ⟨hp.2.2.1, hp.2.2.2.1⟩,
      hp.2.2.2.2, by simp only [f_v, hx, ↓reduceDIte],
      by simpa only [f_v, hx, ↓reduceDIte] using hsc⟩

private lemma injective_rotate_wordPow_two {v : List α} (hv : v.IsPrimitive) :
    Function.Injective (fun j : Fin v.length ↦ (v.rotate j.1).wordPow 2) := fun j₁ j₂ heq ↦ by
  have hrot := ((hv.rotate j₁.1).eq_of_wordPow_eq_wordPow (hv.rotate j₂.1)
    (by omega) (by omega) heq).1
  have hnod := List.nodup_iff_injective_getElem.mp hv.nodup_map_range_rotate
  exact Fin.ext (congrArg (@Fin.val ((List.range v.length).map v.rotate).length)
    (@hnod ⟨j₁.1, by simp [j₁.2]⟩ ⟨j₂.1, by simp [j₂.2]⟩ (by simpa using hrot)))

private lemma wordSquareClass_eq_image_fin_of_wordClassIndex_eq_one {w v : List α}
    (hv : v.IsPrimitive) (hidx : wordClassIndex w v = 1) :
    let J : Set (Fin v.length) := {j : Fin v.length | (v.rotate j.1).wordPow 2 <:+: w}
    wordSquareClass w v = (fun j : Fin v.length ↦ (v.rotate j.1).wordPow 2) '' J := by
  intro J; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, J]
  refine ⟨fun hx ↦ ?_, fun ⟨j, hjw, hx⟩ ↦ hx ▸ (mem_wordSquareClass_of_isPrimitive hv).mpr
    ⟨hjw, v.rotate j.1, IsRotated.forall v j.1, 1, le_rfl, rfl⟩⟩
  obtain ⟨hxw, t, htv, n, hn, hx_eq⟩ := (mem_wordSquareClass_of_isPrimitive hv).mp hx
  obtain rfl : n = 1 := le_antisymm (hidx ▸ le_wordClassIndex hv htv (hx_eq ▸ hxw)) hn
  obtain ⟨d, hd⟩ := htv.symm
  have hrot : v.rotate (d % v.length) = t := by rw [rotate_mod, hd]
  exact ⟨⟨d % v.length, Nat.mod_lt d hv.length_pos⟩, by rwa [hrot, ← hx_eq], by rw [hrot, hx_eq]⟩

/-- When `v ∈ wordPrimitiveFactors w` and `wordClassIndex w v = 1`, the class cardinality
`(wordSquareClass w v).ncard` is at most `v.length`. -/
theorem ncard_wordSquareClass_le_length_of_wordClassIndex_eq_one {w v : List α}
    (hv : v ∈ wordPrimitiveFactors w) (hidx : wordClassIndex w v = 1) :
    (wordSquareClass w v).ncard ≤ v.length := by
  have hvp : v.IsPrimitive := (mem_wordPrimitiveFactors.mp hv).2
  have himg := wordSquareClass_eq_image_fin_of_wordClassIndex_eq_one (w := w) hvp hidx
  dsimp only at himg
  set J : Set (Fin v.length) := {j : Fin v.length | (v.rotate j.1).wordPow 2 <:+: w}
  rw [himg, Set.ncard_image_of_injective _ (injective_rotate_wordPow_two hvp)]
  exact (Set.ncard_le_ncard (Set.subset_univ J)).trans_eq (by simp)

/-- If `v ∈ wordPrimitiveFactors w`, `wordClassIndex w v = 1`, and
`1 ≤ i ≤ (wordSquareClass w v).ncard`, then `rauzySmallCircuit v (v.length + i - 1)` is a small
circuit of `w` at order `v.length + i - 1`. -/
theorem smallCircuit_of_wordClassIndex_eq_one {w v : List α} (hv : v ∈ wordPrimitiveFactors w)
    (hidx : wordClassIndex w v = 1) {i : ℕ} (hi1 : 1 ≤ i)
    (hit : i ≤ (wordSquareClass w v).ncard) :
    IsRauzySmallCircuit w (v.length + i - 1) (rauzySmallCircuit v (v.length + i - 1)) := by
  classical
  have hvp : v.IsPrimitive := (mem_wordPrimitiveFactors.mp hv).2
  rw [isRauzySmallCircuit_rauzySmallCircuit_iff hvp (by omega : v.length ≤ v.length + i - 1)]
  set J : Finset (Fin v.length) := Finset.univ.filter fun j ↦ (v.rotate j.1).wordPow 2 <:+: w
  have hcard_J : J.card = (wordSquareClass w v).ncard := by
    have himg := wordSquareClass_eq_image_fin_of_wordClassIndex_eq_one (w := w) hvp hidx
    dsimp only at himg
    have hJ : {j : Fin v.length | (v.rotate j.1).wordPow 2 <:+: w} = (J : Set (Fin v.length)) := by
      ext j; simp [J]
    rw [hJ] at himg
    rw [himg, Set.ncard_image_of_injective _ (injective_rotate_wordPow_two hvp),
      Set.ncard_coe_finset]
  intro p hpv
  obtain ⟨d, hd⟩ := hpv.symm
  let A : Finset (Fin v.length) := (Finset.Ico 1 i).image fun s ↦
    ⟨(d % v.length + s) % v.length, Nat.mod_lt _ hvp.length_pos⟩
  have hA_card : A.card < J.card := by
    have hle : A.card ≤ (Finset.Ico 1 i).card := Finset.card_image_le
    rw [Nat.card_Ico] at hle; rw [hcard_J]; omega
  obtain ⟨j, hjJ, hjA⟩ := Finset.not_subset.mp
    (fun hsub ↦ not_lt_of_ge (Finset.card_le_card hsub) hA_card)
  have havoid : ∀ s, 1 ≤ s → s < i → (d % v.length + s) % v.length ≠ j.1 % v.length :=
    fun s hs1 hsi heq ↦ hjA (Finset.mem_image.mpr
      ⟨s, Finset.mem_Ico.mpr ⟨hs1, hsi⟩, Fin.ext (by dsimp; rw [heq, Nat.mod_eq_of_lt j.2])⟩)
  rw [show p = v.rotate (d % v.length) by rw [rotate_mod, hd],
    show v.length + i - 1 + 1 = v.length + i by omega]
  exact (periodicPrefix_rotate_isInfix_rotate_wordPow_two hvp.ne_nil (d % v.length) j.1
    havoid).trans (Finset.mem_filter.mp hjJ).2

/-- When `v ∈ wordPrimitiveFactors w` and `wordClassIndex w v = 1`, there exists a bijection `f_v`
from `wordSquareClass w v` onto
`{rauzySmallCircuit v (v.length + i - 1) | i ∈ Set.Icc 1 (wordSquareClass w v).ncard}` mapping
every square in `wordSquareClass w v` to a small circuit of `w`. -/
theorem exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one {w v : List α}
    (hv : v ∈ wordPrimitiveFactors w) (hidx : wordClassIndex w v = 1) :
    ∃ f_v : List α → Graph (List α) (List α),
      Set.BijOn f_v (wordSquareClass w v)
        {rauzySmallCircuit v (v.length + i - 1) | i ∈ Set.Icc 1 (wordSquareClass w v).ncard} ∧
      ∀ x ∈ wordSquareClass w v, ∃ i ∈ Set.Icc 1 (wordSquareClass w v).ncard,
        f_v x = rauzySmallCircuit v (v.length + i - 1) ∧
        IsRauzySmallCircuit w (v.length + i - 1) (f_v x) := by
  classical
  have hvp : v.IsPrimitive := (mem_wordPrimitiveFactors.mp hv).2
  set t := (wordSquareClass w v).ncard
  have : Finite (wordSquareClass w v) := (finite_wordSquareClass w v).to_subtype
  let eqv : wordSquareClass w v ≃ Fin t :=
    Finite.equivFinOfCardEq (Set.ncard_def (wordSquareClass w v))
  let f_v : List α → Graph (List α) (List α) := fun x ↦
    if hx : x ∈ wordSquareClass w v then
      rauzySmallCircuit v (v.length + ((eqv ⟨x, hx⟩).1 + 1) - 1)
    else ⊥
  refine ⟨f_v, ⟨fun x hx ↦ ?_, fun x hx y hy heq ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩
  · exact ⟨(eqv ⟨x, hx⟩).1 + 1, ⟨Nat.succ_pos _, (eqv ⟨x, hx⟩).2⟩,
      by simp only [f_v, hx, ↓reduceDIte]⟩
  · have heq' : rauzySmallCircuit v (v.length + ((eqv ⟨x, hx⟩).1 + 1) - 1) =
        rauzySmallCircuit v (v.length + ((eqv ⟨y, hy⟩).1 + 1) - 1) := by
      simpa only [f_v, hx, hy, ↓reduceDIte] using heq
    have hidx_eq : v.length + ((eqv ⟨x, hx⟩).1 + 1) - 1 =
        v.length + ((eqv ⟨y, hy⟩).1 + 1) - 1 :=
      ((rauzySmallCircuit_eq_iff hvp hvp (by omega) (by omega)).mp heq').2
    have hval : (eqv ⟨x, hx⟩).1 = (eqv ⟨y, hy⟩).1 := by omega
    exact congrArg Subtype.val (eqv.injective (Fin.ext hval))
  · rintro C ⟨i, ⟨hi1, hit⟩, rfl⟩
    let x := eqv.symm ⟨i - 1, by omega⟩
    have hx : x.1 ∈ wordSquareClass w v := x.2
    have hik : (eqv ⟨x.1, hx⟩).1 + 1 = i := by
      simp only [x, Subtype.coe_eta, Equiv.apply_symm_apply]; omega
    exact ⟨x.1, hx, by simp only [f_v, hx, ↓reduceDIte, hik]⟩
  · exact ⟨(eqv ⟨x, hx⟩).1 + 1, ⟨Nat.succ_pos _, (eqv ⟨x, hx⟩).2⟩,
      by simp only [f_v, hx, ↓reduceDIte], by
        simp only [f_v, hx, ↓reduceDIte]
        exact smallCircuit_of_wordClassIndex_eq_one hv hidx (Nat.succ_pos _) (eqv ⟨x, hx⟩).2⟩

end ClassInjections

/-! ### 4. Global Injection from Nonempty Squares to Small Circuits and Main Bound -/

section MainTheorem

variable {α : Type*}

private def isRotatedSetoid (α : Type*) : Setoid (List α) where
  r := (· ~r ·)
  iseqv := ⟨IsRotated.refl, IsRotated.symm, IsRotated.trans⟩
private noncomputable def rotatedRep (p : List α) : List α :=
  (Quotient.mk (isRotatedSetoid α) p).out
private lemma rotatedRep_isRotated (p : List α) : rotatedRep p ~r p :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (isRotatedSetoid α) p))
private lemma rotatedRep_congr {p q : List α} (h : p ~r q) : rotatedRep p = rotatedRep q := by
  simp only [rotatedRep]; rw [Quotient.sound h]

private lemma class_local_inj {w v : List α} (hv : v.IsPrimitive)
    (hne : (wordSquareClass w v).Nonempty) :
    ∃ f_v : List α → Graph (List α) (List α),
      Set.InjOn f_v (wordSquareClass w v) ∧
      ∀ x ∈ wordSquareClass w v, ∃ r : ℕ, v.length ≤ r ∧ f_v x = rauzySmallCircuit v r ∧
        IsRauzySmallCircuit w r (f_v x) := by
  have hv_fac := mem_wordPrimitiveFactors_of_nonempty_wordSquareClass hv hne
  rcases eq_or_lt_of_le (one_le_wordClassIndex_of_nonempty hv hne) with h1 | hgt1
  · obtain ⟨f_v, ⟨_, hinj, _⟩, hprops⟩ :=
      exists_bijOn_wordSquareClass_of_wordClassIndex_eq_one hv_fac h1.symm
    refine ⟨f_v, hinj, fun x hx ↦ ?_⟩
    obtain ⟨i, ⟨hi1, _⟩, hfx, hsc⟩ := hprops x hx
    exact ⟨v.length + i - 1, by omega, hfx, hsc⟩
  · obtain ⟨f_v, _, hinj, _, hprops⟩ :=
      exists_injOn_wordSquareClass_of_two_le_wordClassIndex hv_fac hgt1
    refine ⟨f_v, hinj, fun x hx ↦ ?_⟩
    obtain ⟨i, ⟨hi1, _⟩, j, ⟨hj1, _⟩, _, hfx, hsc⟩ := hprops x hx
    have := Nat.mul_le_mul_right v.length hj1
    exact ⟨j * v.length + i - 1, by omega, hfx, hsc⟩

/-- For every finite word `w`, there exists an injective function `f` mapping
`wordNonemptySquares w` into `rauzyTotalSmallCircuits w`. -/
theorem exists_injOn_wordNonemptySquares_rauzyTotalSmallCircuits (w : List α) :
    ∃ f : List α → Graph (List α) (List α),
      Set.MapsTo f (wordNonemptySquares w) (rauzyTotalSmallCircuits w) ∧
        Set.InjOn f (wordNonemptySquares w) := by
  classical
  have hex_cls : ∀ p : {v : List α // v.IsPrimitive ∧ (wordSquareClass w v).Nonempty},
      ∃ f_v : List α → Graph (List α) (List α),
        Set.InjOn f_v (wordSquareClass w p.1) ∧
        ∀ x ∈ wordSquareClass w p.1, ∃ r : ℕ, p.1.length ≤ r ∧ f_v x = rauzySmallCircuit p.1 r ∧
          IsRauzySmallCircuit w r (f_v x) := fun p ↦ class_local_inj p.2.1 p.2.2
  choose f_cls hf_inj hf_mem using hex_cls
  have hex_rep : ∀ x : wordNonemptySquares w,
      ∃ v : List α, v.IsPrimitive ∧ x.1 ∈ wordSquareClass w v := fun x ↦ by
    obtain ⟨v, hv, hxv⟩ := exists_wordPrimitiveFactors_mem_wordSquareClass x.2
    exact ⟨v, (mem_wordPrimitiveFactors.mp hv).2, hxv⟩
  let clsRep : List α → List α := fun x ↦
    if hx : x ∈ wordNonemptySquares w then rotatedRep (Classical.choose (hex_rep ⟨x, hx⟩)) else []
  have hclsRep_spec : ∀ {x : List α} (hx : x ∈ wordNonemptySquares w),
      (clsRep x).IsPrimitive ∧ x ∈ wordSquareClass w (clsRep x) := fun {x} hx ↦ by
    set v₀ := Classical.choose (hex_rep ⟨x, hx⟩)
    have hv₀ := Classical.choose_spec (hex_rep ⟨x, hx⟩)
    have hrot := rotatedRep_isRotated v₀
    have hcls : clsRep x = rotatedRep v₀ := by simp only [clsRep, hx, ↓reduceDIte]; rfl
    rw [hcls]
    exact ⟨hv₀.1.isRotated hrot.symm, (wordSquareClass_congr_isRotated w hrot).symm ▸ hv₀.2⟩
  let f : List α → Graph (List α) (List α) := fun x ↦
    if hx : x ∈ wordNonemptySquares w then
      f_cls ⟨clsRep x, (hclsRep_spec hx).1, ⟨x, (hclsRep_spec hx).2⟩⟩ x
    else ⊥
  refine ⟨f, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hx_spec := hclsRep_spec hx
    obtain ⟨r, _, _, hsc⟩ := hf_mem ⟨clsRep x, hx_spec.1, ⟨x, hx_spec.2⟩⟩ x hx_spec.2
    have hfx' : f x = f_cls ⟨clsRep x, hx_spec.1, ⟨x, hx_spec.2⟩⟩ x := by
      simp only [f, hx, ↓reduceDIte]
    exact mem_rauzyTotalSmallCircuits.mpr ⟨r, hfx' ▸ hsc⟩
  · have hx_spec := hclsRep_spec hx; have hy_spec := hclsRep_spec hy
    set vx := clsRep x; set vy := clsRep y
    obtain ⟨rx, hrx_le, hfx_eq, _⟩ := hf_mem ⟨vx, hx_spec.1, ⟨x, hx_spec.2⟩⟩ x hx_spec.2
    obtain ⟨ry, hry_le, hfy_eq, _⟩ := hf_mem ⟨vy, hy_spec.1, ⟨y, hy_spec.2⟩⟩ y hy_spec.2
    have hfx' : f x = rauzySmallCircuit vx rx := by simpa only [f, hx, ↓reduceDIte] using hfx_eq
    have hfy' : f y = rauzySmallCircuit vy ry := by simpa only [f, hy, ↓reduceDIte] using hfy_eq
    have hrot : vx ~r vy := ((rauzySmallCircuit_eq_iff hx_spec.1 hy_spec.1 hrx_le hry_le).mp
      (hfx'.symm.trans (hxy.trans hfy'))).1
    have hveq : vx = vy := by
      have hcx : vx = rotatedRep (Classical.choose (hex_rep ⟨x, hx⟩)) := by
        simp only [vx, clsRep, hx, ↓reduceDIte]
      have hcy : vy = rotatedRep (Classical.choose (hex_rep ⟨y, hy⟩)) := by
        simp only [vy, clsRep, hy, ↓reduceDIte]
      rw [hcx, hcy] at hrot ⊢
      exact rotatedRep_congr
        ((rotatedRep_isRotated _).symm.trans (hrot.trans (rotatedRep_isRotated _)))
    have hy_in_vx : y ∈ wordSquareClass w vx := by rw [hveq]; exact hy_spec.2
    have hsub_eq :
        (⟨vy, hy_spec.1, ⟨y, hy_spec.2⟩⟩ :
          {v : List α // v.IsPrimitive ∧ (wordSquareClass w v).Nonempty}) =
        ⟨vx, hx_spec.1, ⟨x, hx_spec.2⟩⟩ := Subtype.ext hveq.symm
    have hpx_val : f x = f_cls ⟨vx, hx_spec.1, ⟨x, hx_spec.2⟩⟩ x := by
      simp only [f, hx, ↓reduceDIte]; rfl
    have hpy_val : f y = f_cls ⟨vx, hx_spec.1, ⟨x, hx_spec.2⟩⟩ y :=
      (by simp only [f, hy, ↓reduceDIte]; rfl : f y = f_cls ⟨vy, hy_spec.1, ⟨y, hy_spec.2⟩⟩ y)
        |>.trans (congrArg (fun p ↦ f_cls p y) hsub_eq)
    exact hf_inj ⟨vx, hx_spec.1, ⟨x, hx_spec.2⟩⟩ hx_spec.2 hy_in_vx
      (hpx_val.symm.trans (hxy.trans hpy_val))

/-- The number of distinct nonempty squares of `w` never exceeds
`(rauzyTotalSmallCircuits w).ncard`. -/
theorem wordNonemptySquares_ncard_le_totalSmallCircuits (w : List α) :
    (wordNonemptySquares w).ncard ≤ (rauzyTotalSmallCircuits w).ncard := by
  obtain ⟨f, hmaps, hinj⟩ := exists_injOn_wordNonemptySquares_rauzyTotalSmallCircuits w
  exact Set.ncard_le_ncard_of_injOn f hmaps hinj (finite_rauzyTotalSmallCircuits w)

/-- For any finite word `w`, `wordSquareCount w ≤ w.length - (wordAlphabet w).ncard + 1`. -/
theorem wordSquareCount_le (w : List α) :
    wordSquareCount w ≤ w.length - (wordAlphabet w).ncard + 1 := by
  rw [wordSquareCount_eq_wordNonemptySquares_ncard_add_one]
  exact Nat.add_le_add_right
    ((wordNonemptySquares_ncard_le_totalSmallCircuits w).trans
      (rauzyTotalSmallCircuits_ncard_le w)) 1

/-- Integer square-count bound
`(wordSquareCount w : ℤ) ≤ (w.length : ℤ) - ((wordAlphabet w).ncard : ℤ) + 1`. -/
theorem wordSquareCount_le_int (w : List α) :
    (wordSquareCount w : ℤ) ≤ (w.length : ℤ) - ((wordAlphabet w).ncard : ℤ) + 1 := by
  have h1 := wordSquareCount_le w; have h2 := wordAlphabet_ncard_le_length w; omega

/-- Over a decidable alphabet, `wordSquareCount w ≤ w.length - w.toFinset.card + 1`. -/
theorem wordSquareCount_le_card_toFinset [DecidableEq α] (w : List α) :
    wordSquareCount w ≤ w.length - w.toFinset.card + 1 := by
  simpa [wordAlphabet_ncard_eq_card_toFinset] using wordSquareCount_le w

/-- Distinct nonempty squares of `w` satisfy
`(wordNonemptySquares w).ncard ≤ w.length - (wordAlphabet w).ncard`. -/
theorem wordNonemptySquares_ncard_le_sub (w : List α) :
    (wordNonemptySquares w).ncard ≤ w.length - (wordAlphabet w).ncard :=
  (wordNonemptySquares_ncard_le_totalSmallCircuits w).trans (rauzyTotalSmallCircuits_ncard_le w)

/-- Fraenkel–Simpson bound: `(wordNonemptySquares w).ncard ≤ w.length` for any finite word `w`. -/
theorem wordNonemptySquares_ncard_le_length (w : List α) :
    (wordNonemptySquares w).ncard ≤ w.length :=
  (wordNonemptySquares_ncard_le_sub w).trans (Nat.sub_le _ _)

/-- Total square complexity bound `wordSquareCount w ≤ w.length + 1` for a finite word `w`. -/
theorem wordSquareCount_le_length_add_one (w : List α) :
    wordSquareCount w ≤ w.length + 1 := by
  rw [wordSquareCount_eq_wordNonemptySquares_ncard_add_one]
  exact Nat.add_le_add_right (wordNonemptySquares_ncard_le_length w) 1

end MainTheorem

end Papers.arxiv_2204_10204

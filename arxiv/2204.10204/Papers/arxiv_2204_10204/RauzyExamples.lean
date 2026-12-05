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

/-!
# Worked Rauzy-Graph and Small-Circuit Examples

Formalizes the concrete Rauzy-graph examples, TikZ diagram verifications, maximal-edge and
Circuit Arrangement Order computations, cycle-vector linear independence witnesses, and printed
word erratum disproof of Section 3 (`Rauzy graph and small circuits`) of S. Brlek and S. Li,
*"On the number of squares in a finite word"* (`arXiv:2204.10204v2`,
`number-of-squares-2.tex:23-87` and `116-171`) under standard Lean
axioms.

## Main declarations

* Binary word `u = aababa` (`false = a`, `true = b`):
  `Papers.arxiv_2204_10204.ex1Word`, `Papers.arxiv_2204_10204.ex1Word_def`,
  `Papers.arxiv_2204_10204.ex1Word_rauzyGraph_sets`,
  `Papers.arxiv_2204_10204.ex1Word_smallCircuits`,
  `Papers.arxiv_2204_10204.ex1Word_rauzyTotalSmallCircuits`,
  `Papers.arxiv_2204_10204.ex1Word_nonSmall_directedCircuit`.
* Binary words `abaaabaabaaaba` (printed 14-letter word) vs `abaaaabaabaaaba` (corrected 15-letter
  word, encoded with `false = b < true = a` so `b ≺ a` agrees with `Bool`'s `LinearOrder`):
  `Papers.arxiv_2204_10204.ex2PrintedWord`, `Papers.arxiv_2204_10204.ex2PrintedWord_def`,
  `Papers.arxiv_2204_10204.ex2PrintedWord_erratum`,
  `Papers.arxiv_2204_10204.ex2Word`, `Papers.arxiv_2204_10204.ex2Word_def`,
  `Papers.arxiv_2204_10204.ex2Word_rauzyGraph_five`,
  `Papers.arxiv_2204_10204.ex2Word_smallCircuits`,
  `Papers.arxiv_2204_10204.ex2Word_maxEdges_and_cao`,
  `Papers.arxiv_2204_10204.ex2Word_linearIndependent`.

## Source correspondence

Corresponds to `number-of-squares-2.tex`:
* Section 3 first example (`number-of-squares-2.tex:23-87`) — `ex1Word`,
  `ex1Word_rauzyGraph_sets`, `ex1Word_smallCircuits`, `ex1Word_rauzyTotalSmallCircuits`,
  `ex1Word_nonSmall_directedCircuit`.
* Section 3 second example (`number-of-squares-2.tex:116-171`) — `ex2PrintedWord`,
  `ex2PrintedWord_erratum`, `ex2Word`, `ex2Word_rauzyGraph_five`, `ex2Word_smallCircuits`,
  `ex2Word_maxEdges_and_cao`, `ex2Word_linearIndependent`.

## Formalization Notes

In `number-of-squares-2.tex:117-170`, the text prints the 14-letter word $v = abaaabaabaaaba$,
which contains at most three consecutive $a$'s and therefore lacks the factor $aaaaba$ and the
small circuit $C(aaaab, 5)$ shown in the TikZ diagram of $\Gamma_5(v)$, yielding only $2$ small
circuits ($C(aaab, 5)$ and $C(aab, 5)$); see `ex2PrintedWord_erratum`. Inserting the missing fourth
$a$ yields the 15-letter word $abaaaabaabaaaba$ (`ex2Word`), whose order-$5$ Rauzy graph matches
every vertex and directed edge of the TikZ diagram and has all $3$ small circuits; see
`ex2Word_rauzyGraph_five`, `ex2Word_smallCircuits`, `ex2Word_maxEdges_and_cao`, and
`ex2Word_linearIndependent`.
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Decidable Reflection Helpers for Concrete Words -/

section DecidableHelpers

private def isPrimitiveBool {α : Type*} [DecidableEq α] (w : List α) : Bool :=
  !w.isEmpty && (List.range w.length).all fun d ↦ d == 0 || w.rotate d != w

private lemma isPrimitive_iff_isPrimitiveBool {α : Type*} [DecidableEq α] {w : List α} :
    w.IsPrimitive ↔ isPrimitiveBool w = true := by
  rw [isPrimitive_iff]
  simp only [isPrimitiveBool, Bool.and_eq_true, Bool.not_eq_true', isEmpty_eq_false_iff,
    ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine and_congr_right fun _ ↦ ⟨fun h d hd ↦ ?_, fun h d hd0 hdl ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Or.inl rfl
    · exact Or.inr (h d hd0 hd)
  · exact fun hrot ↦ (h d hdl).elim (fun h0 ↦ by omega) (fun hne ↦ hne hrot)

private lemma isRotated_iff_exists_fin {α : Type*} {q p : List α} (hq : q ≠ []) :
    p ~r q ↔ ∃ d : Fin q.length, p = q.rotate d.1 :=
  ⟨fun hp ↦ by
    obtain ⟨d, hd⟩ := hp.symm
    exact ⟨⟨d % q.length, Nat.mod_lt d (length_pos_of_ne_nil hq)⟩, by rw [rotate_mod, hd]⟩,
    fun ⟨d, hp⟩ ↦ hp ▸ IsRotated.forall q d.1⟩

private lemma forall_isRotated_iff_fin {α : Type*} {q : List α} (hq : q ≠ [])
    {P : List α → Prop} :
    (∀ p : List α, p ~r q → P p) ↔ ∀ d : Fin q.length, P (q.rotate d.1) :=
  ⟨fun h d ↦ h _ (IsRotated.forall q d.1),
    fun h p hp ↦ by obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hq).mp hp; exact h d⟩

private def isRotatedBool {α : Type*} [DecidableEq α] (q s : List α) : Bool :=
  q.length == s.length && (List.range s.length).any fun d ↦ s.rotate d == q

private lemma isRotated_of_isRotatedBool {α : Type*} [DecidableEq α] {q s : List α}
    (h : isRotatedBool q s = true) : q ~r s := by
  simp only [isRotatedBool, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  obtain ⟨_, d, _, rfl⟩ := h; exact IsRotated.forall s d

private lemma isRauzySmallCircuit_canonical_iff_fin {α : Type*} [DecidableEq α]
    {w q : List α} {r : ℕ} (hq : q.IsPrimitive) (hr : q.length ≤ r) :
    IsRauzySmallCircuit w r (rauzySmallCircuit q r) ↔
      (List.range q.length).all
        (fun d ↦ decide ((q.rotate d).periodicPrefix (r + 1) <:+: w)) = true := by
  rw [isRauzySmallCircuit_rauzySmallCircuit_iff hq hr, forall_isRotated_iff_fin hq.ne_nil]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h d hd ↦ h ⟨d, hd⟩, fun h d ↦ h d.1 d.2⟩

private def smallCircuitSeeds {α : Type*} [DecidableEq α] (w : List α) (r : ℕ) :
    List (List α) :=
  ((List.range (w.length - r)).map fun i ↦ (w.drop i).take (r + 1)).flatMap fun e ↦
    ((List.range r).map (· + 1)).filterMap fun l ↦
      let q := e.take l
      if q.periodicPrefix (r + 1) == e && isPrimitiveBool q &&
          (List.range l).all fun d ↦ decide ((q.rotate d).periodicPrefix (r + 1) <:+: w)
      then some q else none

private lemma isRauzySmallCircuit_of_mem_smallCircuitSeeds {α : Type*} [DecidableEq α]
    {w q : List α} {r : ℕ} (hq : q ∈ smallCircuitSeeds w r) :
    q.IsPrimitive ∧ q.length ≤ r ∧ IsRauzySmallCircuit w r (rauzySmallCircuit q r) := by
  simp only [smallCircuitSeeds, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filterMap] at hq
  rcases hq with ⟨e, ⟨i, hi, rfl⟩, l, ⟨k, hk, rfl⟩, hcond⟩
  split_ifs at hcond with hif; cases hcond
  have helen : ((w.drop i).take (r + 1)).length = r + 1 := by
    simp [length_take, length_drop]; omega
  have hqlen : (((w.drop i).take (r + 1)).take (k + 1)).length = k + 1 := by
    simp [length_take, helen]; omega
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hif
  have hqp := isPrimitive_iff_isPrimitiveBool.mpr hif.1.2
  have hqr : (((w.drop i).take (r + 1)).take (k + 1)).length ≤ r := by omega
  refine ⟨hqp, hqr, (isRauzySmallCircuit_canonical_iff_fin hqp hqr).mpr ?_⟩
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, hqlen]; exact hif.2

private lemma exists_mem_smallCircuitSeeds_of_isRauzySmallCircuit {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) :
    ∃ q ∈ smallCircuitSeeds w r, C = rauzySmallCircuit q r := by
  have hrw : r < w.length := by
    by_contra hle; exact not_isRauzySmallCircuit_of_length_le (Nat.le_of_not_lt hle) C hC
  obtain ⟨q, hq, hqr, hsub, rfl⟩ := isRauzySmallCircuit_iff_exists_rauzySmallCircuit.mp hC
  obtain ⟨i, hi, hei⟩ := mem_subwordSet_iff_exists_take_drop.mp
    ((mem_subwordSet (r + 1) w _).mpr ⟨hsub q (IsRotated.refl q),
      length_periodicPrefix hq.ne_nil _⟩)
  have hq_take : (q.periodicPrefix (r + 1)).take q.length = q := by
    have hpre := periodicPrefix_isPrefix_of_le q (show q.length ≤ r + 1 by omega)
    rw [← Nat.one_mul q.length, periodicPrefix_mul_length, wordPow_one] at hpre
    exact (prefix_iff_eq_take.mp hpre).symm
  refine ⟨q, ?_, rfl⟩
  simp only [smallCircuitSeeds, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filterMap]
  refine ⟨(w.drop i).take (r + 1), ⟨i, by omega, rfl⟩, q.length,
    ⟨q.length - 1, by have := hq.length_pos; omega, by have := hq.length_pos; omega⟩, ?_⟩
  have htake : ((w.drop i).take (r + 1)).take q.length = q := by rw [hei, hq_take]
  have hcond : (q.periodicPrefix (r + 1) == (w.drop i).take (r + 1) && isPrimitiveBool q &&
      (List.range q.length).all
        fun d ↦ decide ((q.rotate d).periodicPrefix (r + 1) <:+: w)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨hei.symm, isPrimitive_iff_isPrimitiveBool.mp hq⟩,
      fun d _ ↦ hsub (q.rotate d) (IsRotated.forall q d)⟩
  simp only [htake, hcond, ↓reduceIte]

private def matchSeedsUpToRot {α : Type*} [DecidableEq α]
    (found target : List (List α)) : Bool :=
  found.all (fun q ↦ target.any fun s ↦ isRotatedBool q s) && target.all (· ∈ found)

private lemma rauzySmallCircuitSet_eq_image_of_matchSeeds {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {target : List (List α)}
    (hmatch : matchSeedsUpToRot (smallCircuitSeeds w r) target = true) :
    rauzySmallCircuitSet w r =
      {C : Graph (List α) (List α) | ∃ s ∈ target, C = rauzySmallCircuit s r} := by
  ext C; rw [mem_rauzySmallCircuitSet]; simp only [Set.mem_ofPred_eq]
  simp only [matchSeedsUpToRot, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hmatch
  refine ⟨fun hC ↦ ?_, fun ⟨s, hs_mem, hCs⟩ ↦
    hCs ▸ (isRauzySmallCircuit_of_mem_smallCircuitSeeds (hmatch.2 s hs_mem)).2.2⟩
  obtain ⟨q, hq_mem, rfl⟩ := exists_mem_smallCircuitSeeds_of_isRauzySmallCircuit hC
  obtain ⟨s, hs_mem, hqs⟩ := hmatch.1 q hq_mem
  exact ⟨s, hs_mem, rauzySmallCircuit_congr_isRotated (isRotated_of_isRotatedBool hqs) r⟩

private lemma rauzySmallCircuitSet_eq_empty_of_Ico {α : Type*} [DecidableEq α]
    {w : List α} {a b : ℕ}
    (h : ((List.range (b - a)).map (· + a)).all
      (fun r ↦ (smallCircuitSeeds w r).isEmpty) = true)
    {r : ℕ} (ha : a ≤ r) (hb : r < b) : rauzySmallCircuitSet w r = ∅ := by
  ext C; simp only [mem_rauzySmallCircuitSet, Set.mem_empty_iff_false, iff_false]; intro hC
  obtain ⟨q, hq, _⟩ := exists_mem_smallCircuitSeeds_of_isRauzySmallCircuit hC
  simp only [List.all_eq_true, List.mem_map, List.mem_range, List.isEmpty_iff] at h
  simp [h r ⟨r - a, by omega, by omega⟩] at hq

private lemma rauzySmallCircuit_ne_of_length_ne {α : Type*} {p q : List α}
    (hp : p.IsPrimitive) (hq : q.IsPrimitive) {r : ℕ} (hpr : p.length ≤ r) (hqr : q.length ≤ r)
    (hne : p.length ≠ q.length) : rauzySmallCircuit p r ≠ rauzySmallCircuit q r := fun h ↦
  hne (by rw [← ncard_vertexSet_rauzySmallCircuit hp hpr,
    ← ncard_vertexSet_rauzySmallCircuit hq hqr, h])

private def subwordList {α : Type*} (w : List α) (r : ℕ) : List (List α) :=
  (List.range (w.length + 1 - r)).map fun i ↦ (w.drop i).take r

private lemma subwordSet_eq_of_list {α : Type*} [DecidableEq α]
    {w : List α} {m : ℕ} {T : List (List α)}
    (h : ((subwordList w m).all (· ∈ T) && T.all (· ∈ subwordList w m)) = true) :
    (w.subwordSet m : Set (List α)) = {x : List α | x ∈ T} := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext x; simp only [Finset.mem_coe, Set.mem_ofPred_eq, mem_subwordSet_iff_exists_take_drop,
    ← List.mem_range, ← List.mem_map]; exact ⟨h.1 x, h.2 x⟩

private lemma vertexSet_rauzyGraph_eq_of_list {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {T : List (List α)}
    (h : ((subwordList w r).all (· ∈ T) && T.all (· ∈ subwordList w r)) = true) :
    V(w.rauzyGraph r) = {v : List α | v ∈ T} :=
  (vertexSet_rauzyGraph_eq_subwordSet w r).trans (subwordSet_eq_of_list h)

private lemma edgeSet_rauzyGraph_eq_of_list {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {T : List (List α)}
    (h : ((subwordList w (r + 1)).all (· ∈ T) && T.all (· ∈ subwordList w (r + 1))) = true) :
    E(w.rauzyGraph r) = {e : List α | e ∈ T} :=
  (edgeSet_rauzyGraph_eq_subwordSet w r).trans (subwordSet_eq_of_list h)

private lemma periodicPrefix_set_eq_of_list {α : Type*} [DecidableEq α]
    {q : List α} (hq : q ≠ []) {m : ℕ} {T : List (List α)}
    (h : (((List.range q.length).map fun d ↦ (q.rotate d).periodicPrefix m).all (· ∈ T) &&
      T.all (· ∈ (List.range q.length).map fun d ↦ (q.rotate d).periodicPrefix m)) = true) :
    {x : List α | ∃ p : List α, p ~r q ∧ x = p.periodicPrefix m} = {x : List α | x ∈ T} := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext x; simp only [Set.mem_ofPred_eq]; refine ⟨?_, fun hxT ↦ ?_⟩
  · rintro ⟨p, hpq, rfl⟩; obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hq).mp hpq
    exact h.1 _ (List.mem_map.mpr ⟨d.1, List.mem_range.mpr d.2, rfl⟩)
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp (h.2 x hxT); exact ⟨q.rotate d, IsRotated.forall q d, rfl⟩

private lemma vertexSet_rauzySmallCircuit_eq_of_list {α : Type*} [DecidableEq α]
    {q : List α} (hq : q ≠ []) {r : ℕ} {T : List (List α)}
    (h : (((List.range q.length).map fun d ↦ (q.rotate d).periodicPrefix r).all (· ∈ T) &&
      T.all (· ∈ (List.range q.length).map fun d ↦ (q.rotate d).periodicPrefix r)) = true) :
    V(rauzySmallCircuit q r) = {v : List α | v ∈ T} :=
  (Set.ext fun _ ↦ mem_vertexSet_rauzySmallCircuit_iff hq).trans
    (periodicPrefix_set_eq_of_list hq h)

private lemma edgeSet_rauzySmallCircuit_eq_of_list {α : Type*} [DecidableEq α]
    {q : List α} (hq : q ≠ []) {r : ℕ} {T : List (List α)}
    (h : (((List.range q.length).map fun d ↦ (q.rotate d).periodicPrefix (r + 1)).all (· ∈ T) &&
      T.all (· ∈ (List.range q.length).map fun d ↦
        (q.rotate d).periodicPrefix (r + 1))) = true) :
    E(rauzySmallCircuit q r) = {e : List α | e ∈ T} :=
  (Set.ext fun _ ↦ mem_edgeSet_rauzySmallCircuit_iff hq).trans
    (periodicPrefix_set_eq_of_list hq h)

private lemma mem_edgeSet_rauzySmallCircuit_iff_any {α : Type*} [DecidableEq α]
    {q : List α} (hq : q ≠ []) {r : ℕ} {e : List α} :
    e ∈ E(rauzySmallCircuit q r) ↔
      ((List.range q.length).any fun d ↦ (q.rotate d).periodicPrefix (r + 1) == e) = true := by
  rw [mem_edgeSet_rauzySmallCircuit_iff hq]
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨p, hpq, he⟩ ↦ ?_, fun ⟨d, _, he⟩ ↦ ⟨q.rotate d, IsRotated.forall q d, he.symm⟩⟩
  obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hq).mp hpq; exact ⟨d.1, d.2, he.symm⟩

private lemma rauzyMaxEdge_eq_of_all_le {α : Type*} [LinearOrder α]
    {w q e : List α} {r : ℕ} (hq : q.IsPrimitive)
    (hsc : IsRauzySmallCircuit w r (rauzySmallCircuit q r))
    (he : e ∈ E(rauzySmallCircuit q r))
    (hle : ((List.range q.length).all fun d ↦
      decide ((q.rotate d).periodicPrefix (r + 1) ≤ e)) = true) :
    rauzyMaxEdge (rauzySmallCircuit q r) = e := by
  rw [rauzyMaxEdge_eq_iff hsc.isRauzyDirectedCircuit.finite_edgeSet
    hsc.isRauzyDirectedCircuit.edgeSet_nonempty, isMaxLexEdge_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hle
  refine ⟨he, fun e' he' ↦ ?_⟩
  obtain ⟨p, hpq, rfl⟩ := (mem_edgeSet_rauzySmallCircuit_iff hq.ne_nil).mp he'
  obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hq.ne_nil).mp hpq
  exact hle d.1 d.2

end DecidableHelpers

/-! ### 2. Binary Witness `aababa` -/

section Example1

/-- The 6-letter binary word `aababa`, encoded over `Bool` by `false = a` and `true = b`. -/
def ex1Word : List Bool := [false, false, true, false, true, false]

/-- Unfolding characterization of `ex1Word`. -/
theorem ex1Word_def : ex1Word = [false, false, true, false, true, false] := by rfl

/-- Exact vertex and edge sets of the Rauzy graphs of orders `1`, `2`, and `3` of
`ex1Word = aababa` (`false = a`, `true = b`):
`Γ_1` has `V = {a, b}` and `E = {aa, ab, ba}`;
`Γ_2` has `V = {aa, ab, ba}` and `E = {aab, aba, bab}`;
`Γ_3` has `V = {aab, aba, bab}` and `E = {aaba, abab, baba}`. -/
theorem ex1Word_rauzyGraph_sets :
    V(ex1Word.rauzyGraph 1) = {[false], [true]} ∧
    E(ex1Word.rauzyGraph 1) = {[false, false], [false, true], [true, false]} ∧
    V(ex1Word.rauzyGraph 2) = {[false, false], [false, true], [true, false]} ∧
    E(ex1Word.rauzyGraph 2) = {[false, false, true], [false, true, false], [true, false, true]} ∧
    V(ex1Word.rauzyGraph 3) = {[false, false, true], [false, true, false], [true, false, true]} ∧
    E(ex1Word.rauzyGraph 3) =
      {[false, false, true, false], [false, true, false, true], [true, false, true, false]} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexSet_rauzyGraph_eq_of_list (T := [[false], [true]]) (by decide)]; ext v; simp
  · rw [edgeSet_rauzyGraph_eq_of_list
      (T := [[false, false], [false, true], [true, false]]) (by decide)]; ext e; simp
  · rw [vertexSet_rauzyGraph_eq_of_list
      (T := [[false, false], [false, true], [true, false]]) (by decide)]; ext v; simp
  · rw [edgeSet_rauzyGraph_eq_of_list
      (T := [[false, false, true], [false, true, false], [true, false, true]]) (by decide)]
    ext e; simp
  · rw [vertexSet_rauzyGraph_eq_of_list
      (T := [[false, false, true], [false, true, false], [true, false, true]]) (by decide)]
    ext v; simp
  · rw [edgeSet_rauzyGraph_eq_of_list
      (T := [[false, false, true, false], [false, true, false, true],
        [true, false, true, false]]) (by decide)]; ext e; simp

/-- Exact small circuits of `ex1Word = aababa`: membership and vertex/edge sets of `C(a, 1)`,
`C(ab, 2)`, and `C(ab, 3)`, exact per-order small-circuit sets at `r = 1, 2, 3`, and emptiness
`rauzySmallCircuitSet ex1Word r = ∅` for every `r ≥ 4`. -/
theorem ex1Word_smallCircuits :
    IsRauzySmallCircuit ex1Word 1 (rauzySmallCircuit [false] 1) ∧
    IsRauzySmallCircuit ex1Word 2 (rauzySmallCircuit [false, true] 2) ∧
    IsRauzySmallCircuit ex1Word 3 (rauzySmallCircuit [false, true] 3) ∧
    V(rauzySmallCircuit [false] 1) = {[false]} ∧
    E(rauzySmallCircuit [false] 1) = {[false, false]} ∧
    V(rauzySmallCircuit [false, true] 2) = {[false, true], [true, false]} ∧
    E(rauzySmallCircuit [false, true] 2) = {[false, true, false], [true, false, true]} ∧
    V(rauzySmallCircuit [false, true] 3) = {[false, true, false], [true, false, true]} ∧
    E(rauzySmallCircuit [false, true] 3) =
      {[false, true, false, true], [true, false, true, false]} ∧
    rauzySmallCircuitSet ex1Word 1 = {rauzySmallCircuit [false] 1} ∧
    rauzySmallCircuitSet ex1Word 2 = {rauzySmallCircuit [false, true] 2} ∧
    rauzySmallCircuitSet ex1Word 3 = {rauzySmallCircuit [false, true] 3} ∧
    ∀ r : ℕ, 4 ≤ r → rauzySmallCircuitSet ex1Word r = ∅ := by
  have hp0 : ([false] : List Bool).IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hp01 : ([false, true] : List Bool).IsPrimitive :=
    isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  refine ⟨(isRauzySmallCircuit_canonical_iff_fin hp0 (by decide)).mpr (by decide),
    (isRauzySmallCircuit_canonical_iff_fin hp01 (by decide)).mpr (by decide),
    (isRauzySmallCircuit_canonical_iff_fin hp01 (by decide)).mpr (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexSet_rauzySmallCircuit_eq_of_list (by decide) (T := [[false]]) (by decide)]
    ext v; simp
  · rw [edgeSet_rauzySmallCircuit_eq_of_list (by decide) (T := [[false, false]]) (by decide)]
    ext e; simp
  · rw [vertexSet_rauzySmallCircuit_eq_of_list (by decide)
      (T := [[false, true], [true, false]]) (by decide)]; ext v; simp
  · rw [edgeSet_rauzySmallCircuit_eq_of_list (by decide)
      (T := [[false, true, false], [true, false, true]]) (by decide)]; ext e; simp
  · rw [vertexSet_rauzySmallCircuit_eq_of_list (by decide)
      (T := [[false, true, false], [true, false, true]]) (by decide)]; ext v; simp
  · rw [edgeSet_rauzySmallCircuit_eq_of_list (by decide)
      (T := [[false, true, false, true], [true, false, true, false]]) (by decide)]; ext e; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds (target := [[false]]) (by decide)]; ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds (target := [[false, true]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds (target := [[false, true]]) (by decide)]
    ext C; simp
  · intro r hr
    by_cases hlt : r < 6
    · exact rauzySmallCircuitSet_eq_empty_of_Ico (a := 4) (b := 6) (by decide) hr hlt
    · ext C; simp only [mem_rauzySmallCircuitSet, Set.mem_empty_iff_false, iff_false]
      exact not_isRauzySmallCircuit_of_length_le (by simp [ex1Word_def]; omega) C

/-- Total small-circuit set of `ex1Word = aababa` and comparison with the alphabet-adjusted length
bound: `rauzyTotalSmallCircuits ex1Word = {C(a, 1), C(ab, 2), C(ab, 3)}` with cardinality `3` and
`ex1Word.length - (wordAlphabet ex1Word).ncard = 4`. -/
theorem ex1Word_rauzyTotalSmallCircuits :
    rauzyTotalSmallCircuits ex1Word =
      {rauzySmallCircuit [false] 1, rauzySmallCircuit [false, true] 2,
        rauzySmallCircuit [false, true] 3} ∧
    (rauzyTotalSmallCircuits ex1Word).ncard = 3 ∧
    ex1Word.length - (wordAlphabet ex1Word).ncard = 4 ∧
    (rauzyTotalSmallCircuits ex1Word).ncard ≤ ex1Word.length - (wordAlphabet ex1Word).ncard := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hs1, hs2, hs3, hs4⟩ := ex1Word_smallCircuits
  have htot : rauzyTotalSmallCircuits ex1Word =
      {rauzySmallCircuit [false] 1, rauzySmallCircuit [false, true] 2,
        rauzySmallCircuit [false, true] 3} := by
    rw [rauzyTotalSmallCircuits_def]; ext C
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr⟩; rcases r with _ | _ | _ | _ | r
      · exact (not_isRauzySmallCircuit_zero _ _ (mem_rauzySmallCircuitSet.mp hr)).elim
      · exact Or.inl (by rwa [← Set.mem_singleton_iff, ← hs1])
      · exact Or.inr (Or.inl (by rwa [← Set.mem_singleton_iff, ← hs2]))
      · exact Or.inr (Or.inr (by rwa [← Set.mem_singleton_iff, ← hs3]))
      · have hmem : C ∈ rauzySmallCircuitSet ex1Word (r + 4) := hr
        rw [hs4 (r + 4) (by omega)] at hmem; exact hmem.elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, hs1 ▸ Set.mem_singleton _⟩
      · exact ⟨2, hs2 ▸ Set.mem_singleton _⟩
      · exact ⟨3, hs3 ▸ Set.mem_singleton _⟩
  have hc1 : rauzySmallCircuitCount ex1Word 1 = 1 := by
    rw [rauzySmallCircuitCount_eq_ncard, hs1, Set.ncard_singleton]
  have hc2 : rauzySmallCircuitCount ex1Word 2 = 1 := by
    rw [rauzySmallCircuitCount_eq_ncard, hs2, Set.ncard_singleton]
  have hc3 : rauzySmallCircuitCount ex1Word 3 = 1 := by
    rw [rauzySmallCircuitCount_eq_ncard, hs3, Set.ncard_singleton]
  have hc_zero : ∀ r, 4 ≤ r → rauzySmallCircuitCount ex1Word r = 0 := fun r hr ↦ by
    rw [rauzySmallCircuitCount_eq_ncard, hs4 r hr, Set.ncard_empty]
  have hnc : (rauzyTotalSmallCircuits ex1Word).ncard = 3 := by
    rw [ncard_rauzyTotalSmallCircuits_eq_sum]
    rw [show ex1Word.length = 6 by decide, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp [hc1, hc2, hc3, hc_zero 4 (by omega), hc_zero 5 (by omega), hc_zero 6 (by omega)]
  have hrhs : ex1Word.length - (wordAlphabet ex1Word).ncard = 4 := by
    rw [wordAlphabet_ncard_eq_card_toFinset]; decide
  exact ⟨htot, hnc, hrhs, by omega⟩

/-- The subgraph `{{a, b}, {ab, ba}}` of `ex1Word.rauzyGraph 1` is a directed elementary circuit
of edge cardinality `2`, hence is not a small circuit at order `r = 1`. -/
theorem ex1Word_nonSmall_directedCircuit :
    ∃ C : Graph (List Bool) (List Bool),
      IsRauzyDirectedCircuit ex1Word 1 C ∧
        V(C) = {[false], [true]} ∧
        E(C) = {[false, true], [true, false]} ∧
        E(C).ncard = 2 ∧
        ¬ IsRauzySmallCircuit ex1Word 1 C := by
  have h01 : (ex1Word.rauzyGraph 1).IsLink [false, true] [false] [true] := by
    rw [rauzyGraph_isLink]; decide
  have h10 : (ex1Word.rauzyGraph 1).IsLink [true, false] [true] [false] := by
    rw [rauzyGraph_isLink]; decide
  let c : (ex1Word.rauzyGraph 1).Walk [false] [false] :=
    Graph.Walk.cons [false, true] h01 h10.toWalk
  have hc_cyc : c.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff]
    exact ⟨by simp [Graph.IsLink.toWalk_eq_cons], by rw [Graph.IsLink.edges_toWalk]; decide⟩
  have hc_ori : c.FollowsOrientation (ex1Word.rauzyOrientation 1) := by
    dsimp only [c]
    rw [Graph.IsLink.toWalk_eq_cons, followsOrientation_rauzyOrientation_cons_iff,
      followsOrientation_rauzyOrientation_cons_iff]
    simp
  have hE_card : E((ex1Word.rauzyGraph 1).walkGraph c).ncard = 2 := by
    rw [(IsRauzyDirectedCircuit.ncard_eq_length hc_cyc).2]; simp [c]
  have hnot : ¬ IsRauzySmallCircuit ex1Word 1 ((ex1Word.rauzyGraph 1).walkGraph c) :=
    fun hsmall ↦ by have := hsmall.ncard_edgeSet_le; omega
  have hV : V((ex1Word.rauzyGraph 1).walkGraph c) = {[false], [true]} := by
    ext v; simp [c, Graph.Walk.vertexSet_walkGraph]; tauto
  have hE : E((ex1Word.rauzyGraph 1).walkGraph c) = {[false, true], [true, false]} := by
    ext e; simp [c]
  exact ⟨(ex1Word.rauzyGraph 1).walkGraph c,
    (isRauzyDirectedCircuit_def _ _ _).mpr ⟨[false], c, hc_cyc, hc_ori, rfl⟩,
    hV, hE, hE_card, hnot⟩

end Example1

/-! ### 3. Binary Witnesses `abaaabaabaaaba` vs `abaaaabaabaaaba` -/

section Example2

/-- The 14-letter binary word `abaaabaabaaaba`, encoded over `Bool` by `false = b` and `true = a`
so that `b < a` agrees with `Bool`'s standard `LinearOrder`. -/
def ex2PrintedWord : List Bool :=
  [true, false, true, true, true, false, true, true, false, true, true, true, false, true]

/-- Unfolding characterization of `ex2PrintedWord`. -/
theorem ex2PrintedWord_def :
    ex2PrintedWord =
      [true, false, true, true, true, false, true, true, false, true, true, true, false, true] := by
  rfl

/-- Disproof on the 14-letter word `ex2PrintedWord = abaaabaabaaaba` (`false = b`, `true = a`):
its length is `14`, `aaaaba` is not a factor, `C(aaaab, 5)` is not a small circuit of order `5`,
`rauzySmallCircuitSet ex2PrintedWord 5 = {C(aaab, 5), C(aab, 5)}`, and
`rauzySmallCircuitCount ex2PrintedWord 5 = 2 ≠ 3`. -/
theorem ex2PrintedWord_erratum :
    ex2PrintedWord.length = 14 ∧
    ¬ ([true, true, true, true, false, true] <:+: ex2PrintedWord) ∧
    ¬ IsRauzySmallCircuit ex2PrintedWord 5
      (rauzySmallCircuit [true, true, true, true, false] 5) ∧
    rauzySmallCircuitSet ex2PrintedWord 5 =
      {rauzySmallCircuit [true, true, true, false] 5,
        rauzySmallCircuit [true, true, false] 5} ∧
    rauzySmallCircuitCount ex2PrintedWord 5 = 2 ∧
    rauzySmallCircuitCount ex2PrintedWord 5 ≠ 3 := by
  have hp5 : ([true, true, true, true, false] : List Bool).IsPrimitive :=
    isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hp4 : ([true, true, true, false] : List Bool).IsPrimitive :=
    isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hp3 : ([true, true, false] : List Bool).IsPrimitive :=
    isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hnot_sc : ¬ IsRauzySmallCircuit ex2PrintedWord 5
      (rauzySmallCircuit [true, true, true, true, false] 5) := by
    rw [isRauzySmallCircuit_canonical_iff_fin hp5 (by decide)]; decide
  have hset : rauzySmallCircuitSet ex2PrintedWord 5 =
      {rauzySmallCircuit [true, true, true, false] 5,
        rauzySmallCircuit [true, true, false] 5} := by
    rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[true, true, true, false], [true, true, false]]) (by decide)]
    ext C; simp
  have hcnt : rauzySmallCircuitCount ex2PrintedWord 5 = 2 := by
    rw [rauzySmallCircuitCount_eq_ncard, hset, Set.ncard_pair
      (rauzySmallCircuit_ne_of_length_ne hp4 hp3 (by decide) (by decide) (by decide))]
  exact ⟨by decide, by decide, hnot_sc, hset, hcnt, by omega⟩

/-- The corrected 15-letter binary word `abaaaabaabaaaba`, encoded over `Bool` by `false = b` and
`true = a` so that `b < a` agrees with `Bool`'s standard `LinearOrder`. -/
def ex2Word : List Bool :=
  [true, false, true, true, true, true, false, true, true, false, true, true, true, false, true]

/-- Unfolding characterization of `ex2Word`. -/
theorem ex2Word_def :
    ex2Word =
      [true, false, true, true, true, true, false, true, true, false,
        true, true, true, false, true] := by
  rfl

/-- Exact order-`5` Rauzy graph of `ex2Word = abaaaabaabaaaba` (`false = b`, `true = a`):
length `15`, exact 8-element vertex set
`{aaaba, aabaa, baaab, abaaa, aaaab, baaaa, baaba, abaab}`, exact 10-element edge set
`{aaaaba, baaaab, abaaaa, aaabaa, aabaaa, abaaab, baaaba, aabaab, abaaba, baabaa}`, and
cyclomatic number `3`. -/
theorem ex2Word_rauzyGraph_five :
    ex2Word.length = 15 ∧
    V(ex2Word.rauzyGraph 5) =
      {[true, true, true, false, true], [true, true, false, true, true],
        [false, true, true, true, false], [true, false, true, true, true],
        [true, true, true, true, false], [false, true, true, true, true],
        [false, true, true, false, true], [true, false, true, true, false]} ∧
    E(ex2Word.rauzyGraph 5) =
      {[true, true, true, true, false, true], [false, true, true, true, true, false],
        [true, false, true, true, true, true], [true, true, true, false, true, true],
        [true, true, false, true, true, true], [true, false, true, true, true, false],
        [false, true, true, true, false, true], [true, true, false, true, true, false],
        [true, false, true, true, false, true], [false, true, true, false, true, true]} ∧
    V(ex2Word.rauzyGraph 5).ncard = 8 ∧
    E(ex2Word.rauzyGraph 5).ncard = 10 ∧
    (ex2Word.rauzyGraph 5).cyclomaticNumber = 3 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vertexSet_rauzyGraph_eq_of_list
      (T := [[true, true, true, false, true], [true, true, false, true, true],
        [false, true, true, true, false], [true, false, true, true, true],
        [true, true, true, true, false], [false, true, true, true, true],
        [false, true, true, false, true], [true, false, true, true, false]]) (by decide)]
    ext v; simp
  · rw [edgeSet_rauzyGraph_eq_of_list
      (T := [[true, true, true, true, false, true], [false, true, true, true, true, false],
        [true, false, true, true, true, true], [true, true, true, false, true, true],
        [true, true, false, true, true, true], [true, false, true, true, true, false],
        [false, true, true, true, false, true], [true, true, false, true, true, false],
        [true, false, true, true, false, true], [false, true, true, false, true, true]])
      (by decide)]
    ext e; simp
  · rw [ncard_vertexSet_rauzyGraph]; decide
  · rw [ncard_edgeSet_rauzyGraph]; decide
  · rw [cyclomaticNumber_rauzyGraph (by decide)]; decide

/-- Exact order-`5` small-circuit set of `ex2Word = abaaaabaabaaaba`: `C(aaaab, 5)`, `C(aaab, 5)`,
and `C(aab, 5)`, with `rauzySmallCircuitCount ex2Word 5 = 3`. -/
theorem ex2Word_smallCircuits :
    let aaaab : List Bool := [true, true, true, true, false]
    let aaab : List Bool := [true, true, true, false]
    let aab : List Bool := [true, true, false]
    IsRauzySmallCircuit ex2Word 5 (rauzySmallCircuit aaaab 5) ∧
    IsRauzySmallCircuit ex2Word 5 (rauzySmallCircuit aaab 5) ∧
    IsRauzySmallCircuit ex2Word 5 (rauzySmallCircuit aab 5) ∧
    rauzySmallCircuitSet ex2Word 5 =
      {rauzySmallCircuit aaaab 5, rauzySmallCircuit aaab 5, rauzySmallCircuit aab 5} ∧
    rauzySmallCircuitCount ex2Word 5 = 3 := by
  intro aaaab aaab aab
  have h5 : aaaab.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have h4 : aaab.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have h3 : aab.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hsc5 := (isRauzySmallCircuit_canonical_iff_fin (w := ex2Word) (r := 5) h5
    (by decide)).mpr (by decide)
  have hsc4 := (isRauzySmallCircuit_canonical_iff_fin (w := ex2Word) (r := 5) h4
    (by decide)).mpr (by decide)
  have hsc3 := (isRauzySmallCircuit_canonical_iff_fin (w := ex2Word) (r := 5) h3
    (by decide)).mpr (by decide)
  have hset : rauzySmallCircuitSet ex2Word 5 =
      {rauzySmallCircuit aaaab 5, rauzySmallCircuit aaab 5, rauzySmallCircuit aab 5} := by
    rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [aaaab, aaab, aab]) (by decide)]; ext C; simp
  have h54 := rauzySmallCircuit_ne_of_length_ne h5 h4 (r := 5) (by decide) (by decide) (by decide)
  have h53 := rauzySmallCircuit_ne_of_length_ne h5 h3 (r := 5) (by decide) (by decide) (by decide)
  have h43 := rauzySmallCircuit_ne_of_length_ne h4 h3 (r := 5) (by decide) (by decide) (by decide)
  have hcnt : rauzySmallCircuitCount ex2Word 5 = 3 := by
    rw [rauzySmallCircuitCount_eq_ncard, hset,
      Set.ncard_insert_of_notMem (by simp [h54, h53]), Set.ncard_pair h43]
  exact ⟨hsc5, hsc4, hsc3, hset, hcnt⟩

/-- Under `false < true` (`b < a`), the maximal edges of `C(aaaab, 5)`, `C(aaab, 5)`, and
`C(aab, 5)` are `aaaaba`, `aaabaa`, and `aabaab`; among the small circuits of
`ex2Word.rauzyGraph 5`, `aaaaba` belongs exclusively to `C(aaaab, 5)` and `aabaab` belongs
exclusively to `C(aab, 5)`; and
`RauzyCircuitOrder C(aab, 5) C(aaab, 5) ∧ RauzyCircuitOrder C(aaab, 5) C(aaaab, 5)`. -/
theorem ex2Word_maxEdges_and_cao :
    let aaaab : List Bool := [true, true, true, true, false]
    let aaab : List Bool := [true, true, true, false]
    let aab : List Bool := [true, true, false]
    let aaaaba : List Bool := [true, true, true, true, false, true]
    let aaabaa : List Bool := [true, true, true, false, true, true]
    let aabaab : List Bool := [true, true, false, true, true, false]
    rauzyMaxEdge (rauzySmallCircuit aaaab 5) = aaaaba ∧
    rauzyMaxEdge (rauzySmallCircuit aaab 5) = aaabaa ∧
    rauzyMaxEdge (rauzySmallCircuit aab 5) = aabaab ∧
    aaaaba ∈ E(rauzySmallCircuit aaaab 5) ∧
    aaaaba ∉ E(rauzySmallCircuit aaab 5) ∧
    aaaaba ∉ E(rauzySmallCircuit aab 5) ∧
    aabaab ∈ E(rauzySmallCircuit aab 5) ∧
    aabaab ∉ E(rauzySmallCircuit aaaab 5) ∧
    aabaab ∉ E(rauzySmallCircuit aaab 5) ∧
    (∀ C ∈ rauzySmallCircuitSet ex2Word 5,
      aaaaba ∈ E(C) ↔ C = rauzySmallCircuit aaaab 5) ∧
    (∀ C ∈ rauzySmallCircuitSet ex2Word 5,
      aabaab ∈ E(C) ↔ C = rauzySmallCircuit aab 5) ∧
    RauzyCircuitOrder (rauzySmallCircuit aab 5) (rauzySmallCircuit aaab 5) ∧
    RauzyCircuitOrder (rauzySmallCircuit aaab 5) (rauzySmallCircuit aaaab 5) := by
  intro aaaab aaab aab aaaaba aaabaa aabaab
  have h5 : aaaab.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have h4 : aaab.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have h3 : aab.IsPrimitive := isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  obtain ⟨hsc5, hsc4, hsc3, hset, _⟩ := ex2Word_smallCircuits
  have he5 : aaaaba ∈ E(rauzySmallCircuit aaaab 5) :=
    (mem_edgeSet_rauzySmallCircuit_iff_any h5.ne_nil).mpr (by decide)
  have he4 : aaabaa ∈ E(rauzySmallCircuit aaab 5) :=
    (mem_edgeSet_rauzySmallCircuit_iff_any h4.ne_nil).mpr (by decide)
  have he3 : aabaab ∈ E(rauzySmallCircuit aab 5) :=
    (mem_edgeSet_rauzySmallCircuit_iff_any h3.ne_nil).mpr (by decide)
  have hmax5 : rauzyMaxEdge (rauzySmallCircuit aaaab 5) = aaaaba :=
    rauzyMaxEdge_eq_of_all_le h5 hsc5 he5 (by decide)
  have hmax4 : rauzyMaxEdge (rauzySmallCircuit aaab 5) = aaabaa :=
    rauzyMaxEdge_eq_of_all_le h4 hsc4 he4 (by decide)
  have hmax3 : rauzyMaxEdge (rauzySmallCircuit aab 5) = aabaab :=
    rauzyMaxEdge_eq_of_all_le h3 hsc3 he3 (by decide)
  have hn54 : aaaaba ∉ E(rauzySmallCircuit aaab 5) := by
    rw [mem_edgeSet_rauzySmallCircuit_iff_any h4.ne_nil]; decide
  have hn53 : aaaaba ∉ E(rauzySmallCircuit aab 5) := by
    rw [mem_edgeSet_rauzySmallCircuit_iff_any h3.ne_nil]; decide
  have hn35 : aabaab ∉ E(rauzySmallCircuit aaaab 5) := by
    rw [mem_edgeSet_rauzySmallCircuit_iff_any h5.ne_nil]; decide
  have hn34 : aabaab ∉ E(rauzySmallCircuit aaab 5) := by
    rw [mem_edgeSet_rauzySmallCircuit_iff_any h4.ne_nil]; decide
  have ho34 : RauzyCircuitOrder (rauzySmallCircuit aab 5) (rauzySmallCircuit aaab 5) := by
    rw [rauzyCircuitOrder_iff, hmax3, hmax4]; decide
  have ho45 : RauzyCircuitOrder (rauzySmallCircuit aaab 5) (rauzySmallCircuit aaaab 5) := by
    rw [rauzyCircuitOrder_iff, hmax4, hmax5]; decide
  have hexcl5 : ∀ C ∈ rauzySmallCircuitSet ex2Word 5,
      aaaaba ∈ E(C) ↔ C = rauzySmallCircuit aaaab 5 := fun C hC ↦ by
    rw [hset] at hC; rcases hC with rfl | rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ he5⟩
    · exact ⟨fun h ↦ (hn54 h).elim, fun h ↦ h ▸ he5⟩
    · exact ⟨fun h ↦ (hn53 h).elim, fun h ↦ h ▸ he5⟩
  have hexcl3 : ∀ C ∈ rauzySmallCircuitSet ex2Word 5,
      aabaab ∈ E(C) ↔ C = rauzySmallCircuit aab 5 := fun C hC ↦ by
    rw [hset] at hC; rcases hC with rfl | rfl | rfl
    · exact ⟨fun h ↦ (hn35 h).elim, fun h ↦ h ▸ he3⟩
    · exact ⟨fun h ↦ (hn34 h).elim, fun h ↦ h ▸ he3⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ he3⟩
  exact ⟨hmax5, hmax4, hmax3, he5, hn54, hn53, he3, hn35, hn34, hexcl5, hexcl3, ho34, ho45⟩

/-- `ℝ`-linear independence of the indicator `1`-chains, signed walk chains, and unsigned cycle
vectors of `C(aab, 5)`, `C(aaab, 5)`, and `C(aaaab, 5)` in `ex2Word.rauzyGraph 5`, attaining
`rauzySmallCircuitCount ex2Word 5 = (ex2Word.rauzyGraph 5).cyclomaticNumber = 3`. -/
theorem ex2Word_linearIndependent :
    let aab : List Bool := [true, true, false]
    let aaab : List Bool := [true, true, true, false]
    let aaaab : List Bool := [true, true, true, true, false]
    let circs : Fin 3 → Graph (List Bool) (List Bool) :=
      ![rauzySmallCircuit aab 5, rauzySmallCircuit aaab 5, rauzySmallCircuit aaaab 5]
    LinearIndependent ℝ (fun i : Fin 3 ↦ rauzyCircuitChain ex2Word 5 ℝ (circs i)) ∧
    (∃ (u : Fin 3 → List Bool)
      (c : ∀ i : Fin 3, (ex2Word.rauzyGraph 5).Walk (u i) (u i)),
      (∀ i : Fin 3, (c i).IsCycle ∧
        (c i).FollowsOrientation (ex2Word.rauzyOrientation 5) ∧
        circs i = (ex2Word.rauzyGraph 5).walkGraph (c i)) ∧
      LinearIndependent ℝ (fun i : Fin 3 ↦ (ex2Word.rauzyOrientation 5).walkChain ℝ (c i)) ∧
      LinearIndependent ℝ
        (fun i : Fin 3 ↦ unsignedCycleVector (ex2Word.rauzyGraph 5) (c i))) ∧
    rauzySmallCircuitCount ex2Word 5 = (ex2Word.rauzyGraph 5).cyclomaticNumber := by
  intro aab aaab aaaab circs
  obtain ⟨_, _, _, _, _, hcyc_num⟩ := ex2Word_rauzyGraph_five
  obtain ⟨hsc5, hsc4, hsc3, _, hcnt⟩ := ex2Word_smallCircuits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ho34, ho45⟩ := ex2Word_maxEdges_and_cao
  have hmem : ∀ i : Fin 3, circs i ∈ rauzySmallCircuitSet ex2Word 5 := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | i
    · exact mem_rauzySmallCircuitSet.mpr hsc3
    · exact mem_rauzySmallCircuitSet.mpr hsc4
    · exact mem_rauzySmallCircuitSet.mpr hsc5
    · omega
  let f : Fin 3 → rauzySmallCircuitSet ex2Word 5 := fun i ↦ ⟨circs i, hmem i⟩
  have h01 : rauzySmallCircuit aab 5 ≠ rauzySmallCircuit aaab 5 :=
    fun h ↦ lt_irrefl _ ((rauzyCircuitOrder_iff _ _).mp (h ▸ ho34))
  have h12 : rauzySmallCircuit aaab 5 ≠ rauzySmallCircuit aaaab 5 :=
    fun h ↦ lt_irrefl _ ((rauzyCircuitOrder_iff _ _).mp (h ▸ ho45))
  have h02 : rauzySmallCircuit aab 5 ≠ rauzySmallCircuit aaaab 5 :=
    fun h ↦ lt_irrefl _ (lt_trans ((rauzyCircuitOrder_iff _ _).mp ho34)
      ((rauzyCircuitOrder_iff _ _).mp (h ▸ ho45)))
  have hfinj : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have heq : circs ⟨i, hi⟩ = circs ⟨j, hj⟩ := congrArg Subtype.val hij
    rcases i with _ | _ | _ | i <;> try omega
    all_goals
      rcases j with _ | _ | _ | j <;> try omega
      all_goals simp_all [circs]
  choose u₀ c₀ hc₀ hori₀ hwalk₀ using fun C : rauzySmallCircuitSet ex2Word 5 ↦
    (mem_rauzySmallCircuitSet.mp C.2).isRauzyDirectedCircuit.exists_cycle
  have hli := small_circuits_independent_walkChain c₀ hc₀ hori₀ hwalk₀
  exact ⟨(linearIndependent_rauzyCircuitChain_real ex2Word 5).comp f hfinj,
    ⟨fun i ↦ u₀ (f i), fun i ↦ c₀ (f i),
      fun i ↦ ⟨hc₀ (f i), hori₀ (f i), hwalk₀ (f i)⟩,
      hli.1.comp f hfinj, hli.2.comp f hfinj⟩,
    hcnt.trans hcyc_num.symm⟩

end Example2

end Papers.arxiv_2204_10204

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
# Appendix Rauzy Graphs and Small-Circuit Spectrum of `baababaababbbabbabbbab`

Formalizes the Appendix (`app.tex:1-394`) and the small-circuit
half of the Section 4 benchmark example
(`number-of-squares-2.tex:254-278`) of S. Brlek and S. Li,
*"On the number of squares in a finite word"* (`arXiv:2204.10204v2`) on the 22-letter binary word
$w = baababaababbbabbabbbab$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_10204.ex4Word`, `Papers.arxiv_2204_10204.ex4Word_def`,
  `Papers.arxiv_2204_10204.ex4Word_length`
* `Papers.arxiv_2204_10204.ex4Word_rauzyGraph_connected`,
  `Papers.arxiv_2204_10204.ex4Word_rauzyGraph_sets_one_two`,
  `Papers.arxiv_2204_10204.ex4Word_rauzyGraph_cardinalities`,
  `Papers.arxiv_2204_10204.ex4Word_appendix_diagram_discrepancies`
* `Papers.arxiv_2204_10204.ex4Word_thirteen_smallCircuits`,
  `Papers.arxiv_2204_10204.ex4Word_rauzySmallCircuitSet_orders`,
  `Papers.arxiv_2204_10204.ex4Word_appendix`,
  `Papers.arxiv_2204_10204.ex4Word_rauzySmallCircuitSet_nonempty_iff`,
  `Papers.arxiv_2204_10204.ex4Word_rauzyTotalSmallCircuits_eq`

## Source correspondence

* `app.tex:1` and `number-of-squares-2.tex:254-255` — `ex4Word`, `ex4Word_def`, `ex4Word_length`.
* `app.tex:5-393` (Rauzy graphs $\Gamma_1(w)$ through $\Gamma_7(w)$) —
  `ex4Word_rauzyGraph_connected`, `ex4Word_rauzyGraph_sets_one_two`,
  `ex4Word_rauzyGraph_cardinalities`, `ex4Word_appendix_diagram_discrepancies`.
* `number-of-squares-2.tex:271-277` (the 13 canonical small circuits arising as images of nonempty
  squares) — `ex4Word_thirteen_smallCircuits`.
* `app.tex:3` ($\Gamma_1(w)$ through $\Gamma_7(w)$ are precisely all Rauzy graphs of $w$ containing
  small circuits) — `ex4Word_rauzySmallCircuitSet_orders`, `ex4Word_appendix`,
  `ex4Word_rauzySmallCircuitSet_nonempty_iff`, `ex4Word_rauzyTotalSmallCircuits_eq`.

## Diagram notes

The TikZ drawings in `app.tex:5-393` contain four graphical omissions or mislabels relative to the
true Rauzy graphs `ex4Word.rauzyGraph r`, recorded in `ex4Word_appendix_diagram_discrepancies`
(`false = a`, `true = b`):
1. $\Gamma_1(w)$ (`app.tex:6-21`) omits the self-loop $bb$ at vertex $b$.
2. $\Gamma_2(w)$ (`app.tex:25-53`) omits the edge $bba$ from $bb$ to $ba$.
3. $\Gamma_5(w)$ (`app.tex:209`) labels the length-$6$ edge $baabab$ from $baaba$ to $aabab$ as the
   length-$5$ word $aabab$.
4. $\Gamma_6(w)$ (`app.tex:241-311`) omits the vertex $bbabbb$ and its outgoing edge $bbabbba$ to
   $babbba$, routing $abbabbb$ directly from $abbabb$ to $ababbb$.

None of these TikZ discrepancies affect the mathematical statement in `app.tex:3`: orders $1$
through $7$ are indeed the exact orders at which $\Gamma_r(w)$ contains small circuits, with
per-order counts $(2, 2, 3, 2, 3, 1, 1)$ summing to $14$ (the 13 square-image circuits together
with $C(b, 2)$ in $\Gamma_2(w)$).
-/

public section

namespace Papers.arxiv_2204_10204

open List Set
open scoped Graph

/-! ### 1. Decidable Seed and Factor Helpers for Concrete Finite Words -/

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
  · rcases h d hdl with rfl | hne
    · omega
    · exact hne

private lemma isRotated_iff_exists_fin {α : Type*} {q p : List α} (hq : q ≠ []) :
    p ~r q ↔ ∃ d : Fin q.length, p = q.rotate d.1 := by
  constructor
  · intro hp
    obtain ⟨d, hd⟩ := hp.symm
    refine ⟨⟨d % q.length, Nat.mod_lt d (length_pos_of_ne_nil hq)⟩, ?_⟩
    rw [rotate_mod, hd]
  · rintro ⟨d, rfl⟩
    exact IsRotated.forall q d.1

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
  obtain ⟨_, d, _, hrot⟩ := h
  rw [← hrot]
  exact IsRotated.forall s d

private lemma isRotated_iff_isRotatedBool {α : Type*} [DecidableEq α] {q s : List α}
    (hs : s ≠ []) : q ~r s ↔ isRotatedBool q s = true := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := (isRotated_iff_exists_fin hs).mp h
    simp only [isRotatedBool, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
    exact ⟨length_rotate s d.1, d.1, d.2, rfl⟩
  · exact isRotated_of_isRotatedBool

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
  split_ifs at hcond with hif
  cases hcond
  have helen : ((w.drop i).take (r + 1)).length = r + 1 := by
    simp [length_take, length_drop]; omega
  have hqlen : (((w.drop i).take (r + 1)).take (k + 1)).length = k + 1 := by
    simp [length_take, helen]; omega
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hif
  have hqp : (((w.drop i).take (r + 1)).take (k + 1)).IsPrimitive :=
    isPrimitive_iff_isPrimitiveBool.mpr hif.1.2
  have hqr : (((w.drop i).take (r + 1)).take (k + 1)).length ≤ r := by omega
  refine ⟨hqp, hqr, (isRauzySmallCircuit_canonical_iff_fin hqp hqr).mpr ?_⟩
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, hqlen]
  exact hif.2

private lemma exists_mem_smallCircuitSeeds_of_isRauzySmallCircuit {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {C : Graph (List α) (List α)} (hC : IsRauzySmallCircuit w r C) :
    ∃ q ∈ smallCircuitSeeds w r, C = rauzySmallCircuit q r := by
  have hrw : r < w.length := by
    by_contra hle
    exact not_isRauzySmallCircuit_of_length_le (Nat.le_of_not_lt hle) C hC
  obtain ⟨q, hq, hqr, hsub, rfl⟩ := isRauzySmallCircuit_iff_exists_rauzySmallCircuit.mp hC
  have he_inf : q.periodicPrefix (r + 1) <:+: w := hsub q (IsRotated.refl q)
  have he_len : (q.periodicPrefix (r + 1)).length = r + 1 := length_periodicPrefix hq.ne_nil _
  obtain ⟨i, hi, hei⟩ := mem_subwordSet_iff_exists_take_drop.mp
    ((mem_subwordSet (r + 1) w _).mpr ⟨he_inf, he_len⟩)
  have hi' : i < w.length - r := by omega
  have hq_take : (q.periodicPrefix (r + 1)).take q.length = q := by
    have hpre := periodicPrefix_isPrefix_of_le q (show q.length ≤ r + 1 by omega)
    rw [← Nat.one_mul q.length, periodicPrefix_mul_length, wordPow_one] at hpre
    exact (prefix_iff_eq_take.mp hpre).symm
  refine ⟨q, ?_, rfl⟩
  simp only [smallCircuitSeeds, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filterMap]
  refine ⟨(w.drop i).take (r + 1), ⟨i, hi', rfl⟩, q.length,
    ⟨q.length - 1, by have := hq.length_pos; omega,
      by have := hq.length_pos; omega⟩, ?_⟩
  have htake : ((w.drop i).take (r + 1)).take q.length = q := by rw [hei, hq_take]
  have hcond : (q.periodicPrefix (r + 1) == (w.drop i).take (r + 1) && isPrimitiveBool q &&
      (List.range q.length).all
        fun d ↦ decide ((q.rotate d).periodicPrefix (r + 1) <:+: w)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq]
    exact ⟨⟨hei.symm, isPrimitive_iff_isPrimitiveBool.mp hq⟩,
      fun d _ ↦ hsub (q.rotate d) (IsRotated.forall q d)⟩
  simp only [htake, hcond, ↓reduceIte]

private def matchSeedsUpToRot {α : Type*} [DecidableEq α]
    (found target : List (List α)) : Bool :=
  found.all (fun q ↦ target.any fun s ↦ isRotatedBool q s) &&
    target.all (fun s ↦ s ∈ found)

private lemma rauzySmallCircuitSet_eq_image_of_matchSeeds {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {target : List (List α)}
    (hmatch : matchSeedsUpToRot (smallCircuitSeeds w r) target = true) :
    rauzySmallCircuitSet w r =
      {C : Graph (List α) (List α) | ∃ s ∈ target, C = rauzySmallCircuit s r} := by
  ext C
  rw [mem_rauzySmallCircuitSet]
  simp only [Set.mem_ofPred_eq]
  simp only [matchSeedsUpToRot, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hmatch
  constructor
  · intro hC
    obtain ⟨q, hq_mem, rfl⟩ := exists_mem_smallCircuitSeeds_of_isRauzySmallCircuit hC
    obtain ⟨s, hs_mem, hqs⟩ := hmatch.1 q hq_mem
    exact ⟨s, hs_mem, rauzySmallCircuit_congr_isRotated (isRotated_of_isRotatedBool hqs) r⟩
  · rintro ⟨s, hs_mem, rfl⟩
    exact (isRauzySmallCircuit_of_mem_smallCircuitSeeds (hmatch.2 s hs_mem)).2.2

private lemma rauzySmallCircuitSet_eq_empty_of_Ico {α : Type*} [DecidableEq α]
    {w : List α} {a b : ℕ}
    (h : ((List.range (b - a)).map (· + a)).all
      (fun r ↦ (smallCircuitSeeds w r).isEmpty) = true)
    {r : ℕ} (ha : a ≤ r) (hb : r < b) : rauzySmallCircuitSet w r = ∅ := by
  ext C
  simp only [mem_rauzySmallCircuitSet, Set.mem_empty_iff_false, iff_false]
  intro hC
  obtain ⟨q, hq, _⟩ := exists_mem_smallCircuitSeeds_of_isRauzySmallCircuit hC
  simp only [List.all_eq_true, List.mem_map, List.mem_range, List.isEmpty_iff] at h
  have hnil := h r ⟨r - a, by omega, by omega⟩
  simp [hnil] at hq

private lemma ncard_rauzySmallCircuitSet_eq_of_matchSeeds {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {target : List (List α)}
    (hmatch : matchSeedsUpToRot (smallCircuitSeeds w r) target = true)
    (hpw : target.Pairwise fun s₁ s₂ ↦ isRotatedBool s₁ s₂ = false) :
    (rauzySmallCircuitSet w r).ncard = target.length ∧
      rauzySmallCircuitCount w r = target.length := by
  classical
  have hset := rauzySmallCircuitSet_eq_image_of_matchSeeds hmatch
  simp only [matchSeedsUpToRot, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hmatch
  have hnod : (target.map (fun s ↦ rauzySmallCircuit s r)).Nodup := by
    refine List.Nodup.map_on ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      by_contra hne
      have hm1 := isRauzySmallCircuit_of_mem_smallCircuitSeeds (hmatch.2 s₁ hs₁)
      have hm2 := isRauzySmallCircuit_of_mem_smallCircuitSeeds (hmatch.2 s₂ hs₂)
      have hrot : s₁ ~r s₂ :=
        ((rauzySmallCircuit_eq_iff hm1.1 hm2.1 hm1.2.1 hm2.2.1).mp heq).1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs₁
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs₂
      have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hij' | hji'
      · have hfalse := List.pairwise_iff_getElem.mp hpw i j hi hj hij'
        have hb := (isRotated_iff_isRotatedBool hm2.1.ne_nil).mp hrot
        simp [hb] at hfalse
      · have hfalse := List.pairwise_iff_getElem.mp hpw j i hj hi hji'
        have hb := (isRotated_iff_isRotatedBool hm1.1.ne_nil).mp hrot.symm
        simp [hb] at hfalse
    · rw [List.nodup_iff_pairwise_ne]
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij heq ↦ ?_
      have hfalse := List.pairwise_iff_getElem.mp hpw i j hi hj hij
      rw [← heq] at hfalse
      have hne := (isRauzySmallCircuit_of_mem_smallCircuitSeeds
        (hmatch.2 target[i] (List.getElem_mem hi))).1.ne_nil
      have hb := (isRotated_iff_isRotatedBool hne).mp (IsRotated.refl target[i])
      simp [hb] at hfalse
  have hcoe : rauzySmallCircuitSet w r =
      ((target.map (fun s ↦ rauzySmallCircuit s r)).toFinset :
        Set (Graph (List α) (List α))) := by
    rw [hset]
    ext C
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h.symm⟩⟩
  have hnc : (rauzySmallCircuitSet w r).ncard = target.length := by
    rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod, List.length_map]
  exact ⟨hnc, (rauzySmallCircuitCount_eq_ncard w r).trans hnc⟩

private def subwordList {α : Type*} (w : List α) (r : ℕ) : List (List α) :=
  (List.range (w.length + 1 - r)).map fun i ↦ (w.drop i).take r

private lemma mem_subwordList_iff_mem_subwordSet {α : Type*} [DecidableEq α]
    {w v : List α} {r : ℕ} :
    v ∈ subwordList w r ↔ v ∈ w.subwordSet r := by
  simp only [subwordList, List.mem_map, List.mem_range, mem_subwordSet_iff_exists_take_drop]

private lemma vertexSet_rauzyGraph_eq_of_list {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {T : List (List α)}
    (h : ((subwordList w r).all (· ∈ T) && T.all (· ∈ subwordList w r)) = true) :
    V(w.rauzyGraph r) = {v : List α | v ∈ T} := by
  rw [vertexSet_rauzyGraph_eq_subwordSet]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext v
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, ← mem_subwordList_iff_mem_subwordSet]
  exact ⟨h.1 v, h.2 v⟩

private lemma edgeSet_rauzyGraph_eq_of_list {α : Type*} [DecidableEq α]
    {w : List α} {r : ℕ} {T : List (List α)}
    (h : ((subwordList w (r + 1)).all (· ∈ T) && T.all (· ∈ subwordList w (r + 1))) = true) :
    E(w.rauzyGraph r) = {e : List α | e ∈ T} := by
  rw [edgeSet_rauzyGraph_eq_subwordSet]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  ext e
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, ← mem_subwordList_iff_mem_subwordSet]
  exact ⟨h.1 e, h.2 e⟩

end DecidableHelpers

/-! ### 2. The 22-Letter Benchmark Word `baababaababbbabbabbbab` -/

section BenchmarkWord

/-- The 22-letter binary word `baababaababbbabbabbbab`, encoded over `Bool` by `false = a` and
`true = b`. -/
def ex4Word : List Bool :=
  [true, false, false, true, false, true, false, false, true, false, true,
   true, true, false, true, true, false, true, true, true, false, true]

/-- Unfolding characterization of `ex4Word`. -/
theorem ex4Word_def :
    ex4Word =
      [true, false, false, true, false, true, false, false, true, false, true,
       true, true, false, true, true, false, true, true, true, false, true] := by
  rfl

/-- `ex4Word` has length `22`. -/
@[simp]
theorem ex4Word_length : ex4Word.length = 22 := by decide

end BenchmarkWord

/-! ### 3. Rauzy Graphs $\Gamma_1(w) \dots \Gamma_7(w)$ and Diagram Discrepancies -/

section AppendixRauzyGraphs

/-- Every Rauzy graph `ex4Word.rauzyGraph r` for `1 ≤ r ≤ 7` is connected. -/
theorem ex4Word_rauzyGraph_connected :
    ∀ r ∈ Finset.Icc 1 7, (ex4Word.rauzyGraph r).Connected := by
  intro r hr
  rw [Finset.mem_Icc] at hr
  exact connected_rauzyGraph (by simp [ex4Word_length]; omega)

/-- Exact vertex and edge sets of `ex4Word.rauzyGraph 1` and `ex4Word.rauzyGraph 2`
(`false = a`, `true = b`). -/
theorem ex4Word_rauzyGraph_sets_one_two :
    V(ex4Word.rauzyGraph 1) = {[false], [true]} ∧
    E(ex4Word.rauzyGraph 1) = {[false, false], [false, true], [true, false], [true, true]} ∧
    V(ex4Word.rauzyGraph 2) =
      {[false, false], [false, true], [true, false], [true, true]} ∧
    E(ex4Word.rauzyGraph 2) =
      {[false, false, true], [false, true, false], [false, true, true],
       [true, false, false], [true, false, true], [true, true, false],
       [true, true, true]} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vertexSet_rauzyGraph_eq_of_list (T := [[false], [true]]) (by decide)]
    ext v; simp
  · rw [edgeSet_rauzyGraph_eq_of_list
      (T := [[false, false], [false, true], [true, false], [true, true]]) (by decide)]
    ext e; simp
  · rw [vertexSet_rauzyGraph_eq_of_list
      (T := [[false, false], [false, true], [true, false], [true, true]]) (by decide)]
    ext v; simp
  · rw [edgeSet_rauzyGraph_eq_of_list
      (T := [[false, false, true], [false, true, false], [false, true, true],
        [true, false, false], [true, false, true], [true, true, false],
        [true, true, true]]) (by decide)]
    ext e; simp

/-- Exact vertex and edge cardinalities
`(V(ex4Word.rauzyGraph r).ncard, E(ex4Word.rauzyGraph r).ncard)` and cyclomatic numbers
`(ex4Word.rauzyGraph r).cyclomaticNumber` across orders `r = 1 .. 7`. -/
theorem ex4Word_rauzyGraph_cardinalities :
    (fun r : Fin 7 ↦
      (V(ex4Word.rauzyGraph (r.1 + 1)).ncard, E(ex4Word.rauzyGraph (r.1 + 1)).ncard)) =
      ![(2, 4), (4, 7), (7, 10), (10, 12), (12, 14), (14, 15), (15, 15)] ∧
    (fun r : Fin 7 ↦ (ex4Word.rauzyGraph (r.1 + 1)).cyclomaticNumber) =
      ![3, 4, 4, 3, 3, 2, 1] := by
  refine ⟨?_, ?_⟩
  · funext r
    rw [ncard_vertexSet_rauzyGraph, ncard_edgeSet_rauzyGraph]
    fin_cases r <;> decide
  · funext r
    have hr : r.1 + 1 ≤ ex4Word.length := by rw [ex4Word_length]; omega
    rw [cyclomaticNumber_rauzyGraph hr]
    fin_cases r <;> decide

/-- Verification of the true edges, vertices, and links at orders `1`, `2`, `5`, and `6` where the
drawn diagrams omit or mislabel factors (`false = a`, `true = b`):
1. Order `1` contains the self-loop `bb` at vertex `b`.
2. Order `2` contains the edge `bba` linking `bb` to `ba`.
3. Order `5` contains the length-`6` edge `baabab` linking `baaba` to `aabab`, whereas the
   length-`5` word `aabab` is not an edge of `ex4Word.rauzyGraph 5`.
4. Order `6` contains vertex `bbabbb` and edge `bbabbba` linking `bbabbb` to `babbba`, while
   `abbabbb` links `abbabb` to `bbabbb` rather than `ababbb`. -/
theorem ex4Word_appendix_diagram_discrepancies :
    ([true, true] ∈ E(ex4Word.rauzyGraph 1) ∧
      (ex4Word.rauzyGraph 1).IsLoopAt [true, true] [true]) ∧
    ([true, true, false] ∈ E(ex4Word.rauzyGraph 2) ∧
      (ex4Word.rauzyGraph 2).IsLink [true, true, false] [true, true] [true, false]) ∧
    ([true, false, false, true, false, true] ∈ E(ex4Word.rauzyGraph 5) ∧
      (ex4Word.rauzyGraph 5).IsLink [true, false, false, true, false, true]
        [true, false, false, true, false] [false, false, true, false, true] ∧
      [false, false, true, false, true] ∉ E(ex4Word.rauzyGraph 5)) ∧
    ([true, true, false, true, true, true] ∈ V(ex4Word.rauzyGraph 6) ∧
      [true, true, false, true, true, true, false] ∈ E(ex4Word.rauzyGraph 6) ∧
      (ex4Word.rauzyGraph 6).IsLink [true, true, false, true, true, true, false]
        [true, true, false, true, true, true] [true, false, true, true, true, false] ∧
      (ex4Word.rauzyGraph 6).IsLink [false, true, true, false, true, true, true]
        [false, true, true, false, true, true] [true, true, false, true, true, true] ∧
      ¬ (ex4Word.rauzyGraph 6).IsLink [false, true, true, false, true, true, true]
        [false, true, true, false, true, true] [false, true, false, true, true, true]) := by
  simp only [mem_vertexSet_rauzyGraph, mem_edgeSet_rauzyGraph, rauzyGraph_isLoopAt,
    rauzyGraph_isLink]
  decide

end AppendixRauzyGraphs

/-! ### 4. Small-Circuit Classification Across All Orders -/

section SmallCircuitSpectrum

/-- Explicit family of 13 pairwise distinct canonical small circuits in
`rauzyTotalSmallCircuits ex4Word`, giving `13 ≤ (rauzyTotalSmallCircuits ex4Word).ncard`. -/
theorem ex4Word_thirteen_smallCircuits :
    let circs : Fin 13 → Graph (List Bool) (List Bool) :=
      ![rauzySmallCircuit [false] 1,
        rauzySmallCircuit [true] 1,
        rauzySmallCircuit [false, true] 2,
        rauzySmallCircuit [false, true] 3,
        rauzySmallCircuit [false, true, false] 3,
        rauzySmallCircuit [false, true, true] 3,
        rauzySmallCircuit [false, true, true] 4,
        rauzySmallCircuit [false, true, true] 5,
        rauzySmallCircuit [true, false, true, true] 4,
        rauzySmallCircuit [true, false, true, true] 5,
        rauzySmallCircuit [true, false, false, true, false] 5,
        rauzySmallCircuit [true, false, false, true, false] 6,
        rauzySmallCircuit [true, false, true, true, true, false, true] 7]
    Function.Injective circs ∧
      (∀ i : Fin 13, circs i ∈ rauzyTotalSmallCircuits ex4Word) ∧
      13 ≤ (rauzyTotalSmallCircuits ex4Word).ncard := by
  intro circs
  let seeds : Fin 13 → List Bool :=
    ![[false], [true], [false, true], [false, true], [false, true, false],
      [false, true, true], [false, true, true], [false, true, true],
      [true, false, true, true], [true, false, true, true],
      [true, false, false, true, false], [true, false, false, true, false],
      [true, false, true, true, true, false, true]]
  let orders : Fin 13 → ℕ := ![1, 1, 2, 3, 3, 3, 4, 5, 4, 5, 5, 6, 7]
  have hcirc : ∀ i : Fin 13, circs i = rauzySmallCircuit (seeds i) (orders i) := fun i ↦ by
    fin_cases i <;> rfl
  have hprim : ∀ i : Fin 13, (seeds i).IsPrimitive := fun i ↦ by
    have hall : (List.ofFn seeds).all isPrimitiveBool = true := by decide
    exact isPrimitive_iff_isPrimitiveBool.mpr
      (List.all_eq_true.mp hall (seeds i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hlen : ∀ i : Fin 13, (seeds i).length ≤ orders i := fun i ↦ by
    have hall : (List.finRange 13).all (fun k ↦ decide ((seeds k).length ≤ orders k)) = true := by
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_finRange i))
  have hmem_sc : ∀ i : Fin 13, IsRauzySmallCircuit ex4Word (orders i) (circs i) := fun i ↦ by
    rw [hcirc i, isRauzySmallCircuit_canonical_iff_fin (hprim i) (hlen i)]
    have hall : (List.finRange 13).all (fun k ↦ (List.range (seeds k).length).all fun d ↦
        decide (((seeds k).rotate d).periodicPrefix (orders k + 1) <:+: ex4Word)) = true := by
      decide
    exact List.all_eq_true.mp hall i (List.mem_finRange i)
  have hmem : ∀ i : Fin 13, circs i ∈ rauzyTotalSmallCircuits ex4Word := fun i ↦
    mem_rauzyTotalSmallCircuits.mpr ⟨orders i, hmem_sc i⟩
  have hinj : Function.Injective circs := by
    intro i j heq
    rw [hcirc i, hcirc j] at heq
    obtain ⟨hrot, hord⟩ :=
      (rauzySmallCircuit_eq_iff (hprim i) (hprim j) (hlen i) (hlen j)).mp heq
    have hall : (List.finRange 13).all (fun a ↦ (List.finRange 13).all fun b ↦
        !(orders a == orders b && isRotatedBool (seeds a) (seeds b)) || a == b) = true := by
      decide
    have hbool := List.all_eq_true.mp
      (List.all_eq_true.mp hall i (List.mem_finRange i)) j (List.mem_finRange j)
    have hrb := (isRotated_iff_isRotatedBool (hprim j).ne_nil).mp hrot
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_iff_eq, beq_eq_false_iff_ne, hord, hrb] at hbool
    rcases hbool with (h | h) | hij
    · exact absurd rfl h
    · simp at h
    · exact hij
  have hcard : 13 ≤ (rauzyTotalSmallCircuits ex4Word).ncard := by
    calc 13 = Nat.card (Fin 13) := (Nat.card_fin 13).symm
      _ = (Set.range circs).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ (rauzyTotalSmallCircuits ex4Word).ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) (finite_rauzyTotalSmallCircuits ex4Word)
  exact ⟨hinj, hmem, hcard⟩

/-- Exact small-circuit sets `rauzySmallCircuitSet ex4Word r` for orders `1 ≤ r ≤ 7`, showing
`rauzySmallCircuit [true] 2` as the second small circuit of `ex4Word.rauzyGraph 2`. -/
theorem ex4Word_rauzySmallCircuitSet_orders :
    rauzySmallCircuitSet ex4Word 1 =
      {rauzySmallCircuit [false] 1, rauzySmallCircuit [true] 1} ∧
    rauzySmallCircuitSet ex4Word 2 =
      {rauzySmallCircuit [true] 2, rauzySmallCircuit [false, true] 2} ∧
    rauzySmallCircuitSet ex4Word 3 =
      {rauzySmallCircuit [false, true] 3, rauzySmallCircuit [false, true, false] 3,
        rauzySmallCircuit [false, true, true] 3} ∧
    rauzySmallCircuitSet ex4Word 4 =
      {rauzySmallCircuit [false, true, true] 4, rauzySmallCircuit [true, false, true, true] 4} ∧
    rauzySmallCircuitSet ex4Word 5 =
      {rauzySmallCircuit [false, true, true] 5, rauzySmallCircuit [true, false, true, true] 5,
        rauzySmallCircuit [true, false, false, true, false] 5} ∧
    rauzySmallCircuitSet ex4Word 6 =
      {rauzySmallCircuit [true, false, false, true, false] 6} ∧
    rauzySmallCircuitSet ex4Word 7 =
      {rauzySmallCircuit [true, false, true, true, true, false, true] 7} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds (target := [[false], [true]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[true], [false, true]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[false, true], [false, true, false], [false, true, true]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[false, true, true], [true, false, true, true]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[false, true, true], [true, false, true, true],
        [true, false, false, true, false]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[true, false, false, true, false]]) (by decide)]
    ext C; simp
  · rw [rauzySmallCircuitSet_eq_image_of_matchSeeds
      (target := [[true, false, true, true, true, false, true]]) (by decide)]
    ext C; simp

/-- Order-by-order small-circuit spectrum of `ex4Word`: `rauzySmallCircuitSet ex4Word r` is
nonempty for `1 ≤ r ≤ 7` with counts `(2, 2, 3, 2, 3, 1, 1)` summing to `14`,
`(rauzyTotalSmallCircuits ex4Word).ncard = 14`, and `rauzySmallCircuitSet ex4Word r = ∅` for all
`8 ≤ r`. -/
theorem ex4Word_appendix :
    (∀ r ∈ Finset.Icc 1 7, (rauzySmallCircuitSet ex4Word r).Nonempty) ∧
    (fun r : Fin 7 ↦ rauzySmallCircuitCount ex4Word (r.1 + 1)) = ![2, 2, 3, 2, 3, 1, 1] ∧
    ∑ r ∈ Finset.Icc 1 7, rauzySmallCircuitCount ex4Word r = 14 ∧
    (rauzyTotalSmallCircuits ex4Word).ncard = 14 ∧
    (∀ r : ℕ, 8 ≤ r → rauzySmallCircuitSet ex4Word r = ∅) := by
  have hc1 : rauzySmallCircuitCount ex4Word 1 = 2 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 1)
      (target := [[false], [true]]) (by decide) (by decide)).2
  have hc2 : rauzySmallCircuitCount ex4Word 2 = 2 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 2)
      (target := [[true], [false, true]]) (by decide) (by decide)).2
  have hc3 : rauzySmallCircuitCount ex4Word 3 = 3 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 3)
      (target := [[false, true], [false, true, false], [false, true, true]])
      (by decide) (by decide)).2
  have hc4 : rauzySmallCircuitCount ex4Word 4 = 2 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 4)
      (target := [[false, true, true], [true, false, true, true]])
      (by decide) (by decide)).2
  have hc5 : rauzySmallCircuitCount ex4Word 5 = 3 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 5)
      (target := [[false, true, true], [true, false, true, true],
        [true, false, false, true, false]]) (by decide) (by decide)).2
  have hc6 : rauzySmallCircuitCount ex4Word 6 = 1 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 6)
      (target := [[true, false, false, true, false]]) (by decide) (by simp)).2
  have hc7 : rauzySmallCircuitCount ex4Word 7 = 1 :=
    (ncard_rauzySmallCircuitSet_eq_of_matchSeeds (w := ex4Word) (r := 7)
      (target := [[true, false, true, true, true, false, true]]) (by decide) (by simp)).2
  have hvec :
      (fun r : Fin 7 ↦ rauzySmallCircuitCount ex4Word (r.1 + 1)) = ![2, 2, 3, 2, 3, 1, 1] := by
    funext r
    fin_cases r <;> simp [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  have hne : ∀ r ∈ Finset.Icc 1 7, (rauzySmallCircuitSet ex4Word r).Nonempty := by
    intro r hr
    rw [← Set.ncard_pos (finite_rauzySmallCircuitSet ex4Word r),
      ← rauzySmallCircuitCount_eq_ncard]
    rw [Finset.mem_Icc] at hr
    have hr' : r - 1 < 7 := by omega
    have hval := congrFun hvec ⟨r - 1, hr'⟩
    have hadd : (r - 1) + 1 = r := by omega
    dsimp only at hval
    rw [hadd] at hval
    rw [hval]
    suffices hpos : ∀ k : Fin 7, 0 < ![2, 2, 3, 2, 3, 1, 1] k from hpos ⟨r - 1, hr'⟩
    intro k
    fin_cases k <;> decide
  have hemp : ∀ r : ℕ, 8 ≤ r → rauzySmallCircuitSet ex4Word r = ∅ := by
    intro r hr
    by_cases hlt : r < 22
    · exact rauzySmallCircuitSet_eq_empty_of_Ico (a := 8) (b := 22) (by decide) hr hlt
    · ext C
      simp only [mem_rauzySmallCircuitSet, Set.mem_empty_iff_false, iff_false]
      exact not_isRauzySmallCircuit_of_length_le (by rw [ex4Word_length]; omega) C
  have hsum7 : ∑ r ∈ Finset.Icc 1 7, rauzySmallCircuitCount ex4Word r = 14 := by
    have hIcc7 : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hIcc7]
    simp [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  have htot : (rauzyTotalSmallCircuits ex4Word).ncard = 14 := by
    rw [ncard_rauzyTotalSmallCircuits_eq_sum, ex4Word_length]
    have hsplit : Finset.Icc 1 22 = Finset.Icc 1 7 ∪ Finset.Icc 8 22 := by decide
    have hdisj : _root_.Disjoint (Finset.Icc 1 7) (Finset.Icc 8 22) := by decide
    have hzero : ∑ r ∈ Finset.Icc 8 22, rauzySmallCircuitCount ex4Word r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [rauzySmallCircuitCount_eq_ncard, hemp r hr.1, Set.ncard_empty]
    rw [hsplit, Finset.sum_union hdisj, hsum7, hzero, add_zero]
  exact ⟨hne, hvec, hsum7, htot, hemp⟩

/-- `ex4Word.rauzyGraph r` contains at least one small circuit if and only if `1 ≤ r ≤ 7`. -/
theorem ex4Word_rauzySmallCircuitSet_nonempty_iff (r : ℕ) :
    (rauzySmallCircuitSet ex4Word r).Nonempty ↔ r ∈ Finset.Icc 1 7 := by
  obtain ⟨hne, _, _, _, hemp⟩ := ex4Word_appendix
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, hne r⟩
  have hC' : IsRauzySmallCircuit ex4Word r C := mem_rauzySmallCircuitSet.mp hC
  have h7 : r ≤ 7 := by
    by_contra hlt
    exact Set.notMem_empty C (hemp r (by omega) ▸ hC)
  exact Finset.mem_Icc.mpr ⟨hC'.one_le_r, h7⟩

/-- Complete 14-element decomposition of `rauzyTotalSmallCircuits ex4Word` into
`rauzySmallCircuit [true] 2` together with the 13 distinct canonical circuits of
`ex4Word_thirteen_smallCircuits`. -/
theorem ex4Word_rauzyTotalSmallCircuits_eq :
    let circs : Fin 13 → Graph (List Bool) (List Bool) :=
      ![rauzySmallCircuit [false] 1,
        rauzySmallCircuit [true] 1,
        rauzySmallCircuit [false, true] 2,
        rauzySmallCircuit [false, true] 3,
        rauzySmallCircuit [false, true, false] 3,
        rauzySmallCircuit [false, true, true] 3,
        rauzySmallCircuit [false, true, true] 4,
        rauzySmallCircuit [false, true, true] 5,
        rauzySmallCircuit [true, false, true, true] 4,
        rauzySmallCircuit [true, false, true, true] 5,
        rauzySmallCircuit [true, false, false, true, false] 5,
        rauzySmallCircuit [true, false, false, true, false] 6,
        rauzySmallCircuit [true, false, true, true, true, false, true] 7]
    rauzySmallCircuit [true] 2 ∉ Set.range circs ∧
      rauzyTotalSmallCircuits ex4Word = insert (rauzySmallCircuit [true] 2) (Set.range circs) := by
  intro circs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ex4Word_rauzySmallCircuitSet_orders
  obtain ⟨_, _, _, _, hemp⟩ := ex4Word_appendix
  have hb_prim : ([true] : List Bool).IsPrimitive :=
    isPrimitive_iff_isPrimitiveBool.mpr (by decide)
  have hnot_mem : rauzySmallCircuit [true] 2 ∉ Set.range circs := by
    rintro ⟨i, hi⟩
    let seeds : Fin 13 → List Bool :=
      ![[false], [true], [false, true], [false, true], [false, true, false],
        [false, true, true], [false, true, true], [false, true, true],
        [true, false, true, true], [true, false, true, true],
        [true, false, false, true, false], [true, false, false, true, false],
        [true, false, true, true, true, false, true]]
    let orders : Fin 13 → ℕ := ![1, 1, 2, 3, 3, 3, 4, 5, 4, 5, 5, 6, 7]
    have hcirc : circs i = rauzySmallCircuit (seeds i) (orders i) := by fin_cases i <;> rfl
    have hprim : (seeds i).IsPrimitive := by
      have hall : (List.ofFn seeds).all isPrimitiveBool = true := by decide
      exact isPrimitive_iff_isPrimitiveBool.mpr
        (List.all_eq_true.mp hall (seeds i) (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hlen : (seeds i).length ≤ orders i := by
      have hall : (List.finRange 13).all (fun k ↦ decide ((seeds k).length ≤ orders k)) = true := by
        decide
      exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_finRange i))
    rw [hcirc] at hi
    obtain ⟨hrot, hord⟩ :=
      (rauzySmallCircuit_eq_iff hprim hb_prim hlen (by decide)).mp hi
    have hlen_eq := hrot.perm.length_eq
    revert hord hlen_eq
    fin_cases i <;> decide
  refine ⟨hnot_mem, ?_⟩
  ext C
  simp only [mem_rauzyTotalSmallCircuits, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨r, hC⟩
    have hmem_set : C ∈ rauzySmallCircuitSet ex4Word r := mem_rauzySmallCircuitSet.mpr hC
    have hr1 : 1 ≤ r := hC.one_le_r
    have hr7 : r ≤ 7 := by
      by_contra hgt
      exact Set.notMem_empty C (hemp r (by omega) ▸ hmem_set)
    interval_cases r
    · rw [h1] at hmem_set; rcases hmem_set with rfl | rfl
      exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩]
    · rw [h2] at hmem_set; rcases hmem_set with rfl | rfl
      exacts [Or.inl rfl, Or.inr ⟨2, rfl⟩]
    · rw [h3] at hmem_set; rcases hmem_set with rfl | rfl | rfl
      exacts [Or.inr ⟨3, rfl⟩, Or.inr ⟨4, rfl⟩, Or.inr ⟨5, rfl⟩]
    · rw [h4] at hmem_set; rcases hmem_set with rfl | rfl
      exacts [Or.inr ⟨6, rfl⟩, Or.inr ⟨8, rfl⟩]
    · rw [h5] at hmem_set; rcases hmem_set with rfl | rfl | rfl
      exacts [Or.inr ⟨7, rfl⟩, Or.inr ⟨9, rfl⟩, Or.inr ⟨10, rfl⟩]
    · rw [h6] at hmem_set; rcases hmem_set with rfl; exact Or.inr ⟨11, rfl⟩
    · rw [h7] at hmem_set; rcases hmem_set with rfl; exact Or.inr ⟨12, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · refine ⟨2, ?_⟩
      rw [← mem_rauzySmallCircuitSet, h2]; simp
    · exact mem_rauzyTotalSmallCircuits.mp (ex4Word_thirteen_smallCircuits.2.1 i)

end SmallCircuitSpectrum

end Papers.arxiv_2204_10204

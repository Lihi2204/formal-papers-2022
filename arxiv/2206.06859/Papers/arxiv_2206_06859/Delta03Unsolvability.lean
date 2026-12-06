module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import Papers.arxiv_2206_06859.Defs
public import Papers.arxiv_2206_06859.Delta03Approximations
public import Papers.arxiv_2206_06859.TreeColoring
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.TuringDegree

import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.TuringDegree.EffectiveHindman
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.List

/-!
# Computable Two-Coloring Without $\Delta^0_3$ Hindman Solutions

This module formalizes the $\Delta^0_3$-unsolvability of Hindman's theorem from Section 2 of
Yuke Liao's paper (`arXiv:2206.06859v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `delta03BlockGuessBit`, `delta03Candidates`, `delta03Choice`, `delta03Request`, and
  `delta03Coloring`: the primitive-recursive request construction $a_i(n, k, s)$, candidate sets
  $C_i(k, s)$ of size at most $2^i$, priority index $j(n, w)$, request function $R(n, w) \in B^n$,
  and computable `Fin 2`-coloring $c$.
- `lem_oldlem2` and `lem_c1s2_final2`: double-limit stabilization of $C_i(k, s)$ and priority-free
  request realization for every infinite $\Delta^0_3$ set with weak apartness.
- `prop_result0`, `delta03Coloring_separates`, and
  `not_isRestrictedHindmanSolution_delta03Coloring`: refutation of $\Delta^0_3$ restricted Hindman
  solutions of length at most `3` under weak apartness.
- `hindman_apartness_thinning`, `delta03Coloring_not_isHindmanSolution`, and
  `delta03_unsolvability`: effective apartness thinning and nonexistence of any $\Delta^0_3$
  Hindman solution for `delta03Coloring`.

## Main declarations

- `Papers.arxiv_2206_06859.delta03BlockGuessBit`,
  `Papers.arxiv_2206_06859.delta03Candidates`,
  `Papers.arxiv_2206_06859.delta03Choice`,
  `Papers.arxiv_2206_06859.delta03Request`,
  `Papers.arxiv_2206_06859.delta03Coloring`: priority-bounded request construction and
  computable two-coloring.
- `Papers.arxiv_2206_06859.lem_oldlem2`: double-limit stabilization of `delta03Candidates`.
- `Papers.arxiv_2206_06859.lem_c1s2_final2`: request realization for infinite $\Delta^0_3$ sets
  with weak apartness.
- `Papers.arxiv_2206_06859.prop_result0`: $\Delta^0_3$-unsolvability for
  $\mathrm{HT}^{\le 3}_2$ with weak apartness.
- `Papers.arxiv_2206_06859.hindman_apartness_thinning`: effective apartness thinning lemma.
- `Papers.arxiv_2206_06859.delta03_unsolvability`,
  `Papers.arxiv_2206_06859.delta03Coloring_not_isHindmanSolution`: $\Delta^0_3$-unsolvability
  of Hindman's theorem.

## Source correspondence

- Construction (`mypaper_test.tex:315–347`, `arXiv:2206.06859v1`): `delta03BlockGuessBit`,
  `delta03Candidates`, `delta03Choice`, `delta03Request`, `delta03Coloring`.
- Lemma 2.5 (`\label{lem:oldlem2}`, `mypaper_test.tex:354–370`, `arXiv:2206.06859v1`):
  `lem_oldlem2`.
- Lemma 2.6 (`\label{lem:c1s2:final2}`, `mypaper_test.tex:374–393`, `arXiv:2206.06859v1`):
  `lem_c1s2_final2`.
- Theorem 2.7 (`\label{prop:result0}`, `mypaper_test.tex:397–405`, `arXiv:2206.06859v1`):
  `delta03Coloring_separates`, `not_isRestrictedHindmanSolution_delta03Coloring`, `prop_result0`.
- Lemma 2.8 (`mypaper_test.tex:409–411`, `arXiv:2206.06859v1`): `hindman_apartness_thinning`.
- Theorem 2.9 (`mypaper_test.tex:415–417`, `arXiv:2206.06859v1`):
  `delta03Coloring_not_isHindmanSolution`, `delta03_unsolvability`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

open scoped Computability

/-! ### Private arithmetic, list, and initial-segment helpers -/

private theorem sum_range_two_pow_lt (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem mem_bitBlock_iff_exists_lt {n x : ℕ} :
    x ∈ bitBlock n ↔ ∃ y < 2 ^ n, x = 2 ^ n + y := by
  rw [mem_bitBlock_iff_Ico, pow_succ]
  constructor
  · rintro ⟨hle, hlt⟩
    exact ⟨x - 2 ^ n, by omega, by omega⟩
  · rintro ⟨y, hy, rfl⟩
    omega

private theorem list_pairwise_lt_filter {L : List ℕ} (hL : L.Pairwise (· < ·)) (p : ℕ → Bool) :
    (L.filter p).Pairwise (· < ·) :=
  hL.sublist List.filter_sublist

private theorem list_takeWhile_le_eq_filter (L : List ℕ) (hL : L.Pairwise (· < ·)) (N : ℕ) :
    ∀ x, x ∈ L.takeWhile (fun n ↦ decide (n ≤ N)) ↔ x ∈ L ∧ x ≤ N := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    intro x
    rw [List.pairwise_cons] at hL
    by_cases ha : a ≤ N
    · have htake : (a :: rest).takeWhile (fun n ↦ decide (n ≤ N)) =
          a :: rest.takeWhile (fun n ↦ decide (n ≤ N)) := by simp [ha]
      rw [htake, List.mem_cons, ih hL.2, List.mem_cons]
      exact ⟨by rintro (rfl | ⟨hx, hxN⟩); exacts [⟨Or.inl rfl, ha⟩, ⟨Or.inr hx, hxN⟩],
        by rintro ⟨rfl | hx, hxN⟩; exacts [Or.inl rfl, Or.inr ⟨hx, hxN⟩]⟩
    · have htake : (a :: rest).takeWhile (fun n ↦ decide (n ≤ N)) = [] := by simp [ha]
      rw [htake]
      simp only [List.not_mem_nil, false_iff, not_and, List.mem_cons]
      rintro (rfl | hx_rest)
      · exact ha
      · have := hL.1 x hx_rest; omega

private theorem list_take_toFinset_eq_of_initial {L : List ℕ} (hL : L.Pairwise (· < ·))
    {C : Finset ℕ} {m N : ℕ} (hcard : C.card = m) (hC_sub : ∀ x ∈ C, x ∈ L ∧ x ≤ N)
    (hL_sub : ∀ x ∈ L, x ≤ N → x ∈ C) :
    (L.take m).toFinset = C := by
  let L₁ := L.takeWhile (fun n ↦ decide (n ≤ N))
  let L₂ := L.dropWhile (fun n ↦ decide (n ≤ N))
  have hmem : ∀ x, x ∈ L₁ ↔ x ∈ C := fun x ↦ by
    rw [list_takeWhile_le_eq_filter L hL N x]
    exact ⟨fun ⟨hxL, hxN⟩ ↦ hL_sub x hxL hxN, hC_sub x⟩
  have hnodup_L₁ : L₁.Nodup :=
    (hL.imp ne_of_lt).sublist (List.IsPrefix.sublist (List.takeWhile_prefix _))
  have htoFin : L₁.toFinset = C := by ext x; rw [List.mem_toFinset, hmem x]
  have hlen : L₁.length = m := by rw [← List.toFinset_card_of_nodup hnodup_L₁, htoFin, hcard]
  have hsplit : L₁ ++ L₂ = L := List.takeWhile_append_dropWhile
  rw [show L.take m = L₁ by rw [← hsplit, ← hlen, List.take_left], htoFin]

private theorem exists_finset_initial_segment {S : Set ℕ} (hS : S.Infinite) (m : ℕ) :
    ∃ C : Finset ℕ, C.card = m ∧ (∀ n ∈ C, n ∈ S) ∧
      ∀ y ∈ C, ∀ x ∈ S, x ≤ y → x ∈ C := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ m ih =>
    obtain ⟨C, hcard, hsub, hinit⟩ := ih
    have hex : ∃ n : ℕ, n ∈ S ∧ n ∉ C := (hS.sdiff C.finite_toSet).nonempty
    let z : ℕ := Nat.find hex
    have hz : z ∈ S ∧ z ∉ C := Nat.find_spec hex
    refine ⟨insert z C, Finset.card_insert_of_notMem hz.2 ▸ congrArg Nat.succ hcard, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_insert.1 hn with rfl | hnC <;> [exact hz.1; exact hsub n hnC]
    · intro y hy x hxS hxy
      rcases Finset.mem_insert.1 hy with rfl | hyC
      · by_cases hxC : x ∈ C
        · exact Finset.mem_insert_of_mem hxC
        · have hzx : z ≤ x := by by_contra! hlt; exact Nat.find_min hex hlt ⟨hxS, hxC⟩
          rw [le_antisymm hxy hzx]
          exact Finset.mem_insert_self z C
      · exact Finset.mem_insert_of_mem (hinit y hyC x hxS hxy)

/-! ### Construction of $a_i$, $C_i$, $j$, $R$, and the coloring `delta03Coloring` -/

/-- Block-guess indicator bit $a_i(n, k, s) = \max \{A_i(x, k, s) : x \in B^n\} \in \{0, 1\}$. -/
def delta03BlockGuessBit (i n k s : ℕ) : ℕ :=
  (bitBlock n).sup fun x ↦ delta03Approx i x k s

/-- Unfolding identity for `delta03BlockGuessBit`. -/
theorem delta03BlockGuessBit_def (i n k s : ℕ) :
    delta03BlockGuessBit i n k s = (bitBlock n).sup fun x ↦ delta03Approx i x k s := by
  rfl

/-- Every value of `delta03BlockGuessBit` is at most `1`. -/
theorem delta03BlockGuessBit_le_one (i n k s : ℕ) : delta03BlockGuessBit i n k s ≤ 1 := by
  rw [delta03BlockGuessBit_def]
  exact Finset.sup_le fun x _ ↦ delta03Approx_le_one i x k s

/-- `delta03BlockGuessBit i n k s = 1` iff some `x ∈ bitBlock n` satisfies
`delta03Approx i x k s = 1`. -/
@[simp, grind =]
theorem delta03BlockGuessBit_eq_one_iff {i n k s : ℕ} :
    delta03BlockGuessBit i n k s = 1 ↔ ∃ x ∈ bitBlock n, delta03Approx i x k s = 1 := by
  constructor
  · intro h
    rw [delta03BlockGuessBit_def] at h
    obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup (bitBlock n) (nonempty_bitBlock n)
      (fun x ↦ delta03Approx i x k s)
    exact ⟨x, hx, hsup ▸ h⟩
  · rintro ⟨x, hx, h1⟩
    have hle : delta03BlockGuessBit i n k s ≤ 1 := delta03BlockGuessBit_le_one i n k s
    have hge : 1 ≤ delta03BlockGuessBit i n k s := by
      rw [delta03BlockGuessBit_def, ← h1]
      exact Finset.le_sup (f := fun y ↦ delta03Approx i y k s) hx
    omega

/-- Every value of `delta03BlockGuessBit` is `0` or `1`. -/
theorem delta03BlockGuessBit_eq_zero_or_one (i n k s : ℕ) :
    delta03BlockGuessBit i n k s = 0 ∨ delta03BlockGuessBit i n k s = 1 := by
  have := delta03BlockGuessBit_le_one i n k s
  omega

/-- `delta03BlockGuessBit` is primitive recursive in `(i, n, k, s)`. -/
theorem primrec_delta03BlockGuessBit :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ delta03BlockGuessBit p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let R : ℕ → ℕ × ℕ × ℕ × ℕ → Prop :=
    fun y p ↦ delta03Approx p.1 (2 ^ p.2.1 + y) p.2.2.1 p.2.2.2 = 1
  have hR_prim : PrimrecRel R := by
    have p1 : Primrec fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
    have pn : Primrec fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have pk : Primrec fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have ps : Primrec fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have px : Primrec fun q : ℕ × ℕ × ℕ × ℕ × ℕ ↦ 2 ^ q.2.2.1 + q.1 :=
      Primrec.nat_add.comp (Primrec.nat_pow.comp (Primrec.const 2) pn) Primrec.fst
    have hval := primrec_delta03Approx.comp (p1.pair (px.pair (pk.pair ps)))
    exact PrimrecPred.comp Primrec.eq (hval.pair (Primrec.const 1))
  have hex : PrimrecPred fun p : ℕ × ℕ × ℕ × ℕ ↦ ∃ y < 2 ^ p.2.1, R y p := by
    have hmem := PrimrecRel.exists_mem_list hR_prim
    have hlist : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ List.range (2 ^ p.2.1) :=
      Primrec.list_range.comp
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
    exact (PrimrecPred.comp hmem (hlist.pair Primrec.id)).of_eq fun p ↦ by simp
  have hite : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      if (∃ y < 2 ^ p.2.1, R y p) then (1 : ℕ) else 0 :=
    Primrec.ite hex (Primrec.const 1) (Primrec.const 0)
  refine hite.of_eq fun ⟨i, n, k, s⟩ ↦ ?_
  dsimp only
  split_ifs with h
  · obtain ⟨y, hy, hy1⟩ := h
    exact (delta03BlockGuessBit_eq_one_iff.2
      ⟨2 ^ n + y, mem_bitBlock_iff_exists_lt.2 ⟨y, hy, rfl⟩, hy1⟩).symm
  · rcases delta03BlockGuessBit_eq_zero_or_one i n k s with h0 | h1
    · exact h0.symm
    · exfalso
      obtain ⟨x, hx, hx1⟩ := delta03BlockGuessBit_eq_one_iff.1 h1
      obtain ⟨y, hy, rfl⟩ := mem_bitBlock_iff_exists_lt.1 hx
      exact h ⟨y, hy, hx1⟩

private def delta03CandidatesList (i k s : ℕ) : List ℕ :=
  ((List.range s).filter fun n ↦ decide (i < n ∧ delta03BlockGuessBit i n k s = 1)).take (2 ^ i)

private theorem nodup_delta03CandidatesList (i k s : ℕ) :
    (delta03CandidatesList i k s).Nodup :=
  ((List.nodup_range (n := s)).filter _).take

private theorem primrec_delta03CandidatesList :
    Primrec fun p : ℕ × ℕ × ℕ ↦ delta03CandidatesList p.1 p.2.1 p.2.2 := by
  let R : ℕ → ℕ × ℕ × ℕ → Prop := fun n p ↦ p.1 < n ∧ delta03BlockGuessBit p.1 n p.2.1 p.2.2 = 1
  have hR_prim : PrimrecRel R := by
    have pn : Primrec fun q : ℕ × ℕ × ℕ × ℕ ↦ q.1 := Primrec.fst
    have pi : Primrec fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
    have pk : Primrec fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ps : Primrec fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hc1 : PrimrecRel (fun (n : ℕ) (p : ℕ × ℕ × ℕ) ↦ p.1 < n) :=
      PrimrecPred.comp Primrec.nat_lt (pi.pair pn)
    have hbit := primrec_delta03BlockGuessBit.comp (pi.pair (pn.pair (pk.pair ps)))
    have hc2 : PrimrecRel (fun (n : ℕ) (p : ℕ × ℕ × ℕ) ↦
        delta03BlockGuessBit p.1 n p.2.1 p.2.2 = 1) :=
      PrimrecPred.comp Primrec.eq (hbit.pair (Primrec.const 1))
    exact hc1.and hc2
  have hfilt : Primrec fun p : ℕ × ℕ × ℕ ↦
      (List.range p.2.2).filter (fun n ↦ decide (R n p)) :=
    (PrimrecRel.listFilter hR_prim).comp
      (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) Primrec.id
  have hpow : Primrec fun p : ℕ × ℕ × ℕ ↦ 2 ^ p.1 :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst
  exact (Primrec.list_take.comp hpow hfilt).of_eq fun ⟨i, k, s⟩ ↦ rfl

/-- Candidate set $C_i(k, s)$ consisting of the first $2^i$ numbers $n \in (i, s)$ with
`delta03BlockGuessBit i n k s = 1` (or all such numbers if fewer than $2^i$ exist). -/
def delta03Candidates (i k s : ℕ) : Finset ℕ :=
  (delta03CandidatesList i k s).toFinset

/-- Unfolding identity for `delta03Candidates`. -/
theorem delta03Candidates_def (i k s : ℕ) :
    delta03Candidates i k s =
      (((List.range s).filter fun n ↦
        decide (i < n ∧ delta03BlockGuessBit i n k s = 1)).take (2 ^ i)).toFinset := by
  rfl

/-- At stage `s = 0`, the candidate set `delta03Candidates i k 0` is empty. -/
@[simp]
theorem delta03Candidates_zero_right (i k : ℕ) : delta03Candidates i k 0 = ∅ := by
  simp [delta03Candidates_def]

/-- Every candidate set `delta03Candidates i k s` has cardinality at most `2 ^ i`. -/
theorem card_delta03Candidates_le (i k s : ℕ) :
    (delta03Candidates i k s).card ≤ 2 ^ i := by
  rw [delta03Candidates, List.toFinset_card_of_nodup (nodup_delta03CandidatesList i k s),
    delta03CandidatesList, List.length_take]
  exact Nat.min_le_left _ _

/-- Every member `n ∈ delta03Candidates i k s` satisfies `i < n`, `n < s`, and
`delta03BlockGuessBit i n k s = 1`. -/
theorem mem_delta03Candidates_imp {i k s n : ℕ} (hn : n ∈ delta03Candidates i k s) :
    i < n ∧ n < s ∧ delta03BlockGuessBit i n k s = 1 := by
  rw [delta03Candidates, List.mem_toFinset, delta03CandidatesList] at hn
  have hfilt := List.mem_of_mem_take hn
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hfilt
  exact ⟨hfilt.2.1, hfilt.1, hfilt.2.2⟩

/-- Membership `n ∈ delta03Candidates i k s` is primitive recursive in `(n, i, k, s)`. -/
theorem primrecPred_mem_delta03Candidates :
    PrimrecPred fun p : ℕ × ℕ × ℕ × ℕ ↦ p.1 ∈ delta03Candidates p.2.1 p.2.2.1 p.2.2.2 := by
  have hp : PrimrecPred fun p : ℕ × ℕ × ℕ × ℕ ↦
      ∃ y ∈ delta03CandidatesList p.2.1 p.2.2.1 p.2.2.2, y = p.1 :=
    (PrimrecRel.exists_mem_list Primrec.eq).comp
      (primrec_delta03CandidatesList.comp Primrec.snd) Primrec.fst
  refine hp.of_eq fun ⟨n, i, k, s⟩ ↦ ?_
  simp only [delta03Candidates, List.mem_toFinset, exists_eq_right]

/-- Priority index $j(n, w) = \min (\{i < n : n \in C_i(\lambda(w), \mu(w))\} \cup \{n\})$. -/
def delta03Choice (n w : ℕ) : ℕ :=
  (insert n ((Finset.range n).filter fun i ↦
    n ∈ delta03Candidates i (lam w) (mu w))).min' (Finset.insert_nonempty _ _)

/-- Unfolding identity for `delta03Choice`. -/
theorem delta03Choice_def (n w : ℕ) :
    delta03Choice n w =
      (insert n ((Finset.range n).filter fun i ↦
        n ∈ delta03Candidates i (lam w) (mu w))).min' (Finset.insert_nonempty _ _) := by
  rfl

/-- The priority index `delta03Choice n w` is at most `n`. -/
theorem delta03Choice_le (n w : ℕ) : delta03Choice n w ≤ n := by
  rw [delta03Choice_def]
  exact Finset.min'_le _ n (Finset.mem_insert_self _ _)

private theorem delta03Choice_eq_of_minimal {n w i : ℕ} (hi : i < n)
    (hmem : n ∈ delta03Candidates i (lam w) (mu w))
    (hmin : ∀ j < i, n ∉ delta03Candidates j (lam w) (mu w)) :
    delta03Choice n w = i := by
  rw [delta03Choice_def]
  refine le_antisymm ?_ (Finset.le_min' _ _ _ fun j hj ↦ ?_)
  · exact Finset.min'_le _ i (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hmem⟩))
  · rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact hi.le
    · by_contra! hlt
      exact hmin j hlt (Finset.mem_filter.1 hj').2

private theorem delta03Choice_eq_headD (n w : ℕ) :
    delta03Choice n w =
      (((List.range n).filter fun i ↦
        decide (n ∈ delta03Candidates i (lam w) (mu w))).head?).getD n := by
  let L := (List.range n).filter fun i ↦ decide (n ∈ delta03Candidates i (lam w) (mu w))
  have hL_pw : L.Pairwise (· < ·) := list_pairwise_lt_filter List.pairwise_lt_range _
  change delta03Choice n w = L.head?.getD n
  cases hL : L with
  | nil =>
    have hnone : ∀ i < n, n ∉ delta03Candidates i (lam w) (mu w) := by
      intro i hi hmem
      have : i ∈ L := by simp [L, hi, hmem]
      rw [hL] at this
      simp at this
    have hfilt :
        (Finset.range n).filter (fun i ↦ n ∈ delta03Candidates i (lam w) (mu w)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      exact hnone i
    simp [delta03Choice_def, hfilt]
  | cons a rest =>
    have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    have ha_spec : a < n ∧ n ∈ delta03Candidates a (lam w) (mu w) := by
      simpa [L] using ha_mem
    have hmin : ∀ j < a, n ∉ delta03Candidates j (lam w) (mu w) := by
      intro j hj hmem
      have hj_mem : j ∈ L := by simp [L, hj.trans ha_spec.1, hmem]
      rw [hL, List.mem_cons] at hj_mem
      rcases hj_mem with rfl | hj_rest
      · omega
      · have hpw : (a :: rest).Pairwise (· < ·) := hL ▸ hL_pw
        have hlt : a < j := (List.pairwise_cons.1 hpw).1 j hj_rest
        omega
    simp [delta03Choice_eq_of_minimal ha_spec.1 ha_spec.2 hmin]

/-- The priority index `delta03Choice` is primitive recursive in `(n, w)`. -/
theorem primrec_delta03Choice : Primrec₂ delta03Choice := by
  let R : ℕ → ℕ × ℕ → Prop := fun i p ↦ p.1 ∈ delta03Candidates i (lam p.2) (mu p.2)
  have hR_prim : PrimrecRel R := by
    have p1 : Primrec fun q : ℕ × ℕ × ℕ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
    have pi : Primrec fun q : ℕ × ℕ × ℕ ↦ q.1 := Primrec.fst
    have pw : Primrec fun q : ℕ × ℕ × ℕ ↦ q.2.2 := Primrec.snd.comp Primrec.snd
    exact primrecPred_mem_delta03Candidates.comp
      (p1.pair (pi.pair ((primrec_lam.comp pw).pair (primrec_mu.comp pw))))
  have hfilt : Primrec fun p : ℕ × ℕ ↦
      (List.range p.1).filter (fun i ↦ decide (R i p)) :=
    (PrimrecRel.listFilter hR_prim).comp (Primrec.list_range.comp Primrec.fst) Primrec.id
  have hhead : Primrec fun p : ℕ × ℕ ↦
      (((List.range p.1).filter (fun i ↦ decide (R i p))).head?).getD p.1 :=
    Primrec.option_getD.comp (Primrec.list_head?.comp hfilt) Primrec.fst
  exact Primrec₂.mk (hhead.of_eq fun ⟨n, w⟩ ↦ (delta03Choice_eq_headD n w).symm)

/-- Request function
$R(n, w) = \min (\{x \in B^n : A_{j(n, w)}(x, \lambda(w), \mu(w)) = 1\} \cup \{2^{n+1} - 1\})$. -/
def delta03Request (n w : ℕ) : ℕ :=
  (insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun x ↦
    delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1)).min'
    (Finset.insert_nonempty _ _)

/-- Unfolding identity for `delta03Request`. -/
theorem delta03Request_def (n w : ℕ) :
    delta03Request n w =
      (insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun x ↦
        delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1)).min'
        (Finset.insert_nonempty _ _) := by
  rfl

/-- Every request value `delta03Request n w` lies in `bitBlock n`. -/
theorem delta03Request_mem_bitBlock (n w : ℕ) : delta03Request n w ∈ bitBlock n := by
  have hmem := Finset.min'_mem
    (insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun x ↦
      delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1))
    (Finset.insert_nonempty _ _)
  rw [← delta03Request_def] at hmem
  rcases Finset.mem_insert.1 hmem with heq | hfilt
  · exact heq ▸ two_pow_succ_sub_one_mem_bitBlock n
  · exact (Finset.mem_filter.1 hfilt).1

private theorem delta03Request_eq_of_unique {n w x : ℕ} (hx_blk : x ∈ bitBlock n)
    (hx1 : delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1)
    (huniq : ∀ y ∈ bitBlock n, y ≠ x → delta03Approx (delta03Choice n w) y (lam w) (mu w) ≠ 1) :
    delta03Request n w = x := by
  have hx_mem : x ∈ insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun y ↦
      delta03Approx (delta03Choice n w) y (lam w) (mu w) = 1) :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx_blk, hx1⟩)
  have hle : delta03Request n w ≤ x := Finset.min'_le _ x hx_mem
  have hmem := Finset.min'_mem
    (insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun y ↦
      delta03Approx (delta03Choice n w) y (lam w) (mu w) = 1))
    (Finset.insert_nonempty _ _)
  rw [← delta03Request_def] at hmem
  rcases Finset.mem_insert.1 hmem with heq | hfilt
  · have hx_le : x ≤ 2 ^ (n + 1) - 1 := le_two_pow_succ_sub_one_of_mem_bitBlock hx_blk
    omega
  · have hfilt' := Finset.mem_filter.1 hfilt
    by_contra hne
    exact huniq (delta03Request n w) hfilt'.1 hne hfilt'.2

private theorem delta03Request_eq_headD (n w : ℕ) :
    delta03Request n w =
      ((((List.range (2 ^ n)).map (fun y ↦ 2 ^ n + y)).filter fun x ↦
        decide (delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1)).head?).getD
        (2 ^ (n + 1) - 1) := by
  let BList := (List.range (2 ^ n)).map (fun y ↦ 2 ^ n + y)
  have hBList_pw : BList.Pairwise (· < ·) := by
    have hinj : ∀ a b, a < b → 2 ^ n + a < 2 ^ n + b := fun _ _ h ↦ by omega
    exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h ↦ hinj _ _ h)
  have hBList_mem : ∀ x, x ∈ BList ↔ x ∈ bitBlock n := fun x ↦ by
    simp only [BList, List.mem_map, List.mem_range, mem_bitBlock_iff_exists_lt]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩⟩
  let L := BList.filter fun x ↦ decide (delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1)
  have hL_pw : L.Pairwise (· < ·) := list_pairwise_lt_filter hBList_pw _
  change delta03Request n w = L.head?.getD (2 ^ (n + 1) - 1)
  cases hL : L with
  | nil =>
    have hfilt_empty : ((bitBlock n).filter fun x ↦
        delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx h1
      have : x ∈ L := by simp [L, (hBList_mem x).2 hx, h1]
      rw [hL] at this
      simp at this
    simp [delta03Request_def, hfilt_empty]
  | cons a rest =>
    have ha_mem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    have ha_spec : a ∈ bitBlock n ∧ delta03Approx (delta03Choice n w) a (lam w) (mu w) = 1 := by
      simpa [L, hBList_mem] using ha_mem
    have hmin : ∀ x ∈ insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun x ↦
        delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1), a ≤ x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hfilt
      · exact le_two_pow_succ_sub_one_of_mem_bitBlock ha_spec.1
      · have hx' := Finset.mem_filter.1 hfilt
        have hx_mem : x ∈ L := by simp [L, (hBList_mem x).2 hx'.1, hx'.2]
        rw [hL, List.mem_cons] at hx_mem
        rcases hx_mem with rfl | hx_rest
        · exact le_rfl
        · exact ((List.pairwise_cons.1 (hL ▸ hL_pw)).1 x hx_rest).le
    have ha_in : a ∈ insert (2 ^ (n + 1) - 1) ((bitBlock n).filter fun x ↦
        delta03Approx (delta03Choice n w) x (lam w) (mu w) = 1) :=
      Finset.mem_insert_of_mem (Finset.mem_filter.2 ha_spec)
    have hmin_eq : delta03Request n w = a := by
      rw [delta03Request_def]
      exact le_antisymm (Finset.min'_le _ a ha_in) (Finset.le_min' _ _ _ hmin)
    simpa using hmin_eq

/-- The request function `delta03Request` is primitive recursive in `(n, w)`. -/
theorem primrec_delta03Request : Primrec₂ delta03Request := by
  have hBList : Primrec fun p : ℕ × ℕ ↦ (List.range (2 ^ p.1)).map (fun y ↦ 2 ^ p.1 + y) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst))
      (Primrec.nat_add.comp
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
        Primrec.snd).to₂
  let R : ℕ → ℕ × ℕ → Prop :=
    fun x p ↦ delta03Approx (delta03Choice p.1 p.2) x (lam p.2) (mu p.2) = 1
  have hR_prim : PrimrecRel R := by
    have px : Primrec fun q : ℕ × ℕ × ℕ ↦ q.1 := Primrec.fst
    have pn : Primrec fun q : ℕ × ℕ × ℕ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
    have pw : Primrec fun q : ℕ × ℕ × ℕ ↦ q.2.2 := Primrec.snd.comp Primrec.snd
    have hj := primrec_delta03Choice.comp pn pw
    have hval := primrec_delta03Approx.comp
      (hj.pair (px.pair ((primrec_lam.comp pw).pair (primrec_mu.comp pw))))
    exact PrimrecPred.comp Primrec.eq (hval.pair (Primrec.const 1))
  have hfilt : Primrec fun p : ℕ × ℕ ↦
      ((List.range (2 ^ p.1)).map (fun y ↦ 2 ^ p.1 + y)).filter (fun x ↦ decide (R x p)) :=
    (PrimrecRel.listFilter hR_prim).comp hBList Primrec.id
  have hdef : Primrec fun p : ℕ × ℕ ↦ 2 ^ (p.1 + 1) - 1 :=
    Primrec.nat_sub.comp (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
      (Primrec.const 1)
  have hres := Primrec.option_getD.comp (Primrec.list_head?.comp hfilt) hdef
  exact Primrec₂.mk (hres.of_eq fun ⟨n, w⟩ ↦ (delta03Request_eq_headD n w).symm)

/-- The request function `delta03Request` is total computable in `(n, w)`. -/
theorem computable₂_delta03Request : Computable₂ delta03Request :=
  primrec_delta03Request.to_comp

/-- Computable two-coloring `c : ℕ → Fin 2` induced by the request tree for `delta03Request`. -/
def delta03Coloring : ℕ → Fin 2 :=
  treeColoring 2 delta03Request

/-- Unfolding identity for `delta03Coloring`. -/
theorem delta03Coloring_def : delta03Coloring = treeColoring 2 delta03Request := by
  rfl

/-- Pointwise evaluation of `delta03Coloring`. -/
@[simp]
theorem delta03Coloring_apply (w : ℕ) :
    delta03Coloring w = treeColoring 2 delta03Request w := by
  rfl

/-- `delta03Coloring` is total computable (recursive). -/
theorem computable_delta03Coloring : Computable delta03Coloring :=
  computable_treeColoring computable₂_delta03Request

/-- Whenever `n < lam w`, `w` and `w + delta03Request n w` receive distinct colors under
`delta03Coloring`. -/
theorem delta03Coloring_ne_add {n w : ℕ} (hn : n < lam w) :
    delta03Coloring w ≠ delta03Coloring (w + delta03Request n w) :=
  treeColoring_two_ne delta03Request_mem_bitBlock hn

/-! ### Stabilization, priority realization, and $\Delta^0_3$ unsolvability -/

/-- **Lemma 2.5**: For any index `i` representing an infinite set `A` with
weak apartness, there exists a finite set `C` of size `2 ^ i` consisting of indices `n > i` with
`B^n ∩ A` nonempty such that `delta03Candidates i k s = C` in the double limit `lim_k lim_s`. -/
theorem lem_oldlem2 {i : ℕ} {A : Set ℕ} (hrep : RepresentsDelta03 i A) (hinf : A.Infinite)
    (hw : HasWeakApartness A) :
    ∃ C : Finset ℕ, C.card = 2 ^ i ∧
      (∀ n ∈ C, i < n ∧ ((bitBlock n : Set ℕ) ∩ A).Nonempty) ∧
      ∃ K : ℕ, ∀ k > K, ∃ s_k : ℕ, ∀ s > s_k, delta03Candidates i k s = C := by
  classical
  let S : Set ℕ := {n : ℕ | i < n ∧ ((bitBlock n : Set ℕ) ∩ A).Nonempty}
  have hS_inf : S.Infinite := hw.infinite_blocks_gt hinf i
  obtain ⟨C, hC_card, hC_sub, hC_init⟩ := exists_finset_initial_segment hS_inf (2 ^ i)
  have hC_ne : C.Nonempty := Finset.card_pos.1 (hC_card ▸ by positivity)
  let N : ℕ := C.max' hC_ne
  have hN_mem : N ∈ C := Finset.max'_mem C hC_ne
  obtain ⟨K, hK⟩ := hrep.eventually_finset (bitBlockLe N)
  refine ⟨C, hC_card, hC_sub, K, fun k hk ↦ ?_⟩
  obtain ⟨s₁, hs₁⟩ := hK k hk
  refine ⟨max s₁ N, fun s hs ↦ ?_⟩
  have hs_s₁ : s₁ < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hNs : N < s := lt_of_le_of_lt (le_max_right _ _) hs
  have hbit_eq : ∀ n ≤ N,
      delta03BlockGuessBit i n k s = 1 ↔ ((bitBlock n : Set ℕ) ∩ A).Nonempty := by
    intro n hn
    rw [delta03BlockGuessBit_eq_one_iff]
    constructor
    · rintro ⟨x, hx, hx1⟩
      have hx_le : x ∈ bitBlockLe N := bitBlock_subset_bitBlockLe hn hx
      have hind := hs₁ s hs_s₁ x hx_le
      rw [hind, Set.indicator_apply] at hx1
      by_cases hxA : x ∈ A
      · exact ⟨x, hx, hxA⟩
      · simp [hxA] at hx1
    · rintro ⟨x, hx, hxA⟩
      have hx_le : x ∈ bitBlockLe N := bitBlock_subset_bitBlockLe hn hx
      have hind := hs₁ s hs_s₁ x hx_le
      simp only [Set.indicator_of_mem hxA 1, Pi.one_apply] at hind
      exact ⟨x, hx, hind⟩
  let L := (List.range s).filter fun n ↦ decide (i < n ∧ delta03BlockGuessBit i n k s = 1)
  have hL_pw : L.Pairwise (· < ·) := list_pairwise_lt_filter List.pairwise_lt_range _
  have hC_L : ∀ x ∈ C, x ∈ L ∧ x ≤ N := by
    intro x hx
    have hxN : x ≤ N := Finset.le_max' C x hx
    have hxS := hC_sub x hx
    refine ⟨?_, hxN⟩
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨lt_of_le_of_lt hxN hNs, hxS.1, (hbit_eq x hxN).2 hxS.2⟩
  have hL_C : ∀ x ∈ L, x ≤ N → x ∈ C := by
    intro x hxL hxN
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at hxL
    have hxS : x ∈ S := ⟨hxL.2.1, (hbit_eq x hxN).1 hxL.2.2⟩
    exact hC_init N hN_mem x hxS hxN
  change (L.take (2 ^ i)).toFinset = C
  exact list_take_toFinset_eq_of_initial hL_pw hC_card hC_L hL_C

/-- **Lemma 2.6**: For any index `i` representing an infinite set `A`
with weak apartness, there exists a finite nonempty subset `X ⊆ A` such that for all sufficiently
large `k = lam w` and sufficiently large `s = mu w`, some `x ∈ X` satisfies
`delta03Request (mu x) w = x`. -/
theorem lem_c1s2_final2 {i : ℕ} {A : Set ℕ} (hrep : RepresentsDelta03 i A) (hinf : A.Infinite)
    (hw : HasWeakApartness A) :
    ∃ X : Finset ℕ, (X : Set ℕ) ⊆ A ∧ X.Nonempty ∧
      ∃ K : ℕ, ∀ k > K, ∃ s_k : ℕ, ∀ s > s_k, ∀ w : ℕ,
        lam w = k → mu w = s → ∃ x ∈ X, delta03Request (mu x) w = x := by
  classical
  obtain ⟨C, hC_card, hC_spec, K₁, hC_lim⟩ := lem_oldlem2 hrep hinf hw
  have hC_ne : C.Nonempty := Finset.card_pos.1 (hC_card ▸ by positivity)
  let N : ℕ := C.max' hC_ne
  obtain ⟨K₂, hK₂⟩ := hrep.eventually_finset (bitBlockLe N)
  let X : Finset ℕ := (C.biUnion bitBlock).filter (· ∈ A)
  have hX_sub : (X : Set ℕ) ⊆ A := fun x hx ↦ (Finset.mem_filter.1 hx).2
  have hX_ne : X.Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hC_ne
    obtain ⟨x₀, hx₀_blk, hx₀A⟩ := (hC_spec n₀ hn₀).2
    refine ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨n₀, hn₀, hx₀_blk⟩, hx₀A⟩⟩
  refine ⟨X, hX_sub, hX_ne, max K₁ K₂, fun k hk ↦ ?_⟩
  obtain ⟨s₁, hs₁⟩ := hC_lim k (lt_of_le_of_lt (le_max_left _ _) hk)
  obtain ⟨s₂, hs₂⟩ := hK₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
  refine ⟨max s₁ s₂, fun s hs w hlam hmu ↦ ?_⟩
  have hcand_eq : delta03Candidates i k s = C :=
    hs₁ s (lt_of_le_of_lt (le_max_left _ _) hs)
  have happrox_eq : ∀ x ∈ bitBlockLe N, delta03Approx i x k s = A.indicator 1 x :=
    hs₂ s (lt_of_le_of_lt (le_max_right _ _) hs)
  let U : Finset ℕ := (Finset.range i).biUnion fun j ↦ delta03Candidates j k s
  have hU_card : U.card < C.card := by
    calc
      U.card ≤ ∑ j ∈ Finset.range i, (delta03Candidates j k s).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range i, 2 ^ j :=
        Finset.sum_le_sum fun j _ ↦ card_delta03Candidates_le j k s
      _ < 2 ^ i := sum_range_two_pow_lt i
      _ = C.card := hC_card.symm
  have hnot_sub : ¬ C ⊆ U := fun hsub ↦
    not_le_of_gt hU_card (Finset.card_le_card hsub)
  obtain ⟨n, hnC, hnU⟩ := Finset.not_subset.1 hnot_sub
  have hn_cand : n ∈ delta03Candidates i (lam w) (mu w) := by
    rw [hlam, hmu, hcand_eq]
    exact hnC
  have hn_not_prev : ∀ j < i, n ∉ delta03Candidates j (lam w) (mu w) := by
    intro j hj hmem
    rw [hlam, hmu] at hmem
    exact hnU (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hmem⟩)
  have hchoice : delta03Choice n w = i :=
    delta03Choice_eq_of_minimal (hC_spec n hnC).1 hn_cand hn_not_prev
  obtain ⟨x, hx_blk, hxA⟩ := (hC_spec n hnC).2
  have hx_mem_X : x ∈ X :=
    Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨n, hnC, hx_blk⟩, hxA⟩
  have hmu_x : mu x = n := (mem_bitBlock_iff.1 hx_blk).2
  have hnN : n ≤ N := Finset.le_max' C n hnC
  have hreq : delta03Request n w = x := by
    apply delta03Request_eq_of_unique hx_blk
    · simp only [hchoice, hlam, hmu, happrox_eq x (bitBlock_subset_bitBlockLe hnN hx_blk),
        Set.indicator_of_mem hxA 1, Pi.one_apply]
    · intro y hy_blk hy_ne
      rw [hchoice, hlam, hmu, happrox_eq y (bitBlock_subset_bitBlockLe hnN hy_blk)]
      have hy_notA : y ∉ A := by
        intro hyA
        exact hy_ne ((hasWeakApartness_iff.1 hw).1 n ⟨hy_blk, hyA⟩ ⟨hx_blk, hxA⟩)
      rw [Set.indicator_of_notMem hy_notA 1]
      decide
  exact ⟨x, hx_mem_X, hmu_x ▸ hreq⟩

/-- Concrete witness separation for `delta03Coloring`: every infinite $\Delta^0_3$ set `A` with
weak apartness contains `x ≪ w₁ ≪ w₂` such that `delta03Coloring (w₁ + w₂) ≠
delta03Coloring (x + w₁ + w₂)`. -/
theorem delta03Coloring_separates {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A))
    (hinf : A.Infinite) (hw : HasWeakApartness A) :
    ∃ x w₁ w₂ : ℕ, x ∈ A ∧ w₁ ∈ A ∧ w₂ ∈ A ∧
      BinaryApart x w₁ ∧ BinaryApart w₁ w₂ ∧
      delta03Coloring (w₁ + w₂) ≠ delta03Coloring (x + w₁ + w₂) := by
  obtain ⟨i, hrep⟩ := prop_limit1 hA
  obtain ⟨X, hX_sub, _, K, hK⟩ := lem_c1s2_final2 hrep hinf hw
  let L : ℕ := max K (X.sup mu)
  obtain ⟨w₁, hw₁A, hw₁_pos, hlam₁⟩ := hw.exists_mem_gt_lam_gt hinf 0 L
  have hK_lt : K < lam w₁ := lt_of_le_of_lt (le_max_left _ _) hlam₁
  obtain ⟨s_k, hs_k⟩ := hK (lam w₁) hK_lt
  obtain ⟨w₂, hw₂A, hw₁₂, hlam₂⟩ := hw.exists_mem_binaryApart hinf hw₁_pos (max (mu w₁) s_k)
  have hmu₂ : s_k < mu w₂ :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hlam₂) (lam_le_mu hw₁₂.pos_right)
  obtain ⟨x, hxX, hreq⟩ := hs_k (mu w₂) hmu₂ (w₁ + w₂) hw₁₂.lam_add hw₁₂.mu_add
  have hxA : x ∈ A := hX_sub hxX
  have hx_blk : x ∈ bitBlock (mu x) := by
    have hmem := delta03Request_mem_bitBlock (mu x) (w₁ + w₂)
    rwa [hreq] at hmem
  have hx_pos : 0 < x := (mem_bitBlock_iff.1 hx_blk).1
  have hmu_x_lt : mu x < lam w₁ := by
    have hsup : mu x ≤ X.sup mu := Finset.le_sup (f := mu) hxX
    exact lt_of_le_of_lt (hsup.trans (le_max_right _ _)) hlam₁
  have hxw₁ : BinaryApart x w₁ := binaryApart_iff.2 ⟨hx_pos, hw₁_pos, hmu_x_lt⟩
  have hmu_x_sum : mu x < lam (w₁ + w₂) := hw₁₂.lam_add ▸ hmu_x_lt
  have hne := delta03Coloring_ne_add hmu_x_sum
  rw [hreq, show w₁ + w₂ + x = x + w₁ + w₂ by omega] at hne
  exact ⟨x, w₁, w₂, hxA, hw₁A, hw₂A, hxw₁, hw₁₂, hne⟩

/-- `delta03Coloring` admits no $\Delta^0_3$ `3`-restricted Hindman solution with weak
apartness. -/
theorem not_isRestrictedHindmanSolution_delta03Coloring {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A)) (hw : HasWeakApartness A) :
    ¬ Combinatorics.IsRestrictedHindmanSolution 3 delta03Coloring A := by
  intro hsol
  obtain ⟨x, w₁, w₂, hxA, hw₁A, hw₂A, hxw₁, hw₁₂, hne⟩ :=
    delta03Coloring_separates hA hsol.infinite hw
  have hxw₂ : BinaryApart x w₂ := hxw₁.trans hw₁₂
  have hw₁₂_mem : w₁ + w₂ ∈ A.finiteSumsLe 3 :=
    Set.add_mem_finiteSumsLe (by decide : 2 ≤ 3) hw₁A hw₂A hw₁₂.ne
  have hsum3_mem : x + w₁ + w₂ ∈ A.finiteSumsLe 3 :=
    Set.add_three_mem_finiteSumsLe (le_refl 3) hxA hw₁A hw₂A hxw₁.ne hxw₂.ne hw₁₂.ne
  exact Combinatorics.not_isRestrictedHindmanSolution_of_ne hw₁₂_mem hsum3_mem hne hsol

/-- **Theorem 2.7**: There exists a computable `Fin 2`-coloring `c`
(witnessed by `delta03Coloring`) such that every infinite $\Delta^0_3$ set `A` with weak apartness
contains `x ≪ w₁ ≪ w₂` with `c (w₁ + w₂) ≠ c (x + w₁ + w₂)`, and hence is not a `3`-restricted
Hindman solution for `c`. -/
theorem prop_result0 :
    ∃ c : ℕ → Fin 2, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) →
        A.Infinite → HasWeakApartness A →
        (∃ x w₁ w₂ : ℕ, x ∈ A ∧ w₁ ∈ A ∧ w₂ ∈ A ∧
          BinaryApart x w₁ ∧ BinaryApart w₁ w₂ ∧
          c (w₁ + w₂) ≠ c (x + w₁ + w₂)) ∧
        ¬ Combinatorics.IsRestrictedHindmanSolution 3 c A := by
  refine ⟨delta03Coloring, computable_delta03Coloring, fun A hA hinf hw ↦ ?_⟩
  exact ⟨delta03Coloring_separates hA hinf hw,
    not_isRestrictedHindmanSolution_delta03Coloring hA hw⟩

/-- **Lemma 2.8 (Hindman 1974)**: Every infinite set `A : Set ℕ` contains an infinite subset
`B ≤ᵀ A` having apartness such that `B.finiteSums ⊆ A.finiteSums`. -/
theorem hindman_apartness_thinning {A : Set ℕ} (hinf : A.Infinite) :
    ∃ B : Set ℕ, B.Infinite ∧ B.oracle ≤ᵀ A.oracle ∧ HasApartness B ∧
      B.finiteSums ⊆ A.finiteSums := by
  obtain ⟨b, hb_mono, _, hb_pos, hb_apart, hfs_sub, hred⟩ :=
    PaperLib.Computability.exists_strictMono_computableIn_apartness_finiteSums_subset hinf
  have hstep : ∀ k : ℕ, BinaryApart (b k) (b (k + 1)) := fun k ↦ by
    rw [binaryApart_iff, mu_def, lam_def]
    exact ⟨hb_pos k, hb_pos (k + 1), hb_apart k⟩
  have hchain : ∀ i d : ℕ, BinaryApart (b i) (b (i + 1 + d)) := by
    intro i d
    induction d with
    | zero => exact hstep i
    | succ d ih => exact ih.trans (hstep (i + 1 + d))
  have hB_ap : HasApartness (Set.range b) := by
    rw [hasApartness_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hb_pos k
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hij' : i < j := hb_mono.lt_iff_lt.1 hij
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
      exact hchain i d
  exact ⟨Set.range b, Set.infinite_range_of_injective hb_mono.injective, hred, hB_ap, hfs_sub⟩

/-- `delta03Coloring` admits no $\Delta^0_3$ Hindman solution. -/
theorem delta03Coloring_not_isHindmanSolution {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A)) :
    ¬ Combinatorics.IsHindmanSolution delta03Coloring A := by
  intro hsol
  obtain ⟨B, hB_inf, hB_red, hB_ap, hB_fs⟩ := hindman_apartness_thinning hsol.infinite
  have hA_jump : A.oracle ≤ᵀ (Set.jump^[2] (∅ : Set ℕ)).oracle :=
    PaperLib.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hA
  have hB_jump : B.oracle ≤ᵀ (Set.jump^[2] (∅ : Set ℕ)).oracle := hB_red.trans hA_jump
  have hB_delta : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ B) :=
    PaperLib.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hB_jump
  have hB_sol : Combinatorics.IsRestrictedHindmanSolution 3 delta03Coloring B :=
    (hsol.of_finiteSums_subset hB_fs hB_inf).isRestrictedHindmanSolution 3
  exact not_isRestrictedHindmanSolution_delta03Coloring hB_delta hB_ap.hasWeakApartness hB_sol

/-- **Theorem 2.9**: There exists a computable `Fin 2`-coloring of `ℕ` without any $\Delta^0_3$
Hindman solution. -/
theorem delta03_unsolvability :
    ∃ c : ℕ → Fin 2, Computable c ∧
      ∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ A) →
        ¬ Combinatorics.IsHindmanSolution c A :=
  ⟨delta03Coloring, computable_delta03Coloring,
    fun _ hA ↦ delta03Coloring_not_isHindmanSolution hA⟩

end Papers.arxiv_2206_06859

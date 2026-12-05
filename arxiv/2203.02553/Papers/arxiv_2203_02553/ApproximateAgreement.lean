module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2203_02553.Model

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Crusader Broadcast and Approximate Agreement with Signatures

This module formalizes Section 1 (`cor:apa`, Definition Approximate Agreement), Section 2.1
(`Definition Crusader Broadcast`, Algorithm `APA`, `lemma:removebots`, `lemma:median`,
`thm:apa`), and Appendix B (Algorithm `CB`) of Lenzen and Loss (`arXiv:2203.02553`).

We reuse the canonical sorting, trimming, and trimmed-midpoint operators
`Cslib.Distributed.ApproxAgreement.{insertSorted, sortLE, trimmed, midTrim}` from
`CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint`, proving the
interlacing, shift-equivariance, and pointwise-monotonicity lemmas needed here and in
`CrusaderPulseSync.lean`.
-/

public section

namespace Papers.arxiv_2203_02553

open Cslib.Distributed.ApproxAgreement

/-! ### Order-statistic helpers on `insertSorted`, `sortLE`, `trimmed`, and `midTrim` -/

section ListHelpers

private theorem sortedLE_sortLE_real (xs : List ℝ) : (sortLE xs).SortedLE := by
  rw [sortLE_eq_mergeSort]
  exact List.sortedLE_mergeSort

private theorem perm_sortLE_real (xs : List ℝ) : (sortLE xs).Perm xs := by
  rw [sortLE_eq_mergeSort]
  exact List.mergeSort_perm xs _

private theorem length_insertSorted (x : ℝ) (l : List ℝ) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [insertSorted]
    split_ifs <;> simp only [List.length_cons, ih]

private theorem le_head_insertSorted {a x : ℝ} {l : List ℝ} (hax : a ≤ x)
    (hal : ∀ y ∈ l, a ≤ y) :
    ∀ y ∈ insertSorted x l, a ≤ y := by
  induction l with
  | nil =>
    intro y hy
    simp only [insertSorted, List.mem_singleton] at hy
    rw [hy]
    exact hax
  | cons b l ih =>
    intro y hy
    simp only [insertSorted] at hy
    split_ifs at hy
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact hax
      · exact hal y List.mem_cons_self
      · exact hal y (List.mem_cons_of_mem b hy)
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hal y List.mem_cons_self
      · exact ih (fun z hz ↦ hal z (List.mem_cons_of_mem b hz)) y hy

/-- Interlacing inequality for `insertSorted`: inserting `x` into a sorted list `l` satisfies
`(insertSorted x l)[j] ≤ l[j] ≤ (insertSorted x l)[j + 1]` for all `j < l.length`. -/
theorem insertSorted_interlace {x : ℝ} {l : List ℝ} (hl : l.SortedLE) {j : ℕ}
    (hj : j < l.length) :
    (insertSorted x l)[j]'(by rw [length_insertSorted]; omega) ≤ l[j] ∧
      l[j] ≤ (insertSorted x l)[j + 1]'(by rw [length_insertSorted]; omega) := by
  induction l generalizing j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons b l ih =>
    have hpw : (b :: l).Pairwise (· ≤ ·) := List.sortedLE_iff_pairwise.mp hl
    have hbl : ∀ y ∈ l, b ≤ y := (List.pairwise_cons.mp hpw).1
    have hl' : l.SortedLE := List.sortedLE_iff_pairwise.mpr (List.pairwise_cons.mp hpw).2
    by_cases hxb : x ≤ b
    · have hins : insertSorted x (b :: l) = x :: b :: l := by
        simp only [insertSorted, hxb, ↓reduceIte]
      constructor
      · simp only [hins]
        cases j with
        | zero => exact hxb
        | succ k =>
          simp only [List.getElem_cons_succ]
          exact hl.getElem_le_getElem_of_le (hj := hj) (Nat.le_succ k)
      · simp only [hins, List.getElem_cons_succ, le_refl]
    · have hbx : b ≤ x := le_of_not_ge hxb
      have hins : insertSorted x (b :: l) = b :: insertSorted x l := by
        simp only [insertSorted, hxb, ↓reduceIte]
      cases j with
      | zero =>
        simp only [hins, List.getElem_cons_zero, List.getElem_cons_succ]
        refine ⟨le_refl b, ?_⟩
        exact le_head_insertSorted hbx hbl _ (List.getElem_mem _)
      | succ k =>
        simp only [hins, List.getElem_cons_succ]
        exact ih hl' (by simp only [List.length_cons] at hj; omega)

/-- Inserting `x` into `xs` satisfies the interlacing property on `sortLE`. -/
theorem sortLE_cons_interlace (x : ℝ) (xs : List ℝ) {j : ℕ} (hj : j < xs.length) :
    (sortLE (x :: xs))[j]'(by rw [length_sortLE, List.length_cons]; omega) ≤
        (sortLE xs)[j]'(by rw [length_sortLE]; omega) ∧
      (sortLE xs)[j]'(by rw [length_sortLE]; omega) ≤
        (sortLE (x :: xs))[j + 1]'(by rw [length_sortLE, List.length_cons]; omega) := by
  have h1 : sortLE (x :: xs) = insertSorted x (sortLE xs) := rfl
  have h2 := insertSorted_interlace (x := x) (sortedLE_sortLE_real xs)
    (j := j) (by rw [length_sortLE]; exact hj)
  simpa only [h1] using h2

/-- Shift equivariance of `insertSorted`. -/
private theorem insertSorted_map_add (c x : ℝ) (l : List ℝ) :
    insertSorted (x + c) (l.map (· + c)) = (insertSorted x l).map (· + c) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, insertSorted]
    by_cases h : x ≤ b
    · have hc : x + c ≤ b + c := by linarith
      simp only [h, hc, ↓reduceIte, List.map_cons]
    · have hc : ¬ (x + c ≤ b + c) := by linarith
      simp only [h, hc, ↓reduceIte, List.map_cons, ih]

/-- Shift equivariance of `sortLE`: sorting after adding `c` equals adding `c` after sorting. -/
theorem sortLE_map_add (c : ℝ) (xs : List ℝ) :
    sortLE (xs.map (· + c)) = (sortLE xs).map (· + c) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, sortLE, List.foldr_cons] at ih ⊢
    rw [ih, insertSorted_map_add]

/-- Shift equivariance of `midTrim` when `2 * t < xs.length`. -/
theorem midTrim_map_add {t : ℕ} {xs : List ℝ} (h2t : 2 * t < xs.length) (c : ℝ) :
    midTrim t (xs.map (· + c)) = midTrim t xs + c := by
  rw [midTrim_eq_endpoints (by rw [List.length_map]; exact h2t), midTrim_eq_endpoints h2t]
  simp only [sortLE_map_add, List.getElem_map, List.length_map]
  ring

/-- Order-statistic upper bound: if at least `k + 1` elements of `xs` are `≤ v`,
then `(sortLE xs)[k] ≤ v`. -/
private theorem sortLE_getElem_le_of_countP {xs : List ℝ} {k : ℕ} {v : ℝ}
    (hk : k < (sortLE xs).length)
    (hcnt : k + 1 ≤ xs.countP (fun x ↦ decide (x ≤ v))) :
    (sortLE xs)[k] ≤ v := by
  by_contra hgt
  push Not at hgt
  have hdrop : ((sortLE xs).drop k).countP (fun x ↦ decide (x ≤ v)) = 0 :=
    List.countP_eq_zero.mpr fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_drop, decide_eq_true_eq, not_le]
      exact hgt.trans_le ((sortedLE_sortLE_real xs).getElem_le_getElem_of_le (Nat.le_add_right k j))
  rw [← (perm_sortLE_real xs).countP_eq, ← List.take_append_drop k (sortLE xs),
    List.countP_append, hdrop, add_zero] at hcnt
  have hle := (List.countP_le_length (p := fun x ↦ decide (x ≤ v))).trans
    (List.length_take_le k (sortLE xs))
  omega

private theorem countP_le_of_forall₂ {xs ys : List ℝ} (hxy : List.Forall₂ (· ≤ ·) xs ys) (v : ℝ) :
    ys.countP (fun y ↦ decide (y ≤ v)) ≤ xs.countP (fun x ↦ decide (x ≤ v)) := by
  induction hxy with
  | nil => exact le_refl 0
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.countP_cons]
    by_cases hb : b ≤ v
    · have ha : a ≤ v := hab.trans hb
      simp only [ha, hb, decide_true, ↓reduceIte]
      omega
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega

/-- Pointwise monotonicity of `sortLE` for `List.Forall₂ (· ≤ ·)`. -/
theorem sortLE_getElem_mono {xs ys : List ℝ} (hxy : List.Forall₂ (· ≤ ·) xs ys)
    {k : ℕ} (hk : k < xs.length) :
    (sortLE xs)[k]'(by rw [length_sortLE]; exact hk) ≤
      (sortLE ys)[k]'(by rw [length_sortLE, ← hxy.length_eq]; exact hk) := by
  have hlen : xs.length = ys.length := hxy.length_eq
  set v := (sortLE ys)[k]'(by rw [length_sortLE, ← hlen]; exact hk)
  apply sortLE_getElem_le_of_countP (by rw [length_sortLE]; exact hk)
  have htake : ((sortLE ys).take (k + 1)).countP (fun y ↦ decide (y ≤ v)) = k + 1 := by
    rw [List.countP_eq_length.mpr, List.length_take, length_sortLE]
    · omega
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hj
      simp only [List.getElem_take, decide_eq_true_eq]
      exact (sortedLE_sortLE_real ys).getElem_le_getElem_of_le (by omega)
  have hy_cnt : k + 1 ≤ ys.countP (fun y ↦ decide (y ≤ v)) := by
    rw [← (perm_sortLE_real ys).countP_eq, ← List.take_append_drop (k + 1) (sortLE ys),
      List.countP_append, htake]
    omega
  exact hy_cnt.trans (countP_le_of_forall₂ hxy v)

/-- Pointwise monotonicity of `midTrim` under `List.Forall₂ (· ≤ ·)`. -/
theorem midTrim_mono {t : ℕ} {xs ys : List ℝ} (hxy : List.Forall₂ (· ≤ ·) xs ys)
    (h2t : 2 * t < xs.length) :
    midTrim t xs ≤ midTrim t ys := by
  have hlen : xs.length = ys.length := hxy.length_eq
  rw [midTrim_eq_endpoints h2t, midTrim_eq_endpoints (by omega)]
  have hlo := sortLE_getElem_mono hxy (k := t) (by omega)
  have hhi := sortLE_getElem_mono hxy (k := xs.length - 1 - t) (by omega)
  have hhi' : (sortLE xs)[xs.length - 1 - t]'(by rw [length_sortLE]; omega) ≤
      (sortLE ys)[ys.length - 1 - t]'(by rw [length_sortLE]; omega) := by
    convert hhi using 2
    omega
  linarith

/-- Lower endpoint of the trimmed interval `I(t, xs)`. -/
noncomputable def trimLower (t : ℕ) (xs : List ℝ) : ℝ :=
  (trimmed t xs).headD 0

/-- Upper endpoint of the trimmed interval `I(t, xs)`. -/
noncomputable def trimUpper (t : ℕ) (xs : List ℝ) : ℝ :=
  (trimmed t xs).getLastD 0

/-- The closed interval `I(t, xs) = [trimLower t xs, trimUpper t xs]` spanned by the remaining
values after discarding the lowest `t` and highest `t` values of `xs`. -/
noncomputable def trimInterval (t : ℕ) (xs : List ℝ) : Set ℝ :=
  Set.Icc (trimLower t xs) (trimUpper t xs)

/-- Permutation invariance of `trimLower`. -/
theorem trimLower_eq_of_perm {xs ys : List ℝ} (h : xs.Perm ys) (t : ℕ) :
    trimLower t xs = trimLower t ys := by
  simp only [trimLower, trimmed_eq_of_perm h t]

/-- Permutation invariance of `trimUpper`. -/
theorem trimUpper_eq_of_perm {xs ys : List ℝ} (h : xs.Perm ys) (t : ℕ) :
    trimUpper t xs = trimUpper t ys := by
  simp only [trimUpper, trimmed_eq_of_perm h t]

/-- Permutation invariance of `trimInterval`. -/
theorem trimInterval_eq_of_perm {xs ys : List ℝ} (h : xs.Perm ys) (t : ℕ) :
    trimInterval t xs = trimInterval t ys := by
  simp only [trimInterval, trimLower_eq_of_perm h t, trimUpper_eq_of_perm h t]

/-- Explicit formula for `trimLower t xs` when `2 * t < xs.length`. -/
theorem trimLower_eq_sortLE {t : ℕ} {xs : List ℝ} (h2t : 2 * t < xs.length) :
    trimLower t xs = (sortLE xs)[t]'(by rw [length_sortLE]; omega) := by
  obtain ⟨y, ys, htr⟩ := List.exists_cons_of_ne_nil (trimmed_ne_nil h2t)
  have hget : (trimmed t xs)[0]'(by rw [length_trimmed]; omega) =
      (sortLE xs)[t]'(by rw [length_sortLE]; omega) := by
    simp only [trimmed, List.getElem_take, List.getElem_drop, Nat.add_zero]
  rw [trimLower, htr]
  simp only [List.headD_cons]
  simpa only [htr, List.getElem_cons_zero] using hget

private theorem getLastD_eq_getElem_sub {α : Type*} :
    ∀ (l : List α) (d : α) (hl : l ≠ []), l.getLastD d = l[l.length - 1]'(by
      have := List.length_pos_of_ne_nil hl; omega)
  | [], _, hl => absurd rfl hl
  | [a], _, _ => rfl
  | a :: b :: l, _, _ => by
    simp only [List.getLastD_cons, List.length_cons]
    have ih := getLastD_eq_getElem_sub (b :: l) a (List.cons_ne_nil b l)
    simpa only [List.getLastD_cons, List.length_cons, Nat.add_sub_cancel,
      List.getElem_cons_succ] using ih

/-- Explicit formula for `trimUpper t xs` when `2 * t < xs.length`. -/
theorem trimUpper_eq_sortLE {t : ℕ} {xs : List ℝ} (h2t : 2 * t < xs.length) :
    trimUpper t xs = (sortLE xs)[xs.length - 1 - t]'(by rw [length_sortLE]; omega) := by
  rw [trimUpper, getLastD_eq_getElem_sub (trimmed t xs) 0 (trimmed_ne_nil h2t)]
  simp only [trimmed, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop,
    length_sortLE]
  congr 1
  omega

/-- `trimLower t xs ≤ trimUpper t xs` whenever `2 * t < xs.length`. -/
theorem trimLower_le_trimUpper {t : ℕ} {xs : List ℝ} (h2t : 2 * t < xs.length) :
    trimLower t xs ≤ trimUpper t xs := by
  rw [trimLower_eq_sortLE h2t, trimUpper_eq_sortLE h2t]
  exact (sortedLE_sortLE_real xs).getElem_le_getElem_of_le (by omega)

/-- `midTrim t xs` is the midpoint `(trimLower t xs + trimUpper t xs) / 2`. -/
theorem midTrim_eq_trimEndpoints {t : ℕ} {xs : List ℝ} (h2t : 2 * t < xs.length) :
    midTrim t xs = (trimLower t xs + trimUpper t xs) / 2 := by
  rw [midTrim_eq_endpoints h2t, trimLower_eq_sortLE h2t, trimUpper_eq_sortLE h2t]

/-- Both endpoints of `trimInterval t xs` lie in `[lo, hi]` whenever at least `xs.length - t`
entries lie in `[lo, hi]`. -/
theorem trimEndpoints_mem_Icc {t : ℕ} {xs : List ℝ} {lo hi : ℝ} (h2t : 2 * t < xs.length)
    (hcnt : xs.length - t ≤ xs.countP (fun x ↦ decide (lo ≤ x ∧ x ≤ hi))) :
    trimLower t xs ∈ Set.Icc lo hi ∧ trimUpper t xs ∈ Set.Icc lo hi := by
  have hne := trimmed_ne_nil h2t
  obtain ⟨y, ys, htr⟩ := List.exists_cons_of_ne_nil hne
  have hmem_lo : trimLower t xs ∈ trimmed t xs := by
    rw [trimLower, htr]
    exact List.mem_cons_self
  have hmem_hi : trimUpper t xs ∈ trimmed t xs := by
    rw [trimUpper, getLastD_eq_getElem_sub (trimmed t xs) 0 hne]
    exact List.getElem_mem _
  exact ⟨mem_Icc_of_mem_trimmed hcnt hmem_lo, mem_Icc_of_mem_trimmed hcnt hmem_hi⟩

/-- List-level version of Lemma `lemma:removebots`: adding a value `x` to `xs` while increasing the
trim count from `t` to `t + 1` shrinks the trimmed interval:
`trimInterval (t + 1) (x :: xs) ⊆ trimInterval t xs`. -/
theorem trimInterval_cons_subset {t : ℕ} {xs : List ℝ} (x : ℝ)
    (h2t : 2 * (t + 1) < xs.length + 1) :
    trimInterval (t + 1) (x :: xs) ⊆ trimInterval t xs := by
  have h2t_xs : 2 * t < xs.length := by omega
  have h2t_cons : 2 * (t + 1) < (x :: xs).length := by simpa only [List.length_cons] using h2t
  intro z hz
  have hlo : trimLower t xs ≤ trimLower (t + 1) (x :: xs) := by
    rw [trimLower_eq_sortLE h2t_xs, trimLower_eq_sortLE h2t_cons]
    exact (sortLE_cons_interlace x xs (j := t) (by omega)).2
  have hhi : trimUpper (t + 1) (x :: xs) ≤ trimUpper t xs := by
    rw [trimUpper_eq_sortLE h2t_cons, trimUpper_eq_sortLE h2t_xs]
    have hidx : (x :: xs).length - 1 - (t + 1) = xs.length - 1 - t := by
      simp only [List.length_cons]
      omega
    have h := (sortLE_cons_interlace x xs (j := xs.length - 1 - t) (by omega)).1
    convert h using 2
  exact ⟨hlo.trans hz.1, hz.2.trans hhi⟩

end ListHelpers

/-! ### Crusader Broadcast (Definition `main.tex:245-250`) and Algorithm `CB` (Appendix B) -/

section CrusaderBroadcast

variable {P V : Type*}

/-- Abstract Crusader Broadcast output specification (`main.tex:245-250`) for a designated dealer
`dealer` with input `input : V`, honest set `H`, and outputs `out : P → Option V` (`none` = `⊥`).
Generalized from binary `Bool` to an arbitrary value type `V`. -/
structure IsCrusaderBroadcastOutput (H : Finset P) (dealer : P) (input : V)
    (out : P → Option V) : Prop where
  /-- Validity: if the dealer is honest, every honest node outputs the dealer's input. -/
  validity : dealer ∈ H → ∀ w ∈ H, out w = some input
  /-- Crusader Consistency: if any honest node outputs a non-`⊥` value `b`, every honest node
  outputs either `⊥` or `b`. -/
  consistency : ∀ u ∈ H, ∀ b : V, out u = some b → ∀ w ∈ H, out w = none ∨ out w = some b

/-- Equivalent pairwise form of Crusader Consistency. -/
theorem IsCrusaderBroadcastOutput.eq_of_some {H : Finset P} {dealer : P} {input : V}
    {out : P → Option V} (h : IsCrusaderBroadcastOutput H dealer input out)
    {u w : P} (hu : u ∈ H) (hw : w ∈ H) {b₁ b₂ : V}
    (h1 : out u = some b₁) (h2 : out w = some b₂) : b₁ = b₂ := by
  rcases h.consistency u hu b₁ h1 w hw with hnone | hsome
  · rw [h2] at hnone; cases hnone
  · rw [h2] at hsome; exact (Option.some.inj hsome).symm

/-- A 2-round rushing adversary for Algorithm `CB` (`main.tex:589-600`).
In Round 1, if the dealer is corrupted, `adv.round1 u` is the message delivered from `dealer` to
honest node `u`. In Round 2, `adv.round2 w u` is the message delivered from corrupted node `w` to
honest node `u` (allowed to depend on Round 1, capturing a rushing adversary). -/
structure CBRushingAdversary (P V Sig : Type*) where
  /-- Round-1 message sent by a corrupted dealer to each node. -/
  round1 : P → Option (V × Sig)
  /-- Round-2 message sent by a corrupted node `w` to node `u`. -/
  round2 : P → P → Option (V × Sig)

/-- Unforgeability condition for a PKI signature scheme in an execution of Algorithm `CB`:
when the dealer `dealer` is honest with input `input`, the adversary cannot produce any valid
signature under `pk dealer` for a value `b ≠ input`. -/
def CBRushingAdversary.Unforgeable {PK SK Sig : Type*}
    (sig : SignatureScheme P V PK SK Sig) (H : Finset P) (dealer : P) (input : V)
    (adv : CBRushingAdversary P V Sig) : Prop :=
  dealer ∈ H →
    (∀ u : P, ∀ b σ, adv.round1 u = some (b, σ) →
      sig.verify (sig.pk dealer) σ b = true → b = input) ∧
    (∀ w u : P, ∀ b σ, adv.round2 w u = some (b, σ) →
      sig.verify (sig.pk dealer) σ b = true → b = input)

/-- Constructor lemma for `CBRushingAdversary.Unforgeable`. -/
theorem CBRushingAdversary.unforgeable_mk {PK SK Sig : Type*}
    {sig : SignatureScheme P V PK SK Sig} {H : Finset P} {dealer : P} {input : V}
    {adv : CBRushingAdversary P V Sig}
    (h1 : dealer ∈ H → ∀ u : P, ∀ b σ, adv.round1 u = some (b, σ) →
      sig.verify (sig.pk dealer) σ b = true → b = input)
    (h2 : dealer ∈ H → ∀ w u : P, ∀ b σ, adv.round2 w u = some (b, σ) →
      sig.verify (sig.pk dealer) σ b = true → b = input) :
    adv.Unforgeable sig H dealer input :=
  fun hd ↦ ⟨h1 hd, h2 hd⟩

/-- Round-1 message received by node `u` from `dealer` in Algorithm `CB`. -/
def cbRecvRound1 {PK SK Sig : Type*} [DecidableEq P]
    (sig : SignatureScheme P V PK SK Sig) (H : Finset P) (dealer : P) (input : V)
    (adv : CBRushingAdversary P V Sig) (u : P) : Option (V × Sig) :=
  if dealer ∈ H then some (input, sig.sign (sig.sk dealer) input) else adv.round1 u

/-- Round-2 message received by node `u` from node `w` in Algorithm `CB`: honest nodes echo their
Round-1 message from `dealer`, while corrupted nodes send `adv.round2 w u`. -/
def cbRecvRound2 {PK SK Sig : Type*} [DecidableEq P]
    (sig : SignatureScheme P V PK SK Sig) (H : Finset P) (dealer : P) (input : V)
    (adv : CBRushingAdversary P V Sig) (w u : P) : Option (V × Sig) :=
  if w ∈ H then cbRecvRound1 sig H dealer input adv w else adv.round2 w u

/-- Output of Algorithm `CB` (`main.tex:589-600`, Appendix B) at node `u`: outputs `none` (`⊥`)
if the Round-1 message from `dealer` is missing or fails verification, or if two distinct nodes
`w₁ ≠ w₂` echo validly signed conflicting values `b₁ ≠ b₂`; otherwise outputs `some b`. -/
noncomputable def cbOutput {PK SK Sig : Type*} [DecidableEq P]
    (sig : SignatureScheme P V PK SK Sig) (H : Finset P) (dealer : P) (input : V)
    (adv : CBRushingAdversary P V Sig) (u : P) : Option V := by
  classical
  exact match cbRecvRound1 sig H dealer input adv u with
  | none => none
  | some (b, σ) =>
    if sig.verify (sig.pk dealer) σ b = false then none
    else if ∃ (w₁ w₂ : P) (b₁ b₂ : V) (σ₁ σ₂ : Sig),
        w₁ ≠ w₂ ∧
        cbRecvRound2 sig H dealer input adv w₁ u = some (b₁, σ₁) ∧
        cbRecvRound2 sig H dealer input adv w₂ u = some (b₂, σ₂) ∧
        sig.verify (sig.pk dealer) σ₁ b₁ = true ∧
        sig.verify (sig.pk dealer) σ₂ b₂ = true ∧
        b₁ ≠ b₂
      then none
      else some b

/-- **Algorithm `CB` correctness (`main.tex:251`, `589-600`)**: for any PKI signature scheme and
any unforgeable rushing adversary corrupting an arbitrary subset of nodes (in particular any
`f < n`), Algorithm `CB` satisfies both Validity and Crusader Consistency in 2 synchronous
rounds. -/
theorem cbOutput_isCrusaderBroadcast {PK SK Sig : Type*} [DecidableEq P]
    (sig : SignatureScheme P V PK SK Sig) (H : Finset P) (dealer : P) (input : V)
    (adv : CBRushingAdversary P V Sig) (hunf : adv.Unforgeable sig H dealer input) :
    IsCrusaderBroadcastOutput H dealer input (cbOutput sig H dealer input adv) := by
  classical
  constructor
  · -- Validity: honest dealer
    intro hd w hw
    have hr1 : cbRecvRound1 sig H dealer input adv w =
        some (input, sig.sign (sig.sk dealer) input) := by
      simp only [cbRecvRound1, hd, ↓reduceIte]
    have hcorr : sig.verify (sig.pk dealer) (sig.sign (sig.sk dealer) input) input = true :=
      sig.correct dealer input
    have hno_conflict : ¬ ∃ (w₁ w₂ : P) (b₁ b₂ : V) (σ₁ σ₂ : Sig),
        w₁ ≠ w₂ ∧
        cbRecvRound2 sig H dealer input adv w₁ w = some (b₁, σ₁) ∧
        cbRecvRound2 sig H dealer input adv w₂ w = some (b₂, σ₂) ∧
        sig.verify (sig.pk dealer) σ₁ b₁ = true ∧
        sig.verify (sig.pk dealer) σ₂ b₂ = true ∧
        b₁ ≠ b₂ := by
      rintro ⟨w₁, w₂, b₁, b₂, σ₁, σ₂, _, h1, h2, hv1, hv2, hne⟩
      have hb1 : b₁ = input := by
        simp only [cbRecvRound2] at h1
        split_ifs at h1 with hw1
        · simp only [cbRecvRound1, hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
          exact h1.1.symm
        · exact (hunf hd).2 w₁ w b₁ σ₁ h1 hv1
      have hb2 : b₂ = input := by
        simp only [cbRecvRound2] at h2
        split_ifs at h2 with hw2
        · simp only [cbRecvRound1, hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
          exact h2.1.symm
        · exact (hunf hd).2 w₂ w b₂ σ₂ h2 hv2
      exact hne (hb1.trans hb2.symm)
    simp only [cbOutput, hr1, hcorr, Bool.true_eq_false, ↓reduceIte, hno_conflict]
  · -- Crusader Consistency
    intro u hu b hub w hw
    by_cases hwu : w = u
    · right; rw [hwu, hub]
    · by_cases hw_none : cbOutput sig H dealer input adv w = none
      · left; exact hw_none
      · right
        cases hr1u : cbRecvRound1 sig H dealer input adv u with
        | none =>
          simp only [cbOutput, hr1u] at hub
          cases hub
        | some p_u =>
          rcases p_u with ⟨bu, σu⟩
          have hvu : sig.verify (sig.pk dealer) σu bu = true := by
            cases hv : sig.verify (sig.pk dealer) σu bu
            · simp only [cbOutput, hr1u, hv, ↓reduceIte] at hub
              cases hub
            · rfl
          have hbu_eq : bu = b := by
            simp only [cbOutput, hr1u, hvu, Bool.true_eq_false, ↓reduceIte] at hub
            split_ifs at hub
            exact Option.some.inj hub
          cases hr1w : cbRecvRound1 sig H dealer input adv w with
          | none =>
            exfalso
            apply hw_none
            simp only [cbOutput, hr1w]
          | some p_w =>
            rcases p_w with ⟨bw, σw⟩
            have hvw : sig.verify (sig.pk dealer) σw bw = true := by
              cases hv : sig.verify (sig.pk dealer) σw bw
              · exfalso
                apply hw_none
                simp only [cbOutput, hr1w, hv, ↓reduceIte]
              · rfl
            have hno_conf_w : ¬ ∃ (w₁ w₂ : P) (b₁ b₂ : V) (σ₁ σ₂ : Sig),
                w₁ ≠ w₂ ∧
                cbRecvRound2 sig H dealer input adv w₁ w = some (b₁, σ₁) ∧
                cbRecvRound2 sig H dealer input adv w₂ w = some (b₂, σ₂) ∧
                sig.verify (sig.pk dealer) σ₁ b₁ = true ∧
                sig.verify (sig.pk dealer) σ₂ b₂ = true ∧
                b₁ ≠ b₂ := by
              intro hc
              apply hw_none
              simp only [cbOutput, hr1w, hvw, Bool.true_eq_false, ↓reduceIte, hc]
            have hbw_eq : bw = bu := by
              by_contra hne
              apply hno_conf_w
              refine ⟨w, u, bw, bu, σw, σu, hwu, ?_, ?_, hvw, hvu, hne⟩
              · simp only [cbRecvRound2, hw, ↓reduceIte, hr1w]
              · simp only [cbRecvRound2, hu, ↓reduceIte, hr1u]
            simp only [cbOutput, hr1w, hvw, Bool.true_eq_false, ↓reduceIte, hno_conf_w]
            rw [hbw_eq, hbu_eq]

end CrusaderBroadcast

/-! ### Approximate Agreement with Signatures (`main.tex:166-181`, `254-310`) -/

section ApproximateAgreement

variable {P : Type*} [Fintype P]

/-- Specification of an `(ℓ, ε)`-approximate agreement execution on honest set `H`
(Definition Approximate Agreement, `main.tex:166-171`). -/
structure IsApproxAgreementExec (H : Finset P) (hH : H.Nonempty) (ℓ ε : ℝ)
    (r o : P → ℝ) : Prop where
  /-- `ε`-Consistency: `max_{v, w ∈ H} (o_v - o_w) ≤ ε`. -/
  consistency : spread H hH r ≤ ℓ → spread H hH o ≤ ε
  /-- Validity: for every `v ∈ H`, `min_{w ∈ H} r_w ≤ o_v ≤ max_{w ∈ H} r_w`. -/
  validity : spread H hH r ≤ ℓ →
    ∀ v ∈ H, o v ∈ Set.Icc (honestMin H hH r) (honestMax H hH r)

/-- Canonical list of non-`⊥` values from a node view `vals : P → Option ℝ`, computed over
`Finset.univ.toList` (all `APA` outputs are permutation-invariant). -/
noncomputable def apaNonBotList (vals : P → Option ℝ) : List ℝ :=
  Finset.univ.toList.filterMap vals

/-- Number `b` of `⊥` (`none`) values in a node view `vals : P → Option ℝ`. -/
def apaBotCount (vals : P → Option ℝ) : ℕ :=
  (Finset.univ.filter (fun w : P ↦ vals w = none)).card

/-- The trimmed interval `I_v = [a_v, b_v]` retained by node `v` in Algorithm `APA`
(`main.tex:265`, `273`): discard the lowest `f - b` and highest `f - b` non-`⊥` values. -/
noncomputable def apaInterval (f : ℕ) (vals : P → Option ℝ) : Set ℝ :=
  trimInterval (f - apaBotCount vals) (apaNonBotList vals)

/-- The midpoint output `o_v` of Algorithm `APA` (`main.tex:266`) on received view `vals`. -/
noncomputable def apaMidpoint (f : ℕ) (vals : P → Option ℝ) : ℝ :=
  midTrim (f - apaBotCount vals) (apaNonBotList vals)

/-- Length of `apaNonBotList vals` equals `n - apaBotCount vals`. -/
theorem length_apaNonBotList (vals : P → Option ℝ) :
    (apaNonBotList vals).length = Fintype.card P - apaBotCount vals := by
  classical
  have h1 : (apaNonBotList vals).length =
      (Finset.univ.filter (fun w : P ↦ (vals w).isSome)).card := by
    unfold apaNonBotList
    have hnodup : (Finset.univ : Finset P).toList.Nodup := Finset.nodup_toList Finset.univ
    have hlen_fm : ∀ (l : List P), (l.filterMap vals).length =
        (l.filter (fun w ↦ (vals w).isSome)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        cases h : vals a <;>
          simp only [List.filterMap_cons, List.filter_cons, h, Option.isSome_none,
            Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]
    rw [hlen_fm]
    have hperm : ((Finset.univ : Finset P).toList.filter (fun w ↦ (vals w).isSome)).Perm
        (Finset.univ.filter (fun w : P ↦ (vals w).isSome)).toList := by
      refine (List.perm_ext_iff_of_nodup (hnodup.filter _) (Finset.nodup_toList _)).mpr ?_
      intro x
      simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [hperm.length_eq, Finset.length_toList]
  have h2 : (Finset.univ.filter (fun w : P ↦ (vals w).isSome)).card +
      (Finset.univ.filter (fun w : P ↦ vals w = none)).card = Fintype.card P := by
    have hdisj : Disjoint (Finset.univ.filter (fun w : P ↦ (vals w).isSome))
        (Finset.univ.filter (fun w : P ↦ vals w = none)) := by
      rw [Finset.disjoint_left]
      intro w hws hwn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hws hwn
      rw [hwn] at hws
      exact Bool.false_ne_true hws
    have hunion : (Finset.univ.filter (fun w : P ↦ (vals w).isSome)) ∪
        (Finset.univ.filter (fun w : P ↦ vals w = none)) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases vals w <;> simp only [Option.isSome_none, Option.isSome_some, or_true, true_or]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  unfold apaBotCount
  omega

/-- Number of `⊥` entries is at most `Fintype.card P`. -/
theorem apaBotCount_le_card (vals : P → Option ℝ) : apaBotCount vals ≤ Fintype.card P :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- Two views with the same `none` support have identical `apaBotCount`. -/
theorem apaBotCount_eq_of_none_iff {vals₁ vals₂ : P → Option ℝ}
    (h : ∀ x : P, vals₁ x = none ↔ vals₂ x = none) :
    apaBotCount vals₁ = apaBotCount vals₂ := by
  unfold apaBotCount
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

/-- Mapping every `some` entry by `f` preserves `apaBotCount`. -/
theorem apaBotCount_map (vals : P → Option ℝ) (f : ℝ → ℝ) :
    apaBotCount (fun x ↦ (vals x).map f) = apaBotCount vals :=
  apaBotCount_eq_of_none_iff fun _ ↦ Option.map_eq_none_iff

/-- Mapping every `some` entry by `f` maps `apaNonBotList` by `f`. -/
theorem apaNonBotList_map (vals : P → Option ℝ) (f : ℝ → ℝ) :
    apaNonBotList (fun x ↦ (vals x).map f) = (apaNonBotList vals).map f := by
  unfold apaNonBotList
  have haux : ∀ l : List P,
      l.filterMap (fun x ↦ (vals x).map f) = (l.filterMap vals).map f := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases h : vals a <;>
        simp only [List.filterMap_cons, h, Option.map_none, Option.map_some, List.map_cons, ih]
  exact haux _

/-- Shift equivariance of `apaMidpoint`. -/
theorem apaMidpoint_map_add {f : ℕ} (h2f : 2 * f < Fintype.card P)
    {vals : P → Option ℝ} (hb : apaBotCount vals ≤ f) (c : ℝ) :
    apaMidpoint f (fun x ↦ (vals x).map (· + c)) = apaMidpoint f vals + c := by
  unfold apaMidpoint
  rw [apaBotCount_map, apaNonBotList_map]
  apply midTrim_map_add
  rw [length_apaNonBotList]
  omega

/-- Pointwise monotonicity of `apaMidpoint` for two views sharing the same non-`⊥` support. -/
theorem apaMidpoint_mono_of_same_support {f : ℕ} (h2f : 2 * f < Fintype.card P)
    {vals₁ vals₂ : P → Option ℝ} (hb₁ : apaBotCount vals₁ ≤ f)
    (hsupp : ∀ x : P, vals₁ x = none ↔ vals₂ x = none)
    (hle : ∀ x : P, ∀ a b : ℝ, vals₁ x = some a → vals₂ x = some b → a ≤ b) :
    apaMidpoint f vals₁ ≤ apaMidpoint f vals₂ := by
  have hbot_eq := apaBotCount_eq_of_none_iff hsupp
  have hf2 : List.Forall₂ (· ≤ ·) (apaNonBotList vals₁) (apaNonBotList vals₂) := by
    unfold apaNonBotList
    have haux : ∀ l : List P, List.Forall₂ (· ≤ ·) (l.filterMap vals₁) (l.filterMap vals₂) := by
      intro l
      induction l with
      | nil => exact List.Forall₂.nil
      | cons a l ih =>
        cases h1 : vals₁ a with
        | none =>
          have h2 : vals₂ a = none := (hsupp a).mp h1
          simp only [List.filterMap_cons, h1, h2]
          exact ih
        | some x1 =>
          cases h2 : vals₂ a with
          | none =>
            have h1' : vals₁ a = none := (hsupp a).mpr h2
            rw [h1] at h1'; cases h1'
          | some x2 =>
            simp only [List.filterMap_cons, h1, h2]
            exact List.Forall₂.cons (hle a x1 x2 h1 h2) ih
    exact haux _
  unfold apaMidpoint
  rw [← hbot_eq]
  apply midTrim_mono hf2
  rw [length_apaNonBotList]
  omega

/-- Monotone-function equivariance of `sortLE` on lists in `[0, ∞)`. -/
private theorem sortLE_map_of_monoOn {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x) :
    sortLE (xs.map f) = (sortLE xs).map f := by
  have hperm_xs : (sortLE xs).Perm xs := by
    rw [sortLE_eq_mergeSort]; exact List.mergeSort_perm xs _
  have hperm_map : (sortLE (xs.map f)).Perm ((sortLE xs).map f) := by
    rw [sortLE_eq_mergeSort]
    exact (List.mergeSort_perm (xs.map f) _).trans (hperm_xs.map f).symm
  have hsorted1 : (sortLE (xs.map f)).SortedLE := by
    rw [sortLE_eq_mergeSort]; exact List.sortedLE_mergeSort
  have hsorted2 : ((sortLE xs).map f).SortedLE := by
    have hs : (sortLE xs).SortedLE := by
      rw [sortLE_eq_mergeSort]; exact List.sortedLE_mergeSort
    rw [List.sortedLE_iff_pairwise] at hs ⊢
    rw [List.pairwise_map]
    refine hs.imp_of_mem ?_
    intro a b ha hb hab
    exact hf (hxs a (hperm_xs.subset ha)) (hxs b (hperm_xs.subset hb)) hab
  exact hperm_map.eq_of_sortedLE hsorted1 hsorted2

/-- Monotone-function endpoint representation of `apaMidpoint`: for any `f` monotone on `[0, ∞)`
and any view `vals` taking nonnegative values, there exist `w₁ w₂ : P` and `t₁ t₂ : ℝ` with
`vals w₁ = some t₁`, `vals w₂ = some t₂`, `apaMidpoint t vals = (t₁ + t₂) / 2`, and
`apaMidpoint t (vals.map f) = (f t₁ + f t₂) / 2`. -/
theorem exists_apaMidpoint_map_monoOn {t : ℕ} (h2t : 2 * t < Fintype.card P)
    {vals : P → Option ℝ} (hb : apaBotCount vals ≤ t)
    (hnonneg : ∀ w : P, ∀ x : ℝ, vals w = some x → 0 ≤ x)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    ∃ w₁ w₂ : P, ∃ t₁ t₂ : ℝ,
      vals w₁ = some t₁ ∧ vals w₂ = some t₂ ∧
      apaMidpoint t vals = (t₁ + t₂) / 2 ∧
      apaMidpoint t (fun w ↦ (vals w).map f) = (f t₁ + f t₂) / 2 := by
  have hlen : 2 * (t - apaBotCount vals) < (apaNonBotList vals).length := by
    rw [length_apaNonBotList]; omega
  set t₁ := trimLower (t - apaBotCount vals) (apaNonBotList vals)
  set t₂ := trimUpper (t - apaBotCount vals) (apaNonBotList vals)
  have hxs_nonneg : ∀ x ∈ apaNonBotList vals, 0 ≤ x := by
    intro x hx
    unfold apaNonBotList at hx
    obtain ⟨w, _, hwx⟩ := List.mem_filterMap.mp hx
    exact hnonneg w x hwx
  have hmem_of_trimmed : ∀ x ∈ trimmed (t - apaBotCount vals) (apaNonBotList vals),
      ∃ w : P, vals w = some x := by
    intro x hx
    have hperm : (sortLE (apaNonBotList vals)).Perm (apaNonBotList vals) := by
      rw [sortLE_eq_mergeSort]; exact List.mergeSort_perm _ _
    have hx_list : x ∈ apaNonBotList vals :=
      hperm.subset (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    unfold apaNonBotList at hx_list
    obtain ⟨w, _, hwx⟩ := List.mem_filterMap.mp hx_list
    exact ⟨w, hwx⟩
  have hne := trimmed_ne_nil hlen
  obtain ⟨y, ys, htr⟩ := List.exists_cons_of_ne_nil hne
  have ht₁_mem : t₁ ∈ trimmed (t - apaBotCount vals) (apaNonBotList vals) := by
    simp only [t₁, trimLower, htr]; exact List.mem_cons_self
  have ht₂_mem : t₂ ∈ trimmed (t - apaBotCount vals) (apaNonBotList vals) := by
    simp only [t₂, trimUpper]
    rw [getLastD_eq_getElem_sub _ 0 hne]
    exact List.getElem_mem _
  obtain ⟨w₁, hw₁⟩ := hmem_of_trimmed t₁ ht₁_mem
  obtain ⟨w₂, hw₂⟩ := hmem_of_trimmed t₂ ht₂_mem
  refine ⟨w₁, w₂, t₁, t₂, hw₁, hw₂, midTrim_eq_trimEndpoints hlen, ?_⟩
  unfold apaMidpoint
  rw [apaBotCount_map, apaNonBotList_map,
    midTrim_eq_endpoints (by rw [List.length_map]; exact hlen)]
  simp only [sortLE_map_of_monoOn hf hxs_nonneg, List.getElem_map, List.length_map,
    ← trimLower_eq_sortLE hlen, ← trimUpper_eq_sortLE hlen]
  rfl

/-- Convex-hull validity directly on `apaMidpoint`: if at least `n - f` entries of `vals` lie in
`[lo, hi]` and `apaBotCount vals ≤ f` with `2 * f < n`, then `apaMidpoint f vals ∈ [lo, hi]`. -/
theorem apaMidpoint_mem_Icc {f : ℕ} (h2f : 2 * f < Fintype.card P)
    {vals : P → Option ℝ} (hb : apaBotCount vals ≤ f) {lo hi : ℝ}
    (hcnt : Fintype.card P - f ≤ (apaNonBotList vals).countP (fun x ↦ decide (lo ≤ x ∧ x ≤ hi))) :
    apaMidpoint f vals ∈ Set.Icc lo hi := by
  have hlen : 2 * (f - apaBotCount vals) < (apaNonBotList vals).length := by
    rw [length_apaNonBotList]; omega
  unfold apaMidpoint
  apply midTrim_mem_Icc hlen
  rw [length_apaNonBotList]
  omega

/-- When `vals` is `some` on all `w ∈ H` and `(Finset.univ \ H).card ≤ f`,
we have `apaBotCount vals ≤ f`. -/
theorem apaBotCount_le_of_honest [DecidableEq P] {H : Finset P} {f : ℕ} {vals : P → Option ℝ}
    (hF : (Finset.univ \ H).card ≤ f) (hhon : ∀ w ∈ H, (vals w).isSome) :
    apaBotCount vals ≤ f := by
  have hsub : Finset.univ.filter (fun w : P ↦ vals w = none) ⊆ Finset.univ \ H := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hwH
    have hs := hhon w hwH
    rw [hw] at hs
    exact Bool.false_ne_true hs
  exact (Finset.card_le_card hsub).trans hF

/-- Replacing one `none` entry `vals w₀ = none` by `some x` decreases `apaBotCount` by `1`. -/
theorem apaBotCount_update_some [DecidableEq P] {vals : P → Option ℝ} {w₀ : P}
    (hnone : vals w₀ = none) (x : ℝ) :
    apaBotCount (Function.update vals w₀ (some x)) + 1 = apaBotCount vals := by
  unfold apaBotCount
  have hmem : w₀ ∈ Finset.univ.filter (fun w : P ↦ vals w = none) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnone]
  have heq : Finset.univ.filter (fun w : P ↦ Function.update vals w₀ (some x) w = none) =
      (Finset.univ.filter (fun w : P ↦ vals w = none)).erase w₀ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Function.update]
    by_cases hw : w = w₀
    · subst hw; simp only [↓reduceDIte, ne_eq, not_true_eq_false, false_and, reduceCtorEq]
    · simp only [hw, ↓reduceDIte, ne_eq, not_false_eq_true, true_and]
  rw [heq, Finset.card_erase_add_one hmem]

/-- Replacing one `none` entry `vals w₀ = none` by `some x` yields a permutation of
`x :: apaNonBotList vals`. -/
theorem apaNonBotList_update_some_perm [DecidableEq P] {vals : P → Option ℝ} {w₀ : P}
    (hnone : vals w₀ = none) (x : ℝ) :
    (apaNonBotList (Function.update vals w₀ (some x))).Perm (x :: apaNonBotList vals) := by
  have hmem : w₀ ∈ (Finset.univ : Finset P).toList := Finset.mem_toList.mpr (Finset.mem_univ w₀)
  have hnodup : (Finset.univ : Finset P).toList.Nodup := Finset.nodup_toList Finset.univ
  have hperm_nodes : (Finset.univ : Finset P).toList.Perm
      (w₀ :: (Finset.univ : Finset P).toList.erase w₀) :=
    List.perm_cons_erase hmem
  have haux : ∀ l : List P, w₀ ∉ l →
      l.filterMap (Function.update vals w₀ (some x)) = l.filterMap vals := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : a ≠ w₀ := fun h ↦ hl (h ▸ List.mem_cons_self)
      have hl' : w₀ ∉ l := fun h ↦ hl (List.mem_cons_of_mem a h)
      simp only [List.filterMap_cons, Function.update_of_ne ha, ih hl']
  have hnotin : w₀ ∉ (Finset.univ : Finset P).toList.erase w₀ :=
    (List.nodup_cons.mp (hperm_nodes.nodup_iff.mp hnodup)).1
  have h1 : (apaNonBotList (Function.update vals w₀ (some x))).Perm
      ((w₀ :: (Finset.univ : Finset P).toList.erase w₀).filterMap
        (Function.update vals w₀ (some x))) :=
    hperm_nodes.filterMap _
  have h2 : (apaNonBotList vals).Perm
      ((w₀ :: (Finset.univ : Finset P).toList.erase w₀).filterMap vals) :=
    hperm_nodes.filterMap _
  simp only [List.filterMap_cons, Function.update_self, haux _ hnotin, hnone] at h1 h2
  exact h1.trans (List.Perm.cons x h2.symm)

/-- **Lemma `lemma:removebots` (`main.tex:275-286`)**: for any node view `vals` with at least one
`⊥` (`vals w₀ = none`) and at most `f` total `⊥` entries (`apaBotCount vals ≤ f`, with
`2 * f < Fintype.card P`), replacing that `⊥` with any `x : ℝ` shrinks the retained interval:
`apaInterval f (Function.update vals w₀ (some x)) ⊆ apaInterval f vals`. -/
theorem lemma_removebots [DecidableEq P] {f : ℕ} (h2f : 2 * f < Fintype.card P)
    {vals : P → Option ℝ} (hb : apaBotCount vals ≤ f) {w₀ : P} (hnone : vals w₀ = none)
    (x : ℝ) :
    apaInterval f (Function.update vals w₀ (some x)) ⊆ apaInterval f vals := by
  have hb_pos : 0 < apaBotCount vals := by
    unfold apaBotCount
    exact Finset.card_pos.mpr ⟨w₀, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hnone]⟩
  have hb_upd := apaBotCount_update_some hnone x
  have ht_eq : f - apaBotCount (Function.update vals w₀ (some x)) =
      (f - apaBotCount vals) + 1 := by omega
  unfold apaInterval
  rw [ht_eq, trimInterval_eq_of_perm (apaNonBotList_update_some_perm hnone x)]
  apply trimInterval_cons_subset x
  rw [length_apaNonBotList]
  omega

/-- Iterated version of `lemma:removebots`: if a full vector `g : P → ℝ` agrees with `vals` on
every non-`⊥` entry of `vals`, then the full-vector trimmed interval is contained in
`apaInterval f vals`. -/
theorem apaInterval_full_subset {f : ℕ} (h2f : 2 * f < Fintype.card P)
    (g : P → ℝ) (vals : P → Option ℝ) (hb : apaBotCount vals ≤ f)
    (hagree : ∀ w : P, ∀ y : ℝ, vals w = some y → y = g w) :
    apaInterval f (fun w ↦ some (g w)) ⊆ apaInterval f vals := by
  classical
  generalize hk : apaBotCount vals = k
  induction k generalizing vals with
  | zero =>
    have hvals_eq : vals = fun w ↦ some (g w) := by
      funext w
      cases h : vals w with
      | none =>
        have hpos : 0 < apaBotCount vals := by
          unfold apaBotCount
          exact Finset.card_pos.mpr ⟨w, by simp only [Finset.mem_filter, Finset.mem_univ,
            true_and, h]⟩
        omega
      | some y => rw [hagree w y h]
    rw [hvals_eq]
  | succ k ih =>
    have hpos : 0 < (Finset.univ.filter (fun w : P ↦ vals w = none)).card := by
      unfold apaBotCount at hk; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₀
    let vals' := Function.update vals w₀ (some (g w₀))
    have hupd := apaBotCount_update_some hw₀ (g w₀)
    have hcnt' : apaBotCount vals' = k := by
      change apaBotCount (Function.update vals w₀ (some (g w₀))) = k
      omega
    have hagree' : ∀ w : P, ∀ y : ℝ, vals' w = some y → y = g w := by
      intro w y hy
      by_cases hw : w = w₀
      · subst hw
        simp only [vals', Function.update_self, Option.some.injEq] at hy
        exact hy.symm
      · simp only [vals', Function.update_of_ne hw] at hy
        exact hagree w y hy
    have hstep : apaInterval f vals' ⊆ apaInterval f vals :=
      lemma_removebots h2f (by omega) hw₀ (g w₀)
    exact (ih vals' (by omega) hagree' hcnt').trans hstep

/-- **Lemma `lemma:median` (`main.tex:288-296`)**: if the received view matrix
`vals : P → P → Option ℝ` satisfies Crusader Consistency on `H` and every honest node receives at
most `f` `⊥` values (with `2 * f < Fintype.card P`), then there exists `x : ℝ` belonging to
`apaInterval f (vals v)` for all `v ∈ H`. -/
theorem lemma_median {f : ℕ} (h2f : 2 * f < Fintype.card P)
    (H : Finset P) (vals : P → P → Option ℝ)
    (hcons : ∀ v ∈ H, ∀ w ∈ H, ∀ s : P, ∀ a b : ℝ,
      vals v s = some a → vals w s = some b → a = b)
    (hb : ∀ v ∈ H, apaBotCount (vals v) ≤ f) :
    ∃ x : ℝ, ∀ v ∈ H, x ∈ apaInterval f (vals v) := by
  classical
  let g : P → ℝ := fun s ↦
    if hex : ∃ u ∈ H, ∃ y : ℝ, vals u s = some y
      then Classical.choose (Classical.choose_spec hex).2
      else 0
  have hagree : ∀ v ∈ H, ∀ s : P, ∀ y : ℝ, vals v s = some y → y = g s := by
    intro v hv s y hvy
    have hex : ∃ u ∈ H, ∃ z : ℝ, vals u s = some z := ⟨v, hv, y, hvy⟩
    simp only [g, hex, ↓reduceDIte]
    have hu_mem : Classical.choose hex ∈ H := (Classical.choose_spec hex).1
    have hu_eq : vals (Classical.choose hex) s =
        some (Classical.choose (Classical.choose_spec hex).2) :=
      Classical.choose_spec (Classical.choose_spec hex).2
    exact hcons v hv (Classical.choose hex) hu_mem s y _ hvy hu_eq
  have hbot0 : apaBotCount (fun s ↦ some (g s)) = 0 := by
    unfold apaBotCount
    simp only [reduceCtorEq, Finset.filter_false, Finset.card_empty]
  have hlen : (apaNonBotList (fun s ↦ some (g s))).length = Fintype.card P := by
    rw [length_apaNonBotList, hbot0, Nat.sub_zero]
  have h2t : 2 * (f - apaBotCount (fun s ↦ some (g s))) <
      (apaNonBotList (fun s ↦ some (g s))).length := by
    rw [hbot0, Nat.sub_zero, hlen]; exact h2f
  refine ⟨trimLower (f - apaBotCount (fun s ↦ some (g s)))
      (apaNonBotList (fun s ↦ some (g s))), ?_⟩
  intro v hv
  have hx_full : trimLower (f - apaBotCount (fun s ↦ some (g s)))
      (apaNonBotList (fun s ↦ some (g s))) ∈ apaInterval f (fun s ↦ some (g s)) :=
    ⟨le_refl _, trimLower_le_trimUpper h2t⟩
  exact apaInterval_full_subset h2f g (vals v) (hb v hv) (hagree v hv) hx_full

/-- Helper: count of elements in `apaNonBotList vals` lying in `[lo, hi]` is at least `H.card`
whenever `vals w = some y` with `y ∈ [lo, hi]` for every `w ∈ H`. -/
theorem countP_apaNonBotList_ge {H : Finset P} {vals : P → Option ℝ} {lo hi : ℝ}
    (hhon : ∀ w ∈ H, ∃ y ∈ Set.Icc lo hi, vals w = some y) :
    H.card ≤ (apaNonBotList vals).countP (fun x ↦ decide (lo ≤ x ∧ x ≤ hi)) := by
  classical
  let pred : P → Bool := fun w ↦
    match vals w with
    | none => false
    | some x => decide (lo ≤ x ∧ x ≤ hi)
  have hsub : H ⊆ Finset.univ.filter (fun w : P ↦ pred w = true) := by
    intro w hw
    obtain ⟨y, hy, hvy⟩ := hhon w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred, hvy, decide_eq_true_eq]
    exact hy
  have hcnt_eq : (apaNonBotList vals).countP (fun x ↦ decide (lo ≤ x ∧ x ≤ hi)) =
      (Finset.univ.filter (fun w : P ↦ pred w = true)).card := by
    unfold apaNonBotList
    have haux : ∀ l : List P,
        (l.filterMap vals).countP (fun x ↦ decide (lo ≤ x ∧ x ≤ hi)) =
        (l.filter pred).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        cases h : vals a with
        | none =>
          simp only [List.filterMap_cons, List.filter_cons, pred, h, Bool.false_eq_true,
            ↓reduceIte, ih]
        | some y =>
          have hpa : pred a = decide (lo ≤ y ∧ y ≤ hi) := by simp only [pred, h]
          simp only [List.filterMap_cons, List.filter_cons, List.countP_cons, h, hpa, ih]
          split_ifs <;> simp only [List.length_cons, Nat.add_zero]
    rw [haux]
    have hnodup := Finset.nodup_toList (Finset.univ : Finset P)
    have hperm : ((Finset.univ : Finset P).toList.filter pred).Perm
        (Finset.univ.filter (fun w : P ↦ pred w = true)).toList := by
      refine (List.perm_ext_iff_of_nodup (hnodup.filter _) (Finset.nodup_toList _)).mpr ?_
      intro x
      simp only [List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [hperm.length_eq, Finset.length_toList]
  rw [hcnt_eq]
  exact Finset.card_le_card hsub

/-- **Theorem `thm:apa` (`main.tex:299-308`, abstract Crusader Broadcast version)**:
Algorithm `APA` is an `(ℓ, ℓ / 2, ⌈n / 2⌉ - 1)`-secure approximate agreement step whenever the
underlying Crusader Broadcast instances satisfy Validity and Crusader Consistency. -/
theorem thm_apa_of_crusader [DecidableEq P] {H : Finset P} {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (r : P → ℝ) (vals : P → P → Option ℝ)
    (hcb : ∀ w : P, IsCrusaderBroadcastOutput H w (r w) (fun v ↦ vals v w))
    (ℓ : ℝ) :
    IsApproxAgreementExec H hH ℓ (ℓ / 2) r
      (fun v ↦ apaMidpoint (halfFaultBound (Fintype.card P)) (vals v)) := by
  set f := halfFaultBound (Fintype.card P)
  have hn : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨hH.choose⟩
  have h2f : 2 * f < Fintype.card P := two_mul_halfFaultBound_lt hn
  have hH_card : Fintype.card P - f ≤ H.card := by
    have hdisj : (Finset.univ \ H).card + H.card = Fintype.card P := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H), Finset.card_univ]
    omega
  have hbot : ∀ v ∈ H, apaBotCount (vals v) ≤ f := fun v hv ↦
    apaBotCount_le_of_honest hF fun w hw ↦ by
      rw [(hcb w).validity hw v hv]; rfl
  have h2t : ∀ v ∈ H,
      2 * (f - apaBotCount (vals v)) < (apaNonBotList (vals v)).length := by
    intro v hv
    rw [length_apaNonBotList]
    have := hbot v hv
    omega
  have hends : ∀ v ∈ H,
      trimLower (f - apaBotCount (vals v)) (apaNonBotList (vals v)) ∈
          Set.Icc (honestMin H hH r) (honestMax H hH r) ∧
      trimUpper (f - apaBotCount (vals v)) (apaNonBotList (vals v)) ∈
          Set.Icc (honestMin H hH r) (honestMax H hH r) := by
    intro v hv
    apply trimEndpoints_mem_Icc (h2t v hv)
    have hcnt := countP_apaNonBotList_ge (H := H) (vals := vals v)
      (lo := honestMin H hH r) (hi := honestMax H hH r) fun w hw ↦
        ⟨r w, mem_Icc_honestMin_honestMax H hH r hw, (hcb w).validity hw v hv⟩
    rw [length_apaNonBotList]
    have := hbot v hv
    omega
  have hcons_mat : ∀ v ∈ H, ∀ w ∈ H, ∀ s : P, ∀ a b : ℝ,
      vals v s = some a → vals w s = some b → a = b :=
    fun v hv w hw s _ _ ha hb ↦ (hcb s).eq_of_some hv hw ha hb
  obtain ⟨x, hx⟩ := lemma_median h2f H vals hcons_mat hbot
  constructor
  · -- (ℓ / 2)-Consistency
    intro hspread
    rw [spread_le_iff]
    intro v hv w hw
    unfold apaMidpoint
    rw [midTrim_eq_trimEndpoints (h2t v hv), midTrim_eq_trimEndpoints (h2t w hw)]
    have hxv := hx v hv
    have hxw := hx w hw
    have hev := hends v hv
    have hew := hends w hw
    obtain ⟨u, hu, hu_eq⟩ := exists_eq_honestMax H hH r
    obtain ⟨z, hz, hz_eq⟩ := exists_eq_honestMin H hH r
    have hmin_max : honestMax H hH r - honestMin H hH r ≤ ℓ := by
      rw [← hu_eq, ← hz_eq]
      exact (sub_le_spread H hH r hu hz).trans hspread
    linarith [hxv.1, hxv.2, hxw.1, hxw.2, hev.1.1, hev.2.2, hew.1.1, hew.2.2]
  · -- Validity
    intro _ v hv
    unfold apaMidpoint
    rw [midTrim_eq_trimEndpoints (h2t v hv)]
    have hev := hends v hv
    constructor <;> linarith [hev.1.1, hev.1.2, hev.2.1, hev.2.2]

/-- **Theorem `thm:apa` (`main.tex:299-308`, wired to Algorithm `CB`)**: executing Algorithm `APA`
with `n` parallel instances of the 2-round Algorithm `CB` yields a 2-round
`(ℓ, ℓ / 2, ⌈n / 2⌉ - 1)`-secure protocol for approximate agreement under any unforgeable rushing
adversary. -/
theorem thm_apa [DecidableEq P] {PK SK Sig : Type*}
    (sig : SignatureScheme P ℝ PK SK Sig)
    {H : Finset P} {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (r : P → ℝ) (adv : P → CBRushingAdversary P ℝ Sig)
    (hunf : ∀ w : P, (adv w).Unforgeable sig H w (r w)) (ℓ : ℝ) :
    IsApproxAgreementExec H hH ℓ (ℓ / 2) r
      (fun v ↦ apaMidpoint (halfFaultBound (Fintype.card P))
        (fun w ↦ cbOutput sig H w (r w) (adv w) v)) :=
  thm_apa_of_crusader (hH := hH) hF r
    (fun v w ↦ cbOutput sig H w (r w) (adv w) v)
    (fun w ↦ cbOutput_isCrusaderBroadcast sig H w (r w) (adv w) (hunf w)) ℓ

/-- Iterated Algorithm `APA` running `k` iterations (`2 * k` synchronous rounds), feeding the
output of iteration `i` into iteration `i + 1` (`main.tex:255`, `309`). -/
noncomputable def iteratedApaOutput [DecidableEq P] {PK SK Sig : Type*}
    (sig : SignatureScheme P ℝ PK SK Sig) (H : Finset P)
    (adv : ℕ → P → CBRushingAdversary P ℝ Sig) (r : P → ℝ) : ℕ → P → ℝ
  | 0 => r
  | k + 1 =>
    let prev := iteratedApaOutput sig H adv r k
    fun v ↦ apaMidpoint (halfFaultBound (Fintype.card P))
      (fun w ↦ cbOutput sig H w (prev w) (adv k w) v)

/-- Round complexity `2 * ⌈log₂(ℓ / ε)⌉₊` of iterated Algorithm `APA` (`main.tex:180`). -/
noncomputable def apaRounds (ℓ ε : ℝ) : ℕ :=
  2 * Nat.ceil (Real.logb 2 (ℓ / ε))

/-- After `k` iterations (`2 * k` rounds), iterated Algorithm `APA` shrinks spread to `ℓ / 2 ^ k`
and preserves validity. -/
theorem iteratedApaOutput_spec [DecidableEq P] {PK SK Sig : Type*}
    (sig : SignatureScheme P ℝ PK SK Sig)
    {H : Finset P} {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (r : P → ℝ) (adv : ℕ → P → CBRushingAdversary P ℝ Sig)
    (hunf : ∀ i w, (adv i w).Unforgeable sig H w (iteratedApaOutput sig H adv r i w))
    (ℓ : ℝ) (k : ℕ) :
    IsApproxAgreementExec H hH ℓ (ℓ / (2 : ℝ) ^ k) r (iteratedApaOutput sig H adv r k) := by
  induction k with
  | zero =>
    constructor
    · intro hsp
      simpa only [iteratedApaOutput, pow_zero, div_one] using hsp
    · intro _ v hv
      exact mem_Icc_honestMin_honestMax H hH r hv
  | succ k ih =>
    have hstep := thm_apa (hH := hH) sig hF (iteratedApaOutput sig H adv r k) (adv k) (hunf k)
      (ℓ / (2 : ℝ) ^ k)
    constructor
    · intro hsp
      have hprev := ih.consistency hsp
      have hcur := hstep.consistency hprev
      have hdiv : (ℓ / (2 : ℝ) ^ k) / 2 = ℓ / (2 : ℝ) ^ (k + 1) := by
        rw [div_div, pow_succ]
      simpa only [iteratedApaOutput, hdiv] using hcur
    · intro hsp v hv
      have hprev_sp := ih.consistency hsp
      have hprev_val := ih.validity hsp
      have hcur_val := hstep.validity hprev_sp v hv
      have hmin_ge : honestMin H hH r ≤ honestMin H hH (iteratedApaOutput sig H adv r k) :=
        le_honestMin fun w hw ↦ (hprev_val w hw).1
      have hmax_le : honestMax H hH (iteratedApaOutput sig H adv r k) ≤ honestMax H hH r :=
        honestMax_le fun w hw ↦ (hprev_val w hw).2
      exact ⟨hmin_ge.trans hcur_val.1, hcur_val.2.trans hmax_le⟩

/-- **Corollary `cor:apa` (`main.tex:180-181`, `309`)**: for any `ℓ : ℝ` and `ε > 0`, running
`k = ⌈log₂(ℓ / ε)⌉₊` iterations of Algorithm `APA` (taking `2 * ⌈log₂(ℓ / ε)⌉₊` synchronous
rounds) yields an `(ℓ, ε, ⌈n / 2⌉ - 1)`-secure protocol for approximate agreement. -/
theorem cor_apa [DecidableEq P] {PK SK Sig : Type*}
    (sig : SignatureScheme P ℝ PK SK Sig)
    {H : Finset P} {hH : H.Nonempty}
    (hF : (Finset.univ \ H).card ≤ halfFaultBound (Fintype.card P))
    (r : P → ℝ) (adv : ℕ → P → CBRushingAdversary P ℝ Sig)
    (hunf : ∀ i w, (adv i w).Unforgeable sig H w (iteratedApaOutput sig H adv r i w))
    {ℓ ε : ℝ} (hε : 0 < ε) :
    IsApproxAgreementExec H hH ℓ ε r
      (iteratedApaOutput sig H adv r (Nat.ceil (Real.logb 2 (ℓ / ε)))) := by
  set k := Nat.ceil (Real.logb 2 (ℓ / ε))
  have hspec := iteratedApaOutput_spec (hH := hH) sig hF r adv hunf ℓ k
  have hle : ℓ / (2 : ℝ) ^ k ≤ ε := by
    by_cases hℓε : ℓ ≤ ε
    · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · push Not at hℓε
      have hℓpos : 0 < ℓ := hε.trans hℓε
      have hratio : 0 < ℓ / ε := div_pos hℓpos hε
      have hlog : Real.logb 2 (ℓ / ε) ≤ (k : ℝ) := Nat.le_ceil _
      have hrpow : ℓ / ε ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hratio]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      rw [Real.rpow_natCast] at hrpow
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hε).mp hrpow
      linarith
  exact ⟨fun hsp ↦ (hspec.consistency hsp).trans hle, hspec.validity⟩

end ApproximateAgreement

end Papers.arxiv_2203_02553

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2207_02057.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time Maximum Weight Stable Matching (MWSM)

Implements a computable, polynomial-time solver for the **Maximum Weight Stable Matching**
problem (`main.tex:219-225, 281`) on any `IncompleteInstance m n` with duplicate-free strict
preference lists and arbitrary integer weights `w : Fin m → Fin n → ℤ`.

## Algorithm and correctness

1. **Birkhoff generators via truncated Deferred Acceptance (`truncateInstance`,
   `candidateGenerators`)**:
   For each proposer `p : Fin m` and rank `k < (I.propPref p).length`, truncating `p`'s list to
   `(I.propPref p).drop k` and truncating each dropped receiver `r`'s list to agents strictly
   preferred to `p` yields via `IncompleteInstance.deferredAcceptance` the proposer-optimal stable
   matching of `I` in which `p` has rank at least `k` (whenever one exists). Collecting all valid
   outputs yields at most `m * n` elements generating the entire distributive lattice
   `OrderDual I.Stable` under joins.
2. **Join-irreducible poset and modular weight decomposition (`joinIrredList`, `marginalWeight`)**:
   Filtering the generator list to join-irreducibles `J` (size `≤ m * n`) yields Birkhoff's
   order isomorphism between downward-closed subsets of `J` and stable matchings. Because
   `matchingWeight w` is modular on `I.Stable` (`W(x ⊔ y) + W(x ⊓ y) = W(x) + W(y)`), every
   stable matching `M(S) = ⋁_{j ∈ S} j` satisfies
   `W(M(S)) = W(M₀) + ∑_{j ∈ S} (W(j) - W(pred j))`.
3. **Picard minimum `s`-`t` cut reduction via Edmonds–Karp (`picardNetwork`,
   `maxWeightStableMatching`)**:
   Maximizing `∑_{j ∈ S} Δ(j)` over downward-closed `S ⊆ J` reduces to finding a minimum `s`-`t`
   cut in a flow network on `|J| + 2 ≤ m * n + 2` vertices, solved by
   `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` in at most `(|J| + 2) * |J| ^ 2` augmentations.

## Main definitions and results

* `matchingWeight`: total integer weight of a partial matching.
* `maxWeightStableMatching`: computable MWSM solver returning a stable matching.
* `isStable_maxWeightStableMatching`: the output is stable.
* `matchingWeight_le_maxWeightStableMatching`: the output maximizes `matchingWeight w` over all
  stable matchings.
* `maxWeightStableMatching_augmentations_le`: polynomial bound on the underlying Edmonds–Karp
  network size and augmentation count.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching
open Cslib.Algorithms.Lean.MaxFlow

/-! ### Total weight and modularity on the lattice of stable matchings -/

/-- Total integer weight of a partial matching `μ` under edge weights `w : Fin m → Fin n → ℤ`. -/
@[expose] def matchingWeight {m n : ℕ} (w : Fin m → Fin n → ℤ) (μ : PartialMatching m n) : ℤ :=
  ∑ p : Fin m, match μ p with
    | some r => w p r
    | none => 0

/-- Total weight under an indicator (`0`/`1`) edge-weight function equals the number of matched
proposers whose assigned pair satisfies `P`. -/
theorem matchingWeight_ite_one_zero {m n : ℕ} (P : Fin m → Fin n → Prop)
    [∀ p r, Decidable (P p r)] (μ : PartialMatching m n) :
    matchingWeight (fun p r => if P p r then (1 : ℤ) else 0) μ =
      ∑ p : Fin m, if ∃ r, μ p = some r ∧ P p r then (1 : ℤ) else 0 := by
  unfold matchingWeight
  refine Finset.sum_congr rfl fun p _ => ?_
  cases h : μ p <;> simp

/-- Modularity of `matchingWeight` on the distributive lattice of stable matchings:
`W(propJoin μ ν) + W(propMeet μ ν) = W(μ) + W(ν)`. -/
theorem matchingWeight_propJoin_add_propMeet {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) {μ ν : PartialMatching m n}
    (hμ : I.IsStable μ) (hν : I.IsStable ν) :
    matchingWeight w (I.propJoin hμ hν) + matchingWeight w (I.propMeet hμ hν) =
      matchingWeight w μ + matchingWeight w ν := by
  simp only [matchingWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hjoin := I.propRank_propJoin hμ hν p
  have hmeet := I.propRank_propMeet hμ hν p
  have hJ_ir : I.IsIndividuallyRational (I.propJoin hμ hν) := (I.isStable_propJoin hμ hν).1
  have hM_ir : I.IsIndividuallyRational (I.propMeet hμ hν) := (I.isStable_propMeet hμ hν).1
  rcases le_total (I.propRank p (μ p)) (I.propRank p (ν p)) with hle | hle
  · rw [min_eq_left hle] at hjoin
    rw [max_eq_right hle] at hmeet
    have eJ : I.propJoin hμ hν p = μ p :=
      I.eq_of_propRank_eq_of_isIndividuallyRational hJ_ir hμ.1 hjoin
    have eM : I.propMeet hμ hν p = ν p :=
      I.eq_of_propRank_eq_of_isIndividuallyRational hM_ir hν.1 hmeet
    rw [eJ, eM]
  · rw [min_eq_right hle] at hjoin
    rw [max_eq_left hle] at hmeet
    have eJ : I.propJoin hμ hν p = ν p :=
      I.eq_of_propRank_eq_of_isIndividuallyRational hJ_ir hν.1 hjoin
    have eM : I.propMeet hμ hν p = μ p :=
      I.eq_of_propRank_eq_of_isIndividuallyRational hM_ir hμ.1 hmeet
    rw [eJ, eM, add_comm]

/-! ### Truncation and Birkhoff generators via Deferred Acceptance -/

/-- Truncated instance `I'_{p, k}` obtained by deleting the first `k` entries from proposer `p`'s
preference list and deleting `p` and all less-preferred proposers from the preference list of every
deleted receiver. -/
@[expose] def truncateInstance {m n : ℕ} (I : IncompleteInstance m n) (p : Fin m) (k : ℕ) :
    IncompleteInstance m n where
  propPref q := if q = p then (I.propPref p).drop k else I.propPref q
  recvPref r :=
    if r ∈ (I.propPref p).take k then (I.recvPref r).takeWhile (· ≠ p) else I.recvPref r

private theorem mem_of_mem_takeWhile_aux {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l.takeWhile p) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.takeWhile_cons] at hx
    split_ifs at hx
    · rcases List.mem_cons.1 hx with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih h)
    · cases hx

private theorem takeWhile_eq_self_aux {α : Type*} {l : List α} {p : α → Bool}
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.takeWhile_cons, ite_eq_left (h y List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem y hx))]

private theorem mem_takeWhile_ne_iff {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a x : α} (hx : x ∈ l) :
    x ∈ l.takeWhile (· ≠ a) ↔ l.idxOf x < l.idxOf a := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    by_cases hya : y = a
    · subst hya
      simp [List.idxOf_cons_self]
    · have hne : (decide (y ≠ a)) = true := decide_eq_true hya
      rw [List.takeWhile_cons, ite_eq_left hne, List.mem_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hya]
      · have hxy : y ≠ x := fun h => hnd.1 (h ▸ hx')
        rw [List.idxOf_cons_ne _ hxy, List.idxOf_cons_ne _ hya, Nat.succ_lt_succ_iff]
        simp only [hxy.symm, false_or]
        exact ih hnd.2 hx'

private theorem idxOf_takeWhile_eq {α : Type*} [DecidableEq α] {l : List α} {p : α → Bool}
    {x : α} (hx : x ∈ l.takeWhile p) :
    (l.takeWhile p).idxOf x = l.idxOf x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.takeWhile_cons] at hx ⊢
    by_cases hpy : p y = true
    · simp only [hpy, ↓reduceIte] at hx ⊢
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [List.idxOf_cons_ne _ hyx, List.idxOf_cons_ne _ hyx]
        have hx' : x ∈ ys.takeWhile p := by
          rcases List.mem_cons.1 hx with rfl | h
          · exact absurd rfl hyx
          · exact h
        exact congrArg Nat.succ (ih hx')
    · simp [hpy] at hx

private theorem mem_drop_iff_idxOf_ge {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : ℕ) {x : α} (hx : x ∈ l) :
    x ∈ l.drop k ↔ k ≤ l.idxOf x := by
  induction l generalizing k with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp [hx]
    | succ k' =>
      simp only [List.drop_succ_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · rw [List.idxOf_cons_self]
        exact ⟨fun hmem => absurd (List.mem_of_mem_drop hmem) hnd.1, fun h => by omega⟩
      · have hxy : y ≠ x := fun h => hnd.1 (h ▸ hx')
        rw [List.idxOf_cons_ne _ hxy, Nat.succ_le_succ_iff]
        exact ih hnd.2 k' hx'

private theorem idxOf_drop_eq {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : ℕ) {x : α} (hx : x ∈ l.drop k) :
    (l.drop k).idxOf x + k = l.idxOf x := by
  induction l generalizing k with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons] at hx ⊢
      have hx_ys : x ∈ ys := List.mem_of_mem_drop hx
      have hxy : y ≠ x := fun h => hnd.1 (h ▸ hx_ys)
      rw [List.idxOf_cons_ne _ hxy]
      have := ih hnd.2 k' hx
      omega

private theorem mem_take_iff_idxOf_lt {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : ℕ) {x : α} (hx : x ∈ l) :
    x ∈ l.take k ↔ l.idxOf x < k := by
  induction l generalizing k with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.mem_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · simp [List.idxOf_cons_self]
      · have hxy : y ≠ x := fun h => hnd.1 (h ▸ hx')
        rw [List.idxOf_cons_ne _ hxy, Nat.succ_lt_succ_iff]
        simp only [hxy.symm, false_or]
        exact ih hnd.2 k' hx'

/-- Any stable matching `N` of `I` with `k ≤ I.propRank p (N p)` remains stable in
`truncateInstance I p k`. -/
theorem isStable_truncateInstance_of_ge {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ q, (I.propPref q).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    (p : Fin m) (k : ℕ) {N : PartialMatching m n}
    (hN : I.IsStable N) (hk : k ≤ I.propRank p (N p)) :
    (truncateInstance I p k).IsStable N := by
  have hir : (truncateInstance I p k).IsIndividuallyRational N := by
    intro q r hqr
    have hacc := hN.1 q r hqr
    constructor
    · dsimp only [truncateInstance]
      by_cases hqp : q = p
      · subst hqp
        rw [ite_eq_left rfl, mem_drop_iff_idxOf_ge (hndP q) k hacc.1]
        simpa [hqr] using hk
      · rw [ite_eq_right hqp]; exact hacc.1
    · dsimp only [truncateInstance]
      by_cases hrS : r ∈ (I.propPref p).take k
      · rw [ite_eq_left hrS, mem_takeWhile_ne_iff (hndR r) hacc.2]
        have hr_mem : r ∈ I.propPref p := List.mem_of_mem_take hrS
        have hr_lt : I.propRank p (some r) < k :=
          (mem_take_iff_idxOf_lt (hndP p) k hr_mem).1 hrS
        have hp_lt : I.propRank p (some r) < I.propRank p (N p) := lt_of_lt_of_le hr_lt hk
        have hqp : q ≠ p := fun heq => by
          have hpr : N p = some r := heq ▸ hqr
          rw [hpr] at hp_lt
          exact lt_irrefl _ hp_lt
        have hr_le : I.recvRank r (some q) ≤ I.recvRank r (some p) := by
          by_contra hlt
          exact hN.2 p r ⟨hp_lt, N.eq_some_iff.2 hqr ▸ not_le.1 hlt⟩
        exact lt_of_le_of_ne hr_le fun heq => hqp ((List.idxOf_inj hacc.2).1 heq)
      · rw [ite_eq_right hrS]; exact hacc.2
  refine ⟨hir, fun q r hblk => ?_⟩
  have hacc_q := IncompleteInstance.IsBlockingPair.mem_propPref (truncateInstance I p k) hblk
  have hacc_r := IncompleteInstance.IsBlockingPair.mem_recvPref (truncateInstance I p k) hblk
  rcases hblk with ⟨hqp_lt, hrq_lt⟩
  refine hN.2 q r ⟨?_, ?_⟩
  · by_cases hqp : q = p
    · subst hqp
      simp only [truncateInstance, ↓reduceIte] at hacc_q
      have hr_mem : r ∈ I.propPref q := List.mem_of_mem_drop hacc_q
      cases hNq : N q with
      | none => exact (I.propRank_some_lt_none_iff q r).2 hr_mem
      | some r' =>
        have hr'_drop : r' ∈ (I.propPref q).drop k := by
          simpa [truncateInstance] using (hir q r' hNq).1
        simp only [IncompleteInstance.propRank_some, truncateInstance, ↓reduceIte, hNq] at hqp_lt
        have e1 := idxOf_drop_eq (hndP q) k hacc_q
        have e2 := idxOf_drop_eq (hndP q) k hr'_drop
        simp only [IncompleteInstance.propRank_some]
        omega
    · simpa [truncateInstance, IncompleteInstance.propRank, hqp] using hqp_lt
  · by_cases hrS : r ∈ (I.propPref p).take k
    · simp only [truncateInstance, hrS, ↓reduceIte] at hacc_r
      have hq_mem : q ∈ I.recvPref r := mem_of_mem_takeWhile_aux hacc_r
      cases hNr : N.symm r with
      | none => exact (I.recvRank_some_lt_none_iff r q).2 hq_mem
      | some q' =>
        have hq'_tw : q' ∈ (I.recvPref r).takeWhile (· ≠ p) := by
          simpa [truncateInstance, hrS] using (hir q' r (N.eq_some_iff.1 hNr)).2
        simp only [IncompleteInstance.recvRank_some, truncateInstance, hrS, ↓reduceIte,
          hNr] at hrq_lt
        rw [idxOf_takeWhile_eq hacc_r, idxOf_takeWhile_eq hq'_tw] at hrq_lt
        exact hrq_lt
    · simpa [truncateInstance, IncompleteInstance.recvRank, hrS] using hrq_lt

/-- Key generator theorem: if `N` is stable in `I` and `k ≤ I.propRank p (N p)`, then
`M := (truncateInstance I p k).deferredAcceptance` is stable in `I`, satisfies
`k ≤ I.propRank p (M p)`, and men-dominates `N`. -/
theorem truncated_deferredAcceptance_spec {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ q, (I.propPref q).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    (p : Fin m) (k : ℕ) {N : PartialMatching m n}
    (hN : I.IsStable N) (hk : k ≤ I.propRank p (N p)) :
    let M := (truncateInstance I p k).deferredAcceptance
    I.IsStable M ∧ k ≤ I.propRank p (M p) ∧ MenDominates I M N := by
  intro M
  have hN_tr : (truncateInstance I p k).IsStable N :=
    isStable_truncateInstance_of_ge I hndP hndR p k hN hk
  have hM_tr : (truncateInstance I p k).IsStable M :=
    (truncateInstance I p k).isStable_deferredAcceptance
  have hM_opt : ∀ q, (truncateInstance I p k).propRank q (M q) ≤
      (truncateInstance I p k).propRank q (N q) :=
    (truncateInstance I p k).propRank_deferredAcceptance_le_of_isStable hN_tr
  have hM_ir : I.IsIndividuallyRational M := fun q r hqr => by
    have ⟨hp', hr'⟩ := hM_tr.1 q r hqr
    dsimp only [truncateInstance] at hp' hr'
    constructor
    · split_ifs at hp' with hqp
      · subst hqp; exact List.mem_of_mem_drop hp'
      · exact hp'
    · split_ifs at hr'
      · exact mem_of_mem_takeWhile_aux hr'
      · exact hr'
  have hM_ge : k ≤ I.propRank p (M p) := by
    cases hMp : M p with
    | none => exact hk.trans (I.propRank_le_propRank_none p _)
    | some r =>
      have hr_drop : r ∈ (I.propPref p).drop k := by
        simpa [truncateInstance] using (hM_tr.1 p r hMp).1
      exact (mem_drop_iff_idxOf_ge (hndP p) k (hM_ir p r hMp).1).1 hr_drop
  have hM_dom : MenDominates I M N := fun q => by
    have hle := hM_opt q
    by_cases hqp : q = p
    · subst hqp
      cases hMq : M q with
      | none =>
        have hsame := (truncateInstance I q k).matchedProposers_eq_of_isStable hM_tr hN_tr
        have hNq : N q = none := by
          have hEq := congrArg (q ∈ ·) hsame
          rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers,
            hMq] at hEq
          exact Option.not_isSome_iff_eq_none.1 (by simp [← hEq])
        rw [hNq]
      | some r₁ =>
        cases hNq : N q with
        | none => exact I.propRank_le_propRank_none q _
        | some r₂ =>
          have h1 : r₁ ∈ (I.propPref q).drop k := by
            simpa [truncateInstance] using (hM_tr.1 q r₁ hMq).1
          have h2 : r₂ ∈ (I.propPref q).drop k := by
            simpa [truncateInstance] using (hN_tr.1 q r₂ hNq).1
          rw [hMq, hNq] at hle
          simp only [IncompleteInstance.propRank_some, truncateInstance, ↓reduceIte] at hle
          have e1 := idxOf_drop_eq (hndP q) k h1
          have e2 := idxOf_drop_eq (hndP q) k h2
          simp only [IncompleteInstance.propRank_some]
          omega
    · have hprop_eq : (truncateInstance I p k).propPref q = I.propPref q := by
        simp [truncateInstance, hqp]
      have hrank_eq : ∀ o, (truncateInstance I p k).propRank q o = I.propRank q o := fun o => by
        cases o <;> simp [IncompleteInstance.propRank, hprop_eq]
      rwa [hrank_eq, hrank_eq] at hle
  have hM_st : I.IsStable M := by
    refine ⟨hM_ir, fun q r ⟨hqp_lt, hrq_lt⟩ => ?_⟩
    have hr_mem : r ∈ I.propPref q :=
      (I.propRank_some_lt_none_iff q r).1 (lt_of_lt_of_le hqp_lt (I.propRank_le_propRank_none q _))
    have hq_mem : q ∈ I.recvPref r :=
      (I.recvRank_some_lt_none_iff r q).1 (lt_of_lt_of_le hrq_lt (I.recvRank_le_recvRank_none r _))
    by_cases hrS : r ∈ (I.propPref p).take k
    · by_cases hp_acc : p ∈ I.recvPref r
      · have hr_lt_k : I.propRank p (some r) < k :=
          (mem_take_iff_idxOf_lt (hndP p) k (List.mem_of_mem_take hrS)).1 hrS
        have hp_lt_N : I.propRank p (some r) < I.propRank p (N p) := lt_of_lt_of_le hr_lt_k hk
        have hNr_some : (N.symm r).isSome := by
          by_contra hnone
          rw [Option.not_isSome_iff_eq_none] at hnone
          exact hN.2 p r ⟨hp_lt_N, by rw [hnone, I.recvRank_some_lt_none_iff]; exact hp_acc⟩
        have hMr_some : (M.symm r).isSome := by
          have hsame := (truncateInstance I p k).matchedReceivers_eq_of_isStable hM_tr hN_tr
          have hEq := congrArg (r ∈ ·) hsame
          rw [PartialMatching.mem_matchedReceivers, PartialMatching.mem_matchedReceivers] at hEq
          exact hEq.mpr hNr_some
        obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hMr_some
        have hq'_tw : q' ∈ (I.recvPref r).takeWhile (· ≠ p) := by
          simpa [truncateInstance, hrS] using (hM_tr.1 q' r (M.eq_some_iff.1 hq')).2
        have hq'_lt_p : I.recvRank r (some q') < I.recvRank r (some p) :=
          (mem_takeWhile_ne_iff (hndR r) (hM_ir q' r (M.eq_some_iff.1 hq')).2).1 hq'_tw
        have hq_lt_p : I.recvRank r (some q) < I.recvRank r (some p) :=
          lt_trans (hq' ▸ hrq_lt) hq'_lt_p
        have hqp : q ≠ p := fun heq => lt_irrefl _ (heq ▸ hq_lt_p)
        have hq_tw : q ∈ (I.recvPref r).takeWhile (· ≠ p) :=
          (mem_takeWhile_ne_iff (hndR r) hq_mem).2 hq_lt_p
        refine hM_tr.2 q r ⟨?_, ?_⟩
        · simpa [truncateInstance, IncompleteInstance.propRank, hqp] using hqp_lt
        · simp only [IncompleteInstance.recvRank_some, truncateInstance, hrS, ↓reduceIte, hq']
          rw [idxOf_takeWhile_eq hq_tw, idxOf_takeWhile_eq hq'_tw]
          simpa [hq'] using hrq_lt
      · have hqp : q ≠ p := fun heq => hp_acc (heq ▸ hq_mem)
        have htw_eq : (I.recvPref r).takeWhile (fun x => !decide (x = p)) = I.recvPref r :=
          takeWhile_eq_self_aux fun x hx => by
            have hne : x ≠ p := fun heq => hp_acc (heq ▸ hx)
            simp [hne]
        have hrecv_eq : (truncateInstance I p k).recvPref r = I.recvPref r := by
          simp [truncateInstance, hrS, htw_eq]
        refine hM_tr.2 q r ⟨?_, ?_⟩
        · simpa [truncateInstance, IncompleteInstance.propRank, hqp] using hqp_lt
        · have hrank_eq : ∀ o, (truncateInstance I p k).recvRank r o = I.recvRank r o := fun o => by
            cases o <;> simp [IncompleteInstance.recvRank, hrecv_eq]
          rwa [hrank_eq, hrank_eq]
    · refine hM_tr.2 q r ⟨?_, ?_⟩
      · by_cases hqp : q = p
        · subst hqp
          have hr_ge : k ≤ (I.propPref q).idxOf r :=
            not_lt.1 fun hlt => hrS ((mem_take_iff_idxOf_lt (hndP q) k hr_mem).2 hlt)
          have hr_drop : r ∈ (I.propPref q).drop k :=
            (mem_drop_iff_idxOf_ge (hndP q) k hr_mem).2 hr_ge
          cases hMq : M q with
          | none =>
            rw [(truncateInstance I q k).propRank_some_lt_none_iff]
            simpa [truncateInstance] using hr_drop
          | some r' =>
            have hr'_drop : r' ∈ (I.propPref q).drop k := by
              simpa [truncateInstance] using (hM_tr.1 q r' hMq).1
            simp only [IncompleteInstance.propRank_some, truncateInstance, ↓reduceIte]
            have e1 := idxOf_drop_eq (hndP q) k hr_drop
            have e2 := idxOf_drop_eq (hndP q) k hr'_drop
            simp only [hMq, IncompleteInstance.propRank_some] at hqp_lt
            omega
        · simpa [truncateInstance, IncompleteInstance.propRank, hqp] using hqp_lt
      · simpa [truncateInstance, IncompleteInstance.recvRank, hrS] using hrq_lt
  exact ⟨hM_st, hM_ge, hM_dom⟩

/-! ### Distributive lattice of stable matchings, join-irreducibles, and weight decomposition -/

/-- Dual lattice of stable matchings `OrderDual I.Stable`, ordered so `x ≤ y ↔ MenDominates I x y`,
with `⊥` the men-optimal matching, `x ⊔ y = propMeet x y`, and `x ⊓ y = propJoin x y`. -/
abbrev StableDual {m n : ℕ} (I : IncompleteInstance m n) := OrderDual I.Stable

private theorem stableDual_le_iff {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) :
    x ≤ y ↔ MenDominates I (OrderDual.ofDual x).1 (OrderDual.ofDual y).1 := by
  change OrderDual.ofDual y ≤ OrderDual.ofDual x ↔ _
  exact IncompleteInstance.Stable.le_iff

private theorem stableDual_bot_val {m n : ℕ} (I : IncompleteInstance m n) :
    (OrderDual.ofDual (⊥ : StableDual I)).1 = I.deferredAcceptance :=
  IncompleteInstance.Stable.coe_top

private theorem stableDual_weight_modular {m n : ℕ} {I : IncompleteInstance m n}
    (w : Fin m → Fin n → ℤ) (x y : StableDual I) :
    matchingWeight w (OrderDual.ofDual (x ⊔ y)).1 +
      matchingWeight w (OrderDual.ofDual (x ⊓ y)).1 =
      matchingWeight w (OrderDual.ofDual x).1 + matchingWeight w (OrderDual.ofDual y).1 := by
  rw [add_comm]
  exact matchingWeight_propJoin_add_propMeet I w (OrderDual.ofDual x).2 (OrderDual.ofDual y).2

/-- Computable Boolean equality test on `StableDual I` (avoids orphan `DecidableEq` instances). -/
@[expose] def stableDualEqBool {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) : Bool :=
  (List.finRange m).all fun p => decide ((OrderDual.ofDual x).1 p = (OrderDual.ofDual y).1 p)

theorem stableDualEqBool_eq_true {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) :
    stableDualEqBool x y = true ↔ x = y := by
  simp only [stableDualEqBool, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro h
    exact OrderDual.ofDual.injective (Subtype.ext (PEquiv.ext h))
  · intro h p
    rw [h]

/-- Computable Boolean `≤` test on `StableDual I`. -/
@[expose] def stableDualLeBool {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) : Bool :=
  (List.finRange m).all fun p =>
    decide (I.propRank p ((OrderDual.ofDual x).1 p) ≤ I.propRank p ((OrderDual.ofDual y).1 p))

theorem stableDualLeBool_eq_true {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) :
    stableDualLeBool x y = true ↔ x ≤ y := by
  rw [stableDual_le_iff, menDominates_iff]
  simp [stableDualLeBool]

/-- Computable Boolean `<` test on `StableDual I`. -/
@[expose] def stableDualLtBool {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) : Bool :=
  stableDualLeBool x y && !stableDualLeBool y x

theorem stableDualLtBool_eq_true {m n : ℕ} {I : IncompleteInstance m n}
    (x y : StableDual I) :
    stableDualLtBool x y = true ↔ x < y := by
  rw [lt_iff_le_not_ge]
  simp only [stableDualLtBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, stableDualLeBool_eq_true]

/-- Computable list deduplication parameterized by a Boolean equality predicate. -/
private def dedupBy {α : Type*} (eqb : α → α → Bool) : List α → List α
  | [] => []
  | a :: l =>
    let r := dedupBy eqb l
    if r.any (eqb a) then r else a :: r

private theorem mem_dedupBy_iff {α : Type*} {eqb : α → α → Bool}
    (heqb : ∀ x y, eqb x y = true ↔ x = y) (l : List α) (x : α) :
    x ∈ dedupBy eqb l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupBy]
  | cons a as ih =>
    simp only [dedupBy, List.mem_cons]
    by_cases h : (dedupBy eqb as).any (eqb a) = true
    · rw [ite_eq_left h]
      have ha : a ∈ dedupBy eqb as := by
        obtain ⟨b, hb, hab⟩ := List.any_eq_true.1 h
        exact ((heqb a b).1 hab) ▸ hb
      rw [ih]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx)
        · exact (ih.1 ha)
        · exact hx
    · rw [ite_eq_right h, List.mem_cons, ih]

private theorem nodup_dedupBy {α : Type*} {eqb : α → α → Bool}
    (heqb : ∀ x y, eqb x y = true ↔ x = y) (l : List α) :
    (dedupBy eqb l).Nodup := by
  induction l with
  | nil => simp [dedupBy]
  | cons a as ih =>
    simp only [dedupBy]
    by_cases h : (dedupBy eqb as).any (eqb a) = true
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h, List.nodup_cons]
      refine ⟨fun ha => h (List.any_eq_true.2 ⟨a, ha, (heqb a a).2 rfl⟩), ih⟩

private theorem length_dedupBy_le {α : Type*} (eqb : α → α → Bool) (l : List α) :
    (dedupBy eqb l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupBy]
  | cons a as ih =>
    simp only [dedupBy, List.length_cons]
    by_cases h : (dedupBy eqb as).any (eqb a) = true
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h, List.length_cons]; omega

/-- Computable list of candidate Birkhoff generators obtained by running Deferred Acceptance on
`truncateInstance I p k` for every `p : Fin m` and `k < (I.propPref p).length`. -/
def candidateGenerators {m n : ℕ} (I : IncompleteInstance m n) : List (StableDual I) :=
  dedupBy stableDualEqBool <|
    (List.finRange m).flatMap fun p =>
      (List.range (I.propPref p).length).filterMap fun k =>
        let M := (truncateInstance I p k).deferredAcceptance
        if h : I.IsStable M ∧ k ≤ I.propRank p (M p) then
          let s : I.Stable := ⟨M, h.1⟩
          some (OrderDual.toDual s)
        else none

theorem length_candidateGenerators_le {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) :
    (candidateGenerators I).length ≤ m * n := by
  refine (length_dedupBy_le _ _).trans ?_
  rw [List.length_flatMap]
  have hbound : ∀ l : List (Fin m),
      (l.map fun p => ((List.range (I.propPref p).length).filterMap fun k =>
        let M := (truncateInstance I p k).deferredAcceptance
        if h : I.IsStable M ∧ k ≤ I.propRank p (M p) then
          let s : I.Stable := ⟨M, h.1⟩
          some (OrderDual.toDual s)
        else none).length).sum ≤ l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hlen_fm : ((List.range (I.propPref p).length).filterMap fun k =>
          let M := (truncateInstance I p k).deferredAcceptance
          if h : I.IsStable M ∧ k ≤ I.propRank p (M p) then
            let s : I.Stable := ⟨M, h.1⟩
            some (OrderDual.toDual s)
          else none).length ≤ (I.propPref p).length :=
        (List.length_filterMap_le _ _).trans (by simp)
      have hlen_n : (I.propPref p).length ≤ n := by
        have := List.toFinset_card_of_nodup (hndP p)
        have hle := Finset.card_le_univ (I.propPref p).toFinset
        simp only [Fintype.card_fin] at hle
        omega
      rw [add_comm (ps.length * n) n]
      exact Nat.add_le_add (hlen_fm.trans hlen_n) ih
  simpa using hbound (List.finRange m)

/-- Computable join of a list of elements in `StableDual I`. -/
def listSup {m n : ℕ} {I : IncompleteInstance m n} (L : List (StableDual I)) : StableDual I :=
  L.foldl (· ⊔ ·) ⊥

private theorem foldl_sup_eq_sup_finset {α : Type*} [SemilatticeSup α] [OrderBot α]
    [DecidableEq α] (L : List α) (init : α) :
    L.foldl (· ⊔ ·) init = init ⊔ L.toFinset.sup id := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert, id_eq]
    rw [ih (init ⊔ a), sup_assoc]

private theorem listSup_eq_finsetSup {m n : ℕ} {I : IncompleteInstance m n}
    [DecidableEq (StableDual I)] (L : List (StableDual I)) :
    listSup L = L.toFinset.sup id := by
  simpa [listSup] using foldl_sup_eq_sup_finset L ⊥

/-- Every stable matching in `StableDual I` is the join of all candidate generators below it. -/
theorem eq_sup_candidates_le {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    (x : StableDual I) :
    listSup ((candidateGenerators I).filter fun c => stableDualLeBool c x) = x := by
  classical
  rw [listSup_eq_finsetSup]
  have hle : ((candidateGenerators I).filter fun c => stableDualLeBool c x).toFinset.sup id ≤ x :=
    Finset.sup_le fun c hc => by
      have hc' := List.mem_filter.1 (List.mem_toFinset.1 hc)
      exact (stableDualLeBool_eq_true c x).1 hc'.2
  refine le_antisymm hle ?_
  rw [stableDual_le_iff]
  intro p
  set s := ((candidateGenerators I).filter fun c => stableDualLeBool c x).toFinset.sup id
  cases hxp : (OrderDual.ofDual x).1 p with
  | none =>
    have hsame := I.matchedProposers_eq_of_isStable (OrderDual.ofDual s).2 (OrderDual.ofDual x).2
    have hsp : (OrderDual.ofDual s).1 p = none := by
      have hEq := congrArg (p ∈ ·) hsame
      rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers, hxp] at hEq
      have hfalse : ((OrderDual.ofDual s).1 p).isSome = false := by
        simpa [Option.isSome_none] using hEq
      exact Option.not_isSome_iff_eq_none.1 (by simp [hfalse])
    rw [hsp]
  | some r =>
    have hr_mem : r ∈ I.propPref p := ((OrderDual.ofDual x).2.1 p r hxp).1
    let k := I.propRank p (some r)
    have hk_lt : k < (I.propPref p).length := List.idxOf_lt_length_iff.2 hr_mem
    have hspec := truncated_deferredAcceptance_spec I hndP hndR p k (OrderDual.ofDual x).2
      (by rw [hxp])
    let M := (truncateInstance I p k).deferredAcceptance
    let stM : I.Stable := ⟨M, hspec.1⟩
    let c : StableDual I := OrderDual.toDual stM
    have hc_mem : c ∈ candidateGenerators I := by
      rw [candidateGenerators, mem_dedupBy_iff stableDualEqBool_eq_true, List.mem_flatMap]
      refine ⟨p, List.mem_finRange p, List.mem_filterMap.2 ⟨k, List.mem_range.2 hk_lt, ?_⟩⟩
      have hcond : I.IsStable M ∧ k ≤ I.propRank p (M p) := ⟨hspec.1, hspec.2.1⟩
      simp [M, stM, c, hcond]
    have hc_le : c ≤ x := (stableDual_le_iff c x).2 hspec.2.2
    have hc_le_s : c ≤ s := Finset.le_sup (f := id)
      (List.mem_toFinset.2 (List.mem_filter.2 ⟨hc_mem, (stableDualLeBool_eq_true c x).2 hc_le⟩))
    have hrank_c_s := (stableDual_le_iff c s).1 hc_le_s p
    exact hspec.2.1.trans hrank_c_s

/-- Lower cover / predecessor of `c` inside the candidate generators: join of all candidates
strictly below `c`. -/
def candidatePred {m n : ℕ} (I : IncompleteInstance m n) (c : StableDual I) : StableDual I :=
  listSup ((candidateGenerators I).filter fun c' => stableDualLtBool c' c)

private theorem candidatePred_eq_finsetSup {m n : ℕ} (I : IncompleteInstance m n)
    [DecidableEq (StableDual I)] (c : StableDual I) :
    candidatePred I c =
      ((candidateGenerators I).filter fun c' => stableDualLtBool c' c).toFinset.sup id :=
  listSup_eq_finsetSup _

/-- Computable list of join-irreducible elements of `StableDual I` (the Birkhoff poset `J(L)`). -/
def joinIrredList {m n : ℕ} (I : IncompleteInstance m n) : List (StableDual I) :=
  (candidateGenerators I).filter fun c =>
    !stableDualEqBool c ⊥ && !stableDualEqBool (candidatePred I c) c

theorem nodup_joinIrredList {m n : ℕ} (I : IncompleteInstance m n) :
    (joinIrredList I).Nodup :=
  (nodup_dedupBy stableDualEqBool_eq_true _).filter _

theorem length_joinIrredList_le {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) :
    (joinIrredList I).length ≤ m * n :=
  (List.length_filter_le _ _).trans (length_candidateGenerators_le I hndP)

theorem mem_joinIrredList_iff {m n : ℕ} (I : IncompleteInstance m n) (c : StableDual I) :
    c ∈ joinIrredList I ↔ c ∈ candidateGenerators I ∧ c ≠ ⊥ ∧ candidatePred I c ≠ c := by
  simp only [joinIrredList, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, stableDualEqBool_eq_true]

theorem candidatePred_lt_of_mem_joinIrred {m n : ℕ} (I : IncompleteInstance m n)
    {j : StableDual I} (hj : j ∈ joinIrredList I) :
    candidatePred I j < j := by
  classical
  have hle : candidatePred I j ≤ j := by
    rw [candidatePred_eq_finsetSup]
    exact Finset.sup_le fun c hc =>
      le_of_lt ((stableDualLtBool_eq_true c j).1 (List.mem_filter.1 (List.mem_toFinset.1 hc)).2)
  exact lt_of_le_of_ne hle ((mem_joinIrredList_iff I j).1 hj).2.2

/-- Every element strictly below `j` lies below `candidatePred I j`. -/
theorem le_candidatePred_of_lt {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    {j y : StableDual I} (hy : y < j) :
    y ≤ candidatePred I j := by
  classical
  rw [← eq_sup_candidates_le I hndP hndR y, listSup_eq_finsetSup, candidatePred_eq_finsetSup]
  refine Finset.sup_le fun c hc => ?_
  have ⟨hcC, hcy⟩ := List.mem_filter.1 (List.mem_toFinset.1 hc)
  have hlt : c < j := lt_of_le_of_lt ((stableDualLeBool_eq_true c y).1 hcy) hy
  exact Finset.le_sup (f := id)
    (List.mem_toFinset.2 (List.mem_filter.2 ⟨hcC, (stableDualLtBool_eq_true c j).2 hlt⟩))

/-- Every element of `joinIrredList I` is genuinely join-prime (join-irreducible) in the
distributive lattice `StableDual I`. -/
theorem joinIrred_le_sup_iff {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    {j : StableDual I} (hj : j ∈ joinIrredList I) (a b : StableDual I) :
    j ≤ a ⊔ b ↔ j ≤ a ∨ j ≤ b := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have ha : j ⊓ a < j := lt_of_le_of_ne inf_le_left fun heq => hnot.1 (heq ▸ inf_le_right)
    have hb : j ⊓ b < j := lt_of_le_of_ne inf_le_left fun heq => hnot.2 (heq ▸ inf_le_right)
    have h1 : j ⊓ a ≤ candidatePred I j := le_candidatePred_of_lt I hndP hndR ha
    have h2 : j ⊓ b ≤ candidatePred I j := le_candidatePred_of_lt I hndP hndR hb
    have hj_eq : j = (j ⊓ a) ⊔ (j ⊓ b) := by
      rw [← inf_sup_left, inf_eq_left.2 h]
    have hle : j ≤ candidatePred I j := by
      calc j = (j ⊓ a) ⊔ (j ⊓ b) := hj_eq
        _ ≤ candidatePred I j := sup_le h1 h2
    exact not_lt_of_ge hle (candidatePred_lt_of_mem_joinIrred I hj)
  · rintro (ha | hb)
    · exact ha.trans le_sup_left
    · exact hb.trans le_sup_right

/-- Join-primality over finite joins: `j ≤ S.sup id ↔ ∃ s ∈ S, j ≤ s`. -/
theorem joinIrred_le_finsetSup_iff {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    {j : StableDual I} (hj : j ∈ joinIrredList I) (S : Finset (StableDual I)) :
    j ≤ S.sup id ↔ ∃ s ∈ S, j ≤ s := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hle
    exact ((mem_joinIrredList_iff I j).1 hj).2.1 (le_bot_iff.1 hle)
  | insert a s ha ih =>
    rw [Finset.sup_insert, id_eq, joinIrred_le_sup_iff I hndP hndR hj, ih]
    simp

/-- Every `x : StableDual I` is the join of all join-irreducibles `≤ x`. -/
theorem eq_sup_joinIrred_le {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    (x : StableDual I) :
    listSup ((joinIrredList I).filter fun j => stableDualLeBool j x) = x := by
  classical
  rw [listSup_eq_finsetSup]
  -- Strong induction on the number of candidates `≤ x`.
  suffices h : ∀ k (y : StableDual I),
      ((candidateGenerators I).filter fun c => stableDualLeBool c y).toFinset.card ≤ k →
      ((joinIrredList I).filter fun j => stableDualLeBool j y).toFinset.sup id = y from
    h _ x le_rfl
  intro k
  induction k with
  | zero =>
    intro y hcard
    have hempty : ((candidateGenerators I).filter fun c => stableDualLeBool c y).toFinset = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have hy : y = ⊥ := by
      have heq := eq_sup_candidates_le I hndP hndR y
      rw [listSup_eq_finsetSup, hempty, Finset.sup_empty] at heq
      exact heq.symm
    subst hy
    refine le_antisymm (Finset.sup_le fun j hj =>
      (stableDualLeBool_eq_true j ⊥).1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).2) bot_le
  | succ k ih =>
    intro y hcard
    refine le_antisymm (Finset.sup_le fun j hj =>
      (stableDualLeBool_eq_true j y).1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).2) ?_
    have heqy := eq_sup_candidates_le I hndP hndR y
    rw [listSup_eq_finsetSup] at heqy
    calc y = ((candidateGenerators I).filter fun c => stableDualLeBool c y).toFinset.sup id :=
          heqy.symm
      _ ≤ ((joinIrredList I).filter fun j => stableDualLeBool j y).toFinset.sup id := ?_
    refine Finset.sup_le fun c hc => ?_
    have ⟨hcC, hcyB⟩ := List.mem_filter.1 (List.mem_toFinset.1 hc)
    have hcy : c ≤ y := (stableDualLeBool_eq_true c y).1 hcyB
    by_cases hcJ : c ∈ joinIrredList I
    · exact Finset.le_sup (f := id) (List.mem_toFinset.2 (List.mem_filter.2 ⟨hcJ, hcyB⟩))
    · by_cases hcbot : c = ⊥
      · exact hcbot ▸ bot_le
      · have hpred : candidatePred I c = c := by
          by_contra hne
          exact hcJ ((mem_joinIrredList_iff I c).2 ⟨hcC, hcbot, hne⟩)
        rw [← hpred, candidatePred_eq_finsetSup]
        refine Finset.sup_le fun c' hc' => ?_
        have ⟨hc'C, hc'ltB⟩ := List.mem_filter.1 (List.mem_toFinset.1 hc')
        have hc'lt : c' < c := (stableDualLtBool_eq_true c' c).1 hc'ltB
        have hss : ((candidateGenerators I).filter fun z => stableDualLeBool z c').toFinset ⊂
            ((candidateGenerators I).filter fun z => stableDualLeBool z y).toFinset := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun heq => ?_⟩
          · have ⟨hzC, hzc'⟩ := List.mem_filter.1 (List.mem_toFinset.1 hz)
            have hzy : z ≤ y := ((stableDualLeBool_eq_true z c').1 hzc').trans
              ((le_of_lt hc'lt).trans hcy)
            exact List.mem_toFinset.2
              (List.mem_filter.2 ⟨hzC, (stableDualLeBool_eq_true z y).2 hzy⟩)
          · have hmem : c ∈ ((candidateGenerators I).filter fun z =>
                stableDualLeBool z c').toFinset :=
              heq ▸ List.mem_toFinset.2 (List.mem_filter.2 ⟨hcC, hcyB⟩)
            have hcc' : c ≤ c' :=
              (stableDualLeBool_eq_true c c').1 (List.mem_filter.1 (List.mem_toFinset.1 hmem)).2
            exact not_lt_of_ge hcc' hc'lt
        have hlt_card :
            ((candidateGenerators I).filter fun z => stableDualLeBool z c').toFinset.card ≤ k := by
          have := Finset.card_lt_card hss
          omega
        rw [← ih c' hlt_card]
        refine Finset.sup_le fun j hj => ?_
        have ⟨hjJ, hjc'⟩ := List.mem_filter.1 (List.mem_toFinset.1 hj)
        have hjy : j ≤ y := ((stableDualLeBool_eq_true j c').1 hjc').trans
          ((le_of_lt hc'lt).trans hcy)
        exact Finset.le_sup (f := id)
          (List.mem_toFinset.2 (List.mem_filter.2 ⟨hjJ, (stableDualLeBool_eq_true j y).2 hjy⟩))

/-- Every nonempty finite subset of a partial order has a maximal element. -/
private theorem exists_maximal_finset {α : Type*} [PartialOrder α] {T : Finset α}
    (hT : T.Nonempty) : ∃ j ∈ T, ∀ x ∈ T, j ≤ x → x = j := by
  classical
  induction T using Finset.induction with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx _ => Finset.mem_singleton.1 hx⟩
    · obtain ⟨j, hj, hjmax⟩ := ih hs
      by_cases hja : j ≤ a
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hax => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · rfl
        · have hxjeq : x = j := hjmax x hxs (hja.trans hax)
          exact le_antisymm (hxjeq ▸ hja) hax
      · refine ⟨j, Finset.mem_insert_of_mem hj, fun x hx hjx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxs
        · exact absurd hjx hja
        · exact hjmax x hxs hjx

/-- Marginal integer weight `Δ(j) = W(j) - W(candidatePred I j)` of a join-irreducible `j`. -/
@[expose] def marginalWeight {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) (j : StableDual I) : ℤ :=
  matchingWeight w (OrderDual.ofDual j).1 -
    matchingWeight w (OrderDual.ofDual (candidatePred I j)).1

/-- **Birkhoff + Modularity Exact Weight Decomposition**: for any downward-closed subset `S` of
`joinIrredList I`, `W(S.sup id) = W(M₀) + ∑ j ∈ S, Δ(j)`. -/
theorem matchingWeight_sup_lowerSet {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    (w : Fin m → Fin n → ℤ) (S : Finset (StableDual I))
    (hsub : ∀ j ∈ S, j ∈ joinIrredList I)
    (hdown : ∀ j₁ ∈ joinIrredList I, ∀ j₂ ∈ S, j₁ ≤ j₂ → j₁ ∈ S) :
    matchingWeight w (OrderDual.ofDual (S.sup id)).1 =
      matchingWeight w I.deferredAcceptance + ∑ j ∈ S, marginalWeight I w j := by
  classical
  suffices h : ∀ k (T : Finset (StableDual I)), T.card = k →
      (∀ j ∈ T, j ∈ joinIrredList I) →
      (∀ j₁ ∈ joinIrredList I, ∀ j₂ ∈ T, j₁ ≤ j₂ → j₁ ∈ T) →
      matchingWeight w (OrderDual.ofDual (T.sup id)).1 =
        matchingWeight w I.deferredAcceptance + ∑ j ∈ T, marginalWeight I w j from
    h S.card S rfl hsub hdown
  intro k
  induction k with
  | zero =>
    intro T hcard _ _
    have hT : T = ∅ := Finset.card_eq_zero.1 hcard
    subst hT
    rw [Finset.sup_empty, Finset.sum_empty, add_zero, stableDual_bot_val]
  | succ k ih =>
    intro T hcard hTsub hTdown
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j, hjT, hjmax⟩ := exists_maximal_finset hTne
    let T' := T.erase j
    have hT'card : T'.card = k := by
      change (T.erase j).card = k
      rw [Finset.card_erase_of_mem hjT]
      omega
    have hT'sub : ∀ x ∈ T', x ∈ joinIrredList I :=
      fun x hx => hTsub x (Finset.mem_of_mem_erase hx)
    have hT'down : ∀ j₁ ∈ joinIrredList I, ∀ j₂ ∈ T', j₁ ≤ j₂ → j₁ ∈ T' := by
      intro j₁ hj₁ j₂ hj₂ hle
      have hj₂T : j₂ ∈ T := Finset.mem_of_mem_erase hj₂
      have hj₂ne : j₂ ≠ j := (Finset.mem_erase.1 hj₂).1
      refine Finset.mem_erase.2 ⟨fun heq => hj₂ne (hjmax j₂ hj₂T (heq ▸ hle)),
        hTdown j₁ hj₁ j₂ hj₂T hle⟩
    have hjJ : j ∈ joinIrredList I := hTsub j hjT
    have hinf_eq : j ⊓ T'.sup id = candidatePred I j := by
      refine le_antisymm ?_ ?_
      · refine le_candidatePred_of_lt I hndP hndR (lt_of_le_of_ne inf_le_left fun heq => ?_)
        have hj_le : j ≤ T'.sup id := heq ▸ inf_le_right
        obtain ⟨s, hsT', hjs⟩ := (joinIrred_le_finsetSup_iff I hndP hndR hjJ T').1 hj_le
        have hsne : s ≠ j := (Finset.mem_erase.1 hsT').1
        have hsT : s ∈ T := Finset.mem_of_mem_erase hsT'
        exact hsne (hjmax s hsT hjs)
      · refine le_inf (le_of_lt (candidatePred_lt_of_mem_joinIrred I hjJ)) ?_
        have hpred_eq := eq_sup_joinIrred_le I hndP hndR (candidatePred I j)
        rw [listSup_eq_finsetSup] at hpred_eq
        rw [← hpred_eq]
        refine Finset.sup_le fun j' hj' => ?_
        have ⟨hj'J, hj'leB⟩ := List.mem_filter.1 (List.mem_toFinset.1 hj')
        have hj'le : j' ≤ candidatePred I j := (stableDualLeBool_eq_true j' _).1 hj'leB
        have hj'lt : j' < j := lt_of_le_of_lt hj'le (candidatePred_lt_of_mem_joinIrred I hjJ)
        have hj'T' : j' ∈ T' :=
          Finset.mem_erase.2 ⟨ne_of_lt hj'lt, hTdown j' hj'J j hjT (le_of_lt hj'lt)⟩
        exact Finset.le_sup (f := id) hj'T'
    have hsup_eq : T.sup id = j ⊔ T'.sup id := by
      rw [← Finset.insert_erase hjT, Finset.sup_insert, id_eq]
    have hmod := stableDual_weight_modular w j (T'.sup id)
    have hih := ih T' hT'card hT'sub hT'down
    have hsum : ∑ x ∈ T, marginalWeight I w x =
        marginalWeight I w j + ∑ x ∈ T', marginalWeight I w x := by
      rw [← Finset.add_sum_erase _ _ hjT]
    rw [hsup_eq, hsum]
    rw [hinf_eq, hih] at hmod
    have hmj : marginalWeight I w j =
        matchingWeight w (OrderDual.ofDual j).1 -
          matchingWeight w (OrderDual.ofDual (candidatePred I j)).1 := rfl
    linarith

/-! ### Picard's min-cut network and Edmonds–Karp MWSM solver -/

/-- Big finite capacity exceeding the sum of absolute marginal weights in Picard's network. -/
@[expose] def picardBigM {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) : ℕ :=
  1 + ∑ i : Fin (joinIrredList I).length,
    (marginalWeight I w ((joinIrredList I)[i.val])).natAbs

/-- Picard's directed flow network (`Cslib.Algorithms.Lean.MaxFlow.Network`) on
`Fin ((joinIrredList I).length + 2)`:
* `Fin.castAdd 2 i` represents the `i`-th join-irreducible `jᵢ`;
* `s = ⟨N, _⟩` is the source;
* `t = ⟨N + 1, _⟩` is the sink. -/
@[expose] def picardNetwork {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) : Network (Fin ((joinIrredList I).length + 2)) where
  s := ⟨(joinIrredList I).length, by omega⟩
  t := ⟨(joinIrredList I).length + 1, by omega⟩
  cap u v :=
    let N := (joinIrredList I).length
    if hu : u.val < N then
      let ju := (joinIrredList I)[u.val]
      if hv : v.val < N then
        let jv := (joinIrredList I)[v.val]
        if stableDualLtBool jv ju then picardBigM I w else 0
      else if v.val = N + 1 then
        (-marginalWeight I w ju).toNat
      else 0
    else if u.val = N then
      if hv : v.val < N then
        (marginalWeight I w ((joinIrredList I)[v.val])).toNat
      else 0
    else 0

theorem picardNetwork_s_ne_t {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) :
    (picardNetwork I w).s ≠ (picardNetwork I w).t := by
  intro h
  have := congrArg Fin.val h
  simp [picardNetwork] at this

/-- Computable **Maximum Weight Stable Matching (MWSM)** solver:
constructs the Birkhoff join-irreducible poset (`≤ m * n` elements), builds Picard's flow network
(`≤ m * n + 2` vertices), solves minimum `s`-`t` cut via
`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`, and returns the join of the optimal lower set. -/
def maxWeightStableMatching {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) : PartialMatching m n :=
  let J := joinIrredList I
  let out := edmondsKarpDense (picardNetwork I w)
  let selected : List (StableDual I) :=
    (List.finRange J.length).filterMap fun i =>
      if Fin.castAdd 2 i ∈ out.cut then some J[i.val] else none
  (OrderDual.ofDual (listSup selected)).1

/-- The matching returned by `maxWeightStableMatching` is always stable. -/
theorem isStable_maxWeightStableMatching {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) :
    I.IsStable (maxWeightStableMatching I w) := by
  unfold maxWeightStableMatching
  exact (OrderDual.ofDual (listSup (I := I) _)).2

private theorem toNat_sub_neg_toNat (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  omega

private theorem toNat_le_natAbs (z : ℤ) : z.toNat ≤ z.natAbs := by
  omega

private theorem int_ofNat_finset_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((∑ a ∈ s, f a : ℕ) : ℤ) = ∑ a ∈ s, (f a : ℤ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Exact cut-capacity formula for a downward-closed subset `A ⊆ Fin N` in `picardNetwork`. -/
private theorem picardNetwork_cutCapacity_eq {m n : ℕ} (I : IncompleteInstance m n)
    (w : Fin m → Fin n → ℤ) (A : Finset (Fin (joinIrredList I).length))
    (hdown : ∀ i j : Fin (joinIrredList I).length,
      (joinIrredList I)[j.val] < (joinIrredList I)[i.val] → i ∈ A → j ∈ A) :
    (picardNetwork I w).IsCut (insert (picardNetwork I w).s (A.image (Fin.castAdd 2))) ∧
    ((picardNetwork I w).cutCapacity
      (insert (picardNetwork I w).s (A.image (Fin.castAdd 2))) : ℤ) =
      (∑ i : Fin (joinIrredList I).length,
        ((marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ)) -
      ∑ i ∈ A, marginalWeight I w ((joinIrredList I)[i.val]) := by
  classical
  let net := picardNetwork I w
  let S : Finset (Fin ((joinIrredList I).length + 2)) := insert net.s (A.image (Fin.castAdd 2))
  have hsS : net.s ∈ S := Finset.mem_insert_self _ _
  have htS : net.t ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨(picardNetwork_s_ne_t I w).symm, fun i _ hEq => ?_⟩
    have hv := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, net, picardNetwork] at hv
    have := i.isLt
    omega
  have hcast_mem : ∀ i : Fin (joinIrredList I).length, Fin.castAdd 2 i ∈ S ↔ i ∈ A := by
    intro i
    simp only [S, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (heq | ⟨j, hjA, hji⟩)
      · have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, net, picardNetwork] at hv
        have := i.isLt
        omega
      · exact (Fin.ext (by simpa using congrArg Fin.val hji) : j = i) ▸ hjA
    · intro hiA
      exact Or.inr ⟨i, hiA, rfl⟩
  have hnot_s_img : net.s ∉ A.image (Fin.castAdd 2) := by
    rintro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    have hv := congrArg Fin.val hi
    simp only [Fin.val_castAdd, net, picardNetwork] at hv
    have := i.isLt
    omega
  refine ⟨⟨hsS, htS⟩, ?_⟩
  have hcap_s : ∑ v ∈ Finset.univ \ S, net.cap net.s v =
      ∑ i ∈ Finset.univ \ A, (marginalWeight I w ((joinIrredList I)[i.val])).toNat := by
    have hsplit : ∑ v ∈ Finset.univ \ S, net.cap net.s v =
        ∑ v ∈ (Finset.univ \ A).image (Fin.castAdd 2), net.cap net.s v := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmem =>
          (Finset.mem_sdiff.1 hi).2 ((hcast_mem i).1 hmem)⟩
      · intro v hv hnot
        by_cases hvn : v.val < (joinIrredList I).length
        · exfalso
          apply hnot
          refine Finset.mem_image.2 ⟨⟨v.val, hvn⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext rfl⟩
          intro hmem
          exact (Finset.mem_sdiff.1 hv).2 ((hcast_mem ⟨v.val, hvn⟩).2 hmem)
        · simp [net, picardNetwork, hvn]
    rw [hsplit, Finset.sum_image (fun i _ j _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [net, picardNetwork, i.isLt]
  have hcap_i (i : Fin (joinIrredList I).length) (hiA : i ∈ A) :
      ∑ v ∈ Finset.univ \ S, net.cap (Fin.castAdd 2 i) v =
        (-marginalWeight I w ((joinIrredList I)[i.val])).toNat := by
    have ht_mem : net.t ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, htS⟩
    rw [Finset.sum_eq_single net.t]
    · simp [net, picardNetwork, i.isLt]
    · intro v hv hvne
      by_cases hvn : v.val < (joinIrredList I).length
      · let j : Fin (joinIrredList I).length := ⟨v.val, hvn⟩
        have hjnot : j ∉ A := fun hjA =>
          (Finset.mem_sdiff.1 hv).2 ((hcast_mem j).2 hjA)
        have hnotlt : stableDualLtBool ((joinIrredList I)[v.val])
            ((joinIrredList I)[i.val]) = false := by
          rw [Bool.eq_false_iff]
          intro hltB
          exact hjnot (hdown i j ((stableDualLtBool_eq_true _ _).1 hltB) hiA)
        simp [net, picardNetwork, i.isLt, hvn, hnotlt]
      · have hvne1 : v.val ≠ (joinIrredList I).length + 1 := fun heq =>
          hvne (Fin.ext (by simpa [net, picardNetwork] using heq))
        simp [net, picardNetwork, i.isLt, hvn, hvne1]
    · intro habs; exact absurd ht_mem habs
  have hsum_nat : net.cutCapacity S =
      (∑ i ∈ Finset.univ \ A, (marginalWeight I w ((joinIrredList I)[i.val])).toNat) +
      (∑ i ∈ A, (-marginalWeight I w ((joinIrredList I)[i.val])).toNat) := by
    rw [Network.cutCapacity, Finset.sum_insert hnot_s_img, hcap_s,
      Finset.sum_image (fun i _ j _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))]
    congr 1
    exact Finset.sum_congr rfl fun i hi => hcap_i i hi
  change (net.cutCapacity S : ℤ) = _
  rw [hsum_nat, Int.natCast_add, int_ofNat_finset_sum, int_ofNat_finset_sum]
  have hpart :
      (∑ i : Fin (joinIrredList I).length,
        ((marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ)) =
      (∑ i ∈ Finset.univ \ A, ((marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ)) +
      (∑ i ∈ A, ((marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ)) := by
    rw [← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ A)]
  have hdiff :
      (∑ i ∈ A, ((marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ)) -
      (∑ i ∈ A, ((-marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ)) =
      ∑ i ∈ A, marginalWeight I w ((joinIrredList I)[i.val]) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => toNat_sub_neg_toNat _
  linarith

/-- **Main MWSM Optimality Theorem**: for any `IncompleteInstance m n` with duplicate-free
preference lists and any integer weights `w`, `maxWeightStableMatching I w` achieves the maximum
possible `matchingWeight w` over all stable matchings of `I`. -/
theorem matchingWeight_le_maxWeightStableMatching {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (hndR : ∀ r, (I.recvPref r).Nodup)
    (w : Fin m → Fin n → ℤ) {M : PartialMatching m n} (hM : I.IsStable M) :
    matchingWeight w M ≤ matchingWeight w (maxWeightStableMatching I w) := by
  classical
  let net := picardNetwork I w
  have hst := picardNetwork_s_ne_t I w
  have hek := edmondsKarpDense_correct (N := net) hst
  let out := edmondsKarpDense net
  have hmin : net.IsMinCut out.cut := hek.2.1
  let Astar : Finset (Fin (joinIrredList I).length) :=
    Finset.univ.filter fun i => Fin.castAdd 2 i ∈ out.cut
  -- Step 1: `out.cut` has capacity `< picardBigM I w`, bounded by the trivial cut `{net.s}`.
  have htriv := picardNetwork_cutCapacity_eq I w ∅ (fun _ _ _ h => by cases h)
  have hcut_lt : net.cutCapacity out.cut < picardBigM I w := by
    have hle : net.cutCapacity out.cut ≤
        net.cutCapacity (insert net.s ((∅ : Finset (Fin (joinIrredList I).length)).image
          (Fin.castAdd 2))) :=
      hmin.2 _ htriv.1
    have htriv_le : (net.cutCapacity (insert net.s
        ((∅ : Finset (Fin (joinIrredList I).length)).image (Fin.castAdd 2))) : ℤ) <
        (picardBigM I w : ℤ) := by
      rw [htriv.2]
      simp only [Finset.sum_empty, sub_zero, picardBigM]
      rw [Int.natCast_add, Nat.cast_one, int_ofNat_finset_sum]
      have hsum : ∑ i : Fin (joinIrredList I).length,
            ((marginalWeight I w ((joinIrredList I)[i.val])).toNat : ℤ) ≤
          ∑ i : Fin (joinIrredList I).length,
            ((marginalWeight I w ((joinIrredList I)[i.val])).natAbs : ℤ) :=
        Finset.sum_le_sum fun i _ => Int.ofNat_le.2 (toNat_le_natAbs _)
      linarith
    exact lt_of_le_of_lt hle (Int.ofNat_lt.1 htriv_le)
  -- Step 2: Therefore `Astar` is downward-closed!
  have hAstar_down : ∀ i j : Fin (joinIrredList I).length,
      (joinIrredList I)[j.val] < (joinIrredList I)[i.val] → i ∈ Astar → j ∈ Astar := by
    intro i j hlt hi
    by_contra hj
    have hi_cut : Fin.castAdd 2 i ∈ out.cut := (Finset.mem_filter.1 hi).2
    have hj_not : Fin.castAdd 2 j ∉ out.cut :=
      fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hsingle : net.cap (Fin.castAdd 2 i) (Fin.castAdd 2 j) ≤ net.cutCapacity out.cut := by
      rw [Network.cutCapacity]
      have h1 : net.cap (Fin.castAdd 2 i) (Fin.castAdd 2 j) ≤
          ∑ v ∈ Finset.univ \ out.cut, net.cap (Fin.castAdd 2 i) v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj_not⟩)
      have h2 : (∑ v ∈ Finset.univ \ out.cut, net.cap (Fin.castAdd 2 i) v) ≤
          ∑ u ∈ out.cut, ∑ v ∈ Finset.univ \ out.cut, net.cap u v :=
        Finset.single_le_sum (f := fun u => ∑ v ∈ Finset.univ \ out.cut, net.cap u v)
          (fun _ _ => Nat.zero_le _) hi_cut
      exact h1.trans h2
    have hltB : stableDualLtBool ((joinIrredList I)[j.val]) ((joinIrredList I)[i.val]) = true :=
      (stableDualLtBool_eq_true _ _).2 hlt
    have hcap_eq : net.cap (Fin.castAdd 2 i) (Fin.castAdd 2 j) = picardBigM I w := by
      simp [net, picardNetwork, i.isLt, j.isLt, hltB]
    omega
  -- Step 3: `out.cut = insert net.s (Astar.image (Fin.castAdd 2))`.
  have hout_eq : out.cut = insert net.s (Astar.image (Fin.castAdd 2)) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Astar, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hv
      by_cases hvn : v.val < (joinIrredList I).length
      · exact Or.inr ⟨⟨v.val, hvn⟩, hv, Fin.ext rfl⟩
      · have hvne : v ≠ net.t := fun heq => hmin.1.2 (heq ▸ hv)
        have hvne1 : v.val ≠ (joinIrredList I).length + 1 := fun heq =>
          hvne (Fin.ext (by simpa [net, picardNetwork] using heq))
        have hvN : v.val = (joinIrredList I).length := by have := v.isLt; omega
        exact Or.inl (Fin.ext (by simpa [net, picardNetwork] using hvN))
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hmin.1.1
      · exact hi
  -- Step 4: Represent `M` as downward-closed subset `AM`.
  let stM : I.Stable := ⟨M, hM⟩
  let xM : StableDual I := OrderDual.toDual stM
  let AM : Finset (Fin (joinIrredList I).length) :=
    Finset.univ.filter fun i => (joinIrredList I)[i.val] ≤ xM
  have hAM_down : ∀ i j : Fin (joinIrredList I).length,
      (joinIrredList I)[j.val] < (joinIrredList I)[i.val] → i ∈ AM → j ∈ AM := by
    intro i j hlt hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_of_lt hlt).trans (Finset.mem_filter.1 hi).2⟩
  -- Step 5: Compare cut capacities.
  have hcap_star := picardNetwork_cutCapacity_eq I w Astar hAstar_down
  have hcap_M := picardNetwork_cutCapacity_eq I w AM hAM_down
  have hmin_le : (net.cutCapacity (insert net.s (Astar.image (Fin.castAdd 2))) : ℤ) ≤
      (net.cutCapacity (insert net.s (AM.image (Fin.castAdd 2))) : ℤ) :=
    Int.ofNat_le.2 (hout_eq ▸ hmin.2 _ hcap_M.1)
  have hsum_le : ∑ i ∈ AM, marginalWeight I w ((joinIrredList I)[i.val]) ≤
      ∑ i ∈ Astar, marginalWeight I w ((joinIrredList I)[i.val]) := by
    rw [hcap_star.2, hcap_M.2] at hmin_le
    linarith
  -- Step 6: Convert index sums to lower-set sums and apply `matchingWeight_sup_lowerSet`.
  have hJ_nd : (joinIrredList I).Nodup := nodup_joinIrredList I
  have hget_inj : Function.Injective (fun i : Fin (joinIrredList I).length =>
      (joinIrredList I)[i.val]) :=
    fun i j hEq => Fin.ext ((List.Nodup.getElem_inj_iff hJ_nd).1 hEq)
  have himg_eq_M : AM.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]) =
      ((joinIrredList I).filter fun j => stableDualLeBool j xM).toFinset := by
    ext y
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, AM, Finset.mem_filter,
      Finset.mem_univ, true_and, stableDualLeBool_eq_true]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨List.getElem_mem i.isLt, hi⟩
    · rintro ⟨hyJ, hyx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hyJ
      exact ⟨⟨i, hi⟩, hyx, rfl⟩
  have hSstar_sub : ∀ y ∈ Astar.image (fun i : Fin (joinIrredList I).length =>
      (joinIrredList I)[i.val]), y ∈ joinIrredList I := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact List.getElem_mem i.isLt
  have hSstar_down : ∀ j₁ ∈ joinIrredList I,
      ∀ j₂ ∈ Astar.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]),
      j₁ ≤ j₂ → j₁ ∈ Astar.image (fun i : Fin (joinIrredList I).length =>
        (joinIrredList I)[i.val]) := by
    intro j₁ hj₁ j₂ hj₂ hle
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.1 hj₂
    obtain ⟨i₁, hi₁_lt, rfl⟩ := List.mem_iff_getElem.1 hj₁
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Finset.mem_image.2 ⟨i₂, hi₂, heq.symm⟩
    · exact Finset.mem_image.2 ⟨⟨i₁, hi₁_lt⟩, hAstar_down i₂ ⟨i₁, hi₁_lt⟩ hlt hi₂, rfl⟩
  have hselected_toFinset :
      ((List.finRange (joinIrredList I).length).filterMap fun i =>
        if Fin.castAdd 2 i ∈ out.cut then some (joinIrredList I)[i.val] else none).toFinset =
      Astar.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]) := by
    ext y
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and,
      Finset.mem_image, Astar, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hmem
      exact ⟨i, hmem, Option.some.inj hi⟩
    · rintro ⟨i, hmem, rfl⟩
      exact ⟨i, by simp [hmem]⟩
  have hM_weight : matchingWeight w M =
      matchingWeight w I.deferredAcceptance +
        ∑ j ∈ AM.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]),
          marginalWeight I w j := by
    have hsupM : (AM.image (fun i : Fin (joinIrredList I).length =>
        (joinIrredList I)[i.val])).sup id = xM := by
      rw [himg_eq_M, ← listSup_eq_finsetSup]
      exact eq_sup_joinIrred_le I hndP hndR xM
    have h := matchingWeight_sup_lowerSet I hndP hndR w
      (AM.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]))
      (fun j hj => by
        rw [himg_eq_M] at hj
        exact (List.mem_filter.1 (List.mem_toFinset.1 hj)).1)
      (fun j₁ hj₁ j₂ hj₂ hle => by
        rw [himg_eq_M] at hj₂ ⊢
        have hj₂x := (stableDualLeBool_eq_true j₂ xM).1
          (List.mem_filter.1 (List.mem_toFinset.1 hj₂)).2
        exact List.mem_toFinset.2
          (List.mem_filter.2 ⟨hj₁, (stableDualLeBool_eq_true j₁ xM).2 (hle.trans hj₂x)⟩))
    rw [hsupM] at h
    exact h
  have hStar_weight : matchingWeight w (maxWeightStableMatching I w) =
      matchingWeight w I.deferredAcceptance +
        ∑ j ∈ Astar.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]),
          marginalWeight I w j := by
    change matchingWeight w (OrderDual.ofDual (listSup _)).1 = _
    rw [listSup_eq_finsetSup, hselected_toFinset]
    exact matchingWeight_sup_lowerSet I hndP hndR w
      (Astar.image (fun i : Fin (joinIrredList I).length => (joinIrredList I)[i.val]))
      hSstar_sub hSstar_down
  rw [hM_weight, hStar_weight,
    Finset.sum_image (fun i _ j _ h => hget_inj h),
    Finset.sum_image (fun i _ j _ h => hget_inj h)]
  linarith

/-- Polynomial complexity bound for the Edmonds–Karp flow solve inside `maxWeightStableMatching`:
the Picard network has at most `m * n + 2` vertices and Edmonds–Karp performs at most
`(m * n + 2) ^ 3` shortest-path augmentations. -/
theorem maxWeightStableMatching_augmentations_le {m n : ℕ} (I : IncompleteInstance m n)
    (hndP : ∀ p, (I.propPref p).Nodup) (w : Fin m → Fin n → ℤ) :
    (edmondsKarpDense (picardNetwork I w)).augmentations ≤ (m * n + 2) ^ 3 := by
  have hek := edmondsKarpDense_correct (N := picardNetwork I w) (picardNetwork_s_ne_t I w)
  have hlen : (joinIrredList I).length ≤ m * n := length_joinIrredList_le I hndP
  have hpos : (picardNetwork I w).posArcs.card ≤
      ((joinIrredList I).length + 2) * ((joinIrredList I).length + 2) := by
    calc (picardNetwork I w).posArcs.card
        ≤ (Finset.univ : Finset (Fin ((joinIrredList I).length + 2) ×
            Fin ((joinIrredList I).length + 2))).card := Finset.card_le_univ _
      _ = ((joinIrredList I).length + 2) * ((joinIrredList I).length + 2) := by
          simp [Fintype.card_prod]
  calc (edmondsKarpDense (picardNetwork I w)).augmentations
      ≤ ((joinIrredList I).length + 2) * (picardNetwork I w).posArcs.card := hek.2.2.2.2.2
    _ ≤ ((joinIrredList I).length + 2) *
          (((joinIrredList I).length + 2) * ((joinIrredList I).length + 2)) :=
        Nat.mul_le_mul_left _ hpos
    _ ≤ (m * n + 2) * ((m * n + 2) * (m * n + 2)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    _ = (m * n + 2) ^ 3 := by ring

end Papers.arxiv_2207_02057

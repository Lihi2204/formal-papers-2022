module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Bongiovanni, Nikolas Geroliminis,
   Mor Kaspi, "A ride time-oriented scheduling algorithm for dial-a-ride problems",
   arXiv:2211.07347v2, https://arxiv.org/abs/2211.07347v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07347.ProcedureWitnesses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Heuristic Incompleteness Witness for the Recourse Procedure (Section 3 & Section 3.2)

Machine-checked concrete witness demonstrating that the full ride time-oriented scheduling
algorithm with recourse (`darpScheduleWithRecourse`, at its unmodified default restart budget
`maxRestarts = n`) is a heuristic rather than an exact feasibility procedure: on an `(LP2)`- and
`(LP1)`-feasible 9-node, 4-request dial-a-ride route, both `alg1Schedule` and
`darpScheduleWithRecourse` (with `maxRestarts = 4 = n`) prematurely declare infeasibility
(`fail? = some 8`), whereas permitting a fifth restart (`maxRestarts = 5`) recovers feasibility.

## Main declaration

All declarations live in `namespace Papers.«arxiv-2211.07347»`:

- `recourse_heuristic_incomplete_witness`: a 9-node (`Fin 9`), 4-request (`Fin 4`) route with
  positive unit arc travel times, interior pickup/dropoff pairs (`1 → 2`, `2 → 6`, `4 → 8`,
  `5 → 8`), positive request loads `![8, 4, 1, 2]`, and genuine onboard load `L = ![0, 0, 8, 4, 4,
  5, 7, 3, 3]`, where `wFeas = ![0, 0, 0, 4, 1, 1, 1, 4, 2]` is `(LP2)`/`(LP1)`-feasible, yet
  both `alg1Schedule` and default `darpScheduleWithRecourse` (`maxRestarts = 4`) return `some 8`,
  while `darpScheduleWithRecourse ... 5` succeeds (`none`).

## Source correspondence

Corresponds to Section 3 (`\label{route_eval}`, lines 242–243, claiming at most `n` restarts) and
Section 3.2 (`\label{recourse_heur}`, line 325, noting that Algorithm `\ref{alg:algorithm_rec}` is
a heuristic) of `template.tex` (arXiv:2211.07347): resetting
downstream waits via `zeroAfter j_l` at an outer tight pickup clears and re-exposes inner tight
pickups, causing `5 > 4 = n` restarts on a feasible 4-request route.
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Kernel-reducible integer mirror for concrete recourse traces -/

section IntegerMirror

private def castVecZ {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i ↦ (v i : ℝ)

private def setAtZ {k : ℕ} (w : Fin k → ℤ) (j : Fin k) (v : ℤ) : Fin k → ℤ :=
  fun x ↦ if x == j then v else w x

private lemma update_castVecZ {k : ℕ} (w : Fin k → ℤ) (j : Fin k) (v : ℤ) :
    Function.update (castVecZ w) j (v : ℝ) = castVecZ (setAtZ w j v) := by
  ext x; by_cases h : x = j <;> simp [h, castVecZ, setAtZ]

private def finList : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => (0 : Fin (n + 1)) :: (finList n).map Fin.succ

private lemma mem_finList {n : ℕ} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact x.elim0
  | succ k ih =>
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self
    | succ y => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih y))

private lemma pairwise_lt_finList : ∀ n : ℕ, (finList n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    dsimp only [finList]
    refine List.Pairwise.cons ?_ ?_
    · intro a ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      exact Fin.succ_pos y
    · rw [List.pairwise_map]
      exact (pairwise_lt_finList n).imp fun h ↦ Fin.succ_lt_succ_iff.mpr h

private lemma pairwise_le_finList (n : ℕ) : (finList n).Pairwise (· ≤ ·) :=
  (pairwise_lt_finList n).imp fun h ↦ le_of_lt h

private lemma nodup_finList (n : ℕ) : (finList n).Nodup :=
  (pairwise_lt_finList n).imp fun h ↦ ne_of_lt h

private def finsetOfBool {k : ℕ} (p : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun x ↦ p x = true

private lemma finsetOfBool_false {k : ℕ} : finsetOfBool (fun _ : Fin k ↦ false) = ∅ := by
  ext x; simp [finsetOfBool]

private lemma finsetOfBool_insert {k : ℕ} (i : Fin k) (p : Fin k → Bool) :
    insert i (finsetOfBool p) = finsetOfBool (fun x ↦ (x == i) || p x) := by
  ext x; simp [finsetOfBool]

private lemma finsetOfBool_erase {k : ℕ} (j : Fin k) (p : Fin k → Bool) :
    (finsetOfBool p).erase j = finsetOfBool (fun x ↦ (x != j) && p x) := by
  ext x; simp [finsetOfBool, bne_iff_ne]

private lemma nonempty_finsetOfBool_iff {k : ℕ} (p : Fin k → Bool) :
    (finsetOfBool p).Nonempty ↔ (finList k).any p = true := by
  simp only [Finset.Nonempty, finsetOfBool, Finset.mem_filter, Finset.mem_univ, true_and,
    List.any_eq_true]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, mem_finList x, hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

private def listMinMap {α : Type*} (f : α → ℤ) : List α → Option ℤ
  | [] => none
  | a :: rest =>
    match listMinMap f rest with
    | none => some (f a)
    | some v => some (min (f a) v)

private lemma listMinMap_spec {α : Type*} (f : α → ℤ) :
    ∀ {l : List α}, l ≠ [] →
      ∃ v : ℤ, listMinMap f l = some v ∧ (∃ a ∈ l, f a = v) ∧ ∀ a ∈ l, v ≤ f a
  | [], hne => absurd rfl hne
  | [a], _ => ⟨f a, rfl, ⟨a, List.mem_singleton.mpr rfl, rfl⟩,
      fun x hx ↦ by rw [List.mem_singleton.mp hx]⟩
  | a :: b :: rest, _ => by
    obtain ⟨v, hv, ⟨c, hc, hfc⟩, hle⟩ := listMinMap_spec f (List.cons_ne_nil b rest)
    have heq : listMinMap f (a :: b :: rest) = some (min (f a) v) := by
      change (match listMinMap f (b :: rest) with
        | none => some (f a)
        | some v => some (min (f a) v)) = some (min (f a) v)
      rw [hv]
    refine ⟨min (f a) v, heq, ?_, ?_⟩
    · by_cases h : f a ≤ v
      · exact ⟨a, List.mem_cons_self, (min_eq_left h).symm⟩
      · exact ⟨c, List.mem_cons_of_mem a hc, by rw [min_eq_right (le_of_not_ge h), hfc]⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hle x hx')

private lemma inf'_eq_of_listMinMap {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {l : List α} (hmem : ∀ x, x ∈ l ↔ x ∈ s) (f : α → ℤ) {v : ℤ}
    (hv : listMinMap f l = some v) :
    s.inf' hs (fun x ↦ (f x : ℝ)) = (v : ℝ) := by
  have hl_ne : l ≠ [] := by
    obtain ⟨x, hx⟩ := hs
    intro hnil; rw [← hmem, hnil] at hx; exact List.not_mem_nil hx
  obtain ⟨v', hv', ⟨a, ha, hfa⟩, hle⟩ := listMinMap_spec f hl_ne
  have heq : v = v' := Option.some.inj (hv.symm.trans hv')
  subst heq
  refine le_antisymm ?_ ?_
  · rw [← hfa]
    exact Finset.inf'_le (fun x ↦ (f x : ℝ)) ((hmem a).mp ha)
  · refine (Finset.le_inf'_iff hs _).mpr fun x hx ↦ ?_
    exact Int.cast_le.mpr (hle x ((hmem x).mpr hx))

private def sumPrefixZ {m : ℕ} (w : Fin (m + 1) → ℤ) : (k : ℕ) → k < m + 1 → ℤ
  | 0, hk => w ⟨0, hk⟩
  | k + 1, hk => sumPrefixZ w k (Nat.lt_of_succ_lt hk) + w ⟨k + 1, hk⟩

private def cumWaitZ {m : ℕ} (w : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : ℤ :=
  sumPrefixZ w i.1 i.2

private lemma cumWait_castVecZ {m : ℕ} (w : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    Scheduling.cumWait (castVecZ w) i = (cumWaitZ w i : ℝ) := by
  induction i using Fin.induction with
  | zero => rw [Scheduling.cumWait_zero]; rfl
  | succ k ih =>
    rw [Scheduling.cumWait_succ, ih]
    dsimp only [cumWaitZ, Fin.val_succ, Fin.val_castSucc, sumPrefixZ, castVecZ]
    rw [Int.cast_add]; rfl

private def rideTimeSlackZ {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (r : Fin n) : ℤ :=
  cap r - (cumWaitZ w (dropoff r) - cumWaitZ w (pickup r))

private lemma rideTimeSlack_castVecZ {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap : Fin n → ℤ) (w : Fin (m + 1) → ℤ) (r : Fin n) :
    rideTimeSlack pickup dropoff (castVecZ cap) (castVecZ w) r =
      (rideTimeSlackZ pickup dropoff cap w r : ℝ) := by
  rw [rideTimeSlack_apply, cumWait_castVecZ, cumWait_castVecZ, rideTimeSlackZ]
  push_cast [castVecZ]; rfl

private def nodeTimeWindowCapZ {m : ℕ} (Θ w : Fin (m + 1) → ℤ) (i j : Fin (m + 1)) : ℤ :=
  match listMinMap (fun r ↦ Θ r - cumWaitZ w r)
      ((finList (m + 1)).filter fun r ↦ decide (j ≤ r) && decide (r ≤ i)) with
  | some v => v
  | none => 0

private lemma nodeTimeWindowCap_castVecZ {m : ℕ} (Θ w : Fin (m + 1) → ℤ) (i j : Fin (m + 1)) :
    nodeTimeWindowCap (castVecZ Θ) (castVecZ w) i j = (nodeTimeWindowCapZ Θ w i j : ℝ) := by
  rw [nodeTimeWindowCap_def]
  set l := (finList (m + 1)).filter fun r ↦ decide (j ≤ r) && decide (r ≤ i)
  by_cases h : j ≤ i
  · simp only [h, ↓reduceDIte]
    have hmem : ∀ r, r ∈ l ↔ r ∈ Finset.Icc j i := fun r ↦ by
      simp [l, mem_finList]
    have hne_l : l ≠ [] := by
      intro hnil
      have h1 : j ∈ l := (hmem j).mpr (Finset.left_mem_Icc.mpr h)
      rw [hnil] at h1; exact List.not_mem_nil h1
    obtain ⟨v, hv, _, _⟩ := listMinMap_spec (fun r ↦ Θ r - cumWaitZ w r) hne_l
    have hcapZ : nodeTimeWindowCapZ Θ w i j = v := by simp [nodeTimeWindowCapZ, l, hv]
    have hfn : (fun r ↦ castVecZ Θ r - Scheduling.cumWait (castVecZ w) r) =
        fun r ↦ ((Θ r - cumWaitZ w r : ℤ) : ℝ) := by
      ext r; rw [cumWait_castVecZ]; push_cast [castVecZ]; rfl
    rw [hcapZ, hfn]
    exact inf'_eq_of_listMinMap (Finset.nonempty_Icc.mpr h) hmem _ hv
  · simp only [h, ↓reduceDIte]
    have hnil : l = [] := by
      rw [List.filter_eq_nil_iff]
      intro r _
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro hjr hri; exact h (le_trans hjr hri)
    simp [nodeTimeWindowCapZ, l, hnil, listMinMap]

private def nodeStepCapZ {m n : ℕ} (Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (i j : Fin (m + 1)) : ℤ :=
  let base := min (Δ i - cumWaitZ w i) (nodeTimeWindowCapZ Θ w i j)
  let actL := (finList n).filter fun r ↦ decide (pickup r < j) && decide (j ≤ dropoff r)
  match listMinMap (rideTimeSlackZ pickup dropoff cap w) actL with
  | some v => min base v
  | none => base

private lemma nodeStepCap_castVecZ {m n : ℕ} (Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (i j : Fin (m + 1)) :
    nodeStepCap (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap) (castVecZ w) i j =
      (nodeStepCapZ Δ Θ pickup dropoff cap w i j : ℝ) := by
  rw [nodeStepCap_def]
  dsimp only
  have hbase : min (castVecZ Δ i - Scheduling.cumWait (castVecZ w) i)
        (nodeTimeWindowCap (castVecZ Θ) (castVecZ w) i j) =
      ((min (Δ i - cumWaitZ w i) (nodeTimeWindowCapZ Θ w i j) : ℤ) : ℝ) := by
    rw [cumWait_castVecZ, nodeTimeWindowCap_castVecZ, Int.cast_min, Int.cast_sub]; rfl
  set actL := (finList n).filter fun r ↦ decide (pickup r < j) && decide (j ≤ dropoff r)
  have hmem : ∀ r, r ∈ actL ↔ r ∈ activeRequestsAt pickup dropoff j := fun r ↦ by
    simp [actL, mem_finList, mem_activeRequestsAt_iff]
  split_ifs with hA
  · have hne_l : actL ≠ [] := by
      obtain ⟨r, hr⟩ := hA
      intro hnil; rw [← hmem, hnil] at hr; exact List.not_mem_nil hr
    obtain ⟨v, hv, _, _⟩ := listMinMap_spec (rideTimeSlackZ pickup dropoff cap w) hne_l
    have hZ : nodeStepCapZ Δ Θ pickup dropoff cap w i j =
        min (min (Δ i - cumWaitZ w i) (nodeTimeWindowCapZ Θ w i j)) v := by
      simp [nodeStepCapZ, actL, hv]
    have hfn : rideTimeSlack pickup dropoff (castVecZ cap) (castVecZ w) =
        fun r ↦ (rideTimeSlackZ pickup dropoff cap w r : ℝ) := by
      ext r; exact rideTimeSlack_castVecZ pickup dropoff cap w r
    rw [hZ, hbase, hfn, inf'_eq_of_listMinMap hA hmem _ hv, ← Int.cast_min]
  · have hnil : actL = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro r hr
      exact hA ⟨r, (hmem r).mp hr⟩
    have hZ : nodeStepCapZ Δ Θ pickup dropoff cap w i j =
        min (Δ i - cumWaitZ w i) (nodeTimeWindowCapZ Θ w i j) := by
      simp [nodeStepCapZ, actL, hnil, listMinMap]
    rw [hZ, hbase]

private def alg1PickNodeZ {m : ℕ} (L : Fin (m + 1) → ℤ) (ΩB : Fin (m + 1) → Bool) : Fin (m + 1) :=
  let mins := (finList (m + 1)).filter fun k ↦
    ΩB k && (finList (m + 1)).all fun j ↦ !ΩB j || decide (L k ≤ L j)
  match mins with
  | a :: _ => a
  | [] => 0

private lemma alg1PickNode_castVecZ {m : ℕ} (L : Fin (m + 1) → ℤ) (ΩB : Fin (m + 1) → Bool)
    (hΩ : (finsetOfBool ΩB).Nonempty) :
    alg1PickNode (castVecZ L) hΩ = alg1PickNodeZ L ΩB := by
  set minsL := (finList (m + 1)).filter fun k ↦
    ΩB k && (finList (m + 1)).all fun j ↦ !ΩB j || decide (L k ≤ L j)
  have hmem_mins : ∀ k, k ∈ minsL ↔
      ΩB k = true ∧ ∀ j, ΩB j = true → L k ≤ L j := fun k ↦ by
    simp only [minsL, List.mem_filter, mem_finList, true_and, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨fun ⟨hk, hall⟩ ↦ ⟨hk, fun j hj ↦ ?_⟩, fun ⟨hk, hall⟩ ↦ ⟨hk, fun j _ ↦ ?_⟩⟩
    · rcases hall j trivial with hfalse | hle
      · rw [hj] at hfalse; cases hfalse
      · exact hle
    · by_cases hj : ΩB j = true
      · exact Or.inr (hall j hj)
      · exact Or.inl (Bool.eq_false_iff.mpr hj)
  have hp : alg1PickNode (castVecZ L) hΩ ∈ minsL := by
    rw [hmem_mins]
    have hm := alg1PickNode_mem (castVecZ L) hΩ
    simp only [finsetOfBool, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨hm, fun j hj ↦ ?_⟩
    have hj' : j ∈ finsetOfBool ΩB := by simp [finsetOfBool, hj]
    exact Int.cast_le.mp (alg1PickNode_min (castVecZ L) hΩ hj')
  have hpw : minsL.Pairwise (· ≤ ·) := (pairwise_le_finList (m + 1)).filter _
  cases hcons : minsL with
  | nil => rw [hcons] at hp; cases hp
  | cons a rest =>
    have hZ : alg1PickNodeZ L ΩB = a := by simp [alg1PickNodeZ, minsL, hcons]
    rw [hZ]
    have ha_mem : a ∈ minsL := by rw [hcons]; exact List.mem_cons_self
    obtain ⟨haΩ, hamin⟩ := (hmem_mins a).mp ha_mem
    have ha_fs : a ∈ finsetOfBool ΩB := by simp [finsetOfBool, haΩ]
    have hle1 : alg1PickNode (castVecZ L) hΩ ≤ a :=
      alg1PickNode_le_of_min (castVecZ L) hΩ ha_fs fun x hx ↦ by
        simp only [finsetOfBool, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Int.cast_le.mpr (hamin x hx)
    have hle2 : a ≤ alg1PickNode (castVecZ L) hΩ := by
      rw [hcons] at hp hpw
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw).1 _ hrest
    exact le_antisymm hle1 hle2

private def alg1InnerLoopZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (i : Fin (m + 1)) :
    ℕ → (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × ℕ →
      (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × ℕ
  | 0, state => state
  | fuel + 1, (w, ΩB, steps) =>
      if cumWaitZ w i < Δ i && (finList (m + 1)).any ΩB then
        let j := alg1PickNodeZ L ΩB
        let δ := max 0 (nodeStepCapZ Δ Θ pickup dropoff cap w i j)
        let w' := setAtZ w j (w j + δ)
        if cumWaitZ w' i < Δ i then
          alg1InnerLoopZ L Δ Θ pickup dropoff cap i fuel
            (w', (fun x ↦ (x != j) && ΩB x), steps + 1)
        else
          (w', ΩB, steps + 1)
      else
        (w, ΩB, steps)

private lemma alg1InnerLoop_castVecZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (i : Fin (m + 1)) :
    ∀ (fuel : ℕ) (w : Fin (m + 1) → ℤ) (ΩB : Fin (m + 1) → Bool) (steps : ℕ),
      let rZ := alg1InnerLoopZ L Δ Θ pickup dropoff cap i fuel (w, ΩB, steps)
      alg1InnerLoop (castVecZ L) (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap) i fuel
          (castVecZ w, finsetOfBool ΩB, steps) =
        (castVecZ rZ.1, finsetOfBool rZ.2.1, rZ.2.2) := by
  intro fuel
  induction fuel with
  | zero => intro w ΩB steps; rfl
  | succ fuel ih =>
    intro w ΩB steps
    rw [alg1InnerLoop_succ]
    dsimp only [alg1InnerLoopZ]
    have hlt_iff : Scheduling.cumWait (castVecZ w) i < castVecZ Δ i ↔ cumWaitZ w i < Δ i := by
      rw [cumWait_castVecZ]; exact Int.cast_lt
    by_cases hcond : cumWaitZ w i < Δ i ∧ (finsetOfBool ΩB).Nonempty
    · have hany : (finList (m + 1)).any ΩB = true := (nonempty_finsetOfBool_iff ΩB).mp hcond.2
      have hcondB : (decide (cumWaitZ w i < Δ i) && (finList (m + 1)).any ΩB) = true := by
        simp [hcond.1, hany]
      have hcondR : Scheduling.cumWait (castVecZ w) i < castVecZ Δ i ∧
          (finsetOfBool ΩB).Nonempty := ⟨hlt_iff.mpr hcond.1, hcond.2⟩
      simp only [hcondR, and_self, ↓reduceDIte, hcondB, ↓reduceIte]
      rw [alg1PickNode_castVecZ L ΩB hcond.2, nodeStepCap_castVecZ]
      set j := alg1PickNodeZ L ΩB
      set δ := max (0 : ℤ) (nodeStepCapZ Δ Θ pickup dropoff cap w i j)
      have hδ : max (0 : ℝ) (nodeStepCapZ Δ Θ pickup dropoff cap w i j : ℝ) = (δ : ℝ) := by
        dsimp only [δ]; rw [Int.cast_max, Int.cast_zero]
      have hw' : Function.update (castVecZ w) j (castVecZ w j + (δ : ℝ)) =
          castVecZ (setAtZ w j (w j + δ)) := by
        rw [show castVecZ w j + (δ : ℝ) = ((w j + δ : ℤ) : ℝ) by push_cast [castVecZ]; rfl]
        exact update_castVecZ w j (w j + δ)
      rw [hδ, hw', finsetOfBool_erase]
      set w' := setAtZ w j (w j + δ)
      have hlt2 : Scheduling.cumWait (castVecZ w') i < castVecZ Δ i ↔ cumWaitZ w' i < Δ i := by
        rw [cumWait_castVecZ]; exact Int.cast_lt
      by_cases h2 : cumWaitZ w' i < Δ i
      · simp only [h2, hlt2.mpr h2, ↓reduceIte]
        exact ih w' (fun x ↦ (x != j) && ΩB x) (steps + 1)
      · simp only [h2, show ¬ (Scheduling.cumWait (castVecZ w') i < castVecZ Δ i) from
          fun h ↦ h2 (hlt2.mp h), ↓reduceIte]
    · have hcondB : (decide (cumWaitZ w i < Δ i) && (finList (m + 1)).any ΩB) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, ← nonempty_finsetOfBool_iff] at h
        exact hcond h
      have hcondR : ¬ (Scheduling.cumWait (castVecZ w) i < castVecZ Δ i ∧
          (finsetOfBool ΩB).Nonempty) := fun h ↦ hcond ⟨hlt_iff.mp h.1, h.2⟩
      simp only [hcondR, ↓reduceDIte, hcondB, Bool.false_eq_true, ↓reduceIte]

private def alg1StageStepZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (i : Fin (m + 1))
    (state : (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × Option (Fin (m + 1)) × ℕ) :
    (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × Option (Fin (m + 1)) × ℕ :=
  match state.2.2.1 with
  | some _ => state
  | none =>
    let res := alg1InnerLoopZ L Δ Θ pickup dropoff cap i (m + 1)
      (state.1, (fun x ↦ (x == i) || state.2.1 x), state.2.2.2)
    if cumWaitZ res.1 i < Δ i then
      (res.1, res.2.1, some i, res.2.2)
    else
      (res.1, res.2.1, none, res.2.2)

private lemma alg1StageStep_castVecZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (i : Fin (m + 1))
    (w : Fin (m + 1) → ℤ) (ΩB : Fin (m + 1) → Bool) (fail? : Option (Fin (m + 1))) (steps : ℕ) :
    let sZ := alg1StageStepZ L Δ Θ pickup dropoff cap i (w, ΩB, fail?, steps)
    alg1StageStep (castVecZ L) (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap) i
        (castVecZ w, finsetOfBool ΩB, fail?, steps) =
      (castVecZ sZ.1, finsetOfBool sZ.2.1, sZ.2.2.1, sZ.2.2.2) := by
  cases fail? with
  | some idx => rfl
  | none =>
    rw [alg1StageStep_of_none, finsetOfBool_insert, alg1InnerLoop_castVecZ]
    dsimp only [alg1StageStepZ]
    set rZ := alg1InnerLoopZ L Δ Θ pickup dropoff cap i (m + 1)
      (w, (fun x ↦ (x == i) || ΩB x), steps)
    have hlt : Scheduling.cumWait (castVecZ rZ.1) i < castVecZ Δ i ↔ cumWaitZ rZ.1 i < Δ i := by
      rw [cumWait_castVecZ]; exact Int.cast_lt
    by_cases h : cumWaitZ rZ.1 i < Δ i
    · simp only [h, hlt.mpr h, ↓reduceIte]
    · simp only [h, show ¬ (Scheduling.cumWait (castVecZ rZ.1) i < castVecZ Δ i) from
        fun hr ↦ h (hlt.mp hr), ↓reduceIte]

private def alg1RunUpToZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × Option (Fin (m + 1)) × ℕ) :
    (k : ℕ) → k < m + 1 →
      (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × Option (Fin (m + 1)) × ℕ
  | 0, hk =>
      let idx : Fin (m + 1) := ⟨0, hk⟩
      if startNode ≤ idx then alg1StageStepZ L Δ Θ pickup dropoff cap idx init else init
  | k + 1, hk =>
      let prev := alg1RunUpToZ L Δ Θ pickup dropoff cap startNode init k (Nat.lt_of_succ_lt hk)
      let idx : Fin (m + 1) := ⟨k + 1, hk⟩
      if startNode ≤ idx then alg1StageStepZ L Δ Θ pickup dropoff cap idx prev else prev

private def alg1RunFromZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × Option (Fin (m + 1)) × ℕ) :
    (Fin (m + 1) → ℤ) × (Fin (m + 1) → Bool) × Option (Fin (m + 1)) × ℕ :=
  alg1RunUpToZ L Δ Θ pickup dropoff cap startNode init m (Nat.lt_succ_self m)

private lemma alg1RunFrom_castVecZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) (startNode : Fin (m + 1))
    (w : Fin (m + 1) → ℤ) (ΩB : Fin (m + 1) → Bool) (fail? : Option (Fin (m + 1))) (steps : ℕ) :
    let rZ := alg1RunFromZ L Δ Θ pickup dropoff cap startNode (w, ΩB, fail?, steps)
    alg1RunFrom (castVecZ L) (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap) startNode
        (castVecZ w, finsetOfBool ΩB, fail?, steps) =
      (castVecZ rZ.1, finsetOfBool rZ.2.1, rZ.2.2.1, rZ.2.2.2) := by
  have hstate : ∀ k : Fin (m + 1),
      let rZ := alg1RunUpToZ L Δ Θ pickup dropoff cap startNode (w, ΩB, fail?, steps) k.1 k.2
      alg1RunFromState (castVecZ L) (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap)
          startNode (castVecZ w, finsetOfBool ΩB, fail?, steps) k =
        (castVecZ rZ.1, finsetOfBool rZ.2.1, rZ.2.2.1, rZ.2.2.2) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      dsimp only [Fin.val_zero, alg1RunUpToZ]
      rw [alg1RunFromState_zero]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0]
      split_ifs
      · exact alg1StageStep_castVecZ L Δ Θ pickup dropoff cap 0 w ΩB fail? steps
      · rfl
    | succ j ih =>
      dsimp only [Fin.val_castSucc] at ih
      dsimp only [Fin.val_succ, alg1RunUpToZ]
      rw [alg1RunFromState_succ]
      have hs : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (m + 1)) = j.succ := rfl
      rw [hs]
      split_ifs
      · rw [ih]
        set p := alg1RunUpToZ L Δ Θ pickup dropoff cap startNode (w, ΩB, fail?, steps)
          j.1 j.castSucc.2
        exact alg1StageStep_castVecZ L Δ Θ pickup dropoff cap j.succ p.1 p.2.1 p.2.2.1 p.2.2.2
      · exact ih
  exact hstate (Fin.last m)

private def tightRidePickupsListZ {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap : Fin n → ℤ) (w : Fin (m + 1) → ℤ) (failIdx : Fin (m + 1)) : List (Fin (m + 1)) :=
  (finList (m + 1)).filter fun j ↦
    decide (j < failIdx) &&
      (finList n).any fun r ↦ (pickup r == j) && decide (rideTimeSlackZ pickup dropoff cap w r ≤ 0)

private lemma sort_tightRidePickups_castVecZ {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap : Fin n → ℤ) (w : Fin (m + 1) → ℤ) (failIdx : Fin (m + 1)) :
    (tightRidePickups pickup dropoff (castVecZ cap) (castVecZ w) failIdx).sort (· ≤ ·) =
      tightRidePickupsListZ pickup dropoff cap w failIdx := by
  set s := tightRidePickups pickup dropoff (castVecZ cap) (castVecZ w) failIdx
  set l := tightRidePickupsListZ pickup dropoff cap w failIdx
  have hmem : ∀ j, j ∈ l ↔ j ∈ s := fun j ↦ by
    simp only [l, tightRidePickupsListZ, List.mem_filter, mem_finList, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true, beq_iff_eq, s, mem_tightRidePickups_iff,
      rideTimeSlack_castVecZ]
    have hcast : ∀ r : Fin n,
        ((rideTimeSlackZ pickup dropoff cap w r : ℝ) ≤ 0) ↔
          rideTimeSlackZ pickup dropoff cap w r ≤ 0 := fun r ↦ by
      simp
    simp only [hcast]
  have hl_tf : l.toFinset = s := by
    ext j; simp [hmem]
  rw [← hl_tf]
  exact (List.toFinset_sort (· ≤ ·) ((nodup_finList (m + 1)).filter _)).mpr
    ((pairwise_le_finList (m + 1)).filter _)

private def zeroAfterZ {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  fun k ↦ if k ≤ j then w k else 0

private lemma zeroAfter_castVecZ {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℤ) :
    zeroAfter j (castVecZ w) = castVecZ (zeroAfterZ j w) := by
  ext k; rw [zeroAfter_def]; simp only [zeroAfterZ, castVecZ]; split_ifs <;> simp

private def recourseTryCandidatesZ {m n : ℕ} (Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (failIdx : Fin (m + 1)) :
    List (Fin (m + 1)) → Option (Fin (m + 1) × (Fin (m + 1) → ℤ))
  | [] => none
  | j :: rest =>
    if hlt : j < failIdx then
      let wTilde := zeroAfterZ j w
      let δ := nodeStepCapZ Δ Θ pickup dropoff cap wTilde failIdx j
      if 0 < δ then
        let nextStart : Fin (m + 1) := ⟨j.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ hlt) failIdx.2⟩
        some (nextStart, setAtZ wTilde j (wTilde j + δ))
      else
        recourseTryCandidatesZ Δ Θ pickup dropoff cap w failIdx rest
    else
      recourseTryCandidatesZ Δ Θ pickup dropoff cap w failIdx rest

private lemma recourseTryCandidates_castVecZ {m n : ℕ} (Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (failIdx : Fin (m + 1)) :
    ∀ cands : List (Fin (m + 1)),
      recourseTryCandidates (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap) (castVecZ w)
          failIdx cands =
        (recourseTryCandidatesZ Δ Θ pickup dropoff cap w failIdx cands).map
          (fun p ↦ (p.1, castVecZ p.2)) := by
  intro cands
  induction cands with
  | nil => rfl
  | cons j rest ih =>
    rw [recourseTryCandidates_cons]
    dsimp only [recourseTryCandidatesZ]
    by_cases hlt : j < failIdx
    · simp only [hlt, ↓reduceDIte, zeroAfter_castVecZ, nodeStepCap_castVecZ]
      set wT := zeroAfterZ j w
      set δ := nodeStepCapZ Δ Θ pickup dropoff cap wT failIdx j
      have hpos : (0 : ℝ) < (δ : ℝ) ↔ 0 < δ := by simp
      by_cases hδ : 0 < δ
      · simp only [hδ, hpos.mpr hδ, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          true_and]
        rw [show castVecZ wT j + (δ : ℝ) = ((wT j + δ : ℤ) : ℝ) by push_cast [castVecZ]; rfl]
        exact update_castVecZ wT j (wT j + δ)
      · simp only [hδ, show ¬ ((0 : ℝ) < (δ : ℝ)) from fun h ↦ hδ (hpos.mp h), ↓reduceIte]
        exact ih
    · simp only [hlt, ↓reduceDIte]
      exact ih

private def recourseStepZ {m n : ℕ} (Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (failIdx : Fin (m + 1)) :
    Option (Fin (m + 1) × (Fin (m + 1) → ℤ)) :=
  recourseTryCandidatesZ Δ Θ pickup dropoff cap w failIdx
    (tightRidePickupsListZ pickup dropoff cap w failIdx)

private lemma recourseStep_castVecZ {m n : ℕ} (Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ)
    (w : Fin (m + 1) → ℤ) (failIdx : Fin (m + 1)) :
    recourseStep (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap) (castVecZ w) failIdx =
      (recourseStepZ Δ Θ pickup dropoff cap w failIdx).map (fun p ↦ (p.1, castVecZ p.2)) := by
  rw [recourseStep_def, sort_tightRidePickups_castVecZ, recourseTryCandidates_castVecZ,
    recourseStepZ]

private def darpScheduleLoopZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) :
    ℕ → Fin (m + 1) → (Fin (m + 1) → ℤ) → ℕ →
      (Fin (m + 1) → ℤ) × Option (Fin (m + 1)) × ℕ
  | 0, startNode, w₀, steps₀ =>
    let res := alg1RunFromZ L Δ Θ pickup dropoff cap startNode
      (w₀, (fun _ ↦ false), none, steps₀)
    (res.1, res.2.2.1, res.2.2.2)
  | fuel + 1, startNode, w₀, steps₀ =>
    let res := alg1RunFromZ L Δ Θ pickup dropoff cap startNode
      (w₀, (fun _ ↦ false), none, steps₀)
    match res.2.2.1 with
    | none => (res.1, none, res.2.2.2)
    | some failIdx =>
      match recourseStepZ Δ Θ pickup dropoff cap res.1 failIdx with
      | none => (res.1, some failIdx, res.2.2.2)
      | some (nextStart, w') =>
        darpScheduleLoopZ L Δ Θ pickup dropoff cap fuel nextStart w' res.2.2.2

private lemma darpScheduleLoop_castVecZ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℤ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℤ) :
    ∀ (fuel : ℕ) (startNode : Fin (m + 1)) (w₀ : Fin (m + 1) → ℤ) (steps₀ : ℕ),
      let rZ := darpScheduleLoopZ L Δ Θ pickup dropoff cap fuel startNode w₀ steps₀
      darpScheduleLoop (castVecZ L) (castVecZ Δ) (castVecZ Θ) pickup dropoff (castVecZ cap)
          fuel startNode (castVecZ w₀) steps₀ = (castVecZ rZ.1, rZ.2.1, rZ.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro startNode w₀ steps₀
    rw [darpScheduleLoop_zero, ← finsetOfBool_false, alg1RunFrom_castVecZ]; rfl
  | succ fuel ih =>
    intro startNode w₀ steps₀
    rw [darpScheduleLoop_succ, ← finsetOfBool_false, alg1RunFrom_castVecZ]
    dsimp only [darpScheduleLoopZ]
    set rZ := alg1RunFromZ L Δ Θ pickup dropoff cap startNode (w₀, (fun _ ↦ false), none, steps₀)
    cases hfail : rZ.2.2.1 with
    | none => rfl
    | some failIdx =>
      dsimp only
      rw [recourseStep_castVecZ]
      cases hrec : recourseStepZ Δ Θ pickup dropoff cap rZ.1 failIdx with
      | none => rfl
      | some p =>
        dsimp only
        exact ih p.1 p.2 rZ.2.2.2

end IntegerMirror

/-! ### Main default-budget incompleteness theorem -/

private def witLZ : Fin 9 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 8 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 7 | 7 => 3 | 8 => 3

private def witΔZ : Fin 9 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 4 | 5 => 4 | 6 => 4 | 7 => 4 | 8 => 13

private def witΘZ : Fin 9 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 8 | 6 => 8 | 7 => 11 | 8 => 13

private def witPickup : Fin 4 → Fin 9
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 5

private def witDropoff : Fin 4 → Fin 9
  | 0 => 2 | 1 => 6 | 2 => 8 | 3 => 8

private def witCapZ : Fin 4 → ℤ
  | 0 => 1 | 1 => 7 | 2 => 8 | 3 => 7

private def witFeasZ : Fin 9 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 4 | 8 => 2

/-- Concrete 9-node (`Fin 9`), 4-request (`Fin 4`) dial-a-ride route with positive unit travel
times, interior pickup and dropoff nodes (`r0: 1 → 2` load 8 cap 1, `r1: 2 → 6` load 4 cap 7,
`r2: 4 → 8` load 1 cap 8, `r3: 5 → 8` load 2 cap 7), and genuine onboard load
`L = onboardLoad pickup dropoff reqLoad = ![0, 0, 8, 4, 4, 5, 7, 3, 3]`:
- `wFeas = ![0, 0, 0, 4, 1, 1, 1, 4, 2]` is `(LP2)`-feasible and its reconstructed schedule is
  `(LP1)`-feasible.
- Base `alg1Schedule` prematurely declares infeasibility at node `8` (`fail? = some 8`).
- `darpScheduleWithRecourse` at its unmodified default restart budget `maxRestarts = 4` (the
  number of requests) also prematurely declares infeasibility at node `8` (`fail? = some 8`),
  because suffix resets across nested tight pickups trigger `5 > 4` restarts.
- Allowing `5` restarts (`darpScheduleWithRecourse ... 5`) succeeds (`fail? = none`). -/
theorem recourse_heuristic_incomplete_witness :
    let travel : Fin 8 → ℝ := fun _ ↦ 1
    let service : Fin 9 → ℝ := fun _ ↦ 0
    let Δ₀ : Fin 9 → ℝ := ![0, 0, 0, 4, 4, 4, 4, 4, 13]
    let Θ₀ : Fin 9 → ℝ := ![0, 0, 2, 4, 5, 8, 8, 11, 13]
    let arr : Fin 9 → ℝ := fun k ↦ (k.1 : ℝ) + Δ₀ k
    let dep : Fin 9 → ℝ := fun k ↦ (k.1 : ℝ) + Θ₀ k
    let pickup : Fin 4 → Fin 9 := ![1, 2, 4, 5]
    let dropoff : Fin 4 → Fin 9 := ![2, 6, 8, 8]
    let reqLoad : Fin 4 → ℝ := ![8, 4, 1, 2]
    let cap₀ : Fin 4 → ℝ := ![1, 7, 8, 7]
    let maxRide : Fin 4 → ℝ := fun r ↦ ((dropoff r).1 : ℝ) - ((pickup r).1 : ℝ) + cap₀ r
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let L := onboardLoad pickup dropoff reqLoad
    let wFeas : Fin 9 → ℝ := ![0, 0, 0, 4, 1, 1, 1, 4, 2]
    IsLP2Feasible arr dep service travel pickup dropoff maxRide wFeas ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) step wFeas) ∧
      (alg1Schedule L Δ Θ pickup dropoff cap).2.2.1 = some 8 ∧
      (darpScheduleWithRecourse L Δ Θ pickup dropoff cap).2.1 = some 8 ∧
      (darpScheduleWithRecourse L Δ Θ pickup dropoff cap 5).2.1 = none := by
  intro travel service Δ₀ Θ₀ arr dep pickup dropoff reqLoad cap₀ maxRide step Δ Θ cap L wFeas
  have halg1Z :
      (alg1RunFromZ witLZ witΔZ witΘZ witPickup witDropoff witCapZ 0
        ((fun _ ↦ 0), (fun _ ↦ false), none, 0)).2.2.1 = some 8 := by decide
  have hrec4Z :
      (darpScheduleLoopZ witLZ witΔZ witΘZ witPickup witDropoff witCapZ 4 0
        (fun _ ↦ 0) 0).2.1 = some 8 := by decide
  have hrec5Z :
      (darpScheduleLoopZ witLZ witΔZ witΘZ witPickup witDropoff witCapZ 5 0
        (fun _ ↦ 0) 0).2.1 = none := by decide
  have hfeas_nnZ : ∀ i : Fin 9, 0 ≤ witFeasZ i := by decide
  have hfeas_loZ : ∀ i : Fin 9, witΔZ i ≤ cumWaitZ witFeasZ i := by decide
  have hfeas_hiZ : ∀ i : Fin 9, cumWaitZ witFeasZ i ≤ witΘZ i := by decide
  have hfeas_rideZ : ∀ r : Fin 4,
      cumWaitZ witFeasZ (witDropoff r) - cumWaitZ witFeasZ (witPickup r) ≤ witCapZ r := by decide
  have hΔ_mono : Monotone Δ₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [Δ₀]
  have hΘ_mono : Monotone Θ₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [Θ₀]
  have hp_eq : pickup = witPickup := by ext r; fin_cases r <;> rfl
  have hd_eq : dropoff = witDropoff := by ext r; fin_cases r <;> rfl
  have hΔ_eq : Δ = castVecZ witΔZ := by
    ext i
    have h1 : Δ i = Δ₀ i := minCumWait_unitTravel hΔ_mono rfl i
    rw [h1]; fin_cases i <;> simp [Δ₀, witΔZ, castVecZ]
  have hΘ_eq : Θ = castVecZ witΘZ := by
    ext i
    have h1 : Θ i = Θ₀ i := maxCumWait_unitTravel (Δ₀ := Δ₀) hΘ_mono rfl i
    rw [h1]; fin_cases i <;> simp [Θ₀, witΘZ, castVecZ]
  have hcap_eq : cap = castVecZ witCapZ := by
    ext r
    have h1 : cap r = cap₀ r := rideTimeWaitCap_unitTravel pickup dropoff cap₀ r
    rw [h1]; fin_cases r <;> simp [cap₀, witCapZ, castVecZ]
  have hL_eq : L = castVecZ witLZ := by
    ext k; dsimp only [L]
    rw [onboardLoad_def]
    have hact_sum : ∑ r ∈ activeRequestsAt pickup dropoff k, reqLoad r =
        ∑ r : Fin 4, if pickup r < k ∧ k ≤ dropoff r then reqLoad r else 0 := by
      rw [activeRequestsAt_def, ← Finset.sum_filter]
    rw [hact_sum, Fin.sum_univ_four]
    fin_cases k <;> norm_num [pickup, dropoff, reqLoad, witLZ, castVecZ]
  have hwFeas_eq : wFeas = castVecZ witFeasZ := by
    ext i; fin_cases i <;> simp [wFeas, witFeasZ, castVecZ]
  have hzero_eq : (0 : Fin 9 → ℝ) = castVecZ (fun _ ↦ 0) := by
    ext i; simp [castVecZ]
  have hlp2 : IsLP2Feasible arr dep service travel pickup dropoff maxRide wFeas := by
    rw [isLP2Feasible_iff]
    change Scheduling.IsPrefixWaitFeasible Δ Θ wFeas ∧
      ∀ r : Fin 4, Scheduling.cumWait wFeas (dropoff r) -
        Scheduling.cumWait wFeas (pickup r) ≤ cap r
    rw [hΔ_eq, hΘ_eq, hcap_eq, hwFeas_eq, hp_eq, hd_eq, Scheduling.isPrefixWaitFeasible_iff]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun r ↦ ?_⟩
    · dsimp only [castVecZ]; exact_mod_cast hfeas_nnZ i
    · rw [cumWait_castVecZ]; dsimp only [castVecZ]
      exact ⟨Int.cast_le.mpr (hfeas_loZ i), Int.cast_le.mpr (hfeas_hiZ i)⟩
    · rw [cumWait_castVecZ, cumWait_castVecZ]; dsimp only [castVecZ]
      exact_mod_cast hfeas_rideZ r
  have hlp1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide
      (Scheduling.scheduleOfWait (arr 0) step wFeas) :=
    (isLP1Feasible_scheduleOfWait_iff arr dep service travel pickup dropoff maxRide wFeas).mpr hlp2
  have halg1 : (alg1Schedule L Δ Θ pickup dropoff cap).2.2.1 = some 8 := by
    rw [alg1Schedule_def, hL_eq, hΔ_eq, hΘ_eq, hcap_eq, hp_eq, hd_eq, hzero_eq,
      ← finsetOfBool_false, alg1RunFrom_castVecZ]
    exact halg1Z
  have hrec4 : (darpScheduleWithRecourse L Δ Θ pickup dropoff cap).2.1 = some 8 := by
    rw [darpScheduleWithRecourse_def, hL_eq, hΔ_eq, hΘ_eq, hcap_eq, hp_eq, hd_eq, hzero_eq,
      darpScheduleLoop_castVecZ]
    exact hrec4Z
  have hrec5 : (darpScheduleWithRecourse L Δ Θ pickup dropoff cap 5).2.1 = none := by
    rw [darpScheduleWithRecourse_def, hL_eq, hΔ_eq, hΘ_eq, hcap_eq, hp_eq, hd_eq, hzero_eq,
      darpScheduleLoop_castVecZ]
    exact hrec5Z
  exact ⟨hlp2, hlp1, halg1, hrec4, hrec5⟩

end Papers.arxiv_2211_07347

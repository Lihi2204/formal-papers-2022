module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.EMScanExtra

import Mathlib.Tactic.Ring

/-!
# External-Memory Merge Sort Core (`kMerge`, `SortedRuns`, `emMakeRuns`)

This module defines the pure `k`-way merge specification (`findMinHead`, `kMerge`, `SortedRuns`,
`makeRunsList`, `mergePassList`) together with Phase 0 of Aggarwal–Vitter external merge sort:
`emMakeRuns`, which reads contiguous chunks of `F = M / B` blocks into RAM, sorts each chunk
in internal memory, and writes back sorted runs of length `F * B` in exact
`2 * numBlocks B xs.length` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Total preorders on `EMElem W` and sorted runs -/

/-- `SortedRuns le runLen xs` means every aligned chunk of `runLen` elements of `xs` is sorted
under `le`. -/
@[expose]
def SortedRuns {α : Type*} (le : α → α → Bool) (runLen : ℕ) (xs : List α) : Prop :=
  ∀ r : ℕ, ((xs.drop (r * runLen)).take runLen).Pairwise (fun a b => le a b = true)

theorem sortedRuns_pairwise_of_le {α : Type*} {le : α → α → Bool} {runLen : ℕ} {xs : List α}
    (h : SortedRuns le runLen xs) (hlen : xs.length ≤ runLen) :
    xs.Pairwise (fun a b => le a b = true) := by
  have h0 := h 0
  simpa [List.take_of_length_le hlen] using h0

/-- Insertion sort in RAM (simple, total, zero-extra-import specification for sorting `≤ M`
elements inside an `.internal` step). -/
@[expose]
def ramInsert {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: ramInsert le x ys

/-- Insertion sort in RAM with comparator `le` (built on `ramInsert`). -/
@[expose]
def ramSort {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => ramInsert le x (ramSort le xs)

theorem ramInsert_perm {α : Type*} (le : α → α → Bool) (x : α) (xs : List α) :
    (ramInsert le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => simp [ramInsert]
  | cons y ys ih =>
      unfold ramInsert
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem ramSort_perm {α : Type*} (le : α → α → Bool) (xs : List α) :
    (ramSort le xs).Perm xs := by
  induction xs with
  | nil => simp [ramSort]
  | cons x xs ih =>
      unfold ramSort
      exact (ramInsert_perm le x _).trans (List.Perm.cons x ih)

theorem ramSort_length {α : Type*} (le : α → α → Bool) (xs : List α) :
    (ramSort le xs).length = xs.length :=
  (ramSort_perm le xs).length_eq

theorem ramInsert_pairwise {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {x : α} {xs : List α} (hxs : xs.Pairwise (fun a b => le a b = true)) :
    (ramInsert le x xs).Pairwise (fun a b => le a b = true) := by
  induction xs with
  | nil => simp [ramInsert]
  | cons y ys ih =>
      unfold ramInsert
      rw [List.pairwise_cons] at hxs
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr hxs⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzy
        · exact hxy
        · exact htrans x y z hxy (hxs.1 z hzy)
      · have hyx : le y x = true := by
          rcases htotal x y with h | h
          · exact absurd h hxy
          · exact h
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hxs.2⟩
        have hz' := (ramInsert_perm le x ys).subset hz
        simp only [List.mem_cons] at hz'
        rcases hz' with rfl | hzy
        · exact hyx
        · exact hxs.1 z hzy

theorem ramSort_pairwise {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) (xs : List α) :
    (ramSort le xs).Pairwise (fun a b => le a b = true) := by
  induction xs with
  | nil => simp [ramSort]
  | cons x xs ih => exact ramInsert_pairwise htrans htotal ih

/-! ### Pure `k`-way merge (`findMinHead` & `kMerge`) -/

/-- Auxiliary scanner returning the index of the minimal `some` head in a list of optional heads. -/
@[expose]
def findMinHeadAux {α : Type*} (le : α → α → Bool) :
    ℕ → List (Option α) → Option (ℕ × α) → Option ℕ
  | _, [], best => best.map Prod.fst
  | idx, none :: rest, best => findMinHeadAux le (idx + 1) rest best
  | idx, some x :: rest, none => findMinHeadAux le (idx + 1) rest (some (idx, x))
  | idx, some x :: rest, some (bi, bx) =>
      if le bx x then findMinHeadAux le (idx + 1) rest (some (bi, bx))
      else findMinHeadAux le (idx + 1) rest (some (idx, x))

/-- Index of the first nonempty queue in `qs` whose head is minimal under `le`. -/
@[expose]
def findMinHead {α : Type*} (le : α → α → Bool) (qs : List (List α)) : Option ℕ :=
  findMinHeadAux le 0 (qs.map List.head?) none

theorem findMinHead_eq_of_map_head? {α : Type*} (le : α → α → Bool) {qs₁ qs₂ : List (List α)}
    (h : qs₁.map List.head? = qs₂.map List.head?) :
    findMinHead le qs₁ = findMinHead le qs₂ := by
  unfold findMinHead; rw [h]

private theorem findMinHeadAux_none_iff {α : Type*} (le : α → α → Bool) (idx : ℕ)
    (hs : List (Option α)) (best : Option (ℕ × α)) :
    findMinHeadAux le idx hs best = none ↔ best = none ∧ ∀ h ∈ hs, h = none := by
  induction hs generalizing idx best with
  | nil =>
      cases best <;> simp [findMinHeadAux]
  | cons h rest ih =>
      cases h with
      | none =>
          simp only [findMinHeadAux, ih, List.mem_cons, forall_eq_or_imp, true_and]
      | some x =>
          cases best with
          | none =>
              simp only [findMinHeadAux, ih, reduceCtorEq, false_and, List.mem_cons,
                forall_eq_or_imp, and_false]
          | some p =>
              unfold findMinHeadAux
              split_ifs <;> simp [ih]

theorem findMinHead_eq_none_iff {α : Type*} (le : α → α → Bool) (qs : List (List α)) :
    findMinHead le qs = none ↔ ∀ q ∈ qs, q = [] := by
  unfold findMinHead
  rw [findMinHeadAux_none_iff]
  simp only [true_and, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.head?_eq_none_iff]

private theorem findMinHeadAux_spec {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (idx : ℕ) (hs : List (Option α)) (best : Option (ℕ × α))
    (allHs : List (Option α))
    (hprefix : ∀ j < hs.length, allHs[idx + j]? = hs[j]?)
    (hbest : ∀ bi bx, best = some (bi, bx) →
      bi < idx ∧ allHs[bi]? = some (some bx) ∧
      ∀ k < idx, ∀ y, allHs[k]? = some (some y) → le bx y = true)
    (hnone : best = none → ∀ k < idx, allHs[k]? = none ∨ allHs[k]? = some none)
    {res : ℕ} (hres : findMinHeadAux le idx hs best = some res) :
    res < idx + hs.length ∧
      ∃ x, allHs[res]? = some (some x) ∧
        ∀ k < idx + hs.length, ∀ y, allHs[k]? = some (some y) → le x y = true := by
  induction hs generalizing idx best with
  | nil =>
      cases best with
      | none => simp [findMinHeadAux] at hres
      | some p =>
          simp only [findMinHeadAux, Option.map_some, Option.some.injEq] at hres
          subst hres
          obtain ⟨h1, h2, h3⟩ := hbest p.1 p.2 rfl
          exact ⟨by simpa using h1, p.2, h2, by simpa using h3⟩
  | cons h rest ih =>
      have hpref' : ∀ j < rest.length, allHs[idx + 1 + j]? = rest[j]? := by
        intro j hj
        have := hprefix (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      have hidx0 : allHs[idx]? = some h := by
        simpa using hprefix 0 (by simp)
      cases h with
      | none =>
          have hbest' : ∀ bi bx, best = some (bi, bx) →
              bi < idx + 1 ∧ allHs[bi]? = some (some bx) ∧
              ∀ k < idx + 1, ∀ y, allHs[k]? = some (some y) → le bx y = true := by
            intro bi bx hb
            obtain ⟨h1, h2, h3⟩ := hbest bi bx hb
            refine ⟨by omega, h2, fun k hk y hy => ?_⟩
            by_cases hkeq : k = idx
            · subst hkeq; rw [hidx0] at hy; simp at hy
            · exact h3 k (by omega) y hy
          have hnone' : best = none → ∀ k < idx + 1, allHs[k]? = none ∨ allHs[k]? = some none := by
            intro hb k hk
            by_cases hkeq : k = idx
            · subst hkeq; exact Or.inr hidx0
            · exact hnone hb k (by omega)
          have hrec := ih (idx + 1) best hpref' hbest' hnone' hres
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec
      | some x =>
          have hle_self : le x x = true := by rcases htotal x x with h | h <;> exact h
          cases best with
          | none =>
              have hbest' : ∀ bi bx, some (idx, x) = some (bi, bx) →
                  bi < idx + 1 ∧ allHs[bi]? = some (some bx) ∧
                  ∀ k < idx + 1, ∀ y, allHs[k]? = some (some y) → le bx y = true := by
                intro bi bx hb
                simp only [Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl⟩
                refine ⟨by omega, hidx0, fun k hk y hy => ?_⟩
                by_cases hkeq : k = idx
                · subst hkeq; rw [hidx0] at hy; simp only [Option.some.injEq] at hy
                  subst hy; exact hle_self
                · rcases hnone rfl k (by omega) with h0 | h0 <;> rw [h0] at hy <;> simp at hy
              have hrec := ih (idx + 1) (some (idx, x)) hpref' hbest' (by simp) hres
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec
          | some p =>
              unfold findMinHeadAux at hres
              split_ifs at hres with hcmp
              · have hbest' : ∀ bi bx, some p = some (bi, bx) →
                    bi < idx + 1 ∧ allHs[bi]? = some (some bx) ∧
                    ∀ k < idx + 1, ∀ y, allHs[k]? = some (some y) → le bx y = true := by
                  intro bi bx hb
                  simp only [Option.some.injEq] at hb; subst hb
                  obtain ⟨h1, h2, h3⟩ := hbest bi bx rfl
                  refine ⟨by omega, h2, fun k hk y hy => ?_⟩
                  by_cases hkeq : k = idx
                  · subst hkeq; rw [hidx0] at hy; simp only [Option.some.injEq] at hy
                    subst hy; exact hcmp
                  · exact h3 k (by omega) y hy
                have hrec := ih (idx + 1) (some p) hpref' hbest' (by simp) hres
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec
              · have hxp : le x p.2 = true := by
                  rcases htotal p.2 x with h | h
                  · exact absurd h hcmp
                  · exact h
                have hbest' : ∀ bi bx, some (idx, x) = some (bi, bx) →
                    bi < idx + 1 ∧ allHs[bi]? = some (some bx) ∧
                    ∀ k < idx + 1, ∀ y, allHs[k]? = some (some y) → le bx y = true := by
                  intro bi bx hb
                  simp only [Option.some.injEq, Prod.mk.injEq] at hb
                  rcases hb with ⟨rfl, rfl⟩
                  obtain ⟨_, _, h3⟩ := hbest p.1 p.2 rfl
                  refine ⟨by omega, hidx0, fun k hk y hy => ?_⟩
                  by_cases hkeq : k = idx
                  · subst hkeq; rw [hidx0] at hy; simp only [Option.some.injEq] at hy
                    subst hy; exact hle_self
                  · exact htrans x p.2 y hxp (h3 k (by omega) y hy)
                have hrec := ih (idx + 1) (some (idx, x)) hpref' hbest' (by simp) hres
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec

private theorem findMinHeadAux_lt {α : Type*} (le : α → α → Bool) (idx : ℕ)
    (hs : List (Option α)) (best : Option (ℕ × α))
    (allHs : List (Option α))
    (hprefix : ∀ j < hs.length, allHs[idx + j]? = hs[j]?)
    (hbest : ∀ bi bx, best = some (bi, bx) → bi < idx ∧ allHs[bi]? = some (some bx))
    {res : ℕ} (hres : findMinHeadAux le idx hs best = some res) :
    res < idx + hs.length ∧ ∃ x, allHs[res]? = some (some x) := by
  induction hs generalizing idx best with
  | nil =>
      cases best with
      | none => simp [findMinHeadAux] at hres
      | some p =>
          simp only [findMinHeadAux, Option.map_some, Option.some.injEq] at hres
          subst hres
          obtain ⟨h1, h2⟩ := hbest p.1 p.2 rfl
          exact ⟨by simpa using h1, p.2, h2⟩
  | cons h rest ih =>
      have hpref' : ∀ j < rest.length, allHs[idx + 1 + j]? = rest[j]? := by
        intro j hj
        have := hprefix (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      have hidx0 : allHs[idx]? = some h := by simpa using hprefix 0 (by simp)
      cases h with
      | none =>
          have hrec := ih (idx + 1) best hpref'
            (fun bi bx hb => ⟨by have := (hbest bi bx hb).1; omega, (hbest bi bx hb).2⟩) hres
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec
      | some x =>
          cases best with
          | none =>
              have hrec := ih (idx + 1) (some (idx, x)) hpref'
                (fun bi bx hb => by
                  simp only [Option.some.injEq, Prod.mk.injEq] at hb
                  rcases hb with ⟨rfl, rfl⟩; exact ⟨by omega, hidx0⟩) hres
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec
          | some p =>
              unfold findMinHeadAux at hres
              split_ifs at hres
              · have hrec := ih (idx + 1) (some p) hpref'
                  (fun bi bx hb => ⟨by have := (hbest bi bx hb).1; omega, (hbest bi bx hb).2⟩) hres
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec
              · have hrec := ih (idx + 1) (some (idx, x)) hpref'
                  (fun bi bx hb => by
                    simp only [Option.some.injEq, Prod.mk.injEq] at hb
                    rcases hb with ⟨rfl, rfl⟩; exact ⟨by omega, hidx0⟩) hres
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hrec

theorem findMinHead_some_mem {α : Type*} {le : α → α → Bool} {qs : List (List α)} {i : ℕ}
    (h : findMinHead le qs = some i) :
    ∃ (hi : i < qs.length) (x : α) (xt : List α), qs[i] = x :: xt := by
  have haux := findMinHeadAux_lt le 0 (qs.map List.head?) none (qs.map List.head?)
    (fun j _ => by simp) (by simp) h
  have hi : i < qs.length := by simpa using haux.1
  obtain ⟨x, hx⟩ := haux.2
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map] at hx
  simp only [Option.some.injEq] at hx
  cases hqi : qs[i] with
  | nil => rw [hqi] at hx; simp at hx
  | cons a tl =>
      rw [hqi] at hx; simp only [List.head?_cons, Option.some.injEq] at hx
      exact ⟨hi, a, tl, hqi⟩

theorem findMinHead_some_min {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {qs : List (List α)} {i : ℕ} (h : findMinHead le qs = some i) :
    ∃ (hi : i < qs.length) (x : α) (xt : List α), qs[i] = x :: xt ∧
      ∀ (j : ℕ) (hj : j < qs.length) (y : α), qs[j].head? = some y → le x y = true := by
  have haux := findMinHeadAux_spec htrans htotal 0 (qs.map List.head?) none (qs.map List.head?)
    (fun j _ => by simp) (by simp) (by intro _ k hk; omega) h
  have hi : i < qs.length := by simpa using haux.1
  obtain ⟨x, hx, hmin⟩ := haux.2
  rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map] at hx
  simp only [Option.some.injEq] at hx
  cases hqi : qs[i] with
  | nil => rw [hqi] at hx; simp at hx
  | cons a tl =>
      rw [hqi] at hx; simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      refine ⟨hi, a, tl, hqi, fun j hj y hy => ?_⟩
      apply hmin j (by simpa using hj) y
      rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_map, hy]

private theorem sum_length_set_tail_lt {α : Type*} {qs : List (List α)} {i : ℕ}
    (hi : i < qs.length) {x : α} {xt : List α} (hqi : qs[i] = x :: xt) :
    ((qs.set i xt).map List.length).sum < (qs.map List.length).sum := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hqi
          subst hqi
          simp [List.set_cons_zero]
      | succ j =>
          simp only [List.getElem_cons_succ] at hqi
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
          have := ih (by simp at hi; omega) hqi
          omega

/-- Pure `k`-way merge of a list of queues `qs` under comparator `le`. -/
@[expose]
def kMerge {α : Type*} (le : α → α → Bool) (qs : List (List α)) : List α :=
  match h : findMinHead le qs with
  | none => []
  | some i =>
      if hi : i < qs.length then
        match hqi : qs[i] with
        | [] => []
        | x :: xt => x :: kMerge le (qs.set i xt)
      else []
termination_by (qs.map List.length).sum
decreasing_by
  exact sum_length_set_tail_lt hi hqi

theorem kMerge_of_none {α : Type*} (le : α → α → Bool) (qs : List (List α))
    (h : findMinHead le qs = none) : kMerge le qs = [] := by
  unfold kMerge; rw [h]

theorem kMerge_of_some {α : Type*} (le : α → α → Bool) (qs : List (List α))
    {i : ℕ} (h : findMinHead le qs = some i) (hi : i < qs.length)
    {x : α} {xt : List α} (hqi : qs[i] = x :: xt) :
    kMerge le qs = x :: kMerge le (qs.set i xt) := by
  conv_lhs => unfold kMerge
  rw [h]; simp only [hi, ↓reduceDIte]; rw [hqi]

private theorem flatten_set_perm {α : Type*} (qs : List (List α)) {i : ℕ}
    (hi : i < qs.length) {x : α} {xt : List α} (hqi : qs[i] = x :: xt) :
    (x :: (qs.set i xt).flatten).Perm qs.flatten := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hqi
          subst hqi
          simp [List.set_cons_zero]
      | succ j =>
          simp only [List.getElem_cons_succ] at hqi
          simp only [List.set_cons_succ, List.flatten_cons]
          have h1 := ih (by simp at hi; omega) hqi
          exact (List.perm_middle (l₁ := q) (l₂ := (rest.set j xt).flatten) (a := x)).symm.trans
            (List.Perm.append_left q h1)

theorem kMerge_perm {α : Type*} (le : α → α → Bool) (qs : List (List α)) :
    (kMerge le qs).Perm qs.flatten := by
  generalize hsum : (qs.map List.length).sum = n
  induction n using Nat.strongRecOn generalizing qs with
  | ind n ih =>
      unfold kMerge
      cases h : findMinHead le qs with
      | none =>
          have hall := (findMinHead_eq_none_iff le qs).mp h
          have hflat : qs.flatten = [] := by
            rw [List.flatten_eq_nil_iff]; exact hall
          rw [hflat]
      | some i =>
          obtain ⟨hi, x, xt, hqi⟩ := findMinHead_some_mem h
          simp only [hi, ↓reduceDIte]
          split
          · rename_i hnil; rw [hqi] at hnil; simp at hnil
          · rename_i a tl ha
            rw [hqi] at ha; simp only [List.cons.injEq] at ha
            rcases ha with ⟨rfl, rfl⟩
            have hlt : ((qs.set i xt).map List.length).sum < n := by
              rw [← hsum]; exact sum_length_set_tail_lt hi hqi
            have hrec := ih _ hlt (qs.set i xt) rfl
            exact (List.Perm.cons x hrec).trans (flatten_set_perm qs hi hqi)

theorem kMerge_length {α : Type*} (le : α → α → Bool) (qs : List (List α)) :
    (kMerge le qs).length = (qs.map List.length).sum := by
  rw [(kMerge_perm le qs).length_eq, List.length_flatten]

theorem kMerge_pairwise {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {qs : List (List α)} (hqs : ∀ q ∈ qs, q.Pairwise (fun a b => le a b = true)) :
    (kMerge le qs).Pairwise (fun a b => le a b = true) := by
  generalize hsum : (qs.map List.length).sum = n
  induction n using Nat.strongRecOn generalizing qs with
  | ind n ih =>
      unfold kMerge
      cases h : findMinHead le qs with
      | none => simp
      | some i =>
          obtain ⟨hi, x, xt, hqi, hmin⟩ := findMinHead_some_min htrans htotal h
          simp only [hi, ↓reduceDIte]
          split
          · rename_i hnil; rw [hqi] at hnil; simp at hnil
          · rename_i a tl ha
            rw [hqi] at ha; simp only [List.cons.injEq] at ha
            rcases ha with ⟨rfl, rfl⟩
            have hqs' : ∀ q ∈ qs.set i xt, q.Pairwise (fun a b => le a b = true) := by
              intro q hq
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
              have hj' : j < qs.length := by simpa using hj
              by_cases hjeq : j = i
              · subst hjeq
                rw [List.getElem_set_self]
                have hpi := hqs qs[j] (List.getElem_mem hi)
                rw [hqi, List.pairwise_cons] at hpi
                exact hpi.2
              · rw [List.getElem_set_ne (Ne.symm hjeq)]
                exact hqs qs[j] (List.getElem_mem hj')
            have hlt : ((qs.set i xt).map List.length).sum < n := by
              rw [← hsum]; exact sum_length_set_tail_lt hi hqi
            have hpw := ih _ hlt hqs' rfl
            refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
            have hy_flat : y ∈ (qs.set i xt).flatten := (kMerge_perm le _).subset hy
            obtain ⟨q, hq, hyq⟩ := List.mem_flatten.mp hy_flat
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
            have hj' : j < qs.length := by simpa using hj
            by_cases hjeq : j = i
            · subst hjeq
              rw [List.getElem_set_self] at hyq
              have hpi := hqs qs[j] (List.getElem_mem hi)
              rw [hqi, List.pairwise_cons] at hpi
              exact hpi.1 y hyq
            · rw [List.getElem_set_ne (Ne.symm hjeq)] at hyq
              cases hqj : qs[j] with
              | nil => rw [hqj] at hyq; simp at hyq
              | cons u ut =>
                  rw [hqj] at hyq
                  have hxu : le x u = true := hmin j hj' u (by rw [hqj]; rfl)
                  simp only [List.mem_cons] at hyq
                  rcases hyq with rfl | hyut
                  · exact hxu
                  · have hpj := hqs qs[j] (List.getElem_mem hj')
                    rw [hqj, List.pairwise_cons] at hpj
                    exact htrans x u y hxu (hpj.1 y hyut)

/-! ### Chunked run formation and merge-pass functional specs -/

/-- Pure specification of Phase 0: partition `xs` into chunks of `chunkLen` elements and sort each
chunk with `ramSort le`. -/
@[expose]
def makeRunsList {α : Type*} (le : α → α → Bool) (chunkLen : ℕ) (xs : List α) : List α :=
  if chunkLen = 0 then xs
  else
    let numChunks := numBlocks chunkLen xs.length
    (List.range numChunks).flatMap fun c => ramSort le ((xs.drop (c * chunkLen)).take chunkLen)

private theorem flatMap_chunks_take_drop {α : Type*} {chunkLen : ℕ} (hc : 1 ≤ chunkLen)
    (xs : List α) (m : ℕ) (hm : m * chunkLen ≤ xs.length) :
    ((List.range m).flatMap fun c => (xs.drop (c * chunkLen)).take chunkLen) =
      xs.take (m * chunkLen) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by
        have : (k + 1) * chunkLen = k * chunkLen + chunkLen := by ring
        omega)]
      have h1 : (k + 1) * chunkLen = k * chunkLen + chunkLen := by ring
      rw [h1]
      have hys := List.take_append_drop (k * chunkLen) (xs.take (k * chunkLen + chunkLen))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take] at hys
      simpa using hys

theorem flatMap_chunks_all {α : Type*} {chunkLen : ℕ} (hc : 1 ≤ chunkLen) (xs : List α) :
    ((List.range (numBlocks chunkLen xs.length)).flatMap
      fun c => (xs.drop (c * chunkLen)).take chunkLen) = xs := by
  cases hnb : numBlocks chunkLen xs.length with
  | zero =>
      have hlen0 : xs.length = 0 := by
        have := le_numBlocks_mul (B := chunkLen) (N := xs.length) hc
        rw [hnb] at this; simpa using this
      simp [List.eq_nil_of_length_eq_zero hlen0]
  | succ m =>
      have hle_tot := le_numBlocks_mul (B := chunkLen) (N := xs.length) hc
      rw [hnb] at hle_tot
      have hlt_prev : m * chunkLen < xs.length := by
        by_contra hge
        push Not at hge
        have h1 : numBlocks chunkLen xs.length ≤ m := by
          have := numBlocks_mono (B := chunkLen) hge
          have h2 : numBlocks chunkLen (m * chunkLen) = m := by
            rw [numBlocks_of_mod_zero hc (Nat.mul_mod_left m chunkLen),
              Nat.mul_div_cancel m hc]
          omega
        omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        flatMap_chunks_take_drop hc xs m (by omega)]
      have htake : (xs.drop (m * chunkLen)).take chunkLen = xs.drop (m * chunkLen) := by
        apply List.take_of_length_le
        rw [List.length_drop]
        have : (m + 1) * chunkLen = m * chunkLen + chunkLen := by ring
        omega
      rw [htake, List.take_append_drop]

private theorem flatMap_perm_of_forall {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, (f a).Perm (g a)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons]
      exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

theorem makeRunsList_perm {α : Type*} (le : α → α → Bool) (chunkLen : ℕ) (xs : List α) :
    (makeRunsList le chunkLen xs).Perm xs := by
  unfold makeRunsList
  split_ifs with h0
  · exact List.Perm.refl _
  · have hc : 1 ≤ chunkLen := by omega
    refine (flatMap_perm_of_forall _ _ (fun c => (xs.drop (c * chunkLen)).take chunkLen)
      (fun c _ => ramSort_perm le _)).trans ?_
    rw [flatMap_chunks_all hc xs]

theorem makeRunsList_length {α : Type*} (le : α → α → Bool) (chunkLen : ℕ) (xs : List α) :
    (makeRunsList le chunkLen xs).length = xs.length :=
  (makeRunsList_perm le chunkLen xs).length_eq

/-- Key lemma: dropping/taking aligned chunks of a `flatMap` of fixed-length chunks (with last
chunk `≤ chunkLen`) recovers the exact `r`-th chunk! -/
theorem drop_take_flatMap_chunks {α : Type*} {chunkLen : ℕ}
    {n : ℕ} (f : ℕ → List α)
    (hlen : ∀ i < n, i + 1 < n → (f i).length = chunkLen)
    (hlast : ∀ i < n, (f i).length ≤ chunkLen) (r : ℕ) :
    (((List.range n).flatMap f).drop (r * chunkLen)).take chunkLen =
      if r < n then f r else [] := by
  induction n generalizing f r with
  | zero => simp
  | succ m ih =>
      have hrange : (List.range (m + 1)).flatMap f =
          f 0 ++ (List.range m).flatMap (fun i => f (i + 1)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      rw [hrange]
      cases r with
      | zero =>
          simp only [Nat.zero_mul, List.drop_zero, Nat.zero_lt_succ, ↓reduceIte]
          cases m with
          | zero =>
              simp [List.take_of_length_le (hlast 0 (by omega))]
          | succ m' =>
              have hf0 := hlen 0 (by omega) (by omega)
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      | succ r' =>
          cases m with
          | zero =>
              simp only [Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le r')), ↓reduceIte,
                List.range_zero, List.flatMap_nil, List.append_nil]
              have hle : (f 0).length ≤ (r' + 1) * chunkLen := by
                have := hlast 0 (by omega)
                have h1 : chunkLen ≤ (r' + 1) * chunkLen := Nat.le_mul_of_pos_left _ (by omega)
                omega
              rw [List.drop_eq_nil_of_le hle, List.take_nil]
          | succ m' =>
              have hf0 := hlen 0 (by omega) (by omega)
              have hmul : (r' + 1) * chunkLen = chunkLen + r' * chunkLen := by ring
              rw [hmul, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                hf0, Nat.add_sub_cancel_left]
              have hrec := ih (fun i => f (i + 1))
                (fun i hi hi1 => hlen (i + 1) (by omega) (by omega))
                (fun i hi => hlast (i + 1) (by omega)) r'
              rw [hrec]
              by_cases hr : r' < m' + 1
              · simp only [hr, show r' + 1 < m' + 1 + 1 by omega, ↓reduceIte]
              · simp only [hr, show ¬ (r' + 1 < m' + 1 + 1) by omega, ↓reduceIte]

theorem makeRunsList_sortedRuns {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {chunkLen : ℕ} (hc : 1 ≤ chunkLen) (xs : List α) :
    SortedRuns le chunkLen (makeRunsList le chunkLen xs) := by
  intro r
  unfold makeRunsList
  simp only [show chunkLen ≠ 0 by omega, ↓reduceIte]
  have hdt := drop_take_flatMap_chunks
    (chunkLen := chunkLen)
    (n := numBlocks chunkLen xs.length)
    (f := fun c => ramSort le ((xs.drop (c * chunkLen)).take chunkLen))
    (fun i _ hi1 => by
      rw [ramSort_length, List.length_take, List.length_drop]
      have hgt : (i + 1) * chunkLen < xs.length := by
        by_contra hle; push Not at hle
        have hnb := numBlocks_mono (B := chunkLen) hle
        have hmul : numBlocks chunkLen ((i + 1) * chunkLen) = i + 1 := by
          rw [numBlocks_of_mod_zero hc (Nat.mul_mod_left _ _), Nat.mul_div_cancel _ hc]
        omega
      have h1 : (i + 1) * chunkLen = i * chunkLen + chunkLen := by ring
      omega)
    (fun i _ => by rw [ramSort_length]; exact List.length_take_le _ _) r
  rw [hdt]
  split_ifs
  · exact ramSort_pairwise htrans htotal _
  · exact List.Pairwise.nil

/-! ### Phase 0 operational program: `emMakeRuns` -/

/-- Control state for Phase 0 (`emMakeRuns`): reads chunks of `F = M / B` blocks, sorts in RAM,
writes back to `outBase` in exact `2 * totalBlks` I/Os. -/
@[ext]
structure MakeRunsCtrl (W : ℕ) where
  /-- Execution phase (`0` load chunk, `1` RAM sort, `2` write sorted chunk, `3` halt). -/
  phase : Fin 4
  /-- Disk base block address of the unsorted input slice. -/
  inBase : Fin W
  /-- Disk base block address of the sorted-runs output slice. -/
  outBase : Fin W
  /-- Current block offset of the active chunk. -/
  curBlk : Fin W
  /-- Number of input blocks remaining to process. -/
  remBlks : Fin W
  /-- Number of blocks in the active chunk (`≤ M / B`). -/
  chunkLen : Fin W
  /-- Block index within the active chunk during loading or writing. -/
  chunkIdx : Fin W

instance instBoundedCtrlMakeRuns (W : ℕ) : BoundedCtrl W (MakeRunsCtrl W) where
  numStates := 4
  numRegs := 6
  enc :=
    let T := Fin 4 × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
    let e := BoundedCtrl.enc (W := W) (Ctrl := T)
    have hns : BoundedCtrl.numStates W T = 4 := by
      change 4 * (1 * (1 * (1 * (1 * (1 * 1))))) = 4; rfl
    have hnr : BoundedCtrl.numRegs W T = 6 := by
      change 0 + (1 + (1 + (1 + (1 + (1 + 1))))) = 6; rfl
    ⟨fun c =>
      let p := e (c.phase, (c.inBase, c.outBase, c.curBlk, c.remBlks, c.chunkLen, c.chunkIdx))
      (p.1.cast hns, fun i => p.2 (i.cast hnr.symm)), by
      intro c₁ c₂ h
      simp only [Prod.mk.injEq] at h
      have hp1 : (e (c₁.phase, (c₁.inBase, c₁.outBase, c₁.curBlk, c₁.remBlks, c₁.chunkLen,
          c₁.chunkIdx))).1 =
          (e (c₂.phase, (c₂.inBase, c₂.outBase, c₂.curBlk, c₂.remBlks, c₂.chunkLen,
          c₂.chunkIdx))).1 := Fin.ext (by simpa using congrArg Fin.val h.1)
      have hp2 : (e (c₁.phase, (c₁.inBase, c₁.outBase, c₁.curBlk, c₁.remBlks, c₁.chunkLen,
          c₁.chunkIdx))).2 =
          (e (c₂.phase, (c₂.inBase, c₂.outBase, c₂.curBlk, c₂.remBlks, c₂.chunkLen,
          c₂.chunkIdx))).2 := by
        funext j; have := congrFun h.2 (j.cast hnr); simpa using this
      have heq := e.injective (Prod.ext hp1 hp2)
      dsimp only [T] at heq; simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      cases c₁; cases c₂; simp_all⟩

/-- Phase 0 operational EM program (`emMakeRuns`): input `(inBase, totalBlks, outBase)`, sorts
every contiguous chunk of `F = M / B` blocks in internal memory (`≤ F * B ≤ M` elements). -/
@[expose]
def emMakeRuns {W M B : ℕ} [NeZero W] (le : EMElem W → EMElem W → Bool) :
    EMProg W M B (Fin W × Fin W × Fin W) Unit where
  Ctrl := MakeRunsCtrl W
  init inp := ⟨0, inp.1, inp.2.2, ⟨0, NeZero.pos W⟩, inp.2.1, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
  step c frames :=
    let F := M / B
    match c.phase.val with
    | 0 =>
        if c.remBlks.val = 0 then .halt ()
        else
          let clen := min F c.remBlks.val
          .internal
            ⟨1, c.inBase, c.outBase, c.curBlk, c.remBlks, finOfNat W clen, ⟨0, NeZero.pos W⟩⟩
            frames
    | 1 =>
        if hlt : c.chunkIdx.val < c.chunkLen.val then
          if hslot : c.chunkIdx.val < F then
            .read (c.inBase.val + c.curBlk.val + c.chunkIdx.val) ⟨c.chunkIdx.val, hslot⟩
              ⟨1, c.inBase, c.outBase, c.curBlk, c.remBlks, c.chunkLen,
                finOfNat W (c.chunkIdx.val + 1)⟩
          else .halt ()
        else
          let clen := min F c.chunkLen.val
          let chunk := (List.finRange clen).flatMap fun j => frames ⟨j.val, by omega⟩
          let sorted := ramSort le chunk
          let frames' : Fin (M / B) → List (EMElem W) := fun slot =>
            if slot.val < clen then (sorted.drop (slot.val * B)).take B else frames slot
          .internal
            ⟨2, c.inBase, c.outBase, c.curBlk, c.remBlks, c.chunkLen, ⟨0, NeZero.pos W⟩⟩
            frames'
    | 2 =>
        if hlt : c.chunkIdx.val < c.chunkLen.val then
          if hslot : c.chunkIdx.val < F then
            .write (c.outBase.val + c.curBlk.val + c.chunkIdx.val) ⟨c.chunkIdx.val, hslot⟩
              ⟨2, c.inBase, c.outBase, c.curBlk, c.remBlks, c.chunkLen,
                finOfNat W (c.chunkIdx.val + 1)⟩
          else .halt ()
        else
          .internal
            ⟨0, c.inBase, c.outBase, finOfNat W (c.curBlk.val + c.chunkLen.val),
              finOfNat W (c.remBlks.val - c.chunkLen.val), ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩
            frames
    | _ => .halt ()

/-- Helper: loading blocks `k .. clen - 1` into frames `k .. clen - 1` takes `clen - k` read I/Os
and leads directly into the continuation from `chunkIdx = clen`. -/
private theorem emMakeRuns_load_chain {W M B : ℕ} [NeZero W]
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {curBlk remBlks clen : ℕ}
    (hcurW : curBlk < W) (hremW : remBlks < W) (hclenW : clen < W) (hclenF : clen ≤ M / B)
    (k : ℕ) (hk : k ≤ clen)
    (cfg : EMConfig W (M / B))
    (hloaded : ∀ j (hj : j < k), cfg.frames ⟨j, by omega⟩ = cfg.disk (inBase.val + curBlk + j))
    {res : Unit × EMConfig W (M / B)} {ioRest : ℕ}
    (hcont :
      let framesEnd : Fin (M / B) → List (EMElem W) := fun slot =>
        if slot.val < clen then cfg.disk (inBase.val + curBlk + slot.val) else cfg.frames slot
      EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
        (⟨1, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
          ⟨clen, hclenW⟩⟩, ⟨framesEnd, cfg.disk⟩)
        res ioRest) :
    EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
      (⟨1, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
        ⟨k, by omega⟩⟩, cfg)
      res ((clen - k) + ioRest) := by
  generalize hd : clen - k = d
  induction d generalizing k cfg with
  | zero =>
      have hk_eq : k = clen := by omega
      subst k
      rw [Nat.zero_add]
      have hfeq : (fun slot : Fin (M / B) =>
          if slot.val < clen then cfg.disk (inBase.val + curBlk + slot.val)
          else cfg.frames slot) = cfg.frames := by
        funext slot
        split_ifs with hlt
        · exact (hloaded slot.val hlt).symm
        · rfl
      simpa only [hfeq] using hcont
  | succ d' ih =>
      have hk_lt : k < clen := by omega
      have hkF : k < M / B := by omega
      have hread : (emMakeRuns (W := W) (M := M) (B := B) le).step
          ⟨1, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
            ⟨k, by omega⟩⟩ cfg.frames =
          .read (inBase.val + curBlk + k) ⟨k, hkF⟩
            ⟨1, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
              ⟨k + 1, by omega⟩⟩ := by
        dsimp only [emMakeRuns]
        simp only [show (1 : Fin 4).val = 1 from rfl, hk_lt, hkF, ↓reduceDIte]
        have hfn : finOfNat W (k + 1) = ⟨k + 1, by omega⟩ := by
          ext; exact finOfNat_val (by omega)
        rw [hfn]
      let frames₁ := updateAt cfg.frames ⟨k, hkF⟩ (cfg.disk (inBase.val + curBlk + k))
      have hloaded₁ : ∀ j (hj : j < k + 1),
          frames₁ ⟨j, by omega⟩ = cfg.disk (inBase.val + curBlk + j) := by
        intro j hj
        by_cases hjeq : j = k
        · subst hjeq; simp only [frames₁, updateAt_self]
        · have hne : (⟨j, by omega⟩ : Fin (M / B)) ≠ ⟨k, hkF⟩ := Fin.ne_of_val_ne hjeq
          simp only [frames₁, updateAt_of_ne _ _ hne]; exact hloaded j (by omega)
      have hfeq₁ : (fun slot : Fin (M / B) =>
          if slot.val < clen then cfg.disk (inBase.val + curBlk + slot.val) else frames₁ slot) =
          (fun slot : Fin (M / B) =>
            if slot.val < clen then cfg.disk (inBase.val + curBlk + slot.val)
            else cfg.frames slot) := by
        funext slot
        split_ifs with hlt
        · rfl
        · have hne : slot ≠ ⟨k, hkF⟩ := Fin.ne_of_val_ne (show slot.val ≠ k by omega)
          simp only [frames₁, updateAt_of_ne _ _ hne]
      have hrest := ih (k + 1) (by omega) ⟨frames₁, cfg.disk⟩ hloaded₁
        (by simpa only [hfeq₁] using hcont) (by omega)
      have hstep := EMExecFrom.of_read hread hrest
      have hio : 1 + (d' + ioRest) = d' + 1 + ioRest := by omega
      rwa [hio] at hstep

/-- Helper: writing blocks `k .. clen - 1` from frames `k .. clen - 1` to `outBase + curBlk + k ..`
takes `clen - k` write I/Os and leads directly into the continuation from `chunkIdx = clen`. -/
private theorem emMakeRuns_write_chain {W M B : ℕ} [NeZero W]
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {curBlk remBlks clen : ℕ}
    (hcurW : curBlk < W) (hremW : remBlks < W) (hclenW : clen < W) (hclenF : clen ≤ M / B)
    (k : ℕ) (hk : k ≤ clen)
    (cfg : EMConfig W (M / B))
    {res : Unit × EMConfig W (M / B)} {ioRest : ℕ}
    (hcont :
      let diskEnd : ℕ → List (EMElem W) := fun a =>
        if h : outBase.val + curBlk + k ≤ a ∧ a < outBase.val + curBlk + clen then
          cfg.frames ⟨a - (outBase.val + curBlk), by omega⟩
        else cfg.disk a
      EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
        (⟨2, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
          ⟨clen, hclenW⟩⟩, ⟨cfg.frames, diskEnd⟩)
        res ioRest) :
    EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
      (⟨2, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
        ⟨k, by omega⟩⟩, cfg)
      res ((clen - k) + ioRest) := by
  generalize hd : clen - k = d
  induction d generalizing k cfg with
  | zero =>
      have hk_eq : k = clen := by omega
      subst k
      rw [Nat.zero_add]
      have hdeq : (fun a =>
          if h : outBase.val + curBlk + clen ≤ a ∧ a < outBase.val + curBlk + clen then
            cfg.frames ⟨a - (outBase.val + curBlk), by omega⟩
          else cfg.disk a) = cfg.disk := by
        funext a
        split_ifs with h
        · omega
        · rfl
      simpa only [hdeq] using hcont
  | succ d' ih =>
      have hk_lt : k < clen := by omega
      have hkF : k < M / B := by omega
      have hwr : (emMakeRuns (W := W) (M := M) (B := B) le).step
          ⟨2, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
            ⟨k, by omega⟩⟩ cfg.frames =
          .write (outBase.val + curBlk + k) ⟨k, hkF⟩
            ⟨2, inBase, outBase, ⟨curBlk, hcurW⟩, ⟨remBlks, hremW⟩, ⟨clen, hclenW⟩,
              ⟨k + 1, by omega⟩⟩ := by
        dsimp only [emMakeRuns]
        simp only [show (2 : Fin 4).val = 2 from rfl, hk_lt, hkF, ↓reduceDIte]
        have hfn : finOfNat W (k + 1) = ⟨k + 1, by omega⟩ := by
          ext; exact finOfNat_val (by omega)
        rw [hfn]
      let disk₁ := updateAt cfg.disk (outBase.val + curBlk + k) (cfg.frames ⟨k, hkF⟩)
      have hdeq₁ : (fun a =>
          if h : outBase.val + curBlk + (k + 1) ≤ a ∧ a < outBase.val + curBlk + clen then
            cfg.frames ⟨a - (outBase.val + curBlk), by omega⟩
          else disk₁ a) =
          (fun a =>
          if h : outBase.val + curBlk + k ≤ a ∧ a < outBase.val + curBlk + clen then
            cfg.frames ⟨a - (outBase.val + curBlk), by omega⟩
          else cfg.disk a) := by
        funext a
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · have ha : a = outBase.val + curBlk + k := by omega
          subst ha; simp only [disk₁, updateAt_self, Nat.add_sub_cancel_left]
        · have ha : a ≠ outBase.val + curBlk + k := by omega
          simp only [disk₁, updateAt_of_ne _ _ ha]
      have hrest := ih (k + 1) (by omega) ⟨cfg.frames, disk₁⟩
        (by simpa only [hdeq₁] using hcont) (by omega)
      have hstep := EMExecFrom.of_write hwr hrest
      have hio : 1 + (d' + ioRest) = d' + 1 + ioRest := by omega
      rwa [hio] at hstep

private theorem finRange_flatMap_blocks_eq {α : Type*} {B : ℕ}
    (xs : List α) (curBlk clen : ℕ) :
    ((List.finRange clen).flatMap fun j => (xs.drop ((curBlk + j.val) * B)).take B) =
      (xs.drop (curBlk * B)).take (clen * B) := by
  induction clen with
  | zero => simp
  | succ m ih =>
      have hrange : (List.finRange (m + 1)).flatMap
            (fun j => (xs.drop ((curBlk + j.val) * B)).take B) =
          ((List.finRange m).flatMap fun j => (xs.drop ((curBlk + j.val) * B)).take B) ++
            (xs.drop ((curBlk + m) * B)).take B := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
        rfl
      rw [hrange, ih]
      have hmul1 : (m + 1) * B = m * B + B := by ring
      have hmul2 : (curBlk + m) * B = curBlk * B + m * B := by ring
      rw [hmul1, hmul2]
      have hys := List.take_append_drop (m * B) ((xs.drop (curBlk * B)).take (m * B + B))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
        List.drop_drop] at hys
      simpa [Nat.add_comm] using hys

private theorem emMakeRuns_loop_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 1 ≤ M / B)
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    (rem c : ℕ) (hd : c * (M / B) + rem = numBlocks B xs.length)
    (cfg : EMConfig W (M / B)) (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs)
    (hdiskOut : ∀ j < c * (M / B),
      cfg.disk (outBase.val + j) =
        ((makeRunsList le ((M / B) * B) xs).drop (j * B)).take B) :
    ∃ cfg',
      EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
        (⟨0, inBase, outBase,
          ⟨c * (M / B), by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨rem, by have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩,
          ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩, cfg)
        ((), cfg') (2 * rem) ∧
      DiskSlice cfg'.disk B outBase.val (makeRunsList le ((M / B) * B) xs) ∧
      (∀ a, a < outBase.val + c * (M / B) ∨ outBase.val + numBlocks B xs.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hnb_le : numBlocks B xs.length ≤ xs.length := numBlocks_le_self hB
  induction rem using Nat.strongRecOn generalizing c cfg with
  | ind rem ih =>
      by_cases hrem0 : rem = 0
      · subst hrem0
        have hcF_eq : c * (M / B) = numBlocks B xs.length := by omega
        refine ⟨cfg, ?_, ?_, fun _ _ => rfl⟩
        · exact EMExecFrom.halt (by dsimp only [emMakeRuns]; simp)
        · intro j hj
          rw [makeRunsList_length] at hj
          exact hdiskOut j (by omega)
      · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
        let clen := min (M / B) rem
        have hclen_pos : 0 < clen := by simp only [clen]; omega
        have hclenF : clen ≤ M / B := min_le_left _ _
        have hclen_rem : clen ≤ rem := min_le_right _ _
        have hcurW : c * (M / B) < W := by omega
        have hremW : rem < W := by omega
        have hclenW : clen < W := by omega
        let framesLoad : Fin (M / B) → List (EMElem W) := fun slot =>
          if slot.val < clen then cfg.disk (inBase.val + c * (M / B) + slot.val)
          else cfg.frames slot
        let chunk := (List.finRange clen).flatMap fun j => framesLoad ⟨j.val, by omega⟩
        let sorted := ramSort le chunk
        let framesSort : Fin (M / B) → List (EMElem W) := fun slot =>
          if slot.val < clen then (sorted.drop (slot.val * B)).take B else framesLoad slot
        let diskAfter : ℕ → List (EMElem W) := fun a =>
          if h : outBase.val + c * (M / B) + 0 ≤ a ∧ a < outBase.val + c * (M / B) + clen then
            framesSort ⟨a - (outBase.val + c * (M / B)), by omega⟩
          else cfg.disk a
        have hchunk_eq : chunk = (xs.drop (c * ((M / B) * B))).take ((M / B) * B) := by
          have h1 : chunk = (List.finRange clen).flatMap
              (fun j => (xs.drop ((c * (M / B) + j.val) * B)).take B) := by
            dsimp only [chunk]
            congr 1; funext j
            simp only [framesLoad, j.isLt, ↓reduceIte, Nat.add_assoc]
            exact hslice (c * (M / B) + j.val) (by omega)
          rw [h1, finRange_flatMap_blocks_eq xs (c * (M / B)) clen,
            show c * (M / B) * B = c * ((M / B) * B) by ring]
          by_cases hleF : M / B ≤ rem
          · have hcl : clen = M / B := min_eq_left hleF
            rw [hcl]
          · have hcl : clen = rem := min_eq_right (by omega)
            rw [hcl]
            have hdrop_le : (xs.drop (c * ((M / B) * B))).length ≤ rem * B := by
              rw [List.length_drop]
              have h1 := le_numBlocks_mul (B := B) (N := xs.length) hB
              have h2 : c * ((M / B) * B) + rem * B = numBlocks B xs.length * B := by
                calc c * ((M / B) * B) + rem * B = (c * (M / B) + rem) * B := by ring
                  _ = numBlocks B xs.length * B := by rw [hd]
              omega
            have hrem_le : rem * B ≤ (M / B) * B := Nat.mul_le_mul_right B (by omega)
            rw [List.take_of_length_le hdrop_le, List.take_of_length_le (hdrop_le.trans hrem_le)]
        have hwfSort : (EMConfig.mk framesSort cfg.disk).WellFormed B := by
          refine ⟨fun slot => ?_, hwf.2⟩
          dsimp only [framesSort]
          split_ifs with hsl
          · exact List.length_take_le B _
          · dsimp only [framesLoad]; simp only [hsl, ↓reduceIte]; exact hwf.1 slot
        have hwfAfter : (EMConfig.mk framesSort diskAfter).WellFormed B := by
          refine ⟨hwfSort.1, fun a => ?_⟩
          dsimp only [diskAfter]
          split_ifs
          · exact hwfSort.1 _
          · exact hwf.2 a
        have hsliceAfter : DiskSlice diskAfter B inBase.val xs := by
          refine hslice.frame_unchanged fun i hi => ?_
          dsimp only [diskAfter]
          split_ifs with h
          · rcases hdisj with h0 | h0 <;> omega
          · rfl
        have hchunk_in_makeRuns :
            ∀ k < clen,
              ((makeRunsList le ((M / B) * B) xs).drop ((c * (M / B) + k) * B)).take B =
                (sorted.drop (k * B)).take B := by
          intro k hk
          have hFB_pos : 1 ≤ (M / B) * B := Nat.mul_pos hF hB
          have hc_lt : c < numBlocks ((M / B) * B) xs.length := by
            by_contra hge; push Not at hge
            have h1 := le_numBlocks_mul (B := (M / B) * B) (N := xs.length) hFB_pos
            have h2 : xs.length ≤ c * (M / B) * B := by
              have hle1 : numBlocks ((M / B) * B) xs.length * ((M / B) * B) ≤
                  c * ((M / B) * B) := Nat.mul_le_mul_right _ hge
              have hmul : c * ((M / B) * B) = c * (M / B) * B := by ring
              omega
            have hnb := numBlocks_mono (B := B) h2
            rw [numBlocks_of_mod_zero hB (Nat.mul_mod_left _ _), Nat.mul_div_cancel _ hB] at hnb
            omega
          have hslice_c : ((makeRunsList le ((M / B) * B) xs).drop
              (c * ((M / B) * B))).take ((M / B) * B) = sorted := by
            unfold makeRunsList
            simp only [show (M / B) * B ≠ 0 by omega, ↓reduceIte]
            have hdt := drop_take_flatMap_chunks
              (chunkLen := (M / B) * B)
              (n := numBlocks ((M / B) * B) xs.length)
              (f := fun r => ramSort le ((xs.drop (r * ((M / B) * B))).take ((M / B) * B)))
              (fun i _ hi1 => by
                rw [ramSort_length, List.length_take, List.length_drop]
                have hgt : (i + 1) * ((M / B) * B) < xs.length := by
                  by_contra hle; push Not at hle
                  have hnb := numBlocks_mono (B := (M / B) * B) hle
                  rw [numBlocks_of_mod_zero hFB_pos (Nat.mul_mod_left _ _),
                    Nat.mul_div_cancel _ hFB_pos] at hnb
                  omega
                have : (i + 1) * ((M / B) * B) = i * ((M / B) * B) + (M / B) * B := by ring
                omega)
              (fun i _ => by rw [ramSort_length]; exact List.length_take_le _ _) c
            rw [hdt, ← hchunk_eq]
            simp only [hc_lt, ↓reduceIte]; rfl
          have haddr : (c * (M / B) + k) * B = c * ((M / B) * B) + k * B := by ring
          have hkB : k * B + B ≤ (M / B) * B := by
            have : (k + 1) * B ≤ (M / B) * B := Nat.mul_le_mul_right B (by omega)
            have : (k + 1) * B = k * B + B := by ring
            omega
          rw [haddr, ← hslice_c, List.drop_take, List.take_take,
            Nat.min_eq_left (by omega : B ≤ (M / B) * B - k * B), List.drop_drop, Nat.add_comm]
        have hdiskOutAfter : ∀ j < c * (M / B) + clen,
            diskAfter (outBase.val + j) =
              ((makeRunsList le ((M / B) * B) xs).drop (j * B)).take B := by
          intro j hj
          dsimp only [diskAfter]
          split_ifs with hin
          · have hsub : outBase.val + j - (outBase.val + c * (M / B)) = j - c * (M / B) := by omega
            have hjk : j = c * (M / B) + (j - c * (M / B)) := by omega
            have hsub_lt : j - c * (M / B) < clen := by omega
            dsimp only [framesSort]
            simp only [hsub, hsub_lt, ↓reduceIte]
            have hcr := hchunk_in_makeRuns (j - c * (M / B)) hsub_lt
            rw [← hjk] at hcr
            exact hcr.symm
          · exact hdiskOut j (by omega)
        have hstep0 : (emMakeRuns (W := W) (M := M) (B := B) le).step
            ⟨0, inBase, outBase, ⟨c * (M / B), hcurW⟩, ⟨rem, hremW⟩,
              ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames =
            .internal ⟨1, inBase, outBase, ⟨c * (M / B), hcurW⟩, ⟨rem, hremW⟩,
              ⟨clen, hclenW⟩, ⟨0, NeZero.pos W⟩⟩ cfg.frames := by
          dsimp only [emMakeRuns]
          simp only [Fin.val_zero, hrem0, ↓reduceIte]
          have hfn : finOfNat W clen = ⟨clen, hclenW⟩ := by ext; exact finOfNat_val hclenW
          rw [hfn]
        have hstepSort : (emMakeRuns (W := W) (M := M) (B := B) le).step
            ⟨1, inBase, outBase, ⟨c * (M / B), hcurW⟩, ⟨rem, hremW⟩,
              ⟨clen, hclenW⟩, ⟨clen, hclenW⟩⟩ framesLoad =
            .internal ⟨2, inBase, outBase, ⟨c * (M / B), hcurW⟩, ⟨rem, hremW⟩,
              ⟨clen, hclenW⟩, ⟨0, NeZero.pos W⟩⟩ framesSort := by
          dsimp only [emMakeRuns]
          simp only [show (1 : Fin 4).val = 1 from rfl, lt_irrefl, ↓reduceDIte]
          have hmin : min (M / B) clen = clen := min_eq_right hclenF
          have hchunk_min : ((List.finRange (min (M / B) clen)).flatMap
              fun j => framesLoad ⟨j.val, by omega⟩) = chunk := by
            have h1 : ∀ (n m : ℕ) (hnm : n = m) (hn : n ≤ M / B) (hm : m ≤ M / B),
                ((List.finRange n).flatMap fun j => framesLoad ⟨j.val, by omega⟩) =
                ((List.finRange m).flatMap fun j => framesLoad ⟨j.val, by omega⟩) := by
              intro n m hnm _ _; subst hnm; rfl
            exact h1 _ _ hmin (min_le_left _ _) hclenF
          congr 1
          funext slot
          simp only [hmin, hchunk_min]; rfl
        have hstepDoneChunk : (emMakeRuns (W := W) (M := M) (B := B) le).step
            ⟨2, inBase, outBase, ⟨c * (M / B), hcurW⟩, ⟨rem, hremW⟩,
              ⟨clen, hclenW⟩, ⟨clen, hclenW⟩⟩ framesSort =
            .internal ⟨0, inBase, outBase, ⟨c * (M / B) + clen, by omega⟩, ⟨rem - clen, by omega⟩,
              ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩ framesSort := by
          dsimp only [emMakeRuns]
          simp only [show (2 : Fin 4).val = 2 from rfl, lt_irrefl, ↓reduceDIte]
          have h1 : finOfNat W (c * (M / B) + clen) = ⟨c * (M / B) + clen, by omega⟩ := by
            ext; exact finOfNat_val (by omega)
          have h2 : finOfNat W (rem - clen) = ⟨rem - clen, by omega⟩ := by
            ext; exact finOfNat_val (by omega)
          rw [h1, h2]
        by_cases hleF : M / B ≤ rem
        · have hcl : clen = M / B := min_eq_left hleF
          have hnext_cur : c * (M / B) + clen = (c + 1) * (M / B) := by rw [hcl]; ring
          obtain ⟨cfg', hrest, hds', hout'⟩ :=
            ih (rem - clen) (by omega) (c + 1) (by omega) ⟨framesSort, diskAfter⟩
              hwfAfter hsliceAfter (by intro j hj; exact hdiskOutAfter j (by omega))
          have hrest' : EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
              (⟨0, inBase, outBase, ⟨c * (M / B) + clen, by omega⟩, ⟨rem - clen, by omega⟩,
                ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩, ⟨framesSort, diskAfter⟩)
              ((), cfg') (2 * (rem - clen)) := by
            simpa only [hnext_cur] using hrest
          have hwr := emMakeRuns_write_chain le hcurW hremW hclenW hclenF 0 (by omega)
            ⟨framesSort, cfg.disk⟩ (EMExecFrom.of_internal hstepDoneChunk hwfAfter.1 hrest')
          have hsort := EMExecFrom.of_internal hstepSort hwfSort.1 hwr
          have hld := emMakeRuns_load_chain le hcurW hremW hclenW hclenF 0 (by omega)
            cfg (by intro j hj; omega) hsort
          have hfull := EMExecFrom.of_internal hstep0 hwf.1 hld
          have hio : clen - 0 + (clen - 0 + 2 * (rem - clen)) = 2 * rem := by omega
          rw [hio] at hfull
          refine ⟨cfg', hfull, hds', fun a ha => ?_⟩
          rw [hout' a (by rcases ha with ha | ha <;> [left; right] <;> omega)]
          dsimp only [diskAfter]
          split_ifs with h
          · rcases ha with ha | ha <;> omega
          · rfl
        · have hcl : clen = rem := min_eq_right (by omega)
          have hrem_zero : rem - clen = 0 := by omega
          have hhalt : EMExecFrom (emMakeRuns (W := W) (M := M) (B := B) le)
              (⟨0, inBase, outBase, ⟨c * (M / B) + clen, by omega⟩, ⟨rem - clen, by omega⟩,
                ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩⟩, ⟨framesSort, diskAfter⟩)
              ((), ⟨framesSort, diskAfter⟩) 0 :=
            EMExecFrom.halt (by dsimp only [emMakeRuns]; simp [hrem_zero])
          have hwr := emMakeRuns_write_chain le hcurW hremW hclenW hclenF 0 (by omega)
            ⟨framesSort, cfg.disk⟩ (EMExecFrom.of_internal hstepDoneChunk hwfAfter.1 hhalt)
          have hsort := EMExecFrom.of_internal hstepSort hwfSort.1 hwr
          have hld := emMakeRuns_load_chain le hcurW hremW hclenW hclenF 0 (by omega)
            cfg (by intro j hj; omega) hsort
          have hfull := EMExecFrom.of_internal hstep0 hwf.1 hld
          have hio : clen - 0 + (clen - 0 + 0) = 2 * rem := by omega
          rw [hio] at hfull
          refine ⟨⟨framesSort, diskAfter⟩, hfull, fun j hj => ?_, fun a ha => ?_⟩
          · rw [makeRunsList_length] at hj
            exact hdiskOutAfter j (by omega)
          · dsimp only [diskAfter]
            split_ifs with h
            · rcases ha with ha | ha <;> omega
            · rfl

/-- **Phase 0 Operational Theorem (`emMakeRuns_run`)**: sorts every chunk of `(M / B) * B` elements
of `xs` in RAM and writes `makeRunsList le ((M / B) * B) xs` to `outBase` in exact
`2 * numBlocks B xs.length` I/Os! -/
theorem emMakeRuns_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 1 ≤ M / B)
    (le : EMElem W → EMElem W → Bool)
    {inBase outBase : Fin W} {xs : List (EMElem W)}
    (hxsW : xs.length < W)
    (hdisj : outBase.val + numBlocks B xs.length ≤ inBase.val ∨
      inBase.val + numBlocks B xs.length ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hslice : DiskSlice cfg.disk B inBase.val xs) :
    let ys := makeRunsList le ((M / B) * B) xs
    ∃ cfg',
      (emMakeRuns (W := W) (M := M) (B := B) le).Run
        (inBase, ⟨numBlocks B xs.length, by
          have := numBlocks_le_self (B := B) (N := xs.length) hB; omega⟩, outBase)
        cfg () cfg' (2 * numBlocks B xs.length) ∧
      DiskSlice cfg'.disk B outBase.val ys ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B xs.length ≤ a →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  obtain ⟨cfg', hrun, hds, hout⟩ :=
    emMakeRuns_loop_run hB hF le hxsW hdisj (numBlocks B xs.length) 0 (by simp) cfg hwf hslice
      (by intro j hj; simp at hj)
  refine ⟨cfg', EMProg.run_of_execFrom (by simpa [emMakeRuns] using hrun), hds,
    by simpa using hout⟩

end Papers.arxiv_2210_13057

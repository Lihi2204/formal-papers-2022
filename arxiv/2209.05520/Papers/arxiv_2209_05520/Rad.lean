module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.Defs
import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Tour Partitioning Lemma (`lem:rad`, `main.tex:301-304`)

Unconditional proof under standard Lean axioms of Lemma 5 (`lem:rad`, `main.tex:301-304`;
Altinkemer and Gavish, 1987; Blauth, Traub, and Vygen, 2021) via finite breakpoint averaging
over the shift parameter `θ ∈ [0, 1/2)`.

## Main results

* `Papers.arxiv_2209_05520.lem_rad`: iterated tour partitioning produces a feasible CVRP
  solution of cost at most `tourCost I t_TSP + ∑ v, 4 * dist(v) * demand(v)`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

section RadProof

private theorem getD_eq_get {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p ++ l.filter fun x => !p x).Perm l
  | [] => List.Perm.nil
  | a :: as => by
    have ih := perm_filter_append_filter_not p as
    cases h : p a
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle.trans (List.Perm.cons a ih))
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons a ih

/-- Group consecutive entries of a `(item, key)` list sharing equal keys into nonempty blocks. -/
private def splitBlocks {α : Type*} : List (α × ℤ) → List (List (α × ℤ))
  | [] => []
  | [(u, k)] => [[(u, k)]]
  | (u, k) :: (v, k') :: rest =>
    match splitBlocks ((v, k') :: rest) with
    | [] => [[(u, k)]]
    | b :: bs => if k = k' then ((u, k) :: b) :: bs else [(u, k)] :: b :: bs

private theorem splitBlocks_cons_cons {α : Type*} (u v : α) (k k' : ℤ) (rest : List (α × ℤ)) :
    splitBlocks ((u, k) :: (v, k') :: rest) =
      match splitBlocks ((v, k') :: rest) with
      | [] => [[(u, k)]]
      | b :: bs => if k = k' then ((u, k) :: b) :: bs else [(u, k)] :: b :: bs := rfl

private theorem splitBlocks_flatten {α : Type*} : ∀ l : List (α × ℤ),
    (splitBlocks l).flatten = l
  | [] => rfl
  | [(u, k)] => by simp [splitBlocks]
  | (u, k) :: (v, k') :: rest => by
    have ih := splitBlocks_flatten ((v, k') :: rest)
    rw [splitBlocks_cons_cons]
    cases h : splitBlocks ((v, k') :: rest) with
    | nil => rw [h] at ih; simp at ih
    | cons b bs =>
      rw [h] at ih
      split_ifs <;> simpa [List.flatten_cons] using ih

private theorem splitBlocks_nonempty {α : Type*} : ∀ l : List (α × ℤ),
    ∀ b ∈ splitBlocks l, b ≠ []
  | [] => by simp [splitBlocks]
  | [(u, k)] => by simp [splitBlocks]
  | (u, k) :: (v, k') :: rest => by
    have ih := splitBlocks_nonempty ((v, k') :: rest)
    rw [splitBlocks_cons_cons]
    cases h : splitBlocks ((v, k') :: rest) with
    | nil => simp
    | cons b bs =>
      split_ifs
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp
        · exact ih t (by rw [h]; exact List.mem_cons_of_mem b ht)
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht1 | ht2
        · simp
        · rw [ht1]; exact ih b (by rw [h]; exact List.mem_cons_self)
        · exact ih t (by rw [h]; exact List.mem_cons_of_mem b ht2)

private theorem splitBlocks_head {α : Type*} : ∀ l : List (α × ℤ),
    match l, splitBlocks l with
    | [], [] => True
    | x :: _, (y :: _) :: _ => y = x
    | _, _ => False
  | [] => trivial
  | [(_, _)] => rfl
  | (u, k) :: (v, k') :: rest => by
    have ih := splitBlocks_head ((v, k') :: rest)
    rw [splitBlocks_cons_cons]
    cases h : splitBlocks ((v, k') :: rest) with
    | nil => simp [h] at ih
    | cons b bs =>
      cases b with
      | nil => simp [h] at ih
      | cons w ws => split_ifs <;> rfl

private theorem splitBlocks_same_key {α : Type*} : ∀ l : List (α × ℤ),
    ∀ b ∈ splitBlocks l, ∀ p ∈ b, ∀ q ∈ b, p.2 = q.2
  | [] => by simp [splitBlocks]
  | [(u, k)] => by
    intro b hb p hp q hq
    simp only [splitBlocks, List.mem_singleton] at hb
    subst hb
    simp only [List.mem_singleton] at hp hq; rw [hp, hq]
  | (u, k) :: (v, k') :: rest => by
    have ih := splitBlocks_same_key ((v, k') :: rest)
    have hhd := splitBlocks_head ((v, k') :: rest)
    rw [splitBlocks_cons_cons]
    cases h : splitBlocks ((v, k') :: rest) with
    | nil => simp [h] at hhd
    | cons b bs =>
      cases b with
      | nil => simp [h] at hhd
      | cons w ws =>
        rw [h] at hhd ih
        dsimp only at hhd
        subst hhd
        split_ifs with heq
        · intro t ht p hp q hq
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · rcases List.mem_cons.mp hp with rfl | hp' <;>
              rcases List.mem_cons.mp hq with rfl | hq'
            · rfl
            · exact heq.trans (ih ((v, k') :: ws) List.mem_cons_self (v, k') List.mem_cons_self
                q hq')
            · exact (ih ((v, k') :: ws) List.mem_cons_self p hp'
                (v, k') List.mem_cons_self).trans heq.symm
            · exact ih ((v, k') :: ws) List.mem_cons_self p hp' q hq'
          · exact ih t (List.mem_cons_of_mem _ ht) p hp q hq
        · intro t ht p hp q hq
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht1 | ht2
          · simp only [List.mem_singleton] at hp hq; rw [hp, hq]
          · rw [ht1] at hp hq; exact ih ((v, k') :: ws) List.mem_cons_self p hp q hq
          · exact ih t (List.mem_cons_of_mem _ ht2) p hp q hq

private theorem solCost_splitBlocks_le (I : CVRPInstance) {α : Type*} (term : α → ℕ) :
    ∀ l : List (α × ℤ),
      solCost I ((splitBlocks l).map fun b => b.map fun p => term p.1) ≤
        tourCost I (l.map fun p => term p.1) +
          (l.consecutivePairs.map fun e =>
            if e.1.2 = e.2.2 then 0 else 2 * dist (I.posNat (term e.1.1)) I.depot).sum
  | [] => by simp [splitBlocks, tourCost_nil]
  | [(u, k)] => by simp [splitBlocks, solCost_cons, List.consecutivePairs]
  | (u, k) :: (v, k') :: rest => by
    have ih := solCost_splitBlocks_le I term ((v, k') :: rest)
    have hhd := splitBlocks_head ((v, k') :: rest)
    rw [splitBlocks_cons_cons]
    cases h : splitBlocks ((v, k') :: rest) with
    | nil => simp [h] at hhd
    | cons b bs =>
      cases b with
      | nil => simp [h] at hhd
      | cons w ws =>
        rw [h] at hhd ih
        dsimp only at hhd ⊢
        subst hhd
        have hcp : ((u, k) :: (v, k') :: rest).consecutivePairs =
            ((u, k), (v, k')) :: ((v, k') :: rest).consecutivePairs := rfl
        rw [hcp]
        simp only [List.map_cons, List.sum_cons]
        have htour_step :
            tourCost I (term u :: term v :: rest.map fun p => term p.1) =
              dist I.depot (I.posNat (term u)) + dist (I.posNat (term u)) (I.posNat (term v)) +
                (tourCost I (term v :: rest.map fun p => term p.1) -
                  dist I.depot (I.posNat (term v))) := by
          simp only [tourCost_eq, List.map_cons, tourCostPoints_cons, walkCostPoints_cons]
          ring
        have htour_b :
            tourCost I (term u :: term v :: ws.map fun p => term p.1) =
              dist I.depot (I.posNat (term u)) + dist (I.posNat (term u)) (I.posNat (term v)) +
                (tourCost I (term v :: ws.map fun p => term p.1) -
                  dist I.depot (I.posNat (term v))) := by
          simp only [tourCost_eq, List.map_cons, tourCostPoints_cons, walkCostPoints_cons]
          ring
        split_ifs with heq
        · simp only [List.map_cons, solCost_cons] at ih ⊢
          linarith [htour_step, htour_b]
        · simp only [List.map_cons, List.map_nil, solCost_cons] at ih ⊢
          have hsing : tourCost I [term u] = 2 * dist (I.posNat (term u)) I.depot :=
            tourCost_singleton I (term u)
          have htri : dist I.depot (I.posNat (term v)) ≤
              dist I.depot (I.posNat (term u)) + dist (I.posNat (term u)) (I.posNat (term v)) :=
            dist_triangle _ _ _
          have hcomm : dist I.depot (I.posNat (term u)) = dist (I.posNat (term u)) I.depot :=
            dist_comm _ _
          linarith [htour_step, hsing, htri, hcomm, ih]

/-- Fractional part modulo `1/2`: `fracHalf x := x - ⌊2 * x⌋ / 2 ∈ [0, 1/2)`. -/
private noncomputable def fracHalf (x : ℝ) : ℝ :=
  x - (⌊2 * x⌋ : ℝ) / 2

private theorem fracHalf_nonneg (x : ℝ) : 0 ≤ fracHalf x := by
  unfold fracHalf
  linarith [Int.floor_le (2 * x)]

private theorem fracHalf_lt (x : ℝ) : fracHalf x < 1 / 2 := by
  unfold fracHalf
  linarith [Int.lt_floor_add_one (2 * x)]

/-- For `0 ≤ b - a < 1/2` and `θ ∈ [0, 1/2)` away from `fracHalf a` and `fracHalf b`,
`⌊2*(a - θ)⌋ ≠ ⌊2*(b - θ)⌋` holds precisely when `θ` lies in the cyclic open arc from
`fracHalf a` to `fracHalf b` modulo `1/2`. -/
private theorem floor_shift_ne_iff {a b θ : ℝ} (hab : a ≤ b) (hba : b - a < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) (hneA : θ ≠ fracHalf a) (hneB : θ ≠ fracHalf b) :
    ⌊2 * (a - θ)⌋ ≠ ⌊2 * (b - θ)⌋ ↔
      (if fracHalf a ≤ fracHalf b then fracHalf a < θ ∧ θ < fracHalf b
       else fracHalf a < θ ∨ θ < fracHalf b) := by
  have hfloor : ∀ x : ℝ, θ ≠ fracHalf x →
      ⌊2 * (x - θ)⌋ = if θ < fracHalf x then ⌊2 * x⌋ else ⌊2 * x⌋ - 1 := by
    intro x hne
    have hdecomp : 2 * (x - θ) = (⌊2 * x⌋ : ℝ) + 2 * (fracHalf x - θ) := by
      unfold fracHalf; ring
    have hf0 := fracHalf_nonneg x
    have hf1 := fracHalf_lt x
    split_ifs with hlt
    · rw [Int.floor_eq_iff, hdecomp]
      constructor <;> linarith
    · have hgt : fracHalf x < θ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      rw [Int.floor_eq_iff, hdecomp]
      push_cast
      constructor <;> linarith
  rw [hfloor a hneA, hfloor b hneB]
  have h2a_le : ⌊2 * a⌋ ≤ ⌊2 * b⌋ := Int.floor_mono (by linarith)
  have h2b_le : ⌊2 * b⌋ ≤ ⌊2 * a⌋ + 1 := by
    have : 2 * b < (⌊2 * a⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one (2 * a)]
    have hlt : ⌊2 * b⌋ < ⌊2 * a⌋ + 2 := Int.floor_lt.mpr (by exact_mod_cast this)
    omega
  have hdiff : 2 * (b - a) = ((⌊2 * b⌋ - ⌊2 * a⌋ : ℤ) : ℝ) + 2 * (fracHalf b - fracHalf a) := by
    unfold fracHalf; push_cast; ring
  by_cases heq : ⌊2 * b⌋ = ⌊2 * a⌋
  · have hle : fracHalf a ≤ fracHalf b := by
      rw [heq, sub_self] at hdiff; push_cast at hdiff; linarith
    simp only [heq, hle, ↓reduceIte]
    by_cases h1 : θ < fracHalf a <;> by_cases h2 : θ < fracHalf b <;>
      (conv_lhs => simp only [h1, h2, ↓reduceIte])
    · exact ⟨fun h => absurd rfl h, fun ⟨h3, _⟩ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun ⟨h3, _⟩ => by linarith⟩
    · exact ⟨fun _ => ⟨lt_of_le_of_ne (not_lt.mp h1) hneA.symm, h2⟩, fun _ => by omega⟩
    · exact ⟨fun h => absurd rfl h, fun ⟨_, h4⟩ => by linarith⟩
  · have hsucc : ⌊2 * b⌋ = ⌊2 * a⌋ + 1 := by omega
    rw [hsucc] at hdiff
    have hsub : ((⌊2 * a⌋ + 1 - ⌊2 * a⌋ : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub] at hdiff
    have hgt : fracHalf b < fracHalf a := by linarith
    have hnotle : ¬ fracHalf a ≤ fracHalf b := not_le.mpr hgt
    simp only [hsucc, hnotle, ↓reduceIte]
    by_cases h1 : θ < fracHalf a <;> by_cases h2 : θ < fracHalf b <;>
      (conv_lhs => simp only [h1, h2, ↓reduceIte])
    · exact ⟨fun _ => Or.inr h2, fun _ => by omega⟩
    · exact ⟨fun _ => by omega, fun hor => by rcases hor with h3 | h3 <;> linarith⟩
    · exact ⟨fun _ => Or.inl (lt_of_le_of_ne (not_lt.mp h1) hneA.symm), fun _ => by omega⟩
    · exact ⟨fun _ => Or.inl (lt_of_le_of_ne (not_lt.mp h1) hneA.symm), fun _ => by omega⟩

/-- Telescoping sum of `(q - p)` over consecutive pairs of a list starting at `x₀` and
ending at `x₁`. -/
private theorem sum_consecutivePairs_sub :
    ∀ (l : List ℝ) (x₀ x₁ : ℝ), l.head? = some x₀ → l.getLast? = some x₁ →
      (l.consecutivePairs.map fun e => e.2 - e.1).sum = x₁ - x₀
  | [], _, _, h, _ => by simp at h
  | [x], x₀, x₁, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    simp only [List.getLast?_singleton, Option.some.injEq] at h2
    subst h1; subst h2
    simp [List.consecutivePairs]
  | x :: y :: rest, x₀, x₁, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have ih := sum_consecutivePairs_sub (y :: rest) y x₁ rfl
      (by simpa [List.getLast?_cons_cons] using h2)
    have hcp : (x :: y :: rest).consecutivePairs = (x, y) :: (y :: rest).consecutivePairs := rfl
    rw [hcp, List.map_cons, List.sum_cons, ih]
    ring

/-- Every consecutive pair `(p, q)` of a sorted list satisfies `p ≤ q`. -/
private theorem consecutivePairs_le_of_pairwise :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → ∀ e ∈ l.consecutivePairs, e.1 ≤ e.2
  | [], _, _, he => by simp [List.consecutivePairs] at he
  | [_], _, _, he => by simp [List.consecutivePairs] at he
  | x :: y :: rest, hpw, e, he => by
    have hcp : (x :: y :: rest).consecutivePairs = (x, y) :: (y :: rest).consecutivePairs := rfl
    rw [hcp, List.mem_cons] at he
    rcases he with rfl | he'
    · exact (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    · exact consecutivePairs_le_of_pairwise (List.pairwise_cons.mp hpw).2 e he'

/-- On a sorted list `pts` containing both `u` and `v` (`u ≤ v`), the sum of lengths of
consecutive intervals `(p, q)` with `u ≤ p` and `q ≤ v` equals `v - u`. -/
private theorem sum_consecutivePairs_interval_eq :
    ∀ (pts : List ℝ), pts.Pairwise (· ≤ ·) → ∀ {u v : ℝ}, u ∈ pts → v ∈ pts → u ≤ v →
      (pts.consecutivePairs.map fun e =>
        if u ≤ e.1 ∧ e.2 ≤ v then e.2 - e.1 else 0).sum = v - u
  | [], _, _, _, hu, _, _ => by simp at hu
  | [x], _, u, v, hu, hv, _ => by
    simp only [List.mem_singleton] at hu hv; subst hu; subst hv
    simp [List.consecutivePairs]
  | x :: y :: rest, hpw, u, v, hu, hv, huv => by
    have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' : (y :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
    have hcp : (x :: y :: rest).consecutivePairs = (x, y) :: (y :: rest).consecutivePairs := rfl
    rw [hcp, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with hux | hu'
    · subst x
      rcases List.mem_cons.mp hv with hvx | hv'
      · subst v
        have hrest :
            ((y :: rest).consecutivePairs.map fun e =>
              if u ≤ e.1 ∧ e.2 ≤ u then e.2 - e.1 else 0).sum = 0 := by
          refine List.sum_eq_zero fun r hr => ?_
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
          split_ifs with h
          · linarith [h.1, h.2, consecutivePairs_le_of_pairwise hpw' e he]
          · rfl
        rw [hrest, add_zero, sub_self]
        split_ifs with h <;> linarith [hxy]
      · have hy_le_v : y ≤ v := by
          rcases List.mem_cons.mp hv' with hyv | hv''
          · exact le_of_eq hyv.symm
          · exact (List.pairwise_cons.mp hpw').1 v hv''
        have ih := sum_consecutivePairs_interval_eq (y :: rest) hpw' List.mem_cons_self hv' hy_le_v
        have hcongr :
            ((y :: rest).consecutivePairs.map fun e =>
              if u ≤ e.1 ∧ e.2 ≤ v then e.2 - e.1 else 0) =
            ((y :: rest).consecutivePairs.map fun e =>
              if y ≤ e.1 ∧ e.2 ≤ v then e.2 - e.1 else 0) := by
          refine List.map_congr_left fun e he => ?_
          have hy_le_e1 : y ≤ e.1 := by
            have hmem1 : e.1 ∈ y :: rest := (mem_of_mem_consecutivePairs he).1
            rcases List.mem_cons.mp hmem1 with h1 | h1
            · exact le_of_eq h1.symm
            · exact (List.pairwise_cons.mp hpw').1 e.1 h1
          have hiff : (u ≤ e.1 ∧ e.2 ≤ v) ↔ (y ≤ e.1 ∧ e.2 ≤ v) :=
            ⟨fun h => ⟨hy_le_e1, h.2⟩, fun h => ⟨hxy.trans h.1, h.2⟩⟩
          simp [hiff]
        rw [hcongr, ih]
        simp only [le_refl, hy_le_v, and_self, ↓reduceIte]
        ring
    · rcases List.mem_cons.mp hv with hvx | hv'
      · subst hvx
        have hy_le_u : y ≤ u := by
          rcases List.mem_cons.mp hu' with hyu | hu''
          · exact le_of_eq hyu.symm
          · exact (List.pairwise_cons.mp hpw').1 u hu''
        have hux : u = v := le_antisymm huv (hxy.trans hy_le_u)
        subst hux
        have hrest :
            ((y :: rest).consecutivePairs.map fun e =>
              if u ≤ e.1 ∧ e.2 ≤ u then e.2 - e.1 else 0).sum = 0 := by
          refine List.sum_eq_zero fun r hr => ?_
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
          split_ifs with h
          · linarith [h.1, h.2, consecutivePairs_le_of_pairwise hpw' e he]
          · rfl
        rw [hrest, add_zero, sub_self]
        split_ifs with h <;> linarith [hxy, hy_le_u]
      · have ih := sum_consecutivePairs_interval_eq (y :: rest) hpw' hu' hv' huv
        have hy_le_u : y ≤ u := by
          rcases List.mem_cons.mp hu' with hyu | hu''
          · exact le_of_eq hyu.symm
          · exact (List.pairwise_cons.mp hpw').1 u hu''
        by_cases hxy_lt : x < y
        · have hnot : ¬ (u ≤ x ∧ y ≤ v) := fun h => by linarith
          simp [hnot, ih]
        · have hxy_eq : x = y := le_antisymm hxy (not_lt.mp hxy_lt)
          rw [hxy_eq]
          split_ifs <;> linarith

/-- In a sorted list `pts`, no element of `pts` lies strictly between `e.1` and `e.2` for any
consecutive pair `e ∈ pts.consecutivePairs`. -/
private theorem not_between_consecutivePairs :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → ∀ e ∈ l.consecutivePairs,
      ∀ z ∈ l, ¬ (e.1 < z ∧ z < e.2)
  | [], _, _, he, _, _ => by simp [List.consecutivePairs] at he
  | [_], _, _, he, _, _ => by simp [List.consecutivePairs] at he
  | x :: y :: rest, hpw, e, he, z, hz => by
    have hcp : (x :: y :: rest).consecutivePairs = (x, y) :: (y :: rest).consecutivePairs := rfl
    rw [hcp, List.mem_cons] at he
    have hpw' := (List.pairwise_cons.mp hpw).2
    rcases he with rfl | he'
    · rcases List.mem_cons.mp hz with rfl | hz1
      · intro h; linarith
      · rcases List.mem_cons.mp hz1 with rfl | hz'
        · intro h; linarith
        · have hyz : y ≤ z := (List.pairwise_cons.mp hpw').1 z hz'
          intro h; linarith
    · rcases List.mem_cons.mp hz with hzx | hz'
      · have hxe1 : x ≤ e.1 := (List.pairwise_cons.mp hpw).1 e.1
          (mem_of_mem_consecutivePairs he').1
        intro h; linarith
      · exact not_between_consecutivePairs hpw' e he' z hz'

end RadProof

/-- **Iterated Tour Partitioning / Radial Lemma** (Lemma 5, `main.tex:301-304`; Altinkemer and
Gavish, 1987; Blauth, Traub, and Vygen, 2021): Given any CVRP instance `I` and a traveling
salesman tour `t_TSP` visiting every terminal once (`t_TSP.Perm (List.range I.n)`), there exists
a feasible solution `S` of cost at most
`tourCost I t_TSP + ∑ v : Fin I.n, 4 * I.depotDist v * I.demand v`. -/
theorem lem_rad (I : CVRPInstance) {t_TSP : List ℕ} (ht : t_TSP.Perm (List.range I.n)) :
    ∃ S : CVRPSolution, Feasible I S ∧
      solCost I S ≤ tourCost I t_TSP + ∑ v : Fin I.n, 4 * I.depotDist v * I.demand v := by
  classical
  let isHalf : ℕ → Bool := fun i => decide (1 / 2 ≤ I.demandNat i)
  let big : List ℕ := t_TSP.filter isHalf
  let small : List ℕ := t_TSP.filter fun i => !isHalf i
  have hperm_split : (big ++ small).Perm t_TSP :=
    perm_filter_append_filter_not isHalf t_TSP
  let S_big : CVRPSolution := big.map fun i => [i]
  have hbig_cost :
      solCost I S_big ≤ (big.map fun i => 4 * dist (I.posNat i) I.depot * I.demandNat i).sum := by
    have hstep : ∀ i ∈ big, tourCost I [i] ≤ 4 * dist (I.posNat i) I.depot * I.demandNat i := by
      intro i hi
      have hge : (1 : ℝ) / 2 ≤ I.demandNat i := of_decide_eq_true (List.mem_filter.mp hi).2
      rw [tourCost_singleton]
      have hd : 0 ≤ dist (I.posNat i) I.depot := dist_nonneg
      nlinarith
    simp only [S_big, solCost_eq, List.map_map]
    exact List.sum_le_sum fun i hi => hstep i hi
  have hsmall_sub : small.Sublist t_TSP := List.filter_sublist
  have hsmall_cost : tourCost I small ≤ tourCost I t_TSP := by
    rw [tourCost_eq, tourCost_eq]
    exact tourCostPoints_sublist_le (hsmall_sub.map I.posNat)
  have hsmall_lt : ∀ i ∈ small, I.demandNat i < 1 / 2 := by
    intro i hi
    have h := (List.mem_filter.mp hi).2
    simp only [isHalf, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h
    exact h
  let m := small.length
  let D : ℕ → ℝ := fun k => ((small.take k).map I.demandNat).sum
  have hD_step : ∀ k : ℕ, (hk : k < m) → D (k + 1) = D k + I.demandNat small[k] := by
    intro k hk
    simp only [D, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hD_mono : ∀ k₁ k₂, k₁ ≤ k₂ → D k₁ ≤ D k₂ := by
    intro k₁ k₂ hle
    have htake : small.take k₂ = small.take k₁ ++ (small.drop k₁).take (k₂ - k₁) := by
      have := List.take_add (l := small) (i := k₁) (j := k₂ - k₁)
      have hk : k₁ + (k₂ - k₁) = k₂ := by omega
      rwa [hk] at this
    simp only [D, htake, List.map_append, List.sum_append]
    have hnonneg : 0 ≤ (((small.drop k₁).take (k₂ - k₁)).map I.demandNat).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg i
    linarith
  let keyed (θ : ℝ) : List (ℕ × ℤ) :=
    (List.range m).map fun k => (k, ⌊2 * (D k - θ)⌋)
  let S_small (θ : ℝ) : CVRPSolution :=
    (splitBlocks (keyed θ)).map fun b => b.map fun p => small.getD p.1 0
  have hS_small_nonempty : ∀ θ, ∀ t ∈ S_small θ, t ≠ [] := by
    intro θ t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    intro hnil
    exact splitBlocks_nonempty (keyed θ) b hb (List.map_eq_nil_iff.mp hnil)
  have hS_small_flatten : ∀ θ, (S_small θ).flatten = small := by
    intro θ
    have hf : ((splitBlocks (keyed θ)).map fun b => b.map fun p => small.getD p.1 0).flatten =
        (splitBlocks (keyed θ)).flatten.map fun p => small.getD p.1 0 := by
      induction (splitBlocks (keyed θ)) with
      | nil => rfl
      | cons b bs ih => simp [List.flatten_cons, List.map_append]
    rw [hf, splitBlocks_flatten]
    simp only [keyed, List.map_map]
    apply List.ext_getElem
    · simp [m]
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, Function.comp_def]
      exact getD_eq_get small 0 h1
  have hS_small_cap : ∀ θ, ∀ t ∈ S_small θ, tourDemand I t ≤ 1 := by
    intro θ t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    have hb_ne : b ≠ [] := splitBlocks_nonempty (keyed θ) b hb
    have hb_sub : b.Sublist (keyed θ) := by
      have hfl := splitBlocks_flatten (keyed θ)
      obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hb
      rw [hL, List.flatten_append, List.flatten_cons] at hfl
      rw [← hfl]
      exact (List.sublist_append_left b L₂.flatten).trans (List.sublist_append_right _ _)
    let idxs := b.map Prod.fst
    have hidxs_sub : idxs.Sublist (List.range m) := by
      have := hb_sub.map Prod.fst
      simpa [idxs, keyed, List.map_map, Function.comp_def] using this
    have hidxs_ne : idxs ≠ [] := fun hnil => hb_ne (List.map_eq_nil_iff.mp hnil)
    have hidxs_sorted : idxs.Pairwise (· < ·) :=
      List.pairwise_lt_range.sublist hidxs_sub
    let a := idxs.head hidxs_ne
    let c := idxs.getLast hidxs_ne
    have ha_mem : a ∈ idxs := List.head_mem hidxs_ne
    have hc_mem : c ∈ idxs := List.getLast_mem hidxs_ne
    have ha_lt : a < m := List.mem_range.mp (hidxs_sub.subset ha_mem)
    have hc_lt : c < m := List.mem_range.mp (hidxs_sub.subset hc_mem)
    have hac : a ≤ c := by
      have hhead : idxs = a :: idxs.tail := (List.cons_head_tail hidxs_ne).symm
      rw [hhead] at hidxs_sorted
      have hcm : c ∈ a :: idxs.tail := hhead ▸ hc_mem
      rcases List.mem_cons.mp hcm with hca | hct
      · exact le_of_eq hca.symm
      · exact le_of_lt ((List.pairwise_cons.mp hidxs_sorted).1 c hct)
    have hbounds : ∀ k ∈ idxs, a ≤ k ∧ k ≤ c := by
      intro k hk
      constructor
      · have hhead : idxs = a :: idxs.tail := (List.cons_head_tail hidxs_ne).symm
        rw [hhead] at hidxs_sorted
        have hkm : k ∈ a :: idxs.tail := hhead ▸ hk
        rcases List.mem_cons.mp hkm with hka | hkt
        · exact le_of_eq hka.symm
        · exact le_of_lt ((List.pairwise_cons.mp hidxs_sorted).1 k hkt)
      · have hlast : idxs = idxs.dropLast ++ [c] := (List.dropLast_append_getLast hidxs_ne).symm
        rw [hlast] at hidxs_sorted
        have hkm : k ∈ idxs.dropLast ++ [c] := hlast ▸ hk
        rcases List.mem_append.mp hkm with hkd | hkc
        · exact le_of_lt
            ((List.pairwise_append.mp hidxs_sorted).2.2 k hkd c (List.mem_singleton_self c))
        · simp only [List.mem_singleton] at hkc; exact le_of_eq hkc
    have hkey_eq : ⌊2 * (D a - θ)⌋ = ⌊2 * (D c - θ)⌋ := by
      obtain ⟨pa, hpa, hpa_eq⟩ := List.mem_map.mp ha_mem
      obtain ⟨pc, hpc, hpc_eq⟩ := List.mem_map.mp hc_mem
      obtain ⟨ka, _, hka⟩ := List.mem_map.mp (hb_sub.subset hpa)
      obtain ⟨kc, _, hkc⟩ := List.mem_map.mp (hb_sub.subset hpc)
      have hsame := splitBlocks_same_key (keyed θ) b hb pa hpa pc hpc
      rw [← hka] at hpa_eq hsame
      rw [← hkc] at hpc_eq hsame
      dsimp only at hpa_eq hpc_eq hsame
      rw [← hpa_eq, ← hpc_eq]
      exact hsame
    have hDc_Da : D c - D a < 1 / 2 := by
      have h1 : (⌊2 * (D a - θ)⌋ : ℝ) ≤ 2 * (D a - θ) := Int.floor_le _
      have h2 : 2 * (D c - θ) < (⌊2 * (D c - θ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [← hkey_eq] at h2
      linarith
    have hidxs_sub_Icc : idxs.Sublist (List.range' a (c - a + 1)) := by
      have hsub_range : ∀ (len a₀ : ℕ) (l : List ℕ), c - a₀ + 1 = len → a₀ ≤ c →
          l.Pairwise (· < ·) → (∀ k ∈ l, a₀ ≤ k ∧ k ≤ c) → l.Sublist (List.range' a₀ len) := by
        intro len
        induction len with
        | zero => intro a₀ l hlen hac₀; omega
        | succ len ih =>
          intro a₀ l hlen hac₀ hpw hbd
          rw [List.range'_succ]
          cases l with
          | nil => exact List.nil_sublist _
          | cons x xs =>
            have hx := hbd x List.mem_cons_self
            by_cases hxa : x = a₀
            · subst hxa
              apply List.Sublist.cons_cons
              by_cases hlen0 : len = 0
              · cases xs with
                | nil => exact List.nil_sublist _
                | cons y ys =>
                  have hxy := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
                  have hy := hbd y (List.mem_cons_of_mem _ List.mem_cons_self)
                  omega
              · exact ih (x + 1) xs (by omega) (by omega) (List.pairwise_cons.mp hpw).2 fun k hk =>
                  ⟨(List.pairwise_cons.mp hpw).1 k hk, (hbd k (List.mem_cons_of_mem _ hk)).2⟩
            · apply List.Sublist.cons
              by_cases hlen0 : len = 0
              · omega
              · exact ih (a₀ + 1) (x :: xs) (by omega) (by omega) hpw fun k hk =>
                  ⟨by
                    have h := hbd k hk
                    rcases List.mem_cons.mp hk with rfl | hk'
                    · omega
                    · have hxk := (List.pairwise_cons.mp hpw).1 k hk'; omega,
                   (hbd k hk).2⟩
      exact hsub_range (c - a + 1) a idxs rfl hac hidxs_sorted hbounds
    have hsum_range' :
        ((List.range' a (c - a + 1)).map fun k => I.demandNat (small.getD k 0)).sum =
          D (c + 1) - D a := by
      have hsplit_take : small.take (c + 1) =
          small.take a ++ (List.range' a (c - a + 1)).map fun k => small.getD k 0 := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          by_cases hia : i < a
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega)]
            have hlt : i < m := by simp at h1; omega
            have hlen_ta : (small.take a).length = a := by simp; omega
            simp only [hlen_ta, List.getElem_take, List.getElem_map, List.getElem_range']
            have ha_add : a + 1 * (i - a) = i := by omega
            rw [ha_add]
            exact (getD_eq_get small 0 hlt).symm
      simp only [D, hsplit_take, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      ring
    have hdem_le : tourDemand I (b.map fun p => small.getD p.1 0) ≤ D (c + 1) - D a := by
      rw [tourDemand_eq, List.map_map]
      have heq : (b.map (I.demandNat ∘ fun p => small.getD p.1 0)) =
          (idxs.map fun k => I.demandNat (small.getD k 0)) := by
        simp [idxs, List.map_map, Function.comp_def]
      rw [heq, ← hsum_range']
      exact (hidxs_sub_Icc.map fun k => I.demandNat (small.getD k 0)).sum_le_sum fun r hr => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg _
    have hdem_c : I.demandNat small[c] < 1 / 2 := hsmall_lt small[c] (List.getElem_mem _)
    rw [hD_step c hc_lt] at hdem_le
    linarith
  -- Finite breakpoint averaging over `[0, 1/2)`!
  have hex_theta : ∃ θ : ℝ,
      solCost I (S_small θ) ≤
        tourCost I small +
          (small.map fun i => 4 * dist (I.posNat i) I.depot * I.demandNat i).sum := by
    let rawPts : List ℝ := 0 :: (1 / 2) :: (List.range (m + 1)).map fun k => fracHalf (D k)
    let pts : List ℝ := rawPts.mergeSort (· ≤ ·)
    have hpts_perm : pts.Perm rawPts := List.mergeSort_perm rawPts (· ≤ ·)
    have hpts_pw : pts.Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
        (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b => by rcases le_total a b with h | h <;> simp [h])
        rawPts).imp (fun h => of_decide_eq_true h)
    have hpts_mem_range : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 1 / 2 := by
      intro x hx
      have hx' := hpts_perm.subset hx
      simp only [rawPts, List.mem_cons, List.mem_map, List.mem_range] at hx'
      rcases hx' with rfl | rfl | ⟨k, _, rfl⟩
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
      · exact ⟨fracHalf_nonneg _, (fracHalf_lt _).le⟩
    have h0_mem : (0 : ℝ) ∈ pts := hpts_perm.symm.subset (by simp [rawPts])
    have hhalf_mem : ((1 : ℝ) / 2) ∈ pts := hpts_perm.symm.subset (by simp [rawPts])
    have hpts_ne : pts ≠ [] := List.ne_nil_of_mem h0_mem
    have hpts_head : pts.head? = some 0 := by
      cases hp : pts with
      | nil => exact absurd hp hpts_ne
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq]
        have hx0 : 0 ≤ x := (hpts_mem_range x (by rw [hp]; simp)).1
        have h0in : (0 : ℝ) ∈ x :: xs := hp ▸ h0_mem
        rcases List.mem_cons.mp h0in with rfl | h0xs
        · rfl
        · have hxle : x ≤ 0 := (List.pairwise_cons.mp (hp ▸ hpts_pw)).1 0 h0xs
          linarith
    have hpts_last : pts.getLast? = some (1 / 2) := by
      have hlast_eq := List.dropLast_append_getLast hpts_ne
      set x := pts.getLast hpts_ne
      rw [List.getLast?_eq_some_getLast hpts_ne, Option.some.injEq]
      have hx1 : x ≤ 1 / 2 := (hpts_mem_range x (List.getLast_mem hpts_ne)).2
      have hh_in : (1 / 2 : ℝ) ∈ pts.dropLast ++ [x] := hlast_eq.symm ▸ hhalf_mem
      rcases List.mem_append.mp hh_in with hd | hs
      · have hpw_app := List.pairwise_append.mp (hlast_eq ▸ hpts_pw)
        have hle : 1 / 2 ≤ x := hpw_app.2.2 (1 / 2) hd x (List.mem_singleton_self x)
        linarith
      · simp only [List.mem_singleton] at hs; linarith
    have hsum_len : (pts.consecutivePairs.map fun e => e.2 - e.1).sum = 1 / 2 := by
      simpa using sum_consecutivePairs_sub pts 0 (1 / 2) hpts_head hpts_last
    let ind (k : ℕ) (θ : ℝ) : ℝ :=
      if ⌊2 * (D k - θ)⌋ = ⌊2 * (D (k + 1) - θ)⌋ then 0 else 1
    let w_k (k : ℕ) : ℝ := 2 * dist (I.posNat (small.getD k 0)) I.depot
    let extra (θ : ℝ) : ℝ :=
      ((List.range (m - 1)).map fun k => w_k k * ind k θ).sum
    have hextra_bound : ∀ θ, solCost I (S_small θ) ≤ tourCost I small + extra θ := by
      intro θ
      have hsplit_le := solCost_splitBlocks_le I (fun k => small.getD k 0) (keyed θ)
      have hmap_eq : ((keyed θ).map fun p => small.getD p.1 0) = small := by
        simp only [keyed, List.map_map]
        apply List.ext_getElem
        · simp [m]
        · intro i h1 h2
          simp only [List.length_map, List.length_range] at h1
          simp only [List.getElem_map, List.getElem_range, Function.comp_def]
          exact getD_eq_get small 0 h1
      rw [hmap_eq] at hsplit_le
      have hcp_eq :
          ((keyed θ).consecutivePairs.map fun e =>
            if e.1.2 = e.2.2 then 0 else 2 * dist (I.posNat (small.getD e.1.1 0)) I.depot).sum =
          extra θ := by
        have hcp_range : ∀ (n : ℕ) (g : ℕ → ℕ × ℤ),
            ((List.range n).map g).consecutivePairs =
              (List.range (n - 1)).map fun k => (g k, g (k + 1)) := by
          intro n g
          induction n with
          | zero => simp [List.consecutivePairs]
          | succ n ih =>
            cases n with
            | zero => simp [List.consecutivePairs]
            | succ n =>
              have htake : (List.range (n + 2)).map g =
                  (List.range (n + 1)).map g ++ [g (n + 1)] := by
                rw [List.range_succ, List.map_append, List.map_singleton]
              have hsplit_last : (List.range (n + 1)).map g =
                  (List.range n).map g ++ [g n] := by
                rw [List.range_succ, List.map_append, List.map_singleton]
              have hcp_app : ∀ (A : List (ℕ × ℤ)) (x y : ℕ × ℤ),
                  (A ++ [x, y]).consecutivePairs = (A ++ [x]).consecutivePairs ++ [(x, y)] := by
                intro A x y
                induction A with
                | nil => rfl
                | cons a as iha =>
                  cases as with
                  | nil => rfl
                  | cons b bs =>
                    change (a, b) :: ((b :: bs) ++ [x, y]).consecutivePairs =
                      (a, b) :: ((b :: bs) ++ [x]).consecutivePairs ++ [(x, y)]
                    rw [iha]
                    rfl
              have h1 : (List.range (n + 2)).map g =
                  (List.range n).map g ++ [g n, g (n + 1)] := by
                rw [htake, hsplit_last, List.append_assoc]; rfl
              rw [h1, hcp_app, ← hsplit_last, ih]
              have hsub1 : n + 2 - 1 = n + 1 := by omega
              have hsub2 : n + 1 - 1 = n := by omega
              rw [hsub1, hsub2, List.range_succ, List.map_append, List.map_singleton]
        change (((List.range m).map fun k => (k, ⌊2 * (D k - θ)⌋)).consecutivePairs.map _).sum = _
        rw [hcp_range, List.map_map]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_def, ind, w_k]
        split_ifs <;> ring
      rw [hcp_eq] at hsplit_le
      exact hsplit_le
    have hind_avg : ∀ k ∈ List.range (m - 1),
        (pts.consecutivePairs.map fun e => (e.2 - e.1) * ind k ((e.1 + e.2) / 2)).sum =
          I.demandNat (small.getD k 0) := by
      intro k hk
      have hk_lt : k < m := by simp at hk; omega
      have hget : small.getD k 0 = small[k] := getD_eq_get _ _ hk_lt
      rw [hget]
      have hab : D k ≤ D (k + 1) := hD_mono k (k + 1) (by omega)
      have hdiff : D (k + 1) - D k = I.demandNat small[k] := by
        rw [hD_step k hk_lt]; ring
      have hba : D (k + 1) - D k < 1 / 2 := by
        rw [hdiff]; exact hsmall_lt small[k] (List.getElem_mem _)
      let fa := fracHalf (D k)
      let fb := fracHalf (D (k + 1))
      have hfa_mem : fa ∈ pts := hpts_perm.symm.subset (by
        simp only [rawPts, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr (Or.inr ⟨k, by omega, rfl⟩))
      have hfb_mem : fb ∈ pts := hpts_perm.symm.subset (by
        simp only [rawPts, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr (Or.inr ⟨k + 1, by omega, rfl⟩))
      have hstep_eq : ∀ e ∈ pts.consecutivePairs,
          (e.2 - e.1) * ind k ((e.1 + e.2) / 2) =
            if fa ≤ fb then
              (if fa ≤ e.1 ∧ e.2 ≤ fb then e.2 - e.1 else 0)
            else
              (if fa ≤ e.1 ∧ e.2 ≤ 1 / 2 then e.2 - e.1 else 0) +
              (if 0 ≤ e.1 ∧ e.2 ≤ fb then e.2 - e.1 else 0) := by
        intro e he
        have he_le : e.1 ≤ e.2 := consecutivePairs_le_of_pairwise hpts_pw e he
        by_cases heq : e.1 = e.2
        · rw [heq]; simp
        · have hlt : e.1 < e.2 := lt_of_le_of_ne he_le heq
          let mid := (e.1 + e.2) / 2
          have hm1 : e.1 < mid := by dsimp [mid]; linarith
          have hm2 : mid < e.2 := by dsimp [mid]; linarith
          have he1_rng := hpts_mem_range e.1 (mem_of_mem_consecutivePairs he).1
          have he2_rng := hpts_mem_range e.2 (mem_of_mem_consecutivePairs he).2
          have hmid0 : 0 ≤ mid := by linarith [he1_rng.1, hm1]
          have hmid1 : mid < 1 / 2 := by linarith [he2_rng.2, hm2]
          have hneA : mid ≠ fa := fun h =>
            not_between_consecutivePairs hpts_pw e he fa hfa_mem ⟨h ▸ hm1, h ▸ hm2⟩
          have hneB : mid ≠ fb := fun h =>
            not_between_consecutivePairs hpts_pw e he fb hfb_mem ⟨h ▸ hm1, h ▸ hm2⟩
          have hiff := floor_shift_ne_iff hab hba hmid0 hmid1 hneA hneB
          have hfa_iff : fa < mid ↔ fa ≤ e.1 := by
            constructor
            · intro h
              by_contra hgt; push Not at hgt
              exact not_between_consecutivePairs hpts_pw e he fa hfa_mem ⟨hgt, h.trans hm2⟩
            · intro h; exact h.trans_lt hm1
          have hfb_iff : mid < fb ↔ e.2 ≤ fb := by
            constructor
            · intro h
              by_contra hgt; push Not at hgt
              exact not_between_consecutivePairs hpts_pw e he fb hfb_mem ⟨hm1.trans h, hgt⟩
            · intro h; exact hm2.trans_le h
          by_cases hfab : fa ≤ fb
          · have hfab' : fracHalf (D k) ≤ fracHalf (D (k + 1)) := hfab
            simp only [hfab', ↓reduceIte] at hiff
            simp only [hfab, ↓reduceIte]
            by_cases hcond : fa ≤ e.1 ∧ e.2 ≤ fb
            · have hne_fl : ⌊2 * (D k - mid)⌋ ≠ ⌊2 * (D (k + 1) - mid)⌋ :=
                hiff.mpr ⟨hfa_iff.mpr hcond.1, hfb_iff.mpr hcond.2⟩
              simp only [ind, mid, hne_fl, hcond, and_self, ↓reduceIte, mul_one]
            · have heq_fl : ⌊2 * (D k - mid)⌋ = ⌊2 * (D (k + 1) - mid)⌋ := by
                by_contra hne_fl
                have ⟨h1, h2⟩ := hiff.mp hne_fl
                exact hcond ⟨hfa_iff.mp h1, hfb_iff.mp h2⟩
              simp only [ind, mid, heq_fl, hcond, ↓reduceIte, mul_zero]
          · have hfab' : ¬ fracHalf (D k) ≤ fracHalf (D (k + 1)) := hfab
            simp only [hfab', ↓reduceIte] at hiff
            simp only [hfab, ↓reduceIte]
            have hfb_lt_fa : fb < fa := not_le.mp hfab
            have hdisj : ¬ ((fa ≤ e.1 ∧ e.2 ≤ 1 / 2) ∧ (0 ≤ e.1 ∧ e.2 ≤ fb)) := by
              intro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
            by_cases hc1 : fa ≤ e.1 ∧ e.2 ≤ 1 / 2
            · have hnc2 : ¬ (0 ≤ e.1 ∧ e.2 ≤ fb) := fun hc2 => hdisj ⟨hc1, hc2⟩
              have hne_fl : ⌊2 * (D k - mid)⌋ ≠ ⌊2 * (D (k + 1) - mid)⌋ :=
                hiff.mpr (Or.inl (hfa_iff.mpr hc1.1))
              simp only [ind, mid, hne_fl, hc1, hnc2, and_self, ↓reduceIte, mul_one, add_zero]
            · by_cases hc2 : 0 ≤ e.1 ∧ e.2 ≤ fb
              · have hne_fl : ⌊2 * (D k - mid)⌋ ≠ ⌊2 * (D (k + 1) - mid)⌋ :=
                  hiff.mpr (Or.inr (hfb_iff.mpr hc2.2))
                simp only [ind, mid, hne_fl, hc1, hc2, and_self, ↓reduceIte, mul_one, zero_add]
              · have heq_fl : ⌊2 * (D k - mid)⌋ = ⌊2 * (D (k + 1) - mid)⌋ := by
                  by_contra hne_fl
                  rcases hiff.mp hne_fl with h1 | h2
                  · exact hc1 ⟨hfa_iff.mp h1, he2_rng.2⟩
                  · exact hc2 ⟨he1_rng.1, hfb_iff.mp h2⟩
                simp only [ind, mid, heq_fl, hc1, hc2, ↓reduceIte, mul_zero, add_zero]
      rw [List.map_congr_left hstep_eq]
      have hdiff_frac :
          (if fa ≤ fb then fb - fa else (1 / 2 - fa) + fb) = I.demandNat small[k] := by
        rw [← hdiff]
        have h2a_le : ⌊2 * D k⌋ ≤ ⌊2 * D (k + 1)⌋ := Int.floor_mono (by linarith)
        have h2b_le : ⌊2 * D (k + 1)⌋ ≤ ⌊2 * D k⌋ + 1 := by
          have : 2 * D (k + 1) < (⌊2 * D k⌋ : ℝ) + 2 := by
            linarith [Int.lt_floor_add_one (2 * D k)]
          have hlt : ⌊2 * D (k + 1)⌋ < ⌊2 * D k⌋ + 2 := Int.floor_lt.mpr (by exact_mod_cast this)
          omega
        have hrel : 2 * (D (k + 1) - D k) =
            ((⌊2 * D (k + 1)⌋ - ⌊2 * D k⌋ : ℤ) : ℝ) + 2 * (fb - fa) := by
          simp only [fa, fb, fracHalf]; push_cast; ring
        by_cases hfl : ⌊2 * D (k + 1)⌋ = ⌊2 * D k⌋
        · have hle : fa ≤ fb := by rw [hfl, sub_self] at hrel; push_cast at hrel; linarith
          simp only [hle, ↓reduceIte]; rw [hfl, sub_self] at hrel; push_cast at hrel; linarith
        · have hsucc : ⌊2 * D (k + 1)⌋ = ⌊2 * D k⌋ + 1 := by omega
          rw [hsucc] at hrel
          have h1 : ((⌊2 * D k⌋ + 1 - ⌊2 * D k⌋ : ℤ) : ℝ) = 1 := by push_cast; ring
          rw [h1] at hrel
          have hnotle : ¬ fa ≤ fb := by push Not; linarith
          simp only [hnotle, ↓reduceIte]; linarith
      by_cases hfab : fa ≤ fb
      · simp only [hfab, ↓reduceIte] at hdiff_frac ⊢
        rw [sum_consecutivePairs_interval_eq pts hpts_pw hfa_mem hfb_mem hfab, hdiff_frac]
      · simp only [hfab, ↓reduceIte] at hdiff_frac ⊢
        have hsum_add :
            (pts.consecutivePairs.map fun e =>
              (if fa ≤ e.1 ∧ e.2 ≤ 1 / 2 then e.2 - e.1 else 0) +
              (if 0 ≤ e.1 ∧ e.2 ≤ fb then e.2 - e.1 else 0)).sum =
            (pts.consecutivePairs.map fun e =>
              if fa ≤ e.1 ∧ e.2 ≤ 1 / 2 then e.2 - e.1 else 0).sum +
            (pts.consecutivePairs.map fun e =>
              if 0 ≤ e.1 ∧ e.2 ≤ fb then e.2 - e.1 else 0).sum := by
          induction pts.consecutivePairs with
          | nil => simp
          | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hsum_add,
          sum_consecutivePairs_interval_eq pts hpts_pw hfa_mem hhalf_mem (fracHalf_lt _).le,
          sum_consecutivePairs_interval_eq pts hpts_pw h0_mem hfb_mem (fracHalf_nonneg _),
          sub_zero, hdiff_frac]
    have havg_sum :
        (pts.consecutivePairs.map fun e => (e.2 - e.1) * extra ((e.1 + e.2) / 2)).sum =
          ((List.range (m - 1)).map fun k => w_k k * I.demandNat (small.getD k 0)).sum := by
      have hswap : ∀ (L₁ : List (ℝ × ℝ)) (L₂ : List ℕ) (g : (ℝ × ℝ) → ℕ → ℝ),
          (L₁.map fun e => (L₂.map fun k => g e k).sum).sum =
            (L₂.map fun k => (L₁.map fun e => g e k).sum).sum := by
        intro L₁ L₂ g
        induction L₁ with
        | nil => simp
        | cons e es ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          clear ih
          induction L₂ with
          | nil => simp
          | cons k ks ih2 => simp only [List.map_cons, List.sum_cons]; linarith [ih2]
      calc
        (pts.consecutivePairs.map fun e => (e.2 - e.1) * extra ((e.1 + e.2) / 2)).sum
          = (pts.consecutivePairs.map fun e =>
              ((List.range (m - 1)).map fun k =>
                (e.2 - e.1) * (w_k k * ind k ((e.1 + e.2) / 2))).sum).sum := by
            congr 1
            refine List.map_congr_left fun e _ => ?_
            simp only [extra, List.sum_map_mul_left]
        _ = ((List.range (m - 1)).map fun k =>
              (pts.consecutivePairs.map fun e =>
                (e.2 - e.1) * (w_k k * ind k ((e.1 + e.2) / 2))).sum).sum :=
            hswap pts.consecutivePairs (List.range (m - 1)) _
        _ = ((List.range (m - 1)).map fun k => w_k k * I.demandNat (small.getD k 0)).sum := by
            congr 1
            refine List.map_congr_left fun k hk => ?_
            have hpull :
                (pts.consecutivePairs.map fun e =>
                  (e.2 - e.1) * (w_k k * ind k ((e.1 + e.2) / 2))).sum =
                w_k k * (pts.consecutivePairs.map fun e =>
                  (e.2 - e.1) * ind k ((e.1 + e.2) / 2)).sum := by
              rw [← List.sum_map_mul_left]
              congr 1
              refine List.map_congr_left fun e _ => by ring
            rw [hpull, hind_avg k hk]
    let B : ℝ := (small.map fun i => 4 * dist (I.posNat i) I.depot * I.demandNat i).sum
    have havg_le : (pts.consecutivePairs.map fun e =>
        (e.2 - e.1) * extra ((e.1 + e.2) / 2)).sum ≤ (1 / 2) * B := by
      rw [havg_sum]
      have hhalfB :
          (1 / 2) * B =
            ((List.range m).map fun k => w_k k * I.demandNat (small.getD k 0)).sum := by
        simp only [B, ← List.sum_map_mul_left]
        have hlist :
            (small.map fun i => (1 / 2) * (4 * dist (I.posNat i) I.depot * I.demandNat i)) =
            (List.range m).map fun k => w_k k * I.demandNat (small.getD k 0) := by
          apply List.ext_getElem
          · simp [m]
          · intro k h1 h2
            simp only [List.length_map] at h1
            simp only [List.getElem_map, List.getElem_range, getD_eq_get small 0 h1, w_k]
            ring
        rw [hlist]
      rw [hhalfB]
      have hsub : (List.range (m - 1)).Sublist (List.range m) :=
        List.range_sublist.mpr (Nat.sub_le m 1)
      exact (hsub.map fun k => w_k k * I.demandNat (small.getD k 0)).sum_le_sum fun r hr => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
        exact mul_nonneg (mul_nonneg (by norm_num) dist_nonneg) (I.demandNat_nonneg _)
    have hex_pair : ∃ e ∈ pts.consecutivePairs, extra ((e.1 + e.2) / 2) ≤ B := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ L : List (ℝ × ℝ), (∀ e ∈ L, 0 ≤ e.2 - e.1) →
          (∀ e ∈ L, B < extra ((e.1 + e.2) / 2)) →
          0 < (L.map fun e => e.2 - e.1).sum →
          (L.map fun e => e.2 - e.1).sum * B <
            (L.map fun e => (e.2 - e.1) * extra ((e.1 + e.2) / 2)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons e es ih =>
          intro hnn hgt hpos
          simp only [List.map_cons, List.sum_cons] at hpos ⊢
          have he0 := hnn e List.mem_cons_self
          have heB := hgt e List.mem_cons_self
          have hes_nn : 0 ≤ (es.map fun e => e.2 - e.1).sum :=
            List.sum_nonneg fun r hr => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
              exact hnn x (List.mem_cons_of_mem e hx)
          by_cases he_pos : 0 < e.2 - e.1
          · have h1 : (e.2 - e.1) * B < (e.2 - e.1) * extra ((e.1 + e.2) / 2) :=
              mul_lt_mul_of_pos_left heB he_pos
            have h2 : (es.map fun e => e.2 - e.1).sum * B ≤
                (es.map fun e => (e.2 - e.1) * extra ((e.1 + e.2) / 2)).sum := by
              rw [← List.sum_map_mul_right]
              exact List.sum_le_sum fun x hx =>
                mul_le_mul_of_nonneg_left (hgt x (List.mem_cons_of_mem e hx)).le
                  (hnn x (List.mem_cons_of_mem e hx))
            linarith
          · have he_zero : e.2 - e.1 = 0 := le_antisymm (not_lt.mp he_pos) he0
            have hih := ih (fun x hx => hnn x (List.mem_cons_of_mem e hx))
              (fun x hx => hgt x (List.mem_cons_of_mem e hx)) (by linarith)
            rw [he_zero]; linarith
      have hcontr := hstrict pts.consecutivePairs
        (fun e he => sub_nonneg.mpr (consecutivePairs_le_of_pairwise hpts_pw e he))
        hall (by rw [hsum_len]; norm_num)
      rw [hsum_len] at hcontr
      linarith
    obtain ⟨e, _, heB⟩ := hex_pair
    exact ⟨(e.1 + e.2) / 2, (hextra_bound _).trans (add_le_add_right heB _)⟩
  obtain ⟨θ, hθ_cost⟩ := hex_theta
  let S : CVRPSolution := S_big ++ S_small θ
  have hS_feas : Feasible I S := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [S, List.mem_append] at ht
      rcases ht with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; simp
      · exact hS_small_nonempty θ t h2
    · have hflat_big : S_big.flatten = big := by
        simp only [S_big]
        clear hbig_cost hS_small_flatten
        induction big with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [List.flatten_append, hflat_big, hS_small_flatten θ]
      exact hperm_split.trans ht
    · intro t ht
      simp only [S, List.mem_append] at ht
      rcases ht with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        rw [tourDemand_singleton]
        exact I.demandNat_le_one i
      · exact hS_small_cap θ t h2
  refine ⟨S, hS_feas, ?_⟩
  let g : ℕ → ℝ := fun i => 4 * dist (I.posNat i) I.depot * I.demandNat i
  have hsum_g : (big.map g).sum + (small.map g).sum =
      ∑ v : Fin I.n, 4 * I.depotDist v * I.demand v := by
    rw [← List.sum_append, ← List.map_append, ((hperm_split.trans ht).map g).sum_eq]
    have hrange_fin : ∀ {k : ℕ} (f1 : ℕ → ℝ) (f2 : Fin k → ℝ),
        (∀ i : Fin k, f1 i.1 = f2 i) → ((List.range k).map f1).sum = ∑ i : Fin k, f2 i := by
      intro k
      induction k with
      | zero => intros; simp
      | succ k ih =>
        intro f1 f2 hf
        have hlast : f1 k = f2 (Fin.last k) := hf (Fin.last k)
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Fin.sum_univ_castSucc,
          ih f1 (fun i => f2 i.castSucc) (fun i => hf i.castSucc), hlast]
    refine hrange_fin g (fun v => 4 * I.depotDist v * I.demand v) fun v => ?_
    simp only [g, CVRPInstance.depotDist_eq, I.posNat_of_lt v.2, I.demandNat_of_lt v.2]
  rw [solCost_append]
  linarith [hbig_cost, hsmall_cost, hθ_cost, hsum_g]


end Papers.arxiv_2209_05520

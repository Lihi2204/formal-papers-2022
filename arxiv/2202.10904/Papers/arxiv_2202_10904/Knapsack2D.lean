module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive 2D Bounded Knapsack DP (`arXiv:2202.10904v1`, §5.3)

Formalizes the constructive two-dimensional bounded knapsack dynamic program (`solveKnapsack2D`)
over capacities `(A, B)` used by the approximate separation oracle in Section 5.3 of
`GRBC_arxiv.tex`, proving soundness (`solveKnapsack2D_sound`), completeness/optimality
(`solveKnapsack2D_optimal`), and the transition-count bound `(m + ∑ i, ν i)(A + 1)(B + 1)`
(`solveKnapsack2D_steps_le`). All results are proved under standard Lean axioms.

## Main declarations

- `solveKnapsack2D`: constructive max/min 2D bounded knapsack DP solver returning
  `Option (val, counts)` at capacities `(a, b)`.
- `solveKnapsack2D_steps`: exact DP transition counter.
- `solveKnapsack2D_sound`: soundness of any returned solution.
- `solveKnapsack2D_optimal`: completeness and optimality against any bounded selection.
- `solveKnapsack2D_steps_le`: polynomial transition-count bound.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 5.3, integer programs $IP^1(\iota,\iota')$, $IP^2(\iota,\iota')$, and
  $IP^3(\iota,\iota')$ (lines 438–477).
-/

public section

namespace Papers.arxiv_2202_10904

section Knapsack2D

private noncomputable def pickBestEntry (isMax : Bool) {m : ℕ}
    (cur cand : Option (ℝ × (Fin m → ℕ))) : Option (ℝ × (Fin m → ℕ)) := by
  classical exact match cur, cand with
  | none, y => y | x, none => x
  | some x, some y => if (if isMax then x.1 ≤ y.1 else y.1 ≤ x.1) then some y else some x

private theorem pickBestEntry_eq_some_cases (isMax : Bool) {m : ℕ}
    {cur cand : Option (ℝ × (Fin m → ℕ))} {z : ℝ × (Fin m → ℕ)}
    (h : pickBestEntry isMax cur cand = some z) : cur = some z ∨ cand = some z := by
  classical cases cur <;> cases cand <;> dsimp only [pickBestEntry] at h
  · cases h
  · exact Or.inr h
  · exact Or.inl h
  · split_ifs at h <;> simp [h]

private theorem pickBestEntry_ge_left (isMax : Bool) {m : ℕ}
    {cur cand : Option (ℝ × (Fin m → ℕ))} {x : ℝ × (Fin m → ℕ)} (hcur : cur = some x) :
    ∃ z, pickBestEntry isMax cur cand = some z ∧ (if isMax then x.1 ≤ z.1 else z.1 ≤ x.1) := by
  classical subst hcur; cases cand with
  | none => exact ⟨x, rfl, by cases isMax <;> simp⟩
  | some y =>
    dsimp only [pickBestEntry]
    cases isMax
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hcmp
      · exact ⟨y, rfl, hcmp⟩
      · exact ⟨x, rfl, le_rfl⟩
    · simp only [↓reduceIte]
      split_ifs with hcmp
      · exact ⟨y, rfl, hcmp⟩
      · exact ⟨x, rfl, le_rfl⟩

private theorem pickBestEntry_ge_right (isMax : Bool) {m : ℕ}
    {cur cand : Option (ℝ × (Fin m → ℕ))} {y : ℝ × (Fin m → ℕ)} (hcand : cand = some y) :
    ∃ z, pickBestEntry isMax cur cand = some z ∧ (if isMax then y.1 ≤ z.1 else z.1 ≤ y.1) := by
  classical subst hcand; cases cur with
  | none => exact ⟨y, rfl, by cases isMax <;> simp⟩
  | some x =>
    dsimp only [pickBestEntry]
    cases isMax
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hcmp
      · exact ⟨y, rfl, le_rfl⟩
      · exact ⟨x, rfl, by linarith⟩
    · simp only [↓reduceIte]
      split_ifs with hcmp
      · exact ⟨y, rfl, le_rfl⟩
      · exact ⟨x, rfl, by linarith⟩

private def dpBase {m : ℕ} (A B : ℕ) (a : Fin (A + 1)) (b : Fin (B + 1)) :
    Option (ℝ × (Fin m → ℕ)) :=
  if a.1 = 0 ∧ b.1 = 0 then some (0, fun _ ↦ 0) else none

private noncomputable def dpCellRec (isMax : Bool) {m A B : ℕ}
    (prev : Fin (A + 1) → Fin (B + 1) → Option (ℝ × (Fin m → ℕ)))
    (i : Fin m) (w₁i w₂i : ℕ) (obji : ℝ) (a : Fin (A + 1)) (b : Fin (B + 1)) :
    ℕ → Option (ℝ × (Fin m → ℕ)) × ℕ
  | 0 => (none, 0)
  | t + 1 =>
    let res := dpCellRec isMax prev i w₁i w₂i obji a b t
    if h : t * w₁i ≤ a.1 ∧ t * w₂i ≤ b.1 then
      let cand := match prev ⟨a.1 - t * w₁i, by omega⟩ ⟨b.1 - t * w₂i, by omega⟩ with
        | none => none | some (v, c) => some (v + (t : ℝ) * obji, Function.update c i t)
      (pickBestEntry isMax res.1 cand, res.2 + 1)
    else (res.1, res.2)

private theorem dpCellRec_steps_le (isMax : Bool) {m A B : ℕ}
    (prev : Fin (A + 1) → Fin (B + 1) → Option (ℝ × (Fin m → ℕ)))
    (i : Fin m) (w₁i w₂i : ℕ) (obji : ℝ) (a : Fin (A + 1)) (b : Fin (B + 1)) (T : ℕ) :
    (dpCellRec isMax prev i w₁i w₂i obji a b T).2 ≤ T := by
  induction T with
  | zero => simp [dpCellRec]
  | succ t ih => dsimp [dpCellRec]; split_ifs <;> omega

private theorem dpCellRec_sound (isMax : Bool) {m A B : ℕ}
    (prev : Fin (A + 1) → Fin (B + 1) → Option (ℝ × (Fin m → ℕ)))
    (i : Fin m) (w₁i w₂i : ℕ) (obji : ℝ) (a : Fin (A + 1)) (b : Fin (B + 1))
    {T : ℕ} {val : ℝ} {c : Fin m → ℕ}
    (h : (dpCellRec isMax prev i w₁i w₂i obji a b T).1 = some (val, c)) :
    ∃ t < T, ∃ _ : t * w₁i ≤ a.1, ∃ _ : t * w₂i ≤ b.1, ∃ vPrev cPrev,
      prev ⟨a.1 - t * w₁i, by omega⟩ ⟨b.1 - t * w₂i, by omega⟩ = some (vPrev, cPrev) ∧
        val = vPrev + (t : ℝ) * obji ∧ c = Function.update cPrev i t := by
  induction T with
  | zero => simp [dpCellRec] at h
  | succ t ih =>
    dsimp [dpCellRec] at h; split_ifs at h with hle
    · rcases pickBestEntry_eq_some_cases isMax h with hcur | hcand
      · obtain ⟨t', ht', h1, h2, vP, cP, hp, hv, hc⟩ := ih hcur
        exact ⟨t', Nat.lt_succ_of_lt ht', h1, h2, vP, cP, hp, hv, hc⟩
      · cases hp : prev ⟨a.1 - t * w₁i, by omega⟩ ⟨b.1 - t * w₂i, by omega⟩ with
        | none => simp [hp] at hcand
        | some p =>
          simp only [hp, Option.some.injEq] at hcand; obtain ⟨hv, hc⟩ := Prod.ext_iff.mp hcand
          exact ⟨t, Nat.lt_succ_self t, hle.1, hle.2, p.1, p.2, hp, hv.symm, hc.symm⟩
    · obtain ⟨t', ht', h1, h2, vP, cP, hp, hv, hc⟩ := ih h
      exact ⟨t', Nat.lt_succ_of_lt ht', h1, h2, vP, cP, hp, hv, hc⟩

private theorem dpCellRec_complete (isMax : Bool) {m A B : ℕ}
    (prev : Fin (A + 1) → Fin (B + 1) → Option (ℝ × (Fin m → ℕ)))
    (i : Fin m) (w₁i w₂i : ℕ) (obji : ℝ) (a : Fin (A + 1)) (b : Fin (B + 1))
    {T t : ℕ} (ht : t < T) (h1 : t * w₁i ≤ a.1) (h2 : t * w₂i ≤ b.1)
    {vPrev : ℝ} {cPrev : Fin m → ℕ}
    (hp : prev ⟨a.1 - t * w₁i, by omega⟩ ⟨b.1 - t * w₂i, by omega⟩ = some (vPrev, cPrev)) :
    ∃ val c, (dpCellRec isMax prev i w₁i w₂i obji a b T).1 = some (val, c) ∧
      (if isMax then vPrev + (t : ℝ) * obji ≤ val else val ≤ vPrev + (t : ℝ) * obji) := by
  induction T with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ k ih =>
    dsimp [dpCellRec]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · obtain ⟨val₀, c₀, hres, hcmp⟩ := ih hlt hp
      by_cases hle : k * w₁i ≤ a.1 ∧ k * w₂i ≤ b.1
      · rw [dite_eq_left hle]; dsimp only
        obtain ⟨z, hz, hzcmp⟩ := pickBestEntry_ge_left isMax hres
        refine ⟨z.1, z.2, hz, ?_⟩
        cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte] at hzcmp hcmp ⊢ <;> linarith
      · rw [dite_eq_right hle]; exact ⟨val₀, c₀, hres, hcmp⟩
    · rw [dite_eq_left ⟨h1, h2⟩]
      have hcand : (match prev ⟨a.1 - t * w₁i, by omega⟩ ⟨b.1 - t * w₂i, by omega⟩ with
          | none => none
          | some (v, c) => some (v + (t : ℝ) * obji, Function.update c i t)) =
          some (vPrev + (t : ℝ) * obji, Function.update cPrev i t) := by simp [hp]
      obtain ⟨z, hz, hzcmp⟩ := pickBestEntry_ge_right isMax hcand; exact ⟨z.1, z.2, hz, hzcmp⟩

private noncomputable def dpStageRec (isMax : Bool) {m : ℕ}
    (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ) (obj : Fin m → ℝ) :
    (k : ℕ) → k ≤ m → (Fin (A + 1) → Fin (B + 1) → Option (ℝ × (Fin m → ℕ))) × ℕ
  | 0, _ => (dpBase A B, 0)
  | k + 1, hk =>
    let prevRes := dpStageRec isMax ν w₁ w₂ A B obj k (Nat.le_of_succ_le hk)
    let i : Fin m := ⟨k, hk⟩
    (fun a b ↦ (dpCellRec isMax prevRes.1 i (w₁ i) (w₂ i) (obj i) a b (ν i + 1)).1,
      prevRes.2 + ∑ a : Fin (A + 1), ∑ b : Fin (B + 1),
        (dpCellRec isMax prevRes.1 i (w₁ i) (w₂ i) (obj i) a b (ν i + 1)).2)

/-- Constructive 2D bounded knapsack DP solver returning `Option (val, counts)` at `(a, b)`. -/
noncomputable def solveKnapsack2D (isMax : Bool) {m : ℕ} (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ)
    (obj : Fin m → ℝ) (a : Fin (A + 1)) (b : Fin (B + 1)) : Option (ℝ × (Fin m → ℕ)) :=
  (dpStageRec isMax ν w₁ w₂ A B obj m le_rfl).1 a b

/-- Exact transition-step count executed by `solveKnapsack2D`. -/
noncomputable def solveKnapsack2D_steps (isMax : Bool) {m : ℕ} (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ)
    (obj : Fin m → ℝ) : ℕ :=
  (dpStageRec isMax ν w₁ w₂ A B obj m le_rfl).2

private def IsPartialSelection {m : ℕ} (ν w₁ w₂ : Fin m → ℕ) (k a b : ℕ) (c : Fin m → ℕ) :
    Prop :=
  (∀ i : Fin m, c i ≤ ν i) ∧ (∀ i : Fin m, k ≤ i.1 → c i = 0) ∧
    (∑ i : Fin m, c i * w₁ i = a) ∧ (∑ i : Fin m, c i * w₂ i = b)

private theorem sum_update_nat {m : ℕ} (c : Fin m → ℕ) (i₀ : Fin m) (t : ℕ) (w : Fin m → ℕ)
    (hz : c i₀ = 0) :
    (∑ i : Fin m, Function.update c i₀ t i * w i) = (∑ i : Fin m, c i * w i) + t * w i₀ := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ Function.update c i₀ t i * w i)
    (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ c i * w i) (Finset.mem_univ i₀)
  have hc : (∑ i ∈ Finset.univ.erase i₀, Function.update c i₀ t i * w i) =
      ∑ i ∈ Finset.univ.erase i₀, c i * w i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, hc] at h1; rw [hz, zero_mul, zero_add] at h2; linarith

private theorem sum_update_real {m : ℕ} (c : Fin m → ℕ) (i₀ : Fin m) (t : ℕ) (obj : Fin m → ℝ)
    (hz : c i₀ = 0) :
    (∑ i : Fin m, (Function.update c i₀ t i : ℝ) * obj i) =
      (∑ i : Fin m, (c i : ℝ) * obj i) + (t : ℝ) * obj i₀ := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i ↦ (Function.update c i₀ t i : ℝ) * obj i) (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (c i : ℝ) * obj i) (Finset.mem_univ i₀)
  have hc : (∑ i ∈ Finset.univ.erase i₀, (Function.update c i₀ t i : ℝ) * obj i) =
      ∑ i ∈ Finset.univ.erase i₀, (c i : ℝ) * obj i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, hc] at h1; rw [hz, Nat.cast_zero, zero_mul, zero_add] at h2; linarith

private theorem dpStageRec_sound (isMax : Bool) {m : ℕ}
    (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ) (obj : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (a : Fin (A + 1)) (b : Fin (B + 1)) {val : ℝ} {c : Fin m → ℕ},
      (dpStageRec isMax ν w₁ w₂ A B obj k hk).1 a b = some (val, c) →
        IsPartialSelection ν w₁ w₂ k a.1 b.1 c ∧ (∑ i : Fin m, (c i : ℝ) * obj i = val) := by
  intro k; induction k with
  | zero =>
    intro hk a b val c h; dsimp [dpStageRec, dpBase] at h; split_ifs at h with hab
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    refine ⟨⟨fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, ?_, ?_⟩, ?_⟩ <;> simp [hab]
  | succ k ih =>
    intro hk a b val c h; dsimp [dpStageRec] at h
    obtain ⟨t, ht, h1, h2, vPrev, cPrev, hp, rfl, rfl⟩ := dpCellRec_sound isMax _ _ _ _ _ a b h
    obtain ⟨⟨hle, hzero, hw1, hw2⟩, hobj⟩ := ih (Nat.le_of_succ_le hk) _ _ hp
    let i₀ : Fin m := ⟨k, hk⟩; have hc0 : cPrev i₀ = 0 := hzero i₀ (le_refl k)
    refine ⟨⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩, sum_update_real cPrev i₀ t obj hc0 ▸ hobj ▸ rfl⟩
    · by_cases hj : j = i₀
      · subst hj; rw [Function.update_self]; exact Nat.lt_succ_iff.mp ht
      · rw [Function.update_of_ne hj]; exact hle j
    · have hne : j ≠ i₀ := fun heq ↦ by subst heq; exact Nat.not_succ_le_self k hj
      rw [Function.update_of_ne hne]; exact hzero j (Nat.le_of_succ_le hj)
    · rw [sum_update_nat cPrev i₀ t w₁ hc0, hw1]; dsimp only [i₀]; exact Nat.sub_add_cancel h1
    · rw [sum_update_nat cPrev i₀ t w₂ hc0, hw2]; dsimp only [i₀]; exact Nat.sub_add_cancel h2

private theorem dpStageRec_complete (isMax : Bool) {m : ℕ}
    (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ) (obj : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m) (a : Fin (A + 1)) (b : Fin (B + 1)) {c' : Fin m → ℕ},
      IsPartialSelection ν w₁ w₂ k a.1 b.1 c' →
        ∃ val c, (dpStageRec isMax ν w₁ w₂ A B obj k hk).1 a b = some (val, c) ∧
          (if isMax then ∑ i : Fin m, (c' i : ℝ) * obj i ≤ val
           else val ≤ ∑ i : Fin m, (c' i : ℝ) * obj i) := by
  intro k; induction k with
  | zero =>
    intro hk a b c' ⟨_, hzero, hw1, hw2⟩
    have hc0 : c' = fun _ ↦ 0 := funext fun i ↦ hzero i (Nat.zero_le _); subst hc0
    exact ⟨0, fun _ ↦ 0, by simp [dpStageRec, dpBase, (by simpa using hw1.symm : a.1 = 0),
      (by simpa using hw2.symm : b.1 = 0)], by simp⟩
  | succ k ih =>
    intro hk a b c' ⟨hle, hzero, hw1, hw2⟩
    let i₀ : Fin m := ⟨k, hk⟩; let t : ℕ := c' i₀
    let c'Prev : Fin m → ℕ := Function.update c' i₀ 0
    have h1 : t * w₁ i₀ ≤ a.1 := hw1 ▸ Finset.single_le_sum (f := fun i ↦ c' i * w₁ i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have h2 : t * w₂ i₀ ≤ b.1 := hw2 ▸ Finset.single_le_sum (f := fun i ↦ c' i * w₂ i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have hc'eq : c' = Function.update c'Prev i₀ t := by
      ext j; by_cases hji : j = i₀
      · subst hji; simp [c'Prev, t]
      · simp [c'Prev, Function.update_of_ne hji]
    have hprev_sel : IsPartialSelection ν w₁ w₂ k (a.1 - t * w₁ i₀) (b.1 - t * w₂ i₀) c'Prev := by
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
      · by_cases hji : j = i₀
        · subst hji; simp [c'Prev]
        · dsimp only [c'Prev]; rw [Function.update_of_ne hji]; exact hle j
      · by_cases hji : j = i₀
        · subst hji; simp [c'Prev]
        · dsimp only [c'Prev]; rw [Function.update_of_ne hji]
          exact hzero j (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hj fun h ↦ hji (Fin.ext h.symm)))
      · have hs : (∑ j, c' j * w₁ j) = (∑ j, c'Prev j * w₁ j) + t * w₁ i₀ := by
          conv_lhs => rw [hc'eq]; exact sum_update_nat c'Prev i₀ t w₁ (by simp [c'Prev])
        omega
      · have hs : (∑ j, c' j * w₂ j) = (∑ j, c'Prev j * w₂ j) + t * w₂ i₀ := by
          conv_lhs => rw [hc'eq]; exact sum_update_nat c'Prev i₀ t w₂ (by simp [c'Prev])
        omega
    obtain ⟨vPrev, cPrev, hp, hcmp⟩ := ih (Nat.le_of_succ_le hk)
      ⟨a.1 - t * w₁ i₀, by omega⟩ ⟨b.1 - t * w₂ i₀, by omega⟩ hprev_sel
    obtain ⟨val, c, hcell, hcell_cmp⟩ := dpCellRec_complete isMax _ i₀ (w₁ i₀) (w₂ i₀) (obj i₀)
      a b (Nat.lt_succ_of_le (hle i₀)) h1 h2 hp
    have hobj_split : (∑ j : Fin m, (c' j : ℝ) * obj j) =
        (∑ j : Fin m, (c'Prev j : ℝ) * obj j) + (t : ℝ) * obj i₀ := by
      conv_lhs => rw [hc'eq]; exact sum_update_real c'Prev i₀ t obj (by simp [c'Prev])
    refine ⟨val, c, hcell, ?_⟩; rw [hobj_split]
    cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp hcell_cmp ⊢ <;> linarith

/-- **Soundness of `solveKnapsack2D`**: returned `(val, c)` satisfies `c i ≤ ν i`, exact 2D
weights `(a, b)`, and exact objective value `val`. -/
theorem solveKnapsack2D_sound (isMax : Bool) {m : ℕ}
    {ν w₁ w₂ : Fin m → ℕ} {A B : ℕ} {obj : Fin m → ℝ}
    {a : Fin (A + 1)} {b : Fin (B + 1)} {val : ℝ} {c : Fin m → ℕ}
    (h : solveKnapsack2D isMax ν w₁ w₂ A B obj a b = some (val, c)) :
    (∀ i, c i ≤ ν i) ∧ (∑ i : Fin m, c i * w₁ i = a.1) ∧
      (∑ i : Fin m, c i * w₂ i = b.1) ∧ (∑ i : Fin m, (c i : ℝ) * obj i = val) := by
  change (dpStageRec isMax ν w₁ w₂ A B obj m le_rfl).1 a b = some (val, c) at h
  obtain ⟨⟨hle, _, hw1, hw2⟩, hobj⟩ := dpStageRec_sound isMax ν w₁ w₂ A B obj m le_rfl a b h
  exact ⟨hle, hw1, hw2, hobj⟩

/-- **Completeness and optimality of `solveKnapsack2D`**: any feasible bounded selection `c'`
achieving `(a, b)` yields an entry with objective at least/at most `c'`. -/
theorem solveKnapsack2D_optimal (isMax : Bool) {m : ℕ}
    (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ) (obj : Fin m → ℝ)
    (a : Fin (A + 1)) (b : Fin (B + 1)) {c' : Fin m → ℕ}
    (hle : ∀ i, c' i ≤ ν i) (hw1 : ∑ i : Fin m, c' i * w₁ i = a.1)
    (hw2 : ∑ i : Fin m, c' i * w₂ i = b.1) :
    ∃ val c, solveKnapsack2D isMax ν w₁ w₂ A B obj a b = some (val, c) ∧
      (if isMax then ∑ i : Fin m, (c' i : ℝ) * obj i ≤ val
       else val ≤ ∑ i : Fin m, (c' i : ℝ) * obj i) := by
  exact dpStageRec_complete isMax ν w₁ w₂ A B obj m le_rfl a b
    ⟨hle, fun i hi ↦ absurd hi (Nat.not_le_of_lt i.2), hw1, hw2⟩

private theorem dpStageRec_steps_le (isMax : Bool) {m : ℕ}
    (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ) (obj : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (dpStageRec isMax ν w₁ w₂ A B obj k hk).2 ≤
        (k + ∑ i : Fin m, if i.1 < k then ν i else 0) * (A + 1) * (B + 1) := by
  intro k; induction k with
  | zero => intro hk; simp [dpStageRec]
  | succ k ih =>
    intro hk; dsimp [dpStageRec]
    have hprev := ih (Nat.le_of_succ_le hk); let i₀ : Fin m := ⟨k, hk⟩
    have hstep : (∑ a : Fin (A + 1), ∑ b : Fin (B + 1),
          (dpCellRec isMax (dpStageRec isMax ν w₁ w₂ A B obj k (Nat.le_of_succ_le hk)).1
            i₀ (w₁ i₀) (w₂ i₀) (obj i₀) a b (ν i₀ + 1)).2) ≤
          (1 + ν i₀) * (A + 1) * (B + 1) :=
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        dpCellRec_steps_le isMax _ i₀ _ _ _ a b _).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
    have hsum_split : (∑ i : Fin m, if i.1 < k + 1 then ν i else 0) =
        (∑ i : Fin m, if i.1 < k then ν i else 0) + ν i₀ := by
      have hid : ∀ i : Fin m, (if i.1 < k + 1 then ν i else 0) =
          (if i.1 < k then ν i else 0) + (if i = i₀ then ν i₀ else 0) := fun i ↦ by
        by_cases heq : i = i₀
        · subst heq; simp [i₀]
        · have hne : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
          simp [heq, (by omega : i.1 < k + 1 ↔ i.1 < k)]
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [Finset.mem_univ]
    calc _ ≤ (k + ∑ i : Fin m, if i.1 < k then ν i else 0) * (A + 1) * (B + 1) +
            (1 + ν i₀) * (A + 1) * (B + 1) := Nat.add_le_add hprev hstep
      _ = (k + 1 + ∑ i : Fin m, if i.1 < k + 1 then ν i else 0) * (A + 1) * (B + 1) := by
          rw [hsum_split]; ring

/-- **Polynomial DP transition bound**: `solveKnapsack2D` performs at most
`(m + ∑ i, ν i) * (A + 1) * (B + 1)` transitions. -/
theorem solveKnapsack2D_steps_le (isMax : Bool) {m : ℕ}
    (ν w₁ w₂ : Fin m → ℕ) (A B : ℕ) (obj : Fin m → ℝ) :
    solveKnapsack2D_steps isMax ν w₁ w₂ A B obj ≤ (m + ∑ i : Fin m, ν i) * (A + 1) * (B + 1) := by
  change (dpStageRec isMax ν w₁ w₂ A B obj m le_rfl).2 ≤ _
  have h := dpStageRec_steps_le isMax ν w₁ w₂ A B obj m le_rfl
  rwa [Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2] at h

end Knapsack2D

end Papers.arxiv_2202_10904

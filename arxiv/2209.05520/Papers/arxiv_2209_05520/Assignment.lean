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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assignment Lemma (`lem:assignment`, `main.tex:292-297`)

Unconditional proof under standard Lean axioms of the Assignment Lemma (Lemma 4,
`main.tex:292-297`; Becker and Paul, 2019, Lemma 1), proved via cycle-eliminating fractional
assignments and acyclic bipartite matching.

## Main results

* `Papers.arxiv_2209_05520.maxWeight`: maximum vertex weight over a finite set `B`.
* `Papers.arxiv_2209_05520.lem_assignment`: every weighted bipartite fractional cover rounds
  to an integral assignment `f : B → A` exceeding the fractional column load at each `a ∈ A` by
  at most `max_{b ∈ B} w(b)`.
-/

public section

namespace Papers.arxiv_2209_05520

/-- Maximum vertex weight `max_{b ∈ B} w(b)` (returning `0` if `B` is empty). -/
noncomputable def maxWeight {B : Type*} [Fintype B] (wB : B → ℝ) : ℝ :=
  if h : (Finset.univ : Finset B).Nonempty then Finset.univ.sup' h wB else 0

theorem le_maxWeight {B : Type*} [Fintype B] (wB : B → ℝ) (b : B) :
    wB b ≤ maxWeight wB := by
  unfold maxWeight
  have hne : (Finset.univ : Finset B).Nonempty := ⟨b, Finset.mem_univ b⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' wB (Finset.mem_univ b)

theorem maxWeight_nonneg {B : Type*} [Fintype B] {wB : B → ℝ} (hw : ∀ b, 0 ≤ wB b) :
    0 ≤ maxWeight wB := by
  unfold maxWeight
  split_ifs with h
  · obtain ⟨b, _⟩ := h
    exact (hw b).trans (Finset.le_sup' wB (Finset.mem_univ b))
  · exact le_rfl

/-- Upper bound on `maxWeight`: if `0 ≤ c` and every vertex weight is at most `c`, then
`maxWeight wB ≤ c`. -/
theorem maxWeight_le {B : Type*} [Fintype B] {wB : B → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ b, wB b ≤ c) : maxWeight wB ≤ c := by
  unfold maxWeight
  split_ifs with h
  · exact Finset.sup'_le h wB fun b _ => hw b
  · exact hc

section AssignmentProof

/-- A simple alternating cycle in a bipartite relation `F : A → B → Prop` of length `2k ≥ 4`. -/
private structure AltCycle {A B : Type*} (F : A → B → Prop) where
  k : ℕ
  hk : 2 ≤ k
  a : Fin k → A
  b : Fin k → B
  ha_inj : Function.Injective a
  hb_inj : Function.Injective b
  h_fwd : ∀ i : Fin k, F (a i) (b i)
  h_bwd : ∀ i : Fin k, F (a ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (b i)

/-- A valid fractional assignment on `(A, B, E, wE, wB)`. -/
private structure FracAssign {A B : Type*} [Fintype A] [Fintype B]
    (E : A → B → Prop) [DecidableRel E] (wE : A → B → ℝ) (wB : B → ℝ) where
  x : A → B → ℝ
  nonneg : ∀ a b, 0 ≤ x a b
  le_one : ∀ a b, x a b ≤ 1
  support : ∀ a b, ¬ E a b → x a b = 0
  row_sum : ∀ b, ∑ a : A, x a b = 1
  col_load : ∀ a, ∑ b : B, x a b * wB b ≤ ∑ b ∈ Finset.univ.filter (fun b => E a b), wE a b
  zero_integral : ∀ a b, wB b = 0 → x a b = 0 ∨ x a b = 1

/-- Number of strictly fractional entries `(a, b)` with `0 < x a b < 1`. -/
private noncomputable def fracCount {A B : Type*} [Fintype A] [Fintype B]
    {E : A → B → Prop} [DecidableRel E] {wE : A → B → ℝ} {wB : B → ℝ}
    (X : FracAssign E wE wB) : ℕ := by
  classical
  exact ((Finset.univ : Finset (A × B)).filter fun p => 0 < X.x p.1 p.2 ∧ X.x p.1 p.2 < 1).card

/-- Perturbing a fractional assignment along an alternating cycle of strictly fractional edges
preserves validity and strictly reduces the number of fractional entries. -/
private theorem reduce_altCycle {A B : Type*} [Fintype A] [Fintype B]
    {E : A → B → Prop} [DecidableRel E] {wE : A → B → ℝ} {wB : B → ℝ}
    (hwB : ∀ b, 0 ≤ wB b) (X : FracAssign E wE wB)
    (C : AltCycle fun a b => 0 < X.x a b ∧ X.x a b < 1) :
    ∃ X' : FracAssign E wE wB, fracCount X' < fracCount X := by
  classical
  have hCk : 2 ≤ C.k := C.hk
  have hne : (Finset.univ : Finset (Fin C.k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hnext_lt : ∀ i : Fin C.k, (i.1 + 1) % C.k < C.k := fun i => Nat.mod_lt _ (by omega)
  let next : Fin C.k → Fin C.k := fun i => ⟨(i.1 + 1) % C.k, hnext_lt i⟩
  let prev : Fin C.k → Fin C.k := fun i => ⟨(i.1 + C.k - 1) % C.k, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ i : Fin C.k, next (prev i) = i := by
    intro i
    ext
    dsimp [next, prev]
    by_cases h0 : i.1 = 0
    · rw [h0]
      have h1 : 0 + C.k - 1 = C.k - 1 := by omega
      have h2 : (C.k - 1) % C.k = C.k - 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : C.k - 1 + 1 = C.k := by omega
      rw [h1, h2, h3, Nat.mod_self]
    · have h1 : i.1 + C.k - 1 = (i.1 - 1) + C.k := by omega
      have h2 : (i.1 - 1) % C.k = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
      have h3 : i.1 - 1 + 1 = i.1 := by omega
      rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt i.2]
  have hprev_next : ∀ i : Fin C.k, prev (next i) = i := by
    intro i
    ext
    dsimp [next, prev]
    by_cases hlast : i.1 + 1 < C.k
    · rw [Nat.mod_eq_of_lt hlast]
      have h1 : i.1 + 1 + C.k - 1 = i.1 + C.k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have h1 : i.1 + 1 = C.k := by omega
      rw [h1, Nat.mod_self]
      have h2 : 0 + C.k - 1 = C.k - 1 := by omega
      have h3 : (C.k - 1) % C.k = C.k - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, h3]
      omega
  have hnext_ne : ∀ i : Fin C.k, next i ≠ i := by
    intro i heq
    have hv : (i.1 + 1) % C.k = i.1 := congrArg Fin.val heq
    by_cases hlast : i.1 + 1 < C.k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have h1 : i.1 + 1 = C.k := by omega
      rw [h1, Nat.mod_self] at hv; omega
  have hwpos : ∀ i : Fin C.k, 0 < wB (C.b i) := by
    intro i
    have h0 := hwB (C.b i)
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · exfalso
      rcases X.zero_integral (C.a i) (C.b i) hzero.symm with h | h
      · linarith [(C.h_fwd i).1]
      · linarith [(C.h_fwd i).2]
    · exact hpos
  let t1 : ℝ := Finset.univ.inf' hne fun i => (1 - X.x (C.a i) (C.b i)) * wB (C.b i)
  let t2 : ℝ := Finset.univ.inf' hne fun i => X.x (C.a (next i)) (C.b i) * wB (C.b i)
  let t : ℝ := min t1 t2
  have ht1_pos : 0 < t1 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
      fun i => (1 - X.x (C.a i) (C.b i)) * wB (C.b i)
    change 0 < Finset.univ.inf' hne fun i => (1 - X.x (C.a i) (C.b i)) * wB (C.b i)
    rw [hi]
    exact mul_pos (sub_pos.mpr (C.h_fwd i).2) (hwpos i)
  have ht2_pos : 0 < t2 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
      fun i => X.x (C.a (next i)) (C.b i) * wB (C.b i)
    change 0 < Finset.univ.inf' hne fun i => X.x (C.a (next i)) (C.b i) * wB (C.b i)
    rw [hi]
    exact mul_pos (C.h_bwd i).1 (hwpos i)
  have ht_pos : 0 < t := lt_min ht1_pos ht2_pos
  have ht_le_fwd : ∀ i : Fin C.k, t / wB (C.b i) ≤ 1 - X.x (C.a i) (C.b i) := by
    intro i
    rw [div_le_iff₀ (hwpos i)]
    exact (min_le_left t1 t2).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have ht_le_bwd : ∀ i : Fin C.k, t / wB (C.b i) ≤ X.x (C.a (next i)) (C.b i) := by
    intro i
    rw [div_le_iff₀ (hwpos i)]
    exact (min_le_right t1 t2).trans (Finset.inf'_le _ (Finset.mem_univ i))
  let δ : A → B → ℝ := fun a b =>
    (∑ i : Fin C.k, if a = C.a i ∧ b = C.b i then t / wB (C.b i) else 0) -
    (∑ i : Fin C.k, if a = C.a (next i) ∧ b = C.b i then t / wB (C.b i) else 0)
  have hδ_fwd : ∀ i : Fin C.k, δ (C.a i) (C.b i) = t / wB (C.b i) := by
    intro i
    have hsum1 :
        (∑ j : Fin C.k, if C.a i = C.a j ∧ C.b i = C.b j then t / wB (C.b j) else 0) =
          t / wB (C.b i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [C.hb_inj.ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 :
        (∑ j : Fin C.k,
          if C.a i = C.a (next j) ∧ C.b i = C.b j then t / wB (C.b j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · have hij : i = j := C.hb_inj h.2
        subst hij
        exact absurd (C.ha_inj h.1).symm (hnext_ne i)
      · rfl
    simp only [δ, hsum1, hsum2, sub_zero]
  have hδ_bwd : ∀ i : Fin C.k, δ (C.a (next i)) (C.b i) = -(t / wB (C.b i)) := by
    intro i
    have hsum1 :
        (∑ j : Fin C.k,
          if C.a (next i) = C.a j ∧ C.b i = C.b j then t / wB (C.b j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · have hij : i = j := C.hb_inj h.2
        subst hij
        exact absurd (C.ha_inj h.1) (hnext_ne i)
      · rfl
    have hsum2 :
        (∑ j : Fin C.k,
          if C.a (next i) = C.a (next j) ∧ C.b i = C.b j then t / wB (C.b j) else 0) =
          t / wB (C.b i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [C.hb_inj.ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [δ, hsum1, hsum2, zero_sub]
  have hδ_zero : ∀ a b,
      (∀ i : Fin C.k, ¬ (a = C.a i ∧ b = C.b i)) →
      (∀ i : Fin C.k, ¬ (a = C.a (next i) ∧ b = C.b i)) → δ a b = 0 := by
    intro a b h1 h2
    have s1 : (∑ i : Fin C.k, if a = C.a i ∧ b = C.b i then t / wB (C.b i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [h1 i]
    have s2 :
        (∑ i : Fin C.k, if a = C.a (next i) ∧ b = C.b i then t / wB (C.b i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [h2 i]
    simp only [δ, s1, s2, sub_self]
  let x' : A → B → ℝ := fun a b => X.x a b + δ a b
  have hx'_bounds : ∀ a b, 0 ≤ x' a b ∧ x' a b ≤ 1 := by
    intro a b
    by_cases h1 : ∃ i : Fin C.k, a = C.a i ∧ b = C.b i
    · obtain ⟨i, rfl, rfl⟩ := h1
      simp only [x', hδ_fwd i]
      have hpos : 0 < t / wB (C.b i) := div_pos ht_pos (hwpos i)
      exact ⟨by linarith [(C.h_fwd i).1], by linarith [ht_le_fwd i]⟩
    · by_cases h2 : ∃ i : Fin C.k, a = C.a (next i) ∧ b = C.b i
      · obtain ⟨i, rfl, rfl⟩ := h2
        simp only [x', hδ_bwd i]
        have hpos : 0 < t / wB (C.b i) := div_pos ht_pos (hwpos i)
        exact ⟨by linarith [ht_le_bwd i], by linarith [(C.h_bwd i).2]⟩
      · push Not at h1 h2
        simp only [x', hδ_zero a b (fun i h => h1 i h.1 h.2) (fun i h => h2 i h.1 h.2), add_zero]
        exact ⟨X.nonneg a b, X.le_one a b⟩
  have hrow : ∀ b, ∑ a : A, δ a b = 0 := by
    intro b
    simp only [δ, Finset.sum_sub_distrib]
    have h1 : ∀ i : Fin C.k,
        (∑ a : A, if a = C.a i ∧ b = C.b i then t / wB (C.b i) else 0) =
          if b = C.b i then t / wB (C.b i) else 0 := by
      intro i
      by_cases hb : b = C.b i <;> simp [hb]
    have h2 : ∀ i : Fin C.k,
        (∑ a : A, if a = C.a (next i) ∧ b = C.b i then t / wB (C.b i) else 0) =
          if b = C.b i then t / wB (C.b i) else 0 := by
      intro i
      by_cases hb : b = C.b i <;> simp [hb]
    have heq1 :
        (∑ a : A, ∑ i : Fin C.k, if a = C.a i ∧ b = C.b i then t / wB (C.b i) else 0) =
          ∑ i : Fin C.k, if b = C.b i then t / wB (C.b i) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h1 i
    have heq2 :
        (∑ a : A, ∑ i : Fin C.k, if a = C.a (next i) ∧ b = C.b i then t / wB (C.b i) else 0) =
          ∑ i : Fin C.k, if b = C.b i then t / wB (C.b i) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [heq1, heq2, sub_self]
  have hcol : ∀ a, ∑ b : B, δ a b * wB b = 0 := by
    intro a
    simp only [δ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have h1 : ∀ i : Fin C.k,
        (∑ b : B, (if a = C.a i ∧ b = C.b i then t / wB (C.b i) else 0) * wB b) =
          if a = C.a i then t else 0 := by
      intro i
      rw [Finset.sum_eq_single (C.b i)]
      · by_cases ha : a = C.a i
        · simp [ha, div_mul_cancel₀ _ (ne_of_gt (hwpos i))]
        · simp [ha]
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    have h2 : ∀ i : Fin C.k,
        (∑ b : B, (if a = C.a (next i) ∧ b = C.b i then t / wB (C.b i) else 0) * wB b) =
          if a = C.a (next i) then t else 0 := by
      intro i
      rw [Finset.sum_eq_single (C.b i)]
      · by_cases ha : a = C.a (next i)
        · simp [ha, div_mul_cancel₀ _ (ne_of_gt (hwpos i))]
        · simp [ha]
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    have heq1 :
        (∑ b : B, ∑ i : Fin C.k,
          (if a = C.a i ∧ b = C.b i then t / wB (C.b i) else 0) * wB b) =
          ∑ i : Fin C.k, if a = C.a i then t else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h1 i
    have heq2 :
        (∑ b : B, ∑ i : Fin C.k,
          (if a = C.a (next i) ∧ b = C.b i then t / wB (C.b i) else 0) * wB b) =
          ∑ i : Fin C.k, if a = C.a (next i) then t else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [heq1, heq2]
    let e : Equiv.Perm (Fin C.k) := ⟨next, prev, hprev_next, hnext_prev⟩
    have hperm := Equiv.sum_comp e (fun i : Fin C.k => if a = C.a i then t else 0)
    simpa [e] using sub_eq_zero.mpr hperm.symm
  let X' : FracAssign E wE wB :=
    { x := x'
      nonneg := fun a b => (hx'_bounds a b).1
      le_one := fun a b => (hx'_bounds a b).2
      support := fun a b hE => by
        have h1 : ∀ i : Fin C.k, ¬ (a = C.a i ∧ b = C.b i) := by
          intro i ⟨ha, hb⟩
          rw [ha, hb] at hE
          have := X.support (C.a i) (C.b i) hE
          linarith [(C.h_fwd i).1]
        have h2 : ∀ i : Fin C.k, ¬ (a = C.a (next i) ∧ b = C.b i) := by
          intro i ⟨ha, hb⟩
          rw [ha, hb] at hE
          have := X.support (C.a (next i)) (C.b i) hE
          linarith [(C.h_bwd i).1]
        simp only [x', hδ_zero a b h1 h2, add_zero, X.support a b hE]
      row_sum := fun b => by
        simp only [x', Finset.sum_add_distrib, X.row_sum b, hrow b, add_zero]
      col_load := fun a => by
        have hsum : ∑ b : B, x' a b * wB b = ∑ b : B, X.x a b * wB b := by
          simp only [x', add_mul, Finset.sum_add_distrib, hcol a, add_zero]
        rw [hsum]
        exact X.col_load a
      zero_integral := fun a b h0 => by
        have h1 : ∀ i : Fin C.k, ¬ (a = C.a i ∧ b = C.b i) := by
          intro i ⟨_, hb⟩; rw [hb] at h0; linarith [hwpos i]
        have h2 : ∀ i : Fin C.k, ¬ (a = C.a (next i) ∧ b = C.b i) := by
          intro i ⟨_, hb⟩; rw [hb] at h0; linarith [hwpos i]
        simp only [x', hδ_zero a b h1 h2, add_zero]
        exact X.zero_integral a b h0 }
  refine ⟨X', ?_⟩
  have hsub :
      (Finset.univ.filter fun p : A × B => 0 < X'.x p.1 p.2 ∧ X'.x p.1 p.2 < 1) ⊂
      (Finset.univ.filter fun p : A × B => 0 < X.x p.1 p.2 ∧ X.x p.1 p.2 < 1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases h1 : ∃ i : Fin C.k, a = C.a i ∧ b = C.b i
      · obtain ⟨i, rfl, rfl⟩ := h1; exact C.h_fwd i
      · by_cases h2 : ∃ i : Fin C.k, a = C.a (next i) ∧ b = C.b i
        · obtain ⟨i, rfl, rfl⟩ := h2; exact C.h_bwd i
        · push Not at h1 h2
          simpa [X', x', hδ_zero a b (fun i h => h1 i h.1 h.2) (fun i h => h2 i h.1 h.2)] using hp
    · intro heq
      rcases le_total t1 t2 with hle | hle
      · have ht_eq : t = t1 := min_eq_left hle
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
          fun i => (1 - X.x (C.a i) (C.b i)) * wB (C.b i)
        have ht1_eq : t1 = (1 - X.x (C.a i) (C.b i)) * wB (C.b i) := hi
        have hmem : (C.a i, C.b i) ∈
            Finset.univ.filter fun p : A × B => 0 < X.x p.1 p.2 ∧ X.x p.1 p.2 < 1 := by
          simp [C.h_fwd i]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, X', x', hδ_fwd i] at hmem
        have h1 : t / wB (C.b i) = 1 - X.x (C.a i) (C.b i) := by
          rw [ht_eq, ht1_eq, mul_div_cancel_right₀ _ (ne_of_gt (hwpos i))]
        linarith [hmem.2]
      · have ht_eq : t = t2 := min_eq_right hle
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne
          fun i => X.x (C.a (next i)) (C.b i) * wB (C.b i)
        have ht2_eq : t2 = X.x (C.a (next i)) (C.b i) * wB (C.b i) := hi
        have hmem : (C.a (next i), C.b i) ∈
            Finset.univ.filter fun p : A × B => 0 < X.x p.1 p.2 ∧ X.x p.1 p.2 < 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.h_bwd i⟩
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, X', x', hδ_bwd i] at hmem
        have h1 : t / wB (C.b i) = X.x (C.a (next i)) (C.b i) := by
          rw [ht_eq, ht2_eq, mul_div_cancel_right₀ _ (ne_of_gt (hwpos i))]
        linarith [hmem.1]
  unfold fracCount
  convert Finset.card_lt_card hsub

/-- An undirected adjacency relation on `A ⊕ B` induced by a bipartite relation `F`. -/
private def bipAdj {A B : Type*} (F : A → B → Prop) : (A ⊕ B) → (A ⊕ B) → Prop
  | .inl a, .inr b => F a b
  | .inr b, .inl a => F a b
  | _, _ => False

/-- A simple walk in `bipAdj F` of length at least `3` whose last vertex is adjacent to an earlier
vertex (other than its immediate predecessor) produces a simple alternating cycle `AltCycle F`. -/
private theorem altCycle_of_back_edge {A B : Type*} {F : A → B → Prop}
    {w : List (A ⊕ B)} (hnd : w.Nodup)
    (hchain : w.IsChain (bipAdj F))
    {idx : ℕ} (hidx : idx + 2 < w.length)
    (hback : bipAdj F (w[w.length - 1]'(by omega)) (w[idx]'(by omega))) :
    Nonempty (AltCycle F) := by
  let c : List (A ⊕ B) := w.drop idx
  have hc_len : 3 ≤ c.length := by simp [c]; omega
  have hc_nd : c.Nodup := hnd.sublist (List.drop_sublist idx w)
  have hc_chain : c.IsChain (bipAdj F) := by
    have htake : w.take idx ++ c = w := List.take_append_drop idx w
    rw [← htake] at hchain
    exact (List.isChain_append.mp hchain).2.1
  have hc_close : bipAdj F (c[c.length - 1]'(by omega)) (c[0]'(by omega)) := by
    have hlast : c[c.length - 1]'(by omega) = w[w.length - 1]'(by omega) := by
      simp only [c, List.getElem_drop, List.length_drop]
      congr 1; omega
    have hfirst : c[0]'(by omega) = w[idx]'(by omega) := by simp [c]
    rw [hlast, hfirst]
    exact hback
  have halt : ∀ j : ℕ, (hj : j + 1 < c.length) →
      bipAdj F (c[j]'(by omega)) (c[j + 1]'hj) := fun j hj =>
    List.isChain_iff_getElem.mp hc_chain j hj
  have hpar : ∀ j : ℕ, (hj : j < c.length) →
      (c[j]'hj).isLeft = if j % 2 = 0 then (c[0]'(by omega)).isLeft
        else !(c[0]'(by omega)).isLeft := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep := halt j hj
      have hprev := ih (by omega)
      cases h1 : c[j]'(by omega) <;> cases h2 : c[j + 1]'hj <;>
        simp only [h1, h2, bipAdj, Sum.isLeft_inl, Sum.isLeft_inr] at hstep hprev ⊢
      · by_cases hp : j % 2 = 0
        · have h1' : (j + 1) % 2 ≠ 0 := by omega
          simp only [hp, h1', ↓reduceIte] at hprev ⊢
          cases hL : (c[0]'(by omega)).isLeft <;> rw [hL] at hprev <;> simp at hprev ⊢
        · have h1' : (j + 1) % 2 = 0 := by omega
          simp only [hp, h1', ↓reduceIte] at hprev ⊢
          cases hL : (c[0]'(by omega)).isLeft with
          | false => rfl
          | true => rw [hL] at hprev; simp at hprev
      · by_cases hp : j % 2 = 0
        · have h1' : (j + 1) % 2 ≠ 0 := by omega
          simp only [hp, h1', ↓reduceIte] at hprev ⊢
          cases hL : (c[0]'(by omega)).isLeft <;> rw [hL] at hprev <;> simp at hprev ⊢
        · have h1' : (j + 1) % 2 = 0 := by omega
          simp only [hp, h1', ↓reduceIte] at hprev ⊢
          cases hL : (c[0]'(by omega)).isLeft with
          | false => rw [hL] at hprev; simp at hprev
          | true => rfl
  have heven : c.length % 2 = 0 := by
    have hp := hpar (c.length - 1) (by omega)
    cases h1 : c[c.length - 1]'(by omega) <;> cases h2 : c[0]'(by omega) <;>
      simp [h1, h2, bipAdj] at hc_close hp
    · omega
    · omega
  have hlen4 : 4 ≤ c.length := by omega
  let d : List (A ⊕ B) :=
    if (c[0]'(by omega)).isLeft then c else c.tail ++ [c[0]'(by omega)]
  have hd_len : d.length = c.length := by
    unfold d
    split_ifs
    · rfl
    · simp; omega
  have hd_nd : d.Nodup := by
    unfold d
    split_ifs
    · exact hc_nd
    · obtain ⟨x, xs, hcons⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by
        intro hnil; simp [hnil] at hc_len)
      have hhead : c[0]'(by omega) = x := by simp [hcons]
      have htail : c.tail = xs := by simp [hcons]
      rw [hhead, htail]
      rw [hcons] at hc_nd
      exact (List.perm_append_singleton x xs).nodup_iff.mpr hc_nd
  have hd_adj : ∀ j : ℕ, (hj : j < d.length) →
      bipAdj F (d[j]'hj) (d[(j + 1) % d.length]'(Nat.mod_lt _ (by omega))) := by
    intro j hj
    unfold d
    split_ifs with hL
    · have hjc : j < c.length := by simpa [d, hL] using hj
      by_cases hlast : j + 1 < c.length
      · simp only [Nat.mod_eq_of_lt hlast]; exact halt j hlast
      · have hj1 : j = c.length - 1 := by omega
        have hmod : (j + 1) % c.length = 0 := by
          have : j + 1 = c.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        have heq : c[j]'hjc = c[c.length - 1]'(by omega) := by congr 1
        rw [heq]; exact hc_close
    · have hcpos : 0 < c.length := by omega
      have hd_get : ∀ r : ℕ, (hr : r < (c.tail ++ [c[0]'hcpos]).length) →
          (c.tail ++ [c[0]'hcpos])[r]'hr = c[(r + 1) % c.length]'(Nat.mod_lt _ hcpos) := by
        intro r hr
        by_cases hlt : r < c.tail.length
        · rw [List.getElem_append_left hlt, List.getElem_tail]
          have h1 : r + 1 < c.length := by simp at hlt; omega
          simp [Nat.mod_eq_of_lt h1]
        · have hr1 : r = c.length - 1 := by simp at hlt hr; omega
          rw [List.getElem_append_right (by omega)]
          have hmod : (r + 1) % c.length = 0 := by
            have : r + 1 = c.length := by omega
            rw [this, Nat.mod_self]
          simp [hmod]
      have hlen_eq : (c.tail ++ [c[0]'hcpos]).length = c.length := by simp; omega
      have hj' : j < (c.tail ++ [c[0]'hcpos]).length := by simpa [d, hL] using hj
      have hnext' : (j + 1) % (c.tail ++ [c[0]'hcpos]).length <
          (c.tail ++ [c[0]'hcpos]).length := Nat.mod_lt _ (by omega)
      rw [hd_get j hj', hd_get ((j + 1) % (c.tail ++ [c[0]'hcpos]).length) hnext']
      have hmod2 : ((j + 1) % (c.tail ++ [c[0]'hcpos]).length + 1) % c.length =
          ((j + 1) % c.length + 1) % c.length := by simp [hlen_eq]
      simp only [hmod2]
      set r := (j + 1) % c.length
      have hr : r < c.length := Nat.mod_lt _ hcpos
      by_cases hlast : r + 1 < c.length
      · have hstep := halt r hlast
        have hmod : (r + 1) % c.length = r + 1 := Nat.mod_eq_of_lt hlast
        have heq : c[(r + 1) % c.length]'(Nat.mod_lt _ hcpos) = c[r + 1]'hlast := by congr 1
        rw [heq]; exact hstep
      · have hr1 : r = c.length - 1 := by omega
        have hm0 : (r + 1) % c.length = 0 := by
          have : r + 1 = c.length := by omega
          rw [this, Nat.mod_self]
        have heq1 : c[r]'hr = c[c.length - 1]'(by omega) := by congr 1
        have heq2 : c[(r + 1) % c.length]'(Nat.mod_lt _ hcpos) = c[0]'(by omega) := by congr 1
        rw [heq1, heq2]; exact hc_close
  have hd0_left : (d[0]'(by omega)).isLeft = true := by
    unfold d
    split_ifs with hL
    · exact hL
    · have h0 := halt 0 (by omega)
      have hget : (c.tail ++ [c[0]'(by omega)])[0]'(by simp) = c[1]'(by omega) := by
        rw [List.getElem_append_left (by simp; omega)]
        exact List.getElem_tail (by simp; omega)
      rw [hget]
      cases hc0 : c[0]'(by omega) <;> cases hc1 : c[1]'(by omega) <;>
        simp [hc0, hc1, bipAdj] at hL h0 ⊢
  have hd_par : ∀ j : ℕ, (hj : j < d.length) →
      (d[j]'hj).isLeft = (j % 2 == 0) := by
    intro j
    induction j with
    | zero => intro _; simpa using hd0_left
    | succ j ih =>
      intro hj
      have hstep := hd_adj j (by omega)
      simp only [Nat.mod_eq_of_lt hj] at hstep
      have hprev := ih (by omega)
      cases h1 : d[j]'(by omega) <;> cases h2 : d[j + 1]'hj <;>
        simp [h1, h2, bipAdj] at hstep hprev ⊢ <;> omega
  let k := d.length / 2
  have hk2 : 2 ≤ k := by omega
  have h2k : 2 * k = d.length := by omega
  have h_even_ex : ∀ i : Fin k, ∃ a : A, d[2 * i.1]'(by omega) = Sum.inl a := by
    intro i
    have hl := hd_par (2 * i.1) (by omega)
    cases h : d[2 * i.1]'(by omega) with
    | inl a => exact ⟨a, rfl⟩
    | inr b => simp [h] at hl
  have h_odd_ex : ∀ i : Fin k, ∃ b : B, d[2 * i.1 + 1]'(by omega) = Sum.inr b := by
    intro i
    have hl := hd_par (2 * i.1 + 1) (by omega)
    cases h : d[2 * i.1 + 1]'(by omega) with
    | inl a => simp [h] at hl
    | inr b => exact ⟨b, rfl⟩
  let aFn : Fin k → A := fun i => (h_even_ex i).choose
  let bFn : Fin k → B := fun i => (h_odd_ex i).choose
  have ha_spec : ∀ i : Fin k, d[2 * i.1]'(by omega) = Sum.inl (aFn i) :=
    fun i => (h_even_ex i).choose_spec
  have hb_spec : ∀ i : Fin k, d[2 * i.1 + 1]'(by omega) = Sum.inr (bFn i) :=
    fun i => (h_odd_ex i).choose_spec
  refine ⟨⟨k, hk2, aFn, bFn, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have hget : d[2 * i.1]'(by omega) = d[2 * j.1]'(by omega) := by
      rw [ha_spec i, ha_spec j, hij]
    have hidx_eq := (List.nodup_iff_injective_getElem.mp hd_nd)
      (a₁ := ⟨2 * i.1, by omega⟩) (a₂ := ⟨2 * j.1, by omega⟩) hget
    ext; have := congrArg Fin.val hidx_eq; dsimp at this; omega
  · intro i j hij
    have hget : d[2 * i.1 + 1]'(by omega) = d[2 * j.1 + 1]'(by omega) := by
      rw [hb_spec i, hb_spec j, hij]
    have hidx_eq := (List.nodup_iff_injective_getElem.mp hd_nd)
      (a₁ := ⟨2 * i.1 + 1, by omega⟩) (a₂ := ⟨2 * j.1 + 1, by omega⟩) hget
    ext; have := congrArg Fin.val hidx_eq; dsimp at this; omega
  · intro i
    have hstep := hd_adj (2 * i.1) (by omega)
    have hmod : (2 * i.1 + 1) % d.length = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at hstep
    rw [ha_spec i, hb_spec i] at hstep
    exact hstep
  · intro i
    have hstep := hd_adj (2 * i.1 + 1) (by omega)
    have hmod : (2 * i.1 + 1 + 1) % d.length = 2 * ((i.1 + 1) % k) := by
      by_cases hlast : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
      · have h1 : i.1 + 1 = k := by omega
        have h2 : 2 * i.1 + 1 + 1 = d.length := by omega
        rw [h1, Nat.mod_self, h2, Nat.mod_self]
    have hget : d[(2 * i.1 + 1 + 1) % d.length]'(Nat.mod_lt _ (by omega)) =
        Sum.inl (aFn ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      have := ha_spec ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      simpa only [hmod] using this
    rw [hb_spec i, hget] at hstep
    exact hstep

/-- In an acyclic bipartite relation `F` where every active vertex `b ∈ B₁` has at least two
neighbors in `A₁`, there is an injective matching `g : B₁ → A₁` along `F`. -/
private theorem exists_inj_matching_of_acyclic {A B : Type*} {F : A → B → Prop}
    [DecidableRel F] (hacyc : IsEmpty (AltCycle F)) [Nonempty A] :
    ∀ (B₁ : Finset B) (A₁ : Finset A),
      (∀ b ∈ B₁, 2 ≤ (A₁.filter fun a => F a b).card) →
      ∃ g : B → A, (∀ b ∈ B₁, g b ∈ A₁ ∧ F (g b) b) ∧ Set.InjOn g B₁ := by
  classical
  intro B₁
  induction hcard : B₁.card using Nat.strong_induction_on generalizing B₁ with
  | ind m ih =>
    intro A₁ hdeg
    by_cases hB : B₁ = ∅
    · subst hB
      exact ⟨fun _ => Classical.arbitrary A, by simp, by simp⟩
    · have hBne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
      let ValidWalk (w : List (A ⊕ B)) : Prop :=
        w ≠ [] ∧ w.Nodup ∧ w.IsChain (bipAdj F) ∧
          ∀ u ∈ w, match u with | .inl a => a ∈ A₁ | .inr b => b ∈ B₁
      have hexW : ∃ w, ValidWalk w := by
        obtain ⟨b₀, hb₀⟩ := hBne
        exact ⟨[.inr b₀], by simp, List.nodup_singleton _, List.isChain_singleton _,
          fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hb₀⟩
      have hlen_bound : ∀ w, ValidWalk w → w.length ≤ A₁.card + B₁.card := by
        intro w ⟨_, hnd, _, hmem⟩
        have hsub : w.toFinset ⊆ A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            B₁.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          intro u hu
          have h := hmem u (List.mem_toFinset.mp hu)
          cases u with
          | inl a => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, h, rfl⟩)
          | inr b => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, h, rfl⟩)
        calc
          w.length = w.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                B₁.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_le_card hsub
          _ ≤ (A₁.map ⟨Sum.inl, Sum.inl_injective⟩).card +
                (B₁.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_union_le _ _
          _ = A₁.card + B₁.card := by simp
      let Slen : Finset ℕ := (Finset.range (A₁.card + B₁.card + 1)).filter fun k =>
        ∃ w, ValidWalk w ∧ w.length = k
      have hSne : Slen.Nonempty := by
        obtain ⟨w, hw⟩ := hexW
        exact ⟨w.length, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_bound w hw)), w, hw, rfl⟩⟩
      obtain ⟨w, hw, hwlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem Slen hSne)).2
      have hmax : ∀ w', ValidWalk w' → w'.length ≤ w.length := by
        intro w' hw'
        rw [hwlen]
        exact Finset.le_max' Slen w'.length (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_bound w' hw')), w', hw', rfl⟩)
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw.1
      have hno_ext : ∀ v : A ⊕ B,
          (match v with | .inl a => a ∈ A₁ | .inr b => b ∈ B₁) →
          bipAdj F (w[w.length - 1]'(by omega)) v → v ∈ w := by
        intro v hv hadj
        by_contra hnot
        let w' := w ++ [v]
        have hw' : ValidWalk w' := by
          refine ⟨by simp [w'], ?_, ?_, ?_⟩
          · exact List.nodup_append.mpr ⟨hw.2.1, List.nodup_singleton v,
              fun x hx y hy heq => by
                simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx⟩
          · refine List.isChain_append.mpr ⟨hw.2.2.1, List.isChain_singleton v, ?_⟩
            intro x hx y hy
            simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
            subst hy
            have hx_eq : x = w[w.length - 1]'(by omega) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
              exact (Option.some.inj hx).symm
            rw [hx_eq]; exact hadj
          · intro u hu
            simp only [w', List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl
            · exact hw.2.2.2 u hu
            · exact hv
        have hle := hmax w' hw'
        simp only [w', List.length_append, List.length_singleton] at hle
        omega
      have hneigh_pred : ∀ v : A ⊕ B,
          (match v with | .inl a => a ∈ A₁ | .inr b => b ∈ B₁) →
          bipAdj F (w[w.length - 1]'(by omega)) v →
          ∃ h2 : 2 ≤ w.length, v = w[w.length - 2]'(by omega) := by
        intro v hv hadj
        have hvmem : v ∈ w := hno_ext v hv hadj
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hvmem
        have hne_last : idx ≠ w.length - 1 := by
          intro heq
          have hself : bipAdj F (w[w.length - 1]'(by omega)) (w[w.length - 1]'(by omega)) := by
            simpa [heq] using hadj
          cases h : w[w.length - 1]'(by omega) <;> simp [h, bipAdj] at hself
        by_cases hlt : idx + 2 < w.length
        · exact absurd (altCycle_of_back_edge hw.2.1 hw.2.2.1 hlt hadj)
            (not_nonempty_iff.mpr hacyc)
        · have h2 : 2 ≤ w.length := by omega
          refine ⟨h2, ?_⟩
          congr 1; omega
      cases hlast : w[w.length - 1]'(by omega) with
      | inr b =>
        have hbmem : b ∈ B₁ := by
          have := hw.2.2.2 (w[w.length - 1]'(by omega)) (List.getElem_mem _)
          simpa [hlast] using this
        have h2deg := hdeg b hbmem
        obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (A₁.filter fun a => F a b).card)
        simp only [Finset.mem_filter] at ha₁ ha₂
        have hadj1 : bipAdj F (w[w.length - 1]'(by omega)) (.inl a₁) := by
          rw [hlast]; exact ha₁.2
        have hadj2 : bipAdj F (w[w.length - 1]'(by omega)) (.inl a₂) := by
          rw [hlast]; exact ha₂.2
        obtain ⟨_, heq1⟩ := hneigh_pred (.inl a₁) ha₁.1 hadj1
        obtain ⟨_, heq2⟩ := hneigh_pred (.inl a₂) ha₂.1 hadj2
        exact absurd (Sum.inl.inj (heq1.trans heq2.symm)) hne12
      | inl aStar =>
        have haStar_mem : aStar ∈ A₁ := by
          have := hw.2.2.2 (w[w.length - 1]'(by omega)) (List.getElem_mem _)
          simpa [hlast] using this
        have hw2 : 2 ≤ w.length := by
          obtain ⟨b₀, hb₀⟩ := hBne
          have hposdeg : 0 < (A₁.filter fun a => F a b₀).card := by
            have := hdeg b₀ hb₀; omega
          obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hposdeg
          simp only [Finset.mem_filter] at ha₀
          have hw2' : ValidWalk [.inr b₀, .inl a₀] := by
            refine ⟨by simp, by simp, ?_, ?_⟩
            · simp [bipAdj, ha₀.2]
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hb₀
              · exact ha₀.1
          exact hmax _ hw2'
        have hstep := List.isChain_iff_getElem.mp hw.2.2.1 (w.length - 2) (by omega)
        have hidx_last : w.length - 2 + 1 = w.length - 1 := by omega
        cases hprev : w[w.length - 2]'(by omega) with
        | inl a' =>
          have : bipAdj F (.inl a') (.inl aStar) := by
            simpa [hprev, hidx_last, hlast] using hstep
          simp [bipAdj] at this
        | inr bStar =>
          have hbStar_mem : bStar ∈ B₁ := by
            have := hw.2.2.2 (w[w.length - 2]'(by omega)) (List.getElem_mem _)
            simpa [hprev] using this
          have hFstar : F aStar bStar := by
            have : bipAdj F (.inr bStar) (.inl aStar) := by
              simpa [hprev, hidx_last, hlast] using hstep
            exact this
          have huniq : ∀ b ∈ B₁, F aStar b → b = bStar := by
            intro b hb hFab
            have hadj : bipAdj F (w[w.length - 1]'(by omega)) (.inr b) := by
              rw [hlast]; exact hFab
            obtain ⟨_, heq⟩ := hneigh_pred (.inr b) hb hadj
            rw [hprev] at heq
            exact Sum.inr.inj heq
          let B₁' := B₁.erase bStar
          let A₁' := A₁.erase aStar
          have hcard' : B₁'.card < m := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hbStar_mem
          have hdeg' : ∀ b ∈ B₁', 2 ≤ (A₁'.filter fun a => F a b).card := by
            intro b hb
            have hb_ne : b ≠ bStar := (Finset.mem_erase.mp hb).1
            have hb_in : b ∈ B₁ := (Finset.mem_erase.mp hb).2
            have heq_f : A₁'.filter (fun a => F a b) = A₁.filter (fun a => F a b) := by
              ext a
              simp only [A₁', Finset.mem_filter, Finset.mem_erase]
              constructor
              · intro ⟨⟨_, ha⟩, hF⟩; exact ⟨ha, hF⟩
              · intro ⟨ha, hF⟩
                refine ⟨⟨?_, ha⟩, hF⟩
                intro rfl
                exact hb_ne (huniq b hb_in hF)
            rw [heq_f]
            exact hdeg b hb_in
          obtain ⟨g', hg'mem, hg'inj⟩ := ih B₁'.card hcard' B₁' rfl A₁' hdeg'
          let g : B → A := fun b => if b = bStar then aStar else g' b
          refine ⟨g, ?_, ?_⟩
          · intro b hb
            by_cases hbb : b = bStar
            · subst hbb; simp [g, haStar_mem, hFstar]
            · have hb' : b ∈ B₁' := Finset.mem_erase.mpr ⟨hbb, hb⟩
              have hg'b := hg'mem b hb'
              simp only [g, hbb, ↓reduceIte]
              exact ⟨Finset.mem_of_mem_erase hg'b.1, hg'b.2⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            by_cases h1 : b₁ = bStar <;> by_cases h2 : b₂ = bStar
            · rw [h1, h2]
            · subst h1
              have hb₂' : b₂ ∈ B₁' := Finset.mem_erase.mpr ⟨h2, hb₂⟩
              have hg'2 := (hg'mem b₂ hb₂').1
              simp only [g, ↓reduceIte, h2] at heq
              exact absurd heq.symm (Finset.mem_erase.mp hg'2).1
            · subst h2
              have hb₁' : b₁ ∈ B₁' := Finset.mem_erase.mpr ⟨h1, hb₁⟩
              have hg'1 := (hg'mem b₁ hb₁').1
              simp only [g, h1, ↓reduceIte] at heq
              exact absurd heq (Finset.mem_erase.mp hg'1).1
            · simp only [g, h1, h2, ↓reduceIte] at heq
              exact hg'inj (Finset.mem_erase.mpr ⟨h1, hb₁⟩) (Finset.mem_erase.mpr ⟨h2, hb₂⟩) heq

end AssignmentProof

/-- **Assignment Lemma** (Lemma 4, `main.tex:292-297`; Becker and Paul, 2019, Lemma 1):
Given a bipartite graph `E ⊆ A × B` where every `b ∈ B` has a nonempty neighborhood, edge weights
`wE a b ≥ 0`, and vertex weights `0 ≤ wB b ≤ ∑_{a ∈ N(b)} wE a b`, there exists an assignment
`f : B → A` with `E (f b) b` for all `b ∈ B` such that for every `a ∈ A`,
`(∑_{b : f b = a} wB b) - (∑_{b : E a b} wE a b) ≤ max_{b ∈ B} wB b`. -/
theorem lem_assignment {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (E : A → B → Prop) [DecidableRel E]
    (wE : A → B → ℝ) (wB : B → ℝ)
    (hN : ∀ b : B, ∃ a : A, E a b)
    (hwE : ∀ a b, E a b → 0 ≤ wE a b)
    (hwB_nonneg : ∀ b, 0 ≤ wB b)
    (hwB_le : ∀ b, wB b ≤ ∑ a ∈ Finset.univ.filter (fun a => E a b), wE a b) :
    ∃ f : B → A, (∀ b, E (f b) b) ∧
      ∀ a : A,
        (∑ b ∈ Finset.univ.filter (fun b => f b = a), wB b) -
          (∑ b ∈ Finset.univ.filter (fun b => E a b), wE a b) ≤ maxWeight wB := by
  classical
  let x0 : A → B → ℝ := fun a b =>
    if wB b = 0 then
      if a = (hN b).choose then 1 else 0
    else
      if E a b then wE a b / (∑ a' ∈ Finset.univ.filter (fun a' => E a' b), wE a' b) else 0
  have hSpos : ∀ b, wB b ≠ 0 → 0 < ∑ a' ∈ Finset.univ.filter (fun a' => E a' b), wE a' b := by
    intro b hne
    have hpos : 0 < wB b := lt_of_le_of_ne (hwB_nonneg b) hne.symm
    exact lt_of_lt_of_le hpos (hwB_le b)
  let X0 : FracAssign E wE wB :=
    { x := x0
      nonneg := fun a b => by
        dsimp only [x0]
        by_cases h0 : wB b = 0
        · simp only [h0, ↓reduceIte]; split_ifs <;> linarith
        · simp only [h0, ↓reduceIte]
          split_ifs with hE
          · exact div_nonneg (hwE a b hE) (hSpos b h0).le
          · exact le_rfl
      le_one := fun a b => by
        dsimp only [x0]
        by_cases h0 : wB b = 0
        · simp only [h0, ↓reduceIte]; split_ifs <;> linarith
        · simp only [h0, ↓reduceIte]
          split_ifs with hE
          · rw [div_le_one (hSpos b h0)]
            exact Finset.single_le_sum (fun a' ha' => hwE a' b (Finset.mem_filter.mp ha').2)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hE⟩)
          · exact zero_le_one
      support := fun a b hnot => by
        dsimp only [x0]
        by_cases h0 : wB b = 0
        · simp only [h0, ↓reduceIte]
          split_ifs with h1
          · subst h1; exact absurd (hN b).choose_spec hnot
          · rfl
        · simp only [h0, hnot, ↓reduceIte]
      row_sum := fun b => by
        dsimp only [x0]
        by_cases h0 : wB b = 0
        · simp only [h0, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [h0, ↓reduceIte]
          rw [← Finset.sum_filter, ← Finset.sum_div, div_self (ne_of_gt (hSpos b h0))]
      col_load := fun a => by
        have hstep : ∀ b : B, x0 a b * wB b ≤ if E a b then wE a b else 0 := by
          intro b
          dsimp only [x0]
          by_cases h0 : wB b = 0
          · simp only [h0, ↓reduceIte, mul_zero]
            split_ifs with hE
            · exact hwE a b hE
            · exact le_rfl
          · simp only [h0, ↓reduceIte]
            split_ifs with hE
            · have hpos := hSpos b h0
              have hle : wB b / (∑ a' ∈ Finset.univ.filter (fun a' => E a' b), wE a' b) ≤ 1 :=
                (div_le_one hpos).mpr (hwB_le b)
              calc
                wE a b / (∑ a' ∈ Finset.univ.filter (fun a' => E a' b), wE a' b) * wB b
                  = wE a b * (wB b / (∑ a' ∈ Finset.univ.filter (fun a' => E a' b), wE a' b)) := by
                    ring
                _ ≤ wE a b * 1 := mul_le_mul_of_nonneg_left hle (hwE a b hE)
                _ = wE a b := mul_one _
            · simp
        calc
          ∑ b : B, x0 a b * wB b ≤ ∑ b : B, if E a b then wE a b else 0 :=
            Finset.sum_le_sum fun b _ => hstep b
          _ = ∑ b ∈ Finset.univ.filter (fun b => E a b), wE a b := by
            rw [Finset.sum_filter]
      zero_integral := fun a b h0 => by
        dsimp only [x0]
        simp only [h0, ↓reduceIte]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl }
  have hex_k : ∃ k : ℕ, ∃ X : FracAssign E wE wB, fracCount X = k := ⟨fracCount X0, X0, rfl⟩
  let kmin := Nat.find hex_k
  obtain ⟨X, hXk⟩ := Nat.find_spec hex_k
  let F : A → B → Prop := fun a b => 0 < X.x a b ∧ X.x a b < 1
  have hacyc : IsEmpty (AltCycle F) := by
    refine ⟨fun C => ?_⟩
    obtain ⟨X', hlt⟩ := reduce_altCycle hwB_nonneg X C
    have hlt' : fracCount X' < Nat.find hex_k := by rw [← hXk]; exact hlt
    exact Nat.find_min hex_k hlt' ⟨X', rfl⟩
  let B₁ : Finset B := Finset.univ.filter fun b => ∃ a : A, F a b
  have hdeg : ∀ b ∈ B₁, 2 ≤ (Finset.univ.filter fun a => F a b).card := by
    intro b hb
    obtain ⟨a₀, ha₀⟩ := (Finset.mem_filter.mp hb).2
    by_contra hlt
    have hle1 : (Finset.univ.filter fun a => F a b).card ≤ 1 := by omega
    have hmem0 : a₀ ∈ Finset.univ.filter fun a => F a b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩
    have heq_sing : Finset.univ.filter (fun a => F a b) = {a₀} := by
      have hcard1 := Finset.card_le_one.mp hle1
      ext a
      simp only [Finset.mem_singleton]
      exact ⟨fun ha => hcard1 a ha a₀ hmem0, fun h => h ▸ hmem0⟩
    have hother : ∀ a : A, a ≠ a₀ → X.x a b = 0 ∨ X.x a b = 1 := by
      intro a hne
      have hnotF : ¬ F a b := by
        intro hF
        have : a ∈ Finset.univ.filter (fun a => F a b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hF⟩
        rw [heq_sing, Finset.mem_singleton] at this
        exact hne this
      have h0 := X.nonneg a b
      have h1 := X.le_one a b
      by_cases hz : X.x a b = 0
      · exact Or.inl hz
      · by_cases ho : X.x a b = 1
        · exact Or.inr ho
        · exact absurd ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩ hnotF
    have hsum1 := X.row_sum b
    have hsplit : ∑ a : A, X.x a b = X.x a₀ b + ∑ a ∈ Finset.univ.erase a₀, X.x a b :=
      (Finset.add_sum_erase Finset.univ (fun a => X.x a b) (Finset.mem_univ a₀)).symm
    by_cases hex1 : ∃ a ∈ Finset.univ.erase a₀, X.x a b = 1
    · obtain ⟨a₁, ha₁, hx1⟩ := hex1
      have hge1 : 1 ≤ ∑ a ∈ Finset.univ.erase a₀, X.x a b := by
        calc
          1 = X.x a₁ b := hx1.symm
          _ ≤ ∑ a ∈ Finset.univ.erase a₀, X.x a b :=
            Finset.single_le_sum (fun a _ => X.nonneg a b) ha₁
      linarith [ha₀.1]
    · push Not at hex1
      have hzero : ∑ a ∈ Finset.univ.erase a₀, X.x a b = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rcases hother a (Finset.mem_erase.mp ha).1 with h | h
        · exact h
        · exact absurd h (hex1 a ha)
      linarith [ha₀.2]
  have hint_ex : ∀ b : B, b ∉ B₁ → ∃ a : A, X.x a b = 1 ∧ E a b := by
    intro b hb
    have hnotF : ∀ a : A, ¬ F a b := fun a hF =>
      hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, hF⟩)
    by_contra hno1
    push Not at hno1
    have hall0 : ∀ a : A, X.x a b = 0 := by
      intro a
      by_cases hE : E a b
      · have hne1 : X.x a b ≠ 1 := fun h1 => hno1 a h1 hE
        have h0 := X.nonneg a b
        have h1 := X.le_one a b
        by_contra hne0
        exact hnotF a ⟨lt_of_le_of_ne h0 (Ne.symm hne0), lt_of_le_of_ne h1 hne1⟩
      · exact X.support a b hE
    have := X.row_sum b
    simp [hall0] at this
  by_cases hB₁ : B₁ = ∅
  · let f : B → A := fun b => (hint_ex b (by simp [hB₁])).choose
    refine ⟨f, fun b => (hint_ex b (by simp [hB₁])).choose_spec.2, fun a => ?_⟩
    have hle_load :
        ∑ b ∈ Finset.univ.filter (fun b => f b = a), wB b ≤ ∑ b : B, X.x a b * wB b := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs with hfa
      · have hx1 : X.x (f b) b = 1 := (hint_ex b (by simp [hB₁])).choose_spec.1
        rw [hfa] at hx1
        simp [hx1]
      · exact mul_nonneg (X.nonneg a b) (hwB_nonneg b)
    linarith [X.col_load a, maxWeight_nonneg hwB_nonneg]
  · have hneA : Nonempty A := by
      obtain ⟨b₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hB₁
      obtain ⟨a₀, _⟩ := hN b₀
      exact ⟨a₀⟩
    obtain ⟨g, hg_mem, hg_inj⟩ :=
      exists_inj_matching_of_acyclic hacyc B₁ Finset.univ hdeg
    let f : B → A := fun b =>
      if h : b ∈ B₁ then g b else (hint_ex b h).choose
    refine ⟨f, ?_, ?_⟩
    · intro b
      unfold f
      split_ifs with hb
      · have hF := (hg_mem b hb).2
        by_contra hnotE
        have := X.support (g b) b hnotE
        linarith [hF.1]
      · exact (hint_ex b hb).choose_spec.2
    · intro a
      let S_int := (Finset.univ.filter fun b => f b = a).filter fun b => b ∉ B₁
      let S_frac := (Finset.univ.filter fun b => f b = a).filter fun b => b ∈ B₁
      have hsplit :
          ∑ b ∈ Finset.univ.filter (fun b => f b = a), wB b =
            (∑ b ∈ S_int, wB b) + (∑ b ∈ S_frac, wB b) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not _ (fun b => b ∈ B₁) wB).symm
      have hint_le : ∑ b ∈ S_int, wB b ≤ ∑ b : B, X.x a b * wB b := by
        calc
          ∑ b ∈ S_int, wB b = ∑ b : B, if b ∈ S_int then wB b else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ ∑ b : B, X.x a b * wB b := by
            refine Finset.sum_le_sum fun b _ => ?_
            split_ifs with hb
            · have hb1 : f b = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
              have hb2 : b ∉ B₁ := (Finset.mem_filter.mp hb).2
              have hfb : f b = (hint_ex b hb2).choose := by simp only [f, hb2, ↓reduceDIte]
              have hx1 : X.x a b = 1 := by
                rw [← hb1, hfb]
                exact (hint_ex b hb2).choose_spec.1
              simp [hx1]
            · exact mul_nonneg (X.nonneg a b) (hwB_nonneg b)
      have hfrac_card : S_frac.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ => ?_
        have h1B : b₁ ∈ B₁ := (Finset.mem_filter.mp hb₁).2
        have h2B : b₂ ∈ B₁ := (Finset.mem_filter.mp hb₂).2
        have h1a : f b₁ = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
        have h2a : f b₂ = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).2
        have hg1 : g b₁ = a := by simpa [f, h1B] using h1a
        have hg2 : g b₂ = a := by simpa [f, h2B] using h2a
        exact hg_inj h1B h2B (hg1.trans hg2.symm)
      have hfrac_le : ∑ b ∈ S_frac, wB b ≤ maxWeight wB := by
        by_cases hemp : S_frac = ∅
        · rw [hemp, Finset.sum_empty]
          exact maxWeight_nonneg hwB_nonneg
        · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have heq : S_frac = {b} := by
            ext x
            simp only [Finset.mem_singleton]
            exact ⟨fun hx => Finset.card_le_one.mp hfrac_card x hx b hb, fun h => h ▸ hb⟩
          rw [heq, Finset.sum_singleton]
          exact le_maxWeight wB b
      linarith [hsplit, hint_le, hfrac_le, X.col_load a]

end Papers.arxiv_2209_05520

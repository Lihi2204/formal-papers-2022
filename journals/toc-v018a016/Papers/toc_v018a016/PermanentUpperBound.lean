module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.ConcreteMaps
public import Papers.toc_v018a016.ExecutionTrees

import CslibFrontier.Foundations.Data.Matrix.Ryser
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Permanent Upper Bound via Ryser's Formula (§5.8: Lemma 5.13)

This module formalizes Section 5.8 (Lemma 5.13) of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **`permRyserRealization`**: a loopless tensor network realization of `permMap F n hn` over any
  commutative ring `F` implementing Ryser's inclusion-exclusion formula
  (`Matrix.permanent_eq_ryser_bool` from `CslibFrontier.Foundations.Data.Matrix.Ryser`) via a
  bit-cascading subset-sum chain for each row `i : Fin n`.
* **`lemma_5_13_permanent`**: for every `n ≥ 1`, `permMap F n hn` admits an exact loopless tensor
  network realization and binary execution tree with `execTreeCost ≤ 3 * 2^n`,
  `mapCost ≤ 3 * 2^n`, and `execTreeOpCount ≤ 17 * 2^n * n` (`O(2^n n)` operations).
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Arithmetic identities for the cascading-bit subset-sum schedule -/

private theorem ryser_step_bound (u : ℕ) (hu : 1 ≤ u) :
    u * (u + 1) ≤ 3 * 2 ^ (u - 1) := by
  induction u with
  | zero => omega
  | succ m ih =>
    rcases m with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have ih' := ih (by omega)
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel] at ih' ⊢
      nlinarith

private theorem ryser_init_bound (n : ℕ) : n * (n + 1) ≤ 3 * 2 ^ n := by
  rcases n with _ | m
  · simp
  · have h := ryser_step_bound (m + 1) (by omega)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    simp only [Nat.add_sub_cancel] at h
    nlinarith

private theorem ryser_sum_identity (n : ℕ) :
    (∑ t ∈ Finset.range n, 2 ^ (t + 1) * (n - t + 1) * (n - t)) +
      2 * (n ^ 2 + 5 * n + 8) = 16 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        (∑ t ∈ Finset.range m, 2 ^ (t + 1 + 1) * (m + 1 - (t + 1) + 1) * (m + 1 - (t + 1))) =
        2 * ∑ t ∈ Finset.range m, 2 ^ (t + 1) * (m - t + 1) * (m - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : m + 1 - (t + 1) = m - t := Nat.succ_sub_succ m t
      rw [hsub, pow_succ (2 : ℕ) (t + 1)]
      ring
    rw [hshift]
    simp only [Nat.zero_add, Nat.sub_zero, pow_one]
    have hpow : 16 * 2 ^ (m + 1) = 2 * (16 * 2 ^ m) := by rw [pow_succ]; ring
    linarith [ih, show 2 * ((m + 1) ^ 2 + 5 * (m + 1) + 8) + 2 * (m + 1 + 1) * (m + 1) =
      2 * (2 * (m ^ 2 + 5 * m + 8)) by ring]

/-! ### Ryser identity on indicator matrices -/

private theorem ryser_indicator_bijective {F : Type*} [CommRing F] {n : ℕ}
    (j : Fin n → Fin n) :
    (∑ S : Fin n → Bool,
      (∏ k : Fin n, if S k then (1 : F) else -1) *
        ∏ i : Fin n, if S (j i) then (1 : F) else 0) =
      if Function.Bijective j then (1 : F) else 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i k => if k = j i then 1 else 0
  have hryser := Matrix.permanent_eq_ryser_bool M
  have hrhs :
      (∑ S : Fin n → Bool,
        (∏ k : Fin n, if S k then (1 : F) else -1) *
          ∏ i : Fin n, ∑ k : Fin n, if S k then M i k else 0) =
      ∑ S : Fin n → Bool,
        (∏ k : Fin n, if S k then (1 : F) else -1) *
          ∏ i : Fin n, if S (j i) then (1 : F) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (j i)]
    · simp [M]
    · intro k _ hne; simp [M, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [← hrhs, ← hryser]
  change (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i) = _
  have hinv :
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    simp only [Equiv.inv_apply]
    exact Fintype.prod_equiv σ _ _ fun i => by simp
  rw [hinv]
  by_cases hbij : Function.Bijective j
  · simp only [hbij, ↓reduceIte]
    let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective j hbij
    rw [Finset.sum_eq_single σ₀]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [M, σ₀]
    · intro σ _ hne
      have hex : ∃ i : Fin n, σ i ≠ j i := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext fun i => (hall i).trans rfl)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi])
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hbij, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hex : ∃ i : Fin n, σ i ≠ j i := by
      by_contra hall
      push Not at hall
      have hEq : j = (σ : Fin n → Fin n) := funext fun i => (hall i).symm
      rw [hEq] at hbij
      exact hbij σ.bijective
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi])

/-! ### Cascading-bit Ryser tensor network realization -/

/-- Vertex type for the cascading-bit Ryser core network:
`none` = global sign vertex `vSign`;
`some (i, none)` = row-`i` initializer `vInit i`;
`some (i, some t)` = row-`i` bit-`t` step vertex `vStep i t`. -/
abbrev RyserCoreV (n : ℕ) : Type :=
  Option (Fin n × Option (Fin n))

/-- Mode type for the cascading-bit Ryser core network:
`inl i` = boundary input mode `eIn i` (`Fin n`);
`inr (inl t)` = shared subset-bit mode `eBit t` (`Bool`);
`inr (inr (i, t))` = row-`i` carry mode `eCarry i t` (`Option (Fin (n - t))`). -/
abbrev RyserCoreE (n : ℕ) : Type :=
  Fin n ⊕ (Fin n ⊕ (Fin n × Fin n))

/-- Index type family of `RyserCoreE n`. -/
@[expose] def ryserIdx (n : ℕ) : RyserCoreE n → Type
  | .inl _ => Fin n
  | .inr (.inl _) => Bool
  | .inr (.inr (_, t)) => Option (Fin (n - t.1))

/-- Finiteness of index sets for `RyserCoreE n`. -/
scoped instance instFintypeRyserIdx (n : ℕ) : ∀ e : RyserCoreE n, Fintype (ryserIdx n e)
  | .inl _ => inferInstanceAs (Fintype (Fin n))
  | .inr (.inl _) => inferInstanceAs (Fintype Bool)
  | .inr (.inr (_, t)) => inferInstanceAs (Fintype (Option (Fin (n - t.1))))

/-- Decidable equality on index sets for `RyserCoreE n`. -/
scoped instance instDecEqRyserIdx (n : ℕ) : ∀ e : RyserCoreE n, DecidableEq (ryserIdx n e)
  | .inl _ => inferInstanceAs (DecidableEq (Fin n))
  | .inr (.inl _) => inferInstanceAs (DecidableEq Bool)
  | .inr (.inr (_, t)) => inferInstanceAs (DecidableEq (Option (Fin (n - t.1))))

theorem nonemptyRyserIdx (n : ℕ) (hn : 0 < n) : ∀ e : RyserCoreE n, Nonempty (ryserIdx n e)
  | .inl _ => ⟨⟨0, hn⟩⟩
  | .inr (.inl _) => ⟨false⟩
  | .inr (.inr (_, _)) => ⟨none⟩

/-- Incidence relation of the cascading-bit Ryser core network. -/
@[expose] def ryserInc (n : ℕ) (v : RyserCoreV n) (e : RyserCoreE n) : Prop :=
  match v, e with
  | none, .inr (.inl _) => True
  | some (i, none), .inl i' => i = i'
  | some (i, none), .inr (.inr (i', t')) => i = i' ∧ t'.1 = 0
  | some (_, some t), .inr (.inl t') => t = t'
  | some (i, some t), .inr (.inr (i', t')) =>
      i = i' ∧ (t' = t ∨ t'.1 = t.1 + 1)
  | _, _ => False

/-- Decidability of the incidence relation `ryserInc`. -/
scoped instance instDecRyserInc (n : ℕ) : ∀ v e, Decidable (ryserInc n v e)
  | none, .inl _ => inferInstanceAs (Decidable False)
  | none, .inr (.inl _) => inferInstanceAs (Decidable True)
  | none, .inr (.inr _) => inferInstanceAs (Decidable False)
  | some (i, none), .inl i' => inferInstanceAs (Decidable (i = i'))
  | some (_, none), .inr (.inl _) => inferInstanceAs (Decidable False)
  | some (i, none), .inr (.inr (i', t')) => inferInstanceAs (Decidable (i = i' ∧ t'.1 = 0))
  | some (_, some _), .inl _ => inferInstanceAs (Decidable False)
  | some (_, some t), .inr (.inl t') => inferInstanceAs (Decidable (t = t'))
  | some (i, some t), .inr (.inr (i', t')) =>
      inferInstanceAs (Decidable (i = i' ∧ (t' = t ∨ t'.1 = t.1 + 1)))

/-- Step transition indicator at bit `t < n`:
when `t + 1 < n`, maps `(m_in, b, m_out)` to `1` iff
`(m_in = none ∧ m_out = none)` or `(m_in = some 0 ∧ b = true ∧ m_out = none)` or
`(m_in = some (r + 1) ∧ m_out = some r)`;
when `t + 1 = n`, maps `(m_in, b)` to `1` iff `m_in = none ∨ (m_in = some 0 ∧ b = true)`. -/
@[expose] def ryserStepWeight {F : Type*} [Zero F] [One F] {n : ℕ} (t : Fin n)
    (mIn : Option (Fin (n - t.1))) (b : Bool)
    (mOut : Option (Option (Fin (n - (t.1 + 1))))) : F :=
  match mOut with
  | none =>
      match mIn with
      | none => 1
      | some r => if r.1 = 0 ∧ b = true then 1 else 0
  | some m' =>
      match mIn, m' with
      | none, none => 1
      | some r, none => if r.1 = 0 ∧ b = true then 1 else 0
      | some r, some r' => if r.1 = r'.1 + 1 then 1 else 0
      | none, some _ => 0

/-- Unique nonzero carry-chain witness for row `i` at column choice `j : Fin n`. -/
private def canonicalCarry {n : ℕ} (j : Fin n) (t : Fin n) : Option (Fin (n - t.1)) :=
  if h : t.1 ≤ j.1 then some ⟨j.1 - t.1, by have := j.2; omega⟩ else none

/-- Along a single row, summing the carry-chain tensor product over all carry assignments
`m : ∀ t : Fin n, Option (Fin (n - t.1))` yields `if S j then 1 else 0`. -/
private theorem ryser_row_carry_sum {F : Type*} [CommSemiring F] {n : ℕ} (hn : 0 < n)
    (j : Fin n) (S : Fin n → Bool) :
    (∑ m : (∀ t : Fin n, Option (Fin (n - t.1))),
      (if m ⟨0, hn⟩ = some ⟨j.1, by simp⟩ then (1 : F) else 0) *
        ∏ t : Fin n,
          ryserStepWeight (F := F) t (m t) (S t)
            (if h : t.1 + 1 < n then some (m ⟨t.1 + 1, h⟩) else none)) =
      if S j then (1 : F) else 0 := by
  classical
  have hunique : ∀ m : (∀ t : Fin n, Option (Fin (n - t.1))),
      m ≠ canonicalCarry j →
      (if m ⟨0, hn⟩ = some ⟨j.1, by simp⟩ then (1 : F) else 0) *
        (∏ t : Fin n,
          ryserStepWeight (F := F) t (m t) (S t)
            (if h : t.1 + 1 < n then some (m ⟨t.1 + 1, h⟩) else none)) = 0 := by
    intro m hne
    by_cases h0 : m ⟨0, hn⟩ = some ⟨j.1, by simp⟩
    · simp only [h0, ↓reduceIte, one_mul]
      have hex : ∃ k : ℕ, ∃ hk : k < n, m ⟨k, hk⟩ ≠ canonicalCarry j ⟨k, hk⟩ := by
        by_contra hall
        push Not at hall
        exact hne (funext fun t => hall t.1 t.2)
      let k₀ := Nat.find hex
      have hk₀_spec : ∃ hk : k₀ < n, m ⟨k₀, hk⟩ ≠ canonicalCarry j ⟨k₀, hk⟩ :=
        Nat.find_spec hex
      rcases hk₀_spec with ⟨hk₀, hne_k₀⟩
      have hk₀_pos : 0 < k₀ := by
        by_contra hzero
        have hk0 : k₀ = 0 := by omega
        have h0_eq : (⟨k₀, hk₀⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hk0
        have hne0 : m ⟨0, hn⟩ ≠ canonicalCarry j ⟨0, hn⟩ := by
          intro hEq
          apply hne_k₀
          have htr : ∀ (a b : Fin n) (hab : a = b),
              m b = canonicalCarry j b → m a = canonicalCarry j a := by
            rintro a _ rfl h; exact h
          exact htr _ _ h0_eq hEq
        apply hne0
        rw [h0]
        simp [canonicalCarry]
      let tprev : Fin n := ⟨k₀ - 1, by omega⟩
      have htprev_next : tprev.1 + 1 < n := by dsimp only [tprev]; omega
      have hprev_eq : m tprev = canonicalCarry j tprev := by
        have hlt : tprev.1 < k₀ := by dsimp only [tprev]; omega
        have hnot := Nat.find_min hex hlt
        push Not at hnot
        exact hnot tprev.2
      have hfin_eq : (⟨tprev.1 + 1, htprev_next⟩ : Fin n) = ⟨k₀, hk₀⟩ := by
        ext; simp [tprev]; omega
      have hne_next : m ⟨tprev.1 + 1, htprev_next⟩ ≠
          canonicalCarry j ⟨tprev.1 + 1, htprev_next⟩ := by
        intro hEq
        apply hne_k₀
        have htr : ∀ (a b : Fin n) (hab : a = b),
            m a = canonicalCarry j a → m b = canonicalCarry j b := by
          rintro a _ rfl h; exact h
        exact htr _ _ hfin_eq hEq
      have hzero_step :
          ryserStepWeight (F := F) tprev (m tprev) (S tprev)
            (if h : tprev.1 + 1 < n then some (m ⟨tprev.1 + 1, h⟩) else none) = (0 : F) := by
        rw [dite_eq_left htprev_next, hprev_eq]
        dsimp only [ryserStepWeight, canonicalCarry]
        by_cases hle : tprev.1 ≤ j.1
        · rw [dite_eq_left hle]
          by_cases heq : tprev.1 = j.1
          · have hgt : ¬ tprev.1 + 1 ≤ j.1 := by omega
            cases hm : m ⟨tprev.1 + 1, htprev_next⟩ with
            | none =>
              exfalso; apply hne_next
              rw [hm, canonicalCarry, dite_eq_right hgt]
            | some r' =>
              have hr0 : j.1 - tprev.1 = 0 := by omega
              simp [hr0]
          · have hle_k : tprev.1 + 1 ≤ j.1 := by omega
            cases hm : m ⟨tprev.1 + 1, htprev_next⟩ with
            | none =>
              have hne0 : j.1 - tprev.1 ≠ 0 := by omega
              simp [hne0]
            | some r' =>
              have hrne : j.1 - tprev.1 ≠ r'.1 + 1 := by
                intro hEq
                apply hne_next
                rw [hm, canonicalCarry, dite_eq_left hle_k]
                congr 1; ext; dsimp only; omega
              simp [hrne]
        · rw [dite_eq_right hle]
          have hgt : ¬ tprev.1 + 1 ≤ j.1 := by omega
          cases hm : m ⟨tprev.1 + 1, htprev_next⟩ with
          | none =>
            exfalso; apply hne_next
            rw [hm, canonicalCarry, dite_eq_right hgt]
          | some _ => rfl
      exact Finset.prod_eq_zero (Finset.mem_univ tprev) hzero_step
    · simp only [h0, ↓reduceIte, zero_mul]
  rw [Finset.sum_eq_single (canonicalCarry j) (fun m _ hne => hunique m hne)
    (fun h => False.elim (h (Finset.mem_univ _)))]
  have h0 : canonicalCarry j ⟨0, hn⟩ = some ⟨j.1, by simp⟩ := by
    simp [canonicalCarry]
  simp only [h0, ↓reduceIte, one_mul]
  have hprod_other : ∀ t : Fin n, t ≠ j →
      ryserStepWeight (F := F) t (canonicalCarry j t) (S t)
        (if h : t.1 + 1 < n then some (canonicalCarry j ⟨t.1 + 1, h⟩) else none) = (1 : F) := by
    intro t hne
    by_cases hnext : t.1 + 1 < n
    · rw [dite_eq_left hnext]
      dsimp only [ryserStepWeight, canonicalCarry]
      by_cases hle : t.1 ≤ j.1
      · have hlt : t.1 < j.1 := lt_of_le_of_ne hle fun h => hne (Fin.ext h)
        have hle' : t.1 + 1 ≤ j.1 := by omega
        rw [dite_eq_left hle, dite_eq_left hle']
        simp only [show j.1 - t.1 = j.1 - (t.1 + 1) + 1 by omega, ↓reduceIte]
      · have hle' : ¬ t.1 + 1 ≤ j.1 := by omega
        rw [dite_eq_right hle, dite_eq_right hle']
    · rw [dite_eq_right hnext]
      have hgt : ¬ t.1 ≤ j.1 := by
        intro hle
        have hlt : t.1 < j.1 := lt_of_le_of_ne hle fun h => hne (Fin.ext h)
        have := j.2
        omega
      dsimp only [ryserStepWeight, canonicalCarry]
      rw [dite_eq_right hgt]
  rw [Finset.prod_eq_single j (fun t _ hne => hprod_other t hne)
    (fun h => False.elim (h (Finset.mem_univ _)))]
  by_cases hnext : j.1 + 1 < n
  · rw [dite_eq_left hnext]
    dsimp only [ryserStepWeight, canonicalCarry]
    rw [dite_eq_left le_rfl, dite_eq_right (by omega : ¬ j.1 + 1 ≤ j.1)]
    cases S j <;> simp
  · rw [dite_eq_right hnext]
    dsimp only [ryserStepWeight, canonicalCarry]
    rw [dite_eq_left le_rfl]
    cases S j <;> simp

/-- Initial carry-match tensor entry at vertex `some (i, none)` in `permRyserCore`. -/
@[expose] def ryserInitWeight (F : Type*) [CommRing F] {n : ℕ}
    (jVal : Fin n) (m0 : Option (Fin (n - 0))) : F :=
  if m0 = some ⟨jVal.1, by omega⟩ then 1 else 0

/-- Core tensor network for `permRyserRealization`. -/
@[expose] noncomputable def permRyserCore (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    HyperTensorNetwork.{0} F where
  V := RyserCoreV n
  E := RyserCoreE n
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc := ryserInc n
  decInc := instDecRyserInc n
  boundary := fun e => match e with | .inl _ => True | .inr _ => False
  decBoundary := fun e => match e with | .inl _ => inferInstance | .inr _ => inferInstance
  nondeg := fun e => by
    cases e with
    | inl i => exact ⟨some (i, none), rfl⟩
    | inr q =>
      cases q with
      | inl _ => exact ⟨none, True.intro⟩
      | inr it => exact ⟨some (it.1, some it.2), ⟨rfl, Or.inl rfl⟩⟩
  idx := ryserIdx n
  fintypeIdx := instFintypeRyserIdx n
  decEqIdx := instDecEqRyserIdx n
  nonemptyIdx := nonemptyRyserIdx n hn
  tensor := fun v x =>
    match v with
    | none =>
        ∏ t : Fin n, cond (x ⟨.inr (.inl t), True.intro⟩) (1 : F) (-1)
    | some (i, none) =>
        ryserInitWeight F (x ⟨.inl i, rfl⟩) (x ⟨.inr (.inr (i, ⟨0, hn⟩)), ⟨rfl, rfl⟩⟩)
    | some (i, some t) =>
        ryserStepWeight t (x ⟨.inr (.inr (i, t)), ⟨rfl, Or.inl rfl⟩⟩)
          (x ⟨.inr (.inl t), rfl⟩)
          (if h : t.1 + 1 < n then
            some (x ⟨.inr (.inr (i, ⟨t.1 + 1, h⟩)), ⟨rfl, Or.inr rfl⟩⟩)
          else none)

/-- Exact cascading-bit Ryser realization of `permMap F n hn` for every `n ≥ 1` over any
commutative ring `F`. -/
@[expose] noncomputable def permRyserRealization (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    Realization (permMap F n hn) :=
  let A := permMap F n hn
  { core := permRyserCore F n hn
    boundaryEquiv :=
      { toFun := fun ⟨e, he⟩ =>
          match e, he with
          | .inl i, _ => .inl ⟨i, PUnit.unit⟩
          | .inr _, he => False.elim he
        invFun := fun a =>
          match a with
          | .inl ⟨i, _⟩ => ⟨.inl i, True.intro⟩
          | .inr mo => mo.elim
        left_inv := fun ⟨e, he⟩ =>
          match e, he with
          | .inl _, _ => rfl
          | .inr _, he => False.elim he
        right_inv := fun a =>
          match a with
          | .inl ⟨_, PUnit.unit⟩ => rfl
          | .inr mo => mo.elim }
    idxEquiv := fun ⟨e, he⟩ =>
      match e, he with
      | .inl _, _ => Equiv.refl (Fin n)
      | .inr _, he => False.elim he
    value_eq := fun x => by
      classical
      let core := permRyserCore F n hn
      let jFn : Fin n → Fin n := fun i => x (.inl ⟨i, PUnit.unit⟩)
      let bPos : Position core.BoundaryMode (fun e => core.idx e.1) := fun ⟨e, he⟩ =>
        match e, he with
        | .inl i, _ => jFn i
        | .inr _, h => False.elim h
      refine (congrArg core.value (show _ = bPos from funext fun ⟨e, he⟩ => by
        cases e with | inl _ => rfl | inr _ => exact False.elim he)).trans ?_
      rw [core.value_eq_sum_prod]
      let eInt : ((Fin n → Bool) × (Fin n → ∀ t : Fin n, Option (Fin (n - t.1)))) ≃
          Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun p ⟨e, he⟩ =>
            match e, he with
            | .inl _, he => False.elim (he True.intro)
            | .inr (.inl t), _ => p.1 t
            | .inr (.inr (i, t)), _ => p.2 i t
          invFun := fun y =>
            (fun t => y ⟨.inr (.inl t), fun h => h⟩,
             fun i t => y ⟨.inr (.inr (i, t)), fun h => h⟩)
          left_inv := fun _ => rfl
          right_inv := fun y => funext fun ⟨e, he⟩ => by
            cases e with
            | inl _ => exact False.elim (he True.intro)
            | inr q => cases q <;> rfl }
      let _ := core.fintypeE
      let _ := core.fintypeIdx
      have hterm : ∀ (S : Fin n → Bool) (m : Fin n → ∀ t : Fin n, Option (Fin (n - t.1))),
          (∏ v : core.V, core.tensor v (fun e => core.combinePos bPos (eInt (S, m)) e.1)) =
          (∏ k : Fin n, if S k then (1 : F) else -1) *
            ∏ i : Fin n,
              ((if m i ⟨0, hn⟩ = some ⟨(jFn i).1, by simp⟩ then (1 : F) else 0) *
                ∏ t : Fin n,
                  ryserStepWeight (F := F) t (m i t) (S t)
                    (if h : t.1 + 1 < n then some (m i ⟨t.1 + 1, h⟩) else none)) := by
        intro S m
        let pos : ∀ e : core.E, core.idx e := core.combinePos bPos (eInt (S, m))
        have hp_in : ∀ i : Fin n, pos (.inl i) = jFn i := fun i => by
          dsimp only [pos]
          rw [core.combinePos_of_boundary bPos _ (e := .inl i) True.intro]
        have hp_bit : ∀ t : Fin n, pos (.inr (.inl t)) = S t := fun t => by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inr (.inl t)) (fun h => h)]; rfl
        have hp_carry : ∀ i t : Fin n, pos (.inr (.inr (i, t))) = m i t := fun i t => by
          dsimp only [pos]
          rw [core.combinePos_of_not_boundary bPos _ (e := .inr (.inr (i, t))) (fun h => h)]; rfl
        change (∏ v : Option (Fin n × Option (Fin n)), core.tensor v (fun e => pos e.1)) = _
        rw [Fintype.prod_option, Fintype.prod_prod_type]
        congr 1
        · dsimp only [core, permRyserCore]
          refine Finset.prod_congr rfl fun t _ => ?_
          have hbt : (pos (.inr (.inl t)) : Bool) = S t := hp_bit t
          rw [hbt]
          cases S t <;> simp
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.prod_option]
          congr 1
          · dsimp only [core, permRyserCore]
            rw [hp_in i, hp_carry i ⟨0, hn⟩]
            dsimp only [ryserInitWeight]
          · refine Finset.prod_congr rfl fun t _ => ?_
            dsimp only [core, permRyserCore]
            rw [hp_carry i t, hp_bit t]
            by_cases h : t.1 + 1 < n
            · rw [dite_eq_left h, dite_eq_left h, hp_carry i ⟨t.1 + 1, h⟩]
            · rw [dite_eq_right h, dite_eq_right h]
      have hsum_eq :
          (∑ y : Position core.InternalMode (fun e => core.idx e.1),
            ∏ v : core.V, core.tensor v (fun e => core.combinePos bPos y e.1)) =
          ∑ S : Fin n → Bool,
            (∏ k : Fin n, if S k then (1 : F) else -1) *
              ∏ i : Fin n, if S (jFn i) then (1 : F) else 0 := by
        have hstep1 :
            (∑ y : Position core.InternalMode (fun e => core.idx e.1),
              ∏ v : core.V, core.tensor v (fun e => core.combinePos bPos y e.1)) =
            ∑ S : Fin n → Bool, ∑ m : Fin n → ∀ t : Fin n, Option (Fin (n - t.1)),
              (∏ k : Fin n, if S k then (1 : F) else -1) *
                ∏ i : Fin n,
                  ((if m i ⟨0, hn⟩ = some ⟨(jFn i).1, by simp⟩ then (1 : F) else 0) *
                    ∏ t : Fin n,
                      ryserStepWeight (F := F) t (m i t) (S t)
                        (if h : t.1 + 1 < n then some (m i ⟨t.1 + 1, h⟩) else none)) := by
          let fPair : ((Fin n → Bool) × (Fin n → ∀ t : Fin n, Option (Fin (n - t.1)))) → F :=
            fun p =>
              (∏ k : Fin n, if p.1 k then (1 : F) else -1) *
                ∏ i : Fin n,
                  ((if p.2 i ⟨0, hn⟩ = some ⟨(jFn i).1, by simp⟩ then (1 : F) else 0) *
                    ∏ t : Fin n,
                      ryserStepWeight (F := F) t (p.2 i t) (p.1 t)
                        (if h : t.1 + 1 < n then some (p.2 i ⟨t.1 + 1, h⟩) else none))
          refine (Fintype.sum_equiv eInt fPair
            (fun y => ∏ v : core.V, core.tensor v (fun e => core.combinePos bPos y e.1))
            fun ⟨S, m⟩ => (hterm S m).symm).symm.trans ?_
          exact Fintype.sum_prod_type fPair
        rw [hstep1]
        refine Finset.sum_congr rfl fun S _ => ?_
        calc (∑ m : Fin n → ∀ t : Fin n, Option (Fin (n - t.1)),
                (∏ k : Fin n, if S k then (1 : F) else -1) *
                  ∏ i : Fin n,
                    ((if m i ⟨0, hn⟩ = some ⟨(jFn i).1, by simp⟩ then (1 : F) else 0) *
                      ∏ t : Fin n,
                        ryserStepWeight (F := F) t (m i t) (S t)
                          (if h : t.1 + 1 < n then some (m i ⟨t.1 + 1, h⟩) else none)))
            = (∏ k : Fin n, if S k then (1 : F) else -1) *
                ∑ m : Fin n → ∀ t : Fin n, Option (Fin (n - t.1)),
                  ∏ i : Fin n,
                    ((if m i ⟨0, hn⟩ = some ⟨(jFn i).1, by simp⟩ then (1 : F) else 0) *
                      ∏ t : Fin n,
                        ryserStepWeight (F := F) t (m i t) (S t)
                          (if h : t.1 + 1 < n then some (m i ⟨t.1 + 1, h⟩) else none)) := by
                rw [Finset.mul_sum]
          _ = (∏ k : Fin n, if S k then (1 : F) else -1) *
                ∏ i : Fin n, ∑ mi : ∀ t : Fin n, Option (Fin (n - t.1)),
                  ((if mi ⟨0, hn⟩ = some ⟨(jFn i).1, by simp⟩ then (1 : F) else 0) *
                    ∏ t : Fin n,
                      ryserStepWeight (F := F) t (mi t) (S t)
                        (if h : t.1 + 1 < n then some (mi ⟨t.1 + 1, h⟩) else none)) := by
                congr 1
                rw [Fintype.prod_sum]
          _ = (∏ k : Fin n, if S k then (1 : F) else -1) *
                ∏ i : Fin n, if S (jFn i) then (1 : F) else 0 := by
                congr 1
                exact Finset.prod_congr rfl fun i _ => ryser_row_carry_sum hn (jFn i) S
      rw [hsum_eq, ryser_indicator_bijective jFn]
      let jPos : ∀ i : Fin n, Position PUnit.{1} (fun _ => Fin n) := fun i _ => jFn i
      have hx_eq : x = A.combinePos jPos (fun m => m.elim) := by
        funext e
        cases e with
        | inl q => rcases q with ⟨i, u⟩; cases u; rfl
        | inr mo => exact mo.elim
      rw [hx_eq]
      exact (hatTensor_permMap (F := F) hn jPos (fun m => m.elim)).symm }

/-- `permRyserRealization` has a loopless attached network for every `n ≥ 1`. -/
theorem permRyserRealization_attach_isLoopless (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    ((permRyserRealization F n hn).attach 0).IsLoopless := by
  classical
  let R := permRyserRealization F n hn
  let D := R.attach 0
  change ∀ e : RyserCoreE n, ¬ D.IsLoop e
  intro e ⟨_, hcard1⟩
  have htwo : ∃ v₁ v₂ : D.V, v₁ ≠ v₂ ∧ D.inc v₁ e ∧ D.inc v₂ e := by
    cases e with
    | inl i =>
      refine ⟨Sum.inl (some (i, none)), Sum.inr i, Sum.inl_ne_inr, rfl, ?_⟩
      exact (R.isInputMode_iff (k := i) (e := (.inl i : R.core.E))).mpr
        ⟨True.intro, PUnit.unit, rfl⟩
    | inr q =>
      cases q with
      | inl t =>
        exact ⟨Sum.inl none, Sum.inl (some (⟨0, hn⟩, some t)),
          (fun h => by have h' := Sum.inl.inj h; cases h'), True.intro, rfl⟩
      | inr it =>
        rcases it with ⟨i, t⟩
        by_cases ht0 : t.1 = 0
        · exact ⟨Sum.inl (some (i, none)), Sum.inl (some (i, some t)),
            (fun h => by
              have h' := (Prod.mk.inj (Option.some.inj (Sum.inl.inj h))).2
              cases h'),
            ⟨rfl, ht0⟩, ⟨rfl, Or.inl rfl⟩⟩
        · let tp : Fin n := ⟨t.1 - 1, by omega⟩
          have hne : (Sum.inl (some (i, some tp)) : D.V) ≠ Sum.inl (some (i, some t)) := by
            intro h
            have h1 := Option.some.inj (Sum.inl.inj h)
            have h2 := Option.some.inj (Prod.mk.inj h1).2
            have h3 := congrArg Fin.val h2
            dsimp only [tp] at h3
            omega
          exact ⟨Sum.inl (some (i, some tp)), Sum.inl (some (i, some t)), hne,
            ⟨rfl, Or.inr (by dsimp only [tp]; omega)⟩, ⟨rfl, Or.inl rfl⟩⟩
  rcases htwo with ⟨v₁, v₂, hne, hv₁, hv₂⟩
  have hsub : ({v₁, v₂} : Finset D.V) ⊆ Finset.univ.filter fun v : D.V => D.inc v e := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hle
  have h1 : (Finset.univ.filter fun v : D.V => D.inc v e).card = 1 := by
    convert hcard1
  omega

/-! ### Explicit binary execution tree for `permRyserRealization` -/

/-- Polymorphic prefix execution tree for row `i` after folding `vStep i 0, ..., vStep i (m - 1)`
onto `(.leaf (vIn i)).node (.leaf (vInit i))`. -/
private def ryserRowPrefixTree (n : ℕ) {V : Type*} (vIn vInit : Fin n → V)
    (vStep : Fin n → Fin n → V) (i : Fin n) : (m : ℕ) → m ≤ n → BinTree V
  | 0, _ => .node (.leaf (vIn i)) (.leaf (vInit i))
  | m + 1, hm =>
      .node (ryserRowPrefixTree n vIn vInit vStep i m (by omega))
        (.leaf (vStep i ⟨m, hm⟩))

/-- Polymorphic full execution tree combining `vRoot` with `ryserRowPrefixTree` for `i < k`. -/
private def ryserFullPrefixTree (n : ℕ) {V : Type*} (vRoot : V) (vIn vInit : Fin n → V)
    (vStep : Fin n → Fin n → V) : (k : ℕ) → k ≤ n → BinTree V
  | 0, _ => .leaf vRoot
  | k + 1, hk =>
      .node (ryserFullPrefixTree n vRoot vIn vInit vStep k (by omega))
        (ryserRowPrefixTree n vIn vInit vStep ⟨k, hk⟩ n le_rfl)

private theorem mem_treeLeaves_ryserRowPrefix {n : ℕ} {V : Type*} (vIn vInit : Fin n → V)
    (vStep : Fin n → Fin n → V) (i : Fin n) (m : ℕ) (hm : m ≤ n) (v : V) :
    v ∈ treeLeaves (ryserRowPrefixTree n vIn vInit vStep i m hm) ↔
      v = vIn i ∨ v = vInit i ∨ ∃ (t : Fin n), t.1 < m ∧ v = vStep i t := by
  induction m with
  | zero =>
    simp [ryserRowPrefixTree]
  | succ m ih =>
    simp only [ryserRowPrefixTree, treeLeaves_node, treeLeaves_leaf, List.mem_append,
      List.mem_singleton, ih (by omega)]
    constructor
    · rintro ((rfl | rfl | ⟨t, ht, rfl⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨t, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩)
    · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · by_cases htm : t.1 = m
        · right
          have hEq : t = ⟨m, hm⟩ := Fin.ext htm
          subst hEq; rfl
        · exact Or.inl (Or.inr (Or.inr ⟨t, by omega, rfl⟩))

private theorem nodup_ryserRowPrefix {n : ℕ} {V : Type*} {vIn vInit : Fin n → V}
    {vStep : Fin n → Fin n → V}
    (h12 : ∀ i, vIn i ≠ vInit i) (h13 : ∀ i t, vIn i ≠ vStep i t)
    (h23 : ∀ i t, vInit i ≠ vStep i t) (h33 : ∀ i t₁ t₂, vStep i t₁ = vStep i t₂ → t₁ = t₂)
    (i : Fin n) (m : ℕ) (hm : m ≤ n) :
    (treeLeaves (ryserRowPrefixTree n vIn vInit vStep i m hm)).Nodup := by
  induction m with
  | zero =>
    simp [ryserRowPrefixTree, h12 i]
  | succ m ih =>
    rw [ryserRowPrefixTree, treeLeaves_node, List.nodup_append]
    refine ⟨ih (by omega), List.nodup_singleton _, fun a ha b hb heq => ?_⟩
    simp only [treeLeaves_leaf, List.mem_singleton] at hb
    subst hb; subst heq
    rw [mem_treeLeaves_ryserRowPrefix] at ha
    rcases ha with h | h | ⟨t, ht, h⟩
    · exact h13 i ⟨m, hm⟩ h.symm
    · exact h23 i ⟨m, hm⟩ h.symm
    · have hEq := congrArg Fin.val (h33 i ⟨m, hm⟩ t h)
      dsimp only at hEq; omega

private theorem mem_treeLeaves_ryserFullPrefix {n : ℕ} {V : Type*} (vRoot : V)
    (vIn vInit : Fin n → V) (vStep : Fin n → Fin n → V) (k : ℕ) (hk : k ≤ n) (v : V) :
    v ∈ treeLeaves (ryserFullPrefixTree n vRoot vIn vInit vStep k hk) ↔
      v = vRoot ∨
        ∃ i : Fin n, i.1 < k ∧
          (v = vIn i ∨ v = vInit i ∨ ∃ t : Fin n, v = vStep i t) := by
  induction k with
  | zero =>
    simp [ryserFullPrefixTree]
  | succ k ih =>
    simp only [ryserFullPrefixTree, treeLeaves_node, List.mem_append, ih (by omega),
      mem_treeLeaves_ryserRowPrefix]
    constructor
    · rintro ((rfl | ⟨i, hi, hv⟩) | (rfl | rfl | ⟨t, _, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, hv⟩
      · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, Or.inl rfl⟩
      · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, Or.inr (Or.inr ⟨t, rfl⟩)⟩
    · rintro (rfl | ⟨i, hi, hv⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases hik : i.1 = k
        · right
          have hieq : i = ⟨k, hk⟩ := Fin.ext hik
          subst hieq
          rcases hv with rfl | rfl | ⟨t, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨t, t.2, rfl⟩)
        · exact Or.inl (Or.inr ⟨i, by omega, hv⟩)

private theorem nodup_ryserFullPrefix {n : ℕ} {V : Type*} {vRoot : V} {vIn vInit : Fin n → V}
    {vStep : Fin n → Fin n → V}
    (hr1 : ∀ i, vRoot ≠ vIn i) (hr2 : ∀ i, vRoot ≠ vInit i) (hr3 : ∀ i t, vRoot ≠ vStep i t)
    (h11 : Function.Injective vIn) (h22 : Function.Injective vInit)
    (h12 : ∀ i j, vIn i ≠ vInit j) (h13 : ∀ i j t, vIn i ≠ vStep j t)
    (h23 : ∀ i j t, vInit i ≠ vStep j t)
    (h33 : ∀ i₁ i₂ t₁ t₂, vStep i₁ t₁ = vStep i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂)
    (k : ℕ) (hk : k ≤ n) :
    (treeLeaves (ryserFullPrefixTree n vRoot vIn vInit vStep k hk)).Nodup := by
  induction k with
  | zero => simp [ryserFullPrefixTree]
  | succ k ih =>
    rw [ryserFullPrefixTree, treeLeaves_node, List.nodup_append]
    refine ⟨ih (by omega),
      nodup_ryserRowPrefix (fun i => h12 i i) (fun i t => h13 i i t)
        (fun i t => h23 i i t) (fun i t₁ t₂ h => (h33 i i t₁ t₂ h).2) ⟨k, hk⟩ n le_rfl,
      fun a ha b hb heq => ?_⟩
    subst heq
    rw [mem_treeLeaves_ryserFullPrefix] at ha
    rw [mem_treeLeaves_ryserRowPrefix] at hb
    rcases ha with rfl | ⟨i, hi, hvi⟩
    · rcases hb with h | h | ⟨t, _, h⟩
      · exact hr1 _ h
      · exact hr2 _ h
      · exact hr3 _ t h
    · rcases hvi with rfl | rfl | ⟨t₁, rfl⟩ <;>
        rcases hb with h | h | ⟨t₂, _, h⟩
      · have := congrArg Fin.val (h11 h); dsimp only at this; omega
      · exact h12 _ _ h
      · exact h13 _ _ _ h
      · exact h12 _ _ h.symm
      · have := congrArg Fin.val (h22 h); dsimp only at this; omega
      · exact h23 _ _ _ h
      · exact h13 _ _ _ h.symm
      · exact h23 _ _ _ h.symm
      · have := congrArg Fin.val (h33 _ _ _ _ h).1; dsimp only at this; omega

/-- **Lemma 5.13**: Over any commutative ring `F`, for every `n ≥ 1`, the permanent of an `n × n`
matrix (`permMap F n hn`) is computed by an exact loopless tensor network execution with
`execTreeCost ≤ 3 * 2^n`, `mapCost ≤ 3 * 2^n`, and `execTreeOpCount ≤ 17 * 2^n * n` (`O(2^n n)`
operations). -/
theorem lemma_5_13_permanent (F : Type*) [CommRing F] (n : ℕ) (hn : 0 < n) :
    ∃ (R : Realization (permMap F n hn)) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 3 * 2 ^ n ∧
      (R.attach 0).execTreeCost t ≤ 3 * 2 ^ n ∧
      (R.attach 0).execTreeOpCount t ≤ 17 * 2 ^ n * n := by
  classical
  let R := permRyserRealization F n hn
  let D := R.attach 0
  have hll : D.IsLoopless := permRyserRealization_attach_isLoopless F n hn
  let vRoot : D.V := Sum.inl none
  let vIn : Fin n → D.V := fun i => Sum.inr i
  let vInit : Fin n → D.V := fun i => Sum.inl (some (i, none))
  let vStep : Fin n → Fin n → D.V := fun i t => Sum.inl (some (i, some t))
  let toED : RyserCoreE n → D.E := id
  let rowT (i : Fin n) (m : ℕ) (hm : m ≤ n) : BinTree D.V :=
    ryserRowPrefixTree n vIn vInit vStep i m hm
  let fullT (k : ℕ) (hk : k ≤ n) : BinTree D.V :=
    ryserFullPrefixTree n vRoot vIn vInit vStep k hk
  let tFull : BinTree D.V := fullT n le_rfl
  have hprod_mono : ∀ {S₁ S₂ : Finset D.E}, S₁ ⊆ S₂ →
      ∏ e ∈ S₁, Fintype.card (D.idx e) ≤ ∏ e ∈ S₂, Fintype.card (D.idx e) := fun hsub =>
    Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
      Fintype.card_pos_iff.mpr (D.nonemptyIdx e)
  have hbd_D : ∀ e : D.E, ¬ D.boundary e := fun e hbd => by
    have h1 := (R.isOutputMode_iff (e := (e : R.core.E))).mp hbd
    rcases h1 with ⟨_, mo, _⟩
    exact mo.elim
  have hinc_inr : ∀ (i : Fin n) (e : D.E), D.inc (vIn i) e ↔ e = toED (.inl i) := fun i e => by
    refine (R.isInputMode_iff (k := i) (e := (e : R.core.E))).trans ?_
    cases e with
    | inl i' =>
      constructor
      · rintro ⟨_, u, hu⟩
        have := (Sigma.mk.inj_iff.mp (Sum.inl.inj hu)).1
        exact congrArg (fun a => toED (.inl a)) this
      · intro h; rcases Sum.inl.inj h with rfl; exact ⟨True.intro, PUnit.unit, rfl⟩
    | inr _ =>
      constructor
      · rintro ⟨h, _⟩; exact False.elim h
      · intro h; cases h
  let bitSet : ℕ → Finset D.E := fun m =>
    (Finset.univ.filter fun t : Fin n => t.1 < m).image (fun t => toED (.inr (.inl t)))
  have hcard_bitSet : ∀ m ≤ n,
      (∏ e ∈ bitSet m, Fintype.card (D.idx e)) = 2 ^ m := by
    intro m hm
    dsimp only [bitSet]
    rw [Finset.prod_image (f := fun e => Fintype.card (D.idx e))
      (g := fun t => toED (.inr (.inl t)))
      (fun a _ b _ h => Sum.inl.inj (Sum.inr.inj h))]
    have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < m),
        Fintype.card (D.idx (toED (.inr (.inl t)))) = 2 := fun _ _ => Fintype.card_bool
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    refine (Finset.card_bij (fun (t : Fin n) _ => t.1) ?_ ?_ ?_).trans (Finset.card_range m)
    · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  have hsub_row : ∀ (i : Fin n) (m : ℕ) (hm : m ≤ n),
      D.subBoundary (treeFinset (rowT i m hm)) ⊆
        if hmn : m < n then insert (toED (.inr (.inr (i, ⟨m, hmn⟩)))) (bitSet m)
        else bitSet m := by
    intro i m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · exact False.elim (hbd_D e hbd)
    · dsimp only [rowT] at hv hw
      rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_ryserRowPrefix] at hv hw
      cases e with
      | inl i' =>
        have hi' : i' = i := by
          rcases hv with rfl | rfl | ⟨t, _, rfl⟩
          · exact Sum.inl.inj ((hinc_inr i (toED (.inl i'))).mp hinc)
          · exact hinc.symm
          · cases hinc
        subst hi'
        cases w with
        | inl w0 =>
          cases w0 with
          | none => cases hwinc
          | some p =>
            rcases p with ⟨i₂, o⟩
            cases o with
            | none =>
              have hEq : i₂ = i' := hwinc
              subst hEq
              exact False.elim (hw (Or.inr (Or.inl rfl)))
            | some _ => cases hwinc
        | inr i₂ =>
          have hEq := Sum.inl.inj ((hinc_inr i₂ (toED (.inl i'))).mp hwinc)
          subst hEq
          exact False.elim (hw (Or.inl rfl))
      | inr q =>
        cases q with
        | inl t =>
          have htm : t.1 < m := by
            rcases hv with rfl | rfl | ⟨t₀, ht₀, rfl⟩
            · have hne := (hinc_inr i (toED (.inr (.inl t)))).mp hinc
              cases hne
            · cases hinc
            · have hEq : t₀ = t := hinc
              subst hEq; exact ht₀
          have hmem : toED (.inr (.inl t)) ∈ bitSet m :=
            Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm⟩, rfl⟩
          split_ifs
          · exact Finset.mem_insert_of_mem hmem
          · exact hmem
        | inr it =>
          rcases it with ⟨i', t'⟩
          have hi' : i' = i ∧ t'.1 ≤ m := by
            rcases hv with rfl | rfl | ⟨t₀, ht₀, rfl⟩
            · have hne := (hinc_inr i (toED (.inr (.inr (i', t'))))).mp hinc
              cases hne
            · have ht0 : t'.1 = 0 := hinc.2
              exact ⟨hinc.1.symm, by omega⟩
            · rcases hinc with ⟨h1, rfl | h2⟩
              · exact ⟨h1.symm, by omega⟩
              · exact ⟨h1.symm, by omega⟩
          rcases hi' with ⟨rfl, htle⟩
          have ht_eq : t'.1 = m := by
            by_contra hlt_ne
            have hlt : t'.1 < m := by omega
            cases w with
            | inl w0 =>
              cases w0 with
              | none => cases hwinc
              | some p =>
                rcases p with ⟨i₂, o⟩
                cases o with
                | none =>
                  rcases hwinc with ⟨rfl, _⟩
                  exact hw (Or.inr (Or.inl rfl))
                | some t₂ =>
                  rcases hwinc with ⟨rfl, rfl | h2⟩
                  · exact hw (Or.inr (Or.inr ⟨t', hlt, rfl⟩))
                  · exact hw (Or.inr (Or.inr ⟨t₂, by omega, rfl⟩))
            | inr i₂ =>
              have hne := (hinc_inr i₂ (toED (.inr (.inr (i', t'))))).mp hwinc
              cases hne
          have hmn : m < n := by omega
          rw [dite_eq_left hmn]
          exact Finset.mem_insert.mpr
            (Or.inl (congrArg (fun a => toED (.inr (.inr (i', a)))) (Fin.ext ht_eq)))
  have hsub_init : ∀ i : Fin n,
      D.subBoundary {vIn i} ∪ D.subBoundary {vInit i} ⊆
        {toED (.inl i), toED (.inr (.inr (i, ⟨0, hn⟩)))} := by
    intro i e he
    rw [Finset.mem_union] at he
    rcases he with h1 | h2
    · rw [D.mem_subBoundary_iff] at h1
      rcases h1.1 with ⟨v, hv, hinc⟩
      rw [Finset.mem_singleton] at hv; subst hv
      rw [hinc_inr] at hinc; subst hinc
      exact Finset.mem_insert_self _ _
    · rw [D.mem_subBoundary_iff] at h2
      rcases h2.1 with ⟨v, hv, hinc⟩
      rw [Finset.mem_singleton] at hv; subst hv
      cases e with
      | inl i' =>
        have hEq : i = i' := hinc
        subst hEq; exact Finset.mem_insert_self _ _
      | inr q =>
        cases q with
        | inl _ => cases hinc
        | inr it =>
          rcases it with ⟨i', t'⟩
          rcases hinc with ⟨rfl, ht0⟩
          have htEq : t' = ⟨0, hn⟩ := Fin.ext ht0
          subst htEq
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsub_step_leaf : ∀ (i t : Fin n),
      D.subBoundary {vStep i t} ⊆
        if h : t.1 + 1 < n then
          {toED (.inr (.inl t)), toED (.inr (.inr (i, t))),
            toED (.inr (.inr (i, ⟨t.1 + 1, h⟩)))}
        else {toED (.inr (.inl t)), toED (.inr (.inr (i, t)))} := by
    intro i t e he
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; subst hv
    cases e with
    | inl _ => cases hinc
    | inr q =>
      cases q with
      | inl t' =>
        have hEq : t = t' := hinc
        subst hEq
        split_ifs <;> exact Finset.mem_insert_self _ _
      | inr it =>
        rcases it with ⟨i', t'⟩
        rcases hinc with ⟨rfl, rfl | h2⟩
        · by_cases hlt : t'.1 + 1 < n
          · rw [dite_eq_left hlt]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rw [dite_eq_right hlt]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have hlt : t.1 + 1 < n := by omega
          rw [dite_eq_left hlt]
          have hEq : t' = ⟨t.1 + 1, hlt⟩ := Fin.ext h2
          subst hEq
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Exact cost and opCount bounds for `rowT i m hm`.
  have hrow_bounds : ∀ (i : Fin n) (m : ℕ) (hm : m ≤ n),
      D.execTreeCost (rowT i m hm) ≤ 3 * 2 ^ n ∧
      D.execTreeOpCount (rowT i m hm) ≤
        n * (n + 1) + ∑ t ∈ Finset.range m, 2 ^ (t + 1) * (n - t + 1) * (n - t) := by
    intro i m hm
    induction m with
    | zero =>
      have hcost0 : D.nodeCost (.leaf (vIn i)) (.leaf (vInit i)) ≤ n * (n + 1) := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf, treeFinset_leaf]
        calc (∏ e ∈ D.subBoundary {vIn i} ∪ D.subBoundary {vInit i}, Fintype.card (D.idx e))
            ≤ ∏ e ∈ ({toED (.inl i), toED (.inr (.inr (i, ⟨0, hn⟩)))} : Finset D.E),
                Fintype.card (D.idx e) := hprod_mono (hsub_init i)
          _ = n * (n + 1) := by
              rw [Finset.prod_pair (fun h => by cases h)]
              change Fintype.card (Fin n) * Fintype.card (Option (Fin (n - 0))) = n * (n + 1)
              simp
      simp only [rowT, ryserRowPrefixTree, D.execTreeCost_node, D.execTreeCost_leaf,
        D.execTreeOpCount_node, D.execTreeOpCount_leaf, Finset.range_zero, Finset.sum_empty,
        Nat.add_zero]
      exact ⟨max_le (hcost0.trans (ryser_init_bound n)) (by simp), hcost0⟩
    | succ m ih =>
      obtain ⟨ih_cost, ih_op⟩ := ih (by omega)
      let tm : Fin n := ⟨m, hm⟩
      have hnode_le :
          D.nodeCost (rowT i m (by omega)) (.leaf (vStep i tm)) ≤
            2 ^ (m + 1) * (n - m + 1) * (n - m) := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf]
        have h1 := hsub_row i m (by omega)
        rw [dite_eq_left (by omega : m < n)] at h1
        have h2 := hsub_step_leaf i tm
        have hnot_bit : toED (.inr (.inl tm)) ∉ bitSet m := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨t, ht, heq⟩
          have hEq := Sum.inl.inj (Sum.inr.inj heq)
          have hlt := (Finset.mem_filter.mp ht).2
          have := congrArg Fin.val hEq
          dsimp only [tm] at this; omega
        have hnot_c1 : ∀ S : Finset D.E, (∀ e ∈ S, ∀ it, e ≠ toED (.inr (.inr it))) →
            toED (.inr (.inr (i, tm))) ∉ S := fun S hS hmem => hS _ hmem (i, tm) rfl
        have hbit_no_carry : ∀ e ∈ insert (toED (.inr (.inl tm))) (bitSet m),
            ∀ it, e ≠ toED (.inr (.inr it)) := by
          intro e he it hEq
          rcases Finset.mem_insert.mp he with rfl | hmem
          · cases hEq
          · rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩
            rw [hEq] at h; cases h
        by_cases hnext : m + 1 < n
        · rw [dite_eq_left hnext] at h2
          let eNext : D.E := toED (.inr (.inr (i, ⟨m + 1, hnext⟩)))
          let eCur : D.E := toED (.inr (.inr (i, tm)))
          let eBit : D.E := toED (.inr (.inl tm))
          let target : Finset D.E := insert eNext (insert eCur (insert eBit (bitSet m)))
          have hunion :
              D.subBoundary (treeFinset (rowT i m (by omega))) ∪
                D.subBoundary {vStep i tm} ⊆ target := by
            refine Finset.union_subset ?_ ?_
            · intro e he
              rcases Finset.mem_insert.mp (h1 he) with rfl | hmem
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem hmem))
            · intro e he
              rcases Finset.mem_insert.mp (h2 he) with rfl | he'
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _))
              · rcases Finset.mem_insert.mp he' with rfl | he''
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · rw [Finset.mem_singleton] at he''; subst he''
                  exact Finset.mem_insert_self _ _
          have hne_next_cur : eNext ≠ eCur := by
            intro h
            have h1 := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
            have h2 := congrArg Fin.val h1
            dsimp only [tm] at h2; omega
          have hnot_next : eNext ∉ insert eCur (insert eBit (bitSet m)) := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hne_next_cur h
            · exact hbit_no_carry eNext h (i, ⟨m + 1, hnext⟩) rfl
          have hnot_cur : eCur ∉ insert eBit (bitSet m) :=
            hnot_c1 _ hbit_no_carry
          calc (∏ e ∈ _, Fintype.card (D.idx e))
              ≤ ∏ e ∈ target, Fintype.card (D.idx e) := hprod_mono hunion
            _ = (n - (m + 1) + 1) * ((n - m + 1) * (2 * 2 ^ m)) := by
                dsimp only [target]
                rw [Finset.prod_insert hnot_next, Finset.prod_insert hnot_cur,
                  Finset.prod_insert hnot_bit, hcard_bitSet m (by omega)]
                change Fintype.card (Option (Fin (n - (m + 1)))) *
                  (Fintype.card (Option (Fin (n - m))) * (Fintype.card Bool * 2 ^ m)) = _
                simp
            _ = 2 ^ (m + 1) * (n - m + 1) * (n - m) := by
                have hsub : n - (m + 1) + 1 = n - m := by omega
                rw [hsub, pow_succ]
                ring
        · rw [dite_eq_right hnext] at h2
          let eCur : D.E := toED (.inr (.inr (i, tm)))
          let eBit : D.E := toED (.inr (.inl tm))
          let target : Finset D.E := insert eCur (insert eBit (bitSet m))
          have hunion :
              D.subBoundary (treeFinset (rowT i m (by omega))) ∪
                D.subBoundary {vStep i tm} ⊆ target := by
            refine Finset.union_subset ?_ ?_
            · intro e he
              rcases Finset.mem_insert.mp (h1 he) with rfl | hmem
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
            · intro e he
              rcases Finset.mem_insert.mp (h2 he) with rfl | he'
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · rw [Finset.mem_singleton] at he'; subst he'
                exact Finset.mem_insert_self _ _
          have hnot_cur : eCur ∉ insert eBit (bitSet m) :=
            hnot_c1 _ hbit_no_carry
          calc (∏ e ∈ _, Fintype.card (D.idx e))
              ≤ ∏ e ∈ target, Fintype.card (D.idx e) := hprod_mono hunion
            _ = (n - m + 1) * (2 * 2 ^ m) := by
                dsimp only [target]
                rw [Finset.prod_insert hnot_cur, Finset.prod_insert hnot_bit,
                  hcard_bitSet m (by omega)]
                change Fintype.card (Option (Fin (n - m))) * (Fintype.card Bool * 2 ^ m) = _
                simp
            _ = 2 ^ (m + 1) * (n - m + 1) * (n - m) := by
                have hnm : n - m = 1 := by omega
                rw [hnm, pow_succ]; ring
      have hstep_cost : 2 ^ (m + 1) * (n - m + 1) * (n - m) ≤ 3 * 2 ^ n := by
        have hsb := ryser_step_bound (n - m) (by omega)
        have hpow_eq : 2 ^ (m + 1) * 2 ^ (n - m - 1) = 2 ^ n := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ (m + 1) * (n - m + 1) * (n - m)
            = 2 ^ (m + 1) * ((n - m) * (n - m + 1)) := by ring
          _ ≤ 2 ^ (m + 1) * (3 * 2 ^ (n - m - 1)) := Nat.mul_le_mul_left _ hsb
          _ = 3 * (2 ^ (m + 1) * 2 ^ (n - m - 1)) := by ring
          _ = 3 * 2 ^ n := by rw [hpow_eq]
      change D.execTreeCost (.node (rowT i m (by omega)) (.leaf (vStep i tm))) ≤ 3 * 2 ^ n ∧
        D.execTreeOpCount (.node (rowT i m (by omega)) (.leaf (vStep i tm))) ≤
          n * (n + 1) + ∑ t ∈ Finset.range (m + 1), 2 ^ (t + 1) * (n - t + 1) * (n - t)
      simp only [D.execTreeCost_node, D.execTreeCost_leaf,
        D.execTreeOpCount_node, D.execTreeOpCount_leaf, Finset.sum_range_succ]
      refine ⟨max_le (hnode_le.trans hstep_cost) (max_le ih_cost (Nat.zero_le _)), ?_⟩
      omega
  have hrow_full_sub : ∀ i : Fin n,
      D.subBoundary (treeFinset (rowT i n le_rfl)) ⊆ bitSet n := fun i => by
    have h := hsub_row i n le_rfl
    rwa [dite_eq_right (lt_irrefl n)] at h
  have hfull_sub : ∀ (k : ℕ) (hk : k ≤ n),
      D.subBoundary (treeFinset (fullT k hk)) ⊆ bitSet n := by
    intro k hk
    induction k with
    | zero =>
      intro e he
      dsimp only [fullT] at he
      rw [ryserFullPrefixTree, treeFinset_leaf, D.mem_subBoundary_iff] at he
      rcases he.1 with ⟨v, hv, hinc⟩
      rw [Finset.mem_singleton] at hv; subst hv
      cases e with
      | inl _ => cases hinc
      | inr q =>
        cases q with
        | inl t =>
          exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
        | inr _ => cases hinc
    | succ k ih =>
      intro e he
      have hmem : e ∈ D.subBoundary (treeFinset (fullT k (by omega))) ∪
          D.subBoundary (treeFinset (rowT ⟨k, hk⟩ n le_rfl)) := by
        dsimp only [fullT] at he
        rw [ryserFullPrefixTree, treeFinset_node, D.mem_subBoundary_iff] at he
        rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
        · exact False.elim (hbd_D e hbd)
        · rw [Finset.mem_union] at hv ⊢
          rcases hv with hvL | hvR
          · left; rw [D.mem_subBoundary_iff]
            exact ⟨⟨v, hvL, hinc⟩, Or.inr ⟨w, fun h => hw (Finset.mem_union_left _ h), hwinc⟩⟩
          · right; rw [D.mem_subBoundary_iff]
            exact ⟨⟨v, hvR, hinc⟩, Or.inr ⟨w, fun h => hw (Finset.mem_union_right _ h), hwinc⟩⟩
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact ih (by omega) hL
      · exact hrow_full_sub ⟨k, hk⟩ hR
  have hrow_op_16 : ∀ i : Fin n,
      D.execTreeOpCount (rowT i n le_rfl) ≤ 16 * 2 ^ n := fun i => by
    have hop := (hrow_bounds i n le_rfl).2
    have hid := ryser_sum_identity n
    have hnn : n * (n + 1) ≤ 2 * (n ^ 2 + 5 * n + 8) := by nlinarith
    omega
  have hfull_bounds : ∀ (k : ℕ) (hk : k ≤ n),
      D.execTreeCost (fullT k hk) ≤ 3 * 2 ^ n ∧
      D.execTreeOpCount (fullT k hk) ≤ 17 * 2 ^ n * k := by
    intro k hk
    induction k with
    | zero =>
      simp only [fullT, ryserFullPrefixTree, D.execTreeCost_leaf, D.execTreeOpCount_leaf]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨ih_cost, ih_op⟩ := ih (by omega)
      have hnode_le : D.nodeCost (fullT k (by omega)) (rowT ⟨k, hk⟩ n le_rfl) ≤ 2 ^ n := by
        rw [D.nodeCost_eq_prod]
        have hunion := Finset.union_subset (hfull_sub k (by omega)) (hrow_full_sub ⟨k, hk⟩)
        calc (∏ e ∈ _, Fintype.card (D.idx e))
            ≤ ∏ e ∈ bitSet n, Fintype.card (D.idx e) := hprod_mono hunion
          _ = 2 ^ n := hcard_bitSet n le_rfl
      have hrc := (hrow_bounds ⟨k, hk⟩ n le_rfl).1
      have hro := hrow_op_16 ⟨k, hk⟩
      change D.execTreeCost (.node (fullT k (by omega)) (rowT ⟨k, hk⟩ n le_rfl)) ≤ 3 * 2 ^ n ∧
        D.execTreeOpCount (.node (fullT k (by omega)) (rowT ⟨k, hk⟩ n le_rfl)) ≤
          17 * 2 ^ n * (k + 1)
      simp only [D.execTreeCost_node, D.execTreeOpCount_node]
      refine ⟨max_le (hnode_le.trans (by omega)) (max_le ih_cost hrc), ?_⟩
      have hmul : 17 * 2 ^ n * (k + 1) = 17 * 2 ^ n * k + 17 * 2 ^ n := by ring
      omega
  have htFull_exec : D.IsExecTree tFull := by
    refine ⟨nodup_ryserFullPrefix
      (fun _ h => by dsimp only [vRoot, vIn] at h; cases h)
      (fun _ h => by dsimp only [vRoot, vInit] at h; cases Sum.inl.inj h)
      (fun _ _ h => by dsimp only [vRoot, vStep] at h; cases Sum.inl.inj h)
      (fun _ _ h => Sum.inr.inj h)
      (fun _ _ h => (Prod.mk.inj (Option.some.inj (Sum.inl.inj h))).1)
      (fun _ _ h => by cases h)
      (fun _ _ _ h => by dsimp only [vIn, vStep] at h; cases h)
      (fun _ _ _ h => by
        dsimp only [vInit, vStep] at h
        have h' := (Prod.mk.inj (Option.some.inj (Sum.inl.inj h))).2
        cases h')
      (fun _ _ _ _ h => by
        have h1 := Prod.mk.inj (Option.some.inj (Sum.inl.inj h))
        exact ⟨h1.1, Option.some.inj h1.2⟩) n le_rfl, ?_⟩
    ext v
    simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet]
    dsimp only [tFull, fullT]
    rw [mem_treeLeaves_ryserFullPrefix]
    cases v with
    | inl v0 =>
      cases v0 with
      | none => exact Or.inl rfl
      | some p =>
        rcases p with ⟨i, o⟩
        cases o with
        | none => exact Or.inr ⟨i, i.2, Or.inr (Or.inl rfl)⟩
        | some t => exact Or.inr ⟨i, i.2, Or.inr (Or.inr ⟨t, rfl⟩)⟩
    | inr i => exact Or.inr ⟨i, i.2, Or.inl rfl⟩
  obtain ⟨hcost_f, hop_f⟩ := hfull_bounds n le_rfl
  exact ⟨R, tFull, hll, htFull_exec,
    (HyperTensorNetwork.netCost_le_execTreeCost hll htFull_exec).trans hcost_f, hcost_f, hop_f⟩

end Papers.toc_v018a016

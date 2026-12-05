module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2209_01377.WeightedQuiver
public import Papers.arxiv_2209_01377.WalkSeries
public import Papers.arxiv_2209_01377.CommonNodeDigraph
public import Papers.arxiv_2209_01377.ErrantLoopBijection
public import Papers.arxiv_2209_01377.PseudoCommonNodeEquiv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Common-Node Digraph Recurrences and Multinomial Identity

Formalization of the Appendix of Michael A. Allen, *On a Two-Parameter Family of Generalizations of
Pascal's Triangle* (`arXiv:2209.01377`), covering Lemma `\label{L:multinom}` and Theorem
`\label{T:PCN}` (Eqs. `\label{e:PCNBn}` and `\label{e:PCNBnk}`) for finite weighted directed
pseudographs with an errant self-loop `e₀ : v_e ⟶ v_e` whose deletion creates a common node
`v_p`.

## Main declarations

- `Papers.arxiv_2209_01377.multinomial_pascal`,
  `Papers.arxiv_2209_01377.multinomial_pascal_comb`,
  `Papers.arxiv_2209_01377.choose_mul_choose_identity`: multinomial–binomial identities
  (Appendix Lemma `\label{L:multinom}`).
- `Papers.arxiv_2209_01377.errantLoopSeries`, `Papers.arxiv_2209_01377.errantLoopGeomSeries`,
  `Papers.arxiv_2209_01377.plainInnerSeries`, `Papers.arxiv_2209_01377.nonPlainInnerSeries`,
  `Papers.arxiv_2209_01377.plainCommonCircuitSeries`: generating series for errant loops,
  plain/non-plain inner cycles, and plain common circuits.
- `Papers.arxiv_2209_01377.pseudoCommonNode_walkSeries_eq`,
  `Papers.arxiv_2209_01377.pseudoCommonNode_walkCombsCountZ_rec`,
  `Papers.arxiv_2209_01377.pseudoCommonNode_walkCountZ_rec`,
  `Papers.arxiv_2209_01377.pseudoCommonNode_walkCombsCountZ_rec_fin`,
  `Papers.arxiv_2209_01377.pseudoCommonNode_walkCountZ_rec_fin`: generating-series factorization
  and finite-order recurrences.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Appendix (lines 1241–1542): Lemma `\label{L:multinom}` and Theorem `\label{T:PCN}`
    (Eqs. `\label{e:PCNBn}` and `\label{e:PCNBnk}`).

## Formalization Notes

- In `GenFibPwrTri_00.tex` (`arXiv:2209.01377`), Eqs. `\label{e:PCNBn}` and `\label{e:PCNBnk}`
  write `\sum_{r=0}^N` in the outer-cycle term; the upper limit is `2` (`r : Fin 3`, matching the
  three inner cycles `r = 0, 1, 2`). In Eq. `\label{e:condPCNnk}` (line 1526), the second
  subscript of the first sum writes `n - k_{pc} - j_1 K_1` instead of `k - k_{pc} - j_1 K_1`.
-/

public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Appendix Lemma `\label{L:multinom}` -/

/-- Multinomial Pascal identity: for a nonempty finite set `s` and positive multiplicities
`j : ι → ℕ` on `s`, `Nat.multinomial s j` equals the sum of `Nat.multinomial s` over
decrementing each coordinate `r ∈ s` by `1`. -/
theorem multinomial_pascal {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (j : ι → ℕ) (hj : ∀ r ∈ s, 1 ≤ j r) :
    Nat.multinomial s j = ∑ r ∈ s, Nat.multinomial s (Function.update j r (j r - 1)) := by
  let P := ∏ i ∈ s, Nat.factorial (j i)
  let S := ∑ i ∈ s, j i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ Nat.factorial_pos (j i)
  have hS : 1 ≤ S :=
    let ⟨r₀, hr₀⟩ := hs
    le_trans (hj r₀ hr₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr₀)
  apply Nat.eq_of_mul_eq_mul_left hP
  rw [Nat.multinomial_spec s j, Finset.mul_sum]
  have hterm : ∀ r ∈ s, P * Nat.multinomial s (Function.update j r (j r - 1)) =
      j r * Nat.factorial (S - 1) := fun r hr ↦ by
    have hjr := hj r hr
    have hsum : ∑ i ∈ s, Function.update j r (j r - 1) i = S - 1 := by
      have h1 :
          ∑ i ∈ s, Function.update j r (j r - 1) i = (j r - 1) + ∑ i ∈ s.erase r, j i := by
        rw [← Finset.add_sum_erase s _ hr, Function.update_self]
        exact congrArg ((j r - 1) + ·) (Finset.sum_congr rfl fun _ hi ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _)
      have h2 : S = j r + ∑ i ∈ s.erase r, j i := (Finset.add_sum_erase s j hr).symm
      omega
    have hprod : P = j r * ∏ i ∈ s, Nat.factorial (Function.update j r (j r - 1) i) := by
      have h1 : P = Nat.factorial (j r) * ∏ i ∈ s.erase r, Nat.factorial (j i) :=
        (Finset.mul_prod_erase s (fun i ↦ Nat.factorial (j i)) hr).symm
      have h2 : ∏ i ∈ s, Nat.factorial (Function.update j r (j r - 1) i) =
          Nat.factorial (j r - 1) * ∏ i ∈ s.erase r, Nat.factorial (j i) := by
        rw [← Finset.mul_prod_erase s _ hr, Function.update_self]
        exact congrArg (Nat.factorial (j r - 1) * ·) (Finset.prod_congr rfl fun _ hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      rw [h1, h2, ← Nat.mul_factorial_pred (by omega : j r ≠ 0), mul_assoc]
    rw [hprod, mul_assoc, Nat.multinomial_spec s (Function.update j r (j r - 1)), hsum]
  calc Nat.factorial S = S * Nat.factorial (S - 1) := (Nat.mul_factorial_pred (by omega)).symm
    _ = ∑ r ∈ s, j r * Nat.factorial (S - 1) := Finset.sum_mul s j (Nat.factorial (S - 1))
    _ = _ := (Finset.sum_congr rfl hterm).symm

/-- Appendix Lemma `\label{L:multinom}`: multinomial–binomial identity for `N ≥ 2` positive
integers `j₀` and `j : Fin N → ℕ`. -/
theorem multinomial_pascal_comb {N : ℕ} (hN : 2 ≤ N) (j₀ : ℕ) (hj₀ : 1 ≤ j₀)
    (j : Fin N → ℕ) (hj : ∀ r : Fin N, 1 ≤ j r) :
    let kLast : Fin N := ⟨N - 1, by omega⟩
    let jLast := j kLast
    Nat.multinomial Finset.univ j * Nat.choose (j₀ + jLast - 1) j₀ =
      ∑ r ∈ (Finset.univ : Finset (Fin N)).erase kLast,
        Nat.multinomial Finset.univ (Function.update j r (j r - 1)) *
          (Nat.choose (j₀ + jLast - 1) j₀ - Nat.choose (j₀ + jLast - 2) (j₀ - 1)) +
      Nat.multinomial Finset.univ j * Nat.choose (j₀ + jLast - 2) (j₀ - 1) +
      Nat.multinomial Finset.univ (Function.update j kLast (jLast - 1)) *
        Nat.choose (j₀ + jLast - 2) j₀ := by
  intro kLast jLast
  have hjLast : 1 ≤ jLast := hj kLast
  have hM : Nat.multinomial Finset.univ j =
      (∑ r ∈ (Finset.univ : Finset (Fin N)).erase kLast,
        Nat.multinomial Finset.univ (Function.update j r (j r - 1))) +
      Nat.multinomial Finset.univ (Function.update j kLast (jLast - 1)) := by
    rw [multinomial_pascal Finset.univ ⟨kLast, Finset.mem_univ kLast⟩ j (fun r _ ↦ hj r)]
    exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ kLast)).symm
  have hC : Nat.choose (j₀ + jLast - 1) j₀ =
      Nat.choose (j₀ + jLast - 2) (j₀ - 1) + Nat.choose (j₀ + jLast - 2) j₀ := by
    obtain ⟨a, ha⟩ : ∃ a, j₀ = a + 1 := ⟨j₀ - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, jLast = b + 1 := ⟨jLast - 1, by omega⟩
    rw [ha, hb]
    simpa [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
      show a + 1 + (b + 1) - 2 = a + b by omega] using Nat.choose_succ_succ (a + b) a
  have hsub : Nat.choose (j₀ + jLast - 1) j₀ - Nat.choose (j₀ + jLast - 2) (j₀ - 1) =
      Nat.choose (j₀ + jLast - 2) j₀ := by omega
  rw [← Finset.sum_mul, hsub, hM, hC]
  ring

/-- `N = 2` binomial specialization of Appendix Lemma `\label{L:multinom}`. -/
theorem choose_mul_choose_identity {j₀ j₁ j₂ : ℕ}
    (hj₀ : 1 ≤ j₀) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    (j₁ + j₂).choose j₁ * (j₀ + j₂ - 1).choose j₀ =
      (j₁ + j₂ - 1).choose (j₁ - 1) *
        ((j₀ + j₂ - 1).choose j₀ - (j₀ + j₂ - 2).choose (j₀ - 1)) +
      (j₁ + j₂).choose j₁ * (j₀ + j₂ - 2).choose (j₀ - 1) +
      (j₁ + j₂ - 1).choose j₁ * (j₀ + j₂ - 2).choose j₀ := by
  let j : Fin 2 → ℕ := ![j₁, j₂]
  have hcomb := multinomial_pascal_comb (N := 2) (by omega) j₀ hj₀ j
    (Fin.forall_fin_two.mpr ⟨hj₁, hj₂⟩)
  have herase : ((Finset.univ : Finset (Fin 2)).erase ⟨1, by omega⟩) = {0} := by
    ext r; fin_cases r <;> simp
  have hm0 : Nat.multinomial Finset.univ j = (j₁ + j₂).choose j₁ := by
    rw [Nat.multinomial_univ_two, Nat.choose_eq_factorial_div_factorial (Nat.le_add_right j₁ j₂),
      Nat.add_sub_cancel_left]
  have hm1 : Nat.multinomial Finset.univ (Function.update j 0 (j 0 - 1)) =
      (j₁ + j₂ - 1).choose (j₁ - 1) := by
    rw [show Function.update j 0 (j 0 - 1) = ![j₁ - 1, j₂] by ext r; fin_cases r <;> simp [j],
      Nat.multinomial_univ_two, Nat.choose_eq_factorial_div_factorial (by omega : j₁ - 1 ≤ _),
      show j₁ - 1 + j₂ = j₁ + j₂ - 1 by omega, show j₁ + j₂ - 1 - (j₁ - 1) = j₂ by omega]
  have hm2 :
      Nat.multinomial Finset.univ (Function.update j ⟨1, by omega⟩ (j ⟨1, by omega⟩ - 1)) =
        (j₁ + j₂ - 1).choose j₁ := by
    rw [show Function.update j ⟨1, by omega⟩ (j ⟨1, by omega⟩ - 1) = ![j₁, j₂ - 1] by
        ext r; fin_cases r <;> simp [j],
      Nat.multinomial_univ_two, Nat.choose_eq_factorial_div_factorial (by omega : j₁ ≤ _),
      show j₁ + (j₂ - 1) = j₁ + j₂ - 1 by omega, show j₁ + j₂ - 1 - j₁ = j₂ - 1 by omega]
  dsimp only at hcomb
  rw [herase, Finset.sum_singleton, hm0, hm1, hm2] at hcomb
  simpa [j] using hcomb

/-! ### Errant-Loop Generating Series and Fintype Helpers -/

section ErrantLoopSeries

variable {V : Type*} [Quiver V]

/-- Generating monomial of a single traversal of the errant self-loop `e₀ : v_e ⟶ v_e`. -/
@[expose] noncomputable def errantLoopSeries (G : WeightedQuiver V) {v_e : V}
    (e₀ : v_e ⟶ v_e) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.C (Polynomial.X ^ G.combs e₀) * PowerSeries.X ^ G.len e₀

/-- Unfolding lemma for `errantLoopSeries`. -/
theorem errantLoopSeries_def (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e) :
    errantLoopSeries G e₀ =
      PowerSeries.C (Polynomial.X ^ G.combs e₀) * PowerSeries.X ^ G.len e₀ := rfl

/-- `Fintype` instance for errant-loop multiplicities of weighted length `n`. -/
@[instance_reducible]
def fintypeLoopMultOfLen (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    (n : ℕ) : Fintype { k : ℕ // k * G.len e₀ = n } :=
  Fintype.subtype ((Finset.range (n + 1)).filter fun k ↦ k * G.len e₀ = n) fun k ↦ by
    have hpos := G.len_pos e₀
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro _
    have : k ≤ k * G.len e₀ := Nat.le_mul_of_pos_right k hpos
    omega

/-- Geometric series `∑ k ≥ 0, I₀^k` of errant-loop multiplicities. -/
@[expose] noncomputable def errantLoopGeomSeries (G : WeightedQuiver V) {v_e : V}
    (e₀ : v_e ⟶ v_e) : PowerSeries (Polynomial ℤ) :=
  @weightedSeries ℕ (fun k ↦ k * G.len e₀) (fun k ↦ k * G.combs e₀) (fintypeLoopMultOfLen G e₀)

/-- Unfolding lemma for `errantLoopGeomSeries`. -/
theorem errantLoopGeomSeries_def (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e) :
    errantLoopGeomSeries G e₀ =
      @weightedSeries ℕ (fun k ↦ k * G.len e₀) (fun k ↦ k * G.combs e₀)
        (fintypeLoopMultOfLen G e₀) := rfl

/-- Geometric series identity `(1 - I₀) * S₀ = 1`. -/
theorem one_sub_errantLoopSeries_mul_geom (G : WeightedQuiver V) {v_e : V}
    (e₀ : v_e ⟶ v_e) : (1 - errantLoopSeries G e₀) * errantLoopGeomSeries G e₀ = 1 := by
  let _ := fintypeLoopMultOfLen G e₀
  have hLpos := G.len_pos e₀
  have hS :
      errantLoopGeomSeries G e₀ = 1 + errantLoopSeries G e₀ * errantLoopGeomSeries G e₀ := by
    apply PowerSeries.ext
    intro n
    rw [map_add]
    conv_lhs => rw [errantLoopGeomSeries_def, coeff_weightedSeries]
    have hmul : PowerSeries.coeff n (errantLoopSeries G e₀ * errantLoopGeomSeries G e₀) =
        if G.len e₀ ≤ n then Polynomial.X ^ G.combs e₀ *
          PowerSeries.coeff (n - G.len e₀) (errantLoopGeomSeries G e₀) else 0 := by
      have hc : errantLoopSeries G e₀ * errantLoopGeomSeries G e₀ = PowerSeries.X ^ G.len e₀ *
          (PowerSeries.C (Polynomial.X ^ G.combs e₀) * errantLoopGeomSeries G e₀) := by
        rw [errantLoopSeries_def]; ring
      rw [hc, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> [rw [PowerSeries.coeff_C_mul]; rfl]
    rw [hmul, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      have hnot : ¬ (G.len e₀ ≤ 0) := by omega
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), ↓reduceIte, add_zero]
      let eU : { k : ℕ // k * G.len e₀ = 0 } ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ ⟨0, Nat.zero_mul _⟩,
        fun ⟨k, hk⟩ ↦ (Nat.mul_eq_zero.mp hk).elim (fun h ↦ by subst h; rfl) (by omega),
        fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv eU _ (fun _ ↦ (1 : Polynomial ℤ)) (fun ⟨k, hk⟩ ↦ by
        rcases Nat.mul_eq_zero.mp hk with rfl | _ <;> [simp; omega])]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), zero_add]
      by_cases hnL : G.len e₀ ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnL h), errantLoopGeomSeries_def,
          coeff_weightedSeries, Finset.mul_sum]
        let eS : { k : ℕ // k * G.len e₀ = n - G.len e₀ } ≃ { m : ℕ // m * G.len e₀ = n } :=
          ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [Nat.add_mul, Nat.one_mul, hk]; omega⟩,
            fun ⟨m, hm⟩ ↦ ⟨m - 1, by
              have : m ≠ 0 := by rintro rfl; simp at hm; exact hn0 hm.symm
              rw [Nat.sub_mul, Nat.one_mul, hm]⟩,
            fun ⟨k, _⟩ ↦ Subtype.ext (Nat.add_sub_cancel k 1),
            fun ⟨m, hm⟩ ↦ Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by
              rintro rfl; simp at hm; exact hn0 hm.symm)))⟩
        exact (Fintype.sum_equiv eS
          (fun k ↦ (Polynomial.X ^ G.combs e₀ * Polynomial.X ^ (k.1 * G.combs e₀) : Polynomial ℤ))
          (fun m ↦ (Polynomial.X ^ (m.1 * G.combs e₀) : Polynomial ℤ)) fun ⟨k, _⟩ ↦ by
            simp only [eS, Equiv.coe_fn_mk, Nat.add_mul, Nat.one_mul, pow_add, mul_comm]).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnL)]
        refine Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ ?_
        exfalso
        rcases k with _ | k
        · simp at hk; exact hn0 hk.symm
        · have : G.len e₀ ≤ (k + 1) * G.len e₀ := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega
  calc (1 - errantLoopSeries G e₀) * errantLoopGeomSeries G e₀
      = errantLoopGeomSeries G e₀ - errantLoopSeries G e₀ * errantLoopGeomSeries G e₀ := by ring
    _ = 1 := by nth_rw 1 [hS]; ring

private lemma weightedSeries_eq_sum {α : Type*} [Fintype α] (len combs : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }] :
    weightedSeries len combs =
      ∑ a : α, PowerSeries.C (Polynomial.X ^ combs a) * PowerSeries.X ^ len a := by
  classical
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries, map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rw [← Finset.sum_subtype (Finset.univ.filter fun a : α ↦ len a = n)
    (fun _ ↦ by simp) (fun a ↦ (Polynomial.X ^ combs a : Polynomial ℤ)), Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [eq_comm]

@[instance_reducible]
private def fintypeSubtypeOfFintype {α : Type*} [Fintype α] (len : α → ℕ) (n : ℕ) :
    Fintype { a : α // len a = n } :=
  Fintype.subtype (Finset.univ.filter fun a : α ↦ len a = n) (fun _ ↦ by simp)

@[instance_reducible]
private def fintypeProdNatOfLen {α : Type*} [Fintype α] (base : α → ℕ)
    {L₀ : ℕ} (hL₀ : 0 < L₀) (n : ℕ) : Fintype { x : α × ℕ // base x.1 + x.2 * L₀ = n } :=
  Fintype.subtype (((Finset.univ : Finset α) ×ˢ Finset.range (n + 1)).filter
      fun x ↦ base x.1 + x.2 * L₀ = n) fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      true_and, and_iff_right_iff_imp]
    intro _
    have : x.2 ≤ x.2 * L₀ := Nat.le_mul_of_pos_right x.2 hL₀
    omega

@[instance_reducible]
private def fintypeSumOfLen {α β : Type*} (len₁ : α → ℕ) (len₂ : β → ℕ) (n : ℕ)
    [Fintype { a : α // len₁ a = n }] [Fintype { b : β // len₂ b = n }] :
    Fintype { x : α ⊕ β // Sum.elim len₁ len₂ x = n } :=
  Fintype.ofEquiv ({ a : α // len₁ a = n } ⊕ { b : β // len₂ b = n })
    ⟨fun | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩ | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩,
      fun | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩ | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩,
      fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl, fun ⟨x, _⟩ ↦ by cases x <;> rfl⟩

@[instance_reducible]
private def fintypeProdListOfLen {α β : Type*} [DecidableEq α] [DecidableEq β]
    (lenA : α → ℕ) (lenB : β → ℕ) (hB : ∀ b, 1 ≤ lenB b)
    [∀ n : ℕ, Fintype { a : α // lenA a = n }] [∀ n : ℕ, Fintype { b : β // lenB b = n }]
    (n : ℕ) : Fintype { x : α × List β // lenA x.1 + listLen lenB x.2 = n } :=
  Fintype.subtype ((Finset.range (n + 1)).biUnion fun d ↦
      ((Finset.univ : Finset { a : α // lenA a = d }).image Subtype.val) ×ˢ
        listsOfLen lenB (n - d)) fun x ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, true_and, Subtype.exists, exists_prop, exists_eq_right,
      mem_listsOfLen_iff lenB hB]
    exact ⟨fun ⟨_, _, _, _⟩ ↦ by omega, fun _ ↦ ⟨lenA x.1, by omega, rfl, by omega⟩⟩

private lemma weightedSeries_prod_nat {α : Type*} [Fintype α]
    (baseLen baseCombs : α → ℕ) (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e) :
    @weightedSeries (α × ℕ) (fun x ↦ baseLen x.1 + x.2 * G.len e₀)
      (fun x ↦ baseCombs x.1 + x.2 * G.combs e₀) (fintypeProdNatOfLen baseLen (G.len_pos e₀)) =
    (∑ a : α, PowerSeries.C (Polynomial.X ^ baseCombs a) * PowerSeries.X ^ baseLen a) *
      errantLoopGeomSeries G e₀ := by
  let instA := fintypeSubtypeOfFintype baseLen
  rw [@weightedSeries_prod α ℕ baseLen baseCombs (fun k ↦ k * G.len e₀)
      (fun k ↦ k * G.combs e₀) instA (fintypeLoopMultOfLen G e₀)
      (fintypeProdNatOfLen baseLen (G.len_pos e₀)),
    @weightedSeries_eq_sum _ _ baseLen baseCombs instA, errantLoopGeomSeries_def]

end ErrantLoopSeries

/-! ### Theorem `\label{T:PCN}` (`\label{e:PCNBn}` and `\label{e:PCNBnk}`) -/

section PseudoGeneratingSeries

/-- `Fintype` instance for arcs in `WithoutLoopVertex V e₀`. -/
@[instance_reducible]
scoped instance instFintypeWithoutLoopHom {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] [∀ a b : V, DecidableEq (a ⟶ b)]
    {v_e : V} {e₀ : v_e ⟶ v_e} (u v : WithoutLoopVertex V e₀) : Fintype (u ⟶ v) :=
  Subtype.fintype fun e ↦ isLoopArc e₀ u.val v.val e = false

/-- `DecidableEq` instance for arcs in `WithoutLoopVertex V e₀`. -/
@[instance_reducible]
scoped instance instDecidableEqWithoutLoopHom {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} {e₀ : v_e ⟶ v_e}
    (u v : WithoutLoopVertex V e₀) : DecidableEq (u ⟶ v) :=
  Subtype.instDecidableEq

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]

/-- Generating polynomial of plain inner cycles at `v_p` avoiding `v₀` and `v_e`. -/
@[expose] noncomputable def plainInnerSeries (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    (v₀ v_p : V) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    PowerSeries (Polynomial ℤ) :=
  let _ := fintypeInnerCycle hCN
  ∑ r : PlainInnerCycle e₀ v₀ v_p,
    PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r.1.1.1) *
      PowerSeries.X ^ (G.withoutLoop e₀).pathLen r.1.1.1

/-- Unfolding lemma for `plainInnerSeries`. -/
theorem plainInnerSeries_def (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    (v₀ v_p : V) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    plainInnerSeries G e₀ v₀ v_p hCN =
      let _ := fintypeInnerCycle hCN
      ∑ r : PlainInnerCycle e₀ v₀ v_p,
        PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r.1.1.1) *
          PowerSeries.X ^ (G.withoutLoop e₀).pathLen r.1.1.1 := rfl

/-- Generating polynomial of non-plain inner cycles at `v_p` visiting `v_e` and avoiding `v₀`. -/
@[expose] noncomputable def nonPlainInnerSeries (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    (v₀ v_p : V) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    PowerSeries (Polynomial ℤ) :=
  let _ := fintypeInnerCycle hCN
  ∑ r : NonPlainInnerCycle e₀ v₀ v_p,
    PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r.1.1.1) *
      PowerSeries.X ^ (G.withoutLoop e₀).pathLen r.1.1.1

/-- Unfolding lemma for `nonPlainInnerSeries`. -/
theorem nonPlainInnerSeries_def (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    (v₀ v_p : V) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    nonPlainInnerSeries G e₀ v₀ v_p hCN =
      let _ := fintypeInnerCycle hCN
      ∑ r : NonPlainInnerCycle e₀ v₀ v_p,
        PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r.1.1.1) *
          PowerSeries.X ^ (G.withoutLoop e₀).pathLen r.1.1.1 := rfl

/-- Generating polynomial of plain common circuits avoiding `v_e` in both halves. -/
@[expose] noncomputable def plainCommonCircuitSeries (G : WeightedQuiver V) {v_e : V}
    (e₀ : v_e ⟶ v_e) (v₀ v_p : V) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    PowerSeries (Polynomial ℤ) :=
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  ∑ cc : PlainCommonCircuit e₀ v₀ v_p,
    PowerSeries.C (Polynomial.X ^
      ((G.withoutLoop e₀).pathCombs cc.1.1.1 + (G.withoutLoop e₀).pathCombs cc.1.2.1)) *
      PowerSeries.X ^
        ((G.withoutLoop e₀).pathLen cc.1.1.1 + (G.withoutLoop e₀).pathLen cc.1.2.1)

/-- Unfolding lemma for `plainCommonCircuitSeries`. -/
theorem plainCommonCircuitSeries_def (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    (v₀ v_p : V) (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩) :
    plainCommonCircuitSeries G e₀ v₀ v_p hCN =
      let _ := fintypeFirstHalf hCN
      let _ := fintypeSecondHalf hCN
      ∑ cc : PlainCommonCircuit e₀ v₀ v_p,
        PowerSeries.C (Polynomial.X ^
          ((G.withoutLoop e₀).pathCombs cc.1.1.1 + (G.withoutLoop e₀).pathCombs cc.1.2.1)) *
          PowerSeries.X ^
            ((G.withoutLoop e₀).pathLen cc.1.1.1 + (G.withoutLoop e₀).pathLen cc.1.2.1) := rfl

/-- Fundamental generating-series equation for a digraph with an errant self-loop `e₀ : v_e ⟶ v_e`
and pseudo-common node `v_p`:
`((1 - I₀)*(1 - I_p) - I_np)*(1 - O)*W - (C - I₀*C_pc)*W = (1 - I₀)*(1 - I_p) - I_np`. -/
theorem pseudoCommonNode_walkSeries_eq (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hne_e0 : v_e ≠ v₀) (hne_ep : v_e ≠ v_p)
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices) :
    ((1 - errantLoopSeries G e₀) * (1 - plainInnerSeries G e₀ v₀ v_p hCN) -
        nonPlainInnerSeries G e₀ v₀ v_p hCN) *
      (1 - outerSeries (G.withoutLoop e₀) ⟨v₀⟩ ⟨v_p⟩ hCN) * walkSeries G v₀ -
      (commonCircuitSeries (G.withoutLoop e₀) ⟨v₀⟩ ⟨v_p⟩ hCN -
        errantLoopSeries G e₀ * plainCommonCircuitSeries G e₀ v₀ v_p hCN) *
      walkSeries G v₀ =
    (1 - errantLoopSeries G e₀) * (1 - plainInnerSeries G e₀ v₀ v_p hCN) -
      nonPlainInnerSeries G e₀ v₀ v_p hCN := by
  classical
  let G' := G.withoutLoop e₀
  let instOut := fintypeOuterCycle hCN
  let instInn := fintypeInnerCycle hCN
  let instFH := fintypeFirstHalf hCN
  let instSH := fintypeSecondHalf hCN
  let PI := PlainInnerCycle e₀ v₀ v_p
  let NPI := NonPlainInnerCycle e₀ v₀ v_p
  let PCC := PlainCommonCircuit e₀ v₀ v_p
  let NPCC := NonPlainCommonCircuit e₀ v₀ v_p
  let lenO : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ → ℕ := fun o ↦ G'.pathLen o.1.1
  let combsO : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ → ℕ :=
    fun o ↦ G'.pathCombs o.1.1
  let lenPI : PI → ℕ := fun r ↦ G'.pathLen r.1.1.1
  let combsPI : PI → ℕ := fun r ↦ G'.pathCombs r.1.1.1
  let lenNPIb : NPI → ℕ := fun r ↦ G'.pathLen r.1.1.1
  let combsNPIb : NPI → ℕ := fun r ↦ G'.pathCombs r.1.1.1
  let lenNPI : NPI × ℕ → ℕ := fun x ↦ lenNPIb x.1 + x.2 * G.len e₀
  let combsNPI : NPI × ℕ → ℕ := fun x ↦ combsNPIb x.1 + x.2 * G.combs e₀
  let lenI := Sum.elim lenPI lenNPI
  let combsI := Sum.elim combsPI combsNPI
  let lenPCC : PCC → ℕ := fun cc ↦ G'.pathLen cc.1.1.1 + G'.pathLen cc.1.2.1
  let combsPCC : PCC → ℕ := fun cc ↦ G'.pathCombs cc.1.1.1 + G'.pathCombs cc.1.2.1
  let lenNPCCb : NPCC → ℕ := fun cc ↦ G'.pathLen cc.1.1.1 + G'.pathLen cc.1.2.1
  let combsNPCCb : NPCC → ℕ := fun cc ↦ G'.pathCombs cc.1.1.1 + G'.pathCombs cc.1.2.1
  let lenNPCC : NPCC × ℕ → ℕ := fun x ↦ lenNPCCb x.1 + x.2 * G.len e₀
  let combsNPCC : NPCC × ℕ → ℕ := fun x ↦ combsNPCCb x.1 + x.2 * G.combs e₀
  let lenCC := Sum.elim lenPCC lenNPCC
  let combsCC := Sum.elim combsPCC combsNPCC
  let instO_n := fintypeSubtypeOfFintype lenO
  let instPI_n := fintypeSubtypeOfFintype lenPI
  let instNPI_n := fintypeProdNatOfLen lenNPIb (G.len_pos e₀)
  let instI_n : ∀ n, Fintype { x // lenI x = n } := fun n ↦ fintypeSumOfLen lenPI lenNPI n
  have hI_pos : ∀ x : PI ⊕ (NPI × ℕ), 1 ≤ lenI x := by
    rintro (r | ⟨r, k⟩)
    · exact r.1.1.pathLen_pos G'
    · have := r.1.1.pathLen_pos G'; change 1 ≤ G'.pathLen r.1.1.1 + k * G.len e₀; omega
  let instList := fintypeListOfLen lenI hI_pos
  let instPCC_n := fintypeSubtypeOfFintype lenPCC
  let instNPCC_n := fintypeProdNatOfLen lenNPCCb (G.len_pos e₀)
  let instCC_n : ∀ n, Fintype { x // lenCC x = n } := fun n ↦ fintypeSumOfLen lenPCC lenNPCC n
  let instMid_n := fintypeProdListOfLen lenCC lenI hI_pos
  let lenMid : (PCC ⊕ NPCC × ℕ) × List (PI ⊕ NPI × ℕ) → ℕ := fun p ↦ lenCC p.1 + listLen lenI p.2
  let combsMid : (PCC ⊕ NPCC × ℕ) × List (PI ⊕ NPI × ℕ) → ℕ :=
    fun p ↦ combsCC p.1 + listCombs combsI p.2
  let instSum_n : ∀ n, Fintype { x // Sum.elim lenO lenMid x = n } :=
    fun n ↦ fintypeSumOfLen lenO lenMid n
  let eFR := firstReturnPseudoEquiv e₀ hne_e0 hne_ep hCN hO_plain
  have hcongr := @weightedSeries_congr _ (FirstReturnCycle v₀)
    (Sum.elim lenO lenMid) (Sum.elim combsO combsMid) (fun c ↦ G.pathLen c.1)
    (fun c ↦ G.pathCombs c.1) instSum_n (fintypeFirstReturnOfLen G v₀) eFR.symm
    (fun | Sum.inl o =>
             (firstReturnPseudoEquiv_symm_inl_weights G e₀ hne_e0 hne_ep hCN hO_plain o).1
         | Sum.inr (c, L) =>
             (firstReturnPseudoEquiv_symm_inr_weights G e₀ hne_e0 hne_ep hCN hO_plain c L).1)
    (fun | Sum.inl o =>
             (firstReturnPseudoEquiv_symm_inl_weights G e₀ hne_e0 hne_ep hCN hO_plain o).2
         | Sum.inr (c, L) =>
             (firstReturnPseudoEquiv_symm_inr_weights G e₀ hne_e0 hne_ep hCN hO_plain c L).2)
  have hFR : firstReturnSeries G v₀ = @weightedSeries _ lenO combsO instO_n +
      ((@weightedSeries _ lenPCC combsPCC instPCC_n +
          @weightedSeries _ lenNPCC combsNPCC instNPCC_n) *
        @weightedSeries _ (listLen lenI) (listCombs combsI) instList) := by
    rw [firstReturnSeries_def, ← hcongr,
      @weightedSeries_sum _ _ lenO combsO lenMid combsMid instO_n instMid_n instSum_n,
      @weightedSeries_prod _ _ lenCC combsCC (listLen lenI) (listCombs combsI)
        instCC_n instList instMid_n,
      @weightedSeries_sum _ _ lenPCC combsPCC lenNPCC combsNPCC instPCC_n instNPCC_n instCC_n]
  have hO_eq : @weightedSeries _ lenO combsO instO_n = outerSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN :=
    @weightedSeries_eq_sum _ instOut lenO combsO instO_n
  have hPI_eq : @weightedSeries _ lenPI combsPI instPI_n = plainInnerSeries G e₀ v₀ v_p hCN :=
    @weightedSeries_eq_sum _ _ lenPI combsPI instPI_n
  have hNPI_eq : @weightedSeries _ lenNPI combsNPI instNPI_n =
      nonPlainInnerSeries G e₀ v₀ v_p hCN * errantLoopGeomSeries G e₀ := by
    simpa [nonPlainInnerSeries_def] using weightedSeries_prod_nat lenNPIb combsNPIb G e₀
  have hPCC_eq : @weightedSeries _ lenPCC combsPCC instPCC_n =
      plainCommonCircuitSeries G e₀ v₀ v_p hCN :=
    @weightedSeries_eq_sum _ _ lenPCC combsPCC instPCC_n
  let nonPlainCCSeries : PowerSeries (Polynomial ℤ) :=
    ∑ cc : NPCC, PowerSeries.C (Polynomial.X ^ combsNPCCb cc) * PowerSeries.X ^ lenNPCCb cc
  have hNPCC_eq : @weightedSeries _ lenNPCC combsNPCC instNPCC_n =
      nonPlainCCSeries * errantLoopGeomSeries G e₀ :=
    weightedSeries_prod_nat lenNPCCb combsNPCCb G e₀
  have hCC_part : plainCommonCircuitSeries G e₀ v₀ v_p hCN + nonPlainCCSeries =
      commonCircuitSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN := by
    let ePart : PCC ⊕ NPCC ≃ CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ :=
      ⟨fun | Sum.inl cc => cc.1 | Sum.inr cc => cc.1,
        fun cc ↦ if h : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ cc.1.1.vertices ∧
            (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ cc.2.1.vertices then Sum.inl ⟨cc, h⟩
          else Sum.inr ⟨cc, (not_and_or.mp h).imp not_not.mp not_not.mp⟩,
        fun | Sum.inl ⟨_, h⟩ => by simp [h]
            | Sum.inr ⟨_, h⟩ => by
              have hn : ¬ ((⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ _ ∧ _) := fun hn ↦ h.elim hn.1 hn.2
              simp [hn],
        fun cc ↦ by dsimp only; split_ifs <;> rfl⟩
    rw [plainCommonCircuitSeries_def, commonCircuitSeries_def]
    dsimp only [nonPlainCCSeries, lenNPCCb, combsNPCCb, G']
    have hsum := Fintype.sum_equiv ePart
      (fun x : PCC ⊕ NPCC ↦ (PowerSeries.C (Polynomial.X ^ (G'.pathCombs (ePart x).1.1 +
          G'.pathCombs (ePart x).2.1) : Polynomial ℤ) *
        PowerSeries.X ^ (G'.pathLen (ePart x).1.1 + G'.pathLen (ePart x).2.1) :
          PowerSeries (Polynomial ℤ)))
      (fun cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩ ↦
        (PowerSeries.C (Polynomial.X ^ (G'.pathCombs cc.1.1 +
          G'.pathCombs cc.2.1) : Polynomial ℤ) *
        PowerSeries.X ^ (G'.pathLen cc.1.1 + G'.pathLen cc.2.1) : PowerSeries (Polynomial ℤ)))
      (fun _ ↦ rfl)
    rw [Fintype.sum_sum_type] at hsum
    convert hsum
  let Lser := @weightedSeries _ (listLen lenI) (listCombs combsI) instList
  have hI_sum : @weightedSeries _ lenI combsI instI_n = plainInnerSeries G e₀ v₀ v_p hCN +
      nonPlainInnerSeries G e₀ v₀ v_p hCN * errantLoopGeomSeries G e₀ := by
    rw [@weightedSeries_sum _ _ lenPI combsPI lenNPI combsNPI instPI_n instNPI_n instI_n,
      hPI_eq, hNPI_eq]
  have hlist : Lser = 1 + (plainInnerSeries G e₀ v₀ v_p hCN +
      nonPlainInnerSeries G e₀ v₀ v_p hCN * errantLoopGeomSeries G e₀) * Lser := by
    simpa [Lser, hI_sum] using @weightedSeries_list _ _ lenI combsI hI_pos instI_n
  let P := (1 - errantLoopSeries G e₀) * (1 - plainInnerSeries G e₀ v₀ v_p hCN) -
    nonPlainInnerSeries G e₀ v₀ v_p hCN
  have hGeom := one_sub_errantLoopSeries_mul_geom G e₀
  have hP_L : P * Lser = 1 - errantLoopSeries G e₀ := by
    have hP_factor : P = (1 - errantLoopSeries G e₀) * (1 - (plainInnerSeries G e₀ v₀ v_p hCN +
        nonPlainInnerSeries G e₀ v₀ v_p hCN * errantLoopGeomSeries G e₀)) := by
      dsimp only [P]
      calc (1 - errantLoopSeries G e₀) * (1 - plainInnerSeries G e₀ v₀ v_p hCN) -
            nonPlainInnerSeries G e₀ v₀ v_p hCN
          = (1 - errantLoopSeries G e₀) * (1 - plainInnerSeries G e₀ v₀ v_p hCN) -
              ((1 - errantLoopSeries G e₀) * errantLoopGeomSeries G e₀) *
                nonPlainInnerSeries G e₀ v₀ v_p hCN := by rw [hGeom, one_mul]
        _ = _ := by ring
    have h1L : (1 - (plainInnerSeries G e₀ v₀ v_p hCN +
        nonPlainInnerSeries G e₀ v₀ v_p hCN * errantLoopGeomSeries G e₀)) * Lser = 1 := by
      calc _ = Lser - (plainInnerSeries G e₀ v₀ v_p hCN +
              nonPlainInnerSeries G e₀ v₀ v_p hCN * errantLoopGeomSeries G e₀) * Lser := by ring
        _ = 1 := by nth_rw 1 [hlist]; ring
    rw [hP_factor, mul_assoc, h1L, mul_one]
  have hC_factor : (1 - errantLoopSeries G e₀) *
      (plainCommonCircuitSeries G e₀ v₀ v_p hCN + nonPlainCCSeries * errantLoopGeomSeries G e₀) =
      commonCircuitSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN -
        errantLoopSeries G e₀ * plainCommonCircuitSeries G e₀ v₀ v_p hCN := by
    calc _ = (1 - errantLoopSeries G e₀) * plainCommonCircuitSeries G e₀ v₀ v_p hCN +
          ((1 - errantLoopSeries G e₀) * errantLoopGeomSeries G e₀) * nonPlainCCSeries := by ring
      _ = (plainCommonCircuitSeries G e₀ v₀ v_p hCN + nonPlainCCSeries) -
            errantLoopSeries G e₀ * plainCommonCircuitSeries G e₀ v₀ v_p hCN := by
          rw [hGeom, one_mul]; ring
      _ = _ := by rw [hCC_part]
  have hmain := one_sub_firstReturnSeries_mul_walkSeries G v₀
  rw [hFR, hO_eq, hPCC_eq, hNPCC_eq] at hmain
  have hmul := congrArg (P * ·) hmain
  have hL_term : P * (1 - (outerSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN +
      (plainCommonCircuitSeries G e₀ v₀ v_p hCN +
        nonPlainCCSeries * errantLoopGeomSeries G e₀) * Lser)) =
      P * (1 - outerSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN) -
        (commonCircuitSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN -
          errantLoopSeries G e₀ * plainCommonCircuitSeries G e₀ v₀ v_p hCN) := by
    calc _ = P * (1 - outerSeries G' ⟨v₀⟩ ⟨v_p⟩ hCN) -
          (P * Lser) * (plainCommonCircuitSeries G e₀ v₀ v_p hCN +
            nonPlainCCSeries * errantLoopGeomSeries G e₀) := by ring
      _ = _ := by rw [hP_L, hC_factor]
  rw [← mul_assoc, hL_term, sub_mul, mul_one] at hmul
  exact hmul

private lemma plainInnerSeries_eq_monomial (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (r₁ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₁ : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r₁.1.1.vertices)
    (huniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices → r = r₁) :
    plainInnerSeries G e₀ v₀ v_p hCN =
      PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r₁.1.1) *
        PowerSeries.X ^ (G.withoutLoop e₀).pathLen r₁.1.1 := by
  have h : ∀ (inst : Fintype (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)), (let _ := inst
      ∑ r : PlainInnerCycle e₀ v₀ v_p,
        (PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r.1.1.1 : Polynomial ℤ) *
          PowerSeries.X ^ (G.withoutLoop e₀).pathLen r.1.1.1 : PowerSeries (Polynomial ℤ))) =
      (PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r₁.1.1 : Polynomial ℤ) *
        PowerSeries.X ^ (G.withoutLoop e₀).pathLen r₁.1.1 : PowerSeries (Polynomial ℤ)) := by
    intro inst; dsimp only
    refine Finset.sum_eq_single (⟨r₁, hr₁⟩ : PlainInnerCycle e₀ v₀ v_p)
      (fun r _ hr ↦ absurd (Subtype.ext (huniq r.1 r.2)) hr) (fun hm ↦ by simp at hm)
  rw [plainInnerSeries_def]
  exact h (fintypeInnerCycle hCN)

private lemma nonPlainInnerSeries_eq_monomial (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (r₂ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₂ : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r₂.1.1.vertices)
    (huniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices → r = r₂) :
    nonPlainInnerSeries G e₀ v₀ v_p hCN =
      PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r₂.1.1) *
        PowerSeries.X ^ (G.withoutLoop e₀).pathLen r₂.1.1 := by
  have h : ∀ (inst : Fintype (InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)), (let _ := inst
      ∑ r : NonPlainInnerCycle e₀ v₀ v_p,
        (PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r.1.1.1 : Polynomial ℤ) *
          PowerSeries.X ^ (G.withoutLoop e₀).pathLen r.1.1.1 : PowerSeries (Polynomial ℤ))) =
      (PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r₂.1.1 : Polynomial ℤ) *
        PowerSeries.X ^ (G.withoutLoop e₀).pathLen r₂.1.1 : PowerSeries (Polynomial ℤ)) := by
    intro inst; dsimp only
    refine Finset.sum_eq_single (⟨r₂, hr₂⟩ : NonPlainInnerCycle e₀ v₀ v_p)
      (fun r _ hr ↦ absurd (Subtype.ext (huniq r.1 r.2)) hr) (fun hm ↦ by simp at hm)
  rw [nonPlainInnerSeries_def]
  exact h (fintypeInnerCycle hCN)

private lemma walkSeries_pseudoCommonNode_rearrange (G : WeightedQuiver V) {v_e : V}
    (e₀ : v_e ⟶ v_e) {v₀ v_p : V}
    (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (r₁ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₁ : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r₁.1.1.vertices)
    (hr₁_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices → r = r₁)
    (r₂ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₂ : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r₂.1.1.vertices)
    (hr₂_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices → r = r₂) :
    let L : Fin 3 → ℕ :=
      ![G.len e₀, (G.withoutLoop e₀).pathLen r₁.1.1, (G.withoutLoop e₀).pathLen r₂.1.1]
    let K : Fin 3 → ℕ :=
      ![G.combs e₀, (G.withoutLoop e₀).pathCombs r₁.1.1, (G.withoutLoop e₀).pathCombs r₂.1.1]
    let I : Fin 3 → PowerSeries (Polynomial ℤ) :=
      fun r ↦ PowerSeries.C (Polynomial.X ^ K r) * PowerSeries.X ^ L r
    let O := outerSeries (G.withoutLoop e₀) ⟨v₀⟩ ⟨v_p⟩ hCN
    let C := commonCircuitSeries (G.withoutLoop e₀) ⟨v₀⟩ ⟨v_p⟩ hCN
    let Cpc := plainCommonCircuitSeries G e₀ v₀ v_p hCN
    walkSeries G v₀ = (1 - (∑ r : Fin 3, I r) + I 0 * I 1) +
      ((∑ r : Fin 3, I r) * walkSeries G v₀ - (I 0 * I 1) * walkSeries G v₀ +
        (O * walkSeries G v₀ + O * (I 0 * I 1) * walkSeries G v₀ -
          O * (∑ r : Fin 3, I r) * walkSeries G v₀) +
        C * walkSeries G v₀ - (Cpc * I 0) * walkSeries G v₀) := by
  intro L K I O C Cpc
  have hne_ep : v_e ≠ v_p := fun h ↦ by
    have h' : (⟨v_e⟩ : WithoutLoopVertex V e₀) = ⟨v_p⟩ := congrArg WithoutLoopVertex.mk h
    rw [h'] at hr₁
    exact hr₁ (Quiver.Path.start_mem_vertices r₁.1.1)
  have hne_e0 : v_e ≠ v₀ := fun h ↦ by
    have h' : (⟨v_e⟩ : WithoutLoopVertex V e₀) = ⟨v₀⟩ := congrArg WithoutLoopVertex.mk h
    rw [h'] at hr₂
    exact r₂.2 hr₂
  have hmain := pseudoCommonNode_walkSeries_eq G e₀ hne_e0 hne_ep hCN hO_plain
  rw [errantLoopSeries_def, plainInnerSeries_eq_monomial G e₀ hCN r₁ hr₁ hr₁_uniq,
    nonPlainInnerSeries_eq_monomial G e₀ hCN r₂ hr₂ hr₂_uniq] at hmain
  have hI0 : I 0 = PowerSeries.C (Polynomial.X ^ G.combs e₀) * PowerSeries.X ^ G.len e₀ := by
    simp [I, L, K]
  have hI1 : I 1 = PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r₁.1.1) *
      PowerSeries.X ^ (G.withoutLoop e₀).pathLen r₁.1.1 := by simp [I, L, K]
  have hI2 : I 2 = PowerSeries.C (Polynomial.X ^ (G.withoutLoop e₀).pathCombs r₂.1.1) *
      PowerSeries.X ^ (G.withoutLoop e₀).pathLen r₂.1.1 := by simp [I, L, K]
  rw [← hI0, ← hI1, ← hI2] at hmain
  calc walkSeries G v₀ = ((1 - I 0) * (1 - I 1) - I 2) +
        (walkSeries G v₀ - (((1 - I 0) * (1 - I 1) - I 2) * (1 - O) * walkSeries G v₀ -
          (C - I 0 * Cpc) * walkSeries G v₀)) := by rw [hmain]; ring
    _ = _ := by rw [Fin.sum_univ_three I]; ring

private lemma mon_mul_mon (L₁ K₁ L₂ K₂ : ℕ) :
    (PowerSeries.C (Polynomial.X ^ K₁) * PowerSeries.X ^ L₁ : PowerSeries (Polynomial ℤ)) *
      (PowerSeries.C (Polynomial.X ^ K₂) * PowerSeries.X ^ L₂) =
    PowerSeries.C (Polynomial.X ^ (K₁ + K₂)) * PowerSeries.X ^ (L₁ + L₂) := by
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← pow_add]

private lemma sum_fin3_swap {α : Type*} [Fintype α] (f : Fin 3 → α → ℤ) :
    (∑ r : Fin 3, ∑ a : α, f r a) = ∑ a : α, ∑ r : Fin 3, f r a := Finset.sum_comm

/-- Theorem `\label{T:PCN}`, Eq. `\label{e:PCNBnk}`: recurrence relation for comb-weighted closed
walks `B_{n,k} = walkCombsCountZ G v₀ n k` in a finite weighted directed pseudograph with errant
loop `e₀` and pseudo-common node `v_p`. -/
theorem pseudoCommonNode_walkCombsCountZ_rec (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (r₁ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₁_plain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r₁.1.1.vertices)
    (hr₁_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices → r = r₁)
    (r₂ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₂_nonplain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r₂.1.1.vertices)
    (hr₂_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices → r = r₂) (n k : ℤ) :
    let _ := fintypeOuterCycle hCN
    let _ := fintypeFirstHalf hCN
    let _ := fintypeSecondHalf hCN
    let L : Fin 3 → ℕ :=
      ![G.len e₀, (G.withoutLoop e₀).pathLen r₁.1.1, (G.withoutLoop e₀).pathLen r₂.1.1]
    let K : Fin 3 → ℕ :=
      ![G.combs e₀, (G.withoutLoop e₀).pathCombs r₁.1.1, (G.withoutLoop e₀).pathCombs r₂.1.1]
    (walkCombsCountZ G v₀ n k : ℤ) = (if n = 0 ∧ k = 0 then 1 else 0) +
      ∑ r : Fin 3,
        ((walkCombsCountZ G v₀ (n - L r) (k - K r) : ℤ) - if n = L r ∧ k = K r then 1 else 0) +
      (if n = (L 0 : ℤ) + L 1 ∧ k = (K 0 : ℤ) + K 1 then 1 else 0) -
      (walkCombsCountZ G v₀ (n - L 0 - L 1) (k - K 0 - K 1) : ℤ) +
      ∑ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
        ((walkCombsCountZ G v₀ (n - (G.withoutLoop e₀).pathLen o.1.1)
            (k - (G.withoutLoop e₀).pathCombs o.1.1) : ℤ) +
          (walkCombsCountZ G v₀ (n - (G.withoutLoop e₀).pathLen o.1.1 - L 0 - L 1)
            (k - (G.withoutLoop e₀).pathCombs o.1.1 - K 0 - K 1) : ℤ) -
          ∑ r : Fin 3, (walkCombsCountZ G v₀ (n - (G.withoutLoop e₀).pathLen o.1.1 - L r)
              (k - (G.withoutLoop e₀).pathCombs o.1.1 - K r) : ℤ)) +
      ∑ cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩, (walkCombsCountZ G v₀
        (n - ((G.withoutLoop e₀).pathLen cc.1.1 + (G.withoutLoop e₀).pathLen cc.2.1))
        (k - ((G.withoutLoop e₀).pathCombs cc.1.1 + (G.withoutLoop e₀).pathCombs cc.2.1)) : ℤ) -
      ∑ cc : PlainCommonCircuit e₀ v₀ v_p, (walkCombsCountZ G v₀
        (n - ((G.withoutLoop e₀).pathLen cc.1.1.1 + (G.withoutLoop e₀).pathLen cc.1.2.1) - L 0)
        (k - ((G.withoutLoop e₀).pathCombs cc.1.1.1 +
          (G.withoutLoop e₀).pathCombs cc.1.2.1) - K 0) : ℤ) := by
  intro _ _ _ L K
  have hw := walkSeries_pseudoCommonNode_rearrange G e₀ hCN hO_plain
    r₁ hr₁_plain hr₁_uniq r₂ hr₂_nonplain hr₂_uniq
  dsimp only at hw
  have hcoeff := congrArg (fun F ↦ seriesCoeffZ F n k) hw
  have hmul₁ : ∀ L' K' : ℕ, seriesCoeffZ ((PowerSeries.C (Polynomial.X ^ K') *
      PowerSeries.X ^ L') * walkSeries G v₀) n k =
      (walkCombsCountZ G v₀ (n - L') (k - K') : ℤ) := fun _ _ ↦ by
    rw [mul_comm, seriesCoeffZ_mul_monomial, seriesCoeffZ_walkSeries]
  rw [mon_mul_mon] at hcoeff
  simp only [seriesCoeffZ_walkSeries, seriesCoeffZ_add, seriesCoeffZ_sub, seriesCoeffZ_one,
    seriesCoeffZ_sum, seriesCoeffZ_monomial, outerSeries_def, commonCircuitSeries_def,
    plainCommonCircuitSeries_def, Finset.sum_mul, Finset.mul_sum, mon_mul_mon, hmul₁,
    Nat.cast_add, sub_add_eq_sub_sub] at hcoeff
  rw [hcoeff]
  simp only [sub_add_eq_sub_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_fin3_swap]
  ring

/-- Theorem `\label{T:PCN}`, Eq. `\label{e:PCNBn}`: recurrence relation for total closed walks
`B_n = walkCountZ G v₀ n` in a finite weighted directed pseudograph with errant loop `e₀` and
pseudo-common node `v_p`. -/
theorem pseudoCommonNode_walkCountZ_rec (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (r₁ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₁_plain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r₁.1.1.vertices)
    (hr₁_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices → r = r₁)
    (r₂ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₂_nonplain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r₂.1.1.vertices)
    (hr₂_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices → r = r₂) (n : ℤ) :
    let _ := fintypeOuterCycle hCN
    let _ := fintypeFirstHalf hCN
    let _ := fintypeSecondHalf hCN
    let L : Fin 3 → ℕ :=
      ![G.len e₀, (G.withoutLoop e₀).pathLen r₁.1.1, (G.withoutLoop e₀).pathLen r₂.1.1]
    (walkCountZ G v₀ n : ℤ) = (if n = 0 then 1 else 0) +
      ∑ r : Fin 3, ((walkCountZ G v₀ (n - L r) : ℤ) - if n = L r then 1 else 0) +
      (if n = (L 0 : ℤ) + L 1 then 1 else 0) - (walkCountZ G v₀ (n - L 0 - L 1) : ℤ) +
      ∑ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
        ((walkCountZ G v₀ (n - (G.withoutLoop e₀).pathLen o.1.1) : ℤ) +
          (walkCountZ G v₀ (n - (G.withoutLoop e₀).pathLen o.1.1 - L 0 - L 1) : ℤ) -
          ∑ r : Fin 3, (walkCountZ G v₀ (n - (G.withoutLoop e₀).pathLen o.1.1 - L r) : ℤ)) +
      ∑ cc : CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩, (walkCountZ G v₀
        (n - ((G.withoutLoop e₀).pathLen cc.1.1 + (G.withoutLoop e₀).pathLen cc.2.1)) : ℤ) -
      ∑ cc : PlainCommonCircuit e₀ v₀ v_p, (walkCountZ G v₀
        (n - ((G.withoutLoop e₀).pathLen cc.1.1.1 + (G.withoutLoop e₀).pathLen cc.1.2.1) -
          L 0) : ℤ) := by
  intro _ _ _ L
  have hw := walkSeries_pseudoCommonNode_rearrange G e₀ hCN hO_plain
    r₁ hr₁_plain hr₁_uniq r₂ hr₂_nonplain hr₂_uniq
  dsimp only at hw
  let φ := Polynomial.evalRingHom (1 : ℤ)
  have hmap := congrArg (PowerSeries.map φ) hw
  have h1 : ∀ a b : ℕ, (PowerSeries.map φ) (PowerSeries.C (Polynomial.X ^ a) * PowerSeries.X ^ b) =
      PowerSeries.X ^ b := fun _ _ ↦ by simp [φ]
  simp only [map_add, map_sub, map_mul, map_one, map_sum, outerSeries_def,
    commonCircuitSeries_def, plainCommonCircuitSeries_def, h1] at hmap
  rw [← walkCountSeries_def] at hmap
  have hcoeff := congrArg (fun F ↦ seriesCoeffZ₁ F n) hmap
  have hmul₁ : ∀ L' : ℕ, seriesCoeffZ₁ (PowerSeries.X ^ L' * walkCountSeries G v₀) n =
      (walkCountZ G v₀ (n - L') : ℤ) := fun _ ↦ by
    rw [mul_comm, seriesCoeffZ₁_mul_X_pow, seriesCoeffZ₁_walkCountSeries]
  simp only [seriesCoeffZ₁_walkCountSeries, seriesCoeffZ₁_add, seriesCoeffZ₁_sub,
    seriesCoeffZ₁_one, seriesCoeffZ₁_sum, seriesCoeffZ₁_X_pow, Finset.sum_mul, Finset.mul_sum,
    ← pow_add, hmul₁, Nat.cast_add, sub_add_eq_sub_sub] at hcoeff
  rw [hcoeff]
  simp only [sub_add_eq_sub_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_fin3_swap]
  ring

/-- Indexed `Fin`-parameterized form of Eq. `\label{e:PCNBnk}`, with `r : Fin 3`
fixing the source's `\sum_{r=0}^N` outer-cycle typographical error. -/
theorem pseudoCommonNode_walkCombsCountZ_rec_fin (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (r₁ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₁_plain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r₁.1.1.vertices)
    (hr₁_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices → r = r₁)
    (r₂ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₂_nonplain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r₂.1.1.vertices)
    (hr₂_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices → r = r₂)
    {N_o N_c N_pc : ℕ} (eO : Fin N_o ≃ OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (eC : Fin N_c ≃ CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (ePC : Fin N_pc ≃ PlainCommonCircuit e₀ v₀ v_p) (n k : ℤ) :
    let L : Fin 3 → ℕ :=
      ![G.len e₀, (G.withoutLoop e₀).pathLen r₁.1.1, (G.withoutLoop e₀).pathLen r₂.1.1]
    let K : Fin 3 → ℕ :=
      ![G.combs e₀, (G.withoutLoop e₀).pathCombs r₁.1.1, (G.withoutLoop e₀).pathCombs r₂.1.1]
    let lO := fun i : Fin N_o ↦ (G.withoutLoop e₀).pathLen (eO i).1.1
    let kO := fun i : Fin N_o ↦ (G.withoutLoop e₀).pathCombs (eO i).1.1
    let lC := fun i : Fin N_c ↦
      (G.withoutLoop e₀).pathLen (eC i).1.1 + (G.withoutLoop e₀).pathLen (eC i).2.1
    let kC := fun i : Fin N_c ↦
      (G.withoutLoop e₀).pathCombs (eC i).1.1 + (G.withoutLoop e₀).pathCombs (eC i).2.1
    let lPC := fun i : Fin N_pc ↦
      (G.withoutLoop e₀).pathLen (ePC i).1.1.1 + (G.withoutLoop e₀).pathLen (ePC i).1.2.1
    let kPC := fun i : Fin N_pc ↦
      (G.withoutLoop e₀).pathCombs (ePC i).1.1.1 + (G.withoutLoop e₀).pathCombs (ePC i).1.2.1
    (walkCombsCountZ G v₀ n k : ℤ) = (if n = 0 ∧ k = 0 then 1 else 0) +
      ∑ r : Fin 3,
        ((walkCombsCountZ G v₀ (n - L r) (k - K r) : ℤ) - if n = L r ∧ k = K r then 1 else 0) +
      (if n = (L 0 : ℤ) + L 1 ∧ k = (K 0 : ℤ) + K 1 then 1 else 0) -
      (walkCombsCountZ G v₀ (n - L 0 - L 1) (k - K 0 - K 1) : ℤ) +
      ∑ i : Fin N_o, ((walkCombsCountZ G v₀ (n - lO i) (k - kO i) : ℤ) +
        (walkCombsCountZ G v₀ (n - lO i - L 0 - L 1) (k - kO i - K 0 - K 1) : ℤ) -
        ∑ r : Fin 3, (walkCombsCountZ G v₀ (n - lO i - L r) (k - kO i - K r) : ℤ)) +
      ∑ i : Fin N_c, (walkCombsCountZ G v₀ (n - lC i) (k - kC i) : ℤ) -
      ∑ i : Fin N_pc, (walkCombsCountZ G v₀ (n - lPC i - L 0) (k - kPC i - K 0) : ℤ) := by
  let _ := fintypeOuterCycle hCN
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  rw [pseudoCommonNode_walkCombsCountZ_rec G e₀ hCN hO_plain
    r₁ hr₁_plain hr₁_uniq r₂ hr₂_nonplain hr₂_uniq n k,
    ← Fintype.sum_equiv eO _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv eC _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv ePC _ _ (fun _ ↦ rfl)]
  simp only [Nat.cast_add]

/-- Indexed `Fin`-parameterized form of Eq. `\label{e:PCNBn}`, with `r : Fin 3`
fixing the source's `\sum_{r=0}^N` outer-cycle typographical error. -/
theorem pseudoCommonNode_walkCountZ_rec_fin (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e)
    {v₀ v_p : V} (hCN : HasCommonNode (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hO_plain : ∀ o : OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ o.1.1.vertices)
    (r₁ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₁_plain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r₁.1.1.vertices)
    (hr₁_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∉ r.1.1.vertices → r = r₁)
    (r₂ : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (hr₂_nonplain : (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r₂.1.1.vertices)
    (hr₂_uniq : ∀ r : InnerCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩,
      (⟨v_e⟩ : WithoutLoopVertex V e₀) ∈ r.1.1.vertices → r = r₂)
    {N_o N_c N_pc : ℕ} (eO : Fin N_o ≃ OuterCycle (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (eC : Fin N_c ≃ CommonCircuit (⟨v₀⟩ : WithoutLoopVertex V e₀) ⟨v_p⟩)
    (ePC : Fin N_pc ≃ PlainCommonCircuit e₀ v₀ v_p) (n : ℤ) :
    let L : Fin 3 → ℕ :=
      ![G.len e₀, (G.withoutLoop e₀).pathLen r₁.1.1, (G.withoutLoop e₀).pathLen r₂.1.1]
    let lO := fun i : Fin N_o ↦ (G.withoutLoop e₀).pathLen (eO i).1.1
    let lC := fun i : Fin N_c ↦
      (G.withoutLoop e₀).pathLen (eC i).1.1 + (G.withoutLoop e₀).pathLen (eC i).2.1
    let lPC := fun i : Fin N_pc ↦
      (G.withoutLoop e₀).pathLen (ePC i).1.1.1 + (G.withoutLoop e₀).pathLen (ePC i).1.2.1
    (walkCountZ G v₀ n : ℤ) = (if n = 0 then 1 else 0) +
      ∑ r : Fin 3, ((walkCountZ G v₀ (n - L r) : ℤ) - if n = L r then 1 else 0) +
      (if n = (L 0 : ℤ) + L 1 then 1 else 0) - (walkCountZ G v₀ (n - L 0 - L 1) : ℤ) +
      ∑ i : Fin N_o, ((walkCountZ G v₀ (n - lO i) : ℤ) +
        (walkCountZ G v₀ (n - lO i - L 0 - L 1) : ℤ) -
        ∑ r : Fin 3, (walkCountZ G v₀ (n - lO i - L r) : ℤ)) +
      ∑ i : Fin N_c, (walkCountZ G v₀ (n - lC i) : ℤ) -
      ∑ i : Fin N_pc, (walkCountZ G v₀ (n - lPC i - L 0) : ℤ) := by
  let _ := fintypeOuterCycle hCN
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  rw [pseudoCommonNode_walkCountZ_rec G e₀ hCN hO_plain
    r₁ hr₁_plain hr₁_uniq r₂ hr₂_nonplain hr₂_uniq n,
    ← Fintype.sum_equiv eO _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv eC _ _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv ePC _ _ (fun _ ↦ rfl)]
  simp only [Nat.cast_add]

end PseudoGeneratingSeries

end Papers.arxiv_2209_01377

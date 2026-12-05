module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Thomas Bäck, Alfons
   Laarman, "A Decision Diagram Operation for Reachability", arXiv:2212.03684,
   https://arxiv.org/abs/2212.03684, DOI: https://doi.org/10.1007/978-3-031-27481-7_29. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03684.Defs
public import Papers.arxiv_2212_03684.Operations
public import Papers.arxiv_2212_03684.ReachBdd
public import Papers.arxiv_2212_03684.ReachMdd
public import Papers.arxiv_2212_03684.SymbolicTS

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Complexity Analysis (Ideal and Bad Cases), Paper Examples, and Witnesses

This module formalizes the complexity analysis in Section 3.2 (`main.tex:773-854`), the concrete
BDD and MDD examples from Figures 1 and 2 (`main.tex:325-340, 452-475, 489`), and unconditional
non-degenerate witnesses for the main reachability theorems of Sebastiaan Brand, Thomas Bäck, and
Alfons Laarman, *A Decision Diagram Operation for Reachability* (`arXiv:2212.03684`).

## Main definitions

- `Papers.arxiv_2212_03684.bitsValFrom`, `bitsVal`: big-endian integer value of an `n`-bit state.
- `Papers.arxiv_2212_03684.counterInit`, `counterRel`: the `n`-bit program counter ideal-case
  benchmark (`main.tex:777-831`).
- `Papers.arxiv_2212_03684.counterMemoizedCalls`: set of distinct non-terminal `(S, R)` call
  pairs explored by `ReachBdd` on the `n`-bit counter (dynamic programming cache entries).
- `Papers.arxiv_2212_03684.flipExtendRel`: the bad-case bit-flip relation
  `R' := (x_0 ⊕ x_0') ∧ R` (`main.tex:833-854`).
- `Papers.arxiv_2212_03684.fig1Bdd`, `fig2Mdd`: concrete BDD (Fig. 1) and MDD (Fig. 2) examples.

## Main results

- `Papers.arxiv_2212_03684.counterRelAt_relCofactor_00_eq_11`: `R[00] = R[11]` (`main.tex:810`).
- `Papers.arxiv_2212_03684.counter_seed_eq_init`: seed state `S_1^{init} = S_0^{init}`
  triggering an exact cache hit (`main.tex:825-827`).
- `Papers.arxiv_2212_03684.counter_reachBddLoopSteps_eq_one`: `ReachBdd` converges in 1 loop
  iteration at every level (`main.tex:829`).
- `Papers.arxiv_2212_03684.counter_memoizedCalls_card_le`: `ReachBdd` explores at most `n`
  distinct non-terminal subproblems (`O(n)` memoized calls, `main.tex:829`).
- `Papers.arxiv_2212_03684.counter_reachBfsSteps_eq`: BFS requires `2^n - 1` iterations on the
  `n`-bit counter (`main.tex:782`).
- `Papers.arxiv_2212_03684.flipExtendRel_reachBddParLoopStep_eq_bfsStep`,
  `flipExtendRel_reachBddParLoopSteps_eq_bfsSteps`: `ReachBddPar` on `R' = (x_0 ⊕ x_0') ∧ R`
  reduces identically step-for-step to BFS (`main.tex:850-852`).
- `Papers.arxiv_2212_03684.flipExtendRel_counter_reachBddLoopSteps_ge`: sequential `ReachBdd`
  takes at least `2^(n - 1)` loop iterations on `flipExtendRel (counterRel n)` (`main.tex:852`).
- `Papers.arxiv_2212_03684.reachMdd_nondegenerate_witness`,
  `reachBdd_nondegenerate_witness`: unconditional non-degenerate witnesses on nontrivial diagrams.
-/

public section

namespace Papers.arxiv_2212_03684

open DecisionDiagram

/-! ### Big-endian `n`-bit binary encoding -/

/-- Big-endian integer value of the suffix bits `(x k, x (k + 1), ..., x (n - 1))` of a bit vector
`x : Fin n → Fin 2` (`main.tex:781-809`). -/
def bitsValFrom {n : ℕ} (x : Fin n → Fin 2) : ℕ → ℕ
  | k =>
    if hk : k < n then
      (x ⟨k, hk⟩).val * 2 ^ (n - (k + 1)) + bitsValFrom x (k + 1)
    else
      0
termination_by k => n - k

/-- Big-endian integer value of an `n`-bit state `x : Fin n → Fin 2` in `{0, ..., 2^n - 1}`. -/
def bitsVal {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  bitsValFrom x 0

/-- Unfolding equation for `bitsValFrom` at `k < n`. -/
theorem bitsValFrom_lt_unfold {n k : ℕ} (x : Fin n → Fin 2) (hk : k < n) :
    bitsValFrom x k = (x ⟨k, hk⟩).val * 2 ^ (n - (k + 1)) + bitsValFrom x (k + 1) := by
  rw [bitsValFrom]
  simp only [hk, ↓reduceDIte]

/-- `bitsValFrom x k = 0` whenever `n ≤ k`. -/
theorem bitsValFrom_ge {n k : ℕ} (x : Fin n → Fin 2) (hk : n ≤ k) :
    bitsValFrom x k = 0 := by
  rw [bitsValFrom]
  have hnot : ¬ k < n := by omega
  simp only [hnot, ↓reduceDIte]

/-- `bitsValFrom x k` is strictly less than `2 ^ (n - k)`. -/
theorem bitsValFrom_lt {n : ℕ} (x : Fin n → Fin 2) :
    ∀ k : ℕ, bitsValFrom x k < 2 ^ (n - k)
  | k => by
    by_cases hk : k < n
    · rw [bitsValFrom_lt_unfold x hk]
      have hrec := bitsValFrom_lt x (k + 1)
      have hx : (x ⟨k, hk⟩).val ≤ 1 := by omega
      have hpow : 2 ^ (n - k) = 2 ^ (n - (k + 1)) + 2 ^ (n - (k + 1)) := by
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_two]
      have hmul : (x ⟨k, hk⟩).val * 2 ^ (n - (k + 1)) ≤ 2 ^ (n - (k + 1)) := by
        calc
          (x ⟨k, hk⟩).val * 2 ^ (n - (k + 1)) ≤ 1 * 2 ^ (n - (k + 1)) :=
            Nat.mul_le_mul_right _ hx
          _ = 2 ^ (n - (k + 1)) := one_mul _
      rw [hpow]
      omega
    · rw [bitsValFrom_ge x (by omega)]
      exact Nat.two_pow_pos _
termination_by k => n - k

/-- `bitsVal x < 2 ^ n`. -/
theorem bitsVal_lt {n : ℕ} (x : Fin n → Fin 2) : bitsVal x < 2 ^ n := by
  simpa only [bitsVal, Nat.sub_zero] using bitsValFrom_lt x 0

/-- `bitsValFrom x k` depends only on coordinates `t ≥ k`. -/
theorem bitsValFrom_congr {n : ℕ} :
    ∀ {k : ℕ} {x y : Fin n → Fin 2}, (∀ t : Fin n, k ≤ t.val → x t = y t) →
      bitsValFrom x k = bitsValFrom y k
  | k, x, y, hxy => by
    by_cases hk : k < n
    · rw [bitsValFrom_lt_unfold x hk, bitsValFrom_lt_unfold y hk]
      rw [hxy ⟨k, hk⟩ le_rfl]
      congr 1
      exact bitsValFrom_congr (k := k + 1) fun t ht => hxy t (by omega)
    · rw [bitsValFrom_ge x (by omega), bitsValFrom_ge y (by omega)]
termination_by k _ _ _ => n - k

/-- Updating coordinate `k` to `b` shifts `bitsValFrom` by `b * 2^(n - (k + 1))`. -/
theorem bitsValFrom_update {n k : ℕ} (x : Fin n → Fin 2) (hk : k < n) (b : Fin 2) :
    bitsValFrom (Function.update x ⟨k, hk⟩ b) k =
      b.val * 2 ^ (n - (k + 1)) + bitsValFrom x (k + 1) := by
  rw [bitsValFrom_lt_unfold _ hk, Function.update_self]
  congr 1
  apply bitsValFrom_congr
  intro t ht
  have hne : t ≠ ⟨k, hk⟩ := fun heq => by
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  exact Function.update_of_ne hne b x

/-- Updating coordinate `k` does not affect `bitsValFrom · (k + 1)`. -/
theorem bitsValFrom_succ_update {n k : ℕ} (x : Fin n → Fin 2) (hk : k < n) (b : Fin 2) :
    bitsValFrom (Function.update x ⟨k, hk⟩ b) (k + 1) = bitsValFrom x (k + 1) := by
  apply bitsValFrom_congr
  intro t ht
  have hne : t ≠ ⟨k, hk⟩ := fun heq => by
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  exact Function.update_of_ne hne b x

/-- Constructs a bit vector with prescribed suffix value `v < 2 ^ (n - k)` while preserving
prefix coordinates `< k` from `x₀`. -/
def ofBitsValFrom {n : ℕ} (x₀ : Fin n → Fin 2) (k v : ℕ) : Fin n → Fin 2 :=
  fun t =>
    if t.val < k then x₀ t
    else ⟨(v / 2 ^ (n - (t.val + 1))) % 2, Nat.mod_lt _ (by decide)⟩

/-- `ofBitsValFrom` agrees with `x₀` on all prefix coordinates `t < k`. -/
theorem ofBitsValFrom_prefix {n k v : ℕ} (x₀ : Fin n → Fin 2) (t : Fin n) (ht : t.val < k) :
    ofBitsValFrom x₀ k v t = x₀ t := by
  simp only [ofBitsValFrom, ht, ↓reduceIte]

/-- `ofBitsValFrom` realizes any suffix value `v < 2 ^ (n - k)`. -/
theorem bitsValFrom_ofBitsValFrom {n : ℕ} (x₀ : Fin n → Fin 2) :
    ∀ (k v : ℕ), v < 2 ^ (n - k) → bitsValFrom (ofBitsValFrom x₀ k v) k = v
  | k, v, hv => by
    by_cases hk : k < n
    · rw [bitsValFrom_lt_unfold _ hk]
      have hnot : ¬ k < k := Nat.lt_irrefl k
      have hcoord : (ofBitsValFrom x₀ k v ⟨k, hk⟩).val = (v / 2 ^ (n - (k + 1))) % 2 := by
        simp only [ofBitsValFrom, hnot, ↓reduceIte]
      have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      have hq_lt : v / 2 ^ (n - (k + 1)) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        omega
      have hmod_eq : (v / 2 ^ (n - (k + 1))) % 2 = v / 2 ^ (n - (k + 1)) :=
        Nat.mod_eq_of_lt hq_lt
      rw [hcoord, hmod_eq]
      have hrem_lt : v % 2 ^ (n - (k + 1)) < 2 ^ (n - (k + 1)) :=
        Nat.mod_lt v (Nat.two_pow_pos _)
      have htail :
          bitsValFrom (ofBitsValFrom x₀ k v) (k + 1) =
            bitsValFrom (ofBitsValFrom x₀ (k + 1) (v % 2 ^ (n - (k + 1)))) (k + 1) := by
        apply bitsValFrom_congr
        intro t ht
        have h1 : ¬ t.val < k := by omega
        have h2 : ¬ t.val < k + 1 := by omega
        simp only [ofBitsValFrom, h1, h2, ↓reduceIte]
        congr 1
        have hdiv_pow : 2 ^ (n - (k + 1)) =
            2 ^ (n - (t.val + 1)) * 2 ^ (t.val - k) := by
          rw [← pow_add]
          congr 1
          omega
        have h2dvd : 2 ∣ 2 ^ (t.val - k) := dvd_pow_self 2 (by omega)
        obtain ⟨c, hc⟩ := h2dvd
        have hmod_div :
            (v % (2 ^ (n - (t.val + 1)) * (2 * c))) / 2 ^ (n - (t.val + 1)) % 2 =
              (v / 2 ^ (n - (t.val + 1))) % 2 := by
          have h1' : (v % (2 ^ (n - (t.val + 1)) * (2 * c))) / 2 ^ (n - (t.val + 1)) =
              (v / 2 ^ (n - (t.val + 1))) % (2 * c) :=
            Nat.mod_mul_right_div_self v (2 ^ (n - (t.val + 1))) (2 * c)
          rw [h1', Nat.mod_mul_right_mod]
        rw [hdiv_pow, hc, hmod_div]
      rw [htail, bitsValFrom_ofBitsValFrom x₀ (k + 1) (v % 2 ^ (n - (k + 1))) hrem_lt]
      rw [mul_comm]
      exact Nat.div_add_mod v (2 ^ (n - (k + 1)))
    · rw [bitsValFrom_ge _ (by omega)]
      have hsub : n - k = 0 := by omega
      rw [hsub, pow_zero] at hv
      omega
termination_by k _ _ => n - k

/-- Evaluating `bitsVal` on `Fin.tail` shifts `bitsValFrom` by 1. -/
theorem bitsVal_tail {n : ℕ} (x : Fin (n + 1) → Fin 2) :
    bitsVal (Fin.tail x) = bitsValFrom x 1 := by
  suffices ∀ (d k : ℕ), n - k = d →
      bitsValFrom (Fin.tail x) k = bitsValFrom x (k + 1) from
    this n 0 (Nat.sub_zero n)
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [bitsValFrom_ge (Fin.tail x) (by omega), bitsValFrom_ge x (by omega)]
  | succ d ihd =>
    intro k hk
    have hklt : k < n := by omega
    have hk1 : k + 1 < n + 1 := by omega
    rw [bitsValFrom_lt_unfold (Fin.tail x) hklt, bitsValFrom_lt_unfold x hk1]
    have hsub : n - (k + 1) = n + 1 - (k + 1 + 1) := by omega
    rw [hsub]
    have hc : Fin.tail x ⟨k, hklt⟩ = x ⟨k + 1, hk1⟩ := rfl
    rw [hc, ihd (k + 1) (by omega)]

/-- Two bit vectors with equal `bitsValFrom · k` agree on all coordinates `t ≥ k`. -/
private theorem eq_on_suffix_of_bitsValFrom_eq {n : ℕ} :
    ∀ (d k : ℕ), n - k = d → ∀ (a b : Fin n → Fin 2),
      bitsValFrom a k = bitsValFrom b k → ∀ t : Fin n, k ≤ t.val → a t = b t
  | 0, k, hk, _, _, _, t, ht => by omega
  | d + 1, k, hk, a, b, hab, t, ht => by
    have hklt : k < n := by omega
    rw [bitsValFrom_lt_unfold a hklt, bitsValFrom_lt_unfold b hklt] at hab
    have ha := bitsValFrom_lt a (k + 1)
    have hb := bitsValFrom_lt b (k + 1)
    have hhead : (a ⟨k, hklt⟩).val = (b ⟨k, hklt⟩).val := by
      have ha1 : (a ⟨k, hklt⟩).val = 0 ∨ (a ⟨k, hklt⟩).val = 1 := by omega
      have hb1 : (b ⟨k, hklt⟩).val = 0 ∨ (b ⟨k, hklt⟩).val = 1 := by omega
      rcases ha1 with ha0 | ha1 <;> rcases hb1 with hb0 | hb1
      · omega
      · rw [ha0, hb1] at hab; simp only [zero_mul, zero_add, one_mul] at hab; omega
      · rw [ha1, hb0] at hab; simp only [zero_mul, zero_add, one_mul] at hab; omega
      · omega
    have htail : bitsValFrom a (k + 1) = bitsValFrom b (k + 1) := by
      rw [hhead] at hab
      omega
    by_cases htk : t.val = k
    · have heq : t = ⟨k, hklt⟩ := Fin.ext htk
      rw [heq]
      exact Fin.ext hhead
    · exact eq_on_suffix_of_bitsValFrom_eq d (k + 1) (by omega) a b htail t (by omega)

/-! ### Section 3.2: Ideal case (`n`-bit binary counter, `main.tex:777-831`) -/

/-- Initial state ROBDD at level `k`: all states whose suffix bits `k..n-1` encode `0`. -/
def counterInitAt (n k : ℕ) : ROMDDAt 2 n k :=
  ROMDDAt.ofFunAt (fun x => decide (bitsValFrom x k = 0)) k

/-- Initial state ROBDD `S_init = {⟨0, ..., 0⟩}` of the `n`-bit counter (`main.tex:781`). -/
def counterInit (n : ℕ) : ROBDD n :=
  counterInitAt n 0

/-- Transition relation ROBDD at level `2 * k`: increments the suffix bits `k..n-1` by `1`. -/
def counterRelAt (n k : ℕ) : ROMDDAt 2 (2 * n) (2 * k) :=
  ROMDDAt.ofFunAt
    (fun z =>
      let p := deinterleave z
      decide (bitsValFrom p.1 k + 1 = bitsValFrom p.2 k))
    (2 * k)

/-- Transition relation ROBDD `R` of the `n`-bit program counter (`main.tex:781-809`). -/
def counterRel (n : ℕ) : ROBDD (2 * n) :=
  counterRelAt n 0

/-- Evaluation of `counterInitAt n k`. -/
theorem eval_counterInitAt (n k : ℕ) (x : Fin n → Fin 2) :
    (counterInitAt n k).eval x = decide (bitsValFrom x k = 0) := by
  apply ROMDDAt.eval_ofFunAt
  intro u v huv
  rw [bitsValFrom_congr huv]

/-- Evaluation of `counterRelAt n k` on interleaved `(x, y)`. -/
theorem eval_counterRelAt (n k : ℕ) (x y : Fin n → Fin 2) :
    (counterRelAt n k).eval (interleave x y) =
      decide (bitsValFrom x k + 1 = bitsValFrom y k) := by
  have h := ROMDDAt.eval_ofFunAt (2 * k)
    (fun z : Fin (2 * n) → Fin 2 =>
      let p := deinterleave z
      decide (bitsValFrom p.1 k + 1 = bitsValFrom p.2 k))
    (fun z₁ z₂ hz => by
      have h1 : bitsValFrom (deinterleave z₁).1 k = bitsValFrom (deinterleave z₂).1 k :=
        bitsValFrom_congr fun t ht => by
          rw [deinterleave_fst, deinterleave_fst]
          exact hz ⟨2 * t.val, by omega⟩ (by dsimp only; omega)
      have h2 : bitsValFrom (deinterleave z₁).2 k = bitsValFrom (deinterleave z₂).2 k :=
        bitsValFrom_congr fun t ht => by
          rw [deinterleave_snd, deinterleave_snd]
          exact hz ⟨2 * t.val + 1, by omega⟩ (by dsimp only; omega)
      simp only [h1, h2])
    (interleave x y)
  simpa only [counterRelAt, deinterleave_interleave] using h

/-- `toRel` characterization of `counterRelAt n k`. -/
theorem toRel_counterRelAt (n k : ℕ) (x y : Fin n → Fin 2) :
    (counterRelAt n k).toRel x y ↔ bitsValFrom x k + 1 = bitsValFrom y k := by
  rw [ROMDDAt.toRel_iff, eval_counterRelAt, decide_eq_true_iff]

/-- `counterInitAt n k` cofactors to `counterInitAt n (k + 1)` on bit `0` (`main.tex:826`). -/
theorem counterInitAt_cofactor_0 {n k : ℕ} (hk : k < n) :
    (counterInitAt n k).cofactor 0 = counterInitAt n (k + 1) := by
  apply ROMDDAt.eq_of_eval_eq
  intro x
  rw [ROMDDAt.eval_cofactor _ hk, eval_counterInitAt, eval_counterInitAt,
    bitsValFrom_update x hk 0]
  simp

/-- `counterInitAt n k` cofactors to `leaf false` on bit `1` (initial counter starts with `0`). -/
theorem counterInitAt_cofactor_1 {n k : ℕ} (hk : k < n) :
    (counterInitAt n k).cofactor 1 = ROMDDAt.leaf false := by
  apply ROMDDAt.eq_of_eval_eq
  intro x
  rw [ROMDDAt.eval_cofactor _ hk, eval_counterInitAt, ROMDDAt.eval_leaf,
    bitsValFrom_update x hk 1]
  have hpos : 0 < 2 ^ (n - (k + 1)) := Nat.two_pow_pos _
  have hne : (1 : Fin 2).val * 2 ^ (n - (k + 1)) + bitsValFrom x (k + 1) ≠ 0 := by
    simp only [Fin.val_one, one_mul]
    omega
  rw [decide_eq_false_iff_not]
  exact hne

/-- `R[00]` equals the `(n - k - 1)`-bit counter relation (`main.tex:787-792`). -/
theorem counterRelAt_relCofactor_00 {n k : ℕ} (hk : k < n) :
    (counterRelAt n k).relCofactor 0 0 = counterRelAt n (k + 1) := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ hk, eval_counterRelAt, eval_counterRelAt,
    bitsValFrom_update x hk 0, bitsValFrom_update y hk 0]
  simp only [Fin.val_zero, zero_mul, zero_add]

/-- `R[11]` equals the `(n - k - 1)`-bit counter relation (`main.tex:794-799`). -/
theorem counterRelAt_relCofactor_11 {n k : ℕ} (hk : k < n) :
    (counterRelAt n k).relCofactor 1 1 = counterRelAt n (k + 1) := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ hk, eval_counterRelAt, eval_counterRelAt,
    bitsValFrom_update x hk 1, bitsValFrom_update y hk 1]
  have hiff : (1 : Fin 2).val * 2 ^ (n - (k + 1)) + bitsValFrom x (k + 1) + 1 =
      (1 : Fin 2).val * 2 ^ (n - (k + 1)) + bitsValFrom y (k + 1) ↔
      bitsValFrom x (k + 1) + 1 = bitsValFrom y (k + 1) := by
    omega
  rw [decide_eq_decide]
  exact hiff

/-- **Structural BDD equality `R[00] = R[11]`** (`main.tex:810`): while `R_{|00}` and `R_{|11}`
represent transitions on different halves of the state space, their ROBDDs are identical. -/
theorem counterRelAt_relCofactor_00_eq_11 {n k : ℕ} (hk : k < n) :
    (counterRelAt n k).relCofactor 0 0 = (counterRelAt n k).relCofactor 1 1 := by
  rw [counterRelAt_relCofactor_00 hk, counterRelAt_relCofactor_11 hk]

/-- `R[01]` contains only the single carry transition `(1...1, 0...0)` (`main.tex:801-804`). -/
theorem counterRelAt_relCofactor_01 {n k : ℕ} (hk : k < n) (x y : Fin n → Fin 2) :
    ((counterRelAt n k).relCofactor 0 1).toRel x y ↔
      bitsValFrom x (k + 1) + 1 = 2 ^ (n - (k + 1)) ∧ bitsValFrom y (k + 1) = 0 := by
  rw [ROMDDAt.toRel_iff, ROMDDAt.eval_relCofactor _ hk, eval_counterRelAt, decide_eq_true_iff,
    bitsValFrom_update x hk 0, bitsValFrom_update y hk 1]
  have hx := bitsValFrom_lt x (k + 1)
  have hy := bitsValFrom_lt y (k + 1)
  simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_one, one_mul]
  omega

/-- `R[10] = ∅` (the empty BDD `leaf false`, `main.tex:806-808`). -/
theorem counterRelAt_relCofactor_10 {n k : ℕ} (hk : k < n) :
    (counterRelAt n k).relCofactor 1 0 = ROMDDAt.leaf false := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ hk, eval_counterRelAt, ROMDDAt.eval_leaf,
    bitsValFrom_update x hk 1, bitsValFrom_update y hk 0]
  have hy := bitsValFrom_lt y (k + 1)
  simp only [Fin.val_one, one_mul, Fin.val_zero, zero_mul, zero_add, decide_eq_false_iff_not]
  omega

/-- From `counterInitAt n k`, every state is reachable in `counterRelAt n k` (all `2^(n - k)`
suffix states are discovered). -/
theorem reachBddAt_counter_eq_true (n k : ℕ) :
    ROBDD.reachBddAt (counterInitAt n k) (counterRelAt n k) = ROMDDAt.leaf true := by
  apply ROMDDAt.eq_of_stateSet_eq
  rw [ROBDD.stateSet_reachBddAt, ROMDDAt.stateSet_leaf_true]
  ext y
  simp only [mem_reachableStates, Set.mem_univ, iff_true]
  suffices ∀ (v : ℕ), v < 2 ^ (n - k) →
      ∃ x ∈ (counterInitAt n k).stateSet,
        Relation.ReflTransGen (suffixRel k (counterRelAt n k).toRel) x
          (ofBitsValFrom y k v) by
    obtain ⟨x, hx, hrt⟩ := this (bitsValFrom y k) (bitsValFrom_lt y k)
    have hy_eq : ofBitsValFrom y k (bitsValFrom y k) = y := by
      have hbv := bitsValFrom_ofBitsValFrom y k (bitsValFrom y k) (bitsValFrom_lt y k)
      funext t
      by_cases ht : t.val < k
      · exact ofBitsValFrom_prefix y t ht
      · exact eq_on_suffix_of_bitsValFrom_eq (n - k) k rfl _ y hbv t (by omega)
    rw [hy_eq] at hrt
    exact ⟨x, hx, hrt⟩
  intro v
  induction v with
  | zero =>
    intro hv
    refine ⟨ofBitsValFrom y k 0, ?_, .refl⟩
    rw [ROMDDAt.mem_stateSet, eval_counterInitAt, bitsValFrom_ofBitsValFrom y k 0 hv]
    simp
  | succ v ih =>
    intro hv
    obtain ⟨x, hx, hrt⟩ := ih (by omega)
    refine ⟨x, hx, hrt.tail ?_⟩
    rw [suffixRel_iff]
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [ofBitsValFrom_prefix y t ht, ofBitsValFrom_prefix y t ht]
    · rw [toRel_counterRelAt, bitsValFrom_ofBitsValFrom y k v (by omega),
        bitsValFrom_ofBitsValFrom y k (v + 1) hv]

/-- **Ideal-case seed state & cache-hit equality** (`main.tex:818-827`):
After step 1 computes `S_0^{all} = 1`, step 2 (`Image(S_0^{all}, R[01])`) produces the exact seed
state `counterInitAt n (k + 1)`, which equals `S_0^{init}` so the second recursive call
`(S_1^{init}, R[11])` is an exact cache hit with `(S_0^{init}, R[00])`. -/
theorem counter_seed_eq_init {n k : ℕ} (hk : k < n) :
    ((counterInitAt n k).cofactor 1).union
      ((ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).image ((counterRelAt n k).relCofactor 0 1)) =
      (counterInitAt n k).cofactor 0 := by
  rw [counterInitAt_cofactor_1 hk, ROMDDAt.union_leaf_false_left, counterInitAt_cofactor_0 hk]
  apply ROMDDAt.eq_of_stateSet_eq
  rw [ROMDDAt.stateSet_image_at]
  ext y
  rw [mem_relImage_suffixRel, ROMDDAt.mem_stateSet, eval_counterInitAt, decide_eq_true_iff]
  constructor
  · rintro ⟨x, _, _, hxy⟩
    exact ((counterRelAt_relCofactor_01 hk x y).mp hxy).2
  · intro hy0
    have hpos : 0 < 2 ^ (n - (k + 1)) := Nat.two_pow_pos _
    let x := ofBitsValFrom y (k + 1) (2 ^ (n - (k + 1)) - 1)
    refine ⟨x, by simp, fun t ht => ofBitsValFrom_prefix y t ht, ?_⟩
    rw [counterRelAt_relCofactor_01 hk]
    have hbx : bitsValFrom x (k + 1) = 2 ^ (n - (k + 1)) - 1 :=
      bitsValFrom_ofBitsValFrom y (k + 1) (2 ^ (n - (k + 1)) - 1) (by omega)
    exact ⟨by omega, hy0⟩

/-- **Single-iteration loop convergence** (`main.tex:829`): on the `n`-bit counter, a single
iteration of `reachBddLoopStep` produces `(1, 1)` (all reachable states). -/
theorem counter_reachBddLoopStep_eq_all {n k : ℕ} (hk : k < n) :
    ROBDD.reachBddLoopStep ROBDD.reachBddAt (counterRelAt n k)
      (fun i => (counterInitAt n k).cofactor i) = fun _ => ROMDDAt.leaf true := by
  have hseed :
      ((counterInitAt n k).cofactor 1).union
        ((ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).image ((counterRelAt n k).relCofactor 0 1)) =
        counterInitAt n (k + 1) := by
    rw [counter_seed_eq_init hk, counterInitAt_cofactor_0 hk]
  have himg0 :
      (ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).image
        (ROMDDAt.leaf false : ROMDDAt 2 (2 * n) (2 * (k + 1))) = ROMDDAt.leaf false := by
    apply ROMDDAt.eq_of_stateSet_eq
    rw [ROMDDAt.stateSet_image_at]
    ext y
    simp only [ROMDDAt.stateSet_leaf_false, Set.mem_empty_iff_false, mem_relImage_suffixRel,
      ROMDDAt.toRel_leaf_false, and_false, exists_false]
  funext i
  fin_cases i
  · rw [Fin.zero_eta, ROBDD.reachBddLoopStep_zero]
    dsimp only
    rw [counterInitAt_cofactor_0 hk, counterRelAt_relCofactor_00 hk, reachBddAt_counter_eq_true,
      hseed, counterRelAt_relCofactor_11 hk, reachBddAt_counter_eq_true,
      counterRelAt_relCofactor_10 hk, himg0, ROMDDAt.union_leaf_false_right]
  · rw [Fin.mk_one, ROBDD.reachBddLoopStep_one]
    dsimp only
    rw [counterInitAt_cofactor_0 hk, counterRelAt_relCofactor_00 hk, reachBddAt_counter_eq_true,
      hseed, counterRelAt_relCofactor_11 hk, reachBddAt_counter_eq_true]

/-- **Exact loop iteration count on the ideal case = 1** (`main.tex:829`):
for every level `k < n`, `ReachBdd`'s `while` loop executes exactly `1` non-trivial iteration
and converges immediately on the next check. -/
theorem counter_reachBddLoopSteps_eq_one {n k : ℕ} (hk : k < n) :
    ROBDD.reachBddLoopSteps (counterRelAt n k) (fun i => (counterInitAt n k).cofactor i) = 1 := by
  apply ROBDD.reachBddLoopSteps_eq_one_of
  · intro hfixed
    have h1 := congrFun hfixed 1
    rw [counter_reachBddLoopStep_eq_all hk, counterInitAt_cofactor_1 hk] at h1
    have heval := congrArg (fun d : ROMDDAt 2 n (k + 1) => d.eval (fun _ => 0)) h1
    simp at heval
  · rw [counter_reachBddLoopStep_eq_all hk]
    have htrue0 : ROBDD.reachBddAt (ROMDDAt.leaf true) ((counterRelAt n k).relCofactor 0 0) =
        ROMDDAt.leaf true := by
      apply ROMDDAt.eq_of_stateSet_eq
      rw [ROBDD.stateSet_reachBddAt, ROMDDAt.stateSet_leaf_true, reachableStates_univ]
    have htrue1 : ROBDD.reachBddAt
        ((ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).union
          ((ROMDDAt.leaf true).image ((counterRelAt n k).relCofactor 0 1)))
        ((counterRelAt n k).relCofactor 1 1) = ROMDDAt.leaf true := by
      apply ROMDDAt.eq_of_stateSet_eq
      rw [ROBDD.stateSet_reachBddAt, ROMDDAt.stateSet_union, ROMDDAt.stateSet_leaf_true,
        Set.univ_union, reachableStates_univ]
    have hu : (ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).union
        ((ROMDDAt.leaf true).image ((counterRelAt n k).relCofactor 1 0)) = ROMDDAt.leaf true := by
      apply ROMDDAt.eq_of_stateSet_eq
      rw [ROMDDAt.stateSet_union, ROMDDAt.stateSet_leaf_true, Set.univ_union]
    funext i
    fin_cases i
    · rw [Fin.zero_eta, ROBDD.reachBddLoopStep_zero]
      dsimp only
      rw [htrue0, htrue1, hu]
    · rw [Fin.mk_one, ROBDD.reachBddLoopStep_one]
      dsimp only
      rw [htrue0, htrue1]

/-- Collects the finite set of distinct non-terminal `(S, R)` subproblems explored along the
counter's memoized `ReachBdd` call DAG (each level `k < n` generates two identical recursive calls
`(counterInitAt n (k + 1), counterRelAt n (k + 1))` merged by dynamic programming,
`main.tex:825-829`). -/
def counterMemoizedCalls (n : ℕ) : Finset (DecisionDiagram 2 × DecisionDiagram 2) :=
  (Finset.range n).image fun k => ((counterInitAt n k).toDiagram, (counterRelAt n k).toDiagram)

/-- **Memoized call bound `O(n)`** (`main.tex:829`): the cache table for `ReachBdd` on the
`n`-bit counter stores at most `n` distinct non-terminal `(S, R)` call pairs. -/
theorem counter_memoizedCalls_card_le (n : ℕ) :
    (counterMemoizedCalls n).card ≤ n :=
  le_trans Finset.card_image_le (by simp)

/-- **Memoized call-graph closure** (`main.tex:818-829`): starting from `(counterInit n,
counterRel n)`, at every level `k < n` both recursive `ReachBdd` subcalls in the single loop
iteration — `(S_0, R[00])` and `(S_1 ∪ Image(1, R[01]), R[11])` — are identical and equal to
`(counterInitAt n (k + 1), counterRelAt n (k + 1))`, which is either terminal (`k + 1 = n`) or
already in `counterMemoizedCalls n`. -/
theorem counter_memoizedCalls_closed {n k : ℕ} (hk : k < n) :
    let call1 :=
      (((counterInitAt n k).cofactor 0).toDiagram, ((counterRelAt n k).relCofactor 0 0).toDiagram)
    let seed1 :=
      ((counterInitAt n k).cofactor 1).union
        ((ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).image ((counterRelAt n k).relCofactor 0 1))
    let call2 := (seed1.toDiagram, ((counterRelAt n k).relCofactor 1 1).toDiagram)
    call1 = call2 ∧
      (k + 1 = n ∨ call1 ∈ counterMemoizedCalls n) := by
  have h1 :
      (((counterInitAt n k).cofactor 0).toDiagram, ((counterRelAt n k).relCofactor 0 0).toDiagram) =
        ((counterInitAt n (k + 1)).toDiagram, (counterRelAt n (k + 1)).toDiagram) := by
    rw [counterInitAt_cofactor_0 hk, counterRelAt_relCofactor_00 hk]
  have h2 :
      ((((counterInitAt n k).cofactor 1).union
        ((ROMDDAt.leaf true : ROMDDAt 2 n (k + 1)).image
          ((counterRelAt n k).relCofactor 0 1))).toDiagram,
        ((counterRelAt n k).relCofactor 1 1).toDiagram) =
        ((counterInitAt n (k + 1)).toDiagram, (counterRelAt n (k + 1)).toDiagram) := by
    rw [counter_seed_eq_init hk, counterInitAt_cofactor_0 hk, counterRelAt_relCofactor_11 hk]
  refine ⟨h1.trans h2.symm, ?_⟩
  by_cases hkn : k + 1 = n
  · exact Or.inl hkn
  · right
    rw [h1, counterMemoizedCalls, Finset.mem_image]
    exact ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩

/-- Helper: after `t` BFS iterations on `counterRel n`, the discovered states are precisely
`{x | bitsVal x ≤ t}` (`main.tex:782`). -/
theorem counter_bfsStep_iterate_stateSet (n : ℕ) :
    ∀ t : ℕ, ((ROMDDAt.bfsStep (counterRel n))^[t] (counterInit n)).stateSet =
      {x : Fin n → Fin 2 | bitsVal x ≤ t}
  | 0 => by
    ext x
    simp only [Function.iterate_zero, id_eq, ROMDDAt.mem_stateSet, counterInit,
      eval_counterInitAt, decide_eq_true_iff, Set.mem_ofPred_eq, bitsVal, Nat.le_zero]
  | t + 1 => by
    rw [Function.iterate_succ_apply', ROMDDAt.bfsStep_eq, ROMDDAt.stateSet_union,
      ROMDDAt.stateSet_image, counter_bfsStep_iterate_stateSet n t]
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_relImage, counterRel, toRel_counterRelAt,
      bitsVal]
    constructor
    · rintro (h | ⟨x, hx, hstep⟩)
      · omega
      · omega
    · intro hy
      by_cases hle : bitsValFrom y 0 ≤ t
      · exact Or.inl hle
      · right
        have hval : bitsValFrom y 0 = t + 1 := by omega
        have hlt : t < 2 ^ (n - 0) := by
          have := bitsValFrom_lt y 0
          omega
        refine ⟨ofBitsValFrom y 0 t, ?_, ?_⟩
        · rw [bitsValFrom_ofBitsValFrom y 0 t hlt]
        · rw [bitsValFrom_ofBitsValFrom y 0 t hlt, hval]

/-- **Exact BFS complexity on the ideal case = `2^n - 1`** (`main.tex:782`):
BFS discovers exactly one new state per iteration and takes `2^n - 1` iterations (exponentially
more than `ReachBdd`'s `O(n)` memoized calls). -/
theorem counter_reachBfsSteps_eq (n : ℕ) :
    ROMDDAt.reachBfsSteps (k := 0) (counterInit n) (counterRel n) = 2 ^ n - 1 := by
  apply ROMDDAt.reachBfsSteps_eq_of_first_fixed
  · intro j hj heq
    have hset := congrArg ROMDDAt.stateSet heq
    rw [← Function.iterate_succ_apply' (ROMDDAt.bfsStep (k := 0) (counterRel n)) j,
      counter_bfsStep_iterate_stateSet n (j + 1),
      counter_bfsStep_iterate_stateSet n j] at hset
    have hlt : j + 1 < 2 ^ (n - 0) := by
      rw [Nat.sub_zero]
      have := Nat.two_pow_pos n
      omega
    let x : Fin n → Fin 2 := ofBitsValFrom (fun _ => 0) 0 (j + 1)
    have hxmem : x ∈ {s : Fin n → Fin 2 | bitsVal s ≤ j + 1} := by
      simp only [Set.mem_ofPred_eq, bitsVal, x, bitsValFrom_ofBitsValFrom _ 0 (j + 1) hlt,
        le_refl]
    rw [hset] at hxmem
    simp only [Set.mem_ofPred_eq, bitsVal, x, bitsValFrom_ofBitsValFrom _ 0 (j + 1) hlt] at hxmem
    omega
  · apply ROMDDAt.eq_of_stateSet_eq
    rw [← Function.iterate_succ_apply' (ROMDDAt.bfsStep (k := 0) (counterRel n)) (2 ^ n - 1),
      counter_bfsStep_iterate_stateSet n (2 ^ n - 1 + 1),
      counter_bfsStep_iterate_stateSet n (2 ^ n - 1)]
    ext x
    have hx := bitsVal_lt x
    simp only [Set.mem_ofPred_eq]
    omega

/-! ### Section 3.2: Bad case (`R' := (x_0 ⊕ x_0') ∧ R`, `main.tex:833-854`) -/

/-- Shifts a relation `R : ROBDD (2 * n)` down by one variable pair so it acts on the lower
`n` variables `x_1, ..., x_n` at level `2`. -/
def shiftRel {n : ℕ} (R : ROBDD (2 * n)) : ROMDDAt 2 (2 * (n + 1)) (2 * (0 + 1)) :=
  ROMDDAt.ofFunAt
    (fun z =>
      let p := deinterleave z
      R.eval (interleave (Fin.tail p.1) (Fin.tail p.2)))
    (2 * (0 + 1))

/-- **Bad-case relation `R' := (x_0 ⊕ x_0') ∧ R`** (`main.tex:836-848`): every transition of `R`
is accompanied by flipping the top variable `x_0`. -/
def flipExtendRel {n : ℕ} (R : ROBDD (2 * n)) : ROMDDAt 2 (2 * (n + 1)) (2 * 0) :=
  ROMDDAt.ofFun fun z =>
    let p := deinterleave z
    (p.1 0 != p.2 0) && R.eval (interleave (Fin.tail p.1) (Fin.tail p.2))

/-- Evaluation of `shiftRel R` on interleaved `(x, y)`. -/
theorem eval_shiftRel {n : ℕ} (R : ROBDD (2 * n)) (x y : Fin (n + 1) → Fin 2) :
    (shiftRel R).eval (interleave x y) = R.eval (interleave (Fin.tail x) (Fin.tail y)) := by
  have h := ROMDDAt.eval_ofFunAt (2 * (0 + 1))
    (fun z : Fin (2 * (n + 1)) → Fin 2 =>
      let p := deinterleave z
      R.eval (interleave (Fin.tail p.1) (Fin.tail p.2)))
    (fun z₁ z₂ hz => by
      have h1 : Fin.tail (deinterleave z₁).1 = Fin.tail (deinterleave z₂).1 := by
        funext t
        rw [Fin.tail, Fin.tail, deinterleave_fst, deinterleave_fst]
        exact hz ⟨2 * t.succ.val, by omega⟩ (by
          dsimp only
          have : t.succ.val = t.val + 1 := rfl
          omega)
      have h2 : Fin.tail (deinterleave z₁).2 = Fin.tail (deinterleave z₂).2 := by
        funext t
        rw [Fin.tail, Fin.tail, deinterleave_snd, deinterleave_snd]
        exact hz ⟨2 * t.succ.val + 1, by omega⟩ (by
          dsimp only
          have : t.succ.val = t.val + 1 := rfl
          omega)
      simp only [h1, h2])
    (interleave x y)
  simpa only [shiftRel, deinterleave_interleave] using h

/-- Evaluation of `flipExtendRel R` on interleaved `(x, y)`. -/
theorem eval_flipExtendRel {n : ℕ} (R : ROBDD (2 * n)) (x y : Fin (n + 1) → Fin 2) :
    (flipExtendRel R).eval (interleave x y) =
      ((x 0 != y 0) && R.eval (interleave (Fin.tail x) (Fin.tail y))) := by
  simp only [flipExtendRel, ROMDDAt.eval_ofFun, deinterleave_interleave]

/-- `toRel` characterization of `flipExtendRel R`. -/
theorem toRel_flipExtendRel {n : ℕ} (R : ROBDD (2 * n)) (x y : Fin (n + 1) → Fin 2) :
    (flipExtendRel R).toRel x y ↔ x 0 ≠ y 0 ∧ R.toRel (Fin.tail x) (Fin.tail y) := by
  rw [ROMDDAt.toRel_iff, eval_flipExtendRel, Bool.and_eq_true, bne_iff_ne, ROMDDAt.toRel_iff]

/-- Helper: updating coordinate `0` does not change `Fin.tail`. -/
private theorem tail_update_zero {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) (a : α) :
    Fin.tail (Function.update x ⟨0, Nat.zero_lt_succ n⟩ a) = Fin.tail x := by
  funext t
  have hne : t.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ := Fin.succ_ne_zero t
  simp only [Fin.tail, Function.update_of_ne hne]

/-- Bad-case block decomposition (`main.tex:843-848`): `R'[00] = 0`. -/
theorem flipExtendRel_relCofactor_00 {n : ℕ} (R : ROBDD (2 * n)) :
    (flipExtendRel R).relCofactor 0 0 = ROMDDAt.leaf false := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n), eval_flipExtendRel, ROMDDAt.eval_leaf]
  simp

/-- Bad-case block decomposition (`main.tex:843-848`): `R'[11] = 0`. -/
theorem flipExtendRel_relCofactor_11 {n : ℕ} (R : ROBDD (2 * n)) :
    (flipExtendRel R).relCofactor 1 1 = ROMDDAt.leaf false := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n), eval_flipExtendRel, ROMDDAt.eval_leaf]
  simp

/-- Bad-case block decomposition (`main.tex:843-848`): `R'[01] = shiftRel R`. -/
theorem flipExtendRel_relCofactor_01 {n : ℕ} (R : ROBDD (2 * n)) :
    (flipExtendRel R).relCofactor 0 1 = shiftRel R := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n), eval_flipExtendRel, eval_shiftRel]
  have h0 : (Function.update x ⟨0, Nat.zero_lt_succ n⟩ 0) 0 = 0 := Function.update_self 0 0 x
  have h1 : (Function.update y ⟨0, Nat.zero_lt_succ n⟩ 1) 0 = 1 := Function.update_self 0 1 y
  rw [h0, h1, tail_update_zero, tail_update_zero]
  simp

/-- Bad-case block decomposition (`main.tex:843-848`): `R'[10] = shiftRel R`. -/
theorem flipExtendRel_relCofactor_10 {n : ℕ} (R : ROBDD (2 * n)) :
    (flipExtendRel R).relCofactor 1 0 = shiftRel R := by
  apply ROMDDAt.eq_of_eval_eq
  intro z
  rw [← interleave_deinterleave z]
  set x := (deinterleave z).1
  set y := (deinterleave z).2
  rw [ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n), eval_flipExtendRel, eval_shiftRel]
  have h1 : (Function.update x ⟨0, Nat.zero_lt_succ n⟩ 1) 0 = 1 := Function.update_self 0 1 x
  have h0 : (Function.update y ⟨0, Nat.zero_lt_succ n⟩ 0) 0 = 0 := Function.update_self 0 0 y
  rw [h1, h0, tail_update_zero, tail_update_zero]
  simp

/-- Helper: `reachBddParAt` on `R = leaf false` is the identity (adds zero states). -/
theorem reachBddParAt_leaf_false {n k : ℕ} (S : ROMDDAt 2 n k) :
    ROBDD.reachBddParAt S (ROMDDAt.leaf false) = S := by
  apply ROMDDAt.eq_of_stateSet_eq
  rw [ROBDD.stateSet_reachBddParAt,
    suffixRel_congr (fun x y => ROMDDAt.toRel_leaf_false x y), suffixRel_bot, reachableStates_bot]

/-- Helper: `reachBddAt` on `R = leaf false` is the identity (adds zero states). -/
theorem reachBddAt_leaf_false {n k : ℕ} (S : ROMDDAt 2 n k) :
    ROBDD.reachBddAt S (ROMDDAt.leaf false) = S := by
  apply ROMDDAt.eq_of_stateSet_eq
  rw [ROBDD.stateSet_reachBddAt,
    suffixRel_congr (fun x y => ROMDDAt.toRel_leaf_false x y), suffixRel_bot, reachableStates_bot]

/-- **Bad-case reduction to BFS (step-for-step identity for `ReachBddPar`)** (`main.tex:850-852`):
on `R' = (x_0 ⊕ x_0') ∧ R`, one loop iteration of `ReachBddPar` produces the exact same ROBDD as
one iteration of BFS (`Union(S, Image(S, R'))`). -/
theorem flipExtendRel_reachBddParLoopStep_eq_bfsStep {n : ℕ} (R : ROBDD (2 * n))
    (S : ROBDD (n + 1)) :
    ROMDDAt.makeNode (Nat.zero_lt_succ n)
      (ROBDD.reachBddParLoopStep ROBDD.reachBddParAt (flipExtendRel R) (fun i => S.cofactor i)) =
      ROMDDAt.bfsStep (flipExtendRel R) S := by
  apply ROMDDAt.eq_of_stateSet_eq
  rw [ROMDDAt.bfsStep_eq, ROMDDAt.stateSet_union, ROMDDAt.stateSet_image]
  ext y
  rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_makeNode (Nat.zero_lt_succ n)]
  rw [Set.mem_union, ROMDDAt.mem_stateSet, mem_relImage]
  generalize hb : y ⟨0, Nat.zero_lt_succ n⟩ = b
  fin_cases b
  · have hb0 : y ⟨0, Nat.zero_lt_succ n⟩ = 0 := hb
    have hy0 : Function.update y ⟨0, Nat.zero_lt_succ n⟩ 0 = y := by
      rw [← hb0, Function.update_eq_self]
    rw [Fin.zero_eta, ROBDD.reachBddParLoopStep_zero, flipExtendRel_relCofactor_00,
      flipExtendRel_relCofactor_11, reachBddParAt_leaf_false, reachBddParAt_leaf_false,
      ROMDDAt.eval_union, Bool.or_eq_true]
    rw [ROMDDAt.eval_cofactor S (Nat.zero_lt_succ n) 0 y, hy0,
      ← ROMDDAt.mem_stateSet, ← ROMDDAt.mem_stateSet,
      ROMDDAt.stateSet_image_at, mem_relImage_suffixRel]
    constructor
    · rintro (hS | ⟨x', hx'1, hx'eq, hx'R⟩)
      · exact Or.inl hS
      · right
        refine ⟨Function.update x' 0 1, ?_, ?_⟩
        · rw [ROMDDAt.mem_stateSet]
          rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_cofactor S (Nat.zero_lt_succ n) 1 x'] at hx'1
          exact hx'1
        · rw [ROMDDAt.toRel_iff]
          rw [ROMDDAt.toRel_iff, ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n) 1 0 x' y] at hx'R
          have hy0 : Function.update y ⟨0, Nat.zero_lt_succ n⟩ 0 = y := by
            rw [← hb0, Function.update_eq_self]
          rwa [hy0] at hx'R
    · rintro (hS | ⟨x, hxS, hxR⟩)
      · exact Or.inl hS
      · right
        have hx0 : x 0 = 1 := by
          have hne := (toRel_flipExtendRel R x y).mp hxR |>.1
          have hy0 : y 0 = 0 := hb0
          have hx_lt := (x 0).isLt
          have hne' : (x 0).val ≠ 0 := by
            intro hv
            apply hne
            rw [hy0]
            exact Fin.ext hv
          exact Fin.ext (by omega)
        let x' := Function.update x ⟨0, Nat.zero_lt_succ n⟩ 0
        refine ⟨x', ?_, fun t ht => ?_, ?_⟩
        · rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_cofactor S (Nat.zero_lt_succ n) 1 x']
          simp only [x', Function.update_idem]
          have hx0' : x ⟨0, Nat.zero_lt_succ n⟩ = 1 := hx0
          rw [← hx0', Function.update_eq_self]
          exact (ROMDDAt.mem_stateSet S x).mp hxS
        · have ht0 : t = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by dsimp only; omega)
          subst ht0
          simp only [x', Function.update_self]
          exact hb0.symm
        · rw [ROMDDAt.toRel_iff, ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n) 1 0 x' y]
          have h1 : Function.update x' ⟨0, Nat.zero_lt_succ n⟩ 1 = x := by
            simp only [x', Function.update_idem]
            have hx0' : x ⟨0, Nat.zero_lt_succ n⟩ = 1 := hx0
            rw [← hx0', Function.update_eq_self]
          rw [h1, hy0]
          exact (ROMDDAt.toRel_iff _ x y).mp hxR
  · have hb1 : y ⟨0, Nat.zero_lt_succ n⟩ = 1 := hb
    have hy1 : Function.update y ⟨0, Nat.zero_lt_succ n⟩ 1 = y := by
      rw [← hb1, Function.update_eq_self]
    rw [Fin.mk_one, ROBDD.reachBddParLoopStep_one, flipExtendRel_relCofactor_00,
      flipExtendRel_relCofactor_11, reachBddParAt_leaf_false, reachBddParAt_leaf_false,
      ROMDDAt.eval_union, Bool.or_eq_true]
    rw [ROMDDAt.eval_cofactor S (Nat.zero_lt_succ n) 1 y, hy1,
      ← ROMDDAt.mem_stateSet, ← ROMDDAt.mem_stateSet,
      ROMDDAt.stateSet_image_at, mem_relImage_suffixRel]
    constructor
    · rintro (hS | ⟨x', hx'0, hx'eq, hx'R⟩)
      · exact Or.inl hS
      · right
        refine ⟨Function.update x' 0 0, ?_, ?_⟩
        · rw [ROMDDAt.mem_stateSet]
          rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_cofactor S (Nat.zero_lt_succ n) 0 x'] at hx'0
          exact hx'0
        · rw [ROMDDAt.toRel_iff]
          rw [ROMDDAt.toRel_iff, ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n) 0 1 x' y] at hx'R
          have hy1 : Function.update y ⟨0, Nat.zero_lt_succ n⟩ 1 = y := by
            rw [← hb1, Function.update_eq_self]
          rwa [hy1] at hx'R
    · rintro (hS | ⟨x, hxS, hxR⟩)
      · exact Or.inl hS
      · right
        have hx0 : x 0 = 0 := by
          have hne := (toRel_flipExtendRel R x y).mp hxR |>.1
          have hy1 : y 0 = 1 := hb1
          have hx_lt := (x 0).isLt
          have hne' : (x 0).val ≠ 1 := by
            intro hv
            apply hne
            rw [hy1]
            exact Fin.ext hv
          exact Fin.ext (by omega)
        let x' := Function.update x ⟨0, Nat.zero_lt_succ n⟩ 1
        refine ⟨x', ?_, fun t ht => ?_, ?_⟩
        · rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_cofactor S (Nat.zero_lt_succ n) 0 x']
          simp only [x', Function.update_idem]
          have hx0' : x ⟨0, Nat.zero_lt_succ n⟩ = 0 := hx0
          rw [← hx0', Function.update_eq_self]
          exact (ROMDDAt.mem_stateSet S x).mp hxS
        · have ht0 : t = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by dsimp only; omega)
          subst ht0
          simp only [x', Function.update_self]
          exact hb1.symm
        · rw [ROMDDAt.toRel_iff, ROMDDAt.eval_relCofactor _ (Nat.zero_lt_succ n) 0 1 x' y]
          have h1 : Function.update x' ⟨0, Nat.zero_lt_succ n⟩ 0 = x := by
            simp only [x', Function.update_idem]
            have hx0' : x ⟨0, Nat.zero_lt_succ n⟩ = 0 := hx0
            rw [← hx0', Function.update_eq_self]
          rw [h1, hy1]
          exact (ROMDDAt.toRel_iff _ x y).mp hxR

/-- **Bad-case iteration count equality for `ReachBddPar`** (`main.tex:850-852`):
`ReachBddPar` executes the exact same number of loop iterations as BFS on `flipExtendRel R`. -/
theorem flipExtendRel_reachBddParLoopSteps_eq_bfsSteps {n : ℕ} (R : ROBDD (2 * n))
    (S : ROBDD (n + 1)) :
    ROBDD.reachBddParLoopSteps (flipExtendRel R) (fun i => S.cofactor i) =
      ROMDDAt.reachBfsSteps S (flipExtendRel R) := by
  set stepP := ROBDD.reachBddParLoopStep ROBDD.reachBddParAt (flipExtendRel R)
  set stepB := ROMDDAt.bfsStep (flipExtendRel R)
  have hcomm : ∀ X : ROBDD (n + 1),
      stepP (fun i => X.cofactor i) = fun i => (stepB X).cofactor i := by
    intro X
    funext i
    simp only [stepP, stepB]
    rw [← flipExtendRel_reachBddParLoopStep_eq_bfsStep R X,
      ROMDDAt.cofactor_makeNode (Nat.zero_lt_succ n)]
  have hiter : ∀ t (X : ROBDD (n + 1)),
      stepP^[t] (fun i => X.cofactor i) = fun i => (stepB^[t] X).cofactor i := by
    intro t
    induction t with
    | zero => intro X; rfl
    | succ t ih =>
      intro X
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hcomm X, ih (stepB X)]
  have hfix_iff : ∀ X : ROBDD (n + 1),
      stepP (fun i => X.cofactor i) = (fun i => X.cofactor i) ↔ stepB X = X := by
    intro X
    rw [hcomm X]
    constructor
    · intro h
      have := congrArg (ROMDDAt.makeNode (Nat.zero_lt_succ n)) h
      simpa only [ROMDDAt.makeNode_cofactor (Nat.zero_lt_succ n)] using this
    · intro h; rw [h]
  set k := ROMDDAt.reachBfsSteps S (flipExtendRel R)
  apply ROBDD.reachBddParLoopSteps_eq_of_first_fixed k
  · intro j hj
    rw [hiter j S, ne_eq, hfix_iff]
    intro hfix
    have hk_le : k ≤ j := ROMDDAt.reachBfsSteps_le_of_fixed (flipExtendRel R) j S hfix
    omega
  · rw [hiter k S, hfix_iff]
    exact ROMDDAt.bfsStep_iterate_reachBfsSteps_fixed S (flipExtendRel R)

/-- On `flipExtendRel (counterRel n)` starting from `counterInit (n + 1)`, each iteration of
sequential `reachBddLoopStep` increases `bitsVal (Fin.tail x)` by at most `2`
(`main.tex:850-852`). -/
theorem flipExtendRel_counter_reachBddLoopStep_bound {n : ℕ} :
    ∀ (t : ℕ) (x : Fin (n + 1) → Fin 2),
      x ∈ (ROMDDAt.makeNode (Nat.zero_lt_succ n)
        ((ROBDD.reachBddLoopStep ROBDD.reachBddAt (flipExtendRel (counterRel n)))^[t]
          (fun i => (counterInit (n + 1)).cofactor i))).stateSet →
        bitsVal (Fin.tail x) ≤ 2 * t
  | 0, x, hx => by
    rw [Function.iterate_zero, id_eq, ROMDDAt.makeNode_cofactor (Nat.zero_lt_succ n),
      ROMDDAt.mem_stateSet, counterInit, eval_counterInitAt, decide_eq_true_iff] at hx
    rw [bitsVal_tail]
    rw [bitsValFrom_lt_unfold x (Nat.zero_lt_succ n)] at hx
    have h0 : bitsValFrom x 1 = 0 := (Nat.add_eq_zero_iff.mp hx).2
    omega
  | t + 1, x, hx => by
    rw [Function.iterate_succ_apply'] at hx
    set cs := (ROBDD.reachBddLoopStep ROBDD.reachBddAt (flipExtendRel (counterRel n)))^[t]
      (fun i => (counterInit (n + 1)).cofactor i)
    have hih : ∀ (b : Fin 2) (u : Fin (n + 1) → Fin 2),
        u ∈ (cs b).stateSet → bitsVal (Fin.tail u) ≤ 2 * t := by
      intro b u hu
      have hu' : Function.update u 0 b ∈ (ROMDDAt.makeNode (Nat.zero_lt_succ n) cs).stateSet := by
        rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_makeNode (Nat.zero_lt_succ n)]
        have hupd0 : Function.update u 0 b ⟨0, Nat.zero_lt_succ n⟩ = b := Function.update_self 0 b u
        rw [hupd0]
        rw [(cs b).eval_congr_of_level (y := u) fun s hs => by
          have hne : s ≠ 0 := fun h => by
            have := congrArg Fin.val h
            rw [Fin.val_zero] at this
            omega
          exact Function.update_of_ne hne b u]
        exact (ROMDDAt.mem_stateSet (cs b) u).mp hu
      have hbnd := flipExtendRel_counter_reachBddLoopStep_bound t (Function.update u 0 b) hu'
      exact (tail_update_zero u b) ▸ hbnd
    have himg_shift : ∀ (d : ROMDDAt 2 (n + 1) 1) (B : ℕ),
        (∀ u ∈ d.stateSet, bitsVal (Fin.tail u) ≤ B) →
        ∀ u ∈ (d.image (shiftRel (counterRel n))).stateSet, bitsVal (Fin.tail u) ≤ B + 1 := by
      intro d B hd u hu
      rw [ROMDDAt.stateSet_image_at, mem_relImage_suffixRel] at hu
      obtain ⟨w, hw, _, hwR⟩ := hu
      rw [ROMDDAt.toRel_iff, eval_shiftRel] at hwR
      have hrel : (counterRel n).toRel (Fin.tail w) (Fin.tail u) :=
        (ROMDDAt.toRel_iff _ _ _).mpr hwR
      rw [counterRel, toRel_counterRelAt] at hrel
      have hwb := hd w hw
      simp only [bitsVal] at hwb ⊢
      omega
    have hs1_bnd : ∀ u ∈ ((cs 1).union ((cs 0).image (shiftRel (counterRel n)))).stateSet,
        bitsVal (Fin.tail u) ≤ 2 * t + 1 := by
      intro u hu
      rw [ROMDDAt.stateSet_union, Set.mem_union] at hu
      rcases hu with h1 | himg
      · exact le_trans (hih 1 u h1) (by omega)
      · exact himg_shift (cs 0) (2 * t) (hih 0) u himg
    rw [ROMDDAt.mem_stateSet, ROMDDAt.eval_makeNode (Nat.zero_lt_succ n)] at hx
    generalize hb : x ⟨0, Nat.zero_lt_succ n⟩ = b
    rw [hb] at hx
    fin_cases b
    · rw [Fin.zero_eta, ROBDD.reachBddLoopStep_zero] at hx
      dsimp only at hx
      rw [flipExtendRel_relCofactor_00, flipExtendRel_relCofactor_11,
        flipExtendRel_relCofactor_01, flipExtendRel_relCofactor_10,
        reachBddAt_leaf_false, reachBddAt_leaf_false] at hx
      have hmem : x ∈ ((cs 0).union (((cs 1).union ((cs 0).image (shiftRel (counterRel n)))).image
          (shiftRel (counterRel n)))).stateSet := (ROMDDAt.mem_stateSet _ x).mpr hx
      rw [ROMDDAt.stateSet_union, Set.mem_union] at hmem
      rcases hmem with h0 | himg
      · exact le_trans (hih 0 x h0) (by omega)
      · exact himg_shift _ (2 * t + 1) hs1_bnd x himg
    · rw [Fin.mk_one, ROBDD.reachBddLoopStep_one] at hx
      dsimp only at hx
      rw [flipExtendRel_relCofactor_00, flipExtendRel_relCofactor_11,
        flipExtendRel_relCofactor_01, reachBddAt_leaf_false, reachBddAt_leaf_false] at hx
      have hmem : x ∈ ((cs 1).union ((cs 0).image (shiftRel (counterRel n)))).stateSet :=
        (ROMDDAt.mem_stateSet _ x).mpr hx
      exact le_trans (hs1_bnd x hmem) (by omega)

/-- **Bad-case exponential lower bound for sequential `ReachBdd`** (`main.tex:850-853`):
on `flipExtendRel (counterRel n)` starting from `counterInit (n + 1)`, sequential `ReachBdd`
requires at least `2^(n - 1)` top-level loop iterations (for `n ≥ 1`), reducing to BFS. -/
theorem flipExtendRel_counter_reachBddLoopSteps_ge {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤
      ROBDD.reachBddLoopSteps (flipExtendRel (counterRel n))
        (fun i => (counterInit (n + 1)).cofactor i) := by
  set cs₀ : Fin 2 → ROMDDAt 2 (n + 1) 1 := fun i => (counterInit (n + 1)).cofactor i
  set k := ROBDD.reachBddLoopSteps (flipExtendRel (counterRel n)) cs₀
  have hmax_reach :
      ∃ y : Fin (n + 1) → Fin 2,
        bitsVal (Fin.tail y) = 2 ^ n - 1 ∧
        y ∈ (ROBDD.reachBdd (counterInit (n + 1)) (flipExtendRel (counterRel n))).stateSet := by
    rw [ROBDD.reachBdd_correct]
    suffices ∀ v < 2 ^ n,
        ∃ y : Fin (n + 1) → Fin 2,
          bitsVal (Fin.tail y) = v ∧
          y ∈ reachableStates (counterInit (n + 1)).stateSet (flipExtendRel (counterRel n)).toRel by
      exact this (2 ^ n - 1) (by
        have := Nat.two_pow_pos n
        omega)
    intro v
    induction v with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_, subset_reachableStates _ _ ?_⟩
      · have h0 : bitsValFrom (fun _ : Fin n => (0 : Fin 2)) 0 = 0 := by
          have := bitsValFrom_ofBitsValFrom (n := n) (fun _ => 0) 0 0 (Nat.two_pow_pos _)
          have heq : ofBitsValFrom (n := n) (fun _ => 0) 0 0 = fun _ => 0 := by
            funext t
            simp [ofBitsValFrom]
          rwa [heq] at this
        exact h0
      · rw [ROMDDAt.mem_stateSet, counterInit, eval_counterInitAt, decide_eq_true_iff]
        have := bitsValFrom_ofBitsValFrom (n := n + 1) (fun _ => 0) 0 0 (Nat.two_pow_pos _)
        have heq : ofBitsValFrom (n := n + 1) (fun _ => 0) 0 0 = fun _ => 0 := by
          funext t
          simp [ofBitsValFrom]
        rwa [heq] at this
    | succ v ih =>
      intro hv
      obtain ⟨y, hyval, hyreach⟩ := ih (by omega)
      let tailNext : Fin n → Fin 2 := ofBitsValFrom (fun _ => 0) 0 (v + 1)
      let y' : Fin (n + 1) → Fin 2 := Fin.cons (if y 0 = 0 then 1 else 0) tailNext
      have htail' : Fin.tail y' = tailNext := Fin.tail_cons _ _
      have hval' : bitsVal (Fin.tail y') = v + 1 := by
        rw [htail', bitsVal]
        exact bitsValFrom_ofBitsValFrom (fun _ => 0) 0 (v + 1)
          (by simpa only [Nat.sub_zero] using hv)
      refine ⟨y', hval', ?_⟩
      apply relImage_reachableStates_subset _ _
      rw [mem_relImage]
      refine ⟨y, hyreach, ?_⟩
      rw [toRel_flipExtendRel]
      refine ⟨?_, ?_⟩
      · simp only [y', Fin.cons_zero]
        by_cases h0 : y 0 = 0
        · rw [h0]; simp
        · simp only [h0, ↓reduceIte]
          exact h0
      · rw [counterRel, toRel_counterRelAt]
        change bitsVal (Fin.tail y) + 1 = bitsVal (Fin.tail y')
        rw [hyval, hval']
  obtain ⟨y, hyval, hyreach⟩ := hmax_reach
  have hneS0 : counterInit (n + 1) ≠ ROMDDAt.leaf false := by
    intro h
    have hev := congrArg (fun d : ROBDD (n + 1) => d.eval (fun _ => 0)) h
    rw [counterInit, eval_counterInitAt, ROMDDAt.eval_leaf] at hev
    have h0 : bitsValFrom (fun _ : Fin (n + 1) => (0 : Fin 2)) 0 = 0 := by
      have := bitsValFrom_ofBitsValFrom (n := n + 1) (fun _ => 0) 0 0 (Nat.two_pow_pos _)
      have heq : ofBitsValFrom (n := n + 1) (fun _ => 0) 0 0 = fun _ => 0 := by
        funext t; simp [ofBitsValFrom]
      rwa [heq] at this
    rw [h0] at hev
    simp at hev
  have hneS1 : counterInit (n + 1) ≠ ROMDDAt.leaf true := by
    intro h
    have hev := congrArg (fun d : ROBDD (n + 1) => d.eval (fun _ => 1)) h
    rw [counterInit, eval_counterInitAt, ROMDDAt.eval_leaf] at hev
    rw [bitsValFrom_lt_unfold _ (Nat.zero_lt_succ n)] at hev
    have h0 : 2 ^ n = 0 := by
      simpa using (Nat.add_eq_zero_iff.mp (of_decide_eq_true hev)).1
    exact (Nat.ne_of_gt (Nat.two_pow_pos n)) h0
  have hneR0 : flipExtendRel (counterRel n) ≠ ROMDDAt.leaf false := by
    intro h
    have hpow : 1 < 2 ^ n := by
      calc 1 = 2 ^ 0 := rfl
        _ < 2 ^ n := Nat.pow_lt_pow_right (by decide) hn
    let x : Fin (n + 1) → Fin 2 := Fin.cons 0 (ofBitsValFrom (fun _ => 0) 0 0)
    let z : Fin (n + 1) → Fin 2 := Fin.cons 1 (ofBitsValFrom (fun _ => 0) 0 1)
    have hev := congrArg (fun d : ROBDD (2 * (n + 1)) => d.eval (interleave x z)) h
    rw [eval_flipExtendRel, ROMDDAt.eval_leaf] at hev
    have ht1 : Fin.tail x = ofBitsValFrom (fun _ => 0) 0 0 := Fin.tail_cons _ _
    have ht2 : Fin.tail z = ofBitsValFrom (fun _ => 0) 0 1 := Fin.tail_cons _ _
    rw [ht1, ht2, counterRel, eval_counterRelAt,
      bitsValFrom_ofBitsValFrom _ 0 0 (Nat.two_pow_pos _),
      bitsValFrom_ofBitsValFrom _ 0 1 (by simpa only [Nat.sub_zero] using hpow)] at hev
    simp [x, z] at hev
  have hneR1 : flipExtendRel (counterRel n) ≠ ROMDDAt.leaf true := by
    intro h
    have hev := congrArg
      (fun d : ROBDD (2 * (n + 1)) => d.eval (interleave (fun _ => 0) (fun _ => 0))) h
    rw [eval_flipExtendRel, ROMDDAt.eval_leaf] at hev
    simp at hev
  rw [ROBDD.reachBdd_eq_reachBddAt, ROBDD.reachBddAt_eq_makeNode_iterate (Nat.zero_lt_succ n)
    _ _ hneS0 hneR0 hneS1 hneR1] at hyreach
  have hbnd := flipExtendRel_counter_reachBddLoopStep_bound k y hyreach
  rw [hyval] at hbnd
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ, mul_comm]
  omega

/-! ### Paper Examples (Figures 1 & 2) and Unconditional Non-Degenerate Witnesses -/

/-- **Figure 1 BDD example** (`main.tex:334-338, 489`):
`f(x_1, x_2, x_3) = (x_1 ∧ x_2 ∧ ¬x_3) ∨ (¬x_1 ∧ ¬x_2 ∧ ¬x_3) ∨ (¬x_1 ∧ x_2)`. -/
def fig1Bdd : ROBDD 3 :=
  ROMDDAt.ofFun fun x =>
    ((x 0 == 1) && (x 1 == 1) && (x 2 == 0)) ||
    ((x 0 == 0) && (x 1 == 0) && (x 2 == 0)) ||
    ((x 0 == 0) && (x 1 == 1))

/-- Figure 1 BDD represents the exact 4-element set `{000, 010, 011, 110}` (`main.tex:489`). -/
theorem fig1Bdd_card : fig1Bdd.stateFinset.card = 4 := by
  rw [fig1Bdd, ROMDDAt.stateFinset_ofFun]
  decide

/-- Figure 1 isomorphic subfunctions (`main.tex:381-383`): `f_{|00} = f_{|11}`. -/
theorem fig1Bdd_isomorphic_subfunctions :
    (fig1Bdd.cofactor 0).cofactor 0 = (fig1Bdd.cofactor 1).cofactor 1 := by
  apply ROMDDAt.eq_of_eval_eq
  intro x
  rw [ROMDDAt.eval_cofactor _ (by decide), ROMDDAt.eval_cofactor _ (by decide),
    ROMDDAt.eval_cofactor _ (by decide), ROMDDAt.eval_cofactor _ (by decide)]
  simp only [fig1Bdd, ROMDDAt.eval_ofFun]
  have h00 : Function.update (Function.update x ⟨1, by decide⟩ 0) ⟨0, by decide⟩ 0 0 = 0 := by
    simp
  have h01 : Function.update (Function.update x ⟨1, by decide⟩ 0) ⟨0, by decide⟩ 0 1 = 0 := by
    simp [Function.update]
  have h02 : Function.update (Function.update x ⟨1, by decide⟩ 0) ⟨0, by decide⟩ 0 2 = x 2 := by
    simp [Function.update]
  have h10 : Function.update (Function.update x ⟨1, by decide⟩ 1) ⟨0, by decide⟩ 1 0 = 1 := by
    simp
  have h11 : Function.update (Function.update x ⟨1, by decide⟩ 1) ⟨0, by decide⟩ 1 1 = 1 := by
    simp [Function.update]
  have h12 : Function.update (Function.update x ⟨1, by decide⟩ 1) ⟨0, by decide⟩ 1 2 = x 2 := by
    simp [Function.update]
  rw [h00, h01, h02, h10, h11, h12]
  generalize x 2 = b
  fin_cases b <;> decide

/-- Figure 1 redundant node reduction (`main.tex:386-388`): `f_{|01} = 1`. -/
theorem fig1Bdd_redundant_subfunction :
    (fig1Bdd.cofactor 0).cofactor 1 = ROMDDAt.leaf true := by
  apply ROMDDAt.eq_of_eval_eq
  intro x
  rw [ROMDDAt.eval_cofactor _ (by decide), ROMDDAt.eval_cofactor _ (by decide),
    ROMDDAt.eval_leaf]
  simp only [fig1Bdd, ROMDDAt.eval_ofFun]
  have h0 : Function.update (Function.update x ⟨1, by decide⟩ 1) ⟨0, by decide⟩ 0 0 = 0 := by
    simp
  have h1 : Function.update (Function.update x ⟨1, by decide⟩ 1) ⟨0, by decide⟩ 0 1 = 1 := by
    simp [Function.update]
  rw [h0, h1]
  simp

/-- **Figure 2 MDD example** (`main.tex:459-469`):
2-variable MDD over domain `Fin 8` encoding the 10-element set
`{⟨0,0⟩, ⟨0,1⟩, ⟨0,2⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨7,0⟩, ⟨7,2⟩}`. -/
def fig2Mdd : QuasiMDD 8 2 :=
  QuasiMDDAt.ofFun fun x =>
    ((x 0 == 0 || x 0 == 2) && (x 1 == 0 || x 1 == 1 || x 1 == 2)) ||
    ((x 0 == 5) && (x 1 == 1 || x 1 == 2)) ||
    ((x 0 == 7) && (x 1 == 0 || x 1 == 2))

/-- Figure 2 MDD encodes exactly 10 tuples (`main.tex:459-469`). -/
theorem fig2Mdd_card : fig2Mdd.stateFinset.card = 10 := by
  rw [fig2Mdd, QuasiMDDAt.stateFinset_ofFun]
  decide

/-- Figure 2 isomorphic subgraph sharing (`main.tex:486`): `f_{|0} = f_{|2}`. -/
theorem fig2Mdd_shared_subfunction :
    fig2Mdd.cofactor 0 = fig2Mdd.cofactor 2 := by
  apply QuasiMDDAt.eq_of_eval_eq
  intro x
  rw [QuasiMDDAt.eval_cofactor _ (by decide), QuasiMDDAt.eval_cofactor _ (by decide)]
  simp only [fig2Mdd, QuasiMDDAt.eval_ofFun]
  have h00 : Function.update x ⟨0, by decide⟩ 0 0 = 0 := by simp
  have h01 : Function.update x ⟨0, by decide⟩ 0 1 = x 1 := by simp [Function.update]
  have h20 : Function.update x ⟨0, by decide⟩ 2 0 = 2 := by simp
  have h21 : Function.update x ⟨0, by decide⟩ 2 1 = x 1 := by simp [Function.update]
  rw [h00, h01, h20, h21]
  generalize x 1 = b
  fin_cases b <;> decide

/-- **Unconditional non-degenerate witness for Theorem 1 (`QuasiMDDAt.reachMdd_correct`)**:
on a non-trivial 2-variable ternary MDD (`m = 3, n = 2`) with both intra-slice and inter-slice
transitions `⟨0,0⟩ → ⟨0,1⟩ → ⟨1,2⟩ → ⟨2,0⟩`, `reachMdd S R` strictly expands `S` (from 1 state
to 4 reachable states, strictly smaller than all 9 states) and matches `reachableStates`. -/
theorem reachMdd_nondegenerate_witness :
    ∃ (S : QuasiMDD 3 2) (R : QuasiMDD 3 (2 * 2)),
      S.stateFinset.card = 1 ∧
      (QuasiMDDAt.reachMdd S R).stateFinset.card = 4 ∧
      (QuasiMDDAt.reachMdd S R).stateSet = reachableStates S.stateSet R.toRel := by
  let fS : (Fin 2 → Fin 3) → Bool := fun x => (x 0 == 0) && (x 1 == 0)
  let fR : (Fin (2 * 2) → Fin 3) → Bool := fun z =>
    let p := deinterleave z
    ((p.1 0 == 0) && (p.1 1 == 0) && (p.2 0 == 0) && (p.2 1 == 1)) ||
    ((p.1 0 == 0) && (p.1 1 == 1) && (p.2 0 == 1) && (p.2 1 == 2)) ||
    ((p.1 0 == 1) && (p.1 1 == 2) && (p.2 0 == 2) && (p.2 1 == 0))
  let S : QuasiMDD 3 2 := QuasiMDDAt.ofFun fS
  let R : QuasiMDD 3 (2 * 2) := QuasiMDDAt.ofFun fR
  refine ⟨S, R, ?_, ?_, QuasiMDDAt.reachMdd_correct S R⟩
  · rw [QuasiMDDAt.stateFinset_ofFun]
    decide
  · let fTarget : (Fin 2 → Fin 3) → Bool := fun x =>
      ((x 0 == 0) && (x 1 == 0)) || ((x 0 == 0) && (x 1 == 1)) ||
      ((x 0 == 1) && (x 1 == 2)) || ((x 0 == 2) && (x 1 == 0))
    have hR_iff : ∀ x y : Fin 2 → Fin 3, R.toRel x y ↔
        (x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 1) ∨
        (x 0 = 0 ∧ x 1 = 1 ∧ y 0 = 1 ∧ y 1 = 2) ∨
        (x 0 = 1 ∧ x 1 = 2 ∧ y 0 = 2 ∧ y 1 = 0) := by
      intro x y
      rw [QuasiMDDAt.toRel_iff]
      simp only [R, QuasiMDDAt.eval_ofFun, fR, deinterleave_interleave, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, and_assoc]
      tauto
    have hTarget : (QuasiMDDAt.reachMdd S R).stateFinset =
        Finset.univ.filter (fun x => fTarget x = true) := by
      ext y
      rw [QuasiMDDAt.mem_stateFinset, ← QuasiMDDAt.mem_stateSet, QuasiMDDAt.reachMdd_correct,
        mem_reachableStates]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hS_iff : ∀ x : Fin 2 → Fin 3, x ∈ S.stateSet ↔ x 0 = 0 ∧ x 1 = 0 := by
        intro x
        simp only [S, QuasiMDDAt.mem_stateSet, QuasiMDDAt.eval_ofFun, fS, Bool.and_eq_true,
          beq_iff_eq]
      let s0 : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 0
      let s1 : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 1
      let s2 : Fin 2 → Fin 3 := fun i => if i = 0 then 1 else 2
      let s3 : Fin 2 → Fin 3 := fun i => if i = 0 then 2 else 0
      constructor
      · rintro ⟨x, hx, hrt⟩
        have hx0 : fTarget x = true := by
          obtain ⟨hx0, hx1⟩ := (hS_iff x).mp hx
          simp [fTarget, hx0, hx1]
        induction hrt with
        | refl => exact hx0
        | tail _ hstep _ =>
          rcases (hR_iff _ _).mp hstep with
            ⟨_, _, hy0, hy1⟩ | ⟨_, _, hy0, hy1⟩ | ⟨_, _, hy0, hy1⟩ <;>
            simp [fTarget, hy0, hy1]
      · intro hy
        have h01 : R.toRel s0 s1 := (hR_iff s0 s1).mpr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        have h12 : R.toRel s1 s2 := (hR_iff s1 s2).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        have h23 : R.toRel s2 s3 := (hR_iff s2 s3).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
        have hs0S : s0 ∈ S.stateSet := (hS_iff s0).mpr ⟨rfl, rfl⟩
        simp only [fTarget, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hy
        rcases hy with (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩)
        · have hy_eq : y = s0 := by funext i; fin_cases i <;> simp [s0, h0, h1]
          exact ⟨s0, hs0S, hy_eq ▸ .refl⟩
        · have hy_eq : y = s1 := by funext i; fin_cases i <;> simp [s1, h0, h1]
          exact ⟨s0, hs0S, hy_eq ▸ .single h01⟩
        · have hy_eq : y = s2 := by funext i; fin_cases i <;> simp [s2, h0, h1]
          exact ⟨s0, hs0S, hy_eq ▸ (Relation.ReflTransGen.single h01).tail h12⟩
        · have hy_eq : y = s3 := by funext i; fin_cases i <;> simp [s3, h0, h1]
          exact ⟨s0, hs0S, hy_eq ▸ ((Relation.ReflTransGen.single h01).tail h12).tail h23⟩
    rw [hTarget]
    decide

/-- **Unconditional non-degenerate witness for Corollary 1 (`ROBDD.reachBdd_correct`) and
Algorithm 2 (`ROBDD.reachBddPar_correct`)**: on the 3-bit counter (`n = 3`), both `reachBdd` and
`reachBddPar` expand `{000}` (1 state) to all 8 states `{000, ..., 111}`, matching `S.R*`. -/
theorem reachBdd_nondegenerate_witness :
    ∃ (S : ROBDD 3) (R : ROBDD (2 * 3)),
      S.stateFinset.card = 1 ∧
      (ROBDD.reachBdd S R).stateFinset.card = 8 ∧
      ROBDD.reachBddPar S R = ROBDD.reachBdd S R ∧
      (ROBDD.reachBdd S R).stateSet = reachableStates S.stateSet R.toRel := by
  refine ⟨counterInit 3, counterRel 3, ?_, ?_,
    ROBDD.reachBddPar_eq_reachBdd _ _, ROBDD.reachBdd_correct _ _⟩
  · have hinit : (counterInit 3).stateFinset = {fun _ => 0} := by
      ext x
      rw [ROMDDAt.mem_stateFinset, counterInit, eval_counterInitAt, decide_eq_true_iff,
        Finset.mem_singleton]
      constructor
      · intro hx
        funext t
        have h0 : bitsValFrom (fun _ : Fin 3 => (0 : Fin 2)) 0 = 0 := by
          have := bitsValFrom_ofBitsValFrom (n := 3) (fun _ => 0) 0 0 (Nat.two_pow_pos _)
          have heq : ofBitsValFrom (n := 3) (fun _ => 0) 0 0 = fun _ => 0 := by
            funext i; simp [ofBitsValFrom]
          rwa [heq] at this
        exact eq_on_suffix_of_bitsValFrom_eq 3 0 rfl x (fun _ => 0) (hx.trans h0.symm) t
          (Nat.zero_le _)
      · rintro rfl
        have := bitsValFrom_ofBitsValFrom (n := 3) (fun _ => 0) 0 0 (Nat.two_pow_pos _)
        have heq : ofBitsValFrom (n := 3) (fun _ => 0) 0 0 = fun _ => 0 := by
          funext i; simp [ofBitsValFrom]
        rwa [heq] at this
    rw [hinit, Finset.card_singleton]
  · rw [ROBDD.reachBdd_eq_reachBddAt, counterInit, counterRel, reachBddAt_counter_eq_true,
      ROMDDAt.stateFinset_leaf_true]
    decide

end Papers.arxiv_2212_03684

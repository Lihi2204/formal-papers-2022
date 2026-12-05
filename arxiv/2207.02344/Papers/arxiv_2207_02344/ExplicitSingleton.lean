module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a Hidden Edge: Explicit `⌈4 log₂ n⌉` Singleton-Edge Recovery

Formalization of Appendix B.1, Lemma 1 (`main.tex:765-783`) of Ron Kupfer and Noam Nisan,
*"Finding a Hidden Edge"* (`arXiv:2207.02344`): an explicit deterministic non-adaptive IS
algorithm finding the unique edge of any Singleton graph using at most `⌈4 log₂ n⌉` queries
(and `⌈4 log₂ n⌉ + 1` queries when also distinguishing the empty graph `m = 0`).

## Main results

* `lemma_explicit_singleton`: Appendix B.1, Lemma 1 (`main.tex:765-767`), deterministic
  non-adaptive IS algorithm for Singleton graphs using at most `⌈4 log₂ n⌉` queries.
* `lemma_explicit_singleton_with_empty`: augmented with `Q(V)` (`main.tex:782`, `main.tex:820`),
  using at most `⌈4 log₂ n⌉ + 1` queries to handle both `m = 0` and `m = 1`.
-/

public section

namespace Papers.arxiv_2207_02344

/-- Helper: given a query family `F` separating all distinct unordered pairs of vertices in `V`,
build a deterministic non-adaptive IS algorithm solving `FindsEdge` on all Singleton graphs. -/
private noncomputable def singletonAlgOfSeparating {V : Type*} [Fintype V] {q : ℕ}
    (F : Fin q → Finset V) : DetNonAdaptiveAlg V (Option (Sym2 V)) where
  numQueries := q
  queries := F
  decode ans := by
    classical
    if h : ∃ e : Sym2 V, ¬ e.IsDiag ∧ ∀ i : Fin q, ans i = decide (∀ w ∈ e, w ∈ F i) then
      exact some h.choose
    else exact none

private lemma singletonAlgOfSeparating_correct {V : Type*} [Fintype V] {q : ℕ}
    (F : Fin q → Finset V)
    (hsep : ∀ u₁ v₁ u₂ v₂ : V, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (∀ i : Fin q, (u₁ ∈ F i ∧ v₁ ∈ F i) ↔ (u₂ ∈ F i ∧ v₂ ∈ F i)) →
      s(u₁, v₁) = s(u₂, v₂))
    {G : SimpleGraph V} (hG : IsSingletonGraph G) :
    FindsEdge G ((singletonAlgOfSeparating F).eval G) := by
  classical
  rcases hG with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v :=
      G.ne_of_adj (by change s(u, v) ∈ G.edgeSet; rw [he]; exact Set.mem_singleton _)
    have hans : ∀ i : Fin q, isQuery G (F i) = decide (∀ w ∈ s(u, v), w ∈ F i) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [isQuery_eq_true_iff_exists_edge, decide_eq_true_eq]
      simp [he]
    have hex : ∃ e' : Sym2 V, ¬ e'.IsDiag ∧
        ∀ i : Fin q, isQuery G (F i) = decide (∀ w ∈ e', w ∈ F i) :=
      ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv, hans⟩
    have heval : (singletonAlgOfSeparating F).eval G = some hex.choose := by
      unfold singletonAlgOfSeparating
      rw [DetNonAdaptiveAlg.eval_mk]
      simp [hex]
    rw [heval, findsEdge_some_iff, he, Set.mem_singleton_iff]
    have hspec := hex.choose_spec
    generalize hex.choose = e' at hspec ⊢
    rcases hspec with ⟨he'_nd, he'_ans⟩
    induction e' using Sym2.ind with
    | _ u' v' =>
      have huv' : u' ≠ v' := by simpa [Sym2.mk_isDiag_iff] using he'_nd
      refine hsep u' v' u v huv' huv fun i => ?_
      have h1 : decide (∀ w ∈ s(u', v'), w ∈ F i) = decide (∀ w ∈ s(u, v), w ∈ F i) :=
        (he'_ans i).symm.trans (hans i)
      have h2 : (∀ w ∈ s(u', v'), w ∈ F i) ↔ (∀ w ∈ s(u, v), w ∈ F i) :=
        decide_eq_decide.mp h1
      simpa [Sym2.mem_iff] using h2

/-- Mixed-radix `(2^a * 3^b)` expansion identity for any natural `x < 2^a * 3^b`. -/
private lemma mixedRadix_repr (a b x : ℕ) (hx : x < 2 ^ a * 3 ^ b) :
    x = (∑ i : Fin a, ((x / 2 ^ i.1) % 2) * 2 ^ i.1) +
      2 ^ a * (∑ j : Fin b, ((x / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) := by
  have hbase : ∀ (r k y : ℕ), 0 < r → y < r ^ k →
      y = ∑ i : Fin k, ((y / r ^ i.1) % r) * r ^ i.1 := by
    intro r k
    induction k with
    | zero =>
      intro y _ hy
      simp at hy ⊢; omega
    | succ k ih =>
      intro y hr hy
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
      have hydiv : y / r < r ^ k := by
        rw [Nat.div_lt_iff_lt_mul hr]
        rwa [← pow_succ]
      have hrec := ih (y / r) hr hydiv
      have hsum : (∑ i : Fin k, ((y / r ^ (i.1 + 1)) % r) * r ^ (i.1 + 1)) =
          r * (∑ i : Fin k, (((y / r) / r ^ i.1) % r) * r ^ i.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', Nat.div_div_eq_div_mul]
        ring
      rw [hsum, ← hrec, add_comm]
      exact (Nat.div_add_mod y r).symm
  have h1 : x % 2 ^ a = ∑ i : Fin a, ((x / 2 ^ i.1) % 2) * 2 ^ i.1 := by
    have hmod := hbase 2 a (x % 2 ^ a) (by norm_num) (Nat.mod_lt x (by positivity))
    rw [hmod]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hsplit : 2 ^ a = 2 ^ i.1 * 2 ^ (a - i.1) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.2)]
    have hpos : 0 < a - i.1 := Nat.sub_pos_of_lt i.2
    have h2dvd : 2 ∣ 2 ^ (a - i.1) := dvd_pow_self 2 (Nat.ne_of_gt hpos)
    rcases h2dvd with ⟨m, hm⟩
    have hpow2 : 2 ^ a = 2 * m * 2 ^ i.1 := by rw [hsplit, hm]; ring
    have hdiv : x / 2 ^ i.1 = (x % 2 ^ a) / 2 ^ i.1 + 2 * (m * (x / 2 ^ a)) := by
      have hq : x = x % 2 ^ a + (2 * (m * (x / 2 ^ a))) * 2 ^ i.1 := by
        have hdm := (Nat.div_add_mod x (2 ^ a)).symm
        calc x = 2 ^ a * (x / 2 ^ a) + x % 2 ^ a := hdm
          _ = (2 * m * 2 ^ i.1) * (x / 2 ^ a) + x % 2 ^ a := by rw [hpow2]
          _ = x % 2 ^ a + (2 * (m * (x / 2 ^ a))) * 2 ^ i.1 := by ring
      conv_lhs => rw [hq]
      rw [Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  have h2 : x / 2 ^ a = ∑ j : Fin b, ((x / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1 := by
    have hlt : x / 2 ^ a < 3 ^ b := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [mul_comm]
    have hrec := hbase 3 b (x / 2 ^ a) (by norm_num) hlt
    rw [hrec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.div_div_eq_div_mul]
  rw [← h1, ← h2, add_comm]
  exact (Nat.div_add_mod x (2 ^ a)).symm

/-- Mixed-radix `(2^a * 3^b)` query family of size `2*a + 3*b` recovering the exact integer sum
`f u + f v` for any two vertices `u, v` with `f u, f v < 2^a * 3^b`. -/
private def mixedRadixQueries {V : Type*} [Fintype V] (f : V → ℕ) (a b : ℕ) :
    Fin (2 * a + 3 * b) → Finset V := fun idx =>
  if idx.1 < 2 * a then
    let i := idx.1 / 2
    let bit := idx.1 % 2
    Finset.univ.filter fun v => (f v / 2 ^ i) % 2 = bit
  else
    let rem := idx.1 - 2 * a
    let j := rem / 3
    let c := rem % 3
    Finset.univ.filter fun v => (f v / (2 ^ a * 3 ^ j)) % 3 ≠ c

private lemma mixedRadix_sum_eq {V : Type*} [Fintype V] (f : V → ℕ) (a b : ℕ)
    (hf : ∀ v, f v < 2 ^ a * 3 ^ b) {u₁ v₁ u₂ v₂ : V}
    (h : ∀ idx : Fin (2 * a + 3 * b),
      (u₁ ∈ mixedRadixQueries f a b idx ∧ v₁ ∈ mixedRadixQueries f a b idx) ↔
      (u₂ ∈ mixedRadixQueries f a b idx ∧ v₂ ∈ mixedRadixQueries f a b idx)) :
    f u₁ + f v₁ = f u₂ + f v₂ := by
  have hbit : ∀ i : Fin a,
      (f u₁ / 2 ^ i.1) % 2 + (f v₁ / 2 ^ i.1) % 2 =
      (f u₂ / 2 ^ i.1) % 2 + (f v₂ / 2 ^ i.1) % 2 := by
    intro i
    have h0 := h ⟨2 * i.1, by omega⟩
    have h1 := h ⟨2 * i.1 + 1, by omega⟩
    have hlt0 : 2 * i.1 < 2 * a := by omega
    have hlt1 : 2 * i.1 + 1 < 2 * a := by omega
    simp only [mixedRadixQueries, hlt0, hlt1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at h0 h1
    have hd0 : (2 * i.1) / 2 = i.1 := by omega
    have hm0 : (2 * i.1) % 2 = 0 := by omega
    have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hm1 : (2 * i.1 + 1) % 2 = 1 := by omega
    rw [hd0, hm0] at h0
    rw [hd1, hm1] at h1
    have ha1 := Nat.mod_lt (f u₁ / 2 ^ i.1) (by norm_num : 0 < 2)
    have hb1 := Nat.mod_lt (f v₁ / 2 ^ i.1) (by norm_num : 0 < 2)
    have ha2 := Nat.mod_lt (f u₂ / 2 ^ i.1) (by norm_num : 0 < 2)
    have hb2 := Nat.mod_lt (f v₂ / 2 ^ i.1) (by norm_num : 0 < 2)
    omega
  have htrit : ∀ j : Fin b,
      (f u₁ / (2 ^ a * 3 ^ j.1)) % 3 + (f v₁ / (2 ^ a * 3 ^ j.1)) % 3 =
      (f u₂ / (2 ^ a * 3 ^ j.1)) % 3 + (f v₂ / (2 ^ a * 3 ^ j.1)) % 3 := by
    intro j
    have h0 := h ⟨2 * a + 3 * j.1, by omega⟩
    have h1 := h ⟨2 * a + 3 * j.1 + 1, by omega⟩
    have h2 := h ⟨2 * a + 3 * j.1 + 2, by omega⟩
    have hge0 : ¬ (2 * a + 3 * j.1 < 2 * a) := by omega
    have hge1 : ¬ (2 * a + 3 * j.1 + 1 < 2 * a) := by omega
    have hge2 : ¬ (2 * a + 3 * j.1 + 2 < 2 * a) := by omega
    simp only [mixedRadixQueries, hge0, hge1, hge2, ↓reduceIte, Finset.mem_filter,
      Finset.mem_univ, true_and] at h0 h1 h2
    have hr0 : (2 * a + 3 * j.1 - 2 * a) / 3 = j.1 ∧
        (2 * a + 3 * j.1 - 2 * a) % 3 = 0 := by omega
    have hr1 : (2 * a + 3 * j.1 + 1 - 2 * a) / 3 = j.1 ∧
        (2 * a + 3 * j.1 + 1 - 2 * a) % 3 = 1 := by omega
    have hr2 : (2 * a + 3 * j.1 + 2 - 2 * a) / 3 = j.1 ∧
        (2 * a + 3 * j.1 + 2 - 2 * a) % 3 = 2 := by omega
    rw [hr0.1, hr0.2] at h0
    rw [hr1.1, hr1.2] at h1
    rw [hr2.1, hr2.2] at h2
    have ha1 := Nat.mod_lt (f u₁ / (2 ^ a * 3 ^ j.1)) (by norm_num : 0 < 3)
    have hb1 := Nat.mod_lt (f v₁ / (2 ^ a * 3 ^ j.1)) (by norm_num : 0 < 3)
    have ha2 := Nat.mod_lt (f u₂ / (2 ^ a * 3 ^ j.1)) (by norm_num : 0 < 3)
    have hb2 := Nat.mod_lt (f v₂ / (2 ^ a * 3 ^ j.1)) (by norm_num : 0 < 3)
    omega
  rw [mixedRadix_repr a b (f u₁) (hf u₁), mixedRadix_repr a b (f v₁) (hf v₁),
      mixedRadix_repr a b (f u₂) (hf u₂), mixedRadix_repr a b (f v₂) (hf v₂)]
  have hsum_bits :
      (∑ i : Fin a, ((f u₁ / 2 ^ i.1) % 2) * 2 ^ i.1) +
        (∑ i : Fin a, ((f v₁ / 2 ^ i.1) % 2) * 2 ^ i.1) =
      (∑ i : Fin a, ((f u₂ / 2 ^ i.1) % 2) * 2 ^ i.1) +
        (∑ i : Fin a, ((f v₂ / 2 ^ i.1) % 2) * 2 ^ i.1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← add_mul, hbit i]
  have hsum_trits :
      (∑ j : Fin b, ((f u₁ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) +
        (∑ j : Fin b, ((f v₁ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) =
      (∑ j : Fin b, ((f u₂ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) +
        (∑ j : Fin b, ((f v₂ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_mul, htrit j]
  calc _ = ((∑ i : Fin a, ((f u₁ / 2 ^ i.1) % 2) * 2 ^ i.1) +
              (∑ i : Fin a, ((f v₁ / 2 ^ i.1) % 2) * 2 ^ i.1)) +
            2 ^ a * ((∑ j : Fin b, ((f u₁ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) +
              (∑ j : Fin b, ((f v₁ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1)) := by ring
    _ = ((∑ i : Fin a, ((f u₂ / 2 ^ i.1) % 2) * 2 ^ i.1) +
              (∑ i : Fin a, ((f v₂ / 2 ^ i.1) % 2) * 2 ^ i.1)) +
            2 ^ a * ((∑ j : Fin b, ((f u₂ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1) +
              (∑ j : Fin b, ((f v₂ / (2 ^ a * 3 ^ j.1)) % 3) * 3 ^ j.1)) := by
          rw [hsum_bits, hsum_trits]
    _ = _ := by ring

/-- Odd-prime mixed-radix singleton algorithm: given an odd prime `p ≥ |V|` and mixed-radix
parameters `|V| ≤ 2^a₁ * 3^b₁` and `p ≤ 2^a₂ * 3^b₂`, recovers the unique edge of any Singleton
graph in `2*a₁ + 3*b₁ + 2*a₂ + 3*b₂` queries by recovering `u + v` and `u² + v² (mod p)`. -/
private theorem exists_singleton_alg_of_odd_prime {V : Type*} [Fintype V]
    (p a₁ b₁ a₂ b₂ : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hnp : Fintype.card V ≤ p)
    (hm1 : Fintype.card V ≤ 2 ^ a₁ * 3 ^ b₁) (hm2 : p ≤ 2 ^ a₂ * 3 ^ b₂) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries = 2 * a₁ + 3 * b₁ + (2 * a₂ + 3 * b₂) ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f₁ : V → ℕ := fun v => (e v).1
  let f₂ : V → ℕ := fun v => ((e v).1 ^ 2) % p
  have hf₁ : ∀ v, f₁ v < 2 ^ a₁ * 3 ^ b₁ := fun v => lt_of_lt_of_le (e v).2 hm1
  have hf₂ : ∀ v, f₂ v < 2 ^ a₂ * 3 ^ b₂ := fun v =>
    lt_of_lt_of_le (Nat.mod_lt _ hp.pos) hm2
  let q₁ := 2 * a₁ + 3 * b₁
  let q₂ := 2 * a₂ + 3 * b₂
  let F : Fin (q₁ + q₂) → Finset V :=
    Fin.append (mixedRadixQueries f₁ a₁ b₁) (mixedRadixQueries f₂ a₂ b₂)
  have hsep : ∀ u₁ v₁ u₂ v₂ : V, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (∀ i : Fin (q₁ + q₂), (u₁ ∈ F i ∧ v₁ ∈ F i) ↔ (u₂ ∈ F i ∧ v₂ ∈ F i)) →
      s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ _ _ h
    have h1 : ∀ idx : Fin q₁,
        (u₁ ∈ mixedRadixQueries f₁ a₁ b₁ idx ∧ v₁ ∈ mixedRadixQueries f₁ a₁ b₁ idx) ↔
        (u₂ ∈ mixedRadixQueries f₁ a₁ b₁ idx ∧ v₂ ∈ mixedRadixQueries f₁ a₁ b₁ idx) := by
      intro idx
      simpa [F, Fin.append_left] using h (Fin.castAdd q₂ idx)
    have h2 : ∀ idx : Fin q₂,
        (u₁ ∈ mixedRadixQueries f₂ a₂ b₂ idx ∧ v₁ ∈ mixedRadixQueries f₂ a₂ b₂ idx) ↔
        (u₂ ∈ mixedRadixQueries f₂ a₂ b₂ idx ∧ v₂ ∈ mixedRadixQueries f₂ a₂ b₂ idx) := by
      intro idx
      simpa [F, Fin.append_right] using h (Fin.natAdd q₁ idx)
    have hsum : f₁ u₁ + f₁ v₁ = f₁ u₂ + f₁ v₂ := mixedRadix_sum_eq f₁ a₁ b₁ hf₁ h1
    have hsq : f₂ u₁ + f₂ v₁ = f₂ u₂ + f₂ v₂ := mixedRadix_sum_eq f₂ a₂ b₂ hf₂ h2
    set x₁ : ℤ := (f₁ u₁ : ℤ)
    set y₁ : ℤ := (f₁ v₁ : ℤ)
    set x₂ : ℤ := (f₁ u₂ : ℤ)
    set y₂ : ℤ := (f₁ v₂ : ℤ)
    have hsumZ : x₁ + y₁ = x₂ + y₂ := by
      simp only [x₁, y₁, x₂, y₂]; exact_mod_cast hsum
    have hmod_dvd : ∀ k : ℕ, (p : ℤ) ∣ ((k : ℤ) - ((k % p : ℕ) : ℤ)) := by
      intro k
      refine ⟨(k / p : ℕ), ?_⟩
      have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
      have hdmZ : (p : ℤ) * (k / p : ℕ) + (k % p : ℕ) = k := by exact_mod_cast hdm
      linarith
    have hsq_dvd : (p : ℤ) ∣ (x₁ ^ 2 + y₁ ^ 2 - (x₂ ^ 2 + y₂ ^ 2)) := by
      have hsqZ : (f₂ u₁ : ℤ) + (f₂ v₁ : ℤ) = (f₂ u₂ : ℤ) + (f₂ v₂ : ℤ) := by exact_mod_cast hsq
      have d1 := hmod_dvd (f₁ u₁ ^ 2)
      have d2 := hmod_dvd (f₁ v₁ ^ 2)
      have d3 := hmod_dvd (f₁ u₂ ^ 2)
      have d4 := hmod_dvd (f₁ v₂ ^ 2)
      have hdiff : x₁ ^ 2 + y₁ ^ 2 - (x₂ ^ 2 + y₂ ^ 2) =
          (((f₁ u₁ ^ 2 : ℕ) : ℤ) - ((f₁ u₁ ^ 2 % p : ℕ) : ℤ)) +
          (((f₁ v₁ ^ 2 : ℕ) : ℤ) - ((f₁ v₁ ^ 2 % p : ℕ) : ℤ)) -
          (((f₁ u₂ ^ 2 : ℕ) : ℤ) - ((f₁ u₂ ^ 2 % p : ℕ) : ℤ)) -
          (((f₁ v₂ ^ 2 : ℕ) : ℤ) - ((f₁ v₂ ^ 2 % p : ℕ) : ℤ)) := by
        simp only [f₂, Nat.cast_pow] at hsqZ ⊢
        linarith
      rw [hdiff]
      exact dvd_sub (dvd_sub (dvd_add d1 d2) d3) d4
    have h2prod_dvd : (p : ℤ) ∣ (2 * (x₂ * y₂ - x₁ * y₁)) := by
      have hid : 2 * (x₂ * y₂ - x₁ * y₁) = x₁ ^ 2 + y₁ ^ 2 - (x₂ ^ 2 + y₂ ^ 2) := by
        have hsq_sum : (x₁ + y₁) ^ 2 = (x₂ + y₂) ^ 2 := by rw [hsumZ]
        linarith
      rwa [hid]
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
      intro hd
      have hdN : p ∣ 2 := Int.ofNat_dvd.mp hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdN
      omega
    have hprod_dvd : (p : ℤ) ∣ (x₂ * y₂ - x₁ * y₁) :=
      (hpZ.dvd_or_dvd h2prod_dvd).resolve_left hnot2
    have hroot_dvd : (p : ℤ) ∣ ((x₁ - x₂) * (x₁ - y₂)) := by
      have hid : (x₁ - x₂) * (x₁ - y₂) = x₂ * y₂ - x₁ * y₁ := by
        calc (x₁ - x₂) * (x₁ - y₂) = x₁ ^ 2 - (x₂ + y₂) * x₁ + x₂ * y₂ := by ring
          _ = x₁ ^ 2 - (x₁ + y₁) * x₁ + x₂ * y₂ := by rw [← hsumZ]
          _ = x₂ * y₂ - x₁ * y₁ := by ring
      rwa [hid]
    have inj_of_dvd : ∀ w₁ w₂ : V, (p : ℤ) ∣ ((f₁ w₁ : ℤ) - (f₁ w₂ : ℤ)) → w₁ = w₂ := by
      intro w₁ w₂ ⟨k, hk⟩
      have h1 : (f₁ w₁ : ℤ) < p := by exact_mod_cast lt_of_lt_of_le (e w₁).2 hnp
      have h2 : (f₁ w₂ : ℤ) < p := by exact_mod_cast lt_of_lt_of_le (e w₂).2 hnp
      have hk0 : k = 0 := by nlinarith
      have heqZ : (f₁ w₁ : ℤ) = (f₁ w₂ : ℤ) := by nlinarith
      have heqN : f₁ w₁ = f₁ w₂ := by exact_mod_cast heqZ
      exact e.injective (Fin.ext heqN)
    rcases hpZ.dvd_or_dvd hroot_dvd with hx | hy
    · have hu : u₁ = u₂ := inj_of_dvd u₁ u₂ hx
      have hv_val : f₁ v₁ = f₁ v₂ := by subst hu; omega
      rw [hu, e.injective (Fin.ext hv_val)]
    · have huv : u₁ = v₂ := inj_of_dvd u₁ v₂ hy
      have hv_val : f₁ v₁ = f₁ u₂ := by subst huv; omega
      rw [huv, e.injective (Fin.ext hv_val), Sym2.eq_swap]
  exact ⟨singletonAlgOfSeparating F, rfl, fun G hG => singletonAlgOfSeparating_correct F hsep hG⟩

/-- Helper: integer criterion `2^(q - 1) < n^4` implies `q ≤ ⌈4 log₂ n⌉` (for `n ≥ 2`). -/
private lemma le_ceil_four_logb_of_pow_lt {q n : ℕ} (hq : 2 ^ (q - 1) < n ^ 4) :
    q ≤ Nat.ceil (4 * Real.logb 2 (n : ℝ)) := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; norm_num at hq
  by_cases hq0 : q = 0
  · omega
  · have hlt_real : (2 : ℝ) ^ (q - 1 : ℕ) < (n : ℝ) ^ 4 := by exact_mod_cast hq
    have hlog : Real.logb 2 ((2 : ℝ) ^ (q - 1 : ℕ)) < Real.logb 2 ((n : ℝ) ^ 4) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hlt_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
    have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq0), Nat.cast_one]
    rw [hq_sub] at hlog
    have h1 : (q : ℝ) - 1 < (Nat.ceil (4 * Real.logb 2 (n : ℝ)) : ℝ) :=
      lt_of_lt_of_le (by simpa using hlog) (Nat.le_ceil _)
    have h2 : q - 1 < Nat.ceil (4 * Real.logb 2 (n : ℝ)) := by
      have : ((q - 1 : ℕ) : ℝ) < (Nat.ceil (4 * Real.logb 2 (n : ℝ)) : ℝ) := by
        rw [hq_sub]; exact h1
      exact_mod_cast this
    omega

/-- Pure BST-based pair-AND uniqueness checker (recursion depth `≤ n + treeHeight ≪ 512`). -/
private inductive NatBST
  | leaf : NatBST
  | node : ℕ → NatBST → NatBST → NatBST

private def NatBST.Mem (x : ℕ) : NatBST → Prop
  | .leaf => False
  | .node v l r => x = v ∨ l.Mem x ∨ r.Mem x

private def NatBST.IsOrdered : NatBST → Prop
  | .leaf => True
  | .node v l r =>
    l.IsOrdered ∧ r.IsOrdered ∧ (∀ y, l.Mem y → y < v) ∧ (∀ y, r.Mem y → v < y)

private def NatBST.insertCheck (x : ℕ) : NatBST → Option NatBST
  | .leaf => some (.node x .leaf .leaf)
  | .node v l r =>
    if x = v then none
    else if x < v then (l.insertCheck x).map (fun l' => .node v l' r)
    else (r.insertCheck x).map (fun r' => .node v l r')

private lemma NatBST.insertCheck_spec {x : ℕ} {t t' : NatBST} (hord : t.IsOrdered)
    (hins : t.insertCheck x = some t') :
    ¬ t.Mem x ∧ t'.IsOrdered ∧ ∀ y, t'.Mem y ↔ y = x ∨ t.Mem y := by
  induction t generalizing t' with
  | leaf =>
    simp only [NatBST.insertCheck, Option.some.injEq] at hins
    subst hins
    refine ⟨id, ⟨trivial, trivial, fun _ h => h.elim, fun _ h => h.elim⟩, fun y => ?_⟩
    simp [NatBST.Mem]
  | node v l r ihl ihr =>
    rcases hord with ⟨hl, hr, hlt, hgt⟩
    simp only [NatBST.insertCheck] at hins
    by_cases heq : x = v
    · simp [heq] at hins
    · by_cases hlt_x : x < v
      · simp only [heq, ↓reduceIte, hlt_x] at hins
        cases hli : l.insertCheck x with
        | none => rw [hli] at hins; simp at hins
        | some l' =>
          rw [hli] at hins
          simp only [Option.map_some, Option.some.injEq] at hins
          subst hins
          obtain ⟨hnotl, hordl', hmeml'⟩ := ihl hl hli
          have hnot : ¬ (NatBST.node v l r).Mem x := by
            rintro (rfl | hx | hx)
            · exact heq rfl
            · exact hnotl hx
            · exact Nat.lt_asymm hlt_x (hgt x hx)
          refine ⟨hnot, ⟨hordl', hr, fun y hy => ?_, hgt⟩, fun y => ?_⟩
          · rcases (hmeml' y).mp hy with rfl | hyl
            · exact hlt_x
            · exact hlt y hyl
          · simp only [NatBST.Mem, hmeml']; tauto
      · simp only [heq, ↓reduceIte, hlt_x] at hins
        have hgt_x : v < x := by omega
        cases hri : r.insertCheck x with
        | none => rw [hri] at hins; simp at hins
        | some r' =>
          rw [hri] at hins
          simp only [Option.map_some, Option.some.injEq] at hins
          subst hins
          obtain ⟨hnotr, hordr', hmemr'⟩ := ihr hr hri
          have hnot : ¬ (NatBST.node v l r).Mem x := by
            rintro (rfl | hx | hx)
            · exact heq rfl
            · exact Nat.lt_asymm hgt_x (hlt x hx)
            · exact hnotr hx
          refine ⟨hnot, ⟨hl, hordr', hlt, fun y hy => ?_⟩, fun y => ?_⟩
          · rcases (hmemr' y).mp hy with rfl | hyr
            · exact hgt_x
            · exact hgt y hyr
          · simp only [NatBST.Mem, hmemr']; tauto

private def pairAndsAux : List ℕ → List ℕ
  | [] => []
  | x :: xs => (xs.map (fun y => x &&& y)) ++ pairAndsAux xs

private def checkRow (x : ℕ) : List ℕ → NatBST → Option NatBST
  | [], t => some t
  | y :: ys, t =>
    match t.insertCheck (x &&& y) with
    | none => none
    | some t' => checkRow x ys t'

private def checkAllPairs : List ℕ → NatBST → Bool
  | [], _ => true
  | x :: xs, t =>
    match checkRow x xs t with
    | none => false
    | some t' => checkAllPairs xs t'

private lemma checkRow_spec (x : ℕ) (ys : List ℕ) {t t' : NatBST} (hord : t.IsOrdered)
    (hrow : checkRow x ys t = some t') :
    (ys.map (fun y => x &&& y)).Nodup ∧
    (∀ z ∈ ys.map (fun y => x &&& y), ¬ t.Mem z) ∧
    t'.IsOrdered ∧
    ∀ z, t'.Mem z ↔ z ∈ ys.map (fun y => x &&& y) ∨ t.Mem z := by
  induction ys generalizing t with
  | nil =>
    simp only [checkRow, Option.some.injEq] at hrow
    subst hrow
    refine ⟨List.nodup_nil, ?_, hord, ?_⟩
    · intro _ h; simp at h
    · intro _; simp
  | cons y ys ih =>
    simp only [checkRow] at hrow
    cases hins : t.insertCheck (x &&& y) with
    | none => rw [hins] at hrow; cases hrow
    | some t1 =>
      rw [hins] at hrow
      obtain ⟨hnot, hord1, hmem1⟩ := NatBST.insertCheck_spec hord hins
      obtain ⟨hnd, hdisj, hord', hmem'⟩ := ih hord1 hrow
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => hdisj _ hmem ((hmem1 _).mpr (Or.inl rfl)), hnd⟩,
        fun z hz => ?_, hord', fun z => ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact hnot
        · intro htz; exact hdisj z hz' ((hmem1 z).mpr (Or.inr htz))
      · rw [hmem' z, hmem1 z]
        simp only [List.map_cons, List.mem_cons]
        tauto

private lemma checkAllPairs_nodup (l : List ℕ) {t : NatBST} (hord : t.IsOrdered)
    (hchk : checkAllPairs l t = true) :
    (pairAndsAux l).Nodup ∧ ∀ z ∈ pairAndsAux l, ¬ t.Mem z := by
  induction l generalizing t with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons x xs ih =>
    simp only [checkAllPairs] at hchk
    cases hrow : checkRow x xs t with
    | none => rw [hrow] at hchk; cases hchk
    | some t' =>
      rw [hrow] at hchk
      obtain ⟨hnd_row, hdisj_t, hord', hmem'⟩ := checkRow_spec x xs hord hrow
      obtain ⟨hnd_tail, hdisj_tail⟩ := ih hord' hchk
      refine ⟨List.nodup_append.mpr ⟨hnd_row, hnd_tail, fun a ha b hb heq => ?_⟩, fun z hz => ?_⟩
      · subst heq
        exact hdisj_tail a hb ((hmem' a).mpr (Or.inl ha))
      · rcases List.mem_append.mp hz with hz1 | hz2
        · exact hdisj_t z hz1
        · intro htz; exact hdisj_tail z hz2 ((hmem' z).mpr (Or.inr htz))

private lemma pairAnds_inj (l : List ℕ) (hnd : (pairAndsAux l).Nodup) :
    ∀ {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ < l.length) (hj₁ : j₁ < l.length)
      (hi₂ : i₂ < l.length) (hj₂ : j₂ < l.length),
      i₁ < j₁ → i₂ < j₂ → (l[i₁] &&& l[j₁]) = (l[i₂] &&& l[j₂]) →
      i₁ = i₂ ∧ j₁ = j₂ := by
  induction l with
  | nil => intro i₁ _ _ _ hi₁; simp at hi₁
  | cons x xs ih =>
    simp only [pairAndsAux, List.nodup_append] at hnd
    rcases hnd with ⟨hnd_head, hnd_tail, hdisj⟩
    intro i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ hij₁ hij₂ heq
    cases i₁ with
    | zero =>
      cases j₁ with
      | zero => omega
      | succ j₁' =>
        cases i₂ with
        | zero =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hj₁' : j₁' < xs.length := by simpa using hj₁
            have hj₂' : j₂' < xs.length := by simpa using hj₂
            have hget : (xs.map (fun y => x &&& y))[j₁']'(by simpa) =
                (xs.map (fun y => x &&& y))[j₂']'(by simpa) := by
              simpa using heq
            have hidx_fin : (⟨j₁', by simpa using hj₁'⟩ : Fin (xs.map (fun y => x &&& y)).length) =
                ⟨j₂', by simpa using hj₂'⟩ :=
              (List.nodup_iff_injective_getElem.mp hnd_head) hget
            have hj_eq : j₁' = j₂' := congrArg Fin.val hidx_fin
            exact ⟨rfl, by omega⟩
        | succ i₂' =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hj₁' : j₁' < xs.length := by simpa using hj₁
            have hi₂' : i₂' < xs.length := by simpa using hi₂
            have hj₂' : j₂' < xs.length := by simpa using hj₂
            have hm1 : (x &&& xs[j₁']) ∈ xs.map (fun y => x &&& y) :=
              List.mem_map.mpr ⟨xs[j₁'], List.getElem_mem hj₁', rfl⟩
            have hmem_pair : ∀ (ys : List ℕ) {a b : ℕ} (ha : a < ys.length) (hb : b < ys.length),
                a < b → (ys[a] &&& ys[b]) ∈ pairAndsAux ys := by
              intro ys
              induction ys with
              | nil => intro a _ ha; simp at ha
              | cons z zs ihz =>
                intro a b ha hb hab
                simp only [pairAndsAux, List.mem_append, List.mem_map]
                cases a with
                | zero =>
                  cases b with
                  | zero => omega
                  | succ b' =>
                    left; exact ⟨zs[b']'(by simpa using hb), List.getElem_mem _, rfl⟩
                | succ a' =>
                  cases b with
                  | zero => omega
                  | succ b' =>
                    right; exact ihz (by simpa using ha) (by simpa using hb) (by omega)
            have hm2 : (xs[i₂'] &&& xs[j₂']) ∈ pairAndsAux xs :=
              hmem_pair xs hi₂' hj₂' (by omega)
            exact (hdisj _ hm1 _ hm2 heq).elim
    | succ i₁' =>
      cases j₁ with
      | zero => omega
      | succ j₁' =>
        cases i₂ with
        | zero =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            have hi₁' : i₁' < xs.length := by simpa using hi₁
            have hj₁' : j₁' < xs.length := by simpa using hj₁
            have hj₂' : j₂' < xs.length := by simpa using hj₂
            have hm2 : (x &&& xs[j₂']) ∈ xs.map (fun y => x &&& y) :=
              List.mem_map.mpr ⟨xs[j₂'], List.getElem_mem hj₂', rfl⟩
            have hmem_pair : ∀ (ys : List ℕ) {a b : ℕ} (ha : a < ys.length) (hb : b < ys.length),
                a < b → (ys[a] &&& ys[b]) ∈ pairAndsAux ys := by
              intro ys
              induction ys with
              | nil => intro a _ ha; simp at ha
              | cons z zs ihz =>
                intro a b ha hb hab
                simp only [pairAndsAux, List.mem_append, List.mem_map]
                cases a with
                | zero =>
                  cases b with
                  | zero => omega
                  | succ b' =>
                    left; exact ⟨zs[b']'(by simpa using hb), List.getElem_mem _, rfl⟩
                | succ a' =>
                  cases b with
                  | zero => omega
                  | succ b' =>
                    right; exact ihz (by simpa using ha) (by simpa using hb) (by omega)
            have hm1 : (xs[i₁'] &&& xs[j₁']) ∈ pairAndsAux xs :=
              hmem_pair xs hi₁' hj₁' (by omega)
            exact (hdisj _ hm2 _ hm1 heq.symm).elim
        | succ i₂' =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            simp only [List.getElem_cons_succ] at heq
            obtain ⟨ha, hb⟩ := ih hnd_tail (by simpa using hi₁) (by simpa using hj₁)
              (by simpa using hi₂) (by simpa using hj₂) (by omega) (by omega) heq
            exact ⟨by omega, by omega⟩

private lemma exists_singleton_alg_of_codeList {V : Type*} [Fintype V] {q : ℕ}
    (l : List ℕ) (hN : Fintype.card V ≤ l.length)
    (hbound : l.all (fun x => decide (x < 2 ^ q)) = true)
    (hchk : checkAllPairs l .leaf = true) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries = q ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  have hnd : (pairAndsAux l).Nodup := (checkAllPairs_nodup l (t := .leaf) trivial hchk).1
  have hbound' : ∀ i (hi : i < l.length), l[i] < 2 ^ q := by
    intro i hi
    have hmem : l[i] ∈ l := List.getElem_mem hi
    have h1 := List.all_eq_true.mp hbound l[i] hmem
    simpa using h1
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let code : V → ℕ := fun v => l[(e v).1]'(lt_of_lt_of_le (e v).2 hN)
  let F : Fin q → Finset V := fun k => Finset.univ.filter fun v => (code v).testBit k.1
  have hsep : ∀ u₁ v₁ u₂ v₂ : V, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (∀ i : Fin q, (u₁ ∈ F i ∧ v₁ ∈ F i) ↔ (u₂ ∈ F i ∧ v₂ ∈ F i)) →
      s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ huv₁ huv₂ h
    have hand_eq : (code u₁ &&& code v₁) = (code u₂ &&& code v₂) := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < q
      · have hk' := h ⟨k, hk⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        simp only [Nat.testBit_and]
        exact Bool.eq_iff_iff.mpr (by simpa [Bool.and_eq_true] using hk')
      · have hge : 2 ^ q ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hk)
        have h1 : (code u₁).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound' _ _) hge)
        have h2 : (code u₂).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound' _ _) hge)
        simp [Nat.testBit_and, h1, h2]
    have hcomm : ∀ a b : ℕ, (a &&& b) = (b &&& a) := fun a b => by
      apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and, Bool.and_comm]
    have heu1 : (e u₁).1 ≠ (e v₁).1 := Fin.val_ne_of_ne (e.injective.ne huv₁)
    have heu2 : (e u₂).1 ≠ (e v₂).1 := Fin.val_ne_of_ne (e.injective.ne huv₂)
    rcases lt_or_gt_of_ne heu1 with h1 | h1 <;> rcases lt_or_gt_of_ne heu2 with h2 | h2
    · obtain ⟨ha, hb⟩ := pairAnds_inj l hnd (lt_of_lt_of_le (e u₁).2 hN)
        (lt_of_lt_of_le (e v₁).2 hN) (lt_of_lt_of_le (e u₂).2 hN) (lt_of_lt_of_le (e v₂).2 hN)
        h1 h2 hand_eq
      rw [e.injective (Fin.ext ha), e.injective (Fin.ext hb)]
    · rw [hcomm (code u₂) (code v₂)] at hand_eq
      obtain ⟨ha, hb⟩ := pairAnds_inj l hnd (lt_of_lt_of_le (e u₁).2 hN)
        (lt_of_lt_of_le (e v₁).2 hN) (lt_of_lt_of_le (e v₂).2 hN) (lt_of_lt_of_le (e u₂).2 hN)
        h1 h2 hand_eq
      rw [e.injective (Fin.ext ha), e.injective (Fin.ext hb), Sym2.eq_swap]
    · rw [hcomm (code u₁) (code v₁)] at hand_eq
      obtain ⟨ha, hb⟩ := pairAnds_inj l hnd (lt_of_lt_of_le (e v₁).2 hN)
        (lt_of_lt_of_le (e u₁).2 hN) (lt_of_lt_of_le (e u₂).2 hN) (lt_of_lt_of_le (e v₂).2 hN)
        h1 h2 hand_eq
      rw [e.injective (Fin.ext ha), e.injective (Fin.ext hb), Sym2.eq_swap]
    · rw [hcomm (code u₁) (code v₁), hcomm (code u₂) (code v₂)] at hand_eq
      obtain ⟨ha, hb⟩ := pairAnds_inj l hnd (lt_of_lt_of_le (e v₁).2 hN)
        (lt_of_lt_of_le (e u₁).2 hN) (lt_of_lt_of_le (e v₂).2 hN) (lt_of_lt_of_le (e u₂).2 hN)
        h1 h2 hand_eq
      rw [e.injective (Fin.ext ha), e.injective (Fin.ext hb)]
  exact ⟨singletonAlgOfSeparating F, rfl, fun G hG => singletonAlgOfSeparating_correct F hsep hG⟩

private def code19List : List ℕ :=
  [89846, 111102, 93150, 121055, 131016, 129008, 118259, 65115, 63159, 28158,
   90067, 94126, 95919, 32663, 56687, 130829, 123837, 121724, 114137]

private def code32List : List ℕ :=
  [520078, 580991, 506207, 969407, 783318, 965114, 949626, 973564, 184315, 1013465,
   319343, 949407, 618366, 192502, 430075, 1044308, 744939, 129279, 285695, 957927,
   851910, 978745, 900219, 1037915, 495597, 843693, 620534, 740991, 489911, 785054,
   916878, 1027797]

private def code38List : List ℕ :=
  [1766719, 1309939, 515023, 2011124, 1856511, 2093343, 2014779, 1896310, 2093902, 1900516,
   391807, 1928126, 651119, 2055387, 2095907, 1764858, 1982302, 1808343, 1302079, 2031444,
   946170, 914875, 1045629, 2018174, 1965304, 2063330, 1309639, 2096017, 1565565, 1300983,
   1834808, 2093419, 1963463, 720634, 245747, 1533423, 999158, 1134591]

private lemma eight_mul_pow64_lt_pow81 : ∀ k : ℕ, 9 ≤ k → 8 * 64 ^ k < 81 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc 8 * 64 ^ (m + 1) = 64 * (8 * 64 ^ m) := by ring
      _ < 64 * 81 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ 81 * 81 ^ m := Nat.mul_le_mul_right _ (by norm_num)
      _ = 81 ^ (m + 1) := by ring

private lemma singleton_prime_seg {V : Type*} [Fintype V] (lo hi p a₁ b₁ a₂ b₂ : ℕ)
    (hlo : lo ≤ Fintype.card V) (hhi : Fintype.card V ≤ hi)
    (hp : p.Prime) (hp2 : 2 < p) (hhip : hi ≤ p)
    (hm1 : hi ≤ 2 ^ a₁ * 3 ^ b₁) (hm2 : p ≤ 2 ^ a₂ * 3 ^ b₂)
    (hpow : 2 ^ (2 * a₁ + 3 * b₁ + (2 * a₂ + 3 * b₂) - 1) < lo ^ 4) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ Nat.ceil (4 * Real.logb 2 (Fintype.card V : ℝ)) ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  obtain ⟨alg, hq, hcorr⟩ := exists_singleton_alg_of_odd_prime (V := V) p a₁ b₁ a₂ b₂ hp hp2
    (hhi.trans hhip) (hhi.trans hm1) hm2
  refine ⟨alg, ?_, hcorr⟩
  rw [hq]
  refine le_ceil_four_logb_of_pow_lt ?_
  exact lt_of_lt_of_le hpow (Nat.pow_le_pow_left hlo 4)

private lemma singleton_small_le18 (V : Type*) [Fintype V]
    (hn : 2 ≤ Fintype.card V) (h18 : Fintype.card V ≤ 18) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ Nat.ceil (4 * Real.logb 2 (Fintype.card V : ℝ)) ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  classical
  set n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let F : Fin (n - 1) → Finset V := fun i => Finset.univ.erase (e.symm ⟨i.1, by omega⟩)
  have hsep : ∀ u₁ v₁ u₂ v₂ : V, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (∀ i : Fin (n - 1), (u₁ ∈ F i ∧ v₁ ∈ F i) ↔ (u₂ ∈ F i ∧ v₂ ∈ F i)) →
      s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ huv₁ huv₂ h
    have hmem_pair : ∀ w : V, (e w).1 < n - 1 →
        (w = u₁ ∨ w = v₁ ↔ w = u₂ ∨ w = v₂) := by
      intro w hw
      have hi := h ⟨(e w).1, hw⟩
      simp only [F, Finset.mem_erase, Finset.mem_univ, and_true, Fin.eta, Equiv.symm_apply_apply]
        at hi
      tauto
    have hlast : ∀ x y : V, x ≠ y →
        (((e x).1 = n - 1 ∨ (e y).1 = n - 1) ↔
          ∃! w : V, (e w).1 < n - 1 ∧ (w = x ∨ w = y)) := by
      intro x y hxy
      constructor
      · rintro (hx | hy)
        · have hylt : (e y).1 < n - 1 := by
            have := (e y).2; have hne := Fin.val_ne_of_ne (e.injective.ne hxy); omega
          refine ⟨y, ⟨hylt, Or.inr rfl⟩, fun w ⟨hw, hwx⟩ => ?_⟩
          rcases hwx with rfl | rfl
          · omega
          · rfl
        · have hxlt : (e x).1 < n - 1 := by
            have := (e x).2; have hne := Fin.val_ne_of_ne (e.injective.ne hxy); omega
          refine ⟨x, ⟨hxlt, Or.inl rfl⟩, fun w ⟨hw, hwx⟩ => ?_⟩
          rcases hwx with rfl | rfl
          · rfl
          · omega
      · rintro ⟨w, _, huniq⟩
        by_contra hboth
        push Not at hboth
        have hxlt : (e x).1 < n - 1 := by have := (e x).2; omega
        have hylt : (e y).1 < n - 1 := by have := (e y).2; omega
        exact hxy ((huniq x ⟨hxlt, Or.inl rfl⟩).trans (huniq y ⟨hylt, Or.inr rfl⟩).symm)
    by_cases h1 : (e u₁).1 = n - 1 ∨ (e v₁).1 = n - 1
    · have hu1_ex := (hlast u₁ v₁ huv₁).mp h1
      have hu2_ex : ∃! w : V, (e w).1 < n - 1 ∧ (w = u₂ ∨ w = v₂) := by
        rcases hu1_ex with ⟨w, ⟨hw, hwx⟩, huniq⟩
        exact ⟨w, ⟨hw, (hmem_pair w hw).mp hwx⟩,
          fun w' ⟨hw', hwx'⟩ => huniq w' ⟨hw', (hmem_pair w' hw').mpr hwx'⟩⟩
      have h2 := (hlast u₂ v₂ huv₂).mpr hu2_ex
      rcases h1 with hu1 | hv1 <;> rcases h2 with hu2 | hv2
      · have heq_u : u₁ = u₂ := e.injective (Fin.ext (hu1.trans hu2.symm))
        have hv1_lt : (e v₁).1 < n - 1 := by
          have := (e v₁).2; have hne := Fin.val_ne_of_ne (e.injective.ne huv₁); omega
        rcases (hmem_pair v₁ hv1_lt).mp (Or.inr rfl) with rfl | rfl
        · exact (huv₁ heq_u).elim
        · rw [heq_u]
      · have heq_uv : u₁ = v₂ := e.injective (Fin.ext (hu1.trans hv2.symm))
        have hv1_lt : (e v₁).1 < n - 1 := by
          have := (e v₁).2; have hne := Fin.val_ne_of_ne (e.injective.ne huv₁); omega
        rcases (hmem_pair v₁ hv1_lt).mp (Or.inr rfl) with rfl | rfl
        · rw [heq_uv, Sym2.eq_swap]
        · exact (huv₁ heq_uv).elim
      · have heq_vu : v₁ = u₂ := e.injective (Fin.ext (hv1.trans hu2.symm))
        have hu1_lt : (e u₁).1 < n - 1 := by
          have := (e u₁).2; have hne := Fin.val_ne_of_ne (e.injective.ne huv₁); omega
        rcases (hmem_pair u₁ hu1_lt).mp (Or.inl rfl) with rfl | rfl
        · exact (huv₁ heq_vu.symm).elim
        · rw [heq_vu, Sym2.eq_swap]
      · have heq_v : v₁ = v₂ := e.injective (Fin.ext (hv1.trans hv2.symm))
        have hu1_lt : (e u₁).1 < n - 1 := by
          have := (e u₁).2; have hne := Fin.val_ne_of_ne (e.injective.ne huv₁); omega
        rcases (hmem_pair u₁ hu1_lt).mp (Or.inl rfl) with rfl | rfl
        · rw [heq_v]
        · exact (huv₁ heq_v.symm).elim
    · push Not at h1
      have hu1_lt : (e u₁).1 < n - 1 := by have := (e u₁).2; omega
      have hv1_lt : (e v₁).1 < n - 1 := by have := (e v₁).2; omega
      rcases (hmem_pair u₁ hu1_lt).mp (Or.inl rfl) with rfl | rfl <;>
        rcases (hmem_pair v₁ hv1_lt).mp (Or.inr rfl) with rfl | rfl
      · exact (huv₁ rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (huv₁ rfl).elim
  refine ⟨singletonAlgOfSeparating F, ?_, fun G hG => singletonAlgOfSeparating_correct F hsep hG⟩
  have hpow : ∀ k : ℕ, 2 ≤ k → k ≤ 18 → 2 ^ (k - 1 - 1) < k ^ 4 := by
    intro k hk1 hk2; interval_cases k <;> norm_num
  exact le_ceil_four_logb_of_pow_lt (hpow n hn h18)

private lemma singleton_mid_range (V : Type*) [Fintype V]
    (h19 : 19 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 78721) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ Nat.ceil (4 * Real.logb 2 (Fintype.card V : ℝ)) ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  set n : ℕ := Fintype.card V
  if h : n = 19 then
    obtain ⟨alg, hq, hcorr⟩ := exists_singleton_alg_of_codeList (V := V) (q := 17)
      code19List (by change n ≤ _; rw [h]; decide) (by decide) (by decide)
    exact ⟨alg, hq ▸ le_ceil_four_logb_of_pow_lt (by rw [h]; norm_num), hcorr⟩
  else if h : n ≤ 23 then
    exact singleton_prime_seg 20 23 23 0 3 0 3 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 27 then
    exact singleton_prime_seg 24 27 31 0 3 2 2 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 31 then
    exact singleton_prime_seg 28 31 31 2 2 2 2 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n = 32 then
    obtain ⟨alg, hq, hcorr⟩ := exists_singleton_alg_of_codeList (V := V) (q := 20)
      code32List (by change n ≤ _; rw [h]; decide) (by decide) (by decide)
    exact ⟨alg, hq ▸ le_ceil_four_logb_of_pow_lt (by rw [h]; norm_num), hcorr⟩
  else if h : n ≤ 38 then
    obtain ⟨alg, hq, hcorr⟩ := exists_singleton_alg_of_codeList (V := V) (q := 21)
      code38List (by change n ≤ _; exact h.trans (by decide)) (by decide) (by decide)
    have hpow : 2 ^ (21 - 1) < n ^ 4 :=
      lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left (show 33 ≤ n by omega) 4)
    exact ⟨alg, hq ▸ le_ceil_four_logb_of_pow_lt hpow, hcorr⟩
  else if h : n ≤ 53 then
    exact singleton_prime_seg 39 53 53 1 3 1 3 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 79 then
    exact singleton_prime_seg 54 79 79 0 4 0 4 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 107 then
    exact singleton_prime_seg 80 107 107 2 3 2 3 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 157 then
    exact singleton_prime_seg 108 157 157 1 4 1 4 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 241 then
    exact singleton_prime_seg 158 241 241 0 5 0 5 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 317 then
    exact singleton_prime_seg 242 317 317 2 4 2 4 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 479 then
    exact singleton_prime_seg 318 479 479 1 5 1 5 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 727 then
    exact singleton_prime_seg 480 727 727 0 6 0 6 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 971 then
    exact singleton_prime_seg 728 971 971 2 5 2 5 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 1453 then
    exact singleton_prime_seg 972 1453 1453 1 6 1 6 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 2179 then
    exact singleton_prime_seg 1454 2179 2179 0 7 0 7 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 2909 then
    exact singleton_prime_seg 2180 2909 2909 2 6 2 6 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 4373 then
    exact singleton_prime_seg 2910 4373 4373 1 7 1 7 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 6553 then
    exact singleton_prime_seg 4374 6553 6553 0 8 0 8 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 8747 then
    exact singleton_prime_seg 6554 8747 8747 2 7 2 7 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 13121 then
    exact singleton_prime_seg 8748 13121 13121 1 8 1 8 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 19681 then
    exact singleton_prime_seg 13122 19681 19681 0 9 0 9 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else if h : n ≤ 39359 then
    exact singleton_prime_seg 19682 39359 39359 1 9 1 9 (by omega) h (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)
  else
    exact singleton_prime_seg 39360 78721 78721 2 9 2 9 (by omega) hhi (by norm_num) (by omega)
      (by omega) (by norm_num) (by norm_num) (by norm_num)

private lemma singleton_large_bertrand (V : Type*) [Fintype V] (hbig : 3 ^ 10 ≤ Fintype.card V) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ Nat.ceil (4 * Real.logb 2 (Fintype.card V : ℝ)) ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  set n : ℕ := Fintype.card V
  set b : ℕ := Nat.log 3 n
  have hb10 : 10 ≤ b := Nat.le_log_of_pow_le (by norm_num) hbig
  have hb_le : 3 ^ b ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hb_lt : n < 3 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hp2 : 2 < p := by omega
  have hpow81 : 8 * 64 ^ b < 81 ^ b := eight_mul_pow64_lt_pow81 b (by omega)
  have hpow81' : 8 * 64 ^ (b - 1) < 81 ^ (b - 1) := eight_mul_pow64_lt_pow81 (b - 1) (by omega)
  by_cases hc1 : n ≤ 4 * 3 ^ (b - 1)
  · have hm1 : n ≤ 2 ^ 2 * 3 ^ (b - 1) := by simpa using hc1
    have hm2 : p ≤ 2 ^ 0 * 3 ^ (b + 1) := by
      have h3 : 3 ^ (b + 1) = 9 * 3 ^ (b - 1) := by
        have hb1 : b + 1 = (b - 1) + 2 := by omega
        rw [hb1, pow_add]; ring
      calc p ≤ 2 * n := hp2n
        _ ≤ 2 * (4 * 3 ^ (b - 1)) := Nat.mul_le_mul_left 2 hc1
        _ ≤ 9 * 3 ^ (b - 1) := by omega
        _ = 2 ^ 0 * 3 ^ (b + 1) := by rw [h3]; ring
    obtain ⟨alg, hq, hcorr⟩ :=
      exists_singleton_alg_of_odd_prime (V := V) p 2 (b - 1) 0 (b + 1) hp hp2
        (Nat.le_of_lt hnp) hm1 hm2
    refine ⟨alg, ?_, hcorr⟩
    rw [hq]
    refine le_ceil_four_logb_of_pow_lt ?_
    have hq_eq : 2 * 2 + 3 * (b - 1) + (2 * 0 + 3 * (b + 1)) - 1 = 6 * b + 3 := by omega
    rw [hq_eq]
    have h64 : 2 ^ (6 * b + 3) = 8 * 64 ^ b := by rw [pow_add, pow_mul]; norm_num; ring
    have h81 : 81 ^ b = (3 ^ b) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc 2 ^ (6 * b + 3) = 8 * 64 ^ b := h64
      _ < 81 ^ b := hpow81
      _ = (3 ^ b) ^ 4 := h81
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hb_le 4
  · by_cases hc2 : n ≤ 2 * 3 ^ b
    · have hm1 : n ≤ 2 ^ 1 * 3 ^ b := by simpa using hc2
      have hm2 : p ≤ 2 ^ 2 * 3 ^ b := by
        calc p ≤ 2 * n := hp2n
          _ ≤ 2 * (2 * 3 ^ b) := Nat.mul_le_mul_left 2 hc2
          _ = 2 ^ 2 * 3 ^ b := by ring
      obtain ⟨alg, hq, hcorr⟩ :=
        exists_singleton_alg_of_odd_prime (V := V) p 1 b 2 b hp hp2 (Nat.le_of_lt hnp) hm1 hm2
      refine ⟨alg, ?_, hcorr⟩
      rw [hq]
      refine le_ceil_four_logb_of_pow_lt ?_
      have hq_eq : 2 * 1 + 3 * b + (2 * 2 + 3 * b) - 1 = 6 * (b - 1) + 11 := by omega
      rw [hq_eq]
      have h64 : 2 ^ (6 * (b - 1) + 11) = 256 * (8 * 64 ^ (b - 1)) := by
        rw [pow_add, pow_mul]; norm_num; ring
      have h81 : 256 * 81 ^ (b - 1) = (4 * 3 ^ (b - 1)) ^ 4 := by
        rw [mul_pow, ← pow_mul, mul_comm (b - 1), pow_mul]; norm_num
      calc 2 ^ (6 * (b - 1) + 11) = 256 * (8 * 64 ^ (b - 1)) := h64
        _ < 256 * 81 ^ (b - 1) := Nat.mul_lt_mul_of_pos_left hpow81' (by norm_num)
        _ = (4 * 3 ^ (b - 1)) ^ 4 := h81
        _ ≤ n ^ 4 := Nat.pow_le_pow_left (by omega) 4
    · have hm1 : n ≤ 2 ^ 0 * 3 ^ (b + 1) := by simpa using Nat.le_of_lt hb_lt
      have hm2 : p ≤ 2 ^ 1 * 3 ^ (b + 1) := by
        calc p ≤ 2 * n := hp2n
          _ ≤ 2 * 3 ^ (b + 1) := Nat.mul_le_mul_left 2 (Nat.le_of_lt hb_lt)
          _ = 2 ^ 1 * 3 ^ (b + 1) := by ring
      obtain ⟨alg, hq, hcorr⟩ :=
        exists_singleton_alg_of_odd_prime (V := V) p 0 (b + 1) 1 (b + 1) hp hp2
          (Nat.le_of_lt hnp) hm1 hm2
      refine ⟨alg, ?_, hcorr⟩
      rw [hq]
      refine le_ceil_four_logb_of_pow_lt ?_
      have hq_eq : 2 * 0 + 3 * (b + 1) + (2 * 1 + 3 * (b + 1)) - 1 = 6 * b + 7 := by omega
      rw [hq_eq]
      have h64 : 2 ^ (6 * b + 7) = 16 * (8 * 64 ^ b) := by
        rw [pow_add, pow_mul]; norm_num; ring
      have h81 : 16 * 81 ^ b = (2 * 3 ^ b) ^ 4 := by
        rw [mul_pow, ← pow_mul, mul_comm b, pow_mul]; norm_num
      calc 2 ^ (6 * b + 7) = 16 * (8 * 64 ^ b) := h64
        _ < 16 * 81 ^ b := Nat.mul_lt_mul_of_pos_left hpow81 (by norm_num)
        _ = (2 * 3 ^ b) ^ 4 := h81
        _ ≤ n ^ 4 := Nat.pow_le_pow_left (by omega) 4

/-- **Appendix B.1, Lemma 1** (`main.tex:765-767`):
For every finite vertex set `V` of size `n ≥ 2`, there exists a deterministic non-adaptive IS
algorithm making at most `⌈4 log₂ n⌉` queries that finds the unique edge of any Singleton graph. -/
theorem lemma_explicit_singleton (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ Nat.ceil (4 * Real.logb 2 (Fintype.card V : ℝ)) ∧
      ∀ G : SimpleGraph V, IsSingletonGraph G → FindsEdge G (alg.eval G) := by
  if h18 : Fintype.card V ≤ 18 then
    exact singleton_small_le18 V hn h18
  else if hhi : Fintype.card V ≤ 78721 then
    exact singleton_mid_range V (by omega) hhi
  else
    exact singleton_large_bertrand V (by omega)

/-- Explicit Singleton algorithm augmented with `Q(V)` (`main.tex:782` & `main.tex:820`),
using at most `⌈4 log₂ n⌉ + 1` queries and handling both `m = 0` and `m = 1`. -/
theorem lemma_explicit_singleton_with_empty (V : Type*) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    ∃ alg : DetNonAdaptiveAlg V (Option (Sym2 V)),
      alg.numQueries ≤ Nat.ceil (4 * Real.logb 2 (Fintype.card V : ℝ)) + 1 ∧
      ∀ G : SimpleGraph V, (G.edgeSet = ∅ ∨ IsSingletonGraph G) → FindsEdge G (alg.eval G) := by
  obtain ⟨base, hq, hcorr⟩ := lemma_explicit_singleton V hn
  refine ⟨⟨base.numQueries + 1, Fin.cons Finset.univ base.queries, fun ans =>
    if ans 0 = false then none else base.decode (fun i => ans i.succ)⟩,
    Nat.add_le_add_right hq 1, fun G hG => ?_⟩
  rcases hG with h0 | hsing
  · have hf : isQuery G Finset.univ = false := by
      rw [Bool.eq_false_iff, ne_eq, isQuery_univ_eq_true_iff, h0]
      exact Set.not_nonempty_empty
    have heval : (DetNonAdaptiveAlg.mk (base.numQueries + 1) (Fin.cons Finset.univ base.queries)
        fun ans => if ans 0 = false then none else base.decode (fun i => ans i.succ)).eval G =
        none := by
      rw [DetNonAdaptiveAlg.eval_mk]
      simp [hf]
    rw [heval, findsEdge_none_iff]
    exact h0
  · have hne : G.edgeSet.Nonempty := by
      rcases hsing with ⟨e, he⟩; rw [he]; exact Set.singleton_nonempty e
    have ht : isQuery G Finset.univ = true := (isQuery_univ_eq_true_iff G).mpr hne
    have heval : (DetNonAdaptiveAlg.mk (base.numQueries + 1) (Fin.cons Finset.univ base.queries)
        fun ans => if ans 0 = false then none else base.decode (fun i => ans i.succ)).eval G =
        base.eval G := by
      rw [DetNonAdaptiveAlg.eval_mk, DetNonAdaptiveAlg.eval_eq_decode]
      simp only [Fin.cons_zero, ht, Bool.true_eq_false, ↓reduceIte, Fin.cons_succ]
      rfl
    rw [heval]
    exact hcorr G hsing

end Papers.arxiv_2207_02344

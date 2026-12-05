module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Maciej Ulas, "On the
   Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$",
   arXiv:2203.03942, https://arxiv.org/abs/2203.03942. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2203_03942.Defs

/-!
# Boundedness of Solutions and Upper Bounds on $\sigma_2(\overline{X}_n)$ and $x_n$

This module formalizes the boundedness results and sharp upper bounds from Section 2 of
arXiv:2203.03942 for positive non-decreasing solutions $\overline{X}_n = (x_1, \dots, x_n)$
of $\sigma_2(\overline{X}_n) = \sigma_n(\overline{X}_n)$.

## Main declarations

* `prod_init_le_choose_two` and `third_last_le_choose_two`: the upper bounds
  $\prod_{j=1}^{n-2} x_j \leq \binom{n}{2}$ and $x_{n-2} \leq \binom{n}{2}$.
* `solutionSetWith_eq_empty_of_le_two`: emptiness of $S_0(n)$, $S_1(n)$, and $S_2(n)$ for
  $n \geq 3$.
* `two_pow_sub_two_le_choose_two_of_nonempty` and `le_two_add_logb_choose_two`: the bound
  $2^{i-2} \leq \binom{n}{2}$, i.e., $i \leq 2 + \log_2 \binom{n}{2}$, when $S_i(n) \neq \emptyset$.
* `first_eq_one_of_six_le` and `second_eq_one_of_eight_le`: $x_1 = 1$ for $n \geq 6$ and
  $x_1 = x_2 = 1$ for $n \geq 8$.
* `mem_solutionSet_iff_divisors`, `exists_divisors_of_mem_solutionSet`, and `finite_solutionSet`:
  factorization of $(x_{n-1}, x_n)$ via divisors of $f(n, \overline{X}_{n-2})$ and finiteness of
  $S(n)$.
* `esymm_le_of_ge_two`, `esymm_init_le_of_mem_solutionSetWith`, and
  `esymm_init_le_of_mem_solutionSet`: upper bounds on $\sigma_1(\overline{X}_{n-2})$ and
  $\sigma_2(\overline{X}_{n-2})$.
* `common_value_le_and_last_le`: the sharp bounds $\sigma_2(\overline{X}_n) \leq n^2(3n - 5)$
  and $2 x_n \leq n(3n - 5)$.
* `canonical_solution_mem_solutionSetWith_three`, `solutionSet_nonempty`, and
  `eq_canonical_solution_iff_max`: non-emptiness of $S(n)$ via
  $(\overline{1}_{n-3}, 2, n, \frac{1}{2}n(3n-5)) \in S_3(n)$ and uniqueness of the extremal
  solution.

## Source correspondence

* Section 2: Lemma , Lemma ,
  Lemma , Corollary , Theorem ,
  Lemma , Corollary , Theorem , and
  Theorem  (non-emptiness of $S(n)$) in
  `main.tex` (arXiv:2203.03942).
-/

@[expose] public section

namespace Papers.arxiv_2203_03942

open Finset

/-! ### Splitting elementary symmetric polynomials at the last two coordinates -/

private theorem multiset_univ_map_comp_finCongr {m n : ℕ} (h : m = n) (x : Fin n → ℕ) :
    (Finset.univ : Finset (Fin m)).val.map (x ∘ finCongr h) =
      (Finset.univ : Finset (Fin n)).val.map x := by
  subst h
  simp

private theorem esymmTuple_eq_append_last_two {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ) (k : ℕ) :
    esymmTuple x k =
      esymmTuple (appendTuple (initTuple x) ![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩]) k := by
  have hlen : (n - 2) + 2 = n := by omega
  have hcomp : x ∘ finCongr hlen =
      appendTuple (initTuple x) ![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩] := by
    ext j
    by_cases h1 : j.1 < n - 2
    · rw [Function.comp_apply, finCongr_apply]
      change x (Fin.cast hlen j) =
        if h : j.1 < n - 2 then initTuple x ⟨j.1, h⟩
        else (![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩] : Fin 2 → ℕ) ⟨j.1 - (n - 2), by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), initTuple_apply]
      congr 1
    · rw [Function.comp_apply, finCongr_apply]
      change x (Fin.cast hlen j) =
        if h : j.1 < n - 2 then initTuple x ⟨j.1, h⟩
        else (![x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩] : Fin 2 → ℕ) ⟨j.1 - (n - 2), by omega⟩
      rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hj : j.1 - (n - 2) = 0 ∨ j.1 - (n - 2) = 1 := by omega
      rcases hj with h0 | h1'
      · have hidx : (⟨j.1 - (n - 2), by omega⟩ : Fin 2) = 0 := by ext; exact h0
        rw [hidx]; change x (Fin.cast hlen j) = x ⟨n - 2, by omega⟩; congr 1; ext; dsimp; omega
      · have hidx : (⟨j.1 - (n - 2), by omega⟩ : Fin 2) = 1 := by ext; exact h1'
        rw [hidx]; change x (Fin.cast hlen j) = x ⟨n - 1, by omega⟩; congr 1; ext; dsimp; omega
  simp only [esymmTuple_def, ← hcomp, multiset_univ_map_comp_finCongr hlen]

private theorem esymmTuple_pair_one (a b : ℕ) :
    esymmTuple (![a, b] : Fin 2 → ℕ) 1 = a + b := by
  simp [esymmTuple_one, Fin.sum_univ_two]

private theorem esymmTuple_pair_two (a b : ℕ) :
    esymmTuple (![a, b] : Fin 2 → ℕ) 2 = a * b := by
  simp [esymmTuple_self, Fin.prod_univ_two]

private theorem esymmTuple_two_eq_init_add {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ) :
    esymmTuple x 2 =
      esymmTuple (initTuple x) 1 * (x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩) +
        esymmTuple (initTuple x) 2 + x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩ := by
  rw [esymmTuple_eq_append_last_two hn, esymmTuple_append_two, esymmTuple_pair_one,
    esymmTuple_pair_two]

private theorem esymmTuple_self_eq_init_mul {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ) :
    esymmTuple x n =
      esymmTuple (initTuple x) (n - 2) * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) := by
  have hlen : (n - 2) + 2 = n := by omega
  conv_lhs =>
    rw [esymmTuple_eq_append_last_two hn]
    congr
    · skip
    · rw [← hlen]
  rw [esymmTuple_append_add, esymmTuple_pair_two]

/-! ### Initial product bound and small-$i$ emptiness -/

/-- Upper bound: for $n \geq 3$ and $\overline{X}_n \in S(n)$,
$x_1 \cdots x_{n-2} \leq \binom{n}{2}$. -/
theorem prod_init_le_choose_two {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    ∏ j : Fin (n - 2), initTuple x j ≤ n.choose 2 := by
  have h2 : esymmTuple x 2 ≤
      n.choose 2 * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) := by
    rw [esymmTuple_eq_sum_powersetCard]
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        ∏ j ∈ t, x j ≤ x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩ := by
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      rcases Finset.card_eq_two.mp ht.2 with ⟨u, v, huv, rfl⟩
      rw [Finset.prod_pair huv]
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Nat.mul_le_mul (hx.2.1 (show u.1 ≤ n - 2 by omega))
          (hx.2.1 (show v.1 ≤ n - 1 by omega))
      · exact (huv rfl).elim
      · rw [mul_comm]
        exact Nat.mul_le_mul (hx.2.1 (show v.1 ≤ n - 2 by omega))
          (hx.2.1 (show u.1 ≤ n - 1 by omega))
    calc
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ j ∈ t, x j
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
              x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩ := Finset.sum_le_sum hterm
      _ = n.choose 2 * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) := by
          simp [Finset.card_powersetCard]
  have heq : esymmTuple (initTuple x) (n - 2) * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) ≤
      n.choose 2 * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) := by
    rw [← esymmTuple_self_eq_init_mul (by omega), ← hx.2.2]
    exact h2
  rw [← esymmTuple_self]
  exact Nat.le_of_mul_le_mul_right heq (Nat.mul_pos (hx.1 _) (hx.1 _))

/-- Corollary of `prod_init_le_choose_two`: for $n \geq 3$ and
$\overline{X}_n \in S(n)$, $x_{n-2} \leq \binom{n}{2}$. -/
theorem third_last_le_choose_two {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    x ⟨n - 3, by omega⟩ ≤ n.choose 2 := by
  let j₀ : Fin (n - 2) := ⟨n - 3, by omega⟩
  have hle : initTuple x j₀ ≤ ∏ j : Fin (n - 2), initTuple x j :=
    Finset.single_le_prod (fun j _ ↦ hx.1 _) (Finset.mem_univ j₀)
  exact hle.trans (prod_init_le_choose_two hn hx)

/-- Emptiness for small $i$: for $n \geq 3$ and $i \leq 2$,
$S_i(n) = \emptyset$. -/
theorem solutionSetWith_eq_empty_of_le_two {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ 2) :
    solutionSetWith n i = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hinit : initTuple x = onesTuple (n - 2) := by
    ext j
    simp only [initTuple_apply, onesTuple_apply]
    exact hx.2.1 ⟨j.1, by omega⟩ (by dsimp; omega)
  have h2 := esymmTuple_two_eq_init_add (by omega : 2 ≤ n) x
  have hn' := esymmTuple_self_eq_init_mul (by omega : 2 ≤ n) x
  rw [hinit, esymmTuple_onesTuple_one] at h2
  rw [hinit, esymmTuple_onesTuple_self, one_mul] at hn'
  have ha : 0 < x ⟨n - 2, by omega⟩ := hx.1.1 _
  have hb : 0 < x ⟨n - 1, by omega⟩ := hx.1.1 _
  have hmul : x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ ≤
      (n - 2) * (x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have heq := hx.1.2.2
  omega

private theorem exists_solutionSetWith_of_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) : ∃ i, 3 ≤ i ∧ i ≤ n ∧ x ∈ solutionSetWith n i := by
  have hx' := hx
  rw [solutionSet_eq_iUnion, Set.mem_iUnion] at hx'
  rcases hx' with ⟨i, hi⟩
  rw [Set.mem_iUnion, Finset.mem_range] at hi
  rcases hi with ⟨hin, hxi⟩
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hemp := solutionSetWith_eq_empty_of_le_two hn (by omega : i ≤ 2)
    rw [hemp] at hxi
    exact Set.notMem_empty _ hxi
  exact ⟨i, hi3, by omega, hxi⟩

/-- For $n \geq 3$ and $\overline{X}_n \in S(n)$, the product of the first $n - 2$ entries is at
least $2$. -/
theorem two_le_esymmTuple_init_of_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) : 2 ≤ esymmTuple (initTuple x) (n - 2) := by
  rcases exists_solutionSetWith_of_mem_solutionSet hn hx with ⟨i, hi3, hin, hxi⟩
  let j₀ : Fin (n - 2) := ⟨n - 3, by omega⟩
  have h2 : 2 ≤ initTuple x j₀ := hxi.2.2 ⟨n - 3, by omega⟩ (by dsimp; omega)
  have hle : initTuple x j₀ ≤ ∏ j : Fin (n - 2), initTuple x j :=
    Finset.single_le_prod (fun j _ ↦ hx.1 _) (Finset.mem_univ j₀)
  rw [esymmTuple_self]
  exact h2.trans hle

/-! ### Upper bound on the number of entries greater than $1$ -/

/-- Power-of-two bound: if $n \geq 3$, $i \leq n$, and $S_i(n) \neq \emptyset$,
then $2^{i-2} \leq \binom{n}{2}$. -/
theorem two_pow_sub_two_le_choose_two_of_nonempty {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n)
    (hne : (solutionSetWith n i).Nonempty) : 2 ^ (i - 2) ≤ n.choose 2 := by
  rcases hne with ⟨x, hx⟩
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hemp := solutionSetWith_eq_empty_of_le_two hn (by omega : i ≤ 2)
    rw [hemp] at hx
    exact Set.notMem_empty _ hx
  let s : Finset (Fin (n - 2)) :=
    (Finset.univ : Finset (Fin (n - 2))).filter (fun j ↦ n - i ≤ j.1)
  have hscard : s.card = i - 2 := by
    have hset : s = Finset.Ici ⟨n - i, by omega⟩ := by
      ext j; simp [s, Fin.le_def]
    rw [hset, Fin.card_Ici]; dsimp; omega
  have hpow : 2 ^ (i - 2) ≤ ∏ j ∈ s, initTuple x j := by
    calc
      2 ^ (i - 2) = ∏ _ ∈ s, 2 := by rw [Finset.prod_const, hscard]
      _ ≤ ∏ j ∈ s, initTuple x j := by
          refine Finset.prod_le_prod fun j hj ↦ ?_
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hx.2.2 ⟨j.1, by omega⟩ hj
  have hsub : ∏ j ∈ s, initTuple x j ≤ ∏ j : Fin (n - 2), initTuple x j :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ s) (fun j _ _ ↦ hx.1.1 _)
  exact (hpow.trans hsub).trans (prod_init_le_choose_two hn hx.1)

/-- Logarithmic bound: if $n \geq 3$, $i \leq n$, and $S_i(n) \neq \emptyset$,
then $i \leq 2 + \log_2 \binom{n}{2}$. -/
theorem le_two_add_logb_choose_two {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n)
    (hne : (solutionSetWith n i).Nonempty) : (i : ℝ) ≤ 2 + Real.logb 2 (n.choose 2) := by
  have hnat := two_pow_sub_two_le_choose_two_of_nonempty hn hi hne
  have hreal : (2 : ℝ) ^ (i - 2) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hnat
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hsub : (i : ℝ) - 2 ≤ ((i - 2 : ℕ) : ℝ) := by
    rcases le_or_gt 2 i with h2 | h2
    · rw [Nat.cast_sub h2]; norm_num
    · have h0 : i - 2 = 0 := by omega
      rw [h0]; simp; linarith [show (i : ℝ) ≤ 2 by exact_mod_cast le_of_lt h2]
  linarith

private theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))

private theorem choose_two_lt_two_pow_sub_two {n : ℕ} (hn : 6 ≤ n) :
    n.choose 2 < 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2c := two_mul_choose_two k
    have hk1 : 5 ≤ k - 1 := by omega
    have hklt : k < k.choose 2 := by nlinarith
    have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
    omega

private theorem choose_two_lt_two_pow_sub_three {n : ℕ} (hn : 8 ≤ n) :
    n.choose 2 < 2 ^ (n - 3) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2c := two_mul_choose_two k
    have hk1 : 7 ≤ k - 1 := by omega
    have hklt : k < k.choose 2 := by nlinarith
    have hpow : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
      rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ']
    omega

/-- Corollary: for $n \geq 6$ and $\overline{X}_n \in S(n)$, $x_1 = 1$. -/
theorem first_eq_one_of_six_le {n : ℕ} (hn : 6 ≤ n) {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    x ⟨0, by omega⟩ = 1 := by
  rcases exists_solutionSetWith_of_mem_solutionSet (by omega) hx with ⟨i, _, hin, hxi⟩
  have hpow := two_pow_sub_two_le_choose_two_of_nonempty (by omega) hin ⟨x, hxi⟩
  have hlt := choose_two_lt_two_pow_sub_two hn
  have hi_lt : i < n := by
    by_contra hge
    have heq : i = n := by omega
    subst heq; omega
  exact hxi.2.1 ⟨0, by omega⟩ (by dsimp; omega)

/-- Corollary: for $n \geq 8$ and $\overline{X}_n \in S(n)$, $x_2 = 1$. -/
theorem second_eq_one_of_eight_le {n : ℕ} (hn : 8 ≤ n) {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    x ⟨1, by omega⟩ = 1 := by
  rcases exists_solutionSetWith_of_mem_solutionSet (by omega) hx with ⟨i, _, hin, hxi⟩
  have hpow := two_pow_sub_two_le_choose_two_of_nonempty (by omega) hin ⟨x, hxi⟩
  have hlt := choose_two_lt_two_pow_sub_three hn
  have hi_le : i ≤ n - 2 := by
    by_contra hgt
    have hmono : 2 ^ (n - 3) ≤ 2 ^ (i - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hxi.2.1 ⟨1, by omega⟩ (by dsimp; omega)

/-! ### Divisor characterization of $(x_{n-1}, x_n)$ and finiteness of $S(n)$ -/

/-- Positivity of $f(n, \overline{Z}_{n-2})$ when $n \geq 3$ and all entries of $\overline{Z}_{n-2}$
are positive. -/
theorem rhsFactor_pos {n : ℕ} (hn : 3 ≤ n) {z : Fin (n - 2) → ℕ} (hz : ∀ j, 0 < z j) :
    0 < rhsFactor n z := by
  rw [rhsFactor_def, esymmTuple_one]
  have hsum : 0 < ∑ j : Fin (n - 2), z j :=
    Finset.sum_pos (fun j _ ↦ hz j) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  positivity

/-- Positivity of $f(n, \overline{X}_{n-2})$ for $\overline{X}_n \in S(n)$ with $n \geq 3$. -/
theorem rhsFactor_pos_of_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) : 0 < rhsFactor n (initTuple x) :=
  rhsFactor_pos hn (fun _ ↦ hx.1 _)

private theorem divisor_factorization_int {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℕ)
    (hp : 1 ≤ esymmTuple (initTuple x) (n - 2)) :
    (((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ)) *
        ((esymmTuple x n : ℤ) - (esymmTuple x 2 : ℤ)) =
      (((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ) * (x ⟨n - 2, by omega⟩ : ℤ) -
          (esymmTuple (initTuple x) 1 : ℤ)) *
        (((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ) * (x ⟨n - 1, by omega⟩ : ℤ) -
          (esymmTuple (initTuple x) 1 : ℤ)) -
      (rhsFactor n (initTuple x) : ℤ) := by
  have h2 : (esymmTuple x 2 : ℤ) =
      (esymmTuple (initTuple x) 1 : ℤ) *
        ((x ⟨n - 2, by omega⟩ : ℤ) + (x ⟨n - 1, by omega⟩ : ℤ)) +
      (esymmTuple (initTuple x) 2 : ℤ) +
      (x ⟨n - 2, by omega⟩ : ℤ) * (x ⟨n - 1, by omega⟩ : ℤ) := by
    exact_mod_cast esymmTuple_two_eq_init_add (by omega : 2 ≤ n) x
  have hn' : (esymmTuple x n : ℤ) =
      (esymmTuple (initTuple x) (n - 2) : ℤ) *
        ((x ⟨n - 2, by omega⟩ : ℤ) * (x ⟨n - 1, by omega⟩ : ℤ)) := by
    exact_mod_cast esymmTuple_self_eq_init_mul (by omega : 2 ≤ n) x
  have hf : (rhsFactor n (initTuple x) : ℤ) =
      (esymmTuple (initTuple x) 1 : ℤ) ^ 2 +
        (esymmTuple (initTuple x) 2 : ℤ) *
          ((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ) := by
    rw [rhsFactor_def]; push_cast; rfl
  have hp' : (esymmTuple (initTuple x) (n - 2) : ℤ) =
      ((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ) + 1 := by omega
  rw [h2, hn', hf, hp']; ring

/-- Divisor characterization: for $n \geq 3$, $\overline{X}_n \in S(n)$ if and
only if $\overline{X}_n$ is positive and non-decreasing, $\sigma_{n-2}(\overline{X}_{n-2}) \geq 2$,
and there exist positive integers $d_1 \leq d_2$ with $d_1 d_2 = f(n, \overline{X}_{n-2})$ solving
$(\sigma_{n-2}(\overline{X}_{n-2}) - 1) x_{n-1} = \sigma_1(\overline{X}_{n-2}) + d_1$ and
$(\sigma_{n-2}(\overline{X}_{n-2}) - 1) x_n = \sigma_1(\overline{X}_{n-2}) + d_2$. -/
theorem mem_solutionSet_iff_divisors {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℕ) :
    x ∈ solutionSet n ↔
      (∀ j, 0 < x j) ∧ Monotone x ∧ 2 ≤ esymmTuple (initTuple x) (n - 2) ∧
      ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≤ d₂ ∧
        d₁ * d₂ = rhsFactor n (initTuple x) ∧
        x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) =
          esymmTuple (initTuple x) 1 + d₁ ∧
        x ⟨n - 1, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) =
          esymmTuple (initTuple x) 1 + d₂ := by
  constructor
  · intro hx
    have hp := two_le_esymmTuple_init_of_mem_solutionSet hn hx
    refine ⟨hx.1, hx.2.1, hp, ?_⟩
    set p1 : ℤ := ((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ)
    set s₁ : ℤ := (esymmTuple (initTuple x) 1 : ℤ)
    set a : ℤ := (x ⟨n - 2, by omega⟩ : ℤ)
    set b : ℤ := (x ⟨n - 1, by omega⟩ : ℤ)
    let d₁' : ℤ := p1 * a - s₁
    let d₂' : ℤ := p1 * b - s₁
    have hid := divisor_factorization_int hn x (by omega)
    have hdiff : (esymmTuple x n : ℤ) - (esymmTuple x 2 : ℤ) = 0 := by rw [hx.2.2]; ring
    have hprod' : d₁' * d₂' = (rhsFactor n (initTuple x) : ℤ) := by
      have hid' : p1 * ((esymmTuple x n : ℤ) - (esymmTuple x 2 : ℤ)) =
          d₁' * d₂' - (rhsFactor n (initTuple x) : ℤ) := hid
      rw [hdiff, mul_zero] at hid'; linarith
    have hp1_pos : (0 : ℤ) < p1 := by dsimp [p1]; omega
    have ha_pos : (1 : ℤ) ≤ a := by have := hx.1 ⟨n - 2, by omega⟩; dsimp [a]; omega
    have hb_pos : (1 : ℤ) ≤ b := by have := hx.1 ⟨n - 1, by omega⟩; dsimp [b]; omega
    have hab : a ≤ b := by
      have hle : (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := by
        simp [Fin.le_def]; omega
      exact Nat.cast_le.mpr (hx.2.1 hle)
    have hd12_le : d₁' ≤ d₂' := by dsimp [d₁', d₂']; nlinarith
    have hf_le_s1sq : s₁ ^ 2 ≤ (rhsFactor n (initTuple x) : ℤ) := by
      rw [rhsFactor_def]; push_cast
      have hs2 : (0 : ℤ) ≤ (esymmTuple (initTuple x) 2 : ℤ) := Nat.cast_nonneg _
      nlinarith
    have hd1_pos : 0 < d₁' := by
      by_contra hle
      push Not at hle
      have hd2_nonpos : d₂' ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have : d₁' * d₂' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hgt)
        have hfpos : (0 : ℤ) < (rhsFactor n (initTuple x) : ℤ) := by
          exact_mod_cast rhsFactor_pos_of_mem_solutionSet hn hx
        linarith
      have hneg1 : 0 ≤ -d₁' ∧ -d₁' < s₁ := by
        dsimp [d₁'] at hle ⊢; refine ⟨by linarith, by nlinarith⟩
      have hneg2 : 0 ≤ -d₂' ∧ -d₂' < s₁ := by
        dsimp [d₂'] at hd2_nonpos ⊢; refine ⟨by linarith, by nlinarith⟩
      have hlt : (-d₁') * (-d₂') < s₁ ^ 2 := by nlinarith
      have hprod_neg : (-d₁') * (-d₂') = d₁' * d₂' := by ring
      linarith
    have hd2_pos : 0 < d₂' := lt_of_lt_of_le hd1_pos hd12_le
    have hd1_nat : (d₁'.toNat : ℤ) = d₁' := Int.toNat_of_nonneg (le_of_lt hd1_pos)
    have hd2_nat : (d₂'.toNat : ℤ) = d₂' := Int.toNat_of_nonneg (le_of_lt hd2_pos)
    refine ⟨d₁'.toNat, d₂'.toNat, Int.lt_toNat.mpr hd1_pos, Int.lt_toNat.mpr hd2_pos,
      Int.toNat_le_toNat hd12_le, ?_, ?_, ?_⟩
    · have hcast : ((d₁'.toNat * d₂'.toNat : ℕ) : ℤ) = (rhsFactor n (initTuple x) : ℤ) := by
        push_cast; rw [hd1_nat, hd2_nat]; exact hprod'
      exact_mod_cast hcast
    · have hcast : ((x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℤ) =
          ((esymmTuple (initTuple x) 1 + d₁'.toNat : ℕ) : ℤ) := by
        push_cast; rw [hd1_nat]; dsimp [d₁', p1, s₁, a]; ring
      exact_mod_cast hcast
    · have hcast : ((x ⟨n - 1, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℤ) =
          ((esymmTuple (initTuple x) 1 + d₂'.toNat : ℕ) : ℤ) := by
        push_cast; rw [hd2_nat]; dsimp [d₂', p1, s₁, b]; ring
      exact_mod_cast hcast
  · rintro ⟨hpos, hmono, hp, d₁, d₂, _, _, _, hprod, heq1, heq2⟩
    refine ⟨hpos, hmono, ?_⟩
    have hid := divisor_factorization_int hn x (by omega)
    have heq1' : (((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ) *
        (x ⟨n - 2, by omega⟩ : ℤ) - (esymmTuple (initTuple x) 1 : ℤ)) = (d₁ : ℤ) := by
      have : ((x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℤ) =
          ((esymmTuple (initTuple x) 1 + d₁ : ℕ) : ℤ) := by exact_mod_cast heq1
      push_cast at this; linarith
    have heq2' : (((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ) *
        (x ⟨n - 1, by omega⟩ : ℤ) - (esymmTuple (initTuple x) 1 : ℤ)) = (d₂ : ℤ) := by
      have : ((x ⟨n - 1, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℤ) =
          ((esymmTuple (initTuple x) 1 + d₂ : ℕ) : ℤ) := by exact_mod_cast heq2
      push_cast at this; linarith
    have hprod' : (d₁ : ℤ) * (d₂ : ℤ) = (rhsFactor n (initTuple x) : ℤ) := by exact_mod_cast hprod
    rw [heq1', heq2', hprod', sub_self] at hid
    have hp1 : (((esymmTuple (initTuple x) (n - 2) - 1 : ℕ) : ℤ)) ≠ 0 := by omega
    have hdiff : (esymmTuple x n : ℤ) - (esymmTuple x 2 : ℤ) = 0 :=
      (mul_eq_zero.mp hid).resolve_left hp1
    omega

/-- Existence of positive divisors $d_1 \leq d_2$ of $f(n, \overline{X}_{n-2})$ determining
$x_{n-1}$ and $x_n$. -/
theorem exists_divisors_of_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≤ d₂ ∧
      d₁ * d₂ = rhsFactor n (initTuple x) ∧
      x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) =
        esymmTuple (initTuple x) 1 + d₁ ∧
      x ⟨n - 1, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) =
        esymmTuple (initTuple x) 1 + d₂ :=
  ((mem_solutionSet_iff_divisors hn x).mp hx).2.2.2

/-- Finiteness of $S(n)$ for each $n \geq 3$ (Remark after Theorem ). -/
theorem finite_solutionSet {n : ℕ} (hn : 3 ≤ n) : (solutionSet n).Finite := by
  let M : ℕ := n.choose 2
  let B : ℕ := M + (n - 2) * M + ((n - 2) * M) ^ 2 + (n - 2).choose 2 * M ^ 2 * M ^ (n - 2)
  have hsub : solutionSet n ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Iic B) := by
    intro x hx j _
    rw [Set.mem_Iic]
    have hprod : ∏ j : Fin (n - 2), initTuple x j ≤ M := prod_init_le_choose_two hn hx
    have hinit_le : ∀ j : Fin (n - 2), initTuple x j ≤ M := fun j ↦
      (Finset.single_le_prod (fun _ _ ↦ hx.1 _) (Finset.mem_univ j)).trans hprod
    rcases exists_divisors_of_mem_solutionSet hn hx with
      ⟨d₁, d₂, hd₁, hd₂, _, hdprod, heq1, heq2⟩
    have hp := two_le_esymmTuple_init_of_mem_solutionSet hn hx
    have hs1 : esymmTuple (initTuple x) 1 ≤ (n - 2) * M := by
      rw [esymmTuple_one]
      calc
        ∑ j : Fin (n - 2), initTuple x j ≤ ∑ _ : Fin (n - 2), M :=
          Finset.sum_le_sum fun j _ ↦ hinit_le j
        _ = (n - 2) * M := by simp
    have hs2 : esymmTuple (initTuple x) 2 ≤ (n - 2).choose 2 * M ^ 2 := by
      rw [esymmTuple_eq_sum_powersetCard]
      calc
        ∑ t ∈ (Finset.univ : Finset (Fin (n - 2))).powersetCard 2, ∏ j ∈ t, initTuple x j
            ≤ ∑ t ∈ (Finset.univ : Finset (Fin (n - 2))).powersetCard 2, ∏ _ ∈ t, M :=
          Finset.sum_le_sum fun t _ ↦ Finset.prod_le_prod fun j _ ↦ hinit_le j
        _ = ∑ _ ∈ (Finset.univ : Finset (Fin (n - 2))).powersetCard 2, M ^ 2 :=
          Finset.sum_congr rfl fun t ht ↦ by
            rw [Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
        _ = (n - 2).choose 2 * M ^ 2 := by simp [Finset.card_powersetCard]
    have hsn2 : esymmTuple (initTuple x) (n - 2) ≤ M ^ (n - 2) := by
      rw [esymmTuple_self]
      calc
        ∏ j : Fin (n - 2), initTuple x j ≤ ∏ _ : Fin (n - 2), M :=
          Finset.prod_le_prod fun j _ ↦ hinit_le j
        _ = M ^ (n - 2) := by simp
    have hf : rhsFactor n (initTuple x) ≤
        ((n - 2) * M) ^ 2 + (n - 2).choose 2 * M ^ 2 * M ^ (n - 2) := by
      rw [rhsFactor_def]
      exact Nat.add_le_add (Nat.pow_le_pow_left hs1 2)
        (Nat.mul_le_mul hs2 (Nat.sub_le_of_le_add (hsn2.trans (Nat.le_add_right _ _))))
    have hd1_le : d₁ ≤ rhsFactor n (initTuple x) := by
      calc
        d₁ = d₁ * 1 := (mul_one d₁).symm
        _ ≤ d₁ * d₂ := Nat.mul_le_mul_left d₁ hd₂
        _ = rhsFactor n (initTuple x) := hdprod
    have hd2_le : d₂ ≤ rhsFactor n (initTuple x) := by
      calc
        d₂ = 1 * d₂ := (one_mul d₂).symm
        _ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ hd₁
        _ = rhsFactor n (initTuple x) := hdprod
    have ha_le : x ⟨n - 2, by omega⟩ ≤ B := by
      have hmul : x ⟨n - 2, by omega⟩ ≤
          x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp [B]; omega
    have hb_le : x ⟨n - 1, by omega⟩ ≤ B := by
      have hmul : x ⟨n - 1, by omega⟩ ≤
          x ⟨n - 1, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp [B]; omega
    by_cases hj : j.1 < n - 2
    · have hj_eq : (⟨(⟨j.1, hj⟩ : Fin (n - 2)).1, by omega⟩ : Fin n) = j := by ext; rfl
      have := hinit_le ⟨j.1, hj⟩
      rw [initTuple_apply, hj_eq] at this
      dsimp [B]; omega
    · have hj' : j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
        have : j.1 = n - 2 ∨ j.1 = n - 1 := by omega
        rcases this with h0 | h1
        · left; ext; exact h0
        · right; ext; exact h1
      rcases hj' with h0 | h1
      · rw [h0]; exact ha_le
      · rw [h1]; exact hb_le
  have hpi : (Set.pi Set.univ (fun _ : Fin n ↦ Set.Iic B)).Finite :=
    (Set.Finite.pi' fun _ ↦ Set.finite_Iic B).subset fun _ hf i ↦ hf i trivial
  exact hpi.subset hsub

/-! ### Upper bounds on $\sigma_1(\overline{X}_{n-2})$ and $\sigma_2(\overline{X}_{n-2})$ -/

/-- Upper bounds on $\sigma_1(\overline{Y}_{i-2})$ and $\sigma_2(\overline{Y}_{i-2})$ for tuples
with entries $\geq 2$. -/
theorem esymm_le_of_ge_two {i : ℕ} (hi : 3 ≤ i) {y : Fin (i - 2) → ℕ} (hy : ∀ j, 2 ≤ y j) :
    2 ^ (i - 3) * esymmTuple y 1 ≤ (i - 2) * esymmTuple y (i - 2) ∧
      2 ^ (i - 3) * esymmTuple y 2 ≤ (i - 2) * (i - 3) * esymmTuple y (i - 2) := by
  constructor
  · rw [esymmTuple_one, esymmTuple_self, Finset.mul_sum]
    calc
      ∑ k : Fin (i - 2), 2 ^ (i - 3) * y k
          ≤ ∑ _ : Fin (i - 2), ∏ j : Fin (i - 2), y j := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hmul := Finset.mul_prod_erase Finset.univ y (Finset.mem_univ k)
            have hcard : (Finset.univ.erase k : Finset (Fin (i - 2))).card = i - 3 := by
              simp only [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
                Fintype.card_fin]
              omega
            have hpow : 2 ^ (i - 3) ≤ ∏ j ∈ Finset.univ.erase k, y j := by
              calc
                2 ^ (i - 3) = ∏ _ ∈ Finset.univ.erase k, 2 := by rw [Finset.prod_const, hcard]
                _ ≤ ∏ j ∈ Finset.univ.erase k, y j :=
                  Finset.prod_le_prod fun j _ ↦ hy j
            rw [← hmul, mul_comm (y k)]
            exact Nat.mul_le_mul_right (y k) hpow
      _ = (i - 2) * ∏ j : Fin (i - 2), y j := by simp
  · rcases eq_or_lt_of_le hi with rfl | hi4
    · rw [esymmTuple_of_lt _ (by omega)]; simp
    · rw [esymmTuple_eq_sum_powersetCard, esymmTuple_self]
      have hpow_split : 2 ^ (i - 3) = 2 * 2 ^ (i - 4) := by
        rw [show i - 3 = (i - 4) + 1 by omega, pow_succ']
      rw [hpow_split, mul_assoc, Finset.mul_sum]
      have hterm : ∀ t ∈ (Finset.univ : Finset (Fin (i - 2))).powersetCard 2,
          2 ^ (i - 4) * ∏ j ∈ t, y j ≤ ∏ j : Fin (i - 2), y j := by
        intro t ht
        rw [Finset.mem_powersetCard] at ht
        have hsdiff := Finset.prod_sdiff (f := y) ht.1
        have hcard : (Finset.univ \ t : Finset (Fin (i - 2))).card = i - 4 := by
          rw [Finset.card_sdiff_of_subset ht.1, Finset.card_univ, Fintype.card_fin, ht.2]; omega
        have hpow : 2 ^ (i - 4) ≤ ∏ j ∈ Finset.univ \ t, y j := by
          calc
            2 ^ (i - 4) = ∏ _ ∈ Finset.univ \ t, 2 := by rw [Finset.prod_const, hcard]
            _ ≤ ∏ j ∈ Finset.univ \ t, y j :=
              Finset.prod_le_prod fun j _ ↦ hy j
        rw [← hsdiff]
        exact Nat.mul_le_mul_right _ hpow
      have hsum : ∑ t ∈ (Finset.univ : Finset (Fin (i - 2))).powersetCard 2,
          2 ^ (i - 4) * ∏ j ∈ t, y j ≤ (i - 2).choose 2 * ∏ j : Fin (i - 2), y j := by
        calc
          ∑ t ∈ (Finset.univ : Finset (Fin (i - 2))).powersetCard 2,
              2 ^ (i - 4) * ∏ j ∈ t, y j
              ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (i - 2))).powersetCard 2,
                  ∏ j : Fin (i - 2), y j := Finset.sum_le_sum hterm
          _ = (i - 2).choose 2 * ∏ j : Fin (i - 2), y j := by simp [Finset.card_powersetCard]
      have h2c : 2 * (i - 2).choose 2 = (i - 2) * (i - 3) := by
        rw [two_mul_choose_two, show i - 2 - 1 = i - 3 by omega]
      calc
        2 * ∑ t ∈ (Finset.univ : Finset (Fin (i - 2))).powersetCard 2,
            2 ^ (i - 4) * ∏ j ∈ t, y j
            ≤ 2 * ((i - 2).choose 2 * ∏ j : Fin (i - 2), y j) := Nat.mul_le_mul_left 2 hsum
        _ = (2 * (i - 2).choose 2) * ∏ j : Fin (i - 2), y j := by ring
        _ = (i - 2) * (i - 3) * ∏ j : Fin (i - 2), y j := by rw [h2c]

/-- Cleared-denominator inequalities (`\eqref{6}`) and (`\eqref{7}`) from Corollary
 for $\overline{X}_n \in S_i(n)$. -/
theorem esymm_init_le_of_mem_solutionSetWith {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n)
    {x : Fin n → ℕ} (hx : x ∈ solutionSetWith n i) :
    2 ^ (i - 3) * esymmTuple (initTuple x) 1 ≤
        2 ^ (i - 3) * (n - i) + (i - 2) * esymmTuple (initTuple x) (n - 2) ∧
      2 ^ (i - 3) * esymmTuple (initTuple x) 2 ≤
        2 ^ (i - 3) * (n - i).choose 2 +
          (i - 2) * (n - 3) * esymmTuple (initTuple x) (n - 2) := by
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hemp := solutionSetWith_eq_empty_of_le_two hn (by omega : i ≤ 2)
    rw [hemp] at hx; exact Set.notMem_empty _ hx
  let y : Fin (i - 2) → ℕ := fun j ↦ x ⟨(n - i) + j.1, by omega⟩
  have hy : ∀ j, 2 ≤ y j := fun j ↦ hx.2.2 ⟨(n - i) + j.1, by omega⟩ (by dsimp; omega)
  have hinit : initTuple x = onesPrefix (n - 2) (i - 2) y := by
    ext j
    rw [initTuple_apply]
    by_cases hj : j.1 < (n - 2) - (i - 2)
    · rw [onesPrefix_apply_of_lt _ hj]
      exact hx.2.1 ⟨j.1, by omega⟩ (by dsimp; omega)
    · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]
      dsimp [y]; congr 1; ext; dsimp; omega
  have hsub_len : i - 2 ≤ n - 2 := by omega
  have hsub_eq : (n - 2) - (i - 2) = n - i := by omega
  have hs1 : esymmTuple (initTuple x) 1 = (n - i) + esymmTuple y 1 := by
    rw [hinit, esymmTuple_onesPrefix_one hsub_len, hsub_eq]
  have hs2 : esymmTuple (initTuple x) 2 =
      (n - i).choose 2 + (n - i) * esymmTuple y 1 + esymmTuple y 2 := by
    rw [hinit, esymmTuple_onesPrefix_two hsub_len, hsub_eq]
  have hsn2 : esymmTuple (initTuple x) (n - 2) = esymmTuple y (i - 2) := by
    rw [hinit, esymmTuple_onesPrefix_self hsub_len]
  rcases esymm_le_of_ge_two hi3 hy with ⟨hest1, hest2⟩
  constructor
  · rw [hs1, hsn2, Nat.mul_add]; exact Nat.add_le_add_left hest1 _
  · rw [hs2, hsn2, Nat.mul_add, Nat.mul_add]
    have hmid : 2 ^ (i - 3) * ((n - i) * esymmTuple y 1) ≤
        (n - i) * ((i - 2) * esymmTuple y (i - 2)) := by
      calc
        2 ^ (i - 3) * ((n - i) * esymmTuple y 1) =
            (n - i) * (2 ^ (i - 3) * esymmTuple y 1) := by ring
        _ ≤ (n - i) * ((i - 2) * esymmTuple y (i - 2)) := Nat.mul_le_mul_left _ hest1
    have hcoeff : (n - i) * ((i - 2) * esymmTuple y (i - 2)) +
        (i - 2) * (i - 3) * esymmTuple y (i - 2) =
        (i - 2) * (n - 3) * esymmTuple y (i - 2) := by
      have hsum : (n - i) + (i - 3) = n - 3 := by omega
      calc
        (n - i) * ((i - 2) * esymmTuple y (i - 2)) + (i - 2) * (i - 3) * esymmTuple y (i - 2)
            = (i - 2) * ((n - i) + (i - 3)) * esymmTuple y (i - 2) := by ring
        _ = (i - 2) * (n - 3) * esymmTuple y (i - 2) := by rw [hsum]
    omega

private theorem sub_two_le_two_pow_sub_three {k : ℕ} (hk : 3 ≤ k) : k - 2 ≤ 2 ^ (k - 3) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [show d + 3 - 2 = d + 1 by omega, show d + 3 - 3 = d by omega]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ']; have := Nat.one_le_two_pow (n := d); omega

/-- Uniform upper bounds (`\eqref{sigma1bound}`) and (`\eqref{sigma2bound}`) from Corollary
 for any $\overline{X}_n \in S(n)$ with $n \geq 3$. -/
theorem esymm_init_le_of_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    esymmTuple (initTuple x) 1 ≤ (n - 3) + esymmTuple (initTuple x) (n - 2) ∧
      esymmTuple (initTuple x) 2 ≤
        (n - 3).choose 2 + (n - 3) * esymmTuple (initTuple x) (n - 2) := by
  rcases exists_solutionSetWith_of_mem_solutionSet hn hx with ⟨i, hi3, hin, hxi⟩
  rcases esymm_init_le_of_mem_solutionSetWith hn hin hxi with ⟨h1, h2⟩
  have hpow_pos : 0 < 2 ^ (i - 3) := Nat.two_pow_pos (i - 3)
  have hi2_le : i - 2 ≤ 2 ^ (i - 3) := sub_two_le_two_pow_sub_three hi3
  have hni_le : n - i ≤ n - 3 := by omega
  constructor
  · have hstep : 2 ^ (i - 3) * esymmTuple (initTuple x) 1 ≤
        2 ^ (i - 3) * ((n - 3) + esymmTuple (initTuple x) (n - 2)) := by
      calc
        2 ^ (i - 3) * esymmTuple (initTuple x) 1
            ≤ 2 ^ (i - 3) * (n - i) + (i - 2) * esymmTuple (initTuple x) (n - 2) := h1
        _ ≤ 2 ^ (i - 3) * (n - 3) + 2 ^ (i - 3) * esymmTuple (initTuple x) (n - 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hni_le) (Nat.mul_le_mul_right _ hi2_le)
        _ = 2 ^ (i - 3) * ((n - 3) + esymmTuple (initTuple x) (n - 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hpow_pos
  · have hchoose_le : (n - i).choose 2 ≤ (n - 3).choose 2 := Nat.choose_le_choose 2 hni_le
    have hstep : 2 ^ (i - 3) * esymmTuple (initTuple x) 2 ≤
        2 ^ (i - 3) * ((n - 3).choose 2 + (n - 3) * esymmTuple (initTuple x) (n - 2)) := by
      calc
        2 ^ (i - 3) * esymmTuple (initTuple x) 2
            ≤ 2 ^ (i - 3) * (n - i).choose 2 +
                (i - 2) * (n - 3) * esymmTuple (initTuple x) (n - 2) := h2
        _ ≤ 2 ^ (i - 3) * (n - 3).choose 2 +
              2 ^ (i - 3) * (n - 3) * esymmTuple (initTuple x) (n - 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hchoose_le)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi2_le))
        _ = 2 ^ (i - 3) * ((n - 3).choose 2 + (n - 3) * esymmTuple (initTuple x) (n - 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hpow_pos

private theorem cast_choose_two (k : ℕ) : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h2c : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hcast : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast two_mul_choose_two k
      push_cast [Nat.cast_sub hk1] at hcast
      linarith
  linarith

/-- Real-valued inequalities (`\eqref{6}`) and (`\eqref{7}`) from Corollary . -/
theorem esymm_init_real_le_of_mem_solutionSetWith {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n)
    {x : Fin n → ℕ} (hx : x ∈ solutionSetWith n i) :
    (esymmTuple (initTuple x) 1 : ℝ) ≤
        ((n - i : ℕ) : ℝ) +
          ((i - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i - 3) * (esymmTuple (initTuple x) (n - 2) : ℝ) ∧
      (esymmTuple (initTuple x) 2 : ℝ) ≤
        ((n - i : ℕ) : ℝ) * (((n - i : ℕ) : ℝ) - 1) / 2 +
          ((i - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) / (2 : ℝ) ^ (i - 3) *
            (esymmTuple (initTuple x) (n - 2) : ℝ) := by
  rcases esymm_init_le_of_mem_solutionSetWith hn hi hx with ⟨h1, h2⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i - 3) := by positivity
  have h1r : ((2 ^ (i - 3) * esymmTuple (initTuple x) 1 : ℕ) : ℝ) ≤
      ((2 ^ (i - 3) * (n - i) + (i - 2) * esymmTuple (initTuple x) (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2r : ((2 ^ (i - 3) * esymmTuple (initTuple x) 2 : ℕ) : ℝ) ≤
      ((2 ^ (i - 3) * (n - i).choose 2 +
        (i - 2) * (n - 3) * esymmTuple (initTuple x) (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast [cast_choose_two] at h1r h2r
  have hne : (2 : ℝ) ^ (i - 3) ≠ 0 := ne_of_gt hpow_pos
  constructor
  · have hdiv := div_le_div_of_nonneg_right h1r (le_of_lt hpow_pos)
    field_simp [hne] at hdiv ⊢; linarith
  · have hdiv := div_le_div_of_nonneg_right h2r (le_of_lt hpow_pos)
    field_simp [hne] at hdiv ⊢; linarith

/-- Real-valued inequalities (`\eqref{sigma1bound}`) and (`\eqref{sigma2bound}`) from Corollary
. -/
theorem esymm_init_real_le_of_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    (esymmTuple (initTuple x) 1 : ℝ) ≤
        ((n - 3 : ℕ) : ℝ) + (esymmTuple (initTuple x) (n - 2) : ℝ) ∧
      (esymmTuple (initTuple x) 2 : ℝ) ≤
        ((n - 3 : ℕ) : ℝ) * ((n - 4 : ℕ) : ℝ) / 2 +
          ((n - 3 : ℕ) : ℝ) * (esymmTuple (initTuple x) (n - 2) : ℝ) := by
  rcases esymm_init_le_of_mem_solutionSet hn hx with ⟨h1, h2⟩
  have h1r : (esymmTuple (initTuple x) 1 : ℝ) ≤
      ((n - 3 + esymmTuple (initTuple x) (n - 2) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2r : (esymmTuple (initTuple x) 2 : ℝ) ≤
      (((n - 3).choose 2 + (n - 3) * esymmTuple (initTuple x) (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast [cast_choose_two] at h1r h2r
  rcases eq_or_lt_of_le hn with rfl | hn4'
  · have h2_zero : esymmTuple (initTuple x) 2 = 0 := esymmTuple_of_lt _ (by omega)
    refine ⟨?_, ?_⟩
    · norm_num at h1r ⊢
    · rw [h2_zero]; norm_num
  · have hn4 : ((n - 3 : ℕ) : ℝ) - 1 = ((n - 4 : ℕ) : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n - 3)]; congr 1
    rw [hn4] at h2r
    exact ⟨h1r, h2r⟩

/-! ### Sharp upper bounds on $\sigma_2(\overline{X}_n)$ and $x_n$ -/

private theorem two_mul_choose_two_sub (n : ℕ) : 2 * (n - 3).choose 2 = (n - 3) * (n - 4) := by
  rw [two_mul_choose_two, show n - 3 - 1 = n - 4 by omega]

private theorem case_one_poly_b {n p : ℕ} (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hp_le : p ≤ n) :
    2 * (p + n - 3) * (p + n - 2) + ((n - 3) * (n - 4) + 2 * (n - 3) * p) * (p - 1) ≤
      n * (3 * n - 5) * (p - 1) ∧
    (2 * (p + n - 3) * (p + n - 2) + ((n - 3) * (n - 4) + 2 * (n - 3) * p) * (p - 1) =
        n * (3 * n - 5) * (p - 1) → p = 2 ∨ p = n) := by
  have hid :
      ((2 * (p + n - 3) * (p + n - 2) +
          ((n - 3) * (n - 4) + 2 * (n - 3) * p) * (p - 1) : ℕ) : ℤ) +
        2 * ((n : ℤ) - 2) * ((p : ℤ) - 2) * ((n : ℤ) - (p : ℤ)) =
      ((n * (3 * n - 5) * (p - 1) : ℕ) : ℤ) := by
    zify [show 3 ≤ p + n by omega, show 2 ≤ p + n by omega, show 3 ≤ n by omega,
      show 4 ≤ n ∨ n = 3 by omega, show 1 ≤ p by omega, show 5 ≤ 3 * n by omega]
    rcases eq_or_lt_of_le hn with rfl | hn4
    · norm_num; ring
    · have h4 : 4 ≤ n := hn4
      zify [h4]; ring
  have h12 : (0 : ℤ) ≤ 2 * ((n : ℤ) - 2) * ((p : ℤ) - 2) := by
    have : (2 : ℤ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
    nlinarith
  have hnp : (0 : ℤ) ≤ (n : ℤ) - (p : ℤ) := by
    have : (p : ℤ) ≤ n := by exact_mod_cast hp_le
    linarith
  have hnonneg : (0 : ℤ) ≤ 2 * ((n : ℤ) - 2) * ((p : ℤ) - 2) * ((n : ℤ) - (p : ℤ)) :=
    mul_nonneg h12 hnp
  refine ⟨?_, ?_⟩
  · zify [show 3 ≤ p + n by omega, show 2 ≤ p + n by omega, show 3 ≤ n by omega,
      show 1 ≤ p by omega, show 5 ≤ 3 * n by omega] at hid ⊢
    linarith
  · intro heq
    have heqz : ((2 * (p + n - 3) * (p + n - 2) +
        ((n - 3) * (n - 4) + 2 * (n - 3) * p) * (p - 1) : ℕ) : ℤ) =
      ((n * (3 * n - 5) * (p - 1) : ℕ) : ℤ) := by exact_mod_cast heq
    have hzero : 2 * ((n : ℤ) - 2) * ((p : ℤ) - 2) * ((n : ℤ) - (p : ℤ)) = 0 := by linarith
    have hn2_ne : (2 : ℤ) * ((n : ℤ) - 2) ≠ 0 := by
      have : (3 : ℤ) ≤ n := by exact_mod_cast hn
      linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | h2'
      · exact (hn2_ne h1').elim
      · left; omega
    · right; omega

private theorem case_one_poly_p {n p : ℕ} (hp2 : 2 ≤ p) (hp_le : p ≤ n) :
    p * (p + n - 2) ≤ 2 * n * (p - 1) := by
  have hid : ((p * (p + n - 2) : ℕ) : ℤ) + ((p : ℤ) - 2) * ((n : ℤ) - (p : ℤ)) =
      ((2 * n * (p - 1) : ℕ) : ℤ) := by
    zify [show 2 ≤ p + n by omega, show 1 ≤ p by omega]; ring
  have hnonneg : (0 : ℤ) ≤ ((p : ℤ) - 2) * ((n : ℤ) - (p : ℤ)) := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
    have : (p : ℤ) ≤ n := by exact_mod_cast hp_le
    nlinarith
  zify [show 2 ≤ p + n by omega, show 1 ≤ p by omega] at hid ⊢
  linarith

private theorem two_mul_s2_bound {n p s₂ : ℕ}
    (hs2_bound : s₂ ≤ (n - 3).choose 2 + (n - 3) * p) :
    2 * s₂ ≤ (n - 3) * (n - 4) + 2 * (n - 3) * p := by
  have h2c := two_mul_choose_two_sub n
  calc
    2 * s₂ ≤ 2 * ((n - 3).choose 2 + (n - 3) * p) := Nat.mul_le_mul_left 2 hs2_bound
    _ = 2 * (n - 3).choose 2 + 2 * (n - 3) * p := by ring
    _ = (n - 3) * (n - 4) + 2 * (n - 3) * p := by rw [h2c]

private theorem divisors_eq_one_and_f {d₁ d₂ f : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd12 : d₁ ≤ d₂) (hdprod : d₁ * d₂ = f) (hd_sum_eq : d₁ + d₂ = 1 + f) :
    d₁ = 1 ∧ d₂ = f := by
  have hzero : (d₁ - 1) * (d₂ - 1) = 0 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd₁
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hd₂
    rw [← hdprod] at hd_sum_eq
    have hu : Nat.succ 0 + u - 1 = u := by omega
    have hv : Nat.succ 0 + v - 1 = v := by omega
    rw [hu, hv]
    nlinarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · have hd1 : d₁ = 1 := by omega
    rw [hd1, one_mul] at hdprod
    exact ⟨hd1, hdprod⟩
  · have hd2 : d₂ = 1 := by omega
    have hd1 : d₁ = 1 := by omega
    rw [hd1, hd2, one_mul] at hdprod
    exact ⟨hd1, by omega⟩

private theorem case_one_arith {n p s₁ s₂ f a b d₁ d₂ m : ℕ}
    (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hp_le : p ≤ n) (hs1 : 0 < s₁)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd12 : d₁ ≤ d₂) (hf : 0 < f)
    (hdprod : d₁ * d₂ = f) (hf_def : f = s₁ ^ 2 + s₂ * (p - 1))
    (heq1 : a * (p - 1) = s₁ + d₁) (heq2 : b * (p - 1) = s₁ + d₂)
    (hm_eq : m = p * (a * b))
    (hs1_bound : s₁ ≤ (n - 3) + p) (hs2_bound : s₂ ≤ (n - 3).choose 2 + (n - 3) * p) :
    m ≤ n ^ 2 * (3 * n - 5) ∧ 2 * b ≤ n * (3 * n - 5) ∧
      (2 * b = n * (3 * n - 5) → (p = 2 ∨ p = n) ∧ s₁ = (n - 3) + p ∧ a * (p - 1) = s₁ + 1) ∧
      (m = n ^ 2 * (3 * n - 5) → 2 * b = n * (3 * n - 5)) := by
  have hd_sum : d₁ + d₂ ≤ 1 + f := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd₁
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hd₂
    rw [← hdprod]
    nlinarith
  have h2s2 : 2 * s₂ ≤ (n - 3) * (n - 4) + 2 * (n - 3) * p := two_mul_s2_bound hs2_bound
  have hsf : 2 * (s₁ + f) = 2 * s₁ * (s₁ + 1) + (2 * s₂) * (p - 1) := by rw [hf_def]; ring
  have hs1_sq : 2 * s₁ * (s₁ + 1) ≤ 2 * (p + n - 3) * (p + n - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  have hs2_mul : (2 * s₂) * (p - 1) ≤ ((n - 3) * (n - 4) + 2 * (n - 3) * p) * (p - 1) :=
    Nat.mul_le_mul_right _ h2s2
  rcases case_one_poly_b hn hp2 hp_le with ⟨hpoly_b, hpoly_b_eq⟩
  have h2sf : 2 * (s₁ + f) ≤ n * (3 * n - 5) * (p - 1) := by omega
  have hb_mul : 2 * b * (p - 1) ≤ n * (3 * n - 5) * (p - 1) := by
    have h1 : 2 * b * (p - 1) = 2 * (s₁ + d₂) := by
      calc 2 * b * (p - 1) = 2 * (b * (p - 1)) := by ring
        _ = 2 * (s₁ + d₂) := by rw [heq2]
    omega
  have hp1_pos : 0 < p - 1 := by omega
  have hb_bound : 2 * b ≤ n * (3 * n - 5) := Nat.le_of_mul_le_mul_right hb_mul hp1_pos
  have hm_id : (p - 1) ^ 2 * m = p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2) := by
    calc
      (p - 1) ^ 2 * m = (p - 1) ^ 2 * (p * (a * b)) := by rw [hm_eq]
      _ = p * ((a * (p - 1)) * (b * (p - 1))) := by ring
      _ = p * ((s₁ + d₁) * (s₁ + d₂)) := by rw [heq1, heq2]
      _ = p * (d₁ * d₂ + (d₁ + d₂) * s₁ + s₁ ^ 2) := by ring
      _ = p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2) := by rw [hdprod]
  have hm_fac : 2 * (p - 1) ^ 2 * m ≤ (p * (s₁ + 1)) * (2 * (s₁ + f)) := by
    have hle1 : f + (d₁ + d₂) * s₁ + s₁ ^ 2 ≤ (s₁ + 1) * (s₁ + f) := by
      calc
        f + (d₁ + d₂) * s₁ + s₁ ^ 2 ≤ f + (1 + f) * s₁ + s₁ ^ 2 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right s₁ hd_sum) f) _
        _ = (s₁ + 1) * (s₁ + f) := by ring
    calc
      2 * (p - 1) ^ 2 * m = 2 * ((p - 1) ^ 2 * m) := by ring
      _ = 2 * (p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2)) := by rw [hm_id]
      _ ≤ 2 * (p * ((s₁ + 1) * (s₁ + f))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p hle1)
      _ = (p * (s₁ + 1)) * (2 * (s₁ + f)) := by ring
  have hp_s1 : p * (s₁ + 1) ≤ 2 * n * (p - 1) :=
    (Nat.mul_le_mul_left p (by omega : s₁ + 1 ≤ p + n - 2)).trans (case_one_poly_p hp2 hp_le)
  have hm_mul : (2 * (p - 1) ^ 2) * m ≤ (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := by
    calc
      (2 * (p - 1) ^ 2) * m ≤ (p * (s₁ + 1)) * (2 * (s₁ + f)) := hm_fac
      _ ≤ (2 * n * (p - 1)) * (n * (3 * n - 5) * (p - 1)) := Nat.mul_le_mul hp_s1 h2sf
      _ = (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := by ring
  have hm_bound : m ≤ n ^ 2 * (3 * n - 5) :=
    Nat.le_of_mul_le_mul_left hm_mul (by positivity)
  refine ⟨hm_bound, hb_bound, ?_, ?_⟩
  · intro hb_eq
    have heq_mul : 2 * b * (p - 1) = n * (3 * n - 5) * (p - 1) := by rw [hb_eq]
    have hb_eq2 : 2 * (s₁ + d₂) = 2 * b * (p - 1) := by
      calc 2 * (s₁ + d₂) = 2 * (b * (p - 1)) := by rw [heq2]
        _ = 2 * b * (p - 1) := by ring
    have hp_or := hpoly_b_eq (by omega)
    have hd2_eq : d₂ = f := by omega
    have hd1_eq : d₁ = 1 := by
      rw [hd2_eq] at hdprod
      exact Nat.eq_of_mul_eq_mul_right hf (by simpa using hdprod)
    have hs1_eq : s₁ = (n - 3) + p := by
      by_contra hne
      have hs1_sq_lt : 2 * s₁ * (s₁ + 1) < 2 * (p + n - 3) * (p + n - 2) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
      have hlt_sf : 2 * (s₁ + f) < n * (3 * n - 5) * (p - 1) := by
        calc
          2 * (s₁ + f) = 2 * s₁ * (s₁ + 1) + (2 * s₂) * (p - 1) := hsf
          _ < 2 * (p + n - 3) * (p + n - 2) +
                ((n - 3) * (n - 4) + 2 * (n - 3) * p) * (p - 1) :=
              Nat.add_lt_add_of_lt_of_le hs1_sq_lt hs2_mul
          _ ≤ n * (3 * n - 5) * (p - 1) := hpoly_b
      omega
    exact ⟨hp_or, hs1_eq, by rw [heq1, hd1_eq]⟩
  · intro hm_eq
    have hring : (2 * n * (p - 1)) * (n * (3 * n - 5) * (p - 1)) =
        (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := by ring
    have hsf_eq : 2 * (s₁ + f) = n * (3 * n - 5) * (p - 1) := by
      by_contra hne
      have hlt' : (2 * (p - 1) ^ 2) * m < (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := by
        calc
          (2 * (p - 1) ^ 2) * m ≤ (p * (s₁ + 1)) * (2 * (s₁ + f)) := hm_fac
          _ < (2 * n * (p - 1)) * (n * (3 * n - 5) * (p - 1)) :=
              Nat.mul_lt_mul_of_le_of_lt hp_s1 (lt_of_le_of_ne h2sf hne) (by positivity)
          _ = (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := hring
      rw [hm_eq] at hlt'
      exact lt_irrefl _ hlt'
    have hd_sum_eq : d₁ + d₂ = 1 + f := by
      by_contra hne
      have hlt1 : f + (d₁ + d₂) * s₁ + s₁ ^ 2 < (s₁ + 1) * (s₁ + f) := by
        have hmul_lt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hd_sum hne) hs1
        calc
          f + (d₁ + d₂) * s₁ + s₁ ^ 2 < f + (1 + f) * s₁ + s₁ ^ 2 :=
            Nat.add_lt_add_right (Nat.add_lt_add_left hmul_lt f) _
          _ = (s₁ + 1) * (s₁ + f) := by ring
      have hlt2 : (2 * (p - 1) ^ 2) * m < (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := by
        calc
          (2 * (p - 1) ^ 2) * m = 2 * ((p - 1) ^ 2 * m) := by ring
          _ = 2 * (p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2)) := by rw [hm_id]
          _ < 2 * (p * ((s₁ + 1) * (s₁ + f))) :=
              (Nat.mul_lt_mul_left (by omega)).mpr ((Nat.mul_lt_mul_left (by omega)).mpr hlt1)
          _ = (p * (s₁ + 1)) * (2 * (s₁ + f)) := by ring
          _ ≤ (2 * n * (p - 1)) * (n * (3 * n - 5) * (p - 1)) := Nat.mul_le_mul hp_s1 h2sf
          _ = (2 * (p - 1) ^ 2) * (n ^ 2 * (3 * n - 5)) := hring
      rw [hm_eq] at hlt2
      exact lt_irrefl _ hlt2
    have hd2_eq : d₂ = f := (divisors_eq_one_and_f hd₁ hd₂ hd12 hdprod hd_sum_eq).2
    have hmul : 2 * b * (p - 1) = n * (3 * n - 5) * (p - 1) := by
      calc 2 * b * (p - 1) = 2 * (b * (p - 1)) := by ring
        _ = 2 * (s₁ + d₂) := by rw [heq2]
        _ = 2 * (s₁ + f) := by rw [hd2_eq]
        _ = n * (3 * n - 5) * (p - 1) := hsf_eq
    exact Nat.eq_of_mul_eq_mul_right hp1_pos hmul

private theorem mainbound_case_two_poly {n d : ℕ} (hn : 4 ≤ n) (hd_lo : 2 ≤ d)
    (hd_hi : 2 * d ≤ (n - 1) * (n - 2)) :
    (n - 1 + d) * ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d) <
      d * (n ^ 2 * (3 * n - 5)) := by
  zify [show 3 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 5 ≤ 3 * n by omega]
  set nz : ℤ := (n : ℤ)
  set dz : ℤ := (d : ℤ)
  set D : ℤ := (nz - 1) * (nz - 2)
  have hn4 : (4 : ℤ) ≤ nz := by dsimp [nz]; exact_mod_cast hn
  have hdz2 : (2 : ℤ) ≤ dz := by dsimp [dz]; exact_mod_cast hd_lo
  have h2d : 2 * dz ≤ D := by
    have : ((2 * d : ℕ) : ℤ) ≤ (((n - 1) * (n - 2) : ℕ) : ℤ) := by exact_mod_cast hd_hi
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega] at this
    exact this
  have hdz_le_D : dz ≤ D := by linarith
  have hD_ge6 : (6 : ℤ) ≤ D := by dsimp [D]; nlinarith
  set A : ℤ := nz * (nz - 3) + 2 * (nz - 1) ^ 2
  set B : ℤ := 2 * (nz - 1)
  have hB_pos : (0 : ℤ) < B := by dsimp [B]; linarith
  have hconv :
      (D - 2) * (2 * D * ((nz - 1 + dz) * (A + B * dz))) ≤
        2 * D * (D - dz) * ((nz + 1) * (A + 2 * B)) +
          2 * D * (dz - 2) * ((nz - 1 + D) * (A + B * D)) := by
    have hid :
        2 * D * (D - dz) * ((nz + 1) * (A + 2 * B)) +
          2 * D * (dz - 2) * ((nz - 1 + D) * (A + B * D)) -
          (D - 2) * (2 * D * ((nz - 1 + dz) * (A + B * dz))) =
        2 * D * (D - 2) * (dz - 2) * (D - dz) * B := by ring
    have h1 : (0 : ℤ) ≤ 2 * D * (D - 2) := by nlinarith
    have h2 : (0 : ℤ) ≤ (dz - 2) * (D - dz) := mul_nonneg (by linarith) (by linarith)
    have hnonneg : (0 : ℤ) ≤ 2 * D * (D - 2) * (dz - 2) * (D - dz) * B := by
      have h12 : (0 : ℤ) ≤ 2 * D * (D - 2) * (dz - 2) * (D - dz) := by
        calc
          (0 : ℤ) ≤ (2 * D * (D - 2)) * ((dz - 2) * (D - dz)) := mul_nonneg h1 h2
          _ = 2 * D * (D - 2) * (dz - 2) * (D - dz) := by ring
      exact mul_nonneg h12 (le_of_lt hB_pos)
    linarith
  have h_end2 : (nz + 1) * (A + 2 * B) < 2 * (nz ^ 2 * (3 * nz - 5)) := by
    have hid : 2 * (nz ^ 2 * (3 * nz - 5)) - (nz + 1) * (A + 2 * B) =
        (nz - 4) * (3 * nz ^ 2 + 2 * nz + 13) + 54 := by dsimp [A, B]; ring
    nlinarith
  have h_endD : (nz - 1 + D) * (A + B * D) < D * (nz ^ 2 * (3 * nz - 5)) := by
    have hfac1 : nz - 1 + D = (nz - 1) ^ 2 := by dsimp [D]; ring
    have hfac2 : A + B * D = (nz - 2) * (2 * nz ^ 2 - nz + 1) := by dsimp [A, B, D]; ring
    rw [hfac1, hfac2]
    have hdiff : D * (nz ^ 2 * (3 * nz - 5)) - (nz - 1) ^ 2 * ((nz - 2) * (2 * nz ^ 2 - nz + 1)) =
        (nz - 1) * (nz - 2) * ((nz - 3) * (nz ^ 2 + nz + 1) + 4) := by dsimp [D]; ring
    have hpos : (0 : ℤ) < (nz - 1) * (nz - 2) * ((nz - 3) * (nz ^ 2 + nz + 1) + 4) := by
      have : (0 : ℤ) < nz - 1 := by linarith
      have : (0 : ℤ) < nz - 2 := by linarith
      have : (0 : ℤ) < nz - 3 := by linarith
      positivity
    dsimp [D] at hdiff ⊢; linarith
  have h_comb :
      2 * D * (D - dz) * ((nz + 1) * (A + 2 * B)) +
        2 * D * (dz - 2) * ((nz - 1 + D) * (A + B * D)) <
      (D - 2) * (2 * D * (dz * (nz ^ 2 * (3 * nz - 5)))) := by
    set M : ℤ := nz ^ 2 * (3 * nz - 5)
    have h1 : 2 * D * (D - dz) * ((nz + 1) * (A + 2 * B)) ≤
        2 * D * (D - dz) * (2 * M) :=
      mul_le_mul_of_nonneg_left (le_of_lt h_end2) (mul_nonneg (by linarith) (by linarith))
    have h2 : 2 * D * (dz - 2) * ((nz - 1 + D) * (A + B * D)) ≤
        2 * D * (dz - 2) * (D * M) :=
      mul_le_mul_of_nonneg_left (le_of_lt h_endD) (mul_nonneg (by linarith) (by linarith))
    have hsum_id : 2 * D * (D - dz) * (2 * M) + 2 * D * (dz - 2) * (D * M) =
        (D - 2) * (2 * D * (dz * M)) := by ring
    have hstrict_term :
        2 * D * (D - dz) * ((nz + 1) * (A + 2 * B)) +
          2 * D * (dz - 2) * ((nz - 1 + D) * (A + B * D)) <
        2 * D * (D - dz) * (2 * M) + 2 * D * (dz - 2) * (D * M) := by
      rcases eq_or_lt_of_le hdz2 with hdz_eq2 | hdz_gt2
      · have hpos_w : (0 : ℤ) < 2 * D * (D - dz) := mul_pos (by linarith) (by linarith)
        have := mul_lt_mul_of_pos_left h_end2 hpos_w
        linarith
      · have hpos_w : (0 : ℤ) < 2 * D * (dz - 2) := mul_pos (by linarith) (by linarith)
        have := mul_lt_mul_of_pos_left h_endD hpos_w
        linarith
    linarith
  have hstrict : (D - 2) * (2 * D) * ((nz - 1 + dz) * (A + B * dz)) <
      (D - 2) * (2 * D) * (dz * (nz ^ 2 * (3 * nz - 5))) := by
    have hl : (D - 2) * (2 * D) * ((nz - 1 + dz) * (A + B * dz)) =
        (D - 2) * (2 * D * ((nz - 1 + dz) * (A + B * dz))) := by ring
    have hr : (D - 2) * (2 * D) * (dz * (nz ^ 2 * (3 * nz - 5))) =
        (D - 2) * (2 * D * (dz * (nz ^ 2 * (3 * nz - 5)))) := by ring
    rw [hl, hr]
    exact lt_of_le_of_lt hconv h_comb
  have hfac_pos : (0 : ℤ) < (D - 2) * (2 * D) := by
    have : (0 : ℤ) < D - 2 := by linarith
    positivity
  exact lt_of_mul_lt_mul_left hstrict (le_of_lt hfac_pos)

private theorem case_two_linear_bound {n p s₁ s₂ d₁₀ : ℕ} (hn : 4 ≤ n)
    (hd10_eq : d₁₀ + n = p + 1) (hs1_bound : s₁ ≤ (n - 3) + p)
    (hs2_bound : s₂ ≤ (n - 3).choose 2 + (n - 3) * p) :
    4 * s₁ + 2 * s₂ ≤ (n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀ := by
  have h2s2 := two_mul_s2_bound hs2_bound
  zify [show 3 ≤ n by omega, show 4 ≤ n by omega, show 1 ≤ n by omega] at hd10_eq ⊢
  have hs1z : (s₁ : ℤ) ≤ ((n : ℤ) - 3) + (p : ℤ) := by
    have h : ((s₁ : ℕ) : ℤ) ≤ (((n - 3) + p : ℕ) : ℤ) := by exact_mod_cast hs1_bound
    push_cast [show 3 ≤ n by omega] at h; exact h
  have h2s2z : (2 * s₂ : ℤ) ≤ ((n : ℤ) - 3) * ((n : ℤ) - 4) + 2 * ((n : ℤ) - 3) * (p : ℤ) := by
    have h : ((2 * s₂ : ℕ) : ℤ) ≤ (((n - 3) * (n - 4) + 2 * (n - 3) * p : ℕ) : ℤ) := by
      exact_mod_cast h2s2
    push_cast [show 3 ≤ n by omega, show 4 ≤ n by omega] at h; exact h
  have hid :
      ((n : ℤ) * ((n : ℤ) - 3) + 2 * ((n : ℤ) - 1) ^ 2) + 2 * ((n : ℤ) - 1) * (d₁₀ : ℤ) -
        (4 * (((n : ℤ) - 3) + (p : ℤ)) +
          (((n : ℤ) - 3) * ((n : ℤ) - 4) + 2 * ((n : ℤ) - 3) * (p : ℤ))) =
      2 * ((n : ℤ) - 1) * ((d₁₀ : ℤ) + (n : ℤ) - ((p : ℤ) + 1)) := by ring
  have hzero : (2 : ℤ) * ((n : ℤ) - 1) * ((d₁₀ : ℤ) + (n : ℤ) - ((p : ℤ) + 1)) = 0 := by
    rw [show (d₁₀ : ℤ) + (n : ℤ) - ((p : ℤ) + 1) = 0 by linarith, mul_zero]
  linarith

private theorem case_two_arith {n p s₁ s₂ f a b d₁ d₂ m : ℕ}
    (hn : 3 ≤ n) (hp_ge : n + 1 ≤ p) (hp_choose : p ≤ n.choose 2) (ha2 : 2 ≤ a)
    (hd12 : d₁ ≤ d₂) (hdprod : d₁ * d₂ = f) (hf_def : f = s₁ ^ 2 + s₂ * (p - 1))
    (heq1 : a * (p - 1) = s₁ + d₁) (heq2 : b * (p - 1) = s₁ + d₂)
    (hm_eq : m = p * (a * b))
    (hs1_bound : s₁ ≤ (n - 3) + p) (hs2_bound : s₂ ≤ (n - 3).choose 2 + (n - 3) * p) :
    m < n ^ 2 * (3 * n - 5) ∧ 2 * b < n * (3 * n - 5) := by
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have hn3 : n = 3 := by omega
    subst hn3; norm_num [Nat.choose] at hp_choose; omega
  let d₁₀ : ℕ := p - n + 1
  have hd10_ge : 2 ≤ d₁₀ := by dsimp [d₁₀]; omega
  have hd10_le_d1 : d₁₀ ≤ d₁ := by
    have ha_mul : 2 * (p - 1) ≤ a * (p - 1) := Nat.mul_le_mul_right _ ha2
    dsimp [d₁₀]; omega
  have hd10_le_d2 : d₁₀ ≤ d₂ := hd10_le_d1.trans hd12
  have hd10_d2 : d₁₀ * d₂ ≤ f :=
    (Nat.mul_le_mul_right d₂ hd10_le_d1).trans (le_of_eq hdprod)
  have hd10_sum : d₁₀ * (d₁ + d₂) ≤ f + d₁₀ ^ 2 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd10_le_d1
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hd10_le_d2
    rw [← hdprod]
    nlinarith
  have hs1_d10 : s₁ + d₁₀ ≤ 2 * (p - 1) := by dsimp [d₁₀]; omega
  have h_d10s1_f : 2 * (d₁₀ * s₁ + f) ≤
      ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) * (p - 1) := by
    have h2 : 2 * (d₁₀ * s₁ + f) = 2 * s₁ * (s₁ + d₁₀) + (2 * s₂) * (p - 1) := by rw [hf_def]; ring
    have h3 : 2 * s₁ * (s₁ + d₁₀) ≤ (4 * s₁) * (p - 1) := by
      calc 2 * s₁ * (s₁ + d₁₀) ≤ 2 * s₁ * (2 * (p - 1)) := Nat.mul_le_mul_left _ hs1_d10
        _ = (4 * s₁) * (p - 1) := by ring
    have h4 := case_two_linear_bound hn4 (show d₁₀ + n = p + 1 by dsimp [d₁₀]; omega)
      hs1_bound hs2_bound
    calc
      2 * (d₁₀ * s₁ + f) = 2 * s₁ * (s₁ + d₁₀) + (2 * s₂) * (p - 1) := h2
      _ ≤ (4 * s₁) * (p - 1) + (2 * s₂) * (p - 1) := Nat.add_le_add_right h3 _
      _ = (4 * s₁ + 2 * s₂) * (p - 1) := by ring
      _ ≤ ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) * (p - 1) :=
          Nat.mul_le_mul_right _ h4
  have hp1_pos : 0 < p - 1 := by omega
  have hd10_pos : 0 < d₁₀ := by omega
  have hb_step : 2 * d₁₀ * b ≤ (n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀ := by
    have hmul : (2 * d₁₀ * b) * (p - 1) ≤
        ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) * (p - 1) := by
      calc
        (2 * d₁₀ * b) * (p - 1) = 2 * (d₁₀ * (b * (p - 1))) := by ring
        _ = 2 * (d₁₀ * (s₁ + d₂)) := by rw [heq2]
        _ = 2 * (d₁₀ * s₁ + d₁₀ * d₂) := by ring
        _ ≤ 2 * (d₁₀ * s₁ + f) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hd10_d2 _)
        _ ≤ ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) * (p - 1) := h_d10s1_f
    exact Nat.le_of_mul_le_mul_right hmul hp1_pos
  have hb_strict : 2 * b < n * (3 * n - 5) := by
    have h4b : d₁₀ * (4 * b + 2) ≤ d₁₀ * (3 * n * (n - 1)) := by
      have h1 : d₁₀ * (4 * b + 2) = 2 * (2 * d₁₀ * b) + 2 * d₁₀ := by ring
      have h2 : 2 * (n * (n - 3) + 2 * (n - 1) ^ 2) ≤
          d₁₀ * (n * (n - 3) + 2 * (n - 1) ^ 2) := Nat.mul_le_mul_right _ hd10_ge
      have h3 : (n * (n - 3) + 2 * (n - 1) ^ 2) + (4 * (n - 1) + 2) = 3 * n * (n - 1) := by
        zify [show 3 ≤ n by omega, show 1 ≤ n by omega]; ring
      calc
        d₁₀ * (4 * b + 2) = 2 * (2 * d₁₀ * b) + 2 * d₁₀ := h1
        _ ≤ 2 * ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) + 2 * d₁₀ := by omega
        _ = 2 * (n * (n - 3) + 2 * (n - 1) ^ 2) + d₁₀ * (4 * (n - 1) + 2) := by ring
        _ ≤ d₁₀ * (n * (n - 3) + 2 * (n - 1) ^ 2) + d₁₀ * (4 * (n - 1) + 2) :=
            Nat.add_le_add_right h2 _
        _ = d₁₀ * ((n * (n - 3) + 2 * (n - 1) ^ 2) + (4 * (n - 1) + 2)) := by ring
        _ = d₁₀ * (3 * n * (n - 1)) := by rw [h3]
    have h4b' : 4 * b + 2 ≤ 3 * n * (n - 1) := Nat.le_of_mul_le_mul_left h4b hd10_pos
    have hcmp : 3 * n * (n - 1) ≤ 2 * (n * (3 * n - 5)) := by
      zify [show 1 ≤ n by omega, show 5 ≤ 3 * n by omega]
      have hnz : (4 : ℤ) ≤ n := by exact_mod_cast hn4
      nlinarith
    omega
  have hm_id : (p - 1) ^ 2 * m = p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2) := by
    calc
      (p - 1) ^ 2 * m = (p - 1) ^ 2 * (p * (a * b)) := by rw [hm_eq]
      _ = p * ((a * (p - 1)) * (b * (p - 1))) := by ring
      _ = p * ((s₁ + d₁) * (s₁ + d₂)) := by rw [heq1, heq2]
      _ = p * (d₁ * d₂ + (d₁ + d₂) * s₁ + s₁ ^ 2) := by ring
      _ = p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2) := by rw [hdprod]
  have hm_d10 : d₁₀ * m ≤ p * ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) := by
    have hstep1 : 2 * (p - 1) ^ 2 * (d₁₀ * m) ≤ (p * (s₁ + d₁₀)) * (2 * (d₁₀ * s₁ + f)) := by
      have hsub : d₁₀ * f + (d₁ + d₂) * d₁₀ * s₁ + d₁₀ * s₁ ^ 2 ≤
          (s₁ + d₁₀) * (d₁₀ * s₁ + f) := by
        calc
          d₁₀ * f + (d₁ + d₂) * d₁₀ * s₁ + d₁₀ * s₁ ^ 2
              = d₁₀ * f + (d₁₀ * (d₁ + d₂)) * s₁ + d₁₀ * s₁ ^ 2 := by ring
          _ ≤ d₁₀ * f + (f + d₁₀ ^ 2) * s₁ + d₁₀ * s₁ ^ 2 :=
              Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right s₁ hd10_sum) _) _
          _ = (s₁ + d₁₀) * (d₁₀ * s₁ + f) := by ring
      calc
        2 * (p - 1) ^ 2 * (d₁₀ * m) = 2 * d₁₀ * ((p - 1) ^ 2 * m) := by ring
        _ = 2 * d₁₀ * (p * (f + (d₁ + d₂) * s₁ + s₁ ^ 2)) := by rw [hm_id]
        _ = 2 * (p * (d₁₀ * f + (d₁ + d₂) * d₁₀ * s₁ + d₁₀ * s₁ ^ 2)) := by ring
        _ ≤ 2 * (p * ((s₁ + d₁₀) * (d₁₀ * s₁ + f))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p hsub)
        _ = (p * (s₁ + d₁₀)) * (2 * (d₁₀ * s₁ + f)) := by ring
    have hstep2 : (p * (s₁ + d₁₀)) * (2 * (d₁₀ * s₁ + f)) ≤
        (2 * (p - 1) ^ 2) * (p * ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀)) := by
      calc
        (p * (s₁ + d₁₀)) * (2 * (d₁₀ * s₁ + f))
            ≤ (p * (2 * (p - 1))) *
                (((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀) * (p - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left p hs1_d10) h_d10s1_f
        _ = (2 * (p - 1) ^ 2) *
              (p * ((n * (n - 3) + 2 * (n - 1) ^ 2) + 2 * (n - 1) * d₁₀)) := by ring
    exact Nat.le_of_mul_le_mul_left (hstep1.trans hstep2) (by positivity)
  have hd10_hi : 2 * d₁₀ ≤ (n - 1) * (n - 2) := by
    have h2c := two_mul_choose_two n
    dsimp [d₁₀]
    zify [show n ≤ p by omega, show 1 ≤ n by omega, show 2 ≤ n by omega] at h2c hp_choose ⊢
    nlinarith
  have hp_eq : p = n - 1 + d₁₀ := by dsimp [d₁₀]; omega
  have hpoly := mainbound_case_two_poly hn4 hd10_ge hd10_hi
  rw [← hp_eq] at hpoly
  exact ⟨Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hm_d10 hpoly), hb_strict⟩

private theorem mainbound_case_one {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) (hp_le : esymmTuple (initTuple x) (n - 2) ≤ n) :
    esymmTuple x 2 ≤ n ^ 2 * (3 * n - 5) ∧
      2 * x ⟨n - 1, by omega⟩ ≤ n * (3 * n - 5) ∧
      (2 * x ⟨n - 1, by omega⟩ = n * (3 * n - 5) →
        (esymmTuple (initTuple x) (n - 2) = 2 ∨ esymmTuple (initTuple x) (n - 2) = n) ∧
          esymmTuple (initTuple x) 1 = (n - 3) + esymmTuple (initTuple x) (n - 2) ∧
          x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) =
            esymmTuple (initTuple x) 1 + 1) ∧
      (esymmTuple x 2 = n ^ 2 * (3 * n - 5) → 2 * x ⟨n - 1, by omega⟩ = n * (3 * n - 5)) := by
  have hp2 := two_le_esymmTuple_init_of_mem_solutionSet hn hx
  have hs1_pos : 0 < esymmTuple (initTuple x) 1 := by
    rw [esymmTuple_one]
    exact Finset.sum_pos (fun j _ ↦ hx.1 _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  rcases exists_divisors_of_mem_solutionSet hn hx with ⟨d₁, d₂, hd₁, hd₂, hd12, hdprod, heq1, heq2⟩
  rcases esymm_init_le_of_mem_solutionSet hn hx with ⟨hs1_bound, hs2_bound⟩
  have hm_eq : esymmTuple x 2 =
      esymmTuple (initTuple x) (n - 2) * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) := by
    rw [hx.2.2, esymmTuple_self_eq_init_mul (by omega)]
  exact case_one_arith hn hp2 hp_le hs1_pos hd₁ hd₂ hd12
    (rhsFactor_pos_of_mem_solutionSet hn hx) hdprod (rhsFactor_def n (initTuple x))
    heq1 heq2 hm_eq hs1_bound hs2_bound

private theorem mainbound_case_two {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) (hp_ge : n + 1 ≤ esymmTuple (initTuple x) (n - 2)) :
    esymmTuple x 2 < n ^ 2 * (3 * n - 5) ∧ 2 * x ⟨n - 1, by omega⟩ < n * (3 * n - 5) := by
  rcases exists_divisors_of_mem_solutionSet hn hx with ⟨d₁, d₂, _, _, hd12, hdprod, heq1, heq2⟩
  rcases esymm_init_le_of_mem_solutionSet hn hx with ⟨hs1_bound, hs2_bound⟩
  rcases exists_solutionSetWith_of_mem_solutionSet hn hx with ⟨i, hi3, _, hxi⟩
  have ha2 : 2 ≤ x ⟨n - 2, by omega⟩ := hxi.2.2 ⟨n - 2, by omega⟩ (by dsimp; omega)
  have hp_choose : esymmTuple (initTuple x) (n - 2) ≤ n.choose 2 := by
    rw [esymmTuple_self]; exact prod_init_le_choose_two hn hx
  have hm_eq : esymmTuple x 2 =
      esymmTuple (initTuple x) (n - 2) * (x ⟨n - 2, by omega⟩ * x ⟨n - 1, by omega⟩) := by
    rw [hx.2.2, esymmTuple_self_eq_init_mul (by omega)]
  exact case_two_arith hn hp_ge hp_choose ha2 hd12 hdprod (rhsFactor_def n (initTuple x))
    heq1 heq2 hm_eq hs1_bound hs2_bound

/-- Main upper bound: for $n \geq 3$ and $\overline{X}_n \in S(n)$,
$\sigma_2(\overline{X}_n) \leq n^2(3n - 5)$ and $2 x_n \leq n(3n - 5)$. -/
theorem common_value_le_and_last_le {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    esymmTuple x 2 ≤ n ^ 2 * (3 * n - 5) ∧ 2 * x ⟨n - 1, by omega⟩ ≤ n * (3 * n - 5) := by
  rcases le_or_gt (esymmTuple (initTuple x) (n - 2)) n with hp_le | hp_gt
  · rcases mainbound_case_one hn hx hp_le with ⟨hm, hb, _, _⟩
    exact ⟨hm, hb⟩
  · rcases mainbound_case_two hn hx hp_gt with ⟨hm, hb⟩
    exact ⟨le_of_lt hm, le_of_lt hb⟩

/-! ### Canonical extremal solution $(\overline{1}_{n-3}, 2, n, \frac{1}{2}n(3n-5))$ -/

private theorem two_dvd_mul_three_mul_sub_five (n : ℕ) : 2 ∣ n * (3 * n - 5) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) - 5), by ring⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · refine ⟨(2 * k + 1) * (3 * k - 1), ?_⟩
      have hsub : 3 * (2 * k + 1) - 5 = 2 * (3 * k - 1) := by omega
      rw [hsub]
      ring

/-- Membership of the canonical extremal tuple
$(\overline{1}_{n-3}, 2, n, \frac{1}{2}n(3n-5))$ in $S_3(n)$ for $n \geq 3$
(Remark after Theorem  and Theorem ). -/
theorem canonical_solution_mem_solutionSetWith_three {n : ℕ} (hn : 3 ≤ n) :
    tuple3 n 2 n (n * (3 * n - 5) / 2) ∈ solutionSetWith n 3 := by
  set z : ℕ := n * (3 * n - 5) / 2
  have h2z : 2 * z = n * (3 * n - 5) := Nat.mul_div_cancel' (two_dvd_mul_three_mul_sub_five n)
  have hz_ge_n : n ≤ z := by
    have : 2 * n ≤ 2 * z := by rw [h2z]; nlinarith [show 4 ≤ 3 * n - 5 by omega]
    omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    by_cases hj : j.1 < n - 3
    · rw [tuple3_apply_of_lt hj]; omega
    · have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
        have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
        rcases this with h0 | h1 | h2
        · left; ext; exact h0
        · right; left; ext; exact h1
        · right; right; ext; exact h2
      rcases hj' with h0 | h1 | h2
      · rw [h0, tuple3_apply_third_last hn]; omega
      · rw [h1, tuple3_apply_second_last hn]; omega
      · rw [h2, tuple3_apply_last hn]; omega
  · intro j k hjk
    have hval : ∀ l : Fin n, tuple3 n 2 n z l =
        if l.1 < n - 3 then 1 else if l.1 = n - 3 then 2 else if l.1 = n - 2 then n else z := by
      intro l
      split_ifs with h1 h2 h3
      · exact tuple3_apply_of_lt h1
      · have hl : l = ⟨n - 3, by omega⟩ := by ext; exact h2
        rw [hl, tuple3_apply_third_last hn]
      · have hl : l = ⟨n - 2, by omega⟩ := by ext; exact h3
        rw [hl, tuple3_apply_second_last hn]
      · have hl : l = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
        rw [hl, tuple3_apply_last hn]
    rw [hval j, hval k]
    have hjk' : j.1 ≤ k.1 := hjk
    split_ifs <;> omega
  · rw [esymmTuple_tuple3_two hn, esymmTuple_tuple3_self hn]
    have h2c := two_mul_choose_two_sub n
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
    zify [show 3 ≤ n by omega, show 4 ≤ n ∨ n = 3 by omega, show 5 ≤ 3 * n by omega] at h2z h2c ⊢
    rcases eq_or_lt_of_le hn with rfl | hn4
    · norm_num at h2z h2c ⊢
    · have h4 : 4 ≤ n := hn4
      zify [h4] at h2z h2c ⊢
      calc
        2 * (((n - 3).choose 2 : ℤ) + ((n : ℤ) - 3) * (2 + (n : ℤ) + (z : ℤ)) +
            (2 * (n : ℤ) + 2 * (z : ℤ) + (n : ℤ) * (z : ℤ)))
            = (2 * ((n - 3).choose 2 : ℤ)) + 2 * ((n : ℤ) - 3) * (2 + (n : ℤ)) +
                ((n : ℤ) - 3) * (2 * (z : ℤ)) + 4 * (n : ℤ) + 2 * (2 * (z : ℤ)) +
                (n : ℤ) * (2 * (z : ℤ)) := by ring
        _ = ((n : ℤ) - 3) * ((n : ℤ) - 4) + 2 * ((n : ℤ) - 3) * (2 + (n : ℤ)) +
              ((n : ℤ) - 3) * ((n : ℤ) * (3 * (n : ℤ) - 5)) + 4 * (n : ℤ) +
              2 * ((n : ℤ) * (3 * (n : ℤ) - 5)) + (n : ℤ) * ((n : ℤ) * (3 * (n : ℤ) - 5)) := by
            rw [h2c, h2z]
        _ = 2 * ((n : ℤ) * ((n : ℤ) * (3 * (n : ℤ) - 5))) := by ring
        _ = 2 * ((n : ℤ) * (2 * (z : ℤ))) := by rw [← h2z]
        _ = 2 * (2 * (n : ℤ) * (z : ℤ)) := by ring
  · intro j hj
    exact tuple3_apply_of_lt hj
  · intro j hj
    have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
      have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
      rcases this with h0 | h1 | h2
      · left; ext; exact h0
      · right; left; ext; exact h1
      · right; right; ext; exact h2
    rcases hj' with h0 | h1 | h2
    · rw [h0, tuple3_apply_third_last hn]
    · rw [h1, tuple3_apply_second_last hn]; omega
    · rw [h2, tuple3_apply_last hn]; omega

/-- Non-emptiness of $S(n)$ for every $n \geq 3$ (Theorem ). -/
theorem solutionSet_nonempty {n : ℕ} (hn : 3 ≤ n) : (solutionSet n).Nonempty :=
  ⟨tuple3 n 2 n (n * (3 * n - 5) / 2), (canonical_solution_mem_solutionSetWith_three hn).1⟩

/-- Extremal uniqueness (Remark after Theorem ): for $n \geq 3$ and
$\overline{X}_n \in S(n)$, $x_n = \frac{1}{2}n(3n - 5)$ if and only if
$\overline{X}_n = (\overline{1}_{n-3}, 2, n, \frac{1}{2}n(3n - 5))$. -/
theorem eq_canonical_solution_iff_max {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    x ⟨n - 1, by omega⟩ = n * (3 * n - 5) / 2 ↔
      x = tuple3 n 2 n (n * (3 * n - 5) / 2) := by
  constructor
  · intro hmax
    have h2z : 2 * (n * (3 * n - 5) / 2) = n * (3 * n - 5) :=
      Nat.mul_div_cancel' (two_dvd_mul_three_mul_sub_five n)
    have hb_eq : 2 * x ⟨n - 1, by omega⟩ = n * (3 * n - 5) := by rw [hmax, h2z]
    have hp_le : esymmTuple (initTuple x) (n - 2) ≤ n := by
      by_contra hgt
      have hstrict := (mainbound_case_two hn hx (by omega)).2
      omega
    rcases mainbound_case_one hn hx hp_le with ⟨_, _, heq_data, _⟩
    rcases heq_data hb_eq with ⟨hp_or, hs1_eq, ha_eq⟩
    rcases exists_solutionSetWith_of_mem_solutionSet hn hx with ⟨i, hi3, hin, hxi⟩
    rcases esymm_init_le_of_mem_solutionSetWith hn hin hxi with ⟨h1, _⟩
    have hpow_pos : 0 < 2 ^ (i - 3) := Nat.two_pow_pos (i - 3)
    have hi2_le : i - 2 ≤ 2 ^ (i - 3) := sub_two_le_two_pow_sub_three hi3
    have hi_eq3 : i = 3 := by
      by_contra hne
      have hlt1 : 2 ^ (i - 3) * (n - i) < 2 ^ (i - 3) * (n - 3) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpow_pos
      have hlt2 : (i - 2) * esymmTuple (initTuple x) (n - 2) ≤
          2 ^ (i - 3) * esymmTuple (initTuple x) (n - 2) := Nat.mul_le_mul_right _ hi2_le
      have hlt3 : 2 ^ (i - 3) * esymmTuple (initTuple x) 1 <
          2 ^ (i - 3) * ((n - 3) + esymmTuple (initTuple x) (n - 2)) := by
        calc
          2 ^ (i - 3) * esymmTuple (initTuple x) 1
              ≤ 2 ^ (i - 3) * (n - i) + (i - 2) * esymmTuple (initTuple x) (n - 2) := h1
          _ < 2 ^ (i - 3) * (n - 3) + 2 ^ (i - 3) * esymmTuple (initTuple x) (n - 2) := by omega
          _ = 2 ^ (i - 3) * ((n - 3) + esymmTuple (initTuple x) (n - 2)) := by ring
      rw [hs1_eq] at hlt3
      exact lt_irrefl _ hlt3
    subst hi_eq3
    have hinit_eq : initTuple x = onesPrefix (n - 2) 1 ![x ⟨n - 3, by omega⟩] := by
      ext j
      rw [initTuple_apply]
      by_cases hj : j.1 < (n - 2) - 1
      · rw [onesPrefix_apply_of_lt _ hj]
        exact hxi.2.1 ⟨j.1, by omega⟩ (by dsimp; omega)
      · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]
        have hj' : (⟨j.1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ := by ext; dsimp; omega
        rw [hj']; simp
    have hp_val : esymmTuple (initTuple x) (n - 2) = x ⟨n - 3, by omega⟩ := by
      rw [hinit_eq, esymmTuple_onesPrefix_self (by omega : 1 ≤ n - 2)]
      simp [esymmTuple_self]
    have hmono_23 : x ⟨n - 3, by omega⟩ ≤ x ⟨n - 2, by omega⟩ :=
      hx.2.1 (show (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 2, by omega⟩ by simp [Fin.le_def]; omega)
    have hp_two : esymmTuple (initTuple x) (n - 2) = 2 := by
      rcases hp_or with hp2 | hpn
      · exact hp2
      · rw [hpn, hs1_eq, hpn] at ha_eq
        have ha_two : x ⟨n - 2, by omega⟩ = 2 := by
          have : x ⟨n - 2, by omega⟩ * (n - 1) = 2 * (n - 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n - 1) this
        omega
    have hx3 : x ⟨n - 3, by omega⟩ = 2 := by omega
    have hx2 : x ⟨n - 2, by omega⟩ = n := by
      rw [hp_two, hs1_eq, hp_two] at ha_eq; omega
    ext j
    by_cases hj : j.1 < n - 3
    · rw [hxi.2.1 j hj, tuple3_apply_of_lt hj]
    · have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
        have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
        rcases this with h0 | h1 | h2
        · left; ext; exact h0
        · right; left; ext; exact h1
        · right; right; ext; exact h2
      rcases hj' with h0 | h1 | h2
      · rw [h0, hx3, tuple3_apply_third_last hn]
      · rw [h1, hx2, tuple3_apply_second_last hn]
      · rw [h2, hmax, tuple3_apply_last hn]
  · rintro rfl
    exact tuple3_apply_last hn

/-- Extremal uniqueness in terms of the common symmetric-polynomial value (Remark after Theorem
): for $n \geq 3$ and $\overline{X}_n \in S(n)$,
$\sigma_2(\overline{X}_n) = n^2(3n - 5)$ if and only if
$\overline{X}_n = (\overline{1}_{n-3}, 2, n, \frac{1}{2}n(3n - 5))$. -/
theorem eq_canonical_solution_iff_common_value_max {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    esymmTuple x 2 = n ^ 2 * (3 * n - 5) ↔
      x = tuple3 n 2 n (n * (3 * n - 5) / 2) := by
  constructor
  · intro hm_eq
    have hp_le : esymmTuple (initTuple x) (n - 2) ≤ n := by
      by_contra hgt
      have hstrict := (mainbound_case_two hn hx (by omega)).1
      omega
    rcases mainbound_case_one hn hx hp_le with ⟨_, _, _, hm_to_b⟩
    have hb_eq := hm_to_b hm_eq
    have h2z : 2 * (n * (3 * n - 5) / 2) = n * (3 * n - 5) :=
      Nat.mul_div_cancel' (two_dvd_mul_three_mul_sub_five n)
    exact (eq_canonical_solution_iff_max hn hx).mp (by omega)
  · rintro rfl
    have hmem := (canonical_solution_mem_solutionSetWith_three hn).1
    have h2z : 2 * (n * (3 * n - 5) / 2) = n * (3 * n - 5) :=
      Nat.mul_div_cancel' (two_dvd_mul_three_mul_sub_five n)
    rw [hmem.2.2, esymmTuple_tuple3_self hn]
    calc
      2 * n * (n * (3 * n - 5) / 2) = n * (2 * (n * (3 * n - 5) / 2)) := by ring
      _ = n * (n * (3 * n - 5)) := by rw [h2z]
      _ = n ^ 2 * (3 * n - 5) := by ring

end Papers.arxiv_2203_03942

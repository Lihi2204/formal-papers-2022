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

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2203_03942.Defs

/-!
# Distinct Entry Counts $M(n)$ and Section 4 Conjectures

This module formalizes Section 4 of Miska and Ulas (arXiv:2203.03942), studying
the minimum number of distinct entries $M(n) = \min \{ |X_n| : \overline{X}_n \in S(n) \}$ and
the maximum number of distinct entries $\max \{ |X_n| : \overline{X}_n \in S(n) \}$.

## Main declarations

* `distinctCount_pos` and `minDistinctCount_le_of_mem`: basic lower and upper bounds on
  $|X_n|$ and $M(n)$ for solutions in $S(n)$.
* `minDistinctCount_ne_one_of_six_le`: impossibility of $M(n) = 1$ for $n \geq 6$.
* `curvePoly`, `twoValuedTuple_mem_solutionSet_iff_curve`, and `minDistinctCount_eq_two_iff`:
  equivalence between $M(n) = 2$ (for $n \geq 6$) and integral points on the curves
  $C_k : y^2 = P_k(x) = 8 x^k + 4 k x^2 - 4 k x + 1$ with $y = 2n + 2k(x - 1) - 1$.
* `minDistinctCount_three_eq_one`, `minDistinctCount_eleven_eq_two`,
  `minDistinctCount_fortyseven_eq_two`, `minDistinctCount_41156_eq_two`: exact values
  $M(3) = 1$ and $M(11) = M(47) = M(41156) = 2$.
* `limsup_minDistinctCount_le_four` and `liminf_minDistinctCount_le_three`: asymptotic bounds
  $\limsup_{n \to \infty} M(n) \leq 4$ and $\liminf_{n \to \infty} M(n) \leq 3$.
* `exists_extension_mem_solutionSet` and `limsup_maxDistinctCount_eq_top`: extension of any
  non-decreasing sequence $\overline{Y}_m \in \mathbb{N}_{\geq 2}^m \setminus \{(2,2),(2,3)\}$
  to $(\overline{1}_k, \overline{Y}_m, Y) \in S(k + m + 1)$, yielding
  $\limsup_{n \to \infty} \max_{\overline{X}_n \in S(n)} |X_n| = +\infty$.
* `ConjectureValuesM2`, `ConjectureLimsupMEqFour`, `ConjectureSigmaThreeBounds`: the three
  open conjectures formulated in Section 4.

## Source correspondence

* Section 4, equation, curves $C_k$, and Conjectures in
  `main.tex` (arXiv:2203.03942).
* Section 3, Theorem 3.4, used for the Pell sequence
  witnessing $\liminf_{n \to \infty} M(n) \leq 3$.

## Formalization Notes

* Section 4 Conjecture 4.4 (`main.tex:754-756`): the printed list $n = 3, 4, 5, 11, 41156$ of
  indices with $M(n) = 2$ includes $n = 3$ (whereas $M(3) = 1$) and omits $n = 47$ (where
  $M(47) = 2$). `not_conjectureValuesM2_paper` refutes the literal list and `ConjectureValuesM2`
  uses the repaired set $\{4, 5, 11, 47, 41156\}$.
-/

@[expose] public section

namespace Papers.arxiv_2203_03942

open Finset

private theorem distinctCount_eq {n : ℕ} (x : Fin n → ℕ) :
    distinctCount x = (Finset.univ.image x).card :=
  rfl

private theorem minDistinctCount_eq (n : ℕ) :
    minDistinctCount n = sInf (distinctCount '' solutionSet n) :=
  rfl

private theorem twoValuedTuple_eq {n k x : ℕ} :
    twoValuedTuple n k x = onesPrefix n k (fun _ ↦ x) :=
  rfl

private theorem two_mul_choose_two_cast (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  rcases m with _ | m
  · simp
  · have hm1 : 1 ≤ m + 1 := by omega
    zify [hm1] at hnat
    rw [hnat]
    push_cast
    ring

private theorem fin_ge_sub_three_cases {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (hj : ¬j.1 < n - 3) :
    j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
  simp only [Fin.ext_iff]
  omega

private theorem tuple3_mem_solutionSet_iff {n x y z : ℕ} (hn : 3 ≤ n) (hx : 1 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    tuple3 n x y z ∈ solutionSet n ↔
      (n - 3).choose 2 + (n - 3) * (x + y + z) + (x * y + x * z + y * z) = x * y * z := by
  rw [mem_solutionSet_iff, esymmTuple_tuple3_two hn, esymmTuple_tuple3_self hn]
  refine ⟨fun h ↦ h.2.2, fun heq ↦ ⟨?_, ?_, heq⟩⟩
  · intro j
    by_cases hj : j.1 < n - 3
    · rw [tuple3_apply_of_lt hj]; omega
    · rcases fin_ge_sub_three_cases hn j hj with h0 | h1 | h2
      · rw [h0, tuple3_apply_third_last hn]; omega
      · rw [h1, tuple3_apply_second_last hn]; omega
      · rw [h2, tuple3_apply_last hn]; omega
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    by_cases hj : j.1 < n - 3
    · rw [tuple3_apply_of_lt (lt_of_le_of_lt hij' hj), tuple3_apply_of_lt hj]
    · by_cases hi : i.1 < n - 3
      · rw [tuple3_apply_of_lt hi]
        rcases fin_ge_sub_three_cases hn j hj with h0 | h1 | h2
        · rw [h0, tuple3_apply_third_last hn]; omega
        · rw [h1, tuple3_apply_second_last hn]; omega
        · rw [h2, tuple3_apply_last hn]; omega
      · rcases fin_ge_sub_three_cases hn i hi with hi0 | hi1 | hi2 <;>
          rcases fin_ge_sub_three_cases hn j hj with hj0 | hj1 | hj2
        · rw [hi0, hj0]
        · rw [hi0, hj1, tuple3_apply_third_last hn, tuple3_apply_second_last hn]; exact hxy
        · rw [hi0, hj2, tuple3_apply_third_last hn, tuple3_apply_last hn]; omega
        · rw [hi1] at hij'; rw [hj0] at hij'; dsimp only at hij'; omega
        · rw [hi1, hj1]
        · rw [hi1, hj2, tuple3_apply_second_last hn, tuple3_apply_last hn]; exact hyz
        · rw [hi2] at hij'; rw [hj0] at hij'; dsimp only at hij'; omega
        · rw [hi2] at hij'; rw [hj1] at hij'; dsimp only at hij'; omega
        · rw [hi2, hj2]

/-! ### Basic bounds on `distinctCount` and `minDistinctCount` -/

/-- Every tuple of length $n \geq 3$ has at least one distinct entry. -/
theorem distinctCount_pos {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℕ) : 1 ≤ distinctCount x := by
  rw [distinctCount_eq, Finset.one_le_card]
  exact ⟨x ⟨0, by omega⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩

/-- For any $\overline{X}_n \in S(n)$, we have $M(n) \leq |X_n|$. -/
theorem minDistinctCount_le_of_mem {n : ℕ} {x : Fin n → ℕ} (hx : x ∈ solutionSet n) :
    minDistinctCount n ≤ distinctCount x := by
  rw [minDistinctCount_eq]
  exact Nat.sInf_le ⟨x, hx, rfl⟩

private theorem choose_two_lt_two_pow_sub_two {n : ℕ} (hn : 6 ≤ n) :
    n.choose 2 < 2 ^ (n - 2) := by
  have hlin : ∀ m : ℕ, 6 ≤ m → m ≤ 2 ^ (m - 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
      have hpow : 2 ^ (m - 2) * 2 = 2 ^ (m - 2) + 2 ^ (m - 2) := by ring
      rw [hsub, pow_succ, hpow]
      omega
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
    have hpow : 2 ^ (n - 2) * 2 = 2 ^ (n - 2) + 2 ^ (n - 2) := by ring
    rw [Nat.choose_succ_succ, hsub, pow_succ, hpow]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right]
    have hle := hlin n hn
    omega

private theorem two_le_distinctCount_of_mem_solutionSet {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n → ℕ} (hx : x ∈ solutionSet n) : 2 ≤ distinctCount x := by
  by_contra hlt
  have hpos : 1 ≤ distinctCount x := distinctCount_pos (by omega) x
  have hcard1 : (Finset.univ.image x).card = 1 := by
    rw [← distinctCount_eq]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
  have hconst : ∀ j : Fin n, x j = c := by
    intro j
    have hj : x j ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ j)
    rw [hc, Finset.mem_singleton] at hj
    exact hj
  have hcpos : 1 ≤ c := by
    rw [← hconst ⟨0, by omega⟩]
    exact hx.1 ⟨0, by omega⟩
  have h2 : esymmTuple x 2 = n.choose 2 * c ^ 2 := by
    rw [esymmTuple_eq_sum_powersetCard]
    have hsum : ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ j ∈ t, x j =
        ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, c ^ 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hprod : ∏ j ∈ t, x j = ∏ _ ∈ t, c := Finset.prod_congr rfl fun j _ ↦ hconst j
      rw [hprod, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hn_prod : esymmTuple x n = c ^ n := by
    rw [esymmTuple_self]
    have hprod : ∏ j : Fin n, x j = ∏ _ : Fin n, c := Finset.prod_congr rfl fun j _ ↦ hconst j
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have heq : n.choose 2 * c ^ 2 = c ^ n := by
    rw [← h2, ← hn_prod]
    exact hx.2.2
  rcases eq_or_lt_of_le hcpos with rfl | hc2
  · simp only [one_pow, mul_one] at heq
    have h6 : (4 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
    have h42 : (4 : ℕ).choose 2 = 6 := by decide
    omega
  · rcases eq_or_lt_of_le hn with rfl | hn5
    · have h42 : Nat.choose 4 2 = 6 := by decide
      rw [h42] at heq
      have hc3 : 3 ≤ c := by
        by_contra hlt3
        have hc_eq2 : c = 2 := by omega
        subst hc_eq2
        norm_num at heq
      have hc2_ge : 9 ≤ c ^ 2 := Nat.pow_le_pow_left hc3 2
      have hpow4 : c ^ 4 = c ^ 2 * c ^ 2 := by ring
      have hmul := Nat.mul_le_mul_right (c ^ 2) hc2_ge
      have hc2pos : 0 < c ^ 2 := by positivity
      omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn5) with rfl | hn6
      · have h52 : Nat.choose 5 2 = 10 := by decide
        rw [h52] at heq
        change 10 * c ^ 2 = c ^ 5 at heq
        have hc3 : 3 ≤ c := by
          by_contra hlt3
          have hc_eq2 : c = 2 := by omega
          subst hc_eq2
          norm_num at heq
        have hc3_ge : 27 ≤ c ^ 3 := Nat.pow_le_pow_left hc3 3
        have hpow5 : c ^ 5 = c ^ 3 * c ^ 2 := by ring
        have hmul := Nat.mul_le_mul_right (c ^ 2) hc3_ge
        have hc2pos : 0 < c ^ 2 := by positivity
        omega
      · have hlt_pow : n.choose 2 < 2 ^ (n - 2) := choose_two_lt_two_pow_sub_two hn6
        have hpow_le : 2 ^ (n - 2) ≤ c ^ (n - 2) := Nat.pow_le_pow_left hc2 (n - 2)
        have hsplit : c ^ n = c ^ (n - 2) * c ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        have hc2pos : 0 < c ^ 2 := by positivity
        nlinarith

private theorem witness4_mem_solutionSet {n : ℕ} (hn : 3 ≤ n) :
    tuple3 n 2 n (n * (3 * n - 5) / 2) ∈ solutionSet n := by
  set z : ℕ := n * (3 * n - 5) / 2
  have hdiv : 2 ∣ n * (3 * n - 5) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) - 5), by ring⟩
    · refine ⟨(2 * k + 1) * (3 * k - 1), ?_⟩
      have h1 : 3 * (2 * k + 1) - 5 = 2 * (3 * k - 1) := by omega
      rw [h1]
      ring
  have hz2 : 2 * z = n * (3 * n - 5) := Nat.mul_div_cancel' hdiv
  have hz_ge : n ≤ z := by
    have h3n : 4 ≤ 3 * n - 5 := by omega
    have hmul : 2 * n ≤ n * (3 * n - 5) := by nlinarith
    omega
  rw [tuple3_mem_solutionSet_iff hn (by omega) (by omega) hz_ge]
  have hz2z : 2 * (z : ℤ) = (n : ℤ) * (3 * (n : ℤ) - 5) := by
    zify [(by omega : 5 ≤ 3 * n)] at hz2
    exact hz2
  have hch := two_mul_choose_two_cast (n - 3)
  rw [Nat.cast_sub hn] at hch
  norm_num at hch
  have heqz : 2 * (((n - 3).choose 2 + (n - 3) * (2 + n + z) +
      (2 * n + 2 * z + n * z) : ℕ) : ℤ) = 2 * ((2 * n * z : ℕ) : ℤ) := by
    push_cast
    rw [Nat.cast_sub hn]
    calc 2 * ((((n - 3).choose 2 : ℕ) : ℤ) + ((n : ℤ) - 3) * (2 + (n : ℤ) + (z : ℤ)) +
          (2 * (n : ℤ) + 2 * (z : ℤ) + (n : ℤ) * (z : ℤ)))
      _ = 2 * (((n - 3).choose 2 : ℕ) : ℤ) + 2 * ((n : ℤ) - 3) * (2 + (n : ℤ) + (z : ℤ)) +
            2 * (2 * (n : ℤ) + 2 * (z : ℤ) + (n : ℤ) * (z : ℤ)) := by ring
      _ = ((n : ℤ) - 3) * ((n : ℤ) - 4) + 2 * ((n : ℤ) - 3) * (2 + (n : ℤ)) +
            ((n : ℤ) - 1) * (2 * (z : ℤ)) + 4 * (n : ℤ) + (n : ℤ) * (2 * (z : ℤ)) := by
          rw [hch]; ring
      _ = ((n : ℤ) - 3) * ((n : ℤ) - 4) + 2 * ((n : ℤ) - 3) * (2 + (n : ℤ)) +
            ((n : ℤ) - 1) * ((n : ℤ) * (3 * (n : ℤ) - 5)) + 4 * (n : ℤ) +
            (n : ℤ) * ((n : ℤ) * (3 * (n : ℤ) - 5)) := by
          rw [hz2z]
      _ = 2 * (n : ℤ) * ((n : ℤ) * (3 * (n : ℤ) - 5)) := by ring
      _ = 2 * (2 * (n : ℤ) * (z : ℤ)) := by rw [← hz2z]; ring
  have heq_nat : 2 * ((n - 3).choose 2 + (n - 3) * (2 + n + z) + (2 * n + 2 * z + n * z)) =
      2 * (2 * n * z) := by
    exact_mod_cast heqz
  omega

private theorem solutionSet_nonempty {n : ℕ} (hn : 3 ≤ n) : (solutionSet n).Nonempty :=
  ⟨_, witness4_mem_solutionSet hn⟩

private theorem minDistinctCount_pos {n : ℕ} (hn : 3 ≤ n) : 1 ≤ minDistinctCount n := by
  rw [minDistinctCount_eq]
  have hne : (distinctCount '' solutionSet n).Nonempty := (solutionSet_nonempty hn).image _
  obtain ⟨x, hx, hxeq⟩ := Nat.sInf_mem hne
  rw [← hxeq]
  exact distinctCount_pos hn x

/-- For $n \geq 6$, we have $M(n) \neq 1$. -/
theorem minDistinctCount_ne_one_of_six_le {n : ℕ} (hn : 6 ≤ n) : minDistinctCount n ≠ 1 := by
  intro h1
  rw [minDistinctCount_eq] at h1
  have hne : (distinctCount '' solutionSet n).Nonempty :=
    (solutionSet_nonempty (by omega)).image _
  obtain ⟨x, hx, hxeq⟩ := Nat.sInf_mem hne
  have h2 := two_le_distinctCount_of_mem_solutionSet (by omega) hx
  omega

/-! ### Two-valued solutions and the curves $C_k : y^2 = P_k(x)$ -/

/-- The polynomial $P_k(x) = 8 x^k + 4 k x^2 - 4 k x + 1$ defining the curve $C_k$. -/
def curvePoly (k : ℕ) (x : ℤ) : ℤ :=
  8 * x ^ k + 4 * (k : ℤ) * x ^ 2 - 4 * (k : ℤ) * x + 1

theorem curvePoly_def (k : ℕ) (x : ℤ) :
    curvePoly k x = 8 * x ^ k + 4 * (k : ℤ) * x ^ 2 - 4 * (k : ℤ) * x + 1 :=
  rfl

private theorem twoValuedTuple_curve_identity {n k : ℕ} (hk : k ≤ n) (x : ℤ) :
    (2 * (n : ℤ) + 2 * (k : ℤ) * (x - 1) - 1) ^ 2 + 8 * (x ^ k) =
      8 * (((n - k).choose 2 : ℕ) : ℤ) + 8 * ((n : ℤ) - k) * (k : ℤ) * x +
        8 * ((k.choose 2 : ℕ) : ℤ) * x ^ 2 + curvePoly k x := by
  have hch1 := two_mul_choose_two_cast (n - k)
  rw [Nat.cast_sub hk] at hch1
  have hch2 := two_mul_choose_two_cast k
  rw [curvePoly_def]
  calc (2 * (n : ℤ) + 2 * (k : ℤ) * (x - 1) - 1) ^ 2 + 8 * x ^ k
    _ = 4 * (((n : ℤ) - k) * ((n : ℤ) - k - 1)) + 8 * ((n : ℤ) - k) * (k : ℤ) * x +
          4 * ((k : ℤ) * ((k : ℤ) - 1)) * x ^ 2 +
          (8 * x ^ k + 4 * (k : ℤ) * x ^ 2 - 4 * (k : ℤ) * x + 1) := by ring
    _ = 4 * (2 * (((n - k).choose 2 : ℕ) : ℤ)) + 8 * ((n : ℤ) - k) * (k : ℤ) * x +
          4 * (2 * ((k.choose 2 : ℕ) : ℤ)) * x ^ 2 +
          (8 * x ^ k + 4 * (k : ℤ) * x ^ 2 - 4 * (k : ℤ) * x + 1) := by
        rw [hch1, hch2]
    _ = 8 * (((n - k).choose 2 : ℕ) : ℤ) + 8 * ((n : ℤ) - k) * (k : ℤ) * x +
          8 * ((k.choose 2 : ℕ) : ℤ) * x ^ 2 +
          (8 * x ^ k + 4 * (k : ℤ) * x ^ 2 - 4 * (k : ℤ) * x + 1) := by ring

/-- For $1 \leq k < n$ and $x \geq 2$, the two-valued tuple $(\overline{1}_{n-k}, \overline{x}_k)$
belongs to $S(n)$ if and only if $(2n + 2k(x - 1) - 1)^2 = P_k(x)$. -/
theorem twoValuedTuple_mem_solutionSet_iff_curve {n k x : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hx : 2 ≤ x) :
    twoValuedTuple n k x ∈ solutionSet n ↔
      (2 * (n : ℤ) + 2 * (k : ℤ) * ((x : ℤ) - 1) - 1) ^ 2 = curvePoly k (x : ℤ) := by
  have hk_le : k ≤ n := le_of_lt hkn
  have _ := hk1
  have hpos : ∀ j, 0 < twoValuedTuple n k x j := by
    intro j
    rw [twoValuedTuple_eq]
    by_cases hj : j.1 < n - k
    · rw [onesPrefix_apply_of_lt _ hj]; omega
    · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]; omega
  have hmono : Monotone (twoValuedTuple n k x) := by
    intro i j hij
    rw [twoValuedTuple_eq]
    by_cases hj : j.1 < n - k
    · rw [onesPrefix_apply_of_lt _ (lt_of_le_of_lt hij hj), onesPrefix_apply_of_lt _ hj]
    · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]
      by_cases hi : i.1 < n - k
      · rw [onesPrefix_apply_of_lt _ hi]; omega
      · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hi)]
  have hid := twoValuedTuple_curve_identity hk_le (x : ℤ)
  rw [mem_solutionSet_iff, esymmTuple_twoValuedTuple_two hk_le,
    esymmTuple_twoValuedTuple_self hk_le]
  refine ⟨fun h ↦ ?_, fun hcurve ↦ ⟨hpos, hmono, ?_⟩⟩
  · have heqz : 8 * (((n - k).choose 2 + (n - k) * k * x + k.choose 2 * x ^ 2 : ℕ) : ℤ) =
        8 * ((x ^ k : ℕ) : ℤ) := by
      exact_mod_cast congrArg (8 * ·) h.2.2
    push_cast [hk_le] at heqz
    linarith
  · have heqz : 8 * (((n - k).choose 2 + (n - k) * k * x + k.choose 2 * x ^ 2 : ℕ) : ℤ) =
        8 * ((x ^ k : ℕ) : ℤ) := by
      push_cast [hk_le]
      linarith
    have heq8 : 8 * ((n - k).choose 2 + (n - k) * k * x + k.choose 2 * x ^ 2) = 8 * x ^ k := by
      exact_mod_cast heqz
    omega

private theorem first_eq_one_of_six_le {n : ℕ} (hn : 6 ≤ n) {z : Fin n → ℕ}
    (hz : z ∈ solutionSet n) : z ⟨0, by omega⟩ = 1 := by
  by_contra hne1
  have hge2 : ∀ j : Fin n, 2 ≤ z j := by
    intro j
    have h0 : 2 ≤ z ⟨0, by omega⟩ := by
      have := hz.1 ⟨0, by omega⟩
      omega
    exact h0.trans (hz.2.1 (Nat.zero_le j.1))
  let a := z ⟨n - 2, by omega⟩
  let b := z ⟨n - 1, by omega⟩
  have h2_le : esymmTuple z 2 ≤ n.choose 2 * (a * b) := by
    rw [esymmTuple_eq_sum_powersetCard]
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        ∏ j ∈ t, z j ≤ a * b := by
      intro t ht
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
      rw [Finset.prod_pair hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi : i.1 ≤ n - 2 := by
          have : i.1 < j.1 := hlt
          omega
        have hj : j.1 ≤ n - 1 := by omega
        exact Nat.mul_le_mul (hz.2.1 hi) (hz.2.1 hj)
      · have hj : j.1 ≤ n - 2 := by
          have : j.1 < i.1 := hgt
          omega
        have hi : i.1 ≤ n - 1 := by omega
        rw [mul_comm]
        exact Nat.mul_le_mul (hz.2.1 hj) (hz.2.1 hi)
    calc ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ j ∈ t, z j
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (a * b) :=
          Finset.sum_le_sum hterm
      _ = n.choose 2 * (a * b) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hn_ge : 2 ^ (n - 2) * (a * b) ≤ esymmTuple z n := by
    rw [esymmTuple_self]
    let i1 : Fin n := ⟨n - 2, by omega⟩
    let i2 : Fin n := ⟨n - 1, by omega⟩
    let s : Finset (Fin n) := Finset.univ.filter (fun j ↦ j.1 < n - 2)
    have huniv : (Finset.univ : Finset (Fin n)) = insert i1 (insert i2 s) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, i1, i2,
        s, Fin.ext_iff]
      omega
    have hi1 : i1 ∉ insert i2 s := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, i1, i2, s,
        Fin.ext_iff]
      omega
    have hi2 : i2 ∉ s := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, i2, s]
      omega
    have hscard : s.card = n - 2 := by
      have hbij : s = (Finset.range (n - 2)).attachFin (fun m hm ↦ by
          rw [Finset.mem_range] at hm; omega) := by
        ext j
        simp [s, Finset.mem_range]
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    rw [huniv, Finset.prod_insert hi1, Finset.prod_insert hi2]
    have hprod_s : 2 ^ (n - 2) ≤ ∏ j ∈ s, z j := by
      calc 2 ^ (n - 2) = ∏ _ ∈ s, 2 := by rw [Finset.prod_const, hscard]
        _ ≤ ∏ j ∈ s, z j := Finset.prod_le_prod fun j _ ↦ hge2 j
    calc 2 ^ (n - 2) * (a * b) ≤ (∏ j ∈ s, z j) * (a * b) := Nat.mul_le_mul_right _ hprod_s
      _ = a * (b * ∏ j ∈ s, z j) := by ring
  have hlt := choose_two_lt_two_pow_sub_two hn
  have hab : 0 < a * b := by
    have : 2 ≤ a := hge2 ⟨n - 2, by omega⟩
    have : 2 ≤ b := hge2 ⟨n - 1, by omega⟩
    positivity
  have hstrict : n.choose 2 * (a * b) < 2 ^ (n - 2) * (a * b) := (Nat.mul_lt_mul_right hab).mpr hlt
  have heq := hz.2.2
  omega

/-- For $n \geq 6$, $M(n) = 2$ if and only if there exist $k \in \{1, \dots, n-1\}$ and
$x \geq 2$ such that $(2n + 2k(x - 1) - 1)^2 = P_k(x)$. -/
theorem minDistinctCount_eq_two_iff {n : ℕ} (hn : 6 ≤ n) :
    minDistinctCount n = 2 ↔
      ∃ (k x : ℕ), 1 ≤ k ∧ k < n ∧ 2 ≤ x ∧
        (2 * (n : ℤ) + 2 * (k : ℤ) * ((x : ℤ) - 1) - 1) ^ 2 = curvePoly k (x : ℤ) := by
  constructor
  · intro h2
    rw [minDistinctCount_eq] at h2
    have hne : (distinctCount '' solutionSet n).Nonempty :=
      (solutionSet_nonempty (by omega)).image _
    obtain ⟨z, hz, hzeq⟩ := Nat.sInf_mem hne
    rw [h2, distinctCount_eq] at hzeq
    have hz0 : z ⟨0, by omega⟩ = 1 := first_eq_one_of_six_le hn hz
    have h1mem : 1 ∈ Finset.univ.image z := by
      rw [← hz0]
      exact Finset.mem_image_of_mem z (Finset.mem_univ _)
    obtain ⟨x, y, hxy, himg⟩ := Finset.card_eq_two.mp hzeq
    have h1in : (1 : ℕ) ∈ ({x, y} : Finset ℕ) := by
      rw [← himg]
      exact h1mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1in
    obtain ⟨v, hvne1, hvimg⟩ : ∃ v : ℕ, v ≠ 1 ∧ Finset.univ.image z = {1, v} := by
      rcases h1in with rfl | rfl
      · exact ⟨y, hxy.symm, himg⟩
      · exact ⟨x, hxy, by rw [himg, Finset.pair_comm]⟩
    have hv_ge2 : 2 ≤ v := by
      have hvin : v ∈ Finset.univ.image z := by rw [hvimg]; simp
      obtain ⟨jv, _, rfl⟩ := Finset.mem_image.mp hvin
      have hge1 : 1 ≤ z jv := hz0 ▸ hz.2.1 (Nat.zero_le jv.1)
      omega
    let s := Finset.univ.filter (fun j : Fin n ↦ z j = v)
    let k := s.card
    have hk1 : 1 ≤ k := by
      rw [Finset.one_le_card]
      have hvin : v ∈ Finset.univ.image z := by rw [hvimg]; simp
      obtain ⟨jv, _, hjv⟩ := Finset.mem_image.mp hvin
      exact ⟨jv, Finset.mem_filter.mpr ⟨Finset.mem_univ jv, hjv⟩⟩
    have hkn : k < n := by
      have hsub : s ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ s, fun heq ↦ ?_⟩
        have hmem : (⟨0, by omega⟩ : Fin n) ∈ s := by rw [heq]; exact Finset.mem_univ _
        rw [Finset.mem_filter] at hmem
        omega
      simpa using Finset.card_lt_card hsub
    have hzeq_tup : z = twoValuedTuple n k v := by
      ext j
      rw [twoValuedTuple_eq]
      have hval : z j = 1 ∨ z j = v := by
        have hmem : z j ∈ Finset.univ.image z := Finset.mem_image_of_mem z (Finset.mem_univ j)
        rw [hvimg, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
      by_cases hj : j.1 < n - k
      · rw [onesPrefix_apply_of_lt _ hj]
        rcases hval with h1 | hv
        · exact h1
        · exfalso
          have hsub : Finset.Ici j ⊆ s := by
            intro i hi
            rw [Finset.mem_Ici] at hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            have hle : v ≤ z i := hv ▸ hz.2.1 hi
            have hval_i : z i = 1 ∨ z i = v := by
              have hmem : z i ∈ Finset.univ.image z := Finset.mem_image_of_mem z (Finset.mem_univ i)
              rw [hvimg, Finset.mem_insert, Finset.mem_singleton] at hmem
              exact hmem
            omega
          have hcard : n - j.1 ≤ k := by
            simpa [Fin.card_Ici] using Finset.card_le_card hsub
          omega
      · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]
        rcases hval with h1 | hv
        · exfalso
          have hsub : s ⊆ Finset.Ioi j := by
            intro i hi
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_Ioi]
            by_contra hle
            rw [not_lt] at hle
            have := hz.2.1 hle
            omega
          have hcard : k ≤ n - 1 - j.1 := by
            simpa [Fin.card_Ioi] using Finset.card_le_card hsub
          omega
        · exact hv
    rw [hzeq_tup] at hz
    exact ⟨k, v, hk1, hkn, hv_ge2,
      (twoValuedTuple_mem_solutionSet_iff_curve hk1 hkn hv_ge2).mp hz⟩
  · rintro ⟨k, x, hk1, hkn, hx, hcurve⟩
    have hmem : twoValuedTuple n k x ∈ solutionSet n :=
      (twoValuedTuple_mem_solutionSet_iff_curve hk1 hkn hx).mpr hcurve
    have hle2 : minDistinctCount n ≤ 2 := by
      calc minDistinctCount n ≤ distinctCount (twoValuedTuple n k x) :=
            minDistinctCount_le_of_mem hmem
        _ ≤ ({1, x} : Finset ℕ).card := by
            rw [distinctCount_eq]
            refine Finset.card_le_card fun y hy ↦ ?_
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            rw [twoValuedTuple_eq]
            by_cases hj : j.1 < n - k
            · rw [onesPrefix_apply_of_lt _ hj]; simp
            · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]; simp
        _ ≤ 2 := Finset.card_le_two
    have hpos := minDistinctCount_pos (by omega : 3 ≤ n)
    have hne1 := minDistinctCount_ne_one_of_six_le hn
    omega

/-! ### Exact values of $M(n)$ from $C_3$ and $C_4$ -/

/-- $M(3) = 1$, witnessed by $(3, 3, 3) \in S(3)$. -/
theorem minDistinctCount_three_eq_one : minDistinctCount 3 = 1 := by
  have hmem : tuple3 3 3 3 3 ∈ solutionSet 3 :=
    (tuple3_mem_solutionSet_iff (le_rfl) (by omega) (le_rfl) (le_rfl)).mpr (by decide)
  have hle1 : minDistinctCount 3 ≤ 1 := by
    calc minDistinctCount 3 ≤ distinctCount (tuple3 3 3 3 3) := minDistinctCount_le_of_mem hmem
      _ ≤ ({3} : Finset ℕ).card := by
          rw [distinctCount_eq]
          refine Finset.card_le_card fun y hy ↦ ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          rcases fin_ge_sub_three_cases (le_rfl) j (by omega) with h0 | h1 | h2
          · rw [h0, tuple3_apply_third_last (le_rfl)]; simp
          · rw [h1, tuple3_apply_second_last (le_rfl)]; simp
          · rw [h2, tuple3_apply_last (le_rfl)]; simp
      _ = 1 := Finset.card_singleton 3
  have hpos := minDistinctCount_pos (le_rfl)
  omega

/-- $M(11) = 2$, witnessed by $(x, y) = (7, 57) \in C_3(\mathbb{Z})$ giving
$(\overline{1}_8, \overline{7}_3) \in S(11)$. -/
theorem minDistinctCount_eleven_eq_two : minDistinctCount 11 = 2 := by
  rw [minDistinctCount_eq_two_iff (by omega)]
  exact ⟨3, 7, by omega, by omega, by omega, by norm_num [curvePoly]⟩

/-- $M(47) = 2$, witnessed by $(x, y) = (7, 141) \in C_4(\mathbb{Z})$ giving
$(\overline{1}_{43}, \overline{7}_4) \in S(47)$. -/
theorem minDistinctCount_fortyseven_eq_two : minDistinctCount 47 = 2 := by
  rw [minDistinctCount_eq_two_iff (by omega)]
  exact ⟨4, 7, by omega, by omega, by omega, by norm_num [curvePoly]⟩

/-- $M(41156) = 2$, witnessed by $(x, y) = (172, 83679) \in C_4(\mathbb{Z})$ giving
$(\overline{1}_{41152}, \overline{172}_4) \in S(41156)$. -/
theorem minDistinctCount_41156_eq_two : minDistinctCount 41156 = 2 := by
  rw [minDistinctCount_eq_two_iff (by omega)]
  exact ⟨4, 172, by omega, by omega, by omega, by norm_num [curvePoly]⟩

/-! ### Asymptotic bounds on $\limsup M(n)$ and $\liminf M(n)$ -/

/-- For every $n \geq 3$, the solution $(\overline{1}_{n-3}, 2, n, \frac{1}{2}n(3n-5)) \in S(n)$
gives $M(n) \leq 4$. -/
theorem minDistinctCount_le_four {n : ℕ} (hn : 3 ≤ n) : minDistinctCount n ≤ 4 := by
  set z : ℕ := n * (3 * n - 5) / 2
  have hmem := witness4_mem_solutionSet hn
  calc minDistinctCount n ≤ distinctCount (tuple3 n 2 n z) := minDistinctCount_le_of_mem hmem
    _ ≤ ({1, 2, n, z} : Finset ℕ).card := by
        rw [distinctCount_eq]
        refine Finset.card_le_card fun y hy ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hj : j.1 < n - 3
        · rw [tuple3_apply_of_lt hj]; simp
        · rcases fin_ge_sub_three_cases hn j hj with h0 | h1 | h2
          · rw [h0, tuple3_apply_third_last hn]; simp
          · rw [h1, tuple3_apply_second_last hn]; simp
          · rw [h2, tuple3_apply_last hn]; simp
    _ ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
        have h2 : ({n, z} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega

/-- $\limsup_{n \to +\infty} M(n) \leq 4$. -/
theorem limsup_minDistinctCount_le_four :
    Filter.limsup (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop ≤ 4 := by
  refine Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  exact_mod_cast minDistinctCount_le_four hn

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | m + 1 => (5 * (pellPair m).1 + (pellPair m).2, 24 * (pellPair m).1 + 5 * (pellPair m).2)

private theorem pellPair_eq (m : ℕ) :
    ((pellPair m).2 : ℤ) ^ 2 - 24 * ((pellPair m).1 : ℤ) ^ 2 = 1 := by
  induction m with
  | zero => norm_num [pellPair]
  | succ m ih =>
    dsimp only [pellPair]
    push_cast
    calc (24 * ((pellPair m).1 : ℤ) + 5 * ((pellPair m).2 : ℤ)) ^ 2 -
          24 * (5 * ((pellPair m).1 : ℤ) + ((pellPair m).2 : ℤ)) ^ 2
      _ = ((pellPair m).2 : ℤ) ^ 2 - 24 * ((pellPair m).1 : ℤ) ^ 2 := by ring
      _ = 1 := ih

private theorem pellPair_snd_mod_six (m : ℕ) :
    (pellPair (2 * m + 1)).2 % 6 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hstep]
    set a := (pellPair (2 * m + 1)).1
    set b := (pellPair (2 * m + 1)).2
    change (24 * (5 * a + b) + 5 * (24 * a + 5 * b)) % 6 = 1
    omega

private theorem pellPair_fst_ge (m : ℕ) : m + 1 ≤ (pellPair m).1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    dsimp only [pellPair]
    have hy_pos : 1 ≤ (pellPair m).2 := by
      have heq := pellPair_eq m
      by_contra h0
      have hz : (pellPair m).2 = 0 := by omega
      rw [hz] at heq
      simp at heq
      nlinarith
    omega

private theorem pellPair_snd_ge (m : ℕ) : 49 + 10 * m ≤ (pellPair (m + 1)).2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    dsimp only [pellPair] at ih ⊢
    omega

private theorem pellWitness_exists (m : ℕ) :
    ∃ n : ℕ, m + 42 ≤ n ∧ minDistinctCount n ≤ 3 := by
  set a := (pellPair (2 * m + 1)).1
  set b := (pellPair (2 * m + 1)).2
  have hb_mod : b % 6 = 1 := pellPair_snd_mod_six m
  have hp : (b : ℤ) ^ 2 - 24 * (a : ℤ) ^ 2 = 1 := pellPair_eq (2 * m + 1)
  have hb_ge : 49 + 20 * m ≤ b := by
    have h := pellPair_snd_ge (2 * m)
    omega
  set d := 5 * a
  set y := 5 * b
  have hmod : (y + 7) % 6 = 0 := by omega
  set n := (y + 7) / 6
  have hn6 : 6 * n = y + 7 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have hn_ge : m + 42 ≤ n := by
    have h6n : 6 * (m + 42) ≤ 6 * n := by
      rw [hn6]
      dsimp only [y]
      omega
    omega
  set x := n + d - 1
  have hmem : tuple3 n 2 x x ∈ solutionSet n := by
    rw [tuple3_mem_solutionSet_iff (by omega) (by omega) (by omega) (le_rfl)]
    have hpell : (y : ℤ) ^ 2 - 24 * (d : ℤ) ^ 2 = 25 := by
      dsimp only [y, d]
      push_cast
      calc (5 * (b : ℤ)) ^ 2 - 24 * (5 * (a : ℤ)) ^ 2
        _ = 25 * ((b : ℤ) ^ 2 - 24 * (a : ℤ) ^ 2) := by ring
        _ = 25 := by rw [hp]; ring
    have hn6z : 6 * (n : ℤ) = (y : ℤ) + 7 := by exact_mod_cast hn6
    have hch : 2 * (((n - 3).choose 2 : ℕ) : ℤ) = ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
      have h0 := two_mul_choose_two_cast (n - 3)
      rw [Nat.cast_sub (by omega : 3 ≤ n)] at h0
      rw [h0]
      norm_num
      omega
    have hxz : (x : ℤ) = (n : ℤ) + (d : ℤ) - 1 := by
      dsimp only [x]
      zify [(by omega : 1 ≤ n + d)]
    have heqz : 24 * (((n - 3).choose 2 + (n - 3) * (2 + x + x) +
        (2 * x + 2 * x + x * x) : ℕ) : ℤ) = 24 * ((2 * x * x : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub (by omega : 3 ≤ n), hxz]
      calc 24 * ((((n - 3).choose 2 : ℕ) : ℤ) + ((n : ℤ) - 3) * (2 + ((n : ℤ) + (d : ℤ) - 1) +
            ((n : ℤ) + (d : ℤ) - 1)) + (2 * ((n : ℤ) + (d : ℤ) - 1) +
            2 * ((n : ℤ) + (d : ℤ) - 1) + ((n : ℤ) + (d : ℤ) - 1) * ((n : ℤ) + (d : ℤ) - 1)))
        _ = 12 * (2 * (((n - 3).choose 2 : ℕ) : ℤ)) +
              24 * ((n : ℤ) - 3) * (2 * (n : ℤ) + 2 * (d : ℤ)) +
              24 * (4 * ((n : ℤ) + (d : ℤ) - 1) + ((n : ℤ) + (d : ℤ) - 1) ^ 2) := by ring
        _ = 12 * (((n : ℤ) - 3) * ((n : ℤ) - 4)) +
              24 * ((n : ℤ) - 3) * (2 * (n : ℤ) + 2 * (d : ℤ)) +
              24 * (4 * ((n : ℤ) + (d : ℤ) - 1) + ((n : ℤ) + (d : ℤ) - 1) ^ 2) := by rw [hch]
        _ = 24 * (2 * ((n : ℤ) + (d : ℤ) - 1) * ((n : ℤ) + (d : ℤ) - 1)) +
              ((6 * (n : ℤ) + (y : ℤ) - 7) * (6 * (n : ℤ) - ((y : ℤ) + 7)) +
                ((y : ℤ) ^ 2 - 24 * (d : ℤ) ^ 2 - 25)) := by ring
        _ = 24 * (2 * ((n : ℤ) + (d : ℤ) - 1) * ((n : ℤ) + (d : ℤ) - 1)) := by
            rw [hn6z, hpell]; ring
    have heq_nat : 24 * ((n - 3).choose 2 + (n - 3) * (2 + x + x) + (2 * x + 2 * x + x * x)) =
        24 * (2 * x * x) := by
      exact_mod_cast heqz
    omega
  refine ⟨n, hn_ge, ?_⟩
  calc minDistinctCount n ≤ distinctCount (tuple3 n 2 x x) := minDistinctCount_le_of_mem hmem
    _ ≤ ({1, 2, x} : Finset ℕ).card := by
        rw [distinctCount_eq]
        refine Finset.card_le_card fun w hw ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
        by_cases hj : j.1 < n - 3
        · rw [tuple3_apply_of_lt hj]; simp
        · rcases fin_ge_sub_three_cases (by omega : 3 ≤ n) j hj with h0 | h1 | h2
          · rw [h0, tuple3_apply_third_last (by omega)]; simp
          · rw [h1, tuple3_apply_second_last (by omega)]; simp
          · rw [h2, tuple3_apply_last (by omega)]; simp
    _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 : ({2, x} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega

/-- $\liminf_{n \to +\infty} M(n) \leq 3$. -/
theorem liminf_minDistinctCount_le_three :
    Filter.liminf (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop ≤ 3 := by
  refine Filter.liminf_le_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hle3⟩ := pellWitness_exists N
  refine ⟨n, by omega, ?_⟩
  exact_mod_cast hle3

/-! ### Arbitrary extension theorem and unboundedness of $\max |X_n|$ -/

private theorem sum_add_two_le_prod_of_three_le {m : ℕ} (hm : 3 ≤ m) (y : Fin m → ℕ)
    (hy : ∀ j, 2 ≤ y j) : ∑ j, y j + 2 ≤ ∏ j, y j := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.sum_univ_three, Fin.prod_univ_three]
    have h0 : 2 ≤ y 0 := hy 0
    have h1 : 2 ≤ y 1 := hy 1
    have h2 : 2 ≤ y 2 := hy 2
    have h12 : y 1 + y 2 ≤ y 1 * y 2 := by nlinarith
    have h12_ge : 4 ≤ y 1 * y 2 := by omega
    nlinarith
  | succ m hm ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have htail := ih (Fin.tail y) (fun j ↦ hy (Fin.succ j))
    change ∑ i : Fin m, y (Fin.succ i) + 2 ≤ ∏ i : Fin m, y (Fin.succ i) at htail
    have h0 : 2 ≤ y 0 := hy 0
    have hprod_ge : 2 ≤ ∏ i : Fin m, y (Fin.succ i) := by
      let idx0 : Fin m := ⟨0, by omega⟩
      have hge1 : 2 ≤ y (Fin.succ idx0) := hy _
      have hle : y (Fin.succ idx0) ≤ ∑ i : Fin m, y (Fin.succ i) :=
        Finset.single_le_sum (f := fun i : Fin m ↦ y (Fin.succ i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx0)
      omega
    nlinarith

private theorem esymmTuple_snoc_one {m : ℕ} (y : Fin m → ℕ) (Y : ℕ) :
    esymmTuple (Fin.snoc y Y) 1 = esymmTuple y 1 + Y := by
  simp only [esymmTuple_one, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem esymmTuple_snoc_two {m : ℕ} (y : Fin m → ℕ) (Y : ℕ) :
    esymmTuple (Fin.snoc y Y) 2 = esymmTuple y 2 + Y * esymmTuple y 1 := by
  have hsq1 := sq_sum_eq_sum_sq_add_two_mul_esymmTuple_two (Fin.snoc y Y)
  have hsq2 := sq_sum_eq_sum_sq_add_two_mul_esymmTuple_two y
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hsq1
  rw [esymmTuple_one]
  nlinarith

private theorem esymmTuple_snoc_self {m : ℕ} (y : Fin m → ℕ) (Y : ℕ) :
    esymmTuple (Fin.snoc y Y) (m + 1) = esymmTuple y m * Y := by
  simp only [esymmTuple_self, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- For each $m \geq 2$ and non-decreasing $\overline{Y}_m \in \mathbb{N}_{\geq 2}^m \setminus
\{(2, 2), (2, 3)\}$, setting $k = \sigma_m(\overline{Y}_m) - \sigma_1(\overline{Y}_m) - 1$
and $Y = \binom{k}{2} + \sigma_2(\overline{Y}_m) + k \sigma_1(\overline{Y}_m)$ gives
$k, Y \in \mathbb{N}_+$ with $y_m \leq Y$ and $(\overline{1}_k, \overline{Y}_m, Y) \in S(k+m+1)$.
-/
theorem exists_extension_mem_solutionSet {m : ℕ} (hm : 2 ≤ m) (y : Fin m → ℕ)
    (hy2 : ∀ j, 2 ≤ y j) (hmono : Monotone y)
    (hne : ¬(m = 2 ∧ y ⟨0, by omega⟩ = 2 ∧ (y ⟨1, by omega⟩ = 2 ∨ y ⟨1, by omega⟩ = 3))) :
    let k := esymmTuple y m - esymmTuple y 1 - 1
    let Y := k.choose 2 + esymmTuple y 2 + k * esymmTuple y 1
    0 < k ∧ 0 < Y ∧ y ⟨m - 1, by omega⟩ ≤ Y ∧
      onesPrefix (k + m + 1) (m + 1) (Fin.snoc y Y) ∈ solutionSet (k + m + 1) := by
  dsimp only
  set k := esymmTuple y m - esymmTuple y 1 - 1
  set Y := k.choose 2 + esymmTuple y 2 + k * esymmTuple y 1
  have hsum_le_prod : esymmTuple y 1 + 2 ≤ esymmTuple y m := by
    rw [esymmTuple_one, esymmTuple_self]
    rcases eq_or_lt_of_le hm with rfl | hm3
    · rw [Fin.sum_univ_two, Fin.prod_univ_two]
      have h0 : 2 ≤ y 0 := hy2 0
      have h1 : 2 ≤ y 1 := hy2 1
      have h01 : y 0 ≤ y 1 := hmono (Fin.zero_le 1)
      have hnot : ¬(y 0 = 2 ∧ (y 1 = 2 ∨ y 1 = 3)) := fun h ↦ hne ⟨rfl, h.1, h.2⟩
      by_cases hy0 : y 0 = 2
      · have : 4 ≤ y 1 := by omega
        nlinarith
      · have : 3 ≤ y 0 := by omega
        nlinarith
    · exact sum_add_two_le_prod_of_three_le hm3 y hy2
  have hk_pos : 0 < k := by omega
  have hlast_le : y ⟨m - 1, by omega⟩ ≤ Y := by
    have hle1 : y ⟨m - 1, by omega⟩ ≤ esymmTuple y 1 := by
      rw [esymmTuple_one]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hle2 : esymmTuple y 1 ≤ k * esymmTuple y 1 := Nat.le_mul_of_pos_left _ hk_pos
    omega
  have hY_pos : 0 < Y := by
    have := hy2 ⟨m - 1, by omega⟩
    omega
  refine ⟨hk_pos, hY_pos, hlast_le, ?_⟩
  have hsnoc_mono : Monotone (Fin.snoc y Y) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_rfl
      | cast i' =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hi'_le : i'.1 ≤ m - 1 := by have := i'.2; omega
        exact (hmono hi'_le).trans hlast_le
    | cast j' =>
      induction i using Fin.lastCases with
      | last =>
        have hle : m ≤ j'.1 := hij
        omega
      | cast i' =>
        simp only [Fin.snoc_castSucc]
        exact hmono (Fin.castSucc_le_castSucc_iff.mp hij)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.1 < k + m + 1 - (m + 1)
    · rw [onesPrefix_apply_of_lt _ hj]; omega
    · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]
      refine Fin.lastCases ?_ (fun i ↦ ?_) ⟨j.1 - (k + m + 1 - (m + 1)), by omega⟩
      · simp [hY_pos]
      · simp only [Fin.snoc_castSucc]
        have := hy2 i
        omega
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    by_cases hj : j.1 < k + m + 1 - (m + 1)
    · rw [onesPrefix_apply_of_lt _ (lt_of_le_of_lt hij' hj), onesPrefix_apply_of_lt _ hj]
    · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hj)]
      by_cases hi : i.1 < k + m + 1 - (m + 1)
      · rw [onesPrefix_apply_of_lt _ hi]
        refine Fin.lastCases ?_ (fun l ↦ ?_) ⟨j.1 - (k + m + 1 - (m + 1)), by omega⟩
        · simp; omega
        · simp only [Fin.snoc_castSucc]
          have := hy2 l
          omega
      · rw [onesPrefix_apply_of_le _ (Nat.not_lt.mp hi)]
        exact hsnoc_mono (Nat.sub_le_sub_right hij' _)
  · have hle_len : m + 1 ≤ k + m + 1 := by omega
    have hsub_len : k + m + 1 - (m + 1) = k := by omega
    rw [esymmTuple_onesPrefix_two hle_len, esymmTuple_onesPrefix_self hle_len, hsub_len,
      esymmTuple_snoc_one, esymmTuple_snoc_two, esymmTuple_snoc_self]
    have hk_id : k + esymmTuple y 1 + 1 = esymmTuple y m := by omega
    calc k.choose 2 + k * (esymmTuple y 1 + Y) + (esymmTuple y 2 + Y * esymmTuple y 1)
      _ = Y + (k + esymmTuple y 1) * Y := by dsimp only [Y]; ring
      _ = (k + esymmTuple y 1 + 1) * Y := by ring
      _ = esymmTuple y m * Y := by rw [hk_id]

/-- $\limsup_{n \to +\infty} \max_{\overline{X}_n \in S(n)} |X_n| = +\infty$. -/
theorem limsup_maxDistinctCount_eq_top :
    Filter.limsup (fun n ↦ ((sSup (distinctCount '' solutionSet n) : ℕ) : EReal))
      Filter.atTop = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun B hB ↦ ?_
  obtain ⟨N, hNB⟩ : ∃ N : ℕ, B < (N : EReal) := by
    cases B with
    | bot => exact ⟨0, by simp⟩
    | top => exact absurd hB (lt_irrefl ⊤)
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt r
      exact ⟨N, EReal.coe_lt_coe_iff.mpr hN⟩
  refine hNB.trans_le (Filter.le_limsup_of_frequently_le ?_)
  rw [Filter.frequently_atTop]
  intro N₀
  let m := max (max N 3) N₀
  let y : Fin m → ℕ := fun j ↦ j.1 + 2
  have hm2 : 2 ≤ m := by omega
  have hy2 : ∀ j : Fin m, 2 ≤ y j := fun j ↦ by simp [y]
  have hmono : Monotone y := fun _ _ hij ↦ Nat.add_le_add_right hij 2
  have hne : ¬(m = 2 ∧ y ⟨0, by omega⟩ = 2 ∧ (y ⟨1, by omega⟩ = 2 ∨ y ⟨1, by omega⟩ = 3)) := by
    omega
  obtain ⟨hk_pos, _, _, hmem⟩ := exists_extension_mem_solutionSet hm2 y hy2 hmono hne
  set k := esymmTuple y m - esymmTuple y 1 - 1
  set Y := k.choose 2 + esymmTuple y 2 + k * esymmTuple y 1
  let n := k + m + 1
  have hn_sub : n - (m + 1) = k := by dsimp only [n]; omega
  let w := onesPrefix n (m + 1) (Fin.snoc y Y)
  have hm1_lt_Y : m + 1 < Y := by
    have h0 : y ⟨0, by omega⟩ = 2 := rfl
    have hlast : y ⟨m - 1, by omega⟩ = m + 1 := by simp [y]; omega
    have hsum_gt : m + 1 < esymmTuple y 1 := by
      rw [esymmTuple_one]
      have hpair : ∑ j ∈ ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)), y j ≤
          ∑ j : Fin m, y j :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair (by simp [Fin.ext_iff]; omega), h0, hlast] at hpair
      omega
    have hle_mul : esymmTuple y 1 ≤ k * esymmTuple y 1 := Nat.le_mul_of_pos_left _ hk_pos
    omega
  have hsub_img : insert Y (Finset.Icc 1 (m + 1)) ⊆ Finset.univ.image w := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_Icc] at hv
    rcases hv with rfl | ⟨hv1, hvm1⟩
    · refine Finset.mem_image.mpr ⟨⟨k + m, by dsimp only [n]; omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [w]
      rw [onesPrefix_apply_of_le _ (by dsimp only; omega)]
      have hidx : (⟨k + m - (n - (m + 1)), by rw [hn_sub]; omega⟩ : Fin (m + 1)) =
          Fin.last m := by
        ext; dsimp only [Fin.last]; rw [hn_sub]; omega
      rw [hidx, Fin.snoc_last]
    · rcases eq_or_lt_of_le hv1 with rfl | hv2
      · refine Finset.mem_image.mpr ⟨⟨0, by dsimp only [n]; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [w]
        rw [onesPrefix_apply_of_lt _ (by dsimp only; omega)]
      · refine Finset.mem_image.mpr
          ⟨⟨k + (v - 2), by dsimp only [n]; omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [w]
        rw [onesPrefix_apply_of_le _ (by dsimp only; omega)]
        have hidx : (⟨k + (v - 2) - (n - (m + 1)), by rw [hn_sub]; omega⟩ : Fin (m + 1)) =
            Fin.castSucc ⟨v - 2, by omega⟩ := by
          ext; dsimp only [Fin.val_castSucc]; rw [hn_sub]; omega
        rw [hidx, Fin.snoc_castSucc]
        simp [y]; omega
  have hnotmem : Y ∉ Finset.Icc 1 (m + 1) := by
    rw [Finset.mem_Icc]
    omega
  have hcard_le : m + 2 ≤ distinctCount w := by
    calc m + 2 = (insert Y (Finset.Icc 1 (m + 1))).card := by
          rw [Finset.card_insert_of_notMem hnotmem, Nat.card_Icc]
          omega
      _ ≤ (Finset.univ.image w).card := Finset.card_le_card hsub_img
      _ = distinctCount w := rfl
  have hbdd : BddAbove (distinctCount '' solutionSet n) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [distinctCount_eq]
    exact (Finset.card_image_le).trans (by simp)
  have hle_sSup : N ≤ sSup (distinctCount '' solutionSet n) := by
    have : distinctCount w ≤ sSup (distinctCount '' solutionSet n) :=
      le_csSup hbdd ⟨w, hmem, rfl⟩
    omega
  refine ⟨n, by dsimp only [n]; omega, ?_⟩
  exact_mod_cast hle_sSup

/-! ### Open conjectures from Section 4 -/

/-- Disproof of the literal candidate list $\{3, 4, 5, 11, 41156\}$ stated in Conjecture 4.4 of
Miska and Ulas (arXiv:2203.03942): $M(3) = 1 \neq 2$ and $M(47) = 2$. -/
theorem not_conjectureValuesM2_paper :
    ¬ ((∀ n ≥ 3, minDistinctCount n = 2 ↔ n ∈ ({3, 4, 5, 11, 41156} : Set ℕ)) ∧
      Filter.liminf (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop = 3) := by
  rintro ⟨h, _⟩
  have h47 : (47 : ℕ) ∈ ({3, 4, 5, 11, 41156} : Set ℕ) :=
    (h 47 (by omega)).mp minDistinctCount_fortyseven_eq_two
  simp at h47

/-- Repaired Conjecture 4.4 of Miska and Ulas (arXiv:2203.03942): the values of $n \geq 3$ with
$M(n) = 2$ are precisely $n \in \{4, 5, 11, 47, 41156\}$ (repairing the source list
$n = 3, 4, 5, 11, 41156$, since $M(3) = 1$ and $M(47) = 2$), and consequently
$\liminf_{n \to +\infty} M(n) = 3$. -/
def ConjectureValuesM2 : Prop :=
  (∀ n ≥ 3, minDistinctCount n = 2 ↔ n ∈ ({4, 5, 11, 47, 41156} : Set ℕ)) ∧
    Filter.liminf (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop = 3

theorem conjectureValuesM2_def :
    ConjectureValuesM2 ↔
      (∀ n ≥ 3, minDistinctCount n = 2 ↔ n ∈ ({4, 5, 11, 47, 41156} : Set ℕ)) ∧
        Filter.liminf (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop = 3 :=
  Iff.rfl

/-- Conjecture 4.5 of Miska and Ulas (arXiv:2203.03942): $\limsup_{n \to +\infty} M(n) = 4$. -/
def ConjectureLimsupMEqFour : Prop :=
  Filter.limsup (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop = 4

theorem conjectureLimsupMEqFour_def :
    ConjectureLimsupMEqFour ↔
      Filter.limsup (fun n ↦ (minDistinctCount n : EReal)) Filter.atTop = 4 :=
  Iff.rfl

/-- Conjecture 4.8 of Miska and Ulas (arXiv:2203.03942): for $n \geq 4$ and any non-decreasing
positive integer tuple $\overline{X}_n = (x_1, \dots, x_n)$ with
$m = \sigma_3(\overline{X}_n) = \sigma_n(\overline{X}_n)$, we have
$12 m \leq 3021 n^6 - 77575 n^5 + 920361 n^4 - 6235705 n^3 + 24764202 n^2 - 53664304 n + 48986640$
and $12 x_n \leq 27 n^4 - 190 n^3 + 471 n^2 - 500 n + 216$. -/
def ConjectureSigmaThreeBounds : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (x : Fin n → ℕ), (∀ j, 0 < x j) → Monotone x →
    ∀ (m : ℕ), m = esymmTuple x 3 → esymmTuple x 3 = esymmTuple x n →
      12 * (m : ℤ) ≤ 3021 * (n : ℤ) ^ 6 - 77575 * (n : ℤ) ^ 5 + 920361 * (n : ℤ) ^ 4 -
        6235705 * (n : ℤ) ^ 3 + 24764202 * (n : ℤ) ^ 2 - 53664304 * (n : ℤ) + 48986640 ∧
      12 * (x ⟨n - 1, by omega⟩ : ℤ) ≤
        27 * (n : ℤ) ^ 4 - 190 * (n : ℤ) ^ 3 + 471 * (n : ℤ) ^ 2 - 500 * (n : ℤ) + 216

theorem conjectureSigmaThreeBounds_def :
    ConjectureSigmaThreeBounds ↔
      ∀ (n : ℕ) (hn : 4 ≤ n) (x : Fin n → ℕ), (∀ j, 0 < x j) → Monotone x →
        ∀ (m : ℕ), m = esymmTuple x 3 → esymmTuple x 3 = esymmTuple x n →
          12 * (m : ℤ) ≤ 3021 * (n : ℤ) ^ 6 - 77575 * (n : ℤ) ^ 5 + 920361 * (n : ℤ) ^ 4 -
            6235705 * (n : ℤ) ^ 3 + 24764202 * (n : ℤ) ^ 2 - 53664304 * (n : ℤ) + 48986640 ∧
          12 * (x ⟨n - 1, by omega⟩ : ℤ) ≤
            27 * (n : ℤ) ^ 4 - 190 * (n : ℤ) ^ 3 + 471 * (n : ℤ) ^ 2 - 500 * (n : ℤ) + 216 :=
  Iff.rfl

end Papers.arxiv_2203_03942

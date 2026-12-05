module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang-Yu Ma, "A Note on Additive
   Complements", arXiv:2205.04128, https://arxiv.org/abs/2205.04128. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04128.MainLemma

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Block-Radix Construction for Irrational Limit Superiors (`arxiv-2205.04128`)

This module constructs and analyzes the block-concatenated radix sequence
`b_k = (d_1, c, d_2, d_1, c, d_3, d_2, d_1, c, ...)` parameterized by binary choice sequences
`σ : ℕ → Bool` (`d_i ∈ {a, b}`), proves convergence of the subsequence `D_{k_j}` to
`Δ(σ) / c`, establishes the off-subsequence lower bound `D_t ≥ 1 / (2b)`, evaluates
`limsup A(x)B(x)/x = 2 / (1 + Δ(σ) / c) ∈ (16/9, 2)`, and proves injectivity of `σ ↦ Δ(σ)`.

## Main declarations

- `Papers.arxiv_2205_04128.deltaLimit`: convergent alternating limit `Δ(a, b, σ)` for binary
  sequences `σ : ℕ → Bool`.
- `Papers.arxiv_2205_04128.deltaLimit_spec`: limit characterization of `deltaLimit`.
- `Papers.arxiv_2205_04128.deltaLimit_bounds`: bounds `1 / 2 ≤ Δ(a, b, σ) < 1`.
- `Papers.arxiv_2205_04128.deltaLimit_injective`: injectivity of `σ ↦ Δ(a, b, σ)` when
  `2 ≤ a` and `a + 2 ≤ b`.
- `Papers.arxiv_2205_04128.blockRadix_ratio_mem_scriptL`: `\mathcal{L}` membership and
  interval bound `2 / (1 + Δ(a, b, σ) / c) ∈ (16/9, 2)` when `2 ≤ a`, `a + 2 ≤ b`, and
  `2 * b < c`.

## Source correspondence

Corresponds to the proof construction for Theorem 1.2 (`main.tex:136-197`) in
`main.tex` (`arXiv:2205.04128`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_04128

open Filter

section BlockRadixConstruction

private def seqD (a b : ℕ) (σ : ℕ → Bool) (i : ℕ) : ℕ :=
  if σ i then b else a

private lemma seqD_ge {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (σ : ℕ → Bool) (i : ℕ) :
    a ≤ seqD a b σ i ∧ seqD a b σ i ≤ b ∧ 2 ≤ seqD a b σ i := by
  dsimp only [seqD]
  split_ifs <;> omega

private def blockEnd : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockEnd j + (j + 2)

private lemma blockEnd_zero : blockEnd 0 = 0 := rfl

private lemma blockEnd_succ (j : ℕ) : blockEnd (j + 1) = blockEnd j + (j + 2) := rfl

private lemma blockEnd_strictMono : StrictMono blockEnd := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [blockEnd_succ]
  omega

private lemma le_blockEnd_succ (k : ℕ) : k ≤ blockEnd (k + 1) := by
  induction k with
  | zero => simp [blockEnd]
  | succ k ih => rw [blockEnd_succ]; omega

private lemma exists_le_blockEnd_succ (k : ℕ) : ∃ j, k ≤ blockEnd (j + 1) :=
  ⟨k, le_blockEnd_succ k⟩

private def blockIdx (k : ℕ) : ℕ :=
  Nat.find (exists_le_blockEnd_succ k)

private lemma blockIdx_spec {k : ℕ} (hk : 1 ≤ k) :
    blockEnd (blockIdx k) < k ∧ k ≤ blockEnd (blockIdx k + 1) := by
  classical
  have hle : k ≤ blockEnd (blockIdx k + 1) := Nat.find_spec (exists_le_blockEnd_succ k)
  refine ⟨?_, hle⟩
  cases hj : blockIdx k with
  | zero => rw [blockEnd_zero]; exact hk
  | succ j =>
    by_contra hnot
    have hle_j : k ≤ blockEnd (j + 1) := Nat.le_of_not_lt hnot
    have hmin : ¬ (k ≤ blockEnd (j + 1)) := by
      have hlt : j < blockIdx k := by rw [hj]; exact Nat.lt_succ_self j
      exact Nat.find_min (exists_le_blockEnd_succ k) hlt
    exact hmin hle_j

private lemma blockIdx_unique {k j : ℕ} (hlo : blockEnd j < k) (hhi : k ≤ blockEnd (j + 1)) :
    blockIdx k = j := by
  have hk : 1 ≤ k := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hspec := blockIdx_spec hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : blockEnd (blockIdx k + 1) ≤ blockEnd j := blockEnd_strictMono.monotone hlt
    omega
  · have hmono : blockEnd (j + 1) ≤ blockEnd (blockIdx k) := blockEnd_strictMono.monotone hgt
    omega

private def blockRadix (a b c : ℕ) (σ : ℕ → Bool) (k : ℕ) : ℕ :=
  if k = 0 then 1
  else
    let j := blockIdx k
    if k = blockEnd (j + 1) then c
    else seqD a b σ (blockEnd (j + 1) - k - 1)

private lemma blockRadix_zero (a b c : ℕ) (σ : ℕ → Bool) : blockRadix a b c σ 0 = 1 := rfl

private lemma blockRadix_blockEnd (a b c : ℕ) (σ : ℕ → Bool) (j : ℕ) :
    blockRadix a b c σ (blockEnd (j + 1)) = c := by
  have hk1 : 1 ≤ blockEnd (j + 1) := by rw [blockEnd_succ]; omega
  have hidx : blockIdx (blockEnd (j + 1)) = j :=
    blockIdx_unique (blockEnd_strictMono (Nat.lt_succ_self j)) le_rfl
  dsimp only [blockRadix]
  rw [ite_eq_right (by omega), hidx]
  simp

private lemma blockRadix_sub (a b c : ℕ) (σ : ℕ → Bool) {j i : ℕ} (hi1 : 1 ≤ i)
    (hij : i ≤ j + 1) :
    blockRadix a b c σ (blockEnd (j + 1) - i) = seqD a b σ (i - 1) := by
  have hk_gt : blockEnd j < blockEnd (j + 1) - i := by rw [blockEnd_succ]; omega
  have hk_le : blockEnd (j + 1) - i ≤ blockEnd (j + 1) := Nat.sub_le _ _
  have hidx : blockIdx (blockEnd (j + 1) - i) = j := blockIdx_unique hk_gt hk_le
  have hne0 : blockEnd (j + 1) - i ≠ 0 := by omega
  have hne_end : blockEnd (j + 1) - i ≠ blockEnd (j + 1) := by omega
  dsimp only [blockRadix]
  rw [ite_eq_right hne0, hidx, ite_eq_right hne_end]
  congr 1
  omega

private lemma blockRadix_mem_abc (a b c : ℕ) (σ : ℕ → Bool) {k : ℕ} (hk : 1 ≤ k) :
    blockRadix a b c σ k = a ∨ blockRadix a b c σ k = b ∨ blockRadix a b c σ k = c := by
  dsimp only [blockRadix]
  rw [ite_eq_right (by omega)]
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · dsimp only [seqD]; split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

private lemma blockRadix_admissible (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (σ : ℕ → Bool) :
    IsAdmissibleRadix (blockRadix a b c σ) := by
  refine isAdmissibleRadix_iff.mpr ⟨blockRadix_zero a b c σ, fun k hk ↦ ?_⟩
  rcases blockRadix_mem_abc a b c σ hk with h | h | h <;> rw [h] <;> omega

private noncomputable def altPartialSum (a b : ℕ) (σ : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ)

private lemma altPartialSum_cauchy (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (σ : ℕ → Bool) :
    CauchySeq (altPartialSum a b σ) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  rw [Real.dist_eq, abs_sub_comm, altPartialSum, altPartialSum]
  have hsplit : ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ) -
        ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i / ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ) =
      (-1 : ℝ) ^ m * ∑ s ∈ Finset.range (n - m),
        (-1 : ℝ) ^ s * (1 / ∏ r ∈ Finset.range (m + s), (seqD a b σ r : ℝ)) := by
    have hrange := Finset.sum_range_add (fun i ↦
      (-1 : ℝ) ^ i / ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ)) m (n - m)
    rw [Nat.add_sub_cancel' hmn] at hrange
    rw [hrange, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_add, div_eq_mul_inv, one_div]
    ring
  rw [hsplit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let u : ℕ → ℝ := fun s ↦ 1 / ∏ r ∈ Finset.range (m + s), (seqD a b σ r : ℝ)
  have hu_nn : ∀ s, 0 ≤ u s := fun s ↦ by dsimp only [u]; positivity
  have hu_anti : ∀ s, u (s + 1) ≤ u s := fun s ↦ by
    dsimp only [u]
    have hpos : 0 < ∏ r ∈ Finset.range (m + s), (seqD a b σ r : ℝ) :=
      Finset.prod_pos fun r _ ↦ by
        have := (seqD_ge ha hab σ r).2.2
        exact_mod_cast (by omega : 0 < seqD a b σ r)
    have hge1 : (1 : ℝ) ≤ (seqD a b σ (m + s) : ℝ) := by
      have := (seqD_ge ha hab σ (m + s)).2.2
      exact_mod_cast (by omega : 1 ≤ seqD a b σ (m + s))
    rw [show m + (s + 1) = (m + s) + 1 by omega, Finset.prod_range_succ]
    exact div_le_div_of_nonneg_left zero_le_one hpos (le_mul_of_one_le_right hpos.le hge1)
  have hbd := alternating_antitone_sum_bounds hu_nn hu_anti (n - m)
  rw [abs_of_nonneg hbd.1]
  have hle_u0 : ∑ s ∈ Finset.range (n - m), (-1 : ℝ) ^ s * u s ≤ u 0 := by
    refine hbd.2.trans ?_
    split_ifs
    · exact hu_nn 0
    · exact le_rfl
  have hu0_le : u 0 ≤ (1 / 2 : ℝ) ^ m := by
    dsimp only [u]
    rw [add_zero, one_div_pow]
    have hpow : (2 : ℝ) ^ m ≤ ∏ r ∈ Finset.range m, (seqD a b σ r : ℝ) := by
      calc (2 : ℝ) ^ m = ∏ _r ∈ Finset.range m, (2 : ℝ) := by simp
        _ ≤ ∏ r ∈ Finset.range m, (seqD a b σ r : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun r _ ↦ ?_
            exact_mod_cast (seqD_ge ha hab σ r).2.2
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  exact (hle_u0.trans hu0_le).trans_lt (hpow_le.trans_lt hN)

/-- Convergent alternating series limit `Δ(a, b, σ) = ∑_{i ≥ 0} (-1)^i / (∏_{r < i} d_r)` for
binary sequences `σ : ℕ → Bool` taking values in `{a, b}` with `2 ≤ a ≤ b`. -/
noncomputable def deltaLimit (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (σ : ℕ → Bool) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (altPartialSum_cauchy a b ha hab σ))

private lemma tendsto_altPartialSum (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (σ : ℕ → Bool) :
    Tendsto (altPartialSum a b σ) atTop (nhds (deltaLimit a b ha hab σ)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (altPartialSum_cauchy a b ha hab σ))

/-- Limit characterization of `deltaLimit a b ha hab σ` as the limit of its alternating partial
sums `∑_{i < n} (-1)^i / (∏_{r < i} d_r)`. -/
theorem deltaLimit_spec (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (σ : ℕ → Bool) :
    Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n,
        (-1 : ℝ) ^ i / ∏ r ∈ Finset.range i, ((if σ r then b else a : ℕ) : ℝ))
      atTop (nhds (deltaLimit a b ha hab σ)) :=
  tendsto_altPartialSum a b ha hab σ

/-- Universal bounds `1 / 2 ≤ Δ(a, b, σ) < 1` for binary alternating limits. -/
theorem deltaLimit_bounds (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (σ : ℕ → Bool) :
    1 / 2 ≤ deltaLimit a b ha hab σ ∧ deltaLimit a b ha hab σ < 1 := by
  let u : ℕ → ℝ := fun i ↦ 1 / ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ)
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp only [u]; positivity
  have hu_anti : ∀ i, u (i + 1) ≤ u i := fun i ↦ by
    dsimp only [u]
    have hpos : 0 < ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ) :=
      Finset.prod_pos fun r _ ↦ by
        have := (seqD_ge ha hab σ r).2.2
        exact_mod_cast (by omega : 0 < seqD a b σ r)
    have hge1 : (1 : ℝ) ≤ (seqD a b σ i : ℝ) := by
      have := (seqD_ge ha hab σ i).2.2
      exact_mod_cast (by omega : 1 ≤ seqD a b σ i)
    rw [Finset.prod_range_succ]
    exact div_le_div_of_nonneg_left zero_le_one hpos (le_mul_of_one_le_right hpos.le hge1)
  have htend := tendsto_altPartialSum a b ha hab σ
  have hlo : ∀ n ≥ 2, (1 / 2 : ℝ) ≤ altPartialSum a b σ n := fun n hn ↦ by
    have h2 := alternating_antitone_sum_ge_two hu_nn hu_anti hn
    have heq : altPartialSum a b σ n = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u i := by
      dsimp only [altPartialSum, u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv, one_div]
    have hu0 : u 0 = 1 := by simp [u]
    have hu1 : u 1 = 1 / (seqD a b σ 0 : ℝ) := by simp [u]
    have hd0 : (2 : ℝ) ≤ (seqD a b σ 0 : ℝ) := by exact_mod_cast (seqD_ge ha hab σ 0).2.2
    have hinv : 1 / (seqD a b σ 0 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd0
    linarith
  have hhi_val : 1 - 1 / (2 * (b : ℝ)) < 1 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hpos : 0 < 1 / (2 * (b : ℝ)) := by positivity
    linarith
  have hhi : ∀ n ≥ 3, altPartialSum a b σ n ≤ 1 - 1 / (2 * (b : ℝ)) := fun n hn ↦ by
    have h3 := alternating_antitone_sum_three_terms hu_nn hu_anti (by omega : 2 ≤ n)
    have heq : altPartialSum a b σ n = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * u i := by
      dsimp only [altPartialSum, u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv, one_div]
    rw [ite_eq_right (by omega : n ≠ 2)] at h3
    have hu0 : u 0 = 1 := by simp [u]
    have hu1 : u 1 = 1 / (seqD a b σ 0 : ℝ) := by simp [u]
    have hu2 : u 2 = 1 / ((seqD a b σ 0 : ℝ) * (seqD a b σ 1 : ℝ)) := by
      simp [u, Finset.prod_range_succ]
    have hd0_le : (seqD a b σ 0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (seqD_ge ha hab σ 0).2.1
    have hd0_pos : (0 : ℝ) < (seqD a b σ 0 : ℝ) := by
      exact_mod_cast (by have := (seqD_ge ha hab σ 0).2.2; omega : 0 < seqD a b σ 0)
    have hd1_ge2 : (2 : ℝ) ≤ (seqD a b σ 1 : ℝ) := by exact_mod_cast (seqD_ge ha hab σ 1).2.2
    have hd1_pos : (0 : ℝ) < (seqD a b σ 1 : ℝ) := by linarith
    have hsub : u 1 - u 2 = (1 / (seqD a b σ 0 : ℝ)) * (1 - 1 / (seqD a b σ 1 : ℝ)) := by
      rw [hu1, hu2]; field_simp [hd0_pos.ne', hd1_pos.ne']
    have hinv0 : 1 / (b : ℝ) ≤ 1 / (seqD a b σ 0 : ℝ) := one_div_le_one_div_of_le hd0_pos hd0_le
    have hinv1 : 1 / (seqD a b σ 1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd1_ge2
    have hge : 1 / (2 * (b : ℝ)) ≤ u 1 - u 2 := by
      rw [hsub]
      calc 1 / (2 * (b : ℝ)) = (1 / (b : ℝ)) * (1 / 2) := by ring
        _ ≤ (1 / (seqD a b σ 0 : ℝ)) * (1 - 1 / (seqD a b σ 1 : ℝ)) :=
            mul_le_mul hinv0 (by linarith) (by norm_num) (by positivity)
    linarith
  exact ⟨ge_of_tendsto htend (eventually_atTop.mpr ⟨2, hlo⟩),
    lt_of_le_of_lt (le_of_tendsto htend (eventually_atTop.mpr ⟨3, hhi⟩)) hhi_val⟩

private lemma tendsto_termD_blockRadix_subseq (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (σ : ℕ → Bool) :
    Tendsto (fun j ↦ termD (blockRadix a b c σ) (blockEnd (j + 1))) atTop
      (nhds (deltaLimit a b ha hab σ / (c : ℝ))) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hadm := blockRadix_admissible a b c ha hab hbc σ
  have hdiff_le : ∀ j : ℕ,
      |termD (blockRadix a b c σ) (blockEnd (j + 1)) -
          (1 / (c : ℝ)) * altPartialSum a b σ (j + 2)| ≤
        1 / ((c : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1)) := by
    intro j
    let k := blockEnd (j + 1)
    have hk_eq : blockEnd (j + 1) = (j + 2) + blockEnd j := by
      rw [blockEnd_succ]; ring
    have hprefix : ∀ i ∈ Finset.range (j + 2),
        (-1 : ℝ) ^ i / ∏ m ∈ Finset.range (i + 1), (blockRadix a b c σ (k - m) : ℝ) =
          (1 / (c : ℝ)) * ((-1 : ℝ) ^ i / ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hprod : ∏ m ∈ Finset.range (i + 1), (blockRadix a b c σ (k - m) : ℝ) =
          (c : ℝ) * ∏ r ∈ Finset.range i, (seqD a b σ r : ℝ) := by
        rw [Finset.prod_range_succ', Nat.sub_zero]
        dsimp only [k]
        rw [blockRadix_blockEnd, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [blockRadix_sub a b c σ (by omega) (by omega), Nat.add_sub_cancel]
      rw [hprod]
      ring
    rw [termD_def, hk_eq, Finset.sum_range_add]
    have hhead : ∑ i ∈ Finset.range (j + 2),
          (-1 : ℝ) ^ i /
            ∏ m ∈ Finset.range (i + 1), (blockRadix a b c σ ((j + 2 + blockEnd j) - m) : ℝ) =
        (1 / (c : ℝ)) * altPartialSum a b σ (j + 2) := by
      have hk_rew : j + 2 + blockEnd j = k := hk_eq.symm
      rw [hk_rew, Finset.sum_congr rfl hprefix, ← Finset.mul_sum, altPartialSum]
    rw [hhead, add_sub_cancel_left]
    let v : ℕ → ℝ := fun s ↦
      if s < blockEnd j then
        1 / ∏ m ∈ Finset.range (j + 3 + s), (blockRadix a b c σ (k - m) : ℝ)
      else 0
    have hv_nn : ∀ s, 0 ≤ v s := fun s ↦ by dsimp only [v]; split_ifs <;> positivity
    have hv_anti : ∀ s, v (s + 1) ≤ v s := fun s ↦ by
      dsimp only [v]; split_ifs with h1 h2 h3
      · have hpos : 0 < ∏ m ∈ Finset.range (j + 3 + s), (blockRadix a b c σ (k - m) : ℝ) :=
          Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (hadm.pos _)
        have hidx1 : 1 ≤ k - (j + 3 + s) := by dsimp only [k]; rw [blockEnd_succ]; omega
        have hge1 : (1 : ℝ) ≤ (blockRadix a b c σ (k - (j + 3 + s)) : ℝ) := by
          have := hadm.two_le hidx1
          exact_mod_cast (by omega : 1 ≤ blockRadix a b c σ (k - (j + 3 + s)))
        rw [show j + 3 + (s + 1) = (j + 3 + s) + 1 by omega, Finset.prod_range_succ]
        exact div_le_div_of_nonneg_left zero_le_one hpos (le_mul_of_one_le_right hpos.le hge1)
      · exfalso; omega
      · positivity
      · exact le_rfl
    have htail : ∑ s ∈ Finset.range (blockEnd j),
          (-1 : ℝ) ^ (j + 2 + s) /
            ∏ m ∈ Finset.range (j + 2 + s + 1),
              (blockRadix a b c σ ((j + 2 + blockEnd j) - m) : ℝ) =
        (-1 : ℝ) ^ (j + 2) * ∑ s ∈ Finset.range (blockEnd j), (-1 : ℝ) ^ s * v s := by
      have hk_rew : j + 2 + blockEnd j = k := hk_eq.symm
      rw [hk_rew, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      simp only [v, hs, ↓reduceIte, show j + 2 + s + 1 = j + 3 + s by omega]
      rw [pow_add, div_eq_mul_inv, one_div]
      ring
    rw [htail, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hbd := alternating_antitone_sum_bounds hv_nn hv_anti (blockEnd j)
    rw [abs_of_nonneg hbd.1]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have h0 : blockEnd 0 = 0 := rfl
      simp [h0]
    · have hbe_pos : 0 < blockEnd j := by
        obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
        rw [blockEnd_succ]; omega
      have hle_v0 : ∑ s ∈ Finset.range (blockEnd j), (-1 : ℝ) ^ s * v s ≤ v 0 := by
        refine hbd.2.trans ?_
        rw [ite_eq_right hbe_pos.ne']
      have hv0_eq : v 0 = 1 / ∏ m ∈ Finset.range (j + 3), (blockRadix a b c σ (k - m) : ℝ) := by
        simp [v, hbe_pos]
      have hv0_le : v 0 ≤ 1 / ((c : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1)) := by
        rw [hv0_eq]
        obtain ⟨j0, hj0⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
        have hsplit_prod : ∏ m ∈ Finset.range (j + 3), (blockRadix a b c σ (k - m) : ℝ) =
            (c : ℝ) * (∏ r ∈ Finset.range (j + 1), (seqD a b σ r : ℝ)) * (c : ℝ) := by
          rw [show j + 3 = (j + 2) + 1 by omega, Finset.prod_range_succ,
            Finset.prod_range_succ']
          have hsub_end : k - (j + 2) = blockEnd (j0 + 1) := by
            dsimp only [k]; rw [blockEnd_succ, ← hj0]; omega
          rw [Nat.sub_zero, show k = blockEnd (j + 1) by rfl, blockRadix_blockEnd,
            hsub_end, blockRadix_blockEnd]
          have hmid : ∏ r ∈ Finset.range (j + 1), (blockRadix a b c σ (k - (r + 1)) : ℝ) =
              ∏ r ∈ Finset.range (j + 1), (seqD a b σ r : ℝ) := by
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_range] at hr
            dsimp only [k]
            rw [blockRadix_sub a b c σ (by omega) (by omega), Nat.add_sub_cancel]
          rw [hmid]
          ring
        rw [hsplit_prod]
        have hpow : (2 : ℝ) ^ (j + 1) ≤ ∏ r ∈ Finset.range (j + 1), (seqD a b σ r : ℝ) := by
          calc (2 : ℝ) ^ (j + 1) = ∏ _r ∈ Finset.range (j + 1), (2 : ℝ) := by simp
            _ ≤ ∏ r ∈ Finset.range (j + 1), (seqD a b σ r : ℝ) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun r _ ↦ ?_
                exact_mod_cast (seqD_ge ha hab σ r).2.2
        have hden_le : (c : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1) ≤
            (c : ℝ) * (∏ r ∈ Finset.range (j + 1), (seqD a b σ r : ℝ)) * (c : ℝ) := by
          calc (c : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1) = (c : ℝ) * (2 : ℝ) ^ (j + 1) * (c : ℝ) := by ring
            _ ≤ (c : ℝ) * (∏ r ∈ Finset.range (j + 1), (seqD a b σ r : ℝ)) * (c : ℝ) := by
                gcongr
        exact one_div_le_one_div_of_le (by positivity) hden_le
      exact hle_v0.trans hv0_le
  have hmain : Tendsto (fun j ↦ (1 / (c : ℝ)) * altPartialSum a b σ (j + 2)) atTop
      (nhds (deltaLimit a b ha hab σ / (c : ℝ))) := by
    have hshift : Tendsto (fun j ↦ altPartialSum a b σ (j + 2)) atTop
        (nhds (deltaLimit a b ha hab σ)) :=
      (tendsto_altPartialSum a b ha hab σ).comp (tendsto_add_atTop_nat 2)
    simpa [div_eq_mul_inv, mul_comm] using tendsto_const_nhds.mul hshift
  have herr_tend : Tendsto (fun j ↦ 1 / ((c : ℝ) ^ 2 * (2 : ℝ) ^ (j + 1))) atTop (nhds 0) := by
    have hpow : Tendsto (fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun j ↦ (1 / (c : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (j + 1)) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 1 / (c : ℝ) ^ 2)).mul hpow
      rwa [mul_zero] at h
    refine hmul.congr fun j ↦ ?_
    rw [one_div_pow, one_div, one_div, ← mul_inv, ← one_div]
  have hdiff_tend : Tendsto (fun j ↦ termD (blockRadix a b c σ) (blockEnd (j + 1)) -
        (1 / (c : ℝ)) * altPartialSum a b σ (j + 2)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using herr_tend.neg) herr_tend
      (fun j ↦ (abs_le.mp (hdiff_le j)).1) (fun j ↦ (abs_le.mp (hdiff_le j)).2)
  simpa using hdiff_tend.add hmain

private lemma termD_blockRadix_off_subseq_ge (a b c : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b)
    (hbc : b ≤ c) (σ : ℕ → Bool) {t : ℕ} (ht : 2 ≤ t)
    (hnot : t ∉ Set.range (fun j ↦ blockEnd (j + 1))) :
    1 / (2 * (b : ℝ)) ≤ termD (blockRadix a b c σ) t := by
  have hadm := blockRadix_admissible a b c ha (by omega) hbc σ
  have hge := hadm.termD_ge_two_terms ht
  have hprev_ge : (a : ℝ) ≤ (blockRadix a b c σ (t - 1) : ℝ) := by
    rcases blockRadix_mem_abc a b c σ (by omega : 1 ≤ t - 1) with h | h | h
    · rw [h]
    · rw [h]; exact_mod_cast (by omega : a ≤ b)
    · rw [h]; exact_mod_cast (by omega : a ≤ c)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hnot_c : t ≠ blockEnd (blockIdx t + 1) := fun heq ↦ hnot ⟨blockIdx t, heq.symm⟩
  have hbt_ab : blockRadix a b c σ t = a ∨ blockRadix a b c σ t = b := by
    dsimp only [blockRadix]
    rw [ite_eq_right (by omega), ite_eq_right hnot_c]
    dsimp only [seqD]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hbt_ab with ha_eq | hb_eq
  · rw [ha_eq] at hge
    have hinv : 1 / ((a : ℝ) * (blockRadix a b c σ (t - 1) : ℝ)) ≤ 1 / ((a : ℝ) * (a : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hprev_ge ha_pos.le)
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hab_r : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab
    have hdiff : ((a : ℝ) - 1) * (b : ℝ) - (a : ℝ) * (a : ℝ) =
        ((a : ℝ) - 1) * ((b : ℝ) - ((a : ℝ) + 2)) + ((a : ℝ) - 2) := by ring
    have hnum : (a : ℝ) * (a : ℝ) ≤ ((a : ℝ) - 1) * (b : ℝ) := by nlinarith
    have h1 : 1 / (b : ℝ) ≤ 1 / (a : ℝ) - 1 / ((a : ℝ) * (a : ℝ)) := by
      have heq : 1 / (a : ℝ) - 1 / ((a : ℝ) * (a : ℝ)) = ((a : ℝ) - 1) / ((a : ℝ) * (a : ℝ)) := by
        field_simp [ha_pos.ne']
      rw [heq, div_le_div_iff₀ hb_pos (by positivity)]
      linarith
    have h2 : 1 / (2 * (b : ℝ)) ≤ 1 / (b : ℝ) :=
      one_div_le_one_div_of_le hb_pos (by linarith)
    linarith
  · rw [hb_eq] at hge
    have hinv : 1 / ((b : ℝ) * (blockRadix a b c σ (t - 1) : ℝ)) ≤ 1 / ((b : ℝ) * (a : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hprev_ge hb_pos.le)
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h1 : 1 / (2 * (b : ℝ)) ≤ 1 / (b : ℝ) - 1 / ((b : ℝ) * (a : ℝ)) := by
      have heq : 1 / (b : ℝ) - 1 / ((b : ℝ) * (a : ℝ)) = ((a : ℝ) - 1) / ((b : ℝ) * (a : ℝ)) := by
        field_simp [hb_pos.ne', ha_pos.ne']
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- For `2 ≤ a`, `a + 2 ≤ b`, `2 * b < c`, and any binary sequence `σ : ℕ → Bool`, the number
`2 / (1 + Δ(a, b, σ) / c)` lies in `\mathcal{L} ∩ (16/9, 2)`. -/
theorem blockRadix_ratio_mem_scriptL (a b c : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b)
    (hbc : 2 * b < c) (σ : ℕ → Bool) :
    2 / (1 + deltaLimit a b ha (by omega) σ / (c : ℝ)) ∈ scriptL ∧
      2 / (1 + deltaLimit a b ha (by omega) σ / (c : ℝ)) ∈ Set.Ioo ((16 : ℝ) / 9) 2 := by
  have hadm := blockRadix_admissible a b c ha (by omega) (by omega) σ
  have hdel := deltaLimit_bounds a b ha (by omega) σ
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hL_nn : 0 ≤ deltaLimit a b ha (by omega) σ / (c : ℝ) :=
    div_nonneg (by linarith [hdel.1]) hc_pos.le
  have hLM : deltaLimit a b ha (by omega) σ / (c : ℝ) < 1 / (2 * (b : ℝ)) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have h1 : deltaLimit a b ha (by omega) σ / (c : ℝ) < 1 / (c : ℝ) :=
      div_lt_div_of_pos_right hdel.2 hc_pos
    have h2 : 1 / (c : ℝ) < 1 / (2 * (b : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hbc)
    exact h1.trans h2
  have hD_nn : ∀ᶠ t in atTop, 0 ≤ termD (blockRadix a b c σ) t :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ (hadm.termD_bounds ht).1.le⟩
  let φ : ℕ → ℕ := fun j ↦ blockEnd (j + 1)
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun j hj ↦ hj.trans (le_blockEnd_succ j)⟩
  have htend := tendsto_termD_blockRadix_subseq a b c ha (by omega) (by omega) σ
  have hother : ∀ᶠ t in atTop, t ∉ Set.range φ →
      1 / (2 * (b : ℝ)) ≤ termD (blockRadix a b c σ) t :=
    eventually_atTop.mpr ⟨2, fun t ht hnot ↦
      termD_blockRadix_off_subseq_ge a b c ha hab (by omega) σ ht hnot⟩
  have hlim := limsup_two_div_one_add_of_subseq_and_other_ge hL_nn hLM hD_nn hφ htend hother
  have hmem : 2 / (1 + deltaLimit a b ha (by omega) σ / (c : ℝ)) ∈ scriptL :=
    hadm.two_div_one_add_mem_scriptL hlim
  have hdel_pos : 0 < deltaLimit a b ha (by omega) σ / (c : ℝ) :=
    div_pos (by linarith [hdel.1]) hc_pos
  have hdel_lt : deltaLimit a b ha (by omega) σ / (c : ℝ) < 1 / 8 := by
    have hc_gt8 : (8 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 8 < c)
    calc deltaLimit a b ha (by omega) σ / (c : ℝ)
        < 1 / (c : ℝ) := div_lt_div_of_pos_right hdel.2 hc_pos
      _ < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) hc_gt8
  have hlo : (16 : ℝ) / 9 < 2 / (1 + deltaLimit a b ha (by omega) σ / (c : ℝ)) := by
    have h1 : 1 + deltaLimit a b ha (by omega) σ / (c : ℝ) < 9 / 8 := by linarith
    have hden : 0 < 1 + deltaLimit a b ha (by omega) σ / (c : ℝ) := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith
  have hhi : 2 / (1 + deltaLimit a b ha (by omega) σ / (c : ℝ)) < 2 := by
    have hden : 0 < 1 + deltaLimit a b ha (by omega) σ / (c : ℝ) := by linarith
    rw [div_lt_iff₀ hden]
    linarith
  exact ⟨hmem, hlo, hhi⟩

private lemma deltaLimit_ne_of_first_diff (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b)
    {σ₁ σ₂ : ℕ → Bool} {m : ℕ} (hm_eq : ∀ r < m, σ₁ r = σ₂ r)
    (hσ : σ₁ m = false) (hσ₂ : σ₂ m = true) :
    deltaLimit a b ha (by omega) σ₁ ≠ deltaLimit a b ha (by omega) σ₂ := by
  have hab' : a ≤ b := by omega
  intro heq
  let P : ℝ := ∏ r ∈ Finset.range m, (seqD a b σ₁ r : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun r _ ↦ by
    have := (seqD_ge ha hab' σ₁ r).2.2
    exact_mod_cast (by omega : 0 < seqD a b σ₁ r)
  have hprefix_eq : altPartialSum a b σ₁ (m + 1) = altPartialSum a b σ₂ (m + 1) := by
    dsimp only [altPartialSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    simp [seqD, hm_eq r (by omega)]
  let tailSum : (ℕ → Bool) → ℕ → ℝ := fun σ K ↦
    ∑ k ∈ Finset.range K,
      (-1 : ℝ) ^ k * (1 / ∏ r ∈ Finset.range (k + 1), (seqD a b σ (m + r) : ℝ))
  have hsplit : ∀ σ K,
      (∀ r < m, σ r = σ₁ r) →
      altPartialSum a b σ (m + 1 + K) =
        altPartialSum a b σ (m + 1) + ((-1 : ℝ) ^ (m + 1) / P) * tailSum σ K := by
    intro σ K hpre
    rw [altPartialSum, Finset.sum_range_add, ← altPartialSum]
    congr 1
    dsimp only [tailSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod_eq : ∏ r ∈ Finset.range (m + 1 + k), (seqD a b σ r : ℝ) =
        P * ∏ r ∈ Finset.range (k + 1), (seqD a b σ (m + r) : ℝ) := by
      rw [show m + 1 + k = m + (k + 1) by omega, Finset.prod_range_add]
      congr 1
      dsimp only [P]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      simp [seqD, hpre r hr]
    rw [hprod_eq, pow_add]
    ring
  have hgap : ∀ K ≥ 4,
      1 / (2 * (b : ℝ) ^ 3) + 1 / (2 * (b : ℝ) ^ 2) ≤ tailSum σ₁ K - tailSum σ₂ K := by
    intro K hK
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hab_r : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab
    have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
    have hu_props : ∀ σ,
        let u : ℕ → ℝ := fun k ↦ 1 / ∏ r ∈ Finset.range (k + 1), (seqD a b σ (m + r) : ℝ)
        (∀ k, 0 ≤ u k) ∧ (∀ k, u (k + 1) ≤ u k) := fun σ ↦ by
      refine ⟨fun k ↦ by positivity, fun k ↦ ?_⟩
      have hpos : 0 < ∏ r ∈ Finset.range (k + 1), (seqD a b σ (m + r) : ℝ) :=
        Finset.prod_pos fun r _ ↦ by
          have := (seqD_ge ha hab' σ (m + r)).2.2
          exact_mod_cast (by omega : 0 < seqD a b σ (m + r))
      have hge1 : (1 : ℝ) ≤ (seqD a b σ (m + (k + 1)) : ℝ) := by
        have := (seqD_ge ha hab' σ (m + (k + 1))).2.2
        exact_mod_cast (by omega : 1 ≤ seqD a b σ (m + (k + 1)))
      dsimp only
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, Finset.prod_range_succ]
      exact div_le_div_of_nonneg_left zero_le_one hpos (le_mul_of_one_le_right hpos.le hge1)
    let u₁ : ℕ → ℝ := fun k ↦ 1 / ∏ r ∈ Finset.range (k + 1), (seqD a b σ₁ (m + r) : ℝ)
    let u₂ : ℕ → ℝ := fun k ↦ 1 / ∏ r ∈ Finset.range (k + 1), (seqD a b σ₂ (m + r) : ℝ)
    have hu₁ := hu_props σ₁
    have hu₂ := hu_props σ₂
    have hsplit_u1 : tailSum σ₁ K = u₁ 0 - u₁ 1 + ∑ k ∈ Finset.range (K - 2),
        (-1 : ℝ) ^ k * u₁ (k + 2) := by
      have hK_eq : K = (K - 2) + 2 := by omega
      dsimp only [tailSum, u₁]
      conv_lhs => rw [hK_eq, Finset.sum_range_succ', Finset.sum_range_succ']
      have h1 : (-1 : ℝ) ^ (0 + 1) = -1 := by norm_num
      have hpow : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := fun i ↦ by
        rw [pow_succ, pow_succ]; ring
      simp only [pow_zero, one_mul, h1, hpow]
      ring
    have htail1 := alternating_antitone_sum_ge_two (fun k ↦ hu₁.1 (k + 2)) (fun k ↦ hu₁.2 (k + 2))
      (by omega : 2 ≤ K - 2)
    have h_u10 : u₁ 0 = 1 / (a : ℝ) := by simp [u₁, seqD, hσ]
    have h_u11 : u₁ 1 ≤ 1 / ((a : ℝ) * (a : ℝ)) := by
      have hprod : (a : ℝ) * (a : ℝ) ≤
          ∏ r ∈ Finset.range 2, (seqD a b σ₁ (m + r) : ℝ) := by
        rw [Finset.prod_range_succ, Finset.prod_range_one]
        have h0 : seqD a b σ₁ (m + 0) = a := by simp [seqD, hσ]
        have h1 : (a : ℝ) ≤ (seqD a b σ₁ (m + 1) : ℝ) := by
          exact_mod_cast (seqD_ge ha hab' σ₁ (m + 1)).1
        rw [h0]; exact mul_le_mul_of_nonneg_left h1 ha_pos.le
      exact one_div_le_one_div_of_le (by positivity) hprod
    have h_u12_sub : 1 / (2 * (b : ℝ) ^ 3) ≤ u₁ 2 - u₁ 3 := by
      have h3_ge2 : (2 : ℝ) ≤ (seqD a b σ₁ (m + 3) : ℝ) := by
        exact_mod_cast (seqD_ge ha hab' σ₁ (m + 3)).2.2
      have hu13 : u₁ 3 = u₁ 2 * (1 / (seqD a b σ₁ (m + 3) : ℝ)) := by
        dsimp only [u₁]
        rw [show (3 + 1 : ℕ) = (2 + 1) + 1 by omega, Finset.prod_range_succ,
          show m + (2 + 1) = m + 3 by omega, div_eq_mul_inv, div_eq_mul_inv, one_div, mul_inv,
          mul_assoc]
      have hsub : u₁ 2 - u₁ 3 = u₁ 2 * (1 - 1 / (seqD a b σ₁ (m + 3) : ℝ)) := by
        rw [hu13]; ring
      have h_u12_ge : 1 / (b : ℝ) ^ 3 ≤ u₁ 2 := by
        dsimp only [u₁]
        have hprod : ∏ r ∈ Finset.range 3, (seqD a b σ₁ (m + r) : ℝ) ≤ (b : ℝ) ^ 3 := by
          calc ∏ r ∈ Finset.range 3, (seqD a b σ₁ (m + r) : ℝ)
              ≤ ∏ _r ∈ Finset.range 3, (b : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun r _ ↦ by
                  exact_mod_cast (seqD_ge ha hab' σ₁ (m + r)).2.1
            _ = (b : ℝ) ^ 3 := by simp
        exact one_div_le_one_div_of_le (Finset.prod_pos fun r _ ↦ by
          have := (seqD_ge ha hab' σ₁ (m + r)).2.2
          exact_mod_cast (by omega : 0 < seqD a b σ₁ (m + r))) hprod
      have hhalf : 1 / 2 ≤ 1 - 1 / (seqD a b σ₁ (m + 3) : ℝ) := by
        have : 1 / (seqD a b σ₁ (m + 3) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h3_ge2
        linarith
      rw [hsub]
      calc 1 / (2 * (b : ℝ) ^ 3) = (1 / (b : ℝ) ^ 3) * (1 / 2) := by ring
        _ ≤ u₁ 2 * (1 - 1 / (seqD a b σ₁ (m + 3) : ℝ)) :=
            mul_le_mul h_u12_ge hhalf (by norm_num) (by positivity)
    have hlow1 : 1 / (a : ℝ) - 1 / ((a : ℝ) * (a : ℝ)) + 1 / (2 * (b : ℝ) ^ 3) ≤ tailSum σ₁ K := by
      linarith
    have hsplit_u2 : tailSum σ₂ K = u₂ 0 - ∑ k ∈ Finset.range (K - 1),
        (-1 : ℝ) ^ k * u₂ (k + 1) := by
      have hK_eq : K = (K - 1) + 1 := by omega
      dsimp only [tailSum, u₂]
      conv_lhs => rw [hK_eq, Finset.sum_range_succ']
      have hpow : ∀ i : ℕ, (-1 : ℝ) ^ (i + 1) = -(-1 : ℝ) ^ i := fun i ↦ by rw [pow_succ]; ring
      simp only [pow_zero, one_mul, hpow, neg_mul, Finset.sum_neg_distrib]
      ring
    have htail2 := alternating_antitone_sum_ge_two (fun k ↦ hu₂.1 (k + 1)) (fun k ↦ hu₂.2 (k + 1))
      (by omega : 2 ≤ K - 1)
    have h_u20 : u₂ 0 = 1 / (b : ℝ) := by simp [u₂, seqD, hσ₂]
    have h_u21_sub : 1 / (2 * (b : ℝ) ^ 2) ≤ u₂ 1 - u₂ 2 := by
      have h2_ge2 : (2 : ℝ) ≤ (seqD a b σ₂ (m + 2) : ℝ) := by
        exact_mod_cast (seqD_ge ha hab' σ₂ (m + 2)).2.2
      have hu22 : u₂ 2 = u₂ 1 * (1 / (seqD a b σ₂ (m + 2) : ℝ)) := by
        dsimp only [u₂]
        rw [show (2 + 1 : ℕ) = (1 + 1) + 1 by omega, Finset.prod_range_succ,
          show m + (1 + 1) = m + 2 by omega, div_eq_mul_inv, div_eq_mul_inv, one_div, mul_inv,
          mul_assoc]
      have hsub : u₂ 1 - u₂ 2 = u₂ 1 * (1 - 1 / (seqD a b σ₂ (m + 2) : ℝ)) := by
        rw [hu22]; ring
      have h_u21_ge : 1 / (b : ℝ) ^ 2 ≤ u₂ 1 := by
        dsimp only [u₂]
        have hprod : ∏ r ∈ Finset.range 2, (seqD a b σ₂ (m + r) : ℝ) ≤ (b : ℝ) ^ 2 := by
          calc ∏ r ∈ Finset.range 2, (seqD a b σ₂ (m + r) : ℝ)
              ≤ ∏ _r ∈ Finset.range 2, (b : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun r _ ↦ by
                  exact_mod_cast (seqD_ge ha hab' σ₂ (m + r)).2.1
            _ = (b : ℝ) ^ 2 := by simp
        exact one_div_le_one_div_of_le (Finset.prod_pos fun r _ ↦ by
          have := (seqD_ge ha hab' σ₂ (m + r)).2.2
          exact_mod_cast (by omega : 0 < seqD a b σ₂ (m + r))) hprod
      have hhalf : 1 / 2 ≤ 1 - 1 / (seqD a b σ₂ (m + 2) : ℝ) := by
        have : 1 / (seqD a b σ₂ (m + 2) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h2_ge2
        linarith
      rw [hsub]
      calc 1 / (2 * (b : ℝ) ^ 2) = (1 / (b : ℝ) ^ 2) * (1 / 2) := by ring
        _ ≤ u₂ 1 * (1 - 1 / (seqD a b σ₂ (m + 2) : ℝ)) :=
            mul_le_mul h_u21_ge hhalf (by norm_num) (by positivity)
    have hhi2 : tailSum σ₂ K ≤ 1 / (b : ℝ) - 1 / (2 * (b : ℝ) ^ 2) := by
      linarith
    have hcmp_ab : 1 / (b : ℝ) ≤ 1 / (a : ℝ) - 1 / ((a : ℝ) * (a : ℝ)) := by
      have hdiff : ((a : ℝ) - 1) * (b : ℝ) - (a : ℝ) * (a : ℝ) =
          ((a : ℝ) - 1) * ((b : ℝ) - ((a : ℝ) + 2)) + ((a : ℝ) - 2) := by ring
      have hnum : (a : ℝ) * (a : ℝ) ≤ ((a : ℝ) - 1) * (b : ℝ) := by nlinarith
      have hcalc : 1 / (a : ℝ) - 1 / ((a : ℝ) * (a : ℝ)) =
          ((a : ℝ) - 1) / ((a : ℝ) * (a : ℝ)) := by
        field_simp [ha_pos.ne']
      rw [hcalc, div_le_div_iff₀ hb_pos (by positivity)]
      linarith
    linarith
  have htend_diff : Tendsto (fun K ↦
        P * (-1 : ℝ) ^ (m + 1) * (altPartialSum a b σ₁ (m + 1 + K) -
          altPartialSum a b σ₂ (m + 1 + K))) atTop (nhds 0) := by
    have ht1 := (tendsto_altPartialSum a b ha hab' σ₁).comp (tendsto_add_atTop_nat (m + 1))
    have ht2 := (tendsto_altPartialSum a b ha hab' σ₂).comp (tendsto_add_atTop_nat (m + 1))
    have hsub := ht1.sub ht2
    rw [heq, sub_self] at hsub
    have hmul := (tendsto_const_nhds (x := P * (-1 : ℝ) ^ (m + 1))).mul hsub
    rw [mul_zero] at hmul
    refine hmul.congr fun K ↦ ?_
    simp [Nat.add_comm]
  have hconst_ge : ∀ K ≥ 4, 1 / (2 * (b : ℝ) ^ 3) + 1 / (2 * (b : ℝ) ^ 2) ≤
      P * (-1 : ℝ) ^ (m + 1) * (altPartialSum a b σ₁ (m + 1 + K) -
        altPartialSum a b σ₂ (m + 1 + K)) := by
    intro K hK
    rw [hsplit σ₁ K (fun _ _ ↦ rfl), hsplit σ₂ K (fun r hr ↦ (hm_eq r hr).symm), hprefix_eq]
    have hsign : P * (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) / P) = 1 := by
      have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      field_simp [hP_pos.ne']
      rw [sq, hsq]
    have heq_mul : P * (-1 : ℝ) ^ (m + 1) * (altPartialSum a b σ₂ (m + 1) +
          (-1 : ℝ) ^ (m + 1) / P * tailSum σ₁ K -
          (altPartialSum a b σ₂ (m + 1) + (-1 : ℝ) ^ (m + 1) / P * tailSum σ₂ K)) =
        (P * (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) / P)) * (tailSum σ₁ K - tailSum σ₂ K) := by
      ring
    rw [heq_mul, hsign, one_mul]
    exact hgap K hK
  have hlim_ge := ge_of_tendsto htend_diff (eventually_atTop.mpr ⟨4, hconst_ge⟩)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hpos_gap : 0 < 1 / (2 * (b : ℝ) ^ 3) + 1 / (2 * (b : ℝ) ^ 2) := by positivity
  linarith

/-- Injectivity of `σ ↦ Δ(a, b, σ)` on `(ℕ → Bool)` when `2 ≤ a` and `a + 2 ≤ b`. -/
theorem deltaLimit_injective (a b : ℕ) (ha : 2 ≤ a) (hab : a + 2 ≤ b) :
    Function.Injective (deltaLimit a b ha (by omega)) := by
  classical
  intro σ₁ σ₂ heq
  by_contra hne
  have hex : ∃ i, σ₁ i ≠ σ₂ i := Function.ne_iff.mp hne
  let m : ℕ := Nat.find hex
  have hm_ne : σ₁ m ≠ σ₂ m := Nat.find_spec hex
  have hm_eq : ∀ r < m, σ₁ r = σ₂ r := fun r hr ↦ by
    by_contra hne_r
    exact Nat.find_min hex hr hne_r
  cases h1 : σ₁ m <;> cases h2 : σ₂ m
  · exact hm_ne (h1.trans h2.symm)
  · exact deltaLimit_ne_of_first_diff a b ha hab hm_eq h1 h2 heq
  · exact deltaLimit_ne_of_first_diff a b ha hab (fun r hr ↦ (hm_eq r hr).symm) h2 h1 heq.symm
  · exact hm_ne (h1.trans h2.symm)

end BlockRadixConstruction

end Papers.arxiv_2205_04128

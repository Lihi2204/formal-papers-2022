module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Petrov, "Asymptotics of Landau--Okhotin
   function", arXiv:2209.07362 (v1), https://arxiv.org/abs/2209.07362. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07362.Defs
public import Papers.arxiv_2209_07362.PrimeAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for the Landau--Okhotin Function

This module formalizes Petrov's constructive lower bound
$\log^3 \tilde{g}(n) \succcurlyeq \frac{1}{4} n \log^2 n$ for the Landau--Okhotin function from
F. Petrov, *Asymptotics of Landau--Okhotin function* (`arXiv:2209.07362v1`), proved
unconditionally under standard Lean axioms.

Given a positive integer block count $s \ge 1$, let $M(s) = \sum_{i=1}^s \sqrt{i}$ and
$r_i = \lceil M(s) / \sqrt{i} \rceil$ for $1 \le i \le s$, so that $\sum_{i=1}^s 1 / r_i \le 1$.
Whenever $N > 0$ is divisible by $\mathrm{lcm}(r_1, \dots, r_s)$, partitioning residue classes
modulo $N$ into $s$ disjoint blocks of sizes $N / r_i$ and subdividing each progression of step $N$
in the $i$-th block into $r_i$ progressions of step $r_i N$ produces $s N$ pairwise disjoint
infinite arithmetic progressions with common differences $\theta_1, \dots, \theta_{s N}$.
Multiplying $\theta_j$ by the $j$-th prime $p_j$ yields admissible Landau--Okhotin tuples whose
least common multiple is at least $p_1 \cdots p_{s N}$ and whose sum grows asymptotically as
$\frac{1}{2} (r_1 + 3 r_2 + \dots + (2s - 1) r_s) N^3 \log N$. Choosing the maximal admissible
multiple $N$ of $\mathrm{lcm}(r_1, \dots, r_s)$ gives
$\log^3 \tilde{g}(n) \succcurlyeq \frac{2}{9} \kappa(s) n \log^2 n$ with
$\kappa(s) = s^3 / \sum_{i=1}^s (2i - 1) r_i$, and passing to the limit $\kappa(s) \to 9 / 8$ as
$s \to \infty$ establishes the sharp constant $1 / 4$.

## Main declarations

- `Papers.arxiv_2209_07362.sqrtSum`, `Papers.arxiv_2209_07362.blockRatio`,
  `Papers.arxiv_2209_07362.blockLcm`: the parameters $M(s) = \sum_{i=1}^s \sqrt{i}$,
  $r_i = \lceil M(s) i^{-1/2} \rceil$, and $\mathrm{lcm}(r_1, \dots, r_s)$, together with
  `isEquivalent_sqrtSum` and `sum_inv_blockRatio_le_one`.
- `Papers.arxiv_2209_07362.lowerStep`,
  `Papers.arxiv_2209_07362.hasDisjointArithProgs_lowerStep`: the $s N$-tuple of block steps
  $\theta_j = r_{\lfloor j / N \rfloor + 1} N$ and explicit residue offsets witnessing pairwise
  disjoint arithmetic progressions whenever $\mathrm{lcm}(r_1, \dots, r_s) \mid N$.
- `Papers.arxiv_2209_07362.lowerTuple`,
  `Papers.arxiv_2209_07362.isLandauOkhotinTuple_lowerTuple`,
  `Papers.arxiv_2209_07362.log_prod_nthPrimeOne_le_log_lcm_lowerTuple`,
  `Papers.arxiv_2209_07362.isEquivalent_sum_lowerTuple`: the prime-scaled tuple
  $\pi_j = \theta_j p_j$, primorial lower bound on its least common multiple, and block-sum
  asymptotic $\sum_j \pi_j \sim \frac{1}{2} \sum_{i=1}^s (2i - 1) r_i \cdot N^3 \log N$.
- `Papers.arxiv_2209_07362.blockWeight`, `Papers.arxiv_2209_07362.kappa`,
  `Papers.arxiv_2209_07362.asymptoticallyGE_log_pow_three_landauOkhotin_kappa`,
  `Papers.arxiv_2209_07362.tendsto_kappa`,
  `Papers.arxiv_2209_07362.asymptoticallyGE_log_pow_three_landauOkhotin`: fixed-$s$ asymptotic
  lower bound, convergence $\kappa(s) \to 9 / 8$, and the sharp asymptotic lower bound
  $\log^3 \tilde{g}(n) \succcurlyeq \frac{1}{4} n \log^2 n$.

## Source correspondence

- Parameters $M$, $r_i$, reciprocal bound $\sum_{i=1}^s 1 / r_i \le 1$, and divisibility by
  $\mathrm{lcm}(r_1, \dots, r_s)$ (`main.tex`, lines 126--134): `sqrtSum`, `isEquivalent_sqrtSum`,
  `blockRatio`, `sum_inv_blockRatio_le_one`, `blockLcm`, `lowerStep`.
- Construction of $s N$ pairwise disjoint arithmetic progressions with differences
  $\theta_1, \dots, \theta_{s N}$ (`main.tex`, lines 136--151): `hasDisjointArithProgs_lowerStep`.
- Prime-scaled tuple $\pi_j = \theta_j p_j$, primorial bound on $\log \mathrm{lcm}(\pi_1, \dots,
  \pi_k)$, block-sum asymptotic, and maximization of $N$ (`main.tex`, lines 153--178):
  `lowerTuple`, `hasDisjointArithProgs_lowerTuple`, `isLandauOkhotinTuple_lowerTuple`,
  `log_prod_nthPrimeOne_le_log_lcm_lowerTuple`, `blockWeight`, `kappa`, `sum_lowerTuple_eq`,
  `isEquivalent_sum_lowerTuple`, `asymptoticallyGE_log_pow_three_landauOkhotin_kappa`.
- Limit $\kappa(s) \to 9 / 8$ and conclusion of the lower bound (`main.tex`, lines 180--189):
  `isEquivalent_blockWeight`, `tendsto_kappa`, `asymptoticallyGE_log_pow_three_landauOkhotin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07362

open Asymptotics Filter

/-! ### Parameters $M(s)$, $r_i$, and $\mathrm{lcm}(r_1, \dots, r_s)$ -/

/-- The sum of square roots $M(s) = \sum_{i=1}^s \sqrt{i}$ used to calibrate block step ratios. -/
noncomputable def sqrtSum (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 s, Real.sqrt (i : ℝ)

/-- Definitional unfolding of `sqrtSum`. -/
theorem sqrtSum_def (s : ℕ) :
    sqrtSum s = ∑ i ∈ Finset.Icc 1 s, Real.sqrt (i : ℝ) := by
  rfl

/-- `sqrtSum s` is nonnegative for every natural number `s`. -/
theorem sqrtSum_nonneg (s : ℕ) : 0 ≤ sqrtSum s :=
  Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (i : ℝ)

/-- For every `s ≥ 1`, `sqrtSum s` is strictly positive. -/
theorem sqrtSum_pos {s : ℕ} (hs : 1 ≤ s) : 0 < sqrtSum s :=
  Finset.sum_pos' (fun i _ ↦ Real.sqrt_nonneg (i : ℝ))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hs⟩, by simp⟩

/-- Asymptotic equivalence $M(s) = \sum_{i=1}^s \sqrt{i} \sim \frac{2}{3} s^{3/2}$ as
$s \to \infty$. -/
theorem isEquivalent_sqrtSum :
    sqrtSum ~[Filter.atTop] fun s : ℕ ↦ (2 / 3 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ) :=
  isEquivalent_sum_sqrt

/-- The $i$-th block step ratio $r_i = \lceil M(s) / \sqrt{i} \rceil$ for parameter `s`. -/
noncomputable def blockRatio (s i : ℕ) : ℕ :=
  Nat.ceil (sqrtSum s / Real.sqrt (i : ℝ))

/-- Definitional unfolding of `blockRatio`. -/
theorem blockRatio_def (s i : ℕ) :
    blockRatio s i = Nat.ceil (sqrtSum s / Real.sqrt (i : ℝ)) := by
  rfl

/-- Lower bound $M(s) / \sqrt{i} \le r_i$ from the ceiling definition of `blockRatio`. -/
theorem div_le_blockRatio (s i : ℕ) :
    sqrtSum s / Real.sqrt (i : ℝ) ≤ (blockRatio s i : ℝ) :=
  Nat.le_ceil _

/-- Upper bound $r_i < M(s) / \sqrt{i} + 1$ from the ceiling definition of `blockRatio`. -/
theorem blockRatio_lt_div_add_one (s i : ℕ) :
    (blockRatio s i : ℝ) < sqrtSum s / Real.sqrt (i : ℝ) + 1 :=
  Nat.ceil_lt_add_one (div_nonneg (sqrtSum_nonneg s) (Real.sqrt_nonneg (i : ℝ)))

/-- For `s ≥ 1` and `i ≥ 1`, the ceiling ratio `blockRatio s i` is strictly positive. -/
theorem blockRatio_pos {s i : ℕ} (hs : 1 ≤ s) (hi : 1 ≤ i) : 0 < blockRatio s i :=
  Nat.ceil_pos.mpr (div_pos (sqrtSum_pos hs) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi)))

/-- For every `s ≥ 1`, the reciprocals of `blockRatio s i` over `1 ≤ i ≤ s` sum to at most `1`:
$\sum_{i=1}^s 1 / r_i \le 1$. -/
theorem sum_inv_blockRatio_le_one {s : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ Finset.Icc 1 s, (1 : ℝ) / (blockRatio s i : ℝ) ≤ 1 := by
  have hM : 0 < sqrtSum s := sqrtSum_pos hs
  calc
    ∑ i ∈ Finset.Icc 1 s, (1 : ℝ) / (blockRatio s i : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 s, Real.sqrt (i : ℝ) / sqrtSum s := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_pos : 0 < Real.sqrt (i : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1)
      have hquot_pos : 0 < sqrtSum s / Real.sqrt (i : ℝ) := div_pos hM hi_pos
      have hle : (1 : ℝ) / (blockRatio s i : ℝ) ≤ (1 : ℝ) / (sqrtSum s / Real.sqrt (i : ℝ)) :=
        one_div_le_one_div_of_le hquot_pos (div_le_blockRatio s i)
      exact hle.trans_eq (by rw [one_div_div])
    _ = sqrtSum s / sqrtSum s := by rw [← Finset.sum_div, ← sqrtSum_def]
    _ = 1 := div_self hM.ne'

/-- The least common multiple $\mathrm{lcm}(r_1, \dots, r_s)$ of the block step ratios for `s`. -/
noncomputable def blockLcm (s : ℕ) : ℕ :=
  (Finset.Icc 1 s).lcm (blockRatio s)

/-- Definitional unfolding of `blockLcm`. -/
theorem blockLcm_def (s : ℕ) :
    blockLcm s = (Finset.Icc 1 s).lcm (blockRatio s) := by
  rfl

/-- For `s ≥ 1`, `blockLcm s` is strictly positive. -/
theorem blockLcm_pos {s : ℕ} (hs : 1 ≤ s) : 0 < blockLcm s :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun _ hi ↦
    (blockRatio_pos hs (Finset.mem_Icc.mp hi).1).ne'

/-- Every `blockRatio s i` with `i ∈ Finset.Icc 1 s` divides `blockLcm s`. -/
theorem blockRatio_dvd_blockLcm {s i : ℕ} (hi : i ∈ Finset.Icc 1 s) :
    blockRatio s i ∣ blockLcm s :=
  Finset.dvd_lcm hi

/-! ### Explicit construction of $s N$ pairwise disjoint arithmetic progressions -/

/-- The $s N$-tuple of block differences $\theta_j = r_{\lfloor j / N \rfloor + 1} N$, taking the
constant value $r_i N$ on the $i$-th block of length $N$. -/
noncomputable def lowerStep (s N : ℕ) (j : Fin (s * N)) : ℕ :=
  blockRatio s (j.val / N + 1) * N

/-- Definitional unfolding of `lowerStep`. -/
theorem lowerStep_def (s N : ℕ) (j : Fin (s * N)) :
    lowerStep s N j = blockRatio s (j.val / N + 1) * N := by
  rfl

private lemma pos_and_blockIndex_mem_of_fin {s N : ℕ} (j : Fin (s * N)) :
    1 ≤ s ∧ 0 < N ∧ j.val / N + 1 ∈ Finset.Icc 1 s := by
  have hN : 0 < N := by
    by_contra hN0
    have h0 : N = 0 := by omega
    exact Nat.not_lt_zero j.val (by simpa [h0] using j.isLt)
  have hdiv_lt : j.val / N < s := (Nat.div_lt_iff_lt_mul hN).mpr j.isLt
  have hs : 1 ≤ s := Nat.one_le_of_lt ((Nat.zero_le _).trans_lt hdiv_lt)
  exact ⟨hs, hN, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt hdiv_lt⟩⟩

/-- Every entry of `lowerStep s N` is strictly positive. -/
theorem lowerStep_pos {s N : ℕ} (j : Fin (s * N)) : 0 < lowerStep s N j := by
  obtain ⟨hs, hN, hmem⟩ := pos_and_blockIndex_mem_of_fin j
  exact mul_pos (blockRatio_pos hs (Finset.mem_Icc.mp hmem).1) hN

/-- Cumulative residue offset $\sum_{m=1}^{i-1} (N / r_m)$ assigning pairwise disjoint intervals of
residues modulo $N$ of lengths $N / r_i$ to blocks $1 \le i \le s$. -/
private noncomputable def blockOffset (s N i : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico 1 i, N / blockRatio s m

private lemma blockOffset_add_div_le (s N : ℕ) {i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (hlt : i₁ < i₂) :
    blockOffset s N i₁ + N / blockRatio s i₁ ≤ blockOffset s N i₂ := by
  have hstep : blockOffset s N i₁ + N / blockRatio s i₁ = blockOffset s N (i₁ + 1) := by
    simp [blockOffset, Finset.sum_Ico_succ_top hi₁]
  rw [hstep]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hlt)

private lemma sum_div_blockRatio_le {s N : ℕ} (hs : 1 ≤ s) (hdvd : blockLcm s ∣ N) :
    ∑ m ∈ Finset.Icc 1 s, N / blockRatio s m ≤ N := by
  have hreal : ((∑ m ∈ Finset.Icc 1 s, (N / blockRatio s m) : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hterm : ∀ m ∈ Finset.Icc 1 s,
        ((N / blockRatio s m : ℕ) : ℝ) = (N : ℝ) * ((1 : ℝ) / (blockRatio s m : ℝ)) := by
      intro m hm
      have hm_dvd : blockRatio s m ∣ N := (blockRatio_dvd_blockLcm hm).trans hdvd
      have hm_ne : (blockRatio s m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (blockRatio_pos hs (Finset.mem_Icc.mp hm).1).ne'
      rw [Nat.cast_div hm_dvd hm_ne]
      ring
    calc
      ((∑ m ∈ Finset.Icc 1 s, (N / blockRatio s m) : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc 1 s, (N : ℝ) * ((1 : ℝ) / (blockRatio s m : ℝ)) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl hterm
      _ = (N : ℝ) * ∑ m ∈ Finset.Icc 1 s, (1 : ℝ) / (blockRatio s m : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (sum_inv_blockRatio_le_one hs) (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
  exact Nat.cast_le.mp hreal

/-- Explicit residue modulo $r_i N$ assigned to index `j : Fin (s * N)` in the $i$-th block:
writing $t = j \bmod N = r_i u + v$ with $0 \le u < N / r_i$ and $0 \le v < r_i$, we take
$(\mathrm{blockOffset}(i) + u) + v N$. -/
private noncomputable def lowerResidue (s N : ℕ) (j : Fin (s * N)) : ℕ :=
  let i := j.val / N + 1
  let t := j.val % N
  let r := blockRatio s i
  blockOffset s N i + t / r + (t % r) * N

private lemma blockOffset_add_subindex_lt_N {s N : ℕ} (hs : 1 ≤ s) (hN : 0 < N)
    (hdvd : blockLcm s ∣ N) (j : Fin (s * N)) :
    let i := j.val / N + 1
    let r := blockRatio s i
    (j.val % N) / r < N / r ∧ blockOffset s N i + (j.val % N) / r < N := by
  obtain ⟨_, _, hi_mem⟩ := pos_and_blockIndex_mem_of_fin j
  obtain ⟨hi1, his⟩ := Finset.mem_Icc.mp hi_mem
  let i := j.val / N + 1
  let r := blockRatio s i
  have hi1' : 1 ≤ i := hi1
  have hr_pos : 0 < r := blockRatio_pos hs hi1
  have hr_dvd : r ∣ N := (blockRatio_dvd_blockLcm hi_mem).trans hdvd
  have hu_lt : (j.val % N) / r < N / r := by
    rw [Nat.div_lt_iff_lt_mul hr_pos, Nat.div_mul_cancel hr_dvd]
    exact Nat.mod_lt j.val hN
  have hsum_le : blockOffset s N i + N / r ≤ N := by
    have h1 : blockOffset s N i + N / r = ∑ m ∈ Finset.Icc 1 i, N / blockRatio s m := by
      dsimp only [blockOffset, r]
      rw [← Finset.sum_Ico_succ_top hi1', Finset.Ico_add_one_right_eq_Icc]
    rw [h1]
    exact (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right his)).trans
      (sum_div_blockRatio_le hs hdvd)
  exact ⟨hu_lt, (Nat.add_lt_add_left hu_lt _).trans_le hsum_le⟩

/-- Whenever $s \ge 1$, $N > 0$, and $\mathrm{lcm}(r_1, \dots, r_s) \mid N$, the $s N$ step sizes
`lowerStep s N` form the common differences of pairwise disjoint infinite arithmetic
progressions. -/
theorem hasDisjointArithProgs_lowerStep {s N : ℕ} (hs : 1 ≤ s) (hN : 0 < N)
    (hdvd : blockLcm s ∣ N) :
    HasDisjointArithProgs (lowerStep s N) := by
  rw [hasDisjointArithProgs_iff]
  refine ⟨fun j ↦ (lowerResidue s N j : ℤ), fun j₁ j₂ hj ↦ ?_⟩
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hj
  rw [mem_arithProg_iff] at hx₁ hx₂
  obtain ⟨z₁, hz₁⟩ := hx₁
  obtain ⟨z₂, hz₂⟩ := hx₂
  let i₁ := j₁.val / N + 1
  let i₂ := j₂.val / N + 1
  let t₁ := j₁.val % N
  let t₂ := j₂.val % N
  let r₁ := blockRatio s i₁
  let r₂ := blockRatio s i₂
  let u₁ := t₁ / r₁
  let u₂ := t₂ / r₂
  let v₁ := t₁ % r₁
  let v₂ := t₂ % r₂
  let a₁ := blockOffset s N i₁ + u₁
  let a₂ := blockOffset s N i₂ + u₂
  obtain ⟨hu₁_lt, ha₁_lt⟩ := blockOffset_add_subindex_lt_N hs hN hdvd j₁
  obtain ⟨hu₂_lt, ha₂_lt⟩ := blockOffset_add_subindex_lt_N hs hN hdvd j₂
  have hNZ : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  have hx₁_decomp : x = (a₁ : ℤ) + ((v₁ : ℤ) + (r₁ : ℤ) * z₁) * (N : ℤ) := by
    rw [hz₁, lowerStep_def]
    dsimp only [lowerResidue, a₁, u₁, v₁, r₁, t₁, i₁]
    push_cast
    ring
  have hx₂_decomp : x = (a₂ : ℤ) + ((v₂ : ℤ) + (r₂ : ℤ) * z₂) * (N : ℤ) := by
    rw [hz₂, lowerStep_def]
    dsimp only [lowerResidue, a₂, u₂, v₂, r₂, t₂, i₂]
    push_cast
    ring
  have ha_eq : a₁ = a₂ := by
    have hm₁ : x % (N : ℤ) = (a₁ : ℤ) := by
      rw [hx₁_decomp, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg a₁) (Nat.cast_lt.mpr ha₁_lt)]
    have hm₂ : x % (N : ℤ) = (a₂ : ℤ) := by
      rw [hx₂_decomp, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg a₂) (Nat.cast_lt.mpr ha₂_lt)]
    exact_mod_cast hm₁.symm.trans hm₂
  have hi₁_ge : 1 ≤ i₁ := Nat.le_add_left 1 _
  have hi₂_ge : 1 ≤ i₂ := Nat.le_add_left 1 _
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exfalso
      have hle := blockOffset_add_div_le s N hi₁_ge hlt
      have hlt_a : a₁ < a₂ :=
        (Nat.add_lt_add_left hu₁_lt _).trans_le (hle.trans (Nat.le_add_right _ _))
      exact hlt_a.ne ha_eq
    · exact heq
    · exfalso
      have hle := blockOffset_add_div_le s N hi₂_ge hgt
      have hlt_a : a₂ < a₁ :=
        (Nat.add_lt_add_left hu₂_lt _).trans_le (hle.trans (Nat.le_add_right _ _))
      exact hlt_a.ne ha_eq.symm
  have hu_eq : u₁ = u₂ := by
    have ha_eq' : blockOffset s N i₁ + u₁ = blockOffset s N i₁ + u₂ := by
      dsimp only [a₁, a₂] at ha_eq
      rwa [← hi_eq] at ha_eq
    exact Nat.add_left_cancel ha_eq'
  have hr_eq : r₁ = r₂ := congrArg (blockRatio s) hi_eq
  have hr₁_pos : 0 < r₁ := blockRatio_pos hs hi₁_ge
  have hr₁Z : (0 : ℤ) < (r₁ : ℤ) := Nat.cast_pos.mpr hr₁_pos
  have hv_rel : (v₁ : ℤ) + z₁ * (r₁ : ℤ) = (v₂ : ℤ) + z₂ * (r₁ : ℤ) := by
    have hmul_N : ((v₁ : ℤ) + (r₁ : ℤ) * z₁) * (N : ℤ) =
        ((v₂ : ℤ) + (r₁ : ℤ) * z₂) * (N : ℤ) := by
      have hcomb := hx₁_decomp.symm.trans hx₂_decomp
      rw [ha_eq, ← hr_eq] at hcomb
      linarith
    have hcancel := mul_right_cancel₀ hNZ.ne' hmul_N
    linarith
  have hv_eq : v₁ = v₂ := by
    have hv₁_lt : v₁ < r₁ := Nat.mod_lt t₁ hr₁_pos
    have hv₂_lt : v₂ < r₁ := hr_eq ▸ Nat.mod_lt t₂ (hr_eq ▸ hr₁_pos)
    have hm := congrArg (· % (r₁ : ℤ)) hv_rel
    rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Nat.cast_nonneg v₁) (Nat.cast_lt.mpr hv₁_lt),
      Int.emod_eq_of_lt (Nat.cast_nonneg v₂) (Nat.cast_lt.mpr hv₂_lt)] at hm
    exact_mod_cast hm
  have ht_eq : t₁ = t₂ := by
    calc
      t₁ = r₁ * u₁ + v₁ := (Nat.div_add_mod t₁ r₁).symm
      _ = r₂ * u₂ + v₂ := by rw [hr_eq, hu_eq, hv_eq]
      _ = t₂ := Nat.div_add_mod t₂ r₂
  have hdiv_eq : j₁.val / N = j₂.val / N := Nat.add_right_cancel hi_eq
  apply Fin.ext
  calc
    j₁.val = N * (j₁.val / N) + t₁ := (Nat.div_add_mod j₁.val N).symm
    _ = N * (j₂.val / N) + t₂ := by rw [hdiv_eq, ht_eq]
    _ = j₂.val := Nat.div_add_mod j₂.val N

/-! ### Prime-scaled tuple $\pi_j = \theta_j p_j$ and block-sum asymptotic -/

/-- The prime-scaled $s N$-tuple $\pi_j = \theta_j p_{j+1}$, multiplying the block step
`lowerStep s N j` by the $(j + 1)$-st prime. -/
noncomputable def lowerTuple (s N : ℕ) (j : Fin (s * N)) : ℕ :=
  lowerStep s N j * Nat.nthPrimeOne (j.val + 1)

/-- Definitional unfolding of `lowerTuple`. -/
theorem lowerTuple_def (s N : ℕ) (j : Fin (s * N)) :
    lowerTuple s N j = lowerStep s N j * Nat.nthPrimeOne (j.val + 1) := by
  rfl

/-- Every entry of `lowerTuple s N` is strictly positive. -/
theorem lowerTuple_pos {s N : ℕ} (j : Fin (s * N)) : 0 < lowerTuple s N j :=
  mul_pos (lowerStep_pos j) (Nat.nthPrimeOne_pos (j.val + 1))

/-- Whenever $s \ge 1$, $N > 0$, and $\mathrm{lcm}(r_1, \dots, r_s) \mid N$, the prime-scaled tuple
`lowerTuple s N` admits pairwise disjoint infinite arithmetic progressions. -/
theorem hasDisjointArithProgs_lowerTuple {s N : ℕ} (hs : 1 ≤ s) (hN : 0 < N)
    (hdvd : blockLcm s ∣ N) :
    HasDisjointArithProgs (lowerTuple s N) := by
  obtain ⟨f, hf⟩ := hasDisjointArithProgs_iff.mp (hasDisjointArithProgs_lowerStep hs hN hdvd)
  rw [hasDisjointArithProgs_iff]
  refine ⟨f, fun j₁ j₂ hj ↦ (hf hj).mono ?_ ?_⟩
  · exact arithProg_subset_of_dvd (dvd_mul_right _ _)
  · exact arithProg_subset_of_dvd (dvd_mul_right _ _)

/-- Whenever $s \ge 1$, $N > 0$, $\mathrm{lcm}(r_1, \dots, r_s) \mid N$, and
$\sum_j \pi_j \le n$, `lowerTuple s N` is an admissible Landau--Okhotin tuple for `n`. -/
theorem isLandauOkhotinTuple_lowerTuple {n s N : ℕ} (hs : 1 ≤ s) (hN : 0 < N)
    (hdvd : blockLcm s ∣ N) (hsum : ∑ j : Fin (s * N), lowerTuple s N j ≤ n) :
    IsLandauOkhotinTuple n (lowerTuple s N) := by
  rw [isLandauOkhotinTuple_iff, isLandauTuple_iff]
  exact ⟨⟨fun j ↦ lowerTuple_pos j, hsum⟩, hasDisjointArithProgs_lowerTuple hs hN hdvd⟩

/-- The product of the first $s N$ primes divides the least common multiple of `lowerTuple s N`,
yielding $\log(p_1 \cdots p_{s N}) \le \log \mathrm{lcm}(\pi_1, \dots, \pi_{s N})$. -/
theorem log_prod_nthPrimeOne_le_log_lcm_lowerTuple {s N : ℕ} :
    Real.log ((∏ m ∈ Finset.Icc 1 (s * N), Nat.nthPrimeOne m : ℕ) : ℝ) ≤
      Real.log ((Finset.univ.lcm (lowerTuple s N) : ℕ) : ℝ) := by
  have hdvd : ∏ m ∈ Finset.Icc 1 (s * N), Nat.nthPrimeOne m ∣
      Finset.univ.lcm (lowerTuple s N) := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ fun m hm ↦ Int.natCast_dvd_natCast.mpr ?_
    · intro m₁ hm₁ m₂ hm₂ hne
      have hp₁ : (Nat.nthPrimeOne m₁).Prime := Nat.nthPrimeOne_prime m₁
      have hp₂ : (Nat.nthPrimeOne m₂).Prime := Nat.nthPrimeOne_prime m₂
      refine Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp₁ hp₂).mpr fun heq ↦ hne ?_)
      exact Nat.strictMonoOn_nthPrimeOne.injOn (Finset.mem_Icc.mp hm₁).1
        (Finset.mem_Icc.mp hm₂).1 heq
    · obtain ⟨hm1, hmsN⟩ := Finset.mem_Icc.mp hm
      let j : Fin (s * N) := ⟨m - 1, by omega⟩
      have hj_eq : j.val + 1 = m := by dsimp only [j]; omega
      have hp_dvd : Nat.nthPrimeOne m ∣ lowerTuple s N j := by
        rw [lowerTuple_def, hj_eq]
        exact dvd_mul_left _ _
      exact hp_dvd.trans (Finset.dvd_lcm (Finset.mem_univ j))
  have hprod_pos : 0 < ∏ m ∈ Finset.Icc 1 (s * N), Nat.nthPrimeOne m :=
    Finset.prod_pos fun m _ ↦ Nat.nthPrimeOne_pos m
  have hlcm_pos : 0 < Finset.univ.lcm (lowerTuple s N) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (lowerTuple_pos j).ne')
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd hlcm_pos hdvd))

/-- Weighted block-ratio sum $\sum_{i=1}^s (2i - 1) r_i = r_1 + 3 r_2 + \dots + (2s - 1) r_s$
governing the leading constant of $\sum_j \pi_j$. -/
noncomputable def blockWeight (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 s, (2 * i - 1) * blockRatio s i

/-- Definitional unfolding of `blockWeight`. -/
theorem blockWeight_def (s : ℕ) :
    blockWeight s = ∑ i ∈ Finset.Icc 1 s, (2 * i - 1) * blockRatio s i := by
  rfl

/-- For `s ≥ 1`, `blockWeight s` is strictly positive. -/
theorem blockWeight_pos {s : ℕ} (hs : 1 ≤ s) : 0 < blockWeight s :=
  Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hs⟩, by simpa using blockRatio_pos hs le_rfl⟩

/-- The dimensionless block-efficiency ratio $\kappa(s) = s^3 / \sum_{i=1}^s (2i - 1) r_i$. -/
noncomputable def kappa (s : ℕ) : ℝ :=
  (s : ℝ) ^ 3 / (blockWeight s : ℝ)

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (s : ℕ) :
    kappa s = (s : ℝ) ^ 3 / (blockWeight s : ℝ) := by
  rfl

/-- For `s ≥ 1`, `kappa s` is strictly positive. -/
theorem kappa_pos {s : ℕ} (hs : 1 ≤ s) : 0 < kappa s :=
  div_pos (pow_pos (Nat.cast_pos.mpr hs) 3) (Nat.cast_pos.mpr (blockWeight_pos hs))

private lemma sum_Icc_block_grouping (w : ℕ → ℕ) (m N : ℕ) :
    ∑ r ∈ Finset.Icc 1 (m * N), w ((r - 1) / N + 1) * Nat.nthPrimeOne r =
      ∑ i ∈ Finset.Icc 1 m, w i * ∑ r ∈ Finset.Ioc ((i - 1) * N) (i * N), Nat.nthPrimeOne r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · induction m with
    | zero => simp
    | succ m ih =>
      have hsplit_lhs :
          ∑ r ∈ Finset.Icc 1 ((m + 1) * N), w ((r - 1) / N + 1) * Nat.nthPrimeOne r =
            (∑ r ∈ Finset.Icc 1 (m * N), w ((r - 1) / N + 1) * Nat.nthPrimeOne r) +
              ∑ r ∈ Finset.Ioc (m * N) ((m + 1) * N),
                w ((r - 1) / N + 1) * Nat.nthPrimeOne r := by
        have h1 : Finset.Icc 1 (m * N) = Finset.Ioc 0 (m * N) := by
          ext x; simp [Nat.succ_le_iff]
        have h2 : Finset.Icc 1 ((m + 1) * N) = Finset.Ioc 0 ((m + 1) * N) := by
          ext x; simp [Nat.succ_le_iff]
        rw [h1, h2, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (m * N))
          (Nat.mul_le_mul_right N (Nat.le_succ m))]
      have htail :
          ∑ r ∈ Finset.Ioc (m * N) ((m + 1) * N), w ((r - 1) / N + 1) * Nat.nthPrimeOne r =
            w (m + 1) * ∑ r ∈ Finset.Ioc (m * N) ((m + 1) * N), Nat.nthPrimeOne r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ioc] at hr
        have hdiv : (r - 1) / N = m := by
          have hnm : N * m = m * N := Nat.mul_comm N m
          have hmn1 : (m + 1) * N = m * N + N := by ring
          have hdecomp : r - 1 = (r - 1 - m * N) + N * m := by omega
          have hrem_lt : r - 1 - m * N < N := by omega
          rw [hdecomp, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hrem_lt, zero_add]
        rw [hdiv]
      have hsplit_rhs :
          ∑ i ∈ Finset.Icc 1 (m + 1),
              w i * ∑ r ∈ Finset.Ioc ((i - 1) * N) (i * N), Nat.nthPrimeOne r =
            (∑ i ∈ Finset.Icc 1 m,
                w i * ∑ r ∈ Finset.Ioc ((i - 1) * N) (i * N), Nat.nthPrimeOne r) +
              w (m + 1) * ∑ r ∈ Finset.Ioc (m * N) ((m + 1) * N), Nat.nthPrimeOne r := by
        have h1 : Finset.Icc 1 m = Finset.Ioc 0 m := by ext x; simp [Nat.succ_le_iff]
        have h2 : Finset.Icc 1 (m + 1) = Finset.Ioc 0 (m + 1) := by ext x; simp [Nat.succ_le_iff]
        rw [h1, h2, Finset.sum_Ioc_succ_top (Nat.zero_le m), Nat.add_sub_cancel]
      rw [hsplit_lhs, ih, htail, hsplit_rhs]

/-- Exact block-sum identity regrouping `lowerTuple s N` into `s` consecutive blocks of `N` primes:
$\sum_{j=1}^{sN} \pi_j = \sum_{i=1}^s r_i N \sum_{r=(i-1)N+1}^{iN} p_r$. -/
theorem sum_lowerTuple_eq (s N : ℕ) :
    ∑ j : Fin (s * N), lowerTuple s N j =
      ∑ i ∈ Finset.Icc 1 s,
        blockRatio s i * N * ∑ r ∈ Finset.Ioc ((i - 1) * N) (i * N), Nat.nthPrimeOne r := by
  rw [← sum_Icc_block_grouping (fun i ↦ blockRatio s i * N) s N]
  rcases Nat.eq_zero_or_pos (s * N) with hsN0 | hsN
  · simp [hsN0]
  · refine Finset.sum_nbij' (fun j : Fin (s * N) ↦ j.val + 1)
      (fun r : ℕ ↦ ⟨(r - 1) % (s * N), Nat.mod_lt _ hsN⟩) ?_ ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _; exact Finset.mem_univ _
    · intro j _; ext; simp [Nat.mod_eq_of_lt j.isLt]
    · intro r hr
      rw [Finset.mem_Icc] at hr
      simp only [Nat.mod_eq_of_lt (by omega : r - 1 < s * N)]
      omega
    · intro j _
      simp [lowerTuple_def, lowerStep_def]

private noncomputable def primePartialSum (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, (Nat.nthPrimeOne r : ℝ)

private lemma primePartialSum_mul_sub_isLittleO (a : ℕ) :
    (fun N : ℕ ↦
        primePartialSum (a * N) - (1 / 2 : ℝ) * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 * Real.log (N : ℝ))
      =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [primePartialSum]
  · have hm_atTop : Tendsto (fun N : ℕ ↦ a * N) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N ha) tendsto_id
    have hcomp :
        (fun N : ℕ ↦ primePartialSum (a * N)) ~[atTop]
          fun N : ℕ ↦ (1 / 2 : ℝ) * ((a * N : ℕ) : ℝ) ^ 2 * Real.log ((a * N : ℕ) : ℝ) :=
      (isEquivalent_sum_nthPrimeOne.comp_tendsto hm_atTop).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    have hlog_eq : (fun N : ℕ ↦ Real.log ((a * N : ℕ) : ℝ)) ~[atTop]
        fun N : ℕ ↦ Real.log (N : ℝ) := by
      have hconst : (fun _ : ℕ ↦ Real.log (a : ℝ)) =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) :=
        isLittleO_const_left.mpr <| Or.inr <|
          tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine (hconst.add_isEquivalent IsEquivalent.refl).congr_left ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [Pi.add_apply, Nat.cast_mul, Real.log_mul ha_ne hN_ne]
    have hrhs_eq :
        (fun N : ℕ ↦
            (1 / 2 : ℝ) * ((a * N : ℕ) : ℝ) ^ 2 * Real.log ((a * N : ℕ) : ℝ)) ~[atTop]
          fun N : ℕ ↦ (1 / 2 : ℝ) * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
      refine ((IsEquivalent.refl (u := fun N : ℕ ↦
        (1 / 2 : ℝ) * (a : ℝ) ^ 2 * (N : ℝ) ^ 2)).mul hlog_eq).congr_left ?_
      filter_upwards with N
      simp only [Pi.mul_apply, Nat.cast_mul]
      ring
    have hequiv : (fun N : ℕ ↦ primePartialSum (a * N)) ~[atTop]
        fun N : ℕ ↦ (1 / 2 : ℝ) * (a : ℝ) ^ 2 * (N : ℝ) ^ 2 * Real.log (N : ℝ) :=
      hcomp.trans hrhs_eq
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hc_ne : (1 / 2 : ℝ) * (a : ℝ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)
    have hlo := hequiv.isLittleO.const_mul_right (inv_ne_zero hc_ne)
    refine hlo.congr' (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]) ?_
    filter_upwards with N
    field_simp

/-- Block-sum asymptotic for `lowerTuple s N`: for every fixed $s \ge 1$,
$\sum_{j=1}^{sN} \pi_j \sim \frac{1}{2} (r_1 + 3 r_2 + \dots + (2s - 1) r_s) N^3 \log N$ as
$N \to \infty$. -/
theorem isEquivalent_sum_lowerTuple {s : ℕ} (hs : 1 ≤ s) :
    (fun N : ℕ ↦ (∑ j : Fin (s * N), lowerTuple s N j : ℝ)) ~[Filter.atTop]
      fun N : ℕ ↦ (1 / 2 : ℝ) * (blockWeight s : ℝ) * (N : ℝ) ^ 3 * Real.log (N : ℝ) := by
  have hterm_lo : ∀ i ∈ Finset.Icc 1 s,
      (fun N : ℕ ↦
          ((blockRatio s i * N *
              ∑ r ∈ Finset.Ioc ((i - 1) * N) (i * N), Nat.nthPrimeOne r : ℕ) : ℝ) -
            (1 / 2 : ℝ) * (((2 * i - 1) * blockRatio s i : ℕ) : ℝ) *
              (N : ℝ) ^ 3 * Real.log (N : ℝ))
        =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ 3 * Real.log (N : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hdiff_lo := (primePartialSum_mul_sub_isLittleO i).sub
      (primePartialSum_mul_sub_isLittleO (i - 1))
    have hmul_c := hdiff_lo.const_mul_left (blockRatio s i : ℝ)
    have hmul_N := (isBigO_refl (fun N : ℕ ↦ (N : ℝ)) atTop).mul_isLittleO hmul_c
    refine hmul_N.congr' ?_ ?_
    · filter_upwards with N
      have hsub_sum :
          (∑ r ∈ Finset.Ioc ((i - 1) * N) (i * N), (Nat.nthPrimeOne r : ℝ)) =
            primePartialSum (i * N) - primePartialSum ((i - 1) * N) := by
        have h1 : Finset.Icc 1 ((i - 1) * N) = Finset.Ioc 0 ((i - 1) * N) := by
          ext x; simp [Nat.succ_le_iff]
        have h2 : Finset.Icc 1 (i * N) = Finset.Ioc 0 (i * N) := by
          ext x; simp [Nat.succ_le_iff]
        have hconsec := Finset.sum_Ioc_consecutive (fun r ↦ (Nat.nthPrimeOne r : ℝ))
          (Nat.zero_le ((i - 1) * N)) (Nat.mul_le_mul_right N (Nat.sub_le i 1))
        simp only [primePartialSum, h1, h2]
        linarith
      have hodd : ((2 * i - 1 : ℕ) : ℝ) = (i : ℝ) ^ 2 - ((i - 1 : ℕ) : ℝ) ^ 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * i), Nat.cast_sub hi1]
        push_cast
        ring
      simp only [Nat.cast_mul, Nat.cast_sum, hsub_sum, hodd]
      ring
    · filter_upwards with N
      ring
  have hsum_lo := IsLittleO.sum hterm_lo
  have hc_ne : (1 / 2 : ℝ) * (blockWeight s : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (blockWeight_pos hs).ne')
  have hscaled := hsum_lo.const_mul_right hc_ne
  change (_ - _) =o[atTop] _
  refine hscaled.congr' ?_ ?_
  · filter_upwards with N
    simp only [Finset.sum_apply, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_lowerTuple_eq, blockWeight_def]
    simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  · filter_upwards with N
    ring

/-- Sequence $F_s(m) = \sum_j \pi_j$ evaluated at multiples $N = m \cdot \mathrm{lcm}(r_1, \dots,
r_s)$. -/
private noncomputable def scaledTupleSum (s m : ℕ) : ℕ :=
  ∑ j : Fin (s * (m * blockLcm s)), lowerTuple s (m * blockLcm s) j

private lemma self_le_scaledTupleSum {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    m ≤ scaledTupleSum s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · have hL : 0 < blockLcm s := blockLcm_pos hs
    have hlen : 0 < s * (m * blockLcm s) := mul_pos hs (mul_pos hm hL)
    let j₀ : Fin (s * (m * blockLcm s)) := ⟨0, hlen⟩
    have hm_le_j₀ : m ≤ lowerTuple s (m * blockLcm s) j₀ := by
      rw [lowerTuple_def, lowerStep_def]
      dsimp only [j₀]
      rw [Nat.zero_div, zero_add]
      have hr1 : 1 ≤ blockRatio s 1 := blockRatio_pos hs le_rfl
      have hp1 : 1 ≤ Nat.nthPrimeOne 1 := Nat.nthPrimeOne_pos 1
      calc
        m = 1 * (m * 1) * 1 := by ring
        _ ≤ blockRatio s 1 * (m * blockLcm s) * Nat.nthPrimeOne 1 :=
          Nat.mul_le_mul (Nat.mul_le_mul hr1 (Nat.mul_le_mul_left m hL)) hp1
    exact hm_le_j₀.trans
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))

private lemma scaledTupleSumSet_nonempty (s n : ℕ) :
    {m : ℕ | scaledTupleSum s m ≤ n}.Nonempty :=
  ⟨0, by simp [scaledTupleSum]⟩

private lemma scaledTupleSumSet_bddAbove {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    BddAbove {m : ℕ | scaledTupleSum s m ≤ n} :=
  ⟨n, fun m hm ↦ (self_le_scaledTupleSum hs m).trans hm⟩

/-- Maximal multiplier $m(n)$ such that $N = m(n) \cdot \mathrm{lcm}(r_1, \dots, r_s)$ satisfies
$\sum_j \pi_j \le n$. -/
private noncomputable def maxMultiplier (s n : ℕ) : ℕ :=
  sSup {m : ℕ | scaledTupleSum s m ≤ n}

private lemma scaledTupleSum_maxMultiplier_le {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    scaledTupleSum s (maxMultiplier s n) ≤ n :=
  Nat.sSup_mem (scaledTupleSumSet_nonempty s n) (scaledTupleSumSet_bddAbove hs n)

private lemma lt_scaledTupleSum_maxMultiplier_succ {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    n < scaledTupleSum s (maxMultiplier s n + 1) := by
  by_contra! hle
  have hmem : maxMultiplier s n + 1 ≤ maxMultiplier s n :=
    le_csSup (scaledTupleSumSet_bddAbove hs n) hle
  omega

private lemma tendsto_maxMultiplier_atTop {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (maxMultiplier s) atTop atTop :=
  tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr
    ⟨scaledTupleSum s M, fun n hn ↦ le_csSup (scaledTupleSumSet_bddAbove hs n) hn⟩

private lemma isEquivalent_cube {ι : Type*} {l : Filter ι} {u v : ι → ℝ} (h : u ~[l] v) :
    (fun x ↦ (u x) ^ 3) ~[l] fun x ↦ (v x) ^ 3 := by
  refine ((h.mul h).mul h).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

private lemma isEquivalent_id_at_maxMultiplier {s : ℕ} (hs : 1 ≤ s) :
    (fun n : ℕ ↦ (n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦
        (1 / 2 : ℝ) * (blockWeight s : ℝ) * ((maxMultiplier s n * blockLcm s : ℕ) : ℝ) ^ 3 *
          Real.log ((maxMultiplier s n * blockLcm s : ℕ) : ℝ) := by
  let L := blockLcm s
  have hL : 0 < L := blockLcm_pos hs
  let G : ℕ → ℝ := fun N ↦ (1 / 2 : ℝ) * (blockWeight s : ℝ) * (N : ℝ) ^ 3 * Real.log (N : ℝ)
  have hmL_atTop : Tendsto (fun m : ℕ ↦ m * L) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hL) tendsto_id
  have hF_eq : (fun m : ℕ ↦ (scaledTupleSum s m : ℝ)) ~[atTop] fun m : ℕ ↦ G (m * L) :=
    (((isEquivalent_sum_lowerTuple hs).comp_tendsto hmL_atTop).congr_left
      (Eventually.of_forall fun _ ↦ (Nat.cast_sum _ _).symm)).congr_right
      (Eventually.of_forall fun _ ↦ rfl)
  have hsucc_mul :
      (fun m : ℕ ↦ (((m + 1) * L : ℕ) : ℝ)) ~[atTop] fun m : ℕ ↦ ((m * L : ℕ) : ℝ) := by
    have h1 : (fun _ : ℕ ↦ (L : ℝ)) =o[atTop] fun m : ℕ ↦ ((m * L : ℕ) : ℝ) :=
      isLittleO_const_left.mpr <| Or.inr <|
        tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop.comp hmL_atTop)
    refine (IsEquivalent.refl.add_isLittleO h1).congr_left ?_
    filter_upwards with m
    simp only [Pi.add_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hsucc_log :
      (fun m : ℕ ↦ Real.log (((m + 1) * L : ℕ) : ℝ)) ~[atTop]
        fun m : ℕ ↦ Real.log ((m * L : ℕ) : ℝ) :=
    isEquivalent_log_of_isEquivalent hsucc_mul (tendsto_natCast_atTop_atTop.comp hmL_atTop)
  have hG_succ : (fun m : ℕ ↦ G ((m + 1) * L)) ~[atTop] fun m : ℕ ↦ G (m * L) := by
    have hpow3 := isEquivalent_cube hsucc_mul
    refine (((IsEquivalent.refl (u := fun _ : ℕ ↦
      (1 / 2 : ℝ) * (blockWeight s : ℝ))).mul hpow3).mul hsucc_log).congr_left ?_
    filter_upwards with m
    rfl
  have hF_succ_eq : (fun m : ℕ ↦ (scaledTupleSum s (m + 1) : ℝ)) ~[atTop]
      fun m : ℕ ↦ G (m * L) := by
    have hcomp : (fun m : ℕ ↦ (scaledTupleSum s (m + 1) : ℝ)) ~[atTop]
        fun m : ℕ ↦ G ((m + 1) * L) :=
      (hF_eq.comp_tendsto (tendsto_add_atTop_nat 1)).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    exact hcomp.trans hG_succ
  have hmOf := tendsto_maxMultiplier_atTop hs
  have hlo_eq :
      (fun n : ℕ ↦ (scaledTupleSum s (maxMultiplier s n) : ℝ)) ~[atTop]
        fun n : ℕ ↦ G (maxMultiplier s n * L) :=
    (hF_eq.comp_tendsto hmOf).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ rfl)
  have hhi_eq :
      (fun n : ℕ ↦ (scaledTupleSum s (maxMultiplier s n + 1) : ℝ)) ~[atTop]
        fun n : ℕ ↦ G (maxMultiplier s n * L) :=
    (hF_succ_eq.comp_tendsto hmOf).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ rfl)
  have hG_pos : ∀ᶠ n : ℕ in atTop, 0 < G (maxMultiplier s n * L) := by
    filter_upwards [hmOf.eventually_ge_atTop 2] with n hn2
    have hNL2 : 2 ≤ maxMultiplier s n * L :=
      hn2.trans (Nat.le_mul_of_pos_right _ hL)
    have hbw : 0 < (blockWeight s : ℝ) := Nat.cast_pos.mpr (blockWeight_pos hs)
    have hNpos : 0 < ((maxMultiplier s n * L : ℕ) : ℝ) := by positivity
    have hlog : 0 < Real.log ((maxMultiplier s n * L : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hNL2)
    dsimp only [G]
    positivity
  have hG_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ G (maxMultiplier s n * L) :=
    hG_pos.mono fun _ h ↦ h.le
  rw [isEquivalent_iff_asymptoticallyLE_and_asymptoticallyGE hG_pos]
  refine ⟨?_, ?_⟩
  · have hle1 : AsymptoticallyLE atTop (fun n : ℕ ↦ (n : ℝ))
        (fun n : ℕ ↦ (scaledTupleSum s (maxMultiplier s n + 1) : ℝ)) :=
      AsymptoticallyLE.of_eventually_le <| Eventually.of_forall fun n ↦
        Nat.cast_le.mpr (lt_scaledTupleSum_maxMultiplier_succ hs n).le
    exact hle1.trans (AsymptoticallyLE.of_isEquivalent hhi_eq) hG_nn
  · have hge1 : AsymptoticallyGE atTop (fun n : ℕ ↦ (n : ℝ))
        (fun n : ℕ ↦ (scaledTupleSum s (maxMultiplier s n) : ℝ)) :=
      AsymptoticallyGE.of_eventually_ge <| Eventually.of_forall fun n ↦
        Nat.cast_le.mpr (scaledTupleSum_maxMultiplier_le hs n)
    exact hge1.trans (AsymptoticallyGE.of_isEquivalent hlo_eq) hG_nn

/-- For every fixed integer parameter $s \ge 1$, the Landau--Okhotin function satisfies
$\log^3 \tilde{g}(n) \succcurlyeq \frac{2}{9} \kappa(s) n \log^2 n$ as $n \to \infty$. -/
theorem asymptoticallyGE_log_pow_three_landauOkhotin_kappa {s : ℕ} (hs : 1 ≤ s) :
    AsymptoticallyGE Filter.atTop
      (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3)
      (fun n : ℕ ↦ (2 / 9 : ℝ) * kappa s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  let L := blockLcm s
  have hL : 0 < L := blockLcm_pos hs
  let Nseq : ℕ → ℕ := fun n ↦ maxMultiplier s n * L
  let kseq : ℕ → ℕ := fun n ↦ s * Nseq n
  have hmOf : Tendsto (maxMultiplier s) atTop atTop := tendsto_maxMultiplier_atTop hs
  have hNseq_atTop : Tendsto Nseq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ hL) hmOf
  have hkseq_atTop : Tendsto kseq atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ hs) hNseq_atTop
  have hY_atTop : Tendsto (fun n : ℕ ↦ (Nseq n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNseq_atTop
  have hc_pos : 0 < (1 / 2 : ℝ) * (blockWeight s : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (blockWeight_pos hs))
  have hXY_rpow :
      (fun n : ℕ ↦ (n : ℝ)) ~[atTop]
        fun n : ℕ ↦
          ((1 / 2 : ℝ) * (blockWeight s : ℝ)) * (Nseq n : ℝ) ^ (3 : ℝ) *
            (Real.log (Nseq n : ℝ)) ^ (1 : ℝ) := by
    refine (isEquivalent_id_at_maxMultiplier hs).congr_right ?_
    filter_upwards with n
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
  have hN3 :
      (fun n : ℕ ↦ (Nseq n : ℝ) ^ 3) ~[atTop]
        fun n : ℕ ↦ 6 / (blockWeight s : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    have hinv := isEquivalent_rpow_of_isEquivalent_mul_rpow_log tendsto_natCast_atTop_atTop
      hY_atTop (by norm_num : (0 : ℝ) < 3) hXY_rpow
    refine (hinv.congr_left ?_).congr_right ?_
    · filter_upwards with n
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · filter_upwards with n
      rw [Real.rpow_one, Real.rpow_one]
      have hbw : (blockWeight s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockWeight_pos hs).ne'
      field_simp
      ring
  have hlogN :
      (fun n : ℕ ↦ Real.log (Nseq n : ℝ)) ~[atTop]
        fun n : ℕ ↦ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
    have hlog := isEquivalent_log_of_isEquivalent_mul_rpow_log tendsto_natCast_atTop_atTop
      hY_atTop (by norm_num : (0 : ℝ) < 3) hXY_rpow
    refine ((IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / 3 : ℝ))).mul hlog.symm).congr_left ?_
    filter_upwards with n
    simp only [Pi.mul_apply]
    ring
  have hlogk :
      (fun n : ℕ ↦ Real.log (kseq n : ℝ)) ~[atTop]
        fun n : ℕ ↦ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
    have hconst : (fun _ : ℕ ↦ Real.log (s : ℝ)) =o[atTop] fun n : ℕ ↦ Real.log (Nseq n : ℝ) :=
      isLittleO_const_left.mpr <| Or.inr <|
        tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp hY_atTop)
    have hk_eq_N : (fun n : ℕ ↦ Real.log (kseq n : ℝ)) ~[atTop]
        fun n : ℕ ↦ Real.log (Nseq n : ℝ) := by
      refine (hconst.add_isEquivalent IsEquivalent.refl).congr_left ?_
      filter_upwards [hNseq_atTop.eventually_ge_atTop 1] with n hn1
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN_ne : (Nseq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [kseq, Pi.add_apply, Nat.cast_mul, Real.log_mul hs_ne hN_ne]
    exact hk_eq_N.trans hlogN
  have hklog_cube :
      (fun n : ℕ ↦ ((kseq n : ℝ) * Real.log (kseq n : ℝ)) ^ 3) ~[atTop]
        fun n : ℕ ↦ (2 / 9 : ℝ) * kappa s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hlogk3 := isEquivalent_cube hlogk
    have hcomb := ((IsEquivalent.refl (u := fun _ : ℕ ↦ (s : ℝ) ^ 3)).mul hN3).mul hlogk3
    refine (hcomb.congr_left ?_).congr_right ?_
    · filter_upwards with n
      simp only [kseq, Pi.mul_apply, Nat.cast_mul]
      ring
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
      have hbw_ne : (blockWeight s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockWeight_pos hs).ne'
      simp only [Pi.mul_apply, kappa_def]
      field_simp
      ring
  have hprim :
      (fun n : ℕ ↦ Real.log ((∏ m ∈ Finset.Icc 1 (kseq n), Nat.nthPrimeOne m : ℕ) : ℝ)) ~[atTop]
        fun n : ℕ ↦ (kseq n : ℝ) * Real.log (kseq n : ℝ) :=
    (isEquivalent_log_prod_nthPrimeOne.comp_tendsto hkseq_atTop).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
  have hprim_cube :
      (fun n : ℕ ↦ (Real.log ((∏ m ∈ Finset.Icc 1 (kseq n), Nat.nthPrimeOne m : ℕ) : ℝ)) ^ 3)
        ~[atTop]
        fun n : ℕ ↦ (2 / 9 : ℝ) * kappa s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    (isEquivalent_cube hprim).trans hklog_cube
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (Real.log ((∏ m ∈ Finset.Icc 1 (kseq n), Nat.nthPrimeOne m : ℕ) : ℝ)) ^ 3 ≤
        (Real.log (landauOkhotin n : ℝ)) ^ 3 := by
    filter_upwards [hmOf.eventually_ge_atTop 1] with n hm1
    have hN_pos : 0 < Nseq n := mul_pos hm1 hL
    have hdvd : blockLcm s ∣ Nseq n := dvd_mul_left L (maxMultiplier s n)
    have hsum : ∑ j : Fin (s * Nseq n), lowerTuple s (Nseq n) j ≤ n :=
      scaledTupleSum_maxMultiplier_le hs n
    have hadm : IsLandauOkhotinTuple n (lowerTuple s (Nseq n)) :=
      isLandauOkhotinTuple_lowerTuple hs hN_pos hdvd hsum
    have hlcm_le : Finset.univ.lcm (lowerTuple s (Nseq n)) ≤ landauOkhotin n :=
      lcm_le_landauOkhotin hadm
    have hlcm_pos : 0 < Finset.univ.lcm (lowerTuple s (Nseq n)) :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (lowerTuple_pos j).ne')
    have hlog_le :
        Real.log ((∏ m ∈ Finset.Icc 1 (kseq n), Nat.nthPrimeOne m : ℕ) : ℝ) ≤
          Real.log (landauOkhotin n : ℝ) :=
      log_prod_nthPrimeOne_le_log_lcm_lowerTuple.trans
        (Real.log_le_log (Nat.cast_pos.mpr hlcm_pos) (Nat.cast_le.mpr hlcm_le))
    have hprod_ge1 : 1 ≤ ∏ m ∈ Finset.Icc 1 (kseq n), Nat.nthPrimeOne m :=
      Finset.one_le_prod fun m _ ↦ Nat.nthPrimeOne_pos m
    exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hprod_ge1)) hlog_le 3
  have hrhs_nn : ∀ᶠ n : ℕ in atTop,
      0 ≤ (2 / 9 : ℝ) * kappa s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards with n
    have hk_pos : 0 < kappa s := kappa_pos hs
    positivity
  exact (AsymptoticallyGE.of_eventually_ge hev_le).trans
    (AsymptoticallyGE.of_isEquivalent hprim_cube) hrhs_nn

/-! ### Limit $\kappa(s) \to 9 / 8$ and sharp asymptotic lower bound -/

private lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
    norm_num

private lemma blockWeight_sandwich (s : ℕ) :
    2 * (sqrtSum s) ^ 2 - (s : ℝ) * sqrtSum s ≤ (blockWeight s : ℝ) ∧
      (blockWeight s : ℝ) ≤ 2 * (sqrtSum s) ^ 2 + 2 * (s : ℝ) ^ 2 := by
  have hcard : ∑ _i ∈ Finset.Icc 1 s, (1 : ℝ) = (s : ℝ) := by
    simp [Nat.card_Icc]
  have hterm_ident : ∀ i ∈ Finset.Icc 1 s,
      ((2 * i - 1 : ℕ) : ℝ) / Real.sqrt (i : ℝ) =
        2 * Real.sqrt (i : ℝ) - 1 / Real.sqrt (i : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hsqrt_ne : Real.sqrt (i : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hi1)).ne'
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * i)]
    push_cast
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg i)]
  constructor
  · have hlo :
        ∑ i ∈ Finset.Icc 1 s, sqrtSum s * (2 * Real.sqrt (i : ℝ) - 1) ≤ (blockWeight s : ℝ) := by
      rw [blockWeight_def, Nat.cast_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hinv_le1 : 1 / Real.sqrt (i : ℝ) ≤ 1 := by
        have h1_le : (1 : ℝ) ≤ Real.sqrt (i : ℝ) := by
          simpa using Real.sqrt_le_sqrt (by exact_mod_cast hi1 : (1 : ℝ) ≤ (i : ℝ))
        exact div_le_one_of_le₀ h1_le (Real.sqrt_nonneg _)
      have hM_nn : 0 ≤ sqrtSum s := sqrtSum_nonneg s
      calc
        sqrtSum s * (2 * Real.sqrt (i : ℝ) - 1) ≤
            sqrtSum s * (2 * Real.sqrt (i : ℝ) - 1 / Real.sqrt (i : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_nn
        _ = ((2 * i - 1 : ℕ) : ℝ) * (sqrtSum s / Real.sqrt (i : ℝ)) := by
          rw [← hterm_ident i hi]; ring
        _ ≤ (((2 * i - 1) * blockRatio s i : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (div_le_blockRatio s i) (Nat.cast_nonneg _)
    have hsum_lo :
        ∑ i ∈ Finset.Icc 1 s, sqrtSum s * (2 * Real.sqrt (i : ℝ) - 1) =
          2 * (sqrtSum s) ^ 2 - (s : ℝ) * sqrtSum s := by
      have hlin : ∀ i : ℕ,
          sqrtSum s * (2 * Real.sqrt (i : ℝ) - 1) =
            2 * sqrtSum s * Real.sqrt (i : ℝ) - sqrtSum s * 1 := fun _ ↦ by ring
      simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sqrtSum_def, hcard]
      ring
    linarith
  · have hhi :
        (blockWeight s : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 s, (2 * sqrtSum s * Real.sqrt (i : ℝ) + 2 * (s : ℝ)) := by
      rw [blockWeight_def, Nat.cast_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hi1, his⟩ := Finset.mem_Icc.mp hi
      have hodd_le : ((2 * i - 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
        exact_mod_cast (by omega : 2 * i - 1 ≤ 2 * s)
      have hinv_nn : 0 ≤ sqrtSum s * (1 / Real.sqrt (i : ℝ)) :=
        mul_nonneg (sqrtSum_nonneg s) (by positivity)
      calc
        (((2 * i - 1) * blockRatio s i : ℕ) : ℝ) ≤
            ((2 * i - 1 : ℕ) : ℝ) * (sqrtSum s / Real.sqrt (i : ℝ) + 1) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (blockRatio_lt_div_add_one s i).le (Nat.cast_nonneg _)
        _ = 2 * sqrtSum s * Real.sqrt (i : ℝ) - sqrtSum s * (1 / Real.sqrt (i : ℝ)) +
              ((2 * i - 1 : ℕ) : ℝ) := by
          have h1 : ((2 * i - 1 : ℕ) : ℝ) * (sqrtSum s / Real.sqrt (i : ℝ)) =
              sqrtSum s * (((2 * i - 1 : ℕ) : ℝ) / Real.sqrt (i : ℝ)) := by ring
          rw [mul_add, mul_one, h1, hterm_ident i hi]
          ring
        _ ≤ 2 * sqrtSum s * Real.sqrt (i : ℝ) + 2 * (s : ℝ) := by linarith
    have hsum_hi :
        ∑ i ∈ Finset.Icc 1 s, (2 * sqrtSum s * Real.sqrt (i : ℝ) + 2 * (s : ℝ)) =
          2 * (sqrtSum s) ^ 2 + 2 * (s : ℝ) ^ 2 := by
      have hlin : ∀ i : ℕ,
          2 * sqrtSum s * Real.sqrt (i : ℝ) + 2 * (s : ℝ) =
            2 * sqrtSum s * Real.sqrt (i : ℝ) + 2 * (s : ℝ) * 1 := fun _ ↦ by ring
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, ← sqrtSum_def, hcard]
      ring
    linarith

/-- Asymptotic equivalence $\sum_{i=1}^s (2i - 1) r_i \sim \frac{8}{9} s^3$ as $s \to \infty$. -/
theorem isEquivalent_blockWeight :
    (fun s : ℕ ↦ (blockWeight s : ℝ)) ~[Filter.atTop] fun s : ℕ ↦ (8 / 9 : ℝ) * (s : ℝ) ^ 3 := by
  let u : ℕ → ℝ := fun s ↦ sqrtSum s / ((s : ℝ) * Real.sqrt (s : ℝ))
  have hu_lim : Tendsto u atTop (nhds (2 / 3 : ℝ)) := by
    have h1 : Tendsto (fun s : ℕ ↦ sqrtSum s / ((2 / 3 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ)))
        atTop (nhds 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_sqrtSum
      filter_upwards [eventually_ge_atTop 1] with s hs
      exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _).ne'
    have h2 := h1.const_mul (2 / 3 : ℝ)
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s _
    dsimp only [u]
    rw [rpow_three_halves (s : ℝ) (Nat.cast_nonneg s)]
    field_simp
  have hsqrt_inv : Tendsto (fun s : ℕ ↦ (Real.sqrt (s : ℝ))⁻¹) atTop (nhds 0) := by
    have hsqrt_atTop : Tendsto (fun s : ℕ ↦ Real.sqrt (s : ℝ)) atTop atTop := by
      refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop |>.congr fun s ↦ ?_
      exact (Real.sqrt_eq_rpow (s : ℝ)).symm
    exact tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hinv_s : Tendsto (fun s : ℕ ↦ (2 : ℝ) / (s : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
  have hlo_lim : Tendsto (fun s : ℕ ↦ 2 * (u s) ^ 2 - u s * (Real.sqrt (s : ℝ))⁻¹)
      atTop (nhds (8 / 9 : ℝ)) := by
    have hsq : Tendsto (fun s : ℕ ↦ 2 * (u s) ^ 2) atTop (nhds (8 / 9 : ℝ)) := by
      convert (hu_lim.pow 2).const_mul (2 : ℝ) using 1
      norm_num
    have hrem : Tendsto (fun s : ℕ ↦ u s * (Real.sqrt (s : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using hu_lim.mul hsqrt_inv
    simpa using hsq.sub hrem
  have hhi_lim : Tendsto (fun s : ℕ ↦ 2 * (u s) ^ 2 + (2 : ℝ) / (s : ℝ))
      atTop (nhds (8 / 9 : ℝ)) := by
    have hsq : Tendsto (fun s : ℕ ↦ 2 * (u s) ^ 2) atTop (nhds (8 / 9 : ℝ)) := by
      convert (hu_lim.pow 2).const_mul (2 : ℝ) using 1
      norm_num
    simpa using hsq.add hinv_s
  have hdiv_s3 : Tendsto (fun s : ℕ ↦ (blockWeight s : ℝ) / (s : ℝ) ^ 3)
      atTop (nhds (8 / 9 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
      have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
      have hs3_pos : 0 < (s : ℝ) ^ 3 := pow_pos hs_pos 3
      have hident :
          2 * (u s) ^ 2 - u s * (Real.sqrt (s : ℝ))⁻¹ =
            (2 * (sqrtSum s) ^ 2 - (s : ℝ) * sqrtSum s) / (s : ℝ) ^ 3 := by
        dsimp only [u]
        field_simp
        rw [Real.sq_sqrt hs_pos.le]
      rw [hident]
      exact div_le_div_of_nonneg_right (blockWeight_sandwich s).1 hs3_pos.le
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
      have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
      have hs3_pos : 0 < (s : ℝ) ^ 3 := pow_pos hs_pos 3
      have hident :
          2 * (u s) ^ 2 + (2 : ℝ) / (s : ℝ) =
            (2 * (sqrtSum s) ^ 2 + 2 * (s : ℝ) ^ 2) / (s : ℝ) ^ 3 := by
        dsimp only [u]
        field_simp
        rw [Real.sq_sqrt hs_pos.le]
        ring
      rw [hident]
      exact div_le_div_of_nonneg_right (blockWeight_sandwich s).2 hs3_pos.le
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega)))
  · have hmul := hdiv_s3.const_mul (9 / 8 : ℝ)
    rw [show (9 / 8 : ℝ) * (8 / 9 : ℝ) = 1 by norm_num] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Pi.div_apply]
    field_simp

/-- As the block parameter $s \to \infty$, the efficiency ratio
$\kappa(s) = s^3 / \sum_{i=1}^s (2i - 1) r_i$ converges to $9 / 8$. -/
theorem tendsto_kappa : Filter.Tendsto kappa Filter.atTop (nhds (9 / 8 : ℝ)) := by
  have h1 : Tendsto (fun s : ℕ ↦ (blockWeight s : ℝ) / ((8 / 9 : ℝ) * (s : ℝ) ^ 3))
      atTop (nhds 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_blockWeight
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega)))
  have hinv := (h1.inv₀ one_ne_zero).const_mul (9 / 8 : ℝ)
  rw [inv_one, mul_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbw_ne : (blockWeight s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockWeight_pos hs).ne'
  rw [kappa_def]
  field_simp

/-- Sharp asymptotic lower bound for the Landau--Okhotin function:
$\log^3 \tilde{g}(n) \succcurlyeq \frac{1}{4} n \log^2 n$ as $n \to \infty$. -/
theorem asymptoticallyGE_log_pow_three_landauOkhotin :
    AsymptoticallyGE Filter.atTop
      (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3)
      (fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  simp_rw [mul_assoc (1 / 4 : ℝ)]
  refine AsymptoticallyGE.of_forall_pos_lt (by norm_num : (0 : ℝ) < 1 / 4)
    (Eventually.of_forall fun n ↦ by positivity) fun c' _ hc'lt ↦ ?_
  have hlim : Tendsto (fun s : ℕ ↦ (2 / 9 : ℝ) * kappa s) atTop (nhds (1 / 4 : ℝ)) := by
    convert tendsto_kappa.const_mul (2 / 9 : ℝ) using 1
    norm_num
  obtain ⟨s, hs_gt, hs1⟩ :=
    ((hlim.eventually (Ioi_mem_nhds hc'lt)).and (eventually_ge_atTop 1)).exists
  have hge_s := asymptoticallyGE_log_pow_three_landauOkhotin_kappa hs1
  simp_rw [mul_assoc ((2 / 9 : ℝ) * kappa s)] at hge_s
  have hc₂ : 0 ≤ (2 / 9 : ℝ) * kappa s := mul_nonneg (by norm_num) (kappa_pos hs1).le
  exact hge_s.of_const_lt hc₂ hs_gt (Eventually.of_forall fun n ↦ by positivity)

end Papers.arxiv_2209_07362

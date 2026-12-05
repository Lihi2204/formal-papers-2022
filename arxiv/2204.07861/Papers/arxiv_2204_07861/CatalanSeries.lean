module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2204_07861.Amplitudes

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecificLimits.CentralBinomial

/-!
# Squared Catalan Series via Wallis's Product and Absorption Time-Series Splitting

This module evaluates the infinite series of squared normalized Catalan numbers
`∑_{k=0}^∞ (C_k / 4^k)^2 = 16 / π - 4` via an exact algebraic telescoping identity for its finite
partial sums combined with Wallis's infinite product for `π / 2`, and provides sparse `ℕ`-series
reindexing and time-domain splitting equivalences for absorption probabilities `bypassProb`.

## Main declarations

* `Papers.arxiv_2204_07861.sum_range_catalan_div_four_pow_sq`: exact closed-form partial sum
  `∑ k ∈ Finset.range N, (C_k / 4^k)^2 = (16 * N + 4) * (centralBinom N / 4^N)^2 - 4`.
* `Papers.arxiv_2204_07861.tendsto_sum_range_catalan_div_four_pow_sq`: convergence of the
  partial sums `∑ k ∈ Finset.range N, (C_k / 4^k)^2` to `16 / π - 4`.
* `Papers.arxiv_2204_07861.hasSum_catalan_div_four_pow_sq`,
  `Papers.arxiv_2204_07861.summable_catalan_div_four_pow_sq`,
  `Papers.arxiv_2204_07861.tsum_catalan_div_four_pow_sq`,
  `Papers.arxiv_2204_07861.hasSum_one_eighth_mul_catalan_div_four_pow_sq`: infinite-series
  evaluation, summability, `tsum` formula, and `1 / 8`-scaled corollary `2 / π - 1 / 2`.
* `Papers.arxiv_2204_07861.hasSum_of_eq_zero_off_one_and_four_mul_add_three`,
  `Papers.arxiv_2204_07861.hasSum_two_div_pi_of_catalan_support`: reindexing of `ℕ`-series
  supported on `n = 1` and `n = 4 * k + 3` (`t = 2` and `t = 4 * k + 4` under `t = n + 1`).
* `Papers.arxiv_2204_07861.hasSum_bypassProb_nat_iff`,
  `Papers.arxiv_2204_07861.hasSum_bypassProb_int_iff`,
  `Papers.arxiv_2204_07861.summable_bypassProb_int_iff`,
  `Papers.arxiv_2204_07861.tsum_bypassProb_int_eq`,
  `Papers.arxiv_2204_07861.tsum_bypassProb_nat_eq`: equivalences between `ℤ`, `ℕ`, and positive
  integer time summation of `bypassProb x t x₀`.
* `Papers.arxiv_2204_07861.hasSum_bypassProb_zero_shift_three_iff`,
  `Papers.arxiv_2204_07861.hasSum_bypassProb_zero_shift_four_iff`,
  `Papers.arxiv_2204_07861.hasSum_bypassProb_neg_one_shift_two_iff`,
  `Papers.arxiv_2204_07861.hasSum_bypassProb_three_shift_three_iff`: finite-prefix tail-shift
  identities for `bypassProb` at `x₀ ∈ {0, -1, 3}`.

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`), L157 & L362 (,
  citing Ambainis et al. (2001) for `∑_{t=1}^∞ P(0, t bypass 0) = 2 / π`) and L178 & L292
  (, `ℤ`-indexed and shifted-tail series reductions).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_07861

/-! ### Telescoping partial sums of squared normalized Catalan numbers -/

private noncomputable def catalanSqPotential (n : ℕ) : ℝ :=
  (16 * (n : ℝ) + 4) * ((n.centralBinom : ℝ) / 4 ^ n) ^ 2

private theorem centralBinom_succ_div_four_pow (k : ℕ) :
    (((k + 1).centralBinom : ℝ) / 4 ^ (k + 1)) =
      ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) * ((k.centralBinom : ℝ) / 4 ^ k) := by
  have hrec : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hk]
  linarith

private theorem catalan_div_four_pow_eq (k : ℕ) :
    (catalan k : ℝ) / 4 ^ k = ((k.centralBinom : ℝ) / 4 ^ k) / ((k : ℝ) + 1) := by
  have hcat : ((k : ℝ) + 1) * (catalan k : ℝ) = (k.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk]
  linarith

private theorem catalanSqPotential_zero : catalanSqPotential 0 = 4 := by
  simp [catalanSqPotential]

private theorem catalanSqPotential_succ_sub (k : ℕ) :
    catalanSqPotential (k + 1) - catalanSqPotential k = ((catalan k : ℝ) / 4 ^ k) ^ 2 := by
  unfold catalanSqPotential
  rw [centralBinom_succ_div_four_pow, catalan_div_four_pow_eq]
  push_cast
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk]
  ring

/-- Closed-form telescoping identity for the finite partial sums of squared normalized Catalan
numbers: `∑_{k < N} (C_k / 4^k)^2 = (16 * N + 4) * (binom(2N, N) / 4^N)^2 - 4`. -/
theorem sum_range_catalan_div_four_pow_sq (N : ℕ) :
    ∑ k ∈ Finset.range N, ((catalan k : ℝ) / 4 ^ k) ^ 2 =
      (16 * (N : ℝ) + 4) * ((N.centralBinom : ℝ) / 4 ^ N) ^ 2 - 4 := by
  have hsum :
      ∑ k ∈ Finset.range N, ((catalan k : ℝ) / 4 ^ k) ^ 2 =
        ∑ k ∈ Finset.range N, (catalanSqPotential (k + 1) - catalanSqPotential k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (catalanSqPotential_succ_sub k).symm
  rw [hsum, Finset.sum_range_sub, catalanSqPotential_zero]
  rfl

/-! ### Wallis-product limit and infinite-series evaluation -/

private theorem two_mul_add_one_mul_centralBinom_div_four_pow_sq (n : ℕ) :
    (2 * (n : ℝ) + 1) * ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 = (Real.Wallis.W n)⁻¹ := by
  rw [Nat.wallis_W_eq_four_pow_div_centralBinom_sq, inv_div]
  have h4 : (4 : ℝ) ^ (2 * n) = ((4 : ℝ) ^ n) ^ 2 := by
    rw [pow_mul']
  rw [h4]
  field_simp

private theorem tendsto_two_mul_add_one_mul_centralBinom_div_four_pow_sq :
    Filter.Tendsto
      (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * ((n.centralBinom : ℝ) / 4 ^ n) ^ 2)
      Filter.atTop (nhds (2 / Real.pi)) := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (Real.Wallis.W n)⁻¹)
      Filter.atTop (nhds (2 / Real.pi)) := by
    simpa only [inv_div] using Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ hpi
  exact hinv.congr' (Filter.Eventually.of_forall fun n ↦
    (two_mul_add_one_mul_centralBinom_div_four_pow_sq n).symm)

private theorem tendsto_centralBinom_div_four_pow_sq :
    Filter.Tendsto (fun n : ℕ ↦ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2)
      Filter.atTop (nhds 0) := by
  simpa using TauCeti.tendsto_centralBinom_div_four_pow.pow 2

/-- The partial sums `∑_{k < N} (C_k / 4^k)^2` converge to `16 / π - 4` as `N → ∞`. -/
theorem tendsto_sum_range_catalan_div_four_pow_sq :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((catalan k : ℝ) / 4 ^ k) ^ 2)
      Filter.atTop (nhds (16 / Real.pi - 4)) := by
  have hrewrite :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((catalan k : ℝ) / 4 ^ k) ^ 2) =
        fun N : ℕ ↦
          8 * ((2 * (N : ℝ) + 1) * ((N.centralBinom : ℝ) / 4 ^ N) ^ 2) -
            4 * ((N.centralBinom : ℝ) / 4 ^ N) ^ 2 - 4 := by
    ext N
    rw [sum_range_catalan_div_four_pow_sq]
    ring
  rw [hrewrite]
  have h1 := tendsto_two_mul_add_one_mul_centralBinom_div_four_pow_sq.const_mul 8
  have h2 := tendsto_centralBinom_div_four_pow_sq.const_mul 4
  have hlim : 8 * (2 / Real.pi) - 4 * (0 : ℝ) - 4 = 16 / Real.pi - 4 := by ring
  rw [← hlim]
  exact (h1.sub h2).sub_const 4

/-- Exact infinite-series evaluation `∑_{k=0}^∞ (C_k / 4^k)^2 = 16 / π - 4`. -/
theorem hasSum_catalan_div_four_pow_sq :
    HasSum (fun k : ℕ ↦ ((catalan k : ℝ) / 4 ^ k) ^ 2) (16 / Real.pi - 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sq_nonneg _)]
  exact tendsto_sum_range_catalan_div_four_pow_sq

/-- Summability of the squared normalized Catalan series `∑_{k=0}^∞ (C_k / 4^k)^2`. -/
theorem summable_catalan_div_four_pow_sq :
    Summable (fun k : ℕ ↦ ((catalan k : ℝ) / 4 ^ k) ^ 2) := by
  refine summable_of_sum_range_le (c := 12) (fun k ↦ sq_nonneg _) fun N ↦ ?_
  rw [sum_range_catalan_div_four_pow_sq]
  have hcb := TauCeti.centralBinom_div_four_pow_sq_le N
  have hpos : (0 : ℝ) ≤ 16 * (N : ℝ) + 4 := by positivity
  have hmul : (16 * (N : ℝ) + 4) * ((N.centralBinom : ℝ) / 4 ^ N) ^ 2 ≤
      (16 * (N : ℝ) + 4) * (1 / ((N : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hcb hpos
  have hfrac : (16 * (N : ℝ) + 4) * (1 / ((N : ℝ) + 1)) - 4 ≤ 12 := by
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hN]
    linarith
  linarith

/-- Infinite sum `∑' k : ℕ, (C_k / 4^k)^2 = 16 / π - 4`. -/
theorem tsum_catalan_div_four_pow_sq :
    (∑' k : ℕ, ((catalan k : ℝ) / 4 ^ k) ^ 2) = 16 / Real.pi - 4 := by
  have h := hasSum_catalan_div_four_pow_sq
  have hs := summable_catalan_div_four_pow_sq
  exact hs.hasSum.unique h

/-- Scaled Catalan square-series evaluation `∑_{k=0}^∞ (1 / 8) * (C_k / 4^k)^2 = 2 / π - 1 / 2`. -/
theorem hasSum_one_eighth_mul_catalan_div_four_pow_sq :
    HasSum (fun k : ℕ ↦ (1 / 8 : ℝ) * ((catalan k : ℝ) / 4 ^ k) ^ 2) (2 / Real.pi - 1 / 2) := by
  have h := hasSum_catalan_div_four_pow_sq.mul_left (1 / 8 : ℝ)
  have hval : (1 / 8 : ℝ) * (16 / Real.pi - 4) = 2 / Real.pi - 1 / 2 := by ring
  rwa [hval] at h

/-! ### Sparse `ℕ`-series reindexing on `n = 1` and `n = 4 * k + 3` -/

/-- A sequence `g : ℕ → ℝ` vanishing outside `n = 1` and the progression `n = 4 * k + 3` (`k ∈ ℕ`)
has infinite sum `g 1 + S` whenever `k ↦ g (4 * k + 3)` has sum `S`. -/
theorem hasSum_of_eq_zero_off_one_and_four_mul_add_three {g a : ℕ → ℝ} {S : ℝ}
    (ha : HasSum a S)
    (hg_mod : ∀ k : ℕ, g (4 * k + 3) = a k)
    (hg_zero : ∀ n : ℕ, n ≠ 1 → (∀ k : ℕ, n ≠ 4 * k + 3) → g n = 0) :
    HasSum g (g 1 + S) := by
  let g₁ : ℕ → ℝ := fun n ↦ if n = 1 then g 1 else 0
  let g₀ : ℕ → ℝ := fun n ↦ if n = 1 then 0 else g n
  have hg₁ : HasSum g₁ (g 1) := hasSum_ite_eq 1 (g 1)
  have hinj : Function.Injective (fun k : ℕ ↦ 4 * k + 3) := by
    intro k₁ k₂ h
    dsimp only at h
    omega
  have hg₀_off : ∀ n ∉ Set.range (fun k : ℕ ↦ 4 * k + 3), g₀ n = 0 := by
    intro n hn
    by_cases h1 : n = 1
    · simp [g₀, h1]
    · simp only [g₀, h1, ↓reduceIte]
      refine hg_zero n h1 fun k hk ↦ hn ⟨k, hk.symm⟩
  have hg₀_comp : (g₀ ∘ fun k : ℕ ↦ 4 * k + 3) = a := by
    ext k
    have hne : 4 * k + 3 ≠ 1 := by omega
    simp [g₀, hne, hg_mod k]
  have hg₀ : HasSum g₀ S := by
    rw [← hinj.hasSum_iff hg₀_off, hg₀_comp]
    exact ha
  refine (hg₁.add hg₀).congr_fun fun n ↦ ?_
  by_cases h1 : n = 1 <;> simp [g₁, g₀, h1]

/-- Any sequence `g : ℕ → ℝ` with `g 1 = 1 / 2`, `g (4 * k + 3) = (1 / 8) * (C_k / 4^k)^2`, and
`g n = 0` elsewhere has infinite sum `2 / π`. -/
theorem hasSum_two_div_pi_of_catalan_support {g : ℕ → ℝ}
    (hg_one : g 1 = 1 / 2)
    (hg_mod : ∀ k : ℕ, g (4 * k + 3) = (1 / 8 : ℝ) * ((catalan k : ℝ) / 4 ^ k) ^ 2)
    (hg_zero : ∀ n : ℕ, n ≠ 1 → (∀ k : ℕ, n ≠ 4 * k + 3) → g n = 0) :
    HasSum g (2 / Real.pi) := by
  have h := hasSum_of_eq_zero_off_one_and_four_mul_add_three
    hasSum_one_eighth_mul_catalan_div_four_pow_sq hg_mod hg_zero
  rw [hg_one] at h
  have hval : (1 / 2 : ℝ) + (2 / Real.pi - 1 / 2) = 2 / Real.pi := by ring
  rwa [hval] at h

/-! ### Time-domain equivalences and finite-prefix shifts for `bypassProb` -/

/-- Summing `bypassProb x n x₀` over `n : ℕ` agrees with summing `bypassProb x (n + 1) x₀` because
`bypassProb x 0 x₀ = 0`. -/
theorem hasSum_bypassProb_nat_iff (x x₀ : ℤ) (S : ℝ) :
    HasSum (fun n : ℕ ↦ bypassProb x (n : ℤ) x₀) S ↔
      HasSum (fun n : ℕ ↦ bypassProb x ((n : ℤ) + 1) x₀) S := by
  have h := hasSum_nat_add_iff' (f := fun n : ℕ ↦ bypassProb x (n : ℤ) x₀) (g := S) 1
  simp only [Nat.cast_add, Nat.cast_one, Finset.sum_range_one, Nat.cast_zero,
    bypassProb_of_nonpos (le_refl (0 : ℤ)), sub_zero] at h
  exact h.symm

/-- Summing `bypassProb x t x₀` over all `t : ℤ` agrees with summing over positive integer times
`t = n + 1` (`n : ℕ`) because `bypassProb x t x₀ = 0` for all `t ≤ 0`. -/
theorem hasSum_bypassProb_int_iff (x x₀ : ℤ) (S : ℝ) :
    HasSum (fun t : ℤ ↦ bypassProb x t x₀) S ↔
      HasSum (fun n : ℕ ↦ bypassProb x ((n : ℤ) + 1) x₀) S := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) + 1) := by
    intro m n h
    dsimp only at h
    omega
  have hoff : ∀ t : ℤ, t ∉ Set.range (fun n : ℕ ↦ (n : ℤ) + 1) → bypassProb x t x₀ = 0 := by
    intro t ht
    apply bypassProb_of_nonpos
    by_contra hpos
    push Not at hpos
    exact ht ⟨(t - 1).toNat, by dsimp only; omega⟩
  exact (hinj.hasSum_iff hoff).symm

/-- Summability of `bypassProb x t x₀` over `t : ℤ` is equivalent to summability over positive
integer times `t = n + 1` (`n : ℕ`). -/
theorem summable_bypassProb_int_iff (x x₀ : ℤ) :
    Summable (fun t : ℤ ↦ bypassProb x t x₀) ↔
      Summable (fun n : ℕ ↦ bypassProb x ((n : ℤ) + 1) x₀) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, (hasSum_bypassProb_int_iff x x₀ S).mp hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, (hasSum_bypassProb_int_iff x x₀ S).mpr hS⟩

/-- Equality of `ℤ`-indexed and positive-time `tsum` for `bypassProb x t x₀`. -/
theorem tsum_bypassProb_int_eq (x x₀ : ℤ) :
    (∑' t : ℤ, bypassProb x t x₀) = ∑' n : ℕ, bypassProb x ((n : ℤ) + 1) x₀ := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) + 1) := by
    intro m n h
    dsimp only at h
    omega
  refine (hinj.tsum_eq ?_).symm
  intro t ht
  rw [Function.mem_support] at ht
  have hpos : 0 < t := by
    by_contra hle
    push Not at hle
    exact ht (bypassProb_of_nonpos hle)
  exact ⟨(t - 1).toNat, by dsimp only; omega⟩

/-- Equality of `ℕ`-indexed and positive-time `tsum` for `bypassProb x t x₀`. -/
theorem tsum_bypassProb_nat_eq (x x₀ : ℤ) :
    (∑' n : ℕ, bypassProb x (n : ℤ) x₀) = ∑' n : ℕ, bypassProb x ((n : ℤ) + 1) x₀ := by
  have hinj : Function.Injective (fun n : ℕ ↦ n + 1) := Nat.succ_injective
  have h := hinj.tsum_eq (f := fun n : ℕ ↦ bypassProb x (n : ℤ) x₀) (by
    intro n hn
    rw [Function.mem_support] at hn
    rcases n with _ | m
    · exfalso
      exact hn (by simp)
    · exact ⟨m, rfl⟩)
  simpa only [Nat.cast_add, Nat.cast_one] using h.symm

/-- Tail-shift identity for `bypassProb 0 t 0` removing `t = 1, 2, 3`, subtracting
`P(0, 2 bypass 0) = 1 / 2`. -/
theorem hasSum_bypassProb_zero_shift_three_iff (S : ℝ) :
    HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 4) 0) (S - 1 / 2) ↔
      HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) S := by
  have h := hasSum_nat_add_iff' (f := fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) (g := S) 3
  have hpref : ∑ i ∈ Finset.range 3, bypassProb 0 ((i : ℤ) + 1) 0 = 1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [bypassProb_zero_one, bypassProb_zero_two, bypassProb_zero_three]
  have hfun : (fun n : ℕ ↦ bypassProb 0 (↑(n + 3) + 1) 0) =
      fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 4) 0 := by
    ext n
    push_cast
    ring_nf
  rwa [hfun, hpref] at h

/-- Tail-shift identity for `bypassProb 0 t 0` removing `t = 1, 2, 3, 4`, subtracting
`P(0, 2 bypass 0) + P(0, 4 bypass 0) = 1 / 2 + 1 / 8`. -/
theorem hasSum_bypassProb_zero_shift_four_iff (S : ℝ) :
    HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 5) 0) (S - 1 / 2 - 1 / 8) ↔
      HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) S := by
  have h := hasSum_nat_add_iff' (f := fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) (g := S) 4
  have hpref : ∑ i ∈ Finset.range 4, bypassProb 0 ((i : ℤ) + 1) 0 = 1 / 2 + 1 / 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [bypassProb_zero_one, bypassProb_zero_two, bypassProb_zero_three, bypassProb_zero_four]
  have hfun : (fun n : ℕ ↦ bypassProb 0 (↑(n + 4) + 1) 0) =
      fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 5) 0 := by
    ext n
    push_cast
    ring_nf
  have hval : S - (1 / 2 + 1 / 8) = S - 1 / 2 - 1 / 8 := by ring
  rwa [hfun, hpref, hval] at h

/-- Tail-shift identity for `bypassProb (-1) t (-1)` removing the vanishing initial terms
`t = 1, 2`. -/
theorem hasSum_bypassProb_neg_one_shift_two_iff (S : ℝ) :
    HasSum (fun n : ℕ ↦ bypassProb (-1) ((n : ℤ) + 3) (-1)) S ↔
      HasSum (fun n : ℕ ↦ bypassProb (-1) ((n : ℤ) + 1) (-1)) S := by
  have h := hasSum_nat_add_iff' (f := fun n : ℕ ↦ bypassProb (-1) ((n : ℤ) + 1) (-1)) (g := S) 2
  have hpref : ∑ i ∈ Finset.range 2, bypassProb (-1) ((i : ℤ) + 1) (-1) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [bypassProb_neg_one_one, bypassProb_neg_one_two]
  have hfun : (fun n : ℕ ↦ bypassProb (-1) (↑(n + 2) + 1) (-1)) =
      fun n : ℕ ↦ bypassProb (-1) ((n : ℤ) + 3) (-1) := by
    ext n
    push_cast
    ring_nf
  rwa [hfun, hpref, sub_zero] at h

/-- Tail-shift identity for `bypassProb 3 t 3` removing `t = 1, 2, 3`, subtracting
`P(3, 3 bypass 3) = 1 / 4`. -/
theorem hasSum_bypassProb_three_shift_three_iff (S : ℝ) :
    HasSum (fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 4) 3) (S - 1 / 4) ↔
      HasSum (fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 1) 3) S := by
  have h := hasSum_nat_add_iff' (f := fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 1) 3) (g := S) 3
  have hpref : ∑ i ∈ Finset.range 3, bypassProb 3 ((i : ℤ) + 1) 3 = 1 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [bypassProb_three_one, bypassProb_three_two, bypassProb_three_three]
  have hfun : (fun n : ℕ ↦ bypassProb 3 (↑(n + 3) + 1) 3) =
      fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 4) 3 := by
    ext n
    push_cast
    ring_nf
  rwa [hfun, hpref] at h

end Papers.arxiv_2204_07861

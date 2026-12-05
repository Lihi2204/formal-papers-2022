module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.CompensatedDeterministic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensated Summation: Backward Perturbations and Second-Order Bounds

This module formalizes under standard Lean axioms the backward-error representation,
deterministic second-order partial-sum and $\ell_1$ bounds, Kahan's compensated-pair $2u + O(u^2)$
bound, and the $3u$ sharpness witness for compensated sequential summation.

## Main declarations

- `Papers.arxiv_2203_15928.compBasis`, `compRho`, `compBackwardRho`,
  `compComputedSum_eq_backwardSum`, `abs_compRho_le`, `exists_isBigO_abs_compRho_le`:
  input-independent homogeneous backward perturbations $\rho_k$ and bounds.
- `Papers.arxiv_2203_15928.abs_compSecondOrderApprox_le_partialSums`,
  `abs_compSecondOrderApprox_le_sum_abs`, `exists_isBigO_abs_compForwardError_le_partialSums`,
  `exists_isBigO_abs_compForwardError_le_sum_abs`: partial-sum and $\ell_1$ deterministic bounds.
- `Papers.arxiv_2203_15928.compKahanPairSum`, `compKahanRho`,
  `compKahanPairSum_eq_backwardSum`, `exists_isBigO_abs_compKahanRho_le`,
  `exists_compRho_eq_one_add_cube_sub_one`: Kahan's $2u + O(u^2)$ compensated-pair bound and
  sharpness of the $3u$ first-order backward-error coefficient for $\widehat{s}_n$.

## Source correspondence

- `Compensated.tex`:
  - Second-order backward error : `compRho`,
    `compComputedSum_eq_backwardSum`, `abs_compRho_le`, `exists_isBigO_abs_compRho_le`.
  - Remark on $3u$ vs. $2u$: `compKahanPairSum`, `compKahanRho`,
    `compKahanPairSum_eq_backwardSum`, `exists_isBigO_abs_compKahanRho_le`,
    `exists_compRho_eq_one_add_cube_sub_one`.
- `experiments_new.tex` (lines 107–110, ,
  , deterministic compensated summation bounds):
  `abs_compSecondOrderApprox_le_partialSums`, `abs_compSecondOrderApprox_le_sum_abs`,
  `exists_isBigO_abs_compForwardError_le_partialSums`,
  `exists_isBigO_abs_compForwardError_le_sum_abs`.

## Formalization Notes

None in the sections formalized in this module.
-/

public section

open Filter Topology

namespace Papers.arxiv_2203_15928

private theorem abs_mul_le_mul {a b X Y : ℝ} (hX : 0 ≤ X) (ha : |a| ≤ X) (hb : |b| ≤ Y) :
    |a * b| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hX

/-- Standard basis vector $e_k \in \mathbb{R}^n$ (`1` at `k`, `0` elsewhere). -/
def compBasis {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  fun i ↦ if i = k then 1 else 0

private theorem sum_abs_compBasis {n : ℕ} (k : Fin n) : ∑ j : Fin n, |compBasis k j| = 1 := by
  have hset : ∑ j : Fin n, |compBasis k j| = ∑ j : Fin n, if j = k then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by unfold compBasis; split_ifs <;> simp
  rw [hset]; simp

private theorem compPrefixSum_compBasis {n : ℕ} (k i : Fin n) :
    compPrefixSum (compBasis k) i = if k ≤ i then 1 else 0 := by
  rw [compPrefixSum_def]; unfold compBasis
  by_cases hki : k ≤ i
  · simp only [hki, ↓reduceIte]
    have hmem : k ∈ ({j : Fin n | j ≤ i} : Finset (Fin n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hk ↦ absurd hmem hk)]; simp
  · simp only [hki, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≤ i := (Finset.mem_filter.mp hj).2
    have hjk : j ≠ k := fun h ↦ hki (h ▸ hji)
    simp [hjk]

private theorem compLinear_basis_sum {n : ℕ} (L : (Fin n → ℝ) → ℝ) (h0 : L 0 = 0)
    (hadd : ∀ x y, L (fun i ↦ x i + y i) = L x + L y)
    (hsmul : ∀ c x, L (fun i ↦ c * x i) = c * L x) (x : Fin n → ℝ) :
    L x = ∑ k : Fin n, L (compBasis k) * x k := by
  have hsum : ∀ s : Finset (Fin n),
      L (fun i ↦ ∑ k ∈ s, x k * compBasis k i) = ∑ k ∈ s, L (compBasis k) * x k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hzero : (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
        simpa [hzero] using h0
    | @insert a t ha ih =>
        have hfn : (fun i ↦ ∑ k ∈ insert a t, x k * compBasis k i) =
            fun i ↦ x a * compBasis a i + ∑ k ∈ t, x k * compBasis k i := by
          ext i; exact Finset.sum_insert ha
        rw [hfn, hadd, hsmul, ih, Finset.sum_insert ha]; ring
  have hx : x = fun i ↦ ∑ k ∈ Finset.univ, x k * compBasis k i := by
    ext i; unfold compBasis; simp
  conv_lhs => rw [hx]
  exact hsum Finset.univ

/-- Universal input-independent backward perturbation $\rho_k$ of compensated summation, defined as
the forward error on the $k$-th standard basis vector. -/
def compRho {n : ℕ} (r : CompRoundoff n) (k : Fin n) : ℝ :=
  compForwardError (compBasis k) r

/-- Alias `compBackwardRho` for `compRho` matching backward-error terminology. -/
abbrev compBackwardRho {n : ℕ} (r : CompRoundoff n) : Fin n → ℝ := compRho r

theorem compRho_def {n : ℕ} (r : CompRoundoff n) (k : Fin n) :
    compRho r k = compForwardError (compBasis k) r := by rfl

@[simp, grind =] theorem compRho_zero_roundoff {n : ℕ} (k : Fin n) :
    compRho (0 : CompRoundoff n) k = 0 := by
  simp [compRho_def]

/-- Exact homogeneous backward-error representation
$\widehat{s}_n = \sum_{k=1}^n (1 + \rho_k) x_k$ for all inputs `x` and roundoff schedules `r`. -/
theorem compComputedSum_eq_backwardSum {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) :
    compComputedSum x r = ∑ k : Fin n, (1 + compRho r k) * x k := by
  by_cases hn : 1 ≤ n
  · have hlin := compLinear_basis_sum (fun y ↦ compComputedSum y r)
      (by simp [compComputedSum_of_one_le _ r hn, compSHat_zero_input])
      (fun y z ↦ by simp [compComputedSum_of_one_le _ r hn, compSHat_add])
      (fun c y ↦ by simp [compComputedSum_of_one_le _ r hn, compSHat_smul]) x
    rw [hlin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbasis_sum : ∑ i : Fin n, compBasis k i = 1 := by unfold compBasis; simp
    rw [compRho_def, compForwardError_def, hbasis_sum]; ring
  · have hn0 : n = 0 := by omega
    subst hn0; simp [compComputedSum_zero_n]

private theorem abs_secondOrderApprox_compBasis_le {n : ℕ} (hn : 2 ≤ n) {r : CompRoundoff n}
    {u : ℝ} (hu0 : 0 ≤ u) (hr : r.BoundedBy u) (k : Fin n) :
    |compSecondOrderApprox (compBasis k) r| ≤
      3 * u + (4 * ((n - 1 - k.val : ℕ) : ℝ) + 6) * u ^ 2 := by
  have hrb := (CompRoundoff.boundedBy_iff r u).mp hr
  rw [compSecondOrderApprox_of_one_le (compBasis k) r (by omega)]
  set last : Fin n := ⟨n - 1, by omega⟩
  have hk_last : k ≤ last := by rw [Fin.le_iff_val_le_val]; simp [last]; omega
  have ht1 : |compPrefixSum (compBasis k) last * r.sigma last| ≤ u := by
    rw [compPrefixSum_compBasis]
    simp only [hk_last, ↓reduceIte, one_mul]
    exact (hrb last).2.1
  have hmu_sum : |∑ j : Fin n with 1 ≤ j.val, compBasis k j * compMu r j| ≤ 2 * u := by
    by_cases hk1 : 1 ≤ k.val
    · have hmem : k ∈ ({j : Fin n | 1 ≤ j.val} : Finset (Fin n)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1⟩
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by unfold compBasis; simp [hjk]) (fun hk' ↦ absurd hmem hk')]
      unfold compBasis; simp [abs_compMu_le hu0 hr k]
    · have hzero : (∑ j : Fin n with 1 ≤ j.val, compBasis k j * compMu r j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
          have hjk : j ≠ k := by intro h; subst h; exact hk1 hj1
          unfold compBasis; simp [hjk]
      rw [hzero, abs_zero]; linarith
  have ht2 : |(1 + r.sigma last) * ∑ j : Fin n with 1 ≤ j.val, compBasis k j * compMu r j| ≤
      2 * u + 2 * u ^ 2 := by
    have h1σ : |1 + r.sigma last| ≤ 1 + u := by
      have t := abs_add_le 1 (r.sigma last); rw [abs_one] at t; linarith [(hrb last).2.1]
    have hp := abs_mul_le_mul (by linarith) h1σ hmu_sum
    linarith [show (1 + u) * (2 * u) = 2 * u + 2 * u ^ 2 by ring]
  set T : Finset (Fin n) := {j : Fin n | 1 ≤ j.val ∧ j.val + 1 < n ∧ k ≤ j}
  have hTcard : T.card ≤ n - 1 - k.val := by
    have hsub : T.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico k.val (n - 1) := by
      intro m hm
      rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj2, hkj⟩
      rw [Fin.le_iff_val_le_val] at hkj
      exact Finset.mem_Ico.mpr ⟨hkj, show j.val < n - 1 by omega⟩
    have hc := Finset.card_le_card hsub
    simpa [Nat.card_Ico] using hc
  have ht3 : |∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
      compPrefixSum (compBasis k) j * r.sigma j * (compMuSucc r j + r.beta j + r.delta j)| ≤
      4 * ((n - 1 - k.val : ℕ) : ℝ) * u ^ 2 := by
    have hfilt : (∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
        compPrefixSum (compBasis k) j * r.sigma j * (compMuSucc r j + r.beta j + r.delta j)) =
        ∑ j ∈ T, r.sigma j * (compMuSucc r j + r.beta j + r.delta j) := by
      rw [← Finset.sum_subset (s₁ := T)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hkj := (Finset.mem_filter.mp hj).2.2.2
        rw [compPrefixSum_compBasis]; simp only [hkj, ↓reduceIte, one_mul]
      · intro j hj hjT
        have hnkj : ¬ k ≤ j := fun hkj ↦ hjT (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1,
            (Finset.mem_filter.mp hj).2.2, hkj⟩)
        rw [compPrefixSum_compBasis]; simp only [hnkj, ↓reduceIte, zero_mul]
    rw [hfilt]
    have hb := abs_sum_le_card_mul T _ (show (0 : ℝ) ≤ 4 * u ^ 2 by positivity)
      (n - 1 - k.val) hTcard fun j _ ↦ by
        have h3 : |compMuSucc r j + r.beta j + r.delta j| ≤ 4 * u := by
          linarith [abs_add_le (compMuSucc r j + r.beta j) (r.delta j),
            abs_add_le (compMuSucc r j) (r.beta j), abs_compMuSucc_le hu0 hr j,
            (hrb j).2.2.2, (hrb j).2.2.1]
        have hp := abs_mul_le_mul hu0 (hrb j).2.1 h3
        linarith [show u * (4 * u) = 4 * u ^ 2 by ring]
    linarith [show ((n - 1 - k.val : ℕ) : ℝ) * (4 * u ^ 2) =
      4 * ((n - 1 - k.val : ℕ) : ℝ) * u ^ 2 by ring]
  have ht4 : |∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
      compBasis k j * r.delta j * (compMuSucc r j + r.beta j + compEffEta r j)| ≤ 4 * u ^ 2 := by
    by_cases hkl : 1 ≤ k.val ∧ k.val + 1 < n
    · have hmem : k ∈ ({j : Fin n | 1 ≤ j.val ∧ j.val + 1 < n} : Finset (Fin n)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkl⟩
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by unfold compBasis; simp [hjk]) (fun hk' ↦ absurd hmem hk')]
      unfold compBasis; simp only [↓reduceIte, one_mul]
      have h3 : |compMuSucc r k + r.beta k + compEffEta r k| ≤ 4 * u := by
        linarith [abs_add_le (compMuSucc r k + r.beta k) (compEffEta r k),
          abs_add_le (compMuSucc r k) (r.beta k), abs_compMuSucc_le hu0 hr k,
          (hrb k).2.2.2, abs_compEffEta_le hu0 hr k]
      have hp := abs_mul_le_mul hu0 (hrb k).2.2.1 h3
      linarith [show u * (4 * u) = 4 * u ^ 2 by ring]
    · have hzero : (∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
          compBasis k j * r.delta j * (compMuSucc r j + r.beta j + compEffEta r j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjl := (Finset.mem_filter.mp hj).2
          have hjk : j ≠ k := by intro h; subst h; exact hkl hjl
          unfold compBasis; simp [hjk]
      rw [hzero, abs_zero]; positivity
  have s1 := abs_sub
    (compPrefixSum (compBasis k) last * r.sigma last +
      (1 + r.sigma last) * ∑ j : Fin n with 1 ≤ j.val, compBasis k j * compMu r j -
      ∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
        compPrefixSum (compBasis k) j * r.sigma j * (compMuSucc r j + r.beta j + r.delta j))
    (∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
      compBasis k j * r.delta j * (compMuSucc r j + r.beta j + compEffEta r j))
  have s2 := abs_sub
    (compPrefixSum (compBasis k) last * r.sigma last +
      (1 + r.sigma last) * ∑ j : Fin n with 1 ≤ j.val, compBasis k j * compMu r j)
    (∑ j : Fin n with 1 ≤ j.val ∧ j.val + 1 < n,
      compPrefixSum (compBasis k) j * r.sigma j * (compMuSucc r j + r.beta j + r.delta j))
  have s3 := abs_add_le (compPrefixSum (compBasis k) last * r.sigma last)
    ((1 + r.sigma last) * ∑ j : Fin n with 1 ≤ j.val, compBasis k j * compMu r j)
  linarith

/-- Explicit all-orders backward perturbation bound on `0 ≤ u ≤ 1`:
`|\rho_k| ≤ 3u + (4(n - k) + 6)u^2 + compCubicRemConst n * u^3`. -/
theorem abs_compRho_le {n : ℕ} (hn : 2 ≤ n) {r : CompRoundoff n} {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hr : r.BoundedBy u) (k : Fin n) :
    |compRho r k| ≤
      3 * u + (4 * ((n - 1 - k.val : ℕ) : ℝ) + 6) * u ^ 2 + compCubicRemConst n * u ^ 3 := by
  have hrem := abs_compForwardError_sub_secondOrderApprox_le hn (compBasis k) hu0 hu1 hr
  rw [sum_abs_compBasis, mul_one] at hrem
  have hsec := abs_secondOrderApprox_compBasis_le hn hu0 hr k
  have htri : |compForwardError (compBasis k) r| ≤
      |compSecondOrderApprox (compBasis k) r| +
        |compForwardError (compBasis k) r - compSecondOrderApprox (compBasis k) r| := by
    simpa using abs_add_le (compSecondOrderApprox (compBasis k) r)
      (compForwardError (compBasis k) r - compSecondOrderApprox (compBasis k) r)
  rw [compRho_def]
  linarith

/-- Asymptotic backward-error bound: for any family `(r u).BoundedBy u` (`2 ≤ n`) and index `k`,
there exists `rem =O[𝓝[≥] 0] (u ^ 3)` such that
`|compRho (r u) k| ≤ 3 * u + (4 * (n - 1 - k.val) + 6) * u^2 + rem u` for all `u ≥ 0`. -/
theorem exists_isBigO_abs_compRho_le {n : ℕ} (hn : 2 ≤ n) (r : ℝ → CompRoundoff n)
    (hr : ∀ u : ℝ, 0 ≤ u → (r u).BoundedBy u) (k : Fin n) :
    ∃ rem : ℝ → ℝ,
      (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3) ∧
      ∀ u : ℝ, 0 ≤ u →
        |compRho (r u) k| ≤ 3 * u + (4 * ((n - 1 - k.val : ℕ) : ℝ) + 6) * u ^ 2 + rem u := by
  refine ⟨fun u ↦ |compForwardError (compBasis k) (r u) -
      compSecondOrderApprox (compBasis k) (r u)|, ?_, fun u hu0 ↦ ?_⟩
  · exact (isBigO_compForwardError_sub_secondOrderApprox hn (compBasis k) r hr).norm_left
  · have hsec := abs_secondOrderApprox_compBasis_le hn hu0 (hr u hu0) k
    have htri : |compForwardError (compBasis k) (r u)| ≤
        |compSecondOrderApprox (compBasis k) (r u)| +
          |compForwardError (compBasis k) (r u) - compSecondOrderApprox (compBasis k) (r u)| := by
      simpa using abs_add_le (compSecondOrderApprox (compBasis k) (r u))
        (compForwardError (compBasis k) (r u) - compSecondOrderApprox (compBasis k) (r u))
    rw [compRho_def]
    linarith

/-! ### Deterministic partial-sum and $\ell_1$ bounds -/

/-- Second-order deterministic bound in terms of partial sums and inputs:
`|compSecondOrderApprox x r| ≤ u * |s_n| + 2u(1 + 3u) * ∑_{k=2}^n |x_k| +
4u^2 * ∑_{k=2}^{n-1} |s_k|`. -/
theorem abs_compSecondOrderApprox_le_partialSums {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    {r : CompRoundoff n} {u : ℝ} (hu0 : 0 ≤ u) (hr : r.BoundedBy u) :
    |compSecondOrderApprox x r| ≤
      u * |∑ j : Fin n, x j| +
        2 * u * (1 + 3 * u) * (∑ k : Fin n with 1 ≤ k.val, |x k|) +
        4 * u ^ 2 * (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, |compPrefixSum x k|) := by
  have hrb := (CompRoundoff.boundedBy_iff r u).mp hr
  rw [compSecondOrderApprox_of_one_le x r (by omega)]
  set last : Fin n := ⟨n - 1, by omega⟩
  have ht1 : |compPrefixSum x last * r.sigma last| ≤ u * |∑ j : Fin n, x j| := by
    rw [compPrefixSum_last x (by omega), abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrb last).2.1 (abs_nonneg _)
  have hmu_sum : |∑ k : Fin n with 1 ≤ k.val, x k * compMu r k| ≤
      2 * u * ∑ k : Fin n with 1 ≤ k.val, |x k| := by
    rw [Finset.mul_sum]
    calc |∑ k : Fin n with 1 ≤ k.val, x k * compMu r k|
        ≤ ∑ k : Fin n with 1 ≤ k.val, |x k * compMu r k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n with 1 ≤ k.val, 2 * u * |x k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_compMu_le hu0 hr k) (abs_nonneg _)
  have ht2 : |(1 + r.sigma last) * ∑ k : Fin n with 1 ≤ k.val, x k * compMu r k| ≤
      (1 + u) * (2 * u * ∑ k : Fin n with 1 ≤ k.val, |x k|) := by
    have h1σ : |1 + r.sigma last| ≤ 1 + u := by
      have t := abs_add_le 1 (r.sigma last); rw [abs_one] at t; linarith [(hrb last).2.1]
    exact abs_mul_le_mul (by linarith) h1σ hmu_sum
  have ht3 : |∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
      compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k)| ≤
      4 * u ^ 2 * ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, |compPrefixSum x k| := by
    rw [Finset.mul_sum]
    calc |∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, _|
        ≤ ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            |compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, 4 * u ^ 2 * |compPrefixSum x k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h3 : |compMuSucc r k + r.beta k + r.delta k| ≤ 4 * u := by
            linarith [abs_add_le (compMuSucc r k + r.beta k) (r.delta k),
              abs_add_le (compMuSucc r k) (r.beta k), abs_compMuSucc_le hu0 hr k,
              (hrb k).2.2.2, (hrb k).2.2.1]
          have hprod : |r.sigma k| * |compMuSucc r k + r.beta k + r.delta k| ≤ 4 * u ^ 2 := by
            have hp := mul_le_mul (hrb k).2.1 h3 (abs_nonneg _) hu0
            linarith [show u * (4 * u) = 4 * u ^ 2 by ring]
          calc |compPrefixSum x k| * |r.sigma k| * |compMuSucc r k + r.beta k + r.delta k|
              = (|r.sigma k| * |compMuSucc r k + r.beta k + r.delta k|) * |compPrefixSum x k| := by
                ring
            _ ≤ 4 * u ^ 2 * |compPrefixSum x k| :=
                mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  have ht4 : |∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
      x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k)| ≤
      4 * u ^ 2 * ∑ k : Fin n with 1 ≤ k.val, |x k| := by
    have hsub : ({k : Fin n | 1 ≤ k.val ∧ k.val + 1 < n} : Finset (Fin n)) ⊆
        ({k : Fin n | 1 ≤ k.val} : Finset (Fin n)) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.1⟩
    calc |∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, _|
        ≤ ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            |x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, 4 * u ^ 2 * |x k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h3 : |compMuSucc r k + r.beta k + compEffEta r k| ≤ 4 * u := by
            linarith [abs_add_le (compMuSucc r k + r.beta k) (compEffEta r k),
              abs_add_le (compMuSucc r k) (r.beta k), abs_compMuSucc_le hu0 hr k,
              (hrb k).2.2.2, abs_compEffEta_le hu0 hr k]
          have hprod : |r.delta k| * |compMuSucc r k + r.beta k + compEffEta r k| ≤ 4 * u ^ 2 := by
            have hp := mul_le_mul (hrb k).2.2.1 h3 (abs_nonneg _) hu0
            linarith [show u * (4 * u) = 4 * u ^ 2 by ring]
          calc |x k| * |r.delta k| * |compMuSucc r k + r.beta k + compEffEta r k|
              = (|r.delta k| * |compMuSucc r k + r.beta k + compEffEta r k|) * |x k| := by ring
            _ ≤ 4 * u ^ 2 * |x k| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ ≤ ∑ k : Fin n with 1 ≤ k.val, 4 * u ^ 2 * |x k| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 4 * u ^ 2 * ∑ k : Fin n with 1 ≤ k.val, |x k| := by rw [← Finset.mul_sum]
  have s1 := abs_sub
    (compPrefixSum x last * r.sigma last +
      (1 + r.sigma last) * ∑ k : Fin n with 1 ≤ k.val, x k * compMu r k -
      ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
        compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k))
    (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
      x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k))
  have s2 := abs_sub
    (compPrefixSum x last * r.sigma last +
      (1 + r.sigma last) * ∑ k : Fin n with 1 ≤ k.val, x k * compMu r k)
    (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
      compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k))
  have s3 := abs_add_le (compPrefixSum x last * r.sigma last)
    ((1 + r.sigma last) * ∑ k : Fin n with 1 ≤ k.val, x k * compMu r k)
  linarith [show (1 + u) * (2 * u * ∑ k : Fin n with 1 ≤ k.val, |x k|) +
      4 * u ^ 2 * ∑ k : Fin n with 1 ≤ k.val, |x k| =
      2 * u * (1 + 3 * u) * ∑ k : Fin n with 1 ≤ k.val, |x k| by ring]

/-- Second-order deterministic $\ell_1$ bound:
`|compSecondOrderApprox x r| ≤ (3u + (4n - 2)u^2) * ∑_{k=1}^n |x_k|`. -/
theorem abs_compSecondOrderApprox_le_sum_abs {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    {r : CompRoundoff n} {u : ℝ} (hu0 : 0 ≤ u) (hr : r.BoundedBy u) :
    |compSecondOrderApprox x r| ≤ (3 * u + (4 * (n : ℝ) - 2) * u ^ 2) * ∑ k : Fin n, |x k| := by
  have hp := abs_compSecondOrderApprox_le_partialSums hn x hu0 hr
  set M : ℝ := ∑ k : Fin n, |x k|
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k)
  have hsn : |∑ j : Fin n, x j| ≤ M := Finset.abs_sum_le_sum_abs _ _
  have hx2 : (∑ k : Fin n with 1 ≤ k.val, |x k|) ≤ M :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (x k)
  set S : Finset (Fin n) := {k : Fin n | 1 ≤ k.val ∧ k.val + 1 < n}
  have hScard : S.card ≤ n - 2 := by
    have hsub : S.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico 1 (n - 1) := by
      intro m hm
      rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
      rcases (Finset.mem_filter.mp hk).2 with ⟨hk1, hk2⟩
      exact Finset.mem_Ico.mpr ⟨hk1, show k.val < n - 1 by omega⟩
    have hc := Finset.card_le_card hsub
    have hlen : (Finset.Ico 1 (n - 1)).card = n - 2 := by rw [Nat.card_Ico]; omega
    simpa [hlen] using hc
  have hsk : (∑ k ∈ S, |compPrefixSum x k|) ≤ ((n : ℝ) - 2) * M := by
    calc ∑ k ∈ S, |compPrefixSum x k|
        ≤ ∑ _k ∈ S, M := Finset.sum_le_sum fun k _ ↦ abs_compPrefixSum_le_sum_abs x k
      _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n - 2 : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hScard) hM
      _ = ((n : ℝ) - 2) * M := by rw [Nat.cast_sub hn]; norm_num
  have b1 : u * |∑ j : Fin n, x j| ≤ u * M := mul_le_mul_of_nonneg_left hsn hu0
  have b2 : 2 * u * (1 + 3 * u) * (∑ k : Fin n with 1 ≤ k.val, |x k|) ≤
      2 * u * (1 + 3 * u) * M := mul_le_mul_of_nonneg_left hx2 (by positivity)
  have b3 : 4 * u ^ 2 * (∑ k ∈ S, |compPrefixSum x k|) ≤ 4 * u ^ 2 * (((n : ℝ) - 2) * M) :=
    mul_le_mul_of_nonneg_left hsk (by positivity)
  linarith [show u * M + 2 * u * (1 + 3 * u) * M + 4 * u ^ 2 * (((n : ℝ) - 2) * M) =
      (3 * u + (4 * (n : ℝ) - 2) * u ^ 2) * M by ring]

/-- Asymptotic forward-error bound in terms of partial sums up to $O(u^3)$. -/
theorem exists_isBigO_abs_compForwardError_le_partialSums {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : ℝ → CompRoundoff n) (hr : ∀ u : ℝ, 0 ≤ u → (r u).BoundedBy u) :
    ∃ rem : ℝ → ℝ,
      (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3) ∧
      ∀ u : ℝ, 0 ≤ u →
        |compForwardError x (r u)| ≤
          u * |∑ j : Fin n, x j| +
            2 * u * (1 + 3 * u) * (∑ k : Fin n with 1 ≤ k.val, |x k|) +
            4 * u ^ 2 * (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, |compPrefixSum x k|) +
            rem u := by
  refine ⟨fun u ↦ |compForwardError x (r u) - compSecondOrderApprox x (r u)|,
    (isBigO_compForwardError_sub_secondOrderApprox hn x r hr).norm_left, fun u hu0 ↦ ?_⟩
  have hp := abs_compSecondOrderApprox_le_partialSums hn x hu0 (hr u hu0)
  have htri : |compForwardError x (r u)| ≤ |compSecondOrderApprox x (r u)| +
      |compForwardError x (r u) - compSecondOrderApprox x (r u)| := by
    simpa using abs_add_le (compSecondOrderApprox x (r u))
      (compForwardError x (r u) - compSecondOrderApprox x (r u))
  linarith

/-- Asymptotic forward-error $\ell_1$ bound `(3u + (4n - 2)u^2) * ∑ |x_k| + O(u^3)`. -/
theorem exists_isBigO_abs_compForwardError_le_sum_abs {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : ℝ → CompRoundoff n) (hr : ∀ u : ℝ, 0 ≤ u → (r u).BoundedBy u) :
    ∃ rem : ℝ → ℝ,
      (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 3) ∧
      ∀ u : ℝ, 0 ≤ u →
        |compForwardError x (r u)| ≤
          (3 * u + (4 * (n : ℝ) - 2) * u ^ 2) * (∑ k : Fin n, |x k|) + rem u := by
  refine ⟨fun u ↦ |compForwardError x (r u) - compSecondOrderApprox x (r u)|,
    (isBigO_compForwardError_sub_secondOrderApprox hn x r hr).norm_left, fun u hu0 ↦ ?_⟩
  have hp := abs_compSecondOrderApprox_le_sum_abs hn x hu0 (hr u hu0)
  have htri : |compForwardError x (r u)| ≤ |compSecondOrderApprox x (r u)| +
      |compForwardError x (r u) - compSecondOrderApprox x (r u)| := by
    simpa using abs_add_le (compSecondOrderApprox x (r u))
      (compForwardError x (r u) - compSecondOrderApprox x (r u))
  linarith

/-! ### Kahan's compensated pair vs. sharpness of $3u$ -/

/-- Exact sum $\widehat{s}_n - \widehat{c}_n$ of Kahan's final compensated pair (subtracting the
overshoot compensation $\widehat{c}_n = (\widehat{z}_n - \widehat{y}_n)(1 + \beta_n)$). -/
def compKahanPairSum {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) : ℝ :=
  if hn : 1 ≤ n then compSHat x r ⟨n - 1, by omega⟩ - compCHat x r ⟨n - 1, by omega⟩ else 0

/-- Universal backward perturbation $\rho^{\mathrm{Kahan}}_k$ for `compKahanPairSum`. -/
def compKahanRho {n : ℕ} (r : CompRoundoff n) (k : Fin n) : ℝ :=
  compKahanPairSum (compBasis k) r - 1

/-- Exact homogeneous backward-error representation
$\widehat{s}_n - \widehat{c}_n = \sum_{k=1}^n (1 + \rho^{\mathrm{Kahan}}_k) x_k$. -/
theorem compKahanPairSum_eq_backwardSum {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) :
    compKahanPairSum x r = ∑ k : Fin n, (1 + compKahanRho r k) * x k := by
  by_cases hn : 1 ≤ n
  · have hlin := compLinear_basis_sum (fun y ↦ compKahanPairSum y r)
      (by simp [compKahanPairSum, hn, compSHat_zero_input, compCHat_zero_input])
      (fun y z ↦ by simp [compKahanPairSum, hn, compSHat_add, compCHat_add]; ring)
      (fun c y ↦ by simp [compKahanPairSum, hn, compSHat_smul, compCHat_smul]; ring) x
    rw [hlin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold compKahanRho; ring
  · have hn0 : n = 0 := by omega
    subst hn0; simp [compKahanPairSum]

/-- Kahan's $2u + O(u^2)$ backward-error bound for the compensated pair
$\widehat{s}_n - \widehat{c}_n$: cancellation of the final addition error $s_n \sigma_n$ reduces
the first-order coefficient from $3u$ to $2u$. -/
theorem exists_isBigO_abs_compKahanRho_le {n : ℕ} (hn : 2 ≤ n) (r : ℝ → CompRoundoff n)
    (hr : ∀ u : ℝ, 0 ≤ u → (r u).BoundedBy u) (k : Fin n) :
    ∃ rem : ℝ → ℝ,
      (rem =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2) ∧
      ∀ u : ℝ, 0 ≤ u → |compKahanRho (r u) k| ≤ 2 * u + rem u := by
  let y := compBasis k
  have hn1 : 1 ≤ n := by omega
  let linKahan : CompRoundoff n → ℝ := fun ρ ↦
    (∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j) - y ⟨n - 1, by omega⟩ * ρ.delta ⟨n - 1, by omega⟩
  refine ⟨fun u ↦ |compKahanRho (r u) k - linKahan (r u)|, ?_, fun u hu0 ↦ ?_⟩
  · refine (isBigO_pow_of_le_on_unit 2
        (C := (4 * (n : ℝ) + 6) + 3 * compChildErrCoeff n + compCubicRemConst n)
        fun u hu0 hu1 ↦ ?_).norm_left
    set ρ := r u
    have hρ : ρ.BoundedBy u := hr u hu0
    have hρb := (CompRoundoff.boundedBy_iff ρ u).mp hρ
    set last : Fin n := ⟨n - 1, by omega⟩
    have hpair_eq : compKahanRho ρ k - linKahan ρ =
        (compForwardError y ρ - compSecondOrderApprox y ρ) +
          (compSecondOrderApprox y ρ - compPrefixSum y last * ρ.sigma last -
            ∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j) -
          (compCDot y ρ last - y last * ρ.delta last - compPrefixSum y last * ρ.sigma last) := by
      have hbasis_sum : ∑ i : Fin n, y i = 1 := by unfold y compBasis; simp
      have hkahan_unfold : compKahanPairSum y ρ = compSHat y ρ last - compCHat y ρ last := by
        simp [compKahanPairSum, hn1, last]
      unfold compKahanRho linKahan
      rw [hkahan_unfold, compForwardError_def, compComputedSum_of_one_le y ρ hn1,
        hbasis_sum, compCDot_def]
      ring
    rw [hpair_eq]
    have hb1 := abs_compForwardError_sub_secondOrderApprox_le hn y hu0 hu1 hρ
    rw [sum_abs_compBasis, mul_one] at hb1
    have hb1' : |compForwardError y ρ - compSecondOrderApprox y ρ| ≤ compCubicRemConst n * u ^ 2 :=
      le_trans hb1 (by
        have := mul_le_mul_of_nonneg_left hu1
          (mul_nonneg (compCubicRemConst_nonneg n) (sq_nonneg u))
        linarith [show compCubicRemConst n * u ^ 2 * u = compCubicRemConst n * u ^ 3 by ring])
    have hb2 : |compSecondOrderApprox y ρ - compPrefixSum y last * ρ.sigma last -
        ∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j| ≤ (4 * (n : ℝ) + 6) * u ^ 2 := by
      have hsec_sub : compSecondOrderApprox y ρ - compPrefixSum y last * ρ.sigma last -
          (∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j) =
          ρ.sigma last * (∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j) + compQuadSum y ρ := by
        rw [compSecondOrderApprox_of_one_le y ρ hn1, compQuadSum_def]; ring
      rw [hsec_sub]
      have hmu_y : |∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j| ≤ 2 * u := by
        calc |∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j|
            ≤ ∑ j : Fin n with 1 ≤ j.val, |y j * compMu ρ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n with 1 ≤ j.val, |y j| * (2 * u) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (abs_compMu_le hu0 hρ j) (abs_nonneg _)
          _ ≤ (∑ j : Fin n, |y j|) * (2 * u) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (y j)) (by positivity)
          _ = 2 * u := by rw [sum_abs_compBasis, one_mul]
      have hp_sig := abs_mul_le_mul hu0 (hρb last).2.1 hmu_y
      set S : Finset (Fin n) := {j : Fin n | 1 ≤ j.val ∧ j.val + 1 < n}
      have hScard : S.card ≤ n := le_trans (Finset.card_le_univ S) (by simp)
      have hq1 : |∑ j ∈ S, compPrefixSum y j * ρ.sigma j *
          (compMuSucc ρ j + ρ.beta j + ρ.delta j)| ≤ (n : ℝ) * (4 * u ^ 2) := by
        refine abs_sum_le_card_mul S _ (by positivity) n hScard fun j _ ↦ ?_
        have hs : |compPrefixSum y j| ≤ 1 := by
          simpa [y, sum_abs_compBasis] using abs_compPrefixSum_le_sum_abs y j
        have h3 : |compMuSucc ρ j + ρ.beta j + ρ.delta j| ≤ 4 * u := by
          linarith [abs_add_le (compMuSucc ρ j + ρ.beta j) (ρ.delta j),
            abs_add_le (compMuSucc ρ j) (ρ.beta j), abs_compMuSucc_le hu0 hρ j,
            (hρb j).2.2.2, (hρb j).2.2.1]
        have p1 := abs_mul_le_mul zero_le_one hs (hρb j).2.1
        have p2 := abs_mul_le_mul (by positivity) p1 h3
        linarith [show (1 * u) * (4 * u) = 4 * u ^ 2 by ring]
      have hq2 : |∑ j ∈ S, y j * ρ.delta j *
          (compMuSucc ρ j + ρ.beta j + compEffEta ρ j)| ≤ 4 * u ^ 2 := by
        calc |∑ j ∈ S, _| ≤ ∑ j ∈ S, |y j * ρ.delta j *
              (compMuSucc ρ j + ρ.beta j + compEffEta ρ j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ S, |y j| * (4 * u ^ 2) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h3 : |compMuSucc ρ j + ρ.beta j + compEffEta ρ j| ≤ 4 * u := by
                linarith [abs_add_le (compMuSucc ρ j + ρ.beta j) (compEffEta ρ j),
                  abs_add_le (compMuSucc ρ j) (ρ.beta j), abs_compMuSucc_le hu0 hρ j,
                  (hρb j).2.2.2, abs_compEffEta_le hu0 hρ j]
              have p := mul_le_mul (hρb j).2.2.1 h3 (abs_nonneg _) hu0
              linarith [show u * (4 * u) = 4 * u ^ 2 by ring]
          _ ≤ (∑ j : Fin n, |y j|) * (4 * u ^ 2) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (y j)) (by positivity)
          _ = 4 * u ^ 2 := by rw [sum_abs_compBasis, one_mul]
      rw [compQuadSum_def]
      have t1 := abs_add_le (ρ.sigma last * ∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j)
        (-(∑ j ∈ S, compPrefixSum y j * ρ.sigma j * (compMuSucc ρ j + ρ.beta j + ρ.delta j)) -
          ∑ j ∈ S, y j * ρ.delta j * (compMuSucc ρ j + ρ.beta j + compEffEta ρ j))
      have t2 := abs_sub
        (-(∑ j ∈ S, compPrefixSum y j * ρ.sigma j * (compMuSucc ρ j + ρ.beta j + ρ.delta j)))
        (∑ j ∈ S, y j * ρ.delta j * (compMuSucc ρ j + ρ.beta j + compEffEta ρ j))
      rw [abs_neg] at t2
      linarith [show u * (2 * u) + (n : ℝ) * (4 * u ^ 2) + 4 * u ^ 2 =
        (4 * (n : ℝ) + 6) * u ^ 2 by ring]
    have hb3 : |compCDot y ρ last - y last * ρ.delta last - compPrefixSum y last * ρ.sigma last| ≤
        3 * compChildErrCoeff n * u ^ 2 := by
      rcases abs_compChildErrors_le y hu0 hu1 hρ (n - 1) (by omega) with ⟨_, hsk, hzk, hck⟩
      rw [sum_abs_compBasis, mul_one] at hsk hzk hck
      have hAn : compChildErrCoeff (n - 1) ≤ compChildErrCoeff n :=
        compChildErrCoeff_mono (by omega)
      have hA_nonneg := compChildErrCoeff_nonneg n
      have hsk' : |compSDDot y ρ last| ≤ compChildErrCoeff n * u :=
        le_trans hsk (mul_le_mul_of_nonneg_right hAn hu0)
      have hzk' : |compZDDot y ρ last| ≤ compChildErrCoeff n * u :=
        le_trans hzk (mul_le_mul_of_nonneg_right hAn hu0)
      have hck' : |compCDDot y ρ last| ≤ compChildErrCoeff n * u :=
        le_trans hck (mul_le_mul_of_nonneg_right hAn hu0)
      have hcd_eq : compCDot y ρ last - y last * ρ.delta last -
          compPrefixSum y last * ρ.sigma last =
          compCDDot y ρ last * ρ.beta last + compZDDot y ρ last * ρ.delta last +
            compSDDot y ρ last * ρ.sigma last := by
        rw [compCDot_eq y ρ last (by simp [last]; omega)]
        nth_rw 2 [compCDDot_eq_of_one_le y ρ last (by simp [last]; omega)]
        ring
      rw [hcd_eq]
      have p1 := abs_mul_le_mul (by positivity) hck' (hρb last).2.2.2
      have p2 := abs_mul_le_mul (by positivity) hzk' (hρb last).2.2.1
      have p3 := abs_mul_le_mul (by positivity) hsk' (hρb last).2.1
      have t1 := abs_add_le
        (compCDDot y ρ last * ρ.beta last + compZDDot y ρ last * ρ.delta last)
        (compSDDot y ρ last * ρ.sigma last)
      have t2 := abs_add_le (compCDDot y ρ last * ρ.beta last) (compZDDot y ρ last * ρ.delta last)
      linarith [show (compChildErrCoeff n * u) * u + (compChildErrCoeff n * u) * u +
        (compChildErrCoeff n * u) * u = 3 * compChildErrCoeff n * u ^ 2 by ring]
    have u1 := abs_sub
      ((compForwardError y ρ - compSecondOrderApprox y ρ) +
        (compSecondOrderApprox y ρ - compPrefixSum y last * ρ.sigma last -
          ∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j))
      (compCDot y ρ last - y last * ρ.delta last - compPrefixSum y last * ρ.sigma last)
    have u2 := abs_add_le (compForwardError y ρ - compSecondOrderApprox y ρ)
      (compSecondOrderApprox y ρ - compPrefixSum y last * ρ.sigma last -
        ∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j)
    linarith [show compCubicRemConst n * u ^ 2 + (4 * (n : ℝ) + 6) * u ^ 2 +
      3 * compChildErrCoeff n * u ^ 2 =
      ((4 * (n : ℝ) + 6) + 3 * compChildErrCoeff n + compCubicRemConst n) * u ^ 2 by ring]
  · set ρ := r u
    have hρ : ρ.BoundedBy u := hr u hu0
    have hρb := (CompRoundoff.boundedBy_iff ρ u).mp hρ
    have hlin_le : |linKahan ρ| ≤ 2 * u := by
      unfold linKahan
      set last : Fin n := ⟨n - 1, by omega⟩
      by_cases hklast : k = last
      · subst hklast
        have hmem : last ∈ ({j : Fin n | 1 ≤ j.val} : Finset (Fin n)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ last, by simp [last]; omega⟩
        rw [Finset.sum_eq_single last
          (fun j _ hjl ↦ by unfold y compBasis; simp [hjl]) (fun hl ↦ absurd hmem hl)]
        unfold y compBasis; simp only [↓reduceIte, one_mul]
        calc |compMu ρ last - ρ.delta last| ≤ |compMu ρ last| + |ρ.delta last| := abs_sub _ _
          _ ≤ u + u := add_le_add (abs_compMu_last_le hu0 hρ hn) (hρb last).2.2.1
          _ = 2 * u := by ring
      · have hylast : y last = 0 := by unfold y compBasis; simp [Ne.symm hklast]
        rw [hylast, zero_mul, sub_zero]
        by_cases hk1 : 1 ≤ k.val
        · have hmem : k ∈ ({j : Fin n | 1 ≤ j.val} : Finset (Fin n)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk1⟩
          rw [Finset.sum_eq_single k
            (fun j _ hjk ↦ by unfold y compBasis; simp [hjk]) (fun hk' ↦ absurd hmem hk')]
          unfold y compBasis; simp [abs_compMu_le hu0 hρ k]
        · have hzero : (∑ j : Fin n with 1 ≤ j.val, y j * compMu ρ j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj1 := (Finset.mem_filter.mp hj).2
              have hjk : j ≠ k := by intro h; subst h; exact hk1 hj1
              unfold y compBasis; simp [hjk]
          rw [hzero, abs_zero]; linarith
    have htri : |compKahanRho ρ k| ≤ |linKahan ρ| + |compKahanRho ρ k - linKahan ρ| := by
      simpa using abs_add_le (linKahan ρ) (compKahanRho ρ k - linKahan ρ)
    linarith

/-- Sharpness of the $3u$ first-order backward-error coefficient for compensated summation
($\widehat{s}_n$ without final compensation subtraction): already for $n = 4$ and $k = 3$
(`⟨2, _⟩`, where $\eta_3 \ne 0$ and $3 < 4$), there exists a valid rounding schedule `r` bounded by
`u` (with `r.eta ⟨1, _⟩ = 0`) such that `compRho r ⟨2, _⟩ = (1 + u)^3 - 1 = 3u + 3u^2 + u^3`,
strictly exceeding `2u` for every `u > 0`. -/
theorem exists_compRho_eq_one_add_cube_sub_one (u : ℝ) (hu : 0 < u) :
    ∃ r : CompRoundoff 4,
      r.BoundedBy u ∧ r.eta ⟨1, by decide⟩ = 0 ∧
      compRho r ⟨2, by decide⟩ = (1 + u) ^ 3 - 1 ∧
      2 * u < |compRho r ⟨2, by decide⟩| := by
  let r : CompRoundoff 4 :=
    { eta := fun i ↦ if i.val = 2 then u else 0
      sigma := fun i ↦ if i.val = 3 then u else 0
      delta := fun i ↦ if i.val = 2 then -u else 0
      beta := fun _ ↦ 0 }
  have hr : r.BoundedBy u := (CompRoundoff.boundedBy_iff r u).mpr fun i ↦ by
    fin_cases i <;> simp [r, abs_of_pos hu] <;> linarith
  have hη : r.eta ⟨1, by decide⟩ = 0 := by simp [r]
  let e : Fin 4 → ℝ := compBasis (⟨2, by decide⟩ : Fin 4)
  let i0 : Fin 4 := ⟨0, by decide⟩
  let i1 : Fin 4 := ⟨1, by decide⟩
  let i2 : Fin 4 := ⟨2, by decide⟩
  let i3 : Fin 4 := ⟨3, by decide⟩
  have he0 : e i0 = 0 := by simp [e, compBasis, i0]
  have he1 : e i1 = 0 := by simp [e, compBasis, i1]
  have he2 : e i2 = 1 := by simp [e, compBasis, i2]
  have he3 : e i3 = 0 := by simp [e, compBasis, i3]
  have hsum : (∑ i : Fin 4, e i) = 1 := by unfold e compBasis; simp
  have hs3 : compSHat e r i3 = (1 + u) ^ 3 := by
    have hs0 : compSHat e r i0 = 0 := by rw [compSHat_zero, he0]
    have hc0 : compCHat e r i0 = 0 := compCHat_zero e r _
    have hy1 : compYHat e r i1 = 0 := by
      have h := compYHat_succ e r i1 (by decide)
      change compYHat e r i1 = (e i1 - compCHat e r i0) * (1 + compEffEta r i1) at h
      rw [h, he1, hc0]; ring
    have hs1 : compSHat e r i1 = 0 := by
      have h := compSHat_succ e r i1 (by decide)
      change compSHat e r i1 = (compSHat e r i0 + compYHat e r i1) * (1 + r.sigma i1) at h
      rw [h, hs0, hy1]; ring
    have hz1 : compZHat e r i1 = 0 := by
      have h := compZHat_succ e r i1 (by decide)
      change compZHat e r i1 = (compSHat e r i1 - compSHat e r i0) * (1 + r.delta i1) at h
      rw [h, hs1, hs0]; ring
    have hc1 : compCHat e r i1 = 0 := by
      have h := compCHat_succ e r i1 (by decide)
      rw [h, hz1, hy1]; ring
    have hy2 : compYHat e r i2 = 1 + u := by
      have h := compYHat_succ e r i2 (by decide)
      change compYHat e r i2 = (e i2 - compCHat e r i1) * (1 + compEffEta r i2) at h
      rw [h, he2, hc1, compEffEta_of_two_le r i2 (by decide)]
      simp [r, i2]
    have hs2 : compSHat e r i2 = 1 + u := by
      have h := compSHat_succ e r i2 (by decide)
      change compSHat e r i2 = (compSHat e r i1 + compYHat e r i2) * (1 + r.sigma i2) at h
      rw [h, hs1, hy2]
      simp [r, i2]
    have hz2 : compZHat e r i2 = (1 + u) * (1 - u) := by
      have h := compZHat_succ e r i2 (by decide)
      change compZHat e r i2 = (compSHat e r i2 - compSHat e r i1) * (1 + r.delta i2) at h
      rw [h, hs2, hs1]
      dsimp [r, i2]; ring
    have hc2 : compCHat e r i2 = -(u + u ^ 2) := by
      have h := compCHat_succ e r i2 (by decide)
      rw [h, hz2, hy2]
      dsimp [r, i2]; ring
    have hy3 : compYHat e r i3 = u + u ^ 2 := by
      have h := compYHat_succ e r i3 (by decide)
      change compYHat e r i3 = (e i3 - compCHat e r i2) * (1 + compEffEta r i3) at h
      rw [h, he3, hc2, compEffEta_of_two_le r i3 (by decide)]
      dsimp [r, i3]; ring
    have h := compSHat_succ e r i3 (by decide)
    change compSHat e r i3 = (compSHat e r i2 + compYHat e r i3) * (1 + r.sigma i3) at h
    rw [h, hs2, hy3]
    dsimp [r, i3]; ring
  have hrho : compRho r ⟨2, by decide⟩ = (1 + u) ^ 3 - 1 := by
    rw [compRho_def, compForwardError_def, compComputedSum_of_one_le _ _ (by decide)]
    change compSHat e r i3 - ∑ i : Fin 4, e i = (1 + u) ^ 3 - 1
    rw [hs3, hsum]
  have hcube : 2 * u < (1 + u) ^ 3 - 1 := by nlinarith [sq_nonneg u]
  have hpos : 0 < (1 + u) ^ 3 - 1 := by linarith
  refine ⟨r, hr, hη, hrho, ?_⟩
  rw [hrho, abs_of_pos hpos]
  exact hcube

end Papers.arxiv_2203_15928

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.TwoPeriodic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Explicit Examples of Translation-Invariant and Two-Periodic Hard-Core Boundary Laws

This module formalizes `Examples 1–3` from Section 3 (`lines 504–560`) and `Examples 4–5` from
Section 4 (`lines 766–840`) of R. M. Khakimov, M. T. Makhammadaliev, and U. A. Rozikov,
*Gibbs measures for HC-model with a countable set of spin values on a Cayley tree*
(`arXiv:2205.02025v1`), proved under standard Lean axioms, together with an unconditional
joint non-vacuity witness (`main_theorems_nonvacuity_witness`) for `Theorem 1`, `Corollary 1`,
`Proposition 2`, and `Theorem 2`.

## Main declarations

* `example1Lam`, `example1_tiSolution`: `Example 1` (`lines 504–522`, telescoping rational
  activities with `Λ = 9/8`, `A₀ = 1/2`, `z_n = 1 / ((4n - 3)(4n - 1))`,
  `z_{-n} = 1 / ((4n - 1)(4n + 1))`).
* `example2Lam`, `example2_tiSolution`, `example2_paper_approx_ne`: `Example 2` (`lines 523–540`,
  Poisson activities with parameters `2.4` and `8`, exact sum `Λ = (1 - e^{-2.4}) + (1 - e^{-8})`,
  `|Λ - 1.9089466| < 2e-4`, unique positive root `A₀` of `A(1 + A)² = Λ`, `|A₀ - 0.67807| < 2e-4`,
  and disproof of the rounded values `1.9` and `0.676223`).
* `example3Lam`, `example3_tiSolution`: `Example 3` (`lines 541–560`, two-sided geometric
  activities with `α + β = 0.875 = 7/8`, `Λ = 1.125 = 9/8`, `A₀ = 0.5 = 1/2`).
* `example4Lam`, `example4_twoPeriodicSolutions`: `Example 4` (`lines 766–801`, telescoping
  rational activities with `Λ = 9/2 > 4 = Λ_cr(2)`, yielding the two non-translation-invariant
  `G_2^{(2)}`-periodic solutions with sums `(1/2, 2)` and `(2, 1/2)`).
* `example5Lam`, `example5_twoPeriodicSolutions`: `Example 5` (`lines 803–840`, two-sided geometric
  activities with `α + β = 2/3`, `Λ = 16/3 > 4 = Λ_cr(2)`, yielding the two
  non-translation-invariant `G_2^{(2)}`-periodic solutions with sums `(1/3, 3)` and `(3, 1/3)`).
* `main_theorems_nonvacuity_witness`: unconditional joint non-vacuity witness instantiating
  `Theorem 1`, `Corollary 1`, `Proposition 2`, `Theorem 2`, and `IsProperHCVolDLR` on
  `cayleyGroupGraph 2`.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 3, Example 1 (`lines 504–522`): `example1Lam`, `example1_tiSolution`.
  * Section 3, Example 2 (`lines 523–540`): `example2Lam`, `example2_tiSolution`,
    `example2_paper_approx_ne`.
  * Section 3, Example 3 (`lines 541–560`): `example3Lam`, `example3_tiSolution`.
  * Section 4, Example 4 (`lines 766–801`): `example4Lam`, `example4_twoPeriodicSolutions`.
  * Section 4, Example 5 (`lines 803–840`): `example5Lam`, `example5_twoPeriodicSolutions`.

## Formalization Notes

* Section 3, `Example 2` (`RKhM-HardCore-grad-English.tex:533–535`, `arXiv:2205.02025v1`): the
  source text approximates `1 - e^{-2.4} ≈ 0.90928` as `0.9003`, obtaining `Λ = 1.9` and
  `A₀ ≈ 0.676223`. Using the exact Poisson sum `Λ = (1 - e^{-2.4}) + (1 - e^{-8}) ≈ 1.908947`
  gives `A₀ ≈ 0.677983`; `example2_tiSolution` proves `|Λ - 1.9089466| < 2e-4` and
  `|A₀ - 0.67807| < 2e-4`, and `example2_paper_approx_ne` establishes `Λ ≠ 1.9` and
  `A₀ ≠ 0.676223`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2205_02025

/-! ### Telescoping series helper for `Examples 1 and 4` -/

private lemma hasSum_one_div_two_mul_sub_one_mul_add_one :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) (1 / 2) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) :=
    fun n ↦ by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3))) =
        (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / (2 * (N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * (N : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hpartial]
  have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      tendsto_const_nhds
  simpa using tendsto_const_nhds.sub (ht.const_mul (1 / 2 : ℝ))

private lemma hasSum_twoSided_odd_reciprocals (c : ℝ) :
    HasSum (fun j : SpinNonzero ↦
      if 0 < j.1 then
        c / ((4 * (j.1 : ℝ) - 3) * (4 * (j.1 : ℝ) - 1))
      else
        c / ((4 * (j.1 : ℝ) - 1) * (4 * (j.1 : ℝ) + 1))) (c / 2) := by
  rw [← spinNonzeroEquivSum.symm.hasSum_iff]
  have h_even_base : HasSum (fun n : ℕ ↦
      (1 : ℝ) / ((2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n : ℕ) : ℝ) + 3)))
      (∑' n : ℕ, (1 : ℝ) / ((2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n : ℕ) : ℝ) + 3))) :=
    (hasSum_one_div_two_mul_sub_one_mul_add_one.summable.comp_injective
      (mul_right_injective₀ two_ne_zero)).hasSum
  have h_odd_base : HasSum (fun n : ℕ ↦
      (1 : ℝ) / ((2 * ((2 * n + 1 : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 3)))
      (∑' n : ℕ,
        (1 : ℝ) / ((2 * ((2 * n + 1 : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 3))) :=
    (hasSum_one_div_two_mul_sub_one_mul_add_one.summable.comp_injective
      (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)).hasSum
  have h_even := h_even_base.mul_left c
  have h_odd := h_odd_base.mul_left c
  have hpos_eq : (fun n : ℕ ↦
      if 0 < (spinNonzeroEquivSum.symm (Sum.inl n)).1 then
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) - 3) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) - 1))
      else
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) - 1) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) + 1))) =
      fun n : ℕ ↦
        c * ((1 : ℝ) / ((2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n : ℕ) : ℝ) + 3))) := by
    ext n
    have hp : 0 < ((n : ℤ) + 1) := by omega
    rw [spinNonzeroEquivSum_symm_inl, posSpin_val]
    simp only [hp, ↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hneg_eq : (fun n : ℕ ↦
      if 0 < (spinNonzeroEquivSum.symm (Sum.inr n)).1 then
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) - 3) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) - 1))
      else
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) - 1) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) + 1))) =
      fun n : ℕ ↦
        c * ((1 : ℝ) / ((2 * ((2 * n + 1 : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 3))) := by
    ext n
    have hp : ¬ 0 < -((n : ℤ) + 1) := by omega
    rw [spinNonzeroEquivSum_symm_inr, negSpin_val]
    simp only [hp, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h_even' : HasSum
      (((fun j : SpinNonzero ↦
        if 0 < j.1 then
          c / ((4 * (j.1 : ℝ) - 3) * (4 * (j.1 : ℝ) - 1))
        else
          c / ((4 * (j.1 : ℝ) - 1) * (4 * (j.1 : ℝ) + 1))) ∘
        ⇑spinNonzeroEquivSum.symm) ∘ Sum.inl)
      (c * ∑' n : ℕ, (1 : ℝ) / ((2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n : ℕ) : ℝ) + 3))) := by
    change HasSum (fun n : ℕ ↦
      if 0 < (spinNonzeroEquivSum.symm (Sum.inl n)).1 then
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) - 3) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) - 1))
      else
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) - 1) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inl n)).1 : ℝ) + 1))) _
    rwa [hpos_eq]
  have h_odd' : HasSum
      (((fun j : SpinNonzero ↦
        if 0 < j.1 then
          c / ((4 * (j.1 : ℝ) - 3) * (4 * (j.1 : ℝ) - 1))
        else
          c / ((4 * (j.1 : ℝ) - 1) * (4 * (j.1 : ℝ) + 1))) ∘
        ⇑spinNonzeroEquivSum.symm) ∘ Sum.inr)
      (c * ∑' n : ℕ,
        (1 : ℝ) / ((2 * ((2 * n + 1 : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 3))) := by
    change HasSum (fun n : ℕ ↦
      if 0 < (spinNonzeroEquivSum.symm (Sum.inr n)).1 then
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) - 3) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) - 1))
      else
        c / ((4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) - 1) *
          (4 * ((spinNonzeroEquivSum.symm (Sum.inr n)).1 : ℝ) + 1))) _
    rwa [hneg_eq]
  have hsplit :=
    (h_even_base.even_add_odd h_odd_base).unique hasSum_one_div_two_mul_sub_one_mul_add_one
  have hsum_val :
      (c * ∑' n : ℕ, (1 : ℝ) / ((2 * ((2 * n : ℕ) : ℝ) + 1) * (2 * ((2 * n : ℕ) : ℝ) + 3))) +
      (c * ∑' n : ℕ,
        (1 : ℝ) / ((2 * ((2 * n + 1 : ℕ) : ℝ) + 1) * (2 * ((2 * n + 1 : ℕ) : ℝ) + 3))) = c / 2 := by
    rw [← mul_add, hsplit]
    ring
  rw [← hsum_val]
  exact h_even'.sum h_odd'

/-! ### `Example 1` (`lines 504–522`) -/

/-- Activity sequence `λ_j` for `Example 1` (`lines 505–510`):
`λ_0 = 1`, `λ_j = 9 / (4(4j - 3)(4j - 1))` for `j ≥ 1`, and
`λ_j = 9 / (4(4j - 1)(4j + 1))` for `j ≤ -1`. -/
noncomputable def example1Lam (j : ℤ) : ℝ :=
  if j = 0 then 1
  else if 0 < j then 9 / (4 * (4 * (j : ℝ) - 3) * (4 * (j : ℝ) - 1))
  else 9 / (4 * (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 1))

theorem isNormalizedActivity_example1Lam : IsNormalizedActivity example1Lam := by
  refine ⟨fun j ↦ ?_, by simp [example1Lam]⟩
  dsimp only [example1Lam]
  split_ifs with hj0 hpos
  · exact zero_lt_one
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    have h1 : 0 < 4 * (j : ℝ) - 3 := by linarith
    have h2 : 0 < 4 * (j : ℝ) - 1 := by linarith
    positivity
  · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ (-1 : ℤ) by omega)
    have h1 : 4 * (j : ℝ) - 1 < 0 := by linarith
    have h2 : 4 * (j : ℝ) + 1 < 0 := by linarith
    have hmul : 0 < 4 * (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 1) := by nlinarith
    exact div_pos (by norm_num) hmul

/-- **`Example 1` (`lines 504–522`).** For `k = 2` and `example1Lam`:
1. `Λ = ∑_{j ∈ ℤ₀} λ_j = 9 / 8`;
2. `A₀ = hcUniqueFixedPoint 2 (9 / 8) _ = 1 / 2`;
3. the unique positive solution `{z_j}_{j ∈ ℤ₀}` of `(3.1)` has
   `z_n = 1 / ((4n - 3)(4n - 1))` (`n ≥ 1`), `z_{-n} = 1 / ((4n - 1)(4n + 1))` (`n ≥ 1`),
   and `∑_{j ∈ ℤ₀} z_j = 1 / 2`. -/
theorem example1_tiSolution :
    Summable (fun j : SpinNonzero ↦ example1Lam j.1) ∧
    (∑' j : SpinNonzero, example1Lam j.1) = 9 / 8 ∧
    (∀ hΛ : 0 < ∑' j : SpinNonzero, example1Lam j.1,
      hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example1Lam j.1) hΛ = 1 / 2) ∧
    ∃ z : SpinNonzero → ℝ,
      IsTIBoundaryLawEq 2 example1Lam z ∧
      (∀ n : ℕ, z (posSpin n) = 1 / ((4 * ((n + 1 : ℕ) : ℝ) - 3) * (4 * ((n + 1 : ℕ) : ℝ) - 1))) ∧
      (∀ n : ℕ, z (negSpin n) = 1 / ((4 * ((n + 1 : ℕ) : ℝ) - 1) * (4 * ((n + 1 : ℕ) : ℝ) + 1))) ∧
      (∑' j : SpinNonzero, z j) = 1 / 2 := by
  have hhas : HasSum (fun j : SpinNonzero ↦ example1Lam j.1) (9 / 8) := by
    have h := hasSum_twoSided_odd_reciprocals (9 / 4 : ℝ)
    have heq : (fun j : SpinNonzero ↦ example1Lam j.1) =
        fun j : SpinNonzero ↦
          if 0 < j.1 then (9 / 4 : ℝ) / ((4 * (j.1 : ℝ) - 3) * (4 * (j.1 : ℝ) - 1))
          else (9 / 4 : ℝ) / ((4 * (j.1 : ℝ) - 1) * (4 * (j.1 : ℝ) + 1)) := by
      ext j
      dsimp only [example1Lam]
      by_cases hpos : 0 < j.1
      · have h0 : j.1 ≠ 0 := j.2
        simp only [h0, ↓reduceIte, hpos]
        field_simp
      · have h0 : j.1 ≠ 0 := j.2
        simp only [h0, ↓reduceIte, hpos]
        field_simp
    rw [heq]
    have h9 : (9 / 4 : ℝ) / 2 = 9 / 8 := by norm_num
    rwa [← h9]
  have hsum : Summable (fun j : SpinNonzero ↦ example1Lam j.1) := hhas.summable
  have htsum : (∑' j : SpinNonzero, example1Lam j.1) = 9 / 8 := hhas.tsum_eq
  have hA0 : ∀ hΛ : 0 < ∑' j : SpinNonzero, example1Lam j.1,
      hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example1Lam j.1) hΛ = 1 / 2 := by
    intro hΛ
    exact (existsUnique_pos_fixedPoint_hcMap 2 hΛ).unique
      ⟨hcUniqueFixedPoint_pos 2 hΛ, hcUniqueFixedPoint_mul_pow 2 hΛ⟩
      ⟨by norm_num, by rw [htsum]; norm_num⟩
  let z :=
    tiBoundaryLawNonzero 2 example1Lam (fun j ↦ isNormalizedActivity_example1Lam.1 j.1) hsum
  have hz_sol : IsTIBoundaryLawEq 2 example1Lam z := by
    rw [isTIBoundaryLawEq_iff_summable (by norm_num)
      (fun j ↦ isNormalizedActivity_example1Lam.1 j.1)]
    refine ⟨tiBoundaryLawNonzero_pos 2 example1Lam _ hsum,
      summable_tiBoundaryLawNonzero 2 example1Lam _ hsum, fun i ↦ ?_⟩
    rw [tsum_tiBoundaryLawNonzero]
    rfl
  refine ⟨hsum, htsum, hA0, z, hz_sol,
    fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · dsimp only [z]
    rw [tiBoundaryLawNonzero_apply, hA0, posSpin_val]
    dsimp only [example1Lam]
    split_ifs <;> [omega; skip; omega]
    push_cast
    field_simp
    norm_num
  · dsimp only [z]
    rw [tiBoundaryLawNonzero_apply, hA0, negSpin_val]
    dsimp only [example1Lam]
    split_ifs <;> [omega; omega; skip]
    push_cast
    have hden :
        4 * (4 * (-(↑n + 1 : ℝ)) - 1) * (4 * (-(↑n + 1 : ℝ)) + 1) =
          4 * (4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1) + 1) := by ring
    rw [hden]
    have h3 : 4 * ((↑n : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : 4 * ((↑n : ℝ) + 1) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp
    norm_num
  · rw [tsum_tiBoundaryLawNonzero, hA0]

/-! ### `Example 2` (`lines 523–540`) -/

/-- Poisson activity sequence `λ_j` for `Example 2` (`lines 524–529`):
`λ_0 = 1`, `λ_j = (2.4^j / j!) e^{-2.4}` for `j ≥ 1`, and
`λ_j = (8^{|j|} / |j|!) e^{-8}` for `j ≤ -1`. -/
noncomputable def example2Lam (j : ℤ) : ℝ :=
  if j = 0 then 1
  else if 0 < j then (2.4 : ℝ) ^ j.toNat / (j.toNat.factorial : ℝ) * Real.exp (-2.4)
  else (8 : ℝ) ^ (-j).toNat / ((-j).toNat.factorial : ℝ) * Real.exp (-8)

theorem isNormalizedActivity_example2Lam : IsNormalizedActivity example2Lam := by
  refine ⟨fun j ↦ ?_, by simp [example2Lam]⟩
  dsimp only [example2Lam]
  split_ifs
  · exact zero_lt_one
  · positivity
  · positivity

private lemma example2Lam_posSpin (n : ℕ) :
    example2Lam (posSpin n).1 =
      (2.4 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (-2.4) := by
  rw [posSpin_val]
  dsimp only [example2Lam]
  split_ifs <;> [omega; skip; omega]
  have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [hto]

private lemma example2Lam_negSpin (n : ℕ) :
    example2Lam (negSpin n).1 =
      (8 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (-8) := by
  rw [negSpin_val]
  dsimp only [example2Lam]
  split_ifs <;> [omega; omega; skip]
  have hto : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
  rw [hto]

attribute [local irreducible] example2Lam

/-- **`Example 2` (`lines 523–540`).** For `k = 2` and the Poisson activity sequence `example2Lam`:
1. `∑_{j ∈ ℤ₀} λ_j` converges with exact sum `Λ = (1 - e^{-2.4}) + (1 - e^{-8})`, satisfying
   `|Λ - 1.9089466| < 2 × 10⁻⁴` (note: line 533 of `arXiv:2205.02025v1` rounds
   `1 - e^{-2.4} ≈ 0.90928` as `0.9003`, giving `1.9` and `0.676223`, whereas the exact sum is
   `≈ 1.908947` with root `A₀ ≈ 0.677983`);
2. the unique positive solution `{z_j}_{j ∈ ℤ₀}` of `(3.1)` satisfies
   `z_n = (2.4^n / (e^{2.4} n!)) / (1 + A₀)²`, `z_{-n} = (8^n / (e^8 n!)) / (1 + A₀)²`, and
   `∑_{j ∈ ℤ₀} z_j = A₀`, where `A₀ = hcUniqueFixedPoint 2 Λ _` satisfies
   `|A₀ - 0.67807| < 2 × 10⁻⁴`. -/
theorem example2_tiSolution :
    Summable (fun j : SpinNonzero ↦ example2Lam j.1) ∧
    (∑' j : SpinNonzero, example2Lam j.1) = (1 - Real.exp (-2.4)) + (1 - Real.exp (-8)) ∧
    |(∑' j : SpinNonzero, example2Lam j.1) - 1.9089466| < 2e-4 ∧
    ∃ (hΛ : 0 < ∑' j : SpinNonzero, example2Lam j.1) (z : SpinNonzero → ℝ),
      let A₀ := hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example2Lam j.1) hΛ
      |A₀ - 0.67807| < 2e-4 ∧
      IsTIBoundaryLawEq 2 example2Lam z ∧
      (∀ n : ℕ, z (posSpin n) =
        ((2.4 : ℝ) ^ (n + 1) / (Real.exp 2.4 * ((n + 1).factorial : ℝ))) / (1 + A₀) ^ 2) ∧
      (∀ n : ℕ, z (negSpin n) =
        ((8 : ℝ) ^ (n + 1) / (Real.exp 8 * ((n + 1).factorial : ℝ))) / (1 + A₀) ^ 2) ∧
      (∑' j : SpinNonzero, z j) = A₀ := by
  have h_pos_sum : HasSum (fun n : ℕ ↦ example2Lam (posSpin n).1) (1 - Real.exp (-2.4)) := by
    have hexp : HasSum (fun n : ℕ ↦ (2.4 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 2.4) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp 2.4
    have hshift : HasSum (fun n : ℕ ↦ (2.4 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (Real.exp 2.4 - 1) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hexp
      simpa using h1
    have hmul := hshift.mul_right (Real.exp (-2.4))
    have hval : (Real.exp 2.4 - 1) * Real.exp (-2.4) = 1 - Real.exp (-2.4) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hval] at hmul
    simpa only [example2Lam_posSpin] using hmul
  have h_neg_sum : HasSum (fun n : ℕ ↦ example2Lam (negSpin n).1) (1 - Real.exp (-8)) := by
    have hexp : HasSum (fun n : ℕ ↦ (8 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 8) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp 8
    have hshift : HasSum (fun n : ℕ ↦ (8 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (Real.exp 8 - 1) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hexp
      simpa using h1
    have hmul := hshift.mul_right (Real.exp (-8))
    have hval : (Real.exp 8 - 1) * Real.exp (-8) = 1 - Real.exp (-8) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hval] at hmul
    simpa only [example2Lam_negSpin] using hmul
  have hsum : Summable (fun j : SpinNonzero ↦ example2Lam j.1) :=
    summable_spinNonzero_iff.mpr ⟨h_pos_sum.summable, h_neg_sum.summable⟩
  have htsum :
      (∑' j : SpinNonzero, example2Lam j.1) = (1 - Real.exp (-2.4)) + (1 - Real.exp (-8)) := by
    rw [tsum_spinNonzero_eq_add h_pos_sum.summable h_neg_sum.summable,
      h_pos_sum.tsum_eq, h_neg_sum.tsum_eq]
  -- Numerical bounds on `exp (-2.4)` and `exp (-8)` via `Real.exp_bound`
  have hexp24_bounds : |Real.exp (-2.4) - 0.09071795| < 5e-5 := by
    have h8 : |(-0.8 : ℝ)| ≤ 1 := by norm_num
    have hb := Real.exp_bound h8 (n := 8) (by norm_num)
    have hcube : Real.exp (-2.4) = (Real.exp (-0.8)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hcube]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb
    rw [abs_le] at hb
    rw [abs_lt]
    have hlin : 0.44932 < Real.exp (-0.8) ∧ Real.exp (-0.8) < 0.449331 := by
      constructor <;> linarith [hb.1, hb.2]
    have hsq : 0.44932 ^ 2 < (Real.exp (-0.8)) ^ 2 ∧ (Real.exp (-0.8)) ^ 2 < 0.449331 ^ 2 := by
      constructor <;> nlinarith [hlin.1, hlin.2]
    have hcu : 0.44932 ^ 3 < (Real.exp (-0.8)) ^ 3 ∧ (Real.exp (-0.8)) ^ 3 < 0.449331 ^ 3 := by
      constructor <;> nlinarith [hlin.1, hlin.2, hsq.1, hsq.2]
    constructor <;> linarith [hcu.1, hcu.2]
  have hexp8_bounds : |Real.exp (-8) - 0.00033546| < 5e-5 := by
    have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
    have hb := Real.exp_bound h1 (n := 8) (by norm_num)
    have hoct : Real.exp (-8) = (Real.exp (-1)) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hoct]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb
    rw [abs_le] at hb
    rw [abs_lt]
    have hlin1 : 0.36782 < Real.exp (-1) ∧ Real.exp (-1) < 0.36791 := by
      constructor <;> linarith [hb.1, hb.2]
    have hsq : 0.36782 ^ 2 < (Real.exp (-1)) ^ 2 ∧ (Real.exp (-1)) ^ 2 < 0.36791 ^ 2 := by
      constructor <;> nlinarith [hlin1.1, hlin1.2]
    have hqd : (0.36782 ^ 2) ^ 2 < (Real.exp (-1)) ^ 4 ∧
        (Real.exp (-1)) ^ 4 < (0.36791 ^ 2) ^ 2 := by
      constructor <;> nlinarith [hsq.1, hsq.2]
    have hoct_b : ((0.36782 ^ 2) ^ 2) ^ 2 < (Real.exp (-1)) ^ 8 ∧
        (Real.exp (-1)) ^ 8 < ((0.36791 ^ 2) ^ 2) ^ 2 := by
      constructor <;> nlinarith [hqd.1, hqd.2]
    constructor <;> linarith [hoct_b.1, hoct_b.2]
  have hΛ_approx : |(∑' j : SpinNonzero, example2Lam j.1) - 1.9089466| < 2e-4 := by
    rw [htsum, abs_lt]
    rw [abs_lt] at hexp24_bounds hexp8_bounds
    constructor <;> linarith [hexp24_bounds.1, hexp24_bounds.2, hexp8_bounds.1, hexp8_bounds.2]
  have hΛ_pos : 0 < ∑' j : SpinNonzero, example2Lam j.1 :=
    hsum.tsum_pos (fun j ↦ (isNormalizedActivity_example2Lam.1 j.1).le) (posSpin 0)
      (isNormalizedActivity_example2Lam.1 1)
  set A₀ := hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example2Lam j.1) hΛ_pos
  have hA₀_eq : A₀ * (1 + A₀) ^ 2 = ∑' j : SpinNonzero, example2Lam j.1 := by
    have hfix := hcMap_hcUniqueFixedPoint 2 hΛ_pos
    rw [hcMap_def] at hfix
    have hpow_ne : (1 + A₀) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by linarith [hcUniqueFixedPoint_pos 2 hΛ_pos])
    exact ((div_eq_iff hpow_ne).mp hfix).symm
  have hA₀_pos : 0 < A₀ := hcUniqueFixedPoint_pos 2 hΛ_pos
  have hA₀_approx : |A₀ - 0.67807| < 2e-4 := by
    rw [abs_lt] at hΛ_approx ⊢
    have hmon : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a * (1 + a) ^ 2 ≤ b * (1 + b) ^ 2 := by
      intro a b ha hab
      have hdiff :
          b * (1 + b) ^ 2 - a * (1 + a) ^ 2 =
            (b - a) * (1 + 2 * a + 2 * b + a ^ 2 + a * b + b ^ 2) := by
        ring
      have hnonneg : 0 ≤ 1 + 2 * a + 2 * b + a ^ 2 + a * b + b ^ 2 := by
        nlinarith [sq_nonneg a, sq_nonneg b]
      linarith [mul_nonneg (sub_nonneg.mpr hab) hnonneg]
    constructor
    · by_contra hle; push Not at hle
      have h1 := hmon A₀ (0.67807 - 2e-4) hA₀_pos.le (by linarith)
      linarith [hA₀_eq, hΛ_approx.1]
    · by_contra hge; push Not at hge
      have h1 := hmon (0.67807 + 2e-4) A₀ (by norm_num) (by linarith)
      linarith [hA₀_eq, hΛ_approx.2]
  let z :=
    tiBoundaryLawNonzero 2 example2Lam (fun j ↦ isNormalizedActivity_example2Lam.1 j.1) hsum
  have hz_sol : IsTIBoundaryLawEq 2 example2Lam z := by
    rw [isTIBoundaryLawEq_iff_summable (by norm_num)
      (fun j ↦ isNormalizedActivity_example2Lam.1 j.1)]
    refine ⟨tiBoundaryLawNonzero_pos 2 example2Lam _ hsum,
      summable_tiBoundaryLawNonzero 2 example2Lam _ hsum, fun i ↦ ?_⟩
    rw [tsum_tiBoundaryLawNonzero]
    rfl
  refine ⟨hsum, htsum, hΛ_approx, hΛ_pos, z, hA₀_approx, hz_sol,
    fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · dsimp only [z]
    rw [tiBoundaryLawNonzero_apply, example2Lam_posSpin, Real.exp_neg 2.4]
    ring
  · dsimp only [z]
    rw [tiBoundaryLawNonzero_apply, example2Lam_negSpin, Real.exp_neg 8]
    ring
  · exact tsum_tiBoundaryLawNonzero 2 example2Lam
      (fun j ↦ isNormalizedActivity_example2Lam.1 j.1) hsum

/-- Discrepancy note for `Example 2` (`lines 533–535`, `arXiv:2205.02025v1`): the source text
rounds `1 - e^{-2.4} ≈ 0.90928` as `0.9003`, obtaining `Λ = 1.9` and `A₀ ≈ 0.676223`. For the
exact Poisson activity sequence `example2Lam`, the true sum `Λ = (1 - e^{-2.4}) + (1 - e^{-8})`
is strictly greater than `1.9` (hence `≠ 1.9`), and its unique positive root `A₀` of
`A (1 + A)^2 = Λ` is strictly greater than `0.676223` (hence `≠ 0.676223`). -/
theorem example2_paper_approx_ne :
    (∑' j : SpinNonzero, example2Lam j.1) ≠ 1.9 ∧
    ∀ hΛ : 0 < ∑' j : SpinNonzero, example2Lam j.1,
      hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example2Lam j.1) hΛ ≠ 0.676223 := by
  obtain ⟨_, _, hΛ_approx, _, _, hA₀_approx, _⟩ := example2_tiSolution
  refine ⟨?_, fun hΛ ↦ ?_⟩
  · rw [abs_sub_lt_iff] at hΛ_approx
    linarith
  · rw [abs_sub_lt_iff] at hA₀_approx
    linarith

/-! ### `Example 3` (`lines 541–560`) -/

/-- Geometric activity sequence `λ_j` for `Example 3` (`lines 542–547`):
`λ_0 = 1`, `λ_j = α (1 - α)^j` for `j ≥ 1`, and `λ_j = β (1 - β)^{-j}` for `j ≤ -1`. -/
noncomputable def example3Lam (α β : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then 1
  else if 0 < j then α * (1 - α) ^ j.toNat
  else β * (1 - β) ^ (-j).toNat

theorem isNormalizedActivity_example3Lam {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsNormalizedActivity (example3Lam α β) := by
  refine ⟨fun j ↦ ?_, by simp [example3Lam]⟩
  dsimp only [example3Lam]
  split_ifs
  · exact zero_lt_one
  · exact mul_pos hα0 (pow_pos (by linarith) _)
  · exact mul_pos hβ0 (pow_pos (by linarith) _)

private lemma example3Lam_posSpin (α β : ℝ) (n : ℕ) :
    example3Lam α β (posSpin n).1 = α * (1 - α) ^ (n + 1) := by
  rw [posSpin_val]
  dsimp only [example3Lam]
  split_ifs <;> [omega; skip; omega]
  have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [hto]

private lemma example3Lam_negSpin (α β : ℝ) (n : ℕ) :
    example3Lam α β (negSpin n).1 = β * (1 - β) ^ (n + 1) := by
  rw [negSpin_val]
  dsimp only [example3Lam]
  split_ifs <;> [omega; omega; skip]
  have hto : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
  rw [hto]

attribute [local irreducible] example3Lam

private lemma hasSum_geometric_shifted {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r * (1 - r) ^ (n + 1)) (1 - r) := by
  have h1r0 : 0 ≤ 1 - r := by linarith
  have h1r1 : 1 - r < 1 := by linarith
  have hgeom : HasSum (fun n : ℕ ↦ (1 - r) ^ n) (1 - (1 - r))⁻¹ :=
    hasSum_geometric_of_lt_one h1r0 h1r1
  have hmul := hgeom.mul_left (r * (1 - r))
  have hval : r * (1 - r) * (1 - (1 - r))⁻¹ = 1 - r := by
    have hr_ne : r ≠ 0 := hr0.ne'
    have hsub : 1 - (1 - r) = r := by ring
    rw [hsub]
    field_simp
  rw [hval] at hmul
  convert hmul using 2 with n
  rw [pow_succ']
  ring

/-- **`Example 3` (`lines 541–560`).** For `k = 2` and geometric activities `example3Lam α β` with
`α, β ∈ (0, 1)` and `α + β = 0.875 = 7 / 8`:
1. `Λ = ∑_{j ∈ ℤ₀} λ_j = (1 - α) + (1 - β) = 9 / 8 = 1.125`;
2. `A₀ = hcUniqueFixedPoint 2 (9 / 8) _ = 1 / 2 = 0.5`;
3. `z_n = 4 α (1 - α)^n / 9` (`n ≥ 1`), `z_{-n} = 4 β (1 - β)^n / 9` (`n ≥ 1`), and
   `∑_{j ∈ ℤ₀} z_j = 1 / 2`. -/
theorem example3_tiSolution {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsum_ab : α + β = 7 / 8) :
    Summable (fun j : SpinNonzero ↦ example3Lam α β j.1) ∧
    (∑' j : SpinNonzero, example3Lam α β j.1) = 9 / 8 ∧
    (∀ hΛ : 0 < ∑' j : SpinNonzero, example3Lam α β j.1,
      hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example3Lam α β j.1) hΛ = 1 / 2) ∧
    ∃ z : SpinNonzero → ℝ,
      IsTIBoundaryLawEq 2 (example3Lam α β) z ∧
      (∀ n : ℕ, z (posSpin n) = 4 * α * (1 - α) ^ (n + 1) / 9) ∧
      (∀ n : ℕ, z (negSpin n) = 4 * β * (1 - β) ^ (n + 1) / 9) ∧
      (∑' j : SpinNonzero, z j) = 1 / 2 := by
  have hpos_has : HasSum (fun n : ℕ ↦ example3Lam α β (posSpin n).1) (1 - α) := by
    simpa only [example3Lam_posSpin] using hasSum_geometric_shifted hα0 hα1
  have hneg_has : HasSum (fun n : ℕ ↦ example3Lam α β (negSpin n).1) (1 - β) := by
    simpa only [example3Lam_negSpin] using hasSum_geometric_shifted hβ0 hβ1
  have hsum : Summable (fun j : SpinNonzero ↦ example3Lam α β j.1) :=
    summable_spinNonzero_iff.mpr ⟨hpos_has.summable, hneg_has.summable⟩
  have htsum : (∑' j : SpinNonzero, example3Lam α β j.1) = 9 / 8 := by
    rw [tsum_spinNonzero_eq_add hpos_has.summable hneg_has.summable,
      hpos_has.tsum_eq, hneg_has.tsum_eq]
    linarith
  have hA0 : ∀ hΛ : 0 < ∑' j : SpinNonzero, example3Lam α β j.1,
      hcUniqueFixedPoint 2 (∑' j : SpinNonzero, example3Lam α β j.1) hΛ = 1 / 2 := by
    intro hΛ
    exact (existsUnique_pos_fixedPoint_hcMap 2 hΛ).unique
      ⟨hcUniqueFixedPoint_pos 2 hΛ, hcUniqueFixedPoint_mul_pow 2 hΛ⟩
      ⟨by norm_num, by rw [htsum]; norm_num⟩
  have hact := isNormalizedActivity_example3Lam hα0 hα1 hβ0 hβ1
  let z := tiBoundaryLawNonzero 2 (example3Lam α β) (fun j ↦ hact.1 j.1) hsum
  have hz_sol : IsTIBoundaryLawEq 2 (example3Lam α β) z := by
    rw [isTIBoundaryLawEq_iff_summable (by norm_num) (fun j ↦ hact.1 j.1)]
    refine ⟨tiBoundaryLawNonzero_pos 2 (example3Lam α β) _ hsum,
      summable_tiBoundaryLawNonzero 2 (example3Lam α β) _ hsum, fun i ↦ ?_⟩
    rw [tsum_tiBoundaryLawNonzero]
    rfl
  refine ⟨hsum, htsum, hA0, z, hz_sol,
    fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · dsimp only [z]
    rw [tiBoundaryLawNonzero_apply, hA0, example3Lam_posSpin]
    ring
  · dsimp only [z]
    rw [tiBoundaryLawNonzero_apply, hA0, example3Lam_negSpin]
    ring
  · rw [tsum_tiBoundaryLawNonzero, hA0]

/-! ### `Example 4` (`lines 766–801`) -/

/-- Activity sequence `λ_j` for `Example 4` (`lines 767–772`):
`λ_0 = 1`, `λ_j = 9 / ((4j - 3)(4j - 1))` for `j ≥ 1`, and
`λ_j = 9 / ((4j - 1)(4j + 1))` for `j ≤ -1`. -/
noncomputable def example4Lam (j : ℤ) : ℝ :=
  if j = 0 then 1
  else if 0 < j then 9 / ((4 * (j : ℝ) - 3) * (4 * (j : ℝ) - 1))
  else 9 / ((4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 1))

theorem isNormalizedActivity_example4Lam : IsNormalizedActivity example4Lam := by
  refine ⟨fun j ↦ ?_, by simp [example4Lam]⟩
  dsimp only [example4Lam]
  split_ifs with hj0 hpos
  · exact zero_lt_one
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    have h1 : 0 < 4 * (j : ℝ) - 3 := by linarith
    have h2 : 0 < 4 * (j : ℝ) - 1 := by linarith
    positivity
  · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ (-1 : ℤ) by omega)
    have h1 : 4 * (j : ℝ) - 1 < 0 := by linarith
    have h2 : 4 * (j : ℝ) + 1 < 0 := by linarith
    have hmul : 0 < (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 1) := by nlinarith
    exact div_pos (by norm_num) hmul

/-- **`Example 4` (`lines 766–801`).** For `k = 2` and `example4Lam`:
1. `Λ = ∑_{j ∈ ℤ₀} λ_j = 9 / 2 > 4 = Λ_cr(2)`;
2. the two non-equal cycle sums are `(A₀, B₀) = (1 / 2, 2)` and `(2, 1 / 2)`;
3. for `(1 / 2, 2)`, `z_n = 1 / ((4n - 3)(4n - 1))`, `z_{-n} = 1 / ((4n - 1)(4n + 1))`
   (`∑ z = 1 / 2`) and `\tilde{z}_n = 4 / ((4n - 3)(4n - 1))`,
   `\tilde{z}_{-n} = 4 / ((4n - 1)(4n + 1))` (`∑ \tilde{z} = 2`),
   and symmetrically for `(2, 1 / 2)`.
-/
theorem example4_twoPeriodicSolutions :
    Summable (fun j : SpinNonzero ↦ example4Lam j.1) ∧
    (∑' j : SpinNonzero, example4Lam j.1) = 9 / 2 ∧
    hcCriticalActivity 2 < (∑' j : SpinNonzero, example4Lam j.1) ∧
    hcLowerFixedPoint 2 (9 / 2) = 1 / 2 ∧
    hcUpperFixedPoint 2 (9 / 2) = 2 ∧
    ∃ z ztilde : SpinNonzero → ℝ,
      IsTwoPeriodicBoundaryLawEq 2 example4Lam z ztilde ∧
      IsTwoPeriodicBoundaryLawEq 2 example4Lam ztilde z ∧
      (∀ n : ℕ, z (posSpin n) = 1 / ((4 * ((n + 1 : ℕ) : ℝ) - 3) * (4 * ((n + 1 : ℕ) : ℝ) - 1))) ∧
      (∀ n : ℕ, z (negSpin n) = 1 / ((4 * ((n + 1 : ℕ) : ℝ) - 1) * (4 * ((n + 1 : ℕ) : ℝ) + 1))) ∧
      (∀ n : ℕ,
        ztilde (posSpin n) = 4 / ((4 * ((n + 1 : ℕ) : ℝ) - 3) * (4 * ((n + 1 : ℕ) : ℝ) - 1))) ∧
      (∀ n : ℕ,
        ztilde (negSpin n) = 4 / ((4 * ((n + 1 : ℕ) : ℝ) - 1) * (4 * ((n + 1 : ℕ) : ℝ) + 1))) ∧
      (∑' j : SpinNonzero, z j) = 1 / 2 ∧
      (∑' j : SpinNonzero, ztilde j) = 2 := by
  have hhas : HasSum (fun j : SpinNonzero ↦ example4Lam j.1) (9 / 2) := by
    have h := hasSum_twoSided_odd_reciprocals (9 : ℝ)
    convert h using 2 with j
    simp [example4Lam, j.2]
  have hsum : Summable (fun j : SpinNonzero ↦ example4Lam j.1) := hhas.summable
  have htsum : (∑' j : SpinNonzero, example4Lam j.1) = 9 / 2 := hhas.tsum_eq
  have hgt : hcCriticalActivity 2 < (∑' j : SpinNonzero, example4Lam j.1) := by
    rw [hcCriticalActivity_two, htsum]; norm_num
  have hroots : hcLowerFixedPoint 2 (9 / 2) = 1 / 2 ∧ hcUpperFixedPoint 2 (9 / 2) = 2 := by
    have hlow := hcLowerFixedPoint_two_eq (by norm_num : (4 : ℝ) < 9 / 2)
    have hupp := hcUpperFixedPoint_two_eq (by norm_num : (4 : ℝ) < 9 / 2)
    have hsqrt : Real.sqrt ((9 / 2 : ℝ) * (9 / 2 - 4)) = 3 / 2 := by
      rw [show (9 / 2 : ℝ) * (9 / 2 - 4) = (3 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hlow hupp
    exact ⟨by linarith, by linarith⟩
  let z : SpinNonzero → ℝ := fun i ↦ example4Lam i.1 / (1 + (2 : ℝ)) ^ 2
  let ztilde : SpinNonzero → ℝ := fun i ↦ example4Lam i.1 / (1 + (1 / 2 : ℝ)) ^ 2
  have hsum_z : Summable z := hsum.div_const _
  have hsum_zt : Summable ztilde := hsum.div_const _
  have htsum_z : (∑' j : SpinNonzero, z j) = 1 / 2 := by
    dsimp only [z]; rw [tsum_div_const, htsum]; norm_num
  have htsum_zt : (∑' j : SpinNonzero, ztilde j) = 2 := by
    dsimp only [ztilde]; rw [tsum_div_const, htsum]; norm_num
  have hact := isNormalizedActivity_example4Lam
  have hz_eq : IsTwoPeriodicBoundaryLawEq 2 example4Lam z ztilde := by
    rw [isTwoPeriodicBoundaryLawEq_iff_summable (by norm_num) (fun j ↦ hact.1 j.1)]
    refine ⟨fun i ↦ div_pos (hact.1 i.1) (by norm_num),
      fun i ↦ div_pos (hact.1 i.1) (by norm_num),
      hsum_z, hsum_zt, fun i ↦ by rw [htsum_zt], fun i ↦ by rw [htsum_z]⟩
  refine ⟨hsum, htsum, hgt, hroots.1, hroots.2, z, ztilde,
    hz_eq, isTwoPeriodicBoundaryLawEq_symm hz_eq,
    fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, htsum_z, htsum_zt⟩
  · dsimp only [z]
    rw [posSpin_val]
    dsimp only [example4Lam]
    split_ifs <;> [omega; (push_cast; ring); omega]
  · dsimp only [z]
    rw [negSpin_val]
    dsimp only [example4Lam]
    split_ifs <;> [omega; omega; (push_cast; ring)]
  · dsimp only [ztilde]
    rw [posSpin_val]
    dsimp only [example4Lam]
    split_ifs <;> [omega; (push_cast; ring); omega]
  · dsimp only [ztilde]
    rw [negSpin_val]
    dsimp only [example4Lam]
    split_ifs <;> [omega; omega; (push_cast; ring)]

/-! ### `Example 5` (`lines 803–840`) -/

/-- Geometric activity sequence `λ_j` for `Example 5` (`lines 804–809`):
`λ_0 = 1`, `λ_j = 4 α (1 - α)^j` for `j ≥ 1`, and `λ_j = 4 β (1 - β)^{-j}` for `j ≤ -1`. -/
noncomputable def example5Lam (α β : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then 1
  else if 0 < j then 4 * α * (1 - α) ^ j.toNat
  else 4 * β * (1 - β) ^ (-j).toNat

theorem isNormalizedActivity_example5Lam {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsNormalizedActivity (example5Lam α β) := by
  refine ⟨fun j ↦ ?_, by simp [example5Lam]⟩
  dsimp only [example5Lam]
  split_ifs
  · exact zero_lt_one
  · exact mul_pos (mul_pos (by norm_num) hα0) (pow_pos (by linarith) _)
  · exact mul_pos (mul_pos (by norm_num) hβ0) (pow_pos (by linarith) _)

private lemma example5Lam_posSpin (α β : ℝ) (n : ℕ) :
    example5Lam α β (posSpin n).1 = 4 * (α * (1 - α) ^ (n + 1)) := by
  rw [posSpin_val]
  dsimp only [example5Lam]
  split_ifs <;> [omega; skip; omega]
  have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
  rw [hto]
  ring

private lemma example5Lam_negSpin (α β : ℝ) (n : ℕ) :
    example5Lam α β (negSpin n).1 = 4 * (β * (1 - β) ^ (n + 1)) := by
  rw [negSpin_val]
  dsimp only [example5Lam]
  split_ifs <;> [omega; omega; skip]
  have hto : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
  rw [hto]
  ring

attribute [local irreducible] example5Lam

/-- **`Example 5` (`lines 803–840`).** For `k = 2` and geometric activities `example5Lam α β` with
`α, β ∈ (0, 1)` and `α + β = 2 / 3`:
1. `Λ = ∑_{j ∈ ℤ₀} λ_j = 4 ((1 - α) + (1 - β)) = 16 / 3 > 4 = Λ_cr(2)`;
2. the two non-equal cycle sums are `(A₀, B₀) = (1 / 3, 3)` and `(3, 1 / 3)`;
3. for `(1 / 3, 3)`, `z_n = α (1 - α)^n / 4`, `z_{-n} = β (1 - β)^n / 4` (`∑ z = 1 / 3`) and
   `\tilde{z}_n = 9 α (1 - α)^n / 4`, `\tilde{z}_{-n} = 9 β (1 - β)^n / 4` (`∑ \tilde{z} = 3`),
   and symmetrically for `(3, 1 / 3)`. -/
theorem example5_twoPeriodicSolutions {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hsum_ab : α + β = 2 / 3) :
    Summable (fun j : SpinNonzero ↦ example5Lam α β j.1) ∧
    (∑' j : SpinNonzero, example5Lam α β j.1) = 16 / 3 ∧
    hcCriticalActivity 2 < (∑' j : SpinNonzero, example5Lam α β j.1) ∧
    hcLowerFixedPoint 2 (16 / 3) = 1 / 3 ∧
    hcUpperFixedPoint 2 (16 / 3) = 3 ∧
    ∃ z ztilde : SpinNonzero → ℝ,
      IsTwoPeriodicBoundaryLawEq 2 (example5Lam α β) z ztilde ∧
      IsTwoPeriodicBoundaryLawEq 2 (example5Lam α β) ztilde z ∧
      (∀ n : ℕ, z (posSpin n) = α * (1 - α) ^ (n + 1) / 4) ∧
      (∀ n : ℕ, z (negSpin n) = β * (1 - β) ^ (n + 1) / 4) ∧
      (∀ n : ℕ, ztilde (posSpin n) = 9 * α * (1 - α) ^ (n + 1) / 4) ∧
      (∀ n : ℕ, ztilde (negSpin n) = 9 * β * (1 - β) ^ (n + 1) / 4) ∧
      (∑' j : SpinNonzero, z j) = 1 / 3 ∧
      (∑' j : SpinNonzero, ztilde j) = 3 := by
  have hpos_has : HasSum (fun n : ℕ ↦ example5Lam α β (posSpin n).1) (4 * (1 - α)) := by
    simpa only [example5Lam_posSpin] using (hasSum_geometric_shifted hα0 hα1).mul_left 4
  have hneg_has : HasSum (fun n : ℕ ↦ example5Lam α β (negSpin n).1) (4 * (1 - β)) := by
    simpa only [example5Lam_negSpin] using (hasSum_geometric_shifted hβ0 hβ1).mul_left 4
  have hsum : Summable (fun j : SpinNonzero ↦ example5Lam α β j.1) :=
    summable_spinNonzero_iff.mpr ⟨hpos_has.summable, hneg_has.summable⟩
  have htsum : (∑' j : SpinNonzero, example5Lam α β j.1) = 16 / 3 := by
    rw [tsum_spinNonzero_eq_add hpos_has.summable hneg_has.summable,
      hpos_has.tsum_eq, hneg_has.tsum_eq]
    linarith
  have hgt : hcCriticalActivity 2 < (∑' j : SpinNonzero, example5Lam α β j.1) := by
    rw [hcCriticalActivity_two, htsum]; norm_num
  have hroots : hcLowerFixedPoint 2 (16 / 3) = 1 / 3 ∧ hcUpperFixedPoint 2 (16 / 3) = 3 := by
    have hlow := hcLowerFixedPoint_two_eq (by norm_num : (4 : ℝ) < 16 / 3)
    have hupp := hcUpperFixedPoint_two_eq (by norm_num : (4 : ℝ) < 16 / 3)
    have hsqrt : Real.sqrt ((16 / 3 : ℝ) * (16 / 3 - 4)) = 8 / 3 := by
      rw [show (16 / 3 : ℝ) * (16 / 3 - 4) = (8 / 3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hlow hupp
    exact ⟨by linarith, by linarith⟩
  let z : SpinNonzero → ℝ := fun i ↦ example5Lam α β i.1 / (1 + (3 : ℝ)) ^ 2
  let ztilde : SpinNonzero → ℝ := fun i ↦ example5Lam α β i.1 / (1 + (1 / 3 : ℝ)) ^ 2
  have hsum_z : Summable z := hsum.div_const _
  have hsum_zt : Summable ztilde := hsum.div_const _
  have htsum_z : (∑' j : SpinNonzero, z j) = 1 / 3 := by
    dsimp only [z]; rw [tsum_div_const, htsum]; norm_num
  have htsum_zt : (∑' j : SpinNonzero, ztilde j) = 3 := by
    dsimp only [ztilde]; rw [tsum_div_const, htsum]; norm_num
  have hact := isNormalizedActivity_example5Lam hα0 hα1 hβ0 hβ1
  have hz_eq : IsTwoPeriodicBoundaryLawEq 2 (example5Lam α β) z ztilde := by
    rw [isTwoPeriodicBoundaryLawEq_iff_summable (by norm_num) (fun j ↦ hact.1 j.1)]
    refine ⟨fun i ↦ div_pos (hact.1 i.1) (by norm_num),
      fun i ↦ div_pos (hact.1 i.1) (by norm_num),
      hsum_z, hsum_zt, fun i ↦ by rw [htsum_zt], fun i ↦ by rw [htsum_z]⟩
  refine ⟨hsum, htsum, hgt, hroots.1, hroots.2, z, ztilde,
    hz_eq, isTwoPeriodicBoundaryLawEq_symm hz_eq,
    fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, htsum_z, htsum_zt⟩
  · dsimp only [z]
    rw [example5Lam_posSpin]
    ring
  · dsimp only [z]
    rw [example5Lam_negSpin]
    ring
  · dsimp only [ztilde]
    rw [example5Lam_posSpin]
    ring
  · dsimp only [ztilde]
    rw [example5Lam_negSpin]
    ring

/-! ### Unconditional non-vacuity witness for main theorems (`Theorem 1`, `Corollary 1`,
`Proposition 2`, `Theorem 2`, DLR compatibility) -/

/-- Unconditional non-degenerate joint-hypothesis witness verifying that the concrete Cayley tree
`cayleyGroupGraph 2` (`k = 2`, infinite non-abelian free product `ℤ/2 * ℤ/2 * ℤ/2`) together with
the subcritical activity `example1Lam` (`Λ = 9 / 8 ≤ 4 = Λ_cr(2)`) and the supercritical activity
`example4Lam` (`Λ = 9 / 2 > 4 = Λ_cr(2)`) simultaneously satisfy all standing hypotheses and yield
concrete probability measures, proper DLR compatibility, positive recurrence, and phase transition
in `Theorem 1`, `Corollary 1`, `Proposition 2`, and `Theorem 2`. -/
theorem main_theorems_nonvacuity_witness :
    Infinite (CayleyGroup 2) ∧
    IsCayleyTree 2 (cayleyGroupGraph 2) ∧
    (∃ μ₀ : MeasureTheory.Measure (CayleyGroup 2 → ℤ),
      MeasureTheory.IsProbabilityMeasure μ₀ ∧
      IsProperHCVolDLR (cayleyGroupGraph 2) isNormalizedActivity_example1Lam.1 μ₀ ∧
      ProbabilityTheory.IsSiteDLRCompatible
        (ProbabilityTheory.inducedSiteKernel
          (hcVolKernel (cayleyGroupGraph 2) isNormalizedActivity_example1Lam.1)) μ₀ ∧
      IsSubgroupInvariantMeasure (⊤ : Subgroup (CayleyGroup 2)) μ₀) ∧
    (∃ μ₀ μ₁ μ₂ : MeasureTheory.Measure (CayleyGroup 2 → ℤ),
      MeasureTheory.IsProbabilityMeasure μ₀ ∧
      MeasureTheory.IsProbabilityMeasure μ₁ ∧
      MeasureTheory.IsProbabilityMeasure μ₂ ∧
      ProbabilityTheory.IsVolDLRCompatible
        (hcVolKernel (cayleyGroupGraph 2) isNormalizedActivity_example4Lam.1) μ₀ ∧
      ProbabilityTheory.IsVolDLRCompatible
        (hcVolKernel (cayleyGroupGraph 2) isNormalizedActivity_example4Lam.1) μ₁ ∧
      ProbabilityTheory.IsVolDLRCompatible
        (hcVolKernel (cayleyGroupGraph 2) isNormalizedActivity_example4Lam.1) μ₂ ∧
      IsSubgroupInvariantMeasure (⊤ : Subgroup (CayleyGroup 2)) μ₀ ∧
      IsSubgroupInvariantMeasure (evenWordSubgroup 2) μ₁ ∧
      IsSubgroupInvariantMeasure (evenWordSubgroup 2) μ₂ ∧
      ¬ IsSubgroupInvariantMeasure (⊤ : Subgroup (CayleyGroup 2)) μ₁ ∧
      ¬ IsSubgroupInvariantMeasure (⊤ : Subgroup (CayleyGroup 2)) μ₂ ∧
      μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂) ∧
    (∀ x : ℤ,
      (tiMarkovKernel isNormalizedActivity_example1Lam
        (tiBoundaryLawNonzero_pos 2 example1Lam
          (fun j ↦ isNormalizedActivity_example1Lam.1 j.1) example1_tiSolution.1)
        (summable_mul_of_summable_nonneg
          (fun j ↦ (isNormalizedActivity_example1Lam.1 j.1).le)
          (fun j ↦ (tiBoundaryLawNonzero_pos 2 example1Lam
            (fun j ↦ isNormalizedActivity_example1Lam.1 j.1) example1_tiSolution.1 j).le)
          example1_tiSolution.1
          (summable_tiBoundaryLawNonzero 2 example1Lam
            (fun j ↦ isNormalizedActivity_example1Lam.1 j.1)
            example1_tiSolution.1))).IsPositiveRecurrent x) ∧
    (∃ z : SpinNonzero → ℝ, (∀ i, 0 < z i) ∧ Summable z ∧
      (∑' j : SpinNonzero, z j) ≠ 1 / ((2 : ℝ) - 1) ∧
      ∃! p : (SpinNonzero → ℝ) × (SpinNonzero → ℝ),
        (∀ i : SpinNonzero, 0 < p.1 i) ∧
        Summable p.1 ∧
        (∑' j : SpinNonzero, p.1 j) ≠ (∑' j : SpinNonzero, z j) ∧
        (∀ i : SpinNonzero, 0 < p.2 i) ∧
        IsTwoPeriodicBoundaryLawEq 2
          (fun i : ℤ ↦ if hi : i = 0 then 1 else p.2 ⟨i, hi⟩) z p.1) := by
  have hΓ : IsCayleyTree 2 (cayleyGroupGraph 2) := isCayleyTree_cayleyGroupGraph 2
  have hinf : Infinite (CayleyGroup 2) := hΓ.infinite (by norm_num)
  have h1 := example1_tiSolution
  have h4 := example4_twoPeriodicSolutions
  obtain ⟨l₀, hBL₀, hnorm_bl₀, hnorm₀, hti₀, hprob₀, _, hsite₀, _, _⟩ :=
    (theorem1_tiGibbsMeasure (by norm_num : 2 ≤ 2) hΓ isNormalizedActivity_example1Lam).1 h1.1
  have hprop₀ : IsProperHCVolDLR (cayleyGroupGraph 2) isNormalizedActivity_example1Lam.1
      (boundaryLawGibbsMeasure (by norm_num : 1 ≤ 2) hΓ isNormalizedActivity_example1Lam.1
        hBL₀ hnorm_bl₀ hnorm₀) :=
    isProperHCVolDLR_boundaryLawGibbsMeasure (by norm_num : 1 ≤ 2) hΓ
      isNormalizedActivity_example1Lam.1 hBL₀ hnorm_bl₀ hnorm₀
  have hinv_top₀ : IsSubgroupInvariantMeasure (⊤ : Subgroup (CayleyGroup 2))
      (boundaryLawGibbsMeasure (by norm_num : 1 ≤ 2) hΓ isNormalizedActivity_example1Lam.1
        hBL₀ hnorm_bl₀ hnorm₀) :=
    isSubgroupInvariantMeasure_boundaryLawGibbsMeasure (by norm_num : 1 ≤ 2) ⊤
      isNormalizedActivity_example1Lam.1 hBL₀ hnorm_bl₀ hnorm₀
      (fun y _ x u hxu i ↦ hti₀ (y * x) (y * u) x u
        (by
          obtain ⟨r, hr⟩ := cayleyGroupGraph_adj_iff.mp hxu
          exact cayleyGroupGraph_adj_iff.mpr ⟨r, by rw [hr, mul_assoc]⟩) hxu i)
  obtain ⟨_, hsup⟩ :=
    (theorem2_twoPeriodicGibbsMeasures (by norm_num : 2 ≤ 2) isNormalizedActivity_example4Lam).1
      h4.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hp0, hp1, hp2, hd0, _, hd1, _, hd2, _, htop0, _, hev1, hev2, hnt1, hnt2,
      ⟨hne01, hne02, hne12⟩, _⟩ := hsup h4.2.2.1
  have hcor1 :=
    (corollary1_tiSolution_positiveRecurrent 2 isNormalizedActivity_example1Lam h1.1).2.1
  obtain ⟨z, ztilde, hz_eq, _, _, _, _, _, htsum_z, _⟩ := h4.2.2.2.2.2
  have hsum_z : Summable z :=
    (lemma2_summable_of_isTwoPeriodicBoundaryLawEq (by norm_num : 2 ≤ 2)
      (fun j ↦ isNormalizedActivity_example4Lam.1 j.1) hz_eq).1
  have hne_crit : (∑' j : SpinNonzero, z j) ≠ 1 / ((2 : ℝ) - 1) := by
    rw [htsum_z]; norm_num
  exact ⟨hinf, hΓ,
    ⟨_, hprob₀, hprop₀, hsite₀, hinv_top₀⟩,
    ⟨_, _, _, hp0, hp1, hp2, hd0, hd1, hd2, htop0, hev1, hev2, hnt1, hnt2, hne01, hne02, hne12⟩,
    hcor1,
    ⟨z, hz_eq.1, hsum_z, hne_crit,
      proposition2_existsUnique_conjugate_twoPeriodic (by norm_num : 2 ≤ 2) hz_eq.1 hsum_z
        hne_crit⟩⟩

end Papers.arxiv_2205_02025

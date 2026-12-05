module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Stotsky, "Systematic Review of Newton-Schulz Iterations with Unified
   Factorizations : Integration in the Richardson Method and Application to Robust Failure
   Detection in Electrical Networks", arXiv:2208.04068 (2022-08-08),
   https://arxiv.org/abs/2208.04068. Copyright (c) 2022 Alexander Stotsky, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2208_04068.NewtonSchulz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Combined High-Order Newton-Schulz Iterations and Unified Factorizations

Formalization of Sections 2.4 and 3 of Alexander Stotsky, *Systematic Review of Newton-Schulz
Iterations with Unified Factorizations : Integration in the Richardson Method and Application to
Robust Failure Detection in Electrical Networks* (`arXiv:2208.04068 (2022-08-08)`,
`Review_Stotsky_1.tex`):

1. **Combined high-order Newton-Schulz iterations (Section 2.4)**:
   auxiliary Newton-Schulz sequence `Papers.arxiv_2208_04068.combinedAuxIter` (`L_k`), combined
   accelerated iteration `Papers.arxiv_2208_04068.combinedIter` (`G_k`), exact residual
   factorization
   `1 - combinedIter A m G₀ (k + 1) * A = (1 - combinedAuxIter A m G₀ (k + 1) * A) *
   (1 - combinedIter A m G₀ k * A) ^ m`, closed-form residual exponent
   `1 - combinedIter A m G₀ k * A = (1 - G₀ * A) ^ (k * m ^ (k + 1) + m ^ k)` for all `m, k`,
   reduction at `m = 1` to `Papers.arxiv_2208_04068.durandIter`, exponent dominance over
   `Papers.arxiv_2208_04068.hyperpowerIter`, and convergence over `ℝ` for `1 ≤ m`.
2. **Unified composite and successor factorizations (Section 3)**:
   composite factorization `hyperpowerStep A (w * (p + 1)) G` and successor factorization
   `hyperpowerStep A (w * (p + 1) + 1) G`, nested composition laws
   `hyperpowerStep_hyperpowerStep` and `hyperpowerRightStep_hyperpowerRightStep`, exact
   equivalence between `m` steps of second-order Newton-Schulz (`secondOrderStep`,
   `secondOrderRightStep`, `secondOrderIter`, `secondOrderRightIter`) and a single `2 ^ m`-th
   order hyperpower step (including `m = 3` at order `8`), and the concrete `6`-product
   factorizations of orders `8`, `9`, `10`, and `11`.
3. **Efficiency index and spectral-radius decay comparison (Section 3)**:
   `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex`, positivity and strict monotonicity
   properties, four-decimal enclosures for `n = 8, 9, 10, 11` with `n_p = 6`, exact spectral-radius
   power law `spectralRadius ℂ (T ^ m) = (spectralRadius ℂ T) ^ m` (`1 ≤ m`) and strict power decay
   for `0 < spectralRadius ℂ T < 1`, strictly faster residual spectral-radius contraction of order
   `11` over three second-order steps (order `8`), and a concrete non-commuting `Fin 2` witness.

## Main declarations

- **Combined Newton-Schulz iterations (Section 2.4)**:
  `Papers.arxiv_2208_04068.combinedAuxIter`,
  `Papers.arxiv_2208_04068.combinedAuxIter_def`,
  `Papers.arxiv_2208_04068.combinedAuxIter_zero`,
  `Papers.arxiv_2208_04068.combinedAuxIter_succ`,
  `Papers.arxiv_2208_04068.combinedAuxIter_zero_right`,
  `Papers.arxiv_2208_04068.combinedAuxIter_one`,
  `Papers.arxiv_2208_04068.combinedAuxIter_eq_hyperpowerIter`,
  `Papers.arxiv_2208_04068.one_sub_combinedAuxIter_mul`,
  `Papers.arxiv_2208_04068.one_sub_combinedAuxIter_succ_mul`,
  `Papers.arxiv_2208_04068.combinedIter`,
  `Papers.arxiv_2208_04068.combinedIter_def`,
  `Papers.arxiv_2208_04068.combinedIter_zero`,
  `Papers.arxiv_2208_04068.combinedIter_succ`,
  `Papers.arxiv_2208_04068.combinedIter_zero_right`,
  `Papers.arxiv_2208_04068.one_sub_combinedIter_succ_mul`,
  `Papers.arxiv_2208_04068.one_sub_combinedIter_mul`,
  `Papers.arxiv_2208_04068.combinedIter_one_eq_durandIter`,
  `Papers.arxiv_2208_04068.hyperpower_exponent_lt_combined_exponent`,
  `Papers.arxiv_2208_04068.tendsto_combinedIter_inv`.
- **Unified factorizations & second-order equivalence (Section 3)**:
  `Papers.arxiv_2208_04068.hyperpowerStep_mul_succ_eq_sum`,
  `Papers.arxiv_2208_04068.hyperpowerStep_mul_succ`,
  `Papers.arxiv_2208_04068.one_sub_hyperpowerStep_succ_mul_eq`,
  `Papers.arxiv_2208_04068.hyperpowerStep_hyperpowerStep`,
  `Papers.arxiv_2208_04068.hyperpowerRightStep_mul_succ`,
  `Papers.arxiv_2208_04068.hyperpowerRightStep_hyperpowerRightStep`,
  `Papers.arxiv_2208_04068.hyperpowerStep_succ`,
  `Papers.arxiv_2208_04068.hyperpowerStep_succ_eq_add`,
  `Papers.arxiv_2208_04068.hyperpowerStep_succ_mul_succ`,
  `Papers.arxiv_2208_04068.iterate_secondOrderStep_eq_hyperpowerStep`,
  `Papers.arxiv_2208_04068.secondOrderIter_eq_hyperpowerStep`,
  `Papers.arxiv_2208_04068.iterate_secondOrderRightStep_eq_hyperpowerRightStep`,
  `Papers.arxiv_2208_04068.secondOrderRightIter_eq_hyperpowerRightStep`,
  `Papers.arxiv_2208_04068.secondOrderIter_three_eq_hyperpowerStep_eight`,
  `Papers.arxiv_2208_04068.hyperpowerStep_eight_eq_sum`,
  `Papers.arxiv_2208_04068.hyperpowerStep_eight`,
  `Papers.arxiv_2208_04068.hyperpowerStep_nine_eq_sum`,
  `Papers.arxiv_2208_04068.hyperpowerStep_nine_eq_trinomial`,
  `Papers.arxiv_2208_04068.hyperpowerStep_nine`,
  `Papers.arxiv_2208_04068.hyperpowerStep_ten_eq_sum`,
  `Papers.arxiv_2208_04068.hyperpowerStep_ten_eq_poly`,
  `Papers.arxiv_2208_04068.hyperpowerStep_ten`,
  `Papers.arxiv_2208_04068.hyperpowerStep_eleven_eq_sum`,
  `Papers.arxiv_2208_04068.hyperpowerStep_eleven_eq_left_mul`,
  `Papers.arxiv_2208_04068.hyperpowerStep_eleven`.
- **Efficiency index, spectral-radius decay & witness (Section 3)**:
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_def`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_zero_products`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_one`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_pos`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_le_of_le_left`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_lt_of_lt_left`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_lt_of_lt_right`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_six_strictMono_8_9_10_11`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_eight_six_mem_Ioo`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_nine_six_mem_Ioo`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_ten_six_mem_Ioo`,
  `Papers.arxiv_2208_04068.hyperpowerEfficiencyIndex_eleven_six_mem_Ioo`,
  `Papers.arxiv_2208_04068.spectralRadius_pow`,
  `Papers.arxiv_2208_04068.spectralRadius_pow_strictAnti`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_hyperpowerStep_lt`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_hyperpowerStep_eleven_lt_eight`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_combinedIter_lt_hyperpowerIter`,
  `Papers.arxiv_2208_04068.exists_noncomm_combined_factorization_fin_two`.

## Source correspondence

- `Review_Stotsky_1.tex` (`arXiv:2208.04068 (2022-08-08)`):
  - Section 2.4 (, –, ,
    lines 361–389):
    `combinedAuxIter`, `combinedAuxIter_eq_hyperpowerIter`,
    `one_sub_combinedAuxIter_mul`, `one_sub_combinedAuxIter_succ_mul`,
    `combinedIter`, `one_sub_combinedIter_succ_mul`,
    `one_sub_combinedIter_mul`, `combinedIter_one_eq_durandIter`,
    `hyperpower_exponent_lt_combined_exponent`, `tendsto_combinedIter_inv`,
    `spectralRadius_one_sub_combinedIter_lt_hyperpowerIter`.
  - Section 3 (, , , , ,
    lines 401–418):
    `hyperpowerStep_mul_succ_eq_sum`, `hyperpowerStep_mul_succ`,
    `one_sub_hyperpowerStep_succ_mul_eq`, `hyperpowerStep_succ`,
    `hyperpowerStep_succ_mul_succ`.
  - Section 3 efficiency index (, lines 419–426, 432, 440, 446, 455):
    `hyperpowerEfficiencyIndex`, `hyperpowerEfficiencyIndex_six_strictMono_8_9_10_11`,
    `hyperpowerEfficiencyIndex_eight_six_mem_Ioo`,
    `hyperpowerEfficiencyIndex_nine_six_mem_Ioo`,
    `hyperpowerEfficiencyIndex_ten_six_mem_Ioo`,
    `hyperpowerEfficiencyIndex_eleven_six_mem_Ioo`.
  - Sections 3.1–3.4 (–, lines 427–455):
    `hyperpowerStep_eight_eq_sum`, `hyperpowerStep_eight`,
    `hyperpowerStep_nine_eq_sum`, `hyperpowerStep_nine_eq_trinomial`,
    `hyperpowerStep_nine`, `hyperpowerStep_ten_eq_sum`,
    `hyperpowerStep_ten_eq_poly`, `hyperpowerStep_ten`,
    `hyperpowerStep_eleven_eq_sum`, `hyperpowerStep_eleven_eq_left_mul`,
    `hyperpowerStep_eleven`.
  - Section 3 second-order equivalence and spectral decay comparison (lines 456–469):
    `iterate_secondOrderStep_eq_hyperpowerStep`, `secondOrderIter_eq_hyperpowerStep`,
    `iterate_secondOrderRightStep_eq_hyperpowerRightStep`,
    `secondOrderRightIter_eq_hyperpowerRightStep`,
    `secondOrderIter_three_eq_hyperpowerStep_eight`,
    `spectralRadius_pow`, `spectralRadius_pow_strictAnti`,
    `spectralRadius_one_sub_hyperpowerStep_lt`,
    `spectralRadius_one_sub_hyperpowerStep_eleven_lt_eight`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2208_04068

/-! ### Section 2.4: Combined high-order Newton-Schulz iterations -/

section CombinedRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Auxiliary order-`m` hyperpower sequence `L_k` used in the combined Newton-Schulz method,
starting at `L_0 = hyperpowerStep A m G₀` and updating via `L_{k+1} = hyperpowerStep A m L_k`. -/
def combinedAuxIter (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => hyperpowerStep A m G₀
  | k + 1 => hyperpowerStep A m (combinedAuxIter A m G₀ k)

/-- Definitional recurrence characterization of `Matrix.combinedAuxIter`. -/
theorem combinedAuxIter_def (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    combinedAuxIter A m G₀ k =
      match k with
      | 0 => hyperpowerStep A m G₀
      | j + 1 => hyperpowerStep A m (combinedAuxIter A m G₀ j) := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.combinedAuxIter`:
`combinedAuxIter A m G₀ 0 = hyperpowerStep A m G₀`. -/
@[simp, grind =] theorem combinedAuxIter_zero (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) :
    combinedAuxIter A m G₀ 0 = hyperpowerStep A m G₀ := rfl

/-- Inductive step of `Matrix.combinedAuxIter`:
`combinedAuxIter A m G₀ (k + 1) = hyperpowerStep A m (combinedAuxIter A m G₀ k)`. -/
@[simp, grind =] theorem combinedAuxIter_succ (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R)
    (k : ℕ) :
    combinedAuxIter A m G₀ (k + 1) = hyperpowerStep A m (combinedAuxIter A m G₀ k) := rfl

/-- Initializing `Matrix.combinedAuxIter` at `0` produces `0` at every step. -/
@[simp, grind =] theorem combinedAuxIter_zero_right (A : Matrix n n R) (m k : ℕ) :
    combinedAuxIter A m 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Order-`1` `Matrix.combinedAuxIter` stays constant at `G₀`. -/
@[simp, grind =] theorem combinedAuxIter_one (A G₀ : Matrix n n R) (k : ℕ) :
    combinedAuxIter A 1 G₀ k = G₀ := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Identification of `Matrix.combinedAuxIter` with shifted `Matrix.hyperpowerIter`:
`combinedAuxIter A m G₀ k = hyperpowerIter A m G₀ (k + 1)`. -/
theorem combinedAuxIter_eq_hyperpowerIter (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R)
    (k : ℕ) :
    combinedAuxIter A m G₀ k = hyperpowerIter A m G₀ (k + 1) := by
  induction k with
  | zero => rw [combinedAuxIter_zero, hyperpowerIter_succ, hyperpowerIter_zero]
  | succ k ih => rw [combinedAuxIter_succ, ih, ← hyperpowerIter_succ]

/-- Exact left-residual power law for `Matrix.combinedAuxIter`:
`1 - combinedAuxIter A m G₀ k * A = (1 - G₀ * A) ^ (m ^ (k + 1))`. -/
theorem one_sub_combinedAuxIter_mul (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    1 - combinedAuxIter A m G₀ k * A = (1 - G₀ * A) ^ (m ^ (k + 1)) := by
  rw [combinedAuxIter_eq_hyperpowerIter, one_sub_hyperpowerIter_mul]

/-- One-step residual relation for `Matrix.combinedAuxIter`:
`1 - combinedAuxIter A m G₀ (k + 1) * A = (1 - combinedAuxIter A m G₀ k * A) ^ m`. -/
theorem one_sub_combinedAuxIter_succ_mul (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    1 - combinedAuxIter A m G₀ (k + 1) * A = (1 - combinedAuxIter A m G₀ k * A) ^ m := by
  rw [combinedAuxIter_succ, one_sub_hyperpowerStep_mul]

/-- Combined order-`m` Newton-Schulz iteration starting at `G₀` and updating via
`G_{k+1} = L_{k+1} + (1 - L_{k+1} * A) * hyperpowerStep A m G_k`, where
`L = combinedAuxIter A m G₀`. -/
def combinedIter (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) : ℕ → Matrix n n R
  | 0 => G₀
  | k + 1 =>
    combinedAuxIter A m G₀ (k + 1) +
      (1 - combinedAuxIter A m G₀ (k + 1) * A) * hyperpowerStep A m (combinedIter A m G₀ k)

/-- Definitional recurrence characterization of `Matrix.combinedIter`. -/
theorem combinedIter_def (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    combinedIter A m G₀ k =
      match k with
      | 0 => G₀
      | j + 1 =>
        combinedAuxIter A m G₀ (j + 1) +
          (1 - combinedAuxIter A m G₀ (j + 1) * A) *
            hyperpowerStep A m (combinedIter A m G₀ j) := by
  cases k <;> rfl

/-- Initial iterate of `Matrix.combinedIter`: `combinedIter A m G₀ 0 = G₀`. -/
@[simp, grind =] theorem combinedIter_zero (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) :
    combinedIter A m G₀ 0 = G₀ := rfl

/-- Inductive step of `Matrix.combinedIter`. -/
@[simp, grind =] theorem combinedIter_succ (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    combinedIter A m G₀ (k + 1) =
      combinedAuxIter A m G₀ (k + 1) +
        (1 - combinedAuxIter A m G₀ (k + 1) * A) * hyperpowerStep A m (combinedIter A m G₀ k) :=
  rfl

/-- Initializing `Matrix.combinedIter` at `0` produces `0` at every step. -/
@[simp, grind =] theorem combinedIter_zero_right (A : Matrix n n R) (m k : ℕ) :
    combinedIter A m 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- One-step multiplicative left-residual relation for `Matrix.combinedIter`:
`1 - combinedIter A m G₀ (k + 1) * A =
(1 - combinedAuxIter A m G₀ (k + 1) * A) * (1 - combinedIter A m G₀ k * A) ^ m`. -/
theorem one_sub_combinedIter_succ_mul (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    1 - combinedIter A m G₀ (k + 1) * A =
      (1 - combinedAuxIter A m G₀ (k + 1) * A) * (1 - combinedIter A m G₀ k * A) ^ m := by
  rw [combinedIter_succ, Matrix.add_mul, Matrix.mul_assoc]
  have hstep : 1 - (combinedAuxIter A m G₀ (k + 1) * A +
      (1 - combinedAuxIter A m G₀ (k + 1) * A) *
        (hyperpowerStep A m (combinedIter A m G₀ k) * A)) =
      (1 - combinedAuxIter A m G₀ (k + 1) * A) *
        (1 - hyperpowerStep A m (combinedIter A m G₀ k) * A) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [hstep, one_sub_hyperpowerStep_mul]

/-- Closed-form left-residual power law for `Matrix.combinedIter` for all `m, k : ℕ`:
`1 - combinedIter A m G₀ k * A = (1 - G₀ * A) ^ (k * m ^ (k + 1) + m ^ k)`. -/
theorem one_sub_combinedIter_mul (A : Matrix n n R) (m : ℕ) (G₀ : Matrix n n R) (k : ℕ) :
    1 - combinedIter A m G₀ k * A = (1 - G₀ * A) ^ (k * m ^ (k + 1) + m ^ k) := by
  induction k with
  | zero =>
    rw [combinedIter_zero, zero_mul, zero_add, pow_zero, pow_one]
  | succ k ih =>
    rw [one_sub_combinedIter_succ_mul, one_sub_combinedAuxIter_mul, ih, ← pow_mul, ← pow_add]
    have hexp : m ^ (k + 1 + 1) + (k * m ^ (k + 1) + m ^ k) * m =
        (k + 1) * m ^ (k + 1 + 1) + m ^ (k + 1) := by
      simp only [pow_succ]
      ring
    rw [hexp]

/-- At order `m = 1`, `Matrix.combinedIter` coincides identically with `Matrix.durandIter`. -/
theorem combinedIter_one_eq_durandIter (A G₀ : Matrix n n R) (k : ℕ) :
    combinedIter A 1 G₀ k = durandIter A G₀ k := by
  induction k with
  | zero => rw [combinedIter_zero, durandIter_zero]
  | succ k ih =>
    rw [combinedIter_succ, durandIter_succ, combinedAuxIter_one, hyperpowerStep_one, ih, add_comm]

end CombinedRing

/-- For `1 ≤ m` and `1 ≤ k` (in particular for `2 ≤ m` and `1 ≤ k`), the combined iteration's
residual exponent strictly dominates the plain order-`m` hyperpower exponent:
`m ^ k < k * m ^ (k + 1) + m ^ k`. -/
theorem hyperpower_exponent_lt_combined_exponent {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    m ^ k < k * m ^ (k + 1) + m ^ k :=
  lt_add_of_pos_left _ (Nat.mul_pos hk (pow_pos hm _))

section CombinedConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Convergence of `Matrix.combinedIter` over `ℝ` for every order `1 ≤ m`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`combinedIter A m G₀` converges to `A⁻¹`. -/
theorem tendsto_combinedIter_inv {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧ Tendsto (combinedIter A m G₀) atTop (𝓝 A⁻¹) := by
  have hA : IsUnit A := (isUnit_of_spectralRadius_one_sub_mul_lt_one hrho).2
  refine ⟨hA, tendsto_of_one_sub_mul_tendsto_zero hA ?_⟩
  have hexp : Tendsto (fun k : ℕ ↦ k * m ^ (k + 1) + m ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun k hk ↦ le_trans hk (le_trans (Nat.le_mul_of_pos_right k (pow_pos hm _))
        (Nat.le_add_right _ _))⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - G₀ * A) ^ (k * m ^ (k + 1) + m ^ k)) atTop (𝓝 0) :=
    tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho hexp
  exact hpow.congr fun k ↦ (one_sub_combinedIter_mul A m G₀ k).symm

end CombinedConvergence

/-! ### Section 3: Unified factorizations and second-order equivalence -/

section UnifiedFactorization

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

private lemma sum_range_mul_succ {S : Type*} [Ring S] (x : S) (w p : ℕ) :
    ∑ k ∈ Finset.range (w * (p + 1)), x ^ k =
      (∑ j ∈ Finset.range w, x ^ ((p + 1) * j)) * ∑ d ∈ Finset.range (p + 1), x ^ d := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ, add_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_comm w (p + 1), pow_add]

private lemma sum_range_mul_succ_comm {S : Type*} [Ring S] (x : S) (w p : ℕ) :
    ∑ k ∈ Finset.range (w * (p + 1)), x ^ k =
      (∑ d ∈ Finset.range (p + 1), x ^ d) * ∑ j ∈ Finset.range w, x ^ ((p + 1) * j) := by
  rw [sum_range_mul_succ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← pow_add, add_comm, pow_add]

private lemma sum_range_succ_eq_one_add {S : Type*} [Ring S] (x : S) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), x ^ k = 1 + x * ∑ j ∈ Finset.range m, x ^ j := by
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [pow_succ']

/-- Expanded sum-product composite factorization of `Matrix.hyperpowerStep` for `n = w * (p + 1)`:
`hyperpowerStep A (w * (p + 1)) G =
(∑ j ∈ Finset.range w, (1 - G * A) ^ ((p + 1) * j)) *
(∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d) * G`. -/
theorem hyperpowerStep_mul_succ_eq_sum (A : Matrix n n R) (w p : ℕ) (G : Matrix n n R) :
    hyperpowerStep A (w * (p + 1)) G =
      (∑ j ∈ Finset.range w, (1 - G * A) ^ ((p + 1) * j)) *
        (∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d) * G := by
  rw [hyperpowerStep_def, sum_range_mul_succ]

/-- Composite factorization of `Matrix.hyperpowerStep` in terms of `hyperpowerStep A (p + 1) G`:
`hyperpowerStep A (w * (p + 1)) G =
(∑ j ∈ Finset.range w, ((1 - G * A) ^ (p + 1)) ^ j) * hyperpowerStep A (p + 1) G`. -/
theorem hyperpowerStep_mul_succ (A : Matrix n n R) (w p : ℕ) (G : Matrix n n R) :
    hyperpowerStep A (w * (p + 1)) G =
      (∑ j ∈ Finset.range w, ((1 - G * A) ^ (p + 1)) ^ j) * hyperpowerStep A (p + 1) G := by
  rw [hyperpowerStep_mul_succ_eq_sum, Matrix.mul_assoc, hyperpowerStep_def]
  simp_rw [← pow_mul]

/-- Exact inner-factor residual identity underlying the composite factorization:
`1 - hyperpowerStep A (p + 1) G * A =
1 - (∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d) * (1 - (1 - G * A))` and both equal
`(1 - G * A) ^ (p + 1)`. -/
theorem one_sub_hyperpowerStep_succ_mul_eq (A : Matrix n n R) (p : ℕ) (G : Matrix n n R) :
    1 - hyperpowerStep A (p + 1) G * A =
      1 - (∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d) * (1 - (1 - G * A)) ∧
      1 - (∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d) * (1 - (1 - G * A)) =
        (1 - G * A) ^ (p + 1) := by
  set F : Matrix n n R := 1 - G * A
  have hGA : G * A = 1 - F := (sub_sub_cancel 1 (G * A)).symm
  have h1 : 1 - hyperpowerStep A (p + 1) G * A =
      1 - (∑ d ∈ Finset.range (p + 1), F ^ d) * (1 - F) := by
    rw [hyperpowerStep_def, Matrix.mul_assoc]
    change 1 - (∑ d ∈ Finset.range (p + 1), F ^ d) * (G * A) = _
    rw [hGA]
  exact ⟨h1, h1.symm.trans (one_sub_hyperpowerStep_mul A (p + 1) G)⟩

/-- Nested composition of two left-residual hyperpower steps multiplies their orders:
`hyperpowerStep A a (hyperpowerStep A b G) = hyperpowerStep A (a * b) G`. -/
theorem hyperpowerStep_hyperpowerStep (A : Matrix n n R) (a b : ℕ) (G : Matrix n n R) :
    hyperpowerStep A a (hyperpowerStep A b G) = hyperpowerStep A (a * b) G := by
  cases b with
  | zero => simp
  | succ p => rw [hyperpowerStep_def, one_sub_hyperpowerStep_mul, ← hyperpowerStep_mul_succ]

/-- Composite factorization of `Matrix.hyperpowerRightStep` for `n = w * (p + 1)`:
`hyperpowerRightStep A (w * (p + 1)) G =
hyperpowerRightStep A (p + 1) G * ∑ j ∈ Finset.range w, ((1 - A * G) ^ (p + 1)) ^ j`. -/
theorem hyperpowerRightStep_mul_succ (A : Matrix n n R) (w p : ℕ) (G : Matrix n n R) :
    hyperpowerRightStep A (w * (p + 1)) G =
      hyperpowerRightStep A (p + 1) G * ∑ j ∈ Finset.range w, ((1 - A * G) ^ (p + 1)) ^ j := by
  rw [hyperpowerRightStep_def, hyperpowerRightStep_def, sum_range_mul_succ_comm, Matrix.mul_assoc]
  simp_rw [← pow_mul]

/-- Nested composition of two right-residual hyperpower steps multiplies their orders:
`hyperpowerRightStep A a (hyperpowerRightStep A b G) = hyperpowerRightStep A (a * b) G`. -/
theorem hyperpowerRightStep_hyperpowerRightStep (A : Matrix n n R) (a b : ℕ) (G : Matrix n n R) :
    hyperpowerRightStep A a (hyperpowerRightStep A b G) = hyperpowerRightStep A (a * b) G := by
  cases b with
  | zero => simp
  | succ p =>
    rw [hyperpowerRightStep_def, one_sub_mul_hyperpowerRightStep, ← hyperpowerRightStep_mul_succ]

/-- Successor factorization of `Matrix.hyperpowerStep`:
`hyperpowerStep A (m + 1) G = (1 + (1 - G * A) * ∑ j ∈ Finset.range m, (1 - G * A) ^ j) * G`. -/
theorem hyperpowerStep_succ (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    hyperpowerStep A (m + 1) G =
      (1 + (1 - G * A) * ∑ j ∈ Finset.range m, (1 - G * A) ^ j) * G := by
  rw [hyperpowerStep_def, sum_range_succ_eq_one_add]

/-- Additive recurrence form of `Matrix.hyperpowerStep_succ`:
`hyperpowerStep A (m + 1) G = G + (1 - G * A) * hyperpowerStep A m G`. -/
theorem hyperpowerStep_succ_eq_add (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    hyperpowerStep A (m + 1) G = G + (1 - G * A) * hyperpowerStep A m G := by
  rw [hyperpowerStep_succ, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hyperpowerStep_def]

/-- Successor-of-composite factorization for `n + 1 = w * (p + 1) + 1`:
`hyperpowerStep A (w * (p + 1) + 1) G =
(1 + (1 - G * A) * (∑ j ∈ Finset.range w, (1 - G * A) ^ ((p + 1) * j)) *
(∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d)) * G`. -/
theorem hyperpowerStep_succ_mul_succ (A : Matrix n n R) (w p : ℕ) (G : Matrix n n R) :
    hyperpowerStep A (w * (p + 1) + 1) G =
      (1 + (1 - G * A) * (∑ j ∈ Finset.range w, (1 - G * A) ^ ((p + 1) * j)) *
        (∑ d ∈ Finset.range (p + 1), (1 - G * A) ^ d)) * G := by
  rw [hyperpowerStep_succ, sum_range_mul_succ, ← Matrix.mul_assoc]

/-- Iterating the left-residual second-order Newton-Schulz step `m` times equals one
order-`2 ^ m` hyperpower step. -/
theorem iterate_secondOrderStep_eq_hyperpowerStep (A : Matrix n n R) (m : ℕ) (G : Matrix n n R) :
    (secondOrderStep A)^[m] G = hyperpowerStep A (2 ^ m) G := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← hyperpowerStep_two, hyperpowerStep_hyperpowerStep,
      mul_comm, ← pow_succ]

/-- The `m`-th iterate of `Matrix.secondOrderIter` equals one order-`2 ^ m` hyperpower step. -/
theorem secondOrderIter_eq_hyperpowerStep (A G₀ : Matrix n n R) (m : ℕ) :
    secondOrderIter A G₀ m = hyperpowerStep A (2 ^ m) G₀ := by
  have hiter : secondOrderIter A G₀ m = (secondOrderStep A)^[m] G₀ := by
    induction m with
    | zero => simp
    | succ m ih => rw [secondOrderIter_succ, ih, Function.iterate_succ_apply']
  rw [hiter, iterate_secondOrderStep_eq_hyperpowerStep]

/-- Iterating the right-residual second-order Newton-Schulz step `m` times equals one
order-`2 ^ m` right-residual hyperpower step. -/
theorem iterate_secondOrderRightStep_eq_hyperpowerRightStep (A : Matrix n n R) (m : ℕ)
    (G : Matrix n n R) :
    (secondOrderRightStep A)^[m] G = hyperpowerRightStep A (2 ^ m) G := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← hyperpowerRightStep_two,
      hyperpowerRightStep_hyperpowerRightStep, mul_comm, ← pow_succ]

/-- The `m`-th iterate of `Matrix.secondOrderRightIter` equals one order-`2 ^ m` right-residual
hyperpower step. -/
theorem secondOrderRightIter_eq_hyperpowerRightStep (A G₀ : Matrix n n R) (m : ℕ) :
    secondOrderRightIter A G₀ m = hyperpowerRightStep A (2 ^ m) G₀ := by
  have hiter : secondOrderRightIter A G₀ m = (secondOrderRightStep A)^[m] G₀ := by
    induction m with
    | zero => simp
    | succ m ih => rw [secondOrderRightIter_succ, ih, Function.iterate_succ_apply']
  rw [hiter, iterate_secondOrderRightStep_eq_hyperpowerRightStep]

/-- Three steps of second-order Newton-Schulz iteration coincide with one order-`8` hyperpower
step: `secondOrderIter A G₀ 3 = hyperpowerStep A 8 G₀`. -/
theorem secondOrderIter_three_eq_hyperpowerStep_eight (A G₀ : Matrix n n R) :
    secondOrderIter A G₀ 3 = hyperpowerStep A 8 G₀ := by
  simpa using secondOrderIter_eq_hyperpowerStep A G₀ 3

/-! #### Concrete factorizations for orders 8, 9, 10, and 11 (Sections 3.1–3.4) -/

private lemma sum_range_four_eq_mul {S : Type*} [Ring S] (x : S) :
    ∑ d ∈ Finset.range 4, x ^ d = (1 + x ^ 2) * (1 + x) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  noncomm_ring

private lemma prod_nine_eq_sum {S : Type*} [Ring S] (x : S) :
    (1 + (1 + x ^ 4) * (1 + x ^ 2) * (x + x ^ 2)) =
      (1 + x ^ 3 + x ^ 6) * (1 + x + x ^ 2) := by
  noncomm_ring

private lemma sum_range_five_even_eq {S : Type*} [Ring S] (x : S) :
    ∑ j ∈ Finset.range 5, x ^ (2 * j) = 1 + (x ^ 2 + x ^ 4) * (1 + x ^ 4) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul, pow_zero]
  noncomm_ring

/-- Sum-product composite factorization at order `n = 8 = 2 * (3 + 1)`:
`hyperpowerStep A 8 G =
(∑ j ∈ Finset.range 2, (1 - G * A) ^ (4 * j)) * (∑ d ∈ Finset.range 4, (1 - G * A) ^ d) * G`. -/
theorem hyperpowerStep_eight_eq_sum (A G : Matrix n n R) :
    hyperpowerStep A 8 G =
      (∑ j ∈ Finset.range 2, (1 - G * A) ^ (4 * j)) *
        (∑ d ∈ Finset.range 4, (1 - G * A) ^ d) * G :=
  hyperpowerStep_mul_succ_eq_sum A 2 3 G

/-- Concrete `6`-product order-`8` factorization:
`hyperpowerStep A 8 G = (1 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 2) * (1 + (1 - G * A)) * G`. -/
theorem hyperpowerStep_eight (A G : Matrix n n R) :
    hyperpowerStep A 8 G =
      (1 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 2) * (1 + (1 - G * A)) * G := by
  rw [hyperpowerStep_eight_eq_sum, sum_range_four_eq_mul, Finset.sum_range_succ,
    Finset.sum_range_one, mul_zero, mul_one, pow_zero]
  simp only [Matrix.mul_assoc]

/-- Sum-product composite factorization at order `n = 9 = 3 * (2 + 1)`:
`hyperpowerStep A 9 G =
(∑ j ∈ Finset.range 3, (1 - G * A) ^ (3 * j)) * (∑ d ∈ Finset.range 3, (1 - G * A) ^ d) * G`. -/
theorem hyperpowerStep_nine_eq_sum (A G : Matrix n n R) :
    hyperpowerStep A 9 G =
      (∑ j ∈ Finset.range 3, (1 - G * A) ^ (3 * j)) *
        (∑ d ∈ Finset.range 3, (1 - G * A) ^ d) * G :=
  hyperpowerStep_mul_succ_eq_sum A 3 2 G

/-- Trinomial composite factorization at order `n = 9`:
`hyperpowerStep A 9 G =
(1 + (1 - G * A) ^ 3 + (1 - G * A) ^ 6) * (1 + (1 - G * A) + (1 - G * A) ^ 2) * G`. -/
theorem hyperpowerStep_nine_eq_trinomial (A G : Matrix n n R) :
    hyperpowerStep A 9 G =
      (1 + (1 - G * A) ^ 3 + (1 - G * A) ^ 6) *
        (1 + (1 - G * A) + (1 - G * A) ^ 2) * G := by
  rw [hyperpowerStep_nine_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    pow_zero, pow_one]

/-- Concrete `6`-product order-`9` factorization:
`hyperpowerStep A 9 G =
(1 + (1 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 2) * ((1 - G * A) + (1 - G * A) ^ 2)) * G`. -/
theorem hyperpowerStep_nine (A G : Matrix n n R) :
    hyperpowerStep A 9 G =
      (1 + (1 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 2) *
        ((1 - G * A) + (1 - G * A) ^ 2)) * G := by
  rw [hyperpowerStep_nine_eq_trinomial, prod_nine_eq_sum]

/-- Sum-product composite factorization at order `n = 10 = 5 * (1 + 1)`:
`hyperpowerStep A 10 G =
(∑ j ∈ Finset.range 5, (1 - G * A) ^ (2 * j)) * (∑ d ∈ Finset.range 2, (1 - G * A) ^ d) * G`. -/
theorem hyperpowerStep_ten_eq_sum (A G : Matrix n n R) :
    hyperpowerStep A 10 G =
      (∑ j ∈ Finset.range 5, (1 - G * A) ^ (2 * j)) *
        (∑ d ∈ Finset.range 2, (1 - G * A) ^ d) * G :=
  hyperpowerStep_mul_succ_eq_sum A 5 1 G

/-- Expanded even-power polynomial factorization at order `n = 10`:
`hyperpowerStep A 10 G =
(1 + F ^ 2 + F ^ 4 + F ^ 6 + F ^ 8) * (1 + F) * G` with `F = 1 - G * A`. -/
theorem hyperpowerStep_ten_eq_poly (A G : Matrix n n R) :
    hyperpowerStep A 10 G =
      (1 + (1 - G * A) ^ 2 + (1 - G * A) ^ 4 + (1 - G * A) ^ 6 + (1 - G * A) ^ 8) *
        (1 + (1 - G * A)) * G := by
  rw [hyperpowerStep_ten_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    pow_zero, pow_one]

/-- Concrete `6`-product order-`10` factorization:
`hyperpowerStep A 10 G =
(1 + ((1 - G * A) ^ 2 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 4)) * (1 + (1 - G * A)) * G`. -/
theorem hyperpowerStep_ten (A G : Matrix n n R) :
    hyperpowerStep A 10 G =
      (1 + ((1 - G * A) ^ 2 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 4)) *
        (1 + (1 - G * A)) * G := by
  rw [hyperpowerStep_ten_eq_sum, sum_range_five_even_eq, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

/-- Sum-product successor-of-composite factorization at order `n = 11 = 5 * (1 + 1) + 1`:
`hyperpowerStep A 11 G =
(1 + (1 - G * A) * (∑ j ∈ Finset.range 5, (1 - G * A) ^ (2 * j)) *
(∑ d ∈ Finset.range 2, (1 - G * A) ^ d)) * G`. -/
theorem hyperpowerStep_eleven_eq_sum (A G : Matrix n n R) :
    hyperpowerStep A 11 G =
      (1 + (1 - G * A) * (∑ j ∈ Finset.range 5, (1 - G * A) ^ (2 * j)) *
        (∑ d ∈ Finset.range 2, (1 - G * A) ^ d)) * G :=
  hyperpowerStep_succ_mul_succ A 5 1 G

/-- Left-factored `6`-product form of order-`11` `Matrix.hyperpowerStep`:
`hyperpowerStep A 11 G =
(1 + F * (1 + (F ^ 2 + F ^ 4) * (1 + F ^ 4)) * (1 + F)) * G` with `F = 1 - G * A`. -/
theorem hyperpowerStep_eleven_eq_left_mul (A G : Matrix n n R) :
    hyperpowerStep A 11 G =
      (1 + (1 - G * A) * (1 + ((1 - G * A) ^ 2 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 4)) *
        (1 + (1 - G * A))) * G := by
  rw [hyperpowerStep_eleven_eq_sum, sum_range_five_even_eq, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

/-- Concrete `6`-product order-`11` factorization:
`hyperpowerStep A 11 G =
(1 + (1 + (F ^ 2 + F ^ 4) * (1 + F ^ 4)) * (F + F ^ 2)) * G` with `F = 1 - G * A`. -/
theorem hyperpowerStep_eleven (A G : Matrix n n R) :
    hyperpowerStep A 11 G =
      (1 + (1 + ((1 - G * A) ^ 2 + (1 - G * A) ^ 4) * (1 + (1 - G * A) ^ 4)) *
        ((1 - G * A) + (1 - G * A) ^ 2)) * G := by
  rw [hyperpowerStep_eleven_eq_left_mul]
  congr 1
  noncomm_ring

end UnifiedFactorization

/-! ### Section 3: Efficiency index -/

section EfficiencyIndex

/-- Efficiency index `EI = n ^ (1 / n_p)` of an order-`n` hyperpower factorization using `n_p`
matrix multiplications per cycle (totalized to `1` when `n_p = 0`). -/
noncomputable def hyperpowerEfficiencyIndex (n n_p : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / (n_p : ℝ))

/-- Definitional expansion of `Matrix.hyperpowerEfficiencyIndex`. -/
theorem hyperpowerEfficiencyIndex_def (n n_p : ℕ) :
    hyperpowerEfficiencyIndex n n_p = (n : ℝ) ^ (1 / (n_p : ℝ)) := rfl

/-- Totalized value at `n_p = 0` matrix products: `hyperpowerEfficiencyIndex n 0 = 1`. -/
@[simp, grind =] theorem hyperpowerEfficiencyIndex_zero_products (n : ℕ) :
    hyperpowerEfficiencyIndex n 0 = 1 := by
  simp [hyperpowerEfficiencyIndex_def]

/-- Order-`1` efficiency index equals `1` for every product count `n_p`. -/
@[simp, grind =] theorem hyperpowerEfficiencyIndex_one (n_p : ℕ) :
    hyperpowerEfficiencyIndex 1 n_p = 1 := by
  simp [hyperpowerEfficiencyIndex_def]

/-- Strict positivity of `Matrix.hyperpowerEfficiencyIndex` for positive order `0 < n`. -/
theorem hyperpowerEfficiencyIndex_pos {n n_p : ℕ} (hn : 0 < n) :
    0 < hyperpowerEfficiencyIndex n n_p := by
  rw [hyperpowerEfficiencyIndex_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

/-- Weak monotonicity of `Matrix.hyperpowerEfficiencyIndex` in the order `n`. -/
theorem hyperpowerEfficiencyIndex_le_of_le_left {a b : ℕ} (hab : a ≤ b) (n_p : ℕ) :
    hyperpowerEfficiencyIndex a n_p ≤ hyperpowerEfficiencyIndex b n_p := by
  rw [hyperpowerEfficiencyIndex_def, hyperpowerEfficiencyIndex_def]
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by positivity)

/-- Strict monotonicity of `Matrix.hyperpowerEfficiencyIndex` in the order `n` for `0 < n_p`. -/
theorem hyperpowerEfficiencyIndex_lt_of_lt_left {a b n_p : ℕ} (hn : 0 < n_p) (hab : a < b) :
    hyperpowerEfficiencyIndex a n_p < hyperpowerEfficiencyIndex b n_p := by
  rw [hyperpowerEfficiencyIndex_def, hyperpowerEfficiencyIndex_def]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg a) (Nat.cast_lt.mpr hab)
    (one_div_pos.mpr (Nat.cast_pos.mpr hn))

/-- Strict anti-monotonicity of `Matrix.hyperpowerEfficiencyIndex` in the product count `n_p`
when `1 < n` and `0 < p₁ < p₂`. -/
theorem hyperpowerEfficiencyIndex_lt_of_lt_right {n p₁ p₂ : ℕ} (hn : 1 < n) (hp₁ : 0 < p₁)
    (hp : p₁ < p₂) :
    hyperpowerEfficiencyIndex n p₂ < hyperpowerEfficiencyIndex n p₁ := by
  rw [hyperpowerEfficiencyIndex_def, hyperpowerEfficiencyIndex_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.mpr hn)
    (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hp₁) (Nat.cast_lt.mpr hp))

/-- Strictly increasing efficiency index across orders `8 < 9 < 10 < 11` with `n_p = 6` matrix
products per cycle. -/
theorem hyperpowerEfficiencyIndex_six_strictMono_8_9_10_11 :
    hyperpowerEfficiencyIndex 8 6 < hyperpowerEfficiencyIndex 9 6 ∧
      hyperpowerEfficiencyIndex 9 6 < hyperpowerEfficiencyIndex 10 6 ∧
      hyperpowerEfficiencyIndex 10 6 < hyperpowerEfficiencyIndex 11 6 :=
  ⟨hyperpowerEfficiencyIndex_lt_of_lt_left (by decide) (by decide),
    hyperpowerEfficiencyIndex_lt_of_lt_left (by decide) (by decide),
    hyperpowerEfficiencyIndex_lt_of_lt_left (by decide) (by decide)⟩

private lemma hyperpowerEfficiencyIndex_mem_Ioo {n n_p : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hnp : 0 < n_p) (hlo : a ^ n_p < (n : ℝ)) (hhi : (n : ℝ) < b ^ n_p) :
    hyperpowerEfficiencyIndex n n_p ∈ Set.Ioo a b := by
  have hnp_ne : n_p ≠ 0 := hnp.ne'
  have hexp_pos : 0 < (1 : ℝ) / (n_p : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hnp)
  rw [hyperpowerEfficiencyIndex_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hpow := Real.rpow_lt_rpow (pow_nonneg ha n_p) hlo hexp_pos
    rwa [one_div, Real.pow_rpow_inv_natCast ha hnp_ne, ← one_div] at hpow
  · have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg n) hhi hexp_pos
    rwa [one_div, Real.pow_rpow_inv_natCast hb hnp_ne, ← one_div] at hpow

/-- Four-decimal enclosure for the `n = 8, n_p = 6` efficiency index:
`8 ^ (1 / 6) ∈ (1.4142, 1.4143)`. -/
theorem hyperpowerEfficiencyIndex_eight_six_mem_Ioo :
    hyperpowerEfficiencyIndex 8 6 ∈ Set.Ioo (1.4142 : ℝ) 1.4143 :=
  hyperpowerEfficiencyIndex_mem_Ioo (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

/-- Four-decimal enclosure for the `n = 9, n_p = 6` efficiency index:
`9 ^ (1 / 6) ∈ (1.4422, 1.44225)`. -/
theorem hyperpowerEfficiencyIndex_nine_six_mem_Ioo :
    hyperpowerEfficiencyIndex 9 6 ∈ Set.Ioo (1.4422 : ℝ) 1.44225 :=
  hyperpowerEfficiencyIndex_mem_Ioo (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

/-- Four-decimal enclosure for the `n = 10, n_p = 6` efficiency index:
`10 ^ (1 / 6) ∈ (1.46775, 1.4678)`. -/
theorem hyperpowerEfficiencyIndex_ten_six_mem_Ioo :
    hyperpowerEfficiencyIndex 10 6 ∈ Set.Ioo (1.46775 : ℝ) 1.4678 :=
  hyperpowerEfficiencyIndex_mem_Ioo (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

/-- Four-decimal enclosure for the `n = 11, n_p = 6` efficiency index:
`11 ^ (1 / 6) ∈ (1.4913, 1.49135)`. -/
theorem hyperpowerEfficiencyIndex_eleven_six_mem_Ioo :
    hyperpowerEfficiencyIndex 11 6 ∈ Set.Ioo (1.4913 : ℝ) 1.49135 :=
  hyperpowerEfficiencyIndex_mem_Ioo (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num)

end EfficiencyIndex

/-! ### Section 3: Spectral-radius decay comparison (`n = 11` vs `n = 8`) -/

section SpectralRadiusDecay

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact spectral-radius power law for complex square matrices when `1 ≤ m`:
`spectralRadius ℂ (T ^ m) = (spectralRadius ℂ T) ^ m`. -/
theorem spectralRadius_pow (T : Matrix n n ℂ) {m : ℕ} (hm : 1 ≤ m) :
    spectralRadius ℂ (T ^ m) = (spectralRadius ℂ T) ^ m := by
  refine le_antisymm ?_ (spectrum.spectralRadius_pow_le T m (Nat.one_le_iff_ne_zero.mp hm))
  have hspec : spectrum ℂ (T ^ m) = (· ^ m) '' spectrum ℂ T :=
    spectrum.map_pow_of_pos T (Nat.succ_le_iff.mp hm)
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun y hy ↦ ?_
  rw [hspec] at hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [nnNorm_pow, ENNReal.coe_pow, spectralRadius_eq_of_unital]
  exact pow_le_pow_left'
    (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) x hx) m

/-- Strict spectral-radius decay under increasing positive integer powers when
`0 < spectralRadius ℂ T < 1`. -/
theorem spectralRadius_pow_strictAnti {T : Matrix n n ℂ}
    (hpos : 0 < spectralRadius ℂ T) (hlt : spectralRadius ℂ T < 1)
    {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    spectralRadius ℂ (T ^ k) < spectralRadius ℂ (T ^ m) := by
  rw [spectralRadius_pow T (le_trans hm hmk.le), spectralRadius_pow T hm]
  obtain ⟨r, hr⟩ : ∃ r : NNReal, (r : ℝ≥0∞) = spectralRadius ℂ T :=
    ⟨(spectralRadius ℂ T).toNNReal, ENNReal.coe_toNNReal hlt.ne_top⟩
  rw [← hr] at hpos hlt ⊢
  rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ENNReal.coe_lt_coe]
  exact pow_lt_pow_right_of_lt_one₀ (ENNReal.coe_pos.mp hpos) (ENNReal.coe_lt_coe.mp hlt) hmk

/-- Strictly faster residual spectral-radius contraction of order `k` over order `m`
(`1 ≤ m < k`) whenever `0 < spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) < 1`. -/
theorem spectralRadius_one_sub_hyperpowerStep_lt {A G : Matrix n n ℝ}
    (hpos : 0 < spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom))
    (hlt : spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) < 1)
    {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k) :
    spectralRadius ℂ ((1 - hyperpowerStep A k G * A).map Complex.ofRealHom) <
      spectralRadius ℂ ((1 - hyperpowerStep A m G * A).map Complex.ofRealHom) := by
  rw [one_sub_hyperpowerStep_mul, one_sub_hyperpowerStep_mul]
  have hmap : ∀ r : ℕ, ((1 - G * A) ^ r).map Complex.ofRealHom =
      ((1 - G * A).map Complex.ofRealHom) ^ r := fun r ↦
    map_pow Complex.ofRealHom.mapMatrix (1 - G * A) r
  rw [hmap k, hmap m]
  exact spectralRadius_pow_strictAnti hpos hlt hm hmk

/-- Order-`11` `Matrix.hyperpowerStep` achieves strictly smaller residual spectral radius than
three steps of second-order Newton-Schulz (`secondOrderIter A G 3 = hyperpowerStep A 8 G`)
whenever `0 < spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) < 1`. -/
theorem spectralRadius_one_sub_hyperpowerStep_eleven_lt_eight {A G : Matrix n n ℝ}
    (hpos : 0 < spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom))
    (hlt : spectralRadius ℂ ((1 - G * A).map Complex.ofRealHom) < 1) :
    spectralRadius ℂ ((1 - hyperpowerStep A 11 G * A).map Complex.ofRealHom) <
      spectralRadius ℂ ((1 - secondOrderIter A G 3 * A).map Complex.ofRealHom) := by
  rw [secondOrderIter_three_eq_hyperpowerStep_eight]
  exact spectralRadius_one_sub_hyperpowerStep_lt hpos hlt (by decide) (by decide)

/-- For `1 ≤ m` and `1 ≤ k`, `Matrix.combinedIter` achieves strictly smaller residual spectral
radius than `Matrix.hyperpowerIter` at step `k` whenever
`0 < spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`. -/
theorem spectralRadius_one_sub_combinedIter_lt_hyperpowerIter {A G₀ : Matrix n n ℝ}
    (hpos : 0 < spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom))
    (hlt : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    spectralRadius ℂ ((1 - combinedIter A m G₀ k * A).map Complex.ofRealHom) <
      spectralRadius ℂ ((1 - hyperpowerIter A m G₀ k * A).map Complex.ofRealHom) := by
  rw [one_sub_combinedIter_mul, one_sub_hyperpowerIter_mul]
  have hmap : ∀ r : ℕ, ((1 - G₀ * A) ^ r).map Complex.ofRealHom =
      ((1 - G₀ * A).map Complex.ofRealHom) ^ r := fun r ↦
    map_pow Complex.ofRealHom.mapMatrix (1 - G₀ * A) r
  rw [hmap, hmap]
  exact spectralRadius_pow_strictAnti hpos hlt (one_le_pow₀ hm)
    (hyperpower_exponent_lt_combined_exponent hm hk)

end SpectralRadiusDecay

/-! ### Non-commuting concrete `Fin 2` witness -/

section Witness

private lemma spectralRadius_upperTri_fin_two_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h10 : M 1 0 = 0) (h00 : |M 0 0| < 1) (h11 : |M 1 1| < 1) :
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 := by
  rw [show M.map Complex.ofRealHom = M.map Complex.ofReal from rfl,
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro μ v hv hMv
  have h0 : (M 0 0 : ℂ) * v 0 + (M 0 1 : ℂ) * v 1 = μ * v 0 := by
    have hr := congrFun hMv 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using hr
  have h1 : (M 1 1 : ℂ) * v 1 = μ * v 1 := by
    have hr := congrFun hMv 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, h10] using hr
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro hzero
      apply hv
      ext i
      fin_cases i <;> simp [hzero, hv1]
    rw [hv1, mul_zero, add_zero] at h0
    have hμ : μ = (M 0 0 : ℂ) := mul_right_cancel₀ hv0 h0.symm
    rw [hμ, Complex.norm_real]
    exact h00
  · have hμ : μ = (M 1 1 : ℂ) := mul_right_cancel₀ hv1 h1.symm
    rw [hμ, Complex.norm_real]
    exact h11

/-- **Concrete non-commuting `Fin 2` witness**: for `A = [[2, 1], [0, 1]]` and
`G₀ = [[1 / 4, 1], [0, 1 / 2]]`, we have `G₀ * A ≠ A * G₀`, `0 < ρ(1 - G₀ * A) < 1`,
`IsUnit A`, `combinedIter A 2 G₀` and `combinedIter A 3 G₀` converge to `A⁻¹`,
`secondOrderIter A G₀ 3 = hyperpowerStep A 8 G₀`, `hyperpowerStep A 11 G₀` matches its
`6`-product factorization, and the residual spectral radius drops from order `8` to order `11`. -/
theorem exists_noncomm_combined_factorization_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 / 4 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2
    G₀ * A ≠ A * G₀ ∧
      0 < spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) ∧
      spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 ∧
      IsUnit A ∧
      Tendsto (combinedIter A 2 G₀) atTop (𝓝 A⁻¹) ∧
      Tendsto (combinedIter A 3 G₀) atTop (𝓝 A⁻¹) ∧
      secondOrderIter A G₀ 3 = hyperpowerStep A 8 G₀ ∧
      hyperpowerStep A 11 G₀ =
        (1 + (1 + ((1 - G₀ * A) ^ 2 + (1 - G₀ * A) ^ 4) * (1 + (1 - G₀ * A) ^ 4)) *
          ((1 - G₀ * A) + (1 - G₀ * A) ^ 2)) * G₀ ∧
      spectralRadius ℂ ((1 - hyperpowerStep A 11 G₀ * A).map Complex.ofRealHom) <
        spectralRadius ℂ ((1 - secondOrderIter A G₀ 3 * A).map Complex.ofRealHom) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  set G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 / 4 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 / 2
  have hne : G₀ * A ≠ A * G₀ := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [A, G₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hrhoPos : 0 < spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) := by
    let v : Fin 2 → ℂ := fun i ↦ match i with | 0 => 1 | 1 => 0
    have hv : v ≠ 0 := by
      intro hzero
      have h0 := congrFun hzero 0
      simp [v] at h0
    have hmul : ((1 - G₀ * A).map Complex.ofRealHom) *ᵥ v = ((1 / 2 : ℝ) : ℂ) • v := by
      ext i
      fin_cases i
      · simp [v, A, G₀, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
        norm_num
      · simp [v, A, G₀, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    have hmem : ((1 / 2 : ℝ) : ℂ) ∈ spectrum ℂ ((1 - G₀ * A).map Complex.ofRealHom) :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hmul⟩
    have hle : (‖((1 / 2 : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤
        spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂
        (f := fun k (_ : k ∈ spectrum ℂ ((1 - G₀ * A).map Complex.ofRealHom)) ↦ (‖k‖₊ : ℝ≥0∞))
        ((1 / 2 : ℝ) : ℂ) hmem
    have hnormPos : (0 : ℝ≥0∞) < (‖((1 / 2 : ℝ) : ℂ)‖₊ : ℝ≥0∞) := by
      simp
    exact lt_of_lt_of_le hnormPos hle
  have hrhoLt : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1 := by
    refine spectralRadius_upperTri_fin_two_lt_one ?_ ?_ ?_
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
      norm_num
    · rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, G₀]
      norm_num
  have hc2 := tendsto_combinedIter_inv (by decide : 1 ≤ 2) hrhoLt
  have hc3 := tendsto_combinedIter_inv (by decide : 1 ≤ 3) hrhoLt
  exact ⟨hne, hrhoPos, hrhoLt, hc2.1, hc2.2, hc3.2,
    secondOrderIter_three_eq_hyperpowerStep_eight A G₀,
    hyperpowerStep_eleven A G₀,
    spectralRadius_one_sub_hyperpowerStep_eleven_lt_eight hrhoPos hrhoLt⟩

end Witness

end Papers.arxiv_2208_04068

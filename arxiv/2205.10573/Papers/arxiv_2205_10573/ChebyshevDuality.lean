module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import Papers.arxiv_2205_10573.FourierDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev--Lobatto Duality, Aliasing, Smoothness Compression, and Lossless Calculus

Continuous and discrete Chebyshev foundations of Spectral Neural Operators on `[-1, 1]` from
V. Fanaskov and I. Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`):

1. **Chebyshev--Lobatto grid, aliasing & discrete orthogonality**: `(n + 1)`-point grid
   `chebyshevGrid n k = \cos(k \pi / n)` (`k = 0, \dots, n`), reversed-index identification with
   `Polynomial.Chebyshev.cglNode`, positive-shift (`2 q n + m`) and reflected (`2 q n - m`)
   Chebyshev aliasing, trapezoidal endpoint weights `lobattoWeight`, and discrete orthogonality
   `sum_lobattoWeight_mul_eval_T_chebyshevGrid`.
2. **DCT-I analysis/synthesis duality**: explicit DCT-I coefficient transform `dct1Coeff`,
   pointwise inversion `dct1Coeff_sum_eval_T`, `(n + 1)`-dimensional linear isomorphism `dct1Equiv`,
   and exact bridges to finite expansions `chebyshevSeries (Finset.range (n + 1))`.
3. **Continuous `L^2([-1, 1], (1 - x^2)^{-1/2} dx)` coefficients & `O(n^{-m})` compression**:
   continuous Chebyshev coefficients `chebyshevCoeff`, exact recovery on `chebyshevSeries`, and
   `O(n^{-m})` spectral decay `abs_chebyshevCoeff_le_of_contDiff` via cosine pullback to
   `intervalFourierCoeff`.
4. **Lossless Chebyshev calculus & sharpness witness**: product linearization
   `two_mul_eval_T_mul_eval_T`, definite integration `integral_eval_T_neg_one_one` over `[-1, 1]`,
   and the `n = 2` (`3`-point grid `[1, 0, -1]`) DCT-I inversion and aliasing witness
   `dct1_three_point_and_aliasing_witness`.

## Main declarations

* `chebyshevGrid`, `chebyshevGrid_def`, `chebyshevGrid_apply`, `chebyshevGrid_of_one_le`,
  `chebyshevGrid_mem_Icc`, `chebyshevGrid_eq_cglNode_rev`, `eval_T_chebyshevGrid`,
  `eval_T_alias_add_chebyshevGrid`, `eval_T_alias_sub_chebyshevGrid`.
* `lobattoWeight`, `lobattoWeight_def`, `lobattoWeight_apply`,
  `sum_lobattoWeight_mul_eval_T_chebyshevGrid`.
* `dct1Coeff`, `dct1Coeff_def`, `dct1Coeff_apply`, `dct1Coeff_sum_eval_T`, `dct1Equiv`,
  `dct1Equiv_apply`, `dct1Equiv_symm_apply`, `dct1Equiv_apply_eq_chebyshevSeries`,
  `dct1Equiv_symm_chebyshevSeries`.
* `chebyshevCoeff`, `chebyshevCoeff_def`, `chebyshevCoeff_apply`, `chebyshevCoeff_chebyshevSeries`,
  `abs_chebyshevCoeff_le_of_contDiff`.
* `two_mul_eval_T_mul_eval_T`, `integral_eval_T_neg_one_one`,
  `dct1_three_point_and_aliasing_witness`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 1 (Introduction), Section 2
  (Chebyshev and trigonometric polynomials, including lossless product and integration on
  `main.tex` line 129 citing Mason--Handscomb Equations (2.43) and (2.49)), and Section 3.1
  (Activation functions and aliasing).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10573

open Polynomial.Chebyshev Polynomial MeasureTheory intervalIntegral

/-! ### Section 1: Chebyshev--Lobatto Grid, Chebyshev Aliasing, and Discrete Orthogonality -/

/-- The `(n + 1)`-point Chebyshev--Lobatto grid `x_k = \cos(k \pi / n)` (`k = 0, \dots, n`)
ordered from `1` down to `-1`, totalized to `1` when `n = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def chebyshevGrid (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  if n = 0 then 1 else Real.cos ((k : ℝ) * Real.pi / (n : ℝ))

/-- Definitional unfolding of `chebyshevGrid`. -/
theorem chebyshevGrid_def (n : ℕ) : chebyshevGrid n =
    fun k : Fin (n + 1) ↦ if n = 0 then 1 else Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by rfl

/-- Pointwise evaluation of `chebyshevGrid`. -/
@[simp, grind =] theorem chebyshevGrid_apply (n : ℕ) (k : Fin (n + 1)) :
    chebyshevGrid n k = if n = 0 then 1 else Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by rfl

/-- Cosine formula for `chebyshevGrid n k` when `1 ≤ n`. -/
theorem chebyshevGrid_of_one_le {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    chebyshevGrid n k = Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by simp [show n ≠ 0 by omega]

/-- Every node of `chebyshevGrid n` lies in `[-1, 1]`. -/
theorem chebyshevGrid_mem_Icc (n : ℕ) (k : Fin (n + 1)) :
    chebyshevGrid n k ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp only [chebyshevGrid_apply, hn, ↓reduceIte]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Reversed-index bridge between `chebyshevGrid n` and `cglNode (n + 1)` for `1 ≤ n`. -/
theorem chebyshevGrid_eq_cglNode_rev {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    chebyshevGrid n k = cglNode (n + 1) k.rev := by
  rw [cglNode_rev, cglNode_of_two_le (by omega), neg_neg, chebyshevGrid_of_one_le hn,
    show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, div_mul_eq_mul_div]

/-- Trigonometric evaluation of `T ℝ m` at `chebyshevGrid n k` (`1 ≤ n`). -/
theorem eval_T_chebyshevGrid {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (k : Fin (n + 1)) :
    (T ℝ m).eval (chebyshevGrid n k) = Real.cos ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  rw [chebyshevGrid_of_one_le hn, T_real_cos]; congr 1; push_cast; ring

/-- Exact positive-shift Chebyshev aliasing on `(n + 1)`-point `chebyshevGrid` (`1 ≤ n`). -/
theorem eval_T_alias_add_chebyshevGrid {n : ℕ} (hn : 1 ≤ n) (q m : ℕ) (k : Fin (n + 1)) :
    (T ℝ (2 * q * n + m : ℕ)).eval (chebyshevGrid n k) = (T ℝ m).eval (chebyshevGrid n k) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eval_T_chebyshevGrid hn, eval_T_chebyshevGrid hn,
    show ((2 * q * n + m : ℕ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) =
      (m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) + ((q * (k : ℕ) : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; field_simp [hnR]; ring, Real.cos_add_nat_mul_two_pi]

/-- Exact reflected Chebyshev aliasing on `(n + 1)`-point `chebyshevGrid` (`1 ≤ n`,
`m ≤ 2 * q * n`). -/
theorem eval_T_alias_sub_chebyshevGrid {n : ℕ} (hn : 1 ≤ n) {q m : ℕ} (hm : m ≤ 2 * q * n)
    (k : Fin (n + 1)) :
    (T ℝ (2 * q * n - m : ℕ)).eval (chebyshevGrid n k) = (T ℝ m).eval (chebyshevGrid n k) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eval_T_chebyshevGrid hn, eval_T_chebyshevGrid hn,
    show ((2 * q * n - m : ℕ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) =
      -((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) + ((q * (k : ℕ) : ℕ) : ℝ) * (2 * Real.pi) by
        rw [Nat.cast_sub hm]; push_cast; field_simp [hnR]; ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- Trapezoidal / Lobatto endpoint quadrature weight on `Fin (n + 1)`: `1 / 2` at `k = 0, n`
and `1` on `0 < k < n`. -/
@[nolint defsWithUnderscore]
noncomputable def lobattoWeight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  if k.val = 0 ∨ k.val = n then 1 / 2 else 1

/-- Definitional unfolding of `lobattoWeight`. -/
theorem lobattoWeight_def (n : ℕ) :
    lobattoWeight n = fun k : Fin (n + 1) ↦ if k.val = 0 ∨ k.val = n then 1 / 2 else 1 := by rfl

/-- Pointwise evaluation of `lobattoWeight`. -/
@[simp, grind =] theorem lobattoWeight_apply (n : ℕ) (k : Fin (n + 1)) :
    lobattoWeight n k = if k.val = 0 ∨ k.val = n then 1 / 2 else 1 := by rfl

private lemma sum_fin_succ_split {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    (∑ k : Fin (n + 1), (if k.val = 0 ∨ k.val = n then (1 / 2 : ℝ) else 1) * g k.val) =
      (1 / 2) * g 0 + (∑ j ∈ Finset.range (n - 1), g (j + 1)) + (1 / 2) * g n := by
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then 1 / 2 else 1
  change (∑ k : Fin (n + 1), w k.val * g k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ w k * g k) (n + 1), Finset.sum_range_succ]
  conv_lhs => arg 1; rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
  have hmid : ∑ j ∈ Finset.range (n - 1), w (j + 1) * g (j + 1) =
      ∑ j ∈ Finset.range (n - 1), g (j + 1) := Finset.sum_congr rfl fun j hj ↦ by
    have hj_lt : j < n - 1 := Finset.mem_range.mp hj
    rw [show w (j + 1) = 1 from ite_eq_right_iff.mpr (by omega), one_mul]
  rw [show w 0 = 1 / 2 by simp [w], show w n = 1 / 2 by simp [w], hmid]; ring

private lemma sum_lobattoWeight_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1), lobattoWeight n k = (n : ℝ) := by
  have h := sum_fin_succ_split hn (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  simp only [lobattoWeight_apply, h, Nat.cast_sub hn, Nat.cast_one]; ring

private lemma sum_lobattoWeight_cos_eq {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ 2 * n) :
    ∑ k : Fin (n + 1), lobattoWeight n k * Real.cos ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
      if m = 0 ∨ m = 2 * n then (n : ℝ) else 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hedge
  · rcases hedge with rfl | rfl
    · simp_rw [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
      exact sum_lobattoWeight_eq hn
    · have hcos1 : ∀ k : Fin (n + 1),
          Real.cos (((2 * n : ℕ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) = 1 := fun k ↦ by
        rw [show ((2 * n : ℕ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) =
          ((k : ℕ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hnR]]
        exact Real.cos_nat_mul_two_pi k.val
      simp_rw [hcos1, mul_one]; exact sum_lobattoWeight_eq hn
  · let θ : ℝ := (m : ℝ) * Real.pi / (n : ℝ)
    have hθ_pos : 0 < θ / 2 := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [θ]; positivity
    have hθ_lt : θ / 2 < Real.pi := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmR_lt : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (show m < 2 * n by omega)
      calc (m : ℝ) * Real.pi / (n : ℝ) / 2 = ((m : ℝ) / (2 * (n : ℝ))) * Real.pi := by ring
        _ < 1 * Real.pi := by gcongr; rwa [div_lt_one (by positivity)]
        _ = Real.pi := one_mul _
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
    have hsplit : (∑ k : Fin (n + 1),
        lobattoWeight n k * Real.cos ((m : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) =
        (1 / 2) * Real.cos (0 * θ) +
          (∑ j ∈ Finset.range (n - 1), Real.cos (((j + 1 : ℕ) : ℝ) * θ)) +
          (1 / 2) * Real.cos ((n : ℝ) * θ) := by
      have h := sum_fin_succ_split hn (fun k ↦ Real.cos ((k : ℝ) * θ))
      simp only [Nat.cast_zero] at h
      convert h using 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lobattoWeight_apply]; congr 2; dsimp [θ]; ring
    rw [hsplit]
    let F : ℕ → ℝ := fun j ↦ Real.sin (((j : ℝ) + 1 / 2) * θ)
    have hstep : ∀ j : ℕ,
        2 * Real.sin (θ / 2) * Real.cos (((j + 1 : ℕ) : ℝ) * θ) = F (j + 1) - F j := fun j ↦ by
      dsimp only [F]; rw [Real.sin_sub_sin,
        show (((j + 1 : ℕ) : ℝ) + 1 / 2) * θ + ((j : ℝ) + 1 / 2) * θ =
          2 * (((j + 1 : ℕ) : ℝ) * θ) by push_cast; ring,
        show (((j + 1 : ℕ) : ℝ) + 1 / 2) * θ - ((j : ℝ) + 1 / 2) * θ = θ by push_cast; ring,
        mul_div_cancel_left₀ _ two_ne_zero]
    have htel : 2 * Real.sin (θ / 2) * ((1 / 2) * Real.cos (0 * θ) +
        (∑ j ∈ Finset.range (n - 1), Real.cos (((j + 1 : ℕ) : ℝ) * θ)) +
        (1 / 2) * Real.cos ((n : ℝ) * θ)) = 0 := by
      rw [mul_add, mul_add, Finset.mul_sum]; simp_rw [hstep]; rw [Finset.sum_range_sub F (n - 1)]
      have hF0 : 2 * Real.sin (θ / 2) * ((1 / 2) * Real.cos (0 * θ)) = F 0 := by
        dsimp [F]; rw [Nat.cast_zero, zero_mul, Real.cos_zero, zero_add,
          show (1 / 2 : ℝ) * θ = θ / 2 by ring]; ring
      have hnθ : (n : ℝ) * θ = (m : ℝ) * Real.pi := by dsimp [θ]; field_simp [hnR]
      have hFn : F (n - 1) = -(Real.cos ((m : ℝ) * Real.pi) * Real.sin (θ / 2)) := by
        dsimp [F]; rw [show (((n - 1 : ℕ) : ℝ) + 1 / 2) * θ = (m : ℝ) * Real.pi - θ / 2 by
          rw [Nat.cast_sub hn, Nat.cast_one]; linarith [hnθ],
          Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub]
      rw [hF0, hFn, hnθ]; ring
    exact (mul_eq_zero.mp htel).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- Discrete Chebyshev--Lobatto orthogonality on `chebyshevGrid n` (`1 ≤ n`, `0 ≤ i, j ≤ n`). -/
theorem sum_lobattoWeight_mul_eval_T_chebyshevGrid {n : ℕ} (hn : 1 ≤ n)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k : Fin (n + 1),
      lobattoWeight n k * (T ℝ i).eval (chebyshevGrid n k) * (T ℝ j).eval (chebyshevGrid n k) =
      if i = j then (if i = 0 ∨ i = n then (n : ℝ) else (n : ℝ) / 2) else 0 := by
  let d : ℕ := if j ≤ i then i - j else j - i
  have hd_abs : (d : ℝ) = |(i : ℝ) - (j : ℝ)| := by
    dsimp [d]; split_ifs with hji
    · rw [Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
    · have hij : i ≤ j := by omega
      rw [Nat.cast_sub hij, ← abs_neg ((i : ℝ) - (j : ℝ)), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
  have hprod : ∀ k : Fin (n + 1),
      lobattoWeight n k * (T ℝ i).eval (chebyshevGrid n k) * (T ℝ j).eval (chebyshevGrid n k) =
      (1 / 2) * (lobattoWeight n k *
          Real.cos (((i + j : ℕ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) +
        lobattoWeight n k * Real.cos ((d : ℝ) * (k : ℝ) * Real.pi / (n : ℝ))) := fun k ↦ by
    rw [eval_T_chebyshevGrid hn, eval_T_chebyshevGrid hn, mul_assoc (lobattoWeight n k),
      show ∀ α β : ℝ, Real.cos α * Real.cos β = (Real.cos (α + β) + Real.cos (α - β)) / 2 from
        fun α β ↦ by rw [Real.cos_add, Real.cos_sub]; ring,
      show (i : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) + (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) =
        ((i + j : ℕ) : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) by push_cast; ring]
    have hdiff_cos : Real.cos ((i : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) -
        (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) =
        Real.cos ((d : ℝ) * (k : ℝ) * Real.pi / (n : ℝ)) := by
      rw [show (i : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) -
        (j : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) =
        ((i : ℝ) - (j : ℝ)) * ((k : ℝ) * Real.pi / (n : ℝ)) by ring, ← Real.cos_abs, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) * Real.pi / (n : ℝ) by positivity), ← hd_abs]
      ring_nf
    rw [hdiff_cos]; ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_lobattoWeight_cos_eq hn (show i + j ≤ 2 * n by omega),
    sum_lobattoWeight_cos_eq hn (show d ≤ 2 * n by dsimp [d]; split_ifs <;> omega)]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, show d = 0 by simp [d], ite_eq_left (Or.inl rfl)]
    by_cases hi0n : i = 0 ∨ i = n
    · rw [ite_eq_left hi0n, ite_eq_left (by omega : i + i = 0 ∨ i + i = 2 * n)]; ring
    · rw [ite_eq_right hi0n, ite_eq_right (by omega : ¬ (i + i = 0 ∨ i + i = 2 * n))]; ring
  · rw [ite_eq_right hij, ite_eq_right (by omega : ¬ (i + j = 0 ∨ i + j = 2 * n)),
      ite_eq_right (by dsimp [d]; split_ifs <;> omega : ¬ (d = 0 ∨ d = 2 * n))]; ring

/-! ### Section 2: Discrete Cosine Transform (DCT-I) Duality on the Chebyshev Grid -/

/-- Explicit DCT-I analysis formula extracting the `i`-th Chebyshev coefficient on
`chebyshevGrid n`. -/
@[nolint defsWithUnderscore]
noncomputable def dct1Coeff (n : ℕ) (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (2 * lobattoWeight n i / (n : ℝ)) *
    ∑ k : Fin (n + 1), lobattoWeight n k * u k * (T ℝ (i : ℕ)).eval (chebyshevGrid n k)

/-- Definitional unfolding of `dct1Coeff`. -/
theorem dct1Coeff_def (n : ℕ) (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    dct1Coeff n u i = (2 * lobattoWeight n i / (n : ℝ)) *
      ∑ k : Fin (n + 1), lobattoWeight n k * u k * (T ℝ (i : ℕ)).eval (chebyshevGrid n k) := by rfl

/-- Pointwise evaluation of `dct1Coeff`. -/
@[simp, grind =] theorem dct1Coeff_apply (n : ℕ) (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    dct1Coeff n u i = (2 * lobattoWeight n i / (n : ℝ)) *
      ∑ k : Fin (n + 1), lobattoWeight n k * u k * (T ℝ (i : ℕ)).eval (chebyshevGrid n k) := by rfl

/-- Pointwise DCT-I inversion identity on `chebyshevGrid n` (`1 ≤ n`). -/
theorem dct1Coeff_sum_eval_T {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    dct1Coeff n (fun k ↦ ∑ j : Fin (n + 1), c j * (T ℝ (j : ℕ)).eval (chebyshevGrid n k)) i =
      c i := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dct1Coeff_def, show (∑ k : Fin (n + 1), lobattoWeight n k *
      (∑ j : Fin (n + 1), c j * (T ℝ (j : ℕ)).eval (chebyshevGrid n k)) *
      (T ℝ (i : ℕ)).eval (chebyshevGrid n k)) =
    ∑ j : Fin (n + 1), c j * ∑ k : Fin (n + 1),
      lobattoWeight n k * (T ℝ (j : ℕ)).eval (chebyshevGrid n k) *
        (T ℝ (i : ℕ)).eval (chebyshevGrid n k) by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring,
    Finset.sum_eq_single i]
  · rw [sum_lobattoWeight_mul_eval_T_chebyshevGrid hn
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ i.isLt)]
    simp only [↓reduceIte, lobattoWeight_apply]
    split_ifs <;> field_simp [hnR]
  · intro j _ hji
    rw [sum_lobattoWeight_mul_eval_T_chebyshevGrid hn
      (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt)]
    simp [Fin.val_ne_of_ne hji]
  · intro hi_not; exact absurd (Finset.mem_univ i) hi_not

/-- DCT-I linear isomorphism (`1 ≤ n`) between degree-`≤ n` Chebyshev coefficients and grid
evaluations on `chebyshevGrid n`, with explicit Lobatto-weighted inverse `dct1Coeff n`. -/
@[nolint defsWithUnderscore]
noncomputable def dct1Equiv {n : ℕ} (hn : 1 ≤ n) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun c k := ∑ i : Fin (n + 1), c i * (T ℝ (i : ℕ)).eval (chebyshevGrid n k)
  map_add' _ _ := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext k; simp [Finset.mul_sum, mul_assoc]
  invFun := dct1Coeff n
  left_inv c := funext (dct1Coeff_sum_eval_T hn c)
  right_inv u := by
    let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      { toFun := fun c k ↦ ∑ i : Fin (n + 1), c i * (T ℝ (i : ℕ)).eval (chebyshevGrid n k)
        map_add' := fun _ _ ↦ by ext k; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext k; simp [Finset.mul_sum, mul_assoc] }
    have hRL : Function.LeftInverse (dct1Coeff n) L := fun c ↦
      funext (dct1Coeff_sum_eval_T hn c)
    obtain ⟨c, rfl⟩ := (LinearMap.injective_iff_surjective.mp hRL.injective) u
    exact congrArg L (hRL c)

/-- Forward evaluation of `dct1Equiv` as a Chebyshev polynomial sum on `chebyshevGrid n`. -/
@[simp, grind =] theorem dct1Equiv_apply {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    dct1Equiv hn c k = ∑ i : Fin (n + 1), c i * (T ℝ (i : ℕ)).eval (chebyshevGrid n k) := by rfl

/-- Inverse evaluation of `dct1Equiv` as `dct1Coeff`. -/
@[simp, grind =] theorem dct1Equiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : (dct1Equiv hn).symm u i = dct1Coeff n u i := by rfl

/-- Bridge between `dct1Equiv hn` and `chebyshevSeries (Finset.range (n + 1))`. -/
theorem dct1Equiv_apply_eq_chebyshevSeries {n : ℕ} (hn : 1 ≤ n) (ξ : ℕ → ℝ) (k : Fin (n + 1)) :
    dct1Equiv hn (fun i ↦ ξ i) k =
      chebyshevSeries (Finset.range (n + 1)) ξ (chebyshevGrid n k) := by
  rw [dct1Equiv_apply, chebyshevSeries_def,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ ξ i * (T ℝ (i : ℤ)).eval (chebyshevGrid n k)) (n + 1)]

/-- Exact recovery of coefficients of `chebyshevSeries (Finset.range (n + 1)) ξ` via
`(dct1Equiv hn).symm`. -/
theorem dct1Equiv_symm_chebyshevSeries {n : ℕ} (hn : 1 ≤ n) (ξ : ℕ → ℝ) (i : Fin (n + 1)) :
    (dct1Equiv hn).symm
      (fun k ↦ chebyshevSeries (Finset.range (n + 1)) ξ (chebyshevGrid n k)) i = ξ i := by
  rw [show (fun k ↦ chebyshevSeries (Finset.range (n + 1)) ξ (chebyshevGrid n k)) =
    dct1Equiv hn (fun j ↦ ξ j) from
      funext fun k ↦ (dct1Equiv_apply_eq_chebyshevSeries hn ξ k).symm,
    LinearEquiv.symm_apply_apply]

/-! ### Section 3: Continuous Chebyshev Coefficients, `O(n^{-m})` Compression & Lossless Calculus -/

/-- Continuous `n`-th Chebyshev series coefficient of `f : ℝ → ℝ` against `measureT`. -/
@[nolint defsWithUnderscore]
noncomputable def chebyshevCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 / Real.pi else 2 / Real.pi) * ∫ x, f x * (T ℝ n).eval x ∂measureT

/-- Definitional unfolding of `chebyshevCoeff`. -/
theorem chebyshevCoeff_def (f : ℝ → ℝ) (n : ℕ) :
    chebyshevCoeff f n =
      (if n = 0 then 1 / Real.pi else 2 / Real.pi) * ∫ x, f x * (T ℝ n).eval x ∂measureT := by rfl

/-- Pointwise evaluation of `chebyshevCoeff`. -/
@[simp, grind =] theorem chebyshevCoeff_apply (f : ℝ → ℝ) (n : ℕ) :
    chebyshevCoeff f n =
      (if n = 0 then 1 / Real.pi else 2 / Real.pi) * ∫ x, f x * (T ℝ n).eval x ∂measureT := by rfl

/-- Exact continuous Chebyshev coefficient extraction on `chebyshevSeries s ξ`. -/
theorem chebyshevCoeff_chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) (n : ℕ) :
    chebyshevCoeff (chebyshevSeries s ξ) n = if n ∈ s then ξ n else 0 := by
  have hint : ∀ k ∈ s, Integrable (fun x : ℝ ↦ ξ k * ((T ℝ k).eval x * (T ℝ n).eval x))
      measureT := fun k _ ↦
    (integrable_measureT (((T ℝ k).continuous.mul (T ℝ n).continuous).continuousOn)).const_mul _
  rw [chebyshevCoeff_def, show (fun x : ℝ ↦ chebyshevSeries s ξ x * (T ℝ n).eval x) =
    fun x : ℝ ↦ ∑ k ∈ s, ξ k * ((T ℝ k).eval x * (T ℝ n).eval x) by
      ext x; rw [chebyshevSeries_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    MeasureTheory.integral_finsetSum s hint]
  simp_rw [MeasureTheory.integral_const_mul]
  by_cases hn_mem : n ∈ s
  · rw [ite_eq_left hn_mem, Finset.sum_eq_single n]
    · by_cases hn0 : n = 0
      · subst hn0; rw [ite_eq_left rfl, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
        field_simp [Real.pi_ne_zero]
      · rw [ite_eq_right hn0, integral_T_real_mul_self_measureT_of_ne_zero hn0]
        field_simp [Real.pi_ne_zero]
    · intro k _ hkn; rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkn, mul_zero]
    · intro hnot; exact absurd hn_mem hnot
  · rw [ite_eq_right hn_mem, Finset.sum_eq_zero]
    · simp
    · intro k hk
      have hkn : k ≠ n := fun h ↦ hn_mem (h ▸ hk)
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkn, mul_zero]

private lemma iteratedDeriv_ofReal_comp_pi_mul {g : ℝ → ℝ} {m : ℕ} (hg : ContDiff ℝ m g) :
    ∀ x : ℝ, iteratedDeriv m (fun y : ℝ ↦ ((g (Real.pi * y) : ℝ) : ℂ)) x =
      (Real.pi : ℂ) ^ m * ((iteratedDeriv m g (Real.pi * x) : ℝ) : ℂ) := by
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    have hdiff : Differentiable ℝ (iteratedDeriv m g) :=
      hg.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
    rw [iteratedDeriv_succ, funext (ih (hg.of_le (by exact_mod_cast Nat.le_succ m)))]
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hcomp := (hdiff (Real.pi * x)).hasDerivAt.comp x hlin
    have hofReal : HasDerivAt (fun y : ℝ ↦ ((iteratedDeriv m g (Real.pi * y) : ℝ) : ℂ))
        (((deriv (iteratedDeriv m g) (Real.pi * x) * Real.pi : ℝ) : ℂ)) x := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hcomp
    rw [(hofReal.const_mul ((Real.pi : ℂ) ^ m)).deriv, ← iteratedDeriv_succ, pow_succ]
    push_cast; ring

private lemma chebyshevCoeff_eq_two_mul_re_intervalFourierCoeff (f : ℝ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hf : Continuous f) :
    chebyshevCoeff f n =
      2 * (intervalFourierCoeff
        (fun x : ℝ ↦ ((f (Real.cos (Real.pi * x)) : ℝ) : ℂ)) (n : ℤ)).re := by
  rw [chebyshevCoeff_def, ite_eq_right (by omega), integral_measureT_eq_integral_cos,
    intervalFourierCoeff_def]
  have hint : IntervalIntegrable (fun x : ℝ ↦ ((f (Real.cos (Real.pi * x)) : ℝ) : ℂ) *
      star (trigHarmonic (n : ℤ) x)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hre_int : ((1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
      ((f (Real.cos (Real.pi * x)) : ℝ) : ℂ) * star (trigHarmonic (n : ℤ) x)).re =
      (1 / 2) * ∫ x in (-1 : ℝ)..1,
        f (Real.cos (Real.pi * x)) * Real.cos (Real.pi * (n : ℝ) * x) := by
    rw [Complex.mul_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero, show (∫ x in (-1 : ℝ)..1,
        ((f (Real.cos (Real.pi * x)) : ℝ) : ℂ) * star (trigHarmonic (n : ℤ) x)).re =
        ∫ x in (-1 : ℝ)..1, (((f (Real.cos (Real.pi * x)) : ℝ) : ℂ) *
          star (trigHarmonic (n : ℤ) x)).re by
            simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [star_trigHarmonic, trigHarmonic_apply,
      show Complex.I * (Real.pi : ℂ) * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ) =
        ((-(Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre_int, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  let h : ℝ → ℝ := fun θ ↦ f (Real.cos θ) * Real.cos ((n : ℝ) * θ)
  have hcont_h : Continuous h := by dsimp [h]; fun_prop
  have hcomp := intervalIntegral.integral_comp_mul_left h Real.pi_ne_zero (a := (-1 : ℝ)) (b := 1)
  simp only [smul_eq_mul, mul_one, mul_neg] at hcomp
  have hmatch : (∫ x in (-1 : ℝ)..1,
      f (Real.cos (Real.pi * x)) * Real.cos (Real.pi * (n : ℝ) * x)) =
      (Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, h θ := by
    rw [← hcomp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [h]; rw [show (n : ℝ) * (Real.pi * x) = Real.pi * (n : ℝ) * x by ring]
  have heven : ∫ θ in (-Real.pi)..0, h θ = ∫ θ in 0..Real.pi, h θ := by
    have hneg := intervalIntegral.integral_comp_neg (f := h) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp [h]; rw [Real.cos_neg, mul_neg, Real.cos_neg]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_h.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hcont_h.intervalIntegrable (μ := volume) 0 Real.pi)
  simp_rw [T_real_cos, Int.cast_natCast]; rw [hmatch, ← hsplit, heven]; dsimp [h]; ring

/-- `O(n^{-m})` Chebyshev coefficient compression bound for `C^m` functions on `[-1, 1]`. -/
theorem abs_chebyshevCoeff_le_of_contDiff {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ m f)
    {n : ℕ} (hn : 1 ≤ n) :
    |chebyshevCoeff f n| ≤
      ((1 / Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi, |iteratedDeriv m (fun θ ↦ f (Real.cos θ)) θ|) /
        (n : ℝ) ^ m := by
  let g : ℝ → ℝ := fun θ ↦ f (Real.cos θ)
  let F : ℝ → ℂ := fun x ↦ ((g (Real.pi * x) : ℝ) : ℂ)
  have hg : ContDiff ℝ m g := hf.comp Real.contDiff_cos
  have hF : ContDiff ℝ m F :=
    Complex.ofRealCLM.contDiff.comp (hg.comp (contDiff_const.mul contDiff_id))
  have hperF : Function.Periodic F 2 := fun x ↦ by
    dsimp [F, g]; rw [show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  rw [chebyshevCoeff_eq_two_mul_re_intervalFourierCoeff f hn hf.continuous, abs_mul,
    abs_of_pos two_pos]
  have hre_le : |(intervalFourierCoeff F (n : ℤ)).re| ≤ ‖intervalFourierCoeff F (n : ℤ)‖ :=
    Complex.abs_re_le_norm _
  have hdecay := norm_intervalFourierCoeff_le_of_contDiff hF hperF (show (n : ℤ) ≠ 0 by omega)
  have hiter_norm : (∫ x in (-1 : ℝ)..1, ‖iteratedDeriv m F x‖) =
      Real.pi ^ m * (Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, |iteratedDeriv m g θ| := by
    have hcongr : (∫ x in (-1 : ℝ)..1, ‖iteratedDeriv m F x‖) =
        Real.pi ^ m * ∫ x in (-1 : ℝ)..1, |iteratedDeriv m g (Real.pi * x)| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [iteratedDeriv_ofReal_comp_pi_mul hg x, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
    rw [hcongr, mul_assoc]; congr 1
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
      (fun θ ↦ |iteratedDeriv m g θ|) Real.pi_ne_zero (a := (-1 : ℝ)) (b := 1)
  rw [hiter_norm, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), mul_pow] at hdecay
  have hpi_pow : Real.pi ^ m ≠ 0 := pow_ne_zero m Real.pi_ne_zero
  have hn_pow : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  calc 2 * |(intervalFourierCoeff F (n : ℤ)).re|
      ≤ 2 * ‖intervalFourierCoeff F (n : ℤ)‖ := by gcongr
    _ ≤ 2 * ((1 / (Real.pi ^ m * (n : ℝ) ^ m)) *
          ((1 / 2) * (Real.pi ^ m * (Real.pi)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi, |iteratedDeriv m g θ|))) := by gcongr
    _ = ((1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, |iteratedDeriv m g θ|) / (n : ℝ) ^ m := by
          field_simp [hpi_pow, hn_pow, Real.pi_ne_zero]

/-- Lossless Chebyshev product identity (`2 T_m(x) T_n(x) = T_{m + n}(x) + T_{|m - n|}(x)`,
Mason--Handscomb Equation (2.43)). -/
theorem two_mul_eval_T_mul_eval_T (m n : ℕ) (x : ℝ) :
    2 * (T ℝ m).eval x * (T ℝ n).eval x =
      (T ℝ (m + n)).eval x + (T ℝ (Int.natAbs ((m : ℤ) - (n : ℤ)))).eval x := by
  rw [T_natAbs]
  have h := congrArg (Polynomial.eval x) (T_mul_T (R := ℝ) (m : ℤ) (n : ℤ))
  simpa [mul_assoc] using h

/-- Lossless definite integral of `T_n` over `[-1, 1]` (`2 / (1 - n^2)` for even `n`, `0` for odd
`n`, Mason--Handscomb Equation (2.49)). -/
theorem integral_eval_T_neg_one_one (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ n).eval x = if Even n then 2 / (1 - (n : ℝ) ^ 2) else 0 := by
  have hsub : ∫ x in (-1 : ℝ)..1, (T ℝ n).eval x =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) * Real.sin θ := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
      (g := fun x ↦ (T ℝ n).eval x) Real.continuous_cos.continuousOn
      (fun θ _ ↦ Real.hasDerivAt_cos θ)
      (fun θ hθ ↦ by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self hθ)))
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1,
      ← neg_eq_iff_eq_neg] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Function.comp_apply, T_real_cos, Int.cast_natCast]; ring
  rw [hsub]
  by_cases hn1 : n = 1
  · subst hn1
    have hodd : ¬ Even (1 : ℕ) := by decide
    rw [ite_eq_right hodd]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * Real.cos (2 * t))
          (Real.cos (((1 : ℕ) : ℝ) * θ) * Real.sin θ) θ := fun θ _ ↦ by
      have hd := ((Real.hasDerivAt_cos (2 * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (2 : ℝ))).const_mul (-(1 / 4 : ℝ))
      refine hd.congr_deriv ?_
      rw [Nat.cast_one, one_mul, Real.sin_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    simp
  · let a : ℝ := (n : ℝ) + 1
    let b : ℝ := (n : ℝ) - 1
    have ha : a ≠ 0 := by dsimp [a]; positivity
    have hb : b ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hn1)
    let F : ℝ → ℝ := fun θ ↦ Real.cos (b * θ) / (2 * b) - Real.cos (a * θ) / (2 * a)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Real.cos ((n : ℝ) * θ) * Real.sin θ) θ := fun θ _ ↦ by
      have hda := ((Real.hasDerivAt_cos (a * θ)).comp θ
        ((hasDerivAt_id θ).const_mul a)).div_const (2 * a)
      have hdb := ((Real.hasDerivAt_cos (b * θ)).comp θ
        ((hasDerivAt_id θ).const_mul b)).div_const (2 * b)
      refine (hdb.sub hda).congr_deriv ?_
      have hca : -Real.sin (a * θ) * (a * 1) / (2 * a) = -Real.sin (a * θ) / 2 := by
        field_simp [ha]
      have hcb : -Real.sin (b * θ) * (b * 1) / (2 * b) = -Real.sin (b * θ) / 2 := by
        field_simp [hb]
      rw [hca, hcb, show a * θ = (n : ℝ) * θ + θ by dsimp [a]; ring,
        show b * θ = (n : ℝ) * θ - θ by dsimp [b]; ring, Real.sin_add, Real.sin_sub]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    have hcos_a_pi : Real.cos (a * Real.pi) = (-1 : ℝ) ^ (n + 1) := by
      rw [show a * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by dsimp [a]; push_cast; ring,
        Real.cos_nat_mul_pi]
    have hcos_b_pi : Real.cos (b * Real.pi) = (-1 : ℝ) ^ (n + 1) := by
      rw [show b * Real.pi = a * Real.pi - 2 * Real.pi by dsimp [a, b]; ring,
        Real.cos_sub_two_pi, hcos_a_pi]
    dsimp [F]
    rw [mul_zero, mul_zero, Real.cos_zero, hcos_a_pi, hcos_b_pi]
    split_ifs with hn_even
    · have hpow : (-1 : ℝ) ^ (n + 1) = -1 := by
        rw [pow_succ, hn_even.neg_one_pow]; ring
      have h1n2 : 1 - (n : ℝ) ^ 2 ≠ 0 := by
        intro h; apply mul_ne_zero ha hb; dsimp [a, b]; linear_combination -h
      rw [hpow]; dsimp [a, b] at ha hb ⊢; field_simp [ha, hb, h1n2]; ring
    · have hev1 : Even (n + 1) := (Nat.not_even_iff_odd.mp hn_even).add_one
      rw [hev1.neg_one_pow]; ring

/-! ### Section 4: Non-Vacuity and Aliasing Sharpness Witness -/

/-- Concrete `n = 2` (`3`-point Chebyshev--Lobatto grid `[1, 0, -1]`) DCT-I inversion and
Chebyshev-aliasing witness. -/
theorem dct1_three_point_and_aliasing_witness :
    let hn : 1 ≤ 2 := by omega
    chebyshevGrid 2 = ![1, 0, -1] ∧
      dct1Equiv hn ![1, 2, 3] = ![6, -2, 2] ∧
      (dct1Equiv hn).symm ![6, -2, 2] = ![1, 2, 3] ∧
      (∀ k : Fin 3, (T ℝ (3 : ℕ)).eval (chebyshevGrid 2 k) =
        (T ℝ (1 : ℕ)).eval (chebyshevGrid 2 k)) ∧
      (T ℝ (3 : ℕ)).eval (1 / 2 : ℝ) ≠ (T ℝ (1 : ℕ)).eval (1 / 2 : ℝ) := by
  intro hn
  have hgrid : chebyshevGrid 2 = ![1, 0, -1] := by
    funext k; fin_cases k
    · simp [chebyshevGrid_apply]
    · rw [chebyshevGrid_of_one_le hn]; norm_num [Real.cos_pi_div_two]
    · rw [chebyshevGrid_of_one_le hn]
      change Real.cos ((2 : ℝ) * Real.pi / (2 : ℝ)) = -1
      rw [mul_div_cancel_left₀ _ two_ne_zero]; exact Real.cos_pi
  have hdct : dct1Equiv hn ![1, 2, 3] = ![6, -2, 2] := by
    have hT2 : ∀ x : ℝ, (T ℝ (2 : ℤ)).eval x = 2 * x ^ 2 - 1 := fun x ↦ by rw [T_two]; simp
    funext k; rw [dct1Equiv_apply, hgrid, Fin.sum_univ_three]
    fin_cases k <;> simp [hT2] <;> norm_num
  refine ⟨hgrid, hdct, by rw [← hdct, LinearEquiv.symm_apply_apply],
    fun k ↦ by simpa using eval_T_alias_sub_chebyshevGrid hn (q := 1) (m := 1) (by omega) k, ?_⟩
  rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) from Real.cos_pi_div_three.symm,
    show (3 : ℕ) = (3 : ℤ) by rfl, show (1 : ℕ) = (1 : ℤ) by rfl, T_real_cos, T_real_cos]
  simp only [Int.cast_ofNat, Int.cast_one, one_mul]
  rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi, Real.cos_pi_div_three]; norm_num

end Papers.arxiv_2205_10573

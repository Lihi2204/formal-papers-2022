module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2202_07961.GallagherKernel
import Papers.arxiv_2202_07961.SelbergBounds

/-!
# Gallagher's Prime Hybrid Large Sieve for Fixed Modulus (`arXiv:2202.07961`)

This module establishes the three analytic mean-value ingredients needed for Linnik's log-free
zero-density theorem (`LinnikDensity.lean`):

- `sobolev_point_le_integral`: 1-D Sobolev pointwise-to-`L²` inequality on `[t₀ - δ/2, t₀ + δ/2]`.
- `exists_sum_inv_primes_Icc_le`: Mertens-type upper bound on `∑_{p ∈ [X₁, X₂]} 1 / p` derived
  directly from Brun–Titchmarsh (`SelbergBounds.lean`).
- `exists_prime_hybrid_large_sieve_gaussian`: Gallagher's Gaussian-weighted hybrid large sieve
  over all Dirichlet characters modulo `n` for prime Dirichlet polynomials supported on `[X₁, X₂]`
  with `X₁ ≥ (n * T) ^ 3`, proved via `fourierIntegral_gaussian`, character orthogonality,
  weighted AM-GM, and shifted/dyadic Brun–Titchmarsh.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2202_07961

/-! ### 1. 1-D Sobolev inequality and Cauchy–Schwarz for interval integrals -/

/-- Elementary Cauchy–Schwarz inequality for interval integrals of continuous nonnegative functions:
`(∫_a^b g)^2 ≤ (b - a) * ∫_a^b g^2` for `a ≤ b`. -/
private lemma sq_integral_le_mul_integral_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  by_cases hEq : a = b
  · subst hEq; simp
  have hlt : a < b := lt_of_le_of_ne hab hEq
  have hba : 0 < b - a := sub_pos.mpr hlt
  set c : ℝ := (∫ t in a..b, g t) / (b - a)
  have hint1 : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t => (g t) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hsq_nn : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have hexpand : (fun t => (g t - c) ^ 2) = fun t => (g t) ^ 2 - (2 * c) * g t + c ^ 2 := by
    funext t; ring
  rw [hexpand, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c)))
    intervalIntegrable_const, intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hsq_nn
  have hc_mul : c * (b - a) = ∫ t in a..b, g t := div_mul_cancel₀ _ hba.ne'
  have hident : (b - a) * ((∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) +
      (b - a) * c ^ 2) =
      (b - a) * (∫ t in a..b, (g t) ^ 2) - (∫ t in a..b, g t) ^ 2 := by
    rw [← hc_mul]; ring
  have hnn2 : 0 ≤ (b - a) * ((∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) +
      (b - a) * c ^ 2) := mul_nonneg hba.le hsq_nn
  linarith

/-- **1-D Sobolev pointwise bound**: for any `C¹` function `f : ℝ → ℂ` on `[t₀ - δ/2, t₀ + δ/2]`
with `δ > 0`,
`‖f t₀‖ ^ 2 ≤ (2 / δ) * ∫_{t₀ - δ/2}^{t₀ + δ/2} ‖f t‖ ^ 2 dt +
  2 * δ * ∫_{t₀ - δ/2}^{t₀ + δ/2} ‖f' t‖ ^ 2 dt`. -/
lemma sobolev_point_le_integral {f f' : ℝ → ℂ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t ∈ Set.Icc (t₀ - δ / 2) (t₀ + δ / 2), HasDerivAt f (f' t) t)
    (hf_cont : ContinuousOn f (Set.Icc (t₀ - δ / 2) (t₀ + δ / 2)))
    (hf'_cont : ContinuousOn f' (Set.Icc (t₀ - δ / 2) (t₀ + δ / 2))) :
    ‖f t₀‖ ^ 2 ≤
      (2 / δ) * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) +
        2 * δ * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f' t‖ ^ 2) := by
  set a : ℝ := t₀ - δ / 2
  set b : ℝ := t₀ + δ / 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hba : b - a = δ := by dsimp only [a, b]; ring
  have hint_f : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume a b :=
    ((hf_cont.norm).pow 2).intervalIntegrable_of_Icc hab
  have hint_f' : IntervalIntegrable (fun t => ‖f' t‖) volume a b :=
    hf'_cont.norm.intervalIntegrable_of_Icc hab
  have hint_f'c : IntervalIntegrable f' volume a b :=
    hf'_cont.intervalIntegrable_of_Icc hab
  have hcs : (∫ u in a..b, ‖f' u‖) ^ 2 ≤ δ * ∫ u in a..b, ‖f' u‖ ^ 2 := by
    rw [← hba]
    exact sq_integral_le_mul_integral_sq hab hf'_cont.norm
  have hpt : ∀ t ∈ Set.Icc a b,
      ‖f t₀‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * δ * ∫ u in a..b, ‖f' u‖ ^ 2 := by
    intro t ht
    have ht_sub : Set.uIcc t t₀ ⊆ Set.Icc a b := by
      intro u hu
      rcases le_total t t₀ with hle | hle
      · rw [Set.uIcc_of_le hle] at hu
        exact ⟨ht.1.trans hu.1, hu.2.trans (by dsimp only [b]; linarith)⟩
      · rw [Set.uIcc_of_ge hle] at hu
        exact ⟨(by dsimp only [a]; linarith : a ≤ t₀).trans hu.1, hu.2.trans ht.2⟩
    have hftc : ∫ u in t..t₀, f' u = f t₀ - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hderiv u (ht_sub hu))
        (hint_f'c.mono_set (by rw [Set.uIcc_of_le hab]; exact ht_sub))
    have hnorm_diff : ‖f t₀ - f t‖ ≤ ∫ u in a..b, ‖f' u‖ := by
      rw [← hftc]
      rcases le_total t t₀ with hle | hle
      · have h1 := intervalIntegral.norm_integral_le_integral_norm hle (μ := volume) (f := f')
        have h2 : ∫ u in t..t₀, ‖f' u‖ ≤ ∫ u in a..b, ‖f' u‖ := by
          have ht_mem : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ht
          have ht0_mem : t₀ ∈ Set.uIcc a b := by
            rw [Set.uIcc_of_le hab]
            exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
          have hsp1 := intervalIntegral.integral_add_adjacent_intervals
            (hint_f'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht_mem))
            (hint_f'.mono_set (Set.uIcc_subset_uIcc ht_mem ht0_mem))
          have hsp2 := intervalIntegral.integral_add_adjacent_intervals
            (hint_f'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht0_mem))
            (hint_f'.mono_set (Set.uIcc_subset_uIcc ht0_mem Set.right_mem_uIcc))
          have hnn1 : 0 ≤ ∫ u in a..t, ‖f' u‖ :=
            intervalIntegral.integral_nonneg ht.1 fun _ _ => norm_nonneg _
          have hnn2 : 0 ≤ ∫ u in t₀..b, ‖f' u‖ :=
            intervalIntegral.integral_nonneg (by dsimp only [b]; linarith) fun _ _ => norm_nonneg _
          linarith
        exact h1.trans h2
      · rw [intervalIntegral.integral_symm, norm_neg]
        have h1 := intervalIntegral.norm_integral_le_integral_norm hle (μ := volume) (f := f')
        have h2 : ∫ u in t₀..t, ‖f' u‖ ≤ ∫ u in a..b, ‖f' u‖ := by
          have ht_mem : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ht
          have ht0_mem : t₀ ∈ Set.uIcc a b := by
            rw [Set.uIcc_of_le hab]
            exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
          have hsp1 := intervalIntegral.integral_add_adjacent_intervals
            (hint_f'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht0_mem))
            (hint_f'.mono_set (Set.uIcc_subset_uIcc ht0_mem ht_mem))
          have hsp2 := intervalIntegral.integral_add_adjacent_intervals
            (hint_f'.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht_mem))
            (hint_f'.mono_set (Set.uIcc_subset_uIcc ht_mem Set.right_mem_uIcc))
          have hnn1 : 0 ≤ ∫ u in a..t₀, ‖f' u‖ :=
            intervalIntegral.integral_nonneg (by dsimp only [a]; linarith) fun _ _ => norm_nonneg _
          have hnn2 : 0 ≤ ∫ u in t..b, ‖f' u‖ :=
            intervalIntegral.integral_nonneg ht.2 fun _ _ => norm_nonneg _
          linarith
        exact h1.trans h2
    have htri : ‖f t₀‖ ≤ ‖f t‖ + ∫ u in a..b, ‖f' u‖ := by
      have h1 := norm_add_le (f t) (f t₀ - f t)
      rw [add_sub_cancel] at h1
      linarith
    have hsq1 : ‖f t₀‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 + 2 * (∫ u in a..b, ‖f' u‖) ^ 2 := by
      have h1 : ‖f t₀‖ ^ 2 ≤ (‖f t‖ + ∫ u in a..b, ‖f' u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖f t‖ - ∫ u in a..b, ‖f' u‖)]
    linarith
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((hint_f.const_mul 2).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hint_f.const_mul 2)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, hba] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono hδ.le
  rw [mul_div_cancel_left₀ _ hδ.ne', add_div, mul_div_cancel_left₀ _ hδ.ne'] at hdiv
  have heq : 2 * (∫ t in a..b, ‖f t‖ ^ 2) / δ = (2 / δ) * ∫ t in a..b, ‖f t‖ ^ 2 := by ring
  linarith

/-! ### 2. Mertens-type prime reciprocal sum on `[X₁, X₂]` via Brun–Titchmarsh -/

/-- Exact harmonic progression bound:
`∑_{r < R} (A + r * B)⁻¹ ≤ A⁻¹ + B⁻¹ * log ((A + R * B) / A)` for `A > 0`, `B > 0`. -/
private lemma sum_inv_linear_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (R : ℕ) :
    ∑ r ∈ Finset.range R, (A + (r : ℝ) * B)⁻¹ ≤
      A⁻¹ + B⁻¹ * Real.log ((A + (R : ℝ) * B) / A) := by
  cases R with
  | zero => simp [inv_nonneg.mpr hA.le]
  | succ N =>
      have hsplit : ∑ r ∈ Finset.range (N + 1), (A + (r : ℝ) * B)⁻¹ =
          A⁻¹ + ∑ r ∈ Finset.range N, (A + ((r + 1 : ℕ) : ℝ) * B)⁻¹ := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      rw [hsplit]
      have hterm : ∀ r : ℕ, (A + ((r + 1 : ℕ) : ℝ) * B)⁻¹ ≤
          B⁻¹ * (Real.log (A + ((r + 1 : ℕ) : ℝ) * B) - Real.log (A + (r : ℝ) * B)) := by
        intro r
        have hu : 0 < A + (r : ℝ) * B := by positivity
        have hv : 0 < A + ((r + 1 : ℕ) : ℝ) * B := by positivity
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
        rw [inv_div, Real.log_div hv.ne' hu.ne'] at h1
        have hsub : 1 - (A + (r : ℝ) * B) / (A + ((r + 1 : ℕ) : ℝ) * B) =
            B / (A + ((r + 1 : ℕ) : ℝ) * B) := by
          push_cast; field_simp [hv.ne']; ring
        rw [hsub] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hB.le)
        rwa [← mul_div_assoc, inv_mul_cancel₀ hB.ne', one_div] at hmul
      have htel : ∑ r ∈ Finset.range N,
            (Real.log (A + ((r + 1 : ℕ) : ℝ) * B) - Real.log (A + (r : ℝ) * B)) =
          Real.log (A + (N : ℝ) * B) - Real.log A := by
        have h := Finset.sum_range_sub (fun r : ℕ => Real.log (A + (r : ℝ) * B)) N
        simpa using h
      have hsum_le : ∑ r ∈ Finset.range N, (A + ((r + 1 : ℕ) : ℝ) * B)⁻¹ ≤
          B⁻¹ * Real.log ((A + (N : ℝ) * B) / A) := by
        calc ∑ r ∈ Finset.range N, (A + ((r + 1 : ℕ) : ℝ) * B)⁻¹
            ≤ ∑ r ∈ Finset.range N,
                B⁻¹ * (Real.log (A + ((r + 1 : ℕ) : ℝ) * B) - Real.log (A + (r : ℝ) * B)) :=
              Finset.sum_le_sum fun r _ => hterm r
          _ = B⁻¹ * ∑ r ∈ Finset.range N,
                (Real.log (A + ((r + 1 : ℕ) : ℝ) * B) - Real.log (A + (r : ℝ) * B)) :=
              (Finset.mul_sum _ _ _).symm
          _ = B⁻¹ * (Real.log (A + (N : ℝ) * B) - Real.log A) := by rw [htel]
          _ = B⁻¹ * Real.log ((A + (N : ℝ) * B) / A) := by
              rw [Real.log_div (by positivity) hA.ne']
      have hmono : Real.log ((A + (N : ℝ) * B) / A) ≤ Real.log ((A + ((N + 1 : ℕ) : ℝ) * B) / A) :=
        Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_right (by push_cast; linarith) hA.le)
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hB.le)
      linarith

/-- Upper bound on the reciprocal sum of primes in `[X₁, X₂]` derived directly from
`exists_brun_titchmarsh_ap` (at modulus `1`), depending only on the ratio `log X₂ / log X₁`. -/
lemma exists_sum_inv_primes_Icc_le :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {X₁ X₂ : ℝ}, 4 ≤ X₁ → X₁ ≤ X₂ →
        ∑ p ∈ (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ≤
          C_M * (1 + Real.log (Real.log X₂ / Real.log X₁)) := by
  classical
  obtain ⟨C_BT, hCBT_pos, hBT⟩ := exists_brun_titchmarsh_ap
  refine ⟨8 * C_BT, by positivity, fun {X₁ X₂} hX₁ hX₁₂ => ?_⟩
  have hX₁_pos : 0 < X₁ := by linarith
  have hX₂_pos : 0 < X₂ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogX1_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  have hlogX1h_pos : 0 < Real.log (X₁ / 2) := Real.log_pos (by linarith)
  have hlogX2_pos : 0 < Real.log X₂ := Real.log_pos (by linarith)
  have hlogX1h_ge : Real.log X₁ / 2 ≤ Real.log (X₁ / 2) := by
    rw [Real.log_div (by linarith) (by norm_num)]
    have hlog2_le : Real.log 2 ≤ Real.log X₁ / 2 := by
      have : Real.log 4 ≤ Real.log X₁ := Real.log_le_log (by norm_num) hX₁
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
      push_cast at this; linarith
    linarith
  set R : ℕ := ⌈Real.log (2 * X₂ / X₁) / Real.log 2⌉₊ + 1
  have h2R : X₂ ≤ (2 : ℝ) ^ R * (X₁ / 2) := by
    have hlog_le : Real.log (2 * X₂ / X₁) / Real.log 2 ≤ (R : ℝ) := by
      have := Nat.le_ceil (Real.log (2 * X₂ / X₁) / Real.log 2)
      dsimp only [R]; push_cast; linarith
    have hmul : Real.log (2 * X₂ / X₁) ≤ (R : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hlog_le
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), mul_comm, Real.exp_nat_mul,
      Real.exp_log (by norm_num)] at hexp
    have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < X₁)).mp hexp
    linarith
  let shell : ℕ → Finset ℕ := fun r =>
    (Finset.Ioc ⌊(2 : ℝ) ^ r * (X₁ / 2)⌋₊ ⌊(2 : ℝ) ^ r * (X₁ / 2) + (2 : ℝ) ^ r * (X₁ / 2)⌋₊).filter
      (fun p => p.Prime ∧ p ≡ 1 [MOD 1])
  have hcover : (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime ⊆ (Finset.range R).biUnion shell := by
    intro p hp
    obtain ⟨hpIcc, hp_p⟩ := Finset.mem_filter.mp hp
    have hp_ge : X₁ ≤ (p : ℝ) :=
      (Nat.le_ceil X₁).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hpIcc).1)
    have hp_le : p ≤ ⌊X₂⌋₊ := (Finset.mem_Icc.mp hpIcc).2
    have hne : ∃ m : ℕ, p ≤ ⌊(2 : ℝ) ^ m * (X₁ / 2)⌋₊ :=
      ⟨R, hp_le.trans (Nat.floor_mono h2R)⟩
    set m := Nat.find hne
    have hm_le : p ≤ ⌊(2 : ℝ) ^ m * (X₁ / 2)⌋₊ := Nat.find_spec hne
    have hm_le_R : m ≤ R := Nat.find_min' hne (hp_le.trans (Nat.floor_mono h2R))
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, one_mul] at hm_le
      have : (p : ℝ) ≤ X₁ / 2 := (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (by linarith))
      linarith
    have hlt_prev : ⌊(2 : ℝ) ^ (m - 1) * (X₁ / 2)⌋₊ < p := by
      by_contra hge; push Not at hge
      exact Nat.find_min hne (by omega : m - 1 < m) hge
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt_prev, ?_⟩, hp_p, Nat.modEq_one⟩⟩
    have hsum_eq : (2 : ℝ) ^ (m - 1) * (X₁ / 2) + (2 : ℝ) ^ (m - 1) * (X₁ / 2) =
        (2 : ℝ) ^ m * (X₁ / 2) := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    rwa [hsum_eq]
  have hshell_le : ∀ r ∈ Finset.range R,
      ∑ p ∈ shell r, (p : ℝ)⁻¹ ≤ C_BT * (Real.log (X₁ / 2) + (r : ℝ) * Real.log 2)⁻¹ := by
    intro r _
    set Yr : ℝ := (2 : ℝ) ^ r * (X₁ / 2)
    have hYr_ge2 : 2 ≤ Yr := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      dsimp only [Yr]; nlinarith
    have hYr_pos : 0 < Yr := by linarith
    have hbt := hBT 1 1 Yr Yr le_rfl (Nat.coprime_one_left 1) hYr_pos.le (by push_cast; linarith)
    simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at hbt
    have hlog_eq : Real.log Yr = Real.log (X₁ / 2) + (r : ℝ) * Real.log 2 := by
      dsimp only [Yr]
      rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]; ring
    rw [hlog_eq] at hbt
    calc ∑ p ∈ shell r, (p : ℝ)⁻¹
        ≤ ∑ _p ∈ shell r, Yr⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : ⌊Yr⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hYr_lt : Yr < (p : ℝ) := (Nat.floor_lt hYr_pos.le).mp hgt
          exact inv_anti₀ hYr_pos hYr_lt.le
      _ = ((shell r).card : ℝ) * Yr⁻¹ := by simp
      _ ≤ (C_BT * Yr / (Real.log (X₁ / 2) + (r : ℝ) * Real.log 2)) * Yr⁻¹ :=
          mul_le_mul_of_nonneg_right hbt (inv_nonneg.mpr hYr_pos.le)
      _ = C_BT * (Real.log (X₁ / 2) + (r : ℝ) * Real.log 2)⁻¹ := by
          field_simp [hYr_pos.ne']
  have hbiUnion_le : ∀ s : Finset ℕ,
      ∑ p ∈ s.biUnion shell, (p : ℝ)⁻¹ ≤ ∑ r ∈ s, ∑ p ∈ shell r, (p : ℝ)⁻¹ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 := Finset.sum_union_inter (s₁ := shell a) (s₂ := s.biUnion shell)
          (f := fun p : ℕ => (p : ℝ)⁻¹)
        have hnn : 0 ≤ ∑ p ∈ shell a ∩ s.biUnion shell, (p : ℝ)⁻¹ :=
          Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
  have hR_le : (R : ℝ) * Real.log 2 ≤ Real.log (2 * X₂ / X₁) + 2 * Real.log 2 := by
    have h1 : (⌈Real.log (2 * X₂ / X₁) / Real.log 2⌉₊ : ℝ) ≤
        Real.log (2 * X₂ / X₁) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
        rw [le_div_iff₀ (by linarith)]; linarith)) hlog2_pos.le)).le
    have h2 : (R : ℝ) ≤ Real.log (2 * X₂ / X₁) / Real.log 2 + 2 := by
      dsimp only [R]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlog2_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at h3
    exact h3
  have hratio_le : (Real.log (X₁ / 2) + (R : ℝ) * Real.log 2) / Real.log (X₁ / 2) ≤
      6 * (Real.log X₂ / Real.log X₁) := by
    have hnum_le : Real.log (X₁ / 2) + (R : ℝ) * Real.log 2 ≤ 3 * Real.log X₂ := by
      have hlog_add : Real.log (X₁ / 2) + Real.log (2 * X₂ / X₁) = Real.log X₂ := by
        rw [← Real.log_mul (by linarith) (by positivity)]
        congr 1; field_simp [show X₁ ≠ 0 by linarith]
      have hlog2_le : Real.log 2 ≤ Real.log X₂ := Real.log_le_log (by norm_num) (by linarith)
      linarith
    calc (Real.log (X₁ / 2) + (R : ℝ) * Real.log 2) / Real.log (X₁ / 2)
        ≤ (3 * Real.log X₂) / (Real.log X₁ / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hlogX1h_ge
      _ = 6 * (Real.log X₂ / Real.log X₁) := by field_simp [hlogX1_pos.ne']; ring
  have hlog6 : Real.log 6 ≤ 2 := by
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (6 : ℝ) ≤ (5 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h6
      _ = 2 := Real.log_exp 2
  have hlin := sum_inv_linear_le hlogX1h_pos hlog2_pos R
  have hlog_ratio_le : Real.log ((Real.log (X₁ / 2) + (R : ℝ) * Real.log 2) / Real.log (X₁ / 2)) ≤
      2 + Real.log (Real.log X₂ / Real.log X₁) := by
    have hlogX2_pos : 0 < Real.log X₂ := Real.log_pos (by linarith)
    calc Real.log ((Real.log (X₁ / 2) + (R : ℝ) * Real.log 2) / Real.log (X₁ / 2))
        ≤ Real.log (6 * (Real.log X₂ / Real.log X₁)) :=
          Real.log_le_log (by positivity) hratio_le
      _ = Real.log 6 + Real.log (Real.log X₂ / Real.log X₁) :=
          Real.log_mul (by norm_num) (div_pos hlogX2_pos hlogX1_pos).ne'
      _ ≤ 2 + Real.log (Real.log X₂ / Real.log X₁) := by linarith
  have hinv_X1h : (Real.log (X₁ / 2))⁻¹ ≤ 2 := by
    have hlog2_le : Real.log 2 ≤ Real.log (X₁ / 2) := Real.log_le_log (by norm_num) (by linarith)
    rw [inv_le_comm₀ hlogX1h_pos (by norm_num)]; linarith
  have hinv_log2 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hlog2_pos (by norm_num)]; linarith
  have hlog_nn : 0 ≤ Real.log (Real.log X₂ / Real.log X₁) :=
    Real.log_nonneg ((one_le_div hlogX1_pos).mpr (Real.log_le_log (by linarith) hX₁₂))
  calc ∑ p ∈ (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime, (p : ℝ)⁻¹
      ≤ ∑ p ∈ (Finset.range R).biUnion shell, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    _ ≤ ∑ r ∈ Finset.range R, ∑ p ∈ shell r, (p : ℝ)⁻¹ := hbiUnion_le _
    _ ≤ ∑ r ∈ Finset.range R, C_BT * (Real.log (X₁ / 2) + (r : ℝ) * Real.log 2)⁻¹ :=
        Finset.sum_le_sum hshell_le
    _ = C_BT * ∑ r ∈ Finset.range R, (Real.log (X₁ / 2) + (r : ℝ) * Real.log 2)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_BT * ((Real.log (X₁ / 2))⁻¹ +
          (Real.log 2)⁻¹ * Real.log ((Real.log (X₁ / 2) +
            (R : ℝ) * Real.log 2) / Real.log (X₁ / 2))) :=
        mul_le_mul_of_nonneg_left hlin hCBT_pos.le
    _ ≤ C_BT * (2 + 2 * (2 + Real.log (Real.log X₂ / Real.log X₁))) := by
        refine mul_le_mul_of_nonneg_left ?_ hCBT_pos.le
        have h1 : 0 ≤ Real.log ((Real.log (X₁ / 2) + (R : ℝ) * Real.log 2) / Real.log (X₁ / 2)) :=
          Real.log_nonneg ((one_le_div hlogX1h_pos).mpr (le_add_of_nonneg_right (by positivity)))
        have h2 : (Real.log 2)⁻¹ *
              Real.log ((Real.log (X₁ / 2) + (R : ℝ) * Real.log 2) / Real.log (X₁ / 2)) ≤
            2 * (2 + Real.log (Real.log X₂ / Real.log X₁)) :=
          mul_le_mul hinv_log2 hlog_ratio_le h1 (by norm_num)
        linarith
    _ ≤ 8 * C_BT * (1 + Real.log (Real.log X₂ / Real.log X₁)) := by nlinarith

/-! ### 3. Gaussian Prime Hybrid Large Sieve for Fixed Modulus `n` -/

/-- For any `χ : DirichletCharacter ℂ n` and unit `u : ZMod n`, `conj (χ u) = χ u⁻¹`. -/
private lemma starRingEnd_char_eq_inv {n : ℕ} (χ : DirichletCharacter ℂ n)
    {u : ZMod n} (hu : IsUnit u) :
    starRingEnd ℂ (χ u) = χ u⁻¹ := by
  have hmul : χ u * χ u⁻¹ = 1 := by
    rw [mul_comm, ← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hu (b := u)).mpr rfl, map_one]
  have hnorm1 : ‖χ u‖ = 1 := by
    have hle1 : ‖χ u‖ ≤ 1 := χ.norm_le_one u
    have hle2 : ‖χ u⁻¹‖ ≤ 1 := χ.norm_le_one u⁻¹
    have hprod : ‖χ u‖ * ‖χ u⁻¹‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    nlinarith [norm_nonneg (χ u), norm_nonneg (χ u⁻¹)]
  have hmc : χ u * starRingEnd ℂ (χ u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
  have hne : χ u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmc.trans hmul.symm)

/-- Exact Gaussian-weighted orthogonality bound over all Dirichlet characters modulo `n`. -/
private lemma sum_char_gaussian_integral_le {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    (S : Finset ℕ) (hS_pos : ∀ p ∈ S, 0 < p) (hS_cop : ∀ p ∈ S, Nat.Coprime p n)
    (b : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ n,
        ∫ t : ℝ, Real.exp (-t ^ 2 / (4 * T ^ 2)) *
          ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      2 * Real.sqrt Real.pi * T * (n.totient : ℝ) *
        ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 *
          ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
            (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) := by
  classical
  set b₀ : ℂ := ((1 / (4 * T ^ 2) : ℝ) : ℂ)
  have hb₀_re : 0 < b₀.re := by dsimp only [b₀]; rw [Complex.ofReal_re]; positivity
  -- Evaluate the Gaussian Fourier integral for each pair `(p, q) ∈ S × S`.
  have hint_pq : ∀ p ∈ S, ∀ q ∈ S,
      Integrable (fun t : ℝ =>
        Complex.exp (I * ((Real.log ((q : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-b₀ * (t : ℂ) ^ 2)) ∧
      (∫ t : ℝ,
        Complex.exp (I * ((Real.log ((q : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-b₀ * (t : ℂ) ^ 2)) =
        (((2 * Real.sqrt Real.pi * T *
          Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ)) : ℂ) := by
    intro p _ q _
    set u : ℝ := Real.log ((q : ℝ) / (p : ℝ))
    have hfun_eq : (fun t : ℝ => Complex.exp (I * (u : ℂ) * (t : ℂ)) *
          Complex.exp (-b₀ * (t : ℂ) ^ 2)) =
        (fun t : ℝ => Complex.exp (-b₀ * (t : ℂ) ^ 2 + (I * (u : ℂ)) * (t : ℂ) + 0)) := by
      funext t; rw [← Complex.exp_add]; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [hfun_eq]
      exact integrable_cexp_quadratic hb₀_re (I * (u : ℂ)) 0
    · rw [fourierIntegral_gaussian hb₀_re (u : ℂ)]
      have hfac1 : ((Real.pi : ℂ) / b₀) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi * T : ℝ) : ℂ) := by
        have hdiv : (Real.pi : ℂ) / b₀ = ((4 * Real.pi * T ^ 2 : ℝ) : ℂ) := by
          dsimp only [b₀]
          push_cast
          field_simp [hT.ne']
        rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
        congr 1
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_sq hT.le]
      have hfac2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * b₀)) =
          ((Real.exp (-T ^ 2 * u ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        dsimp only [b₀]
        push_cast
        field_simp [hT.ne']
      rw [hfac1, hfac2, ← Complex.ofReal_mul]
  -- Expand each character's integral into the double sum over `S × S`.
  have hchar_int : ∀ χ : DirichletCharacter ℂ n,
      ((∫ t : ℝ, Real.exp (-t ^ 2 / (4 * T ^ 2)) *
          ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S,
        (b p * starRingEnd ℂ (b q)) * (χ p * starRingEnd ℂ (χ q)) *
          (((2 * Real.sqrt Real.pi * T *
            Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ)) : ℂ) := by
    intro χ
    have hof : ((∫ t : ℝ, Real.exp (-t ^ 2 / (4 * T ^ 2)) *
          ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, ((Real.exp (-t ^ 2 / (4 * T ^ 2)) *
          ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof]
    have hpt : ∀ t : ℝ,
        ((Real.exp (-t ^ 2 / (4 * T ^ 2)) *
            ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ S, ∑ q ∈ S,
          ((b p * starRingEnd ℂ (b q)) * (χ p * starRingEnd ℂ (χ q))) *
            (Complex.exp (I * ((Real.log ((q : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (-b₀ * (t : ℂ) ^ 2)) := by
      intro t
      have hnorm : ((‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
          (∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)) *
            starRingEnd ℂ (∑ q ∈ S, b q * χ q * (q : ℂ) ^ (-(t : ℂ) * I)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [Complex.ofReal_mul, hnorm, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS_pos p hp)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hS_pos q hq)
      have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      have hexp_p : (p : ℂ) ^ (-(t : ℂ) * I) =
          Complex.exp (-I * ((Real.log (p : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hp_pos.le]
        congr 1; ring
      have hexp_q : starRingEnd ℂ ((q : ℂ) ^ (-(t : ℂ) * I)) =
          Complex.exp (I * ((Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hq_pos.le, ← Complex.exp_conj]
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      have hgauss : ((Real.exp (-t ^ 2 / (4 * T ^ 2)) : ℝ) : ℂ) =
          Complex.exp (-b₀ * (t : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; dsimp only [b₀]; push_cast; ring
      have hexp_pq : Complex.exp (-I * ((Real.log (p : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (I * ((Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (I * ((Real.log ((q : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, Real.log_div hq_pos.ne' hp_pos.ne']
        congr 1; push_cast; ring
      rw [map_mul, map_mul, hexp_p, hexp_q, hgauss]
      calc Complex.exp (-b₀ * (t : ℂ) ^ 2) *
            (b p * χ p * Complex.exp (-I * ((Real.log (p : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
              (starRingEnd ℂ (b q) * starRingEnd ℂ (χ q) *
                Complex.exp (I * ((Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ))))
          = ((b p * starRingEnd ℂ (b q)) * (χ p * starRingEnd ℂ (χ q))) *
              ((Complex.exp (-I * ((Real.log (p : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (I * ((Real.log (q : ℝ) : ℝ) : ℂ) * (t : ℂ))) *
                Complex.exp (-b₀ * (t : ℂ) ^ 2)) := by ring
        _ = _ := by rw [hexp_pq]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun p hp =>
      integrable_finsetSum _ fun q hq => (hint_pq p hp q hq).1.const_mul _]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finsetSum _ fun q hq => (hint_pq p hp q hq).1.const_mul _]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [integral_const_mul, (hint_pq p hp q hq).2]
  -- Sum over all `χ : DirichletCharacter ℂ n` and apply orthogonality.
  have htot_eq :
      ((∑ χ : DirichletCharacter ℂ n,
          ∫ t : ℝ, Real.exp (-t ^ 2 / (4 * T ^ 2)) *
            ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.sqrt Real.pi * T * (n.totient : ℝ) : ℝ) : ℂ) *
        ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          (b p * starRingEnd ℂ (b q)) *
            ((Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hchar_int]
    rw [Finset.sum_comm]
    have hswap : ∀ p ∈ S,
        ∑ χ : DirichletCharacter ℂ n, ∑ q ∈ S,
          (b p * starRingEnd ℂ (b q)) * (χ p * starRingEnd ℂ (χ q)) *
            (((2 * Real.sqrt Real.pi * T *
              Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ)) : ℂ) =
        ((2 * Real.sqrt Real.pi * T * (n.totient : ℝ) : ℝ) : ℂ) *
          ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
            (b p * starRingEnd ℂ (b q)) *
              ((Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ) : ℂ) := by
      intro p _
      rw [Finset.sum_comm]
      have hinner : ∀ q ∈ S,
          (∑ χ : DirichletCharacter ℂ n,
            (b p * starRingEnd ℂ (b q)) * (χ p * starRingEnd ℂ (χ q)) *
              (((2 * Real.sqrt Real.pi * T *
                Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ)) : ℂ)) =
          if q ≡ p [MOD n] then
            ((2 * Real.sqrt Real.pi * T * (n.totient : ℝ) : ℝ) : ℂ) *
              ((b p * starRingEnd ℂ (b q)) *
                ((Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ) : ℂ))
          else 0 := by
        intro q hq
        have hq_u : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr (hS_cop q hq)
        have hpull :
            (∑ χ : DirichletCharacter ℂ n,
              (b p * starRingEnd ℂ (b q)) * (χ p * starRingEnd ℂ (χ q)) *
                (((2 * Real.sqrt Real.pi * T *
                  Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ)) : ℂ)) =
            (b p * starRingEnd ℂ (b q)) *
              (((2 * Real.sqrt Real.pi * T *
                Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ)) : ℂ) *
              ∑ χ : DirichletCharacter ℂ n, χ (q : ZMod n)⁻¹ * χ (p : ZMod n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [starRingEnd_char_eq_inv χ hq_u]; ring
        rw [hpull, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hq_u (p : ZMod n)]
        have hiff : ((q : ZMod n) = (p : ZMod n)) ↔ (q ≡ p [MOD n]) :=
          ZMod.natCast_eq_natCast_iff q p n
        by_cases hmod : q ≡ p [MOD n]
        · have hz : (q : ZMod n) = (p : ZMod n) := hiff.mpr hmod
          simp only [eq_true hmod, eq_true hz, ↓reduceIte]
          push_cast; ring
        · have hz : (q : ZMod n) ≠ (p : ZMod n) := fun h => hmod (hiff.mp h)
          simp only [eq_false hmod, eq_false hz, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
  -- Take real part, bound by absolute values, apply weighted AM-GM, and symmetrize.
  have hre := congrArg Complex.re htot_eq
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  have hpref_nn : 0 ≤ 2 * Real.sqrt Real.pi * T * (n.totient : ℝ) := by positivity
  have hsum_le :
      (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
        (b p * starRingEnd ℂ (b q)) *
          ((Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ) : ℂ)).re ≤
      ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 *
        ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) := by
    have h1 :
        (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          (b p * starRingEnd ℂ (b q)) *
            ((Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) : ℝ) : ℂ)).re ≤
        ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          ‖b p‖ * ‖b q‖ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) := by
      refine (Complex.re_le_norm _).trans
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    have hamgm : ∀ p ∈ S, ∀ q ∈ S,
        ‖b p‖ * ‖b q‖ ≤
          (1 / 2 : ℝ) * ((p : ℝ) * ‖b p‖ ^ 2 * (q : ℝ)⁻¹ + (q : ℝ) * ‖b q‖ ^ 2 * (p : ℝ)⁻¹) := by
      intro p hp q hq
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS_pos p hp)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hS_pos q hq)
      have hsq : 0 ≤ ((p : ℝ) * ‖b p‖ - (q : ℝ) * ‖b q‖) ^ 2 := sq_nonneg _
      have hmul : 2 * (p : ℝ) * (q : ℝ) * (‖b p‖ * ‖b q‖) ≤
          (p : ℝ) ^ 2 * ‖b p‖ ^ 2 + (q : ℝ) ^ 2 * ‖b q‖ ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ) * (q : ℝ))
      have hlhs : 2 * (p : ℝ) * (q : ℝ) * (‖b p‖ * ‖b q‖) / (2 * (p : ℝ) * (q : ℝ)) =
          ‖b p‖ * ‖b q‖ := by field_simp [hp_pos.ne', hq_pos.ne']
      have hrhs : ((p : ℝ) ^ 2 * ‖b p‖ ^ 2 + (q : ℝ) ^ 2 * ‖b q‖ ^ 2) / (2 * (p : ℝ) * (q : ℝ)) =
          (1 / 2 : ℝ) * ((p : ℝ) * ‖b p‖ ^ 2 * (q : ℝ)⁻¹ + (q : ℝ) * ‖b q‖ ^ 2 * (p : ℝ)⁻¹) := by
        field_simp [hp_pos.ne', hq_pos.ne']
      linarith
    have h2 :
        ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          ‖b p‖ * ‖b q‖ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) ≤
        (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
            (p : ℝ) * ‖b p‖ ^ 2 * (q : ℝ)⁻¹ *
              Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)) +
        (1 / 2 : ℝ) * (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
            (q : ℝ) * ‖b q‖ ^ 2 * (p : ℝ)⁻¹ *
              Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
      have hexp_nn : 0 ≤ Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) :=
        (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_right (hamgm p hp q hqS) hexp_nn
      linarith
    have hsymm :
        (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          (q : ℝ) * ‖b q‖ ^ 2 * (p : ℝ)⁻¹ *
            Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)) =
        ∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          (p : ℝ) * ‖b p‖ ^ 2 * (q : ℝ)⁻¹ *
            Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS_pos p hp)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hS_pos q hq)
      have hlog_sq : (Real.log ((p : ℝ) / (q : ℝ))) ^ 2 = (Real.log ((q : ℝ) / (p : ℝ))) ^ 2 := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne']
        ring
      by_cases hmod : q ≡ p [MOD n]
      · have hmod' : p ≡ q [MOD n] := hmod.symm
        simp only [eq_true hmod, eq_true hmod', ↓reduceIte, hlog_sq]
      · have hmod' : ¬ p ≡ q [MOD n] := fun h => hmod h.symm
        simp only [eq_false hmod, eq_false hmod', ↓reduceIte]
    have h3 :
        (∑ p ∈ S, ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
          (p : ℝ) * ‖b p‖ ^ 2 * (q : ℝ)⁻¹ *
            Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)) =
        ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 *
          ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
            (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith
  rw [hre]
  exact mul_le_mul_of_nonneg_left hsum_le hpref_nn

/-- **Gaussian prime hybrid large sieve** at fixed modulus `n ≥ 1`, height `T ≥ 2`:
for any finite set `S` of primes `p ≥ X₁ ≥ (n * T) ^ 3` coprime to `n` and coefficients `b : ℕ → ℂ`,
`∑_{χ mod n} ∫_{-∞}^{∞} exp(-t^2 / (4 T^2)) ‖∑_{p ∈ S} b p * χ p * p^{-i t}‖^2 dt`
`≤ C_LS * (1 / log (n * T) + n * T / X₁) * ∑_{p ∈ S} p * ‖b p‖^2`. -/
theorem exists_prime_hybrid_large_sieve_gaussian :
    ∃ C_LS : ℝ, 0 < C_LS ∧
      ∀ {n : ℕ} [NeZero n] {T X₁ : ℝ}, 2 ≤ T → ((n : ℝ) * T) ^ 3 ≤ X₁ →
        ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ X₁ ≤ (p : ℝ) ∧ Nat.Coprime p n) →
          ∀ (b : ℕ → ℂ),
            ∑ χ : DirichletCharacter ℂ n,
                ∫ t : ℝ, Real.exp (-t ^ 2 / (4 * T ^ 2)) *
                  ‖∑ p ∈ S, b p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
              C_LS * (1 / Real.log ((n : ℝ) * T) + (n : ℝ) * T / X₁) *
                ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 := by
  obtain ⟨C_K, hCK_pos, hK⟩ := exists_kernel_sum_ap_le
  refine ⟨2 * Real.sqrt Real.pi * C_K, by positivity,
    fun {n} _ {T X₁} hT hX₁ S hS b => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hS_pos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hS_cop : ∀ p ∈ S, Nat.Coprime p n := fun p hp => (hS p hp).2.2
  have h1 := sum_char_gaussian_integral_le hT_pos S hS_pos hS_cop b
  refine h1.trans ?_
  calc 2 * Real.sqrt Real.pi * T * (n.totient : ℝ) *
        ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 *
          ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
            (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)
      = 2 * Real.sqrt Real.pi *
          ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 *
            (T * (n.totient : ℝ) *
              ∑ q ∈ S.filter (fun q => q ≡ p [MOD n]),
                (q : ℝ)⁻¹ * Real.exp (-T ^ 2 * (Real.log ((q : ℝ) / (p : ℝ))) ^ 2)) := by
          rw [mul_assoc, mul_assoc]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 2 * Real.sqrt Real.pi *
          ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 *
            (C_K * (1 / Real.log ((n : ℝ) * T) + (n : ℝ) * T / X₁)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hK hT hX₁ S hS p hp) (by positivity)
    _ = 2 * Real.sqrt Real.pi * C_K *
          (1 / Real.log ((n : ℝ) * T) + (n : ℝ) * T / X₁) *
          ∑ p ∈ S, (p : ℝ) * ‖b p‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring

end Papers.arxiv_2202_07961

end

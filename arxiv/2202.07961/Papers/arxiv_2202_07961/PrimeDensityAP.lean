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

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2202_07961.Algorithms
public import Papers.arxiv_2202_07961.Bounds
public import Papers.arxiv_2202_07961.PrimeDensityGRH

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Papers.arxiv_2202_07961.ExplicitFormulaTruncated
import Papers.arxiv_2202_07961.LandauPageRegion
import Papers.arxiv_2202_07961.LinnikDensity
import Papers.arxiv_2202_07961.LinnikDeuringHeilbronn
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero

/-!
# Unconditional Primes in Arithmetic Progressions (`arXiv:2202.07961`)

This module proves Part 2 of Theorem `th:prime_density` (`corp.tex:39-40`) of N. Balaji, K. Nosan,
M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical Expressions"* (`arXiv:2202.07961`),
unconditionally on standard Lean axioms.

## Main results

- `prime_density_unconditional`: Theorem `th:prime_density` Part 2 (`corp.tex:39-40`): effective
  positive constants `c₁, c₂ > 0` such that `π_{n,a}(x) ≥ c₂ * x / (φ(n) * √x * log x)` for all
  `0 < n`, `Nat.Coprime a n`, `2 ≤ x`, and `n < c₁ * x ^ c₁`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex Filter Topology Real ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2202_07961

/-! ### 1. Elementary helper inequalities for the unconditional explicit formula -/

/-- Upper bound on the Siegel-zero contribution `x^(β + 1) / (β * (β + 1))` relative to `x^2 / 2`:
for `β ∈ [3 / 4, 1)` and `x ≥ exp 6`,
`x ^ (β + 1) / (β * (β + 1)) ≤ (x ^ 2 / 2) * exp (-((1 - β) * log x) / 2)`. -/
private lemma siegel_zero_riesz_le {x β : ℝ} (hx : Real.exp 6 ≤ x)
    (hβ_lo : 3 / 4 ≤ β) (hβ_hi : β < 1) :
    x ^ (β + 1) / (β * (β + 1)) ≤
      (x ^ 2 / 2) * Real.exp (-((1 - β) * Real.log x) / 2) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 6) hx
  have hlogx_ge6 : 6 ≤ Real.log x := by
    calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 6) hx
  have h1mβ : 0 < 1 - β := by linarith
  have hfac : 2 / (β * (β + 1)) ≤ Real.exp (3 * (1 - β)) := by
    have h1 : 2 / (β * (β + 1)) ≤ 1 + 3 * (1 - β) := by
      rw [div_le_iff₀ (by positivity)]
      have hcub : (1 + 3 * (1 - β)) * (β * (β + 1)) - 2 =
          (1 - β) * (3 - 8 * (1 - β) + 3 * (1 - β) ^ 2) := by ring
      have hpos : 0 ≤ 3 - 8 * (1 - β) + 3 * (1 - β) ^ 2 := by nlinarith [sq_nonneg (1 - β)]
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (3 * (1 - β))])
  have hpow : x ^ (β + 1) = x ^ 2 * Real.exp (-((1 - β) * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx_pos, show x ^ 2 = Real.exp (2 * Real.log x) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hx_pos],
      ← Real.exp_add]
    congr 1; ring
  have hexp_comb : Real.exp (3 * (1 - β)) * Real.exp (-((1 - β) * Real.log x)) ≤
      Real.exp (-((1 - β) * Real.log x) / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc x ^ (β + 1) / (β * (β + 1))
      = (x ^ 2 / 2) * ((2 / (β * (β + 1))) * Real.exp (-((1 - β) * Real.log x))) := by
        rw [hpow]; ring
    _ ≤ (x ^ 2 / 2) * (Real.exp (3 * (1 - β)) * Real.exp (-((1 - β) * Real.log x))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le) (by positivity)
    _ ≤ (x ^ 2 / 2) * Real.exp (-((1 - β) * Real.log x) / 2) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)

/-- Elementary lower bound `min 1 (2 * u) / 4 ≤ 1 - exp (-u)` for `u ≥ 0`. -/
private lemma min_one_div_four_le_one_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    min 1 (2 * u) / 4 ≤ 1 - Real.exp (-u) := by
  have hexp_le : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have h1 : u / (1 + u) ≤ 1 - Real.exp (-u) := by
    have hsub : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      have hne : (1 + u) ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  by_cases hu1 : u ≤ 1
  · have h2 : u / 2 ≤ u / (1 + u) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have h3 : min 1 (2 * u) / 4 ≤ (2 * u) / 4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  · push Not at hu1
    have h2 : 1 / 2 ≤ u / (1 + u) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h3 : min 1 (2 * u) / 4 ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith

/-- Non-exceptional zero-sum bound via Gallagher's log-free zero-density estimate:
given `N ≥ 1`, `T ≥ 2`, `x ≥ 2`, a gap `0 < Δ ≤ 1` such that all zeros in `Zrem χ` satisfy
`Δ ≤ 1 - Re ρ`, and `Real.log x ≥ (2 * A_ZD + 4) * ℒ` (where `ℒ = log (N * T)`),
`∑_{χ mod N} ∑_{ρ ∈ Zrem χ} zeroOrder ρ * ‖x^(ρ + 1) / (ρ * (ρ + 1))‖`
`≤ 8 * C_ZD * exp A_ZD * x ^ 2 * exp (-Δ * log x / 2)`. -/
private lemma sum_non_exc_zeros_riesz_le {C_ZD A_ZD : ℝ} (hCZD_pos : 0 < C_ZD) (hAZD_pos : 0 < A_ZD)
    (hZD : ∀ (N : ℕ) [NeZero N] {T σ : ℝ}, 2 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ χ : DirichletCharacter ℂ N,
          ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σ ≤ ρ.re),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ)) ≤
        C_ZD * ((N : ℝ) * T) ^ (A_ZD * (1 - σ)))
    {N : ℕ} [NeZero N] {T x Δ : ℝ} (hT : 2 ≤ T) (hx : 2 ≤ x) (hΔ_pos : 0 < Δ)
    (hlogx_big : (2 * A_ZD + 4) * (Real.log (N : ℝ) + Real.log T) ≤ Real.log x)
    (Zrem : DirichletCharacter ℂ N → Finset ℂ)
    (hZrem_sub : ∀ χ, Zrem χ ⊆ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤
      ‖ρ‖))
    (hZrem_gap : ∀ χ, ∀ ρ ∈ Zrem χ, Δ ≤ 1 - ρ.re) :
    (∑ χ : DirichletCharacter ℂ N,
        ∑ ρ ∈ Zrem χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
          ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) ≤
      8 * C_ZD * Real.exp A_ZD * x ^ 2 * Real.exp (-Δ * Real.log x / 2) := by
  classical
  have hN1 : 1 ≤ N := NeZero.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNT_ge2 : (2 : ℝ) ≤ (N : ℝ) * T := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    nlinarith
  have hNT_pos : 0 < (N : ℝ) * T := by linarith
  set ℒ : ℝ := Real.log (N : ℝ) + Real.log T
  have hℒ_eq : ℒ = Real.log ((N : ℝ) * T) := (Real.log_mul hN_pos.ne' (by linarith)).symm
  have hℒ_pos : 0 < ℒ := by
    rw [hℒ_eq]; exact Real.log_pos (by linarith)
  have hx_pos : 0 < x := by linarith
  -- Pointwise bound: for `ρ ∈ Zrem χ`, `‖x^(ρ + 1) / (ρ * (ρ + 1))‖ ≤ 4 * x ^ 2 * x ^ (-(1 -
  -- ρ.re))`.
  have hpt_norm : ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ), ρ ∈ Zrem χ →
      ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤ 4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x) := by
    intro χ ρ hρ
    have hmem := Finset.mem_filter.mp (hZrem_sub χ hρ)
    have hρ0 := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp hmem.1 |>.1
    have hstrip := (dirichletPrimLData χ).re_mem_Ioo_of_zero hρ0
    have hnorm1 : (1 / 2 : ℝ) ≤ ‖ρ‖ := hmem.2
    have hnorm2 : (1 : ℝ) ≤ ‖ρ + 1‖ := by
      have h1 := Complex.abs_re_le_norm (ρ + 1)
      have hre : (ρ + 1).re = ρ.re + 1 := by simp
      rw [hre, abs_of_pos (by linarith [hstrip.1])] at h1; linarith [hstrip.1]
    have hden_ge : (1 / 2 : ℝ) ≤ ‖ρ‖ * ‖ρ + 1‖ := by nlinarith
    have hpow_eq : x ^ (ρ.re + 1) = x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx_pos, show x ^ 2 = Real.exp (2 * Real.log x) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hx_pos],
        ← Real.exp_add]
      congr 1; ring
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.add_re,
      Complex.one_re, hpow_eq]
    calc (x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) / (‖ρ‖ * ‖ρ + 1‖)
        ≤ (x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = 2 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x) := by ring
      _ ≤ 4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x) := by
        nlinarith [Real.exp_pos (-(1 - ρ.re) * Real.log x)]
  -- Partition `Zrem χ` into shells `j ∈ range (⌈ℒ⌉₊ + 1)` with `Δ + j / ℒ ≤ 1 - ρ.re < Δ + (j+1) /
  -- ℒ`.
  set R : ℕ := ⌈ℒ⌉₊ + 1
  let sh : DirichletCharacter ℂ N → ℕ → Finset ℂ := fun χ j =>
    (Zrem χ).filter fun ρ => Δ + (j : ℝ) / ℒ ≤ 1 - ρ.re ∧ 1 - ρ.re < Δ + ((j + 1 : ℕ) : ℝ) / ℒ
  have hcov : ∀ χ : DirichletCharacter ℂ N, Zrem χ ⊆ (Finset.range R).biUnion (sh χ) := by
    intro χ ρ hρ
    have hρ0 := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp
      (Finset.mem_filter.mp (hZrem_sub χ hρ)).1 |>.1
    have hstrip := (dirichletPrimLData χ).re_mem_Ioo_of_zero hρ0
    have hgap := hZrem_gap χ ρ hρ
    have harg_nn : 0 ≤ (1 - ρ.re - Δ) * ℒ := mul_nonneg (by linarith) hℒ_pos.le
    set j : ℕ := ⌊(1 - ρ.re - Δ) * ℒ⌋₊
    have hj_lt : j < R := by
      have h1 : (1 - ρ.re - Δ) * ℒ ≤ ℒ := by nlinarith [hstrip.1]
      have h2 : j ≤ ⌈ℒ⌉₊ := (Nat.floor_mono h1).trans (Nat.floor_le_ceil _)
      dsimp only [R]; omega
    have hlo : Δ + (j : ℝ) / ℒ ≤ 1 - ρ.re := by
      have := Nat.floor_le harg_nn
      have hdiv := div_le_div_of_nonneg_right this hℒ_pos.le
      rw [mul_div_cancel_right₀ _ hℒ_pos.ne'] at hdiv; linarith
    have hhi : 1 - ρ.re < Δ + ((j + 1 : ℕ) : ℝ) / ℒ := by
      have := Nat.lt_floor_add_one ((1 - ρ.re - Δ) * ℒ)
      have hdiv := div_lt_div_of_pos_right this hℒ_pos
      rw [mul_div_cancel_right₀ _ hℒ_pos.ne'] at hdiv; push_cast; linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hρ, hlo, hhi⟩⟩
  -- Bound each shell `j` via `hZD` at `σ_j = max 0 (1 - Δ - (j + 1) / ℒ)`.
  have hsh_bd : ∀ j ∈ Finset.range R,
      (∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
        (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x))) ≤
      4 * C_ZD * Real.exp A_ZD * x ^ 2 * Real.exp (-Δ * Real.log x / 2) *
        (Real.exp (-2)) ^ j := by
    intro j _
    set σj : ℝ := max 0 (1 - Δ - ((j + 1 : ℕ) : ℝ) / ℒ)
    have hσj0 : 0 ≤ σj := le_max_left _ _
    have hσj1 : σj ≤ 1 := max_le zero_le_one (by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / ℒ := by positivity
      linarith)
    have h1mσj : 1 - σj ≤ Δ + ((j + 1 : ℕ) : ℝ) / ℒ := by
      have : 1 - Δ - ((j + 1 : ℕ) : ℝ) / ℒ ≤ σj := le_max_right _ _
      linarith
    have hsub_σj : ∀ χ : DirichletCharacter ℂ N,
        sh χ j ⊆ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => σj ≤ ρ.re) := by
      intro χ ρ hρ
      obtain ⟨hρZ, _, hhi⟩ := Finset.mem_filter.mp hρ
      have hρF := (Finset.mem_filter.mp (hZrem_sub χ hρZ)).1
      have hstrip := (dirichletPrimLData χ).re_mem_Ioo_of_zero
        (((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp hρF).1
      exact Finset.mem_filter.mpr ⟨hρF, max_le hstrip.1.le (by linarith)⟩
    have hcnt : ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j,
      ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
        C_ZD * Real.exp (A_ZD * (Δ * ℒ + (j : ℝ) + 1)) := by
      have h1 : ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j,
        ((dirichletPrimLData χ).zeroOrder ρ : ℝ) ≤
          C_ZD * ((N : ℝ) * T) ^ (A_ZD * (1 - σj)) :=
        (Finset.sum_le_sum fun χ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (hsub_σj χ) fun _ _ _ => Nat.cast_nonneg _).trans
          (hZD N hT hσj0 hσj1)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCZD_pos.le)
      rw [Real.rpow_def_of_pos hNT_pos, ← hℒ_eq]
      refine Real.exp_le_exp.mpr ?_
      have hmul : ℒ * (1 - σj) ≤ Δ * ℒ + (j : ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_left h1mσj hℒ_pos.le
        have heq : ℒ * (Δ + ((j + 1 : ℕ) : ℝ) / ℒ) = Δ * ℒ + (j : ℝ) + 1 := by
          push_cast; field_simp [hℒ_pos.ne']; ring
        linarith
      nlinarith
    have hterm_le : ∀ χ : DirichletCharacter ℂ N, ∀ ρ ∈ sh χ j,
        ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (4 * x ^ 2 * Real.exp (-(1 -
          ρ.re) * Real.log x)) ≤
          ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
            (4 * x ^ 2 * Real.exp (-(Δ + (j : ℝ) / ℒ) * Real.log x)) := by
      intro χ ρ hρ
      have hlo := (Finset.mem_filter.mp hρ).2.1
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hexp := Real.exp_le_exp.mpr (by nlinarith : -(1 - ρ.re) * Real.log x ≤
        -(Δ + (j : ℝ) / ℒ) * Real.log x)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
        (Nat.cast_nonneg _)
    have hexp_comb :
        Real.exp (A_ZD * (Δ * ℒ + (j : ℝ) + 1)) * Real.exp (-(Δ + (j : ℝ) / ℒ) * Real.log x) ≤
          Real.exp A_ZD * Real.exp (-Δ * Real.log x / 2) * (Real.exp (-2)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : A_ZD * (Δ * ℒ) - Δ * Real.log x ≤ -Δ * Real.log x / 2 := by nlinarith
      have h2 : A_ZD * (j : ℝ) - ((j : ℝ) / ℒ) * Real.log x ≤ (j : ℝ) * (-2) := by
        have hdiv : 2 * A_ZD + 4 ≤ Real.log x / ℒ := (le_div_iff₀ hℒ_pos).mpr hlogx_big
        have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (α := ℝ) j)
        have heq : (j : ℝ) * (Real.log x / ℒ) = ((j : ℝ) / ℒ) * Real.log x := by ring
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      linarith
    calc ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j,
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x))
        ≤ ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j,
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (4 * x ^ 2 * Real.exp (-(Δ + (j : ℝ) / ℒ) * Real.log x)) :=
          Finset.sum_le_sum fun χ _ => Finset.sum_le_sum (hterm_le χ)
      _ = (∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j, ((dirichletPrimLData χ).zeroOrder ρ : ℝ)) *
            (4 * x ^ 2 * Real.exp (-(Δ + (j : ℝ) / ℒ) * Real.log x)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (C_ZD * Real.exp (A_ZD * (Δ * ℒ + (j : ℝ) + 1))) *
            (4 * x ^ 2 * Real.exp (-(Δ + (j : ℝ) / ℒ) * Real.log x)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 4 * C_ZD * x ^ 2 *
            (Real.exp (A_ZD * (Δ * ℒ + (j : ℝ) + 1)) *
              Real.exp (-(Δ + (j : ℝ) / ℒ) * Real.log x)) := by ring
      _ ≤ 4 * C_ZD * x ^ 2 * (Real.exp A_ZD * Real.exp (-Δ * Real.log x / 2) * (Real.exp (-2)) ^ j)
        :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
      _ = _ := by ring
  -- Sum over `j ∈ range R` (`∑ (e^-2)^j ≤ 2`).
  have hgeom : ∑ j ∈ Finset.range R, (Real.exp (-2)) ^ j ≤ 2 := by
    have he2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have hle : ∑ j ∈ Finset.range R, (Real.exp (-2)) ^ j ≤ ∑ j ∈ Finset.range R, (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Real.exp_pos _).le he2 j
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) R] at hle
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R := by positivity
    linarith [show ((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ R by ring]
  have hbiU : ∀ χ : DirichletCharacter ℂ N,
      ∑ ρ ∈ (Finset.range R).biUnion (sh χ),
          ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (4 * x ^ 2 * Real.exp (-(1 -
            ρ.re) * Real.log x)) ≤
        ∑ j ∈ Finset.range R, ∑ ρ ∈ sh χ j,
          ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * (4 * x ^ 2 * Real.exp (-(1 -
            ρ.re) * Real.log x)) := by
    intro χ
    have haux : ∀ s : Finset ℕ,
        ∑ ρ ∈ s.biUnion (sh χ),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) ≤
          ∑ j ∈ s, ∑ ρ ∈ sh χ j,
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have h1 := Finset.sum_union_inter (s₁ := sh χ a) (s₂ := s.biUnion (sh χ))
            (f := fun ρ => ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)))
          have hnn : 0 ≤ ∑ ρ ∈ sh χ a ∩ s.biUnion (sh χ),
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
                (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
    exact haux (Finset.range R)
  calc ∑ χ : DirichletCharacter ℂ N,
          ∑ ρ ∈ Zrem χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
            ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖
      ≤ ∑ χ : DirichletCharacter ℂ N,
          ∑ ρ ∈ Zrem χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
            (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) :=
        Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ρ hρ =>
          mul_le_mul_of_nonneg_left (hpt_norm χ ρ hρ) (Nat.cast_nonneg _)
    _ ≤ ∑ χ : DirichletCharacter ℂ N,
          ∑ ρ ∈ (Finset.range R).biUnion (sh χ),
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
              (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) :=
        Finset.sum_le_sum fun χ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (hcov χ) fun _ _ _ => by positivity
    _ ≤ ∑ χ : DirichletCharacter ℂ N, ∑ j ∈ Finset.range R, ∑ ρ ∈ sh χ j,
          ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
            (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) :=
        Finset.sum_le_sum fun χ _ => hbiU χ
    _ = ∑ j ∈ Finset.range R, ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ sh χ j,
          ((dirichletPrimLData χ).zeroOrder ρ : ℝ) *
            (4 * x ^ 2 * Real.exp (-(1 - ρ.re) * Real.log x)) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range R,
          4 * C_ZD * Real.exp A_ZD * x ^ 2 * Real.exp (-Δ * Real.log x / 2) *
            (Real.exp (-2)) ^ j := Finset.sum_le_sum hsh_bd
    _ = 4 * C_ZD * Real.exp A_ZD * x ^ 2 * Real.exp (-Δ * Real.log x / 2) *
          ∑ j ∈ Finset.range R, (Real.exp (-2)) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * C_ZD * Real.exp A_ZD * x ^ 2 * Real.exp (-Δ * Real.log x / 2) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 * C_ZD * Real.exp A_ZD * x ^ 2 * Real.exp (-Δ * Real.log x / 2) := by ring

/-! ### 2. Unconditional Primes in Arithmetic Progressions (`th:prime_density` Part 2) -/

private lemma primeDensityAP_err_tr_le {n : ℕ} {C_tr K_T B_x c₁ x T : ℝ}
    (hn : 0 < n) (hCtr_pos : 0 < C_tr)
    (hKT_ge2 : 2 ≤ K_T) (hKT_sq : (1280000 * C_tr + 100) ^ 2 ≤ K_T)
    (hBx_100 : 100 ≤ B_x) (hBx_tr : Real.log (10 ^ 9 * (C_tr + 1) + 10) * 16 ≤ B_x)
    (hc₁_le16 : c₁ ≤ 1 / 16) (hc₁_lt1 : c₁ < 1)
    (hx2 : 2 ≤ x) (hnc₁ : (n : ℝ) < c₁ * x ^ c₁)
    (hlogx_ge_Bx : B_x ≤ Real.log x) (hlogn_lt : Real.log (n : ℝ) ≤ c₁ * Real.log x)
    (hT_eq : T = K_T * (n : ℝ) ^ 4) :
    (n.totient : ℝ) *
      (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
          x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
        4 * x * Real.log (n : ℝ) * Real.log x) ≤
    (1 / (64000 * (n : ℝ))) * x ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have hKT_pos : 0 < K_T := by linarith
  have hphi_le : (n.totient : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.totient_le n)
  have hlogx_ge100 : 100 ≤ Real.log x := hBx_100.trans hlogx_ge_Bx
  have hT_ge2 : 2 ≤ T := by rw [hT_eq]; nlinarith [one_le_pow₀ hn1 (n := 4)]
  have hlogx2_le : Real.log (x + 2) ≤ 2 * Real.log x := by
    have : x + 2 ≤ x ^ 2 := by nlinarith
    calc Real.log (x + 2) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hT_term : (n : ℝ) * (C_tr * (x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T)) ≤
      (1 / (128000 * (n : ℝ))) * x ^ 2 := by
    have hlogT2 : Real.log (n : ℝ) + Real.log (T + 2) ≤ (Real.sqrt K_T + 5) * (n : ℝ) := by
      have hT2_le : T + 2 ≤ 2 * K_T * (n : ℝ) ^ 4 := by
        rw [hT_eq]; nlinarith [one_le_pow₀ hn1 (n := 4)]
      have hlog2K : Real.log (2 * K_T) ≤ Real.sqrt K_T + 1 := by
        have h3 : Real.log 2 ≤ 1 := by
          calc Real.log 2 ≤ Real.log (Real.exp 1) :=
                Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
            _ = 1 := Real.log_exp 1
        have h4 : Real.log (2 * K_T) = Real.log 2 + Real.log K_T :=
          Real.log_mul (by norm_num) hKT_pos.ne'
        have hq4 : Real.log K_T ≤ Real.sqrt K_T := by
          set u := K_T ^ (1 / 4 : ℝ)
          have hu_pos : 0 < u := Real.rpow_pos_of_pos hKT_pos _
          have hu2 : u ^ 2 = Real.sqrt K_T := by
            rw [Real.sqrt_eq_rpow]; dsimp only [u]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hKT_pos.le]; norm_num
          have hlog4 : Real.log K_T = 4 * Real.log u := by
            dsimp only [u]; rw [Real.log_rpow hKT_pos]; ring
          have hlu := Real.log_le_sub_one_of_pos hu_pos
          nlinarith [sq_nonneg (u - 2)]
        linarith
      have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
      have hlogT_le : Real.log (T + 2) ≤ Real.log (2 * K_T) + 4 * Real.log (n : ℝ) := by
        calc Real.log (T + 2) ≤ Real.log (2 * K_T * (n : ℝ) ^ 4) :=
              Real.log_le_log (by linarith) hT2_le
          _ = Real.log (2 * K_T) + Real.log ((n : ℝ) ^ 4) :=
              Real.log_mul (by positivity) (pow_ne_zero 4 hn_pos.ne')
          _ = Real.log (2 * K_T) + 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring
      nlinarith [Real.sqrt_nonneg K_T]
    have hKT_bd : C_tr * (Real.sqrt K_T + 5) / K_T ≤ 1 / 128000 := by
      have hsqKT : 1280000 * C_tr + 100 ≤ Real.sqrt K_T :=
        (Real.le_sqrt (by positivity) hKT_pos.le).mpr hKT_sq
      have hsq : Real.sqrt K_T * Real.sqrt K_T = K_T := Real.mul_self_sqrt hKT_pos.le
      rw [div_le_div_iff₀ hKT_pos (by norm_num)]
      nlinarith [Real.sqrt_nonneg K_T]
    have hrew : (n : ℝ) * (C_tr * (x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T)) =
        (C_tr * (Real.log (n : ℝ) + Real.log (T + 2)) / (K_T * (n : ℝ) ^ 3)) * x ^ 2 := by
      rw [hT_eq]; field_simp [hKT_pos.ne', hn_pos.ne']
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
    calc C_tr * (Real.log (n : ℝ) + Real.log (T + 2)) / (K_T * (n : ℝ) ^ 3)
        ≤ C_tr * ((Real.sqrt K_T + 5) * (n : ℝ)) / (K_T * (n : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT2 hCtr_pos.le)
            (by positivity)
      _ = (C_tr * (Real.sqrt K_T + 5) / K_T) / (n : ℝ) ^ 2 := by
          field_simp [hKT_pos.ne', hn_pos.ne']
      _ ≤ (1 / 128000) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hKT_bd (sq_nonneg _)
      _ ≤ (1 / 128000) / (n : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hn_pos (by nlinarith)
      _ = 1 / (128000 * (n : ℝ)) := by ring
  have hlow_term : (n : ℝ) * (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1)) +
        4 * x * Real.log (n : ℝ) * Real.log x) ≤
      (1 / (128000 * (n : ℝ))) * x ^ 2 := by
    have hlogx_pow : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
      have h := Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 16)
      linarith [show x ^ (1 / 16 : ℝ) / (1 / 16) = 16 * x ^ (1 / 16 : ℝ) by ring]
    have hn2_le : (n : ℝ) ^ 2 ≤ x ^ (1 / 8 : ℝ) := by
      have h1 : (n : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
        calc (n : ℝ) ≤ c₁ * x ^ c₁ := hnc₁.le
          _ ≤ 1 * x ^ (1 / 16 : ℝ) :=
              mul_le_mul hc₁_lt1.le (Real.rpow_le_rpow_of_exponent_le (by linarith) hc₁_le16)
                (by positivity) zero_le_one
          _ = x ^ (1 / 16 : ℝ) := one_mul _
      calc (n : ℝ) ^ 2 ≤ (x ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hn_pos.le h1 2
        _ = x ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hx_18 : 10 ^ 9 * (C_tr + 1) ≤ x ^ (1 / 16 : ℝ) := by
      have h1 : Real.log (10 ^ 9 * (C_tr + 1) + 10) ≤ Real.log x / 16 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (hBx_tr.trans hlogx_ge_Bx)
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), show Real.log x / 16 = Real.log x * (1 / 16 : ℝ) by ring,
        ← Real.rpow_def_of_pos hx_pos] at h2
      linarith
    have hlogn_le_x : Real.log (n : ℝ) ≤ Real.log x := by
      calc Real.log (n : ℝ) ≤ c₁ * Real.log x := hlogn_lt
        _ ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right hc₁_lt1.le (by linarith)
        _ = Real.log x := one_mul _
    have hlogn_le_logx : Real.log (n : ℝ) + 1 ≤ 2 * Real.log x := by linarith
    have h1 : (n : ℝ) * (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1)) +
          4 * x * Real.log (n : ℝ) * Real.log x) ≤
        4 * (C_tr + 1) * (n : ℝ) * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by
      have hx_le : x ≤ x ^ (3 / 2 : ℝ) :=
        (Real.rpow_one x).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have ht1 : C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1)) ≤
          4 * C_tr * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by
        have hmul : Real.log (x + 2) * (Real.log (n : ℝ) + 1) ≤ 4 * (Real.log x) ^ 2 := by
          calc Real.log (x + 2) * (Real.log (n : ℝ) + 1)
              ≤ (2 * Real.log x) * (2 * Real.log x) :=
                mul_le_mul hlogx2_le hlogn_le_logx (by linarith [Real.log_nonneg hn1])
                  (by linarith)
            _ = 4 * (Real.log x) ^ 2 := by ring
        calc C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1))
            = (C_tr * x ^ (3 / 2 : ℝ)) * (Real.log (x + 2) * (Real.log (n : ℝ) + 1)) := by ring
          _ ≤ (C_tr * x ^ (3 / 2 : ℝ)) * (4 * (Real.log x) ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 4 * C_tr * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
      have ht2 : 4 * x * Real.log (n : ℝ) * Real.log x ≤
          4 * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        have hlogx_nn : 0 ≤ Real.log x := by linarith
        calc 4 * x * Real.log (n : ℝ) * Real.log x
            ≤ 4 * x ^ (3 / 2 : ℝ) * Real.log x * Real.log x := by gcongr
          _ = 4 * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
      calc (n : ℝ) * (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1)) +
              4 * x * Real.log (n : ℝ) * Real.log x)
          ≤ (n : ℝ) * (4 * C_tr * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 +
              4 * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hn_pos.le
        _ = 4 * (C_tr + 1) * (n : ℝ) * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
    have h2 : 4 * (C_tr + 1) * (n : ℝ) ^ 2 * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 ≤
        (1 / 128000) * x ^ 2 := by
      have hsq_log : (Real.log x) ^ 2 ≤ 256 * x ^ (1 / 8 : ℝ) := by
        calc (Real.log x) ^ 2 ≤ (16 * x ^ (1 / 16 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hlogx_pow 2
          _ = 256 * (x ^ (1 / 16 : ℝ)) ^ 2 := by ring
          _ = 256 * x ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      have hprod_x : x ^ (1 / 16 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (3 / 2 : ℝ) * x ^ (1 / 8 : ℝ) ≤
          x ^ 2 := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        calc x ^ ((1 / 16 : ℝ) + 1 / 8 + 3 / 2 + 1 / 8) ≤ x ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 4 * (C_tr + 1) * (n : ℝ) ^ 2 * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2
          ≤ 4 * (C_tr + 1) * x ^ (1 / 8 : ℝ) * x ^ (3 / 2 : ℝ) * (256 * x ^ (1 / 8 : ℝ)) := by
            gcongr
        _ = 1024 * (C_tr + 1) * (x ^ (1 / 8 : ℝ) * x ^ (3 / 2 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
        _ ≤ (1 / 128000) * (10 ^ 9 * (C_tr + 1)) *
              (x ^ (1 / 8 : ℝ) * x ^ (3 / 2 : ℝ) * x ^ (1 / 8 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
        _ ≤ (1 / 128000) * x ^ (1 / 16 : ℝ) *
              (x ^ (1 / 8 : ℝ) * x ^ (3 / 2 : ℝ) * x ^ (1 / 8 : ℝ)) := by
            gcongr
        _ = (1 / 128000) *
              (x ^ (1 / 16 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (3 / 2 : ℝ) * x ^ (1 / 8 : ℝ)) := by
            ring
        _ ≤ (1 / 128000) * x ^ 2 := mul_le_mul_of_nonneg_left hprod_x (by norm_num)
    refine h1.trans ?_
    have hdiv := div_le_div_of_nonneg_right h2 hn_pos.le
    have hlhs : 4 * (C_tr + 1) * (n : ℝ) ^ 2 * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 / (n : ℝ) =
        4 * (C_tr + 1) * (n : ℝ) * x ^ (3 / 2 : ℝ) * (Real.log x) ^ 2 := by
      field_simp [hn_pos.ne']
    have hrhs : (1 / 128000) * x ^ 2 / (n : ℝ) = (1 / (128000 * (n : ℝ))) * x ^ 2 := by ring
    linarith
  have hphi_mul : (n.totient : ℝ) *
      (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
          x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
        4 * x * Real.log (n : ℝ) * Real.log x) ≤
      (n : ℝ) * (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
          x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
        4 * x * Real.log (n : ℝ) * Real.log x) := by
    refine mul_le_mul_of_nonneg_right hphi_le ?_
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity
  have hadd : (1 / (128000 * (n : ℝ))) * x ^ 2 + (1 / (128000 * (n : ℝ))) * x ^ 2 =
      (1 / (64000 * (n : ℝ))) * x ^ 2 := by ring
  linarith [hphi_mul, hT_term, hlow_term]

private lemma primeDensityAP_riesz_to_primes {n a : ℕ} {c₁ x : ℝ}
    (hn : 0 < n) (hc₁_le16 : c₁ ≤ 1 / 16) (hc₁_lt1 : c₁ < 1)
    (hx2 : 2 ≤ x) (hnc₁ : (n : ℝ) < c₁ * x ^ c₁) (hlogx_ge100 : 100 ≤ Real.log x)
    (hriesz_lb : (1 / (32000 * (n : ℝ))) * x ^ 2 ≤
      (n.totient : ℝ) * rieszPsi1 (fun m => if m ≡ a [MOD n] then Λ m else 0) x) :
    (1 / 64000 : ℝ) * x / ((n.totient : ℝ) * Real.sqrt x * Real.log x) ≤
      (primesInAPCount n a x : ℝ) := by
  let apΛ : ℕ → ℝ := fun m => if m ≡ a [MOD n] then Λ m else 0
  have hapΛ_nn : ∀ m, 0 ≤ apΛ m := fun m => by
    dsimp only [apΛ]; split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hphi_le : (n.totient : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.totient_le n)
  have hriesz_ub : rieszPsi1 apΛ x ≤
      x * ((primesInAPCount n a x : ℝ) * Real.log x + Real.sqrt x * Real.log x) := by
    have hsplit_lt : rieszPsi1 apΛ x ≤
        x * ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x), apΛ m := by
      rw [rieszPsi1_eq_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_le : (m : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hx_pos.le)
      split_ifs with hlt
      · have : x - (m : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h := mul_le_mul_of_nonneg_left this (hapΛ_nn m)
        linarith
      · have heq : (m : ℝ) = x := le_antisymm hm_le (not_lt.mp hlt)
        rw [heq, sub_self, mul_zero]
    have hpart_sum :
        ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x), apΛ m ≤
          (primesInAPCount n a x : ℝ) * Real.log x + Real.sqrt x * Real.log x := by
      have hsub1 :
          ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x), apΛ m =
            (∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter Nat.Prime,
              apΛ m) +
            (∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
              (fun m => ¬ m.Prime), apΛ m) :=
        (Finset.sum_filter_add_sum_filter_not _ Nat.Prime apΛ).symm
      have hprime_le :
          ∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter Nat.Prime, apΛ m ≤
            (primesInAPCount n a x : ℝ) * Real.log x := by
        let Pset := (Finset.range (Nat.ceil x)).filter fun p => p.Prime ∧ p ≡ a [MOD n]
        have hsubP : (((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
            Nat.Prime).filter (fun m => m ≡ a [MOD n]) ⊆ Pset := by
          intro p hp
          obtain ⟨hp1, hmod⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp2, hpr⟩ := Finset.mem_filter.mp hp1
          obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hpr, hmod⟩
        have hrew : ∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter Nat.Prime,
              apΛ m =
            ∑ m ∈ (((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter Nat.Prime).filter
              (fun m => m ≡ a [MOD n]), Λ m :=
          (Finset.sum_filter (fun m => m ≡ a [MOD n]) Λ).symm
        rw [hrew]
        calc ∑ m ∈ (((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
                Nat.Prime).filter (fun m => m ≡ a [MOD n]), Λ m
            ≤ ∑ m ∈ Pset, Λ m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => vonMangoldt_nonneg
          _ ≤ ∑ _m ∈ Pset, Real.log x := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hpr_lt, hp_p, _⟩ := Finset.mem_filter.mp hp
              rw [vonMangoldt_apply_prime hp_p]
              exact Real.log_le_log (Nat.cast_pos.mpr hp_p.pos)
                (Nat.lt_ceil.mp (Finset.mem_range.mp hpr_lt)).le
          _ = (primesInAPCount n a x : ℝ) * Real.log x := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
      have hnp_le :
          ∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
            (fun m => ¬ m.Prime), apΛ m ≤ Real.sqrt x * Real.log x := by
        have hsubNP : ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
            (fun m => ¬ m.Prime) ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ m.Prime) := by
          intro m hm
          obtain ⟨hm1, hnp⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm1).1, hnp⟩
        calc ∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
                (fun m => ¬ m.Prime), apΛ m
            ≤ ∑ m ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ => (m : ℝ) < x)).filter
                (fun m => ¬ m.Prime), Λ m := Finset.sum_le_sum fun m _ => by
                  dsimp only [apΛ]; split_ifs <;> [exact le_rfl; exact vonMangoldt_nonneg]
          _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ m.Prime), Λ m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubNP fun _ _ _ => vonMangoldt_nonneg
          _ ≤ Real.sqrt x * Real.log x := sum_vonMangoldt_nonprime_le (by linarith)
      linarith
    exact hsplit_lt.trans (mul_le_mul_of_nonneg_left hpart_sum hx_pos.le)
  have hpp_sm : (n.totient : ℝ) * (Real.sqrt x * Real.log x) ≤ (1 / (64000 * (n : ℝ))) * x := by
    have hn_le_x16 : (n : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
      calc (n : ℝ) ≤ c₁ * x ^ c₁ := hnc₁.le
        _ ≤ 1 * x ^ (1 / 16 : ℝ) :=
            mul_le_mul hc₁_lt1.le (Real.rpow_le_rpow_of_exponent_le (by linarith) hc₁_le16)
              (by positivity) zero_le_one
        _ = x ^ (1 / 16 : ℝ) := one_mul _
    have hn2_le : (n : ℝ) ^ 2 ≤ x ^ (1 / 8 : ℝ) := by
      calc (n : ℝ) ^ 2 ≤ (x ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le_x16 2
        _ = x ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hlogx_le : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
      have h := Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 16)
      linarith [show x ^ (1 / 16 : ℝ) / (1 / 16) = 16 * x ^ (1 / 16 : ℝ) by ring]
    have hx14_ge : (1024000 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      have h25 : (25 : ℝ) ≤ Real.log x / 4 := by linarith
      have hexp25 : (1024000 : ℝ) ≤ Real.exp 25 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (1024000 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
          _ ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) h2e 25
          _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 := Real.exp_le_exp.mpr h25
      rw [show Real.log x / 4 = Real.log x * (1 / 4 : ℝ) by ring,
        ← Real.rpow_def_of_pos hx_pos] at h1
      linarith
    have hmain_pp : 64000 * (n : ℝ) ^ 2 * Real.log x ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      calc 64000 * (n : ℝ) ^ 2 * Real.log x
          ≤ 64000 * x ^ (1 / 8 : ℝ) * (16 * x ^ (1 / 16 : ℝ)) := by gcongr
        _ = 1024000 * (x ^ (1 / 8 : ℝ) * x ^ (1 / 16 : ℝ)) := by ring
        _ ≤ x ^ (1 / 4 : ℝ) * (x ^ (1 / 8 : ℝ) * x ^ (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_right hx14_ge (by positivity)
        _ = x ^ ((1 / 4 : ℝ) + 1 / 8 + 1 / 16) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hmul_sq : 64000 * (n : ℝ) ^ 2 * (Real.sqrt x * Real.log x) ≤ x := by
      have h := mul_le_mul_of_nonneg_right hmain_pp (Real.sqrt_nonneg x)
      rw [Real.mul_self_sqrt hx_pos.le] at h
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul_sq (by positivity : (0 : ℝ) ≤ 64000 * (n : ℝ))
    have hlhs : 64000 * (n : ℝ) ^ 2 * (Real.sqrt x * Real.log x) / (64000 * (n : ℝ)) =
        (n : ℝ) * (Real.sqrt x * Real.log x) := by field_simp [hn_pos.ne']
    have hrhs : x / (64000 * (n : ℝ)) = (1 / (64000 * (n : ℝ))) * x := by ring
    have hphi_mul : (n.totient : ℝ) * (Real.sqrt x * Real.log x) ≤
        (n : ℝ) * (Real.sqrt x * Real.log x) :=
      mul_le_mul_of_nonneg_right hphi_le (by positivity)
    linarith
  have hsum_lb : (1 / (32000 * (n : ℝ))) * x ≤
      (n.totient : ℝ) * ((primesInAPCount n a x : ℝ) * Real.log x + Real.sqrt x * Real.log x) := by
    have h1 : (1 / (32000 * (n : ℝ))) * x ^ 2 ≤
        x * ((n.totient : ℝ) *
          ((primesInAPCount n a x : ℝ) * Real.log x + Real.sqrt x * Real.log x)) := by
      have h2 := mul_le_mul_of_nonneg_left hriesz_ub hphi_pos.le
      linarith
    have h2 : ((1 / (32000 * (n : ℝ))) * x) * x ≤
        ((n.totient : ℝ) *
          ((primesInAPCount n a x : ℝ) * Real.log x + Real.sqrt x * Real.log x)) * x := by
      linarith
    exact le_of_mul_le_mul_right h2 hx_pos
  have hprime_lb : (1 / (64000 * (n : ℝ))) * x ≤
      (n.totient : ℝ) * (primesInAPCount n a x : ℝ) * Real.log x := by
    have hsub : (1 / (32000 * (n : ℝ))) * x - (1 / (64000 * (n : ℝ))) * x =
        (1 / (64000 * (n : ℝ))) * x := by ring
    linarith
  have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    have hc_half : c₁ ≤ 1 / 2 := hc₁_le16.trans (by norm_num)
    calc (n : ℝ) ≤ c₁ * x ^ c₁ := hnc₁.le
      _ ≤ 1 * x ^ (1 / 2 : ℝ) :=
          mul_le_mul hc₁_lt1.le (Real.rpow_le_rpow_of_exponent_le (by linarith) hc_half)
            (by positivity) zero_le_one
      _ = x ^ (1 / 2 : ℝ) := one_mul _
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [div_le_iff₀ (by positivity : 0 < (n.totient : ℝ) * Real.sqrt x * Real.log x)]
  calc (1 / 64000 : ℝ) * x
      = ((1 / (64000 * (n : ℝ))) * x) * (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ ((n.totient : ℝ) * (primesInAPCount n a x : ℝ) * Real.log x) * Real.sqrt x :=
        mul_le_mul hprime_lb hn_le_sqrt hn_pos.le (by positivity)
    _ = (primesInAPCount n a x : ℝ) * ((n.totient : ℝ) * Real.sqrt x * Real.log x) := by ring

private lemma primeDensityAP_main_id {n a : ℕ} [NeZero n] {C_tr x T : ℝ}
    (hn : 0 < n) (hcop : Nat.Coprime a n) (hCtr_pos : 0 < C_tr)
    (hx2 : 2 ≤ x) (hT_ge2 : 2 ≤ T)
    (hTr : ∀ (L : StandardLData) {x T : ℝ}, 2 ≤ x → 2 ≤ T →
      ‖rieszPsi1C L.vonMangoldtCoeff x -
        ((L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
          ∑ ρ ∈ (L.zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
            (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))‖ ≤
        C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) *
            (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) +
          x ^ 2 * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log (T + 2)) / T))
    (herr_tr :
      (n.totient : ℝ) *
        (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
            x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
          4 * x * Real.log (n : ℝ) * Real.log x) ≤
      (1 / (64000 * (n : ℝ))) * x ^ 2)
    (Zexc : DirichletCharacter ℂ n → Finset ℂ)
    (hsub : ∀ χ, Zexc χ ⊆ ((dirichletPrimLData χ).zeroFinset T).filter
      (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖)) :
    let Zrem : DirichletCharacter ℂ n → Finset ℂ := fun χ =>
      (((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖)) \ Zexc χ
    x ^ 2 / 2 -
      (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zexc χ,
        ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) -
      (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zrem χ,
        ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) -
      (1 / (64000 * (n : ℝ))) * x ^ 2 ≤
    (n.totient : ℝ) * rieszPsi1 (fun m => if m ≡ a [MOD n] then Λ m else 0) x := by
  classical
  intro Zrem
  have hx_pos : 0 < x := by linarith
  let apΛ : ℕ → ℝ := fun m => if m ≡ a [MOD n] then Λ m else 0
  have ha_unit : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
  have horth : ((n.totient : ℝ) * rieszPsi1 apΛ x : ℂ) =
      ∑ χ : DirichletCharacter ℂ n,
        χ (a : ZMod n)⁻¹ * rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x := by
    rw [rieszPsi1_eq_sum]
    simp_rw [rieszPsi1C_eq_sum]
    calc ((n.totient : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, apΛ m * (x - m) : ℂ)
        = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * ((x : ℂ) - m) *
            (if (a : ZMod n) = (m : ZMod n) then (n.totient : ℂ) else 0) := by
          push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hiff : (a : ZMod n) = (m : ZMod n) ↔ m ≡ a [MOD n] := by
            rw [ZMod.natCast_eq_natCast_iff]; exact Nat.ModEq.comm
          dsimp only [apΛ]
          by_cases h : m ≡ a [MOD n]
          · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]; ring
          · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte, Complex.ofReal_zero,
              zero_mul, mul_zero]
      _ = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (Λ m : ℂ) * ((x : ℂ) - m) *
            ∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * χ m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [(DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha_unit (m : ZMod n)).symm]
      _ = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ * (χ m * (Λ m : ℂ) * ((x : ℂ) - m)) := by
          refine Finset.sum_congr rfl fun m _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ * ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, χ m * (Λ m : ℂ) * ((x : ℂ) - m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hprim_diff : ∀ χ : DirichletCharacter ℂ n,
      ‖rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
        rieszPsi1C (dirichletPrimLData χ).vonMangoldtCoeff x‖ ≤
        4 * x * Real.log (n : ℝ) * Real.log x := by
    intro χ
    rw [rieszPsi1C_eq_sum, rieszPsi1C_eq_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
        ‖χ m * (Λ m : ℂ) * ((x : ℂ) - m) -
          (dirichletPrimLData χ).vonMangoldtCoeff m * ((x : ℂ) - m)‖ ≤
          if ¬ Nat.Coprime m n then 2 * x * Λ m else 0 := by
      intro m hm
      have hm_le : (m : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hx_pos.le)
      have hxm : ‖(x : ℂ) - (m : ℂ)‖ ≤ x := by
        rw [show (x : ℂ) - (m : ℂ) = ((x - (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrew : χ m * (Λ m : ℂ) * ((x : ℂ) - m) -
            (dirichletPrimLData χ).vonMangoldtCoeff m * ((x : ℂ) - m) =
          (χ m - χ.primitiveCharacter m) * (Λ m : ℂ) * ((x : ℂ) - m) := by
        rw [dirichletPrimLData_vonMangoldtCoeff]; ring
      rw [hrew]
      by_cases hc : Nat.Coprime m n
      · simp only [eq_true hc, not_true_eq_false, ↓reduceIte]
        have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
        have h1 := congrFun (congrArg DFunLike.coe hch) ((m : ℤ) : ZMod n)
        have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.conductor_dvd_level
          (χ := χ.primitiveCharacter) (Nat.isCoprime_iff_coprime.mpr hc)
        have heq : (χ m : ℂ) = χ.primitiveCharacter m := by
          simpa only [Int.cast_natCast] using h1.symm.trans h2
        rw [heq, sub_self, zero_mul, zero_mul, norm_zero]
      · simp only [eq_false hc, not_false_eq_true, ↓reduceIte]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg]
        have h2 : ‖χ m - χ.primitiveCharacter m‖ ≤ 2 := by
          linarith [norm_sub_le (χ m) (χ.primitiveCharacter m),
            χ.norm_le_one (m : ZMod n), χ.primitiveCharacter.norm_le_one m]
        calc ‖χ m - χ.primitiveCharacter m‖ * Λ m * ‖(x : ℂ) - m‖
            ≤ (2 * Λ m) * x :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2 vonMangoldt_nonneg) hxm
                (norm_nonneg _) (by positivity)
          _ = 2 * x * Λ m := by ring
    calc ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, _‖
        ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, _ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, if ¬ Nat.Coprime m n then 2 * x * Λ m else 0 :=
          Finset.sum_le_sum hpt
      _ = 2 * x * ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ Nat.Coprime m n), Λ m := by
          rw [Finset.mul_sum, Finset.sum_filter]
      _ ≤ 2 * x * (2 * Real.log (n : ℝ) * Real.log x) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_coprime_le hn hx2) (by positivity)
      _ = 4 * x * Real.log (n : ℝ) * Real.log x := by ring
  have hcard_char : (Finset.univ : Finset (DirichletCharacter ℂ n)).card = n.totient := by
    have h1 := DirichletCharacter.sum_characters_eq (R := ℂ) (1 : ZMod n)
    simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte] at h1
    exact_mod_cast h1
  have h1_sum : ∑ χ : DirichletCharacter ℂ n,
      χ (a : ZMod n)⁻¹ * (((dirichletPrimLData χ).poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2)) =
      ((x : ℂ) ^ 2 / 2) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ n)
      (fun χ _ hne => by simp [dirichletPrimLData_poleOrderAtOne, hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    have ha_inv : IsUnit (a : ZMod n)⁻¹ :=
      isUnit_iff_exists_inv.mpr ⟨(a : ZMod n), ZMod.inv_mul_of_unit _ ha_unit⟩
    simp [dirichletPrimLData_poleOrderAtOne, MulChar.one_apply ha_inv]
  have hdiff_c :
      (((n.totient : ℝ) * rieszPsi1 apΛ x - x ^ 2 / 2 : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ *
          ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
              rieszPsi1C (dirichletPrimLData χ).vonMangoldtCoeff x) +
            (rieszPsi1C (dirichletPrimLData χ).vonMangoldtCoeff x -
              (((dirichletPrimLData χ).poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
                ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
                  ((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ +
                    1))))) -
            ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
              ((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ +
                1)))) := by
    calc (((n.totient : ℝ) * rieszPsi1 apΛ x - x ^ 2 / 2 : ℝ) : ℂ)
        = (∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ * rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x) -
          (∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ *
              (((dirichletPrimLData χ).poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2))) := by
          rw [Complex.ofReal_sub, Complex.ofReal_mul, horth,
            show ((x ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) ^ 2 / 2 by push_cast; rfl, h1_sum]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun χ _ => by ring
  have habs := congrArg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs] at habs
  have hnorm_le : |(n.totient : ℝ) * rieszPsi1 apΛ x - x ^ 2 / 2| ≤
      (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zexc χ,
        ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) +
      (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zrem χ,
        ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) +
      (1 / (64000 * (n : ℝ))) * x ^ 2 := by
    rw [habs]
    have hper_χ : ∀ χ : DirichletCharacter ℂ n,
        ‖χ (a : ZMod n)⁻¹ *
          ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
              rieszPsi1C (dirichletPrimLData χ).vonMangoldtCoeff x) +
            (rieszPsi1C (dirichletPrimLData χ).vonMangoldtCoeff x -
              (((dirichletPrimLData χ).poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
                ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
                  ((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ +
                    1))))) -
            ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
              ((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))‖ ≤
          (∑ ρ ∈ Zexc χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ +
            1) / (ρ * (ρ + 1))‖) +
          (∑ ρ ∈ Zrem χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ +
            1) / (ρ * (ρ + 1))‖) +
          (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
              x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
            4 * x * Real.log (n : ℝ) * Real.log x) := by
      intro χ
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
      have htr := hTr (dirichletPrimLData χ) hx2 hT_ge2
      have hdeg : ((dirichletPrimLData χ).data.degree : ℝ) = 1 := by
        simp [dirichletPrimLData_degree]
      have hcond : Real.log ((dirichletPrimLData χ).data.conductor : ℕ) ≤ Real.log (n : ℝ) := by
        rw [dirichletPrimLData_conductor]
        exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (Nat.cast_le.mpr (Nat.le_of_dvd hn χ.conductor_dvd_level))
      rw [hdeg, one_mul] at htr
      have htr' : ‖rieszPsi1C (dirichletPrimLData χ).vonMangoldtCoeff x -
          (((dirichletPrimLData χ).poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
            ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
              ((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))‖ ≤
          C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
            x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) := by
        refine htr.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCtr_pos.le)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by
            have : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith); positivity)
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)) (by linarith)
      have hzs : ‖∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
            ((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤
          (∑ ρ ∈ Zexc χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ +
            1) / (ρ * (ρ + 1))‖) +
          (∑ ρ ∈ Zrem χ, ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ +
            1) / (ρ * (ρ + 1))‖) := by
        have hpart : ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) =
            Zexc χ ∪ Zrem χ := (Finset.union_sdiff_of_subset (hsub χ)).symm
        have hdisj : Disjoint (Zexc χ) (Zrem χ) := Finset.disjoint_sdiff
        refine (norm_sum_le _ _).trans ?_
        have hrew : ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
              ‖((dirichletPrimLData χ).zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ =
            ∑ ρ ∈ Zexc χ ∪ Zrem χ,
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ := by
          rw [hpart]; refine Finset.sum_congr rfl fun ρ _ => by rw [norm_mul, Complex.norm_natCast]
        rw [hrew, Finset.sum_union hdisj]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      linarith [hprim_diff χ, htr', hzs]
    calc ‖∑ χ : DirichletCharacter ℂ n, _‖
        ≤ ∑ χ : DirichletCharacter ℂ n, _ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ n, _ := Finset.sum_le_sum fun χ _ => hper_χ χ
      _ = (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zexc χ,
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) +
          (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zrem χ,
            ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) +
          (n.totient : ℝ) *
            (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
                x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
              4 * x * Real.log (n : ℝ) * Real.log x) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hcard_char]
      _ ≤ _ := by linarith [herr_tr]
  linarith [(abs_le.mp hnorm_le).1]

/-- **Theorem `th:prime_density` Part 2 (`corp.tex:39-40`, unconditional)**:
there exist effective positive constants `c₁, c₂ > 0` such that for all `0 < n`,
`Nat.Coprime a n`, `2 ≤ x`, and `n < c₁ * x ^ c₁`,
`c₂ * x / (φ(n) * √x * log x) ≤ π_{n,a}(x)`. -/
theorem prime_density_unconditional :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {n a : ℕ} {x : ℝ}, 0 < n → Nat.Coprime a n → 2 ≤ x → (n : ℝ) < c₁ * x ^ c₁ →
        c₂ * x / ((n.totient : ℝ) * Real.sqrt x * Real.log x) ≤ (primesInAPCount n a x : ℝ) := by
  classical
  obtain ⟨c₀, hc₀_pos, hc₀_le, hLP⟩ := exists_landau_page_zero_free
  obtain ⟨c_DH, C_DH, hcDH_pos, hCDH1, hDH⟩ := exists_deuring_heilbronn
  obtain ⟨C_ZD, A_ZD, hCZD_pos, hAZD_pos, hZD⟩ := exists_logfree_zero_density
  obtain ⟨C_tr, hCtr_pos, hTr⟩ := StandardLData.exists_rieszPsi1C_truncated_explicit_formula
  -- Explicit effective absolute constants.
  set C_DH' : ℝ := max 2 C_DH
  have hCDH'2 : 2 ≤ C_DH' := le_max_left _ _
  set M_ZD : ℝ := 8 * C_ZD * Real.exp A_ZD
  have hMZD_pos : 0 < M_ZD := by dsimp only [M_ZD]; positivity
  set E₀ : ℕ := ⌈Real.log (64 * M_ZD + 2) / Real.log 2⌉₊ + 1
  set L₀ : ℝ := max (max (2 * A_ZD + 4) (2 * (Real.log (64 * M_ZD + 2) + 1) / c₀))
    (max (2 * (((E₀ : ℝ) + 1) / c_DH)) C_DH')
  have hL₀_pos : 0 < L₀ := by
    have : 2 * A_ZD + 4 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  set K_T : ℝ := max 2 ((1280000 * C_tr + 100) ^ 2)
  have hKT_ge2 : 2 ≤ K_T := le_max_left _ _
  have hKT_pos : 0 < K_T := by linarith
  -- Choose `c₁ > 0` small enough to ensure `x` is large and `log x ≥ L₀ * (log K_T + 5 * log n)`.
  set B_x : ℝ := max (max 100 (2 * L₀ * Real.log K_T + 10))
    (max (Real.log (10 ^ 9 * (C_tr + 1) + 10) * 16) 100)
  set c₁ : ℝ := min (min (1 / (10 * L₀ + 20)) (1 / 2000)) (Real.exp (-B_x))
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₁_lt1 : c₁ < 1 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  refine ⟨c₁, 1 / 64000, hc₁_pos, by norm_num, fun {n a x} hn hcop hx2 hnc₁ => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  -- Deduce strong lower bounds on `log x` and `x` from `1 ≤ n < c₁ * x ^ c₁`.
  have hlogx_ge_Bx : B_x ≤ Real.log x := by
    have h1 : 1 < c₁ * x ^ c₁ := lt_of_le_of_lt hn1 hnc₁
    have h2 : Real.exp B_x ≤ c₁⁻¹ := by
      have hle : c₁ ≤ Real.exp (-B_x) := min_le_right _ _
      rw [Real.exp_neg] at hle
      exact (le_inv_comm₀ hc₁_pos (Real.exp_pos B_x)).mp hle
    have h3 : Real.exp B_x < x ^ c₁ := by
      have : c₁⁻¹ < x ^ c₁ := by rwa [inv_lt_iff_one_lt_mul₀' hc₁_pos]
      linarith
    have h4 : B_x < c₁ * Real.log x := by
      have hlog := Real.log_lt_log (Real.exp_pos B_x) h3
      rwa [Real.log_exp, Real.log_rpow hx_pos] at hlog
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h5 : c₁ * Real.log x ≤ Real.log x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁_lt1.le hlogx_nn
    linarith
  have hlogx_ge100 : 100 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlogx_ge_Bx
  have hx_ge_e6 : Real.exp 6 ≤ x := by
    have : Real.exp 6 ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log hx_pos] at this
  have hlogn_lt : Real.log (n : ℝ) ≤ c₁ * Real.log x := by
    have h1 := Real.log_le_log hn_pos hnc₁.le
    rw [Real.log_mul hc₁_pos.ne' (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at h1
    have hlogc₁_neg : Real.log c₁ < 0 := Real.log_neg hc₁_pos hc₁_lt1
    linarith
  set T : ℝ := K_T * (n : ℝ) ^ 4
  have hT_ge2 : 2 ≤ T := by
    dsimp only [T]
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    exact (by linarith : (2 : ℝ) ≤ K_T * 1).trans (mul_le_mul_of_nonneg_left h4 hKT_pos.le)
  set ℒ : ℝ := Real.log (n : ℝ) + Real.log T
  have hℒ_eq : ℒ = Real.log K_T + 5 * Real.log (n : ℝ) := by
    dsimp only [ℒ, T]
    rw [Real.log_mul hKT_pos.ne' (pow_ne_zero 4 hn_pos.ne'), Real.log_pow]
    push_cast; ring
  have hℒ_pos : 0 < ℒ := by
    have hlogKT_pos : 0 < Real.log K_T := Real.log_pos (by linarith)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    linarith
  have hlogx_ge_L0ℒ : L₀ * ℒ ≤ Real.log x := by
    have h1 : L₀ * Real.log K_T ≤ Real.log x / 2 := by
      have hBx : 2 * L₀ * Real.log K_T + 10 ≤ B_x :=
        (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have h2 : L₀ * (5 * Real.log (n : ℝ)) ≤ Real.log x / 2 := by
      have hc1_le : c₁ ≤ 1 / (10 * L₀ + 20) := (min_le_left _ _).trans (min_le_left _ _)
      have h5L0c1 : 5 * L₀ * c₁ ≤ 1 / 2 := by
        calc 5 * L₀ * c₁ ≤ 5 * L₀ * (1 / (10 * L₀ + 20)) :=
              mul_le_mul_of_nonneg_left hc1_le (by positivity)
          _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc L₀ * (5 * Real.log (n : ℝ)) = 5 * L₀ * Real.log (n : ℝ) := by ring
        _ ≤ 5 * L₀ * (c₁ * Real.log x) := mul_le_mul_of_nonneg_left hlogn_lt (by positivity)
        _ = (5 * L₀ * c₁) * Real.log x := by ring
        _ ≤ (1 / 2) * Real.log x := mul_le_mul_of_nonneg_right h5L0c1 (by linarith)
        _ = Real.log x / 2 := by ring
    rw [hℒ_eq]; linarith
  -- Obtain Landau–Page exceptional zero data at `(n, T)`.
  obtain ⟨exc, hexc_spec, hexc_uniq⟩ := hLP n T hT_ge2
  -- Step 1: Error bound uniform in `δ₁ ≥ 1 / (2000 * n)`.
  have hc₁_le16 : c₁ ≤ 1 / 16 := (min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num))
  have herr_tr :
      (n.totient : ℝ) *
        (C_tr * (x ^ (3 / 2 : ℝ) * Real.log (x + 2) * (Real.log (n : ℝ) + 1) +
            x ^ 2 * (Real.log (n : ℝ) + Real.log (T + 2)) / T) +
          4 * x * Real.log (n : ℝ) * Real.log x) ≤
      (1 / (64000 * (n : ℝ))) * x ^ 2 :=
    primeDensityAP_err_tr_le hn hCtr_pos hKT_ge2 (le_max_right _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
      hc₁_le16 hc₁_lt1 hx2 hnc₁ hlogx_ge_Bx hlogn_lt rfl
  -- Step 2: Combine explicit formula + Siegel zero + Deuring–Heilbronn + Gallagher density.
  have hriesz_lb : (1 / (32000 * (n : ℝ))) * x ^ 2 ≤
      (n.totient : ℝ) * rieszPsi1 (fun m => if m ≡ a [MOD n] then Λ m else 0) x := by
    have hmain_id := primeDensityAP_main_id (a := a) hn hcop hCtr_pos hx2 hT_ge2 hTr herr_tr
    -- Split on `exc` and whether a Siegel zero with `(1 - β₁) * ℒ ≤ 1 / C_DH'` is present!
    cases hexc : exc with
    | none =>
        have hgap : ∀ χ : DirichletCharacter ℂ n,
            ∀ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖),
              c₀ / ℒ ≤ 1 - ρ.re := by
          intro χ ρ hρ
          obtain ⟨hρ0, hρim⟩ := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp
            (Finset.mem_filter.mp hρ).1
          by_contra hlt; push Not at hlt
          obtain ⟨β₁, hsome, _⟩ := hexc_uniq χ ρ hρ0 hρim (by linarith)
          rw [hexc] at hsome; cases hsome
        have hZ := sum_non_exc_zeros_riesz_le hCZD_pos hAZD_pos hZD hT_ge2 hx2
          (div_pos hc₀_pos hℒ_pos)
          (le_trans (mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_left _ _)) hℒ_pos.le)
            hlogx_ge_L0ℒ)
          (fun χ => ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖))
          (fun _ => Finset.Subset.refl _) hgap
        have hexp_sm : M_ZD * Real.exp (-(c₀ / ℒ) * Real.log x / 2) ≤ 1 / 64 := by
          have h1 : Real.log (64 * M_ZD + 2) ≤ (c₀ / ℒ) * Real.log x / 2 := by
            have hL0_ge : 2 * (Real.log (64 * M_ZD + 2) + 1) / c₀ ≤ L₀ :=
              (le_max_right _ _).trans (le_max_left _ _)
            have hmul := mul_le_mul_of_nonneg_right hL0_ge hℒ_pos.le
            have h3 : (c₀ / ℒ) * (2 * (Real.log (64 * M_ZD + 2) + 1) / c₀ * ℒ) / 2 =
                Real.log (64 * M_ZD + 2) + 1 := by field_simp [hc₀_pos.ne', hℒ_pos.ne']
            have h4 : (c₀ / ℒ) * (L₀ * ℒ) / 2 ≤ (c₀ / ℒ) * Real.log x / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogx_ge_L0ℒ (by positivity)) (by norm_num)
            have h5 : (c₀ / ℒ) * (2 * (Real.log (64 * M_ZD + 2) + 1) / c₀ * ℒ) / 2 ≤
                (c₀ / ℒ) * (L₀ * ℒ) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmul (by positivity)) (by norm_num)
            linarith
          have h2 : Real.exp (-(c₀ / ℒ) * Real.log x / 2) ≤ (64 * M_ZD + 2)⁻¹ := by
            rw [show -(c₀ / ℒ) * Real.log x / 2 = -((c₀ / ℒ) * Real.log x / 2) by ring,
              Real.exp_neg]
            exact inv_anti₀ (by positivity) ((Real.exp_log (by positivity)).symm.trans_le
              (Real.exp_le_exp.mpr h1))
          calc M_ZD * Real.exp (-(c₀ / ℒ) * Real.log x / 2)
              ≤ M_ZD * (64 * M_ZD + 2)⁻¹ := mul_le_mul_of_nonneg_left h2 hMZD_pos.le
            _ ≤ 1 / 64 := by rw [← div_eq_mul_inv,
              div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hm := hmain_id (fun _ => ∅) (fun _ => Finset.empty_subset _)
        simp only [Finset.sum_empty, Finset.sum_const_zero, sub_zero, Finset.sdiff_empty] at hm
        have h1n : (1 / (32000 * (n : ℝ))) ≤ 1 / 32000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have h2n : (1 / (64000 * (n : ℝ))) ≤ 1 / 64000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have h1x : (1 / (32000 * (n : ℝ))) * x ^ 2 ≤ (1 / 32000 : ℝ) * x ^ 2 :=
          mul_le_mul_of_nonneg_right h1n (sq_nonneg x)
        have h2x : (1 / (64000 * (n : ℝ))) * x ^ 2 ≤ (1 / 64000 : ℝ) * x ^ 2 :=
          mul_le_mul_of_nonneg_right h2n (sq_nonneg x)
        have hZ' : M_ZD * x ^ 2 * Real.exp (-(c₀ / ℒ) * Real.log x / 2) ≤ (1 / 64) * x ^ 2 := by
          have : M_ZD * x ^ 2 * Real.exp (-(c₀ / ℒ) * Real.log x / 2) =
              (M_ZD * Real.exp (-(c₀ / ℒ) * Real.log x / 2)) * x ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hexp_sm (sq_nonneg x)
        have hZ_le : ∑ χ : DirichletCharacter ℂ n,
            ∑ ρ ∈ (dirichletPrimLData χ).zeroFinset T with 1 / 2 ≤ ‖ρ‖,
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤
            (1 / 64 : ℝ) * x ^ 2 := hZ.trans hZ'
        linarith [hm, hZ_le, h1x, h2x, sq_nonneg x]
    | some p =>
        rcases p with ⟨χ₁, β₁⟩
        obtain ⟨hχ₁_ne, hχ₁_quad, hβ₁_ge, hβ₁_lt1, hβ₁_zero, hβ₁_ord⟩ := hexc_spec χ₁ β₁ hexc
        have hβ₁_lo34 : 3 / 4 ≤ β₁ := by
          have hℒ_ge : (1 / 2 : ℝ) ≤ ℒ := by
            rw [hℒ_eq]
            have hKT : (1 / 2 : ℝ) ≤ Real.log K_T := by
              linarith [Real.log_le_log (by norm_num) hKT_ge2, Real.log_two_gt_d9]
            linarith [Real.log_nonneg hn1]
          have hc₀_div : c₀ / ℒ ≤ 1 / 4 := by
            rw [div_le_iff₀ hℒ_pos]; linarith
          linarith
        have h1mβ₁_pos : 0 < 1 - β₁ := by linarith
        -- Effective inverse-conductor lower bound `1 / (2000 * n) ≤ 1 - β₁`.
        have h1mβ₁_lb : 1 / (2000 * (n : ℝ)) ≤ 1 - β₁ := by
          let _ : NeZero χ₁.conductor := ⟨χ₁.conductor_ne_zero⟩
          have hprim : χ₁.primitiveCharacter.IsPrimitive := χ₁.primitiveCharacter_isPrimitive
          have hquad_prim : χ₁.primitiveCharacter.IsQuadratic := hχ₁_quad.primitiveCharacter
          have hne_prim : χ₁.primitiveCharacter ≠ 1 := fun h =>
            hχ₁_ne (by rw [← χ₁.changeLevel_primitiveCharacter, h, map_one])
          have hβ₁_ne1 : (β₁ : ℂ) ≠ 1 := fun h => by
            have := congrArg Complex.re h; simp at this; linarith
          have hL0 : χ₁.primitiveCharacter.LFunction (β₁ : ℂ) = 0 :=
            (dirichletPrimLData_entireCompletion_eq_zero_iff χ₁
              (by rw [Complex.ofReal_re]; linarith) hβ₁_ne1).mp hβ₁_zero
          have hdiv := DirichletCharacter.div_level_le_one_sub_of_LFunction_eq_zero
            hprim hquad_prim hne_prim hL0
          have hphi_ge : (3 / 2 : ℝ) ≤ Real.goldenRatio := by
            rw [Real.goldenRatio]
            have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            linarith
          have hlog_phi : (1 / 3 : ℝ) ≤ Real.log Real.goldenRatio := by
            have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
            have h2 := Real.log_le_log (by norm_num) hphi_ge
            linarith [show (1 : ℝ) - (3 / 2 : ℝ)⁻¹ = 1 / 3 by norm_num]
          have hcond_pos : (0 : ℝ) < (χ₁.conductor : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ₁.conductor_ne_zero)
          have hcond_le : (χ₁.conductor : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (Nat.le_of_dvd hn χ₁.conductor_dvd_level)
          calc 1 / (2000 * (n : ℝ))
              ≤ (1 / 3 : ℝ) / (648 * (n : ℝ)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
            _ ≤ Real.log Real.goldenRatio / (648 * (χ₁.conductor : ℝ)) :=
                div_le_div₀ (by linarith) hlog_phi (by positivity) (by linarith)
            _ ≤ 1 - β₁ := hdiv
        let Zmain : DirichletCharacter ℂ n → Finset ℂ := fun χ =>
          ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖)
        let Zexc : DirichletCharacter ℂ n → Finset ℂ := fun χ =>
          if χ = χ₁ ∧ (β₁ : ℂ) ∈ Zmain χ₁ then {(β₁ : ℂ)} else ∅
        have hZexc_sub : ∀ χ, Zexc χ ⊆ Zmain χ := fun χ => by
          dsimp only [Zexc]; split_ifs with h
          · exact Finset.singleton_subset_iff.mpr (h.1 ▸ h.2)
          · exact Finset.empty_subset _
        have hZexc_bd :
            (∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zexc χ,
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖) ≤
            (x ^ 2 / 2) * Real.exp (-((1 - β₁) * Real.log x) / 2) := by
          rw [Finset.sum_eq_single χ₁ (fun χ _ hne => by simp [Zexc, hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          dsimp only [Zexc]
          split_ifs with h
          · rw [Finset.sum_singleton, hβ₁_ord, Nat.cast_one, one_mul]
            have hnorm_eq : ‖(x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖ =
                x ^ (β₁ + 1) / (β₁ * (β₁ + 1)) := by
              rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
                Complex.add_re, Complex.ofReal_re, Complex.one_re,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
                show (β₁ : ℂ) + 1 = ((β₁ + 1 : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            rw [hnorm_eq]
            exact siegel_zero_riesz_le hx_ge_e6 hβ₁_lo34 hβ₁_lt1
          · rw [Finset.sum_empty]; positivity
        have hmain_ret : (x ^ 2 / 8) * min 1 ((1 - β₁) * Real.log x) ≤
            x ^ 2 / 2 - ∑ χ : DirichletCharacter ℂ n, ∑ ρ ∈ Zexc χ,
              ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ := by
          have hu_nn : 0 ≤ (1 - β₁) * Real.log x / 2 :=
            div_nonneg (mul_nonneg h1mβ₁_pos.le (by linarith)) (by norm_num)
          have hmin := min_one_div_four_le_one_sub_exp_neg hu_nn
          have h2u : 2 * ((1 - β₁) * Real.log x / 2) = (1 - β₁) * Real.log x := by ring
          have hneg : -((1 - β₁) * Real.log x / 2) = -((1 - β₁) * Real.log x) / 2 := by ring
          rw [h2u, hneg] at hmin
          have hmul := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ x ^ 2 / 2)
          have hlhs : x ^ 2 / 2 * (min 1 ((1 - β₁) * Real.log x) / 4) =
              (x ^ 2 / 8) * min 1 ((1 - β₁) * Real.log x) := by ring
          have hrhs : x ^ 2 / 2 * (1 - Real.exp (-((1 - β₁) * Real.log x) / 2)) =
              x ^ 2 / 2 - (x ^ 2 / 2) * Real.exp (-((1 - β₁) * Real.log x) / 2) := by ring
          linarith
        have hmin_lb : 1 / (2000 * (n : ℝ)) ≤ min 1 ((1 - β₁) * Real.log x) := by
          refine le_min ?_ ?_
          · rw [div_le_one (by positivity)]; linarith
          · have : 1 / (2000 * (n : ℝ)) * 1 ≤ (1 - β₁) * Real.log x :=
              mul_le_mul h1mβ₁_lb (by linarith) zero_le_one h1mβ₁_pos.le
            linarith
        have hm := hmain_id Zexc hZexc_sub
        dsimp only at hm
        have h1n : (1 / (32000 * (n : ℝ))) ≤ 1 / 32000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have h2n : (1 / (64000 * (n : ℝ))) ≤ 1 / 64000 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        by_cases hSiegel : (1 - β₁) * ℒ ≤ 1 / C_DH'
        · -- Subcase A: genuine Siegel zero, use Deuring–Heilbronn repulsion!
          have hDH_cond : (1 - β₁) * ℒ ≤ 1 / C_DH :=
            hSiegel.trans (one_div_le_one_div_of_le (by linarith) (le_max_right _ _))
          have hinv_ge2 : (2 : ℝ) ≤ 1 / ((1 - β₁) * ℒ) := by
            rw [le_div_iff₀ (mul_pos h1mβ₁_pos hℒ_pos)]
            have h1 : (1 - β₁) * ℒ ≤ 1 / 2 :=
              hSiegel.trans (one_div_le_one_div_of_le (by norm_num) hCDH'2)
            linarith
          set Δ_DH : ℝ := c_DH * Real.log (1 / ((1 - β₁) * ℒ)) / ℒ
          have hlog_inv_pos : 0 < Real.log (1 / ((1 - β₁) * ℒ)) := Real.log_pos (by linarith)
          have hΔ_pos : 0 < Δ_DH := by dsimp only [Δ_DH]; positivity
          have hZrem_gap : ∀ χ : DirichletCharacter ℂ n,
              ∀ ρ ∈ Zmain χ \ Zexc χ, Δ_DH ≤ 1 - ρ.re := by
            intro χ ρ hρ
            obtain ⟨hρm, hρnot⟩ := Finset.mem_sdiff.mp hρ
            obtain ⟨hρ0, hρim⟩ := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp
              (Finset.mem_filter.mp hρm).1
            have hne_pair : ¬ (χ = χ₁ ∧ ρ = (β₁ : ℂ)) := by
              rintro ⟨rfl, rfl⟩
              exact hρnot (by simp [Zexc, hρm])
            exact hDH hT_ge2 χ₁ hχ₁_ne hχ₁_quad hβ₁_lo34 hβ₁_lt1 hβ₁_zero hDH_cond χ ρ hρ0 hρim
              hne_pair
          have hZ := sum_non_exc_zeros_riesz_le hCZD_pos hAZD_pos hZD hT_ge2 hx2 hΔ_pos
            (le_trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              hℒ_pos.le) hlogx_ge_L0ℒ)
            (fun χ => Zmain χ \ Zexc χ) (fun _ => Finset.sdiff_subset) hZrem_gap
          have hexp_sm : M_ZD * Real.exp (-Δ_DH * Real.log x / 2) ≤
              (1 / 64 : ℝ) * min 1 ((1 - β₁) * Real.log x) := by
            have hL0_dh : 2 * (((E₀ : ℝ) + 1) / c_DH) ≤ L₀ :=
              (le_max_left _ _).trans (le_max_right _ _)
            have harg_ge : (((E₀ + 1 : ℕ) : ℝ)) * Real.log (1 / ((1 - β₁) * ℒ)) ≤
                Δ_DH * Real.log x / 2 := by
              have h1 : 2 * (((E₀ : ℝ) + 1) / c_DH) * ℒ ≤ Real.log x :=
                (mul_le_mul_of_nonneg_right hL0_dh hℒ_pos.le).trans hlogx_ge_L0ℒ
              have h2 : Δ_DH * (2 * (((E₀ : ℝ) + 1) / c_DH) * ℒ) / 2 =
                  ((E₀ + 1 : ℕ) : ℝ) * Real.log (1 / ((1 - β₁) * ℒ)) := by
                dsimp only [Δ_DH]; push_cast; field_simp [hcDH_pos.ne', hℒ_pos.ne']
              have h3 : Δ_DH * (2 * (((E₀ : ℝ) + 1) / c_DH) * ℒ) / 2 ≤ Δ_DH * Real.log x / 2 := by
                have := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
                linarith
              linarith
            have hexp_le : Real.exp (-Δ_DH * Real.log x / 2) ≤
                ((1 - β₁) * ℒ) ^ (E₀ + 1) := by
              calc Real.exp (-Δ_DH * Real.log x / 2)
                  ≤ Real.exp (-(((E₀ + 1 : ℕ) : ℝ) * Real.log (1 / ((1 - β₁) * ℒ)))) :=
                    Real.exp_le_exp.mpr (by linarith)
                _ = Real.exp (((E₀ + 1 : ℕ) : ℝ) * Real.log ((1 - β₁) * ℒ)) := by
                    rw [one_div, Real.log_inv]; congr 1; ring
                _ = ((1 - β₁) * ℒ) ^ (E₀ + 1) := by
                    rw [Real.exp_nat_mul, Real.exp_log (mul_pos h1mβ₁_pos hℒ_pos)]
            have h2E0 : 64 * M_ZD + 2 ≤ (2 : ℝ) ^ E₀ := by
              have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
              have h1 : Real.log (64 * M_ZD + 2) / Real.log 2 ≤ (E₀ : ℝ) := by
                have := Nat.le_ceil (Real.log (64 * M_ZD + 2) / Real.log 2)
                dsimp only [E₀]; push_cast; linarith
              have h2 : Real.log (64 * M_ZD + 2) ≤ (E₀ : ℝ) * Real.log 2 :=
                (div_le_iff₀ hlog2_pos).mp h1
              have h3 := Real.exp_le_exp.mpr h2
              rwa [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h3
            have hhalf_E0 : M_ZD * (1 / 2 : ℝ) ^ E₀ ≤ 1 / 64 := by
              rw [one_div, inv_pow, ← div_eq_mul_inv,
                div_le_div_iff₀ (pow_pos (by norm_num) E₀) (by norm_num)]
              linarith
            have hβℒ_le_half : (1 - β₁) * ℒ ≤ 1 / 2 :=
              hSiegel.trans (one_div_le_one_div_of_le (by norm_num) hCDH'2)
            have hβℒ_le_min : (1 - β₁) * ℒ ≤ min 1 ((1 - β₁) * Real.log x) := by
              refine le_min (by linarith) ?_
              have hL0_ge1 : (1 : ℝ) ≤ L₀ := by
                have : 2 * A_ZD + 4 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
                linarith
              have hℒ_le : ℒ ≤ Real.log x :=
                (by simpa only [one_mul] using
                  mul_le_mul_of_nonneg_right hL0_ge1 hℒ_pos.le : ℒ ≤ L₀ * ℒ).trans hlogx_ge_L0ℒ
              exact mul_le_mul_of_nonneg_left hℒ_le h1mβ₁_pos.le
            calc M_ZD * Real.exp (-Δ_DH * Real.log x / 2)
                ≤ M_ZD * ((1 - β₁) * ℒ) ^ (E₀ + 1) := mul_le_mul_of_nonneg_left hexp_le hMZD_pos.le
              _ = M_ZD * (((1 - β₁) * ℒ) ^ E₀ * ((1 - β₁) * ℒ)) := by rw [pow_succ]
              _ ≤ M_ZD * ((1 / 2 : ℝ) ^ E₀ * ((1 - β₁) * ℒ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (mul_pos h1mβ₁_pos hℒ_pos).le hβℒ_le_half E₀)
                    (mul_pos h1mβ₁_pos hℒ_pos).le) hMZD_pos.le
              _ = (M_ZD * (1 / 2 : ℝ) ^ E₀) * ((1 - β₁) * ℒ) := by ring
              _ ≤ (1 / 64 : ℝ) * min 1 ((1 - β₁) * Real.log x) :=
                  mul_le_mul hhalf_E0 hβℒ_le_min (mul_pos h1mβ₁_pos hℒ_pos).le (by norm_num)
          have hZ' : M_ZD * x ^ 2 * Real.exp (-Δ_DH * Real.log x / 2) ≤
              (1 / 64 : ℝ) * min 1 ((1 - β₁) * Real.log x) * x ^ 2 := by
            have : M_ZD * x ^ 2 * Real.exp (-Δ_DH * Real.log x / 2) =
                (M_ZD * Real.exp (-Δ_DH * Real.log x / 2)) * x ^ 2 := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right hexp_sm (sq_nonneg x)
          have hcomb : (7 / 64 : ℝ) * min 1 ((1 - β₁) * Real.log x) * x ^ 2 ≤
              (x ^ 2 / 8) * min 1 ((1 - β₁) * Real.log x) -
                (1 / 64 : ℝ) * min 1 ((1 - β₁) * Real.log x) * x ^ 2 := le_of_eq (by ring)
          have h764 : (7 / (128000 * (n : ℝ))) * x ^ 2 ≤
              (7 / 64 : ℝ) * min 1 ((1 - β₁) * Real.log x) * x ^ 2 := by
            have : 7 / (128000 * (n : ℝ)) = (7 / 64 : ℝ) * (1 / (2000 * (n : ℝ))) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmin_lb (by norm_num)) (sq_nonneg x)
          have hsub : (7 / (128000 * (n : ℝ))) * x ^ 2 - (1 / (64000 * (n : ℝ))) * x ^ 2 =
              (5 / (128000 * (n : ℝ))) * x ^ 2 := by ring
          have h54 : (1 / (32000 * (n : ℝ))) * x ^ 2 ≤ (5 / (128000 * (n : ℝ))) * x ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith [hm, hmain_ret, hZ, hZ', hcomb, h764, hsub, h54]
        · -- Subcase B: `(1 - β₁) * ℒ > 1 / C_DH'`, so `(1 - β₁) * log x > 1` and all other zeros
          -- obey the Landau–Page gap `c₀ / ℒ ≤ 1 - Re ρ`.
          push Not at hSiegel
          have hmin_eq1 : min 1 ((1 - β₁) * Real.log x) = 1 := by
            refine min_eq_left ?_
            have hL0_cdh : C_DH' ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
            have h1 : (1 - β₁) * ℒ * C_DH' ≤ (1 - β₁) * Real.log x := by
              have h2 : ℒ * C_DH' ≤ Real.log x := by
                have := mul_le_mul_of_nonneg_right hL0_cdh hℒ_pos.le
                linarith
              calc (1 - β₁) * ℒ * C_DH' = (1 - β₁) * (ℒ * C_DH') := by ring
                _ ≤ (1 - β₁) * Real.log x := mul_le_mul_of_nonneg_left h2 h1mβ₁_pos.le
            have h2 : (1 : ℝ) < (1 - β₁) * ℒ * C_DH' := by
              have := mul_lt_mul_of_pos_right hSiegel (by linarith : 0 < C_DH')
              rwa [one_div_mul_cancel (by linarith)] at this
            linarith
          have hZrem_gap : ∀ χ : DirichletCharacter ℂ n,
              ∀ ρ ∈ Zmain χ \ Zexc χ, c₀ / ℒ ≤ 1 - ρ.re := by
            intro χ ρ hρ
            obtain ⟨hρm, hρnot⟩ := Finset.mem_sdiff.mp hρ
            obtain ⟨hρ0, hρim⟩ := ((dirichletPrimLData χ).mem_zeroFinset_iff T ρ).mp
              (Finset.mem_filter.mp hρm).1
            by_contra hlt; push Not at hlt
            obtain ⟨β', hsome, rfl⟩ := hexc_uniq χ ρ hρ0 hρim (by linarith)
            rw [hexc] at hsome
            have hpair := Option.some.inj hsome
            have hχeq : χ₁ = χ := congrArg Prod.fst hpair
            have hβeq : β₁ = β' := congrArg Prod.snd hpair
            subst hχeq; subst hβeq
            exact hρnot (by simp [Zexc, hρm])
          have hZ := sum_non_exc_zeros_riesz_le hCZD_pos hAZD_pos hZD hT_ge2 hx2
            (div_pos hc₀_pos hℒ_pos)
            (le_trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              hℒ_pos.le) hlogx_ge_L0ℒ)
            (fun χ => Zmain χ \ Zexc χ) (fun _ => Finset.sdiff_subset) hZrem_gap
          have hexp_sm : M_ZD * Real.exp (-(c₀ / ℒ) * Real.log x / 2) ≤ 1 / 64 := by
            have h1 : Real.log (64 * M_ZD + 2) ≤ (c₀ / ℒ) * Real.log x / 2 := by
              have hL0_ge : 2 * (Real.log (64 * M_ZD + 2) + 1) / c₀ ≤ L₀ :=
                (le_max_right _ _).trans (le_max_left _ _)
              have hmul := mul_le_mul_of_nonneg_right hL0_ge hℒ_pos.le
              have h3 : (c₀ / ℒ) * (2 * (Real.log (64 * M_ZD + 2) + 1) / c₀ * ℒ) / 2 =
                  Real.log (64 * M_ZD + 2) + 1 := by field_simp [hc₀_pos.ne', hℒ_pos.ne']
              have h4 : (c₀ / ℒ) * (L₀ * ℒ) / 2 ≤ (c₀ / ℒ) * Real.log x / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlogx_ge_L0ℒ (by positivity)) (by norm_num)
              have h5 : (c₀ / ℒ) * (2 * (Real.log (64 * M_ZD + 2) + 1) / c₀ * ℒ) / 2 ≤
                  (c₀ / ℒ) * (L₀ * ℒ) / 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmul (by positivity)) (by norm_num)
              linarith
            have h2 : Real.exp (-(c₀ / ℒ) * Real.log x / 2) ≤ (64 * M_ZD + 2)⁻¹ := by
              rw [show -(c₀ / ℒ) * Real.log x / 2 = -((c₀ / ℒ) * Real.log x / 2) by ring,
                Real.exp_neg]
              exact inv_anti₀ (by positivity) ((Real.exp_log (by positivity)).symm.trans_le
                (Real.exp_le_exp.mpr h1))
            calc M_ZD * Real.exp (-(c₀ / ℒ) * Real.log x / 2)
                ≤ M_ZD * (64 * M_ZD + 2)⁻¹ := mul_le_mul_of_nonneg_left h2 hMZD_pos.le
              _ ≤ 1 / 64 := by
                  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hZ' : M_ZD * x ^ 2 * Real.exp (-(c₀ / ℒ) * Real.log x / 2) ≤ (1 / 64) * x ^ 2 := by
            have : M_ZD * x ^ 2 * Real.exp (-(c₀ / ℒ) * Real.log x / 2) =
                (M_ZD * Real.exp (-(c₀ / ℒ) * Real.log x / 2)) * x ^ 2 := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right hexp_sm (sq_nonneg x)
          have h1x : (1 / (32000 * (n : ℝ))) * x ^ 2 ≤ (1 / 32000 : ℝ) * x ^ 2 :=
            mul_le_mul_of_nonneg_right h1n (sq_nonneg x)
          have h2x : (1 / (64000 * (n : ℝ))) * x ^ 2 ≤ (1 / 64000 : ℝ) * x ^ 2 :=
            mul_le_mul_of_nonneg_right h2n (sq_nonneg x)
          have hZ_le : ∑ χ : DirichletCharacter ℂ n,
              ∑ ρ ∈ ((dirichletPrimLData χ).zeroFinset T).filter (fun ρ => (1 / 2 : ℝ) ≤ ‖ρ‖) \
                Zexc χ,
                ((dirichletPrimLData χ).zeroOrder ρ : ℝ) * ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤
              (1 / 64 : ℝ) * x ^ 2 := hZ.trans hZ'
          rw [hmin_eq1, mul_one] at hmain_ret
          linarith [hm, hmain_ret, hZ_le, h1x, h2x, sq_nonneg x]
  -- Step 5: Deduce the lower bound on `primesInAPCount n a x` from `hriesz_lb`.
  exact primeDensityAP_riesz_to_primes hn hc₁_le16 hc₁_lt1 hx2 hnc₁ hlogx_ge100 hriesz_lb

end Papers.arxiv_2202_07961

end

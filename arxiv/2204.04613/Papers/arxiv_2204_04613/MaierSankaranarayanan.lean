module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On an exponential sum related
   to the M\"{o}bius function", arXiv:2204.04613 (v2), https://arxiv.org/abs/2204.04613.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
public import Papers.arxiv_2204_04613.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.arxiv_2204_04613.SteppedContour

/-!
# Maier–Sankaranarayanan Zero-Density Exponential Sum Bound (`arXiv:2204.04613v2`)

This module proves the Maier–Sankaranarayanan zero-density estimate for the Möbius exponential
sum $S(x, \alpha) = \sum_{1 \le n \le x} \mu(n)\,e(\alpha n)$ around a reduced rational
approximation $r / q$ ($\gcd(|r|, q) = 1$), together with its conditional zero-density
consequences under `GeneralizedQuasiRiemannHypothesis a` and under
`DirichletCharacter.DensityHypothesis`, all proved under standard Lean axioms.

The proof combines:
1. Level-invariance reduction from characters lifted modulo $q$ to characters modulo $q / d$,
   dyadic height decomposition in $|\mathrm{Im}(\rho)| \le H \le (x / d)^3$, and an exact
   fundamental-theorem-of-calculus layer-cake identity in $\mathrm{Re}(\rho) \in [1 / 2, 1)$
   expressing $\sum_{\chi \bmod l} \sum_\rho \mathrm{ord}(\rho)\,(x / d)^{\mathrm{Re}(\rho)}$ in
   terms of $\int_{1/2}^1 (x / d)^\sigma \sum_{\chi \bmod l} N(\sigma, T, \chi)\,d\sigma$ plus the
   critical-line endpoint count at $\sigma = 1 / 2$.
2. Gauss-sum / Dirichlet-character orthogonality (`moebiusExpSum_rat_add_eq`), finite Abel partial
   summation (`norm_sum_Icc_mul_stdExp_le`), and the Ramachandra–Hoheisel stepped-contour bound
   (`exists_norm_moebiusCharSum_le_zeroDensityFinset`), handled across all divisor scales
   $x / d < 1$, $1 \le x / d < 8$, and $x / d \ge 8$, with explicit `Set.Nonempty` and `BddAbove`
   guards for the height supremum.
3. Reduction of the divisor-summed zero-density integral under `GeneralizedQuasiRiemannHypothesis a`
   and any continuous zero-density exponent $B : \mathbb{R} \to \mathbb{R}$ satisfying
   $0 \le B(\sigma) \le 1$ on $[1 / 2, a]$, eliminating any $q^{\varepsilon'}$ loss for large $q$
   via a two-way split between $q \le x^2$ and $q > x^2$, and specializing to
   `DirichletCharacter.DensityHypothesis` ($B(\sigma) = 2 - 2\sigma$).

## Main declarations

- `Papers.«arxiv-2204.04613».sum_zeroDensityCount_changeLevel_eq_zeroDensitySum`:
  invariance identity $\sum_{\chi \bmod q/d} N(\sigma, T, \chi_q) =
  \mathrm{zeroDensitySum}(q / d, \sigma, T)$.
- `Papers.«arxiv-2204.04613».nonempty_maierSankaranarayanan_image`,
  `Papers.«arxiv-2204.04613».bddAbove_maierSankaranarayanan_image`:
  explicit `Set.Nonempty` and `BddAbove` witnesses for the height-supremum set on $[1, y^3]$.
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_maierSankaranarayanan`,
  `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_maierSankaranarayanan_sqrt`:
  Maier–Sankaranarayanan rational-approximation zero-density upper bounds on `moebiusExpSum`.
- `Papers.«arxiv-2204.04613».nonempty_rpow_mul_rpow_image`,
  `Papers.«arxiv-2204.04613».bddAbove_rpow_mul_rpow_image`:
  explicit `Set.Nonempty` and `BddAbove` witnesses for the abscissa-supremum set on $[1 / 2, a]$.
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_of_zeroDensity_exponent`:
  conditional rational-approximation bound for `moebiusExpSum` from a general zero-density
  exponent $0 \le B(\sigma) \le 1$ on $[1 / 2, a]$ under `GeneralizedQuasiRiemannHypothesis a`.
- `Papers.«arxiv-2204.04613».exists_norm_moebiusExpSum_le_of_densityHypothesis`:
  specialization to `DirichletCharacter.DensityHypothesis` ($B(\sigma) = 2 - 2\sigma$).

## Source correspondence

- `main.tex` (`arXiv:2204.04613v2`):
  - Section 2, Lemma 2.1 (H. Maier and A. Sankaranarayanan, *Hardy–Ramanujan J.* 28 (2005),
    10–29, Lemma 2.5, using `zeroDensitySum` over `0 ≤ |γ| ≤ T` in place of `10 ≤ |γ| ≤ T`):
    `sum_zeroDensityCount_changeLevel_eq_zeroDensitySum`,
    `nonempty_maierSankaranarayanan_image`, `bddAbove_maierSankaranarayanan_image`,
    `exists_norm_moebiusExpSum_le_maierSankaranarayanan`,
    `exists_norm_moebiusExpSum_le_maierSankaranarayanan_sqrt`.
  - Section 2, zero-density divisor-sum deduction and Section 1, Theorem 1.2:
    `exists_norm_moebiusExpSum_le_of_zeroDensity_exponent` and
    `exists_norm_moebiusExpSum_le_of_densityHypothesis`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2204_04613

/-! ### Section 1: Dyadic height decomposition and FTC layer-cake zero-density bounds -/

/-- Level-invariance identity for character-summed zero counts: summing `zeroDensityCount` over
characters modulo `q / d` lifted to modulus `q` coincides with `zeroDensitySum (q / d) σ T`. -/
theorem sum_zeroDensityCount_changeLevel_eq_zeroDensitySum {q : ℕ} [NeZero q]
    (d : {x // x ∈ q.divisors}) (σ T : ℝ) :
    ∑ χ : DirichletCharacter ℂ (q / d.1),
        (DirichletCharacter.zeroDensityCount
          (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) σ T : ℝ) =
      DirichletCharacter.zeroDensitySum (q / d.1) σ T := by
  rw [DirichletCharacter.zeroDensitySum_def]
  exact Finset.sum_congr rfl fun χ _ ↦ by rw [DirichletCharacter.zeroDensityCount_changeLevel]

private lemma log_le_inv_mul_rpow {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ α⁻¹ * y ^ α := by
  have h1 : α * Real.log y = Real.log (y ^ α) := (Real.log_rpow hy α).symm
  have h2 : Real.log (y ^ α) ≤ y ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)
  calc Real.log y = α⁻¹ * (α * Real.log y) := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ ≤ α⁻¹ * y ^ α := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα.le)

private lemma intervalIntegrable_ite_le_rpow {y : ℝ} (hy : 0 < y) (β a b : ℝ) :
    IntervalIntegrable (fun σ : ℝ ↦ if σ ≤ β then y ^ σ else 0) volume a b := by
  have hcont : Continuous (fun σ : ℝ ↦ y ^ σ) :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl hy.ne'
  have hint : IntervalIntegrable (fun σ : ℝ ↦ y ^ σ) volume a b := hcont.intervalIntegrable a b
  have heq : (fun σ : ℝ ↦ if σ ≤ β then y ^ σ else 0) =
      (Set.Iic β).indicator (fun σ : ℝ ↦ y ^ σ) := by ext σ; simp [Set.indicator_apply]
  rw [heq]
  exact ⟨hint.1.indicator measurableSet_Iic, hint.2.indicator measurableSet_Iic⟩

private lemma rpow_eq_rpow_half_add_log_mul_integral {y β : ℝ} (hy : 1 < y)
    (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β ≤ 1) :
    y ^ β = y ^ (1 / 2 : ℝ) +
      Real.log y * ∫ σ in (1 / 2 : ℝ)..1, (if σ ≤ β then y ^ σ else 0) := by
  have hy_pos : 0 < y := zero_lt_one.trans hy
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_le_rpow hy_pos β (1 / 2) β)
    (intervalIntegrable_ite_le_rpow hy_pos β β 1)]
  have hleft : (∫ σ in (1 / 2 : ℝ)..β, (if σ ≤ β then y ^ σ else 0)) =
      (y ^ β - y ^ (1 / 2 : ℝ)) / Real.log y := by
    have hcongr : (∫ σ in (1 / 2 : ℝ)..β, (if σ ≤ β then y ^ σ else 0)) =
        ∫ σ in (1 / 2 : ℝ)..β, y ^ σ :=
      intervalIntegral.integral_congr fun σ hσ ↦ by
        rw [Set.uIcc_of_le hβ_lo] at hσ
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hσ.2 hnot
    rw [hcongr]
    have hcont : Continuous (fun σ : ℝ ↦ y ^ σ) :=
      continuous_const.rpow continuous_id fun _ ↦ Or.inl hy_pos.ne'
    have hderiv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) β,
        HasDerivAt (fun t : ℝ ↦ y ^ t / Real.log y) (y ^ σ) σ := fun σ _ ↦ by
      have hd := ((hasDerivAt_id σ).const_rpow hy_pos).div_const (Real.log y)
      have hval : Real.log y * 1 * y ^ σ / Real.log y = y ^ σ := by field_simp [hlog_pos.ne']
      exact hval ▸ hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _),
      sub_div]
  have hright : (∫ σ in β..1, (if σ ≤ β then y ^ σ else 0)) = 0 := by
    rw [intervalIntegral.integral_of_le hβ_hi]
    have hzero : Set.EqOn (fun σ : ℝ ↦ if σ ≤ β then y ^ σ else 0) 0 (Set.Ioc β 1) :=
      fun σ hσ ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hσ.1)
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
    simp
  rw [hleft, hright, add_zero, mul_div_cancel₀ _ hlog_pos.ne']
  ring

private lemma intervalIntegrable_rpow_mul_zeroDensitySum (l : ℕ) [NeZero l] {y : ℝ}
    (hy : 0 < y) (ε T a b : ℝ) :
    IntervalIntegrable (fun σ : ℝ ↦ y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)
      volume a b := by
  have hcont : Continuous (fun σ : ℝ ↦ y ^ (σ + ε)) :=
    continuous_const.rpow (continuous_id.add continuous_const) fun _ ↦ Or.inl hy.ne'
  exact ((DirichletCharacter.antitone_zeroDensitySum_sigma l T).intervalIntegrable
    (a := a) (b := b)).continuousOn_mul hcont.continuousOn

private lemma intervalIntegrable_ms_integrand (l : ℕ) [NeZero l] {y : ℝ}
    (hy : 0 < y) (θ ε T a b : ℝ) :
    IntervalIntegrable
      (fun σ : ℝ ↦ T * (l.totient : ℝ) * y ^ (θ + ε) +
        y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)
      volume a b :=
  intervalIntegrable_const.add (intervalIntegrable_rpow_mul_zeroDensitySum l hy ε T a b)

private lemma sum_zeroDensityFinset_rpow_le_integral (l : ℕ) [NeZero l] {θ y T : ℝ}
    (hθ_lo : 1 / 2 ≤ θ) (hy : 1 < y) :
    ∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re ≤
      y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l (1 / 2) T +
        Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
          y ^ σ * DirichletCharacter.zeroDensitySum l σ T := by
  have hy_pos : 0 < y := zero_lt_one.trans hy
  have hlog_nn : 0 ≤ Real.log y := (Real.log_pos hy).le
  have hint_ρ : ∀ (χ : DirichletCharacter ℂ l) (ρ : ℂ),
      IntervalIntegrable
        (fun σ : ℝ ↦ if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0)
        volume (1 / 2) 1 := fun χ ρ ↦
    ((intervalIntegrable_ite_le_rpow hy_pos ρ.re (1 / 2) 1).const_mul
      (DirichletCharacter.zeroDensityOrder χ ρ : ℝ)).congr fun _ _ ↦ by split_ifs <;> ring
  have hterm : ∀ (χ : DirichletCharacter ℂ l),
      ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re =
        y ^ (1 / 2 : ℝ) * (DirichletCharacter.zeroDensityCount χ θ T : ℝ) +
          Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
            ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
              if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0 := by
    intro χ
    have hpt : ∀ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
        (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re =
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ (1 / 2 : ℝ) +
            Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
              if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0 := by
      intro ρ hρ
      obtain ⟨_, _, h1, hθ, _⟩ := DirichletCharacter.mem_zeroDensityFinset.mp hρ
      rw [rpow_eq_rpow_half_add_log_mul_integral hy (hθ_lo.trans hθ) h1.le]
      have hpull : (∫ σ in (1 / 2 : ℝ)..1,
          if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0) =
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) *
            ∫ σ in (1 / 2 : ℝ)..1, (if σ ≤ ρ.re then y ^ σ else 0) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun σ _ ↦ by split_ifs <;> ring
      rw [hpull]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ (y ^ _),
      ← Finset.mul_sum, DirichletCharacter.zeroDensityCount_def, Nat.cast_sum,
      intervalIntegral.integral_finsetSum fun ρ _ ↦ hint_ρ χ ρ]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← DirichletCharacter.zeroDensitySum_def,
    ← Finset.mul_sum]
  have h1 : y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l θ T ≤
      y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l (1 / 2) T :=
    mul_le_mul_of_nonneg_left (DirichletCharacter.zeroDensitySum_anti_sigma l hθ_lo)
      (Real.rpow_nonneg hy_pos.le _)
  have hint_sum : ∀ χ : DirichletCharacter ℂ l,
      IntervalIntegrable
        (fun σ : ℝ ↦ ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
          if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0)
        volume (1 / 2) 1 := fun χ ↦
    (IntervalIntegrable.sum (DirichletCharacter.zeroDensityFinset χ θ T) fun ρ _ ↦
      hint_ρ χ ρ).congr fun _ _ ↦ by simp [Finset.sum_apply]
  rw [← intervalIntegral.integral_finsetSum fun χ _ ↦ hint_sum χ]
  have hint_all : IntervalIntegrable
      (fun σ : ℝ ↦ ∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
          if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0)
      volume (1 / 2) 1 :=
    (IntervalIntegrable.sum Finset.univ fun χ _ ↦ hint_sum χ).congr fun _ _ ↦ by
      simp [Finset.sum_apply]
  have hint_rhs : IntervalIntegrable
      (fun σ : ℝ ↦ y ^ σ * DirichletCharacter.zeroDensitySum l σ T) volume (1 / 2) 1 := by
    simpa only [add_zero] using intervalIntegrable_rpow_mul_zeroDensitySum l hy_pos 0 T (1 / 2) 1
  have hint_le : (∫ σ in (1 / 2 : ℝ)..1,
      ∑ χ : DirichletCharacter ℂ l, ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
        if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0) ≤
      ∫ σ in (1 / 2 : ℝ)..1, y ^ σ * DirichletCharacter.zeroDensitySum l σ T := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_all hint_rhs fun σ _ ↦ ?_
    rw [DirichletCharacter.zeroDensitySum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ ↦ ?_
    have hrew : (∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
        if σ ≤ ρ.re then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ σ else 0) =
        y ^ σ * ∑ ρ ∈ (DirichletCharacter.zeroDensityFinset χ θ T).filter (fun ρ ↦ σ ≤ ρ.re),
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ by split_ifs <;> ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy_pos.le _)
    rw [DirichletCharacter.zeroDensityCount_def, Nat.cast_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ ?_) fun _ _ _ ↦ Nat.cast_nonneg _
    obtain ⟨hmem, hσ_re⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hL, h0, hlt1, _, him⟩ := DirichletCharacter.mem_zeroDensityFinset.mp hmem
    exact DirichletCharacter.mem_zeroDensityFinset.mpr ⟨hL, h0, hlt1, hσ_re, him⟩
  exact add_le_add h1 (mul_le_mul_of_nonneg_left hint_le hlog_nn)

private lemma exists_dyadic_band {K : ℕ} {t : ℝ} (ht1 : 1 < t) (htK : t ≤ (2 : ℝ) ^ K) :
    ∃ k < K, (2 : ℝ) ^ k < t ∧ t ≤ (2 : ℝ) ^ (k + 1) := by
  induction K with
  | zero => simp only [pow_zero] at htK; linarith
  | succ m ih =>
    rcases le_or_gt t ((2 : ℝ) ^ m) with hle | hgt
    · obtain ⟨k, hk, h1, h2⟩ := ih hle
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, hgt, htK⟩

private lemma sum_zeroDensityFinset_div_abs_im_le (l : ℕ) [NeZero l] {θ y M : ℝ}
    (hy : 8 ≤ y)
    (hM : ∀ T ∈ Set.Icc (1 : ℝ) (y ^ 3),
      T⁻¹ * (∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re) ≤ M) :
    let H : ℝ := (⌊y ^ 3 / 4⌋₊ : ℝ) + 6
    ∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) ≤
      (1 + 6 / Real.log 2 + 3) * Real.log y * M := by
  intro H
  have hy_pos : 0 < y := by linarith
  have hy3_lo : (512 : ℝ) ≤ y ^ 3 :=
    (by norm_num : (512 : ℝ) = 8 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hy 3)
  have hy3_ge1 : (1 : ℝ) ≤ y ^ 3 := by linarith
  have hH_le : H ≤ y ^ 3 := by
    have hfl : (⌊y ^ 3 / 4⌋₊ : ℝ) ≤ y ^ 3 / 4 := Nat.floor_le (by positivity)
    dsimp only [H]; linarith
  have hM_nn : 0 ≤ M := by
    have h1 := hM 1 ⟨le_rfl, hy3_ge1⟩
    have hsum_nn : 0 ≤ ∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ 1,
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogy_gt1 : 1 < Real.log y := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  set K : ℕ := ⌊Real.log (y ^ 3) / Real.log 2⌋₊ + 1
  have hy3_le_2K : y ^ 3 ≤ (2 : ℝ) ^ K := by
    have hlt : Real.log (y ^ 3) / Real.log 2 < (K : ℝ) := by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log (y ^ 3) < Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow 2 K]; exact (div_lt_iff₀ hlog2).mp hlt
    exact ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt).le
  set T_of : ℕ → ℝ := fun k ↦ min (y ^ 3) ((2 : ℝ) ^ (k + 1))
  have hT_mem : ∀ k : ℕ, T_of k ∈ Set.Icc (1 : ℝ) (y ^ 3) := fun k ↦
    ⟨le_min hy3_ge1 (one_le_pow₀ one_le_two), min_le_left _ _⟩
  have hpt : ∀ (χ : DirichletCharacter ℂ l) (ρ : ℂ),
      ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H →
      (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) ≤
        (if |ρ.im| ≤ 1 then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re else 0) +
          ∑ k ∈ Finset.range K,
            if |ρ.im| ≤ T_of k then
              2 * (T_of k)⁻¹ * ((DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re)
            else 0 := by
    intro χ ρ hρ
    set w : ℝ := (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re
    have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
    have hw_div : (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) =
        w / (|ρ.im| + 1) := (mul_div_assoc _ _ _).symm
    rw [hw_div]
    obtain ⟨_, _, _, _, him_H⟩ := DirichletCharacter.mem_zeroDensityFinset.mp hρ
    have him_y3 : |ρ.im| ≤ y ^ 3 := him_H.trans hH_le
    by_cases him1 : |ρ.im| ≤ 1
    · have h1 : w / (|ρ.im| + 1) ≤ w := div_le_self hw_nn (by linarith [abs_nonneg ρ.im])
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
          if |ρ.im| ≤ T_of k then 2 * (T_of k)⁻¹ * w else 0 :=
        Finset.sum_nonneg fun k _ ↦ by
          split_ifs
          · have : 0 < T_of k := lt_of_lt_of_le zero_lt_one (hT_mem k).1; positivity
          · exact le_rfl
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd him1 hnot]
      linarith
    · push Not at him1
      obtain ⟨k₀, hk₀, hlo, hhi⟩ := exists_dyadic_band him1 (him_y3.trans hy3_le_2K)
      have him_Tk : |ρ.im| ≤ T_of k₀ := le_min him_y3 hhi
      have hTk_pos : 0 < T_of k₀ := lt_of_lt_of_le zero_lt_one (hT_mem k₀).1
      have hTk_le : T_of k₀ ≤ 2 * (|ρ.im| + 1) := by
        have hmin : T_of k₀ ≤ (2 : ℝ) ^ (k₀ + 1) := min_le_right _ _
        have hpow : (2 : ℝ) ^ (k₀ + 1) = 2 * (2 : ℝ) ^ k₀ := pow_succ' 2 k₀
        linarith
      have hinv : w / (|ρ.im| + 1) ≤ 2 * (T_of k₀)⁻¹ * w := by
        rw [show 2 * (T_of k₀)⁻¹ * w = w / (T_of k₀ / 2) by field_simp]
        exact div_le_div_of_nonneg_left hw_nn (by positivity) (by linarith)
      have hsingle := Finset.single_le_sum (s := Finset.range K)
        (f := fun k ↦ if |ρ.im| ≤ T_of k then 2 * (T_of k)⁻¹ * w else 0)
        (fun k _ ↦ by
          split_ifs
          · have : 0 < T_of k := lt_of_lt_of_le zero_lt_one (hT_mem k).1; positivity
          · exact le_rfl)
        (Finset.mem_range.mpr hk₀)
      simp only [him_Tk, ↓reduceIte] at hsingle
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr him1), zero_add]
      exact hinv.trans hsingle
  have hstep1 : ∑ χ : DirichletCharacter ℂ l,
      ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
        (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) ≤
      (∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
          if |ρ.im| ≤ 1 then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re else 0) +
      ∑ k ∈ Finset.range K,
        ∑ χ : DirichletCharacter ℂ l,
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
            if |ρ.im| ≤ T_of k then
              2 * (T_of k)⁻¹ * ((DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re)
            else 0 := by
    calc _ ≤ ∑ χ : DirichletCharacter ℂ l,
          ((∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
              if |ρ.im| ≤ 1 then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re
              else 0) +
            ∑ k ∈ Finset.range K,
              ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
                if |ρ.im| ≤ T_of k then
                  2 * (T_of k)⁻¹ * ((DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re)
                else 0) := Finset.sum_le_sum fun χ _ ↦ by
          rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun ρ hρ ↦ hpt χ ρ hρ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hsub_le : ∀ T ∈ Set.Icc (1 : ℝ) (y ^ 3),
      ∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
          (if |ρ.im| ≤ T then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re else 0) ≤
        ∑ χ : DirichletCharacter ℂ l,
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
            (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re := fun T _ ↦
    Finset.sum_le_sum fun χ _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ ?_) fun _ _ _ ↦ by positivity
      obtain ⟨hmem, him_T⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hL, h0, h1, hθ, _⟩ := DirichletCharacter.mem_zeroDensityFinset.mp hmem
      exact DirichletCharacter.mem_zeroDensityFinset.mpr ⟨hL, h0, h1, hθ, him_T⟩
  have hband0 : ∑ χ : DirichletCharacter ℂ l,
      ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
        (if |ρ.im| ≤ 1 then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re else 0) ≤ M :=
    (hsub_le 1 ⟨le_rfl, hy3_ge1⟩).trans (by simpa using hM 1 ⟨le_rfl, hy3_ge1⟩)
  have hbandk : ∀ k ∈ Finset.range K,
      ∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
          (if |ρ.im| ≤ T_of k then
            2 * (T_of k)⁻¹ * ((DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re)
          else 0) ≤ 2 * M := by
    intro k _
    have hpull : (∑ χ : DirichletCharacter ℂ l,
        ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
          if |ρ.im| ≤ T_of k then
            2 * (T_of k)⁻¹ * ((DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re)
          else 0) =
        2 * (T_of k)⁻¹ * ∑ χ : DirichletCharacter ℂ l,
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
            if |ρ.im| ≤ T_of k then
              (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re else 0 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hpull]
    have hTk_pos : 0 < T_of k := lt_of_lt_of_le zero_lt_one (hT_mem k).1
    have h2T_nn : 0 ≤ 2 * (T_of k)⁻¹ := by positivity
    calc 2 * (T_of k)⁻¹ * ∑ χ : DirichletCharacter ℂ l,
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
            (if |ρ.im| ≤ T_of k then (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re
              else 0)
        ≤ 2 * (T_of k)⁻¹ * ∑ χ : DirichletCharacter ℂ l,
            ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ (T_of k),
              (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re :=
          mul_le_mul_of_nonneg_left (hsub_le (T_of k) (hT_mem k)) h2T_nn
      _ = 2 * ((T_of k)⁻¹ * ∑ χ : DirichletCharacter ℂ l,
            ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ (T_of k),
              (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re) := by ring
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left (hM (T_of k) (hT_mem k)) zero_le_two
  have htot : ∑ χ : DirichletCharacter ℂ l,
      ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
        (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) ≤
      (1 + 2 * (K : ℝ)) * M := by
    have hsumk := (Finset.sum_le_sum hbandk).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring :
        ∑ _k ∈ Finset.range K, (2 * M) = 2 * (K : ℝ) * M)
    linarith
  have hK_bd : 1 + 2 * (K : ℝ) ≤ (1 + 6 / Real.log 2 + 3) * Real.log y := by
    have hfl : (⌊Real.log (y ^ 3) / Real.log 2⌋₊ : ℝ) ≤ 3 * Real.log y / Real.log 2 :=
      (Nat.floor_le (div_nonneg (Real.log_nonneg hy3_ge1) hlog2.le)).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
    have hK_le : (K : ℝ) ≤ 3 * Real.log y / Real.log 2 + 1 := by
      dsimp only [K]; push_cast; linarith
    have hdiv : 2 * (3 * Real.log y / Real.log 2) = (6 / Real.log 2) * Real.log y := by ring
    nlinarith
  exact htot.trans (mul_le_mul_of_nonneg_right hK_bd hM_nn)

/-! ### Section 2: Maier–Sankaranarayanan zero-density bound on `moebiusExpSum` -/

/-- For every `y ≥ 1`, the height-supremum image set on `Set.Icc (1 : ℝ) (y ^ 3)` appearing in the
Maier–Sankaranarayanan zero-density bound is nonempty. -/
theorem nonempty_maierSankaranarayanan_image (q l : ℕ) [NeZero l] (θ ε : ℝ) {y : ℝ}
    (hy : 1 ≤ y) :
    ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) +
          y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)) ''
      Set.Icc (1 : ℝ) (y ^ 3)).Nonempty :=
  (Set.nonempty_Icc.mpr (one_le_pow₀ hy)).image _

/-- For every `q : ℕ`, `l ≥ 1`, and `ε ≥ 0`, the height-supremum image set on
`Set.Icc (1 : ℝ) (y ^ 3)` appearing in the Maier–Sankaranarayanan zero-density bound is bounded
above. -/
theorem bddAbove_maierSankaranarayanan_image (q l : ℕ) [NeZero l]
    (θ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    BddAbove ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) +
          y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)) ''
      Set.Icc (1 : ℝ) (y ^ 3)) := by
  by_cases hne : (Set.Icc (1 : ℝ) (y ^ 3)).Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    have hy3_ge1 : (1 : ℝ) ≤ y ^ 3 := hT₀.1.trans hT₀.2
    have hy1 : 1 ≤ y := by
      by_contra hlt; push Not at hlt
      rcases le_or_gt 0 y with hy0 | hyneg
      · linarith [pow_lt_pow_left₀ hlt hy0 (by omega : 3 ≠ 0)]
      · linarith [Odd.pow_neg (by decide : Odd 3) hyneg]
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    set Z_max : ℝ := DirichletCharacter.zeroDensitySum l (1 / 2) (y ^ 3)
    set I_max : ℝ := y ^ 3 * (l.totient : ℝ) * y ^ (θ + ε) + y ^ (1 + ε) * Z_max
    refine ⟨((q : ℝ) * y ^ 3) ^ ε * I_max, ?_⟩
    rintro _ ⟨T, ⟨hT1, hTy3⟩, rfl⟩
    have hZ_nn : 0 ≤ Z_max := DirichletCharacter.zeroDensitySum_nonneg l (1 / 2) (y ^ 3)
    have hI_nn : 0 ≤ I_max := by dsimp only [I_max]; positivity
    have hint_le : (∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) +
          y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)) ≤ I_max := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (intervalIntegrable_ms_integrand l hy_pos θ ε T (1 / 2) 1)
        (intervalIntegrable_const (c := I_max)) fun σ hσ ↦ add_le_add (by gcongr)
          (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hσ.2]))
            ((DirichletCharacter.zeroDensitySum_anti_sigma l hσ.1).trans
              (DirichletCharacter.zeroDensitySum_mono_T l hTy3))
            (DirichletCharacter.zeroDensitySum_nonneg l σ T) (Real.rpow_nonneg hy_pos.le _))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
    have hint_nn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) +
          y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T) :=
      intervalIntegral.integral_nonneg (by norm_num) fun σ _ ↦ add_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (DirichletCharacter.zeroDensitySum_nonneg l σ T))
    exact (mul_le_mul (mul_le_mul (inv_le_one_of_one_le₀ hT1)
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hTy3 (by positivity)) hε)
      (by positivity) zero_le_one) hint_le hint_nn (by positivity)).trans_eq (by ring)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]; exact bddAbove_empty

private lemma half_totient_mul_rpow_le_ms_at_T (q l : ℕ) [NeZero l]
    {θ ε y T : ℝ} (hy : 1 ≤ y) (hT : T ∈ Set.Icc (1 : ℝ) (y ^ 3)) (hε : 0 ≤ ε) :
    (1 / 2 : ℝ) * ((q : ℝ) * T) ^ ε * (l.totient : ℝ) * y ^ (θ + ε) ≤
      sSup ((fun u : ℝ ↦ u⁻¹ * ((q : ℝ) * u) ^ ε *
        ∫ σ in (1 / 2 : ℝ)..1,
          (u * (l.totient : ℝ) * y ^ (θ + ε) +
            y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ u)) ''
        Set.Icc (1 : ℝ) (y ^ 3)) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hT_pos : 0 < T := zero_lt_one.trans_le hT.1
  have hint_ge : (1 / 2 : ℝ) * (T * (l.totient : ℝ) * y ^ (θ + ε)) ≤
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) +
          y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      intervalIntegrable_const (intervalIntegrable_ms_integrand l hy_pos θ ε T (1 / 2) 1)
      fun σ _ ↦ le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hy_pos.le _)
        (DirichletCharacter.zeroDensitySum_nonneg l σ T))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  exact ((by field_simp [hT_pos.ne'] :
    (1 / 2 : ℝ) * ((q : ℝ) * T) ^ ε * (l.totient : ℝ) * y ^ (θ + ε) =
      T⁻¹ * ((q : ℝ) * T) ^ ε * ((1 / 2 : ℝ) * (T * (l.totient : ℝ) * y ^ (θ + ε)))).le.trans
    (mul_le_mul_of_nonneg_left hint_ge (by positivity))).trans
      (le_csSup (bddAbove_maierSankaranarayanan_image q l θ hε y) ⟨T, hT, rfl⟩)

private lemma norm_divisor_gauss_abel_le {q : ℕ} (d : {y // y ∈ q.divisors})
    {x : ℝ} (β : ℝ) (r : ℤ) (hx : 0 ≤ x)
    (M_char : DirichletCharacter ℂ (q / d.1) → ℝ)
    (hM0 : ∀ χ, 0 ≤ M_char χ)
    (hMN : ∀ χ, ∀ N ∈ Finset.Icc 1 ⌊x / (d.1 : ℝ)⌋₊,
      ‖moebiusCharSum (N : ℝ)
        (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2)))‖ ≤ M_char χ) :
    ‖(ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / d.1),
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
            ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
              (ArithmeticFunction.moebius m : ℂ) *
                (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤
      2 * Real.pi * ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
        (1 + x * |β|) * ∑ χ : DirichletCharacter ℂ (q / d.1), M_char χ := by
  have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
  have hd_pos_r : (0 : ℝ) < (d.1 : ℝ) := Nat.cast_pos.mpr hd_pos
  have htot_pos : (0 : ℝ) < (Nat.totient (q / d.1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos (q / d.1)))
  have hμd : ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d.1)
  have hpre : ‖(ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹‖ ≤
      (Nat.totient (q / d.1) : ℝ)⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htot_pos]
    exact mul_le_of_le_one_left (inv_nonneg.mpr htot_pos.le) hμd
  have hsum_χ : ‖∑ χ : DirichletCharacter ℂ (q / d.1),
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
          ∑ m ∈ Finset.Icc 1 ⌊x / (d.1 : ℝ)⌋₊,
            (ArithmeticFunction.moebius m : ℂ) *
              (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
              CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤
      ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi * (1 + x * |β|)) *
        ∑ χ : DirichletCharacter ℂ (q / d.1), M_char χ := by
    calc _ ≤ ∑ χ : DirichletCharacter ℂ (q / d.1),
          ‖gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
            ∑ m ∈ Finset.Icc 1 ⌊x / (d.1 : ℝ)⌋₊,
              (ArithmeticFunction.moebius m : ℂ) *
                (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ (q / d.1),
            ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((2 * Real.pi * (1 + x * |β|)) * M_char χ) := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          rw [norm_mul, norm_mul]
          have hg : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact norm_gaussSum_inv_stdAddChar_le_sqrt χ
          have hgχ : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ (r : ZMod (q / d.1))‖ ≤
              ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
            (mul_le_mul hg (χ.norm_le_one _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
          have hab := norm_sum_Icc_mul_stdExp_le (K := ⌊x / (d.1 : ℝ)⌋₊)
            (f := fun m ↦ (ArithmeticFunction.moebius m : ℂ) *
              (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m)
            (hM0 χ) (fun N hN ↦ by simpa [moebiusCharSum_def] using hMN χ N hN) (β * (d.1 : ℝ))
          have hfl_mul : (⌊x / (d.1 : ℝ)⌋₊ : ℝ) * |β * (d.1 : ℝ)| ≤ x * |β| := by
            have hfl : (⌊x / (d.1 : ℝ)⌋₊ : ℝ) ≤ x / (d.1 : ℝ) :=
              Nat.floor_le (div_nonneg hx hd_pos_r.le)
            rw [abs_mul, abs_of_pos hd_pos_r]
            exact (mul_le_mul_of_nonneg_right hfl (by positivity)).trans_eq
              (by field_simp [hd_pos_r.ne'])
          have h2pi : 1 + 2 * Real.pi * (⌊x / (d.1 : ℝ)⌋₊ : ℝ) * |β * (d.1 : ℝ)| ≤
              2 * Real.pi * (1 + x * |β|) := by nlinarith [Real.two_le_pi, Real.pi_pos]
          exact mul_le_mul hgχ (hab.trans (mul_le_mul_of_nonneg_right h2pi (hM0 χ)))
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [norm_mul]
  exact (mul_le_mul hpre hsum_χ (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Maier–Sankaranarayanan zero-density bound** for the Möbius exponential sum `moebiusExpSum`:
for every `δ > 0`, `θ ∈ [1 / 2 + δ, 1 - δ]`, and `ε > 0`, there exists `C > 0` such that for all
`x ≥ 1`, `α : ℝ`, `q ≥ 1`, and `r : ℤ` with `Nat.Coprime r.natAbs q`, `‖moebiusExpSum x α‖` is
bounded by `C` times `(q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε)` plus the divisor sum over `d ∣ q` of
`(q / d) ^ (1 / 2) * φ(q / d)⁻¹ * (1 + x * |α - r / q|)` times the supremum over
`T ∈ [1, (x / d) ^ 3]` of the character-summed zero-density integral. -/
theorem exists_norm_moebiusExpSum_le_maierSankaranarayanan {δ θ ε : ℝ}
    (hδ : 0 < δ) (hθ_lo : 1 / 2 + δ ≤ θ) (hθ_hi : θ ≤ 1 - δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q →
      ‖moebiusExpSum x α‖ ≤
        C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          ∑ d ∈ q.divisors.attach,
            ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
              (1 + x * |α - (r : ℝ) / q|) *
              sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
                ∫ σ in (1 / 2 : ℝ)..1,
                  (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε) +
                    (x / (d.1 : ℝ)) ^ (σ + ε) *
                      DirichletCharacter.zeroDensitySum (q / d.1) σ T)) ''
                Set.Icc (1 : ℝ) ((x / (d.1 : ℝ)) ^ 3))) := by
  set ε₁ : ℝ := min (1 / 16) (ε / 10)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_hi : ε₁ ≤ 1 / 16 := min_le_left _ _
  have h10ε₁ : 10 * ε₁ ≤ ε := by linarith [min_le_right (1 / 16 : ℝ) (ε / 10)]
  obtain ⟨C_sc, hC_sc, hsc⟩ :=
    exists_norm_moebiusCharSum_le_zeroDensityFinset hδ hθ_lo hθ_hi hε₁_pos hε₁_hi
  obtain ⟨C_half, hC_half, hhalf⟩ := DirichletCharacter.exists_zeroDensitySum_half_rpow_le hε₁_pos
  obtain ⟨C_tot, hC_tot, htot_inv⟩ := exists_totient_inv_le_rpow hε₁_pos
  set K_dyad : ℝ := 1 + 6 / Real.log 2 + 3
  have hK_dyad_pos : 0 < K_dyad := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [K_dyad]; positivity
  set C_big : ℝ := 2 * Real.pi * C_sc *
    (2 * ε₁⁻¹ + K_dyad * (2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2))
  set C_out : ℝ := max (32 * Real.pi) C_big
  refine ⟨C_out, by positivity, fun {x} α {q} _ r hx hr ↦ ?_⟩
  set β : ℝ := α - (r : ℝ) / q
  rw [show α = (r : ℝ) / q + β by dsimp only [β]; ring, moebiusExpSum_rat_add_eq x r hr β]
  have hx_nn : 0 ≤ x := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hfirst_nn : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) := by positivity
  have hdiv_bound : ∀ d : {y // y ∈ q.divisors},
      ‖(ArithmeticFunction.moebius d.1 : ℂ) * ((Nat.totient (q / d.1) : ℝ) : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ (q / d.1),
            gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod (q / d.1)) *
              ∑ m ∈ Finset.Icc 1 ⌊x / d.1⌋₊,
                (ArithmeticFunction.moebius m : ℂ) *
                  (χ.changeLevel (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2))) m *
                  CircleMethod.stdExp (β * (d.1 : ℝ) * (m : ℝ))‖ ≤
        C_out * (((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
          (1 + x * |β|) *
          sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
            ∫ σ in (1 / 2 : ℝ)..1,
              (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε) +
                (x / (d.1 : ℝ)) ^ (σ + ε) *
                  DirichletCharacter.zeroDensitySum (q / d.1) σ T)) ''
            Set.Icc (1 : ℝ) ((x / (d.1 : ℝ)) ^ 3))) := by
    intro d
    set l : ℕ := q / d.1
    set y : ℝ := x / (d.1 : ℝ)
    set hqd : l ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2)
    have hl_pos : 0 < l := NeZero.pos l
    have hl_le_q : (l : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.div_le_self q d.1)
    have htot_pos : (0 : ℝ) < (l.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl_pos)
    have hcard_char : (Fintype.card (DirichletCharacter ℂ l) : ℝ) = (l.totient : ℝ) := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    set S_sup : ℝ := sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
      ∫ σ in (1 / 2 : ℝ)..1,
        (T * (l.totient : ℝ) * y ^ (θ + ε) +
          y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)) ''
      Set.Icc (1 : ℝ) (y ^ 3))
    by_cases hy1 : y < 1
    · have hy_nn : 0 ≤ y := div_nonneg hx_nn (Nat.cast_nonneg d.1)
      have hfl0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
      have hemp : Set.Icc (1 : ℝ) (y ^ 3) = ∅ :=
        Set.Icc_eq_empty (not_le.mpr (by simpa using pow_lt_pow_left₀ hy1 hy_nn (by omega : 3 ≠ 0)))
      have hS0 : S_sup = 0 := by dsimp only [S_sup]; rw [hemp, Set.image_empty, Real.sSup_empty]
      simp [hfl0, hS0]
    push Not at hy1
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    have hy3_ge1 : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ hy1
    have hS_ge_T1 : (1 / 2 : ℝ) * (q : ℝ) ^ ε * (l.totient : ℝ) * y ^ (θ + ε) ≤ S_sup := by
      simpa only [mul_one] using half_totient_mul_rpow_le_ms_at_T q l hy1 ⟨le_rfl, hy3_ge1⟩ hε.le
    have hS_nn : 0 ≤ S_sup := (by positivity :
      0 ≤ (1 / 2 : ℝ) * (q : ℝ) ^ ε * (l.totient : ℝ) * y ^ (θ + ε)).trans hS_ge_T1
    by_cases hy8 : y < 8
    · have htriv := norm_divisor_gauss_abel_le d β r hx_nn (fun _ ↦ 8) (fun _ ↦ by norm_num)
        fun χ N hN ↦ (norm_moebiusCharSum_le (Nat.cast_nonneg N) _).trans
          (((Nat.le_floor_iff hy_pos.le).mp (Finset.mem_Icc.mp hN).2).trans hy8.le)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_char] at htriv
      have h1_le_qy : (1 : ℝ) ≤ (q : ℝ) ^ ε * y ^ (θ + ε) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq1 hε.le)
          (Real.one_le_rpow hy1 (by linarith))
      have htot_le_2S : (l.totient : ℝ) ≤ 2 * S_sup := by nlinarith [hS_ge_T1]
      calc _ ≤ 2 * Real.pi * (l : ℝ) ^ (1 / 2 : ℝ) * (l.totient : ℝ)⁻¹ * (1 + x * |β|) *
              ((2 * S_sup) * 8) := htriv.trans (by gcongr)
        _ = (32 * Real.pi) * ((l : ℝ) ^ (1 / 2 : ℝ) * (l.totient : ℝ)⁻¹ *
              (1 + x * |β|) * S_sup) := by ring
        _ ≤ C_out * ((l : ℝ) ^ (1 / 2 : ℝ) * (l.totient : ℝ)⁻¹ * (1 + x * |β|) * S_sup) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    push Not at hy8
    set η : ℝ := min (δ / 2) (min ε₁ (1 / 4))
    have hη_le_ε₁ : η ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
    set H : ℝ := (⌊y ^ 3 / 4⌋₊ : ℝ) + 6
    set M_char : DirichletCharacter ℂ l → ℝ := fun χ ↦
      C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) *
        (Real.log y * y ^ (θ + η) +
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
            (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ (ρ.re + η) / (|ρ.im| + 1)))
    have hM_nn : ∀ χ, 0 ≤ M_char χ := fun χ ↦ by
      dsimp only [M_char]
      have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hsum_nn : 0 ≤ ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
          (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ (ρ.re + η) / (|ρ.im| + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      positivity
    have hM_bd : ∀ χ, ∀ N ∈ Finset.Icc 1 ⌊y⌋₊,
        ‖moebiusCharSum (N : ℝ) (χ.changeLevel hqd)‖ ≤ M_char χ := by
      intro χ N hN
      rcases Finset.mem_Icc.mp hN with ⟨hN1, hNy⟩
      have hstep : ‖moebiusCharSum (N : ℝ) (χ.changeLevel hqd)‖ ≤
          C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) *
            (Real.log y * y ^ (θ + η) +
              ∑ ρ ∈ DirichletCharacter.zeroDensityFinset (χ.changeLevel hqd) θ H,
                (DirichletCharacter.zeroDensityOrder (χ.changeLevel hqd) ρ : ℝ) *
                  (y ^ (ρ.re + η) / (|ρ.im| + 1))) :=
        hsc (χ.changeLevel hqd) N hy8 hN1 hNy
      have hsum_eq : ∑ ρ ∈ DirichletCharacter.zeroDensityFinset (χ.changeLevel hqd) θ H,
            (DirichletCharacter.zeroDensityOrder (χ.changeLevel hqd) ρ : ℝ) *
              (y ^ (ρ.re + η) / (|ρ.im| + 1)) =
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
            (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ (ρ.re + η) / (|ρ.im| + 1)) := by
        rw [DirichletCharacter.zeroDensityFinset_def, DirichletCharacter.zeroDensityFinset_def,
          DirichletCharacter.zeroDensityFinsetFrom_changeLevel]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        rw [DirichletCharacter.zeroDensityOrder_changeLevel hqd χ
          (DirichletCharacter.mem_zeroDensityFinsetFrom.mp hρ).2.1]
      dsimp only [M_char]
      rwa [hsum_eq] at hstep
    have hab := norm_divisor_gauss_abel_le d β r hx_nn M_char hM_nn hM_bd
    have hlogy_le : Real.log y ≤ ε₁⁻¹ * y ^ ε₁ := log_le_inv_mul_rpow hy_pos hε₁_pos
    have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hsum_M_split : ∑ χ : DirichletCharacter ℂ l, M_char χ ≤
        C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (l.totient : ℝ) * Real.log y * y ^ (θ + ε₁) +
          C_sc * (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) *
            ∑ χ : DirichletCharacter ℂ l,
              ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
                (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) := by
      dsimp only [M_char]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_char,
        ← Finset.mul_sum]
      have h1 : (l.totient : ℝ) *
          (C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (Real.log y * y ^ (θ + η))) ≤
          C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (l.totient : ℝ) * Real.log y * y ^ (θ + ε₁) := by
        rw [show (l.totient : ℝ) *
          (C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (Real.log y * y ^ (θ + η))) =
          C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (l.totient : ℝ) * Real.log y * y ^ (θ + η) by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) (by positivity)
      have h2 : C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) *
          ∑ χ : DirichletCharacter ℂ l,
            ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
              (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ (ρ.re + η) / (|ρ.im| + 1)) ≤
          C_sc * (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) *
            ∑ χ : DirichletCharacter ℂ l,
              ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
                (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) := by
        rw [show C_sc * (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) =
          (C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁)) * y ^ ε₁ by
            rw [show (4 * ε₁ : ℝ) = 3 * ε₁ + ε₁ by ring, Real.rpow_add hy_pos]; ring,
          mul_assoc (C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun χ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ _ ↦ ?_
        have hy_ρ : y ^ (ρ.re + η) ≤ y ^ ε₁ * y ^ ρ.re := by
          rw [Real.rpow_add hy_pos, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy1 hη_le_ε₁)
            (Real.rpow_nonneg hy_pos.le _)
        exact (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hy_ρ (by positivity)) (by positivity)).trans_eq (by ring)
      exact add_le_add h1 h2
    have hpiece1 : C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (l.totient : ℝ) * Real.log y *
        y ^ (θ + ε₁) ≤ C_sc * (2 * ε₁⁻¹) * S_sup := by
      have hq_pow : (q : ℝ) ^ ε₁ ≤ (q : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      have hy_pow : y ^ (3 * ε₁) * Real.log y * y ^ (θ + ε₁) ≤ ε₁⁻¹ * y ^ (θ + ε) :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogy_le (by positivity))
          (by positivity)).trans_eq (by
            rw [show y ^ (3 * ε₁) * (ε₁⁻¹ * y ^ ε₁) * y ^ (θ + ε₁) =
              ε₁⁻¹ * (y ^ (3 * ε₁) * y ^ ε₁ * y ^ (θ + ε₁)) by ring,
              ← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; ring_nf :
            _ = ε₁⁻¹ * y ^ (θ + 5 * ε₁))).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
            (by positivity))
      calc C_sc * (q : ℝ) ^ ε₁ * y ^ (3 * ε₁) * (l.totient : ℝ) * Real.log y * y ^ (θ + ε₁)
          = C_sc * (q : ℝ) ^ ε₁ * (l.totient : ℝ) *
              (y ^ (3 * ε₁) * Real.log y * y ^ (θ + ε₁)) := by ring
        _ ≤ C_sc * (q : ℝ) ^ ε * (l.totient : ℝ) * (ε₁⁻¹ * y ^ (θ + ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq_pow hC_sc.le) htot_pos.le) hy_pow
              (by positivity) (by positivity)
        _ = C_sc * (2 * ε₁⁻¹) * ((1 / 2 : ℝ) * (q : ℝ) ^ ε * (l.totient : ℝ) * y ^ (θ + ε)) :=
            by ring
        _ ≤ C_sc * (2 * ε₁⁻¹) * S_sup := mul_le_mul_of_nonneg_left hS_ge_T1 (by positivity)
    have hT_bound : ∀ T ∈ Set.Icc (1 : ℝ) (y ^ 3),
        (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
          (T⁻¹ * ∑ χ : DirichletCharacter ℂ l,
            ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ T,
              (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * y ^ ρ.re) ≤
          (2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup := by
      intro T hT
      have hT1 : 1 ≤ T := hT.1
      have hT_pos : 0 < T := zero_lt_one.trans_le hT1
      have hftc := sum_zeroDensityFinset_rpow_le_integral l (by linarith : 1 / 2 ≤ θ)
        (by linarith : 1 < y) (T := T)
      have hl_tot : (l : ℝ) ≤ C_tot * (l.totient : ℝ) * (l : ℝ) ^ ε₁ := by
        calc (l : ℝ) = (l.totient : ℝ) * (l : ℝ) * (l.totient : ℝ)⁻¹ := by field_simp [htot_pos.ne']
          _ ≤ (l.totient : ℝ) * (l : ℝ) * (C_tot * (l : ℝ) ^ (ε₁ - 1)) :=
              mul_le_mul_of_nonneg_left (htot_inv l hl_pos) (by positivity)
          _ = C_tot * (l.totient : ℝ) * (l : ℝ) ^ ε₁ := by
              rw [show (l.totient : ℝ) * (l : ℝ) * (C_tot * (l : ℝ) ^ (ε₁ - 1)) =
                C_tot * (l.totient : ℝ) * ((l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (ε₁ - 1)) by
                  rw [Real.rpow_one]; ring, ← Real.rpow_add (Nat.cast_pos.mpr hl_pos)]
              ring_nf
      have hend : (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
          (T⁻¹ * (y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l (1 / 2) T)) ≤
          (2 * ε₁⁻¹ * C_half * C_tot) * S_sup := by
        have hz_half := hhalf l T hT1
        have hz_nn := DirichletCharacter.zeroDensitySum_nonneg l (1 / 2) T
        have hlT_pow : ((l : ℝ) * T) ^ (1 + ε₁) = (l : ℝ) * (l : ℝ) ^ ε₁ * T * T ^ ε₁ := by
          rw [Real.mul_rpow (by positivity) hT_pos.le, Real.rpow_add (Nat.cast_pos.mpr hl_pos),
            Real.rpow_one, Real.rpow_add hT_pos, Real.rpow_one]; ring
        have hqT_pow : (q : ℝ) ^ ε₁ * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁ ≤ ((q : ℝ) * T) ^ ε := by
          calc (q : ℝ) ^ ε₁ * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁
              ≤ (q : ℝ) ^ ε₁ * (q : ℝ) ^ (2 * ε₁) * T ^ (3 * ε₁) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hl_le_q (by positivity)) (by positivity))
                  (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
                  (by positivity) (by positivity)
            _ = ((q : ℝ) * T) ^ (3 * ε₁) := by
                rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q)),
                  show ε₁ + 2 * ε₁ = 3 * ε₁ by ring, ← Real.mul_rpow (by positivity) hT_pos.le]
            _ ≤ ((q : ℝ) * T) ^ ε :=
                Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hq1 hT1)
                  (by linarith)
        have hy_end : y ^ (4 * ε₁) * Real.log y * y ^ (1 / 2 : ℝ) ≤ ε₁⁻¹ * y ^ (θ + ε) :=
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogy_le (by positivity))
            (by positivity)).trans_eq (by
              rw [show y ^ (4 * ε₁) * (ε₁⁻¹ * y ^ ε₁) * y ^ (1 / 2 : ℝ) =
                ε₁⁻¹ * (y ^ (4 * ε₁) * y ^ ε₁ * y ^ (1 / 2 : ℝ)) by ring,
                ← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; ring_nf :
              _ = ε₁⁻¹ * y ^ (1 / 2 + 5 * ε₁))).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
              (by positivity))
        have hz_step : T⁻¹ * DirichletCharacter.zeroDensitySum l (1 / 2) T ≤
            C_half * C_tot * (l.totient : ℝ) * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁ := by
          calc T⁻¹ * DirichletCharacter.zeroDensitySum l (1 / 2) T
              ≤ C_half * (l : ℝ) * (l : ℝ) ^ ε₁ * T ^ ε₁ :=
                (mul_le_mul_of_nonneg_left hz_half (by positivity)).trans_eq
                  (by rw [hlT_pow]; field_simp [hT_pos.ne'])
            _ ≤ C_half * (C_tot * (l.totient : ℝ) * (l : ℝ) ^ ε₁) * (l : ℝ) ^ ε₁ * T ^ ε₁ := by
                gcongr
            _ = C_half * C_tot * (l.totient : ℝ) * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁ := by
                rw [show C_half * (C_tot * (l.totient : ℝ) * (l : ℝ) ^ ε₁) * (l : ℝ) ^ ε₁ *
                  T ^ ε₁ = C_half * C_tot * (l.totient : ℝ) *
                    ((l : ℝ) ^ ε₁ * (l : ℝ) ^ ε₁) * T ^ ε₁ by ring,
                  ← Real.rpow_add (Nat.cast_pos.mpr hl_pos)]; ring_nf
        calc (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
              (T⁻¹ * (y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l (1 / 2) T))
            = (q : ℝ) ^ ε₁ * (y ^ (4 * ε₁) * Real.log y * y ^ (1 / 2 : ℝ)) *
                (T⁻¹ * DirichletCharacter.zeroDensitySum l (1 / 2) T) := by ring
          _ ≤ (q : ℝ) ^ ε₁ * (ε₁⁻¹ * y ^ (θ + ε)) *
                (C_half * C_tot * (l.totient : ℝ) * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy_end (by positivity)) hz_step
                (mul_nonneg (inv_nonneg.mpr hT_pos.le) hz_nn) (by positivity)
          _ ≤ (2 * ε₁⁻¹ * C_half * C_tot) *
                ((1 / 2 : ℝ) * ((q : ℝ) * T) ^ ε * (l.totient : ℝ) * y ^ (θ + ε)) := by
              rw [show (q : ℝ) ^ ε₁ * (ε₁⁻¹ * y ^ (θ + ε)) *
                (C_half * C_tot * (l.totient : ℝ) * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁) =
                (2 * ε₁⁻¹ * C_half * C_tot) * ((1 / 2 : ℝ) *
                  ((q : ℝ) ^ ε₁ * (l : ℝ) ^ (2 * ε₁) * T ^ ε₁) * (l.totient : ℝ) * y ^ (θ + ε)) by
                  ring]
              gcongr
          _ ≤ (2 * ε₁⁻¹ * C_half * C_tot) * S_sup :=
              mul_le_mul_of_nonneg_left (half_totient_mul_rpow_le_ms_at_T q l hy1 hT hε.le)
                (by positivity)
      have hint_piece : (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
          (T⁻¹ * (Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
            y ^ σ * DirichletCharacter.zeroDensitySum l σ T)) ≤ (ε₁⁻¹) ^ 2 * S_sup := by
        have hqT_ε₁ : (q : ℝ) ^ ε₁ ≤ ((q : ℝ) * T) ^ ε :=
          (Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hT1)
            hε₁_pos.le).trans (Real.rpow_le_rpow_of_exponent_le
              (one_le_mul_of_one_le_of_one_le hq1 hT1) (by linarith))
        have hy_log2 : y ^ (4 * ε₁) * (Real.log y) ^ 2 ≤ (ε₁⁻¹) ^ 2 * y ^ ε := by
          have hsq : (Real.log y) ^ 2 ≤ (ε₁⁻¹) ^ 2 * (y ^ ε₁) ^ 2 := by
            simpa only [mul_pow] using pow_le_pow_left₀ hlogy_nn hlogy_le 2
          calc y ^ (4 * ε₁) * (Real.log y) ^ 2
              ≤ y ^ (4 * ε₁) * ((ε₁⁻¹) ^ 2 * (y ^ ε₁) ^ 2) := by gcongr
            _ = (ε₁⁻¹) ^ 2 * y ^ (6 * ε₁) := by
                rw [sq (y ^ ε₁), ← Real.rpow_add hy_pos,
                  show y ^ (4 * ε₁) * ((ε₁⁻¹) ^ 2 * y ^ (ε₁ + ε₁)) =
                    (ε₁⁻¹) ^ 2 * (y ^ (4 * ε₁) * y ^ (ε₁ + ε₁)) by ring,
                  ← Real.rpow_add hy_pos]; ring_nf
            _ ≤ (ε₁⁻¹) ^ 2 * y ^ ε :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
                  (by positivity)
        have hint_nn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..1,
            y ^ σ * DirichletCharacter.zeroDensitySum l σ T :=
          intervalIntegral.integral_nonneg (by norm_num) fun σ _ ↦
            mul_nonneg (Real.rpow_nonneg hy_pos.le _)
              (DirichletCharacter.zeroDensitySum_nonneg l σ T)
        have hint_pull : y ^ ε * (∫ σ in (1 / 2 : ℝ)..1,
            y ^ σ * DirichletCharacter.zeroDensitySum l σ T) ≤
            ∫ σ in (1 / 2 : ℝ)..1,
              (T * (l.totient : ℝ) * y ^ (θ + ε) +
                y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T) := by
          rw [← intervalIntegral.integral_const_mul]
          have h0 : IntervalIntegrable
              (fun σ : ℝ ↦ y ^ σ * DirichletCharacter.zeroDensitySum l σ T) volume (1 / 2) 1 := by
            simpa only [add_zero] using
              intervalIntegrable_rpow_mul_zeroDensitySum l hy_pos 0 T (1 / 2) 1
          refine intervalIntegral.integral_mono_on (by norm_num) (h0.const_mul (y ^ ε))
            (intervalIntegrable_ms_integrand l hy_pos θ ε T (1 / 2) 1) fun σ _ ↦ ?_
          rw [show y ^ ε * (y ^ σ * DirichletCharacter.zeroDensitySum l σ T) =
            y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T by
              rw [Real.rpow_add hy_pos]; ring]
          exact le_add_of_nonneg_left (by positivity)
        calc (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
              (T⁻¹ * (Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
                y ^ σ * DirichletCharacter.zeroDensitySum l σ T))
            = ((q : ℝ) ^ ε₁ * (y ^ (4 * ε₁) * (Real.log y) ^ 2)) *
                (T⁻¹ * ∫ σ in (1 / 2 : ℝ)..1,
                  y ^ σ * DirichletCharacter.zeroDensitySum l σ T) := by ring
          _ ≤ (ε₁⁻¹) ^ 2 * (T⁻¹ * ((q : ℝ) * T) ^ ε *
                (y ^ ε * ∫ σ in (1 / 2 : ℝ)..1,
                  y ^ σ * DirichletCharacter.zeroDensitySum l σ T)) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hqT_ε₁ hy_log2 (by positivity) (by positivity))
                (mul_nonneg (inv_nonneg.mpr hT_pos.le) hint_nn)).trans_eq (by ring)
          _ ≤ (ε₁⁻¹) ^ 2 * (T⁻¹ * ((q : ℝ) * T) ^ ε *
                ∫ σ in (1 / 2 : ℝ)..1,
                  (T * (l.totient : ℝ) * y ^ (θ + ε) +
                    y ^ (σ + ε) * DirichletCharacter.zeroDensitySum l σ T)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hint_pull (by positivity)) (by positivity)
          _ ≤ (ε₁⁻¹) ^ 2 * S_sup :=
              mul_le_mul_of_nonneg_left
                (le_csSup (bddAbove_maierSankaranarayanan_image q l θ hε.le y) ⟨T, hT, rfl⟩)
                (by positivity)
      have hdist : (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
          (T⁻¹ * (y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l (1 / 2) T +
            Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
              y ^ σ * DirichletCharacter.zeroDensitySum l σ T)) =
          (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
            (T⁻¹ * (y ^ (1 / 2 : ℝ) * DirichletCharacter.zeroDensitySum l (1 / 2) T)) +
          (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y *
            (T⁻¹ * (Real.log y * ∫ σ in (1 / 2 : ℝ)..1,
              y ^ σ * DirichletCharacter.zeroDensitySum l σ T)) := by ring
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hftc (by positivity))
        (by positivity)).trans_eq hdist).trans (by linarith [hend, hint_piece])
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    set pre : ℝ := (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * Real.log y
    have hpre_pos : 0 < pre := by dsimp only [pre]; positivity
    have hdyad := sum_zeroDensityFinset_div_abs_im_le l (θ := θ) hy8
      (M := ((2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup) / pre) fun T hT ↦
        (le_div_iff₀' hpre_pos).mpr (hT_bound T hT)
    have hpiece2 : C_sc * (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) *
        ∑ χ : DirichletCharacter ℂ l,
          ∑ ρ ∈ DirichletCharacter.zeroDensityFinset χ θ H,
            (DirichletCharacter.zeroDensityOrder χ ρ : ℝ) * (y ^ ρ.re / (|ρ.im| + 1)) ≤
        C_sc * K_dyad * (2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup := by
      calc C_sc * (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) * _
          ≤ C_sc * (q : ℝ) ^ ε₁ * y ^ (4 * ε₁) *
              ((1 + 6 / Real.log 2 + 3) * Real.log y *
                (((2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup) / pre)) :=
            mul_le_mul_of_nonneg_left hdyad (by positivity)
        _ = C_sc * K_dyad *
              (pre * (((2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup) / pre)) := by
            generalize ((2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup) / pre = z
            dsimp only [pre, K_dyad]; ring
        _ = C_sc * K_dyad * (2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2) * S_sup := by
            rw [mul_div_cancel₀ _ hpre_pos.ne']; ring
    have hsum_M_le : ∑ χ : DirichletCharacter ℂ l, M_char χ ≤
        C_sc * (2 * ε₁⁻¹ + K_dyad * (2 * ε₁⁻¹ * C_half * C_tot + (ε₁⁻¹) ^ 2)) * S_sup :=
      hsum_M_split.trans (by linarith [hpiece1, hpiece2])
    refine (hab.trans ((mul_le_mul_of_nonneg_left hsum_M_le (by positivity)).trans_eq ?_)).trans
      (mul_le_mul_of_nonneg_right (le_max_right (32 * Real.pi) C_big) (by positivity))
    dsimp only [C_big]; ring
  calc ‖∑ d ∈ q.divisors.attach, _‖
      ≤ ∑ d ∈ q.divisors.attach, ‖_‖ := norm_sum_le _ _
    _ ≤ C_out * ∑ d ∈ q.divisors.attach, _ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ ↦ hdiv_bound d
    _ ≤ C_out * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) + ∑ d ∈ q.divisors.attach, _) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hfirst_nn) (by positivity)

/-- Weakened-exponent corollary of `exists_norm_moebiusExpSum_le_maierSankaranarayanan` with
`(q : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 + ε)` in the leading additive error term. -/
theorem exists_norm_moebiusExpSum_le_maierSankaranarayanan_sqrt {δ θ ε : ℝ}
    (hδ : 0 < δ) (hθ_lo : 1 / 2 + δ ≤ θ) (hθ_hi : θ ≤ 1 - δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q →
      ‖moebiusExpSum x α‖ ≤
        C * ((q : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 + ε) +
          ∑ d ∈ q.divisors.attach,
            ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ *
              (1 + x * |α - (r : ℝ) / q|) *
              sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε *
                ∫ σ in (1 / 2 : ℝ)..1,
                  (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε) +
                    (x / (d.1 : ℝ)) ^ (σ + ε) *
                      DirichletCharacter.zeroDensitySum (q / d.1) σ T)) ''
                Set.Icc (1 : ℝ) ((x / (d.1 : ℝ)) ^ 3))) := by
  obtain ⟨C, hC, hMS⟩ := exists_norm_moebiusExpSum_le_maierSankaranarayanan hδ hθ_lo hθ_hi hε
  refine ⟨C, hC, fun {x} α {q} _ r hx hr ↦ (hMS α r hx hr).trans ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hq_le : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  gcongr

/-! ### Section 3: Conditional zero-density consequences and the Density Hypothesis bound -/

/-- For every `a ≥ 1 / 2`, the abscissa-supremum image set
`(fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a` is nonempty. -/
theorem nonempty_rpow_mul_rpow_image {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) (q : ℕ) (B : ℝ → ℝ) :
    ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a).Nonempty :=
  (Set.nonempty_Icc.mpr ha).image _

/-- For every `x > 0`, `q ≥ 1`, and `B : ℝ → ℝ` continuous on `Set.Icc (1 / 2) a`, the
abscissa-supremum image set `(fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a` is
bounded above. -/
theorem bddAbove_rpow_mul_rpow_image {a x : ℝ} (hx : 0 < x) (q : ℕ) [NeZero q]
    {B : ℝ → ℝ} (hB : ContinuousOn B (Set.Icc (1 / 2) a)) :
    BddAbove ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcont : ContinuousOn (fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) (Set.Icc (1 / 2) a) :=
    (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl hx.ne').mul
      (continuousOn_const.rpow hB fun _ _ ↦ Or.inl hq_pos.ne')
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

/-- **Conditional rational-approximation bound from a general zero-density exponent**:
if `1 / 2 ≤ a ≤ 1`, `GeneralizedQuasiRiemannHypothesis a` holds, and `B : ℝ → ℝ` is continuous on
`[1 / 2, a]` with `0 ≤ B σ ≤ 1` and controls `DirichletCharacter.zeroDensitySum l σ T` by
`O_{ε'}((l T) ^ (B σ + ε'))` for `σ ∈ [1 / 2, a]` and `T ≥ 1`, then for every `ε > 0` there exists
`C > 0` such that for all `x ≥ 1`, `α : ℝ`, `q ≥ 1`, and `r : ℤ` with `Nat.Coprime r.natAbs q`,
`‖moebiusExpSum x α‖` is bounded without any `q ^ ε'` loss by
`C * (q ^ (-1 / 2) * x ^ (1 + ε) + (x ^ (1 / 2 + ε) * q ^ (1 / 2) + x ^ ε * q ^ (-1 / 2) *
  sup_{σ ∈ [1/2, a]} (x ^ σ * q ^ (B σ))) * (1 + x * |α - r / q|))`. -/
theorem exists_norm_moebiusExpSum_le_of_zeroDensity_exponent {a ε : ℝ} {B : ℝ → ℝ}
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 1)
    (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hB_cont : ContinuousOn B (Set.Icc (1 / 2) a))
    (hB_bounds : ∀ σ ∈ Set.Icc (1 / 2) a, 0 ≤ B σ ∧ B σ ≤ 1)
    (hB_zd : ∀ ε' : ℝ, 0 < ε' → ∃ C' : ℝ, 0 < C' ∧
      ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ a → 1 ≤ T →
        DirichletCharacter.zeroDensitySum l σ T ≤ C' * ((l : ℝ) * T) ^ (B σ + ε'))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q →
      ‖moebiusExpSum x α‖ ≤
        C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
              sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a)) *
            (1 + x * |α - (r : ℝ) / q|)) := by
  set δ : ℝ := min (1 / 8) (ε / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_hi : δ ≤ 1 / 8 := min_le_left _ _
  have h16δ : 16 * δ ≤ ε := by linarith [min_le_right (1 / 8 : ℝ) (ε / 16)]
  set θ : ℝ := 1 / 2 + δ
  have hθ_lo : 1 / 2 + δ ≤ θ := le_rfl
  have hθ_hi : θ ≤ 1 - δ := by dsimp only [θ]; linarith
  set ε₁ : ℝ := min (1 / 16) (ε / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have h16ε₁ : 16 * ε₁ ≤ ε := by linarith [min_le_right (1 / 16 : ℝ) (ε / 16)]
  obtain ⟨C_MS, hC_MS, hMS⟩ :=
    exists_norm_moebiusExpSum_le_maierSankaranarayanan hδ hθ_lo hθ_hi hε₁_pos
  obtain ⟨C_zd, hC_zd, hzd⟩ := hB_zd ε₁ hε₁_pos
  obtain ⟨C_div, hC_div, hdiv⟩ := exists_card_divisors_le_rpow hε₁_pos
  obtain ⟨C_tot, hC_tot, htot⟩ := exists_totient_inv_le_rpow hε₁_pos
  set K_sub : ℝ := max 1 (max (C_div / 2) (C_div * C_tot * C_zd))
  set C_A : ℝ := C_MS * K_sub
  refine ⟨max 1 C_A, by positivity, fun {x} α {q} _ r hx hr ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hq_pos_nat : 0 < q := NeZero.pos q
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  set S_B : ℝ := sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a)
  have hB_bdd : BddAbove ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (B σ)) '' Set.Icc (1 / 2) a) :=
    bddAbove_rpow_mul_rpow_image hx_pos q hB_cont
  have hSB_nn : 0 ≤ S_B :=
    (by positivity : 0 ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (B (1 / 2))).trans
      (le_csSup hB_bdd ⟨1 / 2, ⟨le_rfl, ha_lo⟩, rfl⟩)
  set Δ : ℝ := 1 + x * |α - (r : ℝ) / q|
  have hΔ_ge1 : 1 ≤ Δ := le_add_of_nonneg_right (by positivity)
  by_cases hqx2 : x ^ 2 < (q : ℝ)
  · have hx_le_qhalf : x ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg x) hqx2.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le,
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hstep1 : ‖moebiusExpSum x α‖ ≤ x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * Δ :=
      (norm_moebiusExpSum_le hx_pos.le α).trans
        ((by linarith : x ≤ 1 * (q : ℝ) ^ (1 / 2 : ℝ) * 1).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (Real.one_le_rpow hx (by positivity))
            (by positivity)) hΔ_ge1 zero_le_one (by positivity)))
    have hstep2 : x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * Δ ≤
        (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by
      linarith [show 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) by positivity,
        show 0 ≤ x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B * Δ by positivity]
    exact (hstep1.trans hstep2).trans
      ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left 1 C_A) (by positivity)))
  push Not at hqx2
  have hq_ε₁ : (q : ℝ) ^ ε₁ ≤ x ^ (2 * ε₁) :=
    (Real.rpow_le_rpow hq_pos.le hqx2 hε₁_pos.le).trans_eq
      (by rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; ring_nf)
  have hdiv_term : ∀ d : {y // y ∈ q.divisors},
      ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ * Δ *
        sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε₁ *
          ∫ σ in (1 / 2 : ℝ)..1,
            (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε₁) +
              (x / (d.1 : ℝ)) ^ (σ + ε₁) *
                DirichletCharacter.zeroDensitySum (q / d.1) σ T)) ''
          Set.Icc (1 : ℝ) ((x / (d.1 : ℝ)) ^ 3)) ≤
      ((1 / 2 : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) * (q : ℝ) ^ (1 / 2 : ℝ) +
        C_tot * C_zd * x ^ (13 * ε₁) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by
    intro d
    set l : ℕ := q / d.1
    set y : ℝ := x / (d.1 : ℝ)
    have hd_dvd : d.1 ∣ q := Nat.dvd_of_mem_divisors d.2
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    have hd1 : (1 : ℝ) ≤ (d.1 : ℝ) := Nat.one_le_cast.mpr hd_pos
    have hl_pos : 0 < l := NeZero.pos l
    have hl_pos_r : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
    have hl_le_q : (l : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.div_le_self q d.1)
    have hq_eq_dl : (q : ℝ) = (d.1 : ℝ) * (l : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
    have htot_pos : (0 : ℝ) < (l.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl_pos)
    have hy_le_x : y ≤ x := div_le_self hx_pos.le hd1
    by_cases hy1 : y < 1
    · have hy_nn : 0 ≤ y := div_nonneg hx_pos.le (Nat.cast_nonneg d.1)
      have hemp : Set.Icc (1 : ℝ) (y ^ 3) = ∅ :=
        Set.Icc_eq_empty (not_le.mpr (by simpa using pow_lt_pow_left₀ hy1 hy_nn (by omega : 3 ≠ 0)))
      rw [hemp, Set.image_empty, Real.sSup_empty, mul_zero]
      positivity
    push Not at hy1
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    have hsup_le : sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε₁ *
          ∫ σ in (1 / 2 : ℝ)..1,
            (T * (l.totient : ℝ) * y ^ (θ + ε₁) +
              y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T)) ''
          Set.Icc (1 : ℝ) (y ^ 3)) ≤
        (1 / 2 : ℝ) * (l.totient : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) +
          C_zd * x ^ (11 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by
      refine csSup_le (nonempty_maierSankaranarayanan_image q l θ ε₁ hy1) ?_
      rintro _ ⟨T, ⟨hT1, hTy3⟩, rfl⟩
      dsimp only
      have hT_pos : 0 < T := zero_lt_one.trans_le hT1
      have hTx3 : T ≤ x ^ 3 := hTy3.trans (pow_le_pow_left₀ hy_pos.le hy_le_x 3)
      have hqT_x5 : ((q : ℝ) * T) ^ ε₁ ≤ x ^ (5 * ε₁) := by
        have hmul : (q : ℝ) * T ≤ x ^ 5 :=
          (mul_le_mul hqx2 hTx3 hT_pos.le (sq_nonneg x)).trans_eq (by ring)
        calc ((q : ℝ) * T) ^ ε₁ ≤ (x ^ 5) ^ ε₁ :=
              Real.rpow_le_rpow (by positivity) hmul hε₁_pos.le
          _ = x ^ (5 * ε₁) := by rw [← Real.rpow_natCast x 5, ← Real.rpow_mul hx_pos.le]; ring_nf
      have hlT_x5 : ((l : ℝ) * T) ^ ε₁ ≤ x ^ (5 * ε₁) :=
        (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right hl_le_q hT_pos.le) hε₁_pos.le).trans hqT_x5
      have hint_add := intervalIntegral.integral_add (a := (1 / 2 : ℝ)) (b := 1)
        (intervalIntegrable_const (c := T * (l.totient : ℝ) * y ^ (θ + ε₁)))
        (intervalIntegrable_rpow_mul_zeroDensitySum l hy_pos ε₁ T (1 / 2) 1)
      rw [hint_add, intervalIntegral.integral_const, smul_eq_mul,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      have hp1 : T⁻¹ * ((q : ℝ) * T) ^ ε₁ * ((1 / 2 : ℝ) * (T * (l.totient : ℝ) * y ^ (θ + ε₁))) ≤
          (1 / 2 : ℝ) * (l.totient : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) := by
        have hy_θ : y ^ (θ + ε₁) ≤ x ^ (1 / 2 + δ + ε₁) := by
          dsimp only [θ]; exact Real.rpow_le_rpow hy_pos.le hy_le_x (by positivity)
        calc T⁻¹ * ((q : ℝ) * T) ^ ε₁ * ((1 / 2 : ℝ) * (T * (l.totient : ℝ) * y ^ (θ + ε₁)))
            = (1 / 2 : ℝ) * (l.totient : ℝ) * (((q : ℝ) * T) ^ ε₁ * y ^ (θ + ε₁)) := by
              field_simp [hT_pos.ne']
          _ ≤ (1 / 2 : ℝ) * (l.totient : ℝ) * (x ^ (5 * ε₁) * x ^ (1 / 2 + δ + ε₁)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hqT_x5 hy_θ (by positivity) (by positivity))
                (by positivity)
          _ = (1 / 2 : ℝ) * (l.totient : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) := by
              rw [← Real.rpow_add hx_pos]; ring_nf
      have hint_split := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rpow_mul_zeroDensitySum l hy_pos ε₁ T (1 / 2) a)
        (intervalIntegrable_rpow_mul_zeroDensitySum l hy_pos ε₁ T a 1)
      have hint_a1_zero : (∫ σ in a..1,
          y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T) = 0 := by
        rw [intervalIntegral.integral_of_le ha_hi]
        have hzero : Set.EqOn
            (fun σ : ℝ ↦ y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T) 0
            (Set.Ioc a 1) := fun σ hσ ↦ by
          dsimp only [Pi.zero_apply]
          rw [DirichletCharacter.zeroDensitySum_eq_zero_of_generalizedQuasiRiemannHypothesis
            l hGQRH hσ.1 T, mul_zero]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
        simp
      have hp2 : T⁻¹ * ((q : ℝ) * T) ^ ε₁ *
          (∫ σ in (1 / 2 : ℝ)..1, y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T) ≤
          C_zd * x ^ (11 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by
        rw [← hint_split, hint_a1_zero, add_zero]
        have hint_a_le : (∫ σ in (1 / 2 : ℝ)..a,
            y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T) ≤
            C_zd * T * x ^ (6 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by
          have hmono := intervalIntegral.integral_mono_on ha_lo
            (intervalIntegrable_rpow_mul_zeroDensitySum l hy_pos ε₁ T (1 / 2) a)
            (intervalIntegrable_const
              (c := C_zd * T * x ^ (6 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) *
                (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B))
            fun σ hσ ↦ by
              obtain ⟨hB0, hB1⟩ := hB_bounds σ hσ
              have hzd_σ := hzd l σ T hσ.1 hσ.2 hT1
              have hlT_split : ((l : ℝ) * T) ^ (B σ + ε₁) =
                  (l : ℝ) ^ (B σ) * T ^ (B σ) * ((l : ℝ) * T) ^ ε₁ := by
                rw [Real.rpow_add (by positivity), Real.mul_rpow hl_pos_r.le hT_pos.le]
              have hTB : T ^ (B σ) ≤ T := by
                simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hB1
              have hy_σ : y ^ (σ + ε₁) ≤ x ^ ε₁ * (x ^ σ * (d.1 : ℝ) ^ (-σ)) := by
                rw [Real.rpow_add hy_pos, mul_comm (y ^ σ)]
                have hy_d : y ^ σ = x ^ σ * (d.1 : ℝ) ^ (-σ) := by
                  dsimp only [y]
                  rw [Real.div_rpow hx_pos.le (by positivity), div_eq_mul_inv,
                    Real.rpow_neg (by positivity)]
                rw [hy_d]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hy_pos.le hy_le_x hε₁_pos.le) (by positivity)
              have hl_B : (l : ℝ) ^ (B σ) =
                  (l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (q : ℝ) ^ (B σ) * (d.1 : ℝ) ^ (1 / 2 - B σ) := by
                have hl_eq : (l : ℝ) = (q : ℝ) * (d.1 : ℝ) ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one, hq_eq_dl, mul_comm (d.1 : ℝ),
                    mul_inv_cancel_right₀ (by positivity)]
                have h1 : (l : ℝ) ^ (B σ - 1 / 2) =
                    (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (B σ) * (d.1 : ℝ) ^ (1 / 2 - B σ) := by
                  rw [hl_eq, Real.mul_rpow hq_pos.le (by positivity),
                    ← Real.rpow_mul (by positivity),
                    show (-1 : ℝ) * (B σ - 1 / 2) = 1 / 2 - B σ by ring,
                    show (q : ℝ) ^ (B σ - 1 / 2) = (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (B σ) by
                      rw [← Real.rpow_add hq_pos]; ring_nf]
                rw [show (l : ℝ) ^ (B σ) = (l : ℝ) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (B σ - 1 / 2) by
                  rw [← Real.rpow_add hl_pos_r]; ring_nf, h1]
                ring
              have hd_exp : (d.1 : ℝ) ^ (-σ) * (d.1 : ℝ) ^ (1 / 2 - B σ) ≤ 1 := by
                rw [← Real.rpow_add (Nat.cast_pos.mpr hd_pos)]
                exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by linarith [hσ.1, hB0])
              have hSB_σ : x ^ σ * (q : ℝ) ^ (B σ) ≤ S_B := le_csSup hB_bdd ⟨σ, hσ, rfl⟩
              calc y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T
                  ≤ (x ^ ε₁ * (x ^ σ * (d.1 : ℝ) ^ (-σ))) *
                      (C_zd * ((l : ℝ) * T) ^ (B σ + ε₁)) :=
                    mul_le_mul hy_σ hzd_σ (DirichletCharacter.zeroDensitySum_nonneg l σ T)
                      (by positivity)
                _ = C_zd * T ^ (B σ) * (x ^ ε₁ * ((l : ℝ) * T) ^ ε₁) *
                      ((l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))) *
                      (x ^ σ * (q : ℝ) ^ (B σ)) *
                      ((d.1 : ℝ) ^ (-σ) * (d.1 : ℝ) ^ (1 / 2 - B σ)) := by
                    rw [hlT_split, hl_B]; ring
                _ ≤ C_zd * T * (x ^ ε₁ * x ^ (5 * ε₁)) *
                      ((l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))) * S_B * 1 :=
                    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
                      (mul_le_mul (mul_le_mul_of_nonneg_left hTB hC_zd.le)
                        (mul_le_mul_of_nonneg_left hlT_x5 (by positivity))
                        (by positivity) (by positivity)) (by positivity)) hSB_σ
                      (by positivity) (by positivity)) hd_exp (by positivity) (by positivity)
                _ = C_zd * T * x ^ (6 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) *
                      (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by rw [← Real.rpow_add hx_pos]; ring_nf
          rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
          have ha_len : a - 1 / 2 ≤ 1 := by linarith
          have hnn : 0 ≤ C_zd * T * x ^ (6 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) *
              (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by positivity
          nlinarith
        calc T⁻¹ * ((q : ℝ) * T) ^ ε₁ *
              (∫ σ in (1 / 2 : ℝ)..a, y ^ (σ + ε₁) * DirichletCharacter.zeroDensitySum l σ T)
            ≤ T⁻¹ * x ^ (5 * ε₁) *
                (C_zd * T * x ^ (6 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) *
                  (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hqT_x5 (by positivity)) hint_a_le
                (intervalIntegral.integral_nonneg ha_lo fun σ _ ↦
                  mul_nonneg (by positivity) (DirichletCharacter.zeroDensitySum_nonneg l σ T))
                (by positivity)
          _ = C_zd * (x ^ (5 * ε₁) * x ^ (6 * ε₁)) * (l : ℝ) ^ (1 / 2 : ℝ) *
                (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by field_simp [hT_pos.ne']
          _ = C_zd * x ^ (11 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) *
                (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B := by rw [← Real.rpow_add hx_pos]; ring_nf
      rw [mul_add]; exact add_le_add hp1 hp2
    have hl_half_le : (l : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hl_pos_r.le hl_le_q (by norm_num)
    have htot_l : (l : ℝ) * (l.totient : ℝ)⁻¹ ≤ C_tot * x ^ (2 * ε₁) := by
      calc (l : ℝ) * (l.totient : ℝ)⁻¹
          ≤ (l : ℝ) * (C_tot * (l : ℝ) ^ (ε₁ - 1)) :=
            mul_le_mul_of_nonneg_left (htot l hl_pos) hl_pos_r.le
        _ = C_tot * (l : ℝ) ^ ε₁ := by
            rw [show (l : ℝ) * (C_tot * (l : ℝ) ^ (ε₁ - 1)) =
              C_tot * ((l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (ε₁ - 1)) by rw [Real.rpow_one]; ring,
              ← Real.rpow_add hl_pos_r]; ring_nf
        _ ≤ C_tot * x ^ (2 * ε₁) :=
            mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow hl_pos_r.le hl_le_q hε₁_pos.le).trans hq_ε₁) hC_tot.le
    have hl_sq : (l : ℝ) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (1 / 2 : ℝ) = (l : ℝ) := by
      rw [← Real.rpow_add hl_pos_r]; norm_num
    calc (l : ℝ) ^ (1 / 2 : ℝ) * (l.totient : ℝ)⁻¹ * Δ * sSup _
        ≤ (l : ℝ) ^ (1 / 2 : ℝ) * (l.totient : ℝ)⁻¹ * Δ *
            ((1 / 2 : ℝ) * (l.totient : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) +
              C_zd * x ^ (11 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = ((1 / 2 : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) * (l : ℝ) ^ (1 / 2 : ℝ) +
            C_zd * ((l : ℝ) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (1 / 2 : ℝ) * (l.totient : ℝ)⁻¹) *
              x ^ (11 * ε₁) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by field_simp [htot_pos.ne']
      _ ≤ ((1 / 2 : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) * (q : ℝ) ^ (1 / 2 : ℝ) +
            C_zd * (C_tot * x ^ (2 * ε₁)) * x ^ (11 * ε₁) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ :=
        by rw [hl_sq]; gcongr
      _ = ((1 / 2 : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) * (q : ℝ) ^ (1 / 2 : ℝ) +
            C_tot * C_zd * x ^ (13 * ε₁) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by
          rw [show C_zd * (C_tot * x ^ (2 * ε₁)) * x ^ (11 * ε₁) =
            C_tot * C_zd * (x ^ (2 * ε₁) * x ^ (11 * ε₁)) by ring, ← Real.rpow_add hx_pos]
          ring_nf
  have hcard_div : (q.divisors.attach.card : ℝ) ≤ C_div * x ^ (2 * ε₁) := by
    rw [Finset.card_attach]
    exact (hdiv q hq_pos_nat).trans (mul_le_mul_of_nonneg_left hq_ε₁ hC_div.le)
  have hsum_div : ∑ d ∈ q.divisors.attach,
        ((q / d.1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nat.totient (q / d.1) : ℝ)⁻¹ * Δ *
          sSup ((fun T : ℝ ↦ T⁻¹ * ((q : ℝ) * T) ^ ε₁ *
            ∫ σ in (1 / 2 : ℝ)..1,
              (T * (Nat.totient (q / d.1) : ℝ) * (x / (d.1 : ℝ)) ^ (θ + ε₁) +
                (x / (d.1 : ℝ)) ^ (σ + ε₁) *
                  DirichletCharacter.zeroDensitySum (q / d.1) σ T)) ''
            Set.Icc (1 : ℝ) ((x / (d.1 : ℝ)) ^ 3)) ≤
      ((C_div / 2) * x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
        (C_div * C_tot * C_zd) * x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by
    have hx_e1 : x ^ (2 * ε₁) * x ^ (1 / 2 + δ + 6 * ε₁) ≤ x ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hx_e2 : x ^ (2 * ε₁) * x ^ (13 * ε₁) ≤ x ^ ε := by
      rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc _ ≤ ∑ _d ∈ q.divisors.attach,
            ((1 / 2 : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) * (q : ℝ) ^ (1 / 2 : ℝ) +
              C_tot * C_zd * x ^ (13 * ε₁) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ :=
          Finset.sum_le_sum fun d _ ↦ hdiv_term d
      _ ≤ (C_div * x ^ (2 * ε₁)) *
            (((1 / 2 : ℝ) * x ^ (1 / 2 + δ + 6 * ε₁) * (q : ℝ) ^ (1 / 2 : ℝ) +
              C_tot * C_zd * x ^ (13 * ε₁) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_div (by positivity)
      _ = ((C_div / 2) * (x ^ (2 * ε₁) * x ^ (1 / 2 + δ + 6 * ε₁)) * (q : ℝ) ^ (1 / 2 : ℝ) +
            (C_div * C_tot * C_zd) * (x ^ (2 * ε₁) * x ^ (13 * ε₁)) *
              (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by ring
      _ ≤ ((C_div / 2) * x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            (C_div * C_tot * C_zd) * x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ := by gcongr
  have hx_first : x ^ (1 + ε₁) ≤ x ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hK_comb : (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
        ((C_div / 2) * x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
          (C_div * C_tot * C_zd) * x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ ≤
      K_sub * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
        (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
          x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B) * Δ) := by
    have hK1 : 1 ≤ K_sub := le_max_left _ _
    have hK2 : C_div / 2 ≤ K_sub := (le_max_left _ _).trans (le_max_right _ _)
    have hK3 : C_div * C_tot * C_zd ≤ K_sub := (le_max_right _ _).trans (le_max_right _ _)
    have h_a := le_mul_of_one_le_left
      (by positivity : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε)) hK1
    have h_b := mul_le_mul_of_nonneg_right hK2
      (by positivity : 0 ≤ x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) * Δ)
    have h_c := mul_le_mul_of_nonneg_right hK3
      (by positivity : 0 ≤ x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) * S_B * Δ)
    linarith
  exact ((hMS α r hx hr).trans ((mul_le_mul_of_nonneg_left
    ((add_le_add (mul_le_mul_of_nonneg_left hx_first (by positivity)) hsum_div).trans hK_comb)
    hC_MS.le).trans_eq (mul_assoc C_MS K_sub _).symm)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 C_A) (by positivity))

/-- **Conditional rational-approximation bound under the Dirichlet Density Hypothesis**:
assuming `GeneralizedQuasiRiemannHypothesis a` (`1 / 2 ≤ a ≤ 1`) and
`DirichletCharacter.DensityHypothesis`, for every `ε > 0` there exists `C > 0` such that for all
`x ≥ 1`, `α : ℝ`, `q ≥ 1`, and `r : ℤ` with `Nat.Coprime r.natAbs q`,
`‖moebiusExpSum x α‖ ≤ C * (q ^ (-1 / 2) * x ^ (1 + ε) +
  (x ^ (1 / 2 + ε) * q ^ (1 / 2) + q ^ (-1 / 2) * x ^ (a + ε) * q ^ (2 - 2 * a)) *
    (1 + x * |α - r / q|))`. -/
theorem exists_norm_moebiusExpSum_le_of_densityHypothesis {a ε : ℝ}
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 1)
    (hGQRH : GeneralizedQuasiRiemannHypothesis a)
    (hDH : DirichletCharacter.DensityHypothesis) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (α : ℝ) {q : ℕ} [NeZero q] (r : ℤ),
      1 ≤ x → Nat.Coprime r.natAbs q →
      ‖moebiusExpSum x α‖ ≤
        C * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (2 - 2 * a)) *
            (1 + x * |α - (r : ℝ) / q|)) := by
  have hB_cont : ContinuousOn (fun σ : ℝ ↦ 2 - 2 * σ) (Set.Icc (1 / 2) a) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have hB_bounds : ∀ σ ∈ Set.Icc (1 / 2) a, 0 ≤ 2 - 2 * σ ∧ 2 - 2 * σ ≤ 1 :=
    fun σ ⟨h1, _⟩ ↦ ⟨by linarith, by linarith⟩
  have hB_zd : ∀ ε' : ℝ, 0 < ε' → ∃ C' : ℝ, 0 < C' ∧
      ∀ (l : ℕ) [NeZero l] (σ T : ℝ), 1 / 2 ≤ σ → σ ≤ a → 1 ≤ T →
        DirichletCharacter.zeroDensitySum l σ T ≤ C' * ((l : ℝ) * T) ^ ((2 - 2 * σ) + ε') := by
    intro ε' hε'
    obtain ⟨C', hC', hbd⟩ := DirichletCharacter.densityHypothesis_iff.mp hDH ε' hε'
    exact ⟨C', hC', fun l _ σ T hσ1 hσa hT ↦ hbd l σ T hσ1 (hσa.trans ha_hi) hT⟩
  obtain ⟨C₀, hC₀, hgen⟩ := exists_norm_moebiusExpSum_le_of_zeroDensity_exponent
    ha_lo ha_hi hGQRH hB_cont hB_bounds hB_zd hε
  refine ⟨2 * C₀, by positivity, fun {x} α {q} _ r hx hr ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsup_le : sSup ((fun σ : ℝ ↦ x ^ σ * (q : ℝ) ^ (2 - 2 * σ)) '' Set.Icc (1 / 2) a) ≤
      x ^ (1 / 2 : ℝ) * (q : ℝ) + x ^ a * (q : ℝ) ^ (2 - 2 * a) := by
    refine csSup_le (nonempty_rpow_mul_rpow_image ha_lo x q _) ?_
    rintro _ ⟨σ, ⟨hσ1, hσa⟩, rfl⟩
    have hrew : ∀ τ : ℝ, x ^ τ * (q : ℝ) ^ (2 - 2 * τ) =
        (q : ℝ) ^ 2 * (x / (q : ℝ) ^ 2) ^ τ := fun τ ↦ by
      rw [Real.div_rpow hx_pos.le (sq_nonneg (q : ℝ)),
        show ((q : ℝ) ^ 2) ^ τ = (q : ℝ) ^ (2 * τ) by
          rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_pos.le, Nat.cast_ofNat],
        show (q : ℝ) ^ (2 - 2 * τ) = (q : ℝ) ^ 2 / (q : ℝ) ^ (2 * τ) by
          rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_two, Real.rpow_neg hq_pos.le,
            div_eq_mul_inv]]
      ring
    by_cases hqx : (q : ℝ) ^ 2 ≤ x
    · have hle : x ^ σ * (q : ℝ) ^ (2 - 2 * σ) ≤ x ^ a * (q : ℝ) ^ (2 - 2 * a) := by
        rw [hrew σ, hrew a]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr hqx) hσa)
          (by positivity)
      linarith [show 0 ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) by positivity]
    · push Not at hqx
      have hle : x ^ σ * (q : ℝ) ^ (2 - 2 * σ) ≤
          x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (2 - 2 * (1 / 2 : ℝ)) := by
        rw [hrew σ, hrew (1 / 2)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by positivity)
            ((div_le_one (by positivity)).mpr hqx.le) hσ1) (by positivity)
      rw [show (2 - 2 * (1 / 2 : ℝ)) = 1 by ring, Real.rpow_one] at hle
      linarith [show 0 ≤ x ^ a * (q : ℝ) ^ (2 - 2 * a) by positivity]
  have hcomb : x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
      (x ^ (1 / 2 : ℝ) * (q : ℝ) + x ^ a * (q : ℝ) ^ (2 - 2 * a)) =
      x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
        (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (2 - 2 * a) := by
    have hq1_eq : (q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (q : ℝ)]; rw [← Real.rpow_add hq_pos]; norm_num
    rw [show x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
        (x ^ (1 / 2 : ℝ) * (q : ℝ) + x ^ a * (q : ℝ) ^ (2 - 2 * a)) =
        (x ^ ε * x ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ)) +
          (q : ℝ) ^ (-(1 / 2 : ℝ)) * (x ^ ε * x ^ a) * (q : ℝ) ^ (2 - 2 * a) by ring,
      ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, hq1_eq]
    ring_nf
  set Δ : ℝ := 1 + x * |α - (r : ℝ) / q|
  calc ‖moebiusExpSum x α‖
      ≤ C₀ * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            x ^ ε * (q : ℝ) ^ (-(1 / 2 : ℝ)) *
              (x ^ (1 / 2 : ℝ) * (q : ℝ) + x ^ a * (q : ℝ) ^ (2 - 2 * a))) * Δ) :=
        (hgen α r hx hr).trans (by gcongr)
    _ = C₀ * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (2 * (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ)) +
            (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (2 - 2 * a)) * Δ) := by
        rw [hcomb]; ring
    _ ≤ (2 * C₀) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) +
          (x ^ (1 / 2 + ε) * (q : ℝ) ^ (1 / 2 : ℝ) +
            (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (2 - 2 * a)) * Δ) := by
        have hnn1 : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (1 + ε) := by positivity
        have hnn2 : 0 ≤
            (q : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (a + ε) * (q : ℝ) ^ (2 - 2 * a) * Δ := by positivity
        nlinarith

end Papers.arxiv_2204_04613

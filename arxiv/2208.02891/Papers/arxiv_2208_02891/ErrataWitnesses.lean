module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.GammaBatir

import Papers.arxiv_2208_02891.AnovaSpace
import Papers.arxiv_2208_02891.JacobiEstimates
import PaperLib.Analysis.OrthogonalPolynomials.JacobiFourierBessel
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies (`arXiv:2208.02891`)

This module records constructive, standard-axiom Lean 4 counterexamples on canonical
`Mathlib`, `TauCeti`, `PaperLib`, and paper carriers for every compiled error in
`arXiv:2208.02891v1`:

1. `erratum_bessel2_lt_neg_half`: Lemma 1(2) fails for `-1 < μ < -1/2`
   at `μ = -3/4`, `x = 2`.
2. `erratum_batir_lower_neg`: Lemma 1(3) fails on `(-1/2, 0)`.
3. `erratum_prop2_branch2`: Proposition 2 second branch fails when
   `min d N / 2 ≤ m < min d N` but `2 * m > max d N` (`d = N = 7, m = 6`).
4. `erratum_def1_missing_sqrt`: Definition 1 omits the square root
   around `sobolevNormSq`.
5. `erratum_threshold_typo`: Lemma 5 and Theorem 3 admit `(N + 1) / m < e`
   under the stated `(s + d/2 + 1) * (-log ξ)` threshold (`ξ = 4/9, s = 1, N = m = d = 2`).
6. `erratum_proj_trunc_ne`: Section 6 claim `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)` fails even for
   `N = m = 1, d = 2, α = -1/2` on `f(x) = exp(2π i (x_0 + x_1))`.
7. `erratum_wAlpha_unbounded`, `erratum_wAlpha_unbounded_on_Ioo`: `wAlpha (-1/2)` is unbounded on
   `(-1, 1)`, refuting `‖w_α‖_∞` in the Section 6 proof.
8. `erratum_linfty_trunc_intermediate`: Section 6 intermediate bound
   `‖f - T_m f‖_∞ ≤ 2^{-(s + d/2)(m + 1)} ‖f‖_{\mathcal{A}^s}` fails for
   `d = 2, m = 1, s = 1` on `f(x) = exp(2π i (x_0 + x_1))`.
9. `erratum_d_00_gt_one`: Section 6 claim `|d_{p_j, k_j}| ≤ 1` fails at `α = -1/2, k = 0, p = 0`
   since `d_{0,0} = √π > 1`.
-/

public section

namespace Papers.arxiv_2208_02891

open MeasureTheory Polynomial
open scoped BigOperators Nat

noncomputable section

/-! ### 1. Lemma 1(2): Bessel Upper Bound Fails on `(-1, -1/2)` -/

private lemma gamma_nat_add_quarter_pos (j : ℕ) : 0 < Real.Gamma ((j : ℝ) + 1 / 4) := by
  induction j with
  | zero =>
      simpa using Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  | succ j ih =>
      have hne : (j : ℝ) + 1 / 4 ≠ 0 := by positivity
      have heq : ((j + 1 : ℕ) : ℝ) + 1 / 4 = ((j : ℝ) + 1 / 4) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one hne]
      exact mul_pos (by positivity) ih

private lemma bessel_neg_three_quarters_pair_nonpos (m : ℕ) :
    (-1 : ℝ) ^ (3 + 2 * m) / (((3 + 2 * m)! : ℝ) * Real.Gamma ((3 + 2 * m : ℕ) + 1 / 4)) +
      (-1 : ℝ) ^ (3 + 2 * m + 1) /
        (((3 + 2 * m + 1)! : ℝ) * Real.Gamma ((3 + 2 * m + 1 : ℕ) + 1 / 4)) ≤ 0 := by
  set k : ℕ := 3 + 2 * m
  have hk_odd : (-1 : ℝ) ^ k = -1 := by
    have hk_eq : k = 2 * (m + 1) + 1 := by dsimp [k]; omega
    rw [hk_eq, pow_add, pow_mul]
    norm_num
  have hk_even : (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [pow_succ, hk_odd]
    norm_num
  have hk_pos : (0 : ℝ) < (k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 / 4) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (gamma_nat_add_quarter_pos k)
  have hgam : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 4) =
      ((k : ℝ) + 1 / 4) * Real.Gamma ((k : ℝ) + 1 / 4) := by
    have hne : (k : ℝ) + 1 / 4 ≠ 0 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 4 = ((k : ℝ) + 1 / 4) + 1 by push_cast; ring,
      Real.Gamma_add_one hne]
  have hfac : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfactor_ge : (1 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1 / 4) := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by dsimp [k]; omega)
    nlinarith
  have hden_le : (k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 / 4) ≤
      (((k + 1)! : ℕ) : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 4) := by
    rw [hfac, hgam]
    have hmul : (((k : ℝ) + 1) * (k ! : ℝ)) * (((k : ℝ) + 1 / 4) * Real.Gamma ((k : ℝ) + 1 / 4)) =
        (((k : ℝ) + 1) * ((k : ℝ) + 1 / 4)) * ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 / 4)) := by
      ring
    rw [hmul]
    exact le_mul_of_one_le_left hk_pos.le hfactor_ge
  have hinv_le : 1 / ((((k + 1)! : ℕ) : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 4)) ≤
      1 / ((k ! : ℝ) * Real.Gamma ((k : ℝ) + 1 / 4)) :=
    one_div_le_one_div_of_le hk_pos hden_le
  rw [hk_odd, hk_even, neg_div]
  linarith

private lemma sum_range_three_add_two_mul_le (f : ℕ → ℝ)
    (hf : ∀ m : ℕ, f (3 + 2 * m) + f (3 + 2 * m + 1) ≤ 0) (M : ℕ) :
    ∑ j ∈ Finset.range (3 + 2 * M), f j ≤ f 0 + f 1 + f 2 := by
  induction M with
  | zero =>
      simp only [mul_zero, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      linarith
  | succ M ih =>
      have hsplit : 3 + 2 * (M + 1) = (3 + 2 * M) + 1 + 1 := by omega
      calc
        ∑ j ∈ Finset.range (3 + 2 * (M + 1)), f j
          = ∑ j ∈ Finset.range (3 + 2 * M), f j + (f (3 + 2 * M) + f (3 + 2 * M + 1)) := by
              rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        _ ≤ f 0 + f 1 + f 2 + 0 := add_le_add ih (hf M)
        _ = f 0 + f 1 + f 2 := add_zero _

/-- Lemma 1(2) (`\label{eq:Bessel2}`, L204–208) fails on `-1 < μ < -1 / 2`: at `μ = -3/4`
and `x = 2`, `|J_{-3/4}(2)| > |2|^{-3/4} / (2^{-3/4} Γ(1/4))`. -/
theorem erratum_bessel2_lt_neg_half :
    ∃ (μ : ℝ), -1 < μ ∧ ∃ x : ℝ,
      |x| ^ μ / (2 ^ μ * Real.Gamma (μ + 1)) < |Real.besselJ μ x| := by
  refine ⟨-(3 / 4 : ℝ), by norm_num, 2, ?_⟩
  let g0 : ℝ := Real.Gamma (1 / 4 : ℝ)
  have hg0 : 0 < g0 := Real.Gamma_pos_of_pos (by norm_num)
  have hsum : HasSum
      (fun j : ℕ ↦ (-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 1 / 4)))
      (Real.besselJ (-(3 / 4 : ℝ)) 2) := by
    have h0 := Real.hasSum_besselJ (-(3 / 4 : ℝ)) 2
    refine h0.congr_fun fun j ↦ ?_
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h1, Real.one_rpow, mul_one]
    congr 2
    ring_nf
  have htend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range (3 + 2 * M),
        (-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 1 / 4)))
      Filter.atTop (nhds (Real.besselJ (-(3 / 4 : ℝ)) 2)) := by
    refine hsum.tendsto_sum_nat.comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a hab ↦ by omega⟩
  have hg1 : Real.Gamma ((1 : ℕ) + 1 / 4 : ℝ) = (1 / 4 : ℝ) * g0 := by
    have heq : ((1 : ℕ) : ℝ) + 1 / 4 = (1 / 4 : ℝ) + 1 := by norm_num
    rw [heq, Real.Gamma_add_one (by norm_num)]
  have hg2 : Real.Gamma ((2 : ℕ) + 1 / 4 : ℝ) = (5 / 16 : ℝ) * g0 := by
    have heq : ((2 : ℕ) : ℝ) + 1 / 4 = (5 / 4 : ℝ) + 1 := by norm_num
    rw [heq, Real.Gamma_add_one (by norm_num)]
    have heq1 : (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 := by norm_num
    rw [heq1, Real.Gamma_add_one (by norm_num)]
    dsimp [g0]
    ring
  have hfirst3 :
      (-1 : ℝ) ^ 0 / (((0)! : ℝ) * Real.Gamma ((0 : ℕ) + 1 / 4 : ℝ)) +
        (-1 : ℝ) ^ 1 / (((1)! : ℝ) * Real.Gamma ((1 : ℕ) + 1 / 4 : ℝ)) +
        (-1 : ℝ) ^ 2 / (((2)! : ℝ) * Real.Gamma ((2 : ℕ) + 1 / 4 : ℝ)) =
      -(7 / 5 : ℝ) * g0⁻¹ := by
    rw [hg1, hg2]
    dsimp [g0]
    norm_num [Nat.factorial]
    field_simp [hg0.ne']
    ring
  have hbd : ∀ M : ℕ,
      ∑ j ∈ Finset.range (3 + 2 * M),
        (-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 1 / 4)) ≤ -(7 / 5 : ℝ) * g0⁻¹ := by
    intro M
    have hle := sum_range_three_add_two_mul_le
      (fun j : ℕ ↦ (-1 : ℝ) ^ j / ((j ! : ℝ) * Real.Gamma ((j : ℝ) + 1 / 4)))
      bessel_neg_three_quarters_pair_nonpos M
    exact hle.trans_eq hfirst3
  have hle_bessel : Real.besselJ (-(3 / 4 : ℝ)) 2 ≤ -(7 / 5 : ℝ) * g0⁻¹ :=
    le_of_tendsto htend (Filter.Eventually.of_forall hbd)
  have hneg : Real.besselJ (-(3 / 4 : ℝ)) 2 < 0 := by
    have hinv : 0 < g0⁻¹ := inv_pos.mpr hg0
    linarith
  have hrhs : |(2 : ℝ)| ^ (-(3 / 4 : ℝ)) /
      ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * Real.Gamma (-(3 / 4 : ℝ) + 1)) = g0⁻¹ := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hnorm : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    have hgam : -(3 / 4 : ℝ) + 1 = 1 / 4 := by norm_num
    rw [hnorm, hgam]
    change (2 : ℝ) ^ (-(3 / 4 : ℝ)) / ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * g0) = g0⁻¹
    field_simp [h2pos.ne', hg0.ne']
  rw [hrhs, abs_of_neg hneg]
  have hinv : 0 < g0⁻¹ := inv_pos.mpr hg0
  linarith

/-! ### 2. Lemma 1(3): Batir Lower Bound Fails on `(-1/2, 0)` -/

/-- Lemma 1(3) (`\label{eq:Gamma}`, L209–215): the lower bound in Batir's inequality fails on
`(-1/2, 0)`. -/
theorem erratum_batir_lower_neg :
    ∃ x ∈ Set.Ioo (-(1 / 2 : ℝ)) 0,
      Real.Gamma (x + 1) <
        Real.sqrt (2 * Real.exp 1) * ((x + 1 / 2) / Real.exp 1) ^ (x + 1 / 2) :=
  Real.exists_Gamma_lt_batir

/-! ### 3. Proposition 2 Second Branch: Missing `2 * m ≤ max d N` Hypothesis -/

/-- Proposition 2 (`\label{lm:DimOrder}`, L526) second branch fails when `min d N ≤ 2 * m`
without `2 * m ≤ max d N`: witness `d = 7, N = 7, m = 6`. -/
theorem erratum_prop2_branch2 :
    ∃ (d N m : ℕ), 1 ≤ m ∧ m < min d N ∧ min d N ≤ 2 * m ∧
      (2 : ℝ) ^ (min d N) *
          (1 + (m : ℝ) / ((max d N : ℝ) - m)) ^ ((max d N : ℝ) - m) *
          ((max d N : ℝ) / m) ^ m <
        (MDim N m d : ℝ) := by
  refine ⟨7, 7, 6, by omega, by omega, by omega, ?_⟩
  have hmdim : MDim 7 6 7 = 3431 := by
    rw [MDim_def]
    decide
  rw [hmdim]
  simp only [min_self, max_self]
  rw [show ((7 : ℕ) : ℝ) - ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  norm_num

/-! ### 4. Definition 1: Missing Square Root in Weighted Sobolev Norm -/

/-- Fourier coefficient of `mFourier q` is `δ_{p, q}`. -/
private lemma torusFourierCoeff_mFourier {d : ℕ} (q p : Fin d → ℤ) :
    torusFourierCoeff (⇑(UnitAddTorus.mFourier q)) p = if p = q then 1 else 0 := by
  have h1 := UnitAddTorus.mFourierBasis_repr (UnitAddTorus.mFourierBasis q) p
  rw [UnitAddTorus.mFourierBasis.repr_apply_apply,
    orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal p q] at h1
  rw [UnitAddTorus.coe_mFourierBasis] at h1
  have h2 : UnitAddTorus.mFourierCoeff (⇑(UnitAddTorus.mFourierLp 2 q)) p =
      UnitAddTorus.mFourierCoeff (⇑(UnitAddTorus.mFourier q)) p :=
    UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier q) p
  rw [torusFourierCoeff_def, ← h2, ← h1]

private lemma torusFourierCoeff_const_two (p : Fin 1 → ℤ) :
    torusFourierCoeff (fun _ : UnitAddTorus (Fin 1) ↦ (2 : ℂ)) p = if p = 0 then 2 else 0 := by
  have hconst : (fun _ : UnitAddTorus (Fin 1) ↦ (2 : ℂ)) =
      fun x ↦ (2 : ℂ) • (UnitAddTorus.mFourier (0 : Fin 1 → ℤ)) x := by
    ext x
    simp [UnitAddTorus.mFourier_zero]
  rw [hconst, torusFourierCoeff_def, UnitAddTorus.mFourierCoeff]
  have hsmul : (fun t : UnitAddTorus (Fin 1) ↦
      UnitAddTorus.mFourier (-p) t • ((2 : ℂ) • UnitAddTorus.mFourier (0 : Fin 1 → ℤ) t)) =
      fun t : UnitAddTorus (Fin 1) ↦
        (2 : ℂ) • (UnitAddTorus.mFourier (-p) t • UnitAddTorus.mFourier (0 : Fin 1 → ℤ) t) := by
    ext t
    simp only [smul_eq_mul]
    ring
  rw [hsmul, MeasureTheory.integral_smul]
  have h0 := torusFourierCoeff_mFourier (0 : Fin 1 → ℤ) p
  rw [torusFourierCoeff_def, UnitAddTorus.mFourierCoeff] at h0
  rw [h0]
  split_ifs <;> simp

/-- Definition 1 (`\label{weighted_Sobolev}`, L1088): the paper omits `√` on the weighted Sobolev
norm; for `d = 1, s = 1, f ≡ 2`, `sobolevNormSq 1 1 f = 4 ≠ 2 = √(sobolevNormSq 1 1 f)`. -/
theorem erratum_def1_missing_sqrt :
    ∃ (d : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ),
      0 < s ∧ MemWeightedSobolev d s f ∧
        Real.sqrt (sobolevNormSq d s f) ≠ sobolevNormSq d s f := by
  refine ⟨1, 1, fun _ ↦ (2 : ℂ), by norm_num, ?_, ?_⟩
  · have hterm : (fun p : Fin 1 → ℤ ↦
        sobolevWeight 1 1 p ^ 2 * ‖torusFourierCoeff (fun _ ↦ (2 : ℂ)) p‖ ^ 2) =
        fun p : Fin 1 → ℤ ↦ if p = 0 then (4 : ℝ) else 0 := by
      ext p
      rw [torusFourierCoeff_const_two]
      by_cases hp : p = 0
      · subst hp
        simp [sobolevWeight_def]
        norm_num
      · simp [hp]
    rw [memWeightedSobolev_iff, hterm]
    exact summable_of_ne_finset_zero (s := {0}) fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hp
  · have hterm : (fun p : Fin 1 → ℤ ↦
        sobolevWeight 1 1 p ^ 2 * ‖torusFourierCoeff (fun _ ↦ (2 : ℂ)) p‖ ^ 2) =
        fun p : Fin 1 → ℤ ↦ if p = 0 then (4 : ℝ) else 0 := by
      ext p
      rw [torusFourierCoeff_const_two]
      by_cases hp : p = 0
      · subst hp
        simp [sobolevWeight_def]
        norm_num
      · simp [hp]
    have hsq : sobolevNormSq 1 1 (fun _ : UnitAddTorus (Fin 1) ↦ (2 : ℂ)) = 4 := by
      rw [sobolevNormSq_def, hterm, tsum_ite_eq]
    rw [hsq]
    have hsqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num

/-! ### 5. Lemma 5 and Theorem 3: Threshold Typo Admitting `(N + 1) / m < e` -/

/-- Lemma 5 (`\label{lm:boundC}`, L1099–1101) and Theorem 3 (L1293–1295): the published
threshold `((N + 1) / m) / log ((N + 1) / m) ≥ (-log ξ) * (1 + s + d / 2)` does not force
`(N + 1) / m ≥ e`; witness `ξ = 4/9, s = 1, N = 2, m = 2, d = 2`. -/
theorem erratum_threshold_typo :
    ∃ (ξ s : ℝ) (N m d : ℕ), 0 < ξ ∧ ξ < 1 / 2 ∧ 0 < s ∧ 1 ≤ m ∧ 1 ≤ d ∧
      ((N + 1 : ℝ) / m) / Real.log ((N + 1 : ℝ) / m) ≥
        -Real.log ξ * (1 + s + (d : ℝ) / 2) ∧
      (N + 1 : ℝ) / m < Real.exp 1 := by
  refine ⟨4 / 9, 1, 2, 2, 2, by norm_num, by norm_num, by norm_num, by omega, by omega, ?_, ?_⟩
  · have hratio : ((2 : ℕ) + 1 : ℝ) / (2 : ℕ) = 3 / 2 := by norm_num
    have hdim : (1 : ℝ) + 1 + ((2 : ℕ) : ℝ) / 2 = 3 := by norm_num
    rw [hratio, hdim]
    have hlog_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      linarith
    have hlog_neg : -Real.log (4 / 9 : ℝ) = 2 * Real.log (3 / 2 : ℝ) := by
      have hinv : (4 / 9 : ℝ) = ((3 / 2 : ℝ) ^ 2)⁻¹ := by norm_num
      rw [hinv, Real.log_inv, Real.log_pow]
      ring
    rw [hlog_neg]
    have hsq : Real.log (3 / 2 : ℝ) ^ 2 ≤ 1 / 4 := by
      nlinarith
    rw [ge_iff_le, le_div_iff₀ hlog_pos]
    nlinarith
  · have he : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    have hratio : ((2 : ℕ) + 1 : ℝ) / (2 : ℕ) = 3 / 2 := by norm_num
    rw [hratio]
    linarith

/-! ### 6. Section 6 Intermediate Proof Errors -/

private lemma torusAnovaTruncFun_mFourier_top_eq_zero :
    ∀ x : UnitAddTorus (Fin 2),
      torusAnovaTruncFun 2 1 (⇑(UnitAddTorus.mFourier (fun _ : Fin 2 ↦ (1 : ℤ)))) x = 0 := by
  intro x
  rw [torusAnovaTruncFun_def]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  rw [Finset.mem_filter] at hu
  rw [torusAnovaTermFun_def]
  have hzero : (fun p : {p : Fin 2 → ℤ // Function.coeffSupp p = u} ↦
      torusFourierCoeff (⇑(UnitAddTorus.mFourier (fun _ : Fin 2 ↦ (1 : ℤ)))) p.1 *
        UnitAddTorus.mFourier p.1 x) = fun _ ↦ 0 := by
    ext p
    have hp : p.1 ≠ (fun _ : Fin 2 ↦ (1 : ℤ)) := by
      intro heq
      have hcs : Function.coeffSupp (fun _ : Fin 2 ↦ (1 : ℤ)) = Finset.univ := by
        ext i
        simp [Function.mem_coeffSupp_iff]
      have hcard : u.card = 2 := by
        rw [← p.2, heq, hcs, Finset.card_univ, Fintype.card_fin]
      omega
    simp [torusFourierCoeff_mFourier, hp]
  rw [hzero, tsum_zero]

private lemma besselJ_zero_two_pi_pair_nonneg (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ (8 + 2 * m) * Real.pi ^ (2 * (8 + 2 * m)) / (((8 + 2 * m)! : ℝ) ^ 2) +
      (-1 : ℝ) ^ (8 + 2 * m + 1) * Real.pi ^ (2 * (8 + 2 * m + 1)) /
        (((8 + 2 * m + 1)! : ℝ) ^ 2) := by
  set k : ℕ := 8 + 2 * m
  have hk_even : (-1 : ℝ) ^ k = 1 := by
    have hk_eq : k = 2 * (m + 4) := by dsimp [k]; omega
    rw [hk_eq, pow_mul]
    norm_num
  have hk_odd : (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [pow_succ, hk_even]
    norm_num
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
  have hpi2_le : Real.pi ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    have hk8 : (4 : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (show 4 ≤ k + 1 by dsimp [k]; omega)
    nlinarith
  have hfac : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow : Real.pi ^ (2 * (k + 1)) = Real.pi ^ 2 * Real.pi ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
  have hterm_le :
      Real.pi ^ (2 * (k + 1)) / (((k + 1)! : ℝ) ^ 2) ≤
        Real.pi ^ (2 * k) / ((k ! : ℝ) ^ 2) := by
    rw [hpow, hfac, mul_pow]
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) 2
    have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ (mul_pos hk1_pos hfac_pos) hfac_pos]
    have h1 : Real.pi ^ 2 * Real.pi ^ (2 * k) * (k ! : ℝ) ^ 2 ≤
        ((k : ℝ) + 1) ^ 2 * Real.pi ^ (2 * k) * (k ! : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpi2_le (pow_nonneg hpi_nn _)) hfac_pos.le
    linarith
  rw [hk_even, hk_odd, one_mul, neg_one_mul, neg_div]
  linarith

private lemma sum_range_eight_add_two_mul_ge (f : ℕ → ℝ)
    (hf : ∀ m : ℕ, 0 ≤ f (8 + 2 * m) + f (8 + 2 * m + 1)) (M : ℕ) :
    ∑ j ∈ Finset.range 8, f j ≤ ∑ j ∈ Finset.range (8 + 2 * M), f j := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hsplit : 8 + 2 * (M + 1) = (8 + 2 * M) + 1 + 1 := by omega
      calc
        ∑ j ∈ Finset.range 8, f j
          ≤ ∑ j ∈ Finset.range (8 + 2 * M), f j := ih
        _ ≤ ∑ j ∈ Finset.range (8 + 2 * M), f j + (f (8 + 2 * M) + f (8 + 2 * M + 1)) :=
              le_add_of_nonneg_right (hf M)
        _ = ∑ j ∈ Finset.range (8 + 2 * (M + 1)), f j := by
              rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
              simp only [add_assoc]

private lemma besselJ_zero_two_pi_pos : 0 < Real.besselJ 0 (2 * Real.pi) := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Real.pi ^ (2 * j) / ((j ! : ℝ) ^ 2)
  have hsum : HasSum f (Real.besselJ 0 (2 * Real.pi)) := by
    have h0 : HasSum
        (fun j : ℕ ↦ (-1 : ℝ) ^ j * (2 * Real.pi / 2) ^ (2 * j + 0) / (j ! * (j + 0)!))
        (Real.besselJ 0 (2 * Real.pi)) := by
      simpa using Real.hasSum_besselJ_natCast 0 (2 * Real.pi)
    refine h0.congr_fun fun j ↦ ?_
    dsimp [f]
    have h1 : (2 * Real.pi) / 2 = Real.pi := by ring
    rw [h1]
    ring
  have htend : Filter.Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (8 + 2 * M), f j)
      Filter.atTop (nhds (Real.besselJ 0 (2 * Real.pi))) := by
    refine hsum.tendsto_sum_nat.comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a hab ↦ by omega⟩
  have hge : ∑ j ∈ Finset.range 8, f j ≤ Real.besselJ 0 (2 * Real.pi) := by
    refine ge_of_tendsto htend (Filter.Eventually.of_forall ?_)
    exact sum_range_eight_add_two_mul_ge f besselJ_zero_two_pi_pair_nonneg
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
  have hS8 : ∑ j ∈ Finset.range 8, f j =
      1 - Real.pi ^ 2 / 1 + Real.pi ^ 4 / 4 - Real.pi ^ 6 / 36 + Real.pi ^ 8 / 576 -
        Real.pi ^ 10 / 14400 + Real.pi ^ 12 / 518400 - Real.pi ^ 14 / 25401600 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [f]
    norm_num [Nat.factorial]
    ring
  have hp2 : Real.pi ^ 2 ≤ (3.1416 : ℝ) ^ 2 := by nlinarith
  have hp4 : (3.1415 : ℝ) ^ 4 ≤ Real.pi ^ 4 := by gcongr
  have hp6 : Real.pi ^ 6 ≤ (3.1416 : ℝ) ^ 6 := by gcongr
  have hp8 : (3.1415 : ℝ) ^ 8 ≤ Real.pi ^ 8 := by gcongr
  have hp10 : Real.pi ^ 10 ≤ (3.1416 : ℝ) ^ 10 := by gcongr
  have hp12 : (3.1415 : ℝ) ^ 12 ≤ Real.pi ^ 12 := by gcongr
  have hp14 : Real.pi ^ 14 ≤ (3.1416 : ℝ) ^ 14 := by gcongr
  have hnum : (0 : ℝ) <
      1 - (3.1416 : ℝ) ^ 2 / 1 + (3.1415 : ℝ) ^ 4 / 4 - (3.1416 : ℝ) ^ 6 / 36 +
        (3.1415 : ℝ) ^ 8 / 576 - (3.1416 : ℝ) ^ 10 / 14400 + (3.1415 : ℝ) ^ 12 / 518400 -
        (3.1416 : ℝ) ^ 14 / 25401600 := by
    norm_num
  rw [hS8] at hge
  linarith

private lemma jacobiMeasure_integral_complex_eq_intervalIntegral {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α)
    (g : ℝ → ℂ) (hg_cont : Continuous g) (C : ℝ) (hg_bd : ∀ t : ℝ, ‖g t‖ ≤ C) :
    ∫ t : ℝ, g t ∂(Polynomial.jacobiMeasure α α) =
      ∫ t in (-1 : ℝ)..1, g t * ((Polynomial.jacobiWeight α α t : ℝ) : ℂ) := by
  have hα1 : -1 < α := by linarith
  let _ : IsFiniteMeasure (Polynomial.jacobiMeasure α α) :=
    Polynomial.isFiniteMeasure_jacobiMeasure hα1 hα1
  have hint_g : Integrable g (Polynomial.jacobiMeasure α α) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable C (Filter.Eventually.of_forall hg_bd)
  have hint_w : IntervalIntegrable (Polynomial.jacobiWeight α α) volume (-1) 1 := by
    have hw_fun : Polynomial.jacobiWeight α α =
        fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ α * 1 := by
      ext t; rw [Polynomial.jacobiWeight_def, mul_one]
    rw [hw_fun]
    exact Polynomial.intervalIntegrable_jacobiWeight_mul hα1 hα1
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1) 1))
  have hint_re : IntervalIntegrable (fun t : ℝ ↦ Polynomial.jacobiWeight α α t * (g t).re)
      volume (-1) 1 := by
    simpa [Function.comp_def, mul_comm] using
      hint_w.continuousOn_mul (Complex.continuous_re.comp hg_cont).continuousOn
  have hint_im : IntervalIntegrable (fun t : ℝ ↦ Polynomial.jacobiWeight α α t * (g t).im)
      volume (-1) 1 := by
    simpa [Function.comp_def, mul_comm] using
      hint_w.continuousOn_mul (Complex.continuous_im.comp hg_cont).continuousOn
  have hsplit : (∫ t in (-1 : ℝ)..1, g t * ((Polynomial.jacobiWeight α α t : ℝ) : ℂ)) =
      ((∫ t in (-1 : ℝ)..1, Polynomial.jacobiWeight α α t * (g t).re : ℝ) : ℂ) +
        Complex.I * ((∫ t in (-1 : ℝ)..1, Polynomial.jacobiWeight α α t * (g t).im : ℝ) : ℂ) := by
    have hfun : (fun t : ℝ ↦ g t * ((Polynomial.jacobiWeight α α t : ℝ) : ℂ)) =
        fun t : ℝ ↦
          ((Polynomial.jacobiWeight α α t * (g t).re : ℝ) : ℂ) +
            Complex.I * ((Polynomial.jacobiWeight α α t * (g t).im : ℝ) : ℂ) := by
      ext t
      apply Complex.ext <;> simp <;> ring
    have hint_re_c : IntervalIntegrable
        (fun t : ℝ ↦ ((Polynomial.jacobiWeight α α t * (g t).re : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨hint_re.1.ofReal, hint_re.2.ofReal⟩
    have hint_im_0 : IntervalIntegrable
        (fun t : ℝ ↦ ((Polynomial.jacobiWeight α α t * (g t).im : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨hint_im.1.ofReal, hint_im.2.ofReal⟩
    have hint_im_c : IntervalIntegrable
        (fun t : ℝ ↦ Complex.I * ((Polynomial.jacobiWeight α α t * (g t).im : ℝ) : ℂ))
          volume (-1) 1 :=
      hint_im_0.const_mul Complex.I
    rw [hfun, intervalIntegral.integral_add hint_re_c hint_im_c,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  rw [hsplit]
  have hre : (∫ t : ℝ, g t ∂(Polynomial.jacobiMeasure α α)).re =
      ∫ t in (-1 : ℝ)..1, Polynomial.jacobiWeight α α t * (g t).re := by
    have hc := (Complex.reCLM.integral_comp_comm hint_g).symm
    simp only [Complex.reCLM_apply] at hc
    rw [hc, Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  have him : (∫ t : ℝ, g t ∂(Polynomial.jacobiMeasure α α)).im =
      ∫ t in (-1 : ℝ)..1, Polynomial.jacobiWeight α α t * (g t).im := by
    have hc := (Complex.imCLM.integral_comp_comm hint_g).symm
    simp only [Complex.imCLM_apply] at hc
    rw [hc, Polynomial.integral_jacobiMeasure_eq_intervalIntegral]
  apply Complex.ext
  · rw [hre]
    simp
  · rw [him]
    simp

/-- Section 6 intermediate claim `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)` (L1127, L1319) fails:
for `N = m = 1, d = 2, α = -1/2` and `f(x) = exp(2π i (x_0 + x_1))`, `T_1 f = 0` so
`\Pi_{1,1}(T_1 f) = 0`, while `\Pi_{1,1}(f)(0) = π (h_0^{(-1/2)})^{-1} J_0(2π)^2 ≠ 0`. -/
theorem erratum_proj_trunc_ne :
    ∃ (f : UnitAddTorus (Fin 2) → ℂ), Continuous f ∧
      jacobiProj 1 1 (-(1 / 2 : ℝ))
          (fun x ↦ torusAnovaTruncFun 2 1 f (torusEmbed 2 x)) 0 ≠
        jacobiProj 1 1 (-(1 / 2 : ℝ)) (fun x ↦ f (torusEmbed 2 x)) 0 := by
  let f : UnitAddTorus (Fin 2) → ℂ := ⇑(UnitAddTorus.mFourier (fun _ : Fin 2 ↦ (1 : ℤ)))
  refine ⟨f, (UnitAddTorus.mFourier _).continuous, ?_⟩
  have hlhs : jacobiProj 1 1 (-(1 / 2 : ℝ))
      (fun x ↦ torusAnovaTruncFun 2 1 f (torusEmbed 2 x)) 0 = 0 := by
    rw [jacobiProj_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [jacobiCoeff_def]
    have hzero : (fun x : Fin 2 → ℝ ↦
        torusAnovaTruncFun 2 1 f (torusEmbed 2 x) *
          ((anovaProdPoly 2 (-(1 / 2 : ℝ)) k x : ℝ) : ℂ)) = fun _ ↦ 0 := by
      ext x
      rw [torusAnovaTruncFun_mFourier_top_eq_zero, zero_mul]
    rw [hzero, integral_zero, zero_mul]
  rw [hlhs]
  have hsingle : jacobiProj 1 1 (-(1 / 2 : ℝ)) (fun x ↦ f (torusEmbed 2 x)) 0 =
      jacobiCoeff (-(1 / 2 : ℝ)) (fun x ↦ f (torusEmbed 2 x)) 0 *
        ((anovaProdPoly 2 (-(1 / 2 : ℝ)) 0 0 : ℝ) : ℂ) := by
    rw [jacobiProj_def]
    refine Finset.sum_eq_single (0 : Fin 2 → ℕ) ?_ ?_
    · intro k hk hkne
      rw [mem_KNmdFinset_iff] at hk
      have hex : ∃ i : Fin 2, k i ≠ 0 := by
        by_contra h
        push Not at h
        exact hkne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      have hsum1 : k i₀ ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hk.2
      have hk1 : k i₀ = 1 := by omega
      have hp1 : (pTilde (-(1 / 2 : ℝ)) (k i₀)).eval 0 = 0 := by
        rw [hk1, pTilde_eval, Polynomial.jacobiPoly_one]
        simp
      have hpoly0 : anovaProdPoly 2 (-(1 / 2 : ℝ)) k 0 = 0 := by
        rw [anovaProdPoly_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa using hp1)
      rw [hpoly0]
      simp
    · intro h0
      exfalso
      apply h0
      rw [mem_KNmdFinset_iff]
      simp
  rw [hsingle]
  have hcoeff : jacobiCoeff (-(1 / 2 : ℝ)) (fun x ↦ f (torusEmbed 2 x)) 0 =
      ((Real.sqrt Real.pi * Real.besselJ 0 (2 * Real.pi) : ℝ) : ℂ) ^ 2 := by
    rw [jacobiCoeff_def, prodJacobiMeasure_def]
    have hprod_fun : (fun x : Fin 2 → ℝ ↦
        f (torusEmbed 2 x) * ((anovaProdPoly 2 (-(1 / 2 : ℝ)) 0 x : ℝ) : ℂ)) =
        fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2,
          Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (x i : ℂ)) *
            (((pTilde (-(1 / 2 : ℝ)) 0).eval (x i) : ℝ) : ℂ) := by
      ext x
      have hf_eq : f (torusEmbed 2 x) =
          ∏ i : Fin 2, Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (x i : ℂ)) := by
        dsimp [f]
        rw [UnitAddTorus.mFourier]
        simp only [ContinuousMap.coe_mk, torusEmbed_apply, fourier_coe_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast
        ring_nf
      rw [hf_eq, anovaProdPoly_def, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      simp only [Pi.zero_apply]
    let _ : ∀ _ : Fin 2, IsFiniteMeasure
        (Polynomial.jacobiMeasure (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ))) :=
      fun _ ↦ Polynomial.isFiniteMeasure_jacobiMeasure (by norm_num) (by norm_num)
    rw [hprod_fun, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin 2) (t : ℝ) ↦
        Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) *
          (((pTilde (-(1 / 2 : ℝ)) 0).eval t : ℝ) : ℂ))]
    have h1d : (∫ t : ℝ,
        Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) *
          (((pTilde (-(1 / 2 : ℝ)) 0).eval t : ℝ) : ℂ)
          ∂(Polynomial.jacobiMeasure (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)))) =
        (Real.sqrt Real.pi * Real.besselJ 0 (2 * Real.pi) : ℂ) := by
      let g : ℝ → ℂ := fun t ↦
        Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) *
          (((pTilde (-(1 / 2 : ℝ)) 0).eval t : ℝ) : ℂ)
      have hg_cont : Continuous g := by
        dsimp [g]
        fun_prop
      have hg_bd : ∀ t : ℝ, ‖g t‖ ≤ |(Real.sqrt (hAlpha (-(1 / 2 : ℝ)) 0))⁻¹| := by
        intro t
        dsimp [g]
        have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ) =
            ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hpe : (pTilde (-(1 / 2 : ℝ)) 0).eval t =
            (Real.sqrt (hAlpha (-(1 / 2 : ℝ)) 0))⁻¹ := by
          simp [pTilde_eval, Polynomial.jacobiPoly_zero]
        rw [hpe, Complex.norm_real]
        exact le_rfl
      have hint := jacobiMeasure_integral_complex_eq_intervalIntegral (α := -(1 / 2 : ℝ))
        le_rfl g hg_cont |(Real.sqrt (hAlpha (-(1 / 2 : ℝ)) 0))⁻¹| hg_bd
      change ∫ t : ℝ, g t ∂(Polynomial.jacobiMeasure (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ))) = _
      rw [hint]
      have hmatch : (∫ t in (-1 : ℝ)..1,
          g t * ((Polynomial.jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) t : ℝ) : ℂ)) =
          ∫ t in (-1 : ℝ)..1,
            Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (t : ℂ)) *
              (((Polynomial.orthonormalJacobiPoly (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 0).eval t : ℝ) :
                ℂ) *
              ((Polynomial.jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) t : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [g]
        rw [pTilde_def]
      rw [hmatch]
      exact Polynomial.integral_exp_mul_orthonormalJacobiPoly_neg_half_zero (2 * Real.pi)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1d]
    push_cast
    rfl
  have hpoly0 : anovaProdPoly 2 (-(1 / 2 : ℝ)) 0 0 =
      (Real.sqrt (hAlpha (-(1 / 2 : ℝ)) 0))⁻¹ ^ 2 :=
    anovaProdPoly_zero (by norm_num) 0
  rw [hcoeff, hpoly0]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbes : 0 < Real.besselJ 0 (2 * Real.pi) := besselJ_zero_two_pi_pos
  have hh0 : 0 < hAlpha (-(1 / 2 : ℝ)) 0 := hAlpha_pos (by norm_num) 0
  have hsqrt_h0 : 0 < Real.sqrt (hAlpha (-(1 / 2 : ℝ)) 0) := Real.sqrt_pos.mpr hh0
  have hf1 : ((Real.sqrt Real.pi * Real.besselJ 0 (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Real.sqrt_pos.mpr hpi) hbes).ne'
  have hf2 : (((Real.sqrt (hAlpha (-(1 / 2 : ℝ)) 0))⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (inv_pos.mpr hsqrt_h0) 2).ne'
  exact Ne.symm (mul_ne_zero (pow_ne_zero 2 hf1) hf2)

/-! ### 7. Section 6 `L^∞` Norm of `w_{-1/2}` -/

/-- `wAlpha (-1/2)` is unbounded on `(-1, 1)`, refuting the `‖w_α‖_∞` estimate at L1230. -/
theorem erratum_wAlpha_unbounded_on_Ioo :
    ∀ M : ℝ, ∃ x ∈ Set.Ioo (-1 : ℝ) 1, M < wAlpha (-(1 / 2 : ℝ)) x := by
  intro M
  let K : ℝ := max M 1
  have hK1 : 1 ≤ K := le_max_right M 1
  have hKM : M ≤ K := le_max_left M 1
  let δ : ℝ := 1 / (2 * (K + 1) ^ 2)
  have hK_pos : 0 < K + 1 := by linarith
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]
    have hden : (1 : ℝ) < 2 * (K + 1) ^ 2 := by nlinarith
    exact (div_lt_one (by positivity)).mpr hden
  let x : ℝ := 1 - δ
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> dsimp [x] <;> linarith
  refine ⟨x, hx_mem, ?_⟩
  have h1x_pos : 0 < 1 - x ^ 2 := by
    nlinarith [hx_mem.1, hx_mem.2]
  have h1x_lt : 1 - x ^ 2 < 1 / (K + 1) ^ 2 := by
    have hfactor : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    have h1mx : 1 - x = δ := by dsimp [x]; ring
    have h1px : 1 + x < 2 := by dsimp [x]; linarith
    rw [hfactor, h1mx]
    calc
      δ * (1 + x) < δ * 2 := mul_lt_mul_of_pos_left h1px hδ_pos
      _ = 1 / (K + 1) ^ 2 := by
        dsimp [δ]
        field_simp [hK_pos.ne']
  have hsqrt_lt : Real.sqrt (1 - x ^ 2) < 1 / (K + 1) := by
    have hsq : 1 / (K + 1) ^ 2 = (1 / (K + 1)) ^ 2 := by rw [div_pow, one_pow]
    rw [hsq] at h1x_lt
    exact (Real.sqrt_lt' (by positivity)).mpr h1x_lt
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x_pos
  have hw_eq : wAlpha (-(1 / 2 : ℝ)) x = (Real.sqrt (1 - x ^ 2))⁻¹ := by
    rw [wAlpha_def, Real.rpow_neg h1x_pos.le, Real.sqrt_eq_rpow]
  rw [hw_eq]
  have hlt : K + 1 < (Real.sqrt (1 - x ^ 2))⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hsqrt_pos]
    simpa [one_div] using hsqrt_lt
  linarith

/-- `wAlpha (-1/2)` is not bounded above on `ℝ`. -/
theorem erratum_wAlpha_unbounded : ¬ BddAbove (Set.range (wAlpha (-(1 / 2 : ℝ)))) := by
  rintro ⟨M, hM⟩
  obtain ⟨x, _, hx⟩ := erratum_wAlpha_unbounded_on_Ioo M
  have hle := hM ⟨x, rfl⟩
  linarith

/-! ### 8. Section 6 Intermediate `L^∞` ANOVA Truncation Bound -/

/-- Section 6 intermediate bound `‖f - T_m f‖_∞ ≤ 2^{-(s + d/2)(m + 1)} ‖f‖_{\mathcal{A}^s}`
(L1387) fails for `d = 2, m = 1, s = 1` on `f(x) = exp(2π i (x_0 + x_1))`. -/
theorem erratum_linfty_trunc_intermediate :
    ∃ (d m : ℕ) (s : ℝ) (f : UnitAddTorus (Fin d) → ℂ),
      1 ≤ m ∧ m ≤ d ∧ 0 < s ∧ MemWeightedWiener d s f ∧
      2 ^ (-(s + (d : ℝ) / 2) * ((m : ℝ) + 1)) * wienerWeightNorm d s f <
        ‖f (torusEmbed d 0) - torusAnovaTruncFun d m f (torusEmbed d 0)‖ := by
  let q : Fin 2 → ℤ := fun _ ↦ 1
  let f : UnitAddTorus (Fin 2) → ℂ := ⇑(UnitAddTorus.mFourier q)
  refine ⟨2, 1, 1, f, by omega, by omega, by norm_num, ?_, ?_⟩
  · have hterm : (fun p : Fin 2 → ℤ ↦ sobolevWeight 2 1 p * ‖torusFourierCoeff f p‖) =
        fun p : Fin 2 → ℤ ↦ if p = q then (4 : ℝ) else 0 := by
      ext p
      dsimp [f]
      rw [torusFourierCoeff_mFourier]
      by_cases hp : p = q
      · subst hp
        simp [sobolevWeight_def]
        norm_num [q]
      · simp [hp]
    rw [memWeightedWiener_iff, hterm]
    exact summable_of_ne_finset_zero (s := {q}) fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hp
  · have hterm : (fun p : Fin 2 → ℤ ↦ sobolevWeight 2 1 p * ‖torusFourierCoeff f p‖) =
        fun p : Fin 2 → ℤ ↦ if p = q then (4 : ℝ) else 0 := by
      ext p
      dsimp [f]
      rw [torusFourierCoeff_mFourier]
      by_cases hp : p = q
      · subst hp
        simp [sobolevWeight_def]
        norm_num [q]
      · simp [hp]
    have hnorm : wienerWeightNorm 2 1 f = 4 := by
      rw [wienerWeightNorm_def, hterm, tsum_ite_eq]
    have htrunc : torusAnovaTruncFun 2 1 f (torusEmbed 2 0) = 0 :=
      torusAnovaTruncFun_mFourier_top_eq_zero (torusEmbed 2 0)
    have hf0 : f (torusEmbed 2 0) = 1 := by
      dsimp [f]
      rw [UnitAddTorus.mFourier]
      simp [torusEmbed_apply]
    rw [hnorm, htrunc, hf0, sub_zero, norm_one]
    have hexp : -((1 : ℝ) + ((2 : ℕ) : ℝ) / 2) * (((1 : ℕ) : ℝ) + 1) = -4 := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num)]
    norm_num

/-! ### 9. Section 6 Claim `|d_{p_j, k_j}| ≤ 1` -/

/-- Section 6 claim `|d_{p_j, k_j}| ≤ 1` for all `k_j ∈ ℕ, p_j ∈ ℤ` (L1179) fails for
`α = -1/2, k = 0, p = 0`, where `d_{0,0} = √π > 1`. -/
theorem erratum_d_00_gt_one :
    ∃ (α : ℝ) (k : ℕ) (p : ℤ), -(1 / 2 : ℝ) ≤ α ∧
      1 < ‖∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * ((2 * Real.pi * (p : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde α k).eval y : ℝ) : ℂ) * ((wAlpha α y : ℝ) : ℂ)‖ := by
  refine ⟨-(1 / 2 : ℝ), 0, 0, le_rfl, ?_⟩
  have heq : (∫ y in (-1 : ℝ)..1,
        Complex.exp
            (Complex.I * ((2 * Real.pi * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * (y : ℂ)) *
          (((pTilde (-(1 / 2 : ℝ)) 0).eval y : ℝ) : ℂ) *
          ((wAlpha (-(1 / 2 : ℝ)) y : ℝ) : ℂ)) =
      (Real.sqrt Real.pi : ℂ) := by
    have h := integral_exp_mul_pTilde_neg_half_zero 0
    rw [Real.besselJ_zero_zero, Complex.ofReal_one, mul_one] at h
    simpa only [Int.cast_zero, mul_zero] using h
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  simpa using Real.sqrt_lt_sqrt zero_le_one hpi

end

end Papers.arxiv_2208_02891

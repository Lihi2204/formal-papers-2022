module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.Normalization
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.PrintedSliceBounds
public import Papers.arxiv_2208_06934.SchwarzianIntegrability
public import Papers.arxiv_2208_06934.SchwarzianNorm

import all Papers.arxiv_2208_06934.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.SchwarzianBounds

/-!
# Literal Printed Lemma 3.3 Bounds and Euclidean-Ball Corollaries

This module establishes the literal printed Lemma 3.3 growth and gradient bounds with exponent
`2γ = √(1 + b + a^2) - 1` (`main.tex` line 547) for all `2 ≤ n` (combining the `n = 2` result
from `PrintedSliceBounds.lean` with the `3 ≤ n` slice analysis via sharp row-square bounds),
together with Möbius left-invariance of Oda's Schwarzian coefficients (`main.tex` line 111) and
the Euclidean-ball formulations of Lemma 3.5 and Theorem 3.6 (`main.tex` lines 594 and 644) from
*Families of Homomorphic Mappings in the Polydisk* (Martin Chuaqui and Rodrigo Hernández,
`arXiv:2208.06934`), under standard Lean axioms.

## Main declarations

* `sum_one_sub_norm_sq_mul_norm_P_sq_le`: sharp row-square Schwarzian bound
  `∑ i, (1 - ‖w i‖^2)^2 * ‖S.P k i k w‖^2 ≤ 2 α^2`.
* `lemma33_pde_solution_bounds_printed`, `lemma33_normalizedPDESol_bounds_printed`: growth and
  gradient bounds with the literal printed exponent `lemma33GammaPrinted n α` for `2 ≤ n`.
* `schwarzianCoeff_moebiusTransform_comp`: Möbius left-invariance `S^k_{ij}(M ∘ f) = S^k_{ij} f`.
* `lemma35_normalizedPolydiskFamily_holomorphic_euclidBall`: Euclidean-ball holomorphy and local
  biholomorphicity on `{z | euclidNorm z < holomorphicRadius n α}` for `g ∈ 𝓕_{α,0}`.
* `theorem36_normalizedPolydiskFamily_covers_euclidBall`: Euclidean-ball covering on
  `polydiskR n (holomorphicRadius n α)` for `g ∈ 𝓕_{α,0}`.

## Source correspondence

* Section 2 (line 111): `schwarzianCoeff_moebiusTransform_comp`.
* Section 3, Lemma 3.3 (, , line 547):
  `lemma33_pde_solution_bounds_printed`, `lemma33_normalizedPDESol_bounds_printed`
  (building on `lemma33GammaPrinted` and `lemma33_pde_solution_bounds_printed_two` from
  `PrintedSliceBounds.lean`).
* Section 3, Lemma 3.5 (line 594) and Theorem 3.6 (line 644):
  `lemma35_normalizedPolydiskFamily_holomorphic_euclidBall`,
  `theorem36_normalizedPolydiskFamily_covers_euclidBall`.

## Formalization Notes

* Lemma 3.3, Lemma 3.5, and Theorem 3.6 require `2 ≤ n` (see `README.md#formalization-notes`).
  Although line 547 omits the `+ a` term present in Lemma 3.2 and line 586, sharper slice bounds
  on `pdeSliceMat` and `pdeSliceVec` show that the literal printed exponent `lemma33GammaPrinted`
  also holds for all `2 ≤ n` and `0 ≤ α`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2208_06934

/-! ### 1. Polydisk Norm Helpers -/

private lemma one_sub_pi_norm_sq_pos_p {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    0 < 1 - ‖z‖ ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (by simpa [polydisk_def, mem_ball_zero_iff] using hz)
    two_ne_zero)

private lemma one_sub_pi_norm_sq_le_coord_p {n : ℕ} {z : Fin n → ℂ} (i : Fin n) :
    1 - ‖z‖ ^ 2 ≤ 1 - ‖z i‖ ^ 2 := by
  have hle : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  nlinarith [norm_nonneg (z i)]

/-! ### 2. Sharp Row-Square Schwarzian Bound and Case `3 ≤ n` -/

/-- Sharp row-square bound for canonical `polydiskPDEBounded` systems: for every `w ∈ polydisk n`
and `k : Fin n`, `∑ i, (1 - ‖w i‖^2)^2 * ‖S.P k i k w‖^2 ≤ 2 α^2`. -/
theorem sum_one_sub_norm_sq_mul_norm_P_sq_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {w : Fin n → ℂ} (hw : w ∈ polydisk n) (k : Fin n) :
    ∑ i : Fin n, (1 - ‖w i‖ ^ 2) ^ 2 * ‖S.P k i k w‖ ^ 2 ≤ 2 * α ^ 2 := by
  have hS' := hS; rw [polydiskPDEBounded_def] at hS'
  have hcan := hS'.1.1
  obtain ⟨hα, hbound⟩ := (hasPDEBound_iff S α).mp hS'.2
  let d : Fin n → ℝ := fun i ↦ 1 - ‖w i‖ ^ 2
  have hd_pos : ∀ i, 0 < d i := fun i ↦
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_polydisk_iff.mp hw i) two_ne_zero)
  let Rsq : ℝ := ∑ i ∈ Finset.univ.erase k, d i ^ 2 * ‖S.P k i k w‖ ^ 2
  have hRsq_nn : 0 ≤ Rsq := Finset.sum_nonneg fun _ _ ↦ by positivity
  let R : ℝ := Real.sqrt Rsq
  have hsplit_sum : ∑ i : Fin n, d i ^ 2 * ‖S.P k i k w‖ ^ 2 =
      d k ^ 2 * ‖S.P k k k w‖ ^ 2 + Rsq := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  rw [hsplit_sum]
  by_cases hR0 : R = 0
  · have hRsq0 : Rsq = 0 := by
      rw [show Rsq = R ^ 2 from (Real.sq_sqrt hRsq_nn).symm, hR0, sq, zero_mul]
    rw [hRsq0, add_zero]
    have hdiag := hS.one_sub_norm_sq_mul_norm_P_le hw k k
    have hsq := pow_le_pow_left₀ (mul_nonneg (hd_pos k).le (norm_nonneg _)) hdiag 2
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at hsq
    exact hsq
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hR_sq : R ^ 2 = Rsq := Real.sq_sqrt hRsq_nn
    let zA : ℂ := ((d k : ℝ) : ℂ) * S.P k k k w
    let a₀ : ℝ := d k * ‖S.P k k k w‖
    have ha₀_eq : ‖zA‖ = a₀ := by
      simp [zA, a₀, Complex.norm_real, abs_of_pos (hd_pos k)]
    let x : ℝ := a₀ / 2
    have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg (hd_pos k).le (norm_nonneg _)) zero_le_two
    let M : ℝ := Real.sqrt (x ^ 2 + R ^ 2)
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
    have hx_lt_M : x < M := by
      have hsq : x ^ 2 < x ^ 2 + R ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hR_pos)
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_nn).symm
        _ < M := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    let t : ℝ := Real.sqrt ((M + x) / (2 * M))
    let s : ℝ := Real.sqrt ((M - x) / (2 * M))
    have ht_sq : t ^ 2 = (M + x) / (2 * M) := Real.sq_sqrt (by positivity)
    have hs_sq : s ^ 2 = (M - x) / (2 * M) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hx_lt_M.le) (by positivity))
    have hts_sum : t ^ 2 + s ^ 2 = 1 := by
      rw [ht_sq, hs_sq]; field_simp [hM_pos.ne']; ring
    have hts_prod : 2 * t * s = R / M := by
      have hM_sq : M ^ 2 = x ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
      have hsq : (2 * t * s) ^ 2 = (R / M) ^ 2 := by
        calc (2 * t * s) ^ 2 = 4 * t ^ 2 * s ^ 2 := by ring
          _ = 4 * ((M + x) / (2 * M)) * ((M - x) / (2 * M)) := by rw [ht_sq, hs_sq]
          _ = (M ^ 2 - x ^ 2) / M ^ 2 := by field_simp [hM_pos.ne']; ring
          _ = R ^ 2 / M ^ 2 := by rw [show M ^ 2 - x ^ 2 = R ^ 2 by linarith only [hM_sq]]
          _ = (R / M) ^ 2 := by ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    let θ : ℂ := if zA = 0 then 1 else Complex.exp (-((zA.arg / 2 : ℝ) : ℂ) * Complex.I)
    have hθ_norm : ‖θ‖ = 1 := by
      by_cases hzA : zA = 0
      · simp [θ, hzA]
      · simp only [θ, hzA, ↓reduceIte]
        rw [show -((zA.arg / 2 : ℝ) : ℂ) * Complex.I =
            (((-(zA.arg / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have hθ_inv_norm : ‖θ⁻¹‖ = 1 := by rw [norm_inv, hθ_norm, inv_one]
    have hθ_ne : θ ≠ 0 := fun h ↦ by simp [h] at hθ_norm
    have hθ_sq : θ ^ 2 * zA = (a₀ : ℂ) := by
      by_cases hzA : zA = 0
      · have hzero : a₀ = 0 := by rw [← ha₀_eq, hzA, norm_zero]
        simp [hzA, hzero]
      · have hmul_arg : Complex.exp (((zA.arg : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((zA.arg / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = 1 := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          have harg0 : ((zA.arg : ℝ) : ℂ) * Complex.I +
              (2 : ℕ) * (-((zA.arg / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
            push_cast; ring
          rw [harg0, Complex.exp_zero]
        have hzA_pol : (‖zA‖ : ℂ) * Complex.exp (((zA.arg : ℝ) : ℂ) * Complex.I) = zA :=
          Complex.norm_mul_exp_arg_mul_I zA
        simp only [θ, hzA, ↓reduceIte]
        calc Complex.exp (-((zA.arg / 2 : ℝ) : ℂ) * Complex.I) ^ 2 * zA
            = Complex.exp (-((zA.arg / 2 : ℝ) : ℂ) * Complex.I) ^ 2 *
                ((‖zA‖ : ℂ) * Complex.exp (((zA.arg : ℝ) : ℂ) * Complex.I)) := by rw [hzA_pol]
          _ = (‖zA‖ : ℂ) * (Complex.exp (((zA.arg : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-((zA.arg / 2 : ℝ) : ℂ) * Complex.I) ^ 2) := by ring
          _ = (a₀ : ℂ) := by rw [hmul_arg, mul_one, ha₀_eq]
    let v : Fin n → ℂ := fun i ↦
      if i = k then ((t * d k / Real.sqrt 2 : ℝ) : ℂ) * θ
      else ((s * d i / Real.sqrt 2 : ℝ) : ℂ) * θ⁻¹ *
        starRingEnd ℂ (((d i : ℝ) : ℂ) * S.P k i k w) / (R : ℂ)
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    have htd_nn : 0 ≤ t * d k / Real.sqrt 2 :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hd_pos k).le) (Real.sqrt_nonneg _)
    have hvk_norm : ‖v k‖ ^ 2 / d k ^ 2 = t ^ 2 / 2 := by
      have hvk_eq : v k = ((t * d k / Real.sqrt 2 : ℝ) : ℂ) * θ := by simp [v]
      rw [hvk_eq, norm_mul, hθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg htd_nn, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      field_simp [(hd_pos k).ne']
    have hvi_norm : ∀ i ∈ Finset.univ.erase k,
        ‖v i‖ ^ 2 / d i ^ 2 = s ^ 2 / 2 * (d i ^ 2 * ‖S.P k i k w‖ ^ 2 / R ^ 2) := fun i hi ↦ by
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have hsd_nn : 0 ≤ s * d i / Real.sqrt 2 :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hd_pos i).le) (Real.sqrt_nonneg _)
      have hvi_eq : v i = ((s * d i / Real.sqrt 2 : ℝ) : ℂ) * θ⁻¹ *
          starRingEnd ℂ (((d i : ℝ) : ℂ) * S.P k i k w) / (R : ℂ) := by simp [v, hik]
      rw [hvi_eq, norm_div, norm_mul, norm_mul, hθ_inv_norm, mul_one, Complex.norm_conj,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsd_nn,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd_pos i),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
        div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      field_simp [(hd_pos i).ne', hR_pos.ne']
    have hv_berg : bergmanNorm w v ^ 2 = 1 := by
      have hdiv_self : Rsq / R ^ 2 = 1 := by
        rw [← hR_sq]
        exact div_self (pow_ne_zero 2 hR_pos.ne')
      rw [bergmanNorm_sq, bergmanNormSq_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hvk_norm,
        Finset.sum_congr rfl hvi_norm, ← Finset.mul_sum, ← Finset.sum_div, hdiv_self, mul_one]
      linarith
    have hquad_k : pdeQuad S w v k =
        ((d k / 2 * (t ^ 2 * a₀ + 2 * t * s * R) : ℝ) : ℂ) := by
      have hquad_coord : pdeQuad S w v k =
          v k ^ 2 * S.P k k k w +
            2 * v k * ∑ i ∈ Finset.univ.erase k, v i * S.P k i k w := by
        rw [pdeQuad_apply_eq_sum]
        have hrow : ∀ a : Fin n, ∑ b : Fin n, v a * v b * S.P k a b w =
            if a = k then v k * ∑ b : Fin n, S.P k b k w * v b else v a * v k * S.P k a k w :=
          fun a ↦ by
            by_cases hak : a = k
            · simp only [hak, ↓reduceIte, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by rw [hcan.2.1 w hw k k b]; ring
            · rw [Finset.sum_eq_single k
                (fun b _ hbk ↦ by rw [hS.P_eq_zero_of_ne hw (Ne.symm hak) (Ne.symm hbk), mul_zero])
                (fun hk' ↦ absurd (Finset.mem_univ k) hk')]
              simp [hak]
        simp_rw [hrow]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte]
        have her : ∑ a ∈ Finset.univ.erase k,
            (if a = k then v k * ∑ b : Fin n, S.P k b k w * v b
              else v a * v k * S.P k a k w) =
            v k * ∑ a ∈ Finset.univ.erase k, v a * S.P k a k w := by
          rw [Finset.mul_sum (s := Finset.univ.erase k)]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]; ring
        have hsum_k : ∑ b : Fin n, S.P k b k w * v b =
            S.P k k k w * v k + ∑ b ∈ Finset.univ.erase k, v b * S.P k b k w := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
          congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
        rw [her, hsum_k]; ring
      have hterm1 : v k ^ 2 * S.P k k k w = ((d k / 2 * (t ^ 2 * a₀) : ℝ) : ℂ) := by
        have hvk_eq : v k = ((t * d k / Real.sqrt 2 : ℝ) : ℂ) * θ := by simp [v]
        have hreal : (t * d k / Real.sqrt 2) ^ 2 = t ^ 2 * d k / 2 * d k := by
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
        have hcast : ((t * d k / Real.sqrt 2 : ℝ) : ℂ) ^ 2 =
            ((t ^ 2 * d k / 2 : ℝ) : ℂ) * ((d k : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, hreal, Complex.ofReal_mul]
        rw [hvk_eq]
        calc (((t * d k / Real.sqrt 2 : ℝ) : ℂ) * θ) ^ 2 * S.P k k k w
            = ((t * d k / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (θ ^ 2 * S.P k k k w) := by ring
          _ = ((t ^ 2 * d k / 2 : ℝ) : ℂ) * (θ ^ 2 * zA) := by
              rw [hcast]; dsimp only [zA]; ring
          _ = ((t ^ 2 * d k / 2 : ℝ) : ℂ) * (a₀ : ℂ) := by rw [hθ_sq]
          _ = ((d k / 2 * (t ^ 2 * a₀) : ℝ) : ℂ) := by push_cast; ring
      have hterm2 : 2 * v k * ∑ i ∈ Finset.univ.erase k, v i * S.P k i k w =
          ((d k / 2 * (2 * t * s * R) : ℝ) : ℂ) := by
        have hvk_eq : v k = ((t * d k / Real.sqrt 2 : ℝ) : ℂ) * θ := by simp [v]
        have hvi_term : ∀ i ∈ Finset.univ.erase k,
            v i * S.P k i k w =
              ((s / (Real.sqrt 2 * R) : ℝ) : ℂ) * θ⁻¹ *
                (((d i ^ 2 * ‖S.P k i k w‖ ^ 2 : ℝ) : ℂ)) := fun i hi ↦ by
          have hik : i ≠ k := Finset.ne_of_mem_erase hi
          have hvi_eq : v i = ((s * d i / Real.sqrt 2 : ℝ) : ℂ) * θ⁻¹ *
              starRingEnd ℂ (((d i : ℝ) : ℂ) * S.P k i k w) / (R : ℂ) := by simp [v, hik]
          have hnorm_sq : ‖((d i : ℝ) : ℂ) * S.P k i k w‖ ^ 2 =
              d i ^ 2 * ‖S.P k i k w‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd_pos i), mul_pow]
          have hconj : starRingEnd ℂ (((d i : ℝ) : ℂ) * S.P k i k w) *
              (((d i : ℝ) : ℂ) * S.P k i k w) =
              ((d i ^ 2 * ‖S.P k i k w‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', ← Complex.ofReal_pow, hnorm_sq]
          rw [hvi_eq]
          calc ((s * d i / Real.sqrt 2 : ℝ) : ℂ) * θ⁻¹ *
                  starRingEnd ℂ (((d i : ℝ) : ℂ) * S.P k i k w) / (R : ℂ) * S.P k i k w
              = ((s / (Real.sqrt 2 * R) : ℝ) : ℂ) * θ⁻¹ *
                  (starRingEnd ℂ (((d i : ℝ) : ℂ) * S.P k i k w) *
                    (((d i : ℝ) : ℂ) * S.P k i k w)) := by push_cast; ring
            _ = _ := by rw [hconj]
        rw [Finset.sum_congr rfl hvi_term, ← Finset.mul_sum, ← Complex.ofReal_sum,
          show (∑ i ∈ Finset.univ.erase k, d i ^ 2 * ‖S.P k i k w‖ ^ 2) = R ^ 2 from hR_sq.symm,
          hvk_eq]
        have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
        have hmul_c : 2 * (((t * d k / Real.sqrt 2 : ℝ) : ℂ) * θ) *
            (((s / (Real.sqrt 2 * R) : ℝ) : ℂ) * θ⁻¹ * ((R ^ 2 : ℝ) : ℂ)) =
            (θ * θ⁻¹) * ((d k * t * s * R : ℝ) : ℂ) * (2 / (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)) := by
          push_cast; field_simp [hR_pos.ne', hsqrt2_pos.ne']
        rw [hmul_c, mul_inv_cancel₀ hθ_ne, one_mul, hsq2, div_self two_ne_zero, mul_one]
        push_cast; ring
      rw [hquad_coord, hterm1, hterm2]; push_cast; ring
    have hval_eq : t ^ 2 * a₀ + 2 * t * s * R = x + M := by
      have hM_sq : M ^ 2 = x ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
      calc t ^ 2 * a₀ + 2 * t * s * R
          = ((M + x) / (2 * M)) * (2 * x) + (R / M) * R := by
            rw [ht_sq, hts_prod]; dsimp only [x]; ring
        _ = (M * x + x ^ 2 + R ^ 2) / M := by field_simp [hM_pos.ne']
        _ = (M * x + M ^ 2) / M := by rw [hM_sq]; ring
        _ = x + M := by field_simp [hM_pos.ne']
    have hxm_le : x + M ≤ Real.sqrt 2 * α := by
      have hnorm_apply : Real.sqrt 2 * ‖pdeQuad S w v k‖ ≤ d k * bergmanNorm w (pdeQuad S w v) := by
        have hk_pos : 0 < d k := hd_pos k
        have hsingle : ‖pdeQuad S w v k‖ ^ 2 / d k ^ 2 ≤
            ∑ i : Fin n, ‖pdeQuad S w v i‖ ^ 2 / (1 - ‖w i‖ ^ 2) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin n ↦ ‖pdeQuad S w v i‖ ^ 2 / (1 - ‖w i‖ ^ 2) ^ 2)
            (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)
        have hterm : 2 * ‖pdeQuad S w v k‖ ^ 2 / d k ^ 2 ≤ bergmanNormSq w (pdeQuad S w v) := by
          rw [bergmanNormSq_def, ← mul_div_assoc']
          exact mul_le_mul_of_nonneg_left hsingle zero_le_two
        have hsq : (Real.sqrt 2 * ‖pdeQuad S w v k‖) ^ 2 ≤
            (d k * bergmanNorm w (pdeQuad S w v)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt zero_le_two, mul_pow, bergmanNorm_sq, mul_comm (d k ^ 2)]
          exact (div_le_iff₀ (sq_pos_of_pos hk_pos)).mp hterm
        exact (sq_le_sq₀ (by positivity) (mul_nonneg hk_pos.le (bergmanNorm_nonneg _ _))).mp hsq
      have hstep := hnorm_apply.trans
        (mul_le_mul_of_nonneg_left (hbound w hw v) (hd_pos k).le)
      have hberg_eq : bergmanNorm w v = 1 := by
        nlinarith [bergmanNorm_nonneg w v, bergmanNorm_sq w v, hv_berg]
      rw [hberg_eq, one_pow, mul_one, hquad_k, hval_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg (hd_pos k).le zero_le_two)
          (add_nonneg hx_nn hM_pos.le))] at hstep
      have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
      have hmul_dk : d k * (Real.sqrt 2 * (x + M)) ≤ d k * (Real.sqrt 2 * (Real.sqrt 2 * α)) := by
        calc d k * (Real.sqrt 2 * (x + M))
            = 2 * (Real.sqrt 2 * (d k / 2 * (x + M))) := by ring
          _ ≤ 2 * (d k * α) := by linarith only [hstep]
          _ = d k * ((Real.sqrt 2 * Real.sqrt 2) * α) := by rw [← h2]; ring
          _ = d k * (Real.sqrt 2 * (Real.sqrt 2 * α)) := by ring
      have h1 := (mul_le_mul_iff_right₀ (hd_pos k)).mp hmul_dk
      exact (mul_le_mul_iff_right₀ hsqrt2_pos).mp h1
    have hdiag_le : 2 * x ≤ Real.sqrt 2 * α := by
      have h2x_le : 2 * x ≤ x + M := by linarith only [hx_lt_M]
      exact h2x_le.trans hxm_le
    have hM_le : M ≤ Real.sqrt 2 * α - x := by linarith only [hxm_le]
    have hM_sq : M ^ 2 = x ^ 2 + R ^ 2 := Real.sq_sqrt (by positivity)
    have hM_sq_le : x ^ 2 + R ^ 2 ≤ (Real.sqrt 2 * α - x) ^ 2 := by
      rw [← hM_sq]
      exact pow_le_pow_left₀ hM_pos.le hM_le 2
    have hR_le : R ^ 2 ≤ 2 * α ^ 2 - 2 * Real.sqrt 2 * α * x := by
      have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
      have hexp : (Real.sqrt 2 * α - x) ^ 2 =
          2 * α ^ 2 - 2 * Real.sqrt 2 * α * x + x ^ 2 := by
        calc (Real.sqrt 2 * α - x) ^ 2
            = Real.sqrt 2 ^ 2 * α ^ 2 - 2 * Real.sqrt 2 * α * x + x ^ 2 := by ring
          _ = 2 * α ^ 2 - 2 * Real.sqrt 2 * α * x + x ^ 2 := by rw [hsq2]
      linarith only [hM_sq_le, hexp]
    have ha₀_eq' : d k ^ 2 * ‖S.P k k k w‖ ^ 2 = 4 * x ^ 2 := by
      dsimp only [x, a₀]; ring
    rw [ha₀_eq', ← hR_sq]
    have hcross : 0 ≤ 2 * x * (Real.sqrt 2 * α - 2 * x) :=
      mul_nonneg (by positivity) (by linarith only [hdiag_le])
    have halg : 4 * x ^ 2 + (2 * α ^ 2 - 2 * Real.sqrt 2 * α * x) =
        2 * α ^ 2 - 2 * x * (Real.sqrt 2 * α - 2 * x) := by ring
    linarith only [hR_le, hcross, halg]

private lemma sum_sum_one_sub_sq_mul_norm_P_sq_le {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {w : Fin n → ℂ} (hw : w ∈ polydisk n) :
    ∑ k : Fin n, ∑ i : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k i k w‖ ^ 2 ≤ 2 * (n : ℝ) * α ^ 2 := by
  calc ∑ k : Fin n, ∑ i : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k i k w‖ ^ 2
      ≤ ∑ k : Fin n, ∑ i : Fin n, (1 - ‖w i‖ ^ 2) ^ 2 * ‖S.P k i k w‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (1 - ‖w‖ ^ 2) ^ 2 ≤ (1 - ‖w i‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (one_sub_pi_norm_sq_pos_p hw).le (one_sub_pi_norm_sq_le_coord_p i) 2
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ ≤ ∑ _k : Fin n, 2 * α ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ sum_one_sub_norm_sq_mul_norm_P_sq_le hS hw k
    _ = 2 * (n : ℝ) * α ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma lemma33_pde_solution_bounds_printed_ge_three {n : ℕ} (hn : 3 ≤ n)
    {S : SchwarzianPDE n} {α : ℝ} (hS : polydiskPDEBounded S α) {u : (Fin n → ℂ) → ℂ}
    (hu : S.IsSolution (polydisk n) u) (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * lemma33GammaPrinted n α) / (1 - ‖z‖ ^ 2) *
          ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α := by
  have hS' := hS; rw [polydiskPDEBounded_def] at hS'
  have hcan := hS'.1.1
  have hhol := hS'.1.2.1
  have hα : 0 ≤ α := (hasPDEBound_iff S α).mp hS'.2 |>.1
  have hn2 : 2 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hrow_sq : ∀ w ∈ polydisk n, ∀ k : Fin n,
      (1 - ‖w‖ ^ 2) ^ 2 * ∑ i : Fin n, ‖S.P k i k w‖ ^ 2 ≤ 2 * α ^ 2 := fun w hw k ↦ by
    rw [Finset.mul_sum]
    calc ∑ i : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k i k w‖ ^ 2
        ≤ ∑ i : Fin n, (1 - ‖w i‖ ^ 2) ^ 2 * ‖S.P k i k w‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (one_sub_pi_norm_sq_pos_p hw).le
              (one_sub_pi_norm_sq_le_coord_p i) 2) (sq_nonneg _)
      _ ≤ 2 * α ^ 2 := sum_one_sub_norm_sq_mul_norm_P_sq_le hS hw k
  let a_t : ℝ := Real.sqrt (2 * (n : ℝ)) * α
  let b_t : ℝ :=
    2 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) - 1) * α +
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) - 1) * α ^ 2
  have ha_t : 0 ≤ a_t := by dsimp [a_t]; positivity
  have hb_t : 0 ≤ b_t := by dsimp [b_t]; positivity
  have hmat : ∀ w ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ = 1 → ∀ v : Fin n → ℂ,
      (1 - ‖w‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ w)ᵀ *ᵥ v) ≤ 2 * a_t * euclidNorm v := by
    intro w hw ζ hζ v
    have hden_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_pi_norm_sq_pos_p hw
    have hζ_norm : ∀ i : Fin n, ‖ζ i‖ ≤ 1 := fun i ↦ (norm_le_pi_norm ζ i).trans hζ.le
    let D : Fin n → ℂ := fun j ↦ (∑ i, ζ i * S.P j i j w) * v j
    let O : Fin n → ℂ := fun j ↦ ∑ k ∈ Finset.univ.erase j, (ζ k * S.P k k j w) * v k
    have hsplit : (pdeSliceMat S ζ w)ᵀ *ᵥ v = D + O := by
      ext j
      rw [Pi.add_apply, Matrix.mulVec, dotProduct]
      simp only [Matrix.transpose_apply, pdeSliceMat_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [Finset.sum_eq_single k
        (fun i _ hik ↦ by rw [hS.P_eq_zero_of_ne hw hik.symm hjk.symm, mul_zero])
        (fun hk' ↦ absurd (Finset.mem_univ k) hk')]
    have hD_le : (1 - ‖w‖ ^ 2) * euclidNorm D ≤ a_t * euclidNorm v := by
      have hrow_norm : ∀ j : Fin n,
          (1 - ‖w‖ ^ 2) ^ 2 * ‖∑ i, ζ i * S.P j i j w‖ ^ 2 ≤ 2 * (n : ℝ) * α ^ 2 := fun j ↦ by
        have hcs := norm_dotProduct_le_euclidNorm ζ (fun i ↦ S.P j i j w)
        have hζ_sq : euclidNorm ζ ^ 2 ≤ n := by
          have := euclidNorm_le_sqrt_mul_norm ζ
          rw [hζ, mul_one] at this
          have h2 := pow_le_pow_left₀ (euclidNorm_nonneg ζ) this 2
          rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
        have hcs_sq : ‖∑ i, ζ i * S.P j i j w‖ ^ 2 ≤
            (n : ℝ) * ∑ i : Fin n, ‖S.P j i j w‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
          rw [mul_pow] at h1
          have h2 := h1.trans (mul_le_mul_of_nonneg_right hζ_sq (sq_nonneg _))
          rwa [euclidNorm_sq] at h2
        calc (1 - ‖w‖ ^ 2) ^ 2 * ‖∑ i, ζ i * S.P j i j w‖ ^ 2
            ≤ (1 - ‖w‖ ^ 2) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖S.P j i j w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg _)
          _ = (n : ℝ) * ((1 - ‖w‖ ^ 2) ^ 2 * ∑ i : Fin n, ‖S.P j i j w‖ ^ 2) := by ring
          _ ≤ (n : ℝ) * (2 * α ^ 2) := mul_le_mul_of_nonneg_left (hrow_sq w hw j)
              (Nat.cast_nonneg n)
          _ = 2 * (n : ℝ) * α ^ 2 := by ring
      have hsq : ((1 - ‖w‖ ^ 2) * euclidNorm D) ^ 2 ≤ (a_t * euclidNorm v) ^ 2 := by
        rw [mul_pow, euclidNorm_sq, Finset.mul_sum]
        calc ∑ j : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖D j‖ ^ 2
            = ∑ j : Fin n, ((1 - ‖w‖ ^ 2) ^ 2 * ‖∑ i, ζ i * S.P j i j w‖ ^ 2) * ‖v j‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp only [D]; rw [norm_mul, mul_pow]; ring
          _ ≤ ∑ j : Fin n, (2 * (n : ℝ) * α ^ 2) * ‖v j‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hrow_norm j) (sq_nonneg _)
          _ = (a_t * euclidNorm v) ^ 2 := by
              rw [← Finset.mul_sum, ← euclidNorm_sq]
              dsimp only [a_t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      exact (sq_le_sq₀ (mul_nonneg hden_pos.le (euclidNorm_nonneg _))
        (mul_nonneg ha_t (euclidNorm_nonneg _))).mp hsq
    have hO_le : (1 - ‖w‖ ^ 2) * euclidNorm O ≤ a_t * euclidNorm v := by
      have hOj_sq : ∀ j : Fin n,
          ‖O j‖ ^ 2 ≤ (∑ k ∈ Finset.univ.erase j, ‖S.P k j k w‖ ^ 2) * euclidNorm v ^ 2 :=
        fun j ↦ by
          have hcs := norm_dotProduct_le_euclidNorm
            (fun k ↦ if k = j then (0 : ℂ) else ζ k * S.P k k j w) v
          have hsum_eq : ∑ k : Fin n, (if k = j then (0 : ℂ) else ζ k * S.P k k j w) * v k =
              O j := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, zero_mul, zero_add]
            exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
          rw [hsum_eq] at hcs
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
          rw [mul_pow, euclidNorm_sq] at h1
          have hnorm_sum : ∑ k : Fin n, ‖if k = j then (0 : ℂ) else ζ k * S.P k k j w‖ ^ 2 ≤
              ∑ k ∈ Finset.univ.erase j, ‖S.P k j k w‖ ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, zero_add]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            simp only [hkj, ↓reduceIte, norm_mul, mul_pow, hcan.2.1 w hw k k j]
            exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hζ_norm k))
          exact h1.trans (mul_le_mul_of_nonneg_right hnorm_sum (sq_nonneg (euclidNorm v)))
      have hswap : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k j k w‖ ^ 2 ≤ 2 * (n : ℝ) * α ^ 2 := by
        have hstep1 : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k j k w‖ ^ 2 ≤
            ∑ j : Fin n, ∑ k : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k j k w‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset j Finset.univ) (fun _ _ _ ↦ by positivity)
        rw [Finset.sum_comm] at hstep1
        exact hstep1.trans (sum_sum_one_sub_sq_mul_norm_P_sq_le hS hw)
      have hsq : ((1 - ‖w‖ ^ 2) * euclidNorm O) ^ 2 ≤ (a_t * euclidNorm v) ^ 2 := by
        rw [mul_pow, euclidNorm_sq, Finset.mul_sum]
        calc ∑ j : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖O j‖ ^ 2
            ≤ ∑ j : Fin n, ((1 - ‖w‖ ^ 2) ^ 2 *
                ∑ k ∈ Finset.univ.erase j, ‖S.P k j k w‖ ^ 2) * euclidNorm v ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                nlinarith [mul_le_mul_of_nonneg_left (hOj_sq j) (sq_nonneg (1 - ‖w‖ ^ 2))]
          _ = (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
                (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P k j k w‖ ^ 2) * euclidNorm v ^ 2 := by
              rw [← Finset.sum_mul]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
          _ ≤ (2 * (n : ℝ) * α ^ 2) * euclidNorm v ^ 2 :=
              mul_le_mul_of_nonneg_right hswap (sq_nonneg _)
          _ = (a_t * euclidNorm v) ^ 2 := by
              dsimp only [a_t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      exact (sq_le_sq₀ (mul_nonneg hden_pos.le (euclidNorm_nonneg _))
        (mul_nonneg ha_t (euclidNorm_nonneg _))).mp hsq
    calc (1 - ‖w‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ w)ᵀ *ᵥ v)
        ≤ (1 - ‖w‖ ^ 2) * (euclidNorm D + euclidNorm O) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (euclidNorm_add_le D O) hden_pos.le
      _ ≤ 2 * a_t * euclidNorm v := by linarith
  have hvec : ∀ w ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ = 1 →
      Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ w) ≤ b_t := by
    intro w hw ζ hζ
    have hden_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_pi_norm_sq_pos_p hw
    have hζ_norm : ∀ i : Fin n, ‖ζ i‖ ≤ 1 := fun i ↦ (norm_le_pi_norm ζ i).trans hζ.le
    have hP0_id : ∀ i j : Fin n, S.P0 i j w =
        -(1 / ((n : ℂ) - 1)) * ∑ r, cPartial r (S.P r i j) w +
          (1 / ((n : ℂ) - 1)) *
            (∑ r, S.P r j r w * S.P r i r w +
              if i ≠ j then S.P j i j w * S.P i j i w else 0) := fun i j ↦ by
      have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical hn2 (isOpen_polydisk n)
        (convex_polydisk n).isPreconnected hS'.1 hw i j
      have hquad_sum : ∑ r, ∑ k, S.P k r j w * S.P r i k w =
          ∑ r, S.P r j r w * S.P r i r w +
            if i ≠ j then S.P j i j w * S.P i j i w else 0 := by
        have hinner : ∀ r : Fin n,
            ∑ k : Fin n, S.P k r j w * S.P r i k w =
              S.P r j r w * S.P r i r w +
                if i ≠ j ∧ r = i then S.P j i j w * S.P i j i w else 0 := fun r ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hcan.2.1 w hw r r j]
          congr 1
          by_cases hri : r = i
          · subst hri
            by_cases hij : r = j
            · subst hij
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hkr : k ≠ r := Finset.ne_of_mem_erase hk
              rw [hS.P_eq_zero_of_ne hw hkr hkr, zero_mul]
            · simp only [ne_eq, hij, not_false_eq_true, and_self, ↓reduceIte]
              rw [Finset.sum_eq_single j (fun k hk hkj ↦ by
                have hkr : k ≠ r := Finset.ne_of_mem_erase hk
                rw [hS.P_eq_zero_of_ne hw hkr hkj, zero_mul])
                (fun hj' ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hj')]
              rw [hcan.2.1 w hw r r j]
          · simp only [ne_eq, hri, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hrk : r ≠ k := (Finset.ne_of_mem_erase hk).symm
            rw [hS.P_eq_zero_of_ne hw hri hrk, mul_zero]
        simp_rw [hinner, Finset.sum_add_distrib]
        congr 1
        by_cases hij : i ≠ j
        · simp [hij]
        · simp [hij]
      rw [hP0, hquad_sum]
    let B_lin : Fin n → ℂ := fun j ↦
      -(1 / ((n : ℂ) - 1)) * ∑ i, ζ i * ∑ r, cPartial r (S.P r i j) w
    let T1 : Fin n → ℂ := fun j ↦ ∑ r, S.P r j r w * ∑ i, ζ i * S.P r i r w
    let T2 : Fin n → ℂ := fun j ↦ ∑ i ∈ Finset.univ.erase j, ζ i * S.P j i j w * S.P i j i w
    have hsplit : pdeSliceVec S ζ w = B_lin + (1 / ((n : ℂ) - 1)) • (T1 + T2) := by
      ext j
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, pdeSliceVec_apply]
      simp_rw [hP0_id, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      · dsimp only [B_lin]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · dsimp only [T1, T2]
        have hsplit2 : (∑ x : Fin n,
            (ζ x * ((1 / ((n : ℂ) - 1)) * ∑ r : Fin n, S.P r j r w * S.P r x r w) +
              ζ x * ((1 / ((n : ℂ) - 1)) *
                if x ≠ j then S.P j x j w * S.P x j x w else 0))) =
            (∑ x : Fin n, (1 / ((n : ℂ) - 1)) * ∑ r : Fin n, ζ x * (S.P r j r w * S.P r x r w)) +
            ∑ x : Fin n, (1 / ((n : ℂ) - 1)) *
              (if x ≠ j then ζ x * S.P j x j w * S.P x j x w else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            calc ζ x * ((1 / ((n : ℂ) - 1)) * ∑ r : Fin n, S.P r j r w * S.P r x r w)
                = (1 / ((n : ℂ) - 1)) * (ζ x * ∑ r : Fin n, S.P r j r w * S.P r x r w) := by ring
              _ = (1 / ((n : ℂ) - 1)) * ∑ r : Fin n, ζ x * (S.P r j r w * S.P r x r w) := by
                  rw [Finset.mul_sum]
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> ring
        have hrhs_eq :
            (∑ x : Fin n, (1 / ((n : ℂ) - 1)) * ∑ r : Fin n, ζ x * (S.P r j r w * S.P r x r w)) +
            ∑ x : Fin n, (1 / ((n : ℂ) - 1)) *
              (if x ≠ j then ζ x * S.P j x j w * S.P x j x w else 0) =
            (1 / ((n : ℂ) - 1)) * (∑ r : Fin n, S.P r j r w * ∑ i : Fin n, ζ i * S.P r i r w) +
            (1 / ((n : ℂ) - 1)) *
              ∑ i ∈ Finset.univ.erase j, ζ i * S.P j i j w * S.P i j i w := by
          congr 1
          · rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          · rw [← Finset.mul_sum]; congr 1
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun i hi ↦ by
              simp only [Finset.ne_of_mem_erase hi, not_false_eq_true, ↓reduceIte]
        exact hsplit2.trans hrhs_eq
    have hder_off : ∀ r i j : Fin n, i ≠ j →
        ‖cPartial r (S.P r i j) w‖ ≤ if r = i ∨ r = j then Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2
          else 0 := fun r i j hij ↦ by
      by_cases hcond : r = i ∨ r = j
      · simp only [hcond, ↓reduceIte]
        rcases hcond with rfl | rfl
        · have hbd : ∀ y ∈ polydisk n, (1 - ‖y j‖ ^ 2) * ‖S.P r r j y‖ ≤ Real.sqrt 2 * α :=
            fun y hy ↦ by
              rw [hcan.2.1 y hy r r j]
              exact hS.one_sub_norm_sq_mul_norm_P_le hy r j
          exact norm_cPartial_le_of_coord_weight (hhol.1 r r j) hw hij hbd
        · have hbd : ∀ y ∈ polydisk n, (1 - ‖y i‖ ^ 2) * ‖S.P r i r y‖ ≤ Real.sqrt 2 * α :=
            fun y hy ↦ hS.one_sub_norm_sq_mul_norm_P_le hy r i
          exact norm_cPartial_le_of_coord_weight (hhol.1 r i r) hw hij.symm hbd
      · simp only [hcond, ↓reduceIte]
        push Not at hcond
        have hev : S.P r i j =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isOpen_polydisk n).mem_nhds hw] with y hy
          exact hS.P_eq_zero_of_ne hy hcond.1 hcond.2
        rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply, norm_zero]
    have hder_diag : ∀ r j : Fin n,
        ‖cPartial r (S.P r j j) w‖ ≤ if r = j then 4 * Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2
          else 0 := fun r j ↦ by
      by_cases hrj : r = j
      · subst hrj; simp only [↓reduceIte]
        have hbd_r : ∀ y ∈ polydisk n, (1 - ‖y r‖ ^ 2) * ‖S.P r r r y‖ ≤ Real.sqrt 2 * α :=
          fun y hy ↦ hS.one_sub_norm_sq_mul_norm_P_le hy r r
        exact (norm_cPartial_diag_le_four (hhol.1 r r r) hw r hbd_r).trans_eq (by ring)
      · simp only [hrj, ↓reduceIte]
        have hev : S.P r j j =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isOpen_polydisk n).mem_nhds hw] with y hy
          exact hS.P_eq_zero_of_ne hy hrj hrj
        rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply, norm_zero]
    have hB_lin_pi : ‖B_lin‖ ≤
        2 * Real.sqrt 2 * ((n : ℝ) + 1) * α / (((n : ℝ) - 1) * (1 - ‖w‖ ^ 2) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      have hB_norm : ‖B_lin j‖ ≤
          (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ r : Fin n, ‖cPartial r (S.P r i j) w‖ := by
        dsimp only [B_lin]
        have hn1c : ‖-(1 / ((n : ℂ) - 1))‖ = 1 / ((n : ℝ) - 1) := by
          have hc : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
          rw [norm_neg, norm_div, norm_one, hc, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hn1_pos]
        rw [norm_mul, hn1c]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∑ i, ζ i * ∑ r, cPartial r (S.P r i j) w‖
            ≤ ∑ i, ‖ζ i‖ * ‖∑ r, cPartial r (S.P r i j) w‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
          _ ≤ ∑ i, ∑ r, ‖cPartial r (S.P r i j) w‖ :=
              Finset.sum_le_sum fun i _ ↦
                (mul_le_of_le_one_left (norm_nonneg _) (hζ_norm i)).trans (norm_sum_le _ _)
      have hsum_ij : ∑ i : Fin n, ∑ r : Fin n, ‖cPartial r (S.P r i j) w‖ ≤
          2 * Real.sqrt 2 * ((n : ℝ) + 1) * α / (1 - ‖w‖ ^ 2) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hdiag_term : ∑ r : Fin n, ‖cPartial r (S.P r j j) w‖ ≤
            4 * Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 := by
          calc ∑ r : Fin n, ‖cPartial r (S.P r j j) w‖
              ≤ ∑ r : Fin n, (if r = j then 4 * Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 else 0) :=
                Finset.sum_le_sum fun r _ ↦ hder_diag r j
            _ = 4 * Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 := by simp
        have hoff_term : ∑ i ∈ Finset.univ.erase j, ∑ r : Fin n, ‖cPartial r (S.P r i j) w‖ ≤
            2 * ((n : ℝ) - 1) * (Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2) := by
          have hrow_i : ∀ i ∈ Finset.univ.erase j,
              ∑ r : Fin n, ‖cPartial r (S.P r i j) w‖ ≤
                2 * (Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2) := fun i hi ↦ by
            have hij : i ≠ j := Finset.ne_of_mem_erase hi
            calc ∑ r : Fin n, ‖cPartial r (S.P r i j) w‖
                ≤ ∑ r : Fin n,
                    if r = i ∨ r = j then Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 else 0 :=
                  Finset.sum_le_sum fun r _ ↦ hder_off r i j hij
              _ ≤ ∑ r : Fin n,
                    ((if r = i then Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 else 0) +
                      if r = j then Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 else 0) :=
                  Finset.sum_le_sum fun r _ ↦ by
                    by_cases hri : r = i <;> by_cases hrj : r = j
                    · exfalso; exact hij (hri.symm.trans hrj)
                    · simp [hri, hij]
                    · simp [hrj, hij.symm]
                    · simp [hri, hrj]
              _ = 2 * (Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2) := by
                  rw [Finset.sum_add_distrib]; simp; ring
          have hcard : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          calc ∑ i ∈ Finset.univ.erase j, ∑ r : Fin n, ‖cPartial r (S.P r i j) w‖
              ≤ ∑ _i ∈ Finset.univ.erase j, 2 * (Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2) :=
                Finset.sum_le_sum hrow_i
            _ = 2 * ((n : ℝ) - 1) * (Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        calc ∑ r, ‖cPartial r (S.P r j j) w‖ +
              ∑ i ∈ Finset.univ.erase j, ∑ r, ‖cPartial r (S.P r i j) w‖
            ≤ 4 * Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2 +
                2 * ((n : ℝ) - 1) * (Real.sqrt 2 * α / (1 - ‖w‖ ^ 2) ^ 2) :=
              add_le_add hdiag_term hoff_term
          _ = 2 * Real.sqrt 2 * ((n : ℝ) + 1) * α / (1 - ‖w‖ ^ 2) ^ 2 := by ring
      calc ‖B_lin j‖
          ≤ (1 / ((n : ℝ) - 1)) * (2 * Real.sqrt 2 * ((n : ℝ) + 1) * α / (1 - ‖w‖ ^ 2) ^ 2) :=
            hB_norm.trans (mul_le_mul_of_nonneg_left hsum_ij (by positivity))
        _ = 2 * Real.sqrt 2 * ((n : ℝ) + 1) * α / (((n : ℝ) - 1) * (1 - ‖w‖ ^ 2) ^ 2) := by
            field_simp [hn1_pos.ne', hden_pos.ne']
    have hB_lin_eucl : Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_lin ≤
        2 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) - 1) * α := by
      have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_lin
          ≤ Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * (Real.sqrt n * ‖B_lin‖) :=
            mul_le_mul_of_nonneg_left (euclidNorm_le_sqrt_mul_norm B_lin) (by positivity)
        _ ≤ Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 *
              (Real.sqrt n *
                (2 * Real.sqrt 2 * ((n : ℝ) + 1) * α / (((n : ℝ) - 1) * (1 - ‖w‖ ^ 2) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_lin_pi (Real.sqrt_nonneg _))
              (by positivity)
        _ = 2 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) - 1) * α := by
            have hc1 : (1 - ‖w‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
            have hc2 : ((n : ℝ) - 1) ≠ 0 := hn1_pos.ne'
            field_simp [hc1, hc2]; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hT1_eucl : (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm T1 ≤ 2 * (n : ℝ) * Real.sqrt n * α ^ 2 := by
      have hS_sum : (1 - ‖w‖ ^ 2) ^ 2 * ∑ r : Fin n, ‖∑ i, ζ i * S.P r i r w‖ ^ 2 ≤
          2 * (n : ℝ) ^ 2 * α ^ 2 := by
        have hr_le : ∀ r : Fin n,
            (1 - ‖w‖ ^ 2) ^ 2 * ‖∑ i, ζ i * S.P r i r w‖ ^ 2 ≤ 2 * (n : ℝ) * α ^ 2 := fun r ↦ by
          have hcs := norm_dotProduct_le_euclidNorm ζ (fun i ↦ S.P r i r w)
          have hζ_sq : euclidNorm ζ ^ 2 ≤ n := by
            have := euclidNorm_le_sqrt_mul_norm ζ
            rw [hζ, mul_one] at this
            have h2 := pow_le_pow_left₀ (euclidNorm_nonneg ζ) this 2
            rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
          have hcs_sq : ‖∑ i, ζ i * S.P r i r w‖ ^ 2 ≤
              (n : ℝ) * ∑ i : Fin n, ‖S.P r i r w‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
            rw [mul_pow] at h1
            have h2 := h1.trans (mul_le_mul_of_nonneg_right hζ_sq (sq_nonneg _))
            rwa [euclidNorm_sq] at h2
          calc (1 - ‖w‖ ^ 2) ^ 2 * ‖∑ i, ζ i * S.P r i r w‖ ^ 2
              ≤ (n : ℝ) * ((1 - ‖w‖ ^ 2) ^ 2 * ∑ i : Fin n, ‖S.P r i r w‖ ^ 2) := by
                nlinarith [mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg (1 - ‖w‖ ^ 2))]
            _ ≤ (n : ℝ) * (2 * α ^ 2) := mul_le_mul_of_nonneg_left (hrow_sq w hw r)
                (Nat.cast_nonneg n)
            _ = 2 * (n : ℝ) * α ^ 2 := by ring
        rw [Finset.mul_sum]
        calc ∑ r : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖∑ i, ζ i * S.P r i r w‖ ^ 2
            ≤ ∑ _r : Fin n, 2 * (n : ℝ) * α ^ 2 := Finset.sum_le_sum fun r _ ↦ hr_le r
          _ = 2 * (n : ℝ) ^ 2 * α ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsq : ((1 - ‖w‖ ^ 2) ^ 2 * euclidNorm T1) ^ 2 ≤
          (2 * (n : ℝ) * Real.sqrt n * α ^ 2) ^ 2 := by
        rw [mul_pow, euclidNorm_sq]
        have hT1_j : ∀ j : Fin n, ‖T1 j‖ ^ 2 ≤
            (∑ r : Fin n, ‖S.P r j r w‖ ^ 2) * ∑ r : Fin n, ‖∑ i, ζ i * S.P r i r w‖ ^ 2 :=
          fun j ↦ by
            have hcs := norm_dotProduct_le_euclidNorm
              (fun r ↦ S.P r j r w) (fun r ↦ ∑ i, ζ i * S.P r i r w)
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
            rwa [mul_pow, euclidNorm_sq, euclidNorm_sq] at h1
        have hsum_j : ∑ j : Fin n, ‖T1 j‖ ^ 2 ≤
            (∑ j : Fin n, ∑ r : Fin n, ‖S.P r j r w‖ ^ 2) *
              ∑ r : Fin n, ‖∑ i, ζ i * S.P r i r w‖ ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ hT1_j j
        calc ((1 - ‖w‖ ^ 2) ^ 2) ^ 2 * ∑ j : Fin n, ‖T1 j‖ ^ 2
            ≤ ((1 - ‖w‖ ^ 2) ^ 2 * ∑ j : Fin n, ∑ r : Fin n, ‖S.P r j r w‖ ^ 2) *
                ((1 - ‖w‖ ^ 2) ^ 2 * ∑ r : Fin n, ‖∑ i, ζ i * S.P r i r w‖ ^ 2) := by
              have h2 := mul_le_mul_of_nonneg_left hsum_j (sq_nonneg ((1 - ‖w‖ ^ 2) ^ 2))
              exact h2.trans_eq (by ring)
          _ ≤ (2 * (n : ℝ) * α ^ 2) * (2 * (n : ℝ) ^ 2 * α ^ 2) := by
              have hswap_jr : (1 - ‖w‖ ^ 2) ^ 2 * ∑ j : Fin n, ∑ r : Fin n, ‖S.P r j r w‖ ^ 2 =
                  ∑ r : Fin n, ∑ j : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P r j r w‖ ^ 2 := by
                rw [Finset.sum_comm, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
              have hbound_jr : (1 - ‖w‖ ^ 2) ^ 2 * ∑ j : Fin n, ∑ r : Fin n, ‖S.P r j r w‖ ^ 2 ≤
                  2 * (n : ℝ) * α ^ 2 := by
                rw [hswap_jr]; exact sum_sum_one_sub_sq_mul_norm_P_sq_le hS hw
              exact mul_le_mul hbound_jr hS_sum (by positivity) (by positivity)
          _ = (2 * (n : ℝ) * Real.sqrt n * α ^ 2) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      exact (sq_le_sq₀ (mul_nonneg (sq_nonneg _) (euclidNorm_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n))
          (Real.sqrt_nonneg _)) (sq_nonneg α))).mp hsq
    have hT2_eucl : (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm T2 ≤ 2 * Real.sqrt n * α ^ 2 := by
      have hT2_j : ∀ j : Fin n, ‖T2 j‖ ^ 2 ≤
          (∑ i ∈ Finset.univ.erase j, ‖S.P j i j w‖ ^ 2) *
            ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2 := fun j ↦ by
        have hcs := norm_dotProduct_le_euclidNorm
          (fun i ↦ if i = j then (0 : ℂ) else ζ i * S.P j i j w)
          (fun i ↦ if i = j then (0 : ℂ) else S.P i j i w)
        have hsum_eq : ∑ i : Fin n, (if i = j then (0 : ℂ) else ζ i * S.P j i j w) *
            (if i = j then (0 : ℂ) else S.P i j i w) = T2 j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        rw [hsum_eq] at hcs
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
        rw [mul_pow, euclidNorm_sq, euclidNorm_sq] at h1
        have hleft_le : ∑ i : Fin n, ‖if i = j then (0 : ℂ) else ζ i * S.P j i j w‖ ^ 2 ≤
            ∑ i ∈ Finset.univ.erase j, ‖S.P j i j w‖ ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, norm_mul, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hζ_norm i))
        have hright_eq : ∑ i : Fin n, ‖if i = j then (0 : ℂ) else S.P i j i w‖ ^ 2 =
            ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
        rw [hright_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hleft_le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hT2_j_w : ∀ j : Fin n, ((1 - ‖w‖ ^ 2) ^ 2) ^ 2 * ‖T2 j‖ ^ 2 ≤
          2 * α ^ 2 * ((1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2) :=
        fun j ↦ by
          have hrow_j : (1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P j i j w‖ ^ 2 ≤
              2 * α ^ 2 := by
            calc (1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P j i j w‖ ^ 2
                ≤ (1 - ‖w‖ ^ 2) ^ 2 * ∑ i : Fin n, ‖S.P j i j w‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.erase_subset j Finset.univ) (fun _ _ _ ↦ sq_nonneg _)) (sq_nonneg _)
              _ ≤ 2 * α ^ 2 := hrow_sq w hw j
          have h2 := mul_le_mul_of_nonneg_left (hT2_j j) (sq_nonneg ((1 - ‖w‖ ^ 2) ^ 2))
          have h3 : ((1 - ‖w‖ ^ 2) ^ 2) ^ 2 * ((∑ i ∈ Finset.univ.erase j, ‖S.P j i j w‖ ^ 2) *
              ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2) =
              ((1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P j i j w‖ ^ 2) *
                ((1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2) := by ring
          rw [h3] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hrow_j (by positivity))
      have hswap : ∑ j : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2 ≤
          2 * (n : ℝ) * α ^ 2 := by
        have hstep1 : ∑ j : Fin n, (1 - ‖w‖ ^ 2) ^ 2 *
            ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2 ≤
            ∑ j : Fin n, ∑ i : Fin n, (1 - ‖w‖ ^ 2) ^ 2 * ‖S.P i j i w‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
            (fun _ _ _ ↦ by positivity)
        rw [Finset.sum_comm] at hstep1
        exact hstep1.trans (sum_sum_one_sub_sq_mul_norm_P_sq_le hS hw)
      have hsq : ((1 - ‖w‖ ^ 2) ^ 2 * euclidNorm T2) ^ 2 ≤ (2 * Real.sqrt n * α ^ 2) ^ 2 := by
        rw [mul_pow, euclidNorm_sq, Finset.mul_sum]
        calc ∑ j : Fin n, ((1 - ‖w‖ ^ 2) ^ 2) ^ 2 * ‖T2 j‖ ^ 2
            ≤ ∑ j : Fin n, 2 * α ^ 2 *
                ((1 - ‖w‖ ^ 2) ^ 2 * ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hT2_j_w j
          _ = 2 * α ^ 2 * ∑ j : Fin n, (1 - ‖w‖ ^ 2) ^ 2 *
                ∑ i ∈ Finset.univ.erase j, ‖S.P i j i w‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * α ^ 2 * (2 * (n : ℝ) * α ^ 2) := mul_le_mul_of_nonneg_left hswap (by positivity)
          _ = (2 * Real.sqrt n * α ^ 2) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      exact (sq_le_sq₀ (mul_nonneg (sq_nonneg _) (euclidNorm_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sq_nonneg α))).mp hsq
    have hquad_eucl : Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 *
        euclidNorm ((1 / ((n : ℂ) - 1)) • (T1 + T2)) ≤
        (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) - 1) * α ^ 2 := by
      have hn1c : ‖(1 : ℂ) / ((n : ℂ) - 1)‖ = 1 / ((n : ℝ) - 1) := by
        have hc : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_div, norm_one, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
      have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      calc Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm ((1 / ((n : ℂ) - 1)) • (T1 + T2))
          = (1 / ((n : ℝ) - 1)) * Real.sqrt n * ((1 - ‖w‖ ^ 2) ^ 2 * euclidNorm (T1 + T2)) := by
            rw [euclidNorm_smul, hn1c]; ring
        _ ≤ (1 / ((n : ℝ) - 1)) * Real.sqrt n *
              ((1 - ‖w‖ ^ 2) ^ 2 * (euclidNorm T1 + euclidNorm T2)) := by
            gcongr; exact euclidNorm_add_le T1 T2
        _ = (1 / ((n : ℝ) - 1)) * Real.sqrt n *
              ((1 - ‖w‖ ^ 2) ^ 2 * euclidNorm T1 + (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm T2) := by ring
        _ ≤ (1 / ((n : ℝ) - 1)) * Real.sqrt n *
              (2 * (n : ℝ) * Real.sqrt n * α ^ 2 + 2 * Real.sqrt n * α ^ 2) := by
            gcongr
        _ = (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) - 1) * α ^ 2 := by
            calc (1 / ((n : ℝ) - 1)) * Real.sqrt n *
                  (2 * (n : ℝ) * Real.sqrt n * α ^ 2 + 2 * Real.sqrt n * α ^ 2)
                = (1 / ((n : ℝ) - 1)) * (Real.sqrt n * Real.sqrt n) *
                    (2 * (n : ℝ) * α ^ 2 + 2 * α ^ 2) := by ring
              _ = (1 / ((n : ℝ) - 1)) * (n : ℝ) * (2 * (n : ℝ) * α ^ 2 + 2 * α ^ 2) := by
                  rw [hsqn]
              _ = (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) - 1) * α ^ 2 := by ring
    rw [hsplit]
    calc Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 *
          euclidNorm (B_lin + (1 / ((n : ℂ) - 1)) • (T1 + T2))
        ≤ Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 *
            (euclidNorm B_lin + euclidNorm ((1 / ((n : ℂ) - 1)) • (T1 + T2))) := by
          gcongr; exact euclidNorm_add_le _ _
      _ = Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 * euclidNorm B_lin +
            Real.sqrt n * (1 - ‖w‖ ^ 2) ^ 2 *
              euclidNorm ((1 / ((n : ℂ) - 1)) • (T1 + T2)) := by ring
      _ ≤ b_t := by dsimp only [b_t]; linarith
  have hcomp := pde_solution_bounds_of_slice_bounds hn2 hS ha_t hb_t hmat hvec hu hu0 hgrad0 hz
  have hγ_nn : 0 ≤ (a_t + Real.sqrt (1 + b_t + a_t ^ 2) - 1) / 2 := by
    have h1 : 1 ≤ Real.sqrt (1 + b_t + a_t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + b_t + a_t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a_t])
    linarith
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have ha_sq : lemma33A n α ^ 2 = (16 / 25 : ℝ) * (n : ℝ) ^ 3 * α ^ 2 := by
    rw [lemma33A_def]
    calc (0.8 * (n : ℝ) * Real.sqrt n * α) ^ 2
        = (0.8 ^ 2 : ℝ) * (n : ℝ) ^ 2 * (Real.sqrt n * Real.sqrt n) * α ^ 2 := by ring
      _ = (0.8 ^ 2 : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) * α ^ 2 := by rw [hsqn]
      _ = (16 / 25 : ℝ) * (n : ℝ) ^ 3 * α ^ 2 := by
          rw [show (0.8 ^ 2 : ℝ) = 16 / 25 by norm_num]; ring
  have hb_eq : lemma33B n α =
      (24 / 5 : ℝ) * (n : ℝ) ^ 2 * α + (16 / 5 : ℝ) * (n : ℝ) ^ 2 * α ^ 2 := by
    rw [lemma33B_def, lemma33A_def]
    calc 2 * (3 + 2 * α) * Real.sqrt n * (0.8 * (n : ℝ) * Real.sqrt n * α)
        = (1.6 * (3 + 2 * α) * (n : ℝ) * α) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (24 / 5 : ℝ) * (n : ℝ) ^ 2 * α + (16 / 5 : ℝ) * (n : ℝ) ^ 2 * α ^ 2 := by
          rw [hsqn]; ring
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hbt1_le : 2 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) - 1) ≤ 6 * (n : ℝ) := by
    rw [div_le_iff₀ hn1_pos]
    have hnum : 2 * Real.sqrt 2 * ((n : ℝ) + 1) ≤ 6 * ((n : ℝ) - 1) := by
      calc 2 * Real.sqrt 2 * ((n : ℝ) + 1) ≤ 2 * (3 / 2) * ((n : ℝ) + 1) := by gcongr
        _ = 3 * (n : ℝ) + 3 := by ring
        _ ≤ 6 * ((n : ℝ) - 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ n)]
  have hbt2_le : (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) - 1) ≤ 4 * (n : ℝ) := by
    rw [div_le_iff₀ hn1_pos]; nlinarith
  let d1_lb : ℝ := (14 / 5 : ℝ) * (n : ℝ) ^ 2
  let d2_lb : ℝ := (16 / 25 : ℝ) * (n : ℝ) ^ 3 + (16 / 5 : ℝ) * (n : ℝ) ^ 2 - 4 * (n : ℝ)
  have hd1_le : d1_lb * α + d2_lb * α ^ 2 ≤ lemma33B n α + lemma33A n α ^ 2 - b_t := by
    rw [hb_eq, ha_sq]; dsimp only [b_t, d1_lb, d2_lb]
    have ht1 : (14 / 5 : ℝ) * (n : ℝ) ^ 2 * α ≤
        ((24 / 5 : ℝ) * (n : ℝ) ^ 2 -
          2 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * α := by
      have hc : (14 / 5 : ℝ) * (n : ℝ) ^ 2 ≤ (24 / 5 : ℝ) * (n : ℝ) ^ 2 -
          2 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right hc hα
    have ht2 : ((16 / 25 : ℝ) * (n : ℝ) ^ 3 + (16 / 5 : ℝ) * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * α ^ 2 ≤
        ((16 / 25 : ℝ) * (n : ℝ) ^ 3 + (16 / 5 : ℝ) * (n : ℝ) ^ 2 -
          (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / ((n : ℝ) - 1)) * α ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg α)
    linarith
  have hd1_nn : 0 ≤ d1_lb := by dsimp [d1_lb]; positivity
  have hd2_nn : 0 ≤ d2_lb := by dsimp [d2_lb]; nlinarith
  have hdiff : 0 ≤ lemma33B n α + lemma33A n α ^ 2 - b_t :=
    le_trans (by positivity) hd1_le
  have hsq_crit : (2 * a_t) ^ 2 * (1 + lemma33B n α + lemma33A n α ^ 2) ≤
      (lemma33B n α + lemma33A n α ^ 2 - b_t) ^ 2 := by
    have hrhs : (d1_lb * α + d2_lb * α ^ 2) ^ 2 ≤ (lemma33B n α + lemma33A n α ^ 2 - b_t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd1_le 2
    have h2at_sq : (2 * a_t) ^ 2 = 8 * (n : ℝ) * α ^ 2 := by
      dsimp only [a_t]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    let m : ℝ := (n : ℝ) - 3
    have hm : 0 ≤ m := by dsimp [m]; linarith
    have hn_eq : (n : ℝ) = m + 3 := by dsimp [m]; ring
    have hid : (d1_lb * α + d2_lb * α ^ 2) ^ 2 -
        (2 * a_t) ^ 2 * (1 + lemma33B n α + lemma33A n α ^ 2) =
        α ^ 2 * (
          ((15276 / 25 : ℝ) + (20968 / 25 : ℝ) * m + (10584 / 25 : ℝ) * m ^ 2 +
            (2352 / 25 : ℝ) * m ^ 3 + (196 / 25 : ℝ) * m ^ 4) +
          α * ((85104 / 125 : ℝ) + (43632 / 25 : ℝ) * m + (34704 / 25 : ℝ) * m ^ 2 +
            (2384 / 5 : ℝ) * m ^ 3 + (1792 / 25 : ℝ) * m ^ 4 + (448 / 125 : ℝ) * m ^ 5) +
          α ^ 2 * ((34704 / 625 : ℝ) + (606048 / 625 : ℝ) * m + (144848 / 125 : ℝ) * m ^ 2 +
            (67328 / 125 : ℝ) * m ^ 3 + (14592 / 125 : ℝ) * m ^ 4 +
            (7168 / 625 : ℝ) * m ^ 5 + (256 / 625 : ℝ) * m ^ 6)) := by
      rw [h2at_sq, hb_eq, ha_sq]; dsimp only [d1_lb, d2_lb]; rw [hn_eq]; ring
    have hnn : 0 ≤ (d1_lb * α + d2_lb * α ^ 2) ^ 2 -
        (2 * a_t) ^ 2 * (1 + lemma33B n α + lemma33A n α ^ 2) := by
      rw [hid]; positivity
    linarith
  exact pde_solution_bounds_mono_gamma hz hγ_nn
    (le_lemma33GammaPrinted_of_sq hα ha_t hb_t hdiff hsq_crit) hcomp

/-- **Literal printed Lemma 3.3 growth and gradient bounds** when `2 ≤ n`: for every canonical
completely integrable Schwarzian PDE system `S` with `polydiskPDEBounded S α` and normalized
solution `u` (`u(0) = 1`, `∇u(0) = 0`),
`‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α` and
`euclidNorm (cGrad u z) ≤
  2 * (1 + 2 * lemma33GammaPrinted n α) / (1 - ‖z‖^2) *
    ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α`
for every `z ∈ polydisk n`, with the literal printed exponent `lemma33GammaPrinted n α` from
`main.tex` line 547 (`2 γ = √(1 + b + a^2) - 1`). -/
theorem lemma33_pde_solution_bounds_printed {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0) {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * lemma33GammaPrinted n α) / (1 - ‖z‖ ^ 2) *
          ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact lemma33_pde_solution_bounds_printed_two hS hu hu0 hgrad0 hz
  · exact lemma33_pde_solution_bounds_printed_ge_three (by omega) hS hu hu0 hgrad0 hz

/-- Specialization of `lemma33_pde_solution_bounds_printed` to the normalized PDE solution
`normalizedPDESol f u₀` associated to `f ∈ polydiskFamily n α` when `2 ≤ n`. -/
theorem lemma33_normalizedPDESol_bounds_printed {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ (polydisk n)) (hu₀0 : u₀ 0 = 1)
    (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    ‖normalizedPDESol f u₀ z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α ∧
      euclidNorm (cGrad (normalizedPDESol f u₀) z) ≤
        2 * (1 + 2 * lemma33GammaPrinted n α) / (1 - ‖z‖ ^ 2) *
          ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33GammaPrinted n α := by
  have hf' := mem_polydiskFamily_iff.mp hf
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  have hspec := normalizedPDESol_spec hf'.1 hf'.2.1 hf'.2.2.1 hu₀ hu₀0 hpow
  exact lemma33_pde_solution_bounds_printed hn hS hspec.1 hspec.2.1 hspec.2.2.1 hz

/-! ### 5. Möbius Left-Invariance and Euclidean-Ball Lemma 3.5 / Theorem 3.6 -/

/-- **Möbius left-invariance of Oda's Schwarzian coefficients** (`main.tex` line 111): if `M` is
an invertible projective Möbius transformation (`IsUnit A.det`), `f` is locally biholomorphic on an
open set `Ω`, and `moebiusLinearForm A 0 (f z) ≠ 0` at `z ∈ Ω`, then
`S^k_{ij}(M ∘ f)(z) = S^k_{ij} f(z)`. -/
theorem schwarzianCoeff_moebiusTransform_comp {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : IsUnit A.det)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (hden : moebiusLinearForm A 0 (f z) ≠ 0) (k i j : Fin n) :
    schwarzianCoeff (moebiusTransform A ∘ f) k i j z = schwarzianCoeff f k i j z := by
  let Ω₂ : Set (Fin n → ℂ) := {w | moebiusLinearForm A 0 w ≠ 0}
  have hL_diff : Differentiable ℂ (moebiusLinearForm A 0) := fun w ↦ by
    rw [funext (moebiusLinearForm_def A 0)]
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun m _ ↦
      (differentiableAt_const _).mul (differentiableAt_apply m w))
  have hΩ₂_open : IsOpen Ω₂ :=
    hL_diff.continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl
  let Ω₁ : Set (Fin n → ℂ) := Ω ∩ f ⁻¹' Ω₂
  have hΩ₁_open : IsOpen Ω₁ := hf.1.continuousOn.isOpen_inter_preimage hΩ hΩ₂_open
  obtain ⟨hM_bih, hM_S0⟩ := schwarzianCoeff_moebiusTransform_eq_zero hA
  have hf_sub : IsLocallyBiholomorphicOn f Ω₁ := by
    rw [isLocallyBiholomorphicOn_iff] at hf ⊢
    exact ⟨hf.1.mono Set.inter_subset_left, fun w hw ↦ hf.2 w hw.1⟩
  have hcomp := schwarzianCoeff_comp hΩ₁_open hΩ₂_open hM_bih hf_sub Set.inter_subset_right
    ⟨hz, hden⟩ k i j
  rw [hcomp]
  have hzero : ∀ r l m, schwarzianCoeff (moebiusTransform A) r l m (f z) = 0 := fun r l m ↦
    hM_S0 (f z) hden r l m
  simp [hzero]

/-- **Euclidean-ball formulation of Lemma 3.5**: when `2 ≤ n` and `0 ≤ α`, every mapping
`g ∈ normalizedPolydiskFamily n α` is holomorphic and locally biholomorphic on the open Euclidean
ball `{z | euclidNorm z < holomorphicRadius n α}` (contained in
`polydiskR n (holomorphicRadius n α)`). -/
theorem lemma35_normalizedPolydiskFamily_holomorphic_euclidBall {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {g : (Fin n → ℂ) → (Fin n → ℂ)} (hg : g ∈ normalizedPolydiskFamily n α) :
    DifferentiableOn ℂ g {z : Fin n → ℂ | euclidNorm z < holomorphicRadius n α} ∧
      IsLocallyBiholomorphicOn g {z : Fin n → ℂ | euclidNorm z < holomorphicRadius n α} := by
  obtain ⟨f, hf, rfl⟩ := mem_normalizedPolydiskFamily_iff.mp hg
  obtain ⟨hdiff, hbih, _⟩ := lemma35_normalizedMap_holomorphic_and_biholomorphic hn hf
  have hsub : {z : Fin n → ℂ | euclidNorm z < holomorphicRadius n α} ⊆
      polydiskR n (holomorphicRadius n α) := fun z hz ↦ by
    rw [polydiskR_def, mem_ball_zero_iff]
    exact lt_of_le_of_lt (norm_le_euclidNorm z) hz
  rw [isLocallyBiholomorphicOn_iff] at hbih ⊢
  exact ⟨hdiff.mono hsub, ⟨hbih.1.mono hsub, fun z hz ↦ hbih.2 z (hsub hz)⟩⟩

/-- **Euclidean-ball formulation of Theorem 3.6** for `𝓕_{α,0}`: when `2 ≤ n` and `0 ≤ α`, for
every `g ∈ normalizedPolydiskFamily n α`, the image `g '' polydiskR n (holomorphicRadius n α)`
(contained in the regular locus of `g` inside `polydisk n`) covers
`{w | euclidNorm w < coveringRadius n α}`. -/
theorem theorem36_normalizedPolydiskFamily_covers_euclidBall {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : 0 ≤ α) {g : (Fin n → ℂ) → (Fin n → ℂ)} (hg : g ∈ normalizedPolydiskFamily n α) :
    {w : Fin n → ℂ | euclidNorm w < coveringRadius n α} ⊆
        g '' polydiskR n (holomorphicRadius n α) ∧
      {w : Fin n → ℂ | euclidNorm w < coveringRadius n α} ⊆ g '' polydisk n := by
  obtain ⟨f, hf, rfl⟩ := mem_normalizedPolydiskFamily_iff.mp hg
  have hcov := (theorem36_finite_order_and_covering hn hα).2.1 f hf
  have hr_ioc := holomorphicRadius_mem_Ioc (n := n) hα
  have hsub : polydiskR n (holomorphicRadius n α) ⊆ polydisk n :=
    polydiskR_subset_polydisk (hr_ioc.2.trans (by norm_num))
  exact ⟨hcov, hcov.trans (Set.image_mono hsub)⟩

end Papers.arxiv_2208_06934

end

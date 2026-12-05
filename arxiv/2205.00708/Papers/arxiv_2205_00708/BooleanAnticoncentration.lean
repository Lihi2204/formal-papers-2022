module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Papers.arxiv_2205_00708.BooleanPolynomials
public import Papers.arxiv_2205_00708.BooleanSliceMoments
public import Papers.arxiv_2205_00708.BooleanSliceVariance
public import Papers.arxiv_2205_00708.Defs


/-!
# Section 3.3 & 12.3: Boolean Polynomial Anticoncentration (Theorem `t3.2`, Remark `r3.3`, `e3.19`)

Completes the formalization of Theorem `t3.2` (`\label{e3.17}`) for homogeneous multilinear
boolean polynomials on the uniform slice `\binom{[n]}{k}` in both real and `ENNReal` forms
(incorporating Footnote 8's `1 / 0 = ∞` convention), proves the i.i.d. Bernoulli variance identity
in Remark `r3.3`, proves the linear-rate anticoncentration consequence `\label{e3.19}`, and
provides a joint non-vacuity witness, using standard Lean axioms only.

## Main declarations

- `boolPoly_slice_levyConcentration_le`: real-valued Theorem `t3.2` (`\label{e3.17}`) under
  `0 < ‖a‖₁` and `0 < σ`.
- `boolPoly_slice_levyConcentration_le_ennreal`: verbatim `ENNReal` Theorem `t3.2` (`\label{e3.17}`)
  under `0 < ε` with Footnote 8 (`1 / 0 = ∞`) and no extra non-degeneracy hypotheses.
- `counterexample_t3_2_zero_seminorm1_real`: witnesses that real-valued division (`1 / 0 = 0`)
  fails at `a = 0` without Footnote 8 or `0 < ‖a‖₁`.
- `boolPoly_levyConcentration_linear_rate`: linear anticoncentration regime `\label{e3.19}`.
- `exists_boolPoly_anticoncentration_witness`: joint non-vacuity witness for Theorem `t3.2`.

## Source correspondence

- `Tensors-v3.tex`: `\label{t3.2}`, `\label{e3.17}`, `\label{r3.3}`,
  `\label{e3.19}`, `\label{subsec12.3}` (`\label{e12.50}`–`\label{e12.52}`).
-/

public section

namespace Papers.arxiv_2205_00708

open MeasureTheory ProbabilityTheory

/-! ## Theorem `t3.2` (`e3.17`) in Real and `ENNReal` Forms, plus Real-Division Witness -/

section TheoremT32

/-- Real-valued Lévy concentration bound (`\label{e3.17}` in Theorem `t3.2`) under the
non-degeneracy assumptions `0 < ‖a‖₁` and `0 < σ` (covering both regimes for `δ₁`). -/
theorem boolPoly_slice_levyConcentration_le {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) (ha1 : 0 < boolPolySeminorm n d 1 a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hσ_pos : 0 < Real.sqrt
      (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let σ : ℝ := Real.sqrt
      (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k))
    levyConcentrationIcc
        ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε ≤
      ε / (Real.sqrt (2 * Real.pi) * σ) +
      16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
      12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
        (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) +
      2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
          boolPolySeminorm n d 1 a ^ 3) *
        (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
          a F| ^ 3) +
      16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
          boolPolySeminorm n d 1 a) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a := by
  intro p σ
  obtain ⟨_, hk_le_n, h2d, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  by_cases hkap_del : (tensorKappa d / (n : ℝ)) ^ (1 / 2 : ℝ) ≤
      tensorDelta (regime_p_bounds hd hn hk_low hk_high).2.2.1 1 hd
        (sliceBoolMeasure n k) (sliceTensor n k d)
  · exact boolPoly_levy_main_regime hd hn hk_low hk_high a ha1 hε hσ_pos hkap_del
  · push Not at hkap_del
    have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
      isProbabilityMeasure_sliceBoolMeasure hk_le_n
    have hmap_prob : IsProbabilityMeasure
        ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr hprob
    have hL_le_one : levyConcentrationIcc
        ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε ≤ 1 :=
      levyConcentrationIcc_le_one _ ε
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
    have hδ₁_low : (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤
        tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) :=
      slice_tensorDelta_one_ge hd hn hk_low hk_high
    have hlt : (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤
        (tensorKappa d / (n : ℝ)) ^ (1 / 2 : ℝ) := hδ₁_low.trans hkap_del.le
    have hpow32 := Real.rpow_le_rpow (by positivity) hlt (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hp_exp : (p ^ (2 * d - 1)) ^ (3 / 2 : ℝ) = p ^ (3 * d) / p ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        eq_div_iff (Real.rpow_pos_of_pos hp_pos _).ne', ← Real.rpow_add hp_pos,
        ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hrhs_exp : ((tensorKappa d / (n : ℝ)) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        tensorKappa d ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by positivity), Real.div_rpow hkap_pos.le hn_pos.le]
      norm_num
    rw [Real.mul_rpow (by positivity) h1p_pos.le, Real.mul_rpow (by norm_num) (by positivity),
      hp_exp, hrhs_exp] at hpow32
    have hkap_n_le : tensorKappa d ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 8 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · have hk1 : tensorKappa 1 = 720 := by
          rw [tensorKappa_def]; norm_num [Nat.factorial]
        have hn16 : (4 * tensorKappa 1) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (4 * tensorKappa 1) ^ (1 / 2 : ℝ) =
              ((4 * tensorKappa 1) ^ (2 * 1 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rw [h1]; exact Real.rpow_le_rpow (by positivity) hn (by norm_num)
        have h720 : (720 : ℝ) ^ (1 / 4 : ℝ) ≤ 16 := by
          have h1 : (16 : ℝ) = (65536 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [h1]; exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        calc tensorKappa 1 ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)
            ≤ tensorKappa 1 ^ (3 / 4 : ℝ) / (4 * tensorKappa 1) ^ (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hn16
          _ = tensorKappa 1 ^ (1 / 4 : ℝ) / 2 := by
              rw [Real.mul_rpow (by norm_num) hkap_pos.le,
                show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
                  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
                    Real.sqrt_sq (by norm_num)],
                show tensorKappa 1 ^ (3 / 4 : ℝ) =
                  tensorKappa 1 ^ (1 / 4 : ℝ) * tensorKappa 1 ^ (1 / 2 : ℝ) by
                  rw [← Real.rpow_add hkap_pos]; norm_num]
              field_simp [(Real.rpow_pos_of_pos hkap_pos _).ne']
          _ ≤ 16 / 2 := by rw [hk1]; linarith
          _ = 8 := by norm_num
      · have hn4 : (4 * tensorKappa d) ^ (4 : ℕ) ≤ (n : ℝ) := by
          have hk_ge := tensorKappa_ge d hd
          have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
          exact (pow_le_pow_right₀ (by linarith) (by omega : 4 ≤ 2 * d)).trans hn
        have hn14 : 4 * tensorKappa d ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : 4 * tensorKappa d = ((4 * tensorKappa d) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rw [h1]; exact Real.rpow_le_rpow (by positivity) hn4 (by norm_num)
        have hkap34 : tensorKappa d ^ (3 / 4 : ℝ) ≤ tensorKappa d := by
          have hk_ge := tensorKappa_ge d hd
          have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
          conv_rhs => rw [← Real.rpow_one (tensorKappa d)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc tensorKappa d ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)
            ≤ tensorKappa d / (4 * tensorKappa d) :=
              div_le_div₀ (by positivity) hkap34 (by positivity) hn14
          _ = 1 / 4 := by field_simp [hkap_pos.ne']
          _ ≤ 8 := by norm_num
    have hn_split : (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
    have hprod_le : (p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) *
        Real.sqrt (n : ℝ) ≤ 16 := by
      have h910 : (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : (9 / 10 : ℝ) ^ 2 ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        linarith [show (9 / 10 : ℝ) ^ 2 = 81 / 100 by norm_num]
      have hmul := mul_le_mul_of_nonneg_right hpow32 (Real.sqrt_nonneg (n : ℝ))
      have hcancel : tensorKappa d ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (n : ℝ) =
          tensorKappa d ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hn_split]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne',
          (Real.sqrt_pos.mpr hn_pos).ne']
      rw [hcancel] at hmul
      have h1 : (1 / 2 : ℝ) *
          ((p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) * Real.sqrt (n : ℝ)) ≤ 8 := by
        calc (1 / 2 : ℝ) *
              ((p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) * Real.sqrt (n : ℝ))
            ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) *
              ((p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h910 (by positivity)
          _ = (9 / 10 : ℝ) ^ (3 / 2 : ℝ) * (p ^ (3 * d) / p ^ (3 / 2 : ℝ)) *
                (1 - p) ^ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) := by ring
          _ ≤ tensorKappa d ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := hmul
          _ ≤ 8 := hkap_n_le
      linarith
    -- Apply Hölder (`sum_sq_cube_le_card_mul_sum_cube_sq`) to lower-bound the ℓ³ sum
    let S₃ : ℝ := ∑ j : Fin n,
      |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3
    have hS3_nn : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
    have hS3_ge : boolPolySeminorm n d 1 a ^ 3 / Real.sqrt (n : ℝ) ≤ S₃ := by
      have hholder := sum_sq_cube_le_card_mul_sum_cube_sq (Finset.univ : Finset (Fin n))
        (fun j ↦ ∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F)
      rw [← boolPolySeminorm_one_sq_eq, Finset.card_univ, Fintype.card_fin] at hholder
      have hsq : (boolPolySeminorm n d 1 a ^ 3) ^ 2 ≤ (Real.sqrt (n : ℝ) * S₃) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le, ← pow_mul, mul_comm 3 2, pow_mul]
        exact hholder
      have hle := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hS3_nn)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), mul_comm]
      exact hle
    have hT4_ge_one : 1 ≤
        2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
          boolPolySeminorm n d 1 a ^ 3) * S₃ := by
      have hcoeff_ge : 1 ≤ 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ)) /
          Real.sqrt (n : ℝ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos), one_mul,
          le_div_iff₀ (mul_pos (pow_pos hp_pos _) (Real.rpow_pos_of_pos h1p_pos _))]
        have hrew : Real.sqrt (n : ℝ) * (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ)) =
            ((p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) * Real.sqrt (n : ℝ)) *
              p ^ (3 / 2 : ℝ) := by
          have hp32_ne : p ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos (3 / 2 : ℝ)).ne'
          field_simp [hp32_ne]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (hprod_le.trans (by norm_num)) (by positivity)
      calc (1 : ℝ)
          ≤ 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ)) /
              Real.sqrt (n : ℝ) := hcoeff_ge
        _ = 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
              boolPolySeminorm n d 1 a ^ 3) * (boolPolySeminorm n d 1 a ^ 3 / Real.sqrt (n : ℝ))
                := by
            field_simp [(pow_pos hp_pos _).ne', (Real.rpow_pos_of_pos h1p_pos _).ne',
              (pow_pos ha1 3).ne', (Real.sqrt_pos.mpr hn_pos).ne']
        _ ≤ 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
              boolPolySeminorm n d 1 a ^ 3) * S₃ :=
            mul_le_mul_of_nonneg_left hS3_ge (by positivity)
    have hT1_nn : 0 ≤ ε / (Real.sqrt (2 * Real.pi) * σ) := by positivity
    have hT2_nn : 0 ≤ 16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by positivity
    have hT3_nn : 0 ≤ 12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
        (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) := by positivity
    have hT5_nn : 0 ≤ 16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
          boolPolySeminorm n d 1 a) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (boolPolySeminorm_nonneg n d s a))
    linarith

/-- Verbatim `ENNReal` statement of Theorem `t3.2` (`\label{e3.17}`), faithfully incorporating
Footnote 8's convention `1 / 0 = ∞` with no extra non-degeneracy hypotheses on `a` or `σ`. -/
theorem boolPoly_slice_levyConcentration_le_ennreal {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let σ : ℝ := Real.sqrt
      (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k))
    ENNReal.ofReal (levyConcentrationIcc
        ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε) ≤
      ENNReal.ofReal ε / ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ) +
      ENNReal.ofReal (16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ))) +
      ENNReal.ofReal (12 * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))) /
        ENNReal.ofReal ((1 - p) * boolPolySeminorm n d 1 a ^ 2) +
      ENNReal.ofReal (2 ^ 39 * p ^ (3 / 2 : ℝ) *
        (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
          a F| ^ 3)) /
        ENNReal.ofReal (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) * boolPolySeminorm n d 1 a ^ 3) +
      ENNReal.ofReal (16 * tensorKappa d * p ^ (1 / 2 : ℝ) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a) /
        ENNReal.ofReal (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) := by
  intro p σ
  obtain ⟨_, hk_le_n, _, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  by_cases hσ_pos : 0 < σ
  · by_cases ha1 : 0 < boolPolySeminorm n d 1 a
    · have hreal := boolPoly_slice_levyConcentration_le hd hn hk_low hk_high a ha1 hε.le hσ_pos
      have h1 : ENNReal.ofReal (ε / (Real.sqrt (2 * Real.pi) * σ)) =
          ENNReal.ofReal ε / ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ) :=
        ENNReal.ofReal_div_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ_pos)
      have h3 : ENNReal.ofReal (12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
            (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))) =
          ENNReal.ofReal (12 * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))) /
            ENNReal.ofReal ((1 - p) * boolPolySeminorm n d 1 a ^ 2) := by
        rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity)]
      have h4 : ENNReal.ofReal (2 ^ 39 * p ^ (3 / 2 : ℝ) /
            (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) * boolPolySeminorm n d 1 a ^ 3) *
            (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
              a F| ^ 3)) =
          ENNReal.ofReal (2 ^ 39 * p ^ (3 / 2 : ℝ) *
            (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
              a F| ^ 3)) /
            ENNReal.ofReal (p ^ (3 * d) * (1 -
              p) ^ (3 / 2 : ℝ) * boolPolySeminorm n d 1 a ^ 3) := by
        rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity)]
      have h5 : ENNReal.ofReal (16 * tensorKappa d * p ^ (1 / 2 : ℝ) /
            (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) *
            ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
              boolPolySeminorm n d s a) =
          ENNReal.ofReal (16 * tensorKappa d * p ^ (1 / 2 : ℝ) *
            ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
              boolPolySeminorm n d s a) /
            ENNReal.ofReal (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) := by
        rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity)]
      have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a :=
        Finset.sum_nonneg fun s _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (boolPolySeminorm_nonneg n d s a)
      have hS3_nn : 0 ≤ ∑ j : Fin n,
          |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3 :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
      calc ENNReal.ofReal (levyConcentrationIcc
              ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε)
          ≤ ENNReal.ofReal (ε / (Real.sqrt (2 * Real.pi) * σ) +
              16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
              12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
                (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) +
              2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
                  boolPolySeminorm n d 1 a ^ 3) *
                (∑ j : Fin n,
                  |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
                    a F| ^ 3) +
              16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
                  boolPolySeminorm n d 1 a) *
                ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
                  boolPolySeminorm n d s a) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ε / ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ) +
            ENNReal.ofReal (16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ))) +
            ENNReal.ofReal (12 * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))) /
              ENNReal.ofReal ((1 - p) * boolPolySeminorm n d 1 a ^ 2) +
            ENNReal.ofReal (2 ^ 39 * p ^ (3 / 2 : ℝ) *
              (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
                a F| ^ 3)) /
              ENNReal.ofReal (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) * boolPolySeminorm n d 1 a ^ 3) +
            ENNReal.ofReal (16 * tensorKappa d * p ^ (1 / 2 : ℝ) *
              ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
                boolPolySeminorm n d s a) /
              ENNReal.ofReal (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) := by
            rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hsum_nn),
              ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hS3_nn),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              h1, h3, h4, h5]
    · -- `0 < σ` and `‖a‖₁ = 0`: `a` cannot vanish on all `d`-subsets, so `d ≥ 2` and `‖a‖_d > 0`
      have ha1_eq : boolPolySeminorm n d 1 a = 0 :=
        le_antisymm (not_lt.mp ha1) (boolPolySeminorm_nonneg n d 1 a)
      have hex_nz : ∃ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F ≠ 0 := by
        by_contra hall
        push Not at hall
        have hzero : (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) = 0 := by
          funext ξ
          rw [boolPolyEval_def]
          exact Finset.sum_eq_zero fun F hF ↦ by rw [hall F hF, zero_mul]
        have hσ0 : σ = 0 := by dsimp only [σ]; rw [hzero, variance_zero, Real.sqrt_zero]
        linarith
      rcases eq_or_lt_of_le hd with rfl | hd2
      · obtain ⟨F, hF, hFa⟩ := hex_nz
        rw [Finset.mem_powersetCard] at hF
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hF.2
        have hsum0 : ∑ i : Fin n,
            (∑ G ∈ ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (i ∈ ·), a G) ^ 2 =
            0 := by
          rw [← boolPolySeminorm_one_sq_eq, ha1_eq, zero_pow (by norm_num)]
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum0 j
          (Finset.mem_univ j)
        have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (j ∈ ·) = {{j}} := by
          ext G; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hGc, hjG⟩ ↦ by
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hGc
            rw [Finset.mem_singleton.mp hjG], fun hG ↦ by rw [hG]; simp⟩
        rw [hfilt, Finset.sum_singleton] at hj0
        exact (hFa (sq_eq_zero_iff.mp hj0)).elim
      · have hd_ge2 : 2 ≤ d := hd2
        have had_pos : 0 < boolPolySeminorm n d d a := by
          obtain ⟨F, hF, hFa⟩ := hex_nz
          have hsq_pos : 0 < boolPolySeminorm n d d a ^ 2 := by
            rw [boolPolySeminorm_sq]
            have hterm : 0 < (∑ G ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter
                (F ⊆ ·), a G) ^ 2 := by
              have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard d).filter (F ⊆ ·) =
                  {F} := by
                ext G; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and, Finset.mem_singleton]
                exact ⟨fun ⟨hGc, hFG⟩ ↦ (Finset.eq_of_subset_of_card_le hFG
                  (by rw [(Finset.mem_powersetCard.mp hF).2, hGc])).symm,
                  fun hG ↦ by rw [hG]; exact ⟨(Finset.mem_powersetCard.mp hF).2, subset_rfl⟩⟩
              rw [hfilt, Finset.sum_singleton]
              exact sq_pos_of_ne_zero hFa
            exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨F, hF, hterm⟩
          exact lt_of_le_of_ne (boolPolySeminorm_nonneg n d d a) fun h0 ↦ by
            rw [← h0, zero_pow (by norm_num)] at hsq_pos; exact lt_irrefl _ hsq_pos
        have hsum_pos : 0 < ∑ s ∈ Finset.Icc 2 d,
            Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) * boolPolySeminorm n d s a := by
          refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (Real.sqrt_nonneg _)
            (boolPolySeminorm_nonneg n d s a)) ⟨d, Finset.mem_Icc.mpr ⟨hd_ge2, le_rfl⟩, ?_⟩
          have hsqrt_pos : 0 < Real.sqrt (p ^ (2 * d - d) * (1 - p) ^ d) :=
            Real.sqrt_pos.mpr (mul_pos (pow_pos hp_pos _) (pow_pos h1p_pos _))
          exact mul_pos hsqrt_pos had_pos
        have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
        have hnum_pos : 0 < 16 * tensorKappa d * p ^ (1 / 2 : ℝ) *
            ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
              boolPolySeminorm n d s a := by positivity
        have hT5_top :
            ENNReal.ofReal (16 * tensorKappa d * p ^ (1 / 2 : ℝ) *
              ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
                boolPolySeminorm n d s a) /
              ENNReal.ofReal (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) = ⊤ := by
          rw [ha1_eq, mul_zero, ENNReal.ofReal_zero]
          exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnum_pos).ne'
        rw [hT5_top, add_top]; exact le_top
  · -- `σ = 0`: the first term `ENNReal.ofReal ε / 0 = ⊤`
    have hσ0 : σ = 0 := le_antisymm (not_lt.mp hσ_pos) (Real.sqrt_nonneg _)
    have hT1_top : ENNReal.ofReal ε / ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ) = ⊤ := by
      rw [hσ0, mul_zero, ENNReal.ofReal_zero]
      exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr hε).ne'
    rw [hT1_top, top_add, top_add, top_add, top_add]; exact le_top

/-- Case-1 real-division witness: in `ℝ` (where `x / 0 = 0`), the bound `\label{e3.17}` fails at
`a = 0` without Footnote 8's `1 / 0 = ∞` convention (or the non-degeneracy hypotheses `0 < ‖a‖₁`,
`0 < σ`). -/
theorem counterexample_t3_2_zero_seminorm1_real :
    ∃ (n k d : ℕ) (a : Finset (Fin n) → ℝ) (ε : ℝ),
      1 ≤ d ∧ ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ) ∧
      2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ∧
      0 < ε ∧
      let p : ℝ := (k : ℝ) / (n : ℝ)
      let σ : ℝ := Real.sqrt
        (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k))
      let t₁ := ε / (Real.sqrt (2 * Real.pi) * σ)
      let t₂ := 16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ))
      let t₃ := 12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
        (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))
      let t₄ := 2 ^ 39 * p ^ (3 / 2 : ℝ) /
        (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) * boolPolySeminorm n d 1 a ^ 3) *
        (∑ j : Fin n,
          |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3)
      let t₅ := 16 * tensorKappa d * p ^ (1 / 2 : ℝ) /
        (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) * boolPolySeminorm n d s a
      t₁ + t₂ + t₃ + t₄ + t₅ <
        levyConcentrationIcc
          ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε := by
  let m : ℕ := 64 * 720
  refine ⟨2 * m ^ 2, m ^ 2, 1, fun _ ↦ 0, 1, le_rfl, ?_, ?_, ?_, zero_lt_one, ?_⟩
  · rw [tensorKappa_def]; norm_num [m, Nat.factorial]
  · have hkap : tensorKappa 1 = 720 := by rw [tensorKappa_def]; norm_num [Nat.factorial]
    rw [hkap, Nat.cast_one, show (1 : ℝ) - 1 / (2 * 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (2 * (m : ℝ) ^ 2) ≤ 2 * (m : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
    have hm : (m : ℝ) = 64 * 720 := by norm_num [m]
    push_cast; nlinarith
  · have hkap : tensorKappa 1 = 720 := by rw [tensorKappa_def]; norm_num [Nat.factorial]
    rw [hkap, Nat.cast_one, show (1 : ℝ) - 1 / (2 * 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (2 * (m : ℝ) ^ 2) ≤ 2 * (m : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
    have hm : (m : ℝ) = 64 * 720 := by norm_num [m]
    push_cast; nlinarith
  · intro p σ t₁ t₂ t₃ t₄ t₅
    dsimp only [t₁, t₂, t₃, t₄, t₅]
    have hprob : IsProbabilityMeasure (sliceBoolMeasure (2 * m ^ 2) (m ^ 2)) :=
      isProbabilityMeasure_sliceBoolMeasure (by omega)
    have hpoly0 : (fun ξ : Fin (2 * m ^ 2) → Bool ↦
        boolPolyEval 1 (fun _ ↦ 0) (boolToZeroOne ξ)) = 0 := by
      funext ξ; rw [boolPolyEval_def]; simp
    have hσ0 : σ = 0 := by dsimp only [σ]; rw [hpoly0, variance_zero, Real.sqrt_zero]
    have ha1_0 : boolPolySeminorm (2 * m ^ 2) 1 1 (fun _ ↦ 0) = 0 := by
      rw [boolPolySeminorm_def]; simp
    have hlevy1 : levyConcentrationIcc
        ((sliceBoolMeasure (2 * m ^ 2) (m ^ 2)).map
          (fun ξ ↦ boolPolyEval 1 (fun _ ↦ 0) (boolToZeroOne ξ))) 1 = 1 := by
      rw [hpoly0, show (0 : (Fin (2 * m ^ 2) → Bool) → ℝ) = fun _ ↦ 0 by rfl,
        Measure.map_const, measure_univ, one_smul]
      exact levyConcentrationIcc_dirac_of_nonneg 0 (by norm_num)
    rw [hσ0, ha1_0, hlevy1]
    simp only [mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_add, add_zero]
    have hp_eq : p = 1 / 2 := by
      dsimp only [p]; push_cast
      have hm_ne : (m : ℝ) ≠ 0 := by norm_num [m]
      field_simp [hm_ne]
    have hkap : tensorKappa 1 = 720 := by rw [tensorKappa_def]; norm_num [Nat.factorial]
    rw [hp_eq, hkap]
    have hsqrt_n : (m : ℝ) ≤ Real.sqrt ((2 * m ^ 2 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; push_cast; nlinarith
    have hsqrt_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hden_ge : (1 / 2 : ℝ) * (m : ℝ) ≤
        Real.sqrt (1 / 2 : ℝ) * Real.sqrt ((2 * m ^ 2 : ℕ) : ℝ) :=
      mul_le_mul hsqrt_half hsqrt_n (by positivity) (by positivity)
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) * (m : ℝ) := by norm_num [m]
    calc 16 * 720 / Real.sqrt (1 / 2 : ℝ) * (1 / Real.sqrt ((2 * m ^ 2 : ℕ) : ℝ))
        = (16 * 720 : ℝ) / (Real.sqrt (1 / 2 : ℝ) * Real.sqrt ((2 * m ^ 2 : ℕ) : ℝ)) := by ring
      _ ≤ (16 * 720 : ℝ) / ((1 / 2 : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
      _ < 1 := by norm_num [m]

end TheoremT32

/-! ## Linear-Rate Anticoncentration Regime (`e3.19`) -/

section LinearRate

private lemma linear_rate_Md_ge (d : ℕ) (hd : 1 ≤ d) :
    240 * (d : ℝ) ^ 2 ≤ 4 * (12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d) := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ d := by
    calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (10 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h20 : (20 : ℝ) ≤ (2 : ℝ) ^ d * (10 : ℝ) ^ d := by nlinarith
  nlinarith [sq_nonneg (d : ℝ)]

private lemma linear_rate_seminorm_one_ge {n k d : ℕ} (hd : 1 ≤ d)
    (hn_4k : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (hn_80M : 80 * (12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d) ≤ (n : ℝ))
    (hp_lo : (1 / 10 : ℝ) ≤ (k : ℝ) / (n : ℝ))
    (hp_hi : (k : ℝ) / (n : ℝ) ≤ 9 / 10)
    {ε c_d : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hc_pos : 0 < c_d)
    (hc_le_M : c_d ≤ 1 / (4 * (12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d)))
    (a : Finset (Fin n) → ℝ)
    (hvar1 : variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k) = 1)
    (hnorm0 : boolPolySeminorm n d 0 a ^ 2 / (n : ℝ) ≤ c_d * ε)
    (hnorms : ∀ s ∈ Finset.Icc 2 d, boolPolySeminorm n d s a ≤ c_d * ε) :
    (1 / 2 : ℝ) ≤ boolPolySeminorm n d 1 a ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set Md : ℝ := 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d
  have hMd_pos : 0 < Md := by positivity
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have h1p_lo : (1 / 10 : ℝ) ≤ 1 - p := by linarith
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hvar_approx := boolPoly_slice_variance_sub_le hd hn_4k hk_low hk_high a
  dsimp only at hvar_approx
  rw [hvar1] at hvar_approx
  change |1 - ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2| ≤
      12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) +
      12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) * (1 / (n : ℝ)) at hvar_approx
  have h1p_d : (1 / 10 : ℝ) ^ d ≤ (1 - p) ^ d := pow_le_pow_left₀ (by norm_num) h1p_lo d
  have hcoeff1 : 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d ≤ Md := by
    calc 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d
        ≤ 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 / 10 : ℝ) ^ d :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h1p_d
      _ = Md := by dsimp only [Md]; rw [one_div, inv_pow, div_inv_eq_mul]
  have hcoeff2 : 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) ≤ 10 * Md := by
    have hden : (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ d ≤ p * (1 - p) ^ d :=
      mul_le_mul hp_lo h1p_d (by positivity) hp_pos.le
    calc 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d)
        ≤ 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / ((1 / 10 : ℝ) * (1 / 10 : ℝ) ^ d) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 10 * Md := by
          dsimp only [Md]
          rw [div_eq_mul_inv, mul_inv, one_div, inv_pow, inv_inv, inv_inv]; ring
  have herr1 : 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d *
      (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) ≤ 1 / 8 := by
    calc 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (1 - p) ^ d * (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))
        ≤ Md * (c_d * ε) := mul_le_mul hcoeff1 hnorm0 (by positivity) hMd_pos.le
      _ ≤ Md * (1 / (4 * Md) * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc_le_M hε_half hε.le (by positivity)) hMd_pos.le
      _ = 1 / 8 := by field_simp [hMd_pos.ne']; ring
  have herr2 : 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) * (1 / (n : ℝ)) ≤ 1 / 8 := by
    calc 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d) * (1 / (n : ℝ))
        ≤ (10 * Md) * (1 / (80 * Md)) :=
          mul_le_mul hcoeff2 (one_div_le_one_div_of_le (by positivity) hn_80M) (by positivity)
            (by positivity)
      _ = 1 / 8 := by field_simp [hMd_pos.ne']; ring
  have hV_ge : (3 / 4 : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2 := by
    linarith [(abs_le.mp hvar_approx).2]
  have hV_split :
      (∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2) =
        p ^ (2 * d - 1) * (1 - p) * boolPolySeminorm n d 1 a ^ 2 +
        ∑ s ∈ Finset.Icc 2 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2 := by
    have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 d) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    have hunion : ({1} : Finset ℕ) ∪ Finset.Icc 2 d = Finset.Icc 1 d := by
      ext s; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton, pow_one]
  have hMd_ge : 60 * (d : ℝ) ≤ Md := by
    have h4 := linear_rate_Md_ge d hd
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    linarith
  have htail_le :
      (∑ s ∈ Finset.Icc 2 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2) ≤
        1 / 4 := by
    have hterm : ∀ s ∈ Finset.Icc 2 d,
        p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2 ≤ (c_d * ε) ^ 2 :=
      fun s hs ↦ by
        have hp_le : p ^ (2 * d - s) * (1 - p) ^ s ≤ 1 :=
          (mul_le_mul (pow_le_one₀ hp_pos.le (by linarith))
            (pow_le_one₀ h1p_pos.le (by linarith)) (by positivity) zero_le_one).trans_eq (mul_one 1)
        have hsq : boolPolySeminorm n d s a ^ 2 ≤ (c_d * ε) ^ 2 :=
          pow_le_pow_left₀ (boolPolySeminorm_nonneg n d s a) (hnorms s hs) 2
        calc p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2
            ≤ 1 * (c_d * ε) ^ 2 := mul_le_mul hp_le hsq (sq_nonneg _) zero_le_one
          _ = (c_d * ε) ^ 2 := one_mul _
    have hcard : ((Finset.Icc 2 d).card : ℝ) ≤ (d : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : d + 1 - 2 ≤ d)
    have hce : (c_d * ε) ^ 2 ≤ (1 / (4 * Md) * (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hc_le_M hε_half hε.le (by positivity)) 2
    have hden : 4 * (d : ℝ) ≤ 64 * Md ^ 2 := by
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [hMd_ge, hd_r]
    calc ∑ s ∈ Finset.Icc 2 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2
        ≤ ∑ _s ∈ Finset.Icc 2 d, (c_d * ε) ^ 2 := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 d).card : ℝ) * (c_d * ε) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (1 / (4 * Md) * (1 / 2)) ^ 2 := mul_le_mul hcard hce (sq_nonneg _) hd_pos.le
      _ = (d : ℝ) / (64 * Md ^ 2) := by ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hprod_ge : (1 / 2 : ℝ) ≤ p ^ (2 * d - 1) * (1 - p) * boolPolySeminorm n d 1 a ^ 2 := by
    linarith [hV_ge, hV_split, htail_le]
  have hp_le : p ^ (2 * d - 1) * (1 - p) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hp_pos.le (by linarith)) (by linarith : 1 - p ≤ 1)
      h1p_pos.le zero_le_one).trans_eq (mul_one 1)
  nlinarith [sq_nonneg (boolPolySeminorm n d 1 a)]

private lemma linear_rate_terms_le {n k d : ℕ} (hd : 1 ≤ d)
    {ε c_d : ℝ} (hε : 0 < ε) (hc_pos : 0 < c_d)
    (hn_eps : (64 * tensorKappa d / ε) ^ 2 ≤ (n : ℝ))
    (hp_lo : (1 / 10 : ℝ) ≤ (k : ℝ) / (n : ℝ))
    (hp_hi : (k : ℝ) / (n : ℝ) ≤ 9 / 10)
    (hc_le_M : c_d ≤ 1 / (4 * (12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d)))
    (hc4 : c_d ≤ 1 / (2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d)))
    (hc5 : c_d ≤ 1 / (128 * tensorKappa d * (d : ℝ) * (10 : ℝ) ^ d))
    (a : Finset (Fin n) → ℝ)
    (ha1_sq_ge : (1 / 2 : ℝ) ≤ boolPolySeminorm n d 1 a ^ 2)
    (hS3 : (∑ j : Fin n,
      |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3) ≤ c_d * ε)
    (hnorm0 : boolPolySeminorm n d 0 a ^ 2 / (n : ℝ) ≤ c_d * ε)
    (hnorms : ∀ s ∈ Finset.Icc 2 d, boolPolySeminorm n d s a ≤ c_d * ε) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    (ε / (Real.sqrt (2 * Real.pi) * 1) +
        16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
        12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
          (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) ≤ 3 * ε) ∧
      (2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
            boolPolySeminorm n d 1 a ^ 3) *
          (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
            a F| ^ 3) +
        16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
            boolPolySeminorm n d 1 a) *
          ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
            boolPolySeminorm n d s a ≤ 2 * ε) := by
  intro p
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  set Md : ℝ := 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d
  have hMd_pos : 0 < Md := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_eps
  have hp_pos : 0 < p := by linarith
  have h1p_lo : (1 / 10 : ℝ) ≤ 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have ha1_ge : (1 / 2 : ℝ) ≤ boolPolySeminorm n d 1 a :=
    le_of_sq_le_sq (by linarith) (boolPolySeminorm_nonneg n d 1 a)
  have hT1 : ε / (Real.sqrt (2 * Real.pi) * 1) ≤ ε := by
    rw [mul_one]
    have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.two_le_pi]
    exact div_le_self hε.le hpi
  have hsqrt_10 : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 10 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hT2 : 16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) ≤ ε := by
    have hsqrt_p_ge : (1 / 4 : ℝ) ≤ Real.sqrt p := hsqrt_10.trans (Real.sqrt_le_sqrt hp_lo)
    have hsqrt_n_ge : 64 * tensorKappa d / ε ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) hn_pos.le]; exact hn_eps
    calc 16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ))
        = (16 * tensorKappa d) / (Real.sqrt p * Real.sqrt (n : ℝ)) := by ring
      _ ≤ (16 * tensorKappa d) / ((1 / 4 : ℝ) * (64 * tensorKappa d / ε)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hsqrt_p_ge hsqrt_n_ge (by positivity) (Real.sqrt_nonneg _))
      _ = ε := by field_simp [hkap_pos.ne', hε.ne']; ring
  have hT3 : 12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
      (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) ≤ ε := by
    have hden_ge : (1 / 20 : ℝ) ≤ (1 - p) * boolPolySeminorm n d 1 a ^ 2 := by nlinarith
    have h240 : 240 * (d : ℝ) ^ 2 ≤ 4 * Md := linear_rate_Md_ge d hd
    calc 12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
          (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ))
        ≤ (12 * (d : ℝ) ^ 2 / (1 / 20 : ℝ)) * (c_d * ε) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge) hnorm0
            (by positivity) (by positivity)
      _ ≤ (4 * Md) * (1 / (4 * Md) * ε) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hc_le_M hε.le) (by positivity)
            (by positivity)
      _ = ε := by field_simp [hMd_pos.ne']
  have hT4 : 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
        boolPolySeminorm n d 1 a ^ 3) *
      (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
        a F| ^ 3) ≤ ε := by
    have hp32_le : p ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hp_pos.le (by linarith) (by norm_num)
    have hp3d_ge : (1 / 10 : ℝ) ^ (3 * d) ≤ p ^ (3 * d) :=
      pow_le_pow_left₀ (by norm_num) hp_lo (3 * d)
    have h1p32_ge : (1 / 100 : ℝ) ≤ (1 - p) ^ (3 / 2 : ℝ) := by
      calc (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℕ) := by norm_num
        _ = (1 / 10 : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (1 / 10 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (1 - p) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1p_lo (by norm_num)
    have ha13_ge : (1 / 8 : ℝ) ≤ boolPolySeminorm n d 1 a ^ 3 := by
      calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ boolPolySeminorm n d 1 a ^ 3 := pow_le_pow_left₀ (by norm_num) ha1_ge 3
    have hden_ge : (1 / 10 : ℝ) ^ (3 * d) * (1 / 100 : ℝ) * (1 / 8 : ℝ) ≤
        p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) * boolPolySeminorm n d 1 a ^ 3 :=
      mul_le_mul (mul_le_mul hp3d_ge h1p32_ge (by norm_num) (by positivity)) ha13_ge
        (by norm_num) (by positivity)
    have hcoeff_le : 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
        boolPolySeminorm n d 1 a ^ 3) ≤ 2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d) := by
      calc 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
              boolPolySeminorm n d 1 a ^ 3)
          ≤ (2 ^ 39 * 1) / ((1 / 10 : ℝ) ^ (3 * d) * (1 / 100 : ℝ) * (1 / 8 : ℝ)) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
        _ = 2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d) := by
            rw [div_eq_mul_inv, mul_inv, mul_inv, one_div, inv_pow, inv_inv]; ring
    have hS3_nn : 0 ≤ ∑ j : Fin n,
        |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
    calc 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
            boolPolySeminorm n d 1 a ^ 3) *
          (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
            a F| ^ 3)
        ≤ (2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d)) * (c_d * ε) :=
          mul_le_mul hcoeff_le hS3 hS3_nn (by positivity)
      _ ≤ (2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d)) *
            (1 / (2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d)) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc4 hε.le) (by positivity)
      _ = ε := by field_simp
  have hT5 : 16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
        boolPolySeminorm n d 1 a) *
      ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
        boolPolySeminorm n d s a ≤ ε := by
    have hp12_le : p ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hp_pos.le (by linarith) (by norm_num)
    have hpd_ge : (1 / 10 : ℝ) ^ d ≤ p ^ d := pow_le_pow_left₀ (by norm_num) hp_lo d
    have h1p12_ge : (1 / 4 : ℝ) ≤ (1 - p) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact hsqrt_10.trans (Real.sqrt_le_sqrt h1p_lo)
    have hden_ge : (1 / 10 : ℝ) ^ d * (1 / 4 : ℝ) * (1 / 2 : ℝ) ≤
        p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a :=
      mul_le_mul (mul_le_mul hpd_ge h1p12_ge (by norm_num) (by positivity)) ha1_ge
        (by norm_num) (by positivity)
    have hcoeff_le : 16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
        boolPolySeminorm n d 1 a) ≤ 128 * tensorKappa d * (10 : ℝ) ^ d := by
      calc 16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
              boolPolySeminorm n d 1 a)
          ≤ (16 * tensorKappa d * 1) / ((1 / 10 : ℝ) ^ d * (1 / 4 : ℝ) * (1 / 2 : ℝ)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hp12_le (by positivity)) (by positivity) hden_ge
        _ = 128 * tensorKappa d * (10 : ℝ) ^ d := by
            rw [div_eq_mul_inv, mul_inv, mul_inv, one_div, inv_pow, inv_inv]; ring
    have hsum_le : (∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
        boolPolySeminorm n d s a) ≤ (d : ℝ) * (c_d * ε) := by
      have hterm : ∀ s ∈ Finset.Icc 2 d,
          Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) * boolPolySeminorm n d s a ≤ c_d * ε :=
        fun s hs ↦ by
          have hs_le1 : Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) ≤ 1 :=
            Real.sqrt_le_one.mpr
              ((mul_le_mul (pow_le_one₀ hp_pos.le (by linarith))
                (pow_le_one₀ h1p_pos.le (by linarith)) (by positivity) zero_le_one).trans_eq
                (mul_one 1))
          calc Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) * boolPolySeminorm n d s a
              ≤ 1 * (c_d * ε) :=
                mul_le_mul hs_le1 (hnorms s hs) (boolPolySeminorm_nonneg n d s a) zero_le_one
            _ = c_d * ε := one_mul _
      have hcard : ((Finset.Icc 2 d).card : ℝ) ≤ (d : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : d + 1 - 2 ≤ d)
      calc ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
              boolPolySeminorm n d s a
          ≤ ∑ _s ∈ Finset.Icc 2 d, (c_d * ε) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 2 d).card : ℝ) * (c_d * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (c_d * ε) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
        boolPolySeminorm n d s a :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (boolPolySeminorm_nonneg n d s a)
    calc 16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
            boolPolySeminorm n d 1 a) *
          ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
            boolPolySeminorm n d s a
        ≤ (128 * tensorKappa d * (10 : ℝ) ^ d) * ((d : ℝ) * (c_d * ε)) :=
          mul_le_mul hcoeff_le hsum_le hsum_nn (by positivity)
      _ = (128 * tensorKappa d * (d : ℝ) * (10 : ℝ) ^ d) * (c_d * ε) := by ring
      _ ≤ (128 * tensorKappa d * (d : ℝ) * (10 : ℝ) ^ d) *
            (1 / (128 * tensorKappa d * (d : ℝ) * (10 : ℝ) ^ d) * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc5 hε.le) (by positivity)
      _ = ε := by field_simp [hkap_pos.ne', hd_pos.ne']
  exact ⟨by linarith [hT1, hT2, hT3], by linarith [hT4, hT5]⟩

/-- Linear-rate anticoncentration regime (`\label{e3.19}`): for `n / 10 ≤ k ≤ 9n / 10`,
`Var(f(ξ)) = 1`, `0 < ε ≤ 1 / 2`, sufficiently large `n`, and small third-moment/lower/higher
seminorms (`≤ c_d * ε`), we have `L_{f(ξ)}(ε) ≤ C_d * ε`. -/
theorem boolPoly_levyConcentration_linear_rate (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d > (0 : ℝ), ∃ C_d > (0 : ℝ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ N : ℕ, ∀ {n k : ℕ}, N ≤ n →
          (n : ℝ) / 10 ≤ (k : ℝ) → (k : ℝ) ≤ 9 * (n : ℝ) / 10 →
          ∀ (a : Finset (Fin n) → ℝ),
            variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k) = 1 →
            (∑ j : Fin n,
              |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3) ≤
              c_d * ε →
            boolPolySeminorm n d 0 a ^ 2 / (n : ℝ) ≤ c_d * ε →
            (∀ s ∈ Finset.Icc 2 d, boolPolySeminorm n d s a ≤ c_d * ε) →
            levyConcentrationIcc
              ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε ≤
              C_d * ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  let Md : ℝ := 12 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (10 : ℝ) ^ d
  have hMd_pos : 0 < Md := by positivity
  let c_d : ℝ := min (1 / (4 * Md))
    (min (1 / (2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d)))
      (1 / (128 * tensorKappa d * (d : ℝ) * (10 : ℝ) ^ d)))
  have hc_pos : 0 < c_d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c_d, hc_pos, 5, by norm_num, ?_⟩
  intro ε hε hε_half
  let N : ℕ := max (Nat.ceil ((20 * tensorKappa d) ^ (2 * d)))
    (max (Nat.ceil (80 * Md)) (Nat.ceil ((64 * tensorKappa d / ε) ^ 2)))
  refine ⟨N, ?_⟩
  intro n k hnN hk_lo hk_hi a hvar1 hS3 hnorm0 hnorms
  have hn_20k : (20 * tensorKappa d) ^ (2 * d) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hnN)
  have hn_80M : 80 * Md ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans ((le_max_left _ _).trans (le_max_right _ _)) hnN)
  have hn_eps : (64 * tensorKappa d / ε) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans ((le_max_right _ _).trans (le_max_right _ _)) hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_80M
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hn_4k : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (by linarith) (2 * d)).trans hn_20k
  have h2k_le : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (n : ℝ) / 10 := by
    have hn_rpow : 20 * tensorKappa d ≤ (n : ℝ) ^ (1 / (2 * (d : ℝ))) := by
      have h1 : 20 * tensorKappa d =
          ((20 * tensorKappa d) ^ (2 * d : ℕ)) ^ (1 / (2 * (d : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = 1 by push_cast; field_simp [h2d_pos.ne'],
          Real.rpow_one]
      rw [h1]; exact Real.rpow_le_rpow (by positivity) hn_20k (by positivity)
    have hn_split : (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) * (n : ℝ) ^ (1 / (2 * (d : ℝ))) =
        (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    calc 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))
        = (1 / 10 : ℝ) * ((20 * tensorKappa d) * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) := by ring
      _ ≤ (1 / 10 : ℝ) * ((n : ℝ) ^ (1 / (2 * (d : ℝ))) * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hn_rpow (Real.rpow_nonneg hn_pos.le _)) (by norm_num)
      _ = (n : ℝ) / 10 := by rw [mul_comm ((n : ℝ) ^ (1 / (2 * (d : ℝ)))), hn_split]; ring
  have hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ) :=
    h2k_le.trans hk_lo
  have hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := by
    linarith
  have hp_lo : (1 / 10 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
  have hp_hi : (k : ℝ) / (n : ℝ) ≤ 9 / 10 := by rw [div_le_iff₀ hn_pos]; linarith
  have hc_le_M : c_d ≤ 1 / (4 * Md) := min_le_left _ _
  have hc4 : c_d ≤ 1 / (2 ^ 39 * 800 * (10 : ℝ) ^ (3 * d)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc5 : c_d ≤ 1 / (128 * tensorKappa d * (d : ℝ) * (10 : ℝ) ^ d) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ha1_sq_ge : (1 / 2 : ℝ) ≤ boolPolySeminorm n d 1 a ^ 2 :=
    linear_rate_seminorm_one_ge hd hn_4k hk_low hk_high hn_80M hp_lo hp_hi hε hε_half hc_pos
      hc_le_M a hvar1 hnorm0 hnorms
  have ha1_pos : 0 < boolPolySeminorm n d 1 a := by
    have hge : (1 / 2 : ℝ) ≤ boolPolySeminorm n d 1 a :=
      le_of_sq_le_sq (by linarith) (boolPolySeminorm_nonneg n d 1 a)
    linarith
  have hσ_eq : Real.sqrt (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))
      (sliceBoolMeasure n k)) = 1 := by rw [hvar1, Real.sqrt_one]
  have hσ_pos : 0 < Real.sqrt (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))
      (sliceBoolMeasure n k)) := by rw [hσ_eq]; exact zero_lt_one
  have hmain := boolPoly_slice_levyConcentration_le hd hn_4k hk_low hk_high a ha1_pos hε.le hσ_pos
  dsimp only at hmain
  rw [hσ_eq] at hmain
  have hterms := linear_rate_terms_le hd hε hc_pos hn_eps hp_lo hp_hi hc_le_M hc4 hc5 a ha1_sq_ge
    hS3 hnorm0 hnorms
  dsimp only at hterms
  linarith [hmain, hterms.1, hterms.2]

end LinearRate

/-! ## Non-Degenerate Joint-Hypothesis Witness -/

section Witness

/-- Non-degenerate standing-hypothesis witness for Theorem `t3.2` (`boolPoly_slice_variance_sub_le`,
`boolPoly_slice_levyConcentration_le`, and `boolPoly_slice_levyConcentration_le_ennreal`): a
non-constant degree-1 boolean polynomial `f(ξ) = ξ₀` on a balanced slice `p = 1 / 2` satisfying
`n ≥ (4κ)²`, `(e3.15)`, `0 < ‖a‖₁`, and `0 < σ`. -/
theorem exists_boolPoly_anticoncentration_witness :
    ∃ (n k d : ℕ) (a : Finset (Fin n) → ℝ) (ε : ℝ),
      1 ≤ d ∧ ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ) ∧
      2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ∧
      0 < ε ∧ 0 < boolPolySeminorm n d 1 a ∧
      0 < Real.sqrt
        (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k)) := by
  let m : ℕ := 4 * 720
  let n : ℕ := 2 * m ^ 2
  let k : ℕ := m ^ 2
  have hn_pos : 0 < n := by positivity
  let j₀ : Fin n := ⟨0, hn_pos⟩
  let a : Finset (Fin n) → ℝ := fun F ↦ if F = {j₀} then 1 else 0
  have hkap1 : tensorKappa 1 = 720 := by rw [tensorKappa_def]; norm_num [Nat.factorial]
  have hn_cond : ((4 * tensorKappa 1) ^ (2 * 1) : ℝ) ≤ (n : ℝ) := by
    rw [hkap1]; dsimp only [n, m]; push_cast; norm_num
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * (m : ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; dsimp only [n]; push_cast; nlinarith
  have hk_low : 2 * tensorKappa 1 * (n : ℝ) ^ (1 - 1 / (2 * (1 : ℝ))) ≤ (k : ℝ) := by
    rw [hkap1, show (1 : ℝ) - 1 / (2 * 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hm : (m : ℝ) = 4 * 720 := by norm_num [m]
    dsimp only [k]; push_cast; nlinarith
  have hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa 1 * (n : ℝ) ^ (1 - 1 / (2 * (1 : ℝ))) := by
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by dsimp only [n, k]; push_cast; ring
    linarith [hk_low, hn_eq]
  have ha0_sq : boolPolySeminorm n 1 0 a ^ 2 = 1 := by
    rw [boolPolySeminorm_sq, Finset.powersetCard_zero, Finset.sum_singleton]
    have hsum : (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (∅ ⊆ ·), a F) =
        1 := by
      have hmem : ({j₀} : Finset (Fin n)) ∈
          ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (∅ ⊆ ·) := by
        simp
      rw [Finset.sum_eq_single {j₀}]
      · simp [a]
      · intro F _ hne; simp [a, hne]
      · intro hni; exact absurd hmem hni
    rw [hsum, one_pow]
  have ha1_sq : boolPolySeminorm n 1 1 a ^ 2 = 1 := by
    rw [boolPolySeminorm_one_sq_eq]
    rw [Finset.sum_eq_single j₀]
    · have hsum : (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (j₀ ∈ ·),
          a F) = 1 := by
        rw [Finset.sum_eq_single {j₀}]
        · simp [a]
        · intro F _ hne; simp [a, hne]
        · intro hni; exact absurd (by simp) hni
      rw [hsum, one_pow]
    · intro j _ hne
      have hsum : (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard 1).filter (j ∈ ·),
          a F) = 0 :=
        Finset.sum_eq_zero fun F hF ↦ by
          have hjF := (Finset.mem_filter.mp hF).2
          have hFne : F ≠ {j₀} := fun hEq ↦ hne (Finset.mem_singleton.mp (hEq ▸ hjF))
          simp [a, hFne]
      rw [hsum, zero_pow (by norm_num)]
    · intro hni; exact absurd (Finset.mem_univ j₀) hni
  have ha1_pos : 0 < boolPolySeminorm n 1 1 a := by
    have h1 : boolPolySeminorm n 1 1 a = 1 := by
      rw [← Real.sqrt_sq (boolPolySeminorm_nonneg n 1 1 a), ha1_sq, Real.sqrt_one]
    linarith
  have hvar_pos : 0 < variance (fun ξ ↦ boolPolyEval 1 a (boolToZeroOne ξ))
      (sliceBoolMeasure n k) := by
    obtain ⟨_, hk_le_n, h2d, hp_pos, hp_lt_one, _, _⟩ :=
      regime_p_bounds (d := 1) le_rfl hn_cond (by simpa using hk_low) (by simpa using hk_high)
    rw [boolPoly_variance_eq hk_le_n h2d a, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ha0_sq, ha1_sq, mul_one]
    have hsig0 : tensorSigma h2d 0 (Nat.zero_le 1) (sliceBoolMeasure n k) (sliceTensor n k 1) =
        tensorDelta h2d 0 (Nat.zero_le 1) (sliceBoolMeasure n k) (sliceTensor n k 1) := by
      rw [tensorSigma_def]; simp
    have hsig1 : tensorSigma h2d 1 le_rfl (sliceBoolMeasure n k) (sliceTensor n k 1) =
        tensorDelta h2d 1 le_rfl (sliceBoolMeasure n k) (sliceTensor n k 1) -
          tensorDelta h2d 0 (Nat.zero_le 1) (sliceBoolMeasure n k) (sliceTensor n k 1) := by
      rw [tensorSigma_def, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, pow_zero, pow_one, one_mul, neg_mul, mul_one]
      ring
    rw [hsig0, hsig1, add_sub_cancel]
    have hdel1 := slice_tensorDelta_one_ge (d := 1) le_rfl hn_cond
      (by simpa using hk_low) (by simpa using hk_high)
    have h1p_pos : 0 < 1 - (k : ℝ) / (n : ℝ) := sub_pos.mpr hp_lt_one
    exact lt_of_lt_of_le (by positivity) hdel1
  exact ⟨n, k, 1, a, 1, le_rfl, hn_cond, by simpa using hk_low, by simpa using hk_high,
    zero_lt_one, ha1_pos, Real.sqrt_pos.mpr hvar_pos⟩

end Witness

end Papers.arxiv_2205_00708

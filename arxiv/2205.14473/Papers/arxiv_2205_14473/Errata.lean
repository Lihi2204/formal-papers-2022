module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Efficient-Adam: Formalized Source Discrepancies (`arXiv:2205.14473v1`)

Self-contained Lean 4 counterexamples on genuine mathematical carriers (`EuclideanSpace ℝ (Fin 1)`,
concrete filtered product probability spaces, and concrete $L$-smooth lower-bounded objectives)
verifying three discrepancies in Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo,
*"Efficient-Adam: Communication-Efficient Distributed Adam"* (`arXiv:2205.14473v1`).

## Main declarations

- **Log-scale quantizer without zero**: `example2Quantizer_not_isQuantizationMapOn_box`,
  `example2Quantizer_not_isQuantizationMap` showing that omitting `0` from the exponential grid
  violates the quantization norm bound even on bounded boxes.
- **Bit-complexity expression and alphabet size**: `adamPaperC5`,
  `corollary1_coeff_counterexample`, `corollary1_coeff_lt_for_d_le_three`,
  `corollary1_negative_log_arg`, and `card_logFloorCode_gt`.
- **Summed virtual-descent drift bound**: `fairCoinMeasure`, `ErrataSampleSpace`,
  `errataMeasure`, `errataFiltration`, `errataZeroObjective`, `errataStochGrad`,
  `errataStepStochGrad`, `piecewiseErrataQuantizer`, `piecewiseErrataQuantizer_isQuantizationMap`,
  `adamNotationMt`, `lemma7_notation1_counterexample`, and
  `lemma7_notation1_counterexample_exists`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

/-! ### Private Arithmetic and Norm Helpers -/

private lemma two_zpow_le {a b : ℤ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.cast_le.mpr hab)

private lemma euclidean_fin1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp hsq

/-! ### Erratum 1: Exponential Grid Quantizer Without Zero -/

/-- The exponential grid quantizer `example2Quantizer` (which omits `0` from its quantization grid
`{2^k, 2^(k+1), ..., 2^K}`) fails `IsQuantizationMapOn` even on the bounded box
`{x | ∀ j, |x j| ≤ 2^K + 2^(K-1)}` for every `k < K` and all `δ, δ' : ℝ`. -/
theorem example2Quantizer_not_isQuantizationMapOn_box (k K : ℤ) (hkK : k < K) (δ δ' : ℝ) :
    ¬ IsQuantizationMapOn
      {x : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, |x j| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1)}
      (example2Quantizer (d := 1) k K hkK) δ δ' := by
  intro hQ
  rw [isQuantizationMapOn_iff] at hQ
  obtain ⟨hδ_pos, _, _, hnorm⟩ := hQ
  let x : EuclideanSpace ℝ (Fin 1) := vecOfFn fun _ ↦ (2 : ℝ) ^ (k - 2)
  have hx0_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 2) := zpow_pos zero_lt_two (k - 2)
  have hx_box :
      ∀ j : Fin 1, |x j| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1) := by
    intro j
    rw [Fin.fin_one_eq_zero j]
    change |(2 : ℝ) ^ (k - 2)| ≤ (2 : ℝ) ^ K + (2 : ℝ) ^ (K - 1)
    rw [abs_of_pos hx0_pos]
    have hk2_le_K : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ K := two_zpow_le (by omega)
    have hK1_pos : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := zpow_pos zero_lt_two (K - 1)
    linarith
  have hx_norm : ‖x‖ = (2 : ℝ) ^ (k - 2) := by
    rw [euclidean_fin1_norm]
    change |(2 : ℝ) ^ (k - 2)| = (2 : ℝ) ^ (k - 2)
    exact abs_of_pos hx0_pos
  let q := example2Quantizer (d := 1) k K hkK x
  have hmem := nearestInFinset_mem_and_min (example2Grid k K)
    (example2Grid_nonempty (le_of_lt hkK)) |x 0|
  obtain ⟨m, hm_ge, _, hm_eq⟩ := example2Grid_mem_iff.mp hmem.1
  have hq0_ge : (2 : ℝ) ^ k ≤ q 0 := by
    dsimp [q]
    rw [example2Quantizer_apply, ← hm_eq]
    have hx0_eq : x 0 = (2 : ℝ) ^ (k - 2) := vecOfFn_apply _ 0
    rw [hx0_eq, realSign_of_pos hx0_pos, one_mul]
    exact two_zpow_le hm_ge
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
  have hq_norm_ge : (2 : ℝ) ^ k ≤ ‖q‖ := by
    rw [euclidean_fin1_norm, abs_of_pos (lt_of_lt_of_le hk_pos hq0_ge)]
    exact hq0_ge
  have hnorm_x := hnorm x hx_box
  change ‖q‖ ≤ (2 - δ) * ‖x‖ at hnorm_x
  rw [hx_norm] at hnorm_x
  have hlt1 : (2 - δ) * (2 : ℝ) ^ (k - 2) < 2 * (2 : ℝ) ^ (k - 2) := by nlinarith
  have hpow_eq : 2 * (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 1) := by
    have hexp : k - 1 = (k - 2) + 1 := by omega
    conv_rhs => rw [hexp, zpow_add₀ (by norm_num), zpow_one]
    ring
  have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := two_zpow_le (by omega)
  linarith

/-- Global corollary: `example2Quantizer (d := 1) k K hkK` is never a `(δ, δ')`-quantizer on
`EuclideanSpace ℝ (Fin 1)` for any `k < K` and any `δ, δ' : ℝ`. -/
theorem example2Quantizer_not_isQuantizationMap (k K : ℤ) (hkK : k < K) (δ δ' : ℝ) :
    ¬ IsQuantizationMap (example2Quantizer (d := 1) k K hkK) δ δ' := by
  intro hQ
  exact example2Quantizer_not_isQuantizationMapOn_box k K hkK δ δ' (hQ.toOn _)

/-! ### Erratum 2: Bit-Complexity Expression and Codebook Cardinality -/

/-- Bit-complexity expression from the logarithmic quantization complexity statement. -/
@[expose] noncomputable def adamPaperC5 (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) : ℝ :=
  (d : ℝ) *
    (1 + Real.logb 2
      (Real.logb 2 (α / ((1 - adamGamma β θ T) * θ)) +
        Real.logb 2
          (24 * (d : ℝ) * L * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
            adamC3 d β θ eps G T / (varepsilon * (1 - β))) + 1))

theorem adamPaperC5_def (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ) :
    adamPaperC5 d α β θ eps L G varepsilon T =
      (d : ℝ) *
        (1 + Real.logb 2
          (Real.logb 2 (α / ((1 - adamGamma β θ T) * θ)) +
            Real.logb 2
              (24 * (d : ℝ) * L * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
                adamC3 d β θ eps G T / (varepsilon * (1 - β))) + 1)) :=
  rfl

/-- Coefficient discrepancy in the bit-complexity bound: for `d = 1` and `δ_s = δ_w = 1 / 2`,
setting `δ_s' = δ_w' = 2^k * √1` at the equality threshold
`2^k = varepsilon * (1 - β) / (24 * L * √(G^2 + eps) * C_3)` yields an additive convergence error
equal to `varepsilon > varepsilon / 2` (and `(2 / 3) * varepsilon > varepsilon / 2` even with the
uninflated drift bound). -/
theorem corollary1_coeff_counterexample {T : ℕ} {β θ eps L G varepsilon : ℝ}
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (heps : 0 < eps) (hγ : β < 1 - θ / (T : ℝ)) (hL : 0 < L) (hvareps : 0 < varepsilon) :
    let δ_s : ℝ := 1 / 2
    let δ_w : ℝ := 1 / 2
    let twoPowK : ℝ :=
      varepsilon * (1 - β) / (24 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T)
    let δ_s' : ℝ := twoPowK * Real.sqrt 1
    let δ_w' : ℝ := twoPowK * Real.sqrt 1
    let thm1Err : ℝ :=
      ((2 - δ_s) * δ_s' / δ_s + (2 - δ_s) * (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
        (2 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T / (1 - β))
    let uninflatedErr : ℝ :=
      (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) *
        (2 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T / (1 - β))
    0 < twoPowK ∧
      thm1Err = varepsilon ∧ varepsilon / 2 < thm1Err ∧
      uninflatedErr = (2 / 3) * varepsilon ∧ varepsilon / 2 < uninflatedErr := by
  obtain ⟨_, _, _, _, hγ_nonneg, hγ_lt1, _⟩ :=
    adam_schedule_bounds hT hβ0 hθ0 hθ1 hγ
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have h1msq : 0 < 1 - Real.sqrt (adamGamma β θ T) := by
    have hsq_lt : Real.sqrt (adamGamma β θ T) < 1 := by
      calc Real.sqrt (adamGamma β θ T) < Real.sqrt 1 := Real.sqrt_lt_sqrt hγ_nonneg hγ_lt1
        _ = 1 := Real.sqrt_one
    linarith
  have hc3_pos : 0 < adamC3 1 β θ eps G T := by
    rw [adamC3_def]
    refine Real.sqrt_pos.mpr ?_
    have hlog_nonneg : 0 ≤ Real.log (1 + G ^ 2 / (eps * (1 : ℕ))) := by
      apply Real.log_nonneg
      have hdiv : 0 ≤ G ^ 2 / (eps * (1 : ℕ)) := by positivity
      linarith
    have hθ_div : 0 < θ / (1 - θ) := div_pos hθ0 (sub_pos.mpr hθ1)
    have hrad_pos : 0 < ((1 : ℕ) : ℝ) / (θ * (1 - Real.sqrt (adamGamma β θ T)) ^ 4) := by
      positivity
    exact mul_pos hrad_pos (by linarith)
  have hsqG_pos : 0 < Real.sqrt (G ^ 2 + eps * 1) := by
    refine Real.sqrt_pos.mpr ?_
    have hsq : 0 ≤ G ^ 2 := sq_nonneg G
    linarith
  have htwo_pos : 0 < varepsilon * (1 - β) /
      (24 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T) := by
    positivity
  have hthm1 :
      ((2 - (1 / 2 : ℝ)) *
          ((varepsilon * (1 - β) /
              (24 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T)) *
            Real.sqrt 1) / (1 / 2) +
        (2 - (1 / 2 : ℝ)) * (2 - (1 / 2 : ℝ)) *
          ((varepsilon * (1 - β) /
              (24 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T)) *
            Real.sqrt 1) / ((1 / 2) * (1 / 2))) *
        (2 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T / (1 - β)) =
      varepsilon := by
    rw [Real.sqrt_one, mul_one]
    field_simp [hL.ne', hsqG_pos.ne', hc3_pos.ne', h1mβ.ne']
    ring
  have huninf :
      (((varepsilon * (1 - β) /
            (24 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T)) *
          Real.sqrt 1) / (1 / 2) +
        (2 - (1 / 2 : ℝ)) *
          ((varepsilon * (1 - β) /
              (24 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T)) *
            Real.sqrt 1) / ((1 / 2) * (1 / 2))) *
        (2 * L * Real.sqrt (G ^ 2 + eps * 1) * adamC3 1 β θ eps G T / (1 - β)) =
      (2 / 3) * varepsilon := by
    rw [Real.sqrt_one, mul_one]
    field_simp [hL.ne', hsqG_pos.ne', hc3_pos.ne', h1mβ.ne']
    ring
  refine ⟨htwo_pos, hthm1, ?_, huninf, ?_⟩
  · rw [hthm1]; linarith
  · rw [huninf]; linarith

/-- For dimensions `d ∈ {1, 2, 3}`, the linear factor `24 * d` in `adamPaperC5` is strictly
smaller than the required `48 * √d` factor. -/
theorem corollary1_coeff_lt_for_d_le_three :
    ∀ d ∈ ({1, 2, 3} : Finset ℕ), 24 * (d : ℝ) < 48 * Real.sqrt d := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · norm_num
  · have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    norm_num
    linarith
  · have hlt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num
    linarith

/-- Missing parameter guard in `adamPaperC5`: there exist valid hyperparameters satisfying all
standing assumptions for which the inner argument of the outer base-2 logarithm in `adamPaperC5`
is strictly negative. -/
theorem corollary1_negative_log_arg :
    ∃ (d : ℕ) (α β θ eps L G varepsilon : ℝ) (T : ℕ),
      0 < d ∧ 0 < T ∧ 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < eps ∧
        β < 1 - θ / (T : ℝ) ∧ 0 < L ∧ 0 < G ∧ 0 < varepsilon ∧
        Real.logb 2 (α / ((1 - adamGamma β θ T) * θ)) +
          Real.logb 2
            (24 * (d : ℝ) * L * Real.sqrt (G ^ 2 + eps * (d : ℝ)) *
              adamC3 d β θ eps G T / (varepsilon * (1 - β))) + 1 < 0 := by
  refine ⟨1, 1 / 10, 0, 1 / 2, 1, 1, 1, 100, 2, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hγ0 : adamGamma 0 (1 / 2) 2 = 0 := by
    rw [adamGamma_def]
    norm_num
  have harg1 : (1 / 10 : ℝ) / ((1 - adamGamma 0 (1 / 2) 2) * (1 / 2)) = 1 / 5 := by
    rw [hγ0]
    norm_num
  have hlog1 : Real.logb 2 (1 / 5) < -2 := by
    have hpow : (1 / 5 : ℝ) < (2 : ℝ) ^ ((-2 : ℤ) : ℝ) := by norm_num
    have hlt := div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) hpow)
      (Real.log_pos one_lt_two)
    change Real.logb 2 (1 / 5) < Real.logb 2 ((2 : ℝ) ^ ((-2 : ℤ) : ℝ)) at hlt
    rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlt
    norm_num at hlt
    exact hlt
  have hc3_pos : 0 < adamC3 1 0 (1 / 2) 1 1 2 := by
    rw [adamC3_def, hγ0]
    norm_num
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hc3_lt : adamC3 1 0 (1 / 2) 1 1 2 < 2 := by
    rw [adamC3_def, hγ0]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hrad : ((1 : ℕ) : ℝ) / ((1 / 2) * (1 - Real.sqrt 0) ^ 4) *
        (Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2)) < 2 ^ 2 := by
      norm_num
      linarith
    have hpos : 0 ≤ ((1 : ℕ) : ℝ) / ((1 / 2) * (1 - Real.sqrt 0) ^ 4) *
        (Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2)) := by
      norm_num
      linarith
    calc Real.sqrt (((1 : ℕ) : ℝ) / ((1 / 2) * (1 - Real.sqrt 0) ^ 4) *
          (Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2)))
        < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt hpos hrad
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsq2_lt : Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) < 2 := by
    have hrad : 1 ^ 2 + 1 * ((1 : ℕ) : ℝ) < 2 ^ 2 := by norm_num
    calc Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ))
        < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hrad
      _ = 2 := Real.sqrt_sq (by norm_num)
  have harg2_pos : 0 < 24 * ((1 : ℕ) : ℝ) * 1 * Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) *
      adamC3 1 0 (1 / 2) 1 1 2 / (100 * (1 - 0)) := by
    positivity
  have harg2_lt : 24 * ((1 : ℕ) : ℝ) * 1 * Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) *
      adamC3 1 0 (1 / 2) 1 1 2 / (100 * (1 - 0)) < 1 := by
    have hmul : Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) * adamC3 1 0 (1 / 2) 1 1 2 < 4 := by
      have h4 : Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) * adamC3 1 0 (1 / 2) 1 1 2 < 2 * 2 :=
        mul_lt_mul'' hsq2_lt hc3_lt (Real.sqrt_nonneg _) hc3_pos.le
      linarith
    have hnum : 24 * ((1 : ℕ) : ℝ) * 1 * Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) *
        adamC3 1 0 (1 / 2) 1 1 2 < 100 * (1 - 0) := by
      norm_num at hmul ⊢
      linarith
    exact (div_lt_one (by norm_num)).mpr hnum
  have hlog2 : Real.logb 2
      (24 * ((1 : ℕ) : ℝ) * 1 * Real.sqrt (1 ^ 2 + 1 * ((1 : ℕ) : ℝ)) *
        adamC3 1 0 (1 / 2) 1 1 2 / (100 * (1 - 0))) < 0 := by
    have hlt := div_lt_div_of_pos_right (Real.log_lt_log harg2_pos harg2_lt)
      (Real.log_pos one_lt_two)
    change Real.logb 2 _ < Real.logb 2 1 at hlt
    have h1 : Real.logb 2 1 = 0 := by simp [Real.logb]
    linarith
  rw [harg1]
  linarith

/-- Including `0` in the coordinate alphabet (`LogFloorCode k K`) yields
`2 * ((K - k).toNat + 1) + 1` symbols per coordinate rather than `2 * ((K - k).toNat + 1)`. -/
theorem card_logFloorCode_gt (k K : ℤ) :
    2 * ((K - k).toNat + 1) < Fintype.card (LogFloorCode k K) := by
  rw [card_logFloorCode]
  omega

/-! ### Erratum 3: Summed Virtual-Descent Drift Inequality -/

/-- Fair coin probability measure on `Bool`. -/
@[expose] noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

theorem fairCoinMeasure_def :
    fairCoinMeasure =
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false :=
  rfl

instance : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  rw [fairCoinMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma fairCoinMeasure_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [fairCoinMeasure_def]
  have hi1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hi2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac f true, integral_dirac f false]
  simp

/-- Constant zero objective on `EuclideanSpace ℝ (Fin 1)`, serving as a smooth lower-bounded
objective with `L = 1` and `F* = 0`. -/
@[expose] def errataZeroObjective : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0

theorem errataZeroObjective_def (x : EuclideanSpace ℝ (Fin 1)) :
    errataZeroObjective x = 0 := rfl

theorem errataZeroObjective_differentiable : Differentiable ℝ errataZeroObjective :=
  differentiable_const 0

theorem errataZeroObjective_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient errataZeroObjective x = 0 := by
  have hg : HasGradientAt errataZeroObjective 0 x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const 0 x
  exact hg.gradient

theorem errataZeroObjective_lipschitz (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient errataZeroObjective x - gradient errataZeroObjective y‖ ≤ 1 * ‖x - y‖ := by
  rw [errataZeroObjective_gradient, errataZeroObjective_gradient, sub_self, norm_zero, one_mul]
  exact norm_nonneg _

theorem errataZeroObjective_lower_bound (x : EuclideanSpace ℝ (Fin 1)) :
    (0 : ℝ) ≤ errataZeroObjective x :=
  le_rfl

/-- Unbiased bounded Rademacher stochastic gradient on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def errataStochGrad (_t : ℕ) (_i : Fin 1) (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  vecOfFn fun _ ↦ if b then 1 else -1

theorem errataStochGrad_apply (t : ℕ) (i : Fin 1) (b : Bool) (j : Fin 1) :
    errataStochGrad t i b j = if b then 1 else -1 := rfl

theorem errataStochGrad_norm (t : ℕ) (i : Fin 1) (b : Bool) :
    ‖errataStochGrad t i b‖ = 1 := by
  rw [euclidean_fin1_norm, errataStochGrad_apply]
  cases b <;> norm_num

theorem errataStochGrad_norm_le (t : ℕ) (i : Fin 1) (b : Bool) :
    ‖errataStochGrad t i b‖ ≤ 1 := by
  rw [errataStochGrad_norm]

theorem errataStochGrad_unbiased (t : ℕ) (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ b, errataStochGrad t i b ∂fairCoinMeasure = gradient errataZeroObjective x := by
  rw [fairCoinMeasure_integral, errataZeroObjective_gradient]
  ext j
  simp [errataStochGrad_apply]

/-- Piecewise-linear `(δ_s, δ_s')`-quantizer on `EuclideanSpace ℝ (Fin 1)` achieving equality in
the norm bound `‖Q y‖ = (2 - δ_s) * ‖y‖` on `|y 0| ≤ δ_s' / 2`. -/
@[expose] noncomputable def piecewiseErrataQuantizer (δ_s δ_s' : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  vecOfFn fun _ ↦
    if |y 0| ≤ δ_s' / 2 then -(2 - δ_s) * y 0
    else δ_s * y 0 - δ_s' * realSign (y 0)

theorem piecewiseErrataQuantizer_apply (δ_s δ_s' : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    piecewiseErrataQuantizer δ_s δ_s' y j =
      if |y 0| ≤ δ_s' / 2 then -(2 - δ_s) * y 0
      else δ_s * y 0 - δ_s' * realSign (y 0) :=
  rfl

/-- `piecewiseErrataQuantizer δ_s δ_s'` is a global `(δ_s, δ_s')`-quantizer on
`EuclideanSpace ℝ (Fin 1)` whenever `0 < δ_s ≤ 1` and `0 ≤ δ_s'`. -/
theorem piecewiseErrataQuantizer_isQuantizationMap {δ_s δ_s' : ℝ}
    (hδ_pos : 0 < δ_s) (hδ_le : δ_s ≤ 1) (hδ' : 0 ≤ δ_s') :
    IsQuantizationMap (piecewiseErrataQuantizer δ_s δ_s') δ_s δ_s' := by
  refine ⟨hδ_pos, hδ', fun y _ ↦ ?_, fun y _ ↦ ?_⟩
  · rw [euclidean_fin1_norm, euclidean_fin1_norm]
    have hdiff : (y - piecewiseErrataQuantizer δ_s δ_s' y) 0 =
        y 0 - piecewiseErrataQuantizer δ_s δ_s' y 0 := rfl
    rw [hdiff, piecewiseErrataQuantizer_apply]
    split_ifs with hle
    · have hsub : y 0 - -(2 - δ_s) * y 0 = (3 - δ_s) * y 0 := by ring
      have h3_nonneg : 0 ≤ 3 - δ_s := by linarith
      rw [hsub, abs_mul, abs_of_nonneg h3_nonneg]
      linarith
    · have hy_pos : 0 < |y 0| := by linarith [not_le.mp hle]
      have hy_ne : y 0 ≠ 0 := abs_pos.mp hy_pos
      have hsgn_abs : |realSign (y 0)| = 1 := by
        rcases lt_or_gt_of_ne hy_ne with hneg | hpos
        · simp [realSign_of_neg hneg]
        · simp [realSign_of_pos hpos]
      have hsub : y 0 - (δ_s * y 0 - δ_s' * realSign (y 0)) =
          realSign (y 0) * ((1 - δ_s) * |y 0| + δ_s') := by
        have hmul : y 0 = realSign (y 0) * |y 0| := (realSign_mul_abs (y 0)).symm
        calc y 0 - (δ_s * y 0 - δ_s' * realSign (y 0))
            = realSign (y 0) * |y 0| -
                (δ_s * (realSign (y 0) * |y 0|) - δ_s' * realSign (y 0)) := by rw [← hmul]
          _ = realSign (y 0) * ((1 - δ_s) * |y 0| + δ_s') := by ring
      have hnonneg : 0 ≤ (1 - δ_s) * |y 0| + δ_s' := by
        have h1 : 0 ≤ 1 - δ_s := sub_nonneg.mpr hδ_le
        positivity
      rw [hsub, abs_mul, hsgn_abs, one_mul, abs_of_nonneg hnonneg]
  · rw [euclidean_fin1_norm, euclidean_fin1_norm, piecewiseErrataQuantizer_apply]
    split_ifs with hle
    · have hneg : -(2 - δ_s) * y 0 = -(2 - δ_s) * y 0 := rfl
      have h2_nonneg : 0 ≤ 2 - δ_s := by linarith
      rw [abs_mul, abs_neg, abs_of_nonneg h2_nonneg]
    · have hy_pos : 0 < |y 0| := by linarith [not_le.mp hle]
      have hy_ne : y 0 ≠ 0 := abs_pos.mp hy_pos
      have hsgn_abs : |realSign (y 0)| = 1 := by
        rcases lt_or_gt_of_ne hy_ne with hneg | hpos
        · simp [realSign_of_neg hneg]
        · simp [realSign_of_pos hpos]
      have hfac : δ_s * y 0 - δ_s' * realSign (y 0) =
          realSign (y 0) * (δ_s * |y 0| - δ_s') := by
        have hmul : y 0 = realSign (y 0) * |y 0| := (realSign_mul_abs (y 0)).symm
        calc δ_s * y 0 - δ_s' * realSign (y 0)
            = δ_s * (realSign (y 0) * |y 0|) - δ_s' * realSign (y 0) := by rw [← hmul]
          _ = realSign (y 0) * (δ_s * |y 0| - δ_s') := by ring
      rw [hfac, abs_mul, hsgn_abs, one_mul, abs_le]
      have hgt : δ_s' / 2 < |y 0| := not_le.mp hle
      have h1 : -((2 - δ_s) * |y 0|) ≤ δ_s * |y 0| - δ_s' := by linarith
      have h2 : δ_s * |y 0| - δ_s' ≤ (2 - δ_s) * |y 0| := by
        have hle1 : (δ_s - 1) * |y 0| ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ_le) (abs_nonneg _)
        linarith
      exact ⟨h1, h2⟩

theorem piecewiseErrataQuantizer_counterexample_isQuantizationMap :
    IsQuantizationMap (piecewiseErrataQuantizer (1 / 20) 1000) (1 / 20) 1000 :=
  piecewiseErrataQuantizer_isQuantizationMap (by norm_num) (by norm_num) (by norm_num)

/-- Effective conditional second-moment accumulator `v̂_t^(i)`. -/
@[expose] noncomputable def adamVHat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin N)
    (j : Fin d) : ℝ :=
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m k ↦ g m k ω) t
  adamThetaStep θ T * st.v i j +
    (1 - adamThetaStep θ T) * ∫ ω', (g t i ω' j) ^ 2 ∂μ

theorem adamVHat_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin N)
    (j : Fin d) :
    adamVHat μ x₁ α β θ eps T Q_s Q_w g t ω i j =
      adamThetaStep θ T *
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m k ↦ g m k ω) t).v i j +
        (1 - adamThetaStep θ T) * ∫ ω', (g t i ω' j) ^ 2 ∂μ :=
  rfl

/-- Effective coordinatewise learning rate `η̂_t^(i) = α_t / √v̂_t^(i)`. -/
@[expose] noncomputable def adamEtaHat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin N)
    (j : Fin d) : ℝ :=
  adamAlphaStep α T / Real.sqrt (adamVHat μ x₁ α β θ eps T Q_s Q_w g t ω i j)

theorem adamEtaHat_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d N : ℕ} (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin N)
    (j : Fin d) :
    adamEtaHat μ x₁ α β θ eps T Q_s Q_w g t ω i j =
      adamAlphaStep α T / Real.sqrt (adamVHat μ x₁ α β θ eps T Q_s Q_w g t ω i j) :=
  rfl

/-- Expected one-step virtual-descent drift quantity `M_t`. -/
@[expose] noncomputable def adamNotationMt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L δ_s δ_w : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  let st := fun k ω ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) k
  ∫ ω,
    (⟪gradient F (st t ω).x, adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t⟫_ℝ +
      (L * (2 - δ_s) / (N : ℝ)) *
        ∑ i : Fin N, ‖(st t ω).eServer‖ *
          ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t i‖ +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
        ∑ i : Fin N, ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t i‖ ^ 2 +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N,
          ‖(st t ω).eWorker i‖ *
            ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t j‖) ∂μ

theorem adamNotationMt_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L δ_s δ_w : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adamNotationMt μ F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t =
      ∫ ω,
        (⟪gradient F
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t).x,
            adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t⟫_ℝ +
          (L * (2 - δ_s) / (N : ℝ)) *
            ∑ i : Fin N,
              ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t).eServer‖ *
                ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t i‖ +
          (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) *
            ∑ i : Fin N,
              ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t i‖ ^ 2 +
          (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
            ∑ i : Fin N, ∑ j : Fin N,
              ‖(efficientAdamRun x₁ α β θ eps T Q_s Q_w
                  (fun m i ↦ g m i ω) t).eWorker i‖ *
                ‖adamDelta x₁ α β θ eps T Q_s Q_w (fun m i ↦ g m i ω) t j‖) ∂μ :=
  rfl

/-- Finite product sample space `Fin T → Bool` for `T` independent coin flips. -/
@[ext] structure ErrataSampleSpace (T : ℕ) where
  /-- Binary outcome sequence `Fin T → Bool` across `T` independent coin flips. -/
  coord : Fin T → Bool

instance (T : ℕ) : Fintype (ErrataSampleSpace T) :=
  Fintype.ofEquiv (Fin T → Bool)
    ⟨ErrataSampleSpace.mk, ErrataSampleSpace.coord, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance (T : ℕ) : MeasurableSpace (ErrataSampleSpace T) := ⊤

instance (T : ℕ) : MeasurableSingletonClass (ErrataSampleSpace T) :=
  ⟨fun _ ↦ trivial⟩

private lemma measurable_errataSampleMk (T : ℕ) :
    Measurable (ErrataSampleSpace.mk : (Fin T → Bool) → ErrataSampleSpace T) :=
  measurable_of_finite _

/-- Product fair-coin probability measure on `ErrataSampleSpace T`. -/
@[expose] noncomputable def errataMeasure (T : ℕ) : Measure (ErrataSampleSpace T) :=
  Measure.map ErrataSampleSpace.mk (Measure.pi fun _ : Fin T ↦ fairCoinMeasure)

noncomputable instance instMeasureSpaceErrataSampleSpace (T : ℕ) :
    MeasureSpace (ErrataSampleSpace T) where
  volume := errataMeasure T

instance instIsProbabilityMeasureErrataSampleSpace (T : ℕ) :
    IsProbabilityMeasure (volume : Measure (ErrataSampleSpace T)) := by
  change IsProbabilityMeasure (errataMeasure T)
  rw [errataMeasure]
  exact ⟨by
    rw [Measure.map_apply (measurable_errataSampleMk T) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Coordinate restriction of a sample path `ω : ErrataSampleSpace T` to iterations `< t`. -/
abbrev errataPrefixProj (T t : ℕ) (ω : ErrataSampleSpace T) :
    {k : Fin T // (k : ℕ) < t} → Bool :=
  fun k ↦ ω.coord k.1

/-- Discrete-time natural filtration on `ErrataSampleSpace T` generated by coin flips strictly
before step `t`. -/
@[expose] def errataFiltration (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ErrataSampleSpace T)) where
  seq t := MeasurableSpace.comap (errataPrefixProj T t) MeasurableSpace.pi
  mono' s t hst := by
    intro U hU
    rw [MeasurableSpace.measurableSet_comap] at hU ⊢
    obtain ⟨V, hV, rfl⟩ := hU
    let φ : ({k : Fin T // (k : ℕ) < t} → Bool) → ({k : Fin T // (k : ℕ) < s} → Bool) :=
      fun x k ↦ x ⟨k.1, lt_of_lt_of_le k.2 hst⟩
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (⟨k.1, lt_of_lt_of_le k.2 hst⟩ : {k : Fin T // (k : ℕ) < t})
    exact ⟨φ ⁻¹' V, hφ hV, rfl⟩
  le' _ := le_top

/-- Stepwise independent Rademacher stochastic gradient process on `ErrataSampleSpace T`. -/
@[expose] def errataStepStochGrad (T : ℕ) (t : ℕ) (i : Fin 1) (ω : ErrataSampleSpace T) :
    EuclideanSpace ℝ (Fin 1) :=
  errataStochGrad t i (if h : t < T then ω.coord ⟨t, h⟩ else true)

theorem stronglyMeasurable_errataStepStochGrad (T : ℕ) {t : ℕ} (ht : t < T) (i : Fin 1) :
    StronglyMeasurable[errataFiltration T (t + 1)] (errataStepStochGrad T t i) := by
  let k₀ : {k : Fin T // (k : ℕ) < t + 1} := ⟨⟨t, ht⟩, Nat.lt_succ_self t⟩
  have hcoord : Measurable[errataFiltration T (t + 1)]
      (fun ω : ErrataSampleSpace T ↦ ω.coord ⟨t, ht⟩) :=
    (@measurable_pi_apply _ (fun _ ↦ Bool) (fun _ ↦ inferInstance) k₀).comp
      (comap_measurable (errataPrefixProj T (t + 1)))
  have hstep : Measurable (fun b : Bool ↦ errataStochGrad t i b) := measurable_of_finite _
  have heq : errataStepStochGrad T t i = fun ω ↦ errataStochGrad t i (ω.coord ⟨t, ht⟩) := by
    ext ω j
    simp [errataStepStochGrad, ht]
  rw [heq]
  exact (hstep.comp hcoord).stronglyMeasurable

theorem errataStepStochGrad_norm_le (T t : ℕ) (i : Fin 1) (ω : ErrataSampleSpace T) :
    ‖errataStepStochGrad T t i ω‖ ≤ 1 :=
  errataStochGrad_norm_le t i _

private lemma map_not_fairCoinMeasure :
    Measure.map Bool.not fairCoinMeasure = fairCoinMeasure := by
  have hmeas : Measurable Bool.not := measurable_of_finite Bool.not
  ext s hs
  rw [Measure.map_apply hmeas hs, fairCoinMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hmeas hs), Measure.dirac_apply' _ hs, Set.indicator,
    Set.mem_preimage, Bool.not_true, Bool.not_false, Pi.one_apply]
  exact add_comm _ _

private def flipErrataSample {T : ℕ} (t₀ : Fin T) (ω : ErrataSampleSpace T) :
    ErrataSampleSpace T :=
  ⟨fun t ↦ if t = t₀ then !(ω.coord t) else ω.coord t⟩

private lemma map_flipErrataSample {T : ℕ} (t₀ : Fin T) :
    Measure.map (flipErrataSample t₀) (errataMeasure T) = errataMeasure T := by
  let fOuter : (t : Fin T) → Bool → Bool := fun t ↦ if t = t₀ then Bool.not else id
  let flipCoord : (Fin T → Bool) → (Fin T → Bool) := fun ω t ↦ fOuter t (ω t)
  have hf_comp : flipErrataSample t₀ ∘ ErrataSampleSpace.mk =
      ErrataSampleSpace.mk ∘ flipCoord := by
    ext ω t
    dsimp [flipErrataSample, flipCoord, fOuter]
    split_ifs <;> rfl
  have hsf : ∀ t : Fin T, SigmaFinite (Measure.map (fOuter t) fairCoinMeasure) := fun t ↦ by
    dsimp [fOuter]
    split_ifs
    · rw [map_not_fairCoinMeasure]
      infer_instance
    · simp only [Measure.map_id]
      infer_instance
  have hcoord_map :
      Measure.map flipCoord (Measure.pi fun _ : Fin T ↦ fairCoinMeasure) =
        Measure.pi fun _ : Fin T ↦ fairCoinMeasure := by
    rw [Measure.pi_map_pi (fun t ↦ (measurable_of_finite (fOuter t)).aemeasurable)]
    congr 1
    funext t
    dsimp [fOuter]
    split_ifs
    · exact map_not_fairCoinMeasure
    · simp
  rw [errataMeasure, Measure.map_map (measurable_of_finite _) (measurable_errataSampleMk T),
    hf_comp, ← Measure.map_map (measurable_errataSampleMk T) (measurable_of_finite _), hcoord_map]

private lemma flipErrataSample_preimage_filtration {T : ℕ} (t : ℕ) (ht : t < T)
    {s : Set (ErrataSampleSpace T)} (hs : MeasurableSet[errataFiltration T t] s) :
    flipErrataSample ⟨t, ht⟩ ⁻¹' s = s := by
  rw [errataFiltration, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨U, _, rfl⟩ := hs
  ext ω
  simp only [Set.mem_preimage]
  have hfun : errataPrefixProj T t (flipErrataSample ⟨t, ht⟩ ω) = errataPrefixProj T t ω := by
    ext k
    have hne : k.1 ≠ ⟨t, ht⟩ := fun h ↦ by
      have hk_lt : (k.1 : ℕ) < t := k.2
      rw [h] at hk_lt
      exact Nat.lt_irrefl t hk_lt
    simp [errataPrefixProj, flipErrataSample, hne]
  rw [hfun]

/-- Conditional unbiasedness of `errataStepStochGrad` with respect to `errataFiltration T`:
for every `t < T`, `𝔼[errataStepStochGrad T t 0 | ℱ t] = ∇errataZeroObjective(x_t) = 0` a.s. -/
theorem errataStepStochGrad_unbiased (T : ℕ) (x₁ : EuclideanSpace ℝ (Fin 1)) (α β θ eps : ℝ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    {t : ℕ} (ht : t < T) (i : Fin 1) :
    volume[errataStepStochGrad T t i | errataFiltration T t] =ᵐ[volume]
      fun ω ↦ gradient errataZeroObjective
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w
          (fun m j ↦ errataStepStochGrad T m j ω) t).x := by
  have hgrad_zero : (fun ω : ErrataSampleSpace T ↦
      gradient errataZeroObjective
        (efficientAdamRun x₁ α β θ eps T Q_s Q_w
          (fun m j ↦ errataStepStochGrad T m j ω) t).x) = 0 := by
    ext ω j
    rw [errataZeroObjective_gradient]
    rfl
  rw [hgrad_zero]
  have hm_le : errataFiltration T t ≤
      (inferInstance : MeasurableSpace (ErrataSampleSpace T)) :=
    (errataFiltration T).le t
  have hg_meas : Measurable (errataStepStochGrad T t i) :=
    measurable_of_finite _
  have hg_int : Integrable (errataStepStochGrad T t i) volume :=
    Integrable.of_bound hg_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all volume fun ω ↦ errataStepStochGrad_norm_le T t i ω)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hg_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
  simp only [Pi.zero_apply, integral_zero]
  symm
  let φ := flipErrataSample ⟨t, ht⟩
  have hmap : Measure.map φ (volume : Measure (ErrataSampleSpace T)) = volume :=
    map_flipErrataSample ⟨t, ht⟩
  have hpre : φ ⁻¹' s = s := flipErrataSample_preimage_filtration t ht hs
  have hg_neg : ∀ ω, errataStepStochGrad T t i (φ ω) = - errataStepStochGrad T t i ω := by
    intro ω
    ext j
    simp only [errataStepStochGrad, ht, ↓reduceDIte, φ, flipErrataSample, ↓reduceIte,
      errataStochGrad_apply, PiLp.neg_apply]
    cases ω.coord ⟨t, ht⟩ <;> norm_num
  have hint_eq : ∫ ω in s, errataStepStochGrad T t i ω ∂volume =
      - ∫ ω in s, errataStepStochGrad T t i ω ∂volume := by
    calc ∫ ω in s, errataStepStochGrad T t i ω ∂volume
        = ∫ ω in s, errataStepStochGrad T t i ω ∂(Measure.map φ volume) := by rw [hmap]
      _ = ∫ ω in φ ⁻¹' s, errataStepStochGrad T t i (φ ω) ∂volume :=
          setIntegral_map (hm_le s hs)
            (by rw [hmap]; exact hg_meas.stronglyMeasurable.aestronglyMeasurable)
            (measurable_of_finite φ).aemeasurable
      _ = ∫ ω in s, - errataStepStochGrad T t i ω ∂volume := by
          rw [hpre]
          exact setIntegral_congr_ae (hm_le s hs) (ae_of_all volume fun ω _ ↦ hg_neg ω)
      _ = - ∫ ω in s, errataStepStochGrad T t i ω ∂volume := integral_neg _
  have htwo : (2 : ℝ) • ∫ ω in s, errataStepStochGrad T t i ω ∂volume = 0 := by
    rw [two_smul]
    conv_lhs =>
      arg 1
      rw [hint_eq]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

private def errataRademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma errataRademacherSign_sq (b : Bool) : errataRademacherSign b ^ 2 = 1 := by
  cases b <;> norm_num [errataRademacherSign]

private lemma errataRademacherSign_abs (b : Bool) : |errataRademacherSign b| = 1 := by
  cases b <;> norm_num [errataRademacherSign]

private noncomputable def errLowerSeq : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    if errLowerSeq t ≤ 501 then (59 / 20) * |errLowerSeq t - 1|
    else (19 / 20) * (errLowerSeq t - 1) + 1000

private lemma errLowerSeq_zero : errLowerSeq 0 = 0 := rfl

private lemma errLowerSeq_succ (t : ℕ) :
    errLowerSeq (t + 1) =
      if errLowerSeq t ≤ 501 then (59 / 20) * |errLowerSeq t - 1|
      else (19 / 20) * (errLowerSeq t - 1) + 1000 :=
  rfl

private lemma errLowerSeq_nonneg (t : ℕ) : 0 ≤ errLowerSeq t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [errLowerSeq_succ]
    split_ifs with hle
    · positivity
    · linarith

private lemma errLowerSeq_ge_two (t : ℕ) (ht : 2 ≤ t) : 2 ≤ errLowerSeq t := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 1 with rfl | hk1
    · have h1 : errLowerSeq 1 = 59 / 20 := by
        rw [errLowerSeq_succ, errLowerSeq_zero]; norm_num
      rw [errLowerSeq_succ, h1]
      norm_num
    · have hk2 : 2 ≤ errLowerSeq k := ih (by omega)
      rw [errLowerSeq_succ]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · linarith

private lemma errLowerSeq_ge_one (t : ℕ) (ht : 0 < t) : 1 ≤ errLowerSeq t := by
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [errLowerSeq_succ, errLowerSeq_zero]; norm_num
  · exact le_trans (by norm_num) (errLowerSeq_ge_two t (by omega))

private lemma errLowerSeq_seven_gt : (501 : ℝ) < errLowerSeq 7 := by
  have h1 : errLowerSeq 1 = 59 / 20 := by
    rw [errLowerSeq_succ, errLowerSeq_zero]; norm_num
  have h2 : errLowerSeq 2 = (59 / 20) * (59 / 20 - 1) := by
    rw [errLowerSeq_succ, h1]; norm_num
  have h3 : errLowerSeq 3 = (59 / 20) * (errLowerSeq 2 - 1) := by
    rw [errLowerSeq_succ, h2]; norm_num
  have h4 : errLowerSeq 4 = (59 / 20) * (errLowerSeq 3 - 1) := by
    rw [errLowerSeq_succ, h3, h2]; norm_num
  have h5 : errLowerSeq 5 = (59 / 20) * (errLowerSeq 4 - 1) := by
    rw [errLowerSeq_succ, h4, h3, h2]; norm_num
  have h6 : errLowerSeq 6 = (59 / 20) * (errLowerSeq 5 - 1) := by
    rw [errLowerSeq_succ, h5, h4, h3, h2]; norm_num
  have h7 : errLowerSeq 7 = (59 / 20) * (errLowerSeq 6 - 1) := by
    rw [errLowerSeq_succ, h6, h5, h4, h3, h2]; norm_num
  linarith

private lemma errLowerSeq_add_seven_gt (k : ℕ) : (501 : ℝ) < errLowerSeq (7 + k) := by
  induction k with
  | zero => exact errLowerSeq_seven_gt
  | succ k ih =>
    rw [← Nat.add_assoc, errLowerSeq_succ]
    simp only [not_le.mpr ih, ↓reduceIte]
    linarith

private lemma errLowerSeq_add_seven_ge (k : ℕ) :
    19981 * (1 - (19 / 20 : ℝ) ^ k) ≤ errLowerSeq (7 + k) := by
  induction k with
  | zero =>
    have h7 := errLowerSeq_seven_gt
    norm_num
    linarith
  | succ k ih =>
    rw [← Nat.add_assoc, errLowerSeq_succ]
    simp only [not_le.mpr (errLowerSeq_add_seven_gt k), ↓reduceIte, pow_succ']
    linarith

private lemma sum_nineteen_twentieths_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (19 / 20 : ℝ) ^ k ≤ 20 * (1 - (19 / 20 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    linarith

private lemma sum_errLowerSeq_ge : (199270513 : ℝ) ≤ ∑ t ∈ Finset.range 10000, errLowerSeq t := by
  have hadd7 : (199270513 : ℝ) ≤ ∑ k ∈ Finset.range 9993, errLowerSeq (7 + k) := by
    have hle : ∑ k ∈ Finset.range 9993, (19981 * (1 - (19 / 20 : ℝ) ^ k)) ≤
        ∑ k ∈ Finset.range 9993, errLowerSeq (7 + k) :=
      Finset.sum_le_sum fun k _ ↦ errLowerSeq_add_seven_ge k
    have hgeom_le : ∑ k ∈ Finset.range 9993, (19 / 20 : ℝ) ^ k ≤ 20 := by
      have h1 := sum_nineteen_twentieths_le 9993
      have h2 : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ 9993 := by positivity
      have h3 : 1 - (19 / 20 : ℝ) ^ 9993 ≤ 1 := sub_le_self 1 h2
      calc ∑ k ∈ Finset.range 9993, (19 / 20 : ℝ) ^ k
          ≤ 20 * (1 - (19 / 20 : ℝ) ^ 9993) := h1
        _ ≤ 20 * 1 := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 20 := mul_one 20
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum] at hle
    linarith
  have hsplit : ∑ t ∈ Finset.range 10000, errLowerSeq t =
      (∑ t ∈ Finset.range 7, errLowerSeq t) + ∑ k ∈ Finset.range 9993, errLowerSeq (7 + k) := by
    rw [show (10000 : ℕ) = 7 + 9993 by rfl, Finset.sum_range_add]
  have hinit : 0 ≤ ∑ t ∈ Finset.range 7, errLowerSeq t :=
    Finset.sum_nonneg fun t _ ↦ errLowerSeq_nonneg t
  linarith

private lemma counterexample_trajectory_invariants (t : ℕ) (ω : ErrataSampleSpace 10000) :
    let Q_s := piecewiseErrataQuantizer (1 / 20) 1000
    let Q_w := identityQuantizer (EuclideanSpace ℝ (Fin 1))
    let g := fun m k ↦ errataStepStochGrad 10000 m k ω
    let st := efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g t
    st.v 0 0 = 1 ∧
      st.eWorker 0 = 0 ∧
      errLowerSeq t ≤ ‖st.eServer‖ ∧
      ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w g t 0‖ = 1 := by
  let Q_s := piecewiseErrataQuantizer (1 / 20) 1000
  let Q_w := identityQuantizer (EuclideanSpace ℝ (Fin 1))
  let g := fun m k ↦ errataStepStochGrad 10000 m k ω
  let sgn : ℕ → ℝ := fun m ↦ errataRademacherSign (if h : m < 10000 then ω.coord ⟨m, h⟩ else true)
  have hsgn_sq : ∀ m, sgn m ^ 2 = 1 := fun m ↦ errataRademacherSign_sq _
  have hsgn_abs : ∀ m, |sgn m| = 1 := fun m ↦ errataRademacherSign_abs _
  have hα_step : adamAlphaStep 100 10000 = 1 := by
    rw [adamAlphaStep_def]
    have hsq : Real.sqrt ((10000 : ℕ) : ℝ) = 100 := by
      rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hstep_delta : ∀ k : ℕ,
      (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).v 0 0 = 1 →
      (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).v 0 0 = 1 ∧
        adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k 0 = vecOfFn fun _ ↦ -sgn k := by
    intro k hvk
    have hg0 : g k 0 0 = sgn k := rfl
    have hv_succ : (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).v 0 0 = 1 := by
      rw [efficientAdamRun_v_succ, hvk, hg0, hsgn_sq]
      ring
    have hm_succ : (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).m 0 0 =
        sgn k := by
      rw [efficientAdamRun_m_succ, hg0]
      ring
    have hdelta : adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k 0 =
        vecOfFn fun _ ↦ -sgn k := by
      ext j
      rw [Fin.fin_one_eq_zero j, adamDelta_apply, hα_step, hm_succ, hv_succ, Real.sqrt_one,
        vecOfFn_apply]
      ring
    exact ⟨hv_succ, hdelta⟩
  have hstate : ∀ k : ℕ,
      (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).v 0 0 = 1 ∧
        (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).eWorker 0 = 0 ∧
        errLowerSeq k ≤
          |(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).eServer 0| := by
    intro k
    induction k with
    | zero =>
      refine ⟨efficientAdamRun_v_zero _ _ _ _ _ _ _ _ _ 0 0,
        efficientAdamRun_eWorker_zero _ _ _ _ _ _ _ _ _ 0, ?_⟩
      simp [errLowerSeq_zero]
    | succ k ih =>
      obtain ⟨hvk, heWk, heSk⟩ := ih
      obtain ⟨hvk', hdelta⟩ := hstep_delta k hvk
      have hwdelta : adamWorkerDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k 0 =
          vecOfFn fun _ : Fin 1 ↦ sgn k := by
        rw [adamWorkerDelta_def, heWk, add_zero, hdelta]
        dsimp [Q_w]
        rw [identityQuantizer_def]
        ext j
        rw [Fin.fin_one_eq_zero j]
        change - ((vecOfFn fun _ : Fin 1 ↦ -sgn k) 0) = (vecOfFn fun _ : Fin 1 ↦ sgn k) 0
        simp
      have heWk' : (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).eWorker 0 = 0 := by
        rw [efficientAdamRun_eWorker_succ, heWk, add_zero, hdelta, hwdelta]
        ext j
        rw [Fin.fin_one_eq_zero j]
        change - ((vecOfFn fun _ : Fin 1 ↦ -sgn k) 0) -
            (vecOfFn fun _ : Fin 1 ↦ sgn k) 0 =
          (0 : EuclideanSpace ℝ (Fin 1)) 0
        simp
      have hsavg : adamServerAvg 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k =
          vecOfFn fun _ : Fin 1 ↦ sgn k := by
        rw [adamServerAvg_def, Fin.sum_univ_one, hwdelta]
        ext j
        rw [Fin.fin_one_eq_zero j]
        simp
      set e : ℝ := (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).eServer 0
      set y : ℝ := sgn k + e
      have heSk_eq : (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).eServer 0 =
          y - (if |y| ≤ (1000 : ℝ) / 2 then -(2 - (1 / 20 : ℝ)) * y
            else (1 / 20 : ℝ) * y - 1000 * realSign y) := by
        rw [efficientAdamRun_eServer_succ, adamServerBroadcast_def, hsavg]
        change (vecOfFn (fun _ : Fin 1 ↦ sgn k) +
            (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).eServer) 0 -
            Q_s (vecOfFn (fun _ : Fin 1 ↦ sgn k) +
              (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).eServer) 0 = _
        have hy0 : (vecOfFn (fun _ : Fin 1 ↦ sgn k) +
            (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g k).eServer) 0 = y := rfl
        rw [hy0]
        rfl
      have htri : |e| - 1 ≤ |y| := by
        have h1 : |e| - |-sgn k| ≤ |e - (-sgn k)| := abs_sub_abs_le_abs_sub e (-sgn k)
        have h2 : e - (-sgn k) = y := by dsimp [y]; ring
        rw [abs_neg, h2, hsgn_abs] at h1
        exact h1
      have heSk' : errLowerSeq (k + 1) ≤
          |(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).eServer 0| := by
        have hhalf : (1000 : ℝ) / 2 = 500 := by norm_num
        have he_step_abs :
            |(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g (k + 1)).eServer 0| =
              if |y| ≤ 500 then (59 / 20) * |y| else (19 / 20) * |y| + 1000 := by
          rw [heSk_eq, hhalf]
          split_ifs with hle
          · have hsub : y - -(2 - (1 / 20 : ℝ)) * y = (59 / 20) * y := by ring
            rw [hsub, abs_mul, abs_of_nonneg (by norm_num)]
          · have hy_pos : 0 < |y| := by linarith [not_le.mp hle]
            have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
            have hsgn_y : |realSign y| = 1 := by
              rcases lt_or_gt_of_ne hy_ne with hneg | hpos
              · simp [realSign_of_neg hneg]
              · simp [realSign_of_pos hpos]
            have hfac : y - ((1 / 20 : ℝ) * y - 1000 * realSign y) =
                realSign y * ((19 / 20) * |y| + 1000) := by
              have hmul : y = realSign y * |y| := (realSign_mul_abs y).symm
              calc y - ((1 / 20 : ℝ) * y - 1000 * realSign y)
                  = realSign y * |y| -
                      ((1 / 20 : ℝ) * (realSign y * |y|) - 1000 * realSign y) := by rw [← hmul]
                _ = realSign y * ((19 / 20) * |y| + 1000) := by ring
            rw [hfac, abs_mul, hsgn_y, one_mul, abs_of_nonneg (by positivity)]
        rw [errLowerSeq_succ, he_step_abs]
        rcases eq_or_ne k 0 with rfl | hk0
        · have he0 : e = 0 := by simp [e]
          have hy_abs : |y| = 1 := by dsimp [y]; rw [he0, add_zero, hsgn_abs]
          rw [errLowerSeq_zero]
          norm_num [hy_abs]
        · have hge1 : 1 ≤ errLowerSeq k := errLowerSeq_ge_one k (Nat.pos_of_ne_zero hk0)
          have hsub_nn : 0 ≤ errLowerSeq k - 1 := sub_nonneg.mpr hge1
          rw [abs_of_nonneg hsub_nn]
          split_ifs with hseq hle
          · linarith
          · have hy_gt : 500 < |y| := not_le.mp hle
            linarith
          · have hy_ge : 500 < |y| := by linarith [not_le.mp hseq]
            linarith
          · linarith
      exact ⟨hvk', heWk', heSk'⟩
  obtain ⟨hvt, heWt, heSt⟩ := hstate t
  obtain ⟨_, hdelta⟩ := hstep_delta t hvt
  have heS_norm : errLowerSeq t ≤
      ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w g t).eServer‖ := by
    rw [euclidean_fin1_norm]
    exact heSt
  have hdelta_norm : ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w g t 0‖ = 1 := by
    rw [hdelta, euclidean_fin1_norm, vecOfFn_apply, abs_neg, hsgn_abs]
  exact ⟨hvt, heWt, heS_norm, hdelta_norm⟩

/-- Counterexample to the summed virtual-descent drift inequality in `arXiv:2205.14473v1`:
on `EuclideanSpace ℝ (Fin 1)` (`d = 1, N = 1, T = 10000`) with the filtered product fair-coin
probability space `ErrataSampleSpace 10000`, zero objective (`L = 1, F* = 0`), adapted
conditionally unbiased Rademacher stochastic gradients (`G = 1`),
`α = 100, β = 0, θ = 1 / 2, ε = 1`, `Q_w = identityQuantizer` (`δ_w = 1, δ_w' = 0`), and
`Q_s = piecewiseErrataQuantizer (1 / 20) 1000` (`δ_s = 1 / 20, δ_s' = 1000`), the summed drift
`∑ t, M_t` strictly exceeds the claimed upper bound (which omitted `(2 - δ_s)` in front of
`δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)`). -/
theorem lemma7_notation1_counterexample :
    let Q_s := piecewiseErrataQuantizer (1 / 20) 1000
    let Q_w := identityQuantizer (EuclideanSpace ℝ (Fin 1))
    let g := errataStepStochGrad 10000
    let ℱ := errataFiltration 10000
    let η := fun t i (ω : ErrataSampleSpace 10000) (j : Fin 1) ↦
      adamAlphaStep 100 10000 /
        Real.sqrt (adamThetaStep (1 / 2) 10000 *
            (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
              (fun m j' ↦ g m j' ω) t).v i j +
          (1 - adamThetaStep (1 / 2) 10000) *
            max 0 (volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ω))
    adamC2 1 100 0 (1 / 2) 1 1 1 (1 / 20) 1 10000 -
      ((1 - 0) / (2 * 1)) *
        ∑ t ∈ Finset.range 10000, ∑ i : Fin 1,
          ∫ ω, weightedSqNorm (η t i ω)
            (gradient errataZeroObjective
              (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
                (fun m j' ↦ g m j' ω) t).x) ∂volume +
      1 * adamC3 1 0 (1 / 2) 1 1 10000 * 100 * Real.sqrt 10000 *
        (1000 / (1 / 20) + (2 - 1) * 0 / ((1 / 20) * 1)) <
    ∑ t ∈ Finset.range 10000,
      adamNotationMt volume errataZeroObjective 0 100 0 (1 / 2) 1 1 (1 / 20) 1 10000
        Q_s Q_w g t := by
  intro Q_s Q_w g ℱ η
  let F := errataZeroObjective
  have hwsq_zero :
      ∑ t ∈ Finset.range 10000, ∑ i : Fin 1,
        ∫ ω, weightedSqNorm (η t i ω)
          (gradient F
            (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
              (fun m j' ↦ g m j' ω) t).x) ∂volume = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hfn : (fun ω : ErrataSampleSpace 10000 ↦
        weightedSqNorm (η t i ω)
          (gradient F
            (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
              (fun m j' ↦ g m j' ω) t).x)) = fun _ ↦ 0 := by
      ext ω
      rw [weightedSqNorm_def, Fin.sum_univ_one]
      change η t i ω 0 * (gradient errataZeroObjective _ 0) ^ 2 = 0
      rw [errataZeroObjective_gradient]
      simp
    rw [hfn, integral_zero]
  have hmt_ge : ∀ t : ℕ,
      (39 / 20) * errLowerSeq t + 39 / 20 ≤
        adamNotationMt volume F 0 100 0 (1 / 2) 1 1 (1 / 20) 1 10000 Q_s Q_w g t := by
    intro t
    rw [adamNotationMt_def]
    have hpt : ∀ ω : ErrataSampleSpace 10000,
        (39 / 20) * errLowerSeq t + 39 / 20 ≤
          ⟪gradient F
              (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t).x,
              adamDeltaBar 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t⟫_ℝ +
            (1 * (2 - (1 / 20 : ℝ)) / ((1 : ℕ) : ℝ)) *
              ∑ i : Fin 1,
                ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
                    (fun m i ↦ g m i ω) t).eServer‖ *
                  ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t i‖ +
            (1 * (2 - (1 / 20 : ℝ)) * (2 - 1) / ((1 : ℕ) : ℝ)) *
              ∑ i : Fin 1,
                ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t i‖ ^ 2 +
            (1 * (2 - (1 / 20 : ℝ)) * (2 - 1) / ((1 : ℕ) : ℝ) ^ 2) *
              ∑ i : Fin 1, ∑ j : Fin 1,
                ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
                    (fun m i ↦ g m i ω) t).eWorker i‖ *
                  ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t j‖ := by
      intro ω
      obtain ⟨_, heWt, heS_ge, hdelta_norm⟩ := counterexample_trajectory_invariants t ω
      have heS_ge' : errLowerSeq t ≤
          ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t).eServer‖ :=
        heS_ge
      have hdelta_norm' : ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t 0‖ = 1 :=
        hdelta_norm
      have hgrad : gradient F
          (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t).x = 0 :=
        errataZeroObjective_gradient _
      have heW_norm : ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
          (fun m i ↦ g m i ω) t).eWorker 0‖ = 0 := by
        rw [heWt, norm_zero]
      simp only [hgrad, inner_zero_left, zero_add, Fin.sum_univ_one, hdelta_norm', heW_norm,
        Nat.cast_one]
      linarith
    have hint_fin : Integrable (fun ω : ErrataSampleSpace 10000 ↦
        ⟪gradient F
            (efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t).x,
            adamDeltaBar 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t⟫_ℝ +
          (1 * (2 - (1 / 20 : ℝ)) / ((1 : ℕ) : ℝ)) *
            ∑ i : Fin 1,
              ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
                  (fun m i ↦ g m i ω) t).eServer‖ *
                ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t i‖ +
          (1 * (2 - (1 / 20 : ℝ)) * (2 - 1) / ((1 : ℕ) : ℝ)) *
            ∑ i : Fin 1,
              ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t i‖ ^ 2 +
          (1 * (2 - (1 / 20 : ℝ)) * (2 - 1) / ((1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin 1, ∑ j : Fin 1,
              ‖(efficientAdamRun 0 100 0 (1 / 2) 1 10000 Q_s Q_w
                  (fun m i ↦ g m i ω) t).eWorker i‖ *
                ‖adamDelta 0 100 0 (1 / 2) 1 10000 Q_s Q_w (fun m i ↦ g m i ω) t j‖)
        (volume : Measure (ErrataSampleSpace 10000)) :=
      Integrable.of_finite
    calc (39 / 20) * errLowerSeq t + 39 / 20
        = ∫ _ : ErrataSampleSpace 10000, ((39 / 20) * errLowerSeq t + 39 / 20) ∂volume := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) hint_fin hpt
  have hrhs_ge : (388597000 : ℝ) ≤
      ∑ t ∈ Finset.range 10000,
        adamNotationMt volume F 0 100 0 (1 / 2) 1 1 (1 / 20) 1 10000 Q_s Q_w g t := by
    calc (388597000 : ℝ)
        ≤ ∑ t ∈ Finset.range 10000, ((39 / 20) * errLowerSeq t + 39 / 20) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          have hsum := sum_errLowerSeq_ge
          linarith
      _ ≤ ∑ t ∈ Finset.range 10000,
            adamNotationMt volume F 0 100 0 (1 / 2) 1 1 (1 / 20) 1 10000 Q_s Q_w g t :=
          Finset.sum_le_sum fun t _ ↦ hmt_ge t
  have hγ0 : adamGamma 0 (1 / 2) 10000 = 0 := by
    rw [adamGamma_def]
    norm_num
  have hθ1 : adamThetaStep (1 / 2) 10000 = 19999 / 20000 := by
    rw [adamThetaStep_def]
    norm_num
  have hc1_eq : adamC1 0 (1 / 2) 10000 = 1 := by
    rw [adamC1_def, hγ0, hθ1]
    norm_num
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc2_lt : adamC2 1 100 0 (1 / 2) 1 1 1 (1 / 20) 1 10000 < 1326680 := by
    rw [adamC2_def, hγ0, hc1_eq]
    have hsq_gt : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv_lt : (2 * 1 * 1 * 100 : ℝ) / Real.sqrt (1 / 2) < 400 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h1 : (((1 : ℕ) : ℝ) / (1 - Real.sqrt 0)) *
        (((2 - 1) * (2 - 1 / 20) * 100 ^ 2 * 1) /
            (1 / 2 * (1 - Real.sqrt 0) ^ 2 * 1 * (1 / 20)) +
          (2 * 1 * 1 * 100) / Real.sqrt (1 / 2)) < 780400 := by
      norm_num at hdiv_lt ⊢
      linarith
    have hpos1 : 0 ≤ (((1 : ℕ) : ℝ) / (1 - Real.sqrt 0)) *
        (((2 - 1) * (2 - 1 / 20) * 100 ^ 2 * 1) /
            (1 / 2 * (1 - Real.sqrt 0) ^ 2 * 1 * (1 / 20)) +
          (2 * 1 * 1 * 100) / Real.sqrt (1 / 2)) := by
      rw [Real.sqrt_zero]
      positivity
    have h2 : Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2) < 1.7 := by
      norm_num
      linarith
    have hpos2 : 0 ≤ Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2) := by
      norm_num
      linarith
    nlinarith
  have hc3_lt : adamC3 1 0 (1 / 2) 1 1 10000 < 1.85 := by
    rw [adamC3_def, hγ0]
    have hrad : ((1 : ℕ) : ℝ) / (1 / 2 * (1 - Real.sqrt 0) ^ 4) *
        (Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2)) < 1.85 ^ 2 := by
      norm_num
      linarith
    have hpos : 0 ≤ ((1 : ℕ) : ℝ) / (1 / 2 * (1 - Real.sqrt 0) ^ 4) *
        (Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2)) := by
      norm_num
      linarith
    calc Real.sqrt (((1 : ℕ) : ℝ) / (1 / 2 * (1 - Real.sqrt 0) ^ 4) *
          (Real.log (1 + 1 ^ 2 / (1 * ((1 : ℕ) : ℝ))) + (1 / 2) / (1 - 1 / 2)))
        < Real.sqrt (1.85 ^ 2) := Real.sqrt_lt_sqrt hpos hrad
      _ = 1.85 := Real.sqrt_sq (by norm_num)
  have hsq10000 : Real.sqrt 10000 = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hwsq_zero, mul_zero, sub_zero, hsq10000]
  linarith

/-- Existential form of the virtual-descent drift counterexample, explicitly witnessing a
filtered probability space, smooth lower-bounded objective, adapted conditionally unbiased bounded
stochastic gradients, hyperparameters, and measurable global quantization mappings satisfying
every standing assumption of Lemma 7 while violating the uninflated summed drift bound. -/
theorem lemma7_notation1_counterexample_exists :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω) (_ : IsProbabilityMeasure (volume : Measure Ω))
      (ℱ : Filtration ℕ mΩ.toMeasurableSpace)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Q_s Q_w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : ℕ → Fin 1 → Ω → EuclideanSpace ℝ (Fin 1))
      (x₁ : EuclideanSpace ℝ (Fin 1))
      (α β θ eps L Fstar G δ_s δ_s' δ_w δ_w' : ℝ) (T : ℕ),
      0 < T ∧ 0 < α ∧ 0 ≤ β ∧ β < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < eps ∧
        β < 1 - θ / (T : ℝ) ∧
        Differentiable ℝ F ∧ 0 < L ∧
        (∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖) ∧
        (∀ x, Fstar ≤ F x) ∧
        0 < G ∧ Measurable Q_s ∧ Measurable Q_w ∧
        (∀ t < T, ∀ i, StronglyMeasurable[ℱ (t + 1)] (g t i)) ∧
        (∀ t < T, ∀ i ω, ‖g t i ω‖ ≤ G) ∧
        (∀ t < T, ∀ i,
          volume[g t i | ℱ t] =ᵐ[volume]
            fun ω ↦ gradient F
              (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m j ↦ g m j ω) t).x) ∧
        IsQuantizationMap Q_s δ_s δ_s' ∧ δ_s ≤ 1 ∧
        IsQuantizationMap Q_w δ_w δ_w' ∧ δ_w ≤ 1 ∧
        let η := fun t i (ω : Ω) (j : Fin 1) ↦
          adamAlphaStep α T /
            Real.sqrt (adamThetaStep θ T *
                (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m j' ↦ g m j' ω) t).v i j +
              (1 - adamThetaStep θ T) *
                max 0 (volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ω))
        adamC2 1 α β θ eps L G δ_s δ_w T -
          ((1 - β) / (2 * (1 : ℕ))) *
            ∑ t ∈ Finset.range T, ∑ i : Fin 1,
              ∫ ω, weightedSqNorm (η t i ω)
                (gradient F
                  (efficientAdamRun x₁ α β θ eps T Q_s Q_w
                    (fun m j' ↦ g m j' ω) t).x) ∂volume +
          L * adamC3 1 β θ eps G T * α * Real.sqrt T *
            (δ_s' / δ_s + (2 - δ_w) * δ_w' / (δ_s * δ_w)) <
        ∑ t ∈ Finset.range T,
          adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g t := by
  have hQs_meas : Measurable (piecewiseErrataQuantizer (1 / 20) 1000) := by
    unfold piecewiseErrataQuantizer
    refine measurable_vecOfFn fun _ ↦ ?_
    have h0 : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp h0) measurable_const)
      (measurable_const.mul h0)
      ((measurable_const.mul h0).sub (measurable_const.mul (measurable_realSign.comp h0)))
  refine ⟨ErrataSampleSpace 10000, inferInstance, inferInstance, errataFiltration 10000,
    errataZeroObjective, piecewiseErrataQuantizer (1 / 20) 1000,
    identityQuantizer (EuclideanSpace ℝ (Fin 1)), errataStepStochGrad 10000,
    0, 100, 0, 1 / 2, 1, 1, 0, 1, 1 / 20, 1000, 1, 0, 10000, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, errataZeroObjective_differentiable, by norm_num,
    errataZeroObjective_lipschitz, errataZeroObjective_lower_bound, by norm_num,
    hQs_meas, measurable_identityQuantizer _,
    fun t ht i ↦ stronglyMeasurable_errataStepStochGrad 10000 ht i,
    fun t _ i ω ↦ errataStepStochGrad_norm_le 10000 t i ω,
    fun t ht i ↦ errataStepStochGrad_unbiased 10000 0 100 0 (1 / 2) 1
      (piecewiseErrataQuantizer (1 / 20) 1000) (identityQuantizer (EuclideanSpace ℝ (Fin 1))) ht i,
    piecewiseErrataQuantizer_counterexample_isQuantizationMap, by norm_num,
    identityQuantizer_isQuantizationMap (EuclideanSpace ℝ (Fin 1)), by norm_num, ?_⟩
  simpa using lemma7_notation1_counterexample

end Papers.arxiv_2205_14473

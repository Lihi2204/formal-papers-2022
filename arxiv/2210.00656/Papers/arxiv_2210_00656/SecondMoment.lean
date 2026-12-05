module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.CentralAsymptotics
public import Papers.arxiv_2210_00656.PeripheralRegimes
public import Papers.arxiv_2210_00656.SecondMomentCentral
public import Papers.arxiv_2210_00656.ModularLimit
public import PaperLib.Probability.Concentration.Cantelli

/-!
# Second-Moment Asymptotics and Positive Limiting Probability

This module completes under standard Lean axioms the second-moment analysis for the number
`Z_n = perfectPartitionCount ν n X` of perfect ordered partitions of `Fin n` into `ν` nonempty
parts under `uniformIccPiMeasure n (M n)` in Boris Pittel, *Perfect partitions of a random set of
integers* (`arXiv:2210.00656`).

Combining the central second-moment Gaussian upper bound (`SecondMomentCentral`) with the
supercritical peripheral-and-tail negligibility above `secondMomentThreshold ν`
(`SecondMomentPeripheral`) and the first-moment asymptotic (`CentralAsymptotics` and
`PeripheralRegimes`) yields `𝔼[Z_n^2] ≤ (ν^2 + ε) (𝔼[Z_n])^2` and `limsup (𝔼[Z_n^2] / (𝔼[Z_n])^2)
≤ ν^2`. Applying the Cantelli–Paley–Zygmund inequality
(`PaperLib.Probability.Concentration.Cantelli`)
establishes the limiting lower probability bound `(1 - δ)^2 / ((1 - δ)^2 + ν^2)` for
`Z_n ≥ δ 𝔼[Z_n]` (as well as the sharper Cantelli bound `(1 - δ)^2 / ((1 - δ)^2 + ν^2 - 1)` and
exponential-count concentration with asymptotic probability at least `(1 + ν^2)⁻¹`), strictly below
the modular divisibility upper limit `ν⁻¹` from `ModularLimit`.

## Main declarations

* `eventually_integral_sq_perfectPartitionCount_le_asymptotic`: asymptotic second-moment upper
  bound `𝔼[Z_n^2] ≤ (1 + ε) (ν * firstMomentAsymptotic ν n (M n))^2`.
* `eventually_integral_sq_div_sq_integral_le` and `limsup_integral_sq_div_sq_integral_le`:
  second-to-first-moment ratio bounds `𝔼[Z_n^2] ≤ (ν^2 + ε) (𝔼[Z_n])^2` and
  `limsup (𝔼[Z_n^2] / (𝔼[Z_n])^2) ≤ ν^2`.
* `eventually_prob_perfectPartitionCount_ge_cantelli`,
  `eventually_prob_perfectPartitionCount_ge_mul_expectation`,
  `liminf_prob_perfectPartitionCount_ge_cantelli`,
  `liminf_prob_perfectPartitionCount_ge_mul_expectation`,
  `exists_exp_liminf_prob_perfectPartitionCount_ge`,
  `exists_exp_eventually_prob_perfectPartitionCount_ge`: Cantelli–Paley–Zygmund concentration lower
  bounds for `Z_n ≥ δ 𝔼[Z_n]` and exponentially many perfect partitions `Z_n ≥ exp(c n)`.
* `limsup_prob_pos_perfectPartitionCount_le` and
  `liminf_prob_perfectPartitionCount_ge_lt_limsup_dvd_sum`: comparison of the `(1 + ν^2)⁻¹`
  limiting probability lower bound with the modular divisibility upper bound `ν⁻¹`.
* `secondMoment_witness_three`: concrete intended-domain witness for `ν = 3` along
  `M = expScaleSeq (1 / 20)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`):
* Section 1, lines 117–120 ( and following remark).
* Section 4, lines 1048–1055 and 1281–1292 ( and concluding Cantelli step).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Second-moment asymptotic upper bound -/

private lemma secondMomentScale_le_mul_asymptotic_sq {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    ((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1) ≤
      ((2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
          ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2)) *
        ((ν : ℝ) * firstMomentAsymptotic ν n M) ^ 2 := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hc_pos : 0 < secondMomentCoeff M := secondMomentCoeff_pos hM
  have hc_le : secondMomentCoeff M ≤ 1 := secondMomentCoeff_le_one hM
  have hν_sub_nn : 0 ≤ (ν : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (ν : ℝ) := Nat.one_le_cast.mpr hν
    linarith
  have hpow_sq :
      ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) ^ 2 = (ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1)) := by
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm (ν - 1) 2]
  have hrpow_sq :
      ((2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2)) ^ 2 =
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1) *
          (n : ℝ) ^ ((ν : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (((ν : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = (ν : ℝ) - 1 by push_cast; ring,
      ← Real.mul_rpow (by positivity) hn_pos.le]
  have hcoeff_le :
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1) ≤
        (2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hν_sub_nn
    calc
      2 * Real.pi * (ν : ℝ) * secondMomentCoeff M ≤ 2 * Real.pi * (ν : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = 2 * Real.pi * (ν : ℝ) := mul_one _
  have hA_sq :
      ((ν : ℝ) * firstMomentAsymptotic ν n M) ^ 2 =
        (((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)) *
          ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2 /
            (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1)) := by
    rw [firstMomentAsymptotic_def, mul_pow, mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul,
      mul_comm n 2, mul_comm (ν - 1) 2, hrpow_sq]
    ring
  have hnum_pos : 0 < (ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2 := by positivity
  have hden_pos : 0 < (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1) := by
    positivity
  have hscale_nn :
      0 ≤ ((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1) := by
    positivity
  rw [hA_sq]
  have hprod :
      ((2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
          ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2)) *
        ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2 /
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1)) =
        (2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1) := by
    field_simp [hnum_pos.ne', hden_pos.ne']
  have hone_le :
      1 ≤ (2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1) :=
    (one_le_div hden_pos).mpr hcoeff_le
  calc
    ((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)
        = (((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)) * 1 := by
          ring
    _ ≤ (((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)) *
          ((2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
            (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hone_le hscale_nn
    _ = ((2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
            ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2)) *
          ((((ν : ℝ) ^ (2 * n) / (M : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)) *
            ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2 /
              (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ ((ν : ℝ) - 1))) := by
          rw [← hprod]; ring

private lemma tendsto_secondMomentPeripheral_div_asymptotic {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (((2 * Real.pi) ^ (2 * ν))⁻¹ *
        ∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)‖ ^ n) /
        ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2)
      atTop (𝓝 0) := by
  let C : ℝ := ((2 * Real.pi) ^ (2 * ν))⁻¹ *
    ((2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
      ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2))
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_nn : 0 ≤ C := by positivity
  have hupper : Tendsto (fun n : ℕ ↦ C *
      ((∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
          ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
            ∂uniformIccMeasure (M n)‖ ^ n) /
        (((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_setIntegral_sdiff_secondMomentCentralSet_div hν hM hreg).const_mul C
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with n
    have hint_nn : 0 ≤ ∫ p in (fourierCube ν ×ˢ fourierCube ν) \
        secondMomentCentralSet ν n (M n),
        ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
          ∂uniformIccMeasure (M n)‖ ^ n :=
      setIntegral_nonneg
        (((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)).diff
          (measurableSet_secondMomentCentralSet ν n (M n)))
        fun _ _ ↦ by positivity
    exact div_nonneg (mul_nonneg (by positivity) hint_nn) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
    have hA_pos : 0 < ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 :=
      pow_pos (mul_pos hν_pos (firstMomentAsymptotic_pos (by omega) hn1 hMn1)) 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
    set S₂ : ℝ := ((ν : ℝ) ^ (2 * n) / (M n : ℝ) ^ (2 * (ν - 1))) / (n : ℝ) ^ ((ν : ℝ) - 1)
    have hS₂_pos : 0 < S₂ := by positivity
    have hscale := secondMomentScale_le_mul_asymptotic_sq (by omega : 1 ≤ ν) hn1 hMn1
    have hint_nn : 0 ≤ ∫ p in (fourierCube ν ×ˢ fourierCube ν) \
        secondMomentCentralSet ν n (M n),
        ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
          ∂uniformIccMeasure (M n)‖ ^ n :=
      setIntegral_nonneg
        (((measurableSet_fourierCube ν).prod (measurableSet_fourierCube ν)).diff
          (measurableSet_secondMomentCentralSet ν n (M n)))
        fun _ _ ↦ by positivity
    have hdiv_le : S₂ / ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 ≤
        (2 * Real.pi * (ν : ℝ)) ^ ((ν : ℝ) - 1) /
          ((ν : ℝ) ^ 2 * ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) ^ 2) :=
      (div_le_iff₀ hA_pos).mpr hscale
    calc
      (((2 * Real.pi) ^ (2 * ν))⁻¹ * ∫ p in (fourierCube ν ×ˢ fourierCube ν) \
            secondMomentCentralSet ν n (M n),
            ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
              ∂uniformIccMeasure (M n)‖ ^ n) /
          ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2
          = ((2 * Real.pi) ^ (2 * ν))⁻¹ * (S₂ / ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2) *
              ((∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
                  ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
                    ∂uniformIccMeasure (M n)‖ ^ n) / S₂) := by
            field_simp [hS₂_pos.ne', hA_pos.ne']
      _ ≤ C * ((∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
                  ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
                    ∂uniformIccMeasure (M n)‖ ^ n) / S₂) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hint_nn hS₂_pos.le)
            simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hdiv_le
              (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ (2 * ν))⁻¹)

/-- Asymptotic second-moment upper bound: for `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n)` above
`secondMomentThreshold ν`, `𝔼[Z_n^2] ≤ (1 + ε) (ν * firstMomentAsymptotic ν n (M n))^2`
eventually for every `ε > 0`. -/
theorem eventually_integral_sq_perfectPartitionCount_le_asymptotic {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n) ≤
        (1 + ε) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcent := eventually_setIntegral_secondMomentCentralSet_le (by omega : 2 ≤ ν) hM
    (half_pos hε)
  have hper := (tendsto_secondMomentPeripheral_div_asymptotic hν hM hreg).eventually
    (ge_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hcent, hper]
    with n hn1 hMn1 hcent_n hper_n
  have hA_pos : 0 < ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 :=
    pow_pos (mul_pos hν_pos (firstMomentAsymptotic_pos (by omega) hn1 hMn1)) 2
  have hsplit := integral_sq_perfectPartitionCount_le_add ν hn1 (M n)
    (measurableSet_secondMomentCentralSet ν n (M n)) (secondMomentCentralSet_subset ν n (M n))
  have hper_le :
      ((2 * Real.pi) ^ (2 * ν))⁻¹ *
          ∫ p in (fourierCube ν ×ˢ fourierCube ν) \ secondMomentCentralSet ν n (M n),
            ‖∫ η, perfectCharKernel ν p.1 η * starRingEnd ℂ (perfectCharKernel ν p.2 η)
              ∂uniformIccMeasure (M n)‖ ^ n ≤
        (ε / 2) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 :=
    (div_le_iff₀ hA_pos).mp hper_n
  linarith

/-! ### First-moment asymptotic and exponential growth in the second-moment regime -/

private lemma firstMomentMainScale_le_mul_asymptotic {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    firstMomentMainScale ν n M ≤
      ((2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) *
        firstMomentAsymptotic ν n M := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_pos : 0 < secondMomentCoeff M := secondMomentCoeff_pos hM
  have hc_le : secondMomentCoeff M ≤ 1 := secondMomentCoeff_le_one hM
  have hexp_nn : 0 ≤ ((ν : ℝ) - 1) / 2 := by
    have h1 : (1 : ℝ) ≤ (ν : ℝ) := Nat.one_le_cast.mpr hν
    linarith
  have hrpow_le :
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) ≤
        (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hexp_nn
    calc
      2 * Real.pi * (ν : ℝ) * secondMomentCoeff M ≤ 2 * Real.pi * (ν : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
      _ = 2 * Real.pi * (ν : ℝ) := mul_one _
  have hsplit :
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2) =
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((ν : ℝ) - 1) / 2) :=
    Real.mul_rpow (by positivity) hn_pos.le
  have hν_rpow : 0 < (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hν_pos _
  have hden_pos : 0 < (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) := by
    positivity
  have hn_rpow : 0 < (n : ℝ) ^ (((ν : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hmain_nn : 0 ≤ firstMomentMainScale ν n M := by
    rw [firstMomentMainScale_def]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    positivity
  rw [firstMomentAsymptotic_def, firstMomentMainScale_def, hsplit]
  have h_id :
      ((2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) *
          (((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) *
            ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
              ((2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) *
                (n : ℝ) ^ (((ν : ℝ) - 1) / 2)))) =
        (((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2)) *
          ((2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) /
            (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2)) := by
    field_simp [hν_rpow.ne', hden_pos.ne', hn_rpow.ne']
  rw [h_id]
  exact le_mul_of_one_le_right (by simpa only [firstMomentMainScale_def] using hmain_nn)
    ((one_le_div hden_pos).mpr hrpow_le)

private lemma mul_asymptotic_le_firstMomentMainScale {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) / (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2)) *
        firstMomentMainScale ν n M ≤
      firstMomentAsymptotic ν n M := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hK_pos :
      0 < (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
    positivity
  have h := mul_le_mul_of_nonneg_left (firstMomentMainScale_le_mul_asymptotic hν hn hM)
    (inv_nonneg.mpr hK_pos.le)
  rw [inv_mul_cancel_left₀ hK_pos.ne'] at h
  rwa [inv_div] at h

private lemma tendsto_firstMoment_div_asymptotic_of_secondMoment {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic ν n (M n))
      atTop (𝓝 1) := by
  have hreg_unr :
      (∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
        (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) := by
    rcases hreg with ⟨κ, hκ, hlim⟩ | hlim
    · refine Or.inl ⟨κ, ?_, hlim⟩
      rcases eq_or_lt_of_le hν with rfl | hν4
      · exact Or.inl ⟨rfl, lt_trans two_div_log_three_lt_secondMomentThreshold hκ⟩
      · exact Or.inr ⟨hν4, lt_trans (two_div_criticalEta_lt_secondMomentThreshold hν4) hκ⟩
    · exact Or.inr ⟨hν, hlim⟩
  have hper_main :=
    tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_unrestricted hM hreg_unr
  have hlog_sq_zero : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using tendsto_log_div_sqrt_nat.pow 2
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsmall_ev :
      ∀ᶠ n : ℕ in atTop,
        (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < 4 * Real.pi ^ 2 * (M n : ℝ) ^ 2 := by
    have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
    have hnu_lim : Tendsto (fun n : ℕ ↦ (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_sq_zero.const_mul (ν : ℝ)
    have hnu0 := hnu_lim.eventually (gt_mem_nhds h4pi)
    filter_upwards [hM.eventually_ge_atTop 1, hnu0] with n hMn1 hlt
    have hMn1R : (1 : ℝ) ≤ (M n : ℝ) := Nat.one_le_cast.mpr hMn1
    have h1_le_sq : (1 : ℝ) ≤ (M n : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hsdiff_eq :
      ∀ᶠ n : ℕ in atTop,
        fourierCube ν \ centralUnion ν n (M n) = reducedPeripheralSet ν n (M n) := by
    filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hsmall_ev]
      with n hn1 hMn1 hsmall
    have hcu := centralUnion_eq_reducedCoord_sublevel (by omega : 1 ≤ ν) hn1 hMn1 hsmall
    rw [← fourierCube_sdiff_reducedPeripheralSet_eq ν n (M n)] at hcu
    ext x
    simp only [Set.mem_sdiff, hcu, not_and, not_not]
    constructor
    · rintro ⟨hx_cube, hx_not⟩
      by_contra hnot
      exact hnot (hx_not hx_cube)
    · intro hx_red
      exact ⟨reducedPeripheralSet_subset_fourierCube ν n (M n) hx_red, fun _ ↦ hx_red⟩
  let C : ℝ := ((2 * Real.pi) ^ ν)⁻¹ *
    ((2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2))
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hper_asymp :
      Tendsto (fun n : ℕ ↦
        (((2 * Real.pi) ^ ν)⁻¹ *
          ∫ x in fourierCube ν \ centralUnion ν n (M n),
            ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
          firstMomentAsymptotic ν n (M n))
        atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ C *
        ((∫ x in reducedPeripheralSet ν n (M n),
            ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
          firstMomentMainScale ν n (M n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hper_main.const_mul C
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
      have hA_pos := firstMomentAsymptotic_pos (by omega : 1 ≤ ν) hn1 hMn1
      have hint_nn : 0 ≤ ∫ x in fourierCube ν \ centralUnion ν n (M n),
          ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n :=
        setIntegral_nonneg
          ((measurableSet_fourierCube ν).diff (measurableSet_centralUnion ν n (M n)))
          (fun _ _ ↦ pow_nonneg (norm_nonneg _) n)
      exact div_nonneg (mul_nonneg (by positivity) hint_nn) hA_pos.le
    · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hsdiff_eq]
        with n hn1 hMn1 hseq
      rw [hseq]
      have hA_pos := firstMomentAsymptotic_pos (by omega : 1 ≤ ν) hn1 hMn1
      have hS_pos : 0 < firstMomentMainScale ν n (M n) := by
        rw [firstMomentMainScale_def]
        have := Nat.cast_pos (α := ℝ).mpr hn1
        have := Nat.cast_pos (α := ℝ).mpr hMn1
        positivity
      have hint_nn : 0 ≤ ∫ x in reducedPeripheralSet ν n (M n),
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n :=
        setIntegral_nonneg (measurableSet_reducedPeripheralSet ν n (M n))
          (fun _ _ ↦ pow_nonneg (norm_nonneg _) n)
      have hdiv_le :
          firstMomentMainScale ν n (M n) / firstMomentAsymptotic ν n (M n) ≤
            (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) :=
        (div_le_iff₀ hA_pos).mpr (firstMomentMainScale_le_mul_asymptotic (by omega) hn1 hMn1)
      calc
        (((2 * Real.pi) ^ ν)⁻¹ *
            ∫ x in reducedPeripheralSet ν n (M n),
              ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
            firstMomentAsymptotic ν n (M n)
            = ((2 * Real.pi) ^ ν)⁻¹ *
                (firstMomentMainScale ν n (M n) / firstMomentAsymptotic ν n (M n)) *
                ((∫ x in reducedPeripheralSet ν n (M n),
                    ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
                  firstMomentMainScale ν n (M n)) := by
              field_simp [hS_pos.ne', hA_pos.ne']
        _ ≤ C * ((∫ x in reducedPeripheralSet ν n (M n),
                    ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
                  firstMomentMainScale ν n (M n)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hint_nn hS_pos.le)
              simpa only [C, mul_assoc] using
                mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ ν)⁻¹)
  have hcent := tendsto_centralUnion_div_firstMomentAsymptotic (by omega : 2 ≤ ν) hM
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦
        (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
            firstMomentAsymptotic ν n (M n) -
          (((2 * Real.pi) ^ ν)⁻¹ *
            (∫ x in centralUnion ν n (M n),
              (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
            firstMomentAsymptotic ν n (M n))
        atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hper_asymp)
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
      have hA_pos := firstMomentAsymptotic_pos (by omega : 1 ≤ ν) hn1 hMn1
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hA_pos]
      exact div_le_div_of_nonneg_right
        (abs_integral_perfectPartitionCount_sub_setIntegral_le ν hn1 (M n)
          (measurableSet_centralUnion ν n (M n)) (centralUnion_subset_fourierCube ν n (M n)))
        hA_pos.le
  simpa using hdiff_zero.add hcent

private lemma exists_exp_le_integral_perfectPartitionCount_of_secondMoment {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) := by
  have hexp_main :
      ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
        Real.exp (c₀ * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) := by
    rcases hreg with ⟨κ, hκ, hlim⟩ | hlim
    · refine exists_exp_le_firstMomentMainScale hM ?_ hlim
      rcases eq_or_lt_of_le hν with rfl | hν4
      · exact Or.inl ⟨rfl, lt_trans two_div_log_three_lt_secondMomentThreshold hκ⟩
      · exact Or.inr ⟨hν4, lt_trans (two_div_criticalEta_lt_secondMomentThreshold hν4) hκ⟩
    · exact exists_exp_le_firstMomentMainScale_of_atTop (by omega) hM hlim
  obtain ⟨c₀, hc₀_pos, hexp_c₀⟩ := hexp_main
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ :=
    ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) / (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2)) / 2
  have hK_pos : 0 < K := by positivity
  have hhalf :
      ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * firstMomentAsymptotic ν n (M n) ≤
          ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) := by
    have hgt := (tendsto_firstMoment_div_asymptotic_of_secondMoment hν hM hreg).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hgt] with n hn1 hMn1 hratio
    exact (le_div_iff₀ (firstMomentAsymptotic_pos (by omega) hn1 hMn1)).mp hratio.le
  have hexp_big :
      Tendsto (fun n : ℕ ↦ Real.exp ((c₀ / 2) * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (half_pos hc₀_pos) tendsto_natCast_atTop_atTop)
  refine ⟨c₀ / 2, half_pos hc₀_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hexp_c₀, hhalf,
    hexp_big.eventually_ge_atTop K⁻¹] with n hn1 hMn1 hexp_m hE_ge hK_le
  have hA_ge := mul_asymptotic_le_firstMomentMainScale (by omega : 1 ≤ ν) hn1 hMn1
  have hK_mul : 1 ≤ K * Real.exp ((c₀ / 2) * (n : ℝ)) := by
    calc
      1 = K * K⁻¹ := (mul_inv_cancel₀ hK_pos.ne').symm
      _ ≤ K * Real.exp ((c₀ / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left hK_le hK_pos.le
  calc
    Real.exp ((c₀ / 2) * (n : ℝ))
        = Real.exp ((c₀ / 2) * (n : ℝ)) * 1 := by ring
    _ ≤ Real.exp ((c₀ / 2) * (n : ℝ)) * (K * Real.exp ((c₀ / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hK_mul (Real.exp_pos _).le
    _ = K * Real.exp (c₀ * (n : ℝ)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ K * firstMomentMainScale ν n (M n) := mul_le_mul_of_nonneg_left hexp_m hK_pos.le
    _ = (1 / 2 : ℝ) * (((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
          (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2)) * firstMomentMainScale ν n (M n)) := by
        simp only [K]; ring
    _ ≤ (1 / 2 : ℝ) * firstMomentAsymptotic ν n (M n) :=
        mul_le_mul_of_nonneg_left hA_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ ≤ ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) := hE_ge

/-! ### Second-to-first-moment ratio bounds -/

/-- Eventual second-to-first-moment ratio bound: for `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n)` above
`secondMomentThreshold ν`, `𝔼[Z_n^2] ≤ (ν^2 + ε) (𝔼[Z_n])^2` eventually for every `ε > 0`. -/
theorem eventually_integral_sq_div_sq_integral_le {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n) ≤
        ((ν : ℝ) ^ 2 + ε) *
          (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) ^ 2 := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν2_pos : (0 : ℝ) < (ν : ℝ) ^ 2 := sq_pos_of_pos hν_pos
  let δ : ℝ := ε / (2 * (ν : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hsq_asymp := eventually_integral_sq_perfectPartitionCount_le_asymptotic hν hM hreg hδ_pos
  have hratio_lim := tendsto_firstMoment_div_asymptotic_of_secondMoment hν hM hreg
  have hcoeff_lim :
      Tendsto (fun n : ℕ ↦
        (1 + δ) * (ν : ℝ) ^ 2 /
          ((∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
            firstMomentAsymptotic ν n (M n)) ^ 2)
        atTop (𝓝 ((1 + δ) * (ν : ℝ) ^ 2)) := by
    have h1 := hratio_lim.pow 2
    rw [one_pow] at h1
    simpa only [inv_one, mul_one, ← div_eq_mul_inv] using
      (h1.inv₀ one_ne_zero).const_mul ((1 + δ) * (ν : ℝ) ^ 2)
  have htarget : (1 + δ) * (ν : ℝ) ^ 2 < (ν : ℝ) ^ 2 + ε := by
    have hmul : δ * (ν : ℝ) ^ 2 = ε / 2 := by simp only [δ]; field_simp
    linarith
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hsq_asymp,
    hratio_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hcoeff_lim.eventually (gt_mem_nhds htarget)] with n hn1 hMn1 hsq hratio_pos hcoeff_le
  have hA_pos : 0 < firstMomentAsymptotic ν n (M n) :=
    firstMomentAsymptotic_pos (by omega) hn1 hMn1
  have hE_pos : 0 < ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) :=
    (div_pos_iff_of_pos_right hA_pos).mp hratio_pos
  have hid :
      (1 + δ) * ((ν : ℝ) * firstMomentAsymptotic ν n (M n)) ^ 2 =
        ((1 + δ) * (ν : ℝ) ^ 2 /
          ((∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
            firstMomentAsymptotic ν n (M n)) ^ 2) *
          (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) ^ 2 := by
    field_simp [hA_pos.ne', hE_pos.ne']
  exact hsq.trans (hid ▸ mul_le_mul_of_nonneg_right hcoeff_le.le (sq_nonneg _))

/-- Asymptotic `limsup` bound on the second-to-first-moment ratio:
`limsup_{n → ∞} 𝔼[Z_n^2] / (𝔼[Z_n])^2 ≤ ν^2` whenever `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n)`
exceeds `secondMomentThreshold ν`. -/
theorem limsup_integral_sq_div_sq_integral_le {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    Filter.limsup (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n)) /
        (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) ^ 2) atTop ≤
      (ν : ℝ) ^ 2 := by
  let g : ℕ → ℝ := fun n ↦
    (∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n)) /
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) ^ 2
  have hcob : IsCoboundedUnder (· ≤ ·) atTop g :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine limsup_le_of_le hcob ?_
  filter_upwards [eventually_integral_sq_div_sq_integral_le hν hM hreg hε] with n hle
  rcases eq_or_lt_of_le (sq_nonneg
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n))) with h0 | hpos
  · simp only [← h0, div_zero]
    positivity
  · exact (div_le_iff₀ hpos).mpr hle

/-! ### Cantelli–Paley–Zygmund lower probability bounds -/

private lemma measureReal_uniformIccPiMeasure_le_one (n M : ℕ) (E : Set (Fin n → ℤ)) :
    (uniformIccPiMeasure n M).real E ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have huniv : (uniformIccPiMeasure 0 0) Set.univ ≤ 1 := by
        rw [uniformIccPiMeasure_def, Measure.pi_univ, Fintype.prod_empty]
      exact (measureReal_mono (Set.subset_univ E)).trans
        (by rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top huniv)
    · have hz : uniformIccPiMeasure n 0 = 0 := by
        rw [uniformIccPiMeasure_def]
        ext s _
        let f : Fin n → Measure ℤ := fun _ ↦ uniformIccMeasure 0
        have hm0 : (Measure.pi f) Set.univ = 0 := by
          rw [Measure.pi_univ]
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩)
            (by simp [f, uniformIccMeasure_zero])
        exact le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq hm0) bot_le
      rw [hz, measureReal_zero]
      exact zero_le_one
  · have : IsProbabilityMeasure (uniformIccPiMeasure n M) :=
      isProbabilityMeasure_uniformIccPiMeasure n hM
    exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ

/-- Sharper Cantelli eventual probability lower bound: for `3 ≤ ν`, `M(n) → ∞`, `n / log M(n)`
above `secondMomentThreshold ν`, `δ ∈ (0, 1)`, and `ε > 0`, eventually
`(1 - δ)^2 / ((1 - δ)^2 + ν^2 - 1) - ε ≤ P(Z_n ≥ δ 𝔼[Z_n])`. -/
theorem eventually_prob_perfectPartitionCount_ge_cantelli {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) - ε ≤
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
            (perfectPartitionCount ν n X : ℝ)} := by
  have hν_cast : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hθ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hθ_sq : 0 < (1 - δ) ^ 2 := sq_pos_of_pos hθ_pos
  have hden₀ : 0 < (1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1) := by nlinarith
  let φ : ℝ → ℝ := fun η ↦ (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1 + η))
  have hφ_cont : ContinuousAt φ 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.add continuousAt_id))
      (by simpa using hden₀.ne')
  have hφ_lt : φ 0 - ε < φ 0 := by linarith
  obtain ⟨η, hη_pos, hη_bound⟩ :=
    Metric.eventually_nhds_iff.mp (hφ_cont.tendsto.eventually (lt_mem_nhds hφ_lt))
  have hη_le : (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) - ε ≤ φ (η / 2) := by
    have hdist : dist (η / 2) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]
      linarith
    have h0 : φ 0 = (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) := by
      simp [φ]
    rw [← h0]
    exact (hη_bound hdist).le
  have hE_exp := exists_exp_le_integral_perfectPartitionCount_of_secondMoment hν hM hreg
  obtain ⟨c, _, hc_ev⟩ := hE_exp
  have hsq_ev := eventually_integral_sq_div_sq_integral_le hν hM hreg (half_pos hη_pos)
  filter_upwards [hM.eventually_ge_atTop 1, hc_ev, hsq_ev] with n hMn1 hE_ge hsq_le
  have : IsProbabilityMeasure (uniformIccPiMeasure n (M n)) :=
    isProbabilityMeasure_uniformIccPiMeasure n hMn1
  have hm_pos : 0 < ∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n) :=
    lt_of_lt_of_le (Real.exp_pos _) hE_ge
  have hLp := memLp_perfectPartitionCount ν n (M n)
  have hcpz := cantelli_paley_zygmund_ge hLp hm_pos hδ.2
  have hvar_eq :
      variance (fun X ↦ (perfectPartitionCount ν n X : ℝ)) (uniformIccPiMeasure n (M n)) =
        (∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n)) -
          (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) ^ 2 :=
    variance_eq_sub hLp
  set E : ℝ := ∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)
  set V : ℝ := variance (fun X ↦ (perfectPartitionCount ν n X : ℝ)) (uniformIccPiMeasure n (M n))
  have hV_le : V ≤ ((ν : ℝ) ^ 2 - 1 + η / 2) * E ^ 2 := by
    rw [hvar_eq]
    linarith
  have hden_pos : 0 < V + (1 - δ) ^ 2 * E ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg _ _) (mul_pos hθ_sq (sq_pos_of_pos hm_pos))
  have hden_le : V + (1 - δ) ^ 2 * E ^ 2 ≤ ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1 + η / 2)) * E ^ 2 := by
    linarith
  have hratio_ge :
      φ (η / 2) ≤ (1 - δ) ^ 2 * E ^ 2 / (V + (1 - δ) ^ 2 * E ^ 2) := by
    have hE2_ne : E ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
    have h_eq :
        φ (η / 2) =
          (1 - δ) ^ 2 * E ^ 2 / (((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1 + η / 2)) * E ^ 2) := by
      simp only [φ]
      field_simp [hE2_ne]
    rw [h_eq]
    exact div_le_div_of_nonneg_left (mul_nonneg hθ_sq.le (sq_nonneg E)) hden_pos hden_le
  exact hη_le.trans (hratio_ge.trans hcpz)

/-- Eventual probability lower bound matching the classical second-moment Cantelli/Paley–Zygmund
estimate: `(1 - δ)^2 / ((1 - δ)^2 + ν^2) - ε ≤ P(Z_n ≥ δ 𝔼[Z_n])` eventually. -/
theorem eventually_prob_perfectPartitionCount_ge_mul_expectation {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) - ε ≤
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
            (perfectPartitionCount ν n X : ℝ)} := by
  have hν_cast : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hθ_sq : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  have hden₀ : 0 < (1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1) := by nlinarith
  have hcmp :
      (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) ≤
        (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) :=
    div_le_div_of_nonneg_left hθ_sq hden₀ (by linarith)
  filter_upwards [eventually_prob_perfectPartitionCount_ge_cantelli hν hM hreg hδ hε]
    with n hn
  linarith

/-- Liminf Cantelli probability lower bound: for `3 ≤ ν`, `M(n) → ∞`, `n / log M(n)` above
`secondMomentThreshold ν`, and `δ ∈ (0, 1)`,
`(1 - δ)^2 / ((1 - δ)^2 + ν^2 - 1) ≤ liminf_{n → ∞} P(Z_n ≥ δ 𝔼[Z_n])`. -/
theorem liminf_prob_perfectPartitionCount_ge_cantelli {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) ≤
      Filter.liminf (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
            (perfectPartitionCount ν n X : ℝ)}) atTop := by
  let f : ℕ → ℝ := fun n ↦
    (uniformIccPiMeasure n (M n)).real {X |
      δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
        (perfectPartitionCount ν n X : ℝ)}
  have hcob : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_le atTop (x := 1) fun n ↦
      measureReal_uniformIccPiMeasure_le_one n (M n) _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_ev :
      ∀ᶠ n in atTop,
        (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) - ε ≤ f n :=
    eventually_prob_perfectPartitionCount_ge_cantelli hν hM hreg hδ hε
  linarith [le_liminf_of_le hcob h_ev]

/-- Liminf probability lower bound matching the stated `(1 - δ)^2 / ((1 - δ)^2 + ν^2)` bound:
for `3 ≤ ν`, `M(n) → ∞`, `n / log M(n)` above `secondMomentThreshold ν`, and `δ ∈ (0, 1)`,
`(1 - δ)^2 / ((1 - δ)^2 + ν^2) ≤ liminf_{n → ∞} P(Z_n ≥ δ 𝔼[Z_n])`. -/
theorem liminf_prob_perfectPartitionCount_ge_mul_expectation {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) ≤
      Filter.liminf (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
            (perfectPartitionCount ν n X : ℝ)}) atTop := by
  have hν_cast : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hden₀ : 0 < (1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1) := by nlinarith [sq_nonneg (1 - δ)]
  have hcmp :
      (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) ≤
        (1 - δ) ^ 2 / ((1 - δ) ^ 2 + ((ν : ℝ) ^ 2 - 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden₀ (by linarith)
  exact hcmp.trans (liminf_prob_perfectPartitionCount_ge_cantelli hν hM hreg hδ)

/-- Paley–Zygmund ratio comparison witness on `perfectPartitionCount ν n`: eventually
`(1 - δ)^2 / ν^2 - ε ≤ P(Z_n ≥ δ 𝔼[Z_n])`, proved explicitly through
`paley_zygmund_ratio_le_cantelli_ratio` and `cantelli_paley_zygmund_ge`. -/
theorem eventually_prob_perfectPartitionCount_ge_paley_zygmund {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (1 - δ) ^ 2 / (ν : ℝ) ^ 2 - ε ≤
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
            (perfectPartitionCount ν n X : ℝ)} := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν2_pos : (0 : ℝ) < (ν : ℝ) ^ 2 := sq_pos_of_pos hν_pos
  let ψ : ℝ → ℝ := fun η ↦ (1 - δ) ^ 2 / ((ν : ℝ) ^ 2 + η)
  have hψ_cont : ContinuousAt ψ 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by simpa using hν2_pos.ne')
  obtain ⟨η, hη_pos, hη_bound⟩ :=
    Metric.eventually_nhds_iff.mp
      (hψ_cont.tendsto.eventually (lt_mem_nhds (by linarith : ψ 0 - ε < ψ 0)))
  have hη_le : (1 - δ) ^ 2 / (ν : ℝ) ^ 2 - ε ≤ ψ (η / 2) := by
    have hdist : dist (η / 2) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]
      linarith
    have h0 : ψ 0 = (1 - δ) ^ 2 / (ν : ℝ) ^ 2 := by simp [ψ]
    rw [← h0]
    exact (hη_bound hdist).le
  obtain ⟨c, _, hc_ev⟩ := exists_exp_le_integral_perfectPartitionCount_of_secondMoment hν hM hreg
  have hsq_ev := eventually_integral_sq_div_sq_integral_le hν hM hreg (half_pos hη_pos)
  filter_upwards [hM.eventually_ge_atTop 1, hc_ev, hsq_ev] with n hMn1 hE_ge hsq_le
  have : IsProbabilityMeasure (uniformIccPiMeasure n (M n)) :=
    isProbabilityMeasure_uniformIccPiMeasure n hMn1
  have hm_pos : 0 < ∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n) :=
    lt_of_lt_of_le (Real.exp_pos _) hE_ge
  have hLp := memLp_perfectPartitionCount ν n (M n)
  have hpz := (paley_zygmund_ratio_le_cantelli_ratio hLp hm_pos hδ.1.le hδ.2).trans
    (cantelli_paley_zygmund_ge hLp hm_pos hδ.2)
  set E : ℝ := ∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)
  have hE2_pos : 0 < E ^ 2 := sq_pos_of_pos hm_pos
  have hS2_pos : 0 < ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n) := by
    have hvar_eq :
        variance (fun X ↦ (perfectPartitionCount ν n X : ℝ)) (uniformIccPiMeasure n (M n)) +
            E ^ 2 =
          ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n) := by
      have hsub := variance_eq_sub hLp
      change variance (fun X ↦ (perfectPartitionCount ν n X : ℝ)) (uniformIccPiMeasure n (M n)) =
        (∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n)) - E ^ 2 at hsub
      linarith
    linarith [variance_nonneg (fun X ↦ (perfectPartitionCount ν n X : ℝ))
      (uniformIccPiMeasure n (M n))]
  have hratio_ge :
      ψ (η / 2) ≤
        (1 - δ) ^ 2 * E ^ 2 /
          ∫ X, (perfectPartitionCount ν n X : ℝ) ^ 2 ∂uniformIccPiMeasure n (M n) := by
    have h_eq : ψ (η / 2) = (1 - δ) ^ 2 * E ^ 2 / (((ν : ℝ) ^ 2 + η / 2) * E ^ 2) := by
      simp only [ψ]
      field_simp [hE2_pos.ne']
    rw [h_eq]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hE2_pos.le) hS2_pos hsq_le
  exact hη_le.trans (hratio_ge.trans hpz)

/-- Joint order-of-expectation and exponential-count limiting probability theorem: there exists
`c > 0` such that for every `δ ∈ (0, 1)`, with `liminf` probability at least
`(1 - δ)^2 / ((1 - δ)^2 + ν^2)`, `Z_n` satisfies both `δ 𝔼[Z_n] ≤ Z_n` and `exp(c n) ≤ Z_n`. -/
theorem exists_exp_liminf_prob_perfectPartitionCount_ge {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) ≤
        Filter.liminf (fun n : ℕ ↦
          (uniformIccPiMeasure n (M n)).real {X |
            δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
                (perfectPartitionCount ν n X : ℝ) ∧
              Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)}) atTop := by
  obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ :=
    exists_exp_le_integral_perfectPartitionCount_of_secondMoment hν hM hreg
  refine ⟨c₀ / 2, half_pos hc₀_pos, fun δ hδ ↦ ?_⟩
  have hlim_exp :
      Tendsto (fun n : ℕ ↦ Real.exp ((c₀ / 2) * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (half_pos hc₀_pos) tendsto_natCast_atTop_atTop)
  have hset_eq :
      (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
            (perfectPartitionCount ν n X : ℝ)}) =ᶠ[atTop]
      (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
              (perfectPartitionCount ν n X : ℝ) ∧
            Real.exp ((c₀ / 2) * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)}) := by
    filter_upwards [hc₀_ev, hlim_exp.eventually_ge_atTop δ⁻¹] with n hE_ge hδ_le
    have hmul : 1 ≤ δ * Real.exp ((c₀ / 2) * (n : ℝ)) := by
      calc
        1 = δ * δ⁻¹ := (mul_inv_cancel₀ hδ.1.ne').symm
        _ ≤ δ * Real.exp ((c₀ / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left hδ_le hδ.1.le
    have hexp_le :
        Real.exp ((c₀ / 2) * (n : ℝ)) ≤
          δ * ∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n) := by
      calc
        Real.exp ((c₀ / 2) * (n : ℝ))
            = Real.exp ((c₀ / 2) * (n : ℝ)) * 1 := by ring
        _ ≤ Real.exp ((c₀ / 2) * (n : ℝ)) * (δ * Real.exp ((c₀ / 2) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = δ * Real.exp (c₀ * (n : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ δ * ∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n) :=
            mul_le_mul_of_nonneg_left hE_ge hδ.1.le
    congr 1
    ext X
    exact ⟨fun hX ↦ ⟨hX, hexp_le.trans hX⟩, fun hX ↦ hX.1⟩
  rw [← liminf_congr hset_eq]
  exact liminf_prob_perfectPartitionCount_ge_mul_expectation hν hM hreg hδ

/-- Exponential-count limiting probability theorem: for `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n)`
above `secondMomentThreshold ν`, there exists `c > 0` such that
`(1 + ν^2)⁻¹ ≤ liminf_{n → ∞} P(Z_n ≥ exp(c n))`, and in particular `(1 + ν^2)⁻¹ - ε ≤
P(Z_n ≥ exp(c n))` eventually for every `ε > 0`. -/
theorem exists_exp_eventually_prob_perfectPartitionCount_ge {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    ∃ c > 0,
      (1 + (ν : ℝ) ^ 2)⁻¹ ≤
        Filter.liminf (fun n : ℕ ↦
          (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)}) atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (1 + (ν : ℝ) ^ 2)⁻¹ - ε ≤
          (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)} := by
  obtain ⟨c, hc_pos, hc_lim⟩ := exists_exp_liminf_prob_perfectPartitionCount_ge hν hM hreg
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun δ ↦ (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ (ContinuousAt.add ?_ continuousAt_const) ?_
    · exact ((continuousAt_const.sub continuousAt_id).pow 2)
    · exact ((continuousAt_const.sub continuousAt_id).pow 2)
    · norm_num; positivity
  have hg0 : g 0 = (1 + (ν : ℝ) ^ 2)⁻¹ := by
    simp only [g, sub_zero, one_pow, one_div]
  have hev_fn :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (1 + (ν : ℝ) ^ 2)⁻¹ - ε ≤
          (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)} := by
    intro ε hε
    have hlt : (1 + (ν : ℝ) ^ 2)⁻¹ - ε / 2 < g 0 := by rw [hg0]; linarith
    obtain ⟨r, hr_pos, hr_bound⟩ :=
      Metric.eventually_nhds_iff.mp (hg_cont.tendsto.eventually (lt_mem_nhds hlt))
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, hδ_lt1⟩
    have hδ_dist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hgδ : (1 + (ν : ℝ) ^ 2)⁻¹ - ε / 2 < g δ := hr_bound hδ_dist
    have hlim_δ := hc_lim δ hδ_mem
    have hprob_ev :
        ∀ᶠ n in atTop,
          (1 + (ν : ℝ) ^ 2)⁻¹ - ε ≤
            (uniformIccPiMeasure n (M n)).real {X |
              δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
                  (perfectPartitionCount ν n X : ℝ) ∧
                Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)} := by
      let f : ℕ → ℝ := fun n ↦
        (uniformIccPiMeasure n (M n)).real {X |
          δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
              (perfectPartitionCount ν n X : ℝ) ∧
            Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)}
      have hbd : IsBoundedUnder (· ≥ ·) atTop f :=
        ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ measureReal_nonneg)⟩
      have hlt_lim : (1 + (ν : ℝ) ^ 2)⁻¹ - ε < Filter.liminf f atTop :=
        lt_of_lt_of_le (by linarith) hlim_δ
      exact eventually_lt_of_lt_liminf hlt_lim hbd |>.mono fun _ h ↦ h.le
    filter_upwards [hM.eventually_ge_atTop 1, hprob_ev] with n hMn1 hpn
    have : IsProbabilityMeasure (uniformIccPiMeasure n (M n)) :=
      isProbabilityMeasure_uniformIccPiMeasure n hMn1
    exact hpn.trans (measureReal_mono fun _ hX ↦ hX.2)
  refine ⟨c, hc_pos, ?_, hev_fn⟩
  let h : ℕ → ℝ := fun n ↦
    (uniformIccPiMeasure n (M n)).real
      {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount ν n X : ℝ)}
  have hcob : IsCoboundedUnder (· ≥ ·) atTop h :=
    isCoboundedUnder_ge_of_le atTop (x := 1) fun n ↦
      measureReal_uniformIccPiMeasure_le_one n (M n) _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_ev : ∀ᶠ n in atTop, (1 + (ν : ℝ) ^ 2)⁻¹ - ε ≤ h n := hev_fn ε hε
  linarith [le_liminf_of_le hcob h_ev]

/-! ### Comparison with the modular divisibility upper bound -/

/-- For `1 ≤ ν` and `M(n) → ∞`, the probability that a perfect `ν`-way partition exists has
`limsup` at most `ν⁻¹` by the divisibility condition `ν ∣ ∑_j X_j`. -/
theorem limsup_prob_pos_perfectPartitionCount_le {ν : ℕ} (hν : 1 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) :
    Filter.limsup (fun n : ℕ ↦
      (uniformIccPiMeasure n (M n)).real {X | 0 < perfectPartitionCount ν n X}) atTop ≤
      (ν : ℝ)⁻¹ := by
  have hsub :
      ∀ᶠ n : ℕ in atTop,
        {X : Fin n → ℤ | 0 < perfectPartitionCount ν n X} ⊆
          {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} :=
    Eventually.of_forall fun n X hX ↦ by
      obtain ⟨S, hS⟩ := (perfectPartitionCount_pos_iff ν n X).mp hX
      exact dvd_sum_of_isPerfectPartition hS
  have heq :
      (fun n : ℕ ↦ (uniformIccPiMeasure n (M n)).real {X | 0 < perfectPartitionCount ν n X}) =
        (fun n : ℕ ↦
          (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real
            {X | 0 < perfectPartitionCount ν n X}) := by
    funext n
    rw [uniformIccPiMeasure_def, uniformIccMeasure_def]
  rw [heq]
  exact limsup_measureReal_subset_dvd_sum_le hν hM _ hsub

/-- Modular upper-bound comparison: for `3 ≤ ν`, `M(n) → ∞`, `n / log M(n)` above
`secondMomentThreshold ν`, and `δ ∈ (0, 1)`, the Cantelli–Paley–Zygmund lower bound
`(1 - δ)^2 / ((1 - δ)^2 + ν^2)` is strictly below `(1 + ν^2)⁻¹ < ν⁻¹`, bounds
`liminf_{n → ∞} P(Z_n ≥ δ 𝔼[Z_n])` from below, and satisfies
`limsup_{n → ∞} P(Z_n > 0) ≤ ν⁻¹`. -/
theorem liminf_prob_perfectPartitionCount_ge_lt_limsup_dvd_sum {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, secondMomentThreshold ν < κ ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) < (1 + (ν : ℝ) ^ 2)⁻¹ ∧
      (1 + (ν : ℝ) ^ 2)⁻¹ < (ν : ℝ)⁻¹ ∧
      (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) ≤
        Filter.liminf (fun n : ℕ ↦
          (uniformIccPiMeasure n (M n)).real {X |
            δ * (∫ Y, (perfectPartitionCount ν n Y : ℝ) ∂uniformIccPiMeasure n (M n)) ≤
              (perfectPartitionCount ν n X : ℝ)}) atTop ∧
      Filter.limsup (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real {X | 0 < perfectPartitionCount ν n X}) atTop ≤
        (ν : ℝ)⁻¹ := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν2_pos : (0 : ℝ) < (ν : ℝ) ^ 2 := sq_pos_of_pos hν_pos
  have hθ_lt1 : (1 - δ) ^ 2 < 1 := by nlinarith [hδ.1, hδ.2]
  have hθ_nn : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  have hlt_inv : (1 - δ) ^ 2 / ((1 - δ) ^ 2 + (ν : ℝ) ^ 2) < (1 + (ν : ℝ) ^ 2)⁻¹ := by
    rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hθ_lt1, hν2_pos]
  exact ⟨hlt_inv, inv_one_add_sq_lt_inv (by omega),
    liminf_prob_perfectPartitionCount_ge_mul_expectation hν hM hreg hδ,
    limsup_prob_pos_perfectPartitionCount_le (by omega) hM⟩

/-! ### Concrete intended-domain witness -/

/-- Concrete intended-domain witness at `ν = 3` and `M = expScaleSeq (1 / 20)`: `M(n) → ∞`,
`M(n) = exp(O(n))`, `n / log M(n) → 20 > secondMomentThreshold 3`, `𝔼[Z_n]` grows exponentially,
`liminf_{n → ∞} P(Z_n ≥ exp(c n)) ≥ 1 / 10 = (1 + 3^2)⁻¹`, eventually
`P(Z_n ≥ exp(c n)) ≥ 1 / 10 - 1 / 100`, and `limsup_{n → ∞} P(Z_n > 0) ≤ 1 / 3`. -/
theorem secondMoment_witness_three :
    let M : ℕ → ℕ := expScaleSeq (1 / 20)
    Tendsto M atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 20) ∧
      secondMomentThreshold 3 < 20 ∧
      ∃ c > 0,
        (∀ᶠ n : ℕ in atTop,
          Real.exp (c * (n : ℝ)) ≤
            ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (M n)) ∧
        (1 / 10 : ℝ) ≤
          Filter.liminf (fun n : ℕ ↦
            (uniformIccPiMeasure n (M n)).real
              {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)}) atTop ∧
        (∀ᶠ n : ℕ in atTop,
          (1 / 10 - 1 / 100 : ℝ) ≤
            (uniformIccPiMeasure n (M n)).real
              {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)}) ∧
        Filter.limsup (fun n : ℕ ↦
          (uniformIccPiMeasure n (M n)).real
            {X | 0 < perfectPartitionCount 3 n X}) atTop ≤ (1 / 3 : ℝ) := by
  intro M
  have hα : (0 : ℝ) < 1 / 20 := by norm_num
  have hM_top : Tendsto M atTop atTop := tendsto_expScaleSeq_atTop hα
  have hM_exp := exists_exp_bound_expScaleSeq hα
  have hdiv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 20) := by
    simpa [M] using tendsto_div_log_expScaleSeq hα
  have hthr : secondMomentThreshold 3 < 20 := by
    have hle18 := secondMomentThreshold_le_sub_one_mul_sq (by decide : 3 ≤ 3)
    push_cast at hle18
    linarith
  have hreg :
      (∃ κ : ℝ, secondMomentThreshold 3 < κ ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop :=
    Or.inl ⟨20, hthr, hdiv_lim⟩
  obtain ⟨c₁, hc₁_pos, hE_ev⟩ :=
    exists_exp_le_integral_perfectPartitionCount_of_secondMoment (by decide : 3 ≤ 3) hM_top hreg
  obtain ⟨c₂, hc₂_pos, hlim2, hev2⟩ :=
    exists_exp_eventually_prob_perfectPartitionCount_ge (by decide : 3 ≤ 3) hM_top hreg
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  have hE_c :
      ∀ᶠ n : ℕ in atTop,
        Real.exp (c * (n : ℝ)) ≤
          ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (M n) := by
    filter_upwards [hE_ev] with n hn
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Nat.cast_nonneg n))).trans hn
  have hsub_ev :
      ∀ᶠ n : ℕ in atTop,
        (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c₂ * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)} ≤
          (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)} := by
    filter_upwards [hM_top.eventually_ge_atTop 1] with n hMn1
    have : IsProbabilityMeasure (uniformIccPiMeasure n (M n)) :=
      isProbabilityMeasure_uniformIccPiMeasure n hMn1
    refine measureReal_mono fun X hX ↦ ?_
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Nat.cast_nonneg n))).trans hX
  have hten : (1 + ((3 : ℕ) : ℝ) ^ 2)⁻¹ = (1 / 10 : ℝ) := by norm_num
  have hlim_c :
      (1 / 10 : ℝ) ≤
        Filter.liminf (fun n : ℕ ↦
          (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)}) atTop := by
    rw [hten] at hlim2
    have hbd1 : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real
          {X | Real.exp (c₂ * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)}) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ measureReal_nonneg)⟩
    have hcob2 : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        (uniformIccPiMeasure n (M n)).real
          {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)}) :=
      isCoboundedUnder_ge_of_le atTop (x := 1) fun n ↦
        measureReal_uniformIccPiMeasure_le_one n (M n) _
    exact hlim2.trans (liminf_le_liminf hsub_ev hbd1 hcob2)
  have hev_c :
      ∀ᶠ n : ℕ in atTop,
        (1 / 10 - 1 / 100 : ℝ) ≤
          (uniformIccPiMeasure n (M n)).real
            {X | Real.exp (c * (n : ℝ)) ≤ (perfectPartitionCount 3 n X : ℝ)} := by
    have hev2' := hev2 (1 / 100) (by norm_num)
    rw [hten] at hev2'
    filter_upwards [hev2', hsub_ev] with n hn hsub
    exact hn.trans hsub
  have hsup := limsup_prob_pos_perfectPartitionCount_le (ν := 3) (by decide) hM_top
  norm_num at hsup
  exact ⟨hM_top, hM_exp, hdiv_lim, hthr, c, hc_pos, hE_c, hlim_c, hev_c, hsup⟩

end Papers.arxiv_2210_00656

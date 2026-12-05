module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryCycleCode

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Papers.arxiv_2202_11682.RenewalAoI

/-!
# Save-and-Transmit Scaling Parameters and Exponential Tail Asymptotics

Scaling schedules `stR`, `stD`, `stNumSav`, `stS` and vanishing-probability tail bounds
(`tendsto_stGoodEnergy_err`, `tendsto_stPrefix_err`) for the save-and-transmit engine of
`InfiniteBatterySaveTransmit`. All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section SaveAndTransmitAsymptotics

private lemma tendsto_nat_pow_mul_const_pow_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * c ^ n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rw [abs_of_nonneg hc0]; exact hc1)

/-- Save-and-transmit scaling parameter `stR`. -/
def stR (N : ℕ) : ℕ := Nat.sqrt (Nat.sqrt N)
/-- Save-and-transmit scaling parameter `stD`. -/
def stD (N : ℕ) : ℕ := max 1 (Nat.sqrt (stR N))
/-- Save-and-transmit scaling parameter `stNumSav`. -/
def stNumSav (N : ℕ) : ℕ := (stR N) ^ 3 / stD N
/-- Save-and-transmit scaling parameter `stS`. -/
def stS (N : ℕ) : ℕ := stNumSav N * stD N

/-- Unfolding identity for `stS`. -/
lemma stS_def (N : ℕ) : stS N = stNumSav N * stD N := by rfl

/-- Lower bound `1 ≤ stD N`. -/
lemma one_le_stD (N : ℕ) : 1 ≤ stD N := by exact le_max_left _ _

/-- Save-and-transmit asymptotic lemma `tendsto_stR`. -/
lemma tendsto_stR : Tendsto stR atTop atTop := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
  exact hsqrt.comp hsqrt

/-- Save-and-transmit asymptotic lemma `tendsto_stD`. -/
lemma tendsto_stD : Tendsto stD atTop atTop := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩
  exact tendsto_atTop_mono (fun N ↦ le_max_right 1 _) (hsqrt.comp tendsto_stR)

/-- Save-and-transmit asymptotic lemma `stR_pow_four_le`. -/
lemma stR_pow_four_le (N : ℕ) : (stR N) ^ 4 ≤ N := by
  have h1 : (stR N) ^ 2 ≤ Nat.sqrt N := by simpa [sq, stR] using Nat.sqrt_le (Nat.sqrt N)
  have h2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  calc (stR N) ^ 4 = ((stR N) ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ N := h2

private lemma lt_stR_succ_pow_four (N : ℕ) : N < (stR N + 1) ^ 4 := by
  have h1 : Nat.sqrt N + 1 ≤ (stR N + 1) ^ 2 := by
    simpa [sq, stR] using Nat.lt_succ_sqrt (Nat.sqrt N)
  have h2 : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  calc N < (Nat.sqrt N + 1) ^ 2 := h2
    _ ≤ ((stR N + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (stR N + 1) ^ 4 := by ring

/-- Save-and-transmit asymptotic lemma `stD_sq_le_stR`. -/
lemma stD_sq_le_stR {N : ℕ} (hr : 1 ≤ stR N) : (stD N) ^ 2 ≤ stR N := by
  have hsq : 1 ≤ Nat.sqrt (stR N) := Nat.le_sqrt.mpr (by omega)
  have heq : stD N = Nat.sqrt (stR N) := max_eq_right hsq
  rw [heq]; simpa [sq] using Nat.sqrt_le (stR N)

private lemma stR_lt_stD_succ_sq (N : ℕ) : stR N < (stD N + 1) ^ 2 :=
  calc stR N < (Nat.sqrt (stR N) + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (stR N)
    _ ≤ (stD N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) 1) 2

/-- Save-and-transmit asymptotic lemma `stS_le_stR_cube`. -/
lemma stS_le_stR_cube (N : ℕ) : stS N ≤ (stR N) ^ 3 := Nat.div_mul_le_self _ _

/-- Save-and-transmit asymptotic lemma `stR_cube_div_two_le_stS`. -/
lemma stR_cube_div_two_le_stS {N : ℕ} (hr : 2 ≤ stR N) : (stR N) ^ 3 / 2 ≤ stS N := by
  have hd_le_r : stD N ≤ stR N := by have := stD_sq_le_stR (N := N) (by omega); nlinarith
  have hsub : (stR N) ^ 3 - stD N ≤ stS N := by
    have hdm := Nat.div_add_mod ((stR N) ^ 3) (stD N)
    rw [Nat.mul_comm] at hdm
    have hmod : (stR N) ^ 3 % stD N < stD N :=
      Nat.mod_lt _ (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
    have : stS N = (stR N) ^ 3 - (stR N) ^ 3 % stD N := by dsimp [stS, stNumSav]; omega
    omega
  have hr3_ge : 2 * stD N ≤ (stR N) ^ 3 := by
    have hpow : (stR N) ^ 3 = stR N * stR N * stR N := by ring
    nlinarith
  omega

private lemma stS_cube_real_lb {N : ℕ} (hr4 : 4 ≤ stR N) : (stR N : ℝ) ^ 3 / 3 ≤ (stS N : ℝ) := by
  have h1 := stR_cube_div_two_le_stS (N := N) (by omega)
  have h2 : (stR N) ^ 3 ≤ 3 * stS N := by
    have hpow : (stR N) ^ 3 = stR N * stR N * stR N := by ring
    have : (stR N) ^ 3 ≥ 64 := by nlinarith
    omega
  have hcast : (stR N : ℝ) ^ 3 ≤ 3 * (stS N : ℝ) := by exact_mod_cast h2
  linarith

private lemma nat_le_sixteen_stR_pow_four {N : ℕ} (hr2 : 2 ≤ stR N) :
    (N : ℝ) ≤ 16 * (stR N : ℝ) ^ 4 := by
  have h1 : N ≤ (2 * stR N) ^ 4 :=
    (lt_stR_succ_pow_four N).le.trans (Nat.pow_le_pow_left (by omega) 4)
  have hcast : (N : ℝ) ≤ ((2 * stR N) ^ 4 : ℕ) := by exact_mod_cast h1
  push_cast at hcast; linarith

/-- Save-and-transmit asymptotic lemma `tendsto_stGoodEnergy_err`. -/
lemma tendsto_stGoodEnergy_err {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) *
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        (goodEnergyEvent q (stD N) (stNumSav N) N)ᶜ).toReal) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ((stNumSav N : ℝ) * (1 - q) ^ (stD N)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun N ↦ ((256 : ℝ) ^ 2) * ((stD N : ℝ) ^ 16 * (1 - q) ^ (stD N))) ?_ ?_
    · filter_upwards [tendsto_stD.eventually_ge_atTop 2, tendsto_stR.eventually_ge_atTop 1] with
        N hd2 hr1
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)))]
      have hr_le : stR N + 1 ≤ 4 * (stD N) ^ 2 := by have := stR_lt_stD_succ_sq N; nlinarith
      have hN_le : (N : ℝ) ≤ 256 * (stD N : ℝ) ^ 8 := by
        have hnat : N ≤ (4 * (stD N) ^ 2) ^ 4 :=
          (lt_stR_succ_pow_four N).le.trans (Nat.pow_le_pow_left hr_le 4)
        have hcast : (N : ℝ) ≤ ((4 * (stD N) ^ 2) ^ 4 : ℕ) := by exact_mod_cast hnat
        push_cast at hcast; linarith
      have hnum_le : (stNumSav N : ℝ) ≤ (N : ℝ) := by
        have h1 : stNumSav N ≤ stS N := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : stS N ≤ N := (stS_le_stR_cube N).trans
          ((Nat.pow_le_pow_right hr1 (by decide : 3 ≤ 4)).trans (stR_pow_four_le N))
        exact_mod_cast (h1.trans h2)
      have hsq : (N : ℝ) * (stNumSav N : ℝ) ≤ (256 : ℝ) ^ 2 * (stD N : ℝ) ^ 16 :=
        calc (N : ℝ) * (stNumSav N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg _)
          _ ≤ (256 * (stD N : ℝ) ^ 8) * (256 * (stD N : ℝ) ^ 8) :=
              mul_le_mul hN_le hN_le (Nat.cast_nonneg _) (by positivity)
          _ = (256 : ℝ) ^ 2 * (stD N : ℝ) ^ 16 := by ring
      calc (N : ℝ) * ((stNumSav N : ℝ) * (1 - q) ^ (stD N))
          = ((N : ℝ) * (stNumSav N : ℝ)) * (1 - q) ^ (stD N) := by ring
        _ ≤ ((256 : ℝ) ^ 2 * (stD N : ℝ) ^ 16) * (1 - q) ^ (stD N) :=
            mul_le_mul_of_nonneg_right hsq (pow_nonneg (by linarith) _)
        _ = (256 : ℝ) ^ 2 * ((stD N : ℝ) ^ 16 * (1 - q) ^ (stD N)) := by ring
    · have h1 := (tendsto_nat_pow_mul_const_pow_zero (by linarith : 0 ≤ 1 - q)
        (by linarith : 1 - q < 1) 16).comp tendsto_stD
      simpa using h1.const_mul ((256 : ℝ) ^ 2)
  have ht2 : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (- (q ^ 2 / 2) * (stS N : ℝ)))
      atTop (𝓝 0) := by
    let c2 : ℝ := Real.exp (- (q ^ 2 / 4))
    have hc2_pos : 0 < c2 := Real.exp_pos _
    have hc2_lt1 : c2 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hq0])
    refine squeeze_zero_norm' (a := fun N ↦ (16 : ℝ) * ((stR N : ℝ) ^ 4 * c2 ^ (stR N))) ?_ ?_
    · filter_upwards [tendsto_stR.eventually_ge_atTop 2] with N hr2
      rw [Real.norm_of_nonneg (by positivity)]
      have hN_le := nat_le_sixteen_stR_pow_four hr2
      have hS_lb : (stR N : ℝ) / 2 ≤ (stS N : ℝ) := by
        have h1 := stR_cube_div_two_le_stS hr2
        have h2 : 2 * stR N ≤ (stR N) ^ 3 := by
          have : (stR N) ^ 3 = stR N * stR N * stR N := by ring
          nlinarith
        have h3 : stR N ≤ stS N := by omega
        have hcast : (stR N : ℝ) ≤ (stS N : ℝ) := by exact_mod_cast h3
        linarith
      have hexp_le : Real.exp (- (q ^ 2 / 2) * (stS N : ℝ)) ≤ c2 ^ (stR N) := by
        rw [show c2 ^ (stR N) = Real.exp ((stR N : ℝ) * (- (q ^ 2 / 4))) by
          rw [← Real.exp_nat_mul]]
        apply Real.exp_le_exp.mpr; nlinarith [hq0]
      calc (N : ℝ) * Real.exp (- (q ^ 2 / 2) * (stS N : ℝ))
          ≤ (16 * (stR N : ℝ) ^ 4) * c2 ^ (stR N) :=
            mul_le_mul hN_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = 16 * ((stR N : ℝ) ^ 4 * c2 ^ (stR N)) := by ring
    · have h1 := (tendsto_nat_pow_mul_const_pow_zero hc2_pos.le hc2_lt1 4).comp tendsto_stR
      simpa using h1.const_mul (16 : ℝ)
  have ht3 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (((N - stS N : ℕ) : ℝ) *
      Real.exp (- (q ^ 2 / 144) * (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ)))) atTop (𝓝 0) := by
    let c3 : ℝ := Real.exp (- (q ^ 2 / 6000))
    have hc3_pos : 0 < c3 := Real.exp_pos _
    have hc3_lt1 : c3 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hq0])
    refine squeeze_zero_norm' (a := fun N ↦ (256 : ℝ) * ((stR N : ℝ) ^ 8 * c3 ^ (stR N))) ?_ ?_
    · filter_upwards [tendsto_stR.eventually_ge_atTop 4] with N hr4
      rw [Real.norm_of_nonneg (by positivity)]
      have hN_le := nat_le_sixteen_stR_pow_four (by omega : 2 ≤ stR N)
      have hSN : stS N < N := by
        have h1 := stS_le_stR_cube N; have h2 := stR_pow_four_le N
        have h4 : (stR N) ^ 4 = stR N * (stR N) ^ 3 := by ring
        have h3 : 1 ≤ (stR N) ^ 3 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hNS_pos : (0 : ℝ) < ((N - stS N : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < N - stS N by omega)
      have hNS_le : ((N - stS N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (stS N)
      have hS_lb := stS_cube_real_lb hr4
      have hr_ge4 : (4 : ℝ) ≤ (stR N : ℝ) := by exact_mod_cast hr4
      have hS2 : (stR N : ℝ) ^ 6 / 9 ≤ (stS N : ℝ) ^ 2 :=
        calc (stR N : ℝ) ^ 6 / 9 = ((stR N : ℝ) ^ 3 / 3) ^ 2 := by ring
          _ ≤ (stS N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hS_lb 2
      have hratio : (stR N : ℝ) / 36 ≤ (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hNS_pos]
        have hNS_r4 : ((N - stS N : ℕ) : ℝ) ≤ 16 * (stR N : ℝ) ^ 4 := hNS_le.trans hN_le
        calc (stR N : ℝ) * ((N - stS N : ℕ) : ℝ)
            ≤ (stR N : ℝ) * (16 * (stR N : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hNS_r4 (Nat.cast_nonneg _)
          _ = 4 * (stR N : ℝ) ^ 5 * 4 := by ring
          _ ≤ 4 * (stR N : ℝ) ^ 5 * (stR N : ℝ) :=
              mul_le_mul_of_nonneg_left hr_ge4 (by positivity)
          _ = 36 * ((stR N : ℝ) ^ 6 / 9) := by ring
          _ ≤ 36 * (stS N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hS2 (by norm_num)
          _ = (stS N : ℝ) ^ 2 * 36 := by ring
      have hexp_le : Real.exp (- (q ^ 2 / 144) * (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ)) ≤
          c3 ^ (stR N) := by
        rw [show c3 ^ (stR N) = Real.exp ((stR N : ℝ) * (- (q ^ 2 / 6000))) by
          rw [← Real.exp_nat_mul]]
        apply Real.exp_le_exp.mpr
        have hrew : - (q ^ 2 / 144) * (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ) =
            - ((q ^ 2 / 144) * ((stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ))) := by ring
        have h1' := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ q ^ 2 / 144)
        have h2' : (stR N : ℝ) * (q ^ 2 / 6000) ≤ (q ^ 2 / 144) * ((stR N : ℝ) / 36) := by
          have : (0 : ℝ) ≤ (stR N : ℝ) * q ^ 2 := by positivity
          linarith
        linarith
      have hNNS : (N : ℝ) * ((N - stS N : ℕ) : ℝ) ≤ 256 * (stR N : ℝ) ^ 8 :=
        calc (N : ℝ) * ((N - stS N : ℕ) : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hNS_le (Nat.cast_nonneg _)
          _ ≤ (16 * (stR N : ℝ) ^ 4) * (16 * (stR N : ℝ) ^ 4) :=
              mul_le_mul hN_le hN_le (Nat.cast_nonneg _) (by positivity)
          _ = 256 * (stR N : ℝ) ^ 8 := by ring
      calc (N : ℝ) * (((N - stS N : ℕ) : ℝ) *
            Real.exp (- (q ^ 2 / 144) * (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ)))
          = ((N : ℝ) * ((N - stS N : ℕ) : ℝ)) *
            Real.exp (- (q ^ 2 / 144) * (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ)) := by ring
        _ ≤ (256 * (stR N : ℝ) ^ 8) * c3 ^ (stR N) :=
            mul_le_mul hNNS hexp_le (Real.exp_pos _).le (by positivity)
        _ = 256 * ((stR N : ℝ) ^ 8 * c3 ^ (stR N)) := by ring
    · have h1 := (tendsto_nat_pow_mul_const_pow_zero hc3_pos.le hc3_lt1 8).comp tendsto_stR
      simpa using h1.const_mul (256 : ℝ)
  refine squeeze_zero_norm' (a := fun N : ℕ ↦
      (N : ℝ) * ((stNumSav N : ℝ) * (1 - q) ^ (stD N)) +
      (N : ℝ) * Real.exp (- (q ^ 2 / 2) * (stS N : ℝ)) +
      (N : ℝ) * (((N - stS N : ℕ) : ℝ) *
        Real.exp (- (q ^ 2 / 144) * (stS N : ℝ) ^ 2 / ((N - stS N : ℕ) : ℝ)))) ?_
    (by simpa using (ht1.add ht2).add ht3)
  filter_upwards [tendsto_stR.eventually_ge_atTop 2] with N hr2
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)]
  have hSN : stS N < N := by
    have h1 := stS_le_stR_cube N; have h2 := stR_pow_four_le N
    have h4 : (stR N) ^ 4 = stR N * (stR N) ^ 3 := by ring
    have h3 : 1 ≤ (stR N) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hbd := toOuterMeasure_compl_goodEnergyEvent_le hq0 hq1 hSN
  have hmul := mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg N)
  have hSeq : stNumSav N * stD N = stS N := rfl
  rw [hSeq] at hmul; linarith

/-- Save-and-transmit asymptotic lemma `tendsto_stPrefix_err`. -/
lemma tendsto_stPrefix_err {V : InterUpdatePMF} {K : ℕ} (hK : 1 ≤ K)
    (hsupp : ∀ v : ℕ, K < v → V.pmf v = 0) {nFn : ℕ → ℕ}
    (hn_tendsto : Tendsto nFn atTop atTop) (hn_le : ∀ N, nFn N ≤ N) :
    Tendsto (fun N : ℕ ↦
      ((PMF.pi (fun _ : Fin (nFn N) ↦ finiteSupportPMF V K hsupp)).toOuterMeasure
        {v : Fin (nFn N) → Fin K | ∃ j ≤ nFn N,
          (cyclePrefix v j : ℝ) ≤ (j : ℝ) * V.firstMoment - (stS N : ℝ) / 6}).toReal)
      atTop (𝓝 0) := by
  let Vfin := finiteSupportPMF V K hsupp
  let μ := V.firstMoment
  by_cases hK1 : K = 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_stR.eventually_ge_atTop 2] with N hr2
    have hSpos : 0 < stS N := by
      have := stR_cube_div_two_le_stS hr2
      have hpow : (stR N) ^ 3 = stR N * stR N * stR N := by ring
      have : 8 ≤ (stR N) ^ 3 := by nlinarith
      omega
    have hμ1 : μ = 1 := by
      rw [show μ = V.firstMoment from rfl, ← finiteSupportPMF_firstMoment V K hsupp]
      subst hK1
      have h1 : (Vfin 0).toReal = 1 := by
        have hs := Vfin.tsum_coe
        rw [tsum_fintype, Fin.sum_univ_one] at hs; rw [hs, ENNReal.toReal_one]
      simpa using h1
    have hempty : {v : Fin (nFn N) → Fin K | ∃ j ≤ nFn N,
        (cyclePrefix v j : ℝ) ≤ (j : ℝ) * V.firstMoment - (stS N : ℝ) / 6} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and, not_le]
      intro j hj
      have hcp : cyclePrefix v j = j := by
        rw [cyclePrefix_def]
        have h1 : ∀ i : Fin (nFn N), (v i).1 + 1 = 1 := fun i ↦ by have := (v i).2; omega
        simp_rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
        have hbij : (Finset.univ.filter fun i : Fin (nFn N) ↦ i.1 < j).card =
            (Finset.range j).card :=
          Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      rw [hcp, show V.firstMoment = 1 from hμ1, mul_one]
      have : (0 : ℝ) < (stS N : ℝ) := Nat.cast_pos.mpr hSpos
      linarith
    rw [hempty]; simp
  · have hK2 : 2 ≤ K := by omega
    let cK : ℝ := Real.exp (- (1 / (3000 * ((K : ℝ) - 1) ^ 2)))
    have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      linarith
    have hcK_pos : 0 < cK := Real.exp_pos _
    have hcK_lt1 : cK < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    refine squeeze_zero_norm' (a := fun N ↦ (16 : ℝ) * ((stR N : ℝ) ^ 4 * cK ^ (stR N))) ?_ ?_
    · filter_upwards [tendsto_stR.eventually_ge_atTop 4, hn_tendsto.eventually_ge_atTop 1] with
        N hr4 hn1
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hS_lb := stS_cube_real_lb hr4
      have hr_ge4 : (4 : ℝ) ≤ (stR N : ℝ) := by exact_mod_cast hr4
      have hSpos : (0 : ℝ) < (stS N : ℝ) / 6 := by
        have hpos : (0 : ℝ) < (stR N : ℝ) ^ 3 / 3 := by positivity
        linarith
      let f : Fin K → ℝ := fun a ↦ ((a.1 + 1 : ℕ) : ℝ)
      have hf_mem : ∀ a ∈ Vfin.support, f a ∈ Set.Icc (1 : ℝ) (K : ℝ) := fun a _ ↦
        ⟨by dsimp [f]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le a.1),
         by dsimp [f]; exact_mod_cast a.2⟩
      have hf_mean : ∑ a : Fin K, (Vfin a).toReal * f a = μ :=
        finiteSupportPMF_firstMoment V K hsupp
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
      have hsub : {v : Fin (nFn N) → Fin K | ∃ j ≤ nFn N,
          (cyclePrefix v j : ℝ) ≤ (j : ℝ) * μ - (stS N : ℝ) / 6} =
          {v : Fin (nFn N) → Fin K | ∃ j ≤ nFn N,
            (∑ i ∈ Finset.range j, if h : i < nFn N then f (v ⟨i, h⟩) else 0) ≤
              (j : ℝ) * (∫ a, f a ∂Vfin.toMeasure) - (stS N : ℝ) / 6} := by
        have hint : ∫ a, f a ∂Vfin.toMeasure = μ := by
          rw [integral_fintype Integrable.of_finite, ← hf_mean]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
            smul_eq_mul]
        ext v; simp only [Set.mem_ofPred_eq, hint]
        refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
        have hsum_eq : (cyclePrefix v j : ℝ) =
            ∑ i ∈ Finset.range j, if h : i < nFn N then f (v ⟨i, h⟩) else 0 := by
          rw [cyclePrefix_def, Nat.cast_sum]; symm
          refine Finset.sum_bij (fun k hk ↦ ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hj⟩)
            (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
            (fun k hk ↦ by
              have hkn : k < nFn N := lt_of_lt_of_le (Finset.mem_range.mp hk) hj
              simp only [hkn, ↓reduceDIte, f])
        rw [hsum_eq]
      rw [hsub]
      have hbd := measure_exists_prefix_sum_le_of_mem_Icc_pi_pmf Vfin hf_mem (nFn N) hSpos
      have hle_r : ((PMF.pi (fun _ : Fin (nFn N) ↦ Vfin)).toMeasure _).toReal ≤
          (nFn N : ℝ) * Real.exp (-2 * ((stS N : ℝ) / 6) ^ 2 /
            ((nFn N : ℝ) * ((K : ℝ) - 1) ^ 2)) :=
        ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hbd).trans
          (ENNReal.toReal_ofReal (by positivity)).le
      have hN_le := nat_le_sixteen_stR_pow_four (by omega : 2 ≤ stR N)
      have hn_le_N : (nFn N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le N
      have hnp : (0 : ℝ) < nFn N := Nat.cast_pos.mpr hn1
      have hS2 : (stR N : ℝ) ^ 6 / 9 ≤ (stS N : ℝ) ^ 2 :=
        calc (stR N : ℝ) ^ 6 / 9 = ((stR N : ℝ) ^ 3 / 3) ^ 2 := by ring
          _ ≤ (stS N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hS_lb 2
      have hexp_le : Real.exp (-2 * ((stS N : ℝ) / 6) ^ 2 / ((nFn N : ℝ) * ((K : ℝ) - 1) ^ 2)) ≤
          cK ^ (stR N) := by
        rw [show cK ^ (stR N) = Real.exp ((stR N : ℝ) * (- (1 / (3000 * ((K : ℝ) - 1) ^ 2)))) by
          rw [← Real.exp_nat_mul]]
        apply Real.exp_le_exp.mpr
        have hden : 0 < (nFn N : ℝ) * ((K : ℝ) - 1) ^ 2 := by positivity
        have hden2 : 0 < 3000 * ((K : ℝ) - 1) ^ 2 := by positivity
        have hrew_l : -2 * ((stS N : ℝ) / 6) ^ 2 / ((nFn N : ℝ) * ((K : ℝ) - 1) ^ 2) =
            - (2 * ((stS N : ℝ) / 6) ^ 2 / ((nFn N : ℝ) * ((K : ℝ) - 1) ^ 2)) := by ring
        have hrew_r : (stR N : ℝ) * (- (1 / (3000 * ((K : ℝ) - 1) ^ 2))) =
            - ((stR N : ℝ) / (3000 * ((K : ℝ) - 1) ^ 2)) := by ring
        rw [hrew_l, hrew_r, neg_le_neg_iff, div_le_div_iff₀ hden2 hden]
        have hmain : (stR N : ℝ) * (nFn N : ℝ) ≤ 3000 * (2 * ((stS N : ℝ) / 6) ^ 2) :=
          calc (stR N : ℝ) * (nFn N : ℝ)
              ≤ (stR N : ℝ) * (16 * (stR N : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left (hn_le_N.trans hN_le) (Nat.cast_nonneg _)
            _ = 4 * (stR N : ℝ) ^ 5 * 4 := by ring
            _ ≤ 4 * (stR N : ℝ) ^ 5 * (stR N : ℝ) :=
                mul_le_mul_of_nonneg_left hr_ge4 (by positivity)
            _ ≤ 3000 / 18 * ((stR N : ℝ) ^ 6 / 9) := by
                have : (0 : ℝ) ≤ (stR N : ℝ) ^ 6 := by positivity
                linarith
            _ ≤ 3000 / 18 * (stS N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hS2 (by norm_num)
            _ = 3000 * (2 * ((stS N : ℝ) / 6) ^ 2) := by ring
        have hkm2 : 0 ≤ ((K : ℝ) - 1) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hmain hkm2
        linarith
      calc ((PMF.pi (fun _ : Fin (nFn N) ↦ Vfin)).toMeasure _).toReal
          ≤ (nFn N : ℝ) * Real.exp (-2 * ((stS N : ℝ) / 6) ^ 2 /
              ((nFn N : ℝ) * ((K : ℝ) - 1) ^ 2)) := hle_r
        _ ≤ (16 * (stR N : ℝ) ^ 4) * cK ^ (stR N) :=
            mul_le_mul (hn_le_N.trans hN_le) hexp_le (Real.exp_pos _).le (by positivity)
        _ = 16 * ((stR N : ℝ) ^ 4 * cK ^ (stR N)) := by ring
    · have h1 := (tendsto_nat_pow_mul_const_pow_zero hcK_pos.le hcK_lt1 4).comp tendsto_stR
      simpa using h1.const_mul (16 : ℝ)


end SaveAndTransmitAsymptotics

end Papers.arxiv_2202_11682

end

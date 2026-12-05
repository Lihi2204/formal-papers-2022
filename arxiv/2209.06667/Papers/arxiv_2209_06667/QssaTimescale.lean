module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_06667.QssaApproximation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Initial-Layer Timescale Analysis and QSSA Suitability Criteria

This module formalizes under standard Lean axioms the initial-layer timescale decomposition,
reference Michaelis–Menten substrate decay, Proposition 4.2, and the sharpness and benchmark
remarks from Section 4.2 of Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner
(`arXiv:2209.06667v1`, lines 1061–1228).

## Main declarations

- `Papers.arxiv_2209_06667.qssaClassicalTimescale`, `Papers.arxiv_2209_06667.piDerivZero`,
  `Papers.arxiv_2209_06667.piDerivPeak`,
  `Papers.arxiv_2209_06667.hasDerivWithinAt_qssaPerturb_zero`,
  `Papers.arxiv_2209_06667.hasDerivAt_qssaPerturb_dgPeakTime`,
  `Papers.arxiv_2209_06667.exists_halfway_qssaPerturb`,
  `Papers.arxiv_2209_06667.hasDerivAt_qssaPerturb_halfway`: classical fast relaxation timescale
  and exact perturbation velocities at `t = 0`, at the peak time `dgPeakTime`, and at the halfway
  crossing `π(t) = -q̃(s(t)) / 2`.
- `Papers.arxiv_2209_06667.qssaInitialLayerTimescale`, `Papers.arxiv_2209_06667.qssaTheta`,
  `Papers.arxiv_2209_06667.qssaPsi`, `Papers.arxiv_2209_06667.qssaTimescaleT1`,
  `Papers.arxiv_2209_06667.qssaTimescaleT2`, `Papers.arxiv_2209_06667.qssaTimescaleT3`,
  `Papers.arxiv_2209_06667.qssaInitialLayerTimescale_eq_harmonic`,
  `Papers.arxiv_2209_06667.errata_timescale_T3_extra_V`,
  `Papers.arxiv_2209_06667.qssaTimescaleT2_T3_le`,
  `Papers.arxiv_2209_06667.qssaInitialLayerTimescale_le_bound`: initial-layer timescale `T`,
  harmonic decomposition `T = 1 / (T₁⁻¹ + T₂⁻¹ + T₃⁻¹)`, real-trajectory disproof of the extra
  factor `V` inside `d'(V q̃_m)` in the middle term of `\eqref{T3}`, and parameter upper bounds.
- `Papers.arxiv_2209_06667.IsRefSubstrateSolution`, `Papers.arxiv_2209_06667.refSubstrateSol`,
  `Papers.arxiv_2209_06667.refSubstrate_implicit_law`,
  `Papers.arxiv_2209_06667.refSubstrateTime90Exact`,
  `Papers.arxiv_2209_06667.refSubstrateTime90Approx`,
  `Papers.arxiv_2209_06667.refSubstrateTime90_properties`,
  `Papers.arxiv_2209_06667.initial_layer_s_ge_nine_tenths`,
  `Papers.arxiv_2209_06667.timescale_bound_le_approx_iff`,
  `Papers.arxiv_2209_06667.kappaV_suitability_iff`,
  `Papers.arxiv_2209_06667.prop_qssa_suitability`,
  `Papers.arxiv_2209_06667.not_timescale_bound_without_T1`,
  `Papers.arxiv_2209_06667.numerical_qssa_suitability_examples`: reference `3/4`-rate substrate
  decay law, exact and approximate `90%`-retention times, Proposition 4.2 suitability criteria,
  impossibility of `T ≤ T_approx` from `(T₂⁻¹ + T₃⁻¹)⁻¹` alone, and parameter-table benchmarks.

## Source correspondence

- `ArXiv.tex`, Section 4.2 (`\eqref{eq:pi0}`, `\eqref{eq:pitm}`,
  `\eqref{eq:tsT}`, `\eqref{T1}`–`\eqref{T3}`, `\eqref{Tbound}`, `\eqref{T-90}`, `\eqref{TT75}`,
  Proposition 4.2 `\label{prop:QSSA}`, `\eqref{Initiallayershort}`, `\eqref{simple}`,
  `\eqref{kappaV}`, Remarks 4.1–4.3, lines 1061–1228): `qssaClassicalTimescale`, `piDerivZero`,
  `piDerivPeak`, `hasDerivWithinAt_qssaPerturb_zero`, `hasDerivAt_qssaPerturb_dgPeakTime`,
  `exists_halfway_qssaPerturb`, `hasDerivAt_qssaPerturb_halfway`, `qssaInitialLayerTimescale`,
  `qssaTheta`, `qssaPsi`, `qssaTimescaleT1`, `qssaTimescaleT2`, `qssaTimescaleT3`,
  `qssaInitialLayerTimescale_eq_harmonic`, `qssaTimescaleT2_T3_le`,
  `qssaInitialLayerTimescale_le_bound`, `IsRefSubstrateSolution`, `refSubstrateSol`,
  `refSubstrate_implicit_law`, `refSubstrateTime90Exact`, `refSubstrateTime90Approx`,
  `refSubstrateTime90_properties`, `initial_layer_s_ge_nine_tenths`,
  `timescale_bound_le_approx_iff`, `kappaV_suitability_iff`, `prop_qssa_suitability`,
  `not_timescale_bound_without_T1`, `numerical_qssa_suitability_examples`.

## Formalization Notes

In `arXiv:2209.06667v1`, Section 4.2, display `\eqref{T3}` (line 1124), the middle expression prints
`\tilde q_m V d'(V \tilde q_m)` in the numerator instead of `\tilde q_m V d'(\tilde q_m)` (which is
used to obtain the right-hand side `(2 (K + s(t_m))^2 / K) (\theta / \psi)` on line 1125 from
`\eqref{eq:pitm}` on line 1073). Along the canonical pure-TG trajectory at
`(K, L, V, κ) = (1, 1, 2, 0)`, evaluating `d'` at `2 * q̃_m` strictly underestimates both the
right-hand side `(2 (K + s(t_m))^2 / K) (\theta / \psi)` and the harmonic sum `T`
(`errata_timescale_T3_extra_V`; repaired in `qssaTimescaleT3`).
-/

@[expose] public section
noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Classical Fast Timescale and Perturbation Velocities -/

/-- Classical frozen-substrate fast QSSA relaxation timescale. -/
def qssaClassicalTimescale (L V κ qTilde : ℝ) : ℝ :=
  1 / (L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde))

/-- Defining equality for `qssaClassicalTimescale`. -/
theorem qssaClassicalTimescale_def (L V κ qTilde : ℝ) : qssaClassicalTimescale L V κ qTilde =
    1 / (L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde)) := rfl

/-- Strict positivity of `qssaClassicalTimescale` for `0 < L`, `0 < V`, `0 ≤ κ`, `0 ≤ qTilde`. -/
theorem qssaClassicalTimescale_pos {L V κ qTilde : ℝ}
    (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hqT : 0 ≤ qTilde) :
    0 < qssaClassicalTimescale L V κ qTilde := by
  rw [qssaClassicalTimescale_def]
  exact div_pos zero_lt_one (mul_pos (mul_pos hL hV)
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity)))

/-- Relation `qssaClassicalTimescale L V κ qTilde = -1 / qssaLinearEigenvalue L V κ qTilde`. -/
theorem qssaClassicalTimescale_eq_neg_inv_eigenvalue (L V κ qTilde : ℝ) :
    qssaClassicalTimescale L V κ qTilde = -1 / qssaLinearEigenvalue L V κ qTilde := by
  rw [qssaClassicalTimescale_def, qssaLinearEigenvalue_def, show
    -L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde) =
      -(L * V * (1 / (1 + qTilde) ^ 2 + 4 * κ * qTilde)) by ring, div_neg, neg_div, neg_neg]

/-- Initial right-hand perturbation velocity at `t = 0` for pure-TG initial data. -/
def piDerivZero (K L V κ : ℝ) : ℝ :=
  let q₀ := qssaRoot K V κ 1
  m1 K 1 * L + (K / (K + 1) ^ 2) * m1 K 1 / (V * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀))

/-- Defining equality for `piDerivZero`. -/
theorem piDerivZero_def (K L V κ : ℝ) : piDerivZero K L V κ = m1 K 1 * L +
    (K / (K + 1) ^ 2) * m1 K 1 /
      (V * (1 / (1 + qssaRoot K V κ 1) ^ 2 + 4 * κ * qssaRoot K V κ 1)) := rfl

/-- Strict positivity of `piDerivZero K L V κ` for `0 < K`, `0 < L`, `0 < V`, and `0 ≤ κ`. -/
theorem piDerivZero_pos {K L V κ : ℝ} (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    0 < piDerivZero K L V κ := by
  rw [piDerivZero_def]; have hq0 := qssaRoot_nonneg K V κ 1; have hm1 := m1_pos hK zero_lt_one
  exact add_pos (mul_pos hm1 hL) (div_pos (mul_pos (by positivity) hm1)
    (mul_pos hV (add_pos_of_pos_of_nonneg (by positivity) (by positivity))))

/-- Right-hand derivative of the QSSA perturbation at `t = 0` for pure-TG initial data. -/
theorem hasDerivWithinAt_qssaPerturb_zero {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0; let q₀ := qssaRoot K V κ 1
    0 < q₀ ∧ L * V * (q₀ * (2 * κ * q₀ + 1 / (1 + q₀))) +
      (K / (K + 1) ^ 2) * m1 K 1 / (V * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀)) = piDerivZero K L V κ ∧
    HasDerivWithinAt (qssaPerturb K V κ s q) (piDerivZero K L V κ) (Ici 0) 0 := by
  intro s q q₀
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hq0_pos : 0 < q₀ := qssaRoot_pos hK hV hκ zero_lt_one hadm
  have hspec : V * dgLoss κ q₀ = m1 K 1 := qssaRoot_spec hK hV hκ zero_le_one hadm
  have h1q0 : 1 + qssaRoot K V κ 1 ≠ 0 := by dsimp only [q₀] at hq0_pos; linarith
  have hprod : q₀ * (2 * κ * q₀ + 1 / (1 + q₀)) = dgLoss κ q₀ := by
    dsimp only [q₀]; rw [dgLoss_def, m2_def]; field_simp [h1q0]; ring
  have hpi0_d : piDerivZero K L V κ =
      m1 K 1 * L + (K / (K + 1) ^ 2) * m1 K 1 / (V * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀)) :=
    piDerivZero_def K L V κ
  have hd := hasDerivWithinAt_qssaPerturb hK hL hV hκ hsol.toSQSubsystem
    (by linarith [hs0]) (by linarith [hq0]) (le_rfl : (0 : ℝ) ≤ 0) (by rwa [hs0])
  refine ⟨hq0_pos, by rw [hprod, hpi0_d]; nlinarith, hd.congr_deriv ?_⟩
  rw [qssaPerturb_zero_of_q_zero (K := K) (V := V) (κ := κ) hs0 hq0, hs0, hq0,
    qpiBracket_def, piDerivZero_def]
  have hbr : -L * V * -qssaRoot K V κ 1 * (2 * κ * (2 * qssaRoot K V κ 1 + -qssaRoot K V κ 1) +
      1 / ((1 + qssaRoot K V κ 1) * (1 + qssaRoot K V κ 1 + -qssaRoot K V κ 1))) =
      L * (V * dgLoss κ (qssaRoot K V κ 1)) := by rw [dgLoss_def, m2_def]; field_simp [h1q0]; ring
  dsimp only [q₀] at hspec; rw [hbr, hspec]; ring

/-- Perturbation velocity at the peak diacylglycerol time `t_m = dgPeakTime K L V κ`. -/
def piDerivPeak (K L V κ : ℝ) : ℝ :=
  let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
  (K / (K + s_m) ^ 2) / (V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m)) * (m1 K s_m - V * κ * q_m ^ 2)

/-- Defining equality for `piDerivPeak`. -/
theorem piDerivPeak_def (K L V κ : ℝ) : piDerivPeak K L V κ =
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
    (K / (K + s_m) ^ 2) /
      (V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m)) * (m1 K s_m - V * κ * q_m ^ 2) := rfl

/-- Substrate-decay identity `m1 K s_m - V * κ * q_m ^ 2 = m1 K s_m / 2 + V * m2 q_m / 2`. -/
theorem dgPeakTime_s_vel_eq_half_sum {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
    m1 K s_m - V * κ * q_m ^ 2 = m1 K s_m / 2 + V * m2 q_m / 2 := by
  intro s_m q_m; have hbal := dgPeakTime_dgLoss_eq hK hL hV hκ
  rw [(dgPeakTime_q_eq_qssaRoot hK hL hV hκ).1, dgLoss_def] at hbal
  dsimp only [s_m, q_m]; linarith

/-- Strict positivity of `piDerivPeak K L V κ` for `0 < K`, `0 < L`, `0 < V`, and `0 ≤ κ`. -/
theorem piDerivPeak_pos {K L V κ : ℝ} (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    0 < piDerivPeak K L V κ := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
  have hpim_d : piDerivPeak K L V κ = (K / (K + s_m) ^ 2) /
      (V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m)) * (m1 K s_m - V * κ * q_m ^ 2) :=
    piDerivPeak_def K L V κ
  have hsm_pos : 0 < s_m :=
    hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le (dgPeakTime_pos hK hL hV hκ).le
  have hqm_nn : 0 ≤ q_m := qssaRoot_nonneg K V κ s_m
  have hvel : m1 K s_m - V * κ * q_m ^ 2 = m1 K s_m / 2 + V * m2 q_m / 2 :=
    dgPeakTime_s_vel_eq_half_sum hK hL hV hκ
  have hm2_nn := div_nonneg (mul_nonneg hV.le (m2_nonneg hqm_nn)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hpim_d]; exact mul_pos (div_pos (by positivity) (mul_pos hV
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity)))) (by linarith [m1_pos hK hsm_pos])

/-- Unconditional derivative of the QSSA perturbation at `dgPeakTime K L V κ`. -/
theorem hasDerivAt_qssaPerturb_dgPeakTime {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0
    let t_m := dgPeakTime K L V κ; let q_m := qssaRoot K V κ (s t_m)
    piDerivPeak K L V κ = (K / (K + s t_m) ^ 2) / (V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m)) *
      (m1 K (s t_m) / 2 + V * m2 q_m / 2) ∧
    HasDerivAt (qssaPerturb K V κ s q) (piDerivPeak K L V κ) t_m := by
  intro s q t_m q_m
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  obtain ⟨hq_eq, hw_eq⟩ := dgPeakTime_q_eq_qssaRoot hK hL hV hκ
  have hvel : m1 K (s t_m) - V * κ * q_m ^ 2 = m1 K (s t_m) / 2 + V * m2 q_m / 2 :=
    dgPeakTime_s_vel_eq_half_sum hK hL hV hκ
  have hpim_d : piDerivPeak K L V κ = (K / (K + s t_m) ^ 2) /
      (V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m)) * (m1 K (s t_m) - V * κ * q_m ^ 2) :=
    piDerivPeak_def K L V κ
  have hd := hasDerivAt_qssaPerturb hK hL hV hκ hsol.toSQSubsystem
    (by linarith [hs0]) (by linarith [hq0]) (dgPeakTime_pos hK hL hV hκ)
    (dgPeakTime_admissible hK hL hV hκ)
  exact ⟨by rw [hpim_d, hvel], hd.congr_deriv (by rw [hw_eq, hq_eq, piDerivPeak_def]; ring)⟩

private lemma admissible_on_Ici_of_admissible_one {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hadm : 0 < κ ∨ m1 K 1 < V) {t : ℝ} (ht : 0 ≤ t) :
    0 < κ ∨ m1 K (lipolysisSolS K L V κ 0 t) < V := by
  refine hadm.imp id fun hm1_lt ↦ ?_
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem; have hs_nn := (hsq.s_pos hK hL hV hκ hs0 hq0.symm.le ht).le
  have hs_le : lipolysisSolS K L V κ 0 t ≤ 1 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hs0.le
    · exact (hsq.strictAntiOn_s hK hL hV hκ hs0 hq0.symm.le
        (by rw [hq0]; linarith [m1_pos hK zero_lt_one]) (le_rfl : (0 : ℝ) ≤ 0) ht ht_pos).le.trans
        hs0.le
  exact ((strictMonoOn_m1_Ici hK).monotoneOn hs_nn zero_le_one hs_le).trans_lt hm1_lt

/-- Existence of a halfway-up time `t_half ∈ Ioo 0 (dgPeakTime K L V κ)` where `q = q̃ / 2`. -/
theorem exists_halfway_qssaPerturb {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0
    ∃ t_half ∈ Ioo 0 (dgPeakTime K L V κ),
      qssaPerturb K V κ s q t_half = -qssaRoot K V κ (s t_half) / 2 ∧
      q t_half = qssaRoot K V κ (s t_half) / 2 := by
  intro s q; obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem; have htm_pos := dgPeakTime_pos hK hL hV hκ
  let φ : ℝ → ℝ := fun t ↦ q t - qssaRoot K V κ (s t) / 2
  have hφ_cont : ContinuousOn φ (Icc 0 (dgPeakTime K L V κ)) :=
    (hsq.continuousOn_q.mono Icc_subset_Ici_self).sub
      (((continuousOn_qssaRoot hK hV hκ).comp (hsq.continuousOn_s.mono Icc_subset_Ici_self)
        fun t ht ↦ ⟨(hsq.s_pos hK hL hV hκ hs0 hq0.symm.le ht.1).le,
          admissible_on_Ici_of_admissible_one hK hL hV hκ hadm ht.1⟩).div_const 2)
  have hφ0_neg : φ 0 < 0 := by
    dsimp only [φ, s, q]; rw [hs0, hq0]; linarith [qssaRoot_pos hK hV hκ zero_lt_one hadm]
  have hφtm_pos : 0 < φ (dgPeakTime K L V κ) := by
    dsimp only [φ, s, q]; rw [(dgPeakTime_q_eq_qssaRoot hK hL hV hκ).1]
    linarith [qssaRoot_pos hK hV hκ (hsq.s_pos hK hL hV hκ hs0 hq0.symm.le htm_pos.le)
      (dgPeakTime_admissible hK hL hV hκ)]
  obtain ⟨t_half, ht_mem, ht_z⟩ :=
    intermediate_value_Icc htm_pos.le hφ_cont ⟨hφ0_neg.le, hφtm_pos.le⟩
  have hq_half : q t_half = qssaRoot K V κ (s t_half) / 2 := by dsimp only [φ] at ht_z; linarith
  exact ⟨t_half, ⟨lt_of_le_of_ne ht_mem.1 fun h ↦ by rw [← h] at ht_z; linarith,
    lt_of_le_of_ne ht_mem.2 fun h ↦ by rw [h] at ht_z; linarith⟩,
    by rw [qssaPerturb_def, hq_half]; ring, hq_half⟩

/-- Exact perturbation derivative and two-sided bracket bounds at any halfway-up timepoint. -/
theorem hasDerivAt_qssaPerturb_halfway {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    {t_half : ℝ} (ht : t_half ∈ Ioo 0 (dgPeakTime K L V κ))
    (hhalf : qssaPerturb K V κ (lipolysisSolS K L V κ 0) (lipolysisSolQ K L V κ 0) t_half =
      -qssaRoot K V κ (lipolysisSolS K L V κ 0 t_half) / 2)
    (hadm : 0 < κ ∨ m1 K (lipolysisSolS K L V κ 0 t_half) < V) :
    let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0
    let qT := qssaRoot K V κ (s t_half)
    HasDerivAt (qssaPerturb K V κ s q)
      (L * V * ((3 / 2) * κ * qT ^ 2 + 1 / (2 + qT) * m2 qT) +
        (K / (K + s t_half) ^ 2) / (V * (1 / (1 + qT) ^ 2 + 4 * κ * qT)) *
          (m1 K (s t_half) - V * κ * q t_half ^ 2)) t_half ∧
    ((1 / (2 + qT)) * (m1 K (s t_half) / V) ≤ (3 / 2) * κ * qT ^ 2 + 1 / (2 + qT) * m2 qT ∧
      (3 / 2) * κ * qT ^ 2 + 1 / (2 + qT) * m2 qT ≤ (3 / 4) * (m1 K (s t_half) / V)) ∧
    (m1 K (s t_half) / 2 + V * m2 (q t_half) / 2 < m1 K (s t_half) - V * κ * q t_half ^ 2 ∧
      m1 K (s t_half) - V * κ * q t_half ^ 2 ≤ m1 K (s t_half)) := by
  intro s q qT
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hs_pos : 0 < s t_half := hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le ht.1.le
  have hqT_pos : 0 < qT := qssaRoot_pos hK hV hκ hs_pos hadm
  have hd := hasDerivAt_qssaPerturb hK hL hV hκ hsol.toSQSubsystem
    (by linarith [hs0]) (by linarith [hq0]) ht.1 hadm
  have halg (r : ℝ) (hr : 0 < r) : (-L * V * (-r / 2) * qpiBracket κ r (-r / 2) =
        L * V * ((3 / 2) * κ * r ^ 2 + 1 / (2 + r) * m2 r)) ∧
      (1 / (2 + r)) * dgLoss κ r ≤ (3 / 2) * κ * r ^ 2 + 1 / (2 + r) * m2 r ∧
      (3 / 2) * κ * r ^ 2 + 1 / (2 + r) * m2 r ≤ (3 / 4) * dgLoss κ r := by
    have h1 : 1 + r ≠ 0 := by linarith
    have h2 : 2 + r ≠ 0 := by linarith
    refine ⟨by rw [qpiBracket_def, m2_def, show 1 + r + -r / 2 = (2 + r) / 2 by ring]
               field_simp [h1, h2]; ring, ?_, ?_⟩
    · rw [dgLoss_def]
      have hd1 : (3 / 2) * κ * r ^ 2 + 1 / (2 + r) * m2 r -
          (1 / (2 + r)) * (m2 r + 2 * κ * r ^ 2) = κ * r ^ 2 * (2 + 3 * r) / (2 * (2 + r)) := by
        field_simp [h2]; ring
      linarith [show 0 ≤ κ * r ^ 2 * (2 + 3 * r) / (2 * (2 + r)) by positivity]
    · rw [dgLoss_def]; have hm2 := m2_nonneg hr.le
      have hd2 : (3 / 4) * (m2 r + 2 * κ * r ^ 2) -
          ((3 / 2) * κ * r ^ 2 + 1 / (2 + r) * m2 r) = m2 r * (2 + 3 * r) / (4 * (2 + r)) := by
        field_simp [h2]; ring
      linarith [show 0 ≤ m2 r * (2 + 3 * r) / (4 * (2 + r)) by positivity]
  obtain ⟨hfirst, hlb, hub⟩ := halg qT hqT_pos
  have hspec : m1 K (s t_half) / V = dgLoss κ qT := by
    rw [← qssaRoot_spec hK hV hκ hs_pos.le hadm, mul_div_cancel_left₀ _ hV.ne']
  have hdg_lt : V * dgLoss κ (q t_half) < m1 K (s t_half) := by
    nlinarith [(strictMonoOn_q_Icc_dgPeakTime hK hL hV hκ).1 t_half ⟨ht.1.le, ht.2⟩]
  rw [dgLoss_def] at hdg_lt
  refine ⟨hd.congr_deriv ?_, ⟨by rwa [hspec], by rwa [hspec]⟩,
    ⟨by linarith, by linarith [mul_nonneg (mul_nonneg hV.le hκ) (sq_nonneg (q t_half))]⟩⟩
  have hhalf' : qssaPerturb K V κ s q t_half = -qT / 2 := hhalf
  change -L * V * qssaPerturb K V κ s q t_half *
      qpiBracket κ qT (qssaPerturb K V κ s q t_half) + _ = _
  rw [hhalf', hfirst]; ring

/-! ## 2. Initial-Layer Timescale, Harmonic Decomposition, and Upper Bound -/

/-- Estimated initial-layer duration `2 * q_m / (piDerivZero + piDerivPeak)`. -/
def qssaInitialLayerTimescale (K L V κ : ℝ) : ℝ :=
  2 * qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) /
    (piDerivZero K L V κ + piDerivPeak K L V κ)

/-- Defining equality for `qssaInitialLayerTimescale`. -/
theorem qssaInitialLayerTimescale_def (K L V κ : ℝ) : qssaInitialLayerTimescale K L V κ =
    2 * qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) /
      (piDerivZero K L V κ + piDerivPeak K L V κ) := rfl

/-- Strict positivity of `qssaInitialLayerTimescale K L V κ`. -/
theorem qssaInitialLayerTimescale_pos {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    0 < qssaInitialLayerTimescale K L V κ := by
  rw [qssaInitialLayerTimescale_def]
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hqm_pos := qssaRoot_pos hK hV hκ
    (hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le (dgPeakTime_pos hK hL hV hκ).le)
    (dgPeakTime_admissible hK hL hV hκ)
  exact div_pos (by linarith)
    (add_pos (piDerivZero_pos hK hL hV hκ) (piDerivPeak_pos hK hL hV hκ))

/-- Dimensionless logarithmic-derivative ratio `q * d'(q) / d(q)`. -/
def qssaTheta (κ q : ℝ) : ℝ := q * (1 / (1 + q) ^ 2 + 4 * κ * q) / dgLoss κ q

/-- Defining equality for `qssaTheta`. -/
theorem qssaTheta_def (κ q : ℝ) :
    qssaTheta κ q = q * (1 / (1 + q) ^ 2 + 4 * κ * q) / dgLoss κ q := rfl

/-- Exact QSSA scaling identity `V * q̃ * d'(q̃) = qssaTheta κ q̃ * m1 K s`. -/
theorem V_mul_qssaRoot_deriv_dgLoss_eq {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 ≤ κ) (hs : 0 < s) (hadm : 0 < κ ∨ m1 K s < V) :
    let qT := qssaRoot K V κ s
    V * qT * (1 / (1 + qT) ^ 2 + 4 * κ * qT) = qssaTheta κ qT * m1 K s := by
  intro qT; have hdg_pos := dgLoss_pos hκ (qssaRoot_pos hK hV hκ hs hadm)
  dsimp only [qT]; rw [qssaTheta_def, ← qssaRoot_spec hK hV hκ hs.le hadm]
  field_simp [hdg_pos.ne']

/-- Sharp interval enclosure `qssaTheta κ q ∈ Icc (1 / (1 + q)) 2` for `0 ≤ κ` and `0 < q`. -/
theorem qssaTheta_mem_Icc {κ q : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q) :
    qssaTheta κ q ∈ Icc (1 / (1 + q)) 2 := by
  have h1q : 0 < 1 + q := by linarith
  have hdg := dgLoss_pos hκ hq
  rw [qssaTheta_def, mem_Icc, le_div_iff₀ hdg, div_le_iff₀ hdg, dgLoss_def, m2_def]
  refine ⟨?_, ?_⟩
  · have hd : q * (1 / (1 + q) ^ 2 + 4 * κ * q) - 1 / (1 + q) * (q / (1 + q) + 2 * κ * q ^ 2) =
        2 * κ * q ^ 2 * (1 + 2 * q) / (1 + q) := by field_simp [h1q.ne']; ring
    linarith [show 0 ≤ 2 * κ * q ^ 2 * (1 + 2 * q) / (1 + q) by positivity]
  · have hd : 2 * (q / (1 + q) + 2 * κ * q ^ 2) - q * (1 / (1 + q) ^ 2 + 4 * κ * q) =
        q * (1 + 2 * q) / (1 + q) ^ 2 := by field_simp [h1q.ne']; ring
    linarith [show 0 ≤ q * (1 + 2 * q) / (1 + q) ^ 2 by positivity]

/-- Uniform enclosure `qssaTheta κ q ∈ Icc (1 / 2) 2` whenever `0 ≤ κ`, `0 < q`, and `q ≤ 1`. -/
theorem qssaTheta_mem_Icc_of_le_one {κ q : ℝ} (hκ : 0 ≤ κ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    qssaTheta κ q ∈ Icc (1 / 2) 2 := by
  obtain ⟨hlb, hub⟩ := qssaTheta_mem_Icc hκ hq0
  have hhalf : (1 / 2 : ℝ) ≤ 1 / (1 + q) :=
    (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
  exact ⟨hhalf.trans hlb, hub⟩

/-- Dimensionless substrate-velocity fraction `(m1 K s(t_m) - V * κ * q_m ^ 2) / m1 K s(t_m)`. -/
def qssaPsi (K L V κ : ℝ) : ℝ :=
  let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)
  (m1 K s_m - V * κ * qssaRoot K V κ s_m ^ 2) / m1 K s_m

/-- Defining equality for `qssaPsi`. -/
theorem qssaPsi_def (K L V κ : ℝ) : qssaPsi K L V κ =
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)
    (m1 K s_m - V * κ * qssaRoot K V κ s_m ^ 2) / m1 K s_m := rfl

/-- Enclosure `qssaPsi K L V κ ∈ Icc (1 / 2) 1` and multiplicative identity at `dgPeakTime`. -/
theorem qssaPsi_mem_Icc {K L V κ : ℝ} (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
    qssaPsi K L V κ ∈ Icc (1 / 2) 1 ∧
      m1 K s_m - V * κ * q_m ^ 2 = qssaPsi K L V κ * m1 K s_m := by
  intro s_m q_m
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hm1_pos : 0 < m1 K s_m := m1_pos hK
    (hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le (dgPeakTime_pos hK hL hV hκ).le)
  have hvel : m1 K s_m - V * κ * q_m ^ 2 = m1 K s_m / 2 + V * m2 q_m / 2 :=
    dgPeakTime_s_vel_eq_half_sum hK hL hV hκ
  have hm2_nn := div_nonneg (mul_nonneg hV.le (m2_nonneg (qssaRoot_nonneg K V κ s_m)))
    (by norm_num : (0 : ℝ) ≤ 2)
  have hψ_d : qssaPsi K L V κ = (m1 K s_m - V * κ * q_m ^ 2) / m1 K s_m := qssaPsi_def K L V κ
  rw [hψ_d]; exact ⟨⟨(le_div_iff₀ hm1_pos).mpr (by linarith),
    (div_le_iff₀ hm1_pos).mpr (by linarith [show 0 ≤ V * κ * q_m ^ 2 by positivity])⟩,
    (div_mul_cancel₀ _ hm1_pos.ne').symm⟩

/-- First harmonic component `(2 / m1 K 1) * (q_m / L)` of the initial-layer timescale. -/
def qssaTimescaleT1 (K L V κ : ℝ) : ℝ :=
  (2 / m1 K 1) * (qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) / L)

/-- Defining equality for `qssaTimescaleT1`. -/
theorem qssaTimescaleT1_def (K L V κ : ℝ) : qssaTimescaleT1 K L V κ =
    (2 / m1 K 1) * (qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) / L) := rfl

/-- Simplified parameter expression `qssaTimescaleT1 K L V κ = 2 * (K + 1) * (q_m / L)`. -/
theorem qssaTimescaleT1_eq {K L V κ : ℝ} (hK : 0 < K) : qssaTimescaleT1 K L V κ =
    2 * (K + 1) * (qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)) / L) := by
  rw [qssaTimescaleT1_def, m1_def]; field_simp [show K + 1 ≠ 0 by linarith]

/-- Second harmonic component of the initial-layer timescale (`t = 0` QSSA adaptation). -/
def qssaTimescaleT2 (K L V κ : ℝ) : ℝ :=
  let q₀ := qssaRoot K V κ 1
  let q_m := qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ))
  (2 / (K / (K + 1) ^ 2)) * (q_m / q₀) * (V * q₀ * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀) / m1 K 1)

/-- Defining equality for `qssaTimescaleT2`. -/
theorem qssaTimescaleT2_def (K L V κ : ℝ) : qssaTimescaleT2 K L V κ =
    let q₀ := qssaRoot K V κ 1
    let q_m := qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ))
    (2 / (K / (K + 1) ^ 2)) * (q_m / q₀) *
      (V * q₀ * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀) / m1 K 1) := rfl

/-- Third harmonic component of the initial-layer timescale (`t = dgPeakTime` QSSA adaptation). -/
def qssaTimescaleT3 (K L V κ : ℝ) : ℝ :=
  let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
  (2 / (K / (K + s_m) ^ 2)) *
    (q_m * V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m) / (m1 K s_m - V * κ * q_m ^ 2))

/-- Defining equality for `qssaTimescaleT3`. -/
theorem qssaTimescaleT3_def (K L V κ : ℝ) : qssaTimescaleT3 K L V κ =
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q_m := qssaRoot K V κ s_m
    (2 / (K / (K + s_m) ^ 2)) *
      (q_m * V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m) / (m1 K s_m - V * κ * q_m ^ 2)) := rfl

/-- Strict inequalities `0 < s(t_m) < 1` and `0 < q_m < q₀` under admissibility at `s = 1`. -/
theorem dgPeakTime_qssaRoot_lt_initial {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ)
    0 < s_m ∧ s_m < 1 ∧ 0 < qssaRoot K V κ s_m ∧ qssaRoot K V κ s_m < qssaRoot K V κ 1 := by
  intro s_m; obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have htm := dgPeakTime_pos hK hL hV hκ
  have hsm_pos : 0 < s_m := hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le htm.le
  have hsm_lt1 : s_m < 1 := by
    have hlt := hsol.toSQSubsystem.strictAntiOn_s hK hL hV hκ hs0 hq0.symm.le
      (by rw [hq0]; linarith [m1_pos hK zero_lt_one]) (le_rfl : (0 : ℝ) ≤ 0) htm.le htm
    rwa [hs0] at hlt
  have hadm_m := dgPeakTime_admissible hK hL hV hκ
  exact ⟨hsm_pos, hsm_lt1, qssaRoot_pos hK hV hκ hsm_pos hadm_m,
    strictMonoOn_qssaRoot hK hV hκ ⟨hsm_pos.le, hadm_m⟩ ⟨zero_le_one, hadm⟩ hsm_lt1⟩

/-- Dimensionless `θ`/`ψ` representations of `qssaTimescaleT2` and `qssaTimescaleT3` together with
`qssaInitialLayerTimescale = 1 / (T₁⁻¹ + T₂⁻¹ + T₃⁻¹)`. -/
theorem qssaInitialLayerTimescale_eq_harmonic {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q₀ := qssaRoot K V κ 1
    let q_m := qssaRoot K V κ s_m
    0 < qssaTimescaleT1 K L V κ ∧ 0 < qssaTimescaleT2 K L V κ ∧ 0 < qssaTimescaleT3 K L V κ ∧
    qssaTimescaleT2 K L V κ = (2 * (K + 1) ^ 2 / K) * (q_m / q₀) * qssaTheta κ q₀ ∧
    qssaTimescaleT3 K L V κ = (2 * (K + s_m) ^ 2 / K) * (qssaTheta κ q_m / qssaPsi K L V κ) ∧
    qssaInitialLayerTimescale K L V κ =
      1 / ((qssaTimescaleT1 K L V κ)⁻¹ + (qssaTimescaleT2 K L V κ)⁻¹ +
        (qssaTimescaleT3 K L V κ)⁻¹) := by
  intro s_m q₀ q_m
  obtain ⟨hsm_pos, _, hqm_pos, _⟩ : 0 < s_m ∧ s_m < 1 ∧ 0 < q_m ∧ q_m < q₀ :=
    dgPeakTime_qssaRoot_lt_initial hK hL hV hκ hadm
  obtain ⟨hψ_mem, hψ_mul⟩ :
      qssaPsi K L V κ ∈ Icc (1 / 2) 1 ∧ m1 K s_m - V * κ * q_m ^ 2 = qssaPsi K L V κ * m1 K s_m :=
    qssaPsi_mem_Icc hK hL hV hκ
  have hq0_pos : 0 < q₀ := qssaRoot_pos hK hV hκ zero_lt_one hadm
  have hm1_1_pos := m1_pos hK zero_lt_one; have hm1_m_pos := m1_pos hK hsm_pos
  have hθ0 : V * q₀ * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀) = qssaTheta κ q₀ * m1 K 1 :=
    V_mul_qssaRoot_deriv_dgLoss_eq hK hV hκ zero_lt_one hadm
  have hθm : V * q_m * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m) = qssaTheta κ q_m * m1 K s_m :=
    V_mul_qssaRoot_deriv_dgLoss_eq hK hV hκ hsm_pos (dgPeakTime_admissible hK hL hV hκ)
  have hψ_pos : 0 < qssaPsi K L V κ := by linarith [hψ_mem.1]
  have hd0_pos : 0 < 1 / (1 + q₀) ^ 2 + 4 * κ * q₀ :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hdm_pos : 0 < 1 / (1 + q_m) ^ 2 + 4 * κ * q_m :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hvel_pos : 0 < m1 K s_m - V * κ * q_m ^ 2 := hψ_mul.symm ▸ mul_pos hψ_pos hm1_m_pos
  have hT1_d : qssaTimescaleT1 K L V κ = (2 / m1 K 1) * (q_m / L) := qssaTimescaleT1_def K L V κ
  have hT2_d : qssaTimescaleT2 K L V κ = (2 / (K / (K + 1) ^ 2)) * (q_m / q₀) *
      (V * q₀ * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀) / m1 K 1) := qssaTimescaleT2_def K L V κ
  have hT3_d : qssaTimescaleT3 K L V κ = (2 / (K / (K + s_m) ^ 2)) *
      (q_m * V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m) / (m1 K s_m - V * κ * q_m ^ 2)) :=
    qssaTimescaleT3_def K L V κ
  have hpi0_d : piDerivZero K L V κ =
      m1 K 1 * L + (K / (K + 1) ^ 2) * m1 K 1 / (V * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀)) :=
    piDerivZero_def K L V κ
  have hpim_d : piDerivPeak K L V κ = (K / (K + s_m) ^ 2) /
      (V * (1 / (1 + q_m) ^ 2 + 4 * κ * q_m)) * (m1 K s_m - V * κ * q_m ^ 2) :=
    piDerivPeak_def K L V κ
  have hT_d : qssaInitialLayerTimescale K L V κ =
      2 * q_m / (piDerivZero K L V κ + piDerivPeak K L V κ) :=
    qssaInitialLayerTimescale_def K L V κ
  have hK1_ne : K + 1 ≠ 0 := by linarith
  have hKsm_ne : K + s_m ≠ 0 := by linarith
  have hT2_eq : qssaTimescaleT2 K L V κ =
      (2 * (K + 1) ^ 2 / K) * (q_m / q₀) * qssaTheta κ q₀ := by
    rw [hT2_d, hθ0]; field_simp [hK.ne', hK1_ne, hm1_1_pos.ne']
  have hT3_eq : qssaTimescaleT3 K L V κ =
      (2 * (K + s_m) ^ 2 / K) * (qssaTheta κ q_m / qssaPsi K L V κ) := by
    rw [hT3_d, show q_m * V = V * q_m by ring, hθm, hψ_mul]
    field_simp [hK.ne', hKsm_ne, hm1_m_pos.ne', hψ_pos.ne']
  have hinv1 : (qssaTimescaleT1 K L V κ)⁻¹ = (m1 K 1 * L) / (2 * q_m) := by
    rw [hT1_d]; field_simp [hm1_1_pos.ne', hqm_pos.ne', hL.ne']
  have hinv2 : (qssaTimescaleT2 K L V κ)⁻¹ =
      ((K / (K + 1) ^ 2) * m1 K 1 / (V * (1 / (1 + q₀) ^ 2 + 4 * κ * q₀))) / (2 * q_m) := by
    rw [hT2_d]; field_simp [hK.ne', hK1_ne, hq0_pos.ne', hqm_pos.ne', hV.ne', hd0_pos.ne',
      hm1_1_pos.ne']
  have hinv3 : (qssaTimescaleT3 K L V κ)⁻¹ = piDerivPeak K L V κ / (2 * q_m) := by
    rw [hT3_d, hpim_d]
    field_simp [hK.ne', hKsm_ne, hqm_pos.ne', hV.ne', hdm_pos.ne', hvel_pos.ne']
  have hsum_pos := add_pos (piDerivZero_pos hK hL hV hκ) (piDerivPeak_pos hK hL hV hκ)
  refine ⟨(by rw [hT1_d]; exact mul_pos (div_pos zero_lt_two hm1_1_pos) (div_pos hqm_pos hL)),
    (by rw [hT2_eq]; exact mul_pos (mul_pos (by positivity) (div_pos hqm_pos hq0_pos))
          (lt_of_lt_of_le (by positivity) (qssaTheta_mem_Icc hκ hq0_pos).1)),
    (by rw [hT3_eq]; exact mul_pos (by positivity)
          (div_pos (lt_of_lt_of_le (by positivity) (qssaTheta_mem_Icc hκ hqm_pos).1) hψ_pos)),
    hT2_eq, hT3_eq, ?_⟩
  rw [hinv1, hinv2, hinv3, hT_d, hpi0_d]; rw [hpi0_d] at hsum_pos
  field_simp [hqm_pos.ne', hsum_pos.ne']

/-- Counterexample along the canonical pure-TG trajectory at `(K, L, V, κ) = (1, 1, 2, 0)` showing
that evaluating `d'` at `V * q_m` instead of `q_m` in the peak-time harmonic component strictly
underestimates both `(2 * (K + s_m) ^ 2 / K) * (qssaTheta κ q_m / qssaPsi K L V κ)` and the
harmonic sum `qssaInitialLayerTimescale K L V κ`. -/
theorem errata_timescale_T3_extra_V :
    let s_m := lipolysisSolS 1 1 2 0 0 (dgPeakTime 1 1 2 0)
    let q_m := qssaRoot 1 2 0 s_m
    let T3_extraV := (2 / (1 / (1 + s_m) ^ 2)) *
      (q_m * 2 * (1 / (1 + 2 * q_m) ^ 2 + 4 * 0 * (2 * q_m)) / (m1 1 s_m - 2 * 0 * q_m ^ 2))
    0 < T3_extraV ∧
    T3_extraV < (2 * (1 + s_m) ^ 2 / 1) * (qssaTheta 0 q_m / qssaPsi 1 1 2 0) ∧
    1 / ((qssaTimescaleT1 1 1 2 0)⁻¹ + (qssaTimescaleT2 1 1 2 0)⁻¹ + T3_extraV⁻¹) <
      qssaInitialLayerTimescale 1 1 2 0 := by
  intro s_m q_m T3_extraV
  have hadm : (0 : ℝ) < 0 ∨ m1 1 1 < 2 := Or.inr (by rw [m1_def]; norm_num)
  obtain ⟨hsm_pos, _, hqm_pos, _⟩ :
      0 < s_m ∧ s_m < 1 ∧ 0 < q_m ∧ q_m < qssaRoot 1 2 0 1 :=
    dgPeakTime_qssaRoot_lt_initial zero_lt_one zero_lt_one zero_lt_two le_rfl hadm
  obtain ⟨hT1_pos, hT2_pos, hT3_pos, _, hT3_eq, hT_harm⟩ :=
    qssaInitialLayerTimescale_eq_harmonic zero_lt_one zero_lt_one zero_lt_two le_rfl hadm
  have hm1_pos : 0 < m1 1 s_m := m1_pos zero_lt_one hsm_pos
  have hc_pos : 0 < 2 / (1 / (1 + s_m) ^ 2) := div_pos zero_lt_two (by positivity)
  have h1q_pos : 0 < 1 + q_m := by linarith
  have h12q_pos : 0 < 1 + 2 * q_m := by linarith
  have hd_lt : 1 / (1 + 2 * q_m) ^ 2 < 1 / (1 + q_m) ^ 2 :=
    div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos h1q_pos)
      (by nlinarith : (1 + q_m) ^ 2 < (1 + 2 * q_m) ^ 2)
  have hT3_extra_eq : T3_extraV =
      (2 / (1 / (1 + s_m) ^ 2)) * (q_m * 2 * (1 / (1 + 2 * q_m) ^ 2) / m1 1 s_m) := by
    dsimp only [T3_extraV]; ring
  have hT3_true_eq : qssaTimescaleT3 1 1 2 0 =
      (2 / (1 / (1 + s_m) ^ 2)) * (q_m * 2 * (1 / (1 + q_m) ^ 2) / m1 1 s_m) := by
    rw [qssaTimescaleT3_def]; dsimp only [s_m, q_m]; ring
  have hT3_extra_pos : 0 < T3_extraV := by
    rw [hT3_extra_eq]
    exact mul_pos hc_pos (div_pos (mul_pos (mul_pos hqm_pos zero_lt_two) (by positivity)) hm1_pos)
  have hT3_lt : T3_extraV < qssaTimescaleT3 1 1 2 0 := by
    rw [hT3_extra_eq, hT3_true_eq]
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hd_lt (mul_pos hqm_pos zero_lt_two)) hm1_pos) hc_pos
  have hinv_lt : (qssaTimescaleT3 1 1 2 0)⁻¹ < T3_extraV⁻¹ :=
    inv_strictAnti₀ hT3_extra_pos hT3_lt
  have hsum_pos : 0 < (qssaTimescaleT1 1 1 2 0)⁻¹ + (qssaTimescaleT2 1 1 2 0)⁻¹ +
      (qssaTimescaleT3 1 1 2 0)⁻¹ := by positivity
  refine ⟨hT3_extra_pos, hT3_eq ▸ hT3_lt, ?_⟩
  rw [hT_harm]
  exact div_lt_div_of_pos_left zero_lt_one hsum_pos (by linarith)

/-- Parameter upper bounds `T₂ ≤ 4 * (K + 1) ^ 2 / K` and `T₃ ≤ 8 * (K + 1) ^ 2 / K`. -/
theorem qssaTimescaleT2_T3_le {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    qssaTimescaleT2 K L V κ ≤ 4 * (K + 1) ^ 2 / K ∧
    qssaTimescaleT3 K L V κ ≤ 8 * (K + 1) ^ 2 / K := by
  let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q₀ := qssaRoot K V κ 1
  let q_m := qssaRoot K V κ s_m
  obtain ⟨hsm_pos, hsm_lt1, hqm_pos, hqm_lt⟩ : 0 < s_m ∧ s_m < 1 ∧ 0 < q_m ∧ q_m < q₀ :=
    dgPeakTime_qssaRoot_lt_initial hK hL hV hκ hadm
  obtain ⟨_, _, _, hT2_eq, hT3_eq, _⟩ := qssaInitialLayerTimescale_eq_harmonic hK hL hV hκ hadm
  have hT2_eq' : qssaTimescaleT2 K L V κ = (2 * (K + 1) ^ 2 / K) * (q_m / q₀) * qssaTheta κ q₀ :=
    hT2_eq
  have hT3_eq' : qssaTimescaleT3 K L V κ =
      (2 * (K + s_m) ^ 2 / K) * (qssaTheta κ q_m / qssaPsi K L V κ) := hT3_eq
  have hq0_pos : 0 < q₀ := qssaRoot_pos hK hV hκ zero_lt_one hadm
  obtain ⟨hθ0_lb, hθ0_ub⟩ := qssaTheta_mem_Icc hκ hq0_pos
  obtain ⟨hθm_lb, hθm_ub⟩ := qssaTheta_mem_Icc hκ hqm_pos
  have hψ_pos : 0 < qssaPsi K L V κ := by linarith [(qssaPsi_mem_Icc hK hL hV hκ).1.1]
  have hprod : (q_m / q₀) * qssaTheta κ q₀ ≤ 2 := by
    nlinarith [(div_le_one hq0_pos).mpr hqm_lt.le,
      show 0 ≤ qssaTheta κ q₀ from le_trans (by positivity) hθ0_lb]
  have hθψ : qssaTheta κ q_m / qssaPsi K L V κ ≤ 4 :=
    (div_le_iff₀ hψ_pos).mpr (by linarith [(qssaPsi_mem_Icc hK hL hV hκ).1.1])
  have hfac : 2 * (K + s_m) ^ 2 / K ≤ 2 * (K + 1) ^ 2 / K :=
    div_le_div_of_nonneg_right (by nlinarith) hK.le
  refine ⟨(by rw [hT2_eq', mul_assoc]
              exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)),
    (by rw [hT3_eq']; exact (mul_le_mul hfac hθψ
          (div_nonneg (le_trans (by positivity) hθm_lb) hψ_pos.le)
          (by positivity)).trans_eq (by ring))⟩

/-- Explicit parameter upper bound on `qssaInitialLayerTimescale K L V κ`. -/
theorem qssaInitialLayerTimescale_le_bound {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    let q_m := qssaRoot K V κ (lipolysisSolS K L V κ 0 (dgPeakTime K L V κ))
    qssaInitialLayerTimescale K L V κ ≤
      2 * (K + 1) ^ 2 / ((L / q_m) * (K + 1) + (3 / 4) * K) := by
  intro q_m; obtain ⟨_, _, hqm_pos, _⟩ := dgPeakTime_qssaRoot_lt_initial hK hL hV hκ hadm
  obtain ⟨_, hT2_pos, hT3_pos, _, _, hharm⟩ :=
    qssaInitialLayerTimescale_eq_harmonic hK hL hV hκ hadm
  obtain ⟨hT2_le, hT3_le⟩ := qssaTimescaleT2_T3_le hK hL hV hκ hadm
  have hK1 : K + 1 ≠ 0 := by linarith
  have hqm_pos' : 0 < q_m := hqm_pos
  have hinv1 : (qssaTimescaleT1 K L V κ)⁻¹ = L / (2 * (K + 1) * q_m) := by
    have hT1_e : qssaTimescaleT1 K L V κ = 2 * (K + 1) * (q_m / L) := qssaTimescaleT1_eq hK
    rw [hT1_e]; field_simp [hK1, hqm_pos'.ne', hL.ne']
  have hinv2 : K / (4 * (K + 1) ^ 2) ≤ (qssaTimescaleT2 K L V κ)⁻¹ := by
    simpa only [inv_div] using inv_anti₀ hT2_pos hT2_le
  have hinv3 : K / (8 * (K + 1) ^ 2) ≤ (qssaTimescaleT3 K L V κ)⁻¹ := by
    simpa only [inv_div] using inv_anti₀ hT3_pos hT3_le
  have hid : L / (2 * (K + 1) * q_m) + K / (4 * (K + 1) ^ 2) + K / (8 * (K + 1) ^ 2) =
      ((L / q_m) * (K + 1) + (3 / 4) * K) / (2 * (K + 1) ^ 2) := by
    field_simp [hK1, hqm_pos'.ne']; ring
  rw [hharm]; simpa only [one_div_div] using one_div_le_one_div_of_le
    (by positivity : 0 < ((L / q_m) * (K + 1) + (3 / 4) * K) / (2 * (K + 1) ^ 2)) (by linarith)

/-! ## 3. Reference Michaelis–Menten Substrate Decay and `90%`-Retention Time -/

/-- Solution predicate on `[0, ∞)` for the reference decay `s_ref' = -(3 / 4) * m1 K s_ref`. -/
def IsRefSubstrateSolution (K : ℝ) (sRef : ℝ → ℝ) : Prop :=
  sRef 0 = 1 ∧
  ∀ t ∈ Ici (0 : ℝ), 0 < sRef t ∧ HasDerivWithinAt sRef (-(3 / 4) * m1 K (sRef t)) (Ici 0) t

/-- Defining equality for `IsRefSubstrateSolution`. -/
theorem isRefSubstrateSolution_def (K : ℝ) (sRef : ℝ → ℝ) :
    IsRefSubstrateSolution K sRef = (sRef 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), 0 < sRef t ∧
      HasDerivWithinAt sRef (-(3 / 4) * m1 K (sRef t)) (Ici 0) t) := rfl

/-- Unfolding equivalence for `IsRefSubstrateSolution`. -/
@[simp, grind =]
theorem isRefSubstrateSolution_iff {K : ℝ} {sRef : ℝ → ℝ} :
    IsRefSubstrateSolution K sRef ↔ sRef 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), 0 < sRef t ∧
      HasDerivWithinAt sRef (-(3 / 4) * m1 K (sRef t)) (Ici 0) t := Iff.rfl

/-- Canonical global solution to the reference Michaelis–Menten substrate decay model. -/
def refSubstrateSol (K t : ℝ) : ℝ := lipolysisSolS K 1 1 0 0 ((3 / 4) * t)

/-- Defining equality for `refSubstrateSol`. -/
theorem refSubstrateSol_def (K t : ℝ) :
    refSubstrateSol K t = lipolysisSolS K 1 1 0 0 ((3 / 4) * t) := rfl

/-- For every `0 < K`, `refSubstrateSol K` satisfies `IsRefSubstrateSolution K`. -/
theorem isRefSubstrateSolution_refSubstrateSol {K : ℝ} (hK : 0 < K) :
    IsRefSubstrateSolution K (refSubstrateSol K) := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ :=
    isLipolysisSolution_lipolysisSol hK zero_lt_one zero_lt_one le_rfl le_rfl
  rw [isRefSubstrateSolution_iff]
  refine ⟨by rw [refSubstrateSol_def, mul_zero, hs0], fun t (ht : 0 ≤ t) ↦ ?_⟩
  have h34t : 0 ≤ (3 / 4) * t := by positivity
  have hlin : HasDerivWithinAt (fun τ : ℝ ↦ (3 / 4) * τ) (3 / 4) (Ici 0) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (3 / 4 : ℝ)).hasDerivWithinAt
  exact ⟨by rw [refSubstrateSol_def]; exact
    hsol.toSQSubsystem.s_pos hK zero_lt_one zero_lt_one le_rfl hs0 hq0.symm.le h34t,
    (((hsol.toSQSubsystem ((3 / 4) * t) h34t).1.comp t hlin
      (fun _ (hτ : 0 ≤ _) ↦ mul_nonneg (by norm_num) hτ)).congr
      (fun τ _ ↦ (refSubstrateSol_def K τ).symm)
      (refSubstrateSol_def K t).symm).congr_deriv (by rw [refSubstrateSol_def]; ring)⟩

private lemma strictMonoOn_k_log_add_id {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (fun x ↦ K * Real.log x + x) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ by nlinarith [Real.log_lt_log hx hxy]

/-- Exact implicit law `K * Real.log (sRef t) + sRef t = 1 - (3 / 4) * t` on `[0, ∞)`. -/
theorem refSubstrate_implicit_law {K : ℝ} {sRef : ℝ → ℝ}
    (hK : 0 < K) (href : IsRefSubstrateSolution K sRef) {t : ℝ} (ht : 0 ≤ t) :
    K * Real.log (sRef t) + sRef t = 1 - (3 / 4) * t := by
  obtain ⟨hs0, hode⟩ := isRefSubstrateSolution_iff.mp href
  have hg_eq := eq_zero_on_Ici_of_hasDerivWithinAt_zero
    (g := fun τ ↦ K * Real.log (sRef τ) + sRef τ + (3 / 4) * τ) (fun τ hτ ↦ by
      obtain ⟨hs_pos, hd⟩ := hode τ hτ
      have hd_lin : HasDerivWithinAt (fun u : ℝ ↦ (3 / 4) * u) (3 / 4) (Ici 0) τ := by
        simpa [mul_one] using ((hasDerivAt_id τ).const_mul (3 / 4 : ℝ)).hasDerivWithinAt
      refine ((((hd.log hs_pos.ne').const_mul K).add hd).add hd_lin).congr_deriv ?_
      rw [m1_def]; field_simp [hs_pos.ne', show K + sRef τ ≠ 0 by linarith]; ring) ht
  rw [hs0, Real.log_one] at hg_eq; linarith

/-- Exact time `2 / 15 + (4 / 3) * K * Real.log (10 / 9)` at which `s_ref` reaches `9 / 10`. -/
def refSubstrateTime90Exact (K : ℝ) : ℝ := 2 / 15 + (4 / 3) * K * Real.log (10 / 9)

/-- Defining equality for `refSubstrateTime90Exact`. -/
theorem refSubstrateTime90Exact_def (K : ℝ) :
    refSubstrateTime90Exact K = 2 / 15 + (4 / 3) * K * Real.log (10 / 9) := rfl

/-- Linearized conservative reference time `(2 / 15) * (1 + K)`. -/
def refSubstrateTime90Approx (K : ℝ) : ℝ := (2 / 15) * (1 + K)

/-- Defining equality for `refSubstrateTime90Approx`. -/
theorem refSubstrateTime90Approx_def (K : ℝ) :
    refSubstrateTime90Approx K = (2 / 15) * (1 + K) := rfl

/-- Sharp rational bounds `1 / 10 < 2 / 19 < Real.log (10 / 9) < 1 / 9`. -/
theorem log_ten_ninths_bounds :
    1 / 10 < Real.log (10 / 9) ∧ 2 / 19 < Real.log (10 / 9) ∧ Real.log (10 / 9) < 1 / 9 := by
  have h2_19 : (2 / 19 : ℝ) < Real.log (10 / 9) := by
    have h := Real.lt_log_one_add_of_pos (x := 1 / 9) (by norm_num)
    rwa [show (2 * (1 / 9 : ℝ)) / (1 / 9 + 2) = 2 / 19 by norm_num,
      show (1 : ℝ) + 1 / 9 = 10 / 9 by norm_num] at h
  exact ⟨by linarith, h2_19,
    by linarith [Real.log_lt_sub_one_of_pos (x := 10 / 9) (by norm_num) (by norm_num)]⟩

/-- Ordering `refSubstrateTime90Approx K < refSubstrateTime90Exact K` and `> 90%` retention. -/
theorem refSubstrateTime90_properties {K : ℝ} (hK : 0 < K) :
    0 < refSubstrateTime90Approx K ∧ refSubstrateTime90Approx K < refSubstrateTime90Exact K ∧
    ∀ sRef : ℝ → ℝ, IsRefSubstrateSolution K sRef →
      sRef (refSubstrateTime90Exact K) = 9 / 10 ∧
      ∀ t, 0 ≤ t → t ≤ refSubstrateTime90Approx K → 9 / 10 < sRef t := by
  have happrox_pos : 0 < refSubstrateTime90Approx K := by
    rw [refSubstrateTime90Approx_def]; positivity
  have hlt_exact : refSubstrateTime90Approx K < refSubstrateTime90Exact K := by
    rw [refSubstrateTime90Approx_def, refSubstrateTime90Exact_def]
    nlinarith [log_ten_ninths_bounds.1]
  refine ⟨happrox_pos, hlt_exact, fun sRef href ↦ ?_⟩
  have hexact_nn := (happrox_pos.trans hlt_exact).le
  have hlog9 : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9) := by
    rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have himp_ex := refSubstrate_implicit_law hK href hexact_nn
  have hrhs_ex : 1 - (3 / 4) * refSubstrateTime90Exact K = K * Real.log (9 / 10) + 9 / 10 := by
    rw [refSubstrateTime90Exact_def, hlog9]; ring
  refine ⟨(strictMonoOn_k_log_add_id hK).injOn
    (((isRefSubstrateSolution_iff.mp href).2 _ hexact_nn).1) (by norm_num : (0 : ℝ) < 9 / 10)
    (himp_ex.trans hrhs_ex), fun t ht0 ht_le ↦ ?_⟩
  have himp_t := refSubstrate_implicit_law hK href ht0
  have ht_lt := ht_le.trans_lt hlt_exact
  by_contra hle; push Not at hle
  linarith [(strictMonoOn_k_log_add_id hK).monotoneOn
    (((isRefSubstrateSolution_iff.mp href).2 t ht0).1) (by norm_num) hle]

private lemma hasDerivAt_k_log_add_solS {K L V κ c : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) {τ : ℝ} (hτ : 0 < τ) :
    let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0
    HasDerivAt (fun u ↦ K * Real.log (s u) + s u + c * u)
      (((K + s τ) / s τ) * (-m1 K (s τ) + V * κ * q τ ^ 2 + c * m1 K (s τ))) τ := by
  intro s q; obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hs_pos : 0 < s τ := hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le hτ.le
  have hd_s := hsol.toSQSubsystem.hasDerivAt_s hτ
  have hd_lin : HasDerivAt (fun u : ℝ ↦ c * u) c τ := by
    simpa [mul_one] using (hasDerivAt_id τ).const_mul c
  refine (((hd_s.log hs_pos.ne').const_mul K).add hd_s |>.add hd_lin).congr_deriv ?_
  dsimp only [s, q] at hs_pos ⊢; rw [m1_def]
  field_simp [hs_pos.ne', show K + lipolysisSolS K L V κ 0 τ ≠ 0 by linarith]

/-- ODE comparison on the lipolysis trajectory giving `9 / 10 ≤ s t` for
`0 ≤ t ≤ 1 / 10 + K * Real.log (10 / 9)`. -/
theorem initial_layer_s_ge_nine_tenths {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s := lipolysisSolS K L V κ 0; let t_m := dgPeakTime K L V κ
    (∀ t ≥ 0, 1 - t ≤ K * Real.log (s t) + s t) ∧
    (∀ t ∈ Icc 0 t_m, K * Real.log (s t) + s t ≤ 1 - t / 2) ∧
    (∀ t ≥ 0, t ≤ 1 / 10 + K * Real.log (10 / 9) → 9 / 10 ≤ s t) := by
  intro s t_m
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hcont_c (c : ℝ) : ContinuousOn (fun τ ↦ K * Real.log (s τ) + s τ + c * τ) (Ici 0) :=
    ((continuousOn_const.mul (hsq.continuousOn_s.log fun τ hτ ↦
      (hsq.s_pos hK hL hV hκ hs0 hq0.symm.le hτ).ne')).add hsq.continuousOn_s).add
      (continuousOn_const.mul continuousOn_id)
  have hmono : MonotoneOn (fun τ ↦ K * Real.log (s τ) + s τ + 1 * τ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hcont_c 1) (fun τ hτ ↦
      (hasDerivAt_k_log_add_solS hK hL hV hκ
        (by rwa [interior_Ici] at hτ)).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    rw [interior_Ici] at hτ
    have hs_pos : 0 < s τ := hsq.s_pos hK hL hV hκ hs0 hq0.symm.le hτ.le
    rw [(hasDerivAt_k_log_add_solS (c := 1) hK hL hV hκ hτ).deriv]
    exact mul_nonneg (by positivity)
      (by linarith [mul_nonneg (mul_nonneg hV.le hκ) (sq_nonneg (lipolysisSolQ K L V κ 0 τ))])
  have hlb_all : ∀ t ≥ 0, 1 - t ≤ K * Real.log (s t) + s t := fun t ht ↦ by
    have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    dsimp only [s] at h0 ⊢; rw [hs0, Real.log_one] at h0; linarith
  have hanti : AntitoneOn (fun τ ↦ K * Real.log (s τ) + s τ + (1 / 2) * τ) (Icc 0 t_m) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t_m)
      ((hcont_c (1 / 2)).mono Icc_subset_Ici_self) (fun τ hτ ↦
        (hasDerivAt_k_log_add_solS hK hL hV hκ
          (by rw [interior_Icc] at hτ; exact hτ.1)).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    have hs_pos : 0 < s τ := hsq.s_pos hK hL hV hκ hs0 hq0.symm.le hτ.1.le
    have hbds := (initial_layer_s_deriv_bounds hK hL hV hκ).1 τ ⟨hτ.1.le, hτ.2.le⟩
    rw [(hasDerivAt_k_log_add_solS (c := 1 / 2) hK hL hV hκ hτ.1).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hbds.1, hbds.2.1])
  refine ⟨hlb_all, fun t ht ↦ by
    have h0 := hanti ⟨le_rfl, (dgPeakTime_pos hK hL hV hκ).le⟩ ht ht.1
    dsimp only [s] at h0 ⊢; rw [hs0, Real.log_one] at h0; linarith, fun t ht0 ht_le ↦ ?_⟩
  have hlb := hlb_all t ht0
  have hlog9 : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9) := by
    rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv]
  by_contra hlt; push Not at hlt
  have hlt_val := strictMonoOn_k_log_add_id hK
    (hsq.s_pos hK hL hV hκ hs0 hq0.symm.le ht0) (by norm_num : (0 : ℝ) < 9 / 10) hlt
  dsimp only at hlt_val; rw [hlog9] at hlt_val; linarith

/-! ## 4. QSSA Suitability Theorem, Indispensability of `T₁`, and Numerical Examples -/

/-- Equivalence between the timescale bound and `15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m`. -/
theorem timescale_bound_le_approx_iff {K L q_m : ℝ} (hK : 0 < K) (hL : 0 < L) (hqm : 0 < q_m) :
    2 * (K + 1) ^ 2 / ((L / q_m) * (K + 1) + (3 / 4) * K) ≤ refSubstrateTime90Approx K ↔
      15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m := by
  rw [refSubstrateTime90Approx_def,
    div_le_iff₀ (by positivity : 0 < (L / q_m) * (K + 1) + (3 / 4) * K)]
  have hK1 : 0 < K + 1 := by linarith
  constructor <;> intro h
  · linarith [(le_div_iff₀ hK1).mpr (show (15 - L / q_m) * (K + 1) ≤ (3 / 4) * K by nlinarith),
      mul_div_assoc (3 / 4 : ℝ) K (K + 1)]
  · nlinarith [(le_div_iff₀ hK1).mp (show 15 - L / q_m ≤ (3 / 4) * K / (K + 1) by
      linarith [mul_div_assoc (3 / 4 : ℝ) K (K + 1)])]

/-- Equivalence of the two explicit `(κ, V, L)` QSSA suitability conditions and
`1 ≤ V * dgLoss κ (L / 15)`. -/
theorem kappaV_suitability_iff {L V κ : ℝ} (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    ((15 / (2 * L)) * (15 / (L * V) - 1 / (1 + L / 15)) ≤ κ ↔
      1 / (2 * κ * L ^ 2 / 15 ^ 2 + 1 / (1 + 15 / L)) ≤ V) ∧
    (1 / (2 * κ * L ^ 2 / 15 ^ 2 + 1 / (1 + 15 / L)) ≤ V ↔ 1 ≤ V * dgLoss κ (L / 15)) := by
  have h1L15 : 1 + L / 15 ≠ 0 := by positivity
  have hdg_eq : 2 * κ * L ^ 2 / 15 ^ 2 + 1 / (1 + 15 / L) = dgLoss κ (L / 15) := by
    rw [dgLoss_def, m2_def]; field_simp [hL.ne', show 1 + 15 / L ≠ 0 by positivity, h1L15]; ring
  have hiff2 : 1 / (2 * κ * L ^ 2 / 15 ^ 2 + 1 / (1 + 15 / L)) ≤ V ↔
      1 ≤ V * dgLoss κ (L / 15) := by
    rw [hdg_eq, div_le_iff₀ (dgLoss_pos hκ (by positivity)), mul_comm]
  have hlhs_eq : (15 / (2 * L)) * (15 / (L * V) - 1 / (1 + L / 15)) =
      (1 - V * m2 (L / 15)) / (2 * V * (L / 15) ^ 2) := by
    rw [m2_def]; field_simp [hL.ne', hV.ne', h1L15]
  have hiff1 : (15 / (2 * L)) * (15 / (L * V) - 1 / (1 + L / 15)) ≤ κ ↔
      1 ≤ V * dgLoss κ (L / 15) := by
    rw [hlhs_eq, div_le_iff₀ (by positivity : 0 < 2 * V * (L / 15) ^ 2), dgLoss_def]
    constructor <;> intro h <;> nlinarith
  exact ⟨hiff1.trans hiff2.symm, hiff2⟩

/-- QSSA suitability criteria for the initial-layer timescale, `K`-independent rule of thumb
`q_m ≤ L / 15`, and explicit `(κ, V, L)` sufficiency conditions. -/
theorem prop_qssa_suitability {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    let s_m := lipolysisSolS K L V κ 0 (dgPeakTime K L V κ); let q₀ := qssaRoot K V κ 1
    let q_m := qssaRoot K V κ s_m; let T := qssaInitialLayerTimescale K L V κ
    ((0 < κ ∨ m1 K 1 < V) → 15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m →
      T ≤ refSubstrateTime90Approx K ∧ refSubstrateTime90Approx K < refSubstrateTime90Exact K ∧
      ∀ sRef : ℝ → ℝ, IsRefSubstrateSolution K sRef → 9 / 10 < sRef T) ∧
    (q_m ≤ L / 15 → 15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m) ∧
    (((15 / (2 * L)) * (15 / (L * V) - 1 / (1 + L / 15)) ≤ κ ∨
        1 / (2 * κ * L ^ 2 / 15 ^ 2 + 1 / (1 + 15 / L)) ≤ V) →
      (0 < κ ∨ m1 K 1 < V) ∧ (∀ s ≥ 0, qssaRoot K V κ s < L / 15) ∧
      q_m ≤ q₀ ∧ q₀ ≤ L / 15 ∧ q_m ≤ L / 15 ∧ 15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m ∧
      T ≤ refSubstrateTime90Approx K ∧
      refSubstrateTime90Approx K < refSubstrateTime90Exact K) := by
  intro s_m q₀ q_m T
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hqm_pos := qssaRoot_pos hK hV hκ
    (hsol.toSQSubsystem.s_pos hK hL hV hκ hs0 hq0.symm.le (dgPeakTime_pos hK hL hV hκ).le)
    (dgPeakTime_admissible hK hL hV hκ)
  obtain ⟨_, hlt_exact, href_spec⟩ := refSubstrateTime90_properties hK
  have hpart1 : (0 < κ ∨ m1 K 1 < V) → 15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m →
      T ≤ refSubstrateTime90Approx K ∧ refSubstrateTime90Approx K < refSubstrateTime90Exact K ∧
      ∀ sRef : ℝ → ℝ, IsRefSubstrateSolution K sRef → 9 / 10 < sRef T := fun hadm hshort ↦ by
    have hT_le := (qssaInitialLayerTimescale_le_bound hK hL hV hκ hadm).trans
      ((timescale_bound_le_approx_iff hK hL hqm_pos).mpr hshort)
    exact ⟨hT_le, hlt_exact, fun sRef href ↦
      (href_spec sRef href).2 T (qssaInitialLayerTimescale_pos hK hL hV hκ).le hT_le⟩
  have hpart2 : q_m ≤ L / 15 → 15 - (3 / 4) * (K / (K + 1)) ≤ L / q_m := fun hsimple ↦ by
    have h15 : 15 ≤ L / q_m := (le_div_iff₀ hqm_pos).mpr
      (by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 15)).mp hsimple])
    linarith [show 0 < (3 / 4) * (K / (K + 1)) by positivity]
  refine ⟨hpart1, hpart2, fun hκV ↦ ?_⟩
  obtain ⟨hiff12, hiff2⟩ := kappaV_suitability_iff hL hV hκ
  have hVdg : 1 ≤ V * dgLoss κ (L / 15) := hκV.elim (fun h ↦ hiff2.mp (hiff12.mp h)) hiff2.mp
  have hL15_nn : (0 : ℝ) ≤ L / 15 := by positivity
  have hadm_all : ∀ s ≥ 0, 0 < κ ∨ m1 K s < V := fun s hs ↦ by
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · have hdg_lt1 : dgLoss 0 (L / 15) < 1 := by rw [dgLoss_def]; simpa using m2_lt_one hL15_nn
      exact Or.inr ((m1_lt_one hK hs).trans (by nlinarith))
    · exact Or.inl hκ_pos
  have hadm1 := hadm_all 1 zero_le_one
  have hroot_lt : ∀ s ≥ 0, qssaRoot K V κ s < L / 15 := fun s hs ↦ by
    have hdg_lt : dgLoss κ (qssaRoot K V κ s) < dgLoss κ (L / 15) := by
      nlinarith [qssaRoot_spec hK hV hκ hs (hadm_all s hs), m1_lt_one hK hs]
    by_contra hge; push Not at hge
    linarith [(strictMonoOn_dgLoss hκ).monotoneOn hL15_nn (qssaRoot_nonneg K V κ s) hge]
  obtain ⟨_, _, _, hqm_lt_q0⟩ := dgPeakTime_qssaRoot_lt_initial hK hL hV hκ hadm1
  have hq0_le : q₀ ≤ L / 15 := (hroot_lt 1 zero_le_one).le
  have hqm_le : q_m ≤ L / 15 := hqm_lt_q0.le.trans hq0_le
  exact ⟨hadm1, hroot_lt, hqm_lt_q0.le, hq0_le, hqm_le, hpart2 hqm_le,
    (hpart1 hadm1 (hpart2 hqm_le)).1, hlt_exact⟩

/-- Indispensability of the fast relaxation component `T₁` for the initial-layer bound. -/
theorem not_timescale_bound_without_T1 {K : ℝ} (hK : 0 < K) :
    (2 * (K + 1) ^ 2 / ((3 / 4) * K) ≤ (2 / 15) * (1 + K) ↔ 1 + (19 / 20) * K ≤ 0) ∧
    ¬ (2 * (K + 1) ^ 2 / ((3 / 4) * K) ≤ (2 / 15) * (1 + K)) := by
  have hiff : 2 * (K + 1) ^ 2 / ((3 / 4) * K) ≤ (2 / 15) * (1 + K) ↔ 1 + (19 / 20) * K ≤ 0 := by
    rw [div_le_iff₀ (by positivity : 0 < (3 / 4) * K)]; constructor <;> intro h <;> nlinarith
  exact ⟨hiff, fun h ↦ by linarith [hiff.mp h]⟩

private lemma qssaRoot_mem_Ioo_of_dgLoss {K V κ s : ℝ} (a b : ℝ)
    (hK : 0 < K) (hV : 0 < V) (hκ : 0 < κ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlb : V * dgLoss κ a < m1 K s) (hub : m1 K s < V * dgLoss κ b) :
    a < qssaRoot K V κ s ∧ qssaRoot K V κ s < b := by
  have hspec := qssaRoot_spec hK hV hκ.le hs (Or.inl hκ)
  have hmono := (strictMonoOn_dgLoss hκ.le).monotoneOn
  exact ⟨by by_contra h; push Not at h; nlinarith [hmono (qssaRoot_nonneg K V κ s) ha h],
    by by_contra h; push Not at h; nlinarith [hmono hb (qssaRoot_nonneg K V κ s) h]⟩

/-- Concrete numerical verification on the benchmark parameters `K = 1`, `L = 1`, `κ = 16`
for `V = 10` (suitable) and `V = 2` (violating the `90%`-threshold). -/
theorem numerical_qssa_suitability_examples :
    (15 / (2 * (1 : ℝ))) * (15 / ((1 : ℝ) * 10) - 1 / (1 + (1 : ℝ) / 15)) ≤ (16 : ℝ) ∧
    27 / 1000 < qssaRoot 1 10 16 1 ∧ qssaRoot 1 10 16 1 < 29 / 1000 ∧
    qssaInitialLayerTimescale 1 1 10 16 ≤ 4 / 15 ∧ 4 / 15 < refSubstrateTime90Exact 1 ∧
    1 / 15 < (8 / 117 : ℝ) ∧ (8 / 117 : ℝ) < 3 / 40 ∧
    3 / 40 < qssaRoot 1 2 16 1 ∧ qssaRoot 1 2 16 1 < 19 / 250 := by
  have hsuit10 : (15 / (2 * (1 : ℝ))) * (15 / ((1 : ℝ) * 10) - 1 / (1 + (1 : ℝ) / 15)) ≤ 16 := by
    norm_num
  have hprop10 := (prop_qssa_suitability (K := 1) (L := 1) (V := 10) (κ := 16)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)).2.2 (Or.inl hsuit10)
  have hb10 := qssaRoot_mem_Ioo_of_dgLoss (K := 1) (V := 10) (κ := 16) (s := 1)
    (27 / 1000) (29 / 1000) zero_lt_one (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (by norm_num)
    (by rw [dgLoss_def, m2_def, m1_def]; norm_num) (by rw [dgLoss_def, m2_def, m1_def]; norm_num)
  have hb2 := qssaRoot_mem_Ioo_of_dgLoss (K := 1) (V := 2) (κ := 16) (s := 1)
    (3 / 40) (19 / 250) zero_lt_one (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (by norm_num)
    (by rw [dgLoss_def, m2_def, m1_def]; norm_num) (by rw [dgLoss_def, m2_def, m1_def]; norm_num)
  have happrox1 : refSubstrateTime90Approx 1 = 4 / 15 := by
    rw [refSubstrateTime90Approx_def]; norm_num
  exact ⟨hsuit10, hb10.1, hb10.2, happrox1 ▸ hprop10.2.2.2.2.2.2.1,
    happrox1 ▸ hprop10.2.2.2.2.2.2.2, by norm_num, by norm_num, hb2.1, hb2.2⟩

end Papers.arxiv_2209_06667
end

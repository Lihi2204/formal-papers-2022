module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi
   Yang, Naofal Al-Dhahir, "Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge
   Computing Systems", arXiv:2206.04205 (v1), https://arxiv.org/abs/2206.04205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04205.OffloadingSubproblem
public import Papers.arxiv_2206_04205.SystemModel

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Single Wireless Device Latency Optimization (`arXiv:2206.04205v1`, Section IV)

This module formalizes Section IV of *Min-Max Latency Optimization for IRS-aided Cell-Free
Mobile Edge Computing Systems* (`arXiv:2206.04205v1`) at full generality over arbitrary numbers
`B : ℕ` of base stations, `M : ℕ` BS antennas, `I : ℕ` IRSs, and `N : ℕ` reflecting elements
per IRS:
1. Specialization of the multi-WD system (`K = 1`) to a single WD served by `B` BSs
   (`Fin B × Fin M`), Rayleigh-quotient SNR (`singleWdSinr`), achievable rate, and
   partial-offloading latency (`P4`).
2. Closed-form single-WD optimal offloading volume `ℓ̂*` (`Eq41`) and integer optimality over
   `{⌊ℓ̂*⌋, ⌈ℓ̂*⌉}`.
3. Exact equivalence (`P4.1 ↔ P4.2` / `OptN`) between minimizing edge offloading latency and
   maximizing Rayleigh-quotient SNR over `1 ≤ ℓ ≤ L`.
4. Maximum Ratio Combining (MRC) receiver optimality via Cauchy–Schwarz (`singleWdMrcUnitVec`
   satisfying `‖w*‖^2 ≤ 1`, and characterization of the unnormalized paper formula `√P_t h / σ`).
5. Squared triangle-inequality upper bound (`Eq37`, repaired from the missing cross-term form),
   `[0, 2π)` phase wrapping, closed-form coherent IRS phase alignment (`main.tex` line 596),
   global SNR optimality over all phase vectors, and alternating BCD monotonicity.

## Main declarations
- `singleWdSinr`, `singleWdRate`, `singleWdLatency`: single-WD SNR, rate, and latency for `B` BSs.
- `singleWdSinr_eq_sinr_of_norm_eq_one`, `singleWdLatency_eq_overallLatency`: exact reduction from
  the `K = 1` multi-WD formulation.
- `singleWdOptimalContinuousOffloading`, `singleWd_integer_offloading_optimal`: `Eq41` and
  integer offloading optimality.
- `p4_1_iff_snr_max`: equivalence between `P4.1` and `P4.2` (`OptN`) for `1 ≤ ℓ`.
- `singleWd_mrc_snr_le`, `singleWd_mrc_unit_norm_optimal`, `singleWd_mrc_paper_formula_optimal`:
  MRC upper bound and attainability.
- `singleWd_eq37_loose_bound`, `singleWdOptimalPhase`, `singleWdOptimalPhase_coherent_norm`,
  `singleWd_phase_alignment_optimal`, `singleWd_bcd_snr_monotone`: coherent phase alignment and
  BCD SNR monotonicity.

## Source correspondence
- `main.tex` Section IV (`OptM`, `Eq41`, `OptN`, `Eq37`, lines 551–598).

## Formalization Notes
- `main.tex` line 591 (`Eq37`) omits the cross-term `2 |w^H h_d| |w^H G Θ h_r|` in the squared
  sum upper bound; `singleWd_eq37_loose_bound` proves the valid squared triangle inequality.
- `main.tex` line 587 writes `w = √p_t (h_d + G Θ h_r) / σ`, which is scale-invariant for the
  unconstrained Rayleigh quotient in `OptN` (`P4.2`) but violates `OptN`'s constraint `‖w‖^2 ≤ 1`
  whenever `p_t ‖h_d + G Θ h_r‖^2 > σ^2`.
-/

public section

namespace Papers.arxiv_2206_04205

open scoped InnerProductSpace Matrix ComplexConjugate

section SingleWdModel

/-- Single-WD received Rayleigh-quotient SNR `P_t |w^H (h_d + G Θ h_r)|^2 / (σ^2 ‖w‖^2)`
across `B` distributed BSs (`OptN`, `main.tex` line 580). -/
noncomputable def singleWdSinr {B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) : ℝ :=
  (P_t * ‖⟪w, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ‖ ^ 2) /
    (σ_sq * ‖w‖ ^ 2)

theorem singleWdSinr_def {B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    singleWdSinr P_t σ_sq h_d G_bs h_r θ w =
      (P_t * ‖⟪w, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ‖ ^ 2) /
        (σ_sq * ‖w‖ ^ 2) := by
  unfold singleWdSinr
  rfl

theorem singleWdSinr_nonneg {B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    0 ≤ singleWdSinr P_t σ_sq h_d G_bs h_r θ w := by
  rw [singleWdSinr_def]
  exact div_nonneg (mul_nonneg hP (sq_nonneg _)) (mul_nonneg hσ.le (sq_nonneg _))

/-- Specialization of multi-WD `sinr` to `K = 1` (with `B` BSs) when `‖w‖ = 1`. -/
theorem singleWdSinr_eq_sinr_of_norm_eq_one {B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (hw : ‖w‖ = 1) :
    singleWdSinr P_t σ_sq h_d G_bs h_r θ w =
      sinr P_t σ_sq h_d G_bs h_r θ (fun _ => w) 0 := by
  rw [singleWdSinr_def, sinr_def, receivedSignalPower_def, interferenceNoisePower_def]
  have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by
    ext j
    simp [Subsingleton.elim j 0]
  rw [herase, Finset.sum_empty, zero_add, hw]
  simp

/-- Single-WD achievable offloading rate `R(w, θ) = B_bw * log_2(1 + γ(w, θ))`. -/
noncomputable def singleWdRate {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) : ℝ :=
  B_bw * Real.logb 2 (1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ w)

theorem singleWdRate_def {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w =
      B_bw * Real.logb 2 (1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ w) := by
  unfold singleWdRate
  rfl

theorem singleWdRate_nonneg {B I M N : ℕ} {B_bw P_t σ_sq : ℝ}
    (hB : 0 ≤ B_bw) (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    0 ≤ singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w := by
  rw [singleWdRate_def]
  refine mul_nonneg hB (Real.logb_nonneg (by norm_num) ?_)
  linarith [singleWdSinr_nonneg hP hσ h_d G_bs h_r θ w]

theorem singleWdRate_eq_achievableRate_of_norm_eq_one {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (hw : ‖w‖ = 1) :
    singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w =
      achievableRate B_bw P_t σ_sq h_d G_bs h_r θ (fun _ => w) 0 := by
  rw [singleWdRate_def, achievableRate_def,
    singleWdSinr_eq_sinr_of_norm_eq_one P_t σ_sq h_d G_bs h_r θ w hw]

/-- Single-WD overall partial-offloading latency `D(w, θ, ℓ)` (`main.tex` line 554). -/
noncomputable def singleWdLatency {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (L : ℕ) (c f_l f_total_e : ℝ)
    (ℓ : ℝ) (w : EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ) : ℝ :=
  overallLatency (singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w) L c f_l f_total_e ℓ

theorem singleWdLatency_def {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (L : ℕ) (c f_l f_total_e : ℝ)
    (ℓ : ℝ) (w : EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ) :
    singleWdLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ w θ =
      overallLatency (singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w) L c f_l f_total_e ℓ := by
  unfold singleWdLatency
  rfl

/-- Specialization of multi-WD `overallLatency` (`K = 1` with `f_e 0 = f_total_e` and `‖w‖ = 1`)
to `singleWdLatency` (`main.tex` line 554). -/
theorem singleWdLatency_eq_overallLatency {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (L : ℕ) (c f_l f_total_e : ℝ)
    (ℓ : ℝ) (w : EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ) (hw : ‖w‖ = 1) :
    singleWdLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ w θ =
      overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ (fun _ => w) 0)
        L c f_l f_total_e ℓ := by
  rw [singleWdLatency_def, singleWdRate_eq_achievableRate_of_norm_eq_one B_bw P_t σ_sq
    h_d G_bs h_r θ w hw]

/-- Closed-form single-WD continuous optimal offloading volume `ℓ̂*` (`Eq41`, `main.tex`
line 567). -/
noncomputable def singleWdOptimalContinuousOffloading {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (L : ℕ) (c f_l f_total_e : ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ) : ℝ :=
  optimalContinuousOffloading L c (singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w) f_l f_total_e

theorem singleWdOptimalContinuousOffloading_def {B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (L : ℕ) (c f_l f_total_e : ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ) :
    singleWdOptimalContinuousOffloading B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e w θ =
      optimalContinuousOffloading L c
        (singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w) f_l f_total_e := by
  unfold singleWdOptimalContinuousOffloading
  rfl

/-- Single-WD integer offloading optimality (`main.tex` line 565): for fixed `(w, θ)` with
positive rate and `0 < f_total_e`, `⌊ℓ̂*⌋` and `⌈ℓ̂*⌉` belong to `{0, 1, ..., L}` and attain
the minimum integer offloading latency. -/
theorem singleWd_integer_offloading_optimal {B I M N : ℕ} {B_bw P_t σ_sq : ℝ}
    {h_d : Fin 1 → Fin B → Fin M → ℂ}
    {G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ}
    {h_r : Fin 1 → Fin I → Fin N → ℂ}
    {L : ℕ} {c f_l f_total_e : ℝ}
    {w : EuclideanSpace ℂ (Fin B × Fin M)} {θ : Fin I → Fin N → ℝ}
    (hc : 0 < c) (hR : 0 < singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ w)
    (hfl : 0 < f_l) (hfe : 0 < f_total_e) :
    let ℓ_star := singleWdOptimalContinuousOffloading B_bw P_t σ_sq h_d G_bs h_r
      L c f_l f_total_e w θ
    let ℓ_floor := Nat.floor ℓ_star
    let ℓ_ceil := Nat.ceil ℓ_star
    ℓ_floor ≤ L ∧ ℓ_ceil ≤ L ∧
      ∀ ℓ : ℕ, ℓ ≤ L →
        min (singleWdLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ_floor w θ)
            (singleWdLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ_ceil w θ) ≤
          singleWdLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ w θ := by
  dsimp only
  simp only [singleWdOptimalContinuousOffloading_def, singleWdLatency_def]
  exact proposition1_integer_offloading_optimal hc hR hfl hfe

/-- Equivalence between `P4.1` edge-latency minimization and `P4.2` (`OptN`) SNR maximization
for fixed positive integer offloading volume `1 ≤ ℓ` (`main.tex` lines 572–584). -/
theorem p4_1_iff_snr_max {B I M N : ℕ} {B_bw P_t σ_sq c f_total_e : ℝ}
    {h_d : Fin 1 → Fin B → Fin M → ℂ}
    {G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ}
    {h_r : Fin 1 → Fin I → Fin N → ℂ}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hB : 0 < B_bw) (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    {w₁ w₂ : EuclideanSpace ℂ (Fin B × Fin M)} {θ₁ θ₂ : Fin I → Fin N → ℝ}
    (hγ₁ : 0 < singleWdSinr P_t σ_sq h_d G_bs h_r θ₁ w₁)
    (hγ₂ : 0 < singleWdSinr P_t σ_sq h_d G_bs h_r θ₂ w₂) :
    edgeLatency (singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₂ w₂) c f_total_e ℓ ≤
        edgeLatency (singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₁ w₁) c f_total_e ℓ ↔
      singleWdSinr P_t σ_sq h_d G_bs h_r θ₁ w₁ ≤
        singleWdSinr P_t σ_sq h_d G_bs h_r θ₂ w₂ := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hℓ)
  have hR₁ : 0 < singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₁ w₁ := by
    rw [singleWdRate_def]
    exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith))
  have hR₂ : 0 < singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₂ w₂ := by
    rw [singleWdRate_def]
    exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith))
  rw [edgeLatency_def, edgeLatency_def, add_le_add_iff_right]
  constructor
  · intro hdiv
    have hR_le : singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₁ w₁ ≤
        singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₂ w₂ := by
      have h1 : (ℓ : ℝ) * singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₁ w₁ ≤
          (ℓ : ℝ) * singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₂ w₂ := by
        have hmul := (div_le_div_iff₀ hR₂ hR₁).mp hdiv
        linarith
      exact le_of_mul_le_mul_left h1 hℓ_pos
    rw [singleWdRate_def, singleWdRate_def] at hR_le
    have hlog : Real.logb 2 (1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ₁ w₁) ≤
        Real.logb 2 (1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ₂ w₂) :=
      le_of_mul_le_mul_left hR_le hB
    by_contra! hgt
    have h1 : 0 < 1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ₂ w₂ := by linarith
    have h2 : 1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ₂ w₂ <
        1 + singleWdSinr P_t σ_sq h_d G_bs h_r θ₁ w₁ := by linarith
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h1 h2
    linarith
  · intro hγ
    have hR_le : singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₁ w₁ ≤
        singleWdRate B_bw P_t σ_sq h_d G_bs h_r θ₂ w₂ := by
      rw [singleWdRate_def, singleWdRate_def]
      exact shannonRate_mono hB (singleWdSinr_nonneg hP hσ h_d G_bs h_r θ₁ w₁) hγ
    exact div_le_div_of_nonneg_left hℓ_pos.le hR₁ hR_le

end SingleWdModel

section MrcOptimality

/-- Cauchy–Schwarz upper bound on single-WD SNR (`main.tex` line 587) across `B` BSs. -/
theorem singleWd_mrc_snr_le {B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    {w : EuclideanSpace ℂ (Fin B × Fin M)} (hw : w ≠ 0) :
    singleWdSinr P_t σ_sq h_d G_bs h_r θ w ≤
      P_t * ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)‖ ^ 2 / σ_sq := by
  rw [singleWdSinr_def]
  set h := WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
  have hcs : ‖⟪w, h⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖h‖ ^ 2 := by
    calc
      ‖⟪w, h⟫_ℂ‖ ^ 2 ≤ (‖w‖ * ‖h‖) ^ 2 := by
        gcongr
        exact norm_inner_le_norm w h
      _ = ‖w‖ ^ 2 * ‖h‖ ^ 2 := by ring
  have hnum : P_t * ‖⟪w, h⟫_ℂ‖ ^ 2 ≤ (P_t * ‖h‖ ^ 2) * ‖w‖ ^ 2 := by
    calc
      P_t * ‖⟪w, h⟫_ℂ‖ ^ 2 ≤ P_t * (‖w‖ ^ 2 * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hP
      _ = (P_t * ‖h‖ ^ 2) * ‖w‖ ^ 2 := by ring
  calc
    (P_t * ‖⟪w, h⟫_ℂ‖ ^ 2) / (σ_sq * ‖w‖ ^ 2)
      ≤ ((P_t * ‖h‖ ^ 2) * ‖w‖ ^ 2) / (σ_sq * ‖w‖ ^ 2) :=
        div_le_div_of_nonneg_right hnum (mul_pos hσ hw_sq_pos).le
    _ = P_t * ‖h‖ ^ 2 / σ_sq :=
        mul_div_mul_right _ _ hw_sq_pos.ne'

/-- Unit-norm MRC beamforming vector `w* = ‖h‖⁻¹ • h` across `B` BSs. -/
noncomputable def singleWdMrcUnitVec {B I M N : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) : EuclideanSpace ℂ (Fin B × Fin M) :=
  let h := WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)
  (‖h‖⁻¹ : ℂ) • h

/-- Unit-norm MRC vector satisfies `‖w*‖^2 = 1 ≤ 1` and attains the Cauchy–Schwarz SNR bound
when `h ≠ 0`. -/
theorem singleWd_mrc_unit_norm_optimal {B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (hh : WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0) ≠ 0) :
    let w_star := singleWdMrcUnitVec h_d G_bs h_r θ
    ‖w_star‖ ^ 2 ≤ 1 ∧
      singleWdSinr P_t σ_sq h_d G_bs h_r θ w_star =
        P_t * ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)‖ ^ 2 / σ_sq := by
  dsimp only [singleWdMrcUnitVec]
  set h := WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)
  have hh_norm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hw_norm : ‖((‖h‖⁻¹ : ℂ) • h)‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)]
    exact inv_mul_cancel₀ hh_norm
  refine ⟨by rw [hw_norm]; norm_num, ?_⟩
  rw [singleWdSinr_def, hw_norm]
  have h_inner : ⟪((‖h‖⁻¹ : ℂ) • h), h⟫_ℂ = (‖h‖ : ℂ) := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, starRingEnd_apply, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    have hh_c : (‖h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_norm
    field_simp [hh_c]
    rfl
  rw [h_inner, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)]
  simp

/-- Unnormalized MRC receiver vector `w = (√P_t / σ) • (h_d + G Θ h_r)` (`main.tex` line 587). -/
noncomputable def singleWdMrcPaperVec {B I M N : ℕ} (P_t σ : ℝ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) : EuclideanSpace ℂ (Fin B × Fin M) :=
  let h := WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)
  ((Real.sqrt P_t / σ : ℝ) : ℂ) • h

/-- The paper's MRC formula (`main.tex` line 587) achieves the global maximum Rayleigh-quotient
SNR in `OptN` (`σ_sq = σ^2`), and satisfies `‖w_mrc‖^2 ≤ 1` if and only if
`P_t * ‖h‖^2 / σ^2 ≤ 1`. -/
theorem singleWd_mrc_paper_formula_optimal {B I M N : ℕ} {P_t σ : ℝ}
    (hP : 0 < P_t) (hσ : 0 < σ)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (hh : WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0) ≠ 0) :
    let w_mrc := singleWdMrcPaperVec P_t σ h_d G_bs h_r θ
    w_mrc ≠ 0 ∧
      singleWdSinr P_t (σ ^ 2) h_d G_bs h_r θ w_mrc =
        P_t * ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)‖ ^ 2 / σ ^ 2 ∧
      (‖w_mrc‖ ^ 2 ≤ 1 ↔
        P_t * ‖WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)‖ ^ 2 / σ ^ 2 ≤ 1) := by
  dsimp only [singleWdMrcPaperVec]
  set h := WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)
  set α : ℝ := Real.sqrt P_t / σ
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hP) hσ
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hh_norm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hw_ne : ((α : ℂ) • h) ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr hα_ne) hh
  have hw_norm : ‖((α : ℂ) • h)‖ = α * ‖h‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
  have h_inner : ⟪((α : ℂ) • h), h⟫_ℂ = ((α * ‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, starRingEnd_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1
  refine ⟨hw_ne, ?_, ?_⟩
  · rw [singleWdSinr_def, hw_norm, h_inner, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hα_pos.le (sq_nonneg _))]
    field_simp [hα_ne, hh_norm, hσ.ne']
  · rw [hw_norm]
    have hsq : (α * ‖h‖) ^ 2 = P_t * ‖h‖ ^ 2 / σ ^ 2 := by
      dsimp only [α]
      rw [mul_pow, div_pow, Real.sq_sqrt hP.le]
      ring
    rw [hsq]

end MrcOptimality

section PhaseAlignment

/-- Direct-link inner product `w^H h_d` for the single-WD model across `B` BSs (`main.tex` line
591). -/
noncomputable def singleWdDirectTerm {B M : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ) (w : EuclideanSpace ℂ (Fin B × Fin M)) : ℂ :=
  ⟪w, WithLp.toLp 2 (stackedDirectChannel h_d 0)⟫_ℂ

theorem singleWdDirectTerm_def {B M : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ) (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    singleWdDirectTerm h_d w = ⟪w, WithLp.toLp 2 (stackedDirectChannel h_d 0)⟫_ℂ := by
  unfold singleWdDirectTerm
  rfl

/-- Per-element cascaded reflection coefficient `(w^H G_i)_n h_{r,i,n}` across `B` BSs
(`main.tex` line 596). -/
noncomputable def singleWdReflectCoeff {B I M N : ℕ}
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (i : Fin I) (n : Fin N) : ℂ :=
  (∑ bm : Fin B × Fin M, star (w.ofLp bm) * G_bs bm.1 i bm.2 n) * h_r 0 i n

theorem singleWdReflectCoeff_def {B I M N : ℕ}
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (i : Fin I) (n : Fin N) :
    singleWdReflectCoeff G_bs h_r w i n =
      (∑ bm : Fin B × Fin M, star (w.ofLp bm) * G_bs bm.1 i bm.2 n) * h_r 0 i n := by
  unfold singleWdReflectCoeff
  rfl

/-- Total reflected-link inner product `w^H G Θ h_r` across `B` BSs (`main.tex` line 591). -/
noncomputable def singleWdReflectedTerm {B I M N : ℕ}
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) : ℂ :=
  ∑ i : Fin I, ∑ n : Fin N,
    singleWdReflectCoeff G_bs h_r w i n * Complex.exp (Complex.I * (θ i n : ℂ))

theorem singleWdReflectedTerm_def {B I M N : ℕ}
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    singleWdReflectedTerm G_bs h_r θ w =
      ∑ i : Fin I, ∑ n : Fin N,
        singleWdReflectCoeff G_bs h_r w i n * Complex.exp (Complex.I * (θ i n : ℂ)) := by
  unfold singleWdReflectedTerm
  rfl

private lemma mulVec_irsDiag_apply {I M N : ℕ}
    (G : Matrix (Fin M) (Fin N) ℂ) (θ : Fin I → Fin N → ℝ) (i : Fin I)
    (v : Fin N → ℂ) (m : Fin M) :
    (G * irsDiagMatrix θ i).mulVec v m =
      ∑ n : Fin N, G m n * Complex.exp (Complex.I * (θ i n : ℂ)) * v n := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, irsDiagMatrix_def,
    Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n]
  · simp [mul_assoc]
  · intro n' _ hn'
    simp [hn']
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- Exact decomposition of the effective-channel inner product into direct and reflected sums:
`w^H (h_d + G Θ h_r) = w^H h_d + ∑_{i,n} (w^H G_i)_n h_{r,i,n} e^{j θ_{i,n}}`. -/
theorem inner_effectiveChannel_eq_direct_add_reflected {B I M N : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    ⟪w, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ 0)⟫_ℂ =
      singleWdDirectTerm h_d w + singleWdReflectedTerm G_bs h_r θ w := by
  unfold singleWdDirectTerm singleWdReflectedTerm singleWdReflectCoeff
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp only [Pi.star_apply]
  have hlhs :
      (∑ x : Fin B × Fin M, stackedEffectiveChannel h_d G_bs h_r θ 0 x * star (w.ofLp x)) =
      (∑ x : Fin B × Fin M, stackedDirectChannel h_d 0 x * star (w.ofLp x)) +
      (∑ x : Fin B × Fin M,
        (∑ i : Fin I, (G_bs x.1 i * irsDiagMatrix θ i).mulVec (h_r 0 i) x.2) *
          star (w.ofLp x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bm _ => ?_
    rcases bm with ⟨b, m⟩
    rw [stackedEffectiveChannel_apply, stackedDirectChannel_apply, effectiveChannel_def,
      Pi.add_apply, Finset.sum_apply, add_mul]
  rw [hlhs]
  congr 1
  calc ∑ bm : Fin B × Fin M,
        (∑ i : Fin I, (G_bs bm.1 i * irsDiagMatrix θ i).mulVec (h_r 0 i) bm.2) *
          star (w.ofLp bm)
      = ∑ bm : Fin B × Fin M, ∑ p : Fin I × Fin N,
          G_bs bm.1 p.1 bm.2 p.2 * Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) * h_r 0 p.1 p.2 *
            star (w.ofLp bm) := by
        refine Finset.sum_congr rfl fun bm _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_irsDiag_apply, Finset.sum_mul]
    _ = ∑ p : Fin I × Fin N, ∑ bm : Fin B × Fin M,
          G_bs bm.1 p.1 bm.2 p.2 * Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) * h_r 0 p.1 p.2 *
            star (w.ofLp bm) := Finset.sum_comm
    _ = ∑ i : Fin I, ∑ n : Fin N,
          (∑ bm : Fin B × Fin M, star (w.ofLp bm) * G_bs bm.1 i bm.2 n) *
            h_r 0 i n * Complex.exp (Complex.I * (θ i n : ℂ)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun bm _ => by ring

/-- Triangle-inequality upper bound on single-WD SNR (`Eq37`, `main.tex` line 591, using the
valid squared triangle inequality `(|w^H h_d| + |w^H G Θ h_r|)^2` whose equality condition is
`arg(w^H h_d) = arg(w^H G Θ h_r)`). -/
theorem singleWd_eq37_loose_bound {B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    singleWdSinr P_t σ_sq h_d G_bs h_r θ w ≤
      P_t * (‖singleWdDirectTerm h_d w‖ + ‖singleWdReflectedTerm G_bs h_r θ w‖) ^ 2 /
        (σ_sq * ‖w‖ ^ 2) := by
  rw [singleWdSinr_def, inner_effectiveChannel_eq_direct_add_reflected]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hσ.le (sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ hP
  gcongr
  exact norm_add_le _ _


/-- Closed-form optimal IRS phase shifts aligning each reflected path with the direct path
(`main.tex` line 596). -/
noncomputable def singleWdOptimalPhase {B I M N : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) (i : Fin I) (n : Fin N) : ℝ :=
  wrapPhaseTwoPi
    (Complex.arg (singleWdDirectTerm h_d w) -
      Complex.arg (singleWdReflectCoeff G_bs h_r w i n))

/-- The optimal phase-shift vector `singleWdOptimalPhase` satisfies `0 ≤ θ_{i,n} < 2π`. -/
theorem singleWdOptimalPhase_isValid {B I M N : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    IsValidPhaseShifts (singleWdOptimalPhase h_d G_bs h_r w) := by
  rw [isValidPhaseShifts_def]
  intro i n
  exact ⟨wrapPhaseTwoPi_nonneg _, wrapPhaseTwoPi_lt_two_pi _⟩

/-- Exact coherent combining under `singleWdOptimalPhase`: the magnitude of the combined
channel inner product equals the sum of magnitudes of the direct path and every reflected
element path (`main.tex` lines 593–596). -/
theorem singleWdOptimalPhase_coherent_norm {B I M N : ℕ}
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin B × Fin M)) :
    ‖⟪w, WithLp.toLp 2
        (stackedEffectiveChannel h_d G_bs h_r (singleWdOptimalPhase h_d G_bs h_r w) 0)⟫_ℂ‖ =
      ‖singleWdDirectTerm h_d w‖ +
        ∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ := by
  rw [inner_effectiveChannel_eq_direct_add_reflected]
  set z₀ := singleWdDirectTerm h_d w
  have h_term : ∀ (i : Fin I) (n : Fin N),
      singleWdReflectCoeff G_bs h_r w i n *
        Complex.exp (Complex.I * (singleWdOptimalPhase h_d G_bs h_r w i n : ℂ)) =
      (‖singleWdReflectCoeff G_bs h_r w i n‖ : ℂ) * Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
    intro i n
    set z₁ := singleWdReflectCoeff G_bs h_r w i n
    unfold singleWdOptimalPhase
    rw [exp_I_mul_wrapPhaseTwoPi]
    calc
      z₁ * Complex.exp (Complex.I * ((z₀.arg - z₁.arg : ℝ) : ℂ))
        = ((‖z₁‖ : ℂ) * Complex.exp ((z₁.arg : ℂ) * Complex.I)) *
            Complex.exp (Complex.I * ((z₀.arg - z₁.arg : ℝ) : ℂ)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z₁‖ : ℂ) * (Complex.exp ((z₁.arg : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((z₀.arg - z₁.arg : ℝ) : ℂ))) := by ring
      _ = (‖z₁‖ : ℂ) * Complex.exp ((z₁.arg : ℂ) * Complex.I +
            Complex.I * ((z₀.arg - z₁.arg : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
      _ = (‖z₁‖ : ℂ) * Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
          congr 2
          push_cast
          ring
  have h_sum : singleWdReflectedTerm G_bs h_r (singleWdOptimalPhase h_d G_bs h_r w) w =
      ((∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
    unfold singleWdReflectedTerm
    simp only [h_term, ← Finset.sum_mul, Complex.ofReal_sum]
  have h_z₀ : z₀ = (‖z₀‖ : ℂ) * Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
    calc
      z₀ = (‖z₀‖ : ℂ) * Complex.exp ((z₀.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z₀).symm
      _ = (‖z₀‖ : ℂ) * Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
        rw [mul_comm (z₀.arg : ℂ) Complex.I]
  rw [h_sum]
  have h_tot : z₀ + ((∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (z₀.arg : ℂ)) =
      ((‖z₀‖ + ∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
    calc
      z₀ + ((∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (z₀.arg : ℂ))
        = ((‖z₀‖ : ℂ) * Complex.exp (Complex.I * (z₀.arg : ℂ))) +
            ((∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
          rw [← h_z₀]
      _ = ((‖z₀‖ + ∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
          push_cast
          ring
  rw [h_tot, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg]
  exact add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun n _ => norm_nonneg _)

/-- Global optimality of `singleWdOptimalPhase` over all phase-shift vectors `θ` for any
fixed receiver vector `w` (`main.tex` line 596). -/
theorem singleWd_phase_alignment_optimal {B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    singleWdSinr P_t σ_sq h_d G_bs h_r θ w ≤
      singleWdSinr P_t σ_sq h_d G_bs h_r (singleWdOptimalPhase h_d G_bs h_r w) w := by
  rw [singleWdSinr_def, singleWdSinr_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hσ.le (sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ hP
  gcongr
  rw [inner_effectiveChannel_eq_direct_add_reflected, singleWdOptimalPhase_coherent_norm]
  calc
    ‖singleWdDirectTerm h_d w + singleWdReflectedTerm G_bs h_r θ w‖
      ≤ ‖singleWdDirectTerm h_d w‖ + ‖singleWdReflectedTerm G_bs h_r θ w‖ := norm_add_le _ _
    _ ≤ ‖singleWdDirectTerm h_d w‖ +
          ∑ i : Fin I, ∑ n : Fin N, ‖singleWdReflectCoeff G_bs h_r w i n‖ := by
        gcongr
        unfold singleWdReflectedTerm
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Monotonic non-decrease of single-WD SNR under one alternating BCD iteration
(MRC receiver update followed by coherent IRS phase alignment, `main.tex` lines 585–596). -/
theorem singleWd_bcd_snr_monotone {B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin 1 → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin 1 → Fin I → Fin N → ℂ)
    (θ₀ : Fin I → Fin N → ℝ)
    {w₀ : EuclideanSpace ℂ (Fin B × Fin M)} (hw₀ : w₀ ≠ 0) :
    let h₀ := WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ₀ 0)
    let w₁ := if h₀ = 0 then w₀ else singleWdMrcUnitVec h_d G_bs h_r θ₀
    let θ₁ := singleWdOptimalPhase h_d G_bs h_r w₁
    IsValidPhaseShifts θ₁ ∧ (‖w₀‖ ^ 2 ≤ 1 → ‖w₁‖ ^ 2 ≤ 1) ∧
      singleWdSinr P_t σ_sq h_d G_bs h_r θ₀ w₀ ≤
        singleWdSinr P_t σ_sq h_d G_bs h_r θ₁ w₁ := by
  intro h₀ w₁ θ₁
  refine ⟨singleWdOptimalPhase_isValid h_d G_bs h_r w₁, fun hw₀_norm => ?_, ?_⟩
  · by_cases hh₀ : h₀ = 0
    · simp [w₁, hh₀, hw₀_norm]
    · simp only [w₁, hh₀, ↓reduceIte]
      exact (singleWd_mrc_unit_norm_optimal P_t σ_sq h_d G_bs h_r θ₀ hh₀).1
  · have h_step1 : singleWdSinr P_t σ_sq h_d G_bs h_r θ₀ w₀ ≤
        singleWdSinr P_t σ_sq h_d G_bs h_r θ₀ w₁ := by
      by_cases hh₀ : h₀ = 0
      · simp [w₁, hh₀]
      · simp only [w₁, hh₀, ↓reduceIte]
        exact (singleWd_mrc_snr_le hP hσ h_d G_bs h_r θ₀ hw₀).trans
          (singleWd_mrc_unit_norm_optimal P_t σ_sq h_d G_bs h_r θ₀ hh₀).2.ge
    have h_step2 : singleWdSinr P_t σ_sq h_d G_bs h_r θ₀ w₁ ≤
        singleWdSinr P_t σ_sq h_d G_bs h_r θ₁ w₁ :=
      singleWd_phase_alignment_optimal hP hσ h_d G_bs h_r w₁ θ₀
    exact h_step1.trans h_step2

end PhaseAlignment

end Papers.arxiv_2206_04205

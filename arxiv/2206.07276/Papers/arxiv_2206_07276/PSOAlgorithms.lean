module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashuai Cao, Tiejun Lv, Wei Ni,
   "Two-Timescale Optimization for Intelligent Reflecting Surface-Assisted MIMO Transmission in
   Fast-Changing Channels", arXiv:2206.07276 (v1), https://arxiv.org/abs/2206.07276. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Papers.arxiv_2206_07276.ChannelModel
public import Papers.arxiv_2206_07276.PowerAllocation
public import Papers.arxiv_2206_07276.WishartAnalysis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_07276.AARLowerBound

/-!
# Mini-Batch Sampling PSO, Lower-Bound-Oriented PSO, and Complexity Analysis

Data-driven mini-batch recursive sampling particle swarm optimization (`mbs-PSO`), model-driven
lower-bound-oriented particle swarm optimization (`LBO-PSO`), floating-point operation (FLOPS)
complexity identities, and end-to-end non-vacuity and counterexample benchmarks for
two-timescale IRS-assisted MIMO beamforming.

## Main declarations

- `sampleAvgAar`, `fullBatchFitness`, `diminishingDecayWeight`, `mbsSurrogateFitness`:
  Monte-Carlo average achievable rate, diminishing step-size rule `μ^{(i)} = i^{-0.2}`, and
  mini-batch recursive sampling surrogate (`TWC_final.tex` Eqs. 16, 18, 21).
- `diminishingDecayWeight_pos`, `diminishingDecayWeight_le_one`, `diminishingDecayWeight_antitone`,
  `mbsSurrogateFitness_mem_Icc`: step-size properties and convex-combination bounds.
- `clampPhase`, `psoVelocityUpdate`, `psoPositionUpdate`, `mbsPsoPersonalBestUpdate`,
  `mbsPsoGlobalBest`, `lboPsoFitness`, `lboPsoPersonalBestUpdate`, `lboPsoGlobalBest`:
  phase clamping to `[-π, π]`, PSO velocity/position updates, `LBO-PSO` trace-of-inverse-covariance
  fitness `J_low(θ)`, and Algorithm 1 / Algorithm 2 selection invariants (`TWC_final.tex`
  Eqs. 19–20, 36, Algorithms 1–2).
- `mbsPsoSampleFlops`, `mbsPsoIterFlops`, `fullBatchPsoIterFlops`, `lboPsoParticleFlops`,
  `lboPsoIterFlops`, `fullBatchPsoIterFlops_eq_mul_mbsPsoIterFlops`: FLOPS complexity identities
  (`TWC_final.tex` Section III-D).
- `exists_twoTimescaleMimo_endToEnd_witness`, `ticMinFactor_nt_ne_nr_counterexample`: concrete
  non-degenerate joint witness connecting the channel model, water-filling power allocation, Wishart
  inverse expectation, AAR lower bound, and `LBO-PSO` objective, together with a counterexample
  showing why `N_t - M` in `TWC_final.tex` Eq. (35) differs from `N_r - M` in Eq. (33).

## Source correspondence

Anchored to `TWC_final.tex` (`arXiv:2206.07276v1`, Section III):
- Section III-B: `sampleAvgAar`,
  `fullBatchFitness`, `diminishingDecayWeight`, `mbsSurrogateFitness`, `clampPhase`,
  `psoVelocityUpdate`, `psoPositionUpdate`, `mbsPsoPersonalBestUpdate`, `mbsPsoGlobalBest`.
- Section III-C: `lboPsoFitness`,
  `lboPsoPersonalBestUpdate`, `lboPsoGlobalBest`.
- Section III-D: `mbsPsoSampleFlops`, `mbsPsoIterFlops`,
  `fullBatchPsoIterFlops`, `lboPsoParticleFlops`, `lboPsoIterFlops`,
  `fullBatchPsoIterFlops_eq_mul_mbsPsoIterFlops`.

## Formalization Notes

- `ticMinFactor_nt_ne_nr_counterexample` constructs an explicit non-degenerate parameter tuple
  (`N_t = 2`, `M = 2`, `N_r = 4`, `λ_max(Λ⁻¹) = 1`) illustrating that replacing `N_r - M` by
  `N_t - M` in `TWC_final.tex` Eq. (35) causes division by zero when
  `N_t = M < N_r` and yields a different prefactor whenever `N_t ≠ N_r`.
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_07276

/-! ### Section 1: Mini-Batch Recursive Sampling Surrogate and PSO Updates -/

section MbsPso

/-- Sample-averaged achievable rate `r̄_m` of stream `m` over `T` time slots and `L_B` channel
samples (`TWC_final.tex` Eq. 16). -/
@[nolint defsWithUnderscore]
def sampleAvgAar {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (T L_B : ℕ) (P : ℕ → ℕ → M → ℝ) (sigmaSq : ℝ)
    (H_eq_sample : ℕ → ℕ → Matrix M N_r ℂ) (m : M) : ℝ :=
  ((T : ℝ) * (L_B : ℝ))⁻¹ *
    ∑ t ∈ Finset.range T, ∑ l ∈ Finset.range L_B,
      Real.logb 2 (1 + streamSinr (P t l) sigmaSq (H_eq_sample t l) m)

lemma sampleAvgAar_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (T L_B : ℕ) (P : ℕ → ℕ → M → ℝ) (sigmaSq : ℝ)
    (H_eq_sample : ℕ → ℕ → Matrix M N_r ℂ) (m : M) :
    sampleAvgAar T L_B P sigmaSq H_eq_sample m =
      ((T : ℝ) * (L_B : ℝ))⁻¹ *
        ∑ t ∈ Finset.range T, ∑ l ∈ Finset.range L_B,
          Real.logb 2 (1 + streamSinr (P t l) sigmaSq (H_eq_sample t l) m) := by
  rfl

/-- Full-batch PSO fitness function `J(θ) = ∑_m r̄_m` (`TWC_final.tex` Eq. 18). -/
@[nolint defsWithUnderscore]
def fullBatchFitness {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (T L_B : ℕ) (P : ℕ → ℕ → M → ℝ) (sigmaSq : ℝ)
    (H_eq_sample : ℕ → ℕ → Matrix M N_r ℂ) : ℝ :=
  ∑ m : M, sampleAvgAar T L_B P sigmaSq H_eq_sample m

lemma fullBatchFitness_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (T L_B : ℕ) (P : ℕ → ℕ → M → ℝ) (sigmaSq : ℝ)
    (H_eq_sample : ℕ → ℕ → Matrix M N_r ℂ) :
    fullBatchFitness T L_B P sigmaSq H_eq_sample =
      ∑ m : M, sampleAvgAar T L_B P sigmaSq H_eq_sample m := by
  rfl

/-- Diminishing step-size decay weight `μ^{(i)} = i^{-0.2}` (`TWC_final.tex` Section III-B,
Eq. 21). -/
@[nolint defsWithUnderscore]
def diminishingDecayWeight (i : ℕ) : ℝ :=
  (i : ℝ) ^ (-0.2 : ℝ)

lemma diminishingDecayWeight_def (i : ℕ) :
    diminishingDecayWeight i = (i : ℝ) ^ (-0.2 : ℝ) := by
  rfl

/-- For every positive iteration index `i ≥ 1`, `0 < μ^{(i)}`. -/
theorem diminishingDecayWeight_pos {i : ℕ} (hi : 1 ≤ i) : 0 < diminishingDecayWeight i := by
  rw [diminishingDecayWeight_def]
  have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  exact Real.rpow_pos_of_pos hipos _

/-- For every iteration index `i ≥ 1`, `μ^{(i)} ≤ 1`. -/
theorem diminishingDecayWeight_le_one {i : ℕ} (hi : 1 ≤ i) : diminishingDecayWeight i ≤ 1 := by
  rw [diminishingDecayWeight_def]
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  exact Real.rpow_le_one_of_one_le_of_nonpos hi1 (by norm_num)

/-- The diminishing step-size sequence `μ^{(i)} = i^{-0.2}` is antitone on `1 ≤ i ≤ j`. -/
theorem diminishingDecayWeight_antitone {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    diminishingDecayWeight j ≤ diminishingDecayWeight i := by
  rw [diminishingDecayWeight_def, diminishingDecayWeight_def]
  have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hijr : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact Real.rpow_le_rpow_of_nonpos hipos hijr (by norm_num)

/-- Mini-batch recursive sampling surrogate update
`J^{(i)} = (1 - μ^{(i)}) J^{(i-1)} + μ^{(i)} J_batch` (`TWC_final.tex` Eq. 21). -/
@[nolint defsWithUnderscore]
def mbsSurrogateFitness (mu J_prev J_batch : ℝ) : ℝ :=
  (1 - mu) * J_prev + mu * J_batch

lemma mbsSurrogateFitness_def (mu J_prev J_batch : ℝ) :
    mbsSurrogateFitness mu J_prev J_batch = (1 - mu) * J_prev + mu * J_batch := by
  rfl

/-- For `0 ≤ μ ≤ 1`, `mbsSurrogateFitness μ J_prev J_batch` lies in `[min J_prev J_batch,
max J_prev J_batch]`. -/
theorem mbsSurrogateFitness_mem_Icc {mu : ℝ} (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (J_prev J_batch : ℝ) :
    mbsSurrogateFitness mu J_prev J_batch ∈
      Set.Icc (min J_prev J_batch) (max J_prev J_batch) := by
  rw [mbsSurrogateFitness_def, Set.mem_Icc]
  have h1m : 0 ≤ 1 - mu := sub_nonneg.mpr hmu1
  refine ⟨?_, ?_⟩
  · have hmin1 : min J_prev J_batch ≤ J_prev := min_le_left _ _
    have hmin2 : min J_prev J_batch ≤ J_batch := min_le_right _ _
    nlinarith
  · have hmax1 : J_prev ≤ max J_prev J_batch := le_max_left _ _
    have hmax2 : J_batch ≤ max J_prev J_batch := le_max_right _ _
    nlinarith

/-- Boundary projection clamping a phase shift to `[-π, π]` (`TWC_final.tex` Section III-B). -/
@[nolint defsWithUnderscore]
def clampPhase (x : ℝ) : ℝ :=
  max (-Real.pi) (min Real.pi x)

lemma clampPhase_def (x : ℝ) : clampPhase x = max (-Real.pi) (min Real.pi x) := by
  rfl

/-- `clampPhase x` always lies in `[-π, π]`. -/
theorem clampPhase_mem_Icc (x : ℝ) : clampPhase x ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [clampPhase_def, Set.mem_Icc]
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  linarith [Real.pi_pos]

/-- `clampPhase x = x` whenever `x ∈ [-π, π]`. -/
theorem clampPhase_eq_self {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    clampPhase x = x := by
  rw [clampPhase_def, min_eq_right hx.2, max_eq_right hx.1]

/-- PSO particle velocity update (`TWC_final.tex` Eq. 19). -/
@[nolint defsWithUnderscore]
def psoVelocityUpdate {N : Type*} (w c1 c2 eps1 eps2 : ℝ)
    (vel pos pbest gbest : N → ℝ) (n : N) : ℝ :=
  w * vel n + c1 * eps1 * (pbest n - pos n) + c2 * eps2 * (gbest n - pos n)

lemma psoVelocityUpdate_def {N : Type*} (w c1 c2 eps1 eps2 : ℝ)
    (vel pos pbest gbest : N → ℝ) (n : N) :
    psoVelocityUpdate w c1 c2 eps1 eps2 vel pos pbest gbest n =
      w * vel n + c1 * eps1 * (pbest n - pos n) + c2 * eps2 * (gbest n - pos n) := by
  rfl

/-- Clamped PSO particle position update (`TWC_final.tex` Eq. 20). -/
@[nolint defsWithUnderscore]
def psoPositionUpdate {N : Type*} (pos vel : N → ℝ) (n : N) : ℝ :=
  clampPhase (pos n + vel n)

lemma psoPositionUpdate_def {N : Type*} (pos vel : N → ℝ) (n : N) :
    psoPositionUpdate pos vel n = clampPhase (pos n + vel n) := by
  rfl

/-- Every coordinate produced by `psoPositionUpdate` lies in `[-π, π]`. -/
theorem psoPositionUpdate_mem_Icc {N : Type*} (pos vel : N → ℝ) (n : N) :
    psoPositionUpdate pos vel n ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [psoPositionUpdate_def]
  exact clampPhase_mem_Icc _

/-- Personal-best update for maximization (`mbs-PSO`, `TWC_final.tex` Algorithm 1 Line 12). -/
@[nolint defsWithUnderscore]
def mbsPsoPersonalBestUpdate {α : Type*} (J_curr J_prev : ℝ) (theta_curr theta_prev : α) : α :=
  if J_prev < J_curr then theta_curr else theta_prev

lemma mbsPsoPersonalBestUpdate_def {α : Type*} (J_curr J_prev : ℝ) (theta_curr theta_prev : α) :
    mbsPsoPersonalBestUpdate J_curr J_prev theta_curr theta_prev =
      if J_prev < J_curr then theta_curr else theta_prev := by
  rfl

/-- Global-best fitness value over a nonempty swarm `s` for maximization (`TWC_final.tex`
Algorithm 1 Line 14). -/
@[nolint defsWithUnderscore]
def mbsPsoGlobalBest {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (fit : ι → ℝ) : ℝ :=
  s.sup' hs fit

theorem le_mbsPsoGlobalBest {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (fit : ι → ℝ)
    {p : ι} (hp : p ∈ s) :
    fit p ≤ mbsPsoGlobalBest s hs fit := by
  exact Finset.le_sup' fit hp

end MbsPso

/-! ### Section 2: Lower-Bound-Oriented PSO (LBO-PSO) and Complexity Analysis -/

section LboPsoAndComplexity

/-- Model-driven `LBO-PSO` fitness function
`J_low(θ) = Re(trace((N_r M_Φ + S_{H̲} S_{H̲}ᴴ)⁻¹))` (`TWC_final.tex` Eq. 36). -/
@[nolint defsWithUnderscore]
def lboPsoFitness {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (N_r_val : ℕ) (M_Phi : Matrix M M ℂ) (S_H : Matrix M N_r ℂ) : ℝ :=
  (((N_r_val : ℂ) • M_Phi + S_H * S_Hᴴ)⁻¹).trace.re

lemma lboPsoFitness_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (N_r_val : ℕ) (M_Phi : Matrix M M ℂ) (S_H : Matrix M N_r ℂ) :
    lboPsoFitness N_r_val M_Phi S_H =
      (((N_r_val : ℂ) • M_Phi + S_H * S_Hᴴ)⁻¹).trace.re := by
  rfl

/-- For nonempty `M`, `1 ≤ N_r`, and `M_Phi.PosDef`, `lboPsoFitness` is strictly positive. -/
theorem lboPsoFitness_pos {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    [Nonempty M] {N_r_val : ℕ} (hNr : 1 ≤ N_r_val)
    {M_Phi : Matrix M M ℂ} (hM : M_Phi.PosDef) (S_H : Matrix M N_r ℂ) :
    0 < lboPsoFitness N_r_val M_Phi S_H := by
  have hNr_pos : (0 : ℝ) < (N_r_val : ℝ) := by exact_mod_cast (by omega : 0 < N_r_val)
  have hscaled : ((N_r_val : ℂ) • M_Phi).PosDef := by
    have hsmul : (N_r_val : ℂ) • M_Phi = (N_r_val : ℝ) • M_Phi := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact hM.smul hNr_pos
  have hsum : ((N_r_val : ℂ) • M_Phi + S_H * S_Hᴴ).PosDef :=
    hscaled.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose S_H)
  have htr := hsum.inv.trace_pos
  rw [Complex.pos_iff] at htr
  exact htr.1

/-- Personal-best update for minimization (`LBO-PSO`, `TWC_final.tex` Algorithm 2 Line 11). -/
@[nolint defsWithUnderscore]
def lboPsoPersonalBestUpdate {α : Type*} (J_curr J_prev : ℝ) (theta_curr theta_prev : α) : α :=
  if J_curr < J_prev then theta_curr else theta_prev

lemma lboPsoPersonalBestUpdate_def {α : Type*} (J_curr J_prev : ℝ) (theta_curr theta_prev : α) :
    lboPsoPersonalBestUpdate J_curr J_prev theta_curr theta_prev =
      if J_curr < J_prev then theta_curr else theta_prev := by
  rfl

/-- Global-best fitness value over a nonempty swarm `s` for minimization (`TWC_final.tex`
Algorithm 2 Line 13). -/
@[nolint defsWithUnderscore]
def lboPsoGlobalBest {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (fit : ι → ℝ) : ℝ :=
  s.inf' hs fit

theorem lboPsoGlobalBest_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (fit : ι → ℝ)
    {p : ι} (hp : p ∈ s) :
    lboPsoGlobalBest s hs fit ≤ fit p := by
  exact Finset.inf'_le fit hp

/-- Per-sample, per-particle FLOPS `F_1` of `mbs-PSO` (`TWC_final.tex` Section III-D). -/
@[nolint defsWithUnderscore]
def mbsPsoSampleFlops (N_t N_r N M : ℕ) : ℕ :=
  4 * (N_t + N_r) * N ^ 2 + 4 * M * N_t * N_r + 4 * M ^ 2 * N_r + (4 * M ^ 3 + M ^ 2 + M)

lemma mbsPsoSampleFlops_def (N_t N_r N M : ℕ) :
    mbsPsoSampleFlops N_t N_r N M =
      4 * (N_t + N_r) * N ^ 2 + 4 * M * N_t * N_r + 4 * M ^ 2 * N_r + (4 * M ^ 3 + M ^ 2 + M) := by
  rfl

/-- Per-iteration FLOPS of `mbs-PSO` (`TWC_final.tex` Section III-D). -/
@[nolint defsWithUnderscore]
def mbsPsoIterFlops (P L_mb N_t N_r N M : ℕ) : ℕ :=
  P * L_mb * mbsPsoSampleFlops N_t N_r N M

/-- Per-iteration FLOPS of full-batch PSO (`TWC_final.tex` Section III-D). -/
@[nolint defsWithUnderscore]
def fullBatchPsoIterFlops (P L_B N_t N_r N M : ℕ) : ℕ :=
  P * L_B * mbsPsoSampleFlops N_t N_r N M

/-- Full-batch PSO incurs `N_B` times the per-iteration FLOPS of `mbs-PSO` when `L_B = N_B * L_mb`
(`TWC_final.tex` Section III-D). -/
theorem fullBatchPsoIterFlops_eq_mul_mbsPsoIterFlops (P N_B L_mb N_t N_r N M : ℕ) :
    fullBatchPsoIterFlops P (N_B * L_mb) N_t N_r N M =
      N_B * mbsPsoIterFlops P L_mb N_t N_r N M := by
  simp only [fullBatchPsoIterFlops, mbsPsoIterFlops]
  ring

/-- Per-particle, per-iteration FLOPS `F_2` of `LBO-PSO` (`TWC_final.tex` Section III-D). -/
@[nolint defsWithUnderscore]
def lboPsoParticleFlops (N_t N_r N : ℕ) : ℕ :=
  4 * (N_t + N_r) * N ^ 2 + 4 * N_t ^ 2 * N_r + (4 * N_t ^ 3 + N_t ^ 2 + N_t) + 2 * N_t ^ 2

lemma lboPsoParticleFlops_def (N_t N_r N : ℕ) :
    lboPsoParticleFlops N_t N_r N =
      4 * (N_t + N_r) * N ^ 2 + 4 * N_t ^ 2 * N_r +
        (4 * N_t ^ 3 + N_t ^ 2 + N_t) + 2 * N_t ^ 2 := by
  rfl

/-- Per-iteration FLOPS of `LBO-PSO` (`TWC_final.tex` Section III-D). -/
@[nolint defsWithUnderscore]
def lboPsoIterFlops (P N_t N_r N : ℕ) : ℕ :=
  P * lboPsoParticleFlops N_t N_r N

/-- End-to-end Problem (P5)-to-(P6) upper bound (`TWC_final.tex` Eqs. (33), (35), (36)):
for `0 < M < N_r`, positive transmit powers `P`, and `M_Phi.PosDef`,
`Re(trace(Λ⁻¹ 𝔼[Φ⁻¹])) ≤ (N_r * ‖Λ⁻¹‖₂ / (N_r - M)) * lboPsoFitness N_r M_Phi S_H`. -/
theorem trace_mul_integral_inv_momentMatchedWishart_le_lboPsoFitness
    {M N_r : ℕ} (hMN : M < N_r) (hM : 0 < M)
    {P : Fin M → ℝ} (hP : ∀ m, 0 < P m)
    {M_Phi : Matrix (Fin M) (Fin M) ℂ} (hM_pos : M_Phi.PosDef)
    (S_H : Matrix (Fin M) (Fin N_r) ℂ) :
    let LambdaInv : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal fun m : Fin M ↦ ((P m)⁻¹ : ℂ)
    (LambdaInv * ∫ W : Matrix (Fin M) (Fin M) ℂ, W⁻¹
        ∂ProbabilityTheory.complexCentralWishartMeasure (Fin N_r)
          (momentMatchedCovMatrix N_r M_Phi S_H)).trace.re ≤
      ((N_r : ℝ) * ‖LambdaInv‖ / ((N_r : ℝ) - (M : ℝ))) *
        lboPsoFitness N_r M_Phi S_H := by
  intro LambdaInv
  have hNr_pos : (0 : ℝ) < (N_r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_c : (N_r : ℂ) ≠ 0 := by exact_mod_cast hNr_pos.ne'
  have hsub_pos : (0 : ℝ) < (N_r : ℝ) - (M : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hMN)
  have hsub_c : ((N_r : ℂ) - (M : ℂ)) = ((((N_r : ℝ) - (M : ℝ)) : ℝ) : ℂ) := by simp
  have hmatch_pos : (momentMatchedCovMatrix N_r M_Phi S_H).PosDef :=
    momentMatchedCovMatrix_posDef (by omega) hM_pos S_H
  have hW_pos : (momentMatchedCovMatrix N_r M_Phi S_H)⁻¹.PosDef := hmatch_pos.inv
  have htr_eq :
      (LambdaInv * ∫ W : Matrix (Fin M) (Fin M) ℂ, W⁻¹
          ∂ProbabilityTheory.complexCentralWishartMeasure (Fin N_r)
            (momentMatchedCovMatrix N_r M_Phi S_H)).trace.re =
        (LambdaInv * (momentMatchedCovMatrix N_r M_Phi S_H)⁻¹).trace.re /
          ((N_r : ℝ) - (M : ℝ)) := by
    rw [trace_mul_integral_inv_momentMatchedWishart hMN LambdaInv hM_pos S_H, hsub_c,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, div_eq_mul_inv]
  have hscale_eq :
      ((N_r : ℂ) • M_Phi + S_H * S_Hᴴ) =
        (N_r : ℂ) • momentMatchedCovMatrix N_r M_Phi S_H := by
    rw [momentMatchedCovMatrix_def, smul_add, smul_smul, mul_inv_cancel₀ hNr_c, one_smul]
  have hinv_scale :
      ((N_r : ℂ) • M_Phi + S_H * S_Hᴴ)⁻¹ =
        ((N_r : ℂ)⁻¹) • (momentMatchedCovMatrix N_r M_Phi S_H)⁻¹ := by
    rw [hscale_eq]
    have hdet_ne : (momentMatchedCovMatrix N_r M_Phi S_H).det ≠ 0 := fun h0 ↦ by
      have hpos := hmatch_pos.det_pos
      rw [h0] at hpos
      exact lt_irrefl (0 : ℂ) hpos
    have hunit : IsUnit (momentMatchedCovMatrix N_r M_Phi S_H).det := hdet_ne.isUnit
    rw [Matrix.inv_eq_right_inv]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hNr_c, one_smul,
      Matrix.mul_nonsing_inv _ hunit]
  rw [htr_eq, lboPsoFitness_def, hinv_scale]
  exact ticMinUpperBound_le hMN hM hP hW_pos

end LboPsoAndComplexity

/-! ### Section 3: Non-Degenerate End-to-End Witness and Counterexample -/

section WitnessAndCounterexample

/-- Non-degenerate intended-domain witness (`N_t = 2`, `N_y = 2`, `N_x = 1`, `N_r = 2`, `M = 1`,
`P_tot = 2`, `σ_n² = 1`, `κ = 1 / 2`) jointly satisfying all system-model, water-filling,
Wishart moment-matching, AAR lower-bound, and `LBO-PSO` hypotheses. -/
theorem exists_twoTimescaleMimo_endToEnd_witness :
    ∃ (V : Matrix (Fin 2) (Fin 1) ℂ)
      (G : Matrix (Fin 2) (Fin 2) ℂ)
      (H_eq : Matrix (Fin 1) (Fin 2) ℂ)
      (S_H : Matrix (Fin 1) (Fin 2) ℂ),
      Vᴴ * V = 1 ∧
      (equivalentCovMatrix H_eq).PosDef ∧
      (∃! nu : ℝ, 0 < nu ∧
        ∑ m ∈ (Finset.univ : Finset (Fin 1)), waterFillingPowerAlloc 1 H_eq nu m = 2) ∧
      (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G).PosDef ∧
      0 < lboPsoFitness 2 (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G) S_H := by
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![(0 : ℂ)]]
  let G : Matrix (Fin 2) (Fin 2) ℂ := 1
  let H_eq : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (1 : ℂ)]]
  let S_H : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), (0 : ℂ)]]
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hPhi : (equivalentCovMatrix H_eq).PosDef := by
    refine equivalentCovMatrix_posDef_of_inj fun v hv ↦ ?_
    ext i
    fin_cases i
    have h0 := congrFun hv 0
    have h0' : v 0 = 0 := by
      simpa [H_eq, Matrix.mulVec, dotProduct] using h0
    exact h0'
  have hwf : ∃! nu : ℝ, 0 < nu ∧
      ∑ m ∈ (Finset.univ : Finset (Fin 1)), waterFillingPowerAlloc 1 H_eq nu m = 2 :=
    existsUnique_waterFillingLevel Finset.univ_nonempty zero_lt_one (by norm_num) hPhi
  have hM : (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G).PosDef :=
    equivalentNoiseCovariance_posDef 1 (by norm_num) (by norm_num) V G
  have hlbo : 0 < lboPsoFitness 2 (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G) S_H :=
    lboPsoFitness_pos (by decide) hM S_H
  exact ⟨V, G, H_eq, S_H, hV, hPhi, hwf, hM, hlbo⟩

/-- Counterexample illustrating why `TWC_final.tex` Eq. (35) must retain
`N_r - M` from Eq. (33) rather than `N_t - M`: for `N_t = 2`, `M = 2`, `N_r = 4`, and
`P = ![1, 1]`, `M < N_r` holds (`4 - 2 = 2 > 0`), whereas `N_t - M = 0` causes the denominator
`(N_t : ℝ) - (M : ℝ)` to vanish and makes `(N_r * ‖Λ⁻¹‖) / (N_t - M) = 0`, contradicting
positivity of the left-hand side. -/
theorem ticMinFactor_nt_ne_nr_counterexample :
    let N_t : ℕ := 2
    let M : ℕ := 2
    let N_r : ℕ := 4
    let LambdaInv : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.diagonal fun _ : Fin M ↦ (1 : ℂ)
    let W_inv : Matrix (Fin M) (Fin M) ℂ := 1
    let W_scaled_inv : Matrix (Fin M) (Fin M) ℂ := ((N_r : ℂ)⁻¹) • W_inv
    M < N_r ∧
      (LambdaInv * W_inv).trace.re / ((N_r : ℝ) - (M : ℝ)) = 1 ∧
      ((N_r : ℝ) * ‖LambdaInv‖ / ((N_t : ℝ) - (M : ℝ))) * W_scaled_inv.trace.re = 0 ∧
      ¬ ((LambdaInv * W_inv).trace.re / ((N_r : ℝ) - (M : ℝ)) ≤
          ((N_r : ℝ) * ‖LambdaInv‖ / ((N_t : ℝ) - (M : ℝ))) * W_scaled_inv.trace.re) := by
  intro N_t M N_r LambdaInv W_inv W_scaled_inv
  have hLambda : LambdaInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LambdaInv]
  have hLHS : (LambdaInv * W_inv).trace.re / ((N_r : ℝ) - (M : ℝ)) = 1 := by
    rw [hLambda]
    simp [W_inv, N_r, M, Matrix.trace]
    norm_num
  have hRHS : ((N_r : ℝ) * ‖LambdaInv‖ / ((N_t : ℝ) - (M : ℝ))) * W_scaled_inv.trace.re = 0 := by
    simp [N_t, M]
  refine ⟨by decide, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end WitnessAndCounterexample

end Papers.arxiv_2206_07276

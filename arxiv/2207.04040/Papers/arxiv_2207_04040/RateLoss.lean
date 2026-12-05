module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Can Gültekin, Frans M. J. Willems,
   Alex Alvarado, "Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding",
   arXiv:2207.04040 (v1), https://arxiv.org/abs/2207.04040, DOI:
   https://doi.org/10.1109/ISIT50566.2022.9834834. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Papers.arxiv_2207_04040.FullPrecision
public import Papers.arxiv_2207_04040.Matching
public import Papers.arxiv_2207_04040.Precision

import Mathlib.Tactic

/-!
# Sections IV-B, IV-C & Figure 4: FP-CCDM Convergence, Log-CCDM Suboptimality & Rate Recovery

This module formalizes the LUT approximation remark of Section IV-B and Section IV-C / Figure 4 of
Gültekin, Willems, and Alvarado, *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic
Coding* (`arXiv:2207.04040v1`), under standard Lean axioms:

1. **FP-CCDM asymptotic optimality (`fpCCDMMaxK`, `fpCCDMRate`, `tendsto_fpCCDMRate_binEntropy`,
   `tendsto_fpCCDMRate_three_quarters`)**: defines the maximum fixed-length bit rate
   `k_max / N = ⌊log₂ (N choose m)⌋₊ / N` of full-precision CCDM and proves via binary Hamming
   sphere volume bounds (`TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase`,
   `TauCeti.rpow_qaryEntropyBase_div_le_hammingSphereVolume`) that `fpCCDMRate N (m N) → H₂(p)`
   whenever `(m N : ℝ) / N → p ∈ [0, 1]`.
2. **Exact LUT-table log bounds (`prod_Icc_logExpLUT_shift`, `lgMinus_le_mul_logb_le_lgPlus`)**:
   proves the universal product identity `∏_{s=1}^S F(s + Δ) = 2 ^ (-Δ) * ∏_{s=1}^S F(s)` for
   `0 < S` and deduces `Lg⁻(n) ≤ S * log₂ n ≤ Lg⁺(n)` for every `S, M, n ≥ 1`.
3. **Log-CCDM suboptimality (`logCCDMRate`, `logCCDMRate_le_sub_of_large`,
   `not_tendsto_logCCDMRate_binEntropy`)**: proves that for any fixed LUT parameters `(S, M)` and
   any composition sequence with limiting ratio `p ∈ (0, 1)`, quantization loss on the top dyadic
   shell `r = ⌊log₂(N / 2)⌋` enforces a uniform asymptotic rate deficit below `H₂(p)`, so the
   Log-CCDM matching rate `k / N` never converges to `H₂(p)`.
4. **Quantitative LUT approximation and Log-CCDM rate recovery (`logExpLUT_sandwich`,
   `lgPlus_le_mul_logb_add`, `mul_logb_sub_le_lgMinus`, `logCCDMRate_le_binEntropy`,
   `logCCDMRate_ge_sub`, `fpCCDMRate_sub_le_logCCDMRate`, `logCCDMRate_approx_binEntropy`)**:
   proves quantitative two-sided bounds on `logExpLUT`, `Lg⁺(n)`, and `Lg⁻(n)` around `S log₂ n`,
   finite-length upper and lower bounds comparing `logCCDMRate` against `fpCCDMRate` and `H₂`, and
   arbitrarily close recovery of `H₂(p)` as `S`, `M`, and `N` grow.
5. **Figure 4 & Section IV-C operating points (`qaryEntropyBase_three_fourths`,
   `figure4_operating_points`)**: proves `0.8112 < H₂(0.75) < 0.8114`, exact `20`-bit arithmetic
   precision for `(M, N) = (1024, 1024)`, and storage values `3.79 kB` (`S = 512`) and `3.22 kB`
   (`S = 256`) alongside the `0.032 kB` storage delta between `(256, 512)` and `(256, 1024)`.

## Main declarations

* `Papers.«arxiv-2207.04040».fpCCDMMaxK`, `Papers.«arxiv-2207.04040».fpCCDMRate`,
  `Papers.«arxiv-2207.04040».logCCDMRate`.
* `Papers.«arxiv-2207.04040».tendsto_fpCCDMRate_binEntropy`,
  `Papers.«arxiv-2207.04040».tendsto_fpCCDMRate_three_quarters`.
* `Papers.«arxiv-2207.04040».prod_Icc_logExpLUT_shift`,
  `Papers.«arxiv-2207.04040».lgMinus_le_mul_logb_le_lgPlus`,
  `Papers.«arxiv-2207.04040».logCCDMRate_le_sub_of_large`,
  `Papers.«arxiv-2207.04040».not_tendsto_logCCDMRate_binEntropy`.
* `Papers.«arxiv-2207.04040».logExpLUT_sandwich`,
  `Papers.«arxiv-2207.04040».lgPlus_le_mul_logb_add`,
  `Papers.«arxiv-2207.04040».mul_logb_sub_le_lgMinus`,
  `Papers.«arxiv-2207.04040».logCCDMRate_le_binEntropy`,
  `Papers.«arxiv-2207.04040».logCCDMRate_ge_sub`,
  `Papers.«arxiv-2207.04040».fpCCDMRate_sub_le_logCCDMRate`,
  `Papers.«arxiv-2207.04040».logCCDMRate_approx_binEntropy`.
* `Papers.«arxiv-2207.04040».qaryEntropyBase_three_fourths`,
  `Papers.«arxiv-2207.04040».figure4_operating_points`,
  `Papers.«arxiv-2207.04040».erratum_fpCCDM_1024_256`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section IV-B, line 747 (`Lg⁺(n), Lg⁻(n) ≈ S log₂ n`): `logExpLUT_sandwich`,
    `lgPlus_le_mul_logb_add`, `mul_logb_sub_le_lgMinus`.
  * Section IV-C (`\label{ssec:rateloss}`), lines 828–834: `fpCCDMMaxK`, `fpCCDMRate`,
    `logCCDMRate`, `tendsto_fpCCDMRate_binEntropy`, `tendsto_fpCCDMRate_three_quarters`,
    `not_tendsto_logCCDMRate_binEntropy`, `logCCDMRate_le_binEntropy`, `logCCDMRate_ge_sub`,
    `fpCCDMRate_sub_le_logCCDMRate`, `logCCDMRate_approx_binEntropy`,
    `qaryEntropyBase_three_fourths`.
  * Section IV-C and Figure 4 (`\label{fig:ratelosses}`), lines 838–854:
    `figure4_operating_points`, `erratum_fpCCDM_1024_256`.
-/

public section

namespace Papers.arxiv_2207_04040

open Filter Topology

section FPCCDMAsymptotics

/-- Maximal fixed-length input bit length `k_max = ⌊log₂ (N choose n₁)⌋₊` of FP-CCDM. -/
noncomputable def fpCCDMMaxK (N n₁ : ℕ) : ℕ :=
  Nat.floor (Real.logb 2 ((N.choose n₁ : ℕ) : ℝ))

/-- Definitional unfolding of `fpCCDMMaxK`. -/
lemma fpCCDMMaxK_def (N n₁ : ℕ) :
    fpCCDMMaxK N n₁ = Nat.floor (Real.logb 2 ((N.choose n₁ : ℕ) : ℝ)) := by
  rfl

/-- Fixed-length matching rate `k_max / N` of FP-CCDM. -/
noncomputable def fpCCDMRate (N n₁ : ℕ) : ℝ :=
  (fpCCDMMaxK N n₁ : ℝ) / (N : ℝ)

/-- Definitional unfolding of `fpCCDMRate`. -/
lemma fpCCDMRate_def (N n₁ : ℕ) :
    fpCCDMRate N n₁ = (fpCCDMMaxK N n₁ : ℝ) / (N : ℝ) := by
  rfl

/-- Fixed-length matching rate `k / N` of Log-CCDM for composition `[n₀, n₁]`. -/
noncomputable def logCCDMRate (S M n₀ n₁ : ℕ) : ℝ :=
  (logCCDMMaxK S M n₀ n₁ : ℝ) / ((n₀ + n₁ : ℕ) : ℝ)

/-- Definitional unfolding of `logCCDMRate`. -/
lemma logCCDMRate_def (S M n₀ n₁ : ℕ) :
    logCCDMRate S M n₀ n₁ = (logCCDMMaxK S M n₀ n₁ : ℝ) / ((n₀ + n₁ : ℕ) : ℝ) := by
  rfl

/-- Non-asymptotic finite-length sandwich bounds on `fpCCDMRate N m` for `1 ≤ N` and `m ≤ N`:
`H₂(m / N) - (log₂ (N + 1) + 1) / N ≤ fpCCDMRate N m ≤ H₂(m / N)`. -/
theorem fpCCDMRate_bounds {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    Real.qaryEntropyBase 2 ((m : ℝ) / N) - (Real.logb 2 ((N : ℝ) + 1) + 1) / (N : ℝ) ≤
      fpCCDMRate N m ∧
    fpCCDMRate N m ≤ Real.qaryEntropyBase 2 ((m : ℝ) / N) := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hch_pos : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hch_ge1 : (1 : ℝ) ≤ ((N.choose m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hsphere : TauCeti.hammingSphereVolume 2 N m = N.choose m := by
    simp [TauCeti.hammingSphereVolume_def]
  have hup := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) le_rfl hN hm
  have hlo := TauCeti.rpow_qaryEntropyBase_div_le_hammingSphereVolume (q := 2) le_rfl hN hm
  rw [hsphere] at hup hlo
  have hlog_up : Real.logb 2 ((N.choose m : ℕ) : ℝ) ≤
      (N : ℝ) * Real.qaryEntropyBase 2 ((m : ℝ) / N) := by
    have h := Real.logb_le_logb_of_le htwo hch_pos hup
    rwa [Nat.cast_ofNat, Real.logb_rpow (by norm_num) htwo.ne'] at h
  have hlog_lo : (N : ℝ) * Real.qaryEntropyBase 2 ((m : ℝ) / N) - Real.logb 2 ((N : ℝ) + 1) ≤
      Real.logb 2 ((N.choose m : ℕ) : ℝ) := by
    have h := Real.logb_le_logb_of_le htwo (by positivity) hlo
    rwa [Nat.cast_ofNat, Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) htwo.ne'] at h
  have hlog_nonneg : 0 ≤ Real.logb 2 ((N.choose m : ℕ) : ℝ) :=
    Real.logb_nonneg htwo hch_ge1
  have hfloor_le : (fpCCDMMaxK N m : ℝ) ≤ Real.logb 2 ((N.choose m : ℕ) : ℝ) := by
    rw [fpCCDMMaxK_def]; exact Nat.floor_le hlog_nonneg
  have hlt_floor : Real.logb 2 ((N.choose m : ℕ) : ℝ) - 1 < (fpCCDMMaxK N m : ℝ) := by
    rw [fpCCDMMaxK_def]; linarith [Nat.lt_floor_add_one (Real.logb 2 ((N.choose m : ℕ) : ℝ))]
  rw [fpCCDMRate_def]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hN_pos]
    have hmul : (Real.qaryEntropyBase 2 ((m : ℝ) / N) -
        (Real.logb 2 ((N : ℝ) + 1) + 1) / (N : ℝ)) * (N : ℝ) =
        (N : ℝ) * Real.qaryEntropyBase 2 ((m : ℝ) / N) - Real.logb 2 ((N : ℝ) + 1) - 1 := by
      field_simp [hN_pos.ne']
      ring
    linarith
  · rw [div_le_iff₀ hN_pos]
    linarith

private lemma tendsto_logb_add_one_add_one_div :
    Tendsto (fun N : ℕ ↦ (Real.logb 2 ((N : ℝ) + 1) + 1) / (N : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.logb 2 ((N : ℝ) + 1) / (N : ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) (1 : ℝ) (-1 : ℝ) 1
      one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine h.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [pow_one, one_mul, add_neg_cancel_right]
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_div, add_zero] using hlog.add hinv

/-- FP-CCDM asymptotic optimality (Section IV-C, lines 828–830): for any sequence of binary
compositions `[N - m N, m N]` with `(m N : ℝ) / N → p ∈ [0, 1]`, the FP-CCDM matching rate
`fpCCDMRate N (m N)` converges to the binary entropy `Real.qaryEntropyBase 2 p`. -/
theorem tendsto_fpCCDMRate_binEntropy {m : ℕ → ℕ} {p : ℝ}
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_lim : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (nhds p)) :
    Tendsto (fun N : ℕ ↦ fpCCDMRate N (m N)) atTop (nhds (Real.qaryEntropyBase 2 p)) := by
  have hH : Tendsto (fun N : ℕ ↦ Real.qaryEntropyBase 2 ((m N : ℝ) / (N : ℝ)))
      atTop (nhds (Real.qaryEntropyBase 2 p)) :=
    (Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp hm_lim
  have hlo : Tendsto (fun N : ℕ ↦ Real.qaryEntropyBase 2 ((m N : ℝ) / (N : ℝ)) -
      (Real.logb 2 ((N : ℝ) + 1) + 1) / (N : ℝ)) atTop (nhds (Real.qaryEntropyBase 2 p)) := by
    simpa only [sub_zero] using hH.sub tendsto_logb_add_one_add_one_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hH ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hm_le] with N hN hm
    exact (fpCCDMRate_bounds hN hm).1
  · filter_upwards [Filter.eventually_ge_atTop 1, hm_le] with N hN hm
    exact (fpCCDMRate_bounds hN hm).2

/-- Symmetry of binary entropy `H₂(1 / 4) = H₂(3 / 4)`. -/
lemma qaryEntropyBase_quarter_eq_three_quarters :
    Real.qaryEntropyBase 2 (1 / 4 : ℝ) = Real.qaryEntropyBase 2 (3 / 4 : ℝ) := by
  rw [Real.qaryEntropyBase_eq_logb, Real.qaryEntropyBase_eq_logb]
  norm_num [Real.logb_one]
  ring

/-- Specialization to the paper's benchmark composition `C = [3 * t, t] = [0.75 N, 0.25 N]`
(`N = 4 * t`): the FP-CCDM matching rate converges to `H₂(0.75) = H₂(0.25)`. -/
theorem tendsto_fpCCDMRate_three_quarters :
    Tendsto (fun t : ℕ ↦ fpCCDMRate (4 * t) t) atTop
      (nhds (Real.qaryEntropyBase 2 (3 / 4 : ℝ))) := by
  have hm_lim : Tendsto (fun N : ℕ ↦ ((N / 4 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
    have hlo : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) - (1 : ℝ) / (N : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [le_div_iff₀ hN_pos]
      have hdiv : N ≤ 4 * (N / 4) + 3 := by omega
      have hdivR : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
      linarith [show (1 / 4 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / 4 - 1 by
        field_simp [hN_pos.ne']]
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [div_le_iff₀ hN_pos]
      have hdiv : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
      have hdivR : 4 * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdiv
      linarith
  have hmain := tendsto_fpCCDMRate_binEntropy
    (Eventually.of_forall fun N ↦ Nat.div_le_self N 4) hm_lim
  have hmul4 : Tendsto (fun t : ℕ ↦ 4 * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ by omega⟩
  have hcomp : Tendsto (fun t : ℕ ↦ fpCCDMRate (4 * t) ((4 * t) / 4)) atTop
      (nhds (Real.qaryEntropyBase 2 (1 / 4 : ℝ))) := hmain.comp hmul4
  rw [qaryEntropyBase_quarter_eq_three_quarters] at hcomp
  refine hcomp.congr fun t ↦ ?_
  simp only [Nat.mul_div_right t (by decide : 0 < 4)]

end FPCCDMAsymptotics

section LogCCDMSuboptimality

private lemma prod_Icc_insert_left {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∏ s ∈ Finset.Icc a b, f s = f a * ∏ s ∈ Finset.Icc (a + 1) b, f s := by
  have heq : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.prod_insert (by simp)]

private lemma prod_Icc_insert_right {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℝ) :
    ∏ s ∈ Finset.Icc a (b + 1), f s = (∏ s ∈ Finset.Icc a b, f s) * f (b + 1) := by
  have heq : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.prod_insert (by simp), mul_comm]

/-- Universal product shift identity on a fundamental period: for `0 < S`, `M : ℕ`, and `Δ : ℕ`,
`∏_{s=1}^S F(s + Δ) = 2 ^ (-Δ) * ∏_{s=1}^S F(s)`. -/
theorem prod_Icc_logExpLUT_shift {S : ℕ} (hS : 0 < S) (M Δ : ℕ) :
    ∏ s ∈ Finset.Icc 1 S, logExpLUT S M ((s : ℤ) + (Δ : ℤ)) =
      (2 : ℝ) ^ (-(Δ : ℤ)) * ∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hzero : ∀ t : ℤ, logExpLUT S 0 t = 0 := by
      intro t; rw [logExpLUT_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (Nat.lt_irrefl 0))]
    have hmem1 : 1 ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨le_rfl, hS⟩
    rw [Finset.prod_eq_zero hmem1 (hzero _), Finset.prod_eq_zero hmem1 (hzero _), mul_zero]
  · induction Δ with
    | zero => simp only [CharP.cast_eq_zero, add_zero, neg_zero, zpow_zero, one_mul]
    | succ Δ ih =>
      have hshift_prod : ∏ s ∈ Finset.Icc 1 S, logExpLUT S M ((s : ℤ) + ((Δ + 1 : ℕ) : ℤ)) =
          ∏ s ∈ Finset.Icc 2 (S + 1), logExpLUT S M ((s : ℤ) + (Δ : ℤ)) := by
        refine Finset.prod_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
        · intro s₁ _ s₂ _ h; omega
        · intro s hs
          rw [Finset.mem_Icc] at hs
          exact ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s _
          congr 1; push_cast; ring
      have hf1_pos : 0 < logExpLUT S M ((1 : ℤ) + (Δ : ℤ)) :=
        logExpLUT_pos hS hM ((1 : ℤ) + (Δ : ℤ))
      have hrel1 := prod_Icc_insert_left (by omega : 1 ≤ S + 1)
        (fun s ↦ logExpLUT S M ((s : ℤ) + (Δ : ℤ)))
      have hrel2 := prod_Icc_insert_right (by omega : 1 ≤ S + 1)
        (fun s ↦ logExpLUT S M ((s : ℤ) + (Δ : ℤ)))
      have hper : logExpLUT S M (((S + 1 : ℕ) : ℤ) + (Δ : ℤ)) =
          (2 : ℝ) ^ (-(1 : ℤ)) * logExpLUT S M ((1 : ℤ) + (Δ : ℤ)) := by
        have hid : (((S + 1 : ℕ) : ℤ) + (Δ : ℤ)) = ((1 : ℤ) + (Δ : ℤ)) + (1 : ℤ) * (S : ℤ) := by
          push_cast; ring
        rw [hid, logExpLUT_add_mul]
      have hmul_eq : logExpLUT S M ((1 : ℤ) + (Δ : ℤ)) *
            ∏ s ∈ Finset.Icc 2 (S + 1), logExpLUT S M ((s : ℤ) + (Δ : ℤ)) =
          logExpLUT S M ((1 : ℤ) + (Δ : ℤ)) *
            ((2 : ℝ) ^ (-(1 : ℤ)) *
              ∏ s ∈ Finset.Icc 1 S, logExpLUT S M ((s : ℤ) + (Δ : ℤ))) := by
        calc logExpLUT S M ((1 : ℤ) + (Δ : ℤ)) *
              ∏ s ∈ Finset.Icc 2 (S + 1), logExpLUT S M ((s : ℤ) + (Δ : ℤ))
            = ∏ s ∈ Finset.Icc 1 (S + 1), logExpLUT S M ((s : ℤ) + (Δ : ℤ)) := hrel1.symm
          _ = (∏ s ∈ Finset.Icc 1 S, logExpLUT S M ((s : ℤ) + (Δ : ℤ))) *
                logExpLUT S M (((S + 1 : ℕ) : ℤ) + (Δ : ℤ)) := hrel2
          _ = (∏ s ∈ Finset.Icc 1 S, logExpLUT S M ((s : ℤ) + (Δ : ℤ))) *
                ((2 : ℝ) ^ (-(1 : ℤ)) * logExpLUT S M ((1 : ℤ) + (Δ : ℤ))) := by rw [hper]
          _ = logExpLUT S M ((1 : ℤ) + (Δ : ℤ)) *
                ((2 : ℝ) ^ (-(1 : ℤ)) *
                  ∏ s ∈ Finset.Icc 1 S, logExpLUT S M ((s : ℤ) + (Δ : ℤ))) := by ring
      have hcancel := mul_left_cancel₀ hf1_pos.ne' hmul_eq
      rw [hshift_prod, hcancel, ih, ← mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; push_cast; ring

/-- Universal logarithmic table sandwich: for all `S, M, n ≥ 1`,
`Lg⁻(n) ≤ S * log₂ n ≤ Lg⁺(n)` (so in particular `Lg⁻(n) ≤ ⌊S * log₂ n⌋₊`). -/
theorem lgMinus_le_mul_logb_le_lgPlus {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    (lgMinus S M n : ℝ) ≤ (S : ℝ) * Real.logb 2 n ∧
    (S : ℝ) * Real.logb 2 n ≤ (lgPlus S M n : ℝ) := by
  have hP_pos : 0 < ∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ) :=
    Finset.prod_pos fun s _ ↦ logExpLUT_pos hS hM (s : ℤ)
  have hcard : (Finset.Icc 1 S).card = S := by simp
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : (2 : ℝ) ^ lgMinus S M n ≤ (n : ℝ) ^ S := by
    have hprod_le : ∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ) ≤
        ∏ s ∈ Finset.Icc 1 S, ((n : ℝ) * logExpLUT S M ((s : ℤ) + (lgMinus S M n : ℤ))) := by
      refine Finset.prod_le_prod₀ (fun s _ ↦ logExpLUT_nonneg S M (s : ℤ)) fun s _ ↦ ?_
      exact (div_le_iff₀' hn_pos).mp (div_logExpLUT_le_of_lgMinus S M n (s : ℤ))
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, prod_Icc_logExpLUT_shift hS] at hprod_le
    have hmul : (1 : ℝ) ≤ (n : ℝ) ^ S * (2 : ℝ) ^ (-(lgMinus S M n : ℤ)) := by
      have h1 : 1 * (∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ)) ≤
          ((n : ℝ) ^ S * (2 : ℝ) ^ (-(lgMinus S M n : ℤ))) *
            ∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ) := by
        simpa only [one_mul, mul_assoc] using hprod_le
      exact le_of_mul_le_mul_right h1 hP_pos
    have hpow := mul_le_mul_of_nonneg_left hmul
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (lgMinus S M n : ℤ))
    rw [mul_one, mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, mul_one, zpow_natCast] at hpow
    exact hpow
  have hup : (n : ℝ) ^ S ≤ (2 : ℝ) ^ lgPlus S M n := by
    have hprod_le :
        ∏ s ∈ Finset.Icc 1 S, ((n : ℝ) * logExpLUT S M ((s : ℤ) + (lgPlus S M n : ℤ))) ≤
        ∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ) :=
      Finset.prod_le_prod₀ (fun s _ ↦ mul_nonneg hn_pos.le (logExpLUT_nonneg S M _)) fun s _ ↦ by
        simpa only [add_sub_cancel_right] using
          mul_logExpLUT_le_of_lgPlus S M n ((s : ℤ) + (lgPlus S M n : ℤ))
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, prod_Icc_logExpLUT_shift hS] at hprod_le
    have hmul : (n : ℝ) ^ S * (2 : ℝ) ^ (-(lgPlus S M n : ℤ)) ≤ 1 := by
      have h1 : ((n : ℝ) ^ S * (2 : ℝ) ^ (-(lgPlus S M n : ℤ))) *
            (∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ)) ≤
          1 * ∏ s ∈ Finset.Icc 1 S, logExpLUT S M (s : ℤ) := by
        simpa only [one_mul, mul_assoc] using hprod_le
      exact le_of_mul_le_mul_right h1 hP_pos
    have hpow := mul_le_mul_of_nonneg_right hmul
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (lgPlus S M n : ℤ))
    rw [one_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero, mul_one, zpow_natCast] at hpow
    exact hpow
  refine ⟨?_, ?_⟩
  · have h := Real.logb_le_logb_of_le htwo (by positivity) hlo
    rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one] at h
  · have h := Real.logb_le_logb_of_le htwo (by positivity) hup
    rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one] at h

private lemma sum_Icc_logb_eq_logb_factorial (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, Real.logb 2 (i : ℝ) = Real.logb 2 ((m.factorial : ℕ) : ℝ) := by
  induction m with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Nat.factorial_zero,
      Nat.cast_one, Real.logb_one]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.logb_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')]

private lemma sum_Icc_logb_choose (n₀ n₁ : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n₀ + n₁), Real.logb 2 (i : ℝ) -
      ∑ j ∈ Finset.Icc 1 n₀, Real.logb 2 (j : ℝ) -
      ∑ t ∈ Finset.Icc 1 n₁, Real.logb 2 (t : ℝ) =
    Real.logb 2 (((n₀ + n₁).choose n₁ : ℕ) : ℝ) := by
  rw [sum_Icc_logb_eq_logb_factorial, sum_Icc_logb_eq_logb_factorial,
    sum_Icc_logb_eq_logb_factorial]
  have hch : (n₀ + n₁).factorial = (n₀ + n₁).choose n₁ * n₀.factorial * n₁.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n₁ n₀)
    rw [Nat.add_sub_cancel] at h
    calc (n₀ + n₁).factorial = (n₀ + n₁).choose n₁ * n₁.factorial * n₀.factorial := h.symm
      _ = (n₀ + n₁).choose n₁ * n₀.factorial * n₁.factorial := by ring
  have hchR : ((n₀ + n₁).factorial : ℝ) =
      (((n₀ + n₁).choose n₁ : ℕ) : ℝ) * (n₀.factorial : ℝ) * (n₁.factorial : ℝ) := by
    exact_mod_cast hch
  have hc_pos : ((n₀ + n₁).choose n₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n₁ n₀)).ne'
  have h0_pos : (n₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n₀).ne'
  have h1_pos : (n₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n₁).ne'
  rw [hchR, Real.logb_mul (mul_ne_zero hc_pos h0_pos) h1_pos, Real.logb_mul hc_pos h0_pos]
  ring

private lemma mul_sum_Icc_logb_choose (S n₀ n₁ : ℕ) :
    (S : ℝ) * Real.logb 2 (((n₀ + n₁).choose n₁ : ℕ) : ℝ) =
      ∑ i ∈ Finset.Icc 1 (n₀ + n₁), (S : ℝ) * Real.logb 2 (i : ℝ) -
        ∑ j ∈ Finset.Icc 1 n₀, (S : ℝ) * Real.logb 2 (j : ℝ) -
        ∑ t ∈ Finset.Icc 1 n₁, (S : ℝ) * Real.logb 2 (t : ℝ) := by
  rw [← sum_Icc_logb_choose n₀ n₁, mul_sub, mul_sub,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

private lemma dyadic_shell_quantization_loss {S M N : ℕ} (hS : 0 < S) (hM : 0 < M)
    (hN4 : 4 ≤ N) :
    let δ : ℝ := (2 : ℝ) ^ (3 / (4 * (S : ℝ))) - (2 : ℝ) ^ (1 / (4 * (S : ℝ)))
    (δ / 32) * (N : ℝ) - (1 / 4 : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 N, ((S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ)) := by
  intro δ
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let r : ℕ := Nat.log 2 (N / 2)
  have hN2_pos : N / 2 ≠ 0 := by omega
  have hr_lo : N / 2 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N / 2)
  have hr_hi : 2 ^ r ≤ N / 2 := Nat.pow_log_le_self 2 hN2_pos
  have hNr_lo : (N : ℝ) / 4 < (2 : ℝ) ^ r := by
    have hN_lt : N < 4 * 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
      omega
    have hNR : (N : ℝ) < 4 * (2 : ℝ) ^ r := by exact_mod_cast hN_lt
    linarith
  have h2r_hi : 2 * 2 ^ r ≤ N := by omega
  let lo : ℕ := Nat.ceil ((2 : ℝ) ^ r * (2 : ℝ) ^ (1 / (4 * (S : ℝ))))
  let hi : ℕ := Nat.floor ((2 : ℝ) ^ r * (2 : ℝ) ^ (3 / (4 * (S : ℝ))))
  have hpowr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hpow1_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / (4 * (S : ℝ))) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)
  have hpow3_lt2 : (2 : ℝ) ^ (3 / (4 * (S : ℝ))) < 2 := by
    have hlt1 : 3 / (4 * (S : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show (1 : ℝ) ≤ S by exact_mod_cast hS]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt1
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 N := by
    intro i hi_mem
    rw [Finset.mem_Icc] at hi_mem ⊢
    have h1_le_lo : 1 ≤ lo := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (1 / (4 * (S : ℝ))) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_pow r 2 (by decide))
          hpow1_gt1.le
      exact Nat.ceil_pos.mpr (by positivity)
    have hhi_le_N : hi ≤ N := by
      have hhiR : (hi : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (3 / (4 * (S : ℝ))) :=
        Nat.floor_le (by positivity)
      have hlt2 : (hi : ℝ) < ((2 * 2 ^ r : ℕ) : ℝ) := by
        have hlt : (2 : ℝ) ^ r * (2 : ℝ) ^ (3 / (4 * (S : ℝ))) < (2 : ℝ) ^ r * 2 :=
          mul_lt_mul_of_pos_left hpow3_lt2 hpowr_pos
        push_cast; linarith
      have hhi_lt : hi < 2 * 2 ^ r := by exact_mod_cast hlt2
      omega
    omega
  have hterm_nonneg : ∀ i ∈ Finset.Icc 1 N,
      0 ≤ (S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ) := by
    intro i hi_mem
    have hi1 := (Finset.mem_Icc.mp hi_mem).1
    exact sub_nonneg.mpr (lgMinus_le_mul_logb_le_lgPlus hS hM hi1).1
  have hshell_ge : ∀ i ∈ Finset.Icc lo hi,
      (1 / 4 : ℝ) ≤ (S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ) := by
    intro i hi_mem
    have hi_Icc := Finset.mem_Icc.mp hi_mem
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hsub hi_mem)).1
    have hi_loR : (2 : ℝ) ^ r * (2 : ℝ) ^ (1 / (4 * (S : ℝ))) ≤ (i : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hi_Icc.1)
    have hi_hiR : (i : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (3 / (4 * (S : ℝ))) :=
      (Nat.cast_le.mpr hi_Icc.2).trans (Nat.floor_le (by positivity))
    have htwo : (1 : ℝ) < 2 := by norm_num
    have hlog_lo : (r : ℝ) + 1 / (4 * (S : ℝ)) ≤ Real.logb 2 (i : ℝ) := by
      have h := Real.logb_le_logb_of_le htwo (by positivity) hi_loR
      rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_rpow (by norm_num) htwo.ne', Real.logb_self_eq_one htwo, mul_one] at h
    have hlog_hi : Real.logb 2 (i : ℝ) ≤ (r : ℝ) + 3 / (4 * (S : ℝ)) := by
      have h := Real.logb_le_logb_of_le htwo (by exact_mod_cast hi1) hi_hiR
      rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_rpow (by norm_num) htwo.ne', Real.logb_self_eq_one htwo, mul_one] at h
    have hSlog_lo : ((S * r : ℕ) : ℝ) + 1 / 4 ≤ (S : ℝ) * Real.logb 2 (i : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_lo hS_pos.le
      have hid : (S : ℝ) * ((r : ℝ) + 1 / (4 * (S : ℝ))) = ((S * r : ℕ) : ℝ) + 1 / 4 := by
        push_cast; field_simp [hS_pos.ne']
      linarith
    have hSlog_hi : (S : ℝ) * Real.logb 2 (i : ℝ) ≤ ((S * r : ℕ) : ℝ) + 3 / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_hi hS_pos.le
      have hid : (S : ℝ) * ((r : ℝ) + 3 / (4 * (S : ℝ))) = ((S * r : ℕ) : ℝ) + 3 / 4 := by
        push_cast; field_simp [hS_pos.ne']
      linarith
    have hfloor : Nat.floor ((S : ℝ) * Real.logb 2 (i : ℝ)) = S * r := by
      have hnonneg : 0 ≤ (S : ℝ) * Real.logb 2 (i : ℝ) := by
        have hsr : (0 : ℝ) ≤ ((S * r : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact (Nat.floor_eq_iff hnonneg).mpr ⟨by linarith, by linarith⟩
    have hlg_le : (lgMinus S M i : ℝ) ≤ ((S * r : ℕ) : ℝ) := by
      have h1 := (lgMinus_le_mul_logb_le_lgPlus hS hM hi1).1
      have hle_nat : lgMinus S M i ≤ Nat.floor ((S : ℝ) * Real.logb 2 (i : ℝ)) := Nat.le_floor h1
      rw [hfloor] at hle_nat
      exact_mod_cast hle_nat
    linarith
  have hsum_sub :
      ∑ i ∈ Finset.Icc lo hi, ((S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 N, ((S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ hterm_nonneg i hi
  have hcard_ge : ((N : ℝ) / 4) * δ - 1 ≤ ((Finset.Icc lo hi).card : ℝ) := by
    have hlo_lt : (lo : ℝ) < (2 : ℝ) ^ r * (2 : ℝ) ^ (1 / (4 * (S : ℝ))) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hhi_gt : (2 : ℝ) ^ r * (2 : ℝ) ^ (3 / (4 * (S : ℝ))) < (hi : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcard_nat : (hi + 1 : ℕ) - lo = (Finset.Icc lo hi).card := by simp [Nat.card_Icc]
    have hdiff_le : (hi : ℝ) + 1 - (lo : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
      rw [← hcard_nat]
      rcases le_or_gt lo (hi + 1) with hle | hgt
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      · have hzero : hi + 1 - lo = 0 := Nat.sub_eq_zero_of_le hgt.le
        have hltR : (hi : ℝ) + 1 < (lo : ℝ) := by exact_mod_cast hgt
        rw [hzero, Nat.cast_zero]; linarith
    have hδ_pos : 0 ≤ δ := sub_nonneg.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    have hmulδ : ((N : ℝ) / 4) * δ ≤ (2 : ℝ) ^ r * δ :=
      mul_le_mul_of_nonneg_right hNr_lo.le hδ_pos
    have hδ_eq : (2 : ℝ) ^ r * δ =
        (2 : ℝ) ^ r * (2 : ℝ) ^ (3 / (4 * (S : ℝ))) -
          (2 : ℝ) ^ r * (2 : ℝ) ^ (1 / (4 * (S : ℝ))) := by
      dsimp only [δ]; ring
    linarith
  have hsum_lo : ((Finset.Icc lo hi).card : ℝ) * (1 / 4 : ℝ) ≤
      ∑ i ∈ Finset.Icc lo hi, ((S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ)) := by
    have hconst :
        ∑ _i ∈ Finset.Icc lo hi, (1 / 4 : ℝ) = ((Finset.Icc lo hi).card : ℝ) * (1 / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum hshell_ge
  linarith

/-- Non-asymptotic strict rate deficit for Log-CCDM (Section IV-C, line 831):
for any `S, M ≥ 1` and any `n₀ + n₁ ≥ 4`,
`logCCDMRate S M n₀ n₁ ≤ max 0 (H₂(n₁ / N) - (δ / (32 * S)) + 1 / (4 * S * N))`,
where `δ = 2 ^ (3 / (4 * S)) - 2 ^ (1 / (4 * S)) > 0`. -/
theorem logCCDMRate_le_sub_of_large {S M n₀ n₁ : ℕ} (hS : 0 < S) (hM : 0 < M)
    (hN4 : 4 ≤ n₀ + n₁) :
    let N : ℕ := n₀ + n₁
    let δ : ℝ := (2 : ℝ) ^ (3 / (4 * (S : ℝ))) - (2 : ℝ) ^ (1 / (4 * (S : ℝ)))
    logCCDMRate S M n₀ n₁ ≤
      max 0 (Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) -
        δ / (32 * (S : ℝ)) + 1 / (4 * (S : ℝ) * (N : ℝ))) := by
  intro N δ
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hSN_pos : (0 : ℝ) < (S : ℝ) * (N : ℝ) := mul_pos hS_pos hN_pos
  rw [logCCDMRate_def]
  rcases le_or_gt (logCCDMGamma S M n₀ n₁) 0 with hgam0 | hgam_pos
  · have hdiv0 : logCCDMGamma S M n₀ n₁ / (S : ℤ) ≤ 0 := by
      have hmul := Int.mul_ediv_add_emod (logCCDMGamma S M n₀ n₁) (S : ℤ)
      have hmod := Int.emod_nonneg (logCCDMGamma S M n₀ n₁) (by omega : (S : ℤ) ≠ 0)
      nlinarith
    have hk0 : logCCDMMaxK S M n₀ n₁ = 0 := by
      rw [logCCDMMaxK_def]
      exact Int.toNat_of_nonpos hdiv0
    rw [hk0, Nat.cast_zero, zero_div]
    exact le_max_left _ _
  · refine le_max_of_le_right ?_
    have hk_le : (logCCDMMaxK S M n₀ n₁ : ℝ) ≤ (logCCDMGamma S M n₀ n₁ : ℝ) / (S : ℝ) := by
      have hk_int : (logCCDMMaxK S M n₀ n₁ : ℤ) = logCCDMGamma S M n₀ n₁ / (S : ℤ) := by
        rw [logCCDMMaxK_def, Int.toNat_of_nonneg
          (Int.ediv_nonneg hgam_pos.le (Int.natCast_nonneg S))]
      have hdiv : ((logCCDMMaxK S M n₀ n₁ : ℤ) : ℝ) * (S : ℝ) ≤ (logCCDMGamma S M n₀ n₁ : ℝ) := by
        rw [hk_int]
        exact_mod_cast Int.ediv_mul_le (logCCDMGamma S M n₀ n₁) (Int.natCast_ne_zero.mpr hS.ne')
      rw [Int.cast_natCast] at hdiv
      exact (le_div_iff₀ hS_pos).mpr hdiv
    have hrate_le : (logCCDMMaxK S M n₀ n₁ : ℝ) / (N : ℝ) ≤
        (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) := by
      calc (logCCDMMaxK S M n₀ n₁ : ℝ) / (N : ℝ)
          ≤ ((logCCDMGamma S M n₀ n₁ : ℝ) / (S : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hk_le hN_pos.le
        _ = (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) := by
            rw [div_div]
    have hgam_le : (logCCDMGamma S M n₀ n₁ : ℝ) ≤
        (S : ℝ) * Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) -
          ∑ i ∈ Finset.Icc 1 N, ((S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ)) := by
      rw [logCCDMGamma_def]
      push_cast
      have h1 : ∑ j ∈ Finset.Icc 1 n₀, (S : ℝ) * Real.logb 2 (j : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 n₀, (lgPlus S M j : ℝ) :=
        Finset.sum_le_sum fun j hj ↦
          (lgMinus_le_mul_logb_le_lgPlus hS hM (Finset.mem_Icc.mp hj).1).2
      have h2 : ∑ t ∈ Finset.Icc 1 n₁, (S : ℝ) * Real.logb 2 (t : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 n₁, (lgPlus S M t : ℝ) :=
        Finset.sum_le_sum fun t ht ↦
          (lgMinus_le_mul_logb_le_lgPlus hS hM (Finset.mem_Icc.mp ht).1).2
      have hS_ch := mul_sum_Icc_logb_choose S n₀ n₁
      have hsum_sub : ∑ i ∈ Finset.Icc 1 N, ((S : ℝ) * Real.logb 2 (i : ℝ) - (lgMinus S M i : ℝ)) =
          ∑ i ∈ Finset.Icc 1 N, (S : ℝ) * Real.logb 2 (i : ℝ) -
            ∑ i ∈ Finset.Icc 1 N, (lgMinus S M i : ℝ) :=
        Finset.sum_sub_distrib _ _
      linarith
    have hloss := dyadic_shell_quantization_loss (M := M) hS hM hN4
    have hsphere : TauCeti.hammingSphereVolume 2 N n₁ = N.choose n₁ := by
      simp [TauCeti.hammingSphereVolume_def]
    have hup := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) le_rfl (by omega)
      (by omega : n₁ ≤ N)
    rw [hsphere] at hup
    have hlog_ch : Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) ≤
        (N : ℝ) * Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega : n₁ ≤ N))) hup
      rwa [Nat.cast_ofNat, Real.logb_rpow (by norm_num) (by norm_num)] at h
    have hgam_bound : (logCCDMGamma S M n₀ n₁ : ℝ) ≤
        (S : ℝ) * (N : ℝ) * Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) -
          ((δ / 32) * (N : ℝ) - 1 / 4) := by
      nlinarith
    have hdiv_bound : (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) ≤
        Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) -
          δ / (32 * (S : ℝ)) + 1 / (4 * (S : ℝ) * (N : ℝ)) := by
      rw [div_le_iff₀ hSN_pos]
      have hid : (Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) -
          δ / (32 * (S : ℝ)) + 1 / (4 * (S : ℝ) * (N : ℝ))) * ((S : ℝ) * (N : ℝ)) =
          (S : ℝ) * (N : ℝ) * Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) -
            ((δ / 32) * (N : ℝ) - 1 / 4) := by
        field_simp [hS_pos.ne', hN_pos.ne']
        ring
      linarith
    exact hrate_le.trans hdiv_bound

/-- Suboptimality of Log-CCDM (Section IV-C, line 831): for any fixed LUT parameters `S, M ≥ 1`,
any interior target probability `p ∈ (0, 1)`, and any composition sequence `m N ≤ N` with
`(m N : ℝ) / N → p`, the Log-CCDM rate `logCCDMRate S M (N - m N) (m N)` does NOT converge to the
binary entropy `H₂(p)`. -/
theorem not_tendsto_logCCDMRate_binEntropy {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_lim : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (nhds p)) :
    ¬ Tendsto (fun N : ℕ ↦ logCCDMRate S M (N - m N) (m N)) atTop
        (nhds (Real.qaryEntropyBase 2 p)) := by
  intro hconv
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let δ : ℝ := (2 : ℝ) ^ (3 / (4 * (S : ℝ))) - (2 : ℝ) ^ (1 / (4 * (S : ℝ)))
  have hδ_pos : 0 < δ := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_lt_div_of_pos_right (by norm_num) (by positivity)))
  have hHp_pos : 0 < Real.qaryEntropyBase 2 p := Real.qaryEntropyBase_pos le_rfl hp0 hp1
  let L : ℝ := max 0 (Real.qaryEntropyBase 2 p - δ / (32 * (S : ℝ)))
  have hL_lt : L < Real.qaryEntropyBase 2 p := by
    refine max_lt hHp_pos ?_
    have : 0 < δ / (32 * (S : ℝ)) := by positivity
    linarith
  have hH_tend : Tendsto (fun N : ℕ ↦ Real.qaryEntropyBase 2 ((m N : ℝ) / (N : ℝ)) -
      δ / (32 * (S : ℝ)) + 1 / (4 * (S : ℝ) * (N : ℝ))) atTop
      (nhds (Real.qaryEntropyBase 2 p - δ / (32 * (S : ℝ)))) := by
    have h1 := ((Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp hm_lim).sub
      (tendsto_const_nhds (x := δ / (32 * (S : ℝ))))
    have h2 : Tendsto (fun N : ℕ ↦ 1 / (4 * (S : ℝ) * (N : ℝ))) atTop (nhds 0) := by
      have hmul' : Tendsto (fun N : ℕ ↦ 4 * (S : ℝ) * (N : ℝ)) atTop atTop :=
        (tendsto_const_nhds (x := 4 * (S : ℝ))).pos_mul_atTop (by positivity)
          tendsto_natCast_atTop_atTop
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hmul'
    dsimp only [Function.comp_def] at h1
    simpa only [add_zero] using h1.add h2
  have hmax_tend : Tendsto (fun N : ℕ ↦ max 0 (Real.qaryEntropyBase 2 ((m N : ℝ) / (N : ℝ)) -
      δ / (32 * (S : ℝ)) + 1 / (4 * (S : ℝ) * (N : ℝ)))) atTop (nhds L) :=
    (tendsto_const_nhds (x := (0 : ℝ))).max hH_tend
  have hle_ev : ∀ᶠ N in atTop,
      logCCDMRate S M (N - m N) (m N) ≤
        max 0 (Real.qaryEntropyBase 2 ((m N : ℝ) / (N : ℝ)) -
          δ / (32 * (S : ℝ)) + 1 / (4 * (S : ℝ) * (N : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 4, hm_le] with N hN4 hm
    have hsum : N - m N + m N = N := Nat.sub_add_cancel hm
    have hsub := logCCDMRate_le_sub_of_large (S := S) (M := M) (n₀ := N - m N) (n₁ := m N)
      hS hM (by omega)
    simpa only [hsum] using hsub
  have hlim_le : Real.qaryEntropyBase 2 p ≤ L := le_of_tendsto_of_tendsto hconv hmax_tend hle_ev
  linarith

end LogCCDMSuboptimality

section LogCCDMRateRecovery

/-- Quantitative two-sided approximation of the dyadic exponential lookup table:
`M * 2 ^ (-s / S) ≤ logExpLUT S M s ≤ (1 + 2 / M) * (M * 2 ^ (-s / S))` for all `S, M ≥ 1` and
`s : ℤ`. -/
theorem logExpLUT_sandwich {S M : ℕ} (hS : 0 < S) (hM : 0 < M) (s : ℤ) :
    (M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)) ≤ logExpLUT S M s ∧
    logExpLUT S M s ≤ (1 + 2 / (M : ℝ)) * ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ))) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc hS s
  set r : ℤ := (s - 1) % (S : ℤ) + 1
  set d : ℤ := (s - 1) / (S : ℤ)
  have hlut : logExpLUT S M s =
      (Nat.ceil ((M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ))) : ℝ) * (2 : ℝ) ^ (-d) :=
    logExpLUT_eq_of_decomp hS hM hr1 hrS hrs
  set x : ℝ := (M : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ))
  have hx_pos : 0 < x := by positivity
  have hexp : -(s : ℝ) / (S : ℝ) = -(r : ℝ) / (S : ℝ) + ((-d : ℤ) : ℝ) := by
    have hsR : (r : ℝ) + (d : ℝ) * (S : ℝ) = (s : ℝ) := by exact_mod_cast hrs
    push_cast
    field_simp [hS_pos.ne']
    linarith
  have hpow_eq : (M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)) = x * (2 : ℝ) ^ (-d) := by
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast, mul_assoc]
  have hd_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-d) := by positivity
  rw [hlut, hpow_eq]
  refine ⟨mul_le_mul_of_nonneg_right (Nat.le_ceil x) hd_nonneg, ?_⟩
  have hrS_R : (r : ℝ) ≤ (S : ℝ) := by exact_mod_cast hrS
  have hexp_ge : (-1 : ℝ) ≤ -(r : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hS_pos]
    linarith
  have hpow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℝ) / (S : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    rwa [Real.rpow_neg_one, ← one_div] at h
  have hx_ge : (M : ℝ) / 2 ≤ x := by
    have h := mul_le_mul_of_nonneg_left hpow_ge hM_pos.le
    linarith
  have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hceil_le : (Nat.ceil x : ℝ) ≤ (1 + 2 / (M : ℝ)) * x := by
    have h1 : (1 : ℝ) ≤ (2 / (M : ℝ)) * x := by
      have h := mul_le_mul_of_nonneg_left hx_ge (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))
      have hid : (2 / (M : ℝ)) * ((M : ℝ) / 2) = 1 := by field_simp [hM_pos.ne']
      linarith
    linarith
  calc (Nat.ceil x : ℝ) * (2 : ℝ) ^ (-d)
      ≤ ((1 + 2 / (M : ℝ)) * x) * (2 : ℝ) ^ (-d) := mul_le_mul_of_nonneg_right hceil_le hd_nonneg
    _ = (1 + 2 / (M : ℝ)) * (x * (2 : ℝ) ^ (-d)) := by ring

/-- Quantitative upper bound on the positive logarithm lookup table `Lg⁺(n)`:
`Lg⁺(n) ≤ S * log₂ n + S * log₂ (1 + 2 / M) + 1` for all `S, M, n ≥ 1`. -/
theorem lgPlus_le_mul_logb_add {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    (lgPlus S M n : ℝ) ≤
      (S : ℝ) * Real.logb 2 n + (S : ℝ) * Real.logb 2 (1 + 2 / (M : ℝ)) + 1 := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := 1 + 2 / (M : ℝ)
  have hc_ge1 : (1 : ℝ) ≤ c := by
    dsimp only [c]; linarith [show (0 : ℝ) ≤ 2 / (M : ℝ) by positivity]
  have hc_pos : 0 < c := by linarith
  have hnc_ge1 : (1 : ℝ) ≤ (n : ℝ) * c :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hc_ge1
  have hlog_nonneg : 0 ≤ (S : ℝ) * Real.logb 2 ((n : ℝ) * c) :=
    mul_nonneg hS_pos.le (Real.logb_nonneg (by norm_num) hnc_ge1)
  let K : ℕ := Nat.ceil ((S : ℝ) * Real.logb 2 ((n : ℝ) * c))
  have hK_ge : (S : ℝ) * Real.logb 2 ((n : ℝ) * c) ≤ (K : ℝ) := Nat.le_ceil _
  have hlg_le : lgPlus S M n ≤ K := by
    refine lgPlus_le_of_forall hS hM hn fun s _ ↦ ?_
    have hlo := (logExpLUT_sandwich hS hM (s : ℤ)).1
    have hhi := (logExpLUT_sandwich hS hM ((s : ℤ) + (K : ℤ))).2
    have hsplit : (2 : ℝ) ^ (-(((s : ℤ) + (K : ℤ) : ℤ) : ℝ) / (S : ℝ)) =
        (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ)) := by
      have hid : -(((s : ℤ) + (K : ℤ) : ℤ) : ℝ) / (S : ℝ) =
          -(s : ℝ) / (S : ℝ) + -(K : ℝ) / (S : ℝ) := by
        push_cast; ring
      rw [hid, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hfac_le : (n : ℝ) * c * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ)) ≤ 1 := by
      have hlog_le : Real.logb 2 ((n : ℝ) * c) ≤ (K : ℝ) / (S : ℝ) :=
        (le_div_iff₀ hS_pos).mpr (by linarith)
      have hnc_eq : (n : ℝ) * c = (2 : ℝ) ^ Real.logb 2 ((n : ℝ) * c) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      rw [hnc_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp_le : Real.logb 2 ((n : ℝ) * c) + -(K : ℝ) / (S : ℝ) ≤ 0 := by
        rw [neg_div]; linarith
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hbase_pos : (0 : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)) := by positivity
    calc (n : ℝ) * logExpLUT S M ((s : ℤ) + (K : ℤ))
        ≤ (n : ℝ) * (c * ((M : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (K : ℤ) : ℤ) : ℝ) / (S : ℝ)))) :=
          mul_le_mul_of_nonneg_left hhi hn_pos.le
      _ = ((n : ℝ) * c * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ))) *
            ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ))) := by
          rw [hsplit]; ring
      _ ≤ 1 * ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ))) :=
          mul_le_mul_of_nonneg_right hfac_le hbase_pos
      _ ≤ logExpLUT S M (s : ℤ) := by rwa [one_mul]
  have hlg_leR : (lgPlus S M n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlg_le
  have hK_lt : (K : ℝ) < (S : ℝ) * Real.logb 2 ((n : ℝ) * c) + 1 :=
    Nat.ceil_lt_add_one hlog_nonneg
  rw [Real.logb_mul hn_pos.ne' hc_pos.ne'] at hK_lt
  linarith

/-- Quantitative lower bound on the negative logarithm lookup table `Lg⁻(n)`:
`S * log₂ n - S * log₂ (1 + 2 / M) - 1 ≤ Lg⁻(n)` for all `S, M, n ≥ 1`. -/
theorem mul_logb_sub_le_lgMinus {S M n : ℕ} (hS : 0 < S) (hM : 0 < M) (hn : 0 < n) :
    (S : ℝ) * Real.logb 2 n - (S : ℝ) * Real.logb 2 (1 + 2 / (M : ℝ)) - 1 ≤
      (lgMinus S M n : ℝ) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := 1 + 2 / (M : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlog_eq : (S : ℝ) * Real.logb 2 ((n : ℝ) / c) =
      (S : ℝ) * Real.logb 2 (n : ℝ) - (S : ℝ) * Real.logb 2 c := by
    rw [Real.logb_div hn_pos.ne' hc_pos.ne', mul_sub]
  rcases le_or_gt 0 ((S : ℝ) * Real.logb 2 ((n : ℝ) / c)) with hnonneg | hneg
  · let K : ℕ := Nat.floor ((S : ℝ) * Real.logb 2 ((n : ℝ) / c))
    have hK_le : (K : ℝ) ≤ (S : ℝ) * Real.logb 2 ((n : ℝ) / c) := Nat.floor_le hnonneg
    have hK_gt : (S : ℝ) * Real.logb 2 ((n : ℝ) / c) - 1 < (K : ℝ) := by
      linarith [Nat.lt_floor_add_one ((S : ℝ) * Real.logb 2 ((n : ℝ) / c))]
    have hK_le_lg : K ≤ lgMinus S M n := by
      refine le_lgMinus_of_forall hS hM hn fun s _ ↦ ?_
      have hhi := (logExpLUT_sandwich hS hM (s : ℤ)).2
      have hlo := (logExpLUT_sandwich hS hM ((s : ℤ) + (K : ℤ))).1
      have hsplit : (2 : ℝ) ^ (-(((s : ℤ) + (K : ℤ) : ℤ) : ℝ) / (S : ℝ)) =
          (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ)) := by
        have hid : -(((s : ℤ) + (K : ℤ) : ℤ) : ℝ) / (S : ℝ) =
            -(s : ℝ) / (S : ℝ) + -(K : ℝ) / (S : ℝ) := by
          push_cast; ring
        rw [hid, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hfac_ge : (1 : ℝ) ≤ ((n : ℝ) / c) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ)) := by
        have hK_div : (K : ℝ) / (S : ℝ) ≤ Real.logb 2 ((n : ℝ) / c) :=
          (div_le_iff₀ hS_pos).mpr (by linarith)
        have hnc_eq : (n : ℝ) / c = (2 : ℝ) ^ Real.logb 2 ((n : ℝ) / c) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        rw [hnc_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hexp_ge : 0 ≤ Real.logb 2 ((n : ℝ) / c) + -(K : ℝ) / (S : ℝ) := by
          rw [neg_div]; linarith
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
      have hc_le : c ≤ (n : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hfac_ge hc_pos.le
        have hid : c * (((n : ℝ) / c) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ))) =
            (n : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ)) := by
          field_simp [hc_pos.ne']
        linarith
      have hbase_pos : (0 : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ)) := by positivity
      calc logExpLUT S M (s : ℤ)
          ≤ c * ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ))) := hhi
        _ ≤ ((n : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (S : ℝ))) *
              ((M : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (S : ℝ))) :=
            mul_le_mul_of_nonneg_right hc_le hbase_pos
        _ = (n : ℝ) * ((M : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (K : ℤ) : ℤ) : ℝ) / (S : ℝ))) := by
            rw [hsplit]; ring
        _ ≤ (n : ℝ) * logExpLUT S M ((s : ℤ) + (K : ℤ)) :=
            mul_le_mul_of_nonneg_left hlo hn_pos.le
    have hK_le_lgR : (K : ℝ) ≤ (lgMinus S M n : ℝ) := by exact_mod_cast hK_le_lg
    linarith
  · have hlg_nonneg : (0 : ℝ) ≤ (lgMinus S M n : ℝ) := Nat.cast_nonneg _
    linarith

/-- Universal entropy upper bound for Log-CCDM: for all `S, M ≥ 1` and `n₀ + n₁ ≥ 1`,
`logCCDMRate S M n₀ n₁ ≤ H₂(n₁ / (n₀ + n₁))`. -/
theorem logCCDMRate_le_binEntropy {S M n₀ n₁ : ℕ} (hS : 0 < S) (hM : 0 < M)
    (hN : 1 ≤ n₀ + n₁) :
    logCCDMRate S M n₀ n₁ ≤ Real.qaryEntropyBase 2 ((n₁ : ℝ) / ((n₀ + n₁ : ℕ) : ℝ)) := by
  let N : ℕ := n₀ + n₁
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hSN_pos : (0 : ℝ) < (S : ℝ) * (N : ℝ) := mul_pos hS_pos hN_pos
  have hsphere : TauCeti.hammingSphereVolume 2 N n₁ = N.choose n₁ := by
    simp [TauCeti.hammingSphereVolume_def]
  have hup := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) le_rfl hN
    (Nat.le_add_left n₁ n₀)
  rw [hsphere] at hup
  have hch_ge1 : (1 : ℝ) ≤ ((N.choose n₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left n₁ n₀)
  have hlog_ch : Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) ≤
      (N : ℝ) * Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hup
    rwa [Nat.cast_ofNat, Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hlog_nonneg : 0 ≤ Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) hch_ge1
  have hH_nonneg : 0 ≤ Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) := by nlinarith
  rw [logCCDMRate_def]
  rcases le_or_gt (logCCDMGamma S M n₀ n₁) 0 with hgam0 | hgam_pos
  · have hdiv0 : logCCDMGamma S M n₀ n₁ / (S : ℤ) ≤ 0 := by
      have hmul := Int.mul_ediv_add_emod (logCCDMGamma S M n₀ n₁) (S : ℤ)
      have hmod := Int.emod_nonneg (logCCDMGamma S M n₀ n₁) (by omega : (S : ℤ) ≠ 0)
      nlinarith
    have hk0 : logCCDMMaxK S M n₀ n₁ = 0 := by
      rw [logCCDMMaxK_def]
      exact Int.toNat_of_nonpos hdiv0
    rw [hk0, Nat.cast_zero, zero_div]
    exact hH_nonneg
  · have hk_le : (logCCDMMaxK S M n₀ n₁ : ℝ) ≤ (logCCDMGamma S M n₀ n₁ : ℝ) / (S : ℝ) := by
      have hk_int : (logCCDMMaxK S M n₀ n₁ : ℤ) = logCCDMGamma S M n₀ n₁ / (S : ℤ) := by
        rw [logCCDMMaxK_def, Int.toNat_of_nonneg
          (Int.ediv_nonneg hgam_pos.le (Int.natCast_nonneg S))]
      have hdiv : ((logCCDMMaxK S M n₀ n₁ : ℤ) : ℝ) * (S : ℝ) ≤ (logCCDMGamma S M n₀ n₁ : ℝ) := by
        rw [hk_int]
        exact_mod_cast Int.ediv_mul_le (logCCDMGamma S M n₀ n₁) (Int.natCast_ne_zero.mpr hS.ne')
      rw [Int.cast_natCast] at hdiv
      exact (le_div_iff₀ hS_pos).mpr hdiv
    have hgam_le : (logCCDMGamma S M n₀ n₁ : ℝ) ≤
        (S : ℝ) * Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) := by
      rw [logCCDMGamma_def]
      push_cast
      have h0 : ∑ i ∈ Finset.Icc 1 N, (lgMinus S M i : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 N, (S : ℝ) * Real.logb 2 (i : ℝ) :=
        Finset.sum_le_sum fun i hi ↦
          (lgMinus_le_mul_logb_le_lgPlus hS hM (Finset.mem_Icc.mp hi).1).1
      have h1 : ∑ j ∈ Finset.Icc 1 n₀, (S : ℝ) * Real.logb 2 (j : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 n₀, (lgPlus S M j : ℝ) :=
        Finset.sum_le_sum fun j hj ↦
          (lgMinus_le_mul_logb_le_lgPlus hS hM (Finset.mem_Icc.mp hj).1).2
      have h2 : ∑ t ∈ Finset.Icc 1 n₁, (S : ℝ) * Real.logb 2 (t : ℝ) ≤
          ∑ t ∈ Finset.Icc 1 n₁, (lgPlus S M t : ℝ) :=
        Finset.sum_le_sum fun t ht ↦
          (lgMinus_le_mul_logb_le_lgPlus hS hM (Finset.mem_Icc.mp ht).1).2
      have hS_ch := mul_sum_Icc_logb_choose S n₀ n₁
      linarith
    have hrate_le : (logCCDMMaxK S M n₀ n₁ : ℝ) / (N : ℝ) ≤
        (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) := by
      calc (logCCDMMaxK S M n₀ n₁ : ℝ) / (N : ℝ)
          ≤ ((logCCDMGamma S M n₀ n₁ : ℝ) / (S : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hk_le hN_pos.le
        _ = (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) := by rw [div_div]
    have hdiv_le : (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) ≤
        Real.qaryEntropyBase 2 ((n₁ : ℝ) / (N : ℝ)) := by
      rw [div_le_iff₀ hSN_pos]
      nlinarith
    exact hrate_le.trans hdiv_le

/-- Finite-length quantitative lower bound on the Log-CCDM matching rate in terms of the
combinatorial log-cardinality `log₂ (N choose n₁) / N` and LUT precision parameters `(S, M)`. -/
theorem logCCDMRate_ge_sub {S M n₀ n₁ : ℕ} (hS : 0 < S) (hM : 0 < M) (hN : 1 ≤ n₀ + n₁) :
    Real.logb 2 (((n₀ + n₁).choose n₁ : ℕ) : ℝ) / ((n₀ + n₁ : ℕ) : ℝ) -
      2 * Real.logb 2 (1 + 2 / (M : ℝ)) - 2 / (S : ℝ) - 1 / ((n₀ + n₁ : ℕ) : ℝ) ≤
      logCCDMRate S M n₀ n₁ := by
  let N : ℕ := n₀ + n₁
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hSN_pos : (0 : ℝ) < (S : ℝ) * (N : ℝ) := mul_pos hS_pos hN_pos
  set L : ℝ := Real.logb 2 (1 + 2 / (M : ℝ))
  have h0 : ∑ i ∈ Finset.Icc 1 N, ((S : ℝ) * Real.logb 2 (i : ℝ) - (S : ℝ) * L - 1) ≤
      ∑ i ∈ Finset.Icc 1 N, (lgMinus S M i : ℝ) :=
    Finset.sum_le_sum fun i hi ↦
      mul_logb_sub_le_lgMinus hS hM (Finset.mem_Icc.mp hi).1
  have h1 : ∑ j ∈ Finset.Icc 1 n₀, (lgPlus S M j : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 n₀, ((S : ℝ) * Real.logb 2 (j : ℝ) + (S : ℝ) * L + 1) :=
    Finset.sum_le_sum fun j hj ↦
      lgPlus_le_mul_logb_add hS hM (Finset.mem_Icc.mp hj).1
  have h2 : ∑ t ∈ Finset.Icc 1 n₁, (lgPlus S M t : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 n₁, ((S : ℝ) * Real.logb 2 (t : ℝ) + (S : ℝ) * L + 1) :=
    Finset.sum_le_sum fun t ht ↦
      lgPlus_le_mul_logb_add hS hM (Finset.mem_Icc.mp ht).1
  have hsum0 : ∑ i ∈ Finset.Icc 1 N, ((S : ℝ) * Real.logb 2 (i : ℝ) - (S : ℝ) * L - 1) =
      (∑ i ∈ Finset.Icc 1 N, (S : ℝ) * Real.logb 2 (i : ℝ)) -
        (N : ℝ) * ((S : ℝ) * L + 1) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    ring
  have hsum1 : ∑ j ∈ Finset.Icc 1 n₀, ((S : ℝ) * Real.logb 2 (j : ℝ) + (S : ℝ) * L + 1) =
      (∑ j ∈ Finset.Icc 1 n₀, (S : ℝ) * Real.logb 2 (j : ℝ)) +
        (n₀ : ℝ) * ((S : ℝ) * L + 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    ring
  have hsum2 : ∑ t ∈ Finset.Icc 1 n₁, ((S : ℝ) * Real.logb 2 (t : ℝ) + (S : ℝ) * L + 1) =
      (∑ t ∈ Finset.Icc 1 n₁, (S : ℝ) * Real.logb 2 (t : ℝ)) +
        (n₁ : ℝ) * ((S : ℝ) * L + 1) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    ring
  have hS_ch := mul_sum_Icc_logb_choose S n₀ n₁
  have hN_cast : (N : ℝ) = (n₀ : ℝ) + (n₁ : ℝ) := by dsimp only [N]; push_cast; ring
  have hmul_N : (N : ℝ) * ((S : ℝ) * L + 1) =
      (n₀ : ℝ) * ((S : ℝ) * L + 1) + (n₁ : ℝ) * ((S : ℝ) * L + 1) := by
    rw [hN_cast]; ring
  have hgam_ge : (S : ℝ) * Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) -
      2 * (N : ℝ) * ((S : ℝ) * L + 1) ≤ (logCCDMGamma S M n₀ n₁ : ℝ) := by
    rw [logCCDMGamma_def]
    push_cast
    dsimp only [N] at h0 hsum0 hS_ch hmul_N ⊢
    linarith
  have hk_ge : (logCCDMGamma S M n₀ n₁ : ℝ) / (S : ℝ) - 1 ≤ (logCCDMMaxK S M n₀ n₁ : ℝ) := by
    have hdiv_lt : logCCDMGamma S M n₀ n₁ <
        (S : ℤ) * (logCCDMGamma S M n₀ n₁ / (S : ℤ)) + (S : ℤ) := by
      have hmul := Int.mul_ediv_add_emod (logCCDMGamma S M n₀ n₁) (S : ℤ)
      have hmod := Int.emod_lt_of_pos (logCCDMGamma S M n₀ n₁) (Int.natCast_pos.mpr hS)
      linarith
    have hdiv_leR : (logCCDMGamma S M n₀ n₁ : ℝ) ≤
        (S : ℝ) * ((logCCDMGamma S M n₀ n₁ / (S : ℤ) : ℤ) : ℝ) + (S : ℝ) := by
      exact_mod_cast hdiv_lt.le
    have htoNat : ((logCCDMGamma S M n₀ n₁ / (S : ℤ) : ℤ) : ℝ) ≤
        (logCCDMMaxK S M n₀ n₁ : ℝ) := by
      rw [logCCDMMaxK_def]
      exact_mod_cast Int.self_le_toNat (logCCDMGamma S M n₀ n₁ / (S : ℤ))
    have hstep : (logCCDMGamma S M n₀ n₁ : ℝ) / (S : ℝ) - 1 ≤
        ((logCCDMGamma S M n₀ n₁ / (S : ℤ) : ℤ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hS_pos]
      linarith
    exact hstep.trans htoNat
  rw [logCCDMRate_def]
  have hrate_ge : (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) - 1 / (N : ℝ) ≤
      (logCCDMMaxK S M n₀ n₁ : ℝ) / (N : ℝ) := by
    have h := div_le_div_of_nonneg_right hk_ge hN_pos.le
    rwa [sub_div, div_div] at h
  have hdiv_ge : Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) / (N : ℝ) - 2 * L - 2 / (S : ℝ) ≤
      (logCCDMGamma S M n₀ n₁ : ℝ) / ((S : ℝ) * (N : ℝ)) := by
    rw [le_div_iff₀ hSN_pos]
    have hid : (Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) / (N : ℝ) - 2 * L - 2 / (S : ℝ)) *
        ((S : ℝ) * (N : ℝ)) =
        (S : ℝ) * Real.logb 2 ((N.choose n₁ : ℕ) : ℝ) - 2 * (N : ℝ) * ((S : ℝ) * L + 1) := by
      field_simp [hS_pos.ne', hN_pos.ne']
      ring
    linarith
  linarith

/-- Finite-length comparison between FP-CCDM and Log-CCDM rates: for any `S, M ≥ 1` and
`n₀ + n₁ ≥ 1`, the Log-CCDM rate stays within `2 * log₂(1 + 2 / M) + 2 / S + 1 / N` of the
full-precision CCDM rate `fpCCDMRate (n₀ + n₁) n₁`. -/
theorem fpCCDMRate_sub_le_logCCDMRate {S M n₀ n₁ : ℕ} (hS : 0 < S) (hM : 0 < M)
    (hN : 1 ≤ n₀ + n₁) :
    fpCCDMRate (n₀ + n₁) n₁ - 2 * Real.logb 2 (1 + 2 / (M : ℝ)) - 2 / (S : ℝ) -
      1 / ((n₀ + n₁ : ℕ) : ℝ) ≤ logCCDMRate S M n₀ n₁ := by
  have hN_pos : (0 : ℝ) < ((n₀ + n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hch_ge1 : (1 : ℝ) ≤ (((n₀ + n₁).choose n₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left n₁ n₀)
  have hfp_le : fpCCDMRate (n₀ + n₁) n₁ ≤
      Real.logb 2 (((n₀ + n₁).choose n₁ : ℕ) : ℝ) / ((n₀ + n₁ : ℕ) : ℝ) := by
    rw [fpCCDMRate_def, fpCCDMMaxK_def]
    exact div_le_div_of_nonneg_right
      (Nat.floor_le (Real.logb_nonneg (by norm_num) hch_ge1)) hN_pos.le
  linarith [logCCDMRate_ge_sub hS hM hN]

/-- Arbitrarily close recovery of binary entropy by Log-CCDM: for any binary composition sequence
with `(m N : ℝ) / N → p` and any tolerance `ε > 0`, choosing sufficiently large LUT parameters
`S ≥ S₀` and `M ≥ M₀` makes `|logCCDMRate S M (N - m N) (m N) - H₂(p)| < ε` for all sufficiently
large blocklengths `N`. -/
theorem logCCDMRate_approx_binEntropy {m : ℕ → ℕ} {p : ℝ}
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_lim : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (nhds p)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ S₀ M₀ : ℕ, 0 < S₀ ∧ 0 < M₀ ∧
        ∀ S ≥ S₀, ∀ M ≥ M₀,
          ∀ᶠ N in atTop, |logCCDMRate S M (N - m N) (m N) - Real.qaryEntropyBase 2 p| < ε := by
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let S₀ : ℕ := Nat.floor (8 / ε) + 1
  let M₀ : ℕ := Nat.floor (16 / (ε * Real.log 2)) + 1
  refine ⟨S₀, M₀, Nat.succ_pos _, Nat.succ_pos _, fun S hS M hM ↦ ?_⟩
  have hS_pos : 0 < S := lt_of_lt_of_le (Nat.succ_pos _) hS
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.succ_pos _) hM
  have hS_posR : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hS_bound : 2 / (S : ℝ) < ε / 4 := by
    have hS_gt : 8 / ε < (S : ℝ) := by
      have h1 : 8 / ε < (S₀ : ℝ) := by
        dsimp only [S₀]; push_cast; exact Nat.lt_floor_add_one (8 / ε)
      have h2 : (S₀ : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      linarith
    have hmul : 8 < ε * (S : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hS_gt
      linarith
    rw [div_lt_div_iff₀ hS_posR (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hM_bound : 2 * Real.logb 2 (1 + 2 / (M : ℝ)) < ε / 4 := by
    have hM_gt : 16 / (ε * Real.log 2) < (M : ℝ) := by
      have h1 : 16 / (ε * Real.log 2) < (M₀ : ℝ) := by
        dsimp only [M₀]; push_cast; exact Nat.lt_floor_add_one (16 / (ε * Real.log 2))
      have h2 : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hlog_le : Real.log (1 + 2 / (M : ℝ)) ≤ 2 / (M : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / (M : ℝ))
      linarith
    have hlogb_le : 2 * Real.logb 2 (1 + 2 / (M : ℝ)) ≤ 4 / ((M : ℝ) * Real.log 2) := by
      rw [Real.logb]
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog2_pos.le
      have hid : 2 * (2 / (M : ℝ) / Real.log 2) = 4 / ((M : ℝ) * Real.log 2) := by
        field_simp [hM_posR.ne', hlog2_pos.ne']
        ring
      linarith
    have hlt : 4 / ((M : ℝ) * Real.log 2) < ε / 4 := by
      have hmul : 16 < (M : ℝ) * (ε * Real.log 2) := (div_lt_iff₀ (mul_pos hε hlog2_pos)).mp hM_gt
      rw [div_lt_div_iff₀ (mul_pos hM_posR hlog2_pos) (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hfp_ev : ∀ᶠ N in atTop,
      |fpCCDMRate N (m N) - Real.qaryEntropyBase 2 p| < ε / 4 := by
    have h := (tendsto_fpCCDMRate_binEntropy hm_le hm_lim).eventually
      (Metric.ball_mem_nhds (Real.qaryEntropyBase 2 p) (by positivity : 0 < ε / 4))
    filter_upwards [h] with N hN
    simpa only [Metric.mem_ball, Real.dist_eq] using hN
  have hH_ev : ∀ᶠ N in atTop,
      |Real.qaryEntropyBase 2 ((m N : ℝ) / (N : ℝ)) - Real.qaryEntropyBase 2 p| < ε := by
    have h := ((Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp hm_lim).eventually
      (Metric.ball_mem_nhds (Real.qaryEntropyBase 2 p) hε)
    filter_upwards [h] with N hN
    simpa only [Function.comp_def, Metric.mem_ball, Real.dist_eq] using hN
  have hinv_ev : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / (N : ℝ) < ε / 4 := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    exact h
  filter_upwards [Filter.eventually_ge_atTop 1, hm_le, hfp_ev, hH_ev, hinv_ev]
    with N hN1 hm hfp hH hinv
  have hsum : N - m N + m N = N := Nat.sub_add_cancel hm
  have hlo := fpCCDMRate_sub_le_logCCDMRate (S := S) (M := M) (n₀ := N - m N) (n₁ := m N)
    hS_pos hM_pos (by omega)
  have hhi := logCCDMRate_le_binEntropy (S := S) (M := M) (n₀ := N - m N) (n₁ := m N)
    hS_pos hM_pos (by omega)
  rw [hsum] at hlo hhi
  rw [abs_sub_lt_iff] at hfp hH ⊢
  exact ⟨by linarith, by linarith⟩

end LogCCDMRateRecovery

section ConcreteFigure4Values

/-- Binary entropy bracket for `p = 0.75`: `0.8112 < H₂(0.75) < 0.8114` (Section IV-C,
line 830 reports `H(0.75) = 0.8113`). -/
theorem qaryEntropyBase_three_fourths :
    Real.qaryEntropyBase 2 (3 / 4 : ℝ) = Real.qaryEntropyBase 2 (1 / 4 : ℝ) ∧
    (0.8112 : ℝ) < Real.qaryEntropyBase 2 (3 / 4 : ℝ) ∧
    Real.qaryEntropyBase 2 (3 / 4 : ℝ) < (0.8114 : ℝ) := by
  have hlog_eq : Real.qaryEntropyBase 2 (3 / 4 : ℝ) = 2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
    rw [Real.qaryEntropyBase_eq_logb]
    norm_num
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_div (by norm_num) (by norm_num),
      Real.logb_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hlo_pow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
  have hhi_pow : (3 : ℝ) ^ 147 < (2 : ℝ) ^ 233 := by norm_num
  have hlog3_lo : (84 : ℝ) / 53 < Real.logb 2 3 := by
    have h := Real.logb_lt_logb htwo (by positivity) hlo_pow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one] at h
    norm_num at h
    linarith
  have hlog3_hi : Real.logb 2 3 < (233 : ℝ) / 147 := by
    have h := Real.logb_lt_logb htwo (by positivity) hhi_pow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one] at h
    norm_num at h
    linarith
  refine ⟨qaryEntropyBase_quarter_eq_three_quarters.symm, ?_, ?_⟩ <;> linarith

/-- Figure 4 & Section IV-C operating points (lines 838–854):
1. At `(M, N) = (1024, 1024)`, the arithmetic precision is exact `20` bits.
2. At `(S, M, N) = (512, 1024, 1024)`, storage lies in `(3.78, 3.80)` kB (`3.79 kBs`).
3. At `(S, M, N) = (256, 1024, 1024)`, storage lies in `(3.21, 3.23)` kB (`3.22 kBs`), and
   doubling `M` from `512` to `1024` at `(S, N) = (256, 1024)` adds only `256` bits (`0.032 kB`). -/
theorem figure4_operating_points :
    logCCDMArithPrecisionBits 1024 1024 = 20 ∧
    (3.78 : ℝ) < logCCDMStorageKB 512 1024 1024 ∧
    logCCDMStorageKB 512 1024 1024 < (3.80 : ℝ) ∧
    (3.21 : ℝ) < logCCDMStorageKB 256 1024 1024 ∧
    logCCDMStorageKB 256 1024 1024 < (3.23 : ℝ) ∧
    logCCDMStorageKB 256 1024 1024 = logCCDMStorageKB 256 512 1024 + (256 : ℝ) / 8000 := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hlog10_lo : (33 : ℝ) / 10 < Real.logb 2 10 := by
    have hpow : (2 : ℝ) ^ 33 < (10 : ℝ) ^ 10 := by norm_num
    have h := Real.logb_lt_logb htwo (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one] at h
    norm_num at h
    linarith
  have hlog10_hi : Real.logb 2 10 < (10 : ℝ) / 3 := by
    have hpow : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
    have h := Real.logb_lt_logb htwo (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo, mul_one] at h
    norm_num at h
    linarith
  have hprec : logCCDMArithPrecisionBits 1024 1024 = 20 := by
    have h := logCCDMArithPrecisionBits_pow_two 10 10
    norm_num at h
    exact h
  have hlog1024 : Real.logb 2 (1024 : ℕ) = 10 := by
    rw [show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ 10 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one htwo, mul_one]; norm_num
  have hlog512 : Real.logb 2 (512 : ℕ) = 9 := by
    rw [show ((512 : ℕ) : ℝ) = (2 : ℝ) ^ 9 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one htwo, mul_one]; norm_num
  have hlog256 : Real.logb 2 (256 : ℕ) = 8 := by
    rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one htwo, mul_one]; norm_num
  have hkb512 : logCCDMStorageKB 512 1024 1024 =
      (5120 + 2048 * (9 + Real.logb 2 10)) / 8000 := by
    rw [logCCDMStorageKB_def, logCCDMStorageBits_def, hlog1024, hlog512]
    norm_num
  have hkb256 : logCCDMStorageKB 256 1024 1024 =
      (2560 + 2048 * (8 + Real.logb 2 10)) / 8000 := by
    rw [logCCDMStorageKB_def, logCCDMStorageBits_def, hlog1024, hlog256]
    norm_num
  have hdelta : logCCDMStorageKB 256 1024 1024 =
      logCCDMStorageKB 256 512 1024 + (256 : ℝ) / 8000 := by
    rw [logCCDMStorageKB_def, logCCDMStorageKB_def, show (1024 : ℕ) = 2 * 512 by decide,
      logCCDMStorageBits_two_mul_M 256 (by decide) 1024]
    norm_num
    ring
  refine ⟨hprec, ?_, ?_, ?_, ?_, hdelta⟩ <;> linarith

private def prodPow2 (a : ℕ) : ℕ → ℕ
  | 0 => a
  | d + 1 => prodPow2 a d * prodPow2 (a + 2 ^ d) d

private lemma prodPow2_eq_prod_Ico (d a : ℕ) :
    prodPow2 a d = ∏ i ∈ Finset.Ico a (a + 2 ^ d), i := by
  induction d generalizing a with
  | zero => simp [prodPow2]
  | succ d ih =>
    have hsplit : Finset.Ico a (a + 2 ^ (d + 1)) =
        Finset.Ico a (a + 2 ^ d) ∪ Finset.Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d) := by
      rw [show a + 2 ^ d + 2 ^ d = a + 2 ^ (d + 1) by rw [pow_succ, mul_two, add_assoc]]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a _)
        (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)) a)).symm
    have hdisj : Disjoint (Finset.Ico a (a + 2 ^ d))
        (Finset.Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)
    rw [prodPow2, ih a, ih (a + 2 ^ d), hsplit, Finset.prod_union hdisj]

private lemma prod_Ico_one_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.Ico 1 (1 + n), i = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Ico 1 (1 + (n + 1)) = insert (n + 1) (Finset.Ico 1 (1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega), ih, Nat.factorial_succ]

private lemma prodPow2_256 : prodPow2 1 8 = Nat.factorial 256 := by
  simpa only [show (2 : ℕ) ^ 8 = 256 by decide] using
    (prodPow2_eq_prod_Ico 8 1).trans (prod_Ico_one_eq_factorial 256)

private lemma prodPow2_1024 : prodPow2 1 10 = Nat.factorial 1024 := by
  simpa only [show (2 : ℕ) ^ 10 = 1024 by decide] using
    (prodPow2_eq_prod_Ico 10 1).trans (prod_Ico_one_eq_factorial 1024)

private lemma prodPow2_768 : prodPow2 1 9 * prodPow2 513 8 = Nat.factorial 768 := by
  rw [prodPow2_eq_prod_Ico 9 1, prodPow2_eq_prod_Ico 8 513]
  have hsplit : Finset.Ico 1 (1 + 768) =
      Finset.Ico 1 (1 + 2 ^ 9) ∪ Finset.Ico 513 (513 + 2 ^ 8) := by
    rw [show 1 + 2 ^ 9 = 513 by decide, show 513 + 2 ^ 8 = 1 + 768 by decide]
    exact (Finset.Ico_union_Ico_eq_Ico (by decide) (by decide)).symm
  have hdisj : Disjoint (Finset.Ico 1 (1 + 2 ^ 9)) (Finset.Ico 513 (513 + 2 ^ 8)) := by
    rw [show 1 + 2 ^ 9 = 513 by decide]
    exact Finset.Ico_disjoint_Ico_consecutive 1 513 (513 + 2 ^ 8)
  rw [← Finset.prod_union hdisj, ← hsplit, prod_Ico_one_eq_factorial]

private def c1024_256 : ℕ :=
  (3462691443468899863959248318540358858655626969703819656298864884182773630060946 * 10 ^ 85 +
    1010202278785704268007978702356791068978790377841312191629943461364692025077000533370) *
      10 ^ 85 +
    8478791829291433521372230388837458830111329620101516314992938333258379799593534242588

private lemma logb_two_pow_chunk (k r : ℕ) :
    Real.logb 2 ((((2 : ℝ) ^ 250) ^ k) * (2 : ℝ) ^ r) = ((250 * k + r : ℕ) : ℝ) := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one htwo, mul_one]
  push_cast
  ring

/-- Exact discrepancy for Section IV-C (line 838) at `N = 1024, C = [768, 256]`:
the rounded `0.8063` matches `log₂(1024 choose 256) / 1024 ∈ (0.80625, 0.80635)`, whereas
`fpCCDMMaxK 1024 256 = 825` and `fpCCDMRate 1024 256 = 825 / 1024 < 0.8057 < 0.8063`. -/
theorem erratum_fpCCDM_1024_256 :
    fpCCDMMaxK 1024 256 = 825 ∧
    fpCCDMRate 1024 256 = 825 / 1024 ∧
    fpCCDMRate 1024 256 < (0.8057 : ℝ) ∧
    (0.80625 : ℝ) < Real.logb 2 ((Nat.choose 1024 256 : ℕ) : ℝ) / 1024 ∧
    Real.logb 2 ((Nat.choose 1024 256 : ℕ) : ℝ) / 1024 < (0.80635 : ℝ) := by
  have hmul : c1024_256 * prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8) = prodPow2 1 10 := by
    decide
  have hch_eq : Nat.choose 1024 256 = c1024_256 := by
    have hspec := Nat.choose_mul_factorial_mul_factorial (by decide : 256 ≤ 1024)
    rw [show 1024 - 256 = 768 by decide, ← prodPow2_256, ← prodPow2_768, ← prodPow2_1024] at hspec
    have hpos : 0 < prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8) := by
      rw [prodPow2_256, prodPow2_768]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have heq : Nat.choose 1024 256 * (prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8)) =
        c1024_256 * (prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8)) := by
      calc Nat.choose 1024 256 * (prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8))
          = Nat.choose 1024 256 * prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8) := by
            rw [mul_assoc]
        _ = prodPow2 1 10 := hspec
        _ = c1024_256 * prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8) := hmul.symm
        _ = c1024_256 * (prodPow2 1 8 * (prodPow2 1 9 * prodPow2 513 8)) := by rw [mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hpow825 : (2 ^ 250) ^ 3 * 2 ^ 75 ≤ c1024_256 := by decide
  have hpow826 : c1024_256 < (2 ^ 250) ^ 3 * 2 ^ 76 := by decide
  have hpow_lo : (2 ^ 250) ^ 42 * 2 ^ 233 < c1024_256 ^ 13 := by decide
  have hpow_hi : c1024_256 ^ 13 < (2 ^ 250) ^ 42 * 2 ^ 234 := by decide
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hc_nat_pos : 0 < c1024_256 := (Nat.pos_of_ne_zero (by decide)).trans_le hpow825
  have hc_pos : (0 : ℝ) < (c1024_256 : ℝ) := Nat.cast_pos.mpr hc_nat_pos
  have hc13_pos : (0 : ℝ) < ((c1024_256 ^ 13 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos hc_nat_pos 13)
  have hlog_ge : (825 : ℝ) ≤ Real.logb 2 (c1024_256 : ℝ) := by
    have hleR : ((2 : ℝ) ^ 250) ^ 3 * (2 : ℝ) ^ 75 ≤ (c1024_256 : ℝ) := by exact_mod_cast hpow825
    have h := Real.logb_le_logb_of_le htwo (by positivity) hleR
    rw [logb_two_pow_chunk] at h
    norm_num at h
    exact h
  have hlog_lt : Real.logb 2 (c1024_256 : ℝ) < (826 : ℝ) := by
    have hltR : (c1024_256 : ℝ) < ((2 : ℝ) ^ 250) ^ 3 * (2 : ℝ) ^ 76 := by exact_mod_cast hpow826
    have h := Real.logb_lt_logb htwo hc_pos hltR
    rw [logb_two_pow_chunk] at h
    norm_num at h
    exact h
  have hk : fpCCDMMaxK 1024 256 = 825 := by
    rw [fpCCDMMaxK_def, hch_eq]
    exact (Nat.floor_eq_iff (by linarith)).mpr ⟨hlog_ge, by
      linarith [show ((825 : ℕ) : ℝ) + 1 = (826 : ℝ) by norm_num]⟩
  have hrate : fpCCDMRate 1024 256 = 825 / 1024 := by
    rw [fpCCDMRate_def, hk]; norm_num
  have hlog13_lo : (10733 : ℝ) < 13 * Real.logb 2 (c1024_256 : ℝ) := by
    have hltR : ((2 : ℝ) ^ 250) ^ 42 * (2 : ℝ) ^ 233 < ((c1024_256 ^ 13 : ℕ) : ℝ) := by
      exact_mod_cast hpow_lo
    have h := Real.logb_lt_logb htwo (by positivity) hltR
    rw [logb_two_pow_chunk, Nat.cast_pow, Real.logb_pow] at h
    norm_num at h
    linarith
  have hlog13_hi : 13 * Real.logb 2 (c1024_256 : ℝ) < (10734 : ℝ) := by
    have hltR : ((c1024_256 ^ 13 : ℕ) : ℝ) < ((2 : ℝ) ^ 250) ^ 42 * (2 : ℝ) ^ 234 := by
      exact_mod_cast hpow_hi
    have h := Real.logb_lt_logb htwo hc13_pos hltR
    rw [logb_two_pow_chunk, Nat.cast_pow, Real.logb_pow] at h
    norm_num at h
    linarith
  rw [hch_eq]
  refine ⟨hk, hrate, by linarith, by linarith, by linarith⟩

end ConcreteFigure4Values

end Papers.arxiv_2207_04040

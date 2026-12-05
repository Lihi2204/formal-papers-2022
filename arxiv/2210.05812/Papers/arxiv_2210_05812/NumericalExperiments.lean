module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Kumar Vijay Mishra,
   Arian Eamaz, Mojtaba Soltanalian, "Cramer-Rao Lower Bound Optimization for Hidden Moving
   Target Sensing via Multi-IRS-Aided Radar", arXiv:2210.05812 (v1),
   https://arxiv.org/abs/2210.05812, DOI: https://doi.org/10.1109/LSP.2022.3224681. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2210_05812.SystemModel
public import Papers.arxiv_2210_05812.MeanDerivatives
public import Papers.arxiv_2210_05812.FisherInformation
public import Papers.arxiv_2210_05812.WhiteNoiseFim
public import Papers.arxiv_2210_05812.CrlbOptimization

/-!
# Continuous-Time Sampling Bridge, Section V Setup, Non-Vacuity & Errata Counterexamples

This module formalizes:
1. The slow-time sampling bridge from the continuous-time received signal (`\label{eq:cont_rx}`,
   lines 167–174) to the discrete-time vector model (`\label{eq:2}`, line 183) via
   `pulse_nonoverlap_of_support`, `continuousRxApprox`, and
   `continuousRxApprox_sample_eq_receivedSignal`.
2. The Section V (`\label{sec_5}`, lines 465–474) 2-D Cartesian geometry, distance-dependent
   line-of-sight path loss `h_{LoS} = L_0 (d / d_0)^{-\beta_0}`, and normalized link-strength
   ratio scaling (`|\alpha_0 h_{LoS}|^2 = \gamma`, `\sum_{k=1}^K |\alpha_k h_{NLoS,k}|^2 = 1`).
3. A concrete non-degenerate multi-IRS witness (`K = 1`, `N = 4`, `M = 1`,
   `\boldsymbol{\nu} = [1/8, 1/4] \in [0.1, 0.3)^2 \subset [-0.5, 0.5)^2`) demonstrating that all
   standing hypotheses of Sections II–V hold jointly with strictly positive-definite full
   `6 × 6` FIM (`fullFim.PosDef`) and diagonal white-noise FIM blocks
   (`whiteNoiseFimAlphaAlpha.PosDef`, `whiteNoiseFimNuNu.PosDef`), `LSR < 1`, and valid
   unit-modulus IRS phase shifts.
4. Compiling dimension-mismatch counterexamples for the two typographical dimension errors in
   `CRLB_IRS.tex` (Theorem 1 `\label{lem:submat}` lines 238–243 and
   Section IV `\label{eq:f2}` line 396).

## Main definitions and theorems

- `Papers.arxiv_2210_05812.continuousRxApprox`: slow-time approximated continuous-time echo
  superposition.
- `Papers.arxiv_2210_05812.pulse_nonoverlap_of_support`: pulse non-overlap across distinct PRIs
  when `s` is supported in `[0, T_p)`.
- `Papers.arxiv_2210_05812.continuousRxApprox_sample_eq_receivedSignal`: slow-time sampling
  theorem recovering `receivedSignal`.
- `Papers.arxiv_2210_05812.losPathLoss`: distance-dependent LoS path loss model.
- `Papers.arxiv_2210_05812.lsr_eq_of_scaled_paths`: exact LSR recovery under Section V
  normalization.
- `Papers.arxiv_2210_05812.witness_fullFim_posDef`,
  `Papers.arxiv_2210_05812.witness_whiteNoiseFimAlphaAlpha_posDef`,
  `Papers.arxiv_2210_05812.witness_whiteNoiseFimNuNu_posDef`,
  `Papers.arxiv_2210_05812.witness_isNonsingularChannel`,
  `Papers.arxiv_2210_05812.witness_aOptimality_le_fullFim_inv_trace`,
  `Papers.arxiv_2210_05812.witness_exists_isAoStep`,
  `Papers.arxiv_2210_05812.witness_exists_isAoTrajectory`: strict positive definiteness,
  A-optimality trace bound, and non-vacuous AO step/trajectory witnesses on a non-degenerate
  `K = 1, N = 4, M = 1` hidden-target configuration.
- `Papers.arxiv_2210_05812.erratum1_dim_mismatch`,
  `Papers.arxiv_2210_05812.erratum2_dim_mismatch`: formal counterexamples to the `2K`/`K` block
  dimension typos in `CRLB_IRS.tex`.

## Source correspondence

Corresponds to `CRLB_IRS.tex` (`\label{sec_1}`, lines 140–186;
`\label{lem:submat}`, lines 238–243; `\label{eq:f2}`, line 396; `\label{sec_5}`, lines 465–474).
-/

public section

open Complex Matrix
open scoped BigOperators Kronecker

namespace Papers.arxiv_2210_05812

/-! ### 1. Continuous-Time Slow-Time Sampling Bridge (`\label{eq:cont_rx}` -> `\label{eq:2}`) -/

/-- Normalized Doppler shift `\nu = 2\pi f_D T_p` (`\label{sec_1}`, line 185). -/
noncomputable def normDopplerFromFreq (fD Tp : ℝ) : ℝ :=
  2 * Real.pi * fD * Tp

/-- Definitional expansion of `normDopplerFromFreq`. -/
lemma normDopplerFromFreq_def (fD Tp : ℝ) :
    normDopplerFromFreq fD Tp = 2 * Real.pi * fD * Tp := by
  unfold normDopplerFromFreq; rfl

/-- Slow-time approximated continuous-time received signal `y(t)` at range-bin delay
(`\label{eq:cont_rx}`, lines 171–174):
`y(t) \approx \alpha_0 h_{LoS} \sum_{n=0}^{N-1} s(t - n T_p) e^{\mathrm{j} 2\pi f_{D_0} n T_p}
  + \sum_{k=1}^K \sum_{n=0}^{N-1} \alpha_k h_{NLoS,k} s(t - n T_p) e^{\mathrm{j} 2\pi f_{D_k} n T_p}
  + w(t)`. -/
noncomputable def continuousRxApprox (N K : ℕ) (s : ℝ → ℂ) (Tp : ℝ)
    (α h : Fin (K + 1) → ℂ) (fD : Fin (K + 1) → ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  α 0 * h 0 * ∑ n ∈ Finset.range N, s (t - (n : ℝ) * Tp) *
      Complex.exp (Complex.I * ((2 * Real.pi * fD 0 * (n : ℝ) * Tp : ℝ) : ℂ)) +
    ∑ k ∈ Finset.univ.erase (0 : Fin (K + 1)), ∑ n ∈ Finset.range N,
      α k * h k * s (t - (n : ℝ) * Tp) *
        Complex.exp (Complex.I * ((2 * Real.pi * fD k * (n : ℝ) * Tp : ℝ) : ℂ)) + w t

/-- Definitional expansion of `continuousRxApprox`. -/
lemma continuousRxApprox_def (N K : ℕ) (s : ℝ → ℂ) (Tp : ℝ)
    (α h : Fin (K + 1) → ℂ) (fD : Fin (K + 1) → ℝ) (w : ℝ → ℂ) (t : ℝ) :
    continuousRxApprox N K s Tp α h fD w t =
      α 0 * h 0 * ∑ n ∈ Finset.range N, s (t - (n : ℝ) * Tp) *
          Complex.exp (Complex.I * ((2 * Real.pi * fD 0 * (n : ℝ) * Tp : ℝ) : ℂ)) +
        ∑ k ∈ Finset.univ.erase (0 : Fin (K + 1)), ∑ n ∈ Finset.range N,
          α k * h k * s (t - (n : ℝ) * Tp) *
            Complex.exp (Complex.I * ((2 * Real.pi * fD k * (n : ℝ) * Tp : ℝ) : ℂ)) + w t := by
  unfold continuousRxApprox; rfl

/-- If the baseband pulse `s` is supported within one PRI `[0, T_p)` (`T_p > 0`), shifted pulses
`s(n T_p - m T_p)` vanish whenever `n ≠ m` (`\label{sec_1}`, line 140). -/
theorem pulse_nonoverlap_of_support {s : ℝ → ℂ} {Tp : ℝ} (hTp : 0 < Tp)
    (hsupp : ∀ t : ℝ, t ∉ Set.Ico 0 Tp → s t = 0) {n m : ℕ} (hnm : n ≠ m) :
    s ((n : ℝ) * Tp - (m : ℝ) * Tp) = 0 := by
  apply hsupp
  rw [Set.mem_Ico, not_and_or]
  rcases Nat.lt_trichotomy n m with hlt | heq | hgt
  · left
    have hltR : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith
  · exact False.elim (hnm heq)
  · right
    have hge : m + 1 ≤ n := hgt
    have hgeR : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
    nlinarith

/-- Slow-time sampling theorem (`\label{eq:cont_rx}` -> `\label{eq:2}`, lines 180–186):
evaluating `continuousRxApprox` at the `n`-th pulse repetition instant `t = n T_p` recovers the
`n`-th entry of the discrete-time vector `receivedSignal` with transmit samples
`x_n = pulseTrain s N Tp (n T_p)`, noise samples `w_n = w (n T_p)`, and normalized Doppler shifts
`\nu_k = 2\pi f_{D_k} T_p`. -/
theorem continuousRxApprox_sample_eq_receivedSignal (N K : ℕ) (s : ℝ → ℂ) (Tp : ℝ)
    (hnonoverlap : ∀ a b : ℕ, a ≠ b → s ((a : ℝ) * Tp - (b : ℝ) * Tp) = 0)
    (α h : Fin (K + 1) → ℂ) (fD : Fin (K + 1) → ℝ) (w : ℝ → ℂ) (n : Fin N) :
    continuousRxApprox N K s Tp α h fD w ((n : ℝ) * Tp) =
      receivedSignal
        (sensingMatrix (slowTimeSamples (pulseTrain s N Tp) N Tp) h
          (fun k ↦ normDopplerFromFreq (fD k) Tp))
        α (fun m ↦ w ((m : ℝ) * Tp)) n := by
  rw [continuousRxApprox_def, receivedSignal_apply_eq_sum]
  simp only [slowTimeSamples_apply, pulseTrain_def, normDopplerFromFreq_def,
    dopplerSteeringVec_apply, ofReal_mul, ofReal_natCast, ofReal_ofNat]
  have hn_mem : (n : ℕ) ∈ Finset.range N := Finset.mem_range.mpr n.isLt
  have hsum_s : (∑ m ∈ Finset.range N, s ((n : ℝ) * Tp - (m : ℝ) * Tp)) = s 0 := by
    rw [Finset.sum_eq_single (n : ℕ)]
    · simp
    · intro m _ hm
      exact hnonoverlap (n : ℕ) m hm.symm
    · intro hnot
      exact False.elim (hnot hn_mem)
  have hsum_exp : ∀ f : ℝ,
      (∑ m ∈ Finset.range N, s ((n : ℝ) * Tp - (m : ℝ) * Tp) *
        Complex.exp (Complex.I * (2 * ↑Real.pi * ↑f * ↑m * ↑Tp))) =
      s 0 * Complex.exp (Complex.I * (↑(n : ℕ) * (2 * ↑Real.pi * ↑f * ↑Tp))) := by
    intro f
    rw [Finset.sum_eq_single (n : ℕ)]
    · simp only [sub_self]
      congr 2
      ring
    · intro m _ hm
      rw [hnonoverlap (n : ℕ) m hm.symm, zero_mul]
    · intro hnot
      exact False.elim (hnot hn_mem)
  rw [hsum_s, hsum_exp (fD 0)]
  have hk_sum :
      (∑ k ∈ Finset.univ.erase (0 : Fin (K + 1)),
        ∑ m ∈ Finset.range N, α k * h k * s ((n : ℝ) * Tp - (m : ℝ) * Tp) *
          Complex.exp (Complex.I * (2 * ↑Real.pi * ↑(fD k) * ↑m * ↑Tp))) =
      ∑ k ∈ Finset.univ.erase (0 : Fin (K + 1)),
        α k * h k * (s 0 *
          Complex.exp (Complex.I * (↑(n : ℕ) * (2 * ↑Real.pi * ↑(fD k) * ↑Tp)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (∑ m ∈ Finset.range N, α k * h k * s ((n : ℝ) * Tp - (m : ℝ) * Tp) *
          Complex.exp (Complex.I * (2 * ↑Real.pi * ↑(fD k) * ↑m * ↑Tp)))
        = α k * h k *
            ∑ m ∈ Finset.range N, s ((n : ℝ) * Tp - (m : ℝ) * Tp) *
              Complex.exp (Complex.I * (2 * ↑Real.pi * ↑(fD k) * ↑m * ↑Tp)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = α k * h k * (s 0 *
            Complex.exp (Complex.I * (↑(n : ℕ) * (2 * ↑Real.pi * ↑(fD k) * ↑Tp)))) := by
          rw [hsum_exp (fD k)]
  rw [hk_sum]

/-! ### 2. Section V 2-D Cartesian Geometry & Path Loss (`\label{sec_5}`, lines 465–474) -/

/-- Distance-dependent LoS path loss `h_{LoS} = L_0 (d / d_0)^{-\beta_0}` (`\label{sec_5}`,
line 467). -/
noncomputable def losPathLoss (L0 d d0 β0 : ℝ) : ℝ :=
  L0 * (d / d0) ^ (-β0)

/-- Definitional expansion of `losPathLoss`. -/
lemma losPathLoss_def (L0 d d0 β0 : ℝ) :
    losPathLoss L0 d d0 β0 = L0 * (d / d0) ^ (-β0) := by
  unfold losPathLoss; rfl

/-- Positivity of `losPathLoss` for positive reference gain `L_0 > 0` and distances `d, d_0 > 0`. -/
theorem losPathLoss_pos {L0 d d0 : ℝ} (β0 : ℝ) (hL : 0 < L0) (hd : 0 < d) (hd0 : 0 < d0) :
    0 < losPathLoss L0 d d0 β0 := by
  rw [losPathLoss_def]
  exact mul_pos hL (Real.rpow_pos_of_pos (div_pos hd hd0) _)

/-- Exact LSR recovery under Section V normalization (`|\alpha_0 h_{LoS}|^2 = \gamma` and
`\sum_{k=1}^K |\alpha_k h_{NLoS,k}|^2 = 1`, line 471). -/
theorem lsr_eq_of_scaled_paths {K : ℕ} {α h : Fin (K + 1) → ℂ} {γ : ℝ}
    (hlos : ‖α 0 * h 0‖ ^ 2 = γ)
    (hnlos : ∑ k ∈ Finset.univ.erase (0 : Fin (K + 1)), ‖α k * h k‖ ^ 2 = 1) :
    losToNlosRatio α h = γ :=
  losToNlosRatio_eq_of_unit_nlos α h γ hlos hnlos

/-- Benchmark 2-D Cartesian radar position `[0, 0]` m (`\label{sec_5}`, line 465). -/
noncomputable def benchmarkRadarPos : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, 0]

/-- Benchmark 2-D Cartesian target position `[0, 5000]` m (`\label{sec_5}`, line 465). -/
noncomputable def benchmarkTargetPos : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, 5000]

/-- Benchmark 2-D Cartesian position of the first IRS `[2500, 2500]` m (line 469). -/
noncomputable def benchmarkIrs1Pos : EuclideanSpace ℝ (Fin 2) :=
  !₂[2500, 2500]

/-- Benchmark 2-D Cartesian position of the second IRS `[-2500, 2500]` m (line 469). -/
noncomputable def benchmarkIrs2Pos : EuclideanSpace ℝ (Fin 2) :=
  !₂[-2500, 2500]

/-- Benchmark 2-D Cartesian position of the third IRS `[0, 2500]` m (line 469). -/
noncomputable def benchmarkIrs3Pos : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, 2500]

/-- Exact Euclidean distance `5000` m between `benchmarkRadarPos` and `benchmarkTargetPos`. -/
theorem dist_benchmarkRadar_benchmarkTarget :
    dist benchmarkRadarPos benchmarkTargetPos = 5000 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [benchmarkRadarPos, benchmarkTargetPos]

/-! ### 3. Joint Non-Vacuity Witness (`K = 1, N = 4, M = 1`) -/

/-- Non-degenerate `K = 1, N = 4, M = 1` hidden-target witness slow-time samples
`x = [1, 1, 1, 1]`. -/
def witnessX : Fin 4 → ℝ := fun _ ↦ 1

/-- Witness unit-modulus IRS phase vector (`M = 1`, zero phase). -/
def witnessPhi : Fin 1 → ℝ := fun _ ↦ 0

/-- Witness channel vector `[h_0, h_1] = [1/2, 1]`. -/
noncomputable def witnessH : Fin 2 → ℂ := ![1 / 2, 1]

/-- Witness reflectivity vector `[\alpha_0, \alpha_1] = [1, 1]`. -/
noncomputable def witnessAlpha : Fin 2 → ℂ := ![1, 1]

/-- Witness normalized Doppler shift vector `[\nu_0, \nu_1] = [1/8, 1/4]`, lying in
`[0.1, 0.3) ⊂ [-0.5, 0.5)`. -/
noncomputable def witnessNu : Fin 2 → ℝ := ![1 / 8, 1 / 4]

/-- Every component of `witnessNu` lies in the Section V experiment interval `[0.1, 0.3)`
(line 465). -/
theorem witnessNu_mem_experiment_range (k : Fin 2) :
    witnessNu k ∈ Set.Ico (0.1 : ℝ) 0.3 := by
  fin_cases k <;> simp [witnessNu] <;> norm_num

/-- Every component of `witnessNu` lies in the Section II unambiguous Doppler interval
`[-0.5, 0.5)` (line 185). -/
theorem witnessNu_mem_unambiguous_range (k : Fin 2) :
    witnessNu k ∈ Set.Ico (-0.5 : ℝ) 0.5 := by
  fin_cases k <;> simp [witnessNu] <;> norm_num

/-- The witness NLoS channel gain matches `nlosChannelGain` with unit-modulus IRS phase matrix
`unitModulusIrsPhaseMatrix witnessPhi` and broadside angles `\theta_{ir} = \theta_{ti} = 0`. -/
theorem witnessH_one_eq_nlosChannelGain :
    witnessH 1 =
      nlosChannelGain (ulaSteeringVec 1 1 1 0) (ulaSteeringVec 1 1 1 0)
        (unitModulusIrsPhaseMatrix witnessPhi) := by
  simp [witnessH, witnessPhi, nlosChannelGain_def, unitModulusIrsPhaseMatrix_def,
    ulaSteeringVec_apply, Matrix.mul_apply]

/-- The witness satisfies the hidden-target regime `LSR = 1/4 < 1`. -/
theorem witness_losToNlosRatio_lt_one :
    losToNlosRatio witnessAlpha witnessH = 1 / 4 ∧
      losToNlosRatio witnessAlpha witnessH < 1 := by
  have hval : losToNlosRatio witnessAlpha witnessH = 1 / 4 := by
    simp [losToNlosRatio_def, witnessAlpha, witnessH]
    norm_num
  exact ⟨hval, by linarith⟩

private noncomputable def witnessDerivCol :
    ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) → Fin 4 → ℂ
  | Sum.inl (Sum.inl k) => sensingCol (fun n ↦ (witnessX n : ℂ)) (witnessH k) (witnessNu k)
  | Sum.inl (Sum.inr k) =>
      Complex.I • sensingCol (fun n ↦ (witnessX n : ℂ)) (witnessH k) (witnessNu k)
  | Sum.inr k =>
      witnessAlpha k • sensingDerivCol (fun n ↦ (witnessX n : ℂ)) (witnessH k) (witnessNu k)

private lemma witness_fullFim_apply (p q : (Fin 2 ⊕ Fin 2) ⊕ Fin 2) :
    fullFim (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
        (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) p q =
      2 * (star (witnessDerivCol p) ⬝ᵥ witnessDerivCol q).re := by
  have hR : (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1 := by simp
  have hR_herm : (1 : Matrix (Fin 4) (Fin 4) ℂ).IsHermitian := Matrix.isHermitian_one
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [hR]
  rcases p with (m | m) | m <;> rcases q with (n | n) | n <;>
    simp only [fullFim_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, fimAlphaAlpha_inl_inl,
      fimAlphaAlpha_inl_inr, fimAlphaAlpha_inr_inl, fimAlphaAlpha_inr_inr, fimAlphaReRe_apply,
      fimAlphaReIm_apply, fimAlphaImRe_apply, fimAlphaImIm_apply, fimAlphaNu_inl, fimAlphaNu_inr,
      fimNuNu_apply, fimNuAlpha_apply_inl_eq_slepianBangs _ _ _ _ hR_herm,
      fimNuAlpha_apply_inr_eq_slepianBangs _ _ _ _ hR_herm, slepianBangsEntry_def,
      h1inv, Matrix.one_mulVec, witnessDerivCol]

private lemma witness_fullFim_quad (u : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ) :
    u ⬝ᵥ (fullFim (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
        (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ u) =
      2 * ∑ n : Fin 4, ‖∑ p : (Fin 2 ⊕ Fin 2) ⊕ Fin 2, (u p : ℂ) * witnessDerivCol p n‖ ^ 2 := by
  simp only [dotProduct, mulVec, witness_fullFim_apply, Finset.mul_sum, Finset.sum_mul,
    Complex.re_sum]
  have h1 :
      (∑ p, ∑ q, ∑ n : Fin 4,
        u p * (2 * (star (witnessDerivCol p) n * witnessDerivCol q n).re * u q)) =
      ∑ n : Fin 4, ∑ p, ∑ q,
        2 * (u p * ((star (witnessDerivCol p n) * witnessDerivCol q n).re * u q)) := by
    have hinner : ∀ p,
        (∑ q, ∑ n : Fin 4,
          u p * (2 * (star (witnessDerivCol p) n * witnessDerivCol q n).re * u q)) =
        ∑ n : Fin 4, ∑ q,
          2 * (u p * ((star (witnessDerivCol p n) * witnessDerivCol q n).re * u q)) := by
      intro p
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Pi.star_apply]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re, Complex.conj_im,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma exp_I_one_div_four_ne_exp_I_one_div_eight :
    Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ)) ≠
      Complex.exp (Complex.I * ((1 / 8 : ℝ) : ℂ)) := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
    Complex.I_im, mul_one, sub_self, add_zero] at hre
  have hlt : Real.cos (1 / 4 : ℝ) < Real.cos (1 / 8 : ℝ) := by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    exact Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by norm_num, by linarith⟩
      (by norm_num)
  linarith

/-- Strict positive definiteness of the full `6 × 6` white-noise Fisher information matrix
`fullFim` on the `K = 1, N = 4, M = 1` hidden-target witness with `\sigma = 1` and
`\boldsymbol{\nu} = [1/8, 1/4] \in [0.1, 0.3)^2`. -/
theorem witness_fullFim_posDef :
    (fullFim (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
      (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))).PosDef := by
  have hR_herm : (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).IsHermitian := by
    simp [Matrix.isHermitian_one]
  refine PosDef.of_dotProduct_mulVec_pos (fullFim_isHermitian _ _ _ _ hR_herm) fun u hu ↦ ?_
  simp only [star_trivial]
  rw [witness_fullFim_quad]
  have hnonneg :
      0 ≤ 2 * ∑ n : Fin 4, ‖∑ p : (Fin 2 ⊕ Fin 2) ⊕ Fin 2,
        (u p : ℂ) * witnessDerivCol p n‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hu ?_
  have hsum0 :
      ∑ n : Fin 4, ‖∑ p : (Fin 2 ⊕ Fin 2) ⊕ Fin 2,
        (u p : ℂ) * witnessDerivCol p n‖ ^ 2 = 0 := by linarith
  have hall : ∀ n : Fin 4,
      ∑ p : (Fin 2 ⊕ Fin 2) ⊕ Fin 2, (u p : ℂ) * witnessDerivCol p n = 0 := fun n ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 n (Finset.mem_univ n)))
  let c0 : ℂ := (u (Sum.inl (Sum.inl 0)) : ℂ) + Complex.I * (u (Sum.inl (Sum.inr 0)) : ℂ)
  let c1 : ℂ := (u (Sum.inl (Sum.inl 1)) : ℂ) + Complex.I * (u (Sum.inl (Sum.inr 1)) : ℂ)
  let d0 : ℂ := Complex.I * (u (Sum.inr 0) : ℂ)
  let d1 : ℂ := Complex.I * (u (Sum.inr 1) : ℂ)
  let lam0 : ℂ := Complex.exp (Complex.I * ((1 / 8 : ℝ) : ℂ))
  let lam1 : ℂ := Complex.exp (Complex.I * ((1 / 4 : ℝ) : ℂ))
  have hexp_pow : ∀ (ν : ℝ) (k : ℕ),
      Complex.exp (Complex.I * (((k : ℝ) * ν : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (ν : ℂ))) ^ k := by
    intro ν k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hval : ∀ n : Fin 4,
      (1 / 2 : ℂ) * (c0 + (n : ℂ) * d0) * lam0 ^ (n : ℕ) +
        (c1 + (n : ℂ) * d1) * lam1 ^ (n : ℕ) = 0 := by
    intro n
    have hn := hall n
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, witnessDerivCol, sensingCol_apply,
      sensingDerivCol_apply, Pi.smul_apply, smul_eq_mul, dopplerSteeringVec_apply,
      dopplerSteeringDeriv_apply, witnessX, witnessH, witnessAlpha, witnessNu,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, hexp_pow] at hn
    linear_combination hn
  have h0 := hval 0
  have h1 := hval 1
  have h2 := hval 2
  have h3 := hval 3
  norm_num at h0 h1 h2 h3
  have heqA : c1 * (lam1 - lam0) ^ 2 + 2 * d1 * lam1 * (lam1 - lam0) = 0 := by
    linear_combination h2 - 2 * lam0 * h1 + lam0 ^ 2 * h0
  have heqB : c1 * lam1 * (lam1 - lam0) ^ 2 +
      d1 * lam1 * (3 * lam1 ^ 2 - 4 * lam0 * lam1 + lam0 ^ 2) = 0 := by
    linear_combination h3 - 2 * lam0 * h2 + lam0 ^ 2 * h1
  have hd1_mul : d1 * (lam1 * (lam1 - lam0) ^ 2) = 0 := by
    linear_combination heqB - lam1 * heqA
  have hlam1_ne : lam1 ≠ 0 := Complex.exp_ne_zero _
  have hlam0_ne : lam0 ≠ 0 := Complex.exp_ne_zero _
  have hdiff_ne : lam1 - lam0 ≠ 0 := sub_ne_zero.mpr exp_I_one_div_four_ne_exp_I_one_div_eight
  have hd1 : d1 = 0 :=
    (mul_eq_zero.mp hd1_mul).resolve_right (mul_ne_zero hlam1_ne (pow_ne_zero 2 hdiff_ne))
  have hc1 : c1 = 0 := by
    rw [hd1] at heqA
    have hc1_mul : c1 * (lam1 - lam0) ^ 2 = 0 := by linear_combination heqA
    exact (mul_eq_zero.mp hc1_mul).resolve_right (pow_ne_zero 2 hdiff_ne)
  have hc0 : c0 = 0 := by
    rw [hc1] at h0
    have hc0_mul : (1 / 2 : ℂ) * c0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hc0_mul).resolve_left (by norm_num)
  have hd0 : d0 = 0 := by
    rw [hc0, hc1, hd1] at h1
    have hd0_mul : d0 * ((1 / 2 : ℂ) * lam0) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hd0_mul).resolve_right (mul_ne_zero (by norm_num) hlam0_ne)
  ext p
  rcases p with (k | k) | k <;> fin_cases k
  · simpa [c0] using congrArg Complex.re hc0
  · simpa [c1] using congrArg Complex.re hc1
  · simpa [c0] using congrArg Complex.im hc0
  · simpa [c1] using congrArg Complex.im hc1
  · simpa [d0] using congrArg Complex.im hd0
  · simpa [d1] using congrArg Complex.im hd1

/-- Strict positive definiteness of `whiteNoiseFimAlphaAlpha` on the `K = 1, N = 4, M = 1` witness
with unit noise variance `\sigma = 1`. -/
theorem witness_whiteNoiseFimAlphaAlpha_posDef :
    (whiteNoiseFimAlphaAlpha 1 witnessX witnessH witnessNu).PosDef := by
  have hsub := witness_fullFim_posDef.submatrix Sum.inl_injective
  have heq :
      (fullFim (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
        (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))).submatrix Sum.inl Sum.inl =
      fimAlphaAlpha (fun n ↦ (witnessX n : ℂ)) witnessH witnessNu
        (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [fullFim_def]
    rfl
  rw [heq, ← whiteNoiseFimAlphaAlpha_eq_fimAlphaAlpha one_ne_zero] at hsub
  have h := hsub.submatrix (sumFinTwoEquiv (Fin 2)).injective
  simpa [Matrix.reindex_apply] using h

/-- Strict positive definiteness of `whiteNoiseFimNuNu` on the `K = 1, N = 4, M = 1` witness
with unit noise variance `\sigma = 1`. -/
theorem witness_whiteNoiseFimNuNu_posDef :
    (whiteNoiseFimNuNu 1 witnessX witnessH witnessAlpha witnessNu).PosDef := by
  have hsub := witness_fullFim_posDef.submatrix Sum.inr_injective
  have heq :
      (fullFim (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
        (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))).submatrix Sum.inr Sum.inr =
      fimNuNu (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
        (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [fullFim_def]
    rfl
  rw [heq, ← whiteNoiseFimNuNu_eq_fimNuNu one_ne_zero] at hsub
  have h := hsub.submatrix (unitProdEquiv (Fin 2)).injective
  simpa [Matrix.reindex_apply] using h

/-- The `K = 1, N = 4, M = 1` hidden-target witness lies in `IsNonsingularChannel`. -/
theorem witness_isNonsingularChannel :
    IsNonsingularChannel 1 witnessX witnessAlpha witnessNu witnessH := by
  rw [isNonsingularChannel_def]
  exact ⟨witness_whiteNoiseFimAlphaAlpha_posDef, witness_whiteNoiseFimNuNu_posDef⟩

/-- Instantiation of the Section IV A-optimality trace lower bound on the `K = 1, N = 4, M = 1`
hidden-target witness: `0 < f(h) ≤ Tr(fullFim⁻¹)`. -/
theorem witness_aOptimality_le_fullFim_inv_trace :
    0 < aOptimalityObjective 1 witnessX witnessAlpha witnessNu witnessH ∧
      aOptimalityObjective 1 witnessX witnessAlpha witnessNu witnessH ≤
        (fullFim (fun n ↦ (witnessX n : ℂ)) witnessH witnessAlpha witnessNu
          (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)))⁻¹.trace :=
  ⟨aOptimalityObjective_pos witness_isNonsingularChannel,
    aOptimalityObjective_le_fullFim_inv_trace one_ne_zero _ _ _ _ witness_fullFim_posDef⟩

/-- Concrete non-degenerate (`K = 1, N = 4, M = 1`) witness proving non-vacuity of `IsAoStep`
with positive Lagrange multiplier `η = 1`. -/
theorem witness_exists_isAoStep :
    ∃ h' φ', IsAoStep 1 witnessX witnessAlpha witnessNu
      (fun _ ↦ nlosPathKernel (ulaSteeringVec 1 1 1 0) (ulaSteeringVec 1 1 1 0))
      (fun _ ↦ 1) witnessH h' (fun _ ↦ witnessPhi) φ' :=
  exists_isAoStep 1 witnessX witnessAlpha witnessNu
    (fun _ ↦ nlosPathKernel (ulaSteeringVec 1 1 1 0) (ulaSteeringVec 1 1 1 0))
    (fun _ ↦ 1) (fun _ ↦ one_pos) witnessH witness_isNonsingularChannel (fun _ ↦ witnessPhi)

/-- Concrete non-degenerate (`K = 1, N = 4, M = 1`) witness proving non-vacuity of
`IsAoTrajectory` with positive Lagrange multiplier `η = 1`. -/
theorem witness_exists_isAoTrajectory :
    ∃ hSeq φSeq, hSeq 0 = witnessH ∧ φSeq 0 = (fun _ ↦ witnessPhi) ∧
      IsAoTrajectory 1 witnessX witnessAlpha witnessNu
        (fun _ ↦ nlosPathKernel (ulaSteeringVec 1 1 1 0) (ulaSteeringVec 1 1 1 0))
        (fun _ ↦ 1) hSeq φSeq :=
  exists_isAoTrajectory 1 witnessX witnessAlpha witnessNu
    (fun _ ↦ nlosPathKernel (ulaSteeringVec 1 1 1 0) (ulaSteeringVec 1 1 1 0))
    (fun _ ↦ 1) (fun _ ↦ one_pos) witnessH witness_isNonsingularChannel (fun _ ↦ witnessPhi)

/-! ### 4. Compiling Errata Counterexamples (`\label{lem:submat}` & `\label{eq:f2}`) -/

/-- **Erratum 1 counterexample**: Theorem 1 (`\label{lem:submat}`, lines 238–243) states the
dimensions of `\mathbf{F}_{\tilde{\boldsymbol{\alpha}},\tilde{\boldsymbol{\alpha}}}` and
`\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}` as `2K \times 2K` and `K \times K`, whereas for
any `K \ge 0` the LoS + `K`-IRS parameter blocks have cardinalities `2(K + 1)` and `K + 1`
(in particular for `K = 0`, `2K = 0` and `K = 0` whereas the LoS FIM blocks have size `2 × 2`
and `1 × 1`). -/
theorem erratum1_dim_mismatch (K : ℕ) :
    Fintype.card (Fin (K + 1) ⊕ Fin (K + 1)) = 2 * (K + 1) ∧
      Fintype.card (Fin (K + 1) ⊕ Fin (K + 1)) ≠ 2 * K ∧
      Fintype.card (Fin (K + 1)) ≠ K := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- **Erratum 2 counterexample**: Section IV (`\label{eq:f2}`, line 396) writes
`\boldsymbol{\alpha} \otimes \mathbf{I}_K` inside `\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}`.
Since `\boldsymbol{\alpha} \in \mathbb{C}^{K+1}`, `\boldsymbol{\alpha} \otimes \mathbf{I}_K` has
`(K + 1)K` rows and `K` columns, which never equals the `(K + 1)` column cardinality of
`\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}` (`Fin (K + 1)`). -/
theorem erratum2_dim_mismatch (K : ℕ) :
    Fintype.card (Fin (K + 1) × Fin K) ≠ Fintype.card (Fin (K + 1) × Fin (K + 1)) ∧
      Fintype.card (Fin K) ≠ Fintype.card (Fin (K + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  constructor
  · intro h
    have hlt : (K + 1) * K < (K + 1) * (K + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (Nat.succ_pos K)
    omega
  · omega

end Papers.arxiv_2210_05812

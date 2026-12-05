module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.ExactMRTSINR
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Refutations of Theorem 1 (Eqs. (20)--(21)) Across MRT, ZF, and MMSE Precoding

Formal standard-Lean-axioms refutations of `JUAM.tex` Theorem 1 (`\label{closeun}` Eq. (20),
`\label{closemu}` Eq. (21), lines 786--825) for all three precoding schemes (`MRT`, `ZF`, `MMSE`)
and both Eq. (8) average-power normalization and the literal Eq. (12)/(14) precoders:

* **MRT**:
  - `disproof_theorem1_eq20_mrt`, `disproof_theorem1_eq21_mrt_missingL`: even under RAU-homogeneous
    fading (`N = 2, L = 2`), Eq. (20) and Eq. (21) omit a factor of `L` in the interference
    denominators (`8/9 < 4/3`).
  - `disproof_theorem1_eq21_mrt_inhomogeneous`: even with `L = 1` (`N = 4`), non-proportional RAU
    gains cause strict Cauchy--Schwarz loss in the numerator (`16/25 < 20/25`, refuting
    `JUAM.tex:1714-1727`).
* **ZF**:
  - Exact RAU-homogeneous closed-form UatF SINRs `exactUnicastSINR_zf_of_homogeneous`,
    `exactUnicastSINRZFLit_of_homogeneous`, `exactMulticastSINR_zf_of_singleton`, and
    `exactMulticastSINRZFLit_of_singleton` (`unicastSINR_zf_eq_of_homogeneous`, etc.), showing the
    `1/N` signal-numerator loss under Eq. (8) normalization and the true `N * (β - λ)` vs `β / L`
    interference structure.
  - `disproof_theorem1_eq20_zf`, `disproof_theorem1_eq20_zfLit`,
    `disproof_theorem1_eq21_zf`, `disproof_theorem1_eq21_zfLit`: strict counterexamples under
    `StandingHypotheses`.
* **MMSE**:
  - Exact second-moment `L²` integrability of MMSE channel-precoder inner products via fourth
    moments of `sqNorm₂` and `sqNorm₂_precodeDirMMSE_le`.
  - `disproof_theorem1_eq20_mmse`, `disproof_theorem1_eq20_mmseLit`,
    `disproof_theorem1_eq21_mmse`, `disproof_theorem1_eq21_mmseLit`: strict counterexamples via
    `uatfUnicastSINR_le_cauchySchwarz` and `uatfMulticastSINR_le_cauchySchwarz`.

## Source correspondence

* `JUAM.tex` Section IV (`\label{closeun}`, Theorem 1 at lines 786--825) and
  Appendix A (lines 1431--1729).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. MRT Counterexamples to Eqs. (20)--(21) -/

private lemma standingHypotheses_const {N L T : ℕ} {b e pU pD qU qD sU sD : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hdim : 2 < N * L) (hT : 2 < T)
    (hb : 0 < b) (he : 0 < e) (hpU : 0 < pU) (hpD : 0 < pD)
    (hqU : 0 < qU) (hqD : 0 < qD) (hsU : 0 < sU) (hsD : 0 < sD) :
    StandingHypotheses N L 1 1 2 T (fun _ ↦ 1) (fun _ _ ↦ b) (fun _ _ _ ↦ e)
      (fun _ ↦ pU) (fun _ ↦ pD) (fun _ _ ↦ qU) (fun _ ↦ qD) sU sD
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [standingHypotheses_iff]
  exact ⟨hN, hL, by omega, by omega, fun _ ↦ by omega, by omega, hT, hdim,
    fun _ _ ↦ hb, fun _ _ _ ↦ he, fun _ ↦ hpU, fun _ ↦ hpD, fun _ _ ↦ hqU,
    fun _ ↦ hqD, hsU, hsD, by simp⟩

/-- Formal disproof of Theorem 1 Eq. (20) for MRT precoding:
on a valid `StandingHypotheses` configuration with `N = 2` homogeneous RAUs and `L = 2`
antennas per RAU, the true MRT unicast SINR is `8/9 < 4/3 = claimedUnicastSINR .mrt`. -/
theorem disproof_theorem1_eq20_mrt :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      unicastSINR .mrt (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k <
        claimedUnicastSINR .mrt (L := L) tau beta pUl pDl qDl sigmaUlSq sigmaDlSq k := by
  let K : Fin 1 → ℕ := fun _ ↦ 1
  let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let eta : (m : Fin 1) → Fin (K m) → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 2 2 1 1 2 10 K beta eta pUl pDl qUl qDl 1 1 Phi :=
    standingHypotheses_const (by omega) (by omega) (by omega) (by omega) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨2, 2, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 1, Phi, 0, hH, ?_⟩
  rw [unicastSINR_mrt_eq hH 0, exactUnicastSINR_mrt_def, claimedUnicastSINR_def]
  simp only [thetaSum_def, upsilonSum_def, lambdaCoeff_def, muCoeff_def, claimedFactorJ_mrt]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num [beta, eta, pUl, pDl, qUl, qDl]

/-- Formal disproof of Theorem 1 Eq. (21) for MRT precoding in the
RAU-homogeneous regime (`N = 2, L = 2`): missing `L` factor in the denominator gives
`8/9 < 4/3 = claimedMulticastSINR .mrt`. -/
theorem disproof_theorem1_eq21_mrt_missingL :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
      (m : Fin M) (k : Fin (K m)),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      multicastSINR .mrt (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k <
        claimedMulticastSINR .mrt (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  let K : Fin 1 → ℕ := fun _ ↦ 1
  let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let eta : (m : Fin 1) → Fin (K m) → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 2 2 1 1 2 10 K beta eta pUl pDl qUl qDl 1 1 Phi :=
    standingHypotheses_const (by omega) (by omega) (by omega) (by omega) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨2, 2, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 1, Phi, 0, 0, hH, ?_⟩
  rw [multicastSINR_mrt_eq hH 0 0, exactMulticastSINR_mrt_def, claimedMulticastSINR_def]
  simp only [thetaSum_def, upsilonSum_def, zetaSum_def, lambdaCoeff_def, xiCoeff_def,
    muCoeff_def, claimedFactorJ_mrt]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num [beta, eta, pUl, pDl, qUl, qDl]
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  nlinarith

/-- Formal disproof of Theorem 1 Eq. (21) for MRT precoding with
`L = 1` (`N = 4` RAUs, `K 0 = 2` users in the group) isolating the pure RAU-sum Cauchy--Schwarz
slip in `JUAM.tex:1714-1727`: `(∑ √(ξ μ))^2 / υ < ζ`, giving exact MRT multicast SINR
`16/25 < 20/25 = claimedMulticastSINR .mrt`. -/
theorem disproof_theorem1_eq21_mrt_inhomogeneous :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
      (m : Fin M) (k : Fin (K m)),
      L = 1 ∧
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      multicastSINR .mrt (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k <
        claimedMulticastSINR .mrt (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  let K : Fin 1 → ℕ := fun _ ↦ 2
  let beta : Fin 4 → Fin 1 → ℝ := fun _ _ ↦ 1
  let eta : (m : Fin 1) → Fin (K m) → Fin 4 → ℝ :=
    fun _ k ↦ if k = 0 then ![1, 1, 3, 3] else ![3, 3, 1, 1]
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1 / 2
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 4 1 1 1 2 10 K beta eta pUl pDl qUl qDl 1 1 Phi := by
    rw [standingHypotheses_iff]
    refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by dsimp [K]; omega, by omega,
      by omega, by omega, fun _ _ ↦ by norm_num, ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, by norm_num, by simp [Phi]⟩
    intro m k n
    fin_cases m; fin_cases k <;> fin_cases n <;> norm_num [eta]
  have hsumK : ∀ f : Fin (K 0) → ℝ, (∑ j : Fin (K 0), f j) = f 0 + f 1 := fun f ↦ by
    change ∑ j : Fin 2, f j = f 0 + f 1
    exact Fin.sum_univ_two f
  refine ⟨4, 1, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 1, Phi, 0, 0, rfl, hH, ?_⟩
  rw [multicastSINR_mrt_eq hH 0 0, exactMulticastSINR_mrt_def, claimedMulticastSINR_def]
  simp only [thetaSum_def, upsilonSum_def, zetaSum_def, lambdaCoeff_def, xiCoeff_def,
    muCoeff_def, claimedFactorJ_mrt, Fin.sum_univ_one, Fin.sum_univ_four]
  simp_rw [hsumK]
  norm_num [beta, eta, pUl, pDl, qUl, qDl]
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs144 : Real.sqrt 144 = 12 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs16, hs25, hs144]
  norm_num

/-! ### 2. Exact Homogeneous ZF Closed-Form SINRs and Disproofs -/

/-- Exact finite-`(N, L)` closed-form unicast UatF SINR for Eq. (8)-normalized ZF precoding in the
RAU-homogeneous regime (`β_{n,k} = bK`, `λ_{n,u} = dU u`, `μ_{n,m} = dM m`). -/
@[expose] noncomputable def exactUnicastSINR_zf_of_homogeneous {N L U M tau : ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl pDl : Fin U → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (bK : ℝ) (dU : Fin U → ℝ) (k : Fin U) : ℝ :=
  (((N * L - M - U : ℕ) : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k / (N : ℝ)) /
    (sigmaDlSq + (bK - dU k) * ((∑ u : Fin U, pDl u) + ∑ r : Fin M, qDl r))

/-- Exact finite-`(N, L)` closed-form unicast UatF SINR for the literal Eq. (12) ZF precoders in
the RAU-homogeneous regime. -/
@[expose] noncomputable def exactUnicastSINRZFLit_of_homogeneous {N L U M tau : ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl pDl : Fin U → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (bK : ℝ) (dU : Fin U → ℝ) (k : Fin U) : ℝ :=
  (((N * L - M - U : ℕ) : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k) /
    (sigmaDlSq + (N : ℝ) * (bK - dU k) * ((∑ u : Fin U, pDl u) + ∑ r : Fin M, qDl r))

/-- Exact finite-`(N, L)` closed-form multicast UatF SINR for Eq. (8)-normalized ZF precoding in
the RAU-homogeneous regime when multicast group `m` has size `K m = 1`. -/
@[expose] noncomputable def exactMulticastSINR_zf_of_singleton {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pDl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (eM xiK : ℝ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  (((N * L - M - U : ℕ) : ℝ) * qDl m * zetaSum tau qUl sigmaUlSq eta m k / (N : ℝ)) /
    (sigmaDlSq + (eM - xiK) * ((∑ u : Fin U, pDl u) + ∑ r : Fin M, qDl r))

/-- Exact finite-`(N, L)` closed-form multicast UatF SINR for the literal Eq. (12) ZF precoders in
the RAU-homogeneous regime when multicast group `m` has size `K m = 1`. -/
@[expose] noncomputable def exactMulticastSINRZFLit_of_singleton {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pDl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (eM xiK : ℝ) (m : Fin M) (k : Fin (K m)) : ℝ :=
  (((N * L - M - U : ℕ) : ℝ) * qDl m * zetaSum tau qUl sigmaUlSq eta m k) /
    (sigmaDlSq + (N : ℝ) * (eM - xiK) * ((∑ u : Fin U, pDl u) + ∑ r : Fin M, qDl r))

private lemma integral_sqNorm₂_precodeDirZF_hom {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (j : Fin (U + M)) :
    Integrable (fun ω ↦ sqNorm₂ (precodeDirZF (hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω) j))
      (uplinkMeasure N L U M tau K sigmaUlSq) ∧
    ∫ ω, sqNorm₂ (precodeDirZF (hatQ (N := N) (L := L) (U := U) (M := M)
        (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq Phi ω) j)
      ∂uplinkMeasure N L U M tau K sigmaUlSq =
      1 / (((N * L - M - U : ℕ) : ℝ) * homogeneousDiag dU dM j) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.1.ne'
  rcases hj : finSumFinEquiv.symm j with u | m
  · have hjeq : j = Fin.castAdd M u := by simpa [finSumFinEquiv.symm_apply_eq] using hj
    subst hjeq
    have hint := integrable_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous (sigmaDlSq := sigmaDlSq)
      hH hdU hdM u
    have hval := integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous (sigmaDlSq := sigmaDlSq)
      hH hdU hdM u
    have hθ : thetaSum tau pUl sigmaUlSq beta u = (N : ℝ) * dU u := by
      rw [thetaSum_def]; simp [hdU]
    simp only [unicastPrecodeDir_def, precodeDir_zf, hθ] at hint hval
    refine ⟨hint, ?_⟩
    rw [hval, homogeneousDiag_castAdd]
    field_simp [hN0]
  · have hjeq : j = Fin.natAdd U m := by simpa [finSumFinEquiv.symm_apply_eq] using hj
    subst hjeq
    have hint := integrable_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous (sigmaDlSq := sigmaDlSq)
      hH hdU hdM m
    have hval := integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous (sigmaDlSq := sigmaDlSq)
      hH hdU hdM m
    have hυ : upsilonSum tau qUl sigmaUlSq eta m = (N : ℝ) * dM m := by
      rw [upsilonSum_def]; simp [hdM]
    simp only [multicastPrecodeDir_def, precodeDir_zf, hυ] at hint hval
    refine ⟨hint, ?_⟩
    rw [hval, homogeneousDiag_natAdd]
    field_simp [hN0]

private lemma integral_dot_zf_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    {X E : UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ}
    {Afn : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) → Fin (N * L) → ℂ}
    {eVar α : ℝ} (heVar : 0 ≤ eVar)
    (hE_law : HasLaw E (properComplexGaussianMeasure 0 (Matrix.diagonal fun _ ↦ (eVar : ℂ)))
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (hAfn : Measurable Afn)
    (hEF : IndepFun E (fun ω ↦ (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
      fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω))
      (uplinkMeasure N L U M tau K sigmaUlSq))
    (j₀ : Fin (U + M))
    (hX_split : ∀ ω, X ω =
      Afn (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
        fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω) + E ω)
    (hA_col : ∀ ω, Afn (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
        fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω) =
      (α : ℂ) • matrixCol (hatQ beta eta pUl qUl sigmaUlSq Phi ω) j₀)
    (j : Fin (U + M)) (s : ℝ) :
    ∫ ω, star (X ω) ⬝ᵥ ((s : ℂ) • precodeDirZF (hatQ beta eta pUl qUl sigmaUlSq Phi ω) j)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (if j₀ = j then ((α * s : ℝ) : ℂ) else 0) ∧
    ∫ ω, ‖star (X ω) ⬝ᵥ ((s : ℂ) • precodeDirZF (hatQ beta eta pUl qUl sigmaUlSq Phi ω) j)‖ ^ 2
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (if j₀ = j then (α * s) ^ 2 else 0) +
        eVar * (s ^ 2 / (((N * L - M - U : ℕ) : ℝ) * homogeneousDiag dU dM j)) := by
  let μ := uplinkMeasure N L U M tau K sigmaUlSq
  let hatF : UplinkSampleSpace N L U M K tau →
      (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) :=
    fun ω ↦ (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
      fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω)
  have hhatF_meas : Measurable hatF :=
    (Measurable.of_eval fun v ↦ measurable_unicastChannelHat beta pUl sigmaUlSq Phi v).prodMk
      (Measurable.of_eval fun m ↦ measurable_multicastGroupChannelHat eta qUl sigmaUlSq Phi m)
  let V : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) → Fin (N * L) → ℂ :=
    fun p ↦ (s : ℂ) • precodeDirZF (hatQOfHatChannels p) j
  have hV_meas : Measurable V :=
    ((measurable_precodeDir .zf sigmaDlSq j).comp measurable_hatQOfHatChannels).const_smul (s : ℂ)
  have hV_eq : ∀ ω, V (hatF ω) =
      (s : ℂ) • precodeDirZF (hatQ beta eta pUl qUl sigmaUlSq Phi ω) j := fun _ ↦ rfl
  have hae_det := ae_isUnit_det_hatQ_gram_of_homogeneous hH hdU hdM
  have hae_dot : (fun ω ↦ star (Afn (hatF ω)) ⬝ᵥ V (hatF ω)) =ᵐ[μ]
      fun _ ↦ (if j₀ = j then ((α * s : ℝ) : ℂ) else 0) := by
    filter_upwards [hae_det] with ω hdet
    rw [hA_col ω, hV_eq ω, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      conjTranspose_mul_precodeDirZF hdet j₀ j]
    by_cases hj : j₀ = j
    · subst hj; simp [Complex.ofReal_mul]
    · simp [hj]
  have hae_dot_sq : (fun ω ↦ ‖star (Afn (hatF ω)) ⬝ᵥ V (hatF ω)‖ ^ 2) =ᵐ[μ]
      fun _ ↦ (if j₀ = j then (α * s) ^ 2 else 0) := by
    filter_upwards [hae_dot] with ω hω
    rw [hω]
    by_cases hj : j₀ = j
    · subst hj; simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hj]
  have hZ1_sq_int : Integrable (fun ω ↦ ‖star (Afn (hatF ω)) ⬝ᵥ V (hatF ω)‖ ^ 2) μ :=
    (integrable_const _).congr hae_dot_sq.symm
  have hdir_moms := integral_sqNorm₂_precodeDirZF_hom hH hdU hdM j
  have hV_sq_int : Integrable (fun ω ↦ sqNorm₂ (V (hatF ω))) μ := by
    have hpt : (fun ω ↦ sqNorm₂ (V (hatF ω))) =
        fun ω ↦ s ^ 2 * sqNorm₂ (precodeDirZF (hatQ beta eta pUl qUl sigmaUlSq Phi ω) j) := by
      funext ω
      rw [hV_eq ω, sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hpt]
    exact hdir_moms.1.const_mul (s ^ 2)
  have hV2_int : ∀ i : Fin (N * L), Integrable (fun ω ↦ ‖V (hatF ω) i‖ ^ 2) μ := fun i ↦ by
    have hmeas : Measurable (fun ω ↦ ‖V (hatF ω) i‖ ^ 2) :=
      ((continuous_norm.comp (continuous_apply (A := fun _ : Fin (N * L) ↦ ℂ) i)).pow
        2).measurable.comp (hV_meas.comp hhatF_meas)
    refine Integrable.mono' hV_sq_int hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sqNorm₂_def]
    exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (‖V (hatF ω) r‖)) (Finset.mem_univ i)
  have hself := integral_norm_add_dotProduct_sq_of_indepFun (fun _ ↦ heVar) hE_law hhatF_meas hEF
    hAfn hV_meas hZ1_sq_int hV2_int
  have hX_fn : (fun ω ↦ Afn (hatF ω) + E ω) = X := funext fun ω ↦ (hX_split ω).symm
  have h1 : ∫ ω, star (X ω) ⬝ᵥ V (hatF ω) ∂μ =
      if j₀ = j then ((α * s : ℝ) : ℂ) else 0 := by
    rw [← hX_fn, hself.2.2.1, integral_congr_ae hae_dot, integral_const]
    simp [μ]
  have hsum_V2 : ∑ i : Fin (N * L), eVar * ∫ ω, ‖V (hatF ω) i‖ ^ 2 ∂μ =
      eVar * (s ^ 2 / (((N * L - M - U : ℕ) : ℝ) * homogeneousDiag dU dM j)) := by
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hV2_int i]
    have hsq : (fun ω ↦ ∑ i : Fin (N * L), ‖V (hatF ω) i‖ ^ 2) =
        fun ω ↦ s ^ 2 * sqNorm₂ (precodeDirZF (hatQ beta eta pUl qUl sigmaUlSq Phi ω) j) := by
      funext ω
      rw [← sqNorm₂_def, hV_eq ω, sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsq, integral_const_mul, hdir_moms.2]
    ring
  have h2 : ∫ ω, ‖star (X ω) ⬝ᵥ V (hatF ω)‖ ^ 2 ∂μ =
      (if j₀ = j then (α * s) ^ 2 else 0) +
        eVar * (s ^ 2 / (((N * L - M - U : ℕ) : ℝ) * homogeneousDiag dU dM j)) := by
    rw [← hX_fn, hself.2.2.2, integral_congr_ae hae_dot_sq, integral_const, hsum_V2]
    simp [μ]
  exact ⟨h1, h2⟩

private theorem unicastSINR_zf_core {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ} {bK : ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (k : Fin U) (hbK : ∀ n, beta n k = bK)
    (sU : Fin U → ℝ) (sM : Fin M → ℝ) :
    uatfUnicastSINR beta sigmaUlSq sigmaDlSq
        (fun u ω ↦ (sU u : ℂ) • unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
        (fun r ω ↦ (sM r : ℂ) • multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω) k =
      (sU k ^ 2) /
        (sigmaDlSq + (bK - dU k) *
          ((∑ u : Fin U, sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) +
            ∑ r : Fin M, sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r))) := by
  have hH' := hH
  rcases hH with ⟨hN, hL, hU, hM, hK, htau_ge, hT, hdim, hβ, hη, hpUl, hpDl, hqUl, hqDl, hσUl,
    hσDl, hPhi⟩
  have htau : 0 < tau := by omega
  have hβ0 : ∀ n u, 0 ≤ beta n u := fun n u ↦ (hβ n u).le
  have hp0 : ∀ u, 0 ≤ pUl u := fun u ↦ (hpUl u).le
  have hn0 : Fin N := ⟨0, hN⟩
  have hlamk : ∀ n, lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) = dU k := fun n ↦ hdU n k
  have heVar : 0 ≤ bK - dU k := by
    rw [← hbK hn0, ← hlamk hn0]
    exact sub_nonneg.mpr (lambdaCoeff_lt_beta htau (hpUl k) hσUl (hβ hn0 k)).le
  have hE_law : HasLaw (unicastChannelError (K := K) (tau := tau) beta pUl sigmaUlSq Phi k)
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun _ : Fin (N * L) ↦ ((bK - dU k : ℝ) : ℂ)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
    have h0 := hasLaw_unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) hβ0 hp0 hσUl hPhi k
    have hcov : antennaCov N L (fun n ↦ beta n k - lambdaCoeff tau (pUl k) sigmaUlSq (beta n k)) =
        Matrix.diagonal fun _ : Fin (N * L) ↦ ((bK - dU k : ℝ) : ℂ) := by
      rw [antennaCov_def]
      congr 1; funext i
      rw [hlamk (rauOf N L i), hbK (rauOf N L i)]
    rwa [hcov] at h0
  have hEF := indepFun_unicastChannelError_of_hatChannels (L := L) (eta := eta) (qUl := qUl)
    hβ0 hp0 hσUl hPhi k id measurable_id
  have hsplit : ∀ ω : UplinkSampleSpace N L U M K tau,
      unicastChannel beta k ω =
        (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦ p.1 k)
          (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
            fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω) +
          unicastChannelError beta pUl sigmaUlSq Phi k ω := fun ω ↦ by
    ext i; rw [Pi.add_apply, unicastChannelError_def, Pi.sub_apply]; ring
  have hAcol : ∀ ω : UplinkSampleSpace N L U M K tau,
      (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦ p.1 k)
          (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
            fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω) =
        ((1 : ℝ) : ℂ) • matrixCol (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.castAdd M k) := by
    intro ω; ext i; simp
  have hu_mom := fun u : Fin U ↦
    integral_dot_zf_homogeneous hH' hdU hdM heVar hE_law (measurable_pi_apply k |>.comp
      measurable_fst) hEF (Fin.castAdd M k) hsplit hAcol (Fin.castAdd M u) (sU u)
  have hr_mom := fun r : Fin M ↦
    integral_dot_zf_homogeneous hH' hdU hdM heVar hE_law (measurable_pi_apply k |>.comp
      measurable_fst) hEF (Fin.castAdd M k) hsplit hAcol (Fin.natAdd U r) (sM r)
  have hsig : ‖∫ ω, star (unicastChannel beta k ω) ⬝ᵥ
      ((sU k : ℂ) • unicastPrecodeDir .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi k ω)
      ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 = sU k ^ 2 := by
    have h1 := (hu_mom k).1
    simp only [unicastPrecodeDir_def, precodeDir_zf]
    rw [h1]
    simp [Complex.norm_real]
  have hsum_u :
      (∑ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
          ((sU u : ℂ) • unicastPrecodeDir .zf (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) =
        sU k ^ 2 + ∑ u : Fin U, (bK - dU k) *
          (sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) := by
    have hpt : ∀ u : Fin U, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
          ((sU u : ℂ) • unicastPrecodeDir .zf (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq =
        (if u = k then sU k ^ 2 else 0) +
          (bK - dU k) * (sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) := fun u ↦ by
      have h2 := (hu_mom u).2
      simp only [unicastPrecodeDir_def, precodeDir_zf, homogeneousDiag_castAdd,
        Fin.castAdd_inj, one_mul] at h2 ⊢
      rw [h2]
      by_cases huk : u = k
      · subst huk; simp
      · simp [huk, Ne.symm huk]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_r :
      (∑ r : Fin M, ∫ ω, ‖star (unicastChannel beta k ω) ⬝ᵥ
          ((sM r : ℂ) • multicastPrecodeDir .zf (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω)‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) =
        ∑ r : Fin M, (bK - dU k) * (sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 := (hr_mom r).2
    have hne : Fin.castAdd M k ≠ Fin.natAdd U r := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp only [multicastPrecodeDir_def, precodeDir_zf, homogeneousDiag_natAdd, hne,
      ↓reduceIte, zero_add] at h2 ⊢
    exact h2
  rw [uatfUnicastSINR_def, hsig, hsum_u, hsum_r]
  simp_rw [← Finset.mul_sum]
  congr 1
  ring

private lemma zf_hom_params {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m) :
    (N : ℝ) ≠ 0 ∧ (0 : ℝ) < (N * L - M - U : ℕ) ∧ (∀ u, 0 < dU u) ∧ (∀ r, 0 < dM r) ∧
      (∀ u, thetaSum tau pUl sigmaUlSq beta u = (N : ℝ) * dU u) ∧
      (∀ r, upsilonSum tau qUl sigmaUlSq eta r = (N : ℝ) * dM r) := by
  rcases hH with ⟨hN, hL, _, _, hK, htau_ge, _, hdim, hβ, hη, hpUl, _, hqUl, _, hσUl, _, _⟩
  have htau : 0 < tau := by omega
  have hn0 : Fin N := ⟨0, hN⟩
  refine ⟨Nat.cast_ne_zero.mpr hN.ne', Nat.cast_pos.mpr (by omega), fun u ↦ ?_, fun r ↦ ?_,
    fun u ↦ ?_, fun r ↦ ?_⟩
  · rw [← hdU hn0 u]; exact lambdaCoeff_pos htau (hpUl u) hσUl (hβ hn0 u)
  · rw [← hdM hn0 r]; exact muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j hn0) hσUl
  · rw [thetaSum_def]; simp [hdU]
  · rw [upsilonSum_def]; simp [hdM]

private lemma zf_hom_norm_scales {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m) :
    let sU : Fin U → ℝ := fun u ↦ Real.sqrt (pDl u /
      ∫ ω, sqNorm₂ (unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq)
    let sM : Fin M → ℝ := fun r ↦ Real.sqrt (qDl r /
      ∫ ω, sqNorm₂ (multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω) ∂uplinkMeasure N L U M tau K sigmaUlSq)
    (∀ u, sU u ^ 2 = pDl u * (((N * L - M - U : ℕ) : ℝ) * dU u)) ∧
      (∀ r, sM r ^ 2 = qDl r * (((N * L - M - U : ℕ) : ℝ) * dM r)) ∧
      (∑ u : Fin U, sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) = ∑ u : Fin U, pDl u ∧
      (∑ r : Fin M, sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r)) = ∑ r : Fin M, qDl r := by
  obtain ⟨hN0, hA_pos, hdU_pos, hdM_pos, hθ_eq, hυ_eq⟩ := zf_hom_params hH hdU hdM
  have hpDl : ∀ u, 0 < pDl u := hH.2.2.2.2.2.2.2.2.2.2.2.1
  have hqDl : ∀ r, 0 < qDl r := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsU : ∀ u, (Real.sqrt (pDl u /
      ∫ ω, sqNorm₂ (unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq)) ^ 2 =
      pDl u * (((N * L - M - U : ℕ) : ℝ) * dU u) := fun u ↦ by
    rw [integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous hH hdU hdM u, hθ_eq u]
    have hnn : 0 ≤ pDl u / ((N : ℝ) / (((N * L - M - U : ℕ) : ℝ) * ((N : ℝ) * dU u))) := by
      have := (hpDl u).le; have := (hdU_pos u).le; positivity
    rw [Real.sq_sqrt hnn]
    have hdu := (hdU_pos u).ne'
    field_simp [hN0, hA_pos.ne', hdu]
  have hsM : ∀ r, (Real.sqrt (qDl r /
      ∫ ω, sqNorm₂ (multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq)) ^ 2 =
      qDl r * (((N * L - M - U : ℕ) : ℝ) * dM r) := fun r ↦ by
    rw [integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous hH hdU hdM r, hυ_eq r]
    have hnn : 0 ≤ qDl r / ((N : ℝ) / (((N * L - M - U : ℕ) : ℝ) * ((N : ℝ) * dM r))) := by
      have := (hqDl r).le; have := (hdM_pos r).le; positivity
    rw [Real.sq_sqrt hnn]
    have hdm := (hdM_pos r).ne'
    field_simp [hN0, hA_pos.ne', hdm]
  refine ⟨hsU, hsM, Finset.sum_congr rfl fun u _ ↦ ?_, Finset.sum_congr rfl fun r _ ↦ ?_⟩
  · rw [hsU u]; have hdu := (hdU_pos u).ne'; field_simp [hA_pos.ne', hdu]
  · rw [hsM r]; have hdm := (hdM_pos r).ne'; field_simp [hA_pos.ne', hdm]

private lemma zf_hom_lit_sums {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m) :
    let sU : Fin U → ℝ := fun u ↦ Real.sqrt
      (((N * L - M - U : ℕ) : ℝ) * pDl u * thetaSum tau pUl sigmaUlSq beta u)
    let sM : Fin M → ℝ := fun r ↦ Real.sqrt
      (((N * L - M - U : ℕ) : ℝ) * qDl r * upsilonSum tau qUl sigmaUlSq eta r)
    (∀ u, sU u ^ 2 = ((N * L - M - U : ℕ) : ℝ) * pDl u * thetaSum tau pUl sigmaUlSq beta u) ∧
      (∀ r, sM r ^ 2 = ((N * L - M - U : ℕ) : ℝ) * qDl r * upsilonSum tau qUl sigmaUlSq eta r) ∧
      (∑ u : Fin U, sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) = (N : ℝ) * ∑ u : Fin U, pDl u ∧
      (∑ r : Fin M, sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r)) =
        (N : ℝ) * ∑ r : Fin M, qDl r := by
  obtain ⟨_, hA_pos, hdU_pos, hdM_pos, hθ_eq, hυ_eq⟩ := zf_hom_params hH hdU hdM
  rcases hH with ⟨hN, _, _, _, hK, htau_ge, _, _, hβ, hη, hpUl, hpDl, hqUl, hqDl, hσUl, _, _⟩
  have htau : 0 < tau := by omega
  have hsU : ∀ u, Real.sqrt (((N * L - M - U : ℕ) : ℝ) * pDl u *
      thetaSum tau pUl sigmaUlSq beta u) ^ 2 =
      ((N * L - M - U : ℕ) : ℝ) * pDl u * thetaSum tau pUl sigmaUlSq beta u := fun u ↦
    Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpDl u).le)
      (thetaSum_pos hN htau hpUl hσUl hβ u).le)
  have hsM : ∀ r, Real.sqrt (((N * L - M - U : ℕ) : ℝ) * qDl r *
      upsilonSum tau qUl sigmaUlSq eta r) ^ 2 =
      ((N * L - M - U : ℕ) : ℝ) * qDl r * upsilonSum tau qUl sigmaUlSq eta r := fun r ↦
    Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hqDl r).le)
      (upsilonSum_pos hN htau hK hqUl hσUl hη r).le)
  refine ⟨hsU, hsM, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hsU u, hθ_eq u]; have hdu := (hdU_pos u).ne'; field_simp [hA_pos.ne', hdu]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsM r, hυ_eq r]; have hdm := (hdM_pos r).ne'; field_simp [hA_pos.ne', hdm]

private noncomputable def zfNormScaleU {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) : Fin U → ℝ :=
  fun u ↦ Real.sqrt (pDl u /
    ∫ ω, sqNorm₂ (unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq)

private noncomputable def zfNormScaleM {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) : Fin M → ℝ :=
  fun r ↦ Real.sqrt (qDl r /
    ∫ ω, sqNorm₂ (multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω) ∂uplinkMeasure N L U M tau K sigmaUlSq)

private noncomputable def zfLitScaleU {N L U M tau : ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl pDl : Fin U → ℝ) (sigmaUlSq : ℝ) : Fin U → ℝ :=
  fun u ↦ Real.sqrt (((N * L - M - U : ℕ) : ℝ) * pDl u * thetaSum tau pUl sigmaUlSq beta u)

private noncomputable def zfLitScaleM {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (qDl : Fin M → ℝ) (sigmaUlSq : ℝ) : Fin M → ℝ :=
  fun r ↦ Real.sqrt (((N * L - M - U : ℕ) : ℝ) * qDl r * upsilonSum tau qUl sigmaUlSq eta r)

private lemma unicastPrecode_zf_eq_smul {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (hpDl : ∀ u, 0 < pDl u) :
    unicastPrecode .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi =
      fun u ω ↦ (zfNormScaleU (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl sigmaUlSq sigmaDlSq Phi u : ℂ) •
          unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω := by
  funext u ω
  rw [unicastPrecode_def, normalizedPrecoder_def]
  dsimp only [zfNormScaleU]
  rw [Real.sqrt_div (hpDl u).le]

private lemma multicastPrecode_zf_eq_smul {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (hqDl : ∀ r, 0 < qDl r) :
    multicastPrecode .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi =
      fun r ω ↦ (zfNormScaleM (L := L) (K := K) (tau := tau)
        beta eta pUl qUl qDl sigmaUlSq sigmaDlSq Phi r : ℂ) •
          multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω := by
  funext r ω
  rw [multicastPrecode_def, normalizedPrecoder_def]
  dsimp only [zfNormScaleM]
  rw [Real.sqrt_div (hqDl r).le]

/-- Exact closed-form unicast UatF SINR for Eq. (8)-normalized ZF precoding in the RAU-homogeneous
regime (`JUAM.tex` Eq. (20) true value, exhibiting the missing `1/N` signal
factor and the true `(bK - dU k)` interference weight). -/
theorem unicastSINR_zf_eq_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ} {bK : ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (k : Fin U) (hbK : ∀ n, beta n k = bK) :
    unicastSINR .zf (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      exactUnicastSINR_zf_of_homogeneous (L := L) (M := M) (tau := tau) beta pUl pDl qDl
        sigmaUlSq sigmaDlSq bK dU k := by
  obtain ⟨hN0, _, _, _, hθ_eq, _⟩ := zf_hom_params hH hdU hdM
  obtain ⟨hsU_sq, _, hsu, hsr⟩ := zf_hom_norm_scales hH hdU hdM
  rw [unicastSINR_def, unicastPrecode_zf_eq_smul _ _ _ _ _ _ _ _ hH.2.2.2.2.2.2.2.2.2.2.2.1,
    multicastPrecode_zf_eq_smul _ _ _ _ _ _ _ _ hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [unicastSINR_zf_core hH hdU hdM k hbK _ _, exactUnicastSINR_zf_of_homogeneous]
  have hnum : zfNormScaleU (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl sigmaUlSq sigmaDlSq Phi k ^ 2 =
      ((N * L - M - U : ℕ) : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k / (N : ℝ) := by
    change (Real.sqrt _) ^ 2 = _
    rw [hsU_sq k, hθ_eq k]; field_simp [hN0]
  rw [hnum]
  congr 1
  change sigmaDlSq + (bK - dU k) * ((∑ u, (Real.sqrt _) ^ 2 / _) + ∑ r, (Real.sqrt _) ^ 2 / _) = _
  rw [hsu, hsr]

/-- Exact closed-form unicast UatF SINR for the literal Eq. (12) ZF precoders in the
RAU-homogeneous regime. -/
theorem unicastSINRZFLit_eq_of_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ} {bK : ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (k : Fin U) (hbK : ∀ n, beta n k = bK) :
    unicastSINRZFLit (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k =
      exactUnicastSINRZFLit_of_homogeneous (L := L) (M := M) (tau := tau) beta pUl pDl qDl
        sigmaUlSq sigmaDlSq bK dU k := by
  obtain ⟨hsU_sq, _, hsu, hsr⟩ := zf_hom_lit_sums hH hdU hdM
  have hpreU : unicastPrecodeZFLit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi =
      fun u ω ↦ (zfLitScaleU (L := L) (M := M) (tau := tau) beta pUl pDl sigmaUlSq u : ℂ) •
        unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω := rfl
  have hpreM : multicastPrecodeZFLit (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi =
      fun r ω ↦ (zfLitScaleM (L := L) (M := M) (K := K) (tau := tau) eta qUl qDl sigmaUlSq r : ℂ) •
        multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω := rfl
  rw [unicastSINRZFLit_def, hpreU, hpreM,
    unicastSINR_zf_core hH hdU hdM k hbK _ _, exactUnicastSINRZFLit_of_homogeneous]
  change (Real.sqrt _) ^ 2 /
      (sigmaDlSq + (bK - dU k) * ((∑ u, (Real.sqrt _) ^ 2 / _) + ∑ r, (Real.sqrt _) ^ 2 / _)) = _
  rw [hsU_sq k, hsu, hsr]
  congr 1; ring

private theorem multicastSINR_zf_core_of_singleton {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ} {eM xiK : ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (m : Fin M) (k : Fin (K m)) (hKm : K m = 1)
    (heM : ∀ n, eta m k n = eM)
    (hxiK : ∀ n, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k = xiK)
    (sU : Fin U → ℝ) (sM : Fin M → ℝ) :
    uatfMulticastSINR eta sigmaUlSq sigmaDlSq
        (fun u ω ↦ (sU u : ℂ) • unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
        (fun r ω ↦ (sM r : ℂ) • multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω) m k =
      ((sM m / Real.sqrt ((tau : ℝ) * qUl m k)) ^ 2) /
        (sigmaDlSq + (eM - xiK) *
          ((∑ u : Fin U, sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) +
            ∑ r : Fin M, sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r))) := by
  have hH' := hH
  rcases hH with ⟨hN, hL, hU, hM, hK, htau_ge, hT, hdim, hβ, hη, hpUl, hpDl, hqUl, hqDl, hσUl,
    hσDl, hPhi⟩
  have htau : 0 < tau := by omega
  have hη0 : ∀ r j n, 0 ≤ eta r j n := fun r j n ↦ (hη r j n).le
  have hq0 : ∀ r j, 0 ≤ qUl r j := fun r j ↦ (hqUl r j).le
  have hn0 : Fin N := ⟨0, hN⟩
  have heVar : 0 ≤ eM - xiK := by
    rw [← heM hn0, ← hxiK hn0, xiCoeff_def]
    have hτq : 0 < (tau : ℝ) * qUl m k := mul_pos (Nat.cast_pos.mpr htau) (hqUl m k)
    have hsum : 0 ≤ ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j hn0 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq0 m j)) (hη0 m j _)
    have hle : (tau : ℝ) * qUl m k * eta m k hn0 ≤
        ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j hn0 :=
      Finset.single_le_sum (fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq0 m j)) (hη0 m j _)) (Finset.mem_univ k)
    have hden : 0 < sigmaUlSq + ∑ j : Fin (K m), (tau : ℝ) * qUl m j * eta m j hn0 := by
      positivity
    rw [sub_nonneg, div_le_iff₀ hden]
    nlinarith [hη0 m k hn0]
  have hE_law : HasLaw (multicastUserChannelError (K := K) (tau := tau)
      eta qUl sigmaUlSq Phi m k)
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun _ : Fin (N * L) ↦ ((eM - xiK : ℝ) : ℂ)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
    have h0 := hasLaw_multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) hη0 hq0 hσUl hPhi m k
    have hcov : antennaCov N L (fun n ↦ eta m k n -
        xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k) =
        Matrix.diagonal fun _ : Fin (N * L) ↦ ((eM - xiK : ℝ) : ℂ) := by
      rw [antennaCov_def]
      congr 1; funext i
      rw [heM (rauOf N L i), hxiK (rauOf N L i)]
    rwa [hcov] at h0
  have hEF := indepFun_multicastUserChannelError_of_hatChannels (L := L) (beta := beta)
    (pUl := pUl) hη0 hq0 hσUl hPhi m k id measurable_id
  let α : ℝ := (Real.sqrt ((tau : ℝ) * qUl m k))⁻¹
  have hsqk_ne : Real.sqrt ((tau : ℝ) * qUl m k) ≠ 0 := by
    have ht : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
    have hqk := hqUl m k
    positivity
  have hsub_fin : Subsingleton (Fin (K m)) := by
    rw [hKm]; exact inferInstance
  have hhat_eq : ∀ ω : UplinkSampleSpace N L U M K tau,
      multicastUserChannelHat eta qUl sigmaUlSq Phi m k ω = (α : ℂ) •
        multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω := fun ω ↦ by
    have hsum := multicastGroupChannelHat_eq_sum eta qUl sigmaUlSq Phi m (hq0 m) ω
    have huniq : Finset.univ = ({k} : Finset (Fin (K m))) := by
      ext j; simp [Subsingleton.elim j k]
    rw [huniq, Finset.sum_singleton] at hsum
    rw [hsum, smul_smul, ← Complex.ofReal_mul]
    dsimp only [α]
    rw [inv_mul_cancel₀ hsqk_ne, Complex.ofReal_one, one_smul]
  have hsplit : ∀ ω : UplinkSampleSpace N L U M K tau,
      multicastChannel eta m k ω =
        (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦ (α : ℂ) • p.2 m)
          (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
            fun r ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω) +
          multicastUserChannelError eta qUl sigmaUlSq Phi m k ω := fun ω ↦ by
    ext i
    rw [Pi.add_apply, multicastUserChannelError_def, Pi.sub_apply, hhat_eq ω]
    ring
  have hAcol : ∀ ω : UplinkSampleSpace N L U M K tau,
      (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦ (α : ℂ) • p.2 m)
          (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
            fun r ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi r ω) =
        (α : ℂ) • matrixCol (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.natAdd U m) := by
    intro ω; ext i; simp
  have hAfn_meas : Measurable
      (fun p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) ↦ (α : ℂ) • p.2 m) :=
    ((measurable_pi_apply m).comp measurable_snd).const_smul (α : ℂ)
  have hu_mom := fun u : Fin U ↦
    integral_dot_zf_homogeneous hH' hdU hdM heVar hE_law hAfn_meas hEF (Fin.natAdd U m) hsplit
      hAcol (Fin.castAdd M u) (sU u)
  have hr_mom := fun r : Fin M ↦
    integral_dot_zf_homogeneous hH' hdU hdM heVar hE_law hAfn_meas hEF (Fin.natAdd U m) hsplit
      hAcol (Fin.natAdd U r) (sM r)
  have hsig : ‖∫ ω, star (multicastChannel eta m k ω) ⬝ᵥ
      ((sM m : ℂ) • multicastPrecodeDir .zf (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
      ∂uplinkMeasure N L U M tau K sigmaUlSq‖ ^ 2 =
      (sM m / Real.sqrt ((tau : ℝ) * qUl m k)) ^ 2 := by
    have h1 := (hr_mom m).1
    simp only [multicastPrecodeDir_def, precodeDir_zf, ↓reduceIte] at h1 ⊢
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [α]
    rw [mul_pow, inv_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hqUl m k).le),
      div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hqUl m k).le)]
    ring
  have hsum_u :
      (∑ u : Fin U, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
          ((sU u : ℂ) • unicastPrecodeDir .zf (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) =
        ∑ u : Fin U, (eM - xiK) * (sU u ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dU u)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h2 := (hu_mom u).2
    have hne : Fin.natAdd U m ≠ Fin.castAdd M u := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    simp only [unicastPrecodeDir_def, precodeDir_zf, homogeneousDiag_castAdd, hne,
      ↓reduceIte, zero_add] at h2 ⊢
    exact h2
  have hsum_r :
      (∑ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
          ((sM r : ℂ) • multicastPrecodeDir .zf (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω)‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq) =
        (sM m / Real.sqrt ((tau : ℝ) * qUl m k)) ^ 2 +
          ∑ r : Fin M, (eM - xiK) * (sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r)) := by
    have hpt : ∀ r : Fin M, ∫ ω, ‖star (multicastChannel eta m k ω) ⬝ᵥ
          ((sM r : ℂ) • multicastPrecodeDir .zf (K := K) (tau := tau)
            beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω)‖ ^ 2
          ∂uplinkMeasure N L U M tau K sigmaUlSq =
        (if r = m then (sM m / Real.sqrt ((tau : ℝ) * qUl m k)) ^ 2 else 0) +
          (eM - xiK) * (sM r ^ 2 / (((N * L - M - U : ℕ) : ℝ) * dM r)) := fun r ↦ by
      have h2 := (hr_mom r).2
      simp only [multicastPrecodeDir_def, precodeDir_zf, homogeneousDiag_natAdd,
        Fin.natAdd_inj] at h2 ⊢
      rw [h2]
      by_cases hrm : r = m
      · subst hrm; simp [α, div_eq_inv_mul]
      · simp [hrm, Ne.symm hrm]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [uatfMulticastSINR_def, hsig, hsum_u, hsum_r]
  simp_rw [← Finset.mul_sum]
  congr 1
  ring

/-- Exact closed-form multicast UatF SINR for Eq. (8)-normalized ZF precoding in the
RAU-homogeneous regime when `K m = 1`. -/
theorem multicastSINR_zf_eq_of_singleton_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ} {eM xiK : ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (m : Fin M) (k : Fin (K m)) (hKm : K m = 1)
    (heM : ∀ n, eta m k n = eM)
    (hxiK : ∀ n, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k = xiK) :
    multicastSINR .zf (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      exactMulticastSINR_zf_of_singleton (L := L) (tau := tau) eta pDl qUl qDl
        sigmaUlSq sigmaDlSq eM xiK m k := by
  obtain ⟨hN0, _, _, _, _, _⟩ := zf_hom_params hH hdU hdM
  obtain ⟨_, hsM_sq, hsu, hsr⟩ := zf_hom_norm_scales hH hdU hdM
  have hH' := hH
  rcases hH with ⟨hN, _, _, _, _, htau_ge, _, _, _, _, _, hpDl, hqUl, hqDl, _, _, _⟩
  have htau : 0 < tau := by omega
  have hn0 : Fin N := ⟨0, hN⟩
  have hsub_fin : Subsingleton (Fin (K m)) := by rw [hKm]; exact inferInstance
  have hdMm_eq : dM m = (tau : ℝ) * qUl m k * xiK := by
    rw [← hdM hn0 m, ← hxiK hn0, muCoeff_def, xiCoeff_def]
    have huniq : Finset.univ = ({k} : Finset (Fin (K m))) := by
      ext j; simp [Subsingleton.elim j k]
    simp only [huniq, Finset.sum_singleton]; ring
  have hζ_eq : zetaSum tau qUl sigmaUlSq eta m k = (N : ℝ) * xiK := by
    rw [zetaSum_def]; simp [hxiK]
  rw [multicastSINR_def, unicastPrecode_zf_eq_smul _ _ _ _ _ _ _ _ hpDl,
    multicastPrecode_zf_eq_smul _ _ _ _ _ _ _ _ hqDl]
  rw [multicastSINR_zf_core_of_singleton hH' hdU hdM m k hKm heM hxiK _ _,
    exactMulticastSINR_zf_of_singleton]
  have hτq_pos : 0 < (tau : ℝ) * qUl m k := mul_pos (Nat.cast_pos.mpr htau) (hqUl m k)
  have hnum : (zfNormScaleM (L := L) (K := K) (tau := tau)
        beta eta pUl qUl qDl sigmaUlSq sigmaDlSq Phi m / Real.sqrt ((tau : ℝ) * qUl m k)) ^ 2 =
      ((N * L - M - U : ℕ) : ℝ) * qDl m * zetaSum tau qUl sigmaUlSq eta m k / (N : ℝ) := by
    change (Real.sqrt _ / Real.sqrt _) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hτq_pos.le, hsM_sq m, hdMm_eq, hζ_eq]
    field_simp [hN0, hτq_pos.ne', (hqUl m k).ne']
  rw [hnum]
  congr 1
  dsimp only [zfNormScaleU, zfNormScaleM]
  rw [hsu, hsr]

/-- Exact closed-form multicast UatF SINR for the literal Eq. (12) ZF precoders in the
RAU-homogeneous regime when `K m = 1`. -/
theorem multicastSINRZFLit_eq_of_singleton_homogeneous {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    {dU : Fin U → ℝ} {dM : Fin M → ℝ} {eM xiK : ℝ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (hdU : ∀ n u, lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) = dU u)
    (hdM : ∀ n m, muCoeff tau (qUl m) (fun k ↦ eta m k n) sigmaUlSq = dM m)
    (m : Fin M) (k : Fin (K m)) (hKm : K m = 1)
    (heM : ∀ n, eta m k n = eM)
    (hxiK : ∀ n, xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k = xiK) :
    multicastSINRZFLit (L := L) (K := K) (tau := tau)
        beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k =
      exactMulticastSINRZFLit_of_singleton (L := L) (tau := tau) eta pDl qUl qDl
        sigmaUlSq sigmaDlSq eM xiK m k := by
  obtain ⟨_, hsM_sq, hsu, hsr⟩ := zf_hom_lit_sums hH hdU hdM
  have htau : 0 < tau := by rcases hH with ⟨_, _, _, _, _, htau_ge, _⟩; omega
  have hqUl : ∀ m k, 0 < qUl m k := hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub_fin : Subsingleton (Fin (K m)) := by rw [hKm]; exact inferInstance
  have hυm_eq : upsilonSum tau qUl sigmaUlSq eta m =
      ((tau : ℝ) * qUl m k) * zetaSum tau qUl sigmaUlSq eta m k := by
    rw [upsilonSum_def, zetaSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [muCoeff_def, xiCoeff_def]
    have huniq : Finset.univ = ({k} : Finset (Fin (K m))) := by
      ext j; simp [Subsingleton.elim j k]
    simp only [huniq, Finset.sum_singleton]; ring
  rw [multicastSINRZFLit_def]
  change uatfMulticastSINR eta sigmaUlSq sigmaDlSq
    (fun u ω ↦ (zfLitScaleU (L := L) (M := M) (tau := tau) beta pUl pDl sigmaUlSq u : ℂ) •
      unicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
    (fun r ω ↦ (zfLitScaleM (L := L) (U := U) (M := M) (tau := tau)
      eta qUl qDl sigmaUlSq r : ℂ) • multicastPrecodeDir .zf (L := L) (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi r ω) m k = _
  rw [multicastSINR_zf_core_of_singleton hH hdU hdM m k hKm heM hxiK _ _,
    exactMulticastSINRZFLit_of_singleton]
  have hτq_pos : 0 < (tau : ℝ) * qUl m k := mul_pos (Nat.cast_pos.mpr htau) (hqUl m k)
  have hnum : (zfLitScaleM (L := L) (U := U) (M := M) (tau := tau) eta qUl qDl sigmaUlSq m /
      Real.sqrt ((tau : ℝ) * qUl m k)) ^ 2 =
      ((N * L - M - U : ℕ) : ℝ) * qDl m * zetaSum tau qUl sigmaUlSq eta m k := by
    change (Real.sqrt _ / Real.sqrt _) ^ 2 = _
    rw [div_pow, Real.sq_sqrt hτq_pos.le, hsM_sq m, hυm_eq]
    field_simp [hτq_pos.ne', (hqUl m k).ne']
  rw [hnum]
  congr 1
  dsimp only [zfLitScaleU, zfLitScaleM]
  rw [hsu, hsr]; ring

private lemma zf_hom_witness :
    StandingHypotheses 2 3 1 1 2 10 (fun _ ↦ 1) (fun _ _ ↦ (1 / 2 : ℝ))
        (fun _ _ _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) (fun _ ↦ 1) 1 1 1 ∧
      (∀ (n : Fin 2) (u : Fin 1), lambdaCoeff 2 ((fun _ : Fin 1 ↦ (1 : ℝ)) u) 1
        ((fun (_ : Fin 2) (_ : Fin 1) ↦ (1 / 2 : ℝ)) n u) = 1 / 4) ∧
      (∀ (n : Fin 2) (m : Fin 1), muCoeff 2 ((fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) m)
        (fun k ↦ (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ)) m k n) 1 = 1 / 2) ∧
      (∀ (n : Fin 2), xiCoeff 2 ((fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 0)
        (fun j ↦ (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ)) 0 j n) 1 0 = 1 / 4) := by
  refine ⟨standingHypotheses_const (by omega) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),
    fun _ _ ↦ by rw [lambdaCoeff_def]; norm_num,
    fun _ _ ↦ by rw [muCoeff_def]; norm_num,
    fun _ ↦ by rw [xiCoeff_def]; norm_num⟩

/-- Formal disproof of Theorem 1 Eq. (20) for Eq. (8)-normalized ZF
precoding (`2/3 < 3/2` on `N = 2, L = 3`). -/
theorem disproof_theorem1_eq20_zf :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      unicastSINR .zf (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k <
        claimedUnicastSINR .zf (L := L) tau beta pUl pDl qDl sigmaUlSq sigmaDlSq k := by
  obtain ⟨hH, hdU, hdM, _⟩ := zf_hom_witness
  refine ⟨2, 3, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 1, 1, 0, hH, ?_⟩
  rw [unicastSINR_zf_eq_of_homogeneous hH hdU hdM 0 (bK := (1 / 2 : ℝ)) (fun _ ↦ rfl),
    exactUnicastSINR_zf_of_homogeneous, claimedUnicastSINR_def]
  simp only [thetaSum_def, lambdaCoeff_def, claimedFactorJ_zf, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num

/-- Formal disproof of Theorem 1 Eq. (20) for the literal Eq. (12)
ZF precoders (`1 < 3/2` on `N = 2, L = 3`). -/
theorem disproof_theorem1_eq20_zfLit :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      unicastSINRZFLit (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k <
        claimedUnicastSINR .zf (L := L) tau beta pUl pDl qDl sigmaUlSq sigmaDlSq k := by
  obtain ⟨hH, hdU, hdM, _⟩ := zf_hom_witness
  refine ⟨2, 3, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 1, 1, 0, hH, ?_⟩
  rw [unicastSINRZFLit_eq_of_homogeneous hH hdU hdM 0 (bK := (1 / 2 : ℝ)) (fun _ ↦ rfl),
    exactUnicastSINRZFLit_of_homogeneous, claimedUnicastSINR_def]
  simp only [thetaSum_def, lambdaCoeff_def, claimedFactorJ_zf, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num

/-- Formal disproof of Theorem 1 Eq. (21) for Eq. (8)-normalized ZF
precoding (`2/3 < 3/2` on `N = 2, L = 3`). -/
theorem disproof_theorem1_eq21_zf :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
      (m : Fin M) (k : Fin (K m)),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      multicastSINR .zf (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k <
        claimedMulticastSINR .zf (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  obtain ⟨hH, hdU, hdM, hxiK⟩ := zf_hom_witness
  refine ⟨2, 3, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 1, 1, 0, 0, hH, ?_⟩
  rw [multicastSINR_zf_eq_of_singleton_homogeneous hH hdU hdM 0 0 rfl (eM := (1 / 2 : ℝ))
    (fun _ ↦ rfl) hxiK, exactMulticastSINR_zf_of_singleton, claimedMulticastSINR_def]
  simp only [zetaSum_def, xiCoeff_def, claimedFactorJ_zf, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num

/-- Formal disproof of Theorem 1 Eq. (21) for the literal Eq. (12)
ZF precoders (`1 < 3/2` on `N = 2, L = 3`). -/
theorem disproof_theorem1_eq21_zfLit :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
      (m : Fin M) (k : Fin (K m)),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      multicastSINRZFLit (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k <
        claimedMulticastSINR .zf (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  obtain ⟨hH, hdU, hdM, hxiK⟩ := zf_hom_witness
  refine ⟨2, 3, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 1, 1, 0, 0, hH, ?_⟩
  rw [multicastSINRZFLit_eq_of_singleton_homogeneous hH hdU hdM 0 0 rfl (eM := (1 / 2 : ℝ))
    (fun _ ↦ rfl) hxiK, exactMulticastSINRZFLit_of_singleton, claimedMulticastSINR_def]
  simp only [zetaSum_def, xiCoeff_def, claimedFactorJ_zf, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num

/-! ### 3. MMSE Integrability and Disproofs of Eqs. (20)--(21) -/

private lemma integrable_sqNorm₂_sq_of_hasLaw_antennaCov {N L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin (N * L) → ℂ} {d : Fin N → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (antennaCov N L d)) P) :
    Integrable (fun ω ↦ sqNorm₂ (Z ω) ^ 2) P := by
  have hm := (integral_weighted_sqNorm_of_diagonal (fun i ↦ hd (rauOf N L i)) hZ (fun _ ↦ 1)).1
  simpa [sqNorm₂_def] using hm

private lemma integrable_dotProduct_sq_of_sqNorm₂_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X V H : Ω → Fin d → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hX_meas : Measurable X) (hV_meas : Measurable V) (hH_meas : Measurable H)
    (hX4 : Integrable (fun ω ↦ sqNorm₂ (X ω) ^ 2) P)
    (hH4 : Integrable (fun ω ↦ sqNorm₂ (H ω) ^ 2) P)
    (hbound : ∀ ω, sqNorm₂ (V ω) ≤ c * sqNorm₂ (H ω)) :
    Integrable (fun ω ↦ sqNorm₂ (V ω)) P ∧
    Integrable (fun ω ↦ star (X ω) ⬝ᵥ V ω) P ∧
    Integrable (fun ω ↦ ‖star (X ω) ⬝ᵥ V ω‖ ^ 2) P := by
  have hH_int : Integrable (fun ω ↦ sqNorm₂ (H ω)) P := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hH4).div_const 2)
      ((measurable_sqNorm₂ (ι := Fin d)).comp hH_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sqNorm₂_nonneg _)]
    dsimp only [Pi.div_apply, Pi.add_apply]
    nlinarith [sq_nonneg (1 - sqNorm₂ (H ω))]
  have hV_int : Integrable (fun ω ↦ sqNorm₂ (V ω)) P := by
    refine Integrable.mono' (hH_int.const_mul c)
      ((measurable_sqNorm₂ (ι := Fin d)).comp hV_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sqNorm₂_nonneg _)]
    exact hbound ω
  have hdot_meas : Measurable (fun ω ↦ star (X ω) ⬝ᵥ V ω) := by
    simp only [dotProduct, Pi.star_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_star.measurable.comp ((measurable_pi_apply i).comp hX_meas)).mul
        ((measurable_pi_apply i).comp hV_meas)
  have hdot_sq_meas : Measurable (fun ω ↦ ‖star (X ω) ⬝ᵥ V ω‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp hdot_meas
  have hdot_sq_int : Integrable (fun ω ↦ ‖star (X ω) ⬝ᵥ V ω‖ ^ 2) P := by
    refine Integrable.mono' (((hX4.add hH4).div_const 2).const_mul c)
      hdot_sq_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.div_apply, Pi.add_apply]
    have hcs := norm_dotProduct_sq_le_sqNorm₂ (X ω) (V ω)
    have hmul : sqNorm₂ (X ω) * sqNorm₂ (V ω) ≤ sqNorm₂ (X ω) * (c * sqNorm₂ (H ω)) :=
      mul_le_mul_of_nonneg_left (hbound ω) (sqNorm₂_nonneg _)
    have ham : sqNorm₂ (X ω) * sqNorm₂ (H ω) ≤ (sqNorm₂ (X ω) ^ 2 + sqNorm₂ (H ω) ^ 2) / 2 := by
      nlinarith [sq_nonneg (sqNorm₂ (X ω) - sqNorm₂ (H ω))]
    calc ‖star (X ω) ⬝ᵥ V ω‖ ^ 2 ≤ sqNorm₂ (X ω) * (c * sqNorm₂ (H ω)) := hcs.trans hmul
      _ = c * (sqNorm₂ (X ω) * sqNorm₂ (H ω)) := by ring
      _ ≤ c * ((sqNorm₂ (X ω) ^ 2 + sqNorm₂ (H ω) ^ 2) / 2) := mul_le_mul_of_nonneg_left ham hc
  have hdot_int : Integrable (fun ω ↦ star (X ω) ⬝ᵥ V ω) P := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hdot_sq_int).div_const 2)
      hdot_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.div_apply, Pi.add_apply]
    nlinarith [sq_nonneg (1 - ‖star (X ω) ⬝ᵥ V ω‖)]
  exact ⟨hV_int, hdot_int, hdot_sq_int⟩

private lemma integrable_unicast_mmse_scaled {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (k : Fin U) (s : ℝ) :
    let v : UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ :=
      fun ω ↦ (s : ℂ) • unicastPrecodeDir .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi k ω
    let μ := uplinkMeasure N L U M tau K sigmaUlSq
    Integrable (fun ω ↦ sqNorm₂ (v ω)) μ ∧
    Integrable (fun ω ↦ star (unicastChannel beta k ω) ⬝ᵥ v ω) μ ∧
    Integrable (fun ω ↦ ‖star (unicastChannel beta k ω) ⬝ᵥ v ω‖ ^ 2) μ := by
  rcases hH with ⟨_, _, _, _, _, htau_ge, _, _, hβ, _, hpUl, _, _, _, hσUl, hσDl, hPhi⟩
  have hβ0 : ∀ n u, 0 ≤ beta n u := fun n u ↦ (hβ n u).le
  have hp0 : ∀ u, 0 ≤ pUl u := fun u ↦ (hpUl u).le
  have htau : 0 < tau := by omega
  have hlam0 : ∀ n, 0 ≤ lambdaCoeff tau (pUl k) sigmaUlSq (beta n k) := fun n ↦
    (lambdaCoeff_pos htau (hpUl k) hσUl (hβ n k)).le
  have hX4 : Integrable (fun ω ↦ sqNorm₂ (unicastChannel (N := N) (L := L) (U := U) (M := M)
      (K := K) (tau := tau) beta k ω) ^ 2) (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_sq_of_hasLaw_antennaCov (fun n ↦ hβ0 n k)
      (hasLaw_unicastChannel hβ0 sigmaUlSq k)
  have hH4 : Integrable (fun ω ↦ sqNorm₂ (unicastChannelHat (N := N) (L := L) (U := U) (M := M)
      (K := K) (tau := tau) beta pUl sigmaUlSq Phi k ω) ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_sq_of_hasLaw_antennaCov hlam0
      (hasLaw_unicastChannelHat hβ0 hp0 hσUl hPhi k)
  have hV_meas : Measurable (fun ω ↦ (s : ℂ) • unicastPrecodeDir .mmse (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq Phi k ω) :=
    (measurable_unicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi k).const_smul
      (s : ℂ)
  refine integrable_dotProduct_sq_of_sqNorm₂_bound
    (c := s ^ 2 * (sigmaDlSq⁻¹) ^ 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (measurable_unicastChannel beta k) hV_meas
    (measurable_unicastChannelHat beta pUl sigmaUlSq Phi k) hX4 hH4 fun ω ↦ ?_
  have hle := sqNorm₂_precodeDirMMSE_le hσDl (hatQ beta eta pUl qUl sigmaUlSq Phi ω)
    (Fin.castAdd M k)
  simp only [unicastPrecodeDir_def, precodeDir_mmse, matrixCol_hatQ_castAdd] at hle ⊢
  rw [sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg s)

private lemma integrable_multicast_mmse_scaled {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m : Fin M) (k : Fin (K m)) (s : ℝ) :
    let w : UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ :=
      fun ω ↦ (s : ℂ) • multicastPrecodeDir .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω
    let μ := uplinkMeasure N L U M tau K sigmaUlSq
    Integrable (fun ω ↦ sqNorm₂ (w ω)) μ ∧
    Integrable (fun ω ↦ star (multicastChannel eta m k ω) ⬝ᵥ w ω) μ ∧
    Integrable (fun ω ↦ ‖star (multicastChannel eta m k ω) ⬝ᵥ w ω‖ ^ 2) μ := by
  rcases hH with ⟨_, _, _, _, hK, htau_ge, _, _, _, hη, _, _, hqUl, _, hσUl, hσDl, hPhi⟩
  have hη0 : ∀ r j n, 0 ≤ eta r j n := fun r j n ↦ (hη r j n).le
  have hq0 : ∀ r j, 0 ≤ qUl r j := fun r j ↦ (hqUl r j).le
  have htau : 0 < tau := by omega
  have hmu0 : ∀ n, 0 ≤ muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq := fun n ↦
    (muCoeff_pos htau (hK m) (hqUl m) (fun j ↦ hη m j n) hσUl).le
  have hX4 : Integrable (fun ω ↦ sqNorm₂ (multicastChannel (N := N) (L := L) (U := U) (M := M)
      (K := K) (tau := tau) eta m k ω) ^ 2) (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_sq_of_hasLaw_antennaCov (fun n ↦ hη0 m k n)
      (hasLaw_multicastChannel hη0 sigmaUlSq m k)
  have hH4 : Integrable (fun ω ↦ sqNorm₂ (multicastGroupChannelHat (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) eta qUl sigmaUlSq Phi m ω) ^ 2)
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_sq_of_hasLaw_antennaCov hmu0
      (hasLaw_multicastGroupChannelHat hη0 hq0 hσUl hPhi m)
  have hV_meas : Measurable (fun ω ↦ (s : ℂ) • multicastPrecodeDir .mmse (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω) :=
    (measurable_multicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m).const_smul
      (s : ℂ)
  refine integrable_dotProduct_sq_of_sqNorm₂_bound
    (c := s ^ 2 * (sigmaDlSq⁻¹) ^ 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (measurable_multicastChannel eta m k) hV_meas
    (measurable_multicastGroupChannelHat eta qUl sigmaUlSq Phi m) hX4 hH4 fun ω ↦ ?_
  have hle := sqNorm₂_precodeDirMMSE_le hσDl (hatQ beta eta pUl qUl sigmaUlSq Phi ω)
    (Fin.natAdd U m)
  simp only [multicastPrecodeDir_def, precodeDir_mmse, matrixCol_hatQ_natAdd] at hle ⊢
  rw [sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg s)

private lemma mmse_witness_standing {sD : ℝ} (hsD : 0 < sD) :
    StandingHypotheses 4 1 1 1 2 10 (fun _ ↦ 1) (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ))
      (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 4) ↦ (1 : ℝ))
      (fun _ ↦ 10) (fun _ ↦ 1 / 100)
      (fun (_ : Fin 1) (_ : Fin 1) ↦ (10 : ℝ)) (fun _ ↦ 1 / 100) 1 sD 1 :=
  standingHypotheses_const (by omega) (by omega) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsD

private lemma mmse_unicast_cs_le {sD : ℝ} (hsD : 0 < sD)
    (v : Fin 1 → UplinkSampleSpace 4 1 1 1 (fun _ ↦ 1) 2 → Fin (4 * 1) → ℂ)
    (w : Fin 1 → UplinkSampleSpace 4 1 1 1 (fun _ ↦ 1) 2 → Fin (4 * 1) → ℂ)
    (hv_meas : Measurable (v 0)) (s : ℝ)
    (hv_eq : ∀ ω, (s : ℂ) • unicastPrecodeDir .mmse (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 sD 1 0 ω = v 0 ω) :
    uatfUnicastSINR (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ)) 1 sD v w 0 ≤
      (4 : ℝ) * (∫ ω, sqNorm₂ (v 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1) / sD := by
  have hH := mmse_witness_standing hsD
  have hint := integrable_unicast_mmse_scaled hH 0 s
  dsimp only at hint
  simp_rw [hv_eq] at hint
  have hcs := uatfUnicastSINR_le_cauchySchwarz (L := 1) (K := fun _ ↦ 1) (tau := 2)
    (beta := fun _ _ ↦ 1) (fun _ _ ↦ by norm_num) hsD v w 0 hv_meas hint.1 hint.2.1 hint.2.2
  norm_num [Fin.sum_univ_four] at hcs
  exact hcs

private lemma mmse_multicast_cs_le {sD : ℝ} (hsD : 0 < sD)
    (v : Fin 1 → UplinkSampleSpace 4 1 1 1 (fun _ ↦ 1) 2 → Fin (4 * 1) → ℂ)
    (w : Fin 1 → UplinkSampleSpace 4 1 1 1 (fun _ ↦ 1) 2 → Fin (4 * 1) → ℂ)
    (hw_meas : Measurable (w 0)) (s : ℝ)
    (hw_eq : ∀ ω, (s : ℂ) • multicastPrecodeDir .mmse (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 sD 1 0 ω = w 0 ω) :
    uatfMulticastSINR (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 4) ↦ (1 : ℝ)) 1 sD v w 0 0 ≤
      (4 : ℝ) * (∫ ω, sqNorm₂ (w 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1) / sD := by
  have hH := mmse_witness_standing hsD
  have hint := integrable_multicast_mmse_scaled hH 0 0 s
  dsimp only at hint
  simp_rw [hw_eq] at hint
  have hcs := uatfMulticastSINR_le_cauchySchwarz (L := 1) (K := fun _ ↦ 1) (tau := 2)
    (eta := fun _ _ _ ↦ 1) (fun _ _ _ ↦ by norm_num) hsD v w 0 0 hw_meas hint.1 hint.2.1 hint.2.2
  norm_num [Fin.sum_univ_four] at hcs
  exact hcs

/-- Formal disproof of Theorem 1 Eq. (20) for Eq. (8)-normalized MMSE
precoding: on `N = 4, L = 1, U = 1, M = 1, K = ![1], tau = 2, pUl = qUl = 10, pDl = qDl = 1/100,
σ_ul² = σ_dl² = 1`, Cauchy--Schwarz gives `unicastSINR .mmse ≤ 1/25 < 320/1071 = claimed`. -/
theorem disproof_theorem1_eq20_mmse :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      unicastSINR .mmse (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k <
        claimedUnicastSINR .mmse (L := L) tau beta pUl pDl qDl sigmaUlSq sigmaDlSq k := by
  have hH := mmse_witness_standing (by norm_num : (0 : ℝ) < 1)
  let s : ℝ := Real.sqrt (1 / 100 : ℝ) /
    Real.sqrt (∫ ω, sqNorm₂ (unicastPrecodeDir .mmse (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 1 1 0 ω)
      ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1)
  have hcs := mmse_unicast_cs_le (by norm_num : (0 : ℝ) < 1)
    (unicastPrecode .mmse (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 1 (fun _ ↦ 1 / 100) 1)
    (multicastPrecode .mmse (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 1 (fun _ ↦ 1 / 100) 1)
    (measurable_unicastPrecode .mmse (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
      (fun _ _ ↦ 10) 1 1 (fun _ ↦ 1 / 100) 1 0) s (fun ω ↦ by
      rw [unicastPrecode_def, normalizedPrecoder_def])
  rw [← unicastSINR_def, integral_sqNorm₂_unicastPrecode_mmse hH 0] at hcs
  refine ⟨4, 1, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 1, 1, 0, hH, ?_⟩
  rw [claimedUnicastSINR_def]
  simp only [thetaSum_def, lambdaCoeff_def, claimedFactorJ_mmse, Fin.sum_univ_one,
    Fin.sum_univ_four]
  norm_num at hcs ⊢; linarith

/-- Formal disproof of Theorem 1 Eq. (20) for the literal Eq. (14)
MMSE precoders: taking `σ_dl² = 100` on the `N = 4, L = 1` witness yields
`unicastSINRMMSELit ≤ (108^2 / 20000) / 2500 < 320 / 105021 = claimed`. -/
theorem disproof_theorem1_eq20_mmseLit :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (k : Fin U),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      unicastSINRMMSELit (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi k <
        claimedUnicastSINR .mmse (L := L) tau beta pUl pDl qDl sigmaUlSq sigmaDlSq k := by
  have hH := mmse_witness_standing (by norm_num : (0 : ℝ) < 100)
  let s : ℝ := Real.sqrt ((1 / 100 : ℝ) * (((4 * 1 - 1 - 1 : ℕ) : ℝ) *
      thetaSum 2 (fun _ : Fin 1 ↦ (10 : ℝ)) 1 (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ)) 0 +
      100) ^ 2 /
    (((4 * 1 - 1 - 1 : ℕ) : ℝ) *
      thetaSum 2 (fun _ : Fin 1 ↦ (10 : ℝ)) 1 (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ)) 0))
  have hcs := mmse_unicast_cs_le (by norm_num : (0 : ℝ) < 100)
    (unicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100 (fun _ ↦ 1 / 100) 1)
    (multicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100 (fun _ ↦ 1 / 100) 1)
    (measurable_unicastPrecodeMMSELit (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
      (fun _ _ ↦ 10) 1 100 (fun _ ↦ 1 / 100) 1 0) s (fun _ ↦ rfl)
  rw [← unicastSINRMMSELit_def] at hcs
  have hdir := integral_sqNorm₂_unicastPrecodeDir_mmse_le (N := 4) (L := 1) (U := 1) (M := 1)
    (K := fun _ ↦ 1) (tau := 2) (beta := fun _ _ ↦ 1) (pUl := fun _ ↦ 10)
    (fun _ _ _ ↦ 1) (fun _ _ ↦ 10) (sigmaUlSq := 1) (sigmaDlSq := 100)
    (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by simp : (1 : Matrix (Fin 2) (Fin (1 + 1)) ℂ)ᴴ * 1 = 1) 0
  have hθ : thetaSum 2 (fun _ : Fin 1 ↦ (10 : ℝ)) 1
      (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ)) 0 = 80 / 21 := by
    rw [thetaSum_def]; simp only [lambdaCoeff_def, Fin.sum_univ_four]; norm_num
  have hlit_int :
      ∫ ω, sqNorm₂ (unicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
        (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100
        (fun _ ↦ 1 / 100) 1 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1 =
      s ^ 2 * ∫ ω, sqNorm₂ (unicastPrecodeDir .mmse (N := 4) (L := 1) (U := 1) (M := 1)
        (K := fun _ ↦ 1) (tau := 2) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
        (fun _ _ ↦ 10) 1 100 1 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1 := by
    have hpre (ω) : sqNorm₂ (unicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
        (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100
        (fun _ ↦ 1 / 100) 1 0 ω) =
        s ^ 2 * sqNorm₂ (unicastPrecodeDir .mmse (N := 4) (L := 1) (U := 1) (M := 1)
          (K := fun _ ↦ 1) (tau := 2) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
          (fun _ _ ↦ 10) 1 100 1 0 ω) := by
      rw [unicastPrecodeMMSELit_def, sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hpre]; exact integral_const_mul _ _
  have hs_sq : s ^ 2 = (1 / 100 : ℝ) * (2 * (80 / 21) + 100) ^ 2 / (2 * (80 / 21)) := by
    dsimp only [s]; rw [hθ]; exact (Real.sq_sqrt (by norm_num)).trans (by norm_num)
  rw [hθ] at hdir
  have hsq_le : ∫ ω, sqNorm₂ (unicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100
      (fun _ ↦ 1 / 100) 1 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1 ≤ 1 / 100 := by
    rw [hlit_int, hs_sq]
    have hmul := mul_le_mul_of_nonneg_left hdir
      (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) * (2 * (80 / 21) + 100) ^ 2 / (2 * (80 / 21)))
    norm_num at hmul; linarith
  refine ⟨4, 1, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 100, 1, 0, hH, ?_⟩
  rw [claimedUnicastSINR_def]
  simp only [thetaSum_def, lambdaCoeff_def, claimedFactorJ_mmse, Fin.sum_univ_one,
    Fin.sum_univ_four]
  norm_num at hcs hsq_le ⊢; linarith

/-- Formal disproof of Theorem 1 Eq. (21) for Eq. (8)-normalized MMSE
precoding: on `N = 4, L = 1, U = 1, M = 1, K = ![1], tau = 2, pUl = qUl = 10, pDl = qDl = 1/100,
σ_ul² = σ_dl² = 1`, Cauchy--Schwarz gives `multicastSINR .mmse ≤ 1/25 < 320/1071 = claimed`. -/
theorem disproof_theorem1_eq21_mmse :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
      (m : Fin M) (k : Fin (K m)),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      multicastSINR .mmse (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k <
        claimedMulticastSINR .mmse (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  have hH := mmse_witness_standing (by norm_num : (0 : ℝ) < 1)
  let s : ℝ := Real.sqrt (1 / 100 : ℝ) /
    Real.sqrt (∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 1 1 0 ω)
      ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1)
  have hcs := mmse_multicast_cs_le (by norm_num : (0 : ℝ) < 1)
    (unicastPrecode .mmse (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 1 (fun _ ↦ 1 / 100) 1)
    (multicastPrecode .mmse (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 1 (fun _ ↦ 1 / 100) 1)
    (measurable_multicastPrecode .mmse (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
      (fun _ _ ↦ 10) 1 1 (fun _ ↦ 1 / 100) 1 0) s (fun ω ↦ by
      rw [multicastPrecode_def, normalizedPrecoder_def])
  rw [← multicastSINR_def, integral_sqNorm₂_multicastPrecode_mmse hH 0] at hcs
  refine ⟨4, 1, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 1, 1, 0, 0, hH, ?_⟩
  rw [claimedMulticastSINR_def]
  simp only [zetaSum_def, xiCoeff_def, claimedFactorJ_mmse, Fin.sum_univ_one, Fin.sum_univ_four]
  norm_num at hcs ⊢; linarith

/-- Formal disproof of Theorem 1 Eq. (21) for the literal Eq. (14)
MMSE precoders: taking `σ_dl² = 100` on the `N = 4, L = 1` witness yields
`multicastSINRMMSELit ≤ 2809 / 2205000 < 320 / 105021 = claimed`. -/
theorem disproof_theorem1_eq21_mmseLit :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
      (m : Fin M) (k : Fin (K m)),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      multicastSINRMMSELit (L := L) (K := K) (tau := tau)
          beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k <
        claimedMulticastSINR .mmse (L := L) tau eta pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  have hH := mmse_witness_standing (by norm_num : (0 : ℝ) < 100)
  let s : ℝ := Real.sqrt ((1 / 100 : ℝ) * (((4 * 1 - 1 - 1 : ℕ) : ℝ) *
      upsilonSum 2 (fun (_ : Fin 1) (_ : Fin 1) ↦ (10 : ℝ)) 1
        (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 4) ↦ (1 : ℝ)) 0 + 100) ^ 2 /
    (((4 * 1 - 1 - 1 : ℕ) : ℝ) *
      upsilonSum 2 (fun (_ : Fin 1) (_ : Fin 1) ↦ (10 : ℝ)) 1
        (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 4) ↦ (1 : ℝ)) 0))
  have hcs := mmse_multicast_cs_le (by norm_num : (0 : ℝ) < 100)
    (unicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100 (fun _ ↦ 1 / 100) 1)
    (multicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100 (fun _ ↦ 1 / 100) 1)
    (measurable_multicastPrecodeMMSELit (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
      (fun _ _ ↦ 10) 1 100 (fun _ ↦ 1 / 100) 1 0) s (fun _ ↦ rfl)
  rw [← multicastSINRMMSELit_def] at hcs
  have hdir := integral_sqNorm₂_multicastPrecodeDir_mmse_le (N := 4) (L := 1) (U := 1) (M := 1)
    (K := fun _ ↦ 1) (tau := 2) (eta := fun _ _ _ ↦ 1) (qUl := fun _ _ ↦ 10)
    (fun _ _ ↦ 1) (fun _ ↦ 10) (sigmaUlSq := 1) (sigmaDlSq := 100)
    (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by simp : (1 : Matrix (Fin 2) (Fin (1 + 1)) ℂ)ᴴ * 1 = 1) 0
  have hυ : upsilonSum 2 (fun (_ : Fin 1) (_ : Fin 1) ↦ (10 : ℝ)) 1
      (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 4) ↦ (1 : ℝ)) 0 = 1600 / 21 := by
    rw [upsilonSum_def]; simp only [muCoeff_def, Fin.sum_univ_four]; norm_num
  have hlit_int :
      ∫ ω, sqNorm₂ (multicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
        (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100
        (fun _ ↦ 1 / 100) 1 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1 =
      s ^ 2 * ∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (N := 4) (L := 1) (U := 1) (M := 1)
        (K := fun _ ↦ 1) (tau := 2) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
        (fun _ _ ↦ 10) 1 100 1 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1 := by
    have hpre (ω) : sqNorm₂ (multicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
        (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100
        (fun _ ↦ 1 / 100) 1 0 ω) =
        s ^ 2 * sqNorm₂ (multicastPrecodeDir .mmse (N := 4) (L := 1) (U := 1) (M := 1)
          (K := fun _ ↦ 1) (tau := 2) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10)
          (fun _ _ ↦ 10) 1 100 1 0 ω) := by
      rw [multicastPrecodeMMSELit_def, sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hpre]; exact integral_const_mul _ _
  have hs_sq : s ^ 2 = (1 / 100 : ℝ) * (2 * (1600 / 21) + 100) ^ 2 / (2 * (1600 / 21)) := by
    dsimp only [s]; rw [hυ]; exact (Real.sq_sqrt (by norm_num)).trans (by norm_num)
  rw [hυ] at hdir
  have hsq_le : ∫ ω, sqNorm₂ (multicastPrecodeMMSELit (L := 1) (K := fun _ ↦ 1) (tau := 2)
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ ↦ 10) (fun _ _ ↦ 10) 1 100
      (fun _ ↦ 1 / 100) 1 0 ω) ∂uplinkMeasure 4 1 1 1 2 (fun _ ↦ 1) 1 ≤
      2809 / 88200 := by
    rw [hlit_int, hs_sq]
    have hmul := mul_le_mul_of_nonneg_left hdir
      (by norm_num : (0 : ℝ) ≤ (1 / 100 : ℝ) * (2 * (1600 / 21) + 100) ^ 2 / (2 * (1600 / 21)))
    norm_num at hmul; linarith
  refine ⟨4, 1, 1, 1, 2, 10, _, _, _, _, _, _, _, 1, 100, 1, 0, 0, hH, ?_⟩
  rw [claimedMulticastSINR_def]
  simp only [zetaSum_def, xiCoeff_def, claimedFactorJ_mmse, Fin.sum_univ_one, Fin.sum_univ_four]
  norm_num at hcs hsq_le ⊢; linarith

end Papers.arxiv_2203_04547

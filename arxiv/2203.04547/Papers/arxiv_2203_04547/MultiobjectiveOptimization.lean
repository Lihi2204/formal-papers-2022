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

public import Papers.arxiv_2203_04547.Theorem1Disproof
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.NonDominatedSorting

/-!
# Multi-Objective Resource Allocation, Pareto Conflict, NSGA-II Selection, and Pilot-Length Disproof

Formalization of `JUAM.tex` Section V (Eqs. (22)--(32), Algorithm 1, and pilot-length claim):

* Resource-allocation tuple `(p_ul, q_ul, p_dl, q_dl, τ)` (`ResourceAllocation`), constraints
  `C1`--`C5`, `MoopStandingHypotheses`, multicast max-min fairness (`mmfObjective`), unicast
  average SE (`aseObjective`), and minimization vector `moopLossVec`.
* Strict power trade-off monotonicity/anti-monotonicity for closed-form MRT SINRs, full-feasible-set
  Pareto conflict (`moop_objectives_conflicting`), and finite-population NSGA-II elitist selection
  (`nsga2Select_moopPopulation`).
* Formal refutation `disproof_optimalPilotLength` of the claim at `JUAM.tex:907-909` that the
  optimal value under `C5` is `τ* = M + U`: on a concrete valid system (`N = 2, L = 2, T = 1000`),
  feasible allocations with `τ = M + U = 2` exist and every such allocation is strictly dominated
  in both objectives by increasing `τ` to `4`.

## Source correspondence

* `JUAM.tex` Section V (`\label{mmf}`, Algorithm 1, lines 840--1012).

## Formalization Notes

* `JUAM.tex:907-909` claims `τ* = M + U` is optimal under `C5`, which is disproved by
  `disproof_optimalPilotLength`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. Decision Space, Canonical Pilots, Constraints C1--C5, and MOOP Formulation -/

/-- Joint uplink-downlink power and pilot-length decision tuple
`(p_ul, q_ul, p_dl, q_dl, τ)` (`JUAM.tex:886-896`). -/
@[ext]
structure ResourceAllocation (U M : ℕ) (K : Fin M → ℕ) where
  /-- Unicast uplink pilot powers `p_{ul,u}` (`JUAM.tex:888`). -/
  pUl : Fin U → ℝ
  /-- Multicast uplink pilot powers `q_{ul,m,k}` (`JUAM.tex:894-896`). -/
  qUl : (m : Fin M) → Fin (K m) → ℝ
  /-- Unicast downlink powers `p_{dl,u}` (`JUAM.tex:890-891`). -/
  pDl : Fin U → ℝ
  /-- Multicast group downlink powers `q_{dl,m}` (`JUAM.tex:892-893`). -/
  qDl : Fin M → ℝ
  /-- Shared uplink pilot sequence length `τ` (`JUAM.tex:884`). -/
  tau : ℕ

/-- Canonical orthonormal pilot matrix `[I_n ; 0] ∈ ℂ^{τ × n}` when `n ≤ τ`. -/
@[expose] def canonPilotMatrix (tau n : ℕ) : Matrix (Fin tau) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

lemma canonPilotMatrix_apply (tau n : ℕ) (i : Fin tau) (j : Fin n) :
    canonPilotMatrix tau n i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

theorem conjTranspose_mul_canonPilotMatrix {tau n : ℕ} (hle : n ≤ tau) :
    (canonPilotMatrix tau n)ᴴ * canonPilotMatrix tau n = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, canonPilotMatrix_apply,
    Matrix.one_apply]
  let i₀ : Fin tau := ⟨j₁.1, lt_of_lt_of_le j₁.isLt hle⟩
  rw [Finset.sum_eq_single i₀]
  · by_cases hj : j₁ = j₂
    · subst hj; simp [i₀]
    · have hne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hj (Fin.ext h)
      simp [i₀, hj, hne]
  · intro i _ hi
    have hne : (i : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- QoS spectral efficiency constraints `C1` (`JUAM.tex:866-870`). -/
@[expose] noncomputable def SatisfiesC1 (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (seMulticastMin : (m : Fin M) → Fin (K m) → ℝ) (seUnicastMin : Fin U → ℝ)
    (a : ResourceAllocation U M K) : Prop :=
  (∀ m k, seMulticastMin m k ≤ multicastSE scheme (L := L) T beta eta
      a.pUl a.pDl a.qUl a.qDl sigmaUlSq sigmaDlSq (Phi a.tau) m k) ∧
    (∀ u, seUnicastMin u ≤ unicastSE scheme (L := L) T beta eta
      a.pUl a.pDl a.qUl a.qDl sigmaUlSq sigmaDlSq (Phi a.tau) u)

/-- Per-user uplink pilot power caps `C2` (`JUAM.tex:871-874`). -/
@[expose] def SatisfiesC2 {U M : ℕ} {K : Fin M → ℕ} (pUlMax qUlMax : ℝ)
    (a : ResourceAllocation U M K) : Prop :=
  (∀ u, a.pUl u ≤ pUlMax) ∧ (∀ m k, a.qUl m k ≤ qUlMax)

/-- Total downlink power constraints `C3` (`JUAM.tex:875-880`). -/
@[expose] def SatisfiesC3 {U M : ℕ} {K : Fin M → ℕ}
    (pDlUnMax pDlMuMax pDlMax : ℝ) (a : ResourceAllocation U M K) : Prop :=
  (∑ u : Fin U, a.pDl u ≤ pDlUnMax) ∧
    (∑ m : Fin M, a.qDl m ≤ pDlMuMax) ∧
    ((∑ u : Fin U, a.pDl u) + ∑ m : Fin M, a.qDl m ≤ pDlMax)

/-- Power nonnegativity constraints `C4` (`JUAM.tex:881-883`). -/
@[expose] def SatisfiesC4 {U M : ℕ} {K : Fin M → ℕ} (a : ResourceAllocation U M K) : Prop :=
  (∀ u, 0 ≤ a.pUl u) ∧ (∀ m k, 0 ≤ a.qUl m k) ∧ (∀ u, 0 ≤ a.pDl u) ∧ (∀ m, 0 ≤ a.qDl m)

/-- Pilot-sequence length constraint `C5`: `M + U ≤ τ ≤ T` (`JUAM.tex:884`). -/
@[expose] def SatisfiesC5 (U M T : ℕ) {K : Fin M → ℕ} (a : ResourceAllocation U M K) : Prop :=
  M + U ≤ a.tau ∧ a.tau ≤ T

/-- Combined feasibility predicate `C1`--`C5` for the MOOP (`JUAM.tex:866-885`). -/
@[expose] noncomputable def IsMoopFeasible (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (seMulticastMin : (m : Fin M) → Fin (K m) → ℝ) (seUnicastMin : Fin U → ℝ)
    (pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ)
    (a : ResourceAllocation U M K) : Prop :=
  SatisfiesC1 scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi
      seMulticastMin seUnicastMin a ∧
    SatisfiesC2 pUlMax qUlMax a ∧
    SatisfiesC3 pDlUnMax pDlMuMax pDlMax a ∧
    SatisfiesC4 a ∧
    SatisfiesC5 U M T a

/-- Standing system, pilot-orthogonality, QoS, and power-budget assumptions for the MOOP in
`JUAM.tex` Sections II and V.A. -/
@[expose] def MoopStandingHypotheses (N L U M T : ℕ) (K : Fin M → ℕ)
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (seMulticastMin : (m : Fin M) → Fin (K m) → ℝ) (seUnicastMin : Fin U → ℝ)
    (pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ) : Prop :=
  0 < N ∧ 0 < L ∧ 0 < U ∧ 0 < M ∧ (∀ m, 0 < K m) ∧ M + U < T ∧ M + U < N * L ∧
    (∀ n u, 0 < beta n u) ∧ (∀ m k n, 0 < eta m k n) ∧ 0 < sigmaUlSq ∧ 0 < sigmaDlSq ∧
    (∀ tau, M + U ≤ tau → (Phi tau)ᴴ * Phi tau = 1) ∧
    (∀ m k, 0 < seMulticastMin m k) ∧ (∀ u, 0 < seUnicastMin u) ∧
    0 < pUlMax ∧ 0 < qUlMax ∧ 0 < pDlUnMax ∧ 0 < pDlMuMax ∧ 0 < pDlMax

theorem moopStandingHypotheses_iff (N L U M T : ℕ) (K : Fin M → ℕ)
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (seMulticastMin : (m : Fin M) → Fin (K m) → ℝ) (seUnicastMin : Fin U → ℝ)
    (pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ) :
    MoopStandingHypotheses N L U M T K beta eta sigmaUlSq sigmaDlSq Phi
        seMulticastMin seUnicastMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax ↔
      0 < N ∧ 0 < L ∧ 0 < U ∧ 0 < M ∧ (∀ m, 0 < K m) ∧ M + U < T ∧ M + U < N * L ∧
        (∀ n u, 0 < beta n u) ∧ (∀ m k n, 0 < eta m k n) ∧ 0 < sigmaUlSq ∧ 0 < sigmaDlSq ∧
        (∀ tau, M + U ≤ tau → (Phi tau)ᴴ * Phi tau = 1) ∧
        (∀ m k, 0 < seMulticastMin m k) ∧ (∀ u, 0 < seUnicastMin u) ∧
        0 < pUlMax ∧ 0 < qUlMax ∧ 0 < pDlUnMax ∧ 0 < pDlMuMax ∧ 0 < pDlMax :=
  Iff.rfl

/-- Multicast max-min fairness objective `f₁ = min_{m,k} SE_{m,k,mu}^{pre}`
(`JUAM.tex:861-864`). -/
@[expose] noncomputable def mmfObjective (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) : ℝ :=
  ⨅ p : (m : Fin M) × Fin (K m),
    multicastSE scheme (L := L) T beta eta a.pUl a.pDl a.qUl a.qDl
      sigmaUlSq sigmaDlSq (Phi a.tau) p.1 p.2

lemma mmfObjective_def (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) :
    mmfObjective scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a =
      ⨅ p : (m : Fin M) × Fin (K m),
        multicastSE scheme (L := L) T beta eta a.pUl a.pDl a.qUl a.qDl
          sigmaUlSq sigmaDlSq (Phi a.tau) p.1 p.2 := rfl

/-- Unicast average spectral efficiency objective `f₂ = (∑_{u=1}^U SE_{u,un}^{pre}) / U`
(`JUAM.tex:914-916`). -/
@[expose] noncomputable def aseObjective (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) : ℝ :=
  (∑ u : Fin U, unicastSE scheme (L := L) T beta eta a.pUl a.pDl a.qUl a.qDl
    sigmaUlSq sigmaDlSq (Phi a.tau) u) / (U : ℝ)

lemma aseObjective_def (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) :
    aseObjective scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a =
      (∑ u : Fin U, unicastSE scheme (L := L) T beta eta a.pUl a.pDl a.qUl a.qDl
        sigmaUlSq sigmaDlSq (Phi a.tau) u) / (U : ℝ) := rfl

/-- Minimization criterion vector `a ↦ ![-f₁(a), -f₂(a)]` for `Multiobjective` Pareto
efficiency (`JUAM.tex:923-927`). -/
@[expose] noncomputable def moopLossVec (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ)
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) : Fin 2 → ℝ :=
  ![-mmfObjective scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a,
    -aseObjective scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a]

lemma moopLossVec_def (scheme : PrecodingScheme) {N L U M : ℕ} (T : ℕ) {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
    (a : ResourceAllocation U M K) :
    moopLossVec scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a =
      ![-mmfObjective scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a,
        -aseObjective scheme (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a] := rfl

/-! ### 2. Feasibility Positivity Lemmas (`C1`, `C4`, `C5` → `StandingHypotheses`) -/

private lemma unicastSE_eq_zero_of_pDl_eq_zero (scheme : PrecodingScheme) {N L U M tau T : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (hp0 : pDl u = 0) :
    unicastSE scheme (L := L) T beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi u = 0 := by
  have hpre : unicastPrecode scheme (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u = 0 := by
    funext ω; rw [unicastPrecode_def, normalizedPrecoder_def, hp0]; simp
  rw [unicastSE_def, unicastSINR_def, uatfUnicastSINR_def, hpre]
  simp [spectralEfficiency_def]

private lemma multicastSE_eq_zero_of_qDl_eq_zero (scheme : PrecodingScheme) {N L U M tau T : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (k : Fin (K m)) (hq0 : qDl m = 0) :
    multicastSE scheme (L := L) T beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k = 0 := by
  have hpre : multicastPrecode scheme (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m = 0 := by
    funext ω; rw [multicastPrecode_def, normalizedPrecoder_def, hq0]; simp
  rw [multicastSE_def, multicastSINR_def, uatfMulticastSINR_def, hpre]
  simp [spectralEfficiency_def]

private lemma unicastSE_mrt_eq_zero_of_pUl_eq_zero {N L U M tau T : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (hp0 : pUl u = 0) :
    unicastSE .mrt (L := L) T beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi u = 0 := by
  have hhat : unicastChannelHat (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta pUl sigmaUlSq Phi u = 0 := by
    funext ω i; rw [unicastChannelHat_apply, hp0]; simp
  have hpre : unicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u = 0 := by
    funext ω
    rw [unicastPrecode_def, normalizedPrecoder_def, unicastPrecodeDir_def, precodeDir_mrt,
      precodeDirMRT_def, matrixCol_hatQ_castAdd, hhat]
    simp
  rw [unicastSE_def, unicastSINR_def, uatfUnicastSINR_def, hpre]
  simp [spectralEfficiency_def]

private lemma multicastSE_mrt_eq_zero_of_qUl_eq_zero_singleton {N L U M tau T : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
    (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (m : Fin M) (k : Fin (K m)) (hKm : K m = 1) (hq0 : qUl m k = 0) :
    multicastSE .mrt (L := L) T beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi m k = 0 := by
  have hsub : Subsingleton (Fin (K m)) := by rw [hKm]; exact inferInstance
  have hhat : multicastGroupChannelHat (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      eta qUl sigmaUlSq Phi m = 0 := by
    funext ω i; rw [multicastGroupChannelHat_apply, kappaCoeff_def]
    have huniq : (Finset.univ : Finset (Fin (K m))) = {k} := by
      ext j; simp [Subsingleton.elim j k]
    simp [huniq, hq0]
  have hpre : multicastPrecode .mrt (L := L) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m = 0 := by
    funext ω
    rw [multicastPrecode_def, normalizedPrecoder_def, multicastPrecodeDir_def, precodeDir_mrt,
      precodeDirMRT_def, matrixCol_hatQ_natAdd, hhat]
    simp
  rw [multicastSE_def, multicastSINR_def, uatfMulticastSINR_def, hpre]
  simp [spectralEfficiency_def]

private lemma standingHypotheses_of_isMoopFeasible_mrt {N L U M T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {sigmaUlSq sigmaDlSq pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ}
    {Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ}
    {seMulticastMin : (m : Fin M) → Fin (K m) → ℝ} {seUnicastMin : Fin U → ℝ}
    {a : ResourceAllocation U M K}
    (hN : 0 < N) (hL : 0 < L) (hU : 0 < U) (hM : 0 < M) (hK1 : ∀ m, K m = 1)
    (hdim : M + U < N * L) (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq)
    (hPhi : ∀ tau, M + U ≤ tau → (Phi tau)ᴴ * Phi tau = 1)
    (hsem : ∀ m k, 0 < seMulticastMin m k) (hseu : ∀ u, 0 < seUnicastMin u)
    (hfeas : IsMoopFeasible .mrt (L := L) T beta eta sigmaUlSq sigmaDlSq Phi
      seMulticastMin seUnicastMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax a) :
    StandingHypotheses N L U M a.tau T K beta eta a.pUl a.pDl a.qUl a.qDl
      sigmaUlSq sigmaDlSq (Phi a.tau) := by
  rcases hfeas with ⟨⟨hc1m, hc1u⟩, _, _, ⟨hpUl0, hqUl0, hpDl0, hqDl0⟩, ⟨htau_ge, htau_le⟩⟩
  have hK : ∀ m, 0 < K m := fun m ↦ by rw [hK1 m]; omega
  have htau_lt : a.tau < T := by
    refine lt_of_le_of_ne htau_le ?_
    intro hEq
    have hu0 : Fin U := ⟨0, hU⟩
    have hse := hc1u hu0
    have hTpos : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [unicastSE_def, hEq, spectralEfficiency_def, div_self hTpos, sub_self, zero_mul] at hse
    linarith [hseu hu0]
  have hpUl : ∀ u, 0 < a.pUl u := fun u ↦ by
    refine lt_of_le_of_ne (hpUl0 u) ?_
    intro h0
    have hse := hc1u u
    rw [unicastSE_mrt_eq_zero_of_pUl_eq_zero _ _ _ _ _ _ _ _ _ _ h0.symm] at hse
    linarith [hseu u]
  have hpDl : ∀ u, 0 < a.pDl u := fun u ↦ by
    refine lt_of_le_of_ne (hpDl0 u) ?_
    intro h0
    have hse := hc1u u
    rw [unicastSE_eq_zero_of_pDl_eq_zero .mrt _ _ _ _ _ _ _ _ _ _ h0.symm] at hse
    linarith [hseu u]
  have hqUl : ∀ m k, 0 < a.qUl m k := fun m k ↦ by
    refine lt_of_le_of_ne (hqUl0 m k) ?_
    intro h0
    have hse := hc1m m k
    rw [multicastSE_mrt_eq_zero_of_qUl_eq_zero_singleton _ _ _ _ _ _ _ _ _ m k (hK1 m)
      h0.symm] at hse
    linarith [hsem m k]
  have hqDl : ∀ m, 0 < a.qDl m := fun m ↦ by
    refine lt_of_le_of_ne (hqDl0 m) ?_
    intro h0
    have hk0 : Fin (K m) := ⟨0, hK m⟩
    have hse := hc1m m hk0
    rw [multicastSE_eq_zero_of_qDl_eq_zero .mrt _ _ _ _ _ _ _ _ _ m hk0 h0.symm] at hse
    linarith [hsem m hk0]
  rw [standingHypotheses_iff]
  exact ⟨hN, hL, hU, hM, hK, htau_ge, htau_lt, hdim, hβ, hη, hpUl, hpDl, hqUl, hqDl,
    hσUl, hσDl, hPhi a.tau htau_ge⟩

/-! ### 3. MRT Trade-Off Monotonicity -/

private lemma div_linear_strictMono {a b c p p' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hpp' : p < p') :
    (a * p) / (b + c * p) < (a * p') / (b + c * p') := by
  have h1 : 0 < b + c * p := by nlinarith
  have h2 : 0 < b + c * p' := by nlinarith
  rw [div_lt_div_iff₀ h1 h2]
  have hgap : 0 < a * (p' - p) * b := by positivity
  nlinarith

private lemma exactUnicastSINR_mrt_den_pos {N U M tau : ℕ} {K : Fin M → ℕ}
    (hN : 0 < N) (htau : 0 < tau) (hK : ∀ m, 0 < K m)
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    (hpUl : ∀ u, 0 < pUl u) (hpDl : ∀ u, 0 ≤ pDl u)
    (hqUl : ∀ m k, 0 < qUl m k) (hqDl : ∀ r, 0 ≤ qDl r)
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq) (k : Fin U) :
    0 < sigmaDlSq +
      (∑ u : Fin U, pDl u *
        (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) +
      (∑ r : Fin M, qDl r *
        (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) := by
  have hθ := thetaSum_pos hN htau hpUl hσUl hβ
  have hυ := upsilonSum_pos hN htau hK hqUl hσUl hη
  have hsum_u : 0 ≤ ∑ u : Fin U, pDl u *
      (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
      thetaSum tau pUl sigmaUlSq beta u :=
    Finset.sum_nonneg fun u _ ↦ div_nonneg (mul_nonneg (hpDl u) (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hβ n k).le (lambdaCoeff_pos htau (hpUl u) hσUl (hβ n u)).le)) (hθ u).le
  have hsum_r : 0 ≤ ∑ r : Fin M, qDl r *
      (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
      upsilonSum tau qUl sigmaUlSq eta r :=
    Finset.sum_nonneg fun r _ ↦ div_nonneg (mul_nonneg (hqDl r) (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hβ n k).le (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j n) hσUl).le))
      (hυ r).le
  linarith

/-- Increasing multicast downlink power `q_{dl}` strictly reduces every unicast user's exact MRT
SINR (`JUAM.tex:848-853`). -/
theorem exactUnicastSINR_mrt_strictAnti_qDl {N L U M tau : ℕ} {K : Fin M → ℕ}
    (hN : 0 < N) (hL : 0 < L) (htau : 0 < tau) (hK : ∀ m, 0 < K m)
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl qDl' : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    (hpUl : ∀ u, 0 < pUl u) (hpDl : ∀ u, 0 < pDl u)
    (hqUl : ∀ m k, 0 < qUl m k) (hqDl : ∀ r, 0 ≤ qDl r)
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq)
    (hq_le : ∀ r, qDl r ≤ qDl' r) {r₀ : Fin M} (hq_lt : qDl r₀ < qDl' r₀) (k : Fin U) :
    exactUnicastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl' sigmaUlSq sigmaDlSq k <
      exactUnicastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq k := by
  have hn0 : Fin N := ⟨0, hN⟩
  have hθ : ∀ u, 0 < thetaSum tau pUl sigmaUlSq beta u := thetaSum_pos hN htau hpUl hσUl hβ
  have hυ : ∀ r, 0 < upsilonSum tau qUl sigmaUlSq eta r :=
    upsilonSum_pos hN htau hK hqUl hσUl hη
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnum : 0 < (L : ℝ) * pDl k * thetaSum tau pUl sigmaUlSq beta k := by
    have := hpDl k; have := hθ k; positivity
  have hmu_pos : ∀ r, 0 < ∑ n : Fin N,
      beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq := fun r ↦
    Finset.sum_pos' (fun n _ ↦ mul_nonneg (hβ n k).le
      (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j n) hσUl).le)
      ⟨hn0, Finset.mem_univ _, mul_pos (hβ hn0 k)
        (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j hn0) hσUl)⟩
  have hsum_r_lt :
      (∑ r : Fin M, qDl r *
        (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) <
      (∑ r : Fin M, qDl' r *
        (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) := by
    refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hq_le r) (hmu_pos r).le) (hυ r).le
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hq_lt (hmu_pos r₀)) (hυ r₀)
  have hden_pos := exactUnicastSINR_mrt_den_pos hN htau hK hβ hη hpUl (fun u ↦ (hpDl u).le)
    hqUl hqDl hσUl hσDl k
  rw [exactUnicastSINR_mrt_def, exactUnicastSINR_mrt_def]
  exact div_lt_div_of_pos_left hnum hden_pos (by linarith)

/-- Increasing a unicast user's own downlink power `p_{dl,k}` strictly increases its exact MRT
SINR (`JUAM.tex:848-853`). -/
theorem exactUnicastSINR_mrt_strictMono_pDl_single {N L U M tau : ℕ} {K : Fin M → ℕ}
    (hN : 0 < N) (hL : 0 < L) (htau : 0 < tau) (hK : ∀ m, 0 < K m)
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    (hpUl : ∀ u, 0 < pUl u) (hpDl : ∀ u, 0 ≤ pDl u)
    (hqUl : ∀ m k, 0 < qUl m k) (hqDl : ∀ r, 0 ≤ qDl r)
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq)
    (k : Fin U) {p' : ℝ} (hp' : pDl k < p') :
    exactUnicastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq k <
      exactUnicastSINR_mrt (L := L) tau beta eta pUl (Function.update pDl k p')
        qUl qDl sigmaUlSq sigmaDlSq k := by
  have hθ := thetaSum_pos hN htau hpUl hσUl hβ
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let α : Fin U → ℝ := fun u ↦
    (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
      thetaSum tau pUl sigmaUlSq beta u
  have hα : ∀ u, 0 ≤ α u := fun u ↦ div_nonneg (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hβ n k).le (lambdaCoeff_pos htau (hpUl u) hσUl (hβ n u)).le) (hθ u).le
  have hupd0 : ∀ u, 0 ≤ Function.update pDl k (0 : ℝ) u := fun u ↦ by
    by_cases hu : u = k <;> simp [Function.update, hu, hpDl u]
  have hden0 := exactUnicastSINR_mrt_den_pos hN htau hK hβ hη hpUl hupd0
    hqUl hqDl hσUl hσDl k
  have hsplit : ∀ f : Fin U → ℝ,
      (∑ u : Fin U, f u *
        (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) =
      f k * α k + ∑ u ∈ Finset.univ.erase k, f u * α u := fun f ↦ by
    have heq : ∀ u : Fin U, f u *
        (∑ n : Fin N, beta n k * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u = f u * α u := fun u ↦ by dsimp [α]; ring
    simp_rw [heq]; exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  have herase : (∑ u ∈ Finset.univ.erase k, Function.update pDl k p' u * α u) =
      ∑ u ∈ Finset.univ.erase k, pDl u * α u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  have herase0 : (∑ u ∈ Finset.univ.erase k, Function.update pDl k 0 u * α u) =
      ∑ u ∈ Finset.univ.erase k, pDl u * α u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  have hb_pos : 0 < sigmaDlSq + (∑ u ∈ Finset.univ.erase k, pDl u * α u) +
      (∑ r : Fin M, qDl r *
        (∑ n : Fin N, beta n k * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) := by
    rw [hsplit (Function.update pDl k 0), Function.update_self, zero_mul, zero_add,
      herase0] at hden0
    exact hden0
  rw [exactUnicastSINR_mrt_def, exactUnicastSINR_mrt_def, hsplit pDl,
    hsplit (Function.update pDl k p'), Function.update_self, herase]
  have hmono := div_linear_strictMono (mul_pos hL_pos (hθ k)) hb_pos (hα k) (hpDl k) hp'
  convert hmono using 1 <;> ring_nf

/-- Increasing a multicast group's downlink power `q_{dl,m}` strictly increases the exact MRT SINR
of every user `k` in group `m` (`JUAM.tex:848-853`). -/
theorem exactMulticastSINR_mrt_strictMono_qDl_single {N L U M tau : ℕ} {K : Fin M → ℕ}
    (hN : 0 < N) (hL : 0 < L) (htau : 0 < tau) (hK : ∀ m, 0 < K m)
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    (hpUl : ∀ u, 0 < pUl u) (hpDl : ∀ u, 0 ≤ pDl u)
    (hqUl : ∀ m k, 0 < qUl m k) (hqDl : ∀ r, 0 ≤ qDl r)
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq)
    (m : Fin M) (k : Fin (K m)) {q' : ℝ} (hq' : qDl m < q') :
    exactMulticastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq m k <
      exactMulticastSINR_mrt (L := L) tau beta eta pUl pDl qUl (Function.update qDl m q')
        sigmaUlSq sigmaDlSq m k := by
  have hn0 : Fin N := ⟨0, hN⟩
  have hθ := thetaSum_pos hN htau hpUl hσUl hβ
  have hυ := upsilonSum_pos hN htau hK hqUl hσUl hη
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hS_pos : 0 < ∑ n : Fin N, Real.sqrt
      (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) :=
    Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _) ⟨hn0, Finset.mem_univ _, Real.sqrt_pos.mpr
      (mul_pos (xiCoeff_pos htau (hqUl m) (fun j ↦ hη m j hn0) hσUl k)
        (muCoeff_pos htau (hK m) (hqUl m) (fun j ↦ hη m j hn0) hσUl))⟩
  have ha_pos : 0 < (L : ℝ) * (∑ n : Fin N, Real.sqrt
      (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)) ^ 2 /
      upsilonSum tau qUl sigmaUlSq eta m := by
    have := hυ m; positivity
  let α : Fin M → ℝ := fun r ↦
    (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
      upsilonSum tau qUl sigmaUlSq eta r
  have hα : ∀ r, 0 ≤ α r := fun r ↦ div_nonneg (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hη m k n).le (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j n) hσUl).le)
    (hυ r).le
  have hsum_u : 0 ≤ ∑ u : Fin U, pDl u *
      (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
      thetaSum tau pUl sigmaUlSq beta u :=
    Finset.sum_nonneg fun u _ ↦ div_nonneg (mul_nonneg (hpDl u) (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hη m k n).le (lambdaCoeff_pos htau (hpUl u) hσUl (hβ n u)).le)) (hθ u).le
  have hsplit : ∀ f : Fin M → ℝ,
      (∑ r : Fin M, f r *
        (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) =
      f m * α m + ∑ r ∈ Finset.univ.erase m, f r * α r := fun f ↦ by
    have heq : ∀ r : Fin M, f r *
        (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r = f r * α r := fun r ↦ by dsimp [α]; ring
    simp_rw [heq]; exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)).symm
  have herase : (∑ r ∈ Finset.univ.erase m, Function.update qDl m q' r * α r) =
      ∑ r ∈ Finset.univ.erase m, qDl r * α r :=
    Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have herase_nn : 0 ≤ ∑ r ∈ Finset.univ.erase m, qDl r * α r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hqDl r) (hα r)
  have hb_pos : 0 < sigmaDlSq +
      (∑ u : Fin U, pDl u *
        (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) +
      ∑ r ∈ Finset.univ.erase m, qDl r * α r := by linarith
  rw [exactMulticastSINR_mrt_def, exactMulticastSINR_mrt_def, hsplit qDl,
    hsplit (Function.update qDl m q'), Function.update_self, herase]
  have hmono := div_linear_strictMono ha_pos hb_pos (hα m) (hqDl m) hq'
  convert hmono using 1 <;> ring_nf

/-- Increasing unicast downlink power `p_{dl}` strictly reduces every multicast user's exact MRT
SINR (`JUAM.tex:848-853`). -/
theorem exactMulticastSINR_mrt_strictAnti_pDl {N L U M tau : ℕ} {K : Fin M → ℕ}
    (hN : 0 < N) (hL : 0 < L) (htau : 0 < tau) (hK : ∀ m, 0 < K m)
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl pDl' : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 < beta n u) (hη : ∀ m k n, 0 < eta m k n)
    (hpUl : ∀ u, 0 < pUl u) (hpDl : ∀ u, 0 ≤ pDl u)
    (hqUl : ∀ m k, 0 < qUl m k) (hqDl : ∀ m, 0 < qDl m)
    (hσUl : 0 < sigmaUlSq) (hσDl : 0 < sigmaDlSq)
    (hp_le : ∀ u, pDl u ≤ pDl' u) {u₀ : Fin U} (hp_lt : pDl u₀ < pDl' u₀)
    (m : Fin M) (k : Fin (K m)) :
    exactMulticastSINR_mrt (L := L) tau beta eta pUl pDl' qUl qDl sigmaUlSq sigmaDlSq m k <
      exactMulticastSINR_mrt (L := L) tau beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq m k := by
  have hn0 : Fin N := ⟨0, hN⟩
  have hθ : ∀ u, 0 < thetaSum tau pUl sigmaUlSq beta u := thetaSum_pos hN htau hpUl hσUl hβ
  have hυ : ∀ r, 0 < upsilonSum tau qUl sigmaUlSq eta r :=
    upsilonSum_pos hN htau hK hqUl hσUl hη
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hS_pos : 0 < ∑ n : Fin N, Real.sqrt
      (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq) :=
    Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _) ⟨hn0, Finset.mem_univ _, Real.sqrt_pos.mpr
      (mul_pos (xiCoeff_pos htau (hqUl m) (fun j ↦ hη m j hn0) hσUl k)
        (muCoeff_pos htau (hK m) (hqUl m) (fun j ↦ hη m j hn0) hσUl))⟩
  have hnum : 0 < (L : ℝ) * qDl m *
      (∑ n : Fin N, Real.sqrt (xiCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq k *
        muCoeff tau (qUl m) (fun j ↦ eta m j n) sigmaUlSq)) ^ 2 /
      upsilonSum tau qUl sigmaUlSq eta m := by
    have := hqDl m; have := hυ m; positivity
  have hlam_pos : ∀ u, 0 < ∑ n : Fin N,
      eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) := fun u ↦
    Finset.sum_pos' (fun n _ ↦ mul_nonneg (hη m k n).le
      (lambdaCoeff_pos htau (hpUl u) hσUl (hβ n u)).le)
      ⟨hn0, Finset.mem_univ _, mul_pos (hη m k hn0)
        (lambdaCoeff_pos htau (hpUl u) hσUl (hβ hn0 u))⟩
  have hsum_u_nn : 0 ≤ ∑ u : Fin U, pDl u *
      (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
      thetaSum tau pUl sigmaUlSq beta u :=
    Finset.sum_nonneg fun u _ ↦
      div_nonneg (mul_nonneg (hpDl u) (hlam_pos u).le) (hθ u).le
  have hsum_r_nn : 0 ≤ ∑ r : Fin M, qDl r *
      (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
      upsilonSum tau qUl sigmaUlSq eta r :=
    Finset.sum_nonneg fun r _ ↦ div_nonneg (mul_nonneg (hqDl r).le (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hη m k n).le (muCoeff_pos htau (hK r) (hqUl r) (fun j ↦ hη r j n) hσUl).le))
      (hυ r).le
  have hsum_u_lt :
      (∑ u : Fin U, pDl u *
        (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) <
      (∑ u : Fin U, pDl' u *
        (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) := by
    refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ _, ?_⟩
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp_le u) (hlam_pos u).le)
        (hθ u).le
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hp_lt (hlam_pos u₀)) (hθ u₀)
  have hden_pos : 0 < sigmaDlSq +
      (∑ u : Fin U, pDl u *
        (∑ n : Fin N, eta m k n * lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) /
        thetaSum tau pUl sigmaUlSq beta u) +
      (∑ r : Fin M, qDl r *
        (∑ n : Fin N, eta m k n * muCoeff tau (qUl r) (fun j ↦ eta r j n) sigmaUlSq) /
        upsilonSum tau qUl sigmaUlSq eta r) := by linarith
  rw [exactMulticastSINR_mrt_def, exactMulticastSINR_mrt_def]
  exact div_lt_div_of_pos_left hnum hden_pos (by linarith)

/-! ### 4. Full-Set Pareto Conflict, NSGA-II Selection, and Pilot-Length Disproof -/

private lemma sinr_unit11_mrt {T : ℕ} (a : ResourceAllocation 1 1 (fun _ ↦ 1))
    (hH : StandingHypotheses 2 2 1 1 a.tau T (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2)) :
    unicastSINR .mrt (N := 2) (L := 2) (K := fun _ ↦ 1) (tau := a.tau) (fun _ _ ↦ 1)
        (fun _ _ _ ↦ 1) a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 =
      (2 * a.pDl 0 * thetaSum a.tau a.pUl 1 (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0) /
        (1 + a.pDl 0 + a.qDl 0) ∧
    multicastSINR .mrt (N := 2) (L := 2) (K := fun _ ↦ 1) (tau := a.tau) (fun _ _ ↦ 1)
        (fun _ _ _ ↦ 1) a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 0 =
      (2 * a.qDl 0 * zetaSum a.tau a.qUl 1
        (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 0) /
        (1 + a.pDl 0 + a.qDl 0) := by
  have hH' := hH
  rcases hH with ⟨hN, _, _, _, hK, _, _, _, hβ, hη, hpUl, _, hqUl, _, hσUl, _, _⟩
  have htau : 0 < a.tau := by omega
  have hθ := thetaSum_pos hN htau hpUl hσUl hβ 0
  have hυ := upsilonSum_pos hN htau hK hqUl hσUl hη 0
  have hξ := xiCoeff_pos htau (hqUl 0) (fun j ↦ hη 0 j 0) hσUl 0
  have hμ := muCoeff_pos htau (hK 0) (hqUl 0) (fun j ↦ hη 0 j 0) hσUl
  have hθ_eq : (∑ n : Fin 2, (1 : ℝ) * lambdaCoeff a.tau (a.pUl 0) 1 1) =
      thetaSum a.tau a.pUl 1 (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 := by
    rw [thetaSum_def]; simp
  have hυ_eq : (∑ n : Fin 2, (1 : ℝ) * muCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1) =
      upsilonSum a.tau a.qUl 1 (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 := by
    rw [upsilonSum_def]; simp
  have hυ_two : upsilonSum a.tau a.qUl 1
      (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 =
      2 * muCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1 := by
    rw [upsilonSum_def, Fin.sum_univ_two]; ring
  have hζ_two : zetaSum a.tau a.qUl 1
      (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 0 =
      2 * xiCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1 0 := by
    rw [zetaSum_def, Fin.sum_univ_two]; ring
  have hS_sq : (∑ n : Fin 2, Real.sqrt
      (xiCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1 0 *
        muCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1)) ^ 2 =
      4 * (xiCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1 0 *
        muCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1) := by
    rw [Fin.sum_univ_two, ← two_mul, mul_pow, Real.sq_sqrt (mul_pos hξ hμ).le]; ring
  constructor
  · rw [unicastSINR_mrt_eq hH' 0, exactUnicastSINR_mrt_def]
    simp only [Fin.sum_univ_one, one_mul, Nat.cast_ofNat] at hθ_eq hυ_eq ⊢
    rw [hθ_eq, hυ_eq, mul_div_cancel_right₀ _ hθ.ne', mul_div_cancel_right₀ _ hυ.ne']
  · rw [multicastSINR_mrt_eq hH' 0 0, exactMulticastSINR_mrt_def]
    simp only [Fin.sum_univ_one, one_mul, Nat.cast_ofNat] at hθ_eq hυ_eq hS_sq ⊢
    rw [hS_sq, hθ_eq, hυ_eq, mul_div_cancel_right₀ _ hθ.ne', mul_div_cancel_right₀ _ hυ.ne',
      hυ_two, hζ_two]
    have hμne := hμ.ne'
    field_simp [hμne]
    ring

private lemma mmf_ase_unit11 {T : ℕ} (a : ResourceAllocation 1 1 (fun _ ↦ 1)) :
    mmfObjective .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) a =
      multicastSE .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1)
        a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 0 ∧
    aseObjective .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) a =
      unicastSE .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1)
        a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 := by
  let : Unique ((m : Fin 1) × Fin ((fun _ : Fin 1 ↦ 1) m)) :=
    { default := ⟨0, 0⟩, uniq := fun ⟨m, k⟩ ↦ by cases Fin.eq_zero m; cases Fin.eq_zero k; rfl }
  refine ⟨?_, ?_⟩
  · rw [mmfObjective_def, ciInf_unique]; rfl
  · rw [aseObjective_def, Fin.sum_univ_one, Nat.cast_one, div_one]

private lemma se_ge_of_sinr_nonneg {tau T : ℕ} {sinr c : ℝ} (hT : 0 < T) (htau : tau ≤ T)
    (hs0 : 0 ≤ sinr) (hbound : c ≤ (1 - (tau : ℝ) / (T : ℝ)) * (1 - (1 + sinr)⁻¹)) :
    c ≤ spectralEfficiency tau T sinr := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1s : 0 < 1 + sinr := by linarith
  have hlog_ge : 1 - (1 + sinr)⁻¹ ≤ Real.log (1 + sinr) :=
    Real.one_sub_inv_le_log_of_pos h1s
  have hnn : 0 ≤ 1 - (1 + sinr)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hlogb_ge : 1 - (1 + sinr)⁻¹ ≤ Real.logb 2 (1 + sinr) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    calc (1 - (1 + sinr)⁻¹) * Real.log 2 ≤ (1 - (1 + sinr)⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le hnn
      _ ≤ Real.log (1 + sinr) := by linarith
  have hcT : 0 ≤ 1 - (tau : ℝ) / (T : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hT)]
    exact Nat.cast_le.mpr htau
  rw [spectralEfficiency_def]
  exact hbound.trans (mul_le_mul_of_nonneg_left hlogb_ge hcT)

private lemma standing_unit11_of_pos {tau T : ℕ} (htau2 : 2 ≤ tau) (htauT : tau < T)
    {pUl pDl : Fin 1 → ℝ} {qUl : (m : Fin 1) → Fin 1 → ℝ} {qDl : Fin 1 → ℝ}
    (hpU : 0 < pUl 0) (hpD : 0 < pDl 0) (hqU : 0 < qUl 0 0) (hqD : 0 < qDl 0) :
    StandingHypotheses 2 2 1 1 tau T (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      pUl pDl qUl qDl 1 1 (canonPilotMatrix tau 2) := by
  rw [standingHypotheses_iff]
  refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega, htau2, htauT, by omega,
    fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num,
    fun u ↦ by rw [Fin.eq_zero u]; exact hpU,
    fun u ↦ by rw [Fin.eq_zero u]; exact hpD,
    fun m k ↦ by rw [Fin.eq_zero m, Fin.eq_zero k]; exact hqU,
    fun m ↦ by rw [Fin.eq_zero m]; exact hqD,
    by norm_num, by norm_num, conjTranspose_mul_canonPilotMatrix htau2⟩

private lemma feasible_unit11_of_mrt {T : ℕ}
    {seMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ}
    (a : ResourceAllocation 1 1 (fun _ ↦ 1))
    (hpU0 : 0 < a.pUl 0) (hqU0 : 0 < a.qUl 0 0) (hpD0 : 0 < a.pDl 0) (hqD0 : 0 < a.qDl 0)
    (hc2u : a.pUl 0 ≤ pUlMax) (hc2m : a.qUl 0 0 ≤ qUlMax)
    (hc3u : a.pDl 0 ≤ pDlUnMax) (hc3m : a.qDl 0 ≤ pDlMuMax) (hc3t : a.pDl 0 + a.qDl 0 ≤ pDlMax)
    (hc5_ge : 2 ≤ a.tau) (hc5_lt : a.tau < T)
    (hc1u : seMin ≤ unicastSE .mrt (N := 2) (L := 2) T (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0)
    (hc1m : seMin ≤ multicastSE .mrt (N := 2) (L := 2) T (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 0) :
    IsMoopFeasible .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
      (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ seMin) (fun _ ↦ seMin)
      pUlMax qUlMax pDlUnMax pDlMuMax pDlMax a := by
  refine ⟨⟨fun m k ↦ ?_, fun u ↦ ?_⟩,
    ⟨fun u ↦ by rw [Fin.eq_zero u]; exact hc2u,
     fun m k ↦ by rw [Fin.eq_zero m, Fin.eq_zero k]; exact hc2m⟩,
    ⟨by simpa using hc3u, by simpa using hc3m, by simpa using hc3t⟩,
    ⟨fun u ↦ by rw [Fin.eq_zero u]; exact hpU0.le,
     fun m k ↦ by rw [Fin.eq_zero m, Fin.eq_zero k]; exact hqU0.le,
     fun u ↦ by rw [Fin.eq_zero u]; exact hpD0.le,
     fun m ↦ by rw [Fin.eq_zero m]; exact hqD0.le⟩,
    ⟨hc5_ge, hc5_lt.le⟩⟩
  · rw [Fin.eq_zero m, Fin.eq_zero k]; exact hc1m
  · rw [Fin.eq_zero u]; exact hc1u

private lemma eval_const_unit11 {T : ℕ} {pU qU pD qD sinrU sinrM seMin : ℝ} {tau : ℕ}
    (hT : 0 < T) (htau2 : 2 ≤ tau) (htauT : tau < T)
    (hpU : 0 < pU) (hqU : 0 < qU) (hpD : 0 < pD) (hqD : 0 < qD)
    (hpUm : pU ≤ 10) (hqUm : qU ≤ 10) (hpDm : pD ≤ 10) (hqDm : qD ≤ 10) (htot : pD + qD ≤ 10)
    (hsinrU : (2 * pD * (2 * ((tau : ℝ) * pU * 1 ^ 2 / ((tau : ℝ) * pU * 1 + 1)))) /
        (1 + pD + qD) = sinrU)
    (hsinrM : (2 * qD * (2 * ((tau : ℝ) * qU * 1 ^ 2 / (1 + (tau : ℝ) * qU * 1)))) /
        (1 + pD + qD) = sinrM)
    (hsU0 : 0 ≤ sinrU) (hsM0 : 0 ≤ sinrM)
    (hseU : seMin ≤ (1 - (tau : ℝ) / (T : ℝ)) * (1 - (1 + sinrU)⁻¹))
    (hseM : seMin ≤ (1 - (tau : ℝ) / (T : ℝ)) * (1 - (1 + sinrM)⁻¹)) :
    let a : ResourceAllocation 1 1 (fun _ ↦ 1) :=
      ⟨fun _ ↦ pU, fun _ _ ↦ qU, fun _ ↦ pD, fun _ ↦ qD, tau⟩
    IsMoopFeasible .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ seMin) (fun _ ↦ seMin) 10 10 10 10 10 a ∧
      mmfObjective .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) a =
        (1 - (tau : ℝ) / (T : ℝ)) * Real.logb 2 (1 + sinrM) ∧
      aseObjective .mrt (N := 2) (L := 2) T (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) a =
        (1 - (tau : ℝ) / (T : ℝ)) * Real.logb 2 (1 + sinrU) := by
  intro a
  have hH := standing_unit11_of_pos htau2 htauT (pUl := a.pUl) (pDl := a.pDl)
    (qUl := a.qUl) (qDl := a.qDl) hpU hpD hqU hqD
  obtain ⟨hu, hm⟩ := sinr_unit11_mrt a hH
  simp only [a, thetaSum_def, zetaSum_def, lambdaCoeff_def, xiCoeff_def,
    Fin.sum_univ_one, Fin.sum_univ_two] at hu hm
  have hu' : unicastSINR .mrt (N := 2) (L := 2) (K := fun _ ↦ 1) (tau := tau) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 1) a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix tau 2) 0 = sinrU := by
    rw [hu, ← hsinrU]; ring_nf
  have hm' : multicastSINR .mrt (N := 2) (L := 2) (K := fun _ ↦ 1) (tau := tau) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 1) a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix tau 2) 0 0 = sinrM := by
    rw [hm, ← hsinrM]; ring_nf
  have hc1u : seMin ≤ unicastSE .mrt (N := 2) (L := 2) T (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix tau 2) 0 := by
    rw [unicastSE_def, hu']
    exact se_ge_of_sinr_nonneg hT htauT.le hsU0 hseU
  have hc1m : seMin ≤ multicastSE .mrt (N := 2) (L := 2) T (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix tau 2) 0 0 := by
    rw [multicastSE_def, hm']
    exact se_ge_of_sinr_nonneg hT htauT.le hsM0 hseM
  have hfeas := feasible_unit11_of_mrt a hpU hqU hpD hqD hpUm hqUm hpDm hqDm htot
    htau2 htauT hc1u hc1m
  obtain ⟨hmmf, hase⟩ := mmf_ase_unit11 (T := T) a
  exact ⟨hfeas, by rw [hmmf, multicastSE_def, hm', spectralEfficiency_def],
    by rw [hase, unicastSE_def, hu', spectralEfficiency_def]⟩

/-- First Pareto-front allocation favoring multicast fairness (`q_{dl} = 99/10, p_{dl} = 1/10`). -/
@[expose] noncomputable def moopAllocOne : ResourceAllocation 1 1 (fun _ ↦ 1) :=
  ⟨fun _ ↦ 10, fun _ _ ↦ 10, fun _ ↦ 1 / 10, fun _ ↦ 99 / 10, 2⟩

/-- Second Pareto-front allocation favoring unicast average SE (`p_{dl} = 99/10, q_{dl} = 1/10`). -/
@[expose] noncomputable def moopAllocTwo : ResourceAllocation 1 1 (fun _ ↦ 1) :=
  ⟨fun _ ↦ 10, fun _ _ ↦ 10, fun _ ↦ 99 / 10, fun _ ↦ 1 / 10, 2⟩

/-- Dominated feasible allocation with long pilot `τ = 9` and low powers `1/10`. -/
@[expose] noncomputable def moopAllocThree : ResourceAllocation 1 1 (fun _ ↦ 1) :=
  ⟨fun _ ↦ 1 / 10, fun _ _ ↦ 1 / 10, fun _ ↦ 1 / 10, fun _ ↦ 1 / 10, 9⟩

private lemma moopAllocOne_eval :
    IsMoopFeasible .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ 1 / 100) (fun _ ↦ 1 / 100)
        10 10 10 10 10 moopAllocOne ∧
      mmfObjective .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) moopAllocOne = (4 / 5 : ℝ) * Real.logb 2 (31 / 7) ∧
      aseObjective .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) moopAllocOne = (4 / 5 : ℝ) * Real.logb 2 (239 / 231) := by
  have h := eval_const_unit11 (T := 10) (pU := 10) (qU := 10) (pD := 1 / 10) (qD := 99 / 10)
    (sinrU := 8 / 231) (sinrM := 24 / 7) (seMin := 1 / 100) (tau := 2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

private lemma moopAllocTwo_eval :
    IsMoopFeasible .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ 1 / 100) (fun _ ↦ 1 / 100)
        10 10 10 10 10 moopAllocTwo ∧
      mmfObjective .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) moopAllocTwo = (4 / 5 : ℝ) * Real.logb 2 (239 / 231) ∧
      aseObjective .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) moopAllocTwo = (4 / 5 : ℝ) * Real.logb 2 (31 / 7) := by
  have h := eval_const_unit11 (T := 10) (pU := 10) (qU := 10) (pD := 99 / 10) (qD := 1 / 10)
    (sinrU := 24 / 7) (sinrM := 8 / 231) (seMin := 1 / 100) (tau := 2)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

private lemma moopAllocThree_eval :
    IsMoopFeasible .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ 1 / 100) (fun _ ↦ 1 / 100)
        10 10 10 10 10 moopAllocThree ∧
      mmfObjective .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) moopAllocThree = (1 / 10 : ℝ) * Real.logb 2 (22 / 19) ∧
      aseObjective .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) moopAllocThree = (1 / 10 : ℝ) * Real.logb 2 (22 / 19) := by
  have h := eval_const_unit11 (T := 10) (pU := 1 / 10) (qU := 1 / 10) (pD := 1 / 10) (qD := 1 / 10)
    (sinrU := 3 / 19) (sinrM := 3 / 19) (seMin := 1 / 100) (tau := 9)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

private lemma unit11_se_lt_of_dl_le {tau T : ℕ} {pD qD coeff : ℝ}
    (htau2 : 2 ≤ tau) (htauT : tau < T) (hpD : 0 < pD) (hqD : 0 < qD)
    (hcoeff0 : 0 < coeff) (hcoeff2 : coeff < 2) (hp5 : pD ≤ 5) (hT : T = 10) :
    spectralEfficiency tau T (2 * pD * coeff / (1 + pD + qD)) <
      (4 / 5 : ℝ) * Real.logb 2 (31 / 7) := by
  subst hT
  have hden_gt : 1 + pD < 1 + pD + qD := by linarith
  have hnum_lt : 2 * pD * coeff < 4 * pD := by nlinarith
  have hfrac : 2 * pD * coeff / (1 + pD + qD) < 4 * pD / (1 + pD) :=
    calc 2 * pD * coeff / (1 + pD + qD)
        < 4 * pD / (1 + pD + qD) := div_lt_div_of_pos_right hnum_lt (by linarith)
      _ < 4 * pD / (1 + pD) := div_lt_div_of_pos_left (by positivity) (by linarith) hden_gt
  have hmono : 4 * pD / (1 + pD) ≤ 10 / 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hsinr_nn : 0 ≤ 2 * pD * coeff / (1 + pD + qD) :=
    div_nonneg (by positivity) (by linarith)
  have hlog_lt : Real.logb 2 (1 + 2 * pD * coeff / (1 + pD + qD)) < Real.logb 2 (31 / 7) :=
    Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
  have hlog2_pos : 0 < Real.logb 2 (31 / 7) := Real.logb_pos (by norm_num) (by norm_num)
  have hcT0 : 0 < 1 - (tau : ℝ) / ((10 : ℕ) : ℝ) := by
    have : (tau : ℝ) < 10 := by exact_mod_cast htauT
    norm_num; linarith
  have hcT_le : 1 - (tau : ℝ) / ((10 : ℕ) : ℝ) ≤ 4 / 5 := by
    have : (2 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast htau2
    norm_num; linarith
  rw [spectralEfficiency_def]
  calc (1 - (tau : ℝ) / ((10 : ℕ) : ℝ)) * Real.logb 2 (1 + 2 * pD * coeff / (1 + pD + qD))
      < (1 - (tau : ℝ) / ((10 : ℕ) : ℝ)) * Real.logb 2 (31 / 7) :=
        mul_lt_mul_of_pos_left hlog_lt hcT0
    _ ≤ (4 / 5 : ℝ) * Real.logb 2 (31 / 7) :=
        mul_le_mul_of_nonneg_right hcT_le hlog2_pos.le

private lemma moopStanding_unit11 {T : ℕ} (pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ)
    (hT : 2 < T) (hpUm : 0 < pUlMax) (hqUm : 0 < qUlMax)
    (hpDum : 0 < pDlUnMax) (hpDmm : 0 < pDlMuMax) (hpDm : 0 < pDlMax) :
    MoopStandingHypotheses 2 2 1 1 T (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
      1 1 (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ 1 / 100) (fun _ ↦ 1 / 100)
      pUlMax qUlMax pDlUnMax pDlMuMax pDlMax := by
  rw [moopStandingHypotheses_iff]
  exact ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega, hT, by omega,
    fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, by norm_num, by norm_num,
    fun _ hτ ↦ conjTranspose_mul_canonPilotMatrix hτ, fun _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, hpUm, hqUm, hpDum, hpDmm, hpDm⟩

/-- Full-feasible-set Pareto conflict for the MOOP `JUAM.tex` Eqs. (22)--(32): there exists a
non-degenerate feasible system (`N = 2, L = 2, T = 10`) satisfying `MoopStandingHypotheses`
(with every `a ∈ S` satisfying `StandingHypotheses`) and `S.Nonempty` on which no single
feasible allocation simultaneously maximizes `f₁` (`mmfObjective`) and `f₂` (`aseObjective`). -/
theorem moop_objectives_conflicting :
    ∃ (N L U M T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ)
      (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
      (seMulticastMin : (m : Fin M) → Fin (K m) → ℝ) (seUnicastMin : Fin U → ℝ)
      (pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ),
      let S : Set (ResourceAllocation U M K) :=
        {a | IsMoopFeasible .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi
          seMulticastMin seUnicastMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax a}
      MoopStandingHypotheses N L U M T K beta eta sigmaUlSq sigmaDlSq Phi
        seMulticastMin seUnicastMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax ∧
      (∀ a ∈ S, StandingHypotheses N L U M a.tau T K beta eta a.pUl a.pDl a.qUl a.qDl
        sigmaUlSq sigmaDlSq (Phi a.tau)) ∧
      S.Nonempty ∧
      ¬ ∃ a ∈ S,
          IsMaxOn (mmfObjective .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi) S a ∧
          IsMaxOn (aseObjective .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi) S a := by
  exists 2, 2, 1, 1, 10, (fun _ ↦ 1), (fun _ _ ↦ 1), (fun _ _ _ ↦ 1), 1, 1,
    (fun τ ↦ canonPilotMatrix τ 2), (fun _ _ ↦ 1 / 100), (fun _ ↦ 1 / 100),
    10, 10, 10, 10, 10
  intro S
  have hMoop := moopStanding_unit11 (T := 10) 10 10 10 10 10 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAll : ∀ a ∈ S, StandingHypotheses 2 2 1 1 a.tau 10 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 1) a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) := by
    intro a haS
    have hH := standingHypotheses_of_isMoopFeasible_mrt (N := 2) (by omega) (by omega) (by omega)
      (by omega) (fun _ ↦ rfl) (by omega) (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (fun _ hτ ↦ conjTranspose_mul_canonPilotMatrix hτ)
      (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) haS
    exact hH
  obtain ⟨h1_feas, h1_mmf, _⟩ := moopAllocOne_eval
  obtain ⟨h2_feas, _, h2_ase⟩ := moopAllocTwo_eval
  refine ⟨hMoop, hAll, ⟨moopAllocOne, h1_feas⟩, ?_⟩
  rintro ⟨a, haS, hmax1, hmax2⟩
  have hH := hAll a haS
  obtain ⟨hu, hm⟩ := sinr_unit11_mrt a hH
  obtain ⟨hmmf_a, hase_a⟩ := mmf_ase_unit11 (T := 10) a
  have ha_c3 : a.pDl 0 + a.qDl 0 ≤ 10 := by simpa using haS.2.2.1.2.2
  rcases hH with ⟨hN, _, _, _, hK, htau_ge, htau_lt, _, hβ, hη, hpUl, hpDl, hqUl, hqDl, hσUl, _, _⟩
  have htau : 0 < a.tau := by omega
  have hθ0 := thetaSum_pos hN htau hpUl hσUl hβ 0
  have hζ0 := zetaSum_pos hN htau hqUl hσUl hη 0 0
  have hθ_lt : thetaSum a.tau a.pUl 1 (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) 0 < 2 := by
    rw [thetaSum_def, Fin.sum_univ_two]
    linarith [lambdaCoeff_lt_beta htau (hpUl 0) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)]
  have hζ_lt : zetaSum a.tau a.qUl 1
      (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) 0 0 < 2 := by
    rw [zetaSum_def, Fin.sum_univ_two]
    have hxi_lt : ∀ n : Fin 2, xiCoeff a.tau (a.qUl 0) (fun _ ↦ (1 : ℝ)) 1 0 < 1 := fun _ ↦ by
      rw [xiCoeff_def, Fin.sum_univ_one]
      have hqp : 0 < (a.tau : ℝ) * a.qUl 0 0 := mul_pos (Nat.cast_pos.mpr htau) (hqUl 0 0)
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith [hxi_lt 0, hxi_lt 1]
  have hp5 : 5 < a.pDl 0 := by
    by_contra hp5; push Not at hp5
    have hlt := unit11_se_lt_of_dl_le htau_ge htau_lt (hpDl 0) (hqDl 0) hθ0 hθ_lt hp5 rfl
    rw [← hu, ← unicastSE_def, ← hase_a, ← h2_ase] at hlt
    exact absurd (hmax2 h2_feas) (not_le_of_gt hlt)
  have hq5 : 5 < a.qDl 0 := by
    by_contra hq5; push Not at hq5
    have hlt := unit11_se_lt_of_dl_le htau_ge htau_lt (hqDl 0) (hpDl 0) hζ0 hζ_lt hq5 rfl
    have hcomm : 1 + a.qDl 0 + a.pDl 0 = 1 + a.pDl 0 + a.qDl 0 := by ring
    rw [hcomm, ← hm, ← multicastSE_def, ← hmmf_a, ← h1_mmf] at hlt
    exact absurd (hmax1 h1_feas) (not_le_of_gt hlt)
  linarith

/-- Non-dominated sorting and NSGA-II elitist selection (`JUAM.tex` Algorithm 1) on a feasible
3-point population `pop = ![moopAllocOne, moopAllocTwo, moopAllocThree]`: `pop 0` and `pop 1` form
the rank-0 Pareto front and strictly dominate `pop 2`, so `nsga2Select Finset.univ J 2 = {0, 1}`. -/
theorem nsga2Select_moopPopulation :
    let pop : Fin 3 → ResourceAllocation 1 1 (fun _ ↦ 1) :=
      ![moopAllocOne, moopAllocTwo, moopAllocThree]
    let J : Fin 3 → Fin 2 → ℝ := fun i ↦
      moopLossVec .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
        (fun τ ↦ canonPilotMatrix τ 2) (pop i)
    (∀ i, IsMoopFeasible .mrt (N := 2) (L := 2) 10 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
      (fun τ ↦ canonPilotMatrix τ 2) (fun _ _ ↦ 1 / 100) (fun _ ↦ 1 / 100)
      10 10 10 10 10 (pop i)) ∧
    Multiobjective.frontZero Finset.univ J = ({0, 1} : Finset (Fin 3)) ∧
    Multiobjective.nsga2Select Finset.univ J 2 = ({0, 1} : Finset (Fin 3)) := by
  intro pop J
  obtain ⟨h1f, h1m, h1a⟩ := moopAllocOne_eval
  obtain ⟨h2f, h2m, h2a⟩ := moopAllocTwo_eval
  obtain ⟨h3f, h3m, h3a⟩ := moopAllocThree_eval
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h31_239 : (4 / 5 : ℝ) * Real.logb 2 (239 / 231) < (4 / 5 : ℝ) * Real.logb 2 (31 / 7) := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 239 / 231)
      (by norm_num : (239 / 231 : ℝ) < 31 / 7)
    linarith
  have h22_239 : (1 / 10 : ℝ) * Real.logb 2 (22 / 19) < (4 / 5 : ℝ) * Real.logb 2 (239 / 231) := by
    have hlo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 239 / 231)
    have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 22 / 19)
    norm_num at hlo hhi
    have hlog_lt : (1 / 10 : ℝ) * Real.log (22 / 19) < (4 / 5 : ℝ) * Real.log (239 / 231) := by
      linarith
    simp only [Real.logb]
    calc (1 / 10 : ℝ) * (Real.log (22 / 19) / Real.log 2)
        = ((1 / 10 : ℝ) * Real.log (22 / 19)) / Real.log 2 := by ring
      _ < ((4 / 5 : ℝ) * Real.log (239 / 231)) / Real.log 2 :=
          div_lt_div_of_pos_right hlog_lt hlog2_pos
      _ = (4 / 5 : ℝ) * (Real.log (239 / 231) / Real.log 2) := by ring
  have hj0 : J 0 = ![-(4 / 5 : ℝ) * Real.logb 2 (31 / 7),
      -(4 / 5 : ℝ) * Real.logb 2 (239 / 231)] := by
    ext i; fin_cases i
    · simp [J, pop, moopLossVec_def, h1m]
    · simp [J, pop, moopLossVec_def, h1a]
  have hj1 : J 1 = ![-(4 / 5 : ℝ) * Real.logb 2 (239 / 231),
      -(4 / 5 : ℝ) * Real.logb 2 (31 / 7)] := by
    ext i; fin_cases i
    · simp [J, pop, moopLossVec_def, h2m]
    · simp [J, pop, moopLossVec_def, h2a]
  have hj2 : J 2 = ![-(1 / 10 : ℝ) * Real.logb 2 (22 / 19),
      -(1 / 10 : ℝ) * Real.logb 2 (22 / 19)] := by
    ext i; fin_cases i
    · simp [J, pop, moopLossVec_def, h3m]
    · simp [J, pop, moopLossVec_def, h3a]
  have h0_dom_2 : J 0 < J 2 := by
    rw [Pi.lt_def]
    refine ⟨fun i ↦ ?_, 1, ?_⟩
    · fin_cases i
      · simp [hj0, hj2]; linarith
      · simp [hj0, hj2]; linarith
    · simp [hj0, hj2]; linarith
  have hfront : Multiobjective.frontZero Finset.univ J = ({0, 1} : Finset (Fin 3)) := by
    ext x
    rw [Multiobjective.mem_frontZero_iff]
    fin_cases x
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨Finset.mem_univ _, fun v _ hlt ↦ ?_⟩⟩
      fin_cases v
      · exact lt_irrefl _ hlt
      · have h0 := Pi.lt_def.mp hlt |>.1 0; simp [hj0, hj1] at h0; linarith
      · have h0 := Pi.lt_def.mp hlt |>.1 0; simp [hj0, hj2] at h0; linarith
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨Finset.mem_univ _, fun v _ hlt ↦ ?_⟩⟩
      fin_cases v
      · have h1 := Pi.lt_def.mp hlt |>.1 1; simp [hj0, hj1] at h1; linarith
      · exact lt_irrefl _ hlt
      · have h1 := Pi.lt_def.mp hlt |>.1 1; simp [hj1, hj2] at h1; linarith
    · refine ⟨fun ⟨_, hmin⟩ ↦ False.elim (hmin 0 (Finset.mem_univ 0) h0_dom_2), fun h ↦ ?_⟩
      simp at h
  have hcard : (Multiobjective.frontZero Finset.univ J).card = 2 := by rw [hfront]; decide
  have hsel : Multiobjective.nsga2Select Finset.univ J 2 = ({0, 1} : Finset (Fin 3)) := by
    rw [← hfront]
    exact Finset.Subset.antisymm
      (Multiobjective.nsga2Select_subset_frontZero hcard.ge)
      (Multiobjective.frontZero_subset_nsga2Select hcard.le)
  exact ⟨fun i ↦ by fin_cases i <;> assumption, hfront, hsel⟩

private lemma se_tau2_lt_tau4 {x y : ℝ} (hx0 : 0 < x) (hx_hi : x ≤ 2 / 25) (hy_hi : y ≤ 4 / 25)
    (hratio : (25 / 13 : ℝ) * x ≤ y) :
    spectralEfficiency 2 1000 x < spectralEfficiency 4 1000 y := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hux : Real.log (1 + x) ≤ x := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  have h1y_pos : 0 < 1 + y := by linarith
  have hly : y / (1 + y) ≤ Real.log (1 + y) := by
    have hsub := Real.one_sub_inv_le_log_of_pos h1y_pos
    have hid : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [h1y_pos.ne']; ring
    rwa [← hid]
  have hy_bound : (5 / 6 : ℝ) * y ≤ y / (1 + y) := by rw [le_div_iff₀ h1y_pos]; nlinarith
  have hlog_cmp : (1 - (2 : ℝ) / 1000) * Real.log (1 + x) <
      (1 - (4 : ℝ) / 1000) * Real.log (1 + y) := by nlinarith
  simp only [spectralEfficiency_def, Real.logb]
  calc (1 - ((2 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) * (Real.log (1 + x) / Real.log 2)
      = ((1 - (2 : ℝ) / 1000) * Real.log (1 + x)) / Real.log 2 := by norm_num; ring
    _ < ((1 - (4 : ℝ) / 1000) * Real.log (1 + y)) / Real.log 2 :=
        div_lt_div_of_pos_right hlog_cmp hlog2_pos
    _ = (1 - ((4 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) * (Real.log (1 + y) / Real.log 2) := by
        norm_num; ring

private lemma lambda_tau2_lt_tau4 {p q d : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 100) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hd1 : 1 ≤ d) :
    spectralEfficiency 2 1000 (2 * q * (2 * ((2 : ℕ) * p / ((2 : ℕ) * p + 1))) / d) <
      spectralEfficiency 4 1000 (2 * q * (2 * ((4 : ℕ) * p / ((4 : ℕ) * p + 1))) / d) := by
  set x := 2 * q * (2 * ((2 : ℕ) * p / ((2 : ℕ) * p + 1))) / d
  set y := 2 * q * (2 * ((4 : ℕ) * p / ((4 : ℕ) * p + 1))) / d
  have h1 : 0 < (2 : ℝ) * p + 1 := by linarith
  have h2 : 0 < (4 : ℝ) * p + 1 := by linarith
  have hl2 : ((2 : ℕ) : ℝ) * p / (((2 : ℕ) : ℝ) * p + 1) ≤ 1 / 50 := by
    have : (2 : ℝ) * p / (2 * p + 1) ≤ 2 * p := div_le_self (by positivity) (by linarith)
    norm_num at this ⊢; linarith
  have hl4 : ((4 : ℕ) : ℝ) * p / (((4 : ℕ) : ℝ) * p + 1) ≤ 1 / 25 := by
    have : (4 : ℝ) * p / (4 * p + 1) ≤ 4 * p := div_le_self (by positivity) (by linarith)
    norm_num at this ⊢; linarith
  have hrat : (25 / 13 : ℝ) * (((2 : ℕ) : ℝ) * p / (((2 : ℕ) : ℝ) * p + 1)) ≤
      ((4 : ℕ) : ℝ) * p / (((4 : ℕ) : ℝ) * p + 1) := by
    rw [← sub_nonneg]
    have hid : ((4 : ℕ) : ℝ) * p / (((4 : ℕ) : ℝ) * p + 1) -
        (25 / 13 : ℝ) * (((2 : ℕ) : ℝ) * p / (((2 : ℕ) : ℝ) * p + 1)) =
        p * (2 - 96 * p) / (13 * (2 * p + 1) * (4 * p + 1)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hid]
    exact div_nonneg (mul_nonneg hp0.le (by linarith)) (by positivity)
  have hx0 : 0 < x := by positivity
  have hx_hi : x ≤ 2 / 25 := by
    refine div_le_of_le_mul₀ (by linarith) (by norm_num) ?_
    nlinarith [hl2]
  have hy_hi : y ≤ 4 / 25 := by
    refine div_le_of_le_mul₀ (by linarith) (by norm_num) ?_
    nlinarith [hl4]
  have hxy : (25 / 13 : ℝ) * x ≤ y := by
    have hmul : (25 / 13 : ℝ) * (2 * q * (2 * ((2 : ℕ) * p / ((2 : ℕ) * p + 1)))) ≤
        2 * q * (2 * ((4 : ℕ) * p / ((4 : ℕ) * p + 1))) := by nlinarith [hrat]
    simpa only [x, y, mul_div_assoc'] using div_le_div_of_nonneg_right hmul (by linarith)
  exact se_tau2_lt_tau4 hx0 hx_hi hy_hi hxy

/-- Formal refutation of the claim at `JUAM.tex:907-909` that `τ* = M + U` is optimal under
`C5`: on a valid `N = 2, L = 2, U = 1, M = 1, T = 1000` system satisfying
`MoopStandingHypotheses` (with every `a ∈ S` satisfying `StandingHypotheses`), feasible
allocations with `τ = M + U = 2` exist, and for every such feasible allocation `a`, updating
`τ := 4` remains feasible and strictly improves both `mmfObjective` and `aseObjective`
(hence `a` is neither Pareto efficient nor optimal for either objective). -/
theorem disproof_optimalPilotLength :
    ∃ (N L U M T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ)
      (Phi : (tau : ℕ) → Matrix (Fin tau) (Fin (U + M)) ℂ)
      (seMulticastMin : (m : Fin M) → Fin (K m) → ℝ) (seUnicastMin : Fin U → ℝ)
      (pUlMax qUlMax pDlUnMax pDlMuMax pDlMax : ℝ),
      let S : Set (ResourceAllocation U M K) :=
        {a | IsMoopFeasible .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi
          seMulticastMin seUnicastMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax a}
      MoopStandingHypotheses N L U M T K beta eta sigmaUlSq sigmaDlSq Phi
        seMulticastMin seUnicastMin pUlMax qUlMax pDlUnMax pDlMuMax pDlMax ∧
      (∀ a ∈ S, StandingHypotheses N L U M a.tau T K beta eta a.pUl a.pDl a.qUl a.qDl
        sigmaUlSq sigmaDlSq (Phi a.tau)) ∧
      (∃ a ∈ S, a.tau = M + U) ∧
      (∀ a ∈ S, a.tau = M + U →
        ∃ a' ∈ S, a'.tau ≤ T ∧
          Multiobjective.StronglyDominates
            (moopLossVec .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a')
            (moopLossVec .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi a) ∧
          ¬ Multiobjective.IsEfficient S
            (moopLossVec .mrt (N := N) (L := L) T beta eta sigmaUlSq sigmaDlSq Phi) a) := by
  exists 2, 2, 1, 1, 1000, (fun _ ↦ 1), (fun _ _ ↦ 1), (fun _ _ _ ↦ 1), 1, 1,
    (fun τ ↦ canonPilotMatrix τ 2), (fun _ _ ↦ 1 / 100), (fun _ ↦ 1 / 100),
    1 / 100, 1 / 100, 1, 1, 1
  intro S
  have hMoop := moopStanding_unit11 (T := 1000) (1 / 100) (1 / 100) 1 1 1 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hAll : ∀ a ∈ S, StandingHypotheses 2 2 1 1 a.tau 1000 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 1) a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) := by
    intro a haS
    have hH := standingHypotheses_of_isMoopFeasible_mrt (N := 2) (by omega) (by omega) (by omega)
      (by omega) (fun _ ↦ rfl) (by omega) (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
      (by norm_num) (by norm_num) (fun _ hτ ↦ conjTranspose_mul_canonPilotMatrix hτ)
      (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num) haS
    exact hH
  refine ⟨hMoop, hAll, ?_, ?_⟩
  · let a0 : ResourceAllocation 1 1 (fun _ ↦ 1) :=
      ⟨fun _ ↦ 1 / 100, fun _ _ ↦ 1 / 100, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, 2⟩
    have hH0 := standing_unit11_of_pos (tau := 2) (T := 1000) (by omega) (by omega)
      (pUl := a0.pUl) (pDl := a0.pDl) (qUl := a0.qUl) (qDl := a0.qDl)
      (by norm_num [a0]) (by norm_num [a0]) (by norm_num [a0]) (by norm_num [a0])
    obtain ⟨hu0, hm0⟩ := sinr_unit11_mrt a0 hH0
    simp only [a0, thetaSum_def, zetaSum_def, lambdaCoeff_def, xiCoeff_def,
      Fin.sum_univ_one, Fin.sum_univ_two] at hu0 hm0
    norm_num at hu0 hm0
    have hc1u : 1 / 100 ≤ unicastSE .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ))
        (fun _ _ _ ↦ 1) a0.pUl a0.pDl a0.qUl a0.qDl 1 1 (canonPilotMatrix 2 2) 0 := by
      rw [unicastSE_def, hu0]
      exact se_ge_of_sinr_nonneg (by omega) (by omega) (by norm_num) (by norm_num)
    have hc1m : 1 / 100 ≤ multicastSE .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ))
        (fun _ _ _ ↦ 1) a0.pUl a0.pDl a0.qUl a0.qDl 1 1 (canonPilotMatrix 2 2) 0 0 := by
      rw [multicastSE_def, hm0]
      exact se_ge_of_sinr_nonneg (by omega) (by omega) (by norm_num) (by norm_num)
    exact ⟨a0, feasible_unit11_of_mrt a0
      (by norm_num [a0]) (by norm_num [a0]) (by norm_num [a0]) (by norm_num [a0])
      (by norm_num [a0]) (by norm_num [a0]) (by norm_num [a0]) (by norm_num [a0])
      (by norm_num [a0]) (by decide) (by decide) hc1u hc1m, rfl⟩
  · intro a haS ha_tau
    let a' : ResourceAllocation 1 1 (fun _ ↦ 1) := { a with tau := 4 }
    have hHa := hAll a haS
    obtain ⟨hua, hma⟩ := sinr_unit11_mrt a hHa
    rcases haS with ⟨⟨hc1m, hc1u⟩, ⟨hc2u, hc2m⟩, ⟨hc3u, hc3m, hc3t⟩, _, _⟩
    have ha_pUl_le : a.pUl 0 ≤ 1 / 100 := hc2u 0
    have ha_qUl_le : a.qUl 0 0 ≤ 1 / 100 := hc2m 0 0
    have ha_pDl_le : a.pDl 0 ≤ 1 := by simpa using hc3u
    have ha_qDl_le : a.qDl 0 ≤ 1 := by simpa using hc3m
    rcases hHa with ⟨_, _, _, _, _, _, _, _, _, _, hpUl, hpDl, hqUl, hqDl, _, _, _⟩
    have hHa' := standing_unit11_of_pos (tau := 4) (T := 1000) (by omega) (by omega)
      (pUl := a'.pUl) (pDl := a'.pDl) (qUl := a'.qUl) (qDl := a'.qDl)
      (hpUl 0) (hpDl 0) (hqUl 0 0) (hqDl 0)
    obtain ⟨hua', hma'⟩ := sinr_unit11_mrt a' hHa'
    have hden_ge : (1 : ℝ) ≤ 1 + a.pDl 0 + a.qDl 0 := by linarith [hpDl 0, hqDl 0]
    have hse_u_lt : unicastSE .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1)
          a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 <
        unicastSE .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1)
          a'.pUl a'.pDl a'.qUl a'.qDl 1 1 (canonPilotMatrix 4 2) 0 := by
      rw [unicastSE_def, unicastSE_def, hua, hua', ha_tau]
      simp only [a', thetaSum_def, lambdaCoeff_def, Fin.sum_univ_two, mul_one, one_pow]
      have h2eq : (2 : ℕ) * a.pUl 0 / ((2 : ℕ) * a.pUl 0 + 1) +
          (2 : ℕ) * a.pUl 0 / ((2 : ℕ) * a.pUl 0 + 1) =
          2 * ((2 : ℕ) * a.pUl 0 / ((2 : ℕ) * a.pUl 0 + 1)) := by ring
      have h4eq : (4 : ℕ) * a.pUl 0 / ((4 : ℕ) * a.pUl 0 + 1) +
          (4 : ℕ) * a.pUl 0 / ((4 : ℕ) * a.pUl 0 + 1) =
          2 * ((4 : ℕ) * a.pUl 0 / ((4 : ℕ) * a.pUl 0 + 1)) := by ring
      rw [h2eq, h4eq]
      exact lambda_tau2_lt_tau4 (hpUl 0) ha_pUl_le (hpDl 0) ha_pDl_le hden_ge
    have hse_m_lt : multicastSE .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1)
          a.pUl a.pDl a.qUl a.qDl 1 1 (canonPilotMatrix a.tau 2) 0 0 <
        multicastSE .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1)
          a'.pUl a'.pDl a'.qUl a'.qDl 1 1 (canonPilotMatrix 4 2) 0 0 := by
      rw [multicastSE_def, multicastSE_def, hma, hma', ha_tau]
      simp only [a', zetaSum_def, xiCoeff_def, Fin.sum_univ_one, Fin.sum_univ_two,
        mul_one, one_pow]
      have h2eq : (2 : ℕ) * a.qUl 0 0 / (1 + (2 : ℕ) * a.qUl 0 0) +
          (2 : ℕ) * a.qUl 0 0 / (1 + (2 : ℕ) * a.qUl 0 0) =
          2 * ((2 : ℕ) * a.qUl 0 0 / ((2 : ℕ) * a.qUl 0 0 + 1)) := by ring
      have h4eq : (4 : ℕ) * a.qUl 0 0 / (1 + (4 : ℕ) * a.qUl 0 0) +
          (4 : ℕ) * a.qUl 0 0 / (1 + (4 : ℕ) * a.qUl 0 0) =
          2 * ((4 : ℕ) * a.qUl 0 0 / ((4 : ℕ) * a.qUl 0 0 + 1)) := by ring
      rw [h2eq, h4eq]
      exact lambda_tau2_lt_tau4 (hqUl 0 0) ha_qUl_le (hqDl 0) ha_qDl_le hden_ge
    have ha'_feas : a' ∈ S := feasible_unit11_of_mrt a' (hpUl 0) (hqUl 0 0) (hpDl 0) (hqDl 0)
      ha_pUl_le ha_qUl_le ha_pDl_le ha_qDl_le (by simpa using hc3t)
      (by norm_num [a']) (by norm_num [a']) (le_trans (hc1u 0) hse_u_lt.le)
      (le_trans (hc1m 0 0) hse_m_lt.le)
    obtain ⟨hmmf_a, hase_a⟩ := mmf_ase_unit11 (T := 1000) a
    obtain ⟨hmmf_a', hase_a'⟩ := mmf_ase_unit11 (T := 1000) a'
    have hdom : Multiobjective.StronglyDominates
        (moopLossVec .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) a')
        (moopLossVec .mrt (N := 2) (L := 2) 1000 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 1) 1 1
          (fun τ ↦ canonPilotMatrix τ 2) a) := by
      rw [Multiobjective.stronglyDominates_fin_two]
      simp only [moopLossVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, neg_lt_neg_iff]
      exact ⟨by rw [hmmf_a, hmmf_a']; exact hse_m_lt, by rw [hase_a, hase_a']; exact hse_u_lt⟩
    refine ⟨a', ha'_feas, by norm_num [a'], hdom, ?_⟩
    intro heff
    exact heff.not_lt ha'_feas hdom.lt

end Papers.arxiv_2203_04547

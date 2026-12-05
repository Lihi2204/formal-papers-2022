module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Qingqing Wu, Chong He, Shaodan
   Ma, Wen Chen, "Joint Active and Passive Beamforming Design for IRS-Aided
   Radar-Communication", arXiv:2203.14532 (v1), https://arxiv.org/abs/2203.14532. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14532.CaseISDR
public import Papers.arxiv_2203_14532.CaseIISDR

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Repaired Trace-Relaxed Case II Zero-Radar Existence and Uniqueness

Formalizes the repaired trace-ratio linearized Case II transmit-power minimization problem without
cross-correlation at fixed IRS phases `v` from Section IV and Section IV-C of Hua et al., *Joint
Active and Passive Beamforming Design for IRS-Aided Radar-Communication* (`arXiv:2203.14532v1`).

Under the trace-ratio radar relaxation `r_{r,th} (tr(B R B^H) + \sigma^2 N_r) \le tr(A R A^H)`,
the effective radar matrix `M_rad = A^H A - r_{r,th} B^H B` is Hermitian but not necessarily
positive semidefinite. Conic LP Slater strong duality, dual Case 1 collinearity / `Z`-absorption,
Case 2 rank-one tightening, zero-radar existence, and sharp zero-radar uniqueness are established
for arbitrary Hermitian `M_rad` with simple positive eigenvalues and non-orthogonal user channels.

## Main declarations and source correspondence

- `ISACV4.tex:520-526` (`\eqref{P3_const2}`): `caseIIRadarLinMat`,
  `caseIIRadarLinMat_isHermitian`, `IsCaseIITraceLinNoCrossCorrFeasible`,
  `IsCaseIITraceLinNoCrossCorrNoRadar`, `IsCaseIITraceLinNoCrossCorrSDRFeasible`,
  `caseIITraceLinSDR_of_feasible`, `caseIITraceLinSDR_rankOne_recovery`.
- Lagrangian, conic Slater strong duality, and KKT optimality: `caseIITraceLinDualBMat`,
  `caseIITraceLinDualCMat`, `caseIITraceLinSDRLagrangian`, `caseIITraceLinDualObjective`,
  `IsCaseIITraceLinSDRDualFeasible`, `IsCaseIITraceLinSDRKKT`, `exists_caseIITraceLinSDR_kkt`.
- `ISACV4.tex:636-640` (repaired trace-relaxed zero-radar analysis):
  `NonOrthogonalToPosEigenvectorsHerm`, `caseII_traceLin_case2_kkt_rank`,
  `caseII_theorem3_trace_relaxed_existence`, `caseII_theorem3_trace_relaxed_unique`.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Private trace-inner-product and rank-one helpers -/

private lemma hermTraceInner_one_left {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.hermTraceInner (1 : Matrix (Fin n) (Fin n) ℂ) X = X.trace.re := by
  rw [Matrix.hermTraceInner_def, Matrix.one_mul]

private lemma hermTraceInner_conj_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.hermTraceInner (Aᴴ * A) X = (A * X * Aᴴ).trace.re := by
  rw [Matrix.hermTraceInner_def]; congr 1; rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ (A * X)]

private lemma rank_posSemidef_le_one_outer {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.PosSemidef) (hr : W.rank ≤ 1) :
    ∃ w : EuclideanSpace ℂ (Fin n), W = outerVec w := by
  have hH := hW.isHermitian; rw [hH.rank_eq_card_non_zero_eigs] at hr
  by_cases h0 : ∀ i : Fin n, hH.eigenvalues i = 0
  · exact ⟨0, by rw [hH.eigenvalues_eq_zero_iff.mp (funext h0), outerVec_zero]⟩
  · push Not at h0; obtain ⟨i₀, hi₀⟩ := h0
    have huniq : ∀ j : Fin n, j ≠ i₀ → hH.eigenvalues j = 0 := fun j hji ↦ by
      by_contra hj
      have : 1 < Fintype.card {i : Fin n // hH.eigenvalues i ≠ 0} := Fintype.one_lt_card_iff.mpr
        ⟨⟨i₀, hi₀⟩, ⟨j, hj⟩, fun h ↦ hji (congrArg Subtype.val h).symm⟩
      omega
    refine ⟨((Real.sqrt (hH.eigenvalues i₀) : ℝ) : ℂ) • hH.eigenvectorBasis i₀, ?_⟩
    ext p q; rw [hH.apply_eq_sum_eigenvalues p q, Finset.sum_eq_single i₀]
    · have hrr : RCLike.ofReal (hH.eigenvalues i₀) =
          (Real.sqrt (hH.eigenvalues i₀) : ℂ) * (Real.sqrt (hH.eigenvalues i₀) : ℂ) := by
        simp only [← Complex.ofReal_mul, Real.mul_self_sqrt (hW.eigenvalues_nonneg i₀),
          RCLike.ofReal_eq_complex_ofReal]
      rw [outerVec_apply, hrr]; simp only [PiLp.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Matrix.IsHermitian.eigenvectorUnitary_apply]; ring
    · intro k _ hki; simp [huniq k hki]
    · exact fun hi0 ↦ False.elim (hi0 (Finset.mem_univ i₀))

private lemma rank_smul_outerVec_le_one {n : ℕ} (c : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    (c • outerVec u).rank ≤ 1 := by
  rw [show c • outerVec u = (c : ℂ) • outerVec u by ext a b; simp [Complex.real_smul]]
  by_cases h0 : (c : ℂ) = 0
  · rw [h0, zero_smul, Matrix.rank_zero]; omega
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)]
    exact rank_outerVec_le u

section Main
variable {K L M Nt Nr : ℕ}

/-! ### Linearized Trace-Ratio Radar Matrix and Feasibility -/

/-- Effective Hermitian radar matrix
$\mathbf{M}_{\mathrm{rad}} = \mathbf{A}^H\mathbf{A} - r_{r,\mathrm{th}}\mathbf{B}^H\mathbf{B}$
associated with the linearized trace-ratio radar constraint (`ISACV4.tex:525`). -/
noncomputable def caseIIRadarLinMat (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) :
    Matrix (Fin Nt) (Fin Nt) ℂ :=
  ch.targetMatrixᴴ * ch.targetMatrix -
    ch.radarSinrMin • ((irsInterferenceMatrix ch v)ᴴ * irsInterferenceMatrix ch v)

lemma caseIIRadarLinMat_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) :
    caseIIRadarLinMat ch v = ch.targetMatrixᴴ * ch.targetMatrix -
      ch.radarSinrMin • ((irsInterferenceMatrix ch v)ᴴ * irsInterferenceMatrix ch v) := by rfl

/-- `caseIIRadarLinMat ch v` is Hermitian for every `ch` and `v`. -/
theorem caseIIRadarLinMat_isHermitian (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) :
    (caseIIRadarLinMat ch v).IsHermitian := by
  rw [caseIIRadarLinMat_def]
  exact (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).sub
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (Matrix.isHermitian_conjTranspose_mul_self (irsInterferenceMatrix ch v)))

/-- Trace inner product against `caseIIRadarLinMat ch v` expands as
`Re tr(A X Aᴴ) - r_{r,th} Re tr(B X Bᴴ)`. -/
theorem hermTraceInner_caseIIRadarLinMat (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (X : Matrix (Fin Nt) (Fin Nt) ℂ) :
    Matrix.hermTraceInner (caseIIRadarLinMat ch v) X =
      (ch.targetMatrix * X * ch.targetMatrixᴴ).trace.re - ch.radarSinrMin *
        (irsInterferenceMatrix ch v * X * (irsInterferenceMatrix ch v)ᴴ).trace.re := by
  rw [caseIIRadarLinMat_def, Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
    hermTraceInner_conj_mul, hermTraceInner_conj_mul]

/-- Feasibility for the fixed-`v` trace-ratio linearized Case II problem without cross-correlation
constraint (`ISACV4.tex:523-526,636`). -/
def IsCaseIITraceLinNoCrossCorrFeasible (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : Prop :=
  isUnitModulus v ∧ (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
    ch.radarSinrMin * ((irsInterferenceMatrix ch v * txCovariance wc wr *
        (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
      (ch.targetMatrix * txCovariance wc wr * ch.targetMatrixᴴ).trace.re

lemma isCaseIITraceLinNoCrossCorrFeasible_def (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIITraceLinNoCrossCorrFeasible ch v wc wr = (isUnitModulus v ∧
      (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧ ch.radarSinrMin *
        ((irsInterferenceMatrix ch v * txCovariance wc wr *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
        (ch.targetMatrix * txCovariance wc wr * ch.targetMatrixᴴ).trace.re) := by rfl

@[simp, grind =] lemma isCaseIITraceLinNoCrossCorrFeasible_iff
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)} :
    IsCaseIITraceLinNoCrossCorrFeasible ch v wc wr ↔ isUnitModulus v ∧
      (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧ ch.radarSinrMin *
        ((irsInterferenceMatrix ch v * txCovariance wc wr *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
        (ch.targetMatrix * txCovariance wc wr * ch.targetMatrixᴴ).trace.re := by rfl

/-- Soundness of trace-ratio linearization for `IsCaseIINoCrossCorrFeasible` when `0 < Nr` and
`ch.IsWellPosed`. -/
theorem IsCaseIITraceLinNoCrossCorrFeasible.isCaseIINoCrossCorrFeasible
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (h : IsCaseIITraceLinNoCrossCorrFeasible ch v wc wr) (hwp : ch.IsWellPosed)
    (hNr : 0 < Nr) : IsCaseIINoCrossCorrFeasible ch v wc wr := by
  rw [isCaseIITraceLinNoCrossCorrFeasible_iff] at h; rw [IrsRadcomChannels.isWellPosed_iff] at hwp
  refine isCaseIINoCrossCorrFeasible_iff.mpr ⟨h.1, h.2.1, ?_⟩
  let R := txCovariance wc wr; have hR := txCovariance_posSemidef wc wr
  have hBRB : 0 ≤ (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re :=
    (RCLike.nonneg_iff.mp (hR.mul_mul_conjTranspose_same _).trace_nonneg).1
  have hden : 0 < (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ).trace.re +
      ch.noiseVar * (Nr : ℝ) :=
    add_pos_of_nonneg_of_pos hBRB (mul_pos hwp.1 (Nat.cast_pos.mpr hNr))
  exact ((le_div_iff₀ hden).mpr h.2.2).trans (radarSinr_ge_trace_div ch hwp.1 v hR)

/-- Zero-radar feasibility for the trace-ratio linearized Case II problem without
cross-correlation (`wr = 0`). -/
def IsCaseIITraceLinNoCrossCorrNoRadar (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) : Prop :=
  IsCaseIITraceLinNoCrossCorrFeasible ch v wc 0

lemma isCaseIITraceLinNoCrossCorrNoRadar_def (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIITraceLinNoCrossCorrNoRadar ch v wc =
      IsCaseIITraceLinNoCrossCorrFeasible ch v wc 0 := by rfl

@[simp, grind =] lemma isCaseIITraceLinNoCrossCorrNoRadar_iff
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} :
    IsCaseIITraceLinNoCrossCorrNoRadar ch v wc ↔
      IsCaseIITraceLinNoCrossCorrFeasible ch v wc 0 := by rfl

/-- Semidefinite relaxation feasibility for the fixed-`v` trace-ratio linearized Case II problem
without cross-correlation. -/
def IsCaseIITraceLinNoCrossCorrSDRFeasible (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  isUnitModulus v ∧ (∀ k : Fin K, (W k).PosSemidef) ∧ Z.PosSemidef ∧
    (∀ k : Fin K, (star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤ (1 / ch.commSinrMin k + 1) *
      (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
    ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
        (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
      (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re

lemma isCaseIITraceLinNoCrossCorrSDRFeasible_def (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W Z = (isUnitModulus v ∧
      (∀ k : Fin K, (W k).PosSemidef) ∧ Z.PosSemidef ∧ (∀ k : Fin K,
        (star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
          (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤ (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
      ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
        (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re) := by rfl

@[simp, grind =] lemma isCaseIITraceLinNoCrossCorrSDRFeasible_iff
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W Z ↔ isUnitModulus v ∧
      (∀ k : Fin K, (W k).PosSemidef) ∧ Z.PosSemidef ∧ (∀ k : Fin K,
        (star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
          (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤ (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
      ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
        (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re := by rfl

/-- Lifting a feasible beamformer tuple `(wc, wr)` to `(outerVec (wc k), ∑ i, outerVec (wr i))`
preserves linearized Case II feasibility and transmit power. -/
theorem caseIITraceLinSDR_of_feasible (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {wc : Fin K → EuclideanSpace ℂ (Fin Nt)}
    {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (hfeas : IsCaseIITraceLinNoCrossCorrFeasible ch v wc wr) :
    IsCaseIITraceLinNoCrossCorrSDRFeasible ch v
        (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) ∧
      caseIISDRObjective (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) =
        totalTxPower wc wr := by
  rcases isCaseIITraceLinNoCrossCorrFeasible_iff.mp hfeas with ⟨hv, hcomm, hrad⟩
  refine ⟨isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mpr ⟨hv, fun k ↦ outerVec_posSemidef (wc k),
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ outerVec_posSemidef (wr i), fun k ↦ ?_, ?_⟩,
    caseIISDRObjective_txCovariance wc wr⟩
  · have h1 := (commSinr_ge_iff_outerVec ch hwp v wc wr k).mp (hcomm k)
    rwa [sdrCovariance_txCovariance]
  · rwa [sdrCovariance_txCovariance]

/-- Any linearized Case II SDR solution `(W, 0)` with `∀ k, (W k).rank ≤ 1` recovers a feasible
zero-radar beamformer tuple `(wc, 0)` with identical transmit power. -/
theorem caseIITraceLinSDR_rankOne_recovery (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    (hfeas : IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W 0)
    (hrank : ∀ k : Fin K, (W k).rank ≤ 1) :
    ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt),
      IsCaseIITraceLinNoCrossCorrNoRadar ch v wc ∧
      totalTxPower wc 0 = caseIISDRObjective W 0 := by
  rcases isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hfeas with ⟨hv, hWpsd, _, hcomm, hrad⟩
  choose wc hwc using fun k : Fin K ↦ rank_posSemidef_le_one_outer (hWpsd k) (hrank k)
  have hcov : txCovariance wc 0 = sdrCovariance W 0 := by
    rw [sdrCovariance_def, txCovariance_def, add_zero]
    simp only [Pi.zero_apply, outerVec_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ (hwc k).symm
  refine ⟨wc, isCaseIITraceLinNoCrossCorrNoRadar_iff.mpr
    (isCaseIITraceLinNoCrossCorrFeasible_iff.mpr ⟨hv, fun k ↦ ?_, hcov ▸ hrad⟩), ?_⟩
  · rw [commSinr_ge_iff_outerVec ch hwp v wc 0 k, hcov, ← hwc k]; exact hcomm k
  · simp only [totalTxPower_def, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero, caseIISDRObjective_def, Matrix.trace_zero, Complex.zero_re]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hwc k, outerVec_trace_re]

/-! ### Lagrangian, Conic Slater Strong Duality, and KKT Optimality -/

/-- Dual matrix $\mathbf{B}_k = \mathbf{I}_{N_t} + \sum_{i \neq k} \lambda_i \mathbf{h}_i
\mathbf{h}_i^H - (\lambda_k / r_{k,\mathrm{th}}) \mathbf{h}_k \mathbf{h}_k^H -
\mu \mathbf{M}_{\mathrm{rad}}$ associated with `W k`. -/
noncomputable def caseIITraceLinDualBMat (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (1 : Matrix (Fin Nt) (Fin Nt) ℂ) + (∑ i ∈ Finset.univ.erase k,
    lam i • outerVec (effUserChannel ch v i)) - (lam k / ch.commSinrMin k) •
    outerVec (effUserChannel ch v k) - μ • caseIIRadarLinMat ch v

lemma caseIITraceLinDualBMat_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) :
    caseIITraceLinDualBMat ch v lam μ k = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) +
      (∑ i ∈ Finset.univ.erase k, lam i • outerVec (effUserChannel ch v i)) -
      (lam k / ch.commSinrMin k) • outerVec (effUserChannel ch v k) -
      μ • caseIIRadarLinMat ch v := by rfl

/-- Dual matrix $\mathbf{C} = \mathbf{I}_{N_t} + \sum_{k=1}^K \lambda_k \mathbf{h}_k
\mathbf{h}_k^H - \mu \mathbf{M}_{\mathrm{rad}}$ associated with auxiliary covariance `Z`. -/
noncomputable def caseIITraceLinDualCMat (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (1 : Matrix (Fin Nt) (Fin Nt) ℂ) +
    (∑ k : Fin K, lam k • outerVec (effUserChannel ch v k)) - μ • caseIIRadarLinMat ch v

lemma caseIITraceLinDualCMat_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    caseIITraceLinDualCMat ch v lam μ = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) +
      (∑ k : Fin K, lam k • outerVec (effUserChannel ch v k)) -
      μ • caseIIRadarLinMat ch v := by rfl

/-- Relation `B_k = C - (1 / r_{k,th} + 1) * lam_k * h_k h_k^H`. -/
lemma caseIITraceLinDualBMat_eq_sub (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) :
    caseIITraceLinDualBMat ch v lam μ k = caseIITraceLinDualCMat ch v lam μ -
      ((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k) := by
  rw [caseIITraceLinDualBMat_def, caseIITraceLinDualCMat_def,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ lam i • outerVec (effUserChannel ch v i))
      (Finset.mem_univ k),
    show ((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k) =
      (lam k / ch.commSinrMin k) • outerVec (effUserChannel ch v k) +
        lam k • outerVec (effUserChannel ch v k) by rw [← add_smul]; congr 1; ring]
  abel

/-- `caseIITraceLinDualCMat` is always Hermitian. -/
lemma caseIITraceLinDualCMat_isHermitian (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) : (caseIITraceLinDualCMat ch v lam μ).IsHermitian := by
  rw [caseIITraceLinDualCMat_def]
  exact (Matrix.isHermitian_one.add (isSelfAdjoint_sum Finset.univ fun k _ ↦
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) (outerVec_isHermitian _))).sub
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (caseIIRadarLinMat_isHermitian ch v))

/-- `caseIITraceLinDualBMat` is always Hermitian. -/
lemma caseIITraceLinDualBMat_isHermitian (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) :
    (caseIITraceLinDualBMat ch v lam μ k).IsHermitian := by
  rw [caseIITraceLinDualBMat_eq_sub]
  exact (caseIITraceLinDualCMat_isHermitian ch v lam μ).sub
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (outerVec_isHermitian _))

/-- Lagrangian of the linearized trace-ratio Case II SDR problem at fixed `v`. -/
noncomputable def caseIITraceLinSDRLagrangian (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) : ℝ :=
  caseIISDRObjective W Z + ∑ k : Fin K, lam k * ((star (effUserChannel ch v k).ofLp ⬝ᵥ
      sdrCovariance W Z *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar -
      (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ
        (effUserChannel ch v k).ofLp).re) +
    μ * (ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
      (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) -
      (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re)

lemma caseIITraceLinSDRLagrangian_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    caseIITraceLinSDRLagrangian ch v W Z lam μ = caseIISDRObjective W Z + ∑ k : Fin K, lam k *
      ((star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) +
      μ * (ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
        (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) -
        (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re) := by rfl

/-- Dual objective $\sum_{k=1}^K \lambda_k \sigma^2 + \mu r_{r,\mathrm{th}}\sigma^2 N_r$ of the
linearized Case II SDR dual problem. -/
def caseIITraceLinDualObjective (ch : IrsRadcomChannels K L M Nt Nr) (lam : Fin K → ℝ) (μ : ℝ) :
    ℝ :=
  (∑ k : Fin K, lam k * ch.noiseVar) + μ * (ch.radarSinrMin * ch.noiseVar * (Nr : ℝ))

lemma caseIITraceLinDualObjective_def (ch : IrsRadcomChannels K L M Nt Nr) (lam : Fin K → ℝ)
    (μ : ℝ) : caseIITraceLinDualObjective ch lam μ =
      (∑ k : Fin K, lam k * ch.noiseVar) +
        μ * (ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)) := by rfl

/-- Dual feasibility for the linearized trace-ratio Case II SDR problem. -/
def IsCaseIITraceLinSDRDualFeasible (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ μ ∧ (caseIITraceLinDualCMat ch v lam μ).PosSemidef ∧
    ∀ k : Fin K, (caseIITraceLinDualBMat ch v lam μ k).PosSemidef

lemma isCaseIITraceLinSDRDualFeasible_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    IsCaseIITraceLinSDRDualFeasible ch v lam μ = ((∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ μ ∧
      (caseIITraceLinDualCMat ch v lam μ).PosSemidef ∧
      ∀ k : Fin K, (caseIITraceLinDualBMat ch v lam μ k).PosSemidef) := by rfl

@[simp, grind =] lemma isCaseIITraceLinSDRDualFeasible_iff
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ} {lam : Fin K → ℝ} {μ : ℝ} :
    IsCaseIITraceLinSDRDualFeasible ch v lam μ ↔ (∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ μ ∧
      (caseIITraceLinDualCMat ch v lam μ).PosSemidef ∧
      ∀ k : Fin K, (caseIITraceLinDualBMat ch v lam μ k).PosSemidef := by rfl

private lemma caseIITraceLin_dualSum (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    (∑ k : Fin K, Matrix.hermTraceInner (caseIITraceLinDualBMat ch v lam μ k) (W k)) +
        Matrix.hermTraceInner (caseIITraceLinDualCMat ch v lam μ) Z =
      caseIISDRObjective W Z + (∑ k : Fin K, lam k * (Matrix.hermTraceInner
          (outerVec (effUserChannel ch v k)) (sdrCovariance W Z) - (1 / ch.commSinrMin k + 1) *
          Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W k))) -
        μ * Matrix.hermTraceInner (caseIIRadarLinMat ch v) (sdrCovariance W Z) := by
  have hC : Matrix.hermTraceInner (caseIITraceLinDualCMat ch v lam μ) Z = Z.trace.re +
      (∑ k : Fin K, lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) Z) -
      μ * Matrix.hermTraceInner (caseIIRadarLinMat ch v) Z := by
    rw [caseIITraceLinDualCMat_def, Matrix.hermTraceInner_sub_left,
      Matrix.hermTraceInner_add_left, hermTraceInner_one_left, Matrix.hermTraceInner_sum_left]
    simp [Matrix.hermTraceInner_smul_left]
  have hBk (k : Fin K) : Matrix.hermTraceInner (caseIITraceLinDualBMat ch v lam μ k) (W k) =
      (W k).trace.re + (∑ i : Fin K, lam i * Matrix.hermTraceInner
        (outerVec (effUserChannel ch v i)) (W k)) - lam k * ((1 / ch.commSinrMin k + 1) *
        Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W k)) -
        μ * Matrix.hermTraceInner (caseIIRadarLinMat ch v) (W k) := by
    rw [caseIITraceLinDualBMat_eq_sub, caseIITraceLinDualCMat_def, Matrix.hermTraceInner_sub_left,
      Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_add_left, hermTraceInner_one_left,
      Matrix.hermTraceInner_sum_left]
    simp only [Matrix.hermTraceInner_smul_left]; ring
  rw [hC, Finset.sum_congr rfl fun k _ ↦ hBk k, caseIISDRObjective_def, sdrCovariance_def]
  simp only [Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_sum_right, mul_sub, mul_add,
    Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i ↦
    lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W i))]; ring

/-- Trace-inner-product decomposition of `caseIITraceLinSDRLagrangian` in terms of the dual
matrices `caseIITraceLinDualBMat` and `caseIITraceLinDualCMat`. -/
theorem caseIITraceLinSDRLagrangian_eq_hermTraceInner (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    caseIITraceLinSDRLagrangian ch v W Z lam μ =
      (∑ k : Fin K, Matrix.hermTraceInner (caseIITraceLinDualBMat ch v lam μ k) (W k)) +
        Matrix.hermTraceInner (caseIITraceLinDualCMat ch v lam μ) Z +
        caseIITraceLinDualObjective ch lam μ := by
  rw [caseIITraceLin_dualSum, caseIITraceLinSDRLagrangian_def, caseIITraceLinDualObjective_def,
    hermTraceInner_caseIIRadarLinMat]
  simp_rw [← hermTraceInner_outerVec]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_comm _ ch.noiseVar]; ring

/-- Karush–Kuhn–Tucker primal–dual optimality and complementary slackness for the linearized
trace-ratio Case II SDR problem at fixed `v`. -/
def IsCaseIITraceLinSDRKKT (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) : Prop :=
  IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W Z ∧
    (∀ W' Z', IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W' Z' →
      caseIISDRObjective W Z ≤ caseIISDRObjective W' Z') ∧
    IsCaseIITraceLinSDRDualFeasible ch v lam μ ∧ (∀ lam' μ',
      IsCaseIITraceLinSDRDualFeasible ch v lam' μ' →
      caseIITraceLinDualObjective ch lam' μ' ≤ caseIITraceLinDualObjective ch lam μ) ∧
    caseIITraceLinDualObjective ch lam μ = caseIISDRObjective W Z ∧
    caseIITraceLinDualCMat ch v lam μ * Z = 0 ∧
    (∀ k : Fin K, caseIITraceLinDualBMat ch v lam μ k * W k = 0) ∧
    (∀ k : Fin K, lam k * ((star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) = 0) ∧
    μ * ((ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re - ch.radarSinrMin *
      ((irsInterferenceMatrix ch v * sdrCovariance W Z *
        (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ))) = 0

lemma isCaseIITraceLinSDRKKT_def (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    IsCaseIITraceLinSDRKKT ch v W Z lam μ = (IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W Z ∧
      (∀ W' Z', IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W' Z' →
        caseIISDRObjective W Z ≤ caseIISDRObjective W' Z') ∧
      IsCaseIITraceLinSDRDualFeasible ch v lam μ ∧ (∀ lam' μ',
        IsCaseIITraceLinSDRDualFeasible ch v lam' μ' →
        caseIITraceLinDualObjective ch lam' μ' ≤ caseIITraceLinDualObjective ch lam μ) ∧
      caseIITraceLinDualObjective ch lam μ = caseIISDRObjective W Z ∧
      caseIITraceLinDualCMat ch v lam μ * Z = 0 ∧
      (∀ k : Fin K, caseIITraceLinDualBMat ch v lam μ k * W k = 0) ∧ (∀ k : Fin K, lam k *
        ((star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
          (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
          (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) = 0) ∧
      μ * ((ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re - ch.radarSinrMin *
        ((irsInterferenceMatrix ch v * sdrCovariance W Z *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ))) = 0) := by rfl

@[simp, grind =] lemma isCaseIITraceLinSDRKKT_iff {ch : IrsRadcomChannels K L M Nt Nr}
    {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    {lam : Fin K → ℝ} {μ : ℝ} :
    IsCaseIITraceLinSDRKKT ch v W Z lam μ ↔ IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W Z ∧
      (∀ W' Z', IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W' Z' →
        caseIISDRObjective W Z ≤ caseIISDRObjective W' Z') ∧
      IsCaseIITraceLinSDRDualFeasible ch v lam μ ∧ (∀ lam' μ',
        IsCaseIITraceLinSDRDualFeasible ch v lam' μ' →
        caseIITraceLinDualObjective ch lam' μ' ≤ caseIITraceLinDualObjective ch lam μ) ∧
      caseIITraceLinDualObjective ch lam μ = caseIISDRObjective W Z ∧
      caseIITraceLinDualCMat ch v lam μ * Z = 0 ∧
      (∀ k : Fin K, caseIITraceLinDualBMat ch v lam μ k * W k = 0) ∧ (∀ k : Fin K, lam k *
        ((star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
          (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
          (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) = 0) ∧
      μ * ((ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re - ch.radarSinrMin *
        ((irsInterferenceMatrix ch v * sdrCovariance W Z *
          (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ))) = 0 := by rfl

section ConicLP

private abbrev CaseIIPrimalSpace (K Nt nRad : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin K ⊕ Unit ↦ Matrix.HermFrobenius (Fin Nt)) ×
    EuclideanSpace ℝ (Fin K ⊕ Fin nRad))

private abbrev CaseIIDualSpace (K nRad : ℕ) := EuclideanSpace ℝ (Fin K ⊕ Fin nRad)

private noncomputable def caseIICone (K Nt nRad : ℕ) :
    ProperCone ℝ (CaseIIPrimalSpace K Nt nRad) :=
  (ProperCone.piHermPsdCone (fun _ : Fin K ⊕ Unit ↦ Fin Nt)).prodLp
    (ProperCone.nonnegOrthant (Fin K ⊕ Fin nRad))

private noncomputable def caseIICostVec (K Nt nRad : ℕ) : CaseIIPrimalSpace K Nt nRad :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ⊕ Unit ↦
    Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one), 0)

private noncomputable def caseIIRhsVec (ch : IrsRadcomChannels K L M Nt Nr) (nRad : ℕ) :
    CaseIIDualSpace K nRad :=
  WithLp.toLp 2 fun j : Fin K ⊕ Fin nRad ↦ match j with
    | Sum.inl _ => ch.noiseVar | Sum.inr _ => ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)

private noncomputable def caseIIPrimalMap (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) : CaseIIPrimalSpace K Nt nRad →L[ℝ] CaseIIDualSpace K nRad :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun j : Fin K ⊕ Fin nRad ↦
        let W := fun k : Fin K ↦ (x.fst (Sum.inl k)).toMatrix
        let Z := (x.fst (Sum.inr ())).toMatrix
        match j with
        | Sum.inl k => (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
            (outerVec (effUserChannel ch v k)) (W k) - Matrix.hermTraceInner
            (outerVec (effUserChannel ch v k)) (sdrCovariance W Z) - x.snd.ofLp (Sum.inl k)
        | Sum.inr j₀ => Matrix.hermTraceInner (caseIIRadarLinMat ch v)
            (sdrCovariance W Z) - x.snd.ofLp (Sum.inr j₀)
      map_add' _ _ := by
        ext j; cases j <;> simp only [sdrCovariance_def, WithLp.add_fst, WithLp.add_snd,
          PiLp.add_apply, map_add, Finset.sum_add_distrib, Matrix.hermTraceInner_add_right] <;>
          ring
      map_smul' _ _ := by
        ext j; cases j <;> simp only [sdrCovariance_def, smul_eq_mul, RingHom.id_apply,
          WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul, ← Finset.smul_sum,
          ← smul_add, Matrix.hermTraceInner_smul_right] <;> ring }

private lemma inner_caseIICostVec_eq {nRad : ℕ} (x : CaseIIPrimalSpace K Nt nRad) :
    inner ℝ (caseIICostVec K Nt nRad) x = caseIISDRObjective
      (fun k : Fin K ↦ (x.fst (Sum.inl k)).toMatrix) (x.fst (Sum.inr ())).toMatrix := by
  rw [caseIICostVec, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero,
    PiLp.inner_apply, Fintype.sum_sum_type, caseIISDRObjective_def]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.HermFrobenius.inner_eq_re_trace_mul]
  · rw [Fintype.sum_unique]; simp [Matrix.HermFrobenius.inner_eq_re_trace_mul]

private noncomputable def caseIIDualSlackVec (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) (y : CaseIIDualSpace K nRad) : CaseIIPrimalSpace K Nt nRad :=
  let lam := fun k : Fin K ↦ y.ofLp (Sum.inl k); let μ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  WithLp.toLp 2 (WithLp.toLp 2 fun j : Fin K ⊕ Unit ↦ match j with
    | Sum.inl k => Matrix.HermFrobenius.ofIsHermitian (caseIITraceLinDualBMat ch v lam μ k)
        (caseIITraceLinDualBMat_isHermitian ch v lam μ k)
    | Sum.inr () => Matrix.HermFrobenius.ofIsHermitian (caseIITraceLinDualCMat ch v lam μ)
        (caseIITraceLinDualCMat_isHermitian ch v lam μ), y)

private lemma inner_caseIIDualSlackVec_eq (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) (x : CaseIIPrimalSpace K Nt nRad) (y : CaseIIDualSpace K nRad) :
    inner ℝ x (caseIIDualSlackVec ch v nRad y) =
      (∑ k : Fin K, Matrix.hermTraceInner (caseIITraceLinDualBMat ch v
        (fun i ↦ y.ofLp (Sum.inl i)) (∑ j : Fin nRad, y.ofLp (Sum.inr j)) k)
        (x.fst (Sum.inl k)).toMatrix) +
        Matrix.hermTraceInner (caseIITraceLinDualCMat ch v (fun i ↦ y.ofLp (Sum.inl i))
          (∑ j : Fin nRad, y.ofLp (Sum.inr j))) (x.fst (Sum.inr ())).toMatrix +
        (∑ k : Fin K, y.ofLp (Sum.inl k) * x.snd.ofLp (Sum.inl k)) +
        (∑ j : Fin nRad, y.ofLp (Sum.inr j) * x.snd.ofLp (Sum.inr j)) := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.ofLp.1 (caseIIDualSlackVec ch v nRad y).ofLp.1 + inner ℝ x.ofLp.2 y = _
  rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  have hterm (j : Fin K ⊕ Unit) : inner ℝ (x.ofLp.1.ofLp j)
      ((caseIIDualSlackVec ch v nRad y).ofLp.1.ofLp j) = Matrix.hermTraceInner
        ((caseIIDualSlackVec ch v nRad y).ofLp.1.ofLp j).toMatrix (x.fst j).toMatrix := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.hermTraceInner_comm]; rfl
  simp only [hterm, RCLike.inner_apply, conj_trivial]; dsimp only [caseIIDualSlackVec]
  simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian]; exact (add_assoc _ _ _).symm

private lemma caseIICostVec_sub_adjoint_eq (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) (y : CaseIIDualSpace K nRad) :
    caseIICostVec K Nt nRad - (caseIIPrimalMap ch v nRad).adjoint y =
      caseIIDualSlackVec ch v nRad y := by
  apply ext_inner_left ℝ; intro x
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (caseIICostVec K Nt nRad) x, inner_caseIICostVec_eq,
    inner_caseIIDualSlackVec_eq, caseIITraceLin_dualSum]
  have hAy : inner ℝ (caseIIPrimalMap ch v nRad x) y = (∑ k : Fin K, y.ofLp (Sum.inl k) *
      ((1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner (outerVec (effUserChannel ch v k))
        (x.fst (Sum.inl k)).toMatrix - Matrix.hermTraceInner (outerVec (effUserChannel ch v k))
        (sdrCovariance (fun k ↦ (x.fst (Sum.inl k)).toMatrix) (x.fst (Sum.inr ())).toMatrix) -
        x.snd.ofLp (Sum.inl k))) + (∑ j : Fin nRad, y.ofLp (Sum.inr j) *
      (Matrix.hermTraceInner (caseIIRadarLinMat ch v) (sdrCovariance (fun k ↦
        (x.fst (Sum.inl k)).toMatrix) (x.fst (Sum.inr ())).toMatrix) -
        x.snd.ofLp (Sum.inr j))) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp only [RCLike.inner_apply, conj_trivial]; rfl
  rw [hAy]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

private lemma half_one_sub_smul_posDef_herm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 / (4 * ((∑ i : Fin n, |hM.eigenvalues i|) + 1))) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - c • M).PosDef := by
  classical
  rw [show (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - c • M = (1 / 2 : ℝ) •
    ((1 : Matrix (Fin n) (Fin n) ℂ) - (2 * c) • M) by
    rw [smul_sub, smul_smul, show (1 / 2 : ℝ) * (2 * c) = c by ring]]
  refine Matrix.PosDef.smul ?_ (by norm_num); rw [hM.posDef_one_sub_smul_iff]; intro j
  by_cases hj0 : 0 ≤ hM.eigenvalues j
  · let S : ℝ := ∑ i : Fin n, |hM.eigenvalues i|
    have hjS : hM.eigenvalues j ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i : Fin n ↦ |hM.eigenvalues i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ j))
    have h2c : 2 * c * hM.eigenvalues j ≤ 2 * (1 / (4 * (S + 1))) * S :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by norm_num)) hjS hj0 (by positivity)
    have hlt : 2 * (1 / (4 * (S + 1))) * S < 1 := by
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      rw [show 2 * (1 / (4 * (S + 1))) * S = (2 * S) / (4 * (S + 1)) by ring,
        div_lt_one (by positivity)]; linarith
    linarith
  · nlinarith [not_le.mp hj0]

private lemma caseIICone_hasDualSlater (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    (v : Fin M → ℂ) (nRad : ℕ) (hnRad : nRad ≤ 1) :
    (caseIICone K Nt nRad).HasDualSlater (caseIIPrimalMap ch v nRad)
      (caseIICostVec K Nt nRad) := by
  classical
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨_, hcomm_min, _, _⟩
  let hMrad := caseIIRadarLinMat_isHermitian ch v
  let lam : Fin K → ℝ := fun k ↦ ch.commSinrMin k / (4 * (‖effUserChannel ch v k‖ ^ 2 + 1))
  let μ₀ : ℝ := 1 / (4 * ((∑ i : Fin Nt, |hMrad.eigenvalues i|) + 1))
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; positivity
  let y : CaseIIDualSpace K nRad := WithLp.toLp 2 (Sum.elim lam fun _ : Fin nRad ↦ μ₀)
  refine ⟨y, ?_⟩
  rw [caseIICostVec_sub_adjoint_eq, caseIICone, ProperCone.innerDual_prodLp,
    ProperCone.innerDual_piHermPsdCone, (ProperCone.isSelfDual_nonnegOrthant _).innerDual_eq,
    ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_piHermPsdCone_iff,
    ProperCone.mem_interior_nonnegOrthant_iff]
  let μ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  have hμ0 : 0 ≤ μ := by rw [show μ = (nRad : ℝ) * μ₀ by simp [μ, y]]; positivity
  have hμle : μ ≤ μ₀ := by
    rw [show μ = (nRad : ℝ) * μ₀ by simp [μ, y]]
    nlinarith [show (nRad : ℝ) ≤ 1 by exact_mod_cast hnRad]
  have hApos := half_one_sub_smul_posDef_herm hMrad hμ0 hμle
  have hlam_pos (k : Fin K) : 0 < lam k := div_pos (hcomm_min k) (by positivity)
  have h1half : (1 : Matrix (Fin Nt) (Fin Nt) ℂ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) + (1 / 2 : ℝ) • 1 := by
    rw [← add_smul]; norm_num
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · cases j with
    | inl k =>
        have hHpos : ((1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
            (lam k / ch.commSinrMin k) • outerVec (effUserChannel ch v k)).PosDef := by
          have hP := outerVec_posSemidef (effUserChannel ch v k)
          refine half_one_sub_smul_posDef_herm hP.isHermitian
            (div_nonneg (hlam_pos k).le (hcomm_min k).le) (Eq.le ?_)
          have hsum : ∑ i : Fin Nt, |hP.isHermitian.eigenvalues i| =
              ‖effUserChannel ch v k‖ ^ 2 := by
            simp_rw [abs_of_nonneg (hP.eigenvalues_nonneg _)]
            rw [← outerVec_trace_re, hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
            simp
          rw [hsum]; dsimp [lam]; have := (hcomm_min k).ne'; field_simp
        rw [show ((caseIIDualSlackVec ch v nRad y).fst (Sum.inl k)).toMatrix = (((1 / 2 : ℝ) •
            (1 : Matrix (Fin Nt) (Fin Nt) ℂ) - μ • caseIIRadarLinMat ch v) +
            ((1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) - (lam k / ch.commSinrMin k) •
              outerVec (effUserChannel ch v k))) + ∑ i ∈ Finset.univ.erase k,
            lam i • outerVec (effUserChannel ch v i) by
          change caseIITraceLinDualBMat ch v lam μ k = _; rw [caseIITraceLinDualBMat_def]
          nth_rw 1 [h1half]; simp only [sub_eq_add_neg]; ac_rfl]
        exact (hApos.add hHpos).add_posSemidef
          (Matrix.posSemidef_sum _ fun i _ ↦ (outerVec_posSemidef _).smul (hlam_pos i).le)
    | inr u =>
        cases u; rw [show ((caseIIDualSlackVec ch v nRad y).fst (Sum.inr ())).toMatrix =
            (((1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) - μ • caseIIRadarLinMat ch v) +
              (1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)) + ∑ k : Fin K,
            lam k • outerVec (effUserChannel ch v k) by
          change caseIITraceLinDualCMat ch v lam μ = _; rw [caseIITraceLinDualCMat_def]
          nth_rw 1 [h1half]; simp only [sub_eq_add_neg]; ac_rfl]
        exact (hApos.add (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2))).add_posSemidef
          (Matrix.posSemidef_sum _ fun k _ ↦ (outerVec_posSemidef _).smul (hlam_pos k).le)
  · change 0 < y.ofLp j; cases j with | inl k => exact hlam_pos k | inr _ => exact hμ₀_pos

private noncomputable def caseIISlackVec (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    CaseIIDualSpace K nRad :=
  WithLp.toLp 2 fun j : Fin K ⊕ Fin nRad ↦ match j with
    | Sum.inl k => (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
        (outerVec (effUserChannel ch v k)) (W k) - Matrix.hermTraceInner
        (outerVec (effUserChannel ch v k)) (sdrCovariance W Z) - ch.noiseVar
    | Sum.inr _ => Matrix.hermTraceInner (caseIIRadarLinMat ch v) (sdrCovariance W Z) -
        ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)

private noncomputable def caseIIPrimalVec (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (hW : ∀ k, (W k).IsHermitian)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (hZ : Z.IsHermitian) : CaseIIPrimalSpace K Nt nRad :=
  WithLp.toLp 2 (WithLp.toLp 2 fun j : Fin K ⊕ Unit ↦ match j with
    | Sum.inl k => Matrix.HermFrobenius.ofIsHermitian (W k) (hW k)
    | Sum.inr () => Matrix.HermFrobenius.ofIsHermitian Z hZ, caseIISlackVec ch v nRad W Z)

private lemma caseIIPrimalMap_caseIIPrimalVec (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (nRad : ℕ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (hW : ∀ k, (W k).IsHermitian)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (hZ : Z.IsHermitian) :
    caseIIPrimalMap ch v nRad (caseIIPrimalVec ch v nRad W hW Z hZ) =
      caseIIRhsVec ch nRad := by
  ext j; cases j with
  | inl k => change _ - (caseIISlackVec ch v nRad W Z).ofLp (Sum.inl k) = _
             dsimp [caseIISlackVec, caseIIPrimalVec, caseIIRhsVec]; ring
  | inr j₀ => change _ - (caseIISlackVec ch v nRad W Z).ofLp (Sum.inr j₀) = _
              dsimp [caseIISlackVec, caseIIPrimalVec, caseIIRhsVec]; ring

private lemma caseIICone_hasPrimalSlater (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {W₀ : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z₀ : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W₀ Z₀)
    {nRad : ℕ} (hnRad : nRad ≤ 1)
    (hr : nRad = 1 → 0 < ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)) :
    (caseIICone K Nt nRad).HasPrimalSlater (caseIIPrimalMap ch v nRad)
      (caseIIRhsVec ch nRad) := by
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨hσ, hcomm_min, _, _⟩
  rcases isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hfeas with ⟨_, hW₀, hZ₀, hcomm₀, hrad₀⟩
  let num : ℝ := min ch.noiseVar
    (if 0 < ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) then
      ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) else ch.noiseVar)
  have hnum_pos : 0 < num := by dsimp [num]; split_ifs with h <;> exact lt_min hσ (by linarith)
  let D : ℝ := (∑ k : Fin K, ‖effUserChannel ch v k‖ ^ 2) +
    |(caseIIRadarLinMat ch v).trace.re| + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let δ : ℝ := num / (2 * ((K : ℝ) + 1) * D)
  have hδ : 0 < δ := div_pos hnum_pos (by positivity)
  have hKδ_eq : ((K : ℝ) + 1) * δ = num / (2 * D) := by
    have hK : (K : ℝ) + 1 ≠ 0 := by positivity
    dsimp [δ]; field_simp
  have hKδ_bd {a : ℝ} (haD : a ≤ D) : ((K : ℝ) + 1) * δ * a ≤ num / 2 := by
    rw [hKδ_eq, show num / (2 * D) * a = (num / 2) * (a / D) by
      have hD0 : D ≠ 0 := hD_pos.ne'; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hD_pos).mpr haD)
  let W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ :=
    fun k ↦ (2 : ℝ) • W₀ k + δ • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
  let Z : Matrix (Fin Nt) (Fin Nt) ℂ := (2 : ℝ) • Z₀ + δ • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
  have hS : sdrCovariance W Z = (2 : ℝ) • sdrCovariance W₀ Z₀ +
      (((K : ℝ) + 1) * δ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) := by
    ext p q; simp only [sdrCovariance_def, W, Z, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, add_mul,
      mul_add, Finset.mul_sum]; push_cast; ring
  have hW_pd (k : Fin K) : (W k).PosDef :=
    (Matrix.PosDef.one.smul hδ).posSemidef_add ((hW₀ k).smul (by norm_num))
  have hZ_pd : Z.PosDef := (Matrix.PosDef.one.smul hδ).posSemidef_add (hZ₀.smul (by norm_num))
  refine ⟨caseIIPrimalVec ch v nRad W (fun k ↦ (hW_pd k).isHermitian) Z hZ_pd.isHermitian,
    ?_, caseIIPrimalMap_caseIIPrimalVec _ _ _ _ _ _ _⟩
  rw [caseIICone, ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_piHermPsdCone_iff,
    ProperCone.mem_interior_nonnegOrthant_iff]
  refine ⟨fun j ↦ by cases j with | inl k => exact hW_pd k | inr u => cases u; exact hZ_pd,
    fun j ↦ ?_⟩
  cases j with
  | inl k =>
      change 0 < (caseIISlackVec ch v nRad W Z).ofLp (Sum.inl k); dsimp [caseIISlackVec]
      have h1 : Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W k) = 2 *
          Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W₀ k) +
          δ * ‖effUserChannel ch v k‖ ^ 2 := by
        simp [W, Matrix.hermTraceInner_comm (outerVec _) 1, hermTraceInner_one_left]
      have h2 : Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (sdrCovariance W Z) =
          2 * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (sdrCovariance W₀ Z₀) +
          ((K : ℝ) + 1) * δ * ‖effUserChannel ch v k‖ ^ 2 := by
        rw [hS, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
          Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_comm (outerVec _) 1,
          hermTraceInner_one_left, outerVec_trace_re]
      have hk0 := hcomm₀ k
      rw [← hermTraceInner_outerVec (sdrCovariance W₀ Z₀),
        ← hermTraceInner_outerVec (W₀ k)] at hk0
      have hα : 0 ≤ (1 / ch.commSinrMin k + 1) * (δ * ‖effUserChannel ch v k‖ ^ 2) := by
        have := hcomm_min k; positivity
      have hle_D : ‖effUserChannel ch v k‖ ^ 2 ≤ D := by
        have := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖effUserChannel ch v i‖)
          (Finset.mem_univ k)
        dsimp [D]; linarith [abs_nonneg (caseIIRadarLinMat ch v).trace.re]
      have hbd : ((K : ℝ) + 1) * δ * ‖effUserChannel ch v k‖ ^ 2 ≤ ch.noiseVar / 2 :=
        (hKδ_bd hle_D).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      rw [h1, h2]; linarith
  | inr j₀ =>
      change 0 < (caseIISlackVec ch v nRad W Z).ofLp (Sum.inr j₀); dsimp [caseIISlackVec]
      have hrad_pos : 0 < ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) :=
        hr (by have := j₀.isLt; omega)
      have hrad₀' : ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) ≤
          Matrix.hermTraceInner (caseIIRadarLinMat ch v) (sdrCovariance W₀ Z₀) := by
        rw [hermTraceInner_caseIIRadarLinMat]; linarith
      have hle_D : |(caseIIRadarLinMat ch v).trace.re| ≤ D := by
        have hsum_nn : 0 ≤ ∑ i : Fin K, ‖effUserChannel ch v i‖ ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        dsimp [D]; linarith
      have hbd : ((K : ℝ) + 1) * δ * |(caseIIRadarLinMat ch v).trace.re| ≤
          (ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)) / 2 := by
        refine (hKδ_bd hle_D).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
        dsimp [num]; split_ifs; exact min_le_right _ _
      have htr : -((ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)) / 2) ≤
          ((K : ℝ) + 1) * δ * (caseIIRadarLinMat ch v).trace.re := by
        nlinarith [neg_abs_le (caseIIRadarLinMat ch v).trace.re,
          show 0 ≤ ((K : ℝ) + 1) * δ by positivity]
      rw [hS, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
        Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_comm _ 1, hermTraceInner_one_left]
      linarith

private lemma caseIIPrimalMap_mk_mem (ch : IrsRadcomChannels K L M Nt Nr) {v : Fin M → ℂ}
    {nRad : ℕ} {W' : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z' : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hfeas : IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W' Z') :
    ∃ x' : CaseIIPrimalSpace K Nt nRad,
      x' ∈ (caseIICone K Nt nRad).primalFeasible (caseIIPrimalMap ch v nRad)
        (caseIIRhsVec ch nRad) ∧
        inner ℝ (caseIICostVec K Nt nRad) x' = caseIISDRObjective W' Z' := by
  rcases isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hfeas with
    ⟨_, hW'_psd, hZ'_psd, hcomm', hrad'⟩
  refine ⟨caseIIPrimalVec ch v nRad W' (fun k ↦ (hW'_psd k).isHermitian) Z' hZ'_psd.isHermitian,
    ⟨?_, caseIIPrimalMap_caseIIPrimalVec _ _ _ _ _ _ _⟩, by rw [inner_caseIICostVec_eq]; rfl⟩
  rw [caseIICone, ProperCone.mem_prodLp_iff, ProperCone.mem_piHermPsdCone_iff,
    ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun j ↦ by cases j with | inl k => exact hW'_psd k | inr u => cases u; exact hZ'_psd,
    fun j ↦ ?_⟩
  cases j with
  | inl k =>
      have hk := hcomm' k
      rw [← hermTraceInner_outerVec (sdrCovariance W' Z'), ← hermTraceInner_outerVec (W' k)] at hk
      change 0 ≤ (caseIISlackVec ch v nRad W' Z').ofLp (Sum.inl k)
      dsimp [caseIISlackVec]; linarith
  | inr j₀ =>
      change 0 ≤ (caseIISlackVec ch v nRad W' Z').ofLp (Sum.inr j₀)
      dsimp [caseIISlackVec]; rw [hermTraceInner_caseIIRadarLinMat]; linarith

end ConicLP

/-- Slater strong duality and Karush–Kuhn–Tucker optimality for the linearized trace-ratio Case II
SDR problem at fixed `v`. -/
theorem exists_caseIITraceLinSDR_kkt (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    {v : Fin M → ℂ} (hfeas : ∃ W₀ Z₀, IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W₀ Z₀) :
    ∃ (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
      (lam : Fin K → ℝ) (μ : ℝ), IsCaseIITraceLinSDRKKT ch v W Z lam μ := by
  classical
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨hσ, _, hrad_min, _⟩
  obtain ⟨W₀, Z₀, hW₀Z₀⟩ := hfeas
  let nRad : ℕ := if 0 < ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) then 1 else 0
  obtain ⟨_, _, _, x, y, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (caseIICone_hasPrimalSlater ch hwp hW₀Z₀ (by dsimp [nRad]; split_ifs <;> omega)
        (by dsimp [nRad]; split_ifs with h <;> simp_all))
      (caseIICone_hasDualSlater ch hwp v nRad (by dsimp [nRad]; split_ifs <;> omega))
  let W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ := fun k ↦ (x.fst (Sum.inl k)).toMatrix
  let Z : Matrix (Fin Nt) (Fin Nt) ℂ := (x.fst (Sum.inr ())).toMatrix
  let lam : Fin K → ℝ := fun k ↦ y.ofLp (Sum.inl k)
  let μ : ℝ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  have hx_mem := hxOpt.1.1; have hx_eq := hxOpt.1.2
  rw [caseIICone, ProperCone.mem_prodLp_iff, ProperCone.mem_piHermPsdCone_iff,
    ProperCone.mem_nonnegOrthant_iff] at hx_mem
  have hW_psd (k : Fin K) : (W k).PosSemidef := hx_mem.1 (Sum.inl k)
  have hZ_psd : Z.PosSemidef := hx_mem.1 (Sum.inr ())
  have hcomm_eq (k : Fin K) : (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
      (outerVec (effUserChannel ch v k)) (W k) - Matrix.hermTraceInner
      (outerVec (effUserChannel ch v k)) (sdrCovariance W Z) - x.snd.ofLp (Sum.inl k) =
      ch.noiseVar := congrArg (fun z : CaseIIDualSpace K nRad ↦ z.ofLp (Sum.inl k)) hx_eq
  have hcomm (k : Fin K) : (star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
      (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤ (1 / ch.commSinrMin k + 1) *
      (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re := by
    rw [← hermTraceInner_outerVec (sdrCovariance W Z), ← hermTraceInner_outerVec (W k)]
    linarith [hcomm_eq k, hx_mem.2 (Sum.inl k)]
  have hrad_eq (j₀ : Fin nRad) :
      Matrix.hermTraceInner (caseIIRadarLinMat ch v) (sdrCovariance W Z) -
        x.snd.ofLp (Sum.inr j₀) = ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) :=
    congrArg (fun z : CaseIIDualSpace K nRad ↦ z.ofLp (Sum.inr j₀)) hx_eq
  have hrad : ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
      (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) ≤
      (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re := by
    by_cases hrpos : 0 < ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)
    · have hn1 : nRad = 1 := by simp [nRad, hrpos]
      have hle := hrad_eq ⟨0, by omega⟩; rw [hermTraceInner_caseIIRadarLinMat] at hle
      linarith [hx_mem.2 (Sum.inr ⟨0, by omega⟩)]
    · have hzero : ch.radarSinrMin * ch.noiseVar * (Nr : ℝ) = 0 :=
        le_antisymm (not_lt.mp hrpos) (by positivity)
      rcases mul_eq_zero.mp hzero with hrc | hNr0
      · rcases mul_eq_zero.mp hrc with hr0 | hσ0
        · rw [hr0, zero_mul, ← hermTraceInner_conj_mul]
          exact (Matrix.posSemidef_conjTranspose_mul_self _).hermTraceInner_nonneg
            (sdrCovariance_posSemidef hW_psd hZ_psd)
        · exact absurd hσ0 hσ.ne'
      · have hNr_nat : Nr = 0 := by exact_mod_cast hNr0
        subst hNr_nat
        have htr0 (M₀ : Matrix (Fin 0) (Fin 0) ℂ) : M₀.trace.re = 0 := by simp [Matrix.trace]
        rw [htr0, htr0, Nat.cast_zero, mul_zero, add_zero, mul_zero]
  have hy_mem := hyOpt.1
  rw [ProperCone.mem_dualFeasible_iff, caseIICostVec_sub_adjoint_eq, caseIICone,
    ProperCone.innerDual_prodLp, ProperCone.innerDual_piHermPsdCone,
    (ProperCone.isSelfDual_nonnegOrthant _).innerDual_eq, ProperCone.mem_prodLp_iff,
    ProperCone.mem_piHermPsdCone_iff, ProperCone.mem_nonnegOrthant_iff] at hy_mem
  have hC_psd : (caseIITraceLinDualCMat ch v lam μ).PosSemidef := hy_mem.1 (Sum.inr ())
  have hB_psd (k : Fin K) : (caseIITraceLinDualBMat ch v lam μ k).PosSemidef :=
    hy_mem.1 (Sum.inl k)
  have hlam_nn (k : Fin K) : 0 ≤ lam k := hy_mem.2 (Sum.inl k)
  have hy_nn (j : Fin nRad) : 0 ≤ y.ofLp (Sum.inr j) := hy_mem.2 (Sum.inr j)
  have hgap : caseIITraceLinDualObjective ch lam μ = caseIISDRObjective W Z := by
    have hinner := ProperCone.sub_inner_eq_inner_dualSlack
      (c := caseIICostVec K Nt nRad) hxOpt.1 (y := y)
    rw [hcompl, sub_eq_zero, inner_caseIICostVec_eq] at hinner
    rw [hinner, PiLp.inner_apply, Fintype.sum_sum_type, caseIITraceLinDualObjective_def]; congr 1
    dsimp only [μ]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [caseIIRhsVec, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  have hdual_opt : ∀ lam' μ', IsCaseIITraceLinSDRDualFeasible ch v lam' μ' →
      caseIITraceLinDualObjective ch lam' μ' ≤ caseIITraceLinDualObjective ch lam μ := by
    rintro lam' μ' ⟨hlam', hμ', hC', hB'⟩
    have hL := caseIITraceLinSDRLagrangian_eq_hermTraceInner ch v W Z lam' μ'
    rw [caseIITraceLinSDRLagrangian_def] at hL
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
        (hB' k).hermTraceInner_nonneg (hW_psd k),
      Finset.sum_nonpos (s := Finset.univ) fun k _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam' k) (sub_nonpos.mpr (hcomm k)),
      mul_nonpos_of_nonneg_of_nonpos hμ' (sub_nonpos.mpr hrad), hC'.hermTraceInner_nonneg hZ_psd]
  rw [caseIICostVec_sub_adjoint_eq, inner_caseIIDualSlackVec_eq] at hcompl
  change (∑ k : Fin K, Matrix.hermTraceInner (caseIITraceLinDualBMat ch v lam μ k) (W k)) +
      Matrix.hermTraceInner (caseIITraceLinDualCMat ch v lam μ) Z +
      (∑ k : Fin K, lam k * x.snd.ofLp (Sum.inl k)) +
      (∑ j : Fin nRad, y.ofLp (Sum.inr j) * x.snd.ofLp (Sum.inr j)) = 0 at hcompl
  have htC := hC_psd.hermTraceInner_nonneg hZ_psd
  have ha := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    (hB_psd k).hermTraceInner_nonneg (hW_psd k)
  have hb := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    mul_nonneg (hlam_nn k) (hx_mem.2 (Sum.inl k))
  have hc := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
    mul_nonneg (hy_nn j) (hx_mem.2 (Sum.inr j))
  refine ⟨W, Z, lam, μ, isCaseIITraceLinSDRKKT_iff.mpr
    ⟨isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mpr
      ⟨(isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hW₀Z₀).1, hW_psd, hZ_psd, hcomm, hrad⟩,
      fun W' Z' hW'Z' ↦ ?_, ⟨hlam_nn, Finset.sum_nonneg fun j _ ↦ hy_nn j, hC_psd, hB_psd⟩,
      hdual_opt, hgap, (hC_psd.hermTraceInner_eq_zero_iff_mul_eq_zero hZ_psd).mp (by linarith),
      fun k ↦ ((hB_psd k).hermTraceInner_eq_zero_iff_mul_eq_zero (hW_psd k)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          (hB_psd i).hermTraceInner_nonneg (hW_psd i)).mp (by linarith) k (Finset.mem_univ k)),
      fun k ↦ ?_, ?_⟩⟩
  · obtain ⟨x', hx', hcost'⟩ := caseIIPrimalMap_mk_mem ch (nRad := nRad) hW'Z'
    have hle := hxOpt.2 x' hx'; rwa [inner_caseIICostVec_eq, hcost'] at hle
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hlam_nn i)
        (hx_mem.2 (Sum.inl i))).mp (by linarith) k (Finset.mem_univ k)
    rw [← hermTraceInner_outerVec (sdrCovariance W Z), ← hermTraceInner_outerVec (W k),
      show Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (sdrCovariance W Z) +
        ch.noiseVar - (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
        (outerVec (effUserChannel ch v k)) (W k) = -(x.snd.ofLp (Sum.inl k)) by
        linarith [hcomm_eq k], mul_neg, h0, neg_zero]
  · by_cases hrpos : 0 < ch.radarSinrMin * ch.noiseVar * (Nr : ℝ)
    · have hn1 : nRad = 1 := by simp [nRad, hrpos]
      let j₀ : Fin nRad := ⟨0, by omega⟩
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy_nn j)
          (hx_mem.2 (Sum.inr j))).mp (by linarith) j₀ (Finset.mem_univ j₀)
      have hμ_eq : μ = y.ofLp (Sum.inr j₀) := by
        dsimp [μ]; rw [Finset.sum_eq_single j₀ (fun j _ hjj ↦ absurd (Fin.ext (by omega)) hjj)
          fun h ↦ absurd (Finset.mem_univ j₀) h]
      have hdif : (ch.targetMatrix * sdrCovariance W Z * ch.targetMatrixᴴ).trace.re -
          ch.radarSinrMin * ((irsInterferenceMatrix ch v * sdrCovariance W Z *
            (irsInterferenceMatrix ch v)ᴴ).trace.re + ch.noiseVar * (Nr : ℝ)) =
          x.snd.ofLp (Sum.inr j₀) := by
        have hle := hrad_eq j₀; rw [hermTraceInner_caseIIRadarLinMat] at hle; linarith
      rw [hμ_eq, hdif, h0]
    · rw [show μ = 0 from Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by simp [nRad, hrpos]),
        zero_mul]

end Main

/-! ### Hermitian Spectral Rank Theorem, Repaired Zero-Radar Existence, and Uniqueness -/

/-- Non-orthogonality between effective user channels and every eigenvector of a Hermitian matrix
`M` associated with a strictly positive eigenvalue. -/
def NonOrthogonalToPosEigenvectorsHerm {K L M₀ Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M₀ Nt Nr) (v : Fin M₀ → ℂ) (M : Matrix (Fin Nt) (Fin Nt) ℂ) :
    Prop :=
  ∀ (k : Fin K) (e : EuclideanSpace ℂ (Fin Nt)), e ≠ 0 →
    (∃ π : ℝ, 0 < π ∧ M *ᵥ e.ofLp = (π : ℂ) • e.ofLp) → inner ℂ (effUserChannel ch v k) e ≠ 0

lemma nonOrthogonalToPosEigenvectorsHerm_def {K L M₀ Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M₀ Nt Nr) (v : Fin M₀ → ℂ) (M : Matrix (Fin Nt) (Fin Nt) ℂ) :
    NonOrthogonalToPosEigenvectorsHerm ch v M = (∀ (k : Fin K) (e : EuclideanSpace ℂ (Fin Nt)),
      e ≠ 0 → (∃ π : ℝ, 0 < π ∧ M *ᵥ e.ofLp = (π : ℂ) • e.ofLp) →
      inner ℂ (effUserChannel ch v k) e ≠ 0) := by rfl

@[simp, grind =] lemma nonOrthogonalToPosEigenvectorsHerm_iff {K L M₀ Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M₀ Nt Nr} {v : Fin M₀ → ℂ} {M : Matrix (Fin Nt) (Fin Nt) ℂ} :
    NonOrthogonalToPosEigenvectorsHerm ch v M ↔ ∀ (k : Fin K) (e : EuclideanSpace ℂ (Fin Nt)),
      e ≠ 0 → (∃ π : ℝ, 0 < π ∧ M *ᵥ e.ofLp = (π : ℂ) • e.ofLp) →
      inner ℂ (effUserChannel ch v k) e ≠ 0 := by rfl

private lemma mulVec_col_eq_zero {n : ℕ} {M S : Matrix (Fin n) (Fin n) ℂ}
    (hMS : M * S = 0) (l : Fin n) :
    M *ᵥ (WithLp.toLp 2 fun r ↦ S r l : EuclideanSpace ℂ (Fin n)).ofLp = 0 := by
  ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hMS r) l

private lemma mulVec_one_sub_smul_coords {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {μ : ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) *ᵥ z.ofLp = 0) (j : Fin n) :
    ((1 - μ * hM.eigenvalues j : ℝ) : ℂ) * inner ℂ (hM.eigenvectorBasis j) z = 0 := by
  have hz_lin : z - (μ : ℂ) • M.toEuclideanLin z = 0 := by
    apply PiLp.ext; intro i; have hi := congrFun hz i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.zero_apply, Matrix.toLpLin_apply, smul_eq_mul] at hi ⊢
    rwa [← show ((μ • M) *ᵥ z.ofLp) i = (μ : ℂ) * (M *ᵥ z.ofLp) i by
      simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]]
  have h0 : inner ℂ (hM.eigenvectorBasis j) (z - (μ : ℂ) • M.toEuclideanLin z) = 0 := by
    rw [hz_lin, inner_zero_right]
  have hMz : inner ℂ (hM.eigenvectorBasis j) (M.toEuclideanLin z) =
      (hM.eigenvalues j : ℂ) * inner ℂ (hM.eigenvectorBasis j) z := by
    conv_lhs => rw [← hM.eigenvectorBasis.sum_repr' z]
    simp only [map_sum, map_smul, hM.toEuclideanLin_eigenvectorBasis, inner_sum,
      inner_smul_right, hM.eigenvectorBasis.inner_eq_ite]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]; simp [mul_comm]
  rw [inner_sub_right, inner_smul_right, hMz] at h0; push_cast; linear_combination h0

private lemma eq_zero_of_one_sub_smul_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {μ : ℝ} (hne : ∀ j : Fin n, 1 - μ * hM.eigenvalues j ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) *ᵥ z.ofLp = 0) :
    z = 0 := by
  rw [← hM.eigenvectorBasis.sum_repr' z]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(mul_eq_zero.mp (mulVec_one_sub_smul_coords hM hz j)).resolve_left
    (Complex.ofReal_ne_zero.mpr (hne j)), zero_smul]

private lemma eq_smul_eigenvectorBasis_herm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hsimple : HasSimplePosEigenvalues M hM) {μ : ℝ} (hμ : 0 ≤ μ)
    {j₀ : Fin n} (hj₀ : 1 - μ * hM.eigenvalues j₀ = 0) {z : EuclideanSpace ℂ (Fin n)}
    (hz : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) *ᵥ z.ofLp = 0) :
    0 < hM.eigenvalues j₀ ∧ z = inner ℂ (hM.eigenvectorBasis j₀) z • hM.eigenvectorBasis j₀ := by
  have hir : μ * hM.eigenvalues j₀ = 1 := by linarith
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hir
  have hpos : 0 < hM.eigenvalues j₀ :=
    pos_of_mul_pos_right (by linarith : 0 < μ * hM.eigenvalues j₀) hμ
  refine ⟨hpos, ?_⟩; conv_lhs => rw [← hM.eigenvectorBasis.sum_repr' z]
  refine Finset.sum_eq_single j₀ (fun j _ hjj ↦ ?_) fun h ↦ absurd (Finset.mem_univ j₀) h
  have hne : 1 - μ * hM.eigenvalues j ≠ 0 := fun hj ↦
    hjj ((hasSimplePosEigenvalues_iff.mp hsimple) j₀ j hpos
      (mul_left_cancel₀ hμ0 (hir.trans (by linarith : 1 = μ * _)))).symm
  rw [(mul_eq_zero.mp (mulVec_one_sub_smul_coords hM hz j)).resolve_left
    (Complex.ofReal_ne_zero.mpr hne), zero_smul]

private lemma inner_effUserChannel_eigenvectorBasis_ne_zero_herm {K L M₀ Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M₀ Nt Nr) {v : Fin M₀ → ℂ} {M : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hM : M.IsHermitian) (hnonorth : NonOrthogonalToPosEigenvectorsHerm ch v M) {j₀ : Fin Nt}
    (hpos : 0 < hM.eigenvalues j₀) (k : Fin K) :
    inner ℂ (effUserChannel ch v k) (hM.eigenvectorBasis j₀) ≠ 0 := by
  refine hnonorth k (hM.eigenvectorBasis j₀) (fun h0 ↦ by
      have hn := hM.eigenvectorBasis.norm_eq_one j₀; rw [h0, norm_zero] at hn; norm_num at hn)
    ⟨hM.eigenvalues j₀, hpos, ?_⟩
  ext r; simpa [Complex.real_smul] using congrFun (hM.mulVec_eigenvectorBasis j₀) r

private lemma posSemidef_eq_smul_outerVec_herm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hsimple : HasSimplePosEigenvalues M hM) {μ : ℝ} (hμ : 0 ≤ μ)
    {j₀ : Fin n} (hj₀ : 1 - μ * hM.eigenvalues j₀ = 0) {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (hMS : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) * S = 0) :
    ∃ p : ℝ, 0 ≤ p ∧ S = p • outerVec (hM.eigenvectorBasis j₀) := by
  let b := hM.eigenvectorBasis
  let c : Fin n → ℂ := fun l ↦ inner ℂ (b j₀) (WithLp.toLp 2 fun i ↦ S i l)
  have hS_eq : S = Matrix.vecMulVec (b j₀).ofLp c := by
    ext i l; simpa [b, c, Matrix.vecMulVec_apply, smul_eq_mul, mul_comm] using congrArg
      (fun u : EuclideanSpace ℂ (Fin n) ↦ u.ofLp i)
      (eq_smul_eigenvectorBasis_herm hM hsimple hμ hj₀ (mulVec_col_eq_zero hMS l)).2
  obtain ⟨w, hw⟩ := rank_posSemidef_le_one_outer hS (hS_eq ▸ Matrix.rank_vecMulVec_le _ _)
  by_cases hw0 : w = 0
  · exact ⟨0, le_rfl, by rw [hw, hw0, outerVec_zero, zero_smul]⟩
  · obtain ⟨l, hl⟩ : ∃ l : Fin n, w l ≠ 0 := by
      by_contra! hall; exact hw0 (PiLp.ext fun i ↦ hall i)
    let α : ℂ := c l * (star (w l))⁻¹
    have hw_eq (i : Fin n) : w i = α * b j₀ i := by
      have hSil := congrFun (congrFun (hw.symm.trans hS_eq) i) l
      rw [outerVec_apply, Matrix.vecMulVec_apply] at hSil
      calc w i = (w i * star (w l)) * (star (w l))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (star_ne_zero.mpr hl), mul_one]
        _ = (b j₀ i * c l) * (star (w l))⁻¹ := by rw [hSil]
        _ = α * b j₀ i := by dsimp [α]; ring
    refine ⟨Complex.normSq α, Complex.normSq_nonneg α, ?_⟩
    ext i j; rw [hw, outerVec_apply, Matrix.smul_apply, outerVec_apply, Complex.real_smul,
      hw_eq i, hw_eq j]
    calc (α * (b j₀).ofLp i) * star (α * (b j₀).ofLp j)
        = (α * star α) * ((b j₀).ofLp i * star ((b j₀).ofLp j)) := by rw [star_mul]; ring
      _ = (Complex.normSq α : ℂ) * ((b j₀).ofLp i * star ((b j₀).ofLp j)) := by
        rw [RCLike.star_def, Complex.mul_conj]

section Theorems
variable {K L M Nt Nr : ℕ}

private lemma caseII_case2_zero_of_C_mul_eq_zero (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {lam : Fin K → ℝ} {μ : ℝ}
    (hdual : IsCaseIITraceLinSDRDualFeasible ch v lam μ)
    (hsimple : HasSimplePosEigenvalues (caseIIRadarLinMat ch v)
      (caseIIRadarLinMat_isHermitian ch v))
    (hnonorth : NonOrthogonalToPosEigenvectorsHerm ch v (caseIIRadarLinMat ch v))
    (hm : ∃ m : Fin K, 0 < lam m) {S : Matrix (Fin Nt) (Fin Nt) ℂ} (hS : S.PosSemidef)
    (hCS : caseIITraceLinDualCMat ch v lam μ * S = 0) : S = 0 := by
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨_, hcomm_min, _, _⟩
  rcases hdual with ⟨hlam, hμ, _, hB_psd⟩; obtain ⟨m, hm_pos⟩ := hm
  have htrCS : Matrix.hermTraceInner (caseIITraceLinDualCMat ch v lam μ) S = 0 := by
    rw [Matrix.hermTraceInner_def, hCS, Matrix.trace_zero, Complex.zero_re]
  have hlam_tr (k : Fin K) :
      lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) S = 0 := by
    have heq : Matrix.hermTraceInner (caseIITraceLinDualBMat ch v lam μ k) S =
        -((1 / ch.commSinrMin k + 1) *
          (lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) S)) := by
      rw [caseIITraceLinDualBMat_eq_sub, Matrix.hermTraceInner_sub_left, htrCS,
        Matrix.hermTraceInner_smul_left]; ring
    have hrk : 0 < 1 / ch.commSinrMin k + 1 := by have := hcomm_min k; positivity
    nlinarith [(hB_psd k).hermTraceInner_nonneg hS, mul_nonneg (hlam k)
      ((outerVec_posSemidef (effUserChannel ch v k)).hermTraceInner_nonneg hS)]
  have houter (k : Fin K) (hk : 0 < lam k) : outerVec (effUserChannel ch v k) * S = 0 :=
    ((outerVec_posSemidef _).hermTraceInner_eq_zero_iff_mul_eq_zero hS).mp
      ((mul_eq_zero.mp (hlam_tr k)).resolve_left hk.ne')
  have hM_S : ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) - μ • caseIIRadarLinMat ch v) * S = 0 := by
    rw [show caseIITraceLinDualCMat ch v lam μ = ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
        μ • caseIIRadarLinMat ch v) + ∑ k : Fin K, lam k • outerVec (effUserChannel ch v k) by
        rw [caseIITraceLinDualCMat_def]; abel, Matrix.add_mul, Matrix.sum_mul,
      Finset.sum_eq_zero fun k _ ↦ by
        rcases eq_or_lt_of_le (hlam k) with h0 | hk
        · rw [← h0, zero_smul, Matrix.zero_mul]
        · rw [Matrix.smul_mul, houter k hk, smul_zero], add_zero] at hCS
    exact hCS
  let hMrad := caseIIRadarLinMat_isHermitian ch v; ext i l
  let z : EuclideanSpace ℂ (Fin Nt) := WithLp.toLp 2 fun r ↦ S r l
  have hz_M := mulVec_col_eq_zero hM_S l
  have hz0 : z = 0 := by
    by_cases he : ∀ j : Fin Nt, 1 - μ * hMrad.eigenvalues j ≠ 0
    · exact eq_zero_of_one_sub_smul_ne hMrad he hz_M
    · push Not at he; obtain ⟨j₀, hj₀⟩ := he
      obtain ⟨hpos, hz_eq⟩ := eq_smul_eigenvectorBasis_herm hMrad hsimple hμ hj₀ hz_M
      have hquad : (star z.ofLp ⬝ᵥ outerVec (effUserChannel ch v m) *ᵥ z.ofLp).re = 0 := by
        rw [mulVec_col_eq_zero (houter m hm_pos) l, dotProduct_zero, Complex.zero_re]
      rw [outerVec_quadForm_re, sq_eq_zero_iff, norm_eq_zero] at hquad
      have hinner0 : inner ℂ (effUserChannel ch v m) z = 0 := inner_eq_zero_symm.mp hquad
      change z = _ at hz_eq; rw [hz_eq, inner_smul_right] at hinner0
      rw [(mul_eq_zero.mp hinner0).resolve_right
        (inner_effUserChannel_eigenvectorBasis_ne_zero_herm ch hMrad hnonorth hpos m),
        zero_smul] at hz_eq
      exact hz_eq
  simpa [z] using congrArg (fun u : EuclideanSpace ℂ (Fin Nt) ↦ u.ofLp i) hz0

/-- Case 2 KKT rank theorem for the linearized trace-ratio Case II SDR: whenever at least one
communication multiplier `lam m` is strictly positive, `Z = 0`, `C` is positive definite,
`rank (B k) = Nt - 1`, and `rank (W k) = 1`. -/
theorem caseII_traceLin_case2_kkt_rank (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {lam : Fin K → ℝ} {μ : ℝ}
    (hkkt : IsCaseIITraceLinSDRKKT ch v W Z lam μ)
    (hsimple : HasSimplePosEigenvalues (caseIIRadarLinMat ch v)
      (caseIIRadarLinMat_isHermitian ch v))
    (hnonorth : NonOrthogonalToPosEigenvectorsHerm ch v (caseIIRadarLinMat ch v))
    (hm : ∃ m : Fin K, 0 < lam m) :
    Z = 0 ∧ (caseIITraceLinDualCMat ch v lam μ).PosDef ∧
      (∀ k : Fin K, (caseIITraceLinDualBMat ch v lam μ k).rank = Nt - 1) ∧
      (∀ k : Fin K, (W k).rank = 1) := by
  rcases isCaseIITraceLinSDRKKT_iff.mp hkkt with ⟨hfeas, _, hdual, _, _, hCZ, hBW, _, _⟩
  rcases isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hfeas with ⟨_, hW_psd, hZ_psd, hcomm, _⟩
  have hZ0 := caseII_case2_zero_of_C_mul_eq_zero ch hwp hdual hsimple hnonorth hm hZ_psd hCZ
  have hC_pd : (caseIITraceLinDualCMat ch v lam μ).PosDef := by
    rw [hdual.2.2.1.posDef_iff_mulVec_injective]
    refine (injective_iff_map_eq_zero
      (caseIITraceLinDualCMat ch v lam μ).mulVecLin).mpr fun x hx ↦ ?_
    let u : EuclideanSpace ℂ (Fin Nt) := WithLp.toLp 2 x
    have hu0 := caseII_case2_zero_of_C_mul_eq_zero ch hwp hdual hsimple hnonorth hm
      (outerVec_posSemidef u) <| by
      ext i j; rw [show (caseIITraceLinDualCMat ch v lam μ * outerVec u) i j =
          (caseIITraceLinDualCMat ch v lam μ *ᵥ x) i * star (x j) by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [outerVec_apply]; ring,
        show caseIITraceLinDualCMat ch v lam μ *ᵥ x = 0 from hx, Pi.zero_apply, zero_mul,
        Matrix.zero_apply]
    have htr : ‖u‖ ^ 2 = 0 := by
      rw [← outerVec_trace_re u, hu0, Matrix.trace_zero, Complex.zero_re]
    exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp htr))
  have hB_ge (k : Fin K) : Nt - 1 ≤ (caseIITraceLinDualBMat ch v lam μ k).rank := by
    have hle_sum : caseIITraceLinDualCMat ch v lam μ = caseIITraceLinDualBMat ch v lam μ k +
        ((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k) := by
      rw [caseIITraceLinDualBMat_eq_sub, sub_add_cancel]
    have hC_rank : (caseIITraceLinDualCMat ch v lam μ).rank = Nt := by
      simpa using Matrix.rank_of_isUnit _ hC_pd.isUnit
    have := hle_sum ▸ Matrix.rank_add_le (caseIITraceLinDualBMat ch v lam μ k)
      (((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k))
    have := rank_smul_outerVec_le_one ((1 / ch.commSinrMin k + 1) * lam k) (effUserChannel ch v k)
    omega
  have hW_ge (k : Fin K) : 1 ≤ (W k).rank := by
    by_contra h0; have hr0 : (W k).rank = 0 := by omega
    rw [(hW_psd k).isHermitian.rank_eq_card_non_zero_eigs] at hr0
    have hWk0 : W k = 0 := (hW_psd k).isHermitian.eigenvalues_eq_zero_iff.mp <| by
      ext i; by_contra hi
      have : 0 < Fintype.card {j // (hW_psd k).isHermitian.eigenvalues j ≠ 0} :=
        Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
      omega
    have hk := hcomm k
    have hnonneg : 0 ≤ (star (effUserChannel ch v k).ofLp ⬝ᵥ sdrCovariance W Z *ᵥ
        (effUserChannel ch v k).ofLp).re :=
      (sdrCovariance_posSemidef hW_psd hZ_psd).re_dotProduct_nonneg _
    rw [hWk0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, mul_zero] at hk
    linarith [(IrsRadcomChannels.isWellPosed_iff.mp hwp).1]
  have hBW_le (k : Fin K) : (caseIITraceLinDualBMat ch v lam μ k).rank + (W k).rank ≤ Nt := by
    simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero (hBW k)
  exact ⟨hZ0, hC_pd, fun k ↦ by have := hB_ge k; have := hW_ge k; have := hBW_le k; omega,
    fun k ↦ by have := hB_ge k; have := hW_ge k; have := hBW_le k; omega⟩

private lemma caseII_case1_collinear [NeZero K] (ch : IrsRadcomChannels K L M Nt Nr)
    (hwp : ch.IsWellPosed) {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z : Matrix (Fin Nt) (Fin Nt) ℂ} {lam : Fin K → ℝ} {μ : ℝ}
    (hkkt : IsCaseIITraceLinSDRKKT ch v W Z lam μ)
    (hsimple : HasSimplePosEigenvalues (caseIIRadarLinMat ch v)
      (caseIIRadarLinMat_isHermitian ch v))
    (hlam0 : ∀ k : Fin K, lam k = 0) :
    ∃ (j₀ : Fin Nt) (p : Fin K → ℝ) (q : ℝ),
      0 < (caseIIRadarLinMat_isHermitian ch v).eigenvalues j₀ ∧
      (∀ k : Fin K, 0 ≤ p k) ∧ 0 ≤ q ∧ (∀ k : Fin K, W k = p k • outerVec
        ((caseIIRadarLinMat_isHermitian ch v).eigenvectorBasis j₀)) ∧
      Z = q • outerVec ((caseIIRadarLinMat_isHermitian ch v).eigenvectorBasis j₀) := by
  rcases isCaseIITraceLinSDRKKT_iff.mp hkkt with ⟨hW_feas, _, hdual, _, _, hCZ, hBW, _, _⟩
  rcases isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hW_feas with ⟨_, hW_psd, hZ_psd, hcomm, _⟩
  have hμ : 0 ≤ μ := hdual.2.1
  rw [show caseIITraceLinDualCMat ch v lam μ = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
    μ • caseIIRadarLinMat ch v by rw [caseIITraceLinDualCMat_def]; simp [hlam0]] at hCZ
  simp_rw [show ∀ k : Fin K, caseIITraceLinDualBMat ch v lam μ k =
    (1 : Matrix (Fin Nt) (Fin Nt) ℂ) - μ • caseIIRadarLinMat ch v from fun k ↦ by
      rw [caseIITraceLinDualBMat_def]; simp [hlam0]] at hBW
  let hMrad := caseIIRadarLinMat_isHermitian ch v
  have he : ∃ j₀ : Fin Nt, 1 - μ * hMrad.eigenvalues j₀ = 0 := by
    by_contra hne; push Not at hne
    have hcol0 {S : Matrix (Fin Nt) (Fin Nt) ℂ} (hS : ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
        μ • caseIIRadarLinMat ch v) * S = 0) : S = 0 := by
      ext i l; simpa using congrArg (fun u : EuclideanSpace ℂ (Fin Nt) ↦ u.ofLp i)
        (eq_zero_of_one_sub_smul_ne hMrad hne (mulVec_col_eq_zero hS l))
    have hk0 := hcomm 0
    rw [sdrCovariance_def, hcol0 (hBW 0), hcol0 hCZ, Finset.sum_eq_zero (fun i _ ↦ hcol0 (hBW i)),
      zero_add, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, zero_add, mul_zero] at hk0
    linarith [(IrsRadcomChannels.isWellPosed_iff.mp hwp).1]
  obtain ⟨j₀, hj₀⟩ := he; have hir : μ * hMrad.eigenvalues j₀ = 1 := by linarith
  have hj_pos : 0 < hMrad.eigenvalues j₀ :=
    pos_of_mul_pos_right (by linarith : 0 < μ * hMrad.eigenvalues j₀) hμ
  obtain ⟨q, hq0, hZq⟩ := posSemidef_eq_smul_outerVec_herm hMrad hsimple hμ hj₀ hZ_psd hCZ
  choose p hp0 hWp using fun k : Fin K ↦
    posSemidef_eq_smul_outerVec_herm hMrad hsimple hμ hj₀ (hW_psd k) (hBW k)
  exact ⟨j₀, p, q, hj_pos, hp0, hq0, hWp, hZq⟩

/-- Repaired fixed-`v` zero-radar existence for the trace-ratio linearized Case II problem without
cross-correlation: whenever `M_rad` has simple positive eigenvalues, user channels are
non-orthogonal to its positive eigenvectors, and feasibility is nonempty, there exists an optimal
solution `(wc, 0)` with zero dedicated radar beamformers minimizing total transmit power. -/
theorem caseII_theorem3_trace_relaxed_existence [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    (hsimple : HasSimplePosEigenvalues (caseIIRadarLinMat ch v)
      (caseIIRadarLinMat_isHermitian ch v))
    (hnonorth : NonOrthogonalToPosEigenvectorsHerm ch v (caseIIRadarLinMat ch v))
    (hfeas : ∃ wc₀ wr₀, IsCaseIITraceLinNoCrossCorrFeasible ch v wc₀ wr₀) :
    ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt),
      IsCaseIITraceLinNoCrossCorrNoRadar ch v wc ∧
      ∀ wc' wr', IsCaseIITraceLinNoCrossCorrFeasible ch v wc' wr' →
        totalTxPower wc 0 ≤ totalTxPower wc' wr' := by
  obtain ⟨wc₀, wr₀, hwc₀⟩ := hfeas
  obtain ⟨hSDR₀, _⟩ := caseIITraceLinSDR_of_feasible ch hwp hwc₀
  obtain ⟨W, Z, lam, μ, hkkt⟩ := exists_caseIITraceLinSDR_kkt ch hwp ⟨_, _, hSDR₀⟩
  rcases isCaseIITraceLinSDRKKT_iff.mp hkkt with ⟨hW_feas, hW_opt, hdual, _, _, _, _, _, _⟩
  have hSDR_recover (W' : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
      (hW' : IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W' 0) (hrank : ∀ k, (W' k).rank ≤ 1)
      (heq : caseIISDRObjective W' 0 = caseIISDRObjective W Z) :
      ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt),
        IsCaseIITraceLinNoCrossCorrNoRadar ch v wc ∧
        ∀ wc' wr', IsCaseIITraceLinNoCrossCorrFeasible ch v wc' wr' →
          totalTxPower wc 0 ≤ totalTxPower wc' wr' := by
    obtain ⟨wc, hwc_nr, hpow⟩ := caseIITraceLinSDR_rankOne_recovery ch hwp hW' hrank
    refine ⟨wc, hwc_nr, fun wc' wr' hfeas' ↦ ?_⟩
    obtain ⟨hSDR', hobj'⟩ := caseIITraceLinSDR_of_feasible ch hwp hfeas'
    rw [hpow, heq, ← hobj']; exact hW_opt _ _ hSDR'
  by_cases hCase2 : ∃ m : Fin K, 0 < lam m
  · obtain ⟨hZ0, _, _, hW_rank⟩ :=
      caseII_traceLin_case2_kkt_rank ch hwp hkkt hsimple hnonorth hCase2
    subst hZ0; exact hSDR_recover W hW_feas (fun k ↦ (hW_rank k).le) rfl
  · push Not at hCase2
    have hlam0 : ∀ k : Fin K, lam k = 0 := fun k ↦ le_antisymm (hCase2 k) (hdual.1 k)
    obtain ⟨j₀, p, q, _, _, _, hWp, hZq⟩ := caseII_case1_collinear ch hwp hkkt hsimple hlam0
    rcases isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hW_feas with
      ⟨hv, hW_psd, hZ_psd, hcomm, hrad⟩
    let W' : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ := fun k ↦ if k = 0 then W 0 + Z else W k
    have hsum' : sdrCovariance W' 0 = sdrCovariance W Z := by
      rw [sdrCovariance_def, sdrCovariance_def, add_zero,
        ← Finset.add_sum_erase Finset.univ W' (Finset.mem_univ 0),
        ← Finset.add_sum_erase Finset.univ W (Finset.mem_univ 0),
        Finset.sum_congr rfl (g := W) fun i hi ↦ by simp [W', Finset.ne_of_mem_erase hi],
        show W' 0 = W 0 + Z by simp [W']]; abel
    have hW'_feas : IsCaseIITraceLinNoCrossCorrSDRFeasible ch v W' 0 := by
      refine isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mpr
        ⟨hv, fun k ↦ ?_, Matrix.PosSemidef.zero, fun k ↦ ?_, hsum'.symm ▸ hrad⟩
      · dsimp [W']; split_ifs; exacts [(hW_psd 0).add hZ_psd, hW_psd k]
      · rw [hsum']; by_cases hk0 : k = 0
        · subst hk0; simp only [W', ↓reduceIte]; have h0 := hcomm 0
          have hZ0 : 0 ≤ (star (effUserChannel ch v 0).ofLp ⬝ᵥ Z *ᵥ
              (effUserChannel ch v 0).ofLp).re := hZ_psd.re_dotProduct_nonneg _
          have hr0 : 0 ≤ 1 / ch.commSinrMin 0 + 1 := by
            have := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 0; positivity
          simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, mul_add] at h0 ⊢
          linarith [mul_nonneg hr0 hZ0]
        · simpa [W', hk0] using hcomm k
    have hW'_rank (k : Fin K) : (W' k).rank ≤ 1 := by
      dsimp [W']; split_ifs
      · rw [hWp 0, hZq, ← add_smul]; exact rank_smul_outerVec_le_one _ _
      · rw [hWp k]; exact rank_smul_outerVec_le_one _ _
    have hobj' : caseIISDRObjective W' 0 = caseIISDRObjective W Z := by
      simp only [caseIISDRObjective_def, Matrix.trace_zero, Complex.zero_re, add_zero]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (W' k).trace.re) (Finset.mem_univ 0),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ (W k).trace.re) (Finset.mem_univ 0),
        Finset.sum_congr rfl (g := fun k ↦ (W k).trace.re)
          fun i hi ↦ by simp [W', Finset.ne_of_mem_erase hi],
        show W' 0 = W 0 + Z by simp [W'], Matrix.trace_add, Complex.add_re]; ring
    exact hSDR_recover W' hW'_feas hW'_rank hobj'

/-- Sharp uniqueness of zero radar beamformers for the trace-ratio linearized Case II problem
without cross-correlation: under `1 ≤ ∑ k, r_{k,th} / (1 + r_{k,th})`, dual Case 1 cannot occur
and every fixed-`v` optimal solution `(wc, wr)` satisfies `wr = 0`. -/
theorem caseII_theorem3_trace_relaxed_unique [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (hsimple : HasSimplePosEigenvalues (caseIIRadarLinMat ch v)
      (caseIIRadarLinMat_isHermitian ch v))
    (hnonorth : NonOrthogonalToPosEigenvectorsHerm ch v (caseIIRadarLinMat ch v))
    (hsum : 1 ≤ ∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k))
    (hopt : IsCaseIITraceLinNoCrossCorrFeasible ch v wc wr ∧
      ∀ wc' wr', IsCaseIITraceLinNoCrossCorrFeasible ch v wc' wr' →
        totalTxPower wc wr ≤ totalTxPower wc' wr') :
    ∀ i : Fin Nt, wr i = 0 := by
  let W_lift : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ := fun k ↦ outerVec (wc k)
  let Z_lift : Matrix (Fin Nt) (Fin Nt) ℂ := ∑ i : Fin Nt, outerVec (wr i)
  obtain ⟨hSDR_lift, hobj_lift⟩ := caseIITraceLinSDR_of_feasible ch hwp hopt.1
  obtain ⟨W, Z, lam, μ, hkkt⟩ := exists_caseIITraceLinSDR_kkt ch hwp ⟨W_lift, Z_lift, hSDR_lift⟩
  rcases isCaseIITraceLinSDRKKT_iff.mp hkkt with ⟨hW_feas, hW_opt, hdual, _, hgap, _, _, _, _⟩
  have hCase2 : ∃ m : Fin K, 0 < lam m := by
    by_contra hnot; push Not at hnot
    obtain ⟨j₀, p, q, hj_pos, hp0, hq0, hWp, hZq⟩ :=
      caseII_case1_collinear ch hwp hkkt hsimple fun k ↦ le_antisymm (hnot k) (hdual.1 k)
    obtain ⟨_, _, _, hcomm, _⟩ := isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hW_feas
    let b₀ := (caseIIRadarLinMat_isHermitian ch v).eigenvectorBasis j₀
    let P : ℝ := (∑ i : Fin K, p i) + q
    have hP0 : 0 ≤ P := add_nonneg (Finset.sum_nonneg fun i _ ↦ hp0 i) hq0
    have hlt_k (k : Fin K) : ch.commSinrMin k / (1 + ch.commSinrMin k) * P < p k := by
      have hg_pos : 0 < ‖inner ℂ (effUserChannel ch v k) b₀‖ ^ 2 := sq_pos_of_pos
        (norm_pos_iff.mpr (inner_effUserChannel_eigenvectorBasis_ne_zero_herm ch
          (caseIIRadarLinMat_isHermitian ch v) hnonorth hj_pos k))
      have hq (c : ℝ) : (star (effUserChannel ch v k).ofLp ⬝ᵥ (c • outerVec b₀) *ᵥ
          (effUserChannel ch v k).ofLp).re = c * ‖inner ℂ (effUserChannel ch v k) b₀‖ ^ 2 := by
        rw [← hermTraceInner_outerVec, Matrix.hermTraceInner_smul_right, hermTraceInner_outerVec,
          outerVec_quadForm_re]
      have hk := hcomm k
      rw [show sdrCovariance W Z = P • outerVec b₀ by
        rw [sdrCovariance_def]; simp_rw [hWp]; rw [hZq, ← Finset.sum_smul, ← add_smul],
        hWp k, hq P, hq (p k)] at hk
      have hpg : P < (1 / ch.commSinrMin k + 1) * p k := lt_of_mul_lt_mul_right
        (by linarith [(IrsRadcomChannels.isWellPosed_iff.mp hwp).1]) hg_pos.le
      have hrk := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k
      have hmul :=
        mul_lt_mul_of_pos_left hpg (div_pos hrk (by linarith : 0 < 1 + ch.commSinrMin k))
      rwa [← mul_assoc, show ch.commSinrMin k / (1 + ch.commSinrMin k) *
        (1 / ch.commSinrMin k + 1) = 1 by field_simp, one_mul] at hmul
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin K)).Nonempty) fun k _ ↦ hlt_k k
    rw [← Finset.sum_mul] at hsum_lt
    linarith [show P ≤ (∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k)) * P by
      simpa using mul_le_mul_of_nonneg_right hsum hP0,
      le_add_of_nonneg_right (a := ∑ i : Fin K, p i) hq0]
  obtain ⟨hZ0, hC_pd, _, hW_rank⟩ :=
    caseII_traceLin_case2_kkt_rank ch hwp hkkt hsimple hnonorth hCase2
  obtain ⟨wc_star, hwc_star, hpow_star⟩ :=
    caseIITraceLinSDR_rankOne_recovery ch hwp (hZ0 ▸ hW_feas) fun k ↦ (hW_rank k).le
  have hobj_eq : caseIISDRObjective W_lift Z_lift = caseIISDRObjective W Z := le_antisymm
    (by rw [hobj_lift, hZ0, ← hpow_star]
        exact hopt.2 wc_star 0 (isCaseIITraceLinNoCrossCorrNoRadar_iff.mp hwc_star))
    (hW_opt W_lift Z_lift hSDR_lift)
  have hZ_lift_psd := Matrix.posSemidef_sum Finset.univ fun i _ ↦ outerVec_posSemidef (wr i)
  have hCZ_lift : caseIITraceLinDualCMat ch v lam μ * Z_lift = 0 := by
    refine (hdual.2.2.1.hermTraceInner_eq_zero_iff_mul_eq_zero hZ_lift_psd).mp ?_
    have hLag := caseIITraceLinSDRLagrangian_eq_hermTraceInner ch v W_lift Z_lift lam μ
    rw [caseIITraceLinSDRLagrangian_def, hobj_eq, ← hgap] at hLag
    obtain ⟨_, _, _, hcomm_l, hrad_l⟩ := isCaseIITraceLinNoCrossCorrSDRFeasible_iff.mp hSDR_lift
    linarith [Finset.sum_nonpos (s := Finset.univ) fun k _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hdual.1 k) (sub_nonpos.mpr (hcomm_l k)),
      mul_nonpos_of_nonneg_of_nonpos hdual.2.1 (sub_nonpos.mpr hrad_l),
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
        (hdual.2.2.2 k).hermTraceInner_nonneg (outerVec_posSemidef (wc k)),
      hdual.2.2.1.hermTraceInner_nonneg hZ_lift_psd]
  have hZ_lift0 : Z_lift = 0 := by
    obtain ⟨u, hu⟩ := hC_pd.isUnit
    rw [← one_mul Z_lift, ← u.inv_mul, Matrix.mul_assoc, hu, hCZ_lift, Matrix.mul_zero]
  have hsum_norm : ∑ i : Fin Nt, ‖wr i‖ ^ 2 = 0 := by
    simpa [Z_lift, Matrix.trace_sum, Complex.re_sum, outerVec_trace_re] using
      show Z_lift.trace.re = 0 by rw [hZ_lift0, Matrix.trace_zero, Complex.zero_re]
  exact fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖wr j‖).mp
      hsum_norm i (Finset.mem_univ i)))

end Theorems

end Papers.arxiv_2203_14532

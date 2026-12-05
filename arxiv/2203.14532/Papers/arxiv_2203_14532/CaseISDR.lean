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

public import Papers.arxiv_2203_14532.SystemModel
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Case I Semidefinite Relaxation, Conic Duality, and Optimal Zero Radar Beams

Formalizes the semidefinite relaxation `(P1_without_SDR)`, Lagrangian and dual feasibility, conic
Slater strong duality and KKT conditions, rank-one zero-radar existence, sharp uniqueness, and
counterexamples to universal uniqueness and Case 1 vacuity for Hua et al. (`arXiv:2203.14532v1`).

## Main declarations and source correspondence

- `ISACV4.tex:794-810` (`\eqref{P1_without_SDR}`): `IsCaseISDRFeasible`, `sdrObjective`,
  `caseISDR_of_isCaseIFeasible`, `caseI_sdr_rankOne_recovery`.
- `ISACV4.tex:811-848` (`\eqref{P1_without_SDR_lag}`–`\eqref{P1_without_dualproblem}`):
  `caseIDualBMat`, `caseIDualCMat`, `caseISDRLagrangian`, `caseISDRDualObjective`,
  `IsCaseISDRDualFeasible`, `caseISDRLagrangian_eq_hermTraceInner`, `caseI_lemma1_bddBelow_iff`.
- `ISACV4.tex:849-853` (`\eqref{appendix0_1}`): `IsCaseISDRKKT`, `exists_caseISDR_kkt`.
- `ISACV4.tex:248-251,858-885` (`\eqref{appendix0_2}`): `HasSimplePosEigenvalues`,
  `NonOrthogonalToPosEigenvectors`, `caseI_case2_kkt_rank`, `caseI_theorem1_existence`,
  `caseI_theorem1_joint_existence`, `caseI_theorem1_unique`, `caseI_theorem1_joint_unique`.
- `ISACV4.tex:248-250,862-864` (errata & counterexamples):
  `caseI_appendixA_case1_counterexample`, `caseI_theorem1_counterexample`.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Helper identities for trace inner products and rank-one PSD matrices -/

private lemma hermTraceInner_one_eq_trace_re {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.hermTraceInner (1 : Matrix (Fin n) (Fin n) ℂ) X = X.trace.re := by
  rw [Matrix.hermTraceInner_def, Matrix.one_mul]

private lemma hermTraceInner_conjTranspose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.hermTraceInner (Aᴴ * A) X = (A * X * Aᴴ).trace.re := by
  rw [Matrix.hermTraceInner_def]; congr 1; rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ (A * X)]

private lemma rank_posSemidef_le_one_exists_outerVec {n : ℕ}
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

/-! ### Semidefinite relaxation `(P1_without_SDR)` and rank-one recovery -/

/-- Feasibility predicate for the Case I semidefinite relaxation `(P1_without_SDR)` at fixed
IRS reflection vector `v`. -/
def IsCaseISDRFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : Prop :=
  isUnitModulus v ∧ (∀ k : Fin K, (W k).PosSemidef) ∧ Z.PosSemidef ∧
    (∀ k : Fin K, (star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤ (1 / ch.commSinrMin k + 1) *
      (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) ∧
    ch.radarSinrMin * ch.noiseVar ≤
      (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re

lemma isCaseISDRFeasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    IsCaseISDRFeasible ch v W Z = (isUnitModulus v ∧ (∀ k : Fin K, (W k).PosSemidef) ∧
      Z.PosSemidef ∧ (∀ k : Fin K, (star (effUserChannel ch v k).ofLp ⬝ᵥ
          ((∑ i : Fin K, W i) + Z) *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ
          (effUserChannel ch v k).ofLp).re) ∧ ch.radarSinrMin * ch.noiseVar ≤
        (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re) := by rfl

@[simp, grind =] lemma isCaseISDRFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ} :
    IsCaseISDRFeasible ch v W Z ↔ isUnitModulus v ∧ (∀ k : Fin K, (W k).PosSemidef) ∧
      Z.PosSemidef ∧ (∀ k : Fin K, (star (effUserChannel ch v k).ofLp ⬝ᵥ
          ((∑ i : Fin K, W i) + Z) *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ
          (effUserChannel ch v k).ofLp).re) ∧ ch.radarSinrMin * ch.noiseVar ≤
        (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re := by rfl

/-- Total transmit power objective $\sum_{k=1}^K \mathrm{Re}\,\mathrm{tr}(\mathbf{W}_{c,k}) +
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_r)$ of the Case I SDR. -/
noncomputable def sdrObjective {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ := (∑ k : Fin K, (W k).trace.re) + Z.trace.re

lemma sdrObjective_def {K Nt : ℕ} (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    sdrObjective W Z = (∑ k : Fin K, (W k).trace.re) + Z.trace.re := by rfl

/-- Lifting a Case I feasible beamformer tuple `(v, wc, wr)` to the SDR variables
`W k = wc k * (wc k)^H` and `Z = ∑ i, wr i * (wr i)^H` preserves feasibility and objective. -/
theorem caseISDR_of_isCaseIFeasible {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    {v : Fin M → ℂ} {wc : Fin K → EuclideanSpace ℂ (Fin Nt)}
    {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)} (hfeas : IsCaseIFeasible ch v wc wr) :
    IsCaseISDRFeasible ch v (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) ∧
      sdrObjective (fun k ↦ outerVec (wc k)) (∑ i : Fin Nt, outerVec (wr i)) =
        totalTxPower wc wr := by
  rcases isCaseIFeasible_iff.mp hfeas with ⟨hv, hcomm, hrad⟩
  refine ⟨isCaseISDRFeasible_iff.mpr ⟨hv, fun k ↦ outerVec_posSemidef (wc k),
    Matrix.posSemidef_sum Finset.univ fun i _ ↦ outerVec_posSemidef (wr i), fun k ↦ ?_, ?_⟩, ?_⟩
  · have h1 := (commSinr_ge_iff_outerVec ch hwp v wc wr k).mp (hcomm k)
    rwa [← txCovariance_def wc wr]
  · rwa [← txCovariance_def wc wr]
  · simp [sdrObjective_def, totalTxPower_def]

/-- Any Case I SDR feasible solution `(W, 0)` with `∀ k, (W k).rank ≤ 1` recovers a feasible
zero-radar beamformer tuple `(wc, 0)` with identical transmit power. -/
theorem caseI_sdr_rankOne_recovery {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    {v : Fin M → ℂ} {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    (hfeas : IsCaseISDRFeasible ch v W 0) (hrank : ∀ k : Fin K, (W k).rank ≤ 1) :
    ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt),
      IsCaseIFeasibleNoRadar ch v wc ∧ totalTxPower wc 0 = sdrObjective W 0 := by
  rcases isCaseISDRFeasible_iff.mp hfeas with ⟨hv, hWpsd, _, hcomm, hrad⟩
  choose wc hwc using fun k : Fin K ↦ rank_posSemidef_le_one_exists_outerVec (hWpsd k) (hrank k)
  have hcov : txCovariance wc 0 = (∑ i : Fin K, W i) + 0 := by
    rw [txCovariance_def, add_zero]; simp only [Pi.zero_apply, outerVec_zero,
      Finset.sum_const_zero, add_zero]; exact Finset.sum_congr rfl fun k _ ↦ (hwc k).symm
  refine ⟨wc, isCaseIFeasibleNoRadar_iff.mpr (isCaseIFeasible_iff.mpr ⟨hv, fun k ↦ ?_, ?_⟩), ?_⟩
  · rw [commSinr_ge_iff_outerVec ch hwp v wc 0 k, hcov, ← hwc k]; exact hcomm k
  · rwa [hcov]
  · simp only [totalTxPower_def, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero, sdrObjective_def, Matrix.trace_zero, Complex.zero_re]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hwc k, outerVec_trace_re]

/-! ### Lagrangian, dual matrices, and dual boundedness characterization -/

/-- Dual matrix $\mathbf{B}_k = \mathbf{I}_{N_t} + \sum_{i \neq k} \lambda_i \mathbf{h}_i
\mathbf{h}_i^H - (\lambda_k / r_{k,\mathrm{th}}) \mathbf{h}_k \mathbf{h}_k^H -
\mu \mathbf{A}^H \mathbf{A}$ associated with communication matrix variable `W k`. -/
noncomputable def caseIDualBMat {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (1 : Matrix (Fin Nt) (Fin Nt) ℂ) + (∑ i ∈ Finset.univ.erase k,
    lam i • outerVec (effUserChannel ch v i)) - (lam k / ch.commSinrMin k) •
    outerVec (effUserChannel ch v k) - μ • (ch.targetMatrixᴴ * ch.targetMatrix)

lemma caseIDualBMat_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) :
    caseIDualBMat ch v lam μ k = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) + (∑ i ∈ Finset.univ.erase k,
      lam i • outerVec (effUserChannel ch v i)) - (lam k / ch.commSinrMin k) •
      outerVec (effUserChannel ch v k) - μ • (ch.targetMatrixᴴ * ch.targetMatrix) := by rfl

/-- Dual matrix $\mathbf{C} = \mathbf{I}_{N_t} + \sum_{k=1}^K \lambda_k \mathbf{h}_k
\mathbf{h}_k^H - \mu \mathbf{A}^H \mathbf{A}$ associated with auxiliary radar covariance `Z`. -/
noncomputable def caseIDualCMat {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (1 : Matrix (Fin Nt) (Fin Nt) ℂ) + (∑ k : Fin K, lam k • outerVec (effUserChannel ch v k)) -
    μ • (ch.targetMatrixᴴ * ch.targetMatrix)

lemma caseIDualCMat_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) :
    caseIDualCMat ch v lam μ = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) +
      (∑ k : Fin K, lam k • outerVec (effUserChannel ch v k)) -
      μ • (ch.targetMatrixᴴ * ch.targetMatrix) := by rfl

/-- Relation `B_k = C - (1/r_{k,th} + 1) * lam_k * h_k h_k^H`. -/
lemma caseIDualBMat_eq_sub {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) :
    caseIDualBMat ch v lam μ k = caseIDualCMat ch v lam μ -
      ((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k) := by
  rw [caseIDualBMat_def, caseIDualCMat_def,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ lam i • outerVec (effUserChannel ch v i))
      (Finset.mem_univ k),
    show ((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k) =
      (lam k / ch.commSinrMin k) • outerVec (effUserChannel ch v k) +
        lam k • outerVec (effUserChannel ch v k) by rw [← add_smul]; congr 1; ring]
  abel

/-- `caseIDualCMat` is always Hermitian. -/
lemma caseIDualCMat_isHermitian {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) : (caseIDualCMat ch v lam μ).IsHermitian := by
  rw [caseIDualCMat_def]
  exact (Matrix.isHermitian_one.add (isSelfAdjoint_sum Finset.univ fun k _ ↦
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) (outerVec_isHermitian _))).sub
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (Matrix.isHermitian_conjTranspose_mul_self _))

/-- `caseIDualBMat` is always Hermitian. -/
lemma caseIDualBMat_isHermitian {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) (k : Fin K) :
    (caseIDualBMat ch v lam μ k).IsHermitian := by
  rw [caseIDualBMat_eq_sub]
  exact (caseIDualCMat_isHermitian ch v lam μ).sub
    (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (outerVec_isHermitian _))

/-- Direct Lagrangian of `(P1_without_SDR)` with dual multipliers `lam : Fin K → ℝ` and
`μ : ℝ`. -/
noncomputable def caseISDRLagrangian {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) : ℝ :=
  sdrObjective W Z + ∑ k : Fin K, lam k * ((star (effUserChannel ch v k).ofLp ⬝ᵥ
      ((∑ i : Fin K, W i) + Z) *ᵥ (effUserChannel ch v k).ofLp).re + ch.noiseVar -
      (1 / ch.commSinrMin k + 1) * (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ
        (effUserChannel ch v k).ofLp).re) + μ * (ch.radarSinrMin * ch.noiseVar -
      (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re)

lemma caseISDRLagrangian_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    caseISDRLagrangian ch v W Z lam μ = sdrObjective W Z + ∑ k : Fin K, lam k *
      ((star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) +
      μ * (ch.radarSinrMin * ch.noiseVar -
        (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re) := by rfl

/-- Dual objective $\sum_{k=1}^K \lambda_k \sigma^2 + \mu r_{r,\mathrm{th}} \sigma^2$ of the
Case I SDR dual problem. -/
def caseISDRDualObjective {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (lam : Fin K → ℝ) (μ : ℝ) : ℝ :=
  (∑ k : Fin K, lam k * ch.noiseVar) + μ * (ch.radarSinrMin * ch.noiseVar)

lemma caseISDRDualObjective_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (lam : Fin K → ℝ) (μ : ℝ) : caseISDRDualObjective ch lam μ =
      (∑ k : Fin K, lam k * ch.noiseVar) + μ * (ch.radarSinrMin * ch.noiseVar) := by rfl

/-- Dual feasibility predicate for `(P1_without_dualproblem)`: nonnegative multipliers and PSD
dual slack matrices `caseIDualCMat` and `caseIDualBMat`. -/
def IsCaseISDRDualFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ μ ∧
    (caseIDualCMat ch v lam μ).PosSemidef ∧ ∀ k : Fin K, (caseIDualBMat ch v lam μ k).PosSemidef

lemma isCaseISDRDualFeasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) :
    IsCaseISDRDualFeasible ch v lam μ = ((∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ μ ∧
      (caseIDualCMat ch v lam μ).PosSemidef ∧
      ∀ k : Fin K, (caseIDualBMat ch v lam μ k).PosSemidef) := by rfl

@[simp, grind =] lemma isCaseISDRDualFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ} {lam : Fin K → ℝ} {μ : ℝ} :
    IsCaseISDRDualFeasible ch v lam μ ↔ (∀ k : Fin K, 0 ≤ lam k) ∧ 0 ≤ μ ∧
      (caseIDualCMat ch v lam μ).PosSemidef ∧
      ∀ k : Fin K, (caseIDualBMat ch v lam μ k).PosSemidef := by rfl

/-- Exact trace-inner-product decomposition of the Case I SDR Lagrangian in terms of the dual
matrices `caseIDualBMat` and `caseIDualCMat`. -/
theorem caseISDRLagrangian_eq_hermTraceInner {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
    (lam : Fin K → ℝ) (μ : ℝ) :
    caseISDRLagrangian ch v W Z lam μ =
      (∑ k : Fin K, Matrix.hermTraceInner (caseIDualBMat ch v lam μ k) (W k)) +
        Matrix.hermTraceInner (caseIDualCMat ch v lam μ) Z + caseISDRDualObjective ch lam μ := by
  rw [caseISDRLagrangian_def, sdrObjective_def, caseISDRDualObjective_def,
    ← hermTraceInner_conjTranspose_mul_self]
  simp_rw [← hermTraceInner_outerVec]
  have hC : Matrix.hermTraceInner (caseIDualCMat ch v lam μ) Z = Z.trace.re +
      (∑ k : Fin K, lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) Z) -
      μ * Matrix.hermTraceInner (ch.targetMatrixᴴ * ch.targetMatrix) Z := by
    rw [caseIDualCMat_def, Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_add_left,
      hermTraceInner_one_eq_trace_re, Matrix.hermTraceInner_sum_left]
    simp [Matrix.hermTraceInner_smul_left]
  have hBk (k : Fin K) : Matrix.hermTraceInner (caseIDualBMat ch v lam μ k) (W k) =
      (W k).trace.re + (∑ i : Fin K, lam i * Matrix.hermTraceInner
        (outerVec (effUserChannel ch v i)) (W k)) - lam k * ((1 / ch.commSinrMin k + 1) *
        Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W k)) -
        μ * Matrix.hermTraceInner (ch.targetMatrixᴴ * ch.targetMatrix) (W k) := by
    rw [caseIDualBMat_eq_sub, caseIDualCMat_def, Matrix.hermTraceInner_sub_left,
      Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_add_left,
      hermTraceInner_one_eq_trace_re, Matrix.hermTraceInner_sum_left]
    simp only [Matrix.hermTraceInner_smul_left]; ring
  rw [hC, Finset.sum_congr rfl fun k _ ↦ hBk k]
  simp only [Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_sum_right, mul_sub, mul_add,
    Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_comm _ ch.noiseVar]
  rw [Finset.sum_comm (f := fun k i ↦
    lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W i))]; ring

private lemma posSemidef_of_forall_hermTraceInner_outerVec_lower {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) {c₀ m : ℝ}
    (hm : ∀ u : EuclideanSpace ℂ (Fin n), ∀ t : ℝ, 0 ≤ t →
      m ≤ t * Matrix.hermTraceInner M (outerVec u) + c₀) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
  rw [← Complex.re_nonneg_iff_nonneg (hM.star_dotProduct_mulVec_comm x x)]
  by_contra hneg; push Not at hneg
  let t : ℝ := max ((c₀ - m + 1) / (-(star x ⬝ᵥ M *ᵥ x).re)) 0
  have hle := hm (WithLp.toLp 2 x) t (le_max_right _ _)
  rw [Matrix.hermTraceInner_comm M _, hermTraceInner_outerVec] at hle
  have hmul : c₀ - m + 1 ≤ t * (-(star x ⬝ᵥ M *ᵥ x).re) :=
    (div_le_iff₀ (by linarith : 0 < -(star x ⬝ᵥ M *ᵥ x).re)).mp (le_max_left _ 0)
  change m ≤ t * (star x ⬝ᵥ M *ᵥ x).re + c₀ at hle; linarith

/-- Dual boundedness characterization: the Case I SDR Lagrangian is bounded below over all
positive semidefinite `(W, Z)` if and only if `caseIDualCMat` and every `caseIDualBMat k` are
positive semidefinite. -/
theorem caseI_lemma1_bddBelow_iff {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (lam : Fin K → ℝ) (μ : ℝ) :
    BddBelow {r : ℝ | ∃ W Z, (∀ k : Fin K, (W k).PosSemidef) ∧ Z.PosSemidef ∧
        r = caseISDRLagrangian ch v W Z lam μ} ↔
      (caseIDualCMat ch v lam μ).PosSemidef ∧
        ∀ k : Fin K, (caseIDualBMat ch v lam μ k).PosSemidef := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨posSemidef_of_forall_hermTraceInner_outerVec_lower
        (caseIDualCMat_isHermitian ch v lam μ) (c₀ := caseISDRDualObjective ch lam μ) (m := m)
        fun u t ht ↦ ?_,
      fun k ↦ posSemidef_of_forall_hermTraceInner_outerVec_lower
        (caseIDualBMat_isHermitian ch v lam μ k) (c₀ := caseISDRDualObjective ch lam μ) (m := m)
        fun u t ht ↦ ?_⟩
    · have hle := hm ⟨0, t • outerVec u, fun _ ↦ .zero, (outerVec_posSemidef u).smul ht, rfl⟩
      rw [caseISDRLagrangian_eq_hermTraceInner] at hle
      simpa [Matrix.hermTraceInner_smul_right] using hle
    · have hle := hm ⟨fun j ↦ if j = k then t • outerVec u else 0, 0,
        fun j ↦ by dsimp; split_ifs; exacts [(outerVec_posSemidef u).smul ht, .zero], .zero, rfl⟩
      rw [caseISDRLagrangian_eq_hermTraceInner, Matrix.hermTraceInner_zero_right, add_zero,
        Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)] at hle
      simpa [Matrix.hermTraceInner_smul_right] using hle
  · rintro ⟨hC, hB⟩; refine ⟨caseISDRDualObjective ch lam μ, ?_⟩
    rintro _ ⟨W, Z, hW, hZ, rfl⟩; rw [caseISDRLagrangian_eq_hermTraceInner]
    linarith [hC.hermTraceInner_nonneg hZ,
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (hB k).hermTraceInner_nonneg (hW k)]

/-! ### Conic LP Slater strong duality and KKT complementary slackness -/

/-- Karush–Kuhn–Tucker primal–dual optimality and complementary slackness conditions for the
Case I SDR problem at fixed IRS phase vector `v`. -/
def IsCaseISDRKKT {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (lam : Fin K → ℝ) (μ : ℝ) : Prop :=
  IsCaseISDRFeasible ch v W Z ∧
    (∀ W' Z', IsCaseISDRFeasible ch v W' Z' → sdrObjective W Z ≤ sdrObjective W' Z') ∧
    IsCaseISDRDualFeasible ch v lam μ ∧ (∀ lam' μ', IsCaseISDRDualFeasible ch v lam' μ' →
      caseISDRDualObjective ch lam' μ' ≤ caseISDRDualObjective ch lam μ) ∧
    caseISDRDualObjective ch lam μ = sdrObjective W Z ∧
    caseIDualCMat ch v lam μ * Z = 0 ∧ (∀ k : Fin K, caseIDualBMat ch v lam μ k * W k = 0) ∧
    (∀ k : Fin K, lam k * ((star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
      (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
      (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) = 0) ∧
    μ * ((ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re -
      ch.radarSinrMin * ch.noiseVar) = 0

lemma isCaseISDRKKT_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (lam : Fin K → ℝ) (μ : ℝ) :
    IsCaseISDRKKT ch v W Z lam μ = (IsCaseISDRFeasible ch v W Z ∧
      (∀ W' Z', IsCaseISDRFeasible ch v W' Z' → sdrObjective W Z ≤ sdrObjective W' Z') ∧
      IsCaseISDRDualFeasible ch v lam μ ∧ (∀ lam' μ', IsCaseISDRDualFeasible ch v lam' μ' →
        caseISDRDualObjective ch lam' μ' ≤ caseISDRDualObjective ch lam μ) ∧
      caseISDRDualObjective ch lam μ = sdrObjective W Z ∧
      caseIDualCMat ch v lam μ * Z = 0 ∧ (∀ k : Fin K, caseIDualBMat ch v lam μ k * W k = 0) ∧
      (∀ k : Fin K, lam k * ((star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) = 0) ∧
      μ * ((ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re -
        ch.radarSinrMin * ch.noiseVar) = 0) := by rfl

@[simp, grind =] lemma isCaseISDRKKT_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    {lam : Fin K → ℝ} {μ : ℝ} :
    IsCaseISDRKKT ch v W Z lam μ ↔ IsCaseISDRFeasible ch v W Z ∧
      (∀ W' Z', IsCaseISDRFeasible ch v W' Z' → sdrObjective W Z ≤ sdrObjective W' Z') ∧
      IsCaseISDRDualFeasible ch v lam μ ∧ (∀ lam' μ', IsCaseISDRDualFeasible ch v lam' μ' →
        caseISDRDualObjective ch lam' μ' ≤ caseISDRDualObjective ch lam μ) ∧
      caseISDRDualObjective ch lam μ = sdrObjective W Z ∧
      caseIDualCMat ch v lam μ * Z = 0 ∧ (∀ k : Fin K, caseIDualBMat ch v lam μ k * W k = 0) ∧
      (∀ k : Fin K, lam k * ((star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
        (effUserChannel ch v k).ofLp).re + ch.noiseVar - (1 / ch.commSinrMin k + 1) *
        (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re) = 0) ∧
      μ * ((ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re -
        ch.radarSinrMin * ch.noiseVar) = 0 := by rfl

section ConicLP

private abbrev CaseIPrimalSpace (K Nt nRad : ℕ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin K ⊕ Unit ↦ Matrix.HermFrobenius (Fin Nt)) ×
    EuclideanSpace ℝ (Fin K ⊕ Fin nRad))

private abbrev CaseIDualSpace (K nRad : ℕ) := EuclideanSpace ℝ (Fin K ⊕ Fin nRad)

private noncomputable def caseICone (K Nt nRad : ℕ) : ProperCone ℝ (CaseIPrimalSpace K Nt nRad) :=
  (ProperCone.piHermPsdCone (fun _ : Fin K ⊕ Unit ↦ Fin Nt)).prodLp
    (ProperCone.nonnegOrthant (Fin K ⊕ Fin nRad))

private noncomputable def caseICostVec (K Nt nRad : ℕ) : CaseIPrimalSpace K Nt nRad :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin K ⊕ Unit ↦
    Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one), 0)

private noncomputable def caseIRhsVec {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (nRad : ℕ) : CaseIDualSpace K nRad :=
  WithLp.toLp 2 fun j : Fin K ⊕ Fin nRad ↦ match j with
    | Sum.inl _ => ch.noiseVar | Sum.inr _ => ch.radarSinrMin * ch.noiseVar

private noncomputable def caseIPrimalMap {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ) :
    CaseIPrimalSpace K Nt nRad →L[ℝ] CaseIDualSpace K nRad :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun j : Fin K ⊕ Fin nRad ↦
        let W := fun k : Fin K ↦ (x.fst (Sum.inl k)).toMatrix
        let Z := (x.fst (Sum.inr ())).toMatrix
        match j with
        | Sum.inl k => (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
            (outerVec (effUserChannel ch v k)) (W k) - Matrix.hermTraceInner
            (outerVec (effUserChannel ch v k)) ((∑ i : Fin K, W i) + Z) - x.snd.ofLp (Sum.inl k)
        | Sum.inr j₀ => Matrix.hermTraceInner (ch.targetMatrixᴴ * ch.targetMatrix)
            ((∑ i : Fin K, W i) + Z) - x.snd.ofLp (Sum.inr j₀)
      map_add' x₁ x₂ := by
        ext j; cases j <;> simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, map_add,
          Finset.sum_add_distrib, Matrix.hermTraceInner_add_right] <;> ring
      map_smul' r x := by
        ext j; cases j <;> simp only [smul_eq_mul, RingHom.id_apply, WithLp.smul_fst,
          WithLp.smul_snd, PiLp.smul_apply, map_smul, ← Finset.smul_sum, ← smul_add,
          Matrix.hermTraceInner_smul_right] <;> ring }

private lemma inner_caseICostVec_eq {K Nt nRad : ℕ} (x : CaseIPrimalSpace K Nt nRad) :
    inner ℝ (caseICostVec K Nt nRad) x = sdrObjective
      (fun k : Fin K ↦ (x.fst (Sum.inl k)).toMatrix) (x.fst (Sum.inr ())).toMatrix := by
  rw [caseICostVec, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero,
    PiLp.inner_apply, Fintype.sum_sum_type, sdrObjective_def]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.HermFrobenius.inner_eq_re_trace_mul]
  · rw [Fintype.sum_unique]; simp [Matrix.HermFrobenius.inner_eq_re_trace_mul]

private noncomputable def caseIDualSlackVec {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ)
    (y : CaseIDualSpace K nRad) : CaseIPrimalSpace K Nt nRad :=
  let lam := fun k : Fin K ↦ y.ofLp (Sum.inl k); let μ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  WithLp.toLp 2 (WithLp.toLp 2 fun j : Fin K ⊕ Unit ↦ match j with
    | Sum.inl k => Matrix.HermFrobenius.ofIsHermitian (caseIDualBMat ch v lam μ k)
        (caseIDualBMat_isHermitian ch v lam μ k)
    | Sum.inr () => Matrix.HermFrobenius.ofIsHermitian (caseIDualCMat ch v lam μ)
        (caseIDualCMat_isHermitian ch v lam μ), y)

private lemma inner_caseIDualSlackVec_eq {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ)
    (x : CaseIPrimalSpace K Nt nRad) (y : CaseIDualSpace K nRad) :
    inner ℝ x (caseIDualSlackVec ch v nRad y) =
      (∑ k : Fin K, Matrix.hermTraceInner (caseIDualBMat ch v (fun i ↦ y.ofLp (Sum.inl i))
        (∑ j : Fin nRad, y.ofLp (Sum.inr j)) k) (x.fst (Sum.inl k)).toMatrix) +
        Matrix.hermTraceInner (caseIDualCMat ch v (fun i ↦ y.ofLp (Sum.inl i))
          (∑ j : Fin nRad, y.ofLp (Sum.inr j))) (x.fst (Sum.inr ())).toMatrix +
        (∑ k : Fin K, y.ofLp (Sum.inl k) * x.snd.ofLp (Sum.inl k)) +
        (∑ j : Fin nRad, y.ofLp (Sum.inr j) * x.snd.ofLp (Sum.inr j)) := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.ofLp.1 (caseIDualSlackVec ch v nRad y).ofLp.1 + inner ℝ x.ofLp.2 y = _
  rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  have hterm (j : Fin K ⊕ Unit) : inner ℝ (x.ofLp.1.ofLp j)
      ((caseIDualSlackVec ch v nRad y).ofLp.1.ofLp j) = Matrix.hermTraceInner
        ((caseIDualSlackVec ch v nRad y).ofLp.1.ofLp j).toMatrix (x.fst j).toMatrix := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Matrix.hermTraceInner_def,
      Matrix.hermTraceInner_comm]; rfl
  simp only [hterm, RCLike.inner_apply, conj_trivial]; dsimp only [caseIDualSlackVec]
  simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian]; exact (add_assoc _ _ _).symm

private lemma caseICostVec_sub_adjoint_eq {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ) (y : CaseIDualSpace K nRad) :
    caseICostVec K Nt nRad - (caseIPrimalMap ch v nRad).adjoint y =
      caseIDualSlackVec ch v nRad y := by
  apply ext_inner_left ℝ; intro x
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (caseICostVec K Nt nRad) x, inner_caseICostVec_eq, sdrObjective_def,
    inner_caseIDualSlackVec_eq]
  let W := fun k : Fin K ↦ (x.fst (Sum.inl k)).toMatrix
  let Z := (x.fst (Sum.inr ())).toMatrix
  let lam := fun k : Fin K ↦ y.ofLp (Sum.inl k)
  let μ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  have hAy : inner ℝ (caseIPrimalMap ch v nRad x) y = (∑ k : Fin K, lam k *
      ((1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner (outerVec (effUserChannel ch v k))
        (W k) - Matrix.hermTraceInner (outerVec (effUserChannel ch v k))
        ((∑ i : Fin K, W i) + Z) - x.snd.ofLp (Sum.inl k))) +
      (∑ j : Fin nRad, y.ofLp (Sum.inr j) * (Matrix.hermTraceInner
        (ch.targetMatrixᴴ * ch.targetMatrix) ((∑ i : Fin K, W i) + Z) -
        x.snd.ofLp (Sum.inr j))) := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type]; simp only [RCLike.inner_apply, conj_trivial]; rfl
  have hL1 := caseISDRLagrangian_eq_hermTraceInner ch v W Z lam μ
  rw [caseISDRLagrangian_def, sdrObjective_def, caseISDRDualObjective_def,
    ← hermTraceInner_conjTranspose_mul_self] at hL1
  simp_rw [← hermTraceInner_outerVec] at hL1
  rw [hAy]; dsimp only [W, Z, lam, μ] at hL1 ⊢
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul] at hL1 ⊢
  linarith

private lemma half_one_sub_smul_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) {c : ℝ} (hc1 : c ≤ 1 / (4 * (M.trace.re + 1))) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - c • M).PosDef := by
  classical
  rw [show (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - c • M = (1 / 2 : ℝ) •
    ((1 : Matrix (Fin n) (Fin n) ℂ) - (2 * c) • M) by
    rw [smul_sub, smul_smul, show (1 / 2 : ℝ) * (2 * c) = c by ring]]
  refine Matrix.PosDef.smul ?_ (by norm_num); rw [hM.isHermitian.posDef_one_sub_smul_iff]; intro j
  have htr : M.trace.re = ∑ i : Fin n, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  have hle_tr := htr ▸
    Finset.single_le_sum (fun i _ ↦ hM.eigenvalues_nonneg i) (Finset.mem_univ j)
  have htr0 : 0 ≤ M.trace.re := htr ▸ Finset.sum_nonneg fun i _ ↦ hM.eigenvalues_nonneg i
  have h2c : 2 * c * hM.isHermitian.eigenvalues j ≤
      2 * (1 / (4 * (M.trace.re + 1))) * M.trace.re :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by norm_num)) hle_tr
      (hM.eigenvalues_nonneg j) (by positivity)
  have hlt : 2 * (1 / (4 * (M.trace.re + 1))) * M.trace.re < 1 := by
    rw [show 2 * (1 / (4 * (M.trace.re + 1))) * M.trace.re =
      (2 * M.trace.re) / (4 * (M.trace.re + 1)) by ring, div_lt_one (by positivity)]; linarith
  linarith

private lemma caseICone_hasDualSlater {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    (v : Fin M → ℂ) (nRad : ℕ) (hnRad : nRad ≤ 1) :
    (caseICone K Nt nRad).HasDualSlater (caseIPrimalMap ch v nRad) (caseICostVec K Nt nRad) := by
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨_, hcomm_min, _, _⟩
  let lam : Fin K → ℝ := fun k ↦ ch.commSinrMin k / (4 * (‖effUserChannel ch v k‖ ^ 2 + 1))
  let μ₀ : ℝ := 1 / (4 * ((ch.targetMatrixᴴ * ch.targetMatrix).trace.re + 1))
  have htr : 0 ≤ (ch.targetMatrixᴴ * ch.targetMatrix).trace.re := by
    rw [← hermTraceInner_one_eq_trace_re, Matrix.hermTraceInner_comm]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).hermTraceInner_nonneg Matrix.PosSemidef.one
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; positivity
  let y : CaseIDualSpace K nRad := WithLp.toLp 2 (Sum.elim lam fun _ : Fin nRad ↦ μ₀)
  refine ⟨y, ?_⟩
  rw [caseICostVec_sub_adjoint_eq, caseICone, ProperCone.innerDual_prodLp,
    ProperCone.innerDual_piHermPsdCone, (ProperCone.isSelfDual_nonnegOrthant _).innerDual_eq,
    ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_piHermPsdCone_iff,
    ProperCone.mem_interior_nonnegOrthant_iff]
  let μ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  have hμle : μ ≤ μ₀ := by
    rw [show μ = (nRad : ℝ) * μ₀ by simp [μ, y]]
    nlinarith [show (nRad : ℝ) ≤ 1 by exact_mod_cast hnRad]
  have hApos := half_one_sub_smul_posDef (Matrix.posSemidef_conjTranspose_mul_self _) hμle
  have hlam_pos (k : Fin K) : 0 < lam k := div_pos (hcomm_min k) (by positivity)
  have h1half : (1 : Matrix (Fin Nt) (Fin Nt) ℂ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) + (1 / 2 : ℝ) • 1 := by
    rw [← add_smul]; norm_num
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · cases j with
    | inl k =>
        have hHpos : ((1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
            (lam k / ch.commSinrMin k) • outerVec (effUserChannel ch v k)).PosDef := by
          refine half_one_sub_smul_posDef (outerVec_posSemidef _) (Eq.le ?_)
          rw [outerVec_trace_re]; dsimp [lam]; have := (hcomm_min k).ne'; field_simp
        rw [show ((caseIDualSlackVec ch v nRad y).fst (Sum.inl k)).toMatrix = (((1 / 2 : ℝ) •
            (1 : Matrix (Fin Nt) (Fin Nt) ℂ) - μ • (ch.targetMatrixᴴ * ch.targetMatrix)) +
            ((1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) - (lam k / ch.commSinrMin k) •
              outerVec (effUserChannel ch v k))) + ∑ i ∈ Finset.univ.erase k,
            lam i • outerVec (effUserChannel ch v i) by
          change caseIDualBMat ch v lam μ k = _
          rw [caseIDualBMat_def]; nth_rw 1 [h1half]; simp only [sub_eq_add_neg]; ac_rfl]
        exact (hApos.add hHpos).add_posSemidef
          (Matrix.posSemidef_sum _ fun i _ ↦ (outerVec_posSemidef _).smul (hlam_pos i).le)
    | inr u =>
        cases u; rw [show ((caseIDualSlackVec ch v nRad y).fst (Sum.inr ())).toMatrix =
            (((1 / 2 : ℝ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
              μ • (ch.targetMatrixᴴ * ch.targetMatrix)) + (1 / 2 : ℝ) •
              (1 : Matrix (Fin Nt) (Fin Nt) ℂ)) + ∑ k : Fin K,
            lam k • outerVec (effUserChannel ch v k) by
          change caseIDualCMat ch v lam μ = _
          rw [caseIDualCMat_def]; nth_rw 1 [h1half]; simp only [sub_eq_add_neg]; ac_rfl]
        exact (hApos.add (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2))).add_posSemidef
          (Matrix.posSemidef_sum _ fun k _ ↦ (outerVec_posSemidef _).smul (hlam_pos k).le)
  · change 0 < y.ofLp j; cases j with | inl k => exact hlam_pos k | inr _ => exact hμ₀_pos

private noncomputable def caseISlackVec {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ) :
    CaseIDualSpace K nRad :=
  WithLp.toLp 2 fun j : Fin K ⊕ Fin nRad ↦ match j with
    | Sum.inl k => (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
        (outerVec (effUserChannel ch v k)) (W k) - Matrix.hermTraceInner
        (outerVec (effUserChannel ch v k)) ((∑ i : Fin K, W i) + Z) - ch.noiseVar
    | Sum.inr _ => Matrix.hermTraceInner (ch.targetMatrixᴴ * ch.targetMatrix)
        ((∑ i : Fin K, W i) + Z) - ch.radarSinrMin * ch.noiseVar

private noncomputable def caseIPrimalVec {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (hW : ∀ k, (W k).IsHermitian)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (hZ : Z.IsHermitian) : CaseIPrimalSpace K Nt nRad :=
  WithLp.toLp 2 (WithLp.toLp 2 fun j : Fin K ⊕ Unit ↦ match j with
    | Sum.inl k => Matrix.HermFrobenius.ofIsHermitian (W k) (hW k)
    | Sum.inr () => Matrix.HermFrobenius.ofIsHermitian Z hZ, caseISlackVec ch v nRad W Z)

private lemma caseIPrimalMap_caseIPrimalVec {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (nRad : ℕ)
    (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (hW : ∀ k, (W k).IsHermitian)
    (Z : Matrix (Fin Nt) (Fin Nt) ℂ) (hZ : Z.IsHermitian) :
    caseIPrimalMap ch v nRad (caseIPrimalVec ch v nRad W hW Z hZ) = caseIRhsVec ch nRad := by
  ext j; cases j with
  | inl k => change _ - (caseISlackVec ch v nRad W Z).ofLp (Sum.inl k) = _
             dsimp [caseISlackVec, caseIPrimalVec, caseIRhsVec]; ring
  | inr j₀ => change _ - (caseISlackVec ch v nRad W Z).ofLp (Sum.inr j₀) = _
              dsimp [caseISlackVec, caseIPrimalVec, caseIRhsVec]; ring

private lemma caseICone_hasPrimalSlater {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    {v : Fin M → ℂ} {W₀ : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ}
    {Z₀ : Matrix (Fin Nt) (Fin Nt) ℂ} (hfeas : IsCaseISDRFeasible ch v W₀ Z₀)
    {nRad : ℕ} (hnRad : nRad ≤ 1) (hr : nRad = 1 → 0 < ch.radarSinrMin) :
    (caseICone K Nt nRad).HasPrimalSlater (caseIPrimalMap ch v nRad) (caseIRhsVec ch nRad) := by
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨hσ, hcomm_min, _, _⟩
  rcases isCaseISDRFeasible_iff.mp hfeas with ⟨_, hW₀, hZ₀, hcomm₀, hrad₀⟩
  let δ : ℝ := ch.noiseVar / (2 * ((K : ℝ) + 1) *
    ((∑ k : Fin K, ‖effUserChannel ch v k‖ ^ 2) + 1))
  have hδ : 0 < δ := div_pos hσ (by positivity)
  let W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ :=
    fun k ↦ (2 : ℝ) • W₀ k + δ • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
  let Z : Matrix (Fin Nt) (Fin Nt) ℂ := (2 : ℝ) • Z₀ + δ • (1 : Matrix (Fin Nt) (Fin Nt) ℂ)
  have hS : (∑ i : Fin K, W i) + Z = (2 : ℝ) • ((∑ i : Fin K, W₀ i) + Z₀) +
      (((K : ℝ) + 1) * δ) • (1 : Matrix (Fin Nt) (Fin Nt) ℂ) := by
    ext p q; simp only [W, Z, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, add_mul,
      mul_add, Finset.mul_sum]; push_cast; ring
  have hW_pd (k : Fin K) : (W k).PosDef :=
    (Matrix.PosDef.one.smul hδ).posSemidef_add ((hW₀ k).smul (by norm_num))
  have hZ_pd : Z.PosDef := (Matrix.PosDef.one.smul hδ).posSemidef_add (hZ₀.smul (by norm_num))
  refine ⟨caseIPrimalVec ch v nRad W (fun k ↦ (hW_pd k).isHermitian) Z hZ_pd.isHermitian,
    ?_, caseIPrimalMap_caseIPrimalVec _ _ _ _ _ _ _⟩
  rw [caseICone, ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_piHermPsdCone_iff,
    ProperCone.mem_interior_nonnegOrthant_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · cases j with | inl k => exact hW_pd k | inr u => cases u; exact hZ_pd
  · cases j with
    | inl k =>
        change 0 < (caseISlackVec ch v nRad W Z).ofLp (Sum.inl k); dsimp [caseISlackVec]
        have h1 : Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W k) = 2 *
            Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) (W₀ k) +
            δ * ‖effUserChannel ch v k‖ ^ 2 := by
          simp [W, Matrix.hermTraceInner_comm (outerVec _) 1, hermTraceInner_one_eq_trace_re]
        have h2 : Matrix.hermTraceInner (outerVec (effUserChannel ch v k))
            ((∑ i : Fin K, W i) + Z) =
            2 * Matrix.hermTraceInner (outerVec (effUserChannel ch v k))
              ((∑ i : Fin K, W₀ i) + Z₀) + ((K : ℝ) + 1) * δ * ‖effUserChannel ch v k‖ ^ 2 := by
          rw [hS, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
            Matrix.hermTraceInner_smul_right, Matrix.hermTraceInner_comm (outerVec _) 1,
            hermTraceInner_one_eq_trace_re, outerVec_trace_re]
        have hk0 := hcomm₀ k
        rw [← hermTraceInner_outerVec ((∑ i, W₀ i) + Z₀), ← hermTraceInner_outerVec (W₀ k)] at hk0
        have hα : 0 ≤ (1 / ch.commSinrMin k + 1) * (δ * ‖effUserChannel ch v k‖ ^ 2) := by
          have := hcomm_min k; positivity
        have hbd : ((K : ℝ) + 1) * δ * ‖effUserChannel ch v k‖ ^ 2 ≤ ch.noiseVar / 2 := by
          have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖effUserChannel ch v i‖)
            (Finset.mem_univ k)
          have hK : (K : ℝ) + 1 ≠ 0 := by positivity
          rw [show ((K : ℝ) + 1) * δ = ch.noiseVar / (2 *
              ((∑ i : Fin K, ‖effUserChannel ch v i‖ ^ 2) + 1)) by
              dsimp [δ]; field_simp,
            div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hσ]
        rw [h1, h2]; linarith
    | inr j₀ =>
        change 0 < (caseISlackVec ch v nRad W Z).ofLp (Sum.inr j₀); dsimp [caseISlackVec]
        have hrad_pos : 0 < ch.radarSinrMin := hr (by have := j₀.isLt; omega)
        rw [hS, Matrix.hermTraceInner_add_right, Matrix.hermTraceInner_smul_right,
          Matrix.hermTraceInner_smul_right, hermTraceInner_conjTranspose_mul_self]
        have hA_tr := (Matrix.posSemidef_conjTranspose_mul_self
          ch.targetMatrix).hermTraceInner_nonneg Matrix.PosSemidef.one
        linarith [mul_pos hrad_pos hσ, mul_nonneg (by positivity : 0 ≤ ((K : ℝ) + 1) * δ) hA_tr]

private lemma caseIPrimalMap_mk_mem {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) {v : Fin M → ℂ} {nRad : ℕ}
    {W' : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z' : Matrix (Fin Nt) (Fin Nt) ℂ}
    (hfeas : IsCaseISDRFeasible ch v W' Z') :
    ∃ x' : CaseIPrimalSpace K Nt nRad,
      x' ∈ (caseICone K Nt nRad).primalFeasible (caseIPrimalMap ch v nRad) (caseIRhsVec ch nRad) ∧
        inner ℝ (caseICostVec K Nt nRad) x' = sdrObjective W' Z' := by
  rcases isCaseISDRFeasible_iff.mp hfeas with ⟨_, hW'_psd, hZ'_psd, hcomm', hrad'⟩
  refine ⟨caseIPrimalVec ch v nRad W' (fun k ↦ (hW'_psd k).isHermitian) Z' hZ'_psd.isHermitian,
    ⟨?_, caseIPrimalMap_caseIPrimalVec _ _ _ _ _ _ _⟩, by rw [inner_caseICostVec_eq]; rfl⟩
  rw [caseICone, ProperCone.mem_prodLp_iff, ProperCone.mem_piHermPsdCone_iff,
    ProperCone.mem_nonnegOrthant_iff]
  refine ⟨fun j ↦ by cases j with | inl k => exact hW'_psd k | inr u => cases u; exact hZ'_psd,
    fun j ↦ ?_⟩
  cases j with
  | inl k =>
      have hk := hcomm' k
      rw [← hermTraceInner_outerVec ((∑ i, W' i) + Z'), ← hermTraceInner_outerVec (W' k)] at hk
      change 0 ≤ (caseISlackVec ch v nRad W' Z').ofLp (Sum.inl k); dsimp [caseISlackVec]; linarith
  | inr j₀ =>
      rw [← hermTraceInner_conjTranspose_mul_self] at hrad'
      change 0 ≤ (caseISlackVec ch v nRad W' Z').ofLp (Sum.inr j₀); dsimp [caseISlackVec]
      linarith

end ConicLP

/-- Slater strong duality and Karush–Kuhn–Tucker optimality for `(P1_without_SDR)`: whenever
`ch.IsWellPosed` and `IsCaseISDRFeasible ch v` is nonempty, there exists a primal–dual optimal
pair `(W, Z, lam, μ)` with zero duality gap and matrix/scalar complementary slackness. -/
theorem exists_caseISDR_kkt {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    {v : Fin M → ℂ} (hfeas : ∃ W₀ Z₀, IsCaseISDRFeasible ch v W₀ Z₀) :
    ∃ (W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ) (Z : Matrix (Fin Nt) (Fin Nt) ℂ)
      (lam : Fin K → ℝ) (μ : ℝ), IsCaseISDRKKT ch v W Z lam μ := by
  classical
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨_, _, hrad_min, _⟩
  obtain ⟨W₀, Z₀, hW₀Z₀⟩ := hfeas
  let nRad : ℕ := if 0 < ch.radarSinrMin then 1 else 0
  obtain ⟨_, _, _, x, y, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (caseICone_hasPrimalSlater ch hwp hW₀Z₀ (by dsimp [nRad]; split_ifs <;> omega)
        (by dsimp [nRad]; split_ifs with h <;> simp_all))
      (caseICone_hasDualSlater ch hwp v nRad (by dsimp [nRad]; split_ifs <;> omega))
  let W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ := fun k ↦ (x.fst (Sum.inl k)).toMatrix
  let Z : Matrix (Fin Nt) (Fin Nt) ℂ := (x.fst (Sum.inr ())).toMatrix
  let lam : Fin K → ℝ := fun k ↦ y.ofLp (Sum.inl k)
  let μ : ℝ := ∑ j : Fin nRad, y.ofLp (Sum.inr j)
  have hx_mem := hxOpt.1.1; have hx_eq := hxOpt.1.2
  rw [caseICone, ProperCone.mem_prodLp_iff, ProperCone.mem_piHermPsdCone_iff,
    ProperCone.mem_nonnegOrthant_iff] at hx_mem
  have hW_psd (k : Fin K) : (W k).PosSemidef := hx_mem.1 (Sum.inl k)
  have hZ_psd : Z.PosSemidef := hx_mem.1 (Sum.inr ())
  have hcomm_eq (k : Fin K) : (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
      (outerVec (effUserChannel ch v k)) (W k) - Matrix.hermTraceInner
      (outerVec (effUserChannel ch v k)) ((∑ i : Fin K, W i) + Z) -
      x.snd.ofLp (Sum.inl k) = ch.noiseVar :=
    congrArg (fun z : CaseIDualSpace K nRad ↦ z.ofLp (Sum.inl k)) hx_eq
  have hcomm (k : Fin K) : (star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
      (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤ (1 / ch.commSinrMin k + 1) *
      (star (effUserChannel ch v k).ofLp ⬝ᵥ W k *ᵥ (effUserChannel ch v k).ofLp).re := by
    rw [← hermTraceInner_outerVec ((∑ i : Fin K, W i) + Z), ← hermTraceInner_outerVec (W k)]
    linarith [hcomm_eq k, hx_mem.2 (Sum.inl k)]
  have hrad_eq (j₀ : Fin nRad) : (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) *
      ch.targetMatrixᴴ).trace.re - x.snd.ofLp (Sum.inr j₀) = ch.radarSinrMin * ch.noiseVar := by
    rw [← hermTraceInner_conjTranspose_mul_self]
    exact congrArg (fun z : CaseIDualSpace K nRad ↦ z.ofLp (Sum.inr j₀)) hx_eq
  have hrad : ch.radarSinrMin * ch.noiseVar ≤
      (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re := by
    by_cases hrpos : 0 < ch.radarSinrMin
    · have hn1 : nRad = 1 := by simp [nRad, hrpos]
      linarith [hrad_eq ⟨0, by omega⟩, hx_mem.2 (Sum.inr ⟨0, by omega⟩)]
    · rw [le_antisymm (not_lt.mp hrpos) hrad_min, zero_mul,
        ← hermTraceInner_conjTranspose_mul_self]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).hermTraceInner_nonneg
        ((Matrix.posSemidef_sum Finset.univ fun i _ ↦ hW_psd i).add hZ_psd)
  have hy_mem := hyOpt.1
  rw [ProperCone.mem_dualFeasible_iff, caseICostVec_sub_adjoint_eq, caseICone,
    ProperCone.innerDual_prodLp, ProperCone.innerDual_piHermPsdCone,
    (ProperCone.isSelfDual_nonnegOrthant _).innerDual_eq, ProperCone.mem_prodLp_iff,
    ProperCone.mem_piHermPsdCone_iff, ProperCone.mem_nonnegOrthant_iff] at hy_mem
  have hC_psd : (caseIDualCMat ch v lam μ).PosSemidef := hy_mem.1 (Sum.inr ())
  have hB_psd (k : Fin K) : (caseIDualBMat ch v lam μ k).PosSemidef := hy_mem.1 (Sum.inl k)
  have hlam_nn (k : Fin K) : 0 ≤ lam k := hy_mem.2 (Sum.inl k)
  have hy_nn (j : Fin nRad) : 0 ≤ y.ofLp (Sum.inr j) := hy_mem.2 (Sum.inr j)
  have hgap : caseISDRDualObjective ch lam μ = sdrObjective W Z := by
    have hinner := ProperCone.sub_inner_eq_inner_dualSlack
      (c := caseICostVec K Nt nRad) hxOpt.1 (y := y)
    rw [hcompl, sub_eq_zero, inner_caseICostVec_eq] at hinner
    rw [hinner, PiLp.inner_apply, Fintype.sum_sum_type, caseISDRDualObjective_def]; congr 1
    dsimp only [μ]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [caseIRhsVec, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  have hdual_opt : ∀ lam' μ', IsCaseISDRDualFeasible ch v lam' μ' →
      caseISDRDualObjective ch lam' μ' ≤ caseISDRDualObjective ch lam μ := by
    rintro lam' μ' ⟨hlam', hμ', hC', hB'⟩
    have hL1 := caseISDRLagrangian_eq_hermTraceInner ch v W Z lam' μ'
    rw [caseISDRLagrangian_def] at hL1
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
        (hB' k).hermTraceInner_nonneg (hW_psd k),
      Finset.sum_nonpos (s := Finset.univ) fun k _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam' k) (sub_nonpos.mpr (hcomm k)),
      mul_nonpos_of_nonneg_of_nonpos hμ' (sub_nonpos.mpr hrad), hC'.hermTraceInner_nonneg hZ_psd]
  rw [caseICostVec_sub_adjoint_eq, inner_caseIDualSlackVec_eq] at hcompl
  change (∑ k : Fin K, Matrix.hermTraceInner (caseIDualBMat ch v lam μ k) (W k)) +
      Matrix.hermTraceInner (caseIDualCMat ch v lam μ) Z +
      (∑ k : Fin K, lam k * x.snd.ofLp (Sum.inl k)) +
      (∑ j : Fin nRad, y.ofLp (Sum.inr j) * x.snd.ofLp (Sum.inr j)) = 0 at hcompl
  have htC := hC_psd.hermTraceInner_nonneg hZ_psd
  have ha := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    (hB_psd k).hermTraceInner_nonneg (hW_psd k)
  have hb := Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
    mul_nonneg (hlam_nn k) (hx_mem.2 (Sum.inl k))
  have hc := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
    mul_nonneg (hy_nn j) (hx_mem.2 (Sum.inr j))
  refine ⟨W, Z, lam, μ, isCaseISDRKKT_iff.mpr ⟨isCaseISDRFeasible_iff.mpr
      ⟨(isCaseISDRFeasible_iff.mp hW₀Z₀).1, hW_psd, hZ_psd, hcomm, hrad⟩,
      fun W' Z' hW'Z' ↦ ?_, ⟨hlam_nn, Finset.sum_nonneg fun j _ ↦ hy_nn j, hC_psd, hB_psd⟩,
      hdual_opt, hgap, (hC_psd.hermTraceInner_eq_zero_iff_mul_eq_zero hZ_psd).mp (by linarith),
      fun k ↦ ((hB_psd k).hermTraceInner_eq_zero_iff_mul_eq_zero (hW_psd k)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          (hB_psd i).hermTraceInner_nonneg (hW_psd i)).mp (by linarith) k (Finset.mem_univ k)),
      fun k ↦ ?_, ?_⟩⟩
  · obtain ⟨x', hx', hcost'⟩ := caseIPrimalMap_mk_mem ch (nRad := nRad) hW'Z'
    have hle := hxOpt.2 x' hx'; rwa [inner_caseICostVec_eq, hcost'] at hle
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hlam_nn i)
        (hx_mem.2 (Sum.inl i))).mp (by linarith) k (Finset.mem_univ k)
    rw [← hermTraceInner_outerVec ((∑ i : Fin K, W i) + Z), ← hermTraceInner_outerVec (W k),
      show Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) ((∑ i : Fin K, W i) + Z) +
        ch.noiseVar - (1 / ch.commSinrMin k + 1) * Matrix.hermTraceInner
        (outerVec (effUserChannel ch v k)) (W k) = -(x.snd.ofLp (Sum.inl k)) by
        linarith [hcomm_eq k], mul_neg, h0, neg_zero]
  · by_cases hrpos : 0 < ch.radarSinrMin
    · have hn1 : nRad = 1 := by simp [nRad, hrpos]
      let j₀ : Fin nRad := ⟨0, by omega⟩
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy_nn j)
          (hx_mem.2 (Sum.inr j))).mp (by linarith) j₀ (Finset.mem_univ j₀)
      rw [show μ = y.ofLp (Sum.inr j₀) from by dsimp [μ]; rw [Finset.sum_eq_single j₀
          (fun j _ hjj ↦ absurd (Fin.ext (by omega)) hjj) fun h ↦ absurd (Finset.mem_univ j₀) h],
        show (ch.targetMatrix * ((∑ i : Fin K, W i) + Z) * ch.targetMatrixᴴ).trace.re -
          ch.radarSinrMin * ch.noiseVar = x.snd.ofLp (Sum.inr j₀) by linarith [hrad_eq j₀], h0]
    · rw [show μ = 0 from Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by simp [nRad, hrpos]),
        zero_mul]

/-! ### Spectral structure, Case 2 rank-one theorem, zero-radar existence, and uniqueness -/

/-- Predicate asserting that every strictly positive eigenvalue of a Hermitian matrix `M` has
multiplicity one. -/
def HasSimplePosEigenvalues {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) : Prop :=
  ∀ i j : Fin n, 0 < hM.eigenvalues i → hM.eigenvalues i = hM.eigenvalues j → i = j

lemma hasSimplePosEigenvalues_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) :
    HasSimplePosEigenvalues M hM = (∀ i j : Fin n,
      0 < hM.eigenvalues i → hM.eigenvalues i = hM.eigenvalues j → i = j) := by rfl

@[simp, grind =] lemma hasSimplePosEigenvalues_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {hM : M.IsHermitian} : HasSimplePosEigenvalues M hM ↔
      ∀ i j : Fin n, 0 < hM.eigenvalues i → hM.eigenvalues i = hM.eigenvalues j → i = j := by rfl

/-- Non-orthogonality between effective user channels and every eigenvector of
`Aᴴ A` associated with a strictly positive eigenvalue. -/
def NonOrthogonalToPosEigenvectors {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) : Prop :=
  ∀ (k : Fin K) (e : EuclideanSpace ℂ (Fin Nt)), e ≠ 0 →
    (∃ π : ℝ, 0 < π ∧ (ch.targetMatrixᴴ * ch.targetMatrix) *ᵥ e.ofLp = (π : ℂ) • e.ofLp) →
    inner ℂ (effUserChannel ch v k) e ≠ 0

lemma nonOrthogonalToPosEigenvectors_def {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) :
    NonOrthogonalToPosEigenvectors ch v = (∀ (k : Fin K) (e : EuclideanSpace ℂ (Fin Nt)), e ≠ 0 →
      (∃ π : ℝ, 0 < π ∧ (ch.targetMatrixᴴ * ch.targetMatrix) *ᵥ e.ofLp = (π : ℂ) • e.ofLp) →
      inner ℂ (effUserChannel ch v k) e ≠ 0) := by rfl

@[simp, grind =] lemma nonOrthogonalToPosEigenvectors_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ} :
    NonOrthogonalToPosEigenvectors ch v ↔ ∀ (k : Fin K) (e : EuclideanSpace ℂ (Fin Nt)), e ≠ 0 →
      (∃ π : ℝ, 0 < π ∧ (ch.targetMatrixᴴ * ch.targetMatrix) *ᵥ e.ofLp = (π : ℂ) • e.ofLp) →
      inner ℂ (effUserChannel ch v k) e ≠ 0 := by rfl

/-- Rank lower bound `(1 - μ • M).rank ≥ n - 1` when `M` is Hermitian PSD with simple positive
eigenvalues. -/
lemma rank_one_sub_smul_ge {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hM_psd : M.PosSemidef) (hsimple : HasSimplePosEigenvalues M hM) (μ : ℝ) :
    n - 1 ≤ ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M).rank := by
  classical
  rw [show (1 : Matrix (Fin n) (Fin n) ℂ) - μ • M = 1 - (μ : ℂ) • M by
      ext i j; simp [Complex.real_smul],
    hM.one_sub_smul_eq_conjStarAlgAut_diagonal (μ : ℂ), Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
  have hU : IsUnit U.det :=
    Matrix.isUnit_det_of_left_inverse (Unitary.coe_star_mul_self hM.eigenvectorUnitary)
  have hU' : IsUnit (star U).det := by
    simpa [U, Unitary.coe_star] using
      Matrix.isUnit_det_of_right_inverse (Unitary.coe_star_mul_self hM.eigenvectorUnitary)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det (star U) _ hU',
    Matrix.rank_mul_eq_right_of_isUnit_det U _ hU, Matrix.rank_diagonal]
  have hcard :
      Fintype.card {i : Fin n // ¬ (1 - (μ : ℂ) * RCLike.ofReal (hM.eigenvalues i) ≠ 0)} ≤ 1 := by
    rw [Fintype.card_le_one_iff_subsingleton]; refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ Subtype.ext ?_⟩
    simp only [not_not, sub_eq_zero, RCLike.ofReal_eq_complex_ofReal] at hi hj
    have hir : 1 = μ * hM.eigenvalues i := by exact_mod_cast hi
    have hjr : 1 = μ * hM.eigenvalues j := by exact_mod_cast hj
    have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hir
    have hpos := lt_of_le_of_ne (hM_psd.eigenvalues_nonneg i) (fun h ↦ by simp [← h] at hir)
    exact hsimple i j hpos (mul_left_cancel₀ hμ0 (hir.symm.trans hjr))
  have hsum := Fintype.card_subtype_compl
    (fun i : Fin n ↦ 1 - (μ : ℂ) * RCLike.ofReal (hM.eigenvalues i) ≠ 0)
  rw [Fintype.card_fin] at hsum; omega

private lemma mulVec_col_eq_zero_of_mul_eq_zero {n : ℕ} {M S : Matrix (Fin n) (Fin n) ℂ}
    (hMS : M * S = 0) (l : Fin n) :
    M *ᵥ (WithLp.toLp 2 fun r ↦ S r l : EuclideanSpace ℂ (Fin n)).ofLp = 0 := by
  ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hMS r) l

private lemma mulVec_one_sub_smul_eq_zero_coords {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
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

private lemma eq_zero_of_one_sub_smul_mulVec_eq_zero_of_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {μ : ℝ} (hne : ∀ j : Fin n, 1 - μ * hM.eigenvalues j ≠ 0)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) *ᵥ z.ofLp = 0) :
    z = 0 := by
  rw [← hM.eigenvectorBasis.sum_repr' z]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(mul_eq_zero.mp (mulVec_one_sub_smul_eq_zero_coords hM hz j)).resolve_left
    (Complex.ofReal_ne_zero.mpr (hne j)), zero_smul]

private lemma eq_smul_eigenvectorBasis_of_one_sub_smul_mulVec_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (hM_psd : M.PosSemidef)
    (hsimple : HasSimplePosEigenvalues M hM) {μ : ℝ} {j₀ : Fin n}
    (hj₀ : 1 - μ * hM.eigenvalues j₀ = 0) {z : EuclideanSpace ℂ (Fin n)}
    (hz : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) *ᵥ z.ofLp = 0) :
    0 < hM.eigenvalues j₀ ∧ z = inner ℂ (hM.eigenvectorBasis j₀) z • hM.eigenvectorBasis j₀ := by
  have hir : μ * hM.eigenvalues j₀ = 1 := by linarith
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hir
  have hpos := lt_of_le_of_ne (hM_psd.eigenvalues_nonneg j₀) fun h ↦ by simp [← h] at hir
  refine ⟨hpos, ?_⟩; conv_lhs => rw [← hM.eigenvectorBasis.sum_repr' z]
  refine Finset.sum_eq_single j₀ (fun j _ hjj ↦ ?_) fun h ↦ absurd (Finset.mem_univ j₀) h
  have hne : 1 - μ * hM.eigenvalues j ≠ 0 := fun hj ↦
    hjj (hsimple j₀ j hpos (mul_left_cancel₀ hμ0 (hir.trans (by linarith : 1 = μ * _)))).symm
  rw [(mul_eq_zero.mp (mulVec_one_sub_smul_eq_zero_coords hM hz j)).resolve_left
    (Complex.ofReal_ne_zero.mpr hne), zero_smul]

private lemma inner_effUserChannel_eigenvectorBasis_ne_zero {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) {v : Fin M → ℂ}
    (hnonorth : NonOrthogonalToPosEigenvectors ch v) {j₀ : Fin Nt}
    (hpos : 0 < (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).eigenvalues j₀)
    (k : Fin K) :
    inner ℂ (effUserChannel ch v k)
      ((Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).eigenvectorBasis j₀) ≠ 0 := by
  let hAA := Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix
  exact hnonorth k (hAA.eigenvectorBasis j₀) (fun h0 ↦ by
      have hn := hAA.eigenvectorBasis.norm_eq_one j₀; rw [h0, norm_zero] at hn; norm_num at hn)
    ⟨hAA.eigenvalues j₀, hpos, by
      ext r; simpa [Complex.real_smul] using congrFun (hAA.mulVec_eigenvectorBasis j₀) r⟩

private lemma posSemidef_eq_smul_outerVec_of_one_sub_smul_mul_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (hM_psd : M.PosSemidef)
    (hsimple : HasSimplePosEigenvalues M hM) {μ : ℝ} {j₀ : Fin n}
    (hj₀ : 1 - μ * hM.eigenvalues j₀ = 0) {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (hMS : ((1 : Matrix (Fin n) (Fin n) ℂ) - μ • M) * S = 0) :
    ∃ p : ℝ, 0 ≤ p ∧ S = p • outerVec (hM.eigenvectorBasis j₀) := by
  let b := hM.eigenvectorBasis
  have hcol : ∀ l : Fin n, ∃ c : ℂ, ∀ i : Fin n, S i l = c * b j₀ i := fun l ↦
    ⟨inner ℂ (b j₀) (WithLp.toLp 2 fun i ↦ S i l), fun i ↦ by
      simpa [b, smul_eq_mul, mul_comm] using
        congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u.ofLp i)
          (eq_smul_eigenvectorBasis_of_one_sub_smul_mulVec_eq_zero hM hM_psd hsimple hj₀
            (mulVec_col_eq_zero_of_mul_eq_zero hMS l)).2⟩
  choose c hc using hcol
  let p : ℝ := (star (b j₀).ofLp ⬝ᵥ S *ᵥ (b j₀).ofLp).re
  have hpC : (p : ℂ) = star (b j₀).ofLp ⬝ᵥ S *ᵥ (b j₀).ofLp :=
    Complex.ext rfl (RCLike.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg _)).2.symm
  have hbnorm : ∑ i : Fin n, star (b j₀ i) * b j₀ i = 1 := by
    have h1 := b.inner_eq_one j₀
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [dotProduct, mul_comm] using h1
  have hp_sum : (p : ℂ) = ∑ m : Fin n, c m * b j₀ m := by
    rw [hpC]; simp only [dotProduct, Matrix.mulVec, hc, Finset.mul_sum, Pi.star_apply]
    rw [← one_mul (∑ m, c m * b j₀ m), ← hbnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcl (l : Fin n) : c l = (p : ℂ) * star (b j₀ l) := by
    have hsum1 : ∑ m : Fin n, (c l * b j₀ m) * star (b j₀ m) = c l := by
      conv_rhs => rw [← mul_one (c l), ← hbnorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hsum2 : ∑ m : Fin n, (star (c m) * star (b j₀ l)) * star (b j₀ m) =
        (p : ℂ) * star (b j₀ l) := by
      rw [show (p : ℂ) = star (∑ m : Fin n, c m * b j₀ m) by
        rw [← hp_sum, Complex.star_def, Complex.conj_ofReal], star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [star_mul']; ring
    rw [← hsum1, ← hsum2]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlm := congrFun (congrFun hS.isHermitian.eq m) l
    simp only [Matrix.conjTranspose_apply] at hlm; rw [hc l m, hc m l, star_mul'] at hlm
    rw [← hlm]
  refine ⟨p, hS.re_dotProduct_nonneg _, ?_⟩
  ext i l; rw [hc l i, hcl l, Matrix.smul_apply, Complex.real_smul, outerVec_apply]; ring

private lemma caseI_case2_zero_of_C_mul_eq_zero {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {lam : Fin K → ℝ} {μ : ℝ} (hdual : IsCaseISDRDualFeasible ch v lam μ)
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v) (hm : ∃ m : Fin K, 0 < lam m)
    {S : Matrix (Fin Nt) (Fin Nt) ℂ} (hS : S.PosSemidef)
    (hCS : caseIDualCMat ch v lam μ * S = 0) : S = 0 := by
  rcases IrsRadcomChannels.isWellPosed_iff.mp hwp with ⟨_, hcomm_min, _, _⟩
  rcases hdual with ⟨hlam, _, _, hB_psd⟩; obtain ⟨m, hm_pos⟩ := hm
  have htrCS : Matrix.hermTraceInner (caseIDualCMat ch v lam μ) S = 0 := by
    rw [Matrix.hermTraceInner_def, hCS, Matrix.trace_zero, Complex.zero_re]
  have hlam_tr (k : Fin K) :
      lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) S = 0 := by
    have heq : Matrix.hermTraceInner (caseIDualBMat ch v lam μ k) S =
        -((1 / ch.commSinrMin k + 1) *
          (lam k * Matrix.hermTraceInner (outerVec (effUserChannel ch v k)) S)) := by
      rw [caseIDualBMat_eq_sub, Matrix.hermTraceInner_sub_left, htrCS,
        Matrix.hermTraceInner_smul_left]; ring
    have hrk : 0 < 1 / ch.commSinrMin k + 1 := by have := hcomm_min k; positivity
    nlinarith [(hB_psd k).hermTraceInner_nonneg hS, mul_nonneg (hlam k)
      ((outerVec_posSemidef (effUserChannel ch v k)).hermTraceInner_nonneg hS)]
  have houter (k : Fin K) (hk : 0 < lam k) : outerVec (effUserChannel ch v k) * S = 0 :=
    ((outerVec_posSemidef _).hermTraceInner_eq_zero_iff_mul_eq_zero hS).mp
      ((mul_eq_zero.mp (hlam_tr k)).resolve_left hk.ne')
  have hAA_S : ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
      μ • (ch.targetMatrixᴴ * ch.targetMatrix)) * S = 0 := by
    rw [show caseIDualCMat ch v lam μ = ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
        μ • (ch.targetMatrixᴴ * ch.targetMatrix)) +
        ∑ k : Fin K, lam k • outerVec (effUserChannel ch v k) by rw [caseIDualCMat_def]; abel,
      Matrix.add_mul, Matrix.sum_mul, Finset.sum_eq_zero fun k _ ↦ by
        rcases eq_or_lt_of_le (hlam k) with h0 | hk
        · rw [← h0, zero_smul, Matrix.zero_mul]
        · rw [Matrix.smul_mul, houter k hk, smul_zero], add_zero] at hCS
    exact hCS
  let hAA := Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix
  ext i l; let z : EuclideanSpace ℂ (Fin Nt) := WithLp.toLp 2 fun r ↦ S r l
  have hz_AA := mulVec_col_eq_zero_of_mul_eq_zero hAA_S l
  have hz0 : z = 0 := by
    by_cases he : ∀ j : Fin Nt, 1 - μ * hAA.eigenvalues j ≠ 0
    · exact eq_zero_of_one_sub_smul_mulVec_eq_zero_of_ne hAA he hz_AA
    · push Not at he; obtain ⟨j₀, hj₀⟩ := he
      obtain ⟨hpos, hz_eq⟩ := eq_smul_eigenvectorBasis_of_one_sub_smul_mulVec_eq_zero
        hAA (Matrix.posSemidef_conjTranspose_mul_self _) hsimple hj₀ hz_AA
      have hquad : (star z.ofLp ⬝ᵥ outerVec (effUserChannel ch v m) *ᵥ z.ofLp).re = 0 := by
        rw [mulVec_col_eq_zero_of_mul_eq_zero (houter m hm_pos) l,
          dotProduct_zero, Complex.zero_re]
      rw [outerVec_quadForm_re, sq_eq_zero_iff, norm_eq_zero] at hquad
      have hinner0 : inner ℂ (effUserChannel ch v m) z = 0 := inner_eq_zero_symm.mp hquad
      change z = _ at hz_eq; rw [hz_eq, inner_smul_right] at hinner0
      rw [(mul_eq_zero.mp hinner0).resolve_right
        (inner_effUserChannel_eigenvectorBasis_ne_zero ch hnonorth hpos m), zero_smul] at hz_eq
      exact hz_eq
  simpa [z] using congrArg (fun u : EuclideanSpace ℂ (Fin Nt) ↦ u.ofLp i) hz0

private lemma rank_smul_outerVec_le {n : ℕ} (c : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    (c • outerVec u).rank ≤ 1 := by
  rw [show c • outerVec u = (c : ℂ) • outerVec u by ext a b; simp [Complex.real_smul]]
  by_cases h0 : (c : ℂ) = 0
  · rw [h0, zero_smul, Matrix.rank_zero]; omega
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)]
    exact rank_outerVec_le u

/-- Case 2 KKT rank theorem: when at least one communication multiplier `lam m` is strictly
positive, `Z = 0`, `C` is positive definite, `rank (B k) = Nt - 1`, and `rank (W k) = 1`. -/
theorem caseI_case2_kkt_rank {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    {lam : Fin K → ℝ} {μ : ℝ} (hkkt : IsCaseISDRKKT ch v W Z lam μ)
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v) (hm : ∃ m : Fin K, 0 < lam m) :
    Z = 0 ∧ (caseIDualCMat ch v lam μ).PosDef ∧
      (∀ k : Fin K, (caseIDualBMat ch v lam μ k).rank = Nt - 1) ∧
      (∀ k : Fin K, (W k).rank = 1) := by
  rcases isCaseISDRKKT_iff.mp hkkt with ⟨hfeas, _, hdual, _, _, hCZ, hBW, _, _⟩
  rcases isCaseISDRFeasible_iff.mp hfeas with ⟨_, hW_psd, hZ_psd, hcomm, _⟩
  have hZ0 := caseI_case2_zero_of_C_mul_eq_zero ch hwp hdual hsimple hnonorth hm hZ_psd hCZ
  have hC_pd : (caseIDualCMat ch v lam μ).PosDef := by
    rw [hdual.2.2.1.posDef_iff_mulVec_injective]
    refine (injective_iff_map_eq_zero (caseIDualCMat ch v lam μ).mulVecLin).mpr fun x hx ↦ ?_
    let u : EuclideanSpace ℂ (Fin Nt) := WithLp.toLp 2 x
    have hu0 := caseI_case2_zero_of_C_mul_eq_zero ch hwp hdual hsimple hnonorth hm
      (outerVec_posSemidef u) <| by
      ext i j; rw [show (caseIDualCMat ch v lam μ * outerVec u) i j =
          (caseIDualCMat ch v lam μ *ᵥ x) i * star (x j) by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [outerVec_apply]; ring,
        show caseIDualCMat ch v lam μ *ᵥ x = 0 from hx, Pi.zero_apply, zero_mul,
        Matrix.zero_apply]
    have htr : ‖u‖ ^ 2 = 0 := by
      rw [← outerVec_trace_re u, hu0, Matrix.trace_zero, Complex.zero_re]
    exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp htr))
  have hB_ge (k : Fin K) : Nt - 1 ≤ (caseIDualBMat ch v lam μ k).rank := by
    have hle_sum : caseIDualCMat ch v lam μ = caseIDualBMat ch v lam μ k +
        ((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k) := by
      rw [caseIDualBMat_eq_sub, sub_add_cancel]
    have hC_rank : (caseIDualCMat ch v lam μ).rank = Nt := by
      simpa using Matrix.rank_of_isUnit _ hC_pd.isUnit
    have := hle_sum ▸ Matrix.rank_add_le (caseIDualBMat ch v lam μ k)
      (((1 / ch.commSinrMin k + 1) * lam k) • outerVec (effUserChannel ch v k))
    have := rank_smul_outerVec_le ((1 / ch.commSinrMin k + 1) * lam k) (effUserChannel ch v k)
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
    have hnonneg : 0 ≤ (star (effUserChannel ch v k).ofLp ⬝ᵥ ((∑ i : Fin K, W i) + Z) *ᵥ
        (effUserChannel ch v k).ofLp).re := ((Matrix.posSemidef_sum Finset.univ fun i _ ↦
      hW_psd i).add hZ_psd).re_dotProduct_nonneg (effUserChannel ch v k).ofLp
    rw [hWk0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, mul_zero] at hk
    linarith [(IrsRadcomChannels.isWellPosed_iff.mp hwp).1]
  have hBW_le (k : Fin K) : (caseIDualBMat ch v lam μ k).rank + (W k).rank ≤ Nt := by
    simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero (hBW k)
  exact ⟨hZ0, hC_pd, fun k ↦ by have := hB_ge k; have := hW_ge k; have := hBW_le k; omega,
    fun k ↦ by have := hB_ge k; have := hW_ge k; have := hBW_le k; omega⟩

private lemma caseI_case1_collinear {K L M Nt Nr : ℕ} [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {W : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ} {Z : Matrix (Fin Nt) (Fin Nt) ℂ}
    {lam : Fin K → ℝ} {μ : ℝ} (hkkt : IsCaseISDRKKT ch v W Z lam μ)
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hlam0 : ∀ k : Fin K, lam k = 0) :
    ∃ (j₀ : Fin Nt) (p : Fin K → ℝ) (q : ℝ),
      0 < (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).eigenvalues j₀ ∧
      (∀ k : Fin K, 0 ≤ p k) ∧ 0 ≤ q ∧ (∀ k : Fin K, W k = p k • outerVec
        ((Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).eigenvectorBasis j₀)) ∧
      Z = q • outerVec
        ((Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).eigenvectorBasis j₀) := by
  rcases isCaseISDRKKT_iff.mp hkkt with ⟨hW_feas, _, _, _, _, hCZ, hBW, _, _⟩
  rcases isCaseISDRFeasible_iff.mp hW_feas with ⟨_, hW_psd, hZ_psd, hcomm, _⟩
  rw [show caseIDualCMat ch v lam μ = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
    μ • (ch.targetMatrixᴴ * ch.targetMatrix) by rw [caseIDualCMat_def]; simp [hlam0]] at hCZ
  simp_rw [show ∀ k : Fin K, caseIDualBMat ch v lam μ k = (1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
    μ • (ch.targetMatrixᴴ * ch.targetMatrix) from fun k ↦ by rw [caseIDualBMat_def]; simp [hlam0]]
    at hBW
  let hAA := Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix
  have hAA_psd := Matrix.posSemidef_conjTranspose_mul_self ch.targetMatrix
  have he : ∃ j₀ : Fin Nt, 1 - μ * hAA.eigenvalues j₀ = 0 := by
    by_contra hne; push Not at hne
    have hcol0 {S : Matrix (Fin Nt) (Fin Nt) ℂ} (hS : ((1 : Matrix (Fin Nt) (Fin Nt) ℂ) -
        μ • (ch.targetMatrixᴴ * ch.targetMatrix)) * S = 0) : S = 0 := by
      ext i l; simpa using congrArg (fun u : EuclideanSpace ℂ (Fin Nt) ↦ u.ofLp i)
        (eq_zero_of_one_sub_smul_mulVec_eq_zero_of_ne hAA hne
          (mulVec_col_eq_zero_of_mul_eq_zero hS l))
    have hk0 := hcomm 0
    rw [hcol0 (hBW 0), hcol0 hCZ, Finset.sum_eq_zero (fun i _ ↦ hcol0 (hBW i)),
      zero_add, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, zero_add, mul_zero] at hk0
    linarith [(IrsRadcomChannels.isWellPosed_iff.mp hwp).1]
  obtain ⟨j₀, hj₀⟩ := he
  have hj_pos : 0 < hAA.eigenvalues j₀ := by
    have hir : μ * hAA.eigenvalues j₀ = 1 := by linarith
    exact lt_of_le_of_ne (hAA_psd.eigenvalues_nonneg j₀) fun h ↦ by simp [← h] at hir
  obtain ⟨q, hq0, hZq⟩ := posSemidef_eq_smul_outerVec_of_one_sub_smul_mul_eq_zero
    hAA hAA_psd hsimple hj₀ hZ_psd hCZ
  choose p hp0 hWp using fun k : Fin K ↦ posSemidef_eq_smul_outerVec_of_one_sub_smul_mul_eq_zero
    hAA hAA_psd hsimple hj₀ (hW_psd k) (hBW k)
  exact ⟨j₀, p, q, hj_pos, hp0, hq0, hWp, hZq⟩

/-- Fixed-`v` zero-radar existence: under simple positive eigenvalues of `Aᴴ A` and
non-orthogonality, every feasible fixed-`v` instance of `(P1_without)` admits an optimal solution
with zero dedicated radar beamformers `wr = 0` achieving the global minimum transmit power over
all feasible `(wc', wr')`. -/
theorem caseI_theorem1_existence {K L M Nt Nr : ℕ} [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v)
    (hfeas : ∃ wc₀ wr₀, IsCaseIFeasible ch v wc₀ wr₀) :
    ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt), IsCaseIFeasibleNoRadar ch v wc ∧
      ∀ wc' wr', IsCaseIFeasible ch v wc' wr' → totalTxPower wc 0 ≤ totalTxPower wc' wr' := by
  obtain ⟨wc₀, wr₀, hwc₀⟩ := hfeas
  obtain ⟨hSDR₀, _⟩ := caseISDR_of_isCaseIFeasible ch hwp hwc₀
  obtain ⟨W, Z, lam, μ, hkkt⟩ := exists_caseISDR_kkt ch hwp ⟨_, _, hSDR₀⟩
  rcases isCaseISDRKKT_iff.mp hkkt with ⟨hW_feas, hW_opt, hdual, _, _, _, _, _, _⟩
  have hSDR_recover (W' : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ)
      (hW' : IsCaseISDRFeasible ch v W' 0) (hrank : ∀ k, (W' k).rank ≤ 1)
      (heq : sdrObjective W' 0 = sdrObjective W Z) :
      ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt), IsCaseIFeasibleNoRadar ch v wc ∧
        ∀ wc' wr', IsCaseIFeasible ch v wc' wr' → totalTxPower wc 0 ≤ totalTxPower wc' wr' := by
    obtain ⟨wc, hwc_nr, hpow⟩ := caseI_sdr_rankOne_recovery ch hwp hW' hrank
    refine ⟨wc, hwc_nr, fun wc' wr' hfeas' ↦ ?_⟩
    obtain ⟨hSDR', hobj'⟩ := caseISDR_of_isCaseIFeasible ch hwp hfeas'
    rw [hpow, heq, ← hobj']; exact hW_opt _ _ hSDR'
  by_cases hCase2 : ∃ m : Fin K, 0 < lam m
  · obtain ⟨hZ0, _, _, hW_rank⟩ := caseI_case2_kkt_rank ch hwp hkkt hsimple hnonorth hCase2
    subst hZ0; exact hSDR_recover W hW_feas (fun k ↦ (hW_rank k).le) rfl
  · push Not at hCase2
    have hlam0 : ∀ k : Fin K, lam k = 0 := fun k ↦ le_antisymm (hCase2 k) (hdual.1 k)
    obtain ⟨j₀, p, q, _, _, _, hWp, hZq⟩ := caseI_case1_collinear ch hwp hkkt hsimple hlam0
    rcases isCaseISDRFeasible_iff.mp hW_feas with ⟨hv, hW_psd, hZ_psd, hcomm, hrad⟩
    let W' : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ := fun k ↦ if k = 0 then W 0 + Z else W k
    have hsum' : (∑ i : Fin K, W' i) + 0 = (∑ i : Fin K, W i) + Z := by
      rw [add_zero, ← Finset.add_sum_erase Finset.univ W' (Finset.mem_univ 0),
        ← Finset.add_sum_erase Finset.univ W (Finset.mem_univ 0),
        Finset.sum_congr rfl (g := W) fun i hi ↦ by simp [W', Finset.ne_of_mem_erase hi],
        show W' 0 = W 0 + Z by simp [W']]; abel
    have hW'_feas : IsCaseISDRFeasible ch v W' 0 := by
      refine isCaseISDRFeasible_iff.mpr ⟨hv, fun k ↦ ?_, Matrix.PosSemidef.zero, fun k ↦ ?_,
        hsum'.symm ▸ hrad⟩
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
      · rw [hWp 0, hZq, ← add_smul]; exact rank_smul_outerVec_le _ _
      · rw [hWp k]; exact rank_smul_outerVec_le _ _
    have hobj' : sdrObjective W' 0 = sdrObjective W Z := by
      simp only [sdrObjective_def, Matrix.trace_zero, Complex.zero_re, add_zero]
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (W' k).trace.re) (Finset.mem_univ 0),
        ← Finset.add_sum_erase Finset.univ (fun k ↦ (W k).trace.re) (Finset.mem_univ 0),
        Finset.sum_congr rfl (g := fun k ↦ (W k).trace.re)
          fun i hi ↦ by simp [W', Finset.ne_of_mem_erase hi],
        show W' 0 = W 0 + Z by simp [W'], Matrix.trace_add, Complex.add_re]; ring
    exact hSDR_recover W' hW'_feas hW'_rank hobj'

/-- Joint `(v, wc, wr)` zero-radar existence: any globally optimal tuple `(v, wc₀, wr₀)` of
`(P1_without)` can be replaced at the same `v` by an optimal solution `(wc, 0)` with zero
dedicated radar beamformers `wr = 0`. -/
theorem caseI_theorem1_joint_existence {K L M Nt Nr : ℕ} [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {wc₀ : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr₀ : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v)
    (hopt : IsCaseIFeasible ch v wc₀ wr₀ ∧
      ∀ v' wc' wr', IsCaseIFeasible ch v' wc' wr' → totalTxPower wc₀ wr₀ ≤ totalTxPower wc' wr') :
    ∃ wc : Fin K → EuclideanSpace ℂ (Fin Nt), IsCaseIFeasibleNoRadar ch v wc ∧
      ∀ v' wc' wr', IsCaseIFeasible ch v' wc' wr' → totalTxPower wc 0 ≤ totalTxPower wc' wr' := by
  obtain ⟨wc, hwc_nr, hwc_le⟩ := caseI_theorem1_existence ch hwp hsimple hnonorth ⟨_, _, hopt.1⟩
  exact ⟨wc, hwc_nr, fun v' wc' wr' hfeas' ↦
    (hwc_le wc₀ wr₀ hopt.1).trans (hopt.2 v' wc' wr' hfeas')⟩

/-- Sharp uniqueness of zero radar beamformers: under the additional condition
`1 ≤ ∑ k, r_{k,th} / (1 + r_{k,th})`, dual Case 1 cannot occur, so every fixed-`v` optimal
solution `(wc, wr)` of `(P1_without)` satisfies `wr = 0`. -/
theorem caseI_theorem1_unique {K L M Nt Nr : ℕ} [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v)
    (hsum : 1 ≤ ∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k))
    (hopt : IsCaseIFeasible ch v wc wr ∧
      ∀ wc' wr', IsCaseIFeasible ch v wc' wr' → totalTxPower wc wr ≤ totalTxPower wc' wr') :
    ∀ i : Fin Nt, wr i = 0 := by
  let W_lift : Fin K → Matrix (Fin Nt) (Fin Nt) ℂ := fun k ↦ outerVec (wc k)
  let Z_lift : Matrix (Fin Nt) (Fin Nt) ℂ := ∑ i : Fin Nt, outerVec (wr i)
  obtain ⟨hSDR_lift, hobj_lift⟩ := caseISDR_of_isCaseIFeasible ch hwp hopt.1
  obtain ⟨W, Z, lam, μ, hkkt⟩ := exists_caseISDR_kkt ch hwp ⟨W_lift, Z_lift, hSDR_lift⟩
  rcases isCaseISDRKKT_iff.mp hkkt with ⟨hW_feas, hW_opt, hdual, _, hgap, _, _, _, _⟩
  have hCase2 : ∃ m : Fin K, 0 < lam m := by
    by_contra hnot; push Not at hnot
    obtain ⟨j₀, p, q, hj_pos, hp0, hq0, hWp, hZq⟩ :=
      caseI_case1_collinear ch hwp hkkt hsimple fun k ↦ le_antisymm (hnot k) (hdual.1 k)
    obtain ⟨_, _, _, hcomm, _⟩ := isCaseISDRFeasible_iff.mp hW_feas
    let b₀ := (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix).eigenvectorBasis j₀
    let P : ℝ := (∑ i : Fin K, p i) + q
    have hP0 : 0 ≤ P := add_nonneg (Finset.sum_nonneg fun i _ ↦ hp0 i) hq0
    have hlt_k (k : Fin K) : ch.commSinrMin k / (1 + ch.commSinrMin k) * P < p k := by
      have hg_pos : 0 < ‖inner ℂ (effUserChannel ch v k) b₀‖ ^ 2 := sq_pos_of_pos
        (norm_pos_iff.mpr (inner_effUserChannel_eigenvectorBasis_ne_zero ch hnonorth hj_pos k))
      have hq (c : ℝ) : (star (effUserChannel ch v k).ofLp ⬝ᵥ (c • outerVec b₀) *ᵥ
          (effUserChannel ch v k).ofLp).re = c * ‖inner ℂ (effUserChannel ch v k) b₀‖ ^ 2 := by
        rw [← hermTraceInner_outerVec, Matrix.hermTraceInner_smul_right, hermTraceInner_outerVec,
          outerVec_quadForm_re]
      have hk := hcomm k
      rw [show (∑ i : Fin K, W i) + Z = P • outerVec b₀ by
        simp_rw [hWp]; rw [hZq, ← Finset.sum_smul, ← add_smul], hWp k, hq P, hq (p k)] at hk
      have hpg : P < (1 / ch.commSinrMin k + 1) * p k := lt_of_mul_lt_mul_right
        (by linarith [(IrsRadcomChannels.isWellPosed_iff.mp hwp).1]) hg_pos.le
      have hrk := (IrsRadcomChannels.isWellPosed_iff.mp hwp).2.1 k
      have hmul := mul_lt_mul_of_pos_left hpg
        (div_pos hrk (by linarith : 0 < 1 + ch.commSinrMin k))
      rwa [← mul_assoc, show ch.commSinrMin k / (1 + ch.commSinrMin k) *
        (1 / ch.commSinrMin k + 1) = 1 by field_simp, one_mul] at hmul
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin K)).Nonempty) fun k _ ↦ hlt_k k
    rw [← Finset.sum_mul] at hsum_lt
    linarith [show P ≤ (∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k)) * P by
      simpa using mul_le_mul_of_nonneg_right hsum hP0,
      le_add_of_nonneg_right (a := ∑ i : Fin K, p i) hq0]
  obtain ⟨hZ0, hC_pd, _, hW_rank⟩ := caseI_case2_kkt_rank ch hwp hkkt hsimple hnonorth hCase2
  obtain ⟨wc_star, hwc_star, hpow_star⟩ :=
    caseI_sdr_rankOne_recovery ch hwp (hZ0 ▸ hW_feas) fun k ↦ (hW_rank k).le
  have hobj_eq : sdrObjective W_lift Z_lift = sdrObjective W Z := le_antisymm
    (by rw [hobj_lift, hZ0, ← hpow_star]
        exact hopt.2 wc_star 0 (isCaseIFeasibleNoRadar_iff.mp hwc_star))
    (hW_opt W_lift Z_lift hSDR_lift)
  have hZ_lift_psd := Matrix.posSemidef_sum Finset.univ fun i _ ↦ outerVec_posSemidef (wr i)
  have hCZ_lift : caseIDualCMat ch v lam μ * Z_lift = 0 := by
    refine (hdual.2.2.1.hermTraceInner_eq_zero_iff_mul_eq_zero hZ_lift_psd).mp ?_
    have hLag := caseISDRLagrangian_eq_hermTraceInner ch v W_lift Z_lift lam μ
    rw [caseISDRLagrangian_def, hobj_eq, ← hgap] at hLag
    obtain ⟨_, _, _, hcomm_l, hrad_l⟩ := isCaseISDRFeasible_iff.mp hSDR_lift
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

/-- Joint `(v, wc, wr)` uniqueness of zero radar beamformers under
`1 ≤ ∑ k, r_{k,th} / (1 + r_{k,th})`: every jointly optimal tuple `(v, wc, wr)` of `(P1_without)`
satisfies `wr = 0`. -/
theorem caseI_theorem1_joint_unique {K L M Nt Nr : ℕ} [NeZero K]
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed) {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)}
    (hsimple : HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix))
    (hnonorth : NonOrthogonalToPosEigenvectors ch v)
    (hsum : 1 ≤ ∑ k : Fin K, ch.commSinrMin k / (1 + ch.commSinrMin k))
    (hopt : IsCaseIFeasible ch v wc wr ∧
      ∀ v' wc' wr', IsCaseIFeasible ch v' wc' wr' → totalTxPower wc wr ≤ totalTxPower wc' wr') :
    ∀ i : Fin Nt, wr i = 0 :=
  caseI_theorem1_unique ch hwp hsimple hnonorth hsum ⟨hopt.1, fun wc' wr' h ↦ hopt.2 v wc' wr' h⟩

/-! ### Explicit counterexamples to Case 1 vacuity and universal uniqueness -/

private noncomputable def ceChannel : IrsRadcomChannels 1 2 1 2 2 where
  directUserChannel := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
  irsUserChannel := fun _ ↦ 0
  bsIrsTxChannel := 0
  irsBsRxChannel := 0
  targetMatrix := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (20 : ℂ) else 2)
  targetSteer := fun _ ↦ 0
  noiseVar := 1
  commSinrMin := fun _ ↦ 1
  radarSinrMin := 40000
  crossCorrBound := 0

private lemma ceChannel_isWellPosed : ceChannel.IsWellPosed := by
  rw [IrsRadcomChannels.isWellPosed_iff]
  refine ⟨?_, fun _ ↦ ?_, ?_, ?_⟩ <;> norm_num [ceChannel]

private lemma ceChannel_AA_eq :
    ceChannel.targetMatrixᴴ * ceChannel.targetMatrix =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (400 : ℂ) else 4) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ceChannel, Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num

private lemma ceChannel_hasSimplePosEigenvalues :
    HasSimplePosEigenvalues (ceChannel.targetMatrixᴴ * ceChannel.targetMatrix)
      (Matrix.isHermitian_conjTranspose_mul_self ceChannel.targetMatrix) := by
  let hM := Matrix.isHermitian_conjTranspose_mul_self ceChannel.targetMatrix
  intro i j _ hij; by_contra hne
  have h01 : hM.eigenvalues 0 = hM.eigenvalues 1 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | exact hij | exact hij.symm
  have hcp : (ceChannel.targetMatrixᴴ * ceChannel.targetMatrix).charpoly =
      (Polynomial.X - Polynomial.C (400 : ℂ)) * (Polynomial.X - Polynomial.C (4 : ℂ)) := by
    rw [ceChannel_AA_eq, Matrix.charpoly_diagonal, Fin.prod_univ_two]; norm_num
  have hroots : Multiset.map (RCLike.ofReal ∘ hM.eigenvalues) Finset.univ.val =
      {(400 : ℂ), 4} := by
    rw [← hM.roots_charpoly_eq_eigenvalues, hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  rw [show (Finset.univ : Finset (Fin 2)).val = {0, 1} by decide, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Function.comp_apply, Function.comp_apply,
    h01] at hroots
  have hnodup : Multiset.Nodup ({(400 : ℂ), 4} : Multiset ℂ) := by
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]; exact ⟨by simp, Multiset.nodup_singleton _⟩
  rw [← hroots, Multiset.nodup_cons] at hnodup; exact hnodup.1 (Multiset.mem_singleton_self _)

private lemma ceChannel_nonOrthogonal (v : Fin 1 → ℂ) :
    NonOrthogonalToPosEigenvectors ceChannel v := by
  intro k e he ⟨π, _, hAe⟩
  have hAe0 : (400 : ℂ) * e 0 = (π : ℂ) * e 0 := by
    simpa [ceChannel_AA_eq, Matrix.mulVec_diagonal] using congrFun hAe 0
  have hAe1 : (4 : ℂ) * e 1 = (π : ℂ) * e 1 := by
    simpa [ceChannel_AA_eq, Matrix.mulVec_diagonal] using congrFun hAe 1
  have hch (n : Fin 2) : effUserChannel ceChannel v k n = 1 := by
    simp [effUserChannel_apply, ceChannel]
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, hch]
  by_cases he0 : e 0 = 0
  · simp [he0, show e 1 ≠ 0 from
      fun h1 ↦ he (PiLp.ext fun i ↦ by fin_cases i <;> simp [he0, h1])]
  · rw [mul_right_cancel₀ he0 hAe0.symm] at hAe1
    simp [he0, show e 1 = 0 by linear_combination -hAe1 / 396]

private noncomputable def ceV : Fin 1 → ℂ := fun _ ↦ 1
private noncomputable def ceWc : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (8 : ℂ) else 0)
private noncomputable def ceWr : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun j ↦ if j = 0 then WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (6 : ℂ) else 0) else 0

private lemma ce_power : totalTxPower ceWc ceWr = 100 := by
  simp [totalTxPower_def, EuclideanSpace.norm_sq_eq, ceWc, ceWr, Fin.sum_univ_two]; norm_num

private lemma ce_feasible : IsCaseIFeasible ceChannel ceV ceWc ceWr := by
  rw [isCaseIFeasible_iff]
  refine ⟨isUnitModulus_iff.mpr fun _ ↦ by simp [ceV], fun k ↦ ?_, ?_⟩
  · obtain rfl := Fin.eq_zero k
    have hc : inner ℂ (effUserChannel ceChannel ceV 0) (ceWc 0) = 8 := by
      simp [PiLp.inner_apply, RCLike.inner_apply, effUserChannel_apply, ceChannel, ceWc]
    have hr0 : inner ℂ (effUserChannel ceChannel ceV 0) (ceWr 0) = 6 := by
      simp [PiLp.inner_apply, RCLike.inner_apply, effUserChannel_apply, ceChannel, ceWr]
    rw [commSinr_def, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, zero_add, Fin.sum_univ_two, hc, hr0,
      show inner ℂ (effUserChannel ceChannel ceV 0) (ceWr 1) = 0 by simp [ceWr]]
    simp [ceChannel]; norm_num
  · have hcov : txCovariance ceWc ceWr =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (100 : ℂ) else 0) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [txCovariance_def, ceWc, ceWr, outerVec_apply, Fin.sum_univ_two]; norm_num
    rw [← hermTraceInner_conjTranspose_mul_self, ceChannel_AA_eq, hcov, Matrix.hermTraceInner_def,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [ceChannel]; norm_num

private lemma ce_sdr_lower_bound {v : Fin 1 → ℂ} {W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ}
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hfeas : IsCaseISDRFeasible ceChannel v W Z) :
    100 ≤ sdrObjective W Z := by
  obtain ⟨_, hW_psd, hZ_psd, _, hrad⟩ := isCaseISDRFeasible_iff.mp hfeas
  let R := (∑ i : Fin 1, W i) + Z
  have hR_psd := (Matrix.posSemidef_sum Finset.univ fun i _ ↦ hW_psd i).add hZ_psd
  rw [← hermTraceInner_conjTranspose_mul_self, ceChannel_AA_eq, Matrix.hermTraceInner_def] at hrad
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, ite_mul, zero_mul] at hrad
  have hrad' : 40000 ≤ 400 * (R 0 0).re + 4 * (R 1 1).re := by simpa [ceChannel, R] using hrad
  have hobj : sdrObjective W Z = (R 0 0).re + (R 1 1).re := by
    simp [sdrObjective_def, R, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring
  have h0 : 0 ≤ (R 0 0).re := (RCLike.nonneg_iff.mp (hR_psd.diag_nonneg (i := 0))).1
  have h1 : 0 ≤ (R 1 1).re := (RCLike.nonneg_iff.mp (hR_psd.diag_nonneg (i := 1))).1
  linarith

/-- Explicit `K = 1, Nt = 2, Nr = 2` counterexample showing that dual Case 1 (`∀ k, lam k = 0`)
can occur even when `ch.IsWellPosed`, `Aᴴ A` has simple positive eigenvalues, and user channels
are non-orthogonal to every positive eigenvector. -/
theorem caseI_appendixA_case1_counterexample :
    ∃ (K L M Nt Nr : ℕ) (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ),
      ch.IsWellPosed ∧ isUnitModulus v ∧
      HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
        (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix) ∧
      NonOrthogonalToPosEigenvectors ch v ∧ (∃ W₀ Z₀, IsCaseISDRFeasible ch v W₀ Z₀) ∧
      (∀ W Z lam μ, IsCaseISDRKKT ch v W Z lam μ → ∀ k : Fin K, lam k = 0) := by
  obtain ⟨hSDR₀, hobj₀⟩ := caseISDR_of_isCaseIFeasible ceChannel ceChannel_isWellPosed ce_feasible
  refine ⟨1, 2, 1, 2, 2, ceChannel, ceV, ceChannel_isWellPosed,
    isUnitModulus_iff.mpr fun _ ↦ by simp [ceV], ceChannel_hasSimplePosEigenvalues,
    ceChannel_nonOrthogonal ceV, ⟨_, _, hSDR₀⟩, fun W Z lam μ hkkt k ↦ ?_⟩
  obtain rfl := Fin.eq_zero k
  rcases isCaseISDRKKT_iff.mp hkkt with ⟨hW_feas, hW_opt, hdual, _, hgap, _, _, _, _⟩
  have hobj_eq : sdrObjective W Z = 100 := le_antisymm
    (by rw [← ce_power, ← hobj₀]; exact hW_opt _ _ hSDR₀) (ce_sdr_lower_bound hW_feas)
  have hgap' : lam 0 + 40000 * μ = 100 := by
    rw [caseISDRDualObjective_def] at hgap; simp [ceChannel] at hgap; linarith
  have hB0 : 0 ≤ (caseIDualBMat ceChannel ceV lam μ 0 0 0).re :=
    (RCLike.nonneg_iff.mp ((hdual.2.2.2 0).diag_nonneg (i := 0))).1
  rw [caseIDualBMat_def, Finset.sum_eq_zero (fun i hi ↦ absurd (Fin.eq_zero i)
      (Finset.ne_of_mem_erase hi)), add_zero, ceChannel_AA_eq] at hB0
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Complex.real_smul,
    Matrix.diagonal_apply, ↓reduceIte] at hB0
  have hB0' : 0 ≤ 1 - lam 0 - μ * 400 := by
    simpa [ceChannel, outerVec_apply, effUserChannel_apply] using hB0
  linarith [hdual.1 0]

/-- Explicit `K = 1, Nt = 2, Nr = 2` counterexample showing that when
`∑ k, r_{k,th} / (1 + r_{k,th}) < 1`, a jointly optimal solution `(v, wc, wr)` of `(P1_without)`
can have a nonzero dedicated radar beamformer `wr 0 ≠ 0`. -/
theorem caseI_theorem1_counterexample :
    ∃ (K L M Nt Nr : ℕ) (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
      (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)),
      ch.IsWellPosed ∧ HasSimplePosEigenvalues (ch.targetMatrixᴴ * ch.targetMatrix)
        (Matrix.isHermitian_conjTranspose_mul_self ch.targetMatrix) ∧
      (∀ v', isUnitModulus v' → NonOrthogonalToPosEigenvectors ch v') ∧
      IsCaseIFeasible ch v wc wr ∧
      (∀ v' wc' wr', IsCaseIFeasible ch v' wc' wr' → totalTxPower wc wr ≤ totalTxPower wc' wr') ∧
      ∃ i : Fin Nt, wr i ≠ 0 := by
  refine ⟨1, 2, 1, 2, 2, ceChannel, ceV, ceWc, ceWr, ceChannel_isWellPosed,
    ceChannel_hasSimplePosEigenvalues, fun v' _ ↦ ceChannel_nonOrthogonal v', ce_feasible,
    fun v' wc' wr' hfeas' ↦ ?_, ⟨0, fun h0 ↦ ?_⟩⟩
  · obtain ⟨hSDR', hobj'⟩ := caseISDR_of_isCaseIFeasible ceChannel ceChannel_isWellPosed hfeas'
    rw [ce_power, ← hobj']; exact ce_sdr_lower_bound hSDR'
  · have h0' := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0; simp [ceWr] at h0'

end Papers.arxiv_2203_14532

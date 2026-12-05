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

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef

/-!
# IRS-Aided Radar-Communication System Model and Optimization Formulations

Formalizes the physical channel setup, ULA steering vectors, transmit covariance matrices,
communication SINR, radar SINR, cross-correlation pattern metric, and Problems `(P1)` and
`(P1_without)` from Section II and Section III of Hua et al., *Joint Active and Passive Beamforming
Design for IRS-Aided Radar-Communication* (`arXiv:2203.14532v1`).

## Main declarations

- `ulaSteeringVec`, `targetResponseMatrix`: uniform linear array steering vectors and MIMO target
  echo response matrix (`ISACV4.tex:184,200`).
- `IrsRadcomChannels`: physical downlink/uplink channels, radar target parameters, noise power,
  and QoS/cross-correlation thresholds (`ISACV4.tex:163-219`).
- `irsMatrix`, `isUnitModulus`, `effUserChannel`, `irsInterferenceMatrix`, `txCovariance`,
  `totalTxPower`: IRS reflection matrix, effective cascaded user channels, IRS interference matrix,
  and transmit covariance (`ISACV4.tex:172-200`).
- `commSinr`, `radarSinr`, `radarSinrNoIntf`, `crossCorrPenalty`: communication SINR
  (`\eqref{P1_const1}`), exact radar SINR (`\eqref{radarsinr}`), interference-free Case I radar
  SINR (`ISACV4.tex:237`), and cross-correlation penalty (`\eqref{P1_const3}`).
- `IsCaseIIFeasible`, `IsCaseIFeasible`, `IsCaseIFeasibleNoRadar`, `IsCaseIINoCrossCorrFeasible`:
  feasibility predicates for `(P1)`, `(P1_without)`, `(P1_without)` with zero radar beams, and
  `(P1)` without cross-correlation (`ISACV4.tex:205-245,339`).

## Source correspondence

- `ISACV4.tex:153-181`: `txCovariance`, `irsMatrix`, `isUnitModulus`, `effUserChannel`, `commSinr`.
- `ISACV4.tex:183-201`: `ulaSteeringVec`, `targetResponseMatrix`, `irsInterferenceMatrix`,
  `radarSinr`.
- `ISACV4.tex:205-219` (`\eqref{P1}`): `IsCaseIIFeasible`.
- `ISACV4.tex:235-245` (`\eqref{P1_without}`): `radarSinrNoIntf`, `IsCaseIFeasible`,
  `radarSinr_eq_radarSinrNoIntf_of_zero`.

## Formalization Notes

None in the system model and problem formulations of Section II.
-/

public section

namespace Papers.arxiv_2203_14532

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Uniform Linear Array Steering Vectors and Outer Products -/

/-- Rank-one Hermitian outer product `u u^H` of `u : EuclideanSpace ℂ (Fin n)`. -/
def outerVec {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec u.ofLp (star u.ofLp)

lemma outerVec_def {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    outerVec u = Matrix.vecMulVec u.ofLp (star u.ofLp) := by rfl

@[simp, grind =] lemma outerVec_apply {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    outerVec u i j = u i * star (u j) := by rfl

@[simp] lemma outerVec_zero {n : ℕ} : outerVec (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  ext i j; simp

theorem outerVec_isHermitian {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    (outerVec u).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

theorem outerVec_posSemidef {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    (outerVec u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u.ofLp

@[simp] theorem outerVec_trace_re {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) :
    (outerVec u).trace.re = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [outerVec, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

@[simp] theorem outerVec_quadForm_re {n : ℕ} (h u : EuclideanSpace ℂ (Fin n)) :
    (star h.ofLp ⬝ᵥ (outerVec u) *ᵥ h.ofLp).re = ‖inner ℂ h u‖ ^ 2 := by
  have hmul : star h.ofLp ⬝ᵥ (outerVec u) *ᵥ h.ofLp =
      inner ℂ h u * star (inner ℂ h u) := by
    simp only [outerVec, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Finset.mul_sum, Finset.sum_mul, RCLike.star_def,
      map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmul, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

@[simp] theorem hermTraceInner_outerVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (h : EuclideanSpace ℂ (Fin n)) :
    Matrix.hermTraceInner (outerVec h) X = (star h.ofLp ⬝ᵥ X *ᵥ h.ofLp).re := by
  rw [Matrix.hermTraceInner_def]; congr 1
  simp only [outerVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem rank_outerVec_le {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) : (outerVec u).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le u.ofLp (star u.ofLp)

theorem rank_outerVec_eq_one {n : ℕ} {u : EuclideanSpace ℂ (Fin n)} (hu : u ≠ 0) :
    (outerVec u).rank = 1 := by
  refine le_antisymm (rank_outerVec_le u) ?_
  by_contra h0
  have hzero : (outerVec u).rank = 0 := by omega
  have htr : (outerVec u).trace.re = 0 := by
    have hdiag : outerVec u = 0 := by
      classical
      have hcard := (outerVec_isHermitian u).rank_eq_card_non_zero_eigs
      rw [hzero] at hcard
      have heig : (outerVec_isHermitian u).eigenvalues = 0 := by
        ext i; by_contra hi
        have hpos : 0 < Fintype.card {j // (outerVec_isHermitian u).eigenvalues j ≠ 0} :=
          Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        omega
      rw [Matrix.IsHermitian.eigenvalues_eq_zero_iff] at heig
      exact heig
    simp [hdiag]
  rw [outerVec_trace_re] at htr
  exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp htr))

/-- Uniform linear array (ULA) steering vector $\mathbf{a}(\theta) \in \mathbb{C}^N$ with
entries $\exp(j 2\pi d (n - 1) \sin\theta / \lambda)$ (`ISACV4.tex:184`). -/
noncomputable def ulaSteeringVec (N : ℕ) (d lam θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    Complex.exp (Complex.I * ((2 * Real.pi * d * (i : ℝ) * Real.sin θ / lam : ℝ) : ℂ))

lemma ulaSteeringVec_def (N : ℕ) (d lam θ : ℝ) :
    ulaSteeringVec N d lam θ = WithLp.toLp 2 fun i : Fin N ↦
      Complex.exp (Complex.I * ((2 * Real.pi * d * (i : ℝ) * Real.sin θ / lam : ℝ) : ℂ)) := by
  rfl

@[simp, grind =] lemma ulaSteeringVec_apply (N : ℕ) (d lam θ : ℝ) (i : Fin N) :
    ulaSteeringVec N d lam θ i =
      Complex.exp (Complex.I * ((2 * Real.pi * d * (i : ℝ) * Real.sin θ / lam : ℝ) : ℂ)) := by
  rfl

theorem norm_ulaSteeringVec_apply (N : ℕ) (d lam θ : ℝ) (i : Fin N) :
    ‖ulaSteeringVec N d lam θ i‖ = 1 := by
  rw [ulaSteeringVec_apply, mul_comm Complex.I _]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem norm_sq_ulaSteeringVec (N : ℕ) (d lam θ : ℝ) :
    ‖ulaSteeringVec N d lam θ‖ ^ 2 = (N : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_ulaSteeringVec_apply, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]

/-- Radar target echo response matrix $\mathbf{A} = \sum_{l=1}^L \beta_l \mathbf{a}_r(\theta_l)
\mathbf{a}_t^H(\theta_l) \in \mathbb{C}^{N_r \times N_t}$ (`ISACV4.tex:200`). -/
def targetResponseMatrix {L Nt Nr : ℕ} (β : Fin L → ℂ)
    (ar : Fin L → EuclideanSpace ℂ (Fin Nr))
    (atVec : Fin L → EuclideanSpace ℂ (Fin Nt)) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  ∑ l : Fin L, β l • Matrix.vecMulVec (ar l).ofLp (star (atVec l).ofLp)

lemma targetResponseMatrix_def {L Nt Nr : ℕ} (β : Fin L → ℂ)
    (ar : Fin L → EuclideanSpace ℂ (Fin Nr))
    (atVec : Fin L → EuclideanSpace ℂ (Fin Nt)) :
    targetResponseMatrix β ar atVec =
      ∑ l : Fin L, β l • Matrix.vecMulVec (ar l).ofLp (star (atVec l).ofLp) := by
  rfl

/-! ### Physical Channel Setup and Constraints -/

/-- Physical channel matrices, target steering vectors, noise power, and SINR / cross-correlation
thresholds of an IRS-aided radar-communication network (`ISACV4.tex:150-219`). -/
@[ext] structure IrsRadcomChannels (K L M Nt Nr : ℕ) where
  /-- Direct BS-to-user channels $\mathbf{h}_{d,k} \in \mathbb{C}^{N_t}$ for $k \in \mathcal{K}$. -/
  directUserChannel : Fin K → EuclideanSpace ℂ (Fin Nt)
  /-- IRS-to-user reflected channels $\mathbf{h}_{r,k} \in \mathbb{C}^M$ for $k \in \mathcal{K}$. -/
  irsUserChannel : Fin K → EuclideanSpace ℂ (Fin M)
  /-- BS-to-IRS transmit channel matrix $\mathbf{G}_t \in \mathbb{C}^{M \times N_t}$. -/
  bsIrsTxChannel : Matrix (Fin M) (Fin Nt) ℂ
  /-- IRS-to-BS receive interference channel matrix $\mathbf{G}_r \in \mathbb{C}^{N_r \times M}$. -/
  irsBsRxChannel : Matrix (Fin Nr) (Fin M) ℂ
  /-- Radar target response matrix $\mathbf{A} \in \mathbb{C}^{N_r \times N_t}$. -/
  targetMatrix : Matrix (Fin Nr) (Fin Nt) ℂ
  /-- Target transmit steering vectors $\mathbf{a}_t(\theta_l) \in \mathbb{C}^{N_t}$. -/
  targetSteer : Fin L → EuclideanSpace ℂ (Fin Nt)
  /-- Additive white Gaussian noise variance $\sigma^2 > 0$. -/
  noiseVar : ℝ
  /-- Minimum communication SINR thresholds $r_{k,\mathrm{th}} > 0$ for $k \in \mathcal{K}$. -/
  commSinrMin : Fin K → ℝ
  /-- Minimum radar SINR threshold $r_{r,\mathrm{th}} \ge 0$. -/
  radarSinrMin : ℝ
  /-- Cross-correlation threshold $\epsilon_{\mathrm{th}} \ge 0$. -/
  crossCorrBound : ℝ

/-- Standing positivity/nonnegativity conditions on noise variance and SINR/correlation
thresholds (`ISACV4.tex:172-219`). -/
def IrsRadcomChannels.IsWellPosed {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) : Prop :=
  0 < ch.noiseVar ∧ (∀ k : Fin K, 0 < ch.commSinrMin k) ∧
    0 ≤ ch.radarSinrMin ∧ 0 ≤ ch.crossCorrBound

lemma IrsRadcomChannels.isWellPosed_def {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) :
    ch.IsWellPosed =
      (0 < ch.noiseVar ∧ (∀ k : Fin K, 0 < ch.commSinrMin k) ∧
        0 ≤ ch.radarSinrMin ∧ 0 ≤ ch.crossCorrBound) := by
  rfl

@[simp, grind =] lemma IrsRadcomChannels.isWellPosed_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} :
    ch.IsWellPosed ↔
      0 < ch.noiseVar ∧ (∀ k : Fin K, 0 < ch.commSinrMin k) ∧
        0 ≤ ch.radarSinrMin ∧ 0 ≤ ch.crossCorrBound := by
  rfl

/-- Constructor building `IrsRadcomChannels` from ULA target reflections and steering angles. -/
noncomputable def IrsRadcomChannels.ofULA {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt))
    (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ)
    (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam : ℝ)
    (σ2 : ℝ) (rComm : Fin K → ℝ) (rRadar epsTh : ℝ) :
    IrsRadcomChannels K L M Nt Nr where
  directUserChannel := hd
  irsUserChannel := hr
  bsIrsTxChannel := Gt
  irsBsRxChannel := Gr
  targetMatrix := targetResponseMatrix β (fun l ↦ ulaSteeringVec Nr d lam (θ l))
    (fun l ↦ ulaSteeringVec Nt d lam (θ l))
  targetSteer := fun l ↦ ulaSteeringVec Nt d lam (θ l)
  noiseVar := σ2
  commSinrMin := rComm
  radarSinrMin := rRadar
  crossCorrBound := epsTh

@[simp] lemma IrsRadcomChannels.ofULA_directUserChannel {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).directUserChannel =
      hd := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_irsUserChannel {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).irsUserChannel =
      hr := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_bsIrsTxChannel {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).bsIrsTxChannel =
      Gt := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_irsBsRxChannel {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).irsBsRxChannel =
      Gr := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_targetMatrix {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).targetMatrix =
      targetResponseMatrix β (fun l ↦ ulaSteeringVec Nr d lam (θ l))
        (fun l ↦ ulaSteeringVec Nt d lam (θ l)) := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_targetSteer {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).targetSteer =
      fun l ↦ ulaSteeringVec Nt d lam (θ l) := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_noiseVar {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).noiseVar =
      σ2 := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_commSinrMin {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).commSinrMin =
      rComm := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_radarSinrMin {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).radarSinrMin =
      rRadar := by rfl

@[simp] lemma IrsRadcomChannels.ofULA_crossCorrBound {K L M Nt Nr : ℕ}
    (hd : Fin K → EuclideanSpace ℂ (Fin Nt)) (hr : Fin K → EuclideanSpace ℂ (Fin M))
    (Gt : Matrix (Fin M) (Fin Nt) ℂ) (Gr : Matrix (Fin Nr) (Fin M) ℂ)
    (β : Fin L → ℂ) (θ : Fin L → ℝ) (d lam σ2 : ℝ) (rComm : Fin K → ℝ)
    (rRadar epsTh : ℝ) :
    (IrsRadcomChannels.ofULA hd hr Gt Gr β θ d lam σ2 rComm rRadar epsTh).crossCorrBound =
      epsTh := by rfl

/-- Diagonal IRS phase-shift reflection matrix $\mathbf{\Theta} = \mathrm{diag}(v_1,\dots,v_M)$
(`ISACV4.tex:172`). -/
def irsMatrix {M : ℕ} (v : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal v

lemma irsMatrix_def {M : ℕ} (v : Fin M → ℂ) : irsMatrix v = Matrix.diagonal v := by rfl

@[simp, grind =] lemma irsMatrix_apply {M : ℕ} (v : Fin M → ℂ) (i j : Fin M) :
    irsMatrix v i j = if i = j then v i else 0 := by
  simp [irsMatrix_def, Matrix.diagonal_apply]

@[simp] lemma irsMatrix_conjTranspose {M : ℕ} (v : Fin M → ℂ) :
    (irsMatrix v)ᴴ = irsMatrix (star v) := by
  ext i j; by_cases h : i = j
  · simp [h, Matrix.conjTranspose_apply]
  · simp [h, Ne.symm h, Matrix.conjTranspose_apply]

/-- Unit-modulus IRS reflection constraint $|v_m| = 1$ for all $m \in \mathcal{M}$
(`\eqref{P1_const4}`, `ISACV4.tex:212`). -/
def isUnitModulus {M : ℕ} (v : Fin M → ℂ) : Prop := ∀ m : Fin M, ‖v m‖ = 1

lemma isUnitModulus_def {M : ℕ} (v : Fin M → ℂ) :
    isUnitModulus v = (∀ m : Fin M, ‖v m‖ = 1) := by
  rfl

@[simp, grind =] lemma isUnitModulus_iff {M : ℕ} {v : Fin M → ℂ} :
    isUnitModulus v ↔ ∀ m : Fin M, ‖v m‖ = 1 := by
  rfl

/-- Relaxed unit-disk IRS reflection constraint $|v_m| \le 1$ (`\eqref{P3_phase}`,
`ISACV4.tex:527`). -/
def isSubUnitModulus {M : ℕ} (v : Fin M → ℂ) : Prop := ∀ m : Fin M, ‖v m‖ ≤ 1

lemma isSubUnitModulus_def {M : ℕ} (v : Fin M → ℂ) :
    isSubUnitModulus v = (∀ m : Fin M, ‖v m‖ ≤ 1) := by
  rfl

@[simp, grind =] lemma isSubUnitModulus_iff {M : ℕ} {v : Fin M → ℂ} :
    isSubUnitModulus v ↔ ∀ m : Fin M, ‖v m‖ ≤ 1 := by
  rfl

theorem isUnitModulus.isSubUnitModulus {M : ℕ} {v : Fin M → ℂ} (hv : isUnitModulus v) :
    isSubUnitModulus v := fun m ↦ (hv m).le

/-- Effective combined BS-to-user channel vector
$\mathbf{h}_k = \mathbf{h}_{d,k} + \mathbf{G}_t^H \mathbf{\Theta}^H \mathbf{h}_{r,k}$
satisfying $\mathbf{h}_k^H = \mathbf{h}_{d,k}^H + \mathbf{h}_{r,k}^H \mathbf{\Theta} \mathbf{G}_t$
(`ISACV4.tex:181`). -/
def effUserChannel {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (k : Fin K) : EuclideanSpace ℂ (Fin Nt) :=
  ch.directUserChannel k +
    WithLp.toLp 2 (ch.bsIrsTxChannelᴴ *ᵥ ((irsMatrix v)ᴴ *ᵥ (ch.irsUserChannel k).ofLp))

lemma effUserChannel_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (k : Fin K) :
    effUserChannel ch v k = ch.directUserChannel k +
      WithLp.toLp 2 (ch.bsIrsTxChannelᴴ *ᵥ ((irsMatrix v)ᴴ *ᵥ (ch.irsUserChannel k).ofLp)) := by
  rfl

@[simp, grind =] lemma effUserChannel_apply {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ) (k : Fin K) (n : Fin Nt) :
    effUserChannel ch v k n = ch.directUserChannel k n +
      ∑ m : Fin M, star (ch.bsIrsTxChannel m n) * star (v m) * ch.irsUserChannel k m := by
  rw [effUserChannel_def]
  simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    irsMatrix_conjTranspose, irsMatrix_apply]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  simp only [↓reduceIte, Pi.star_apply, mul_assoc]

/-- Inner product $\mathbf{h}_k^H \mathbf{w}$ expanded in terms of $v_m$ (`ISACV4.tex:312-316`). -/
theorem inner_effUserChannel_eq {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (k : Fin K) (w : EuclideanSpace ℂ (Fin Nt)) :
    inner ℂ (effUserChannel ch v k) w = inner ℂ (ch.directUserChannel k) w +
      ∑ m : Fin M, v m * (star (ch.irsUserChannel k m) *
        ∑ n : Fin Nt, ch.bsIrsTxChannel m n * w n) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hterm (n : Fin Nt) :
      inner ℂ (effUserChannel ch v k n) (w n) =
        inner ℂ (ch.directUserChannel k n) (w n) +
          ∑ m : Fin M, v m * (star (ch.irsUserChannel k m) * (ch.bsIrsTxChannel m n * w n)) := by
    simp only [RCLike.inner_apply, effUserChannel_apply, map_add, map_sum, map_mul,
      RCLike.star_def, Complex.conj_conj, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Finset.mul_sum]

/-- IRS self-interference channel matrix $\mathbf{B} = \mathbf{G}_r \mathbf{\Theta} \mathbf{G}_t$
(`ISACV4.tex:200`). -/
def irsInterferenceMatrix {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) : Matrix (Fin Nr) (Fin Nt) ℂ :=
  ch.irsBsRxChannel * irsMatrix v * ch.bsIrsTxChannel

lemma irsInterferenceMatrix_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) :
    irsInterferenceMatrix ch v = ch.irsBsRxChannel * irsMatrix v * ch.bsIrsTxChannel := by
  rfl

/-- Total transmit covariance matrix
$\mathbf{R} = \sum_{k=1}^K \mathbf{w}_{c,k}\mathbf{w}_{c,k}^H +
\sum_{i=1}^{N_t} \mathbf{w}_{r,i}\mathbf{w}_{r,i}^H$ (`ISACV4.tex:200`). -/
def txCovariance {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  (∑ k : Fin K, outerVec (wc k)) + (∑ i : Fin Nt, outerVec (wr i))

lemma txCovariance_def {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    txCovariance wc wr = (∑ k : Fin K, outerVec (wc k)) + (∑ i : Fin Nt, outerVec (wr i)) := by
  rfl

theorem txCovariance_posSemidef {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : (txCovariance wc wr).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ fun k _ ↦ outerVec_posSemidef (wc k)).add
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ outerVec_posSemidef (wr i))

/-- Total BS transmit power $\sum_{k=1}^K \|\mathbf{w}_{c,k}\|^2 +
\sum_{i=1}^{N_t} \|\mathbf{w}_{r,i}\|^2$ (`ISACV4.tex:207`). -/
noncomputable def totalTxPower {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : ℝ :=
  (∑ k : Fin K, ‖wc k‖ ^ 2) + (∑ i : Fin Nt, ‖wr i‖ ^ 2)

lemma totalTxPower_def {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    totalTxPower wc wr = (∑ k : Fin K, ‖wc k‖ ^ 2) + (∑ i : Fin Nt, ‖wr i‖ ^ 2) := by
  rfl

theorem totalTxPower_nonneg {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : 0 ≤ totalTxPower wc wr := by
  rw [totalTxPower_def]; positivity

theorem totalTxPower_eq_trace_txCovariance {K Nt : ℕ} (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    totalTxPower wc wr = (txCovariance wc wr).trace.re := by
  simp only [totalTxPower_def, txCovariance_def, Matrix.trace_add, Matrix.trace_sum,
    Complex.add_re, Complex.re_sum, outerVec_trace_re]

/-- Received communication SINR at user $k$ (`\eqref{P1_const1}`, `ISACV4.tex:179`). -/
noncomputable def commSinr {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) : ℝ :=
  let hk := effUserChannel ch v k
  let sig := ‖inner ℂ hk (wc k)‖ ^ 2
  let mui := ∑ i ∈ Finset.univ.erase k, ‖inner ℂ hk (wc i)‖ ^ 2
  let radIntf := ∑ j : Fin Nt, ‖inner ℂ hk (wr j)‖ ^ 2
  sig / (mui + radIntf + ch.noiseVar)

lemma commSinr_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    commSinr ch v wc wr k =
      ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) +
          (∑ j : Fin Nt, ‖inner ℂ (effUserChannel ch v k) (wr j)‖ ^ 2) + ch.noiseVar) := by
  rfl

/-- Exact radar SINR $\mathrm{tr}(\mathbf{A}\mathbf{R}\mathbf{A}^H
(\mathbf{B}\mathbf{R}\mathbf{B}^H + \sigma^2 \mathbf{I}_{N_r})^{-1})$
(`\eqref{radarsinr}`, `ISACV4.tex:198`). -/
noncomputable def radarSinr {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (R : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  let B := irsInterferenceMatrix ch v
  ((ch.targetMatrix * R * ch.targetMatrixᴴ) *
    (B * R * Bᴴ + (ch.noiseVar : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ))⁻¹).trace.re

lemma radarSinr_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    radarSinr ch v R =
      ((ch.targetMatrix * R * ch.targetMatrixᴴ) *
        (irsInterferenceMatrix ch v * R * (irsInterferenceMatrix ch v)ᴴ +
          (ch.noiseVar : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ))⁻¹).trace.re := by
  rfl

/-- Case I radar SINR after IRS self-interference cancellation:
$\mathrm{tr}(\mathbf{A}\mathbf{R}\mathbf{A}^H)/\sigma^2$ (`ISACV4.tex:237`). -/
noncomputable def radarSinrNoIntf {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  (ch.targetMatrix * R * ch.targetMatrixᴴ).trace.re / ch.noiseVar

lemma radarSinrNoIntf_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    radarSinrNoIntf ch R = (ch.targetMatrix * R * ch.targetMatrixᴴ).trace.re / ch.noiseVar := by
  rfl

theorem radarSinr_eq_radarSinrNoIntf_of_zero {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (v : Fin M → ℂ)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) (hB : irsInterferenceMatrix ch v = 0)
    (hσ : ch.noiseVar ≠ 0) :
    radarSinr ch v R = radarSinrNoIntf ch R := by
  rw [radarSinr_def, radarSinrNoIntf_def, hB, Matrix.zero_mul, Matrix.zero_mul, zero_add]
  have hinv : ((ch.noiseVar : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ))⁻¹ =
      ((ch.noiseVar⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin Nr) (Fin Nr) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_cast
    rw [mul_inv_cancel₀ hσ, one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, div_eq_inv_mul]

/-- Equivalence between `radarSinrNoIntf ≥ r_{r,th}` and the cleared-denominator form
`\eqref{P1_without}` (`ISACV4.tex:242`). -/
theorem radarSinrNoIntf_ge_iff {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (hσ : 0 < ch.noiseVar) (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    ch.radarSinrMin ≤ radarSinrNoIntf ch R ↔
      ch.radarSinrMin * ch.noiseVar ≤ (ch.targetMatrix * R * ch.targetMatrixᴴ).trace.re := by
  rw [radarSinrNoIntf_def, le_div_iff₀ hσ]

/-- Squared cross-correlation pattern metric
$\sum_{l=1}^{L-1}\sum_{j=l+1}^L |\mathbf{a}_t^H(\theta_l)\mathbf{R}\mathbf{a}_t(\theta_j)|^2$
(`\eqref{P1_const3}`, `ISACV4.tex:210`). -/
noncomputable def crossCorrPenalty {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) : ℝ :=
  ∑ l : Fin L, ∑ j : Fin L,
    if (l : ℕ) < (j : ℕ) then
      ‖star (ch.targetSteer l).ofLp ⬝ᵥ R *ᵥ (ch.targetSteer j).ofLp‖ ^ 2
    else 0

lemma crossCorrPenalty_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) :
    crossCorrPenalty ch R =
      ∑ l : Fin L, ∑ j : Fin L,
        if (l : ℕ) < (j : ℕ) then
          ‖star (ch.targetSteer l).ofLp ⬝ᵥ R *ᵥ (ch.targetSteer j).ofLp‖ ^ 2
        else 0 := by
  rfl

theorem crossCorrPenalty_nonneg {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (R : Matrix (Fin Nt) (Fin Nt) ℂ) : 0 ≤ crossCorrPenalty ch R := by
  rw [crossCorrPenalty_def]
  refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-! ### Optimization Problem Feasible Sets -/

/-- Feasibility for Case II Problem `\eqref{P1}` (`ISACV4.tex:205-214`). -/
def IsCaseIIFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : Prop :=
  isUnitModulus v ∧
    (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
    ch.radarSinrMin ≤ radarSinr ch v (txCovariance wc wr) ∧
    crossCorrPenalty ch (txCovariance wc wr) ≤ ch.crossCorrBound

lemma isCaseIIFeasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIIFeasible ch v wc wr =
      (isUnitModulus v ∧
        (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
        ch.radarSinrMin ≤ radarSinr ch v (txCovariance wc wr) ∧
        crossCorrPenalty ch (txCovariance wc wr) ≤ ch.crossCorrBound) := by
  rfl

@[simp, grind =] lemma isCaseIIFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)} :
    IsCaseIIFeasible ch v wc wr ↔
      isUnitModulus v ∧
        (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
        ch.radarSinrMin ≤ radarSinr ch v (txCovariance wc wr) ∧
        crossCorrPenalty ch (txCovariance wc wr) ≤ ch.crossCorrBound := by
  rfl

/-- Feasibility for Case I Problem `\eqref{P1_without}` (perfect IRS interference cancellation
and no cross-correlation constraint, `ISACV4.tex:239-245`). -/
def IsCaseIFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : Prop :=
  isUnitModulus v ∧
    (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
    ch.radarSinrMin * ch.noiseVar ≤
      (ch.targetMatrix * txCovariance wc wr * ch.targetMatrixᴴ).trace.re

lemma isCaseIFeasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIFeasible ch v wc wr =
      (isUnitModulus v ∧
        (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
        ch.radarSinrMin * ch.noiseVar ≤
          (ch.targetMatrix * txCovariance wc wr * ch.targetMatrixᴴ).trace.re) := by
  rfl

@[simp, grind =] lemma isCaseIFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)} :
    IsCaseIFeasible ch v wc wr ↔
      isUnitModulus v ∧
        (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
        ch.radarSinrMin * ch.noiseVar ≤
          (ch.targetMatrix * txCovariance wc wr * ch.targetMatrixᴴ).trace.re := by
  rfl

/-- Feasibility for Case I Problem `\eqref{P1_without}` restricted to zero radar beamformers
$\mathbf{w}_{r,i} = \mathbf{0}$ (`ISACV4.tex:268`). -/
def IsCaseIFeasibleNoRadar {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) : Prop :=
  IsCaseIFeasible ch v wc 0

lemma isCaseIFeasibleNoRadar_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIFeasibleNoRadar ch v wc = IsCaseIFeasible ch v wc 0 := by
  rfl

@[simp, grind =] lemma isCaseIFeasibleNoRadar_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} :
    IsCaseIFeasibleNoRadar ch v wc ↔ IsCaseIFeasible ch v wc 0 := by
  rfl

/-- Feasibility for Case II without cross-correlation constraint `\eqref{P1_const3}` (Theorem 3
setting, `ISACV4.tex:339`). -/
def IsCaseIINoCrossCorrFeasible {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) : Prop :=
  isUnitModulus v ∧
    (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
    ch.radarSinrMin ≤ radarSinr ch v (txCovariance wc wr)

lemma isCaseIINoCrossCorrFeasible_def {K L M Nt Nr : ℕ} (ch : IrsRadcomChannels K L M Nt Nr)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) :
    IsCaseIINoCrossCorrFeasible ch v wc wr =
      (isUnitModulus v ∧
        (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
        ch.radarSinrMin ≤ radarSinr ch v (txCovariance wc wr)) := by
  rfl

@[simp, grind =] lemma isCaseIINoCrossCorrFeasible_iff {K L M Nt Nr : ℕ}
    {ch : IrsRadcomChannels K L M Nt Nr} {v : Fin M → ℂ}
    {wc : Fin K → EuclideanSpace ℂ (Fin Nt)} {wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)} :
    IsCaseIINoCrossCorrFeasible ch v wc wr ↔
      isUnitModulus v ∧
        (∀ k : Fin K, ch.commSinrMin k ≤ commSinr ch v wc wr k) ∧
        ch.radarSinrMin ≤ radarSinr ch v (txCovariance wc wr) := by
  rfl

/-- Equivalence between `commSinr ≥ r_{k,th}` and the quadratic trace form
`\eqref{P1_without_SDRconst1}` (`ISACV4.tex:807`). -/
theorem commSinr_ge_iff_outerVec {K L M Nt Nr : ℕ}
    (ch : IrsRadcomChannels K L M Nt Nr) (hwp : ch.IsWellPosed)
    (v : Fin M → ℂ) (wc : Fin K → EuclideanSpace ℂ (Fin Nt))
    (wr : Fin Nt → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    ch.commSinrMin k ≤ commSinr ch v wc wr k ↔
      (star (effUserChannel ch v k).ofLp ⬝ᵥ txCovariance wc wr *ᵥ
          (effUserChannel ch v k).ofLp).re + ch.noiseVar ≤
        (1 / ch.commSinrMin k + 1) *
          (star (effUserChannel ch v k).ofLp ⬝ᵥ outerVec (wc k) *ᵥ
            (effUserChannel ch v k).ofLp).re := by
  have hk0 : 0 < ch.commSinrMin k := hwp.2.1 k
  have hden : 0 < (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) +
      (∑ j : Fin Nt, ‖inner ℂ (effUserChannel ch v k) (wr j)‖ ^ 2) + ch.noiseVar := by
    have := hwp.1; positivity
  have hquad : (star (effUserChannel ch v k).ofLp ⬝ᵥ txCovariance wc wr *ᵥ
      (effUserChannel ch v k).ofLp).re =
      ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 +
      (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) +
      (∑ j : Fin Nt, ‖inner ℂ (effUserChannel ch v k) (wr j)‖ ^ 2) := by
    rw [txCovariance_def, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
      dotProduct_add, dotProduct_sum, dotProduct_sum, Complex.add_re, Complex.re_sum,
      Complex.re_sum]
    simp only [outerVec_quadForm_re]
    have hsplit : ∑ i : Fin K, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2 =
        ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 +
          ∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    rw [hsplit, add_assoc]
  rw [commSinr_def, le_div_iff₀ hden, hquad, outerVec_quadForm_re]
  constructor
  · intro h
    have h1 : ch.commSinrMin k *
        ((∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) +
          (∑ j : Fin Nt, ‖inner ℂ (effUserChannel ch v k) (wr j)‖ ^ 2) + ch.noiseVar) /
        ch.commSinrMin k ≤ ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 / ch.commSinrMin k :=
      div_le_div_of_nonneg_right h hk0.le
    rw [mul_div_cancel_left₀ _ hk0.ne'] at h1
    linarith [show (1 / ch.commSinrMin k + 1) * ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 =
      ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 / ch.commSinrMin k +
        ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 by ring]
  · intro h
    have h1 : (∑ i ∈ Finset.univ.erase k, ‖inner ℂ (effUserChannel ch v k) (wc i)‖ ^ 2) +
        (∑ j : Fin Nt, ‖inner ℂ (effUserChannel ch v k) (wr j)‖ ^ 2) + ch.noiseVar ≤
        ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 / ch.commSinrMin k := by
      linarith [show (1 / ch.commSinrMin k + 1) * ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 =
        ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 / ch.commSinrMin k +
          ‖inner ℂ (effUserChannel ch v k) (wc k)‖ ^ 2 by ring]
    rw [mul_comm]; exact (le_div_iff₀ hk0).mp h1

end Papers.arxiv_2203_14532

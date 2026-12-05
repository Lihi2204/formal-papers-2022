module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v1), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TraceInverse
public import Papers.arxiv_2205_15615.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Joint Communication and Sensing Beamforming Model and Taylor Surrogate

This module formalizes the joint communication and sensing beamforming signal model, transmit
covariance decomposition, epigraph problem equivalence, and first-order Taylor lower-bound
surrogate for multi-antenna multicast integrated sensing and communication (ISAC) channels under
standard Lean axioms.

## Main declarations

* `MulticastISACChannel.jointCov`, `MulticastISACChannel.cov_jointBeamforming_signal`,
  `MulticastISACChannel.beamformingSinr`, `MulticastISACChannel.beamformingRate`: joint transmit
  covariance `Ss + w w^H`, zero-mean and second-moment covariance identity for superimposed
  circularly symmetric complex Gaussian (CSCG) communication and sensing waveforms, per-user
  received SINR under dedicated sensing interference, achievable multicast rate, and comparison
  against the general transmit-covariance rate.
* `MulticastISACChannel.IsP2Feasible`, `MulticastISACChannel.IsP21Feasible`,
  `MulticastISACChannel.p2_to_p21_feasible`, `MulticastISACChannel.p21_to_p2_feasible`,
  `MulticastISACChannel.p21_t_le_bound`: feasibility predicates for the joint beamforming problem
  and its epigraph reformulation, exact bidirectional equivalence, and power-budget upper bound on
  the auxiliary SINR threshold `t`.
* `MulticastISACChannel.taylorPsi`, `MulticastISACChannel.taylorPsi_eq_two_re_mul_sub_normSq`,
  `MulticastISACChannel.normSq_inner_sub_taylorPsi`,
  `MulticastISACChannel.taylorPsi_le_normSq_inner`,
  `MulticastISACChannel.taylorPsi_self`, `MulticastISACChannel.scaSinr_le_beamformingSinr`,
  `errata_eq25_taylor_counterexample`: first-order Taylor linearization `ψ_k` of `|h_k^H w|^2`,
  exact nonnegative remainder identity `|h_k^H (w - w_ref)|^2`, repaired global lower bound,
  conservative SINR lower bound, and an explicit feasible counterexample on `simChannel3` refuting
  the reversed inequality printed in the compiled source.

## Source correspondence

Corresponds to the first half of Section IV (Joint Communication and Sensing Beamforming) of
Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in
Multi-antenna Multicast Channel with ISAC* (`arXiv:2205.15615v1`):
* Superimposed transmit signal `\boldsymbol{x}(n) = \boldsymbol{w} x_{\mathrm{com}}(n) +
  \boldsymbol{s}(n)` with independent `x_{\mathrm{com}}(n) \sim \mathcal{CN}(0, 1)` and
  `\boldsymbol{s}(n) \sim \mathcal{CN}(\boldsymbol{0}, \boldsymbol{S}_s)`, transmit covariance
  `\boldsymbol{S}_x = \boldsymbol{S}_s + \boldsymbol{w} \boldsymbol{w}^H`, per-user SINR, and
  achievable multicast rate: `MulticastISACChannel.jointCov`,
  `MulticastISACChannel.cov_jointBeamforming_signal`, `MulticastISACChannel.beamformingSinr`, and
  `MulticastISACChannel.beamformingRate`.
* Joint beamforming optimization `(P2)` and epigraph reformulation `(P2.1)`:
  `MulticastISACChannel.IsP2Feasible`, `MulticastISACChannel.IsP21Feasible`,
  `MulticastISACChannel.p2_to_p21_feasible`, `MulticastISACChannel.p21_to_p2_feasible`, and
  `MulticastISACChannel.p21_t_le_bound`.
* First-order Taylor expansion `\psi_k^{(i)}(\boldsymbol{w})` and conservative SINR bound:
  `MulticastISACChannel.taylorPsi`, `MulticastISACChannel.normSq_inner_sub_taylorPsi`,
  `MulticastISACChannel.taylorPsi_le_normSq_inner`, and
  `MulticastISACChannel.scaSinr_le_beamformingSinr`.

## Formalization Notes

* **Compiled Taylor lower-bound inequality direction**: In Section IV of `arXiv:2205.15615v1`,
  the display defining the first-order Taylor surrogate `\psi_k^{(i)}(\boldsymbol{w})` prints
  `|\boldsymbol{h}_k^H \boldsymbol{w}|^2 \le 2 \mathrm{Re}(\boldsymbol{w}^H \boldsymbol{h}_k
  \boldsymbol{h}_k^H \boldsymbol{w}^{(i)}) - \boldsymbol{w}^{(i)H} \boldsymbol{h}_k
  \boldsymbol{h}_k^H \boldsymbol{w}^{(i)}` with `\le` instead of `\ge`. Because
  `\boldsymbol{w} \mapsto |\boldsymbol{h}_k^H \boldsymbol{w}|^2` is convex, its first-order Taylor
  expansion is a global lower bound `\psi_k^{(i)}(\boldsymbol{w}) \le |\boldsymbol{h}_k^H
  \boldsymbol{w}|^2` with exact remainder `|\boldsymbol{h}_k^H (\boldsymbol{w} -
  \boldsymbol{w}^{(i)})|^2 \ge 0`, as used in the immediately following SINR lower bound. We prove
  the repaired inequality in `MulticastISACChannel.taylorPsi_le_normSq_inner` and formalize a
  concrete feasible counterexample to the printed `\le` direction on `simChannel3` at
  `\bar{\Gamma} = 1 / 2` in `errata_eq25_taylor_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix
open scoped ComplexOrder MatrixOrder

namespace MulticastISACChannel

/-! ### 1. Joint Communication and Sensing Beamforming Model -/

/-- Joint transmit covariance matrix `Ss + w w^H` combining dedicated sensing covariance `Ss`
and common-message beamforming vector `w`. -/
def jointCov (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
  Ss + Matrix.vecMulVec w (star w)

theorem jointCov_def (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.jointCov w Ss = Ss + Matrix.vecMulVec w (star w) :=
  rfl

@[simp, grind =]
theorem jointCov_apply (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (i j : Fin ch.nt) :
    ch.jointCov w Ss i j = Ss i j + w i * star (w j) := by
  simp [jointCov_def, Matrix.vecMulVec_apply]

theorem jointCov_posSemidef (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSs : Ss.PosSemidef) :
    (ch.jointCov w Ss).PosSemidef := by
  rw [jointCov_def]
  exact hSs.add (Matrix.posSemidef_vecMulVec_self_star w)

theorem powerTrace_jointCov (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace (ch.jointCov w Ss) = ch.powerTrace Ss + ∑ i, Complex.normSq (w i) := by
  rw [jointCov_def, powerTrace_add]
  congr 1
  simp only [powerTrace_def, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.normSq_apply]

/-- Under independent circularly symmetric complex Gaussian common-message symbol
`x_com ~ CN(0, 1)` and dedicated sensing signal `s ~ CN(0, Ss)`, the superimposed transmit signal
`p.1 () • w + p.2` has zero mean and second-moment covariance `ch.jointCov w Ss`. -/
theorem cov_jointBeamforming_signal (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSs : Ss.PosSemidef) :
    let μ := (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).prod
      (TauCeti.Probability.properComplexGaussianMeasure 0 Ss)
    let X : ((Unit → ℂ) × (Fin ch.nt → ℂ)) → (Fin ch.nt → ℂ) :=
      fun p ↦ p.1 () • w + p.2
    (∀ i : Fin ch.nt, ∫ p, X p i ∂μ = 0) ∧
      (∀ i j : Fin ch.nt, ∫ p, X p i * star (X p j) ∂μ = ch.jointCov w Ss i j) := by
  intro μ X
  let μc := TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1
  let μs := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin ch.nt → ℂ) Ss
  have hInt_c : ∀ u : Unit, MeasureTheory.Integrable (fun z : Unit → ℂ ↦ z u) μc := fun u ↦
    MeasureTheory.memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 u 1 ENNReal.one_ne_top)
  have hInt_s : ∀ i : Fin ch.nt,
      MeasureTheory.Integrable (fun s : Fin ch.nt → ℂ ↦ s i) μs := fun i ↦
    MeasureTheory.memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 Ss i 1 ENNReal.one_ne_top)
  have hMean_c : ∫ z, z () ∂μc = 0 := by
    rw [← MeasureTheory.eval_integral hInt_c (),
      TauCeti.Probability.integral_id_properComplexGaussianMeasure]
    rfl
  have hMean_s : ∀ i : Fin ch.nt, ∫ s, s i ∂μs = 0 := fun i ↦ by
    rw [← MeasureTheory.eval_integral hInt_s i,
      TauCeti.Probability.integral_id_properComplexGaussianMeasure]
    rfl
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hEq : (fun p : (Unit → ℂ) × (Fin ch.nt → ℂ) ↦ X p i) =
        fun p ↦ (p.1 () * w i) + p.2 i := by
      ext p
      simp [X]
    rw [hEq, MeasureTheory.integral_add (((hInt_c ()).mul_const (w i)).comp_fst μs)
      ((hInt_s i).comp_snd μc)]
    have h1 : ∫ p : (Unit → ℂ) × (Fin ch.nt → ℂ), p.1 () * w i ∂(μc.prod μs) = 0 := by
      rw [MeasureTheory.integral_fun_fst (fun z : Unit → ℂ ↦ z () * w i),
        MeasureTheory.integral_mul_const, hMean_c, zero_mul, smul_zero]
    have h2 : ∫ p : (Unit → ℂ) × (Fin ch.nt → ℂ), p.2 i ∂(μc.prod μs) = 0 := by
      rw [MeasureTheory.integral_fun_snd (fun s : Fin ch.nt → ℂ ↦ s i), hMean_s i, smul_zero]
    exact add_eq_zero_iff_eq_neg.mpr (by rw [h1, h2, neg_zero])
  · let f1 : (Unit → ℂ) × (Fin ch.nt → ℂ) → ℂ :=
      fun p ↦ (p.1 () * star (p.1 ())) * (w i * star (w j))
    let f2 : (Unit → ℂ) × (Fin ch.nt → ℂ) → ℂ := fun p ↦ (p.1 () * w i) * star (p.2 j)
    let f3 : (Unit → ℂ) × (Fin ch.nt → ℂ) → ℂ := fun p ↦ star (p.1 () * w j) * p.2 i
    let f4 : (Unit → ℂ) × (Fin ch.nt → ℂ) → ℂ := fun p ↦ p.2 i * star (p.2 j)
    have hExpand :
        (fun p : (Unit → ℂ) × (Fin ch.nt → ℂ) ↦ X p i * star (X p j)) =
          fun p ↦ ((f1 p + f2 p) + f3 p) + f4 p := by
      ext p
      simp only [X, f1, f2, f3, f4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
      ring
    have hInt_cc : MeasureTheory.Integrable (fun z : Unit → ℂ ↦ z () * star (z ())) μc := by
      simpa using TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 () ()
    have hInt_ss : MeasureTheory.Integrable (fun s : Fin ch.nt → ℂ ↦ s i * star (s j)) μs := by
      simpa using
        TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 Ss i j
    have hInt1 : MeasureTheory.Integrable f1 (μc.prod μs) :=
      (hInt_cc.mul_const (w i * star (w j))).comp_fst μs
    have hInt2 : MeasureTheory.Integrable f2 (μc.prod μs) :=
      ((hInt_c ()).mul_const (w i)).mul_prod
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hInt_s j))
    have hInt3 : MeasureTheory.Integrable f3 (μc.prod μs) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        ((hInt_c ()).mul_const (w j))).mul_prod (hInt_s i)
    have hInt4 : MeasureTheory.Integrable f4 (μc.prod μs) :=
      hInt_ss.comp_snd μc
    have hInt12 : MeasureTheory.Integrable (fun p ↦ f1 p + f2 p) (μc.prod μs) :=
      hInt1.add hInt2
    have hInt123 : MeasureTheory.Integrable (fun p ↦ (f1 p + f2 p) + f3 p) (μc.prod μs) :=
      hInt12.add hInt3
    change ∫ p, X p i * star (X p j) ∂(μc.prod μs) = ch.jointCov w Ss i j
    rw [hExpand,
      MeasureTheory.integral_add hInt123 hInt4,
      MeasureTheory.integral_add hInt12 hInt3,
      MeasureTheory.integral_add hInt1 hInt2]
    have hI1 : ∫ p : (Unit → ℂ) × (Fin ch.nt → ℂ),
        (p.1 () * star (p.1 ())) * (w i * star (w j)) ∂(μc.prod μs) = w i * star (w j) := by
      rw [MeasureTheory.integral_fun_fst
          (fun z : Unit → ℂ ↦ (z () * star (z ())) * (w i * star (w j))),
        MeasureTheory.integral_mul_const,
        cov_properComplexGaussianMeasure
          (Matrix.PosSemidef.one : (1 : Matrix Unit Unit ℂ).PosSemidef) () (),
        Matrix.one_apply_eq, one_mul]
      simp [MeasureTheory.probReal_univ]
    have hI2 : ∫ p : (Unit → ℂ) × (Fin ch.nt → ℂ),
        (p.1 () * w i) * star (p.2 j) ∂(μc.prod μs) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun z : Unit → ℂ ↦ z () * w i)
          (fun s : Fin ch.nt → ℂ ↦ star (s j)),
        MeasureTheory.integral_mul_const, hMean_c, zero_mul, zero_mul]
    have hI3 : ∫ p : (Unit → ℂ) × (Fin ch.nt → ℂ),
        star (p.1 () * w j) * p.2 i ∂(μc.prod μs) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun z : Unit → ℂ ↦ star (z () * w j))
          (fun s : Fin ch.nt → ℂ ↦ s i),
        hMean_s i, mul_zero]
    have hI4 : ∫ p : (Unit → ℂ) × (Fin ch.nt → ℂ),
        p.2 i * star (p.2 j) ∂(μc.prod μs) = Ss i j := by
      rw [MeasureTheory.integral_fun_snd (fun s : Fin ch.nt → ℂ ↦ s i * star (s j)),
        cov_properComplexGaussianMeasure hSs i j]
      simp [MeasureTheory.probReal_univ]
    rw [hI1, hI2, hI3, hI4, jointCov_apply]
    ring

/-- Quadratic form of the rank-one outer product `w w^H` at user `k` equals `|h_k^H w|^2`. -/
theorem channelQuad_vecMulVec_self (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (k : Fin ch.numUsers) :
    ch.channelQuad (Matrix.vecMulVec w (star w)) k =
      Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
  rw [channelQuad_def]
  have hdot :
      star (ch.h k) ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ ch.h k) =
        ((Complex.normSq (star (ch.h k) ⬝ᵥ w) : ℝ) : ℂ) := by
    have hmul :
        star (ch.h k) ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ ch.h k) =
          (star (ch.h k) ⬝ᵥ w) * (star w ⬝ᵥ ch.h k) := by
      simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hconj : star w ⬝ᵥ ch.h k = star (star (ch.h k) ⬝ᵥ w) := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hmul, hconj, Complex.star_def, Complex.mul_conj]
  rw [hdot, Complex.ofReal_re]

theorem channelQuad_jointCov (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad (ch.jointCov w Ss) k =
      ch.channelQuad Ss k + Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
  rw [jointCov_def, channelQuad_add, ch.channelQuad_vecMulVec_self w k]

/-- Received communication SINR `|h_k^H w|^2 / (h_k^H Ss h_k + σ²)` at communication user `k`
under joint beamforming vector `w` and dedicated sensing covariance `Ss`. -/
noncomputable def beamformingSinr (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) : ℝ :=
  Complex.normSq (star (ch.h k) ⬝ᵥ w) / (ch.channelQuad Ss k + ch.sigmaSq)

theorem beamformingSinr_def (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.beamformingSinr w Ss k =
      Complex.normSq (star (ch.h k) ⬝ᵥ w) / (ch.channelQuad Ss k + ch.sigmaSq) :=
  rfl

@[simp, grind =]
theorem beamformingSinr_apply (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.beamformingSinr w Ss k =
      Complex.normSq (star (ch.h k) ⬝ᵥ w) / (ch.channelQuad Ss k + ch.sigmaSq) :=
  rfl

theorem beamformingSinr_nonneg (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSs : Ss.PosSemidef)
    (hσ : 0 ≤ ch.sigmaSq) (k : Fin ch.numUsers) :
    0 ≤ ch.beamformingSinr w Ss k :=
  div_nonneg (Complex.normSq_nonneg _) (add_nonneg (ch.channelQuad_nonneg hSs k) hσ)

theorem beamformingSinr_le_snr_jointCov (ch : MulticastISACChannel) (w : Fin ch.nt → ℂ)
    {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSs : Ss.PosSemidef)
    (hσ : 0 < ch.sigmaSq) (k : Fin ch.numUsers) :
    ch.beamformingSinr w Ss k ≤ ch.snr (ch.jointCov w Ss) k := by
  rw [beamformingSinr_def, snr_def, channelQuad_jointCov]
  have hq : 0 ≤ ch.channelQuad Ss k := ch.channelQuad_nonneg hSs k
  have hnorm : 0 ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) := Complex.normSq_nonneg _
  have h1 : Complex.normSq (star (ch.h k) ⬝ᵥ w) / (ch.channelQuad Ss k + ch.sigmaSq) ≤
      Complex.normSq (star (ch.h k) ⬝ᵥ w) / ch.sigmaSq :=
    div_le_div_of_nonneg_left hnorm hσ (le_add_of_nonneg_left hq)
  have h2 : Complex.normSq (star (ch.h k) ⬝ᵥ w) / ch.sigmaSq ≤
      (ch.channelQuad Ss k + Complex.normSq (star (ch.h k) ⬝ᵥ w)) / ch.sigmaSq :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left hq) hσ.le
  exact le_trans h1 h2

/-- Achievable multicast rate `min_k log₂(1 + SINR_k(w, Ss))` under joint communication and
sensing beamforming. -/
noncomputable def beamformingRate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (w : Fin ch.nt → ℂ) (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
    Real.logb 2 (1 + ch.beamformingSinr w Ss k)

theorem beamformingRate_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (w : Fin ch.nt → ℂ) (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.beamformingRate hK w Ss =
      Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        Real.logb 2 (1 + ch.beamformingSinr w Ss k) :=
  rfl

@[simp, grind =]
theorem beamformingRate_apply (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (w : Fin ch.nt → ℂ) (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.beamformingRate hK w Ss =
      Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        Real.logb 2 (1 + ch.beamformingSinr w Ss k) :=
  rfl

theorem beamformingRate_nonneg (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (w : Fin ch.nt → ℂ) {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ}
    (hSs : Ss.PosSemidef) (hσ : 0 < ch.sigmaSq) :
    0 ≤ ch.beamformingRate hK w Ss := by
  rw [beamformingRate_def]
  refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
  have hsinr : 0 ≤ ch.beamformingSinr w Ss k :=
    ch.beamformingSinr_nonneg w hSs hσ.le k
  exact Real.logb_nonneg one_lt_two (by linarith)

theorem beamformingRate_le_rate_jointCov (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (w : Fin ch.nt → ℂ) {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ}
    (hSs : Ss.PosSemidef) (hσ : 0 < ch.sigmaSq) :
    ch.beamformingRate hK w Ss ≤ ch.rate hK (ch.jointCov w Ss) := by
  rw [beamformingRate_def, rate_def]
  refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ k)) ?_
  have hpos : 0 < 1 + ch.beamformingSinr w Ss k := by
    have hnn := ch.beamformingSinr_nonneg w hSs hσ.le k
    linarith
  have hle : 1 + ch.beamformingSinr w Ss k ≤ 1 + ch.snr (ch.jointCov w Ss) k :=
    add_le_add_right (ch.beamformingSinr_le_snr_jointCov w hSs hσ k) 1
  exact (Real.logb_le_logb one_lt_two hpos (lt_of_lt_of_le hpos hle)).mpr hle

/-! ### 2. Beamforming Optimization and Epigraph Reformulation -/

/-- Feasibility predicate for joint communication and sensing beamforming `(w, Ss)` under the
transmit power budget and CRB threshold `Γbar`. -/
def IsP2Feasible (ch : MulticastISACChannel) (Γbar : ℝ) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : Prop :=
  Ss.PosSemidef ∧ ch.powerTrace (ch.jointCov w Ss) ≤ ch.power ∧
    ch.crb (ch.jointCov w Ss) ≤ ↑Γbar

theorem isP2Feasible_def (ch : MulticastISACChannel) (Γbar : ℝ) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.IsP2Feasible Γbar w Ss =
      (Ss.PosSemidef ∧ ch.powerTrace (ch.jointCov w Ss) ≤ ch.power ∧
        ch.crb (ch.jointCov w Ss) ≤ ↑Γbar) :=
  rfl

@[simp, grind =]
theorem isP2Feasible_iff (ch : MulticastISACChannel) (Γbar : ℝ) (w : Fin ch.nt → ℂ)
    (Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.IsP2Feasible Γbar w Ss ↔
      Ss.PosSemidef ∧ ch.powerTrace (ch.jointCov w Ss) ≤ ch.power ∧
        ch.crb (ch.jointCov w Ss) ≤ ↑Γbar :=
  Iff.rfl

/-- Feasibility predicate for the epigraph-reformulated joint beamforming problem in variables
`(w, Sx, t)` under CRB threshold `Γbar`. -/
def IsP21Feasible (ch : MulticastISACChannel) (Γbar : ℝ) (w : Fin ch.nt → ℂ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) : Prop :=
  (∀ k : Fin ch.numUsers,
    t ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) /
      (ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) + ch.sigmaSq)) ∧
    ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
    (Sx - Matrix.vecMulVec w (star w)).PosSemidef

theorem isP21Feasible_def (ch : MulticastISACChannel) (Γbar : ℝ) (w : Fin ch.nt → ℂ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) :
    ch.IsP21Feasible Γbar w Sx t =
      ((∀ k : Fin ch.numUsers,
        t ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) /
          (ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) + ch.sigmaSq)) ∧
        ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
        (Sx - Matrix.vecMulVec w (star w)).PosSemidef) :=
  rfl

@[simp, grind =]
theorem isP21Feasible_iff (ch : MulticastISACChannel) (Γbar : ℝ) (w : Fin ch.nt → ℂ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) :
    ch.IsP21Feasible Γbar w Sx t ↔
      (∀ k : Fin ch.numUsers,
        t ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) /
          (ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) + ch.sigmaSq)) ∧
        ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
        (Sx - Matrix.vecMulVec w (star w)).PosSemidef :=
  Iff.rfl

private theorem beamformingRate_eq_logb_one_add_inf' (ch : MulticastISACChannel)
    (hK : 0 < ch.numUsers) (w : Fin ch.nt → ℂ)
    {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSs : Ss.PosSemidef) (hσ : 0 < ch.sigmaSq) :
    ch.beamformingRate hK w Ss =
      Real.logb 2
        (1 + Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
          ch.beamformingSinr w Ss k) := by
  set tStar : ℝ :=
    Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.beamformingSinr w Ss k
  have htStar_nonneg : 0 ≤ tStar :=
    Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
      ch.beamformingSinr_nonneg w hSs hσ.le k
  have hpos_min : 0 < 1 + tStar := by linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        fun k ↦ ch.beamformingSinr w Ss k
    rw [beamformingRate_def]
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ k₀)) ?_
    rw [← hk₀]
  · rw [beamformingRate_def]
    refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
    have hle : tStar ≤ ch.beamformingSinr w Ss k :=
      Finset.inf'_le (fun j ↦ ch.beamformingSinr w Ss j) (Finset.mem_univ k)
    have harg : 1 + tStar ≤ 1 + ch.beamformingSinr w Ss k := add_le_add_right hle 1
    exact (Real.logb_le_logb one_lt_two hpos_min (lt_of_lt_of_le hpos_min harg)).mpr harg

/-- Any feasible beamforming pair `(w, Ss)` induces an epigraph-feasible triple
`(w, jointCov w Ss, tStar)` attaining `beamformingRate`. -/
theorem p2_to_p21_feasible (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) {Γbar : ℝ} {w : Fin ch.nt → ℂ}
    {Ss : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hP2 : ch.IsP2Feasible Γbar w Ss) :
    let Sx := ch.jointCov w Ss
    let tStar := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
      ch.beamformingSinr w Ss k
    ch.IsP21Feasible Γbar w Sx tStar ∧
      ch.beamformingRate hK w Ss = Real.logb 2 (1 + tStar) := by
  intro Sx tStar
  refine ⟨⟨fun k ↦ ?_, hP2.2.2, hP2.2.1, ?_⟩,
    ch.beamformingRate_eq_logb_one_add_inf' hK w hP2.1 hσ⟩
  · have hle : tStar ≤ ch.beamformingSinr w Ss k :=
      Finset.inf'_le (fun j ↦ ch.beamformingSinr w Ss j) (Finset.mem_univ k)
    dsimp only [Sx]
    rw [channelQuad_jointCov, add_sub_cancel_right, ← beamformingSinr_def]
    exact hle
  · dsimp only [Sx]
    rw [jointCov_def, add_sub_cancel_right]
    exact hP2.1

/-- Any epigraph-feasible triple `(w, Sx, t)` recovers a feasible beamforming pair
`(w, Sx - w w^H)` whose rate dominates `log₂(1 + t)` when `0 ≤ t`. -/
theorem p21_to_p2_feasible (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) {Γbar : ℝ} {w : Fin ch.nt → ℂ}
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t : ℝ}
    (hP21 : ch.IsP21Feasible Γbar w Sx t) :
    let Ss := Sx - Matrix.vecMulVec w (star w)
    let tStar := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
      ch.beamformingSinr w Ss k
    ch.IsP2Feasible Γbar w Ss ∧ ch.jointCov w Ss = Sx ∧
      t ≤ tStar ∧ ch.beamformingRate hK w Ss = Real.logb 2 (1 + tStar) ∧
      (0 ≤ t → Real.logb 2 (1 + t) ≤ ch.beamformingRate hK w Ss) := by
  intro Ss tStar
  have hjc : ch.jointCov w Ss = Sx := by
    dsimp only [Ss]
    rw [jointCov_def, sub_add_cancel]
  have hP2 : ch.IsP2Feasible Γbar w Ss := by
    refine ⟨hP21.2.2.2, ?_, ?_⟩
    · rw [hjc]
      exact hP21.2.2.1
    · rw [hjc]
      exact hP21.2.1
  have ht_le : t ≤ tStar := by
    refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
    have hq : ch.channelQuad Ss k =
        ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
      dsimp only [Ss]
      rw [channelQuad_sub, ch.channelQuad_vecMulVec_self w k]
    rw [beamformingSinr_def, hq]
    exact hP21.1 k
  have hrate : ch.beamformingRate hK w Ss = Real.logb 2 (1 + tStar) :=
    ch.beamformingRate_eq_logb_one_add_inf' hK w hP21.2.2.2 hσ
  have hlog : 0 ≤ t → Real.logb 2 (1 + t) ≤ ch.beamformingRate hK w Ss := by
    intro ht
    rw [hrate]
    have hpos : 0 < 1 + t := by linarith
    have harg : 1 + t ≤ 1 + tStar := add_le_add_right ht_le 1
    exact (Real.logb_le_logb one_lt_two hpos (lt_of_lt_of_le hpos harg)).mpr harg
  exact ⟨hP2, hjc, ht_le, hrate, hlog⟩

/-- Power-budget upper bound on any epigraph-feasible SINR threshold `t`. -/
theorem p21_t_le_bound (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) {Γbar : ℝ} {w : Fin ch.nt → ℂ}
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t : ℝ}
    (hP21 : ch.IsP21Feasible Γbar w Sx t) :
    t ≤ ch.power *
      (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq := by
  let Ss := Sx - Matrix.vecMulVec w (star w)
  have hSs : Ss.PosSemidef := hP21.2.2.2
  have hjc : ch.jointCov w Ss = Sx := by
    dsimp only [Ss]
    rw [jointCov_def, sub_add_cancel]
  have hSx : Sx.PosSemidef := by
    rw [← hjc]
    exact ch.jointCov_posSemidef w hSs
  obtain ⟨k₀, _, hk₀⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      fun k ↦ ∑ i, Complex.normSq (ch.h k i)
  rw [hk₀]
  have hq : ch.channelQuad Ss k₀ =
      ch.channelQuad Sx k₀ - Complex.normSq (star (ch.h k₀) ⬝ᵥ w) := by
    dsimp only [Ss]
    rw [channelQuad_sub, ch.channelQuad_vecMulVec_self w k₀]
  have ht_sinr : t ≤ ch.beamformingSinr w Ss k₀ := by
    rw [beamformingSinr_def, hq]
    exact hP21.1 k₀
  have hsinr_snr : ch.beamformingSinr w Ss k₀ ≤ ch.snr Sx k₀ := by
    have hle := ch.beamformingSinr_le_snr_jointCov w hSs hσ k₀
    rwa [hjc] at hle
  have hnorm_nn : 0 ≤ ∑ i, Complex.normSq (ch.h k₀ i) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  have hquad_le : ch.channelQuad Sx k₀ ≤ ch.power * ∑ i, Complex.normSq (ch.h k₀ i) :=
    le_trans (ch.channelQuad_le_powerTrace_mul_normSq hSx k₀)
      (mul_le_mul_of_nonneg_right hP21.2.2.1 hnorm_nn)
  have hsnr_le : ch.snr Sx k₀ ≤
      ch.power * (∑ i, Complex.normSq (ch.h k₀ i)) / ch.sigmaSq := by
    rw [snr_def]
    exact div_le_div_of_nonneg_right hquad_le hσ.le
  exact le_trans (le_trans ht_sinr hsinr_snr) hsnr_le

/-! ### 3. First-Order Taylor Lower Bound -/

/-- First-order Taylor linearization
`ψ_k(w; w_ref) = 2 Re(w^H h_k h_k^H w_ref) - w_ref^H h_k h_k^H w_ref`
of the convex quadratic channel power `|h_k^H w|^2` around `w_ref`. -/
def taylorPsi (ch : MulticastISACChannel) (wRef w : Fin ch.nt → ℂ)
    (k : Fin ch.numUsers) : ℝ :=
  2 * ((star w ⬝ᵥ Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ wRef)).re -
    ((star wRef ⬝ᵥ Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ wRef)).re

theorem taylorPsi_def (ch : MulticastISACChannel) (wRef w : Fin ch.nt → ℂ)
    (k : Fin ch.numUsers) :
    ch.taylorPsi wRef w k =
      2 * ((star w ⬝ᵥ Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ wRef)).re -
        ((star wRef ⬝ᵥ Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ wRef)).re :=
  rfl

@[simp, grind =]
theorem taylorPsi_apply (ch : MulticastISACChannel) (wRef w : Fin ch.nt → ℂ)
    (k : Fin ch.numUsers) :
    ch.taylorPsi wRef w k =
      2 * ((star w ⬝ᵥ Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ wRef)).re -
        ((star wRef ⬝ᵥ Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ wRef)).re :=
  rfl

private theorem dotProduct_vecMulVec_mulVec {n : ℕ} (u h v : Fin n → ℂ) :
    star u ⬝ᵥ (Matrix.vecMulVec h (star h) *ᵥ v) = (star u ⬝ᵥ h) * (star h ⬝ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem star_dotProduct_comm {n : ℕ} (u v : Fin n → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem taylorPsi_eq_two_re_mul_sub_normSq (ch : MulticastISACChannel)
    (wRef w : Fin ch.nt → ℂ) (k : Fin ch.numUsers) :
    ch.taylorPsi wRef w k =
      2 * ((star w ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re -
        Complex.normSq (star (ch.h k) ⬝ᵥ wRef) := by
  rw [taylorPsi_def, dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec,
    ← star_dotProduct_comm (ch.h k) wRef]
  congr 1
  simp [Complex.normSq_apply]

/-- Exact quadratic remainder identity `|h_k^H w|² - ψ_k(w; wRef) = |h_k^H (w - wRef)|²`. -/
theorem normSq_inner_sub_taylorPsi (ch : MulticastISACChannel)
    (wRef w : Fin ch.nt → ℂ) (k : Fin ch.numUsers) :
    Complex.normSq (star (ch.h k) ⬝ᵥ w) - ch.taylorPsi wRef w k =
      Complex.normSq (star (ch.h k) ⬝ᵥ (w - wRef)) := by
  have hcomm : star w ⬝ᵥ ch.h k = star (star (ch.h k) ⬝ᵥ w) :=
    (star_dotProduct_comm (ch.h k) w).symm
  rw [taylorPsi_eq_two_re_mul_sub_normSq, dotProduct_sub, hcomm]
  set z : ℂ := star (ch.h k) ⬝ᵥ w
  set z₀ : ℂ := star (ch.h k) ⬝ᵥ wRef
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Global first-order convex lower bound `ψ_k(w; wRef) ≤ |h_k^H w|²`. -/
theorem taylorPsi_le_normSq_inner (ch : MulticastISACChannel)
    (wRef w : Fin ch.nt → ℂ) (k : Fin ch.numUsers) :
    ch.taylorPsi wRef w k ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
  have h := ch.normSq_inner_sub_taylorPsi wRef w k
  have hnn : 0 ≤ Complex.normSq (star (ch.h k) ⬝ᵥ (w - wRef)) := Complex.normSq_nonneg _
  linarith

theorem taylorPsi_self (ch : MulticastISACChannel)
    (w : Fin ch.nt → ℂ) (k : Fin ch.numUsers) :
    ch.taylorPsi w w k = Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
  have h := ch.normSq_inner_sub_taylorPsi w w k
  rw [sub_self, dotProduct_zero, Complex.normSq_zero] at h
  linarith

/-- Affine linearity of `taylorPsi wRef · k` under real convex combinations `a + b = 1`. -/
theorem taylorPsi_convex_comb (ch : MulticastISACChannel)
    (wRef w₁ w₂ : Fin ch.nt → ℂ) {a b : ℝ} (hab : a + b = 1) (k : Fin ch.numUsers) :
    ch.taylorPsi wRef (a • w₁ + b • w₂) k =
      a * ch.taylorPsi wRef w₁ k + b * ch.taylorPsi wRef w₂ k := by
  rw [taylorPsi_eq_two_re_mul_sub_normSq, taylorPsi_eq_two_re_mul_sub_normSq,
    taylorPsi_eq_two_re_mul_sub_normSq]
  have hdot :
      star (a • w₁ + b • w₂) ⬝ᵥ ch.h k =
        (a : ℂ) * (star w₁ ⬝ᵥ ch.h k) + (b : ℂ) * (star w₂ ⬝ᵥ ch.h k) := by
    simp only [star_add, star_smul, Complex.real_smul, star_trivial,
      add_dotProduct, smul_dotProduct]
  rw [hdot, add_mul, mul_assoc, mul_assoc, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  set n0 : ℝ := Complex.normSq (star (ch.h k) ⬝ᵥ wRef)
  calc
    2 * (a * ((star w₁ ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re +
        b * ((star w₂ ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re) - n0
      = 2 * (a * ((star w₁ ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re +
          b * ((star w₂ ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re) - (a + b) * n0 := by
        rw [hab, one_mul]
    _ = a * (2 * ((star w₁ ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re - n0) +
        b * (2 * ((star w₂ ⬝ᵥ ch.h k) * (star (ch.h k) ⬝ᵥ wRef)).re - n0) := by
        ring

/-- Continuity of `w ↦ ch.taylorPsi wRef w k` for fixed reference beamformer `wRef` and user `k`. -/
theorem continuous_taylorPsi (ch : MulticastISACChannel)
    (wRef : Fin ch.nt → ℂ) (k : Fin ch.numUsers) :
    Continuous fun w ↦ ch.taylorPsi wRef w k := by
  have heq :
      (fun w ↦ ch.taylorPsi wRef w k) =
        fun w ↦ 2 * ((∑ i, star (w i) * ch.h k i) * (star (ch.h k) ⬝ᵥ wRef)).re -
          Complex.normSq (star (ch.h k) ⬝ᵥ wRef) := by
    ext w
    rw [taylorPsi_eq_two_re_mul_sub_normSq]
    rfl
  rw [heq]
  refine (continuous_const.mul (Complex.continuous_re.comp ?_)).sub continuous_const
  refine Continuous.mul ?_ continuous_const
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (continuous_star.comp (continuous_apply i)).mul continuous_const

/-- Lower bound `σ² ≤ h_k^H Sx h_k - ψ_k(w; wRef) + σ²` on the linearized SINR denominator whenever
`Sx - w w^H ⪰ 0`. -/
theorem sca_denom_pos (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {wRef w : Fin ch.nt → ℂ}
    (hSs : (Sx - Matrix.vecMulVec w (star w)).PosSemidef) (k : Fin ch.numUsers) :
    ch.sigmaSq ≤ ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq := by
  have hq : 0 ≤ ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
    have h := ch.channelQuad_nonneg hSs k
    rwa [channelQuad_sub, ch.channelQuad_vecMulVec_self w k] at h
  have hpsi : ch.taylorPsi wRef w k ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) :=
    ch.taylorPsi_le_normSq_inner wRef w k
  linarith

/-- Replacing `|h_k^H w|²` by `ψ_k(w; wRef)` yields a global lower bound on user `k`'s SINR
whenever `Sx - w w^H ⪰ 0` and `0 < σ²`. -/
theorem scaSinr_le_beamformingSinr (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {wRef w : Fin ch.nt → ℂ}
    (hSs : (Sx - Matrix.vecMulVec w (star w)).PosSemidef)
    (hσ : 0 < ch.sigmaSq) (k : Fin ch.numUsers) :
    ch.taylorPsi wRef w k /
        (ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq) ≤
      Complex.normSq (star (ch.h k) ⬝ᵥ w) /
        (ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) + ch.sigmaSq) := by
  have hq : 0 ≤ ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) := by
    have h := ch.channelQuad_nonneg hSs k
    rwa [channelQuad_sub, ch.channelQuad_vecMulVec_self w k] at h
  have hpsi : ch.taylorPsi wRef w k ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) :=
    ch.taylorPsi_le_normSq_inner wRef w k
  have hD1 : 0 < ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq := by
    have h := ch.sca_denom_pos (wRef := wRef) hSs k
    linarith
  have hD2 : 0 < ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) + ch.sigmaSq := by
    linarith
  rw [div_le_div_iff₀ hD1 hD2]
  have hQ_pos : 0 < ch.channelQuad Sx k + ch.sigmaSq := by
    have hnn : 0 ≤ Complex.normSq (star (ch.h k) ⬝ᵥ w) := Complex.normSq_nonneg _
    linarith
  have hdiff :
      Complex.normSq (star (ch.h k) ⬝ᵥ w) *
          (ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq) -
        ch.taylorPsi wRef w k *
          (ch.channelQuad Sx k - Complex.normSq (star (ch.h k) ⬝ᵥ w) + ch.sigmaSq) =
        (Complex.normSq (star (ch.h k) ⬝ᵥ w) - ch.taylorPsi wRef w k) *
          (ch.channelQuad Sx k + ch.sigmaSq) := by
    ring
  have hmul : 0 ≤ (Complex.normSq (star (ch.h k) ⬝ᵥ w) - ch.taylorPsi wRef w k) *
      (ch.channelQuad Sx k + ch.sigmaSq) :=
    mul_nonneg (sub_nonneg.mpr hpsi) hQ_pos.le
  linarith

end MulticastISACChannel

/-- Explicit feasible counterexample on `simChannel3` at CRB threshold `1 / 2` refuting the reversed
Taylor bound `|h_k^H w|^2 ≤ ψ_k(w; w_ref)`: for `Sx = (1 / 4) • 1`, `w_ref = 0`,
`w = (1 / 2, 0, 0, 0)`, and user `k = 0`, both `(w_ref, Sx, 0)` and `(w, Sx, 0)` satisfy
`IsP21Feasible`, while `ψ_0(w; w_ref) = 0 < 1 / 4 = |h_0^H w|^2`. -/
theorem errata_eq25_taylor_counterexample :
    ∃ (wRef w : Fin simChannel3.nt → ℂ)
      (Sx : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ)
      (k : Fin simChannel3.numUsers),
      simChannel3.IsP21Feasible (1 / 2) wRef Sx 0 ∧
        simChannel3.IsP21Feasible (1 / 2) w Sx 0 ∧
        simChannel3.taylorPsi wRef w k < Complex.normSq (star (simChannel3.h k) ⬝ᵥ w) := by
  let Sx : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ := (1 / 4 : ℝ) • 1
  let wRef : Fin simChannel3.nt → ℂ := 0
  let w : Fin simChannel3.nt → ℂ := fun i ↦ if i.1 = 0 then (1 / 2 : ℂ) else 0
  let k0 : Fin simChannel3.numUsers := ⟨0, by decide⟩
  have hcrb : simChannel3.crb Sx ≤ ↑(1 / 2 : ℝ) := by
    dsimp only [Sx]
    rw [simChannel3_crb_isotropic, WithTop.coe_le_coe]
    norm_num
  have hpow : simChannel3.powerTrace Sx ≤ simChannel3.power := by
    dsimp only [Sx]
    rw [simChannel3_powerTrace_isotropic, simChannel3_power]
  have hSinr0 : ∀ {v : Fin simChannel3.nt → ℂ},
      (Sx - Matrix.vecMulVec v (star v)).PosSemidef →
      ∀ k : Fin simChannel3.numUsers,
        0 ≤ Complex.normSq (star (simChannel3.h k) ⬝ᵥ v) /
          (simChannel3.channelQuad Sx k -
            Complex.normSq (star (simChannel3.h k) ⬝ᵥ v) + simChannel3.sigmaSq) := by
    intro v hSs k
    have hq : 0 ≤ simChannel3.channelQuad Sx k -
        Complex.normSq (star (simChannel3.h k) ⬝ᵥ v) := by
      have h := simChannel3.channelQuad_nonneg hSs k
      rwa [MulticastISACChannel.channelQuad_sub,
        simChannel3.channelQuad_vecMulVec_self v k] at h
    exact div_nonneg (Complex.normSq_nonneg _)
      (by linarith [simChannel3_isWellPosed.sigmaSq_pos])
  have hSs_ref : (Sx - Matrix.vecMulVec wRef (star wRef)).PosSemidef := by
    dsimp only [wRef, Sx]
    simp only [star_zero, Matrix.vecMulVec_zero, sub_zero]
    exact simChannel3_isotropic_posDef.posSemidef
  have hSs_w : (Sx - Matrix.vecMulVec w (star w)).PosSemidef := by
    have hdiag : Sx - Matrix.vecMulVec w (star w) =
        Matrix.diagonal (fun i : Fin simChannel3.nt ↦
          if i.1 = 0 then (0 : ℂ) else ((1 / 4 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Sx, w, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq, Pi.star_apply, Complex.real_smul,
          mul_one]
        by_cases hi0 : i.1 = 0
        · simp [hi0]
          norm_num
        · simp [hi0]
      · have hij_val : i.1 ≠ j.1 := fun hval ↦ hij (Fin.ext hval)
        simp only [Sx, w, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.vecMulVec_apply, Matrix.diagonal_apply_ne _ hij, Pi.star_apply, smul_zero,
          zero_sub, neg_eq_zero]
        by_cases hi0 : i.1 = 0
        · have hj0 : j.1 ≠ 0 := fun h0 ↦ hij_val (hi0.trans h0.symm)
          simp [hi0, hj0]
        · simp [hi0]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]
      exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨wRef, w, Sx, k0, ⟨hSinr0 hSs_ref, hcrb, hpow, hSs_ref⟩,
    ⟨hSinr0 hSs_w, hcrb, hpow, hSs_w⟩, ?_⟩
  rw [MulticastISACChannel.taylorPsi_eq_two_re_mul_sub_normSq]
  have hzRef : star (simChannel3.h k0) ⬝ᵥ wRef = 0 := dotProduct_zero _
  have hzw : star (simChannel3.h k0) ⬝ᵥ w = (1 / 2 : ℂ) := by
    change ∑ i : Fin 4,
      star (if (0 : ℕ) = i.1 then (1 : ℂ) else 0) *
        (if i.1 = 0 then (1 / 2 : ℂ) else 0) = 1 / 2
    rw [Fin.sum_univ_four]
    norm_num
  rw [hzRef, hzw]
  norm_num [Complex.normSq_apply]

end Papers.arxiv_2205_15615

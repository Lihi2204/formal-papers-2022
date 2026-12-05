module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mirzaei, Shahram ShahbazPanahi,
   Raviraj Adve, Navaneetha Gopal, "Deep Generative Models for Downlink Channel Estimation in
   FDD Massive MIMO Systems", arXiv:2203.04935 (v1), https://arxiv.org/abs/2203.04935, DOI:
   https://doi.org/10.1109/TSP.2022.3163671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2203_04935.AppendixA
public import Papers.arxiv_2203_04935.SystemModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Uplink Channel Gradient and Uniform Gain Bounds

This module formalizes the exact complex partial derivatives, the real Wirtinger gradient of the
uplink least-squares objective, and uniform gradient bounds on bounded-gain uplink parameters from
Appendix B of *Deep Generative Models for Downlink Channel Estimation in FDD Massive MIMO Systems*
(`arXiv:2203.04935v1`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

namespace Papers.arxiv_2203_04935

public section

open scoped InnerProductSpace

/-! ### Frequency/Spatial Constants and Complex Channel Partial Derivatives -/

/-- Subcarrier frequency scaling factor `β_k = (2π k / K) B`. -/
def betaSubcarrier {K : ℕ} (B : ℝ) (k : Fin K) : ℝ :=
  2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * B

/-- Definitional unfolding of `betaSubcarrier`. -/
theorem betaSubcarrier_def {K : ℕ} :
    (betaSubcarrier : ℝ → Fin K → ℝ) = fun B k ↦ 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * B := by rfl

/-- Evaluation of `betaSubcarrier`. -/
@[simp, grind =]
theorem betaSubcarrier_apply {K : ℕ} (B : ℝ) (k : Fin K) :
    betaSubcarrier B k = 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * B := by rfl

/-- Antenna spatial scaling factor `γ_{k,m} = (2π / λ_k) d̄ m`. -/
def gammaAntenna (dBar lam : ℝ) (m : ℕ) : ℝ :=
  2 * Real.pi / lam * dBar * (m : ℝ)

/-- Definitional unfolding of `gammaAntenna`. -/
theorem gammaAntenna_def :
    gammaAntenna = fun dBar lam (m : ℕ) ↦ 2 * Real.pi / lam * dBar * (m : ℝ) := by rfl

/-- Evaluation of `gammaAntenna`. -/
@[simp, grind =]
theorem gammaAntenna_apply (dBar lam : ℝ) (m : ℕ) :
    gammaAntenna dBar lam m = 2 * Real.pi / lam * dBar * (m : ℝ) := by rfl

/-- Decomposition of `channelPhase` in terms of `betaSubcarrier` and `gammaAntenna`. -/
theorem channelPhase_eq_beta_gamma {K : ℕ} (B : ℝ) (k : Fin K) (τ φ θ : ℝ)
    (lam dBar : ℝ) (m : ℕ) :
    channelPhase B k τ φ θ lam dBar m =
      φ + betaSubcarrier B k * τ + gammaAntenna dBar lam m * Real.sin θ := by
  simp only [channelPhase_apply, betaSubcarrier_apply, gammaAntenna_apply]
  ring

/-- Complex partial derivatives `(∂h/∂α_l, ∂h/∂τ_l, ∂h/∂θ_l, ∂h/∂φ_l)` of the `m`-th antenna
entry of the uplink channel at subcarrier `k`. -/
def uplinkChannelGrad {K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K) (m : ℕ)
    {L : ℕ} (xp : UplinkParam L) : Fin 4 → Fin L → ℂ :=
  fun r l ↦
    let e := Complex.exp (Complex.I *
      ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m))
    match r.1 with
    | 0 => e
    | 1 => Complex.I * (betaSubcarrier B k : ℂ) * (xp.fst 0 l : ℂ) * e
    | 2 => Complex.I * (gammaAntenna dBar (lam k) m : ℂ) * (xp.fst 0 l : ℂ) *
        (Real.cos (xp.fst 2 l) : ℂ) * e
    | _ => Complex.I * (xp.fst 0 l : ℂ) * e

/-- Definitional unfolding of `uplinkChannelGrad`. -/
theorem uplinkChannelGrad_def {K : ℕ} {L : ℕ} :
    (uplinkChannelGrad (K := K) (L := L)) = fun B lam dBar k m xp r l ↦
      let e := Complex.exp (Complex.I *
        ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m))
      match r.1 with
      | 0 => e
      | 1 => Complex.I * (betaSubcarrier B k : ℂ) * (xp.fst 0 l : ℂ) * e
      | 2 => Complex.I * (gammaAntenna dBar (lam k) m : ℂ) * (xp.fst 0 l : ℂ) *
          (Real.cos (xp.fst 2 l) : ℂ) * e
      | _ => Complex.I * (xp.fst 0 l : ℂ) * e := by rfl

/-- Evaluation of `uplinkChannelGrad` at coordinate block `r` and path `l`. -/
@[simp, grind =]
theorem uplinkChannelGrad_apply {K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) {L : ℕ} (xp : UplinkParam L) (r : Fin 4) (l : Fin L) :
    uplinkChannelGrad B lam dBar k m xp r l =
      let e := Complex.exp (Complex.I *
        ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m))
      match r.1 with
      | 0 => e
      | 1 => Complex.I * (betaSubcarrier B k : ℂ) * (xp.fst 0 l : ℂ) * e
      | 2 => Complex.I * (gammaAntenna dBar (lam k) m : ℂ) * (xp.fst 0 l : ℂ) *
          (Real.cos (xp.fst 2 l) : ℂ) * e
      | _ => Complex.I * (xp.fst 0 l : ℂ) * e := by rfl

/-- Norm of the frequency-independent block `v.fst` is at most `‖v‖`. -/
theorem norm_fst_le {L : ℕ} (v : UplinkParam L) : ‖v.fst‖ ≤ ‖v‖ := by
  have hsq : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_uplinkParam]
    linarith [sq_nonneg ‖v.snd‖]
  nlinarith [norm_nonneg v.fst, norm_nonneg v]

/-- Norm of the phase block `v.snd` is at most `‖v‖`. -/
theorem norm_snd_le {L : ℕ} (v : UplinkParam L) : ‖v.snd‖ ≤ ‖v‖ := by
  have hsq : ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_uplinkParam]
    linarith [sq_nonneg ‖v.fst‖]
  nlinarith [norm_nonneg v.snd, norm_nonneg v]

/-- Norm of any `i`-th parameter block `(α, τ, θ)` of `x : FreqIndepParam L` is at most `‖x‖`. -/
theorem norm_freq_coord_le {L : ℕ} (x : FreqIndepParam L) (i : Fin 3) :
    ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_freqIndepParam]
    fin_cases i
    · change ‖x 0‖ ^ 2 ≤ _
      simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply]
      linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
    · change ‖x 1‖ ^ 2 ≤ _
      simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply]
      linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 2‖]
    · change ‖x 2‖ ^ 2 ≤ _
      simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply]
      linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  nlinarith [norm_nonneg (x i), norm_nonneg x]

private theorem abs_euc_apply_le_norm {L : ℕ} (w : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    |w l| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w l

private def uplinkCoord {L : ℕ} (r : Fin 4) (l : Fin L) (v : UplinkParam L) : ℝ :=
  match r.1 with
  | 0 => v.fst 0 l
  | 1 => v.fst 1 l
  | 2 => v.fst 2 l
  | _ => v.snd l

private theorem abs_uplinkCoord_le_norm {L : ℕ} (r : Fin 4) (l : Fin L) (v : UplinkParam L) :
    |uplinkCoord r l v| ≤ ‖v‖ := by
  fin_cases r
  · exact (abs_euc_apply_le_norm (v.fst 0) l).trans
      ((norm_freq_coord_le v.fst 0).trans (norm_fst_le v))
  · exact (abs_euc_apply_le_norm (v.fst 1) l).trans
      ((norm_freq_coord_le v.fst 1).trans (norm_fst_le v))
  · exact (abs_euc_apply_le_norm (v.fst 2) l).trans
      ((norm_freq_coord_le v.fst 2).trans (norm_fst_le v))
  · exact (abs_euc_apply_le_norm v.snd l).trans (norm_snd_le v)

private def uplinkCoordCLM {L : ℕ} (r : Fin 4) (l : Fin L) : UplinkParam L →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := uplinkCoord r l
      map_add' := fun u v ↦ by fin_cases r <;> rfl
      map_smul' := fun c u ↦ by fin_cases r <;> rfl }
    1 (fun v ↦ by
      change |uplinkCoord r l v| ≤ 1 * ‖v‖
      rw [one_mul]
      exact abs_uplinkCoord_le_norm r l v)

/-- Real Fréchet derivative of `uplinkChannelEntry B lam dBar k m` at `xp` as a continuous
`ℝ`-linear map `UplinkParam L →L[ℝ] ℂ`. -/
def uplinkChannelFDeriv {K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K) (m : ℕ)
    {L : ℕ} (xp : UplinkParam L) : UplinkParam L →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑ l : Fin L,
        ((v.fst 0 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 0 l +
         (v.fst 1 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 1 l +
         (v.fst 2 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 2 l +
         (v.snd l : ℂ) * uplinkChannelGrad B lam dBar k m xp 3 l)
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, Complex.real_smul, Finset.mul_sum,
          WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring }
    (∑ l : Fin L, (‖uplinkChannelGrad B lam dBar k m xp 0 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp 1 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp 2 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp 3 l‖))
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_mul]
      refine (norm_sum_le (Finset.univ : Finset (Fin L)) _).trans
        (Finset.sum_le_sum fun l _ ↦ ?_)
      have h0 : |v.fst 0 l| ≤ ‖v‖ := abs_uplinkCoord_le_norm 0 l v
      have h1 : |v.fst 1 l| ≤ ‖v‖ := abs_uplinkCoord_le_norm 1 l v
      have h2 : |v.fst 2 l| ≤ ‖v‖ := abs_uplinkCoord_le_norm 2 l v
      have h3 : |v.snd l| ≤ ‖v‖ := abs_uplinkCoord_le_norm 3 l v
      have htri :
          ‖(v.fst 0 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 0 l +
            (v.fst 1 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 1 l +
            (v.fst 2 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 2 l +
            (v.snd l : ℂ) * uplinkChannelGrad B lam dBar k m xp 3 l‖ ≤
          |v.fst 0 l| * ‖uplinkChannelGrad B lam dBar k m xp 0 l‖ +
            |v.fst 1 l| * ‖uplinkChannelGrad B lam dBar k m xp 1 l‖ +
            |v.fst 2 l| * ‖uplinkChannelGrad B lam dBar k m xp 2 l‖ +
            |v.snd l| * ‖uplinkChannelGrad B lam dBar k m xp 3 l‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans ?_)
          (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
        refine add_le_add ((norm_add_le _ _).trans ?_)
          (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
        exact add_le_add (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
          (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
      refine htri.trans ?_
      have := mul_le_mul_of_nonneg_right h0 (norm_nonneg (uplinkChannelGrad B lam dBar k m xp 0 l))
      have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (uplinkChannelGrad B lam dBar k m xp 1 l))
      have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (uplinkChannelGrad B lam dBar k m xp 2 l))
      have := mul_le_mul_of_nonneg_right h3 (norm_nonneg (uplinkChannelGrad B lam dBar k m xp 3 l))
      linarith)

/-- Evaluation of `uplinkChannelFDeriv`. -/
@[simp, grind =]
theorem uplinkChannelFDeriv_apply {K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) {L : ℕ} (xp v : UplinkParam L) :
    uplinkChannelFDeriv B lam dBar k m xp v = ∑ l : Fin L,
      ((v.fst 0 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 0 l +
       (v.fst 1 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 1 l +
       (v.fst 2 l : ℂ) * uplinkChannelGrad B lam dBar k m xp 2 l +
       (v.snd l : ℂ) * uplinkChannelGrad B lam dBar k m xp 3 l) := by rfl

/-- Explicit real Fréchet derivative of the scalar uplink channel entry
`uplinkChannelEntry B lam dBar k m`. -/
theorem hasFDerivAt_uplinkChannelEntry {K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (k : Fin K) (m : ℕ) {L : ℕ} (xp : UplinkParam L) :
    HasFDerivAt (uplinkChannelEntry B lam dBar k m)
      (uplinkChannelFDeriv B lam dBar k m xp) xp := by
  have hsum :
      HasFDerivAt
        (fun p : UplinkParam L ↦ ∑ l : Fin L, (p.fst 0 l : ℂ) * Complex.exp (Complex.I *
          ↑(channelPhase B k (p.fst 1 l) (p.snd l) (p.fst 2 l) (lam k) dBar m)))
        (∑ l : Fin L,
          ((uplinkCoordCLM 0 l).smulRight (uplinkChannelGrad B lam dBar k m xp 0 l) +
           (uplinkCoordCLM 1 l).smulRight (uplinkChannelGrad B lam dBar k m xp 1 l) +
           (uplinkCoordCLM 2 l).smulRight (uplinkChannelGrad B lam dBar k m xp 2 l) +
           (uplinkCoordCLM 3 l).smulRight (uplinkChannelGrad B lam dBar k m xp 3 l))) xp := by
    refine HasFDerivAt.fun_sum fun l _ ↦ ?_
    have hα : HasFDerivAt (fun p : UplinkParam L ↦ p.fst 0 l) (uplinkCoordCLM 0 l) xp :=
      (uplinkCoordCLM 0 l).hasFDerivAt
    have hτ : HasFDerivAt (fun p : UplinkParam L ↦ p.fst 1 l) (uplinkCoordCLM 1 l) xp :=
      (uplinkCoordCLM 1 l).hasFDerivAt
    have hθ : HasFDerivAt (fun p : UplinkParam L ↦ p.fst 2 l) (uplinkCoordCLM 2 l) xp :=
      (uplinkCoordCLM 2 l).hasFDerivAt
    have hφ : HasFDerivAt (fun p : UplinkParam L ↦ p.snd l) (uplinkCoordCLM 3 l) xp :=
      (uplinkCoordCLM 3 l).hasFDerivAt
    have hsin := (Real.hasDerivAt_sin (xp.fst 2 l)).hasFDerivAt.comp xp hθ
    have hω : HasFDerivAt
        (fun p : UplinkParam L ↦
          channelPhase B k (p.fst 1 l) (p.snd l) (p.fst 2 l) (lam k) dBar m)
        (uplinkCoordCLM 3 l + betaSubcarrier B k • uplinkCoordCLM 1 l +
          gammaAntenna dBar (lam k) m •
            ((ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (xp.fst 2 l))).comp
              (uplinkCoordCLM 2 l))) xp := by
      have h1 := (hφ.add (hτ.const_mul (betaSubcarrier B k))).add
        (hsin.const_mul (gammaAntenna dBar (lam k) m))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [Pi.add_apply, Function.comp_apply]
      exact channelPhase_eq_beta_gamma B k (p.fst 1 l) (p.snd l) (p.fst 2 l) (lam k) dBar m
    have hexp_scalar : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I *
          ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m)))
        (channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m) := by
      have h1 :=
        ((hasDerivAt_id (channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k)
          dBar m)).ofReal_comp.const_mul Complex.I).cexp
      refine h1.congr_deriv ?_
      simp only [id_eq, Complex.ofReal_one, mul_one]
      exact mul_comm _ _
    have hexp := hexp_scalar.hasFDerivAt.comp xp hω
    have hαC : HasFDerivAt (fun p : UplinkParam L ↦ (p.fst 0 l : ℂ))
        (Complex.ofRealCLM.comp (uplinkCoordCLM 0 l)) xp :=
      Complex.ofRealCLM.hasFDerivAt.comp xp hα
    have hmul := hαC.mul hexp
    convert hmul using 1
    · ext p
      simp only [Pi.mul_apply, Function.comp_apply]
    · ext v
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        Complex.ofRealCLM_apply, uplinkChannelGrad_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, Complex.real_smul, smul_eq_mul, Function.comp_apply]
      simp only [uplinkCoordCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        uplinkCoord, Fin.val_zero, Fin.val_one, Fin.val_two, Complex.ofReal_add, Complex.ofReal_mul]
      ring
  have heq :
      (∑ l : Fin L,
        ((uplinkCoordCLM 0 l).smulRight (uplinkChannelGrad B lam dBar k m xp 0 l) +
         (uplinkCoordCLM 1 l).smulRight (uplinkChannelGrad B lam dBar k m xp 1 l) +
         (uplinkCoordCLM 2 l).smulRight (uplinkChannelGrad B lam dBar k m xp 2 l) +
         (uplinkCoordCLM 3 l).smulRight (uplinkChannelGrad B lam dBar k m xp 3 l))) =
      uplinkChannelFDeriv B lam dBar k m xp := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, Complex.real_smul, uplinkChannelFDeriv_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rfl
  rw [heq] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
    uplinkChannelEntry_apply B lam dBar k m p)

/-! ### Antenna-Subcarrier Residual Cost and Repaired Real Wirtinger Gradient -/

/-- Per-antenna, per-subcarrier squared residual cost `‖y_m - s_k h_m(xp)‖²`. -/
def antennaResidualCost {L M K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (xp : UplinkParam L) : ℝ :=
  ‖y m - s k * uplinkChannelEntry B lam dBar k m.1 xp‖ ^ 2

/-- Definitional unfolding of `antennaResidualCost`. -/
theorem antennaResidualCost_def {L M K : ℕ} :
    (antennaResidualCost (L := L) (M := M) (K := K)) = fun B lam dBar s y k m xp ↦
      ‖y m - s k * uplinkChannelEntry B lam dBar k m.1 xp‖ ^ 2 := by rfl

/-- Evaluation of `antennaResidualCost`. -/
@[simp, grind =]
theorem antennaResidualCost_apply {L M K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M)
    (xp : UplinkParam L) :
    antennaResidualCost B lam dBar s y k m xp =
      ‖y m - s k * uplinkChannelEntry B lam dBar k m.1 xp‖ ^ 2 := by rfl

/-- The uplink least-squares objective decomposes as the double sum of `antennaResidualCost`
over subcarriers `k ∈ K_up` and antennas `m ∈ Fin M`. -/
theorem uplinkLSObjective_eq_double_sum {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (xp : UplinkParam L) :
    uplinkLSObjective K_up dBar B lam s y xp =
      ∑ k : K_up, ∑ m : Fin M, antennaResidualCost B lam dBar s (y k) k.1 m xp := by
  rw [uplinkLSObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, uplinkChannel_apply,
    antennaResidualCost_apply]

/-- Repaired real-part Wirtinger gradient of `antennaResidualCost` at `xp`. -/
def antennaGrad {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (xp : UplinkParam L) :
    UplinkParam L :=
  let c := 2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k
  WithLp.toLp 2
    (WithLp.toLp 2
      ![WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 0 l).re,
        WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 1 l).re,
        WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 2 l).re],
     WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 3 l).re)

/-- Definitional unfolding of `antennaGrad`. -/
theorem antennaGrad_def {L M K : ℕ} :
    (antennaGrad (L := L) (M := M) (K := K)) = fun dBar B lam s y k m xp ↦
      let c := 2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k
      WithLp.toLp 2
        (WithLp.toLp 2
          ![WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 0 l).re,
            WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 1 l).re,
            WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 2 l).re],
         WithLp.toLp 2 fun l ↦ (c * uplinkChannelGrad B lam dBar k m.1 xp 3 l).re) := by rfl

/-- Evaluation of the `α`-coordinate (`i = 0`) of `antennaGrad`. -/
@[simp, grind =]
theorem antennaGrad_fst_zero_apply {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (xp : UplinkParam L) (l : Fin L) :
    (antennaGrad dBar B lam s y k m xp).fst 0 l =
      (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
        uplinkChannelGrad B lam dBar k m.1 xp 0 l).re := by rfl

/-- Evaluation of the `τ`-coordinate (`i = 1`) of `antennaGrad`. -/
@[simp, grind =]
theorem antennaGrad_fst_one_apply {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (xp : UplinkParam L) (l : Fin L) :
    (antennaGrad dBar B lam s y k m xp).fst 1 l =
      (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
        uplinkChannelGrad B lam dBar k m.1 xp 1 l).re := by rfl

/-- Evaluation of the `θ`-coordinate (`i = 2`) of `antennaGrad`. -/
@[simp, grind =]
theorem antennaGrad_fst_two_apply {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (xp : UplinkParam L) (l : Fin L) :
    (antennaGrad dBar B lam s y k m xp).fst 2 l =
      (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
        uplinkChannelGrad B lam dBar k m.1 xp 2 l).re := by rfl

/-- Evaluation of the `φ`-coordinate (`snd`) of `antennaGrad`. -/
@[simp, grind =]
theorem antennaGrad_snd_apply {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M) (xp : UplinkParam L) (l : Fin L) :
    (antennaGrad dBar B lam s y k m xp).snd l =
      (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
        uplinkChannelGrad B lam dBar k m.1 xp 3 l).re := by rfl

private theorem hasFDerivAt_complex_norm_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (2 * star z))) z := by
  have hre := Complex.reCLM.hasFDerivAt (x := z)
  have him := Complex.imCLM.hasFDerivAt (x := z)
  have hsq : HasFDerivAt (fun w : ℂ ↦ w.re * w.re + w.im * w.im)
      ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
       (z.im • Complex.imCLM + z.im • Complex.imCLM)) z :=
    (hre.mul hre).add (him.mul him)
  have hfun : (fun w : ℂ ↦ w.re * w.re + w.im * w.im) = (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hfun] at hsq
  convert hsq using 1
  ext dz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.reCLM_apply,
    add_apply, smul_apply, Complex.imCLM_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im, Complex.star_def]
  ring

/-- `antennaGrad` is the exact real gradient of `antennaResidualCost`. -/
theorem hasGradientAt_antennaResidualCost {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M)
    (xp : UplinkParam L) :
    HasGradientAt (antennaResidualCost B lam dBar s y k m)
      (antennaGrad dBar B lam s y k m xp) xp := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hh := hasFDerivAt_uplinkChannelEntry B lam dBar k m.1 xp
  have hres :
      HasFDerivAt (fun p : UplinkParam L ↦ y m - s k * uplinkChannelEntry B lam dBar k m.1 p)
        (-((ContinuousLinearMap.mul ℝ ℂ (s k)).comp
          (uplinkChannelFDeriv B lam dBar k m.1 xp))) xp := by
    have hmul : HasFDerivAt (fun p : UplinkParam L ↦ s k * uplinkChannelEntry B lam dBar k m.1 p)
        ((ContinuousLinearMap.mul ℝ ℂ (s k)).comp
          (uplinkChannelFDeriv B lam dBar k m.1 xp)) xp :=
      (ContinuousLinearMap.mul ℝ ℂ (s k)).hasFDerivAt.comp xp hh
    exact hmul.const_sub (y m)
  have hcomp := (hasFDerivAt_complex_norm_sq
    (y m - s k * uplinkChannelEntry B lam dBar k m.1 xp)).comp xp hres
  have hclm :
      (Complex.reCLM.comp
        (ContinuousLinearMap.mul ℝ ℂ
          (2 * star (y m - s k * uplinkChannelEntry B lam dBar k m.1 xp)))).comp
        (-((ContinuousLinearMap.mul ℝ ℂ (s k)).comp
          (uplinkChannelFDeriv B lam dBar k m.1 xp))) =
      InnerProductSpace.toDual ℝ (UplinkParam L) (antennaGrad dBar B lam s y k m xp) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mul_apply', Complex.reCLM_apply, uplinkChannelFDeriv_apply,
      InnerProductSpace.toDual_apply_apply, inner_uplinkParam, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, antennaGrad_fst_zero_apply,
      antennaGrad_fst_one_apply, antennaGrad_fst_two_apply, antennaGrad_snd_apply]
    have hneg :
        2 * star (y m - s k * uplinkChannelEntry B lam dBar k m.1 xp) * -(s k *
          ∑ l : Fin L,
            ((v.fst 0 l : ℂ) * uplinkChannelGrad B lam dBar k m.1 xp 0 l +
             (v.fst 1 l : ℂ) * uplinkChannelGrad B lam dBar k m.1 xp 1 l +
             (v.fst 2 l : ℂ) * uplinkChannelGrad B lam dBar k m.1 xp 2 l +
             (v.snd l : ℂ) * uplinkChannelGrad B lam dBar k m.1 xp 3 l)) =
        ∑ l : Fin L,
          ((v.fst 0 l : ℂ) *
              (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
                uplinkChannelGrad B lam dBar k m.1 xp 0 l) +
           (v.fst 1 l : ℂ) *
              (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
                uplinkChannelGrad B lam dBar k m.1 xp 1 l) +
           (v.fst 2 l : ℂ) *
              (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
                uplinkChannelGrad B lam dBar k m.1 xp 2 l) +
           (v.snd l : ℂ) *
              (2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k *
                uplinkChannelGrad B lam dBar k m.1 xp 3 l)) := by
      rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_sub, star_sub]
      ring
    rw [hneg, Complex.re_sum]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Finset.sum_add_distrib]
  rw [hclm] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
    antennaResidualCost_apply B lam dBar s y k m p)

/-- Total real gradient of `uplinkLSObjective` summed over `k ∈ K_up` and `m ∈ Fin M`. -/
def uplinkLSGrad {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (xp : UplinkParam L) :
    UplinkParam L :=
  ∑ k : K_up, ∑ m : Fin M, antennaGrad dBar B lam s (y k) k.1 m xp

/-- Definitional unfolding of `uplinkLSGrad`. -/
theorem uplinkLSGrad_def {L M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLSGrad (L := L) (M := M) K_up) = fun dBar B lam s y xp ↦
      ∑ k : K_up, ∑ m : Fin M, antennaGrad dBar B lam s (y k) k.1 m xp := by rfl

/-- Evaluation of `uplinkLSGrad`. -/
@[simp, grind =]
theorem uplinkLSGrad_apply {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (xp : UplinkParam L) :
    uplinkLSGrad K_up dBar B lam s y xp =
      ∑ k : K_up, ∑ m : Fin M, antennaGrad dBar B lam s (y k) k.1 m xp := by rfl

/-- `uplinkLSGrad` is the exact real gradient of `uplinkLSObjective` for any finite subcarrier
subset `K_up`. -/
theorem hasGradientAt_uplinkLSObjective {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (xp : UplinkParam L) :
    HasGradientAt (uplinkLSObjective K_up dBar B lam s y)
      (uplinkLSGrad K_up dBar B lam s y xp) xp := by
  have hsum : HasGradientAt
      (fun p : UplinkParam L ↦
        ∑ k : K_up, ∑ m : Fin M, antennaResidualCost B lam dBar s (y k) k.1 m p)
      (∑ k : K_up, ∑ m : Fin M, antennaGrad dBar B lam s (y k) k.1 m xp) xp := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf : HasFDerivAt
        (fun p : UplinkParam L ↦
          ∑ k : K_up, ∑ m : Fin M, antennaResidualCost B lam dBar s (y k) k.1 m p)
        (∑ k : K_up, ∑ m : Fin M,
          InnerProductSpace.toDual ℝ (UplinkParam L) (antennaGrad dBar B lam s (y k) k.1 m xp))
        xp :=
      HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun m _ ↦
        (hasGradientAt_iff_hasFDerivAt).mp
          (hasGradientAt_antennaResidualCost dBar B lam s (y k) k.1 m xp)
    simpa only [← map_sum] using hf
  rw [← uplinkLSGrad_apply] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
    uplinkLSObjective_eq_double_sum K_up dBar B lam s y p)

/-- Equality between Mathlib's `gradient (uplinkLSObjective ...)` and `uplinkLSGrad`. -/
theorem gradient_uplinkLSObjective_eq {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (xp : UplinkParam L) :
    gradient (uplinkLSObjective K_up dBar B lam s y) xp =
      uplinkLSGrad K_up dBar B lam s y xp :=
  (hasGradientAt_uplinkLSObjective K_up dBar B lam s y xp).gradient

/-! ### Uniform Gradient Bound and Product-Difference Framework -/

private theorem norm_euc_le_sum_abs {L : ℕ} (w : EuclideanSpace ℝ (Fin L)) :
    ‖w‖ ≤ ∑ l : Fin L, |w l| := by
  have hnonneg : 0 ≤ ∑ l : Fin L, |w l| := Finset.sum_nonneg fun l _ ↦ abs_nonneg _
  have hsq : ‖w‖ ^ 2 ≤ (∑ l : Fin L, |w l|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have haux : ∀ s : Finset (Fin L), ∑ l ∈ s, ‖w l‖ ^ 2 ≤ (∑ l ∈ s, |w l|) ^ 2 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq]
        have ha_nonneg : 0 ≤ |w a| := abs_nonneg _
        have hs_nonneg : 0 ≤ ∑ l ∈ s, |w l| := Finset.sum_nonneg fun l _ ↦ abs_nonneg _
        have hnorm_a : ‖w a‖ ^ 2 = |w a| ^ 2 := by rw [Real.norm_eq_abs]
        nlinarith
    exact haux Finset.univ
  nlinarith [norm_nonneg w]

/-- Bounding the norm of `UplinkParam L` by the `ℓ¹` sum of all `4L` real coordinates. -/
theorem norm_uplinkParam_le_sum_abs {L : ℕ} (u : UplinkParam L) :
    ‖u‖ ≤ ∑ l : Fin L, (|u.fst 0 l| + |u.fst 1 l| + |u.fst 2 l| + |u.snd l|) := by
  have h1 : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
    simpa using norm_subvec_le u 0
  have h2 : ‖u.fst‖ ≤ ‖u.fst 0‖ + ‖u.fst 1‖ + ‖u.fst 2‖ := by
    have hsq : ‖u.fst‖ ^ 2 ≤ (‖u.fst 0‖ + ‖u.fst 1‖ + ‖u.fst 2‖) ^ 2 := by
      rw [norm_sq_freqIndepParam]
      simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply]
      nlinarith [norm_nonneg (u.fst 0), norm_nonneg (u.fst 1), norm_nonneg (u.fst 2)]
    nlinarith [norm_nonneg u.fst, norm_nonneg (u.fst 0), norm_nonneg (u.fst 1),
      norm_nonneg (u.fst 2)]
  have h0 := norm_euc_le_sum_abs (u.fst 0)
  have h1' := norm_euc_le_sum_abs (u.fst 1)
  have h2' := norm_euc_le_sum_abs (u.fst 2)
  have h3 := norm_euc_le_sum_abs u.snd
  simp only [Finset.sum_add_distrib]
  linarith

/-- Uniform modulus bound `L * B_α` on `uplinkChannelEntry` when `|α_l| ≤ B_α`. -/
theorem norm_uplinkChannelEntry_le {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (k : Fin K) (m : ℕ) {B_α : ℝ} {xp : UplinkParam L}
    (hxp : ∀ l : Fin L, |xp.fst 0 l| ≤ B_α) :
    ‖uplinkChannelEntry B lam dBar k m xp‖ ≤ (L : ℝ) * B_α := by
  rw [uplinkChannelEntry_apply]
  calc
    ‖∑ l : Fin L, (xp.fst 0 l : ℂ) * Complex.exp (Complex.I *
        ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m))‖
        ≤ ∑ l : Fin L, ‖(xp.fst 0 l : ℂ) * Complex.exp (Complex.I *
            ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m))‖ :=
          norm_sum_le _ _
    _ = ∑ l : Fin L, |xp.fst 0 l| := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
            mul_one]
    _ ≤ ∑ _l : Fin L, B_α := Finset.sum_le_sum fun l _ ↦ hxp l
    _ = (L : ℝ) * B_α := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Uniform norm bound on the Wirtinger residual scalar factor `2 * conj (s_k h_m - y_m) * s_k`. -/
theorem norm_resFactor_le {L M K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M)
    {B_α : ℝ} {xp : UplinkParam L}
    (hxp : ∀ l : Fin L, |xp.fst 0 l| ≤ B_α) :
    ‖2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp - y m) * s k‖ ≤
      2 * (‖s k‖ * ((L : ℝ) * B_α) + ‖y m‖) * ‖s k‖ := by
  have hh := norm_uplinkChannelEntry_le B lam dBar k m.1 hxp
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, norm_mul, htwo, norm_star]
  have hsub : ‖s k * uplinkChannelEntry B lam dBar k m.1 xp - y m‖ ≤
      ‖s k‖ * ((L : ℝ) * B_α) + ‖y m‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hh (norm_nonneg (s k))) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (by norm_num)) (norm_nonneg _)

/-- Exact difference identity for the Wirtinger residual scalar factor between `xp₁` and `xp₂`. -/
theorem norm_resFactor_sub {L M K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (s : Fin K → ℂ) (y : EuclideanSpace ℂ (Fin M)) (k : Fin K) (m : Fin M)
    (xp₁ xp₂ : UplinkParam L) :
    ‖2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp₁ - y m) * s k -
      2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp₂ - y m) * s k‖ =
      2 * ‖s k‖ ^ 2 *
        ‖uplinkChannelEntry B lam dBar k m.1 xp₁ - uplinkChannelEntry B lam dBar k m.1 xp₂‖ := by
  have hrew :
      2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp₁ - y m) * s k -
        2 * star (s k * uplinkChannelEntry B lam dBar k m.1 xp₂ - y m) * s k =
      2 * star (s k * (uplinkChannelEntry B lam dBar k m.1 xp₁ -
        uplinkChannelEntry B lam dBar k m.1 xp₂)) * s k := by
    have hs1 : star (s k * uplinkChannelEntry B lam dBar k m.1 xp₁ - y m) =
        star (s k * uplinkChannelEntry B lam dBar k m.1 xp₁) - star (y m) := star_sub _ _
    have hs2 : star (s k * uplinkChannelEntry B lam dBar k m.1 xp₂ - y m) =
        star (s k * uplinkChannelEntry B lam dBar k m.1 xp₂) - star (y m) := star_sub _ _
    have hs3 : star (s k * (uplinkChannelEntry B lam dBar k m.1 xp₁ -
        uplinkChannelEntry B lam dBar k m.1 xp₂)) =
        star (s k * uplinkChannelEntry B lam dBar k m.1 xp₁) -
        star (s k * uplinkChannelEntry B lam dBar k m.1 xp₂) := by
      rw [mul_sub, star_sub]
    rw [hs1, hs2, hs3]
    ring
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hrew, norm_mul, norm_mul, htwo, norm_star, norm_mul]
  ring

/-- Uniform per-path bound on the four coordinate partial-derivative norms of `uplinkChannelGrad`
when `|α_l| ≤ B_α`. -/
theorem sum_norm_uplinkChannelGrad_le {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ)
    (k : Fin K) (m : ℕ) {B_α : ℝ} {xp : UplinkParam L}
    (hxp : ∀ l : Fin L, |xp.fst 0 l| ≤ B_α) (l : Fin L) :
    ‖uplinkChannelGrad B lam dBar k m xp 0 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp 1 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp 2 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp 3 l‖ ≤
    1 + (|betaSubcarrier B k| + |gammaAntenna dBar (lam k) m| + 1) * B_α := by
  have h0 : ‖uplinkChannelGrad B lam dBar k m xp 0 l‖ = 1 := by
    rw [uplinkChannelGrad_apply]
    exact Complex.norm_exp_I_mul_ofReal _
  have h1 : ‖uplinkChannelGrad B lam dBar k m xp 1 l‖ ≤ |betaSubcarrier B k| * B_α := by
    simp only [uplinkChannelGrad_apply, Fin.val_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact mul_le_mul_of_nonneg_left (hxp l) (abs_nonneg _)
  have h2 : ‖uplinkChannelGrad B lam dBar k m xp 2 l‖ ≤ |gammaAntenna dBar (lam k) m| * B_α := by
    simp only [uplinkChannelGrad_apply, Fin.val_two, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hcos : |Real.cos (xp.fst 2 l)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |gammaAntenna dBar (lam k) m| * |xp.fst 0 l| * |Real.cos (xp.fst 2 l)|
          ≤ |gammaAntenna dBar (lam k) m| * |xp.fst 0 l| * 1 :=
            mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = |gammaAntenna dBar (lam k) m| * |xp.fst 0 l| := mul_one _
      _ ≤ |gammaAntenna dBar (lam k) m| * B_α :=
            mul_le_mul_of_nonneg_left (hxp l) (abs_nonneg _)
  have h3 : ‖uplinkChannelGrad B lam dBar k m xp 3 l‖ ≤ B_α := by
    have hv : (3 : Fin 4).1 = 3 := rfl
    simp only [uplinkChannelGrad_apply, hv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hxp l
  linarith

/-- Explicit uniform upper bound on `‖uplinkLSGrad K_up dBar B lam s y xp‖` for gain-bounded
parameters `|α_l| ≤ B_α`. -/
def uplinkLSGradBound {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ) : ℝ :=
  ∑ k : K_up, ∑ m : Fin M,
    (2 * (‖s k.1‖ * ((L : ℝ) * B_α) + ‖y k m‖) * ‖s k.1‖) *
      ((L : ℝ) * (1 + (|betaSubcarrier B k.1| + |gammaAntenna dBar (lam k.1) m.1| + 1) * B_α))

/-- Definitional unfolding of `uplinkLSGradBound`. -/
theorem uplinkLSGradBound_def {L M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLSGradBound (L := L) (M := M) K_up) = fun dBar B lam s y B_α ↦
      ∑ k : K_up, ∑ m : Fin M,
        (2 * (‖s k.1‖ * ((L : ℝ) * B_α) + ‖y k m‖) * ‖s k.1‖) *
          ((L : ℝ) *
            (1 + (|betaSubcarrier B k.1| + |gammaAntenna dBar (lam k.1) m.1| + 1) * B_α)) := by
  rfl

/-- Evaluation of `uplinkLSGradBound`. -/
@[simp, grind =]
theorem uplinkLSGradBound_apply {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (B_α : ℝ) :
    uplinkLSGradBound (L := L) K_up dBar B lam s y B_α =
      ∑ k : K_up, ∑ m : Fin M,
        (2 * (‖s k.1‖ * ((L : ℝ) * B_α) + ‖y k m‖) * ‖s k.1‖) *
          ((L : ℝ) *
            (1 + (|betaSubcarrier B k.1| + |gammaAntenna dBar (lam k.1) m.1| + 1) * B_α)) := by
  rfl

/-- `uplinkLSGradBound` is nonnegative whenever `0 ≤ B_α`. -/
theorem uplinkLSGradBound_nonneg {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    {B_α : ℝ} (hB : 0 ≤ B_α) :
    0 ≤ uplinkLSGradBound (L := L) K_up dBar B lam s y B_α := by
  rw [uplinkLSGradBound_apply]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ by positivity

/-- Uniform norm bound on `uplinkLSGrad` over gain-bounded uplink parameters
`{xp | ∀ l, |xp.fst 0 l| ≤ B_α}`. -/
theorem norm_uplinkLSGrad_le {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    {B_α : ℝ} (hB : 0 ≤ B_α) {xp : UplinkParam L}
    (hxp : ∀ l : Fin L, |xp.fst 0 l| ≤ B_α) :
    ‖uplinkLSGrad K_up dBar B lam s y xp‖ ≤
      uplinkLSGradBound (L := L) K_up dBar B lam s y B_α := by
  rw [uplinkLSGrad_apply, uplinkLSGradBound_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  set c : ℂ := 2 * star (s k.1 * uplinkChannelEntry B lam dBar k.1 m.1 xp - y k m) * s k.1
  have hc : ‖c‖ ≤ 2 * (‖s k.1‖ * ((L : ℝ) * B_α) + ‖y k m‖) * ‖s k.1‖ :=
    norm_resFactor_le B lam dBar s (y k) k.1 m hxp
  refine (norm_uplinkParam_le_sum_abs (antennaGrad dBar B lam s (y k) k.1 m xp)).trans ?_
  calc
    ∑ l : Fin L,
        (|(antennaGrad dBar B lam s (y k) k.1 m xp).fst 0 l| +
         |(antennaGrad dBar B lam s (y k) k.1 m xp).fst 1 l| +
         |(antennaGrad dBar B lam s (y k) k.1 m xp).fst 2 l| +
         |(antennaGrad dBar B lam s (y k) k.1 m xp).snd l|)
        ≤ ∑ l : Fin L, ‖c‖ *
            (‖uplinkChannelGrad B lam dBar k.1 m.1 xp 0 l‖ +
             ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 1 l‖ +
             ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 2 l‖ +
             ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 3 l‖) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have h0 : |(c * uplinkChannelGrad B lam dBar k.1 m.1 xp 0 l).re| ≤
              ‖c‖ * ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 0 l‖ := by
            simpa [norm_mul] using
              Complex.abs_re_le_norm (c * uplinkChannelGrad B lam dBar k.1 m.1 xp 0 l)
          have h1 : |(c * uplinkChannelGrad B lam dBar k.1 m.1 xp 1 l).re| ≤
              ‖c‖ * ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 1 l‖ := by
            simpa [norm_mul] using
              Complex.abs_re_le_norm (c * uplinkChannelGrad B lam dBar k.1 m.1 xp 1 l)
          have h2 : |(c * uplinkChannelGrad B lam dBar k.1 m.1 xp 2 l).re| ≤
              ‖c‖ * ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 2 l‖ := by
            simpa [norm_mul] using
              Complex.abs_re_le_norm (c * uplinkChannelGrad B lam dBar k.1 m.1 xp 2 l)
          have h3 : |(c * uplinkChannelGrad B lam dBar k.1 m.1 xp 3 l).re| ≤
              ‖c‖ * ‖uplinkChannelGrad B lam dBar k.1 m.1 xp 3 l‖ := by
            simpa [norm_mul] using
              Complex.abs_re_le_norm (c * uplinkChannelGrad B lam dBar k.1 m.1 xp 3 l)
          simp only [antennaGrad_fst_zero_apply, antennaGrad_fst_one_apply,
            antennaGrad_fst_two_apply, antennaGrad_snd_apply]
          linarith
    _ ≤ ∑ _l : Fin L, (2 * (‖s k.1‖ * ((L : ℝ) * B_α) + ‖y k m‖) * ‖s k.1‖) *
          (1 + (|betaSubcarrier B k.1| + |gammaAntenna dBar (lam k.1) m.1| + 1) * B_α) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          exact mul_le_mul hc (sum_norm_uplinkChannelGrad_le B lam dBar k.1 m.1 hxp l)
            (by positivity) (by positivity)
    _ = (2 * (‖s k.1‖ * ((L : ℝ) * B_α) + ‖y k m‖) * ‖s k.1‖) *
          ((L : ℝ) *
            (1 + (|betaSubcarrier B k.1| + |gammaAntenna dBar (lam k.1) m.1| + 1) * B_α)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Per-path sum of norm differences between the four complex channel partial derivatives at
`xp₁` and `xp₂`. -/
def chanGradDiffPath {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K) (m : ℕ)
    (xp₁ xp₂ : UplinkParam L) (l : Fin L) : ℝ :=
  ‖uplinkChannelGrad B lam dBar k m xp₁ 0 l - uplinkChannelGrad B lam dBar k m xp₂ 0 l‖ +
  ‖uplinkChannelGrad B lam dBar k m xp₁ 1 l - uplinkChannelGrad B lam dBar k m xp₂ 1 l‖ +
  ‖uplinkChannelGrad B lam dBar k m xp₁ 2 l - uplinkChannelGrad B lam dBar k m xp₂ 2 l‖ +
  ‖uplinkChannelGrad B lam dBar k m xp₁ 3 l - uplinkChannelGrad B lam dBar k m xp₂ 3 l‖

/-- Definitional unfolding of `chanGradDiffPath`. -/
theorem chanGradDiffPath_def {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) :
    (chanGradDiffPath (L := L) B lam dBar k m) = fun xp₁ xp₂ l ↦
      ‖uplinkChannelGrad B lam dBar k m xp₁ 0 l - uplinkChannelGrad B lam dBar k m xp₂ 0 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp₁ 1 l - uplinkChannelGrad B lam dBar k m xp₂ 1 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp₁ 2 l - uplinkChannelGrad B lam dBar k m xp₂ 2 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp₁ 3 l - uplinkChannelGrad B lam dBar k m xp₂ 3 l‖ := by
  rfl

/-- Evaluation of `chanGradDiffPath`. -/
@[simp, grind =]
theorem chanGradDiffPath_apply {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) (xp₁ xp₂ : UplinkParam L) (l : Fin L) :
    chanGradDiffPath B lam dBar k m xp₁ xp₂ l =
      ‖uplinkChannelGrad B lam dBar k m xp₁ 0 l - uplinkChannelGrad B lam dBar k m xp₂ 0 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp₁ 1 l - uplinkChannelGrad B lam dBar k m xp₂ 1 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp₁ 2 l - uplinkChannelGrad B lam dBar k m xp₂ 2 l‖ +
      ‖uplinkChannelGrad B lam dBar k m xp₁ 3 l - uplinkChannelGrad B lam dBar k m xp₂ 3 l‖ := by
  rfl

/-- `chanGradDiffPath` is nonnegative. -/
theorem chanGradDiffPath_nonneg {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) (xp₁ xp₂ : UplinkParam L) (l : Fin L) :
    0 ≤ chanGradDiffPath B lam dBar k m xp₁ xp₂ l := by
  rw [chanGradDiffPath_apply]
  positivity

/-- Total over all `L` propagation paths of `chanGradDiffPath`. -/
def chanGradDiffSum {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K) (m : ℕ)
    (xp₁ xp₂ : UplinkParam L) : ℝ :=
  ∑ l : Fin L, chanGradDiffPath B lam dBar k m xp₁ xp₂ l

/-- Definitional unfolding of `chanGradDiffSum`. -/
theorem chanGradDiffSum_def {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) :
    (chanGradDiffSum (L := L) B lam dBar k m) = fun xp₁ xp₂ ↦
      ∑ l : Fin L, chanGradDiffPath B lam dBar k m xp₁ xp₂ l := by
  rfl

/-- Evaluation of `chanGradDiffSum`. -/
@[simp, grind =]
theorem chanGradDiffSum_apply {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) (xp₁ xp₂ : UplinkParam L) :
    chanGradDiffSum B lam dBar k m xp₁ xp₂ =
      ∑ l : Fin L, chanGradDiffPath B lam dBar k m xp₁ xp₂ l := by
  rfl

/-- `chanGradDiffSum` is nonnegative. -/
theorem chanGradDiffSum_nonneg {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) (xp₁ xp₂ : UplinkParam L) :
    0 ≤ chanGradDiffSum B lam dBar k m xp₁ xp₂ := by
  rw [chanGradDiffSum_apply]
  exact Finset.sum_nonneg fun l _ ↦ chanGradDiffPath_nonneg B lam dBar k m xp₁ xp₂ l

end

end Papers.arxiv_2203_04935

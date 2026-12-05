module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Wireless Channel Model and Short-Packet Reliability

Formalizes the finite-blocklength short-packet communication model and the multi-channel Markov
block-fading state space and weighted channel matrix $\mathbf{\Psi}\mathbf{M}_n$, under standard
Lean axioms.

## Main declarations

* `shannonCapacity`, `channelDispersion`, `shortPacketArg`, `shortPacketBler`: Shannon capacity,
  channel dispersion, finite-blocklength normal-approximation argument, and decoding failure
  probability guarded to `1` on non-positive SNR.
* `strictMonoOn_shortPacketArg`, `strictAntiOn_shortPacketBler`, `antitoneOn_shortPacketBler`:
  strict monotonicity of the Gaussian-tail argument and monotonicity of the block error rate in
  the SNR.
* `bestChannelGain`, `psiEntry`, `psiMatrix`, `weightedChannelMatrix`, `channelStabilityRadius`:
  best-channel gain on $\mathcal{G}^M$, diagonal error matrix $\mathbf{\Psi}$, weighted fading
  transition matrix $\mathbf{\Psi}\mathbf{M}_n$, and spectral radius $\lambda_n$.
* `channelStabilityRadius_lt_one_of_stochastic`, `exists_pow_weightedChannelMatrix_sum_le`,
  `isIrreducible_weightedChannelMatrix`, `exists_pos_eigenvector_weightedChannelMatrix`,
  `weightedChannelMatrix_pow_one_ge`: Perron–Frobenius and Gelfand spectral bounds for
  $\mathbf{\Psi}\mathbf{M}_n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12267

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix

/-! ### 1. Short-packet communication model -/

/-- Shannon channel capacity $\log_2(1 + \gamma)$ as a function of the SNR $\gamma$. -/
def shannonCapacity (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

/-- Definitional equality for `shannonCapacity`. -/
theorem shannonCapacity_def :
    shannonCapacity = fun γ ↦ Real.logb 2 (1 + γ) := by
  rfl

/-- Evaluation lemma for `shannonCapacity`. -/
@[simp]
theorem shannonCapacity_apply (γ : ℝ) :
    shannonCapacity γ = Real.logb 2 (1 + γ) := by
  rfl

/-- Shannon capacity is strictly positive for positive SNR. -/
theorem shannonCapacity_pos_of_pos {γ : ℝ} (hγ : 0 < γ) : 0 < shannonCapacity γ := by
  rw [shannonCapacity_apply, Real.logb_pos_iff one_lt_two (by linarith)]
  linarith

/-- Channel dispersion $(1 - (1 + \gamma)^{-2}) (\log_2 e)^2$ for complex AWGN channels. -/
def channelDispersion (γ : ℝ) : ℝ :=
  (1 - (1 + γ) ^ (-2 : ℤ)) * (Real.logb 2 (Real.exp 1)) ^ 2

/-- Definitional equality for `channelDispersion`. -/
theorem channelDispersion_def :
    channelDispersion = fun γ ↦
      (1 - (1 + γ) ^ (-2 : ℤ)) * (Real.logb 2 (Real.exp 1)) ^ 2 := by
  rfl

/-- Evaluation lemma for `channelDispersion`. -/
@[simp]
theorem channelDispersion_apply (γ : ℝ) :
    channelDispersion γ = (1 - (1 + γ) ^ (-2 : ℤ)) * (Real.logb 2 (Real.exp 1)) ^ 2 := by
  rfl

private lemma one_sub_zpow_neg_two_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < 1 - (1 + γ) ^ (-2 : ℤ) := by
  have h1 : (1 : ℝ) < 1 + γ := by linarith
  have h2 : (1 : ℝ) < (1 + γ) ^ (2 : ℕ) := one_lt_pow₀ h1 (by norm_num)
  have hinv : (1 + γ) ^ (-2 : ℤ) < 1 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ h2
  linarith

private lemma logb_two_exp_one_eq : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

/-- Channel dispersion is strictly positive for positive SNR. -/
theorem channelDispersion_pos_of_pos {γ : ℝ} (hγ : 0 < γ) : 0 < channelDispersion γ := by
  rw [channelDispersion_apply, logb_two_exp_one_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact mul_pos (one_sub_zpow_neg_two_pos hγ) (pow_pos (inv_pos.mpr hlog2) 2)

/-- Argument $(\mathcal{C}(\gamma) - b/l) / \sqrt{\mathcal{V}(\gamma)/l}$ entering the Gaussian
tail function in the short-packet decoding error approximation. -/
def shortPacketArg (b l γ : ℝ) : ℝ :=
  (shannonCapacity γ - b / l) / Real.sqrt (channelDispersion γ / l)

/-- Definitional equality for `shortPacketArg`. -/
theorem shortPacketArg_def :
    shortPacketArg = fun b l γ ↦
      (shannonCapacity γ - b / l) / Real.sqrt (channelDispersion γ / l) := by
  rfl

/-- Evaluation lemma for `shortPacketArg`. -/
@[simp]
theorem shortPacketArg_apply (b l γ : ℝ) :
    shortPacketArg b l γ = (shannonCapacity γ - b / l) / Real.sqrt (channelDispersion γ / l) := by
  rfl

private lemma shortPacketArg_eq_exp_form {b l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ) :
    shortPacketArg b l γ =
      Real.sqrt l *
        ((Real.log (1 + γ) - (b / l) * Real.log 2) /
          Real.sqrt (1 - Real.exp (-2 * Real.log (1 + γ)))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1γ : 0 < 1 + γ := by linarith
  have hz : (1 + γ) ^ (-2 : ℤ) = Real.exp (-2 * Real.log (1 + γ)) := by
    calc (1 + γ) ^ (-2 : ℤ)
        = ((1 + γ) ^ (2 : ℕ))⁻¹ := by
          rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      _ = ((Real.exp (Real.log (1 + γ))) ^ (2 : ℕ))⁻¹ := by rw [Real.exp_log h1γ]
      _ = (Real.exp (2 * Real.log (1 + γ)))⁻¹ := by rw [← Real.exp_nat_mul]; ring_nf
      _ = Real.exp (-2 * Real.log (1 + γ)) := by rw [← Real.exp_neg]; congr 1; ring
  have hdisp : 1 - (1 + γ) ^ (-2 : ℤ) = 1 - Real.exp (-2 * Real.log (1 + γ)) := by rw [hz]
  have hsqrt_disp : Real.sqrt (channelDispersion γ / l) =
      Real.sqrt (1 - Real.exp (-2 * Real.log (1 + γ))) / (Real.log 2 * Real.sqrt l) := by
    rw [channelDispersion_apply, logb_two_exp_one_eq, hdisp,
      show (1 - Real.exp (-2 * Real.log (1 + γ))) * (Real.log 2)⁻¹ ^ 2 / l =
        (1 - Real.exp (-2 * Real.log (1 + γ))) / ((Real.log 2) ^ 2 * l) by ring,
      Real.sqrt_div (by rw [← hdisp]; exact (one_sub_zpow_neg_two_pos hγ).le),
      Real.sqrt_mul (sq_nonneg (Real.log 2)), Real.sqrt_sq hlog2.le]
  rw [shortPacketArg_apply, shannonCapacity_apply, Real.logb, hsqrt_disp]
  have hs : Real.sqrt (1 - Real.exp (-2 * Real.log (1 + γ))) ≠ 0 := by
    rw [← hdisp]
    exact (Real.sqrt_pos.mpr (one_sub_zpow_neg_two_pos hγ)).ne'
  have hl_s : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp

private lemma strictMonoOn_reducedArg {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (fun u : ℝ ↦ (u - r) / Real.sqrt (1 - Real.exp (-2 * u))) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ (u - r) / Real.sqrt (1 - Real.exp (-2 * u))
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f
        ((1 * Real.sqrt (1 - Real.exp (-2 * u)) -
          (u - r) * (2 * Real.exp (-2 * u) / (2 * Real.sqrt (1 - Real.exp (-2 * u))))) /
          (Real.sqrt (1 - Real.exp (-2 * u))) ^ 2) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hden_pos : 0 < 1 - Real.exp (-2 * u) := by
      have : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hnum : HasDerivAt (fun x ↦ x - r) 1 u := (hasDerivAt_id u).sub_const r
    have hexp : HasDerivAt (fun x ↦ Real.exp (-2 * x)) (Real.exp (-2 * u) * (-2)) u := by
      simpa using ((hasDerivAt_id u).const_mul (-2)).exp
    have hrad : HasDerivAt (fun x ↦ 1 - Real.exp (-2 * x)) (2 * Real.exp (-2 * u)) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub hexp using 1
      ring
    have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (1 - Real.exp (-2 * x)))
        ((2 * Real.exp (-2 * u)) / (2 * Real.sqrt (1 - Real.exp (-2 * u)))) u :=
      hrad.sqrt hden_pos.ne'
    exact hnum.div hsqrt (Real.sqrt_pos.mpr hden_pos).ne'
  have hcont : ContinuousOn f (Set.Ioi 0) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  have hu_pos : 0 < u := hu
  have hden_pos : 0 < 1 - Real.exp (-2 * u) := by
    have : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hs_pos : 0 < Real.sqrt (1 - Real.exp (-2 * u)) := Real.sqrt_pos.mpr hden_pos
  rw [(hderiv u hu).deriv]
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have hexp_gt : 2 * u + 1 < Real.exp (2 * u) := Real.add_one_lt_exp (by linarith)
  have hmul : (2 * u + 1) * Real.exp (-2 * u) < 1 := by
    have hprod : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
      rw [← Real.exp_add, show (2 * u + -2 * u : ℝ) = 0 by ring, Real.exp_zero]
    calc (2 * u + 1) * Real.exp (-2 * u)
        < Real.exp (2 * u) * Real.exp (-2 * u) := mul_lt_mul_of_pos_right hexp_gt hexp_pos
      _ = 1 := hprod
  have hnum_pos :
      0 < 1 * Real.sqrt (1 - Real.exp (-2 * u)) -
        (u - r) * (2 * Real.exp (-2 * u) / (2 * Real.sqrt (1 - Real.exp (-2 * u)))) := by
    have hcomb :
        (1 * Real.sqrt (1 - Real.exp (-2 * u)) -
          (u - r) * (2 * Real.exp (-2 * u) / (2 * Real.sqrt (1 - Real.exp (-2 * u))))) *
            Real.sqrt (1 - Real.exp (-2 * u)) =
          1 - (1 + u - r) * Real.exp (-2 * u) := by
      let s : ℝ := Real.sqrt (1 - Real.exp (-2 * u))
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hsq : s * s = 1 - Real.exp (-2 * u) := Real.mul_self_sqrt hden_pos.le
      calc (1 * s - (u - r) * (2 * Real.exp (-2 * u) / (2 * s))) * s
          = s * s - (u - r) * ((2 * Real.exp (-2 * u)) / 2 * (s / s)) := by ring
        _ = (1 - Real.exp (-2 * u)) - (u - r) * (Real.exp (-2 * u) * 1) := by
            rw [hsq, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), div_self hs_ne]
        _ = 1 - (1 + u - r) * Real.exp (-2 * u) := by ring
    have hpos_rhs : 0 < 1 - (1 + u - r) * Real.exp (-2 * u) := by
      have hle : (1 + u - r) * Real.exp (-2 * u) < (2 * u + 1) * Real.exp (-2 * u) :=
        mul_lt_mul_of_pos_right (by linarith) hexp_pos
      linarith
    exact pos_of_mul_pos_left (hcomb ▸ hpos_rhs) hs_pos.le
  exact div_pos hnum_pos (pow_pos hs_pos 2)

/-- The short-packet Gaussian-tail argument is strictly increasing in positive SNR when `b ≥ 0`
and `l > 0`. -/
theorem strictMonoOn_shortPacketArg {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) :
    StrictMonoOn (shortPacketArg b l) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [shortPacketArg_eq_exp_form hl hx, shortPacketArg_eq_exp_form hl hy]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr hl)
  have hr : 0 ≤ (b / l) * Real.log 2 :=
    mul_nonneg (div_nonneg hb hl.le) (Real.log_pos one_lt_two).le
  have hux : Real.log (1 + x) ∈ Set.Ioi (0 : ℝ) :=
    Real.log_pos (by linarith [Set.mem_Ioi.mp hx])
  have huy : Real.log (1 + y) ∈ Set.Ioi (0 : ℝ) :=
    Real.log_pos (by linarith [Set.mem_Ioi.mp hy])
  have hlog_lt : Real.log (1 + x) < Real.log (1 + y) :=
    Real.log_lt_log (by linarith [Set.mem_Ioi.mp hx]) (by linarith)
  exact strictMonoOn_reducedArg hr hux huy hlog_lt

/-- Short-packet block error probability as a function of data bits `b`, packet length `l`, and
SNR `γ`, guarded to `1` on `γ ≤ 0` so unscheduled or zero-SNR transmissions fail with probability
`1`. -/
def shortPacketBler (b l γ : ℝ) : ℝ :=
  if γ ≤ 0 then 1 else ProbabilityTheory.gaussianQ (shortPacketArg b l γ)

/-- Definitional equality for `shortPacketBler`. -/
theorem shortPacketBler_def :
    shortPacketBler = fun b l γ ↦
      if γ ≤ 0 then 1 else ProbabilityTheory.gaussianQ (shortPacketArg b l γ) := by
  rfl

/-- Evaluation lemma for `shortPacketBler`. -/
@[simp]
theorem shortPacketBler_apply (b l γ : ℝ) :
    shortPacketBler b l γ =
      if γ ≤ 0 then 1 else ProbabilityTheory.gaussianQ (shortPacketArg b l γ) := by
  rfl

/-- On non-positive SNR, `shortPacketBler` equals `1`. -/
theorem shortPacketBler_of_nonpos {b l γ : ℝ} (hγ : γ ≤ 0) :
    shortPacketBler b l γ = 1 := by
  simp [hγ]

/-- On strictly positive SNR, `shortPacketBler` equals `gaussianQ (shortPacketArg b l γ)`. -/
theorem shortPacketBler_of_pos {b l γ : ℝ} (hγ : 0 < γ) :
    shortPacketBler b l γ = ProbabilityTheory.gaussianQ (shortPacketArg b l γ) := by
  simp [hγ.not_ge]

/-- The short-packet block error probability is at most `1`. -/
theorem shortPacketBler_le_one (b l γ : ℝ) : shortPacketBler b l γ ≤ 1 := by
  by_cases hγ : γ ≤ 0
  · simp [hγ]
  · simp only [shortPacketBler_apply, hγ, ↓reduceIte]
    exact (ProbabilityTheory.gaussianQ_lt_one _).le

/-- The short-packet block error probability is strictly positive. -/
theorem shortPacketBler_pos (b l γ : ℝ) : 0 < shortPacketBler b l γ := by
  by_cases hγ : γ ≤ 0
  · simp [hγ]
  · simp only [shortPacketBler_apply, hγ, ↓reduceIte]
    exact ProbabilityTheory.gaussianQ_pos _

/-- The short-packet block error probability is nonnegative. -/
theorem shortPacketBler_nonneg (b l γ : ℝ) : 0 ≤ shortPacketBler b l γ :=
  (shortPacketBler_pos b l γ).le

/-- For strictly positive SNR, the short-packet block error probability is strictly less than
`1`. -/
theorem shortPacketBler_lt_one_of_pos {b l γ : ℝ} (hγ : 0 < γ) :
    shortPacketBler b l γ < 1 := by
  rw [shortPacketBler_of_pos hγ]
  exact ProbabilityTheory.gaussianQ_lt_one _

/-- The short-packet block error probability is strictly decreasing in positive SNR when `b ≥ 0`
and `l > 0`. -/
theorem strictAntiOn_shortPacketBler {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) :
    StrictAntiOn (shortPacketBler b l) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [shortPacketBler_of_pos hx, shortPacketBler_of_pos hy]
  exact ProbabilityTheory.strictAnti_gaussianQ (strictMonoOn_shortPacketArg hb hl hx hy hxy)

/-- The short-packet block error probability is antitone on `[0, ∞)` when `b ≥ 0` and `l > 0`. -/
theorem antitoneOn_shortPacketBler {b l : ℝ} (hb : 0 ≤ b) (hl : 0 < l) :
    AntitoneOn (shortPacketBler b l) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [shortPacketBler_of_nonpos le_rfl]
    exact shortPacketBler_le_one b l y
  · exact (strictAntiOn_shortPacketBler hb hl).antitoneOn hx_pos
      (lt_of_lt_of_le hx_pos hxy) hxy

/-! ### 2. Multi-channel fading state space and weighted error matrix -/

section ChannelMatrix

/-- Best channel power gain $\max_{1 \le m \le M} g_m$ across the $M$ channels for a channel
state vector `g : Fin M → G`. -/
def bestChannelGain {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (g : Fin M → G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun m ↦ gain (g m))

/-- Definitional equality for `bestChannelGain`. -/
theorem bestChannelGain_def {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) :
    bestChannelGain (M := M) gain =
      fun g ↦ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ gain (g m)) := by
  rfl

/-- Evaluation lemma for `bestChannelGain`. -/
@[simp]
theorem bestChannelGain_apply {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (g : Fin M → G) :
    bestChannelGain gain g = Finset.univ.sup' Finset.univ_nonempty (fun m ↦ gain (g m)) := by
  rfl

/-- Every channel's gain is bounded above by `bestChannelGain`. -/
theorem le_bestChannelGain {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (g : Fin M → G)
    (m : Fin M) : gain (g m) ≤ bestChannelGain gain g :=
  Finset.le_sup' (fun m ↦ gain (g m)) (Finset.mem_univ m)

/-- If all channel gain states are strictly positive, then `bestChannelGain` is strictly
positive. -/
theorem bestChannelGain_pos {M : ℕ} [NeZero M] {G : Type*} {gain : G → ℝ}
    (hgain : ∀ s, 0 < gain s) (g : Fin M → G) : 0 < bestChannelGain gain g :=
  lt_of_lt_of_le (hgain (g 0)) (le_bestChannelGain gain g 0)

/-- If all channel gain states are nonnegative, then `bestChannelGain` is nonnegative. -/
theorem bestChannelGain_nonneg {M : ℕ} [NeZero M] {G : Type*} {gain : G → ℝ}
    (hgain : ∀ s, 0 ≤ gain s) (g : Fin M → G) : 0 ≤ bestChannelGain gain g :=
  (hgain (g 0)).trans (le_bestChannelGain gain g 0)

/-- Best-channel packet decoding error probability $\psi_i$ at channel state `g : Fin M → G` under
maximum transmit power `Pmax`, noise power `σSq`, data bits `b`, and packet length `l`. -/
def psiEntry {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (Pmax σSq b l : ℝ)
    (g : Fin M → G) : ℝ :=
  shortPacketBler b l (bestChannelGain gain g * Pmax / σSq)

/-- Definitional equality for `psiEntry`. -/
theorem psiEntry_def {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (Pmax σSq b l : ℝ) :
    psiEntry (M := M) gain Pmax σSq b l =
      fun g ↦ shortPacketBler b l (bestChannelGain gain g * Pmax / σSq) := by
  rfl

/-- Evaluation lemma for `psiEntry`. -/
@[simp]
theorem psiEntry_apply {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (Pmax σSq b l : ℝ)
    (g : Fin M → G) :
    psiEntry gain Pmax σSq b l g =
      shortPacketBler b l (bestChannelGain gain g * Pmax / σSq) := by
  rfl

/-- Every `psiEntry` is strictly positive. -/
theorem psiEntry_pos {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (Pmax σSq b l : ℝ)
    (g : Fin M → G) : 0 < psiEntry gain Pmax σSq b l g :=
  shortPacketBler_pos _ _ _

/-- Every `psiEntry` is nonnegative. -/
theorem psiEntry_nonneg {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (Pmax σSq b l : ℝ)
    (g : Fin M → G) : 0 ≤ psiEntry gain Pmax σSq b l g :=
  shortPacketBler_nonneg _ _ _

/-- Every `psiEntry` is at most `1`. -/
theorem psiEntry_le_one {M : ℕ} [NeZero M] {G : Type*} (gain : G → ℝ) (Pmax σSq b l : ℝ)
    (g : Fin M → G) : psiEntry gain Pmax σSq b l g ≤ 1 :=
  shortPacketBler_le_one _ _ _

/-- Under positive channel gains, power budget, and noise variance, `psiEntry` is strictly less
than `1`. -/
theorem psiEntry_lt_one {M : ℕ} [NeZero M] {G : Type*} {gain : G → ℝ} (hgain : ∀ s, 0 < gain s)
    {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq) (b l : ℝ) (g : Fin M → G) :
    psiEntry gain Pmax σSq b l g < 1 :=
  shortPacketBler_lt_one_of_pos (div_pos (mul_pos (bestChannelGain_pos hgain g) hP) hσ)

/-- Every `psiEntry` is bounded above by the supremum over all channel states. -/
theorem psiEntry_le_sup {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [Nonempty G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin M → G) :
    psiEntry gain Pmax σSq b l g ≤
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin M → G))
        (psiEntry (M := M) gain Pmax σSq b l) :=
  Finset.le_sup' (psiEntry (M := M) gain Pmax σSq b l) (Finset.mem_univ g)

/-- The infimum of `psiEntry` over all channel states is a lower bound on each entry. -/
theorem inf_le_psiEntry {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [Nonempty G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (g : Fin M → G) :
    Finset.univ.inf' (Finset.univ_nonempty (α := Fin M → G))
        (psiEntry (M := M) gain Pmax σSq b l) ≤
      psiEntry gain Pmax σSq b l g :=
  Finset.inf'_le (psiEntry (M := M) gain Pmax σSq b l) (Finset.mem_univ g)

/-- Uniform upper bound `ψ_max < 1` on `psiEntry` across all channel state vectors. -/
theorem sup_psiEntry_lt_one {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [Nonempty G]
    {gain : G → ℝ} (hgain : ∀ s, 0 < gain s) {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq)
    (b l : ℝ) :
    Finset.univ.sup' (Finset.univ_nonempty (α := Fin M → G))
        (psiEntry (M := M) gain Pmax σSq b l) < 1 :=
  (Finset.sup'_lt_iff (Finset.univ_nonempty (α := Fin M → G))).mpr fun g _ ↦
    psiEntry_lt_one hgain hP hσ b l g

/-- Uniform lower bound `0 < ψ_min` on `psiEntry` across all channel state vectors. -/
theorem inf_psiEntry_pos {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [Nonempty G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) :
    0 < Finset.univ.inf' (Finset.univ_nonempty (α := Fin M → G))
        (psiEntry (M := M) gain Pmax σSq b l) :=
  (Finset.lt_inf'_iff (Finset.univ_nonempty (α := Fin M → G))).mpr fun g _ ↦
    psiEntry_pos gain Pmax σSq b l g

/-- Diagonal error probability matrix $\mathbf{\Psi} = \mathrm{diag}(\psi_1, \dots, \psi_{H^M})$.
-/
def psiMatrix {M : ℕ} [NeZero M] {G : Type*} [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) : Matrix (Fin M → G) (Fin M → G) ℝ :=
  Matrix.diagonal (psiEntry gain Pmax σSq b l)

/-- Definitional equality for `psiMatrix`. -/
theorem psiMatrix_def {M : ℕ} [NeZero M] {G : Type*} [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) :
    psiMatrix (M := M) gain Pmax σSq b l = Matrix.diagonal (psiEntry gain Pmax σSq b l) := by
  rfl

/-- Entrywise evaluation lemma for `psiMatrix`. -/
@[simp]
theorem psiMatrix_apply {M : ℕ} [NeZero M] {G : Type*} [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (g₁ g₂ : Fin M → G) :
    psiMatrix gain Pmax σSq b l g₁ g₂ =
      if g₁ = g₂ then psiEntry gain Pmax σSq b l g₁ else 0 := by
  rw [psiMatrix_def, Matrix.diagonal_apply]

/-- Weighted Markov fading transition matrix $\mathbf{\Psi}\mathbf{M}_n$. -/
def weightedChannelMatrix {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ) :
    Matrix (Fin M → G) (Fin M → G) ℝ :=
  psiMatrix gain Pmax σSq b l * Mmat

/-- Definitional equality for `weightedChannelMatrix`. -/
theorem weightedChannelMatrix_def {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ) :
    weightedChannelMatrix gain Pmax σSq b l Mmat = psiMatrix gain Pmax σSq b l * Mmat := by
  rfl

/-- Entrywise evaluation lemma for `weightedChannelMatrix`. -/
@[simp]
theorem weightedChannelMatrix_apply {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ)
    (g₁ g₂ : Fin M → G) :
    weightedChannelMatrix gain Pmax σSq b l Mmat g₁ g₂ =
      psiEntry gain Pmax σSq b l g₁ * Mmat g₁ g₂ := by
  rw [weightedChannelMatrix_def, psiMatrix_def, Matrix.diagonal_mul]

/-- If `Mmat` is entrywise nonnegative, then `weightedChannelMatrix` is entrywise nonnegative. -/
theorem weightedChannelMatrix_nonneg {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ}
    (hM : ∀ g₁ g₂, 0 ≤ Mmat g₁ g₂) (g₁ g₂ : Fin M → G) :
    0 ≤ weightedChannelMatrix gain Pmax σSq b l Mmat g₁ g₂ := by
  rw [weightedChannelMatrix_apply]
  exact mul_nonneg (psiEntry_nonneg gain Pmax σSq b l g₁) (hM g₁ g₂)

/-- Every power of `weightedChannelMatrix` is entrywise nonnegative when `Mmat` is entrywise
nonnegative. -/
theorem pow_weightedChannelMatrix_nonneg {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [DecidableEq G] (gain : G → ℝ) (Pmax σSq b l : ℝ) {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ}
    (hM : ∀ g₁ g₂, 0 ≤ Mmat g₁ g₂) (k : ℕ) (g₁ g₂ : Fin M → G) :
    0 ≤ ((weightedChannelMatrix gain Pmax σSq b l Mmat) ^ k) g₁ g₂ :=
  Matrix.pow_apply_nonneg (weightedChannelMatrix_nonneg gain Pmax σSq b l hM) k g₁ g₂

/-- Channel stability radius $\lambda_n = \rho(\mathbf{\Psi}\mathbf{M}_n)$. -/
def channelStabilityRadius {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ) : ℝ :=
  Matrix.perronRoot (weightedChannelMatrix gain Pmax σSq b l Mmat)

/-- Definitional equality for `channelStabilityRadius`. -/
theorem channelStabilityRadius_def {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ) :
    channelStabilityRadius gain Pmax σSq b l Mmat =
      Matrix.perronRoot (weightedChannelMatrix gain Pmax σSq b l Mmat) := by
  rfl

/-- The channel stability radius is always nonnegative. -/
theorem channelStabilityRadius_nonneg {M : ℕ} [NeZero M] {G : Type*} [Fintype G] [DecidableEq G]
    (gain : G → ℝ) (Pmax σSq b l : ℝ) (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ) :
    0 ≤ channelStabilityRadius gain Pmax σSq b l Mmat :=
  Matrix.perronRoot_nonneg _

/-- For a row-stochastic channel transition matrix `Mmat`, the channel stability radius is
strictly positive. -/
theorem channelStabilityRadius_pos_of_stochastic {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] (gain : G → ℝ) (Pmax σSq b l : ℝ)
    {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ} (hM_nn : ∀ g₁ g₂, 0 ≤ Mmat g₁ g₂)
    (hM_row : ∀ g₁, ∑ g₂, Mmat g₁ g₂ = 1) :
    0 < channelStabilityRadius gain Pmax σSq b l Mmat := by
  let ψmin : ℝ :=
    Finset.univ.inf' (Finset.univ_nonempty (α := Fin M → G))
      (psiEntry (M := M) gain Pmax σSq b l)
  have hψmin_pos : 0 < ψmin := inf_psiEntry_pos gain Pmax σSq b l
  have hrow : ∀ g₁, ψmin ≤ ∑ g₂, weightedChannelMatrix gain Pmax σSq b l Mmat g₁ g₂ := by
    intro g₁
    have hsum : ∑ g₂, weightedChannelMatrix gain Pmax σSq b l Mmat g₁ g₂ =
        psiEntry gain Pmax σSq b l g₁ := by
      simp only [weightedChannelMatrix_apply, ← Finset.mul_sum, hM_row g₁, mul_one]
    rw [hsum]
    exact inf_le_psiEntry gain Pmax σSq b l g₁
  rw [channelStabilityRadius_def]
  exact lt_of_lt_of_le hψmin_pos
    (Matrix.le_perronRoot_of_le_rowSum (weightedChannelMatrix_nonneg gain Pmax σSq b l hM_nn)
      hψmin_pos.le hrow)

/-- For a row-stochastic channel transition matrix `Mmat` under positive channel gains, power
budget, and noise variance, the channel stability radius is strictly less than `1`. -/
theorem channelStabilityRadius_lt_one_of_stochastic {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] {gain : G → ℝ} (hgain : ∀ s, 0 < gain s)
    {Pmax σSq : ℝ} (hP : 0 < Pmax) (hσ : 0 < σSq) (b l : ℝ)
    {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ} (hM_nn : ∀ g₁ g₂, 0 ≤ Mmat g₁ g₂)
    (hM_row : ∀ g₁, ∑ g₂, Mmat g₁ g₂ = 1) :
    channelStabilityRadius gain Pmax σSq b l Mmat < 1 := by
  let ψmax : ℝ :=
    Finset.univ.sup' (Finset.univ_nonempty (α := Fin M → G))
      (psiEntry (M := M) gain Pmax σSq b l)
  have hψmax_lt : ψmax < 1 := sup_psiEntry_lt_one hgain hP hσ b l
  let θ : ℝ := (1 + ψmax) / 2
  have hψmax_lt_θ : ψmax < θ := by dsimp [θ]; linarith
  have hθ_lt_one : θ < 1 := by dsimp [θ]; linarith
  have hrow : ∀ g₁, ∑ g₂, ((weightedChannelMatrix gain Pmax σSq b l Mmat) ^ 1) g₁ g₂ < θ := by
    intro g₁
    rw [pow_one]
    have hsum : ∑ g₂, weightedChannelMatrix gain Pmax σSq b l Mmat g₁ g₂ =
        psiEntry gain Pmax σSq b l g₁ := by
      simp only [weightedChannelMatrix_apply, ← Finset.mul_sum, hM_row g₁, mul_one]
    rw [hsum]
    exact lt_of_le_of_lt (psiEntry_le_sup gain Pmax σSq b l g₁) hψmax_lt_θ
  have hpow_lt :
      channelStabilityRadius gain Pmax σSq b l Mmat ^ 1 < θ := by
    rw [channelStabilityRadius_def]
    exact Matrix.perronRoot_lt_of_pow_rowSum_lt
      (weightedChannelMatrix_nonneg gain Pmax σSq b l hM_nn) one_pos hrow
  rw [pow_one] at hpow_lt
  exact hpow_lt.trans hθ_lt_one

/-- Subcritical geometric decay of row sums of `(Ψ * M_n)^k` for any `θ > λ_n`. -/
theorem exists_pow_weightedChannelMatrix_sum_le {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [DecidableEq G] (gain : G → ℝ) (Pmax σSq b l : ℝ)
    (Mmat : Matrix (Fin M → G) (Fin M → G) ℝ) {θ : ℝ}
    (hθ : channelStabilityRadius gain Pmax σSq b l Mmat < θ) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) θ, ∀ (k : ℕ) (i : Fin M → G),
      ∑ j, ((weightedChannelMatrix gain Pmax σSq b l Mmat) ^ k) i j ≤ C * ρ ^ k := by
  rw [channelStabilityRadius_def] at hθ
  obtain ⟨C₀, hC₀, ρ, hρ, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
  let C : ℝ := ((Fintype.card (Fin M → G) : ℝ) + 1) * C₀
  have hC : 0 < C := mul_pos (by positivity) hC₀
  refine ⟨C, hC, ρ, hρ, fun k i ↦ ?_⟩
  have hterm : ∀ j : Fin M → G,
      ((weightedChannelMatrix gain Pmax σSq b l Mmat) ^ k) i j ≤ C₀ * ρ ^ k :=
    fun j ↦ (le_abs_self _).trans (hbound k i j)
  calc ∑ j, ((weightedChannelMatrix gain Pmax σSq b l Mmat) ^ k) i j
      ≤ ∑ _j : Fin M → G, C₀ * ρ ^ k := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Fintype.card (Fin M → G) : ℝ) * C₀ * ρ ^ k := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C * ρ ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.1.le k)
        dsimp [C]
        linarith

private lemma pow_pos_of_weighted_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k i j, 0 < (A ^ k) i j → 0 < ((Matrix.diagonal d * A) ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    simpa using hij
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij ⊢
    have hnn_A : ∀ l, 0 ≤ (A ^ k) i l * A l j := fun l ↦
      mul_nonneg (Matrix.pow_apply_nonneg hA k i l) (hA l j)
    obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦ hnn_A l).mp hij
    have hAk_pos : 0 < (A ^ k) i l := by
      by_contra! hle
      have : (A ^ k) i l = 0 := le_antisymm hle (Matrix.pow_apply_nonneg hA k i l)
      simp [this] at hl
    have hA_pos : 0 < A l j := by
      by_contra! hle
      have : A l j = 0 := le_antisymm hle (hA l j)
      simp [this] at hl
    have hB_nn : ∀ x y, 0 ≤ (Matrix.diagonal d * A) x y := fun x y ↦ by
      rw [Matrix.diagonal_mul]
      exact mul_nonneg (hd x).le (hA x y)
    have hnn_B : ∀ m, 0 ≤ ((Matrix.diagonal d * A) ^ k) i m * (Matrix.diagonal d * A) m j :=
      fun m ↦ mul_nonneg (Matrix.pow_apply_nonneg hB_nn k i m) (hB_nn m j)
    refine (Finset.sum_pos_iff_of_nonneg fun m _ ↦ hnn_B m).mpr ⟨l, Finset.mem_univ l, ?_⟩
    have hBl : 0 < (Matrix.diagonal d * A) l j := by
      rw [Matrix.diagonal_mul]
      exact mul_pos (hd l) hA_pos
    exact mul_pos (ih i l hAk_pos) hBl

/-- If `Mmat` is irreducible, then `weightedChannelMatrix gain Pmax σSq b l Mmat` is
irreducible. -/
theorem isIrreducible_weightedChannelMatrix {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [DecidableEq G] (gain : G → ℝ) (Pmax σSq b l : ℝ)
    {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ} (hM : Mmat.IsIrreducible) :
    (weightedChannelMatrix gain Pmax σSq b l Mmat).IsIrreducible := by
  have hB_nn : ∀ i j, 0 ≤ weightedChannelMatrix gain Pmax σSq b l Mmat i j :=
    weightedChannelMatrix_nonneg gain Pmax σSq b l hM.nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hB_nn]
  intro i j
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).mp hM i j
  refine ⟨k, hk_pos, ?_⟩
  rw [weightedChannelMatrix_def, psiMatrix_def]
  exact pow_pos_of_weighted_pos (psiEntry gain Pmax σSq b l)
    (psiEntry_pos gain Pmax σSq b l) hM.nonneg k i j hk

/-- When `Mmat` is irreducible and `G` is nonempty, `weightedChannelMatrix` has a strictly
positive stability radius and a strictly positive right Perron eigenvector. -/
theorem exists_pos_eigenvector_weightedChannelMatrix {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] (gain : G → ℝ) (Pmax σSq b l : ℝ)
    {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ} (hM : Mmat.IsIrreducible) :
    0 < channelStabilityRadius gain Pmax σSq b l Mmat ∧
      ∃ v : (Fin M → G) → ℝ, (∀ i, 0 < v i) ∧
        weightedChannelMatrix gain Pmax σSq b l Mmat *ᵥ v =
          channelStabilityRadius gain Pmax σSq b l Mmat • v := by
  have hB : (weightedChannelMatrix gain Pmax σSq b l Mmat).IsIrreducible :=
    isIrreducible_weightedChannelMatrix gain Pmax σSq b l hM
  obtain ⟨r, hr, v, hv_pos, hBv⟩ := hB.exists_mulVec_eq_smul
  have hreq : channelStabilityRadius gain Pmax σSq b l Mmat = r := by
    rw [channelStabilityRadius_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hB hr.le hv_pos hBv
  exact ⟨hreq ▸ hr, v, hv_pos, hreq ▸ hBv⟩

/-- When `Mmat` is irreducible and `G` is nonempty, every row sum of `(Ψ * M_n)^k` grows at
least as fast as `c * λ_n ^ k` for a uniform positive constant `c > 0`. -/
theorem weightedChannelMatrix_pow_one_ge {M : ℕ} [NeZero M] {G : Type*} [Fintype G]
    [Nonempty G] [DecidableEq G] (gain : G → ℝ) (Pmax σSq b l : ℝ)
    {Mmat : Matrix (Fin M → G) (Fin M → G) ℝ} (hM : Mmat.IsIrreducible) :
    ∃ c > 0, ∀ (k : ℕ) (i : Fin M → G),
      c * channelStabilityRadius gain Pmax σSq b l Mmat ^ k ≤
        ∑ j, ((weightedChannelMatrix gain Pmax σSq b l Mmat) ^ k) i j := by
  obtain ⟨hlam_pos, v, hv_pos, hBv⟩ :=
    exists_pos_eigenvector_weightedChannelMatrix gain Pmax σSq b l hM
  let B := weightedChannelMatrix gain Pmax σSq b l Mmat
  let lam := channelStabilityRadius gain Pmax σSq b l Mmat
  have hB_nn : ∀ i j, 0 ≤ B i j := weightedChannelMatrix_nonneg gain Pmax σSq b l hM.nonneg
  have hpow_mulVec : ∀ k : ℕ, B ^ k *ᵥ v = lam ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, ← pow_succ]
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hv_pos j
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le hvmin_pos
    ((Finset.inf'_le v (Finset.mem_univ (Classical.arbitrary _))).trans
      (Finset.le_sup' v (Finset.mem_univ (Classical.arbitrary _))))
  refine ⟨vmin / vmax, div_pos hvmin_pos hvmax_pos, fun k i ↦ ?_⟩
  have hlam_nn : 0 ≤ lam ^ k := pow_nonneg hlam_pos.le k
  have hrow_eq : ∑ j, (B ^ k) i j * v j = lam ^ k * v i := by
    have := congrFun (hpow_mulVec k) i
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
  have hlower : vmin * lam ^ k ≤ lam ^ k * v i := by
    rw [mul_comm vmin (lam ^ k)]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ i)) hlam_nn
  have hupper : ∑ j, (B ^ k) i j * v j ≤ vmax * ∑ j, (B ^ k) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm vmax ((B ^ k) i j)]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ j))
      (Matrix.pow_apply_nonneg hB_nn k i j)
  calc (vmin / vmax) * lam ^ k
      = (vmin * lam ^ k) / vmax := by ring
    _ ≤ (vmax * ∑ j, (B ^ k) i j) / vmax :=
        div_le_div_of_nonneg_right (hlower.trans (hrow_eq ▸ hupper)) hvmax_pos.le
    _ = ∑ j, (B ^ k) i j := by
        rw [mul_div_cancel_left₀ _ hvmax_pos.ne']

end ChannelMatrix

end Papers.arxiv_2205_12267

end

end

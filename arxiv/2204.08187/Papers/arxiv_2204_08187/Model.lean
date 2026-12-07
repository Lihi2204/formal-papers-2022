module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Bai, Saurabh Amin, Xudong Wang, Li
   Jin, "Securing Signal-free Intersections against Strategic Jamming Attacks: A Macroscopic
   Approach", arXiv:2204.08187, https://arxiv.org/abs/2204.08187v2. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FinCases

/-!
# Trajectory Coordination, Piecewise-Deterministic Queuing, and Security Game Models

This module formalizes the physical and game-theoretic models under standard Lean axioms for a
signal-free intersection subject to strategic vehicle-to-infrastructure jamming attacks:

- **Microscopic trajectory coordination**: longitudinal kinematics (`nextPosition`, `nextVelocity`),
  safety spacing (`IsSafeSpacing`), two-step disturbance-rejection control (`trackingControl`),
  closed-loop tracking error bounds, saturation capacity (`saturationCapacity`), and the jamming
  capacity discount ratio (`discountRatio`).
- **Piecewise-deterministic queuing (PDQ) fluid model**: the two-state continuous-time Markov chain
  (`modeRateMatrix`, `stationaryModeProb`, `stationaryModeSimplex`), mode-dependent queue drift
  (`queueDrift`), ergodic capacity (`ergodicCapacity`), stationary Kolmogorov balance equations and
  improper-integral mean (`fluidDecayRate`, `stationaryFluidCdfZero`, `stationaryFluidCdfOne`,
  `stationaryFluidTail`, `stationaryFluidMean`), displayed queuing-cost formula and extended-real
  delay functional (`meanQueueFormula`, `meanQueueLength`), and derivatives and strict convexity in
  $\lambda$, $f$, and $\mu$.
- **Strategic security games**: technological investment cost (`saturationTechCost`), extended-real
  utilities, compact strategy sets, two-player payoffs, and pure-strategy Nash equilibrium
  characterizations for saturation-rate selection (`attackerSaturationUtility`,
  `operatorSaturationUtility`, `saturationStrategySet`, `saturationGamePayoff`,
  `IsSaturationNashEquilibrium`) and recovery-rate selection (`attackerRecoveryUtility`,
  `operatorRecoveryUtility`, `recoveryStrategySet`, `recoveryGamePayoff`,
  `IsRecoveryNashEquilibrium`).

## Main declarations

- `Papers.arxiv_2204_08187.nextPosition`, `Papers.arxiv_2204_08187.nextVelocity`,
  `Papers.arxiv_2204_08187.IsSafeSpacing`, `Papers.arxiv_2204_08187.trackingControl`,
  `Papers.arxiv_2204_08187.saturationCapacity`, `Papers.arxiv_2204_08187.discountRatio`.
- `Papers.arxiv_2204_08187.modeRateMatrix`, `Papers.arxiv_2204_08187.stationaryModeProb`,
  `Papers.arxiv_2204_08187.stationaryModeSimplex`, `Papers.arxiv_2204_08187.queueDrift`,
  `Papers.arxiv_2204_08187.ergodicCapacity`, `Papers.arxiv_2204_08187.stationaryFluidMean`,
  `Papers.arxiv_2204_08187.meanQueueFormula`, `Papers.arxiv_2204_08187.meanQueueLength`.
- `Papers.arxiv_2204_08187.saturationTechCost`,
  `Papers.arxiv_2204_08187.attackerSaturationUtility`,
  `Papers.arxiv_2204_08187.operatorSaturationUtility`,
  `Papers.arxiv_2204_08187.IsSaturationNashEquilibrium`,
  `Papers.arxiv_2204_08187.attackerRecoveryUtility`,
  `Papers.arxiv_2204_08187.operatorRecoveryUtility`,
  `Papers.arxiv_2204_08187.IsRecoveryNashEquilibrium`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.08187v2`):

- Section II-A (lines 111–161): `nextPosition` through `discountRatio_lt_one`.
- Section II-B (lines 162–200): `modeRateMatrix` through `strictConvexOn_meanQueueFormula_recovery`.
- Section III-A (lines 204–231): `saturationTechCost` through
  `isRecoveryNashEquilibrium_iff_isNashEquilibriumOn`.

## Formalization Notes

- In `arXiv:2204.08187v2` Section II-B (lines 193–199), the displayed formula for
  $\bar{X}(\lambda, \mu, f)$ carries prefactor $\frac{\lambda}{\mu}$ (`meanQueueFormula`), whereas
  the unconditional stationary mean of the cited Kulkarni (1997) two-state fluid queue carries
  prefactor $\frac{\lambda}{\lambda + \mu}$ (`stationaryFluidMean` and
  `integral_stationaryFluidTail_Ioi`). They differ by the factor $\frac{\lambda + \mu}{\mu} > 1$
  (`meanQueueFormula_eq_mul_stationaryFluidMean`, `stationaryFluidMean_lt_meanQueueFormula`);
  Section III analyzes `meanQueueLength`.
-/

@[expose] public section

namespace Papers.arxiv_2204_08187

/-! ### Section II-A: Trajectory-Based Coordination Model -/

/-- Discrete-time longitudinal position update $s(t + 1) = s(t) + v(t)\delta$. -/
def nextPosition (s v δ : ℝ) : ℝ := s + v * δ

/-- Definitional expansion of `nextPosition`. -/
theorem nextPosition_def (s v δ : ℝ) : nextPosition s v δ = s + v * δ := rfl

/-- Discrete-time velocity update $v(t + 1) = v(t) + u(t)\delta + w(t)$. -/
def nextVelocity (v u δ w : ℝ) : ℝ := v + u * δ + w

/-- Definitional expansion of `nextVelocity`. -/
theorem nextVelocity_def (v u δ w : ℝ) : nextVelocity v u δ w = v + u * δ + w := rfl

/-- Inter-vehicle safety spacing constraint $s_{i-1} - s_i \ge d + \beta v_i$. -/
def IsSafeSpacing (d β sPrev sCurr vCurr : ℝ) : Prop := d + β * vCurr ≤ sPrev - sCurr

/-- Definitional equality for `IsSafeSpacing`. -/
theorem isSafeSpacing_def (d β sPrev sCurr vCurr : ℝ) :
    IsSafeSpacing d β sPrev sCurr vCurr = (d + β * vCurr ≤ sPrev - sCurr) := rfl

/-- Logical characterization of `IsSafeSpacing`. -/
@[simp, grind =]
theorem isSafeSpacing_iff {d β sPrev sCurr vCurr : ℝ} :
    IsSafeSpacing d β sPrev sCurr vCurr ↔ d + β * vCurr ≤ sPrev - sCurr := Iff.rfl

/-- Two-step disturbance-rejection tracking control
$u_i(t) = \frac{1}{\delta}\left(\frac{\bar{s}_i(t+2) - (s_i(t) + v_i(t)\delta)}{\delta} -
v_i(t)\right)$. -/
noncomputable def trackingControl (sRefNextTwo s v δ : ℝ) : ℝ :=
  ((sRefNextTwo - (s + v * δ)) / δ - v) / δ

/-- Definitional expansion of `trackingControl`. -/
theorem trackingControl_def (sRefNextTwo s v δ : ℝ) :
    trackingControl sRefNextTwo s v δ = ((sRefNextTwo - (s + v * δ)) / δ - v) / δ := rfl

/-- One-step closed-loop velocity under `trackingControl` for $\delta \ne 0$. -/
theorem nextVelocity_trackingControl {sRefNextTwo s v δ w : ℝ} (hδ : δ ≠ 0) :
    nextVelocity v (trackingControl sRefNextTwo s v δ) δ w =
      (sRefNextTwo - nextPosition s v δ) / δ + w := by
  rw [nextVelocity_def, trackingControl_def, nextPosition_def, div_mul_cancel₀ _ hδ]; ring

/-- Two-step closed-loop position under `trackingControl` equals $\bar{s}(t + 2) + w(t)\delta$
whenever $\delta \ne 0$. -/
theorem twoStep_nextPosition_trackingControl {sRefNextTwo s v δ w : ℝ} (hδ : δ ≠ 0) :
    nextPosition (nextPosition s v δ)
      (nextVelocity v (trackingControl sRefNextTwo s v δ) δ w) δ = sRefNextTwo + w * δ := by
  rw [nextVelocity_trackingControl hδ, nextPosition_def (nextPosition s v δ), add_mul,
    div_mul_cancel₀ _ hδ]; ring

/-- Two-step closed-loop tracking error bound $|\hat{s}(t + 2) - \bar{s}(t + 2)| \le \varepsilon
\delta$ for $\delta > 0$ and $|w| \le \varepsilon$. -/
theorem abs_twoStep_nextPosition_sub_le {sRefNextTwo s v δ w ε : ℝ} (hδ : 0 < δ) (hw : |w| ≤ ε) :
    |nextPosition (nextPosition s v δ)
        (nextVelocity v (trackingControl sRefNextTwo s v δ) δ w) δ - sRefNextTwo| ≤ ε * δ := by
  rw [twoStep_nextPosition_trackingControl hδ.ne', add_sub_cancel_left, abs_mul, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_right hw hδ.le

/-- Sufficient reference headway $\bar{s}_{i-1}(t+2) - \bar{s}_i(t+2) \ge 2\varepsilon\delta + d +
\beta \bar{v}$ ensuring `IsSafeSpacing` at step $t + 2$ under bounded disturbances and speed. -/
theorem isSafeSpacing_of_ref_headway {d β sRefPrev sPrev vPrev wPrev sRefCurr sCurr vCurr wCurr
    vCurrTwo vBar δ ε : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hwPrev : |wPrev| ≤ ε) (hwCurr : |wCurr| ≤ ε)
    (hv : vCurrTwo ≤ vBar) (href : 2 * ε * δ + d + β * vBar ≤ sRefPrev - sRefCurr) :
    IsSafeSpacing d β
      (nextPosition (nextPosition sPrev vPrev δ)
        (nextVelocity vPrev (trackingControl sRefPrev sPrev vPrev δ) δ wPrev) δ)
      (nextPosition (nextPosition sCurr vCurr δ)
        (nextVelocity vCurr (trackingControl sRefCurr sCurr vCurr δ) δ wCurr) δ)
      vCurrTwo := by
  rw [isSafeSpacing_iff, twoStep_nextPosition_trackingControl hδ.ne',
    twoStep_nextPosition_trackingControl hδ.ne']
  have hw_diff : -(2 * ε) * δ ≤ (wPrev - wCurr) * δ :=
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hwPrev).1, (abs_le.mp hwCurr).2]) hδ.le
  linarith [mul_le_mul_of_nonneg_left hv hβ]

/-- Homogeneous intersection saturation flow capacity
$f = \frac{\bar{v}}{2\varepsilon\delta^2 + d + \beta\bar{v}}$. -/
noncomputable def saturationCapacity (vBar ε δ d β : ℝ) : ℝ :=
  vBar / (2 * ε * δ ^ 2 + d + β * vBar)

/-- Definitional expansion of `saturationCapacity`. -/
theorem saturationCapacity_def (vBar ε δ d β : ℝ) :
    saturationCapacity vBar ε δ d β = vBar / (2 * ε * δ ^ 2 + d + β * vBar) := rfl

/-- Strict positivity of `saturationCapacity` for positive speed and effective headway. -/
theorem saturationCapacity_pos {vBar ε δ d β : ℝ} (hv : 0 < vBar)
    (hden : 0 < 2 * ε * δ ^ 2 + d + β * vBar) :
    0 < saturationCapacity vBar ε δ d β := div_pos hv hden

/-- Strict monotonicity of `saturationCapacity` in nominal speed $\bar{v} \in (0, \infty)$ when
$2\varepsilon\delta^2 + d > 0$ and $\beta \ge 0$. -/
theorem strictMonoOn_saturationCapacity_speed {ε δ d β : ℝ} (h₀ : 0 < 2 * ε * δ ^ 2 + d)
    (hβ : 0 ≤ β) : StrictMonoOn (fun vBar ↦ saturationCapacity vBar ε δ d β) (Set.Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [Set.mem_Ioi] at hv₁ hv₂; dsimp only; rw [saturationCapacity_def, saturationCapacity_def]
  have hd₁ : 0 < 2 * ε * δ ^ 2 + d + β * v₁ := add_pos_of_pos_of_nonneg h₀ (mul_nonneg hβ hv₁.le)
  have hd₂ : 0 < 2 * ε * δ ^ 2 + d + β * v₂ := add_pos_of_pos_of_nonneg h₀ (mul_nonneg hβ hv₂.le)
  rw [div_lt_div_iff₀ hd₁ hd₂]; nlinarith

/-- Strict antitonicity of `saturationCapacity` in static spacing $d \in [0, \infty)$ when
$\bar{v} > 0$ and $2\varepsilon\delta^2 + \beta\bar{v} > 0$. -/
theorem strictAntiOn_saturationCapacity_spacing {vBar ε δ β : ℝ} (hv : 0 < vBar)
    (hpos : 0 < 2 * ε * δ ^ 2 + β * vBar) :
    StrictAntiOn (fun d ↦ saturationCapacity vBar ε δ d β) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [Set.mem_Ici] at hd₁ hd₂; dsimp only; rw [saturationCapacity_def, saturationCapacity_def]
  exact div_lt_div_of_pos_left hv (by linarith) (by linarith)

/-- Strict antitonicity of `saturationCapacity` in step size $\delta \in [0, \infty)$ when
$\bar{v} > 0$, $\varepsilon > 0$, and $d + \beta\bar{v} > 0$. -/
theorem strictAntiOn_saturationCapacity_step {vBar ε d β : ℝ} (hv : 0 < vBar) (hε : 0 < ε)
    (hdb : 0 < d + β * vBar) :
    StrictAntiOn (fun δ ↦ saturationCapacity vBar ε δ d β) (Set.Ici 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  rw [Set.mem_Ici] at hδ₁ hδ₂; dsimp only; rw [saturationCapacity_def, saturationCapacity_def]
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hδ₁, abs_of_nonneg hδ₂]; exact hlt)
  exact div_lt_div_of_pos_left hv (by nlinarith [sq_nonneg δ₁]) (by nlinarith)

/-- Increasing step size from $\delta \ge 0$ to $\delta' > \delta$ strictly reduces capacity. -/
theorem saturationCapacity_lt_of_step_lt {vBar ε δ δ' d β : ℝ} (hv : 0 < vBar) (hε : 0 < ε)
    (hdb : 0 < d + β * vBar) (hδ : 0 ≤ δ) (hδ' : δ < δ') :
    saturationCapacity vBar ε δ' d β < saturationCapacity vBar ε δ d β :=
  strictAntiOn_saturationCapacity_step hv hε hdb hδ (hδ.trans hδ'.le) hδ'

/-- Jamming capacity discount ratio
$\eta = \frac{2\varepsilon\delta^2 + d + \beta\bar{v}}{2\varepsilon(\delta')^2 + d +
\beta\bar{v}}$. -/
noncomputable def discountRatio (vBar ε δ δ' d β : ℝ) : ℝ :=
  (2 * ε * δ ^ 2 + d + β * vBar) / (2 * ε * δ' ^ 2 + d + β * vBar)

/-- Definitional expansion of `discountRatio`. -/
theorem discountRatio_def (vBar ε δ δ' d β : ℝ) :
    discountRatio vBar ε δ δ' d β =
      (2 * ε * δ ^ 2 + d + β * vBar) / (2 * ε * δ' ^ 2 + d + β * vBar) := rfl

/-- Ratio $f' / f$ of degraded to nominal saturation capacity equals `discountRatio`. -/
theorem saturationCapacity_div_eq_discountRatio {vBar ε δ δ' d β : ℝ} (hv : vBar ≠ 0) :
    saturationCapacity vBar ε δ' d β / saturationCapacity vBar ε δ d β =
      discountRatio vBar ε δ δ' d β := by
  rw [saturationCapacity_def, saturationCapacity_def, discountRatio_def,
    div_div_div_cancel_left₀ _ _ hv]

/-- Degraded saturation capacity factors as $f' = \eta f$. -/
theorem saturationCapacity_attacked_eq_mul {vBar ε δ δ' d β : ℝ}
    (hden : 2 * ε * δ ^ 2 + d + β * vBar ≠ 0) :
    saturationCapacity vBar ε δ' d β =
      discountRatio vBar ε δ δ' d β * saturationCapacity vBar ε δ d β := by
  rw [saturationCapacity_def, saturationCapacity_def, discountRatio_def, div_mul_div_comm,
    mul_comm (2 * ε * δ ^ 2 + d + β * vBar), mul_div_mul_right _ _ hden]

/-- Algebraic decomposition $\eta = 1 - \frac{2\varepsilon((\delta')^2 -
\delta^2)}{2\varepsilon(\delta')^2 + d + \beta\bar{v}}$. -/
theorem discountRatio_eq_one_sub {vBar ε δ δ' d β : ℝ} (hden' : 2 * ε * δ' ^ 2 + d + β * vBar ≠ 0) :
    discountRatio vBar ε δ δ' d β =
      1 - 2 * ε * (δ' ^ 2 - δ ^ 2) / (2 * ε * δ' ^ 2 + d + β * vBar) := by
  rw [discountRatio_def]; field_simp [hden']; ring

/-- Strict positivity $0 < \eta$ when $\varepsilon > 0$, $0 \le \delta < \delta'$, and
$2\varepsilon\delta^2 + d + \beta\bar{v} > 0$. -/
theorem discountRatio_pos {vBar ε δ δ' d β : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ' : δ < δ')
    (hnum : 0 < 2 * ε * δ ^ 2 + d + β * vBar) : 0 < discountRatio vBar ε δ δ' d β := by
  rw [discountRatio_def]
  have hsq : δ ^ 2 < δ' ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hδ, abs_of_nonneg (hδ.trans hδ'.le)]; exact hδ')
  exact div_pos hnum (by nlinarith)

/-- Strict upper bound $\eta < 1$ when $\bar{v} \ge 0$, $\varepsilon > 0$, $d \ge 0$, $\beta \ge 0$,
and $0 \le \delta < \delta'$. -/
theorem discountRatio_lt_one {vBar ε δ δ' d β : ℝ} (hv : 0 ≤ vBar) (hε : 0 < ε) (hd : 0 ≤ d)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδ' : δ < δ') : discountRatio vBar ε δ δ' d β < 1 := by
  rw [discountRatio_def]
  have hsq : δ ^ 2 < δ' ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hδ, abs_of_nonneg (hδ.trans hδ'.le)]; exact hδ')
  exact (div_lt_one (by nlinarith [mul_nonneg hβ hv, sq_nonneg δ])).mpr (by nlinarith)

/-! ### Section II-B: Two-State Markov Chain & Piecewise-Deterministic Queuing Model -/

/-- Infinitesimal generator matrix $\begin{pmatrix} -\lambda & \lambda \\ \mu & -\mu \end{pmatrix}$
of the two-state Markov chain between nominal mode ($0$) and failure mode ($1$). -/
def modeRateMatrix (lam mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -lam else lam) else (if j = 0 then mu else -mu)

/-- Definitional expansion of `modeRateMatrix`. -/
theorem modeRateMatrix_def (lam mu : ℝ) :
    modeRateMatrix lam mu = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -lam else lam) else (if j = 0 then mu else -mu) := rfl

/-- Entry $(0, 0)$ of `modeRateMatrix` is $-\lambda$. -/
@[simp, grind =]
theorem modeRateMatrix_zero_zero (lam mu : ℝ) : modeRateMatrix lam mu 0 0 = -lam := rfl

/-- Entry $(0, 1)$ of `modeRateMatrix` is $\lambda$. -/
@[simp, grind =]
theorem modeRateMatrix_zero_one (lam mu : ℝ) : modeRateMatrix lam mu 0 1 = lam := rfl

/-- Entry $(1, 0)$ of `modeRateMatrix` is $\mu$. -/
@[simp, grind =]
theorem modeRateMatrix_one_zero (lam mu : ℝ) : modeRateMatrix lam mu 1 0 = mu := rfl

/-- Entry $(1, 1)$ of `modeRateMatrix` is $-\mu$. -/
@[simp, grind =]
theorem modeRateMatrix_one_one (lam mu : ℝ) : modeRateMatrix lam mu 1 1 = -mu := rfl

/-- Every row of `modeRateMatrix` sums to zero. -/
theorem modeRateMatrix_row_sum_eq_zero (lam mu : ℝ) (i : Fin 2) :
    ∑ j : Fin 2, modeRateMatrix lam mu i j = 0 := by fin_cases i <;> simp [Fin.sum_univ_two]

/-- Stationary mode distribution $\pi = \left(\frac{\mu}{\lambda + \mu},
\frac{\lambda}{\lambda + \mu}\right)$ on `Fin 2`. -/
noncomputable def stationaryModeProb (lam mu : ℝ) : Fin 2 → ℝ :=
  ![mu / (lam + mu), lam / (lam + mu)]

/-- Definitional expansion of `stationaryModeProb`. -/
theorem stationaryModeProb_def (lam mu : ℝ) :
    stationaryModeProb lam mu = ![mu / (lam + mu), lam / (lam + mu)] := rfl

/-- Nominal-mode ($0$) stationary probability $\frac{\mu}{\lambda + \mu}$. -/
@[simp, grind =]
theorem stationaryModeProb_zero (lam mu : ℝ) : stationaryModeProb lam mu 0 = mu / (lam + mu) := rfl

/-- Failure-mode ($1$) stationary probability $\frac{\lambda}{\lambda + \mu}$. -/
@[simp, grind =]
theorem stationaryModeProb_one (lam mu : ℝ) : stationaryModeProb lam mu 1 = lam / (lam + mu) := rfl

/-- Nonnegativity of `stationaryModeProb` for $\lambda \ge 0$ and $\mu \ge 0$. -/
theorem stationaryModeProb_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (i : Fin 2) :
    0 ≤ stationaryModeProb lam mu i := by
  fin_cases i <;> exact div_nonneg (by assumption) (add_nonneg hlam hmu)

/-- Total mass of `stationaryModeProb` equals $1$ whenever $\lambda + \mu \ne 0$. -/
theorem stationaryModeProb_sum_eq_one {lam mu : ℝ} (h : lam + mu ≠ 0) :
    ∑ i : Fin 2, stationaryModeProb lam mu i = 1 := by
  rw [Fin.sum_univ_two, stationaryModeProb_zero, stationaryModeProb_one, ← add_div, add_comm,
    div_self h]

/-- Stationary mode distribution packaged in `Convexity.StdSimplex ℝ (Fin 2)`. -/
noncomputable def stationaryModeSimplex (lam mu : ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hpos : 0 < lam + mu) : Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (stationaryModeProb lam mu)
  nonneg := fun i ↦ by simpa using stationaryModeProb_nonneg hlam hmu i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using stationaryModeProb_sum_eq_one hpos.ne'

/-- Weight coordinates of `stationaryModeSimplex` coincide with `stationaryModeProb`. -/
@[simp, grind =]
theorem stationaryModeSimplex_weights_apply (lam mu : ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hpos : 0 < lam + mu) (i : Fin 2) :
    (stationaryModeSimplex lam mu hlam hmu hpos).weights i = stationaryModeProb lam mu i := rfl

/-- Stationary balance equation $\pi Q = 0$ for `stationaryModeProb` and `modeRateMatrix`. -/
theorem vecMul_stationaryModeProb_modeRateMatrix (lam mu : ℝ) :
    Matrix.vecMul (stationaryModeProb lam mu) (modeRateMatrix lam mu) = 0 := by
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Uniqueness of the stationary distribution: for $\lambda + \mu \ne 0$, any $p : \mathrm{Fin}\,2
\to \mathbb{R}$ with $p_0 + p_1 = 1$ and $p Q = 0$ equals `stationaryModeProb lam mu`. -/
theorem eq_stationaryModeProb_of_vecMul_eq_zero {lam mu : ℝ} (h : lam + mu ≠ 0) {p : Fin 2 → ℝ}
    (hsum : p 0 + p 1 = 1) (hbal : Matrix.vecMul p (modeRateMatrix lam mu) = 0) :
    p = stationaryModeProb lam mu := by
  have h0 : p 0 * (-lam) + p 1 * mu = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun hbal 0
  have hp0 : p 0 * (lam + mu) = mu := by linear_combination -h0 + mu * hsum
  have hp1 : p 1 * (lam + mu) = lam := by linear_combination h0 + lam * hsum
  ext i; fin_cases i <;> simp [eq_div_iff h, hp0, hp1]

/-- Mode-dependent fluid queue drift: $r - f$ in mode $0$ and $r - f'$ in mode $1$. -/
def queueDrift (r f f' : ℝ) (y : Fin 2) : ℝ := if y = 0 then r - f else r - f'

/-- Definitional expansion of `queueDrift`. -/
theorem queueDrift_def (r f f' : ℝ) (y : Fin 2) :
    queueDrift r f f' y = if y = 0 then r - f else r - f' := rfl

/-- Nominal-mode ($0$) queue drift is $r - f$. -/
@[simp, grind =]
theorem queueDrift_zero (r f f' : ℝ) : queueDrift r f f' 0 = r - f := rfl

/-- Failure-mode ($1$) queue drift is $r - f'$. -/
@[simp, grind =]
theorem queueDrift_one (r f f' : ℝ) : queueDrift r f f' 1 = r - f' := rfl

/-- Queue drift in nominal mode ($0$) is strictly negative when $r < f$. -/
theorem queueDrift_zero_neg {r f : ℝ} (f' : ℝ) (hrf : r < f) : queueDrift r f f' 0 < 0 := by
  simpa using sub_neg.mpr hrf

/-- Queue drift in failure mode ($1$) is strictly positive when $f' < r$. -/
theorem queueDrift_one_pos {r f' : ℝ} (f : ℝ) (hf'r : f' < r) : 0 < queueDrift r f f' 1 := by
  simpa using sub_pos.mpr hf'r

/-- Time derivative along a linear fluid segment $s \mapsto x_0 + \mathrm{drift}_y \cdot s$. -/
theorem hasDerivAt_linear_queue_segment (x₀ r f f' : ℝ) (y : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ x₀ + queueDrift r f f' y * s) (queueDrift r f f' y) t := by
  simpa using ((hasDerivAt_id t).const_mul (queueDrift r f f' y)).const_add x₀

/-- Time-average ergodic capacity
$\frac{\mu}{\lambda + \mu} f + \frac{\lambda}{\lambda + \mu} f'$. -/
noncomputable def ergodicCapacity (lam mu f f' : ℝ) : ℝ :=
  (mu / (lam + mu)) * f + (lam / (lam + mu)) * f'

/-- Definitional expansion of `ergodicCapacity`. -/
theorem ergodicCapacity_def (lam mu f f' : ℝ) :
    ergodicCapacity lam mu f f' = (mu / (lam + mu)) * f + (lam / (lam + mu)) * f' := rfl

/-- `ergodicCapacity` equals the expectation of mode capacity under `stationaryModeProb`. -/
theorem ergodicCapacity_eq_sum_stationaryModeProb (lam mu f f' : ℝ) :
    ergodicCapacity lam mu f f' =
      ∑ y : Fin 2, stationaryModeProb lam mu y * (if y = 0 then f else f') := by
  simp [ergodicCapacity_def, Fin.sum_univ_two]

/-- Equivalence $r < \mathrm{ergodicCapacity} \iff (\lambda + \mu) r < \mu f + \lambda f'$ for
$\lambda + \mu > 0$. -/
theorem lt_ergodicCapacity_iff {r lam mu f f' : ℝ} (hpos : 0 < lam + mu) :
    r < ergodicCapacity lam mu f f' ↔ (lam + mu) * r < mu * f + lam * f' := by
  rw [ergodicCapacity_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hpos,
    mul_comm]

/-- In the stable middle regime, nominal capacity strictly exceeds inflow ($0 < f - r$). -/
theorem sub_pos_of_lt_ergodicCapacity {r lam mu f f' : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') : 0 < f - r := by
  have hstab : (lam + mu) * r < mu * f + lam * f' := (lt_ergodicCapacity_iff (by linarith)).mp hr
  exact pos_of_mul_pos_right (by nlinarith : 0 < mu * (f - r)) hmu.le

/-- Exponential decay rate $\gamma = \frac{\mu(f - r) - \lambda(r - f')}{(r - f')(f - r)}$ of
Kulkarni's stationary fluid distribution. -/
noncomputable def fluidDecayRate (r lam mu f f' : ℝ) : ℝ :=
  (mu * (f - r) - lam * (r - f')) / ((r - f') * (f - r))

/-- Definitional expansion of `fluidDecayRate`. -/
theorem fluidDecayRate_def (r lam mu f f' : ℝ) :
    fluidDecayRate r lam mu f f' = (mu * (f - r) - lam * (r - f')) / ((r - f') * (f - r)) := rfl

/-- Strict positivity of `fluidDecayRate` in the stable middle regime. -/
theorem fluidDecayRate_pos {r lam mu f f' : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hf'r : f' < r)
    (hr : r < ergodicCapacity lam mu f f') : 0 < fluidDecayRate r lam mu f f' := by
  have hfr := sub_pos_of_lt_ergodicCapacity hlam hmu hf'r hr
  have hstab := (lt_ergodicCapacity_iff (by linarith)).mp hr
  rw [fluidDecayRate_def]; exact div_pos (by linarith) (mul_pos (sub_pos.mpr hf'r) hfr)

/-- Stationary fluid cumulative distribution $F_0(x)$ in nominal mode ($0$). -/
noncomputable def stationaryFluidCdfZero (r lam mu f f' x : ℝ) : ℝ :=
  mu / (lam + mu) -
    (lam / (lam + mu)) * ((r - f') / (f - r)) * Real.exp (-fluidDecayRate r lam mu f f' * x)

/-- Definitional expansion of `stationaryFluidCdfZero`. -/
theorem stationaryFluidCdfZero_def (r lam mu f f' x : ℝ) :
    stationaryFluidCdfZero r lam mu f f' x = mu / (lam + mu) -
      (lam / (lam + mu)) * ((r - f') / (f - r)) * Real.exp (-fluidDecayRate r lam mu f f' * x) :=
  rfl

/-- Stationary fluid cumulative distribution $F_1(x)$ in failure mode ($1$). -/
noncomputable def stationaryFluidCdfOne (r lam mu f f' x : ℝ) : ℝ :=
  (lam / (lam + mu)) * (1 - Real.exp (-fluidDecayRate r lam mu f f' * x))

/-- Definitional expansion of `stationaryFluidCdfOne`. -/
theorem stationaryFluidCdfOne_def (r lam mu f f' x : ℝ) :
    stationaryFluidCdfOne r lam mu f f' x =
      (lam / (lam + mu)) * (1 - Real.exp (-fluidDecayRate r lam mu f f' * x)) := rfl

/-- Boundary condition $F_1(0) = 0$ at empty buffer in failure mode. -/
@[simp, grind =]
theorem stationaryFluidCdfOne_zero (r lam mu f f' : ℝ) :
    stationaryFluidCdfOne r lam mu f f' 0 = 0 := by simp [stationaryFluidCdfOne_def]

/-- Strict positivity of the empty-buffer atom $F_0(0) > 0$ in nominal mode. -/
theorem stationaryFluidCdfZero_zero_pos {r lam mu f f' : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') :
    0 < stationaryFluidCdfZero r lam mu f f' 0 := by
  have hfr := sub_pos_of_lt_ergodicCapacity hlam hmu hf'r hr
  have hpos : 0 < lam + mu := by linarith
  have hstab := (lt_ergodicCapacity_iff hpos).mp hr
  rw [stationaryFluidCdfZero_def, mul_zero, Real.exp_zero, mul_one]
  have heq : mu / (lam + mu) - (lam / (lam + mu)) * ((r - f') / (f - r)) =
      (mu * (f - r) - lam * (r - f')) / ((lam + mu) * (f - r)) := by field_simp [hpos.ne', hfr.ne']
  rw [heq]; exact div_pos (by linarith) (mul_pos hpos hfr)

/-- Stationary Kolmogorov balance $(r - f) F_0'(x) = -\lambda F_0(x) + \mu F_1(x)$ in mode $0$. -/
theorem hasDerivAt_stationaryFluidCdfZero {r lam mu f f' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') (x : ℝ) :
    HasDerivAt (fun y ↦ (r - f) * stationaryFluidCdfZero r lam mu f f' y)
      (-lam * stationaryFluidCdfZero r lam mu f f' x +
        mu * stationaryFluidCdfOne r lam mu f f' x) x := by
  have hfr := sub_pos_of_lt_ergodicCapacity hlam.le hmu hf'r hr
  have hrf' : 0 < r - f' := sub_pos.mpr hf'r
  have hpos : 0 < lam + mu := add_pos hlam hmu
  let γ := fluidDecayRate r lam mu f f'
  have hexp : HasDerivAt (fun y ↦ Real.exp (-γ * y)) (Real.exp (-γ * x) * (-γ * 1)) x :=
    HasDerivAt.exp (HasDerivAt.const_mul (-γ) (hasDerivAt_id x))
  have hF0 : HasDerivAt (stationaryFluidCdfZero r lam mu f f')
      (0 - (lam / (lam + mu)) * ((r - f') / (f - r)) * (Real.exp (-γ * x) * (-γ * 1))) x :=
    HasDerivAt.sub (hasDerivAt_const x (mu / (lam + mu)))
      (HasDerivAt.const_mul ((lam / (lam + mu)) * ((r - f') / (f - r))) hexp)
  refine (hF0.const_mul (r - f)).congr_deriv ?_
  dsimp only [γ]; rw [stationaryFluidCdfZero_def, stationaryFluidCdfOne_def, fluidDecayRate_def]
  field_simp [hpos.ne', hfr.ne', hrf'.ne']; ring

/-- Stationary Kolmogorov balance $(r - f') F_1'(x) = \lambda F_0(x) - \mu F_1(x)$ in mode $1$. -/
theorem hasDerivAt_stationaryFluidCdfOne {r lam mu f f' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') (x : ℝ) :
    HasDerivAt (fun y ↦ (r - f') * stationaryFluidCdfOne r lam mu f f' y)
      (lam * stationaryFluidCdfZero r lam mu f f' x -
        mu * stationaryFluidCdfOne r lam mu f f' x) x := by
  have hfr := sub_pos_of_lt_ergodicCapacity hlam.le hmu hf'r hr
  have hrf' : 0 < r - f' := sub_pos.mpr hf'r
  have hpos : 0 < lam + mu := add_pos hlam hmu
  let γ := fluidDecayRate r lam mu f f'
  have hexp : HasDerivAt (fun y ↦ Real.exp (-γ * y)) (Real.exp (-γ * x) * (-γ * 1)) x :=
    HasDerivAt.exp (HasDerivAt.const_mul (-γ) (hasDerivAt_id x))
  have hF1 : HasDerivAt (stationaryFluidCdfOne r lam mu f f')
      ((lam / (lam + mu)) * (0 - Real.exp (-γ * x) * (-γ * 1))) x :=
    HasDerivAt.const_mul (lam / (lam + mu)) (HasDerivAt.sub (hasDerivAt_const x 1) hexp)
  refine (hF1.const_mul (r - f')).congr_deriv ?_
  dsimp only [γ]; rw [stationaryFluidCdfZero_def, stationaryFluidCdfOne_def, fluidDecayRate_def]
  field_simp [hpos.ne', hfr.ne', hrf'.ne']; ring

/-- Stationary tail probability $\mathbb{P}(X > x) = 1 - (F_0(x) + F_1(x))$. -/
noncomputable def stationaryFluidTail (r lam mu f f' x : ℝ) : ℝ :=
  1 - (stationaryFluidCdfZero r lam mu f f' x + stationaryFluidCdfOne r lam mu f f' x)

/-- Definitional expansion of `stationaryFluidTail`. -/
theorem stationaryFluidTail_def (r lam mu f f' x : ℝ) :
    stationaryFluidTail r lam mu f f' x =
      1 - (stationaryFluidCdfZero r lam mu f f' x + stationaryFluidCdfOne r lam mu f f' x) := rfl

/-- Closed-form exponential expression for `stationaryFluidTail`. -/
theorem stationaryFluidTail_eq_exp {r lam mu f f' : ℝ} (hpos : lam + mu ≠ 0) (hfr : f - r ≠ 0)
    (x : ℝ) : stationaryFluidTail r lam mu f f' x =
      (lam / (lam + mu)) * ((f - f') / (f - r)) * Real.exp (-fluidDecayRate r lam mu f f' * x) := by
  rw [stationaryFluidTail_def, stationaryFluidCdfZero_def, stationaryFluidCdfOne_def]
  field_simp [hpos, hfr]; ring

/-- Unconditional stationary mean fluid queue length
$\frac{\lambda}{\lambda + \mu} \frac{(r - f')(f' - f)}{\lambda(r - f') + \mu(r - f)}$. -/
noncomputable def stationaryFluidMean (r lam mu f f' : ℝ) : ℝ :=
  (lam / (lam + mu)) * ((r - f') * (f' - f) / (lam * (r - f') + mu * (r - f)))

/-- Definitional expansion of `stationaryFluidMean`. -/
theorem stationaryFluidMean_def (r lam mu f f' : ℝ) :
    stationaryFluidMean r lam mu f f' =
      (lam / (lam + mu)) * ((r - f') * (f' - f) / (lam * (r - f') + mu * (r - f))) := rfl

/-- Integrability of `stationaryFluidTail` over $(0, \infty)$ in the stable middle regime. -/
theorem integrableOn_stationaryFluidTail_Ioi {r lam mu f f' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') :
    MeasureTheory.IntegrableOn (stationaryFluidTail r lam mu f f') (Set.Ioi 0) := by
  have hfr := sub_pos_of_lt_ergodicCapacity hlam.le hmu hf'r hr
  rw [funext (stationaryFluidTail_eq_exp (add_pos hlam hmu).ne' hfr.ne')]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (fluidDecayRate_pos hlam.le hmu hf'r hr))
    0).const_mul _

/-- Improper integral $\int_0^\infty (1 - F_0(x) - F_1(x))\,dx = \mathrm{stationaryFluidMean}$ in
the stable middle regime. -/
theorem integral_stationaryFluidTail_Ioi {r lam mu f f' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') :
    ∫ x in Set.Ioi (0 : ℝ), stationaryFluidTail r lam mu f f' x =
      stationaryFluidMean r lam mu f f' := by
  have hfr := sub_pos_of_lt_ergodicCapacity hlam.le hmu hf'r hr
  have hrf' : 0 < r - f' := sub_pos.mpr hf'r
  have hpos : 0 < lam + mu := add_pos hlam hmu
  have hstab := (lt_ergodicCapacity_iff hpos).mp hr
  have hden : mu * (f - r) - lam * (r - f') ≠ 0 := by linarith
  have hden' : lam * (r - f') + mu * (r - f) ≠ 0 := by linarith
  rw [funext (stationaryFluidTail_eq_exp hpos.ne' hfr.ne'), MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos (fluidDecayRate_pos hlam.le hmu hf'r hr)) 0, mul_zero,
    Real.exp_zero, neg_div_neg_eq, fluidDecayRate_def, stationaryFluidMean_def]
  field_simp [hpos.ne', hfr.ne', hrf'.ne', hden, hden']; ring

/-- Displayed queuing-cost formula
$\frac{\lambda}{\mu}\frac{(r - f')(f' - f)}{\lambda(r - f') + \mu(r - f)}$. -/
noncomputable def meanQueueFormula (r lam mu f f' : ℝ) : ℝ :=
  (lam / mu) * ((r - f') * (f' - f) / (lam * (r - f') + mu * (r - f)))

/-- Definitional expansion of `meanQueueFormula`. -/
theorem meanQueueFormula_def (r lam mu f f' : ℝ) :
    meanQueueFormula r lam mu f f' =
      (lam / mu) * ((r - f') * (f' - f) / (lam * (r - f') + mu * (r - f))) := rfl

/-- Positive-sign rational form of `meanQueueFormula`. -/
theorem meanQueueFormula_eq_pos_div (r lam mu f f' : ℝ) :
    meanQueueFormula r lam mu f f' =
      lam * (r - f') * (f - f') / (mu * (mu * (f - r) - lam * (r - f'))) := by
  rw [meanQueueFormula_def, div_mul_div_comm]
  have hnum : lam * ((r - f') * (f' - f)) = -(lam * (r - f') * (f - f')) := by ring
  have hden : mu * (lam * (r - f') + mu * (r - f)) = -(mu * (mu * (f - r) - lam * (r - f'))) := by
    ring
  rw [hnum, hden, neg_div_neg_eq]

/-- At zero attacking rate ($\lambda = 0$), `meanQueueFormula` vanishes. -/
@[simp, grind =]
theorem meanQueueFormula_zero_lam (r mu f f' : ℝ) : meanQueueFormula r 0 mu f f' = 0 := by
  simp [meanQueueFormula_def]

/-- Exact prefactor relation `meanQueueFormula = ((lam + mu) / mu) * stationaryFluidMean`. -/
theorem meanQueueFormula_eq_mul_stationaryFluidMean {r lam mu f f' : ℝ} (hmu : mu ≠ 0)
    (hpos : lam + mu ≠ 0) :
    meanQueueFormula r lam mu f f' = ((lam + mu) / mu) * stationaryFluidMean r lam mu f f' := by
  rw [meanQueueFormula_def, stationaryFluidMean_def, ← mul_assoc]; congr 1; field_simp [hmu, hpos]

/-- Strict positivity of `meanQueueFormula` in the stable middle regime. -/
theorem meanQueueFormula_pos {r lam mu f f' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hf'r : f' < r)
    (hstab : (lam + mu) * r < mu * f + lam * f') : 0 < meanQueueFormula r lam mu f f' := by
  rw [meanQueueFormula_eq_pos_div]
  have hfr : 0 < f - r := pos_of_mul_pos_right (by nlinarith : 0 < mu * (f - r)) hmu.le
  exact div_pos (mul_pos (mul_pos hlam (sub_pos.mpr hf'r)) (by linarith))
    (mul_pos hmu (by linarith))

/-- Nonnegativity of `meanQueueFormula` for $\lambda \ge 0$, $\mu > 0$, $f' \le r$, and
$(\lambda + \mu) r < \mu f + \lambda f'$. -/
theorem meanQueueFormula_nonneg {r lam mu f f' : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hf'r : f' ≤ r)
    (hstab : (lam + mu) * r < mu * f + lam * f') : 0 ≤ meanQueueFormula r lam mu f f' := by
  rw [meanQueueFormula_eq_pos_div]
  have hfr : 0 < f - r := pos_of_mul_pos_right (by nlinarith : 0 < mu * (f - r)) hmu.le
  exact div_nonneg (mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr hf'r)) (by linarith))
    (mul_pos hmu (by linarith)).le

/-- Strict inequality `stationaryFluidMean < meanQueueFormula` in the stable middle regime. -/
theorem stationaryFluidMean_lt_meanQueueFormula {r lam mu f f' : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hf'r : f' < r) (hr : r < ergodicCapacity lam mu f f') :
    stationaryFluidMean r lam mu f f' < meanQueueFormula r lam mu f f' := by
  have hpos : 0 < lam + mu := add_pos hlam hmu
  have hq := meanQueueFormula_pos hlam hmu hf'r ((lt_ergodicCapacity_iff hpos).mp hr)
  have hrel := meanQueueFormula_eq_mul_stationaryFluidMean (r := r) (f := f) (f' := f')
    hmu.ne' hpos.ne'
  have hfac : 1 < (lam + mu) / mu := (one_lt_div hmu).mpr (by linarith)
  rw [hrel] at hq ⊢
  exact lt_mul_of_one_lt_left (pos_of_mul_pos_right hq (zero_lt_one.trans hfac).le) hfac

/-- Extended-real piecewise queuing delay cost $\bar{X}(\lambda, \mu, f) \in [0, \infty]$. -/
noncomputable def meanQueueLength (r lam mu f f' : ℝ) : EReal :=
  if 0 ≤ r ∧ r ≤ f' then 0
  else if f' < r ∧ 0 < mu ∧ 0 < lam + mu ∧ r < ergodicCapacity lam mu f f' then
    (meanQueueFormula r lam mu f f' : EReal)
  else ⊤

/-- Definitional expansion of `meanQueueLength`. -/
theorem meanQueueLength_def (r lam mu f f' : ℝ) :
    meanQueueLength r lam mu f f' =
      if 0 ≤ r ∧ r ≤ f' then 0
      else if f' < r ∧ 0 < mu ∧ 0 < lam + mu ∧ r < ergodicCapacity lam mu f f' then
        (meanQueueFormula r lam mu f f' : EReal)
      else ⊤ := rfl

/-- Underloaded branch: `meanQueueLength = 0` when $0 \le r \le f'$. -/
theorem meanQueueLength_of_le {r lam mu f f' : ℝ} (hr0 : 0 ≤ r) (hrf' : r ≤ f') :
    meanQueueLength r lam mu f f' = 0 := by rw [meanQueueLength_def, ite_eq_left ⟨hr0, hrf'⟩]

/-- Stable middle branch of `meanQueueLength`. -/
theorem meanQueueLength_of_stable {r lam mu f f' : ℝ} (hf'r : f' < r) (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (hstab : (lam + mu) * r < mu * f + lam * f') :
    meanQueueLength r lam mu f f' = (meanQueueFormula r lam mu f f' : EReal) := by
  have hpos : 0 < lam + mu := by linarith
  rw [meanQueueLength_def, ite_eq_right (fun h ↦ not_lt_of_ge h.2 hf'r),
    ite_eq_left ⟨hf'r, hmu, hpos, (lt_ergodicCapacity_iff hpos).mpr hstab⟩]

/-- Overload / unstable branch: `meanQueueLength = ⊤` when $f' < r$ and stability fails. -/
theorem meanQueueLength_eq_top_of_unstable {r lam mu f f' : ℝ} (hf'r : f' < r)
    (hunst : mu ≤ 0 ∨ lam + mu ≤ 0 ∨ mu * f + lam * f' ≤ (lam + mu) * r) :
    meanQueueLength r lam mu f f' = ⊤ := by
  have hnot2 : ¬(f' < r ∧ 0 < mu ∧ 0 < lam + mu ∧ r < ergodicCapacity lam mu f f') := by
    rintro ⟨-, hmu, hpos, herg⟩
    have hstab := (lt_ergodicCapacity_iff hpos).mp herg
    rcases hunst with h | h | h <;> linarith
  rw [meanQueueLength_def, ite_eq_right (fun h ↦ not_lt_of_ge h.2 hf'r), ite_eq_right hnot2]

/-- Exact characterization of finiteness (`≠ ⊤`) for `meanQueueLength`. -/
@[grind =]
theorem meanQueueLength_ne_top_iff {r lam mu f f' : ℝ} :
    meanQueueLength r lam mu f f' ≠ ⊤ ↔ (0 ≤ r ∧ r ≤ f') ∨
      (f' < r ∧ 0 < mu ∧ 0 < lam + mu ∧ (lam + mu) * r < mu * f + lam * f') := by
  rw [meanQueueLength_def]; split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2.1, h2.2.1, h2.2.2.1, (lt_ergodicCapacity_iff h2.2.2.1).mp h2.2.2.2]
  · simp only [ne_eq, not_true_eq_false, false_iff, not_or]
    exact ⟨h1, fun ⟨hf'r, hmu, hpos, hstab⟩ ↦
      h2 ⟨hf'r, hmu, hpos, (lt_ergodicCapacity_iff hpos).mpr hstab⟩⟩

/-- At $\lambda = 0$, `meanQueueLength = 0` when $0 \le r < f$ and $\mu > 0$. -/
theorem meanQueueLength_zero_lam {r mu f f' : ℝ} (hr0 : 0 ≤ r) (hrf : r < f) (hmu : 0 < mu) :
    meanQueueLength r 0 mu f f' = 0 := by
  rcases le_or_gt r f' with hle | hgt
  · exact meanQueueLength_of_le hr0 hle
  · rw [meanQueueLength_of_stable hgt le_rfl hmu (by nlinarith), meanQueueFormula_zero_lam,
      EReal.coe_zero]

/-- `meanQueueLength` is never $\bot$. -/
@[simp]
theorem meanQueueLength_ne_bot (r lam mu f f' : ℝ) : meanQueueLength r lam mu f f' ≠ ⊥ := by
  rw [meanQueueLength_def]; split_ifs <;> simp

/-- Nonnegativity of `meanQueueLength` for $\lambda \ge 0$. -/
theorem meanQueueLength_nonneg {r lam mu f f' : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ meanQueueLength r lam mu f f' := by
  rw [meanQueueLength_def]; split_ifs with h1 h2
  · exact le_rfl
  · exact EReal.coe_nonneg.mpr
      (meanQueueFormula_nonneg hlam h2.2.1 h2.1.le ((lt_ergodicCapacity_iff h2.2.2.1).mp h2.2.2.2))
  · exact le_top

/-! ### Calculus and Strict Convexity of `meanQueueFormula` -/

private theorem strictConvexOn_of_hasDerivAt2_pos {D : Set ℝ} (hD : Convex ℝ D) {g g' g'' : ℝ → ℝ}
    (hg' : ∀ x ∈ D, HasDerivAt g (g' x) x) (hg'' : ∀ x ∈ interior D, HasDerivAt g' (g'' x) x)
    (hpos : ∀ x ∈ interior D, 0 < g'' x) : StrictConvexOn ℝ D g := by
  refine strictConvexOn_of_deriv2_pos hD (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  have heq : deriv g =ᶠ[nhds x] g' := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (hg' y (interior_subset hy)).deriv
  have hd2 := (hg'' x hx).congr_of_eventuallyEq heq
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
    Function.comp_apply, hd2.deriv] using hpos x hx

/-- First derivative of `meanQueueFormula` with respect to $\lambda$. -/
theorem hasDerivAt_meanQueueFormula_lam {r lam mu f f' : ℝ} (hmu : mu ≠ 0)
    (hden : mu * (f - r) - lam * (r - f') ≠ 0) :
    HasDerivAt (fun x ↦ meanQueueFormula r x mu f f')
      ((r - f') * (f - r) * (f - f') / (mu * (f - r) - lam * (r - f')) ^ 2) lam := by
  rw [funext fun x ↦ meanQueueFormula_eq_pos_div r x mu f f']
  have hnum : HasDerivAt (fun x ↦ x * (r - f') * (f - f')) (1 * (r - f') * (f - f')) lam :=
    ((hasDerivAt_id lam).mul_const (r - f')).mul_const (f - f')
  have hsub : HasDerivAt (fun x ↦ mu * (f - r) - x * (r - f')) (0 - 1 * (r - f')) lam :=
    HasDerivAt.sub (hasDerivAt_const lam (mu * (f - r))) ((hasDerivAt_id lam).mul_const (r - f'))
  refine (hnum.div (hsub.const_mul mu) (mul_ne_zero hmu hden)).congr_deriv ?_
  field_simp [hmu, hden]; ring

/-- Positivity of $\frac{\partial}{\partial \lambda}\mathrm{meanQueueFormula}$ across the stable
domain $\lambda(r - f') < \mu(f - r)$ when $f' < r < f$. -/
theorem deriv_meanQueueFormula_lam_pos {r lam mu f f' : ℝ} (hf'r : f' < r) (hrf : r < f)
    (hden : lam * (r - f') < mu * (f - r)) :
    0 < (r - f') * (f - r) * (f - f') / (mu * (f - r) - lam * (r - f')) ^ 2 :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr hf'r) (sub_pos.mpr hrf)) (by linarith))
    (sq_pos_of_pos (by linarith))

/-- Second derivative of `meanQueueFormula` with respect to $\lambda$. -/
theorem hasDerivAt_deriv_meanQueueFormula_lam {r lam mu f f' : ℝ}
    (hden : mu * (f - r) - lam * (r - f') ≠ 0) :
    HasDerivAt (fun x ↦ (r - f') * (f - r) * (f - f') / (mu * (f - r) - x * (r - f')) ^ 2)
      (2 * (r - f') ^ 2 * (f - r) * (f - f') / (mu * (f - r) - lam * (r - f')) ^ 3) lam := by
  have hsub : HasDerivAt (fun x ↦ mu * (f - r) - x * (r - f')) (0 - 1 * (r - f')) lam :=
    HasDerivAt.sub (hasDerivAt_const lam (mu * (f - r))) ((hasDerivAt_id lam).mul_const (r - f'))
  have hsq : HasDerivAt (fun x ↦ (mu * (f - r) - x * (r - f')) ^ 2)
      ((2 : ℕ) * (mu * (f - r) - lam * (r - f')) ^ (2 - 1) * (0 - 1 * (r - f'))) lam :=
    HasDerivAt.pow hsub 2
  refine ((hasDerivAt_const lam ((r - f') * (f - r) * (f - f'))).div hsq
    (pow_ne_zero 2 hden)).congr_deriv ?_
  field_simp [hden]; ring

/-- Strict positivity of $\frac{\partial^2}{\partial \lambda^2}\mathrm{meanQueueFormula}$ when
$f' < r < f$ and $\lambda(r - f') < \mu(f - r)$. -/
theorem deriv2_meanQueueFormula_lam_pos {r lam mu f f' : ℝ} (hf'r : f' < r) (hrf : r < f)
    (hden : lam * (r - f') < mu * (f - r)) :
    0 < 2 * (r - f') ^ 2 * (f - r) * (f - f') / (mu * (f - r) - lam * (r - f')) ^ 3 :=
  div_pos
    (mul_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (sub_pos.mpr hf'r))) (sub_pos.mpr hrf))
      (by linarith)) (pow_pos (by linarith) 3)

/-- Strict convexity of $\lambda \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, f')$ on
$[0, \bar{\lambda}]$ when $\mu > 0$, $f' < r < f$, and $\bar{\lambda}(r - f') < \mu(f - r)$. -/
theorem strictConvexOn_meanQueueFormula_lam {r mu f f' lamBar : ℝ} (hmu : 0 < mu) (hf'r : f' < r)
    (hrf : r < f) (hstab : lamBar * (r - f') < mu * (f - r)) :
    StrictConvexOn ℝ (Set.Icc 0 lamBar) (fun lam ↦ meanQueueFormula r lam mu f f') := by
  have hdom : ∀ x ∈ Set.Icc 0 lamBar, x * (r - f') < mu * (f - r) := fun x hx ↦
    (mul_le_mul_of_nonneg_right hx.2 (sub_pos.mpr hf'r).le).trans_lt hstab
  exact strictConvexOn_of_hasDerivAt2_pos (convex_Icc 0 lamBar)
    (fun x hx ↦ hasDerivAt_meanQueueFormula_lam hmu.ne' (sub_pos.mpr (hdom x hx)).ne')
    (fun x hx ↦ hasDerivAt_deriv_meanQueueFormula_lam
      (sub_pos.mpr (hdom x (interior_subset hx))).ne')
    (fun x hx ↦ deriv2_meanQueueFormula_lam_pos hf'r hrf (hdom x (interior_subset hx)))

/-- Strict sub-secant bound $\bar{X}(\lambda) < \frac{\lambda}{\bar{\lambda}}
\bar{X}(\bar{\lambda})$ for $\lambda \in (0, \bar{\lambda})$. -/
theorem meanQueueFormula_lt_div_mul_of_mem_Ioo {r lam mu f f' lamBar : ℝ} (hmu : 0 < mu)
    (hf'r : f' < r) (hrf : r < f) (hstab : lamBar * (r - f') < mu * (f - r))
    (hlam : lam ∈ Set.Ioo 0 lamBar) :
    meanQueueFormula r lam mu f f' < (lam / lamBar) * meanQueueFormula r lamBar mu f f' := by
  have hlamBar : 0 < lamBar := hlam.1.trans hlam.2
  have hconv := strictConvexOn_meanQueueFormula_lam hmu hf'r hrf hstab
  have hlt := hconv.2 ⟨le_rfl, hlamBar.le⟩ ⟨hlamBar.le, le_rfl⟩ hlamBar.ne
    (sub_pos.mpr ((div_lt_one hlamBar).mpr hlam.2)) (div_pos hlam.1 hlamBar) (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hlamBar.ne',
    meanQueueFormula_zero_lam] using hlt

private theorem capacity_partial_fraction_aux {r lam mu f eta fMin : ℝ} (hmu : mu ≠ 0)
    (heta_den : eta * lam + mu ≠ 0) (hsub : f - fMin ≠ 0)
    (hfMin_eq : (eta * lam + mu) * fMin = (lam + mu) * r) :
    meanQueueFormula r lam mu f (eta * f) = (lam * (1 - eta) / (mu * (eta * lam + mu))) *
      (fMin * (r - eta * fMin) / (f - fMin) + (r - 2 * eta * fMin) - eta * (f - fMin)) := by
  have hden : mu * (f - r) - lam * (r - eta * f) = (eta * lam + mu) * (f - fMin) := by
    linear_combination hfMin_eq
  have h1 : fMin * (r - eta * fMin) / (f - fMin) + (r - 2 * eta * fMin) - eta * (f - fMin) =
      (fMin * (r - eta * fMin) + (r - 2 * eta * fMin) * (f - fMin) - eta * (f - fMin) ^ 2) /
        (f - fMin) := by
    rw [eq_div_iff hsub]
    linear_combination div_mul_cancel₀ (fMin * (r - eta * fMin)) hsub
  rw [meanQueueFormula_eq_pos_div, hden, h1, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hmu (mul_ne_zero heta_den hsub))
      (mul_ne_zero (mul_ne_zero hmu heta_den) hsub)]; ring

/-- Partial-fraction decomposition of $\mathrm{meanQueueFormula}(r, \lambda, \mu, f, \eta f)$
around $f_{\min} = \frac{\lambda + \mu}{\eta \lambda + \mu} r$. -/
theorem meanQueueFormula_capacity_eq_partial_fraction {r lam mu f eta : ℝ} (hmu : mu ≠ 0)
    (heta_den : eta * lam + mu ≠ 0) (hf : f ≠ (lam + mu) / (eta * lam + mu) * r) :
    let fMin := (lam + mu) / (eta * lam + mu) * r
    meanQueueFormula r lam mu f (eta * f) = (lam * (1 - eta) / (mu * (eta * lam + mu))) *
      (fMin * (r - eta * fMin) / (f - fMin) + (r - 2 * eta * fMin) - eta * (f - fMin)) := by
  refine capacity_partial_fraction_aux hmu heta_den (sub_ne_zero.mpr hf) ?_
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ heta_den]

/-- First derivative of $f \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, \eta f)$ away from
the stability pole $f_{\min} = \frac{\lambda + \mu}{\eta \lambda + \mu} r$. -/
theorem hasDerivAt_meanQueueFormula_capacity {r lam mu f eta : ℝ} (hmu : mu ≠ 0)
    (heta_den : eta * lam + mu ≠ 0) (hf : f ≠ (lam + mu) / (eta * lam + mu) * r) :
    HasDerivAt (fun x ↦ meanQueueFormula r lam mu x (eta * x))
      (-(lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
          ((eta * lam + mu) ^ 3 * (f - (lam + mu) / (eta * lam + mu) * r) ^ 2) +
        lam * eta * (1 - eta) / (mu * (eta * lam + mu)))) f := by
  let fMin := (lam + mu) / (eta * lam + mu) * r
  have hsub : f - fMin ≠ 0 := sub_ne_zero.mpr hf
  let P := lam * (1 - eta) / (mu * (eta * lam + mu))
  let A₀ := fMin * (r - eta * fMin)
  let A₁ := r - 2 * eta * fMin
  have heq : (fun x ↦ meanQueueFormula r lam mu x (eta * x)) =ᶠ[nhds f]
      fun x ↦ P * (A₀ * (x - fMin)⁻¹ + A₁ - eta * (x - fMin)) := by
    filter_upwards [isOpen_ne.mem_nhds hf] with x hx
    simpa [P, A₀, A₁, fMin, div_eq_mul_inv] using
      meanQueueFormula_capacity_eq_partial_fraction hmu heta_den hx
  have hd_u := (hasDerivAt_id f).sub (hasDerivAt_const f fMin)
  have hd_rhs := ((((hd_u.inv hsub).const_mul A₀).add (hasDerivAt_const f A₁)).sub
    (hd_u.const_mul eta)).const_mul P
  refine (hd_rhs.congr_of_eventuallyEq heq).congr_deriv ?_
  have hfMin_eq : (eta * lam + mu) * fMin = (lam + mu) * r := by
    dsimp only [fMin]; rw [div_mul_eq_mul_div, mul_div_cancel₀ _ heta_den]
  have hA₀_div : A₀ = mu * (lam + mu) * (1 - eta) * r ^ 2 / (eta * lam + mu) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 heta_den)]
    change fMin * (r - eta * fMin) * (eta * lam + mu) ^ 2 = mu * (lam + mu) * (1 - eta) * r ^ 2
    linear_combination
      ((eta * lam + mu) * r - eta * (lam + mu) * r - eta * (eta * lam + mu) * fMin) * hfMin_eq
  have hgoal_rw : f - (lam + mu) / (eta * lam + mu) * r = f - fMin := rfl
  rw [hgoal_rw, hA₀_div]; dsimp only [P]
  have hd3 : (eta * lam + mu) ^ 3 * (f - fMin) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 heta_den) (pow_ne_zero 2 hsub)
  have hd1 : mu * (eta * lam + mu) ≠ 0 := mul_ne_zero hmu heta_den
  refine mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero hmu (pow_ne_zero 3 heta_den)) (pow_ne_zero 2 hsub)) ?_
  have c1 := div_mul_cancel₀ (lam * (1 - eta)) hd1
  have c2 := div_mul_cancel₀ (mu * (lam + mu) * (1 - eta) * r ^ 2) (pow_ne_zero 2 heta_den)
  have c3 : (-(1 - 0) / (f - fMin) ^ 2) * (f - fMin) ^ 2 = -1 := by
    simpa using div_mul_cancel₀ (-1 : ℝ) (pow_ne_zero 2 hsub)
  have c4 := div_mul_cancel₀ (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2) hd3
  have c5 := div_mul_cancel₀ (lam * eta * (1 - eta)) hd1
  calc
    (lam * (1 - eta) / (mu * (eta * lam + mu))) *
        ((mu * (lam + mu) * (1 - eta) * r ^ 2 / (eta * lam + mu) ^ 2) *
          (-(1 - 0) / (f - fMin) ^ 2) + 0 - eta * (1 - 0)) *
        (mu * (eta * lam + mu) ^ 3 * (f - fMin) ^ 2)
      = ((lam * (1 - eta) / (mu * (eta * lam + mu))) * (mu * (eta * lam + mu))) *
          (((mu * (lam + mu) * (1 - eta) * r ^ 2 / (eta * lam + mu) ^ 2) *
            (eta * lam + mu) ^ 2) * ((-(1 - 0) / (f - fMin) ^ 2) * (f - fMin) ^ 2) -
            eta * (eta * lam + mu) ^ 2 * (f - fMin) ^ 2) := by ring
    _ = (lam * (1 - eta)) * ((mu * (lam + mu) * (1 - eta) * r ^ 2) * (-1) -
          eta * (eta * lam + mu) ^ 2 * (f - fMin) ^ 2) := by rw [c1, c2, c3]
    _ = -(mu * (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2) +
          (lam * eta * (1 - eta)) * ((eta * lam + mu) ^ 2 * (f - fMin) ^ 2)) := by ring
    _ = -(mu * ((lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
            ((eta * lam + mu) ^ 3 * (f - fMin) ^ 2)) * ((eta * lam + mu) ^ 3 * (f - fMin) ^ 2)) +
          ((lam * eta * (1 - eta) / (mu * (eta * lam + mu))) * (mu * (eta * lam + mu))) *
            ((eta * lam + mu) ^ 2 * (f - fMin) ^ 2)) := by rw [c4, c5]
    _ = -(lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 / ((eta * lam + mu) ^ 3 * (f - fMin) ^ 2) +
          lam * eta * (1 - eta) / (mu * (eta * lam + mu))) *
          (mu * (eta * lam + mu) ^ 3 * (f - fMin) ^ 2) := by ring

/-- Strict negativity of $\frac{\partial}{\partial f}\mathrm{meanQueueFormula}(r, \lambda, \mu, f,
\eta f)$ for $f > \frac{\lambda + \mu}{\eta \lambda + \mu} r$. -/
theorem deriv_meanQueueFormula_capacity_neg {r lam mu f eta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (heta₀ : 0 < eta) (heta₁ : eta < 1) (hf : (lam + mu) / (eta * lam + mu) * r < f) :
    -(lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
        ((eta * lam + mu) ^ 3 * (f - (lam + mu) / (eta * lam + mu) * r) ^ 2) +
      lam * eta * (1 - eta) / (mu * (eta * lam + mu))) < 0 := by
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have heta_den : 0 < eta * lam + mu := by positivity
  have h1 : 0 ≤ lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lam + mu) ^ 3 * (f - (lam + mu) / (eta * lam + mu) * r) ^ 2) := by positivity
  have h2 : 0 < lam * eta * (1 - eta) / (mu * (eta * lam + mu)) := by positivity
  linarith

/-- At threshold capacity $f = r / \eta$ ($\eta \ne 0$), `meanQueueFormula` vanishes. -/
theorem meanQueueFormula_capacity_at_div_eta {r lam mu eta : ℝ} (heta : eta ≠ 0) :
    meanQueueFormula r lam mu (r / eta) (eta * (r / eta)) = 0 := by
  rw [meanQueueFormula_def, mul_div_cancel₀ _ heta, sub_self, zero_mul, zero_div, mul_zero]

/-- At threshold capacity $f = r / \eta$ ($\lambda > 0$, $\mu > 0$, $r > 0$, $0 < \eta < 1$),
`meanQueueFormula` has derivative $-\frac{\lambda \eta}{\mu^2}$ with respect to $f$. -/
theorem hasDerivAt_meanQueueFormula_capacity_at_div_eta {r lam mu eta : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    HasDerivAt (fun x ↦ meanQueueFormula r lam mu x (eta * x)) (-lam * eta / mu ^ 2) (r / eta) := by
  have heta_den : 0 < eta * lam + mu := by positivity
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have hf_gt : (lam + mu) / (eta * lam + mu) * r < r / eta := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ heta_den heta₀]
    linarith [mul_pos (mul_pos hr hmu) heta_sub]
  refine (hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne' hf_gt.ne').congr_deriv ?_
  have hdiff : r / eta - (lam + mu) / (eta * lam + mu) * r =
      r * mu * (1 - eta) / (eta * (eta * lam + mu)) := by field_simp; ring
  rw [hdiff]; field_simp; ring

/-- Second derivative of $f \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, \eta f)$ away from
the stability pole $f_{\min} = \frac{\lambda + \mu}{\eta \lambda + \mu} r$. -/
theorem hasDerivAt_deriv_meanQueueFormula_capacity {r lam mu f eta : ℝ}
    (heta_den : eta * lam + mu ≠ 0) (hf : f ≠ (lam + mu) / (eta * lam + mu) * r) :
    HasDerivAt
      (fun x ↦ -(lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
          ((eta * lam + mu) ^ 3 * (x - (lam + mu) / (eta * lam + mu) * r) ^ 2) +
        lam * eta * (1 - eta) / (mu * (eta * lam + mu))))
      (2 * lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
        ((eta * lam + mu) ^ 3 * (f - (lam + mu) / (eta * lam + mu) * r) ^ 3)) f := by
  let fMin := (lam + mu) / (eta * lam + mu) * r
  have hsub : f - fMin ≠ 0 := sub_ne_zero.mpr hf
  have hden : (eta * lam + mu) ^ 3 * (f - fMin) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 heta_den) (pow_ne_zero 2 hsub)
  have hd_u : HasDerivAt (fun x ↦ x - fMin) (1 - 0) f :=
    (hasDerivAt_id f).sub (hasDerivAt_const f fMin)
  have hd_sq : HasDerivAt (fun x ↦ (x - fMin) ^ 2) ((2 : ℕ) * (f - fMin) ^ (2 - 1) * (1 - 0)) f :=
    HasDerivAt.pow hd_u 2
  have hd_den : HasDerivAt (fun x ↦ (eta * lam + mu) ^ 3 * (x - fMin) ^ 2)
      ((eta * lam + mu) ^ 3 * ((2 : ℕ) * (f - fMin) ^ (2 - 1) * (1 - 0))) f :=
    hd_sq.const_mul ((eta * lam + mu) ^ 3)
  have hd_q := (hasDerivAt_const f (lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2)).div hd_den hden
  refine (hd_q.add (hasDerivAt_const f
    (lam * eta * (1 - eta) / (mu * (eta * lam + mu))))).neg.congr_deriv ?_
  have hgoal_rw : f - (lam + mu) / (eta * lam + mu) * r = f - fMin := rfl
  rw [hgoal_rw]; generalize (f - fMin) = u at hsub hden ⊢; field_simp; ring

/-- Strict positivity of $\frac{\partial^2}{\partial f^2}\mathrm{meanQueueFormula}(r, \lambda, \mu,
f, \eta f)$ on $(\frac{\lambda + \mu}{\eta \lambda + \mu} r, \infty)$. -/
theorem deriv2_meanQueueFormula_capacity_pos {r lam mu f eta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1)
    (hf : (lam + mu) / (eta * lam + mu) * r < f) :
    0 < 2 * lam * (lam + mu) * (1 - eta) ^ 2 * r ^ 2 /
      ((eta * lam + mu) ^ 3 * (f - (lam + mu) / (eta * lam + mu) * r) ^ 3) := by
  have heta_sub : 0 < 1 - eta := sub_pos.mpr heta₁
  have heta_den : 0 < eta * lam + mu := by positivity
  have hsub : 0 < f - (lam + mu) / (eta * lam + mu) * r := sub_pos.mpr hf
  positivity

/-- Strict convexity of $f \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, \eta f)$ on
$(\frac{\lambda + \mu}{\eta \lambda + \mu} r, \infty)$. -/
theorem strictConvexOn_meanQueueFormula_capacity {r lam mu eta : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hr : 0 < r) (heta₀ : 0 < eta) (heta₁ : eta < 1) :
    StrictConvexOn ℝ (Set.Ioi ((lam + mu) / (eta * lam + mu) * r))
      (fun f ↦ meanQueueFormula r lam mu f (eta * f)) := by
  have heta_den : 0 < eta * lam + mu := by positivity
  exact strictConvexOn_of_hasDerivAt2_pos (convex_Ioi _)
    (fun x hx ↦ hasDerivAt_meanQueueFormula_capacity hmu.ne' heta_den.ne' (Set.mem_Ioi.mp hx).ne')
    (fun x hx ↦ hasDerivAt_deriv_meanQueueFormula_capacity heta_den.ne'
      (Set.mem_Ioi.mp (interior_subset hx)).ne')
    (fun x hx ↦ deriv2_meanQueueFormula_capacity_pos hlam hmu hr heta₀ heta₁
      (Set.mem_Ioi.mp (interior_subset hx)))

/-- Factored pole representation of `meanQueueFormula` in recovery rate $\mu$ around
$\mu_{\min} = \frac{\lambda(r - f')}{f - r}$. -/
theorem meanQueueFormula_recovery_eq_div {r lam mu f f' : ℝ} (hfr : f - r ≠ 0) :
    let muMin := lam * (r - f') / (f - r)
    meanQueueFormula r lam mu f f' =
      (lam * (r - f') * (f - f') / (f - r)) / (mu * (mu - muMin)) := by
  intro muMin; rw [meanQueueFormula_eq_pos_div]
  have hden : mu * (f - r) - lam * (r - f') = (f - r) * (mu - muMin) := by
    dsimp only [muMin]; field_simp [hfr]
  rw [hden, div_div, mul_left_comm mu (f - r) (mu - muMin)]

/-- First derivative of $\mu \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, f')$ away from
$0$ and $\mu_{\min} = \frac{\lambda(r - f')}{f - r}$. -/
theorem hasDerivAt_meanQueueFormula_recovery {r lam mu f f' : ℝ} (hfr : f - r ≠ 0) (hmu : mu ≠ 0)
    (hmu_min : mu ≠ lam * (r - f') / (f - r)) :
    let muMin := lam * (r - f') / (f - r)
    let K := lam * (r - f') * (f - f') / (f - r)
    HasDerivAt (fun x ↦ meanQueueFormula r lam x f f')
      (-K * (2 * mu - muMin) / (mu ^ 2 * (mu - muMin) ^ 2)) mu := by
  intro muMin K
  have hsub : mu - muMin ≠ 0 := sub_ne_zero.mpr hmu_min
  rw [funext fun x ↦ meanQueueFormula_recovery_eq_div (mu := x) hfr]
  have hd_u : HasDerivAt (fun x ↦ x - muMin) (1 - 0) mu :=
    (hasDerivAt_id mu).sub (hasDerivAt_const mu muMin)
  have hd_prod : HasDerivAt (fun x ↦ x * (x - muMin)) (1 * (mu - muMin) + mu * (1 - 0)) mu :=
    HasDerivAt.mul (hasDerivAt_id mu) hd_u
  refine ((hasDerivAt_const mu K).div hd_prod (mul_ne_zero hmu hsub)).congr_deriv ?_
  field_simp [hmu, hsub]; ring

/-- Strict negativity of $\frac{\partial}{\partial \mu}\mathrm{meanQueueFormula}$ for
$\mu > \frac{\lambda(r - f')}{f - r}$ when $\lambda > 0$ and $f' < r < f$. -/
theorem deriv_meanQueueFormula_recovery_neg {r lam mu f f' : ℝ} (hlam : 0 < lam) (hf'r : f' < r)
    (hrf : r < f) (hmu : lam * (r - f') / (f - r) < mu) :
    let muMin := lam * (r - f') / (f - r)
    let K := lam * (r - f') * (f - f') / (f - r)
    (-K * (2 * mu - muMin) / (mu ^ 2 * (mu - muMin) ^ 2)) < 0 := by
  intro muMin K
  have hfr : 0 < f - r := sub_pos.mpr hrf
  have hrf' : 0 < r - f' := sub_pos.mpr hf'r
  have hmuMin : 0 < muMin := div_pos (mul_pos hlam hrf') hfr
  have hmu_pos : 0 < mu := hmuMin.trans hmu
  have hK : 0 < K := div_pos (mul_pos (mul_pos hlam hrf') (by linarith)) hfr
  exact div_neg_of_neg_of_pos (by nlinarith)
    (mul_pos (sq_pos_of_pos hmu_pos) (sq_pos_of_pos (sub_pos.mpr hmu)))

/-- Second derivative of $\mu \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, f')$ away from
$0$ and $\mu_{\min} = \frac{\lambda(r - f')}{f - r}$. -/
theorem hasDerivAt_deriv_meanQueueFormula_recovery {r lam mu f f' : ℝ} (hmu : mu ≠ 0)
    (hmu_min : mu ≠ lam * (r - f') / (f - r)) :
    let muMin := lam * (r - f') / (f - r)
    let K := lam * (r - f') * (f - f') / (f - r)
    HasDerivAt (fun x ↦ -K * (2 * x - muMin) / (x ^ 2 * (x - muMin) ^ 2))
      (2 * K * (mu ^ 2 + mu * (mu - muMin) + (mu - muMin) ^ 2) /
        (mu ^ 3 * (mu - muMin) ^ 3)) mu := by
  intro muMin K
  have hsub : mu - muMin ≠ 0 := sub_ne_zero.mpr hmu_min
  have hd_lin : HasDerivAt (fun x ↦ 2 * x - muMin) (2 * 1 - 0) mu :=
    HasDerivAt.sub ((hasDerivAt_id mu).const_mul 2) (hasDerivAt_const mu muMin)
  have hd_num : HasDerivAt (fun x ↦ -K * (2 * x - muMin)) (-K * (2 * 1 - 0)) mu :=
    hd_lin.const_mul (-K)
  have hd_x2 : HasDerivAt (fun x ↦ x ^ 2) ((2 : ℕ) * mu ^ (2 - 1) * 1) mu :=
    HasDerivAt.pow (hasDerivAt_id mu) 2
  have hd_u : HasDerivAt (fun x ↦ x - muMin) (1 - 0) mu :=
    (hasDerivAt_id mu).sub (hasDerivAt_const mu muMin)
  have hd_u2 : HasDerivAt (fun x ↦ (x - muMin) ^ 2)
      ((2 : ℕ) * (mu - muMin) ^ (2 - 1) * (1 - 0)) mu := HasDerivAt.pow hd_u 2
  have hd_den : HasDerivAt (fun x ↦ x ^ 2 * (x - muMin) ^ 2)
      (((2 : ℕ) * mu ^ (2 - 1) * 1) * (mu - muMin) ^ 2 +
        mu ^ 2 * ((2 : ℕ) * (mu - muMin) ^ (2 - 1) * (1 - 0))) mu :=
    HasDerivAt.mul hd_x2 hd_u2
  refine (hd_num.div hd_den (mul_ne_zero (pow_ne_zero 2 hmu) (pow_ne_zero 2 hsub))).congr_deriv ?_
  field_simp [hmu, hsub]; ring

/-- Strict positivity of $\frac{\partial^2}{\partial \mu^2}\mathrm{meanQueueFormula}$ on
$(\frac{\lambda(r - f')}{f - r}, \infty)$ when $\lambda > 0$ and $f' < r < f$. -/
theorem deriv2_meanQueueFormula_recovery_pos {r lam mu f f' : ℝ} (hlam : 0 < lam) (hf'r : f' < r)
    (hrf : r < f) (hmu : lam * (r - f') / (f - r) < mu) :
    let muMin := lam * (r - f') / (f - r)
    let K := lam * (r - f') * (f - f') / (f - r)
    0 < 2 * K * (mu ^ 2 + mu * (mu - muMin) + (mu - muMin) ^ 2) /
      (mu ^ 3 * (mu - muMin) ^ 3) := by
  intro muMin K
  have hfr : 0 < f - r := sub_pos.mpr hrf
  have hrf' : 0 < r - f' := sub_pos.mpr hf'r
  have hmuMin : 0 < muMin := div_pos (mul_pos hlam hrf') hfr
  have hmu_pos : 0 < mu := hmuMin.trans hmu
  have hsub : 0 < mu - muMin := sub_pos.mpr hmu
  have hK : 0 < K := div_pos (mul_pos (mul_pos hlam hrf') (by linarith)) hfr
  positivity

/-- Strict convexity of $\mu \mapsto \mathrm{meanQueueFormula}(r, \lambda, \mu, f, f')$ on
$(\frac{\lambda(r - f')}{f - r}, \infty)$ when $\lambda > 0$ and $f' < r < f$. -/
theorem strictConvexOn_meanQueueFormula_recovery {r lam f f' : ℝ} (hlam : 0 < lam) (hf'r : f' < r)
    (hrf : r < f) : StrictConvexOn ℝ (Set.Ioi (lam * (r - f') / (f - r)))
      (fun mu ↦ meanQueueFormula r lam mu f f') := by
  have hfr : 0 < f - r := sub_pos.mpr hrf
  have hmuMin : 0 < lam * (r - f') / (f - r) := div_pos (mul_pos hlam (sub_pos.mpr hf'r)) hfr
  exact strictConvexOn_of_hasDerivAt2_pos (convex_Ioi _)
    (fun x hx ↦ hasDerivAt_meanQueueFormula_recovery hfr.ne' (hmuMin.trans hx).ne'
      (Set.mem_Ioi.mp hx).ne')
    (fun x hx ↦ hasDerivAt_deriv_meanQueueFormula_recovery
      (hmuMin.trans (interior_subset hx)).ne' (Set.mem_Ioi.mp (interior_subset hx)).ne')
    (fun x hx ↦ deriv2_meanQueueFormula_recovery_pos hlam hf'r hrf (interior_subset hx))

/-! ### Section III-A: Security Game Formulation -/

/-- Extended-real technological investment cost $\frac{c_2}{\bar{f} - f}$ for $f < \bar{f}$ and
$\top$ for $\bar{f} \le f$. -/
noncomputable def saturationTechCost (c₂ fBar f : ℝ) : EReal :=
  if f < fBar then ((c₂ / (fBar - f) : ℝ) : EReal) else ⊤

/-- Definitional expansion of `saturationTechCost`. -/
theorem saturationTechCost_def (c₂ fBar f : ℝ) :
    saturationTechCost c₂ fBar f = if f < fBar then ((c₂ / (fBar - f) : ℝ) : EReal) else ⊤ := rfl

/-- Finite branch of `saturationTechCost` for $f < \bar{f}$. -/
theorem saturationTechCost_of_lt {c₂ fBar f : ℝ} (hf : f < fBar) :
    saturationTechCost c₂ fBar f = ((c₂ / (fBar - f) : ℝ) : EReal) := by
  rw [saturationTechCost_def, ite_eq_left hf]

/-- Infinite barrier branch of `saturationTechCost` for $\bar{f} \le f$. -/
theorem saturationTechCost_of_ge {c₂ fBar f : ℝ} (hf : fBar ≤ f) :
    saturationTechCost c₂ fBar f = ⊤ := by rw [saturationTechCost_def, ite_eq_right (not_lt.mpr hf)]

/-- Attacker utility $u_1(\lambda, f) = c_0 \bar{X}(\lambda, \mu, f) - c_1 \lambda$ when the
operator selects saturation rate $f$ with degraded capacity $\eta f$. -/
noncomputable def attackerSaturationUtility (c₀ c₁ r eta mu lam f : ℝ) : EReal :=
  (c₀ : EReal) * meanQueueLength r lam mu f (eta * f) - ((c₁ * lam : ℝ) : EReal)

/-- Definitional expansion of `attackerSaturationUtility`. -/
theorem attackerSaturationUtility_def (c₀ c₁ r eta mu lam f : ℝ) :
    attackerSaturationUtility c₀ c₁ r eta mu lam f =
      (c₀ : EReal) * meanQueueLength r lam mu f (eta * f) - ((c₁ * lam : ℝ) : EReal) := rfl

/-- Underloaded evaluation of `attackerSaturationUtility` when $0 \le r \le \eta f$. -/
theorem attackerSaturationUtility_of_le {c₀ c₁ r eta mu lam f : ℝ} (hr0 : 0 ≤ r)
    (hrf' : r ≤ eta * f) :
    attackerSaturationUtility c₀ c₁ r eta mu lam f = ((-(c₁ * lam) : ℝ) : EReal) := by
  rw [attackerSaturationUtility_def, meanQueueLength_of_le hr0 hrf', mul_zero, zero_sub,
    EReal.coe_neg]

/-- Stable middle-regime evaluation of `attackerSaturationUtility`. -/
theorem attackerSaturationUtility_of_stable {c₀ c₁ r eta mu lam f : ℝ} (hf'r : eta * f < r)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hstab : (lam + mu) * r < mu * f + lam * (eta * f)) :
    attackerSaturationUtility c₀ c₁ r eta mu lam f =
      ((c₀ * meanQueueFormula r lam mu f (eta * f) - c₁ * lam : ℝ) : EReal) := by
  rw [attackerSaturationUtility_def, meanQueueLength_of_stable hf'r hlam hmu hstab,
    ← EReal.coe_mul, ← EReal.coe_sub]

/-- At $\lambda = 0$, `attackerSaturationUtility` vanishes whenever $0 \le r < f$ and $\mu > 0$. -/
theorem attackerSaturationUtility_zero_lam {c₀ c₁ r eta mu f : ℝ} (hr0 : 0 ≤ r) (hrf : r < f)
    (hmu : 0 < mu) : attackerSaturationUtility c₀ c₁ r eta mu 0 f = 0 := by
  rw [attackerSaturationUtility_def, meanQueueLength_zero_lam hr0 hrf hmu, mul_zero, mul_zero,
    EReal.coe_zero, sub_zero]

/-- System operator utility $u_2(\lambda, f) = -c_0 \bar{X}(\lambda, \mu, f) - \frac{c_2}{\bar{f} -
f}$ when selecting saturation rate $f$. -/
noncomputable def operatorSaturationUtility (c₀ c₂ r eta mu fBar lam f : ℝ) : EReal :=
  -((c₀ : EReal) * meanQueueLength r lam mu f (eta * f)) - saturationTechCost c₂ fBar f

/-- Definitional expansion of `operatorSaturationUtility`. -/
theorem operatorSaturationUtility_def (c₀ c₂ r eta mu fBar lam f : ℝ) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lam f =
      -((c₀ : EReal) * meanQueueLength r lam mu f (eta * f)) - saturationTechCost c₂ fBar f := rfl

/-- Underloaded evaluation of `operatorSaturationUtility` when $0 \le r \le \eta f$ and
$f < \bar{f}$. -/
theorem operatorSaturationUtility_of_le {c₀ c₂ r eta mu fBar lam f : ℝ} (hr0 : 0 ≤ r)
    (hrf' : r ≤ eta * f) (hf : f < fBar) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lam f = ((-(c₂ / (fBar - f)) : ℝ) : EReal) := by
  rw [operatorSaturationUtility_def, meanQueueLength_of_le hr0 hrf', saturationTechCost_of_lt hf,
    mul_zero, neg_zero, zero_sub, EReal.coe_neg]

/-- Stable middle-regime evaluation of `operatorSaturationUtility` when $f < \bar{f}$. -/
theorem operatorSaturationUtility_of_stable {c₀ c₂ r eta mu fBar lam f : ℝ} (hf'r : eta * f < r)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hstab : (lam + mu) * r < mu * f + lam * (eta * f))
    (hf : f < fBar) : operatorSaturationUtility c₀ c₂ r eta mu fBar lam f =
      ((-c₀ * meanQueueFormula r lam mu f (eta * f) - c₂ / (fBar - f) : ℝ) : EReal) := by
  rw [operatorSaturationUtility_def, meanQueueLength_of_stable hf'r hlam hmu hstab,
    saturationTechCost_of_lt hf, ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_sub, neg_mul]

/-- At or above the ceiling $\bar{f} \le f$, `operatorSaturationUtility` equals $\bot$. -/
theorem operatorSaturationUtility_eq_bot_of_ge {c₀ c₂ r eta mu fBar lam f : ℝ} (hf : fBar ≤ f) :
    operatorSaturationUtility c₀ c₂ r eta mu fBar lam f = ⊥ := by
  rw [operatorSaturationUtility_def, saturationTechCost_of_ge hf, EReal.sub_top]

/-- Feasible strategy sets $S_0 = [0, \bar{\lambda}]$ and $S_1 = [0, \bar{f}]$ for Scenario 1. -/
def saturationStrategySet (lamBar fBar : ℝ) : Fin 2 → Set ℝ := ![Set.Icc 0 lamBar, Set.Icc 0 fBar]

/-- Definitional expansion of `saturationStrategySet`. -/
theorem saturationStrategySet_def (lamBar fBar : ℝ) :
    saturationStrategySet lamBar fBar = ![Set.Icc 0 lamBar, Set.Icc 0 fBar] := rfl

/-- Attacker feasible strategy set $[0, \bar{\lambda}]$ in the saturation-rate game. -/
@[simp, grind =]
theorem saturationStrategySet_zero (lamBar fBar : ℝ) :
    saturationStrategySet lamBar fBar 0 = Set.Icc 0 lamBar := rfl

/-- Operator feasible strategy set $[0, \bar{f}]$ in the saturation-rate game. -/
@[simp, grind =]
theorem saturationStrategySet_one (lamBar fBar : ℝ) :
    saturationStrategySet lamBar fBar 1 = Set.Icc 0 fBar := rfl

/-- Two-player payoff map on `Fin 2` for the saturation-rate security game. -/
noncomputable def saturationGamePayoff (c₀ c₁ c₂ r eta mu fBar : ℝ) : Fin 2 → (Fin 2 → ℝ) → EReal :=
  fun i x ↦ if i = 0 then attackerSaturationUtility c₀ c₁ r eta mu (x 0) (x 1)
    else operatorSaturationUtility c₀ c₂ r eta mu fBar (x 0) (x 1)

/-- Definitional expansion of `saturationGamePayoff`. -/
theorem saturationGamePayoff_def (c₀ c₁ c₂ r eta mu fBar : ℝ) :
    saturationGamePayoff c₀ c₁ c₂ r eta mu fBar = fun i x ↦
      if i = 0 then attackerSaturationUtility c₀ c₁ r eta mu (x 0) (x 1)
      else operatorSaturationUtility c₀ c₂ r eta mu fBar (x 0) (x 1) := rfl

/-- Player $0$ (attacker) payoff in `saturationGamePayoff`. -/
@[simp, grind =]
theorem saturationGamePayoff_zero (c₀ c₁ c₂ r eta mu fBar : ℝ) (x : Fin 2 → ℝ) :
    saturationGamePayoff c₀ c₁ c₂ r eta mu fBar 0 x =
      attackerSaturationUtility c₀ c₁ r eta mu (x 0) (x 1) := rfl

/-- Player $1$ (system operator) payoff in `saturationGamePayoff`. -/
@[simp, grind =]
theorem saturationGamePayoff_one (c₀ c₁ c₂ r eta mu fBar : ℝ) (x : Fin 2 → ℝ) :
    saturationGamePayoff c₀ c₁ c₂ r eta mu fBar 1 x =
      operatorSaturationUtility c₀ c₂ r eta mu fBar (x 0) (x 1) := rfl

/-- Pure-strategy Nash equilibrium $(\lambda^*, f^*)$ of the saturation-rate security game with
finite queuing delay and strictly feasible operator capacity $f^* < \bar{f}$. -/
def IsSaturationNashEquilibrium (c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar : ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (saturationStrategySet lamBar fBar)
    (saturationGamePayoff c₀ c₁ c₂ r eta mu fBar) ![lamStar, fStar] ∧
    meanQueueLength r lamStar mu fStar (eta * fStar) ≠ ⊤ ∧ fStar < fBar

/-- Definitional equality for `IsSaturationNashEquilibrium`. -/
theorem isSaturationNashEquilibrium_def (c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar : ℝ) :
    IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar =
      (GameTheory.IsNashEquilibriumOn (saturationStrategySet lamBar fBar)
        (saturationGamePayoff c₀ c₁ c₂ r eta mu fBar) ![lamStar, fStar] ∧
        meanQueueLength r lamStar mu fStar (eta * fStar) ≠ ⊤ ∧ fStar < fBar) := rfl

/-- Explicit two-player unilateral optimality characterization of `IsSaturationNashEquilibrium`. -/
theorem isSaturationNashEquilibrium_iff_unilateral
    {c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar : ℝ} :
    IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar ↔
      lamStar ∈ Set.Icc 0 lamBar ∧ fStar ∈ Set.Ico 0 fBar ∧
      meanQueueLength r lamStar mu fStar (eta * fStar) ≠ ⊤ ∧
      (∀ lam ∈ Set.Icc 0 lamBar, attackerSaturationUtility c₀ c₁ r eta mu lam fStar ≤
        attackerSaturationUtility c₀ c₁ r eta mu lamStar fStar) ∧
      (∀ f ∈ Set.Icc 0 fBar, operatorSaturationUtility c₀ c₂ r eta mu fBar lamStar f ≤
        operatorSaturationUtility c₀ c₂ r eta mu fBar lamStar fStar) := by
  rw [isSaturationNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  have h0 : ∀ lam : ℝ, Function.update ![lamStar, fStar] 0 lam 0 = lam ∧
      Function.update ![lamStar, fStar] 0 lam 1 = fStar := fun _ ↦ ⟨rfl, rfl⟩
  have h1 : ∀ f : ℝ, Function.update ![lamStar, fStar] 1 f 0 = lamStar ∧
      Function.update ![lamStar, fStar] 1 f 1 = f := fun _ ↦ ⟨rfl, rfl⟩
  simp only [saturationStrategySet_zero, saturationStrategySet_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, saturationGamePayoff_zero,
    saturationGamePayoff_one, Set.mem_Icc, Set.mem_Ico]
  exact ⟨fun ⟨⟨⟨hl, hf⟩, ⟨b0, b1⟩⟩, hne, hlt⟩ ↦ ⟨hl, ⟨hf.1, hlt⟩, hne,
      fun y hy ↦ by simpa [(h0 y).1, (h0 y).2] using b0 y hy,
      fun y hy ↦ by simpa [(h1 y).1, (h1 y).2] using b1 y hy⟩,
    fun ⟨hl, ⟨hf0, hlt⟩, hne, b0, b1⟩ ↦ ⟨⟨⟨hl, ⟨hf0, hlt.le⟩⟩,
      ⟨fun y hy ↦ by simpa [(h0 y).1, (h0 y).2] using b0 y hy,
       fun y hy ↦ by simpa [(h1 y).1, (h1 y).2] using b1 y hy⟩⟩, hne, hlt⟩⟩

/-- Whenever maximal capacity stabilizes peak attacks ($(\bar{\lambda} + \mu) r < \mu \bar{f} +
\bar{\lambda}(\eta \bar{f})$ with $c_0 > 0$, $\mu > 0$, $r \ge 0$, $0 \le \eta < 1$),
`IsSaturationNashEquilibrium` coincides with bare `GameTheory.IsNashEquilibriumOn`. -/
theorem isSaturationNashEquilibrium_iff_isNashEquilibriumOn
    {c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar : ℝ} (hc₀ : 0 < c₀) (hmu : 0 < mu) (hr : 0 ≤ r)
    (heta₀ : 0 ≤ eta) (heta₁ : eta < 1)
    (hstab : (lamBar + mu) * r < mu * fBar + lamBar * (eta * fBar)) :
    IsSaturationNashEquilibrium c₀ c₁ c₂ lamBar mu fBar r eta lamStar fStar ↔
      GameTheory.IsNashEquilibriumOn (saturationStrategySet lamBar fBar)
        (saturationGamePayoff c₀ c₁ c₂ r eta mu fBar) ![lamStar, fStar] := by
  refine ⟨fun h ↦ h.1, fun hNE ↦ ⟨hNE, ?_⟩⟩
  have hlamStar : lamStar ∈ Set.Icc 0 lamBar := by simpa using hNE.mem 0
  have hlamBar : 0 ≤ lamBar := hlamStar.1.trans hlamStar.2
  have hfBar_pos : 0 < fBar := pos_of_mul_pos_right
    (by linarith [mul_nonneg (by linarith : 0 ≤ lamBar + mu) hr] : 0 < (mu + eta * lamBar) * fBar)
    (by nlinarith)
  have hstab_star : (lamStar + mu) * r < (eta * lamStar + mu) * fBar := by
    rcases le_or_gt r (eta * fBar) with hle | hgt
    · have : (lamBar + mu) * r < (lamBar + mu) * fBar := by
        linarith [mul_nonneg (mul_nonneg hlamBar hfBar_pos.le) (sub_nonneg.mpr heta₁.le)]
      have hrfBar : r < fBar := lt_of_mul_lt_mul_left this (by linarith)
      nlinarith [hlamStar.1]
    · nlinarith [hlamStar.2]
  have heta_den : 0 < eta * lamStar + mu := by nlinarith [hlamStar.1]
  let fMin := (lamStar + mu) / (eta * lamStar + mu) * r
  have hfMin_nonneg : 0 ≤ fMin := mul_nonneg (div_nonneg (by linarith [hlamStar.1]) heta_den.le) hr
  have hfMin_lt : fMin < fBar := by
    dsimp only [fMin]; rw [div_mul_eq_mul_div, div_lt_iff₀ heta_den]; linarith
  let f₀ := (fMin + fBar) / 2
  have hf₀_mem : f₀ ∈ Set.Icc 0 fBar := ⟨by dsimp only [f₀]; linarith, by dsimp only [f₀]; linarith⟩
  have hf₀_lt : f₀ < fBar := by dsimp only [f₀]; linarith
  have hfMin_lt_f₀ : fMin < f₀ := by dsimp only [f₀]; linarith
  have hstab_f₀ : (lamStar + mu) * r < mu * f₀ + lamStar * (eta * f₀) := by
    have hdiv := (div_lt_iff₀ heta_den).mp (by simpa [fMin, div_mul_eq_mul_div] using hfMin_lt_f₀)
    linarith
  have hu_f₀_ne_bot : operatorSaturationUtility c₀ c₂ r eta mu fBar lamStar f₀ ≠ ⊥ := by
    rcases le_or_gt r (eta * f₀) with hle | hgt
    · rw [operatorSaturationUtility_of_le hr hle hf₀_lt]; exact EReal.coe_ne_bot _
    · rw [operatorSaturationUtility_of_stable hgt hlamStar.1 hmu hstab_f₀ hf₀_lt]
      exact EReal.coe_ne_bot _
  have hbr : operatorSaturationUtility c₀ c₂ r eta mu fBar lamStar f₀ ≤
      operatorSaturationUtility c₀ c₂ r eta mu fBar lamStar fStar := by
    simpa [Function.update] using hNE.le (i := 1) (y := f₀) (by simpa using hf₀_mem)
  have hu_star_ne_bot : operatorSaturationUtility c₀ c₂ r eta mu fBar lamStar fStar ≠ ⊥ :=
    fun hbot ↦ hu_f₀_ne_bot (le_bot_iff.mp (hbr.trans_eq hbot))
  refine ⟨fun htop ↦ hu_star_ne_bot ?_, ?_⟩
  · rw [operatorSaturationUtility_def, htop, EReal.coe_mul_top_of_pos hc₀, EReal.neg_top,
      EReal.bot_sub]
  · by_contra hge
    exact hu_star_ne_bot (operatorSaturationUtility_eq_bot_of_ge (not_lt.mp hge))

/-- Attacker utility $u_1'(\lambda, \mu) = c_0 \bar{X}(\lambda, \mu, f) - c_1 \lambda$ when the
system operator selects recovery rate $\mu$. -/
noncomputable def attackerRecoveryUtility (c₀ c₁ r f f' lam mu : ℝ) : EReal :=
  (c₀ : EReal) * meanQueueLength r lam mu f f' - ((c₁ * lam : ℝ) : EReal)

/-- Definitional expansion of `attackerRecoveryUtility`. -/
theorem attackerRecoveryUtility_def (c₀ c₁ r f f' lam mu : ℝ) :
    attackerRecoveryUtility c₀ c₁ r f f' lam mu =
      (c₀ : EReal) * meanQueueLength r lam mu f f' - ((c₁ * lam : ℝ) : EReal) := rfl

/-- Underloaded evaluation of `attackerRecoveryUtility` when $0 \le r \le f'$. -/
theorem attackerRecoveryUtility_of_le {c₀ c₁ r f f' lam mu : ℝ} (hr0 : 0 ≤ r) (hrf' : r ≤ f') :
    attackerRecoveryUtility c₀ c₁ r f f' lam mu = ((-(c₁ * lam) : ℝ) : EReal) := by
  rw [attackerRecoveryUtility_def, meanQueueLength_of_le hr0 hrf', mul_zero, zero_sub,
    EReal.coe_neg]

/-- Stable middle-regime evaluation of `attackerRecoveryUtility`. -/
theorem attackerRecoveryUtility_of_stable {c₀ c₁ r f f' lam mu : ℝ} (hf'r : f' < r)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hstab : (lam + mu) * r < mu * f + lam * f') :
    attackerRecoveryUtility c₀ c₁ r f f' lam mu =
      ((c₀ * meanQueueFormula r lam mu f f' - c₁ * lam : ℝ) : EReal) := by
  rw [attackerRecoveryUtility_def, meanQueueLength_of_stable hf'r hlam hmu hstab,
    ← EReal.coe_mul, ← EReal.coe_sub]

/-- At $\lambda = 0$, `attackerRecoveryUtility` vanishes whenever $0 \le r < f$ and $\mu > 0$. -/
theorem attackerRecoveryUtility_zero_lam {c₀ c₁ r f f' mu : ℝ} (hr0 : 0 ≤ r) (hrf : r < f)
    (hmu : 0 < mu) : attackerRecoveryUtility c₀ c₁ r f f' 0 mu = 0 := by
  rw [attackerRecoveryUtility_def, meanQueueLength_zero_lam hr0 hrf hmu, mul_zero, mul_zero,
    EReal.coe_zero, sub_zero]

/-- System operator utility $u_2'(\lambda, \mu) = -c_0 \bar{X}(\lambda, \mu, f) - c_2' \mu$ when
selecting recovery rate $\mu$. -/
noncomputable def operatorRecoveryUtility (c₀ c₂' r f f' lam mu : ℝ) : EReal :=
  -((c₀ : EReal) * meanQueueLength r lam mu f f') - ((c₂' * mu : ℝ) : EReal)

/-- Definitional expansion of `operatorRecoveryUtility`. -/
theorem operatorRecoveryUtility_def (c₀ c₂' r f f' lam mu : ℝ) :
    operatorRecoveryUtility c₀ c₂' r f f' lam mu =
      -((c₀ : EReal) * meanQueueLength r lam mu f f') - ((c₂' * mu : ℝ) : EReal) := rfl

/-- Underloaded evaluation of `operatorRecoveryUtility` when $0 \le r \le f'$. -/
theorem operatorRecoveryUtility_of_le {c₀ c₂' r f f' lam mu : ℝ} (hr0 : 0 ≤ r) (hrf' : r ≤ f') :
    operatorRecoveryUtility c₀ c₂' r f f' lam mu = ((-(c₂' * mu) : ℝ) : EReal) := by
  rw [operatorRecoveryUtility_def, meanQueueLength_of_le hr0 hrf', mul_zero, neg_zero, zero_sub,
    EReal.coe_neg]

/-- Stable middle-regime evaluation of `operatorRecoveryUtility`. -/
theorem operatorRecoveryUtility_of_stable {c₀ c₂' r f f' lam mu : ℝ} (hf'r : f' < r)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hstab : (lam + mu) * r < mu * f + lam * f') :
    operatorRecoveryUtility c₀ c₂' r f f' lam mu =
      ((-c₀ * meanQueueFormula r lam mu f f' - c₂' * mu : ℝ) : EReal) := by
  rw [operatorRecoveryUtility_def, meanQueueLength_of_stable hf'r hlam hmu hstab,
    ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_sub, neg_mul]

/-- Unstable evaluation of `operatorRecoveryUtility` when $c_0 > 0$ and $f' < r$. -/
theorem operatorRecoveryUtility_eq_bot_of_unstable {c₀ c₂' r f f' lam mu : ℝ} (hc₀ : 0 < c₀)
    (hf'r : f' < r) (hunst : mu ≤ 0 ∨ lam + mu ≤ 0 ∨ mu * f + lam * f' ≤ (lam + mu) * r) :
    operatorRecoveryUtility c₀ c₂' r f f' lam mu = ⊥ := by
  rw [operatorRecoveryUtility_def, meanQueueLength_eq_top_of_unstable hf'r hunst,
    EReal.coe_mul_top_of_pos hc₀, EReal.neg_top, EReal.bot_sub]

/-- Feasible strategy sets $S_0 = [0, \bar{\lambda}]$ and $S_1 = [0, \bar{\mu}]$ for Scenario 2. -/
def recoveryStrategySet (lamBar muBar : ℝ) : Fin 2 → Set ℝ := ![Set.Icc 0 lamBar, Set.Icc 0 muBar]

/-- Definitional expansion of `recoveryStrategySet`. -/
theorem recoveryStrategySet_def (lamBar muBar : ℝ) :
    recoveryStrategySet lamBar muBar = ![Set.Icc 0 lamBar, Set.Icc 0 muBar] := rfl

/-- Attacker feasible strategy set $[0, \bar{\lambda}]$ in the recovery-rate game. -/
@[simp, grind =]
theorem recoveryStrategySet_zero (lamBar muBar : ℝ) :
    recoveryStrategySet lamBar muBar 0 = Set.Icc 0 lamBar := rfl

/-- Operator feasible strategy set $[0, \bar{\mu}]$ in the recovery-rate game. -/
@[simp, grind =]
theorem recoveryStrategySet_one (lamBar muBar : ℝ) :
    recoveryStrategySet lamBar muBar 1 = Set.Icc 0 muBar := rfl

/-- Two-player payoff map on `Fin 2` for the recovery-rate security game. -/
noncomputable def recoveryGamePayoff (c₀ c₁ c₂' r f f' : ℝ) : Fin 2 → (Fin 2 → ℝ) → EReal :=
  fun i x ↦ if i = 0 then attackerRecoveryUtility c₀ c₁ r f f' (x 0) (x 1)
    else operatorRecoveryUtility c₀ c₂' r f f' (x 0) (x 1)

/-- Definitional expansion of `recoveryGamePayoff`. -/
theorem recoveryGamePayoff_def (c₀ c₁ c₂' r f f' : ℝ) :
    recoveryGamePayoff c₀ c₁ c₂' r f f' = fun i x ↦
      if i = 0 then attackerRecoveryUtility c₀ c₁ r f f' (x 0) (x 1)
      else operatorRecoveryUtility c₀ c₂' r f f' (x 0) (x 1) := rfl

/-- Player $0$ (attacker) payoff in `recoveryGamePayoff`. -/
@[simp, grind =]
theorem recoveryGamePayoff_zero (c₀ c₁ c₂' r f f' : ℝ) (x : Fin 2 → ℝ) :
    recoveryGamePayoff c₀ c₁ c₂' r f f' 0 x =
      attackerRecoveryUtility c₀ c₁ r f f' (x 0) (x 1) := rfl

/-- Player $1$ (system operator) payoff in `recoveryGamePayoff`. -/
@[simp, grind =]
theorem recoveryGamePayoff_one (c₀ c₁ c₂' r f f' : ℝ) (x : Fin 2 → ℝ) :
    recoveryGamePayoff c₀ c₁ c₂' r f f' 1 x =
      operatorRecoveryUtility c₀ c₂' r f f' (x 0) (x 1) := rfl

/-- Pure-strategy Nash equilibrium $(\lambda^*, \mu^*)$ of the recovery-rate security game with
finite queuing delay. -/
def IsRecoveryNashEquilibrium (c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (recoveryStrategySet lamBar muBar)
    (recoveryGamePayoff c₀ c₁ c₂' r f f') ![lamStar, muStar] ∧
    meanQueueLength r lamStar muStar f f' ≠ ⊤

/-- Definitional equality for `IsRecoveryNashEquilibrium`. -/
theorem isRecoveryNashEquilibrium_def (c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ) :
    IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar =
      (GameTheory.IsNashEquilibriumOn (recoveryStrategySet lamBar muBar)
        (recoveryGamePayoff c₀ c₁ c₂' r f f') ![lamStar, muStar] ∧
        meanQueueLength r lamStar muStar f f' ≠ ⊤) := rfl

/-- Explicit two-player unilateral optimality characterization of `IsRecoveryNashEquilibrium`. -/
theorem isRecoveryNashEquilibrium_iff_unilateral
    {c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ} :
    IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar ↔
      lamStar ∈ Set.Icc 0 lamBar ∧ muStar ∈ Set.Icc 0 muBar ∧
      meanQueueLength r lamStar muStar f f' ≠ ⊤ ∧
      (∀ lam ∈ Set.Icc 0 lamBar, attackerRecoveryUtility c₀ c₁ r f f' lam muStar ≤
        attackerRecoveryUtility c₀ c₁ r f f' lamStar muStar) ∧
      (∀ mu ∈ Set.Icc 0 muBar, operatorRecoveryUtility c₀ c₂' r f f' lamStar mu ≤
        operatorRecoveryUtility c₀ c₂' r f f' lamStar muStar) := by
  rw [isRecoveryNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  have h0 : ∀ lam : ℝ, Function.update ![lamStar, muStar] 0 lam 0 = lam ∧
      Function.update ![lamStar, muStar] 0 lam 1 = muStar := fun _ ↦ ⟨rfl, rfl⟩
  have h1 : ∀ mu : ℝ, Function.update ![lamStar, muStar] 1 mu 0 = lamStar ∧
      Function.update ![lamStar, muStar] 1 mu 1 = mu := fun _ ↦ ⟨rfl, rfl⟩
  simp only [recoveryStrategySet_zero, recoveryStrategySet_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, recoveryGamePayoff_zero, recoveryGamePayoff_one]
  exact ⟨fun ⟨⟨⟨hl, hm⟩, ⟨b0, b1⟩⟩, hne⟩ ↦ ⟨hl, hm, hne,
      fun y hy ↦ by simpa [(h0 y).1, (h0 y).2] using b0 y hy,
      fun y hy ↦ by simpa [(h1 y).1, (h1 y).2] using b1 y hy⟩,
    fun ⟨hl, hm, hne, b0, b1⟩ ↦ ⟨⟨⟨hl, hm⟩,
      ⟨fun y hy ↦ by simpa [(h0 y).1, (h0 y).2] using b0 y hy,
       fun y hy ↦ by simpa [(h1 y).1, (h1 y).2] using b1 y hy⟩⟩, hne⟩⟩

/-- Whenever the system is either underloaded ($0 \le r \le f'$) or maximal recovery stabilizes
peak attacks ($f' < r$ and $(\bar{\lambda} + \bar{\mu}) r < \bar{\mu} f + \bar{\lambda} f'$ with
$c_0 > 0$ and $\bar{\mu} > 0$), `IsRecoveryNashEquilibrium` coincides with bare
`GameTheory.IsNashEquilibriumOn`. -/
theorem isRecoveryNashEquilibrium_iff_isNashEquilibriumOn
    {c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar : ℝ} (hc₀ : 0 < c₀) (hmuBar : 0 < muBar)
    (hr : 0 ≤ r) (hstab : r ≤ f' ∨ f' < r ∧ (lamBar + muBar) * r < muBar * f + lamBar * f') :
    IsRecoveryNashEquilibrium c₀ c₁ c₂' lamBar muBar r f f' lamStar muStar ↔
      GameTheory.IsNashEquilibriumOn (recoveryStrategySet lamBar muBar)
        (recoveryGamePayoff c₀ c₁ c₂' r f f') ![lamStar, muStar] := by
  refine ⟨fun h ↦ h.1, fun hNE ↦ ⟨hNE, ?_⟩⟩
  rcases hstab with hle | ⟨hf'r, hstab'⟩
  · rw [meanQueueLength_of_le hr hle]; exact EReal.zero_ne_top
  · have hlamStar : lamStar ∈ Set.Icc 0 lamBar := by simpa using hNE.mem 0
    have hstab_star : (lamStar + muBar) * r < muBar * f + lamStar * f' := by nlinarith [hlamStar.2]
    have hu_bar_ne_bot : operatorRecoveryUtility c₀ c₂' r f f' lamStar muBar ≠ ⊥ := by
      rw [operatorRecoveryUtility_of_stable hf'r hlamStar.1 hmuBar hstab_star]
      exact EReal.coe_ne_bot _
    have hbr : operatorRecoveryUtility c₀ c₂' r f f' lamStar muBar ≤
        operatorRecoveryUtility c₀ c₂' r f f' lamStar muStar := by
      simpa [Function.update] using hNE.le (i := 1) (y := muBar) (by simp [hmuBar.le])
    have hu_star_ne_bot : operatorRecoveryUtility c₀ c₂' r f f' lamStar muStar ≠ ⊥ :=
      fun hbot ↦ hu_bar_ne_bot (le_bot_iff.mp (hbr.trans_eq hbot))
    intro htop; refine hu_star_ne_bot ?_
    rw [operatorRecoveryUtility_def, htop, EReal.coe_mul_top_of_pos hc₀, EReal.neg_top,
      EReal.bot_sub]

end Papers.arxiv_2204_08187

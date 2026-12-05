module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk, "Super Resolution for
Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks", arXiv:2204.07413 (v1),
https://arxiv.org/abs/2204.07413. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2204_07413.Preliminaries
public import Papers.arxiv_2204_07413.TimeSplitting

/-!
# Stabilized Physics-Informed Neural Network Operators, Rollouts, and Feedback Stability

This module formalizes the Stabilized Physics-Informed Neural Network (SPINN) operator steps,
unknown time-independent forcing absorption, Chorin projection comparison estimates, discrete-time
2D spatial-average innovation rollouts, open-loop observation blindness at zero gain, discrete
Hilbert-space feedback contraction, and large-gain forward-Euler numerical instability from Sections
I, IV.1, IV.3, and V.A–B of Mykhaylo Zayats, Małgorzata J. Zimoń, Kyongmin Yeo, and Sergiy Zhuk,
*Super Resolution for Turbulent Flows in 2D: Stabilized Physics Informed Neural Networks*
(`arXiv:2204.07413v1`).

## Main declarations

* `Papers.arxiv_2204_07413.spinnOperatorStep`,
  `Papers.arxiv_2204_07413.spinnKnownForcingOperatorStep`,
  `Papers.arxiv_2204_07413.spinnCorrectionStep`,
  `Papers.arxiv_2204_07413.spinnKnownForcingStep`,
  `Papers.arxiv_2204_07413.spinnCorrectionStep_eq_splitCorrectionStep`,
  `Papers.arxiv_2204_07413.norm_spinnCorrectionStep_sub_splitCorrectionStep_le`,
  `Papers.arxiv_2204_07413.setIntegral_norm_spinnCorrectionStep_sub_splitCorrectionStep_sq_le`,
  `Papers.arxiv_2204_07413.image_spinnGeneralRollout_eq_knownForcing`,
  `Papers.arxiv_2204_07413.sInf_loss_spinnGeneralRollout_eq_knownForcing`.
* `Papers.arxiv_2204_07413.vecDomainCellAvg`, `Papers.arxiv_2204_07413.vecCellInnovation`,
  `Papers.arxiv_2204_07413.coeFn_luenbergerInnovation_spatialAvgObsCLM_ae_eq_vecCellInnovation`,
  `Papers.arxiv_2204_07413.discreteSpinnStep`, `Papers.arxiv_2204_07413.discreteSpinnRollout`,
  `Papers.arxiv_2204_07413.discreteSpinnRollout_add`,
  `Papers.arxiv_2204_07413.discreteSpinnRollout_zero_gain_eq`,
  `Papers.arxiv_2204_07413.discreteSpinnStep_const_net_ne_of_obs_ne`.
* `Papers.arxiv_2204_07413.luenbergerSpinnStep`,
  `Papers.arxiv_2204_07413.luenbergerSpinnRollout`,
  `Papers.arxiv_2204_07413.spinnContractionFactor`,
  `Papers.arxiv_2204_07413.norm_luenbergerSpinnRollout_error_le`,
  `Papers.arxiv_2204_07413.tendsto_zero_luenbergerSpinnRollout_of_exact`,
  `Papers.arxiv_2204_07413.norm_luenbergerSpinnRollout_error_le_of_observability`,
  `Papers.arxiv_2204_07413.eulerInnovationStep`,
  `Papers.arxiv_2204_07413.eulerInnovationRollout`,
  `Papers.arxiv_2204_07413.tendsto_atTop_norm_sub_eulerInnovationRollout`,
  `Papers.arxiv_2204_07413.exists_init_tendsto_atTop_eulerInnovationRollout`.

## Source correspondence

* Section IV.3 (`network_design.tex:79–85`, Eq. (19)) and Section V.B
  (`experiments.tex:72–79`, Eq. (22), `introduction.tex:12`): neural projection-and-forcing step,
  Chorin projection recovery, and unknown-forcing rollout/loss equivalence.
* Section I (`introduction.tex:21–26`), Section IV (`network_design.tex:3–8, 63–73, 85`, Eq. (11),
  Algorithm 1), and Section V.A (`experiments.tex:64`): discrete SPINN rollouts, $\gamma = 0$
  observation blindness, $\gamma > 0$ Hilbert-space contraction, and $\gamma \gg 10$ forward-Euler
  numerical instability.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2204_07413

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ENNReal Gradient InnerProductSpace Laplacian Topology

/-! ### 1. Neural Projection-and-Forcing Step and Unknown-Forcing Absorption -/

section OperatorSteps

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Abstract vector-space SPINN correction update $z^{t+1} = z^* + \delta t \, H(z^*)$. -/
def spinnOperatorStep (dt : ℝ) (H : X → X) (zStar : X) : X := zStar + dt • H zStar
theorem spinnOperatorStep_def (dt : ℝ) (H : X → X) :
    spinnOperatorStep dt H = fun zStar ↦ zStar + dt • H zStar := rfl
@[simp, grind =] theorem spinnOperatorStep_apply (dt : ℝ) (H : X → X) (zStar : X) :
    spinnOperatorStep dt H zStar = zStar + dt • H zStar := rfl

/-- Abstract vector-space SPINN update with explicit known forcing $f$:
$z^{t+1} = z^* + \delta t \, H(z^*) + \delta t \, f$. -/
def spinnKnownForcingOperatorStep (dt : ℝ) (H : X → X) (f zStar : X) : X :=
  zStar + dt • H zStar + dt • f
theorem spinnKnownForcingOperatorStep_def (dt : ℝ) (H : X → X) (f : X) :
    spinnKnownForcingOperatorStep dt H f = fun zStar ↦ zStar + dt • H zStar + dt • f := rfl
@[simp, grind =] theorem spinnKnownForcingOperatorStep_apply (dt : ℝ) (H : X → X) (f zStar : X) :
    spinnKnownForcingOperatorStep dt H f zStar = zStar + dt • H zStar + dt • f := rfl

/-- Absorbing $f$ into $H$ turns `spinnOperatorStep` into `spinnKnownForcingOperatorStep`. -/
theorem spinnOperatorStep_add_forcing_eq (dt : ℝ) (H : X → X) (f zStar : X) :
    spinnOperatorStep dt (fun w ↦ H w + f) zStar = spinnKnownForcingOperatorStep dt H f zStar := by
  simp only [spinnOperatorStep_apply, spinnKnownForcingOperatorStep_apply, smul_add, add_assoc]

end OperatorSteps

section PointwiseFieldSteps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pointwise SPINN neural projection-and-forcing step
$\vec z^{\,t+1}(x) = \vec z^{\,*}(x) + \delta t \, H(\vec z^{\,*})(x)$. -/
def spinnCorrectionStep (dt : ℝ) (H : (E → E) → (E → E)) (zStar : E → E) (x : E) : E :=
  zStar x + dt • H zStar x
theorem spinnCorrectionStep_def (dt : ℝ) (H : (E → E) → (E → E)) (zStar : E → E) :
    spinnCorrectionStep dt H zStar = fun x ↦ zStar x + dt • H zStar x := rfl
@[simp, grind =] theorem spinnCorrectionStep_apply (dt : ℝ) (H : (E → E) → (E → E))
    (zStar : E → E) (x : E) : spinnCorrectionStep dt H zStar x = zStar x + dt • H zStar x := rfl

/-- `spinnCorrectionStep` is the function-space specialization of `spinnOperatorStep`. -/
theorem spinnCorrectionStep_eq_spinnOperatorStep (dt : ℝ) (H : (E → E) → (E → E))
    (zStar : E → E) : spinnCorrectionStep dt H zStar = spinnOperatorStep dt H zStar := rfl

/-- Known-forcing SPINN step
$\vec z^{\,t+1}(x) = \vec z^{\,*}(x) + \delta t \, H(\vec z^{\,*})(x) + \delta t \, \vec f(x)$. -/
def spinnKnownForcingStep (dt : ℝ) (H : (E → E) → (E → E)) (f zStar : E → E) (x : E) : E :=
  zStar x + dt • H zStar x + dt • f x
theorem spinnKnownForcingStep_def (dt : ℝ) (H : (E → E) → (E → E)) (f zStar : E → E) :
    spinnKnownForcingStep dt H f zStar = fun x ↦ zStar x + dt • H zStar x + dt • f x := rfl
@[simp, grind =] theorem spinnKnownForcingStep_apply (dt : ℝ) (H : (E → E) → (E → E))
    (f zStar : E → E) (x : E) :
    spinnKnownForcingStep dt H f zStar x = zStar x + dt • H zStar x + dt • f x := rfl

/-- Shifting $H$ by $+\vec f$ turns `spinnCorrectionStep` into `spinnKnownForcingStep`. -/
theorem spinnCorrectionStep_add_forcing_eq_spinnKnownForcingStep (dt : ℝ)
    (H : (E → E) → (E → E)) (f zStar : E → E) :
    spinnCorrectionStep dt (fun w x ↦ H w x + f x) zStar = spinnKnownForcingStep dt H f zStar := by
  ext x; simp only [spinnCorrectionStep_apply, spinnKnownForcingStep_apply, smul_add, add_assoc]

/-- Shifting $H$ by $-\vec f$ turns `spinnKnownForcingStep` into `spinnCorrectionStep`. -/
theorem spinnKnownForcingStep_sub_forcing_eq_spinnCorrectionStep (dt : ℝ)
    (H : (E → E) → (E → E)) (f z₀ : E → E) :
    spinnKnownForcingStep dt (fun w x ↦ H w x - f x) f z₀ = spinnCorrectionStep dt H z₀ := by
  ext x; simp only [spinnCorrectionStep_apply, spinnKnownForcingStep_apply]; module

/-- Multi-step rollout with tentative-velocity family `T` and `spinnCorrectionStep`. -/
def spinnGeneralRollout (dt : ℝ) (T : ℕ → (E → E) → (E → E)) (H : (E → E) → (E → E))
    (z₀ : E → E) : ℕ → (E → E)
  | 0 => z₀
  | t + 1 => spinnCorrectionStep dt H (T t (spinnGeneralRollout dt T H z₀ t))
@[simp, grind =] theorem spinnGeneralRollout_zero (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (H : (E → E) → (E → E)) (z₀ : E → E) : spinnGeneralRollout dt T H z₀ 0 = z₀ := rfl
@[simp, grind =] theorem spinnGeneralRollout_succ (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (H : (E → E) → (E → E)) (z₀ : E → E) (t : ℕ) :
    spinnGeneralRollout dt T H z₀ (t + 1) =
      spinnCorrectionStep dt H (T t (spinnGeneralRollout dt T H z₀ t)) := rfl

/-- Multi-step rollout with tentative-velocity family `T` and `spinnKnownForcingStep`. -/
def spinnKnownForcingRollout (dt : ℝ) (T : ℕ → (E → E) → (E → E)) (H : (E → E) → (E → E))
    (f z₀ : E → E) : ℕ → (E → E)
  | 0 => z₀
  | t + 1 => spinnKnownForcingStep dt H f (T t (spinnKnownForcingRollout dt T H f z₀ t))
@[simp, grind =] theorem spinnKnownForcingRollout_zero (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (H : (E → E) → (E → E)) (f z₀ : E → E) : spinnKnownForcingRollout dt T H f z₀ 0 = z₀ := rfl
@[simp, grind =] theorem spinnKnownForcingRollout_succ (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (H : (E → E) → (E → E)) (f z₀ : E → E) (t : ℕ) :
    spinnKnownForcingRollout dt T H f z₀ (t + 1) =
      spinnKnownForcingStep dt H f (T t (spinnKnownForcingRollout dt T H f z₀ t)) := rfl

/-- Shifting the operator `H` by `+f` converts `spinnGeneralRollout` into
`spinnKnownForcingRollout` at every step. -/
theorem spinnGeneralRollout_add_forcing_eq (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (H : (E → E) → (E → E)) (f z₀ : E → E) :
    spinnGeneralRollout dt T (fun w x ↦ H w x + f x) z₀ = spinnKnownForcingRollout dt T H f z₀ := by
  ext t x; induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [spinnGeneralRollout_succ, spinnKnownForcingRollout_succ, funext ih,
      spinnCorrectionStep_add_forcing_eq_spinnKnownForcingStep]

/-- Shifting the operator `H` by `-f` converts `spinnKnownForcingRollout` into
`spinnGeneralRollout` at every step. -/
theorem spinnKnownForcingRollout_sub_forcing_eq (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (H : (E → E) → (E → E)) (f z₀ : E → E) :
    spinnKnownForcingRollout dt T (fun w x ↦ H w x - f x) f z₀ = spinnGeneralRollout dt T H z₀ := by
  rw [← spinnGeneralRollout_add_forcing_eq]; congr 1; ext w x; exact sub_add_cancel (H w x) (f x)

/-- Over any operator class `𝓗` closed under adding and subtracting a time-independent field `f`,
the set of trajectories realized by `spinnGeneralRollout` coincides with that realized by
`spinnKnownForcingRollout`. -/
theorem image_spinnGeneralRollout_eq_knownForcing (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (f z₀ : E → E) {𝓗 : Set ((E → E) → (E → E))}
    (hadd : ∀ H ∈ 𝓗, (fun w x ↦ H w x + f x) ∈ 𝓗) (hsub : ∀ H ∈ 𝓗, (fun w x ↦ H w x - f x) ∈ 𝓗) :
    (fun H ↦ spinnGeneralRollout dt T H z₀) '' 𝓗 =
      (fun H ↦ spinnKnownForcingRollout dt T H f z₀) '' 𝓗 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨H, hH, rfl⟩
    exact ⟨fun w x ↦ H w x - f x, hsub H hH, spinnKnownForcingRollout_sub_forcing_eq dt T H f z₀⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact ⟨fun w x ↦ H w x + f x, hadd H hH, spinnGeneralRollout_add_forcing_eq dt T H f z₀⟩

/-- Over any nonempty operator class `𝓗` closed under adding and subtracting `f`, any nonnegative
trajectory loss `L` attains the exact same infimum (`sInf`) under unknown-forcing and known-forcing
rollouts. -/
theorem sInf_loss_spinnGeneralRollout_eq_knownForcing (dt : ℝ) (T : ℕ → (E → E) → (E → E))
    (f z₀ : E → E) {𝓗 : Set ((E → E) → (E → E))} (h𝓗 : 𝓗.Nonempty)
    (hadd : ∀ H ∈ 𝓗, (fun w x ↦ H w x + f x) ∈ 𝓗) (hsub : ∀ H ∈ 𝓗, (fun w x ↦ H w x - f x) ∈ 𝓗)
    {L : (ℕ → (E → E)) → ℝ} (hL : ∀ z, 0 ≤ L z) :
    let imgUnknown := (fun H ↦ L (spinnGeneralRollout dt T H z₀)) '' 𝓗
    let imgKnown := (fun H ↦ L (spinnKnownForcingRollout dt T H f z₀)) '' 𝓗
    imgUnknown.Nonempty ∧ BddBelow imgUnknown ∧ imgKnown.Nonempty ∧ BddBelow imgKnown ∧
      0 ≤ sInf imgUnknown ∧ sInf imgUnknown = sInf imgKnown := by
  intro imgUnknown imgKnown
  have himg : imgUnknown = imgKnown := by
    simpa only [imgUnknown, imgKnown, Set.image_image] using
      congrArg (Set.image L) (image_spinnGeneralRollout_eq_knownForcing dt T f z₀ hadd hsub)
  have hne : imgUnknown.Nonempty := h𝓗.image _
  have hbdd : BddBelow imgUnknown := ⟨0, by rintro _ ⟨H, _, rfl⟩; exact hL _⟩
  exact ⟨hne, hbdd, himg ▸ hne, himg ▸ hbdd,
    le_csInf hne (by rintro _ ⟨H, _, rfl⟩; exact hL _), congrArg sInf himg⟩

end PointwiseFieldSteps

section ChorinComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When $H(\vec z^{\,*})(x) = -\nabla p^{t+1}(x) + \vec g(x)$, `spinnCorrectionStep` recovers
`splitCorrectionStep` identically. -/
theorem spinnCorrectionStep_eq_splitCorrectionStep
    {dt : ℝ} {H : (E → E) → (E → E)} {zStar g : E → E} {pNext : E → ℝ}
    (hH : H zStar = fun x ↦ -∇ pNext x + g x) :
    spinnCorrectionStep dt H zStar = splitCorrectionStep dt zStar pNext g := by
  ext x; simp only [spinnCorrectionStep_apply, hH, splitCorrectionStep_apply]; module

/-- Full one-step forward-Euler update formula when `spinnCorrectionStep` acts on
`tentativeVelocity` with $H(\vec z^{\,*}) = -\nabla p^{t+1} + \vec g$. -/
theorem spinnCorrectionStep_tentativeVelocity_eq_splitCorrectionStep
    {ν dt : ℝ} {H : (E → E) → (E → E)} {z F g : E → E} {pNext : E → ℝ}
    (hH : H (tentativeVelocity ν dt z F) = fun x ↦ -∇ pNext x + g x) (x : E) :
    spinnCorrectionStep dt H (tentativeVelocity ν dt z F) x =
      z x + dt • (ν • Δ z x - TauCeti.PDE.directionalConvection z z x + F x - ∇ pNext x + g x) := by
  rw [spinnCorrectionStep_eq_splitCorrectionStep hH, splitCorrectionStep_tentativeVelocity_apply]

/-- Pointwise one-step error bound between `spinnCorrectionStep` and `splitCorrectionStep` when
$\|H(\vec z^{\,*})(x) - (-\nabla p^{t+1}(x) + \vec f(x))\| \le \varepsilon_H$ and
$\delta t \ge 0$. -/
theorem norm_spinnCorrectionStep_sub_splitCorrectionStep_le
    {dt εH : ℝ} {H : (E → E) → (E → E)} {zStar f : E → E} {pNext : E → ℝ} {x : E}
    (hdt : 0 ≤ dt) (hH : ‖H zStar x - (-∇ pNext x + f x)‖ ≤ εH) :
    ‖spinnCorrectionStep dt H zStar x - splitCorrectionStep dt zStar pNext f x‖ ≤ dt * εH := by
  have hsub : spinnCorrectionStep dt H zStar x - splitCorrectionStep dt zStar pNext f x =
      dt • (H zStar x - (-∇ pNext x + f x)) := by
    rw [spinnCorrectionStep_apply, splitCorrectionStep_apply]; module
  rw [hsub, norm_smul, Real.norm_of_nonneg hdt]
  exact mul_le_mul_of_nonneg_left hH hdt

/-- Squared $L^2(\Omega, \mu)$ one-step error bound $(\delta t \, \varepsilon_H)^2 \mu(\Omega)$
between `spinnCorrectionStep` and `splitCorrectionStep` on a finite-measure measurable domain
$\Omega$ under uniform pointwise approximation error $\varepsilon_H$. -/
theorem setIntegral_norm_spinnCorrectionStep_sub_splitCorrectionStep_sq_le
    [MeasurableSpace E] {μ : Measure E} {Ω : Set E} {dt εH : ℝ}
    {H : (E → E) → (E → E)} {zStar f : E → E} {pNext : E → ℝ}
    (hΩ : MeasurableSet Ω) (hμ : μ Ω ≠ ⊤) (hdt : 0 ≤ dt)
    (hH_lp : MemLp (H zStar) 2 (μ.restrict Ω))
    (hp_lp : MemLp (∇ pNext) 2 (μ.restrict Ω))
    (hf_lp : MemLp f 2 (μ.restrict Ω))
    (hbd : ∀ x ∈ Ω, ‖H zStar x - (-∇ pNext x + f x)‖ ≤ εH) :
    ∫ x in Ω, ‖spinnCorrectionStep dt H zStar x - splitCorrectionStep dt zStar pNext f x‖ ^ 2 ∂μ ≤
      (dt * εH) ^ 2 * μ.real Ω := by
  have herr_lp : MemLp (fun x ↦ dt • (H zStar x - (-∇ pNext x + f x))) 2 (μ.restrict Ω) :=
    (hH_lp.sub (hp_lp.neg.add hf_lp)).const_smul dt
  have hint : IntegrableOn
      (fun x ↦ ‖spinnCorrectionStep dt H zStar x - splitCorrectionStep dt zStar pNext f x‖ ^ 2)
      Ω μ := by
    have heq : (fun x ↦ ‖spinnCorrectionStep dt H zStar x -
          splitCorrectionStep dt zStar pNext f x‖ ^ 2) =
        fun x ↦ ‖dt • (H zStar x - (-∇ pNext x + f x))‖ ^ 2 := by
      ext x; congr 2; rw [spinnCorrectionStep_apply, splitCorrectionStep_apply]; module
    rw [heq]; exact herr_lp.integrable_norm_pow (by norm_num)
  calc ∫ x in Ω, ‖spinnCorrectionStep dt H zStar x - splitCorrectionStep dt zStar pNext f x‖ ^ 2 ∂μ
      ≤ ∫ _x in Ω, (dt * εH) ^ 2 ∂μ := by
        refine setIntegral_mono_on hint (integrableOn_const (hs := hμ)) hΩ fun x hx ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_spinnCorrectionStep_sub_splitCorrectionStep_le hdt (hbd x hx)) 2
    _ = (dt * εH) ^ 2 * μ.real Ω := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end ChorinComparison

/-! ### 2. Discrete Rollout, $\gamma = 0$ Blindness, Contraction, and Euler Instability -/

section DiscreteSpinn2D

/-- Pointwise 2D vector spatial-average observation $(\vec z, b_j)_\Omega \in \mathbb{R}^2$. -/
def vecDomainCellAvg (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (z : Vec2 → Vec2) (j : Fin N) : Vec2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ domainInner Ω (fun y ↦ z y i) (normalizedCellIndicator (cells j))
theorem vecDomainCellAvg_def (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (z : Vec2 → Vec2) (j : Fin N) :
    vecDomainCellAvg Ω cells z j = WithLp.toLp 2 fun i : Fin 2 ↦
      domainInner Ω (fun y ↦ z y i) (normalizedCellIndicator (cells j)) := rfl
@[simp, grind =] theorem vecDomainCellAvg_apply (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (z : Vec2 → Vec2) (j : Fin N) (i : Fin 2) :
    vecDomainCellAvg Ω cells z j i =
      domainInner Ω (fun y ↦ z y i) (normalizedCellIndicator (cells j)) := rfl

/-- Zero preservation of `vecDomainCellAvg`. -/
@[simp] theorem vecDomainCellAvg_zero (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (j : Fin N) : vecDomainCellAvg Ω cells 0 j = 0 := by ext i; simp [vecDomainCellAvg_apply]

/-- 2D vector Luenberger cell-average innovation field. -/
def vecCellInnovation (γ : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (Y : Fin N → Vec2) (z : Vec2 → Vec2) (x : Vec2) : Vec2 := WithLp.toLp 2 fun i : Fin 2 ↦
  γ * ∑ j : Fin N, (Y j i - vecDomainCellAvg Ω cells z j i) * normalizedCellIndicator (cells j) x
theorem vecCellInnovation_def (γ : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (Y : Fin N → Vec2) (z : Vec2 → Vec2) :
    vecCellInnovation γ Ω cells Y z = fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      γ * ∑ j : Fin N,
        (Y j i - vecDomainCellAvg Ω cells z j i) * normalizedCellIndicator (cells j) x := rfl
@[simp, grind =] theorem vecCellInnovation_apply (γ : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (Y : Fin N → Vec2) (z : Vec2 → Vec2) (x : Vec2) (i : Fin 2) :
    vecCellInnovation γ Ω cells Y z x i = γ * ∑ j : Fin N,
      (Y j i - vecDomainCellAvg Ω cells z j i) * normalizedCellIndicator (cells j) x := rfl

/-- At zero observer gain $\gamma = 0$, `vecCellInnovation` vanishes identically. -/
@[simp] theorem vecCellInnovation_zero_gain (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (Y : Fin N → Vec2) (z : Vec2 → Vec2) : vecCellInnovation 0 Ω cells Y z = 0 := by
  ext x i; simp [vecCellInnovation_apply]

/-- When observations match the predicted cell averages, `vecCellInnovation` vanishes. -/
@[simp] theorem vecCellInnovation_self (γ : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (z : Vec2 → Vec2) : vecCellInnovation γ Ω cells (vecDomainCellAvg Ω cells z) z = 0 := by
  ext x i; simp [vecCellInnovation_apply]

/-- For any component $z_i \in L^2(\Omega)$ and finite-measure measurable cells, the $L^2(\Omega)$
bounded observation operator `spatialAvgObsCLM` agrees with `vecDomainCellAvg`. -/
theorem spatialAvgObsCLM_toLp_eq_vecDomainCellAvg {Ω : Set Vec2} {N : ℕ} {cells : Fin N → Set Vec2}
    (hmeas : ∀ j, MeasurableSet (cells j)) (hfin : ∀ j, volume (cells j) ≠ ⊤)
    {z : Vec2 → Vec2} {i : Fin 2} (hz : MemLp (fun y ↦ z y i) 2 (volume.restrict Ω)) (j : Fin N) :
    spatialAvgObsCLM (fun k ↦ normalizedCellIndicatorL2 Ω (cells k) (hmeas k) (hfin k))
      (hz.toLp (fun y ↦ z y i)) j = vecDomainCellAvg Ω cells z j i := by
  rw [spatialAvgObsCLM_apply_coord, inner_lp_eq_domainInner, domainInner_apply,
    vecDomainCellAvg_apply, domainInner_apply]; refine integral_congr_ae ?_
  filter_upwards [hz.coeFn_toLp,
    coeFn_normalizedCellIndicatorL2 Ω (cells j) (hmeas j) (hfin j)] with x hzx hbx
  rw [hzx, hbx]

private lemma coeFn_finset_sum_lp {Ω : Set Vec2} {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict Ω)) :
    ⇑(∑ j ∈ s, f j) =ᵐ[volume.restrict Ω] fun x ↦ ∑ j ∈ s, (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx; simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s, f j), ih] with x hx hxs
    rw [hx, Pi.add_apply, hxs, Finset.sum_insert ha]

/-- Almost-everywhere agreement on $\Omega$ between the Hilbert-space adjoint innovation
`luenbergerInnovation` for `spatialAvgObsCLM` and the pointwise 2D vector field
`vecCellInnovation`. -/
theorem coeFn_luenbergerInnovation_spatialAvgObsCLM_ae_eq_vecCellInnovation
    {Ω : Set Vec2} {N : ℕ} {cells : Fin N → Set Vec2} (γ : ℝ)
    (hmeas : ∀ j, MeasurableSet (cells j)) (hfin : ∀ j, volume (cells j) ≠ ⊤)
    (Y : Fin N → Vec2) {z : Vec2 → Vec2} {i : Fin 2}
    (hz : MemLp (fun y ↦ z y i) 2 (volume.restrict Ω)) :
    let b := fun j ↦ normalizedCellIndicatorL2 Ω (cells j) (hmeas j) (hfin j)
    let Yi : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ Y j i)
    ⇑(luenbergerInnovation γ (spatialAvgObsCLM b) Yi
      (hz.toLp (fun y ↦ z y i))) =ᵐ[volume.restrict Ω]
      fun x ↦ vecCellInnovation γ Ω cells Y z x i := by
  intro b Yi; rw [luenbergerInnovation_spatialAvgObsCLM_eq]
  have hsum_ae : ⇑(∑ j : Fin N, (Yi j - ⟪hz.toLp (fun y ↦ z y i), b j⟫_ℝ) • b j)
      =ᵐ[volume.restrict Ω] fun x ↦ ∑ j : Fin N,
        (Y j i - vecDomainCellAvg Ω cells z j i) * normalizedCellIndicator (cells j) x := by
    have hfn_sum := coeFn_finset_sum_lp (Finset.univ : Finset (Fin N))
      (fun j ↦ (Yi j - ⟪hz.toLp (fun y ↦ z y i), b j⟫_ℝ) • b j)
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin N,
        ((Yi j - ⟪hz.toLp (fun y ↦ z y i), b j⟫_ℝ) • b j) x =
          (Y j i - vecDomainCellAvg Ω cells z j i) * normalizedCellIndicator (cells j) x := by
      rw [ae_all_iff]; intro j
      have hcoord : ⟪hz.toLp (fun y ↦ z y i), b j⟫_ℝ = vecDomainCellAvg Ω cells z j i := by
        simpa [b] using spatialAvgObsCLM_toLp_eq_vecDomainCellAvg hmeas hfin hz j
      filter_upwards [Lp.coeFn_smul (Yi j - ⟪hz.toLp (fun y ↦ z y i), b j⟫_ℝ) (b j),
        coeFn_normalizedCellIndicatorL2 Ω (cells j) (hmeas j) (hfin j)] with x hsm hbj
      rw [hsm, Pi.smul_apply, smul_eq_mul, hbj, hcoord]
    filter_upwards [hfn_sum, hall] with x hxs hxj
    exact hxs.trans (Finset.sum_congr rfl fun j _ ↦ hxj j)
  filter_upwards [Lp.coeFn_smul γ (∑ j : Fin N, (Yi j - ⟪hz.toLp (fun y ↦ z y i), b j⟫_ℝ) • b j),
    hsum_ae] with x hsm hx
  rw [hsm, Pi.smul_apply, smul_eq_mul, hx, vecCellInnovation_apply]

/-- Single-step discrete SPINN update combining `discreteTentativeVelocity` and
`spinnCorrectionStep`. -/
def discreteSpinnStep (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y_t : Fin N → Vec2) (z : Vec2 → Vec2) : Vec2 → Vec2 :=
  spinnCorrectionStep dt H (discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y_t z))
theorem discreteSpinnStep_def (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y_t : Fin N → Vec2) (z : Vec2 → Vec2) :
    discreteSpinnStep γ ν dx dt Ω cells H Y_t z = spinnCorrectionStep dt H
      (discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y_t z)) := rfl
@[simp, grind =] theorem discreteSpinnStep_apply (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y_t : Fin N → Vec2)
    (z : Vec2 → Vec2) (x : Vec2) : discreteSpinnStep γ ν dx dt Ω cells H Y_t z x =
      spinnCorrectionStep dt H
        (discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y_t z)) x := rfl

/-- At zero time step $\delta t = 0$, `discreteSpinnStep` acts as the identity on `z`. -/
@[simp] theorem discreteSpinnStep_zero_dt (γ ν dx : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y_t : Fin N → Vec2)
    (z : Vec2 → Vec2) : discreteSpinnStep γ ν dx 0 Ω cells H Y_t z = z := by
  ext x; simp [discreteSpinnStep_apply]

/-- Multi-step discrete SPINN rollout iterating `discreteSpinnStep` over observation stream `Y`. -/
def discreteSpinnRollout (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y : ℕ → Fin N → Vec2) (z₀ : Vec2 → Vec2) :
    ℕ → Vec2 → Vec2
  | 0 => z₀
  | t + 1 => discreteSpinnStep γ ν dx dt Ω cells H (Y t)
      (discreteSpinnRollout γ ν dx dt Ω cells H Y z₀ t)
@[simp, grind =] theorem discreteSpinnRollout_zero (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y : ℕ → Fin N → Vec2)
    (z₀ : Vec2 → Vec2) : discreteSpinnRollout γ ν dx dt Ω cells H Y z₀ 0 = z₀ := rfl
@[simp, grind =] theorem discreteSpinnRollout_succ (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y : ℕ → Fin N → Vec2)
    (z₀ : Vec2 → Vec2) (t : ℕ) :
    discreteSpinnRollout γ ν dx dt Ω cells H Y z₀ (t + 1) =
      discreteSpinnStep γ ν dx dt Ω cells H (Y t)
        (discreteSpinnRollout γ ν dx dt Ω cells H Y z₀ t) := rfl

/-- Horizon-splitting semigroup law for `discreteSpinnRollout` at step `N_train + k`. -/
theorem discreteSpinnRollout_add (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ} (cells : Fin N → Set Vec2)
    (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y : ℕ → Fin N → Vec2) (z₀ : Vec2 → Vec2) (N_train k : ℕ) :
    discreteSpinnRollout γ ν dx dt Ω cells H Y z₀ (N_train + k) =
      discreteSpinnRollout γ ν dx dt Ω cells H (fun s ↦ Y (N_train + s))
        (discreteSpinnRollout γ ν dx dt Ω cells H Y z₀ N_train) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, discreteSpinnRollout_succ, discreteSpinnRollout_succ, ih]

/-- Temporal causality: `discreteSpinnRollout` at time step `t` depends only on observations
`Y s` for `s < t`. -/
theorem discreteSpinnRollout_congr_of_lt (γ ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) {Y₁ Y₂ : ℕ → Fin N → Vec2}
    (z₀ : Vec2 → Vec2) {t : ℕ} (hY : ∀ s < t, Y₁ s = Y₂ s) :
    discreteSpinnRollout γ ν dx dt Ω cells H Y₁ z₀ t =
      discreteSpinnRollout γ ν dx dt Ω cells H Y₂ z₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [discreteSpinnRollout_succ, discreteSpinnRollout_succ,
      ih fun s hs ↦ hY s (Nat.lt_succ_of_lt hs), hY t (Nat.lt_succ_self t)]

/-- At zero observer gain $\gamma = 0$, a single `discreteSpinnStep` is completely independent of
the incoming coarse observation `Y_t`. -/
theorem discreteSpinnStep_zero_gain_eq (ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y₁ Y₂ : Fin N → Vec2)
    (z : Vec2 → Vec2) :
    discreteSpinnStep 0 ν dx dt Ω cells H Y₁ z = discreteSpinnStep 0 ν dx dt Ω cells H Y₂ z := by
  simp [discreteSpinnStep_def]

/-- At zero observer gain $\gamma = 0$, the multi-step rollout `discreteSpinnRollout` is completely
independent of the entire observation stream `Y`. -/
theorem discreteSpinnRollout_zero_gain_eq (ν dx dt : ℝ) (Ω : Set Vec2) {N : ℕ}
    (cells : Fin N → Set Vec2) (H : (Vec2 → Vec2) → (Vec2 → Vec2)) (Y₁ Y₂ : ℕ → Fin N → Vec2)
    (z₀ : Vec2 → Vec2) (t : ℕ) :
    discreteSpinnRollout 0 ν dx dt Ω cells H Y₁ z₀ t =
      discreteSpinnRollout 0 ν dx dt Ω cells H Y₂ z₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [discreteSpinnRollout_succ, discreteSpinnRollout_succ, ih, discreteSpinnStep_zero_gain_eq]

/-- On pairwise disjoint cells with positive cell area $|S_{j_0}| > 0$, any nonzero gain
$\gamma \ne 0$ distinguishes distinct observations $Y_1(j_0) \ne Y_2(j_0)$ at every
$x \in S_{j_0}$. -/
theorem vecCellInnovation_ne_of_obs_ne {γ : ℝ} {Ω : Set Vec2} {N : ℕ} {cells : Fin N → Set Vec2}
    (hdisj : Pairwise (Disjoint on cells)) {j₀ : Fin N} {x : Vec2} (hx : x ∈ cells j₀)
    (hvol : 0 < volume.real (cells j₀)) (hγ : γ ≠ 0) {Y₁ Y₂ : Fin N → Vec2} (z : Vec2 → Vec2)
    (hY : Y₁ j₀ ≠ Y₂ j₀) :
    vecCellInnovation γ Ω cells Y₁ z x ≠ vecCellInnovation γ Ω cells Y₂ z x := by
  have eval_cell : ∀ Y : Fin N → Vec2, ∀ i : Fin 2, vecCellInnovation γ Ω cells Y z x i =
      γ * ((Y j₀ i - vecDomainCellAvg Ω cells z j₀ i) * (volume.real (cells j₀))⁻¹) := by
    intro Y i; rw [vecCellInnovation_apply, Finset.sum_eq_single j₀]
    · rw [normalizedCellIndicator_of_mem hx]
    · intro j _ hj
      rw [normalizedCellIndicator_of_notMem ((hdisj hj.symm).notMem_of_mem_left hx), mul_zero]
    · intro habs; exact False.elim (habs (Finset.mem_univ j₀))
  intro heq; apply hY; ext i; have hi := congrArg (fun w : Vec2 ↦ w i) heq
  rw [eval_cell Y₁ i, eval_cell Y₂ i] at hi
  linarith [mul_right_cancel₀ (inv_ne_zero hvol.ne') (mul_left_cancel₀ hγ hi)]

/-- For nonzero gain $\gamma \ne 0$ and nonzero time step $\delta t \ne 0$ on pairwise disjoint
cells of positive measure, distinct observations in cell $j_0$ produce distinct tentative and
constant-correction SPINN updates on $S_{j_0}$. -/
theorem discreteSpinnStep_const_net_ne_of_obs_ne {γ ν dx dt : ℝ} {Ω : Set Vec2} {N : ℕ}
    {cells : Fin N → Set Vec2} (hdisj : Pairwise (Disjoint on cells)) {j₀ : Fin N} {x : Vec2}
    (hx : x ∈ cells j₀) (hvol : 0 < volume.real (cells j₀)) (hγ : γ ≠ 0) (hdt : dt ≠ 0)
    {Y₁ Y₂ : Fin N → Vec2} (z g : Vec2 → Vec2) (hY : Y₁ j₀ ≠ Y₂ j₀) :
    discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y₁ z) x ≠
        discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y₂ z) x ∧
      discreteSpinnStep γ ν dx dt Ω cells (fun _ ↦ g) Y₁ z x ≠
        discreteSpinnStep γ ν dx dt Ω cells (fun _ ↦ g) Y₂ z x := by
  have hF := vecCellInnovation_ne_of_obs_ne (Ω := Ω) hdisj hx hvol hγ z hY
  have htent : discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y₁ z) x ≠
      discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y₂ z) x := by
    intro heq; apply hF
    have hsub : dt • (vecCellInnovation γ Ω cells Y₁ z x - vecCellInnovation γ Ω cells Y₂ z x) =
        discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y₁ z) x -
          discreteTentativeVelocity ν dx dt z (vecCellInnovation γ Ω cells Y₂ z) x := by
      simp only [discreteTentativeVelocity_apply]; module
    rw [heq, sub_self, smul_eq_zero] at hsub
    exact sub_eq_zero.mp (hsub.resolve_left hdt)
  refine ⟨htent, fun hstep ↦ htent ?_⟩
  simp only [discreteSpinnStep_apply, spinnCorrectionStep_apply] at hstep
  exact add_right_cancel hstep

end DiscreteSpinn2D

section HilbertSpinnContraction

variable {H_state Y_obs : Type*}
  [NormedAddCommGroup H_state] [InnerProductSpace ℝ H_state] [CompleteSpace H_state]
  [NormedAddCommGroup Y_obs] [InnerProductSpace ℝ Y_obs] [CompleteSpace Y_obs]

/-- Single-step discrete-time Hilbert-space SPINN observer update. -/
def luenbergerSpinnStep (γ dt : ℝ) (Φ H_net : H_state → H_state) (C : H_state →L[ℝ] Y_obs)
    (y : Y_obs) (z : H_state) : H_state := z + dt • (Φ z + luenbergerInnovation γ C y z + H_net z)
theorem luenbergerSpinnStep_def (γ dt : ℝ) (Φ H_net : H_state → H_state) (C : H_state →L[ℝ] Y_obs)
    (y : Y_obs) : luenbergerSpinnStep γ dt Φ H_net C y =
      fun z ↦ z + dt • (Φ z + luenbergerInnovation γ C y z + H_net z) := rfl
@[simp, grind =] theorem luenbergerSpinnStep_apply (γ dt : ℝ) (Φ H_net : H_state → H_state)
    (C : H_state →L[ℝ] Y_obs) (y : Y_obs) (z : H_state) :
    luenbergerSpinnStep γ dt Φ H_net C y z =
      z + dt • (Φ z + luenbergerInnovation γ C y z + H_net z) := rfl

/-- Applying `spinnOperatorStep dt H` to the tentative observer state
$z^*(w) = w + \delta t(\Phi(w) + \gamma C^*(y - C w))$ equals `luenbergerSpinnStep` with composed
network $H \circ z^*$. -/
theorem spinnOperatorStep_tentative_eq_luenbergerSpinnStep (γ dt : ℝ) (Φ H : H_state → H_state)
    (C : H_state →L[ℝ] Y_obs) (y : Y_obs) (z : H_state) :
    let zStar : H_state → H_state := fun w ↦ w + dt • (Φ w + luenbergerInnovation γ C y w)
    spinnOperatorStep dt H (zStar z) = luenbergerSpinnStep γ dt Φ (H ∘ zStar) C y z := by
  intro zStar; simp only [spinnOperatorStep_apply, luenbergerSpinnStep_apply, zStar, comp_apply]
  module

/-- Multi-step discrete-time Hilbert-space SPINN rollout over observation stream `y : ℕ → Y_obs`. -/
def luenbergerSpinnRollout (γ dt : ℝ) (Φ H_net : H_state → H_state) (C : H_state →L[ℝ] Y_obs)
    (y : ℕ → Y_obs) (z₀ : H_state) : ℕ → H_state
  | 0 => z₀
  | t + 1 => luenbergerSpinnStep γ dt Φ H_net C (y t)
      (luenbergerSpinnRollout γ dt Φ H_net C y z₀ t)
@[simp, grind =] theorem luenbergerSpinnRollout_zero (γ dt : ℝ) (Φ H_net : H_state → H_state)
    (C : H_state →L[ℝ] Y_obs) (y : ℕ → Y_obs) (z₀ : H_state) :
    luenbergerSpinnRollout γ dt Φ H_net C y z₀ 0 = z₀ := rfl
@[simp, grind =] theorem luenbergerSpinnRollout_succ (γ dt : ℝ) (Φ H_net : H_state → H_state)
    (C : H_state →L[ℝ] Y_obs) (y : ℕ → Y_obs) (z₀ : H_state) (t : ℕ) :
    luenbergerSpinnRollout γ dt Φ H_net C y z₀ (t + 1) =
      luenbergerSpinnStep γ dt Φ H_net C (y t) (luenbergerSpinnRollout γ dt Φ H_net C y z₀ t) := rfl

/-- Explicit Hilbert-space forward-Euler contraction factor
$q = \sqrt{1 - 2 \mu \delta t + L^2 (\delta t)^2}$. -/
def spinnContractionFactor (μ L dt : ℝ) : ℝ := Real.sqrt (1 - 2 * μ * dt + L ^ 2 * dt ^ 2)
theorem spinnContractionFactor_def (μ L dt : ℝ) :
    spinnContractionFactor μ L dt = Real.sqrt (1 - 2 * μ * dt + L ^ 2 * dt ^ 2) := rfl

private lemma discrete_affine_contraction_le {q r : ℝ} (a : ℕ → ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hr : 0 ≤ r) (hstep : ∀ s, a (s + 1) ≤ q * a s + r) (t : ℕ) :
    a t ≤ q ^ t * a 0 + (1 - q)⁻¹ * r := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hr_id : r = (1 - q)⁻¹ * r * (1 - q) := by field_simp [h1q.ne']
  suffices hexact : ∀ n, a n ≤ q ^ n * a 0 + (1 - q)⁻¹ * r * (1 - q ^ n) by
    linarith [hexact t, mul_nonneg (mul_nonneg (inv_nonneg.mpr h1q.le) hr) (pow_nonneg hq0 t)]
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    calc a (n + 1) ≤ q * a n + r := hstep n
      _ ≤ q * (q ^ n * a 0 + (1 - q)⁻¹ * r * (1 - q ^ n)) + r := by gcongr
      _ = q ^ (n + 1) * a 0 + (1 - q)⁻¹ * r * (q * (1 - q ^ n)) + (1 - q)⁻¹ * r * (1 - q) := by
          nth_rw 2 [hr_id]; ring
      _ = q ^ (n + 1) * a 0 + (1 - q)⁻¹ * r * (1 - q ^ (n + 1)) := by ring

/-- Discrete-time Hilbert-space SPINN contraction bound: under Lipschitz drift $\Phi$, damped
coercivity $\langle \Phi(v)-\Phi(w), v-w\rangle - \gamma\|C(v-w)\|^2 \le -\mu\|v-w\|^2$, and
admissible time step $\delta t \, L_{\mathrm{tot}}^2 < 2\mu$, the rollout error contracts at
geometric rate $q \in [0, 1)$ up to an observation-noise and network-approximation floor. -/
theorem norm_luenbergerSpinnRollout_error_le [Nontrivial H_state]
    {γ dt μ L_Φ ε_noise ε_H : ℝ} {Φ H_net : H_state → H_state} {C : H_state →L[ℝ] Y_obs}
    {u G_true : ℕ → H_state} {η : ℕ → Y_obs} {z₀ : H_state}
    (hμ : 0 < μ) (hdt : 0 < dt)
    (hdt_lt : dt * (L_Φ + |γ| * ‖C.adjoint‖ * ‖C‖) ^ 2 < 2 * μ)
    (hΦ_lip : ∀ v w : H_state, ‖Φ v - Φ w‖ ≤ L_Φ * ‖v - w‖)
    (hcoerc : ∀ v w : H_state, ⟪Φ v - Φ w, v - w⟫_ℝ - γ * ‖C (v - w)‖ ^ 2 ≤ -μ * ‖v - w‖ ^ 2)
    (hu : ∀ s, u (s + 1) = u s + dt • (Φ (u s) + G_true s)) (hη : ∀ s, ‖η s‖ ≤ ε_noise)
    (hH : ∀ s, ‖G_true s - H_net (luenbergerSpinnRollout γ dt Φ H_net C
      (fun k ↦ linearObservation C (u k) (η k)) z₀ s)‖ ≤ ε_H) :
    let L_tot := L_Φ + |γ| * ‖C.adjoint‖ * ‖C‖
    let q := spinnContractionFactor μ L_tot dt
    let z := luenbergerSpinnRollout γ dt Φ H_net C (fun k ↦ linearObservation C (u k) (η k)) z₀
    0 ≤ 1 - 2 * μ * dt + L_tot ^ 2 * dt ^ 2 ∧ 0 ≤ q ∧ q < 1 ∧ ∀ t : ℕ,
      ‖u t - z t‖ ≤ q ^ t * ‖u 0 - z₀‖ + (1 - q)⁻¹ * dt * (|γ| * ‖C.adjoint‖ * ε_noise + ε_H) := by
  intro L_tot q z
  let driftDiff : H_state → H_state → H_state := fun v w ↦ (Φ v - Φ w) - γ • C.adjoint (C (v - w))
  have hD_norm : ∀ v w, ‖driftDiff v w‖ ≤ L_tot * ‖v - w‖ := fun v w ↦ by
    calc ‖(Φ v - Φ w) - γ • C.adjoint (C (v - w))‖
        ≤ ‖Φ v - Φ w‖ + ‖γ • C.adjoint (C (v - w))‖ := norm_sub_le _ _
      _ ≤ L_Φ * ‖v - w‖ + |γ| * (‖C.adjoint‖ * (‖C‖ * ‖v - w‖)) := by
          refine add_le_add (hΦ_lip v w) ?_; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((C.adjoint.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _))) (abs_nonneg γ)
      _ = L_tot * ‖v - w‖ := by dsimp [L_tot]; ring
  have hD_inner : ∀ v w, ⟪v - w, driftDiff v w⟫_ℝ ≤ -μ * ‖v - w‖ ^ 2 := fun v w ↦ by
    rw [real_inner_comm]; dsimp only [driftDiff]
    rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]; exact hcoerc v w
  have hμ_le_L : μ ≤ L_tot := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H_state)
    have hpos : 0 < ‖v - 0‖ := by simpa using norm_pos_iff.mpr hv
    have h1 : μ * ‖v - 0‖ ^ 2 ≤ -⟪v - 0, driftDiff v 0⟫_ℝ := by linarith [hD_inner v 0]
    have h2 : -⟪v - 0, driftDiff v 0⟫_ℝ ≤ L_tot * ‖v - 0‖ ^ 2 := by
      calc -⟪v - 0, driftDiff v 0⟫_ℝ ≤ ‖v - 0‖ * ‖driftDiff v 0‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm (v - 0) (driftDiff v 0))
        _ ≤ ‖v - 0‖ * (L_tot * ‖v - 0‖) := mul_le_mul_of_nonneg_left (hD_norm v 0) hpos.le
        _ = L_tot * ‖v - 0‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right (h1.trans h2) (sq_pos_of_pos hpos)
  have hrad_nonneg : 0 ≤ 1 - 2 * μ * dt + L_tot ^ 2 * dt ^ 2 := by
    rw [show 1 - 2 * μ * dt + L_tot ^ 2 * dt ^ 2 =
      (1 - μ * dt) ^ 2 + (L_tot - μ) * (L_tot + μ) * dt ^ 2 by ring]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ_le_L) (by linarith)) (sq_nonneg dt))
  have hrad_lt_one : 1 - 2 * μ * dt + L_tot ^ 2 * dt ^ 2 < 1 := by
    nlinarith [mul_lt_mul_of_pos_left hdt_lt hdt]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    dsimp [q]; rw [spinnContractionFactor_def]
    exact (Real.sqrt_lt_sqrt hrad_nonneg hrad_lt_one).trans_eq Real.sqrt_one
  have hq_sq : q ^ 2 = 1 - 2 * μ * dt + L_tot ^ 2 * dt ^ 2 := by
    dsimp [q]; rw [spinnContractionFactor_def]; exact Real.sq_sqrt hrad_nonneg
  have hhom : ∀ v w, ‖(v - w) + dt • driftDiff v w‖ ≤ q * ‖v - w‖ := fun v w ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg hq0 (norm_nonneg _))
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hdt.le,
      mul_pow, mul_pow, hq_sq]
    have hnm : ‖driftDiff v w‖ ^ 2 ≤ L_tot ^ 2 * ‖v - w‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hD_norm v w) 2
    nlinarith [hD_inner v w]
  have hεn : 0 ≤ ε_noise := (norm_nonneg (η 0)).trans (hη 0)
  have hεH : 0 ≤ ε_H := (norm_nonneg _).trans (hH 0)
  let r := dt * (|γ| * ‖C.adjoint‖ * ε_noise + ε_H)
  have hr_nonneg : 0 ≤ r := mul_nonneg hdt.le
    (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg γ) (norm_nonneg _)) hεn) hεH)
  have hstep : ∀ s, ‖u (s + 1) - z (s + 1)‖ ≤ q * ‖u s - z s‖ + r := fun s ↦ by
    have hdecomp : u (s + 1) - z (s + 1) = ((u s - z s) + dt • driftDiff (u s) (z s)) +
        dt • ((G_true s - H_net (z s)) - γ • C.adjoint (η s)) := by
      dsimp only [z]; rw [hu s, luenbergerSpinnRollout_succ, luenbergerSpinnStep_apply,
        luenbergerInnovation_linearObservation, map_add, smul_add]; dsimp only [driftDiff]; module
    rw [hdecomp]; refine (norm_add_le _ _).trans (add_le_add (hhom (u s) (z s)) ?_)
    rw [norm_smul, Real.norm_of_nonneg hdt.le]; refine mul_le_mul_of_nonneg_left ?_ hdt.le
    calc ‖(G_true s - H_net (z s)) - γ • C.adjoint (η s)‖
        ≤ ‖G_true s - H_net (z s)‖ + ‖γ • C.adjoint (η s)‖ := norm_sub_le _ _
      _ ≤ ε_H + |γ| * (‖C.adjoint‖ * ε_noise) := by
          refine add_le_add (hH s) ?_; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((C.adjoint.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hη s) (norm_nonneg _))) (abs_nonneg γ)
      _ = |γ| * ‖C.adjoint‖ * ε_noise + ε_H := by ring
  refine ⟨hrad_nonneg, hq0, hq1, fun t ↦ ?_⟩
  simpa only [z, luenbergerSpinnRollout_zero, r, mul_assoc] using
    discrete_affine_contraction_le (fun s ↦ ‖u s - z s‖) hq0 hq1 hr_nonneg hstep t

/-- Under noiseless observations $y_k = C u_k$ and exact learned correction along the trajectory,
`luenbergerSpinnRollout` converges strongly to `u` as $t \to \infty$ from any initial state
$z_0$. -/
theorem tendsto_zero_luenbergerSpinnRollout_of_exact [Nontrivial H_state]
    {γ dt μ L_Φ : ℝ} {Φ H_net : H_state → H_state} {C : H_state →L[ℝ] Y_obs}
    {u G_true : ℕ → H_state} {z₀ : H_state} (hμ : 0 < μ) (hdt : 0 < dt)
    (hdt_lt : dt * (L_Φ + |γ| * ‖C.adjoint‖ * ‖C‖) ^ 2 < 2 * μ)
    (hΦ_lip : ∀ v w : H_state, ‖Φ v - Φ w‖ ≤ L_Φ * ‖v - w‖)
    (hcoerc : ∀ v w : H_state, ⟪Φ v - Φ w, v - w⟫_ℝ - γ * ‖C (v - w)‖ ^ 2 ≤ -μ * ‖v - w‖ ^ 2)
    (hu : ∀ s, u (s + 1) = u s + dt • (Φ (u s) + G_true s))
    (hH_exact : ∀ s, H_net (luenbergerSpinnRollout γ dt Φ H_net C
      (fun k ↦ C (u k)) z₀ s) = G_true s) :
    Tendsto (fun t ↦ ‖u t - luenbergerSpinnRollout γ dt Φ H_net C (fun k ↦ C (u k)) z₀ t‖)
      atTop (𝓝 0) := by
  have hy_eq : (fun k ↦ linearObservation C (u k) (0 : Y_obs)) = fun k ↦ C (u k) := by ext k; simp
  obtain ⟨_, hq0, hq1, hbd⟩ := norm_luenbergerSpinnRollout_error_le
    (H_net := H_net) (z₀ := z₀) (η := fun _ ↦ 0) (ε_noise := 0) (ε_H := 0)
    hμ hdt hdt_lt hΦ_lip hcoerc hu (fun _ ↦ by simp)
    (fun s ↦ by rw [hy_eq, hH_exact s, sub_self, norm_zero])
  let q := spinnContractionFactor μ (L_Φ + |γ| * ‖C.adjoint‖ * ‖C‖) dt
  refine squeeze_zero (g := fun t ↦ q ^ t * ‖u 0 - z₀‖) (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · simpa [hy_eq, q] using hbd t
  · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖u 0 - z₀‖

/-- Specialization of `norm_luenbergerSpinnRollout_error_le` when $\Phi$ has one-sided growth bound
$\beta$, $C$ satisfies observability $c_{\mathrm{obs}}\|v\| \le \|C v\|$, and
$\gamma c_{\mathrm{obs}}^2 > \beta$. -/
theorem norm_luenbergerSpinnRollout_error_le_of_observability [Nontrivial H_state]
    {γ dt β c_obs L_Φ ε_noise ε_H : ℝ} {Φ H_net : H_state → H_state} {C : H_state →L[ℝ] Y_obs}
    {u G_true : ℕ → H_state} {η : ℕ → Y_obs} {z₀ : H_state}
    (hγ : 0 ≤ γ) (hc_obs : 0 ≤ c_obs) (hβγ : β < γ * c_obs ^ 2) (hdt : 0 < dt)
    (hdt_lt : dt * (L_Φ + |γ| * ‖C.adjoint‖ * ‖C‖) ^ 2 < 2 * (γ * c_obs ^ 2 - β))
    (hΦ_lip : ∀ v w : H_state, ‖Φ v - Φ w‖ ≤ L_Φ * ‖v - w‖)
    (hΦ_oneSided : ∀ v w : H_state, ⟪Φ v - Φ w, v - w⟫_ℝ ≤ β * ‖v - w‖ ^ 2)
    (hC_obs : ∀ v : H_state, c_obs * ‖v‖ ≤ ‖C v‖)
    (hu : ∀ s, u (s + 1) = u s + dt • (Φ (u s) + G_true s)) (hη : ∀ s, ‖η s‖ ≤ ε_noise)
    (hH : ∀ s, ‖G_true s - H_net (luenbergerSpinnRollout γ dt Φ H_net C
      (fun k ↦ linearObservation C (u k) (η k)) z₀ s)‖ ≤ ε_H) :
    let μ := γ * c_obs ^ 2 - β
    let L_tot := L_Φ + |γ| * ‖C.adjoint‖ * ‖C‖
    let q := spinnContractionFactor μ L_tot dt
    let z := luenbergerSpinnRollout γ dt Φ H_net C (fun k ↦ linearObservation C (u k) (η k)) z₀
    0 ≤ q ∧ q < 1 ∧ ∀ t : ℕ, ‖u t - z t‖ ≤
      q ^ t * ‖u 0 - z₀‖ + (1 - q)⁻¹ * dt * (|γ| * ‖C.adjoint‖ * ε_noise + ε_H) := by
  have hcoerc : ∀ v w : H_state,
      ⟪Φ v - Φ w, v - w⟫_ℝ - γ * ‖C (v - w)‖ ^ 2 ≤ -(γ * c_obs ^ 2 - β) * ‖v - w‖ ^ 2 := by
    intro v w
    have hC_sq := pow_le_pow_left₀ (mul_nonneg hc_obs (norm_nonneg _)) (hC_obs (v - w)) 2
    have hγC : γ * (c_obs ^ 2 * ‖v - w‖ ^ 2) ≤ γ * ‖C (v - w)‖ ^ 2 := by
      simpa [mul_pow] using mul_le_mul_of_nonneg_left hC_sq hγ
    linarith [hΦ_oneSided v w]
  obtain ⟨_, hq0, hq1, hbd⟩ := norm_luenbergerSpinnRollout_error_le
    (sub_pos.mpr hβγ) hdt hdt_lt hΦ_lip hcoerc hu hη hH
  exact ⟨hq0, hq1, hbd⟩

end HilbertSpinnContraction

section LargeGainEulerInstability

/-- Pure forward-Euler spatial-average innovation step on $L^2(\Omega)$. -/
def eulerInnovationStep {Ω : Set Vec2} {N : ℕ} (γ dt : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z : Lp ℝ 2 (volume.restrict Ω)) :
    Lp ℝ 2 (volume.restrict Ω) :=
  z + dt • luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b u) z
theorem eulerInnovationStep_def {Ω : Set Vec2} {N : ℕ} (γ dt : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u : Lp ℝ 2 (volume.restrict Ω)) :
    eulerInnovationStep γ dt b u =
      fun z ↦ z + dt • luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b u) z := rfl
@[simp, grind =] theorem eulerInnovationStep_apply {Ω : Set Vec2} {N : ℕ} (γ dt : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z : Lp ℝ 2 (volume.restrict Ω)) :
    eulerInnovationStep γ dt b u z =
      z + dt • luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b u) z := rfl

/-- Iterated forward-Euler spatial-average innovation rollout on $L^2(\Omega)$. -/
def eulerInnovationRollout {Ω : Set Vec2} {N : ℕ} (γ dt : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z₀ : Lp ℝ 2 (volume.restrict Ω)) :
    ℕ → Lp ℝ 2 (volume.restrict Ω)
  | 0 => z₀
  | t + 1 => eulerInnovationStep γ dt b u (eulerInnovationRollout γ dt b u z₀ t)
@[simp, grind =] theorem eulerInnovationRollout_zero {Ω : Set Vec2} {N : ℕ} (γ dt : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z₀ : Lp ℝ 2 (volume.restrict Ω)) :
    eulerInnovationRollout γ dt b u z₀ 0 = z₀ := rfl
@[simp, grind =] theorem eulerInnovationRollout_succ {Ω : Set Vec2} {N : ℕ} (γ dt : ℝ)
    (b : Fin N → Lp ℝ 2 (volume.restrict Ω)) (u z₀ : Lp ℝ 2 (volume.restrict Ω)) (t : ℕ) :
    eulerInnovationRollout γ dt b u z₀ (t + 1) =
      eulerInnovationStep γ dt b u (eulerInnovationRollout γ dt b u z₀ t) := rfl

/-- Under an orthogonal cell-indicator family with Gram diagonal $c_{\mathrm{area}}^{-1}$, a single
`eulerInnovationStep` multiplies the $j$-th cell-average discrepancy by
$1 - (\gamma / c_{\mathrm{area}}) \delta t$. -/
theorem inner_sub_eulerInnovationStep_eq {Ω : Set Vec2} {N : ℕ} {c_area : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (γ dt : ℝ) (u z : Lp ℝ 2 (volume.restrict Ω)) (j : Fin N) :
    ⟪u - eulerInnovationStep γ dt b u z, b j⟫_ℝ = (1 - (γ / c_area) * dt) * ⟪u - z, b j⟫_ℝ := by
  have hdiff : u - eulerInnovationStep γ dt b u z =
      (u - z) - dt • luenbergerInnovation γ (spatialAvgObsCLM b) (spatialAvgObsCLM b u) z := by
    rw [eulerInnovationStep_apply]; abel
  rw [hdiff, inner_sub_left, real_inner_smul_left, luenbergerInnovation_spatialAvgObsCLM_eq,
    real_inner_smul_left, sum_inner]
  have hsum : (∑ k : Fin N, ⟪(spatialAvgObsCLM b u k - ⟪z, b k⟫_ℝ) • b k, b j⟫_ℝ) =
      c_area⁻¹ * ⟪u - z, b j⟫_ℝ := by
    calc (∑ k : Fin N, ⟪(spatialAvgObsCLM b u k - ⟪z, b k⟫_ℝ) • b k, b j⟫_ℝ)
        = ∑ k : Fin N, if k = j then ⟪u - z, b j⟫_ℝ * c_area⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_smul_left, spatialAvgObsCLM_apply_coord, ← inner_sub_left, hb k j]
          split_ifs with hkj <;> [subst hkj; skip] <;> ring
      _ = c_area⁻¹ * ⟪u - z, b j⟫_ℝ := by simp [mul_comm]
  rw [hsum, div_eq_mul_inv]; ring

/-- Closed-form geometric evolution $(1 - (\gamma / c_{\mathrm{area}}) \delta t)^t$ of the $j$-th
cell-average discrepancy along `eulerInnovationRollout`. -/
theorem inner_sub_eulerInnovationRollout_eq {Ω : Set Vec2} {N : ℕ} {c_area : ℝ}
    {b : Fin N → Lp ℝ 2 (volume.restrict Ω)}
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (γ dt : ℝ) (u z₀ : Lp ℝ 2 (volume.restrict Ω)) (j : Fin N) (t : ℕ) :
    ⟪u - eulerInnovationRollout γ dt b u z₀ t, b j⟫_ℝ =
      (1 - (γ / c_area) * dt) ^ t * ⟪u - z₀, b j⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eulerInnovationRollout_succ, inner_sub_eulerInnovationStep_eq hb, ih, pow_succ']; ring

/-- Large-gain forward-Euler numerical instability: whenever $c_{\mathrm{area}} > 0$ and
$(\gamma / c_{\mathrm{area}}) \delta t > 2$, the amplification factor satisfies
$1 - (\gamma / c_{\mathrm{area}}) \delta t < -1$ and any initial state with nonzero $j$-th
cell-average discrepancy blows up in $L^2(\Omega)$ norm as $t \to \infty$. -/
theorem tendsto_atTop_norm_sub_eulerInnovationRollout {Ω : Set Vec2} {N : ℕ}
    {c_area γ dt : ℝ} {b : Fin N → Lp ℝ 2 (volume.restrict Ω)} (hc : 0 < c_area)
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (hgain : 2 < (γ / c_area) * dt) {u z₀ : Lp ℝ 2 (volume.restrict Ω)} {j : Fin N}
    (hj : ⟪u - z₀, b j⟫_ℝ ≠ 0) :
    1 - (γ / c_area) * dt < -1 ∧
      Tendsto (fun t : ℕ ↦ ‖u - eulerInnovationRollout γ dt b u z₀ t‖) atTop atTop := by
  have hlt : 1 - (γ / c_area) * dt < -1 := by linarith
  have habs_gt : 1 < |1 - (γ / c_area) * dt| := by rw [abs_of_neg (by linarith)]; linarith
  have hbj_sq : ‖b j‖ ^ 2 = c_area⁻¹ := by
    rw [← real_inner_self_eq_norm_sq, hb j j, ite_eq_left rfl]
  have hbj_pos : 0 < ‖b j‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), zero_pow two_ne_zero] at hbj_sq
    exact (inv_pos.mpr hc).ne hbj_sq
  have hlower : ∀ t : ℕ, (|⟪u - z₀, b j⟫_ℝ| / ‖b j‖) * |1 - (γ / c_area) * dt| ^ t ≤
      ‖u - eulerInnovationRollout γ dt b u z₀ t‖ := fun t ↦ by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbj_pos]
    calc |⟪u - z₀, b j⟫_ℝ| * |1 - (γ / c_area) * dt| ^ t
        = |(1 - (γ / c_area) * dt) ^ t * ⟪u - z₀, b j⟫_ℝ| := by rw [abs_mul, abs_pow, mul_comm]
      _ = |⟪u - eulerInnovationRollout γ dt b u z₀ t, b j⟫_ℝ| := by
          rw [inner_sub_eulerInnovationRollout_eq hb]
      _ ≤ ‖u - eulerInnovationRollout γ dt b u z₀ t‖ * ‖b j‖ := abs_real_inner_le_norm _ _
  exact ⟨hlt, tendsto_atTop_mono hlower (Filter.Tendsto.const_mul_atTop
    (div_pos (abs_pos.mpr hj) hbj_pos) (tendsto_pow_atTop_atTop_of_one_lt habs_gt))⟩

/-- Existence of an initial $L^2(\Omega)$ state $z_0$ whose `eulerInnovationRollout` error norm
diverges to $+\infty$ whenever $N > 0$, $c_{\mathrm{area}} > 0$, and
$(\gamma / c_{\mathrm{area}}) \delta t > 2$. -/
theorem exists_init_tendsto_atTop_eulerInnovationRollout {Ω : Set Vec2} {N : ℕ}
    {c_area γ dt : ℝ} {b : Fin N → Lp ℝ 2 (volume.restrict Ω)} (hN : 0 < N) (hc : 0 < c_area)
    (hb : ∀ j k : Fin N, ⟪b j, b k⟫_ℝ = if j = k then c_area⁻¹ else 0)
    (hgain : 2 < (γ / c_area) * dt) (u : Lp ℝ 2 (volume.restrict Ω)) :
    ∃ z₀ : Lp ℝ 2 (volume.restrict Ω),
      Tendsto (fun t : ℕ ↦ ‖u - eulerInnovationRollout γ dt b u z₀ t‖) atTop atTop :=
  ⟨u - b ⟨0, hN⟩, (tendsto_atTop_norm_sub_eulerInnovationRollout hc hb hgain (j := ⟨0, hN⟩)
    (by rw [sub_sub_cancel, hb _ _, ite_eq_left rfl]; exact inv_ne_zero hc.ne')).2⟩

end LargeGainEulerInstability

end Papers.arxiv_2204_07413

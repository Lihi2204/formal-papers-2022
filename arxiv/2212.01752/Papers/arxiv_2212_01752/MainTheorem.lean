module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01752.ExampleMASP
public import Papers.arxiv_2212_01752.ObserverErrorDynamics

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

/-!
# Exponential Input-to-Output-to-State Stability of the Sampled-Data Kuramoto–Sivashinsky Observer

This module formalizes in Lean with standard axioms the domain-guarded $H^4((0, 1))$ state lift,
the inter-sample and closed-loop small-gain estimates, the main robust exponential state
identification theorem (Property **(P)** in $L^2$, $\partial_x^2$, and $\partial_x^4$), spatial
norm corollaries in $H^1$, $H^2$, $H^3$, $H^4$, and $C([0, 1])$, noise-free exponential
convergence, and an end-to-end non-vacuity instantiation on the benchmark $N = 1$ observer for
`arXiv:2212.01752v1`.

## Main declarations

* `Papers.«arxiv-2212.01752».ksLiftH4`, `Papers.«arxiv-2212.01752».IsSampledDataSolution.stateH4`,
  `Papers.«arxiv-2212.01752».IsSampledDataSolution.obsStateH4`: domain-guarded $H^4((0, 1))$ lift
  on `ksDomainL2` and spatial state accessors along sampled-data trajectories.
* `Papers.«arxiv-2212.01752».maspSmallGainK`, `Papers.«arxiv-2212.01752».supWeightedLowErr`,
  `Papers.«arxiv-2212.01752».predictor_err_abs_le_smallGain`,
  `Papers.«arxiv-2212.01752».iosNoiseGain`, `Papers.«arxiv-2212.01752».iosOvershootM`,
  `Papers.«arxiv-2212.01752».supWeightedLowErr_le_of_smallGain`,
  `Papers.«arxiv-2212.01752».norm_modalProj_err_le_of_smallGain`: inter-sample predictor small-gain
  factor $K$, weighted low-mode error supremum, and closed-loop small-gain estimates.
* `Papers.«arxiv-2212.01752».SatisfiesObserverIOSProperty`,
  `Papers.«arxiv-2212.01752».sampledData_observer_exponential_ios_of_highModeDecay`,
  `Papers.«arxiv-2212.01752».sampledData_observer_exponential_ios`,
  `Papers.«arxiv-2212.01752».sampledData_observer_exponential_ios_of_lt_maspThreshold`,
  `Papers.«arxiv-2212.01752».SatisfiesAssumptionB.exists_observer_design`: Property **(P)**,
  robust exponential state identification under the small-gain sampling condition, and observer
  design existence under Assumption (B).
* `Papers.«arxiv-2212.01752».norm_rep0L_le_two_mul_add`,
  `Papers.«arxiv-2212.01752».SatisfiesObserverIOSProperty.deriv1L2_err_le`,
  `Papers.«arxiv-2212.01752».SatisfiesObserverIOSProperty.deriv3L2_err_le`,
  `Papers.«arxiv-2212.01752».SatisfiesObserverIOSProperty.h4_err_le`,
  `Papers.«arxiv-2212.01752».SatisfiesObserverIOSProperty.sup_err_le`,
  `Papers.«arxiv-2212.01752».SatisfiesObserverIOSProperty.tendsto_err_zero_of_noise_zero`:
  spatial Sobolev/sup-norm estimates and noise-free exponential convergence.
* `Papers.«arxiv-2212.01752».example1_joint_nonvacuity`: joint non-vacuity certification on the
  benchmark $N = 1$ observer with $c(x) = x$, $r = -1/5$, and $T = 0.016$.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2212.01752v1`):
* Section 3, Theorem 1 and Property **(P)**, equations (20)–(23) (lines 351–389):
  `SatisfiesObserverIOSProperty`, `sampledData_observer_exponential_ios`,
  `sampledData_observer_exponential_ios_of_lt_maspThreshold`,
  `SatisfiesAssumptionB.exists_observer_design`.
* Section 3, Remarks (b) and (c) on Theorem 1 (lines 403–409):
  `SatisfiesObserverIOSProperty.tendsto_err_zero_of_noise_zero`,
  `SatisfiesObserverIOSProperty.deriv1L2_err_le`,
  `SatisfiesObserverIOSProperty.deriv3L2_err_le`,
  `SatisfiesObserverIOSProperty.h4_err_le`, `norm_rep0L_le_two_mul_add`,
  `SatisfiesObserverIOSProperty.sup_err_le`.
* Section 3, Example 1 (lines 422–447): `example1_joint_nonvacuity`.
* Section 5, Proof of Theorem 1, equations (48)–(53) (lines 728–800): `maspSmallGainK`,
  `supWeightedLowErr`, `predictor_err_abs_le_smallGain`, `iosNoiseGain`, `iosOvershootM`,
  `supWeightedLowErr_le_of_smallGain`, `norm_modalProj_err_le_of_smallGain`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.L2Operator Real Topology

/-! ### 1. Domain-Guarded `H⁴((0, 1))` State Lift and Sampled-Data Solution Accessors -/

section StateLift

/-- Canonical domain-guarded lift of `v ∈ ksDomainL2` to its unique preimage in
`ksDomainSubmodule ⊆ H⁴((0, 1))`. -/
def ksLiftH4 (v : L2Unit) (hv : v ∈ ksDomainL2) : H4Unit :=
  (ksDomainEquiv.symm ⟨v, hv⟩).1

/-- Definitional unfolding of `ksLiftH4`. -/
theorem ksLiftH4_def (v : L2Unit) (hv : v ∈ ksDomainL2) :
    ksLiftH4 v hv = (ksDomainEquiv.symm ⟨v, hv⟩).1 := by rfl

/-- Every lifted vector `ksLiftH4 v hv` belongs to `ksDomainSubmodule`. -/
theorem ksLiftH4_mem (v : L2Unit) (hv : v ∈ ksDomainL2) :
    ksLiftH4 v hv ∈ ksDomainSubmodule :=
  (ksDomainEquiv.symm ⟨v, hv⟩).2

/-- Projecting `ksLiftH4 v hv` back to `L²((0, 1))` via `valL2` recovers `v`. -/
@[grind =]
theorem valL2_ksLiftH4 (v : L2Unit) (hv : v ∈ ksDomainL2) :
    valL2 (ksLiftH4 v hv) = v :=
  valL2_ksDomainEquiv_symm ⟨v, hv⟩

/-- Lifting `valL2 u` for `u ∈ ksDomainSubmodule` recovers `u`. -/
@[grind =]
theorem ksLiftH4_valL2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (hv : valL2 u ∈ ksDomainL2 := mem_ksDomainL2_iff.mpr ⟨u, hu, rfl⟩) :
    ksLiftH4 (valL2 u) hv = u :=
  valL2_injective (valL2_ksLiftH4 (valL2 u) hv)

/-- Subtraction compatibility for `ksLiftH4` on `ksDomainL2`. -/
theorem ksLiftH4_sub {v₁ v₂ : L2Unit} (hv₁ : v₁ ∈ ksDomainL2) (hv₂ : v₂ ∈ ksDomainL2)
    (hsub : v₁ - v₂ ∈ ksDomainL2 := ksDomainL2.sub_mem hv₁ hv₂) :
    ksLiftH4 (v₁ - v₂) hsub = ksLiftH4 v₁ hv₁ - ksLiftH4 v₂ hv₂ :=
  valL2_injective (by rw [valL2_ksLiftH4, map_sub, valL2_ksLiftH4, valL2_ksLiftH4])

section SolutionStateAccessors

variable {q : ℝ} {c : L2Unit} {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ}
  {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ}
  {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}

/-- Spatial domain membership `u t ∈ ksDomainL2` for `t ≥ 0` along a sampled-data solution. -/
theorem IsSampledDataSolution.u_mem_ksDomainL2
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    u t ∈ ksDomainL2 :=
  ((isSampledDataSolution_iff.mp hsol).2.2.2.2.1 t ht).1

/-- Spatial domain membership `uHat t ∈ ksDomainL2` for `t ≥ 0` along a sampled-data solution. -/
theorem IsSampledDataSolution.uHat_mem_ksDomainL2
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    uHat t ∈ ksDomainL2 :=
  ((isSampledDataSolution_iff.mp hsol).2.2.2.2.1 t ht).2

/-- Plant spatial profile `u[t]` in `H⁴((0, 1))` at time `t ≥ 0`. -/
def IsSampledDataSolution.stateH4
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    H4Unit :=
  ksLiftH4 (u t) (hsol.u_mem_ksDomainL2 ht)

/-- Membership `hsol.stateH4 ht ∈ ksDomainSubmodule` for `t ≥ 0`. -/
theorem IsSampledDataSolution.stateH4_mem
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    hsol.stateH4 ht ∈ ksDomainSubmodule :=
  ksLiftH4_mem _ _

/-- The `L²((0, 1))` value of `hsol.stateH4 ht` equals `u t`. -/
@[grind =]
theorem IsSampledDataSolution.valL2_stateH4
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    valL2 (hsol.stateH4 ht) = u t :=
  valL2_ksLiftH4 _ _

/-- At `t = 0`, `hsol.stateH4` coincides with `u₀`. -/
theorem IsSampledDataSolution.stateH4_zero
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    hsol.stateH4 (le_refl (0 : ℝ)) = u₀ :=
  valL2_injective ((hsol.valL2_stateH4 le_rfl).trans (isSampledDataSolution_iff.mp hsol).1)

/-- Observer spatial profile `û[t]` in `H⁴((0, 1))` at time `t ≥ 0`. -/
def IsSampledDataSolution.obsStateH4
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    H4Unit :=
  ksLiftH4 (uHat t) (hsol.uHat_mem_ksDomainL2 ht)

/-- Membership `hsol.obsStateH4 ht ∈ ksDomainSubmodule` for `t ≥ 0`. -/
theorem IsSampledDataSolution.obsStateH4_mem
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    hsol.obsStateH4 ht ∈ ksDomainSubmodule :=
  ksLiftH4_mem _ _

/-- The `L²((0, 1))` value of `hsol.obsStateH4 ht` equals `uHat t`. -/
@[grind =]
theorem IsSampledDataSolution.valL2_obsStateH4
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    valL2 (hsol.obsStateH4 ht) = uHat t :=
  valL2_ksLiftH4 _ _

/-- At `t = 0`, `hsol.obsStateH4` coincides with `uHat₀`. -/
theorem IsSampledDataSolution.obsStateH4_zero
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) :
    hsol.obsStateH4 (le_refl (0 : ℝ)) = uHat₀ :=
  valL2_injective ((hsol.valL2_obsStateH4 le_rfl).trans (isSampledDataSolution_iff.mp hsol).2.1)

end SolutionStateAccessors

end StateLift

/-! ### 2. Small-Gain Inter-Sample and Closed-Loop Error Estimates -/

section SmallGainEstimates

/-- Inter-sample predictor small-gain factor
`K = ‖C_N (A_N + r I)‖ exp(max(0, σ - r) T) ∫_0^T exp((r - σ) s) ds`. -/
def maspSmallGainK (q : ℝ) (c : L2Unit) (N : ℕ) (r σ T : ℝ) : ℝ :=
  ‖ksOutputMatrix c N * (ksModeMatrix q N + r • 1)‖ * maspIntegralFactor (r - σ) T

/-- Definitional unfolding of `maspSmallGainK`. -/
theorem maspSmallGainK_def (q : ℝ) (c : L2Unit) (N : ℕ) (r σ T : ℝ) :
    maspSmallGainK q c N r σ T =
      ‖ksOutputMatrix c N * (ksModeMatrix q N + r • 1)‖ * maspIntegralFactor (r - σ) T := by rfl

/-- Nonnegativity of `maspSmallGainK` for `0 ≤ T`. -/
theorem maspSmallGainK_nonneg (q : ℝ) (c : L2Unit) (N : ℕ) (r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ maspSmallGainK q c N r σ T :=
  mul_nonneg (norm_nonneg _) (maspIntegralFactor_nonneg (r - σ) hT)

/-- Algebraic factorization `K * R * ‖L‖ = Z * maspIntegralFactor (r - σ) T`. -/
theorem maspSmallGainK_mul_eq (R q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r σ T : ℝ) :
    maspSmallGainK q c N r σ T * R * ‖L‖ =
      maspGainZ R q c N L r * maspIntegralFactor (r - σ) T := by
  rw [maspSmallGainK_def, maspGainZ_def]
  ring

/-- Running weighted low-mode error supremum
`sup_{s ∈ [0, t]} (exp(σ s) ‖Q_N e(s)‖)`. -/
def supWeightedLowErr (N : ℕ) (σ : ℝ) (u uHat : ℝ → L2Unit) (t : ℝ) : ℝ :=
  sSup ((fun s ↦ Real.exp (σ * s) * ‖modalCoord N (observerError u uHat s)‖) '' Set.Icc 0 t)

/-- Definitional unfolding of `supWeightedLowErr`. -/
theorem supWeightedLowErr_def (N : ℕ) (σ : ℝ) (u uHat : ℝ → L2Unit) (t : ℝ) :
    supWeightedLowErr N σ u uHat t =
      sSup ((fun s ↦ Real.exp (σ * s) * ‖modalCoord N (observerError u uHat s)‖) ''
        Set.Icc 0 t) := by rfl

section WeightedSupLemmas

variable {q : ℝ} {c : L2Unit} {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r : ℝ}
  {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ}
  {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}

private lemma continuousOn_weightedLowErr
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (σ : ℝ) :
    ContinuousOn (fun s ↦ Real.exp (σ * s) * ‖modalCoord N (observerError u uHat s)‖)
      (Set.Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuous_norm.comp_continuousOn
      ((modalCoord N).continuous.comp_continuousOn hsol.continuousOn_observerError))

private lemma bddAbove_weightedLowErr_image_Icc
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (σ t : ℝ) :
    BddAbove
      ((fun s ↦ Real.exp (σ * s) * ‖modalCoord N (observerError u uHat s)‖) '' Set.Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn
    ((continuousOn_weightedLowErr hsol σ).mono Set.Icc_subset_Ici_self)).bddAbove

/-- Nonnegativity of `supWeightedLowErr` along any sampled-data solution for `t ≥ 0`. -/
theorem supWeightedLowErr_nonneg
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (σ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ supWeightedLowErr N σ u uHat t :=
  (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans
    (le_csSup (bddAbove_weightedLowErr_image_Icc hsol σ t) ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

/-- Pointwise bound `exp(σ s) ‖Q_N e(s)‖ ≤ supWeightedLowErr N σ u uHat t` for `s ∈ [0, t]`. -/
theorem le_supWeightedLowErr
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (σ : ℝ)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 t) :
    Real.exp (σ * s) * ‖modalCoord N (observerError u uHat s)‖ ≤
      supWeightedLowErr N σ u uHat t :=
  le_csSup (bddAbove_weightedLowErr_image_Icc hsol σ t) ⟨s, hs, rfl⟩

/-- Least-upper-bound characterization of `supWeightedLowErr` for `0 ≤ t`. -/
theorem supWeightedLowErr_le_iff
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (σ : ℝ)
    {t C : ℝ} (ht : 0 ≤ t) :
    supWeightedLowErr N σ u uHat t ≤ C ↔
      ∀ s ∈ Set.Icc 0 t, Real.exp (σ * s) * ‖modalCoord N (observerError u uHat s)‖ ≤ C := by
  rw [supWeightedLowErr_def,
    csSup_le_iff (bddAbove_weightedLowErr_image_Icc hsol σ t) ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩]
  exact ⟨fun h s hs ↦ h _ ⟨s, hs, rfl⟩, by rintro h _ ⟨s, hs, rfl⟩; exact h s hs⟩

/-- Monotonicity of `supWeightedLowErr` in `t` on `[0, ∞)`. -/
theorem supWeightedLowErr_mono
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) (σ : ℝ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    supWeightedLowErr N σ u uHat t₁ ≤ supWeightedLowErr N σ u uHat t₂ :=
  csSup_le_csSup (bddAbove_weightedLowErr_image_Icc hsol σ t₂) ⟨_, 0, ⟨le_rfl, ht₁⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right ht₁₂))

end WeightedSupLemmas

private lemma row_fin_one_mulVec_abs_le {N : ℕ} (M : Matrix (Fin 1) (Fin (N + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    |(M *ᵥ x.ofLp) 0| ≤ ‖M‖ * ‖x‖ := by
  have h1 : |(M *ᵥ x.ofLp) 0| = ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  rw [h1]
  exact Matrix.l2_opNorm_mulVec M x

/-- Inter-sample predictor error bound on `[0, ∞)`:
`|w(t) - ⟪G_N c, u(t)⟫| ≤ exp(max(0, -r) T) sup_{0 ≤ s ≤ t} |ξ(s)|`
`+ exp(max(0, -r - μ_{N + 1}) T + μ_{N + 1} t) ‖(I - G_N) c‖ ‖(I - G_N) e(0)‖`
`+ K exp(-σ t) sup_{0 ≤ s ≤ t} (exp(σ s) ‖Q_N e(s)‖)`. -/
theorem predictor_err_abs_le_smallGain {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r T : ℝ} {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit}
    {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ) {tSeq : ℕ → ℝ} (htSeq : IsSamplingSchedule tSeq)
    (hmax : HasMaxSamplingPeriod tSeq T) {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |w t - ⟪modalProj N c, u t⟫_ℝ| ≤
      Real.exp (max 0 (-r) * T) * noiseSup ξ t +
        Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T + ksEigenvalue q (N + 1) * t) *
          ‖(1 - modalProj N) c‖ * ‖(1 - modalProj N) (observerError u uHat 0)‖ +
        maspSmallGainK q c N r σ T * Real.exp (-σ * t) * supWeightedLowErr N σ u uHat t := by
  let j := sampleIndex tSeq t
  have hj := htSeq.mem_Ico_sampleIndex ht
  have htj0 : 0 ≤ tSeq j := htSeq.nonneg j
  have hdt0 : 0 ≤ t - tSeq j := sub_nonneg.mpr hj.1
  have hdtT : t - tSeq j ≤ T := htSeq.sub_t_sampleIndex_le hmax t
  rw [predictor_err_eq_variationOfConstants htSeq hsol j hj]
  have htri : ∀ a b d : ℝ, |a - b + d| ≤ |a| + |b| + |d| := fun a b d ↦
    (abs_add_le (a - b) d).trans (add_le_add (abs_sub a b) le_rfl)
  refine (htri _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-r * (t - tSeq j)) ≤ Real.exp (max 0 (-r) * T) := by
      rw [Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 (-r)) hdt0).trans
        (mul_le_mul_of_nonneg_left hdtT (le_max_left 0 (-r)))
    exact mul_le_mul hexp (hξ.abs_le_noiseSup htj0 hj.1) (abs_nonneg _) (Real.exp_pos _).le
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcs : |⟪(1 - modalProj N) c, (1 - modalProj N) (observerError u uHat (tSeq j))⟫_ℝ| ≤
        ‖(1 - modalProj N) c‖ *
          (Real.exp (ksEigenvalue q (N + 1) * tSeq j) *
            ‖(1 - modalProj N) (observerError u uHat 0)‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_modalProj_err_le htSeq hsol hq htj0)
          (norm_nonneg _))
    have hexp : Real.exp (-r * (t - tSeq j) + ksEigenvalue q (N + 1) * tSeq j) ≤
        Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T + ksEigenvalue q (N + 1) * t) := by
      rw [Real.exp_le_exp, show -r * (t - tSeq j) + ksEigenvalue q (N + 1) * tSeq j =
        (-r - ksEigenvalue q (N + 1)) * (t - tSeq j) + ksEigenvalue q (N + 1) * t by ring]
      have h1 := (mul_le_mul_of_nonneg_right (le_max_right 0 (-r - ksEigenvalue q (N + 1)))
        hdt0).trans (mul_le_mul_of_nonneg_left hdtT (le_max_left 0 _))
      linarith
    calc Real.exp (-r * (t - tSeq j)) *
          |⟪(1 - modalProj N) c, (1 - modalProj N) (observerError u uHat (tSeq j))⟫_ℝ|
        ≤ Real.exp (-r * (t - tSeq j)) *
            (‖(1 - modalProj N) c‖ *
              (Real.exp (ksEigenvalue q (N + 1) * tSeq j) *
                ‖(1 - modalProj N) (observerError u uHat 0)‖)) :=
          mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
      _ = Real.exp (-r * (t - tSeq j) + ksEigenvalue q (N + 1) * tSeq j) *
            ‖(1 - modalProj N) c‖ * ‖(1 - modalProj N) (observerError u uHat 0)‖ := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T + ksEigenvalue q (N + 1) * t) *
            ‖(1 - modalProj N) c‖ * ‖(1 - modalProj N) (observerError u uHat 0)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) (norm_nonneg _)
  · let Mrow := ksOutputMatrix c N * (ksModeMatrix q N + r • 1)
    let S := supWeightedLowErr N σ u uHat t
    have hpt : ∀ s ∈ Set.Ioc (tSeq j) t,
        ‖Real.exp (-r * (t - s)) * (Mrow *ᵥ (modalCoord N (observerError u uHat s)).ofLp) 0‖ ≤
          ‖Mrow‖ * S * Real.exp (-r * (t - s) - σ * s) := by
      intro s hs
      have hle_S := le_supWeightedLowErr hsol σ ⟨htj0.trans hs.1.le, hs.2⟩
      have hcoord : ‖modalCoord N (observerError u uHat s)‖ ≤ Real.exp (-σ * s) * S := by
        calc ‖modalCoord N (observerError u uHat s)‖
            = Real.exp (-σ * s) * (Real.exp (σ * s) *
                ‖modalCoord N (observerError u uHat s)‖) := by
              rw [← mul_assoc, ← Real.exp_add, show -σ * s + σ * s = 0 by ring,
                Real.exp_zero, one_mul]
          _ ≤ Real.exp (-σ * s) * S := mul_le_mul_of_nonneg_left hle_S (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_split : Real.exp (-r * (t - s) - σ * s) =
          Real.exp (-r * (t - s)) * Real.exp (-σ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      refine (mul_le_mul_of_nonneg_left
        ((row_fin_one_mulVec_abs_le Mrow _).trans
          (mul_le_mul_of_nonneg_left hcoord (norm_nonneg _)))
        (Real.exp_pos _).le).trans_eq ?_
      rw [hexp_split]; ring
    have hint_rhs : IntervalIntegrable
        (fun s ↦ ‖Mrow‖ * S * Real.exp (-r * (t - s) - σ * s)) volume (tSeq j) t :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub continuous_id)).sub
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hj.1
      (Eventually.of_forall fun s hs ↦ hpt s hs) hint_rhs
    rw [Real.norm_eq_abs] at hnorm_int
    have hid_exp : ∀ s : ℝ, Real.exp (-r * (t - s) - σ * s) =
        Real.exp (-σ * t) * Real.exp ((σ - r) * (t - tSeq j)) *
          Real.exp ((r - σ) * (s - tSeq j)) := fun s ↦ by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hshift : (∫ s in tSeq j..t, Real.exp ((r - σ) * (s - tSeq j))) =
        ∫ u in (0 : ℝ)..(t - tSeq j), Real.exp ((r - σ) * u) := by
      simpa [sub_self] using
        intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp ((r - σ) * u)) (tSeq j)
          (a := tSeq j) (b := t)
    have hint_le : (∫ u in (0 : ℝ)..(t - tSeq j), Real.exp ((r - σ) * u)) ≤
        ∫ u in (0 : ℝ)..T, Real.exp ((r - σ) * u) := by
      have hc : Continuous fun u : ℝ ↦ Real.exp ((r - σ) * u) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact intervalIntegral.integral_mono_interval le_rfl hdt0 hdtT
        (Eventually.of_forall fun u ↦ (Real.exp_pos ((r - σ) * u)).le)
        (hc.intervalIntegrable 0 T)
    have hexp_max : Real.exp ((σ - r) * (t - tSeq j)) ≤
        Real.exp (max 0 (-(r - σ)) * T) := by
      rw [neg_sub, Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 (σ - r)) hdt0).trans
        (mul_le_mul_of_nonneg_left hdtT (le_max_left 0 (σ - r)))
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(t - tSeq j), Real.exp ((r - σ) * u) :=
      intervalIntegral.integral_nonneg hdt0 fun _ _ ↦ (Real.exp_pos _).le
    calc |∫ s in tSeq j..t,
          Real.exp (-r * (t - s)) * (Mrow *ᵥ (modalCoord N (observerError u uHat s)).ofLp) 0|
        ≤ ∫ s in tSeq j..t, ‖Mrow‖ * S * Real.exp (-r * (t - s) - σ * s) := hnorm_int
      _ = ‖Mrow‖ * S * Real.exp (-σ * t) *
            (Real.exp ((σ - r) * (t - tSeq j)) *
              ∫ u in (0 : ℝ)..(t - tSeq j), Real.exp ((r - σ) * u)) := by
          simp_rw [hid_exp]
          rw [intervalIntegral.integral_const_mul,
            show (fun x ↦ Real.exp (-σ * t) * Real.exp ((σ - r) * (t - tSeq j)) *
                Real.exp ((r - σ) * (x - tSeq j))) =
              fun x ↦ (Real.exp (-σ * t) * Real.exp ((σ - r) * (t - tSeq j))) *
                Real.exp ((r - σ) * (x - tSeq j)) from rfl,
            intervalIntegral.integral_const_mul, hshift]
          ring
      _ ≤ ‖Mrow‖ * S * Real.exp (-σ * t) * maspIntegralFactor (r - σ) T := by
          rw [maspIntegralFactor_def]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_max hint_le hint_nn (Real.exp_pos _).le) ?_
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (supWeightedLowErr_nonneg hsol σ ht))
            (Real.exp_pos _).le
      _ = maspSmallGainK q c N r σ T * Real.exp (-σ * t) * S := by
          rw [maspSmallGainK_def]; ring

/-- Closed-loop input-to-state measurement noise gain
`γ = (1 - K R ‖L‖ / (ω - σ))⁻¹ (R ‖L‖ / ω) exp(max(0, -r) T)`. -/
def iosNoiseGain (R ω q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r σ T : ℝ) : ℝ :=
  (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
    (R * ‖L‖ / ω) * Real.exp (max 0 (-r) * T)

/-- Definitional unfolding of `iosNoiseGain`. -/
theorem iosNoiseGain_def (R ω q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r σ T : ℝ) :
    iosNoiseGain R ω q c N L r σ T =
      (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
        (R * ‖L‖ / ω) * Real.exp (max 0 (-r) * T) := by rfl

/-- Closed-loop initial-error overshoot factor
`M = 1 + (1 - K R ‖L‖ / (ω - σ))⁻¹ R (1 + (‖L‖ / (ω - σ)) ‖(I - G_N) c‖`
`* exp(max(0, -r - μ_{N + 1}) T))`. -/
def iosOvershootM (R ω q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r σ T : ℝ) : ℝ :=
  1 + (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
    (1 + (‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
      Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T))

/-- Definitional unfolding of `iosOvershootM`. -/
theorem iosOvershootM_def (R ω q : ℝ) (c : L2Unit) (N : ℕ) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ)
    (r σ T : ℝ) :
    iosOvershootM R ω q c N L r σ T =
      1 + (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
        (1 + (‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
          Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T)) := by rfl

private lemma one_sub_smallGain_ratio_pos {R ω q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ T : ℝ} (hσω : σ < ω)
    (hsg : σ + maspGainZ R q c N L r * maspIntegralFactor (r - σ) T < ω) :
    0 < 1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ) := by
  rw [maspSmallGainK_mul_eq, sub_pos, div_lt_one (sub_pos.mpr hσω)]
  linarith

/-- Strict positivity `0 < iosNoiseGain` under exponential closed-loop decay and the small-gain
inequality. -/
theorem iosNoiseGain_pos {R ω q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ T : ℝ} (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
        R * Real.exp (-ω * t))
    (hσω : σ < ω) (hsg : σ + maspGainZ R q c N L r * maspIntegralFactor (r - σ) T < ω) :
    0 < iosNoiseGain R ω q c N L r σ T := by
  have hL : 0 < ‖L‖ := (gain_ne_zero_of_exp_decay hω hdecay).2
  have hden := one_sub_smallGain_ratio_pos hσω hsg
  rw [iosNoiseGain_def]
  positivity

/-- Lower bound `1 ≤ iosOvershootM` (and strict `1 < iosOvershootM`) when `0 < R` and the
small-gain inequality holds. -/
theorem one_lt_iosOvershootM {R ω q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ T : ℝ} (hR : 0 < R) (hσω : σ < ω)
    (hsg : σ + maspGainZ R q c N L r * maspIntegralFactor (r - σ) T < ω) :
    1 < iosOvershootM R ω q c N L r σ T := by
  have hden := one_sub_smallGain_ratio_pos hσω hsg
  have hωσ : 0 < ω - σ := sub_pos.mpr hσω
  have hterm : 0 ≤ (‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
      Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) := by positivity
  have hprod : 0 < (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
      (1 + (‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
        Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T)) :=
    mul_pos (mul_pos (inv_pos.mpr hden) hR) (by linarith)
  rw [iosOvershootM_def]
  linarith

private lemma integral_exp_decay_le_inv {α : ℝ} (hα : 0 < α) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s))) ≤ 1 / α := by
  have hne : α ≠ 0 := hα.ne'
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-α * (t - u)) / α)
        (Real.exp (-α * (t - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -α * (t - u)) α s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
    refine (hlin.exp.div_const α).congr_deriv ?_
    field_simp [hne]
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * (t - s))) volume 0 t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, mul_zero,
    Real.exp_zero, sub_zero, one_div]
  have hnn : 0 ≤ Real.exp (-α * t) / α := div_nonneg (Real.exp_pos _).le hα.le
  linarith

section SmallGainClosedLoop

variable {R ω q : ℝ} {c : L2Unit} {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r σ T : ℝ}
  {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ}
  {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}

/-- Closed-loop small-gain bound on the weighted low-mode error supremum `supWeightedLowErr`. -/
theorem supWeightedLowErr_le_of_smallGain (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤ R * Real.exp (-ω * s))
    (hT : 0 < T) (hσ_pos : 0 < σ) (hσω : σ < ω) (hσμ : σ ≤ -ksEigenvalue q (N + 1))
    (hsg : σ + maspGainZ R q c N L r * maspIntegralFactor (r - σ) T < ω) {t : ℝ} (ht : 0 ≤ t) :
    supWeightedLowErr N σ u uHat t ≤
      (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
          ‖modalCoord N (observerError u uHat 0)‖ +
        iosNoiseGain R ω q c N L r σ T * Real.exp (σ * t) * noiseSup ξ t +
        (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
          ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
            Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
            ‖(1 - modalProj N) (observerError u uHat 0)‖) := by
  have hT0 : 0 ≤ T := hT.le
  have hωσ : 0 < ω - σ := sub_pos.mpr hσω
  let θ : ℝ := maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ)
  have h1mθ : 0 < 1 - θ := one_sub_smallGain_ratio_pos hσω hsg
  let B : ℝ := R * ‖modalCoord N (observerError u uHat 0)‖ +
    (R * ‖L‖ / ω) * Real.exp (max 0 (-r) * T) * Real.exp (σ * t) * noiseSup ξ t +
    (R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
      Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
      ‖(1 - modalProj N) (observerError u uHat 0)‖
  have hpt_tau : ∀ τ ∈ Set.Icc 0 t,
      Real.exp (σ * τ) * ‖modalCoord N (observerError u uHat τ)‖ ≤
        B + θ * supWeightedLowErr N σ u uHat t := by
    intro τ hτ
    have hlow := norm_modalCoord_err_le htSeq hsol hdecay hτ.1
    let C₁ : ℝ := Real.exp (max 0 (-r) * T) * noiseSup ξ τ
    let C₂ : ℝ := Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
      ‖(1 - modalProj N) c‖ * ‖(1 - modalProj N) (observerError u uHat 0)‖
    let C₃ : ℝ := maspSmallGainK q c N r σ T * supWeightedLowErr N σ u uHat τ
    have hpred : ∀ s ∈ Set.Ioc 0 τ,
        Real.exp (-ω * (τ - s)) * |w s - ⟪modalProj N c, u s⟫_ℝ| ≤
          C₁ * Real.exp (-ω * (τ - s)) +
            C₂ * Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s) +
            C₃ * Real.exp (-ω * (τ - s) - σ * s) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hpred_s := predictor_err_abs_le_smallGain hξ htSeq hmax hsol hq σ hs0
      have hns : noiseSup ξ s ≤ noiseSup ξ τ := hξ.noiseSup_mono hs0 hs.2
      have hsw : supWeightedLowErr N σ u uHat s ≤ supWeightedLowErr N σ u uHat τ :=
        supWeightedLowErr_mono hsol σ hs0 hs.2
      have hbound_s : |w s - ⟪modalProj N c, u s⟫_ℝ| ≤
          C₁ + C₂ * Real.exp (ksEigenvalue q (N + 1) * s) + C₃ * Real.exp (-σ * s) := by
        refine hpred_s.trans (add_le_add (add_le_add ?_ ?_) ?_)
        · exact mul_le_mul_of_nonneg_left hns (Real.exp_pos _).le
        · rw [Real.exp_add]; exact le_of_eq (by ring)
        · exact (mul_le_mul_of_nonneg_left hsw
            (mul_nonneg (maspSmallGainK_nonneg q c N r σ hT0) (Real.exp_pos _).le)).trans_eq
            (by dsimp [C₃]; ring)
      have hexp_s1 : Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s) =
          Real.exp (-ω * (τ - s)) * Real.exp (ksEigenvalue q (N + 1) * s) := Real.exp_add _ _
      have hexp_s2 : Real.exp (-ω * (τ - s) - σ * s) =
          Real.exp (-ω * (τ - s)) * Real.exp (-σ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      refine (mul_le_mul_of_nonneg_left hbound_s (Real.exp_pos _).le).trans_eq ?_
      rw [hexp_s1, hexp_s2]; ring
    have hδ_int : IntervalIntegrable
        (fun s ↦ Real.exp (-ω * (τ - s)) * |w s - ⟪modalProj N c, u s⟫_ℝ|) volume 0 τ := by
      have hsub_int : ∀ j : ℕ, IntervalIntegrable
          (fun s ↦ |w s - ⟪modalProj N c, u s⟫_ℝ|) volume (tSeq j) (tSeq (j + 1)) := by
        intro j
        obtain ⟨v, hv, hvu, _, hvw⟩ := (isSampledDataSolution_iff.mp hsol).2.2.2.2.2 j
        let δExt : ℝ → ℝ := fun s ↦ |hbarW (v s) - ⟪modalProj N c, hbarU (v s)⟫_ℝ|
        have hc_ext : ContinuousOn δExt (Set.Icc (tSeq j) (tSeq (j + 1))) :=
          ((hbarW.continuous.comp_continuousOn hv.continuousOn).sub
            ((innerSL ℝ (modalProj N c)).continuous.comp_continuousOn
              (hbarU.continuous.comp_continuousOn hv.continuousOn))).abs
        have hcongr : Set.EqOn δExt (fun s ↦ |w s - ⟪modalProj N c, u s⟫_ℝ|)
            (Set.Ico (tSeq j) (tSeq (j + 1))) :=
          fun s hs ↦ by simp [δExt, hvw hs, hvu ⟨hs.1, hs.2.le⟩]
        have hmem : Set.Ico (tSeq j) (tSeq (j + 1)) ∈
            nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1))) :=
          Filter.mem_of_superset
            (Filter.inter_mem
              (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (htSeq.lt_succ j))) self_mem_nhdsWithin)
            fun s hs ↦ ⟨hs.1, hs.2⟩
        have hlim : Filter.Tendsto (fun s ↦ |w s - ⟪modalProj N c, u s⟫_ℝ|)
            (nhdsWithin (tSeq (j + 1)) (Set.Iio (tSeq (j + 1))))
            (nhds (δExt (tSeq (j + 1)))) :=
          (((hc_ext (tSeq (j + 1)) ⟨(htSeq.lt_succ j).le, le_rfl⟩).mono
            Set.Ico_subset_Icc_self).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)).congr'
            (Filter.eventuallyEq_of_mem hmem fun s hs ↦ hcongr hs)
        have hc_ico := (hc_ext.mono Set.Ico_subset_Icc_self).congr fun s hs ↦ (hcongr hs).symm
        exact intervalIntegrable_of_continuousOn_Ico_isBounded (htSeq.lt_succ j).le hc_ico
          (isBounded_image_Ico_of_tendsto_left (htSeq.lt_succ j) hc_ico ⟨_, hlim⟩)
      have hpref : ∀ k : ℕ, IntervalIntegrable
          (fun s ↦ |w s - ⟪modalProj N c, u s⟫_ℝ|) volume 0 (tSeq k) := fun k ↦ by
        induction k with
        | zero => rw [htSeq.zero_eq]
        | succ k ih => exact ih.trans (hsub_int k)
      let j := sampleIndex tSeq τ
      have hj := htSeq.mem_Ico_sampleIndex hτ.1
      have h0τ := (hpref j).trans ((hsub_int j).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (htSeq.lt_succ j).le]; exact ⟨hj.1, hj.2.le⟩)))
      exact h0τ.continuousOn_mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hrhs_int1 : IntervalIntegrable (fun s ↦ C₁ * Real.exp (-ω * (τ - s))) volume 0 τ :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 τ
    have hrhs_int2 : IntervalIntegrable
        (fun s ↦ C₂ * Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s)) volume 0 τ :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub continuous_id)).add
          (continuous_const.mul continuous_id)))).intervalIntegrable 0 τ
    have hrhs_int3 : IntervalIntegrable
        (fun s ↦ C₃ * Real.exp (-ω * (τ - s) - σ * s)) volume 0 τ :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.sub continuous_id)).sub
          (continuous_const.mul continuous_id)))).intervalIntegrable 0 τ
    have hint_le := intervalIntegral.integral_mono_on_of_le_Ioo hτ.1 hδ_int
      ((hrhs_int1.add hrhs_int2).add hrhs_int3) fun s hs ↦ hpred s ⟨hs.1, hs.2.le⟩
    rw [intervalIntegral.integral_add (hrhs_int1.add hrhs_int2) hrhs_int3,
      intervalIntegral.integral_add hrhs_int1 hrhs_int2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_le
    have hC1_nn : 0 ≤ C₁ := mul_nonneg (Real.exp_pos _).le (hξ.noiseSup_nonneg hτ.1)
    have hC2_nn : 0 ≤ C₂ := by positivity
    have hI1 : (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s))) ≤ 1 / ω :=
      integral_exp_decay_le_inv hω τ
    have hI2 : Real.exp (σ * τ) *
        (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s)) ≤
        1 / (ω - σ) := by
      have hpt2 : ∀ s ∈ Set.Icc 0 τ,
          Real.exp (σ * τ) * Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s) ≤
            Real.exp (-(ω - σ) * (τ - s)) := fun s hs ↦ by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [hs.1, hσμ]
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_mono_on hτ.1 ?_ ?_ hpt2).trans
        (integral_exp_decay_le_inv hωσ τ)
      · exact (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).add
            (continuous_const.mul continuous_id)))).intervalIntegrable 0 τ
      · exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 τ
    have hI3 : Real.exp (σ * τ) *
        (∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s) - σ * s)) ≤ 1 / (ω - σ) := by
      have heq3 : (fun s : ℝ ↦ Real.exp (σ * τ) * Real.exp (-ω * (τ - s) - σ * s)) =
          fun s : ℝ ↦ Real.exp (-(ω - σ) * (τ - s)) := by
        ext s; rw [← Real.exp_add]; congr 1; ring
      rw [← intervalIntegral.integral_const_mul, heq3]
      exact integral_exp_decay_le_inv hωσ τ
    have hterm0 : Real.exp (σ * τ) * (R * Real.exp (-ω * τ) *
        ‖modalCoord N (observerError u uHat 0)‖) ≤ R * ‖modalCoord N (observerError u uHat 0)‖ := by
      have hexp_le : Real.exp (-(ω - σ) * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
      have hid0 : Real.exp (σ * τ) * (R * Real.exp (-ω * τ) *
          ‖modalCoord N (observerError u uHat 0)‖) =
          R * Real.exp (-(ω - σ) * τ) * ‖modalCoord N (observerError u uHat 0)‖ := by
        rw [show -(ω - σ) * τ = σ * τ + -ω * τ by ring, Real.exp_add]; ring
      rw [hid0]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hR.le)
        (norm_nonneg _)).trans_eq (by ring)
    have hC1_tau : Real.exp (σ * τ) * (C₁ * (1 / ω)) ≤
        (1 / ω) * Real.exp (max 0 (-r) * T) * Real.exp (σ * t) * noiseSup ξ t := by
      have hexp_mono : Real.exp (σ * τ) ≤ Real.exp (σ * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hσ_pos.le)
      have hprod := mul_le_mul hexp_mono (hξ.noiseSup_mono hτ.1 hτ.2)
        (hξ.noiseSup_nonneg hτ.1) (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left hprod
        (by positivity : 0 ≤ (1 / ω) * Real.exp (max 0 (-r) * T))
      exact (le_of_eq (by dsimp [C₁]; ring)).trans (hm.trans_eq (by ring))
    have hC3_tau : C₃ ≤ maspSmallGainK q c N r σ T * supWeightedLowErr N σ u uHat t :=
      mul_le_mul_of_nonneg_left (supWeightedLowErr_mono hsol σ hτ.1 hτ.2)
        (maspSmallGainK_nonneg q c N r σ hT0)
    have hRL_nn : 0 ≤ R * ‖L‖ := mul_nonneg hR.le (norm_nonneg L)
    have hmul_int : Real.exp (σ * τ) *
          (R * ‖L‖ * ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s)) * |w s - ⟪modalProj N c, u s⟫_ℝ|) ≤
        R * ‖L‖ * (Real.exp (σ * τ) * (C₁ * ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s))) +
          C₂ * (Real.exp (σ * τ) *
            ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s)) +
          C₃ * (Real.exp (σ * τ) *
            ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s) - σ * s))) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (σ * τ)).le) hRL_nn
      exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
    have hsum_parts : Real.exp (σ * τ) * (C₁ * ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s))) +
          C₂ * (Real.exp (σ * τ) *
            ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s) + ksEigenvalue q (N + 1) * s)) +
          C₃ * (Real.exp (σ * τ) *
            ∫ s in (0 : ℝ)..τ, Real.exp (-ω * (τ - s) - σ * s)) ≤
        (1 / ω) * Real.exp (max 0 (-r) * T) * Real.exp (σ * t) * noiseSup ξ t +
          C₂ * (1 / (ω - σ)) +
          (maspSmallGainK q c N r σ T * supWeightedLowErr N σ u uHat t) * (1 / (ω - σ)) :=
      add_le_add (add_le_add
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI1 hC1_nn)
          (Real.exp_pos (σ * τ)).le).trans hC1_tau)
        (mul_le_mul_of_nonneg_left hI2 hC2_nn))
        (mul_le_mul hC3_tau hI3
          (mul_nonneg (Real.exp_pos (σ * τ)).le
            (intervalIntegral.integral_nonneg hτ.1 fun _ _ ↦ (Real.exp_pos _).le))
          (mul_nonneg (maspSmallGainK_nonneg q c N r σ hT0)
            (supWeightedLowErr_nonneg hsol σ ht)))
    have hstep1 : Real.exp (σ * τ) * ‖modalCoord N (observerError u uHat τ)‖ ≤
        R * ‖modalCoord N (observerError u uHat 0)‖ +
          R * ‖L‖ *
            ((1 / ω) * Real.exp (max 0 (-r) * T) * Real.exp (σ * t) * noiseSup ξ t +
              C₂ * (1 / (ω - σ)) +
              (maspSmallGainK q c N r σ T * supWeightedLowErr N σ u uHat t) *
                (1 / (ω - σ))) := by
      have hlow_scaled := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (σ * τ)).le
      have hsum_scaled := mul_le_mul_of_nonneg_left hsum_parts hRL_nn
      linarith
    exact hstep1.trans_eq (by dsimp [B, C₂, θ]; ring)
  have hsup_le := (supWeightedLowErr_le_iff hsol σ ht).mpr hpt_tau
  have hsolve : (1 - θ) * supWeightedLowErr N σ u uHat t ≤ B := by linarith
  have hdiv : supWeightedLowErr N σ u uHat t ≤ (1 - θ)⁻¹ * B := by
    rwa [← le_div_iff₀' h1mθ, div_eq_inv_mul] at hsolve
  exact hdiv.trans_eq (by dsimp [B, θ]; rw [iosNoiseGain_def]; ring)

/-- Closed-loop low-mode `L²` error bound:
`‖G_N e(t)‖ ≤ exp(-σ t) (1 - θ)⁻¹ R ‖G_N e(0)‖ + γ noiseSup ξ t`
`+ exp(-σ t) (1 - θ)⁻¹ ((R ‖L‖ / (ω - σ)) ‖(I - G_N) c‖`
`* exp(max(0, -r - μ_{N + 1}) T) ‖(I - G_N) e(0)‖)`. -/
theorem norm_modalProj_err_le_of_smallGain (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤ R * Real.exp (-ω * s))
    (hT : 0 < T) (hσ_pos : 0 < σ) (hσω : σ < ω) (hσμ : σ ≤ -ksEigenvalue q (N + 1))
    (hsg : σ + maspGainZ R q c N L r * maspIntegralFactor (r - σ) T < ω) {t : ℝ} (ht : 0 ≤ t) :
    ‖modalProj N (observerError u uHat t)‖ ≤
      Real.exp (-σ * t) *
          (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
          ‖modalProj N (observerError u uHat 0)‖ +
        iosNoiseGain R ω q c N L r σ T * noiseSup ξ t +
        Real.exp (-σ * t) *
          (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
          ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
            Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
            ‖(1 - modalProj N) (observerError u uHat 0)‖) := by
  rw [norm_modalProj_eq_norm_modalCoord, norm_modalProj_eq_norm_modalCoord]
  have hsup := supWeightedLowErr_le_of_smallGain hξ htSeq hmax hsol hq hR hω hdecay hT hσ_pos hσω
    hσμ hsg ht
  have hpt := (le_supWeightedLowErr hsol σ ⟨ht, le_rfl⟩).trans hsup
  have hexp_cancel : Real.exp (-σ * t) * Real.exp (σ * t) = 1 := by
    rw [← Real.exp_add, show -σ * t + σ * t = 0 by ring, Real.exp_zero]
  have hid : ‖modalCoord N (observerError u uHat t)‖ =
      Real.exp (-σ * t) * (Real.exp (σ * t) * ‖modalCoord N (observerError u uHat t)‖) := by
    rw [← mul_assoc, hexp_cancel, one_mul]
  rw [hid]
  refine (mul_le_mul_of_nonneg_left hpt (Real.exp_pos (-σ * t)).le).trans_eq ?_
  calc Real.exp (-σ * t) *
        ((1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
            ‖modalCoord N (observerError u uHat 0)‖ +
          iosNoiseGain R ω q c N L r σ T * Real.exp (σ * t) * noiseSup ξ t +
          (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
            ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
              Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
              ‖(1 - modalProj N) (observerError u uHat 0)‖))
      = Real.exp (-σ * t) *
            (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
            ‖modalCoord N (observerError u uHat 0)‖ +
          iosNoiseGain R ω q c N L r σ T * (Real.exp (-σ * t) * Real.exp (σ * t)) * noiseSup ξ t +
          Real.exp (-σ * t) *
            (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
            ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
              Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
              ‖(1 - modalProj N) (observerError u uHat 0)‖) := by ring
    _ = _ := by rw [hexp_cancel, mul_one]

/-- Consolidated low-mode `L²` bound in terms of `iosOvershootM - 1` and `‖e(0)‖`. -/
theorem norm_modalProj_err_le_overshoot_sub_one (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤ R * Real.exp (-ω * s))
    (hT : 0 < T) (hσ_pos : 0 < σ) (hσω : σ < ω) (hσμ : σ ≤ -ksEigenvalue q (N + 1))
    (hsg : σ + maspGainZ R q c N L r * maspIntegralFactor (r - σ) T < ω) {t : ℝ} (ht : 0 ≤ t) :
    ‖modalProj N (observerError u uHat t)‖ ≤
      Real.exp (-σ * t) * (iosOvershootM R ω q c N L r σ T - 1) * ‖observerError u uHat 0‖ +
        iosNoiseGain R ω q c N L r σ T * noiseSup ξ t := by
  have h53 := norm_modalProj_err_le_of_smallGain hξ htSeq hmax hsol hq hR hω hdecay hT hσ_pos hσω
    hσμ hsg ht
  have h1mθ := one_sub_smallGain_ratio_pos hσω hsg
  have hωσ : 0 < ω - σ := sub_pos.mpr hσω
  have hpyth := norm_sq_eq_norm_modalProj_sq_add_norm_sub_modalProj_sq N (observerError u uHat 0)
  have hle_low : ‖modalProj N (observerError u uHat 0)‖ ≤ ‖observerError u uHat 0‖ := by
    nlinarith [norm_nonneg (modalProj N (observerError u uHat 0)),
      norm_nonneg (observerError u uHat 0), sq_nonneg ‖(1 - modalProj N) (observerError u uHat 0)‖]
  have hle_high : ‖(1 - modalProj N) (observerError u uHat 0)‖ ≤ ‖observerError u uHat 0‖ := by
    nlinarith [norm_nonneg ((1 - modalProj N) (observerError u uHat 0)),
      norm_nonneg (observerError u uHat 0), sq_nonneg ‖modalProj N (observerError u uHat 0)‖]
  have h1 := mul_le_mul_of_nonneg_left hle_low (by positivity : 0 ≤ Real.exp (-σ * t) *
    (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R)
  have h2 := mul_le_mul_of_nonneg_left hle_high (by positivity : 0 ≤ Real.exp (-σ * t) *
    (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
    ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
      Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T)))
  have hstep : ‖modalProj N (observerError u uHat t)‖ ≤
      Real.exp (-σ * t) *
          (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ * R *
          ‖observerError u uHat 0‖ +
        iosNoiseGain R ω q c N L r σ T * noiseSup ξ t +
        Real.exp (-σ * t) *
          (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
          ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
            Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T)) *
          ‖observerError u uHat 0‖ := by
    have h2' : Real.exp (-σ * t) *
        (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
        ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
          Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T) *
          ‖(1 - modalProj N) (observerError u uHat 0)‖) ≤
        Real.exp (-σ * t) *
          (1 - maspSmallGainK q c N r σ T * R * ‖L‖ / (ω - σ))⁻¹ *
          ((R * ‖L‖ / (ω - σ)) * ‖(1 - modalProj N) c‖ *
            Real.exp (max 0 (-r - ksEigenvalue q (N + 1)) * T)) *
          ‖observerError u uHat 0‖ := (le_of_eq (by ring)).trans h2
    linarith
  exact hstep.trans_eq (by rw [iosOvershootM_def]; ring)

end SmallGainClosedLoop

end SmallGainEstimates

/-! ### 3. Robust Exponential State Identification and Observer Design Existence -/

section MainIOSTheorem

/-- Robust exponential state identification Property **(P)** for the sampled-data observer with
parameters `(q, c, N, L, r)` at maximum sampling period `T`, exponential decay rate `σ`,
measurement-noise gain `γ`, and initial-error overshoot factor `M`. -/
def SatisfiesObserverIOSProperty (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r T σ γ M : ℝ) : Prop :=
  ∀ ⦃u₀ uHat₀ : H4Unit⦄, u₀ ∈ ksDomainSubmodule → uHat₀ ∈ ksDomainSubmodule →
    ∀ ⦃f : ℝ → L2Unit⦄, ContDiffOn ℝ 1 f (Set.Ici 0) →
    ∀ ⦃ξ : ℝ → ℝ⦄, MemLInftyNonneg ξ →
    ∀ ⦃tSeq : ℕ → ℝ⦄, IsSamplingSchedule tSeq → HasMaxSamplingPeriod tSeq T →
      (∃ u uHat : ℝ → L2Unit, ∃ w : ℝ → ℝ,
        IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w ∧
          ∀ u' uHat' : ℝ → L2Unit, ∀ w' : ℝ → ℝ,
            IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u' uHat' w' →
              Set.EqOn u' u (Set.Ici 0) ∧ Set.EqOn uHat' uHat (Set.Ici 0) ∧
                Set.EqOn w' w (Set.Ici 0)) ∧
      ∀ ⦃u uHat : ℝ → L2Unit⦄ ⦃w : ℝ → ℝ⦄
        (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) ⦃t : ℝ⦄ (ht : 0 ≤ t),
        ‖uHat t - u t‖ ≤ M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t ∧
        ‖deriv2L2 (hsol.obsStateH4 ht) - deriv2L2 (hsol.stateH4 ht)‖ ≤
          (N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
            Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
            γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t ∧
        ‖deriv4L2 (hsol.obsStateH4 ht) - deriv4L2 (hsol.stateH4 ht)‖ ≤
          (N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
            Real.exp (-σ * t) * ‖deriv4L2 (uHat₀ - u₀)‖ +
            γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t

/-- Definitional unfolding of `SatisfiesObserverIOSProperty`. -/
theorem satisfiesObserverIOSProperty_def (q : ℝ) (c : L2Unit) (N : ℕ)
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r T σ γ M : ℝ) :
    SatisfiesObserverIOSProperty q c N L r T σ γ M =
      (∀ ⦃u₀ uHat₀ : H4Unit⦄, u₀ ∈ ksDomainSubmodule → uHat₀ ∈ ksDomainSubmodule →
        ∀ ⦃f : ℝ → L2Unit⦄, ContDiffOn ℝ 1 f (Set.Ici 0) →
        ∀ ⦃ξ : ℝ → ℝ⦄, MemLInftyNonneg ξ →
        ∀ ⦃tSeq : ℕ → ℝ⦄, IsSamplingSchedule tSeq → HasMaxSamplingPeriod tSeq T →
          (∃ u uHat : ℝ → L2Unit, ∃ w : ℝ → ℝ,
            IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w ∧
              ∀ u' uHat' : ℝ → L2Unit, ∀ w' : ℝ → ℝ,
                IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u' uHat' w' →
                  Set.EqOn u' u (Set.Ici 0) ∧ Set.EqOn uHat' uHat (Set.Ici 0) ∧
                    Set.EqOn w' w (Set.Ici 0)) ∧
          ∀ ⦃u uHat : ℝ → L2Unit⦄ ⦃w : ℝ → ℝ⦄
            (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) ⦃t : ℝ⦄
            (ht : 0 ≤ t),
            ‖uHat t - u t‖ ≤ M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t ∧
            ‖deriv2L2 (hsol.obsStateH4 ht) - deriv2L2 (hsol.stateH4 ht)‖ ≤
              (N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
                Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
                γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t ∧
            ‖deriv4L2 (hsol.obsStateH4 ht) - deriv4L2 (hsol.stateH4 ht)‖ ≤
              (N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
                Real.exp (-σ * t) * ‖deriv4L2 (uHat₀ - u₀)‖ +
                γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t) := by rfl

/-- Logical characterization of `SatisfiesObserverIOSProperty`. -/
@[grind =]
theorem satisfiesObserverIOSProperty_iff {q : ℝ} {c : L2Unit} {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r T σ γ M : ℝ} :
    SatisfiesObserverIOSProperty q c N L r T σ γ M ↔
      ∀ ⦃u₀ uHat₀ : H4Unit⦄, u₀ ∈ ksDomainSubmodule → uHat₀ ∈ ksDomainSubmodule →
        ∀ ⦃f : ℝ → L2Unit⦄, ContDiffOn ℝ 1 f (Set.Ici 0) →
        ∀ ⦃ξ : ℝ → ℝ⦄, MemLInftyNonneg ξ →
        ∀ ⦃tSeq : ℕ → ℝ⦄, IsSamplingSchedule tSeq → HasMaxSamplingPeriod tSeq T →
          (∃ u uHat : ℝ → L2Unit, ∃ w : ℝ → ℝ,
            IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w ∧
              ∀ u' uHat' : ℝ → L2Unit, ∀ w' : ℝ → ℝ,
                IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u' uHat' w' →
                  Set.EqOn u' u (Set.Ici 0) ∧ Set.EqOn uHat' uHat (Set.Ici 0) ∧
                    Set.EqOn w' w (Set.Ici 0)) ∧
          ∀ ⦃u uHat : ℝ → L2Unit⦄ ⦃w : ℝ → ℝ⦄
            (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) ⦃t : ℝ⦄
            (ht : 0 ≤ t),
            ‖uHat t - u t‖ ≤ M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t ∧
            ‖deriv2L2 (hsol.obsStateH4 ht) - deriv2L2 (hsol.stateH4 ht)‖ ≤
              (N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
                Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
                γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t ∧
            ‖deriv4L2 (hsol.obsStateH4 ht) - deriv4L2 (hsol.stateH4 ht)‖ ≤
              (N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
                Real.exp (-σ * t) * ‖deriv4L2 (uHat₀ - u₀)‖ +
                γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t := by rfl

private lemma norm_le_add_modalProj (N : ℕ) (v : L2Unit) :
    ‖v‖ ≤ ‖modalProj N v‖ + ‖(1 - modalProj N) v‖ := by
  have h := norm_sq_eq_norm_modalProj_sq_add_norm_sub_modalProj_sq N v
  nlinarith [norm_nonneg v, norm_nonneg (modalProj N v), norm_nonneg ((1 - modalProj N) v),
    mul_nonneg (norm_nonneg (modalProj N v)) (norm_nonneg ((1 - modalProj N) v))]

private lemma norm_sub_modalProj_le_self (N : ℕ) (v : L2Unit) :
    ‖(1 - modalProj N) v‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_norm_modalProj_sq_add_norm_sub_modalProj_sq N v
  nlinarith [norm_nonneg v, norm_nonneg ((1 - modalProj N) v), sq_nonneg ‖modalProj N v‖]

/-- Exponential input-to-output-to-state stability of the sampled-data observer under the direct
high-mode stability hypothesis `q < (N + 1)² π²`, exponential closed-loop decay of `A_N + L C_N`,
and the small-gain sampling bound `maspConditionLHS R q c N L r T < ω`. -/
theorem sampledData_observer_exponential_ios_of_highModeDecay {q : ℝ} {c : L2Unit} {N : ℕ}
    (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ) {R ω T : ℝ}
    (hq : q < ((N : ℝ) + 1) ^ 2 * Real.pi ^ 2) (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
        R * Real.exp (-ω * t))
    (hT : 0 < T) (hmasp : maspConditionLHS R q c N L r T < ω) :
    ∃ σ > 0, ∃ γ > 0, ∃ M ≥ 1, SatisfiesObserverIOSProperty q c N L r T σ γ M := by
  rw [maspConditionLHS_def] at hmasp
  obtain ⟨σ, hσ_pos, hσω, hσμ, hsg⟩ := exists_decay_rate_of_masp hω hmasp hq
  let γ := iosNoiseGain R ω q c N L r σ T
  let M := iosOvershootM R ω q c N L r σ T
  refine ⟨σ, hσ_pos, γ, iosNoiseGain_pos hR hω hdecay hσω hsg, M,
    (one_lt_iosOvershootM hR hσω hsg).le, ?_⟩
  rw [satisfiesObserverIOSProperty_iff]
  intro u₀ uHat₀ hu₀ huHat₀ f hf ξ hξ tSeq htSeq hmax
  refine ⟨exists_unique_sampledDataSolution q c N L r hu₀ huHat₀ hf ξ htSeq, ?_⟩
  intro u uHat w hsol t ht
  have he0 : observerError u uHat 0 = valL2 (uHat₀ - u₀) := hsol.observerError_zero
  have hexp_μ : Real.exp (ksEigenvalue q (N + 1) * t) ≤ Real.exp (-σ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hlow := norm_modalProj_err_le_overshoot_sub_one hξ htSeq hmax hsol hq hR hω hdecay hT
    hσ_pos hσω hσμ hsg ht
  rw [he0] at hlow
  let eH4 : H4Unit := hsol.obsStateH4 ht - hsol.stateH4 ht
  have heH4_mem : eH4 ∈ ksDomainSubmodule :=
    ksDomainSubmodule.sub_mem (hsol.obsStateH4_mem ht) (hsol.stateH4_mem ht)
  have heH4_val : valL2 eH4 = observerError u uHat t := by
    dsimp [eH4]; rw [map_sub, hsol.valL2_obsStateH4, hsol.valL2_stateH4, observerError_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hhigh : ‖(1 - modalProj N) (observerError u uHat t)‖ ≤
        Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ := by
      have h1 := norm_sub_modalProj_err_le htSeq hsol hq ht
      rw [he0] at h1
      exact h1.trans (mul_le_mul hexp_μ (norm_sub_modalProj_le_self N _)
        (norm_nonneg _) (Real.exp_pos _).le)
    calc ‖uHat t - u t‖
        = ‖observerError u uHat t‖ := by rw [observerError_apply]
      _ ≤ ‖modalProj N (observerError u uHat t)‖ +
            ‖(1 - modalProj N) (observerError u uHat t)‖ := norm_le_add_modalProj N _
      _ ≤ (Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t) +
            Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ := add_le_add hlow hhigh
      _ = M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t := by ring
  · rw [← map_sub deriv2L2]; change ‖deriv2L2 eH4‖ ≤ _
    have hlow2 : ‖modalProj N (deriv2L2 eH4)‖ ≤ (N : ℝ) ^ 2 * Real.pi ^ 2 *
        (Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t) := by
      have hinv := norm_modalProj_deriv2L2_le heH4_mem N; rw [heH4_val] at hinv
      exact hinv.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
    have hhigh2 := (norm_sub_modalProj_deriv2L2_err_le hu₀ huHat₀ htSeq hsol hq ht heH4_mem
      heH4_val).trans (mul_le_mul hexp_μ (norm_sub_modalProj_le_self N _) (norm_nonneg _)
      (Real.exp_pos _).le)
    exact ((norm_le_add_modalProj N _).trans (add_le_add hlow2 hhigh2)).trans_eq (by ring)
  · rw [← map_sub deriv4L2]; change ‖deriv4L2 eH4‖ ≤ _
    have hlow4 : ‖modalProj N (deriv4L2 eH4)‖ ≤ (N : ℝ) ^ 4 * Real.pi ^ 4 *
        (Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t) := by
      have hinv := norm_modalProj_deriv4L2_le heH4_mem N; rw [heH4_val] at hinv
      exact hinv.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
    have hhigh4 := (norm_sub_modalProj_deriv4L2_err_le hu₀ huHat₀ htSeq hsol hq ht heH4_mem
      heH4_val).trans (mul_le_mul hexp_μ (norm_sub_modalProj_le_self N _) (norm_nonneg _)
      (Real.exp_pos _).le)
    exact ((norm_le_add_modalProj N _).trans (add_le_add hlow4 hhigh4)).trans_eq (by ring)

/-- Robust exponential state identification for the sampled-data Kuramoto–Sivashinsky observer
under Assumption (B), exponential decay of the closed-loop mode matrix `A_N + L C_N`, and the
small-gain sampling-period inequality `maspConditionLHS R q c N L r T < ω`. -/
theorem sampledData_observer_exponential_ios {q : ℝ} {c : L2Unit} {N : ℕ}
    (hB : SatisfiesAssumptionB q c N) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ)
    {R ω T : ℝ} (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
        R * Real.exp (-ω * t))
    (hT : 0 < T) (hmasp : maspConditionLHS R q c N L r T < ω) :
    ∃ σ > 0, ∃ γ > 0, ∃ M ≥ 1, SatisfiesObserverIOSProperty q c N L r T σ γ M :=
  sampledData_observer_exponential_ios_of_highModeDecay L r (satisfiesAssumptionB_iff.mp hB).2.1
    hR hω hdecay hT hmasp

/-- Robust exponential state identification when `0 < maspGainZ R q c N L r` and the maximum
sampling period lies in the closed-form MASP interval `(0, T_max(ω, Z, r))`. -/
theorem sampledData_observer_exponential_ios_of_lt_maspThreshold {q : ℝ} {c : L2Unit} {N : ℕ}
    (hB : SatisfiesAssumptionB q c N) (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (r : ℝ)
    {R ω T : ℝ} (hR : 0 < R) (hω : 0 < ω)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
        R * Real.exp (-ω * t))
    (hZ : 0 < maspGainZ R q c N L r)
    (hT : T ∈ Set.Ioo 0 (maspThreshold ω (maspGainZ R q c N L r) r)) :
    ∃ σ > 0, ∃ γ > 0, ∃ M ≥ 1, SatisfiesObserverIOSProperty q c N L r T σ γ M :=
  sampledData_observer_exponential_ios hB L r hR hω hdecay hT.1
    (by rw [maspConditionLHS_def, masp_lt_iff_lt_maspThreshold hω hZ]; exact hT.2)

/-- Complete observer-design existence under `SatisfiesAssumptionB q c N`: there exist a column
gain `L` and constants `R > 0`, `ω > 0` satisfying `SatisfiesAssumptionA q c N L`, exponential
closed-loop decay, and Property **(P)** for every tuning parameter `r` and sampling period `T > 0`
satisfying `maspConditionLHS R q c N L r T < ω`. -/
theorem SatisfiesAssumptionB.exists_observer_design {q : ℝ} {c : L2Unit} {N : ℕ}
    (hB : SatisfiesAssumptionB q c N) :
    ∃ (L : Matrix (Fin (N + 1)) (Fin 1) ℝ) (R ω : ℝ),
      0 < R ∧ 0 < ω ∧ SatisfiesAssumptionA q c N L ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp (t • (ksModeMatrix q N + L * ksOutputMatrix c N))‖ ≤
            R * Real.exp (-ω * t)) ∧
        ∀ (r : ℝ) {T : ℝ}, 0 < T → maspConditionLHS R q c N L r T < ω →
          ∃ σ > 0, ∃ γ > 0, ∃ M ≥ 1, SatisfiesObserverIOSProperty q c N L r T σ γ M := by
  obtain ⟨L, hA⟩ := hB.exists_satisfiesAssumptionA
  obtain ⟨R, ω, hR, hω, hdecay⟩ := (satisfiesAssumptionA_iff.mp hA).2.2.exists_l2_opNorm_exp_smul_le
  exact ⟨L, R, ω, hR, hω, hA, hdecay, fun r T hT hmasp ↦
    sampledData_observer_exponential_ios hB L r hR hω hdecay hT hmasp⟩

end MainIOSTheorem

/-! ### 4. Spatial Sobolev / Sup-Norm Corollaries and Noise-Free Convergence -/

section SpatialNormAndNoiseFreeCorollaries

/-- Subadditive `H⁴((0, 1))` graph-norm bound by the sum of `L²` norms up to fourth order. -/
theorem norm_h4Unit_le_sum (u : H4Unit) :
    ‖u‖ ≤ ‖valL2 u‖ + ‖deriv1L2 u‖ + ‖deriv2L2 u‖ + ‖deriv3L2 u‖ + ‖deriv4L2 u‖ := by
  have hsq := norm_sq_h4Unit_eq u
  have h0 := norm_nonneg (valL2 u); have h1 := norm_nonneg (deriv1L2 u)
  have h2 := norm_nonneg (deriv2L2 u); have h3 := norm_nonneg (deriv3L2 u)
  have h4 := norm_nonneg (deriv4L2 u)
  have hle : ‖u‖ ^ 2 ≤
      (‖valL2 u‖ + ‖deriv1L2 u‖ + ‖deriv2L2 u‖ + ‖deriv3L2 u‖ + ‖deriv4L2 u‖) ^ 2 := by
    rw [hsq]
    nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4,
      mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4,
      mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4]
  nlinarith [norm_nonneg u]

/-- Component norm bounds `‖valL2 u‖ ≤ ‖u‖`, `‖deriv2L2 u‖ ≤ ‖u‖`, `‖deriv4L2 u‖ ≤ ‖u‖` on
`H⁴((0, 1))`. -/
theorem norm_components_le_h4Unit (u : H4Unit) :
    ‖valL2 u‖ ≤ ‖u‖ ∧ ‖deriv2L2 u‖ ≤ ‖u‖ ∧ ‖deriv4L2 u‖ ≤ ‖u‖ := by
  have hsq := norm_sq_h4Unit_eq u
  exact ⟨by nlinarith [norm_nonneg u, norm_nonneg (valL2 u), sq_nonneg ‖deriv1L2 u‖,
      sq_nonneg ‖deriv2L2 u‖, sq_nonneg ‖deriv3L2 u‖, sq_nonneg ‖deriv4L2 u‖],
    by nlinarith [norm_nonneg u, norm_nonneg (deriv2L2 u), sq_nonneg ‖valL2 u‖,
      sq_nonneg ‖deriv1L2 u‖, sq_nonneg ‖deriv3L2 u‖, sq_nonneg ‖deriv4L2 u‖],
    by nlinarith [norm_nonneg u, norm_nonneg (deriv4L2 u), sq_nonneg ‖valL2 u‖,
      sq_nonneg ‖deriv1L2 u‖, sq_nonneg ‖deriv2L2 u‖, sq_nonneg ‖deriv3L2 u‖]⟩

/-- One-dimensional Sobolev / Agmon `C([0, 1], ℝ)` sup-norm bound:
`‖rep0L u‖ ≤ 2 * (‖valL2 u‖ + ‖deriv1L2 u‖)` for every `u ∈ H⁴((0, 1))`. -/
theorem norm_rep0L_le_two_mul_add (u : H4Unit) :
    ‖rep0L u‖ ≤ 2 * (‖valL2 u‖ + ‖deriv1L2 u‖) := by
  rw [rep0L_apply]
  have hrep := TauCeti.W1p.norm_intervalRepresentativeL_le zero_lt_one (TauCeti.Wkp.firstOrderL 3 u)
  have hconst : (((1 - (0 : ℝ))⁻¹ + 1) *
      (ENNReal.ofReal (1 - 0) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal) = 2 := by norm_num
  rw [hconst] at hrep
  have hw1p := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (TauCeti.Wkp.firstOrderL 3 u)
  rw [value_firstOrder3_eq_valL2, gradient_firstOrder3_eq_deriv1L2] at hw1p; linarith

section ObserverSpatialCorollaries

variable {q : ℝ} {c : L2Unit} {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin 1) ℝ} {r T σ γ M : ℝ}
  {u₀ uHat₀ : H4Unit} {f : ℝ → L2Unit} {ξ : ℝ → ℝ} {tSeq : ℕ → ℝ}
  {u uHat : ℝ → L2Unit} {w : ℝ → ℝ}

/-- First-derivative `L²` IOS estimate along a sampled-data solution under Property **(P)** (sharp
`1 / π` Wirtinger constant). -/
theorem SatisfiesObserverIOSProperty.deriv1L2_err_le_inv_pi
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv1L2 (hsol.obsStateH4 ht) - deriv1L2 (hsol.stateH4 ht)‖ ≤
      (1 / Real.pi) *
        ((N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
          Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
          γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t) := by
  have hd2 := ((satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf hξ htSeq hmax).2 hsol ht).2.1
  have he_mem := ksDomainSubmodule.sub_mem (hsol.obsStateH4_mem ht) (hsol.stateH4_mem ht)
  rw [← map_sub deriv1L2]; refine (norm_deriv1L2_le_inv_pi_mul_norm_deriv2L2 he_mem).trans ?_
  rw [map_sub deriv2L2]; exact mul_le_mul_of_nonneg_left hd2 (by positivity)

/-- First-derivative `L²` IOS estimate with the conservative `π²` Wirtinger factor. -/
theorem SatisfiesObserverIOSProperty.deriv1L2_err_le
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv1L2 (hsol.obsStateH4 ht) - deriv1L2 (hsol.stateH4 ht)‖ ≤
      Real.pi ^ 2 *
        ((N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
          Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
          γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t) := by
  have hd2 := ((satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf hξ htSeq hmax).2 hsol ht).2.1
  have he_mem := ksDomainSubmodule.sub_mem (hsol.obsStateH4_mem ht) (hsol.stateH4_mem ht)
  rw [← map_sub deriv1L2]; refine (norm_deriv1L2_le_pi_sq_mul_norm_deriv2L2 he_mem).trans ?_
  rw [map_sub deriv2L2]; exact mul_le_mul_of_nonneg_left hd2 (by positivity)

/-- Third-derivative `L²` IOS estimate along a sampled-data solution under Property **(P)** (sharp
`1 / π` Wirtinger constant). -/
theorem SatisfiesObserverIOSProperty.deriv3L2_err_le_inv_pi
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv3L2 (hsol.obsStateH4 ht) - deriv3L2 (hsol.stateH4 ht)‖ ≤
      (1 / Real.pi) *
        ((N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
          Real.exp (-σ * t) * ‖deriv4L2 (uHat₀ - u₀)‖ +
          γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t) := by
  have hd4 := ((satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf hξ htSeq hmax).2 hsol ht).2.2
  have he_mem := ksDomainSubmodule.sub_mem (hsol.obsStateH4_mem ht) (hsol.stateH4_mem ht)
  rw [← map_sub deriv3L2]; refine (norm_deriv3L2_le_inv_pi_mul_norm_deriv4L2 he_mem).trans ?_
  rw [map_sub deriv4L2]; exact mul_le_mul_of_nonneg_left hd4 (by positivity)

/-- Third-derivative `L²` IOS estimate with the conservative `π²` Wirtinger factor. -/
theorem SatisfiesObserverIOSProperty.deriv3L2_err_le
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w) {t : ℝ} (ht : 0 ≤ t) :
    ‖deriv3L2 (hsol.obsStateH4 ht) - deriv3L2 (hsol.stateH4 ht)‖ ≤
      Real.pi ^ 2 *
        ((N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
          Real.exp (-σ * t) * ‖deriv4L2 (uHat₀ - u₀)‖ +
          γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t) := by
  have hd4 := ((satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf hξ htSeq hmax).2 hsol ht).2.2
  have he_mem := ksDomainSubmodule.sub_mem (hsol.obsStateH4_mem ht) (hsol.stateH4_mem ht)
  rw [← map_sub deriv3L2]; refine (norm_deriv3L2_le_pi_sq_mul_norm_deriv4L2 he_mem).trans ?_
  rw [map_sub deriv4L2]; exact mul_le_mul_of_nonneg_left hd4 (by positivity)

/-- Full `H⁴((0, 1))` Sobolev graph-norm IOS bound on `hsol.obsStateH4 ht - hsol.stateH4 ht`. -/
theorem SatisfiesObserverIOSProperty.h4_err_le (hM : 1 ≤ M)
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖hsol.obsStateH4 ht - hsol.stateH4 ht‖ ≤
      (M + 2 * (1 + 1 / Real.pi) +
          (1 + 1 / Real.pi) *
            ((N : ℝ) ^ 2 * Real.pi ^ 2 + (N : ℝ) ^ 4 * Real.pi ^ 4) * (M - 1)) *
        Real.exp (-σ * t) * ‖uHat₀ - u₀‖ +
      γ * (1 + (1 + 1 / Real.pi) * ((N : ℝ) ^ 2 * Real.pi ^ 2 + (N : ℝ) ^ 4 * Real.pi ^ 4)) *
        noiseSup ξ t := by
  obtain ⟨hd0, hd2, hd4⟩ :=
    (satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf hξ htSeq hmax).2 hsol ht
  have hd1 := hP.deriv1L2_err_le_inv_pi hu₀ huHat₀ hf hξ htSeq hmax hsol ht
  have hd3 := hP.deriv3L2_err_le_inv_pi hu₀ huHat₀ hf hξ htSeq hmax hsol ht
  obtain ⟨hc0, hc2, hc4⟩ := norm_components_le_h4Unit (uHat₀ - u₀)
  have hsum := norm_h4Unit_le_sum (hsol.obsStateH4 ht - hsol.stateH4 ht)
  rw [map_sub, map_sub, map_sub, map_sub, map_sub, hsol.valL2_obsStateH4, hsol.valL2_stateH4]
    at hsum
  have hexp : 0 ≤ Real.exp (-σ * t) := (Real.exp_pos _).le
  have hpi : 0 ≤ 1 / Real.pi := by positivity
  have hN2 : 0 ≤ (N : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
  have hN4 : 0 ≤ (N : ℝ) ^ 4 * Real.pi ^ 4 := by positivity
  have hM1 : 0 ≤ M - 1 := sub_nonneg.mpr hM
  have hb0 := mul_le_mul_of_nonneg_left hc0 (mul_nonneg (by linarith : 0 ≤ M) hexp)
  have hb2a := mul_le_mul_of_nonneg_left hc0 (mul_nonneg (mul_nonneg hN2 hexp) hM1)
  have hb2b := mul_le_mul_of_nonneg_left hc2 hexp
  have hb4a := mul_le_mul_of_nonneg_left hc0 (mul_nonneg (mul_nonneg hN4 hexp) hM1)
  have hb4b := mul_le_mul_of_nonneg_left hc4 hexp
  have hd1' : ‖deriv1L2 (hsol.obsStateH4 ht) - deriv1L2 (hsol.stateH4 ht)‖ ≤ (1 / Real.pi) *
      ((N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖uHat₀ - u₀‖ +
        Real.exp (-σ * t) * ‖uHat₀ - u₀‖ + γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t) :=
    hd1.trans (mul_le_mul_of_nonneg_left (by linarith) hpi)
  have hd3' : ‖deriv3L2 (hsol.obsStateH4 ht) - deriv3L2 (hsol.stateH4 ht)‖ ≤ (1 / Real.pi) *
      ((N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖uHat₀ - u₀‖ +
        Real.exp (-σ * t) * ‖uHat₀ - u₀‖ + γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t) :=
    hd3.trans (mul_le_mul_of_nonneg_left (by linarith) hpi)
  let E2 := (N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖uHat₀ - u₀‖ +
    Real.exp (-σ * t) * ‖uHat₀ - u₀‖ + γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t
  let E4 := (N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖uHat₀ - u₀‖ +
    Real.exp (-σ * t) * ‖uHat₀ - u₀‖ + γ * (N : ℝ) ^ 4 * Real.pi ^ 4 * noiseSup ξ t
  have htotal : ‖hsol.obsStateH4 ht - hsol.stateH4 ht‖ ≤
      (M * Real.exp (-σ * t) * ‖uHat₀ - u₀‖ + γ * noiseSup ξ t) +
        (1 / Real.pi) * E2 + E2 + (1 / Real.pi) * E4 + E4 := by dsimp [E2, E4]; linarith
  exact htotal.trans_eq (by dsimp [E2, E4]; ring)

/-- Spatial `C([0, 1], ℝ)` sup-norm IOS bound on the continuous state representatives
`rep0L (hsol.obsStateH4 ht) - rep0L (hsol.stateH4 ht)`. -/
theorem SatisfiesObserverIOSProperty.sup_err_le
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0)) (hξ : MemLInftyNonneg ξ)
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f ξ tSeq u uHat w)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖rep0L (hsol.obsStateH4 ht) - rep0L (hsol.stateH4 ht)‖ ≤
      2 * ((M + (1 / Real.pi) * (N : ℝ) ^ 2 * Real.pi ^ 2 * (M - 1)) *
          Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ +
        (1 / Real.pi) * Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
        γ * (1 + (1 / Real.pi) * (N : ℝ) ^ 2 * Real.pi ^ 2) * noiseSup ξ t) := by
  have hd0 := ((satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf hξ htSeq hmax).2 hsol ht).1
  have hd1 := hP.deriv1L2_err_le_inv_pi hu₀ huHat₀ hf hξ htSeq hmax hsol ht
  have hrep := norm_rep0L_le_two_mul_add (hsol.obsStateH4 ht - hsol.stateH4 ht)
  rw [map_sub rep0L, map_sub valL2, map_sub deriv1L2, hsol.valL2_obsStateH4,
    hsol.valL2_stateH4] at hrep
  have hstep : ‖rep0L (hsol.obsStateH4 ht) - rep0L (hsol.stateH4 ht)‖ ≤
      2 * ((M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ + γ * noiseSup ξ t) +
        (1 / Real.pi) *
          ((N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
            Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ +
            γ * (N : ℝ) ^ 2 * Real.pi ^ 2 * noiseSup ξ t)) := by linarith
  exact hstep.trans_eq (by ring)

/-- Identically zero measurement noise satisfies `MemLInftyNonneg`. -/
theorem memLInftyNonneg_zero : MemLInftyNonneg (0 : ℝ → ℝ) :=
  memLInftyNonneg_iff.mpr ⟨measurable_const,
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 0)).subset
      (by rintro _ ⟨_, _, rfl⟩; simp)⟩

/-- For identically zero measurement noise and `0 ≤ t`, `noiseSup 0 t = 0`. -/
theorem noiseSup_zero_fun {t : ℝ} (ht : 0 ≤ t) : noiseSup (0 : ℝ → ℝ) t = 0 :=
  le_antisymm ((memLInftyNonneg_zero.noiseSup_le_iff ht).mpr fun _ _ ↦ by simp)
    (memLInftyNonneg_zero.noiseSup_nonneg ht)

/-- Noise-free (`ξ = 0`) pure exponential decay estimates in `L²`, `∂_x²`, `∂_x⁴`, `H⁴`, and
`C([0, 1], ℝ)` along with asymptotic convergence `û(t) - u(t) → 0` as `t → ∞`. -/
theorem SatisfiesObserverIOSProperty.tendsto_err_zero_of_noise_zero (hσ : 0 < σ) (hM : 1 ≤ M)
    (hP : SatisfiesObserverIOSProperty q c N L r T σ γ M)
    (hu₀ : u₀ ∈ ksDomainSubmodule) (huHat₀ : uHat₀ ∈ ksDomainSubmodule)
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0))
    (htSeq : IsSamplingSchedule tSeq) (hmax : HasMaxSamplingPeriod tSeq T)
    (hsol : IsSampledDataSolution q c N L r u₀ uHat₀ f (0 : ℝ → ℝ) tSeq u uHat w) :
    (∀ {t : ℝ} (ht : 0 ≤ t),
      ‖uHat t - u t‖ ≤ M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ ∧
      ‖deriv2L2 (hsol.obsStateH4 ht) - deriv2L2 (hsol.stateH4 ht)‖ ≤
        (N : ℝ) ^ 2 * Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
          Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖ ∧
      ‖deriv4L2 (hsol.obsStateH4 ht) - deriv4L2 (hsol.stateH4 ht)‖ ≤
        (N : ℝ) ^ 4 * Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 (uHat₀ - u₀)‖ +
          Real.exp (-σ * t) * ‖deriv4L2 (uHat₀ - u₀)‖ ∧
      ‖hsol.obsStateH4 ht - hsol.stateH4 ht‖ ≤
        (M + 2 * (1 + 1 / Real.pi) +
          (1 + 1 / Real.pi) *
            ((N : ℝ) ^ 2 * Real.pi ^ 2 + (N : ℝ) ^ 4 * Real.pi ^ 4) * (M - 1)) *
          Real.exp (-σ * t) * ‖uHat₀ - u₀‖ ∧
      ‖rep0L (hsol.obsStateH4 ht) - rep0L (hsol.stateH4 ht)‖ ≤
        2 * ((M + (1 / Real.pi) * (N : ℝ) ^ 2 * Real.pi ^ 2 * (M - 1)) *
            Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ +
          (1 / Real.pi) * Real.exp (-σ * t) * ‖deriv2L2 (uHat₀ - u₀)‖)) ∧
    Filter.Tendsto (fun t ↦ ‖uHat t - u t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t ↦ uHat t - u t) Filter.atTop (nhds 0) := by
  have hl2 : ∀ {t : ℝ}, 0 ≤ t → ‖uHat t - u t‖ ≤ M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖ := by
    intro t ht
    have h1 := ((satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf memLInftyNonneg_zero htSeq
      hmax).2 hsol ht).1
    rw [noiseSup_zero_fun ht] at h1; linarith
  have htend_exp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-σ * t)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ -σ * t) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]; intro b; rw [Filter.eventually_atTop]
      refine ⟨(-b) / σ, fun t ht ↦ ?_⟩
      have hmul := mul_le_mul_of_nonneg_left ht hσ.le
      have hcancel : σ * (-b / σ) = -b := mul_div_cancel₀ (-b) hσ.ne'
      linarith
    exact Real.tendsto_exp_atBot.comp hlin
  have htend_rhs : Filter.Tendsto
      (fun t : ℝ ↦ M * Real.exp (-σ * t) * ‖valL2 (uHat₀ - u₀)‖) Filter.atTop (nhds 0) := by
    simpa using (htend_exp.const_mul M).mul_const ‖valL2 (uHat₀ - u₀)‖
  have htend_norm : Filter.Tendsto (fun t ↦ ‖uHat t - u t‖) Filter.atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun _ ht ↦ hl2 ht) htend_rhs
  refine ⟨fun {t} ht ↦ ?_, htend_norm, tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm⟩
  obtain ⟨_, h2, h4⟩ :=
    (satisfiesObserverIOSProperty_iff.mp hP hu₀ huHat₀ hf memLInftyNonneg_zero htSeq hmax).2 hsol ht
  have hh4 := hP.h4_err_le hM hu₀ huHat₀ hf memLInftyNonneg_zero htSeq hmax hsol ht
  have hsup := hP.sup_err_le hu₀ huHat₀ hf memLInftyNonneg_zero htSeq hmax hsol ht
  rw [noiseSup_zero_fun ht] at h2 h4 hh4 hsup
  exact ⟨hl2 ht, by linarith, by linarith, by linarith, by linarith⟩

end ObserverSpatialCorollaries

end SpatialNormAndNoiseFreeCorollaries

/-! ### 5. End-to-End Intended-Domain Non-Vacuity on the Benchmark `N = 1` Observer -/

section Example1NonVacuity

/-- Strict positivity of the benchmark overshoot constant `example1R > 0`. -/
theorem example1R_pos : 0 < example1R := by
  rw [example1R_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Verification of the small-gain sampling inequality `maspConditionLHS < 1` on the benchmark
`N = 1` observer at `r = -1 / 5` and `T = 16 / 1000`. -/
theorem maspConditionLHS_example1_lt_one :
    maspConditionLHS example1R example1Q example1Kernel 1 example1Gain (-1 / 5) (16 / 1000) <
      1 := by
  rw [maspConditionLHS_def,
    masp_lt_iff_lt_maspThreshold zero_lt_one (maspGainZ_example1_pos (-1 / 5)),
    maspThreshold_example1_eq]
  exact example1MASP_neg_one_fifth_bounds.1

/-- Non-degenerate initial plant state `u₀ = φ_1 + φ_2 ∈ X` exciting both low (`n = 1`) and high
(`n = 2`) spatial modes. -/
def example1InitState : H4Unit := cosineModeH4 1 + cosineModeH4 2

/-- Definitional unfolding of `example1InitState`. -/
theorem example1InitState_def : example1InitState = cosineModeH4 1 + cosineModeH4 2 := by rfl

/-- Membership `example1InitState ∈ ksDomainSubmodule`. -/
theorem example1InitState_mem : example1InitState ∈ ksDomainSubmodule :=
  ksDomainSubmodule.add_mem (cosineModeH4_mem_ksDomainSubmodule 1)
    (cosineModeH4_mem_ksDomainSubmodule 2)

/-- Non-vanishing of `valL2 example1InitState` and `example1InitState` in `L²` and `H⁴`. -/
theorem valL2_example1InitState_ne_zero :
    valL2 example1InitState ≠ 0 ∧ example1InitState ≠ 0 := by
  have hval : valL2 example1InitState ≠ 0 := by
    intro h0
    have hinner : ⟪cosineBasis 1, valL2 example1InitState⟫_ℝ = 1 := by
      rw [example1InitState_def, map_add, valL2_cosineModeH4, valL2_cosineModeH4, inner_add_right,
        orthonormal_iff_ite.mp cosineBasis.orthonormal 1 1,
        orthonormal_iff_ite.mp cosineBasis.orthonormal 1 2]
      norm_num
    rw [h0, inner_zero_right] at hinner; norm_num at hinner
  exact ⟨hval, fun hu ↦ hval (by rw [hu, map_zero])⟩

/-- Smooth time-varying spatial forcing `f(t) = sin(t) φ_0` in `C¹([0, ∞); L²((0, 1)))`. -/
def example1Forcing (t : ℝ) : L2Unit := Real.sin t • cosineBasis 0

/-- Definitional unfolding of `example1Forcing`. -/
theorem example1Forcing_def (t : ℝ) : example1Forcing t = Real.sin t • cosineBasis 0 := by rfl

/-- `C¹` regularity of `example1Forcing` on `[0, ∞)`. -/
theorem contDiffOn_example1Forcing : ContDiffOn ℝ 1 example1Forcing (Set.Ici 0) :=
  Real.contDiff_sin.contDiffOn.smul contDiffOn_const

/-- Non-zero bounded measurement noise `ξ(t) = (1 / 10) cos(t)`. -/
def example1Noise (t : ℝ) : ℝ := (1 / 10 : ℝ) * Real.cos t

/-- Definitional unfolding of `example1Noise`. -/
theorem example1Noise_def (t : ℝ) : example1Noise t = (1 / 10 : ℝ) * Real.cos t := by rfl

/-- Bounded measurability and non-degeneracy of `example1Noise`. -/
theorem memLInftyNonneg_example1Noise :
    MemLInftyNonneg example1Noise ∧ example1Noise 0 ≠ 0 := by
  refine ⟨memLInftyNonneg_iff.mpr ⟨(continuous_const.mul Real.continuous_cos).measurable, ?_⟩, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1 / 10)).subset ?_
    rintro _ ⟨t, _, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, example1Noise_def, abs_mul,
      show |(1 / 10 : ℝ)| = 1 / 10 by norm_num]
    linarith [Real.abs_cos_le_one t]
  · rw [example1Noise_def, Real.cos_zero]; norm_num

/-- Uniform sampling schedule `t_j = 0.016 * j` at period `T = 16 / 1000`. -/
def example1Schedule (j : ℕ) : ℝ := (16 / 1000 : ℝ) * (j : ℝ)

/-- Definitional unfolding of `example1Schedule`. -/
theorem example1Schedule_def (j : ℕ) : example1Schedule j = (16 / 1000 : ℝ) * (j : ℝ) := by rfl

/-- `example1Schedule` is a strictly increasing divergent sampling schedule with maximum period
`16 / 1000`. -/
theorem isSamplingSchedule_example1Schedule :
    IsSamplingSchedule example1Schedule ∧ HasMaxSamplingPeriod example1Schedule (16 / 1000) := by
  refine ⟨isSamplingSchedule_iff.mpr ⟨by simp [example1Schedule_def], ?_, ?_⟩,
    hasMaxSamplingPeriod_iff.mpr fun j ↦ ?_⟩
  · intro i m him; simp only [example1Schedule_def]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr him) (by norm_num)
  · rw [Filter.tendsto_atTop]; intro B
    obtain ⟨n, hn⟩ := exists_nat_ge (B * (1000 / 16))
    rw [Filter.eventually_atTop]
    refine ⟨n, fun j hj ↦ ?_⟩
    have hjR : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    rw [example1Schedule_def]; linarith
  · simp only [example1Schedule_def, Nat.cast_add, Nat.cast_one]; linarith

/-- End-to-end joint intended-domain non-vacuity theorem instantiating
`sampledData_observer_exponential_ios` and Property **(P)** on the benchmark `N = 1` PDE observer
with non-local kernel `c(x) = x`, predictor parameter `r = -1 / 5`, sampling period `T = 16 / 1000`,
non-zero initial error `u₀ = φ_1 + φ_2 ≠ 0`, `C¹` forcing `f(t) = sin(t) φ_0`, and non-zero bounded
measurement noise `ξ(t) = (1 / 10) cos(t)`. -/
theorem example1_joint_nonvacuity :
    SatisfiesAssumptionB example1Q example1Kernel 1 ∧
      maspConditionLHS example1R example1Q example1Kernel 1 example1Gain (-1 / 5) (16 / 1000) < 1 ∧
      ∃ σ > 0, ∃ γ > 0, ∃ M ≥ 1,
        SatisfiesObserverIOSProperty example1Q example1Kernel 1 example1Gain (-1 / 5)
          (16 / 1000) σ γ M ∧
        ∃ u uHat : ℝ → L2Unit, ∃ w : ℝ → ℝ,
          ∃ (hsol : IsSampledDataSolution example1Q example1Kernel 1 example1Gain (-1 / 5)
              example1InitState 0 example1Forcing example1Noise example1Schedule u uHat w),
            (∀ u' uHat' : ℝ → L2Unit, ∀ w' : ℝ → ℝ,
              IsSampledDataSolution example1Q example1Kernel 1 example1Gain (-1 / 5)
                example1InitState 0 example1Forcing example1Noise example1Schedule u' uHat' w' →
                Set.EqOn u' u (Set.Ici 0) ∧ Set.EqOn uHat' uHat (Set.Ici 0) ∧
                  Set.EqOn w' w (Set.Ici 0)) ∧
            u 0 ≠ uHat 0 ∧ example1Noise 0 ≠ 0 ∧
            ∀ {t : ℝ} (ht : 0 ≤ t),
              ‖uHat t - u t‖ ≤
                M * Real.exp (-σ * t) * ‖valL2 example1InitState‖ +
                  γ * noiseSup example1Noise t ∧
              ‖deriv2L2 (hsol.obsStateH4 ht) - deriv2L2 (hsol.stateH4 ht)‖ ≤
                Real.pi ^ 2 * Real.exp (-σ * t) * (M - 1) * ‖valL2 example1InitState‖ +
                  Real.exp (-σ * t) * ‖deriv2L2 example1InitState‖ +
                  γ * Real.pi ^ 2 * noiseSup example1Noise t ∧
              ‖deriv4L2 (hsol.obsStateH4 ht) - deriv4L2 (hsol.stateH4 ht)‖ ≤
                Real.pi ^ 4 * Real.exp (-σ * t) * (M - 1) * ‖valL2 example1InitState‖ +
                  Real.exp (-σ * t) * ‖deriv4L2 example1InitState‖ +
                  γ * Real.pi ^ 4 * noiseSup example1Noise t := by
  have hB := satisfiesAssumptionB_example1
  have hmasp := maspConditionLHS_example1_lt_one
  obtain ⟨σ, hσ, γ, hγ, M, hM, hP⟩ := sampledData_observer_exponential_ios hB example1Gain
    (-1 / 5) example1R_pos zero_lt_one (fun _ ht ↦ norm_exp_example1_closedLoop_le ht)
    (by norm_num) hmasp
  obtain ⟨hξ, hξ0⟩ := memLInftyNonneg_example1Noise
  obtain ⟨htSeq, hmax⟩ := isSamplingSchedule_example1Schedule
  obtain ⟨⟨u, uHat, w, hsol, huniq⟩, hbounds⟩ :=
    satisfiesObserverIOSProperty_iff.mp hP example1InitState_mem ksDomainSubmodule.zero_mem
      contDiffOn_example1Forcing hξ htSeq hmax
  have hne0 : u 0 ≠ uHat 0 := by
    rw [(isSampledDataSolution_iff.mp hsol).1, (isSampledDataSolution_iff.mp hsol).2.1, map_zero]
    exact valL2_example1InitState_ne_zero.1
  refine ⟨hB, hmasp, σ, hσ, γ, hγ, M, hM, hP, u, uHat, w, hsol, huniq, hne0, hξ0, ?_⟩
  intro t ht
  obtain ⟨hb0, hb2, hb4⟩ := hbounds hsol ht
  simp only [zero_sub, map_neg, norm_neg, Nat.cast_one, one_pow, one_mul, mul_one] at hb0 hb2 hb4
  exact ⟨hb0, hb2, hb4⟩

end Example1NonVacuity

end Papers.arxiv_2212_01752

end

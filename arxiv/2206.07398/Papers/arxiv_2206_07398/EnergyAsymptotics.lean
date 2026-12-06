module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v1),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2206_07398.EnergyFunctional

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Free-Energy Lower Bounds, Asymptotic Convergence, and Steady-State Conjecture

Formalization of the second half of Section 3 (`ems_giuntaetal.tex`, lines 424–480) of Giunta,
Hillen, Lewis, and Potts (`arXiv:2206.07398v1`), under standard Lean axioms: uniform lower bounds
for the multi-species free-energy functional from mass conservation, asymptotic energy convergence
along positive classical trajectories, finite-time stationarity upon reaching the infimal energy,
the open steady-state convergence conjecture, and concrete kernel $L^\infty$ bounds and joint
non-vacuity witnesses.

## Main declarations

- **Lower bounds on the free-energy functional**:
  `mul_log_ge_neg_exp_neg_one`, `mul_log_exp_neg_one`, `integral_mul_torusConv_ge`,
  `energyFunctional_ge_lowerBound`, `bddBelow_energyFunctional_trajectory`.
- **Asymptotic energy limit, finite-time stationarity, and open conjecture**:
  `trajectoryAsymptoticEnergy`, `trajectoryAsymptoticEnergy_def`,
  `trajectoryAsymptoticEnergy_eq_sInf`, `tendsto_trajectoryAsymptoticEnergy`,
  `tendsto_energyFunctional_atTop`, `isSteadyState_of_energyFunctional_eq_asymptotic`,
  `SteadyStateConvergenceConjecture`, `steadyStateConvergenceConjecture_def`,
  `steadyStateConvergenceConjecture_iff`, `tendsto_vecLpSumNorm_zero_of_isSteadyState`.
- **Concrete kernel $L^\infty$ bounds and joint non-vacuity**:
  `memLp_top_cosineKernel`, `memLp_top_topHatKernel`,
  `exists_twoSpecies_energyFunctional_model`,
  `exists_positive_inhomogeneous_energyDissipation_pos`.

## Source correspondence

- `ems_giuntaetal.tex` (`arXiv:2206.07398v1`),
  Section 3 (lines 424–480: energy lower-bound estimates on lines 431–446, asymptotic energy
  limit set on line 460, Propositions 3 and 4, finite-time minimum stationarity on lines 468–469,
  and Conjecture 5 on line 476).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07398

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Real Matrix Convolution

/-! ### 1. Lower Bounds, Asymptotic Energy Convergence, and Open Conjecture -/

section LowerBoundAndAsymptotics

/-- Global lower bound $-e^{-1} \le x \ln x$ for all $x \ge 0$. -/
theorem mul_log_ge_neg_exp_neg_one {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [Real.log_zero, mul_zero, Left.neg_nonpos_iff]; positivity
  · have hy : 0 ≤ x * Real.exp 1 := by positivity
    have h1 := Real.self_sub_one_le_mul_log hy
    rw [Real.log_mul hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have h2 : -1 ≤ (x * Real.log x) * Real.exp 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-1)).le
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; norm_num
    rwa [mul_assoc, hexp, mul_one, neg_one_mul] at h3

/-- Attainment of the minimum value $-e^{-1}$ of $x \mapsto x \ln x$ at $x = e^{-1}$. -/
theorem mul_log_exp_neg_one :
    Real.exp (-1) * Real.log (Real.exp (-1)) = -Real.exp (-1) := by
  rw [Real.log_exp]
  ring

/-- Nonlocal interaction lower bound
$-|c|\,\|u\|_{L^1} \|K\|_{L^\infty} \|v\|_{L^1} \le \int_{\mathbb{T}} c u(x)(K \ast v)(x)\,dx$
for $K \in L^\infty(\mathbb{T})$ and $u, v \in L^1(\mathbb{T})$. -/
theorem integral_mul_torusConv_ge {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (c : ℝ) {K u v : PeriodicTorus L → ℝ} (hK : MemLp K ∞ volume)
    (hu : Integrable u volume) (hv : Integrable v volume) :
    -|c| * (eLpNorm u 1 volume).toReal * (eLpNorm K ∞ volume).toReal *
        (eLpNorm v 1 volume).toReal ≤
      ∫ x : PeriodicTorus L, c * (u x * torusConv K v x) := by
  let M := (eLpNorm K ∞ volume).toReal
  have hK_ae : ∀ᵐ y : PeriodicTorus L ∂volume, ‖K y‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := K) (μ := volume)
    rw [← eLpNorm_exponent_top hK.aestronglyMeasurable] at h1
    filter_upwards [h1] with y hy
    rw [← ofReal_norm] at hy
    exact (ENNReal.ofReal_le_iff_le_toReal hK.eLpNorm_ne_top).mp hy
  have hv_l1 : ∫ y : PeriodicTorus L, ‖v y‖ = (eLpNorm v 1 volume).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hv.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable]
  have hu_l1 : ∫ x : PeriodicTorus L, ‖u x‖ = (eLpNorm u 1 volume).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
  have hconv_bdd : ∀ x : PeriodicTorus L,
      ‖torusConv K v x‖ ≤ M * (eLpNorm v 1 volume).toReal := fun x ↦ by
    rw [torusConv_apply, ← hv_l1, ← integral_sub_left_eq_self (fun y ↦ ‖v y‖) volume x,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hv.comp_sub_left x).norm.const_mul M) ?_
    filter_upwards [hK_ae] with y hy
    change ‖K y * v (x - y)‖ ≤ M * ‖v (x - y)‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have habs_int : ‖∫ x : PeriodicTorus L, u x * torusConv K v x‖ ≤
      (eLpNorm u 1 volume).toReal * M * (eLpNorm v 1 volume).toReal := by
    have h1 := norm_integral_le_of_norm_le (f := fun x : PeriodicTorus L ↦ u x * torusConv K v x)
      (hu.norm.mul_const (M * (eLpNorm v 1 volume).toReal))
      (Eventually.of_forall fun x ↦ by
        change ‖u x * torusConv K v x‖ ≤ ‖u x‖ * (M * (eLpNorm v 1 volume).toReal)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hconv_bdd x) (norm_nonneg _))
    rw [integral_mul_const, hu_l1, ← mul_assoc] at h1
    exact h1
  rw [integral_const_mul]
  calc -|c| * (eLpNorm u 1 volume).toReal * M * (eLpNorm v 1 volume).toReal
      = -(|c| * ((eLpNorm u 1 volume).toReal * M * (eLpNorm v 1 volume).toReal)) := by ring
    _ ≤ -(|c| * ‖∫ x : PeriodicTorus L, u x * torusConv K v x‖) :=
        neg_le_neg (mul_le_mul_of_nonneg_left habs_int (abs_nonneg c))
    _ = -‖c * ∫ x : PeriodicTorus L, u x * torusConv K v x‖ := by
        rw [norm_mul, Real.norm_eq_abs c]
    _ ≤ c * ∫ x : PeriodicTorus L, u x * torusConv K v x := by
        rw [Real.norm_eq_abs]
        exact neg_abs_le _

/-- Uniform lower bound on `energyFunctional D γ K (u t)` along any positive classical trajectory
in terms of the diffusion rates `D i`, torus volume `torusVolume L`, kernel $L^\infty$ norm,
interaction magnitudes `|γ i j|`, and conserved initial population masses `speciesMass u₀ i`. -/
theorem energyFunctional_ge_lowerBound {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} (hD : ∀ i, 0 ≤ D i) {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} (hK_inf : MemLp K ∞ volume)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    -Real.exp (-1) * torusVolume L * (∑ i : Fin N, D i) -
        (1 / 2 : ℝ) * (eLpNorm K ∞ volume).toReal *
          ∑ i : Fin N, ∑ j : Fin N, |γ i j| * speciesMass u₀ i * speciesMass u₀ j ≤
      energyFunctional D γ K (u t) := by
  have hK_int : Integrable K volume := hK_inf.integrable le_top
  have htraj := (isPositiveClassicalTrajectory_def D γ K u₀ u).mp hu
  have hc2 := ((isClassicalTrajectory_def D γ K u₀ u).mp htraj.1).2.1
  have hu_cont : ∀ i, Continuous (u t i) := fun i ↦ (hc2 t ht i).continuous
  have hu_int : ∀ i, Integrable (u t i) volume := fun i ↦
    (hu_cont i).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [energyFunctional_eq_entropy_add_interaction D γ hK_int hu_cont]
  have hent_ge : -Real.exp (-1) * torusVolume L * (∑ i : Fin N, D i) ≤
      ∑ i : Fin N, D i * ∫ x : PeriodicTorus L, u t i x * Real.log (u t i x) := by
    have hfun_int : ∀ i, Integrable (fun x : PeriodicTorus L ↦
        u t i x * Real.log (u t i x)) volume := fun i ↦
      (Real.continuous_mul_log.comp (hu_cont i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hi : ∀ i : Fin N,
        D i * (-Real.exp (-1) * torusVolume L) ≤
          D i * ∫ x : PeriodicTorus L, u t i x * Real.log (u t i x) := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hD i)
      have hc : -Real.exp (-1) * torusVolume L =
          ∫ _x : PeriodicTorus L, (-Real.exp (-1)) := by
        rw [integral_const, Measure.real_def, volume_univ_periodicTorus,
          ENNReal.toReal_ofReal (torusVolume_pos L).le, smul_eq_mul, mul_comm]
      rw [hc]
      exact integral_mono (integrable_const _) (hfun_int i) fun x ↦
        mul_log_ge_neg_exp_neg_one (htraj.2 t ht i x).le
    calc -Real.exp (-1) * torusVolume L * (∑ i : Fin N, D i)
        = ∑ i : Fin N, D i * (-Real.exp (-1) * torusVolume L) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin N, D i * ∫ x : PeriodicTorus L, u t i x * Real.log (u t i x) :=
          Finset.sum_le_sum fun i _ ↦ hi i
  have hmass_l1 : ∀ i : Fin N, (eLpNorm (u t i) 1 volume).toReal = speciesMass u₀ i := fun i ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (hu_int i).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (hu_int i).aestronglyMeasurable]
    have hpos_eq : (fun x ↦ ‖u t i x‖) = u t i :=
      funext fun x ↦ Real.norm_of_nonneg (htraj.2 t ht i x).le
    rw [hpos_eq, ← speciesMass_def]
    exact speciesMass_eq_initial hK_int htraj.1 i ht
  have hint_ge :
      -((1 / 2 : ℝ) * (eLpNorm K ∞ volume).toReal *
          ∑ i : Fin N, ∑ j : Fin N, |γ i j| * speciesMass u₀ i * speciesMass u₀ j) ≤
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          γ i j * ∫ x : PeriodicTorus L, u t i x * torusConv K (u t j) x := by
    have hij : ∀ i j : Fin N,
        -(|γ i j| * speciesMass u₀ i * (eLpNorm K ∞ volume).toReal * speciesMass u₀ j) ≤
          γ i j * ∫ x : PeriodicTorus L, u t i x * torusConv K (u t j) x := fun i j ↦ by
      have h1 := integral_mul_torusConv_ge (γ i j) hK_inf (hu_int i) (hu_int j)
      rw [integral_const_mul, hmass_l1 i, hmass_l1 j] at h1
      linarith
    have hsum_ge :
        (∑ i : Fin N, ∑ j : Fin N,
          -(|γ i j| * speciesMass u₀ i * (eLpNorm K ∞ volume).toReal * speciesMass u₀ j)) ≤
        ∑ i : Fin N, ∑ j : Fin N,
          γ i j * ∫ x : PeriodicTorus L, u t i x * torusConv K (u t j) x :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
    have hlhs_eq :
        -((1 / 2 : ℝ) * (eLpNorm K ∞ volume).toReal *
          ∑ i : Fin N, ∑ j : Fin N, |γ i j| * speciesMass u₀ i * speciesMass u₀ j) =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          -(|γ i j| * speciesMass u₀ i * (eLpNorm K ∞ volume).toReal * speciesMass u₀ j) := by
      simp_rw [mul_assoc, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  linarith

/-- Boundedness below of the forward-time energy image
`{E[u(t)] : t ≥ 0}` along any positive classical trajectory with $D_i \ge 0$ and
$K \in L^\infty(\mathbb{T})$. -/
theorem bddBelow_energyFunctional_trajectory {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} (hD : ∀ i, 0 ≤ D i) {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} (hK_inf : MemLp K ∞ volume)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) :
    BddBelow ((fun t ↦ energyFunctional D γ K (u t)) '' Set.Ici 0) := by
  refine ⟨-Real.exp (-1) * torusVolume L * (∑ i : Fin N, D i) -
    (1 / 2 : ℝ) * (eLpNorm K ∞ volume).toReal *
      ∑ i : Fin N, ∑ j : Fin N, |γ i j| * speciesMass u₀ i * speciesMass u₀ j, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact energyFunctional_ge_lowerBound hD hK_inf hu ht

/-- Asymptotic free-energy value $l_{u_0} = \inf_{t \ge 0} E[u(t)]$ along a forward-time
trajectory `u`. -/
def trajectoryAsymptoticEnergy {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) : ℝ :=
  ⨅ t : Set.Ici (0 : ℝ), energyFunctional D γ K (u t)

/-- Definitional formula for `trajectoryAsymptoticEnergy`. -/
theorem trajectoryAsymptoticEnergy_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) :
    trajectoryAsymptoticEnergy D γ K u =
      ⨅ t : Set.Ici (0 : ℝ), energyFunctional D γ K (u t) := by
  rfl

/-- `trajectoryAsymptoticEnergy` equals the greatest lower bound `sInf` of the forward-time
energy set `{E[u(t)] : t ≥ 0}`. -/
theorem trajectoryAsymptoticEnergy_eq_sInf {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : ℝ → Fin N → PeriodicTorus L → ℝ) :
    trajectoryAsymptoticEnergy D γ K u =
      sInf ((fun t ↦ energyFunctional D γ K (u t)) '' Set.Ici 0) := by
  rw [trajectoryAsymptoticEnergy_def, sInf_image']

/-- Convergence of the free-energy functional `energyFunctional D γ K (u t)` as $t \to \infty$ to
`trajectoryAsymptoticEnergy D γ K u` along any positive classical trajectory with $D_i \ge 0$,
symmetric interactions `γ.IsSymm`, and reflection-symmetric $K \in L^\infty(\mathbb{T})$. -/
theorem tendsto_trajectoryAsymptoticEnergy {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} (hD : ∀ i, 0 ≤ D i) {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK_inf : MemLp K ∞ volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) :
    Tendsto (fun t ↦ energyFunctional D γ K (u t)) atTop
      (nhds (trajectoryAsymptoticEnergy D γ K u)) :=
  TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici
    (antitoneOn_energyFunctional hγ (hK_inf.integrable le_top) hKeven hu)
    (bddBelow_energyFunctional_trajectory hD hK_inf hu)

/-- Existence of a finite asymptotic limit $\lim_{t \to \infty} E[u(t)] = l$ for any positive
classical trajectory with $D_i \ge 0$, symmetric interactions `γ.IsSymm`, and
reflection-symmetric $K \in L^\infty(\mathbb{T})$. -/
theorem tendsto_energyFunctional_atTop {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} (hD : ∀ i, 0 ≤ D i) {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK_inf : MemLp K ∞ volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) :
    ∃ l : ℝ, Tendsto (fun t ↦ energyFunctional D γ K (u t)) atTop (nhds l) :=
  ⟨trajectoryAsymptoticEnergy D γ K u,
    tendsto_trajectoryAsymptoticEnergy hD hγ hK_inf hKeven hu⟩

/-- Finite-time attainment of the asymptotic energy `trajectoryAsymptoticEnergy D γ K u` at time
$T \ge 0$ forces the free energy to remain constant at that value for all $t \ge T$ and every
profile `u t` ($t \ge T$) to be a classical steady state. -/
theorem isSteadyState_of_energyFunctional_eq_asymptotic {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} (hD : ∀ i, 0 ≤ D i)
    {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK_inf : MemLp K ∞ volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) {T : ℝ} (hT : 0 ≤ T)
    (hET : energyFunctional D γ K (u T) = trajectoryAsymptoticEnergy D γ K u) :
    ∀ t ≥ T, energyFunctional D γ K (u t) = trajectoryAsymptoticEnergy D γ K u ∧
      IsSteadyState D γ K (u t) := by
  have hK_int : Integrable K volume := hK_inf.integrable le_top
  have hanti := antitoneOn_energyFunctional hγ hK_int hKeven hu
  have hbdd := bddBelow_energyFunctional_trajectory hD hK_inf hu
  have hconst : ∀ s ≥ T, energyFunctional D γ K (u s) =
      trajectoryAsymptoticEnergy D γ K u := fun s hs ↦ by
    have hs0 : 0 ≤ s := hT.trans hs
    have hle : energyFunctional D γ K (u s) ≤ trajectoryAsymptoticEnergy D γ K u :=
      hET ▸ hanti hT hs0 hs
    have hge : trajectoryAsymptoticEnergy D γ K u ≤ energyFunctional D γ K (u s) := by
      rw [trajectoryAsymptoticEnergy_eq_sInf]
      exact csInf_le hbdd ⟨s, hs0, rfl⟩
    exact le_antisymm hle hge
  intro t ht
  refine ⟨hconst t ht, ?_⟩
  have heq1 : energyFunctional D γ K (u t) = energyFunctional D γ K (u (t + 1)) :=
    (hconst t ht).trans (hconst (t + 1) (by linarith)).symm
  exact (isSteadyState_of_energyFunctional_eq_on_Icc hγ hK_int hKeven hu (hT.trans ht)
    zero_lt_one heq1 t ⟨le_rfl, by linarith⟩).2

/-- Open conjecture on asymptotic convergence to a steady state: for positive diffusion rates
$D_i > 0$, an admissible bounded kernel $K \in L^\infty(\mathbb{T})$, and a symmetric interaction
matrix `γ.IsSymm`, every positive classical trajectory converges in $(L^1(\mathbb{T}))^N$ as
$t \to \infty$ towards a classical steady state `uStar`. -/
def SteadyStateConvergenceConjecture {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ) : Prop :=
  (∀ i, 0 < D i) → IsAdmissibleKernel K → MemLp K ∞ volume → γ.IsSymm →
    ∀ (u₀ : Fin N → PeriodicTorus L → ℝ) (u : ℝ → Fin N → PeriodicTorus L → ℝ),
      IsPositiveClassicalTrajectory D γ K u₀ u →
      ∃ uStar : Fin N → PeriodicTorus L → ℝ,
        IsSteadyState D γ K uStar ∧
          Tendsto (fun t ↦ vecLpSumNorm 1 (u t - uStar)) atTop (nhds 0)

/-- Definitional formula for `SteadyStateConvergenceConjecture`. -/
theorem steadyStateConvergenceConjecture_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ) :
    SteadyStateConvergenceConjecture D γ K =
      ((∀ i, 0 < D i) → IsAdmissibleKernel K → MemLp K ∞ volume → γ.IsSymm →
        ∀ (u₀ : Fin N → PeriodicTorus L → ℝ) (u : ℝ → Fin N → PeriodicTorus L → ℝ),
          IsPositiveClassicalTrajectory D γ K u₀ u →
          ∃ uStar : Fin N → PeriodicTorus L → ℝ,
            IsSteadyState D γ K uStar ∧
              Tendsto (fun t ↦ vecLpSumNorm 1 (u t - uStar)) atTop (nhds 0)) := by
  rfl

@[simp, grind =]
theorem steadyStateConvergenceConjecture_iff {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ) :
    SteadyStateConvergenceConjecture D γ K ↔
      ((∀ i, 0 < D i) → IsAdmissibleKernel K → MemLp K ∞ volume → γ.IsSymm →
        ∀ (u₀ : Fin N → PeriodicTorus L → ℝ) (u : ℝ → Fin N → PeriodicTorus L → ℝ),
          IsPositiveClassicalTrajectory D γ K u₀ u →
          ∃ uStar : Fin N → PeriodicTorus L → ℝ,
            IsSteadyState D γ K uStar ∧
              Tendsto (fun t ↦ vecLpSumNorm 1 (u t - uStar)) atTop (nhds 0)) :=
  Iff.rfl

/-- Any stationary trajectory `fun _ ↦ u₀` at a classical steady state `IsSteadyState D γ K u₀`
satisfies the long-time $(L^1(\mathbb{T}))^N$ convergence conclusion of
`SteadyStateConvergenceConjecture`. -/
theorem tendsto_vecLpSumNorm_zero_of_isSteadyState {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} {u₀ : Fin N → PeriodicTorus L → ℝ}
    (hu₀ : IsSteadyState D γ K u₀) :
    ∃ uStar : Fin N → PeriodicTorus L → ℝ,
      IsSteadyState D γ K uStar ∧
        Tendsto (fun t : ℝ ↦ vecLpSumNorm 1 ((fun _ ↦ u₀) t - uStar)) atTop (nhds 0) :=
  ⟨u₀, hu₀, by simp⟩

end LowerBoundAndAsymptotics

/-! ### 2. Concrete Kernel $L^\infty$ Bounds and Joint Non-Vacuity Witnesses -/

section ConcreteKernelsAndNonVacuity

/-- Essential boundedness `MemLp (cosineKernel L) ∞ volume` of the smooth 1D cosine kernel for
any $L > 0$. -/
theorem memLp_top_cosineKernel {L : ℝ} [hL : Fact (0 < L)] :
    MemLp (cosineKernel L) ∞ volume := by
  have hcont : Continuous (cosineKernel L) := by
    rw [cosineKernel_def]
    refine Continuous.div_const (continuous_const.add (continuous_const.mul ?_)) L
    exact Complex.continuous_re.comp
      ((fourier (T := L) 1).continuous.comp (continuous_apply 0))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact memLp_top_of_bound hcont.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ _))

/-- Essential boundedness `MemLp (topHatKernel α) ∞ volume` of the 1D periodized top-hat kernel
for any $L > 0$ and $\alpha > 0$. -/
theorem memLp_top_topHatKernel {L : ℝ} [hL : Fact (0 < L)] {α : ℝ} (hα : 0 < α) :
    MemLp (topHatKernel (L := L) α) ∞ volume := by
  have hmeas_set : MeasurableSet {x : AddCircle L | ‖x‖ ≤ α} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hmeas : Measurable (topHatKernel (L := L) α) := by
    rw [topHatKernel_def]
    exact Measurable.ite (hmeas_set.preimage (measurable_pi_apply 0))
      measurable_const measurable_const
  refine memLp_top_of_bound hmeas.aestronglyMeasurable ((2 * α)⁻¹)
    (Eventually.of_forall fun x ↦ ?_)
  rw [topHatKernel_def]
  dsimp only
  split_ifs
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  · rw [norm_zero]
    exact inv_nonneg.mpr (by positivity)

local instance instFactPosOneAsymptotics : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Joint non-vacuity of the two-species nonlocal free-energy hypotheses on the unit 1D torus
`PeriodicTorus ![(1 : ℝ)]` with `cosineKernel 1`, distinct positive species masses, and a
non-zero symmetric interaction matrix. -/
theorem exists_twoSpecies_energyFunctional_model :
    ∃ (D : Fin 2 → ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ)
      (K : PeriodicTorus ![(1 : ℝ)] → ℝ)
      (u₀ : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ)
      (u : ℝ → Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ),
      (∀ i, 0 < D i) ∧ γ.IsSymm ∧ γ 0 1 ≠ 0 ∧
      IsAdmissibleKernel K ∧ MemLp K ∞ volume ∧
      speciesMass u₀ 0 ≠ speciesMass u₀ 1 ∧
      IsPositiveClassicalTrajectory D γ K u₀ u ∧
      AntitoneOn (fun t ↦ energyFunctional D γ K (u t)) (Set.Ici 0) ∧
      BddBelow ((fun t ↦ energyFunctional D γ K (u t)) '' Set.Ici 0) ∧
      Tendsto (fun t ↦ energyFunctional D γ K (u t)) atTop
        (nhds (trajectoryAsymptoticEnergy D γ K u)) := by
  let D : Fin 2 → ℝ := ![1, 2]
  let γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 3
  let K : PeriodicTorus ![(1 : ℝ)] → ℝ := cosineKernel 1
  let u₀ : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ := homogeneousState ![(1 : ℝ)] ![2, 5]
  let u : ℝ → Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ := fun _ ↦ u₀
  have hD : ∀ i, 0 < D i := fun i ↦ by fin_cases i <;> norm_num [D]
  have hγ : γ.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, γ, Matrix.of_apply]
    split_ifs with hji hij hij'
    · rfl
    · exact absurd hji.symm hij
    · exact absurd hij'.symm hji
    · rfl
  have hK_adm : IsAdmissibleKernel K := isAdmissibleKernel_cosineKernel
  have hK_inf : MemLp K ∞ volume := memLp_top_cosineKernel
  have hu₀_pos : ∀ i x, 0 < u₀ i x := fun i _ ↦ by
    have hV : torusVolume ![(1 : ℝ)] = 1 := by simp [torusVolume_def]
    fin_cases i <;> simp [u₀, homogeneousState_apply, hV]
  have htraj : IsPositiveClassicalTrajectory D γ K u₀ u :=
    isPositiveClassicalTrajectory_const_of_isSteadyState
      (isSteadyState_homogeneousState D γ K ![2, 5]) hu₀_pos
  have hmass_ne : speciesMass u₀ 0 ≠ speciesMass u₀ 1 := by
    simp [u₀]
  obtain ⟨hK_int, hK_even, _, _⟩ := (isAdmissibleKernel_iff K).mp hK_adm
  refine ⟨D, γ, K, u₀, u, hD, hγ, by simp [γ], hK_adm, hK_inf, hmass_ne, htraj,
    antitoneOn_energyFunctional hγ hK_int hK_even htraj,
    bddBelow_energyFunctional_trajectory (fun i ↦ (hD i).le) hK_inf htraj,
    tendsto_trajectoryAsymptoticEnergy (fun i ↦ (hD i).le) hγ hK_inf hK_even htraj⟩

/-- Existence of a strictly positive spatially inhomogeneous $C^2$ two-species state on
`PeriodicTorus ![(1 : ℝ)]` with `cosineKernel 1` whose `energyDissipation` is strictly
positive. -/
theorem exists_positive_inhomogeneous_energyDissipation_pos :
    ∃ u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ,
      (∀ i, IsTorusC2 (u i)) ∧ (∀ i x, 0 < u i x) ∧
      0 < energyDissipation ![1, 1] 0 (cosineKernel 1) u := by
  let mode : PeriodicTorus ![(1 : ℝ)] → ℝ :=
    fun x ↦ (∏ j : Fin 1, (fourier (T := ![(1 : ℝ)] j) 1 (x j) : ℂ)).re
  let u : Fin 2 → PeriodicTorus ![(1 : ℝ)] → ℝ := fun _ x ↦ Real.exp (mode x)
  have hmode_c2 : IsTorusC2 mode := isTorusC2_fourier_re (L := ![(1 : ℝ)]) (fun _ ↦ 1)
  have hu_c2 : ∀ i : Fin 2, IsTorusC2 (u i) := fun _ ↦ by
    have hc1 : IsTorusC1 (fun x ↦ Real.exp (mode x)) := isTorusC1_exp hmode_c2.toIsTorusC1
    refine ⟨fun h ↦ ?_⟩
    have heq : torusPartialDeriv h (fun x ↦ Real.exp (mode x)) =
        fun x ↦ Real.exp (mode x) * torusPartialDeriv h mode x :=
      funext fun x ↦ torusPartialDeriv_exp (hmode_c2.differentiable_coord x h 0)
    rw [heq]
    exact isTorusC1_mul hc1 (hmode_c2.isTorusC1_partial h)
  have hu_pos : ∀ i x, 0 < u i x := fun _ x ↦ Real.exp_pos (mode x)
  refine ⟨u, hu_c2, hu_pos, ?_⟩
  have hnonneg : 0 ≤ energyDissipation ![1, 1] 0 (cosineKernel 1) u :=
    energyDissipation_nonneg ![1, 1] 0 (cosineKernel 1) fun i x ↦ (hu_pos i x).le
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
  have hK_int : Integrable (cosineKernel 1) volume :=
    ((isAdmissibleKernel_iff (cosineKernel 1)).mp isAdmissibleKernel_cosineKernel).1
  have hgrad := (energyDissipation_eq_zero_iff_grad_potential_zero hK_int hu_c2 hu_pos).mp
    hzero.symm
  let xQuarter : PeriodicTorus ![(1 : ℝ)] := torusMk ![(1 : ℝ)] ![1 / 4]
  have hpot_eq : speciesPotential ![1, 1] 0 (cosineKernel 1) u 0 = mode := by
    ext x
    simp [speciesPotential_def, u, Real.log_exp]
  have hzero_deriv : torusPartialDeriv 0 mode xQuarter = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hgrad 0 xQuarter)
    simpa [torusGrad_apply, hpot_eq] using h0
  have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_fourier_prod_coord (L := ![(1 : ℝ)]) (fun _ ↦ 1) xQuarter 0 0)).deriv
  have hval : torusPartialDeriv 0 mode xQuarter = -2 * π := by
    rw [torusPartialDeriv_def]
    change deriv (Complex.reCLM ∘ fun r : ℝ ↦
      ∏ j : Fin 1, (fourier (T := ![(1 : ℝ)] j) 1 (torusCoordLine xQuarter 0 r j) : ℂ)) 0 = _
    rw [hd_re]
    simp only [Complex.reCLM_apply, torusCoordLine_zero, Fin.prod_univ_one]
    have hL0 : (![(1 : ℝ)] 0 : ℝ) = 1 := rfl
    have hxQ : (fourier (T := ![(1 : ℝ)] 0) 1 (xQuarter 0) : ℂ) =
        Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) := by
      let t : AddCircle (1 : ℝ) := xQuarter 0
      have ht : t = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp [t, xQuarter]; exact torusMk_apply ![(1 : ℝ)] ![1 / 4] 0
      change (fourier (T := (1 : ℝ)) 1 t : ℂ) = _
      rw [ht, fourier_coe_apply]
      congr 1; push_cast; ring
    rw [hxQ, hL0, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hc : (2 * ↑π * Complex.I * (1 : ℤ) / ((1 : ℝ) : ℂ) *
        (((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)) = ((-2 * π : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, Complex.ofReal_re]
  rw [hval] at hzero_deriv
  linarith [Real.pi_pos]

end ConcreteKernelsAndNonVacuity

end Papers.arxiv_2206_07398

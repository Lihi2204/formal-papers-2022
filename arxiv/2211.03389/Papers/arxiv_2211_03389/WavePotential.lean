module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "A role of potential on
   L^{2}-estimates for some evolution equations", arXiv:2211.03389,
   https://arxiv.org/abs/2211.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_03389.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Potential Wave Equation `L²`-Bounds via Time-Primitive Multipliers (`arXiv:2211.03389v1`)

Global well-posedness and mechanical energy conservation for the Cauchy problem
`u_tt - Δu + V(x) u = 0` on `[0, ∞) × ℝⁿ` with bounded continuous potential `V ∈ BC(ℝⁿ)`, the
Morawetz–Ikehata–Matsuyama time-primitive multiplier method (`v(t) = ∫₀ᵗ u(s) ds`),
uniform-in-time `L²(ℝⁿ)` bounds under whole-space (`V > 0`) and open-set localized
(`supp u₁ ⊆ Ω`, `V > 0` on `Ω`) inverse-potential integrability of the initial velocity,
concrete instantiations for Klein–Gordon, Gaussian, algebraic, and compactly-supported
small-ball potentials, and low-dimensional (`n = 1`) joint non-vacuity witnesses
(`arXiv:2211.03389v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03389.wave_energy_conservation`,
  `Papers.arxiv_2211_03389.existsUnique_wave_weak_solution`: energy conservation and global
  well-posedness for the potential wave Cauchy problem.
- `Papers.arxiv_2211_03389.waveTimePrimitive`,
  `Papers.arxiv_2211_03389.waveTimePrimitive_weak_eq`,
  `Papers.arxiv_2211_03389.waveTimePrimitive_energy_eq`,
  `Papers.arxiv_2211_03389.waveTimePrimitive_apriori_le`,
  `Papers.arxiv_2211_03389.waveTimePrimitive_localized_apriori_le`: time-primitive multiplier
  identities and Young absorption bounds.
- `Papers.arxiv_2211_03389.wave_l2_bound_global`,
  `Papers.arxiv_2211_03389.waveSolution_l2_le_sqrt_two`: global uniform-in-time `L²` bound.
- `Papers.arxiv_2211_03389.kleinGordon_wave_l2_bound`,
  `Papers.arxiv_2211_03389.gaussian_wave_l2_bound`,
  `Papers.arxiv_2211_03389.algebraic_wave_l2_bound`: Klein–Gordon, Gaussian, and algebraic
  potential families.
- `Papers.arxiv_2211_03389.wave_l2_bound_localized`,
  `Papers.arxiv_2211_03389.wave_l2_bound_localized_dsupport`,
  `Papers.arxiv_2211_03389.wave_l2_bound_small_ball`,
  `Papers.arxiv_2211_03389.smallBall_wave_nonvacuous_dim_one`: localized `L²` bound, small-ball
  instantiation, and `n = 1` joint non-vacuity witness.

## Source correspondence

- `main.tex` lines 88–130, 270–318 (labels `\label{t01}`, `\label{07}`–`\label{12}`, and
  Examples 1–4): potential wave energy conservation,
  global and localized `L²` estimates, time-primitive proof, and explicit potential examples.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03389

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Distributions ENNReal NNReal Real RealInnerProductSpace
  Topology

/-! ### 1. Well-Posedness and Total Energy Conservation -/

/-- Exact conservation of total mechanical energy `E(t) = E(0)` along any weak solution of the
undamped potential wave equation `u_tt - Δu + V(x) u = 0` on `[0, ∞)`. -/
theorem wave_energy_conservation {n : ℕ} (V : BoundedPotential n) {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsWaveWeakSolution V u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) :
    waveTotalEnergy V (u t) (waveVelocity u t) = waveTotalEnergy V u₀ u₁ := by
  have hu2 := isWaveWeakSolution_iff_secondOrder.mp hu
  have hdiss := hu2.energy_dissipation (L₁ := SobolevGreen.shiftedNegLaplacianPMap)
    SobolevGreen.injective_w1pValueL2 SobolevGreen.inner_shiftedNegLaplacianPMap
    SobolevGreen.surjective_shiftedNegLaplacianPMap (wavePerturbation_symm V) ht
  simp only [zero_apply, inner_zero_left, intervalIntegral.integral_zero, add_zero] at hdiss
  rw [waveTotalEnergy_eq_secondOrder, waveTotalEnergy_eq_secondOrder, waveVelocity_eq_secondOrder]
  exact hdiss

/-- Global existence, `C([0, ∞); H¹(ℝⁿ)) ∩ C¹([0, ∞); L²(ℝⁿ))` regularity, energy conservation,
and uniqueness on `[0, ∞)` for weak solutions of the potential wave Cauchy problem. -/
theorem existsUnique_wave_weak_solution {n : ℕ} (V : BoundedPotential n)
    (u₀ : H1Space n) (u₁ : L2Space n) :
    ∃ u : ℝ → H1Space n,
      IsWaveWeakSolution V u₀ u₁ u ∧
      ContinuousOn u (Set.Ici 0) ∧
      ContinuousOn (waveVelocity u) (Set.Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s))
        (waveVelocity u t) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, waveTotalEnergy V (u t) (waveVelocity u t) = waveTotalEnergy V u₀ u₁) ∧
      ∀ v : ℝ → H1Space n, IsWaveWeakSolution V u₀ u₁ v → Set.EqOn v u (Set.Ici 0) := by
  let u := waveSolution V u₀ u₁
  have hu : IsWaveWeakSolution V u₀ u₁ u := isWaveWeakSolution_waveSolution V u₀ u₁
  have hu2 := isWaveWeakSolution_iff_secondOrder.mp hu
  refine ⟨u, hu, hu2.continuousOn, ?_, ?_, fun _ ht ↦ wave_energy_conservation V hu ht,
    fun v hv ↦ hv.eq_on_Ici hu⟩
  · rw [show waveVelocity u = SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u from
      funext (waveVelocity_eq_secondOrder u)]
    exact hu2.continuousOn_velocity
  · intro t ht
    rw [waveVelocity_eq_secondOrder]
    exact hu2.hasDerivWithinAt_embed ht

/-! ### 2. Time-Primitive Multiplier Identity and A Priori Absorption Bounds -/

/-- Time-primitive trajectory `v(t) = ∫ s in 0..t, u(s)` in `H¹(ℝⁿ)` associated to a curve `u`. -/
def waveTimePrimitive {n : ℕ} (u : ℝ → H1Space n) (t : ℝ) : H1Space n :=
  SecondOrderEvolution.timePrimitive u t

/-- Unapplied definition of `waveTimePrimitive`. -/
theorem waveTimePrimitive_def {n : ℕ} (u : ℝ → H1Space n) :
    waveTimePrimitive u = SecondOrderEvolution.timePrimitive u := by rfl

/-- Bochner interval-integral representation `waveTimePrimitive u t = ∫ s in (0 : ℝ)..t, u s`. -/
theorem waveTimePrimitive_eq_integral {n : ℕ} (u : ℝ → H1Space n) (t : ℝ) :
    waveTimePrimitive u t = ∫ s in (0 : ℝ)..t, u s := by
  rw [waveTimePrimitive_def, SecondOrderEvolution.timePrimitive_def]

/-- Initial value `v(0) = 0` of the time-primitive trajectory. -/
@[simp] theorem waveTimePrimitive_zero {n : ℕ} (u : ℝ → H1Space n) :
    waveTimePrimitive u 0 = 0 := by
  rw [waveTimePrimitive_def, SecondOrderEvolution.timePrimitive_zero]

/-- Time derivative `v_t(t) = u(t)` within `[0, ∞)` for the time primitive of a weak solution. -/
theorem hasDerivWithinAt_waveTimePrimitive {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (waveTimePrimitive u) (u t) (Set.Ici 0) t := by
  rw [waveTimePrimitive_def]
  exact SecondOrderEvolution.hasDerivWithinAt_timePrimitive
    (isWaveWeakSolution_iff_secondOrder.mp hu).continuousOn ht

/-- Initial time derivative `v_t(0) = u₀` within `[0, ∞)` for the time primitive of a weak
solution. -/
theorem hasDerivWithinAt_waveTimePrimitive_zero {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsWaveWeakSolution V u₀ u₁ u) :
    HasDerivWithinAt (waveTimePrimitive u) u₀ (Set.Ici 0) 0 := by
  have hd := hasDerivWithinAt_waveTimePrimitive hu (le_rfl : (0 : ℝ) ≤ 0)
  rwa [(isWaveWeakSolution_iff_secondOrder.mp hu).apply_zero] at hd

/-- Commutation of the `L²` value embedding `w1pValueL2` with `waveTimePrimitive` on `[0, ∞)`. -/
theorem w1pValueL2_waveTimePrimitive {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    SobolevGreen.w1pValueL2 (waveTimePrimitive u t) =
      ∫ s in (0 : ℝ)..t, SobolevGreen.w1pValueL2 (u s) := by
  rw [waveTimePrimitive_def]
  exact SecondOrderEvolution.map_timePrimitive SobolevGreen.w1pValueL2
    (isWaveWeakSolution_iff_secondOrder.mp hu).continuousOn ht

/-- Time-integrated weak equation `v_tt(t) - Δv(t) + V(x) v(t) = u₁` satisfied by
`v(t) = waveTimePrimitive u t` against every test function `φ ∈ H¹(ℝⁿ)` for `t ≥ 0`. -/
theorem waveTimePrimitive_weak_eq {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsWaveWeakSolution V u₀ u₁ u) (φ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    ⟪waveVelocity u t, SobolevGreen.w1pValueL2 φ⟫_ℝ +
        ⟪SobolevGreen.w1pGradL2 (waveTimePrimitive u t), SobolevGreen.w1pGradL2 φ⟫_ℝ +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)),
          SobolevGreen.w1pValueL2 φ⟫_ℝ =
      ⟪u₁, SobolevGreen.w1pValueL2 φ⟫_ℝ := by
  have hw := SecondOrderEvolution.IsWeakSolution.timePrimitive_weak_eq
    (V := H1Space n) (H := L2Space n) (j := SobolevGreen.w1pValueL2)
    (P := wavePerturbation V) (γ := 0)
    (by rw [zero_smul]; exact isWaveWeakSolution_iff_secondOrder.mp hu) φ ht
  rw [stiffnessForm_wavePerturbation, ← waveVelocity_eq_secondOrder,
    ← waveTimePrimitive_def] at hw
  simp only [zero_mul, zero_smul, add_zero] at hw
  linarith

/-- Exact time-primitive multiplier energy identity obtained by testing the integrated wave
equation against `v_t = u` over `[0, t] × ℝⁿ`. -/
theorem waveTimePrimitive_energy_eq {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (waveTimePrimitive u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)),
          SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ =
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        ⟪u₁, SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ := by
  have he := SecondOrderEvolution.IsWeakSolution.timePrimitive_energy_eq
    (V := H1Space n) (H := L2Space n) (j := SobolevGreen.w1pValueL2)
    (P := wavePerturbation V) (γ := 0) (wavePerturbation_symm V)
    (by rw [zero_smul]; exact isWaveWeakSolution_iff_secondOrder.mp hu) ht
  rw [stiffnessForm_wavePerturbation, real_inner_self_eq_norm_sq, ← waveTimePrimitive_def] at he
  simp only [zero_mul, zero_smul, add_zero] at he
  linarith

/-- Whole-space weighted Cauchy–Schwarz and Young absorption bound on `|⟪u₁, v(t)⟫_ℝ|` when
`V(x) > 0` everywhere on `ℝⁿ` and `|u₁|² / V` is integrable. -/
theorem waveTimePrimitive_pairing_le_global {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 < V x) {u₁ : L2Space n}
    (hu₁ : Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume) (v : L2Space n) :
    |⟪u₁, v⟫_ℝ| ≤
      invPotentialIntegral V Set.univ u₁ +
        (1 / 4 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V v, v⟫_ℝ :=
  abs_inner_le_invPotentialIntegral_add_quarter (fun x ↦ (hV x).le) MeasurableSet.univ
    (fun x _ ↦ hV x) (Filter.Eventually.of_forall fun x hx ↦ (hx (Set.mem_univ x)).elim)
    (integrableOn_univ.mpr hu₁) v

/-- Whole-space time-primitive a priori bound after absorbing `(1 / 4) ∫ V |v(t)|²` into the left
hand side of the multiplier energy identity. -/
theorem waveTimePrimitive_apriori_le {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 < V x)
    {u₀ : H1Space n} {u₁ : L2Space n}
    (hu₁ : Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume)
    {u : ℝ → H1Space n} (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (waveTimePrimitive u t)‖ ^ 2 +
        (1 / 4 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)),
          SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        invPotentialIntegral V Set.univ u₁ := by
  have he := waveTimePrimitive_energy_eq hu ht
  have habs := (le_abs_self ⟪u₁, SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ).trans
    (waveTimePrimitive_pairing_le_global hV hu₁
      (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)))
  linarith

/-- Localized time-primitive a priori bound on an open set `Ω ⊆ ℝⁿ` where `V > 0` on `Ω`,
`V ≥ 0` on `ℝⁿ`, `essSupportL2 u₁ ⊆ Ω`, and `|u₁|² / V` is integrable on `Ω`. -/
theorem waveTimePrimitive_localized_apriori_le {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ : H1Space n} {u₁ : L2Space n} (hsupp : essSupportL2 u₁ ⊆ Ω)
    (hu₁ : IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume)
    {u : ℝ → H1Space n} (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (waveTimePrimitive u t)‖ ^ 2 +
        (1 / 4 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)),
          SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        invPotentialIntegral V Ω u₁ := by
  have he := waveTimePrimitive_energy_eq hu ht
  have habs := (le_abs_self ⟪u₁, SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ).trans
    (abs_inner_le_invPotentialIntegral_add_quarter hV_nonneg hΩ.measurableSet hV_pos
      (ae_eq_zero_of_essSupportL2_subset hsupp) hu₁
      (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)))
  linarith

private lemma le_sqrt_two_mul_add_of_half_sq_le {a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (1 / 2 : ℝ) * a ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2 + c ^ 2) :
    a ≤ Real.sqrt 2 * (b + c) := by
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * (b + c) := by positivity
  have hsq : a ^ 2 ≤ (Real.sqrt 2 * (b + c)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    nlinarith [mul_nonneg hb hc, sq_nonneg b]
  exact (le_abs_self a).trans (by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nonneg]
    exact Real.sqrt_le_sqrt hsq)

/-! ### 3. Global `L²` Bound for Everywhere-Positive Potentials -/

/-- Explicit `√2` uniform-in-time `L²(ℝⁿ)` bound for any weak solution of `u_tt - Δu + V(x) u = 0`
when `V(x) > 0` everywhere on `ℝⁿ` and `∫ |u₁(x)|² / V(x) dx < ∞`. -/
theorem IsWaveWeakSolution.l2_le_sqrt_two {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 < V x) {u₀ : H1Space n} {u₁ : L2Space n}
    (hu₁ : Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume)
    {u : ℝ → H1Space n} (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
      Real.sqrt 2 * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Set.univ u₁) := by
  have hap := waveTimePrimitive_apriori_le hV hu₁ hu ht
  have hgrad_nonneg : 0 ≤ ‖SobolevGreen.w1pGradL2 (waveTimePrimitive u t)‖ ^ 2 := sq_nonneg _
  have hpot_nonneg : 0 ≤ ⟪SobolevGreen.mulBoundedContL2 V
      (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)),
      SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ :=
    SobolevGreen.inner_mulBoundedContL2_self_nonneg (fun x ↦ (hV x).le) _
  have hsq_norm : invPotentialNorm V Set.univ u₁ ^ 2 = invPotentialIntegral V Set.univ u₁ :=
    invPotentialNorm_sq (fun x _ ↦ (hV x).le) u₁
  refine le_sqrt_two_mul_add_of_half_sq_le (norm_nonneg _)
    (invPotentialNorm_nonneg V Set.univ u₁) ?_
  linarith

/-- Explicit `√2` uniform-in-time `L²(ℝⁿ)` bound for the canonical solution `waveSolution V u₀ u₁`
under whole-space positivity `V(x) > 0` and inverse-potential integrability of `u₁`. -/
theorem waveSolution_l2_le_sqrt_two {n : ℕ} (V : BoundedPotential n)
    (hV : ∀ x, 0 < V x) (u₀ : H1Space n) {u₁ : L2Space n}
    (hu₁ : Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume) {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevGreen.w1pValueL2 (waveSolution V u₀ u₁ t)‖ ≤
      Real.sqrt 2 * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Set.univ u₁) :=
  (isWaveWeakSolution_waveSolution V u₀ u₁).l2_le_sqrt_two hV hu₁ ht

/-- **Global Potential Wave `L²` Bound**: if `V ∈ BC(ℝⁿ)` satisfies `V(x) > 0` for all `x ∈ ℝⁿ`,
there exists a uniform constant `C > 0` such that for every `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)` with
`∫ |u₁(x)|² / V(x) dx < ∞`, every weak solution `u` satisfies
`‖u(t)‖_{L²} ≤ C (‖u₀‖_{L²} + I₀)` for all `t ≥ 0`. -/
theorem wave_l2_bound_global {n : ℕ} (V : BoundedPotential n) (hV : ∀ x, 0 < V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume →
      ∀ u : ℝ → H1Space n, IsWaveWeakSolution V u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Set.univ u₁) :=
  ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos, fun _ _ hu₁ _ hu _ ht ↦
    hu.l2_le_sqrt_two hV hu₁ ht⟩

/-! ### 4. Klein–Gordon, Gaussian, and Algebraic Potential Benchmark Families -/

/-- Constant Klein–Gordon potential `V(x) = m²` in `BC(ℝⁿ)`. -/
def kleinGordonPotential (n : ℕ) (m : ℝ) : BoundedPotential n :=
  BoundedContinuousFunction.const (Space n) (m ^ 2)

/-- Unapplied definition of `kleinGordonPotential`. -/
theorem kleinGordonPotential_def (n : ℕ) (m : ℝ) :
    kleinGordonPotential n m = BoundedContinuousFunction.const (Space n) (m ^ 2) := by rfl

/-- Pointwise evaluation `kleinGordonPotential n m x = m ^ 2`. -/
@[simp] theorem kleinGordonPotential_apply (n : ℕ) (m : ℝ) (x : Space n) :
    kleinGordonPotential n m x = m ^ 2 := by rfl

/-- Strict positivity of `kleinGordonPotential n m` whenever `m > 0`. -/
theorem kleinGordonPotential_pos {n : ℕ} {m : ℝ} (hm : 0 < m) (x : Space n) :
    0 < kleinGordonPotential n m x := by
  rw [kleinGordonPotential_apply]; positivity

/-- Automatic whole-space integrability of `|u₁(x)|² / m²` for every `u₁ ∈ L²(ℝⁿ)`. -/
theorem integrable_sq_div_kleinGordonPotential (n : ℕ) (m : ℝ) (u₁ : L2Space n) :
    Integrable (fun x ↦ |u₁ x| ^ 2 / kleinGordonPotential n m x) volume := by
  have hint : Integrable (fun x ↦ |u₁ x| ^ 2) (volume : Measure (Space n)) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp u₁).integrable_norm_pow two_ne_zero
  simpa only [kleinGordonPotential_apply] using hint.div_const (m ^ 2)

/-- Exact evaluation `I₀ = ‖u₁‖_{L²} / m` of the inverse-potential norm for the Klein–Gordon
potential `V(x) = m²` (`m > 0`). -/
theorem invPotentialNorm_kleinGordonPotential {n : ℕ} {m : ℝ} (hm : 0 < m) (u₁ : L2Space n) :
    invPotentialNorm (kleinGordonPotential n m) Set.univ u₁ = ‖u₁‖ / m := by
  have hnorm_sq : ∫ x, |u₁ x| ^ 2 = ‖u₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs]
  rw [invPotentialNorm_def, invPotentialIntegral_univ]
  simp only [kleinGordonPotential_apply]
  rw [integral_div, hnorm_sq, ← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg u₁) hm.le)]

/-- Unconditional uniform-in-time `L²` bound `‖u(t)‖_{L²} ≤ C (‖u₀‖_{L²} + ‖u₁‖_{L²} / m)` for all
`(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)` in the Klein–Gordon case `V(x) = m²` (`m > 0`). -/
theorem kleinGordon_wave_l2_bound {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n) (u : ℝ → H1Space n),
      IsWaveWeakSolution (kleinGordonPotential n m) u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ + ‖u₁‖ / m) := by
  obtain ⟨C, hC, hbound⟩ := wave_l2_bound_global (kleinGordonPotential n m)
    (kleinGordonPotential_pos hm)
  refine ⟨C, hC, fun u₀ u₁ u hu t ht ↦ ?_⟩
  simpa only [invPotentialNorm_kleinGordonPotential hm u₁] using
    hbound u₀ u₁ (integrable_sq_div_kleinGordonPotential n m u₁) u hu t ht

/-- Rapidly decaying Gaussian potential `V(x) = exp(-‖x‖²)` in `BC(ℝⁿ)`. -/
def gaussianPotential (n : ℕ) : BoundedPotential n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Space n ↦ Real.exp (-‖x‖ ^ 2))
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])

/-- Unapplied definition of `gaussianPotential`. -/
theorem gaussianPotential_def (n : ℕ) :
    gaussianPotential n = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Space n ↦ Real.exp (-‖x‖ ^ 2))
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg) 1 (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])) := by rfl

/-- Pointwise evaluation `gaussianPotential n x = Real.exp (-‖x‖ ^ 2)`. -/
@[simp] theorem gaussianPotential_apply (n : ℕ) (x : Space n) :
    gaussianPotential n x = Real.exp (-‖x‖ ^ 2) := by rfl

/-- Strict positivity `0 < gaussianPotential n x` on all of `ℝⁿ`. -/
theorem gaussianPotential_pos (n : ℕ) (x : Space n) : 0 < gaussianPotential n x := by
  rw [gaussianPotential_apply]; exact Real.exp_pos _

/-- Uniform upper bound `gaussianPotential n x ≤ 1` on `ℝⁿ`. -/
theorem gaussianPotential_le_one (n : ℕ) (x : Space n) : gaussianPotential n x ≤ 1 := by
  rw [gaussianPotential_apply]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])

/-- Exterior smallness `gaussianPotential n x ≤ exp(-L²)` for `‖x‖ ≥ L ≥ 0`. -/
theorem gaussianPotential_le_exp_neg_sq {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {x : Space n}
    (hx : L ≤ ‖x‖) : gaussianPotential n x ≤ Real.exp (-L ^ 2) := by
  rw [gaussianPotential_apply]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Pointwise identity `|u₁(x)|² / exp(-‖x‖²) = exp(‖x‖²) |u₁(x)|²` for the Gaussian potential. -/
theorem sq_div_gaussianPotential (n : ℕ) (u₁ : L2Space n) (x : Space n) :
    |u₁ x| ^ 2 / gaussianPotential n x = Real.exp (‖x‖ ^ 2) * |u₁ x| ^ 2 := by
  rw [gaussianPotential_apply, Real.exp_neg, div_inv_eq_mul, mul_comm]

/-- Uniform-in-time `L²` bound for the Gaussian potential `V(x) = exp(-‖x‖²)` under exponential
weighted integrability `∫ exp(‖x‖²) |u₁(x)|² dx < ∞`. -/
theorem gaussian_wave_l2_bound (n : ℕ) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Integrable (fun x ↦ Real.exp (‖x‖ ^ 2) * |u₁ x| ^ 2) volume →
      ∀ u : ℝ → H1Space n, IsWaveWeakSolution (gaussianPotential n) u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ +
            Real.sqrt (∫ x, Real.exp (‖x‖ ^ 2) * |u₁ x| ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := wave_l2_bound_global (gaussianPotential n) (gaussianPotential_pos n)
  refine ⟨C, hC, fun u₀ u₁ hu₁ u hu t ht ↦ ?_⟩
  have hfun : (fun x ↦ |u₁ x| ^ 2 / gaussianPotential n x) =
      fun x ↦ Real.exp (‖x‖ ^ 2) * |u₁ x| ^ 2 := by
    ext x; exact sq_div_gaussianPotential n u₁ x
  have hb := hbound u₀ u₁ (hfun.symm ▸ hu₁) u hu t ht
  rwa [invPotentialNorm_def, invPotentialIntegral_univ, hfun] at hb

/-- Algebraically decaying Japanese-bracket potential `V(x) = (1 + ‖x‖²) ^ (-α / 2)` (`α > 0`) in
`BC(ℝⁿ)`. -/
def algebraicPotential (n : ℕ) (α : ℝ) (hα : 0 < α) : BoundedPotential n :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Space n ↦ (1 + ‖x‖ ^ 2) ^ (-α / 2))
    ((Continuous.add continuous_const ((continuous_pow 2).comp continuous_norm)).rpow_const
      fun x ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖))))
    1 fun x ↦ by
      have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (-α / 2) :=
        Real.rpow_pos_of_pos (by positivity) (-α / 2)
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)

/-- Unapplied definition of `algebraicPotential`. -/
theorem algebraicPotential_def (n : ℕ) (α : ℝ) (hα : 0 < α) :
    algebraicPotential n α hα = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Space n ↦ (1 + ‖x‖ ^ 2) ^ (-α / 2))
      ((Continuous.add continuous_const ((continuous_pow 2).comp continuous_norm)).rpow_const
        fun x ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖))))
      1 (fun x ↦ by
        have hpos : 0 < (1 + ‖x‖ ^ 2) ^ (-α / 2) :=
          Real.rpow_pos_of_pos (by positivity) (-α / 2)
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)) :=
  by rfl

/-- Pointwise evaluation `algebraicPotential n α hα x = (1 + ‖x‖ ^ 2) ^ (-α / 2)`. -/
@[simp] theorem algebraicPotential_apply (n : ℕ) (α : ℝ) (hα : 0 < α) (x : Space n) :
    algebraicPotential n α hα x = (1 + ‖x‖ ^ 2) ^ (-α / 2) := by rfl

/-- Strict positivity `0 < algebraicPotential n α hα x` on all of `ℝⁿ`. -/
theorem algebraicPotential_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (x : Space n) :
    0 < algebraicPotential n α hα x := by
  rw [algebraicPotential_apply]
  exact Real.rpow_pos_of_pos (by positivity) (-α / 2)

/-- Pointwise identity `|u₁(x)|² / (1 + ‖x‖²)^(-α/2) = (1 + ‖x‖²)^(α/2) |u₁(x)|²`. -/
theorem sq_div_algebraicPotential {n : ℕ} {α : ℝ} (hα : 0 < α) (u₁ : L2Space n) (x : Space n) :
    |u₁ x| ^ 2 / algebraicPotential n α hα x = (1 + ‖x‖ ^ 2) ^ (α / 2) * |u₁ x| ^ 2 := by
  have hbase : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  rw [algebraicPotential_apply, show -α / 2 = -(α / 2) by ring, Real.rpow_neg hbase,
    div_inv_eq_mul, mul_comm]

/-- Uniform-in-time `L²` bound for the algebraic potential `V(x) = (1 + ‖x‖²) ^ (-α / 2)`
(`α > 0`) under polynomial weighted integrability `∫ (1 + ‖x‖²)^(α/2) |u₁(x)|² dx < ∞`. -/
theorem algebraic_wave_l2_bound {n : ℕ} {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Integrable (fun x ↦ (1 + ‖x‖ ^ 2) ^ (α / 2) * |u₁ x| ^ 2) volume →
      ∀ u : ℝ → H1Space n, IsWaveWeakSolution (algebraicPotential n α hα) u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ +
            Real.sqrt (∫ x, (1 + ‖x‖ ^ 2) ^ (α / 2) * |u₁ x| ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := wave_l2_bound_global (algebraicPotential n α hα)
    (algebraicPotential_pos hα)
  refine ⟨C, hC, fun u₀ u₁ hu₁ u hu t ht ↦ ?_⟩
  have hfun : (fun x ↦ |u₁ x| ^ 2 / algebraicPotential n α hα x) =
      fun x ↦ (1 + ‖x‖ ^ 2) ^ (α / 2) * |u₁ x| ^ 2 := by
    ext x; exact sq_div_algebraicPotential hα u₁ x
  have hb := hbound u₀ u₁ (hfun.symm ▸ hu₁) u hu t ht
  rwa [invPotentialNorm_def, invPotentialIntegral_univ, hfun] at hb

/-! ### 5. Localized Potential Wave `L²` Bound and Small-Ball Non-Vacuity (`n = 1`) -/

/-- Explicit `√2` uniform-in-time `L²(ℝⁿ)` bound for any weak solution under open-set localized
positivity `V > 0` on `Ω`, global nonnegativity `V ≥ 0`, `essSupportL2 u₁ ⊆ Ω`, and
`∫_Ω |u₁(x)|² / V(x) dx < ∞`. -/
theorem IsWaveWeakSolution.localized_l2_le_sqrt_two {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ : H1Space n} {u₁ : L2Space n} (hsupp : essSupportL2 u₁ ⊆ Ω)
    (hu₁ : IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume)
    {u : ℝ → H1Space n} (hu : IsWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
      Real.sqrt 2 * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Ω u₁) := by
  have hap := waveTimePrimitive_localized_apriori_le hΩ hV_pos hV_nonneg hsupp hu₁ hu ht
  have hgrad_nonneg : 0 ≤ ‖SobolevGreen.w1pGradL2 (waveTimePrimitive u t)‖ ^ 2 := sq_nonneg _
  have hpot_nonneg : 0 ≤ ⟪SobolevGreen.mulBoundedContL2 V
      (SobolevGreen.w1pValueL2 (waveTimePrimitive u t)),
      SobolevGreen.w1pValueL2 (waveTimePrimitive u t)⟫_ℝ :=
    SobolevGreen.inner_mulBoundedContL2_self_nonneg hV_nonneg _
  have hsq_norm : invPotentialNorm V Ω u₁ ^ 2 = invPotentialIntegral V Ω u₁ :=
    invPotentialNorm_sq (fun x _ ↦ hV_nonneg x) u₁
  refine le_sqrt_two_mul_add_of_half_sq_le (norm_nonneg _)
    (invPotentialNorm_nonneg V Ω u₁) ?_
  linarith

/-- **Localized Potential Wave `L²` Bound**: for an open set `Ω ⊆ ℝⁿ` and `V ∈ BC(ℝⁿ)` with
`V(x) > 0` on `Ω` and `V(x) ≥ 0` on `ℝⁿ`, there exists a uniform constant `C > 0` such that for
every `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)` with `essSupportL2 u₁ ⊆ Ω` and
`∫_Ω |u₁(x)|² / V(x) dx < ∞`, every weak solution `u` satisfies
`‖u(t)‖_{L²} ≤ C (‖u₀‖_{L²} + J₀)` for all `t ≥ 0`. -/
theorem wave_l2_bound_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (V : BoundedPotential n) (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      essSupportL2 u₁ ⊆ Ω →
      IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume →
      ∀ u : ℝ → H1Space n, IsWaveWeakSolution V u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Ω u₁) :=
  ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos, fun _ _ hsupp hu₁ _ hu _ ht ↦
    hu.localized_l2_le_sqrt_two hΩ hV_pos hV_nonneg hsupp hu₁ ht⟩

/-- Distributional-support formulation of `wave_l2_bound_localized` using
`Distribution.dsupport (l2Distribution u₁) ⊆ Ω`. -/
theorem wave_l2_bound_localized_dsupport {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (V : BoundedPotential n) (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Distribution.dsupport (l2Distribution u₁) ⊆ Ω →
      IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume →
      ∀ u : ℝ → H1Space n, IsWaveWeakSolution V u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Ω u₁) := by
  obtain ⟨C, hC, hbound⟩ := wave_l2_bound_localized hΩ V hV_pos hV_nonneg
  refine ⟨C, hC, fun u₀ u₁ hdsupp hu₁ u hu t ht ↦ hbound u₀ u₁ ?_ hu₁ u hu t ht⟩
  rwa [← dsupport_l2Distribution_eq]

/-- Small-ball specialization of `wave_l2_bound_localized` to `Ω = Metric.ball 0 ε`. -/
theorem wave_l2_bound_small_ball {n : ℕ} (ε : ℝ) (V : BoundedPotential n)
    (hV_pos : ∀ x ∈ Metric.ball (0 : Space n) ε, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      essSupportL2 u₁ ⊆ Metric.ball (0 : Space n) ε →
      IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) (Metric.ball (0 : Space n) ε) volume →
      ∀ u : ℝ → H1Space n, IsWaveWeakSolution V u₀ u₁ u →
      ∀ t ≥ 0,
        ‖SobolevGreen.w1pValueL2 (u t)‖ ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ +
            invPotentialNorm V (Metric.ball (0 : Space n) ε) u₁) :=
  wave_l2_bound_localized Metric.isOpen_ball V hV_pos hV_nonneg

/-- Compactly supported radial tent potential `V(x) = max 0 (ε - ‖x‖)` in `BC(ℝⁿ)` (`ε > 0`),
strictly positive inside `Metric.ball 0 ε` and identically zero outside `Metric.ball 0 ε`. -/
def smallBallBumpPotential (n : ℕ) (ε : ℝ) (hε : 0 < ε) : BoundedPotential n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Space n ↦ max 0 (ε - ‖x‖))
    (continuous_const.max (continuous_const.sub continuous_norm)) ε fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (ε - ‖x‖))]
      exact max_le hε.le (sub_le_self ε (norm_nonneg x))

/-- Unapplied definition of `smallBallBumpPotential`. -/
theorem smallBallBumpPotential_def (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    smallBallBumpPotential n ε hε = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Space n ↦ max 0 (ε - ‖x‖))
      (continuous_const.max (continuous_const.sub continuous_norm)) ε (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (ε - ‖x‖))]
        exact max_le hε.le (sub_le_self ε (norm_nonneg x))) := by rfl

/-- Pointwise evaluation `smallBallBumpPotential n ε hε x = max 0 (ε - ‖x‖)`. -/
@[simp] theorem smallBallBumpPotential_apply (n : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Space n) :
    smallBallBumpPotential n ε hε x = max 0 (ε - ‖x‖) := by rfl

/-- Global nonnegativity of `smallBallBumpPotential`. -/
theorem smallBallBumpPotential_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Space n) :
    0 ≤ smallBallBumpPotential n ε hε x := by
  rw [smallBallBumpPotential_apply]; exact le_max_left 0 (ε - ‖x‖)

/-- Strict positivity of `smallBallBumpPotential` on `Metric.ball 0 ε`. -/
theorem smallBallBumpPotential_pos_on_ball {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : Space n}
    (hx : x ∈ Metric.ball (0 : Space n) ε) : 0 < smallBallBumpPotential n ε hε x := by
  rw [smallBallBumpPotential_apply]
  have hnorm : ‖x‖ < ε := by simpa [dist_zero_right] using hx
  exact lt_max_of_lt_right (sub_pos.mpr hnorm)

/-- Identical vanishing of `smallBallBumpPotential` outside `Metric.ball 0 ε`. -/
theorem smallBallBumpPotential_eq_zero_of_notMem_ball {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : Space n}
    (hx : x ∉ Metric.ball (0 : Space n) ε) : smallBallBumpPotential n ε hε x = 0 := by
  rw [smallBallBumpPotential_apply]
  have hnorm : ε ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact max_eq_left (sub_nonpos.mpr hnorm)

/-- Concrete nonzero initial displacement `u₀ ∈ H¹(ℝ¹)` obtained from the 1D Gaussian
benchmark. -/
def gaussianInitialDisplacement1D : H1Space 1 :=
  have : Nontrivial (Space 1) := nontrivial_space le_rfl
  SobolevGreen.w22ToW1p (TauCeti.LaplacianH2Space.gaussianH2 (E := Space 1)).toWkp

/-- Unapplied definition of `gaussianInitialDisplacement1D`. -/
theorem gaussianInitialDisplacement1D_def :
    gaussianInitialDisplacement1D =
      (let _ : Nontrivial (Space 1) := nontrivial_space le_rfl
       SobolevGreen.w22ToW1p (TauCeti.LaplacianH2Space.gaussianH2 (E := Space 1)).toWkp) := by rfl

/-- Concrete nonzero initial velocity `u₁ = 1_{B(0, ε / 4)} ∈ L²(ℝ¹)` supported inside
`Metric.ball 0 (ε / 2)`. -/
def smallBallInitialVelocity (ε : ℝ) (hε : 0 < ε) : L2Space 1 :=
  MeasureTheory.indicatorConstLp 2
    (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : Space 1) (ε / 4)))
    (by
      have hpos : 0 < ε / 4 := by positivity
      exact (MeasureTheory.measure_ball_lt_top (x := (0 : Space 1)) (r := ε / 4)).ne)
    (1 : ℝ)

/-- Unapplied definition of `smallBallInitialVelocity`. -/
theorem smallBallInitialVelocity_def (ε : ℝ) (hε : 0 < ε) :
    smallBallInitialVelocity ε hε = MeasureTheory.indicatorConstLp 2
      (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : Space 1) (ε / 4)))
      (MeasureTheory.measure_ball_lt_top (x := (0 : Space 1)) (r := ε / 4)).ne (1 : ℝ) := by rfl

/-- **Low-Dimensional (`n = 1`) Joint Non-Vacuity for Localized Small-Ball Potentials**: for every
`ε > 0`, the compactly supported tent potential `V = smallBallBumpPotential 1 ε hε` and nonzero
initial data `(gaussianInitialDisplacement1D, smallBallInitialVelocity ε hε)` jointly satisfy all
hypotheses of the localized wave `L²` theorem on `Metric.ball 0 (ε / 2)` while `V` vanishes
identically outside `Metric.ball 0 ε` (including at an explicit exterior point). -/
theorem smallBall_wave_nonvacuous_dim_one {ε : ℝ} (hε : 0 < ε) :
    let V := smallBallBumpPotential 1 ε hε
    let u₀ := gaussianInitialDisplacement1D
    let u₁ := smallBallInitialVelocity ε hε
    let Bhalf := Metric.ball (0 : Space 1) (ε / 2)
    (V ≠ 0 ∧ (∀ x, 0 ≤ V x) ∧ (∀ x ∈ Bhalf, 0 < V x) ∧
      (∀ x ∉ Metric.ball (0 : Space 1) ε, V x = 0) ∧
      ∃ x_out : Space 1, x_out ∉ Metric.ball (0 : Space 1) ε ∧ V x_out = 0) ∧
    (u₀ ≠ 0 ∧ u₁ ≠ 0) ∧
    essSupportL2 u₁ ⊆ Bhalf ∧
    IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Bhalf volume ∧
    ∃ C > 0, ∀ t ≥ 0,
      ‖SobolevGreen.w1pValueL2 (waveSolution V u₀ u₁ t)‖ ≤
        C * (‖SobolevGreen.w1pValueL2 u₀‖ + invPotentialNorm V Bhalf u₁) := by
  intro V u₀ u₁ Bhalf
  have hBhalf_sub : Bhalf ⊆ Metric.ball (0 : Space 1) ε :=
    Metric.ball_subset_ball (by linarith)
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    have hv0 : V 0 = 0 := by rw [h0]; rfl
    have hv0' : V 0 = ε := by simp [V, smallBallBumpPotential_apply, max_eq_right hε.le]
    linarith
  have hV_pos_half : ∀ x ∈ Bhalf, 0 < V x := fun x hx ↦
    smallBallBumpPotential_pos_on_ball hε (hBhalf_sub hx)
  let e₀ : Space 1 := EuclideanSpace.single ⟨0, zero_lt_one⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x_out : Space 1 := ε • e₀
  have hx_out_notMem : x_out ∉ Metric.ball (0 : Space 1) ε := by
    simp [x_out, Metric.mem_ball, dist_zero_right, norm_smul, he₀_norm, abs_of_pos hε]
  have hu₀_ne : u₀ ≠ 0 := by
    have : Nontrivial (Space 1) := nontrivial_space le_rfl
    intro h0
    have hval : SobolevGreen.h2ValueL2 (TauCeti.LaplacianH2Space.gaussianH2 (E := Space 1)) =
        SobolevGreen.h2ValueL2 0 := by
      rw [map_zero, SobolevGreen.h2ValueL2_apply, ← SobolevGreen.w1pValueL2_w22ToW1p,
        ← gaussianInitialDisplacement1D_def, ← show u₀ = gaussianInitialDisplacement1D from rfl,
        h0, map_zero]
    exact TauCeti.LaplacianH2Space.gaussianH2_ne_zero (E := Space 1)
      (SobolevGreen.injective_h2ValueL2 hval)
  let Bquarter := Metric.ball (0 : Space 1) (ε / 4)
  have hquarter_pos : 0 < ε / 4 := by positivity
  have hmeas_pos : 0 < (volume : Measure (Space 1)) Bquarter :=
    Metric.measure_ball_pos volume 0 hquarter_pos
  have hu₁_ne : u₁ ≠ 0 := by
    refine norm_ne_zero_iff.mp ?_
    rw [show u₁ = smallBallInitialVelocity ε hε from rfl, smallBallInitialVelocity_def,
      MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    have hreal_pos : 0 < (volume : Measure (Space 1)).real Bquarter :=
      ENNReal.toReal_pos hmeas_pos.ne' MeasureTheory.measure_ball_lt_top.ne
    exact ne_of_gt (mul_pos (by simp) (Real.rpow_pos_of_pos hreal_pos _))
  have hsupp : essSupportL2 u₁ ⊆ Bhalf := by
    refine (essSupportL2_subset_of_isClosed (S := Metric.closedBall (0 : Space 1) (ε / 4))
      Metric.isClosed_closedBall ?_).trans (Metric.closedBall_subset_ball (by linarith))
    have hnotMem := MeasureTheory.indicatorConstLp_coeFn_notMem (p := 2)
      (hs := (Metric.isOpen_ball.measurableSet : MeasurableSet Bquarter))
      (hμs := (MeasureTheory.measure_ball_lt_top (μ := (volume : Measure (Space 1)))
        (x := (0 : Space 1)) (r := ε / 4)).ne)
      (c := (1 : ℝ))
    rw [show u₁ = smallBallInitialVelocity ε hε from rfl, smallBallInitialVelocity_def]
    filter_upwards [hnotMem] with x hx hx_cb
    exact hx (fun hx_b ↦ hx_cb (Metric.ball_subset_closedBall hx_b))
  have hu₁_int : IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Bhalf volume := by
    have hint_u₁ : IntegrableOn (fun x ↦ |u₁ x| ^ 2) Bhalf volume := by
      have hwhole : Integrable (fun x ↦ |u₁ x| ^ 2) (volume : Measure (Space 1)) := by
        simpa only [Real.norm_eq_abs] using (Lp.memLp u₁).integrable_norm_pow two_ne_zero
      exact hwhole.integrableOn
    refine (hint_u₁.div_const (ε / 2)).mono' ?_ ?_
    · exact ((((Lp.aestronglyMeasurable u₁).aemeasurable.norm.pow_const 2).congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])).div
        V.continuous.measurable.aemeasurable).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet Bhalf)]
        with x hx
      have hVx_ge : ε / 2 ≤ V x := by
        have hnorm : ‖x‖ < ε / 2 := by simpa [Bhalf, dist_zero_right] using hx
        rw [show V = smallBallBumpPotential 1 ε hε from rfl, smallBallBumpPotential_apply]
        exact le_max_of_le_right (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
        (smallBallBumpPotential_nonneg hε x))]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hVx_ge
  obtain ⟨C, hC, hbound⟩ := wave_l2_bound_localized (Ω := Bhalf) Metric.isOpen_ball V hV_pos_half
    (smallBallBumpPotential_nonneg hε)
  refine ⟨⟨hV_ne, smallBallBumpPotential_nonneg hε, hV_pos_half,
    fun x hx ↦ smallBallBumpPotential_eq_zero_of_notMem_ball hε hx,
    ⟨x_out, hx_out_notMem, smallBallBumpPotential_eq_zero_of_notMem_ball hε hx_out_notMem⟩⟩,
    ⟨hu₀_ne, hu₁_ne⟩, hsupp, hu₁_int,
    ⟨C, hC, fun t ht ↦ hbound u₀ u₁ hsupp hu₁_int (waveSolution V u₀ u₁)
      (isWaveWeakSolution_waveSolution V u₀ u₁) t ht⟩⟩

end Papers.arxiv_2211_03389

end

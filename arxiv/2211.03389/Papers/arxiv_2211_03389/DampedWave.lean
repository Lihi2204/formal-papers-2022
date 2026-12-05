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

public import Papers.arxiv_2211_03389.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fast Energy and `L²` Decay for Damped Potential Wave Equations (`arXiv:2211.03389v1`)

Multiplier identities, time-weighted equipartition estimates, time-primitive elliptic absorption,
and algebraic `O((1 + t)⁻²)` total-energy and `O((1 + t)⁻¹)` `L²` decay for the damped wave
equation `u_tt - Δu + V(x) u + u_t = 0` on `ℝⁿ` with global and localized bounded continuous
potentials (`arXiv:2211.03389v1`), together with `L¹` comparison and sharpness counterexamples,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03389.dampedWave_energy_dissipation`,
  `Papers.arxiv_2211_03389.dampedWave_equipartition_eq`,
  `Papers.arxiv_2211_03389.dampedWave_equipartition_le`: energy dissipation and equipartition.
- `Papers.arxiv_2211_03389.dampedWaveInitialI0Sq`,
  `Papers.arxiv_2211_03389.dampedWaveInitialI0`,
  `Papers.arxiv_2211_03389.dampedWave_norm_and_energy_integral_le`: initial multiplier `I₀` and
  uniform `L²` / integrated-energy bounds.
- `Papers.arxiv_2211_03389.dampedWave_weighted_energy_eq`,
  `Papers.arxiv_2211_03389.dampedWave_weighted_equipartition_eq`,
  `Papers.arxiv_2211_03389.dampedWave_weighted_stiffness_and_velocity_le`,
  `Papers.arxiv_2211_03389.dampedWave_quadratic_energy_and_linear_l2_le`: `(1 + s)`-weighted and
  `(1 + t)²`-weighted multiplier estimates.
- `Papers.arxiv_2211_03389.dampedWave_timePrimitive_energy_eq`,
  `Papers.arxiv_2211_03389.dampedWave_timePrimitive_apriori_le`,
  `Papers.arxiv_2211_03389.dampedWave_integral_l2_sq_le`: time-primitive `1 / V(x)` absorption.
- `Papers.arxiv_2211_03389.dampedWave_fast_decay_global`,
  `Papers.arxiv_2211_03389.dampedWave_l1_norm_le_of_integrable_potential`,
  `Papers.arxiv_2211_03389.exists_dampedWave_finite_K0_not_integrable_l1`: global fast decay,
  `L¹` bound for `V ∈ L¹(ℝⁿ)`, and sharpness counterexample in `L²(ℝ) \ L¹(ℝ)`.
- `Papers.arxiv_2211_03389.dampedWave_fast_decay_localized`,
  `Papers.arxiv_2211_03389.dampedWave_fast_decay_open_support`,
  `Papers.arxiv_2211_03389.dampedWave_fast_decay_open_support_dsupport`,
  `Papers.arxiv_2211_03389.existsUnique_dampedWave_weak_solution`,
  `Papers.arxiv_2211_03389.exists_localized_dampedWave_nonvacuous`: well-posedness, localized
  fast decay under repaired hypotheses, and intended-domain inhabitation.

## Source correspondence

- `main.tex` lines 132–179, 325–435 (labels `\label{t11}`, `\label{00-w}`–`\label{16-w}`, and
  Remark 1.2): damped potential wave fast energy
  and `L²` decay, intermediate multiplier lemmas, and `L¹` integrability comparison.

## Formalization notes

- For `main.tex` lines 167–174, assuming only
  `supp(u₁ + u₀) ⊆ closure Ω` for an arbitrary open set `Ω` without `volume (frontier Ω) = 0` or
  `supp(u₁ + u₀) ⊆ Ω` is insufficient (see `Papers/arxiv_2211_03389/README.md` under
  `## Formalization Notes`, and `BoundaryErrata.lean`); both sharp repaired statements are proved
  here.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03389

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal Real
  RealInnerProductSpace Topology

/-! ### 1. Unweighted Energy Dissipation and Equipartition Estimates -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  by nlinarith
private lemma mul_le_half_add_sq {a b c : ℝ} (h : c ≤ a * b) :
    c ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
private lemma i0sq_nonneg_arith {a b E0 ip : ℝ} (hE : a ^ 2 ≤ 2 * E0) (hcs : -ip ≤ a * b) :
    0 ≤ 3 * E0 + (1 / 2 : ℝ) * b ^ 2 + ip := by nlinarith [sq_nonneg (a - b), sq_nonneg a]
private lemma i0sq_le_initial_arith {a b c E0 ip nv : ℝ}
    (hE : E0 ≤ ((1 + nv) / 2) * (a ^ 2 + b ^ 2 + c ^ 2)) (hcs : ip ≤ b * a) :
    3 * E0 + (1 / 2 : ℝ) * a ^ 2 + ip ≤ ((5 + 3 * nv) / 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (b - a), sq_nonneg c]
private lemma fast_decay_combine {qEt nutSq t nv a b c K2 E0 I0Sq ip0 intU : ℝ}
    (_ht : 0 ≤ t) (hnv : 0 ≤ nv) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hK2 : 0 ≤ K2)
    (hq : qEt ≤ 9 * E0 + 6 * I0Sq + ip0 + intU)
    (hl : ((1 + t) / 4) * nutSq ≤ 6 * E0 + 5 * I0Sq + ip0 + intU)
    (hint : intU ≤ (1 / 2) * a + K2) (hE0 : E0 ≤ ((1 + nv) / 2) * (a + b + c))
    (hI0 : I0Sq ≤ ((5 + 3 * nv) / 2) * (a + b + c)) (hip : ip0 ≤ (1 / 2) * (b + a)) :
    qEt ≤ (66 + 42 * nv) * (a + b + c + K2) ∧
      (1 + t) * nutSq ≤ (66 + 42 * nv) * (a + b + c + K2) := by constructor <;> nlinarith
private lemma weighted_eq_transfer {s1 s2 v1 v2 t nut nu0 ip0 ip1 ip2 intU : ℝ}
    (h1 : s1 = s2) (h2 : v1 = v2) (h3 : ip1 = ip2)
    (hw : s1 + (1 * (1 + t) / 2) * nut =
      v1 + (1 / 2) * nut + ((1 - 1) / 2) * nu0 + ip0 - (1 + t) * ip1 + (1 / 2) * intU) :
    s2 + ((1 + t) / 2) * nut =
      v2 + (1 / 2) * nut + ip0 - (1 + t) * ip2 + (1 / 2) * intU := by subst h1 h2 h3; linarith
private lemma quad_energy_combine {qEt wE2 wVel wStiff E0 intE I0Sq nutSq ip0 intU lUt : ℝ}
    (hq : qEt ≤ E0 + wE2) (h2wE : wE2 = wVel + wStiff) (hw_vel : wVel ≤ E0 + intE)
    (hw_stiff : wStiff + lUt ≤ 3 * E0 + 3 * intE + ip0 + (1 / 2) * nutSq + intU)
    (hintE : intE ≤ I0Sq + E0) (hnorm : nutSq ≤ 4 * I0Sq) (hlUt : 0 ≤ lUt)
    (hwStiff_nn : 0 ≤ wStiff) :
    qEt ≤ 9 * E0 + 6 * I0Sq + ip0 + intU ∧
      lUt ≤ 6 * E0 + 5 * I0Sq + ip0 + intU := by constructor <;> linarith
private lemma two_mul_one_add_energy {s e1 e2 k st : ℝ} (h1 : e1 = e2) (h2 : 2 * e2 = k + st) :
    2 * ((1 + s) * e1) = (1 + s) * k + (1 + s) * st := by
  subst h1; calc 2 * ((1 + s) * e1) = (1 + s) * (2 * e1) := by ring
    _ = (1 + s) * k + (1 + s) * st := by rw [h2]; ring
private lemma intble_on_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable f volume 0 t :=
  (hf.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
private lemma intble_one_add_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ (1 + s) * f s) volume 0 t :=
  intble_on_Ici (((continuous_const.add continuous_id).continuousOn).mul hf) ht
private lemma continuousOn_stiffness_traj {n : ℕ} (V : BoundedPotential n) {u : ℝ → H1Space n}
    (hu : ContinuousOn u (Ici 0)) :
    ContinuousOn (fun s ↦ ‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
      ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
        SobolevGreen.w1pValueL2 (u s)⟫_ℝ) (Ici 0) := by
  have hval := SobolevGreen.w1pValueL2.continuous.comp_continuousOn hu
  have hgrad := (continuous_norm.pow 2).comp_continuousOn
    (SobolevGreen.w1pGradL2.continuous.comp_continuousOn hu)
  exact hgrad.add
    (ContinuousOn.inner ((SobolevGreen.mulBoundedContL2 V).continuous.comp_continuousOn hval) hval)
private lemma continuousOn_waveVelocity_norm_sq {n : ℕ} {V : BoundedPotential n}
    {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsDampedWaveWeakSolution V u₀ u₁ u) :
    ContinuousOn (fun s ↦ ‖waveVelocity u s‖ ^ 2) (Ici 0) := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  exact (continuous_norm.pow 2).comp_continuousOn
    (hu2.continuousOn_velocity.congr fun s _ ↦ waveVelocity_eq_secondOrder u s)
private lemma neg_inner_le_norm_sq_add_quarter {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w : E) :
    -⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 + (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
  have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm v w)
  nlinarith [sq_nonneg (‖v‖ - (1 / 2 : ℝ) * ‖w‖)]
private lemma two_mul_waveTotalEnergy {n : ℕ} (V : BoundedPotential n) (w : H1Space n)
    (v : L2Space n) :
    2 * waveTotalEnergy V w v = ‖v‖ ^ 2 + (‖SobolevGreen.w1pGradL2 w‖ ^ 2 +
      ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 w),
        SobolevGreen.w1pValueL2 w⟫_ℝ) := by
  have hd := waveTotalEnergy_def V w v
  have hp := SobolevGreen.inner_mulBoundedContL2_self V (SobolevGreen.w1pValueL2 w)
  linarith
private lemma velocity_norm_sq_le_two_waveTotalEnergy {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 ≤ V x) (w : H1Space n) (v : L2Space n) :
    ‖v‖ ^ 2 ≤ 2 * waveTotalEnergy V w v := by
  have h2 := two_mul_waveTotalEnergy V w v
  have hpot := SobolevGreen.inner_mulBoundedContL2_self_nonneg hV (SobolevGreen.w1pValueL2 w)
  linarith [sq_nonneg ‖SobolevGreen.w1pGradL2 w‖]

/-- Global existence, `C([0, ∞); H¹(ℝⁿ)) ∩ C¹([0, ∞); L²(ℝⁿ))` regularity, and uniqueness on
`[0, ∞)` for weak solutions of the damped potential wave Cauchy problem
`u_tt - Δu + V(x) u + u_t = 0`. -/
theorem existsUnique_dampedWave_weak_solution {n : ℕ} (V : BoundedPotential n)
    (u₀ : H1Space n) (u₁ : L2Space n) :
    ∃ u : ℝ → H1Space n,
      IsDampedWaveWeakSolution V u₀ u₁ u ∧
      ContinuousOn u (Set.Ici 0) ∧
      ContinuousOn (waveVelocity u) (Set.Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ SobolevGreen.w1pValueL2 (u s))
        (waveVelocity u t) (Set.Ici 0) t) ∧
      ∀ v : ℝ → H1Space n, IsDampedWaveWeakSolution V u₀ u₁ v → Set.EqOn v u (Set.Ici 0) := by
  let u := dampedWaveSolution V u₀ u₁
  have hu : IsDampedWaveWeakSolution V u₀ u₁ u :=
    isDampedWaveWeakSolution_dampedWaveSolution V u₀ u₁
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  refine ⟨u, hu, hu2.continuousOn, ?_, ?_, fun v hv ↦ hv.eq_on_Ici hu⟩
  · rw [show waveVelocity u = SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u from
      funext (waveVelocity_eq_secondOrder u)]
    exact hu2.continuousOn_velocity
  · intro t ht
    rw [waveVelocity_eq_secondOrder]
    exact hu2.hasDerivWithinAt_embed ht

/-- Exact energy dissipation identity for weak solutions of `u_tt - Δu + V(x) u + u_t = 0` on
`[0, ∞)`. -/
theorem dampedWave_energy_dissipation {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ}
    (ht : 0 ≤ t) :
    waveTotalEnergy V (u t) (waveVelocity u t) + ∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2 =
      waveTotalEnergy V u₀ u₁ := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have hdiss := SecondOrderEvolution.IsWeakSolution.energy_dissipation
    (V := H1Space n) (H := L2Space n) (L₁ := SobolevGreen.shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.injective_w1pValueL2 (E := Space n))
    (SobolevGreen.inner_shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.surjective_shiftedNegLaplacianPMap (E := Space n))
    (wavePerturbation_symm V) hu2 ht
  rw [← waveTotalEnergy_eq_secondOrder, ← waveTotalEnergy_eq_secondOrder,
    ← waveVelocity_eq_secondOrder] at hdiss
  convert hdiss using 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← waveVelocity_eq_secondOrder, one_smul, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- Unweighted equipartition identity obtained by testing the damped potential wave equation
against the solution trajectory on `[0, t]`. -/
theorem dampedWave_equipartition_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ)) +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 =
      (∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2) + ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ -
        ⟪waveVelocity u t, SobolevGreen.w1pValueL2 (u t)⟫_ℝ +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have heq := SecondOrderEvolution.IsWeakSolution.equipartition_eq
    (V := H1Space n) (H := L2Space n) (L₁ := SobolevGreen.shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.injective_w1pValueL2 (E := Space n))
    (SobolevGreen.inner_shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.surjective_shiftedNegLaplacianPMap (E := Space n)) hu2 ht
  have hint1 : (∫ s in (0 : ℝ)..t, SecondOrderEvolution.stiffnessForm SobolevGreen.w1pValueL2
        (wavePerturbation V) (u s) (u s)) =
      ∫ s in (0 : ℝ)..t, (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [stiffnessForm_wavePerturbation, real_inner_self_eq_norm_sq]
  have hint2 : (∫ s in (0 : ℝ)..t,
      ‖SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u s‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [← waveVelocity_eq_secondOrder]
  rw [hint1, hint2, ← waveVelocity_eq_secondOrder u t] at heq; exact heq

/-- Absorbed unweighted equipartition inequality bounding the space-time stiffness integral plus
`(1 / 4) * ‖u(t)‖²`. -/
theorem dampedWave_equipartition_le {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ)) +
        (1 / 4 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2) + ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖waveVelocity u t‖ ^ 2 := by
  have heq := dampedWave_equipartition_eq hu ht
  have habs := neg_inner_le_norm_sq_add_quarter (waveVelocity u t) (SobolevGreen.w1pValueL2 (u t))
  linarith

/-- Quadratic initial-data multiplier functional `I₀² := 3 E(0) + (1 / 2) ‖u₀‖² + ⟪u₁, u₀⟫` for
the damped potential wave equation. -/
def dampedWaveInitialI0Sq {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : ℝ :=
  3 * waveTotalEnergy V u₀ u₁ + (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
    ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ
/-- Unapplied definition of `dampedWaveInitialI0Sq`. -/
theorem dampedWaveInitialI0Sq_def {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : dampedWaveInitialI0Sq V u₀ u₁ =
      3 * waveTotalEnergy V u₀ u₁ + (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ := by rfl
/-- Initial-data multiplier quantity `I₀ := √(3 E(0) + (1 / 2) ‖u₀‖² + ⟪u₁, u₀⟫)`. -/
def dampedWaveInitialI0 {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n) : ℝ :=
  Real.sqrt (dampedWaveInitialI0Sq V u₀ u₁)
/-- Unapplied definition of `dampedWaveInitialI0`. -/
theorem dampedWaveInitialI0_def {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : dampedWaveInitialI0 V u₀ u₁ = Real.sqrt (dampedWaveInitialI0Sq V u₀ u₁) := by
  rfl
/-- Evaluating `dampedWaveInitialI0Sq` at zero initial data gives `0`. -/
@[simp] theorem dampedWaveInitialI0Sq_zero {n : ℕ} (V : BoundedPotential n) :
    dampedWaveInitialI0Sq V 0 0 = 0 := by
  rw [dampedWaveInitialI0Sq_def, waveTotalEnergy_def, ← SobolevGreen.inner_mulBoundedContL2_self]
  simp
/-- Evaluating `dampedWaveInitialI0` at zero initial data gives `0`. -/
@[simp] theorem dampedWaveInitialI0_zero {n : ℕ} (V : BoundedPotential n) :
    dampedWaveInitialI0 V 0 0 = 0 := by
  rw [dampedWaveInitialI0_def, dampedWaveInitialI0Sq_zero, Real.sqrt_zero]
/-- Nonnegativity of `dampedWaveInitialI0Sq V u₀ u₁` when `V ≥ 0`, ensuring `dampedWaveInitialI0`
never evaluates `Real.sqrt` on negative inputs. -/
theorem dampedWaveInitialI0Sq_nonneg {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    (u₀ : H1Space n) (u₁ : L2Space n) : 0 ≤ dampedWaveInitialI0Sq V u₀ u₁ := by
  rw [dampedWaveInitialI0Sq_def]
  exact i0sq_nonneg_arith (velocity_norm_sq_le_two_waveTotalEnergy hV u₀ u₁)
    ((neg_le_abs _).trans (abs_real_inner_le_norm u₁ (SobolevGreen.w1pValueL2 u₀)))
/-- Nonnegativity of `dampedWaveInitialI0 V u₀ u₁`. -/
theorem dampedWaveInitialI0_nonneg {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : 0 ≤ dampedWaveInitialI0 V u₀ u₁ := by
  rw [dampedWaveInitialI0_def]; exact Real.sqrt_nonneg _
/-- Squaring `dampedWaveInitialI0 V u₀ u₁` recovers `dampedWaveInitialI0Sq V u₀ u₁` when `V ≥ 0`. -/
theorem dampedWaveInitialI0_sq {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    (u₀ : H1Space n) (u₁ : L2Space n) :
    dampedWaveInitialI0 V u₀ u₁ ^ 2 = dampedWaveInitialI0Sq V u₀ u₁ := by
  rw [dampedWaveInitialI0_def, Real.sq_sqrt (dampedWaveInitialI0Sq_nonneg hV u₀ u₁)]
/-- Upper bound on `dampedWaveInitialI0Sq` in terms of initial `H¹ × L²` norms and `‖V‖`. -/
theorem dampedWaveInitialI0Sq_le_initial {n : ℕ} (V : BoundedPotential n) (u₀ : H1Space n)
    (u₁ : L2Space n) : dampedWaveInitialI0Sq V u₀ u₁ ≤ ((5 + 3 * ‖V‖) / 2) *
      (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2) := by
  rw [dampedWaveInitialI0Sq_def]
  exact i0sq_le_initial_arith (waveTotalEnergy_le_initial V u₀ u₁)
    ((le_abs_self _).trans (abs_real_inner_le_norm u₁ (SobolevGreen.w1pValueL2 u₀)))

/-- Uniform `L²` bound `‖u(t)‖ ≤ 2 I₀` and integrated total-energy bound
`∫₀ᵗ E(s) ds ≤ I₀² + E(0)` for weak solutions of the damped potential wave equation. -/
theorem dampedWave_norm_and_energy_integral_le {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 ≤ V x) {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevGreen.w1pValueL2 (u t)‖ ≤ 2 * dampedWaveInitialI0 V u₀ u₁ ∧
      (∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s)) ≤
        dampedWaveInitialI0Sq V u₀ u₁ + waveTotalEnergy V u₀ u₁ := by
  have hdiss := dampedWave_energy_dissipation hu ht
  have heq_le := dampedWave_equipartition_le hu ht
  have hEt_nonneg := waveTotalEnergy_nonneg hV (u t) (waveVelocity u t)
  have hE0_nonneg := waveTotalEnergy_nonneg hV u₀ u₁
  have hint_vel_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
  have hint_vel_le : (∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2) ≤ waveTotalEnergy V u₀ u₁ := by
    linarith
  have hvel_t_le : ‖waveVelocity u t‖ ^ 2 ≤ 2 * waveTotalEnergy V u₀ u₁ := by
    have h1 := velocity_norm_sq_le_two_waveTotalEnergy hV (u t) (waveVelocity u t); linarith
  have hstiff_and_norm : (∫ s in (0 : ℝ)..t, (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ)) +
      (1 / 4 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤ dampedWaveInitialI0Sq V u₀ u₁ := by
    rw [dampedWaveInitialI0Sq_def]; linarith
  have hstiff_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
      ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
        SobolevGreen.w1pValueL2 (u s)⟫_ℝ) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ add_nonneg (sq_nonneg _)
      (SobolevGreen.inner_mulBoundedContL2_self_nonneg hV (SobolevGreen.w1pValueL2 (u s)))
  have hI0Sq_nonneg := dampedWaveInitialI0Sq_nonneg hV u₀ u₁
  constructor
  · have hsq_le : ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
        (2 * dampedWaveInitialI0 V u₀ u₁) ^ 2 := by
      rw [mul_pow, dampedWaveInitialI0_sq hV]; linarith
    exact le_of_sq_le_sq_nonneg (mul_nonneg zero_le_two (dampedWaveInitialI0_nonneg V u₀ u₁)) hsq_le
  · have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
    have hvel_int := intble_on_Ici (continuousOn_waveVelocity_norm_sq hu) ht
    have hst_int := intble_on_Ici (continuousOn_stiffness_traj V hu2.continuousOn) ht
    have hE_split : (∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s)) =
        (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..t, ‖waveVelocity u s‖ ^ 2) +
          ∫ s in (0 : ℝ)..t, (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
            ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
              SobolevGreen.w1pValueL2 (u s)⟫_ℝ)) := by
      rw [← intervalIntegral.integral_add hvel_int hst_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [waveTotalEnergy_def, SobolevGreen.inner_mulBoundedContL2_self]; ring
    rw [hE_split]; linarith [sq_nonneg ‖SobolevGreen.w1pValueL2 (u t)‖]

/-! ### 2. Time-Weighted Energy and Equipartition Multipliers -/

/-- Linearly `(1 + s)`-weighted energy identity for weak solutions of the damped potential wave
equation on `[0, ∞)`. -/
theorem dampedWave_weighted_energy_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ}
    (ht : 0 ≤ t) :
    (1 + t) * waveTotalEnergy V (u t) (waveVelocity u t) +
        ∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2 =
      waveTotalEnergy V u₀ u₁ + ∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s) := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have hw := SecondOrderEvolution.IsWeakSolution.weighted_energy_eq
    (V := H1Space n) (H := L2Space n) (L₁ := SobolevGreen.shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.injective_w1pValueL2 (E := Space n))
    (SobolevGreen.inner_shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.surjective_shiftedNegLaplacianPMap (E := Space n))
    (wavePerturbation_symm V) hu2 ht
  have hint1 : (∫ s in (0 : ℝ)..t, (1 + s) * ⟪((1 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n))
        (SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u s),
        SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u s⟫_ℝ) =
      ∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [← waveVelocity_eq_secondOrder, one_smul, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq]
  have hint2 : (∫ s in (0 : ℝ)..t,
      SecondOrderEvolution.totalEnergy SobolevGreen.w1pValueL2 (wavePerturbation V) (u s)
        (SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u s)) =
      ∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [← waveVelocity_eq_secondOrder, ← waveTotalEnergy_eq_secondOrder]
  rw [hint1, hint2, ← waveVelocity_eq_secondOrder, ← waveTotalEnergy_eq_secondOrder,
    ← waveTotalEnergy_eq_secondOrder] at hw; exact hw

/-- Linearly `(1 + s)`-weighted equipartition identity obtained by testing the damped potential
wave equation against `(1 + s) u(s)` on `[0, t]`. -/
theorem dampedWave_weighted_equipartition_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (1 + s) * (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ)) +
        ((1 + t) / 2) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 =
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2) +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 + ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ -
        (1 + t) * ⟪waveVelocity u t, SobolevGreen.w1pValueL2 (u t)⟫_ℝ +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have hw := SecondOrderEvolution.IsWeakSolution.weighted_equipartition_eq
    (V := H1Space n) (H := L2Space n) (L₁ := SobolevGreen.shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.injective_w1pValueL2 (E := Space n))
    (SobolevGreen.inner_shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.surjective_shiftedNegLaplacianPMap (E := Space n)) hu2 ht
  have hint1 : (∫ s in (0 : ℝ)..t, (1 + s) * SecondOrderEvolution.stiffnessForm
        SobolevGreen.w1pValueL2 (wavePerturbation V) (u s) (u s)) =
      ∫ s in (0 : ℝ)..t, (1 + s) * (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [stiffnessForm_wavePerturbation, real_inner_self_eq_norm_sq]
  have hint2 : (∫ s in (0 : ℝ)..t,
      (1 + s) * ‖SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u s‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [← waveVelocity_eq_secondOrder]
  have hip : ⟪SecondOrderEvolution.velocity SobolevGreen.w1pValueL2 u t,
      SobolevGreen.w1pValueL2 (u t)⟫_ℝ = ⟪waveVelocity u t, SobolevGreen.w1pValueL2 (u t)⟫_ℝ := by
    rw [← waveVelocity_eq_secondOrder u t]
  exact weighted_eq_transfer hint1 hint2 hip hw

/-- Linearly `(1 + s)`-weighted stiffness and kinetic dissipation bounds in terms of initial
energy, integrated energy, and `∫₀ᵗ ‖u(s)‖² ds`. -/
theorem dampedWave_weighted_stiffness_and_velocity_le {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 ≤ V x) {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (1 + s) * (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
          SobolevGreen.w1pValueL2 (u s)⟫_ℝ)) +
        ((1 + t) / 4) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
      3 * waveTotalEnergy V u₀ u₁ +
        3 * (∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s)) +
        ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ + (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 ∧
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2) ≤
        waveTotalEnergy V u₀ u₁ +
          ∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s) := by
  have hw_en := dampedWave_weighted_energy_eq hu ht
  have hw_eq := dampedWave_weighted_equipartition_eq hu ht
  have h1t : 0 ≤ 1 + t := by linarith
  have h1t_Et_nonneg : 0 ≤ (1 + t) * waveTotalEnergy V (u t) (waveVelocity u t) :=
    mul_nonneg h1t (waveTotalEnergy_nonneg hV (u t) (waveVelocity u t))
  have hint_wvel_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (by linarith [hs.1]) (sq_nonneg _)
  have hint_wvel_le : (∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2) ≤
      waveTotalEnergy V u₀ u₁ +
        ∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s) := by linarith
  have hvel_t_le : (1 + t) * ‖waveVelocity u t‖ ^ 2 ≤ 2 * (waveTotalEnergy V u₀ u₁ +
      ∫ s in (0 : ℝ)..t, waveTotalEnergy V (u s) (waveVelocity u s)) := by
    have hkin := mul_le_mul_of_nonneg_left
      (velocity_norm_sq_le_two_waveTotalEnergy hV (u t) (waveVelocity u t)) h1t; linarith
  have habs : -(1 + t) * ⟪waveVelocity u t, SobolevGreen.w1pValueL2 (u t)⟫_ℝ ≤
      (1 + t) * ‖waveVelocity u t‖ ^ 2 + ((1 + t) / 4) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (neg_inner_le_norm_sq_add_quarter (waveVelocity u t) (SobolevGreen.w1pValueL2 (u t))) h1t
    linarith
  have hint_u_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
  exact ⟨by linarith, hint_wvel_le⟩

/-- Quadratically weighted `(1 + t)² E(t)` and linearly weighted `((1 + t) / 4) ‖u(t)‖²` bounds
reducing fast decay to bounding `∫₀ᵗ ‖u(s)‖² ds`. -/
theorem dampedWave_quadratic_energy_and_linear_l2_le {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 ≤ V x) {u₀ : H1Space n} {u₁ : L2Space n} {u : ℝ → H1Space n}
    (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
        9 * waveTotalEnergy V u₀ u₁ + 6 * dampedWaveInitialI0Sq V u₀ u₁ +
          ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ +
          ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 ∧
      ((1 + t) / 4) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
        6 * waveTotalEnergy V u₀ u₁ + 5 * dampedWaveInitialI0Sq V u₀ u₁ +
          ⟪u₁, SobolevGreen.w1pValueL2 u₀⟫_ℝ +
          ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 := by
  obtain ⟨hnorm_le, hintE_le⟩ := dampedWave_norm_and_energy_integral_le hV hu ht
  obtain ⟨hw_stiff_le, hw_vel_le⟩ := dampedWave_weighted_stiffness_and_velocity_le hV hu ht
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have hquad0 := SecondOrderEvolution.IsWeakSolution.quadratic_weighted_energy_le
    (V := H1Space n) (H := L2Space n) (L₁ := SobolevGreen.shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.injective_w1pValueL2 (E := Space n))
    (SobolevGreen.inner_shiftedNegLaplacianPMap (E := Space n))
    (SobolevGreen.surjective_shiftedNegLaplacianPMap (E := Space n)) (wavePerturbation_symm V)
    (fun y ↦ by
      rw [one_smul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    hu2 ht
  have hEt_eq : SecondOrderEvolution.totalEnergy (V := H1Space n) (H := L2Space n)
      SobolevGreen.w1pValueL2 (wavePerturbation V) (u t)
      (SecondOrderEvolution.velocity (V := H1Space n) (H := L2Space n)
        SobolevGreen.w1pValueL2 u t) = waveTotalEnergy V (u t) (waveVelocity u t) :=
    (congrArg (SecondOrderEvolution.totalEnergy (V := H1Space n) (H := L2Space n)
      SobolevGreen.w1pValueL2 (wavePerturbation V) (u t))
      (waveVelocity_eq_secondOrder u t).symm).trans
      (waveTotalEnergy_eq_secondOrder V (u t) (waveVelocity u t)).symm
  have hquad : (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
      waveTotalEnergy V u₀ u₁ + 2 * (∫ s in (0 : ℝ)..t,
        (1 + s) * SecondOrderEvolution.totalEnergy (V := H1Space n) (H := L2Space n)
          SobolevGreen.w1pValueL2 (wavePerturbation V) (u s)
          (SecondOrderEvolution.velocity (V := H1Space n) (H := L2Space n)
            SobolevGreen.w1pValueL2 u s)) := by
    rwa [hEt_eq, (waveTotalEnergy_eq_secondOrder V u₀ u₁).symm] at hquad0
  have hwvel_int := intble_one_add_mul (continuousOn_waveVelocity_norm_sq hu) ht
  have hwst_int := intble_one_add_mul (continuousOn_stiffness_traj V hu2.continuousOn) ht
  have h2wE : 2 * (∫ s in (0 : ℝ)..t,
      (1 + s) * SecondOrderEvolution.totalEnergy (V := H1Space n) (H := L2Space n)
        SobolevGreen.w1pValueL2 (wavePerturbation V) (u s)
        (SecondOrderEvolution.velocity (V := H1Space n) (H := L2Space n)
          SobolevGreen.w1pValueL2 u s)) =
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖waveVelocity u s‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, (1 + s) * (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
          ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
            SobolevGreen.w1pValueL2 (u s)⟫_ℝ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hwvel_int hwst_int]
    refine intervalIntegral.integral_congr fun s _ ↦ two_mul_one_add_energy
      ((congrArg (SecondOrderEvolution.totalEnergy (V := H1Space n) (H := L2Space n)
        SobolevGreen.w1pValueL2 (wavePerturbation V) (u s))
        (waveVelocity_eq_secondOrder u s).symm).trans
        (waveTotalEnergy_eq_secondOrder V (u s) (waveVelocity u s)).symm)
      (two_mul_waveTotalEnergy V (u s) (waveVelocity u s))
  have hnorm_sq_le : ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤ 4 * dampedWaveInitialI0Sq V u₀ u₁ := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rwa [mul_pow, dampedWaveInitialI0_sq hV, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have h1t_norm_nonneg : 0 ≤ ((1 + t) / 4) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hw_stiff_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) * (‖SobolevGreen.w1pGradL2 (u s)‖ ^ 2 +
      ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w1pValueL2 (u s)),
        SobolevGreen.w1pValueL2 (u s)⟫_ℝ) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (by linarith [hs.1])
      (add_nonneg (sq_nonneg _)
        (SobolevGreen.inner_mulBoundedContL2_self_nonneg hV (SobolevGreen.w1pValueL2 (u s))))
  exact quad_energy_combine hquad h2wE hw_vel_le hw_stiff_le hintE_le hnorm_sq_le
    h1t_norm_nonneg hw_stiff_nonneg

/-! ### 3. Time-Primitive Elliptic Identity and `1 / V(x)` Weighted Absorption -/

/-- Variational elliptic identity satisfied by `v(t) := ∫₀ᵗ u(s) ds` for weak solutions of the
damped potential wave equation. -/
theorem dampedWave_timePrimitive_weak_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u)
    (φ : H1Space n) {t : ℝ} (ht : 0 ≤ t) :
    ⟪waveVelocity u t, SobolevGreen.w1pValueL2 φ⟫_ℝ +
        ⟪SobolevGreen.w1pValueL2 (u t), SobolevGreen.w1pValueL2 φ⟫_ℝ +
        ⟪SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u t),
          SobolevGreen.w1pGradL2 φ⟫_ℝ +
        ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)),
          SobolevGreen.w1pValueL2 φ⟫_ℝ =
      ⟪u₁ + SobolevGreen.w1pValueL2 u₀, SobolevGreen.w1pValueL2 φ⟫_ℝ := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have hw := SecondOrderEvolution.IsWeakSolution.timePrimitive_weak_eq
    (V := H1Space n) (H := L2Space n) hu2 φ ht
  have hsmul : (1 : ℝ) • SobolevGreen.w1pValueL2 u₀ = SobolevGreen.w1pValueL2 u₀ := one_smul ℝ _
  have hmul : (1 : ℝ) * ⟪SobolevGreen.w1pValueL2 (u t), SobolevGreen.w1pValueL2 φ⟫_ℝ =
      ⟪SobolevGreen.w1pValueL2 (u t), SobolevGreen.w1pValueL2 φ⟫_ℝ := one_mul _
  rw [← waveVelocity_eq_secondOrder, stiffnessForm_wavePerturbation, hsmul, hmul, ← add_assoc]
    at hw; exact hw

/-- Exact energy identity for the time primitive `v(t) := ∫₀ᵗ u(s) ds` of a weak solution to
`u_tt - Δu + V(x) u + u_t = 0`. -/
theorem dampedWave_timePrimitive_energy_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H1Space n}
    {u₁ : L2Space n} {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ}
    (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)),
          SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)⟫_ℝ +
        ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        ⟪u₁ + SobolevGreen.w1pValueL2 u₀,
          SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)⟫_ℝ := by
  have hu2 := isDampedWaveWeakSolution_iff_secondOrder.mp hu
  have heq := SecondOrderEvolution.IsWeakSolution.timePrimitive_energy_eq
    (V := H1Space n) (H := L2Space n) (wavePerturbation_symm V) hu2 ht
  have hsmul : (1 : ℝ) • SobolevGreen.w1pValueL2 u₀ = SobolevGreen.w1pValueL2 u₀ := one_smul ℝ _
  have hmul : (1 : ℝ) * (∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 := one_mul _
  rw [stiffnessForm_wavePerturbation, real_inner_self_eq_norm_sq, hsmul, hmul, mul_add,
    ← add_assoc] at heq; exact heq

/-- Localized a priori energy and `∫₀ᵗ ‖u(s)‖² ds` estimate for the time primitive
`v(t) := ∫₀ᵗ u(s) ds` when `u₁ + u₀` vanishes a.e. outside a measurable positivity region `S` of
`V`. -/
theorem dampedWave_timePrimitive_apriori_le_on {n : ℕ} {V : BoundedPotential n}
    (hV_nonneg : ∀ x, 0 ≤ V x) {S : Set (Space n)} (hS : MeasurableSet S)
    (hV_pos : ∀ x ∈ S, 0 < V x) {u₀ : H1Space n} {u₁ : L2Space n}
    (hf_out : ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∉ S → (u₁ + SobolevGreen.w1pValueL2 u₀) x = 0)
    (hf_int : IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) S volume)
    {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u t)‖ ^ 2 +
        (1 / 4 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)),
          SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)⟫_ℝ +
        ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        invPotentialIntegral V S (u₁ + SobolevGreen.w1pValueL2 u₀) := by
  have heq := dampedWave_timePrimitive_energy_eq hu ht
  have habs := (le_abs_self _).trans <|
    abs_inner_le_invPotentialIntegral_add_quarter hV_nonneg hS hV_pos hf_out hf_int
      (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t))
  linarith

/-- Global a priori estimate for the time primitive `v(t) := ∫₀ᵗ u(s) ds` when `V(x) > 0`
everywhere on `ℝⁿ` and `|u₁ + u₀|² / V` is integrable on `ℝⁿ`. -/
theorem dampedWave_timePrimitive_apriori_le {n : ℕ} {V : BoundedPotential n}
    (hV_pos : ∀ x, 0 < V x) {u₀ : H1Space n} {u₁ : L2Space n}
    (hf_int : Integrable (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) volume)
    {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u t)‖ ^ 2 +
        (1 / 4 : ℝ) * ⟪SobolevGreen.mulBoundedContL2 V
          (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)),
          SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t)⟫_ℝ +
        ∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        invPotentialIntegral V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀) :=
  dampedWave_timePrimitive_apriori_le_on (fun x ↦ (hV_pos x).le) MeasurableSet.univ
    (fun x _ ↦ hV_pos x) (Eventually.of_forall fun _ hx ↦ (hx (mem_univ _)).elim)
    (integrableOn_univ.mpr hf_int) hu ht

/-- Uniform global bound on `∫₀ᵗ ‖u(s)‖² ds` in terms of `‖u₀‖²` and `∫ |u₁ + u₀|² / V dx`. -/
theorem dampedWave_integral_l2_sq_le {n : ℕ} :
    ∃ C > 0, ∀ (V : BoundedPotential n), (∀ x, 0 < V x) →
      ∀ (u₀ : H1Space n) (u₁ : L2Space n),
        Integrable (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) volume →
        ∀ (u : ℝ → H1Space n), IsDampedWaveWeakSolution V u₀ u₁ u →
        ∀ t : ℝ, 0 ≤ t → (∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2) ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
            invPotentialIntegral V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  refine ⟨1, one_pos, fun V hV_pos u₀ u₁ hf_int u hu t ht ↦ ?_⟩
  have hap := dampedWave_timePrimitive_apriori_le hV_pos hf_int hu ht
  have hpot := SobolevGreen.inner_mulBoundedContL2_self_nonneg (fun x ↦ (hV_pos x).le)
    (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t))
  linarith [sq_nonneg ‖SobolevGreen.w1pValueL2 (u t)‖,
    sq_nonneg ‖SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u t)‖,
    sq_nonneg ‖SobolevGreen.w1pValueL2 u₀‖]

/-! ### 4. Global Fast Energy and `L²` Decay, `L¹` Comparison, and Sharpness -/

private lemma dampedWave_fast_decay_on {n : ℕ} {V : BoundedPotential n}
    (hV_nonneg : ∀ x, 0 ≤ V x) {S : Set (Space n)} (hS : MeasurableSet S)
    (hV_pos : ∀ x ∈ S, 0 < V x) {u₀ : H1Space n} {u₁ : L2Space n}
    (hf_out : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ S → (u₁ + SobolevGreen.w1pValueL2 u₀) x = 0)
    (hf_int : IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) S volume)
    {u : ℝ → H1Space n} (hu : IsDampedWaveWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
        (66 + 42 * ‖V‖) * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 +
          ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
          invPotentialIntegral V S (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
      (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
        (66 + 42 * ‖V‖) * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 +
          ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
          invPotentialIntegral V S (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  obtain ⟨hquadE, hlinL2⟩ := dampedWave_quadratic_energy_and_linear_l2_le hV_nonneg hu ht
  have hap := dampedWave_timePrimitive_apriori_le_on hV_nonneg hS hV_pos hf_out hf_int hu ht
  have hpot_v := SobolevGreen.inner_mulBoundedContL2_self_nonneg hV_nonneg
    (SobolevGreen.w1pValueL2 (SecondOrderEvolution.timePrimitive u t))
  have hut_sq : 0 ≤ ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 := sq_nonneg _
  have hvt_sq : 0 ≤ ‖SobolevGreen.w1pGradL2 (SecondOrderEvolution.timePrimitive u t)‖ ^ 2 :=
    sq_nonneg _
  have hint_u_le : (∫ s in (0 : ℝ)..t, ‖SobolevGreen.w1pValueL2 (u s)‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 +
        invPotentialIntegral V S (u₁ + SobolevGreen.w1pValueL2 u₀) := by linarith
  exact fast_decay_combine ht (norm_nonneg V) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (invPotentialIntegral_nonneg (fun x _ ↦ hV_nonneg x) (u₁ + SobolevGreen.w1pValueL2 u₀))
    hquadE hlinL2 hint_u_le (waveTotalEnergy_le_initial V u₀ u₁)
    (dampedWaveInitialI0Sq_le_initial V u₀ u₁)
    (mul_le_half_add_sq ((le_abs_self _).trans
      (abs_real_inner_le_norm u₁ (SobolevGreen.w1pValueL2 u₀))))

/-- **Global Fast Energy and `L²` Decay for the Damped Potential Wave Equation**: for any bounded
continuous potential `V` with `V(x) > 0` everywhere on `ℝⁿ`, there exists `C > 0` (depending only
on `V`) such that for all `(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)` with `|u₁ + u₀|² / V` integrable and every
weak solution `u`, `(1 + t)² E(t)` and `(1 + t) ‖u(t)‖²` are bounded by
`C * (‖u₀‖² + ‖u₁‖² + ‖∇u₀‖² + ∫ |u₁ + u₀|² / V dx)` for all `t ≥ 0`. -/
theorem dampedWave_fast_decay_global {n : ℕ} {V : BoundedPotential n} (hV_pos : ∀ x, 0 < V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Integrable (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) volume →
      ∀ (u : ℝ → H1Space n), IsDampedWaveWeakSolution V u₀ u₁ u → ∀ t : ℝ, 0 ≤ t →
        (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
        (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀)) :=
  ⟨66 + 42 * ‖V‖, by positivity, fun _ _ hf_int _ hu _ ht ↦
    dampedWave_fast_decay_on (fun x ↦ (hV_pos x).le) MeasurableSet.univ (fun x _ ↦ hV_pos x)
      (Eventually.of_forall fun _ hx ↦ (hx (mem_univ _)).elim) (integrableOn_univ.mpr hf_int) hu ht⟩

/-- Specialization of `dampedWave_fast_decay_global` to `dampedWaveSolution V u₀ u₁`. -/
theorem dampedWaveSolution_fast_decay_global {n : ℕ} {V : BoundedPotential n}
    (hV_pos : ∀ x, 0 < V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Integrable (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) volume →
      ∀ t : ℝ, 0 ≤ t →
        (1 + t) ^ 2 * waveTotalEnergy V (dampedWaveSolution V u₀ u₁ t)
            (waveVelocity (dampedWaveSolution V u₀ u₁) t) ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
        (1 + t) * ‖SobolevGreen.w1pValueL2 (dampedWaveSolution V u₀ u₁ t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  obtain ⟨C, hC, hdecay⟩ := dampedWave_fast_decay_global hV_pos
  exact ⟨C, hC, fun u₀ u₁ hf_int t ht ↦ hdecay u₀ u₁ hf_int (dampedWaveSolution V u₀ u₁)
    (isDampedWaveWeakSolution_dampedWaveSolution V u₀ u₁) t ht⟩

/-- **`L¹` Integrability from Integrable Positive Potential**: when `V(x) > 0` everywhere,
`V ∈ L¹(ℝⁿ)`, and `|u₁ + u₀|² / V` is integrable on `ℝⁿ`, the initial combination `u₁ + u₀`
belongs to `L¹(ℝⁿ)` with `∫ |u₁ + u₀| dx ≤ K₀ * √(∫ V dx)`. -/
theorem dampedWave_l1_norm_le_of_integrable_potential {n : ℕ} {V : BoundedPotential n}
    (hV_pos : ∀ x, 0 < V x) (hV_int : Integrable V volume) {u₀ : H1Space n} {u₁ : L2Space n}
    (hK₀ : Integrable (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) volume) :
    Integrable (fun x ↦ (u₁ + SobolevGreen.w1pValueL2 u₀) x) volume ∧
      (∫ x, |(u₁ + SobolevGreen.w1pValueL2 u₀) x|) ≤
        invPotentialNorm V Set.univ (u₁ + SobolevGreen.w1pValueL2 u₀) * Real.sqrt (∫ x, V x) := by
  let f : L2Space n := u₁ + SobolevGreen.w1pValueL2 u₀
  change Integrable (fun x ↦ f x) volume ∧
    (∫ x, |f x|) ≤ invPotentialNorm V Set.univ f * Real.sqrt (∫ x, V x)
  have hK₀_f : Integrable (fun x ↦ |f x| ^ 2 / V x) volume := hK₀
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦ (hV_pos x).le
  let g₁ : Space n → ℝ := fun x ↦ |f x| / Real.sqrt (V x)
  let g₂ : Space n → ℝ := fun x ↦ Real.sqrt (V x)
  have hg₁_aesm : AEStronglyMeasurable g₁ (volume : Measure (Space n)) :=
    (((Lp.aestronglyMeasurable f).aemeasurable.norm.congr
      (Eventually.of_forall fun x ↦ Real.norm_eq_abs (f x))).div
      V.continuous.measurable.sqrt.aemeasurable).aestronglyMeasurable
  have hg₁_sq : (fun x ↦ ‖g₁ x‖ ^ 2) = fun x ↦ |f x| ^ 2 / V x := by
    ext x; simp only [g₁, Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt (hV_nonneg x)]
  have hg₁ : MemLp g₁ 2 (volume : Measure (Space n)) :=
    (memLp_two_iff_integrable_sq_norm hg₁_aesm).mpr (hg₁_sq.symm ▸ hK₀_f)
  have hg₂_sq : (fun x ↦ ‖g₂ x‖ ^ 2) = fun x ↦ V x := by
    ext x; simp only [g₂, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hV_nonneg x)]
  have hg₂ : MemLp g₂ 2 (volume : Measure (Space n)) :=
    (memLp_two_iff_integrable_sq_norm V.continuous.measurable.sqrt.aestronglyMeasurable).mpr
      (hg₂_sq.symm ▸ hV_int)
  have hprod : ∀ x : Space n, |f x| = g₁ x * g₂ x := fun x ↦
    (div_mul_cancel₀ |f x| (Real.sqrt_pos.mpr (hV_pos x)).ne').symm
  have hf_int : Integrable (fun x ↦ f x) (volume : Measure (Space n)) := by
    refine ((hK₀_f.add hV_int).const_mul (1 / 2 : ℝ)).mono' (Lp.aestronglyMeasurable f)
      (Eventually.of_forall fun x ↦ ?_)
    have hsq1 : g₁ x ^ 2 = |f x| ^ 2 / V x := by
      rw [← sq_abs (g₁ x), ← Real.norm_eq_abs]; exact congrFun hg₁_sq x
    have hsq2 : g₂ x ^ 2 = V x := by
      rw [← sq_abs (g₂ x), ← Real.norm_eq_abs]; exact congrFun hg₂_sq x
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [← hsq1, ← hsq2, hprod x]; exact mul_le_half_add_sq le_rfl
  have hnorm₁ : ‖hg₁.toLp g₁‖ = invPotentialNorm V Set.univ f := by
    have hsq : ‖hg₁.toLp g₁‖ ^ 2 = invPotentialIntegral V Set.univ f := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, invPotentialIntegral_univ]
      refine integral_congr_ae ?_; filter_upwards [hg₁.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, ← sq, ← sq_abs, ← Real.norm_eq_abs,
        congrFun hg₁_sq x]
    rw [invPotentialNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm₂ : ‖hg₂.toLp g₂‖ = Real.sqrt (∫ x, V x) := by
    have hsq : ‖hg₂.toLp g₂‖ ^ 2 = ∫ x, V x := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [hg₂.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, ← sq, ← sq_abs, ← Real.norm_eq_abs,
        congrFun hg₂_sq x]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hf_int, ?_⟩
  calc ∫ x, |f x| = ⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x hx1 hx2
        rw [hprod x, RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
    _ ≤ |⟪hg₁.toLp g₁, hg₂.toLp g₂⟫_ℝ| := le_abs_self _
    _ ≤ ‖hg₁.toLp g₁‖ * ‖hg₂.toLp g₂‖ := abs_real_inner_le_norm _ _
    _ = invPotentialNorm V Set.univ f * Real.sqrt (∫ x, V x) := by rw [hnorm₁, hnorm₂]

/-- **Sharpness of the Inverse-Potential Hypothesis Against `L¹` Integrability**: on `ℝ¹`, there
exist a strictly positive bounded continuous potential `V` (`V ≡ 1`) and initial data
`(u₀, u₁) ∈ H¹(ℝ) × L²(ℝ)` (`u₀ = 0`, `u₁(x) = (1 + |x|)⁻¹`) such that `|u₁ + u₀|² / V` is
integrable (`K₀ < ∞`), yet `u₁ + u₀ ∉ L¹(ℝ)`. -/
theorem exists_dampedWave_finite_K0_not_integrable_l1 :
    ∃ (V : BoundedPotential 1) (u₀ : H1Space 1) (u₁ : L2Space 1),
      (∀ x, 0 < V x) ∧
      Integrable (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) volume ∧
      ¬ Integrable (fun x ↦ (u₁ + SobolevGreen.w1pValueL2 u₀) x) volume := by
  let V : BoundedPotential 1 := BoundedContinuousFunction.const (Space 1) (1 : ℝ)
  let g : Space 1 → ℝ := fun x ↦ ((1 : ℝ) + ‖x‖)⁻¹
  have hg_cont : Continuous g := Continuous.inv₀ (continuous_const.add continuous_norm) fun x ↦ by
    dsimp; linarith [norm_nonneg x]
  have hg_sq_eq : (fun x : Space 1 ↦ ‖g x‖ ^ 2) = fun x ↦ ((1 : ℝ) + ‖x‖) ^ (-2 : ℝ) := by
    ext x; have hpos : 0 < (1 : ℝ) + ‖x‖ := by linarith [norm_nonneg x]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), Real.rpow_neg hpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hfin : (Module.finrank ℝ (Space 1) : ℝ) < 2 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hg_memLp : MemLp g 2 (volume : Measure (Space 1)) :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr
      (hg_sq_eq.symm ▸ integrable_one_add_norm hfin)
  let u₁ : L2Space 1 := hg_memLp.toLp g
  refine ⟨V, 0, u₁, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · rw [map_zero, add_zero]
    have hK_eq : (fun x : Space 1 ↦ |u₁ x| ^ 2 / V x) = fun x ↦ ‖u₁ x‖ ^ 2 := by
      ext x; simp [V, Real.norm_eq_abs]
    rw [hK_eq]; exact (Lp.memLp u₁).integrable_norm_pow two_ne_zero
  · rw [map_zero, add_zero]; intro hint
    have hg_int : Integrable g (volume : Measure (Space 1)) := hint.congr hg_memLp.coeFn_toLp
    let e : Space 1 ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he : MeasurePreserving e volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
        (volume_preserving_funUnique (Fin 1) ℝ)
    have hcomp_Ioi : IntegrableOn (g ∘ e.symm) (Ioi (1 : ℝ)) volume :=
      ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int).integrableOn
    have hdom : IntegrableOn (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
      refine hcomp_Ioi.mono'
        (((measurable_id.pow_const (-1 : ℝ)).const_mul (1 / 2 : ℝ)).aestronglyMeasurable.restrict)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hnorm_symm : ‖e.symm r‖ = r := by
        change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ = r
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq hr_pos.le]
      rw [Function.comp_apply, Real.norm_eq_abs, Real.rpow_neg_one,
        abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hr_pos))]
      change (1 / 2 : ℝ) * r⁻¹ ≤ ((1 : ℝ) + ‖e.symm r‖)⁻¹
      rw [hnorm_symm, one_div, ← mul_inv]; exact inv_anti₀ (by linarith) (by linarith)
    have hrpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
      rw [IntegrableOn]; simpa [← mul_assoc] using hdom.const_mul (2 : ℝ)
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (le_refl (-1 : ℝ)) hrpow_int

/-! ### 5. Localized-Potential Fast Decay and Intended-Domain Non-Vacuity -/

/-- **Localized-Potential Fast Energy and `L²` Decay (Null-Frontier Formulation)**: for any open
set `Ω ⊆ ℝⁿ` with `volume (frontier Ω) = 0` and any bounded continuous potential `V ≥ 0` with
`V(x) > 0` on `Ω`, there exists `C > 0` (depending only on `V`) such that whenever
`essSupportL2 (u₁ + u₀) ⊆ closure Ω` and `|u₁ + u₀|² / V` is integrable on `Ω`, every weak
solution `u` satisfies `(1 + t)² E(t) ≤ C * (‖u₀‖² + ‖u₁‖² + ‖∇u₀‖² + L₀²)` and
`(1 + t) ‖u(t)‖² ≤ C * (‖u₀‖² + ‖u₁‖² + ‖∇u₀‖² + L₀²)` for all `t ≥ 0`. -/
theorem dampedWave_fast_decay_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (hfront : volume (frontier Ω) = 0) {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x)
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ closure Ω →
      IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume →
      ∀ (u : ℝ → H1Space n), IsDampedWaveWeakSolution V u₀ u₁ u → ∀ t : ℝ, 0 ≤ t →
        (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
        (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) :=
  ⟨66 + 42 * ‖V‖, by positivity, fun _ _ hsupp hf_int _ hu _ ht ↦
    dampedWave_fast_decay_on hV_nonneg hΩ.measurableSet hV_pos
      (ae_eq_zero_of_essSupportL2_subset_closure_of_frontier_null hΩ hsupp hfront) hf_int hu ht⟩

/-- **Localized-Potential Fast Energy and `L²` Decay (Open-Support Formulation)**: for any open
set `Ω ⊆ ℝⁿ` (with no measure assumption on `frontier Ω`) and any bounded continuous potential
`V ≥ 0` with `V(x) > 0` on `Ω`, fast `(1 + t)⁻²` energy and `(1 + t)⁻¹` `L²` decay hold whenever
`essSupportL2 (u₁ + u₀) ⊆ Ω` and `|u₁ + u₀|² / V` is integrable on `Ω`. -/
theorem dampedWave_fast_decay_open_support {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ Ω →
      IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume →
      ∀ (u : ℝ → H1Space n), IsDampedWaveWeakSolution V u₀ u₁ u → ∀ t : ℝ, 0 ≤ t →
        (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
        (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) :=
  ⟨66 + 42 * ‖V‖, by positivity, fun _ _ hsupp hf_int _ hu _ ht ↦
    dampedWave_fast_decay_on hV_nonneg hΩ.measurableSet hV_pos
      (ae_eq_zero_of_essSupportL2_subset hsupp) hf_int hu ht⟩

/-- Distributional-support formulation of `dampedWave_fast_decay_open_support` using
`Distribution.dsupport (l2Distribution (u₁ + w1pValueL2 u₀)) ⊆ Ω`. -/
theorem dampedWave_fast_decay_open_support_dsupport {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H1Space n) (u₁ : L2Space n),
      Distribution.dsupport (l2Distribution (u₁ + SobolevGreen.w1pValueL2 u₀)) ⊆ Ω →
      IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume →
      ∀ (u : ℝ → H1Space n), IsDampedWaveWeakSolution V u₀ u₁ u → ∀ t : ℝ, 0 ≤ t →
        (1 + t) ^ 2 * waveTotalEnergy V (u t) (waveVelocity u t) ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) ∧
        (1 + t) * ‖SobolevGreen.w1pValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w1pValueL2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖SobolevGreen.w1pGradL2 u₀‖ ^ 2 +
            invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀)) := by
  obtain ⟨C, hC, hbound⟩ := dampedWave_fast_decay_open_support hΩ hV_pos hV_nonneg
  refine ⟨C, hC, fun u₀ u₁ hdsupp hf_int u hu t ht ↦ hbound u₀ u₁ ?_ hf_int u hu t ht⟩
  rwa [← dsupport_l2Distribution_eq]

/-- **Joint Intended-Domain Non-Vacuity for Localized Damped Waves**: for every dimension `n ≥ 1`
on `Ω = Metric.ball 0 1`, there exist a genuinely localized bounded continuous potential `V`
(strictly positive on `Ω` and vanishing outside `Ω`) and nonzero initial data
`(u₀, u₁) ∈ H¹(ℝⁿ) × L²(ℝⁿ)` simultaneously satisfying all hypotheses of both
`dampedWave_fast_decay_localized` and `dampedWave_fast_decay_open_support` with `L₀² > 0`. -/
theorem exists_localized_dampedWave_nonvacuous {n : ℕ} (hn : 1 ≤ n) :
    let Ω : Set (Space n) := Metric.ball 0 1
    IsOpen Ω ∧ volume (frontier Ω) = 0 ∧
      ∃ (V : BoundedPotential n) (u₀ : H1Space n) (u₁ : L2Space n),
        (∀ x ∈ Ω, 0 < V x) ∧ (∀ x, 0 ≤ V x) ∧ (∃ x ∉ Ω, V x = 0) ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ Ω ∧
        essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ closure Ω ∧
        IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume ∧
        0 < invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀) ∧
        IsDampedWaveWeakSolution V u₀ u₁ (dampedWaveSolution V u₀ u₁) := by
  intro Ω
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  refine ⟨hΩ_open, measure_mono_null Metric.frontier_ball_subset_sphere
    (Measure.addHaar_sphere_of_ne_zero volume (0 : Space n) one_ne_zero), ?_⟩
  let vFun : Space n → ℝ := fun x ↦ max 0 (1 - ‖x‖ ^ 2)
  have hv_nonneg : ∀ x, 0 ≤ vFun x := fun x ↦ le_max_left 0 _
  have hv_le_one : ∀ x, vFun x ≤ 1 := fun x ↦ max_le zero_le_one (by nlinarith [sq_nonneg ‖x‖])
  let V : BoundedPotential n := BoundedContinuousFunction.ofNormedAddCommGroup vFun
    (continuous_const.max (continuous_const.sub (continuous_norm.pow 2))) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv_nonneg x)]; exact hv_le_one x
  have hV_coe : ∀ x, V x = max 0 (1 - ‖x‖ ^ 2) := fun _ ↦ rfl
  have hV_pos : ∀ x ∈ Ω, 0 < V x := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := by simpa [Ω, dist_zero_right] using hx
    rw [hV_coe]; exact lt_max_of_lt_right (by nlinarith [norm_nonneg x])
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦ by rw [hV_coe]; exact hv_nonneg x
  have hV_out : ∃ x ∉ Ω, V x = 0 := by
    let i₀ : Fin n := ⟨0, hn⟩
    let x₀ : Space n := WithLp.toLp 2 (fun i : Fin n ↦ if i = i₀ then (2 : ℝ) else 0)
    have hx₀_norm : ‖x₀‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : (∑ i : Fin n, ‖(if i = i₀ then (2 : ℝ) else 0)‖ ^ 2) = 4 := by
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; norm_num
      rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact ⟨x₀, by simp [Ω, hx₀_norm], by rw [hV_coe, hx₀_norm, max_eq_left_iff]; norm_num⟩
  obtain ⟨g, hgs, hgc, hg_smooth, _, hg0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (x := (0 : Space n)) (by norm_num : (0 : ℝ) < 1 / 2)))
  let φ : 𝓓((⊤ : Opens (Space n)), ℝ) := ⟨g, hg_smooth, hgc, subset_univ _⟩
  let u₀ : H1Space n := TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
  let u₁ : L2Space n := SobolevGreen.w1pValueL2 u₀
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun ψ : 𝓓((⊤ : Opens (Space n)), ℝ) ↦ ψ 0) h0; simp [φ] at h; linarith
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
    hφ_ne (TauCeti.W1p.ofTestFunctionₗ_injective (h0.trans (map_zero _).symm))
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦
    hu₀_ne (SobolevGreen.injective_w1pValueL2 (h0.trans (map_zero _).symm))
  let f : L2Space n := u₁ + SobolevGreen.w1pValueL2 u₀
  have hf_eq : f = (2 : ℝ) • u₁ := by change u₁ + u₁ = (2 : ℝ) • u₁; rw [two_smul]
  have hf_ne : f ≠ 0 := by rw [hf_eq]; exact smul_ne_zero two_ne_zero hu₁_ne
  let K : Set (Space n) := Metric.closedBall 0 (1 / 2)
  have hK_sub_Ω : K ⊆ Ω := Metric.closedBall_subset_ball (by norm_num)
  have htsupp_K : tsupport g ⊆ K := hgs.trans Metric.ball_subset_closedBall
  have hf_zero_out_K : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ K → f x = 0 := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ) u₁, abs_w1pValueL2_ofTestFunction_ae φ] with x hx1 hx2 hK
    have hxg : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem ↦ hK (htsupp_K hmem))
    have hu₁x : |u₁ x| = 0 := by simpa [u₁, φ, hxg] using hx2
    rw [hf_eq, hx1, Pi.smul_apply, smul_eq_mul, abs_eq_zero.mp hu₁x, mul_zero]
  have hsupp_Ω : essSupportL2 f ⊆ Ω :=
    (essSupportL2_subset_of_isClosed Metric.isClosed_closedBall hf_zero_out_K).trans hK_sub_Ω
  have hV_K_lb : ∀ x ∈ K, (3 / 4 : ℝ) ≤ V x := fun x hxK ↦ by
    have hx_le : ‖x‖ ≤ 1 / 2 := by simpa [K, dist_zero_right] using hxK
    rw [hV_coe]; exact le_max_of_le_right (by nlinarith [norm_nonneg x])
  have hf_sq_int : Integrable (fun x ↦ |f x| ^ 2) (volume : Measure (Space n)) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hf_int_Ω : IntegrableOn (fun x ↦ |f x| ^ 2 / V x) Ω volume := by
    have haesm : AEStronglyMeasurable (fun x ↦ |f x| ^ 2 / V x)
        ((volume : Measure (Space n)).restrict Ω) :=
      ((((Lp.aestronglyMeasurable f).aemeasurable.norm.pow_const 2).congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])).div
        V.continuous.measurable.aemeasurable).aestronglyMeasurable.restrict
    refine (hf_sq_int.integrableOn.const_mul (4 / 3 : ℝ)).mono' haesm ?_
    filter_upwards [ae_restrict_of_ae hf_zero_out_K] with x hx_out
    by_cases hxK : x ∈ K
    · have hVlb := hV_K_lb x hxK
      have hinv_le : (V x)⁻¹ ≤ 4 / 3 := by
        have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hVlb
        linarith [show ((3 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)),
        div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    · rw [hx_out hxK]; simp
  have hL0_pos : 0 < invPotentialIntegral V Ω f := by
    have hf_norm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
    have hnorm_eq : ‖f‖ ^ 2 = ∫ x in Ω, |f x| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hΩ_open.measurableSet]
      refine integral_congr_ae ?_; filter_upwards [hf_zero_out_K] with x hx_out
      by_cases hxΩ : x ∈ Ω
      · simp [hxΩ, sq]
      · simp [hxΩ, hx_out fun h ↦ hxΩ (hK_sub_Ω h)]
    have hle : (∫ x in Ω, |f x| ^ 2) ≤ invPotentialIntegral V Ω f := by
      rw [invPotentialIntegral_def]
      refine setIntegral_mono_on hf_sq_int.integrableOn hf_int_Ω hΩ_open.measurableSet fun x hx ↦ ?_
      have hVx_le : V x ≤ 1 := by rw [hV_coe]; exact hv_le_one x
      exact le_div_iff₀ (hV_pos x hx) |>.mpr (mul_le_of_le_one_right (sq_nonneg _) hVx_le)
    linarith
  refine ⟨V, u₀, u₁, hV_pos, hV_nonneg, hV_out, hu₀_ne, hu₁_ne, hsupp_Ω,
    hsupp_Ω.trans subset_closure, hf_int_Ω, hL0_pos,
    isDampedWaveWeakSolution_dampedWaveSolution V u₀ u₁⟩

/-- One-dimensional specialization of `exists_localized_dampedWave_nonvacuous` on
`Ω = Metric.ball (0 : Space 1) 1`. -/
theorem exists_localized_dampedWave_nonvacuous_dim1 :
    let Ω : Set (Space 1) := Metric.ball 0 1
    IsOpen Ω ∧ volume (frontier Ω) = 0 ∧
      ∃ (V : BoundedPotential 1) (u₀ : H1Space 1) (u₁ : L2Space 1),
        (∀ x ∈ Ω, 0 < V x) ∧ (∀ x, 0 ≤ V x) ∧ (∃ x ∉ Ω, V x = 0) ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ Ω ∧
        essSupportL2 (u₁ + SobolevGreen.w1pValueL2 u₀) ⊆ closure Ω ∧
        IntegrableOn (fun x ↦ |(u₁ + SobolevGreen.w1pValueL2 u₀) x| ^ 2 / V x) Ω volume ∧
        0 < invPotentialIntegral V Ω (u₁ + SobolevGreen.w1pValueL2 u₀) ∧
        IsDampedWaveWeakSolution V u₀ u₁ (dampedWaveSolution V u₀ u₁) :=
  exists_localized_dampedWave_nonvacuous le_rfl

end Papers.arxiv_2211_03389

end

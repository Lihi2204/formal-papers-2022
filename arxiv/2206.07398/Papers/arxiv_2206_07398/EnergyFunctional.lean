module

/- Source paper attribution (adapted work):
   Adapted from: Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
   "Detecting minimum energy states and multi-stability in nonlocal advection-diffusion
   models for interacting species", arXiv:2206.07398 (v2),
   https://arxiv.org/abs/2206.07398. Copyright (c) 2022 Valeria Giunta, Thomas Hillen,
   Mark A. Lewis, and Jonathan R. Potts; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2206_07398.ModelAndLinearStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.CompactOpen
import TauCeti.Analysis.Convolution.Young

/-!
# Multi-Species Free-Energy Functional, Continuity, and Dissipation Identity

Formalization of the first half of Section 3 (`ems_giuntaetal.tex`, lines 313–423) of Giunta,
Hillen, Lewis, and Potts (`arXiv:2206.07398v2`), under standard Lean axioms: the multi-species
nonlocal free-energy functional, Young's convolution inequality and continuity of the energy
functional, the time-dissipation identity under symmetric interactions, energy monotonicity,
steady-state characterization, and exclusion of non-stationary time-periodic positive orbits.

## Main declarations
- `energyFunctional`, `energyDissipation`, `energyDissipation_nonneg`,
  `isTorusC2_speciesPotential`, `energyFunctional_eq_entropy_add_interaction`.
- `eLpNorm_torusConv_le`, `eLpNorm_torusConv_top_le`, `memLp_torusConv`,
  `eLpNorm_torusConv_sub_le`, `eLpNorm_torusConv_sub_le_of_isAdmissibleKernel`,
  `continuous_integral_comp_lp`, `continuous_energyFunctional`,
  `continuous_energyFunctional_lp_top`.
- `hasDerivWithinAt_energyFunctional`, `antitoneOn_energyFunctional`,
  `energyDissipation_eq_zero_iff_grad_potential_zero`,
  `energyDissipation_eq_zero_iff_isSteadyState`,
  `isSteadyState_of_energyFunctional_eq_on_Icc`, `isSteadyState_of_periodic_energy`.

## Source correspondence
- `ems_giuntaetal.tex` (`arXiv:2206.07398v2`), Section 3 (lines 313–423: log-interaction PDE
  form on line 322, energy functional on line 326, continuity estimates on lines 340–352,
  energy-dissipation identities on lines 372–416, Propositions 1 and 2, and Remarks 1 and 2 on
  lines 363 and 420).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07398

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators Real Matrix Convolution

/-! ### 1. Multi-Species Free-Energy Functional and Dissipation Rate -/

section EnergyAndDissipation

/-- Multi-species nonlocal free-energy functional
$E[u] = \int_{\mathbb{T}} \sum_{i=1}^N u_i(x)\left(D_i \ln u_i(x) +
\frac{1}{2} \sum_{j=1}^N \gamma_{ij} (K \ast u_j)(x)\right) dx$
on the periodic torus `PeriodicTorus L`. -/
def energyFunctional {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) : ℝ :=
  ∫ x : PeriodicTorus L, ∑ i : Fin N,
    u i x * (D i * Real.log (u i x) + (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)

/-- Definitional formula for `energyFunctional`. -/
theorem energyFunctional_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) :
    energyFunctional D γ K u = ∫ x : PeriodicTorus L, ∑ i : Fin N,
      u i x * (D i * Real.log (u i x) +
        (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x) := by rfl

/-- Energy dissipation functional
$\mathcal{D}[u] = \int_{\mathbb{T}} \sum_{i=1}^N u_i(x) |\nabla \mu_i[u](x)|^2\,dx$,
where $\mu_i[u]$ is the chemical potential `speciesPotential D γ K u i`. -/
def energyDissipation {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) : ℝ :=
  ∫ x : PeriodicTorus L, ∑ i : Fin N, u i x * ‖torusGrad (speciesPotential D γ K u i) x‖ ^ 2

/-- Definitional formula for `energyDissipation`. -/
theorem energyDissipation_def {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    (u : Fin N → PeriodicTorus L → ℝ) :
    energyDissipation D γ K u = ∫ x : PeriodicTorus L, ∑ i : Fin N,
      u i x * ‖torusGrad (speciesPotential D γ K u i) x‖ ^ 2 := by rfl

/-- Nonnegativity of `energyDissipation` for componentwise nonnegative density profiles. -/
theorem energyDissipation_nonneg {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (K : PeriodicTorus L → ℝ)
    {u : Fin N → PeriodicTorus L → ℝ} (hu : ∀ i x, 0 ≤ u i x) :
    0 ≤ energyDissipation D γ K u :=
  integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i x) (sq_nonneg _)

/-- Twice continuous torus differentiability of `speciesPotential` for strictly positive $C^2$
density profiles and an integrable interaction kernel `K`. -/
theorem isTorusC2_speciesPotential {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) {u : Fin N → PeriodicTorus L → ℝ}
    (hu_c2 : ∀ i, IsTorusC2 (u i)) (hu_pos : ∀ i x, 0 < u i x) (i : Fin N) :
    IsTorusC2 (speciesPotential D γ K u i) := by
  rw [funext (speciesPotential_def D γ K u i)]
  exact isTorusC2_add (isTorusC2_smul (D i) (isTorusC2_log (hu_c2 i) (hu_pos i)))
    (isTorusC2_finsetSum Finset.univ fun j _ ↦
      isTorusC2_smul (γ i j) (isTorusC2_torusConv hK (hu_c2 j)))

private lemma continuous_torusConv_of_continuous {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K v : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hv : Continuous v) :
    Continuous (torusConv K v) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  rw [funext (torusConv_apply K v)]
  refine continuous_of_dominated (bound := fun y ↦ ‖K y‖ * M)
    (fun x ↦ hK.aestronglyMeasurable.mul (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
    (fun x ↦ Eventually.of_forall fun y ↦ ?_) (hK.norm.mul_const M)
    (Eventually.of_forall fun y ↦ continuous_const.mul (hv.comp (continuous_id.sub
      continuous_const)))
  change ‖K y * v (x - y)‖ ≤ ‖K y‖ * M
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _ (Set.mem_univ _)) (norm_nonneg _)

/-- Decomposition of `energyFunctional` into the sum of single-species entropy integrals and
pairwise nonlocal interaction integrals for continuous profiles. -/
theorem energyFunctional_eq_entropy_add_interaction {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ)
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume)
    {u : Fin N → PeriodicTorus L → ℝ} (hu : ∀ i, Continuous (u i)) :
    energyFunctional D γ K u =
      (∑ i : Fin N, D i * ∫ x : PeriodicTorus L, u i x * Real.log (u i x)) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          γ i j * ∫ x : PeriodicTorus L, u i x * torusConv K (u j) x := by
  have hent_int : ∀ i, Integrable
      (fun x : PeriodicTorus L ↦ D i * (u i x * Real.log (u i x))) volume := fun i ↦
    (continuous_const.mul (Real.continuous_mul_log.comp (hu i))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_int : ∀ i j, Integrable
      (fun x : PeriodicTorus L ↦ γ i j * (u i x * torusConv K (u j) x)) volume := fun i j ↦
    (continuous_const.mul ((hu i).mul
      (continuous_torusConv_of_continuous hK (hu j)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hfun : ∀ i : Fin N, (fun x : PeriodicTorus L ↦
      u i x * (D i * Real.log (u i x) + (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) =
      fun x ↦ D i * (u i x * Real.log (u i x)) +
        (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * (u i x * torusConv K (u j) x) := fun i ↦ by
    ext x; rw [mul_add, ← mul_assoc (u i x) (1 / 2 : ℝ), mul_comm (u i x) (1 / 2 : ℝ), mul_assoc,
      Finset.mul_sum]
    exact congrArg₂ _ (by ring) (congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring))
  have hsum_i := fun i ↦
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_int i j).const_mul (1 / 2 : ℝ)
  have hterm_int : ∀ i : Fin N, Integrable (fun x : PeriodicTorus L ↦
      u i x * (D i * Real.log (u i x) +
        (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) volume := fun i ↦ by
    rw [hfun i]; exact ((hent_int i).add (hsum_i i)).congr (Eventually.of_forall fun _ ↦ rfl)
  rw [energyFunctional_def, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hsplit : ∀ i : Fin N, (∫ x : PeriodicTorus L, u i x * (D i * Real.log (u i x) +
      (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) =
      D i * (∫ x : PeriodicTorus L, u i x * Real.log (u i x)) + (1 / 2 : ℝ) *
        ∑ j : Fin N, γ i j * ∫ x : PeriodicTorus L, u i x * torusConv K (u j) x := fun i ↦ by
    rw [hfun i]; refine (integral_add (hent_int i) (hsum_i i)).trans ?_
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ hint_int i j]
    exact congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _))
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]

end EnergyAndDissipation

/-! ### 2. Young's Convolution Inequality and Continuity of the Energy Functional -/

section ContinuityAndYoung

private lemma opENorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ENNReal.ofReal_one, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.mul ℝ ℝ).opNorm_le_bound zero_le_one
    fun a ↦ ?_)
  exact ((ContinuousLinearMap.mul ℝ ℝ a).opNorm_le_bound (norm_nonneg a)
    fun b ↦ by simp [norm_mul]).trans (by simp)

/-- Young's convolution inequality $\|K \ast u\|_{L^p} \le \|K\|_{L^1} \|u\|_{L^p}$ on
`PeriodicTorus L` for any $1 \le p \le \infty$. -/
theorem eLpNorm_torusConv_le {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {K u : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) (hu : AEStronglyMeasurable u volume) :
    eLpNorm (torusConv K u) p volume ≤ eLpNorm K 1 volume * eLpNorm u p volume := by
  rw [torusConv_def]
  calc eLpNorm (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) p volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K 1 volume * eLpNorm u p volume :=
        MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
          hK.aestronglyMeasurable hu hp
    _ ≤ 1 * eLpNorm K 1 volume * eLpNorm u p volume := by gcongr; exact opENorm_mul_real_le_one
    _ = eLpNorm K 1 volume * eLpNorm u p volume := by rw [one_mul]

/-- Young's $L^\infty \ast L^1 \to L^\infty$ convolution inequality
$\|K \ast u\|_{L^\infty} \le \|K\|_{L^\infty} \|u\|_{L^1}$ on `PeriodicTorus L`. -/
theorem eLpNorm_torusConv_top_le {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K u : PeriodicTorus L → ℝ} (hK : AEStronglyMeasurable K volume)
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm (torusConv K u) ∞ volume ≤ eLpNorm K ∞ volume * eLpNorm u 1 volume := by
  rw [torusConv_def]
  calc eLpNorm (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) ∞ volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K ∞ volume * eLpNorm u 1 volume :=
        MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.mul ℝ ℝ)
          le_top le_rfl (by simp) hK hu
    _ ≤ 1 * eLpNorm K ∞ volume * eLpNorm u 1 volume := by gcongr; exact opENorm_mul_real_le_one
    _ = eLpNorm K ∞ volume * eLpNorm u 1 volume := by rw [one_mul]

/-- Convolution with an integrable kernel preserves membership in $L^p(\mathbb{T})$ for all
$1 \le p \le \infty$. -/
theorem memLp_torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {K u : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) (hu : MemLp u p volume) :
    MemLp (torusConv K u) p volume :=
  (eLpNorm_torusConv_le hp hK hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top hu.eLpNorm_lt_top)

/-- $L^p$-Lipschitz continuity of `torusConv K`:
$\|K \ast u - K \ast v\|_{L^p} \le \|K\|_{L^1} \|u - v\|_{L^p}$ for $1 \le p \le \infty$ and
$u, v \in L^p(\mathbb{T})$. -/
theorem eLpNorm_torusConv_sub_le {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {K u v : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) (hu : MemLp u p volume) (hv : MemLp v p volume) :
    eLpNorm (torusConv K u - torusConv K v) p volume ≤
      eLpNorm K 1 volume * eLpNorm (u - v) p volume := by
  have hae_u := hK.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) (hu.integrable hp)
  have hae_v := hK.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) (hv.integrable hp)
  have hae_eq : torusConv K u - torusConv K v =ᵐ[volume] torusConv K (u - v) := by
    filter_upwards [hae_u, hae_v] with x hxu hxv
    change torusConv K u x - torusConv K v x = torusConv K (u - v) x
    simp only [torusConv_apply, Pi.sub_apply, mul_sub]; exact (integral_sub hxu hxv).symm
  rw [eLpNorm_congr_ae hae_eq]
  exact eLpNorm_torusConv_le hp hK (hu.sub hv).aestronglyMeasurable

/-- Non-expansiveness $\|K \ast u - K \ast v\|_{L^p} \le \|u - v\|_{L^p}$ of `torusConv K` for
any admissible kernel `IsAdmissibleKernel K` and $1 \le p \le \infty$. -/
theorem eLpNorm_torusConv_sub_le_of_isAdmissibleKernel {n : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {p : ℝ≥0∞} (hp : 1 ≤ p) {K u v : PeriodicTorus L → ℝ}
    (hK : IsAdmissibleKernel K) (hu : MemLp u p volume) (hv : MemLp v p volume) :
    eLpNorm (torusConv K u - torusConv K v) p volume ≤ eLpNorm (u - v) p volume := by
  obtain ⟨hK_int, _, hK_nonneg, hK_one⟩ := (isAdmissibleKernel_iff K).mp hK
  have hK_norm : eLpNorm K 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hK_int,
      show (fun x ↦ ‖K x‖) = K from funext fun x ↦ Real.norm_of_nonneg (hK_nonneg x),
      hK_one, ENNReal.ofReal_one]
  simpa [hK_norm] using eLpNorm_torusConv_sub_le hp hK_int hu hv

/-- Continuity of the integral functional $G(u) = \int_{\mathbb{T}} g(u)(x)\,dx$ on
$L^p(\mathbb{T})$ for $1 \le p \le \infty$ whenever
$g : L^p(\mathbb{T}) \to L^p(\mathbb{T})$ is continuous. -/
theorem continuous_integral_comp_lp {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {g : Lp ℝ p (volume : Measure (PeriodicTorus L)) →
      Lp ℝ p (volume : Measure (PeriodicTorus L))} (hg : Continuous g) :
    Continuous (fun u : Lp ℝ p (volume : Measure (PeriodicTorus L)) ↦
      ∫ x : PeriodicTorus L, g u x) := by
  let μ : Measure (PeriodicTorus L) := volume
  have hint_cont : Continuous (fun w : Lp ℝ p μ ↦ ∫ x : PeriodicTorus L, w x) := by
    let α : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
    have hα_nn : 0 ≤ α := by
      dsimp [α]; rw [div_one, sub_nonneg]
      rcases eq_or_ne p ∞ with rfl | hp_top
      · simp
      · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp.out
        exact div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)
    have hμ_ne : μ Set.univ ^ α ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg hα_nn (measure_ne_top μ Set.univ)).ne
    let K₀ : ℝ := (μ Set.univ ^ α).toReal + 1
    have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
    refine Metric.continuous_iff.mpr fun w₁ ε hε ↦ ⟨ε / K₀, div_pos hε hK₀_pos, fun w₂ hw ↦ ?_⟩
    have hw₁_int : Integrable w₁ μ := (Lp.memLp w₁).integrable hp.out
    have hw₂_int : Integrable w₂ μ := (Lp.memLp w₂).integrable hp.out
    rw [Real.dist_eq, ← integral_sub hw₂_int hw₁_int, ← Real.norm_eq_abs]
    have h2 : (∫ x : PeriodicTorus L, ‖w₂ x - w₁ x‖) = (eLpNorm ⇑(w₂ - w₁) 1 μ).toReal := by
      change (∫ x : PeriodicTorus L, ‖(⇑w₂ - ⇑w₁) x‖ ∂μ) = _
      rw [integral_norm_eq_lintegral_eNorm (hw₂_int.sub hw₁_int).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm (hw₂_int.sub hw₁_int).aestronglyMeasurable]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub w₂ w₁).symm)
    have h3 : (eLpNorm ⇑(w₂ - w₁) 1 μ).toReal ≤ dist w₂ w₁ * (μ Set.univ ^ α).toReal := by
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top (w₂ - w₁)) hμ_ne)
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.out (Lp.aestronglyMeasurable (w₂ - w₁)))
      rwa [ENNReal.toReal_mul, ← Lp.norm_def (w₂ - w₁), ← dist_eq_norm w₂ w₁] at hto
    calc ‖∫ x : PeriodicTorus L, (w₂ x - w₁ x)‖
        ≤ (eLpNorm ⇑(w₂ - w₁) 1 μ).toReal := h2 ▸ norm_integral_le_integral_norm _
      _ ≤ dist w₂ w₁ * (μ Set.univ ^ α).toReal := h3
      _ ≤ dist w₂ w₁ * K₀ := mul_le_mul_of_nonneg_left (by dsimp [K₀]; linarith) dist_nonneg
      _ < (ε / K₀) * K₀ := mul_lt_mul_of_pos_right hw hK₀_pos
      _ = ε := div_mul_cancel₀ ε hK₀_pos.ne'
  exact hint_cont.comp hg

/-- Continuity of the nonlocal free-energy functional `energyFunctional D γ K` on the space
`Fin N → C(PeriodicTorus L, ℝ)` of continuous multi-species density profiles for any integrable
kernel `K`. -/
theorem continuous_energyFunctional {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) :
    Continuous (fun u : Fin N → C(PeriodicTorus L, ℝ) ↦
      energyFunctional D γ K (fun i x ↦ u i x)) := by
  let convMap : C(PeriodicTorus L, ℝ) → C(PeriodicTorus L, ℝ) := fun f ↦
    ⟨torusConv K f, continuous_torusConv_of_continuous hK f.continuous⟩
  have hconv_cont : Continuous convMap := by
    refine Metric.continuous_iff.mpr fun f ε hε ↦ ?_
    let C := (∫ y : PeriodicTorus L, ‖K y‖) + 1
    have hC_pos : 0 < C :=
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
    refine ⟨ε / C, div_pos hε hC_pos, fun g hfg ↦ ?_⟩
    rw [dist_eq_norm] at hfg ⊢
    have hpt : ‖convMap g - convMap f‖ ≤ (∫ y : PeriodicTorus L, ‖K y‖) * ‖g - f‖ := by
      refine (ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (norm_nonneg _))).mpr fun x ↦ ?_
      change ‖torusConv K g x - torusConv K f x‖ ≤ _
      have hgf_int : ∀ h : C(PeriodicTorus L, ℝ),
          Integrable (fun y : PeriodicTorus L ↦ K y * h (x - y)) volume := fun h ↦
        (hK.norm.mul_const ‖h‖).mono' (hK.aestronglyMeasurable.mul
          (h.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (ContinuousMap.norm_coe_le_norm h (x - y)) (norm_nonneg _))
      rw [torusConv_apply, torusConv_apply, ← integral_sub (hgf_int g) (hgf_int f),
        ← integral_mul_const]
      exact norm_integral_le_of_norm_le (hK.norm.mul_const ‖g - f‖)
        (Eventually.of_forall fun y ↦ by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (g - f) (x - y))
            (norm_nonneg _))
    exact (hpt.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
      (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hfg hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))
  let intMap : C(PeriodicTorus L, ℝ) → ℝ := fun f ↦ ∫ x : PeriodicTorus L, f x
  have hint_cont : Continuous intMap := by
    refine Metric.continuous_iff.mpr fun f ε hε ↦ ?_
    have hV : 0 < torusVolume L := torusVolume_pos L
    refine ⟨ε / torusVolume L, div_pos hε hV, fun g hfg ↦ ?_⟩
    rw [dist_eq_norm] at hfg ⊢; dsimp [intMap]
    rw [← integral_sub (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    have hbound := norm_integral_le_of_norm_le_const (μ := (volume : Measure (PeriodicTorus L)))
      (C := ‖g - f‖) (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm (g - f) x)
    rw [Measure.real_def, volume_univ_periodicTorus, ENNReal.toReal_ofReal hV.le] at hbound
    exact hbound.trans_lt ((mul_lt_mul_of_pos_right hfg hV).trans_eq (div_mul_cancel₀ ε hV.ne'))
  let mulLogC : C(ℝ, ℝ) := ⟨fun s ↦ s * Real.log s, Real.continuous_mul_log⟩
  have hmulLog_cont : Continuous (ContinuousMap.comp mulLogC :
      C(PeriodicTorus L, ℝ) → C(PeriodicTorus L, ℝ)) := ContinuousMap.continuous_postcomp mulLogC
  have hproj : ∀ k : Fin N, Continuous (fun u : Fin N → C(PeriodicTorus L, ℝ) ↦ u k) :=
    fun k ↦ continuous_apply k
  let integrandMap : (Fin N → C(PeriodicTorus L, ℝ)) → C(PeriodicTorus L, ℝ) := fun u ↦
    ∑ i : Fin N, (D i • mulLogC.comp (u i) +
      u i * ((1 / 2 : ℝ) • ∑ j : Fin N, γ i j • convMap (u j)))
  have hintegrand_cont : Continuous integrandMap :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_const : Continuous fun _ ↦ D i).smul (hmulLog_cont.comp (hproj i)))).add
        ((hproj i).mul (((continuous_const : Continuous fun _ ↦ (1 / 2 : ℝ)).smul
          (continuous_finsetSum Finset.univ fun j _ ↦
            (continuous_const : Continuous fun _ ↦ γ i j).smul (hconv_cont.comp (hproj j))))))
  have heq : (fun u : Fin N → C(PeriodicTorus L, ℝ) ↦
      energyFunctional D γ K (fun i x ↦ u i x)) = intMap ∘ integrandMap := by
    ext u; simp only [Function.comp_apply, intMap, integrandMap, energyFunctional_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_add, Pi.add_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.comp_apply, mulLogC,
      ContinuousMap.coe_mk, ContinuousMap.coe_mul, Pi.mul_apply, smul_eq_mul, convMap]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]; exact hint_cont.comp hintegrand_cont

private lemma ae_norm_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  have h := ae_le_eLpNormEssSup (f := f) (μ := μ)
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  filter_upwards [h] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).mp hx

private lemma norm_toLp_top_le_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ μ) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound hbd

private lemma toLp_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i, MemLp (F i) p μ) :
    (memLp_finsetSum s fun i _ ↦ hF i).toLp (fun x ↦ ∑ i ∈ s, F i x) =
      ∑ i ∈ s, (hF i).toLp (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.toLp_zero _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih, ← MemLp.toLp_add (hF a) (memLp_finsetSum s fun i _ ↦ hF i)]
    rfl

private lemma memLp_top_mulLog {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ ∞ μ) : MemLp (fun x ↦ f x * Real.log (f x)) ∞ μ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -‖f‖) (b := ‖f‖)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine memLp_top_of_bound
    (Real.continuous_mul_log.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) B ?_
  filter_upwards [ae_norm_le_of_memLp_top (Lp.memLp f)] with x hx
  rw [← Lp.norm_def f, Real.norm_eq_abs] at hx
  exact hB (f x) (abs_le.mp hx)

private lemma continuous_toLp_mulLog {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    Continuous (fun f : Lp ℝ ∞ μ ↦
      (memLp_top_mulLog f).toLp (fun x ↦ f x * Real.log (f x))) := by
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ?_
  let M : ℝ := ‖f‖ + 1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous
      Real.continuous_mul_log.continuousOn) (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun g hgf ↦ ?_⟩
  rw [dist_eq_norm] at hgf ⊢
  have hgf_δ : ‖g - f‖ < δ := hgf.trans_le (min_le_left _ _)
  have hgf_1 : ‖g - f‖ < 1 := hgf.trans_le (min_le_right _ _)
  have hg_M : ‖g‖ ≤ M := by
    have h := norm_add_le f (g - f); rw [add_sub_cancel] at h; dsimp [M]; linarith
  have hf_M : ‖f‖ ≤ M := by dsimp [M]; linarith
  rw [show (memLp_top_mulLog g).toLp (fun x ↦ g x * Real.log (g x)) -
        (memLp_top_mulLog f).toLp (fun x ↦ f x * Real.log (f x)) =
      ((memLp_top_mulLog g).sub (memLp_top_mulLog f)).toLp
        ((fun x ↦ g x * Real.log (g x)) - fun x ↦ f x * Real.log (f x)) from
    (MemLp.toLp_sub (memLp_top_mulLog g) (memLp_top_mulLog f)).symm]
  refine (norm_toLp_top_le_of_ae_bound _ (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [ae_norm_le_of_memLp_top (Lp.memLp f), ae_norm_le_of_memLp_top (Lp.memLp g),
    ae_norm_le_of_memLp_top (Lp.memLp (g - f)), Lp.coeFn_sub g f] with x hxf hxg hxd hsub_x
  rw [← Lp.norm_def f, Real.norm_eq_abs] at hxf
  rw [← Lp.norm_def g, Real.norm_eq_abs] at hxg
  rw [← Lp.norm_def (g - f)] at hxd
  have hdist_x : dist (g x) (f x) < δ := by
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact (show ‖g x - f x‖ = ‖(g - f) x‖ by rw [hsub_x, Pi.sub_apply]).trans_le hxd
      |>.trans_lt hgf_δ
  have hclose := hδ (g x) (abs_le.mp (hxg.trans hg_M)) (f x) (abs_le.mp (hxf.trans hf_M)) hdist_x
  rw [Real.dist_eq, ← Real.norm_eq_abs] at hclose
  exact hclose.le

private lemma memLp_top_mul_torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume)
    (f g : Lp ℝ ∞ (volume : Measure (PeriodicTorus L))) :
    MemLp (fun x ↦ f x * torusConv K g x) ∞ volume := by
  let μ : Measure (PeriodicTorus L) := volume
  have hK_ne : eLpNorm K 1 μ ≠ ∞ := (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
  have hc := memLp_torusConv le_top hK (Lp.memLp g)
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hK_ne (Lp.eLpNorm_ne_top g))
    (eLpNorm_torusConv_le le_top hK (Lp.aestronglyMeasurable g))
  rw [ENNReal.toReal_mul, ← Lp.norm_def g] at hle
  refine memLp_top_of_bound ((Lp.aestronglyMeasurable f).mul hc.aestronglyMeasurable)
    (‖f‖ * ((eLpNorm K 1 μ).toReal * ‖g‖)) ?_
  filter_upwards [ae_norm_le_of_memLp_top (Lp.memLp f), ae_norm_le_of_memLp_top hc] with x hxf hcg
  rw [← Lp.norm_def f] at hxf
  rw [norm_mul]
  exact mul_le_mul hxf (hcg.trans hle) (norm_nonneg _) (norm_nonneg f)

private lemma continuous_toLp_mul_torusConv {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) :
    Continuous (fun p : Lp ℝ ∞ (volume : Measure (PeriodicTorus L)) ×
        Lp ℝ ∞ (volume : Measure (PeriodicTorus L)) ↦
      (memLp_top_mul_torusConv hK p.1 p.2).toLp (fun x ↦ p.1 x * torusConv K p.2 x)) := by
  let μ : Measure (PeriodicTorus L) := volume
  have hK_ne : eLpNorm K 1 μ ≠ ∞ := (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
  let K₁ : ℝ := (eLpNorm K 1 μ).toReal
  have hK₁_nn : 0 ≤ K₁ := ENNReal.toReal_nonneg
  have hconv_bd : ∀ g : Lp ℝ ∞ μ, ∀ᵐ x ∂μ, ‖torusConv K g x‖ ≤ K₁ * ‖g‖ := fun g ↦ by
    have hc := memLp_torusConv le_top hK (Lp.memLp g)
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hK_ne (Lp.eLpNorm_ne_top g))
      (eLpNorm_torusConv_le le_top hK (Lp.aestronglyMeasurable g))
    rw [ENNReal.toReal_mul, ← Lp.norm_def g] at hle
    filter_upwards [ae_norm_le_of_memLp_top hc] with x hx
    exact hx.trans hle
  refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
  let C : ℝ := (K₁ + 1) * (‖p.1‖ + ‖p.2‖ + 2)
  have hC_pos : 0 < C := mul_pos (by positivity) (by positivity)
  refine ⟨min (ε / (2 * C)) 1, lt_min (div_pos hε (by positivity)) zero_lt_one, fun q hqp ↦ ?_⟩
  have hqp_δ : dist q p < ε / (2 * C) := hqp.trans_le (min_le_left _ _)
  have hqp_1 : dist q p < 1 := hqp.trans_le (min_le_right _ _)
  have hd1 : ‖q.1 - p.1‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : ‖q.2 - p.2‖ ≤ dist q p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hq2_bd : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    have h := norm_add_le p.2 (q.2 - p.2); rw [add_sub_cancel] at h; linarith
  have hc_diff : MemLp (torusConv K q.2 - torusConv K p.2) ∞ μ :=
    (memLp_torusConv le_top hK (Lp.memLp q.2)).sub (memLp_torusConv le_top hK (Lp.memLp p.2))
  have hc_sub_le : (eLpNorm (torusConv K q.2 - torusConv K p.2) ∞ μ).toReal ≤
      K₁ * ‖q.2 - p.2‖ := by
    have h1 := eLpNorm_torusConv_sub_le le_top hK (Lp.memLp q.2) (Lp.memLp p.2)
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub q.2 p.2)] at h1
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hK_ne (Lp.eLpNorm_ne_top (q.2 - p.2))) h1
    rwa [ENNReal.toReal_mul, ← Lp.norm_def (q.2 - p.2)] at hle
  rw [dist_eq_norm, show (memLp_top_mul_torusConv hK q.1 q.2).toLp
        (fun x ↦ q.1 x * torusConv K q.2 x) -
      (memLp_top_mul_torusConv hK p.1 p.2).toLp (fun x ↦ p.1 x * torusConv K p.2 x) =
    ((memLp_top_mul_torusConv hK q.1 q.2).sub (memLp_top_mul_torusConv hK p.1 p.2)).toLp
      ((fun x ↦ q.1 x * torusConv K q.2 x) - fun x ↦ p.1 x * torusConv K p.2 x) from
    (MemLp.toLp_sub _ _).symm]
  have hB_nn : 0 ≤ C * dist q p := mul_nonneg hC_pos.le dist_nonneg
  refine (norm_toLp_top_le_of_ae_bound _ hB_nn ?_).trans_lt ?_
  · filter_upwards [ae_norm_le_of_memLp_top (Lp.memLp (q.1 - p.1)), Lp.coeFn_sub q.1 p.1,
      ae_norm_le_of_memLp_top (Lp.memLp p.1), hconv_bd q.2,
      ae_norm_le_of_memLp_top hc_diff] with x hx1 hsub1 hxp1 hcq2 hcd
    rw [← Lp.norm_def (q.1 - p.1)] at hx1
    rw [← Lp.norm_def p.1] at hxp1
    have hx1' : ‖q.1 x - p.1 x‖ ≤ dist q p :=
      (show ‖q.1 x - p.1 x‖ = ‖(q.1 - p.1) x‖ by rw [hsub1, Pi.sub_apply]).trans_le
        (hx1.trans hd1)
    have hcd' : ‖torusConv K q.2 x - torusConv K p.2 x‖ ≤ K₁ * dist q p :=
      hcd.trans (hc_sub_le.trans (mul_le_mul_of_nonneg_left hd2 hK₁_nn))
    have hsplit : q.1 x * torusConv K q.2 x - p.1 x * torusConv K p.2 x =
        (q.1 x - p.1 x) * torusConv K q.2 x +
          p.1 x * (torusConv K q.2 x - torusConv K p.2 x) := by ring
    change ‖q.1 x * torusConv K q.2 x - p.1 x * torusConv K p.2 x‖ ≤ C * dist q p
    rw [hsplit]
    calc ‖(q.1 x - p.1 x) * torusConv K q.2 x +
            p.1 x * (torusConv K q.2 x - torusConv K p.2 x)‖
        ≤ ‖q.1 x - p.1 x‖ * ‖torusConv K q.2 x‖ +
            ‖p.1 x‖ * ‖torusConv K q.2 x - torusConv K p.2 x‖ := by
          simpa only [norm_mul] using norm_add_le ((q.1 x - p.1 x) * torusConv K q.2 x)
            (p.1 x * (torusConv K q.2 x - torusConv K p.2 x))
      _ ≤ dist q p * (K₁ * (‖p.2‖ + 1)) + ‖p.1‖ * (K₁ * dist q p) :=
          add_le_add (mul_le_mul hx1' (hcq2.trans (mul_le_mul_of_nonneg_left hq2_bd hK₁_nn))
            (norm_nonneg _) dist_nonneg)
            (mul_le_mul hxp1 hcd' (norm_nonneg _) (norm_nonneg p.1))
      _ ≤ C * dist q p := by
          dsimp [C]; nlinarith [dist_nonneg (x := q) (y := p), norm_nonneg p.1, norm_nonneg p.2]
  · calc C * dist q p < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hqp_δ hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε

/-- Continuity of the nonlocal free-energy functional `energyFunctional D γ K` on the space
`Fin N → Lp ℝ ∞ (volume : Measure (PeriodicTorus L))` of essentially bounded multi-species density
profiles for any integrable kernel `K`, factoring through `eLpNorm_torusConv_sub_le` and
`continuous_integral_comp_lp`. -/
theorem continuous_energyFunctional_lp_top {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) {K : PeriodicTorus L → ℝ}
    (hK : Integrable K volume) :
    Continuous (fun u : Fin N → Lp ℝ ∞ (volume : Measure (PeriodicTorus L)) ↦
      energyFunctional D γ K (fun i x ↦ u i x)) := by
  let μ : Measure (PeriodicTorus L) := volume
  let mulLogLp : Lp ℝ ∞ μ → Lp ℝ ∞ μ := fun f ↦
    (memLp_top_mulLog f).toLp (fun x ↦ f x * Real.log (f x))
  let interLp : Lp ℝ ∞ μ × Lp ℝ ∞ μ → Lp ℝ ∞ μ := fun p ↦
    (memLp_top_mul_torusConv hK p.1 p.2).toLp (fun x ↦ p.1 x * torusConv K p.2 x)
  let integrandLp : (Fin N → Lp ℝ ∞ μ) → Lp ℝ ∞ μ := fun u ↦
    ∑ i : Fin N, (D i • mulLogLp (u i) +
      (1 / 2 : ℝ) • ∑ j : Fin N, γ i j • interLp (u i, u j))
  have hintegrand_cont : Continuous integrandLp :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_const : Continuous fun _ ↦ D i).smul
        (continuous_toLp_mulLog.comp (continuous_apply i)))).add
        (((continuous_const : Continuous fun _ ↦ (1 / 2 : ℝ)).smul
          (continuous_finsetSum Finset.univ fun j _ ↦
            (continuous_const : Continuous fun _ ↦ γ i j).smul
              ((continuous_toLp_mul_torusConv hK).comp
                ((continuous_apply i).prodMk (continuous_apply j))))))
  let intLp : Lp ℝ ∞ μ → ℝ := fun w ↦ ∫ x : PeriodicTorus L, w x
  have hint_cont : Continuous intLp :=
    @continuous_integral_comp_lp n L _ ∞ ⟨le_top⟩ id continuous_id
  have heq : (fun u : Fin N → Lp ℝ ∞ μ ↦ energyFunctional D γ K (fun i x ↦ u i x)) =
      intLp ∘ integrandLp := by
    ext u
    have hmem_term : ∀ i : Fin N, MemLp (fun x : PeriodicTorus L ↦
        u i x * (D i * Real.log (u i x) +
          (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) ∞ μ := fun i ↦ by
      have hfun : (fun x : PeriodicTorus L ↦ u i x * (D i * Real.log (u i x) +
          (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) =
          (D i • fun x ↦ u i x * Real.log (u i x)) +
            (1 / 2 : ℝ) • fun x ↦
              ∑ j : Fin N, (γ i j • fun y ↦ u i y * torusConv K (u j) y) x := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
        exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
      rw [hfun]
      exact ((memLp_top_mulLog (u i)).const_smul (D i)).add
        ((memLp_finsetSum Finset.univ fun j _ ↦
          (memLp_top_mul_torusConv hK (u i) (u j)).const_smul (γ i j)).const_smul (1 / 2 : ℝ))
    have htoLp_eq : integrandLp u = (memLp_finsetSum Finset.univ fun i _ ↦ hmem_term i).toLp
        (fun x ↦ ∑ i : Fin N, u i x * (D i * Real.log (u i x) +
          (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) := by
      rw [toLp_finsetSum Finset.univ _ hmem_term]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfun : (fun x : PeriodicTorus L ↦ u i x * (D i * Real.log (u i x) +
          (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u j) x)) =
          (D i • fun x ↦ u i x * Real.log (u i x)) +
            (1 / 2 : ℝ) • fun x ↦
              ∑ j : Fin N, (γ i j • fun y ↦ u i y * torusConv K (u j) y) x := by
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
        exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
      have h1 := (memLp_top_mulLog (u i)).const_smul (D i)
      have h2_inner := fun j : Fin N ↦ (memLp_top_mul_torusConv hK (u i) (u j)).const_smul (γ i j)
      have h2 := (memLp_finsetSum Finset.univ fun j _ ↦ h2_inner j).const_smul (1 / 2 : ℝ)
      have hgoal : D i • mulLogLp (u i) +
          (1 / 2 : ℝ) • ∑ j : Fin N, γ i j • interLp (u i, u j) =
          (h1.add h2).toLp ((D i • fun x ↦ u i x * Real.log (u i x)) +
            (1 / 2 : ℝ) • fun x ↦
              ∑ j : Fin N, (γ i j • fun y ↦ u i y * torusConv K (u j) y) x) := by
        rw [MemLp.toLp_add h1 h2, MemLp.toLp_const_smul (D i) (memLp_top_mulLog (u i)),
          MemLp.toLp_const_smul (1 / 2 : ℝ) (memLp_finsetSum Finset.univ fun j _ ↦ h2_inner j),
          toLp_finsetSum Finset.univ _ h2_inner]
        exact congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun j _ ↦
          (MemLp.toLp_const_smul (γ i j) (memLp_top_mul_torusConv hK (u i) (u j))).symm))
      exact hgoal.trans (by simp_rw [← hfun])
    simp only [Function.comp_apply, intLp, energyFunctional_def, htoLp_eq]
    exact (integral_congr_ae (MemLp.coeFn_toLp _)).symm
  rw [heq]
  exact hint_cont.comp hintegrand_cont

end ContinuityAndYoung

/-! ### 3. Energy Dissipation Identity, Monotonicity, and Steady-State Characterization -/

section EnergyDissipationAndSteadyStates

private lemma continuous_mul_norm_torusGrad_sq {n : ℕ} {L : Fin n → ℝ}
    {v μf : PeriodicTorus L → ℝ} (hv : Continuous v) (hμ : IsTorusC2 μf) :
    Continuous (fun x : PeriodicTorus L ↦ v x * ‖torusGrad μf x‖ ^ 2) := by
  rw [show (fun x : PeriodicTorus L ↦ v x * ‖torusGrad μf x‖ ^ 2) =
      fun x ↦ v x * ∑ h : Fin n, (torusPartialDeriv h μf x) ^ 2 from by
    ext x; rw [EuclideanSpace.real_norm_sq_eq]; simp [torusGrad_apply]]
  exact hv.mul (continuous_finsetSum Finset.univ fun h _ ↦ (hμ.continuous_partial h).pow 2)

private lemma continuousOn_trajectory {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} {K : PeriodicTorus L → ℝ}
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsClassicalTrajectory D γ K u₀ u) (i : Fin N) :
    ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ u p.1 i p.2) (Set.Ici 0 ×ˢ Set.univ) := by
  rw [isClassicalTrajectory_def] at hu
  obtain ⟨_, hu_c2, hu_diff, hu_dt_cont, _, _⟩ := hu
  intro ⟨t₀, x₀⟩ hp₀
  have ht₀ : 0 ≤ t₀ := hp₀.1
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let dt : ℝ × PeriodicTorus L → ℝ := fun p ↦ derivWithin (fun r ↦ u r i p.2) (Set.Ici 0) p.1
  have hsub : Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ (Set.univ : Set (PeriodicTorus L)) ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    ((hu_dt_cont i).mono hsub)
  have hM1_pos : 0 < max M 0 + 1 := by positivity
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.continuousAt_iff.mp
    ((hu_c2 t₀ ht₀ i).continuous.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  let δt := min 1 ((ε / 2) / (max M 0 + 1))
  have hδt_pos : 0 < δt := lt_min zero_lt_one (div_pos (half_pos hε) hM1_pos)
  refine ⟨min δt δx, lt_min hδt_pos hδx_pos, fun ⟨s, x⟩ hsx hdist ↦ ?_⟩
  have hs : 0 ≤ s := hsx.1
  rw [Prod.dist_eq] at hdist
  have hst_lt : dist s t₀ < δt := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hxx_lt : dist x x₀ < δx := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hst_lt ⊢
  have hs1 : |s - t₀| < 1 := hst_lt.trans_le (min_le_left _ _)
  have hsub_u : Set.uIcc t₀ s ⊆ Set.Ici (0 : ℝ) := Set.ordConnected_Ici.uIcc_subset ht₀ hs
  have hsub_Icc : Set.uIcc t₀ s ⊆ Set.Icc (0 : ℝ) (t₀ + 1) :=
    Set.ordConnected_Icc.uIcc_subset ⟨ht₀, by linarith⟩ ⟨hs, by linarith [(abs_lt.mp hs1).2]⟩
  have hmvt := (convex_uIcc t₀ s).norm_image_sub_le_of_norm_hasDerivWithin_le (C := max M 0 + 1)
    (fun r hr ↦ (hu_diff r (hsub_u hr) i x).hasDerivWithinAt.mono hsub_u)
    (fun r hr ↦ (hM (r, x) ⟨hsub_Icc hr, trivial⟩).trans (by linarith [le_max_left M 0]))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have h1 : |u s i x - u t₀ i x| < ε / 2 :=
    (hmvt.trans_lt (mul_lt_mul_of_pos_left (hst_lt.trans_le (min_le_right _ _)) hM1_pos)).trans_eq
      (mul_div_cancel₀ _ hM1_pos.ne')
  have h2 : |u t₀ i x - u t₀ i x₀| < ε / 2 := by simpa [Real.dist_eq] using hδx hxx_lt
  calc |u s i x - u t₀ i x₀|
      = |(u s i x - u t₀ i x) + (u t₀ i x - u t₀ i x₀)| := by ring_nf
    _ ≤ |u s i x - u t₀ i x| + |u t₀ i x - u t₀ i x₀| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma continuousOn_torusConv_param {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) {v : ℝ → PeriodicTorus L → ℝ}
    (hv : ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ v p.1 p.2) (Set.Ici 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ torusConv K (v p.1) p.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ hp₀
  let S : Set (ℝ × PeriodicTorus L) := Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ Set.univ
  have hsub : S ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (hv.mono hsub)
  have hS_cont : ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ torusConv K (v p.1) p.2) S := by
    simp only [torusConv_apply]
    refine continuousOn_of_dominated (bound := fun y ↦ ‖K y‖ * M)
      (fun p hp ↦ ?_) (fun p hp ↦ Eventually.of_forall fun y ↦ ?_) (hK.norm.mul_const M)
      (Eventually.of_forall fun y ↦ ?_)
    · have hv_p : Continuous (v p.1) :=
        hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hp.1.1, trivial⟩
      exact hK.aestronglyMeasurable.mul
        (hv_p.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · change ‖K y * v p.1 (p.2 - y)‖ ≤ ‖K y‖ * M
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM (p.1, p.2 - y) ⟨hp.1, trivial⟩)
        (norm_nonneg _)
    · exact continuousOn_const.mul ((hv.mono hsub).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun _ hp ↦ ⟨hp.1, trivial⟩)
  exact (hS_cont (t₀, x₀) ⟨⟨hp₀.1, (lt_add_one t₀).le⟩, trivial⟩).mono_of_mem_nhdsWithin <|
    Filter.mem_of_superset
      (inter_mem_nhdsWithin _ ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨lt_add_one t₀, trivial⟩))
      fun _ ⟨hp1, hp2⟩ ↦ ⟨⟨hp1.1, hp2.1.le⟩, trivial⟩

private lemma hasDerivWithinAt_integral_mul_of_continuousOn_deriv {n : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {W : PeriodicTorus L → ℝ} (hW : Integrable W volume)
    {G G' : ℝ → PeriodicTorus L → ℝ} {t : ℝ} (ht : 0 ≤ t) (hG_cont : ∀ r ≥ 0, Continuous (G r))
    (hG'_cont : ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ G' p.1 p.2) (Set.Ici 0 ×ˢ Set.univ))
    (hG_deriv : ∀ r ≥ 0, ∀ y, HasDerivWithinAt (fun s ↦ G s y) (G' r y) (Set.Ici 0) r) :
    HasDerivWithinAt (fun s ↦ ∫ y : PeriodicTorus L, W y * G s y)
      (∫ y : PeriodicTorus L, W y * G' t y) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hsub : Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (PeriodicTorus L)) ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous (hG'_cont.mono hsub))
  let C := (∫ y : PeriodicTorus L, ‖W y‖) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / C) (div_pos hε hC_pos)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
  have hs0 : 0 ≤ s := hs
  rw [Real.dist_eq] at hdist
  change dist (‖s - t‖⁻¹ * ‖(∫ y : PeriodicTorus L, W y * G s y) -
    (∫ y : PeriodicTorus L, W y * G t y) - (s - t) • (∫ y : PeriodicTorus L, W y * G' t y)‖) 0 < ε
  rw [Real.dist_eq, sub_zero, smul_eq_mul]
  by_cases hst : s = t
  · subst hst; simpa using hε
  · have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have hint_f : ∀ f : PeriodicTorus L → ℝ, Continuous f →
        Integrable (fun y : PeriodicTorus L ↦ W y * f y) volume := fun f hf ↦ by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      exact (hW.norm.mul_const M).mono' (hW.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM y (Set.mem_univ _)) (norm_nonneg _))
    have hG't_cont : Continuous (G' t) :=
      hG'_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
    have h_eq : (∫ y : PeriodicTorus L, W y * G s y) - (∫ y : PeriodicTorus L, W y * G t y) -
        (s - t) * (∫ y : PeriodicTorus L, W y * G' t y) =
        ∫ y : PeriodicTorus L, W y * (G s y - G t y - (s - t) * G' t y) := by
      calc (∫ y : PeriodicTorus L, W y * G s y) - (∫ y : PeriodicTorus L, W y * G t y) -
            (s - t) * (∫ y : PeriodicTorus L, W y * G' t y)
          = (∫ y : PeriodicTorus L, (W y * G s y - W y * G t y)) -
              ∫ y : PeriodicTorus L, (s - t) * (W y * G' t y) := by
            rw [← integral_sub (hint_f (G s) (hG_cont s hs0)) (hint_f (G t) (hG_cont t ht)),
              ← integral_const_mul]
        _ = ∫ y : PeriodicTorus L, ((W y * G s y - W y * G t y) - (s - t) * (W y * G' t y)) :=
            (integral_sub ((hint_f (G s) (hG_cont s hs0)).sub (hint_f (G t) (hG_cont t ht)))
              ((hint_f (G' t) hG't_cont).const_mul (s - t))).symm
        _ = ∫ y : PeriodicTorus L, W y * (G s y - G t y - (s - t) * G' t y) :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have hsub_u : Set.uIcc t s ⊆ Set.Ici (0 : ℝ) := Set.ordConnected_Ici.uIcc_subset ht hs0
    have hs1 : |s - t| < 1 := hdist.trans_le (min_le_right _ _)
    have hsub_Icc : Set.uIcc t s ⊆ Set.Icc (0 : ℝ) (t + 1) :=
      Set.ordConnected_Icc.uIcc_subset ⟨ht, by linarith⟩ ⟨hs0, by linarith [(abs_lt.mp hs1).2]⟩
    have hpt : ∀ y : PeriodicTorus L,
        ‖W y * (G s y - G t y - (s - t) * G' t y)‖ ≤ ‖W y‖ * ((ε / C) * |s - t|) := fun y ↦ by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      let g : ℝ → ℝ := fun q ↦ G q y - q * G' t y
      have hg_diff : ∀ r ∈ Set.uIcc t s,
          HasDerivWithinAt g (G' r y - G' t y) (Set.uIcc t s) r := fun r hr ↦
        ((hG_deriv r (hsub_u hr) y).mono hsub_u).sub
          ((hasDerivWithinAt_id r (Set.uIcc t s)).mul_const (G' t y)) |>.congr_deriv (by ring)
      have hg_bound : ∀ r ∈ Set.uIcc t s, ‖G' r y - G' t y‖ ≤ ε / C := fun r hr ↦ by
        have hr_abs : |r - t| ≤ |s - t| := by
          rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1),
              abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2),
              abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
        have hd : dist (r, y) (t, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          exact hr_abs.trans_lt (hdist.trans_le (min_le_left _ _))
        exact (Real.dist_eq _ _ ▸ hδ (r, y) ⟨hsub_Icc hr, trivial⟩ (t, y)
          ⟨⟨ht, by linarith⟩, trivial⟩ hd).le
      have hmvt := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_diff hg_bound Set.left_mem_uIcc Set.right_mem_uIcc
      have hdiff_g : g s - g t = G s y - G t y - (s - t) * G' t y := by dsimp [g]; ring
      rwa [hdiff_g, Real.norm_eq_abs (s - t)] at hmvt
    have hint_bound : ‖(∫ y : PeriodicTorus L, W y * G s y) -
        (∫ y : PeriodicTorus L, W y * G t y) - (s - t) * (∫ y : PeriodicTorus L, W y * G' t y)‖ ≤
        (∫ y : PeriodicTorus L, ‖W y‖) * ((ε / C) * |s - t|) := by
      rw [h_eq, ← integral_mul_const]
      exact norm_integral_le_of_norm_le (hW.norm.mul_const _) (Eventually.of_forall hpt)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))]
    calc |s - t|⁻¹ * ‖(∫ y : PeriodicTorus L, W y * G s y) -
            (∫ y : PeriodicTorus L, W y * G t y) -
            (s - t) * (∫ y : PeriodicTorus L, W y * G' t y)‖
        ≤ |s - t|⁻¹ * ((∫ y : PeriodicTorus L, ‖W y‖) * ((ε / C) * |s - t|)) :=
          mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (abs_nonneg _))
      _ = (∫ y : PeriodicTorus L, ‖W y‖) * (ε / C) := by field_simp [hst_pos.ne']
      _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hε hC_pos)
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma hasDerivWithinAt_torusConv_param {n : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume)
    {v v' : ℝ → PeriodicTorus L → ℝ} {t : ℝ} (ht : 0 ≤ t) (hv_cont : ∀ r ≥ 0, Continuous (v r))
    (hv'_cont : ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ v' p.1 p.2) (Set.Ici 0 ×ˢ Set.univ))
    (hv_deriv : ∀ r ≥ 0, ∀ z, HasDerivWithinAt (fun s ↦ v s z) (v' r z) (Set.Ici 0) r)
    (x : PeriodicTorus L) :
    HasDerivWithinAt (fun s ↦ torusConv K (v s) x) (torusConv K (v' t) x) (Set.Ici 0) t := by
  simp only [torusConv_apply]
  exact hasDerivWithinAt_integral_mul_of_continuousOn_deriv (G := fun s y ↦ v s (x - y))
    (G' := fun s y ↦ v' s (x - y)) hK ht
    (fun r hr ↦ (hv_cont r hr).comp (continuous_const.sub continuous_id))
    (hv'_cont.comp (continuous_fst.prodMk
      ((continuous_const : Continuous fun _ : ℝ × PeriodicTorus L ↦ x).sub
        continuous_snd)).continuousOn fun _ hp ↦ ⟨hp.1, trivial⟩)
    (fun r hr y ↦ hv_deriv r hr (x - y))

private lemma hasDerivWithinAt_integral_of_continuousOn_deriv {n : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {F F' : ℝ → PeriodicTorus L → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF_cont : ∀ r ≥ 0, Continuous (F r))
    (hF'_cont : ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ F' p.1 p.2) (Set.Ici 0 ×ˢ Set.univ))
    (hF_deriv : ∀ r ≥ 0, ∀ x, HasDerivWithinAt (fun s ↦ F s x) (F' r x) (Set.Ici 0) r) :
    HasDerivWithinAt (fun s ↦ ∫ x : PeriodicTorus L, F s x)
      (∫ x : PeriodicTorus L, F' t x) (Set.Ici 0) t := by
  simpa only [one_mul] using hasDerivWithinAt_integral_mul_of_continuousOn_deriv
    (integrable_const (1 : ℝ)) ht hF_cont hF'_cont hF_deriv

/-- Free-energy dissipation identity along any positive classical trajectory: under symmetric
interactions `γ.IsSymm` and an integrable reflection-symmetric kernel `K`,
$\frac{d}{dt} E[u(t)] = -\mathcal{D}[u(t)]$ on $[0, \infty)$. -/
theorem hasDerivWithinAt_energyFunctional {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ energyFunctional D γ K (u s))
      (-energyDissipation D γ K (u t)) (Set.Ici 0) t := by
  rw [isPositiveClassicalTrajectory_def] at hu
  obtain ⟨htraj, hu_pos⟩ := hu
  have hu_contOn := continuousOn_trajectory htraj
  rw [isClassicalTrajectory_def] at htraj
  obtain ⟨_, hu_c2, hu_diff, hu_dt_cont, _, hu_pde⟩ := htraj
  let dt : ℝ → Fin N → PeriodicTorus L → ℝ :=
    fun s i x ↦ derivWithin (fun r ↦ u r i x) (Set.Ici 0) s
  let F : ℝ → PeriodicTorus L → ℝ := fun s x ↦ ∑ i : Fin N, u s i x *
    (D i * Real.log (u s i x) + (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u s j) x)
  let F' : ℝ → PeriodicTorus L → ℝ := fun s x ↦ ∑ i : Fin N,
    (dt s i x * (D i * Real.log (u s i x) +
      (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u s j) x + D i) +
      (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * (u s i x * torusConv K (fun y ↦ dt s j y) x))
  have hF_cont : ∀ r ≥ 0, Continuous (F r) := fun r hr ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (hu_c2 r hr i).continuous.mul
      ((continuous_const.mul ((hu_c2 r hr i).continuous.log fun x ↦ (hu_pos r hr i x).ne')).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_torusConv_of_continuous hK
            (hu_c2 r hr j).continuous))))
  have hF'_cont : ContinuousOn (fun p : ℝ × PeriodicTorus L ↦ F' p.1 p.2)
      (Set.Ici 0 ×ˢ Set.univ) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hlog_on := (hu_contOn i).log fun p hp ↦ (hu_pos p.1 hp.1 i p.2).ne'
    have hconv_u := fun j ↦
      continuousOn_torusConv_param (v := fun s y ↦ u s j y) hK (hu_contOn j)
    have hconv_dt := fun j ↦
      continuousOn_torusConv_param (v := fun s y ↦ dt s j y) hK (hu_dt_cont j)
    refine ((hu_dt_cont i).mul (((continuousOn_const.mul hlog_on).add
      (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (hconv_u j)))).add continuousOn_const)).add ?_
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul ((hu_contOn i).mul (hconv_dt j)))
  have hF_deriv : ∀ r ≥ 0, ∀ x, HasDerivWithinAt (fun s ↦ F s x) (F' r x) (Set.Ici 0) r :=
    fun r hr x ↦ by
      refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
      have hd_ent : HasDerivWithinAt (fun s ↦ D i * (u s i x * Real.log (u s i x)))
          (D i * ((Real.log (u r i x) + 1) * dt r i x)) (Set.Ici 0) r := by
        have hml := (Real.hasDerivAt_mul_log (hu_pos r hr i x).ne').comp_hasDerivWithinAt r
          (hu_diff r hr i x).hasDerivWithinAt
        exact hml.const_mul (D i)
      have hd_conv : ∀ j, HasDerivWithinAt (fun s ↦ γ i j * torusConv K (u s j) x)
          (γ i j * torusConv K (fun y ↦ dt r j y) x) (Set.Ici 0) r := fun j ↦
        (hasDerivWithinAt_torusConv_param hK hr (fun q hq ↦ (hu_c2 q hq j).continuous)
          (hu_dt_cont j) (fun q hq z ↦ (hu_diff q hq j z).hasDerivWithinAt) x).const_mul (γ i j)
      have hd_int := (hu_diff r hr i x).hasDerivWithinAt.mul
        ((HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hd_conv j).const_mul (1 / 2 : ℝ))
      refine ((hd_ent.add hd_int).congr (fun s _ ↦ by dsimp; ring) (by dsimp; ring)).congr_deriv ?_
      dsimp only [dt]
      have hinner : u r i x * ((1 / 2 : ℝ) * ∑ j : Fin N,
          γ i j * torusConv K (fun y ↦ dt r j y) x) =
          (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * (u r i x * torusConv K (fun y ↦ dt r j y) x) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner]; ring
  have hdE := hasDerivWithinAt_integral_of_continuousOn_deriv ht hF_cont hF'_cont hF_deriv
  rw [show (fun s ↦ ∫ x : PeriodicTorus L, F s x) = fun s ↦ energyFunctional D γ K (u s) from
    funext fun s ↦ (energyFunctional_def D γ K (u s)).symm] at hdE
  refine hdE.congr_deriv ?_
  have hdt_cont_t : ∀ i, Continuous (dt t i) := fun i ↦
    (hu_dt_cont i).comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
  have ha_int : ∀ i : Fin N, Integrable (fun x : PeriodicTorus L ↦ dt t i x *
      (D i * Real.log (u t i x) +
        (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u t j) x + D i)) volume := fun i ↦
    ((hdt_cont_t i).mul ((((continuous_const.mul ((hu_c2 t ht i).continuous.log fun x ↦
      (hu_pos t ht i x).ne')).add (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_torusConv_of_continuous hK
          (hu_c2 t ht j).continuous)))).add continuous_const)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb_int : ∀ i j : Fin N, Integrable (fun x : PeriodicTorus L ↦
      γ i j * (u t i x * torusConv K (fun y ↦ dt t j y) x)) volume := fun i j ↦
    (continuous_const.mul ((hu_c2 t ht i).continuous.mul (continuous_torusConv_of_continuous hK
      (hdt_cont_t j)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hswap_sum : (∑ i : Fin N, (1 / 2 : ℝ) * ∑ j : Fin N,
      γ i j * ∫ x : PeriodicTorus L, u t i x * torusConv K (dt t j) x) = ∑ i : Fin N,
      (1 / 2 : ℝ) * ∑ j : Fin N,
        γ i j * ∫ x : PeriodicTorus L, dt t i x * torusConv K (u t j) x := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_mul_torusConv_eq_of_even hK hKeven (hu_c2 t ht j).continuous (hdt_cont_t i),
        hγ.apply j i]
  have hint_F' : ∫ x : PeriodicTorus L, F' t x = ∑ i : Fin N, ∫ x : PeriodicTorus L,
      dt t i x * (speciesPotential D γ K (u t) i x + D i) := by
    have hb_sum := fun i ↦
      (integrable_finsetSum Finset.univ fun j _ ↦ hb_int i j).const_mul (1 / 2 : ℝ)
    have hsplit_i : ∀ i : Fin N, (∫ x : PeriodicTorus L,
        (dt t i x * (D i * Real.log (u t i x) + (1 / 2 : ℝ) * ∑ j : Fin N,
          γ i j * torusConv K (u t j) x + D i) + (1 / 2 : ℝ) * ∑ j : Fin N,
          γ i j * (u t i x * torusConv K (fun y ↦ dt t j y) x))) =
        (∫ x : PeriodicTorus L, dt t i x * (D i * Real.log (u t i x) +
          (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u t j) x + D i)) + (1 / 2 : ℝ) *
          ∑ j : Fin N, γ i j * ∫ x : PeriodicTorus L, u t i x * torusConv K (dt t j) x :=
      fun i ↦ (integral_add (ha_int i) (hb_sum i)).trans <| by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hb_int i j]
        exact congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _))
    rw [show ∫ x : PeriodicTorus L, F' t x = ∑ i : Fin N, ∫ x : PeriodicTorus L,
      (dt t i x * (D i * Real.log (u t i x) + (1 / 2 : ℝ) * ∑ j : Fin N,
        γ i j * torusConv K (u t j) x + D i) + (1 / 2 : ℝ) * ∑ j : Fin N,
        γ i j * (u t i x * torusConv K (fun y ↦ dt t j y) x)) from
      integral_finsetSum Finset.univ fun i _ ↦ (ha_int i).add (hb_sum i)]
    simp_rw [hsplit_i, Finset.sum_add_distrib, hswap_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc_int : ∀ j : Fin N, Integrable
        (fun x : PeriodicTorus L ↦ γ i j * (dt t i x * torusConv K (u t j) x)) volume := fun j ↦
      (continuous_const.mul ((hdt_cont_t i).mul (continuous_torusConv_of_continuous hK
        (hu_c2 t ht j).continuous))).integrable_of_hasCompactSupport (.of_compactSpace _)
    have heq_rhs : (fun x : PeriodicTorus L ↦
        dt t i x * ((1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u t j) x)) =
        fun x ↦ (1 / 2 : ℝ) * ∑ j : Fin N, γ i j * (dt t i x * torusConv K (u t j) x) := by
      ext x; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hc_prod_int : Integrable (fun x : PeriodicTorus L ↦
        dt t i x * ((1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u t j) x)) volume := by
      rw [heq_rhs]; exact (integrable_finsetSum Finset.univ fun j _ ↦ hc_int j).const_mul (1 / 2)
    rw [show (1 / 2 : ℝ) * (∑ j : Fin N, γ i j * ∫ x : PeriodicTorus L,
        dt t i x * torusConv K (u t j) x) = ∫ x : PeriodicTorus L,
        dt t i x * ((1 / 2 : ℝ) * ∑ j : Fin N, γ i j * torusConv K (u t j) x) by
      rw [heq_rhs, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hc_int j]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm)]
    refine (integral_add (ha_int i) hc_prod_int).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    change dt t i x * (D i * Real.log (u t i x) + (1 / 2 : ℝ) * ∑ j : Fin N,
        γ i j * torusConv K (u t j) x + D i) + dt t i x * ((1 / 2 : ℝ) *
        ∑ j : Fin N, γ i j * torusConv K (u t j) x) =
      dt t i x * (speciesPotential D γ K (u t) i x + D i)
    rw [speciesPotential_def]; ring
  rw [hint_F']
  have hdiss_i : ∀ i : Fin N, (∫ x : PeriodicTorus L,
      dt t i x * (speciesPotential D γ K (u t) i x + D i)) =
      -∫ x : PeriodicTorus L, u t i x * ‖torusGrad (speciesPotential D γ K (u t) i) x‖ ^ 2 :=
    fun i ↦ by
      let μi := speciesPotential D γ K (u t) i
      have hμ_c2 := isTorusC2_speciesPotential D γ hK (hu_c2 t ht) (hu_pos t ht) i
      have hdt_eq : ∀ x, dt t i x = torusDiv (fun y ↦ u t i y • torusGrad μi y) x := fun x ↦
        (hu_pde t ht i x).trans
          (advectionDiffusionRHS_eq_div_log_flux D γ hK (hu_c2 t ht) (hu_pos t ht) i x)
      have hflux_c1 : ∀ h, IsTorusC1 (fun x : PeriodicTorus L ↦ (u t i x • torusGrad μi x) h) :=
        fun h ↦ by
          rw [show (fun x : PeriodicTorus L ↦ (u t i x • torusGrad μi x) h) =
              fun x ↦ u t i x * torusPartialDeriv h μi x from by ext x; simp [torusGrad_apply]]
          exact isTorusC1_mul (hu_c2 t ht i).toIsTorusC1 (hμ_c2.isTorusC1_partial h)
      have hdiv_cont : Continuous (torusDiv (fun y ↦ u t i y • torusGrad μi y)) := by
        rw [funext (torusDiv_def _)]
        exact continuous_finsetSum Finset.univ fun h _ ↦ (hflux_c1 h).continuous_partial h
      calc ∫ x : PeriodicTorus L, dt t i x * (μi x + D i)
          = ∫ x : PeriodicTorus L, (torusDiv (fun y ↦ u t i y • torusGrad μi y) x * μi x +
              torusDiv (fun y ↦ u t i y • torusGrad μi y) x * D i) :=
            integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hdt_eq x]; ring)
        _ = (∫ x : PeriodicTorus L, torusDiv (fun y ↦ u t i y • torusGrad μi y) x * μi x) +
              ∫ x : PeriodicTorus L, torusDiv (fun y ↦ u t i y • torusGrad μi y) x * D i :=
            integral_add
              ((hdiv_cont.mul hμ_c2.continuous).integrable_of_hasCompactSupport
                (.of_compactSpace _))
              ((hdiv_cont.mul continuous_const).integrable_of_hasCompactSupport
                (.of_compactSpace _))
        _ = -∫ x : PeriodicTorus L, u t i x * ‖torusGrad μi x‖ ^ 2 := by
            rw [integral_mul_const, integral_torusDiv_eq_zero hflux_c1, zero_mul, add_zero]
            exact integral_torusDiv_smul_torusGrad_mul (hu_c2 t ht i).toIsTorusC1 hμ_c2
  simp_rw [hdiss_i, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (integral_finsetSum Finset.univ fun i _ ↦
    (continuous_mul_norm_torusGrad_sq (hu_c2 t ht i).continuous
      (isTorusC2_speciesPotential D γ hK (hu_c2 t ht) (hu_pos t ht) i))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)).symm

/-- Monotonicity of the free-energy functional: under symmetric interactions `γ.IsSymm` and an
integrable reflection-symmetric kernel `K`, `t ↦ energyFunctional D γ K (u t)` is non-increasing
on $[0, \infty)$ along every positive classical trajectory. -/
theorem antitoneOn_energyFunctional {n N : ℕ} {L : Fin n → ℝ} [∀ j, Fact (0 < L j)]
    {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) :
    AntitoneOn (fun t ↦ energyFunctional D γ K (u t)) (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_energyFunctional hγ hK hKeven hu ht).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_energyFunctional hγ hK hKeven hu
      (interior_subset ht)).mono interior_subset)
    (fun _ ht ↦ neg_nonpos.mpr
      (energyDissipation_nonneg D γ K fun i x ↦
        (((isPositiveClassicalTrajectory_def D γ K u₀ u).mp hu).2 _ (interior_subset ht) i x).le))

/-- Vanishing of `energyDissipation` on a strictly positive $C^2$ profile is equivalent to
spatial constancy (zero gradient) of every species chemical potential `speciesPotential`. -/
theorem energyDissipation_eq_zero_iff_grad_potential_zero {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume)
    {u : Fin N → PeriodicTorus L → ℝ} (hu_c2 : ∀ i, IsTorusC2 (u i))
    (hu_pos : ∀ i x, 0 < u i x) :
    energyDissipation D γ K u = 0 ↔
      ∀ i x, torusGrad (speciesPotential D γ K u i) x = 0 := by
  let g : PeriodicTorus L → ℝ := fun x ↦
    ∑ i : Fin N, u i x * ‖torusGrad (speciesPotential D γ K u i) x‖ ^ 2
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_mul_norm_torusGrad_sq (hu_c2 i).continuous
        (isTorusC2_speciesPotential D γ hK hu_c2 hu_pos i)
  have hg_nonneg : 0 ≤ g := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_pos i x).le (sq_nonneg _)
  rw [energyDissipation_def,
    show (∫ x : PeriodicTorus L,
      ∑ i : Fin N, u i x * ‖torusGrad (speciesPotential D γ K u i) x‖ ^ 2) = ∫ x, g x from rfl,
    integral_eq_zero_iff_of_nonneg hg_nonneg
      (hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)),
    hg_cont.ae_eq_iff_eq volume continuous_zero]
  constructor
  · intro hg0 i x
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hu_pos j x).le (sq_nonneg _)).mp (congrFun hg0 x) i (Finset.mem_univ i)
    exact norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hu_pos i x).ne'))
  · intro hgrad; ext x; exact Finset.sum_eq_zero fun i _ ↦ by simp [hgrad i x]

/-- On strictly positive $C^2$ profiles, vanishing of `energyDissipation` is equivalent to
being a classical steady state `IsSteadyState D γ K u` of the advection-diffusion system. -/
theorem energyDissipation_eq_zero_iff_isSteadyState {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ}
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume)
    {u : Fin N → PeriodicTorus L → ℝ} (hu_c2 : ∀ i, IsTorusC2 (u i))
    (hu_pos : ∀ i x, 0 < u i x) :
    energyDissipation D γ K u = 0 ↔ IsSteadyState D γ K u := by
  constructor
  · intro hdiss
    have hgrad := (energyDissipation_eq_zero_iff_grad_potential_zero hK hu_c2 hu_pos).mp hdiss
    refine (isSteadyState_iff D γ K u).mpr ⟨hu_c2, fun i x ↦ ?_⟩
    rw [advectionDiffusionRHS_eq_div_log_flux D γ hK hu_c2 hu_pos i x, torusDiv_def]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [show (fun y : PeriodicTorus L ↦
        (u i y • torusGrad (speciesPotential D γ K u i) y) h) = fun _ ↦ 0 from by
      ext y; simp [hgrad i y], torusPartialDeriv_const]
  · intro hss
    obtain ⟨_, hRHS⟩ := (isSteadyState_iff D γ K u).mp hss
    have hterm_zero : ∀ i : Fin N,
        (∫ x : PeriodicTorus L,
          u i x * ‖torusGrad (speciesPotential D γ K u i) x‖ ^ 2) = 0 := fun i ↦ by
      have hibp := integral_torusDiv_smul_torusGrad_mul (hu_c2 i).toIsTorusC1
        (isTorusC2_speciesPotential D γ hK hu_c2 hu_pos i)
      have hlhs : (∫ x : PeriodicTorus L,
          torusDiv (fun y ↦ u i y • torusGrad (speciesPotential D γ K u i) y) x *
            speciesPotential D γ K u i x) = 0 := by
        refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (integral_zero _ _)
        rw [← advectionDiffusionRHS_eq_div_log_flux D γ hK hu_c2 hu_pos i x, hRHS i x, zero_mul]
      linarith
    rw [energyDissipation_def, integral_finsetSum Finset.univ fun i _ ↦
      (continuous_mul_norm_torusGrad_sq (hu_c2 i).continuous
        (isTorusC2_speciesPotential D γ hK hu_c2 hu_pos i))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)]
    exact Finset.sum_eq_zero fun i _ ↦ hterm_zero i

/-- If a positive classical trajectory takes equal free-energy values at times $t \ge 0$ and
$t + \tau$ ($\tau > 0$), then the free energy is constant on $[t, t + \tau]$ and every state
`u s` for $s \in [t, t + \tau]$ is a classical steady state, ruling out non-stationary
time-periodic positive solutions. -/
theorem isSteadyState_of_energyFunctional_eq_on_Icc {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hE : energyFunctional D γ K (u t) = energyFunctional D γ K (u (t + τ))) :
    ∀ s ∈ Set.Icc t (t + τ),
      energyFunctional D γ K (u s) = energyFunctional D γ K (u t) ∧
        IsSteadyState D γ K (u s) := by
  have hanti := antitoneOn_energyFunctional hγ hK hKeven hu
  have hconst : ∀ r ∈ Set.Icc t (t + τ),
      energyFunctional D γ K (u r) = energyFunctional D γ K (u t) := fun r hr ↦ by
    have h1 := hanti ht (ht.trans hr.1) hr.1
    have h2 := hanti (ht.trans hr.1) (show 0 ≤ t + τ by linarith) hr.2
    linarith
  intro s hs
  refine ⟨hconst s hs, ?_⟩
  have hs0 : 0 ≤ s := ht.trans hs.1
  have hd1 := (hasDerivWithinAt_energyFunctional hγ hK hKeven hu hs0).mono
    (fun r (hr : r ∈ Set.Icc t (t + τ)) ↦ ht.trans hr.1)
  have hd2 := (hasDerivWithinAt_const s (Set.Icc t (t + τ))
    (energyFunctional D γ K (u t))).congr hconst (hconst s hs)
  have huniq := (uniqueDiffOn_Icc (by linarith : t < t + τ) s hs).eq_deriv
    (Set.Icc t (t + τ)) hd1 hd2
  have hpos := ((isPositiveClassicalTrajectory_def D γ K u₀ u).mp hu).2
  have hc2 :=
    ((isClassicalTrajectory_def D γ K u₀ u).mp
      ((isPositiveClassicalTrajectory_def D γ K u₀ u).mp hu).1).2.1
  exact (energyDissipation_eq_zero_iff_isSteadyState hK (hc2 s hs0) (hpos s hs0)).mp
    (by linarith)

/-- Any positive classical trajectory whose free energy is periodic with positive period $\tau > 0$
has constant free energy $E[u(t)] = E[u_0]$ and consists entirely of steady states for all
$t \ge 0$. -/
theorem isSteadyState_of_periodic_energy {n N : ℕ} {L : Fin n → ℝ}
    [∀ j, Fact (0 < L j)] {D : Fin N → ℝ} {γ : Matrix (Fin N) (Fin N) ℝ} (hγ : γ.IsSymm)
    {K : PeriodicTorus L → ℝ} (hK : Integrable K volume) (hKeven : ∀ x, K (-x) = K x)
    {u₀ : Fin N → PeriodicTorus L → ℝ} {u : ℝ → Fin N → PeriodicTorus L → ℝ}
    (hu : IsPositiveClassicalTrajectory D γ K u₀ u) {τ : ℝ} (hτ : 0 < τ)
    (hper : ∀ t ≥ 0, energyFunctional D γ K (u (t + τ)) = energyFunctional D γ K (u t)) :
    ∀ t ≥ 0, energyFunctional D γ K (u t) = energyFunctional D γ K u₀ ∧
      IsSteadyState D γ K (u t) := by
  intro t ht
  have hss := (isSteadyState_of_energyFunctional_eq_on_Icc hγ hK hKeven hu ht hτ (hper t ht).symm)
    t ⟨le_rfl, by linarith⟩ |>.2
  have hu0 : u 0 = u₀ :=
    ((isClassicalTrajectory_def D γ K u₀ u).mp
      ((isPositiveClassicalTrajectory_def D γ K u₀ u).mp hu).1).1
  have hE_eq : energyFunctional D γ K (u t) = energyFunctional D γ K u₀ := by
    by_cases ht0 : t = 0
    · rw [ht0, hu0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨k, hk⟩ := exists_nat_gt (t / τ)
      have htk : t ≤ (k : ℝ) * τ := ((div_lt_iff₀ hτ).mp hk).le
      have hEk : ∀ m : ℕ, energyFunctional D γ K (u ((m : ℝ) * τ)) =
          energyFunctional D γ K (u 0) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show ((m + 1 : ℕ) : ℝ) * τ = (m : ℝ) * τ + τ by push_cast; ring,
            hper _ (by positivity), ih]
      have hon := isSteadyState_of_energyFunctional_eq_on_Icc hγ hK hKeven hu le_rfl
        (lt_of_lt_of_le ht_pos htk) (by simpa using (hEk k).symm) t ⟨ht, by simpa using htk⟩
      exact hu0 ▸ hon.1
  exact ⟨hE_eq, hss⟩

end EnergyDissipationAndSteadyStates

end Papers.arxiv_2206_07398

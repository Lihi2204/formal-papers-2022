module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas, "Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks", arXiv:2206.00290 (v1), https://arxiv.org/abs/2206.00290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Resolvent
public import TauCeti.Analysis.GradientFlow.MinimizingMovement

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.Data.EReal.Operations

/-!
# JKO Wasserstein Gradient Flow and Boltzmann Entropy on Proper Metric Spaces

This module formalizes the abstract 2-Wasserstein / JKO variational framework from Sections 2
and 5 of *Discrete Gradient Flow Approximations of High Dimensional Evolution Partial Differential
Equations via Deep Neural Networks* (`arXiv:2206.00290v1`), under standard Lean axioms:

1. **2-Wasserstein distance and coupling characterizations** (Section 2, lines 206–222):
   marginal characterization (`isCoupling_iff_marginals_eq`) and exact infimum over coupled random
   variables (`wassersteinEDist_sq_le_expected_sq_dist`,
   `wassersteinEDist_sq_eq_iInf_coupling_expected_sq`).
2. **JKO functional, strict mixture convexity, minimizer uniqueness, and minimizing movements**
   (Section 2, lines 203–211; Section 5, lines 846–851):
   - `boltzmannEntropyW2`, `jkoObjective`, `jkoEnergyScaled`, and their equivalence with
     `TauCeti.moreauYosidaResolvent` (`mem_moreauYosidaResolvent_iff_isMin_jkoObjective`,
     `jkoEnergyScaled_eq_tau_mul_jkoObjective`,
     `mem_moreauYosidaResolvent_iff_isMin_jkoEnergyScaled`).
   - Entropy lower bound (`boltzmannEntropy_lower_bound_of_integrable_exp`) and strict mixture
     convexity on the finite-entropy domain (`jkoObjective_convex_mixture_lt_of_integrable_exp`,
     `jkoObjective_midpoint_lt_of_integrable_exp`).
   - Existence and uniqueness (`∃!`) of JKO steps (`existsUnique_jkoStep_of_isFiniteMeasure`),
     discrete JKO sequences (`exists_jkoSequence_of_isFiniteMeasure`), and continuous-time
     `1/2`-Hölder generalized minimizing movements as `τ_k → 0`
     (`exists_isGeneralizedMinimizingMovement_jko_of_isFiniteMeasure`) on proper separable metric
     spaces with a nonzero finite reference measure `m`.

## Main declarations

- `Papers.«arxiv-2206.00290».isCoupling_iff_marginals_eq`,
  `Papers.«arxiv-2206.00290».wassersteinEDist_sq_le_expected_sq_dist`,
  `Papers.«arxiv-2206.00290».wassersteinEDist_sq_eq_iInf_coupling_expected_sq`
- `Papers.«arxiv-2206.00290».boltzmannEntropyW2`, `Papers.«arxiv-2206.00290».jkoObjective`,
  `Papers.«arxiv-2206.00290».jkoEnergyScaled`,
  `Papers.«arxiv-2206.00290».mem_moreauYosidaResolvent_iff_isMin_jkoObjective`
- `Papers.«arxiv-2206.00290».boltzmannEntropy_lower_bound_of_integrable_exp`,
  `Papers.«arxiv-2206.00290».jkoObjective_convex_mixture_lt_of_integrable_exp`,
  `Papers.«arxiv-2206.00290».jkoObjective_midpoint_lt_of_integrable_exp`
- `Papers.«arxiv-2206.00290».existsUnique_jkoStep_of_isFiniteMeasure`,
  `Papers.«arxiv-2206.00290».exists_jkoSequence_of_isFiniteMeasure`,
  `Papers.«arxiv-2206.00290».exists_isGeneralizedMinimizingMovement_jko_of_isFiniteMeasure`

## Source correspondence

From `Operations-Research-template.tex` (`arXiv:2206.00290v1`):
Section 2 (`\label{eq:jko}`, lines 203–222) and Section 5 (lines 846–851).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00290

open Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal ProbabilityTheory

local instance instFactOneLeTwoJKO : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-! ### 2-Wasserstein Distance and Coupling Characterizations -/

section Couplings

variable {X : Type*} [MeasurableSpace X]

/-- Marginal characterization of a coupling `π` of `μ₁` and `μ₂`: `IsCoupling π μ₁ μ₂` holds if
and only if for every measurable set `A ⊆ X`, `π(A × univ) = μ₁(A)` and `π(univ × A) = μ₂(A)`. -/
theorem isCoupling_iff_marginals_eq {π : Measure (X × X)} {μ₁ μ₂ : Measure X} :
    IsCoupling π μ₁ μ₂ ↔
      (∀ A : Set X, MeasurableSet A → π (A ×ˢ Set.univ) = μ₁ A) ∧
      (∀ A : Set X, MeasurableSet A → π (Set.univ ×ˢ A) = μ₂ A) := by
  constructor
  · intro h
    exact ⟨fun A hA ↦ h.measure_prod_univ hA, fun A hA ↦ h.measure_univ_prod hA⟩
  · rintro ⟨h1, h2⟩
    exact isCoupling_of_measure_prod_univ_of_measure_univ_prod h1 h2

/-- Any coupled pair of measurable random variables `(X, Y)` on `(Ω, P)` with pushforward laws
`P.map X = μ₁` and `P.map Y = μ₂` upper-bounds `W₂(μ₁, μ₂)² ≤ ∫⁻ ω, edist (X ω) (Y ω) ^ 2 dP`. -/
theorem wassersteinEDist_sq_le_expected_sq_dist {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [PseudoEMetricSpace E]
    {P : Measure Ω} {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) :
    wassersteinEDist 2 (P.map X) (P.map Y) ^ 2 ≤
      ∫⁻ ω, edist (X ω) (Y ω) ^ 2 ∂P := by
  have hcouple : IsCoupling (P.map fun ω ↦ (X ω, Y ω)) (P.map X) (P.map Y) :=
    isCoupling_map_prodMk_of_aemeasurable hX hY rfl rfl
  have hle := wassersteinEDist_rpow_le_lintegral (p := 2) hd (by norm_num) (by simp) hcouple
  have hmap : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂(P.map fun ω ↦ (X ω, Y ω)) =
      ∫⁻ ω, edist (X ω) (Y ω) ^ 2 ∂P := by
    rw [lintegral_map' (hd.pow_const _).aemeasurable (hX.prodMk hY)]
    simp
  simpa using hle.trans_eq hmap

/-- Exact infimum characterization of the squared 2-Wasserstein distance over coupled random
variables on the canonical product sample space `E × E`:
`W₂(μ₁, μ₂)² = ⨅ (P : Measure (E × E)) (X Y : E × E → E), ... ∫⁻ ω, edist (X ω) (Y ω) ^ 2 dP`,
taken over all `AEMeasurable` random variables `(X, Y)` on `(E × E, P)` with `P.map X = μ₁` and
`P.map Y = μ₂`. -/
theorem wassersteinEDist_sq_eq_iInf_coupling_expected_sq {E : Type*}
    [MeasurableSpace E] [PseudoEMetricSpace E]
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) (μ₁ μ₂ : Measure E) :
    wassersteinEDist 2 μ₁ μ₂ ^ 2 =
      ⨅ (P : Measure (E × E)) (X : E × E → E) (Y : E × E → E)
        (_ : AEMeasurable X P) (_ : AEMeasurable Y P)
        (_ : P.map X = μ₁) (_ : P.map Y = μ₂),
        ∫⁻ ω, edist (X ω) (Y ω) ^ 2 ∂P := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun P ↦ le_iInf fun X ↦ le_iInf fun Y ↦
      le_iInf fun hX ↦ le_iInf fun hY ↦ le_iInf fun h1 ↦ le_iInf fun h2 ↦ ?_
    rw [← h1, ← h2]
    exact wassersteinEDist_sq_le_expected_sq_dist hX hY hd
  · have hbridge := wassersteinEDist_rpow_eq_transportCost (p := 2) hd (by norm_num) (by simp) μ₁ μ₂
    have hpow : wassersteinEDist 2 μ₁ μ₂ ^ 2 =
        transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) μ₁ μ₂ := by
      simpa using hbridge
    rw [hpow]
    refine le_transportCost fun π hπ ↦ ?_
    refine iInf_le_of_le π (iInf_le_of_le Prod.fst (iInf_le_of_le Prod.snd
      (iInf_le_of_le measurable_fst.aemeasurable (iInf_le_of_le measurable_snd.aemeasurable
        (iInf_le_of_le hπ.fst_eq (iInf_le_of_le hπ.snd_eq ?_))))))
    simp

end Couplings

/-! ### The JKO Objective, Strict Mixture Convexity, and Minimizer Uniqueness -/

section JKODefs

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]

/-- The Boltzmann entropy functional `Ent_m(μ) = ∫ ρ log ρ dm` lifted to the quadratic
Wasserstein space `P₂(X)`. -/
def boltzmannEntropyW2 (m : Measure X) (μ : WassersteinSpace 2 X) : EReal :=
  boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X)

lemma boltzmannEntropyW2_def (m : Measure X) (μ : WassersteinSpace 2 X) :
    boltzmannEntropyW2 m μ = boltzmannEntropy m ((μ : ProbabilityMeasure X) : Measure X) := by rfl

end JKODefs

section JKOProper

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X]

/-- The JKO step objective `μ ↦ Ent_m(μ) + W₂(μPrev, μ)² / (2 τ)` on `P₂(X)`. -/
def jkoObjective (m : Measure X) (τ : ℝ≥0) (μPrev μ : WassersteinSpace 2 X) : EReal :=
  boltzmannEntropyW2 m μ + (edist μPrev μ ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞)

lemma jkoObjective_def (m : Measure X) (τ : ℝ≥0) (μPrev μ : WassersteinSpace 2 X) :
    jkoObjective m τ μPrev μ =
      boltzmannEntropyW2 m μ + (edist μPrev μ ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) := by rfl

/-- The scaled JKO objective `(1 / 2) W₂(μPrev, μ)² + τ Ent_m(μ)` on `P₂(X)` for `τ > 0`. -/
def jkoEnergyScaled (m : Measure X) (τ : ℝ≥0) (μPrev μ : WassersteinSpace 2 X) : EReal :=
  ((edist μPrev μ ^ 2 / 2 : ℝ≥0∞) : EReal) + ((τ : ℝ) : EReal) * boltzmannEntropyW2 m μ

lemma jkoEnergyScaled_def (m : Measure X) (τ : ℝ≥0) (μPrev μ : WassersteinSpace 2 X) :
    jkoEnergyScaled m τ μPrev μ =
      ((edist μPrev μ ^ 2 / 2 : ℝ≥0∞) : EReal) +
        ((τ : ℝ) : EReal) * boltzmannEntropyW2 m μ := by rfl

/-- Exact characterization of the JKO resolvent
`TauCeti.moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev` as the set of global minimizers of
`jkoObjective m τ μPrev` on `P₂(X)`. -/
theorem mem_moreauYosidaResolvent_iff_isMin_jkoObjective (m : Measure X) (τ : ℝ≥0)
    (μPrev μ : WassersteinSpace 2 X) :
    μ ∈ moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev ↔
      ∀ ν : WassersteinSpace 2 X, jkoObjective m τ μPrev μ ≤ jkoObjective m τ μPrev ν := by
  rw [mem_moreauYosidaResolvent_iff]
  constructor
  · exact fun ⟨_, h⟩ ν ↦ h ν (edist_ne_top μPrev ν)
  · exact fun h ↦ ⟨edist_ne_top μPrev μ, fun ν _ ↦ h ν⟩

/-- For `τ > 0` and any law `μ ∈ P₂(X)`, the scaled JKO energy
`(1 / 2) W₂(μPrev, μ)² + τ Ent_m(μ)` equals `τ * jkoObjective m τ μPrev μ`. -/
theorem jkoEnergyScaled_eq_tau_mul_jkoObjective {m : Measure X} {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev μ : WassersteinSpace 2 X) :
    jkoEnergyScaled m τ μPrev μ = ((τ : ℝ) : EReal) * jkoObjective m τ μPrev μ := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hτ_ne : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hτ.ne'
  have hpen : ((τ : ℝ) : EReal) * ((edist μPrev μ ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      ((edist μPrev μ ^ 2 / 2 : ℝ≥0∞) : EReal) := by
    have h1 : ((τ : ℝ) : EReal) = ((τ : ℝ≥0∞) : EReal) := rfl
    rw [h1, ← EReal.coe_ennreal_mul]
    congr 1
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, mul_left_comm (τ : ℝ≥0∞) (2 : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hτ_ne
        ENNReal.coe_ne_top, mul_one, ENNReal.div_eq_inv_mul]
  rw [jkoEnergyScaled_def, jkoObjective_def, EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr hτ_pos.le) (EReal.coe_ne_top _), hpen, add_comm]

/-- For `τ > 0`, global minimization of `jkoEnergyScaled m τ μPrev` is equivalent to membership in
`moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev`. -/
theorem mem_moreauYosidaResolvent_iff_isMin_jkoEnergyScaled {m : Measure X} {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev μ : WassersteinSpace 2 X) :
    μ ∈ moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev ↔
      ∀ ν : WassersteinSpace 2 X, jkoEnergyScaled m τ μPrev μ ≤ jkoEnergyScaled m τ μPrev ν := by
  rw [mem_moreauYosidaResolvent_iff_isMin_jkoObjective]
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  constructor
  · intro h ν
    rw [jkoEnergyScaled_eq_tau_mul_jkoObjective hτ, jkoEnergyScaled_eq_tau_mul_jkoObjective hτ]
    exact (EReal.coe_mul_le_coe_mul_iff hτ_pos _ _).mpr (h ν)
  · intro h ν
    have h1 := h ν
    rw [jkoEnergyScaled_eq_tau_mul_jkoObjective hτ,
      jkoEnergyScaled_eq_tau_mul_jkoObjective hτ] at h1
    exact (EReal.coe_mul_le_coe_mul_iff hτ_pos _ _).mp h1

omit [SecondCountableTopology X] [ProperSpace X] in
/-- Lower bound on the Boltzmann entropy `Ent_m(μ)` in terms of the second moment of `μ` whenever
`m ≠ 0` admits an integrable confining weight `exp (-a d(x, x₀)²)`. -/
theorem boltzmannEntropy_lower_bound_of_integrable_exp
    {m : Measure X} [NeZero m] {a : ℝ} {x₀ : X}
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m)
    (μ : WassersteinSpace 2 X) :
    (-(a * ∫ x, dist x x₀ ^ (2 : ℝ≥0∞).toReal ∂((μ : ProbabilityMeasure X) : Measure X)) -
      Real.log (∫ x, Real.exp (-(a * dist x x₀ ^ (2 : ℝ≥0∞).toReal)) ∂m) : ℝ) ≤
      boltzmannEntropyW2 m μ := by
  rw [boltzmannEntropyW2_def, WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm μ]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- **General strict mixture convexity of the JKO objective on its finite-entropy domain**:
if `m ≠ 0` admits an integrable confining weight `exp (-c d(x, x₀)²)`, then for any weights
`a, b > 0` with `a + b = 1`, any `τ > 0`, any anchor `μPrev ∈ P₂(X)`, and any two distinct
finite-entropy laws `ν₀ ≠ ν₁` in `P₂(X)`, their convex mixture `ν = a ν₀ + b ν₁ ∈ P₂(X)` satisfies
`jkoObjective m τ μPrev ν < a * jkoObjective m τ μPrev ν₀ + b * jkoObjective m τ μPrev ν₁`. -/
theorem jkoObjective_convex_mixture_lt_of_integrable_exp
    {m : Measure X} [NeZero m] {c : ℝ} {x₀ : X}
    (hm : Integrable (fun x ↦ Real.exp (-(c * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {τ : ℝ≥0} (hτ : 0 < τ) (μPrev ν₀ ν₁ : WassersteinSpace 2 X)
    (hν₀ : boltzmannEntropyW2 m ν₀ ≠ ⊤) (hν₁ : boltzmannEntropyW2 m ν₁ ≠ ⊤)
    (hne : ν₀ ≠ ν₁) :
    ∃ ν : WassersteinSpace 2 X,
      ((ν : ProbabilityMeasure X) : Measure X) =
        (a : ℝ≥0∞) • ((ν₀ : ProbabilityMeasure X) : Measure X) +
          (b : ℝ≥0∞) • ((ν₁ : ProbabilityMeasure X) : Measure X) ∧
      jkoObjective m τ μPrev ν <
        ((a : ℝ) : EReal) * jkoObjective m τ μPrev ν₀ +
          ((b : ℝ) : EReal) * jkoObjective m τ μPrev ν₁ := by
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  obtain ⟨ν, hν⟩ := WassersteinSpace.exists_coe_eq_smul_add_smul hab_enn ν₀ ν₁
  refine ⟨ν, hν, ?_⟩
  have hτ_ne : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hτ.ne'
  set m_c : Measure X := m.tilted fun x ↦ -(c * dist x x₀ ^ (2 : ℝ≥0∞).toReal)
  have hm_c_prob : IsProbabilityMeasure m_c := isProbabilityMeasure_tilted hm
  set logZ : ℝ := Real.log (∫ x, Real.exp (-(c * dist x x₀ ^ (2 : ℝ≥0∞).toReal)) ∂m)
  let K : WassersteinSpace 2 X → ℝ≥0∞ :=
    fun μ ↦ InformationTheory.klDiv ((μ : ProbabilityMeasure X) : Measure X) m_c
  let M : WassersteinSpace 2 X → ℝ :=
    fun μ ↦ ∫ x, dist x x₀ ^ (2 : ℝ≥0∞).toReal ∂((μ : ProbabilityMeasure X) : Measure X)
  let W : WassersteinSpace 2 X → ℝ≥0∞ := fun μ ↦ edist μPrev μ ^ 2 / (2 * (τ : ℝ≥0∞))
  have hkl_fin : ∀ μ : WassersteinSpace 2 X, boltzmannEntropyW2 m μ ≠ ⊤ → K μ ≠ ⊤ := by
    intro μ hμ htop
    dsimp only [K] at htop
    rw [boltzmannEntropyW2_def, WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm μ,
      show m.tilted (fun x ↦ -(c * dist x x₀ ^ (2 : ℝ≥0∞).toReal)) = m_c from rfl, htop,
      EReal.coe_ennreal_top, EReal.top_add_coe] at hμ
    exact hμ rfl
  have hkl0 : K ν₀ ≠ ⊤ := hkl_fin ν₀ hν₀
  have hkl1 : K ν₁ ≠ ⊤ := hkl_fin ν₁ hν₁
  have hne_meas : ((ν₀ : ProbabilityMeasure X) : Measure X) ≠
      ((ν₁ : ProbabilityMeasure X) : Measure X) :=
    fun h ↦ hne (WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective h))
  have hkl_lt : K ν < (a : ℝ≥0) * K ν₀ + (b : ℝ≥0) * K ν₁ := by
    change InformationTheory.klDiv ((ν : ProbabilityMeasure X) : Measure X) m_c < _
    rw [show ((ν : ProbabilityMeasure X) : Measure X) =
      a • ((ν₀ : ProbabilityMeasure X) : Measure X) +
        b • ((ν₁ : ProbabilityMeasure X) : Measure X) from hν]
    exact klDiv_smul_add_smul_lt ha hb hab hkl0 hkl1 hne_meas
  have hkl_fin_rhs : (a : ℝ≥0) * K ν₀ + (b : ℝ≥0) * K ν₁ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl0,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl1⟩
  have hkl_fin_ν : K ν ≠ ⊤ := ne_top_of_le_ne_top hkl_fin_rhs hkl_lt.le
  have hkl_real_lt : (K ν).toReal < (a : ℝ) * (K ν₀).toReal + (b : ℝ) * (K ν₁).toReal := by
    have h1 := ENNReal.toReal_strict_mono hkl_fin_rhs hkl_lt
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl0)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl1),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h1
    simpa using h1
  have hM_eq : M ν = (a : ℝ) * M ν₀ + (b : ℝ) * M ν₁ := by
    dsimp only [M]
    rw [hν, integral_add_measure
        ((WassersteinSpace.integrable_dist_rpow ν₀ x₀).smul_measure ENNReal.coe_ne_top)
        ((WassersteinSpace.integrable_dist_rpow ν₁ x₀).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp [smul_eq_mul]
  have hW_fin : ∀ μ : WassersteinSpace 2 X, W μ ≠ ⊤ := fun μ ↦
    ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top μPrev μ)) (by simp [hτ_ne])
  have hW_le : (W ν).toReal ≤ (a : ℝ) * (W ν₀).toReal + (b : ℝ) * (W ν₁).toReal := by
    have h1 := wassersteinEDist_smul_add_smul_rpow_le (p := 2) measurable_edist hab_enn
      ((μPrev : ProbabilityMeasure X) : Measure X)
      ((ν₀ : ProbabilityMeasure X) : Measure X)
      ((ν₁ : ProbabilityMeasure X) : Measure X)
    rw [← hν] at h1
    have h1' : edist μPrev ν ^ 2 ≤
        (a : ℝ≥0∞) * edist μPrev ν₀ ^ 2 + (b : ℝ≥0∞) * edist μPrev ν₁ ^ 2 := by
      simpa [WassersteinSpace.edist_def, ENNReal.rpow_two] using h1
    have hdiv : W ν ≤ (a : ℝ≥0∞) * W ν₀ + (b : ℝ≥0∞) * W ν₁ := by
      calc W ν
          ≤ ((a : ℝ≥0∞) * edist μPrev ν₀ ^ 2 + (b : ℝ≥0∞) * edist μPrev ν₁ ^ 2) /
              (2 * (τ : ℝ≥0∞)) := ENNReal.div_le_div_right h1' _
        _ = (a : ℝ≥0∞) * W ν₀ + (b : ℝ≥0∞) * W ν₁ := by
            rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
    have hfinR : (a : ℝ≥0∞) * W ν₀ + (b : ℝ≥0∞) * W ν₁ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (hW_fin ν₀),
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hW_fin ν₁)⟩
    have h2 := ENNReal.toReal_mono hfinR hdiv
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hW_fin ν₀))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hW_fin ν₁)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h2
    simpa using h2
  have hjko_coe : ∀ (μ : WassersteinSpace 2 X), K μ ≠ ⊤ →
      jkoObjective m τ μPrev μ = (((K μ).toReal - c * M μ - logZ + (W μ).toReal : ℝ) : EReal) := by
    intro μ hkl
    rw [jkoObjective_def, boltzmannEntropyW2_def,
      WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm μ,
      show m.tilted (fun x ↦ -(c * dist x x₀ ^ (2 : ℝ≥0∞).toReal)) = m_c from rfl,
      ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_ennreal_toReal (hW_fin μ),
      ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    simp only [M, logZ]
    ring
  rw [hjko_coe ν hkl_fin_ν, hjko_coe ν₀ hkl0, hjko_coe ν₁ hkl1,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff, hM_eq]
  have hlogZ : (a : ℝ) * logZ + (b : ℝ) * logZ = logZ := by
    rw [← add_mul, hab_real, one_mul]
  have hM_lin : c * ((a : ℝ) * M ν₀ + (b : ℝ) * M ν₁) =
      (a : ℝ) * (c * M ν₀) + (b : ℝ) * (c * M ν₁) := by ring
  linarith

/-- **Strict midpoint mixture convexity of the JKO objective on its finite-entropy domain**:
if `m ≠ 0` admits an integrable confining weight `exp (-a d(x, x₀)²)`, then for any `τ > 0`,
any anchor `μPrev ∈ P₂(X)`, and any two distinct finite-entropy laws `ν₀ ≠ ν₁` in `P₂(X)`,
their midpoint mixture `ν = (1/2) ν₀ + (1/2) ν₁ ∈ P₂(X)` satisfies
`jkoObjective m τ μPrev ν < (1/2) jkoObjective m τ μPrev ν₀ + (1/2) jkoObjective m τ μPrev ν₁`. -/
theorem jkoObjective_midpoint_lt_of_integrable_exp
    {m : Measure X} [NeZero m] {a : ℝ} {x₀ : X}
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m)
    {τ : ℝ≥0} (hτ : 0 < τ) (μPrev ν₀ ν₁ : WassersteinSpace 2 X)
    (hν₀ : boltzmannEntropyW2 m ν₀ ≠ ⊤) (hν₁ : boltzmannEntropyW2 m ν₁ ≠ ⊤)
    (hne : ν₀ ≠ ν₁) :
    ∃ ν : WassersteinSpace 2 X,
      ((ν : ProbabilityMeasure X) : Measure X) =
        (2⁻¹ : ℝ≥0∞) • ((ν₀ : ProbabilityMeasure X) : Measure X) +
          (2⁻¹ : ℝ≥0∞) • ((ν₁ : ProbabilityMeasure X) : Measure X) ∧
      jkoObjective m τ μPrev ν <
        ((2⁻¹ : ℝ) : EReal) * jkoObjective m τ μPrev ν₀ +
          ((2⁻¹ : ℝ) : EReal) * jkoObjective m τ μPrev ν₁ := by
  obtain ⟨ν, hν, hlt⟩ := jkoObjective_convex_mixture_lt_of_integrable_exp hm
    (a := (2⁻¹ : ℝ≥0)) (b := (2⁻¹ : ℝ≥0)) (by norm_num) (by norm_num) (by norm_num)
    hτ μPrev ν₀ ν₁ hν₀ hν₁ hne
  exact ⟨ν, by simpa using hν, by simpa using hlt⟩

/-- Uniqueness of the JKO minimizer whenever `m ≠ 0` admits an integrable confining weight
`exp (-a d(x, x₀)²)` and some finite-entropy competitor exists (so the minimum is `< ⊤`). -/
theorem subsingleton_jkoResolvent_of_integrable_exp
    {m : Measure X} [NeZero m] {a : ℝ} {x₀ : X}
    (hm : Integrable (fun x ↦ Real.exp (-(a * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m)
    {τ : ℝ≥0} (hτ : 0 < τ) (μPrev : WassersteinSpace 2 X)
    (hdom : ∃ μ : WassersteinSpace 2 X, boltzmannEntropyW2 m μ ≠ ⊤) :
    (moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev).Subsingleton := by
  intro ν₀ h₀ ν₁ h₁
  have hτ_ne : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hτ.ne'
  obtain ⟨μ', hμ'⟩ := hdom
  have hmy_ne_top : moreauYosida (boltzmannEntropyW2 m) τ μPrev ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (moreauYosida_le (boltzmannEntropyW2 m) τ (edist_ne_top μPrev μ'))
    have hpen_fin : edist μPrev μ' ^ 2 / (2 * (τ : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top μPrev μ')) (by simp [hτ_ne])
    exact EReal.add_ne_top hμ' (EReal.coe_ennreal_toReal hpen_fin ▸ EReal.coe_ne_top _)
  have hν₀_ne_top : boltzmannEntropyW2 m ν₀ ≠ ⊤ :=
    apply_ne_top_of_mem_moreauYosidaResolvent h₀ hmy_ne_top
  have hν₁_ne_top : boltzmannEntropyW2 m ν₁ ≠ ⊤ :=
    apply_ne_top_of_mem_moreauYosidaResolvent h₁ hmy_ne_top
  by_contra hne
  obtain ⟨ν, -, hlt⟩ :=
    jkoObjective_midpoint_lt_of_integrable_exp hm hτ μPrev ν₀ ν₁ hν₀_ne_top hν₁_ne_top hne
  have hmin0 := (mem_moreauYosidaResolvent_iff_isMin_jkoObjective m τ μPrev ν₀).mp h₀
  have hmin1 := (mem_moreauYosidaResolvent_iff_isMin_jkoObjective m τ μPrev ν₁).mp h₁
  have heq : jkoObjective m τ μPrev ν₀ = jkoObjective m τ μPrev ν₁ :=
    le_antisymm (hmin0 ν₁) (hmin1 ν₀)
  have hle : jkoObjective m τ μPrev ν₀ ≤ jkoObjective m τ μPrev ν := hmin0 ν
  rw [← heq] at hlt
  have hbot : jkoObjective m τ μPrev ν₀ ≠ ⊥ := by
    rw [jkoObjective_def]
    exact EReal.add_ne_bot_iff.mpr
      ⟨WassersteinSpace.boltzmannEntropy_ne_bot hm ν₀, EReal.coe_ennreal_ne_bot _⟩
  have htop : jkoObjective m τ μPrev ν₀ ≠ ⊤ := by
    rw [jkoObjective_def]
    have hpen_fin : edist μPrev ν₀ ^ 2 / (2 * (τ : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top μPrev ν₀)) (by simp [hτ_ne])
    exact EReal.add_ne_top hν₀_ne_top (EReal.coe_ennreal_toReal hpen_fin ▸ EReal.coe_ne_top _)
  have hsum : ((2⁻¹ : ℝ) : EReal) * jkoObjective m τ μPrev ν₀ +
      ((2⁻¹ : ℝ) : EReal) * jkoObjective m τ μPrev ν₀ = jkoObjective m τ μPrev ν₀ := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring
  rw [hsum] at hlt
  exact not_lt_of_ge hle hlt

omit [SecondCountableTopology X] [ProperSpace X] in
/-- Sequential narrow lower semicontinuity of `boltzmannEntropyW2 m` for a nonzero finite
reference measure `m`. -/
private theorem boltzmannEntropyW2_le_liminf_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m]
    {v : ℕ → WassersteinSpace 2 X} {ν : WassersteinSpace 2 X}
    (hv : Tendsto (fun n ↦ (v n : ProbabilityMeasure X)) atTop (𝓝 (ν : ProbabilityMeasure X))) :
    boltzmannEntropyW2 m ν ≤ liminf (fun n ↦ boltzmannEntropyW2 m (v n)) atTop := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ((ν : ProbabilityMeasure X) : Measure X)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hm0 : Integrable (fun x : X ↦ Real.exp (-((0 : ℝ) * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m := by
    simp
  let R : ProbabilityMeasure X := ⟨m.tilted fun x ↦ -((0 : ℝ) * dist x x₀ ^ (2 : ℝ≥0∞).toReal),
    isProbabilityMeasure_tilted hm0⟩
  have hformula : ∀ μ : WassersteinSpace 2 X,
      boltzmannEntropyW2 m μ =
        (InformationTheory.klDiv ((μ : ProbabilityMeasure X) : Measure X)
            (R : Measure X) : EReal) +
          ((-Real.log (∫ x, Real.exp (-((0 : ℝ) * dist x x₀ ^ (2 : ℝ≥0∞).toReal)) ∂m) : ℝ) :
            EReal) := by
    intro μ
    rw [boltzmannEntropyW2_def, WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add hm0 μ]
    simp [R]
  simp_rw [hformula]
  have hlsc : LowerSemicontinuous fun μ : ProbabilityMeasure X ↦
      (InformationTheory.klDiv (μ : Measure X) (R : Measure X) : EReal) := by
    have h1 : LowerSemicontinuous fun μ : ProbabilityMeasure X ↦
        InformationTheory.klDiv (μ : Measure X) (R : Measure X) :=
      lowerSemicontinuous_klDiv_probabilityMeasure.comp (continuous_id.prodMk continuous_const)
    exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous h1
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  have hconst_lsc : LowerSemicontinuous fun μ : ProbabilityMeasure X ↦
      (InformationTheory.klDiv (μ : Measure X) (R : Measure X) : EReal) +
        ((-Real.log (∫ x, Real.exp (-((0 : ℝ) * dist x x₀ ^ (2 : ℝ≥0∞).toReal)) ∂m) : ℝ) :
          EReal) :=
    hlsc.add' lowerSemicontinuous_const fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  exact (hconst_lsc.le_liminf (ν : ProbabilityMeasure X)).trans hv.liminf_le_liminf_comp

/-- Coercivity lower bound `moreauYosida (boltzmannEntropyW2 m) τ μ₀ ≠ ⊥` for any nonzero finite
reference measure `m`. -/
private theorem moreauYosida_boltzmannEntropyW2_ne_bot_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m] (τ : ℝ≥0) (μ₀ : WassersteinSpace 2 X) :
    moreauYosida (boltzmannEntropyW2 m) τ μ₀ ≠ ⊥ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ((μ₀ : ProbabilityMeasure X) : Measure X)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hm0 : Integrable (fun x : X ↦ Real.exp (-((0 : ℝ) * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m := by
    simp
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-Real.log (m.real Set.univ))) ?_
  refine le_moreauYosida_iff.2 fun ν _ ↦ ?_
  have h := boltzmannEntropy_lower_bound_of_integrable_exp (a := 0) (x₀ := x₀) hm0 ν
  have hlower : ((-Real.log (m.real Set.univ) : ℝ) : EReal) ≤ boltzmannEntropyW2 m ν := by
    simpa [Measure.real] using h
  exact hlower.trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Existence of the JKO step for a finite reference measure**: for any nonzero finite reference
measure `m` on a proper separable metric space `X`, any time step `τ > 0`, and any `μPrev ∈ P₂(X)`,
there exists a minimizer `μ ∈ P₂(X)` of the JKO functional `Ent_m(μ) + W₂(μPrev, μ)² / (2 τ)`. -/
theorem jkoResolvent_nonempty_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m] {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev : WassersteinSpace 2 X) :
    (moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev).Nonempty := by
  refine WassersteinSpace.moreauYosidaResolvent_nonempty_of_properSpace
    (τ₀ := τ + τ) (μ₀ := μPrev)
    (fun _ _ _ hv ↦ boltzmannEntropyW2_le_liminf_of_isFiniteMeasure hv)
    (lt_add_of_pos_right τ hτ)
    (moreauYosida_boltzmannEntropyW2_ne_bot_of_isFiniteMeasure (τ + τ) μPrev) μPrev

omit [SecondCountableTopology X] [ProperSpace X] in
/-- Every nonempty Borel metric space equipped with a nonzero finite reference measure `m`
admits a probability law in `P₂(X)` with finite Boltzmann–Shannon entropy (obtained by conditioning
`m` onto a closed ball `Metric.closedBall x₀ n` of positive `m`-measure). -/
private theorem exists_boltzmannEntropy_ne_top_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m] [Nonempty X] :
    ∃ μ : WassersteinSpace 2 X, boltzmannEntropyW2 m μ ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have huniv : (⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Set.mem_univ, iff_true]
    exact exists_nat_ge (dist x x₀)
  have hnot_all_zero : ¬ ∀ n : ℕ, m (Metric.closedBall x₀ (n : ℝ)) = 0 := by
    intro hall
    have h0 : m Set.univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null hall
    exact NeZero.ne m (Measure.measure_univ_eq_zero.mp h0)
  obtain ⟨n, hs_pos⟩ := not_forall.mp hnot_all_zero
  set s : Set X := Metric.closedBall x₀ (n : ℝ)
  have hs_meas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hs_bdd : Bornology.IsBounded s := Metric.isBounded_closedBall
  have hs_fin : m s ≠ ⊤ := measure_ne_top m s
  obtain ⟨μ, hμ_eq, -, -⟩ :=
    WassersteinSpace.exists_coe_eq_cond (p := 2) (m := m) hs_meas hs_bdd hs_pos hs_fin
  refine ⟨μ, ?_⟩
  rw [boltzmannEntropyW2_def, hμ_eq]
  have hdensity : (m[|s]) =
      m.withDensity (fun x : X ↦ (s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x : ℝ≥0)) := by
    ext t ht
    rw [ProbabilityTheory.cond_apply hs_meas, MeasureTheory.withDensity_apply _ ht]
    have hinv : (((m s)⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = (m s)⁻¹ :=
      ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hs_pos)
    have hfn : ∀ x,
        ((s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x : ℝ≥0) : ℝ≥0∞) =
          s.indicator (fun _ ↦ (m s)⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hinv]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.coe_zero]
    simp_rw [hfn]
    rw [lintegral_indicator hs_meas, lintegral_const, Measure.restrict_restrict hs_meas,
      Measure.restrict_apply_univ]
  have hmeas_f : AEMeasurable
      (fun x : X ↦ s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x) m :=
    (measurable_const.indicator hs_meas).aemeasurable
  rw [hdensity, boltzmannEntropy_withDensity hmeas_f]
  have hint : Integrable (fun x : X ↦
      ((s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x : ℝ≥0) : ℝ) *
        Real.log ((s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x : ℝ≥0) : ℝ)) m := by
    have hpt : (fun x : X ↦
        ((s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x : ℝ≥0) : ℝ) *
          Real.log ((s.indicator (fun _ ↦ (m s)⁻¹.toNNReal) x : ℝ≥0) : ℝ)) =
        s.indicator (fun _ ↦ ((m s)⁻¹.toNNReal : ℝ) * Real.log ((m s)⁻¹.toNNReal : ℝ)) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hpt]
    exact (integrableOn_const hs_fin).integrable_indicator hs_meas
  rw [potentialEnergy_of_integrable hint]
  exact EReal.coe_ne_top _

/-- **Existence and uniqueness (`∃!`) of the JKO step for a finite reference measure**:
for any nonzero finite reference measure `m` on a proper separable metric space `X` (such as
Lebesgue measure restricted to `[0, 1]ᵈ`), any `τ > 0`, and any `μPrev ∈ P₂(X)`, there exists a
**unique** minimizer `μ ∈ P₂(X)` of the JKO functional. -/
theorem existsUnique_jkoStep_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m] {τ : ℝ≥0} (hτ : 0 < τ)
    (μPrev : WassersteinSpace 2 X) :
    ∃! μ : WassersteinSpace 2 X,
      μ ∈ moreauYosidaResolvent (boltzmannEntropyW2 m) τ μPrev := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ((μPrev : ProbabilityMeasure X) : Measure X)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hm0 : Integrable (fun x : X ↦ Real.exp (-((0 : ℝ) * dist x x₀ ^ (2 : ℝ≥0∞).toReal))) m := by
    simp
  obtain ⟨μ, hμ⟩ := jkoResolvent_nonempty_of_isFiniteMeasure (m := m) hτ μPrev
  have hsub := subsingleton_jkoResolvent_of_integrable_exp (m := m) hm0 hτ μPrev
    (exists_boltzmannEntropy_ne_top_of_isFiniteMeasure (m := m))
  exact ⟨μ, hμ, fun ν hν ↦ hsub hν hμ⟩

/-- **Existence of a discrete JKO gradient flow sequence for a finite reference measure** with
positive time steps `τ > 0`: every initial law `μ₀ ∈ P₂(X)` starts a JKO sequence `u : ℕ → P₂(X)`
with `u 0 = μ₀`, monotone nonincreasing Boltzmann entropy, and discrete energy-dissipation
inequality `Ent_m(u N) + ∑_{k < N} W₂(u k, u (k + 1))² / (2 τ) ≤ Ent_m(u 0)`. -/
theorem exists_jkoSequence_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m] {τ : ℝ≥0} (hτ : 0 < τ)
    (μ₀ : WassersteinSpace 2 X) :
    ∃ u : ℕ → WassersteinSpace 2 X,
      u 0 = μ₀ ∧
      (∀ k, u (k + 1) ∈ moreauYosidaResolvent (boltzmannEntropyW2 m) τ (u k)) ∧
      Antitone (fun k ↦ boltzmannEntropyW2 m (u k)) ∧
      (∀ N, boltzmannEntropyW2 m (u N) +
        ((∑ k ∈ Finset.range N, edist (u k) (u (k + 1)) ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) ≤
          boltzmannEntropyW2 m (u 0)) := by
  let u : ℕ → WassersteinSpace 2 X :=
    Nat.rec μ₀ (fun _ prev ↦ (jkoResolvent_nonempty_of_isFiniteMeasure (m := m) hτ prev).choose)
  have hures : ∀ k, u (k + 1) ∈ moreauYosidaResolvent (boltzmannEntropyW2 m) τ (u k) :=
    fun k ↦ (jkoResolvent_nonempty_of_isFiniteMeasure (m := m) hτ (u k)).choose_spec
  exact ⟨u, rfl, hures, fun _ _ hij ↦ antitone_comp_of_forall_mem_moreauYosidaResolvent hures hij,
    fun N ↦ apply_add_sum_le_of_forall_mem_moreauYosidaResolvent hures N⟩

/-- **Continuous-time generalized minimizing movement limit for a finite reference measure**:
from every finite-entropy initial law `μ₀ ∈ P₂(X)`, there exists a generalized minimizing movement
curve `u : ℝ → P₂(X)` of the Boltzmann entropy `boltzmannEntropyW2 m` with respect to narrow
convergence as the time step `τ_k → 0`, starting at `u 0 = μ₀` and `1/2`-Hölder continuous in
`W₂` on every bounded interval `[0, T]`. -/
theorem exists_isGeneralizedMinimizingMovement_jko_of_isFiniteMeasure
    {m : Measure X} [IsFiniteMeasure m] [NeZero m]
    (μ₀ : WassersteinSpace 2 X) (hμ₀ : boltzmannEntropyW2 m μ₀ ≠ ⊤) :
    ∃ u : ℝ → WassersteinSpace 2 X,
      IsGeneralizedMinimizingMovement
        (fun μ : WassersteinSpace 2 X ↦
          Filter.comap (fun ν : WassersteinSpace 2 X ↦ (ν : ProbabilityMeasure X))
            (𝓝 (μ : ProbabilityMeasure X)))
        (boltzmannEntropyW2 m) μ₀ u ∧
      u 0 = μ₀ ∧
      ∀ T : ℝ, ∃ C : ℝ≥0, HolderOnWith C (1 / 2) u (Set.Icc 0 T) := by
  refine exists_isGeneralizedMinimizingMovement
    (l := fun μ : WassersteinSpace 2 X ↦
      Filter.comap (fun ν : WassersteinSpace 2 X ↦ (ν : ProbabilityMeasure X))
        (𝓝 (μ : ProbabilityMeasure X)))
    (φ := boltzmannEntropyW2 m)
    (τ₀ := 1) (x₁ := μ₀) ?_ ?_ ?_ ?_ zero_lt_one
    (moreauYosida_boltzmannEntropyW2_ne_bot_of_isFiniteMeasure 1 μ₀)
    (edist_ne_top μ₀ μ₀) hμ₀
  · intro y
    exact Filter.map_le_iff_le_comap.mp (by simp)
  · intro v w y z hv hw
    rw [Filter.tendsto_comap_iff] at hv hw
    simpa only [WassersteinSpace.edist_def, Function.comp_apply] using
      wassersteinEDist_le_liminf hv hw 2
  · intro v y _ hv
    exact boltzmannEntropyW2_le_liminf_of_isFiniteMeasure (Filter.tendsto_comap_iff.mp hv)
  · intro _ v hdiam _
    have hbdd : Bornology.IsBounded (range v) := Metric.isBounded_iff_ediam_ne_top.mpr hdiam
    have htight := WassersteinSpace.isTightMeasureSet_of_isBounded hbdd
    obtain ⟨y, ψ, hψ, hlim⟩ :=
      WassersteinSpace.exists_strictMono_tendsto_of_isBounded_of_isTightMeasureSet hbdd htight
    exact ⟨y, ψ, hψ, Filter.tendsto_comap_iff.mpr hlim⟩

end JKOProper

end Papers.arxiv_2206_00290

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, Leandros Tassiulas, "Fundamentals of Clustered Molecular Nanonetworks",
   arXiv:2208.14213 (v1), https://arxiv.org/abs/2208.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Calculus.FaaDiBruno
public import PaperLib.Analysis.Calculus.IteratedDifferentiable
public import PaperLib.MeasureTheory.Integral.ParametricDominatedDeriv
public import PaperLib.Probability.StochasticGeometry.ScheduledMarkedCluster
public import Papers.arxiv_2208_14213.InterferenceAndDetector

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Interference Laplace Transform and Higher-Order Derivatives

Formalizes Lemma 2, Appendix C, and Eqs. (21)–(27), (39)–(41) of Azimi-Abarghouyi, Dhillon, and
Tassiulas (`arXiv:2208.14213v1`, Section V & Appendix C) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2208_14213

/-! ### 1. Lemma 2 Laplace definitions and PGFL bridge (Eqs. (21)–(23), (40)–(41)) -/

/-- Laplace transform `ℒ_{ℐ_L^{intra}}(s)` of intra-cluster interference (Lemma 2, Eq. (22)). -/
def intraClusterInterferenceLaplace {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) : ℝ :=
  (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd0 y) ^ (L - 1)) * ∏ i ∈ Finset.Icc 1 (L - 1), ∫ y in Ioi r₀,
    (∑ j : Fin M, Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd0 y

theorem intraClusterInterferenceLaplace_def {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    intraClusterInterferenceLaplace const fd0 r₀ D μ T L s = (1 / ((M : ℝ) * ∫ y in Ioi r₀,
      fd0 y) ^ (L - 1)) * ∏ i ∈ Finset.Icc 1 (L - 1), ∫ y in Ioi r₀, (∑ j : Fin M,
        Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd0 y := by rfl

/-- Exponent `-4 * π * λ_p * ∫ x > 2 r₀, (1 - ...) x^2 dx` (Eqs. (23), (26)–(27)). -/
def interClusterLaplaceExponent {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) : ℝ :=
  -4 * π * lamP * ∫ x in Ioi (2 * r₀), (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
    ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
      Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd x y) * x ^ 2

theorem interClusterLaplaceExponent_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    interClusterLaplaceExponent const fd lamP r₀ D μ T L s = -4 * π * lamP *
      ∫ x in Ioi (2 * r₀), (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
          Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd x y) *
        x ^ 2 := by rfl

/-- Laplace transform `ℒ_{ℐ_L^{inter}}(s)` of inter-cluster interference (Lemma 2, Eq. (23)). -/
def interClusterInterferenceLaplace {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) : ℝ :=
  Real.exp (interClusterLaplaceExponent const fd lamP r₀ D μ T L s)

theorem interClusterInterferenceLaplace_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    interClusterInterferenceLaplace const fd lamP r₀ D μ T L s = Real.exp (-4 * π * lamP *
      ∫ x in Ioi (2 * r₀), (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
          Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd x y) *
        x ^ 2) := by rfl

theorem interClusterInterferenceLaplace_eq_exp {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    interClusterInterferenceLaplace const fd lamP r₀ D μ T L s =
      Real.exp (interClusterLaplaceExponent const fd lamP r₀ D μ T L s) := by rfl

/-- Total interference Laplace transform (Lemma 2, Eq. (21)). -/
def totalInterferenceLaplace {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) : ℝ :=
  intraClusterInterferenceLaplace const fd0 r₀ D μ T L s *
    interClusterInterferenceLaplace const fd lamP r₀ D μ T L s

theorem totalInterferenceLaplace_def {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (fd : ℝ → ℝ → ℝ) (lamP r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    totalInterferenceLaplace const fd0 fd lamP r₀ D μ T L s =
      intraClusterInterferenceLaplace const fd0 r₀ D μ T L s *
        interClusterInterferenceLaplace const fd lamP r₀ D μ T L s := by rfl

@[simp]
theorem interClusterInterferenceLaplace_zero_intensity {M : ℕ}
    (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    interClusterInterferenceLaplace const fd 0 r₀ D μ T L s = 1 := by
  simp [interClusterInterferenceLaplace_def]

/-- **Appendix C, Eq. (40)**: product of single-slot conditional Laplace functionals. -/
theorem intraClusterInterferenceLaplace_eq_prod_slots {M : ℕ} (const : ModulationConstellation M)
    (fd0 : ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) :
    (∏ i ∈ Finset.Icc 1 (L - 1), (1 / (M : ℝ)) * (∫ y in Ioi r₀,
      (∑ j : Fin M, Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) *
        fd0 y) / ∫ y in Ioi r₀, fd0 y) =
      intraClusterInterferenceLaplace const fd0 r₀ D μ T L s := by
  rw [intraClusterInterferenceLaplace_def, Finset.prod_congr rfl (fun i _ ↦ by ring : ∀ i ∈ _,
    (1 / (M : ℝ)) * (∫ y in Ioi r₀, (∑ j : Fin M, Real.exp (-s * const.levels j *
      slotObservationProb r₀ D μ T L i y)) * fd0 y) / ∫ y in Ioi r₀, fd0 y = (1 / ((M : ℝ) *
      ∫ y in Ioi r₀, fd0 y)) * ∫ y in Ioi r₀, (∑ j : Fin M, Real.exp (-s * const.levels j *
      slotObservationProb r₀ D μ T L i y)) * fd0 y),
    Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, one_div, inv_pow]

/-- Per-cluster Laplace log-mark `f_s(r)` (`Bio_Nano_SG_Revised.tex`, Appendix C, Eq. (41),
step `(b)`). -/
def clusterLaplaceLogMark {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (s r : ℝ) : ℝ :=
  -Real.log ((1 / ((M : ℝ) * ∫ y in Ioi r₀, fd r y) ^ L) * ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀,
    (∑ j : Fin M, Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd r y)

theorem clusterLaplaceLogMark_def {M : ℕ} (const : ModulationConstellation M)
    (fd : ℝ → ℝ → ℝ) (r₀ D μ T : ℝ) (L : ℕ) (s r : ℝ) :
    clusterLaplaceLogMark const fd r₀ D μ T L s r = -Real.log ((1 / ((M : ℝ) * ∫ y in Ioi r₀,
      fd r y) ^ L) * ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
        Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd r y) := by rfl

private lemma one_sub_expNeg_ofReal {y : ℝ} (hy : 0 ≤ y) :
    1 - (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-y)) := by
  have hcoe : ENNReal.ofReal y = (Real.toNNReal y : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  simp [Real.coe_toNNReal y hy, ENNReal.ofReal]

private lemma expNeg_ofReal_eq {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-y)) := by
  have hcoe : ENNReal.ofReal y = (Real.toNNReal y : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe]
  simp [Real.coe_toNNReal y hy, ENNReal.ofReal]

section PrivatePoissonHelpers

open Filter

private lemma prm_bind_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    P.bind N = Λ := by
  ext s hs
  rw [Measure.bind_apply hs h.measurable.aemeasurable,
    ← lintegral_map (Measure.measurable_coe hs) h.measurable,
    h.hasLaw_poissonLaw.map_eq, ← Measure.join_apply hs, Measure.join_poissonLaw]

private lemma prm_lintegral_lintegral_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  have hbind : P.bind N = Λ := prm_bind_eq h
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (hbind ▸ hf.aemeasurable), hbind]

private lemma prm_ae_lintegral_lt_top {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ) :
    ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω < ∞ := by
  let := h.isProbabilityMeasure
  let I : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂N ω
  have hI_meas : Measurable I :=
    (Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hc_pos (n : ℕ) : 0 < c n := by positivity
  have hc_le_one (n : ℕ) : c n ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hadd
  let L : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (c n) * I ω) : ℝ≥0∞) ∂P
  let R : ℕ → ℝ≥0∞ := fun n ↦
    (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(c n * f x))) ∂Λ) : ℝ≥0∞)
  have hLR (n : ℕ) : L n = R n := by
    have hlap := h.laplaceFunctional_eq_expNeg (hf.const_mul (c n)).ennreal_ofReal
    rw [Measure.laplaceFunctional_def] at hlap
    have hlhs : ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (c n * f x) ∂N ω) : ℝ≥0∞) ∂P =
        L n := by
      refine lintegral_congr fun ω ↦ ?_
      dsimp [I]
      have hmul : (fun x ↦ ENNReal.ofReal (c n * f x)) =
          fun x ↦ ENNReal.ofReal (c n) * ENNReal.ofReal (f x) :=
        funext fun x ↦ ENNReal.ofReal_mul (hc_pos n).le
      rw [hmul, lintegral_const_mul _ hf.ennreal_ofReal]
    have hrhs : (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (c n * f x)) : ℝ≥0∞)
        ∂Λ) : ℝ≥0∞) = R n := by
      congr 2
      refine lintegral_congr fun x ↦ ?_
      exact one_sub_expNeg_ofReal (mul_nonneg (hc_pos n).le (hf0 x))
    rw [← hlhs, hlap, hrhs]
  have hL_tendsto : Tendsto L atTop (𝓝 (P {ω | I ω < ∞})) := by
    have hfin : ∫⁻ _ω, (1 : ℝ≥0∞) ∂P ≠ ∞ := by simp
    have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := P) (F := fun n ω ↦ (ENNReal.expNeg (ENNReal.ofReal (c n) * I ω) : ℝ≥0∞))
      (f := {ω | I ω < ∞}.indicator 1) (bound := fun _ ↦ 1)
      (fun n ↦ (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul hI_meas))))
      (fun n ↦ ae_of_all _ fun ω ↦
        ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      hfin
      (ae_of_all _ fun ω ↦ ?_)
    · simpa [L, lintegral_indicator_one (measurableSet_lt hI_meas measurable_const)] using hdom
    · by_cases hlt : I ω < ∞
      · simp only [mem_ofPred_eq, hlt, indicator_of_mem, Pi.one_apply]
        have hmul0 : Tendsto (fun n ↦ ENNReal.ofReal (c n) * I ω) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ ENNReal.ofReal (c n)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp hc_tendsto
          simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hlt.ne)
        have hexp := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0
        simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using hexp.comp hmul0
      · have htop : I ω = ∞ := top_unique (not_lt.mp hlt)
        simp only [mem_ofPred_eq, hlt, not_false_eq_true, indicator_of_notMem]
        have hconst : (fun n ↦ (ENNReal.expNeg (ENNReal.ofReal (c n) * I ω) : ℝ≥0∞)) =
            fun _ ↦ 0 := by
          funext n
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc_pos n)).ne', ENNReal.expNeg_top]
          simp
        rw [hconst]
        exact tendsto_const_nhds
  have hR_tendsto : Tendsto R atTop (𝓝 1) := by
    have hbound_fin : ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-f x)) ∂Λ ≠ ∞ := by
      have heq : (fun x ↦ ENNReal.ofReal (1 - Real.exp (-f x))) =
          fun x ↦ ‖1 - Real.exp (-f x)‖ₑ := by
        funext x
        have hnn : 0 ≤ 1 - Real.exp (-f x) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
        rw [← ofReal_norm, Real.norm_of_nonneg hnn]
      rw [heq]
      exact hint.2.ne
    have hint_zero : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(c n * f x))) ∂Λ)
        atTop (𝓝 0) := by
      have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence
        (μ := Λ) (F := fun n x ↦ ENNReal.ofReal (1 - Real.exp (-(c n * f x))))
        (f := fun _ ↦ 0) (bound := fun x ↦ ENNReal.ofReal (1 - Real.exp (-f x)))
        (fun n ↦ (measurable_const.sub (hf.const_mul (c n)).neg.exp).ennreal_ofReal)
        (fun n ↦ ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal <| by
          have hle : c n * f x ≤ f x := mul_le_of_le_one_left (hf0 x) (hc_le_one n)
          linarith [Real.exp_le_exp.mpr (neg_le_neg hle)])
        hbound_fin
        (ae_of_all _ fun x ↦ by
          have hmul0 : Tendsto (fun n ↦ -(c n * f x)) atTop (𝓝 0) := by
            simpa using (hc_tendsto.mul_const (f x)).neg
          have hexp_tend : Tendsto (fun n ↦ Real.exp (-(c n * f x))) atTop (𝓝 1) := by
            simpa only [Function.comp_def, Real.exp_zero] using
              (Real.continuous_exp.tendsto 0).comp hmul0
          have h1 : Tendsto (fun n ↦ 1 - Real.exp (-(c n * f x))) atTop (𝓝 0) := by
            simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h1)
      simpa using hdom
    have hexp := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0
    simpa only [R, Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
      hexp.comp hint_zero
  have hP1 : P {ω | I ω < ∞} = 1 := by
    rw [show L = R from funext hLR] at hL_tendsto
    exact tendsto_nhds_unique hL_tendsto hR_tendsto
  rw [ae_iff]
  have hmeas_lt : MeasurableSet {ω | I ω < ∞} := measurableSet_lt hI_meas measurable_const
  change P {ω | I ω < ∞}ᶜ = 0
  rw [measure_compl hmeas_lt (measure_ne_top P _), measure_univ, hP1, tsub_self]

private lemma prm_laplace_eq_neg_of_min {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hint_min : Integrable (fun x ↦ min |f x| 1) Λ) :
    ∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P = Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ) := by
  let := h.isProbabilityMeasure
  have hint : Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ := by
    refine hint_min.mono' (measurable_const.sub hf.neg.exp).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ 1 - Real.exp (-f x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
    rw [Real.norm_of_nonneg hnn, le_min_iff]
    exact ⟨(by linarith [Real.add_one_le_exp (-f x)] : 1 - Real.exp (-f x) ≤ f x).trans
      (le_abs_self _), by linarith [Real.exp_pos (-f x)]⟩
  let I : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂N ω
  have hI_meas : Measurable I :=
    (Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable
  have hae_lt : ∀ᵐ ω ∂P, I ω < ∞ := prm_ae_lintegral_lt_top h hf hf0 hint
  have hpoint (ω : Ω) : ∫ x, f x ∂N ω = (I ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
  have hint_exp : Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂N ω)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · have hmeas_int : Measurable (fun ω ↦ ∫ x, f x ∂N ω) := by
        simpa only [hpoint] using hI_meas.ennreal_toReal
      exact hmeas_int.neg.exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf0))
  have hlap := h.laplaceFunctional_eq_expNeg hf.ennreal_ofReal
  rw [Measure.laplaceFunctional_def] at hlap
  have hlhs : ∫⁻ ω, (ENNReal.expNeg (I ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P) := by
    have hae_eq : (fun ω ↦ (ENNReal.expNeg (I ω) : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Real.exp (- ∫ x, f x ∂N ω)) := by
      filter_upwards [hae_lt] with ω hω
      have hof : ENNReal.ofReal (∫ x, f x ∂N ω) = I ω := by
        rw [hpoint ω, ENNReal.ofReal_toReal hω.ne]
      rw [← hof, expNeg_ofReal_eq (integral_nonneg hf0)]
    rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hrhs : (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) ∂Λ) :
      ℝ≥0∞) = ENNReal.ofReal (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ)) := by
    have hfun : (fun x ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞)) =
        fun x ↦ ENNReal.ofReal (1 - Real.exp (-f x)) :=
      funext fun x ↦ one_sub_expNeg_ofReal (hf0 x)
    have hnn : ∀ x, 0 ≤ 1 - Real.exp (-f x) := fun x ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      expNeg_ofReal_eq (integral_nonneg hnn)]
  have heq : ENNReal.ofReal (∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P) =
      ENNReal.ofReal (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ)) := by
    rw [← hlhs, ← hrhs]
    exact hlap
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp heq

end PrivatePoissonHelpers

/-- **Appendix C, Eq. (41), step `(b)` (PGFL of the parent PPP)**. -/
theorem interClusterInterferenceLaplace_eq_pgfl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Point3}
    {M : ℕ} (const : ModulationConstellation M) (fd : ℝ → ℝ → ℝ)
    {lamP r₀ D μ T : ℝ} (hlamP : 0 ≤ lamP) (hr₀ : 0 ≤ r₀) (L : ℕ) (s : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (ENNReal.ofReal lamP • volume.restrict ({x : Point3 | 2 * r₀ < ‖x‖} : Set Point3)))
    (hmeas : Measurable fun x : Point3 ↦ clusterLaplaceLogMark const fd r₀ D μ T L s ‖x‖)
    (hnonneg : ∀ x : Point3, 0 ≤ clusterLaplaceLogMark const fd r₀ D μ T L s ‖x‖)
    (hint : Integrable (fun x : Point3 ↦ min |clusterLaplaceLogMark const fd r₀ D μ T L s ‖x‖| 1)
      (ENNReal.ofReal lamP • volume.restrict ({x : Point3 | 2 * r₀ < ‖x‖} : Set Point3)))
    (hpos_inner : ∀ r ∈ Ioi (2 * r₀), 0 < (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd r y) ^ L) *
      ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
        Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd r y) :
    ∫ ω, Real.exp (- ∫ x : Point3, clusterLaplaceLogMark const fd r₀ D μ T L s ‖x‖ ∂N ω) ∂P =
      interClusterInterferenceLaplace const fd lamP r₀ D μ T L s := by
  rw [prm_laplace_eq_neg_of_min hN hmeas hnonneg hint, integral_smul_measure,
    ENNReal.toReal_ofReal hlamP, smul_eq_mul,
    integral_point3_shell_radial (by positivity : 0 ≤ 2 * r₀)
      (fun r : ℝ ↦ 1 - Real.exp (-clusterLaplaceLogMark const fd r₀ D μ T L s r)),
    interClusterInterferenceLaplace_def]
  congr 1
  have hcongr : EqOn (fun x : ℝ ↦ x ^ 2 * (1 - Real.exp (-clusterLaplaceLogMark const fd r₀ D μ T
      L s x))) (fun x : ℝ ↦ (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
      ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M, Real.exp (-s * const.levels j *
        slotObservationProb r₀ D μ T L i y)) * fd x y) * x ^ 2) (Ioi (2 * r₀)) := fun x hx ↦ by
    dsimp only; rw [clusterLaplaceLogMark_def, neg_neg, Real.exp_log (hpos_inner x hx)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; ring

/-! ### 2. Lemma 2 & Appendix C — Exact RV Laplace derivations (Eqs. (21)–(23), (39)–(41)) -/

private def slotExpInt {M : ℕ} (c : ModulationConstellation M) (w : ℝ → ℝ)
    (r₀ D μ T : ℝ) (L i : ℕ) (s : ℝ) : ℝ :=
  ∫ y in Ioi r₀, (∑ j : Fin M,
    Real.exp (-s * c.levels j * slotObservationProb r₀ D μ T L i y)) * w y

private def tcpSlotDerivInt {M : ℕ} (c : ModulationConstellation M)
    (σ r₀ D μ T : ℝ) (L i m : ℕ) (u x : ℝ) : ℝ :=
  ∫ y in Ioi r₀, slotObservationProb r₀ D μ T L i y ^ m * (∑ j : Fin M, c.levels j ^ m *
    Real.exp (-u * c.levels j * slotObservationProb r₀ D μ T L i y)) *
    tcpConditionalDistancePdf σ x y

private def interExpIntegrand {M : ℕ} (c : ModulationConstellation M)
    (σ r₀ D μ T : ℝ) (L : ℕ) (u x : ℝ) : ℝ :=
  (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L) *
    ∏ i ∈ Finset.Icc 1 L, slotExpInt c (tcpConditionalDistancePdf σ x) r₀ D μ T L i u) * x ^ 2

private lemma prod_fin_div_eq (n M : ℕ) (Z : ℝ) (g : ℕ → ℝ) :
    (∏ i : Fin n, (1 / (M : ℝ)) * g (i.1 + 1) / Z) =
      (1 / ((M : ℝ) * Z) ^ n) * ∏ i ∈ Finset.Icc 1 n, g i := by
  have hbij : (∏ i : Fin n, (1 / (M : ℝ)) * g (i.1 + 1) / Z) =
      ∏ i ∈ Finset.Icc 1 n, (1 / ((M : ℝ) * Z)) * g i :=
    Finset.prod_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun k hk ↦ ⟨⟨k - 1, by
        obtain ⟨_, h2⟩ := Finset.mem_Icc.1 hk; omega⟩, Finset.mem_univ _, by
        obtain ⟨h1, _⟩ := Finset.mem_Icc.1 hk; dsimp; omega⟩) (fun _ _ ↦ by ring)
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, one_div, inv_pow]

private lemma slot_exp_prod_integral_eq {M : ℕ} (c : ModulationConstellation M) {f : ℝ → ℝ}
    {r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) {L : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hf_m : AEMeasurable f (volume.restrict (Ioi r₀))) (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ f y)
    (hf_int : IntegrableOn f (Ioi r₀)) (hZ : 0 < ∫ y in Ioi r₀, f y) (k : ℕ) :
    ∫ p : ℝ × Fin M, Real.exp (-s * (slotObservationProb r₀ D μ T L k p.1 * c.levels p.2))
        ∂((conditionalDistanceMeasure f r₀).prod (uniformConstellationMeasure M)) =
      (1 / (M : ℝ)) * slotExpInt c f r₀ D μ T L k s / ∫ y in Ioi r₀, f y := by
  have hM : 0 < M := lt_of_lt_of_le (by omega) c.two_le
  have := isProbabilityMeasure_conditionalDistanceMeasure hf_nn hf_int hZ
  have := isProbabilityMeasure_uniformConstellationMeasure hM
  have hmeas : Measurable fun p : ℝ × Fin M ↦
      Real.exp (-s * (slotObservationProb r₀ D μ T L k p.1 * c.levels p.2)) := by
    have := measurable_slotObservationProb r₀ D μ T L k
    have : Measurable (fun j : Fin M ↦ c.levels j) := Measurable.of_discrete; fun_prop
  have hint_prod : Integrable (fun p : ℝ × Fin M ↦ Real.exp (-s *
      (slotObservationProb r₀ D μ T L k p.1 * c.levels p.2)))
      ((conditionalDistanceMeasure f r₀).prod (uniformConstellationMeasure M)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [(measurePreserving_fst (μ := conditionalDistanceMeasure f r₀)
      (ν := uniformConstellationMeasure M)).quasiMeasurePreserving.ae
      (ae_gt_conditionalDistanceMeasure f r₀)] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs)
      (mul_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans hp)).le (c.nonneg p.2))
  rw [integral_prod _ hint_prod]; dsimp only
  let g y := ∑ j : Fin M, Real.exp (-s * c.levels j * slotObservationProb r₀ D μ T L k y)
  have hstep : (∫ y : ℝ, ∫ j : Fin M, Real.exp (-s * (slotObservationProb r₀ D μ T L k y *
      c.levels j)) ∂uniformConstellationMeasure M ∂conditionalDistanceMeasure f r₀) =
      ∫ y : ℝ, (1 / (M : ℝ)) * g y ∂conditionalDistanceMeasure f r₀ :=
    integral_congr_ae (ae_of_all _ fun y ↦ (by
      dsimp only; rw [integral_uniformConstellationMeasure hM, div_eq_inv_mul, one_div]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring_nf))
  rw [hstep, integral_const_mul, integral_conditionalDistanceMeasure hf_m hf_nn hZ, slotExpInt,
    setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ mul_comm (f y) (g y))]; ring

/-- **Lemma 2, Eq. (22) & Appendix C, Eq. (40)**. -/
theorem laplace_intraClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {r₀ D μ T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hf_meas : AEMeasurable fd0 (volume.restrict (Ioi r₀)))
    (hf_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf_int : IntegrableOn fd0 (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd0 y) :
    ∫ ω, Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L ω)
        ∂intraClusterMeasure const fd0 r₀ L =
      intraClusterInterferenceLaplace const fd0 r₀ D μ T L s := by
  have := isProbabilityMeasure_slotSampleMeasure const hf_nn hf_int hZ
  have hprod : (fun ω : Fin (L - 1) → ℝ × Fin M ↦
        Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L ω)) = fun ω ↦ ∏ i : Fin (L - 1),
      Real.exp (-s * (slotObservationProb r₀ D μ T L (i.1 + 1) (ω i).1 * const.levels (ω i).2)) :=
    funext fun ω ↦ by rw [intraClusterInterferenceRV_def, intraClusterInterference_def,
      Finset.mul_sum, Real.exp_sum]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (L - 1))), (∫ p : ℝ × Fin M, Real.exp (-s *
      (slotObservationProb r₀ D μ T L (i.1 + 1) p.1 * const.levels p.2)) ∂slotSampleMeasure const
      fd0 r₀) = (1 / (M : ℝ)) * slotExpInt const fd0 r₀ D μ T L (i.1 + 1) s /
      ∫ y in Ioi r₀, fd0 y := fun i _ ↦ by
    rw [slotSampleMeasure_def]
    exact slot_exp_prod_integral_eq const μ hr₀ hD hT hs hf_meas hf_nn hf_int hZ (i.1 + 1)
  rw [hprod, intraClusterMeasure_def, integral_fintype_prod_eq_prod (fun (i : Fin (L - 1))
      (p : ℝ × Fin M) ↦ Real.exp (-s * (slotObservationProb r₀ D μ T L (i.1 + 1) p.1 *
        const.levels p.2))), Finset.prod_congr rfl hterm, prod_fin_div_eq (L - 1) M
      (∫ y in Ioi r₀, fd0 y) (fun k ↦ slotExpInt const fd0 r₀ D μ T L k s),
    intraClusterInterferenceLaplace_def]; rfl

private lemma slotMarkKernel_prod_exp_eq {M : ℕ} (c : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} {r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hfd_m : Measurable (Function.uncurry fd)) {x : Point3}
    (hnn : ∀ y ∈ Ioi r₀, 0 ≤ fd ‖x‖ y) (hint : IntegrableOn (fd ‖x‖) (Ioi r₀))
    (hZ : 0 < ∫ y in Ioi r₀, fd ‖x‖ y) :
    (1 - ∏ i : Fin L, ∫ m : ℝ × Fin M, Real.exp (-s * (slotObservationProb r₀ D μ T L (i.1 + 1)
        m.1 * c.levels m.2)) ∂slotMarkKernel c fd r₀ x) = 1 - (1 / ((M : ℝ) *
      ∫ y in Ioi r₀, fd ‖x‖ y) ^ L) * ∏ i ∈ Finset.Icc 1 L,
        slotExpInt c (fd ‖x‖) r₀ D μ T L i s := by
  have hf_m : AEMeasurable (fd ‖x‖) (volume.restrict (Ioi r₀)) :=
    (hfd_m.comp (measurable_const.prodMk measurable_id) : Measurable fun y ↦ fd ‖x‖ y).aemeasurable
  have hslot (i : Fin L) : (∫ m : ℝ × Fin M, Real.exp (-s * (slotObservationProb r₀ D μ T L
        (i.1 + 1) m.1 * c.levels m.2)) ∂slotMarkKernel c fd r₀ x) = (1 / (M : ℝ)) *
      slotExpInt c (fd ‖x‖) r₀ D μ T L (i.1 + 1) s / ∫ y in Ioi r₀, fd ‖x‖ y := by
    rw [slotMarkKernel_def, Kernel.prod_apply, Kernel.const_apply,
      conditionalDistanceKernel_apply_of_pos hfd_m hnn hint hZ]
    exact slot_exp_prod_integral_eq c μ hr₀ hD hT hs hf_m hnn hint hZ (i.1 + 1)
  rw [Finset.prod_congr rfl fun i _ ↦ hslot i,
    prod_fin_div_eq L M (∫ y in Ioi r₀, fd ‖x‖ y) (fun k ↦ slotExpInt c (fd ‖x‖) r₀ D μ T L k s)]

private lemma integrable_cluster_pgfl_integrand_of_radial {M : ℕ} (c : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} (lamP : ℝ) {r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hfd_m : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hrad : IntegrableOn (fun x : ℝ ↦ x ^ 2 * (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
      ∏ i ∈ Finset.Icc 1 L, slotExpInt c (fd x) r₀ D μ T L i s)) (Ioi (2 * r₀))) :
    Integrable (fun x : Point3 ↦ 1 - ∏ i : Fin L, ∫ m : ℝ × Fin M, Real.exp (-s *
        (slotObservationProb r₀ D μ T L (i.1 + 1) m.1 * c.levels m.2))
        ∂slotMarkKernel c fd r₀ x) (excludedParentIntensity lamP r₀) := by
  classical
  let g_rad : ℝ → ℝ := (Ioi (2 * r₀)).indicator fun x : ℝ ↦ 1 - (1 / ((M : ℝ) *
    ∫ y in Ioi r₀, fd x y) ^ L) * ∏ i ∈ Finset.Icc 1 L, slotExpInt c (fd x) r₀ D μ T L i s
  have hg_rad : IntegrableOn (fun x : ℝ ↦ x ^ (Module.finrank ℝ Point3 - 1) • g_rad x) (Ioi 0) := by
    rw [finrank_euclideanSpace_fin, integrableOn_congr_fun (g :=
      (Ioi (2 * r₀)).indicator fun x : ℝ ↦
      x ^ 2 * g_rad x) (fun x _ ↦ by by_cases hx : 2 * r₀ < x <;> simp [g_rad, hx, smul_eq_mul])
      measurableSet_Ioi]
    exact ((hrad.congr_fun (fun x hx ↦ by simp [g_rad, Set.mem_Ioi.1 hx])
      measurableSet_Ioi).integrable_indicator measurableSet_Ioi).integrableOn
  have hg_pt := (integrable_fun_norm_addHaar (μ := (volume : Measure Point3)) (f := g_rad)).2 hg_rad
  rw [show (fun x : Point3 ↦ g_rad ‖x‖) = ({x : Point3 | 2 * r₀ < ‖x‖}).indicator (fun x : Point3 ↦
      1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd ‖x‖ y) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, slotExpInt c (fd ‖x‖) r₀ D μ T L i s) from
      funext fun x ↦ by by_cases hx : 2 * r₀ < ‖x‖ <;> simp [g_rad, hx],
    integrable_indicator_iff
      (measurableSet_lt measurable_const continuous_norm.measurable)] at hg_pt
  refine (by rw [excludedParentIntensity_def]; exact hg_pt.smul_measure ENNReal.ofReal_ne_top :
    Integrable _ (excludedParentIntensity lamP r₀)).congr ?_
  filter_upwards [ae_gt_excludedParentIntensity lamP r₀] with x hx
  exact (slotMarkKernel_prod_exp_eq c μ hr₀ hD hT L hs hfd_m (hfd_nn ‖x‖ hx)
    (hfd_int ‖x‖ hx) (hfd_Z ‖x‖ hx)).symm

/-- **Lemma 2, Eq. (23) & Appendix C, Eq. (41)**. -/
theorem laplace_interClusterInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd : ℝ → ℝ → ℝ} {lamP r₀ D μ T : ℝ} (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hrad : IntegrableOn (fun x : ℝ ↦ x ^ 2 * (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
      ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
        Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd x y))
      (Ioi (2 * r₀))) :
    ∫ N, Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L N)
        ∂interClusterProcessLaw const fd lamP r₀ L =
      interClusterInterferenceLaplace const fd lamP r₀ D μ T L s := by
  let h : ℕ → (ℝ × Fin M) → ℝ := fun i m ↦
    if r₀ < m.1 then slotObservationProb r₀ D μ T L i m.1 * const.levels m.2 else 0
  have hh i : Measurable (h i) := Measurable.ite
    (measurableSet_lt measurable_const measurable_fst) (((measurable_slotObservationProb r₀ D μ T L
      i).comp measurable_fst).mul (Measurable.of_discrete.comp measurable_snd)) measurable_const
  have h0 i (m : ℝ × Fin M) : 0 ≤ h i m := by
    dsimp [h]; split_ifs with hm
    · exact mul_nonneg (slotObservationProb_pos hr₀ hD hT (hr₀.trans hm)).le (const.nonneg m.2)
    · exact le_rfl
  have hae_slot (x : Point3) (i : ℕ) : (fun m : ℝ × Fin M ↦ Real.exp (-s * h i m)) =ᵐ[
      slotMarkKernel const fd r₀ x]
      fun m ↦ Real.exp (-s * (slotObservationProb r₀ D μ T L i m.1 * const.levels m.2)) := by
    have := isProbabilityMeasure_uniformConstellationMeasure
      (lt_of_lt_of_le (by omega) const.two_le)
    rw [slotMarkKernel_def, Kernel.prod_apply, Kernel.const_apply]
    exact ((measurePreserving_fst (μ := conditionalDistanceKernel fd r₀ x)
      (ν := uniformConstellationMeasure M)).quasiMeasurePreserving.ae
      (ae_gt_conditionalDistanceKernel fd r₀ x)).mono fun m hm ↦ by simp [h, hm]
  have hint_pgfl : Integrable (fun x : Point3 ↦ 1 - ∏ i : Fin L, ∫ m : ℝ × Fin M,
      Real.exp (-s * h (i.1 +
        1) m) ∂slotMarkKernel const fd r₀ x) (excludedParentIntensity lamP r₀) :=
    (integrable_cluster_pgfl_integrand_of_radial const lamP μ hr₀ hD hT L hs hfd_meas hfd_nn
      hfd_int hfd_Z hrad).congr (ae_of_all _ fun x ↦ congrArg (1 - ·) (Finset.prod_congr rfl
        fun (i : Fin L) _ ↦ (integral_congr_ae (hae_slot x (i.1 + 1))).symm))
  have hlap := ProbabilityTheory.laplace_clusterShotNoise (excludedParentIntensity lamP r₀)
    (slotMarkKernel const fd r₀) L hh h0 hs hint_pgfl
  have hleft : (∫ N, Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L N)
        ∂interClusterProcessLaw const fd lamP r₀ L) =
      ∫ N, Real.exp (-s * ProbabilityTheory.clusterShotNoise h L N)
        ∂ProbabilityTheory.markedClusterLaw
          (excludedParentIntensity lamP r₀) (slotMarkKernel const fd r₀) L := by
    rw [interClusterProcessLaw_eq_markedClusterLaw]
    have hnull : ∀ᵐ N ∂ProbabilityTheory.markedClusterLaw (excludedParentIntensity lamP r₀)
        (slotMarkKernel const fd r₀) L, N (validMarkSet r₀ L M)ᶜ = 0 := by
      refine (lintegral_eq_zero_iff (Measure.measurable_coe
        (measurableSet_validMarkSet r₀ L M).compl)).1 ?_
      rw [← interClusterProcessLaw_eq_markedClusterLaw, show (fun N : Measure (Point3 × (Fin L →
          ℝ × Fin M)) ↦ N (validMarkSet r₀ L M)ᶜ) = fun N ↦ ∫⁻ p, (validMarkSet r₀ L M)ᶜ.indicator
          1 p ∂N from funext fun N ↦ (lintegral_indicator_one (measurableSet_validMarkSet r₀ L
          M).compl).symm]
      change ∫⁻ ω, ∫⁻ p, (validMarkSet r₀ L M)ᶜ.indicator 1 p ∂id ω
        ∂interClusterProcessLaw const fd lamP r₀ L = 0
      rw [prm_lintegral_lintegral_eq
          (isPoissonRandomMeasure_interClusterProcessLaw const fd lamP r₀ L)
          (measurable_one.indicator (measurableSet_validMarkSet r₀ L M).compl),
        lintegral_indicator_one (measurableSet_validMarkSet r₀ L M).compl,
        markedParentIntensity_compl_validMarkSet]
    refine integral_congr_ae (hnull.mono fun N hN ↦ ?_); dsimp only; congr 2
    rw [interClusterInterferenceRV_def, ProbabilityTheory.clusterShotNoise_apply]
    refine integral_congr_ae ((ae_iff.2 (by simpa [Set.compl_def] using hN)).mono fun p hp ↦ ?_)
    rw [validMarkSet_def] at hp; rw [clusterInterferenceContribution_def, clusterSlotSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [h, hp.2 i]
  have hae_x : (fun x : Point3 ↦ 1 - ∏ i : Fin L, ∫ m : ℝ × Fin M, Real.exp (-s * h (i.1 + 1) m)
        ∂slotMarkKernel const fd r₀ x) =ᵐ[excludedParentIntensity lamP r₀] fun x : Point3 ↦
      1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd ‖x‖ y) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, slotExpInt const (fd ‖x‖) r₀ D μ T L i s := by
    filter_upwards [ae_gt_excludedParentIntensity lamP r₀] with x hx
    rw [show (∏ i : Fin L, ∫ m : ℝ × Fin M, Real.exp (-s * h (i.1 + 1) m)
          ∂slotMarkKernel const fd r₀ x) = ∏ i : Fin L, ∫ m : ℝ × Fin M, Real.exp (-s *
          (slotObservationProb r₀ D μ T L (i.1 + 1) m.1 * const.levels m.2))
          ∂slotMarkKernel const fd r₀ x from
      Finset.prod_congr rfl fun (i : Fin L) _ ↦ integral_congr_ae (hae_slot x (i.1 + 1))]
    exact slotMarkKernel_prod_exp_eq const μ hr₀ hD hT L hs hfd_meas (hfd_nn ‖x‖ hx)
      (hfd_int ‖x‖ hx) (hfd_Z ‖x‖ hx)
  rw [hleft, hlap, integral_congr_ae hae_x, excludedParentIntensity_def, integral_smul_measure,
    ENNReal.toReal_ofReal hlamP, smul_eq_mul, integral_point3_shell_radial (by positivity : 0 ≤
      2 * r₀) (fun r : ℝ ↦ 1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd r y) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, slotExpInt const (fd r) r₀ D μ T L i s),
    interClusterInterferenceLaplace_def]
  congr 1
  have hcomm : (∫ y in Ioi (2 * r₀), y ^ 2 * (1 - (1 / ((M : ℝ) * ∫ z in Ioi r₀, fd y z) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, slotExpInt const (fd y) r₀ D μ T L i s)) =
      ∫ x in Ioi (2 * r₀), (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
        ∏ i ∈ Finset.Icc 1 L, slotExpInt const (fd x) r₀ D μ T L i s) * x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcomm]; simp only [slotExpInt]; ring

/-- **Lemma 2, Eq. (21) & Appendix C, Eq. (39)**. -/
theorem laplace_totalInterferenceRV {M : ℕ} (const : ModulationConstellation M)
    {fd0 : ℝ → ℝ} {fd : ℝ → ℝ → ℝ} {lamP r₀ D μ T : ℝ}
    (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hf0_meas : AEMeasurable fd0 (volume.restrict (Ioi r₀)))
    (hf0_nn : ∀ y ∈ Ioi r₀, 0 ≤ fd0 y) (hf0_int : IntegrableOn fd0 (Ioi r₀))
    (hZ0 : 0 < ∫ y in Ioi r₀, fd0 y) (hfd_meas : Measurable (Function.uncurry fd))
    (hfd_nn : ∀ r : ℝ, 2 * r₀ < r → ∀ y ∈ Ioi r₀, 0 ≤ fd r y)
    (hfd_int : ∀ r : ℝ, 2 * r₀ < r → IntegrableOn (fd r) (Ioi r₀))
    (hfd_Z : ∀ r : ℝ, 2 * r₀ < r → 0 < ∫ y in Ioi r₀, fd r y)
    (hrad : IntegrableOn (fun x : ℝ ↦ x ^ 2 * (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀, fd x y) ^ L) *
      ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M,
        Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * fd x y))
      (Ioi (2 * r₀))) :
    ∫ ω, Real.exp (-s * totalInterferenceRV const r₀ D μ T L ω)
        ∂totalInterferenceMeasure const fd0 fd lamP r₀ L =
      totalInterferenceLaplace const fd0 fd lamP r₀ D μ T L s := by
  have := isProbabilityMeasure_intraClusterMeasure const L hf0_nn hf0_int hZ0
  have hprod : (fun ω : (Fin (L - 1) → ℝ × Fin M) × Measure (Point3 × (Fin L → ℝ × Fin M)) ↦
        Real.exp (-s * totalInterferenceRV const r₀ D μ T L ω)) = fun ω ↦
      Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L ω.1) *
        Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L ω.2) :=
    funext fun ω ↦ by rw [totalInterferenceRV_def, mul_add, Real.exp_add]
  rw [hprod, totalInterferenceMeasure_def,
    integral_prod_mul (fun x ↦ Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L x))
      (fun y ↦ Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L y)),
    laplace_intraClusterInterferenceRV const hr₀ hD hT L hs hf0_meas hf0_nn hf0_int hZ0,
    laplace_interClusterInterferenceRV const hlamP hr₀ hD hT L hs hfd_meas hfd_nn hfd_int hfd_Z
      hrad, totalInterferenceLaplace_def]

private lemma tcpCond_slotDerivInt_nonneg {M : ℕ} (c : ModulationConstellation M) {σ r₀ D : ℝ}
    (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L i m : ℕ)
    (u : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ tcpSlotDerivInt c σ r₀ D μ T L i m u x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy ↦ mul_nonneg (mul_nonneg (pow_nonneg
    (slotObservationProb_pos hr₀ hD hT (hr₀.trans (Set.mem_Ioi.1 hy))).le m) (Finset.sum_nonneg
    fun j _ ↦ mul_nonneg (pow_nonneg (c.nonneg j) m) (Real.exp_pos _).le))
    (tcpConditionalDistancePdf_nonneg hσ hx (hr₀.le.trans (Set.mem_Ioi.1 hy).le))

private lemma tcpCond_slotDerivInt_pt {M : ℕ} (c : ModulationConstellation M) {σ r₀ D : ℝ} (μ : ℝ)
    {T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L i m : ℕ) {u x y : ℝ}
    (hu : 0 ≤ u) (hpdf : 0 ≤ tcpConditionalDistancePdf σ x y) (hy : r₀ < y) :
    slotObservationProb r₀ D μ T L i y ^ m * (∑ j : Fin M, c.levels j ^ m *
        Real.exp (-u * c.levels j * slotObservationProb r₀ D μ T L i y)) *
        tcpConditionalDistancePdf σ x y ≤ (∑ j : Fin M, c.levels j ^ m) *
      (tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) := by
  have hpr := (slotObservationProb_pos (μ := μ) (L := L) (i := i) hr₀ hD hT (hr₀.trans hy)).le
  have hsum : (∑ j : Fin M, c.levels j ^ m * Real.exp (-u * c.levels j *
      slotObservationProb r₀ D μ T L i y)) ≤ ∑ j : Fin M, c.levels j ^ m :=
    Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (pow_nonneg (c.nonneg j) m)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 hu) (c.nonneg j)) hpr))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (pow_nonneg hpr m)) hpdf).trans_eq (by ring)

private lemma tcpCond_slotDerivInt_le_mul_pdf {M : ℕ} (c : ModulationConstellation M) {σ r₀ D : ℝ}
    (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L i m : ℕ)
    {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) :
    IntegrableOn (fun y ↦ slotObservationProb r₀ D μ T L i y ^ m * (∑ j : Fin M, c.levels j ^ m *
        Real.exp (-u * c.levels j * slotObservationProb r₀ D μ T L i y)) *
        tcpConditionalDistancePdf σ x y) (Ioi r₀) ∧
    tcpSlotDerivInt c σ r₀ D μ T L i m u x ≤ (∑ j : Fin M, c.levels j ^ m) *
      Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) ^ m *
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y := by
  let S := ∑ j : Fin M, c.levels j ^ m
  let E := Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T))
  let p := slotObservationProb r₀ D μ T L i; let f := tcpConditionalDistancePdf σ x
  have hpt : ∀ y ∈ Ioi r₀, p y ^ m * (∑ j : Fin M, c.levels j ^ m * Real.exp
      (-u * c.levels j * p y)) * f y ≤ (S * E ^ m) * f y := fun y hy ↦ by
    have hy0 := hr₀.trans (Set.mem_Ioi.1 hy)
    have hpdf := tcpConditionalDistancePdf_nonneg hσ hx (hr₀.le.trans (Set.mem_Ioi.1 hy).le)
    refine (tcpCond_slotDerivInt_pt c μ hr₀ hD hT L i m hu hpdf (Set.mem_Ioi.1 hy)).trans ?_
    have hpow := pow_le_pow_left₀ (slotObservationProb_pos hr₀ hD hT hy0).le
      (slotObservationProb_le_exp_neg (μ := μ) (L := L) (i := i) hr₀ hD hT hy0) m
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ pow_nonneg (c.nonneg j) m
    calc S * (f y * p y ^ m) ≤ S * (f y * E ^ m) := by gcongr
      _ = _ := by ring
  have hint : IntegrableOn (fun y ↦ p y ^ m * (∑ j : Fin M, c.levels j ^ m * Real.exp
      (-u * c.levels j * p y)) * f y) (Ioi r₀) := by
    refine ((integrableOn_tcpConditionalDistancePdf_Ioi hσ hx hr₀.le).const_mul (S * E ^ m)).mono'
      ?_ ?_
    · have hp := measurable_slotObservationProb r₀ D μ T L i
      exact (((hp.pow_const m).mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hp)))).mul
        (continuous_tcpConditionalDistancePdf σ x).measurable).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (slotObservationProb_pos hr₀ hD hT
        (hr₀.trans (Set.mem_Ioi.1 hy))).le m) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg
        (c.nonneg j) m) (Real.exp_pos _).le)) (tcpConditionalDistancePdf_nonneg hσ hx
        (hr₀.le.trans (Set.mem_Ioi.1 hy).le)))]
      exact hpt y hy
  have hle := setIntegral_mono_on hint
    ((integrableOn_tcpConditionalDistancePdf_Ioi hσ hx hr₀.le).const_mul (S * E ^ m))
    measurableSet_Ioi hpt
  rw [integral_const_mul] at hle; exact ⟨hint, hle⟩

private lemma one_sub_prod_le_sum {ι : Type*} (t : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ t, 0 ≤ q i) (hq1 : ∀ i ∈ t, q i ≤ 1) :
    1 - ∏ i ∈ t, q i ≤ ∑ i ∈ t, (1 - q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith [mul_nonneg (sub_nonneg.2 (hq1 a (Finset.mem_insert_self a s)))
      (sub_nonneg.2 (Finset.prod_le_one₀ (fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hq1 i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hq1 i (Finset.mem_insert_of_mem hi)]

private lemma tcpCond_radial_pgfl_bound {M : ℕ} (c : ModulationConstellation M) {σ r₀ D : ℝ}
    (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ) {s x : ℝ}
    (hs : 0 ≤ s) (hx : 2 * r₀ < x) :
    0 ≤ interExpIntegrand c σ r₀ D μ T L s x ∧ interExpIntegrand c σ r₀ D μ T L s x ≤
      s * (∑ j : Fin M, c.levels j) * ∑ i ∈ Finset.Icc 1 L, (x ^ 2 * ∫ y in Ioi r₀,
        tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y) /
        ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y := by
  have hM : 0 < M := lt_of_lt_of_le (by omega) c.two_le
  have hx_pos : 0 < x := by linarith
  let f := tcpConditionalDistancePdf σ x; let Z := ∫ y in Ioi r₀, f y
  have hZ_pos : 0 < Z := integral_Ioi_tcpConditionalDistancePdf_pos hσ hx_pos hr₀.le
  have hint_Z := integrableOn_tcpConditionalDistancePdf_Ioi hσ hx_pos hr₀.le
  let xmax : ℝ := ∑ j : Fin M, c.levels j
  let q i := (1 / ((M : ℝ) * Z)) * slotExpInt c f r₀ D μ T L i s
  have hslot_eq i : slotExpInt c f r₀ D μ T L i s = tcpSlotDerivInt c σ r₀ D μ T L i 0 s x := by
    simp [slotExpInt, tcpSlotDerivInt, f]
  have hq_nn i : 0 ≤ q i := by
    dsimp [q]; rw [hslot_eq i]
    exact mul_nonneg (by positivity) (tcpCond_slotDerivInt_nonneg c μ hσ hr₀ hD hT L i 0 s hx_pos)
  have hq_le1 i : q i ≤ 1 := by
    have ⟨_, hle⟩ := tcpCond_slotDerivInt_le_mul_pdf c μ hσ hr₀ hD hT L i 0 hs hx_pos
    simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hle
    dsimp [q]; rw [hslot_eq i]
    calc _ ≤ (1 / ((M : ℝ) * Z)) * ((M : ℝ) * Z) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hZ_pos.ne', (by positivity : (M : ℝ) ≠ 0)]
  have hone_sub_q i : 1 - q i ≤ (s * xmax * ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i y)
      / Z := by
    have ⟨hint_l, _⟩ := tcpCond_slotDerivInt_le_mul_pdf c μ hσ hr₀ hD hT L i 0 hs hx_pos
    simp only [pow_zero, one_mul] at hint_l
    obtain ⟨_, _, _, _, hbd_slot⟩ :=
      exists_tcpConditionalDistancePdf_mul_slotObservationProb_pow_bound
      (σ := σ) (r₀ := r₀) (D := D) (μ := μ) (T := T) (L := L) (i := i) (m := 1) hσ hr₀ hD hT le_rfl
    have hbd1 : IntegrableOn (fun y ↦ f y * slotObservationProb r₀ D μ T L i y) (Ioi r₀) := by
      simpa only [pow_one] using (hbd_slot x hx).1
    have hpt : ∀ y ∈ Ioi r₀, (M : ℝ) * f y - (∑ j : Fin M, Real.exp (-s * c.levels j *
        slotObservationProb r₀ D μ T L i y)) * f y ≤ ((M : ℝ) * (s * xmax)) *
        (f y * slotObservationProb r₀ D μ T L i y) := fun y hy ↦ by
      have hpdf := tcpConditionalDistancePdf_nonneg hσ hx_pos (hr₀.le.trans (Set.mem_Ioi.1 hy).le)
      have hprob := (slotObservationProb_pos (μ := μ) (L := L) (i := i) hr₀ hD hT
        (hr₀.trans (Set.mem_Ioi.1 hy))).le
      have hsum : (M : ℝ) - ∑ j : Fin M, Real.exp (-s * c.levels j *
          slotObservationProb r₀ D μ T L i y) ≤ (M : ℝ) * (s * xmax) *
          slotObservationProb r₀ D μ T L i y := by
        calc _ = ∑ j : Fin M, (1 - Real.exp (-s * c.levels j *
                slotObservationProb r₀ D μ T L i y)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
          _ ≤ ∑ j : Fin M, (s * c.levels j * slotObservationProb r₀ D μ T L i y) :=
              Finset.sum_le_sum fun j _ ↦ by
                have hexp := Real.add_one_le_exp
                  (-s * c.levels j * slotObservationProb r₀ D μ T L i y)
                linarith
          _ ≤ ∑ _j : Fin M, (s * xmax * slotObservationProb r₀ D μ T L i y) := Finset.sum_le_sum
              fun j _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun m _ ↦ c.nonneg m) (Finset.mem_univ j)) hs) hprob
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      nlinarith
    have hsub : (M : ℝ) * Z - slotExpInt c f r₀ D μ T L i s ≤ ((M : ℝ) * (s * xmax)) *
        ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i y := by
      calc (M : ℝ) * Z - slotExpInt c f r₀ D μ T L i s
          = (∫ y in Ioi r₀, (M : ℝ) * f y) - slotExpInt c f r₀ D μ T L i s := by
            rw [integral_const_mul]
        _ = ∫ y in Ioi r₀, ((M : ℝ) * f y - (∑ j : Fin M, Real.exp (-s * c.levels j *
              slotObservationProb r₀ D μ T L i y)) * f y) :=
            (integral_sub (hint_Z.const_mul _) hint_l).symm
        _ ≤ ∫ y in Ioi r₀, ((M : ℝ) * (s * xmax)) * (f y * slotObservationProb r₀ D μ T L i y) :=
            setIntegral_mono_on ((hint_Z.const_mul _).sub hint_l) (hbd1.const_mul _)
              measurableSet_Ioi hpt
        _ = _ := integral_const_mul _ _
    have hq_eq : 1 - q i = (1 / ((M : ℝ) * Z)) * ((M : ℝ) * Z - slotExpInt c f r₀ D μ T L i s) :=
      by dsimp [q]; field_simp [hZ_pos.ne', (by positivity : (M : ℝ) ≠ 0)]
    rw [hq_eq]
    calc _ ≤ (1 / ((M : ℝ) * Z)) * (((M : ℝ) * (s * xmax)) * ∫ y in Ioi r₀,
            f y * slotObservationProb r₀ D μ T L i y) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = _ := by field_simp [hZ_pos.ne', (by positivity : (M : ℝ) ≠ 0)]
  have hprod_q : (∏ i ∈ Finset.Icc 1 L, q i) =
      (1 / ((M : ℝ) * Z) ^ L) * ∏ i ∈ Finset.Icc 1 L, slotExpInt c f r₀ D μ T L i s := by
    dsimp [q]; rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, one_div, inv_pow]
  rw [interExpIntegrand]; change (1 - (1 / ((M : ℝ) * Z) ^ L) * _) * x ^ 2 ≥ 0 ∧ _; rw [← hprod_q]
  refine ⟨mul_nonneg (sub_nonneg.2 (Finset.prod_le_one₀ (fun i _ ↦ hq_nn i)
    fun i _ ↦ hq_le1 i)) (sq_nonneg x), ?_⟩
  calc (1 - ∏ i ∈ Finset.Icc 1 L, q i) * x ^ 2
      ≤ (∑ i ∈ Finset.Icc 1 L, (1 - q i)) * x ^ 2 := mul_le_mul_of_nonneg_right
        (one_sub_prod_le_sum (Finset.Icc 1 L) q (fun i _ ↦ hq_nn i) fun i _ ↦ hq_le1 i)
        (sq_nonneg x)
    _ ≤ (∑ i ∈ Finset.Icc 1 L, (s * xmax * ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i y)
          / Z) * x ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hone_sub_q i) (sq_nonneg x)
    _ = ∑ i ∈ Finset.Icc 1 L, (s * xmax) * ((x ^ 2 * ∫ y in Ioi r₀, f y *
          slotObservationProb r₀ D μ T L i y) / Z) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := (Finset.mul_sum (Finset.Icc 1 L) _ _).symm

private lemma measurable_tcpCond_slotDerivInt {M : ℕ} (c : ModulationConstellation M)
    (σ r₀ D μ T : ℝ) (L i m : ℕ) (u : ℝ) : Measurable (tcpSlotDerivInt c σ r₀ D μ T L i m u) := by
  have hp := measurable_slotObservationProb r₀ D μ T L i
  have hy : Measurable fun y : ℝ ↦ slotObservationProb r₀ D μ T L i y ^ m * ∑ j : Fin M,
      c.levels j ^ m * Real.exp (-u * c.levels j * slotObservationProb r₀ D μ T L i y) :=
    (hp.pow_const m).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hp)))
  exact ((hy.comp measurable_snd).mul
    (measurable_uncurry_tcpConditionalDistancePdf
      σ)).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_interExpIntegrand {M : ℕ} (c : ModulationConstellation M)
    (σ r₀ D μ T : ℝ) (L : ℕ) (s : ℝ) : Measurable (interExpIntegrand c σ r₀ D μ T L s) := by
  have hZ : Measurable fun x : ℝ ↦ ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y :=
    (measurable_uncurry_tcpConditionalDistancePdf
      σ).stronglyMeasurable.integral_prod_right'.measurable
  refine (measurable_const.sub ((measurable_const.div ((measurable_const.mul hZ).pow_const L)).mul
    (Finset.measurable_prod (Finset.Icc 1 L) fun i _ ↦ ?_))).mul (measurable_id.pow_const 2)
  convert measurable_tcpCond_slotDerivInt c σ r₀ D μ T L i 0 s using 2 with x y
  simp [slotExpInt, tcpSlotDerivInt]

private lemma integrableOn_radial_pgfl_dom_tcp (M : ℕ) (c : ModulationConstellation M)
    {σ r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ a * (∑ j : Fin M, c.levels j) * ∑ i ∈ Finset.Icc 1 L, (x ^ 2 *
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y) /
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) (Ioi (2 * r₀)) :=
  (integrable_finsetSum (Finset.Icc 1 L) fun i _ ↦
    (integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow_div (σ := σ) (r₀ := r₀)
      (D := D) (μ := μ) (T := T) (L := L) (i := i) (m := 1) (k := 2) (a := 1)
      hσ hr₀ hD hT le_rfl).congr_fun (fun _ _ ↦ by simp only [pow_one])
      measurableSet_Ioi).const_mul _

private lemma integrableOn_radial_pgfl_tcp {M : ℕ} (c : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x ↦ x ^ 2 * (1 - (1 / ((M : ℝ) * ∫ y in Ioi r₀,
      tcpConditionalDistancePdf σ x y) ^ L) * ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀,
        (∑ j : Fin M, Real.exp (-s * c.levels j * slotObservationProb r₀ D μ T L i y)) *
          tcpConditionalDistancePdf σ x y)) (Ioi (2 * r₀)) := by
  rw [show (fun x ↦ x ^ 2 * (1 -
    (1 / ((M : ℝ) * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L)
      * ∏ i ∈ Finset.Icc 1 L, ∫ y in Ioi r₀, (∑ j : Fin M, Real.exp (-s * c.levels j *
        slotObservationProb r₀ D μ T L i y)) * tcpConditionalDistancePdf σ x y)) =
      interExpIntegrand c σ r₀ D μ T L s from funext fun x ↦ by
    dsimp [interExpIntegrand, slotExpInt]; ring]
  refine (integrableOn_radial_pgfl_dom_tcp M c μ hσ hr₀ hD hT L s).mono'
    (measurable_interExpIntegrand c σ r₀ D μ T L s).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hb := tcpCond_radial_pgfl_bound c μ hσ hr₀ hD hT L hs (Set.mem_Ioi.1 hx)
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

/-- **Unconditional 3D TCP Lemma 2 (Eq. (22))**. -/
theorem laplace_intraClusterInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L ω)
        ∂intraClusterMeasure const (tcpOriginDistancePdf σ) r₀ L =
      intraClusterInterferenceLaplace const (tcpOriginDistancePdf σ) r₀ D μ T L s :=
  laplace_intraClusterInterferenceRV const hr₀ hD hT L hs
    (measurable_tcpOriginDistancePdf σ).aemeasurable
    (fun _ hy ↦ tcpOriginDistancePdf_nonneg hσ (hr₀.le.trans (Set.mem_Ioi.1 hy).le))
    (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le)
    (integral_Ioi_tcpOriginDistancePdf_pos hσ hr₀.le)

/-- **Unconditional 3D TCP Lemma 2 (Eq. (23))**. -/
theorem laplace_interClusterInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ N, Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L N)
        ∂interClusterProcessLaw const (tcpConditionalDistancePdf σ) lamP r₀ L =
      interClusterInterferenceLaplace const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s :=
  laplace_interClusterInterferenceRV const hlamP hr₀ hD hT L hs
    (measurable_uncurry_tcpConditionalDistancePdf σ)
    (fun _ hr _ hy ↦ tcpConditionalDistancePdf_nonneg hσ (by linarith)
      (hr₀.le.trans (Set.mem_Ioi.1 hy).le))
    (fun _ hr ↦ integrableOn_tcpConditionalDistancePdf_Ioi hσ (by linarith) hr₀.le)
    (fun _ hr ↦ integral_Ioi_tcpConditionalDistancePdf_pos hσ (by linarith) hr₀.le)
    (integrableOn_radial_pgfl_tcp const hσ hr₀ hD hT L hs)

/-- **Unconditional 3D TCP Lemma 2 (Eq. (21))**. -/
theorem laplace_totalInterferenceRV_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ lamP r₀ D μ T : ℝ} (hσ : 0 < σ) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hT : 0 < T) (L : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * totalInterferenceRV const r₀ D μ T L ω)
        ∂totalInterferenceMeasure const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ L =
      totalInterferenceLaplace const (tcpOriginDistancePdf σ)
        (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s := by
  have := isProbabilityMeasure_intraClusterMeasure_tcp const hσ hr₀ L
  have hprod : (fun ω : (Fin (L - 1) → ℝ × Fin M) × Measure (Point3 × (Fin L → ℝ × Fin M)) ↦
        Real.exp (-s * totalInterferenceRV const r₀ D μ T L ω)) = fun ω ↦
      Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L ω.1) *
        Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L ω.2) :=
    funext fun ω ↦ by rw [totalInterferenceRV_def, mul_add, Real.exp_add]
  rw [hprod, totalInterferenceMeasure_def,
    integral_prod_mul (fun x ↦ Real.exp (-s * intraClusterInterferenceRV const r₀ D μ T L x))
      (fun y ↦ Real.exp (-s * interClusterInterferenceRV const r₀ D μ T L y)),
    laplace_intraClusterInterferenceRV_tcp const hσ hr₀ hD hT L hs,
    laplace_interClusterInterferenceRV_tcp const hσ hlamP hr₀ hD hT L hs,
    totalInterferenceLaplace_def]

/-! ### 3. Smoothness and higher-order derivative expansions (Eqs. (24)–(27)) -/

/-- `k`-th iterated derivative of `s ↦ exp (-s * c)` at any point `s : ℝ`. -/
theorem iteratedDeriv_exp_neg_mul (k : ℕ) (c s : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ Real.exp (-u * c)) s = (-c) ^ k * Real.exp (-s * c) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℝ ↦ Real.exp (-u * c)) =
        fun u : ℝ ↦ (-c) * Real.exp (-u * c) := funext fun u ↦ by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id u).neg.mul_const c :
        HasDerivAt (fun t : ℝ ↦ -t * c) (-c) u).exp.deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih]; ring

/-- **Poisson PMF via Laplace derivative (`\eqref{BEP}`)**:
`((-1)^k / k!) * (d^k / ds^k)(exp(-s * c))|_{s = 1} = exp(-c) * c^k / k!`. -/
theorem poissonProb_eq_iteratedDeriv (k : ℕ) (c : ℝ) :
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s * c)) 1 =
      Real.exp (-c) * c ^ k / (k.factorial : ℝ) := by
  rw [iteratedDeriv_exp_neg_mul]
  have hneg : (-1 : ℝ) ^ k * (-c) ^ k = c ^ k := by rw [← mul_pow]; congr 1; ring
  calc _ = (((-1 : ℝ) ^ k * (-c) ^ k) * Real.exp (-c)) / (k.factorial : ℝ) := by ring
    _ = _ := by rw [hneg]; ring

/-- **Eq. (24)**: trinomial Leibniz expansion. -/
theorem iteratedDeriv_exp_mul_laplace_eq_sum {k : ℕ} {c : ℝ} {lapIntra lapInter : ℝ → ℝ}
    (hIntra : IteratedDifferentiableAt ℝ k lapIntra 1)
    (hInter : IteratedDifferentiableAt ℝ k lapInter 1) :
    iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s * c) * (lapIntra s * lapInter s)) 1 =
      Real.exp (-c) * ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.2,
        ((k.factorial : ℝ) / ((p.1.factorial : ℝ) * (q.1.factorial : ℝ) * (q.2.factorial : ℝ))) *
          (-c) ^ p.1 * iteratedDeriv q.1 lapIntra 1 * iteratedDeriv q.2 lapInter 1 := by
  have hexp_diff : IteratedDifferentiableAt ℝ k (fun s : ℝ ↦ Real.exp (-s * c)) 1 :=
    ((Real.contDiff_exp.comp
      (contDiff_id.neg.mul contDiff_const)).contDiffAt).iteratedDifferentiableAt
  rw [iteratedDeriv_mul_of_iteratedDifferentiableAt hexp_diff (hIntra.mul hInter),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun m hm ↦ ?_
  have hm_le : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [iteratedDeriv_exp_neg_mul, iteratedDeriv_mul_of_iteratedDifferentiableAt (n := k - m)
      (hIntra.of_le (Nat.sub_le k m)) (hInter.of_le (Nat.sub_le k m)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun n hn ↦ ?_
  have hn_le : n ≤ k - m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hc1 : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
  have hc2 : ((k - m).choose n : ℝ) * (n.factorial : ℝ) * ((k - m - n).factorial : ℝ) =
      ((k - m).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn_le
  have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf2 : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hq1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hq2 : ((k - m - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← hc1, ← hc2]; field_simp [hf1, hf2, hq1, hq2]

/-- **Eq. (25)**: multinomial Leibniz expansion for `(L - 1)`-fold product. -/
theorem iteratedDeriv_intraLaplace_eq_multinomial {k₂ : ℕ} (L : ℕ) (u : ℕ → ℝ → ℝ)
    (hu : ∀ i ∈ Finset.Icc 1 (L - 1), IteratedDifferentiableAt ℝ k₂ (u i) 1) :
    iteratedDeriv k₂ (fun s : ℝ ↦ ∏ i ∈ Finset.Icc 1 (L - 1), u i s) 1 =
      ∑ l ∈ (Finset.Icc 1 (L - 1)).piAntidiag k₂,
        (Nat.multinomial (Finset.Icc 1 (L - 1)) l : ℝ) *
          ∏ i ∈ Finset.Icc 1 (L - 1), iteratedDeriv (l i) (u i) 1 :=
  iteratedDeriv_finset_prod_of_iteratedDifferentiableAt hu

private lemma slotExpInt_smooth_and_deriv {M : ℕ} (const : ModulationConstellation M)
    {w : ℝ → ℝ} {r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi r₀)))
    (hw_nn : ∀ y ∈ Ioi r₀, 0 ≤ w y) (hw_int : IntegrableOn w (Ioi r₀))
    (L i n : ℕ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ n (slotExpInt const w r₀ D μ T L i) s ∧
      ∀ k ≤ n, iteratedDeriv k (slotExpInt const w r₀ D μ T L i) s =
        (-1 : ℝ) ^ k * ∫ y in Ioi r₀, slotObservationProb r₀ D μ T L i y ^ k *
          (∑ j : Fin M, const.levels j ^ k *
            Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y)) * w y := by
  let ψ : Fin M → ℝ → ℝ := fun j y ↦ const.levels j * slotObservationProb r₀ D μ T L i y
  have hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict (Ioi r₀)) := fun j ↦
    (measurable_const.mul (measurable_slotObservationProb r₀ D μ T L i)).aestronglyMeasurable
  have hψ_nn : ∀ j, ∀ᵐ y ∂(volume.restrict (Ioi r₀)), 0 ≤ ψ j y := fun j ↦
    ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ mul_nonneg (const.nonneg j)
      (slotObservationProb_pos hr₀ hD hT (hr₀.trans (mem_Ioi.1 hy))).le
  have hint : ∀ j, Integrable (fun y ↦ ‖w y‖ * (1 + |ψ j y|) ^ n * Real.exp (-0 * ψ j y))
      (volume.restrict (Ioi r₀)) := fun j ↦ by
    let B : ℝ := (1 + const.levels j * Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T))) ^ n
    have hmeas_b : AEStronglyMeasurable
        (fun y ↦ ‖w y‖ * (1 + |ψ j y|) ^ n * Real.exp (-0 * ψ j y))
        (volume.restrict (Ioi r₀)) :=
      (hw_meas.norm.mul (((aestronglyMeasurable_const (b := (1 : ℝ))).add
        (hψ_meas j).norm).pow n)).congr (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
    refine (hw_int.const_mul B).mono' hmeas_b ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hpy := slotObservationProb_pos (μ := μ) (L := L) (i := i) hr₀ hD hT
      (hr₀.trans (mem_Ioi.1 hy))
    have hψ_le : ψ j y ≤ const.levels j * Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) :=
      mul_le_mul_of_nonneg_left
        (slotObservationProb_le_exp_neg hr₀ hD hT (hr₀.trans (mem_Ioi.1 hy))) (const.nonneg j)
    have hle_b : (1 + |ψ j y|) ^ n ≤ B := by
      rw [abs_of_nonneg (mul_nonneg (const.nonneg j) hpy.le)]
      exact pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (const.nonneg j) hpy.le))
        (add_le_add_right hψ_le 1) n
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) n)),
      Real.norm_of_nonneg (hw_nn y hy), mul_comm (w y)]
    exact mul_le_mul_of_nonneg_right hle_b (hw_nn y hy)
  have heq : slotExpInt const w r₀ D μ T L i =
      fun u ↦ ∫ y in Ioi r₀, ∑ j : Fin M, Real.exp (-u * ψ j y) * w y := funext fun u ↦ by
    dsimp [slotExpInt, ψ]; congr 1; ext y; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  rw [heq]
  refine ⟨MeasureTheory.contDiffAt_integral_sum_exp_neg_mul_weight hψ_meas hw_meas hψ_nn hint
    ⟨hs, lt_add_one s⟩, fun k hk ↦ ?_⟩
  rw [MeasureTheory.iteratedDeriv_integral_sum_exp_neg_mul_weight hψ_meas hw_meas hψ_nn hint hk
    ⟨hs, lt_add_one s⟩]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  calc ∑ j : Fin M, (ψ j y) ^ k * Real.exp (-s * ψ j y) * w y
      = ∑ j : Fin M, (slotObservationProb r₀ D μ T L i y ^ k * (const.levels j ^ k *
          Real.exp (-s * const.levels j * slotObservationProb r₀ D μ T L i y))) * w y :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [ψ]; rw [mul_pow]; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Smoothness (`ContDiffAt ℝ n`) of the 3D TCP single-slot integral at any `s > 0`. -/
theorem contDiffAt_intraSlotIntegral_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L i n : ℕ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ n (fun u : ℝ ↦ ∫ y in Ioi r₀, (∑ j : Fin M,
      Real.exp (-u * const.levels j * slotObservationProb r₀ D μ T L i y)) *
      tcpOriginDistancePdf σ y) s :=
  (slotExpInt_smooth_and_deriv const μ hr₀ hD hT
    (measurable_tcpOriginDistancePdf σ).aemeasurable.aestronglyMeasurable
    (fun _ hy ↦ tcpOriginDistancePdf_nonneg hσ (hr₀.le.trans (mem_Ioi.1 hy).le))
    (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le) L i n hs).1

/-- Unconditional `IteratedDifferentiableAt ℝ k` of 3D TCP `intraClusterInterferenceLaplace`. -/
theorem iteratedDifferentiableAt_intraClusterInterferenceLaplace_tcp {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L k : ℕ) :
    IteratedDifferentiableAt ℝ k (fun s : ℝ ↦
      intraClusterInterferenceLaplace const (tcpOriginDistancePdf σ) r₀ D μ T L s) 1 := by
  change IteratedDifferentiableAt ℝ k (fun s ↦ (1 / ((M : ℝ) *
      ∫ y in Ioi r₀, tcpOriginDistancePdf σ y) ^ (L - 1)) •
    ∏ i ∈ Finset.Icc 1 (L - 1), slotExpInt const (tcpOriginDistancePdf σ) r₀ D μ T L i s) 1
  exact (IteratedDifferentiableAt.finset_prod fun i _ ↦ (contDiffAt_intraSlotIntegral_tcp const
    hσ hr₀ hD hT L i k one_pos).iteratedDifferentiableAt).const_smul _

/-- **Eq. (25) specialized to 3D TCP**. -/
theorem iteratedDeriv_intraClusterInterferenceLaplace_tcp {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L k₂ : ℕ) :
    iteratedDeriv k₂ (fun s : ℝ ↦
      intraClusterInterferenceLaplace const (tcpOriginDistancePdf σ) r₀ D μ T L s) 1 =
      (1 / ((M : ℝ) * ∫ y in Ioi r₀, tcpOriginDistancePdf σ y) ^ (L - 1)) *
        ∑ l ∈ (Finset.Icc 1 (L - 1)).piAntidiag k₂,
          (Nat.multinomial (Finset.Icc 1 (L - 1)) l : ℝ) *
            ∏ i ∈ Finset.Icc 1 (L - 1), (-1 : ℝ) ^ (l i) * ∫ y in Ioi r₀,
              slotObservationProb r₀ D μ T L i y ^ (l i) * (∑ j : Fin M, const.levels j ^ (l i) *
                  Real.exp (-const.levels j * slotObservationProb r₀ D μ T L i y)) *
                tcpOriginDistancePdf σ y := by
  have hslot (i : ℕ) := slotExpInt_smooth_and_deriv const μ hr₀ hD hT
    (measurable_tcpOriginDistancePdf σ).aemeasurable.aestronglyMeasurable
    (fun _ hy ↦ tcpOriginDistancePdf_nonneg hσ (hr₀.le.trans (mem_Ioi.1 hy).le))
    (integrableOn_tcpOriginDistancePdf_Ioi hσ hr₀.le) L i k₂ one_pos
  change iteratedDeriv k₂ (fun s ↦ (1 / ((M : ℝ) *
      ∫ y in Ioi r₀, tcpOriginDistancePdf σ y) ^ (L - 1)) *
    ∏ i ∈ Finset.Icc 1 (L - 1), slotExpInt const (tcpOriginDistancePdf σ) r₀ D μ T L i s) 1 = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_intraLaplace_eq_multinomial L
    (fun i s ↦ slotExpInt const (tcpOriginDistancePdf σ) r₀ D μ T L i s)
    (fun i _ ↦ (hslot i).1.iteratedDifferentiableAt)]
  congr 1; refine Finset.sum_congr rfl fun l hl ↦ congrArg _ (Finset.prod_congr rfl fun i hi ↦ ?_)
  have hli : l i ≤ k₂ :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans (Finset.mem_piAntidiag.1 hl).1.le
  simpa only [neg_one_mul] using (hslot i).2 (l i) hli

private lemma iteratedDeriv_exp_eq (m : ℕ) (x : ℝ) :
    iteratedDeriv m Real.exp x = Real.exp x := by
  induction m with | zero => simp | succ m ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]

/-- **Eq. (26)**: Faà di Bruno expansion over `OrderedFinpartition k₃`. -/
theorem iteratedDeriv_exp_comp_eq_faaDiBruno {k₃ : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ k₃ g 1) :
    iteratedDeriv k₃ (fun s : ℝ ↦ Real.exp (g s)) 1 =
      Real.exp (g 1) * ∑ c : OrderedFinpartition k₃,
        ∏ j : Fin c.length, iteratedDeriv (c.partSize j) g 1 := by
  change iteratedDeriv k₃ (Real.exp ∘ g) 1 = _
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (n := (k₃ : WithTop ℕ∞))
    (x := (1 : ℝ)) Real.contDiff_exp.contDiffAt hg le_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [iteratedDeriv_exp_eq]

/-- **Eq. (26)**: partition-multiplicity Faà di Bruno expansion using
`Analysis.faaDiBrunoPartitions` and `Analysis.faaDiBrunoCoeff`. -/
theorem iteratedDeriv_exp_comp_eq_faaDiBruno_partitions {k₃ : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ k₃ g 1) :
    iteratedDeriv k₃ (fun s : ℝ ↦ Real.exp (g s)) 1 =
      Real.exp (g 1) * ∑ ℓ ∈ Analysis.faaDiBrunoPartitions k₃,
        (Analysis.faaDiBrunoCoeff k₃ ℓ : ℝ) * ∏ y ∈ (Finset.Icc 1 k₃).attach,
          (iteratedDeriv y.1 g 1) ^ (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
  let P : ℝ → ℝ := fun s ↦
    ∑ m ∈ Finset.range (k₃ + 1), (iteratedDeriv m g 1 / (m.factorial : ℝ)) * (s - 1) ^ m
  have hP_cd : ContDiff ℝ k₃ P :=
    ContDiff.sum fun m _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)
  have hP_deriv : ∀ m ≤ k₃, iteratedDeriv m P 1 = iteratedDeriv m g 1 := fun m hm ↦ by
    rw [show P = fun s ↦ ∑ j ∈ Finset.range (k₃ + 1),
        (iteratedDeriv j g 1 / (j.factorial : ℝ)) * (s - 1) ^ j from rfl,
      iteratedDeriv_fun_sum fun j _ ↦
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).contDiffAt,
      Finset.sum_eq_single m]
    · have hc := congrFun (iteratedDeriv_comp_sub_const m (fun u : ℝ ↦ u ^ m) 1) 1
      have hpow : iteratedDeriv m (fun s : ℝ ↦ (s - 1) ^ m) 1 = (m.factorial : ℝ) := by
        simpa [sub_self, iteratedDeriv_pow, Nat.descFactorial_self] using hc
      rw [iteratedDeriv_const_mul_field, hpow]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
    · intro j _ hne
      have hc := congrFun (iteratedDeriv_comp_sub_const m (fun u : ℝ ↦ u ^ j) 1) 1
      simp only [sub_self, iteratedDeriv_pow] at hc
      have hpow : iteratedDeriv m (fun s : ℝ ↦ (s - 1) ^ j) 1 = 0 := by
        rw [hc]; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · simp [Nat.descFactorial_of_lt hlt]
        · simp [zero_pow (by omega : j - m ≠ 0)]
      rw [iteratedDeriv_const_mul_field, hpow, mul_zero]
    · exact fun hm_not ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hm_not
  have hP1 : P 1 = g 1 := by simpa only [iteratedDeriv_zero] using hP_deriv 0 (Nat.zero_le k₃)
  have heq_ord : iteratedDeriv k₃ (fun s : ℝ ↦ Real.exp (g s)) 1 =
      iteratedDeriv k₃ (fun s : ℝ ↦ Real.exp (P s)) 1 := by
    rw [iteratedDeriv_exp_comp_eq_faaDiBruno hg,
      iteratedDeriv_exp_comp_eq_faaDiBruno hP_cd.contDiffAt,
      hP1]
    exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun j _ ↦
      (hP_deriv (c.partSize j) (c.partSize_le j)).symm)
  rw [heq_ord]; change iteratedDeriv k₃ (Real.exp ∘ P) 1 = _
  rw [Analysis.iteratedDeriv_comp_eq_faaDiBruno Real.contDiff_exp hP_cd 1, hP1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [iteratedDeriv_exp_eq, Finset.prod_congr rfl fun y _ ↦ by
    rw [hP_deriv y.1 (Finset.mem_Icc.1 y.2).2]]; ring

private lemma contDiffAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) : ContDiffAt ℝ n (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a t ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_interExpIntegrand {M : ℕ} (c : ModulationConstellation M) {σ r₀ D : ℝ}
    (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (L n : ℕ)
    {u x : ℝ} (hu : 0 < u) (hx : 2 * r₀ < x) :
    ContDiffAt ℝ n (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) u :=
  (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_finset_prod _ fun i _ ↦
    (slotExpInt_smooth_and_deriv c μ hr₀ hD hT
      (continuous_tcpConditionalDistancePdf σ x).measurable.aestronglyMeasurable
      (fun _ hy ↦ tcpConditionalDistancePdf_nonneg hσ (by linarith)
        (hr₀.le.trans (Set.mem_Ioi.1 hy).le))
      (integrableOn_tcpConditionalDistancePdf_Ioi hσ (by linarith) hr₀.le) L i n hu).1))).mul
    contDiffAt_const

private lemma iteratedDeriv_interExpIntegrand_eq {M : ℕ} (c : ModulationConstellation M)
    {σ r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) {k : ℕ} (hk : 1 ≤ k) {u x : ℝ} (hu : 0 < u) (hx : 2 * r₀ < x) :
    iteratedDeriv k (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) u =
      -(1 / ((M : ℝ) * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L) *
        (∑ lv ∈ (Finset.Icc 1 L).piAntidiag k, (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
          ∏ i ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (lv i) * tcpSlotDerivInt c σ r₀ D μ T L i (lv i) u x) *
        x ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hslot i := slotExpInt_smooth_and_deriv c μ hr₀ hD hT
    (continuous_tcpConditionalDistancePdf σ x).measurable.aestronglyMeasurable
    (fun _ hy ↦ tcpConditionalDistancePdf_nonneg hσ hx_pos (hr₀.le.trans (Set.mem_Ioi.1 hy).le))
    (integrableOn_tcpConditionalDistancePdf_Ioi hσ hx_pos hr₀.le) L i k hu
  rw [show (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) = fun v ↦ x ^ 2 - (x ^ 2 / ((M : ℝ) *
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L) * ∏ i ∈ Finset.Icc 1 L,
      slotExpInt c (tcpConditionalDistancePdf σ x) r₀ D μ T L i v from funext fun v ↦ by
    dsimp [interExpIntegrand]; ring, iteratedDeriv_const_sub hk (x ^ 2)]
  change iteratedDeriv k (fun v ↦ -((x ^ 2 / ((M : ℝ) * ∫ y in Ioi r₀,
    tcpConditionalDistancePdf σ x y) ^ L) * ∏ i ∈ Finset.Icc 1 L,
      slotExpInt c (tcpConditionalDistancePdf σ x) r₀ D μ T L i v)) u = _
  rw [iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field,
    iteratedDeriv_finset_prod_of_iteratedDifferentiableAt
      (fun i _ ↦ (hslot i).1.iteratedDifferentiableAt),
    Finset.sum_congr rfl (fun lv hlv ↦ congrArg _ (Finset.prod_congr rfl fun i hi ↦ (hslot i).2
      (lv i) ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans
        (Finset.mem_piAntidiag.1 hlv).1.le)))]
  simp only [tcpSlotDerivInt]; ring

private lemma tcpCond_mul_prob_pow_nonneg {σ r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀)
    (hD : 0 < D) (hT : 0 < T) (L i m : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy ↦ mul_nonneg (tcpConditionalDistancePdf_nonneg hσ hx
    (hr₀.le.trans (Set.mem_Ioi.1 hy).le)) (pow_nonneg (slotObservationProb_pos hr₀ hD hT
    (hr₀.trans (Set.mem_Ioi.1 hy))).le m)

private lemma tcpCond_slotDerivInt_le_mul_pow {M : ℕ} (c : ModulationConstellation M)
    {σ r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L i m : ℕ) (hm : 1 ≤ m) {t x : ℝ} (ht : 0 ≤ t) (hx : 2 * r₀ < x) :
    tcpSlotDerivInt c σ r₀ D μ T L i m t x ≤ (∑ j : Fin M, c.levels j ^ m) *
      ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m := by
  have hx_pos : 0 < x := by linarith
  obtain ⟨_, _, _, _, hbd⟩ := exists_tcpConditionalDistancePdf_mul_slotObservationProb_pow_bound
    (σ := σ) (r₀ := r₀) (D := D) (μ := μ) (T := T) (L := L) (i := i) (m := m) hσ hr₀ hD hT hm
  have ⟨hint, _⟩ := tcpCond_slotDerivInt_le_mul_pdf c μ hσ hr₀ hD hT L i m ht hx_pos
  have hpt : ∀ y ∈ Ioi r₀, slotObservationProb r₀ D μ T L i y ^ m * (∑ j : Fin M, c.levels j ^ m *
      Real.exp (-t * c.levels j * slotObservationProb r₀ D μ T L i y)) *
      tcpConditionalDistancePdf σ x y ≤ (∑ j : Fin M, c.levels j ^ m) *
      (tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) := fun y hy ↦ by
    have hpr := (slotObservationProb_pos (μ := μ) (L := L) (i := i) hr₀ hD hT
      (hr₀.trans (Set.mem_Ioi.1 hy))).le
    have hpdf := tcpConditionalDistancePdf_nonneg hσ hx_pos (hr₀.le.trans (Set.mem_Ioi.1 hy).le)
    have hsum : (∑ j : Fin M, c.levels j ^ m * Real.exp (-t * c.levels j *
        slotObservationProb r₀ D μ T L i y)) ≤ ∑ j : Fin M, c.levels j ^ m := Finset.sum_le_sum
      fun j _ ↦ mul_le_of_le_one_right (pow_nonneg (c.nonneg j) m) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 ht) (c.nonneg j)) hpr))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (pow_nonneg hpr m))
      hpdf).trans_eq (by ring)
  change (∫ y in Ioi r₀, _) ≤ _
  simpa only [integral_const_mul] using
    setIntegral_mono_on hint ((hbd x hx).1.const_mul _) measurableSet_Ioi hpt

private lemma norm_iteratedDeriv_interExpIntegrand_le {M : ℕ} (c : ModulationConstellation M)
    {σ r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (L : ℕ) {k : ℕ} (hk : 1 ≤ k) {t x : ℝ} (ht : 0 < t) (hx : 2 * r₀ < x) :
    ‖iteratedDeriv k (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) t‖ ≤
      ((1 / (M : ℝ) ^ L) * ∑ lv ∈ (Finset.Icc 1 L).piAntidiag k,
          (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) * ∏ i ∈ Finset.Icc 1 L,
            (∑ j : Fin M, c.levels j ^ (lv i)) *
              (Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) ^ (lv i) + 1)) *
        ∑ i ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 k, (x ^ 2 * ∫ y in Ioi r₀,
          tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) /
          (∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L := by
  have hx_pos : 0 < x := by linarith
  let f := tcpConditionalDistancePdf σ x; let Z := ∫ y in Ioi r₀, f y
  have hZ_pos : 0 < Z := integral_Ioi_tcpConditionalDistancePdf_pos hσ hx_pos hr₀.le
  let E i := Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T))
  let S m := ∑ j : Fin M, c.levels j ^ m
  let Ival i m := tcpSlotDerivInt c σ r₀ D μ T L i m t x
  have hS_nn m : 0 ≤ S m := Finset.sum_nonneg fun j _ ↦ pow_nonneg (c.nonneg j) m
  have hSE_nn i m : 0 ≤ S m * (E i ^ m + 1) := mul_nonneg (hS_nn m) (by positivity)
  rw [iteratedDeriv_interExpIntegrand_eq c μ hσ hr₀ hD hT L hk ht hx, norm_mul, norm_mul,
    norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg x), mul_pow]
  have hsum_norm : ‖∑ lv ∈ (Finset.Icc 1 L).piAntidiag k, (Nat.multinomial (Finset.Icc 1 L) lv : ℝ)
      * ∏ i ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (lv i) * Ival i (lv i)‖ ≤ ∑ lv ∈
      (Finset.Icc 1 L).piAntidiag k, (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
      ∏ i ∈ Finset.Icc 1 L, Ival i (lv i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lv _ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_prod]; gcongr with i
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (tcpCond_slotDerivInt_nonneg c μ hσ hr₀ hD hT L i (lv i) t hx_pos)]
  calc (1 / ((M : ℝ) ^ L * Z ^ L)) * ‖∑ lv ∈ (Finset.Icc 1 L).piAntidiag k,
          (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
            ∏ i ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (lv i) * Ival i (lv i)‖ * x ^ 2
      ≤ ∑ lv ∈ (Finset.Icc 1 L).piAntidiag k, (x ^ 2 / ((M : ℝ) ^ L * Z ^ L)) *
          ((Nat.multinomial (Finset.Icc 1 L) lv : ℝ) * ∏ i ∈ Finset.Icc 1 L, Ival i (lv i)) := by
        refine (by gcongr : _ ≤ (1 / ((M : ℝ) ^ L * Z ^ L)) * (∑ lv ∈ (Finset.Icc 1 L).piAntidiag k,
          (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) * ∏ i ∈ Finset.Icc 1 L, Ival i (lv i)) *
          x ^ 2).trans_eq ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ lv ∈ (Finset.Icc 1 L).piAntidiag k, (1 / (M : ℝ) ^ L) *
          ((Nat.multinomial (Finset.Icc 1 L) lv : ℝ) * ∏ i ∈ Finset.Icc 1 L,
            S (lv i) * (E i ^ (lv i) + 1)) * ∑ i ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 k,
          (x ^ 2 * ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i y ^ m) / Z ^ L := by
        refine Finset.sum_le_sum fun lv hlv ↦ ?_
        obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
          rw [(Finset.mem_piAntidiag.1 hlv).1]; omega : ∑ i ∈ Finset.Icc 1 L, lv i ≠ 0)
        have hi₀_pos : 1 ≤ lv i₀ := Nat.pos_of_ne_zero hi₀_ne
        have hi₀_le : lv i₀ ≤ k := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          hi₀_mem).trans (Finset.mem_piAntidiag.1 hlv).1.le
        have hfactor i : Ival i (lv i) ≤ S (lv i) * (E i ^ (lv i) + 1) := by
          have ⟨_, hle⟩ := tcpCond_slotDerivInt_le_mul_pdf c μ hσ hr₀ hD hT L i (lv i) ht.le hx_pos
          calc Ival i (lv i) ≤ S (lv i) * E i ^ (lv i) * Z := hle
            _ ≤ S (lv i) * E i ^ (lv i) * 1 := mul_le_mul_of_nonneg_left
                (integral_Ioi_tcpConditionalDistancePdf_le_one hσ hx_pos hr₀.le)
                (mul_nonneg (hS_nn _) (by positivity))
            _ ≤ S (lv i) * (E i ^ (lv i) + 1) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                  (hS_nn _)
        have hi₀_bd : Ival i₀ (lv i₀) ≤ (S (lv i₀) * (E i₀ ^ (lv i₀) + 1)) *
            ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i₀ y ^ (lv i₀) :=
          (tcpCond_slotDerivInt_le_mul_pow c μ hσ hr₀ hD hT L i₀ (lv i₀) hi₀_pos ht.le hx).trans
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hS_nn _)
              (le_add_of_nonneg_left (pow_nonneg (Real.exp_pos _).le _)))
              (tcpCond_mul_prob_pow_nonneg μ hσ hr₀ hD hT L i₀ (lv i₀) hx_pos))
        have hprod_le : (∏ i ∈ Finset.Icc 1 L, Ival i (lv i)) ≤ (∏ i ∈ Finset.Icc 1 L, S (lv i) *
            (E i ^ (lv i) + 1)) * ∫ y in Ioi r₀, f y *
              slotObservationProb r₀ D μ T L i₀ y ^ (lv i₀) := by
          rw [← Finset.mul_prod_erase (Finset.Icc 1 L) _ hi₀_mem, ← Finset.mul_prod_erase
            (Finset.Icc 1 L) (fun i ↦ S (lv i) * (E i ^ (lv i) + 1)) hi₀_mem]
          exact (mul_le_mul hi₀_bd (Finset.prod_le_prod₀ (fun i _ ↦ tcpCond_slotDerivInt_nonneg c
            μ hσ hr₀ hD hT L i (lv i) t hx_pos) fun i _ ↦ hfactor i) (Finset.prod_nonneg fun i _ ↦
            tcpCond_slotDerivInt_nonneg c μ hσ hr₀ hD hT L i (lv i) t hx_pos)
              (mul_nonneg (hSE_nn _ _)
            (tcpCond_mul_prob_pow_nonneg μ hσ hr₀ hD hT L i₀ (lv i₀) hx_pos))).trans_eq (by ring)
        have hnn i m : 0 ≤ (x ^ 2 * ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i y ^ m) /
            Z ^ L := div_nonneg (mul_nonneg (sq_nonneg x)
          (tcpCond_mul_prob_pow_nonneg μ hσ hr₀ hD hT L i m hx_pos)) (pow_nonneg hZ_pos.le L)
        have hdouble := (Finset.single_le_sum (fun m _ ↦ hnn i₀ m) (Finset.mem_Icc.2 ⟨hi₀_pos,
          hi₀_le⟩)).trans (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun m _ ↦ hnn i m)
            hi₀_mem)
        calc (x ^ 2 / ((M : ℝ) ^ L * Z ^ L)) * ((Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
              ∏ i ∈ Finset.Icc 1 L, Ival i (lv i))
            ≤ (x ^ 2 / ((M : ℝ) ^ L * Z ^ L)) * ((Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
                ((∏ i ∈ Finset.Icc 1 L, S (lv i) * (E i ^ (lv i) + 1)) * ∫ y in Ioi r₀, f y *
                  slotObservationProb r₀ D μ T L i₀ y ^ (lv i₀))) := by gcongr
          _ = (1 / (M : ℝ) ^ L) * ((Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
                ∏ i ∈ Finset.Icc 1 L, S (lv i) * (E i ^ (lv i) + 1)) *
              ((x ^ 2 * ∫ y in Ioi r₀, f y * slotObservationProb r₀ D μ T L i₀ y ^ (lv i₀)) /
                Z ^ L) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdouble (mul_nonneg (by positivity)
              (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ hSE_nn i (lv i))))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma interClusterLaplaceExponent_deriv_aux {M : ℕ} (c : ModulationConstellation M)
    {σ r₀ D : ℝ} (μ : ℝ) {T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (lamP : ℝ) (L n : ℕ) :
    ContDiffAt ℝ n (fun s : ℝ ↦
        interClusterLaplaceExponent c (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 ∧
      ∀ k ≤ n, iteratedDeriv k (fun s : ℝ ↦
        interClusterLaplaceExponent c (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 =
        -4 * π * lamP * ∫ x in Ioi (2 * r₀),
          iteratedDeriv k (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) 1 := by
  let F k u x := iteratedDeriv k (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) u
  let C k := (1 / (M : ℝ) ^ L) * ∑ lv ∈ (Finset.Icc 1 L).piAntidiag k,
    (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) * ∏ i ∈ Finset.Icc 1 L,
      (∑ j : Fin M, c.levels j ^ (lv i)) *
        (Real.exp (-μ * (((L - i + 1 : ℕ) : ℝ) * T)) ^ (lv i) + 1)
  let bound k x := if k = 0 then (3 / 2) * (∑ j : Fin M, c.levels j) * ∑ i ∈ Finset.Icc 1 L,
      (x ^ 2 * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y)
      / ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y
    else C k * ∑ i ∈ Finset.Icc 1 L, ∑ m ∈ Finset.Icc 1 k, (x ^ 2 * ∫ y in Ioi r₀,
      tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y ^ m) /
      (∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L
  have hF_meas : ∀ k ≤ n, ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      AEStronglyMeasurable (F k t) (volume.restrict (Ioi (2 * r₀))) := fun k _ t ht ↦ by
    cases k with
    | zero =>
      exact (measurable_interExpIntegrand c σ r₀ D μ T L t).aestronglyMeasurable.restrict.congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ by simp [F])
    | succ k' =>
      have hZ_m : Measurable fun x : ℝ ↦ ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y :=
        (measurable_uncurry_tcpConditionalDistancePdf
          σ).stronglyMeasurable.integral_prod_right'.measurable
      exact (((measurable_const.div ((measurable_const.mul hZ_m).pow_const L)).neg.mul
        (Finset.measurable_sum _ fun lv _ ↦ measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
          measurable_const.mul (measurable_tcpCond_slotDerivInt c σ r₀ D μ T L i (lv i) t)))).mul
        (measurable_id.pow_const 2)).aestronglyMeasurable.restrict.congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (iteratedDeriv_interExpIntegrand_eq c μ
          hσ hr₀ hD hT L (Nat.succ_pos k') (by linarith [ht.1]) (Set.mem_Ioi.1 hx)).symm)
  have hbd_int : ∀ k ≤ n, IntegrableOn (bound k) (Ioi (2 * r₀)) := fun k _ ↦ by
    cases k with
    | zero => simpa [bound] using integrableOn_radial_pgfl_dom_tcp M c μ hσ hr₀ hD hT L (3 / 2)
    | succ k' =>
      dsimp only [bound]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (integrable_finsetSum (Finset.Icc 1 L) fun i _ ↦ integrable_finsetSum
        (Finset.Icc 1 (k' + 1)) fun m hm ↦
          integrableOn_Ioi_tcpConditionalDistancePdf_mul_slotObservationProb_pow_div (σ := σ)
            (r₀ := r₀) (D := D) (μ := μ) (T := T) (L := L) (i := i) (m := m) (k := 2) (a := L)
            hσ hr₀ hD hT (Finset.mem_Icc.1 hm).1).const_mul (C (k' + 1))
  have hbd : ∀ k ≤ n, ∀ᵐ x ∂(volume.restrict (Ioi (2 * r₀))),
      ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), ‖F k t x‖ ≤ bound k x := fun k _ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    have hx_lt := Set.mem_Ioi.1 hx; have hx_pos : 0 < x := by linarith
    have ht_pos : 0 < t := by linarith [ht.1]
    cases k with
    | zero =>
      have hb := tcpCond_radial_pgfl_bound c μ hσ hr₀ hD hT L ht_pos.le hx_lt
      have hsum_nn : 0 ≤ (∑ j : Fin M, c.levels j) * ∑ i ∈ Finset.Icc 1 L, (x ^ 2 *
          ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y) /
          ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y :=
        mul_nonneg (Finset.sum_nonneg fun j _ ↦ c.nonneg j) (Finset.sum_nonneg fun i _ ↦
          div_nonneg (mul_nonneg (sq_nonneg x) (setIntegral_nonneg measurableSet_Ioi fun _ hy ↦
            mul_nonneg (tcpConditionalDistancePdf_nonneg hσ hx_pos
              (hr₀.le.trans (Set.mem_Ioi.1 hy).le))
              (slotObservationProb_pos hr₀ hD hT (hr₀.trans (Set.mem_Ioi.1 hy))).le))
            (integral_Ioi_tcpConditionalDistancePdf_pos hσ hx_pos hr₀.le).le)
      rw [show F 0 t x =
          interExpIntegrand c σ r₀ D μ T L t x from by simp only [F, iteratedDeriv_zero],
        Real.norm_of_nonneg hb.1]
      dsimp only [bound]; simp only [↓reduceIte]
      calc _ ≤ t * ((∑ j : Fin M, c.levels j) * ∑ i ∈ Finset.Icc 1 L, (x ^ 2 * ∫ y in Ioi r₀,
            tcpConditionalDistancePdf σ x y * slotObservationProb r₀ D μ T L i y) /
            ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) := by simpa only [mul_assoc] using hb.2
        _ ≤ (3 / 2) * _ := mul_le_mul_of_nonneg_right ht.2.le hsum_nn
        _ = _ := by ring
    | succ k' =>
      dsimp only [bound]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact norm_iteratedDeriv_interExpIntegrand_le c μ hσ hr₀ hD hT L (Nat.succ_pos k') ht_pos
        hx_lt
  have hcd x (hx : 2 * r₀ < x) t (ht : 0 < t) : IteratedDifferentiableAt ℝ (n + 1)
      (fun v ↦ interExpIntegrand c σ r₀ D μ T L v x) t :=
    (contDiffAt_interExpIntegrand c μ hσ hr₀ hD hT L (n + 1) ht hx).iteratedDifferentiableAt
  have hdiff : ∀ k < n, ∀ᵐ x ∂(volume.restrict (Ioi (2 * r₀))),
      ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), HasDerivAt (fun u ↦ F k u x) (F (k + 1) t x) t :=
        fun k _ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    simpa only [F, iteratedDeriv_succ] using ((hcd x (Set.mem_Ioi.1 hx) t
      (by linarith [ht.1])).differentiableAt_iteratedDeriv (by omega)).hasDerivAt
  have hcont : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), ∀ᵐ x ∂(volume.restrict (Ioi (2 * r₀))),
      ContinuousAt (fun u ↦ F n u x) t := fun t ht ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact ((hcd x (Set.mem_Ioi.1 hx) t (by linarith [ht.1])).differentiableAt_iteratedDeriv
      (by omega)).continuousAt
  have ht1 : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩
  refine ⟨contDiffAt_const.mul ((MeasureTheory.contDiffAt_setIntegral_of_dominated hdiff hF_meas
    hbd_int hbd ht1 hcont).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)),
    fun k hk ↦ ?_⟩
  rw [show (fun s : ℝ ↦
      interClusterLaplaceExponent c (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s)
      = fun s ↦ -4 * π * lamP * ∫ x in Ioi (2 * r₀), F 0 s x from rfl,
        iteratedDeriv_const_mul_field,
    MeasureTheory.iteratedDeriv_setIntegral_eq hdiff hF_meas hbd_int hbd hk ht1]

/-- Smoothness (`ContDiffAt ℝ n`) of `interClusterLaplaceExponent` in the 3D TCP at `s = 1`. -/
theorem contDiffAt_interClusterLaplaceExponent_tcp {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (lamP : ℝ) (L n : ℕ) :
    ContDiffAt ℝ n (fun s : ℝ ↦
      interClusterLaplaceExponent const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 :=
  (interClusterLaplaceExponent_deriv_aux const μ hσ hr₀ hD hT lamP L n).1

/-- **Eq. (27)**: exact `l`-th derivative (`1 ≤ l`) at `s = 1`. -/
theorem iteratedDeriv_interClusterLaplaceExponent_eq {M : ℕ} (const : ModulationConstellation M)
    {σ r₀ D μ T : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T)
    (lamP : ℝ) (L : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    iteratedDeriv l (fun s : ℝ ↦
        interClusterLaplaceExponent const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 =
      4 * π * lamP * ∫ x in Ioi (2 * r₀),
        (1 / ((M : ℝ) * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L) *
          (∑ lv ∈ (Finset.Icc 1 L).piAntidiag l, (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
            ∏ i ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (lv i) * ∫ y in Ioi r₀,
              slotObservationProb r₀ D μ T L i y ^ (lv i) * (∑ j : Fin M, const.levels j ^ (lv i) *
                Real.exp (-const.levels j * slotObservationProb r₀ D μ T L i y)) *
                tcpConditionalDistancePdf σ x y) * x ^ 2 := by
  rw [(interClusterLaplaceExponent_deriv_aux const μ hσ hr₀ hD hT lamP L l).2 l le_rfl]
  have heq : EqOn (fun x ↦ iteratedDeriv l (fun v ↦ interExpIntegrand const σ r₀ D μ T L v x) 1)
      (fun x ↦ -((1 / ((M : ℝ) * ∫ y in Ioi r₀, tcpConditionalDistancePdf σ x y) ^ L) *
        (∑ lv ∈ (Finset.Icc 1 L).piAntidiag l, (Nat.multinomial (Finset.Icc 1 L) lv : ℝ) *
          ∏ i ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (lv i) * ∫ y in Ioi r₀,
            slotObservationProb r₀ D μ T L i y ^ (lv i) * (∑ j : Fin M, const.levels j ^ (lv i) *
              Real.exp (-const.levels j * slotObservationProb r₀ D μ T L i y)) *
              tcpConditionalDistancePdf σ x y) * x ^ 2)) (Ioi (2 * r₀)) := fun x hx ↦ by
    dsimp only; rw [iteratedDeriv_interExpIntegrand_eq const μ hσ hr₀ hD hT L hl one_pos
      (Set.mem_Ioi.1 hx)]
    simp only [tcpSlotDerivInt, neg_one_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_neg]; ring

/-- Unconditional `IteratedDifferentiableAt ℝ k` of 3D TCP `interClusterInterferenceLaplace`. -/
theorem iteratedDifferentiableAt_interClusterInterferenceLaplace_tcp {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (lamP : ℝ) (L k : ℕ) :
    IteratedDifferentiableAt ℝ k (fun s : ℝ ↦
      interClusterInterferenceLaplace const (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 :=
  (Real.contDiff_exp.contDiffAt.comp 1 (contDiffAt_interClusterLaplaceExponent_tcp const
    hσ hr₀ hD hT lamP L k)).iteratedDifferentiableAt

/-- **Unconditional 3D TCP Eq. (24)**: general trinomial Leibniz expansion wired
directly to 3D TCP `intraClusterInterferenceLaplace` and `interClusterInterferenceLaplace`. -/
theorem iteratedDeriv_exp_mul_totalInterferenceLaplace_tcp {M : ℕ}
    (const : ModulationConstellation M) {σ r₀ D μ T : ℝ}
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hD : 0 < D) (hT : 0 < T) (lamP : ℝ) (L k : ℕ) (c : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Real.exp (-s * c) *
        totalInterferenceLaplace const (tcpOriginDistancePdf σ)
          (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 =
      Real.exp (-c) * ∑ p ∈ Finset.antidiagonal k, ∑ q ∈ Finset.antidiagonal p.2,
        ((k.factorial : ℝ) / ((p.1.factorial : ℝ) * (q.1.factorial : ℝ) * (q.2.factorial : ℝ))) *
          (-c) ^ p.1 * iteratedDeriv q.1 (fun s : ℝ ↦
            intraClusterInterferenceLaplace const (tcpOriginDistancePdf σ) r₀ D μ T L s) 1 *
          iteratedDeriv q.2 (fun s : ℝ ↦ interClusterInterferenceLaplace const
            (tcpConditionalDistancePdf σ) lamP r₀ D μ T L s) 1 :=
  iteratedDeriv_exp_mul_laplace_eq_sum
    (iteratedDifferentiableAt_intraClusterInterferenceLaplace_tcp const hσ hr₀ hD hT L k)
    (iteratedDifferentiableAt_interClusterInterferenceLaplace_tcp const hσ hr₀ hD hT lamP L k)

end Papers.arxiv_2208_14213

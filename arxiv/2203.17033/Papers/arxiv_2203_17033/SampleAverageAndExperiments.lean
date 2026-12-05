module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongkuk Jeong, Gianpiero Canessa, Erik
   Flores-García, Tarun Kumar Agrawal, Magnus Wiktorsson, "An optimization model with stochastic
   variables for flexible production logistics planning", arXiv:2203.17033,
   https://arxiv.org/abs/2203.17033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.TaylorBounds
public import Papers.arxiv_2203_17033.StochasticModel
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sample Average Approximation (`SAA`) and Truncated-Normal Travel-Time Model

Formalization of the Sample Average Approximation (`SAA`) chance-constrained formulation from the
end of Section 4.2 (line 209 of `main.tex`, `arXiv:2203.17033v1`)
and the truncated-normal travel-time uncertainty model from Section 5 (`Experimental results`,
lines 211–245) by Jeong, Canessa, Flores-García, Agrawal, and Wiktorsson.

## Mathematical overview

1. **Sample Average Approximation (`SAA`) of `SPM(d)` (Section 4.2, line 209)**:
   - Uniform sample weights `saaUniformWeights m = fun _ : Fin m ↦ (m : ℝ)⁻¹` (repairing the print
     typo `p_ω = 1 / \hat{Ω}` to `1 / |\hat{Ω}|`, with `saaUniformWeights_sum` for `0 < m`).
   - Sampled `SPM` feasibility `IsSAASPMFeasible`, optimal value `saaSpmOptVal`, optimality
     `IsSAASPMOptimal`, finite attainment `exists_isSAASPMOptimal_of_nonempty`, and bridge from
     `scenarioProbMeasure (saaUniformWeights m)` on `Fin m` to
     `TauCeti.Probability.empiricalFiniteMeasure` and `ChanceConstrained.IsSampleJCCFeasible`
     (`saa_exists_wz_iff_empirical_cc`, `saa_exists_wz_iff_isSampleJCCFeasible`).
   - Finite-sample Hoeffding concentration guarantees (Kleywegt–Shapiro–Homem-de-Mello 2002;
     Luedtke–Ahmed 2008; Pagnoncelli–Ahmed–Shapiro 2009): canonical earliest-arrival recourse
     schedule `canonicalRecourse` via `2 * n + 2` Bellman–Ford relaxation steps (exact feasibility
     characterization `isDMTimingFeasible_canonicalRecourse_iff` and `IsCCPDPTWFeasible`
     equivalence `isCCPDPTWFeasible_canonicalRecourse_iff`), together with single-route and
     callback-free uniform fleet-wide SAA feasibility tail bounds across arbitrary Big-$M$
     parameters `(M₁, M₂, M₃, M₄, M₅)` (`saa_static_route_violation_prob_le`,
     `saa_uniform_feasibility_prob_le` with factor `2 ^ (card K * (2 * n + 2) ^ 2)`).
2. **Truncated-Normal Travel-Time Model and Experimental Kinematics (Section 5, lines 211–245)**:
   - Deterministic travel-time formula `detTravelTime c v e = c e / v` (`d_e = c_e / v`, line 212)
     with positivity, linearity, and speed-scaling properties (`0 < v` guarding division).
   - Clipped (rectified) normal travel-time law `clippedNormalLaw μ v d_e = (gaussianReal μ v).map
     (fun u ↦ max u 0 * d_e)` (`\tilde{d}_e \sim \max\{N(1, 0.25), 0\} d_e`, line 214) and
     conditional positive-part truncated normal law `posTruncatedNormalLaw μ v d_e` (conditioning
     on `{u | 0 ≤ u}`, line 214 "however those results where discarded").
   - Exact negative-draw probability under `N(1, 0.25)`:
     `(gaussianReal 1 (1 / 4)).real (Set.Iio 0) = gaussianQ 2`, together with certified enclosure
     `22 / 1000 < gaussianQ 2 < 23 / 1000` (`≈ 2.275%`, showing the paper's prose "< 2%" is a
     slight rounding understatement of `Φ(-2) ≈ 2.275%`).
   - Exact closed-form expectations of both `max(u, 0) * d_e` (`integral_max_zero_gaussianReal`,
     strictly exceeding `d_e` whenever `0 < d_e`: `integral_clippedNormal_gt_self`) and the
     discarded positive-truncated normal variable (`integral_posTruncatedNormal_gt_self`), showing
     that both interpretations of line 214 have expectation strictly larger than `d_e` when
     `d_e > 0`, whereas exact mean preservation `𝔼[\tilde{d}_e] = d_e` holds for symmetric two-sided
     truncation on `[0, 2]` (`integral_symmTruncatedNormal_eq_self`).
   - Verification of the Section 5 5-MHE, 6-task (`n = 6`, `2n + 2 = 14`, source `0`, terminal `13`)
     experimental routing tables (`Table 1` deterministic routes and `Table 2` `α = 0` stochastic
     routes): both route families satisfy `IsDMRoutingFeasible` and `HasValidDepotArcs` while
     differing in task assignment (`table1Chains ≠ table2Chains`).

## Main declarations

- **SAA formulation & bridges**: `Papers.arxiv_2203_17033.saaUniformWeights`,
  `Papers.arxiv_2203_17033.IsSAASPMFeasible`,
  `Papers.arxiv_2203_17033.saaSpmOptVal`,
  `Papers.arxiv_2203_17033.IsSAASPMOptimal`,
  `Papers.arxiv_2203_17033.exists_isSAASPMOptimal_of_nonempty`,
  `Papers.arxiv_2203_17033.scenarioProbMeasure_saaUniformWeights_real_eq`,
  `Papers.arxiv_2203_17033.saa_exists_wz_iff_empirical_cc`,
  `Papers.arxiv_2203_17033.saa_exists_wz_iff_isSampleJCCFeasible`.
- **Canonical recourse & SAA Hoeffding concentration**:
  `Papers.arxiv_2203_17033.canonicalRecourse`,
  `Papers.arxiv_2203_17033.measurable_canonicalRecourse`,
  `Papers.arxiv_2203_17033.isDMTimingFeasible_canonicalRecourse_iff`,
  `Papers.arxiv_2203_17033.isCCPDPTWFeasible_canonicalRecourse_iff`,
  `Papers.arxiv_2203_17033.iid_sample_violation_upper_tail`,
  `Papers.arxiv_2203_17033.saa_static_route_violation_prob_le`,
  `Papers.arxiv_2203_17033.saa_uniform_feasibility_prob_le`.
- **Section 5 travel-time laws & exact Gaussian identities**:
  `Papers.arxiv_2203_17033.detTravelTime`,
  `Papers.arxiv_2203_17033.clippedNormalLaw`,
  `Papers.arxiv_2203_17033.posTruncatedNormalLaw`,
  `Papers.arxiv_2203_17033.symmTruncatedNormalLaw`,
  `Papers.arxiv_2203_17033.gaussianReal_one_quarter_neg_prob_eq_gaussianQ_two`,
  `Papers.arxiv_2203_17033.gaussianQ_two_enclosure`,
  `Papers.arxiv_2203_17033.not_gaussianReal_one_quarter_neg_prob_lt_two_percent`,
  `Papers.arxiv_2203_17033.integral_max_zero_gaussianReal`,
  `Papers.arxiv_2203_17033.integral_clippedNormal_eq`,
  `Papers.arxiv_2203_17033.integral_clippedNormal_gt_self`,
  `Papers.arxiv_2203_17033.integral_posTruncatedNormal_eq`,
  `Papers.arxiv_2203_17033.integral_posTruncatedNormal_gt_self`,
  `Papers.arxiv_2203_17033.integral_symmTruncatedNormal_eq_self`.
- **Section 5 Table 1 & Table 2 route verification**:
  `Papers.arxiv_2203_17033.table1Chains`,
  `Papers.arxiv_2203_17033.table2Chains`,
  `Papers.arxiv_2203_17033.isDMRoutingFeasible_table1Chains`,
  `Papers.arxiv_2203_17033.isDMRoutingFeasible_table2Chains`,
  `Papers.arxiv_2203_17033.table1_and_table2_routing_properties`.
- **Source-discrepancy counterexamples**:
  `Papers.arxiv_2203_17033.not_literal_c2_table1Chains`,
  `Papers.arxiv_2203_17033.not_exists_binary_literal_c4`,
  `Papers.arxiv_2203_17033.exists_literal_lower_window_violation`.

## Source correspondence

Corresponds to Section 4.2 (line 209) and Section 5 (lines 211–245, Table 1 and Table 2) of
`main.tex` (`arXiv:2203.17033v1`).
-/

@[expose] public section

namespace Papers.arxiv_2203_17033

open Filter MeasureTheory Optimization ProbabilityTheory Real
open scoped ENNReal NNReal Topology

/-! ### Sample Average Approximation (`SAA`) of `SPM(d)` and Hoeffding bounds -/

section SAA

/-- Uniform SAA scenario weights `1 / m` on `Fin m` (`0` when `m = 0`), repairing the notation
`1 / \hat{Ω}` on line 209 to `1 / |\hat{Ω}|`. -/
noncomputable def saaUniformWeights (m : ℕ) : Fin m → ℝ :=
  fun _ ↦ (m : ℝ)⁻¹

lemma saaUniformWeights_def (m : ℕ) : saaUniformWeights m = fun _ : Fin m ↦ (m : ℝ)⁻¹ := rfl

@[simp, grind =] lemma saaUniformWeights_apply (m : ℕ) (s : Fin m) :
    saaUniformWeights m s = (m : ℝ)⁻¹ := rfl

/-- Every uniform SAA weight is nonnegative. -/
theorem saaUniformWeights_nonneg (m : ℕ) (s : Fin m) : 0 ≤ saaUniformWeights m s :=
  inv_nonneg.mpr (Nat.cast_nonneg m)

/-- For `0 < m`, every uniform SAA weight is strictly positive. -/
theorem saaUniformWeights_pos {m : ℕ} (hm : 0 < m) (s : Fin m) : 0 < saaUniformWeights m s :=
  inv_pos.mpr (Nat.cast_pos.mpr hm)

/-- For `0 < m`, the uniform SAA weights on `Fin m` sum to `1`. -/
theorem saaUniformWeights_sum {m : ℕ} (hm : 0 < m) :
    ∑ s : Fin m, saaUniformWeights m s = 1 := by
  simp only [saaUniformWeights_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')

/-- Bridge from `scenarioProbMeasure (saaUniformWeights m)` on `Fin m` to
`TauCeti.Probability.empiricalFiniteMeasure` along a sample `ξ : Fin m → Ω`. -/
theorem scenarioProbMeasure_saaUniformWeights_real_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (ξ : Fin m → Ω) {E : Set Ω} (hE : MeasurableSet E) :
    (scenarioProbMeasure (saaUniformWeights m)).real {s : Fin m | ξ s ∈ E} =
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ω).real E := by
  classical
  rw [scenarioProbMeasure_real_eq_sum (saaUniformWeights_nonneg m), Measure.real,
    TauCeti.Probability.empiricalFiniteMeasure_apply hE, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun s _ ↦ by by_cases hs : ξ s ∈ E <;> simp [hs]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : ξ s ∈ E <;> simp [hs]

section SAAModel

variable {n m : ℕ} {K Ω : Type*} [Fintype K]

/-- Sample Average Approximation (`SAA`) feasibility for `SPM(d)` along an `m`-scenario sample
`ξ : Fin m → Ω` with uniform weights `1 / m` (line 209). -/
def IsSAASPMFeasible (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Fin m → ℝ) (z : Fin m → ℝ) : Prop :=
  IsSPMFeasible (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α x w z

lemma isSAASPMFeasible_def (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Fin m → ℝ) (z : Fin m → ℝ) :
    IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z =
      IsSPMFeasible (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α x w z := rfl

@[simp, grind =] lemma isSAASPMFeasible_iff
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {ξ : Fin m → Ω}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Fin m → ℝ} {z : Fin m → ℝ} :
    IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z ↔
      IsSPMFeasible (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α x w z :=
  Iff.rfl

/-- Optimal objective value of the `m`-sample SAA `SPM` problem. -/
noncomputable def saaSpmOptVal (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ) : ℝ :=
  spmOptVal f (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α

lemma saaSpmOptVal_def (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ) :
    saaSpmOptVal f dTil ξ a b M₁ M₂ M₃ M₄ M₅ α =
      spmOptVal f (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α := rfl

@[simp, grind =] lemma saaSpmOptVal_apply (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ) :
    saaSpmOptVal f dTil ξ a b M₁ M₂ M₃ M₄ M₅ α =
      spmOptVal f (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α := rfl

/-- Optimality of `(x, w, z)` for the `m`-sample SAA `SPM` problem. -/
def IsSAASPMOptimal (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Fin m → ℝ) (z : Fin m → ℝ) : Prop :=
  IsSPMOptimal f (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α x w z

lemma isSAASPMOptimal_def (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ξ : Fin m → Ω)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ M₂ M₃ M₄ M₅ α : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Fin m → ℝ) (z : Fin m → ℝ) :
    IsSAASPMOptimal f dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z =
      IsSPMOptimal f (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α x w z := rfl

@[simp, grind =] lemma isSAASPMOptimal_iff
    {f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ}
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {ξ : Fin m → Ω}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {w : K → Fin (2 * n + 2) → Fin m → ℝ} {z : Fin m → ℝ} :
    IsSAASPMOptimal f dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z ↔
      IsSPMOptimal f (fun s ↦ dTil (ξ s)) (saaUniformWeights m) a b M₁ M₂ M₃ M₄ M₅ α x w z :=
  Iff.rfl

/-- Finite attainment of `saaSpmOptVal` whenever the SAA `SPM` problem is feasible. -/
theorem exists_isSAASPMOptimal_of_nonempty
    (f : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → ℝ)
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {ξ : Fin m → Ω}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    (hne : {x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ |
      ∃ w z, IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z}.Nonempty) :
    ∃ x w z, IsSAASPMOptimal f dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z ∧
      f x = saaSpmOptVal f dTil ξ a b M₁ M₂ M₃ M₄ M₅ α :=
  exists_isSPMOptimal_of_nonempty f (fun s ↦ dTil (ξ s)) (saaUniformWeights m)
    a b M₁ M₂ M₃ M₄ M₅ α hne

/-- Exact equivalence between SAA `SPM` feasibility on `Fin m` (`0 < m`) and chance-constrained
PDPTW feasibility on `Fin m` under `scenarioProbMeasure (saaUniformWeights m)`. -/
theorem saa_exists_wz_iff_empirical_cc (hm : 0 < m)
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {ξ : Fin m → Ω}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    (hM₂ : ∀ s : Fin m, ∀ i ∈ serviceNodes n, ∀ j, dTil (ξ s) i j - min M₁ 0 ≤ M₂)
    (hM₃ : ∀ (s : Fin m) (i : Fin n), dTil (ξ s) (pickupIdx i) (deliveryIdx i) ≤ M₃)
    (hM₄ : ∀ i, -b i ≤ M₄) (hM₅ : ∀ i, a i ≤ M₅)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    (∃ w z, IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z) ↔
      ∃ w : K → Fin (2 * n + 2) → Fin m → ℝ,
        IsCCPDPTWFeasible (scenarioProbMeasure (saaUniformWeights m))
          (fun s ↦ dTil (ξ s)) a b M₁ α x w :=
  exists_wz_isSPMFeasible_iff_exists_isCCPDPTWFeasible (saaUniformWeights_nonneg m)
    (saaUniformWeights_sum hm) hM₂ hM₃ hM₄ hM₅ x

/-- Bridge from SAA `SPM` feasibility on `Fin m` (`0 < m`) to
`ChanceConstrained.IsSampleJCCFeasible` over the sample `id : Fin m → Fin m`. -/
theorem saa_exists_wz_iff_isSampleJCCFeasible (hm : 0 < m)
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ} {ξ : Fin m → Ω}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α : ℝ}
    (hM₂ : ∀ s : Fin m, ∀ i ∈ serviceNodes n, ∀ j, dTil (ξ s) i j - min M₁ 0 ≤ M₂)
    (hM₃ : ∀ (s : Fin m) (i : Fin n), dTil (ξ s) (pickupIdx i) (deliveryIdx i) ≤ M₃)
    (hM₄ : ∀ i, -b i ≤ M₄) (hM₅ : ∀ i, a i ≤ M₅)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    (∃ w z, IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z) ↔
      IsDMRoutingFeasible x ∧
        ∃ w : K → Fin (2 * n + 2) → Fin m → ℝ,
          ChanceConstrained.IsSampleJCCFeasible
            (ccConstraintRes (fun s ↦ dTil (ξ s)) a b M₁) (id : Fin m → Fin m) α (x, w) := by
  rw [saa_exists_wz_iff_empirical_cc hm hM₂ hM₃ hM₄ hM₅ x]
  constructor
  · rintro ⟨w, hx, hmE, hprob⟩
    refine ⟨hx, w, ?_⟩
    rw [ChanceConstrained.isSampleJCCFeasible_iff,
      ← ChanceConstrained.empiricalFiniteMeasure_real_jointSatisfiedEvent_eq_sampleJCCRate _ _ _
        (Set.Finite.measurableSet (Set.toFinite _)),
      jointSatisfiedEvent_ccConstraintRes_eq]
    have heq := scenarioProbMeasure_saaUniformWeights_real_eq (id : Fin m → Fin m) hmE
    have hset : {s : Fin m | id s ∈ ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x w} =
        ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x w := rfl
    rw [hset] at heq
    exact hprob.trans_eq heq
  · rintro ⟨hx, w, hsample⟩
    have hmE : MeasurableSet (ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x w) :=
      Set.Finite.measurableSet (Set.toFinite _)
    refine ⟨w, hx, hmE, ?_⟩
    have heq := scenarioProbMeasure_saaUniformWeights_real_eq (id : Fin m → Fin m) hmE
    have hset : {s : Fin m | id s ∈ ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x w} =
        ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x w := rfl
    rw [hset] at heq
    rw [ChanceConstrained.isSampleJCCFeasible_iff,
      ← ChanceConstrained.empiricalFiniteMeasure_real_jointSatisfiedEvent_eq_sampleJCCRate _ _ _
        (Set.Finite.measurableSet (Set.toFinite _)),
      jointSatisfiedEvent_ccConstraintRes_eq] at hsample
    exact hsample.trans_eq heq.symm

end SAAModel

section SAAConcentration

/-- Hoeffding concentration bound on the probability that an `m`-sample empirical violation rate
is at most `α` while the true violation probability `ℙ₀.real Eᶜ` is at least `γ > α`
(Luedtke–Ahmed 2008, Theorem 1). -/
theorem iid_sample_violation_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (ℙ₀ : Measure Ω) [IsProbabilityMeasure ℙ₀] {m : ℕ} (hm : 0 < m)
    {E : Set Ω} (hE : MeasurableSet E) {α γ : ℝ} (hsum : α < γ) :
    (Measure.pi fun _ : Fin m ↦ ℙ₀).real
      {ξ : Fin m → Ω | (m : ℝ)⁻¹ * ∑ s : Fin m, Eᶜ.indicator (1 : Ω → ℝ) (ξ s) ≤ α ∧
        γ ≤ ℙ₀.real Eᶜ} ≤ Real.exp (-2 * (m : ℝ) * (γ - α) ^ 2) := by
  by_cases hγ : γ ≤ ℙ₀.real Eᶜ
  · set p : ℝ := ℙ₀.real Eᶜ
    let μ := Measure.pi fun _ : Fin m ↦ ℙ₀
    let Y : Fin m → (Fin m → Ω) → ℝ := fun s ξ ↦ p - Eᶜ.indicator (1 : Ω → ℝ) (ξ s)
    have hindep : iIndepFun Y μ :=
      iIndepFun_pi (μ := fun _ : Fin m ↦ ℙ₀)
        (X := fun _ (ω : Ω) ↦ p - Eᶜ.indicator (1 : Ω → ℝ) ω)
        (fun _ ↦ (measurable_const.sub (measurable_const.indicator hE.compl)).aemeasurable)
    have hsubG : ∀ s ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Y s) (1 / 4) μ := by
      intro s _
      have hmInd : Measurable (fun ξ : Fin m → Ω ↦ Eᶜ.indicator (1 : Ω → ℝ) (ξ s)) :=
        (measurable_const.indicator hE.compl).comp (measurable_pi_apply s)
      have hmY : Measurable (Y s) := measurable_const.sub hmInd
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ ℙ₀) s
      have hintInd : Integrable (fun ξ : Fin m → Ω ↦ Eᶜ.indicator (1 : Ω → ℝ) (ξ s)) μ :=
        Integrable.of_bound hmInd.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ by
          by_cases h : ξ s ∈ Eᶜ <;> simp [h])
      have hintY : ∫ ξ, Y s ξ ∂μ = 0 := by
        have hcomp : ∫ ξ, Eᶜ.indicator (1 : Ω → ℝ) (ξ s) ∂μ =
            ∫ ω, Eᶜ.indicator (1 : Ω → ℝ) ω ∂ℙ₀ := by
          rw [← hmp.map_eq, integral_map (measurable_pi_apply s).aemeasurable
            (measurable_const.indicator hE.compl).aestronglyMeasurable]
        dsimp only [Y]
        rw [integral_sub (integrable_const p) hintInd,
          integral_const, probReal_univ, one_smul, hcomp, integral_indicator_one hE.compl]
        exact sub_self p
      have h1 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ)
        (a := p - 1) (b := p) hmY.aemeasurable
        (Filter.Eventually.of_forall fun ξ ↦ by
          dsimp only [Y]; by_cases h : ξ s ∈ Eᶜ <;> simp [h])
        hintY
      have hnorm : ((‖p - (p - 1)‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
        ext; simp; norm_num
      rwa [hnorm] at h1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hε : 0 ≤ (m : ℝ) * (γ - α) := mul_nonneg hm_pos.le (sub_nonneg.mpr hsum.le)
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hε
    have hsub_set :
        {ξ : Fin m → Ω | (m : ℝ)⁻¹ * ∑ s : Fin m, Eᶜ.indicator (1 : Ω → ℝ) (ξ s) ≤ α ∧ γ ≤ p} ⊆
          {ξ : Fin m → Ω | (m : ℝ) * (γ - α) ≤ ∑ s : Fin m, Y s ξ} := by
      rintro ξ ⟨hle, _⟩
      change (m : ℝ) * (γ - α) ≤ ∑ s : Fin m, (p - Eᶜ.indicator (1 : Ω → ℝ) (ξ s))
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hle hm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      nlinarith
    refine (measureReal_mono hsub_set).trans (hhoeff.trans_eq ?_)
    congr 1
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast
    field_simp [hm_pos.ne']
    ring
  · have hempty : {ξ : Fin m → Ω |
        (m : ℝ)⁻¹ * ∑ s : Fin m, Eᶜ.indicator (1 : Ω → ℝ) (ξ s) ≤ α ∧ γ ≤ ℙ₀.real Eᶜ} = ∅ := by
      ext ξ; simp [hγ]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le

/-- Single-route SAA chance-constraint reliability bound: for any fixed `(x, w)` whose timing event
`ccTimingEvent dTil a b M₁ x w` is measurable and has true violation probability at least `γ > α`,
the probability over `m` i.i.d. scenarios that `(x, w)` appears SAA-chance-feasible at level `α` is
at most `exp (-2 * m * (γ - α) ^ 2)`. -/
theorem saa_static_route_violation_prob_le {n m : ℕ} {K Ω : Type*} [Fintype K]
    [MeasurableSpace Ω] (ℙ₀ : Measure Ω) [IsProbabilityMeasure ℙ₀] (hm : 0 < m)
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    {a b : Fin (2 * n + 2) → ℝ} {M₁ α γ : ℝ} (hsum : α < γ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (w : K → Fin (2 * n + 2) → Ω → ℝ)
    (hmE : MeasurableSet (ccTimingEvent dTil a b M₁ x w)) :
    (Measure.pi fun _ : Fin m ↦ ℙ₀).real
      {ξ : Fin m → Ω |
        IsCCPDPTWFeasible (scenarioProbMeasure (saaUniformWeights m))
          (fun s ↦ dTil (ξ s)) a b M₁ α x (fun k i s ↦ w k i (ξ s)) ∧
        ¬ IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x w} ≤
      Real.exp (-2 * (m : ℝ) * (γ - α) ^ 2) := by
  let E := ccTimingEvent dTil a b M₁ x w
  have hsub :
      {ξ : Fin m → Ω |
        IsCCPDPTWFeasible (scenarioProbMeasure (saaUniformWeights m))
          (fun s ↦ dTil (ξ s)) a b M₁ α x (fun k i s ↦ w k i (ξ s)) ∧
        ¬ IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x w} ⊆
      {ξ : Fin m → Ω | (m : ℝ)⁻¹ * ∑ s : Fin m, Eᶜ.indicator (1 : Ω → ℝ) (ξ s) ≤ α ∧
        γ ≤ ℙ₀.real Eᶜ} := by
    rintro ξ ⟨⟨hx, hmS, hcc⟩, hnot⟩
    have hnprob : ¬ 1 - γ ≤ ℙ₀.real E := fun hle ↦ hnot ⟨hx, hmE, hle⟩
    have hγ_le : γ ≤ ℙ₀.real Eᶜ := by
      have hc := measureReal_compl (μ := ℙ₀) hmE
      rw [probReal_univ] at hc
      linarith
    have hprob_S : IsProbabilityMeasure (scenarioProbMeasure (saaUniformWeights m)) :=
      isProbabilityMeasure_scenarioProbMeasure (saaUniformWeights_nonneg m)
        (saaUniformWeights_sum hm)
    have hcompl_S :
        (scenarioProbMeasure (saaUniformWeights m)).real
          (ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x (fun k i s ↦ w k i (ξ s)))ᶜ ≤ α := by
      have hc := measureReal_compl (μ := scenarioProbMeasure (saaUniformWeights m)) hmS
      rw [probReal_univ] at hc
      linarith
    have heq_compl :
        (scenarioProbMeasure (saaUniformWeights m)).real
          (ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x (fun k i s ↦ w k i (ξ s)))ᶜ =
        (m : ℝ)⁻¹ * ∑ s : Fin m, Eᶜ.indicator (1 : Ω → ℝ) (ξ s) := by
      classical
      rw [scenarioProbMeasure_real_eq_sum (saaUniformWeights_nonneg m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmem_iff :
          s ∈ (ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x (fun k i s ↦ w k i (ξ s)))ᶜ ↔
            ξ s ∉ E := Iff.rfl
      by_cases hs : ξ s ∈ E
      · have hnotS :
            s ∉ (ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x (fun k i s ↦ w k i (ξ s)))ᶜ :=
          fun hc ↦ (hmem_iff.mp hc) hs
        simp [hs, hnotS]
      · have hinS :
            s ∈ (ccTimingEvent (fun s ↦ dTil (ξ s)) a b M₁ x (fun k i s ↦ w k i (ξ s)))ᶜ :=
          hmem_iff.mpr hs
        simp [hs, hinS]
    exact ⟨heq_compl ▸ hcompl_S, hγ_le⟩
  exact (measureReal_mono hsub).trans (iid_sample_violation_upper_tail ℙ₀ hm hmE hsum)

private lemma measurable_fold_max {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {b : Ω → ℝ} (hb : Measurable b) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.fold max (b ω) (fun a ↦ f a ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hb
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hEq : (fun ω ↦ (insert a s).fold max (b ω) (fun x ↦ f x ω)) =
        fun ω ↦ max (f a ω) (s.fold max (b ω) (fun x ↦ f x ω)) := by
      ext ω; exact Finset.fold_insert ha
    rw [hEq]
    exact hfa.max hfs

/-- Canonical earliest-arrival recourse schedule evaluating `canonicalVehicleTiming` for each
vehicle `k : K`, node `v : Fin (2 * n + 2)`, and scenario `ω : Ω`. -/
noncomputable def canonicalRecourse {n : ℕ} {K Ω : Type*}
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (k : K) (v : Fin (2 * n + 2)) (ω : Ω) : ℝ :=
  canonicalVehicleTiming (dTil ω) a M₁ (x k) v

lemma canonicalRecourse_def {n : ℕ} {K Ω : Type*}
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (k : K) (v : Fin (2 * n + 2)) (ω : Ω) :
    canonicalRecourse dTil a M₁ x k v ω = canonicalVehicleTiming (dTil ω) a M₁ (x k) v := rfl

/-- Measurability of `canonicalRecourse` whenever `dTil` is entrywise measurable. -/
theorem measurable_canonicalRecourse {n : ℕ} {K Ω : Type*} [MeasurableSpace Ω]
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (hd : ∀ u v, Measurable (fun ω ↦ dTil ω u v))
    (a : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (k : K) (v : Fin (2 * n + 2)) :
    Measurable (fun ω ↦ canonicalRecourse dTil a M₁ x k v ω) := by
  have hEq0 : (fun ω ↦ canonicalRecourse dTil a M₁ x k v ω) =
      fun ω ↦ (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[2 * n + 2]
        (fun u ↦ max 0 (a u)) v :=
    funext fun ω ↦ canonicalVehicleTiming_def (dTil ω) a M₁ (x k) v
  rw [hEq0]
  suffices ∀ (t : ℕ) (v : Fin (2 * n + 2)),
      Measurable (fun ω ↦ (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
        (fun u ↦ max 0 (a u)) v) from this (2 * n + 2) v
  intro t
  induction t with
  | zero => intro _; exact measurable_const
  | succ t ih =>
    intro v
    have hEq : (fun ω ↦ (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t + 1]
          (fun u ↦ max 0 (a u)) v) =
        fun ω ↦ Finset.univ.fold max
          ((diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t] (fun u ↦ max 0 (a u)) v)
          (fun u ↦ match vehicleEdgeWeight (dTil ω) M₁ (x k) u v with
            | none => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
                (fun u ↦ max 0 (a u)) v
            | some c => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
                (fun u ↦ max 0 (a u)) u + c) := by
      ext ω; rw [Function.iterate_succ_apply', diffStep_def]; rfl
    rw [hEq]
    refine measurable_fold_max Finset.univ (ih v) fun u _ ↦ ?_
    have hEdge : ∀ ω, vehicleEdgeWeight (dTil ω) M₁ (x k) u v =
        @ite _ (u ∈ serviceNodes n) (Classical.propDecidable _)
          (@ite _ (∃ i : Fin n, u = pickupIdx i ∧ v = deliveryIdx i) (Classical.propDecidable _)
            (some (max (dTil ω u v - M₁ * (1 - x k u v)) (dTil ω u v)))
            (some (dTil ω u v - M₁ * (1 - x k u v))))
          none := fun ω ↦ vehicleEdgeWeight_def (dTil ω) M₁ (x k) u v
    by_cases hu : u ∈ serviceNodes n
    · by_cases hp : ∃ i : Fin n, u = pickupIdx i ∧ v = deliveryIdx i
      · have hm : (fun ω ↦ match vehicleEdgeWeight (dTil ω) M₁ (x k) u v with
            | none => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t] (fun u ↦ max 0 (a u)) v
            | some c => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
                (fun u ↦ max 0 (a u)) u + c) =
            fun ω ↦ (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t] (fun u ↦ max 0 (a u)) u +
              max (dTil ω u v - M₁ * (1 - x k u v)) (dTil ω u v) := by
          ext ω; rw [hEdge ω]; simp [hu, hp]
        rw [hm]; exact (ih u).add (((hd u v).sub measurable_const).max (hd u v))
      · have hm : (fun ω ↦ match vehicleEdgeWeight (dTil ω) M₁ (x k) u v with
            | none => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t] (fun u ↦ max 0 (a u)) v
            | some c => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
                (fun u ↦ max 0 (a u)) u + c) =
            fun ω ↦ (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t] (fun u ↦ max 0 (a u)) u +
              (dTil ω u v - M₁ * (1 - x k u v)) := by
          ext ω; rw [hEdge ω]; simp [hu, hp]
        rw [hm]; exact (ih u).add ((hd u v).sub measurable_const)
    · have hm : (fun ω ↦ match vehicleEdgeWeight (dTil ω) M₁ (x k) u v with
          | none => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t] (fun u ↦ max 0 (a u)) v
          | some c => (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
              (fun u ↦ max 0 (a u)) u + c) =
          fun ω ↦ (diffStep (vehicleEdgeWeight (dTil ω) M₁ (x k)))^[t]
            (fun u ↦ max 0 (a u)) v := by
        ext ω; rw [hEdge ω]; simp [hu]
      rw [hm]; exact ih v

/-- Exact Bellman–Ford characterization of scenario timing feasibility: `canonicalRecourse` is
timing-feasible in scenario `ω` if and only if some timing vector `w` is feasible in scenario
`ω`. -/
theorem isDMTimingFeasible_canonicalRecourse_iff {n : ℕ} {K Ω : Type*}
    (dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ)
    (a b : Fin (2 * n + 2) → ℝ) (M₁ : ℝ)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (ω : Ω) :
    IsDMTimingFeasible (dTil ω) a b M₁ x (fun k v ↦ canonicalRecourse dTil a M₁ x k v ω) ↔
      ∃ w : K → Fin (2 * n + 2) → ℝ, IsDMTimingFeasible (dTil ω) a b M₁ x w :=
  isDMTimingFeasible_canonicalVehicleTiming_iff (dTil ω) a b M₁ x

/-- Under any finite measure `ℙ₀` and measurable `dTil`, a first-stage route `x` admits a
`γ`-chance-feasible recourse `w` if and only if `(x, canonicalRecourse dTil a M₁ x)` is
`γ`-chance-feasible. -/
theorem isCCPDPTWFeasible_canonicalRecourse_iff {n : ℕ} {K Ω : Type*} [Fintype K]
    [MeasurableSpace Ω] {ℙ₀ : Measure Ω} [IsFiniteMeasure ℙ₀]
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (hd : ∀ u v, Measurable (fun ω ↦ dTil ω u v))
    {a b : Fin (2 * n + 2) → ℝ} {M₁ γ : ℝ}
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :
    IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x (canonicalRecourse dTil a M₁ x) ↔
      ∃ w, IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x w := by
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨w, hx, _, hprob⟩ ↦ ?_⟩
  have hmC : MeasurableSet (ccTimingEvent dTil a b M₁ x (canonicalRecourse dTil a M₁ x)) :=
    measurableSet_ccTimingEvent x hd (measurable_canonicalRecourse hd a M₁ x)
  have hsub : ccTimingEvent dTil a b M₁ x w ⊆
      ccTimingEvent dTil a b M₁ x (canonicalRecourse dTil a M₁ x) := fun ω hω ↦
    (isDMTimingFeasible_canonicalRecourse_iff dTil a b M₁ x ω).mpr ⟨fun k v ↦ w k v ω, hω⟩
  exact ⟨hx, hmC, hprob.trans (measureReal_mono hsub (measure_ne_top ℙ₀ _))⟩

/-- Uniform fleet-wide two-stage SAA feasibility guarantee for `SPM(d)` across all binary routing
decisions `x` and arbitrary Big-$M$ constants `M₁..M₅` (Luedtke–Ahmed 2008, Theorem 2; line 209):
for entrywise measurable random travel times `dTil` and risk margin `α < γ`, the probability over
`m` i.i.d. scenarios (`0 < m`) that **some** first-stage route `x` admits `(w, z)` feasible for the
sampled `SPM(d)` problem at risk `α` while `x` admits **no** `γ`-chance-feasible recourse `w` under
the true law `ℙ₀` is at most `2 ^ (card K * (2 * n + 2) ^ 2) * exp (-2 * m * (γ - α) ^ 2)`. -/
theorem saa_uniform_feasibility_prob_le {n m : ℕ} {K Ω : Type*} [Fintype K]
    [MeasurableSpace Ω] (ℙ₀ : Measure Ω) [IsProbabilityMeasure ℙ₀] (hm : 0 < m)
    {dTil : Ω → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ}
    (hd : ∀ u v, Measurable (fun ω ↦ dTil ω u v))
    {a b : Fin (2 * n + 2) → ℝ} {M₁ M₂ M₃ M₄ M₅ α γ : ℝ} (hsum : α < γ) :
    (Measure.pi fun _ : Fin m ↦ ℙ₀).real
      {ξ : Fin m → Ω | ∃ x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ,
        (∃ w z, IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z) ∧
        ¬ ∃ w, IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x w} ≤
      (2 : ℝ) ^ (Fintype.card K * (2 * n + 2) ^ 2) *
        Real.exp (-2 * (m : ℝ) * (γ - α) ^ 2) := by
  classical
  let B : Finset (K → Fin (2 * n + 2) → Fin (2 * n + 2) → Bool) := Finset.univ
  let toRealRoute : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → Bool) →
      (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :=
    fun b k i j ↦ if b k i j then 1 else 0
  let R : Finset (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) :=
    (B.image toRealRoute).filter IsDMRoutingFeasible
  have hcardR : R.card ≤ 2 ^ (Fintype.card K * (2 * n + 2) ^ 2) := by
    calc R.card ≤ (B.image toRealRoute).card := Finset.card_filter_le _ _
      _ ≤ B.card := Finset.card_image_le
      _ = 2 ^ (Fintype.card K * (2 * n + 2) ^ 2) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_mul]
          congr 1; ring
  have hmemR : ∀ x, IsDMRoutingFeasible x → x ∈ R := fun x hx ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun k i j ↦ decide (x k i j = 1),
      Finset.mem_univ _, funext fun k ↦ funext fun i ↦ funext fun j ↦ ?_⟩, hx⟩
    dsimp only [toRealRoute]
    rcases hx.1 k i j with h0 | h1
    · simp [h0]
    · simp [h1]
  let badEvent : (K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) → Set (Fin m → Ω) := fun x ↦
    {ξ : Fin m → Ω |
      IsCCPDPTWFeasible (scenarioProbMeasure (saaUniformWeights m))
        (fun s ↦ dTil (ξ s)) a b M₁ α x
        (fun k i s ↦ canonicalRecourse dTil a M₁ x k i (ξ s)) ∧
      ¬ IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x (canonicalRecourse dTil a M₁ x)}
  have hsub :
      {ξ : Fin m → Ω | ∃ x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ,
        (∃ w z, IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z) ∧
        ¬ ∃ w, IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x w} ⊆
      ⋃ x ∈ R, badEvent x := by
    rintro ξ ⟨x, ⟨w, z, hsaa⟩, hnot⟩
    have hcc := hsaa.toCCPDPTWFeasible (saaUniformWeights_nonneg m) (saaUniformWeights_sum hm)
    have hprobS : IsProbabilityMeasure (scenarioProbMeasure (saaUniformWeights m)) :=
      isProbabilityMeasure_scenarioProbMeasure (saaUniformWeights_nonneg m)
        (saaUniformWeights_sum hm)
    have hsubS : ccTimingEvent (fun s : Fin m ↦ dTil (ξ s)) a b M₁ x w ⊆
        ccTimingEvent (fun s : Fin m ↦ dTil (ξ s)) a b M₁ x
          (fun k i s ↦ canonicalRecourse dTil a M₁ x k i (ξ s)) := fun s hs ↦
      (isDMTimingFeasible_canonicalRecourse_iff dTil a b M₁ x (ξ s)).mpr
        ⟨fun k v ↦ w k v s, hs⟩
    have hmCan : MeasurableSet (ccTimingEvent (fun s : Fin m ↦ dTil (ξ s)) a b M₁ x
        (fun k i s ↦ canonicalRecourse dTil a M₁ x k i (ξ s))) :=
      Set.Finite.measurableSet (Set.toFinite _)
    have hccCan : IsCCPDPTWFeasible (scenarioProbMeasure (saaUniformWeights m))
        (fun s ↦ dTil (ξ s)) a b M₁ α x
        (fun k i s ↦ canonicalRecourse dTil a M₁ x k i (ξ s)) :=
      ⟨hcc.1, hmCan, hcc.2.2.trans (measureReal_mono hsubS (measure_ne_top _ _))⟩
    exact Set.mem_biUnion (hmemR x hsaa.1) ⟨hccCan, fun hc ↦ hnot ⟨_, hc⟩⟩
  calc (Measure.pi fun _ : Fin m ↦ ℙ₀).real
        {ξ : Fin m → Ω | ∃ x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ,
          (∃ w z, IsSAASPMFeasible dTil ξ a b M₁ M₂ M₃ M₄ M₅ α x w z) ∧
          ¬ ∃ w, IsCCPDPTWFeasible ℙ₀ dTil a b M₁ γ x w}
      ≤ (Measure.pi fun _ : Fin m ↦ ℙ₀).real (⋃ x ∈ R, badEvent x) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ R, (Measure.pi fun _ : Fin m ↦ ℙ₀).real (badEvent x) :=
        measureReal_biUnion_finset_le R badEvent
    _ ≤ ∑ _x ∈ R, Real.exp (-2 * (m : ℝ) * (γ - α) ^ 2) :=
        Finset.sum_le_sum fun x _ ↦
          saa_static_route_violation_prob_le ℙ₀ hm hsum x (canonicalRecourse dTil a M₁ x)
            (measurableSet_ccTimingEvent x hd (measurable_canonicalRecourse hd a M₁ x))
    _ = (R.card : ℝ) * Real.exp (-2 * (m : ℝ) * (γ - α) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (Fintype.card K * (2 * n + 2) ^ 2) *
          Real.exp (-2 * (m : ℝ) * (γ - α) ^ 2) := by
        gcongr
        exact_mod_cast hcardR

end SAAConcentration

end SAA

/-! ### Section 5 truncated-normal travel-time model and experimental results -/

section TruncatedNormalAndExperiments

section Kinematics

/-- Deterministic travel-time function `d_e = c_e / v` from arc distances `c` and vehicle speed
`v` (Section 5, line 212; guard division with `0 < v`). -/
noncomputable def detTravelTime {E : Type*} (c : E → ℝ) (v : ℝ) (e : E) : ℝ :=
  c e / v

lemma detTravelTime_def {E : Type*} (c : E → ℝ) (v : ℝ) (e : E) :
    detTravelTime c v e = c e / v := rfl

@[simp, grind =] lemma detTravelTime_apply {E : Type*} (c : E → ℝ) (v : ℝ) (e : E) :
    detTravelTime c v e = c e / v := rfl

/-- Strict positivity of `detTravelTime c v e` when `0 < c e` and `0 < v`. -/
theorem detTravelTime_pos {E : Type*} {c : E → ℝ} {v : ℝ} {e : E}
    (hc : 0 < c e) (hv : 0 < v) : 0 < detTravelTime c v e :=
  div_pos hc hv

/-- Nonnegativity of `detTravelTime c v e` when `0 ≤ c e` and `0 < v`. -/
theorem detTravelTime_nonneg {E : Type*} {c : E → ℝ} {v : ℝ} {e : E}
    (hc : 0 ≤ c e) (hv : 0 < v) : 0 ≤ detTravelTime c v e :=
  div_nonneg hc hv.le

/-- Antitonicity of `detTravelTime` in vehicle speed `0 < v₁ ≤ v₂` for nonnegative distances. -/
theorem detTravelTime_antitone_speed {E : Type*} {c : E → ℝ} {v₁ v₂ : ℝ} {e : E}
    (hc : 0 ≤ c e) (hv₁ : 0 < v₁) (hle : v₁ ≤ v₂) :
    detTravelTime c v₂ e ≤ detTravelTime c v₁ e :=
  div_le_div_of_nonneg_left hc hv₁ hle

/-- At the Section 5 speed `v = 3 / 2` (`1.5` m/s), `detTravelTime c (3 / 2) e = (2 / 3) * c e`. -/
theorem detTravelTime_speed_one_point_five {E : Type*} (c : E → ℝ) (e : E) :
    detTravelTime c (3 / 2) e = (2 / 3) * c e := by
  rw [detTravelTime_apply]; ring

end Kinematics

section TruncatedNormal

/-- Clipped (rectified) normal travel-time law `(gaussianReal m v).map (fun u ↦ max u 0 * d_e)`,
modeling `\tilde{d}_e \sim \max\{N(m, v), 0\} d_e` (line 214 has `m = 1`, `v = 1 / 4`). -/
noncomputable def clippedNormalLaw (m : ℝ) (v : ℝ≥0) (de : ℝ) : Measure ℝ :=
  (gaussianReal m v).map (fun u : ℝ ↦ max u 0 * de)

lemma clippedNormalLaw_def (m : ℝ) (v : ℝ≥0) (de : ℝ) :
    clippedNormalLaw m v de = (gaussianReal m v).map (fun u : ℝ ↦ max u 0 * de) := rfl

/-- Conditional positive-part truncated normal travel-time law conditioning `gaussianReal m v` on
`Set.Ici 0` ("however those results where discarded", line 214) and scaling by `de`. -/
noncomputable def posTruncatedNormalLaw (m : ℝ) (v : ℝ≥0) (de : ℝ) : Measure ℝ :=
  (((gaussianReal m v).real (Set.Ici 0))⁻¹ |> ENNReal.ofReal) •
    ((gaussianReal m v).restrict (Set.Ici 0)).map (fun u : ℝ ↦ u * de)

lemma posTruncatedNormalLaw_def (m : ℝ) (v : ℝ≥0) (de : ℝ) :
    posTruncatedNormalLaw m v de =
      ENNReal.ofReal (((gaussianReal m v).real (Set.Ici 0))⁻¹) •
        ((gaussianReal m v).restrict (Set.Ici 0)).map (fun u : ℝ ↦ u * de) := rfl

/-- Symmetric two-sided `[0, 2 * m]`-truncated normal travel-time law around `m > 0`, modeling the
symmetric min/max truncation alluded to on line 214 ("adjusting the min and max parameter"). -/
noncomputable def symmTruncatedNormalLaw (m : ℝ) (v : ℝ≥0) (de : ℝ) : Measure ℝ :=
  ENNReal.ofReal (((gaussianReal m v).real (Set.Icc 0 (2 * m)))⁻¹) •
    ((gaussianReal m v).restrict (Set.Icc 0 (2 * m))).map (fun u : ℝ ↦ u * de)

lemma symmTruncatedNormalLaw_def (m : ℝ) (v : ℝ≥0) (de : ℝ) :
    symmTruncatedNormalLaw m v de =
      ENNReal.ofReal (((gaussianReal m v).real (Set.Icc 0 (2 * m)))⁻¹) •
        ((gaussianReal m v).restrict (Set.Icc 0 (2 * m))).map (fun u : ℝ ↦ u * de) := rfl

/-- Exact probability of a negative multiplier draw under `N(1, 0.25)` (`v = 1 / 4`, `σ = 1 / 2`):
`(gaussianReal 1 (1 / 4)).real (Set.Iio 0) = gaussianQ 2`. -/
theorem gaussianReal_one_quarter_neg_prob_eq_gaussianQ_two :
    (gaussianReal 1 (1 / 4)).real (Set.Iio 0) = gaussianQ 2 := by
  have hmap : ((gaussianReal 0 1).map (fun z : ℝ ↦ (1 / 2 : ℝ) * z)).map (fun y : ℝ ↦ 1 + y) =
      gaussianReal 1 (1 / 4) := by
    rw [gaussianReal_map_const_mul, mul_zero,
      show NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * 1 = (1 / 4 : ℝ≥0) by ext; simp; norm_num,
      gaussianReal_map_const_add, zero_add]
  have hpre : (fun z : ℝ ↦ 1 + (1 / 2 : ℝ) * z) ⁻¹' Set.Iio (0 : ℝ) = Set.Iio (-2) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have hneg_map : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hneg_pre : Neg.neg ⁻¹' Set.Iio (-2 : ℝ) = Set.Ioi 2 := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;>
      intro h <;> linarith
  have hmeas : (gaussianReal 1 (1 / 4)).real (Set.Iio 0) =
      (gaussianReal 0 1).real (Set.Ioi 2) := by
    calc (gaussianReal 1 (1 / 4)).real (Set.Iio 0)
        = (gaussianReal 0 1).real (Set.Iio (-2)) := by
            rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop),
              map_measureReal_apply (by fun_prop) measurableSet_Iio, Function.comp_def, hpre]
      _ = ((gaussianReal 0 1).map Neg.neg).real (Set.Iio (-2)) := by rw [hneg_map]
      _ = (gaussianReal 0 1).real (Set.Ioi 2) := by
            rw [map_measureReal_apply measurable_neg measurableSet_Iio, hneg_pre]
  rw [hmeas, gaussianQ_eq_measureReal_Ioi]

/-- Certified enclosure `0.022 < gaussianQ 2 < 0.023` (`≈ 2.275%`) via 8th- and 9th-order Gaussian
Taylor polynomials (`Real.gaussianTailTaylorPoly`) and 10-digit enclosures for `(√(2π))⁻¹`. -/
theorem gaussianQ_two_enclosure :
    (22 / 1000 : ℝ) < gaussianQ 2 ∧ gaussianQ 2 < 23 / 1000 := by
  rw [gaussianQ_eq_half_sub_intervalIntegral]
  have hupper_int : (∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2)) ≤ gaussianTailTaylorPoly 9 2 :=
    integral_le_gaussianTailTaylorPoly_odd 4 (by norm_num)
  have hlower_int : gaussianTailTaylorPoly 8 2 ≤ ∫ u in (0 : ℝ)..2, Real.exp (-u ^ 2 / 2) :=
    gaussianTailTaylorPoly_even_le_integral 4 (by norm_num)
  have hval9 : gaussianTailTaylorPoly 9 2 = 4580858 / 3828825 := by
    rw [gaussianTailTaylorPoly_def]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hval8 : gaussianTailTaylorPoly 8 2 = 269294 / 225225 := by
    rw [gaussianTailTaylorPoly_def]; norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval9] at hupper_int
  rw [hval8] at hlower_int
  have hinv_lt := Real.inv_sqrt_two_pi_lt
  have hinv_gt := Real.inv_sqrt_two_pi_gt
  have hpos_inv : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  constructor <;> nlinarith

/-- Disproof of the literal `< 2%` bound on line 214: for `N(1, 0.25)`, the probability of drawing
a negative multiplier is `gaussianQ 2 > 0.022 > 2 / 100` (though `< 2.3%`). -/
theorem not_gaussianReal_one_quarter_neg_prob_lt_two_percent :
    ¬ (gaussianReal 1 (1 / 4)).real (Set.Iio 0) < 2 / 100 := by
  rw [gaussianReal_one_quarter_neg_prob_eq_gaussianQ_two, not_lt]
  linarith [gaussianQ_two_enclosure.1]

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hm := (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atTop_le_cocompact).div_atTop tendsto_id
  refine hm.congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
  have hx0 : x ≠ 0 := by linarith
  simp [hx0, mul_div_cancel_left₀]

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
  have habs := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := fun z : ℝ ↦ |z|)).mp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  refine habs.mono' (by rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop)
    (ae_of_all _ fun z ↦ by
      simp [Real.norm_eq_abs, abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero), mul_comm])

private lemma setIntegral_Ioi_mul_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ z in Set.Ioi a, z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 a := by
  have hderiv : ∀ z ∈ Set.Ici a,
      HasDerivAt (fun x ↦ -gaussianPDFReal 0 1 x) (z * gaussianPDFReal 0 1 z) z := fun z _ ↦ by
    simpa [sub_zero, NNReal.coe_one, div_one] using
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).fun_neg
  have htend : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal_zero_one.integrableOn htend

/-- Exact expectation of `max(u, 0)` under any non-degenerate Gaussian law `gaussianReal m v`
(`v ≠ 0`): `m * (1 - Q(m / √v)) + √v * φ(m / √v)`. -/
theorem integral_max_zero_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ u : ℝ, max u 0 ∂(gaussianReal m v) =
      m * (1 - gaussianQ (m / Real.sqrt v)) +
        Real.sqrt v * gaussianPDFReal 0 1 (m / Real.sqrt v) := by
  set σ : ℝ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hσ2 : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v := by
    ext; simp [σ, Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hmap : ((gaussianReal 0 1).map (fun z : ℝ ↦ σ * z)).map (fun y : ℝ ↦ m + y) =
      gaussianReal m v := by
    rw [gaussianReal_map_const_mul, mul_zero, hσ2, gaussianReal_map_const_add, zero_add]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop),
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hrew : (fun z : ℝ ↦ gaussianPDFReal 0 1 z • max (m + σ * z) 0) =
      Set.indicator (Set.Ioi (-m / σ))
        (fun z ↦ m * gaussianPDFReal 0 1 z + σ * (z * gaussianPDFReal 0 1 z)) := by
    ext z
    simp only [smul_eq_mul, Set.indicator_apply, Set.mem_Ioi]
    split_ifs with hz
    · have hpos : 0 < m + σ * z := by have := (div_lt_iff₀ hσ).mp hz; linarith
      rw [max_eq_left hpos.le]; ring
    · have hnonpos : m + σ * z ≤ 0 := by
        have := (le_div_iff₀ hσ).mp (not_lt.mp hz); linarith
      rw [max_eq_right hnonpos, mul_zero]
  rw [hrew, integral_indicator measurableSet_Ioi,
    integral_add ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul m)
      (integrable_mul_gaussianPDFReal_zero_one.integrableOn.const_mul σ),
    integral_const_mul, integral_const_mul,
    ← gaussianQ_eq_integral_gaussianPDFReal, setIntegral_Ioi_mul_gaussianPDFReal_zero_one,
    show -m / σ = -(m / σ) by ring, gaussianQ_neg, TauCeti.Probability.gaussianPDFReal_zero_neg]

/-- Exact mean of `clippedNormalLaw m v de` for `v ≠ 0`. -/
theorem integral_clippedNormal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (de : ℝ) :
    ∫ x : ℝ, x ∂(clippedNormalLaw m v de) =
      (m * (1 - gaussianQ (m / Real.sqrt v)) +
        Real.sqrt v * gaussianPDFReal 0 1 (m / Real.sqrt v)) * de := by
  rw [clippedNormalLaw_def, integral_map (by fun_prop) (by fun_prop),
    integral_mul_const, integral_max_zero_gaussianReal m hv]

/-- Strict upward bias of `clippedNormalLaw m v de`: for any `v ≠ 0` and `0 < de`,
`∫ x, x ∂(clippedNormalLaw m v de) > m * de` (in particular for `m = 1, v = 1 / 4`,
`𝔼[\max\{N(1, 0.25), 0\} d_e] > d_e`, refuting exact equality on line 214). -/
theorem integral_clippedNormal_gt_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {de : ℝ} (hde : 0 < de) :
    m * de < ∫ x : ℝ, x ∂(clippedNormalLaw m v de) := by
  rw [integral_clippedNormal_eq m hv de]
  have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hgt_m : m < m * (1 - gaussianQ (m / Real.sqrt v)) +
      Real.sqrt v * gaussianPDFReal 0 1 (m / Real.sqrt v) := by
    have h1 := mul_gaussianQ_lt_gaussianPDFReal (m / Real.sqrt v)
    have h2 := mul_lt_mul_of_pos_left h1 hσ
    have h3 : Real.sqrt v * (m / Real.sqrt v * gaussianQ (m / Real.sqrt v)) =
        m * gaussianQ (m / Real.sqrt v) := by field_simp [hσ.ne']
    linarith
  exact mul_lt_mul_of_pos_right hgt_m hde

/-- Exact mass `(gaussianReal m v).real (Set.Ici 0) = 1 - gaussianQ (m / √v)` for `v ≠ 0`. -/
theorem gaussianReal_real_Ici_zero_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Ici 0) = 1 - gaussianQ (m / Real.sqrt v) := by
  set σ : ℝ := Real.sqrt v
  have hσ : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hσ2 : NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v := by
    ext; simp [σ, Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hmap : ((gaussianReal 0 1).map (fun z : ℝ ↦ σ * z)).map (fun y : ℝ ↦ m + y) =
      gaussianReal m v := by
    rw [gaussianReal_map_const_mul, mul_zero, hσ2, gaussianReal_map_const_add, zero_add]
  have hpre : (fun z : ℝ ↦ m + σ * z) ⁻¹' Set.Ici (0 : ℝ) = Set.Ici (-m / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun h ↦ (div_le_iff₀ hσ).mpr (by linarith), fun h ↦ by
      have := (div_le_iff₀ hσ).mp h; linarith⟩
  have hsing : (gaussianReal 0 1).real {-m / σ} = 0 := by
    rw [Measure.real, (gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton),
      ENNReal.toReal_zero]
  have hIci_eq_Ioi : (gaussianReal 0 1).real (Set.Ici (-m / σ)) =
      (gaussianReal 0 1).real (Set.Ioi (-m / σ)) := by
    have hunion : Set.Ici (-m / σ) = {-m / σ} ∪ Set.Ioi (-m / σ) := by
      ext z; simp [le_iff_eq_or_lt]
    rw [hunion, measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl _)) measurableSet_Ioi,
      hsing, zero_add]
  rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop),
    map_measureReal_apply (by fun_prop) measurableSet_Ici, Function.comp_def, hpre,
    hIci_eq_Ioi, ← gaussianQ_eq_measureReal_Ioi, show -m / σ = -(m / σ) by ring, gaussianQ_neg]

/-- Exact mean of the positive-truncated (discarded-negative) normal travel-time law
`posTruncatedNormalLaw m v de` for `v ≠ 0`:
`(m + √v * φ(m / √v) / (1 - Q(m / √v))) * de`. -/
theorem integral_posTruncatedNormal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (de : ℝ) :
    ∫ x : ℝ, x ∂(posTruncatedNormalLaw m v de) =
      (m + Real.sqrt v * gaussianPDFReal 0 1 (m / Real.sqrt v) /
        (1 - gaussianQ (m / Real.sqrt v))) * de := by
  have hden_pos : 0 < 1 - gaussianQ (m / Real.sqrt v) :=
    sub_pos.mpr (gaussianQ_lt_one _)
  rw [posTruncatedNormalLaw_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by rw [gaussianReal_real_Ici_zero_eq m hv]; linarith)),
    gaussianReal_real_Ici_zero_eq m hv, smul_eq_mul,
    integral_map (by fun_prop) (by fun_prop), integral_mul_const]
  have hset : ∫ u in Set.Ici (0 : ℝ), u ∂(gaussianReal m v) =
      ∫ u : ℝ, max u 0 ∂(gaussianReal m v) := by
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : 0 ≤ u
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hu), max_eq_left hu]
    · push Not at hu
      rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le.mpr hu)), max_eq_right hu.le]
  rw [hset, integral_max_zero_gaussianReal m hv]
  field_simp [hden_pos.ne']

/-- Strict upward bias of the discarded-negative normal law: for any `v ≠ 0` and `0 < de`,
`m * de < ∫ x, x ∂(posTruncatedNormalLaw m v de)` (in particular for `m = 1, v = 1 / 4`,
discarding negative speed multipliers yields mean `(1 + 0.5 * φ(2) / (1 - Q(2))) * de > de`). -/
theorem integral_posTruncatedNormal_gt_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {de : ℝ}
    (hde : 0 < de) :
    m * de < ∫ x : ℝ, x ∂(posTruncatedNormalLaw m v de) := by
  rw [integral_posTruncatedNormal_eq m hv de]
  have hσ : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hφ : 0 < gaussianPDFReal 0 1 (m / Real.sqrt v) := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hden : 0 < 1 - gaussianQ (m / Real.sqrt v) := sub_pos.mpr (gaussianQ_lt_one _)
  have hpos : 0 < Real.sqrt v * gaussianPDFReal 0 1 (m / Real.sqrt v) /
      (1 - gaussianQ (m / Real.sqrt v)) := div_pos (mul_pos hσ hφ) hden
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right m hpos) hde

/-- Exact mean preservation under symmetric two-sided truncation to `[0, 2 * m]` (`0 < m`,
`v ≠ 0`): `∫ x, x ∂(symmTruncatedNormalLaw m v de) = m * de`, matching the symmetric
min/max truncation remark at the end of Section 5, paragraph 2 (line 214). -/
theorem integral_symmTruncatedNormal_eq_self {m : ℝ} (hm : 0 < m) {v : ℝ≥0} (hv : v ≠ 0)
    (de : ℝ) :
    ∫ x : ℝ, x ∂(symmTruncatedNormalLaw m v de) = m * de := by
  have hrefl : (gaussianReal m v).map (fun u : ℝ ↦ 2 * m - u) = gaussianReal m v := by
    have h1 : (fun u : ℝ ↦ 2 * m - u) = (fun y : ℝ ↦ 2 * m + y) ∘ Neg.neg := by
      ext u; simp [sub_eq_add_neg]
    rw [h1, ← Measure.map_map (by fun_prop) measurable_neg, gaussianReal_map_neg,
      gaussianReal_map_const_add]
    congr 1; ring
  have hset_symm : (fun u : ℝ ↦ 2 * m - u) ⁻¹' Set.Icc 0 (2 * m) = Set.Icc 0 (2 * m) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  have hmass_pos : 0 < (gaussianReal m v).real (Set.Icc 0 (2 * m)) :=
    TauCeti.Probability.measureReal_gaussianReal_pos m hv (l := (0 : ℝ)) (r := (2 * m : ℝ))
      (EReal.coe_lt_coe_iff.mpr (by linarith)) (by
        intro u hu; simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hu
        exact ⟨hu.1.le, hu.2.le⟩)
  have hint_sub : ∫ u in Set.Icc 0 (2 * m), (u - m) ∂(gaussianReal m v) = 0 := by
    let g : ℝ → ℝ := Set.indicator (Set.Icc 0 (2 * m)) (fun u ↦ u - m)
    have hneg_eq : ∫ u, g u ∂(gaussianReal m v) = -∫ u, g u ∂(gaussianReal m v) := by
      calc ∫ u, g u ∂(gaussianReal m v)
          = ∫ u, g u ∂((gaussianReal m v).map (fun u : ℝ ↦ 2 * m - u)) := by rw [hrefl]
        _ = ∫ u, g (2 * m - u) ∂(gaussianReal m v) :=
            integral_map (by fun_prop)
              ((continuous_id.sub continuous_const).measurable.indicator
                measurableSet_Icc).aestronglyMeasurable
        _ = ∫ u, (-g u) ∂(gaussianReal m v) := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only [g]
            by_cases hu : u ∈ Set.Icc 0 (2 * m)
            · have hu' : 2 * m - u ∈ Set.Icc 0 (2 * m) := by
                rw [← Set.mem_preimage, hset_symm]; exact hu
              rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']; ring
            · have hu' : 2 * m - u ∉ Set.Icc 0 (2 * m) := by
                rw [← Set.mem_preimage, hset_symm]; exact hu
              rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', neg_zero]
        _ = -∫ u, g u ∂(gaussianReal m v) := integral_neg g
    have hg0 : ∫ u, g u ∂(gaussianReal m v) = 0 := by linarith
    rwa [← integral_indicator measurableSet_Icc]
  have hint_u : ∫ u in Set.Icc 0 (2 * m), u ∂(gaussianReal m v) =
      m * (gaussianReal m v).real (Set.Icc 0 (2 * m)) := by
    have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Set.Icc 0 (2 * m)) (gaussianReal m v) := by
      have habs := (TauCeti.Probability.integrable_abs_gaussianReal m v).integrableOn
        (s := Set.Icc 0 (2 * m))
      exact habs.mono' measurable_id.aestronglyMeasurable
        (ae_of_all _ fun u ↦ by simp [Real.norm_eq_abs])
    have hsub := integral_sub hint_id (integrableOn_const (hs := measure_ne_top _ _))
    rw [hint_sub, setIntegral_const, smul_eq_mul] at hsub
    linarith
  rw [symmTruncatedNormalLaw_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hmass_pos.le), smul_eq_mul,
    integral_map (by fun_prop) (by fun_prop), integral_mul_const, hint_u]
  field_simp [hmass_pos.ne']

end TruncatedNormal

section ExperimentalTables

/-- Per-MHE service-task chains from Table 1 (`Deterministic results`, lines 216–227,
`n = 6` tasks, `K = Fin 5` MHEs; nodes `1..6` map to `0..5 : Fin 12` and deliveries `7..12`
map to `6..11 : Fin 12`):
- MHE 1 (`0`): `0-3-9-5-11-13` (`[2, 8, 4, 10]`)
- MHE 2 (`1`): `0-4-10-1-7-13` (`[3, 9, 0, 6]`)
- MHE 3 (`2`): `0-2-8-13` (`[1, 7]`)
- MHE 4 (`3`): `0-6-12-13` (`[5, 11]`)
- MHE 5 (`4`): `0-13` (`[]`). -/
def table1Chains : Fin 5 → List (Fin 12)
  | 0 => [2, 8, 4, 10]
  | 1 => [3, 9, 0, 6]
  | 2 => [1, 7]
  | 3 => [5, 11]
  | 4 => []

/-- Per-MHE service-task chains from Table 2 (`Stochastic results with α = 0`, lines 231–242):
- MHE 1 (`0`): `0-13` (`[]`)
- MHE 2 (`1`): `0-6-12-13` (`[5, 11]`)
- MHE 3 (`2`): `0-2-8-13` (`[1, 7]`)
- MHE 4 (`3`): `0-3-9-13` (`[2, 8]`)
- MHE 5 (`4`): `0-1-7-4-10-5-11-13` (`[0, 6, 3, 9, 4, 10]`). -/
def table2Chains : Fin 5 → List (Fin 12)
  | 0 => []
  | 1 => [5, 11]
  | 2 => [1, 7]
  | 3 => [2, 8]
  | 4 => [0, 6, 3, 9, 4, 10]

private lemma nodup_table1Chains : ∀ k : Fin 5, (table1Chains k).Nodup := fun k ↦ by
  fin_cases k <;> decide

private lemma nodup_table2Chains : ∀ k : Fin 5, (table2Chains k).Nodup := fun k ↦ by
  fin_cases k <;> decide

private lemma assign_table1Chains :
    ∀ i : Fin 6, ∃! k : Fin 5, pickupService (n := 6) i ∈ table1Chains k := fun i ↦ by
  fin_cases i
  · exact ⟨1, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨2, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨0, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨1, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨0, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨3, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩

private lemma assign_table2Chains :
    ∀ i : Fin 6, ∃! k : Fin 5, pickupService (n := 6) i ∈ table2Chains k := fun i ↦ by
  fin_cases i
  · exact ⟨4, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨2, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨3, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨4, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨4, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩
  · exact ⟨1, by decide, fun k hk ↦ by fin_cases k <;> revert hk <;> decide⟩

private lemma pair_table1Chains :
    ∀ (i : Fin 6) (k : Fin 5),
      pickupService (n := 6) i ∈ table1Chains k ↔ deliveryService (n := 6) i ∈ table1Chains k :=
  fun i k ↦ by fin_cases i <;> fin_cases k <;> decide

private lemma pair_table2Chains :
    ∀ (i : Fin 6) (k : Fin 5),
      pickupService (n := 6) i ∈ table2Chains k ↔ deliveryService (n := 6) i ∈ table2Chains k :=
  fun i k ↦ by fin_cases i <;> fin_cases k <;> decide

/-- The Section 5 Table 1 deterministic 5-MHE route schedule satisfies `IsDMRoutingFeasible`. -/
theorem isDMRoutingFeasible_table1Chains :
    IsDMRoutingFeasible (n := 6) (chainFlow table1Chains) :=
  isDMRoutingFeasible_chainFlow nodup_table1Chains assign_table1Chains pair_table1Chains

/-- The Section 5 Table 2 stochastic (`α = 0`) 5-MHE route schedule satisfies
`IsDMRoutingFeasible`. -/
theorem isDMRoutingFeasible_table2Chains :
    IsDMRoutingFeasible (n := 6) (chainFlow table2Chains) :=
  isDMRoutingFeasible_chainFlow nodup_table2Chains assign_table2Chains pair_table2Chains

/-- Combined structural verification of the Section 5 experimental schedules (`Table 1` and
`Table 2`, `n = 6`, `K = Fin 5`, nodes `Fin 14` with source `0` and terminal `13`): both satisfy
`IsDMRoutingFeasible` and `HasValidDepotArcs`, include idle MHE direct depot-to-terminal arcs
`0 → 13` (illustrating line 167), and yield genuinely distinct routing tensors. -/
theorem table1_and_table2_routing_properties :
    IsDMRoutingFeasible (n := 6) (chainFlow table1Chains) ∧
    HasValidDepotArcs (n := 6) (chainFlow table1Chains) ∧
    IsDMRoutingFeasible (n := 6) (chainFlow table2Chains) ∧
    HasValidDepotArcs (n := 6) (chainFlow table2Chains) ∧
    chainFlow (n := 6) table1Chains 4 0 13 = 1 ∧
    chainFlow (n := 6) table2Chains 0 0 13 = 1 ∧
    chainFlow (n := 6) table1Chains ≠ chainFlow (n := 6) table2Chains := by
  have h10 : chainFlow (n := 6) table1Chains 0 0 13 = 0 := by
    rw [chainFlow_apply, Scheduling.yOfChain_eq_zero_iff]
    change ¬ Scheduling.IsChainArc [2, 8, 4, 10]
      (nodeToAug 6 (sourceIdx 6)) (nodeToAug 6 (terminalIdx 6))
    rw [nodeToAug_sourceIdx, nodeToAug_terminalIdx, Scheduling.isChainArc_sourceNode_cons_iff]
    exact Scheduling.sinkNode_ne_inr _
  have h20 : chainFlow (n := 6) table2Chains 0 0 13 = 1 := by
    rw [chainFlow_apply, Scheduling.yOfChain_eq_one_iff]
    change Scheduling.IsChainArc []
      (nodeToAug 6 (sourceIdx 6)) (nodeToAug 6 (terminalIdx 6))
    rw [nodeToAug_sourceIdx, nodeToAug_terminalIdx, Scheduling.isChainArc_nil_iff]
    exact ⟨rfl, rfl⟩
  have h14 : chainFlow (n := 6) table1Chains 4 0 13 = 1 := by
    rw [chainFlow_apply, Scheduling.yOfChain_eq_one_iff]
    change Scheduling.IsChainArc []
      (nodeToAug 6 (sourceIdx 6)) (nodeToAug 6 (terminalIdx 6))
    rw [nodeToAug_sourceIdx, nodeToAug_terminalIdx, Scheduling.isChainArc_nil_iff]
    exact ⟨rfl, rfl⟩
  exact ⟨isDMRoutingFeasible_table1Chains, hasValidDepotArcs_chainFlow nodup_table1Chains,
    isDMRoutingFeasible_table2Chains, hasValidDepotArcs_chainFlow nodup_table2Chains,
    h14, h20, fun hEq ↦ by linarith [congrFun (congrFun (congrFun hEq 0) 0) 13, h10, h20]⟩

end ExperimentalTables

section DiscrepancyCounterexamples

/-- Counterexample to the literal fixed-index `1 + n` (`deliveryIdx 0`) pairing equation printed in
Eqs. (3) and (14) (lines 157, 193): the paper's own Table 1 deterministic routing schedule
(`n = 6`, `K = Fin 5`) satisfies repaired `IsDMRoutingFeasible` (`i + n`) yet violates the literal
`1 + n` equation on MHE 1 (`k = 0`) and task 3 (`i = 2`), because MHE 1 serves `(3, 9)` without
serving task 1's delivery node `7` (`1 + n`). -/
theorem not_literal_c2_table1Chains :
    IsDMRoutingFeasible (n := 6) (chainFlow table1Chains) ∧
    ¬ (∀ (i : Fin 6) (k : Fin 5),
      ∑ j : Fin 14, chainFlow (n := 6) table1Chains k (pickupIdx i) j -
        ∑ j : Fin 14, chainFlow (n := 6) table1Chains k (deliveryIdx (0 : Fin 6)) j = 0) := by
  refine ⟨isDMRoutingFeasible_table1Chains, fun hlit ↦ ?_⟩
  have h02 := hlit 2 0
  have hp : ∑ j : Fin 14, chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) j = 1 := by
    have hge : (1 : ℝ) ≤ ∑ j : Fin 14,
        chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) j := by
      have hterm : chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) 9 = 1 := by
        rw [chainFlow_apply, Scheduling.yOfChain_eq_one_iff]
        change Scheduling.IsChainArc [2, 8, 4, 10] (nodeToAug 6 (pickupIdx (2 : Fin 6)))
          (nodeToAug 6 (deliveryIdx (2 : Fin 6)))
        rw [nodeToAug_pickupIdx, nodeToAug_deliveryIdx, Scheduling.isChainArc_inr_inr_iff]
        exact ⟨[], [4, 10], rfl⟩
      calc (1 : ℝ) = chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) 9 := hterm.symm
        _ ≤ ∑ j : Fin 14, chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) j :=
            Finset.single_le_sum (fun j _ ↦
              (isDMRoutingFeasible_table1Chains.1 0 (pickupIdx 2) j).nonneg) (Finset.mem_univ 9)
    have hle : ∑ j : Fin 14, chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) j ≤ 1 := by
      calc ∑ j : Fin 14, chainFlow (n := 6) table1Chains 0 (pickupIdx (2 : Fin 6)) j
          ≤ ∑ k : Fin 5, ∑ j : Fin 14,
              chainFlow (n := 6) table1Chains k (pickupIdx (2 : Fin 6)) j :=
            Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦
              (isDMRoutingFeasible_table1Chains.1 k (pickupIdx 2) j).nonneg) (Finset.mem_univ 0)
        _ = 1 := isDMRoutingFeasible_table1Chains.2.1 2
    linarith
  have hd : ∑ j : Fin 14, chainFlow (n := 6) table1Chains 0 (deliveryIdx (0 : Fin 6)) j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [chainFlow_apply, Scheduling.yOfChain_eq_zero_iff]
    intro harc
    have hmem : deliveryService (n := 6) 0 ∈ table1Chains 0 := by
      rw [← Scheduling.mem_chainNodes_inr, ← nodeToAug_deliveryIdx]
      exact harc.mem_left
    exact absurd hmem (by decide)
  linarith

/-- Disproof of the literal dummy-index terminal equation `\sum_{j \in V} x_{k,(i,2n+1)} = 1`
printed in Eqs. (5) and (16) (lines 159, 195): summing an `i`-indexed binary variable
`x k i (terminalIdx n)` over `j : Fin (2 * n + 2)` multiplies it by `2 * n + 2 ≥ 2`, so no binary
assignment `x k i (terminalIdx n) ∈ {0, 1}` can satisfy the literal equation for any `n : ℕ`. -/
theorem not_exists_binary_literal_c4 (n : ℕ) {K : Type*} (k : K)
    (x : K → Fin (2 * n + 2) → Fin (2 * n + 2) → ℝ) (i : Fin (2 * n + 2))
    (hbin : Optimization.IsBinary (x k i (terminalIdx n))) :
    ∑ _j : Fin (2 * n + 2), x k i (terminalIdx n) ≠ 1 := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcard : (2 : ℝ) ≤ (2 * n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * n + 2)
  rcases hbin with h0 | h1
  · rw [h0, mul_zero]; norm_num
  · rw [h1, mul_one]; linarith

/-- Complete `1`-task, `1`-vehicle, `2`-scenario PDPTW counterexample showing that the literal
lower time-window inequality `a_i z_ω ≤ w_{k,i,ω}` printed on line 201 of `SPM(d)` (which omits
`M₅` declared on line 207) breaks the reformulation equivalence with the joint chance constraint:
there exist strictly positive off-diagonal travel times `d`, positive scenario probabilities
`p = ![1 / 2, 1 / 2]` summing to `1`, risk level `α = 1 / 2` (`0 ≤ α < 1`), nonnegative windows
`[a_i, b_i]` with `[a (pickupIdx 0), b (pickupIdx 0)] = [10, 30]` (matching Task 1 in Section 3.2,
line 129), and `(x, w, z)` with `IsDMRoutingFeasible x` and `HasValidDepotArcs x` satisfying every
literal `SPM(d)` constraint (Eqs. (13)–(23) with `a_i * z_ω ≤ w_{k,i,ω} ≤ b_i + M₄ * z_ω`), while
`(x, w)` violates `IsCCPDPTWFeasible` on `scenarioProbMeasure p`. -/
theorem exists_literal_lower_window_violation :
    ∃ (d : Fin 2 → Fin 4 → Fin 4 → ℝ) (p : Fin 2 → ℝ) (a b : Fin 4 → ℝ)
      (M₁ M₂ M₃ M₄ α : ℝ) (x : Fin 1 → Fin 4 → Fin 4 → ℝ)
      (w : Fin 1 → Fin 4 → Fin 2 → ℝ) (z : Fin 2 → ℝ),
      (∀ ω u v, u ≠ v → 0 < d ω u v) ∧
      (∀ ω, 0 < p ω) ∧ (∑ ω, p ω = 1) ∧ 0 ≤ α ∧ α < 1 ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ b i) ∧
      a (pickupIdx (0 : Fin 1)) = 10 ∧ b (pickupIdx (0 : Fin 1)) = 30 ∧
      IsDMRoutingFeasible (n := 1) x ∧ HasValidDepotArcs (n := 1) x ∧
      (∀ ω, Optimization.IsBinary (z ω)) ∧ z 0 = 0 ∧ z 1 = 1 ∧
      (∀ k i ω, 0 ≤ w k i ω) ∧
      (∀ i ∈ serviceNodes 1, ∀ j k ω,
        w k i ω + d ω i j - M₁ * (1 - x k i j) - M₂ * z ω ≤ w k j ω) ∧
      (∀ i : Fin 1, ∀ k ω,
        w k (pickupIdx i) ω + d ω (pickupIdx i) (deliveryIdx i) ≤
          w k (deliveryIdx i) ω + M₃ * z ω) ∧
      (∀ i k ω, a i * z ω ≤ w k i ω ∧ w k i ω ≤ b i + M₄ * z ω) ∧
      (∑ ω : Fin 2, p ω * z ω ≤ α) ∧
      ¬ IsCCPDPTWFeasible (n := 1) (scenarioProbMeasure p) d a b M₁ α x w := by
  let d : Fin 2 → Fin 4 → Fin 4 → ℝ := fun ω u v ↦
    if u = v then 0 else if ω = 0 then 1 else 100
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let a : Fin 4 → ℝ := ![0, 10, 11, 0]
  let b : Fin 4 → ℝ := fun _ ↦ 30
  let L : Fin 1 → List (Fin 2) := fun _ ↦ [pickupService (0 : Fin 1), deliveryService (0 : Fin 1)]
  let x : Fin 1 → Fin 4 → Fin 4 → ℝ := chainFlow (n := 1) L
  let w : Fin 1 → Fin 4 → Fin 2 → ℝ := fun _ u ω ↦
    if ω = 0 then (u.val : ℝ) else ![0, 10, 11, 12] u
  let z : Fin 2 → ℝ := ![0, 1]
  have hNodup : ∀ k : Fin 1, (L k).Nodup := fun _ ↦ by decide
  have hAssign : ∀ i : Fin 1, ∃! k : Fin 1, pickupService i ∈ L k := fun i ↦ by
    fin_cases i; exact ⟨0, by decide, fun k _ ↦ Subsingleton.elim k 0⟩
  have hPair : ∀ (i : Fin 1) (k : Fin 1), pickupService i ∈ L k ↔ deliveryService i ∈ L k :=
    fun i k ↦ by fin_cases i; fin_cases k; decide
  have hRout : IsDMRoutingFeasible (n := 1) x := isDMRoutingFeasible_chainFlow hNodup hAssign hPair
  have hDep : HasValidDepotArcs (n := 1) x := hasValidDepotArcs_chainFlow hNodup
  have hx13 : x 0 1 3 = 0 := by
    change chainFlow (n := 1) L 0 1 3 = 0
    rw [chainFlow_apply, Scheduling.yOfChain_eq_zero_iff]
    change ¬ Scheduling.IsChainArc [0, 1] (nodeToAug 1 (pickupIdx (0 : Fin 1)))
      (nodeToAug 1 (terminalIdx 1))
    rw [nodeToAug_pickupIdx, nodeToAug_terminalIdx,
      Scheduling.isChainArc_sinkNode_iff_of_ne_nil (by decide)]
    decide
  have hx21 : x 0 2 1 = 0 := by
    change chainFlow (n := 1) L 0 2 1 = 0
    rw [chainFlow_apply, Scheduling.yOfChain_eq_zero_iff]
    change ¬ Scheduling.IsChainArc [0, 1] (nodeToAug 1 (deliveryIdx (0 : Fin 1)))
      (nodeToAug 1 (pickupIdx (0 : Fin 1)))
    rw [nodeToAug_deliveryIdx, nodeToAug_pickupIdx, Scheduling.isChainArc_inr_inr_iff]
    rintro ⟨l₁, l₂, hEq⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
      exact absurd hEq.1 (by decide)
    | cons _ l₁' => have hlen := congrArg List.length hEq; simp at hlen; omega
  refine ⟨d, p, a, b, 30, 120, 120, 0, 1 / 2, x, w, z,
    fun ω u v huv ↦ by fin_cases ω <;> dsimp [d] <;> simp [huv],
    fun ω ↦ by fin_cases ω <;> dsimp [p] <;> norm_num,
    by simp [p]; norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> dsimp [a, b] <;> norm_num,
    rfl, rfl, hRout, hDep,
    fun ω ↦ by fin_cases ω <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one],
    rfl, rfl,
    fun _ i ω ↦ by fin_cases ω <;> fin_cases i <;> dsimp [w] <;> norm_num,
    fun i hi j k ω ↦ ?_,
    fun i k ω ↦ ?_,
    fun i _ ω ↦ by fin_cases ω <;> fin_cases i <;> dsimp [a, b, w, z] <;> norm_num,
    by simp [p, z],
    ?_⟩
  · fin_cases k
    have hi_cases : i = 1 ∨ i = 2 := by
      rw [mem_serviceNodes_iff_val] at hi
      fin_cases i <;> simp_all
    fin_cases ω
    · have hz0 : z 0 = 0 := rfl
      have hbin := hRout.1 0 i j
      have hxii := hDep.1 0 i
      have hxi0 : x 0 i 0 = 0 := hDep.2.1 0 i
      rcases hi_cases with rfl | rfl <;> fin_cases j <;>
        dsimp [w, d] at *
      · rw [hxi0, hz0]; norm_num
      · rw [hxii, hz0]; norm_num
      · rcases hbin with h0 | h1
        · rw [h0]; norm_num [hz0]
        · rw [h1]; norm_num [hz0]
      · rw [hx13, hz0]; norm_num
      · rw [hxi0, hz0]; norm_num
      · rw [hx21, hz0]; norm_num
      · rw [hxii, hz0]; norm_num
      · rcases hbin with h0 | h1
        · rw [h0]; norm_num [hz0]
        · rw [h1]; norm_num [hz0]
    · have hz1 : z 1 = 1 := rfl
      have hle1 := (hRout.1 0 i j).le_one
      have hw_i : w 0 i 1 ≤ 12 := by fin_cases i <;> dsimp [w] <;> norm_num
      have hw_j : 0 ≤ w 0 j 1 := by fin_cases j <;> dsimp [w] <;> norm_num
      have hd_le : d 1 i j ≤ 100 := by dsimp [d]; split_ifs <;> norm_num
      change w 0 i 1 + d 1 i j - 30 * (1 - x 0 i j) - 120 * z 1 ≤ w 0 j 1
      rw [hz1]; linarith
  · fin_cases i; fin_cases k; fin_cases ω <;>
      change w 0 1 _ + d _ 1 2 ≤ w 0 2 _ + 120 * z _ <;>
      dsimp [w, d, z] <;> norm_num
  · rintro ⟨_, _, hprob⟩
    have hnot0 : (0 : Fin 2) ∉ ccTimingEvent (n := 1) d a b 30 x w := fun h0 ↦ by
      have hwin : a 1 ≤ w 0 1 0 ∧ w 0 1 0 ≤ b 1 := (h0 0).2.2.2 (pickupIdx (0 : Fin 1))
      dsimp [a, b, w] at hwin; norm_num at hwin
    have hnot1 : (1 : Fin 2) ∉ ccTimingEvent (n := 1) d a b 30 x w := fun h1 ↦ by
      have hprec : w 0 1 1 + d 1 1 2 ≤ w 0 2 1 := (h1 0).2.2.1 (0 : Fin 1)
      dsimp [w, d] at hprec; norm_num at hprec
    have hempty : ccTimingEvent (n := 1) d a b 30 x w = ∅ := by
      ext ω; fin_cases ω <;> simp [hnot0, hnot1]
    rw [hempty, measureReal_empty] at hprob
    norm_num at hprob

end DiscrepancyCounterexamples

end TruncatedNormalAndExperiments

end Papers.arxiv_2203_17033

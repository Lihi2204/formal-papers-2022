module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Test Error Estimation in the Poisson Means Problem via Coupled
   Bootstrap Techniques", arXiv:2212.01943 (v3), https://arxiv.org/abs/2212.01943. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2212_01943.Basic
public import Papers.arxiv_2212_01943.HudsonAndUnbiased

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Smoothness of the Mean-Shrunken Test Error and the Noiseless Limit of Coupled Bootstrap

This module formalizes Section 2.4 (`prop:test_error_p_smoothness`,
`app:test_error_p_smoothness`) and Section 3 (`lem:limiting_inner_prod`, `thm:noiseless_limit`,
`eq:cb_bregman_inf`, `eq:cb_noiseless`, `app:noiseless_limit`) of `arXiv:2212.01943v3`:

- Smoothness (`ContDiffOn ℝ k`) on `[0, 1)` of the mean-shrunken Poisson expectation
  `t ↦ ∫ q, F q ∂(Pois((1 - t) μ) ⊗ Pois((1 - t) μ))` under `k` finite moments against the
  total count `totalCount q = ⟨Ỹ + Y, 1_n⟩`, specialized to `testError φ (shrunkRate μ t) g`,
  together with the explicit derivative identity `hasDerivWithinAt_testError_shrunk`.
- Limiting binomial inner product identities (`limiting_inner_prod_zero` and
  `limiting_inner_prod_single`) for conditional thinning `ω ~ Binom(y, p)` as `p → 0⁺`.
- The infinite-bootstrap coupled bootstrap estimator `cbInfEstimator` (`eq:cb_bregman_inf`), its
  pointwise and almost-sure convergence as `p → 0⁺` to `ueEstimator` (`thm:noiseless_limit`,
  `eq:cb_noiseless`) and to `ueEstimatorLit` on coordinatewise separable potentials, and
  unbiasedness of the noiseless limit for `testError φ μ g`.

## Main declarations

- `Papers.arxiv_2212_01943.totalCount`, `Papers.arxiv_2212_01943.muSum`,
  `Papers.arxiv_2212_01943.shrunkRate`: total count of a Poisson pair, total rate sum, and
  mean-shrunken rate vector `(1 - t) • μ`.
- `Papers.arxiv_2212_01943.testError_shrunk_eq_tsum`: series expansion of mean-shrunken
  expectations over total count fibers.
- `Papers.arxiv_2212_01943.contDiffOn_testError_shrunk_Ico`,
  `Papers.arxiv_2212_01943.testError_shrunk_contDiffOn`: `C^k` smoothness on `[0, 1)`
  (`prop:test_error_p_smoothness`).
- `Papers.arxiv_2212_01943.hasDerivWithinAt_testError_shrunk`: exact first derivative formula on
  `[0, 1)` (`app:test_error_p_smoothness`).
- `Papers.arxiv_2212_01943.limiting_inner_prod_zero`,
  `Papers.arxiv_2212_01943.limiting_inner_prod_single`: limiting binomial expectations as
  `p → 0⁺` (`lem:limiting_inner_prod`).
- `Papers.arxiv_2212_01943.cbInfEstimator`: infinite-bootstrap coupled bootstrap estimator
  (`eq:cb_bregman_inf`).
- `Papers.arxiv_2212_01943.tendsto_cbInfEstimator_noiseless`,
  `Papers.arxiv_2212_01943.ae_tendsto_cbInfEstimator_noiseless`,
  `Papers.arxiv_2212_01943.tendsto_cbInfEstimator_noiseless_of_separable`,
  `Papers.arxiv_2212_01943.integral_tendsto_cbInfEstimator_noiseless`: noiseless limit
  (`thm:noiseless_limit`, `eq:cb_noiseless`) and unbiasedness.

## Source correspondence

- `paper.tex`, Section 2.4, Section 3,
  Appendix A.3, and Appendix B.

## Formalization Notes

In `thm:noiseless_limit` (`eq:cb_noiseless`), the noiseless limit converges pointwise (and a.s.)
to `ueEstimator φ g` for arbitrary differentiable potentials `φ`, and agrees with the literal
diagonally shifted formula `ueEstimatorLit φ g` (`eq:ue_bregman`) when `φ` is coordinatewise
separable (`IsSeparablePotential φ s` with `∀ z, g z ∈ s`), matching `prop:ue_bregman`. In
`lem:limiting_inner_prod`, the finite-support polynomial argument requires no nonnegativity on
`h : (Fin n → ℕ) → ℝ` (and `thm:noiseless_limit` applies it to real-valued combinations of `φ`
and `∇ φ`), while `p → 0` in part (b) and `thm:noiseless_limit` denotes the right-hand limit
`p → 0⁺`. Unbiasedness of the noiseless limit (`integral_tendsto_cbInfEstimator_noiseless`)
makes explicit the integrability assumptions from `integral_ueEstimator`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2212_01943

/-! ### Total count, mean sum, shrunken rate, and Poisson PMF factorization -/

/-- Total count `⟨Y + \tilde Y, 1_n⟩ = ∑ i, Y_i + ∑ i, \tilde Y_i` of a pair of count vectors. -/
def totalCount {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) : ℕ :=
  (∑ i : Fin n, q.1 i) + ∑ i : Fin n, q.2 i

/-- Definitional unfolding of `totalCount`. -/
theorem totalCount_def {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    totalCount q = (∑ i : Fin n, q.1 i) + ∑ i : Fin n, q.2 i :=
  rfl

/-- Real-valued sum representation of `totalCount q`. -/
theorem totalCount_eq_sum {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    (totalCount q : ℝ) = ∑ i : Fin n, ((q.2 i : ℝ) + (q.1 i : ℝ)) := by
  rw [totalCount_def]
  push_cast
  rw [Finset.sum_add_distrib]
  ring

/-- Inner-product representation `⟨\tilde Y + Y, 1_n⟩ = (totalCount q : ℝ)`. -/
theorem totalCount_eq_inner_ones {n : ℕ} (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    inner ℝ (natVecToEuclid q.2 + natVecToEuclid q.1)
        (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) =
      (totalCount q : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp only [PiLp.add_apply, natVecToEuclid_apply, one_mul]
  exact (totalCount_eq_sum q).symm

/-- Total Poisson rate `∑ i, μ_i` of a rate vector `μ : Fin n → ℝ≥0`. -/
def muSum {n : ℕ} (μ : Fin n → ℝ≥0) : ℝ :=
  ∑ i : Fin n, (μ i : ℝ)

/-- Definitional unfolding of `muSum`. -/
theorem muSum_def {n : ℕ} (μ : Fin n → ℝ≥0) :
    muSum μ = ∑ i : Fin n, (μ i : ℝ) :=
  rfl

/-- Nonnegativity of `muSum μ`. -/
theorem muSum_nonneg {n : ℕ} (μ : Fin n → ℝ≥0) : 0 ≤ muSum μ :=
  Finset.sum_nonneg fun i _ ↦ (μ i).coe_nonneg

/-- Mean-shrunken Poisson rate vector `(1 - t) • μ` for `t : ℝ` (clamped at `0` for `t ≥ 1`). -/
def shrunkRate {n : ℕ} (μ : Fin n → ℝ≥0) (t : ℝ) : Fin n → ℝ≥0 :=
  fun i ↦ Real.toNNReal (1 - t) * μ i

/-- Definitional unfolding of `shrunkRate`. -/
theorem shrunkRate_def {n : ℕ} (μ : Fin n → ℝ≥0) (t : ℝ) :
    shrunkRate μ t = fun i ↦ Real.toNNReal (1 - t) * μ i :=
  rfl

/-- Coordinate evaluation of `shrunkRate`. -/
@[simp]
theorem shrunkRate_apply {n : ℕ} (μ : Fin n → ℝ≥0) (t : ℝ) (i : Fin n) :
    shrunkRate μ t i = Real.toNNReal (1 - t) * μ i :=
  rfl

/-- At `t = 0`, `shrunkRate μ 0` reduces to the original rate vector `μ`. -/
@[simp]
theorem shrunkRate_zero {n : ℕ} (μ : Fin n → ℝ≥0) : shrunkRate μ 0 = μ := by
  ext i
  simp [shrunkRate_apply]

/-- For `t ≤ 1`, the `i`-th coordinate of `shrunkRate μ t` has real value `(1 - t) * μ_i`. -/
theorem coe_shrunkRate_of_le_one {n : ℕ} (μ : Fin n → ℝ≥0) {t : ℝ} (ht : t ≤ 1) (i : Fin n) :
    (shrunkRate μ t i : ℝ) = (1 - t) * (μ i : ℝ) := by
  rw [shrunkRate_apply, NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr ht)]

private lemma poissonMeasure_real_singleton_shrunk (r : ℝ≥0) {t : ℝ} (ht : t ≤ 1) (k : ℕ) :
    (poissonMeasure (Real.toNNReal (1 - t) * r)).real {k} =
      Real.exp (t * (r : ℝ)) * (1 - t) ^ k * (poissonMeasure r).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_mul,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht), mul_pow]
  have hexp : Real.exp (-((1 - t) * (r : ℝ))) = Real.exp (t * (r : ℝ)) * Real.exp (-(r : ℝ)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

/-- Singleton mass of `poissonVecMeasure ν` as a finite product of coordinate Poisson masses. -/
theorem poissonVecMeasure_real_singleton {n : ℕ} (ν : Fin n → ℝ≥0) (y : Fin n → ℕ) :
    (poissonVecMeasure ν).real {y} = ∏ i : Fin n, (poissonMeasure (ν i)).real {y i} := by
  have hpi : ({y} : Set (Fin n → ℕ)) = Set.pi Set.univ fun i ↦ ({y i} : Set ℕ) := by
    ext z; simp [funext_iff]
  rw [poissonVecMeasure_def, measureReal_def, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  simp [measureReal_def]

/-- Singleton mass of a product measure `(P.prod Q).real {q} = P.real {q.1} * Q.real {q.2}`. -/
theorem poissonVecMeasure_prod_real_singleton {n : ℕ} (ν₁ ν₂ : Fin n → ℝ≥0)
    (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    ((poissonVecMeasure ν₁).prod (poissonVecMeasure ν₂)).real {q} =
      (poissonVecMeasure ν₁).real {q.1} * (poissonVecMeasure ν₂).real {q.2} := by
  have hprod : ({q} : Set ((Fin n → ℕ) × (Fin n → ℕ))) = {q.1} ×ˢ {q.2} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [measureReal_def, hprod, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def,
    measureReal_def]

/-- Exact Radon-Nikodym factorization for `Pois((1 - t) μ) ⊗ Pois((1 - t) μ)` relative to
`Pois(μ) ⊗ Pois(μ)` on singletons for `t ≤ 1`. -/
theorem poissonVecMeasure_prod_real_singleton_shrunk {n : ℕ} (μ : Fin n → ℝ≥0) {t : ℝ}
    (ht : t ≤ 1) (q : (Fin n → ℕ) × (Fin n → ℕ)) :
    ((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))).real {q} =
      Real.exp (2 * t * muSum μ) * (1 - t) ^ totalCount q *
        ((poissonVecMeasure μ).prod (poissonVecMeasure μ)).real {q} := by
  have h1d : ∀ y : Fin n → ℕ, (poissonVecMeasure (shrunkRate μ t)).real {y} =
      Real.exp (t * muSum μ) * (1 - t) ^ (∑ i : Fin n, y i) *
        (poissonVecMeasure μ).real {y} := by
    intro y
    rw [poissonVecMeasure_real_singleton, poissonVecMeasure_real_singleton]
    have hcoord : ∀ i : Fin n, (poissonMeasure (shrunkRate μ t i)).real {y i} =
        Real.exp (t * (μ i : ℝ)) * (1 - t) ^ (y i) * (poissonMeasure (μ i)).real {y i} :=
      fun i ↦ poissonMeasure_real_singleton_shrunk (μ i) ht (y i)
    simp_rw [hcoord, Finset.prod_mul_distrib]
    rw [← Real.exp_sum, ← Finset.mul_sum, ← muSum_def, Finset.prod_pow_eq_pow_sum]
  rw [poissonVecMeasure_prod_real_singleton, poissonVecMeasure_prod_real_singleton, h1d q.1,
    h1d q.2]
  have hexp : Real.exp (t * muSum μ) * Real.exp (t * muSum μ) = Real.exp (2 * t * muSum μ) := by
    rw [← Real.exp_add]
    ring_nf
  have hpow : (1 - t) ^ (∑ i : Fin n, q.1 i) * (1 - t) ^ (∑ i : Fin n, q.2 i) =
      (1 - t) ^ totalCount q := by
    rw [← pow_add, totalCount_def]
  calc
    Real.exp (t * muSum μ) * (1 - t) ^ (∑ i : Fin n, q.1 i) *
        (poissonVecMeasure μ).real {q.1} *
        (Real.exp (t * muSum μ) * (1 - t) ^ (∑ i : Fin n, q.2 i) *
          (poissonVecMeasure μ).real {q.2}) =
      (Real.exp (t * muSum μ) * Real.exp (t * muSum μ)) *
        ((1 - t) ^ (∑ i : Fin n, q.1 i) * (1 - t) ^ (∑ i : Fin n, q.2 i)) *
        ((poissonVecMeasure μ).real {q.1} * (poissonVecMeasure μ).real {q.2}) := by ring
    _ = _ := by rw [hexp, hpow]

private lemma integrable_iff_summable_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) :
    Integrable f P ↔ Summable fun x ↦ P.real {x} * |f x| := by
  have hc : ∀ x : α, P {x} ≠ ∞ := fun x ↦ measure_ne_top P {x}
  have hsum : Measure.sum (fun x : α ↦ P {x} • Measure.dirac x) = P := Measure.sum_smul_dirac P
  conv_lhs => rw [← hsum]
  simpa only [measureReal_def, Real.norm_eq_abs] using integrable_sum_dirac_iff hc (f := f)

/-- Integrability under `Pois(μ) ⊗ Pois(μ)` implies integrability under the mean-shrunken product
law `Pois((1 - t) μ) ⊗ Pois((1 - t) μ)` for every `t ∈ [0, 1]`. -/
theorem integrable_shrunk_of_integrable {n : ℕ} {μ : Fin n → ℝ≥0}
    {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF : Integrable F ((poissonVecMeasure μ).prod (poissonVecMeasure μ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable F
      ((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))) := by
  set P2 := (poissonVecMeasure μ).prod (poissonVecMeasure μ)
  rw [integrable_iff_summable_real_singleton] at hF ⊢
  refine Summable.of_nonneg_of_le (fun q ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
    (fun q ↦ ?_) (hF.mul_left (Real.exp (2 * t * muSum μ)))
  rw [poissonVecMeasure_prod_real_singleton_shrunk μ ht.2 q]
  have hpow : (1 - t) ^ totalCount q ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
  have hmul : Real.exp (2 * t * muSum μ) * (1 - t) ^ totalCount q * (P2.real {q} * |F q|) ≤
      Real.exp (2 * t * muSum μ) * 1 * (P2.real {q} * |F q|) := by
    gcongr
  simpa only [mul_assoc, mul_one] using hmul

/-- Fiberwise power-series representation of a mean-shrunken expectation on `t ∈ [0, 1]`. -/
theorem testError_shrunk_eq_tsum {n : ℕ} {μ : Fin n → ℝ≥0}
    {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF : Integrable F ((poissonVecMeasure μ).prod (poissonVecMeasure μ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ q : (Fin n → ℕ) × (Fin n → ℕ), F q
        ∂((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))) =
      Real.exp (2 * t * muSum μ) *
        ∑' N : ℕ, (∑' q : totalCount ⁻¹' {N},
          ((poissonVecMeasure μ).prod (poissonVecMeasure μ)).real {q.1} * F q.1) *
          (1 - t) ^ N := by
  set P2 := (poissonVecMeasure μ).prod (poissonVecMeasure μ)
  set P2t := (poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))
  have hFt : Integrable F P2t := integrable_shrunk_of_integrable hF ht
  have hF_sum_abs : Summable fun q ↦ P2.real {q} * |F q| :=
    (integrable_iff_summable_real_singleton P2 F).mp hF
  have hpow_sum : Summable fun q ↦ (1 - t) ^ totalCount q * (P2.real {q} * F q) := by
    refine Summable.of_norm_bounded hF_sum_abs fun q ↦ ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    have hpow : (1 - t) ^ totalCount q ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow
      (mul_nonneg measureReal_nonneg (abs_nonneg _))
  rw [integral_countable hFt]
  simp_rw [P2t, smul_eq_mul, poissonVecMeasure_prod_real_singleton_shrunk μ ht.2]
  have hfac : (∑' q : (Fin n → ℕ) × (Fin n → ℕ),
      Real.exp (2 * t * muSum μ) * (1 - t) ^ totalCount q * P2.real {q} * F q) =
      Real.exp (2 * t * muSum μ) *
        ∑' q : (Fin n → ℕ) × (Fin n → ℕ), (1 - t) ^ totalCount q * (P2.real {q} * F q) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    ring
  rw [hfac, hpow_sum.hasSum.tsum_fiberwise totalCount |>.tsum_eq.symm]
  congr 1
  refine tsum_congr fun N ↦ ?_
  have hconst : (fun q : totalCount ⁻¹' {N} ↦ (1 - t) ^ totalCount q.1 * (P2.real {q.1} * F q.1)) =
      fun q : totalCount ⁻¹' {N} ↦ (P2.real {q.1} * F q.1) * (1 - t) ^ N := by
    ext q
    have hq : totalCount q.1 = N := q.2
    rw [hq, mul_comm]
  rw [hconst, tsum_mul_right]

/-! ### Smoothness and derivative of the mean-shrunken target on `[0, 1)` -/

private lemma summable_fiber_coeff_mul_pow {n : ℕ} {μ : Fin n → ℝ≥0}
    {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF0 : Integrable F ((poissonVecMeasure μ).prod (poissonVecMeasure μ)))
    {m : ℕ} (hFm : Integrable (fun q ↦ F q * (totalCount q : ℝ) ^ m)
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) :
    Summable fun N : ℕ ↦
      |∑' q : totalCount ⁻¹' {N},
          ((poissonVecMeasure μ).prod (poissonVecMeasure μ)).real {q.1} * F q.1| *
        (N : ℝ) ^ m := by
  set P2 := (poissonVecMeasure μ).prod (poissonVecMeasure μ)
  have hF0_abs : Summable fun q ↦ P2.real {q} * |F q| :=
    (integrable_iff_summable_real_singleton P2 F).mp hF0
  have hFm_abs : Summable fun q ↦ P2.real {q} * |F q * (totalCount q : ℝ) ^ m| :=
    (integrable_iff_summable_real_singleton P2 _).mp hFm
  have hfib_sum : Summable fun N : ℕ ↦
      ∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * |F q.1 * (totalCount q.1 : ℝ) ^ m| :=
    (hFm_abs.hasSum.tsum_fiberwise totalCount).summable
  refine Summable.of_nonneg_of_le (fun N ↦ mul_nonneg (abs_nonneg _) (by positivity))
    (fun N ↦ ?_) hfib_sum
  have hnorm_sub : Summable fun q : totalCount ⁻¹' {N} ↦ ‖P2.real {q.1} * F q.1‖ := by
    have hsub := hF0_abs.subtype (fun q ↦ q ∈ totalCount ⁻¹' {N})
    simpa only [Function.comp_def, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg] using hsub
  have htri : |∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * F q.1| ≤
      ∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * |F q.1| := by
    simpa only [Real.norm_eq_abs, norm_mul, abs_of_nonneg measureReal_nonneg] using
      norm_tsum_le_tsum_norm hnorm_sub
  have hmul_le : |∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * F q.1| * (N : ℝ) ^ m ≤
      (∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * |F q.1|) * (N : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right htri (by positivity)
  refine hmul_le.trans_eq ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun q ↦ ?_
  have hq : totalCount q.1 = N := q.2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (totalCount q.1 : ℝ) ^ m), hq]
  ring

private lemma hasDerivWithinAt_tsum_of_Ico {u : ℕ → ℝ} (hu : Summable u)
    {g g' : ℕ → ℝ → ℝ}
    (hg : ∀ N t, t ∈ Ico (0 : ℝ) 1 → HasDerivAt (g N) (g' N t) t)
    (hg' : ∀ N t, t ∈ Ico (0 : ℝ) 1 → ‖g' N t‖ ≤ u N)
    (hg_sum : ∀ t ∈ Ico (0 : ℝ) 1, Summable fun N ↦ g N t)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∑' N, g N x) (∑' N, g' N t) (Ico (0 : ℝ) 1) t := by
  have hg'_sum : ∀ x ∈ Ico (0 : ℝ) 1, Summable fun N ↦ g' N x := fun x hx ↦
    Summable.of_norm_bounded hu fun N ↦ hg' N x hx
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hu (ε / 8) (by positivity)
  have hu_nn : ∀ N, 0 ≤ u N := fun N ↦ (norm_nonneg (g' N t)).trans (hg' N t ht)
  have hu_tail : ∑' N : {N : ℕ // N ∉ s}, u N.1 ≤ ε / 8 := by
    refine Real.tsum_le_of_sum_le (fun N ↦ hu_nn N.1) fun r ↦ ?_
    have hdisj : Disjoint (r.image Subtype.val) s := by
      rw [Finset.disjoint_left]
      intro a ha had
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact b.2 had
    have hr := hs (r.image Subtype.val) hdisj
    rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)] at hr
    have hnn : 0 ≤ ∑ N ∈ r, u N.1 := Finset.sum_nonneg fun N _ ↦ hu_nn N.1
    rw [Real.norm_of_nonneg hnn] at hr
    exact hr.le
  have hfin : HasDerivAt (fun x ↦ ∑ N ∈ s, g N x) (∑ N ∈ s, g' N t) t := by
    simpa only [Finset.sum_fn] using HasDerivAt.sum fun N _ ↦ hg N t ht
  have hfin_lim := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto.mp (hfin.hasDerivWithinAt (s := Ico (0 : ℝ) 1)))
    (ε / 8) (by positivity)
  obtain ⟨δ, hδ, hδ_bound⟩ := hfin_lim
  refine ⟨δ, hδ, fun y hy hydist ↦ ?_⟩
  have hgt_sub : ∀ x ∈ Ico (0 : ℝ) 1,
      (∑ N ∈ s, g N x) + ∑' N : {N : ℕ // N ∉ s}, g N.1 x = ∑' N, g N x := fun x hx ↦
    (hg_sum x hx).sum_add_tsum_compl
  have hg't_sub :
      (∑ N ∈ s, g' N t) + ∑' N : {N : ℕ // N ∉ s}, g' N.1 t = ∑' N, g' N t :=
    (hg'_sum t ht).sum_add_tsum_compl
  have hdiff_split :
      (∑' N, g N y) - (∑' N, g N t) - (y - t) • (∑' N, g' N t) =
        ((∑ N ∈ s, g N y) - (∑ N ∈ s, g N t) - (y - t) • (∑ N ∈ s, g' N t)) +
          ((∑' N : {N : ℕ // N ∉ s}, g N.1 y) - (∑' N : {N : ℕ // N ∉ s}, g N.1 t)) -
          (y - t) • (∑' N : {N : ℕ // N ∉ s}, g' N.1 t) := by
    rw [← hgt_sub y hy, ← hgt_sub t ht, ← hg't_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have htail_g :
      ‖(∑' N : {N : ℕ // N ∉ s}, g N.1 y) - (∑' N : {N : ℕ // N ∉ s}, g N.1 t)‖ ≤
        (ε / 8) * ‖y - t‖ := by
    have hsy := (hg_sum y hy).subtype (fun N : ℕ ↦ N ∉ s)
    have hst := (hg_sum t ht).subtype (fun N : ℕ ↦ N ∉ s)
    have hsdiff : HasSum (fun N : {N : ℕ // N ∉ s} ↦ g N.1 y - g N.1 t)
        ((∑' N : {N : ℕ // N ∉ s}, g N.1 y) - (∑' N : {N : ℕ // N ∉ s}, g N.1 t)) :=
      hsy.hasSum.sub hst.hasSum
    refine le_of_tendsto hsdiff.norm (Eventually.of_forall fun r ↦ ?_)
    let Fr : ℝ → ℝ := fun x ↦ ∑ N ∈ r, g N.1 x
    have hFr_deriv : ∀ x ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt Fr (∑ N ∈ r, g' N.1 x) (Ico (0 : ℝ) 1) x := fun x hx ↦
      HasDerivWithinAt.fun_sum fun N _ ↦ (hg N.1 x hx).hasDerivWithinAt
    have hFr_bound : ∀ x ∈ Ico (0 : ℝ) 1, ‖∑ N ∈ r, g' N.1 x‖ ≤ ε / 8 := by
      intro x hx
      refine (norm_sum_le r fun N ↦ g' N.1 x).trans ?_
      refine (Finset.sum_le_sum fun N _ ↦ hg' N.1 x hx).trans ?_
      exact (Summable.sum_le_tsum r (fun N _ ↦ hu_nn N.1)
        (hu.subtype fun N : ℕ ↦ N ∉ s)).trans hu_tail
    have hmvt := (convex_Ico (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hFr_deriv hFr_bound ht hy
    simpa only [Fr, Finset.sum_sub_distrib] using hmvt
  have htail_g' : ‖(y - t) • ∑' N : {N : ℕ // N ∉ s}, g' N.1 t‖ ≤ (ε / 8) * ‖y - t‖ := by
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hst' : Summable fun N : {N : ℕ // N ∉ s} ↦ ‖g' N.1 t‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ hg' N.1 t ht)
        (hu.subtype fun N : ℕ ↦ N ∉ s)
    have hle : ∑' N : {N : ℕ // N ∉ s}, ‖g' N.1 t‖ ≤ ∑' N : {N : ℕ // N ∉ s}, u N.1 :=
      hst'.tsum_le_tsum (fun N ↦ hg' N.1 t ht) (hu.subtype fun N : ℕ ↦ N ∉ s)
    exact (norm_tsum_le_tsum_norm hst').trans (hle.trans hu_tail)
  have hfin_est :
      ‖y - t‖⁻¹ * ‖(∑ N ∈ s, g N y) - (∑ N ∈ s, g N t) - (y - t) • (∑ N ∈ s, g' N t)‖ <
        ε / 8 := by
    simpa only [dist_zero_right, norm_mul, norm_inv, norm_norm] using hδ_bound hy hydist
  have hfin_mul :
      ‖(∑ N ∈ s, g N y) - (∑ N ∈ s, g N t) - (y - t) • (∑ N ∈ s, g' N t)‖ ≤
        (ε / 8) * ‖y - t‖ := by
    by_cases hyt : y = t
    · subst hyt; simp
    · have hpos : 0 < ‖y - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyt)
      calc
        ‖(∑ N ∈ s, g N y) - (∑ N ∈ s, g N t) - (y - t) • (∑ N ∈ s, g' N t)‖ =
            ‖y - t‖ * (‖y - t‖⁻¹ *
              ‖(∑ N ∈ s, g N y) - (∑ N ∈ s, g N t) - (y - t) • (∑ N ∈ s, g' N t)‖) := by
          field_simp [hpos.ne']
        _ ≤ ‖y - t‖ * (ε / 8) := mul_le_mul_of_nonneg_left hfin_est.le hpos.le
        _ = (ε / 8) * ‖y - t‖ := mul_comm _ _
  have htotal :
      ‖(∑' N, g N y) - (∑' N, g N t) - (y - t) • (∑' N, g' N t)‖ ≤
        (3 * ε / 8) * ‖y - t‖ := by
    set A := (∑ N ∈ s, g N y) - (∑ N ∈ s, g N t) - (y - t) • (∑ N ∈ s, g' N t)
    set B := (∑' N : {N : ℕ // N ∉ s}, g N.1 y) - (∑' N : {N : ℕ // N ∉ s}, g N.1 t)
    set C := (y - t) • (∑' N : {N : ℕ // N ∉ s}, g' N.1 t)
    rw [hdiff_split]
    have h1 : ‖A + B - C‖ ≤ ‖A + B‖ + ‖C‖ := norm_sub_le (A + B) C
    have h2 : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
    linarith
  by_cases hyt : y = t
  · subst hyt; simpa [dist_zero_right] using hε
  · have hpos : 0 < ‖y - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyt)
    simp only [dist_zero_right, norm_mul, norm_inv, norm_norm]
    have hmul : ‖y - t‖⁻¹ * ‖(∑' N, g N y) - (∑' N, g N t) - (y - t) • (∑' N, g' N t)‖ ≤
        3 * ε / 8 := by
      calc
        ‖y - t‖⁻¹ * ‖(∑' N, g N y) - (∑' N, g N t) - (y - t) • (∑' N, g' N t)‖ ≤
            ‖y - t‖⁻¹ * ((3 * ε / 8) * ‖y - t‖) :=
          mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hpos.le)
        _ = 3 * ε / 8 := by field_simp [hpos.ne']
    exact hmul.trans_lt (by linarith)

private def shiftCoeff (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  -((N + 1 : ℕ) : ℝ) * a (N + 1)

private lemma summable_shiftCoeff {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ m ≤ k + 1, Summable fun N : ℕ ↦ |a N| * (N : ℝ) ^ m) :
    ∀ m ≤ k, Summable fun N : ℕ ↦ |shiftCoeff a N| * (N : ℝ) ^ m := by
  intro m hm
  have ha_succ : Summable fun N : ℕ ↦ |a (N + 1)| * ((N + 1 : ℕ) : ℝ) ^ (m + 1) :=
    (summable_nat_add_iff 1).mpr (ha (m + 1) (Nat.add_le_add_right hm 1))
  refine Summable.of_nonneg_of_le (fun N ↦ mul_nonneg (abs_nonneg _) (by positivity))
    (fun N ↦ ?_) ha_succ
  rw [shiftCoeff, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle : (N : ℝ) ^ m ≤ ((N + 1 : ℕ) : ℝ) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ N) m
  calc
    ((N + 1 : ℕ) : ℝ) * |a (N + 1)| * (N : ℝ) ^ m ≤
        ((N + 1 : ℕ) : ℝ) * |a (N + 1)| * ((N + 1 : ℕ) : ℝ) ^ m := by
      gcongr
    _ = |a (N + 1)| * ((N + 1 : ℕ) : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      ring

private lemma hasDerivWithinAt_powerSeries_one_sub_Ico {a : ℕ → ℝ}
    (ha0 : Summable fun N : ℕ ↦ |a N|)
    (ha1 : Summable fun N : ℕ ↦ |a N| * (N : ℝ))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ ∑' N : ℕ, a N * (1 - x) ^ N)
      (∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N) (Ico (0 : ℝ) 1) t := by
  let g : ℕ → ℝ → ℝ := fun N x ↦ a N * (1 - x) ^ N
  let g' : ℕ → ℝ → ℝ := fun N x ↦ if N = 0 then 0 else -(N : ℝ) * a N * (1 - x) ^ (N - 1)
  have hg : ∀ N x, x ∈ Ico (0 : ℝ) 1 → HasDerivAt (g N) (g' N x) x := by
    intro N x _
    cases N with
    | zero =>
      simpa [g, g'] using hasDerivAt_const x (a 0)
    | succ M =>
      have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
        simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hpow : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (M + 1))
          (((M + 1 : ℕ) : ℝ) * (1 - x) ^ M * (-1)) x := by
        simpa using hsub.fun_pow (M + 1)
      convert hpow.const_mul (a (M + 1)) using 1
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hg' : ∀ N x, x ∈ Ico (0 : ℝ) 1 → ‖g' N x‖ ≤ |a N| * (N : ℝ) := by
    intro N x hx
    cases N with
    | zero =>
      simp [g']
    | succ M =>
      have hpow : |(1 - x) ^ M| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) M)]
        exact pow_le_one₀ (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1)
      rw [Real.norm_eq_abs]
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        abs_mul, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (M + 1))]
      calc
        ((M + 1 : ℕ) : ℝ) * |a (M + 1)| * |(1 - x) ^ M| ≤
            ((M + 1 : ℕ) : ℝ) * |a (M + 1)| * 1 := by
          gcongr
        _ = |a (M + 1)| * ((M + 1 : ℕ) : ℝ) := by ring
  have hg_sum : ∀ x ∈ Ico (0 : ℝ) 1, Summable fun N ↦ g N x := by
    intro x hx
    refine Summable.of_norm_bounded ha0 fun N ↦ ?_
    have hpow : |(1 - x) ^ N| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) N)]
      exact pow_le_one₀ (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1)
    rw [Real.norm_eq_abs]
    simp only [g, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hd := hasDerivWithinAt_tsum_of_Ico ha1 hg hg' hg_sum ht
  have hg't_sum : Summable fun N ↦ g' N t :=
    Summable.of_norm_bounded ha1 fun N ↦ hg' N t ht
  have hsum_shift : (∑' N : ℕ, g' N t) = ∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N := by
    rw [hg't_sum.tsum_eq_zero_add]
    have hg0 : g' 0 t = 0 := by simp [g']
    rw [hg0, zero_add]
    refine tsum_congr fun M ↦ ?_
    simp only [g', shiftCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
  exact hd.congr_deriv hsum_shift

private lemma contDiffOn_powerSeries_one_sub_Ico (k : ℕ) :
    ∀ a : ℕ → ℝ, (∀ m ≤ k, Summable fun N : ℕ ↦ |a N| * (N : ℝ) ^ m) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ ∑' N : ℕ, a N * (1 - t) ^ N) (Ico (0 : ℝ) 1) := by
  induction k with
  | zero =>
    intro a ha
    rw [Nat.cast_zero, contDiffOn_zero]
    have ha0 : Summable fun N : ℕ ↦ |a N| := by simpa using ha 0 le_rfl
    refine continuousOn_tsum (fun N ↦ ?_) ha0 fun N t ht ↦ ?_
    · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow N)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) N)]
      have hpow : (1 - t) ^ N ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr ht.2.le) (sub_le_self 1 ht.1)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  | succ k ih =>
    intro a ha
    have ha0 : Summable fun N : ℕ ↦ |a N| := by simpa using ha 0 (Nat.zero_le _)
    have ha1 : Summable fun N : ℕ ↦ |a N| * (N : ℝ) := by
      simpa using ha 1 (Nat.succ_le_succ (Nat.zero_le k))
    have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ ↦ ∑' N : ℕ, a N * (1 - x) ^ N)
          (∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N) (Ico (0 : ℝ) 1) t :=
      fun t ht ↦ hasDerivWithinAt_powerSeries_one_sub_Ico ha0 ha1 ht
    have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ ∑' N : ℕ, a N * (1 - x) ^ N) (Ico (0 : ℝ) 1) :=
      fun t ht ↦ (hderiv t ht).differentiableWithinAt
    have hderiv_eq : ∀ t ∈ Ico (0 : ℝ) 1,
        derivWithin (fun x : ℝ ↦ ∑' N : ℕ, a N * (1 - x) ^ N) (Ico (0 : ℝ) 1) t =
          ∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N :=
      fun t ht ↦ (hderiv t ht).derivWithin (uniqueDiffOn_Ico (0 : ℝ) 1 t ht)
    have hcont_deriv : ContDiffOn ℝ (k : WithTop ℕ∞)
        (derivWithin (fun x : ℝ ↦ ∑' N : ℕ, a N * (1 - x) ^ N) (Ico (0 : ℝ) 1)) (Ico (0 : ℝ) 1) :=
      (ih (shiftCoeff a) (summable_shiftCoeff ha)).congr hderiv_eq
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico (0 : ℝ) 1)]
    exact ⟨hdiff, fun h ↦ absurd h (by simp), hcont_deriv⟩

/-- **Smoothness of mean-shrunken Poisson expectations** (`prop:test_error_p_smoothness`):
if `F(Y, \tilde Y) ⟨Y + \tilde Y, 1_n⟩^m` is integrable under `Pois(μ) ⊗ Pois(μ)` for all
`m ≤ k`, then `t ↦ E[F(Y_t, \tilde Y_t)]` has `k` continuous derivatives on `[0, 1)`. -/
theorem contDiffOn_testError_shrunk_Ico {n : ℕ} (k : ℕ) {μ : Fin n → ℝ≥0}
    {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF : ∀ m ≤ k, Integrable (fun q ↦ F q * (totalCount q : ℝ) ^ m)
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) :
    ContDiffOn ℝ (k : WithTop ℕ∞)
      (fun t : ℝ ↦ ∫ q : (Fin n → ℕ) × (Fin n → ℕ), F q
        ∂((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))))
      (Ico (0 : ℝ) 1) := by
  set P2 := (poissonVecMeasure μ).prod (poissonVecMeasure μ)
  have hF0 : Integrable F P2 := by simpa using hF 0 (Nat.zero_le k)
  let a : ℕ → ℝ := fun N ↦ ∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * F q.1
  have ha : ∀ m ≤ k, Summable fun N : ℕ ↦ |a N| * (N : ℝ) ^ m := fun m hm ↦
    summable_fiber_coeff_mul_pow hF0 (hF m hm)
  have hexp : ContDiffOn ℝ (k : WithTop ℕ∞)
      (fun t : ℝ ↦ Real.exp (2 * t * muSum μ)) (Ico (0 : ℝ) 1) := by
    have hlin : ContDiff ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ 2 * t * muSum μ) :=
      ((contDiff_const (c := (2 : ℝ))).mul contDiff_id).mul contDiff_const
    exact (Real.contDiff_exp.comp hlin).contDiffOn
  have hmul : ContDiffOn ℝ (k : WithTop ℕ∞)
      (fun t : ℝ ↦ Real.exp (2 * t * muSum μ) * ∑' N : ℕ, a N * (1 - t) ^ N) (Ico (0 : ℝ) 1) :=
    hexp.mul (contDiffOn_powerSeries_one_sub_Ico k a ha)
  refine hmul.congr fun t ht ↦ ?_
  exact testError_shrunk_eq_tsum hF0 ⟨ht.1, ht.2.le⟩

/-- **Smoothness of the mean-shrunken test error** (`prop:test_error_p_smoothness`):
if `D_φ(\tilde Y, g(Y)) ⟨\tilde Y + Y, 1_n⟩^m` is integrable under `Pois(μ) ⊗ Pois(μ)` for
all `m ≤ k`, then `t ↦ Err_t(g)` has `k` continuous derivatives on `[0, 1)`. -/
theorem testError_shrunk_contDiffOn {n : ℕ} (k : ℕ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ m ≤ k, Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
        bregmanDivergence φ (natVecToEuclid q.2) (g q.1) * (totalCount q : ℝ) ^ m)
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) :
    ContDiffOn ℝ (k : WithTop ℕ∞)
      (fun t : ℝ ↦ testError φ (shrunkRate μ t) g) (Ico (0 : ℝ) 1) := by
  simpa only [testError_def] using contDiffOn_testError_shrunk_Ico k hF

/-- Continuity of `t ↦ testError φ (shrunkRate μ t) g` on `[0, 1)` when `Err(g)` is finite
(`prop:test_error_p_smoothness`, `k = 0`). -/
theorem continuousOn_testError_shrunk_Ico {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hF : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
        bregmanDivergence φ (natVecToEuclid q.2) (g q.1))
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) :
    ContinuousOn (fun t : ℝ ↦ testError φ (shrunkRate μ t) g) (Ico (0 : ℝ) 1) := by
  rw [← contDiffOn_zero (𝕜 := ℝ)]
  refine testError_shrunk_contDiffOn 0 fun m hm ↦ ?_
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  simpa only [pow_zero, mul_one] using hF

/-- Right-hand continuity of the mean-shrunken test error at `t = 0`: `Err_t(g) → Err(g)` as
`t → 0⁺` (`prop:test_error_p_smoothness`, `k = 0`). -/
theorem tendsto_testError_shrunk_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hF : Integrable (fun q : (Fin n → ℕ) × (Fin n → ℕ) ↦
        bregmanDivergence φ (natVecToEuclid q.2) (g q.1))
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) :
    Tendsto (fun t : ℝ ↦ testError φ (shrunkRate μ t) g) (𝓝[Ico (0 : ℝ) 1] 0)
      (𝓝 (testError φ μ g)) := by
  have hcont := (continuousOn_testError_shrunk_Ico hF) (0 : ℝ) ⟨le_rfl, zero_lt_one⟩
  simpa only [shrunkRate_zero] using hcont.tendsto

/-- Explicit first derivative formula for mean-shrunken Poisson expectations on `[0, 1)`
(`app:test_error_p_smoothness`, `paper.tex:1449–1450`). -/
theorem hasDerivWithinAt_testError_shrunk {n : ℕ} {μ : Fin n → ℝ≥0}
    {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF0 : Integrable F ((poissonVecMeasure μ).prod (poissonVecMeasure μ)))
    (hF1 : Integrable (fun q ↦ F q * (totalCount q : ℝ))
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ ↦ ∫ q, F q
        ∂((poissonVecMeasure (shrunkRate μ s)).prod (poissonVecMeasure (shrunkRate μ s))))
      (2 * muSum μ * ∫ q, F q
          ∂((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))) -
        (1 - t)⁻¹ * ∫ q, F q * (totalCount q : ℝ)
          ∂((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))))
      (Ico (0 : ℝ) 1) t := by
  set P2 := (poissonVecMeasure μ).prod (poissonVecMeasure μ)
  let a : ℕ → ℝ := fun N ↦ ∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * F q.1
  have ha0 : Summable fun N : ℕ ↦ |a N| := by
    simpa only [pow_zero, mul_one] using
      summable_fiber_coeff_mul_pow (m := 0) hF0 (by simpa only [pow_zero, mul_one] using hF0)
  have ha1 : Summable fun N : ℕ ↦ |a N| * (N : ℝ) := by
    simpa only [pow_one] using
      summable_fiber_coeff_mul_pow (m := 1) hF0 (by simpa only [pow_one] using hF1)
  have hS : HasDerivWithinAt (fun s : ℝ ↦ ∑' N : ℕ, a N * (1 - s) ^ N)
      (∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N) (Ico (0 : ℝ) 1) t :=
    hasDerivWithinAt_powerSeries_one_sub_Ico ha0 ha1 ht
  have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (2 * s * muSum μ))
      (Real.exp (2 * t * muSum μ) * (2 * muSum μ)) (Ico (0 : ℝ) 1) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * muSum μ) (2 * muSum μ) t := by
      convert (((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const (muSum μ)) using 1
      ring
    exact (hlin.exp).hasDerivWithinAt
  have hmul := hexp.mul hS
  have hcongr : HasDerivWithinAt
      (fun s : ℝ ↦ ∫ q, F q
        ∂((poissonVecMeasure (shrunkRate μ s)).prod (poissonVecMeasure (shrunkRate μ s))))
      (Real.exp (2 * t * muSum μ) * (2 * muSum μ) * (∑' N : ℕ, a N * (1 - t) ^ N) +
        Real.exp (2 * t * muSum μ) * (∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N))
      (Ico (0 : ℝ) 1) t :=
    hmul.congr_of_mem (fun s hs ↦ testError_shrunk_eq_tsum hF0 ⟨hs.1, hs.2.le⟩) ht
  refine hcongr.congr_deriv ?_
  have hEt : ∫ q, F q
      ∂((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))) =
      Real.exp (2 * t * muSum μ) * ∑' N : ℕ, a N * (1 - t) ^ N :=
    testError_shrunk_eq_tsum hF0 ⟨ht.1, ht.2.le⟩
  have hEt1 : ∫ q, F q * (totalCount q : ℝ)
      ∂((poissonVecMeasure (shrunkRate μ t)).prod (poissonVecMeasure (shrunkRate μ t))) =
      Real.exp (2 * t * muSum μ) *
        ∑' N : ℕ, (∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * (F q.1 * (totalCount q.1 : ℝ))) *
          (1 - t) ^ N :=
    testError_shrunk_eq_tsum hF1 ⟨ht.1, ht.2.le⟩
  have ha_sum : ∀ N : ℕ,
      (∑' q : totalCount ⁻¹' {N}, P2.real {q.1} * (F q.1 * (totalCount q.1 : ℝ))) =
        a N * (N : ℝ) := by
    intro N
    have hq_eq : (fun q : totalCount ⁻¹' {N} ↦ P2.real {q.1} * (F q.1 * (totalCount q.1 : ℝ))) =
        fun q : totalCount ⁻¹' {N} ↦ (P2.real {q.1} * F q.1) * (N : ℝ) := by
      ext q
      rw [q.2, mul_assoc]
    rw [hq_eq, tsum_mul_right]
  simp_rw [ha_sum] at hEt1
  have h1t : (1 - t) ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hN1_sum : Summable fun N : ℕ ↦ a N * (N : ℝ) * (1 - t) ^ N := by
    refine Summable.of_norm_bounded ha1 fun N ↦ ?_
    have hpow : |(1 - t) ^ N| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) N)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2.le) (sub_le_self 1 ht.1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg N))
  have hshift_eq : (∑' N : ℕ, shiftCoeff a N * (1 - t) ^ N) =
      -(1 - t)⁻¹ * ∑' N : ℕ, a N * (N : ℝ) * (1 - t) ^ N := by
    rw [hN1_sum.tsum_eq_zero_add]
    have h0 : a 0 * ((0 : ℕ) : ℝ) * (1 - t) ^ 0 = 0 := by simp
    rw [h0, zero_add, ← tsum_mul_left]
    refine tsum_congr fun M ↦ ?_
    rw [shiftCoeff, pow_succ]
    field_simp [h1t]
  rw [hEt, hEt1, hshift_eq]
  ring

/-! ### Binomial thinning expectations in the `p → 0⁺` limit -/

/-- Under `Measure.pi (fun i ↦ binomial (y i) p)`, every function `f : (Fin n → ℕ) → ℝ` is
integrable because the measure is finitely supported on `∏ i, [0, y i]`. -/
theorem integrable_pi_binomial {n : ℕ} (y : Fin n → ℕ) (p : unitInterval)
    (f : (Fin n → ℕ) → ℝ) :
    Integrable f (Measure.pi fun i ↦ binomial (y i) p) := by
  set B := Measure.pi fun i : Fin n ↦ binomial (y i) p
  set S : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.Iic (y i)
  rw [integrable_iff_summable_real_singleton]
  refine (Finset.summable_compl_iff S).mp ?_
  have hzero : (fun ω : {ω : Fin n → ℕ // ω ∉ S} ↦ B.real {ω.1} * |f ω.1|) = 0 := by
    ext ⟨ω, hω⟩
    have hex : ∃ i : Fin n, y i < ω i := by
      by_contra hle; push Not at hle
      exact hω (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hle i))
    obtain ⟨i, hi⟩ := hex
    have hpi : ({ω} : Set (Fin n → ℕ)) = Set.pi Set.univ fun j ↦ ({ω j} : Set ℕ) := by
      ext z; simp [funext_iff]
    have hBi : (binomial (y i) p).real {ω i} = 0 := by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hi]; simp
    have hB0 : B.real {ω} = 0 := by
      rw [measureReal_def, hpi, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa only [measureReal_def] using hBi
    dsimp only [Pi.zero_apply]
    rw [hB0, zero_mul]
  rw [hzero]
  exact summable_zero

/-- Explicit finite-sum evaluation of `∫ ω, f ω ∂Measure.pi (fun i ↦ binomial (y i) p)` over the
coordinate box `∏ i, [0, y i]`. -/
theorem integral_pi_binomial {n : ℕ} (y : Fin n → ℕ) (p : unitInterval)
    (f : (Fin n → ℕ) → ℝ) :
    ∫ ω : Fin n → ℕ, f ω ∂(Measure.pi fun i ↦ binomial (y i) p) =
      ∑ ω ∈ Fintype.piFinset (fun i ↦ Finset.Iic (y i)),
        (∏ i : Fin n,
          ((y i).choose (ω i) : ℝ) * (p : ℝ) ^ (ω i) * (1 - (p : ℝ)) ^ (y i - ω i)) * f ω := by
  set B := Measure.pi fun i : Fin n ↦ binomial (y i) p
  have hB_sing : ∀ ω : Fin n → ℕ, B.real {ω} =
      ∏ i : Fin n, ((y i).choose (ω i) : ℝ) * (p : ℝ) ^ (ω i) * (1 - (p : ℝ)) ^ (y i - ω i) := by
    intro ω
    have hpi : ({ω} : Set (Fin n → ℕ)) = Set.pi Set.univ fun j ↦ ({ω j} : Set ℕ) := by
      ext z; simp [funext_iff]
    rw [measureReal_def, hpi, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← measureReal_def, binomial_real_singleton]
  rw [integral_countable (integrable_pi_binomial y p f)]
  change (∑' ω : Fin n → ℕ, B.real {ω} • f ω) = _
  simp_rw [smul_eq_mul, hB_sing]
  refine tsum_eq_sum fun ω hω ↦ ?_
  have hex : ∃ i : Fin n, y i < ω i := by
    by_contra hle; push Not at hle
    exact hω (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hle i))
  obtain ⟨i, hi⟩ := hex
  have hzero : ((y i).choose (ω i) : ℝ) * (p : ℝ) ^ (ω i) * (1 - (p : ℝ)) ^ (y i - ω i) = 0 := by
    rw [Nat.choose_eq_zero_of_lt hi]; simp
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_mul]

/-- **Limiting binomial expectation, part (a)** (`lem:limiting_inner_prod` part (a), `unitInterval`
parameter): as `p → 0` in `unitInterval`, `E[h(y - ω)] → h(y)`. -/
theorem limiting_inner_prod_zero_unitInterval {n : ℕ} (h : (Fin n → ℕ) → ℝ) (y : Fin n → ℕ) :
    Tendsto
      (fun p : unitInterval ↦
        ∫ ω : Fin n → ℕ, h (y - ω) ∂(Measure.pi fun i ↦ binomial (y i) p))
      (𝓝 (0 : unitInterval)) (𝓝 (h y)) := by
  set S : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.Iic (y i)
  let T : (Fin n → ℕ) → ℝ → ℝ := fun ω r ↦
    (∏ i : Fin n, ((y i).choose (ω i) : ℝ) * r ^ (ω i) * (1 - r) ^ (y i - ω i)) * h (y - ω)
  have heq : (fun p : unitInterval ↦
      ∫ ω : Fin n → ℕ, h (y - ω) ∂(Measure.pi fun i ↦ binomial (y i) p)) =
      fun p : unitInterval ↦ ∑ ω ∈ S, T ω (p : ℝ) :=
    funext fun p ↦ integral_pi_binomial y p (fun ω ↦ h (y - ω))
  rw [heq]
  have hcont : Continuous fun p : unitInterval ↦ ∑ ω ∈ S, T ω (p : ℝ) := by
    refine continuous_finsetSum S fun ω _ ↦ Continuous.mul ?_ continuous_const
    refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
    exact ((continuous_const.mul (continuous_subtype_val.pow (ω i))).mul
      ((continuous_const.sub continuous_subtype_val).pow (y i - ω i)))
  have hval : (∑ ω ∈ S, T ω ((0 : unitInterval) : ℝ)) = h y := by
    have h0_mem : (0 : Fin n → ℕ) ∈ S :=
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (Nat.zero_le (y i))
    rw [Finset.sum_eq_single (0 : Fin n → ℕ)]
    · have hsub0 : y - (0 : Fin n → ℕ) = y := funext fun j ↦ Nat.sub_zero (y j)
      simp [T, hsub0]
    · intro ω _ hω0
      have hex : ∃ i : Fin n, ω i ≠ 0 := by
        by_contra hzero; push Not at hzero; exact hω0 (funext hzero)
      obtain ⟨i, hi⟩ := hex
      have hterm0 : ((y i).choose (ω i) : ℝ) * (0 : ℝ) ^ (ω i) *
          (1 - (0 : ℝ)) ^ (y i - ω i) = 0 := by rw [zero_pow hi]; simp
      simp only [T, Set.Icc.coe_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hterm0, zero_mul]
    · intro hnot; exact absurd h0_mem hnot
  simpa only [hval] using hcont.tendsto (0 : unitInterval)

/-- **Limiting binomial expectation, part (a)** (`lem:limiting_inner_prod` part (a)): as `p → 0⁺`,
`E[h(y - ω)] → h(y)` for `ω ~ Binom(y, p)`. -/
theorem limiting_inner_prod_zero {n : ℕ} (h : (Fin n → ℕ) → ℝ) (y : Fin n → ℕ) :
    Tendsto
      (fun p : ℝ ↦
        ∫ ω : Fin n → ℕ, h (y - ω)
          ∂(Measure.pi fun i ↦ binomial (y i) (projIcc 0 1 zero_le_one p)))
      (𝓝[>] (0 : ℝ)) (𝓝 (h y)) := by
  have hproj : Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[>] (0 : ℝ)) (𝓝 (0 : unitInterval)) := by
    refine (continuous_projIcc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans ?_
    simp [projIcc_left]
  exact (limiting_inner_prod_zero_unitInterval h y).comp hproj

/-- **Limiting binomial expectation, part (b)** (`lem:limiting_inner_prod` part (b), `unitInterval`
parameter): as `p → 0⁺` in `unitInterval`,
`((1 - p) / p) * E[ω_i * h(y - ω)] → y_i * h(y - e_i)`. -/
theorem limiting_inner_prod_single_unitInterval {n : ℕ} (h : (Fin n → ℕ) → ℝ) (y : Fin n → ℕ)
    (i : Fin n) :
    Tendsto
      (fun p : unitInterval ↦
        ((1 - (p : ℝ)) / (p : ℝ)) *
          ∫ ω : Fin n → ℕ, (ω i : ℝ) * h (y - ω) ∂(Measure.pi fun j ↦ binomial (y j) p))
      (𝓝[>] (0 : unitInterval)) (𝓝 ((y i : ℝ) * h (shiftDownCount y i))) := by
  set S : Finset (Fin n → ℕ) := Fintype.piFinset fun j ↦ Finset.Iic (y j)
  let U : (Fin n → ℕ) → ℝ → ℝ := fun ω r ↦
    if ω i = 0 then 0
    else (1 - r) * (r ^ (ω i - 1) * ∏ j ∈ Finset.univ.erase i, r ^ (ω j)) *
      (∏ j : Fin n, ((y j).choose (ω j) : ℝ) * (1 - r) ^ (y j - ω j)) *
      ((ω i : ℝ) * h (y - ω))
  have hev : (fun p : unitInterval ↦
      ((1 - (p : ℝ)) / (p : ℝ)) *
        ∫ ω : Fin n → ℕ, (ω i : ℝ) * h (y - ω) ∂(Measure.pi fun j ↦ binomial (y j) p)) =ᶠ[
      𝓝[>] (0 : unitInterval)]
      fun p : unitInterval ↦ ∑ ω ∈ S, U ω (p : ℝ) := by
    refine Eventually.mono self_mem_nhdsWithin fun p hp ↦ ?_
    dsimp only
    have hp_pos : (0 : ℝ) < (p : ℝ) := hp
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    rw [integral_pi_binomial y p (fun ω ↦ (ω i : ℝ) * h (y - ω)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hωi : ω i = 0
    · simp [U, hωi]
    · simp only [U, hωi, ↓reduceIte]
      have hpow_split : (∏ j : Fin n, (p : ℝ) ^ (ω j)) =
          (p : ℝ) ^ (ω i) * ∏ j ∈ Finset.univ.erase i, (p : ℝ) ^ (ω j) :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ (p : ℝ) ^ (ω j)) (Finset.mem_univ i)).symm
      have hprod_split : (∏ j : Fin n,
          ((y j).choose (ω j) : ℝ) * (p : ℝ) ^ (ω j) * (1 - (p : ℝ)) ^ (y j - ω j)) =
          (∏ j : Fin n, (p : ℝ) ^ (ω j)) *
            ∏ j : Fin n, ((y j).choose (ω j) : ℝ) * (1 - (p : ℝ)) ^ (y j - ω j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ by ring
      have hsub1 : (ω i - 1) + 1 = ω i := Nat.sub_add_cancel (Nat.pos_of_ne_zero hωi)
      have hcancel : ((1 - (p : ℝ)) / (p : ℝ)) * (p : ℝ) ^ (ω i) =
          (1 - (p : ℝ)) * (p : ℝ) ^ (ω i - 1) := by
        conv_lhs => rw [← hsub1, pow_succ]
        field_simp [hp_ne]
      rw [hprod_split, hpow_split]
      calc
        ((1 - (p : ℝ)) / (p : ℝ)) *
            ((p : ℝ) ^ (ω i) * (∏ j ∈ Finset.univ.erase i, (p : ℝ) ^ (ω j)) *
              (∏ j : Fin n, ((y j).choose (ω j) : ℝ) * (1 - (p : ℝ)) ^ (y j - ω j)) *
              ((ω i : ℝ) * h (y - ω))) =
            (((1 - (p : ℝ)) / (p : ℝ)) * (p : ℝ) ^ (ω i)) *
              (∏ j ∈ Finset.univ.erase i, (p : ℝ) ^ (ω j)) *
              (∏ j : Fin n, ((y j).choose (ω j) : ℝ) * (1 - (p : ℝ)) ^ (y j - ω j)) *
              ((ω i : ℝ) * h (y - ω)) := by ring
        _ = _ := by rw [hcancel]; ring
  have hcont : Continuous fun p : unitInterval ↦ ∑ ω ∈ S, U ω (p : ℝ) := by
    refine continuous_finsetSum S fun ω _ ↦ ?_
    by_cases hωi : ω i = 0
    · simp [U, hωi, continuous_const]
    · simp only [U, hωi, ↓reduceIte]
      refine Continuous.mul ?_ continuous_const
      refine Continuous.mul ?_ ?_
      · refine (continuous_const.sub continuous_subtype_val).mul ?_
        refine (continuous_subtype_val.pow (ω i - 1)).mul ?_
        exact continuous_finsetProd _ fun j _ ↦ continuous_subtype_val.pow (ω j)
      · refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
        exact continuous_const.mul ((continuous_const.sub continuous_subtype_val).pow (y j - ω j))
  have hval : (∑ ω ∈ S, U ω ((0 : unitInterval) : ℝ)) = (y i : ℝ) * h (shiftDownCount y i) := by
    by_cases hyi : y i = 0
    · have hzero : ∀ ω ∈ S, U ω ((0 : unitInterval) : ℝ) = 0 := by
        intro ω hω
        have hle : ω i ≤ y i := Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hω i)
        have hωi : ω i = 0 := Nat.le_zero.mp (hle.trans hyi.le)
        simp [U, hωi]
      rw [Finset.sum_eq_zero hzero, hyi, Nat.cast_zero, zero_mul]
    · have hyi_pos : 1 ≤ y i := Nat.pos_of_ne_zero hyi
      let ei : Fin n → ℕ := Pi.single i (1 : ℕ)
      have hei_mem : ei ∈ S := by
        refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Iic.mpr ?_
        by_cases hji : j = i
        · subst hji
          simpa [ei] using hyi_pos
        · simp [ei, hji]
      have hshift_eq : y - ei = shiftDownCount y i := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [ei, shiftDownCount_apply_self]
        · simp [ei, shiftDownCount_apply_ne, hji]
      rw [Finset.sum_eq_single ei]
      · simp only [U, ei, Pi.single_eq_same, one_ne_zero, ↓reduceIte, Set.Icc.coe_zero, sub_zero,
          Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
        have hprod_erase :
            (∏ j ∈ Finset.univ.erase i, (0 : ℝ) ^ (ei j)) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [ei, Pi.single_eq_of_ne hji]
        have hprod_choose : (∏ j : Fin n,
            ((y j).choose (ei j) : ℝ) * (1 : ℝ) ^ (y j - ei j)) = (y i : ℝ) := by
          simp only [one_pow, mul_one]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hrest :
              (∏ j ∈ Finset.univ.erase i, ((y j).choose (ei j) : ℝ)) = 1 := by
            refine Finset.prod_eq_one fun j hj ↦ ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [ei, Pi.single_eq_of_ne hji]
          rw [hrest, mul_one, show ei i = 1 by simp [ei], Nat.choose_one_right]
        change ((∏ j ∈ Finset.univ.erase i, (0 : ℝ) ^ (ei j)) *
            ∏ j : Fin n, ((y j).choose (ei j) : ℝ) * (1 : ℝ) ^ (y j - ei j)) * h (y - ei) = _
        rw [hprod_erase, one_mul, hprod_choose, hshift_eq]
      · intro ω _ hωei
        by_cases hωi : ω i = 0
        · simp [U, hωi]
        · simp only [U, hωi, ↓reduceIte, Set.Icc.coe_zero, sub_zero, one_mul]
          by_cases hωi1 : ω i = 1
          · have hne : ∃ j : Fin n, j ≠ i ∧ ω j ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hωei
              ext j
              by_cases hji : j = i
              · subst hji
                simp [ei, hωi1]
              · simp [ei, hji, hall j hji]
            obtain ⟨j, hji, hj0⟩ := hne
            have hprod0 : (∏ k ∈ Finset.univ.erase i, (0 : ℝ) ^ (ω k)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (zero_pow hj0)
            rw [hprod0, mul_zero, zero_mul, zero_mul]
          · have hge2 : ω i - 1 ≠ 0 := by omega
            rw [zero_pow hge2, zero_mul, zero_mul, zero_mul]
      · intro hnot
        exact absurd hei_mem hnot
  refine Tendsto.congr' hev.symm ?_
  exact ((hcont.tendsto (0 : unitInterval)).mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 hval)

/-- **Limiting binomial expectation, part (b)** (`lem:limiting_inner_prod` part (b)): as `p → 0⁺`,
`((1 - p) / p) * E[ω_i * h(y - ω)] → y_i * h(y - e_i)` for `ω ~ Binom(y, p)`. -/
theorem limiting_inner_prod_single {n : ℕ} (h : (Fin n → ℕ) → ℝ) (y : Fin n → ℕ) (i : Fin n) :
    Tendsto
      (fun p : ℝ ↦
        ((1 - p) / p) *
          ∫ ω : Fin n → ℕ, (ω i : ℝ) * h (y - ω)
            ∂(Measure.pi fun j ↦ binomial (y j) (projIcc 0 1 zero_le_one p)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((y i : ℝ) * h (shiftDownCount y i))) := by
  have hproj_mem : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 := by
    have hlt : Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds zero_lt_one
    have hiio : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds hlt
    exact inter_mem self_mem_nhdsWithin hiio
  have hev : (fun p : ℝ ↦
      ((1 - p) / p) *
        ∫ ω : Fin n → ℕ, (ω i : ℝ) * h (y - ω)
          ∂(Measure.pi fun j ↦ binomial (y j) (projIcc 0 1 zero_le_one p))) =ᶠ[
      𝓝[>] (0 : ℝ)]
      fun p : ℝ ↦
        ((1 - ((projIcc 0 1 zero_le_one p : unitInterval) : ℝ)) /
            ((projIcc 0 1 zero_le_one p : unitInterval) : ℝ)) *
          ∫ ω : Fin n → ℕ, (ω i : ℝ) * h (y - ω)
            ∂(Measure.pi fun j ↦ binomial (y j) (projIcc 0 1 zero_le_one p)) := by
    refine hproj_mem.mono fun p hp ↦ ?_
    dsimp only
    have hcoe : ((projIcc (0 : ℝ) 1 zero_le_one p : unitInterval) : ℝ) = p :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp))
    rw [hcoe]
  have hproj_tend :
      Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : unitInterval)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · refine (continuous_projIcc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans ?_
      simp [projIcc_left]
    · refine hproj_mem.mono fun p hp ↦ ?_
      change (0 : ℝ) < (projIcc (0 : ℝ) 1 zero_le_one p : unitInterval)
      rw [congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp))]
      exact hp.1
  exact Tendsto.congr' hev.symm ((limiting_inner_prod_single_unitInterval h y i).comp hproj_tend)

/-! ### Infinite-bootstrap CB estimator and its noiseless limit -/

/-- The infinite-bootstrap coupled bootstrap estimator (`eq:cb_bregman_inf`):
`CB_p^∞(g)(y) = E[D_φ((1 - p)/p * ω, g(y - ω)) + φ(y - ω) - φ((1 - p)/p * ω) | Y = y]`
with `ω_i ~ Binom(y_i, p)` independently. -/
def cbInfEstimator {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval) (y : Fin n → ℕ) : ℝ :=
  ∫ ω : Fin n → ℕ,
    (bregmanDivergence φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ))
        (g (y - ω)) +
      φ (natVecToEuclid (y - ω)) -
      φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ)))
    ∂(Measure.pi fun i ↦ binomial (y i) p)

/-- Definitional unfolding of `cbInfEstimator`. -/
theorem cbInfEstimator_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval) (y : Fin n → ℕ) :
    cbInfEstimator φ g p y =
      ∫ ω : Fin n → ℕ,
        (bregmanDivergence φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ))
            (g (y - ω)) +
          φ (natVecToEuclid (y - ω)) -
          φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ)))
        ∂(Measure.pi fun i ↦ binomial (y i) p) :=
  rfl

/-- Algebraic cancellation of `φ((1 - p)/p * ω)` inside `cbInfEstimator` (`paper.tex:1553–1564`),
decomposing `CB_p^∞(g)(y)` into the `y - ω` Bregman term and the scaled coordinate inner
products. -/
theorem cbInfEstimator_eq_bregman_split {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval) (y : Fin n → ℕ) :
    cbInfEstimator φ g p y =
      (∫ ω : Fin n → ℕ,
          (bregmanDivergence φ (natVecToEuclid (y - ω)) (g (y - ω)) +
            ∑ i : Fin n, ((y - ω) i : ℝ) * partialDeriv φ i (g (y - ω)))
          ∂(Measure.pi fun i ↦ binomial (y i) p)) -
        ∑ i : Fin n, ((1 - (p : ℝ)) / (p : ℝ)) *
          ∫ ω : Fin n → ℕ, (ω i : ℝ) * partialDeriv φ i (g (y - ω))
            ∂(Measure.pi fun i ↦ binomial (y i) p) := by
  let f₁ : (Fin n → ℕ) → ℝ := fun ω ↦
    bregmanDivergence φ (natVecToEuclid (y - ω)) (g (y - ω)) +
      ∑ i : Fin n, ((y - ω) i : ℝ) * partialDeriv φ i (g (y - ω))
  let f₂ : (Fin n → ℕ) → ℝ := fun ω ↦
    ∑ i : Fin n, ((1 - (p : ℝ)) / (p : ℝ)) * ((ω i : ℝ) * partialDeriv φ i (g (y - ω)))
  have hpt : ∀ ω : Fin n → ℕ,
      (bregmanDivergence φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ))
          (g (y - ω)) +
        φ (natVecToEuclid (y - ω)) -
        φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ))) =
      f₁ ω - f₂ ω := by
    intro ω
    simp only [f₁, f₂, bregmanDivergence_eq_sum, natVecToEuclid_apply,
      mul_sub, Finset.sum_sub_distrib]
    have hsum_eq : (∑ i : Fin n,
        partialDeriv φ i (g (y - ω)) * (((1 - (p : ℝ)) / (p : ℝ)) * (ω i : ℝ))) =
        ∑ i : Fin n, ((1 - (p : ℝ)) / (p : ℝ)) * ((ω i : ℝ) * partialDeriv φ i (g (y - ω))) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_y : (∑ i : Fin n, partialDeriv φ i (g (y - ω)) * ((y - ω) i : ℝ)) =
        ∑ i : Fin n, ((y - ω) i : ℝ) * partialDeriv φ i (g (y - ω)) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum_eq, hsum_y]
    ring
  rw [cbInfEstimator_def]
  simp_rw [hpt]
  rw [integral_sub (integrable_pi_binomial y p f₁) (integrable_pi_binomial y p f₂)]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_pi_binomial y p _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

/-- **Noiseless limit of the infinite-bootstrap CB estimator** (`thm:noiseless_limit`,
`eq:cb_noiseless`, `unitInterval` parameter): pointwise for every `y : Fin n → ℕ`,
`CB_p^∞(g)(y) → UE(g)(y)` as `p → 0⁺` in `unitInterval`. -/
theorem tendsto_cbInfEstimator_noiseless_unitInterval {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n))
    (y : Fin n → ℕ) :
    Tendsto (fun p : unitInterval ↦ cbInfEstimator φ g p y)
      (𝓝[>] (0 : unitInterval)) (𝓝 (ueEstimator φ g y)) := by
  have heq : (fun p : unitInterval ↦ cbInfEstimator φ g p y) =
      fun p : unitInterval ↦
        (∫ ω : Fin n → ℕ,
            (bregmanDivergence φ (natVecToEuclid (y - ω)) (g (y - ω)) +
              ∑ i : Fin n, ((y - ω) i : ℝ) * partialDeriv φ i (g (y - ω)))
            ∂(Measure.pi fun i ↦ binomial (y i) p)) -
          ∑ i : Fin n, ((1 - (p : ℝ)) / (p : ℝ)) *
            ∫ ω : Fin n → ℕ, (ω i : ℝ) * partialDeriv φ i (g (y - ω))
              ∂(Measure.pi fun i ↦ binomial (y i) p) := by
    ext p
    exact cbInfEstimator_eq_bregman_split φ g p y
  rw [heq, ueEstimator_def]
  have ht1 : Tendsto
      (fun p : unitInterval ↦
        ∫ ω : Fin n → ℕ,
          (bregmanDivergence φ (natVecToEuclid (y - ω)) (g (y - ω)) +
            ∑ i : Fin n, ((y - ω) i : ℝ) * partialDeriv φ i (g (y - ω)))
          ∂(Measure.pi fun i ↦ binomial (y i) p))
      (𝓝[>] (0 : unitInterval))
      (𝓝 (bregmanDivergence φ (natVecToEuclid y) (g y) +
        ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y))) :=
    (limiting_inner_prod_zero_unitInterval
      (fun z ↦ bregmanDivergence φ (natVecToEuclid z) (g z) +
        ∑ i : Fin n, (z i : ℝ) * partialDeriv φ i (g z)) y).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto
      (fun p : unitInterval ↦
        ∑ i : Fin n, ((1 - (p : ℝ)) / (p : ℝ)) *
          ∫ ω : Fin n → ℕ, (ω i : ℝ) * partialDeriv φ i (g (y - ω))
            ∂(Measure.pi fun j ↦ binomial (y j) p))
      (𝓝[>] (0 : unitInterval))
      (𝓝 (∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g (shiftDownCount y i)))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      limiting_inner_prod_single_unitInterval (fun z ↦ partialDeriv φ i (g z)) y i
  exact ht1.sub ht2

/-- **Noiseless limit of the infinite-bootstrap CB estimator** (`thm:noiseless_limit`,
`eq:cb_noiseless`): pointwise for every `y : Fin n → ℕ`, `CB_p^∞(g)(y) → UE(g)(y)` as
`p → 0⁺`. -/
theorem tendsto_cbInfEstimator_noiseless {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) :
    Tendsto (fun p : ℝ ↦ cbInfEstimator φ g (projIcc 0 1 zero_le_one p) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (ueEstimator φ g y)) := by
  have hproj_mem : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hproj_tend :
      Tendsto (projIcc (0 : ℝ) 1 zero_le_one) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : unitInterval)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · refine (continuous_projIcc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans ?_
      simp [projIcc_left]
    · refine hproj_mem.mono fun p hp ↦ ?_
      change (0 : ℝ) < (projIcc (0 : ℝ) 1 zero_le_one p : unitInterval)
      rw [congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp))]
      exact hp.1
  exact (tendsto_cbInfEstimator_noiseless_unitInterval φ g y).comp hproj_tend

/-- Almost-sure noiseless limit (`thm:noiseless_limit`, `eq:cb_noiseless`): under `Y ~ Pois(μ)`,
`lim_{p → 0⁺} CB_p^∞(g)(Y) = UE(g)(Y)` almost surely. -/
theorem ae_tendsto_cbInfEstimator_noiseless {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Fin n → ℝ≥0) (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y : Fin n → ℕ ∂poissonVecMeasure μ,
      Tendsto (fun p : ℝ ↦ cbInfEstimator φ g (projIcc 0 1 zero_le_one p) y)
        (𝓝[>] (0 : ℝ)) (𝓝 (ueEstimator φ g y)) :=
  ae_of_all _ fun y ↦ tendsto_cbInfEstimator_noiseless φ g y

/-- Noiseless limit for coordinatewise separable potentials (`thm:noiseless_limit`, literal
`eq:ue_bregman`): when `φ` is separable on `s` and `g` takes values in `s`, `CB_p^∞(g)(y)`
converges to `ueEstimatorLit φ g y` as `p → 0⁺`. -/
theorem tendsto_cbInfEstimator_noiseless_of_separable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hφ : IsSeparablePotential φ s) {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ z : Fin n → ℕ, g z ∈ s) (y : Fin n → ℕ) :
    Tendsto (fun p : ℝ ↦ cbInfEstimator φ g (projIcc 0 1 zero_le_one p) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (ueEstimatorLit φ g y)) := by
  rw [ueEstimatorLit_eq_ueEstimator_of_separable hφ g y fun i ↦ hg (shiftDownCount y i)]
  exact tendsto_cbInfEstimator_noiseless φ g y

/-- Unbiasedness of the noiseless limit (`thm:noiseless_limit`): for `Y ~ Pois(μ)`, the
pointwise limit `lim_{p → 0⁺} CB_p^∞(g)(Y)` exists everywhere, equals `UE(g)(Y)`, and has
expectation equal to `testError φ μ g` under the `ueEstimator` integrability hypotheses. -/
theorem integral_tendsto_cbInfEstimator_noiseless {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hφY : Integrable (fun y : Fin n → ℕ ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ))
    (hφg : Integrable (fun y : Fin n → ℕ ↦ φ (g y)) (poissonVecMeasure μ))
    (hgg : Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ))
    (hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y))
      (poissonVecMeasure μ))
    (hgradY : ∀ i : Fin n,
      Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure μ)) :
    (∀ y : Fin n → ℕ,
      Tendsto (fun p : ℝ ↦ cbInfEstimator φ g (projIcc 0 1 zero_le_one p) y)
        (𝓝[>] (0 : ℝ)) (𝓝 (ueEstimator φ g y))) ∧
      ∫ y : Fin n → ℕ, ueEstimator φ g y ∂poissonVecMeasure μ = testError φ μ g :=
  ⟨fun y ↦ tendsto_cbInfEstimator_noiseless φ g y,
    integral_ueEstimator hφY hφg hgg hgrad hgradY⟩

end Papers.arxiv_2212_01943

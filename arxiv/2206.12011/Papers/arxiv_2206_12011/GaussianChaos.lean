module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.Moments.Pi

/-!
# Subexponential Concentration and Gaussian Chaos

This module formalizes the subexponential concentration framework, the Laurent–Massart lower tail
inequality for weighted chi-squared sums, the Gaussian chaos upper tail inequality for symmetric
Gaussian quadratic forms, and the quadratic-linear and bivariate Gaussian moment-generating
function identities under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.IsSubexponential`: subexponential `(ν, b)` moment-generating
  condition for centered real random variables, with closure under translation, scaling, and
  independent finite sums (`IsSubexponential.add_const`, `IsSubexponential.const_mul`,
  `IsSubexponential.sum_of_iIndepFun`), sub-gamma bridges
  (`IsSubexponential.hasTwoSidedSubGammaMGF`, `isSubexponential_of_hasTwoSidedSubGammaMGF`,
  `isSubexponential_zero_iff_hasTwoSidedSubGammaMGF`,
  `exists_isSubexponential_iff_exists_hasTwoSidedSubGammaMGF`), and Chernoff tail bound
  (`IsSubexponential.measureReal_ge_le`).
* `Papers.arxiv_2206_12011.laurent_massart` and
  `Papers.arxiv_2206_12011.laurent_massart_stdGaussian`: Laurent–Massart lower tail bound for
  nonnegative weighted sums of centered standard normal squares.
* `Papers.arxiv_2206_12011.gaussian_chaos`,
  `Papers.arxiv_2206_12011.gaussian_chaos_subgamma`, and
  `Papers.arxiv_2206_12011.gaussian_chaos_pi`: upper tail concentration bounds for symmetric
  Gaussian quadratic forms decomposed into diagonal and off-diagonal parts.
* `Papers.arxiv_2206_12011.gaussian_mgf`: moment-generating function of a quadratic plus linear
  form `(1 / 2) * ⟪x, R x⟫ + ⟪x, b⟫` under the standard Gaussian measure when `1 - R` is
  positive definite.
* `Papers.arxiv_2206_12011.gaussian_mgf_two` and
  `Papers.arxiv_2206_12011.gaussian_mgf_two_pi`: joint moment-generating function
  `((1 + 2 * a) ^ 2 - b ^ 2) ^ (-d / 2)` for two independent standard Gaussian vectors.

## Source correspondence

* `app-Converse.tex` (Section A.1):
  - `def: subexp`: `IsSubexponential`, `isSubexponential_def`, `isSubexponential_iff`,
    `isSubexponential_iff_inv_of_pos`, `IsSubexponential.measureReal_ge_le`.
  - `laurent-massart`: `laurent_massart`, `laurent_massart_stdGaussian`.
  - `gaussian-chaos`: `gaussian_chaos`, `gaussian_chaos_subgamma`, `gaussian_chaos_pi`.
  - `lemma: gaussian-mgf`: `gaussian_mgf`.
  - `lemma: gaussian-mgf-2`: `gaussian_mgf_two`, `gaussian_mgf_two_pi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2206_12011

/-! ### 1. Subexponential Random Variables -/

section Subexponential

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random variable `X` is subexponential with nonnegative parameters `(ν, b)` under `μ`
if `0 ≤ ν`, `0 ≤ b`, and for every `δ` with `|δ| * b < 1`, `exp (δ * (X - μ[X]))` is
`μ`-integrable with expectation at most `exp (ν ^ 2 * δ ^ 2 / 2)`. -/
def IsSubexponential (X : Ω → ℝ) (ν b : ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  0 ≤ ν ∧ 0 ≤ b ∧
    ∀ δ : ℝ, |δ| * b < 1 →
      Integrable (fun ω => Real.exp (δ * (X ω - μ[X]))) μ ∧
        μ[fun ω => Real.exp (δ * (X ω - μ[X]))] ≤ Real.exp (ν ^ 2 * δ ^ 2 / 2)

/-- Definitional equality for `IsSubexponential`. -/
theorem isSubexponential_def (X : Ω → ℝ) (ν b : ℝ) (μ : Measure Ω) :
    IsSubexponential X ν b μ =
      (0 ≤ ν ∧ 0 ≤ b ∧
        ∀ δ : ℝ, |δ| * b < 1 →
          Integrable (fun ω => Real.exp (δ * (X ω - μ[X]))) μ ∧
            μ[fun ω => Real.exp (δ * (X ω - μ[X]))] ≤ Real.exp (ν ^ 2 * δ ^ 2 / 2)) :=
  rfl

/-- Unfolding characterization of `IsSubexponential`. -/
@[simp, grind =]
theorem isSubexponential_iff (X : Ω → ℝ) (ν b : ℝ) (μ : Measure Ω) :
    IsSubexponential X ν b μ ↔
      0 ≤ ν ∧ 0 ≤ b ∧
        ∀ δ : ℝ, |δ| * b < 1 →
          Integrable (fun ω => Real.exp (δ * (X ω - μ[X]))) μ ∧
            μ[fun ω => Real.exp (δ * (X ω - μ[X]))] ≤ Real.exp (ν ^ 2 * δ ^ 2 / 2) :=
  Iff.rfl

/-- Equivalence with the inverse-threshold domain `|δ| < 1 / b` when `0 < b`. -/
theorem isSubexponential_iff_inv_of_pos {X : Ω → ℝ} {ν b : ℝ} {μ : Measure Ω} (hb : 0 < b) :
    IsSubexponential X ν b μ ↔
      0 ≤ ν ∧
        ∀ δ : ℝ, |δ| < 1 / b →
          Integrable (fun ω => Real.exp (δ * (X ω - μ[X]))) μ ∧
            μ[fun ω => Real.exp (δ * (X ω - μ[X]))] ≤ Real.exp (ν ^ 2 * δ ^ 2 / 2) := by
  rw [isSubexponential_iff]
  simp_rw [lt_div_iff₀ hb]
  exact ⟨fun ⟨hν, _, h⟩ => ⟨hν, h⟩, fun ⟨hν, h⟩ => ⟨hν, hb.le, h⟩⟩

variable {X : Ω → ℝ} {ν b : ℝ} {μ : Measure Ω}

/-- Nonnegativity of the variance parameter `ν` of a subexponential random variable. -/
theorem IsSubexponential.nonneg_nu (h : IsSubexponential X ν b μ) : 0 ≤ ν := h.1

/-- Nonnegativity of the scale parameter `b` of a subexponential random variable. -/
theorem IsSubexponential.nonneg_b (h : IsSubexponential X ν b μ) : 0 ≤ b := h.2.1

/-- Exponential integrability of `δ * (X - μ[X])` when `|δ| * b < 1`. -/
theorem IsSubexponential.integrable_exp_mul (h : IsSubexponential X ν b μ) {δ : ℝ}
    (hδ : |δ| * b < 1) : Integrable (fun ω => Real.exp (δ * (X ω - μ[X]))) μ :=
  (h.2.2 δ hδ).1

/-- Moment-generating function upper bound for `X - μ[X]` when `|δ| * b < 1`. -/
theorem IsSubexponential.mgf_le (h : IsSubexponential X ν b μ) {δ : ℝ}
    (hδ : |δ| * b < 1) :
    μ[fun ω => Real.exp (δ * (X ω - μ[X]))] ≤ Real.exp (ν ^ 2 * δ ^ 2 / 2) :=
  (h.2.2 δ hδ).2

/-- A subexponential random variable is two-sided sub-gamma with parameters `(ν ^ 2, b)` after
centering. -/
theorem IsSubexponential.hasTwoSidedSubGammaMGF (h : IsSubexponential X ν b μ) :
    HasTwoSidedSubGammaMGF (fun ω => X ω - μ[X]) ⟨ν ^ 2, sq_nonneg ν⟩ ⟨b, h.2.1⟩ μ := by
  refine (hasTwoSidedSubGammaMGF_iff_abs (X := fun ω => X ω - μ[X])
    (v := (⟨ν ^ 2, sq_nonneg ν⟩ : ℝ≥0)) (c := (⟨b, h.2.1⟩ : ℝ≥0)) (μ := μ)).mpr ?_
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · change b * |t| < 1 at ht
    exact h.integrable_exp_mul (by simpa [mul_comm] using ht)
  · change b * |t| < 1 at ht
    change mgf (fun ω => X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / (2 * (1 - b * |t|)))
    have hden : 0 < 1 - b * |t| := sub_pos.mpr ht
    have hden_le : 2 * (1 - b * |t|) ≤ 2 := by nlinarith [h.2.1, abs_nonneg t]
    have hmgf : mgf (fun ω => X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) :=
      h.mgf_le (by simpa [mul_comm] using ht)
    refine hmgf.trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- On a probability space, every subexponential random variable is integrable. -/
theorem IsSubexponential.integrable [IsProbabilityMeasure μ] (h : IsSubexponential X ν b μ) :
    Integrable X μ := by
  have hsg := h.hasTwoSidedSubGammaMGF
  have hsub : Integrable (fun ω => X ω - μ[X]) μ := hsg.integrable
  convert hsub.add (integrable_const (μ[X])) using 1
  ext ω
  simp

/-- A centered two-sided sub-gamma random variable with parameters `(v, c)` is subexponential with
parameters `(√(2 * v), 2 * c)`. -/
theorem isSubexponential_of_hasTwoSidedSubGammaMGF {v c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF (fun ω => X ω - μ[X]) v c μ) :
    IsSubexponential X (Real.sqrt (2 * (v : ℝ))) (2 * (c : ℝ)) μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs] at h
  refine ⟨Real.sqrt_nonneg _, by positivity, fun δ hδ => ?_⟩
  have hct : (c : ℝ) * |δ| < 1 := by
    have h2 : 2 * ((c : ℝ) * |δ|) < 1 := by linarith
    nlinarith [c.coe_nonneg, abs_nonneg δ]
  refine ⟨h.1 δ hct, ?_⟩
  have hsq : Real.sqrt (2 * (v : ℝ)) ^ 2 = 2 * (v : ℝ) := Real.sq_sqrt (by positivity)
  refine (h.2 δ hct).trans (Real.exp_le_exp.mpr ?_)
  rw [hsq]
  have hden : 1 ≤ 2 * (1 - (c : ℝ) * |δ|) := by linarith
  calc (v : ℝ) * δ ^ 2 / (2 * (1 - (c : ℝ) * |δ|))
      ≤ (v : ℝ) * δ ^ 2 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
    _ = 2 * (v : ℝ) * δ ^ 2 / 2 := by ring

/-- At scale parameter `b = 0`, subexponentiality is equivalent to centered two-sided sub-gamma MGF
control with scale parameter `0`. -/
theorem isSubexponential_zero_iff_hasTwoSidedSubGammaMGF :
    IsSubexponential X ν 0 μ ↔
      0 ≤ ν ∧ HasTwoSidedSubGammaMGF (fun ω => X ω - μ[X]) ⟨ν ^ 2, sq_nonneg ν⟩ 0 μ := by
  rw [isSubexponential_iff, hasTwoSidedSubGammaMGF_iff_abs (X := fun ω => X ω - μ[X])
    (v := (⟨ν ^ 2, sq_nonneg ν⟩ : ℝ≥0)) (c := (0 : ℝ≥0)) (μ := μ)]
  simp only [NNReal.coe_zero, mul_zero, zero_mul, zero_lt_one,
    forall_true_left, sub_zero, mul_one, mgf]
  refine ⟨fun ⟨hν, _, h⟩ => ⟨hν, fun t => (h t).1, fun t => (h t).2⟩,
    fun ⟨hν, h1, h2⟩ => ⟨hν, le_rfl, fun t => ⟨h1 t, h2 t⟩⟩⟩

/-- Existence of subexponential parameters is equivalent to existence of centered two-sided
sub-gamma parameters. -/
theorem exists_isSubexponential_iff_exists_hasTwoSidedSubGammaMGF :
    (∃ ν b : ℝ, IsSubexponential X ν b μ) ↔
      ∃ v c : ℝ≥0, HasTwoSidedSubGammaMGF (fun ω => X ω - μ[X]) v c μ :=
  ⟨fun ⟨ν, b, h⟩ => ⟨⟨ν ^ 2, sq_nonneg ν⟩, ⟨b, h.2.1⟩, h.hasTwoSidedSubGammaMGF⟩,
    fun ⟨v, c, h⟩ => ⟨Real.sqrt (2 * (v : ℝ)), 2 * (c : ℝ),
      isSubexponential_of_hasTwoSidedSubGammaMGF h⟩⟩

/-- Translation by a constant preserves subexponentiality with the same parameters. -/
theorem IsSubexponential.add_const [IsProbabilityMeasure μ] (h : IsSubexponential X ν b μ)
    (c : ℝ) : IsSubexponential (fun ω => X ω + c) ν b μ := by
  refine ⟨h.1, h.2.1, fun δ hδ => ?_⟩
  have hmean : μ[fun ω => X ω + c] = μ[X] + c := by
    simpa using integral_add h.integrable (integrable_const c)
  have hfun : (fun ω => Real.exp (δ * (X ω + c - μ[fun ω => X ω + c]))) =
      fun ω => Real.exp (δ * (X ω - μ[X])) := by
    ext ω
    rw [hmean]
    ring_nf
  rw [hfun]
  exact h.2.2 δ hδ

/-- Left translation by a constant preserves subexponentiality with the same parameters. -/
theorem IsSubexponential.const_add [IsProbabilityMeasure μ] (h : IsSubexponential X ν b μ)
    (c : ℝ) : IsSubexponential (fun ω => c + X ω) ν b μ := by
  simpa only [add_comm c] using h.add_const c

/-- Scaling a subexponential random variable by `c : ℝ` scales `(ν, b)` to `(|c| * ν, |c| * b)`. -/
theorem IsSubexponential.const_mul (h : IsSubexponential X ν b μ)
    (c : ℝ) : IsSubexponential (fun ω => c * X ω) (|c| * ν) (|c| * b) μ := by
  refine ⟨mul_nonneg (abs_nonneg c) h.1, mul_nonneg (abs_nonneg c) h.2.1, fun δ hδ => ?_⟩
  have hmean : μ[fun ω => c * X ω] = c * μ[X] := integral_const_mul c X
  have hδc : |δ * c| * b < 1 := by
    rw [abs_mul]
    linarith
  have hfun : (fun ω => Real.exp (δ * (c * X ω - μ[fun ω => c * X ω]))) =
      fun ω => Real.exp ((δ * c) * (X ω - μ[X])) := by
    ext ω
    rw [hmean]
    ring_nf
  rw [hfun]
  refine ⟨h.integrable_exp_mul hδc, (h.mgf_le hδc).trans_eq ?_⟩
  congr 1
  rw [show (|c| * ν) ^ 2 = c ^ 2 * ν ^ 2 by rw [mul_pow, sq_abs]]
  ring

/-- Nonnegative scalar multiplication scales `(ν, b)` to `(c * ν, c * b)`. -/
theorem IsSubexponential.const_mul_nonneg (h : IsSubexponential X ν b μ)
    {c : ℝ} (hc : 0 ≤ c) : IsSubexponential (fun ω => c * X ω) (c * ν) (c * b) μ := by
  simpa only [abs_of_nonneg hc] using h.const_mul c

/-- Independent finite sum stability with an explicit uniform scale bound `B`. -/
theorem IsSubexponential.sum_of_iIndepFun_of_le [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν b : ι → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, IsSubexponential (X i) (ν i) (b i) μ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i ∈ s, b i ≤ B) :
    IsSubexponential (fun ω => ∑ i ∈ s, X i ω) (Real.sqrt (∑ i ∈ s, ν i ^ 2)) B μ := by
  refine ⟨Real.sqrt_nonneg _, hB0, fun δ hδ => ?_⟩
  have hmean : μ[fun ω => ∑ i ∈ s, X i ω] = ∑ i ∈ s, μ[X i] :=
    integral_finsetSum s fun i hi => (hX i hi).integrable
  let Y : ι → Ω → ℝ := fun i ω => X i ω - μ[X i]
  have hY_eq : Y = fun i => (fun x => x - μ[X i]) ∘ X i := rfl
  have hY_indep : iIndepFun Y μ := by
    rw [hY_eq]
    exact h_indep.comp (fun i x => x - μ[X i]) fun _ => measurable_id.sub_const _
  have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ :=
    fun i hi => ((hX i hi).integrable.sub (integrable_const _)).aemeasurable
  have hδi : ∀ i ∈ s, |δ| * b i < 1 := fun i hi =>
    (mul_le_mul_of_nonneg_left (hB i hi) (abs_nonneg δ)).trans_lt hδ
  have hY_exp_int : ∀ i ∈ s, Integrable (fun ω => Real.exp (δ * Y i ω)) μ :=
    fun i hi => (hX i hi).integrable_exp_mul (hδi i hi)
  have hfun : (fun ω => Real.exp (δ * ((∑ i ∈ s, X i ω) - μ[fun ω => ∑ i ∈ s, X i ω]))) =
      fun ω => Real.exp (δ * ∑ i ∈ s, Y i ω) := by
    ext ω
    rw [hmean, ← Finset.sum_sub_distrib]
  rw [hfun]
  refine ⟨hY_indep.integrable_exp_mul_sum_of_aemeasurable hY_meas hY_exp_int, ?_⟩
  change mgf (fun ω => ∑ i ∈ s, Y i ω) μ δ ≤ _
  rw [hY_indep.mgf_sum_of_aemeasurable hY_meas]
  have hsq : Real.sqrt (∑ i ∈ s, ν i ^ 2) ^ 2 = ∑ i ∈ s, ν i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (ν i))
  calc ∏ i ∈ s, mgf (Y i) μ δ
      ≤ ∏ i ∈ s, Real.exp (ν i ^ 2 * δ ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i hi => (hX i hi).mgf_le (hδi i hi)
    _ = Real.exp (∑ i ∈ s, ν i ^ 2 * δ ^ 2 / 2) := (Real.exp_sum s _).symm
    _ = Real.exp (Real.sqrt (∑ i ∈ s, ν i ^ 2) ^ 2 * δ ^ 2 / 2) := by
        congr 1
        rw [hsq]
        simp only [Finset.sum_div, Finset.sum_mul]

/-- Independent finite sum stability: if `(X i)` is mutually independent under `μ` and each
`X i` (`i ∈ s`) is `IsSubexponential (X i) (ν i) (b i) μ`, then `∑ i ∈ s, X i` is
`IsSubexponential` with parameters `(√(∑ i ∈ s, ν i ^ 2), max_{i ∈ s} b i)`. -/
theorem IsSubexponential.sum_of_iIndepFun [IsProbabilityMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {ν b : ι → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, IsSubexponential (X i) (ν i) (b i) μ) :
    IsSubexponential (fun ω => ∑ i ∈ s, X i ω) (Real.sqrt (∑ i ∈ s, ν i ^ 2))
      ((s.sup (fun i : ι => Real.toNNReal (b i)) : ℝ≥0) : ℝ) μ := by
  refine IsSubexponential.sum_of_iIndepFun_of_le h_indep hX (NNReal.coe_nonneg _) fun i hi => ?_
  have hle : Real.toNNReal (b i) ≤ s.sup (fun j : ι => Real.toNNReal (b j)) :=
    Finset.le_sup (f := fun j : ι => Real.toNNReal (b j)) hi
  have hcoe : ((Real.toNNReal (b i) : ℝ≥0) : ℝ) ≤
      ((s.sup (fun j : ι => Real.toNNReal (b j)) : ℝ≥0) : ℝ) := hle
  rwa [Real.coe_toNNReal (b i) (hX i hi).2.1] at hcoe

/-- General Chernoff tail bound for subexponential random variables for all `t ≥ 0`. -/
theorem IsSubexponential.measureReal_ge_le_of_nonneg [IsProbabilityMeasure μ]
    (h : IsSubexponential X ν b μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | X ω - μ[X] ≥ t} ≤ Real.exp (-(t / 2) * min (t / ν ^ 2) (1 / b)) := by
  rcases h.1.eq_or_lt with rfl | hν
  · have hmin : min (t / (0 : ℝ) ^ 2) (1 / b) = 0 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      exact min_eq_left (one_div_nonneg.mpr h.2.1)
    rw [hmin, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  rcases h.2.1.eq_or_lt with rfl | hb
  · have hmin : min (t / ν ^ 2) (1 / (0 : ℝ)) = 0 := by
      simp only [div_zero]
      exact min_eq_right (div_nonneg ht (sq_nonneg ν))
    rw [hmin, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  have hchernoff : ∀ δ : ℝ, 0 ≤ δ → δ * b < 1 →
      μ.real {ω | X ω - μ[X] ≥ t} ≤ Real.exp (-(δ * t) + ν ^ 2 * δ ^ 2 / 2) := by
    intro δ hδ0 hδb
    have hδb' : |δ| * b < 1 := by rwa [abs_of_nonneg hδ0]
    refine (measure_ge_le_exp_mul_mgf t hδ0 (h.integrable_exp_mul hδb')).trans ?_
    refine (mul_le_mul_of_nonneg_left (h.mgf_le hδb') (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hcase : t / ν ^ 2 < 1 / b
  · set δ : ℝ := t / ν ^ 2
    have hδ0 : 0 ≤ δ := div_nonneg ht (sq_nonneg ν)
    have hδb : δ * b < 1 := (lt_div_iff₀ hb).mp hcase
    refine (hchernoff δ hδ0 hδb).trans_eq ?_
    rw [min_eq_left hcase.le]
    congr 1
    dsimp [δ]
    field_simp
    ring
  · push Not at hcase
    have hev : ∀ᶠ δ in 𝓝[<] (1 / b),
        μ.real {ω | X ω - μ[X] ≥ t} ≤ Real.exp (-(δ * t) + ν ^ 2 * δ ^ 2 / 2) := by
      filter_upwards [Ioo_mem_nhdsLT (one_div_pos.mpr hb)] with δ hδ
      exact hchernoff δ hδ.1.le ((lt_div_iff₀ hb).mp hδ.2)
    have htend : Tendsto (fun δ : ℝ => Real.exp (-(δ * t) + ν ^ 2 * δ ^ 2 / 2))
        (𝓝[<] (1 / b)) (𝓝 (Real.exp (-((1 / b) * t) + ν ^ 2 * (1 / b) ^ 2 / 2))) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    refine (ge_of_tendsto htend hev).trans (Real.exp_le_exp.mpr ?_)
    rw [min_eq_right hcase]
    have hnu_le : ν ^ 2 / b ≤ t := by
      rw [div_le_iff₀ hb]
      have hmul := mul_le_mul_of_nonneg_right hcase (sq_nonneg ν)
      rw [div_mul_cancel₀ t (sq_pos_of_pos hν).ne'] at hmul
      calc ν ^ 2 = b * ((1 / b) * ν ^ 2) := by field_simp
        _ ≤ b * t := mul_le_mul_of_nonneg_left hmul hb.le
        _ = t * b := by ring
    have hquad : ν ^ 2 * (1 / b) ^ 2 / 2 ≤ t / (2 * b) := by
      calc ν ^ 2 * (1 / b) ^ 2 / 2 = (ν ^ 2 / b) / (2 * b) := by ring
        _ ≤ t / (2 * b) := div_le_div_of_nonneg_right hnu_le (by positivity)
    linarith [show -(t / 2) * (1 / b) = -((1 / b) * t) + t / (2 * b) by ring]

/-- Subexponential Chernoff tail bound (`def: subexp`, `app-Converse.tex`): for `t > 0`,
`μ.real {ω | X ω - μ[X] ≥ t} ≤ exp (-(t / 2) * min (t / ν ^ 2) (1 / b))`. -/
theorem IsSubexponential.measureReal_ge_le [IsProbabilityMeasure μ]
    (h : IsSubexponential X ν b μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω - μ[X] ≥ t} ≤ Real.exp (-(t / 2) * min (t / ν ^ 2) (1 / b)) :=
  h.measureReal_ge_le_of_nonneg ht.le

end Subexponential

/-! ### 2. Laurent–Massart One-Sided Chi-Squared Lower Tail -/

section LaurentMassart

/-- **Laurent–Massart lower tail inequality (`HasLaw` form)**: for a standard Gaussian vector
`g` on `EuclideanSpace ℝ (Fin d)`, nonnegative weights `α : Fin d → ℝ`, and `t > 0`,
`P.real {ω | ∑ i, α i * ((g ω) i ^ 2 - 1) ≤ -t} ≤ exp (-t ^ 2 / (4 * ∑ i, α i ^ 2))`. -/
theorem laurent_massart_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∑ i : Fin d, α i * ((g ω) i ^ 2 - 1) ≤ -t} ≤
      Real.exp (-t ^ 2 / (4 * ∑ i : Fin d, α i ^ 2)) := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  by_cases hsum : ∑ i : Fin d, α i ^ 2 = 0
  · have hα0 : ∀ i : Fin d, α i = 0 := fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (α j)).mp
        hsum i (Finset.mem_univ i))
    have hempty : {ω | ∑ i : Fin d, α i * ((g ω) i ^ 2 - 1) ≤ -t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hα0, zero_mul, Finset.sum_const_zero, mem_empty_iff_false,
        iff_false, not_le]
      linarith
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · have hsum_pos : 0 < ∑ i : Fin d, α i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (α i)) (Ne.symm hsum)
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal α
    have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hα
    have hS_ne : S ≠ 0 := by
      intro hS0
      have hα0 : ∀ i, α i = 0 := fun i => by
        simpa [S] using congr_fun (congr_fun hS0 i) i
      exact hsum (Finset.sum_eq_zero fun i _ => by rw [hα0 i]; norm_num)
    have htr : S.trace = ∑ i : Fin d, α i := by simp [S, Matrix.trace]
    have htr2 : (S * S).trace = ∑ i : Fin d, α i ^ 2 := by
      simp [S, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]
    set u : ℝ := t ^ 2 / (4 * ∑ i : Fin d, α i ^ 2)
    have hu : 0 ≤ u := by positivity
    have htail := hg.measureReal_inner_toEuclideanLin_le_sub_stdGaussian_le hS_psd hS_ne hu
    have hthresh : S.trace - 2 * √((S * S).trace * u) = (∑ i : Fin d, α i) - t := by
      rw [htr, htr2]
      have hsqrt : √((∑ i : Fin d, α i ^ 2) * u) = t / 2 := by
        dsimp [u]
        rw [show (∑ i : Fin d, α i ^ 2) * (t ^ 2 / (4 * ∑ i : Fin d, α i ^ 2)) = (t / 2) ^ 2 by
          field_simp; ring, Real.sqrt_sq (by positivity)]
      rw [hsqrt]
      ring
    have hu_eq : -u = -t ^ 2 / (4 * ∑ i : Fin d, α i ^ 2) := by
      dsimp [u]
      ring
    rw [hthresh, hu_eq] at htail
    refine (le_of_eq ?_).trans htail
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hquad : ⟪g ω, S.toEuclideanLin (g ω)⟫ = ∑ i : Fin d, α i * (g ω) i ^ 2 := by
      simp only [S, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, star_trivial, sq]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsplit : ∑ i : Fin d, α i * ((g ω) i ^ 2 - 1) =
        (∑ i : Fin d, α i * (g ω) i ^ 2) - ∑ i : Fin d, α i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hquad, hsplit]
    constructor <;> intro hω <;> linarith

/-- **Laurent–Massart lower tail inequality**: for i.i.d. standard normal coordinates
`X₁, …, X_d ~ N(0, 1)`, nonnegative weights `α : Fin d → ℝ`, and `t > 0`,
`P.real {x | ∑ i, α i * (x i ^ 2 - 1) ≤ -t} ≤ exp (-t ^ 2 / (4 * ∑ i, α i ^ 2))`. -/
theorem laurent_massart {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1).real
        {x | ∑ i : Fin d, α i * (x i ^ 2 - 1) ≤ -t} ≤
      Real.exp (-t ^ 2 / (4 * ∑ i : Fin d, α i ^ 2)) := by
  have hlaw : HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin d))).symm
  simpa using laurent_massart_stdGaussian hlaw α hα ht

end LaurentMassart

/-! ### 3. Gaussian Chaos Upper Tail -/

section GaussianChaos

open scoped Matrix.Norms.L2Operator

private lemma pi_norm_eq_ciSup_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖f‖ = ⨆ i : ι, |f i| := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simp
  · have hbdd : BddAbove (Set.range fun i : ι => |f i|) :=
      Set.Finite.bddAbove (Set.finite_range _)
    refine le_antisymm ?_ (ciSup_le fun i => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm f i)
    refine (pi_norm_le_iff_of_nonneg (le_ciSup_of_le hbdd (Classical.arbitrary ι)
      (abs_nonneg _))).2 fun i => ?_
    simpa only [Real.norm_eq_abs] using le_ciSup hbdd i

/-- A real diagonal matrix is Hermitian. -/
theorem isHermitian_diagonal_real {ι : Type*} [DecidableEq ι] (v : ι → ℝ) :
    (Matrix.diagonal v).IsHermitian := by
  ext i j
  simp [Matrix.diagonal_apply]
  split_ifs <;> simp_all

private lemma inner_add_matrix_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D O : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (D + O).toEuclideanLin x⟫ = ⟪x, D.toEuclideanLin x⟫ + ⟪x, O.toEuclideanLin x⟫ := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, inner_add_right]

/-- Expectation of a symmetric Gaussian quadratic form under `stdGaussian` equals its trace. -/
theorem integral_inner_toEuclideanLin_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∫ y : EuclideanSpace ℝ ι, ⟪y, A.toEuclideanLin y⟫
        ∂(stdGaussian (EuclideanSpace ℝ ι)) = A.trace := by
  have hsg := hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hA
  have hint : Integrable (fun y : EuclideanSpace ℝ ι =>
      ⟪y, A.toEuclideanLin y⟫ - A.trace) (stdGaussian (EuclideanSpace ℝ ι)) :=
    hsg.integrable
  have hzero : ∫ y : EuclideanSpace ℝ ι, (⟪y, A.toEuclideanLin y⟫ - A.trace)
      ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
    hsg.integral_eq_zero
  have hint_quad : Integrable (fun y : EuclideanSpace ℝ ι =>
      ⟪y, A.toEuclideanLin y⟫) (stdGaussian (EuclideanSpace ℝ ι)) := by
    convert hint.add (integrable_const A.trace) using 1
    ext y
    simp
  rw [integral_sub hint_quad (integrable_const A.trace), integral_const] at hzero
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_eq_zero] at hzero
  exact hzero

private lemma measureReal_half_tail_isHermitian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ ι)).real
        {x | ⟪x, B.toEuclideanLin x⟫ - B.trace ≥ t / 2} ≤
      Real.exp (-t ^ 2 / (16 * (B * B).trace + 8 * ‖B‖ * t)) := by
  have hsg := hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian_of_isHermitian hB
  have htail := hsg.measureReal_ge_le (t := t / 2) (by positivity)
  push_cast at htail
  rw [Real.coe_toNNReal _ hB.trace_mul_self_nonneg] at htail
  refine htail.trans_eq ?_
  congr 1
  rw [neg_div, neg_div]
  congr 1
  rw [div_pow, div_div]
  congr 1
  ring

private lemma exp_subgamma_le_exp_min_chaos {v2 vInf t : ℝ} (hv2 : 0 ≤ v2) (hvInf : 0 ≤ vInf)
    (ht : 0 < t) :
    Real.exp (-t ^ 2 / (16 * v2 + 8 * vInf * t)) ≤
      Real.exp (-(t / 16) * min (t / (2 * v2)) (1 / vInf)) := by
  rcases hv2.eq_or_lt with rfl | hv2_pos
  · have hmin : min (t / 0) (1 / vInf) = 0 := by
      rw [div_zero]
      exact min_eq_left (one_div_nonneg.mpr hvInf)
    simp only [mul_zero]
    rw [hmin, mul_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
  rcases hvInf.eq_or_lt with rfl | hvInf_pos
  · have hmin : min (t / (2 * v2)) (1 / 0) = 0 := by
      rw [div_zero]
      exact min_eq_right (div_nonneg ht.le (by positivity))
    simp only [mul_zero]
    rw [hmin, mul_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
  rw [Real.exp_le_exp]
  set a : ℝ := 32 * v2
  set b : ℝ := 16 * vInf * t
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hden : 16 * v2 + 8 * vInf * t ≤ max a b := by
    dsimp [a, b]
    rcases le_total (16 * v2) (8 * vInf * t) with hle | hle
    · rw [max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left (by linarith)]
      linarith
  have hdiv : t ^ 2 / max a b ≤ t ^ 2 / (16 * v2 + 8 * vInf * t) :=
    div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden
  have hmin_eq : (t / 16) * min (t / (2 * v2)) (1 / vInf) = t ^ 2 / max a b := by
    dsimp [a, b]
    rcases le_total (32 * v2) (16 * vInf * t) with hle | hle
    · have hle' : 1 / vInf ≤ t / (2 * v2) := by
        rw [div_le_div_iff₀ hvInf_pos (by positivity)]
        linarith
      rw [max_eq_right hle, min_eq_right hle']
      field_simp
    · have hle' : t / (2 * v2) ≤ 1 / vInf := by
        rw [div_le_div_iff₀ (by positivity) hvInf_pos]
        linarith
      rw [max_eq_left hle, min_eq_left hle']
      field_simp
      norm_num
  rw [neg_mul, hmin_eq, neg_div]
  exact neg_le_neg hdiv

/-- Off-diagonal part `A - diag(A)` of a square matrix `A`. -/
def chaosOffDiag {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A - Matrix.diagonal A.diag

/-- Defining formula for `chaosOffDiag`. -/
theorem chaosOffDiag_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    chaosOffDiag A = A - Matrix.diagonal A.diag :=
  rfl

/-- Entrywise evaluation of `chaosOffDiag`. -/
@[simp, grind =]
theorem chaosOffDiag_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i j : ι) :
    chaosOffDiag A i j = A i j - Matrix.diagonal A.diag i j :=
  rfl

/-- The off-diagonal part of a Hermitian matrix is Hermitian. -/
theorem isHermitian_chaosOffDiag {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (chaosOffDiag A).IsHermitian :=
  hA.sub (isHermitian_diagonal_real A.diag)

/-- **Gaussian chaos upper tail inequality (sub-gamma form)**: for a symmetric matrix
`A : Matrix ι ι ℝ` decomposed as diagonal plus off-diagonal `O = A - diagonal A.diag`
and `t ≥ 0`,
`P.real {x | ⟪x, A x⟫ - ∫ y, ⟪y, A y⟫ ∂P ≥ t} ≤ exp (-t ^ 2 / (16 * ‖α‖₂² + 8 * ‖α‖_∞ * t)) +
exp (-t ^ 2 / (16 * ‖λ‖₂² + 8 * ‖λ‖_∞ * t))`. -/
theorem gaussian_chaos_subgamma {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    let hO := isHermitian_chaosOffDiag hA
    let P := stdGaussian (EuclideanSpace ℝ ι)
    P.real {x | ⟪x, A.toEuclideanLin x⟫ - ∫ y, ⟪y, A.toEuclideanLin y⟫ ∂P ≥ t} ≤
      Real.exp (-t ^ 2 / (16 * (∑ i : ι, A i i ^ 2) + 8 * (⨆ i : ι, |A i i|) * t)) +
        Real.exp (-t ^ 2 / (16 * (∑ i : ι, hO.eigenvalues i ^ 2) +
          8 * (⨆ i : ι, |hO.eigenvalues i|) * t)) := by
  intro hO P
  let O := chaosOffDiag A
  let D : Matrix ι ι ℝ := Matrix.diagonal A.diag
  have hD : D.IsHermitian := isHermitian_diagonal_real A.diag
  have hA_split : A = D + O := (add_sub_cancel D A).symm
  have hmean : ∫ y, ⟪y, A.toEuclideanLin y⟫ ∂P = A.trace :=
    integral_inner_toEuclideanLin_stdGaussian hA
  have htr_split : A.trace = D.trace + O.trace := by
    conv_lhs => rw [hA_split, Matrix.trace_add]
  have hsub : {x : EuclideanSpace ℝ ι | ⟪x, A.toEuclideanLin x⟫ - A.trace ≥ t} ⊆
      {x | ⟪x, D.toEuclideanLin x⟫ - D.trace ≥ t / 2} ∪
        {x | ⟪x, O.toEuclideanLin x⟫ - O.trace ≥ t / 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, mem_union] at hx ⊢
    have hquad : ⟪x, A.toEuclideanLin x⟫ = ⟪x, D.toEuclideanLin x⟫ + ⟪x, O.toEuclideanLin x⟫ := by
      conv_lhs => rw [hA_split]
      exact inner_add_matrix_toEuclideanLin D O x
    by_contra hnot
    push Not at hnot
    linarith
  rw [hmean]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have hD_tr2 : (D * D).trace = ∑ i : ι, A i i ^ 2 := by
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]
  have hD_norm : ‖D‖ = ⨆ i : ι, |A i i| := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_eq_ciSup_abs]
    rfl
  have hO_tr2 : (O * O).trace = ∑ i : ι, hO.eigenvalues i ^ 2 :=
    hO.trace_mul_self_eq_sum_eigenvalues_sq
  have hO_norm : ‖O‖ = ⨆ i : ι, |hO.eigenvalues i| := by
    rw [hO.l2_opNorm_eq_norm_eigenvalues, pi_norm_eq_ciSup_abs]
  have hD_tail := measureReal_half_tail_isHermitian_le hD ht
  have hO_tail := measureReal_half_tail_isHermitian_le hO ht
  rw [hD_tr2, hD_norm] at hD_tail
  rw [hO_tr2, hO_norm] at hO_tail
  exact add_le_add hD_tail hO_tail

/-- **Gaussian chaos upper tail inequality**: for `X ~ N(0, I)`, symmetric matrix
`A = O + D` where `D = diag(A_{ii})` and `O = A - D` has eigenvalues `λ`, and `t > 0`,
`P.real {x | ⟪x, A x⟫ - ∫ y, ⟪y, A y⟫ ∂P ≥ t} ≤ 2 * exp (-(t / 16) * min (t / (2 * ‖α‖₂²))
(min (1 / ‖α‖_∞) (min (t / (2 * ‖λ‖₂²)) (1 / ‖λ‖_∞))))`. -/
theorem gaussian_chaos {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {t : ℝ} (ht : 0 < t) :
    let hO := isHermitian_chaosOffDiag hA
    let diagNormSq : ℝ := ∑ i : ι, A i i ^ 2
    let diagSupNorm : ℝ := ⨆ i : ι, |A i i|
    let offNormSq : ℝ := ∑ i : ι, hO.eigenvalues i ^ 2
    let offSupNorm : ℝ := ⨆ i : ι, |hO.eigenvalues i|
    let P := stdGaussian (EuclideanSpace ℝ ι)
    P.real {x | ⟪x, A.toEuclideanLin x⟫ - ∫ y, ⟪y, A.toEuclideanLin y⟫ ∂P ≥ t} ≤
      2 * Real.exp (-(t / 16) * min (t / (2 * diagNormSq))
        (min (1 / diagSupNorm) (min (t / (2 * offNormSq)) (1 / offSupNorm)))) := by
  intro hO diagNormSq diagSupNorm offNormSq offSupNorm P
  have hsg := gaussian_chaos_subgamma hA ht.le
  have hdiag_nonneg : 0 ≤ diagNormSq := Finset.sum_nonneg fun i _ => sq_nonneg (A i i)
  have hdiag_inf_nonneg : 0 ≤ diagSupNorm := by
    rcases isEmpty_or_nonempty ι with hempty | hne
    · simp [diagSupNorm]
    · exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (Classical.arbitrary _)
        (abs_nonneg _)
  have hoff_nonneg : 0 ≤ offNormSq :=
    Finset.sum_nonneg fun i _ => sq_nonneg (hO.eigenvalues i)
  have hoff_inf_nonneg : 0 ≤ offSupNorm := by
    rcases isEmpty_or_nonempty ι with hempty | hne
    · simp [offSupNorm]
    · exact le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (Classical.arbitrary _)
        (abs_nonneg _)
  have h1 := exp_subgamma_le_exp_min_chaos hdiag_nonneg hdiag_inf_nonneg ht
  have h2 := exp_subgamma_le_exp_min_chaos hoff_nonneg hoff_inf_nonneg ht
  set m1 : ℝ := min (t / (2 * diagNormSq)) (1 / diagSupNorm)
  set m2 : ℝ := min (t / (2 * offNormSq)) (1 / offSupNorm)
  have ht16 : 0 ≤ t / 16 := by positivity
  have hm1 : Real.exp (-(t / 16) * m1) ≤ Real.exp (-(t / 16) * min m1 m2) := by
    rw [Real.exp_le_exp]
    nlinarith [min_le_left m1 m2]
  have hm2 : Real.exp (-(t / 16) * m2) ≤ Real.exp (-(t / 16) * min m1 m2) := by
    rw [Real.exp_le_exp]
    nlinarith [min_le_right m1 m2]
  have hmin_assoc : min (t / (2 * diagNormSq))
      (min (1 / diagSupNorm) (min (t / (2 * offNormSq)) (1 / offSupNorm))) = min m1 m2 := by
    dsimp [m1, m2]
    rw [min_assoc]
  rw [hmin_assoc]
  linarith

/-- **Gaussian chaos upper tail inequality (`Measure.pi` form)**: coordinatewise version for
`X_i ~ N(0, 1)` (`i : ι`). -/
theorem gaussian_chaos_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {t : ℝ} (ht : 0 < t) :
    let hO := isHermitian_chaosOffDiag hA
    let diagNormSq : ℝ := ∑ i : ι, A i i ^ 2
    let diagSupNorm : ℝ := ⨆ i : ι, |A i i|
    let offNormSq : ℝ := ∑ i : ι, hO.eigenvalues i ^ 2
    let offSupNorm : ℝ := ⨆ i : ι, |hO.eigenvalues i|
    let P := Measure.pi fun _ : ι => gaussianReal 0 1
    P.real {x | (∑ i : ι, ∑ j : ι, x i * (A i j * x j)) -
        ∫ y, (∑ i : ι, ∑ j : ι, y i * (A i j * y j)) ∂P ≥ t} ≤
      2 * Real.exp (-(t / 16) * min (t / (2 * diagNormSq))
        (min (1 / diagSupNorm) (min (t / (2 * offNormSq)) (1 / offSupNorm)))) := by
  intro hO diagNormSq diagSupNorm offNormSq offSupNorm P
  let φ : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  have hφ_meas : Measurable φ := by fun_prop
  have hmap : P.map φ = stdGaussian (EuclideanSpace ℝ ι) := by
    simpa [P, φ] using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ ι)).symm
  have hquad (x : ι → ℝ) :
      ⟪φ x, A.toEuclideanLin (φ x)⟫ = ∑ i : ι, ∑ j : ι, x i * (A i j * x j) := by
    simp [φ, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm, Finset.mul_sum]
  have hint_eq :
      ∫ y, (∑ i : ι, ∑ j : ι, y i * (A i j * y j)) ∂P =
        ∫ z, ⟪z, A.toEuclideanLin z⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hmap, integral_map hφ_meas.aemeasurable (by fun_prop)]
    simp_rw [hquad]
  have hmeas_set : MeasurableSet
      {z : EuclideanSpace ℝ ι |
        ⟪z, A.toEuclideanLin z⟫ -
          ∫ w, ⟪w, A.toEuclideanLin w⟫ ∂(P.map φ) ≥ t} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre : P.real {x | (∑ i : ι, ∑ j : ι, x i * (A i j * x j)) -
        ∫ y, (∑ i : ι, ∑ j : ι, y i * (A i j * y j)) ∂P ≥ t} =
      (P.map φ).real
        {z | ⟪z, A.toEuclideanLin z⟫ -
          ∫ w, ⟪w, A.toEuclideanLin w⟫ ∂(P.map φ) ≥ t} := by
    rw [map_measureReal_apply hφ_meas hmeas_set]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hquad, hint_eq, hmap]
  rw [hpre, hmap]
  exact gaussian_chaos hA ht

end GaussianChaos

/-! ### 4. Quadratic + Linear Gaussian MGF -/

section GaussianMGF

private lemma integrable_and_integral_exp_quad_linear_gaussianReal
    {lam beta : ℝ} (hlam : lam < 1) :
    Integrable (fun u : ℝ => Real.exp ((1 / 2 : ℝ) * lam * u ^ 2 + beta * u))
      (gaussianReal 0 1) ∧
    ∫ u : ℝ, Real.exp ((1 / 2 : ℝ) * lam * u ^ 2 + beta * u) ∂(gaussianReal 0 1) =
      Real.exp (beta ^ 2 / (2 * (1 - lam))) * (1 - lam) ^ (-(1 / 2 : ℝ)) := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam
  set a : ℝ := (1 - lam) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  set m : ℝ := beta / (1 - lam)
  have hcomp (u : ℝ) :
      gaussianPDFReal 0 1 u * Real.exp ((1 / 2 : ℝ) * lam * u ^ 2 + beta * u) =
        ((Real.sqrt (2 * π))⁻¹ * Real.exp (beta ^ 2 / (2 * (1 - lam)))) *
          Real.exp (-a * (u - m) ^ 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have h1_ne : (1 - lam) ≠ 0 := h1.ne'
    have hexp : -(u ^ 2 / 2) + ((1 / 2 : ℝ) * lam * u ^ 2 + beta * u) =
        beta ^ 2 / (2 * (1 - lam)) + -a * (u - m) ^ 2 := by
      dsimp [a, m]
      field_simp
      ring
    rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]
    ring
  have hint_gauss : Integrable (fun u : ℝ => Real.exp (-a * (u - m) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq ha).comp_sub_right m
  have hint_pdf : Integrable
      (fun u : ℝ => gaussianPDFReal 0 1 u • Real.exp ((1 / 2 : ℝ) * lam * u ^ 2 + beta * u))
      volume := by
    simpa only [smul_eq_mul, hcomp] using
      hint_gauss.const_mul ((Real.sqrt (2 * π))⁻¹ * Real.exp (beta ^ 2 / (2 * (1 - lam))))
  refine ⟨(TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mpr hint_pdf, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, hcomp]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) m,
    integral_gaussian a]
  have hdiv : π / a = (2 * π) / (1 - lam) := by dsimp [a]; field_simp
  have hfactor : (Real.sqrt (2 * π))⁻¹ * Real.sqrt (π / a) = (1 - lam) ^ (-(1 / 2 : ℝ)) := by
    rw [hdiv, Real.sqrt_div (by positivity),
      show -(1 / 2 : ℝ) = -(1 / 2) from rfl, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
    have hp : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  calc ((Real.sqrt (2 * π))⁻¹ * Real.exp (beta ^ 2 / (2 * (1 - lam)))) * Real.sqrt (π / a)
      = Real.exp (beta ^ 2 / (2 * (1 - lam))) * ((Real.sqrt (2 * π))⁻¹ * Real.sqrt (π / a)) := by
        ring
    _ = Real.exp (beta ^ 2 / (2 * (1 - lam))) * (1 - lam) ^ (-(1 / 2 : ℝ)) := by rw [hfactor]

private lemma sub_matrix_toEuclideanLin {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma mul_matrix_toEuclideanLin {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Integrability of `exp ((1 / 2) * ⟪x, R x⟫ + ⟪x, b⟫)` under `stdGaussian` when `1 - R` is
positive definite. -/
theorem integrable_exp_half_inner_add_inner_stdGaussian {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsHermitian) (hPos : (1 - R).PosDef) (b : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Real.exp ((1 / 2 : ℝ) * ⟪x, R.toEuclideanLin x⟫ + ⟪x, b⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let v := hR.eigenvectorBasis
  let lam := hR.eigenvalues
  let beta : Fin d → ℝ := fun j => ⟪v j, b⟫
  have hlam : ∀ j : Fin d, lam j < 1 := by
    have h1 := (hR.posDef_one_sub_smul_iff 1).mp (by simpa using hPos)
    intro j
    simpa [lam] using h1 j
  let T : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun c => ∑ j, c j • v j
  have hT_meas : Measurable T := by fun_prop
  have hT_eq : ∀ c : Fin d → ℝ,
      Real.exp ((1 / 2 : ℝ) * ⟪T c, R.toEuclideanLin (T c)⟫ + ⟪T c, b⟫) =
        ∏ j : Fin d, Real.exp ((1 / 2 : ℝ) * lam j * c j ^ 2 + beta j * c j) := by
    intro c
    have hquad : ⟪T c, R.toEuclideanLin (T c)⟫ = ∑ j, lam j * c j ^ 2 := by
      simpa [T, v, lam] using hR.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    have hlin : ⟪T c, b⟫ = ∑ j, c j * beta j := by
      conv_lhs => rw [← v.sum_repr' b]
      simpa [T, v, beta] using v.orthonormal.inner_sum c (fun j => ⟪v j, b⟫) Finset.univ
    rw [hquad, hlin, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hint_pi : Integrable
      (fun c : Fin d → ℝ => ∏ j : Fin d, Real.exp ((1 / 2 : ℝ) * lam j * c j ^ 2 + beta j * c j))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    Integrable.fintype_prod_dep (f := fun j (u : ℝ) =>
      Real.exp ((1 / 2 : ℝ) * lam j * u ^ 2 + beta j * u))
      fun j => (integrable_and_integral_exp_quad_linear_gaussianReal (hlam j)).1
  rw [stdGaussian_eq_map_pi_orthonormalBasis v]
  refine (integrable_map_measure (by fun_prop) hT_meas.aemeasurable).mpr ?_
  simpa only [Function.comp_def, hT_eq] using hint_pi

/-- **Quadratic + linear Gaussian moment-generating function**: for `X ~ N(0, I_d)`, symmetric
`R`, `1 - R` positive definite, and `b : EuclideanSpace ℝ (Fin d)`,
`∫ x, exp ((1 / 2) * ⟪x, R x⟫ + ⟪x, b⟫) ∂P =`
`exp ((1 / 2) * ⟪b, (1 - R)⁻¹ b⟫) * det (1 - R) ^ (-1 / 2)`. -/
theorem gaussian_mgf {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsHermitian)
    (hPos : (1 - R).PosDef) (b : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        Real.exp ((1 / 2 : ℝ) * ⟪x, R.toEuclideanLin x⟫ + ⟪x, b⟫)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      Real.exp ((1 / 2 : ℝ) * ⟪b, (1 - R)⁻¹.toEuclideanLin b⟫) *
        (1 - R).det ^ (-(1 / 2 : ℝ)) := by
  let v := hR.eigenvectorBasis
  let lam := hR.eigenvalues
  let beta : Fin d → ℝ := fun j => ⟪v j, b⟫
  have hlam : ∀ j : Fin d, lam j < 1 := by
    have h1 := (hR.posDef_one_sub_smul_iff 1).mp (by simpa using hPos)
    intro j
    simpa [lam] using h1 j
  let T : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun c => ∑ j, c j • v j
  have hT_meas : Measurable T := by fun_prop
  have hT_eq : ∀ c : Fin d → ℝ,
      Real.exp ((1 / 2 : ℝ) * ⟪T c, R.toEuclideanLin (T c)⟫ + ⟪T c, b⟫) =
        ∏ j : Fin d, Real.exp ((1 / 2 : ℝ) * lam j * c j ^ 2 + beta j * c j) := by
    intro c
    have hquad : ⟪T c, R.toEuclideanLin (T c)⟫ = ∑ j, lam j * c j ^ 2 := by
      simpa [T, v, lam] using hR.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    have hlin : ⟪T c, b⟫ = ∑ j, c j * beta j := by
      conv_lhs => rw [← v.sum_repr' b]
      simpa [T, v, beta] using v.orthonormal.inner_sum c (fun j => ⟪v j, b⟫) Finset.univ
    rw [hquad, hlin, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [stdGaussian_eq_map_pi_orthonormalBasis v,
    integral_map hT_meas.aemeasurable (by fun_prop)]
  simp_rw [hT_eq]
  rw [integral_fintype_prod_eq_prod fun j (u : ℝ) =>
    Real.exp ((1 / 2 : ℝ) * lam j * u ^ 2 + beta j * u)]
  have hprod_1d :
      (∏ j : Fin d, ∫ u : ℝ, Real.exp ((1 / 2 : ℝ) * lam j * u ^ 2 + beta j * u)
          ∂(gaussianReal 0 1)) =
        Real.exp (∑ j : Fin d, beta j ^ 2 / (2 * (1 - lam j))) *
          (∏ j : Fin d, (1 - lam j)) ^ (-(1 / 2 : ℝ)) := by
    have h1d (j : Fin d) :=
      (integrable_and_integral_exp_quad_linear_gaussianReal (beta := beta j) (hlam j)).2
    simp_rw [h1d, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    rw [Real.finsetProd_rpow Finset.univ (fun j => 1 - lam j)
      (fun j _ => (sub_pos.mpr (hlam j)).le) (-(1 / 2 : ℝ))]
  rw [hprod_1d]
  have hdet : (1 - R).det = ∏ j : Fin d, (1 - lam j) := by
    simpa [lam] using hR.det_one_sub_smul 1
  have hinv_mul : (1 - R)⁻¹ * (1 - R) = 1 :=
    Matrix.nonsing_inv_mul (1 - R) (IsUnit.mk0 _ hPos.det_pos.ne')
  have hinv_v : ∀ j : Fin d, (1 - R)⁻¹.toEuclideanLin (v j) = (1 - lam j)⁻¹ • v j := by
    intro j
    have heig_one_sub : (1 - R).toEuclideanLin (v j) = (1 - lam j) • v j := by
      rw [sub_matrix_toEuclideanLin]
      simp [Matrix.toEuclideanLin, v, lam, hR.toEuclideanLin_eigenvectorBasis j, sub_smul]
    have h1 : (1 - lam j) • (1 - R)⁻¹.toEuclideanLin (v j) = v j := by
      calc (1 - lam j) • (1 - R)⁻¹.toEuclideanLin (v j)
          = (1 - R)⁻¹.toEuclideanLin ((1 - lam j) • v j) := by rw [map_smul]
        _ = (1 - R)⁻¹.toEuclideanLin ((1 - R).toEuclideanLin (v j)) := by rw [heig_one_sub]
        _ = ((1 - R)⁻¹ * (1 - R)).toEuclideanLin (v j) :=
            (mul_matrix_toEuclideanLin (1 - R)⁻¹ (1 - R) (v j)).symm
        _ = v j := by simp [hinv_mul, Matrix.toEuclideanLin]
    calc (1 - R)⁻¹.toEuclideanLin (v j)
        = (1 - lam j)⁻¹ • ((1 - lam j) • (1 - R)⁻¹.toEuclideanLin (v j)) := by
          rw [smul_smul, inv_mul_cancel₀ (sub_pos.mpr (hlam j)).ne', one_smul]
      _ = (1 - lam j)⁻¹ • v j := by rw [h1]
  have hinv_b : (1 - R)⁻¹.toEuclideanLin b = ∑ j : Fin d, (beta j / (1 - lam j)) • v j := by
    conv_lhs => rw [← v.sum_repr' b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hinv_v j, smul_smul, div_eq_mul_inv]
  have hinner_b : ⟪b, (1 - R)⁻¹.toEuclideanLin b⟫ = ∑ j : Fin d, beta j ^ 2 / (1 - lam j) := by
    have hb : b = ∑ j, beta j • v j := (v.sum_repr' b).symm
    rw [hinv_b]
    nth_rw 1 [hb]
    rw [v.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [← hdet, hinner_b, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 1 - lam j ≠ 0 := (sub_pos.mpr (hlam j)).ne'
  field_simp

end GaussianMGF

/-! ### 5. Bivariate Quadratic Gaussian MGF -/

section GaussianMGFTwo

private lemma inv_smul_one_matrix {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma toEuclideanLin_smul_one_apply {d : ℕ} (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = c • v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma rpow_natCast_neg_half {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (x ^ d) ^ (-(1 / 2 : ℝ)) = x ^ (-(d : ℝ) / 2) := by
  rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx]
  congr 1
  ring

/-- **Bivariate quadratic Gaussian moment-generating function**: for independent standard Gaussian
vectors `X, Y ~ N(0, I_d)` and `|b| < 1 + 2 * a`,
`∫ p, exp (-a * ‖p.1‖ ^ 2 - a * ‖p.2‖ ^ 2 + b * ⟪p.1, p.2⟫) ∂P =
((1 + 2 * a) ^ 2 - b ^ 2) ^ (-d / 2)`. -/
theorem gaussian_mgf_two {d : ℕ} {a b : ℝ} (hab : |b| < 1 + 2 * a) :
    let P := (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Real.exp (-a * ‖p.1‖ ^ 2 - a * ‖p.2‖ ^ 2 + b * ⟪p.1, p.2⟫) ∂P =
      ((1 + 2 * a) ^ 2 - b ^ 2) ^ (-(d : ℝ) / 2) := by
  intro P
  set μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have h12a : 0 < 1 + 2 * a := lt_of_le_of_lt (abs_nonneg b) hab
  have h12a_b2 : 0 < (1 + 2 * a) ^ 2 - b ^ 2 := by
    nlinarith [abs_nonneg b, sq_abs b]
  let R₁ : Matrix (Fin d) (Fin d) ℝ := (-2 * a) • 1
  have hR₁ : R₁.IsHermitian := by
    ext i j
    simp [R₁, Matrix.one_apply, eq_comm]
  have h1R₁ : 1 - R₁ = (1 + 2 * a) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [R₁, Matrix.one_apply]
    split_ifs <;> ring
  have hPos₁ : (1 - R₁).PosDef := by
    rw [h1R₁]
    exact Matrix.PosDef.one.smul h12a
  have hdet₁ : (1 - R₁).det = (1 + 2 * a) ^ d := by
    rw [h1R₁, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hinv₁ : (1 - R₁)⁻¹ = (1 + 2 * a)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [h1R₁]
    exact inv_smul_one_matrix h12a.ne'
  let c₂ : ℝ := 2 * (-a + b ^ 2 / (2 * (1 + 2 * a)))
  let R₂ : Matrix (Fin d) (Fin d) ℝ := c₂ • 1
  have hR₂ : R₂.IsHermitian := by
    ext i j
    simp [R₂, Matrix.one_apply, eq_comm]
  have hc₂_eq : 1 - c₂ = ((1 + 2 * a) ^ 2 - b ^ 2) / (1 + 2 * a) := by
    dsimp [c₂]
    field_simp
    ring
  have h1R₂ : 1 - R₂ = (((1 + 2 * a) ^ 2 - b ^ 2) / (1 + 2 * a)) •
      (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp [R₂, Matrix.one_apply]
    split_ifs <;> simp [hc₂_eq]
  have hPos₂ : (1 - R₂).PosDef := by
    rw [h1R₂]
    exact Matrix.PosDef.one.smul (div_pos h12a_b2 h12a)
  have hdet₂ : (1 - R₂).det = (((1 + 2 * a) ^ 2 - b ^ 2) / (1 + 2 * a)) ^ d := by
    rw [h1R₂, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hrewrite (x y : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-a * ‖x‖ ^ 2 - a * ‖y‖ ^ 2 + b * ⟪x, y⟫) =
        Real.exp (-a * ‖x‖ ^ 2) *
          Real.exp ((1 / 2 : ℝ) * ⟪y, R₁.toEuclideanLin y⟫ + ⟪y, b • x⟫) := by
    have hquad_y : ⟪y, R₁.toEuclideanLin y⟫ = (-2 * a) * ‖y‖ ^ 2 := by
      rw [toEuclideanLin_smul_one_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    have hinner_yx : ⟪y, b • x⟫ = b * ⟪x, y⟫ := by
      rw [inner_smul_right, real_inner_comm]
    rw [hquad_y, hinner_yx, ← Real.exp_add]
    congr 1
    ring
  have hinner_int (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
        Real.exp (-a * ‖x‖ ^ 2 - a * ‖y‖ ^ 2 + b * ⟪x, y⟫)) μ := by
    simp_rw [hrewrite]
    exact (integrable_exp_half_inner_add_inner_stdGaussian hR₁ hPos₁ (b • x)).const_mul _
  have hinner_val (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y : EuclideanSpace ℝ (Fin d),
          Real.exp (-a * ‖x‖ ^ 2 - a * ‖y‖ ^ 2 + b * ⟪x, y⟫) ∂μ) =
        (1 + 2 * a) ^ (-(d : ℝ) / 2) *
          Real.exp ((1 / 2 : ℝ) * ⟪x, R₂.toEuclideanLin x⟫ + ⟪x, 0⟫) := by
    simp_rw [hrewrite]
    rw [integral_const_mul, gaussian_mgf hR₁ hPos₁ (b • x), hdet₁,
      rpow_natCast_neg_half h12a.le d]
    have hinv_quad : (1 / 2 : ℝ) * ⟪b • x, (1 - R₁)⁻¹.toEuclideanLin (b • x)⟫ =
        (b ^ 2 / (2 * (1 + 2 * a))) * ‖x‖ ^ 2 := by
      rw [hinv₁, toEuclideanLin_smul_one_apply, inner_smul_left, smul_smul, inner_smul_right,
        real_inner_self_eq_norm_sq, conj_trivial]
      field_simp
    have hquad_x : ⟪x, R₂.toEuclideanLin x⟫ = c₂ * ‖x‖ ^ 2 := by
      rw [toEuclideanLin_smul_one_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinv_quad, hquad_x, inner_zero_right, add_zero]
    calc Real.exp (-a * ‖x‖ ^ 2) *
            (Real.exp (b ^ 2 / (2 * (1 + 2 * a)) * ‖x‖ ^ 2) * (1 + 2 * a) ^ (-(d : ℝ) / 2))
        = (1 + 2 * a) ^ (-(d : ℝ) / 2) *
            (Real.exp (-a * ‖x‖ ^ 2) * Real.exp (b ^ 2 / (2 * (1 + 2 * a)) * ‖x‖ ^ 2)) := by
          ring
      _ = (1 + 2 * a) ^ (-(d : ℝ) / 2) * Real.exp (1 / 2 * (c₂ * ‖x‖ ^ 2)) := by
          rw [← Real.exp_add]
          congr 2
          dsimp [c₂]
          ring
  have houter_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ∫ y : EuclideanSpace ℝ (Fin d),
        Real.exp (-a * ‖x‖ ^ 2 - a * ‖y‖ ^ 2 + b * ⟪x, y⟫) ∂μ) μ := by
    simp_rw [hinner_val]
    exact (integrable_exp_half_inner_add_inner_stdGaussian hR₂ hPos₂ 0).const_mul _
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Real.exp (-a * ‖p.1‖ ^ 2 - a * ‖p.2‖ ^ 2 + b * ⟪p.1, p.2⟫)) P := by
    refine (integrable_prod_iff (by fun_prop)).mpr ⟨.of_forall hinner_int, ?_⟩
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using houter_int
  change ∫ p, (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    Real.exp (-a * ‖p.1‖ ^ 2 - a * ‖p.2‖ ^ 2 + b * ⟪p.1, p.2⟫)) p ∂(μ.prod μ) = _
  rw [integral_prod _ hprod_int, integral_congr_ae (.of_forall hinner_val),
    integral_const_mul, gaussian_mgf hR₂ hPos₂ 0, inner_zero_left, mul_zero, Real.exp_zero,
    one_mul, hdet₂, rpow_natCast_neg_half (div_pos h12a_b2 h12a).le d,
    ← Real.mul_rpow h12a.le (div_pos h12a_b2 h12a).le, mul_div_cancel₀ _ h12a.ne']

/-- **Bivariate quadratic Gaussian moment-generating function (`Measure.pi` form)**:
coordinatewise version for `X, Y ~ N(0, I_d)` and `|b| < 1 + 2 * a`. -/
theorem gaussian_mgf_two_pi {d : ℕ} {a b : ℝ} (hab : |b| < 1 + 2 * a) :
    let P₁ := Measure.pi fun _ : Fin d => gaussianReal 0 1
    let P := P₁.prod P₁
    ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        Real.exp (-a * (∑ i : Fin d, p.1 i ^ 2) - a * (∑ i : Fin d, p.2 i ^ 2) +
          b * (∑ i : Fin d, p.1 i * p.2 i)) ∂P =
      ((1 + 2 * a) ^ 2 - b ^ 2) ^ (-(d : ℝ) / 2) := by
  intro P₁ P
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hφ_meas : Measurable φ := by fun_prop
  have hmap₁ : P₁.map φ = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    simpa [P₁, φ] using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin d))).symm
  have hmap : P.map (Prod.map φ φ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← Measure.map_prod_map _ _ hφ_meas hφ_meas, hmap₁]
  have hnorm_sq (u : Fin d → ℝ) : ‖φ u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
    simp [φ, EuclideanSpace.norm_sq_eq, sq_abs]
  have hinner (u v : Fin d → ℝ) : ⟪φ u, φ v⟫ = ∑ i : Fin d, u i * v i := by
    simp [φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [← gaussian_mgf_two hab, ← hmap,
    integral_map (hφ_meas.prodMap hφ_meas).aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [Function.comp_apply, Prod.map]
  rw [hnorm_sq, hnorm_sq, hinner]

end GaussianMGFTwo

end Papers.arxiv_2206_12011

end

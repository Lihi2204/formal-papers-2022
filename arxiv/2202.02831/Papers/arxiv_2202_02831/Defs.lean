module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Hans Kersting, Frank
   Proske, Francis Bach, Aurelien Lucchi, "Anticorrelated Noise Injection for Improved
   Generalization", arXiv:2202.02831 (v3), https://arxiv.org/abs/2202.02831. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Shared Definitions for Anticorrelated Noise Injection

This module defines the core mathematical objects of `arXiv:2202.02831v3`:
gradient descent (GD), perturbed gradient descent (PGD), anticorrelated perturbed gradient descent
(Anti-PGD), the change-of-variables sequence `z_n = w_n - ξ_n`, the Hessian-trace regularized
modified loss `L̃(z) = L(z) + (σ^2 / 2) Tr(∇^2 L(z))`, and independent symmetric centered
Bernoulli (scaled Rademacher) noise processes on Euclidean space `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `IsSymmetricBernoulliNoise`: predicate specifying that `ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)`
  has mutually independent coordinates distributed as `σ`-scaled Rademacher random variables.
* `canonicalBernoulliMeasure` / `canonicalBernoulliNoise`: concrete probability space construction
  realizing `IsSymmetricBernoulliNoise` via `MeasureTheory.Measure.infinitePi` of
  `TauCeti.Probability.rademacherMeasure`.
* `gdIterates`, `pgdIterates`, `pgdIterates₀`, `antiPgdIterates`, `antiPgdIterates₀`,
  `antiPgdZIterates`: discrete optimization dynamics.
* `antiPgdIterates_sub_eq_antiPgdZIterates`: exact algebraic equivalence between the `w_n` and `z_n`
  formulations of Anti-PGD.
* `anticorrelated_increment_cov`: exact `-1/2` normalized lag-1 covariance of increments
  `ξ_{n+1} - ξ_n`.
* `modifiedLoss`: the modified loss `L(z) + (σ^2 / 2) * Δ L(z)`.
* `laplacian_eq_trace_hessianOperator`: identification of `Laplacian.laplacian L z` with
  `LinearMap.trace ℝ _ (TauCeti.hessianOperator L z).toLinearMap`.

## Source correspondence

Corresponds to Section 2 (`sec:finding_flat_minima`, Eqs. `eq:def_PGD`, `eq:def_antiPGD`,
`eq:Anti-PGD_z_formulation`, `def:L_tilde`, and the anticorrelation identity on `paper.tex:259-260`)
of `arXiv:2202.02831v3`.
-/

open MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace RealInnerProductSpace Laplacian Gradient

namespace Papers.arxiv_2202_02831

public section

/-- Coordinate space `ℝ^d` equipped with the standard Euclidean inner product. -/
@[nolint defsWithUnderscore]
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Symmetric Centered Bernoulli Noise -/

/-- A sequence of `ℝ^d`-valued random variables `ξ : ℕ → Ω → Euc d` is *symmetric centered
Bernoulli noise with scale `σ`* under `μ` if all coordinates `(n, i) ↦ ξ n ω i` are measurable,
mutually independent, and each coordinate has the law of `σ` times a Rademacher (`±1`) random
variable (`TauCeti.Probability.rademacherMeasure`). -/
structure IsSymmetricBernoulliNoise {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (σ : ℝ) (ξ : ℕ → Ω → Euc d) : Prop where
  /-- Each coordinate `ω ↦ ξ n ω i` is measurable. -/
  measurable_coord : ∀ n (i : Fin d), Measurable fun ω ↦ ξ n ω i
  /-- All coordinates across time steps and dimensions are mutually independent. -/
  iIndep : iIndepFun (fun p : ℕ × Fin d ↦ fun ω ↦ ξ p.1 ω p.2) μ
  /-- Each coordinate has the distribution of `σ` times a Rademacher random variable. -/
  map_coord : ∀ n (i : Fin d),
    μ.map (fun ω ↦ ξ n ω i) = TauCeti.Probability.rademacherMeasure.map (fun x ↦ σ * x)

/-- Measurability of the vector-valued random variable `ξ n : Ω → Euc d`. -/
theorem IsSymmetricBernoulliNoise.measurable_vec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    Measurable (ξ n) := by
  have hpi : Measurable (fun ω (i : Fin d) ↦ ξ n ω i) :=
    measurable_pi_iff.mpr (hξ.measurable_coord n)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hpi

/-- Almost surely, every coordinate `ξ n ω i` equals `σ` or `-σ`. -/
theorem IsSymmetricBernoulliNoise.ae_coord_eq_or_neg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) (i : Fin d) :
    ∀ᵐ ω ∂μ, ξ n ω i = σ ∨ ξ n ω i = -σ := by
  have hrad : ∀ᵐ x ∂(TauCeti.Probability.rademacherMeasure.map (fun t : ℝ ↦ σ * t)),
      x = σ ∨ x = -σ := by
    rw [ae_map_iff (measurable_const_mul σ).aemeasurable]
    · have h1 : ∀ᵐ t ∂TauCeti.Probability.rademacherMeasure, t = 1 ∨ t = -1 := by
        simpa [Measure.map_id] using
          TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
            (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
      filter_upwards [h1] with t ht
      rcases ht with rfl | rfl <;> simp
    · exact (measurableSet_singleton σ).union (measurableSet_singleton (-σ))
  rw [← hξ.map_coord n i] at hrad
  exact (ae_map_iff (hξ.measurable_coord n i).aemeasurable
    ((measurableSet_singleton σ).union (measurableSet_singleton (-σ)))).mp hrad

/-- Almost surely, `(ξ n ω i) ^ 2 = σ ^ 2` for every coordinate `i`. -/
theorem IsSymmetricBernoulliNoise.ae_coord_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) (i : Fin d) :
    ∀ᵐ ω ∂μ, (ξ n ω i) ^ 2 = σ ^ 2 := by
  filter_upwards [hξ.ae_coord_eq_or_neg n i] with ω hω
  rcases hω with h | h
  · rw [h]
  · rw [h]; ring

/-- Almost surely, `|ξ n ω i| = |σ|` for every coordinate `i`. -/
theorem IsSymmetricBernoulliNoise.ae_coord_abs {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) (i : Fin d) :
    ∀ᵐ ω ∂μ, |ξ n ω i| = |σ| := by
  filter_upwards [hξ.ae_coord_eq_or_neg n i] with ω hω
  rcases hω with h | h <;> simp [h]

/-- Almost surely, `‖ξ n ω‖ ^ 2 = d * σ ^ 2`. -/
theorem IsSymmetricBernoulliNoise.ae_norm_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖ξ n ω‖ ^ 2 = (d : ℝ) * σ ^ 2 := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin d, (ξ n ω i) ^ 2 = σ ^ 2 :=
    ae_all_iff.mpr (fun i ↦ hξ.ae_coord_sq n i)
  filter_upwards [hall] with ω hω
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs, hω]

/-- Almost surely, `‖ξ n ω‖ = √d * |σ|`. -/
theorem IsSymmetricBernoulliNoise.ae_norm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ‖ξ n ω‖ = Real.sqrt d * |σ| := by
  filter_upwards [hξ.ae_norm_sq n] with ω hω
  have hnonneg : 0 ≤ Real.sqrt d * |σ| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hsq : ‖ξ n ω‖ ^ 2 = (Real.sqrt d * |σ|) ^ 2 := by
    rw [hω, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs]
  nlinarith [norm_nonneg (ξ n ω), hnonneg, sq_nonneg (‖ξ n ω‖ - Real.sqrt d * |σ|)]

/-- Each coordinate `ξ n · i` is integrable under `μ`. -/
theorem IsSymmetricBernoulliNoise.integrable_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) (i : Fin d) :
    Integrable (fun ω ↦ ξ n ω i) μ := by
  refine Integrable.of_bound (hξ.measurable_coord n i).aestronglyMeasurable |σ| ?_
  filter_upwards [hξ.ae_coord_abs n i] with ω hω
  simp [Real.norm_eq_abs, hω]

/-- Each coordinate `ξ n · i` has mean zero. -/
theorem IsSymmetricBernoulliNoise.integral_coord_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) (i : Fin d) :
    ∫ ω, ξ n ω i ∂μ = 0 := by
  have h1 : ∫ ω, ξ n ω i ∂μ = ∫ x : ℝ, x ∂(μ.map (fun ω ↦ ξ n ω i)) :=
    (integral_map (hξ.measurable_coord n i).aemeasurable aestronglyMeasurable_id).symm
  rw [h1, hξ.map_coord n i]
  have h2 : ∫ x : ℝ, x ∂(TauCeti.Probability.rademacherMeasure.map (fun t : ℝ ↦ σ * t)) =
      ∫ t : ℝ, σ * t ∂TauCeti.Probability.rademacherMeasure :=
    integral_map (measurable_const_mul σ).aemeasurable aestronglyMeasurable_id
  rw [h2, TauCeti.Probability.integral_rademacherMeasure]
  simp

/-- Each coordinate `ξ n · i` has second moment `σ ^ 2`. -/
theorem IsSymmetricBernoulliNoise.integral_coord_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) (i : Fin d) :
    ∫ ω, (ξ n ω i) ^ 2 ∂μ = σ ^ 2 := by
  rw [integral_congr_ae (hξ.ae_coord_sq n i), integral_const]
  simp

/-- Distinct coordinates (in time or space) are uncorrelated with zero product expectation. -/
theorem IsSymmetricBernoulliNoise.integral_coord_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) {n m : ℕ} {i j : Fin d}
    (hne : (n, i) ≠ (m, j)) :
    ∫ ω, ξ n ω i * ξ m ω j ∂μ = 0 := by
  have hind : IndepFun (fun ω ↦ ξ n ω i) (fun ω ↦ ξ m ω j) μ :=
    hξ.iIndep.indepFun hne
  have hmul := hind.integral_mul_eq_mul_integral
    (hξ.measurable_coord n i).aestronglyMeasurable
    (hξ.measurable_coord m j).aestronglyMeasurable
  change ∫ ω, (fun ω ↦ ξ n ω i) ω * (fun ω ↦ ξ m ω j) ω ∂μ = 0
  rw [show (fun ω ↦ ξ n ω i * ξ m ω j) = (fun ω ↦ ξ n ω i) * (fun ω ↦ ξ m ω j) from rfl,
    hmul, hξ.integral_coord_eq_zero n i, zero_mul]

/-- The expected squared Euclidean norm of `ξ n` is `d * σ ^ 2`. -/
theorem IsSymmetricBernoulliNoise.integral_norm_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ = (d : ℝ) * σ ^ 2 := by
  rw [integral_congr_ae (hξ.ae_norm_sq n), integral_const]
  simp

/-- Any two distinct time steps `ξ n` and `ξ m` (`n ≠ m`) have zero expected inner product. -/
theorem IsSymmetricBernoulliNoise.integral_inner_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) {n m : ℕ} (hne : n ≠ m) :
    ∫ ω, ⟪ξ n ω, ξ m ω⟫_ℝ ∂μ = 0 := by
  have hinner : ∀ ω, ⟪ξ n ω, ξ m ω⟫_ℝ = ∑ i : Fin d, ξ m ω i * ξ n ω i := fun ω ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact hξ.integral_coord_mul_eq_zero (by simp [hne.symm])
  · intro i _
    refine Integrable.of_bound
      ((hξ.measurable_coord m i).mul (hξ.measurable_coord n i)).aestronglyMeasurable (|σ| * |σ|) ?_
    filter_upwards [hξ.ae_coord_abs m i, hξ.ae_coord_abs n i] with ω hm hn
    simp [Real.norm_eq_abs, hm, hn]

/-- The tuple of past noise vectors `(ξ 0, ..., ξ (n - 1))` is independent of the step-`n` noise
vector `ξ n`. -/
theorem IsSymmetricBernoulliNoise.indepFun_past_vec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {σ : ℝ} {ξ : ℕ → Ω → Euc d}
    (hξ : IsSymmetricBernoulliNoise μ σ ξ) (n : ℕ) :
    IndepFun (fun ω (k : Fin n) ↦ ξ k.1 ω) (ξ n) μ := by
  let S : Finset (ℕ × Fin d) := (Finset.range n) ×ˢ Finset.univ
  let T : Finset (ℕ × Fin d) := {n} ×ˢ Finset.univ
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, T, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Finset.mem_univ, and_true] at hpS hpT
    omega
  have hind := hξ.iIndep.indepFun_finset S T hST (fun p ↦ hξ.measurable_coord p.1 p.2)
  let fPast : (S → ℝ) → (Fin n → Euc d) := fun g k ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      g ⟨(k.1, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr k.2, Finset.mem_univ i⟩⟩
  let fFut : (T → ℝ) → Euc d := fun g ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      g ⟨(n, i), Finset.mem_product.mpr ⟨Finset.mem_singleton_self n, Finset.mem_univ i⟩⟩
  have hfPast : Measurable fPast := by
    refine measurable_pi_iff.mpr fun k ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
    exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  have hfFut : Measurable fFut :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  exact hind.comp hfPast hfFut

/-- If `X : Ω → Euc d` is measurable, integrable, and independent of `ξ n`, then
`∫ ω, ⟪X ω, ξ n ω⟫_ℝ ∂μ = 0`. -/
theorem IsSymmetricBernoulliNoise.integral_inner_eq_zero_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {σ : ℝ}
    {ξ : ℕ → Ω → Euc d} (hξ : IsSymmetricBernoulliNoise μ σ ξ) {n : ℕ}
    {X : Ω → Euc d} (hX_meas : Measurable X) (hX_int : Integrable X μ)
    (hind : IndepFun X (ξ n) μ) :
    ∫ ω, ⟪X ω, ξ n ω⟫_ℝ ∂μ = 0 := by
  have hinner : ∀ ω, ⟪X ω, ξ n ω⟫_ℝ = ∑ i : Fin d, ξ n ω i * X ω i := fun ω ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcoord_meas : Measurable (fun x : Euc d ↦ x i) :=
      (EuclideanSpace.proj i).continuous.measurable
    have hind_i : IndepFun (fun ω ↦ ξ n ω i) (fun ω ↦ X ω i) μ :=
      (hind.comp hcoord_meas hcoord_meas).symm
    have hmul := hind_i.integral_mul_eq_mul_integral
      (hξ.measurable_coord n i).aestronglyMeasurable
      (hcoord_meas.comp hX_meas).aestronglyMeasurable
    change ∫ ω, (fun ω ↦ ξ n ω i) ω * (fun ω ↦ X ω i) ω ∂μ = 0
    rw [show (fun ω ↦ ξ n ω i * X ω i) = (fun ω ↦ ξ n ω i) * (fun ω ↦ X ω i) from rfl,
      hmul, hξ.integral_coord_eq_zero n i, zero_mul]
  · intro i _
    have hcoord_meas : Measurable (fun x : Euc d ↦ x i) :=
      (EuclideanSpace.proj i).continuous.measurable
    have hXi_int : Integrable (fun ω ↦ X ω i) μ := by
      refine hX_int.norm.mono' (hcoord_meas.comp hX_meas).aestronglyMeasurable ?_
      exact ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) i
    refine (hXi_int.norm.const_mul |σ|).mono'
      ((hξ.measurable_coord n i).mul (hcoord_meas.comp hX_meas)).aestronglyMeasurable ?_
    filter_upwards [hξ.ae_coord_abs n i] with ω hω
    simp [Real.norm_eq_abs, hω]

/-! ### Canonical Probability Space Realization -/

/-- Canonical infinite-product probability measure of independent Rademacher coordinates indexed
by `ℕ × Fin d`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalBernoulliMeasure (d : ℕ) : Measure (ℕ × Fin d → ℝ) :=
  Measure.infinitePi (fun _ : ℕ × Fin d ↦ TauCeti.Probability.rademacherMeasure)

theorem canonicalBernoulliMeasure_def (d : ℕ) :
    canonicalBernoulliMeasure d =
      Measure.infinitePi (fun _ : ℕ × Fin d ↦ TauCeti.Probability.rademacherMeasure) := by rfl

instance instIsProbabilityMeasureCanonicalBernoulliMeasure (d : ℕ) :
    IsProbabilityMeasure (canonicalBernoulliMeasure d) := by
  rw [canonicalBernoulliMeasure_def]
  infer_instance

/-- Canonical `σ`-scaled symmetric Bernoulli noise sequence on `(ℕ × Fin d → ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalBernoulliNoise (d : ℕ) (σ : ℝ) (n : ℕ) (ω : ℕ × Fin d → ℝ) : Euc d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ σ * ω (n, i))

@[simp]
theorem canonicalBernoulliNoise_apply (d : ℕ) (σ : ℝ) (n : ℕ) (ω : ℕ × Fin d → ℝ) (i : Fin d) :
    canonicalBernoulliNoise d σ n ω i = σ * ω (n, i) := by rfl

/-- The canonical construction satisfies `IsSymmetricBernoulliNoise`. -/
theorem isSymmetricBernoulliNoise_canonical (d : ℕ) (σ : ℝ) :
    IsSymmetricBernoulliNoise (canonicalBernoulliMeasure d) σ (canonicalBernoulliNoise d σ) where
  measurable_coord n i :=
    (measurable_const_mul σ).comp (measurable_pi_apply (n, i))
  iIndep := by
    rw [canonicalBernoulliMeasure_def]
    simpa [canonicalBernoulliNoise_apply] using
      iIndepFun_infinitePi
        (P := fun _ : ℕ × Fin d ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun _ : ℕ × Fin d ↦ fun t : ℝ ↦ σ * t)
        (fun _ ↦ measurable_const_mul σ)
  map_coord n i := by
    rw [canonicalBernoulliMeasure_def]
    have hcomp : (fun ω : ℕ × Fin d → ℝ ↦ canonicalBernoulliNoise d σ n ω i) =
        (fun x : ℝ ↦ σ * x) ∘ (fun ω : ℕ × Fin d → ℝ ↦ ω (n, i)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul σ) (measurable_pi_apply (n, i)),
      Measure.infinitePi_map_eval]

/-! ### Anticorrelation Identity -/

/-- **Anticorrelation of consecutive increments** (`paper.tex:259-260`): for symmetric centered
Bernoulli noise with variance `σ^2 > 0`, the normalized lag-1 cross-covariance between
`ξ (n + 1) - ξ n` and `ξ n - ξ (n - 1)` is `-1/2` times the identity matrix:
`𝔼[(ξ_{n+1, i} - ξ_{n, i}) (ξ_{n, j} - ξ_{n-1, j})] / (2 σ^2) = -(1/2) δ_{ij}` for `n ≥ 1`. -/
theorem anticorrelated_increment_cov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {σ : ℝ} (hσ : σ ≠ 0)
    {ξ : ℕ → Ω → Euc d} (hξ : IsSymmetricBernoulliNoise μ σ ξ)
    {n : ℕ} (hn : 1 ≤ n) (i j : Fin d) :
    (∫ ω, (ξ (n + 1) ω i - ξ n ω i) * (ξ n ω j - ξ (n - 1) ω j) ∂μ) / (2 * σ ^ 2) =
      if i = j then -(1 / 2 : ℝ) else 0 := by
  have hint : ∀ a b : ℕ, ∀ p q : Fin d, Integrable (fun ω ↦ ξ a ω p * ξ b ω q) μ := by
    intro a b p q
    refine Integrable.of_bound
      ((hξ.measurable_coord a p).mul (hξ.measurable_coord b q)).aestronglyMeasurable (|σ| * |σ|) ?_
    filter_upwards [hξ.ae_coord_abs a p, hξ.ae_coord_abs b q] with ω ha hb
    simp [Real.norm_eq_abs, ha, hb]
  have hexp : (fun ω ↦ (ξ (n + 1) ω i - ξ n ω i) * (ξ n ω j - ξ (n - 1) ω j)) =
      fun ω ↦ (ξ (n + 1) ω i * ξ n ω j - ξ (n + 1) ω i * ξ (n - 1) ω j) -
        (ξ n ω i * ξ n ω j - ξ n ω i * ξ (n - 1) ω j) := by
    ext ω; ring
  have hsub1 : Integrable (fun ω ↦ ξ (n + 1) ω i * ξ n ω j - ξ (n + 1) ω i * ξ (n - 1) ω j) μ :=
    (hint (n + 1) n i j).sub (hint (n + 1) (n - 1) i j)
  have hsub2 : Integrable (fun ω ↦ ξ n ω i * ξ n ω j - ξ n ω i * ξ (n - 1) ω j) μ :=
    (hint n n i j).sub (hint n (n - 1) i j)
  rw [hexp, integral_sub hsub1 hsub2,
    integral_sub (hint (n + 1) n i j) (hint (n + 1) (n - 1) i j),
    integral_sub (hint n n i j) (hint n (n - 1) i j)]
  have h1 : ∫ ω, ξ (n + 1) ω i * ξ n ω j ∂μ = 0 :=
    hξ.integral_coord_mul_eq_zero (by simp)
  have h2 : ∫ ω, ξ (n + 1) ω i * ξ (n - 1) ω j ∂μ = 0 :=
    hξ.integral_coord_mul_eq_zero (by intro h; have := congrArg Prod.fst h; omega)
  have h4 : ∫ ω, ξ n ω i * ξ (n - 1) ω j ∂μ = 0 :=
    hξ.integral_coord_mul_eq_zero (by intro h; have := congrArg Prod.fst h; omega)
  rw [h1, h2, h4]
  by_cases hij : i = j
  · subst hij
    simp_rw [← sq]
    rw [hξ.integral_coord_sq n i]
    simp only [↓reduceIte]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]
    ring
  · rw [hξ.integral_coord_mul_eq_zero (by simp [hij])]
    simp [hij]

/-! ### Gradient Descent, PGD, Anti-PGD, and Modified Loss -/

/-- Gradient descent iterates `w_{n+1} = w_n - η ∇ L(w_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def gdIterates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) : ℕ → E
  | 0 => w₀
  | n + 1 => gdIterates L η w₀ n - η • gradient L (gdIterates L η w₀ n)

@[simp]
theorem gdIterates_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) :
    gdIterates L η w₀ 0 = w₀ := by rfl

@[simp]
theorem gdIterates_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (n : ℕ) :
    gdIterates L η w₀ (n + 1) =
      gdIterates L η w₀ n - η • gradient L (gdIterates L η w₀ n) := by rfl

/-- Perturbed gradient descent (PGD) iterates (`eq:def_PGD`):
`w_{n+1} = w_n - η ∇ L(w_n) + ξ_{n+1}`. -/
@[nolint defsWithUnderscore]
noncomputable def pgdIterates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) : ℕ → E
  | 0 => w₀
  | n + 1 => pgdIterates L η w₀ ξ n - η • gradient L (pgdIterates L η w₀ ξ n) + ξ (n + 1)

@[simp]
theorem pgdIterates_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) :
    pgdIterates L η w₀ ξ 0 = w₀ := by rfl

@[simp]
theorem pgdIterates_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) (n : ℕ) :
    pgdIterates L η w₀ ξ (n + 1) =
      pgdIterates L η w₀ ξ n - η • gradient L (pgdIterates L η w₀ ξ n) + ξ (n + 1) := by rfl

/-- Zero-indexed PGD iterates (`appendix.tex:227`, `ε_k = ξ_k`):
`w_{n+1} = w_n - η ∇ L(w_n) + ξ_n`. -/
@[nolint defsWithUnderscore]
noncomputable def pgdIterates₀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) : ℕ → E
  | 0 => w₀
  | n + 1 => pgdIterates₀ L η w₀ ξ n - η • gradient L (pgdIterates₀ L η w₀ ξ n) + ξ n

@[simp]
theorem pgdIterates₀_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) :
    pgdIterates₀ L η w₀ ξ 0 = w₀ := by rfl

@[simp]
theorem pgdIterates₀_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) (n : ℕ) :
    pgdIterates₀ L η w₀ ξ (n + 1) =
      pgdIterates₀ L η w₀ ξ n - η • gradient L (pgdIterates₀ L η w₀ ξ n) + ξ n := by rfl

/-- Anticorrelated perturbed gradient descent (Anti-PGD) iterates (`eq:def_antiPGD`):
`w_{n+1} = w_n - η ∇ L(w_n) + (ξ_{n+1} - ξ_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def antiPgdIterates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) : ℕ → E
  | 0 => w₀
  | n + 1 => antiPgdIterates L η w₀ ξ n - η • gradient L (antiPgdIterates L η w₀ ξ n) +
      (ξ (n + 1) - ξ n)

@[simp]
theorem antiPgdIterates_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) :
    antiPgdIterates L η w₀ ξ 0 = w₀ := by rfl

@[simp]
theorem antiPgdIterates_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) (n : ℕ) :
    antiPgdIterates L η w₀ ξ (n + 1) =
      antiPgdIterates L η w₀ ξ n - η • gradient L (antiPgdIterates L η w₀ ξ n) +
        (ξ (n + 1) - ξ n) := by rfl

/-- Anticorrelated increment sequence `ε_0 = ξ_0`, `ε_{k+1} = ξ_{k+1} - ξ_k`
(`appendix.tex:258`). -/
@[nolint defsWithUnderscore]
def antiNoiseIncrement {E : Type*} [AddGroup E] (ξ : ℕ → E) : ℕ → E
  | 0 => ξ 0
  | k + 1 => ξ (k + 1) - ξ k

@[simp]
theorem antiNoiseIncrement_zero {E : Type*} [AddGroup E] (ξ : ℕ → E) :
    antiNoiseIncrement ξ 0 = ξ 0 := by rfl

@[simp]
theorem antiNoiseIncrement_succ {E : Type*} [AddGroup E] (ξ : ℕ → E) (k : ℕ) :
    antiNoiseIncrement ξ (k + 1) = ξ (k + 1) - ξ k := by rfl

/-- Zero-indexed Anti-PGD iterates (`appendix.tex:258, 454`):
`w_1 = w_0 - η ∇ L(w_0) + ξ_0` and `w_{k+2} = w_{k+1} - η ∇ L(w_{k+1}) + (ξ_{k+1} - ξ_k)`. -/
@[nolint defsWithUnderscore]
noncomputable def antiPgdIterates₀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) : ℕ → E
  | 0 => w₀
  | n + 1 => antiPgdIterates₀ L η w₀ ξ n - η • gradient L (antiPgdIterates₀ L η w₀ ξ n) +
      antiNoiseIncrement ξ n

@[simp]
theorem antiPgdIterates₀_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) :
    antiPgdIterates₀ L η w₀ ξ 0 = w₀ := by rfl

@[simp]
theorem antiPgdIterates₀_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) (n : ℕ) :
    antiPgdIterates₀ L η w₀ ξ (n + 1) =
      antiPgdIterates₀ L η w₀ ξ n - η • gradient L (antiPgdIterates₀ L η w₀ ξ n) +
        antiNoiseIncrement ξ n := by rfl

/-- Change-of-variables Anti-PGD iterates (`eq:Anti-PGD_z_formulation`):
`z_{n+1} = z_n - η ∇ L(z_n + ξ_n)`. -/
@[nolint defsWithUnderscore]
noncomputable def antiPgdZIterates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (z₀ : E) (ξ : ℕ → E) : ℕ → E
  | 0 => z₀
  | n + 1 => antiPgdZIterates L η z₀ ξ n - η • gradient L (antiPgdZIterates L η z₀ ξ n + ξ n)

@[simp]
theorem antiPgdZIterates_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (z₀ : E) (ξ : ℕ → E) :
    antiPgdZIterates L η z₀ ξ 0 = z₀ := by rfl

@[simp]
theorem antiPgdZIterates_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η : ℝ) (z₀ : E) (ξ : ℕ → E) (n : ℕ) :
    antiPgdZIterates L η z₀ ξ (n + 1) =
      antiPgdZIterates L η z₀ ξ n - η • gradient L (antiPgdZIterates L η z₀ ξ n + ξ n) := by rfl

/-- **Change-of-variables equivalence** (`paper.tex:266-269`, Eq. `eq:Anti-PGD_z_formulation`):
setting `z_n = w_n - ξ_n` transforms the Anti-PGD recurrence
`w_{n+1} = w_n - η ∇ L(w_n) + (ξ_{n+1} - ξ_n)` into `z_{n+1} = z_n - η ∇ L(z_n + ξ_n)`. -/
theorem antiPgdIterates_sub_eq_antiPgdZIterates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E → ℝ) (η : ℝ) (w₀ : E) (ξ : ℕ → E) (n : ℕ) :
    antiPgdIterates L η w₀ ξ n - ξ n = antiPgdZIterates L η (w₀ - ξ 0) ξ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : antiPgdIterates L η w₀ ξ n = antiPgdZIterates L η (w₀ - ξ 0) ξ n + ξ n :=
      eq_add_of_sub_eq ih
    simp only [antiPgdIterates_succ, antiPgdZIterates_succ, hw]
    abel

/-- The Hessian-trace regularized modified loss (`def:L_tilde`):
`L̃(z) = L(z) + (σ^2 / 2) Tr(∇^2 L(z))`, expressed via the canonical Euclidean Laplacian `Δ L`. -/
@[nolint defsWithUnderscore]
noncomputable def modifiedLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E → ℝ) (σ : ℝ) (z : E) : ℝ :=
  L z + (σ ^ 2 / 2) * Δ L z

theorem modifiedLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E → ℝ) (σ : ℝ) :
    modifiedLoss L σ = fun z ↦ L z + (σ ^ 2 / 2) * Δ L z := by rfl

@[simp]
theorem modifiedLoss_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E → ℝ) (σ : ℝ) (z : E) :
    modifiedLoss L σ z = L z + (σ ^ 2 / 2) * Δ L z := by rfl

/-- Identification of the canonical Laplacian `Δ L z` with the trace of the canonical Hessian
operator `TauCeti.hessianOperator L z`. -/
theorem laplacian_eq_trace_hessianOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E → ℝ) (z : E) :
    Δ L z = LinearMap.trace ℝ E (TauCeti.hessianOperator L z).toLinearMap := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply,
    LinearMap.trace_eq_matrix_trace ℝ (stdOrthonormalBasis ℝ E).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.toMatrix_hessianOperator_apply (stdOrthonormalBasis ℝ E) L z i i]

end

end Papers.arxiv_2202_02831

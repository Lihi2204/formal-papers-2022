module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v3 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Core Definitions and Noise Processes for Discrete Mean-Field Stochastic Control

This module defines the plant, non-fragile controller, admissible norm-bounded uncertainty class,
joint independent white-noise and Bernoulli parameter process, concrete product-space
instantiation, and past σ-algebra infrastructure for linear discrete mean-field stochastic (LDMFS)
systems from Section 2 of Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time
Stabilization for Discrete Mean-field Stochastic Systems* (`ss.tex`,
`arXiv:2208.01414v3`).

## Main declarations

- `Papers.arxiv_2208_01414.Plant`, `Papers.arxiv_2208_01414.Controller`,
  `Papers.arxiv_2208_01414.deltaK₁`, `Papers.arxiv_2208_01414.deltaK₂`,
  `Papers.arxiv_2208_01414.IsAdmissibleUncertainty`
- `Papers.arxiv_2208_01414.BernoulliWhiteNoise`,
  `Papers.arxiv_2208_01414.ProductNoiseOmega`,
  `Papers.arxiv_2208_01414.productNoiseMeasure`,
  `Papers.arxiv_2208_01414.productNoise`
- `Papers.arxiv_2208_01414.pastIndexSet`, `Papers.arxiv_2208_01414.pastSigma`,
  `Papers.arxiv_2208_01414.indepFun_w_prod_of_measurable_pastSigma`,
  `Papers.arxiv_2208_01414.indepFun_α_of_measurable_pastSigma`
- `Papers.arxiv_2208_01414.measurable_mulVec`,
  `Papers.arxiv_2208_01414.memLp_two_mulVec`,
  `Papers.arxiv_2208_01414.integral_mulVec`,
  `Papers.arxiv_2208_01414.integrable_dotProduct_mulVec_of_memLp_two`,
  `Papers.arxiv_2208_01414.memLp_two_bernoulliWhiteNoise_step`

## Source correspondence

- Section 2:
  `Papers.arxiv_2208_01414.Plant`, `Papers.arxiv_2208_01414.Controller`,
  `Papers.arxiv_2208_01414.deltaK₁`, `Papers.arxiv_2208_01414.deltaK₂`,
  `Papers.arxiv_2208_01414.IsAdmissibleUncertainty`,
  `Papers.arxiv_2208_01414.BernoulliWhiteNoise`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder ENNReal

/-! ### Plant, controller, and admissible uncertainties -/

/-- Deterministic matrix coefficients of a linear discrete mean-field stochastic plant with
state dimension `n`, input dimension `m`, and uncertainty dimensions `p × q`. -/
@[ext]
structure Plant (n m p q : ℕ) where
  /-- State transition matrix for the current state `x_k`. -/
  A₁ : Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field coupling matrix for the expected state `E[x_k]`. -/
  A₂ : Matrix (Fin n) (Fin n) ℝ
  /-- Multiplicative-noise matrix for the current state `x_k`. -/
  C₁ : Matrix (Fin n) (Fin n) ℝ
  /-- Multiplicative-noise matrix for the expected state `E[x_k]`. -/
  C₂ : Matrix (Fin n) (Fin n) ℝ
  /-- Drift control input matrix. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Noise-channel control input matrix. -/
  D : Matrix (Fin n) (Fin m) ℝ
  /-- Left gain-perturbation factor. -/
  M : Matrix (Fin m) (Fin p) ℝ
  /-- Right gain-perturbation factor for the state feedback gain. -/
  N₁ : Matrix (Fin q) (Fin n) ℝ
  /-- Right gain-perturbation factor for the mean-field feedback gain. -/
  N₂ : Matrix (Fin q) (Fin n) ℝ

/-- Nominal non-fragile state and mean-field feedback gains `(K₁, K₂)`. -/
@[ext]
structure Controller (m n : ℕ) where
  /-- Feedback gain acting on the state `x_k`. -/
  K₁ : Matrix (Fin m) (Fin n) ℝ
  /-- Feedback gain acting on the mean state `E[x_k]`. -/
  K₂ : Matrix (Fin m) (Fin n) ℝ

/-- Additive gain perturbation `ΔK₁,k = M * F_k * N₁` at time step `k`. -/
def deltaK₁ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) : Matrix (Fin m) (Fin n) ℝ :=
  plant.M * F k * plant.N₁

/-- Definitional equation for `deltaK₁`. -/
theorem deltaK₁_def {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    deltaK₁ plant F k = plant.M * F k * plant.N₁ :=
  rfl

@[simp, grind =]
theorem deltaK₁_apply {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) (i : Fin m) (j : Fin n) :
    deltaK₁ plant F k i j = (plant.M * F k * plant.N₁) i j :=
  rfl

/-- Additive gain perturbation `ΔK₂,k = M * F_k * N₂` at time step `k`. -/
def deltaK₂ {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) : Matrix (Fin m) (Fin n) ℝ :=
  plant.M * F k * plant.N₂

/-- Definitional equation for `deltaK₂`. -/
theorem deltaK₂_def {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) :
    deltaK₂ plant F k = plant.M * F k * plant.N₂ :=
  rfl

@[simp, grind =]
theorem deltaK₂_apply {n m p q T : ℕ} (plant : Plant n m p q)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (k : Fin T) (i : Fin m) (j : Fin n) :
    deltaK₂ plant F k i j = (plant.M * F k * plant.N₂) i j :=
  rfl

/-- Norm-bounded time-varying uncertainty matrices `F_k` satisfying `F_kᵀ * F_k ≤ 1` in the
Loewner order for every step `k`. -/
def IsAdmissibleUncertainty {p q T : ℕ} (F : Fin T → Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ k : Fin T, (F k)ᵀ * F k ≤ 1

/-- Definitional equation for `IsAdmissibleUncertainty`. -/
theorem isAdmissibleUncertainty_def {p q T : ℕ} (F : Fin T → Matrix (Fin p) (Fin q) ℝ) :
    IsAdmissibleUncertainty F = ∀ k : Fin T, (F k)ᵀ * F k ≤ 1 :=
  rfl

@[simp, grind =]
theorem isAdmissibleUncertainty_iff {p q T : ℕ} (F : Fin T → Matrix (Fin p) (Fin q) ℝ) :
    IsAdmissibleUncertainty F ↔ ∀ k : Fin T, (F k)ᵀ * F k ≤ 1 :=
  Iff.rfl

/-! ### Independent white-noise and Bernoulli parameter process -/

/-- Joint finite-horizon noise and Bernoulli fault-indicator process: an independent sequence of
mean-zero, unit-variance white noise variables `w` together with independent `{0, 1}`-valued
Bernoulli variables `α` with success probability `αBar ∈ [0, 1]`. -/
structure BernoulliWhiteNoise (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ) where
  /-- Scalar white-noise sequence driving multiplicative state/input noise. -/
  w : Fin T → Ω → ℝ
  /-- Bernoulli indicator sequence governing controller gain perturbations. -/
  α : Fin T → Ω → ℝ
  /-- Common Bernoulli parameter `P(α_k = 1)`. -/
  αBar : ℝ
  /-- Nonnegativity of `αBar`. -/
  αBar_nonneg : 0 ≤ αBar
  /-- Upper bound `αBar ≤ 1`. -/
  αBar_le_one : αBar ≤ 1
  /-- Measurability of each `w_k`. -/
  w_measurable : ∀ k, Measurable (w k)
  /-- Square-integrability of each `w_k`. -/
  w_memLp : ∀ k, MemLp (w k) 2 P
  /-- Zero mean property `E[w_k] = 0`. -/
  w_integral_zero : ∀ k, ∫ ω, w k ω ∂P = 0
  /-- Unit second moment property `E[w_k^2] = 1`. -/
  w_sq_integral_one : ∀ k, ∫ ω, (w k ω) ^ 2 ∂P = 1
  /-- Measurability of each `α_k`. -/
  α_measurable : ∀ k, Measurable (α k)
  /-- Range restriction `α_k ∈ {0, 1}`. -/
  α_zero_or_one : ∀ k ω, α k ω = 0 ∨ α k ω = 1
  /-- Bernoulli success probability `P(α_k = 1) = αBar`. -/
  α_prob_one : ∀ k, P {ω | α k ω = 1} = ENNReal.ofReal αBar
  /-- Joint mutual independence of `(w, α)` under `P`. -/
  indep : iIndepFun (Sum.elim w α) P

namespace BernoulliWhiteNoise

section GeneralLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
  (noise : BernoulliWhiteNoise Ω P T)

/-- Distinct white-noise coordinates `w_i` and `w_j` are independent. -/
theorem w_indepFun_w {i j : Fin T} (hij : i ≠ j) :
    IndepFun (noise.w i) (noise.w j) P :=
  noise.indep.indepFun (i := Sum.inl i) (j := Sum.inl j) (by simp [hij])

/-- Every white-noise coordinate `w_i` is independent of every Bernoulli coordinate `α_j`. -/
theorem w_indepFun_α (i j : Fin T) :
    IndepFun (noise.w i) (noise.α j) P :=
  noise.indep.indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp)

/-- Distinct Bernoulli coordinates `α_i` and `α_j` are independent. -/
theorem α_indepFun_α {i j : Fin T} (hij : i ≠ j) :
    IndepFun (noise.α i) (noise.α j) P :=
  noise.indep.indepFun (i := Sum.inr i) (j := Sum.inr j) (by simp [hij])

/-- Each `w_k ^ 2` is `P`-integrable. -/
theorem w_sq_integrable (k : Fin T) : Integrable (fun ω ↦ (noise.w k ω) ^ 2) P :=
  (noise.w_memLp k).integrable_sq

/-- Each Bernoulli indicator is nonnegative. -/
theorem α_nonneg (k : Fin T) (ω : Ω) : 0 ≤ noise.α k ω := by
  rcases noise.α_zero_or_one k ω with h | h <;> linarith

/-- Each Bernoulli indicator is at most `1`. -/
theorem α_le_one (k : Fin T) (ω : Ω) : noise.α k ω ≤ 1 := by
  rcases noise.α_zero_or_one k ω with h | h <;> linarith

/-- Each Bernoulli indicator has norm at most `1`. -/
theorem α_norm_le_one (k : Fin T) (ω : Ω) : ‖noise.α k ω‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (noise.α_nonneg k ω)]
  exact noise.α_le_one k ω

/-- Every `{0, 1}`-valued variable satisfies `α_k^2 = α_k`. -/
theorem α_sq_eq (k : Fin T) (ω : Ω) : (noise.α k ω) ^ 2 = noise.α k ω := by
  rcases noise.α_zero_or_one k ω with h | h <;> simp [h]

/-- Cross-correlation of distinct white-noise terms vanishes: `E[w_i * w_j] = 0` for `i ≠ j`. -/
theorem w_integral_mul_ne {i j : Fin T} (hij : i ≠ j) :
    ∫ ω, noise.w i ω * noise.w j ω ∂P = 0 := by
  rw [(noise.w_indepFun_w hij).integral_fun_mul_eq_mul_integral
    (noise.w_measurable i).aestronglyMeasurable (noise.w_measurable j).aestronglyMeasurable,
    noise.w_integral_zero i, noise.w_integral_zero j, mul_zero]

/-- Expected value of each Bernoulli indicator: `E[α_k] = αBar`. -/
theorem α_integral_eq (k : Fin T) : ∫ ω, noise.α k ω ∂P = noise.αBar := by
  have hind : noise.α k = Set.indicator {ω | noise.α k ω = 1} (1 : Ω → ℝ) := by
    ext ω
    by_cases h : noise.α k ω = 1
    · simp [h]
    · rcases noise.α_zero_or_one k ω with h0 | h1
      · simp [Set.indicator_of_notMem, h0]
      · exact absurd h1 h
  have hmeas : MeasurableSet {ω | noise.α k ω = 1} :=
    noise.α_measurable k (measurableSet_singleton 1)
  rw [hind, integral_indicator_one hmeas, measureReal_def, noise.α_prob_one k,
    ENNReal.toReal_ofReal noise.αBar_nonneg]

/-- Second moment of each Bernoulli indicator: `E[α_k^2] = αBar`. -/
theorem α_sq_integral_eq (k : Fin T) : ∫ ω, (noise.α k ω) ^ 2 ∂P = noise.αBar := by
  simp_rw [noise.α_sq_eq]
  exact noise.α_integral_eq k

end GeneralLemmas

section ProbLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} [IsProbabilityMeasure P]
  (noise : BernoulliWhiteNoise Ω P T)

/-- Each `w_k` is `P`-integrable. -/
theorem w_integrable (k : Fin T) : Integrable (noise.w k) P :=
  (noise.w_memLp k).integrable one_le_two

/-- Each Bernoulli indicator `α_k` belongs to `L²(P)`. -/
theorem α_memLp_two (k : Fin T) : MemLp (noise.α k) 2 P :=
  MemLp.of_bound (noise.α_measurable k).aestronglyMeasurable 1
    (Eventually.of_forall (noise.α_norm_le_one k))

/-- Each Bernoulli indicator `α_k` is `P`-integrable. -/
theorem α_integrable (k : Fin T) : Integrable (noise.α k) P :=
  (noise.α_memLp_two k).integrable one_le_two

/-- Complementary Bernoulli expectation: `E[1 - α_k] = 1 - αBar`. -/
theorem one_sub_α_integral_eq (k : Fin T) : ∫ ω, (1 - noise.α k ω) ∂P = 1 - noise.αBar := by
  rw [integral_sub (integrable_const 1) (noise.α_integrable k), integral_const,
    probReal_univ, smul_eq_mul, mul_one, noise.α_integral_eq k]

end ProbLemmas

end BernoulliWhiteNoise

/-- Concrete sample space wrapping `(Fin T ⊕ Fin T) → Bool`, carrying `T` white-noise signs and `T`
Bernoulli indicators without attaching a default `MeasureSpace` instance. -/
@[ext]
structure ProductNoiseOmega (T : ℕ) : Type where
  /-- Coordinate assignment of `T` white-noise signs (`Sum.inl`) and `T` Bernoulli indicators
  (`Sum.inr`). -/
  toFun : (Fin T ⊕ Fin T) → Bool

/-- Equivalence between `ProductNoiseOmega T` and `(Fin T ⊕ Fin T) → Bool`. -/
def ProductNoiseOmega.toEquiv (T : ℕ) : ProductNoiseOmega T ≃ ((Fin T ⊕ Fin T) → Bool) where
  toFun := ProductNoiseOmega.toFun
  invFun := ProductNoiseOmega.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical measurable-space structure on `ProductNoiseOmega T` pulled back from
`MeasurableSpace.pi`. -/
instance instMeasurableSpaceProductNoiseOmega (T : ℕ) :
    MeasurableSpace (ProductNoiseOmega T) :=
  MeasurableSpace.comap ProductNoiseOmega.toFun MeasurableSpace.pi

/-- Coordinate projection `ProductNoiseOmega.toFun` is measurable. -/
theorem ProductNoiseOmega.measurable_toFun (T : ℕ) :
    Measurable (ProductNoiseOmega.toFun (T := T)) :=
  measurable_iff_comap_le.mpr le_rfl

/-- Constructor `ProductNoiseOmega.mk` is measurable. -/
theorem ProductNoiseOmega.measurable_mk (T : ℕ) :
    Measurable (ProductNoiseOmega.mk (T := T)) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceProductNoiseOmega, MeasurableSpace.comap_comp,
    show (ProductNoiseOmega.toFun (T := T) ∘ ProductNoiseOmega.mk) = id from rfl,
    MeasurableSpace.comap_id]

/-- Measurable equivalence between `ProductNoiseOmega T` and `(Fin T ⊕ Fin T) → Bool`. -/
def ProductNoiseOmega.measurableEquiv (T : ℕ) :
    ProductNoiseOmega T ≃ᵐ ((Fin T ⊕ Fin T) → Bool) where
  toEquiv := ProductNoiseOmega.toEquiv T
  measurable_toFun := ProductNoiseOmega.measurable_toFun T
  measurable_invFun := ProductNoiseOmega.measurable_mk T

/-- Coordinate marginal measures for `productNoiseMeasure`. -/
noncomputable def productNoiseFactor (T : ℕ) (αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    Fin T ⊕ Fin T → Measure Bool
  | Sum.inl _ => bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  | Sum.inr _ => bernoulliMeasure true false ⟨αBar, h0, h1⟩

/-- Each marginal factor of `productNoiseFactor` is a probability measure on `Bool`. -/
instance instIsProbabilityProductNoiseFactor (T : ℕ) (αBar : ℝ)
    (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) (i : Fin T ⊕ Fin T) :
    IsProbabilityMeasure (productNoiseFactor T αBar h0 h1 i) := by
  cases i <;> dsimp [productNoiseFactor] <;> infer_instance

/-- Canonical product probability measure on `ProductNoiseOmega T` with fair `{±1}` white-noise
marginals on `Sum.inl` and `Bernoulli(αBar)` marginals on `Sum.inr`. -/
noncomputable def productNoiseMeasure (T : ℕ) (αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    Measure (ProductNoiseOmega T) :=
  (Measure.pi (productNoiseFactor T αBar h0 h1)).map ProductNoiseOmega.mk

/-- `productNoiseMeasure` is a probability measure on `ProductNoiseOmega T`. -/
instance instIsProbabilityProductNoiseMeasure (T : ℕ) (αBar : ℝ)
    (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    IsProbabilityMeasure (productNoiseMeasure T αBar h0 h1) := by
  rw [productNoiseMeasure]
  infer_instance

/-- Concrete `BernoulliWhiteNoise` realization on `(ProductNoiseOmega T, productNoiseMeasure ...)`
for any horizon `T : ℕ` and parameter `αBar ∈ [0, 1]`. -/
noncomputable def productNoise (T : ℕ) (αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    BernoulliWhiteNoise (ProductNoiseOmega T) (productNoiseMeasure T αBar h0 h1) T where
  w k ω := if ω.toFun (Sum.inl k) then 1 else -1
  α k ω := if ω.toFun (Sum.inr k) then 1 else 0
  αBar := αBar
  αBar_nonneg := h0
  αBar_le_one := h1
  w_measurable k := by
    have hm : MeasurableSet {ω : ProductNoiseOmega T | ω.toFun (Sum.inl k) = true} :=
      ((measurable_pi_apply (X := fun _ : Fin T ⊕ Fin T ↦ Bool) (Sum.inl k)).comp
        (ProductNoiseOmega.measurable_toFun T)) (measurableSet_singleton true)
    exact Measurable.ite hm measurable_const measurable_const
  w_memLp k := by
    have hm : MeasurableSet {ω : ProductNoiseOmega T | ω.toFun (Sum.inl k) = true} :=
      ((measurable_pi_apply (X := fun _ : Fin T ⊕ Fin T ↦ Bool) (Sum.inl k)).comp
        (ProductNoiseOmega.measurable_toFun T)) (measurableSet_singleton true)
    refine MemLp.of_bound
      (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    by_cases h : ω.toFun (Sum.inl k) = true <;> simp [h]
  w_integral_zero k := by
    have hm_w : Measurable
        (fun ω : ProductNoiseOmega T ↦ if ω.toFun (Sum.inl k) then (1 : ℝ) else -1) := by
      have hm : MeasurableSet {ω : ProductNoiseOmega T | ω.toFun (Sum.inl k) = true} :=
        ((measurable_pi_apply (X := fun _ : Fin T ⊕ Fin T ↦ Bool) (Sum.inl k)).comp
          (ProductNoiseOmega.measurable_toFun T)) (measurableSet_singleton true)
      exact Measurable.ite hm measurable_const measurable_const
    rw [productNoiseMeasure, integral_map (ProductNoiseOmega.measurable_mk T).aemeasurable
      hm_w.aestronglyMeasurable]
    have hmp := measurePreserving_eval (productNoiseFactor T αBar h0 h1) (Sum.inl k)
    change ∫ η : (Fin T ⊕ Fin T) → Bool,
      (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Function.eval (Sum.inl k) η)
        ∂(Measure.pi (productNoiseFactor T αBar h0 h1)) = 0
    rw [← integral_map hmp.measurable.aemeasurable
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).aestronglyMeasurable,
      hmp.map_eq]
    simp only [productNoiseFactor]
    rw [integral_bernoulliMeasure]
    norm_num
  w_sq_integral_one k := by
    have hsq :
        (fun ω : ProductNoiseOmega T ↦ (if ω.toFun (Sum.inl k) then (1 : ℝ) else -1) ^ 2) =
          fun _ ↦ (1 : ℝ) := by
      ext ω
      by_cases h : ω.toFun (Sum.inl k) = true <;> simp [h]
    rw [hsq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  α_measurable k := by
    have hm : MeasurableSet {ω : ProductNoiseOmega T | ω.toFun (Sum.inr k) = true} :=
      ((measurable_pi_apply (X := fun _ : Fin T ⊕ Fin T ↦ Bool) (Sum.inr k)).comp
        (ProductNoiseOmega.measurable_toFun T)) (measurableSet_singleton true)
    exact Measurable.ite hm measurable_const measurable_const
  α_zero_or_one k ω := by
    by_cases h : ω.toFun (Sum.inr k) = true <;> simp [h]
  α_prob_one k := by
    have hset : {ω : ProductNoiseOmega T | (if ω.toFun (Sum.inr k) then (1 : ℝ) else 0) = 1} =
        (fun ω : ProductNoiseOmega T ↦ ω.toFun (Sum.inr k)) ⁻¹' {true} := by
      ext ω
      by_cases h : ω.toFun (Sum.inr k) = true <;> simp [h]
    have hm_set :
        MeasurableSet ((fun ω : ProductNoiseOmega T ↦ ω.toFun (Sum.inr k)) ⁻¹' {true}) :=
      ((measurable_pi_apply (X := fun _ : Fin T ⊕ Fin T ↦ Bool) (Sum.inr k)).comp
        (ProductNoiseOmega.measurable_toFun T)) (measurableSet_singleton true)
    have hmp := measurePreserving_eval (productNoiseFactor T αBar h0 h1) (Sum.inr k)
    rw [hset, productNoiseMeasure, Measure.map_apply (ProductNoiseOmega.measurable_mk T) hm_set]
    change (Measure.pi (productNoiseFactor T αBar h0 h1))
      (Function.eval (Sum.inr k) ⁻¹' {true}) = ENNReal.ofReal αBar
    rw [hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet]
    simp [productNoiseFactor, bernoulliMeasure_apply_of_mem_of_notMem,
      ENNReal.ofReal_eq_coe_nnreal h0]
    rfl
  indep := by
    let φ : (i : Fin T ⊕ Fin T) → Bool → ℝ :=
      Sum.elim (fun _ b ↦ if b then 1 else -1) (fun _ b ↦ if b then 1 else 0)
    have hEq :
        Sum.elim (fun k (ω : ProductNoiseOmega T) ↦ if ω.toFun (Sum.inl k) then (1 : ℝ) else -1)
          (fun k (ω : ProductNoiseOmega T) ↦ if ω.toFun (Sum.inr k) then (1 : ℝ) else 0) =
          fun i ω ↦ φ i (ω.toFun i) := by
      ext i ω
      cases i <;> rfl
    rw [hEq]
    have hmeas_i : ∀ i, Measurable (fun ω : ProductNoiseOmega T ↦ φ i (ω.toFun i)) := fun i ↦
      (Measurable.of_discrete (f := φ i)).comp
        ((measurable_pi_apply (X := fun _ : Fin T ⊕ Fin T ↦ Bool) i).comp
          (ProductNoiseOmega.measurable_toFun T))
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmeas_i i).aemeasurable]
    have hmap_joint : (productNoiseMeasure T αBar h0 h1).map
        (fun (ω : ProductNoiseOmega T) i ↦ φ i (ω.toFun i)) =
        (Measure.pi (productNoiseFactor T αBar h0 h1)).map (fun η i ↦ φ i (η i)) := by
      rw [productNoiseMeasure, Measure.map_map (measurable_pi_iff.mpr hmeas_i)
        (ProductNoiseOmega.measurable_mk T)]
      rfl
    have hmap_marg : ∀ i, (productNoiseMeasure T αBar h0 h1).map
        (fun (ω : ProductNoiseOmega T) ↦ φ i (ω.toFun i)) =
        (Measure.pi (productNoiseFactor T αBar h0 h1)).map (fun η ↦ φ i (η i)) := fun i ↦ by
      rw [productNoiseMeasure, Measure.map_map (hmeas_i i) (ProductNoiseOmega.measurable_mk T)]
      rfl
    rw [hmap_joint]
    simp_rw [hmap_marg]
    exact (iIndepFun_pi fun i ↦ (Measurable.of_discrete (f := φ i)).aemeasurable).map_fun_eq_pi_map
      fun i ↦ ((Measurable.of_discrete (f := φ i)).comp (measurable_pi_apply i)).aemeasurable

@[simp]
theorem productNoise_αBar (T : ℕ) (αBar : ℝ) (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    (productNoise T αBar h0 h1).αBar = αBar :=
  rfl

/-! ### Past σ-algebras and reusable L²/measurability helpers -/

/-- Index subset of `Fin T ⊕ Fin T` consisting of white-noise and Bernoulli indices strictly
preceding time `k`. -/
def pastIndexSet (T k : ℕ) : Set (Fin T ⊕ Fin T) :=
  {i | Sum.elim (fun j : Fin T ↦ (j : ℕ) < k) (fun j : Fin T ↦ (j : ℕ) < k) i}

/-- The σ-algebra generated by `{w_j, α_j | j < k}`. -/
@[implicit_reducible]
def pastSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    (noise : BernoulliWhiteNoise Ω P T) (k : ℕ) : MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma (Sum.elim noise.w noise.α) (pastIndexSet T k)

/-- Definitional equation for `pastSigma`. -/
theorem pastSigma_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    (noise : BernoulliWhiteNoise Ω P T) (k : ℕ) :
    pastSigma noise k =
      TauCeti.Probability.blockSigma (Sum.elim noise.w noise.α) (pastIndexSet T k) :=
  rfl

/-- Every past σ-algebra `pastSigma noise k` is bounded above by the ambient σ-algebra on `Ω`. -/
theorem pastSigma_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    (noise : BernoulliWhiteNoise Ω P T) (k : ℕ) :
    pastSigma noise k ≤ (inferInstance : MeasurableSpace Ω) := by
  refine TauCeti.Probability.blockSigma_le (pastIndexSet T k) fun i _ ↦ ?_
  rcases i with j | j <;> simp [noise.w_measurable, noise.α_measurable]

/-- Monotonicity of `pastSigma` in the horizon index `k`. -/
theorem pastSigma_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    (noise : BernoulliWhiteNoise Ω P T) {k l : ℕ} (hkl : k ≤ l) :
    pastSigma noise k ≤ pastSigma noise l := by
  refine TauCeti.Probability.blockSigma_mono fun i hi ↦ ?_
  rcases i with j | j <;> exact lt_of_lt_of_le hi hkl

/-- White noise at index `j < k` is `pastSigma noise k`-measurable. -/
theorem w_measurable_pastSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    (noise : BernoulliWhiteNoise Ω P T) {k : ℕ} {j : Fin T} (hj : (j : ℕ) < k) :
    Measurable[pastSigma noise k] (noise.w j) :=
  TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := Sum.elim noise.w noise.α) (i := Sum.inl j) hj

/-- Bernoulli indicator at index `j < k` is `pastSigma noise k`-measurable. -/
theorem α_measurable_pastSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    (noise : BernoulliWhiteNoise Ω P T) {k : ℕ} {j : Fin T} (hj : (j : ℕ) < k) :
    Measurable[pastSigma noise k] (noise.α j) :=
  TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := Sum.elim noise.w noise.α) (i := Sum.inr j) hj

/-- Any `pastSigma noise k`-measurable random variable together with `α_k` is independent of
`w_k`. -/
theorem indepFun_w_prod_of_measurable_pastSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (noise : BernoulliWhiteNoise Ω P T) {β : Type*} [MeasurableSpace β]
    {f : Ω → β} (k : Fin T) (hf : Measurable[pastSigma noise k] f) :
    IndepFun (noise.w k) (fun ω ↦ (f ω, noise.α k ω)) P := by
  have hdisj : Disjoint ({Sum.inl k} : Set (Fin T ⊕ Fin T)) (pastIndexSet T k ∪ {Sum.inr k}) := by
    rw [Set.disjoint_singleton_left]
    rintro (h1 | h2)
    · exact Nat.lt_irrefl _ h1
    · exact Sum.inl_ne_inr (Set.mem_singleton_iff.mp h2)
  have hw_meas : Measurable[TauCeti.Probability.blockSigma (Sum.elim noise.w noise.α)
      {Sum.inl k}] (noise.w k) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim noise.w noise.α) (i := Sum.inl k) rfl
  have hf_meas : Measurable[TauCeti.Probability.blockSigma (Sum.elim noise.w noise.α)
      (pastIndexSet T k ∪ {Sum.inr k})] f :=
    hf.mono (TauCeti.Probability.blockSigma_mono Set.subset_union_left) le_rfl
  have hα_meas : Measurable[TauCeti.Probability.blockSigma (Sum.elim noise.w noise.α)
      (pastIndexSet T k ∪ {Sum.inr k})] (noise.α k) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim noise.w noise.α) (i := Sum.inr k) (Set.mem_union_right _ rfl)
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (noise.indep.precomp Subtype.val_injective)
    (fun i _ ↦ by rcases i with j | j <;> simp [noise.w_measurable, noise.α_measurable])
    hdisj hw_meas (hf_meas.prodMk hα_meas)

/-- Any `pastSigma noise k`-measurable random variable is independent of `α_k`. -/
theorem indepFun_α_of_measurable_pastSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (noise : BernoulliWhiteNoise Ω P T) {β : Type*} [MeasurableSpace β]
    {f : Ω → β} (k : Fin T) (hf : Measurable[pastSigma noise k] f) :
    IndepFun (noise.α k) f P := by
  have hdisj : Disjoint ({Sum.inr k} : Set (Fin T ⊕ Fin T)) (pastIndexSet T k) := by
    rw [Set.disjoint_singleton_left]
    exact Nat.lt_irrefl _
  have hα_meas : Measurable[TauCeti.Probability.blockSigma (Sum.elim noise.w noise.α)
      {Sum.inr k}] (noise.α k) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim noise.w noise.α) (i := Sum.inr k) rfl
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (noise.indep.precomp Subtype.val_injective)
    (fun i _ ↦ by rcases i with j | j <;> simp [noise.w_measurable, noise.α_measurable])
    hdisj hα_meas hf

/-- Matrix-vector multiplication preserves measurability with respect to any σ-algebra `m`. -/
theorem measurable_mulVec {Ω ι κ : Type*} [Fintype κ]
    {m : MeasurableSpace Ω} (A : Matrix ι κ ℝ) {f : Ω → κ → ℝ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ A *ᵥ f ω) := by
  rw [@measurable_pi_iff]
  intro i
  simp only [mulVec, dotProduct]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact measurable_const.mul ((@measurable_pi_iff _ _ _ m _).mp hf j)

/-- Matrix-vector multiplication preserves `L²(P)` membership. -/
theorem memLp_two_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) {f : Ω → κ → ℝ} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ A *ᵥ f ω) 2 P := by
  rw [memLp_pi_iff] at hf ⊢
  intro i
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (A i j)

/-- Componentwise commutation of Bochner integration with matrix-vector multiplication. -/
theorem integral_mulVec {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype κ] (A : Matrix ι κ ℝ) {f : Ω → κ → ℝ} (hf : ∀ j, Integrable (fun ω ↦ f ω j) P)
    (i : ι) :
    ∫ ω, (A *ᵥ f ω) i ∂P = (A *ᵥ fun j ↦ ∫ ω, f ω j ∂P) i := by
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ ↦ (hf j).const_mul (A i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_const_mul (A i j) (fun ω ↦ f ω j)

/-- Quadratic forms `f ω ⬝ᵥ (Q *ᵥ g ω)` of `L²(P)` vectors are `P`-integrable. -/
theorem integrable_dotProduct_mulVec_of_memLp_two {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] (Q : Matrix ι ι ℝ) {f g : Ω → ι → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (Q *ᵥ g ω)) P := by
  have hQg : MemLp (fun ω ↦ Q *ᵥ g ω) 2 P := memLp_two_mulVec Q hg
  rw [memLp_pi_iff] at hf hQg
  simp only [dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_mul (hQg i)

/-- Square-integrability of one linear stochastic update step driven by `BernoulliWhiteNoise`
applied to a `pastSigma noise k`-measurable `L²(P)` random vector `x`. -/
theorem memLp_two_bernoulliWhiteNoise_step {ι : Type*} [Fintype ι] {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (noise : BernoulliWhiteNoise Ω P T) (k : Fin T)
    (A₁ A₂ C₁ C₂ : Matrix ι ι ℝ) (b₁ b₂ d₁ d₂ : ι → ℝ)
    {x : Ω → ι → ℝ} (hx_meas : Measurable[pastSigma noise k] x) (hx_mem : MemLp x 2 P) :
    MemLp (fun ω ↦
      ((A₁ + noise.α k ω • A₂) *ᵥ x ω + (b₁ + noise.α k ω • b₂)) +
        noise.w k ω • ((C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂))) 2 P := by
  have hx_amb : Measurable x := hx_meas.mono (pastSigma_le noise k) le_rfl
  have hsmul_mem {M : Matrix ι ι ℝ} :
      MemLp (fun ω ↦ noise.α k ω • (M *ᵥ x ω)) 2 P := by
    refine (memLp_two_mulVec M hx_mem).of_le_mul (c := 1) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact ((noise.α_measurable k).smul (measurable_mulVec M hx_amb)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (noise.α_nonneg k ω), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (noise.α_le_one k ω)
  have hα_vec (v : ι → ℝ) : MemLp (fun ω ↦ noise.α k ω • v) 2 P := by
    refine MemLp.of_bound
      ((noise.α_measurable k).smul measurable_const).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (noise.α_nonneg k ω)]
    exact mul_le_of_le_one_left (norm_nonneg _) (noise.α_le_one k ω)
  have hdrift : MemLp (fun ω ↦
      (A₁ + noise.α k ω • A₂) *ᵥ x ω + (b₁ + noise.α k ω • b₂)) 2 P := by
    simp only [add_mulVec, smul_mulVec]
    exact ((memLp_two_mulVec A₁ hx_mem).add hsmul_mem).add ((memLp_const b₁).add (hα_vec b₂))
  have hdiff : MemLp (fun ω ↦
      (C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂)) 2 P := by
    simp only [add_mulVec, smul_mulVec]
    exact ((memLp_two_mulVec C₁ hx_mem).add hsmul_mem).add ((memLp_const d₁).add (hα_vec d₂))
  have hψ_meas : Measurable (fun p : (ι → ℝ) × ℝ ↦
      (C₁ + p.2 • C₂) *ᵥ p.1 + (d₁ + p.2 • d₂)) := by
    rw [measurable_pi_iff]
    intro i
    simp only [add_mulVec, smul_mulVec, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    fun_prop
  have hind_w : IndepFun (noise.w k)
      (fun ω ↦ (C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂)) P := by
    simpa only [Function.comp_def, id_eq] using
      (indepFun_w_prod_of_measurable_pastSigma noise k hx_meas).comp measurable_id hψ_meas
  have hmeas_smul : AEStronglyMeasurable
      (fun ω ↦ noise.w k ω • ((C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂))) P :=
    (noise.w_measurable k).aestronglyMeasurable.smul hdiff.aestronglyMeasurable
  have hnoise : MemLp (fun ω ↦
      noise.w k ω • ((C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂))) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_smul]
    have hw2 : Integrable (fun ω ↦ ‖noise.w k ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (noise.w_measurable k).aestronglyMeasurable).mp
        (noise.w_memLp k)
    have hd2 : Integrable (fun ω ↦
        ‖(C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂)‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
    have hind2 : IndepFun (fun ω ↦ ‖noise.w k ω‖ ^ 2)
        (fun ω ↦ ‖(C₁ + noise.α k ω • C₂) *ᵥ x ω + (d₁ + noise.α k ω • d₂)‖ ^ 2) P :=
      hind_w.comp (φ := fun t : ℝ ↦ ‖t‖ ^ 2)
        (ψ := fun v : ι → ℝ ↦ ‖v‖ ^ 2) (by fun_prop) (by fun_prop)
    convert hind2.integrable_mul hw2 hd2 using 1
    ext ω
    simp only [Pi.mul_apply, Real.norm_eq_abs, sq_abs]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact hdrift.add hnoise

end Papers.arxiv_2208_01414

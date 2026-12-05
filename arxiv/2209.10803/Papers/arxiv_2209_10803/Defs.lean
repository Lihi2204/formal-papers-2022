module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Density

/-!
# Definitions, General Loss Functions, Chebyshev Inequality, and Quantile Shift

Core definitions and preliminary analytic lemmas for Garg and Misra's unified study of order
restricted location/scale parameter estimation under the generalized Pitman nearness criterion
(`arXiv:2209.10803`, Section 2 and Section 3/4 foundational structures).

## Main declarations

* `Papers.arxiv_2209_10803.pitmanNearness`, `Papers.arxiv_2209_10803.IsPitmanNearer`:
  Pitman nearness (`PN`) under absolute error loss.
* `Papers.arxiv_2209_10803.genPitmanNearness`, `Papers.arxiv_2209_10803.IsGenPitmanNearer`,
  `Papers.arxiv_2209_10803.IsGenPitmanNearerEverywhere`,
  `Papers.arxiv_2209_10803.IsGenPitmanNearest`: generalized Pitman nearness (`GPN`) and
  Pitman-nearest estimators within a class.
* `Papers.arxiv_2209_10803.integral_mul_ge_mul_integral_of_monotoneOn`,
  `Papers.arxiv_2209_10803.integral_mul_le_mul_integral_of_monotoneOn_antitoneOn`:
  Chebyshev's association inequality for integrable monotone functions on a probability space.
* `Papers.arxiv_2209_10803.orderedLocationSet`, `Papers.arxiv_2209_10803.orderedScaleSet`:
  order-restricted bivariate location and scale parameter spaces.
* `Papers.arxiv_2209_10803.IsGeneralLocationLoss`,
  `Papers.arxiv_2209_10803.IsGeneralScaleLoss`: general unimodal loss functions on `ℝ` and
  `(0, ∞)`.
* `Papers.arxiv_2209_10803.HasStrictMedianNeighborhood`,
  `Papers.arxiv_2209_10803.quantile_le_quantile_of_ratio_mono`: median neighborhood positivity
  and monotone likelihood-ratio median comparison without division-by-zero restrictions.

## Source correspondence

* `Paper4.tex` (`arXiv:2209.10803`, Section 2):
  - Definition 2.1: `pitmanNearness`, `IsPitmanNearer`.
  - Definition 2.2: `genPitmanNearness`, `IsGenPitmanNearer`.
  - Definition 2.3: `IsGenPitmanNearest`.
  - Proposition 2.1: `integral_mul_ge_mul_integral_of_monotoneOn` and variants.
  - Section 3/4 general loss classes and parameter spaces: `orderedLocationSet`,
    `orderedScaleSet`, `IsGeneralLocationLoss`, `IsGeneralScaleLoss`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for discrepancies in strict
inequalities of Lemma 3.1, Lemma 4.1, and specific examples.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section PitmanNearness

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- The Pitman nearness (`PN`) of estimator `δ₁` relative to `δ₂` for estimating a real-valued
estimand `τ θ` under probability measure `P θ`. -/
def pitmanNearness (P : Θ → Measure Ω) (τ : Θ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ) : ℝ :=
  (P θ).real {x | |δ₁ x - τ θ| < |δ₂ x - τ θ|}

/-- Unfolding lemma for `pitmanNearness`. -/
theorem pitmanNearness_def (P : Θ → Measure Ω) (τ : Θ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ) :
    pitmanNearness P τ δ₁ δ₂ θ = (P θ).real {x | |δ₁ x - τ θ| < |δ₂ x - τ θ|} := by
  rfl

/-- `pitmanNearness` is nonnegative. -/
theorem pitmanNearness_nonneg (P : Θ → Measure Ω) (τ : Θ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ) :
    0 ≤ pitmanNearness P τ δ₁ δ₂ θ :=
  measureReal_nonneg

/-- `pitmanNearness` is at most `1` on a probability space. -/
theorem pitmanNearness_le_one (P : Θ → Measure Ω) (τ : Θ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ)
    [IsProbabilityMeasure (P θ)] : pitmanNearness P τ δ₁ δ₂ θ ≤ 1 :=
  measureReal_le_one

/-- Comparing an estimator to itself gives Pitman nearness `0`. -/
@[simp]
theorem pitmanNearness_self (P : Θ → Measure Ω) (τ : Θ → ℝ) (δ : Ω → ℝ) (θ : Θ) :
    pitmanNearness P τ δ δ θ = 0 := by
  simp [pitmanNearness_def]

/-- Estimator `δ₁` is Pitman nearer to `τ θ` than `δ₂` on parameter set `S` under absolute error
loss if `PN(δ₁, δ₂; θ) ≥ 1 / 2` for all `θ ∈ S`, with strict inequality for some `θ ∈ S`. -/
def IsPitmanNearer (P : Θ → Measure Ω) (τ : Θ → ℝ) (S : Set Θ) (δ₁ δ₂ : Ω → ℝ) : Prop :=
  (∀ θ ∈ S, (1 / 2 : ℝ) ≤ pitmanNearness P τ δ₁ δ₂ θ) ∧
    ∃ θ ∈ S, (1 / 2 : ℝ) < pitmanNearness P τ δ₁ δ₂ θ

/-- Characterization of `IsPitmanNearer`. -/
@[simp]
theorem isPitmanNearer_iff (P : Θ → Measure Ω) (τ : Θ → ℝ) (S : Set Θ) (δ₁ δ₂ : Ω → ℝ) :
    IsPitmanNearer P τ S δ₁ δ₂ ↔
      (∀ θ ∈ S, (1 / 2 : ℝ) ≤ pitmanNearness P τ δ₁ δ₂ θ) ∧
        ∃ θ ∈ S, (1 / 2 : ℝ) < pitmanNearness P τ δ₁ δ₂ θ := by
  rfl

/-- The generalized Pitman nearness (`GPN`) of estimator `δ₁` relative to `δ₂` under loss
function `L : Θ → ℝ → ℝ` and parametric family `P : Θ → Measure Ω`. -/
def genPitmanNearness (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ) : ℝ :=
  (P θ).real {x | L θ (δ₁ x) < L θ (δ₂ x)} +
    (1 / 2 : ℝ) * (P θ).real {x | L θ (δ₁ x) = L θ (δ₂ x)}

/-- Unfolding lemma for `genPitmanNearness`. -/
theorem genPitmanNearness_def (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ) :
    genPitmanNearness P L δ₁ δ₂ θ =
      (P θ).real {x | L θ (δ₁ x) < L θ (δ₂ x)} +
        (1 / 2 : ℝ) * (P θ).real {x | L θ (δ₁ x) = L θ (δ₂ x)} := by
  rfl

/-- `genPitmanNearness` is nonnegative. -/
theorem genPitmanNearness_nonneg (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ) :
    0 ≤ genPitmanNearness P L δ₁ δ₂ θ := by
  rw [genPitmanNearness_def]
  positivity

/-- Generalized Pitman nearness of an estimator relative to itself on a probability space is
`1 / 2`. -/
@[simp]
theorem genPitmanNearness_self (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (δ : Ω → ℝ) (θ : Θ)
    [IsProbabilityMeasure (P θ)] :
    genPitmanNearness P L δ δ θ = 1 / 2 := by
  simp [genPitmanNearness_def]

/-- Symmetry identity: `GPN(δ₁, δ₂; θ) + GPN(δ₂, δ₁; θ) = 1` when both loss evaluations are
measurable under probability measure `P θ`. -/
theorem genPitmanNearness_add_symm (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (δ₁ δ₂ : Ω → ℝ)
    (θ : Θ) [IsProbabilityMeasure (P θ)]
    (h1 : Measurable (fun x ↦ L θ (δ₁ x))) (h2 : Measurable (fun x ↦ L θ (δ₂ x))) :
    genPitmanNearness P L δ₁ δ₂ θ + genPitmanNearness P L δ₂ δ₁ θ = 1 := by
  let sLt := {x | L θ (δ₁ x) < L θ (δ₂ x)}
  let sEq := {x | L θ (δ₁ x) = L θ (δ₂ x)}
  let sGt := {x | L θ (δ₂ x) < L θ (δ₁ x)}
  have hsEq : MeasurableSet sEq := by
    have hpre : sEq = (fun x ↦ L θ (δ₁ x) - L θ (δ₂ x)) ⁻¹' {0} := by
      ext x; simp [sEq, sub_eq_zero]
    rw [hpre]
    exact (h1.sub h2) (measurableSet_singleton 0)
  have hsGt : MeasurableSet sGt := measurableSet_lt h2 h1
  have hd1 : Disjoint sLt sEq := Set.disjoint_left.2 fun _ hlt heq ↦ by
    simp only [Set.mem_ofPred_eq, sLt, sEq] at hlt heq
    exact absurd heq (ne_of_lt hlt)
  have hd2 : Disjoint (sLt ∪ sEq) sGt := by
    rw [Set.disjoint_left]
    rintro x (hlt | heq) hgt <;> simp only [Set.mem_ofPred_eq, sLt, sEq, sGt] at *
    · exact not_lt.2 hlt.le hgt
    · exact absurd heq (ne_of_gt hgt)
  have hunion : sLt ∪ sEq ∪ sGt = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, sLt, sEq, sGt]
    rcases lt_trichotomy (L θ (δ₁ x)) (L θ (δ₂ x)) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum : (P θ).real sLt + (P θ).real sEq + (P θ).real sGt = 1 := by
    rw [← measureReal_union hd1 hsEq, ← measureReal_union hd2 hsGt, hunion, probReal_univ]
  have heq_sym : {x | L θ (δ₂ x) = L θ (δ₁ x)} = sEq := by
    ext x; simp [sEq, eq_comm]
  rw [genPitmanNearness_def, genPitmanNearness_def]
  change (P θ).real sLt + 1 / 2 * (P θ).real sEq +
    ((P θ).real sGt + 1 / 2 * (P θ).real {x | L θ (δ₂ x) = L θ (δ₁ x)}) = 1
  rw [heq_sym]
  linarith

/-- `genPitmanNearness` is at most `1` under measurability on a probability space. -/
theorem genPitmanNearness_le_one (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (δ₁ δ₂ : Ω → ℝ) (θ : Θ)
    [IsProbabilityMeasure (P θ)]
    (h1 : Measurable (fun x ↦ L θ (δ₁ x))) (h2 : Measurable (fun x ↦ L θ (δ₂ x))) :
    genPitmanNearness P L δ₁ δ₂ θ ≤ 1 := by
  linarith [genPitmanNearness_add_symm P L δ₁ δ₂ θ h1 h2,
    genPitmanNearness_nonneg P L δ₂ δ₁ θ]

/-- `pitmanNearness` for estimand `τ` is bounded above by `genPitmanNearness` under absolute error
loss, and agrees with it when ties have probability zero. -/
theorem pitmanNearness_le_genPitmanNearness_abs (P : Θ → Measure Ω) (τ : Θ → ℝ)
    (δ₁ δ₂ : Ω → ℝ) (θ : Θ) :
    pitmanNearness P τ δ₁ δ₂ θ ≤
      genPitmanNearness P (fun t a ↦ |a - τ t|) δ₁ δ₂ θ := by
  rw [pitmanNearness_def, genPitmanNearness_def]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) measureReal_nonneg)

/-- Estimator `δ₁` is generalized Pitman nearer than `δ₂` on parameter set `S` if
`GPN(δ₁, δ₂; θ) ≥ 1 / 2` for all `θ ∈ S`, with strict inequality for some `θ ∈ S`. -/
def IsGenPitmanNearer (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (S : Set Θ) (δ₁ δ₂ : Ω → ℝ) : Prop :=
  (∀ θ ∈ S, (1 / 2 : ℝ) ≤ genPitmanNearness P L δ₁ δ₂ θ) ∧
    ∃ θ ∈ S, (1 / 2 : ℝ) < genPitmanNearness P L δ₁ δ₂ θ

/-- Characterization of `IsGenPitmanNearer`. -/
@[simp]
theorem isGenPitmanNearer_iff (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (S : Set Θ)
    (δ₁ δ₂ : Ω → ℝ) :
    IsGenPitmanNearer P L S δ₁ δ₂ ↔
      (∀ θ ∈ S, (1 / 2 : ℝ) ≤ genPitmanNearness P L δ₁ δ₂ θ) ∧
        ∃ θ ∈ S, (1 / 2 : ℝ) < genPitmanNearness P L δ₁ δ₂ θ := by
  rfl

/-- Uniformly strict generalized Pitman nearness on `S`: `1 / 2 < GPN(δ₁, δ₂; θ)` for every
`θ ∈ S`. -/
def IsGenPitmanNearerEverywhere (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (S : Set Θ)
    (δ₁ δ₂ : Ω → ℝ) : Prop :=
  ∀ θ ∈ S, (1 / 2 : ℝ) < genPitmanNearness P L δ₁ δ₂ θ

/-- Characterization of `IsGenPitmanNearerEverywhere`. -/
@[simp]
theorem isGenPitmanNearerEverywhere_iff (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (S : Set Θ)
    (δ₁ δ₂ : Ω → ℝ) :
    IsGenPitmanNearerEverywhere P L S δ₁ δ₂ ↔
      ∀ θ ∈ S, (1 / 2 : ℝ) < genPitmanNearness P L δ₁ δ₂ θ := by
  rfl

/-- Pointwise strict GPN domination over a nonempty set implies `IsGenPitmanNearer`. -/
theorem IsGenPitmanNearerEverywhere.to_isGenPitmanNearer {P : Θ → Measure Ω}
    {L : Θ → ℝ → ℝ} {S : Set Θ} {δ₁ δ₂ : Ω → ℝ}
    (h : IsGenPitmanNearerEverywhere P L S δ₁ δ₂) (hS : S.Nonempty) :
    IsGenPitmanNearer P L S δ₁ δ₂ := by
  obtain ⟨θ₀, hθ₀⟩ := hS
  rw [isGenPitmanNearer_iff]
  rw [isGenPitmanNearerEverywhere_iff] at h
  exact ⟨fun θ hθ ↦ (h θ hθ).le, θ₀, hθ₀, h θ₀ hθ₀⟩

/-- Estimator `δ₀` is Pitman nearest within estimator class `D` on `S` if `δ₀ ∈ D`,
`GPN(δ₀, δ; θ) ≥ 1 / 2` for all `δ ∈ D` and `θ ∈ S`, and whenever `δ` differs from `δ₀` with
positive probability for some `θ ∈ S`, strict inequality holds at some `θ' ∈ S`. -/
def IsGenPitmanNearest (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (S : Set Θ)
    (D : Set (Ω → ℝ)) (δ₀ : Ω → ℝ) : Prop :=
  δ₀ ∈ D ∧ ∀ δ ∈ D, (∀ θ ∈ S, (1 / 2 : ℝ) ≤ genPitmanNearness P L δ₀ δ θ) ∧
    ((∃ θ ∈ S, P θ {x | δ₀ x ≠ δ x} ≠ 0) → ∃ θ ∈ S, (1 / 2 : ℝ) < genPitmanNearness P L δ₀ δ θ)

/-- Characterization of `IsGenPitmanNearest`. -/
@[simp]
theorem isGenPitmanNearest_iff (P : Θ → Measure Ω) (L : Θ → ℝ → ℝ) (S : Set Θ)
    (D : Set (Ω → ℝ)) (δ₀ : Ω → ℝ) :
    IsGenPitmanNearest P L S D δ₀ ↔
      δ₀ ∈ D ∧ ∀ δ ∈ D, (∀ θ ∈ S, (1 / 2 : ℝ) ≤ genPitmanNearness P L δ₀ δ θ) ∧
        ((∃ θ ∈ S, P θ {x | δ₀ x ≠ δ x} ≠ 0) →
          ∃ θ ∈ S, (1 / 2 : ℝ) < genPitmanNearness P L δ₀ δ θ) := by
  rfl

end PitmanNearness

section Chebyshev

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_comp_fst_mul_snd {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : Ω × Ω ↦ f p.1 * g p.2) (μ.prod μ) := by
  simpa only [smul_eq_mul] using hf.smul_prod hg

private lemma integrable_comp_snd_mul_fst {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun p : Ω × Ω ↦ f p.2 * g p.1) (μ.prod μ) := by
  have h : (fun p : Ω × Ω ↦ f p.2 * g p.1) = (fun p : Ω × Ω ↦ g p.1 * f p.2) := by
    ext p; ring
  rw [h]
  exact integrable_comp_fst_mul_snd hg hf

/-- **Proposition 2.1 (Chebyshev's association inequality, same monotonicity)**: if `k₁` and `k₂`
are monotone on a measurable set `T` carrying the law of `S` under probability measure `μ`, and if
`k₁ ∘ S`, `k₂ ∘ S`, and `(k₁ ∘ S) * (k₂ ∘ S)` are integrable, then
`(∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ) ≤ ∫ ω, k₁ (S ω) * k₂ (S ω) ∂μ`. -/
theorem integral_mul_ge_mul_integral_of_monotoneOn {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {T : Set ℝ} (hT : ∀ᵐ ω ∂μ, S ω ∈ T) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : MonotoneOn k₁ T) (hk₂ : MonotoneOn k₂ T)
    (h1 : Integrable (fun ω ↦ k₁ (S ω)) μ) (h2 : Integrable (fun ω ↦ k₂ (S ω)) μ)
    (h12 : Integrable (fun ω ↦ k₁ (S ω) * k₂ (S ω)) μ) :
    (∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ) ≤ ∫ ω, k₁ (S ω) * k₂ (S ω) ∂μ := by
  have hprod_ae : ∀ᵐ p ∂(μ.prod μ),
      0 ≤ (k₁ (S p.1) - k₁ (S p.2)) * (k₂ (S p.1) - k₂ (S p.2)) := by
    have h1_ae : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), S p.1 ∈ T :=
      Measure.quasiMeasurePreserving_fst.ae hT
    have h2_ae : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), S p.2 ∈ T :=
      Measure.quasiMeasurePreserving_snd.ae hT
    filter_upwards [h1_ae, h2_ae] with p hp1 hp2
    rcases le_total (S p.1) (S p.2) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (hk₁ hp1 hp2 hle)) (sub_nonpos.2 (hk₂ hp1 hp2 hle))
    · exact mul_nonneg
        (sub_nonneg.2 (hk₁ hp2 hp1 hle)) (sub_nonneg.2 (hk₂ hp2 hp1 hle))
  have hint11 : Integrable (fun p : Ω × Ω ↦ k₁ (S p.1) * k₂ (S p.1)) (μ.prod μ) :=
    h12.comp_fst μ
  have hint12 : Integrable (fun p : Ω × Ω ↦ k₁ (S p.1) * k₂ (S p.2)) (μ.prod μ) :=
    integrable_comp_fst_mul_snd h1 h2
  have hint21 : Integrable (fun p : Ω × Ω ↦ k₁ (S p.2) * k₂ (S p.1)) (μ.prod μ) :=
    integrable_comp_snd_mul_fst h1 h2
  have hint22 : Integrable (fun p : Ω × Ω ↦ k₁ (S p.2) * k₂ (S p.2)) (μ.prod μ) :=
    h12.comp_snd μ
  have hnonneg : 0 ≤ ∫ p : Ω × Ω,
      (k₁ (S p.1) - k₁ (S p.2)) * (k₂ (S p.1) - k₂ (S p.2)) ∂(μ.prod μ) :=
    integral_nonneg_of_ae hprod_ae
  have heq :
      ∫ p : Ω × Ω, (k₁ (S p.1) - k₁ (S p.2)) * (k₂ (S p.1) - k₂ (S p.2)) ∂(μ.prod μ) =
        2 * (∫ ω, k₁ (S ω) * k₂ (S ω) ∂μ -
          (∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ)) := by
    have hint_s1 : Integrable (fun p : Ω × Ω ↦
        k₁ (S p.1) * k₂ (S p.1) - k₁ (S p.1) * k₂ (S p.2)) (μ.prod μ) := hint11.sub hint12
    have hint_s2 : Integrable (fun p : Ω × Ω ↦
        k₁ (S p.2) * k₂ (S p.2) - k₁ (S p.2) * k₂ (S p.1)) (μ.prod μ) := hint22.sub hint21
    have hsplit : (fun p : Ω × Ω ↦ (k₁ (S p.1) - k₁ (S p.2)) * (k₂ (S p.1) - k₂ (S p.2))) =
        fun p ↦ (k₁ (S p.1) * k₂ (S p.1) - k₁ (S p.1) * k₂ (S p.2)) +
          (k₁ (S p.2) * k₂ (S p.2) - k₁ (S p.2) * k₂ (S p.1)) := by
      ext p; ring
    rw [hsplit, integral_add hint_s1 hint_s2,
      integral_sub hint11 hint12, integral_sub hint22 hint21,
      integral_fun_fst (fun ω ↦ k₁ (S ω) * k₂ (S ω)),
      integral_fun_snd (fun ω ↦ k₁ (S ω) * k₂ (S ω)),
      integral_prod_mul (fun ω ↦ k₁ (S ω)) (fun ω ↦ k₂ (S ω)),
      show ∫ p : Ω × Ω, k₁ (S p.2) * k₂ (S p.1) ∂(μ.prod μ) =
        (∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ) by
        rw [show (fun p : Ω × Ω ↦ k₁ (S p.2) * k₂ (S p.1)) =
            (fun p : Ω × Ω ↦ k₂ (S p.1) * k₁ (S p.2)) from by ext p; ring,
          integral_prod_mul (fun ω ↦ k₂ (S ω)) (fun ω ↦ k₁ (S ω)), mul_comm]]
    simp only [probReal_univ, one_smul]
    ring
  linarith

/-- **Proposition 2.1 (Chebyshev's association inequality, both antitone)**: if `k₁` and `k₂` are
antitone on `T`, then `E[k₁(S)] * E[k₂(S)] ≤ E[k₁(S) * k₂(S)]`. -/
theorem integral_mul_ge_mul_integral_of_antitoneOn {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {T : Set ℝ} (hT : ∀ᵐ ω ∂μ, S ω ∈ T) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : AntitoneOn k₁ T) (hk₂ : AntitoneOn k₂ T)
    (h1 : Integrable (fun ω ↦ k₁ (S ω)) μ) (h2 : Integrable (fun ω ↦ k₂ (S ω)) μ)
    (h12 : Integrable (fun ω ↦ k₁ (S ω) * k₂ (S ω)) μ) :
    (∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ) ≤ ∫ ω, k₁ (S ω) * k₂ (S ω) ∂μ := by
  have hk₁' : MonotoneOn (-k₁) T := fun _ ha _ hb hab ↦ neg_le_neg (hk₁ ha hb hab)
  have hk₂' : MonotoneOn (-k₂) T := fun _ ha _ hb hab ↦ neg_le_neg (hk₂ ha hb hab)
  have h := integral_mul_ge_mul_integral_of_monotoneOn hT hk₁' hk₂' h1.neg h2.neg
    (by simpa [neg_mul_neg] using h12)
  simp only [Pi.neg_apply, integral_neg, neg_mul_neg] at h
  exact h

/-- **Proposition 2.1 (Chebyshev's association inequality, opposite monotonicity)**: if `k₁` is
monotone and `k₂` is antitone on `T`, then `E[k₁(S) * k₂(S)] ≤ E[k₁(S)] * E[k₂(S)]`. -/
theorem integral_mul_le_mul_integral_of_monotoneOn_antitoneOn {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} {T : Set ℝ} (hT : ∀ᵐ ω ∂μ, S ω ∈ T) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : MonotoneOn k₁ T) (hk₂ : AntitoneOn k₂ T)
    (h1 : Integrable (fun ω ↦ k₁ (S ω)) μ) (h2 : Integrable (fun ω ↦ k₂ (S ω)) μ)
    (h12 : Integrable (fun ω ↦ k₁ (S ω) * k₂ (S ω)) μ) :
    ∫ ω, k₁ (S ω) * k₂ (S ω) ∂μ ≤ (∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ) := by
  have hk₂' : MonotoneOn (-k₂) T := fun _ ha _ hb hab ↦ neg_le_neg (hk₂ ha hb hab)
  have h := integral_mul_ge_mul_integral_of_monotoneOn hT hk₁ hk₂' h1 h2.neg
    (by simpa [mul_neg] using h12.neg)
  simp only [Pi.neg_apply, integral_neg, mul_neg] at h
  linarith

/-- **Proposition 2.1 (Chebyshev's association inequality, antitone/monotone)**: if `k₁` is
antitone and `k₂` is monotone on `T`, then `E[k₁(S) * k₂(S)] ≤ E[k₁(S)] * E[k₂(S)]`. -/
theorem integral_mul_le_mul_integral_of_antitoneOn_monotoneOn {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} {T : Set ℝ} (hT : ∀ᵐ ω ∂μ, S ω ∈ T) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : AntitoneOn k₁ T) (hk₂ : MonotoneOn k₂ T)
    (h1 : Integrable (fun ω ↦ k₁ (S ω)) μ) (h2 : Integrable (fun ω ↦ k₂ (S ω)) μ)
    (h12 : Integrable (fun ω ↦ k₁ (S ω) * k₂ (S ω)) μ) :
    ∫ ω, k₁ (S ω) * k₂ (S ω) ∂μ ≤ (∫ ω, k₁ (S ω) ∂μ) * (∫ ω, k₂ (S ω) ∂μ) := by
  have h := integral_mul_le_mul_integral_of_monotoneOn_antitoneOn hT hk₂ hk₁ h2 h1
    (by simpa only [mul_comm] using h12)
  have hcomm1 : (fun ω ↦ k₂ (S ω) * k₁ (S ω)) = fun ω ↦ k₁ (S ω) * k₂ (S ω) := by
    ext ω; ring
  rw [hcomm1, mul_comm (∫ ω, k₂ (S ω) ∂μ)] at h
  exact h

end Chebyshev

section ParameterSpacesAndLosses

/-- Order-restricted bivariate location parameter space `{(θ₁, θ₂) ∈ ℝ² | θ₁ ≤ θ₂}`. -/
def orderedLocationSet : Set (ℝ × ℝ) := {θ | θ.1 ≤ θ.2}

/-- Characterization of membership in `orderedLocationSet`. -/
@[simp]
theorem mem_orderedLocationSet_iff {θ : ℝ × ℝ} : θ ∈ orderedLocationSet ↔ θ.1 ≤ θ.2 := by
  rfl

/-- Order-restricted bivariate scale parameter space `{(θ₁, θ₂) ∈ (0, ∞)² | θ₁ ≤ θ₂}`. -/
def orderedScaleSet : Set (ℝ × ℝ) := {θ | 0 < θ.1 ∧ θ.1 ≤ θ.2}

/-- Characterization of membership in `orderedScaleSet`. -/
@[simp]
theorem mem_orderedScaleSet_iff {θ : ℝ × ℝ} :
    θ ∈ orderedScaleSet ↔ 0 < θ.1 ∧ θ.1 ≤ θ.2 := by
  rfl

/-- General loss profile `W : ℝ → ℝ` for location estimation: nonnegative, vanishing at `0`,
strictly decreasing on `(-∞, 0)`, and strictly increasing on `(0, ∞)`. -/
structure IsGeneralLocationLoss (W : ℝ → ℝ) : Prop where
  /-- Nonnegativity on `ℝ`. -/
  nonneg : ∀ t, 0 ≤ W t
  /-- Vanishing at the origin. -/
  zero_eq : W 0 = 0
  /-- Strict decrease on `(-∞, 0)`. -/
  strictAntiOn_Iio : StrictAntiOn W (Iio 0)
  /-- Strict increase on `(0, ∞)`. -/
  strictMonoOn_Ioi : StrictMonoOn W (Ioi 0)

/-- Characterization of `IsGeneralLocationLoss`. -/
@[simp]
theorem isGeneralLocationLoss_iff {W : ℝ → ℝ} :
    IsGeneralLocationLoss W ↔
      (∀ t, 0 ≤ W t) ∧ W 0 = 0 ∧ StrictAntiOn W (Iio 0) ∧ StrictMonoOn W (Ioi 0) :=
  ⟨fun h ↦ ⟨h.nonneg, h.zero_eq, h.strictAntiOn_Iio, h.strictMonoOn_Ioi⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every nonzero point has strictly positive general location loss. -/
theorem IsGeneralLocationLoss.pos_of_ne_zero {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
    {t : ℝ} (ht : t ≠ 0) : 0 < W t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hhalf : t < t / 2 := by linarith
    have hlt2 : t / 2 < 0 := by linarith
    exact lt_of_le_of_lt (hW.nonneg (t / 2)) (hW.strictAntiOn_Iio hlt hlt2 hhalf)
  · exact absurd rfl ht
  · have hhalf : t / 2 < t := by linarith
    have hgt2 : 0 < t / 2 := by linarith
    exact lt_of_le_of_lt (hW.nonneg (t / 2)) (hW.strictMonoOn_Ioi hgt2 hgt hhalf)

/-- A general location loss is strictly decreasing on `(-∞, 0]`. -/
theorem IsGeneralLocationLoss.strictAntiOn_Iic {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) :
    StrictAntiOn W (Iic 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hb with rfl | hbt
  · rw [hW.zero_eq]
    exact hW.pos_of_ne_zero hab.ne
  · exact hW.strictAntiOn_Iio (lt_trans hab hbt) hbt hab

/-- A general location loss is strictly increasing on `[0, ∞)`. -/
theorem IsGeneralLocationLoss.strictMonoOn_Ici {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) :
    StrictMonoOn W (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | hat
  · rw [hW.zero_eq]
    exact hW.pos_of_ne_zero hab.ne'
  · exact hW.strictMonoOn_Ioi hat (lt_trans hat hab) hab

/-- Every general location loss function is Borel measurable (piecewise monotone around `0`). -/
theorem IsGeneralLocationLoss.measurable {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) :
    Measurable W := by
  rw [show W = fun x ↦ (if x < 0 then W x else 0) + (if 0 < x then W x else 0) from funext
    fun x ↦ by rcases lt_trichotomy x 0 with h | h | h <;> simp [h, h.le, hW.zero_eq]]
  refine (Antitone.measurable fun x y hxy ↦ by
    split_ifs with hy hx hx
    exacts [hxy.lt_or_eq.elim (fun h ↦ (hW.strictAntiOn_Iio hx hy h).le) (· ▸ le_rfl),
      absurd (lt_of_le_of_lt hxy hy) hx, hW.nonneg x, le_rfl]).add
    (Monotone.measurable fun x y hxy ↦ by
      split_ifs with hx hy hy
      exacts [hxy.lt_or_eq.elim (fun h ↦ (hW.strictMonoOn_Ioi hx hy h).le) (· ▸ le_rfl),
        absurd (lt_of_lt_of_le hx hxy) hy, hW.nonneg y, le_rfl])

/-- Absolute error loss `|t|` is a general location loss. -/
theorem isGeneralLocationLoss_abs : IsGeneralLocationLoss (fun t : ℝ ↦ |t|) where
  nonneg _ := abs_nonneg _
  zero_eq := abs_zero
  strictAntiOn_Iio _ ha _ hb hab := by
    dsimp only
    rw [abs_of_neg ha, abs_of_neg hb]
    exact neg_lt_neg hab
  strictMonoOn_Ioi _ ha _ hb hab := by
    dsimp only
    rw [abs_of_pos ha, abs_of_pos hb]
    exact hab

/-- General loss profile `W : ℝ → ℝ` for scale estimation on `(0, ∞)`: nonnegative on `(0, ∞)`,
vanishing at `1`, strictly decreasing on `(0, 1)`, and strictly increasing on `(1, ∞)`. -/
structure IsGeneralScaleLoss (W : ℝ → ℝ) : Prop where
  /-- Nonnegativity on `(0, ∞)`. -/
  nonnegOn : ∀ ⦃t : ℝ⦄, 0 < t → 0 ≤ W t
  /-- Vanishing at `1`. -/
  one_eq : W 1 = 0
  /-- Strict decrease on `(0, 1)`. -/
  strictAntiOn_Ioo : StrictAntiOn W (Ioo 0 1)
  /-- Strict increase on `(1, ∞)`. -/
  strictMonoOn_Ioi : StrictMonoOn W (Ioi 1)

/-- Characterization of `IsGeneralScaleLoss`. -/
@[simp]
theorem isGeneralScaleLoss_iff {W : ℝ → ℝ} :
    IsGeneralScaleLoss W ↔
      (∀ ⦃t : ℝ⦄, 0 < t → 0 ≤ W t) ∧ W 1 = 0 ∧ StrictAntiOn W (Ioo 0 1) ∧
        StrictMonoOn W (Ioi 1) :=
  ⟨fun h ↦ ⟨h.nonnegOn, h.one_eq, h.strictAntiOn_Ioo, h.strictMonoOn_Ioi⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every positive point distinct from `1` has strictly positive general scale loss. -/
theorem IsGeneralScaleLoss.pos_of_ne_one {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) : 0 < W t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hm : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt (hW.nonnegOn hm.1)
      (hW.strictAntiOn_Ioo ⟨ht, hlt⟩ hm (by linarith))
  · exact absurd rfl ht1
  · have hm : (1 + t) / 2 ∈ Ioi (1 : ℝ) := by dsimp [Ioi]; linarith
    exact lt_of_le_of_lt (hW.nonnegOn (by linarith [hm]))
      (hW.strictMonoOn_Ioi hm hgt (by linarith))

/-- A general scale loss is strictly decreasing on `(0, 1]`. -/
theorem IsGeneralScaleLoss.strictAntiOn_Ioc {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) :
    StrictAntiOn W (Ioc 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hb.2 with rfl | hbt
  · rw [hW.one_eq]
    exact hW.pos_of_ne_one ha.1 hab.ne
  · exact hW.strictAntiOn_Ioo ⟨ha.1, lt_trans hab hbt⟩ ⟨hb.1, hbt⟩ hab

/-- A general scale loss is strictly increasing on `[1, ∞)`. -/
theorem IsGeneralScaleLoss.strictMonoOn_Ici {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) :
    StrictMonoOn W (Ici 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha with rfl | hat
  · rw [hW.one_eq]
    exact hW.pos_of_ne_one (by linarith) hab.ne'
  · exact hW.strictMonoOn_Ioi hat (lt_trans hat hab) hab

/-- Normalized absolute error loss `|t - 1|` is a general scale loss. -/
theorem isGeneralScaleLoss_abs_sub_one : IsGeneralScaleLoss (fun t : ℝ ↦ |t - 1|) where
  nonnegOn _ _ := abs_nonneg _
  one_eq := by simp
  strictAntiOn_Ioo _ ha _ hb hab := by
    dsimp only
    rw [abs_of_neg (sub_neg.2 ha.2), abs_of_neg (sub_neg.2 hb.2)]
    linarith
  strictMonoOn_Ioi _ ha _ hb hab := by
    dsimp only
    rw [abs_of_pos (sub_pos.2 ha), abs_of_pos (sub_pos.2 hb)]
    linarith

end ParameterSpacesAndLosses

section MedianAndMonotoneRatio

/-- Measure `μ` on `ℝ` assigns strictly positive mass to every left and right punctured
neighborhood of `m`. This is the exact non-flatness condition ensuring uniqueness of the median
and strict Pitman nearness at `c₂ = m` for continuous loss profiles. -/
def HasStrictMedianNeighborhood (μ : Measure ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, 0 < μ (Ioo (m - ε) m) ∧ 0 < μ (Ioo m (m + ε))

/-- Characterization of `HasStrictMedianNeighborhood`. -/
@[simp]
theorem hasStrictMedianNeighborhood_iff {μ : Measure ℝ} {m : ℝ} :
    HasStrictMedianNeighborhood μ m ↔
      ∀ ε > 0, 0 < μ (Ioo (m - ε) m) ∧ 0 < μ (Ioo m (m + ε)) := by
  rfl

/-- If `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))` has measurable density `g` that is
strictly positive on an open interval `(a, b)` containing `m`, then `μ` satisfies
`HasStrictMedianNeighborhood μ m`. -/
theorem hasStrictMedianNeighborhood_withDensity_of_pos_Ioo {g : ℝ → ℝ} {a b m : ℝ}
    (hg_meas : Measurable g) (hm : m ∈ Ioo a b) (hg : ∀ x ∈ Ioo a b, 0 < g x) :
    HasStrictMedianNeighborhood (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) m := by
  intro ε hε
  constructor
  · let l := max a (m - ε)
    have hlm : l < m := max_lt hm.1 (by linarith)
    have hsub : Ioo l m ⊆ Ioo (m - ε) m := Ioo_subset_Ioo_left (le_max_right _ _)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [withDensity_apply _ measurableSet_Ioo,
      lintegral_pos_iff_support hg_meas.ennreal_ofReal]
    have hsub_supp : Ioo l m ⊆ Function.support (fun x ↦ ENNReal.ofReal (g x)) := by
      intro x hx
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hg x ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_trans hx.2 hm.2⟩
    have hvol : 0 < volume.restrict (Ioo l m) (Ioo l m) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact lt_of_lt_of_le hvol (measure_mono hsub_supp)
  · let r := min b (m + ε)
    have hmr : m < r := lt_min hm.2 (by linarith)
    have hsub : Ioo m r ⊆ Ioo m (m + ε) := Ioo_subset_Ioo_right (min_le_right _ _)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [withDensity_apply _ measurableSet_Ioo,
      lintegral_pos_iff_support hg_meas.ennreal_ofReal]
    have hsub_supp : Ioo m r ⊆ Function.support (fun x ↦ ENNReal.ofReal (g x)) := by
      intro x hx
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hg x ⟨lt_trans hm.1 hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    have hvol : 0 < volume.restrict (Ioo m r) (Ioo m r) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact lt_of_lt_of_le hvol (measure_mono hsub_supp)

private lemma ennreal_div_le_div_iff_mul_le {a b c d : ℝ≥0∞}
    (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hd0 : d ≠ 0) (hdt : d ≠ ⊤) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)]
  constructor
  · intro h
    have h1 : a * d ≤ (c / d * b) * d := mul_le_mul_left h d
    have h2 : (c / d * b) * d = c * b := by
      rw [mul_assoc, mul_comm b d, ← mul_assoc, ENNReal.div_mul_cancel hd0 hdt]
    rwa [h2] at h1
  · intro h
    have h1 : a ≤ (c * b) / d :=
      (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)).2 h
    have h2 : (c * b) / d = c / d * b := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    rwa [h2] at h1

/-- Extended-real ratio monotonicity outside `0/0` points is equivalent to the cross-multiplied
inequality `num x * den y ≤ num y * den x` for nonnegative functions. -/
theorem extendedRatioMono_iff_crossMul {num den : ℝ → ℝ}
    (hnum : ∀ x, 0 ≤ num x) (hden : ∀ x, 0 ≤ den x) :
    (∀ ⦃x y : ℝ⦄, x ≤ y → (num x ≠ 0 ∨ den x ≠ 0) → (num y ≠ 0 ∨ den y ≠ 0) →
      ENNReal.ofReal (num x) / ENNReal.ofReal (den x) ≤
        ENNReal.ofReal (num y) / ENNReal.ofReal (den y)) ↔
      ∀ ⦃x y : ℝ⦄, x ≤ y → num x * den y ≤ num y * den x := by
  constructor
  · intro h x y hxy
    by_cases hx : num x = 0 ∧ den x = 0
    · simp [hx.1, hx.2]
    by_cases hy : num y = 0 ∧ den y = 0
    · simp [hy.1, hy.2]
    have hx' : num x ≠ 0 ∨ den x ≠ 0 := not_and_or.1 hx
    have hy' : num y ≠ 0 ∨ den y ≠ 0 := not_and_or.1 hy
    have hdiv := h hxy hx' hy'
    rcases eq_or_lt_of_le (hden x) with hdx | hdx
    · have hnx : 0 < num x := lt_of_le_of_ne (hnum x) (hx'.resolve_right (not_not.2 hdx.symm)).symm
      have htop : ENNReal.ofReal (num x) / ENNReal.ofReal (den x) = ⊤ := by
        rw [← hdx, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 hnx).ne']
      rw [htop, top_le_iff] at hdiv
      have hdy : den y = 0 := by
        by_contra hdy_ne
        have hdy_pos : 0 < den y := lt_of_le_of_ne (hden y) (Ne.symm hdy_ne)
        have hlt : ENNReal.ofReal (num y) / ENNReal.ofReal (den y) < ⊤ :=
          ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hdy_pos).ne'
        exact hlt.ne hdiv
      simp [← hdx, hdy]
    · rcases eq_or_lt_of_le (hden y) with hdy | hdy
      · simp only [← hdy, mul_zero]
        exact mul_nonneg (hnum y) (hden x)
      · rw [ennreal_div_le_div_iff_mul_le (ENNReal.ofReal_pos.2 hdx).ne' ENNReal.ofReal_ne_top
          (ENNReal.ofReal_pos.2 hdy).ne' ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul (hnum x), ← ENNReal.ofReal_mul (hnum y),
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hnum y) (hden x))] at hdiv
        exact hdiv
  · intro h x y hxy hx hy
    rcases eq_or_lt_of_le (hden x) with hdx | hdx
    · have hnx : 0 < num x := lt_of_le_of_ne (hnum x) (hx.resolve_right (not_not.2 hdx.symm)).symm
      have hmul := h hxy
      rw [← hdx, mul_zero] at hmul
      have hdy : den y = 0 := by
        by_contra hdy_ne
        have hdy_pos : 0 < den y := lt_of_le_of_ne (hden y) (Ne.symm hdy_ne)
        linarith [mul_pos hnx hdy_pos]
      have hny : 0 < num y := lt_of_le_of_ne (hnum y) (hy.resolve_right (not_not.2 hdy)).symm
      rw [← hdx, hdy, ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.2 hnx).ne',
        ENNReal.div_zero (ENNReal.ofReal_pos.2 hny).ne']
    · rcases eq_or_lt_of_le (hden y) with hdy | hdy
      · have hny : 0 < num y := lt_of_le_of_ne (hnum y) (hy.resolve_right (not_not.2 hdy.symm)).symm
        rw [← hdy, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 hny).ne']
        exact le_top
      · rw [ennreal_div_le_div_iff_mul_le (ENNReal.ofReal_pos.2 hdx).ne' ENNReal.ofReal_ne_top
          (ENNReal.ofReal_pos.2 hdy).ne' ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul (hnum x), ← ENNReal.ofReal_mul (hnum y),
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hnum y) (hden x))]
        exact h hxy

/-- **Monotone likelihood-ratio median comparison**: if two probability densities `g₁, g₂` on
`ℝ` satisfy the cross-multiplied monotone ratio condition `g₂ x * g₁ y ≤ g₂ y * g₁ x` for all
`x ≤ y`, then the median of `g₁` is at most the median of `g₂`. -/
theorem quantile_le_quantile_of_crossMul {g₁ g₂ : ℝ → ℝ}
    (hg₁_nn : ∀ s, 0 ≤ g₁ s) (hg₂_nn : ∀ s, 0 ≤ g₂ s)
    (hg₁_int : Integrable g₁) (hg₂_int : Integrable g₂)
    (hg₁_one : ∫ s, g₁ s = 1) (hg₂_one : ∫ s, g₂ s = 1)
    (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y → g₂ x * g₁ y ≤ g₂ y * g₁ x) :
    (volume.withDensity fun s ↦ ENNReal.ofReal (g₁ s)).quantile (1 / 2) ≤
      (volume.withDensity fun s ↦ ENNReal.ofReal (g₂ s)).quantile (1 / 2) := by
  let μ₁ := volume.withDensity fun s ↦ ENNReal.ofReal (g₁ s)
  let μ₂ := volume.withDensity fun s ↦ ENNReal.ofReal (g₂ s)
  have hprob₁ : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg₁_int (ae_of_all _ hg₁_nn),
      hg₁_one, ENNReal.ofReal_one]
  have hprob₂ : IsProbabilityMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg₂_int (ae_of_all _ hg₂_nn),
      hg₂_one, ENNReal.ofReal_one]
  let m₂ := μ₂.quantile (1 / 2)
  have hcdf₂ : cdf μ₂ m₂ = 1 / 2 :=
    Measure.cdf_quantile_of_noAtoms μ₂ (by norm_num) (by norm_num)
  have hint_g₂_Iic : ∫ x in Iic m₂, g₂ x = 1 / 2 := by
    have hm2 : μ₂.real (Iic m₂) = ∫ x in Iic m₂, g₂ x :=
      TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ fun s ↦ hg₂_nn s)
        measurableSet_Iic hg₂_int.integrableOn.aestronglyMeasurable.aemeasurable
    rw [← cdf_eq_real, hcdf₂] at hm2
    exact hm2.symm
  have hint_g₂_Ioi : ∫ y in Ioi m₂, g₂ y = 1 / 2 := by
    have hsplit := integral_add_compl (s := Iic m₂) measurableSet_Iic hg₂_int
    rw [compl_Iic] at hsplit
    linarith [hint_g₂_Iic, hg₂_one]
  have hint_g₁_Ioi : ∫ y in Ioi m₂, g₁ y = 1 - ∫ x in Iic m₂, g₁ x := by
    have hsplit := integral_add_compl (s := Iic m₂) measurableSet_Iic hg₁_int
    rw [compl_Iic] at hsplit
    linarith [hg₁_one]
  have hprod_int1 : IntegrableOn (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) (Iic m₂ ×ˢ Ioi m₂) := by
    change Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)
      ((volume.prod volume).restrict (Iic m₂ ×ˢ Ioi m₂))
    rw [← Measure.prod_restrict]
    simpa only [smul_eq_mul] using hg₁_int.integrableOn.smul_prod hg₂_int.integrableOn
  have hprod_int2 : IntegrableOn (fun p : ℝ × ℝ ↦ g₂ p.1 * g₁ p.2) (Iic m₂ ×ˢ Ioi m₂) := by
    change Integrable (fun p : ℝ × ℝ ↦ g₂ p.1 * g₁ p.2)
      ((volume.prod volume).restrict (Iic m₂ ×ˢ Ioi m₂))
    rw [← Measure.prod_restrict]
    simpa only [smul_eq_mul] using hg₂_int.integrableOn.smul_prod hg₁_int.integrableOn
  have hnonneg : 0 ≤ ∫ p : ℝ × ℝ in Iic m₂ ×ˢ Ioi m₂, (g₂ p.2 * g₁ p.1 - g₂ p.1 * g₁ p.2) := by
    refine setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Ioi) fun p hp ↦ ?_
    have hle : p.1 ≤ p.2 := le_trans hp.1 hp.2.le
    exact sub_nonneg.2 (hratio hle)
  have hcomm : (fun p : ℝ × ℝ ↦ g₂ p.2 * g₁ p.1) = fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 := by
    ext p; ring
  have hint_sub :
      ∫ p : ℝ × ℝ in Iic m₂ ×ˢ Ioi m₂, (g₂ p.2 * g₁ p.1 - g₂ p.1 * g₁ p.2) =
        (∫ x in Iic m₂, g₁ x) * (∫ y in Ioi m₂, g₂ y) -
          (∫ x in Iic m₂, g₂ x) * (∫ y in Ioi m₂, g₁ y) := by
    rw [integral_sub (by rwa [hcomm]) hprod_int2, hcomm,
      Measure.volume_eq_prod, setIntegral_prod_mul g₁ g₂ (Iic m₂) (Ioi m₂),
      setIntegral_prod_mul g₂ g₁ (Iic m₂) (Ioi m₂)]
  rw [hint_sub, hint_g₂_Ioi, hint_g₂_Iic, hint_g₁_Ioi] at hnonneg
  have hcdf₁_ge : 1 / 2 ≤ ∫ x in Iic m₂, g₁ x := by linarith
  have hcdf₁_eq : cdf μ₁ m₂ = ∫ x in Iic m₂, g₁ x := by
    rw [cdf_eq_real]
    exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ fun s ↦ hg₁_nn s)
      measurableSet_Iic hg₁_int.integrableOn.aestronglyMeasurable.aemeasurable
  rw [Measure.quantile_le_iff μ₁ (by norm_num) (by norm_num), hcdf₁_eq]
  exact hcdf₁_ge

/-- **Antitone likelihood-ratio median comparison**: if `g₂ y * g₁ x ≤ g₂ x * g₁ y` for all
`x ≤ y`, then the median of `g₂` is at most the median of `g₁`. -/
theorem quantile_le_quantile_of_crossMul_anti {g₁ g₂ : ℝ → ℝ}
    (hg₁_nn : ∀ s, 0 ≤ g₁ s) (hg₂_nn : ∀ s, 0 ≤ g₂ s)
    (hg₁_int : Integrable g₁) (hg₂_int : Integrable g₂)
    (hg₁_one : ∫ s, g₁ s = 1) (hg₂_one : ∫ s, g₂ s = 1)
    (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y → g₂ y * g₁ x ≤ g₂ x * g₁ y) :
    (volume.withDensity fun s ↦ ENNReal.ofReal (g₂ s)).quantile (1 / 2) ≤
      (volume.withDensity fun s ↦ ENNReal.ofReal (g₁ s)).quantile (1 / 2) :=
  quantile_le_quantile_of_crossMul hg₂_nn hg₁_nn hg₂_int hg₁_int hg₂_one hg₁_one
    fun _ _ hxy ↦ by
      have h := hratio hxy
      rw [mul_comm (g₁ _) (g₂ _), mul_comm (g₁ _) (g₂ _)]
      exact h

end MedianAndMonotoneRatio

end Papers.arxiv_2209_10803

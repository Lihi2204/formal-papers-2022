module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2205_05210.Defs

/-!
# Carleson Measures on $[0, 1)$, Moments, and Hilbert-Type Matrix Operators

Definitions and APIs for Carleson measures on `[0, 1)`, power moments, weighted interval
measures, and Hilbert-type matrix operators between weighted Fock spaces in Jianjun Jin, Shuan
Tang, and Xiaogao Feng, *Hilbert-type operators acting between weighted Fock spaces*
(`arXiv:2205.05210v1`, *Complex Anal. Oper. Theory* **16**, 103 (2022)).

## Main declarations

* `Papers.«arxiv-2205.05210».unitHalfOpenTail`,
  `Papers.«arxiv-2205.05210».IsUnitIntervalCarleson`,
  `Papers.«arxiv-2205.05210».IsVanishingUnitIntervalCarleson`,
  `Papers.«arxiv-2205.05210».carlesonMoment`,
  `Papers.«arxiv-2205.05210».weightedIntervalMeasure`,
  `Papers.«arxiv-2205.05210».weightedCarlesonMoment`
* `Papers.«arxiv-2205.05210».IsBoundedWeightedFockMatrixOp`,
  `Papers.«arxiv-2205.05210».IsCompactWeightedFockMatrixOp`,
  `Papers.«arxiv-2205.05210».mkWeightedFockMatrixCLM`
* `Papers.«arxiv-2205.05210».IsBoundedHilbertTypeOp`,
  `Papers.«arxiv-2205.05210».IsBoundedMeasureHilbertOp`,
  `Papers.«arxiv-2205.05210».IsCompactMeasureHilbertOp`,
  `Papers.«arxiv-2205.05210».IsBoundedCheckHilbertOp`,
  `Papers.«arxiv-2205.05210».IsBoundedWeightedMeasureHilbertOp`,
  `Papers.«arxiv-2205.05210».IsCompactWeightedMeasureHilbertOp`

## Source correspondence

From `main.tex`: Section 1 (pp. 3--4: `IsBoundedHilbertTypeOp`,
`carlesonMoment` (`\label{mu}`), `IsUnitIntervalCarleson`, `IsVanishingUnitIntervalCarleson`,
`IsBoundedMeasureHilbertOp`, `IsCompactMeasureHilbertOp`), Section 2 (p. 5: `checkHilbertKernel`,
`IsBoundedCheckHilbertOp`), and Section 6 (p. 10: `weightedIntervalMeasure`,
`weightedCarlesonMoment`, `IsBoundedWeightedMeasureHilbertOp`,
`IsCompactWeightedMeasureHilbertOp`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Carleson Measures on $[0, 1)$ and Moments -/

/-- The Carleson tail subinterval $[t, 1) \subseteq [0, 1)$ inside `Set.Ico (0 : ℝ) 1`. -/
def unitHalfOpenTail (t : ℝ) : Set (Set.Ico (0 : ℝ) 1) := {x : Set.Ico (0 : ℝ) 1 | t ≤ (x : ℝ)}

theorem unitHalfOpenTail_def (t : ℝ) :
    unitHalfOpenTail t = {x : Set.Ico (0 : ℝ) 1 | t ≤ (x : ℝ)} := by rfl

@[simp, grind =] theorem mem_unitHalfOpenTail_iff {t : ℝ} {x : Set.Ico (0 : ℝ) 1} :
    x ∈ unitHalfOpenTail t ↔ t ≤ (x : ℝ) := by rw [unitHalfOpenTail_def]; rfl

theorem measurableSet_unitHalfOpenTail (t : ℝ) : MeasurableSet (unitHalfOpenTail t) := by
  rw [unitHalfOpenTail_def]; exact measurable_subtype_coe measurableSet_Ici

@[simp] theorem unitHalfOpenTail_zero : unitHalfOpenTail 0 = Set.univ := by ext x; simp [x.2.1]

theorem unitHalfOpenTail_antitone : Antitone unitHalfOpenTail := fun _ _ h x hx ↦ by
  rw [mem_unitHalfOpenTail_iff] at hx ⊢; exact le_trans h hx

/-- A positive Borel measure `μ` on `[0, 1)` is an `s`-Carleson measure if there exists `C₁ > 0`
such that `μ([t, 1)) ≤ C₁ (1 - t)^s` for every `t ∈ [0, 1)`. -/
def IsUnitIntervalCarleson (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) : Prop :=
  ∃ C₁ > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1, μ (unitHalfOpenTail t) ≤ ENNReal.ofReal (C₁ * (1 - t) ^ s)

@[grind =] theorem isUnitIntervalCarleson_iff (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    IsUnitIntervalCarleson s μ ↔ ∃ C₁ > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      μ (unitHalfOpenTail t) ≤ ENNReal.ofReal (C₁ * (1 - t) ^ s) := by rfl

theorem IsUnitIntervalCarleson.isFiniteMeasure {s : ℝ} {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (h : IsUnitIntervalCarleson s μ) : IsFiniteMeasure μ := by
  rcases h with ⟨C₁, _, hC₁⟩
  refine ⟨lt_of_le_of_lt (b := ENNReal.ofReal (C₁ * (1 - 0) ^ s)) ?_ ENNReal.ofReal_lt_top⟩
  rw [← unitHalfOpenTail_zero]; exact hC₁ 0 ⟨le_rfl, zero_lt_one⟩

theorem isUnitIntervalCarleson_iff_measureReal {s : ℝ} (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] :
    IsUnitIntervalCarleson s μ ↔
      ∃ C₁ > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1, μ.real (unitHalfOpenTail t) ≤ C₁ * (1 - t) ^ s := by
  rw [isUnitIntervalCarleson_iff]
  refine ⟨fun ⟨C₁, hC₁_pos, hC₁⟩ ↦ ⟨C₁, hC₁_pos, fun t ht ↦ ?_⟩, fun ⟨C₁, hC₁_pos, hC₁⟩ ↦ ⟨C₁,
    hC₁_pos, fun t ht ↦ ?_⟩⟩
  · have hpos : 0 < C₁ * (1 - t) ^ s := mul_pos hC₁_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) s)
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC₁ t ht)).trans_eq (ENNReal.toReal_ofReal
      hpos.le)
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal (hC₁ t ht)

/-- Vanishing `s`-Carleson measure condition on `[0, 1)`: `IsUnitIntervalCarleson s μ` and `lim_{t →
1⁻} μ([t, 1)) / (1 - t)^s = 0`. -/
def IsVanishingUnitIntervalCarleson (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) : Prop :=
  IsUnitIntervalCarleson s μ ∧
    Tendsto (fun t : ℝ ↦ μ.real (unitHalfOpenTail t) / (1 - t) ^ s) (𝓝[<] (1 : ℝ)) (𝓝 0)

@[grind =] theorem isVanishingUnitIntervalCarleson_iff (s : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    IsVanishingUnitIntervalCarleson s μ ↔ IsUnitIntervalCarleson s μ ∧
      Tendsto (fun t : ℝ ↦ μ.real (unitHalfOpenTail t) / (1 - t) ^ s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rfl

theorem IsVanishingUnitIntervalCarleson.isUnitIntervalCarleson {s : ℝ}
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (h : IsVanishingUnitIntervalCarleson s μ) :
    IsUnitIntervalCarleson s μ := h.1

theorem IsVanishingUnitIntervalCarleson.isFiniteMeasure {s : ℝ}
    {μ : Measure (Set.Ico (0 : ℝ) 1)} (h : IsVanishingUnitIntervalCarleson s μ) :
    IsFiniteMeasure μ := h.1.isFiniteMeasure

/-- The `n`-th moment $\mu[n] = \int_{[0, 1)} t^n\,\mathrm{d}\mu(t)$ of `μ` on `[0, 1)`. -/
def carlesonMoment (μ : Measure (Set.Ico (0 : ℝ) 1)) (n : ℕ) : ℝ :=
  ∫ x : Set.Ico (0 : ℝ) 1, (x : ℝ) ^ n ∂μ

theorem carlesonMoment_def (μ : Measure (Set.Ico (0 : ℝ) 1)) (n : ℕ) :
    carlesonMoment μ n = ∫ x : Set.Ico (0 : ℝ) 1, (x : ℝ) ^ n ∂μ := by rfl

private lemma integrable_pow_unitInterval (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (n : ℕ) : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ (x : ℝ) ^ n) μ :=
  Integrable.of_bound (continuous_subtype_val.pow n).aestronglyMeasurable 1 <|
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg x.2.1 n)]; exact pow_le_one₀ x.2.1 x.2.2.le

theorem carlesonMoment_nonneg (μ : Measure (Set.Ico (0 : ℝ) 1)) (n : ℕ) :
    0 ≤ carlesonMoment μ n := by
  rw [carlesonMoment_def]; exact integral_nonneg fun x ↦ pow_nonneg x.2.1 n

theorem carlesonMoment_anti (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    Antitone (carlesonMoment μ) := fun m n hmn ↦ by
  rw [carlesonMoment_def, carlesonMoment_def]
  exact integral_mono (integrable_pow_unitInterval μ n) (integrable_pow_unitInterval μ m)
    fun x ↦ pow_le_pow_of_le_one x.2.1 x.2.2.le hmn

@[simp] theorem carlesonMoment_zero (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    carlesonMoment μ 0 = μ.real Set.univ := by simp [carlesonMoment_def]

/-- The weighted measure $\mathrm{d}\mu_\lambda(t) = (1 - t)^{\lambda - 1}\,\mathrm{d}\mu(t)$ on
`[0, 1)` (Section 6). -/
def weightedIntervalMeasure (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    Measure (Set.Ico (0 : ℝ) 1) :=
  μ.withDensity (fun x : Set.Ico (0 : ℝ) 1 ↦ ENNReal.ofReal ((1 - (x : ℝ)) ^ (lam - 1)))

theorem weightedIntervalMeasure_def (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    weightedIntervalMeasure lam μ =
      μ.withDensity (fun x : Set.Ico (0 : ℝ) 1 ↦ ENNReal.ofReal ((1 - (x : ℝ)) ^ (lam - 1))) := by
  rfl

/-- The weighted moment $\mu_\lambda[m] = \int_{[0, 1)} t^m (1 - t)^{\lambda - 1}\,\mathrm{d}\mu(t)$
on `[0, 1)`. -/
def weightedCarlesonMoment (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) (m : ℕ) : ℝ :=
  ∫ x : Set.Ico (0 : ℝ) 1, (x : ℝ) ^ m * (1 - (x : ℝ)) ^ (lam - 1) ∂μ

theorem weightedCarlesonMoment_def (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) (m : ℕ) :
    weightedCarlesonMoment lam μ m =
      ∫ x : Set.Ico (0 : ℝ) 1, (x : ℝ) ^ m * (1 - (x : ℝ)) ^ (lam - 1) ∂μ := by rfl

theorem weightedCarlesonMoment_eq_carlesonMoment (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1))
    (m : ℕ) :
    weightedCarlesonMoment lam μ m = carlesonMoment (weightedIntervalMeasure lam μ) m := by
  have hm : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ ENNReal.ofReal ((1 - (x : ℝ)) ^ (lam - 1))) :=
    by fun_prop
  rw [carlesonMoment_def, weightedIntervalMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), weightedCarlesonMoment_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_pos.mpr x.2.2).le _), smul_eq_mul, mul_comm]

/-! ### 2. Hilbert-Type Operators Between Weighted Fock Spaces -/

/-- Formal `n`-th coefficient $\sum_{k=0}^\infty \frac{a_k(f)}{k + n + 1}$ of the classical Hilbert
operator $\mathbf{H}$. -/
def classicalHilbertCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ, entireTaylorCoeff f k / ((k : ℂ) + (n : ℂ) + 1)

theorem classicalHilbertCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    classicalHilbertCoeff f n = ∑' k : ℕ, entireTaylorCoeff f k / ((k : ℂ) + (n : ℂ) + 1) := by rfl

/-- Formal power-series action $\mathbf{H}(f)(z) = \sum_{n=0}^\infty \left(\sum_{k=0}^\infty
\frac{a_k(f)}{k + n + 1}\right) z^n$ of the classical Hilbert operator. -/
def classicalHilbertSeries (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, classicalHilbertCoeff f n * z ^ n

theorem classicalHilbertSeries_def (f : ℂ → ℂ) (z : ℂ) :
    classicalHilbertSeries f z = ∑' n : ℕ, classicalHilbertCoeff f n * z ^ n := by rfl

/-- Kernel $((k + n)^\lambda + 1)^{-1}$ of the Hilbert-type operator $\mathbf{H}_\lambda$. -/
def hilbertTypeKernel (lam : ℝ) (n k : ℕ) : ℝ := (((k : ℝ) + (n : ℝ)) ^ lam + 1)⁻¹

@[simp, grind =] theorem hilbertTypeKernel_apply (lam : ℝ) (n k : ℕ) :
    hilbertTypeKernel lam n k = (((k : ℝ) + (n : ℝ)) ^ lam + 1)⁻¹ := by rfl

/-- Moment kernel $\mu[k + n]$ of the generalized Hilbert operator $\mathbf{H}_\mu$. -/
def measureHilbertKernel (μ : Measure (Set.Ico (0 : ℝ) 1)) (n k : ℕ) : ℝ :=
  carlesonMoment μ (k + n)

@[simp, grind =] theorem measureHilbertKernel_apply (μ : Measure (Set.Ico (0 : ℝ) 1)) (n k : ℕ) :
    measureHilbertKernel μ n k = carlesonMoment μ (k + n) := by rfl

/-- Shifted model kernel $(k + n + 2\theta)^{-(1 + (\beta - \alpha)/2)}$ of
$\check{\mathbf{H}}_\theta$. -/
def checkHilbertKernel (θ α β : ℝ) (n k : ℕ) : ℝ :=
  (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹

@[simp, grind =] theorem checkHilbertKernel_apply (θ α β : ℝ) (n k : ℕ) :
    checkHilbertKernel θ α β n k = (((k : ℝ) + (n : ℝ) + 2 * θ) ^ (1 + (β - α) / 2))⁻¹ := by rfl

/-- Weighted moment kernel $\mu_\lambda[k + n]$ of $\mathbf{H}_{\mu, \lambda}$ (Section 6). -/
def weightedMeasureHilbertKernel (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) (n k : ℕ) : ℝ :=
  weightedCarlesonMoment lam μ (k + n)

@[simp, grind =] theorem weightedMeasureHilbertKernel_apply (lam : ℝ)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) (n k : ℕ) :
    weightedMeasureHilbertKernel lam μ n k = weightedCarlesonMoment lam μ (k + n) := by rfl

theorem weightedMeasureHilbertKernel_eq_measureHilbertKernel (lam : ℝ)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) :
    weightedMeasureHilbertKernel lam μ = measureHilbertKernel (weightedIntervalMeasure lam μ) := by
  ext n k; simp [weightedCarlesonMoment_eq_carlesonMoment]

/-- Formal `n`-th Taylor coefficient $\frac{1}{\sqrt{n!}} \sum_{k=0}^\infty K(n, k)\, a_k(f)\,
\sqrt{k!}$ of a Fock matrix operator. -/
def fockMatrixOpCoeff (K : ℕ → ℕ → ℝ) (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ, (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k *
    ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)

theorem fockMatrixOpCoeff_def (K : ℕ → ℕ → ℝ) (f : ℂ → ℂ) (n : ℕ) :
    fockMatrixOpCoeff K f n = ∑' k : ℕ, (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- Formal power-series action $\sum_{n=0}^\infty (\text{fockMatrixOpCoeff } K\,f\,n)\,z^n$. -/
def fockMatrixOpSeries (K : ℕ → ℕ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, fockMatrixOpCoeff K f n * z ^ n

theorem fockMatrixOpSeries_def (K : ℕ → ℕ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    fockMatrixOpSeries K f z = ∑' n : ℕ, fockMatrixOpCoeff K f n * z ^ n := by rfl

/-- Formal series action of $\mathbf{H}_\lambda$. -/
def hilbertTypeOpSeries (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fockMatrixOpSeries (hilbertTypeKernel lam) f z

@[simp, grind =] theorem hilbertTypeOpSeries_apply (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    hilbertTypeOpSeries lam f z = fockMatrixOpSeries (hilbertTypeKernel lam) f z := by rfl

/-- Formal series action of $\mathbf{H}_\mu$. -/
def measureHilbertOpSeries (μ : Measure (Set.Ico (0 : ℝ) 1)) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fockMatrixOpSeries (measureHilbertKernel μ) f z

@[simp, grind =] theorem measureHilbertOpSeries_apply (μ : Measure (Set.Ico (0 : ℝ) 1)) (f : ℂ → ℂ)
    (z : ℂ) :
    measureHilbertOpSeries μ f z = fockMatrixOpSeries (measureHilbertKernel μ) f z := by rfl

/-- Formal series action of $\check{\mathbf{H}}_\theta$. -/
def checkHilbertOpSeries (θ α β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fockMatrixOpSeries (checkHilbertKernel θ α β) f z

@[simp, grind =] theorem checkHilbertOpSeries_apply (θ α β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    checkHilbertOpSeries θ α β f z = fockMatrixOpSeries (checkHilbertKernel θ α β) f z := by rfl

/-- Formal series action of $\mathbf{H}_{\mu, \lambda}$. -/
def weightedMeasureHilbertOpSeries (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  fockMatrixOpSeries (weightedMeasureHilbertKernel lam μ) f z

@[simp, grind =] theorem weightedMeasureHilbertOpSeries_apply (lam : ℝ)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) (f : ℂ → ℂ) (z : ℂ) :
    weightedMeasureHilbertOpSeries lam μ f z =
      fockMatrixOpSeries (weightedMeasureHilbertKernel lam μ) f z := by rfl

/-- Boundedness of the Fock matrix operator with kernel `K` from `WeightedFockSpace θ α` to
`WeightedFockSpace θ β`, requiring `HasSum` convergence of every coordinate row. -/
def IsBoundedWeightedFockMatrixOp (K : ℕ → ℕ → ℝ) (θ α β : ℝ) : Prop :=
  ∃ T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β, ∀ f : WeightedFockSpace θ α, ∀ n : ℕ,
    HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
      entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) (entireTaylorCoeff (T f) n)

@[grind =] theorem isBoundedWeightedFockMatrixOp_iff (K : ℕ → ℕ → ℝ) (θ α β : ℝ) :
    IsBoundedWeightedFockMatrixOp K θ α β ↔
      ∃ T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β, ∀ f : WeightedFockSpace θ α, ∀ n : ℕ,
        HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
          entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
          (entireTaylorCoeff (T f) n) := by rfl

/-- Compactness of the Fock matrix operator with kernel `K` from `WeightedFockSpace θ α` to
`WeightedFockSpace θ β`. -/
def IsCompactWeightedFockMatrixOp (K : ℕ → ℕ → ℝ) (θ α β : ℝ) : Prop :=
  ∃ T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β, IsCompactOperator T ∧
    ∀ f : WeightedFockSpace θ α, ∀ n : ℕ, HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ :
      ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (entireTaylorCoeff (T f) n)

@[grind =] theorem isCompactWeightedFockMatrixOp_iff (K : ℕ → ℕ → ℝ) (θ α β : ℝ) :
    IsCompactWeightedFockMatrixOp K θ α β ↔
      ∃ T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β, IsCompactOperator T ∧
        ∀ f : WeightedFockSpace θ α, ∀ n : ℕ, HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial :
          ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) :
          ℝ) : ℂ)) (entireTaylorCoeff (T f) n) := by rfl

theorem weightedFockMatrixOp_unique {K : ℕ → ℕ → ℝ} {θ α β : ℝ}
    {T₁ T₂ : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β}
    (h₁ : ∀ f : WeightedFockSpace θ α, ∀ n : ℕ, HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial :
      ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) :
      ℂ)) (entireTaylorCoeff (T₁ f) n))
    (h₂ : ∀ f : WeightedFockSpace θ α, ∀ n : ℕ, HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial :
      ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) :
      ℂ)) (entireTaylorCoeff (T₂ f) n)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun f ↦ WeightedFockSpace.eq_of_entireTaylorCoeff_eq fun n ↦
    (h₁ f n).unique (h₂ f n)

theorem IsCompactWeightedFockMatrixOp.isBoundedWeightedFockMatrixOp {K : ℕ → ℕ → ℝ} {θ α β : ℝ}
    (h : IsCompactWeightedFockMatrixOp K θ α β) : IsBoundedWeightedFockMatrixOp K θ α β := by
  rw [isCompactWeightedFockMatrixOp_iff] at h; rw [isBoundedWeightedFockMatrixOp_iff]
  exact let ⟨T, _, hT⟩ := h; ⟨T, hT⟩

section MatrixOpCharacterization
variable {K : ℕ → ℕ → ℝ} {θ α β : ℝ} {T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β}
  (hT : ∀ f : WeightedFockSpace θ α, ∀ n : ℕ, HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial :
    ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) :
    ℂ)) (entireTaylorCoeff (T f) n))
include hT

theorem apply_eq_fockMatrixOpSeries (f : WeightedFockSpace θ α) (z : ℂ) :
    T f z = fockMatrixOpSeries K f z := by
  rw [← (hasSum_entireTaylorCoeff_mul_pow (T f).differentiable z).tsum_eq, fockMatrixOpSeries_def]
  exact tsum_congr fun n ↦ by rw [← (hT f n).tsum_eq, fockMatrixOpCoeff_def]

theorem isCompactWeightedFockMatrixOp_iff_of_operator :
    IsCompactWeightedFockMatrixOp K θ α β ↔ IsCompactOperator T := by
  rw [isCompactWeightedFockMatrixOp_iff]
  exact ⟨fun ⟨_, hcomp, hT'⟩ ↦ weightedFockMatrixOp_unique hT' hT ▸ hcomp,
    fun hcomp ↦ ⟨T, hcomp, hT⟩⟩
end MatrixOpCharacterization

section MkMatrixCLM
variable {K : ℕ → ℕ → ℝ} {θ α β C : ℝ} (hθ : 0 < θ)
  (hrow : ∀ (f : WeightedFockSpace θ α) (n : ℕ), Summable (fun k : ℕ ↦ (((Real.sqrt (n.factorial :
    ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) :
    ℂ)))
  (hcol : ∀ f : WeightedFockSpace θ α, Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ β *
    ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ)))
  (hC : 0 ≤ C)
  (hbound : ∀ f : WeightedFockSpace θ α, (∑' n : ℕ, ((n : ℝ) + θ) ^ β *
    ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ)) ≤ C ^ 2 * ‖f‖ ^ 2)

/-- Construct the bounded linear operator `WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β` (`0 <
θ`) realizing `K` from row summability, weighted output summability, and a uniform norm bound. -/
def mkWeightedFockMatrixCLM : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WeightedFockSpace.ofCoeff hθ (fockMatrixOpCoeff K f) (hcol f)
      map_add' := fun f g ↦ WeightedFockSpace.eq_of_entireTaylorCoeff_eq fun n ↦ by
        rw [WeightedFockSpace.entireTaylorCoeff_coe_add,
          WeightedFockSpace.entireTaylorCoeff_ofCoeff, WeightedFockSpace.entireTaylorCoeff_ofCoeff,
          WeightedFockSpace.entireTaylorCoeff_ofCoeff, fockMatrixOpCoeff_def, fockMatrixOpCoeff_def,
          fockMatrixOpCoeff_def, ← (hrow f n).tsum_add (hrow g n)]
        exact tsum_congr fun k ↦ by rw [WeightedFockSpace.entireTaylorCoeff_coe_add]; ring
      map_smul' := fun c f ↦ WeightedFockSpace.eq_of_entireTaylorCoeff_eq fun n ↦ by
        rw [RingHom.id_apply, WeightedFockSpace.entireTaylorCoeff_coe_smul,
          WeightedFockSpace.entireTaylorCoeff_ofCoeff, WeightedFockSpace.entireTaylorCoeff_ofCoeff,
          fockMatrixOpCoeff_def, fockMatrixOpCoeff_def, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by rw [WeightedFockSpace.entireTaylorCoeff_coe_smul]; ring }
    C fun f ↦ by
      have hsq : ‖WeightedFockSpace.ofCoeff hθ (fockMatrixOpCoeff K f) (hcol f)‖ ^ 2 ≤ (C * ‖f‖) ^ 2
        := by
        rw [WeightedFockSpace.norm_ofCoeff_sq hθ, mul_pow]; exact hbound f
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC (norm_nonneg f))]
      exact Real.sqrt_le_sqrt hsq

@[simp] theorem mkWeightedFockMatrixCLM_apply (f : WeightedFockSpace θ α) :
    mkWeightedFockMatrixCLM hθ hrow hcol hC hbound f =
      WeightedFockSpace.ofCoeff hθ (fockMatrixOpCoeff K f) (hcol f) := by rfl

theorem hasSum_mkWeightedFockMatrixCLM (f : WeightedFockSpace θ α) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
      entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (entireTaylorCoeff (mkWeightedFockMatrixCLM hθ hrow hcol hC hbound f) n) := by
  rw [mkWeightedFockMatrixCLM_apply, WeightedFockSpace.entireTaylorCoeff_ofCoeff,
    fockMatrixOpCoeff_def]
  exact (hrow f n).hasSum
end MkMatrixCLM

theorem isBoundedWeightedFockMatrixOp_iff_norm_bound {K : ℕ → ℕ → ℝ} {θ α β : ℝ} (hθ : 0 < θ) :
    IsBoundedWeightedFockMatrixOp K θ α β ↔
      (∀ (f : WeightedFockSpace θ α) (n : ℕ), Summable (fun k : ℕ ↦ (((Real.sqrt (n.factorial :
        ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) :
        ℝ) : ℂ))) ∧
      (∀ f : WeightedFockSpace θ α, Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ β *
        ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ))) ∧
      ∃ C ≥ (0 : ℝ), ∀ f : WeightedFockSpace θ α, (∑' n : ℕ, ((n : ℝ) + θ) ^ β *
        ‖fockMatrixOpCoeff K f n‖ ^ 2 * (n.factorial : ℝ)) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  rw [isBoundedWeightedFockMatrixOp_iff]
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun ⟨hrow, hcol, C, hC, hbound⟩ ↦
    ⟨mkWeightedFockMatrixCLM hθ hrow hcol hC hbound,
      hasSum_mkWeightedFockMatrixCLM hθ hrow hcol hC hbound⟩⟩
  have hcoeff : ∀ (f : WeightedFockSpace θ α) (n : ℕ),
      fockMatrixOpCoeff K f n = entireTaylorCoeff (T f) n :=
    fun f n ↦ by rw [fockMatrixOpCoeff_def, (hT f n).tsum_eq]
  refine ⟨fun f n ↦ (hT f n).summable, fun f ↦ ?_, ‖T‖, norm_nonneg T, fun f ↦ ?_⟩
  · simpa [hcoeff f] using (T f).summable_norm_sq hθ
  · simp_rw [hcoeff f, ← (T f).norm_sq_eq_tsum hθ, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2

/-- Boundedness of $\mathbf{H}_\lambda : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta,
\beta}$. -/
def IsBoundedHilbertTypeOp (lam θ α β : ℝ) : Prop :=
  IsBoundedWeightedFockMatrixOp (hilbertTypeKernel lam) θ α β

@[simp, grind =] theorem isBoundedHilbertTypeOp_iff (lam θ α β : ℝ) :
    IsBoundedHilbertTypeOp lam θ α β ↔
      IsBoundedWeightedFockMatrixOp (hilbertTypeKernel lam) θ α β := by rfl

/-- Boundedness of $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta,
\beta}$. -/
def IsBoundedMeasureHilbertOp (μ : Measure (Set.Ico (0 : ℝ) 1)) (θ α β : ℝ) : Prop :=
  IsBoundedWeightedFockMatrixOp (measureHilbertKernel μ) θ α β

@[simp, grind =] theorem isBoundedMeasureHilbertOp_iff (μ : Measure (Set.Ico (0 : ℝ) 1))
    (θ α β : ℝ) :
    IsBoundedMeasureHilbertOp μ θ α β ↔
      IsBoundedWeightedFockMatrixOp (measureHilbertKernel μ) θ α β := by rfl

/-- Compactness of $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta,
\beta}$. -/
def IsCompactMeasureHilbertOp (μ : Measure (Set.Ico (0 : ℝ) 1)) (θ α β : ℝ) : Prop :=
  IsCompactWeightedFockMatrixOp (measureHilbertKernel μ) θ α β

@[simp, grind =] theorem isCompactMeasureHilbertOp_iff (μ : Measure (Set.Ico (0 : ℝ) 1))
    (θ α β : ℝ) :
    IsCompactMeasureHilbertOp μ θ α β ↔
      IsCompactWeightedFockMatrixOp (measureHilbertKernel μ) θ α β := by rfl

/-- Boundedness of $\check{\mathbf{H}}_\theta : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$. -/
def IsBoundedCheckHilbertOp (θ α β : ℝ) : Prop :=
  IsBoundedWeightedFockMatrixOp (checkHilbertKernel θ α β) θ α β

@[simp, grind =] theorem isBoundedCheckHilbertOp_iff (θ α β : ℝ) :
    IsBoundedCheckHilbertOp θ α β ↔
      IsBoundedWeightedFockMatrixOp (checkHilbertKernel θ α β) θ α β := by rfl

/-- Boundedness of $\mathbf{H}_{\mu, \lambda} : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$. -/
def IsBoundedWeightedMeasureHilbertOp (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) (θ α β : ℝ) :
    Prop :=
  IsBoundedWeightedFockMatrixOp (weightedMeasureHilbertKernel lam μ) θ α β

@[simp, grind =] theorem isBoundedWeightedMeasureHilbertOp_iff (lam : ℝ)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) (θ α β : ℝ) :
    IsBoundedWeightedMeasureHilbertOp lam μ θ α β ↔
      IsBoundedWeightedFockMatrixOp (weightedMeasureHilbertKernel lam μ) θ α β := by rfl

/-- Compactness of $\mathbf{H}_{\mu, \lambda} : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$. -/
def IsCompactWeightedMeasureHilbertOp (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1)) (θ α β : ℝ) :
    Prop :=
  IsCompactWeightedFockMatrixOp (weightedMeasureHilbertKernel lam μ) θ α β

@[simp, grind =] theorem isCompactWeightedMeasureHilbertOp_iff (lam : ℝ)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) (θ α β : ℝ) :
    IsCompactWeightedMeasureHilbertOp lam μ θ α β ↔
      IsCompactWeightedFockMatrixOp (weightedMeasureHilbertKernel lam μ) θ α β := by rfl

theorem isBoundedWeightedMeasureHilbertOp_iff_measure (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1))
    (θ α β : ℝ) :
    IsBoundedWeightedMeasureHilbertOp lam μ θ α β ↔
      IsBoundedMeasureHilbertOp (weightedIntervalMeasure lam μ) θ α β := by
  simp [weightedMeasureHilbertKernel_eq_measureHilbertKernel]

theorem isCompactWeightedMeasureHilbertOp_iff_measure (lam : ℝ) (μ : Measure (Set.Ico (0 : ℝ) 1))
    (θ α β : ℝ) :
    IsCompactWeightedMeasureHilbertOp lam μ θ α β ↔
      IsCompactMeasureHilbertOp (weightedIntervalMeasure lam μ) θ α β := by
  simp [weightedMeasureHilbertKernel_eq_measureHilbertKernel]

end Papers.arxiv_2205_05210

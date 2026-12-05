module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegral
public import PaperLib.Probability.Cdf.Basic

/-!
# Core Definitions for Expected Shortfall Estimation

This module gathers the core paper definitions across Sections 2–5 of Jurečková, Kalina, and
Večeř (`arXiv:2212.12419v1`) together with their definitional unfolding APIs and structural
bridges to shared `PaperLib` carriers:

* **Section 2**: `IsPseudoCapacity` (equation (2.1) `\label{capacity}`, bridged to
  `MeasureTheory.IsSubmodularCapacity`), `choquetExpectation` (equation (2.2) `\label{choquet}`,
  bridged to `MeasureTheory.choquetIntegral`), `choquetDistortedLoss` (equation (2.3)
  `\label{choquet1}`), and `shortfallDistortion` (equation (2.4) `\label{choquet3}`).
* **Section 4**: `measurementErrorCdf`, `measurementErrorDensity` (equation (2.6) `\label{3}` and
  Lemma 4.1), `approxDensity` (equation (4.6) `\label{34}`), `approxCdf` (equation (4.11)
  `\label{4a}`), `approxDensityFamily`, `approxCdfFamily`, and `upperCdfEnvelope` (equation (4.8)
  `\label{32}`).
* **Section 5**: `huberStrassenCapacity` (equation (5.3) `\label{huber}`), `paretoThreshold`
  (equation (5.5) `\label{Pareto1}`), `paretoTailCdf` (equation (5.4) `\label{Pareto}`),
  `splicedParetoCdf` (equation (5.7) `\label{contam}`), and `huberParetoCdf` (equation (5.9)
  `\label{contam2}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2212_12419

/-! ### Section 2: Pseudo-capacities, Choquet expectation, and distortion functions -/

section PseudoCapacity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Pseudo-capacity** (equation (2.1) `\label{capacity}`): a set function `w : Set Ω → ℝ`
satisfying:
* `(a)` boundary normalization `w ∅ = 0` and `w Set.univ = 1`;
* `(b)` monotonicity `A ⊆ B → w A ≤ w B` on measurable events;
* `(c)` upward continuity `Aₙ ↑ A → w(Aₙ) ↑ w(A)` along monotone sequences of measurable sets;
* `(d)` downward continuity `Aₙ ↓ A ≠ ∅ → w(Aₙ) ↓ w(A)` along antitone sequences of measurable
  sets with nonempty intersection;
* `(e)` 2-alternating / submodularity `w(A ∪ B) + w(A ∩ B) ≤ w(A) + w(B)` on measurable events. -/
structure IsPseudoCapacity (w : Set Ω → ℝ) : Prop where
  /-- Normalization at the empty set: `w ∅ = 0`. -/
  map_empty : w ∅ = 0
  /-- Normalization at the sample space: `w Set.univ = 1`. -/
  map_univ : w Set.univ = 1
  /-- Monotonicity on measurable sets. -/
  mono : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → w A ≤ w B
  /-- Upward continuity along monotone sequences of measurable sets. -/
  tendsto_iUnion : ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
    Tendsto (fun n ↦ w (A n)) atTop (𝓝 (w (⋃ n, A n)))
  /-- Downward continuity along antitone sequences of measurable sets with nonempty
  intersection. -/
  tendsto_iInter_of_nonempty : ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Antitone A →
    (⋂ n, A n).Nonempty → Tendsto (fun n ↦ w (A n)) atTop (𝓝 (w (⋂ n, A n)))
  /-- Submodularity (2-alternating property) on measurable sets. -/
  union_add_inter_le : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B →
    w (A ∪ B) + w (A ∩ B) ≤ w A + w B

/-- Equivalence characterization of `IsPseudoCapacity` (equation (2.1) `\label{capacity}`). -/
theorem isPseudoCapacity_iff {w : Set Ω → ℝ} :
    IsPseudoCapacity w ↔
      w ∅ = 0 ∧ w Set.univ = 1 ∧
      (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → w A ≤ w B) ∧
      (∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
        Tendsto (fun n ↦ w (A n)) atTop (𝓝 (w (⋃ n, A n)))) ∧
      (∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Antitone A →
        (⋂ n, A n).Nonempty → Tendsto (fun n ↦ w (A n)) atTop (𝓝 (w (⋂ n, A n)))) ∧
      (∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B →
        w (A ∪ B) + w (A ∩ B) ≤ w A + w B) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every pseudo-capacity induces a `MeasureTheory.IsSubmodularCapacity`. -/
theorem IsPseudoCapacity.isSubmodularCapacity {w : Set Ω → ℝ} (hw : IsPseudoCapacity w) :
    IsSubmodularCapacity w :=
  ⟨⟨hw.map_empty, hw.mono⟩, hw.union_add_inter_le⟩

/-- Every pseudo-capacity takes values in `[0, 1]` on measurable events. -/
theorem IsPseudoCapacity.mem_Icc {w : Set Ω → ℝ} (hw : IsPseudoCapacity w) {A : Set Ω}
    (hA : MeasurableSet A) : w A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hw.map_empty ▸ hw.mono MeasurableSet.empty hA (empty_subset A),
    hw.map_univ ▸ hw.mono hA MeasurableSet.univ (subset_univ A)⟩

/-- Every probability measure `P` defines a pseudo-capacity `A ↦ P.real A`. -/
theorem isPseudoCapacity_measureReal (P : Measure Ω) [IsProbabilityMeasure P] :
    IsPseudoCapacity P.real where
  map_empty := measureReal_empty
  map_univ := probReal_univ
  mono _ _ _ _ hAB := measureReal_mono hAB (measure_ne_top P _)
  tendsto_iUnion A _ hmono := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop hmono)
  tendsto_iInter_of_nonempty A hA hanti _ := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hA n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top P _⟩)
  union_add_inter_le _ _ _ hB :=
    (measureReal_union_add_inter hB (measure_ne_top P _) (measure_ne_top P _)).le

/-- Positive non-vacuity witness for `IsPseudoCapacity` on `ℝ`, realized by `Measure.dirac 0`. -/
theorem exists_isPseudoCapacity_real : ∃ w : Set ℝ → ℝ, IsPseudoCapacity w :=
  ⟨(Measure.dirac (0 : ℝ)).real, isPseudoCapacity_measureReal (Measure.dirac (0 : ℝ))⟩

/-- Negative witness for `IsPseudoCapacity` on `ℝ`: the identically zero set function violates
`w Set.univ = 1`. -/
theorem exists_not_isPseudoCapacity_real : ∃ w : Set ℝ → ℝ, ¬ IsPseudoCapacity w :=
  ⟨fun _ ↦ 0, fun h ↦ zero_ne_one h.map_univ⟩

end PseudoCapacity

section ChoquetDefs

variable {Ω : Type*}

/-- **Choquet expectation** of a real-valued random variable `X : Ω → ℝ` with respect to a set
function `w : Set Ω → ℝ` (equation (2.2) `\label{choquet}`):
`∫ x in Ioi 0, w {ω | x ≤ X ω} + ∫ x in Iic 0, (w {ω | x ≤ X ω} - 1)`. -/
noncomputable def choquetExpectation (w : Set Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  (∫ x in Set.Ioi (0 : ℝ), w {ω | x ≤ X ω}) + ∫ x in Set.Iic (0 : ℝ), (w {ω | x ≤ X ω} - 1)

/-- Definitional unfolding of `choquetExpectation` (equation (2.2) `\label{choquet}`). -/
theorem choquetExpectation_def (w : Set Ω → ℝ) (X : Ω → ℝ) :
    choquetExpectation w X =
      (∫ x in Set.Ioi (0 : ℝ), w {ω | x ≤ X ω}) +
        ∫ x in Set.Iic (0 : ℝ), (w {ω | x ≤ X ω} - 1) := by
  rfl

/-- Bridge to `MeasureTheory.choquetIntegral`: whenever `w Set.univ = 1`, `choquetExpectation w X`
agrees identically with `MeasureTheory.choquetIntegral w X`. -/
theorem choquetExpectation_eq_choquetIntegral {w : Set Ω → ℝ} (hw : w Set.univ = 1) (X : Ω → ℝ) :
    choquetExpectation w X = choquetIntegral w X := by
  rw [choquetExpectation_def, choquetIntegral_def, hw]

/-- For a nonnegative random variable `X ≥ 0` and normalized capacity `w Set.univ = 1`, the second
term of `choquetExpectation w X` vanishes and `choquetExpectation w X` reduces to
`∫ x in Ioi 0, w {ω | x ≤ X ω}`. -/
theorem choquetExpectation_of_nonneg {w : Set Ω → ℝ} (hw : w Set.univ = 1) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) :
    choquetExpectation w X = ∫ x in Set.Ioi (0 : ℝ), w {ω | x ≤ X ω} := by
  rw [choquetExpectation_eq_choquetIntegral hw, choquetIntegral_eq_integral_of_nonneg hX]

/-- **Distorted Choquet expected loss** for a distortion function `Φ : ℝ → ℝ` and cumulative
distribution function `F : ℝ → ℝ` (equation (2.3) `\label{choquet1}`):
`∫ x in Ioi 0, Φ (1 - F x) + ∫ x in Iic 0, (Φ (1 - F x) - 1)`. -/
noncomputable def choquetDistortedLoss (Φ F : ℝ → ℝ) : ℝ :=
  (∫ x in Set.Ioi (0 : ℝ), Φ (1 - F x)) + ∫ x in Set.Iic (0 : ℝ), (Φ (1 - F x) - 1)

/-- Definitional unfolding of `choquetDistortedLoss` (equation (2.3) `\label{choquet1}`). -/
theorem choquetDistortedLoss_def (Φ F : ℝ → ℝ) :
    choquetDistortedLoss Φ F =
      (∫ x in Set.Ioi (0 : ℝ), Φ (1 - F x)) + ∫ x in Set.Iic (0 : ℝ), (Φ (1 - F x) - 1) := by
  rfl

/-- When `w {ω | x ≤ X ω} = Φ (1 - F x)` for Lebesgue-a.e. `x`, `choquetExpectation w X` coincides
with `choquetDistortedLoss Φ F` (equations (2.2)–(2.3)). -/
theorem choquetExpectation_eq_choquetDistortedLoss {w : Set Ω → ℝ} {X : Ω → ℝ} {Φ F : ℝ → ℝ}
    (h : ∀ᵐ x : ℝ, w {ω | x ≤ X ω} = Φ (1 - F x)) :
    choquetExpectation w X = choquetDistortedLoss Φ F := by
  rw [choquetExpectation_def, choquetDistortedLoss_def]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), w {ω | x ≤ X ω} = ∫ x in Set.Ioi (0 : ℝ), Φ (1 - F x) :=
    integral_congr_ae (ae_restrict_of_ae h)
  have h2 : ∫ x in Set.Iic (0 : ℝ), (w {ω | x ≤ X ω} - 1) =
      ∫ x in Set.Iic (0 : ℝ), (Φ (1 - F x) - 1) :=
    integral_congr_ae (ae_restrict_of_ae (h.mono fun _ hx ↦ congrArg (· - 1) hx))
  rw [h1, h2]

/-- When `F x = 0` for all `x ≤ 0` and `Φ 1 = 1`, `choquetDistortedLoss Φ F` reduces to
`∫ x in Ioi 0, Φ (1 - F x)`. -/
theorem choquetDistortedLoss_of_nonpos_eq_zero {Φ F : ℝ → ℝ} (hΦ1 : Φ 1 = 1)
    (hF0 : ∀ x ≤ (0 : ℝ), F x = 0) :
    choquetDistortedLoss Φ F = ∫ x in Set.Ioi (0 : ℝ), Φ (1 - F x) := by
  rw [choquetDistortedLoss_def]
  have hzero : ∫ x in Set.Iic (0 : ℝ), (Φ (1 - F x) - 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hF0 x hx, sub_zero, hΦ1, sub_self]
  rw [hzero, add_zero]

/-- **Expected Shortfall distortion function** `Φ_α` at confidence level `α` (equation (2.4)
`\label{choquet3}`): `Φ_α(t) = t / (1 - α)` on `[0, 1 - α]` and `1` on `[1 - α, 1]` (extended by
`0` for `t ≤ 0`). -/
noncomputable def shortfallDistortion (α t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 - α then t / (1 - α) else 1

/-- Definitional unfolding of `shortfallDistortion` (equation (2.4) `\label{choquet3}`). -/
theorem shortfallDistortion_def (α t : ℝ) :
    shortfallDistortion α t = if t ≤ 0 then 0 else if t < 1 - α then t / (1 - α) else 1 := by
  rfl

/-- For `t ≤ 0`, `shortfallDistortion α t = 0`. -/
theorem shortfallDistortion_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    shortfallDistortion α t = 0 := by
  rw [shortfallDistortion_def, ite_eq_left ht]

/-- At `t = 0`, `shortfallDistortion α 0 = 0`. -/
@[simp]
theorem shortfallDistortion_zero (α : ℝ) : shortfallDistortion α 0 = 0 :=
  shortfallDistortion_of_nonpos α le_rfl

/-- For `α < 1` and `t ∈ [0, 1 - α]`, `shortfallDistortion α t = t / (1 - α)`. -/
theorem shortfallDistortion_of_mem_Icc {α t : ℝ} (hα : α < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 - α) :
    shortfallDistortion α t = t / (1 - α) := by
  rw [shortfallDistortion_def]
  rcases ht0.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_right hpos.not_ge]
    rcases ht1.eq_or_lt with rfl | hlt
    · rw [ite_eq_right (lt_irrefl _), div_self (sub_pos.mpr hα).ne']
    · rw [ite_eq_left hlt]

/-- For `α < 1` and `1 - α ≤ t`, `shortfallDistortion α t = 1`. -/
theorem shortfallDistortion_of_le {α t : ℝ} (hα : α < 1) (ht : 1 - α ≤ t) :
    shortfallDistortion α t = 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rw [shortfallDistortion_def, ite_eq_right (h1α.trans_le ht).not_ge, ite_eq_right ht.not_gt]

/-- At `t = 1` with `α ∈ [0, 1)`, `shortfallDistortion α 1 = 1`. -/
@[simp]
theorem shortfallDistortion_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    shortfallDistortion α 1 = 1 :=
  shortfallDistortion_of_le hα1 (sub_le_self 1 hα0)

/-- On `[0, ∞)` with `α < 1`, `shortfallDistortion α t = min (t / (1 - α)) 1`. -/
theorem shortfallDistortion_eq_min {α t : ℝ} (hα : α < 1) (ht : 0 ≤ t) :
    shortfallDistortion α t = min (t / (1 - α)) 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rcases le_or_gt t (1 - α) with hle | hgt
  · rw [shortfallDistortion_of_mem_Icc hα ht hle, min_eq_left ((div_le_one h1α).mpr hle)]
  · rw [shortfallDistortion_of_le hα hgt.le, min_eq_right ((one_le_div h1α).mpr hgt.le)]

end ChoquetDefs

/-! ### Section 4: Additive measurement error and Taylor expansion definitions -/

section MeasurementErrorDefs

/-- **Contaminated cumulative distribution function** `F_δ(z) = ∫ v, F (z - √δ * v) ∂μV` of the
additive measurement error model `Z_δ = X + √δ V` (equation (2.6) `\label{3}` and Lemma 4.1). -/
noncomputable def measurementErrorCdf (F : ℝ → ℝ) (μV : Measure ℝ) (δ z : ℝ) : ℝ :=
  ∫ v, F (z - √δ * v) ∂μV

/-- Definitional unfolding of `measurementErrorCdf`. -/
theorem measurementErrorCdf_def (F : ℝ → ℝ) (μV : Measure ℝ) (δ z : ℝ) :
    measurementErrorCdf F μV δ z = ∫ v, F (z - √δ * v) ∂μV := by
  rfl

/-- **Contaminated density function** `f_δ(z) = ∫ v, f (z - √δ * v) ∂μV` of the additive
measurement error model `Z_δ = X + √δ V` (equation (4.2) `\label{G54a}`). -/
noncomputable def measurementErrorDensity (f : ℝ → ℝ) (μV : Measure ℝ) (δ z : ℝ) : ℝ :=
  ∫ v, f (z - √δ * v) ∂μV

/-- Definitional unfolding of `measurementErrorDensity`. -/
theorem measurementErrorDensity_def (f : ℝ → ℝ) (μV : Measure ℝ) (δ z : ℝ) :
    measurementErrorDensity f μV δ z = ∫ v, f (z - √δ * v) ∂μV := by
  rfl

/-- At zero contamination scale `δ = 0`, `measurementErrorCdf F μV 0 z` recovers the uncontaminated
cumulative distribution function `F z`. -/
@[simp]
theorem measurementErrorCdf_zero (F : ℝ → ℝ) (μV : Measure ℝ) [IsProbabilityMeasure μV] (z : ℝ) :
    measurementErrorCdf F μV 0 z = F z := by
  simp [measurementErrorCdf_def, probReal_univ]

/-- At zero contamination scale `δ = 0`, `measurementErrorDensity f μV 0 z` recovers the
uncontaminated density `f z`. -/
@[simp]
theorem measurementErrorDensity_zero (f : ℝ → ℝ) (μV : Measure ℝ) [IsProbabilityMeasure μV]
    (z : ℝ) :
    measurementErrorDensity f μV 0 z = f z := by
  simp [measurementErrorDensity_def, probReal_univ]

/-- **Fourth-order approximated contaminated density** (equation (4.6) `\label{34}`):
`f_{δ,κ}^*(z) = f₀(z) + (δ / 2) f₀''(z) + κ (δ² / 24) f₀^{(4)}(z)`. -/
noncomputable def approxDensity (f₀ : ℝ → ℝ) (δ κ z : ℝ) : ℝ :=
  f₀ z + (δ / 2) * iteratedDeriv 2 f₀ z + κ * (δ ^ 2 / 24) * iteratedDeriv 4 f₀ z

/-- Definitional unfolding of `approxDensity` (equation (4.6) `\label{34}`). -/
theorem approxDensity_def (f₀ : ℝ → ℝ) (δ κ z : ℝ) :
    approxDensity f₀ δ κ z =
      f₀ z + (δ / 2) * iteratedDeriv 2 f₀ z + κ * (δ ^ 2 / 24) * iteratedDeriv 4 f₀ z := by
  rfl

/-- At `δ = 0`, `approxDensity f₀ 0 κ z` equals `f₀ z`. -/
@[simp]
theorem approxDensity_zero_left (f₀ : ℝ → ℝ) (κ z : ℝ) :
    approxDensity f₀ 0 κ z = f₀ z := by
  simp [approxDensity_def]

/-- **Fourth-order approximated contaminated cumulative distribution function** (equations (4.1)
`\label{G54}` and (4.11) `\label{4a}`):
`F_{δ,κ}(z) = F₀(z) + (δ / 2) f₀'(z) + κ (δ² / 24) f₀^{(3)}(z)`. -/
noncomputable def approxCdf (F₀ f₀ : ℝ → ℝ) (δ κ z : ℝ) : ℝ :=
  F₀ z + (δ / 2) * deriv f₀ z + κ * (δ ^ 2 / 24) * iteratedDeriv 3 f₀ z

/-- Definitional unfolding of `approxCdf` (equations (4.1) `\label{G54}` and (4.11)
`\label{4a}`). -/
theorem approxCdf_def (F₀ f₀ : ℝ → ℝ) (δ κ z : ℝ) :
    approxCdf F₀ f₀ δ κ z =
      F₀ z + (δ / 2) * deriv f₀ z + κ * (δ ^ 2 / 24) * iteratedDeriv 3 f₀ z := by
  rfl

/-- At `δ = 0`, `approxCdf F₀ f₀ 0 κ z` equals `F₀ z`. -/
@[simp]
theorem approxCdf_zero_left (F₀ f₀ : ℝ → ℝ) (κ z : ℝ) :
    approxCdf F₀ f₀ 0 κ z = F₀ z := by
  simp [approxCdf_def]

/-- **Approximated contaminated density family** `𝓗*` (equation (4.6) `\label{34}`):
`{f_{δ,κ}^* | δ ∈ (0, Δ], κ ∈ [1, K]}` (with `δ = 0` included when `[0, Δ]` is used; see also
`approxDensityFamilyIcc`). -/
def approxDensityFamily (f₀ : ℝ → ℝ) (Δ K : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ δ ∈ Set.Ioc 0 Δ, ∃ κ ∈ Set.Icc 1 K, f = approxDensity f₀ δ κ}

/-- Definitional unfolding of `approxDensityFamily` (equation (4.6) `\label{34}`). -/
theorem approxDensityFamily_def (f₀ : ℝ → ℝ) (Δ K : ℝ) :
    approxDensityFamily f₀ Δ K =
      {f | ∃ δ ∈ Set.Ioc 0 Δ, ∃ κ ∈ Set.Icc 1 K, f = approxDensity f₀ δ κ} := by
  rfl

/-- Membership characterization for `approxDensityFamily`. -/
@[simp, grind =]
theorem mem_approxDensityFamily_iff {f₀ f : ℝ → ℝ} {Δ K : ℝ} :
    f ∈ approxDensityFamily f₀ Δ K ↔
      ∃ δ ∈ Set.Ioc 0 Δ, ∃ κ ∈ Set.Icc 1 K, f = approxDensity f₀ δ κ := by
  rfl

/-- **Approximated contaminated density family on `[0, Δ]`** (including `δ = 0`):
`{f_{δ,κ}^* | δ ∈ [0, Δ], κ ∈ [1, K]}`. -/
def approxDensityFamilyIcc (f₀ : ℝ → ℝ) (Δ K : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ δ ∈ Set.Icc 0 Δ, ∃ κ ∈ Set.Icc 1 K, f = approxDensity f₀ δ κ}

/-- Definitional unfolding of `approxDensityFamilyIcc`. -/
theorem approxDensityFamilyIcc_def (f₀ : ℝ → ℝ) (Δ K : ℝ) :
    approxDensityFamilyIcc f₀ Δ K =
      {f | ∃ δ ∈ Set.Icc 0 Δ, ∃ κ ∈ Set.Icc 1 K, f = approxDensity f₀ δ κ} := by
  rfl

/-- Membership characterization for `approxDensityFamilyIcc`. -/
@[simp, grind =]
theorem mem_approxDensityFamilyIcc_iff {f₀ f : ℝ → ℝ} {Δ K : ℝ} :
    f ∈ approxDensityFamilyIcc f₀ Δ K ↔
      ∃ δ ∈ Set.Icc 0 Δ, ∃ κ ∈ Set.Icc 1 K, f = approxDensity f₀ δ κ := by
  rfl

/-- `approxDensityFamily f₀ Δ K` is contained in `approxDensityFamilyIcc f₀ Δ K`. -/
theorem approxDensityFamily_subset_approxDensityFamilyIcc (f₀ : ℝ → ℝ) (Δ K : ℝ) :
    approxDensityFamily f₀ Δ K ⊆ approxDensityFamilyIcc f₀ Δ K := by
  rintro f ⟨δ, hδ, κ, hκ, rfl⟩
  exact ⟨δ, ⟨hδ.1.le, hδ.2⟩, κ, hκ, rfl⟩

/-- **Approximated contaminated cumulative distribution family** `𝓗` (equations (4.4) `\label{33}`
and (4.11) `\label{4a}`): `{F_{δ,κ} | δ ∈ [0, Δ], κ ∈ [1, K]}`. -/
def approxCdfFamily (F₀ f₀ : ℝ → ℝ) (Δ K : ℝ) : Set (ℝ → ℝ) :=
  {F | ∃ δ ∈ Set.Icc 0 Δ, ∃ κ ∈ Set.Icc 1 K, F = approxCdf F₀ f₀ δ κ}

/-- Definitional unfolding of `approxCdfFamily`. -/
theorem approxCdfFamily_def (F₀ f₀ : ℝ → ℝ) (Δ K : ℝ) :
    approxCdfFamily F₀ f₀ Δ K =
      {F | ∃ δ ∈ Set.Icc 0 Δ, ∃ κ ∈ Set.Icc 1 K, F = approxCdf F₀ f₀ δ κ} := by
  rfl

/-- Membership characterization for `approxCdfFamily`. -/
@[simp, grind =]
theorem mem_approxCdfFamily_iff {F₀ f₀ F : ℝ → ℝ} {Δ K : ℝ} :
    F ∈ approxCdfFamily F₀ f₀ Δ K ↔
      ∃ δ ∈ Set.Icc 0 Δ, ∃ κ ∈ Set.Icc 1 K, F = approxCdf F₀ f₀ δ κ := by
  rfl

/-- **Upper cumulative distribution envelope** `w(-∞, x] = sup_{F ∈ 𝓗} F(x)` of a family
`𝓗 : Set (ℝ → ℝ)` of cumulative distribution functions (equation (4.8) `\label{32}`). -/
noncomputable def upperCdfEnvelope (𝓗 : Set (ℝ → ℝ)) (x : ℝ) : ℝ :=
  sSup ((fun F : ℝ → ℝ ↦ F x) '' 𝓗)

/-- Definitional unfolding of `upperCdfEnvelope` (equation (4.8) `\label{32}`). -/
theorem upperCdfEnvelope_def (𝓗 : Set (ℝ → ℝ)) (x : ℝ) :
    upperCdfEnvelope 𝓗 x = sSup ((fun F : ℝ → ℝ ↦ F x) '' 𝓗) := by
  rfl

end MeasurementErrorDefs

/-! ### Section 5: Huber–Strassen capacity and heavy-tailed Pareto contamination -/

section HeavyTailDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Huber–Strassen contamination capacity** (equation (5.3) `\label{huber}`):
`v(A) = (1 - ε) P₀(A) + ε` for nonempty `A` and `v(∅) = 0`. -/
noncomputable def huberStrassenCapacity (P₀ : Measure Ω) (ε : ℝ) (A : Set Ω) : ℝ := by
  classical exact if A.Nonempty then (1 - ε) * P₀.real A + ε else 0

/-- Definitional unfolding of `huberStrassenCapacity` (equation (5.3) `\label{huber}`). -/
theorem huberStrassenCapacity_def (P₀ : Measure Ω) (ε : ℝ) (A : Set Ω) :
    huberStrassenCapacity P₀ ε A =
      by classical exact if A.Nonempty then (1 - ε) * P₀.real A + ε else 0 := by
  rfl

/-- At the empty set, `huberStrassenCapacity P₀ ε ∅ = 0` (equation (5.3) `\label{huber}`). -/
@[simp]
theorem huberStrassenCapacity_empty (P₀ : Measure Ω) (ε : ℝ) :
    huberStrassenCapacity P₀ ε ∅ = 0 := by
  simp [huberStrassenCapacity_def]

/-- For any nonempty set `A`, `huberStrassenCapacity P₀ ε A = (1 - ε) * P₀.real A + ε`
(equation (5.3) `\label{huber}`). -/
theorem huberStrassenCapacity_of_nonempty (P₀ : Measure Ω) (ε : ℝ) {A : Set Ω}
    (hA : A.Nonempty) :
    huberStrassenCapacity P₀ ε A = (1 - ε) * P₀.real A + ε := by
  rw [huberStrassenCapacity_def, ite_eq_left hA]

/-- For any probability measure `P₀`, `huberStrassenCapacity P₀ ε Set.univ = 1`. -/
@[simp]
theorem huberStrassenCapacity_univ (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (ε : ℝ) :
    huberStrassenCapacity P₀ ε Set.univ = 1 := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    have hemp : (Set.univ : Set Ω) = ∅ := not_nonempty_iff_eq_empty.mp h
    have h1 : P₀.real Set.univ = 1 := probReal_univ
    rw [hemp, measureReal_empty] at h1
    exact zero_ne_one h1
  rw [huberStrassenCapacity_of_nonempty P₀ ε hne, probReal_univ]
  ring

/-- **Pareto tail threshold** `A_{γ, α} = (1 - α)^{1 / γ} F₀⁻¹(α)` (equation (5.5)
`\label{Pareto1}`). -/
noncomputable def paretoThreshold (F₀ : ℝ → ℝ) (γ α : ℝ) : ℝ :=
  (1 - α) ^ (1 / γ) * genInvCdf F₀ α

/-- Definitional unfolding of `paretoThreshold` (equation (5.5) `\label{Pareto1}`). -/
theorem paretoThreshold_def (F₀ : ℝ → ℝ) (γ α : ℝ) :
    paretoThreshold F₀ γ α = (1 - α) ^ (1 / γ) * genInvCdf F₀ α := by
  rfl

/-- **Pareto tail distribution function** `G_{γ, α}` starting at `paretoThreshold F₀ γ α`
(equation (5.4) `\label{Pareto}`). -/
noncomputable def paretoTailCdf (F₀ : ℝ → ℝ) (γ α x : ℝ) : ℝ :=
  if x ≤ paretoThreshold F₀ γ α then 0 else 1 - (1 - α) * (genInvCdf F₀ α / x) ^ γ

/-- Definitional unfolding of `paretoTailCdf` (equation (5.4) `\label{Pareto}`). -/
theorem paretoTailCdf_def (F₀ : ℝ → ℝ) (γ α x : ℝ) :
    paretoTailCdf F₀ γ α x =
      if x ≤ paretoThreshold F₀ γ α then 0 else 1 - (1 - α) * (genInvCdf F₀ α / x) ^ γ := by
  rfl

/-- Below or at `paretoThreshold F₀ γ α`, `paretoTailCdf F₀ γ α x = 0`. -/
theorem paretoTailCdf_of_le (F₀ : ℝ → ℝ) (γ α : ℝ) {x : ℝ}
    (hx : x ≤ paretoThreshold F₀ γ α) :
    paretoTailCdf F₀ γ α x = 0 := by
  rw [paretoTailCdf_def, ite_eq_left hx]

/-- Above `paretoThreshold F₀ γ α`,
`paretoTailCdf F₀ γ α x = 1 - (1 - α) * (genInvCdf F₀ α / x) ^ γ`. -/
theorem paretoTailCdf_of_gt (F₀ : ℝ → ℝ) (γ α : ℝ) {x : ℝ}
    (hx : paretoThreshold F₀ γ α < x) :
    paretoTailCdf F₀ γ α x = 1 - (1 - α) * (genInvCdf F₀ α / x) ^ γ := by
  rw [paretoTailCdf_def, ite_eq_right hx.not_ge]

/-- **Pareto-spliced heavy-tailed distribution function** `F_{γ, α}` (equation (5.7)
`\label{contam}`): equals `F₀(x)` for `x ≤ F₀⁻¹(α)` and `G_{γ, α}(x)` for `x > F₀⁻¹(α)`. -/
noncomputable def splicedParetoCdf (F₀ : ℝ → ℝ) (γ α x : ℝ) : ℝ :=
  if x ≤ genInvCdf F₀ α then F₀ x else paretoTailCdf F₀ γ α x

/-- Definitional unfolding of `splicedParetoCdf` (equation (5.7) `\label{contam}`). -/
theorem splicedParetoCdf_def (F₀ : ℝ → ℝ) (γ α x : ℝ) :
    splicedParetoCdf F₀ γ α x =
      if x ≤ genInvCdf F₀ α then F₀ x else paretoTailCdf F₀ γ α x := by
  rfl

/-- Below or at `genInvCdf F₀ α`, `splicedParetoCdf F₀ γ α x = F₀ x`. -/
theorem splicedParetoCdf_of_le (F₀ : ℝ → ℝ) (γ α : ℝ) {x : ℝ} (hx : x ≤ genInvCdf F₀ α) :
    splicedParetoCdf F₀ γ α x = F₀ x := by
  rw [splicedParetoCdf_def, ite_eq_left hx]

/-- Strictly above `genInvCdf F₀ α`, `splicedParetoCdf F₀ γ α x = paretoTailCdf F₀ γ α x`. -/
theorem splicedParetoCdf_of_gt (F₀ : ℝ → ℝ) (γ α : ℝ) {x : ℝ} (hx : genInvCdf F₀ α < x) :
    splicedParetoCdf F₀ γ α x = paretoTailCdf F₀ γ α x := by
  rw [splicedParetoCdf_def, ite_eq_right hx.not_ge]

/-- **Huber-contaminated heavy-tailed distribution function**
`\widetilde{F}_{γ, α}(x) = (1 - ε) F₀(x) + ε F_{γ, α}(x)` (equation (5.9) `\label{contam2}`). -/
noncomputable def huberParetoCdf (F₀ : ℝ → ℝ) (γ α ε x : ℝ) : ℝ :=
  (1 - ε) * F₀ x + ε * splicedParetoCdf F₀ γ α x

/-- Definitional unfolding of `huberParetoCdf` (equation (5.9) `\label{contam2}`). -/
theorem huberParetoCdf_def (F₀ : ℝ → ℝ) (γ α ε x : ℝ) :
    huberParetoCdf F₀ γ α ε x = (1 - ε) * F₀ x + ε * splicedParetoCdf F₀ γ α x := by
  rfl

/-- Below or at `genInvCdf F₀ α`, `huberParetoCdf F₀ γ α ε x = F₀ x`
(equation (5.9) `\label{contam2}`). -/
theorem huberParetoCdf_of_le (F₀ : ℝ → ℝ) (γ α ε : ℝ) {x : ℝ} (hx : x ≤ genInvCdf F₀ α) :
    huberParetoCdf F₀ γ α ε x = F₀ x := by
  rw [huberParetoCdf_def, splicedParetoCdf_of_le F₀ γ α hx]
  ring

/-- Strictly above `genInvCdf F₀ α`,
`huberParetoCdf F₀ γ α ε x = (1 - ε) * F₀ x + ε * paretoTailCdf F₀ γ α x`
(equation (5.9) `\label{contam2}`). -/
theorem huberParetoCdf_of_gt (F₀ : ℝ → ℝ) (γ α ε : ℝ) {x : ℝ} (hx : genInvCdf F₀ α < x) :
    huberParetoCdf F₀ γ α ε x = (1 - ε) * F₀ x + ε * paretoTailCdf F₀ γ α x := by
  rw [huberParetoCdf_def, splicedParetoCdf_of_gt F₀ γ α hx]

end HeavyTailDefs

end Papers.arxiv_2212_12419

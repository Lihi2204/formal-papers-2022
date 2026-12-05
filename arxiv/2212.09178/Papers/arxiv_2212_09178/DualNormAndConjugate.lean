module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.Defs
public import TauCeti.Analysis.Convex.Conjugate

/-!
# Dual CVaR Norm and Fenchel Conjugate Identities

Formalizes Appendix A.4 of Anton Malandii and Stan Uryasev, *Support Vector Regression: Risk
Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.dualCVaRNorm`,
  `Papers.arxiv_2212_09178.isGreatest_dualCVaRNorm`,
  `Papers.arxiv_2212_09178.abs_sum_mul_le_dualCVaRNorm_mul_empiricalScaledCVaRNorm`:
  dual norm `⟪μ⟫_{α*}^S = max(‖μ‖_1, l (1 - α) ‖μ‖_∞)` of `empiricalScaledCVaRNorm` on
  `Fin l → ℝ`, norm axioms, dual inequality, and variational characterization.
* `Papers.arxiv_2212_09178.finDotBilinear`,
  `Papers.arxiv_2212_09178.fenchelConjugate_empiricalScaledCVaRNorm`,
  `Papers.arxiv_2212_09178.fenchelConjugate_half_sq_norm`:
  Legendre–Fenchel conjugate identities for the scaled empirical CVaR norm and half squared
  Euclidean norm.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Appendix A.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section DualCVaRNorm

variable {l : ℕ}

/-- Dual CVaR norm `⟪μ⟫_{α*}^S = max(‖μ‖_1, l (1 - α) ‖μ‖_∞)` on `Fin l → ℝ`. -/
noncomputable def dualCVaRNorm (l : ℕ) (α : ℝ) (μ : Fin l → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin l)).Nonempty then
    max (∑ i : Fin l, |μ i|) ((l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |μ i|))
  else 0

/-- Definitional equation for `dualCVaRNorm`. -/
theorem dualCVaRNorm_def (l : ℕ) (α : ℝ) :
    dualCVaRNorm l α = fun μ ↦
      if h : (Finset.univ : Finset (Fin l)).Nonempty then
        max (∑ i : Fin l, |μ i|) ((l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |μ i|))
      else 0 := by rfl

/-- Evaluation rule for `dualCVaRNorm`. -/
@[simp, grind =]
theorem dualCVaRNorm_apply (l : ℕ) (α : ℝ) (μ : Fin l → ℝ) :
    dualCVaRNorm l α μ =
      if h : (Finset.univ : Finset (Fin l)).Nonempty then
        max (∑ i : Fin l, |μ i|) ((l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |μ i|))
      else 0 := by rfl

/-- Explicit `max` formula for `dualCVaRNorm` when `l ≠ 0`. -/
theorem dualCVaRNorm_eq_max [NeZero l] (α : ℝ) (μ : Fin l → ℝ) :
    dualCVaRNorm l α μ =
      max (∑ i : Fin l, |μ i|)
        ((l : ℝ) * (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |μ i|)) := by
  simp [dualCVaRNorm_apply, Finset.univ_nonempty]

/-- Nonnegativity of `dualCVaRNorm` for all `l`, `α`, and `μ`. -/
theorem dualCVaRNorm_nonneg (l : ℕ) (α : ℝ) (μ : Fin l → ℝ) :
    0 ≤ dualCVaRNorm l α μ := by
  rw [dualCVaRNorm_apply]
  split_ifs with h
  · exact le_max_of_le_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg (μ i))
  · exact le_rfl

/-- `dualCVaRNorm` vanishes at `0`. -/
theorem dualCVaRNorm_zero (l : ℕ) (α : ℝ) : dualCVaRNorm l α 0 = 0 := by
  rw [dualCVaRNorm_apply]
  split_ifs with h
  · have hsup : Finset.univ.sup' h (fun i : Fin l ↦ |(0 : Fin l → ℝ) i|) = 0 :=
      le_antisymm (Finset.sup'_le h _ fun i _ ↦ by simp)
        (by
          obtain ⟨i, hi⟩ := h
          simpa using Finset.le_sup' (fun j : Fin l ↦ |(0 : Fin l → ℝ) j|) hi)
    simp
  · rfl

/-- Definiteness of `dualCVaRNorm`: `dualCVaRNorm l α μ = 0` iff `μ = 0`. -/
theorem dualCVaRNorm_eq_zero_iff (l : ℕ) (α : ℝ) (μ : Fin l → ℝ) :
    dualCVaRNorm l α μ = 0 ↔ μ = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hμ ↦ by subst hμ; exact dualCVaRNorm_zero l α⟩
  ext i
  rw [dualCVaRNorm_apply] at hzero
  split_ifs at hzero with h
  · have hsum : ∑ j : Fin l, |μ j| = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hzero) (Finset.sum_nonneg fun j _ ↦ abs_nonneg (μ j))
    have hi : |μ i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (μ j)).mp hsum i (Finset.mem_univ i)
    exact abs_eq_zero.mp hi
  · exact False.elim (h ⟨i, Finset.mem_univ i⟩)

/-- Absolute homogeneity of `dualCVaRNorm`. -/
theorem dualCVaRNorm_smul (l : ℕ) (α c : ℝ) (μ : Fin l → ℝ) :
    dualCVaRNorm l α (c • μ) = |c| * dualCVaRNorm l α μ := by
  rw [dualCVaRNorm_apply, dualCVaRNorm_apply]
  split_ifs with h
  · have hsum : ∑ i : Fin l, |(c • μ) i| = |c| * ∑ i : Fin l, |μ i| := by
      simp [Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
    have hsup : Finset.univ.sup' h (fun i ↦ |(c • μ) i|) =
        |c| * Finset.univ.sup' h (fun i ↦ |μ i|) := by
      apply le_antisymm
      · refine Finset.sup'_le h _ fun i hi ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |μ j|) hi) (abs_nonneg c)
      · rcases eq_or_ne c 0 with rfl | hc
        · simp
        · have hcpos : 0 < |c| := abs_pos.mpr hc
          rw [← le_div_iff₀' hcpos]
          refine Finset.sup'_le h _ fun i hi ↦ ?_
          rw [le_div_iff₀' hcpos]
          calc
            |c| * |μ i| = |(c • μ) i| := by simp [Pi.smul_apply, smul_eq_mul, abs_mul]
            _ ≤ Finset.univ.sup' h (fun j ↦ |(c • μ) j|) :=
              Finset.le_sup' (fun j ↦ |(c • μ) j|) hi
    rw [hsum, hsup, mul_left_comm ((l : ℝ) * (1 - α)) |c|]
    exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
  · ring

/-- Triangle inequality for `dualCVaRNorm`. -/
theorem dualCVaRNorm_add_le (l : ℕ) (α : ℝ) (μ ν : Fin l → ℝ) :
    dualCVaRNorm l α (μ + ν) ≤ dualCVaRNorm l α μ + dualCVaRNorm l α ν := by
  rw [dualCVaRNorm_apply, dualCVaRNorm_apply, dualCVaRNorm_apply]
  split_ifs with h
  · refine max_le ?_ ?_
    · calc
        ∑ i : Fin l, |(μ + ν) i| ≤ ∑ i : Fin l, (|μ i| + |ν i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_add_le (μ i) (ν i)
        _ = (∑ i : Fin l, |μ i|) + ∑ i : Fin l, |ν i| := Finset.sum_add_distrib
        _ ≤ max _ _ + max _ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
    · by_cases hα : α ≤ 1
      · have hfac : 0 ≤ (l : ℝ) * (1 - α) := mul_nonneg (Nat.cast_nonneg l) (sub_nonneg.mpr hα)
        have hsup : Finset.univ.sup' h (fun i ↦ |(μ + ν) i|) ≤
            Finset.univ.sup' h (fun i ↦ |μ i|) + Finset.univ.sup' h (fun i ↦ |ν i|) := by
          refine Finset.sup'_le h _ fun i hi ↦ (abs_add_le (μ i) (ν i)).trans ?_
          exact add_le_add (Finset.le_sup' (fun j ↦ |μ j|) hi) (Finset.le_sup' (fun j ↦ |ν j|) hi)
        calc
          (l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |(μ + ν) i|)
              ≤ (l : ℝ) * (1 - α) *
                  (Finset.univ.sup' h (fun i ↦ |μ i|) + Finset.univ.sup' h (fun i ↦ |ν i|)) :=
                mul_le_mul_of_nonneg_left hsup hfac
          _ = (l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |μ i|) +
                (l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |ν i|) := by ring
          _ ≤ max _ _ + max _ _ := add_le_add (le_max_right _ _) (le_max_right _ _)
      · have hfac : (l : ℝ) * (1 - α) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l) (sub_nonpos.mpr (not_le.mp hα).le)
        have ⟨i₀, hi₀⟩ := h
        have hsup_nn : 0 ≤ Finset.univ.sup' h (fun i ↦ |(μ + ν) i|) :=
          (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |(μ + ν) i|) hi₀)
        have hnonpos : (l : ℝ) * (1 - α) * Finset.univ.sup' h (fun i ↦ |(μ + ν) i|) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hfac hsup_nn
        exact hnonpos.trans
          (add_nonneg (le_max_of_le_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
            (le_max_of_le_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)))
  · norm_num

/-- Each singleton `{i}` in `Fin l` has `uniformOn univ` real mass `l⁻¹`. -/
theorem uniformOn_fin_real_univ_singleton (i : Fin l) :
    (uniformOn (Set.univ : Set (Fin l))).real {i} = (l : ℝ)⁻¹ := by
  have h := Finset.uniformOn_univ_real_finset ({i} : Finset (Fin l))
  simpa [Fintype.card_fin] using h

private lemma isProbabilityMeasure_uniformOn_fin [NeZero l] :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
  inferInstance

/-- The uniform measure on `Fin l` belongs to the CVaR dual envelope for `α ∈ [0, 1)`. -/
theorem uniformOn_mem_cvarDualMeasureSet [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    uniformOn (Set.univ : Set (Fin l)) ∈
      cvarDualMeasureSet (uniformOn (Set.univ : Set (Fin l))) α := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
    isProbabilityMeasure_uniformOn_fin
  rw [mem_cvarDualMeasureSet_iff_le_smul]
  refine ⟨inferInstance, Measure.le_iff.mpr fun s _ ↦ ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - α)⁻¹) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_inv₀ (sub_pos.mpr hα.2) |>.mpr (by linarith [hα.1]))
  rw [smul_apply, smul_eq_mul]
  exact le_mul_of_one_le_left bot_le h1

private lemma integral_uniformOn_fin_eq_rvExpectedShortfall_zero (z : Fin l → ℝ) [NeZero l] :
    (l : ℝ)⁻¹ * ∑ i : Fin l, |z i| = empiricalScaledCVaRNorm 0 z := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
    isProbabilityMeasure_uniformOn_fin
  have hX : Integrable (fun i : Fin l ↦ |z i|) (uniformOn (Set.univ : Set (Fin l))) :=
    Integrable.of_finite
  have _ : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin l))).map (fun i : Fin l ↦ |z i|)) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [empiricalScaledCVaRNorm_apply, rvExpectedShortfall_apply, expectedShortfall_zero,
    integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]

/-- Nonnegativity of `empiricalScaledCVaRNorm` for `[NeZero l]` and `α ∈ [0, 1)`. -/
theorem empiricalScaledCVaRNorm_nonneg [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (z : Fin l → ℝ) : 0 ≤ empiricalScaledCVaRNorm α z := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
    isProbabilityMeasure_uniformOn_fin
  have hint : 0 ≤ ∫ i : Fin l, |z i| ∂uniformOn (Set.univ : Set (Fin l)) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [empiricalScaledCVaRNorm_apply]
  exact hint.trans (integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet Integrable.of_finite
    hα (uniformOn_mem_cvarDualMeasureSet hα))

/-- `empiricalScaledCVaRNorm` vanishes at `0` for `[NeZero l]` and `α ∈ [0, 1)`. -/
theorem empiricalScaledCVaRNorm_zero [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    empiricalScaledCVaRNorm α (0 : Fin l → ℝ) = 0 := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
    isProbabilityMeasure_uniformOn_fin
  rcases hα.1.eq_or_lt with rfl | h0
  · rw [← integral_uniformOn_fin_eq_rvExpectedShortfall_zero]
    simp
  · rw [empiricalScaledCVaRNorm_apply]
    have hfun : (fun i : Fin l ↦ |(0 : Fin l → ℝ) i|) = (0 : Fin l → ℝ) := by ext i; simp
    rw [hfun, rvExpectedShortfall_zero ⟨h0, hα.2⟩]

/-- Unit-sign vectors `|z i| = 1` have empirical scaled CVaR norm `1`. -/
theorem empiricalScaledCVaRNorm_const_abs_one [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {z : Fin l → ℝ} (hz : ∀ i, |z i| = 1) : empiricalScaledCVaRNorm α z = 1 := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
    isProbabilityMeasure_uniformOn_fin
  have hfun : (fun i : Fin l ↦ |z i|) = fun _ ↦ (1 : ℝ) := funext hz
  rw [empiricalScaledCVaRNorm_apply, hfun]
  rcases hα.1.eq_or_lt with rfl | h0
  · have : IsProbabilityMeasure
        ((uniformOn (Set.univ : Set (Fin l))).map (fun _ : Fin l ↦ (1 : ℝ))) :=
      (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr inferInstance
    rw [rvExpectedShortfall_apply, expectedShortfall_zero,
      integral_map measurable_const.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  · exact rvExpectedShortfall_const ⟨h0, hα.2⟩ 1

/-- Positive homogeneity of `empiricalScaledCVaRNorm` for `t ≥ 0`. -/
theorem empiricalScaledCVaRNorm_smul_nonneg [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    {t : ℝ} (ht : 0 ≤ t) (z : Fin l → ℝ) :
    empiricalScaledCVaRNorm α (t • z) = t * empiricalScaledCVaRNorm α z := by
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin l))) :=
    isProbabilityMeasure_uniformOn_fin
  have hfun : (fun i : Fin l ↦ |(t • z) i|) = fun i ↦ t * |z i| := by
    ext i; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
  rcases hα.1.eq_or_lt with rfl | h0
  · rw [← integral_uniformOn_fin_eq_rvExpectedShortfall_zero (t • z),
      ← integral_uniformOn_fin_eq_rvExpectedShortfall_zero z]
    simp_rw [hfun, ← Finset.mul_sum]
    ring
  · rw [empiricalScaledCVaRNorm_apply, hfun,
      rvExpectedShortfall_const_mul_of_nonneg ⟨h0, hα.2⟩ Integrable.of_finite ht,
      empiricalScaledCVaRNorm_apply]

/-- Reweighting `uniformOn` by `l * q` produces a measure in `cvarDualMeasureSet` whenever
`q ≥ 0`, `∑ q i = 1`, and `q i ≤ (l (1 - α))⁻¹`. -/
theorem withDensity_mem_cvarDualMeasureSet_fin [NeZero l] {α : ℝ}
    {q : Fin l → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin l, q i = 1)
    (hq_ub : ∀ i, q i ≤ ((l : ℝ) * (1 - α))⁻¹) :
    (uniformOn (Set.univ : Set (Fin l))).withDensity (fun i ↦ ENNReal.ofReal ((l : ℝ) * q i)) ∈
      cvarDualMeasureSet (uniformOn (Set.univ : Set (Fin l))) α := by
  let P := uniformOn (Set.univ : Set (Fin l))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn_fin
  let g : Fin l → ℝ := fun i ↦ (l : ℝ) * q i
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ mul_nonneg hl_pos.le (hq_nn i)
  have hg_ub : ∀ i, g i ≤ (1 - α)⁻¹ := fun i ↦ by
    calc
      (l : ℝ) * q i ≤ (l : ℝ) * ((l : ℝ) * (1 - α))⁻¹ :=
        mul_le_mul_of_nonneg_left (hq_ub i) hl_pos.le
      _ = (1 - α)⁻¹ := by field_simp [hl_pos.ne']
  rw [mem_cvarDualMeasureSet_iff_le_smul]
  refine ⟨⟨?_⟩, ?_⟩
  · have hg_int : Integrable g P := Integrable.of_finite
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn),
      TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
    have hsum : (l : ℝ)⁻¹ * ∑ i : Fin l, g i = 1 := by
      simp only [g, ← Finset.mul_sum, hq_sum, mul_one, inv_mul_cancel₀ hl_pos.ne']
    rw [hsum, ENNReal.ofReal_one]
  · rw [Measure.le_iff]
    intro s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul,
      ← setLIntegral_const s (ENNReal.ofReal ((1 - α)⁻¹))]
    exact setLIntegral_mono measurable_const fun i _ ↦ ENNReal.ofReal_le_ofReal (hg_ub i)

/-- Integral against `uniformOn.withDensity (ENNReal.ofReal ∘ g)` on `Fin l`. -/
theorem integral_withDensity_fin {g f : Fin l → ℝ} (hg_nn : ∀ i, 0 ≤ g i) :
    ∫ i : Fin l, f i ∂(uniformOn (Set.univ : Set (Fin l))).withDensity
        (fun i ↦ ENNReal.ofReal (g i)) =
      (l : ℝ)⁻¹ * ∑ i : Fin l, g i * f i := by
  let P := uniformOn (Set.univ : Set (Fin l))
  have hmeas : AEMeasurable (fun i : Fin l ↦ ENNReal.ofReal (g i)) P :=
    (measurable_of_finite _).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfn : (fun i : Fin l ↦ (ENNReal.ofReal (g i)).toReal • f i) = fun i ↦ g i * f i := by
    ext i; rw [ENNReal.toReal_ofReal (hg_nn i), smul_eq_mul]
  rw [hfn, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]

/-- **Dual norm inequality**: `|μᵀ z| ≤ ⟪μ⟫_{α*}^S · ⟪z⟫_α^S` for all `α ∈ [0, 1)` and `μ, z`. -/
theorem abs_sum_mul_le_dualCVaRNorm_mul_empiricalScaledCVaRNorm [NeZero l] {α : ℝ}
    (hα : α ∈ Set.Ico 0 1) (μ z : Fin l → ℝ) :
    |∑ i : Fin l, μ i * z i| ≤ dualCVaRNorm l α μ * empiricalScaledCVaRNorm α z := by
  let M := dualCVaRNorm l α μ
  rcases eq_or_lt_of_le (dualCVaRNorm_nonneg l α μ) with hM0 | hMpos
  · have hμ0 : μ = 0 := (dualCVaRNorm_eq_zero_iff l α μ).mp hM0.symm
    subst hμ0
    simp
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hl1α_pos : 0 < (l : ℝ) * (1 - α) := mul_pos hl_pos h1α_pos
  let q₀ : Fin l → ℝ := fun i ↦ |μ i| / M
  let S : ℝ := ∑ i : Fin l, q₀ i
  let u : ℝ := ((l : ℝ) * (1 - α))⁻¹
  have hq₀_nn : ∀ i, 0 ≤ q₀ i := fun i ↦ div_nonneg (abs_nonneg _) hMpos.le
  have hq₀_ub : ∀ i, q₀ i ≤ u := fun i ↦ by
    have hsup : (l : ℝ) * (1 - α) * |μ i| ≤ M := by
      have hi := Finset.le_sup' (fun j : Fin l ↦ |μ j|) (Finset.mem_univ i)
      have h1 := mul_le_mul_of_nonneg_left hi hl1α_pos.le
      exact h1.trans ((le_max_right _ _).trans_eq (dualCVaRNorm_eq_max α μ).symm)
    rw [show q₀ i = |μ i| / M from rfl, div_le_iff₀ hMpos]
    rw [show u = ((l : ℝ) * (1 - α))⁻¹ from rfl]
    exact (le_inv_mul_iff₀ hl1α_pos).mpr hsup
  have hS_le : S ≤ 1 := by
    have hsum : ∑ i : Fin l, |μ i| ≤ M :=
      (le_max_left _ _).trans_eq (dualCVaRNorm_eq_max α μ).symm
    calc
      S = (∑ i : Fin l, |μ i|) / M := by simp [S, q₀, Finset.sum_div]
      _ ≤ M / M := div_le_div_of_nonneg_right hsum hMpos.le
      _ = 1 := div_self hMpos.ne'
  let θ : ℝ := (1 - S) / ((1 - α)⁻¹ - S)
  let q : Fin l → ℝ := fun i ↦ (1 - θ) * q₀ i + θ * u
  have hinv_ge : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1α_pos).mpr (by linarith [hα.1])
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hS : S = 1
    · simp [θ, hS]
    · have hSlt : S < 1 := lt_of_le_of_ne hS_le hS
      have hden_pos : 0 < (1 - α)⁻¹ - S := by linarith
      exact ⟨div_nonneg (by linarith) hden_pos.le,
        (div_le_one hden_pos).mpr (by linarith)⟩
  have hq_ge : ∀ i, q₀ i ≤ q i := fun i ↦ by
    have hdiff : q i - q₀ i = θ * (u - q₀ i) := by ring
    have hsub : 0 ≤ u - q₀ i := sub_nonneg.mpr (hq₀_ub i)
    linarith [mul_nonneg hθ_mem.1 hsub]
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ (hq₀_nn i).trans (hq_ge i)
  have hq_ub : ∀ i, q i ≤ u := fun i ↦ by
    have hdiff : u - q i = (1 - θ) * (u - q₀ i) := by ring
    have hsub : 0 ≤ u - q₀ i := sub_nonneg.mpr (hq₀_ub i)
    linarith [mul_nonneg (sub_nonneg.mpr hθ_mem.2) hsub]
  have hu_sum : ∑ _i : Fin l, u = (1 - α)⁻¹ := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hl_pos.ne']
  have hq_sum : ∑ i : Fin l, q i = 1 := by
    have hsum : ∑ i : Fin l, q i = (1 - θ) * S + θ * (1 - α)⁻¹ := by
      simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum, S]
    rw [hsum]
    by_cases hS : S = 1
    · simp [θ, hS]
    · have hSlt : S < 1 := lt_of_le_of_ne hS_le hS
      have hden_ne : (1 - α)⁻¹ - S ≠ 0 := by linarith
      have hv : θ * ((1 - α)⁻¹ - S) = 1 - S := div_mul_cancel₀ _ hden_ne
      linarith
  let P := uniformOn (Set.univ : Set (Fin l))
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn_fin
  let Q := P.withDensity (fun i ↦ ENNReal.ofReal ((l : ℝ) * q i))
  have hQ_mem : Q ∈ cvarDualMeasureSet P α :=
    withDensity_mem_cvarDualMeasureSet_fin hq_nn hq_sum hq_ub
  have hQ_int : ∫ i : Fin l, |z i| ∂Q = ∑ i : Fin l, q i * |z i| := by
    rw [integral_withDensity_fin (fun i ↦ mul_nonneg hl_pos.le (hq_nn i))]
    have hterm : ∑ i : Fin l, ((l : ℝ) * q i) * |z i| =
        (l : ℝ) * ∑ i : Fin l, q i * |z i| := by
      simp only [mul_assoc, ← Finset.mul_sum]
    rw [hterm, inv_mul_cancel_left₀ hl_pos.ne']
  have hES : ∑ i : Fin l, q i * |z i| ≤ empiricalScaledCVaRNorm α z := by
    rw [← hQ_int, empiricalScaledCVaRNorm_apply]
    exact integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet Integrable.of_finite hα hQ_mem
  have hμ_eq : ∑ i : Fin l, |μ i| * |z i| = M * ∑ i : Fin l, q₀ i * |z i| := by
    calc
      ∑ i : Fin l, |μ i| * |z i| = ∑ i : Fin l, M * (q₀ i * |z i|) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hq_i : M * q₀ i = |μ i| := mul_div_cancel₀ _ hMpos.ne'
        rw [← hq_i]; ring
      _ = M * ∑ i : Fin l, q₀ i * |z i| := (Finset.mul_sum _ _ _).symm
  calc
    |∑ i : Fin l, μ i * z i| ≤ ∑ i : Fin l, |μ i * z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin l, |μ i| * |z i| := by simp only [abs_mul]
    _ = M * ∑ i : Fin l, q₀ i * |z i| := hμ_eq
    _ ≤ M * ∑ i : Fin l, q i * |z i| :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hq_ge i) (abs_nonneg _)) hMpos.le
    _ ≤ M * empiricalScaledCVaRNorm α z := mul_le_mul_of_nonneg_left hES hMpos.le

/-- **Dual norm variational identity**: `dualCVaRNorm l α μ` is the greatest inner product `μᵀ z`
over the unit scaled-CVaR ball `{z | ⟪z⟫_α^S ≤ 1}` for `α ∈ [0, 1)`. -/
theorem isGreatest_dualCVaRNorm [NeZero l] {α : ℝ} (hα : α ∈ Set.Ico 0 1) (μ : Fin l → ℝ) :
    IsGreatest
      {r : ℝ | ∃ z : Fin l → ℝ, empiricalScaledCVaRNorm α z ≤ 1 ∧ ∑ i : Fin l, μ i * z i = r}
      (dualCVaRNorm l α μ) := by
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq]
    by_cases hcmp : (l : ℝ) * (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |μ i|) ≤
        ∑ i : Fin l, |μ i|
    · have hM : dualCVaRNorm l α μ = ∑ i : Fin l, |μ i| := by
        rw [dualCVaRNorm_eq_max, max_eq_left hcmp]
      let z : Fin l → ℝ := fun i ↦ if 0 ≤ μ i then 1 else -1
      refine ⟨z, ?_, ?_⟩
      · have hz1 : ∀ i, |z i| = 1 := fun i ↦ by dsimp [z]; split_ifs <;> norm_num
        rw [empiricalScaledCVaRNorm_const_abs_one hα hz1]
      · rw [hM]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [z]
        split_ifs with hi
        · rw [mul_one, abs_of_nonneg hi]
        · rw [mul_neg_one, abs_of_neg (not_le.mp hi)]
    · have hlt : ∑ i : Fin l, |μ i| <
          (l : ℝ) * (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |μ i|) :=
        not_le.mp hcmp
      have hM : dualCVaRNorm l α μ =
          (l : ℝ) * (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |μ i|) := by
        rw [dualCVaRNorm_eq_max, max_eq_right hlt.le]
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin l ↦ |μ i|)
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
      have hl1α_pos : 0 < (l : ℝ) * (1 - α) := mul_pos hl_pos h1α_pos
      let z : Fin l → ℝ := fun i ↦
        if i = i₀ then (if 0 ≤ μ i₀ then (l : ℝ) * (1 - α) else -((l : ℝ) * (1 - α))) else 0
      refine ⟨z, ?_, ?_⟩
      · let P := uniformOn (Set.univ : Set (Fin l))
        have _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn_fin
        obtain ⟨Q, hQ, hQ_int⟩ :=
          (isGreatest_cvarDualMeasureSet (P := P) (X := fun i : Fin l ↦ |z i|)
            Integrable.of_finite hα).1
        dsimp only at hQ_int
        have hQ_prob : IsProbabilityMeasure Q := (mem_cvarDualMeasureSet_iff.mp hQ).1
        have hQ_le : Q ≤ ENNReal.ofReal ((1 - α)⁻¹) • P :=
          (mem_cvarDualMeasureSet_iff_le_smul.mp hQ).2
        have hQ_real : Q.real {i₀} ≤ (1 - α)⁻¹ * (l : ℝ)⁻¹ := by
          have hs : Q {i₀} ≤ ENNReal.ofReal ((1 - α)⁻¹) * P {i₀} := by
            simpa [smul_apply, smul_eq_mul] using hQ_le {i₀}
          have hP_lt : (ENNReal.ofReal ((1 - α)⁻¹) * P {i₀}) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P {i₀})
          have htoReal := ENNReal.toReal_mono hP_lt hs
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr h1α_pos.le),
            ← Measure.real_def, ← Measure.real_def, uniformOn_fin_real_univ_singleton i₀] at htoReal
          exact htoReal
        have hQ_eval : ∫ i : Fin l, |z i| ∂Q = Q.real {i₀} * ((l : ℝ) * (1 - α)) := by
          rw [integral_fintype Integrable.of_finite, Finset.sum_eq_single i₀]
          · dsimp [z]
            simp only [↓reduceIte]
            have hz_abs : |(if 0 ≤ μ i₀ then (l : ℝ) * (1 - α) else -((l : ℝ) * (1 - α)))| =
                (l : ℝ) * (1 - α) := by
              split_ifs <;> simp [abs_of_pos hl1α_pos]
            rw [hz_abs]
          · intro j _ hj
            simp [z, hj]
          · intro hj
            exact False.elim (hj (Finset.mem_univ i₀))
        rw [empiricalScaledCVaRNorm_apply, ← hQ_int, hQ_eval]
        calc
          Q.real {i₀} * ((l : ℝ) * (1 - α))
              ≤ ((1 - α)⁻¹ * (l : ℝ)⁻¹) * ((l : ℝ) * (1 - α)) :=
            mul_le_mul_of_nonneg_right hQ_real hl1α_pos.le
          _ = 1 := by field_simp [hl_pos.ne', h1α_pos.ne']
      · rw [hM, hi₀, Finset.sum_eq_single i₀]
        · dsimp [z]
          simp only [↓reduceIte]
          split_ifs with hμ
          · rw [abs_of_nonneg hμ]; ring
          · rw [abs_of_neg (not_le.mp hμ)]; ring
        · intro j _ hj; simp [z, hj]
        · intro hj; exact False.elim (hj (Finset.mem_univ i₀))
  · rintro _ ⟨z, hz, rfl⟩
    calc
      ∑ i : Fin l, μ i * z i ≤ |∑ i : Fin l, μ i * z i| := le_abs_self _
      _ ≤ dualCVaRNorm l α μ * empiricalScaledCVaRNorm α z :=
        abs_sum_mul_le_dualCVaRNorm_mul_empiricalScaledCVaRNorm hα μ z
      _ ≤ dualCVaRNorm l α μ * 1 :=
        mul_le_mul_of_nonneg_left hz (dualCVaRNorm_nonneg l α μ)
      _ = dualCVaRNorm l α μ := mul_one _

end DualCVaRNorm

section FenchelConjugates

/-- Canonical Euclidean dot-product pairing `(x, y) ↦ ∑ i, x i * y i` on `Fin l → ℝ`. -/
def finDotBilinear (l : ℕ) : (Fin l → ℝ) →ₗ[ℝ] (Fin l → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ i : Fin l, x i * y i)
    (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum])

/-- Definitional equation for `finDotBilinear`. -/
theorem finDotBilinear_def (l : ℕ) :
    finDotBilinear l =
      LinearMap.mk₂ ℝ (fun x y ↦ ∑ i : Fin l, x i * y i)
        (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
        (fun c x y ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum])
        (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
        (fun c x y ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum]) := by rfl

/-- Evaluation rule for `finDotBilinear`. -/
@[simp, grind =]
theorem finDotBilinear_apply (l : ℕ) (x y : Fin l → ℝ) :
    finDotBilinear l x y = ∑ i : Fin l, x i * y i := by rfl

/-- **Conjugate of the scaled CVaR norm (Appendix A.4)**: the Legendre–Fenchel conjugate of
`z ↦ C (1 - α) ⟪z⟫_α^S` is the indicator function of `{μ | ⟪μ⟫_{α*}^S ≤ C (1 - α)}`. -/
theorem fenchelConjugate_empiricalScaledCVaRNorm {l : ℕ} [NeZero l] {C α : ℝ} (hC : 0 < C)
    (hα : α ∈ Set.Ico 0 1) (μ : Fin l → ℝ) :
    TauCeti.fenchelConjugate (finDotBilinear l)
        (fun z ↦ ((C * (1 - α) * empiricalScaledCVaRNorm α z : ℝ) : EReal)) μ =
      if dualCVaRNorm l α μ ≤ C * (1 - α) then (0 : EReal) else ⊤ := by
  have hκ_pos : 0 < C * (1 - α) := mul_pos hC (sub_pos.mpr hα.2)
  split_ifs with hle
  · refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (finDotBilinear l) fun z ↦ ?_
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, finDotBilinear_apply]
      have hdot : ∑ i : Fin l, z i * μ i = ∑ i : Fin l, μ i * z i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hbound : ∑ i : Fin l, μ i * z i ≤ C * (1 - α) * empiricalScaledCVaRNorm α z := by
        calc
          ∑ i : Fin l, μ i * z i ≤ |∑ i : Fin l, μ i * z i| := le_abs_self _
          _ ≤ dualCVaRNorm l α μ * empiricalScaledCVaRNorm α z :=
            abs_sum_mul_le_dualCVaRNorm_mul_empiricalScaledCVaRNorm hα μ z
          _ ≤ C * (1 - α) * empiricalScaledCVaRNorm α z :=
            mul_le_mul_of_nonneg_right hle (empiricalScaledCVaRNorm_nonneg hα z)
      linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate (finDotBilinear l)
        (fun z ↦ ((C * (1 - α) * empiricalScaledCVaRNorm α z : ℝ) : EReal)) 0 μ
      rw [finDotBilinear_apply, empiricalScaledCVaRNorm_zero hα] at h0
      simpa using h0
  · rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot => exact bot_le
    | top => exact False.elim (lt_irrefl _ hb)
    | coe r =>
      obtain ⟨z₀, hz₀_norm, hz₀_dot⟩ := (isGreatest_dualCVaRNorm hα μ).1
      have hgap : 0 < dualCVaRNorm l α μ - C * (1 - α) := sub_pos.mpr (not_le.mp hle)
      let t : ℝ := max 1 (r / (dualCVaRNorm l α μ - C * (1 - α)))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ht_ge : r / (dualCVaRNorm l α μ - C * (1 - α)) ≤ t := le_max_right _ _
      have hr_le : r ≤ t * (dualCVaRNorm l α μ - C * (1 - α)) := (div_le_iff₀ hgap).mp ht_ge
      have hterm := TauCeti.sub_le_fenchelConjugate (finDotBilinear l)
        (fun z ↦ ((C * (1 - α) * empiricalScaledCVaRNorm α z : ℝ) : EReal)) (t • z₀) μ
      refine le_trans ?_ hterm
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, finDotBilinear_apply]
      have hdot : ∑ i : Fin l, (t • z₀) i * μ i = t * dualCVaRNorm l α μ := by
        calc
          ∑ i : Fin l, (t • z₀) i * μ i = t * ∑ i : Fin l, μ i * z₀ i := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = t * dualCVaRNorm l α μ := by rw [hz₀_dot]
      have hnorm : C * (1 - α) * empiricalScaledCVaRNorm α (t • z₀) ≤ C * (1 - α) * t := by
        rw [empiricalScaledCVaRNorm_smul_nonneg hα ht_pos.le z₀]
        calc
          C * (1 - α) * (t * empiricalScaledCVaRNorm α z₀)
              ≤ C * (1 - α) * (t * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz₀_norm ht_pos.le) hκ_pos.le
          _ = C * (1 - α) * t := by rw [mul_one]
      linarith

/-- **Conjugate of half squared Euclidean norm (Appendix A.4)**: `(1/2 ‖·‖²)* = 1/2 ‖·‖²`. -/
theorem fenchelConjugate_half_sq_norm {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun w ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) u =
      (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin n))) fun w ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, innerₗ_apply_apply]
    have hsq := norm_sub_sq_real w u
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖w - u‖ ^ 2 := by positivity
    linarith
  · have hself := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun w ↦ (((1 / 2 : ℝ) * ‖w‖ ^ 2 : ℝ) : EReal)) u u
    rw [← EReal.coe_sub, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hself
    rwa [show ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 = (1 / 2 : ℝ) * ‖u‖ ^ 2 by ring] at hself

end FenchelConjugates

end Papers.arxiv_2212_09178

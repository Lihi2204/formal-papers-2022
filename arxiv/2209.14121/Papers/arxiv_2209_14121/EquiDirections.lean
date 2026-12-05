module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.TypicalTriangle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Triangle Probability for `k` Equispaced Directions (Theorem 2)

This module formalizes Section 4.2 (`\label{sec:proofkrich}`), Theorem 2
(`\label{thm:krichtungen}`), and Table `\label{tab:values_p3}` of Heerten, Krecklenberg, and
Thäle (`arXiv:2209.14121`) directly on the unified triangle probability `triangleProb`:

* `equiDirMeasure`: the discrete uniform directional distribution
  `G_k = (1 / k) ∑_{ℓ=0}^{k-1} δ_{ℓπ/k}` on `[0, π)` (`Triangles_Final.tex:375`).
* `isProbabilityMeasure_equiDirMeasure`, `nonDegenerate_equiDirMeasure`: `G_k` is a
  non-degenerate directional probability measure for `k ≥ 3`.
* `sum_sin_equiDir`, `directionalIntensity_equiDir`, `jointIntersectionIntensity_equiDir`:
  Knapp's sine sum `∑_{ℓ=0}^{k-1} sin(ℓπ/k) = cot(π/(2k))` and intersection intensities.
* `equiDir_rotation_count`, `equiDir_sideLength₂`, `equiDir_sideLength₃`: rotation count
  `\eqref{eq:sigma_k}` and law-of-sines side lengths `z₂, z₃`.
* `triangleProb_equiDir`: Theorem 2 (`\label{thm:krichtungen}`) evaluating
  `triangleProb (equiDirMeasure k)` for all `k ≥ 3`.
* `triangleProb_equiDir_three`, `triangleProb_equiDir_four`, `triangleProb_equiDir_five`,
  `triangleProb_equiDir_six`: exact closed-form values in Table `\label{tab:values_p3}`.

## Source correspondence

* Theorem 2 (`\label{thm:krichtungen}`, `Triangles_Final.tex:379-384`) and Section 4.2
  (`\label{sec:proofkrich}`, `Triangles_Final.tex:848-954`): `equiDirMeasure`,
  `sum_sin_equiDir`, `directionalIntensity_equiDir`, `jointIntersectionIntensity_equiDir`,
  `equiDir_rotation_count`, `equiDir_sideLength₂`, `equiDir_sideLength₃`,
  `triangleProb_equiDir`.
* Table `\label{tab:values_p3}` (`Triangles_Final.tex:397`): `triangleProb_equiDir_three`,
  `triangleProb_equiDir_four`, `triangleProb_equiDir_five`, `triangleProb_equiDir_six`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2209_14121

/-! ### Equispaced directional distribution `G_k` -/

/-- The directional distribution `G_k = (1 / k) ∑_{ℓ=0}^{k-1} δ_{ℓπ/k}` supported on `k`
equispaced angles in `[0, π)` (`Triangles_Final.tex:375`). -/
@[expose] def equiDirMeasure (k : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (1 / (k : ℝ))) •
    ∑ ℓ ∈ Finset.range k, Measure.dirac ((ℓ : ℝ) * Real.pi / (k : ℝ))

lemma equiDirMeasure_def (k : ℕ) :
    equiDirMeasure k =
      (ENNReal.ofReal (1 / (k : ℝ))) •
        ∑ ℓ ∈ Finset.range k, Measure.dirac ((ℓ : ℝ) * Real.pi / (k : ℝ)) := rfl

lemma equiDir_angle_mem_Ico {k ℓ : ℕ} (hℓ : ℓ < k) :
    (ℓ : ℝ) * Real.pi / (k : ℝ) ∈ Ico 0 Real.pi := by
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le ℓ) hℓ)
  have hℓ_lt : (ℓ : ℝ) < (k : ℝ) := by exact_mod_cast hℓ
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hk]
  nlinarith [Real.pi_pos]

private lemma equiDir_angle_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun ℓ : ℕ ↦ (ℓ : ℝ) * Real.pi / (k : ℝ)) := by
  intro a b hab
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hk', Real.pi_pos.ne'] at hab
  exact Nat.cast_injective hab

@[simp]
lemma equiDirMeasure_apply (k : ℕ) (s : Set ℝ) :
    equiDirMeasure k s =
      ENNReal.ofReal (1 / (k : ℝ)) *
        ∑ ℓ ∈ Finset.range k, Measure.dirac ((ℓ : ℝ) * Real.pi / (k : ℝ)) s := by
  simp [equiDirMeasure_def, smul_apply, smul_eq_mul]

private lemma integrable_finset_sum_measure' {ι : Type*} (t : Finset ι) (μ : ι → Measure ℝ)
    {g : ℝ → ℝ} (hg : ∀ i ∈ t, Integrable g (μ i)) : Integrable g (∑ i ∈ t, μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr
      ⟨hg a (Finset.mem_insert_self a t), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_finset_sum_measure' {ι : Type*} (t : Finset ι) (μ : ι → Measure ℝ)
    {g : ℝ → ℝ} (hg : ∀ i ∈ t, Integrable g (μ i)) :
    (∫ θ, g θ ∂(∑ i ∈ t, μ i)) = ∑ i ∈ t, ∫ θ, g θ ∂(μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
      (hg a (Finset.mem_insert_self a t))
      (integrable_finset_sum_measure' t μ fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Integrating any real-valued function `f` against `equiDirMeasure k` evaluates to the
empirical average `(1 / k) ∑_{ℓ=0}^{k-1} f(ℓπ/k)`. -/
lemma integral_equiDirMeasure (k : ℕ) (hk : 3 ≤ k) (f : ℝ → ℝ) :
    (∫ x, f x ∂equiDirMeasure k) =
      (1 / (k : ℝ)) * ∑ ℓ ∈ Finset.range k, f ((ℓ : ℝ) * Real.pi / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [equiDirMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hk_pos.le), smul_eq_mul,
    integral_finset_sum_measure' _ _ fun _ _ ↦ integrable_dirac (by simp)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ integral_dirac _ _)

private lemma setIntegral_equiDirMeasure (k : ℕ) (hk : 3 ≤ k)
    {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ θ in s, f θ ∂equiDirMeasure k) =
      (1 / (k : ℝ)) * ∑ c ∈ Finset.range k, s.indicator f ((c : ℝ) * Real.pi / (k : ℝ)) := by
  rw [← integral_indicator hs, integral_equiDirMeasure k hk]

/-- `equiDirMeasure k` is a probability measure on `ℝ` for every `k ≥ 3`. -/
theorem isProbabilityMeasure_equiDirMeasure (k : ℕ) (hk : 3 ≤ k) :
    IsProbabilityMeasure (equiDirMeasure k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [isProbabilityMeasure_iff, equiDirMeasure_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hk_pos.le),
    one_div_mul_cancel hk_pos.ne', ENNReal.ofReal_one]

/-- `equiDirMeasure k` is a non-degenerate directional distribution on `[0, π)` for `k ≥ 3`. -/
theorem nonDegenerate_equiDirMeasure (k : ℕ) (hk : 3 ≤ k) :
    NonDegenerateDirectionalMeasure (equiDirMeasure k) where
  isProbability := isProbabilityMeasure_equiDirMeasure k hk
  support_Ico := by
    rw [equiDirMeasure_apply, Finset.sum_eq_zero fun ℓ hℓ ↦ by
      rw [Measure.dirac_apply' _ measurableSet_Ico.compl]
      simp [equiDir_angle_mem_Ico (Finset.mem_range.mp hℓ)], mul_zero]
  atom_lt_one θ _ := by
    classical
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [equiDirMeasure_apply]
    have hcard : ((Finset.range k).filter
        (fun ℓ : ℕ ↦ θ = (ℓ : ℝ) * Real.pi / (k : ℝ))).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter] at ha hb
        exact equiDir_angle_injective (by omega) (ha.2.symm.trans hb.2)
    have hle : (∑ ℓ ∈ Finset.range k, Measure.dirac ((ℓ : ℝ) * Real.pi / (k : ℝ)) {θ}) ≤ 1 := by
      have hrew : (∑ ℓ ∈ Finset.range k, Measure.dirac ((ℓ : ℝ) * Real.pi / (k : ℝ)) {θ}) =
          (((Finset.range k).filter
            (fun ℓ : ℕ ↦ θ = (ℓ : ℝ) * Real.pi / (k : ℝ))).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Measure.dirac_apply' _ (measurableSet_singleton θ)]; simp [indicator_apply, eq_comm]
      rw [hrew]; exact_mod_cast hcard
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt ?_
    rw [mul_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (one_div_nonneg.mpr hk_pos.le)).mpr
      (by rw [div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k))

/-! ### Knapp's sine sum and intersection intensities -/

lemma sin_equiDir_pos {k r : ℕ} (hk : 0 < k) (hr1 : 1 ≤ r) (hr2 : r < k) :
    0 < Real.sin ((r : ℝ) * Real.pi / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hk_pos]; have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr2
  nlinarith [Real.pi_pos]

/-- Knapp's sine sum identity `∑_{ℓ=0}^{k-1} sin(ℓπ/k) = cot(π/(2k))`
(`Triangles_Final.tex:858`). -/
theorem sum_sin_equiDir (k : ℕ) (hk : 3 ≤ k) :
    ∑ ℓ ∈ Finset.range k, Real.sin ((ℓ : ℝ) * Real.pi / (k : ℝ)) =
      (Real.tan (Real.pi / (2 * (k : ℝ))))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnot : ∀ m : ℤ, Real.pi / (k : ℝ) ≠ (m : ℝ) * (2 * Real.pi) := by
    intro m hm
    rcases le_or_gt m 0 with hm0 | hm1
    · have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) (by positivity)
      linarith [div_pos Real.pi_pos hk_pos]
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm1
      have : Real.pi / (k : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hk_pos]
        nlinarith [Real.pi_pos, (show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
      nlinarith [Real.pi_pos]
  have hsum := Real.sum_sin k hnot 0
  have hrew : (∑ ℓ ∈ Finset.range k, Real.sin ((ℓ : ℝ) * Real.pi / (k : ℝ))) =
      ∑ ℓ ∈ Finset.range k, Real.sin (Real.pi / (k : ℝ) * (ℓ : ℝ) + 0) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by ring_nf
  rw [hrew, hsum, show (k : ℝ) * (Real.pi / (k : ℝ)) / 2 = Real.pi / 2 by field_simp [hk_pos.ne'],
    show ((k : ℝ) - 1) * (Real.pi / (k : ℝ)) / 2 + 0 = Real.pi / 2 - Real.pi / (2 * (k : ℝ)) by
      field_simp [hk_pos.ne']; ring,
    show Real.pi / (k : ℝ) / 2 = Real.pi / (2 * (k : ℝ)) by field_simp [hk_pos.ne'],
    Real.sin_pi_div_two, one_mul, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]

private lemma sum_abs_sin_equiDir_sub (k : ℕ) (hk : 3 ≤ k) (ℓ : ℕ) (hℓ : ℓ < k) :
    (∑ m ∈ Finset.range k,
        |Real.sin ((ℓ : ℝ) * Real.pi / (k : ℝ) - (m : ℝ) * Real.pi / (k : ℝ))|) =
      ∑ r ∈ Finset.range k, Real.sin ((r : ℝ) * Real.pi / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : ℓ + 1 ≤ k)]
  conv_rhs => rw [← Finset.sum_range_add_sum_Ico _ (by omega : ℓ + 1 ≤ k)]
  congr 1
  · refine Finset.sum_bij (fun m _ ↦ ℓ - m)
      (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_range] at hm₁ hm₂; omega)
      (fun r hr ↦ ⟨ℓ - r, Finset.mem_range.mpr (by rw [Finset.mem_range] at hr; omega),
        by rw [Finset.mem_range] at hr; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm
    rw [show (ℓ : ℝ) * Real.pi / (k : ℝ) - (m : ℝ) * Real.pi / (k : ℝ) =
      ((ℓ - m : ℕ) : ℝ) * Real.pi / (k : ℝ) by rw [Nat.cast_sub (by omega)]; ring]
    refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [div_le_iff₀ hk_pos]
    have : ((ℓ - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : ℓ - m ≤ k)
    nlinarith [Real.pi_pos]
  · refine Finset.sum_bij (fun m _ ↦ k + ℓ - m)
      (fun m hm ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hm; omega,
        by rw [Finset.mem_Ico] at hm; omega⟩)
      (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
      (fun r hr ↦ ⟨k + ℓ - r, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Ico] at hr; omega,
        by rw [Finset.mem_Ico] at hr; omega⟩, by rw [Finset.mem_Ico] at hr; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Ico] at hm
    rw [show (ℓ : ℝ) * Real.pi / (k : ℝ) - (m : ℝ) * Real.pi / (k : ℝ) =
        -(((m - ℓ : ℕ) : ℝ) * Real.pi / (k : ℝ)) by rw [Nat.cast_sub (by omega)]; ring,
      Real.sin_neg, abs_neg,
      show ((k + ℓ - m : ℕ) : ℝ) * Real.pi / (k : ℝ) =
        Real.pi - ((m - ℓ : ℕ) : ℝ) * Real.pi / (k : ℝ) by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
          field_simp [hk_pos.ne']; ring,
      Real.sin_pi_sub]
    refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [div_le_iff₀ hk_pos]
    have : ((m - ℓ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m - ℓ ≤ k)
    nlinarith [Real.pi_pos]

/-- For `equiDirMeasure k` (`k ≥ 3`), the directional intersection intensity at every atom
`ℓπ/k` equals `(1 / k) cot(π/(2k))` (`Triangles_Final.tex:858-860`). -/
theorem directionalIntensity_equiDir (k : ℕ) (hk : 3 ≤ k) (ℓ : ℕ) (hℓ : ℓ < k) :
    directionalIntensity (equiDirMeasure k) ((ℓ : ℝ) * Real.pi / (k : ℝ)) =
      (1 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ))))⁻¹ := by
  rw [directionalIntensity_def, setIntegral_equiDirMeasure k hk measurableSet_Ico]
  have hterm :
      (∑ m ∈ Finset.range k, (Ico 0 Real.pi).indicator
        (fun θ' ↦ |Real.sin ((ℓ : ℝ) * Real.pi / (k : ℝ) - θ')|) ((m : ℝ) * Real.pi / (k : ℝ))) =
      ∑ m ∈ Finset.range k,
        |Real.sin ((ℓ : ℝ) * Real.pi / (k : ℝ) - (m : ℝ) * Real.pi / (k : ℝ))| :=
    Finset.sum_congr rfl fun m hm ↦ by simp [equiDir_angle_mem_Ico (Finset.mem_range.mp hm)]
  rw [hterm, sum_abs_sin_equiDir_sub k hk ℓ hℓ, sum_sin_equiDir k hk]

/-- Total intersection intensity `λ = (1 / k) cot(π/(2k))` for `equiDirMeasure k` (`k ≥ 3`)
(`Triangles_Final.tex:862`). -/
theorem jointIntersectionIntensity_equiDir (k : ℕ) (hk : 3 ≤ k) :
    jointIntersectionIntensity (equiDirMeasure k) =
      (1 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ))))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [jointIntersectionIntensity_def, setIntegral_equiDirMeasure k hk measurableSet_Ico]
  have hterm :
      (∑ ℓ ∈ Finset.range k, (Ico 0 Real.pi).indicator (directionalIntensity (equiDirMeasure k))
        ((ℓ : ℝ) * Real.pi / (k : ℝ))) =
      ∑ _ℓ ∈ Finset.range k, (1 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ))))⁻¹ :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hℓ_lt := Finset.mem_range.mp hℓ
      simp only [indicator_of_mem (equiDir_angle_mem_Ico hℓ_lt)]
      exact directionalIntensity_equiDir k hk ℓ hℓ_lt
  rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_pos.ne']

/-! ### Rotation count and law-of-sines side lengths -/

/-- Number of admissible rotations `Σ_k(iπ/k) / k = (k - i) / k` (`\eqref{eq:sigma_k}`,
`Triangles_Final.tex:874, 953`). -/
theorem equiDir_rotation_count (k i : ℕ) (hk : 3 ≤ k) (hi1 : 1 ≤ i) :
    (equiDirMeasure k (Ico 0 (Real.pi - (i : ℝ) * Real.pi / (k : ℝ)))).toReal =
      ((k - i : ℕ) : ℝ) / (k : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [equiDirMeasure_apply]
  have hfilt : (Finset.range k).filter (fun ℓ : ℕ ↦ (ℓ : ℝ) * Real.pi / (k : ℝ) ∈
      Ico 0 (Real.pi - (i : ℝ) * Real.pi / (k : ℝ))) = Finset.range (k - i) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, mem_Ico]
    refine ⟨fun ⟨_, _, hlt⟩ ↦ ?_, fun hℓ ↦ ⟨by omega, by positivity, ?_⟩⟩
    · rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hk_pos] at hlt
      have : ((ℓ + i : ℕ) : ℝ) < (k : ℝ) := by rw [Nat.cast_add]; nlinarith [Real.pi_pos]
      have : ℓ + i < k := by exact_mod_cast this
      omega
    · have : ((ℓ + i : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : ℓ + i < k)
      rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hk_pos]; rw [Nat.cast_add] at this
      nlinarith [Real.pi_pos]
  have hsum : (∑ ℓ ∈ Finset.range k, Measure.dirac ((ℓ : ℝ) * Real.pi / (k : ℝ))
      (Ico 0 (Real.pi - (i : ℝ) * Real.pi / (k : ℝ)))) = ((k - i : ℕ) : ℝ≥0∞) := by
    rw [← Finset.card_range (k - i), ← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Ico]; simp [indicator_apply]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr hk_pos.le),
    ENNReal.toReal_natCast]; ring

/-- Second triangle edge length `z₂ = z₁ sin(iπ/k) / sin(jπ/k)` (`Triangles_Final.tex:938`). -/
theorem equiDir_sideLength₂ (z₁ : ℝ) (k i j : ℕ) (hk : 3 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ k - i - 1) :
    sideLength₂ z₁ ((i : ℝ) * Real.pi / (k : ℝ)) (-((j : ℝ) * Real.pi / (k : ℝ))) =
      z₁ * Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) / Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) := by
  have hsin_pos := sin_equiDir_pos (by omega : 0 < k) hj1 (by omega)
  rw [sideLength₂_def, Real.sin_neg]
  field_simp [hsin_pos.ne']

/-- Third triangle edge length `z₃ = z₁ sin((i+j)π/k) / sin(jπ/k)` (`Triangles_Final.tex:939`). -/
theorem equiDir_sideLength₃ (z₁ : ℝ) (k i j : ℕ) (hk : 3 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ k - i - 1) :
    sideLength₃ z₁ ((i : ℝ) * Real.pi / (k : ℝ)) (-((j : ℝ) * Real.pi / (k : ℝ))) =
      z₁ * Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ)) /
        Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) := by
  have hsin_pos := sin_equiDir_pos (by omega : 0 < k) hj1 (by omega)
  rw [sideLength₃_eq_sin_sub z₁ _ _ (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin_pos.ne'),
    Real.sin_neg, neg_neg, Nat.cast_add]
  have hang : (i : ℝ) * Real.pi / (k : ℝ) - -((j : ℝ) * Real.pi / (k : ℝ)) =
      ((i : ℝ) + (j : ℝ)) * Real.pi / (k : ℝ) := by ring
  rw [hang]

/-! ### Theorem 2 (`\label{thm:krichtungen}`): Triangle probability `p_3(G_k)` -/

private lemma equiDirMeasure_restrict_Ico (k : ℕ) (hk : 3 ≤ k) :
    (equiDirMeasure k).restrict (Ico 0 Real.pi) = equiDirMeasure k := by
  ext t ht
  rw [Measure.restrict_apply ht]
  have hdiff : equiDirMeasure k (t \ Ico 0 Real.pi) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (nonDegenerate_equiDirMeasure k hk).support_Ico
  conv_rhs => rw [← measure_inter_add_sdiff t measurableSet_Ico, hdiff, add_zero]

private lemma map_sub_pi_dirac (a : ℝ) :
    (Measure.dirac a).map (fun θ : ℝ ↦ θ - Real.pi) = Measure.dirac (a - Real.pi) := by
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
  by_cases ha : a - Real.pi ∈ s <;> simp [ha]

private lemma map_sub_pi_finset_sum_dirac {ι : Type*} (t : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ t, Measure.dirac (x i)).map (fun θ : ℝ ↦ θ - Real.pi) =
      ∑ i ∈ t, Measure.dirac (x i - Real.pi) := by
  classical
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hm, map_sub_pi_dirac, ih]

private lemma integrable_smul_finset_sum_dirac (c : ℝ) {ι : Type*} (t : Finset ι) (x : ι → ℝ)
    (g : ℝ → ℝ) :
    Integrable g ((ENNReal.ofReal c) • ∑ i ∈ t, Measure.dirac (x i)) :=
  (integrable_finset_sum_measure' t _ fun _ _ ↦ integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top

private lemma setIntegral_periodicDirectionalMeasure_equiDir (k : ℕ) (hk : 3 ≤ k)
    {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ θ in s, f θ ∂(periodicDirectionalMeasure (equiDirMeasure k))) =
      (1 / (k : ℝ)) *
        (∑ c ∈ Finset.range k, s.indicator f ((c : ℝ) * Real.pi / (k : ℝ)) +
         ∑ c ∈ Finset.range k, s.indicator f ((c : ℝ) * Real.pi / (k : ℝ) - Real.pi)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  have hmap :
      (equiDirMeasure k).map (fun θ ↦ θ - Real.pi) =
        (ENNReal.ofReal (1 / (k : ℝ))) •
          ∑ c ∈ Finset.range k, Measure.dirac ((c : ℝ) * Real.pi / (k : ℝ) - Real.pi) := by
    rw [equiDirMeasure_def, Measure.map_smul _ hm.aemeasurable, map_sub_pi_finset_sum_dirac]
  rw [← integral_indicator hs, periodicDirectionalMeasure_def, equiDirMeasure_restrict_Ico k hk,
    integral_add_measure
      (by rw [equiDirMeasure_def]; exact integrable_smul_finset_sum_dirac _ _ _ _)
      (by rw [hmap]; exact integrable_smul_finset_sum_dirac _ _ _ _),
    integral_equiDirMeasure k hk, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hk_pos.le), smul_eq_mul,
    integral_finset_sum_measure' _ _ fun _ _ ↦ integrable_dirac (by simp)]
  simp_rw [integral_dirac]; rw [← mul_add]

private def equiDirIntegrand (k : ℕ) (ϕ₀ ϕ₁ ϕ₂ : ℝ) : ℝ :=
  if ϕ₀ < ϕ₁ then
    (4 / jointIntersectionIntensity (equiDirMeasure k)) *
      Real.sin (ϕ₁ - ϕ₀) * Real.sin (ϕ₁ - ϕ₂) /
        unitTriangleWeightedPerimeter (equiDirMeasure k) ϕ₀ ϕ₁ ϕ₂
  else 0

private def equiDirTerm (k i j : ℕ) : ℝ :=
  (Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) * Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) *
    Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ))) /
  (Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) + Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) +
    Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ)))

private lemma equiDirIntegrand_eval (k m r j : ℕ) (hk : 3 ≤ k) (hm : m < k) (hr : r < k)
    (hmr : m < r) (hj1 : 1 ≤ j) (hj2 : j ≤ k - (r - m) - 1) {ϕ₂ : ℝ}
    (hϕ₂_diff : ϕ₂ - (m : ℝ) * Real.pi / (k : ℝ) = -((j : ℝ) * Real.pi / (k : ℝ)))
    (hϕ₂_lam : directionalIntensity (equiDirMeasure k) ϕ₂ =
      (1 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ))))⁻¹) :
    equiDirIntegrand k ((m : ℝ) * Real.pi / (k : ℝ)) ((r : ℝ) * Real.pi / (k : ℝ)) ϕ₂ =
      4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2 *
        equiDirTerm k (r - m) j := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlt : (m : ℝ) * Real.pi / (k : ℝ) < (r : ℝ) * Real.pi / (k : ℝ) := by
    have : (m : ℝ) < (r : ℝ) := by exact_mod_cast hmr
    rw [div_lt_div_iff_of_pos_right hk_pos]
    nlinarith [Real.pi_pos]
  dsimp only [equiDirIntegrand, equiDirTerm]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, unitTriangleWeightedPerimeter_def]
  have hang_i : (r : ℝ) * Real.pi / (k : ℝ) - (m : ℝ) * Real.pi / (k : ℝ) =
      (((r - m : ℕ) : ℝ) * Real.pi / (k : ℝ)) := by
    rw [Nat.cast_sub hmr.le]; ring
  have hang_ij : (r : ℝ) * Real.pi / (k : ℝ) - ϕ₂ =
      (((r - m + j : ℕ) : ℝ) * Real.pi / (k : ℝ)) := by
    rw [show (r : ℝ) * Real.pi / (k : ℝ) - ϕ₂ = ((r : ℝ) * Real.pi / (k : ℝ) -
      (m : ℝ) * Real.pi / (k : ℝ)) - (ϕ₂ - (m : ℝ) * Real.pi / (k : ℝ)) by ring,
      hang_i, hϕ₂_diff, Nat.cast_add]; ring
  have hlam_r := directionalIntensity_equiDir k hk r hr
  have hlam_m :
      directionalIntensity (equiDirMeasure k) (edgeAngle₃ ((m : ℝ) * Real.pi / (k : ℝ))) =
        (1 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ))))⁻¹ := by
    rw [edgeAngle₃_def, ← directionalIntensity_add_pi, sub_add_cancel]
    exact directionalIntensity_equiDir k hk m hm
  have hs2 := equiDir_sideLength₂ 1 k (r - m) j hk hj1 hj2
  have hs3 := equiDir_sideLength₃ 1 k (r - m) j hk hj1 hj2
  rw [one_mul] at hs2 hs3
  rw [hϕ₂_diff, hang_i, hang_ij, hs2, hs3, hlam_r, hϕ₂_lam, hlam_m,
    jointIntersectionIntensity_equiDir k hk]
  have htan_pos : 0 < Real.tan (Real.pi / (2 * (k : ℝ))) := by
    refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
    rw [div_lt_div_iff₀ (mul_pos zero_lt_two hk_pos) zero_lt_two]
    have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    nlinarith [Real.pi_pos]
  have hij_lt : r - m + j < k := by omega
  have hsin_i := sin_equiDir_pos (by omega : 0 < k) (by omega : 1 ≤ r - m) (by omega)
  have hsin_j := sin_equiDir_pos (by omega : 0 < k) hj1 (by omega)
  have hsin_ij := sin_equiDir_pos (r := r - m + j) (by omega) (by omega) hij_lt
  have halg : ∀ (u a b c t : ℝ), u ≠ 0 → t ≠ 0 → b ≠ 0 → a + b + c ≠ 0 →
      (4 / ((1 / u) * t⁻¹)) * a * c /
          ((1 / u) * t⁻¹ + (1 / u) * t⁻¹ * (a / b) + (1 / u) * t⁻¹ * (c / b)) =
        4 * u ^ 2 * t ^ 2 * ((a * b * c) / (a + b + c)) := by
    intro u a b c t hu ht hb hsum
    rw [show (1 / u) * t⁻¹ + (1 / u) * t⁻¹ * (a / b) + (1 / u) * t⁻¹ * (c / b) =
      (1 / u) * t⁻¹ * ((a + b + c) / b) by field_simp; ring]
    field_simp
  exact halg (k : ℝ) _ _ _ _ hk_pos.ne' htan_pos.ne' hsin_j.ne' (by linarith)

private lemma equiDir_inner_integral_pair (k m r : ℕ) (hk : 3 ≤ k) (hm : m < k) (hr : r < k)
    (hmr : m < r) :
    (∫ ϕ₂ in Ioo ((r : ℝ) * Real.pi / (k : ℝ) - Real.pi) ((m : ℝ) * Real.pi / (k : ℝ)),
        equiDirIntegrand k ((m : ℝ) * Real.pi / (k : ℝ)) ((r : ℝ) * Real.pi / (k : ℝ)) ϕ₂
        ∂(periodicDirectionalMeasure (equiDirMeasure k))) =
      (1 / (k : ℝ)) * (4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2) *
        ∑ j ∈ Finset.Icc 1 (k - (r - m) - 1), equiDirTerm k (r - m) j := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let I : Set ℝ := Ioo ((r : ℝ) * Real.pi / (k : ℝ) - Real.pi) ((m : ℝ) * Real.pi / (k : ℝ))
  let F : ℝ → ℝ := equiDirIntegrand k ((m : ℝ) * Real.pi / (k : ℝ)) ((r : ℝ) * Real.pi / (k : ℝ))
  let C : ℝ := 4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2
  rw [setIntegral_periodicDirectionalMeasure_equiDir k hk measurableSet_Ioo]
  change (1 / (k : ℝ)) *
      (∑ c ∈ Finset.range k, I.indicator F ((c : ℝ) * Real.pi / (k : ℝ)) +
       ∑ c ∈ Finset.range k, I.indicator F ((c : ℝ) * Real.pi / (k : ℝ) - Real.pi)) =
    (1 / (k : ℝ)) * C * ∑ j ∈ Finset.Icc 1 (k - (r - m) - 1), equiDirTerm k (r - m) j
  have hsum1 : (∑ c ∈ Finset.range k, I.indicator F ((c : ℝ) * Real.pi / (k : ℝ))) =
      ∑ j ∈ Finset.Icc 1 m, C * equiDirTerm k (r - m) j := by
    rw [← Finset.sum_subset (s₁ := Finset.range m) (s₂ := Finset.range k)
      (fun c hc ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hc; omega))
      (fun c _ hnot ↦ indicator_of_notMem (fun hmem ↦ by
        rw [Finset.mem_range, not_lt] at hnot
        have : (c : ℝ) * Real.pi / (k : ℝ) < (m : ℝ) * Real.pi / (k : ℝ) := hmem.2
        rw [div_lt_div_iff_of_pos_right hk_pos] at this
        nlinarith [Real.pi_pos, (show (m : ℝ) ≤ (c : ℝ) by exact_mod_cast hnot)]) _)]
    refine Finset.sum_bij (fun c _ ↦ m - c)
      (fun c hc ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hc; omega,
        by rw [Finset.mem_range] at hc; omega⟩)
      (fun c₁ hc₁ c₂ hc₂ h ↦ by rw [Finset.mem_range] at hc₁ hc₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun c hc ↦ ?_)
    rw [Finset.mem_range] at hc
    rw [indicator_of_mem (show (c : ℝ) * Real.pi / (k : ℝ) ∈ I from ⟨by
      have := (equiDir_angle_mem_Ico hr).2; have : 0 ≤ (c : ℝ) * Real.pi / (k : ℝ) := by positivity
      linarith, by rw [div_lt_div_iff_of_pos_right hk_pos]; gcongr⟩)]
    exact equiDirIntegrand_eval k m r (m - c) hk hm hr hmr (by omega) (by omega)
      (by rw [Nat.cast_sub hc.le]; ring) (directionalIntensity_equiDir k hk c (by omega))
  have hsum2 : (∑ c ∈ Finset.range k, I.indicator F ((c : ℝ) * Real.pi / (k : ℝ) - Real.pi)) =
      ∑ j ∈ Finset.Icc (m + 1) (k - (r - m) - 1), C * equiDirTerm k (r - m) j := by
    rw [← Finset.sum_subset (s₁ := Finset.Ico (r + 1) k) (s₂ := Finset.range k)
      (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hc).2)
      (fun c hc hnot ↦ indicator_of_notMem (fun hmem ↦ by
        rw [Finset.mem_range] at hc; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
        rcases hnot with hle | hk'
        · have : (r : ℝ) * Real.pi / (k : ℝ) < (c : ℝ) * Real.pi / (k : ℝ) := by linarith [hmem.1]
          rw [div_lt_div_iff_of_pos_right hk_pos] at this
          nlinarith [Real.pi_pos, (show (c : ℝ) ≤ (r : ℝ) by exact_mod_cast (by omega : c ≤ r))]
        · omega) _)]
    refine Finset.sum_bij (fun c _ ↦ m + k - c)
      (fun c hc ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hc; omega,
        by rw [Finset.mem_Ico] at hc; omega⟩)
      (fun c₁ hc₁ c₂ hc₂ h ↦ by rw [Finset.mem_Ico] at hc₁ hc₂; omega)
      (fun j hj ↦ ⟨m + k - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun c hc ↦ ?_)
    rw [Finset.mem_Ico] at hc
    rw [indicator_of_mem (show (c : ℝ) * Real.pi / (k : ℝ) - Real.pi ∈ I from ⟨by
      have : (r : ℝ) * Real.pi / (k : ℝ) < (c : ℝ) * Real.pi / (k : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hk_pos]; gcongr; exact hc.1
      linarith, by linarith [(equiDir_angle_mem_Ico hc.2).2,
        show (0 : ℝ) ≤ (m : ℝ) * Real.pi / (k : ℝ) by positivity]⟩)]
    refine equiDirIntegrand_eval k m r (m + k - c) hk hm hr hmr (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega), Nat.cast_add]; field_simp [hk_pos.ne']; ring)
      (by rw [← directionalIntensity_add_pi, sub_add_cancel]
          exact directionalIntensity_equiDir k hk c hc.2)
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (k - (r - m) - 1)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hunion :
      Finset.Icc 1 m ∪ Finset.Icc (m + 1) (k - (r - m) - 1) = Finset.Icc 1 (k - (r - m) - 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsum1, hsum2, ← Finset.sum_union hdisj, hunion, ← Finset.mul_sum]; ring

/-- Theorem 2 (`\label{thm:krichtungen}`, `Triangles_Final.tex:379-384`): exact formula for the
triangle probability `p_3(G_k)` in a Poisson line tessellation with `k ≥ 3` equispaced
directions. -/
theorem triangleProb_equiDir (k : ℕ) (hk : 3 ≤ k) :
    triangleProb (equiDirMeasure k) =
      (4 / (k : ℝ)) * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2 *
        ∑ i ∈ Finset.Icc 1 (k - 2), ((k - i : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc 1 (k - i - 1),
            (Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) * Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) *
              Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ))) /
            (Real.sin ((i : ℝ) * Real.pi / (k : ℝ)) + Real.sin ((j : ℝ) * Real.pi / (k : ℝ)) +
              Real.sin (((i + j : ℕ) : ℝ) * Real.pi / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [triangleProb_def, setIntegral_equiDirMeasure k hk measurableSet_Ico]
  have houter :
      (∑ m ∈ Finset.range k, (Ico 0 Real.pi).indicator
        (fun ϕ₀ ↦ ∫ ϕ₁ in Ico 0 Real.pi, ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
          equiDirIntegrand k ϕ₀ ϕ₁ ϕ₂ ∂(periodicDirectionalMeasure (equiDirMeasure k))
          ∂(equiDirMeasure k)) ((m : ℝ) * Real.pi / (k : ℝ))) =
        ∑ m ∈ Finset.range k, (1 / (k : ℝ)) * ∑ r ∈ Finset.Ico (m + 1) k,
          (1 / (k : ℝ)) * (4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2) *
            ∑ j ∈ Finset.Icc 1 (k - (r - m) - 1), equiDirTerm k (r - m) j := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [indicator_of_mem (equiDir_angle_mem_Ico hm),
      setIntegral_equiDirMeasure k hk measurableSet_Ico]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.Ico (m + 1) k) (s₂ := Finset.range k)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)
      (fun r hr hnot ↦ by
        rw [Finset.mem_range] at hr; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
        rw [indicator_of_mem (equiDir_angle_mem_Ico hr)]
        have : r ≤ m := by omega
        have hnlt : ¬ ((m : ℝ) * Real.pi / (k : ℝ) < (r : ℝ) * Real.pi / (k : ℝ)) := by
          rw [not_lt]; gcongr
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hnlt))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    rw [indicator_of_mem (equiDir_angle_mem_Ico hr.2)]
    exact equiDir_inner_integral_pair k m r hk hm hr.2 hr.1
  change (1 / (k : ℝ)) * (∑ m ∈ Finset.range k, (Ico 0 Real.pi).indicator
    (fun ϕ₀ ↦ ∫ ϕ₁ in Ico 0 Real.pi, ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) ϕ₀,
      equiDirIntegrand k ϕ₀ ϕ₁ ϕ₂ ∂(periodicDirectionalMeasure (equiDirMeasure k))
      ∂(equiDirMeasure k)) ((m : ℝ) * Real.pi / (k : ℝ))) = _
  rw [houter]
  let S : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.Icc 1 (k - i - 1), equiDirTerm k i j
  have hSk : S (k - 1) = 0 := by
    dsimp only [S]
    rw [show Finset.Icc 1 (k - (k - 1) - 1) = ∅ by ext; simp; omega, Finset.sum_empty]
  have hpull :
      (∑ m ∈ Finset.range k, (1 / (k : ℝ)) * ∑ r ∈ Finset.Ico (m + 1) k,
        (1 / (k : ℝ)) * (4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2) * S (r - m)) =
      (1 / (k : ℝ)) ^ 2 * (4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2) *
        ∑ m ∈ Finset.range k, ∑ r ∈ Finset.Ico (m + 1) k, S (r - m) := by
    simp_rw [← Finset.mul_sum]; ring
  rw [hpull]
  have hreindex_m : ∀ m ∈ Finset.range k,
      (∑ r ∈ Finset.Ico (m + 1) k, S (r - m)) =
        ∑ i ∈ Finset.Icc 1 (k - 2), if m < k - i then S i else 0 := by
    intro m hm; rw [Finset.mem_range] at hm
    have hbij : (∑ r ∈ Finset.Ico (m + 1) k, S (r - m)) = ∑ i ∈ Finset.Icc 1 (k - 1 - m), S i :=
      Finset.sum_bij (fun r _ ↦ r - m)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hr; omega,
          by rw [Finset.mem_Ico] at hr; omega⟩)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun i hi ↦ ⟨m + i, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
          by rw [Finset.mem_Icc] at hi; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    rw [hbij]
    by_cases hm0 : m = 0
    · subst hm0
      have hIcc : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show k - 1 - 0 = k - 1 by omega, hIcc,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hSk, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Finset.mem_Icc] at hi; omega) h).symm
    · rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (k - 1 - m)) (s₂ := Finset.Icc 1 (k - 2))
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun i hi hnot ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by
          rw [Finset.mem_Icc] at hi ⊢; omega) hnot)]
      exact Finset.sum_congr rfl fun i hi ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Finset.mem_Icc] at hi; omega) h).symm
  rw [Finset.sum_congr rfl hreindex_m, Finset.sum_comm]
  have hsum_i :
      (∑ i ∈ Finset.Icc 1 (k - 2), ∑ m ∈ Finset.range k, if m < k - i then S i else 0) =
        ∑ i ∈ Finset.Icc 1 (k - 2), ((k - i : ℕ) : ℝ) * S i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [← Finset.sum_subset (s₁ := Finset.range (k - i)) (s₂ := Finset.range k)
      (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
      (fun m _ hnot ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.not.mp hnot)),
      Finset.sum_congr rfl (fun m hm ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hm) h), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_i]
  let t : ℝ := Real.tan (Real.pi / (2 * (k : ℝ)))
  have hconst : (1 / (k : ℝ)) * (1 / (k : ℝ)) ^ 2 * (4 * (k : ℝ) ^ 2 * t ^ 2) =
      (4 / (k : ℝ)) * t ^ 2 := by field_simp [hk_pos.ne']
  change (1 / (k : ℝ)) * ((1 / (k : ℝ)) ^ 2 * (4 * (k : ℝ) ^ 2 * t ^ 2) *
      ∑ i ∈ Finset.Icc 1 (k - 2), ((k - i : ℕ) : ℝ) * S i) = _
  rw [← mul_assoc, ← mul_assoc, hconst]; rfl

/-! ### Exact values for `k = 3, 4, 5, 6` (Table `\label{tab:values_p3}`) -/

private lemma tan_pi_div_eight_sq : Real.tan (Real.pi / 8) ^ 2 = 3 - 2 * Real.sqrt 2 := by
  have hpos : 0 < Real.tan (Real.pi / 8) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have htwo := Real.tan_two_mul (x := Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four] at htwo
  have hne : 1 - Real.tan (Real.pi / 8) ^ 2 ≠ 0 := by
    intro h0; rw [h0, div_zero] at htwo; norm_num at htwo
  have heq : 1 - Real.tan (Real.pi / 8) ^ 2 = 2 * Real.tan (Real.pi / 8) := by
    field_simp [hne] at htwo; linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by nlinarith
  rw [ht]; nlinarith

private lemma tan_pi_div_twelve_sq : Real.tan (Real.pi / 12) ^ 2 = 7 - 4 * Real.sqrt 3 := by
  have hpos : 0 < Real.tan (Real.pi / 12) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have htwo := Real.tan_two_mul (x := Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.tan_pi_div_six] at htwo
  have hne : 1 - Real.tan (Real.pi / 12) ^ 2 ≠ 0 := by
    intro h0; rw [h0, div_zero] at htwo
    have : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq : 1 - Real.tan (Real.pi / 12) ^ 2 = 2 * Real.sqrt 3 * Real.tan (Real.pi / 12) := by
    field_simp [hne, hsqrt3_pos.ne'] at htwo; linarith
  have ht : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by nlinarith
  rw [ht]; nlinarith

/-- Exact value `p_3(G_3) = 2 / 9` (`\label{tab:values_p3}`, `Triangles_Final.tex:397`). -/
theorem triangleProb_equiDir_three : triangleProb (equiDirMeasure 3) = 2 / 9 := by
  rw [triangleProb_equiDir 3 (by omega)]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  norm_num [Finset.Icc_self, Real.tan_pi_div_six, hsin2, Real.sin_pi_div_three]
  field_simp [hsqrt3_pos.ne']; nlinarith

/-- Exact value `p_3(G_4) = 4(5√2 - 7)` (`\label{tab:values_p3}`, `Triangles_Final.tex:397`). -/
theorem triangleProb_equiDir_four :
    triangleProb (equiDirMeasure 4) = 4 * (5 * Real.sqrt 2 - 7) := by
  rw [triangleProb_equiDir 4 (by omega)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin2 : Real.sin (2 * Real.pi / 4) = 1 := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [← Real.sin_pi_sub, show Real.pi - 3 * Real.pi / 4 = Real.pi / 4 by ring,
      Real.sin_pi_div_four]
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h11 : Finset.Icc 1 1 = {1} := by decide
  norm_num [show 2 * (4 : ℝ) = 8 by norm_num]
  rw [tan_pi_div_eight_sq, h12, Finset.sum_pair (by norm_num)]
  norm_num [h12, h11, hsin3, hsin2, Real.sin_pi_div_four]
  have hden : Real.sqrt 2 + 1 ≠ 0 := by positivity
  rw [show Real.sqrt 2 / 2 + 1 + Real.sqrt 2 / 2 = Real.sqrt 2 + 1 by ring,
    show 1 + Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 + 1 by ring]
  have hval : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) / (Real.sqrt 2 + 1) = (Real.sqrt 2 - 1) / 2 := by
    rw [div_eq_iff hden]; nlinarith
  rw [hval]; nlinarith

/-- Exact value `p_3(G_5) = 32 / √5 - 14` (`\label{tab:values_p3}`, `Triangles_Final.tex:397`). -/
theorem triangleProb_equiDir_five :
    triangleProb (equiDirMeasure 5) = 32 / Real.sqrt 5 - 14 := by
  rw [triangleProb_equiDir 5 (by omega)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsin1_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin1_sq : Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5); rw [hcos] at h1; nlinarith
  have hsin2 : Real.sin (2 * Real.pi / 5) = Real.sin (Real.pi / 5) * ((1 + Real.sqrt 5) / 2) := by
    have h2 := Real.sin_two_mul (Real.pi / 5)
    rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, hcos] at h2; linarith
  have hsin3 : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have hsin4 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have htan_sq : Real.tan (Real.pi / 10) ^ 2 = (5 - 2 * Real.sqrt 5) / 5 := by
    have hcos_dbl := Real.cos_two_mul (Real.pi / 10)
    rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring, hcos] at hcos_dbl
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 10)
    rw [Real.tan_eq_sin_div_cos, div_pow,
      (by linarith : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8),
      (by linarith : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8),
      div_eq_iff (by positivity)]
    nlinarith
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h11 : Finset.Icc 1 1 = {1} := by decide
  norm_num [show 2 * (5 : ℝ) = 10 by norm_num]
  rw [htan_sq, h13, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
  norm_num [h13, h12, h11, hsin4, hsin3]
  set s1 := Real.sin (Real.pi / 5)
  set s2 := Real.sin (2 * Real.pi / 5)
  have hA : (s1 * s1 * s2) / (s1 + s1 + s2) = (Real.sqrt 5 - 1) / 8 := by
    have hnum : s1 * s1 * s2 = s1 * (s1 ^ 2 * ((1 + Real.sqrt 5) / 2)) := by rw [hsin2]; ring
    have hden : s1 + s1 + s2 = s1 * (2 + (1 + Real.sqrt 5) / 2) := by rw [hsin2]; ring
    rw [hnum, hden, div_eq_iff (mul_ne_zero hsin1_pos.ne' (by positivity)),
      show s1 ^ 2 = (10 - 2 * Real.sqrt 5) / 16 from hsin1_sq,
      mul_left_comm ((Real.sqrt 5 - 1) / 8) s1]
    congr 1; nlinarith [hsq5]
  have hB : (s1 * s2 * s2) / (s1 + s2 + s2) = (3 * Real.sqrt 5 - 5) / 8 := by
    have hnum : s1 * s2 * s2 = s1 * (s1 ^ 2 * ((1 + Real.sqrt 5) / 2) ^ 2) := by rw [hsin2]; ring
    have hden : s1 + s2 + s2 = s1 * (1 + 2 * ((1 + Real.sqrt 5) / 2)) := by rw [hsin2]; ring
    rw [hnum, hden, div_eq_iff (mul_ne_zero hsin1_pos.ne' (by positivity)),
      show s1 ^ 2 = (10 - 2 * Real.sqrt 5) / 16 from hsin1_sq,
      mul_left_comm ((3 * Real.sqrt 5 - 5) / 8) s1]
    congr 1; nlinarith [hsq5]
  rw [show s1 * s2 * s1 / (s1 + s2 + s1) = s1 * s1 * s2 / (s1 + s1 + s2) by ring,
    show s2 * s1 * s1 / (s2 + s1 + s1) = s1 * s1 * s2 / (s1 + s1 + s2) by ring,
    show s2 * s1 * s2 / (s2 + s1 + s2) = s1 * s2 * s2 / (s1 + s2 + s2) by ring,
    show s2 * s2 * s1 / (s2 + s2 + s1) = s1 * s2 * s2 / (s1 + s2 + s2) by ring, hA, hB]
  have hcu5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  field_simp [hsqrt5_pos.ne']; ring_nf; rw [hcu5, hsq5]; ring

/-- Exact value `p_3(G_6) = (4 / 3)(70√3 - 121)` (`\label{tab:values_p3}`,
`Triangles_Final.tex:397`). -/
theorem triangleProb_equiDir_six :
    triangleProb (equiDirMeasure 6) = (4 / 3) * (70 * Real.sqrt 3 - 121) := by
  rw [triangleProb_equiDir 6 (by omega)]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin2 : Real.sin (2 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hsin3 : Real.sin (3 * Real.pi / 6) = 1 := by
    rw [show 3 * Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin4 : Real.sin (4 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_sub, show Real.pi - 4 * Real.pi / 6 = Real.pi / 3 by ring,
      Real.sin_pi_div_three]
  have hsin5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [← Real.sin_pi_sub, show Real.pi - 5 * Real.pi / 6 = Real.pi / 6 by ring,
      Real.sin_pi_div_six]
  have h14 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h11 : Finset.Icc 1 1 = {1} := by decide
  norm_num [show 2 * (6 : ℝ) = 12 by norm_num]
  rw [tan_pi_div_twelve_sq, h14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by norm_num)]
  norm_num [h14, h13, h12, h11, hsin5, hsin4, hsin3, hsin2]
  set v := Real.sqrt 3 / 2
  have ha : (1 / 4 * v) / (1 + v) = (2 * Real.sqrt 3 - 3) / 4 := by
    dsimp only [v]; rw [div_eq_iff (by positivity)]; nlinarith
  have hb : (1 / 2 * v) / (3 / 2 + v) = (Real.sqrt 3 - 1) / 4 := by
    dsimp only [v]; rw [div_eq_iff (by positivity)]; nlinarith
  have hc : (v * v * v) / (Real.sqrt 3 + v) = 1 / 4 := by
    have hv : v ≠ 0 := by dsimp only [v]; positivity
    rw [show Real.sqrt 3 + v = 3 * v by dsimp only [v]; ring,
      show (v * v * v) / (3 * v) = v ^ 2 / 3 by field_simp]
    dsimp only [v]; nlinarith
  rw [show 1 / 2 * v * (1 / 2) / (1 / 2 + v + 1 / 2) = 1 / 4 * v / (1 + v) by ring,
    show v * (1 / 2) * (1 / 2) / (v + 1 / 2 + 1 / 2) = 1 / 4 * v / (1 + v) by ring,
    show 1 / 2 * v / (1 / 2 + v + 1) = (1 / 2 * v) / (3 / 2 + v) by ring,
    show v * (1 / 2) / (v + 1 / 2 + 1) = (1 / 2 * v) / (3 / 2 + v) by ring,
    show v * (1 / 2) / (v + 1 + 1 / 2) = (1 / 2 * v) / (3 / 2 + v) by ring,
    show v * (1 / 2) / (1 + v + 1 / 2) = (1 / 2 * v) / (3 / 2 + v) by ring, ha, hb, hc]
  nlinarith

end Papers.arxiv_2209_14121

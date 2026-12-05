module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.LocalSmoothnessAndSafety
public import Papers.arxiv_2207_10415.StochasticOracle

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Step-Size Lower Bounds and Keeping Distance from the Boundary

Formalization of Section 4.1 (`\label{lemma:gamma}`, `\label{lemma:keeping_distance}`,
`\label{fact:alpha_prod}`) and Appendices D.2–D.3 (`\label{Appentix:Proof_fact:alpha_prod}`,
`\label{Appendix:5}`) of `arXiv:2207.10415` (`ExtendedLogBarriers.tex`): adaptive step-size lower
bounds, near-boundary subset product monotonicity, active-block telescoping, deterministic and
high-probability keeping-distance invariants, and a `Fin 2` witness.

## Main declarations

- `gammaLowerConst`, `stepSafetyBound_le_of_M_le`, `norm_lbGradEst_le`,
  `adaptiveGamma_ge_gammaLowerConst_mul`, `probReal_adaptiveGamma_ge`
- `smallSlackSet`, `boundaryBarC`, `boundaryConstC`, `prod_neg_con_step_ge_of_smallSlack`,
  `prod_neg_con_step_ge_smallSlackSet`
- `prod_smallSlackSet_ge_of_block`, `min_neg_con_ge_of_block`, `forall_alphaLow_ge_of_good`,
  `probReal_keeping_distance_ge`, `exists_keepingDistance_constants_witness`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{lemma:gamma}`, `\label{eq:C}`, `\label{Appendix:5}`,
  L436–445, L1685–1739): `gammaLowerConst`, `adaptiveGamma_ge_gammaLowerConst_mul`,
  `probReal_adaptiveGamma_ge`.
- `ExtendedLogBarriers.tex` (`\label{fact:alpha_prod}`, `\label{Appentix:Proof_fact:alpha_prod}`,
  L474–482, L1634–1683): `smallSlackSet`, `boundaryBarC`, `prod_neg_con_step_ge_of_smallSlack`,
  `prod_neg_con_step_ge_smallSlackSet`.
- `ExtendedLogBarriers.tex` (`\label{lemma:keeping_distance}`, L455–522): `boundaryConstC`,
  `prod_smallSlackSet_ge_of_block`, `min_neg_con_ge_of_block`, `forall_alphaLow_ge_of_good`,
  `probReal_keeping_distance_ge`.

## Formalization notes

- Appendix `\label{Appendix:5}` (L1737) displays an extraneous factor `η` in the numerator of `C`
  compared to `\label{eq:C}` (L439–440); `gammaLowerConst` matches `\label{eq:C}` so
  `gammaLowerConst * η ≤ adaptiveGamma`.
- `\label{fact:alpha_prod}` and `\label{Appentix:Proof_fact:alpha_prod}` (L480–481, L1641,
  L1655–1682) set `bar c = l / (K * (2 * m + 1))` and claim `‖A‖ ≥ (2 * m + 1) * K / η`,
  `‖B‖ ≤ (2 * m + 1) * K / η`, and `∏ i ∈ s, (-fⁱ) ≤ ∏ i ∈ s, (-fⁱ₊)` for arbitrary supersets
  `s ⊇ smallSlackSet P η x`, even though constraints in `s \ smallSlackSet P η x` may lie
  outside `approxActiveSet ρ x` and incur `3 * K / η` estimator difference while contributing
  `0` to `⟪A, sx⟫_ℝ`. Using `boundaryBarC l K m := l / (K * (2 * m + 1 + 2 * (m - 1)))` makes
  `prod_neg_con_step_ge_of_smallSlack` hold unconditionally for all `s ⊇ smallSlackSet P η x`
  under `η ≤ ρ` and `∀ i, L i ≤ K`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Step-Size Lower Bound (`lemma:gamma`, `eq:C`) -/

section StepSizeLowerBound

/-- Positive factor `C` in the adaptive step-size lower bound `C * η ≤ γ_t` (`eq:C`). -/
noncomputable def gammaLowerConst (m : ℕ) (c K M η : ℝ) : ℝ :=
  (c / (2 * K ^ 2 * (1 + (m : ℝ) / c))) /
    max (4 + 5 * M * c * η / K ^ 2) (1 + Real.sqrt (M * c * η / (4 * K ^ 2)))

/-- Definitional unfolding of `gammaLowerConst`. -/
theorem gammaLowerConst_def (m : ℕ) (c K M : ℝ) :
    gammaLowerConst m c K M = fun η ↦
      (c / (2 * K ^ 2 * (1 + (m : ℝ) / c))) /
        max (4 + 5 * M * c * η / K ^ 2) (1 + Real.sqrt (M * c * η / (4 * K ^ 2))) := rfl

@[simp, grind =]
theorem gammaLowerConst_apply (m : ℕ) (c K M η : ℝ) :
    gammaLowerConst m c K M η =
      (c / (2 * K ^ 2 * (1 + (m : ℝ) / c))) /
        max (4 + 5 * M * c * η / K ^ 2) (1 + Real.sqrt (M * c * η / (4 * K ^ 2))) := rfl

/-- Positivity of `gammaLowerConst` when `0 < c`, `0 < K`, `0 ≤ M`, and `0 ≤ η`. -/
theorem gammaLowerConst_pos {m : ℕ} {c K M η : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hM : 0 ≤ M) (hη : 0 ≤ η) : 0 < gammaLowerConst m c K M η := by
  rw [gammaLowerConst_apply]
  exact div_pos (div_pos hc (by positivity)) (lt_max_of_lt_left (by positivity))

/-- Nonnegativity of `gammaLowerConst` whenever `0 ≤ c`. -/
theorem gammaLowerConst_nonneg {m : ℕ} {c K M η : ℝ} (hc : 0 ≤ c) :
    0 ≤ gammaLowerConst m c K M η := by
  rw [gammaLowerConst_apply]
  exact div_nonneg (div_nonneg hc (by positivity)) ((le_max_right _ _).trans' (by positivity))

/-- Antitonicity of `stepSafetyBound` in `M` for `0 ≤ alpha` and `0 < M₁ ≤ M₂`. -/
theorem stepSafetyBound_le_of_M_le {alpha theta M₁ M₂ : ℝ} (hα : 0 ≤ alpha) (hM₁ : 0 < M₁)
    (hM : M₁ ≤ M₂) : stepSafetyBound alpha theta M₂ ≤ stepSafetyBound alpha theta M₁ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [stepSafetyBound_apply]
  · rw [stepSafetyBound_apply, stepSafetyBound_apply]
    have hden : 0 < 2 * |theta| + Real.sqrt (alpha * M₁) :=
      add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hα_pos hM₁))
    exact div_le_div_of_nonneg_left hα_pos.le hden
      (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM hα_pos.le)))

/-- Norm bound `‖lbGradEst η g₀ gCon barAlpha‖ ≤ K * (1 + m / c)` when `c * η ≤ barAlpha i`
and `‖g₀‖, ‖gCon i‖ ≤ K`. -/
theorem norm_lbGradEst_le {d m : ℕ} {η c K : ℝ} {g₀ : EuclideanSpace ℝ (Fin d)}
    {gCon : Fin m → EuclideanSpace ℝ (Fin d)} {barAlpha : Fin m → ℝ}
    (hη : 0 < η) (hc : 0 < c) (hg₀ : ‖g₀‖ ≤ K) (hgCon : ∀ i, ‖gCon i‖ ≤ K)
    (hα : ∀ i, c * η ≤ barAlpha i) :
    ‖lbGradEst η g₀ gCon barAlpha‖ ≤ K * (1 + (m : ℝ) / c) := by
  rw [lbGradEst_apply]
  have hcη : 0 < c * η := mul_pos hc hη
  have hterm : ∀ i : Fin m, η * ‖(barAlpha i)⁻¹ • gCon i‖ ≤ K / c := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hcη (hα i)).le)]
    calc η * ((barAlpha i)⁻¹ * ‖gCon i‖)
        ≤ η * ((c * η)⁻¹ * K) := mul_le_mul_of_nonneg_left
          (mul_le_mul (inv_anti₀ hcη (hα i)) (hgCon i) (norm_nonneg _) (inv_nonneg.mpr hcη.le))
          hη.le
      _ = K / c := by field_simp [hc.ne', hη.ne']
  have hsum : ‖η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i‖ ≤ (m : ℝ) * (K / c) := by
    rw [norm_smul, Real.norm_of_nonneg hη.le]
    calc η * ‖∑ i : Fin m, (barAlpha i)⁻¹ • gCon i‖
        ≤ η * ∑ i : Fin m, ‖(barAlpha i)⁻¹ • gCon i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hη.le
      _ = ∑ i : Fin m, η * ‖(barAlpha i)⁻¹ • gCon i‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ _i : Fin m, K / c := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (m : ℝ) * (K / c) := by simp
  calc ‖g₀ + η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i‖
      ≤ ‖g₀‖ + ‖η • ∑ i : Fin m, (barAlpha i)⁻¹ • gCon i‖ := norm_add_le _ _
    _ ≤ K + (m : ℝ) * (K / c) := add_le_add hg₀ hsum
    _ = K * (1 + (m : ℝ) / c) := by ring

/-- **Step-size lower bound (`lemma:gamma`, deterministic core)**: under `c * η ≤ alphaLow i`,
`|thetaHat i| ≤ K`, and `‖g‖ ≤ K * (1 + m / c)`, we have
`gammaLowerConst m c K Mmax η * η ≤ adaptiveGamma η M₀ M alphaLow thetaHat g`. -/
theorem adaptiveGamma_ge_gammaLowerConst_mul {d m : ℕ} [NeZero m]
    {η c K M₀ Mmax : ℝ} {M alphaLow thetaHat : Fin m → ℝ} {g : EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hc : 0 < c) (hK : 0 < K) (hM₀_pos : 0 < M₀) (hM₀_le : M₀ ≤ Mmax)
    (hM_pos : ∀ i, 0 < M i) (hM_le : ∀ i, M i ≤ Mmax)
    (hα : ∀ i, c * η ≤ alphaLow i) (hθ : ∀ i, |thetaHat i| ≤ K)
    (hg : ‖g‖ ≤ K * (1 + (m : ℝ) / c)) :
    gammaLowerConst m c K Mmax η * η ≤ adaptiveGamma η M₀ M alphaLow thetaHat g := by
  have hcη : 0 < c * η := mul_pos hc hη
  have hα_pos : ∀ i, 0 < alphaLow i := fun i ↦ lt_of_lt_of_le hcη (hα i)
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le hM₀_pos hM₀_le
  set m2 := localSmoothConst η M₀ M alphaLow thetaHat
  have hm2_pos : 0 < m2 :=
    localSmoothConst_pos hM₀_pos hη.le (fun i ↦ (hM_pos i).le) hα_pos
  have hsum1 : ∑ i : Fin m, M i / alphaLow i ≤ (m : ℝ) * (Mmax / (c * η)) :=
    (Finset.sum_le_sum fun i _ ↦ div_le_div₀ hMmax_pos.le (hM_le i) hcη (hα i)).trans_eq (by simp)
  have hsum2 : ∑ i : Fin m, (thetaHat i) ^ 2 / (alphaLow i) ^ 2 ≤
      (m : ℝ) * (K ^ 2 / (c * η) ^ 2) :=
    (Finset.sum_le_sum fun i _ ↦ div_le_div₀ (sq_nonneg K)
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hθ i) 2)
      (sq_pos_of_pos hcη) (pow_le_pow_left₀ hcη.le (hα i) 2)).trans_eq (by simp)
  have hm2_le : m2 ≤ (1 + 10 * (m : ℝ) / c) * Mmax + 8 * (m : ℝ) * K ^ 2 / (c ^ 2 * η) := by
    dsimp only [m2]; rw [localSmoothConst_apply]
    have h1 := (mul_le_mul_of_nonneg_left hsum1 (by positivity : 0 ≤ 10 * η)).trans_eq
      (by field_simp [hc.ne', hη.ne'] : 10 * η * ((m : ℝ) * (Mmax / (c * η))) =
        10 * (m : ℝ) / c * Mmax)
    have h2 := (mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ 8 * η)).trans_eq
      (by field_simp [hc.ne', hη.ne'] : 8 * η * ((m : ℝ) * (K ^ 2 / (c * η) ^ 2)) =
        8 * (m : ℝ) * K ^ 2 / (c ^ 2 * η))
    linarith
  have hm2_le_den : m2 ≤
      (2 * K ^ 2 * (1 + (m : ℝ) / c) * (4 + 5 * Mmax * c * η / K ^ 2)) / (c * η) := by
    have hdiff : (2 * K ^ 2 * (1 + (m : ℝ) / c) * (4 + 5 * Mmax * c * η / K ^ 2)) / (c * η) -
        ((1 + 10 * (m : ℝ) / c) * Mmax + 8 * (m : ℝ) * K ^ 2 / (c ^ 2 * η)) =
        8 * K ^ 2 / (c * η) + 9 * Mmax := by field_simp [hc.ne', hη.ne', hK.ne']; ring
    linarith [show 0 ≤ 8 * K ^ 2 / (c * η) + 9 * Mmax by positivity]
  have hm2_inv_ge :
      (c / (2 * K ^ 2 * (1 + (m : ℝ) / c))) / (4 + 5 * Mmax * c * η / K ^ 2) * η ≤ m2⁻¹ := by
    rw [show (c / (2 * K ^ 2 * (1 + (m : ℝ) / c))) / (4 + 5 * Mmax * c * η / K ^ 2) * η =
      ((2 * K ^ 2 * (1 + (m : ℝ) / c) * (4 + 5 * Mmax * c * η / K ^ 2)) / (c * η))⁻¹ by
      field_simp [hc.ne', hη.ne', hK.ne']]
    exact inv_anti₀ hm2_pos hm2_le_den
  have hC_le_first : gammaLowerConst m c K Mmax η * η ≤ m2⁻¹ := by
    refine le_trans ?_ hm2_inv_ge
    rw [gammaLowerConst_apply]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < 4 + 5 * Mmax * c * η / K ^ 2) (le_max_left _ _)) hη.le
  by_cases hg0 : g = 0
  · rw [hg0, adaptiveGamma_eq_inv_of_zero hα_pos]; exact hC_le_first
  · rw [adaptiveGamma_eq_min hα_pos hg0]; refine le_min ?_ hC_le_first
    have hinf_ge : stepSafetyBound (c * η) K Mmax ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ stepSafetyBound (alphaLow i) (thetaHat i) (M i)) :=
      (Finset.le_inf'_iff _ _).mpr fun i _ ↦
        (stepSafetyBound_mono hcη (hα i) ((hθ i).trans (le_abs_self K)) hMmax_pos).trans
          (stepSafetyBound_le_of_M_le (hα_pos i).le (hM_pos i) (hM_le i))
    have hdiv_ge := div_le_div₀ ((stepSafetyBound_nonneg hcη.le K Mmax).trans hinf_ge) hinf_ge
      (norm_pos_iff.mpr hg0) hg
    have hsqrt_eq : Real.sqrt (c * η * Mmax) / (2 * K) =
        Real.sqrt (Mmax * c * η / (4 * K ^ 2)) := by
      rw [show (2 * K) = Real.sqrt (4 * K ^ 2) by
        rw [show (4 * K ^ 2 : ℝ) = (2 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)],
        ← Real.sqrt_div (by positivity)]
      congr 1; ring
    have hterm_eq : stepSafetyBound (c * η) K Mmax / (K * (1 + (m : ℝ) / c)) =
        (c / (2 * K ^ 2 * (1 + (m : ℝ) / c))) /
          (1 + Real.sqrt (Mmax * c * η / (4 * K ^ 2))) * η := by
      rw [stepSafetyBound_apply, abs_of_pos hK, ← hsqrt_eq]
      have hfac : 0 < 1 + Real.sqrt (c * η * Mmax) / (2 * K) := by positivity
      field_simp [hc.ne', hK.ne', hfac.ne']
    refine le_trans ?_ hdiv_ge
    rw [hterm_eq, gammaLowerConst_apply]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < 1 + Real.sqrt (Mmax * c * η / (4 * K ^ 2)))
      (le_max_right _ _)) hη.le

/-- **High-probability step-size lower bound (`lemma:gamma`)**. -/
theorem probReal_adaptiveGamma_ge {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {η c K M₀ Mmax δ : ℝ} {M : Fin m → ℝ}
    (alphaLow thetaHat : Ω → Fin m → ℝ) (g : Ω → EuclideanSpace ℝ (Fin d))
    (hη : 0 < η) (hc : 0 < c) (hK : 0 < K) (hM₀_pos : 0 < M₀) (hM₀_le : M₀ ≤ Mmax)
    (hM_pos : ∀ i, 0 < M i) (hM_le : ∀ i, M i ≤ Mmax)
    (hgood : 1 - δ ≤ μ.real {ω | (∀ i, c * η ≤ alphaLow ω i) ∧ (∀ i, |thetaHat ω i| ≤ K) ∧
      ‖g ω‖ ≤ K * (1 + (m : ℝ) / c)}) :
    1 - δ ≤ μ.real {ω | gammaLowerConst m c K Mmax η * η ≤
      adaptiveGamma η M₀ M (alphaLow ω) (thetaHat ω) (g ω)} :=
  hgood.trans (measureReal_mono (fun _ hω ↦ adaptiveGamma_ge_gammaLowerConst_mul
    hη hc hK hM₀_pos hM₀_le hM_pos hM_le hω.1 hω.2.1 hω.2.2) (measure_ne_top μ _))

end StepSizeLowerBound

/-! ### 2. Boundary Constants & Subset Product Monotonicity (`fact:alpha_prod`) -/

section BoundaryConstantsAndProduct

/-- Set of `η`-small-slack constraints `I_t = {i ∈ Fin m | -fⁱ(x) ≤ η}`. -/
noncomputable def smallSlackSet {d m : ℕ} (P : BarrierProgram d m) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ -P.con i x ≤ η

/-- Definitional unfolding of `smallSlackSet`. -/
theorem smallSlackSet_def {d m : ℕ} (P : BarrierProgram d m) (η : ℝ) :
    smallSlackSet P η = fun x ↦ by classical exact Finset.univ.filter fun i ↦ -P.con i x ≤ η :=
  rfl

@[simp, grind =]
theorem mem_smallSlackSet_iff {d m : ℕ} {P : BarrierProgram d m} {η : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin m} :
    i ∈ smallSlackSet P η x ↔ -P.con i x ≤ η := by classical simp [smallSlackSet]

/-- Repaired boundary threshold constant `bar c := l / (K * (2 * m + 1 + 2 * (m - 1)))`
ensuring near-boundary subset product monotonicity (`fact:alpha_prod`) holds for all supersets
`s ⊇ smallSlackSet P η x`. -/
noncomputable def boundaryBarC (l K : ℝ) (m : ℕ) : ℝ :=
  l / (K * ((2 * m + 1 + 2 * (m - 1) : ℕ) : ℝ))

/-- Definitional unfolding of `boundaryBarC`. -/
theorem boundaryBarC_def (l K : ℝ) :
    boundaryBarC l K = fun m : ℕ ↦ l / (K * ((2 * m + 1 + 2 * (m - 1) : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem boundaryBarC_apply (l K : ℝ) (m : ℕ) :
    boundaryBarC l K m = l / (K * ((2 * m + 1 + 2 * (m - 1) : ℕ) : ℝ)) := rfl

/-- Positivity of `boundaryBarC` when `0 < l` and `0 < K`. -/
theorem boundaryBarC_pos {l K : ℝ} (hl : 0 < l) (hK : 0 < K) (m : ℕ) :
    0 < boundaryBarC l K m := by
  rw [boundaryBarC_apply]
  have hm1 : (1 : ℝ) ≤ ((2 * m + 1 + 2 * (m - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
  positivity

/-- Upper bound `boundaryBarC l K m ≤ 1` when `0 ≤ K` and `l ≤ K`. -/
theorem boundaryBarC_le_one {l K : ℝ} (hK : 0 ≤ K) (hlK : l ≤ K) (m : ℕ) :
    boundaryBarC l K m ≤ 1 := by
  rw [boundaryBarC_apply]
  rcases hK.eq_or_lt with rfl | hK_pos
  · simp
  · have hm1 : (1 : ℝ) ≤ ((2 * m + 1 + 2 * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ _)
    rw [div_le_one (by positivity)]
    exact hlK.trans (le_mul_of_one_le_right hK_pos.le hm1)

/-- Keeping-distance constant `c := (1 / 2) * (boundaryBarC l K m / 4) ^ m`. -/
noncomputable def boundaryConstC (l K : ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (boundaryBarC l K m / 4) ^ m

/-- Definitional unfolding of `boundaryConstC`. -/
theorem boundaryConstC_def (l K : ℝ) :
    boundaryConstC l K = fun m : ℕ ↦ (1 / 2 : ℝ) * (boundaryBarC l K m / 4) ^ m := rfl

@[simp, grind =]
theorem boundaryConstC_apply (l K : ℝ) (m : ℕ) :
    boundaryConstC l K m = (1 / 2 : ℝ) * (boundaryBarC l K m / 4) ^ m := rfl

/-- Positivity of `boundaryConstC` when `0 < l` and `0 < K`. -/
theorem boundaryConstC_pos {l K : ℝ} (hl : 0 < l) (hK : 0 < K) (m : ℕ) :
    0 < boundaryConstC l K m := by
  rw [boundaryConstC_apply]; have := boundaryBarC_pos hl hK m; positivity

/-- **Subset product monotonicity near the boundary (`fact:alpha_prod`)**: if `η ≤ ρ`,
`smallSlackSet P η x ⊆ s`, some constraint satisfies `-P.con j x ≤ boundaryBarC l K m * η`, and the
step `γ` and estimator `g` satisfy the local bounds (`∀ i, L i ≤ K`), then
`∏ i ∈ s, (-P.con i x) ≤ ∏ i ∈ s, (-P.con i (x - γ • g))`. -/
theorem prod_neg_con_step_ge_of_smallSlack {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η β ρ l K γ : ℝ} {L M : Fin m → ℝ}
    {x g g₀ : EuclideanSpace ℝ (Fin d)}
    {gCon : Fin m → EuclideanSpace ℝ (Fin d)} {barAlpha : Fin m → ℝ} {s : Finset (Fin m)}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K) (hL : ∀ i, L i ≤ K)
    (hs_sub : smallSlackSet P η x ⊆ s)
    (hg₀ : ‖g₀‖ ≤ K) (hgCon : ∀ i, ‖gCon i‖ ≤ K)
    (hgCon_err : ∀ i ∈ smallSlackSet P η x, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η)
    (hbar : ∀ i, |barAlpha i - (-P.con i x)| ≤
      min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η)))
    (hg_eq : g = lbGradEst η g₀ gCon barAlpha)
    (hnear : ∃ j : Fin m, -P.con j x ≤ boundaryBarC l K m * η) (hγ0 : 0 ≤ γ)
    (hγ_m2 : γ ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
      (fun i ↦ dirProj (∇ (P.con i) x) g))⁻¹)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    ∏ i ∈ s, (-P.con i x) ≤ ∏ i ∈ s, (-P.con i (x - γ • g)) := by
  classical
  have hfeas := P.strictFeasibleSet_subset_feasibleSet hx
  obtain ⟨-, -, hl_pos, hmfcq_dir⟩ := hmfcq
  obtain ⟨sx, hsx_norm, hsx_inner⟩ := hmfcq_dir x hfeas
  set s₀ : Finset (Fin m) := smallSlackSet P η x
  set s₁ : Finset (Fin m) := s \ s₀
  set s₂ : Finset (Fin m) := Finset.univ \ s
  set M_coeff : ℕ := 2 * m + 1 + 2 * (m - 1)
  have hM_pos : (0 : ℝ) < (M_coeff : ℝ) := by exact_mod_cast (by omega : 0 < M_coeff)
  obtain ⟨j, hj_bd⟩ := hnear
  have hj_s₀ : j ∈ s₀ := mem_smallSlackSet_iff.mpr
    (hj_bd.trans (mul_le_of_le_one_left hη.le (boundaryBarC_le_one hK.le hlK m)))
  have hs₀_card : 1 ≤ s₀.card := Finset.card_pos.mpr ⟨j, hj_s₀⟩
  have hs₁_le : s₁.card ≤ m - 1 := by
    have h1 : s₁.card + s₀.card = s.card := Finset.card_sdiff_add_card_eq_card hs_sub
    have h2 : s.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ s
    omega
  have hcon_grad_K : ∀ i, ‖∇ (P.con i) x‖ ≤ K := fun i ↦
    (P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hx i).trans (hL i)
  have hout_grad_le : ∀ i ∉ s₀, ‖(-P.con i x)⁻¹ • ∇ (P.con i) x‖ ≤ K / η := fun i hi ↦ by
    have hi_gt : η < -P.con i x := not_le.mp fun hle ↦ hi (mem_smallSlackSet_iff.mpr hle)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (neg_pos.mpr (hx i))).le, div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hη hi_gt.le) (hcon_grad_K i) (norm_nonneg _) (inv_nonneg.mpr hη.le)
  have hout_est_le : ∀ i ∉ s₀, ‖(barAlpha i)⁻¹ • gCon i‖ ≤ 2 * K / η := fun i hi ↦ by
    have hi_gt : η < -P.con i x := not_le.mp fun hle ↦ hi (mem_smallSlackSet_iff.mpr hle)
    have hbar_half : (-P.con i x) / 2 ≤ barAlpha i := by
      linarith [(abs_le.mp ((hbar i).trans (min_le_left _ _))).1]
    have hbar_gt : η / 2 < barAlpha i := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (lt_trans (half_pos hη) hbar_gt).le)]
    exact (mul_le_mul (inv_anti₀ (half_pos hη) hbar_gt.le) (hgCon i) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  set A : EuclideanSpace ℝ (Fin d) := ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x
  set A₀ : EuclideanSpace ℝ (Fin d) := ∑ i ∈ s₀, (-P.con i x)⁻¹ • ∇ (P.con i) x
  set A₁ : EuclideanSpace ℝ (Fin d) := ∑ i ∈ s₁, (-P.con i x)⁻¹ • ∇ (P.con i) x
  set B : EuclideanSpace ℝ (Fin d) := (1 / η) • g - A
  have hA_split : A = A₀ + A₁ := by
    dsimp only [A, A₀, A₁, s₁]; rw [add_comm, Finset.sum_sdiff hs_sub]
  have hA₀_ge : (M_coeff : ℝ) * K / η ≤ ‖A₀‖ := by
    have hinner_ge : l * ∑ i ∈ s₀, (-P.con i x)⁻¹ ≤ ⟪A₀, sx⟫_ℝ := by
      rw [Finset.mul_sum, show A₀ = ∑ i ∈ s₀, (-P.con i x)⁻¹ • ∇ (P.con i) x from rfl, sum_inner]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [real_inner_smul_left, mul_comm l, real_inner_comm]
      have hi_act : i ∈ P.approxActiveSet ρ x := (mem_smallSlackSet_iff.mp hi).trans hηρ
      exact mul_le_mul_of_nonneg_left (hsx_inner i hi_act).le
        (inv_nonneg.mpr (neg_pos.mpr (hx i)).le)
    have hcs : ⟪A₀, sx⟫_ℝ ≤ ‖A₀‖ := (le_abs_self _).trans
      ((abs_real_inner_le_norm A₀ sx).trans_eq (by rw [hsx_norm, mul_one]))
    calc (M_coeff : ℝ) * K / η = l * (boundaryBarC l K m * η)⁻¹ := by
          dsimp only [M_coeff]
          rw [boundaryBarC_apply]; field_simp [hl_pos.ne', hK.ne', hη.ne']
      _ ≤ l * (-P.con j x)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (neg_pos.mpr (hx j)) hj_bd) hl_pos.le
      _ ≤ l * ∑ i ∈ s₀, (-P.con i x)⁻¹ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (neg_pos.mpr (hx i)).le) hj_s₀) hl_pos.le
      _ ≤ ‖A₀‖ := hinner_ge.trans hcs
  have hA₁_le : ‖A₁‖ ≤ (s₁.card : ℝ) * (K / η) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
      hout_grad_le i (Finset.mem_sdiff.mp hi).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hA_ge : ((M_coeff : ℝ) - (s₁.card : ℝ)) * (K / η) ≤ ‖A‖ := by
    have htri : ‖A₀‖ ≤ ‖A‖ + ‖A₁‖ := by
      rw [show A₀ = A - A₁ by rw [hA_split]; abel]; exact norm_sub_le _ _
    have hlin : (M_coeff : ℝ) * (K / η) - (s₁.card : ℝ) * (K / η) ≤ ‖A‖ := by
      have : (M_coeff : ℝ) * K / η = (M_coeff : ℝ) * (K / η) := by ring
      linarith
    linarith [show ((M_coeff : ℝ) - (s₁.card : ℝ)) * (K / η) =
      (M_coeff : ℝ) * (K / η) - (s₁.card : ℝ) * (K / η) by ring]
  have hB_le : ‖B‖ ≤ (2 * (m : ℝ) + 1 + (s₁.card : ℝ)) * (K / η) := by
    let term : Fin m → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (barAlpha i)⁻¹ • gCon i - (-P.con i x)⁻¹ • ∇ (P.con i) x
    have hB_eq : B = (1 / η) • g₀ + ∑ j ∈ s₂, (barAlpha j)⁻¹ • gCon j +
        (∑ i ∈ s₀, term i + ∑ i ∈ s₁, term i) := by
      dsimp only [B, A, term, s₂, s₁]
      rw [hg_eq, lbGradEst_apply, smul_add, smul_smul, one_div_mul_cancel hη.ne', one_smul,
        ← Finset.sum_sdiff (Finset.subset_univ s), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hs_diff1 : ∑ i ∈ s, (barAlpha i)⁻¹ • gCon i =
          ∑ i ∈ s \ s₀, (barAlpha i)⁻¹ • gCon i + ∑ i ∈ s₀, (barAlpha i)⁻¹ • gCon i :=
        (Finset.sum_sdiff hs_sub).symm
      have hs_diff2 : ∑ i ∈ s, (-P.con i x)⁻¹ • ∇ (P.con i) x =
          ∑ i ∈ s \ s₀, (-P.con i x)⁻¹ • ∇ (P.con i) x +
            ∑ i ∈ s₀, (-P.con i x)⁻¹ • ∇ (P.con i) x :=
        (Finset.sum_sdiff hs_sub).symm
      rw [hs_diff1, hs_diff2]
      abel
    have hterm_s₀ : ∀ i ∈ s₀, ‖term i‖ ≤ 2 * (K / η) := fun i hi ↦ by
      have hαi : 0 < -P.con i x := neg_pos.mpr (hx i)
      have hbar_half : (-P.con i x) / 2 ≤ barAlpha i := by
        linarith [(abs_le.mp ((hbar i).trans (min_le_left _ _))).1]
      have hbar_pos : 0 < barAlpha i := lt_of_lt_of_le (half_pos hαi) hbar_half
      have hsplit : term i = (-P.con i x)⁻¹ • (gCon i - ∇ (P.con i) x) +
          ((barAlpha i)⁻¹ - (-P.con i x)⁻¹) • gCon i := by
        dsimp only [term]; rw [smul_sub, sub_smul]; abel
      have h1 : ‖(-P.con i x)⁻¹ • (gCon i - ∇ (P.con i) x)‖ ≤ K / η := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hαi).le]
        exact (mul_le_mul_of_nonneg_left (hgCon_err i hi) (inv_pos.mpr hαi).le).trans_eq
          (by field_simp [hαi.ne', (hx i).ne, hη.ne'])
      have h2 : ‖((barAlpha i)⁻¹ - (-P.con i x)⁻¹) • gCon i‖ ≤ K / η := by
        have hinv_diff : |(barAlpha i)⁻¹ - (-P.con i x)⁻¹| ≤ 1 / η := by
          rw [inv_sub_inv hbar_pos.ne' hαi.ne', abs_div, abs_sub_comm,
            abs_of_pos (mul_pos hbar_pos hαi)]
          calc |barAlpha i - (-P.con i x)| / (barAlpha i * (-P.con i x))
              ≤ ((-P.con i x) ^ 2 / (2 * η)) / ((-P.con i x) ^ 2 / 2) := div_le_div₀
                (by positivity) ((hbar i).trans (min_le_right _ _)) (by positivity) (by nlinarith)
            _ = 1 / η := by field_simp [hαi.ne', (hx i).ne, hη.ne']
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hinv_diff (hgCon i) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      calc ‖term i‖ ≤ ‖(-P.con i x)⁻¹ • (gCon i - ∇ (P.con i) x)‖ +
            ‖((barAlpha i)⁻¹ - (-P.con i x)⁻¹) • gCon i‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ K / η + K / η := add_le_add h1 h2
        _ = 2 * (K / η) := by ring
    have hterm_s₁ : ∀ i ∈ s₁, ‖term i‖ ≤ 3 * (K / η) := fun i hi ↦ by
      have hi_not : i ∉ s₀ := (Finset.mem_sdiff.mp hi).2
      have h1 := hout_est_le i hi_not
      have h2 := hout_grad_le i hi_not
      have htri : ‖term i‖ ≤ ‖(barAlpha i)⁻¹ • gCon i‖ + ‖(-P.con i x)⁻¹ • ∇ (P.con i) x‖ :=
        norm_sub_le _ _
      linarith [show 2 * K / η = 2 * (K / η) by ring]
    have h0 : ‖(1 / η) • g₀‖ ≤ K / η := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hg₀ hη.le
    have hs₂_bd : ‖∑ j ∈ s₂, (barAlpha j)⁻¹ • gCon j‖ ≤ (s₂.card : ℝ) * (2 * (K / η)) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * (K / η)) fun j hj ↦
        (hout_est_le j fun hmem ↦ (Finset.mem_sdiff.mp hj).2 (hs_sub hmem)).trans_eq
          (by ring)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hs₀_bd : ‖∑ i ∈ s₀, term i‖ ≤ (s₀.card : ℝ) * (2 * (K / η)) :=
      (norm_sum_le _ _).trans
        ((Finset.sum_le_sum hterm_s₀).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hs₁_bd : ‖∑ i ∈ s₁, term i‖ ≤ (s₁.card : ℝ) * (3 * (K / η)) :=
      (norm_sum_le _ _).trans
        ((Finset.sum_le_sum hterm_s₁).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hcard : s₂.card + s₀.card + s₁.card = m := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
      have h2 := Finset.card_sdiff_add_card_eq_card hs_sub
      rw [Finset.card_fin] at h1
      dsimp only [s₂, s₁, s₀] at h1 h2 ⊢; omega
    calc ‖B‖ ≤ ‖(1 / η) • g₀‖ + ‖∑ j ∈ s₂, (barAlpha j)⁻¹ • gCon j‖ +
          (‖∑ i ∈ s₀, term i‖ + ‖∑ i ∈ s₁, term i‖) := by
          rw [hB_eq]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ K / η + (s₂.card : ℝ) * (2 * (K / η)) +
          ((s₀.card : ℝ) * (2 * (K / η)) + (s₁.card : ℝ) * (3 * (K / η))) := by gcongr
      _ = (1 + 2 * ((s₂.card + s₀.card + s₁.card : ℕ) : ℝ) + (s₁.card : ℝ)) * (K / η) := by
          push_cast; ring
      _ = (2 * (m : ℝ) + 1 + (s₁.card : ℝ)) * (K / η) := by rw [hcard]; ring
  have hBA : ‖B‖ ≤ ‖A‖ := by
    have hcoeff : 2 * (m : ℝ) + 1 + (s₁.card : ℝ) ≤ (M_coeff : ℝ) - (s₁.card : ℝ) := by
      have hs₁_real : (s₁.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hs₁_le
      dsimp only [M_coeff]; push_cast; linarith
    exact hB_le.trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans hA_ge)
  have hsub_bar : logBarrierSubset P η 0 s (x - γ • g) ≤ logBarrierSubset P η 0 s x := by
    set m2 := localSmoothConst η M₀ M (fun i ↦ -P.con i x) (fun i ↦ dirProj (∇ (P.con i) x) g)
    have htaylor := (abs_le.mp (logBarrierSubset_sub_le (c₀ := 0) (s := s) hx hcon_cont hls
      hη.le le_rfl zero_le_one hγ0 hstep)).2
    have hgrad : ∇ (logBarrierSubset P η 0 s) x = η • A := by
      rw [gradient_logBarrierSubset_eq (fun i _ ↦ hx i) (hls.2.2.2.2.1 x hfeas)
        (fun i _ ↦ hls.2.2.2.2.2.1 i x hfeas), zero_smul, zero_add]
    have hm2_pos : 0 < m2 := localSmoothConst_pos hls.2.1 hη.le
      (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hx i))
    have hm2_γ : m2 * γ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hγ_m2 hm2_pos.le).trans_eq (mul_inv_cancel₀ hm2_pos.ne')
    have hquad_le : (m2 / 2) * γ ^ 2 * ‖g‖ ^ 2 ≤ (γ / 2) * ‖g‖ ^ 2 := by
      rw [show (m2 / 2) * γ ^ 2 = ((m2 * γ) / 2) * γ by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hm2_γ zero_le_two) hγ0).trans_eq (by ring)) (sq_nonneg _)
    have hinner_id : -γ * ⟪η • A, g⟫_ℝ + (γ / 2) * ‖g‖ ^ 2 =
        (γ * η ^ 2 / 2) * (‖B‖ ^ 2 - ‖A‖ ^ 2) := by
      have hg_split : g = η • (A + B) := by
        dsimp only [B]; rw [add_sub_cancel, smul_smul, mul_one_div_cancel hη.ne', one_smul]
      conv_lhs => rw [hg_split]
      rw [real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le,
        mul_pow, inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]
      ring
    have hrhs_le : -γ * ⟪η • A, g⟫_ℝ + (γ / 2) * ‖g‖ ^ 2 ≤ 0 := by
      rw [hinner_id]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hBA 2))
    rw [hgrad] at htaylor; linarith
  have hx_next := (lemma_adaptive_gamma hx hcon_cont hls hγ0 hstep _ (Set.right_mem_Icc.mpr hγ0)).1
  have hsum_log : ∑ i ∈ s, Real.log (-P.con i x) ≤ ∑ i ∈ s, Real.log (-P.con i (x - γ • g)) := by
    simp only [logBarrierSubset_apply, zero_mul, zero_add] at hsub_bar
    simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using (mul_le_mul_iff_right₀ hη).mp hsub_bar
  rw [← Real.log_prod (fun i _ ↦ (neg_pos.mpr (hx i)).ne'),
    ← Real.log_prod (fun i _ ↦ (neg_pos.mpr (hx_next i)).ne')] at hsum_log
  exact (Real.log_le_log_iff (Finset.prod_pos fun i _ ↦ neg_pos.mpr (hx i))
    (Finset.prod_pos fun i _ ↦ neg_pos.mpr (hx_next i))).mp hsum_log

/-- Specialization of `prod_neg_con_step_ge_of_smallSlack` to `s = smallSlackSet P η x`
assuming `η ≤ ρ` and `∀ i, L i ≤ K`. -/
theorem prod_neg_con_step_ge_smallSlackSet {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η β ρ l K γ : ℝ} {L M : Fin m → ℝ}
    {x g g₀ : EuclideanSpace ℝ (Fin d)}
    {gCon : Fin m → EuclideanSpace ℝ (Fin d)} {barAlpha : Fin m → ℝ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K) (hL : ∀ i, L i ≤ K)
    (hg₀ : ‖g₀‖ ≤ K) (hgCon : ∀ i, ‖gCon i‖ ≤ K)
    (hgCon_err : ∀ i ∈ smallSlackSet P η x, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η)
    (hbar : ∀ i, |barAlpha i - (-P.con i x)| ≤
      min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η)))
    (hg_eq : g = lbGradEst η g₀ gCon barAlpha)
    (hnear : ∃ j : Fin m, -P.con j x ≤ boundaryBarC l K m * η) (hγ0 : 0 ≤ γ)
    (hγ_m2 : γ ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
      (fun i ↦ dirProj (∇ (P.con i) x) g))⁻¹)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    ∏ i ∈ smallSlackSet P η x, (-P.con i x) ≤
      ∏ i ∈ smallSlackSet P η x, (-P.con i (x - γ • g)) :=
  prod_neg_con_step_ge_of_smallSlack hx hcon_cont hls hmfcq hη hηρ hK hlK hL Subset.rfl hg₀ hgCon
    hgCon_err hbar hg_eq hnear hγ0 hγ_m2 hstep

end BoundaryConstantsAndProduct

/-! ### 3. Keeping Distance from Boundary (`lemma:keeping_distance`) -/

section KeepingDistance

/-- **Active-block product telescoping (`lemma:keeping_distance`, part 1)**. -/
theorem prod_smallSlackSet_ge_of_block {d m : ℕ} {P : BarrierProgram d m}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {η : ℝ} {t₀ tₖ : ℕ}
    (hη : 0 < η) (ht₀k : t₀ ≤ tₖ)
    (hx_strict : ∀ t ∈ Finset.Icc t₀ tₖ, x t ∈ P.strictFeasibleSet)
    (hgrowth : ∀ t, t₀ ≤ t → t < tₖ → ∀ i, -P.con i (x (t + 1)) ≤ 2 * (-P.con i (x t)))
    (hprod : ∀ t, t₀ ≤ t → t < tₖ →
      ∏ i ∈ (Finset.Icc t tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)), (-P.con i (x t)) ≤
      ∏ i ∈ (Finset.Icc t tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)),
        (-P.con i (x (t + 1)))) :
    (∏ i ∈ (Finset.Icc t₀ tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)), (-P.con i (x t₀))) /
        (2 * η) ^ (((Finset.Icc t₀ tₖ).biUnion (fun s ↦ smallSlackSet P η (x s))) \
          smallSlackSet P η (x tₖ)).card ≤
      ∏ i ∈ smallSlackSet P η (x tₖ), (-P.con i (x tₖ)) := by
  classical
  let U : ℕ → Finset (Fin m) := fun t ↦
    (Finset.Icc t tₖ).biUnion fun s ↦ smallSlackSet P η (x s)
  have hUk : U tₖ = smallSlackSet P η (x tₖ) := by ext i; simp [U]
  have hU_sub_end : ∀ t ≤ tₖ, U tₖ ⊆ U t := fun t ht ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc_left ht)
  have hU_sub_succ : ∀ t, U (t + 1) ⊆ U t := fun t ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Icc_subset_Icc_left (Nat.le_succ t))
  have hU_succ : ∀ t ≤ tₖ, U t = smallSlackSet P η (x t) ∪ U (t + 1) := fun t ht ↦ by
    ext i; simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨s, ⟨hst, hsk⟩, hi⟩ ↦ (eq_or_lt_of_le hst).elim (fun h ↦ Or.inl (h ▸ hi))
      (fun hlt ↦ Or.inr ⟨s, ⟨hlt, hsk⟩, hi⟩),
      fun h ↦ h.elim (fun hi ↦ ⟨t, ⟨le_rfl, ht⟩, hi⟩)
        (fun ⟨s, ⟨hst, hsk⟩, hi⟩ ↦ ⟨s, ⟨Nat.le_of_succ_le hst, hsk⟩, hi⟩)⟩
  have hind : ∀ k t, t₀ ≤ t → t + k = tₖ →
      ∏ i ∈ U t, (-P.con i (x t)) ≤
        (∏ i ∈ U tₖ, (-P.con i (x tₖ))) * (2 * η) ^ (U t \ U tₖ).card := by
    intro k; induction k with
    | zero => intro t _ htk; rw [Nat.add_zero] at htk; subst htk; simp
    | succ k ih =>
      intro t ht₀ htk
      have hlt : t < tₖ := by omega
      have hstep_ih := ih (t + 1) (Nat.le_succ_of_le ht₀) (by omega)
      have hx_succ := hx_strict (t + 1) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le ht₀, hlt⟩)
      have hx_tk := hx_strict tₖ (Finset.mem_Icc.mpr ⟨ht₀k, le_rfl⟩)
      have hsdiff_le : ∏ i ∈ U t \ U (t + 1), (-P.con i (x (t + 1))) ≤
          (2 * η) ^ (U t \ U (t + 1)).card := by
        rw [show (2 * η) ^ (U t \ U (t + 1)).card = ∏ _i ∈ U t \ U (t + 1), (2 * η) by simp]
        refine Finset.prod_le_prod₀ (fun i _ ↦ (neg_pos.mpr (hx_succ i)).le) fun i hi ↦ ?_
        have hi_mem := (Finset.mem_sdiff.mp hi).1
        rw [hU_succ t hlt.le, Finset.mem_union] at hi_mem
        have hle_η := mem_smallSlackSet_iff.mp (hi_mem.resolve_right (Finset.mem_sdiff.mp hi).2)
        exact (hgrowth t ht₀ hlt i).trans (by linarith)
      have hcard_eq : (U (t + 1) \ U tₖ).card + (U t \ U (t + 1)).card = (U t \ U tₖ).card := by
        have hdisj : Disjoint (U (t + 1) \ U tₖ) (U t \ U (t + 1)) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have hunion : (U (t + 1) \ U tₖ) ∪ (U t \ U (t + 1)) = U t \ U tₖ := by
          ext i; simp only [Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨hU_sub_succ t h1, h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨h1, fun hk ↦ h2 (hU_sub_end (t + 1) hlt hk)⟩),
            fun ⟨h1, h2⟩ ↦ by
              by_cases h3 : i ∈ U (t + 1)
              · exact Or.inl ⟨h3, h2⟩
              · exact Or.inr ⟨h1, h3⟩⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      calc ∏ i ∈ U t, (-P.con i (x t))
          ≤ ∏ i ∈ U t, (-P.con i (x (t + 1))) := hprod t ht₀ hlt
        _ = (∏ i ∈ U (t + 1), (-P.con i (x (t + 1)))) *
              ∏ i ∈ U t \ U (t + 1), (-P.con i (x (t + 1))) := by
            rw [mul_comm, Finset.prod_sdiff (hU_sub_succ t)]
        _ ≤ ((∏ i ∈ U tₖ, (-P.con i (x tₖ))) * (2 * η) ^ (U (t + 1) \ U tₖ).card) *
              (2 * η) ^ (U t \ U (t + 1)).card := mul_le_mul hstep_ih hsdiff_le
            (Finset.prod_nonneg fun i _ ↦ (neg_pos.mpr (hx_succ i)).le)
            (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (neg_pos.mpr (hx_tk i)).le) (by positivity))
        _ = (∏ i ∈ U tₖ, (-P.con i (x tₖ))) * (2 * η) ^ (U t \ U tₖ).card := by
            rw [mul_assoc, ← pow_add, hcard_eq]
  have hmain := hind (tₖ - t₀) t₀ le_rfl (Nat.add_sub_of_le ht₀k)
  rw [hUk] at hmain
  exact (div_le_iff₀ (pow_pos (by positivity : 0 < 2 * η) _)).mpr hmain

/-- **Active-block keeping-distance bound (`lemma:keeping_distance`, part 2)**: every constraint
at `tₖ` satisfies `2 * (boundaryBarC l K m / 4) ^ m * η ≤ -P.con i (x tₖ)`. -/
theorem min_neg_con_ge_of_block {d m : ℕ} {P : BarrierProgram d m}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {η l K : ℝ} {t₀ tₖ : ℕ}
    (hη : 0 < η) (ht₀k : t₀ ≤ tₖ)
    (hx_strict : ∀ t ∈ Finset.Icc t₀ tₖ, x t ∈ P.strictFeasibleSet)
    (hgrowth : ∀ t, t₀ ≤ t → t < tₖ → ∀ i, -P.con i (x (t + 1)) ≤ 2 * (-P.con i (x t)))
    (hstart : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i (x t₀))
    (hprod : ∀ t, t₀ ≤ t → t < tₖ →
      ∏ i ∈ (Finset.Icc t tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)), (-P.con i (x t)) ≤
      ∏ i ∈ (Finset.Icc t tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)),
        (-P.con i (x (t + 1))))
    (hbarC_pos : 0 < boundaryBarC l K m) (hbarC_le : boundaryBarC l K m ≤ 1) :
    ∀ i, 2 * (boundaryBarC l K m / 4) ^ m * η ≤ -P.con i (x tₖ) := by
  classical
  intro i
  set barC := boundaryBarC l K m
  have hm_pos : 0 < m := Fin.pos i
  have hq_pos : 0 < barC / 4 := by positivity
  have hq_le : barC / 4 ≤ 1 / 4 := by linarith
  have hq_le_one : barC / 4 ≤ 1 := hq_le.trans (by norm_num)
  by_cases hi : i ∈ smallSlackSet P η (x tₖ)
  · set U₀ := (Finset.Icc t₀ tₖ).biUnion fun s ↦ smallSlackSet P η (x s)
    set I := smallSlackSet P η (x tₖ)
    have hI_sub : I ⊆ U₀ := Finset.subset_biUnion_of_mem
      (fun s ↦ smallSlackSet P η (x s)) (Finset.mem_Icc.mpr ⟨ht₀k, le_rfl⟩)
    have hI_pos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hcard_IU : I.card ≤ U₀.card := Finset.card_le_card hI_sub
    have hcard_Um : U₀.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ U₀
    have hstart_prod : ((barC / 2) * η) ^ U₀.card ≤ ∏ j ∈ U₀, (-P.con j (x t₀)) := by
      rw [show ((barC / 2) * η) ^ U₀.card = ∏ _j ∈ U₀, ((barC / 2) * η) by simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hstart j
    have hlower_prod := (div_le_div_of_nonneg_right hstart_prod (by positivity)).trans
      (prod_smallSlackSet_ge_of_block hη ht₀k hx_strict hgrowth hprod)
    have hxk := hx_strict tₖ (Finset.mem_Icc.mpr ⟨ht₀k, le_rfl⟩)
    have herase_prod : ∏ j ∈ I.erase i, (-P.con j (x tₖ)) ≤ (2 * η) ^ (I.erase i).card := by
      rw [show (2 * η) ^ (I.erase i).card = ∏ _j ∈ I.erase i, (2 * η) by simp]
      exact Finset.prod_le_prod₀ (fun j _ ↦ (neg_pos.mpr (hxk j)).le) fun j hj ↦
        (mem_smallSlackSet_iff.mp (Finset.mem_of_mem_erase hj)).trans (by linarith)
    have hprod_le_mul : ∏ j ∈ I, (-P.con j (x tₖ)) ≤
        (-P.con i (x tₖ)) * (2 * η) ^ (I.erase i).card := by
      rw [(Finset.mul_prod_erase I (fun j ↦ -P.con j (x tₖ)) hi).symm]
      exact mul_le_mul_of_nonneg_left herase_prod (neg_pos.mpr (hxk i)).le
    have hdiv_i : (((barC / 2) * η) ^ U₀.card / (2 * η) ^ (U₀ \ I).card) /
        (2 * η) ^ (I.erase i).card ≤ -P.con i (x tₖ) :=
      (div_le_iff₀ (pow_pos (by positivity : 0 < 2 * η) _)).mpr (hlower_prod.trans hprod_le_mul)
    have hpow_sum : (U₀ \ I).card + (I.erase i).card = U₀.card - 1 := by
      rw [Finset.card_sdiff_of_subset hI_sub, Finset.card_erase_of_mem hi]; omega
    have hpow_alg : (((barC / 2) * η) ^ U₀.card / (2 * η) ^ (U₀ \ I).card) /
        (2 * η) ^ (I.erase i).card = 2 * (barC / 4) ^ U₀.card * η := by
      rw [div_div, ← pow_add, hpow_sum]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (lt_of_lt_of_le hI_pos hcard_IU)
      rw [hk, Nat.add_sub_cancel, pow_succ]
      calc ((barC / 2 * η) ^ k * (barC / 2 * η)) / (2 * η) ^ k
          = ((barC / 2 * η) / (2 * η)) ^ k * (barC / 2 * η) := by rw [div_pow]; ring
        _ = (barC / 4) ^ k * (barC / 2 * η) := by
            rw [show (barC / 2 * η) / (2 * η) = barC / 4 by field_simp [hη.ne']; norm_num]
        _ = 2 * (barC / 4) ^ (k + 1) * η := by rw [pow_succ]; ring
    calc 2 * (barC / 4) ^ m * η
        ≤ 2 * (barC / 4) ^ U₀.card * η := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_pos.le hq_le_one hcard_Um)
            zero_le_two) hη.le
      _ ≤ -P.con i (x tₖ) := by rwa [hpow_alg] at hdiv_i
  · have hgt : η < -P.con i (x tₖ) := not_le.mp (fun h ↦ hi (mem_smallSlackSet_iff.mpr h))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm_pos
    have hq_pow : (barC / 4) ^ m ≤ 1 / 4 := by
      rw [hk, pow_succ]
      exact (mul_le_of_le_one_left hq_pos.le (pow_le_one₀ hq_pos.le hq_le_one)).trans hq_le
    calc 2 * (barC / 4) ^ m * η ≤ 2 * (1 / 4) * η := by gcongr
      _ ≤ -P.con i (x tₖ) := by linarith

/-- **Deterministic keeping-distance trajectory invariant (`lemma:keeping_distance`)**:
for a trajectory starting with `(boundaryBarC l K m / 2) * η ≤ -P.con i (x 0)` and satisfying
the good step conditions up to `T`, assuming `η ≤ ρ` and `∀ i, L i ≤ K`, all iterates stay
strictly feasible with `2 * boundaryConstC l K m * η ≤ -P.con i (x t)` and
`boundaryConstC l K m * η ≤ alphaLow t i`. -/
theorem forall_alphaLow_ge_of_good {d m : ℕ} [NeZero m] {P : BarrierProgram d m}
    {L₀ M₀ η β ρ l K : ℝ} {L M : Fin m → ℝ}
    (x g g₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → Fin m → ℝ) (T : ℕ)
    (hx0_low : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i (x 0))
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K) (hL : ∀ i, L i ≤ K)
    (hstep_eq : ∀ t < T,
      x (t + 1) = x t - adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t) • g t)
    (hg_eq : ∀ t < T, g t = lbGradEst η (g₀ t) (gCon t) (barAlpha t))
    (halphaLow : ∀ t < T, ∀ i, (-P.con i (x t)) / 2 ≤ alphaLow t i ∧ alphaLow t i ≤ -P.con i (x t))
    (htheta : ∀ t < T, ∀ i, |dirProj (∇ (P.con i) (x t)) (g t)| ≤ thetaHat t i)
    (hg₀ : ∀ t < T, ‖g₀ t‖ ≤ K) (hgCon : ∀ t < T, ∀ i, ‖gCon t i‖ ≤ K)
    (hgCon_err : ∀ t < T, ∀ i ∈ P.approxActiveSet ρ (x t),
      ‖gCon t i - ∇ (P.con i) (x t)‖ ≤ (-P.con i (x t)) * K / η)
    (hbarAlpha : ∀ t < T, ∀ i, |barAlpha t i - (-P.con i (x t))| ≤
      min ((-P.con i (x t)) / 2) ((-P.con i (x t)) ^ 2 / (2 * η))) :
    (∀ t ≤ T, x t ∈ P.strictFeasibleSet) ∧
      (∀ t ≤ T, ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x t)) ∧
      (∀ t < T, ∀ i, boundaryConstC l K m * η ≤ alphaLow t i) := by
  classical
  have hbarC_pos := boundaryBarC_pos hmfcq.2.2.1 hK m
  have hbarC_le := boundaryBarC_le_one hK.le hlK m
  have hx0_strict : x 0 ∈ P.strictFeasibleSet := fun i ↦ by
    have : 0 < (boundaryBarC l K m / 2) * η := by positivity
    linarith [hx0_low i]
  have hstep_bd : ∀ t < T, x t ∈ P.strictFeasibleSet →
      (x (t + 1) ∈ P.strictFeasibleSet) ∧
      (∀ i, (-P.con i (x t)) / 2 ≤ -P.con i (x (t + 1))) ∧
      (∀ i, -P.con i (x (t + 1)) ≤ 2 * (-P.con i (x t))) ∧
      (adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t) ≤
        (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
          (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹) ∧
      (∀ i, adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t) * ‖g t‖ ≤
        stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i)) := by
    intro t ht hx_t
    have hα_pos : ∀ i, 0 < alphaLow t i := fun i ↦
      lt_of_lt_of_le (half_pos (neg_pos.mpr (hx_t i))) (halphaLow t ht i).1
    have hγ0 := adaptiveGamma_nonneg (M := M) (alphaLow := alphaLow t) (thetaHat := thetaHat t)
      hη.le hls.2.1.le (fun i ↦ (hls.2.2.2.1 i).le) (g t)
    have hstep : ∀ i, adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t) * ‖g t‖ ≤
        stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i) := fun i ↦
      (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos (g t) i).trans
        (stepSafetyBound_mono (hα_pos i) (halphaLow t ht i).2
          ((htheta t ht i).trans (le_abs_self _)) (hls.2.2.2.1 i))
    have hboot := lemma_adaptive_gamma hx_t hcon_cont hls hγ0 hstep _ (Set.right_mem_Icc.mpr hγ0)
    have hm2_mono := localSmoothConst_le_of_le (M₀ := M₀) hη.le (fun i ↦ (hls.2.2.2.1 i).le)
      hα_pos (fun i ↦ (halphaLow t ht i).2) (fun i ↦ (htheta t ht i).trans (le_abs_self _))
    have hm2_pos := localSmoothConst_pos
      (theta := fun i ↦ dirProj (∇ (P.con i) (x t)) (g t))
      hls.2.1 hη.le (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hx_t i))
    rw [← hstep_eq t ht] at hboot
    exact ⟨hboot.1, fun i ↦ by linarith [hboot.2.1 i], hboot.2.2,
      (adaptiveGamma_le_inv_localSmoothConst hα_pos (g t)).trans (inv_anti₀ hm2_pos hm2_mono),
      hstep⟩
  have htraj_strict : ∀ t ≤ T, x t ∈ P.strictFeasibleSet := fun t ↦ by
    induction t with
    | zero => intro _; exact hx0_strict
    | succ t ih => intro ht; exact (hstep_bd t (Nat.lt_of_succ_le ht) (ih (by omega))).1
  have hcon_bd : ∀ t ≤ T, ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x t) := by
    intro tₖ htₖ
    set barC := boundaryBarC l K m
    set S : Finset ℕ := (Finset.range (tₖ + 1)).filter fun s ↦ ∀ i, barC * η ≤ -P.con i (x s)
    by_cases htk_mem : tₖ ∈ S
    · intro i; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Fin.pos i)
      have hq_pos : 0 < barC / 4 := by positivity
      have hpow : (barC / 4) ^ m ≤ barC := by
        rw [hk, pow_succ]
        exact (mul_le_of_le_one_left hq_pos.le (pow_le_one₀ hq_pos.le (by linarith))).trans
          (by linarith)
      calc 2 * boundaryConstC l K m * η = (barC / 4) ^ m * η := by
            rw [boundaryConstC_apply]; ring
        _ ≤ barC * η := by gcongr
        _ ≤ -P.con i (x tₖ) := (Finset.mem_filter.mp htk_mem).2 i
    · have hex_not : ∀ t < tₖ, t ∉ S → ∃ j, -P.con j (x t) ≤ barC * η := fun t htk ht_not ↦ by
        have hnot_all : ¬ ∀ i, barC * η ≤ -P.con i (x t) := fun h ↦
          ht_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
        push Not at hnot_all; obtain ⟨j, hj⟩ := hnot_all; exact ⟨j, hj.le⟩
      have hex_block : ∃ t₀ ≤ tₖ, (∀ i, (barC / 2) * η ≤ -P.con i (x t₀)) ∧
          (∀ t, t₀ ≤ t → t < tₖ → ∃ j, -P.con j (x t) ≤ barC * η) := by
        by_cases hS : S.Nonempty
        · set s₀ := S.max' hS
          have hs₀_mem := Finset.max'_mem S hS
          have hs₀_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs₀_mem).1)
          have hs₀_lt := lt_of_le_of_ne hs₀_le (fun h ↦ htk_mem (h ▸ hs₀_mem))
          refine ⟨s₀ + 1, hs₀_lt, fun i ↦ ?_, fun t ht₀ htk_lt ↦ hex_not t htk_lt fun hm ↦
            Nat.not_lt_of_ge (Finset.le_max' S t hm) (Nat.lt_of_succ_le ht₀)⟩
          have hhalf := (hstep_bd s₀ (lt_of_lt_of_le hs₀_lt htₖ)
            (htraj_strict s₀ (hs₀_lt.le.trans htₖ))).2.1 i
          linarith [(Finset.mem_filter.mp hs₀_mem).2 i]
        · exact ⟨0, Nat.zero_le tₖ, hx0_low, fun t _ htk_lt ↦
            hex_not t htk_lt (fun hm ↦ hS ⟨t, hm⟩)⟩
      obtain ⟨t₀, ht₀k, hstart, hnear_all⟩ := hex_block
      have hgrowth : ∀ t, t₀ ≤ t → t < tₖ → ∀ i, -P.con i (x (t + 1)) ≤ 2 * (-P.con i (x t)) :=
        fun t _ htk_lt i ↦
          (hstep_bd t (lt_of_lt_of_le htk_lt htₖ) (htraj_strict t (htk_lt.le.trans htₖ))).2.2.1 i
      have hprod : ∀ t, t₀ ≤ t → t < tₖ →
          ∏ i ∈ (Finset.Icc t tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)), (-P.con i (x t)) ≤
          ∏ i ∈ (Finset.Icc t tₖ).biUnion (fun s ↦ smallSlackSet P η (x s)),
            (-P.con i (x (t + 1))) := fun t ht₀ htk_lt ↦ by
        have htT : t < T := lt_of_lt_of_le htk_lt htₖ
        have hx_t := htraj_strict t htT.le
        have hbd_t := hstep_bd t htT hx_t
        have hnear_t := hnear_all t ht₀ htk_lt
        have hγ0 := adaptiveGamma_nonneg (M := M) (alphaLow := alphaLow t) (thetaHat := thetaHat t)
          hη.le hls.2.1.le (fun i ↦ (hls.2.2.2.1 i).le) (g t)
        have hsub := Finset.subset_biUnion_of_mem (fun s ↦ smallSlackSet P η (x s))
          (Finset.mem_Icc.mpr ⟨le_rfl, htk_lt.le⟩)
        rw [hstep_eq t htT]
        exact prod_neg_con_step_ge_of_smallSlack hx_t hcon_cont hls hmfcq hη hηρ hK hlK hL hsub
          (hg₀ t htT) (hgCon t htT)
          (fun i hi ↦ hgCon_err t htT i ((mem_smallSlackSet_iff.mp hi).trans hηρ))
          (hbarAlpha t htT) (hg_eq t htT) hnear_t hγ0 hbd_t.2.2.2.1 hbd_t.2.2.2.2
      have hmin := min_neg_con_ge_of_block hη ht₀k
        (fun t ht ↦ htraj_strict t ((Finset.mem_Icc.mp ht).2.trans htₖ))
        hgrowth hstart hprod hbarC_pos hbarC_le
      intro i
      refine (hmin i).trans' ?_
      rw [boundaryConstC_apply]
      have hnn : 0 ≤ (boundaryBarC l K m / 4) ^ m * η := by positivity
      linarith
  exact ⟨htraj_strict, hcon_bd, fun t ht i ↦ by linarith [hcon_bd t ht.le i, (halphaLow t ht i).1]⟩

private lemma probReal_compl_biUnion_range_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ) (δStep : ℝ)
    (bad : ℕ → Set Ω) (good : Set Ω) (hsub : goodᶜ ⊆ ⋃ t ∈ Finset.range T, bad t)
    (hbad : ∀ t < T, μ.real (bad t) ≤ δStep) : 1 - (T : ℝ) * δStep ≤ μ.real good := by
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (good ∪ goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real good + μ.real goodᶜ := measureReal_union_le good goodᶜ
  have hbad_le : μ.real goodᶜ ≤ (T : ℝ) * δStep :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun t ht ↦ hbad t (Finset.mem_range.mp ht)).trans_eq
          (by simp [nsmul_eq_mul])))
  linarith

/-- **High-probability keeping-distance invariant (`lemma:keeping_distance`)**. -/
theorem probReal_keeping_distance_ge {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : BarrierProgram d m} {L₀ M₀ η β ρ l K : ℝ} {L M : Fin m → ℝ}
    (x g g₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → Ω → Fin m → ℝ) (T : ℕ) (δStep : ℝ)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K) (hL : ∀ i, L i ≤ K)
    (hx0 : ∀ ω i, (boundaryBarC l K m / 2) * η ≤ -P.con i (x 0 ω))
    (hstep_eq : ∀ t < T, ∀ ω,
      x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω)
    (hg_eq : ∀ t < T, ∀ ω, g t ω = lbGradEst η (g₀ t ω) (gCon t ω) (barAlpha t ω))
    (hbad : ∀ t < T, μ.real {ω | ¬ (
        (∀ i, (-P.con i (x t ω)) / 2 ≤ alphaLow t ω i ∧ alphaLow t ω i ≤ -P.con i (x t ω)) ∧
        (∀ i, |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) ∧
        ‖g₀ t ω‖ ≤ K ∧ (∀ i, ‖gCon t ω i‖ ≤ K) ∧
        (∀ i ∈ P.approxActiveSet ρ (x t ω),
          ‖gCon t ω i - ∇ (P.con i) (x t ω)‖ ≤ (-P.con i (x t ω)) * K / η) ∧
        (∀ i, |barAlpha t ω i - (-P.con i (x t ω))| ≤
          min ((-P.con i (x t ω)) / 2) ((-P.con i (x t ω)) ^ 2 / (2 * η))))} ≤ δStep) :
    1 - (T : ℝ) * δStep ≤
      μ.real {ω | (∀ t ≤ T, x t ω ∈ P.strictFeasibleSet) ∧
        (∀ t ≤ T, ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x t ω)) ∧
        (∀ t < T, ∀ i, boundaryConstC l K m * η ≤ alphaLow t ω i)} := by
  refine probReal_compl_biUnion_range_ge μ T δStep _ _ (fun ω hω ↦ ?_) hbad
  by_contra hnot
  have hgood : ∀ t < T,
      (∀ i, (-P.con i (x t ω)) / 2 ≤ alphaLow t ω i ∧ alphaLow t ω i ≤ -P.con i (x t ω)) ∧
      (∀ i, |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) ∧
      ‖g₀ t ω‖ ≤ K ∧ (∀ i, ‖gCon t ω i‖ ≤ K) ∧
      (∀ i ∈ P.approxActiveSet ρ (x t ω),
        ‖gCon t ω i - ∇ (P.con i) (x t ω)‖ ≤ (-P.con i (x t ω)) * K / η) ∧
      (∀ i, |barAlpha t ω i - (-P.con i (x t ω))| ≤
        min ((-P.con i (x t ω)) / 2) ((-P.con i (x t ω)) ^ 2 / (2 * η))) := fun t ht ↦ by
    have hn : ω ∉ _ := fun hm ↦ hnot (Set.mem_biUnion (Finset.mem_range.mpr ht) hm)
    simpa only [Set.mem_ofPred_eq, not_not] using hn
  exact hω (forall_alphaLow_ge_of_good (fun t ↦ x t ω) (fun t ↦ g t ω) (fun t ↦ g₀ t ω)
    (fun t ↦ gCon t ω) (fun t ↦ barAlpha t ω) (fun t ↦ alphaLow t ω) (fun t ↦ thetaHat t ω) T
    (hx0 ω) hcon_cont hls hmfcq hη hηρ hK hlK hL (fun t ht ↦ hstep_eq t ht ω)
    (fun t ht ↦ hg_eq t ht ω) (fun t ht ↦ (hgood t ht).1) (fun t ht ↦ (hgood t ht).2.1)
    (fun t ht ↦ (hgood t ht).2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.1)
    (fun t ht ↦ (hgood t ht).2.2.2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.2.2))

end KeepingDistance

/-! ### 4. Concrete `Fin 2` Sanity Witness -/

section Witness

/-- Concrete sanity witness on `BarrierProgram 2 2`: verifies joint satisfiability of
`HasLipSmoothOn`, `HasSafeStart`, `HasExtendedMFCQ`, `0 < boundaryBarC l K 2 ≤ 1`,
`0 < boundaryConstC l K 2`, and `0 < gammaLowerConst`. -/
theorem exists_keepingDistance_constants_witness :
    ∃ (P : BarrierProgram 2 2) (L₀ M₀ β ρ l K η : ℝ) (L M : Fin 2 → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ i, Continuous (P.con i)) ∧ P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M ∧
      P.HasSafeStart x₀ β ∧ P.HasExtendedMFCQ β ρ l ∧
      0 < η ∧ η ≤ ρ ∧ l ≤ K ∧ 0 < boundaryBarC l K 2 ∧ boundaryBarC l K 2 ≤ 1 ∧
      0 < boundaryConstC l K 2 ∧
      0 < gammaLowerConst 2 (boundaryConstC l K 2) K M₀ η := by
  let P : BarrierProgram 2 2 := ⟨fun z ↦ z 0, fun i z ↦ z i - 1⟩
  let L₀ : ℝ := 1; let M₀ : ℝ := 1; let β : ℝ := 1; let ρ : ℝ := 1 / 2
  let l : ℝ := 1 / 2; let K : ℝ := 1; let η : ℝ := 1 / 2
  let L : Fin 2 → ℝ := fun _ ↦ 1; let M : Fin 2 → ℝ := fun _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hproj_grad : ∀ (j : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j - c)
        (EuclideanSpace.single j (1 : ℝ)) x := fun j c x ↦ by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j - c) =
        fun z ↦ ⟪EuclideanSpace.single j (1 : ℝ), z⟫_ℝ - c :=
      funext fun z ↦ by simp [EuclideanSpace.inner_single_left]
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    refine ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.sub_const c).congr_fderiv ?_
    ext v; simp
  have hobj_grad : ∀ x, ∇ P.obj x = EuclideanSpace.single 0 (1 : ℝ) := fun x ↦ by
    simpa [P] using (hproj_grad 0 0 x).gradient
  have hcon_grad : ∀ i x, ∇ (P.con i) x = EuclideanSpace.single i (1 : ℝ) := fun i x ↦
    (hproj_grad i 1 x).gradient
  have hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M := by
    refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
      fun x _ ↦ by simpa [P] using (hproj_grad 0 0 x).differentiableAt,
      fun i x _ ↦ (hproj_grad i 1 x).differentiableAt, ?_, ?_, ?_, ?_⟩
    · intro x _ y _; simpa [P, L₀, Real.dist_eq] using PiLp.norm_apply_le (x - y) 0
    · intro i x _ y _
      rw [show P.con i x - P.con i y = (x - y) i by simp [P], show L i = 1 from rfl, one_mul]
      exact PiLp.norm_apply_le (x - y) i
    · intro x _ y _; rw [hobj_grad x, hobj_grad y, sub_self, norm_zero]; positivity
    · intro i x _ y _; rw [hcon_grad i x, hcon_grad i y, sub_self, norm_zero]; positivity
  have hmfcq : P.HasExtendedMFCQ β ρ l := by
    refine ⟨by norm_num [ρ], by norm_num [ρ, β], by norm_num [l], fun x _ ↦ ?_⟩
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have hs_norm : ‖s‖ = 1 := by
      have hsq : ‖s‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          div_pow, one_pow, Real.sq_sqrt zero_le_two]
        norm_num
      nlinarith [norm_nonneg s]
    refine ⟨s, hs_norm, fun i _ ↦ ?_⟩
    rw [hcon_grad i x, real_inner_comm]
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hs_i : s i = 1 / Real.sqrt 2 := by fin_cases i <;> simp [s]
    rw [hs_i, one_div, show l = (2 : ℝ)⁻¹ by norm_num [l]]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr zero_lt_two)
      (by rw [Real.sqrt_lt' zero_lt_two]; norm_num)
  have hbarC_pos := boundaryBarC_pos (show 0 < l by norm_num [l]) (show 0 < K by norm_num [K]) 2
  have hbarC_le := boundaryBarC_le_one
    (show 0 ≤ K by norm_num [K]) (show l ≤ K by norm_num [l, K]) 2
  have hconst_pos := boundaryConstC_pos (show 0 < l by norm_num [l]) (show 0 < K by norm_num [K]) 2
  exact ⟨P, L₀, M₀, β, ρ, l, K, η, L, M, x₀,
    fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).sub continuous_const,
    hls, ⟨zero_lt_one, fun i ↦ by simp [P, x₀, β]⟩, hmfcq,
    by norm_num [η], by norm_num [η, ρ], by norm_num [l, K],
    hbarC_pos, hbarC_le, hconst_pos,
    gammaLowerConst_pos hconst_pos (by norm_num [K]) (by norm_num [M₀]) (by norm_num [η])⟩

end Witness

end Papers.arxiv_2207_10415

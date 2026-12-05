module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingCorollariesMain

/-!
# Shifting Debiasing Corollaries: Non-Degenerate Two-Dimensional Joint Witness

This module constructs an explicit non-degenerate two-dimensional symmetric witness jointly
satisfying all hypotheses and conclusions of `shifting_quadratic_corollary` and
`shifting_limit_corollary` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.exists_shifting_corollaries_witness`:
  non-degenerate two-dimensional symmetric witness jointly satisfying all hypotheses and
  conclusions of `shifting_quadratic_corollary` and `shifting_limit_corollary` with
  $\sigma_1 > 0$ and $\sigma_2 > 0$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{coro:quad}` (§3, Corollary 1): `exists_shifting_corollaries_witness`.
- `\label{coro:limit}` (§3, Corollary 2): `exists_shifting_corollaries_witness`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 3: Non-Degenerate Two-Dimensional Joint Witness for Both Corollaries -/

private noncomputable def witnessX0 : EuclideanSpace ℝ (Fin 2) :=
  stdBasis (0 : Fin 2)

private noncomputable def witnessV : EuclideanSpace ℝ (Fin 2) :=
  stdBasis (0 : Fin 2) + stdBasis (1 : Fin 2)

private noncomputable def witnessMu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (witnessX0 - witnessV) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (witnessX0 + witnessV)

private lemma witnessX0_zero : witnessX0 0 = 1 := by
  simp [witnessX0, stdBasis_apply]

private lemma witnessX0_one : witnessX0 1 = 0 := by
  simp [witnessX0, stdBasis_apply]

private lemma witnessV_apply (a : Fin 2) : witnessV a = 1 := by
  fin_cases a <;> simp [witnessV, PiLp.add_apply, stdBasis_apply]

private lemma isProbabilityMeasure_witnessMu : IsProbabilityMeasure witnessMu := by
  refine ⟨?_⟩
  simp only [witnessMu, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, one_div, ENNReal.inv_two_add_inv_two]

private lemma integrable_witnessMu {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) : Integrable f witnessMu := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  exact ((integrable_dirac (eNorm_lt_top (x := f _))).smul_measure hhalf).add_measure
    ((integrable_dirac (eNorm_lt_top (x := f _))).smul_measure hhalf)

private lemma hasFiniteMomentsUpTo8_witnessMu : HasFiniteMomentsUpTo8 witnessMu :=
  (hasFiniteMomentsUpTo8_iff _).mpr fun k _ ↦
    integrable_witnessMu (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ k)

private lemma integral_witnessMu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂witnessMu =
      (1 / 2 : ℝ) • f (witnessX0 - witnessV) + (1 / 2 : ℝ) • f (witnessX0 + witnessV) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessX0 - witnessV)) :=
    (integrable_dirac (eNorm_lt_top (x := f _))).smul_measure hhalf
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (witnessX0 + witnessV)) :=
    (integrable_dirac (eNorm_lt_top (x := f _))).smul_measure hhalf
  rw [witnessMu, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private lemma xStar_witnessMu : xStar witnessMu = witnessX0 := by
  rw [xStar_def, integral_witnessMu (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma isSymmetricAbout_witnessMu : IsSymmetricAbout witnessMu (xStar witnessMu) := by
  rw [isSymmetricAbout_iff, xStar_witnessMu]
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (2 : ℝ) • witnessX0 - x
  have hT_meas : Measurable T := (continuous_const.sub continuous_id).measurable
  have hT1 : T (witnessX0 - witnessV) = witnessX0 + witnessV := by
    ext i
    simp only [T, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hT2 : T (witnessX0 + witnessV) = witnessX0 - witnessV := by
    ext i
    simp only [T, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  change Measure.map T witnessMu = witnessMu
  rw [witnessMu, Measure.map_add _ _ hT_meas,
    Measure.map_smul _ hT_meas.aemeasurable, Measure.map_smul _ hT_meas.aemeasurable,
    Measure.map_dirac, Measure.map_dirac, hT1, hT2, add_comm]

private lemma moment2Matrix_witnessMu (a b : Fin 2) : moment2Matrix witnessMu a b = 1 := by
  rw [moment2Matrix_apply, xStar_witnessMu, integral_witnessMu]
  simp only [PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, witnessV_apply]
  ring

/-- Joint non-degenerate two-dimensional intended-domain witness for `shifting_quadratic_corollary`
and `shifting_limit_corollary`: taking $\mu = \frac{1}{2} \delta_{(0,-1)} + \frac{1}{2}
\delta_{(2,1)}$ symmetric about $\mathbf{x}^* = (1, 0)$, $A = I_2 \succ 0$, $b = 0$,
$F(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T A \mathbf{x} + b$, and $C_K = 2$ satisfies all
hypotheses and strict MSE reduction conclusions of both corollaries simultaneously with
$\sigma_1 = 1 > 0$, $\sigma_2 = 2 > 0$, and $\sigma_4 = 0$. -/
theorem exists_shifting_corollaries_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (b C_K : ℝ),
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * quadForm A x + b
      IsProbabilityMeasure μ ∧
      HasFiniteMomentsUpTo8 μ ∧
      IsSymmetricAbout μ (xStar μ) ∧
      A.PosDef ∧
      0 < C_K ∧
      0 < sigma1 F μ ∧
      0 < sigma2 F μ ∧
      quadForm (moment2Matrix μ)
        (WithLp.toLp 2 (A *ᵥ (fun i : Fin 2 ↦ xStar μ i))) / C_K <
        (Matrix.trace (A * moment2Matrix μ)) ^ 2 / 4 ∧
      HasBoundedFourthDeriv F ∧
      -4 * sigma4 F μ < (sigma2 F μ) ^ 2 ∧
      (∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
        jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
            (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
          ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n) ∧
      (∃ C_K₀ : ℝ, 0 < C_K₀ ∧ ∀ C_K' : ℝ, C_K₀ ≤ C_K' →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K' * (n : ℝ) ≤ (K : ℝ) →
          jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
              (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
            ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n) := by
  have : IsProbabilityMeasure witnessMu := isProbabilityMeasure_witnessMu
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA_pos : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    rw [Matrix.one_mulVec]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2)
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (x 1))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (x 0)) (mul_self_pos.mpr h1)
  have hAsymm : ∀ a c : Fin 2, A a c = A c a :=
    fun a c ↦ hA_pos.isHermitian.isSymm.apply c a
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * quadForm A x + (0 : ℝ)
  have hquad_val :
      quadForm (moment2Matrix witnessMu)
        (WithLp.toLp 2 (A *ᵥ (fun i : Fin 2 ↦ xStar witnessMu i))) = 1 := by
    change quadForm (moment2Matrix witnessMu)
      (WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i : Fin 2 ↦ xStar witnessMu i))) = 1
    rw [Matrix.one_mulVec, xStar_witnessMu, quadForm_def]
    simp only [Fin.sum_univ_two, moment2Matrix_witnessMu, witnessX0_zero, witnessX0_one]
    norm_num
  have htrace_val : Matrix.trace (A * moment2Matrix witnessMu) = 2 := by
    change Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) * moment2Matrix witnessMu) = 2
    rw [one_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two, moment2Matrix_witnessMu]
    norm_num
  have hσ1 : sigma1 F witnessMu = 1 := by
    simpa only [F, hquad_val] using sigma1_halfQuad hAsymm (0 : ℝ) witnessMu
  have hσ2 : sigma2 F witnessMu = 2 := by
    simpa only [F, htrace_val] using sigma2_halfQuad hAsymm (0 : ℝ) witnessMu
  have hσ4 : sigma4 F witnessMu = 0 := sigma4_halfQuad hAsymm (0 : ℝ) witnessMu
  have hF : HasBoundedFourthDeriv F := hasBoundedFourthDeriv_halfQuad hAsymm (0 : ℝ)
  have hCK : (0 : ℝ) < 2 := by norm_num
  have hquad_cond :
      quadForm (moment2Matrix witnessMu)
        (WithLp.toLp 2 (A *ᵥ (fun i : Fin 2 ↦ xStar witnessMu i))) / (2 : ℝ) <
        (Matrix.trace (A * moment2Matrix witnessMu)) ^ 2 / 4 := by
    rw [hquad_val, htrace_val]
    norm_num
  have hlim_cond : -4 * sigma4 F witnessMu < (sigma2 F witnessMu) ^ 2 := by
    rw [hσ4, hσ2]
    norm_num
  refine ⟨witnessMu, A, 0, 2, isProbabilityMeasure_witnessMu,
    hasFiniteMomentsUpTo8_witnessMu, isSymmetricAbout_witnessMu, hA_pos, hCK, ?_, ?_,
    hquad_cond, hF, hlim_cond, ?_, ?_⟩
  · rw [hσ1]
    norm_num
  · rw [hσ2]
    norm_num
  · exact shifting_quadratic_corollary witnessMu hasFiniteMomentsUpTo8_witnessMu
      isSymmetricAbout_witnessMu A hA_pos 0 hCK hquad_cond
  · exact shifting_limit_corollary witnessMu hasFiniteMomentsUpTo8_witnessMu hF
      isSymmetricAbout_witnessMu hlim_cond

end Papers.arxiv_2208_07996

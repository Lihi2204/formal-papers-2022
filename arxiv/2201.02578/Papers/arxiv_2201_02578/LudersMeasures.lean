module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mitra, "Quantifying unsharpness of
   observables in an outcome-independent way", arXiv:2201.02578 (v1),
   https://arxiv.org/abs/2201.02578, DOI: https://doi.org/10.1007/s10773-022-05219-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02578.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Lüders Instrument-Based Unsharpness Measures and White-Noise Monotonicity

This module formalizes Sections 3.1 and 3.2 of Arindam Mitra, *"Quantifying unsharpness of
observables in an outcome-independent way"* (`arXiv:2201.02578v1`):
1. Conditional post-measurement states `ludersPostState`, conditional outcome-repeatability
   probabilities `ludersCondRepeatProb`, decomposition of `ludersRepeatProb`, and strict
   non-repeatability for unsharp POVMs (Section 3.1).
2. State-dependent bounds, eigenvector attainment, minimum-eigenvalue formula, faithfulness of
   $\mathcal{E}^L$ and $\mathcal{E}'^L$, outcome-relabeling invariance, tight upper bounds
   $1 - 1 / |\iota|$ achieved by the uniform POVM $\mathcal{T}^n$, finite ensemble-averaging
   linearity, and unitary conjugation invariance (Section 3.1, Lemmas 1–2, Remark 1).
3. Concrete counterexamples showing non-monotonicity of $\mathcal{E}^L$ and $\mathcal{E}'^L$ under
   coarse-graining and general convex combinations (Section 3.2, Examples 1–2).
4. Exact formulas and monotonicity of $\mathcal{E}^L$ and $\mathcal{E}'^L$ under white-noise
   fuzzification $\mathcal{A}^\lambda$ (Section 3.2, Theorems 1–2, Corollaries 1–2).

## Main declarations

- `Papers.arxiv_2201_02578.ludersPostState`,
  `Papers.arxiv_2201_02578.ludersCondRepeatProb`,
  `Papers.arxiv_2201_02578.isDensityOperator_ludersPostState`,
  `Papers.arxiv_2201_02578.ludersCondRepeatProb_eq_div`,
  `Papers.arxiv_2201_02578.ludersRepeatProb_eq_sum_cond`,
  `Papers.arxiv_2201_02578.exists_isDensityOperator_ludersCondRepeatProb_lt_one`: Lüders
  conditional repeatability and strict sub-unit repeatability on unsharp observables.
- `Papers.arxiv_2201_02578.ludersUnsharpnessState_le_ludersUnsharpness`,
  `Papers.arxiv_2201_02578.exists_isDensityOperator_ludersUnsharpnessState_eq`,
  `Papers.arxiv_2201_02578.ludersUnsharpness_eq_one_sub_minEigenvalue`,
  `Papers.arxiv_2201_02578.ludersUnsharpness_eq_zero_iff_isSharpPOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_eq_zero_iff_isSharpPOVM`: spectral formula and
  faithfulness of $\mathcal{E}^L$ and $\mathcal{E}'^L$.
- `Papers.arxiv_2201_02578.ludersUnsharpness_le_one_sub_inv_card`,
  `Papers.arxiv_2201_02578.ludersUnsharpness_uniformPOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_le_one_sub_inv_card`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_uniformPOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpness_unitaryConj`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_unitaryConj`: tight upper bounds, relabeling
  invariance, ensemble averaging, and unitary invariance.
- `Papers.arxiv_2201_02578.ex1POVM`, `Papers.arxiv_2201_02578.ex1Coarse`,
  `Papers.arxiv_2201_02578.ex2Sharp`, `Papers.arxiv_2201_02578.ex2ConvexMix`: coarse-graining
  and convex-mixing non-monotonicity examples.
- `Papers.arxiv_2201_02578.ludersUnsharpness_whiteNoisePOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpness_le_whiteNoisePOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpness_whiteNoisePOVM_antitone`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_whiteNoisePOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_le_whiteNoisePOVM`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_whiteNoisePOVM_antitone`: white-noise
  monotonicity theorems and corollaries.

## Source correspondence

- `unsharpness_of-observables_v3.tex`:
  - Section 3.1 (, Eqs. (5)–(12)): `ludersPostState`,
    `ludersCondRepeatProb`, `ludersCondRepeatProb_eq_div`, `ludersCondRepeatProb_le_one`,
    `ludersCondRepeatProb_eq_one_of_isSharpPOVM`, `ludersRepeatProb_eq_sum_cond`,
    `exists_isDensityOperator_ludersCondRepeatProb_lt_one`, `ludersUnsharpnessState_nonneg`,
    `ludersUnsharpnessState_le_ludersUnsharpness`,
    `exists_isDensityOperator_ludersUnsharpnessState_eq`,
    `ludersUnsharpness_eq_one_sub_minEigenvalue`, `ludersUnsharpness_eq_zero_iff_isSharpPOVM`,
    `ludersUnsharpness_pos_iff_not_isSharpPOVM`, `ludersUnsharpnessAvg_nonneg`,
    `ludersUnsharpnessAvg_eq_zero_iff_isSharpPOVM`,
    `ludersUnsharpnessAvg_pos_iff_not_isSharpPOVM`, `ludersUnsharpness_comp_equiv`,
    `ludersUnsharpnessAvg_comp_equiv`, `ludersUnsharpnessState_avg`
  - Lemma 1: `ludersUnsharpness_le_one_sub_inv_card`,
    `ludersUnsharpness_uniformPOVM`
  - Lemma 2: `ludersUnsharpnessAvg_le_ludersUnsharpness`,
    `ludersUnsharpnessAvg_le_one_sub_inv_card`, `ludersUnsharpnessAvg_uniformPOVM`
  - Remark 1: `eMatrix_unitaryConj`, `ludersUnsharpness_unitaryConj`,
    `ludersUnsharpnessAvg_unitaryConj`
  - Section 3.2:
    - Example 1: `ex1POVM`, `ex1Coarse`, `isPOVM_ex1POVM`,
      `isPOVM_ex1Coarse`, `isSharpPOVM_ex1Coarse`, `not_isSharpPOVM_ex1POVM`,
      `ludersUnsharpness_ex1POVM`, `ludersUnsharpness_pos_ex1POVM`,
      `ludersUnsharpness_ex1Coarse`, `ludersUnsharpnessAvg_ex1POVM`,
      `ludersUnsharpnessAvg_pos_ex1POVM`, `ludersUnsharpnessAvg_ex1Coarse`
    - Example 2: `ex2Sharp`, `isSharpPOVM_ex2Sharp`, `ex2ConvexMix`,
      `isPOVM_ex2ConvexMix`, `isSharpPOVM_ex2ConvexMix_zero`, `ex2ConvexMix_one`,
      `ludersUnsharpness_ex2ConvexMix_le`, `ludersUnsharpnessAvg_ex2ConvexMix_le`
    - Theorem 1: `eMatrix_whiteNoisePOVM`, `one_sub_eMatrix_whiteNoisePOVM`,
      `ludersUnsharpness_whiteNoisePOVM`, `ludersUnsharpness_le_whiteNoisePOVM`
    - Corollary 1: `whiteNoisePOVM_whiteNoisePOVM`,
      `ludersUnsharpness_whiteNoisePOVM_antitone`
    - Theorem 2: `ludersUnsharpnessAvg_whiteNoisePOVM`,
      `ludersUnsharpnessAvg_le_whiteNoisePOVM`
    - Corollary 2: `ludersUnsharpnessAvg_whiteNoisePOVM_antitone`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02578

open QuantumInformation
open scoped InnerProductSpace ComplexOrder

section ConditionalRepeatability

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Post-measurement state
$\rho'_i = \frac{\sqrt{A_i}\rho\sqrt{A_i}}{\mathrm{Re}\,\mathrm{Tr}(\rho A_i)}$
after obtaining outcome $i$ under Lüders' instrument for a POVM $\mathcal{A}$ on state $\rho$. -/
noncomputable def ludersPostState {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) : H →ₗ[ℂ] H :=
  (((LinearMap.trace ℂ H (ρ * A i)).re : ℂ)⁻¹) • ludersInstrument hA i ρ

/-- Definitional expansion of `ludersPostState`. -/
lemma ludersPostState_def {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) :
    ludersPostState hA ρ i =
      (((LinearMap.trace ℂ H (ρ * A i)).re : ℂ)⁻¹) • ludersInstrument hA i ρ := by
  rfl

/-- Evaluation of `ludersPostState` on a vector $x \in H$. -/
@[simp]
lemma ludersPostState_apply {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) (x : H) :
    ludersPostState hA ρ i x =
      (((LinearMap.trace ℂ H (ρ * A i)).re : ℂ)⁻¹) •
        (hA.isPositive i).sqrt (ρ ((hA.isPositive i).sqrt x)) := by
  simp [ludersPostState_def, mul_apply_eq_comp]

/-- Conditional repeatability probability $p_{ii} = \mathrm{Re}\,\mathrm{Tr}(\rho'_i A_i)$
of obtaining outcome $i$ again immediately after obtaining outcome $i$ under Lüders'
instrument. -/
noncomputable def ludersCondRepeatProb {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) : ℝ :=
  (LinearMap.trace ℂ H (ludersPostState hA ρ i * A i)).re

/-- Definitional expansion of `ludersCondRepeatProb`. -/
lemma ludersCondRepeatProb_def {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) :
    ludersCondRepeatProb hA ρ i = (LinearMap.trace ℂ H (ludersPostState hA ρ i * A i)).re := by
  rfl

/-- When $\rho$ is positive and outcome $i$ has strictly positive Born probability
$p_i = \mathrm{Re}\,\mathrm{Tr}(\rho A_i) > 0$, the conditional Lüders post-measurement state
`ludersPostState hA ρ i` is a density operator. -/
theorem isDensityOperator_ludersPostState {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) {i : ι}
    (hp : 0 < (LinearMap.trace ℂ H (ρ * A i)).re) :
    IsDensityOperator (ludersPostState hA ρ i) := by
  rw [isDensityOperator_iff, ludersPostState_def]
  have hpos_inst : (ludersInstrument hA i ρ).IsPositive :=
    ((isOperatorInstrument_ludersInstrument hA).isCompletelyPositive i).isPositive hρ
  have hinv_nn : (0 : ℂ) ≤ (((LinearMap.trace ℂ H (ρ * A i)).re : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hp.le, rfl⟩
  refine ⟨hpos_inst.smul_of_nonneg hinv_nn, ?_⟩
  rw [map_smul, smul_eq_mul, (isCompatibleInstrument_ludersInstrument hA).trace_apply i ρ]
  have him : (LinearMap.trace ℂ H (ρ * A i)).im = 0 :=
    im_trace_mul_eq_zero_of_isPositive hρ (hA.isPositive i)
  have hreal : LinearMap.trace ℂ H (ρ * A i) = ((LinearMap.trace ℂ H (ρ * A i)).re : ℂ) :=
    Complex.ext rfl him
  rw [hreal]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')

private lemma trace_ludersInstrument_mul_effect {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) :
    LinearMap.trace ℂ H (ludersInstrument hA i ρ * A i) =
      LinearMap.trace ℂ H (ρ * (A i * A i)) := by
  let S := (hA.isPositive i).sqrt
  have hsq : S * S = A i := (hA.isPositive i).sqrt_sq
  have hcomm : S * A i * S = A i * A i := by
    calc
      S * A i * S = S * (S * S) * S := by rw [hsq]
      _ = (S * S) * (S * S) := by simp only [mul_assoc]
      _ = A i * A i := by rw [hsq]
  calc
    LinearMap.trace ℂ H (ludersInstrument hA i ρ * A i)
        = LinearMap.trace ℂ H (S * (ρ * S * A i)) := by
          rw [ludersInstrument_apply]
          simp only [S, mul_assoc]
    _ = LinearMap.trace ℂ H ((ρ * S * A i) * S) := LinearMap.trace_mul_comm ℂ _ _
    _ = LinearMap.trace ℂ H (ρ * (S * A i * S)) := by simp only [mul_assoc]
    _ = LinearMap.trace ℂ H (ρ * (A i * A i)) := by rw [hcomm]

private lemma ludersCondRepeatProb_eq_inv_mul {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) (i : ι) :
    ludersCondRepeatProb hA ρ i =
      ((LinearMap.trace ℂ H (ρ * A i)).re)⁻¹ *
        (LinearMap.trace ℂ H (ρ * (A i * A i))).re := by
  rw [ludersCondRepeatProb_def, ludersPostState_def, smul_mul_assoc, map_smul, smul_eq_mul,
    trace_ludersInstrument_mul_effect hA ρ i, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-- Conditional repeatability probability formula $p_{ii} = \frac{\mathrm{Re}\,\mathrm{Tr}(\rho
A_i^2)}{\mathrm{Re}\,\mathrm{Tr}(\rho A_i)}$ when outcome $i$ occurs with positive probability.
-/
theorem ludersCondRepeatProb_eq_div {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (ρ : H →ₗ[ℂ] H) {i : ι} (hp : 0 < (LinearMap.trace ℂ H (ρ * A i)).re) :
    ludersCondRepeatProb hA ρ i =
      (LinearMap.trace ℂ H (ρ * (A i * A i))).re / (LinearMap.trace ℂ H (ρ * A i)).re := by
  have hne : (LinearMap.trace ℂ H (ρ * A i)).re ≠ 0 := hp.ne'
  rw [ludersCondRepeatProb_eq_inv_mul, div_eq_inv_mul]

/-- For a positive operator $\rho$ and outcome $i$ with positive Born probability, the
conditional repeatability probability is nonnegative. -/
theorem ludersCondRepeatProb_nonneg {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) {i : ι}
    (hp : 0 < (LinearMap.trace ℂ H (ρ * A i)).re) :
    0 ≤ ludersCondRepeatProb hA ρ i := by
  rw [ludersCondRepeatProb_eq_div hA ρ hp]
  exact div_nonneg (re_trace_mul_nonneg_of_isPositive hρ (hA.isPositive i).sq_isPositive) hp.le

/-- For a positive operator $\rho$ and outcome $i$ with positive Born probability, the
conditional repeatability probability is at most $1$. -/
theorem ludersCondRepeatProb_le_one {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) {i : ι}
    (hp : 0 < (LinearMap.trace ℂ H (ρ * A i)).re) :
    ludersCondRepeatProb hA ρ i ≤ 1 := by
  rw [ludersCondRepeatProb_eq_div hA ρ hp, div_le_one hp]
  have hdiff : 0 ≤ (LinearMap.trace ℂ H (ρ * (A i - A i * A i))).re :=
    re_trace_mul_nonneg_of_isPositive hρ (hA.sq_le_self i)
  rw [mul_sub, map_sub, Complex.sub_re, sub_nonneg] at hdiff
  exact hdiff

/-- For a sharp observable (PVM), every outcome occurring with positive probability repeats with
conditional probability $p_{ii} = 1$. -/
theorem ludersCondRepeatProb_eq_one_of_isSharpPOVM {A : ι → (H →ₗ[ℂ] H)} (hA : IsSharpPOVM A)
    (ρ : H →ₗ[ℂ] H) {i : ι} (hp : 0 < (LinearMap.trace ℂ H (ρ * A i)).re) :
    ludersCondRepeatProb hA.isPOVM ρ i = 1 := by
  rw [ludersCondRepeatProb_eq_div hA.isPOVM ρ hp, hA.sq_eq_self i, div_self hp.ne']

/-- Total repeatability probability decomposes over outcomes as
$\mathcal{P}^L(\rho; \mathcal{A}) = \sum_i p_i p_{ii}$. -/
theorem ludersRepeatProb_eq_sum_cond {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ludersRepeatProb ρ A =
      ∑ i, (LinearMap.trace ℂ H (ρ * A i)).re * ludersCondRepeatProb hA ρ i := by
  rw [ludersRepeatProb_def, eMatrix_def, Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp_nn : 0 ≤ (LinearMap.trace ℂ H (ρ * A i)).re :=
    re_trace_mul_nonneg_of_isPositive hρ.isPositive (hA.isPositive i)
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · rw [← hp0, zero_mul]
    have hsq_nn : 0 ≤ (LinearMap.trace ℂ H (ρ * (A i * A i))).re :=
      re_trace_mul_nonneg_of_isPositive hρ.isPositive (hA.isPositive i).sq_isPositive
    have hdiff_nn : 0 ≤ (LinearMap.trace ℂ H (ρ * (A i - A i * A i))).re :=
      re_trace_mul_nonneg_of_isPositive hρ.isPositive (hA.sq_le_self i)
    rw [mul_sub, map_sub, Complex.sub_re, ← hp0, zero_sub, neg_nonneg] at hdiff_nn
    exact le_antisymm hdiff_nn hsq_nn
  · rw [ludersCondRepeatProb_eq_div hA ρ hp_pos, mul_div_cancel₀ _ hp_pos.ne']

/-- Every unsharp POVM admits a pure density operator $\rho$ and outcome $j$ with positive Born
probability $p_j > 0$ and strictly sub-unit conditional repeatability $p_{jj} < 1$. -/
theorem exists_isDensityOperator_ludersCondRepeatProb_lt_one {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (hnot : ¬ IsSharpPOVM A) :
    ∃ (ρ : H →ₗ[ℂ] H) (j : ι), IsDensityOperator ρ ∧
      0 < (LinearMap.trace ℂ H (ρ * A j)).re ∧ ludersCondRepeatProb hA ρ j < 1 := by
  obtain ⟨j, hj⟩ := (not_isSharpPOVM_iff_exists_sq_lt hA).mp hnot
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hj.ne (Subsingleton.elim _ _)
  let D : H →ₗ[ℂ] H := A j - A j * A j
  have hD_pos : D.IsPositive := hA.sq_le_self j
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hj.ne.symm
  have hD_norm_pos : 0 < ‖D.toContinuousLinearMap‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hD_ne ?_
    ext x
    have hx := DFunLike.congr_fun h0 x
    simpa [LinearMap.coe_toContinuousLinearMap'] using hx
  obtain ⟨v, hv_norm, _, hv_inner⟩ := hD_pos.exists_unit_eigenvector_opNorm
  let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ v v : H →ₗ[ℂ] H)
  have hρ : IsDensityOperator ρ := isDensityOperator_rankOne hv_norm
  have htr_Aj : LinearMap.trace ℂ H (ρ * A j) = ⟪v, A j v⟫_ℂ := by
    rw [LinearMap.trace_mul_comm]
    exact trace_mul_rankOne_self (A j) v
  have htr_Aj2 : LinearMap.trace ℂ H (ρ * (A j * A j)) = ⟪v, (A j * A j) v⟫_ℂ := by
    rw [LinearMap.trace_mul_comm]
    exact trace_mul_rankOne_self (A j * A j) v
  have hgap : (LinearMap.trace ℂ H (ρ * A j)).re -
      (LinearMap.trace ℂ H (ρ * (A j * A j))).re = ‖D.toContinuousLinearMap‖ := by
    rw [htr_Aj, htr_Aj2, ← Complex.sub_re, ← inner_sub_right]
    change (⟪v, D v⟫_ℂ).re = ‖D.toContinuousLinearMap‖
    rw [hv_inner]
    simp
  have hsq_nn : 0 ≤ (LinearMap.trace ℂ H (ρ * (A j * A j))).re :=
    re_trace_mul_nonneg_of_isPositive hρ.isPositive (hA.isPositive j).sq_isPositive
  have hp_pos : 0 < (LinearMap.trace ℂ H (ρ * A j)).re := by linarith
  have hlt : (LinearMap.trace ℂ H (ρ * (A j * A j))).re <
      (LinearMap.trace ℂ H (ρ * A j)).re := by linarith
  refine ⟨ρ, j, hρ, hp_pos, ?_⟩
  rw [ludersCondRepeatProb_eq_div hA ρ hp_pos, div_lt_one hp_pos]
  exact hlt

end ConditionalRepeatability

section LudersFaithfulness

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- For any POVM $\mathcal{A}$ and density operator $\rho$, the state-dependent Lüders
unsharpness $\mathcal{E}^L(\rho; \mathcal{A})$ is nonnegative. -/
theorem ludersUnsharpnessState_nonneg {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    0 ≤ ludersUnsharpnessState ρ A := by
  rw [ludersUnsharpnessState_eq_re_trace hρ A]
  exact re_trace_mul_nonneg_of_isPositive hρ.isPositive (eMatrix_le_one hA)

/-- State-dependent Lüders unsharpness is bounded above by the worst-case measure:
$\mathcal{E}^L(\rho; \mathcal{A}) \le \mathcal{E}^L(\mathcal{A})$. -/
theorem ludersUnsharpnessState_le_ludersUnsharpness {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) :
    ludersUnsharpnessState ρ A ≤ ludersUnsharpness A := by
  rw [ludersUnsharpnessState_eq_re_trace hρ A, ludersUnsharpness_def]
  have hle := hρ.isPositive.re_trace_mul_le_opNorm_mul_re_trace (eMatrix_le_one hA)
  simp only [RCLike.re_to_complex, hρ.trace_eq_one, Complex.one_re, mul_one] at hle
  exact hle

/-- On a nontrivial space, every POVM admits a pure density operator achieving
$\mathcal{E}^L(\rho; \mathcal{A}) = \mathcal{E}^L(\mathcal{A})$. -/
theorem exists_isDensityOperator_ludersUnsharpnessState_eq [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ∃ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ ∧
      ludersUnsharpnessState ρ A = ludersUnsharpness A := by
  obtain ⟨v, hv_norm, _, hv_inner⟩ :=
    (eMatrix_le_one hA).exists_unit_eigenvector_opNorm
  let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ v v : H →ₗ[ℂ] H)
  have hρ : IsDensityOperator ρ := isDensityOperator_rankOne hv_norm
  refine ⟨ρ, hρ, ?_⟩
  rw [ludersUnsharpnessState_eq_re_trace hρ A, ludersUnsharpness_def,
    LinearMap.trace_mul_comm, trace_mul_rankOne_self, hv_inner]
  simp

/-- Spectral expression $\mathcal{E}^L(\mathcal{A}) = 1 - \lambda_{\min}(E^{\mathcal{A}})$
on any nontrivial finite-dimensional Hilbert space. -/
theorem ludersUnsharpness_eq_one_sub_minEigenvalue [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpness A = 1 - (eMatrix_isPositive hA).isSymmetric.minEigenvalue := by
  rw [ludersUnsharpness_def]
  exact (eMatrix_isPositive hA).opNorm_one_sub_eq_one_sub_minEigenvalue (eMatrix_le_one hA)

/-- For a POVM $\mathcal{A}$, $E^{\mathcal{A}} = 1$ if and only if $\mathcal{A}$ is sharp. -/
theorem eMatrix_eq_one_iff_isSharpPOVM {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    eMatrix A = 1 ↔ IsSharpPOVM A := by
  refine ⟨fun heq ↦ ⟨hA, fun i ↦ ?_⟩, fun hs ↦ ?_⟩
  · have hsum_zero : ∑ j : ι, (A j - A j * A j) = 0 := by
      rw [Finset.sum_sub_distrib, hA.sum_eq_one, ← eMatrix_def, heq, sub_self]
    have hle_sum : A i - A i * A i ≤ ∑ j : ι, (A j - A j * A j) := by
      classical
      rw [LinearMap.le_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ A j - A j * A j)
        (Finset.mem_univ i), add_sub_cancel_left]
      exact LinearMap.isPositive_sum _ fun j _ ↦ hA.sq_le_self j
    rw [hsum_zero] at hle_sum
    have hnorm0 : ‖(A i - A i * A i).toContinuousLinearMap‖ ≤ 0 := by
      simpa using (hA.sq_le_self i).opNorm_le_of_le hle_sum
    have hclm0 : (A i - A i * A i).toContinuousLinearMap = 0 :=
      norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
    have hsub0 : A i - A i * A i = 0 := by
      ext x
      have hx := DFunLike.congr_fun hclm0 x
      simpa [LinearMap.coe_toContinuousLinearMap'] using hx
    exact (sub_eq_zero.mp hsub0).symm
  · rw [eMatrix_def]
    simp_rw [hs.sq_eq_self]
    exact hA.sum_eq_one

/-- Faithfulness of $\mathcal{E}^L$: $\mathcal{E}^L(\mathcal{A}) = 0$ if and only if
$\mathcal{A}$ is a sharp observable (PVM). -/
theorem ludersUnsharpness_eq_zero_iff_isSharpPOVM
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpness A = 0 ↔ IsSharpPOVM A := by
  rw [← eMatrix_eq_one_iff_isSharpPOVM hA, ludersUnsharpness_def, norm_eq_zero]
  refine ⟨fun hclm ↦ ?_, fun heq ↦ ?_⟩
  · have hsub0 : 1 - eMatrix A = 0 := by
      ext x
      have hx := DFunLike.congr_fun hclm x
      simpa [LinearMap.coe_toContinuousLinearMap'] using hx
    exact (sub_eq_zero.mp hsub0).symm
  · ext x
    simp [heq]

/-- Strict positivity characterization of $\mathcal{E}^L$: $\mathcal{E}^L(\mathcal{A}) > 0$ if
and only if $\mathcal{A}$ is unsharp. -/
theorem ludersUnsharpness_pos_iff_not_isSharpPOVM
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    0 < ludersUnsharpness A ↔ ¬ IsSharpPOVM A := by
  rw [ludersUnsharpness_def, lt_iff_le_and_ne, and_iff_right (norm_nonneg _), ne_comm, Ne,
    ← ludersUnsharpness_def, ludersUnsharpness_eq_zero_iff_isSharpPOVM hA]

/-- For any POVM $\mathcal{A}$ on a nontrivial Hilbert space, the state-averaged Lüders
unsharpness $\mathcal{E}'^L(\mathcal{A})$ is nonnegative. -/
theorem ludersUnsharpnessAvg_nonneg [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    0 ≤ ludersUnsharpnessAvg A := by
  rw [ludersUnsharpnessAvg_def]
  exact ludersUnsharpnessState_nonneg hA isDensityOperator_maximallyMixedState

/-- Faithfulness of $\mathcal{E}'^L$: on a nontrivial Hilbert space,
$\mathcal{E}'^L(\mathcal{A}) = 0$ if and only if $\mathcal{A}$ is sharp. -/
theorem ludersUnsharpnessAvg_eq_zero_iff_isSharpPOVM [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg A = 0 ↔ IsSharpPOVM A := by
  rw [← eMatrix_eq_one_iff_isSharpPOVM hA, ludersUnsharpnessAvg_eq_re_trace]
  have hd_pos : (0 : ℝ) < (Module.finrank ℂ H : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_eq_zero_iff, or_iff_left hd_pos.ne']
  have him : (LinearMap.trace ℂ H (1 - eMatrix A)).im = 0 :=
    (Complex.nonneg_iff.mp (eMatrix_le_one hA).trace_nonneg).2.symm
  have htr_iff : (LinearMap.trace ℂ H (1 - eMatrix A)).re = 0 ↔
      LinearMap.trace ℂ H (1 - eMatrix A) = 0 :=
    ⟨fun hre ↦ Complex.ext hre him, fun htr ↦ by rw [htr, Complex.zero_re]⟩
  rw [htr_iff, ← (eMatrix_le_one hA).eq_zero_iff_trace_eq_zero, sub_eq_zero, eq_comm]

/-- Strict positivity characterization of $\mathcal{E}'^L$: on a nontrivial Hilbert space,
$\mathcal{E}'^L(\mathcal{A}) > 0$ if and only if $\mathcal{A}$ is unsharp. -/
theorem ludersUnsharpnessAvg_pos_iff_not_isSharpPOVM [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    0 < ludersUnsharpnessAvg A ↔ ¬ IsSharpPOVM A := by
  rw [lt_iff_le_and_ne, and_iff_right (ludersUnsharpnessAvg_nonneg hA), ne_comm, Ne,
    ludersUnsharpnessAvg_eq_zero_iff_isSharpPOVM hA]

end LudersFaithfulness

section InvarianceAndUpperBounds

variable {ι ι' H : Type*} [Fintype ι] [Fintype ι'] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- Bijective relabeling of outcomes leaves the $E$-matrix invariant. -/
theorem eMatrix_comp_equiv (A : ι → (H →ₗ[ℂ] H)) (e : ι' ≃ ι) :
    eMatrix (A ∘ e) = eMatrix A := by
  rw [eMatrix_def, eMatrix_def]
  exact e.sum_comp fun i ↦ A i * A i

/-- Bijective relabeling of outcomes leaves $\mathcal{E}^L(\mathcal{A})$ invariant. -/
theorem ludersUnsharpness_comp_equiv [FiniteDimensional ℂ H] (A : ι → (H →ₗ[ℂ] H))
    (e : ι' ≃ ι) :
    ludersUnsharpness (A ∘ e) = ludersUnsharpness A := by
  rw [ludersUnsharpness_def, ludersUnsharpness_def, eMatrix_comp_equiv]

/-- Bijective relabeling of outcomes leaves $\mathcal{E}'^L(\mathcal{A})$ invariant. -/
theorem ludersUnsharpnessAvg_comp_equiv (A : ι → (H →ₗ[ℂ] H)) (e : ι' ≃ ι) :
    ludersUnsharpnessAvg (A ∘ e) = ludersUnsharpnessAvg A := by
  rw [ludersUnsharpnessAvg_def, ludersUnsharpnessState_def, ludersRepeatProb_def,
    ludersUnsharpnessAvg_def, ludersUnsharpnessState_def, ludersRepeatProb_def,
    eMatrix_comp_equiv]

variable [FiniteDimensional ℂ H]

/-- Lemma 1 (, Section 3.1): upper bound for $\mathcal{E}^L$ — for any POVM
$\mathcal{A}$ indexed by $\iota$ on a nontrivial finite-dimensional Hilbert space,
$\mathcal{E}^L(\mathcal{A}) \le 1 - \frac{1}{|\iota|}$. -/
theorem ludersUnsharpness_le_one_sub_inv_card [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ludersUnsharpness A ≤ 1 - 1 / (Fintype.card ι : ℝ) := by
  rw [ludersUnsharpness_eq_one_sub_minEigenvalue hA]
  obtain ⟨v, hv_norm, _, hv_re⟩ :=
    (eMatrix_isPositive hA).isSymmetric.exists_unit_eigenvector_minEigenvalue
  let x : ι → ℝ := fun i ↦ (⟪v, A i v⟫_ℂ).re
  have hx_sum : ∑ i : ι, x i = 1 := by
    simp only [x, ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, hA.sum_eq_one]
    change (⟪v, v⟫_ℂ).re = 1
    rw [inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hx_sq_le : ∀ i : ι, x i ^ 2 ≤ (⟪v, A i (A i v)⟫_ℂ).re := fun i ↦ by
    have h1 : |x i| ≤ ‖⟪v, A i v⟫_ℂ‖ := Complex.abs_re_le_norm _
    have h2 : ‖⟪v, A i v⟫_ℂ‖ ≤ ‖v‖ * ‖A i v‖ := norm_inner_le_norm v (A i v)
    rw [hv_norm, one_mul] at h2
    have hsq : x i ^ 2 ≤ ‖A i v‖ ^ 2 := by
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
    have hinner : (⟪v, A i (A i v)⟫_ℂ).re = ‖A i v‖ ^ 2 := by
      rw [← hA.isSymmetric i v (A i v), inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rwa [hinner]
  have hsum_sq_le : ∑ i : ι, x i ^ 2 ≤ (eMatrix_isPositive hA).isSymmetric.minEigenvalue := by
    calc
      ∑ i : ι, x i ^ 2 ≤ ∑ i : ι, (⟪v, A i (A i v)⟫_ℂ).re :=
        Finset.sum_le_sum fun i _ ↦ hx_sq_le i
      _ = (⟪v, eMatrix A v⟫_ℂ).re := by
        simp only [← Complex.re_sum, ← inner_sum, eMatrix_apply]
      _ = (eMatrix_isPositive hA).isSymmetric.minEigenvalue := hv_re
  have hcs : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    rw [Finset.card_univ, hx_sum, one_pow] at hsq
    exact hsq
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr hA.card_pos_of_nontrivial
  have hinv_le :
      1 / (Fintype.card ι : ℝ) ≤ (eMatrix_isPositive hA).isSymmetric.minEigenvalue := by
    rw [div_le_iff₀ hcard_pos, mul_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_le hcard_pos.le)
  linarith

omit [FiniteDimensional ℂ H] in
/-- The $E$-matrix of the uniform white-noise observable $\mathcal{T}^n$ equals
$\frac{1}{n}\mathrm{id}_H$. -/
theorem eMatrix_uniformPOVM {n : ℕ} (hn : 0 < n) :
    eMatrix (uniformPOVM H n) = ((n : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) := by
  rw [eMatrix_def]
  simp only [uniformPOVM_apply, smul_mul_smul_comm, mul_one, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

/-- The uniform $n$-outcome observable $\mathcal{T}^n$ achieves the upper bound
$\mathcal{E}^L(\mathcal{T}^n) = 1 - \frac{1}{n}$. -/
theorem ludersUnsharpness_uniformPOVM [Nontrivial H] {n : ℕ} (hn : 0 < n) :
    ludersUnsharpness (uniformPOVM H n) = 1 - 1 / (n : ℝ) := by
  rw [ludersUnsharpness_def, eMatrix_uniformPOVM hn]
  have hsub :
      (1 : H →ₗ[ℂ] H) - ((n : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) =
        (RCLike.ofReal (0 : ℝ) : ℂ) • (0 : H →ₗ[ℂ] H) +
          (RCLike.ofReal (1 - 1 / (n : ℝ)) : ℂ) • (1 : H →ₗ[ℂ] H) := by
    ext x
    simp [Complex.ofReal_sub, sub_smul]
  have hb : 0 ≤ 1 - 1 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact sub_nonneg.mpr (div_le_one_of_le₀ hn1 (by positivity))
  have hnorm :=
    LinearMap.isPositive_zero.opNorm_smul_add_smul_one_eq (H := H) (𝕜 := ℂ) le_rfl hb
  rw [← hsub] at hnorm
  exact hnorm.trans (by ring)

omit [FiniteDimensional ℂ H] in
/-- The uniform mixture $\frac{1}{k}\sum_{j=1}^k \rho_j$ of density operators is a density
operator when $k > 0$. -/
theorem isDensityOperator_uniformMixture {k : ℕ} (hk : 0 < k)
    {ρ : Fin k → (H →ₗ[ℂ] H)} (hρ : ∀ j, IsDensityOperator (ρ j)) :
    IsDensityOperator (((k : ℂ)⁻¹) • ∑ j : Fin k, ρ j) := by
  rw [isDensityOperator_iff]
  have hpos : (∑ j : Fin k, ρ j).IsPositive :=
    LinearMap.isPositive_sum _ fun j _ ↦ (hρ j).isPositive
  have hinv_nn : (0 : ℂ) ≤ ((k : ℂ)⁻¹) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg k), rfl⟩
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨hpos.smul_of_nonneg hinv_nn, ?_⟩
  simp only [map_smul, map_sum, smul_eq_mul]
  have hsum : (∑ j : Fin k, LinearMap.trace ℂ H (ρ j)) = (k : ℂ) := by
    simp [fun j ↦ (hρ j).trace_eq_one]
  rw [hsum, inv_mul_cancel₀ hk_ne]

omit [FiniteDimensional ℂ H] in
/-- Linearity of state-dependent Lüders unsharpness over finite uniform ensembles: for $k > 0$,
$\frac{1}{k}\sum_{j=1}^k \mathcal{E}^L(\rho_j; \mathcal{A}) =
\mathcal{E}^L(\frac{1}{k}\sum_{j=1}^k \rho_j; \mathcal{A})$. -/
theorem ludersUnsharpnessState_avg {k : ℕ} (hk : 0 < k) (ρ : Fin k → (H →ₗ[ℂ] H))
    (A : ι → (H →ₗ[ℂ] H)) :
    (k : ℝ)⁻¹ * ∑ j : Fin k, ludersUnsharpnessState (ρ j) A =
      ludersUnsharpnessState (((k : ℂ)⁻¹) • ∑ j : Fin k, ρ j) A := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have htr :
      (∑ j : Fin k, (LinearMap.trace ℂ H (ρ j * eMatrix A)).re) =
        (LinearMap.trace ℂ H ((∑ j : Fin k, ρ j) * eMatrix A)).re := by
    rw [Finset.sum_mul, map_sum, Complex.re_sum]
  simp only [ludersUnsharpnessState_def, ludersRepeatProb_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hk_ne,
    htr, smul_mul_assoc, map_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]

/-- The state-averaged Lüders unsharpness $\mathcal{E}'^L(\mathcal{A})$ is bounded above by the
worst-case measure $\mathcal{E}^L(\mathcal{A})$. -/
theorem ludersUnsharpnessAvg_le_ludersUnsharpness [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg A ≤ ludersUnsharpness A := by
  rw [ludersUnsharpnessAvg_def]
  exact ludersUnsharpnessState_le_ludersUnsharpness hA isDensityOperator_maximallyMixedState

/-- Lemma 2 (, Section 3.1): upper bound for $\mathcal{E}'^L$ — for any
POVM $\mathcal{A}$ indexed by $\iota$ on a nontrivial finite-dimensional Hilbert space,
$\mathcal{E}'^L(\mathcal{A}) \le 1 - \frac{1}{|\iota|}$. -/
theorem ludersUnsharpnessAvg_le_one_sub_inv_card [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg A ≤ 1 - 1 / (Fintype.card ι : ℝ) :=
  (ludersUnsharpnessAvg_le_ludersUnsharpness hA).trans (ludersUnsharpness_le_one_sub_inv_card hA)

/-- The uniform $n$-outcome observable $\mathcal{T}^n$ achieves the upper bound
$\mathcal{E}'^L(\mathcal{T}^n) = 1 - \frac{1}{n}$. -/
theorem ludersUnsharpnessAvg_uniformPOVM [Nontrivial H] {n : ℕ} (hn : 0 < n) :
    ludersUnsharpnessAvg (uniformPOVM H n) = 1 - 1 / (n : ℝ) := by
  rw [ludersUnsharpnessAvg_eq_one_sub, eMatrix_uniformPOVM hn, map_smul, LinearMap.trace_one,
    smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hd_ne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [mul_div_cancel_right₀ _ hd_ne, one_div]

omit [FiniteDimensional ℂ H] in
/-- Conjugating a POVM by a unitary equivalence $U : H \simeq_{\ell^2} H$ conjugates its
$E$-matrix: $E^{\mathcal{A}^U} = U^\dagger E^{\mathcal{A}} U$. -/
theorem eMatrix_unitaryConj (A : ι → (H →ₗ[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) :
    eMatrix (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) =
      U.symm.toLinearMap ∘ₗ eMatrix A ∘ₗ U.toLinearMap := by
  ext x
  simp only [eMatrix_apply, LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe, map_sum, U.apply_symm_apply]

/-- Unitary invariance of $\mathcal{E}^L$ in the Heisenberg picture. -/
theorem ludersUnsharpness_unitaryConj (A : ι → (H →ₗ[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) :
    ludersUnsharpness (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) =
      ludersUnsharpness A := by
  let T : H →ₗ[ℂ] H := 1 - eMatrix A
  have hconj : 1 - eMatrix (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) =
      U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap := by
    rw [eMatrix_unitaryConj]
    ext x
    simp [T]
  rw [ludersUnsharpness_def, ludersUnsharpness_def, hconj]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖U.symm (T (U x))‖ ≤ ‖T.toContinuousLinearMap‖ * ‖x‖
    rw [U.symm.norm_map, ← U.norm_map x]
    exact T.toContinuousLinearMap.le_opNorm (U x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx : T x = U ((U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap) (U.symm x)) := by
      simp
    change ‖T x‖ ≤ _
    rw [hx, U.norm_map, ← U.symm.norm_map x]
    exact (U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap).toContinuousLinearMap.le_opNorm (U.symm x)

omit [FiniteDimensional ℂ H] in
/-- Unitary invariance of $\mathcal{E}'^L$ in the Heisenberg picture. -/
theorem ludersUnsharpnessAvg_unitaryConj (A : ι → (H →ₗ[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) :
    ludersUnsharpnessAvg (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) =
      ludersUnsharpnessAvg A := by
  rw [ludersUnsharpnessAvg_eq_one_sub, ludersUnsharpnessAvg_eq_one_sub, eMatrix_unitaryConj]
  have htr : LinearMap.trace ℂ H (U.symm.toLinearMap ∘ₗ eMatrix A ∘ₗ U.toLinearMap) =
      LinearMap.trace ℂ H (eMatrix A) := by
    change LinearMap.trace ℂ H (U.symm.toLinearMap * (eMatrix A * U.toLinearMap)) = _
    rw [LinearMap.trace_mul_comm, mul_assoc]
    have hid : U.toLinearMap * U.symm.toLinearMap = 1 := by
      ext x
      simp
    rw [hid, mul_one]
  rw [htr]

end InvarianceAndUpperBounds

section NonMonotonicityExamples

/-- Three-outcome POVM $\mathcal{A}$ on $\mathbb{C}^3$ with diagonal effects
$\mathrm{diag}(1/2, 1/4, 0)$, $\mathrm{diag}(1/2, 3/4, 0)$, and $\mathrm{diag}(0, 0, 1)$, used to
witness non-monotonicity under coarse-graining and convex mixing. -/
noncomputable def ex1POVM :
    Fin 3 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  ![diagOp ![1 / 2, 1 / 4, 0], diagOp ![1 / 2, 3 / 4, 0], diagOp ![0, 0, 1]]

/-- Definitional expansion of `ex1POVM`. -/
lemma ex1POVM_def :
    ex1POVM =
      ![diagOp ![1 / 2, 1 / 4, 0], diagOp ![1 / 2, 3 / 4, 0], diagOp ![0, 0, 1]] := by
  rfl

/-- First outcome effect of `ex1POVM`. -/
@[simp]
lemma ex1POVM_zero : ex1POVM 0 = diagOp ![1 / 2, 1 / 4, 0] := by rfl

/-- Second outcome effect of `ex1POVM`. -/
@[simp]
lemma ex1POVM_one : ex1POVM 1 = diagOp ![1 / 2, 3 / 4, 0] := by rfl

/-- Third outcome effect of `ex1POVM`. -/
@[simp]
lemma ex1POVM_two : ex1POVM 2 = diagOp ![0, 0, 1] := by rfl

/-- Two-outcome coarse-graining $\mathcal{B} = \{A_0 + A_1, A_2\}$ of `ex1POVM`. -/
noncomputable def ex1Coarse :
    Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  ![ex1POVM 0 + ex1POVM 1, ex1POVM 2]

/-- Definitional expansion of `ex1Coarse`. -/
lemma ex1Coarse_def :
    ex1Coarse = ![ex1POVM 0 + ex1POVM 1, ex1POVM 2] := by
  rfl

/-- First outcome effect of `ex1Coarse`. -/
@[simp]
lemma ex1Coarse_zero : ex1Coarse 0 = ex1POVM 0 + ex1POVM 1 := by rfl

/-- Second outcome effect of `ex1Coarse`. -/
@[simp]
lemma ex1Coarse_one : ex1Coarse 1 = ex1POVM 2 := by rfl

private lemma eMatrix_ex1POVM :
    eMatrix ex1POVM = diagOp ![1 / 2, 5 / 8, 1] := by
  rw [eMatrix_def, Fin.sum_univ_three]
  simp only [ex1POVM_zero, ex1POVM_one, ex1POVM_two, diagOp_mul, diagOp_add]
  congr 1
  ext k
  fin_cases k <;> norm_num

/-- `ex1POVM` is a valid POVM on $\mathbb{C}^3$. -/
theorem isPOVM_ex1POVM : IsOperatorPOVM ex1POVM := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ex1POVM_zero, diagOp_isPositive_iff]
      intro k
      fin_cases k <;> norm_num
    · simp only [Fin.mk_one, Fin.isValue, ex1POVM_one, diagOp_isPositive_iff]
      intro k
      fin_cases k <;> norm_num
    · simp only [Fin.reduceFinMk, ex1POVM_two, diagOp_isPositive_iff]
      intro k
      fin_cases k <;> norm_num
  · rw [Fin.sum_univ_three]
    simp only [ex1POVM_zero, ex1POVM_one, ex1POVM_two, diagOp_add]
    rw [← diagOp_one]
    congr 1
    ext k
    fin_cases k <;> norm_num

/-- The coarse-graining `ex1Coarse` is a valid POVM on $\mathbb{C}^3$. -/
theorem isPOVM_ex1Coarse : IsOperatorPOVM ex1Coarse := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp
    · simpa using (isPOVM_ex1POVM.isPositive 0).add (isPOVM_ex1POVM.isPositive 1)
    · simpa using isPOVM_ex1POVM.isPositive 2
  · rw [Fin.sum_univ_two, ex1Coarse_zero, ex1Coarse_one, ex1POVM_zero, ex1POVM_one, ex1POVM_two,
      diagOp_add, diagOp_add, ← diagOp_one]
    congr 1
    ext k
    fin_cases k <;> norm_num

/-- The coarse-graining `ex1Coarse` is a sharp observable (PVM). -/
theorem isSharpPOVM_ex1Coarse : IsSharpPOVM ex1Coarse := by
  refine ⟨isPOVM_ex1Coarse, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · simp only [ex1Coarse_zero, ex1POVM_zero, ex1POVM_one, diagOp_add, diagOp_mul]
    congr 1
    ext k
    fin_cases k <;> norm_num
  · simp only [ex1Coarse_one, ex1POVM_two, diagOp_mul]
    congr 1
    ext k
    fin_cases k <;> norm_num

/-- `ex1POVM` is unsharp. -/
theorem not_isSharpPOVM_ex1POVM : ¬ IsSharpPOVM ex1POVM := by
  intro h
  have h0 := LinearMap.congr_fun (h.sq_eq_self 0) (EuclideanSpace.single 0 1)
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 0) h0
  norm_num [mul_apply_eq_comp] at hcoord

/-- Exact value $\mathcal{E}^L(\mathcal{A}) = \frac{1}{2}$ for `ex1POVM`. -/
theorem ludersUnsharpness_ex1POVM : ludersUnsharpness ex1POVM = 1 / 2 := by
  rw [ludersUnsharpness_def, eMatrix_ex1POVM, ← diagOp_one, diagOp_sub]
  have heq : diagOp (fun k : Fin 3 ↦ (1 : ℝ) - ![1 / 2, 5 / 8, 1] k) =
      diagOp ![1 / 2, 3 / 8, 0] := by
    congr 1
    ext k
    fin_cases k <;> norm_num
  rw [heq]
  exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 0
    (fun k ↦ by fin_cases k <;> norm_num)

/-- Positivity of $\mathcal{E}^L$ on `ex1POVM`. -/
theorem ludersUnsharpness_pos_ex1POVM : 0 < ludersUnsharpness ex1POVM := by
  rw [ludersUnsharpness_ex1POVM]
  norm_num

/-- Coarse-graining `ex1Coarse` has vanishing $\mathcal{E}^L$. -/
theorem ludersUnsharpness_ex1Coarse : ludersUnsharpness ex1Coarse = 0 :=
  (ludersUnsharpness_eq_zero_iff_isSharpPOVM isPOVM_ex1Coarse).mpr isSharpPOVM_ex1Coarse

/-- Exact value $\mathcal{E}'^L(\mathcal{A}) = \frac{7}{24}$ for `ex1POVM`. -/
theorem ludersUnsharpnessAvg_ex1POVM : ludersUnsharpnessAvg ex1POVM = 7 / 24 := by
  rw [ludersUnsharpnessAvg_eq_one_sub, eMatrix_ex1POVM, trace_diagOp, finrank_euclideanSpace_fin,
    Fin.sum_univ_three]
  norm_num

/-- Positivity of $\mathcal{E}'^L$ on `ex1POVM`. -/
theorem ludersUnsharpnessAvg_pos_ex1POVM : 0 < ludersUnsharpnessAvg ex1POVM := by
  rw [ludersUnsharpnessAvg_ex1POVM]
  norm_num

/-- Coarse-graining `ex1Coarse` has vanishing $\mathcal{E}'^L$. -/
theorem ludersUnsharpnessAvg_ex1Coarse : ludersUnsharpnessAvg ex1Coarse = 0 :=
  (ludersUnsharpnessAvg_eq_zero_iff_isSharpPOVM isPOVM_ex1Coarse).mpr isSharpPOVM_ex1Coarse

/-- Computational-basis sharp observable $\mathcal{B} = \{|0\rangle\langle 0|, |1\rangle\langle
1|, |2\rangle\langle 2|\}$ on $\mathbb{C}^3$. -/
noncomputable def ex2Sharp :
    Fin 3 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  ![diagOp ![1, 0, 0], diagOp ![0, 1, 0], diagOp ![0, 0, 1]]

/-- Definitional expansion of `ex2Sharp`. -/
lemma ex2Sharp_def :
    ex2Sharp = ![diagOp ![1, 0, 0], diagOp ![0, 1, 0], diagOp ![0, 0, 1]] := by
  rfl

/-- First outcome effect of `ex2Sharp`. -/
@[simp]
lemma ex2Sharp_zero : ex2Sharp 0 = diagOp ![1, 0, 0] := by rfl

/-- Second outcome effect of `ex2Sharp`. -/
@[simp]
lemma ex2Sharp_one : ex2Sharp 1 = diagOp ![0, 1, 0] := by rfl

/-- Third outcome effect of `ex2Sharp`. -/
@[simp]
lemma ex2Sharp_two : ex2Sharp 2 = diagOp ![0, 0, 1] := by rfl

/-- `ex2Sharp` is a sharp observable (PVM) on $\mathbb{C}^3$. -/
theorem isSharpPOVM_ex2Sharp : IsSharpPOVM ex2Sharp := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ex2Sharp_zero, diagOp_isPositive_iff]
      intro k
      fin_cases k <;> norm_num
    · simp only [Fin.mk_one, Fin.isValue, ex2Sharp_one, diagOp_isPositive_iff]
      intro k
      fin_cases k <;> norm_num
    · simp only [Fin.reduceFinMk, ex2Sharp_two, diagOp_isPositive_iff]
      intro k
      fin_cases k <;> norm_num
  · rw [Fin.sum_univ_three]
    simp only [ex2Sharp_zero, ex2Sharp_one, ex2Sharp_two, diagOp_add]
    rw [← diagOp_one]
    congr 1
    ext k
    fin_cases k <;> norm_num
  · fin_cases i <;> dsimp <;>
      simp only [ex2Sharp_zero, ex2Sharp_one, ex2Sharp_two, diagOp_mul] <;>
      congr 1 <;> ext k <;> fin_cases k <;> norm_num

/-- Convex combination $\mathcal{C}^\lambda_i = \lambda A_i + (1 - \lambda) B_i$ of `ex1POVM`
and `ex2Sharp` on $\mathbb{C}^3$. -/
noncomputable def ex2ConvexMix (lam : ℝ) (i : Fin 3) :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (lam : ℂ) • ex1POVM i + ((1 - lam : ℝ) : ℂ) • ex2Sharp i

/-- Definitional expansion of `ex2ConvexMix`. -/
lemma ex2ConvexMix_def (lam : ℝ) (i : Fin 3) :
    ex2ConvexMix lam i = (lam : ℂ) • ex1POVM i + ((1 - lam : ℝ) : ℂ) • ex2Sharp i := by
  rfl

/-- Evaluation of `ex2ConvexMix` on a vector $x \in \mathbb{C}^3$. -/
@[simp]
lemma ex2ConvexMix_apply (lam : ℝ) (i : Fin 3) (x : EuclideanSpace ℂ (Fin 3)) :
    ex2ConvexMix lam i x = (lam : ℂ) • ex1POVM i x + ((1 - lam : ℝ) : ℂ) • ex2Sharp i x := by
  rfl

private lemma ex2ConvexMix_zero (lam : ℝ) :
    ex2ConvexMix lam 0 = diagOp ![1 - lam / 2, lam / 4, 0] := by
  rw [ex2ConvexMix_def, ex1POVM_zero, ex2Sharp_zero, diagOp_smul_real, diagOp_smul_real,
    diagOp_add]
  congr 1
  ext k
  fin_cases k <;> simp <;> ring

private lemma ex2ConvexMix_one_idx (lam : ℝ) :
    ex2ConvexMix lam 1 = diagOp ![lam / 2, 1 - lam / 4, 0] := by
  rw [ex2ConvexMix_def, ex1POVM_one, ex2Sharp_one, diagOp_smul_real, diagOp_smul_real,
    diagOp_add]
  congr 1
  ext k
  fin_cases k <;> simp <;> ring

private lemma ex2ConvexMix_two (lam : ℝ) :
    ex2ConvexMix lam 2 = diagOp ![0, 0, 1] := by
  rw [ex2ConvexMix_def, ex1POVM_two, ex2Sharp_two, diagOp_smul_real, diagOp_smul_real,
    diagOp_add]
  congr 1
  ext k
  fin_cases k <;> simp

private lemma one_sub_eMatrix_ex2ConvexMix (lam : ℝ) :
    1 - eMatrix (ex2ConvexMix lam) =
      diagOp ![lam - lam ^ 2 / 2, lam / 2 - lam ^ 2 / 8, 0] := by
  rw [eMatrix_def, Fin.sum_univ_three, ex2ConvexMix_zero, ex2ConvexMix_one_idx,
    ex2ConvexMix_two, diagOp_mul, diagOp_mul, diagOp_mul, diagOp_add, diagOp_add, ← diagOp_one,
    diagOp_sub]
  congr 1
  ext k
  fin_cases k <;> simp <;> ring

/-- For every $\lambda \in [0, 1]$, the convex combination `ex2ConvexMix lam` is a POVM. -/
theorem isPOVM_ex2ConvexMix {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsOperatorPOVM (ex2ConvexMix lam) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hc1 : (0 : ℂ) ≤ (lam : ℂ) := Complex.nonneg_iff.mpr ⟨hlam0, rfl⟩
    have hc2 : (0 : ℂ) ≤ ((1 - lam : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hlam1, rfl⟩
    exact ((isPOVM_ex1POVM.isPositive i).smul_of_nonneg hc1).add
      ((isSharpPOVM_ex2Sharp.isPOVM.isPositive i).smul_of_nonneg hc2)
  · simp only [ex2ConvexMix_def, Finset.sum_add_distrib, ← Finset.smul_sum,
      isPOVM_ex1POVM.sum_eq_one, isSharpPOVM_ex2Sharp.isPOVM.sum_eq_one, ← add_smul]
    have hcoeff : (lam : ℂ) + ((1 - lam : ℝ) : ℂ) = 1 := by
      push_cast
      ring
    rw [hcoeff, one_smul]

/-- At $\lambda = 0$, the convex combination `ex2ConvexMix 0` reduces to the sharp observable
`ex2Sharp`. -/
theorem isSharpPOVM_ex2ConvexMix_zero : IsSharpPOVM (ex2ConvexMix 0) := by
  have heq : ex2ConvexMix 0 = ex2Sharp := by
    ext i x
    simp [ex2ConvexMix_def]
  rw [heq]
  exact isSharpPOVM_ex2Sharp

/-- At $\lambda = 1$, the convex combination `ex2ConvexMix 1` equals `ex1POVM`. -/
theorem ex2ConvexMix_one : ex2ConvexMix 1 = ex1POVM := by
  ext i x
  simp [ex2ConvexMix_def]

/-- For every $\lambda \in [0, 1]$, $\mathcal{E}^L(\mathcal{C}^\lambda) \le
\mathcal{E}^L(\mathcal{A})$. -/
theorem ludersUnsharpness_ex2ConvexMix_le {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ludersUnsharpness (ex2ConvexMix lam) ≤ ludersUnsharpness ex1POVM := by
  rw [ludersUnsharpness_def, one_sub_eMatrix_ex2ConvexMix, ludersUnsharpness_ex1POVM]
  have hw_nn : ∀ k : Fin 3, 0 ≤ ![lam - lam ^ 2 / 2, lam / 2 - lam ^ 2 / 8, 0] k := fun k ↦ by
    fin_cases k <;> dsimp <;> nlinarith
  have hw_max : ∀ k : Fin 3,
      ![lam - lam ^ 2 / 2, lam / 2 - lam ^ 2 / 8, 0] k ≤
        ![lam - lam ^ 2 / 2, lam / 2 - lam ^ 2 / 8, 0] 0 := fun k ↦ by
    fin_cases k <;> dsimp <;> nlinarith
  rw [opNorm_diagOp_eq_of_nonneg hw_nn 0 hw_max]
  dsimp
  nlinarith

/-- For every $\lambda \le 1$ (in particular for $\lambda \in [0, 1]$),
$\mathcal{E}'^L(\mathcal{C}^\lambda) \le \mathcal{E}'^L(\mathcal{A})$. -/
theorem ludersUnsharpnessAvg_ex2ConvexMix_le {lam : ℝ} (hlam1 : lam ≤ 1) :
    ludersUnsharpnessAvg (ex2ConvexMix lam) ≤ ludersUnsharpnessAvg ex1POVM := by
  rw [ludersUnsharpnessAvg_eq_re_trace, one_sub_eMatrix_ex2ConvexMix, trace_diagOp,
    finrank_euclideanSpace_fin, Fin.sum_univ_three, ludersUnsharpnessAvg_ex1POVM]
  have h2 : ![lam - lam ^ 2 / 2, lam / 2 - lam ^ 2 / 8, 0] 2 = 0 := by rfl
  simp only [h2, Complex.add_re, Complex.ofReal_re, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, add_zero]
  norm_num
  nlinarith

end NonMonotonicityExamples

section WhiteNoiseMonotonicity

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Under white-noise fuzzification $\mathcal{A}^\lambda$, the $E$-matrix transforms as
$E^{\mathcal{A}^\lambda} = \lambda^2 E^{\mathcal{A}} +
\frac{1 - \lambda^2}{|\iota|}\mathrm{id}_H$. -/
theorem eMatrix_whiteNoisePOVM [Nontrivial H] (lam : ℝ) {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    eMatrix (whiteNoisePOVM lam A) =
      ((lam ^ 2 : ℝ) : ℂ) • eMatrix A +
        (((1 - lam ^ 2) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
  let c : ℂ := (((1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ)
  have hterm : ∀ i : ι,
      whiteNoisePOVM lam A i * whiteNoisePOVM lam A i =
        ((lam ^ 2 : ℝ) : ℂ) • (A i * A i) + (2 * (lam : ℂ) * c) • A i + (c * c) • 1 := by
    intro i
    rw [whiteNoisePOVM_apply]
    change ((lam : ℂ) • A i + c • 1) * ((lam : ℂ) • A i + c • 1) = _
    have hcomm : (c * (lam : ℂ)) • A i + ((lam : ℂ) * c) • A i = (2 * (lam : ℂ) * c) • A i := by
      rw [← add_smul]
      congr 1
      ring
    calc
      ((lam : ℂ) • A i + c • 1) * ((lam : ℂ) • A i + c • 1)
          = ((lam ^ 2 : ℝ) : ℂ) • (A i * A i) +
              ((c * (lam : ℂ)) • A i + ((lam : ℂ) * c) • A i) + (c * c) • 1 := by
            simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul]
            rw [← Complex.ofReal_mul, ← sq]
            simp only [add_assoc]
      _ = ((lam ^ 2 : ℝ) : ℂ) • (A i * A i) + (2 * (lam : ℂ) * c) • A i + (c * c) • 1 := by
            rw [hcomm]
  rw [eMatrix_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hA.sum_eq_one, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card ι), smul_smul, ← eMatrix_def,
    add_assoc, ← add_smul]
  congr 2
  dsimp [c]
  push_cast
  field_simp [hcard_ne]
  ring

/-- Shifted white-noise $E$-matrix identity:
$\mathrm{id}_H - E^{\mathcal{A}^\lambda} = \lambda^2 (\mathrm{id}_H - E^{\mathcal{A}}) +
(1 - \lambda^2)(1 - \frac{1}{|\iota|})\mathrm{id}_H$. -/
theorem one_sub_eMatrix_whiteNoisePOVM [Nontrivial H] (lam : ℝ) {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    1 - eMatrix (whiteNoisePOVM lam A) =
      ((lam ^ 2 : ℝ) : ℂ) • (1 - eMatrix A) +
        (((1 - lam ^ 2) * (1 - 1 / (Fintype.card ι : ℝ)) : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
  rw [eMatrix_whiteNoisePOVM lam hA, smul_sub]
  have h1 : (1 : H →ₗ[ℂ] H) - ((((lam ^ 2 : ℝ) : ℂ) • eMatrix A) +
      (((1 - lam ^ 2) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H)) =
      (((lam ^ 2 : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) - ((lam ^ 2 : ℝ) : ℂ) • eMatrix A) +
        (((1 - lam ^ 2) * (1 - 1 / (Fintype.card ι : ℝ)) : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
    have hcoeff : (1 : ℂ) = ((lam ^ 2 : ℝ) : ℂ) +
        (((1 - lam ^ 2) / (Fintype.card ι : ℝ) : ℝ) : ℂ) +
        (((1 - lam ^ 2) * (1 - 1 / (Fintype.card ι : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    conv_lhs =>
      arg 1
      rw [← one_smul ℂ (1 : H →ₗ[ℂ] H), hcoeff, add_smul, add_smul]
    abel
  exact h1

variable [FiniteDimensional ℂ H]

/-- Theorem 1 (, Section 3.2): exact white-noise formula for
$\mathcal{E}^L$: for $\lambda \in [0, 1]$,
$\mathcal{E}^L(\mathcal{A}^\lambda) = \lambda^2 \mathcal{E}^L(\mathcal{A}) +
(1 - \lambda^2)(1 - \frac{1}{|\iota|})$. -/
theorem ludersUnsharpness_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpness (whiteNoisePOVM lam A) =
      lam ^ 2 * ludersUnsharpness A +
        (1 - lam ^ 2) * (1 - 1 / (Fintype.card ι : ℝ)) := by
  have ha : 0 ≤ lam ^ 2 := sq_nonneg lam
  have h1m : 0 ≤ 1 - lam ^ 2 := sub_nonneg.mpr (by nlinarith [hlam0, hlam1])
  have hcard1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast hA.card_pos_of_nontrivial
  have hinv : 0 ≤ 1 - 1 / (Fintype.card ι : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hcard1 (by positivity))
  have hb : 0 ≤ (1 - lam ^ 2) * (1 - 1 / (Fintype.card ι : ℝ)) := mul_nonneg h1m hinv
  have hnorm := (eMatrix_le_one hA).opNorm_smul_add_smul_one_eq ha hb
  rw [ludersUnsharpness_def, one_sub_eMatrix_whiteNoisePOVM lam hA]
  exact hnorm.trans (by rw [ludersUnsharpness_def])

/-- Monotonicity of $\mathcal{E}^L$ under white-noise fuzzification: for $\lambda \in [0, 1]$,
$\mathcal{E}^L(\mathcal{A}) \le \mathcal{E}^L(\mathcal{A}^\lambda)$. -/
theorem ludersUnsharpness_le_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpness A ≤ ludersUnsharpness (whiteNoisePOVM lam A) := by
  rw [ludersUnsharpness_whiteNoisePOVM hlam0 hlam1 hA]
  have h1m : 0 ≤ 1 - lam ^ 2 := sub_nonneg.mpr (by nlinarith [hlam0, hlam1])
  have hgap : 0 ≤ (1 - 1 / (Fintype.card ι : ℝ)) - ludersUnsharpness A :=
    sub_nonneg.mpr (ludersUnsharpness_le_one_sub_inv_card hA)
  nlinarith

omit [FiniteDimensional ℂ H] in
/-- Composition law for white-noise fuzzification:
$(\mathcal{A}^\lambda)^\gamma = \mathcal{A}^{\gamma\lambda}$. -/
theorem whiteNoisePOVM_whiteNoisePOVM (γ lam : ℝ) (A : ι → (H →ₗ[ℂ] H)) :
    whiteNoisePOVM γ (whiteNoisePOVM lam A) = whiteNoisePOVM (γ * lam) A := by
  ext i x
  simp only [whiteNoisePOVM_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 1
  · rw [← Complex.ofReal_mul]
  · congr 2
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    ring

/-- Corollary 1 (, Section 3.2): antitonicity of
$\mathcal{E}^L(\mathcal{A}^\lambda)$ in the visibility parameter $\lambda$:
for $0 \le \lambda_2 \le \lambda_1 \le 1$,
$\mathcal{E}^L(\mathcal{A}^{\lambda_1}) \le \mathcal{E}^L(\mathcal{A}^{\lambda_2})$. -/
theorem ludersUnsharpness_whiteNoisePOVM_antitone [Nontrivial H] {lam₁ lam₂ : ℝ}
    (hlam₂0 : 0 ≤ lam₂) (hlam₂₁ : lam₂ ≤ lam₁) (hlam₁1 : lam₁ ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpness (whiteNoisePOVM lam₁ A) ≤ ludersUnsharpness (whiteNoisePOVM lam₂ A) := by
  rcases eq_or_lt_of_le (hlam₂0.trans hlam₂₁) with hzero | hpos
  · have hlam₂_zero : lam₂ = 0 := by linarith
    rw [← hzero, hlam₂_zero]
  · let γ : ℝ := lam₂ / lam₁
    have hγ0 : 0 ≤ γ := div_nonneg hlam₂0 hpos.le
    have hγ1 : γ ≤ 1 := (div_le_one hpos).mpr hlam₂₁
    have hcomp : whiteNoisePOVM lam₂ A = whiteNoisePOVM γ (whiteNoisePOVM lam₁ A) := by
      rw [whiteNoisePOVM_whiteNoisePOVM, div_mul_cancel₀ lam₂ hpos.ne']
    rw [hcomp]
    exact ludersUnsharpness_le_whiteNoisePOVM hγ0 hγ1
      (isPOVM_whiteNoisePOVM (hlam₂0.trans hlam₂₁) hlam₁1 hA)

/-- Theorem 2 (, Section 3.2): exact white-noise formula for
$\mathcal{E}'^L$:
$\mathcal{E}'^L(\mathcal{A}^\lambda) = \lambda^2 \mathcal{E}'^L(\mathcal{A}) +
(1 - \lambda^2)(1 - \frac{1}{|\iota|})$. -/
theorem ludersUnsharpnessAvg_whiteNoisePOVM [Nontrivial H] (lam : ℝ) {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg (whiteNoisePOVM lam A) =
      lam ^ 2 * ludersUnsharpnessAvg A +
        (1 - lam ^ 2) * (1 - 1 / (Fintype.card ι : ℝ)) := by
  rw [ludersUnsharpnessAvg_eq_re_trace, ludersUnsharpnessAvg_eq_re_trace,
    one_sub_eMatrix_whiteNoisePOVM lam hA, map_add, map_smul, map_smul, LinearMap.trace_one,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hd_ne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hd_ne]

/-- Monotonicity of $\mathcal{E}'^L$ under white-noise fuzzification: for $\lambda \in [0, 1]$,
$\mathcal{E}'^L(\mathcal{A}) \le \mathcal{E}'^L(\mathcal{A}^\lambda)$. -/
theorem ludersUnsharpnessAvg_le_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg A ≤ ludersUnsharpnessAvg (whiteNoisePOVM lam A) := by
  rw [ludersUnsharpnessAvg_whiteNoisePOVM lam hA]
  have h1m : 0 ≤ 1 - lam ^ 2 := sub_nonneg.mpr (by nlinarith [hlam0, hlam1])
  have hgap : 0 ≤ (1 - 1 / (Fintype.card ι : ℝ)) - ludersUnsharpnessAvg A :=
    sub_nonneg.mpr (ludersUnsharpnessAvg_le_one_sub_inv_card hA)
  nlinarith

/-- Corollary 2 (, Section 3.2): antitonicity of
$\mathcal{E}'^L(\mathcal{A}^\lambda)$ in the visibility parameter $\lambda$:
for $0 \le \lambda_2 \le \lambda_1 \le 1$,
$\mathcal{E}'^L(\mathcal{A}^{\lambda_1}) \le \mathcal{E}'^L(\mathcal{A}^{\lambda_2})$. -/
theorem ludersUnsharpnessAvg_whiteNoisePOVM_antitone [Nontrivial H] {lam₁ lam₂ : ℝ}
    (hlam₂0 : 0 ≤ lam₂) (hlam₂₁ : lam₂ ≤ lam₁) (hlam₁1 : lam₁ ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg (whiteNoisePOVM lam₁ A) ≤
      ludersUnsharpnessAvg (whiteNoisePOVM lam₂ A) := by
  rcases eq_or_lt_of_le (hlam₂0.trans hlam₂₁) with hzero | hpos
  · have hlam₂_zero : lam₂ = 0 := by linarith
    rw [← hzero, hlam₂_zero]
  · let γ : ℝ := lam₂ / lam₁
    have hγ0 : 0 ≤ γ := div_nonneg hlam₂0 hpos.le
    have hγ1 : γ ≤ 1 := (div_le_one hpos).mpr hlam₂₁
    have hcomp : whiteNoisePOVM lam₂ A = whiteNoisePOVM γ (whiteNoisePOVM lam₁ A) := by
      rw [whiteNoisePOVM_whiteNoisePOVM, div_mul_cancel₀ lam₂ hpos.ne']
    rw [hcomp]
    exact ludersUnsharpnessAvg_le_whiteNoisePOVM hγ0 hγ1
      (isPOVM_whiteNoisePOVM (hlam₂0.trans hlam₂₁) hlam₁1 hA)

end WhiteNoiseMonotonicity

end Papers.arxiv_2201_02578

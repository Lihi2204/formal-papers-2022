module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
 -/

public import Papers.arxiv_2210_01443.RateCorollaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Intended-Domain Non-Vacuity Witness and Additional Source Discrepancy Counterexamples

Constructs a single non-degenerate, non-constant, noisy uniform-`[0, 1]^2` (`d = 2`, `d* = 1`)
joint witness satisfying all standing hypotheses and conclusions of `th1_general_convergence`,
`th2_rate_of_convergence`, and `th3_interaction_rate_of_convergence` simultaneously
(`joint_main_theorems_nonvacuous`), together with compiling counterexamples to two additional
literal printed steps of Kohler and Krzyżak (`arXiv:2210.01443`,
`main.tex`):

* `not_step3_sqrt_beta_bound_le_div_n`: literal Step 3 bound
  `n * E[exp(c5 * Y^2)] / exp(c5 * β_n) ≤ c19 / n` (arising from `|Y_i| ≤ √β_n` at `c4 * c5 = 1`).
* `not_literal_th3_ktilde_overparam_div`: literal ambient-dimension width
  `literalTh3KTilde d dStar n` (`(l * (2^l + 1)^(2*d) + 1)^3` with `l = ⌊log n / (1 + d*)⌋`)
  violating `\label{th1eq3}` for `d = 10, d* = 1, r = 2`.

## Main declarations

* `joint_main_theorems_nonvacuous`
* `not_step3_sqrt_beta_bound_le_div_n`
* `literalTh3KTilde`, `literalTh3KTilde_def`, `not_literal_th3_ktilde_overparam_div`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`):
  - Theorems 1–3 (`\label{th1}`, lines 575–918) and Remark 2
    (lines 716–722): `joint_main_theorems_nonvacuous`.
  - Section 4.2 Step 3 (lines 1288 and 1485–1502): `not_step3_sqrt_beta_bound_le_div_n`.
  - Section 4.6 `\label{se4sub6}` (lines 2736–2743): `literalTh3KTilde`,
    `not_literal_th3_ktilde_overparam_div`.

## Formalization Notes

* Section 4.2 Step 3 (`main.tex` lines 1288 and 1485–1502) writes `|Y_i| ≤ √β_n` and bounds
  `n * P(|Y| > √β_n) ≤ n * E[exp(c5 * Y^2)] / exp(c5 * β_n) ≤ c19 / n`; when `c4 * c5 = 1`
  (permitted by `\label{th1eq6}` and attained by Remark 2), `exp(c5 * β_n) = n` so the upper bound
  equals `E[exp(c5 * Y^2)]`, which fails to be `O(1 / n)` (`not_step3_sqrt_beta_bound_le_div_n`).
* Section 4.6 (`main.tex` lines 2736–2743) prints `l = ⌊log n / (1 + d*)⌋` and
  `\tilde{K}_n = (l * (2^l + 1)^(2*d) + 1)^3` with ambient dimension `d` rather than intrinsic
  dimension `d*`, violating `K_n / (\tilde{K}_n * n^(r + 1)) → ∞` at `K_n = n^(6 d* + r + 2)` when
  `d = 10, d* = 1, r = 2` (`not_literal_th3_ktilde_overparam_div`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

/-! ### 1. Joint Intended-Domain Non-Vacuity Witness (Theorems 1, 2, and 3) -/

section NonVacuityWitness

private lemma abs_sigmoid_sub_le_abs (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ |u - v| := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Real.sigmoid huv
      contDiff_sigmoid_top.continuous.continuousOn
      fun x _ ↦ (Real.hasDerivAt_sigmoid x).differentiableAt.differentiableWithinAt
    have hsl : Real.sigmoid v - Real.sigmoid u = deriv Real.sigmoid c * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      rw [hc, div_mul_cancel₀ _ hne]
    rw [abs_sub_comm (Real.sigmoid u), abs_sub_comm u v, hsl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_sigmoid_le_one c)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Real.sigmoid huv
      contDiff_sigmoid_top.continuous.continuousOn
      fun x _ ↦ (Real.hasDerivAt_sigmoid x).differentiableAt.differentiableWithinAt
    have hsl : Real.sigmoid u - Real.sigmoid v = deriv Real.sigmoid c * (u - v) := by
      have hne : u - v ≠ 0 := sub_ne_zero.mpr huv.ne'
      rw [hc, div_mul_cancel₀ _ hne]
    rw [hsl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_sigmoid_le_one c)

private lemma abs_sigmoid_sub_le_sqrt (u v : ℝ) :
    |Real.sigmoid u - Real.sigmoid v| ≤ |u - v| ^ ((1 / 2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_or_gt |u - v| 1 with hle | hgt
  · have hsq : |u - v| ^ 2 ≤ |u - v| := by nlinarith [abs_nonneg (u - v)]
    calc |Real.sigmoid u - Real.sigmoid v|
        ≤ |u - v| := abs_sigmoid_sub_le_abs u v
      _ = Real.sqrt (|u - v| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt |u - v| := Real.sqrt_le_sqrt hsq
  · have h1 : |Real.sigmoid u - Real.sigmoid v| ≤ 1 := by
      have h0u := Real.sigmoid_nonneg u
      have h1u := Real.sigmoid_le_one u
      have h0v := Real.sigmoid_nonneg v
      have h1v := Real.sigmoid_le_one v
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact h1.trans ((Real.sqrt_one.symm).le.trans (Real.sqrt_le_sqrt hgt.le))

private lemma isPCSmooth_witness_comp :
    IsPCSmooth (1 / 2 : ℝ) 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sigmoid (y 0)) := by
  rw [isPCSmooth_iff_holder_of_le_one (by norm_num) (by norm_num)]
  intro x z
  rw [one_mul]
  refine (abs_sigmoid_sub_le_sqrt (x 0) (z 0)).trans ?_
  have hnorm : |x 0 - z 0| ≤ ‖x - z‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 0
  exact Real.rpow_le_rpow (abs_nonneg _) hnorm (by norm_num)

private lemma isPCSmooth_witness_sum :
    IsPCSmooth (1 / 2 : ℝ) 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∑ I : {S : Finset (Fin 2) // S.card = 1}, Real.sigmoid (coordSubspaceProj I x 0)) := by
  rw [isPCSmooth_iff_holder_of_le_one (by norm_num) (by norm_num)]
  intro x z
  calc |∑ I : {S : Finset (Fin 2) // S.card = 1}, Real.sigmoid (coordSubspaceProj I x 0) -
          ∑ I : {S : Finset (Fin 2) // S.card = 1}, Real.sigmoid (coordSubspaceProj I z 0)|
      = |∑ I : {S : Finset (Fin 2) // S.card = 1},
          (Real.sigmoid (coordSubspaceProj I x 0) - Real.sigmoid (coordSubspaceProj I z 0))| := by
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ I : {S : Finset (Fin 2) // S.card = 1},
          |Real.sigmoid (coordSubspaceProj I x 0) - Real.sigmoid (coordSubspaceProj I z 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I : {S : Finset (Fin 2) // S.card = 1}, ‖x - z‖ ^ ((1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun I _ ↦ ?_
          refine (abs_sigmoid_sub_le_sqrt _ _).trans ?_
          have h1 : |coordSubspaceProj I x 0 - coordSubspaceProj I z 0| ≤
              ‖coordSubspaceProj I (x - z)‖ := by
            have hlin : coordSubspaceProj I x 0 - coordSubspaceProj I z 0 =
                coordSubspaceProj I (x - z) 0 := by
              rw [coordSubspaceProj_apply, coordSubspaceProj_apply, coordSubspaceProj_apply,
                PiLp.sub_apply]
            rw [hlin]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (coordSubspaceProj I (x - z)) 0
          exact Real.rpow_le_rpow (abs_nonneg _)
            (h1.trans (norm_coordSubspaceProj_le I (x - z))) (by norm_num)
    _ = 2 * ‖x - z‖ ^ ((1 / 2 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, card_interactionSubsets]
          norm_num

private lemma sigmoid_zero_lt_sigmoid_one : Real.sigmoid 0 < Real.sigmoid 1 := by
  have hexp : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  have hden : 1 + Real.exp (-1 : ℝ) < 1 + Real.exp 0 := by linarith
  have hpos : 0 < 1 + Real.exp (-1 : ℝ) := by positivity
  simpa [Real.sigmoid, Real.sigmoid_zero] using inv_strictAnti₀ hpos hden

private def witnessNoiseLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)

private lemma isProbabilityMeasure_witnessNoiseLaw : IsProbabilityMeasure witnessNoiseLaw := by
  refine ⟨?_⟩
  simp [witnessNoiseLaw, ENNReal.inv_two_add_inv_two]

private lemma integrable_witnessNoiseLaw {g : ℝ → ℝ} : Integrable g witnessNoiseLaw :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

private lemma integral_id_witnessNoiseLaw : ∫ ξ : ℝ, ξ ∂witnessNoiseLaw = 0 := by
  have h1 : Integrable (fun ξ : ℝ ↦ ξ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable (fun ξ : ℝ ↦ ξ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [witnessNoiseLaw, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma integral_sq_witnessNoiseLaw : ∫ ξ : ℝ, ξ ^ 2 ∂witnessNoiseLaw = 1 / 4 := by
  have h1 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 / 2 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [witnessNoiseLaw, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- **Joint intended-domain non-vacuity witness**: constructs a concrete, non-constant, noisy
uniform-`[0, 1]^2` (`d = 2, d* = 1`) regression model (`p = 1/2, C = 2`, `r = 4, L = 2`,
`c1 = c2 = c4 = c5 = 1, c3 = 2, c6 = 1/4`) simultaneously satisfying all standing hypotheses and
establishing the convergence bounds of `th1_general_convergence`, `th2_rate_of_convergence`, and
`th3_interaction_rate_of_convergence`. -/
theorem joint_main_theorems_nonvacuous :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (_ : IsProbabilityMeasure P)
      (m : EuclideanSpace ℝ (Fin 2) → ℝ)
      (m_comp : {S : Finset (Fin 2) // S.card = 1} → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L_n : ℕ → ℝ) (t_n : ℕ → ℕ),
      SatisfiesHyperparamCond 2 1 1 (1 / 4) ∧
      (P.map (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))).support ⊆
        EuclideanSpace.unitCube 2 ∧
      (∀ I, IsPCSmooth (1 / 2 : ℝ) 1 (m_comp I)) ∧
      (∀ x, m x = ∑ I : {S : Finset (Fin 2) // S.card = 1},
        m_comp I (coordSubspaceProj I x)) ∧
      IsPCSmooth (1 / 2 : ℝ) 2 m ∧
      m 0 ≠ m (EuclideanSpace.single 0 1) ∧
      (∫ z : EuclideanSpace ℝ (Fin 2) × ℝ, (z.2 - m z.1) ^ 2 ∂P = 1 / 4) ∧
      (∀ eps : ℝ, 0 < eps → ∃ c7 > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (∫ p : ParallelDNNWeights (n ^ 18) 2 4 2 × (Fin n → EuclideanSpace ℝ (Fin 2) × ℝ),
          ∫ x : EuclideanSpace ℝ (Fin 2),
            (dnnEstimator Real.sigmoid 2 1 (t_n n) (1 / L_n n)
              (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
            ∂(P.map Prod.fst)
          ∂((initWeightLaw (K := n ^ 18) (d := 2) (r := 4) (L := 2)
              1 1 (1 / 3 : ℝ) n).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
        c7 * ((n : ℝ) ^ ((1 / 3 : ℝ) * 2 + eps) / (n : ℝ) +
          (∑ k : Fin 1, ((0 : ParallelDNNWeights 1 2 4 2) (.outer k)) ^ 2) +
          sSup {val : ℝ | ∃ wBar : ParallelDNNWeights 1 2 4 2,
            (∀ (k : Fin 1) (i : Fin 4) (j : Fin 3),
              |wBar (.input k i j) - (0 : ParallelDNNWeights 1 2 4 2) (.input k i j)| ≤
                Real.log n) ∧
            (∀ (l : Fin 1) (k : Fin 1) (i : Fin 4) (j : Fin 5),
              |wBar (.hidden l k i j) - (0 : ParallelDNNWeights 1 2 4 2) (.hidden l k i j)| ≤
                Real.log n) ∧
            val = ∫ x : EuclideanSpace ℝ (Fin 2),
              ((∑ k : Fin 1, (0 : ParallelDNNWeights 1 2 4 2) (.outer k) *
                parallelSubNet Real.sigmoid wBar k x) - m x) ^ 2 ∂(P.map Prod.fst)})) ∧
      (∀ eps : ℝ, 0 < eps → ∃ c8 > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (∫ p : ParallelDNNWeights (n ^ 18) 2 4 2 × (Fin n → EuclideanSpace ℝ (Fin 2) × ℝ),
          ∫ x : EuclideanSpace ℝ (Fin 2),
            (dnnEstimator Real.sigmoid 2 1 (t_n n) (1 / L_n n)
              (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
            ∂(P.map Prod.fst)
          ∂((initWeightLaw (K := n ^ 18) (d := 2) (r := 4) (L := 2)
              1 1 (1 / ((2 : ℝ) + 1)) n).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
        c8 * (n : ℝ) ^ (-1 / ((2 : ℝ) + 1) + eps)) ∧
      (∀ eps : ℝ, 0 < eps → ∃ c9 > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (∫ p : InteractionDNNWeights (n ^ 12) 2 1 4 2 ×
            (Fin n → EuclideanSpace ℝ (Fin 2) × ℝ),
          ∫ x : EuclideanSpace ℝ (Fin 2),
            (interactionEstimator Real.sigmoid 2 1 (t_n n) (1 / L_n n)
              (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2
            ∂(P.map Prod.fst)
          ∂((interactionInitWeightLaw (K := n ^ 12) (d := 2) (dStar := 1) (r := 4) (L := 2)
              1 1 (1 / ((1 : ℝ) + 1)) n).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
        c9 * (n : ℝ) ^ (-1 / ((1 : ℝ) + 1) + eps)) := by
  have : IsProbabilityMeasure witnessNoiseLaw := isProbabilityMeasure_witnessNoiseLaw
  let m_comp : {S : Finset (Fin 2) // S.card = 1} → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ y ↦ Real.sigmoid (y 0)
  let m : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ I : {S : Finset (Fin 2) // S.card = 1}, m_comp I (coordSubspaceProj I x)
  have hm_comp_smooth : ∀ I, IsPCSmooth (1 / 2 : ℝ) 1 (m_comp I) :=
    fun _ ↦ isPCSmooth_witness_comp
  have hm_smooth : IsPCSmooth (1 / 2 : ℝ) 2 m := isPCSmooth_witness_sum
  have hm_cont : Continuous m := hm_smooth.continuous_of_le_one (by norm_num)
  have hm_meas : Measurable m := hm_cont.measurable
  have hm_bdd_all : ∀ x : EuclideanSpace ℝ (Fin 2), |m x| ≤ 2 := fun x ↦ by
    calc |m x|
        ≤ ∑ I : {S : Finset (Fin 2) // S.card = 1}, |Real.sigmoid (coordSubspaceProj I x 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : {S : Finset (Fin 2) // S.card = 1}, (1 : ℝ) :=
          Finset.sum_le_sum fun I _ ↦ abs_sigmoid_le_one _
      _ = 2 := by rw [Finset.sum_const, Finset.card_univ, card_interactionSubsets]; norm_num
  let gmap : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q ↦ (q.1, m q.1 + q.2)
  have hgmap_cont : Continuous gmap :=
    continuous_fst.prodMk ((hm_cont.comp continuous_fst).add continuous_snd)
  let μ0 : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (EuclideanSpace.unitCubeMeasure 2).prod witnessNoiseLaw
  let P : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := μ0.map gmap
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hgmap_cont.measurable.aemeasurable).mpr inferInstance
  have hP_fst : P.map (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → _) =
      EuclideanSpace.unitCubeMeasure 2 := by
    rw [show P = μ0.map gmap from rfl, Measure.map_map measurable_fst hgmap_cont.measurable]
    change μ0.map Prod.fst = EuclideanSpace.unitCubeMeasure 2
    dsimp [μ0]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsupp : (P.map (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → _)).support ⊆
      EuclideanSpace.unitCube 2 := by
    rw [hP_fst]
    exact Measure.support_subset_of_isClosed (EuclideanSpace.isClosed_unitCube 2)
      (EuclideanSpace.ae_mem_unitCube 2)
  have hsupp_bdd : Bornology.IsBounded
      (P.map (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → _)).support :=
    (EuclideanSpace.isCompact_unitCube 2).isBounded.subset hsupp
  have hhyper : SatisfiesHyperparamCond 2 1 1 (1 / 4) := by
    simpa using satisfiesHyperparamCond_repaired_remark2 (c5 := 1) one_ne_zero
  have hm_ne : m 0 ≠ m (EuclideanSpace.single 0 1) := by
    let I₀ : {S : Finset (Fin 2) // S.card = 1} := ⟨{0}, by decide⟩
    have hI₀_0 : coordSubspaceProj I₀ (EuclideanSpace.single 0 (1 : ℝ)) 0 = 1 := by
      have hmem : (I₀.1.orderEmbOfFin I₀.2 0) ∈ ({0} : Finset (Fin 2)) :=
        Finset.orderEmbOfFin_mem I₀.1 I₀.2 0
      rw [Finset.mem_singleton] at hmem
      rw [coordSubspaceProj_apply, hmem]
      exact PiLp.single_eq_same 2 0 1
    have hle : ∀ I ∈ (Finset.univ : Finset {S : Finset (Fin 2) // S.card = 1}),
        m_comp I (coordSubspaceProj I 0) ≤
          m_comp I (coordSubspaceProj I (EuclideanSpace.single 0 1)) :=
      fun I _ ↦ by
        change Real.sigmoid (coordSubspaceProj I 0 0) ≤
          Real.sigmoid (coordSubspaceProj I (EuclideanSpace.single 0 1) 0)
        rw [coordSubspaceProj_apply, PiLp.zero_apply, coordSubspaceProj_apply]
        by_cases hidx : I.1.orderEmbOfFin I.2 0 = 0
        · rw [hidx, PiLp.single_eq_same]; exact sigmoid_zero_lt_sigmoid_one.le
        · rw [PiLp.single_eq_of_ne 2 hidx]
    have hlt : m 0 < m (EuclideanSpace.single 0 1) := by
      refine Finset.sum_lt_sum hle ⟨I₀, Finset.mem_univ _, ?_⟩
      change Real.sigmoid (coordSubspaceProj I₀ 0 0) <
        Real.sigmoid (coordSubspaceProj I₀ (EuclideanSpace.single 0 1) 0)
      rw [coordSubspaceProj_apply, PiLp.zero_apply, hI₀_0]
      exact sigmoid_zero_lt_sigmoid_one
    exact hlt.ne
  have hae_noise : ∀ᵐ q ∂μ0, |q.2| ≤ (1 / 2 : ℝ) := by
    have h1 : ∀ᵐ ξ ∂witnessNoiseLaw, |ξ| ≤ (1 / 2 : ℝ) := by
      rw [ae_iff, witnessNoiseLaw]
      simp
      norm_num
    exact Measure.quasiMeasurePreserving_snd.ae h1
  have hae_y : ∀ᵐ z ∂P, |z.2| ≤ 5 / 2 := by
    refine (ae_map_iff hgmap_cont.measurable.aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr ?_
    filter_upwards [hae_noise] with q hq
    change |m q.1 + q.2| ≤ 5 / 2
    calc |m q.1 + q.2| ≤ |m q.1| + |q.2| := abs_add_le _ _
      _ ≤ 2 + 1 / 2 := add_le_add (hm_bdd_all q.1) hq
      _ = 5 / 2 := by norm_num
  have hexp : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (1 * z.2 ^ 2)) P := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.pow 2))).aestronglyMeasurable)
      (Real.exp (25 / 4)) ?_
    filter_upwards [hae_y] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_abs z.2, abs_nonneg z.2]
  have hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) P := by
    refine Integrable.of_bound continuous_snd.aestronglyMeasurable (5 / 2) ?_
    filter_upwards [hae_y] with z hz
    exact (Real.norm_eq_abs _).trans_le hz
  have hcond : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] := by
    rw [condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero P hY_int hm_meas ⟨2, hm_bdd_all⟩]
    intro h hh ⟨C, hC⟩
    have hint_map : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (z.2 - m z.1) * h z.1) P :=
      ((measurable_snd.sub (hm_meas.comp measurable_fst)).mul
        (hh.comp measurable_fst)).aestronglyMeasurable
    rw [show P = μ0.map gmap from rfl, integral_map hgmap_cont.measurable.aemeasurable hint_map]
    have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2 * h q.1) μ0 := by
      refine Integrable.of_bound
        ((measurable_snd.mul (hh.comp measurable_fst)).aestronglyMeasurable) ((1 / 2) * |C| + 1) ?_
      filter_upwards [hae_noise] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      have hC' : |h q.1| ≤ |C| := (hC q.1).trans (le_abs_self C)
      nlinarith [abs_nonneg q.2, abs_nonneg (h q.1)]
    have heq_sub :
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ((gmap q).2 - m (gmap q).1) * h (gmap q).1) =
        fun q ↦ q.2 * h q.1 := by
      ext q; dsimp [gmap]; ring
    rw [heq_sub]
    dsimp [μ0]
    rw [integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hmul : ∫ ξ : ℝ, ξ * h x ∂witnessNoiseLaw = h x * ∫ ξ : ℝ, ξ ∂witnessNoiseLaw := by
      simp_rw [mul_comm _ (h x)]
      exact integral_const_mul _ _
    rw [hmul, integral_id_witnessNoiseLaw, mul_zero, Pi.zero_apply]
  have hvar : ∫ z : EuclideanSpace ℝ (Fin 2) × ℝ, (z.2 - m z.1) ^ 2 ∂P = 1 / 4 := by
    have hint_sq : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (z.2 - m z.1) ^ 2) P :=
      ((measurable_snd.sub (hm_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable
    rw [show P = μ0.map gmap from rfl, integral_map hgmap_cont.measurable.aemeasurable hint_sq]
    have heq_sq : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ((gmap q).2 - m (gmap q).1) ^ 2) =
        fun q ↦ q.2 ^ 2 := by
      ext q; dsimp [gmap]; ring
    have hprod_sq_int : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2 ^ 2) μ0 := by
      refine Integrable.of_bound ((measurable_snd.pow_const 2).aestronglyMeasurable) (1 / 4) ?_
      filter_upwards [hae_noise] with q hq
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg q.2]
    rw [heq_sq]
    dsimp [μ0]
    rw [integral_prod _ hprod_sq_int]
    simp_rw [integral_sq_witnessNoiseLaw, integral_const, smul_eq_mul, probReal_univ, one_mul]
  let L_n : ℕ → ℝ := fun n ↦ Real.log n ^ (10 * 2 + 10) * ((n ^ 18 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)
  let t_n : ℕ → ℕ := fun n ↦ Nat.ceil ((1 / 4 : ℝ) * L_n n * Real.log n)
  have hL_lb1 : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * 2 + 10) * ((n ^ 18 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n := fun _ _ ↦ le_rfl
  have hL_lb2 : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * 2 + 10) *
        ((n ^ (6 * 2 + 4 + 2) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n := by
    simpa only [show 6 * 2 + 4 + 2 = 18 by norm_num] using hL_lb1
  have hL_lb3 : ∀ n : ℕ, 1 ≤ n →
      Real.log n ^ (10 * 2 + 10) *
        ((n ^ (6 * 1 + 4 + 2) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ L_n n := fun n hn ↦ by
    have hpow : (n ^ (6 * 1 + 4 + 2) : ℕ) ≤ n ^ 18 :=
      Nat.pow_le_pow_right hn (by norm_num)
    have hrpow : ((n ^ (6 * 1 + 4 + 2) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
        ((n ^ 18 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hpow) (by norm_num)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    exact mul_le_mul_of_nonneg_left hrpow (pow_nonneg hlog_nn _)
  have hK_cap : Tendsto (fun n : ℕ ↦ ((n ^ 18 : ℕ) : ℝ) / (n : ℝ) ^ (19 : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Nat.cast_pow, show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow_le : ((n : ℝ) ^ 18) / (n : ℝ) ^ 19 = (n : ℝ)⁻¹ := by
      rw [pow_succ]; field_simp [hnpos.ne']
    rw [hpow_le]
  have hK_ovp : Tendsto (fun n : ℕ ↦ ((n ^ 18 : ℕ) : ℝ) /
      ((1 : ℝ) * (n : ℝ) ^ ((4 : ℝ) * ((2 : ℝ) + 1) * (1 / 3 : ℝ) + 1))) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (13 : ℕ)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 13 ≠ 0)).comp tendsto_natCast_atTop_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [one_mul, Nat.cast_pow,
      show (4 : ℝ) * ((2 : ℝ) + 1) * (1 / 3 : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [hnpos.ne']
  have hth1 := th1_general_convergence 2 4 2 P hsupp_bdd
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (0 : ℝ) < 19) hhyper hexp hm_meas ⟨2, fun x _ ↦ hm_bdd_all x⟩ hcond
    (K_tilde := fun _ ↦ 1)
    hK_cap (by simpa using hK_ovp) hL_lb1 (fun _ _ ↦ rfl)
    (w := fun _ ↦ 0)
    (fun n hn k ↦ by
      have h := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      simp only [PiLp.zero_apply, abs_zero]; positivity)
    (fun n hn l k i j ↦ by
      have h := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      simp only [PiLp.zero_apply, abs_zero]; positivity)
    (fun n hn k i j ↦ by
      have h := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      simp only [PiLp.zero_apply, abs_zero]; positivity)
    (fun n hn wBar _ _ x _ ↦ by
      have h := Real.log_nonneg (Nat.one_le_cast.mpr hn)
      simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]; positivity)
  have hth2 := th2_rate_of_convergence 2 4 2 (by norm_num) (by norm_num) (by norm_num)
    P hsupp (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    hhyper hexp hm_smooth hcond (t_n := t_n) hL_lb2 (fun _ _ ↦ rfl)
  have hth3 := th3_interaction_rate_of_convergence 2 1 4 2 (by norm_num) (by norm_num) (by norm_num)
    P hsupp (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    one_pos zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    hhyper hexp (m := m) hm_comp_smooth (fun x _ ↦ rfl) hcond (t_n := t_n) hL_lb3 (fun _ _ ↦ rfl)
  refine ⟨P, hP_prob, m, m_comp, L_n, t_n, hhyper, hsupp, hm_comp_smooth, fun _ ↦ rfl, hm_smooth,
    hm_ne, hvar, hth1, ?_, ?_⟩
  · simpa only [show 6 * 2 + 4 + 2 = 18 by norm_num, Nat.cast_ofNat] using hth2
  · simpa only [show 6 * 1 + 4 + 2 = 12 by norm_num, Nat.cast_one] using hth3

end NonVacuityWitness

/-! ### 2. Additional Source Discrepancy Counterexamples (Step 3 and Theorem 3 Width) -/

section AdditionalErrata

/-- Counterexample to the literal Step 3 bound (`main.tex` lines 1288 and 1485–1502):
because `A_n` requires `max_i |Y_i| ≤ √β_n` instead of `≤ β_n`, the Markov bound yields
`n * E[exp(c5 * Y^2)] / exp(c5 * β_n)`. At `c4 = c5 = 1` (permitted by `\label{th1eq6}` and
Remark 2), `exp(c5 * β_n) = n`, so `n * E[exp(c5 * Y^2)] / exp(c5 * β_n) = E[exp(c5 * Y^2)]`,
which cannot be bounded by `c19 / n` for any `c19 : ℝ`. -/
theorem not_step3_sqrt_beta_bound_le_div_n :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)) (_ : IsProbabilityMeasure P) (c4 c5 : ℝ),
      0 < c4 ∧ 0 < c5 ∧ 1 ≤ c4 * c5 ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P ∧
      ∀ c19 : ℝ, ∃ n : ℕ, 2 ≤ n ∧
        c19 / (n : ℝ) <
          (n : ℝ) * (∫ z : EuclideanSpace ℝ (Fin 1) × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P) /
            Real.exp (c5 * (c4 * Real.log n)) := by
  let P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.dirac (0, 0)
  have hP : IsProbabilityMeasure P := inferInstance
  have hexp : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ Real.exp (1 * z.2 ^ 2)) P :=
    integrable_dirac eNorm_lt_top
  refine ⟨P, hP, 1, 1, one_pos, one_pos, (by norm_num : (1 : ℝ) ≤ 1 * 1), hexp, fun c19 ↦ ?_⟩
  let n : ℕ := max 2 (Nat.ceil (max c19 0) + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcn : c19 < (n : ℝ) := by
    have h1 : max c19 0 < (Nat.ceil (max c19 0) + 1 : ℝ) := by
      linarith [Nat.le_ceil (max c19 0)]
    have h2 : (Nat.ceil (max c19 0) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (max c19 0) + 1)
    linarith [le_max_left c19 0]
  have hint_eq : ∫ z : EuclideanSpace ℝ (Fin 1) × ℝ, Real.exp (1 * z.2 ^ 2) ∂P = 1 := by
    dsimp [P]; rw [integral_dirac]; simp
  have hexp_eq : Real.exp (1 * (1 * Real.log n)) = (n : ℝ) := by
    rw [one_mul, one_mul, Real.exp_log hnpos]
  refine ⟨n, hn2, ?_⟩
  rw [hint_eq, hexp_eq, mul_one, div_self hnpos.ne']
  exact (div_lt_one hnpos).mpr hcn

/-- Literal network width
`\tilde{K}_n = (⌊log n / (1 + d*)⌋ * (2 ^ ⌊log n / (1 + d*)⌋ + 1)^(2d) + 1)^3` printed in the
proof of Theorem 3 (`\label{se4sub6}`, `main.tex` lines 2736–2743), which uses the ambient
dimension `d` rather than the intrinsic interaction dimension `d*`. -/
def literalTh3KTilde (d dStar n : ℕ) : ℕ :=
  let l : ℕ := Nat.floor ((1 / ((dStar : ℝ) + 1)) * Real.log n)
  (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3

/-- Definitional expansion of `literalTh3KTilde`. -/
theorem literalTh3KTilde_def (d dStar n : ℕ) :
    literalTh3KTilde d dStar n =
      let l : ℕ := Nat.floor ((1 / ((dStar : ℝ) + 1)) * Real.log n)
      (l * (2 ^ l + 1) ^ (2 * d) + 1) ^ 3 := rfl

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by linarith [Real.exp_one_lt_d9]
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma two_pow_60_mul_le (l : ℕ) (hl : 1 ≤ l) :
    2 ^ (60 * l) ≤ (l * (2 ^ l + 1) ^ (2 * 10) + 1) ^ 3 := by
  have hexp_eq : 60 * l = (l * (2 * 10)) * 3 := by omega
  rw [hexp_eq, pow_mul, pow_mul]
  have hbase1 : (2 ^ l) ^ (2 * 10) ≤ 1 * (2 ^ l + 1) ^ (2 * 10) := by
    rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_add_right _ _) (2 * 10)
  have hbase2 : 1 * (2 ^ l + 1) ^ (2 * 10) ≤ l * (2 ^ l + 1) ^ (2 * 10) + 1 :=
    (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_right _ 1)
  exact Nat.pow_le_pow_left (hbase1.trans hbase2) 3

private lemma literalTh3KTilde_10_1_ge (n : ℕ) (hn2 : 2 ≤ n) (hlog6 : 6 ≤ Real.log n)
    (hexp30 : Real.exp 30 ≤ (n : ℝ)) :
    ((n ^ (6 * 1 + 2 + 2) : ℕ) : ℝ) ≤
      (literalTh3KTilde 10 1 n : ℝ) *
        (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + 1) * (1 / ((1 : ℝ) + 1)) + 1) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_ge1 : (1 : ℝ) ≤ (1 / ((1 : ℝ) + 1)) * Real.log n := by linarith
  have hl_ge1 : 1 ≤ Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) := Nat.floor_pos.mpr harg_ge1
  have hl_real : (1 / 2 : ℝ) * Real.log n - 1 ≤
      (Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℝ) := by
    have hlt : (1 / ((1 : ℝ) + 1)) * Real.log n <
        (Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hpow_ge : (2 ^ (60 * Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n)) : ℝ) ≤
      (literalTh3KTilde 10 1 n : ℝ) := by
    rw [literalTh3KTilde_def]
    exact_mod_cast two_pow_60_mul_le _ hl_ge1
  have h2_rpow : Real.exp (15 * Real.log n - 30) ≤
      (2 ^ (60 * Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n)) : ℝ) := by
    have hlog2 := one_half_lt_log_two
    have hl_nn : 0 ≤ (Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℝ) := Nat.cast_nonneg _
    have h1 : (30 : ℝ) * (Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℝ) ≤
        60 * (Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℝ) * Real.log 2 := by nlinarith
    have h2 : 15 * Real.log n - 30 ≤
        30 * (Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℝ) := by linarith
    have hexp_arg : 15 * Real.log n - 30 ≤
        ((60 * Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    calc Real.exp (15 * Real.log n - 30)
        ≤ Real.exp (((60 * Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n) : ℕ) : ℝ) *
            Real.log 2) := Real.exp_le_exp.mpr hexp_arg
      _ = (2 : ℝ) ^ (60 * Nat.floor ((1 / ((1 : ℝ) + 1)) * Real.log n)) := by
          rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]
  have hn14 : (n : ℝ) ^ (14 : ℕ) ≤ Real.exp (15 * Real.log n - 30) := by
    have hlog30 : 30 ≤ Real.log n := by
      rw [← Real.log_exp 30]
      exact Real.log_le_log (Real.exp_pos 30) hexp30
    have harg30 : ((14 : ℕ) : ℝ) * Real.log n ≤ 15 * Real.log n - 30 := by
      norm_num; linarith
    calc (n : ℝ) ^ (14 : ℕ) = Real.exp (((14 : ℕ) : ℝ) * Real.log n) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hnpos, mul_comm]
      _ ≤ Real.exp (15 * Real.log n - 30) := Real.exp_le_exp.mpr harg30
  have hexp3 : (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + 1) * (1 / ((1 : ℝ) + 1)) + 1) =
      (n : ℝ) ^ (3 : ℕ) := by
    norm_num
  rw [hexp3, Nat.cast_pow]
  have h10 : (n : ℝ) ^ (6 * 1 + 2 + 2) ≤ (n : ℝ) ^ (14 : ℕ) * (n : ℝ) ^ (3 : ℕ) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  exact h10.trans (mul_le_mul_of_nonneg_right (hn14.trans (h2_rpow.trans hpow_ge)) (by positivity))

/-- Counterexample to the literal width formula `literalTh3KTilde` in the proof of Theorem 3
(`\label{se4sub6}`, `main.tex` lines 2736–2743): when `d = 10, d* = 1, r = 2` (satisfying
`1 ≤ d* < d` and `2 d* ≤ r`), `K_n = n ^ (6 d* + r + 2) = n ^ 10`, while `literalTh3KTilde` grows
faster than `n ^ 15`, so the ratio `K_n / (\tilde{K}_n * n ^ (r * (d* + 1) * τ + 1))` is
eventually `≤ 1` and fails to diverge to `+∞`. -/
theorem not_literal_th3_ktilde_overparam_div :
    (∀ᶠ n : ℕ in atTop,
      ((n ^ (6 * 1 + 2 + 2) : ℕ) : ℝ) /
        ((literalTh3KTilde 10 1 n : ℝ) *
          (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + 1) * (1 / ((1 : ℝ) + 1)) + 1)) ≤ 1) ∧
    ¬ Tendsto (fun n : ℕ ↦
      ((n ^ (6 * 1 + 2 + 2) : ℕ) : ℝ) /
        ((literalTh3KTilde 10 1 n : ℝ) *
          (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + 1) * (1 / ((1 : ℝ) + 1)) + 1))) atTop atTop := by
  have h_log_ev : ∀ᶠ n : ℕ in atTop, 6 ≤ Real.log n ∧ Real.exp 30 ≤ (n : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (6 : ℝ) ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 6
    have h2 : ∀ᶠ n : ℕ in atTop, Real.exp 30 ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually_ge_atTop _
    exact h1.and h2
  have hle : ∀ᶠ n : ℕ in atTop,
      ((n ^ (6 * 1 + 2 + 2) : ℕ) : ℝ) /
        ((literalTh3KTilde 10 1 n : ℝ) *
          (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + 1) * (1 / ((1 : ℝ) + 1)) + 1)) ≤ 1 := by
    filter_upwards [h_log_ev, eventually_ge_atTop 2] with n ⟨hlog6, hexp30⟩ hn2
    have hden_ge := literalTh3KTilde_10_1_ge n hn2 hlog6 hexp30
    have hkt_pos : 1 ≤ literalTh3KTilde 10 1 n := by
      rw [literalTh3KTilde_def]; exact Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have hkt_r : 0 < (literalTh3KTilde 10 1 n : ℝ) := Nat.cast_pos.mpr hkt_pos
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (literalTh3KTilde 10 1 n : ℝ) *
        (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) + 1) * (1 / ((1 : ℝ) + 1)) + 1) := by positivity
    exact (div_le_one hden_pos).mpr hden_ge
  refine ⟨hle, fun hlim ↦ ?_⟩
  obtain ⟨n, hn1, hn2⟩ := (hle.and (hlim.eventually_gt_atTop 1)).exists
  linarith

end AdditionalErrata

end Papers.arxiv_2210_01443

end

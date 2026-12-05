module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_13290.Errata
public import Papers.arxiv_2206_13290.AppendixLemmas

import Mathlib.Probability.Independence.Integration

/-!
# Cesaro Appendix A Lemmas Under Monotone Preconditioning (`\label{lem:2_1}`–`\label{lem:4_1}`)

Formalization of Lemmas `\label{lem:2_1}`, and `\label{lem:4_1}` in Appendix A
of Hideaki Iiduka, *"Theoretical analysis of Adam using hyperparameters close to one without
Lipschitz smoothness"* (`arXiv:2206.13290v1`), together with the two-regime Cesaro power-sum
telescoping theorems (`cesaro_firstMoment_inner_le_of_rpow`, `cesaro_grad_inner_le_of_rpow`) that
establish the exact compiled convergence rates in Section 3.2 without relying on the flawed
antiderivative step `\eqref{int}`.

## Main declarations

- **Weighted-norm telescoping (`\eqref{a_K_1}`)**:
  `StochasticAdam.sum_weighted_diagNormSq_diff_le`.
- **Lemmas A.6--A.8**:
  `StochasticAdam.lem_2_1`, `StochasticAdam.lem_3_1`, `StochasticAdam.lem_4_1`.
- **Exact power-schedule Cesaro rates**:
  `StochasticAdam.cesaro_firstMoment_inner_le_of_rpow`,
  `StochasticAdam.cesaro_grad_inner_le_of_rpow`.

## Source correspondence

- `arXiv:2206.13290v1`, Appendix A, lines 1409--1631 (`\label{lem:2_1}` through `\label{lem:4_1}`)
  and lines 1807--1959 (Section 3.2 Cesaro rate derivations).

## Formalization Notes

Lemmas `\label{lem:2_1}`, and `\label{lem:4_1}` hold verbatim as compiled. For
the downstream power-sum step `\eqref{int}` (`arXiv:2206.13290v1` lines 1850--1868), see
`Errata.lean` and `README.md#formalization-notes`; `cesaro_firstMoment_inner_le_of_rpow` and
`cesaro_grad_inner_le_of_rpow` establish the exact compiled Section 3.2 theorem bounds for all
`p < 1` and `K ≥ 1` via a two-regime logarithmic / Abel-telescoping proof.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Optimization
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2206_13290

/-! ### Weighted-norm telescoping under Condition `\eqref{max_1}` -/

section WeightedTelescoping

variable {d b : ℕ} [NeZero d] {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Telescoping bound `\eqref{a_K_1}` (prior to dividing by `β₁`) under Condition `\eqref{max_1}`
(`arXiv:2206.13290v1` lines 1425--1531). -/
theorem StochasticAdam.sum_weighted_diagNormSq_diff_le
    (adam : StochasticAdam d b Ω Ξ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B D β₁ : ℝ}
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hlr_pos : ∀ k, 1 ≤ k → 0 < adam.lr k)
    (hlr_anti : AntitoneOn adam.lr (Set.Ici 1))
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K,
        (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
          (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
            ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ) ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1))) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hM0 : 0 ≤ adam.gradSqSup :=
    le_trans (sq_nonneg _) (adam.grad_sq_le_gradSqSup hBatchNorm 0 ω₀ ⟨0, NeZero.pos d⟩)
  have hDtilde0 : 0 ≤ adam.coordDiffSqSup θ := adam.coordDiffSqSup_nonneg θ hD
  let γ : ℕ → ℝ := fun k ↦ (1 - β₁ ^ (k + 1)) / (2 * adam.lr k)
  let E : ℕ → ℕ → ℝ :=
    fun j m ↦ ∫ ω, diagNormSq (adam.precDiag j ω) (adam.params m ω - θ) ∂μ
  let P : ℕ → ℝ := fun j ↦ ∫ ω, ∑ i : Fin d, adam.precDiag j ω i ∂μ
  have hγ_pos : ∀ k, 1 ≤ k → 0 < γ k := by
    intro k hk
    have hnum : 0 < 1 - β₁ ^ (k + 1) :=
      sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero k))
    exact div_pos hnum (mul_pos (by norm_num) (hlr_pos k hk))
  have hγ_mono : ∀ k, 1 ≤ k → γ k ≤ γ (k + 1) := by
    intro k hk
    have hpow : β₁ ^ (k + 2) ≤ β₁ ^ (k + 1) :=
      pow_le_pow_of_le_one hβ1_0 hβ1_1.le (by omega)
    have hnum : 1 - β₁ ^ (k + 1) ≤ 1 - β₁ ^ (k + 2) := by linarith
    have hlr_le : adam.lr (k + 1) ≤ adam.lr k :=
      hlr_anti (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr (by omega)) (by omega)
    have hden_next : 0 < 2 * adam.lr (k + 1) := mul_pos (by norm_num) (hlr_pos (k + 1) (by omega))
    exact div_le_div₀ (sub_nonneg.mpr (pow_le_one₀ hβ1_0 hβ1_1.le)) hnum hden_next (by linarith)
  have hIntN : ∀ (j m : ℕ),
      Integrable (fun ω ↦ diagNormSq (adam.precDiag j ω) (adam.params m ω - θ)) μ :=
    fun j m ↦ adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm j
      ((adam.measurable_params hG hSample m).sub measurable_const) (hD m)
  have hIntPrecSum : ∀ j : ℕ, Integrable (fun ω ↦ ∑ i : Fin d, adam.precDiag j ω i) μ := by
    intro j
    have hmeas : Measurable (fun ω ↦ ∑ i : Fin d, adam.precDiag j ω i) :=
      Finset.measurable_fun_sum Finset.univ fun i _ ↦ adam.measurable_precDiag hG hSample j i
    let ub : ℝ := (d : ℝ) * Real.sqrt (adam.gradSqSup / (1 - adam.beta2 j ^ (j + 1)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable ub (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ i : Fin d, adam.precDiag j ω i :=
      Finset.sum_nonneg fun i _ ↦ adam.precDiag_nonneg j ω i
    rw [Real.norm_of_nonneg hnn]
    calc
      ∑ i : Fin d, adam.precDiag j ω i
          ≤ ∑ _i : Fin d, Real.sqrt (adam.gradSqSup / (1 - adam.beta2 j ^ (j + 1))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [StochasticAdam.precDiag_def]
            exact Real.sqrt_le_sqrt
              (adam.secondMomentHat_le_gradSqSup_div hβ2_0 hβ2_1 hBatchNorm j ω i)
      _ = ub := by simp [ub, Finset.sum_const]
  have htele : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 (m + 1), γ k * (E k k - E k (k + 1))) +
        γ (m + 1) * E (m + 1) (m + 2) ≤
      γ (m + 1) * adam.coordDiffSqSup θ * P (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
      have h1 : E 1 1 ≤ adam.coordDiffSqSup θ * P 1 := by
        dsimp only [E, P]
        rw [← integral_const_mul]
        exact integral_mono (hIntN 1 1) ((hIntPrecSum 1).const_mul _) fun ω ↦
          diagNormSq_le_coord_sup_mul_sum (adam.precDiag_nonneg 1 ω) (adam.params 1 ω - θ)
            fun i ↦ by
              simpa only [PiLp.sub_apply] using
                adam.coordDiff_sq_le_coordDiffSqSup θ hD 1 ω i
      have hmul := mul_le_mul_of_nonneg_left h1 (hγ_pos 1 le_rfl).le
      linarith
    | succ m ih =>
      let N := m + 1
      have hN1 : 1 ≤ N := Nat.succ_pos m
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
      change (∑ k ∈ Finset.Icc 1 (N + 1), γ k * (E k k - E k (k + 1))) +
          γ (N + 1) * E (N + 1) (N + 2) ≤
        γ (N + 1) * adam.coordDiffSqSup θ * P (N + 1)
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep_le : γ (N + 1) * E (N + 1) (N + 1) - γ N * E N (N + 1) ≤
          adam.coordDiffSqSup θ * (γ (N + 1) * P (N + 1) - γ N * P N) := by
        have hlhs : γ (N + 1) * E (N + 1) (N + 1) - γ N * E N (N + 1) =
            ∫ ω, (γ (N + 1) * diagNormSq (adam.precDiag (N + 1) ω) (adam.params (N + 1) ω - θ) -
              γ N * diagNormSq (adam.precDiag N ω) (adam.params (N + 1) ω - θ)) ∂μ := by
          dsimp only [E]
          rw [integral_sub ((hIntN (N + 1) (N + 1)).const_mul _) ((hIntN N (N + 1)).const_mul _),
            integral_const_mul, integral_const_mul]
        have hrhs : adam.coordDiffSqSup θ * (γ (N + 1) * P (N + 1) - γ N * P N) =
            ∫ ω, adam.coordDiffSqSup θ *
              (γ (N + 1) * ∑ i : Fin d, adam.precDiag (N + 1) ω i -
                γ N * ∑ i : Fin d, adam.precDiag N ω i) ∂μ := by
          dsimp only [P]
          rw [integral_const_mul,
            integral_sub ((hIntPrecSum (N + 1)).const_mul _) ((hIntPrecSum N).const_mul _),
            integral_const_mul, integral_const_mul]
        rw [hlhs, hrhs]
        refine integral_mono
          (((hIntN (N + 1) (N + 1)).const_mul _).sub ((hIntN N (N + 1)).const_mul _))
          ((((hIntPrecSum (N + 1)).const_mul _).sub ((hIntPrecSum N).const_mul _)).const_mul _)
          fun ω ↦ ?_
        rw [diagNormSq_eq_sum, diagNormSq_eq_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hprec_le : adam.precDiag N ω i ≤ adam.precDiag (N + 1) ω i := by
          rw [StochasticAdam.precDiag_def, StochasticAdam.precDiag_def]
          exact Real.sqrt_le_sqrt (StochasticAdam.isMonotoneSecondMomentHat_iff _ |>.mp hMono N ω i)
        have hγ_le : γ N ≤ γ (N + 1) := hγ_mono N hN1
        have hdiff_nn : 0 ≤ γ (N + 1) * adam.precDiag (N + 1) ω i - γ N * adam.precDiag N ω i := by
          have h1 := mul_le_mul hγ_le hprec_le (adam.precDiag_nonneg N ω i)
            (hγ_pos (N + 1) (by omega)).le
          linarith
        have hcoord : ((adam.params (N + 1) ω - θ).ofLp i) ^ 2 ≤ adam.coordDiffSqSup θ := by
          simpa only [PiLp.sub_apply] using adam.coordDiff_sq_le_coordDiffSqSup θ hD (N + 1) ω i
        have hmul := mul_le_mul_of_nonneg_left hcoord hdiff_nn
        linarith
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let N := m + 1
  have hN1 : 1 ≤ N := Nat.succ_pos m
  have htail_nn : 0 ≤ γ N * E N (N + 1) :=
    mul_nonneg (hγ_pos N hN1).le
      (integral_nonneg fun ω ↦ diagNormSq_nonneg (adam.precDiag_nonneg N ω) _)
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, γ k * (E k k - E k (k + 1)) ≤
      γ N * adam.coordDiffSqSup θ * P N := by
    linarith [htele m]
  have htb2_pos : 0 < 1 - adam.beta2 N ^ (N + 1) :=
    sub_pos.mpr (pow_lt_one₀ (hβ2_0 N) (hβ2_1 N) (Nat.succ_ne_zero N))
  have hPK_le : P N ≤ (d : ℝ) *
      (Real.sqrt adam.gradSqSup / Real.sqrt (1 - adam.beta2 N ^ (N + 1))) := by
    dsimp only [P]
    calc
      ∫ ω, ∑ i : Fin d, adam.precDiag N ω i ∂μ
          ≤ ∫ _ω : Ω, (d : ℝ) *
              (Real.sqrt adam.gradSqSup / Real.sqrt (1 - adam.beta2 N ^ (N + 1))) ∂μ := by
            refine integral_mono (hIntPrecSum N) (integrable_const _) fun ω ↦ ?_
            calc
              ∑ i : Fin d, adam.precDiag N ω i
                  ≤ ∑ _i : Fin d,
                      (Real.sqrt adam.gradSqSup / Real.sqrt (1 - adam.beta2 N ^ (N + 1))) := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    rw [StochasticAdam.precDiag_def, ← Real.sqrt_div hM0]
                    exact Real.sqrt_le_sqrt
                      (adam.secondMomentHat_le_gradSqSup_div hβ2_0 hβ2_1 hBatchNorm N ω i)
              _ = (d : ℝ) *
                    (Real.sqrt adam.gradSqSup / Real.sqrt (1 - adam.beta2 N ^ (N + 1))) := by
                  simp [Finset.sum_const]
      _ = (d : ℝ) * (Real.sqrt adam.gradSqSup / Real.sqrt (1 - adam.beta2 N ^ (N + 1))) := by
            rw [integral_const, probReal_univ, one_smul]
  have hmul_PK := mul_le_mul_of_nonneg_left hPK_le (mul_nonneg (hγ_pos N hN1).le hDtilde0)
  refine (hsum_le.trans hmul_PK).trans_eq ?_
  dsimp only [γ, N]
  have hlr_ne : adam.lr (m + 1) ≠ 0 := (hlr_pos (m + 1) hN1).ne'
  have hrt_ne : Real.sqrt (1 - adam.beta2 (m + 1) ^ (m + 1 + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr htb2_pos).ne'
  field_simp [hlr_ne, hrt_ne]

end WeightedTelescoping

/-! ### Lemmas A.6–A.8 and Cesaro rates -/

section MonotoneLemmas

variable {d b : ℕ} [NeZero d] [NeZero b] {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace Ξ] (adam : StochasticAdam d b Ω Ξ) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (f : EuclideanSpace ℝ (Fin d) → ℝ)

omit [NeZero d] in
private lemma integrable_inner_sub_firstMoment
    {σ G D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (j m : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (hDj : ∀ ω, ‖adam.params j ω - θ‖ ≤ D) :
    Integrable (fun ω ↦ ⟪adam.params j ω - θ, adam.firstMoment m ω⟫_ℝ) μ := by
  have h := (adam.integrable_inner_param_sub_of_memLp μ hG hSample j θ hDj
    (adam.measurable_firstMoment hG hSample m)
    (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm m)).neg
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [← inner_neg_left, neg_sub]

omit [NeZero d] in
private lemma integrable_inner_sub_firstMomentPrev
    {σ G D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (hDk : ∀ ω, ‖adam.params k ω - θ‖ ≤ D) :
    Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ) μ := by
  have h := (adam.integrable_inner_param_sub_of_memLp μ hG hSample k θ hDk
    (adam.measurable_firstMomentPrev hG hSample k)
    (adam.memLp_firstMomentPrev μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)).neg
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [← inner_neg_left, neg_sub]

/-- Lemma A.6 (`\label{lem:2_1}`, `arXiv:2206.13290v1` lines 1409--1422): Cesaro upper bound on
`𝔼[⟪θ_k - θ, m_{k-1}⟫]` under Condition `\eqref{max_1}`, constant `β₁ ∈ (0, 1)`, and antitone
learning rate `(α_k)_{k ≥ 1}`. -/
theorem StochasticAdam.lem_2_1
    {σ G B D β₁ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hlr_pos : ∀ k, 1 ≤ k → 0 < adam.lr k)
    (hlr_anti : AntitoneOn adam.lr (Set.Ici 1))
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * β₁ * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)) * (K : ℝ)) +
      (σ ^ 2 / b + G ^ 2) / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) +
      D * G * ((1 - β₁) / β₁) := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero μ
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  let ak : ℕ → ℝ := fun k ↦ (1 - β₁ ^ (k + 1)) / (2 * β₁ * adam.lr k) *
    (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
      ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ)
  let bk : ℕ → ℝ := fun k ↦
    (σ ^ 2 / b + G ^ 2) / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) *
      (adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)))
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
        ak k + bk k + D * G * ((1 - β₁) / β₁) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlrk : 0 < adam.lr k := hlr_pos k hk1
    have htb1 : 0 < 1 - β₁ ^ (k + 1) :=
      sub_pos.mpr (pow_lt_one₀ hβ1_0.le hβ1_1 (Nat.succ_ne_zero k))
    have hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0 := by
      rw [hβ1_eq, constLr_apply]
      exact htb1.ne'
    have hlem1 := adam.lem_1_of_bounded μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hBatchNorm hβ2_0 hβ2_1 hvStar k hden1 θ hD
    rw [hβ1_eq, constLr_apply] at hlem1
    have hneg_prev : ∫ ω, ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ ∂μ =
        -∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← inner_neg_left, neg_sub]
    rw [hneg_prev] at hlem1
    have hdecomp : ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ =
        ak k +
        adam.lr k * (1 - β₁ ^ (k + 1)) / (2 * β₁) *
          (∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ) +
        (1 - β₁) / β₁ * ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ := by
      dsimp only [ak]
      have hlr_ne : adam.lr k ≠ 0 := hlrk.ne'
      have hβ_ne : β₁ ≠ 0 := hβ1_0.ne'
      have htb1_ne : 1 - β₁ ^ (k + 1) ≠ 0 := htb1.ne'
      field_simp [hlr_ne, hβ_ne, htb1_ne] at hlem1 ⊢
      linarith
    have hb_dir := adam.lem_bdd_updateDir μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_0.le)
      (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_1.le)
      hβ2_0 hβ2_1 hvStar k hden1
    rw [hβ1_eq, constLr_apply] at hb_dir
    have hpow_le : 1 - β₁ ≤ 1 - β₁ ^ (k + 1) := by
      have h := pow_le_pow_of_le_one hβ1_0.le hβ1_1.le (by omega : 1 ≤ k + 1)
      simpa only [pow_one] using sub_le_sub_left h 1
    have hbk_le : adam.lr k * (1 - β₁ ^ (k + 1)) / (2 * β₁) *
        (∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ) ≤ bk k := by
      have h1 := mul_le_mul_of_nonneg_left hb_dir
        (by positivity : 0 ≤ adam.lr k * (1 - β₁ ^ (k + 1)) / (2 * β₁))
      have hv_ne : Real.sqrt adam.secondMomentInf ≠ 0 := (Real.sqrt_pos.mpr hvStar).ne'
      have h1_eq : adam.lr k * (1 - β₁ ^ (k + 1)) / (2 * β₁) *
          (Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
            ((1 - β₁ ^ (k + 1)) ^ 2 * Real.sqrt adam.secondMomentInf) *
            (σ ^ 2 / b + G ^ 2)) =
          (σ ^ 2 / b + G ^ 2) * (adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) /
            (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁ ^ (k + 1))) := by
        field_simp [hβ1_0.ne', htb1.ne', hv_ne]
      have h2_le : (σ ^ 2 / b + G ^ 2) * (adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) /
            (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁ ^ (k + 1))) ≤ bk k := by
        dsimp only [bk]
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      exact (h1.trans_eq h1_eq).trans h2_le
    obtain ⟨_, hfull_int, _⟩ := adam.integral_inner_param_sub_grad_eq μ f hf hG hSample
      hIndep hUnbiased hVar k θ (hD k)
    have hcs_int : ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤ D * G := by
      calc
        ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ
            ≤ ∫ _ω : Ω, D * G ∂μ := by
              refine integral_mono hfull_int (integrable_const _) fun ω ↦ ?_
              refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
              rw [norm_sub_rev]
              exact mul_le_mul (hD k ω) (hGradNorm k ω) (norm_nonneg _) hD0
        _ = D * G := by rw [integral_const, probReal_univ, one_smul]
    have hck_le : (1 - β₁) / β₁ *
        ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
        D * G * ((1 - β₁) / β₁) := by
      have hc_nn : 0 ≤ (1 - β₁) / β₁ := by positivity
      nlinarith
    rw [hdecomp]
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
      (∑ k ∈ Finset.Icc 1 K, ak k) + (∑ k ∈ Finset.Icc 1 K, bk k) +
        (K : ℝ) * (D * G * ((1 - β₁) / β₁)) := by
    calc
      ∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ
          ≤ ∑ k ∈ Finset.Icc 1 K, (ak k + bk k + D * G * ((1 - β₁) / β₁)) :=
            Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 1 K, ak k) + (∑ k ∈ Finset.Icc 1 K, bk k) +
            (K : ℝ) * (D * G * ((1 - β₁) / β₁)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel_right, nsmul_eq_mul]
  have htele := adam.sum_weighted_diagNormSq_diff_le μ hG hSample hBatchNorm hβ1_0.le hβ1_1
    hβ2_0 hβ2_1 hMono hlr_pos hlr_anti θ hD hK
  have hak_sum : ∑ k ∈ Finset.Icc 1 K, ak k ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * β₁ * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1))) := by
    have hfac : ∑ k ∈ Finset.Icc 1 K, ak k =
        (1 / β₁) * ∑ k ∈ Finset.Icc 1 K,
          (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
              ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ak]
      ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left htele (by positivity)).trans_eq ?_
    have hlrK_ne : adam.lr K ≠ 0 := (hlr_pos K hK).ne'
    have hrtK_ne : Real.sqrt (1 - adam.beta2 K ^ (K + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (hβ2_0 K) (hβ2_1 K) (Nat.succ_ne_zero K)))).ne'
    field_simp [hβ1_0.ne', hlrK_ne, hrtK_ne]
  have hbk_sum : ∑ k ∈ Finset.Icc 1 K, bk k =
      (σ ^ 2 / b + G ^ 2) / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) *
        ∑ k ∈ Finset.Icc 1 K, adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) := by
    dsimp only [bk]
    rw [← Finset.mul_sum]
  have hsum_ub : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * β₁ * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1))) +
      (σ ^ 2 / b + G ^ 2) / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁)) *
        (∑ k ∈ Finset.Icc 1 K, adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) +
      (K : ℝ) * (D * G * ((1 - β₁) / β₁)) := by
    linarith [hsum_le, hak_sum, hbk_sum]
  have hdiv := mul_le_mul_of_nonneg_left hsum_ub (by positivity : 0 ≤ 1 / (K : ℝ))
  refine hdiv.trans_eq ?_
  have hlrK_ne : adam.lr K ≠ 0 := (hlr_pos K hK).ne'
  have hrtK_ne : Real.sqrt (1 - adam.beta2 K ^ (K + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (hβ2_0 K) (hβ2_1 K) (Nat.succ_ne_zero K)))).ne'
  have hv_ne : Real.sqrt adam.secondMomentInf ≠ 0 := (Real.sqrt_pos.mpr hvStar).ne'
  field_simp [hKpos.ne', hβ1_0.ne', h1β.ne', hlrK_ne, hrtK_ne, hv_ne]

/-- Lemma A.7 (`\label{lem:3_1}`, `arXiv:2206.13290v1` lines 1563--1579): Cesaro upper bound on
`𝔼[⟪θ_k - θ, m_k⟫]` under Condition `\eqref{max_1}`, constant `β₁ ∈ (0, 1)`, and antitone
learning rate `(α_k)_{k ≥ 1}`. -/
theorem StochasticAdam.lem_3_1
    {σ G B D β₁ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hlr_pos : ∀ k, 1 ≤ k → 0 < adam.lr k)
    (hlr_anti : AntitoneOn adam.lr (Set.Ici 1))
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * β₁ * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)) * (K : ℝ)) +
      (σ ^ 2 / b + G ^ 2) / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) +
      D * G * ((1 - β₁) / β₁) +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hshift : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
      (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ) +
        (K : ℝ) * ((1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
    calc
      ∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ
          ≤ ∑ k ∈ Finset.Icc 1 K,
              (∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ +
                (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h := adam.firstMoment_inner_sub_prev_le μ f hf hG hSample hIndep hUnbiased hVar
              hGradNorm hBatchNorm
              (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_0.le)
              (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_1.le)
              k θ (hD k)
            simpa only [hβ1_eq, constLr_apply] using h
      _ = (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ) +
            (K : ℝ) * ((1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right,
            nsmul_eq_mul]
  have hdiv := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ 1 / (K : ℝ))
  have hdiv_eq : (1 / (K : ℝ)) *
      ((∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ) +
        (K : ℝ) * ((1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)))) =
      (1 / (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ) +
        (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    field_simp [hKpos.ne']
  have h21 := adam.lem_2_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hβ1_eq hβ1_0 hβ1_1 hβ2_0 hβ2_1 hvStar hMono hlr_pos hlr_anti θ hD hK
  linarith

/-- Lemma A.8 (`\label{lem:4_1}`, `arXiv:2206.13290v1` lines 1598--1614): Cesaro upper bound on
`𝔼[⟪θ_k - θ, ∇f(θ_k)⟫]` under Condition `\eqref{max_1}`, constant `β₁ ∈ (0, 1)`, and antitone
learning rate `(α_k)_{k ≥ 1}`. -/
theorem StochasticAdam.lem_4_1
    {σ G B D β₁ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hlr_pos : ∀ k, 1 ≤ k → 0 < adam.lr k)
    (hlr_anti : AntitoneOn adam.lr (Set.Ici 1))
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
        (2 * β₁ * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)) * (K : ℝ)) +
      (σ ^ 2 / b + G ^ 2) / (2 * Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) +
      D * G * ((1 - β₁) / β₁) +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hshift : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
      (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
        (K : ℝ) * ((1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
    calc
      ∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ
          ≤ ∑ k ∈ Finset.Icc 1 K,
              (∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ +
                (1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h := adam.grad_inner_sub_firstMoment_le μ f hf hG hSample hIndep hUnbiased hVar
              hGradNorm hBatchNorm
              (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_0.le)
              (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_1.le)
              k (by rw [hβ1_eq, constLr_apply]; exact hβ1_0) θ (hD k)
            simpa only [hβ1_eq, constLr_apply] using h
      _ = (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
            (K : ℝ) * ((1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right,
            nsmul_eq_mul]
  have hdiv := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ 1 / (K : ℝ))
  have hdiv_eq : (1 / (K : ℝ)) *
      ((∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
        (K : ℝ) * ((1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)))) =
      (1 / (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
        (1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    field_simp [hKpos.ne']
  have h31 := adam.lem_3_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hβ1_eq hβ1_0 hβ1_1 hβ2_0 hβ2_1 hvStar hMono hlr_pos hlr_anti θ hD hK
  linarith

/-- Unified exact Cesaro bound for `𝔼[⟪θ_k - θ, m_k⟫]` when `α_k √(1 - β_{2k}^{k+1})` decays at
power rate `k^{-p}` (`p < 1`), unconditionally for all `K ≥ 1`. This establishes the exact
compiled rates of Theorems `\ref{c3}`, `\ref{d2}`, and `\ref{d3}` via a two-regime proof:
- when `1 + log K ≤ 2 / (β₁ (1 - β₁))`, sharp moment cancellation (`(1 - β₁^{k+1})^2`) combined
  with `cesaro_rpow_neg_le_of_log_le` yields the `O(K^{-p})` variance term directly;
- when `2 / (β₁ (1 - β₁)) < 1 + log K`, `1 / K < (1 - β₁) / 2` (`inv_nat_lt_half_one_sub_of_log_gt`)
  and Abel summation on `⟪θ_k - θ, m_k⟫ - ⟪θ_{k+1} - θ, m_k⟫` absorbs the shift into `C_3 + C_4`. -/
theorem StochasticAdam.cesaro_firstMoment_inner_le_of_rpow
    {σ G B D β₁ p κ ρ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hlr_pos : ∀ k, 1 ≤ k → 0 < adam.lr k)
    (hlr_anti : AntitoneOn adam.lr (Set.Ici 1))
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K)
    (hp1 : p < 1) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hprod_ub : ∀ k, 1 ≤ k →
      adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) ≤ κ * (k : ℝ) ^ (-p))
    (hprod_lb : ρ * (K : ℝ) ^ (-p) ≤ adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1))) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
        (2 * ρ * β₁ * (K : ℝ) ^ (1 - p)) +
      κ / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ p) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hGradNorm 0 ω₀)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hBatchNorm 0 ω₀)
  have hM0 : 0 ≤ adam.gradSqSup :=
    le_trans (sq_nonneg _) (adam.grad_sq_le_gradSqSup hBatchNorm 0 ω₀ ⟨0, NeZero.pos d⟩)
  have hDtilde0 : 0 ≤ adam.coordDiffSqSup θ := adam.coordDiffSqSup_nonneg θ hD
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ1_1
  have htele := adam.sum_weighted_diagNormSq_diff_le μ hG hSample hBatchNorm hβ1_0.le hβ1_1
    hβ2_0 hβ2_1 hMono hlr_pos hlr_anti θ hD hK
  have hfirst_term :
      (1 / (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K,
          (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
              ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ)) ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
        (2 * ρ * β₁ * (K : ℝ) ^ (1 - p)) := by
    have hdiv1 := mul_le_mul_of_nonneg_left htele (by positivity : 0 ≤ 1 / (K : ℝ))
    have hnum_le : 1 - β₁ ^ (K + 1) ≤ 1 := by linarith [pow_nonneg hβ1_0.le (K + 1)]
    have hKp_pos : 0 < (K : ℝ) ^ (-p) := Real.rpow_pos_of_pos hKpos (-p)
    have hK1p_eq : (K : ℝ) ^ (-p) * (K : ℝ) = (K : ℝ) ^ (1 - p) := by
      conv_rhs => rw [sub_eq_add_neg, Real.rpow_add hKpos, Real.rpow_one, mul_comm]
    have hden_lb : 2 * ρ * β₁ * (K : ℝ) ^ (1 - p) ≤
        2 * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)) * (K : ℝ) := by
      calc
        2 * ρ * β₁ * (K : ℝ) ^ (1 - p)
            = 2 * β₁ * (ρ * ((K : ℝ) ^ (-p) * (K : ℝ))) := by rw [hK1p_eq]; ring
        _ ≤ 2 * 1 * (ρ * ((K : ℝ) ^ (-p) * (K : ℝ))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (ρ * (K : ℝ) ^ (-p)) * (K : ℝ) := by ring
        _ ≤ 2 * (adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1))) * (K : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lb (by norm_num))
                hKpos.le
        _ = 2 * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)) * (K : ℝ) := by ring
    refine hdiv1.trans ?_
    have hrew : (1 / (K : ℝ)) *
        ((d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
          (2 * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)))) =
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup * (1 - β₁ ^ (K + 1)) /
          (2 * adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1)) * (K : ℝ)) := by
      ring
    rw [hrew]
    have htop_le : (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup *
        (1 - β₁ ^ (K + 1)) ≤
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup :=
      mul_le_of_le_one_right (by positivity) hnum_le
    have hlrK : 0 < adam.lr K := hlr_pos K hK
    have hK1p_pos : 0 < (K : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos hKpos (1 - p)
    exact (div_le_div_of_nonneg_right htop_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb)
  have hC2_nn : 0 ≤ κ / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ p) *
      (σ ^ 2 / b + G ^ 2) := by
    have hKp : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hKpos p
    positivity
  have hC3_nn : 0 ≤ (1 - β₁) / β₁ * D * G := by positivity
  have hC4_nn : 0 ≤ (1 - β₁) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by positivity
  by_cases hlog : 1 + Real.log K ≤ 2 / (β₁ * (1 - β₁))
  · -- Regime 1: `1 + log K ≤ 2 / (β₁ (1 - β₁))`
    have hstep1 : ∀ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
          (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
              ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ) +
          (1 / 2) * (κ / Real.sqrt adam.secondMomentInf * (σ ^ 2 / b + G ^ 2)) *
            (k : ℝ) ^ (-p) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlrk : 0 < adam.lr k := hlr_pos k hk1
      have htb1 : 0 < 1 - β₁ ^ (k + 1) :=
        sub_pos.mpr (pow_lt_one₀ hβ1_0.le hβ1_1 (Nat.succ_ne_zero k))
      have hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0 := by
        rw [hβ1_eq, constLr_apply]; exact htb1.ne'
      have hIntCurr :
          Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ)) μ :=
        adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
          ((adam.measurable_params hG hSample k).sub measurable_const) (hD k)
      have hIntNext :
          Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) μ :=
        adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
          ((adam.measurable_params hG hSample (k + 1)).sub measurable_const) (hD (k + 1))
      have hIntDir := adam.integrable_diagNormSq_updateDir μ f hf hG hSample hIndep hUnbiased hVar
        hGradNorm hβ2_0 hβ2_1 hvStar k hden1
      have hpt : ∀ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ =
          (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) -
              diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) +
          ((1 - β₁ ^ (k + 1)) * adam.lr k / 2) *
            diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) := by
        intro ω
        have h1 : adam.params (k + 1) ω - θ =
            (adam.params k ω - θ) + adam.lr k • adam.updateDir k ω := by
          rw [adam.params_succ_eq_add_smul_updateDir k ω, add_sub_right_comm]
        have h2 := diagNormSq_add (adam.precDiag k ω) (adam.params k ω - θ)
          (adam.lr k • adam.updateDir k ω)
        rw [← h1, diagInner_smul_right,
          diagNormSq_def (adam.precDiag k ω) (adam.lr k • adam.updateDir k ω),
          diagInner_smul_left, diagInner_smul_right, ← diagNormSq_def,
          adam.diagInner_precDiag_updateDir hβ2_0 hβ2_1 hvStar k ω θ,
          adam.firstMomentHat_eq k ω, hβ1_eq, constLr_apply, inner_smul_right] at h2
        have hneg : ⟪θ - adam.params k ω, adam.firstMoment k ω⟫_ℝ =
            -⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ := by
          rw [← inner_neg_left, neg_sub]
        rw [hneg] at h2
        have hlr_ne : adam.lr k ≠ 0 := hlrk.ne'
        have htb1_ne : 1 - β₁ ^ (k + 1) ≠ 0 := htb1.ne'
        field_simp [hlr_ne, htb1_ne] at h2 ⊢
        linarith
      have hIntA : Integrable (fun ω ↦ (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
          (diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) -
            diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ))) μ :=
        (hIntCurr.sub hIntNext).const_mul _
      have hIntB : Integrable (fun ω ↦ ((1 - β₁ ^ (k + 1)) * adam.lr k / 2) *
          diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) μ :=
        hIntDir.const_mul _
      have heq_int : ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ =
          (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
              ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ) +
          ((1 - β₁ ^ (k + 1)) * adam.lr k / 2) *
            ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ := by
        rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hIntA hIntB,
          integral_const_mul, integral_const_mul, integral_sub hIntCurr hIntNext]
      rw [heq_int]
      have hdir_sharp := adam.integral_diagNormSq_updateDir_le_of_const_beta1 μ f hf hG hSample
        hIndep hUnbiased hVar hGradNorm hβ1_eq hβ1_0.le hβ1_1 hβ2_0 hβ2_1 hvStar k
      have htb1_le_one : 1 - β₁ ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hβ1_0.le (k + 1)]
      have hb_le : ((1 - β₁ ^ (k + 1)) * adam.lr k / 2) *
          (∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ) ≤
          (1 / 2) * (κ / Real.sqrt adam.secondMomentInf * (σ ^ 2 / b + G ^ 2)) *
            (k : ℝ) ^ (-p) := by
        calc
          ((1 - β₁ ^ (k + 1)) * adam.lr k / 2) *
              (∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ)
              ≤ (1 * adam.lr k / 2) *
                  (Real.sqrt (1 - adam.beta2 k ^ (k + 1)) / Real.sqrt adam.secondMomentInf *
                    (σ ^ 2 / b + G ^ 2)) := by
                refine mul_le_mul ?_ hdir_sharp
                  (integral_nonneg fun ω ↦ diagNormSq_nonneg (adam.precDiag_nonneg k ω) _)
                  (by positivity)
                linarith [mul_le_mul_of_nonneg_right htb1_le_one hlrk.le]
          _ = (1 / 2) * ((σ ^ 2 / b + G ^ 2) / Real.sqrt adam.secondMomentInf) *
                (adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) := by ring
          _ ≤ (1 / 2) * ((σ ^ 2 / b + G ^ 2) / Real.sqrt adam.secondMomentInf) *
                (κ * (k : ℝ) ^ (-p)) :=
              mul_le_mul_of_nonneg_left (hprod_ub k hk1) (by positivity)
          _ = (1 / 2) * (κ / Real.sqrt adam.secondMomentInf * (σ ^ 2 / b + G ^ 2)) *
                (k : ℝ) ^ (-p) := by ring
      linarith
    have hsum1 : (1 / (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) ≤
        (1 / (K : ℝ)) *
          (∑ k ∈ Finset.Icc 1 K,
            (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
              (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
                ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ)) +
        (κ / Real.sqrt adam.secondMomentInf * (σ ^ 2 / b + G ^ 2)) *
          ((1 / (2 * (K : ℝ))) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p)) := by
      have hle := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep1)
        (by positivity : 0 ≤ 1 / (K : ℝ))
      refine hle.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hces := cesaro_rpow_neg_le_of_log_le hp1 hβ1_0 hβ1_1 hK hlog
    have hsecond_term :
        (κ / Real.sqrt adam.secondMomentInf * (σ ^ 2 / b + G ^ 2)) *
          ((1 / (2 * (K : ℝ))) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-p)) ≤
        κ / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ p) *
          (σ ^ 2 / b + G ^ 2) := by
      refine (mul_le_mul_of_nonneg_left hces (by positivity)).trans_eq ?_
      have hv_ne : Real.sqrt adam.secondMomentInf ≠ 0 := (Real.sqrt_pos.mpr hvStar).ne'
      have hKp_ne : (K : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hKpos p).ne'
      field_simp [hv_ne, hβ1_0.ne', h1β.ne', hKp_ne]
    linarith [hsum1, hfirst_term, hsecond_term, hC3_nn, hC4_nn]
  · -- Regime 2: `2 / (β₁ (1 - β₁)) < 1 + log K`, so `1 / K < (1 - β₁) / 2`
    push Not at hlog
    have hinvK := inv_nat_lt_half_one_sub_of_log_gt hβ1_0 hβ1_1 hK hlog
    let u : ℕ → ℝ := fun k ↦ ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ
    let v : ℕ → ℝ := fun k ↦ ∫ ω, ⟪adam.params (k + 1) ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ
    let w : ℕ → ℝ := fun k ↦ ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ
    have hvw : ∀ k, v k = w (k + 1) := fun k ↦ by
      dsimp only [v, w]
      simp only [StochasticAdam.firstMomentPrev_succ]
    have hv_le : ∀ k ∈ Finset.Icc 1 K,
        v k ≤ (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
          (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
            ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlrk : 0 < adam.lr k := hlr_pos k hk1
      have htb1 : 0 < 1 - β₁ ^ (k + 1) :=
        sub_pos.mpr (pow_lt_one₀ hβ1_0.le hβ1_1 (Nat.succ_ne_zero k))
      have hIntCurr :
          Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ)) μ :=
        adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
          ((adam.measurable_params hG hSample k).sub measurable_const) (hD k)
      have hIntNext :
          Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) μ :=
        adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
          ((adam.measurable_params hG hSample (k + 1)).sub measurable_const) (hD (k + 1))
      have hIntV := integrable_inner_sub_firstMoment adam μ f hf hG hSample hIndep hUnbiased
        hVar hGradNorm (k + 1) k θ (hD (k + 1))
      have hpt : ∀ ω, ⟪adam.params (k + 1) ω - θ, adam.firstMoment k ω⟫_ℝ ≤
          (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) -
              diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) := by
        intro ω
        have h1 : adam.params k ω - θ =
            (adam.params (k + 1) ω - θ) - adam.lr k • adam.updateDir k ω := by
          rw [adam.params_succ_eq_add_smul_updateDir k ω]
          ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h2 := diagNormSq_sub (adam.precDiag k ω) (adam.params (k + 1) ω - θ)
          (adam.lr k • adam.updateDir k ω)
        rw [← h1, diagInner_smul_right,
          diagNormSq_def (adam.precDiag k ω) (adam.lr k • adam.updateDir k ω),
          diagInner_smul_left, diagInner_smul_right, ← diagNormSq_def,
          adam.diagInner_precDiag_updateDir_right hβ2_0 hβ2_1 hvStar k ω
            (adam.params (k + 1) ω - θ),
          adam.firstMomentHat_eq k ω, hβ1_eq, constLr_apply, inner_smul_right] at h2
        have hdir_nn : 0 ≤ adam.lr k * (adam.lr k *
            diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) :=
          mul_nonneg hlrk.le (mul_nonneg hlrk.le
            (diagNormSq_nonneg (adam.precDiag_nonneg k ω) _))
        have h3 : 2 * (adam.lr k * -((1 - β₁ ^ (k + 1))⁻¹ *
            ⟪adam.params (k + 1) ω - θ, adam.firstMoment k ω⟫_ℝ)) ≥
            diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) -
              diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) := by
          linarith
        have h3' : 2 * adam.lr k * ((1 - β₁ ^ (k + 1))⁻¹ *
            ⟪adam.params (k + 1) ω - θ, adam.firstMoment k ω⟫_ℝ) ≤
            diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) -
              diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) := by
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3'
          (by positivity : 0 ≤ (1 - β₁ ^ (k + 1)) / (2 * adam.lr k))
        have hlr_ne : adam.lr k ≠ 0 := hlrk.ne'
        have htb1_ne : 1 - β₁ ^ (k + 1) ≠ 0 := htb1.ne'
        have h4_lhs : (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
            (2 * adam.lr k * ((1 - β₁ ^ (k + 1))⁻¹ *
              ⟪adam.params (k + 1) ω - θ, adam.firstMoment k ω⟫_ℝ)) =
            ⟪adam.params (k + 1) ω - θ, adam.firstMoment k ω⟫_ℝ := by
          field_simp [hlr_ne, htb1_ne]
        rwa [h4_lhs] at h4
      have hint : v k ≤ ∫ ω, (1 - β₁ ^ (k + 1)) / (2 * adam.lr k) *
          (diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) -
            diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) ∂μ :=
        integral_mono hIntV ((hIntCurr.sub hIntNext).const_mul _) hpt
      rw [integral_const_mul, integral_sub hIntCurr hIntNext] at hint
      exact hint
    have hv_cesaro : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, v k ≤
        (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
          (2 * ρ * β₁ * (K : ℝ) ^ (1 - p)) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_le) (by positivity)).trans hfirst_term
    have huw_le : ∀ k ∈ Finset.Icc 1 K,
        u k - w k ≤ (1 - β₁) / β₁ * D * G +
          (1 - β₁) * D * Real.sqrt (σ ^ 2 / b + G ^ 2) := by
      intro k _
      have hIntU := integrable_inner_sub_firstMoment adam μ f hf hG hSample hIndep hUnbiased
        hVar hGradNorm k k θ (hD k)
      have hIntW := integrable_inner_sub_firstMomentPrev adam μ f hf hG hSample hIndep hUnbiased
        hVar hGradNorm k θ (hD k)
      obtain ⟨hIntBatchNeg, hIntFullNeg, hBatchEqNeg⟩ :=
        adam.integral_inner_param_sub_grad_eq μ f hf hG hSample hIndep hUnbiased hVar k θ (hD k)
      have hIntBatch : Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ) μ := by
        refine hIntBatchNeg.neg.congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.neg_apply]; rw [← inner_neg_left, neg_sub]
      have hIntFull :
          Integrable (fun ω ↦ ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ) μ := by
        refine hIntFullNeg.neg.congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.neg_apply]; rw [← inner_neg_left, neg_sub]
      have hBatchEq : ∫ ω, ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ ∂μ =
          ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ := by
        have h := congrArg Neg.neg hBatchEqNeg
        rw [← integral_neg, ← integral_neg] at h
        refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans
          (h.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)))
        · change ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ =
            -⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ
          rw [← inner_neg_left, neg_sub]
        · change -⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ =
            ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ
          rw [← inner_neg_left, neg_sub]
      have hdiff_eq : u k - w k =
          (1 - β₁) * ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ -
          (1 - β₁) * ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ := by
        dsimp only [u, w]
        rw [← integral_sub hIntU hIntW]
        have hpt : ∀ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ -
            ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ =
            (1 - β₁) * ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ -
              (1 - β₁) * ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ := by
          intro ω
          rw [← inner_sub_right, adam.firstMoment_sub_firstMomentPrev k ω, hβ1_eq, constLr_apply,
            inner_smul_right, inner_sub_right, mul_sub]
        rw [integral_congr_ae (Eventually.of_forall hpt),
          integral_sub (hIntBatch.const_mul _) (hIntW.const_mul _),
          integral_const_mul, integral_const_mul, hBatchEq]
      have hgrad_ub : ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤ D * G := by
        calc
          ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ
              ≤ ∫ _ω : Ω, D * G ∂μ := by
                refine integral_mono hIntFull (integrable_const _) fun ω ↦ ?_
                exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
                  (mul_le_mul (hD k ω) (hGradNorm k ω) (norm_nonneg _) hD0)
          _ = D * G := by rw [integral_const, probReal_univ, one_smul]
      have hmPrev_norm_int : Integrable (fun ω ↦ ‖adam.firstMomentPrev k ω‖) μ :=
        ((adam.memLp_firstMomentPrev μ f hf hG hSample hIndep hUnbiased hVar
          hGradNorm k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
      have hprev_lb : -∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
          D * Real.sqrt (σ ^ 2 / b + G ^ 2) := by
        rw [← integral_neg]
        have h1 : ∫ ω, -⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
            ∫ ω, D * ‖adam.firstMomentPrev k ω‖ ∂μ := by
          refine integral_mono hIntW.neg (hmPrev_norm_int.const_mul D) fun ω ↦ ?_
          dsimp only [Pi.neg_apply]
          refine ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans ?_
          exact mul_le_mul_of_nonneg_right (hD k ω) (norm_nonneg _)
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (adam.integral_norm_firstMomentPrev_le μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
            (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_0.le)
            (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_1.le) k) hD0)
      have hβ_inv_ge : 1 - β₁ ≤ (1 - β₁) / β₁ := by
        rw [le_div_iff₀ hβ1_0]
        nlinarith [hβ1_1]
      have h1 : (1 - β₁) * ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
          (1 - β₁) / β₁ * D * G := by
        have ha := mul_le_mul_of_nonneg_left hgrad_ub h1β.le
        have hb := mul_le_mul_of_nonneg_right hβ_inv_ge (mul_nonneg hD0 hG0)
        linarith
      have h2 : -(1 - β₁) * ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
          (1 - β₁) * D * Real.sqrt (σ ^ 2 / b + G ^ 2) := by
        have ha := mul_le_mul_of_nonneg_left hprev_lb h1β.le
        linarith
      linarith
    have hw_tele : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), (w k - v k) = w 1 - w (m + 2) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, hvw 1]
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ih, hvw (m + 2)]
        ring
    obtain ⟨mK, hmK⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have hw_sum : ∑ k ∈ Finset.Icc 1 K, (w k - v k) = w 1 - w (K + 1) := by
      subst hmK
      exact hw_tele mK
    have hw_bd : ∀ j : ℕ, |w (j + 1)| ≤ D * B := by
      intro j
      dsimp only [w]
      simp only [StochasticAdam.firstMomentPrev_succ]
      refine (abs_integral_le_integral_abs).trans ?_
      have hIntAbs := (integrable_inner_sub_firstMoment adam μ f hf hG hSample hIndep hUnbiased
        hVar hGradNorm (j + 1) j θ (hD (j + 1))).abs
      calc
        ∫ ω, |⟪adam.params (j + 1) ω - θ, adam.firstMoment j ω⟫_ℝ| ∂μ
            ≤ ∫ _ω : Ω, D * B ∂μ := by
              refine integral_mono hIntAbs (integrable_const _) fun ω ↦ ?_
              refine (abs_real_inner_le_norm _ _).trans ?_
              exact mul_le_mul (hD (j + 1) ω)
                (adam.norm_firstMoment_le_of_grad_le
                  (fun i ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_0.le)
                  (fun i ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_1.le)
                  hBatchNorm j ω) (norm_nonneg _) hD0
        _ = D * B := by rw [integral_const, probReal_univ, one_smul]
    have hboundary : (1 / (K : ℝ)) * (w 1 - w (K + 1)) ≤ (1 - β₁) * D * B := by
      have hw1 : w 1 ≤ D * B := (le_abs_self _).trans (hw_bd 0)
      have hwK : -w (K + 1) ≤ D * B := (neg_le_abs _).trans (hw_bd K)
      have h2DB : w 1 - w (K + 1) ≤ 2 * (D * B) := by linarith
      have h1 : (1 / (K : ℝ)) * (w 1 - w (K + 1)) ≤ (2 * (1 / (K : ℝ))) * (D * B) := by
        have h := mul_le_mul_of_nonneg_left h2DB (by positivity : 0 ≤ 1 / (K : ℝ))
        linarith
      have h2 : (2 * (1 / (K : ℝ))) * (D * B) ≤ (1 - β₁) * (D * B) :=
        mul_le_mul_of_nonneg_right (by linarith [hinvK]) (mul_nonneg hD0 hB0)
      linarith
    have hdecomp_sum : ∑ k ∈ Finset.Icc 1 K, u k =
        (∑ k ∈ Finset.Icc 1 K, v k) + (∑ k ∈ Finset.Icc 1 K, (u k - w k)) +
          (w 1 - w (K + 1)) := by
      rw [← hw_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have huw_cesaro : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (u k - w k) ≤
        (1 - β₁) / β₁ * D * G + (1 - β₁) * D * Real.sqrt (σ ^ 2 / b + G ^ 2) := by
      have hsum := Finset.sum_le_sum huw_le
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul] at hsum
      have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))
      refine hdiv.trans_eq ?_
      field_simp [hKpos.ne']
    have htotal : (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, u k =
        (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, v k) +
        (1 / (K : ℝ)) * (∑ k ∈ Finset.Icc 1 K, (u k - w k)) +
        (1 / (K : ℝ)) * (w 1 - w (K + 1)) := by
      rw [hdecomp_sum]
      ring
    change (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, u k ≤ _
    linarith [htotal, hv_cesaro, huw_cesaro, hboundary, hC2_nn]

/-- Unified exact Cesaro bound for `𝔼[⟪θ_k - θ, ∇f(θ_k)⟫]` when `α_k √(1 - β_{2k}^{k+1})` decays
at power rate `k^{-p}` (`p < 1`), unconditionally for all `K ≥ 1`. -/
theorem StochasticAdam.cesaro_grad_inner_le_of_rpow
    {σ G B D β₁ p κ ρ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 < β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf)
    (hMono : adam.IsMonotoneSecondMomentHat)
    (hlr_pos : ∀ k, 1 ≤ k → 0 < adam.lr k)
    (hlr_anti : AntitoneOn adam.lr (Set.Ici 1))
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K)
    (hp1 : p < 1) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hprod_ub : ∀ k, 1 ≤ k →
      adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) ≤ κ * (k : ℝ) ^ (-p))
    (hprod_lb : ρ * (K : ℝ) ^ (-p) ≤ adam.lr K * Real.sqrt (1 - adam.beta2 K ^ (K + 1))) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
      (d : ℝ) * adam.coordDiffSqSup θ * Real.sqrt adam.gradSqSup /
        (2 * ρ * β₁ * (K : ℝ) ^ (1 - p)) +
      κ / (Real.sqrt adam.secondMomentInf * β₁ * (1 - β₁) * (K : ℝ) ^ p) *
        (σ ^ 2 / b + G ^ 2) +
      (1 - β₁) / β₁ * D * G +
      (1 / β₁ + 2 * (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hshift : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
      (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
        (K : ℝ) * ((1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
    calc
      ∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ
          ≤ ∑ k ∈ Finset.Icc 1 K,
              (∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ +
                (1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h := adam.grad_inner_sub_firstMoment_le μ f hf hG hSample hIndep hUnbiased hVar
              hGradNorm hBatchNorm
              (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_0.le)
              (fun j ↦ by rw [hβ1_eq, constLr_apply]; exact hβ1_1.le)
              k (by rw [hβ1_eq, constLr_apply]; exact hβ1_0) θ (hD k)
            simpa only [hβ1_eq, constLr_apply] using h
      _ = (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
            (K : ℝ) * ((1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right,
            nsmul_eq_mul]
  have hdiv := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ 1 / (K : ℝ))
  have hdiv_eq : (1 / (K : ℝ)) *
      ((∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
        (K : ℝ) * ((1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)))) =
      (1 / (K : ℝ)) *
        (∑ k ∈ Finset.Icc 1 K, ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ) +
        (1 / β₁ + (1 - β₁)) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
    field_simp [hKpos.ne']
  have hm := adam.cesaro_firstMoment_inner_le_of_rpow μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_eq hβ1_0 hβ1_1 hβ2_0 hβ2_1 hvStar hMono hlr_pos hlr_anti θ hD hK
    hp1 hκ hρ hprod_ub hprod_lb
  linarith

end MonotoneLemmas

end Papers.arxiv_2206_13290

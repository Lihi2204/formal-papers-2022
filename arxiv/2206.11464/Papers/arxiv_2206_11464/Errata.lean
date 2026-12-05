module

/- Source paper attribution (adapted work):
   Adapted from: Sen Xue and Chuanhou Gao,
   "Use statistical analysis to approximate integrated order batching problem",
   arXiv:2206.11464 (2022-06-22), https://arxiv.org/abs/2206.11464.
   Copyright (c) 2022 Sen Xue and Chuanhou Gao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2206_11464.Approximation
public import Papers.arxiv_2206_11464.Correlation
public import Papers.arxiv_2206_11464.Formulations
public import Papers.arxiv_2206_11464.Sampling
public import Papers.arxiv_2206_11464.Warehouse

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Probability.UniformSampling

/-!
# Statement Discrepancies and Concrete Witnesses for `arXiv:2206.11464`

Formal counterexamples and modeling witnesses documenting the statement discrepancies and
finite-sample scope conditions in Sen Xue and Chuanhou Gao, *"Use statistical analysis to
approximate integrated order batching problem"*, `arXiv:2206.11464`
(`main.tex`).

## Main declarations

- **Proposition 2 conditional standard deviation & integrand**:
  `Papers.arxiv_2206_11464.prop2PaperUpperBound`,
  `Papers.arxiv_2206_11464.prop2PaperUpperBound_def`,
  `Papers.arxiv_2206_11464.exists_counterexample_prop2_condStd_eq`,
  `Papers.arxiv_2206_11464.not_integrableOn_exp_neg_half_Iic`.
- **Proposition 3 finite-sample empirical ratio**:
  `Papers.arxiv_2206_11464.exists_counterexample_prop3_empRatio_ne_condProb`.
- **S-shape `middleboundw` & objective mismatch**:
  `Papers.arxiv_2206_11464.errataSshapeWarehouse`,
  `Papers.arxiv_2206_11464.errataSshapeWarehouse_hasValidWeight`,
  `Papers.arxiv_2206_11464.errataSshapeWarehouse_balanced`,
  `Papers.arxiv_2206_11464.errataSshapeWarehouse_hasSufficientBigM`,
  `Papers.arxiv_2206_11464.errataSshapeWarehouse_antitone_len`,
  `Papers.arxiv_2206_11464.exists_counterexample_sshape_middleboundw`,
  `Papers.arxiv_2206_11464.exists_counterexample_sshapeObj_ne_sshapeFixObj`.
- **Finite-space normality, pattern count & aggregation witnesses**:
  `Papers.arxiv_2206_11464.exists_sampleWarehouse_rvReturn_not_gaussianReal`,
  `Papers.arxiv_2206_11464.exists_sampleWarehouse_aggAssign_distinct_same_image`,
  `Papers.arxiv_2206_11464.exists_counterexample_card_realizedPatterns_eq_card_orders`.

## Source correspondence

Anchored to `main.tex`:

- Equations (`\ref{objs}`, line 247), (`\ref{middleboundw}`, line 256), and (`\ref{Sshape_fix}`,
  line 298): `Papers.arxiv_2206_11464.errataSshapeWarehouse`,
  `Papers.arxiv_2206_11464.exists_counterexample_sshape_middleboundw`,
  `Papers.arxiv_2206_11464.exists_counterexample_sshapeObj_ne_sshapeFixObj`.
- Section 3.1 (`\label{sectionnormal}`, lines 280–337):
  `Papers.arxiv_2206_11464.exists_sampleWarehouse_rvReturn_not_gaussianReal`.
- Proposition 2 (lines 381–427): `Papers.arxiv_2206_11464.prop2PaperUpperBound`,
  `Papers.arxiv_2206_11464.exists_counterexample_prop2_condStd_eq`,
  `Papers.arxiv_2206_11464.not_integrableOn_exp_neg_half_Iic`.
- Proposition 3 (lines 431–439):
  `Papers.arxiv_2206_11464.exists_counterexample_prop3_empRatio_ne_condProb`.
- Section 4.1 (`\label{sol1}`, lines 451–453):
  `Papers.arxiv_2206_11464.exists_sampleWarehouse_aggAssign_distinct_same_image`,
  `Papers.arxiv_2206_11464.exists_counterexample_card_realizedPatterns_eq_card_orders`.

## Formalization notes

- **Proposition 2 (lines 381–427)**: line 390 writes `\sigma_{X|Y} = (1 - \rho^2) \sigma_X^2`
  (the conditional variance rather than `\sqrt{1 - \rho^2} \sigma_X`), yielding
  `prop2PaperUpperBound` whose tail probability differs from `1 - \alpha`
  (`exists_counterexample_prop2_condStd_eq`). Line 386 writes `e^{-t / 2}` in the integrand of
  `\Phi`, which is not integrable on `Set.Iic z` (`not_integrableOn_exp_neg_half_Iic`).
- **Proposition 3 (lines 431–439)**: equating the population conditional probability
  `P(X^{\pi_0} \le z \mid Y^\pi \le Y_0)` with the finite-sample ratio
  `\widehat{F}_n(z, Y_0) / \widehat{F}_n(Y_0)` fails for fixed finite `n` even for i.i.d.
  samples (`exists_counterexample_prop3_empRatio_ne_condProb`).
- **S-shape `middleboundw` (line 256) and `objs` vs `Sshape_fix` (lines 247 vs 298)**: on
  `errataSshapeWarehouse`, the natural non-contiguous visited-aisle vector `δ = ![1, 0, 1]` is
  uniquely feasible in `sshapeRepairedFeasible` yet excluded from `sshapeFeasible`
  (`exists_counterexample_sshape_middleboundw`), and `sshapeObj` disagrees with `sshapeFixObj`
  both pointwise and in infimum over `sshapeFeasible`
  (`exists_counterexample_sshapeObj_ne_sshapeFixObj`).
- **Pattern count & modeling witnesses (lines 319–337, 451–452)**: on the finite sample space of
  `sampleWarehouse`, `rvReturn` cannot follow a positive-variance Gaussian law
  (`exists_sampleWarehouse_rvReturn_not_gaussianReal`), pattern aggregation `aggAssign` is
  many-to-one on `partitionSet` (`exists_sampleWarehouse_aggAssign_distinct_same_image`), and
  `|T| < |I|` fails when all orders have distinct aisle patterns
  (`exists_counterexample_card_realizedPatterns_eq_card_orders`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11464

open Filter MeasureTheory ProbabilityTheory Set
open scoped Function NNReal ProbabilityTheory Real

/-! ### 1. Proposition 2: conditional standard deviation & divergent `\Phi` integrand -/

section PropositionTwoErrata

/-- Conditional upper bound expression using the conditional variance `(1 - ρ ^ 2) * σX ^ 2`
instead of the conditional standard deviation `bivarCondStd σX ρ`. -/
def prop2PaperUpperBound (μX μY σX σY ρ α y₀ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * σX ^ 2 * stdNormalQuantile (1 - α) + bivarCondMean μX μY σX σY ρ y₀

/-- Definitional unfolding identity for `prop2PaperUpperBound`. -/
theorem prop2PaperUpperBound_def (μX μY σX σY ρ α y₀ : ℝ) :
    prop2PaperUpperBound μX μY σX σY ρ α y₀ =
      (1 - ρ ^ 2) * σX ^ 2 * stdNormalQuantile (1 - α) + bivarCondMean μX μY σX σY ρ y₀ :=
  rfl

/-- Concrete bivariate Gaussian counterexample showing that replacing `bivarCondStd σX ρ` by
`(1 - ρ ^ 2) * σX ^ 2` in `prop2PaperUpperBound` fails to give conditional tail probability
`1 - α`, both for the closed-form conditional Gaussian law at `y₀ = 0` and almost everywhere
under the marginal law of `Y` for `condDistrib X Y P`. -/
theorem exists_counterexample_prop2_condStd_eq :
    ∃ (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      (X Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ),
      Measurable X ∧
      Measurable Y ∧
      HasLaw (bivarPair X Y)
        (multivariateGaussian (bivarMeanVec 0 0) (bivarGaussianCov 2 1 0)) (P : Measure _) ∧
      (gaussianReal (bivarCondMean 0 0 2 1 0 0)
        (((bivarCondStd 2 0) ^ 2).toNNReal)).real
          (Set.Iio (prop2PaperUpperBound 0 0 2 1 0 (1 / 4) 0)) ≠ 1 - 1 / 4 ∧
      ∀ᵐ y₀ ∂((P : Measure _).map Y),
        (condDistrib X Y (P : Measure _) y₀).real
          (Set.Iio (prop2PaperUpperBound 0 0 2 1 0 (1 / 4) y₀)) ≠ 1 - 1 / 4 := by
  let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
    ⟨multivariateGaussian (bivarMeanVec 0 0) (bivarGaussianCov 2 1 0), inferInstance⟩
  let X : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun ω ↦ ω (Sum.inl 0)
  let Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun ω ↦ ω (Sum.inr 0)
  have hX : Measurable X := by fun_prop
  have hY : Measurable Y := by fun_prop
  have hpair : bivarPair X Y = id := by
    ext ω (i | i) <;>
      simp [Fin.eq_zero i, bivarPair_apply_inl, bivarPair_apply_inr, X, Y]
  have hXY : HasLaw (bivarPair X Y)
      (multivariateGaussian (bivarMeanVec 0 0) (bivarGaussianCov 2 1 0)) (P : Measure _) := by
    rw [hpair]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hq_pos : 0 < stdNormalQuantile (1 - 1 / 4) := by
    rw [stdNormalQuantile_def,
      Measure.lt_quantile_iff (gaussianReal 0 1) (by norm_num) (by norm_num),
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  have hstd : bivarCondStd 2 0 = 2 := by
    rw [bivarCondStd_def]
    norm_num
  have hv_eq : ((bivarCondStd 2 0) ^ 2).toNNReal = 4 := by
    rw [hstd]
    ext
    norm_num
  have hv_ne : ((bivarCondStd 2 0) ^ 2).toNNReal ≠ 0 := by
    rw [hv_eq]
    norm_num
  have hlt : ∀ y₀ : ℝ,
      bivarUpperBound 0 0 2 1 0 (1 / 4) y₀ < prop2PaperUpperBound 0 0 2 1 0 (1 / 4) y₀ := by
    intro y₀
    rw [bivarUpperBound_def, prop2PaperUpperBound_def, hstd]
    linarith
  have hne : ∀ y₀ : ℝ,
      (gaussianReal (bivarCondMean 0 0 2 1 0 y₀)
        (((bivarCondStd 2 0) ^ 2).toNNReal)).real
          (Set.Iio (prop2PaperUpperBound 0 0 2 1 0 (1 / 4) y₀)) ≠ 1 - 1 / 4 := by
    intro y₀
    have hnoatom := nullSingletonClass_gaussianReal
      (μ := bivarCondMean 0 0 2 1 0 y₀) hv_ne
    have htarget :
        (gaussianReal (bivarCondMean 0 0 2 1 0 y₀)
          (((bivarCondStd 2 0) ^ 2).toNNReal)).real
            (Set.Iio (bivarUpperBound 0 0 2 1 0 (1 / 4) y₀)) = 1 - 1 / 4 :=
      condGaussian_real_Iio_bivarUpperBound 0 0 2 1 0 (1 / 4) y₀
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcdf_lt :
        cdf (gaussianReal (bivarCondMean 0 0 2 1 0 y₀) (((bivarCondStd 2 0) ^ 2).toNNReal))
            (bivarUpperBound 0 0 2 1 0 (1 / 4) y₀) <
          cdf (gaussianReal (bivarCondMean 0 0 2 1 0 y₀) (((bivarCondStd 2 0) ^ 2).toNNReal))
            (prop2PaperUpperBound 0 0 2 1 0 (1 / 4) y₀) :=
      TauCeti.Probability.strictMono_cdf_gaussianReal
        (bivarCondMean 0 0 2 1 0 y₀) hv_ne (hlt y₀)
    rw [cdf_eq_real, cdf_eq_real,
      ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)),
      ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), htarget] at hcdf_lt
    exact ne_of_gt hcdf_lt
  refine ⟨P, X, Y, hX, hY, hXY, hne 0, ?_⟩
  have hvar : ((1 - (0 : ℝ) ^ 2) * (2 : ℝ) ^ 2).toNNReal =
      ((bivarCondStd 2 0) ^ 2).toNNReal := by
    rw [hstd]
    norm_num
  filter_upwards [condDistrib_bivarGaussian hXY (by norm_num) (by norm_num) (by norm_num)]
    with y₀ hy₀
  rw [hy₀, hvar]
  exact hne y₀

/-- The integrand `t ↦ Real.exp (-t / 2)` is not integrable on any left half-line `Set.Iic z`
with respect to Lebesgue measure. -/
theorem not_integrableOn_exp_neg_half_Iic (z : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2)) (Set.Iic z) := by
  intro hint
  let s : Set ℝ := Set.Iic (min z 0)
  have hs_sub : s ⊆ Set.Iic z := Set.Iic_subset_Iic.mpr (min_le_left z 0)
  have hint_s : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2)) s := hint.mono_set hs_sub
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) s := by
    refine hint_s.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have ht0 : t ≤ 0 := ht.trans (min_le_right z 0)
    rw [Real.norm_of_nonneg zero_le_one]
    exact Real.one_le_exp (by linarith)
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h1 | hvol
  · simp at h1
  · have htop : volume s = ⊤ := Real.volume_Iic
    exact lt_irrefl ⊤ (htop ▸ hvol)

end PropositionTwoErrata

/-! ### 2. Proposition 3: finite-sample empirical ratio vs conditional probability -/

section PropositionThreeErrata

/-- Concrete i.i.d. counterexample on `ℕ → Fin 2` showing that for finite sample size `n = 1`,
the empirical conditional ratio `empJointCDF X Y 1 0 0 ω / empMarginalCDF Y 1 0 ω` disagrees
pointwise at every `ω` with the population conditional probability
`(P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0} = 1 / 2`. -/
theorem exists_counterexample_prop3_empRatio_ne_condProb :
    ∃ (P : Measure (ℕ → Fin 2)) (X Y : ℕ → (ℕ → Fin 2) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, Measurable (Y i)) ∧
      Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Y i ω)) ∧
      (∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P) ∧
      0 < P.real {ω | Y 0 ω ≤ 0} ∧
      (P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0} = 1 / 2 ∧
      ∀ ω : ℕ → Fin 2,
        0 < empMarginalCDF Y 1 0 ω ∧
          empJointCDF X Y 1 0 0 ω / empMarginalCDF Y 1 0 ω ≠
            (P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0} := by
  let μ0 : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  have hμ0 : IsProbabilityMeasure μ0 := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let P : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ μ0)
  let X : ℕ → (ℕ → Fin 2) → ℝ := fun i ω ↦ ((ω i).1 : ℝ)
  let Y : ℕ → (ℕ → Fin 2) → ℝ := fun _ _ ↦ 0
  have hP : IsProbabilityMeasure P := inferInstance
  have hX : ∀ i, Measurable (X i) := fun i ↦
    (measurable_from_top : Measurable fun a : Fin 2 ↦ (a.1 : ℝ)).comp (measurable_pi_apply i)
  have hY : ∀ i, Measurable (Y i) := fun _ ↦ measurable_const
  let f : Fin 2 → ℝ × ℝ := fun a ↦ ((a.1 : ℝ), (0 : ℝ))
  have hf : Measurable f := measurable_from_top
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun i ω ↦ (X i ω, Y i ω)) :=
    fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ hf)).indepFun hij
  have hident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P := by
    intro i
    have hmap : ∀ j : ℕ, P.map (fun ω ↦ (X j ω, Y j ω)) = μ0.map f := fun j ↦ by
      change P.map (f ∘ fun ω ↦ ω j) = μ0.map f
      rw [← Measure.map_map hf (measurable_pi_apply j), Measure.infinitePi_map_eval]
    exact ⟨((hX i).prodMk (hY i)).aemeasurable, ((hX 0).prodMk (hY 0)).aemeasurable,
      (hmap i).trans (hmap 0).symm⟩
  have hY_set : {ω : ℕ → Fin 2 | Y 0 ω ≤ 0} = Set.univ := by
    ext ω
    simp [Y]
  have hY_pos : 0 < P.real {ω | Y 0 ω ≤ 0} := by
    rw [hY_set, measureReal_def, measure_univ, ENNReal.toReal_one]
    exact zero_lt_one
  have hcond : (P[| {ω | Y 0 ω ≤ 0}]).real {ω | X 0 ω ≤ 0} = 1 / 2 := by
    rw [cond_real_le_eq_div (hY 0) hY_pos]
    have hinter : {ω : ℕ → Fin 2 | X 0 ω ≤ 0 ∧ Y 0 ω ≤ 0} =
        (fun ω ↦ ω 0) ⁻¹' {(0 : Fin 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, X, Y]
      generalize ha : ω 0 = a
      fin_cases a <;> simp
    have hP_univ : P.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [hinter, hY_set, hP_univ, div_one,
      ← map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      Measure.infinitePi_map_eval]
    dsimp only [μ0]
    rw [measureReal_def, TauCeti.Probability.uniformOn_toReal]
    have hnum : Nat.card {x : Fin 2 // x ∈ Set.univ ∩ {(0 : Fin 2)}} = 1 := by
      rw [Set.univ_inter, Nat.card_eq_fintype_card, Fintype.card_unique]
    have hden : Nat.card {x : Fin 2 // x ∈ (Set.univ : Set (Fin 2))} = 2 := by
      simp
    rw [hnum, hden]
    norm_num
  refine ⟨P, X, Y, hP, hX, hY, hindep, hident, hY_pos, hcond, fun ω ↦ ⟨?_, ?_⟩⟩
  · simp [empMarginalCDF_def, Y]
  · rw [hcond, empJointCDF_div_empMarginalCDF_eq]
    simp only [Finset.sum_range_one, X, Y, le_refl, and_true, ↓reduceIte, div_one]
    generalize ha : ω 0 = a
    fin_cases a <;> norm_num

end PropositionThreeErrata

/-! ### 3. S-shape `middleboundw` and `objs` vs `Sshape_fix` witnesses -/

section SshapeErrata

/-- Concrete 3-aisle warehouse instance with descending aisle lengths `10, 8, 6`, items `0` in
aisle `0` at position `5` and `1` in aisle `2` at position `3`, two orders each requesting
`{0, 1}`, batch capacity `2`, packing weight `τ = 1 / 2`, and capacity-tight big-`M` constants.
-/
noncomputable def errataSshapeWarehouse : Warehouse (Fin 2) (Fin 2) (Fin 1) where
  numAisles := 3
  aisleLen := ![10, 8, 6]
  aisleLen_nonneg b := by fin_cases b <;> norm_num
  itemAisle := ![0, 2]
  itemPos := ![5, 3]
  itemPos_nonneg k := by fin_cases k <;> norm_num
  itemPos_le_aisleLen k := by fin_cases k <;> norm_num
  orderItems := fun _ ↦ {0, 1}
  orderItems_nonempty _ := by simp
  capacity := 2
  tau := 1 / 2
  bigMK := fun _ ↦ 2
  bigMB := fun _ ↦ 2

/-- `errataSshapeWarehouse` has a valid packing weight `τ = 1 / 2 ∈ [0, 1]`. -/
theorem errataSshapeWarehouse_hasValidWeight : HasValidWeight errataSshapeWarehouse := by
  rw [hasValidWeight_iff]
  norm_num [errataSshapeWarehouse]

/-- `errataSshapeWarehouse` has balanced order and batch counts (`2 = 2 * 1`). -/
theorem errataSshapeWarehouse_balanced :
    IsBalanced (Fin 2) (Fin 1) errataSshapeWarehouse.capacity := by
  rw [isBalanced_iff]
  simp [errataSshapeWarehouse]

/-- `errataSshapeWarehouse` satisfies the sufficient big-`M` inequalities. -/
theorem errataSshapeWarehouse_hasSufficientBigM : HasSufficientBigM errataSshapeWarehouse := by
  rw [hasSufficientBigM_def]
  refine ⟨fun k ↦ ?_, fun b ↦ ?_⟩ <;> simp [errataSshapeWarehouse]

/-- The aisle lengths `10, 8, 6` of `errataSshapeWarehouse` are antitone (nonincreasing). -/
theorem errataSshapeWarehouse_antitone_len : Antitone errataSshapeWarehouse.aisleLen := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [errataSshapeWarehouse] at hab ⊢ <;> norm_num

/-- Counterexample showing that `sshapeFeasible` excludes the non-contiguous visited-aisle vector
`δ = ![1, 0, 1]` (visiting aisles `0` and `2`, skipping `1`), whereas `sshapeRepairedFeasible`
admits a unique triple `(q, o, u)` completing `(y, z, δ)`. -/
theorem exists_counterexample_sshape_middleboundw :
    ∃ (y : Fin 2 → Fin 1 → ℝ) (z : Fin 1 → Fin 2 → ℝ)
      (δ : Fin 1 → Fin errataSshapeWarehouse.numAisles → ℝ),
      IsBatchAssign errataSshapeWarehouse.capacity y ∧
      (∀ j k, ∑ i ∈ ordersWithItem errataSshapeWarehouse k, y i j ≤
        errataSshapeWarehouse.bigMK k * z j k) ∧
      (∀ j k, z j k = 0 ∨ z j k = 1) ∧
      (∀ j b, ∑ i ∈ ordersInAisle errataSshapeWarehouse b, y i j ≤
        errataSshapeWarehouse.bigMB b * δ j b) ∧
      (∀ j b, δ j b = 0 ∨ δ j b = 1) ∧
      (∀ j b, (∃ i ∈ ordersInAisle errataSshapeWarehouse b, y i j = 1) ↔ δ j b = 1) ∧
      (∃! t : (Fin 1 → Fin errataSshapeWarehouse.numAisles → ℝ) ×
          (Fin 1 → Fin errataSshapeWarehouse.numAisles → ℝ) ×
          (Fin 1 → Fin errataSshapeWarehouse.numAisles → ℝ),
        (y, z, δ, t.1, t.2.1, t.2.2) ∈ sshapeRepairedFeasible errataSshapeWarehouse) ∧
      (∀ q o u, (y, z, δ, q, o, u) ∉ sshapeFeasible errataSshapeWarehouse) := by
  let y : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : Fin 1 → Fin 2 → ℝ := returnCanonicalZ errataSshapeWarehouse y
  let δ : Fin 1 → Fin errataSshapeWarehouse.numAisles → ℝ :=
    fun _ b ↦ if b.1 = 1 then 0 else 1
  let b0 : Fin errataSshapeWarehouse.numAisles := ⟨0, by decide⟩
  let b1 : Fin errataSshapeWarehouse.numAisles := ⟨1, by decide⟩
  let b2 : Fin errataSshapeWarehouse.numAisles := ⟨2, by decide⟩
  have hy : IsBatchAssign errataSshapeWarehouse.capacity y := by
    rw [isBatchAssign_iff]
    refine ⟨fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [y], fun _ ↦ ?_⟩
    simp [y, errataSshapeWarehouse]
  have hz_eq1 : ∀ j k, z j k = 1 := fun j k ↦ by
    dsimp [z]
    rw [returnCanonicalZ_def]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      refine ⟨0, mem_ordersWithItem_iff.mpr ?_, rfl⟩
      fin_cases k <;> simp [errataSshapeWarehouse]
  have hz3 : ∀ j k, ∑ i ∈ ordersWithItem errataSshapeWarehouse k, y i j ≤
      errataSshapeWarehouse.bigMK k * z j k := fun j k ↦ by
    rw [hz_eq1 j k, mul_one]
    have hcard : (ordersWithItem errataSshapeWarehouse k).card ≤ 2 :=
      Finset.card_le_univ _
    calc
      ∑ _i ∈ ordersWithItem errataSshapeWarehouse k, y _i j
          = ((ordersWithItem errataSshapeWarehouse k).card : ℝ) := by simp [y]
      _ ≤ 2 := by exact_mod_cast hcard
      _ = errataSshapeWarehouse.bigMK k := rfl
  have hzd : ∀ j k, z j k = 0 ∨ z j k = 1 := fun j k ↦ Or.inr (hz_eq1 j k)
  have haisle1 : ordersInAisle errataSshapeWarehouse b1 = ∅ := by
    ext i
    rw [mem_ordersInAisle_iff]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    intro k _ hkb
    have hval : (errataSshapeWarehouse.itemAisle k).1 = 1 := by
      rw [hkb]
    have ha0 : (errataSshapeWarehouse.itemAisle 0).1 = 0 := rfl
    have ha1 : (errataSshapeWarehouse.itemAisle 1).1 = 2 := rfl
    rcases (by have := k.isLt; omega : k.1 = 0 ∨ k.1 = 1) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      rw [hk0, ha0] at hval; omega
    · have hk1 : k = 1 := Fin.ext hk
      rw [hk1, ha1] at hval; omega
  have hb_cases : ∀ b : Fin errataSshapeWarehouse.numAisles, b = b0 ∨ b = b1 ∨ b = b2 := by
    intro b
    have h3 : errataSshapeWarehouse.numAisles = 3 := rfl
    have hlt : b.1 < 3 := h3 ▸ b.isLt
    rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2) with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  have hMs : ∀ j b, ∑ i ∈ ordersInAisle errataSshapeWarehouse b, y i j ≤
      errataSshapeWarehouse.bigMB b * δ j b := fun j b ↦ by
    rcases hb_cases b with rfl | rfl | rfl
    · have hcard : (ordersInAisle errataSshapeWarehouse b0).card ≤ 2 :=
        Finset.card_le_univ _
      have hδ0 : δ j b0 = 1 := by simp [δ, b0]
      have hMB0 : errataSshapeWarehouse.bigMB b0 = 2 := rfl
      rw [hδ0, hMB0, mul_one]
      calc
        ∑ _i ∈ ordersInAisle errataSshapeWarehouse b0, y _i j
            = ((ordersInAisle errataSshapeWarehouse b0).card : ℝ) := by simp [y]
        _ ≤ 2 := by exact_mod_cast hcard
    · rw [haisle1]
      simp [δ, b1]
    · have hcard : (ordersInAisle errataSshapeWarehouse b2).card ≤ 2 :=
        Finset.card_le_univ _
      have hδ2 : δ j b2 = 1 := by simp [δ, b2]
      have hMB2 : errataSshapeWarehouse.bigMB b2 = 2 := rfl
      rw [hδ2, hMB2, mul_one]
      calc
        ∑ _i ∈ ordersInAisle errataSshapeWarehouse b2, y _i j
            = ((ordersInAisle errataSshapeWarehouse b2).card : ℝ) := by simp [y]
        _ ≤ 2 := by exact_mod_cast hcard
  have hδ : ∀ j b, δ j b = 0 ∨ δ j b = 1 := fun j b ↦ by
    dsimp [δ]
    split_ifs <;> simp
  have hVis : ∀ j b,
      (∃ i ∈ ordersInAisle errataSshapeWarehouse b, y i j = 1) ↔ δ j b = 1 := fun j b ↦ by
    rcases hb_cases b with rfl | rfl | rfl
    · have hδ0 : δ j b0 = 1 := by simp [δ, b0]
      rw [hδ0]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      refine ⟨0, mem_ordersInAisle_iff.mpr ⟨0, by simp [errataSshapeWarehouse], ?_⟩, rfl⟩
      exact Fin.ext rfl
    · have hδ1 : δ j b1 = 0 := by simp [δ, b1]
      rw [hδ1, haisle1]
      simp
    · have hδ2 : δ j b2 = 1 := by simp [δ, b2]
      rw [hδ2]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      refine ⟨0, mem_ordersInAisle_iff.mpr ⟨1, by simp [errataSshapeWarehouse], ?_⟩, rfl⟩
      exact Fin.ext rfl
  refine ⟨y, z, δ, hy, hz3, hzd, hMs, hδ, hVis,
    existsUnique_qou_of_delta_sshapeRepaired errataSshapeWarehouse hy hz3 hzd hMs hδ, ?_⟩
  intro q o u hmem
  have hup := sshape_delta_upward_closed errataSshapeWarehouse hmem
    (j := 0) (b₁ := b0) (b₂ := b1) (by simp [δ, b0]) (by decide)
  dsimp only at hup
  simp [δ, b1] at hup

/-- Counterexample showing that `sshapeObj` (`2 * l_b * o_{jb}`) and `sshapeFixObj` (`l_b * δ_{jb}`)
disagree on `errataSshapeWarehouse` both at a feasible point and in infimum over
`sshapeFeasible errataSshapeWarehouse`. -/
theorem exists_counterexample_sshapeObj_ne_sshapeFixObj :
    (∃ p ∈ sshapeFeasible errataSshapeWarehouse,
      sshapeObj errataSshapeWarehouse p ≠ sshapeFixObj errataSshapeWarehouse p) ∧
    sInf (sshapeObj errataSshapeWarehouse '' sshapeFeasible errataSshapeWarehouse) ≠
      sInf (sshapeFixObj errataSshapeWarehouse '' sshapeFeasible errataSshapeWarehouse) := by
  classical
  let b0 : Fin errataSshapeWarehouse.numAisles := ⟨0, by decide⟩
  let b1 : Fin errataSshapeWarehouse.numAisles := ⟨1, by decide⟩
  let b2 : Fin errataSshapeWarehouse.numAisles := ⟨2, by decide⟩
  have hsum3 : ∀ g : Fin errataSshapeWarehouse.numAisles → ℝ,
      ∑ b, g b = g b0 + g b1 + g b2 := fun g ↦ by
    let e : Fin errataSshapeWarehouse.numAisles ≃ Fin 3 :=
      { toFun := fun b ↦ ⟨b.1, b.isLt⟩
        invFun := fun i ↦ ⟨i.1, i.isLt⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e g (fun i : Fin 3 ↦ g (e.symm i)) (fun _ ↦ by simp),
      Fin.sum_univ_three]
    rfl
  have hval : ∀ p ∈ sshapeFeasible errataSshapeWarehouse,
      sshapeObj errataSshapeWarehouse p = 17 ∧
        sshapeFixObj errataSshapeWarehouse p = 13 := by
    rintro ⟨y, z, δ, q, o, u⟩ hp
    have hpRep := sshapeFeasible_subset_sshapeRepairedFeasible errataSshapeWarehouse hp
    have ho_iff := fun b ↦ sshapeRepairedFeasible_o_eq_one_iff errataSshapeWarehouse hpRep 0 b
    have hp_raw := (mem_sshapeFeasible_iff errataSshapeWarehouse (y, z, δ, q, o, u)).mp hp
    rcases hp_raw with ⟨hy, hz3, hzd, hMs, _, _, _, _, hδ, _, _, ho⟩
    dsimp only at hy hz3 hzd hMs hδ ho
    have hy1 : ∀ i : Fin 2, y i 0 = 1 := fun i ↦ by
      have hsum := (isBatchAssign_iff _ _).mp hy |>.2.1 i
      simpa using hsum
    have hz1 : ∀ k : Fin 2, z 0 k = 1 := fun k ↦ by
      have hk0 : (0 : Fin 2) ∈ ordersWithItem errataSshapeWarehouse k :=
        mem_ordersWithItem_iff.mpr (by fin_cases k <;> simp [errataSshapeWarehouse])
      have hk1 : (1 : Fin 2) ∈ ordersWithItem errataSshapeWarehouse k :=
        mem_ordersWithItem_iff.mpr (by fin_cases k <;> simp [errataSshapeWarehouse])
      have hsum_eq : ∑ i ∈ ordersWithItem errataSshapeWarehouse k, y i 0 = 2 := by
        have huniv : ordersWithItem errataSshapeWarehouse k = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]; fin_cases i <;> assumption
        rw [huniv, Fin.sum_univ_two, hy1 0, hy1 1]
        norm_num
      have hle := hz3 0 k
      rw [hsum_eq] at hle
      rcases hzd 0 k with h0 | h1
      · exfalso
        rw [h0, mul_zero] at hle
        norm_num at hle
      · exact h1
    have hδ0 : δ 0 b0 = 1 := by
      have hi0 : (0 : Fin 2) ∈ ordersInAisle errataSshapeWarehouse b0 :=
        mem_ordersInAisle_iff.mpr ⟨0, by simp [errataSshapeWarehouse], Fin.ext rfl⟩
      have hi1 : (1 : Fin 2) ∈ ordersInAisle errataSshapeWarehouse b0 :=
        mem_ordersInAisle_iff.mpr ⟨0, by simp [errataSshapeWarehouse], Fin.ext rfl⟩
      have hsum_eq : ∑ i ∈ ordersInAisle errataSshapeWarehouse b0, y i 0 = 2 := by
        have huniv : ordersInAisle errataSshapeWarehouse b0 = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]; fin_cases i <;> assumption
        rw [huniv, Fin.sum_univ_two, hy1 0, hy1 1]
        norm_num
      have hle := hMs 0 b0
      rw [hsum_eq] at hle
      rcases hδ 0 b0 with h0 | h1
      · exfalso
        rw [h0, mul_zero] at hle
        norm_num at hle
      · exact h1
    have hδ_all : ∀ b : Fin errataSshapeWarehouse.numAisles, δ 0 b = 1 := fun b ↦
      sshape_delta_upward_closed errataSshapeWarehouse hp hδ0 (Nat.zero_le b.1)
    have hcnt : ∀ b : Fin errataSshapeWarehouse.numAisles,
        (Finset.filter (fun b' ↦ δ 0 b' = 1) (Finset.Iic b)).card = b.1 + 1 := fun b ↦ by
      have hfilt : (Finset.filter (fun b' ↦ δ 0 b' = 1) (Finset.Iic b)) = Finset.Iic b := by
        ext b'
        simp [hδ_all b']
      rw [hfilt, Fin.card_Iic]
    have ho0 : o 0 b0 = 1 := (ho_iff b0).mpr ⟨hδ_all b0, by rw [hcnt b0]; decide⟩
    have ho1 : o 0 b1 = 0 := by
      have hne1 : o 0 b1 ≠ 1 := fun h1 ↦ by
        have hodd := ((ho_iff b1).mp h1).2
        change Odd (Finset.filter (fun b' ↦ δ 0 b' = 1) (Finset.Iic b1)).card at hodd
        rw [hcnt b1] at hodd
        exact (by decide : ¬ Odd 2) hodd
      exact (ho 0 b1).resolve_right hne1
    have ho2 : o 0 b2 = 1 := (ho_iff b2).mpr ⟨hδ_all b2, by rw [hcnt b2]; decide⟩
    rw [sshapeObj_def, sshapeFixObj_def]
    dsimp only
    have hsum_z : ∑ j : Fin 1, ∑ k : Fin 2, z j k = 2 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_two, hz1 0, hz1 1]
      norm_num
    have hsum_o : ∑ j : Fin 1, ∑ b : Fin errataSshapeWarehouse.numAisles,
        2 * errataSshapeWarehouse.aisleLen b * o j b = 32 := by
      rw [Fin.sum_univ_one, hsum3, ho0, ho1, ho2]
      have hl0 : errataSshapeWarehouse.aisleLen b0 = 10 := rfl
      have hl1 : errataSshapeWarehouse.aisleLen b1 = 8 := rfl
      have hl2 : errataSshapeWarehouse.aisleLen b2 = 6 := rfl
      rw [hl0, hl1, hl2]
      norm_num
    have hsum_d : ∑ j : Fin 1, ∑ b : Fin errataSshapeWarehouse.numAisles,
        errataSshapeWarehouse.aisleLen b * δ j b = 24 := by
      rw [Fin.sum_univ_one, hsum3, hδ_all b0, hδ_all b1, hδ_all b2]
      have hl0 : errataSshapeWarehouse.aisleLen b0 = 10 := rfl
      have hl1 : errataSshapeWarehouse.aisleLen b1 = 8 := rfl
      have hl2 : errataSshapeWarehouse.aisleLen b2 = 6 := rfl
      rw [hl0, hl1, hl2]
      norm_num
    have htau : errataSshapeWarehouse.tau = 1 / 2 := rfl
    rw [hsum_z, hsum_o, hsum_d, htau]
    constructor <;> norm_num
  have hmemY : (fun _ _ ↦ (1 : ℝ)) ∈ Prod.fst '' sshapeFeasible errataSshapeWarehouse := by
    rw [projY_sshapeFeasible errataSshapeWarehouse errataSshapeWarehouse_hasSufficientBigM,
      mem_partitionSet_iff, isBatchAssign_iff]
    refine ⟨fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp, fun _ ↦ ?_⟩
    simp [errataSshapeWarehouse]
  obtain ⟨p₀, hp₀, _⟩ := hmemY
  have hne : (sshapeFeasible errataSshapeWarehouse).Nonempty := ⟨p₀, hp₀⟩
  have hImg1 : sshapeObj errataSshapeWarehouse '' sshapeFeasible errataSshapeWarehouse = {17} := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hval p hp).1
    · rintro rfl
      exact ⟨p₀, hp₀, (hval p₀ hp₀).1⟩
  have hImg2 :
      sshapeFixObj errataSshapeWarehouse '' sshapeFeasible errataSshapeWarehouse = {13} := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hval p hp).2
    · rintro rfl
      exact ⟨p₀, hp₀, (hval p₀ hp₀).2⟩
  refine ⟨⟨p₀, hp₀, ?_⟩, ?_⟩
  · rw [(hval p₀ hp₀).1, (hval p₀ hp₀).2]
    norm_num
  · rw [hImg1, hImg2, csInf_singleton, csInf_singleton]
    norm_num

end SshapeErrata

/-! ### 4. Scope & modeling witnesses: finite-space normality & aggregation -/

section ScopeAndModelingWitnesses

/-- On the finite partitioned-permutation sample space of `sampleWarehouse`, the return-strategy
random variable `rvReturn sampleWarehouse` cannot follow any positive-variance Gaussian law
`gaussianReal m v` under `uniformBatchMeasure`. -/
theorem exists_sampleWarehouse_rvReturn_not_gaussianReal
    {mΩ : MeasurableSpace (PartitionedPerm (Fin 4) (Fin 2) sampleWarehouse.capacity)}
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ @HasLaw _ ℝ mΩ _ (rvReturn sampleWarehouse) (gaussianReal m v)
      (@uniformBatchMeasure (Fin 4) (Fin 2) _ _ sampleWarehouse.capacity mΩ) :=
  fun h ↦ hv (@uniformBatchMeasure_not_hasLaw_gaussianReal (Fin 4) (Fin 2) _ _
    sampleWarehouse.capacity mΩ _ m v h)

/-- Concrete pair of distinct order-to-batch assignments `y₁ ≠ y₂` in
`partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity` whose pattern aggregations under
`aggAssign sampleWarehouse` coincide. -/
theorem exists_sampleWarehouse_aggAssign_distinct_same_image :
    ∃ y₁ y₂ : Fin 4 → Fin 2 → ℝ,
      y₁ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      y₂ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity ∧
      y₁ ≠ y₂ ∧
      aggAssign sampleWarehouse y₁ = aggAssign sampleWarehouse y₂ := by
  have hbal : Fintype.card (Fin 4) = sampleWarehouse.capacity * Fintype.card (Fin 2) :=
    (isBalanced_iff _ _ _).mp sampleWarehouse_balanced
  have hcap : sampleWarehouse.capacity = 2 := by
    simp only [Fintype.card_fin] at hbal
    omega
  let y₁ : Fin 4 → Fin 2 → ℝ := fun i j ↦ if (i.1 < 2 ↔ j.1 = 0) then 1 else 0
  let y₂ : Fin 4 → Fin 2 → ℝ := fun i j ↦ y₁ (Equiv.swap (0 : Fin 4) 2 i) j
  have hy₁ : y₁ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity := by
    rw [mem_partitionSet_iff, hcap, isBatchAssign_iff]
    refine ⟨fun i j ↦ by dsimp [y₁]; split_ifs <;> simp, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_two]
      dsimp [y₁]
      by_cases hi : i.1 < 2 <;> simp [hi]
    · rw [Fin.sum_univ_four]
      dsimp [y₁]
      by_cases hj : j.1 = 0 <;> simp [hj] <;> norm_num
  have hy₂ : y₂ ∈ partitionSet (Fin 4) (Fin 2) sampleWarehouse.capacity := by
    rw [mem_partitionSet_iff] at hy₁ ⊢
    rw [isBatchAssign_iff] at hy₁ ⊢
    refine ⟨fun i j ↦ hy₁.1 _ j, fun i ↦ hy₁.2.1 _, fun j ↦ ?_⟩
    change ∑ i : Fin 4, y₁ (Equiv.swap (0 : Fin 4) 2 i) j = (sampleWarehouse.capacity : ℝ)
    rw [Fintype.sum_equiv (Equiv.swap (0 : Fin 4) 2)
      (fun i ↦ y₁ (Equiv.swap (0 : Fin 4) 2 i) j) (fun i ↦ y₁ i j) fun _ ↦ rfl]
    exact hy₁.2.2 j
  have hne : y₁ ≠ y₂ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    dsimp [y₁, y₂] at h00
    norm_num at h00
  have hpat02 : aislePattern sampleWarehouse 0 = aislePattern sampleWarehouse 2 := by
    have h0 : sampleWarehouse.orderItems 0 = {0, 2} := rfl
    have h2 : sampleWarehouse.orderItems 2 = {0, 1, 3} := rfl
    have ha1 : sampleWarehouse.itemAisle 1 = sampleWarehouse.itemAisle 0 := rfl
    have ha3 : sampleWarehouse.itemAisle 3 = sampleWarehouse.itemAisle 2 := rfl
    rw [aislePattern_def, aislePattern_def, h0, h2]
    ext b
    simp [ha1, ha3]
  have hagg : aggAssign sampleWarehouse y₁ = aggAssign sampleWarehouse y₂ := by
    ext t j
    rw [aggAssign_def, aggAssign_def]
    dsimp only [y₂]
    by_cases ht : t.1 = aislePattern sampleWarehouse 0
    · refine Finset.sum_bij (fun i _ ↦ Equiv.swap (0 : Fin 4) 2 i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [mem_patternOrders_iff] at hi ⊢
        by_cases h0 : i = 0
        · subst h0
          rw [Equiv.swap_apply_left, ← hpat02, hi]
        · by_cases h2 : i = 2
          · subst h2
            rw [Equiv.swap_apply_right, hpat02, hi]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h2, hi]
      · intro a₁ _ a₂ _ h
        exact (Equiv.swap (0 : Fin 4) 2).injective h
      · intro b hb
        refine ⟨Equiv.swap (0 : Fin 4) 2 b, ?_, by simp⟩
        rw [mem_patternOrders_iff] at hb ⊢
        by_cases h0 : b = 0
        · subst h0
          rw [Equiv.swap_apply_left, ← hpat02, hb]
        · by_cases h2 : b = 2
          · subst h2
            rw [Equiv.swap_apply_right, hpat02, hb]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h2, hb]
      · intro i _
        simp
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_pat := mem_patternOrders_iff.mp hi
      have hne0 : i ≠ 0 := by
        intro h0
        subst h0
        exact ht hi_pat.symm
      have hne2 : i ≠ 2 := by
        intro h2
        subst h2
        exact ht (hi_pat.symm.trans hpat02.symm)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]
  exact ⟨y₁, y₂, hy₁, hy₂, hne, hagg⟩

/-- Concrete 4-order, 3-aisle, 2-batch warehouse satisfying all standing assumptions
(`HasValidWeight`, `IsBalanced`, `HasSufficientBigM`, `Antitone aisleLen`) where all four orders
have distinct aisle patterns, refuting the strict inequality `|T| < |I|` claimed in
`main.tex:451`. -/
theorem exists_counterexample_card_realizedPatterns_eq_card_orders :
    ∃ W : Warehouse (Fin 4) (Fin 3) (Fin 2),
      HasValidWeight W ∧
      IsBalanced (Fin 4) (Fin 2) W.capacity ∧
      HasSufficientBigM W ∧
      Antitone W.aisleLen ∧
      0 < Fintype.card (Fin 4) ∧
      (realizedPatterns W).card = Fintype.card (Fin 4) ∧
      ¬ ((realizedPatterns W).card < Fintype.card (Fin 4)) := by
  let W : Warehouse (Fin 4) (Fin 3) (Fin 2) :=
    { numAisles := 3
      aisleLen := ![10, 8, 6]
      aisleLen_nonneg := fun b ↦ by fin_cases b <;> norm_num
      itemAisle := ![0, 1, 2]
      itemPos := ![5, 4, 3]
      itemPos_nonneg := fun k ↦ by fin_cases k <;> norm_num
      itemPos_le_aisleLen := fun k ↦ by fin_cases k <;> norm_num
      orderItems := ![{0}, {1}, {2}, {0, 1}]
      orderItems_nonempty := fun i ↦ by fin_cases i <;> simp
      capacity := 2
      tau := 1 / 2
      bigMK := fun _ ↦ 2
      bigMB := fun _ ↦ 2 }
  have hw : HasValidWeight W := by
    rw [hasValidWeight_iff]
    norm_num [W]
  have hbal : IsBalanced (Fin 4) (Fin 2) W.capacity := by
    rw [isBalanced_iff]
    simp [W]
  have hM : HasSufficientBigM W := by
    rw [hasSufficientBigM_def]
    refine ⟨fun k ↦ ?_, fun b ↦ ?_⟩ <;> simp [W]
  have hant : Antitone W.aisleLen := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [W] at hab ⊢ <;> norm_num
  have hpat_inj : Function.Injective (aislePattern W) := by
    intro i₁ i₂ heq
    have hmem : ∀ (b : Fin W.numAisles),
        b ∈ aislePattern W i₁ ↔ b ∈ aislePattern W i₂ := fun b ↦ by rw [heq]
    have ha0 : (W.itemAisle 0).1 = 0 := rfl
    have ha1 : (W.itemAisle 1).1 = 1 := rfl
    have ha2 : (W.itemAisle 2).1 = 2 := rfl
    have hb0 : ∃ b : Fin W.numAisles, b.1 = 0 := ⟨⟨0, by decide⟩, rfl⟩
    have hb1 : ∃ b : Fin W.numAisles, b.1 = 1 := ⟨⟨1, by decide⟩, rfl⟩
    have hb2 : ∃ b : Fin W.numAisles, b.1 = 2 := ⟨⟨2, by decide⟩, rfl⟩
    obtain ⟨b0, hb0'⟩ := hb0
    obtain ⟨b1, hb1'⟩ := hb1
    obtain ⟨b2, hb2'⟩ := hb2
    have h0 : ∀ i : Fin 4, b0 ∈ aislePattern W i ↔ i = 0 ∨ i = 3 := fun i ↦ by
      rw [mem_aislePattern_iff]
      fin_cases i
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
        exact ⟨0, by simp [W], Fin.ext (ha0.trans hb0'.symm)⟩
      · refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk1 : k = 1 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rw [hk1, ha1, hb0'] at hval
        omega
      · refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk2 : k = 2 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rw [hk2, ha2, hb0'] at hval
        omega
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
        exact ⟨0, by simp [W], Fin.ext (ha0.trans hb0'.symm)⟩
    have h1 : ∀ i : Fin 4, b1 ∈ aislePattern W i ↔ i = 1 ∨ i = 3 := fun i ↦ by
      rw [mem_aislePattern_iff]
      fin_cases i
      · refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk0 : k = 0 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rw [hk0, ha0, hb1'] at hval
        omega
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
        exact ⟨1, by simp [W], Fin.ext (ha1.trans hb1'.symm)⟩
      · refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk2 : k = 2 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rw [hk2, ha2, hb1'] at hval
        omega
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
        exact ⟨1, by simp [W], Fin.ext (ha1.trans hb1'.symm)⟩
    have h2 : ∀ i : Fin 4, b2 ∈ aislePattern W i ↔ i = 2 := fun i ↦ by
      rw [mem_aislePattern_iff]
      fin_cases i
      · refine ⟨?_, fun h ↦ by cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk0 : k = 0 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rw [hk0, ha0, hb2'] at hval
        omega
      · refine ⟨?_, fun h ↦ by cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk1 : k = 1 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rw [hk1, ha1, hb2'] at hval
        omega
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        exact ⟨2, by simp [W], Fin.ext (ha2.trans hb2'.symm)⟩
      · refine ⟨?_, fun h ↦ by cases h⟩
        rintro ⟨k, hk, hkb⟩
        have hk01 : k = 0 ∨ k = 1 := by simpa [W] using hk
        have hval := congrArg Fin.val hkb
        rcases hk01 with rfl | rfl
        · rw [ha0, hb2'] at hval; omega
        · rw [ha1, hb2'] at hval; omega
    have m0 := hmem b0
    have m1 := hmem b1
    have m2 := hmem b2
    rw [h0 i₁, h0 i₂] at m0
    rw [h1 i₁, h1 i₂] at m1
    rw [h2 i₁, h2 i₂] at m2
    fin_cases i₁ <;> fin_cases i₂ <;> simp at m0 m1 m2 ⊢
  have hcard : (realizedPatterns W).card = Fintype.card (Fin 4) := by
    rw [realizedPatterns_def, Finset.card_image_of_injective _ hpat_inj, Finset.card_univ]
  exact ⟨W, hw, hbal, hM, hant, by decide, hcard, by omega⟩

end ScopeAndModelingWitnesses

end Papers.arxiv_2206_11464

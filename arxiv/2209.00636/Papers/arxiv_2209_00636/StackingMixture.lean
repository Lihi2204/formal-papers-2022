module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Dustin, Bertrand Clarke, "Testing for
   the Important Components of Posterior Predictive Variance", arXiv:2209.00636 (v1),
   https://arxiv.org/abs/2209.00636. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00636.VarianceDecomposition
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Mixture

/-!
# Stacking Predictive Variance, Nested Two-Level Mixtures, and Gaussian Predictive Mixtures

Formalization of finite discrete BMA and stacking mixtures (`\eqref{postpredBMA}`,
`\eqref{postpredstack}`, `\eqref{stackmix}`), Section 3.1.1 Proposition 2
(`\label{General_pred_variance_prop_stacking}`, `\eqref{Conditional_Var_sum_stack}`,
`\eqref{condensed_var_stack}`), Section 3.2.1 two-level decompositions
(`\eqref{two_level_var_expand}`, `\eqref{T1}`–`\eqref{T3}`, Section 4.1 `\eqref{DraperOil}`),
Gaussian predictive mixtures (`\eqref{normalpredictive}`, Sections 2 and 5), and model-list
sensitivity (Sections 1 and 3.1) of Dean Dustin and Bertrand Clarke (`arXiv:2209.00636v1`).

## Main declarations

* `Papers.arxiv_2209_00636.predictiveMixture`,
  `Papers.arxiv_2209_00636.predictiveMixture_eq_sum`,
  `Papers.arxiv_2209_00636.isProbabilityMeasure_predictiveMixture`,
  `Papers.arxiv_2209_00636.memLp_predictiveMixture`,
  `Papers.arxiv_2209_00636.integral_predictiveMixture`: finite discrete predictive mixtures.
* `Papers.arxiv_2209_00636.stackingPredVariance_clause_ii_var`,
  `Papers.arxiv_2209_00636.stackingPredVariance_clause_ii`: Proposition 2, Clause (ii).
* `Papers.arxiv_2209_00636.prefixFiltration`, `Papers.arxiv_2209_00636.prefixWeight`,
  `Papers.arxiv_2209_00636.prefixCondMean`,
  `Papers.arxiv_2209_00636.stackingPredVariance_clause_i_filtration`,
  `Papers.arxiv_2209_00636.stackingPredVariance_clause_i`,
  `Papers.arxiv_2209_00636.stackingPredVariance_clause_i_one`: Proposition 2, Clause (i).
* `Papers.arxiv_2209_00636.isProbDist_prod_mul`, `Papers.arxiv_2209_00636.marginalFstWeight`,
  `Papers.arxiv_2209_00636.condSndWeight`, `Papers.arxiv_2209_00636.marginalSndWeight`,
  `Papers.arxiv_2209_00636.twoLevelPredVariance_sum`,
  `Papers.arxiv_2209_00636.jointTwoLevelPredVariance_sum`: nested two-level BMA/stacking sums.
* `Papers.arxiv_2209_00636.signalPlusNoise_residual_variance`,
  `Papers.arxiv_2209_00636.gaussianPredictiveMixture`,
  `Papers.arxiv_2209_00636.integral_gaussianPredictiveMixture`,
  `Papers.arxiv_2209_00636.variance_gaussianPredictiveMixture`: Gaussian predictive mixtures.
* `Papers.arxiv_2209_00636.variance_toPMF_toMeasure_eq_zero_iff`,
  `Papers.arxiv_2209_00636.exists_different_modelList_variance`: vanishing and sensitivity.

## Source correspondence

* `siuro_article.tex` L209–250, L303–314, L541–551, L724–727: `predictiveMixture`,
  `isProbDist_prod_mul`, `marginalSndWeight`, `isProbDist_marginalSndWeight`,
  `twoLevelPredictiveMixture_eq`, `sum_sq_sub_eq_zero_iff`,
  `variance_toPMF_toMeasure_eq_zero_iff`, `exists_different_modelList_variance`.
* `siuro_article.tex` L399–410, L1453–1471: `signalPlusNoise_residual_variance`,
  `gaussianPredictiveMixture`, `integral_gaussianPredictiveMixture`,
  `variance_gaussianPredictiveMixture`.
* `siuro_article.tex` L653–685 (Proposition 2): `stackingPredVariance_clause_ii_var`,
  `stackingPredVariance_clause_ii`, `prefixFiltration`, `prefixProj`, `prefixWeight`,
  `prefixCondMean`, `condExp_prefixFiltration_ae_eq`, `integral_condVar_prefixFiltration`,
  `stackingPredVariance_clause_i_filtration`, `stackingPredVariance_clause_i`,
  `stackingPredVariance_clause_i_one`.
* `siuro_article.tex` L736–769, L1121–1131: `marginalFstWeight`, `condSndWeight`,
  `marginalFstWeight_mul_condSndWeight`, `twoLevelWeightedVar_eq`, `twoLevelPredVariance_sum`,
  `jointTwoLevelPredVariance_sum`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2209_00636

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal BigOperators

/-! ### 1. Finite Discrete Mixtures (`predictiveMixture`) and BMA / Stacking Weights -/

section DiscreteMixture

variable {V β : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSpace β]

/-- Expectation under `hw.toPMF.toMeasure` equals the finite weighted sum `∑ v, w v * f v`. -/
@[local simp]
theorem integral_toPMF_toMeasure [MeasurableSingletonClass V] {w : V → ℝ} (hw : IsProbDist w)
    (f : V → ℝ) : ∫ v, f v ∂hw.toPMF.toMeasure = ∑ v, w v * f v := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hw.toReal_toPMF_apply, smul_eq_mul]

/-- Variance under `hw.toPMF.toMeasure` equals the weighted sum of squared deviations. -/
theorem variance_toPMF_toMeasure [MeasurableSingletonClass V] {w : V → ℝ} (hw : IsProbDist w)
    (f : V → ℝ) : Var[f; hw.toPMF.toMeasure] = ∑ v, w v * (f v - ∑ u, w u * f u) ^ 2 := by
  have hf : MemLp f 2 hw.toPMF.toMeasure := MemLp.of_discrete
  rw [variance_eq_integral hf.aemeasurable, integral_toPMF_toMeasure hw]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_toPMF_toMeasure hw]

/-- Finite discrete predictive mixture `∑ v, w v • κ v` (`\eqref{postpredBMA}`, `\eqref{stackmix}`).
-/
def predictiveMixture {w : V → ℝ} (hw : IsProbDist w) (κ : V → Measure β) : Measure β :=
  hw.toPMF.toMeasure.bind κ

/-- Unfolding formula for `predictiveMixture`. -/
theorem predictiveMixture_def {w : V → ℝ} (hw : IsProbDist w) (κ : V → Measure β) :
    predictiveMixture hw κ = hw.toPMF.toMeasure.bind κ := by rfl

/-- `predictiveMixture hw κ` equals the finite weighted measure sum `∑ v, ofReal (w v) • κ v`. -/
theorem predictiveMixture_eq_sum [MeasurableSingletonClass V] {w : V → ℝ} (hw : IsProbDist w)
    (κ : V → Measure β) : predictiveMixture hw κ = ∑ v, ENNReal.ofReal (w v) • κ v := by
  ext s hs
  have hsum : ∀ u : Finset V,
      (∑ v ∈ u, ENNReal.ofReal (w v) • κ v) s = ∑ v ∈ u, ENNReal.ofReal (w v) * κ v s := by
    classical intro u; induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha _ => simp [Finset.sum_insert ha, smul_apply]
  rw [hsum, predictiveMixture_def, Measure.bind_apply hs (measurable_of_finite κ).aemeasurable,
    lintegral_fintype fun v ↦ κ v s]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [hw.toPMF.toMeasure_apply_singleton v (measurableSet_singleton v), hw.toPMF_apply, mul_comm]

/-- Mixing probability measures `κ v` with `hw : IsProbDist w` gives a probability measure. -/
instance isProbabilityMeasure_predictiveMixture [MeasurableSingletonClass V] {w : V → ℝ}
    (hw : IsProbDist w) (κ : V → Measure β) [∀ v, IsProbabilityMeasure (κ v)] :
    IsProbabilityMeasure (predictiveMixture hw κ) := by
  rw [isProbabilityMeasure_iff, predictiveMixture_def,
    Measure.bind_apply MeasurableSet.univ (measurable_of_finite κ).aemeasurable]; simp

private lemma aestronglyMeasurable_predictiveMixture [MeasurableSingletonClass V] {w : V → ℝ}
    (hw : IsProbDist w) (κ : V → Measure β) {f : β → ℝ}
    (hf : ∀ v, AEStronglyMeasurable f (κ v)) :
    AEStronglyMeasurable f (predictiveMixture hw κ) := by
  rw [predictiveMixture_eq_sum hw κ]
  have h : ∀ u : Finset V, AEStronglyMeasurable f (∑ v ∈ u, ENNReal.ofReal (w v) • κ v) := by
    classical intro u; induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => rw [Finset.sum_insert ha]; exact ((hf a).smul_measure _).add_measure ih
  exact h Finset.univ

/-- Componentwise `L²` integrability implies `MemLp Y 2 (predictiveMixture hw κ)`. -/
theorem memLp_predictiveMixture [MeasurableSingletonClass V] {w : V → ℝ} (hw : IsProbDist w)
    (κ : V → Measure β) {Y : β → ℝ} (hY : ∀ v, MemLp Y 2 (κ v)) :
    MemLp Y 2 (predictiveMixture hw κ) := by
  rw [predictiveMixture_def, Measure.memLp_two_bind_iff (measurable_of_finite κ)
    (aestronglyMeasurable_predictiveMixture hw κ fun v ↦ (hY v).aestronglyMeasurable)]
  exact ⟨Eventually.of_forall hY, Integrable.of_finite⟩

/-- Predictive mean under `predictiveMixture hw κ` equals `∑ v, w v * ∫ y, Y y ∂κ v`. -/
theorem integral_predictiveMixture [MeasurableSingletonClass V] {w : V → ℝ} (hw : IsProbDist w)
    (κ : V → Measure β) {Y : β → ℝ} (hY : ∀ v, Integrable Y (κ v)) :
    ∫ y, Y y ∂predictiveMixture hw κ = ∑ v, w v * ∫ y, Y y ∂κ v := by
  have hint : Integrable Y (hw.toPMF.toMeasure.bind κ) :=
    (Measure.integrable_bind_iff (measurable_of_finite κ)
      (aestronglyMeasurable_predictiveMixture hw κ fun v ↦ (hY v).aestronglyMeasurable)).mpr
      ⟨Eventually.of_forall hY, Integrable.of_finite⟩
  rw [predictiveMixture_def, Measure.integral_bind (measurable_of_finite κ).aemeasurable hint,
    integral_toPMF_toMeasure hw]

end DiscreteMixture

/-! ### 2. Condensed Discrete Mixture Variance (`\eqref{condensed_var_stack}`) -/

section Proposition2ClauseII

variable {V β : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [MeasurableSpace β]

/-- Total predictive variance under a finite discrete mixture `predictiveMixture hw κ` of `L²`
probability kernels decomposes into the `w`-weighted sum of within-component variances plus the
discrete variance of component means under `hw.toPMF.toMeasure` (`\eqref{condensed_var_stack}`). -/
theorem stackingPredVariance_clause_ii_var {w : V → ℝ} (hw : IsProbDist w) (κ : V → Measure β)
    [∀ v, IsProbabilityMeasure (κ v)] {Y : β → ℝ} (hY : ∀ v, MemLp Y 2 (κ v)) :
    Var[Y; predictiveMixture hw κ] =
      (∑ v, w v * Var[Y; κ v]) + Var[fun v ↦ ∫ y, Y y ∂κ v; hw.toPMF.toMeasure] := by
  have hmem := memLp_predictiveMixture hw κ hY
  rw [predictiveMixture_def] at hmem ⊢
  rw [TauCeti.Probability.variance_bind (measurable_of_finite κ)
    (Eventually.of_forall fun _ ↦ inferInstance) hmem, integral_toPMF_toMeasure hw]

/-- Explicit finite-sum condensed variance decomposition (`\eqref{condensed_var_stack}`): for
`hw : IsProbDist w` and probability kernels `κ` with `∀ v, MemLp Y 2 (κ v)`, the predictive
variance `Var[Y; predictiveMixture hw κ]` equals the `w`-weighted within-component variance plus
the `w`-weighted sum of squared deviations of component means from the overall mixture mean. -/
theorem stackingPredVariance_clause_ii {w : V → ℝ} (hw : IsProbDist w) (κ : V → Measure β)
    [∀ v, IsProbabilityMeasure (κ v)] {Y : β → ℝ} (hY : ∀ v, MemLp Y 2 (κ v)) :
    Var[Y; predictiveMixture hw κ] = (∑ v, w v * Var[Y; κ v]) +
      ∑ v, w v * ((∫ y, Y y ∂κ v) - ∑ u, w u * ∫ y, Y y ∂κ u) ^ 2 := by
  rw [stackingPredVariance_clause_ii_var hw κ hY, variance_toPMF_toMeasure hw]

end Proposition2ClauseII

/-! ### 3. Multi-Factor Prefix-Filtration Variance (`\eqref{Conditional_Var_sum_stack}`) -/

section PrefixMeasurableSpace

variable {K : ℕ} (ι : Fin K → Type*)

/-- Prefix σ-algebra on `Π j : Fin K, ι j` generated by the first `k` coordinates. -/
@[instance_reducible]
def prefixFiltration [m : ∀ k, MeasurableSpace (ι k)] (k : Fin (K + 1)) :
    MeasurableSpace (Π j, ι j) :=
  ⨆ j : Fin k.1,
    MeasurableSpace.comap (fun v : Π i, ι i ↦ v ⟨j.1, by omega⟩) (m ⟨j.1, by omega⟩)

/-- Unfolding formula for `prefixFiltration`. -/
theorem prefixFiltration_def [m : ∀ k, MeasurableSpace (ι k)] (k : Fin (K + 1)) :
    prefixFiltration ι k = ⨆ j : Fin k.1,
      MeasurableSpace.comap (fun v : Π i, ι i ↦ v ⟨j.1, by omega⟩) (m ⟨j.1, by omega⟩) := by rfl

/-- At `k = 0`, `prefixFiltration` is `⊥`. -/
@[simp]
theorem prefixFiltration_zero [∀ k, MeasurableSpace (ι k)] : prefixFiltration ι 0 = ⊥ := by
  simp [prefixFiltration_def]

private lemma prefixFiltration_last [∀ k, MeasurableSpace (ι k)] :
    prefixFiltration ι (Fin.last K) = (MeasurableSpace.pi : MeasurableSpace (Π j, ι j)) := by
  rw [prefixFiltration_def]; simp only [Fin.val_last]; rfl

private lemma monotone_prefixFiltration [m : ∀ k, MeasurableSpace (ι k)] :
    Monotone (prefixFiltration ι) := fun _ b hab ↦
  iSup_le fun j ↦ le_iSup (fun j' : Fin b.1 ↦
    MeasurableSpace.comap (fun v : Π i, ι i ↦ v ⟨j'.1, by omega⟩) (m ⟨j'.1, by omega⟩))
    ⟨j.1, lt_of_lt_of_le j.2 hab⟩

/-- Every level of `prefixFiltration ι` lies below `MeasurableSpace.pi`. -/
theorem prefixFiltration_le [∀ k, MeasurableSpace (ι k)] (k : Fin (K + 1)) :
    prefixFiltration ι k ≤ (MeasurableSpace.pi : MeasurableSpace (Π j, ι j)) :=
  prefixFiltration_last ι ▸ monotone_prefixFiltration ι (Fin.le_last k)

/-- Projection onto the first `k` coordinates of `v : Π j : Fin K, ι j`. -/
def prefixProj (k : Fin (K + 1)) (v : Π j, ι j) : Π j : Fin k.1, ι ⟨j.1, by omega⟩ :=
  fun j ↦ v ⟨j.1, by omega⟩

/-- Unfolding formula for `prefixProj`. -/
theorem prefixProj_def (k : Fin (K + 1)) (v : Π j, ι j) :
    prefixProj ι k v = fun j : Fin k.1 ↦ v ⟨j.1, by omega⟩ := by rfl

private lemma prefixFiltration_eq_comap_prefixProj [m : ∀ k, MeasurableSpace (ι k)]
    (k : Fin (K + 1)) :
    prefixFiltration ι k = MeasurableSpace.comap (prefixProj ι k)
      (MeasurableSpace.pi : MeasurableSpace (Π j : Fin k.1, ι ⟨j.1, by omega⟩)) := by
  rw [prefixFiltration_def]
  change _ = MeasurableSpace.comap (prefixProj ι k) (⨆ j : Fin k.1,
    MeasurableSpace.comap (fun p : Π i : Fin k.1, ι ⟨i.1, by omega⟩ ↦ p j) (m ⟨j.1, by omega⟩))
  rw [MeasurableSpace.comap_iSup]; exact iSup_congr fun _ ↦ by rw [MeasurableSpace.comap_comp]; rfl

end PrefixMeasurableSpace

section PrefixConditionalMoments

variable {K : ℕ} {ι : Fin K → Type*} [∀ j, Fintype (ι j)]

private lemma sum_prefix_fiber (k : Fin (K + 1)) (v : Π j, ι j)
    (g : (Π j : Fin k.1, ι ⟨j.1, by omega⟩) → ℝ) :
    (∑ p : (Π j : Fin k.1, ι ⟨j.1, by omega⟩),
      let _ := Classical.propDecidable (prefixProj ι k v = p)
      if prefixProj ι k v = p then g p else 0) = g (prefixProj ι k v) := by
  let _ : DecidableEq (Π j : Fin k.1, ι ⟨j.1, by omega⟩) := Classical.decEq _
  have h : (∑ p : (Π j : Fin k.1, ι ⟨j.1, by omega⟩),
      if prefixProj ι k v = p then g p else 0) = g (prefixProj ι k v) := by simp
  rw [← h]

private lemma sum_fiber_prefixProj (k : Fin (K + 1)) (h : (Π j, ι j) → ℝ) :
    (∑ p : (Π j : Fin k.1, ι ⟨j.1, by omega⟩), ∑ v : Π j, ι j,
      let _ := Classical.propDecidable (prefixProj ι k v = p)
      if prefixProj ι k v = p then h v else 0) = ∑ v : Π j, ι j, h v := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ sum_prefix_fiber k v fun _ ↦ h v

/-- Marginal weight assigned to a length-`k` factor prefix `p`. -/
def prefixWeight (w : (Π j, ι j) → ℝ) (k : Fin (K + 1))
    (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) : ℝ :=
  ∑ v : Π j, ι j, let _ := Classical.propDecidable (prefixProj ι k v = p)
    if prefixProj ι k v = p then w v else 0

/-- Unfolding formula for `prefixWeight`. -/
theorem prefixWeight_def (w : (Π j, ι j) → ℝ) (k : Fin (K + 1))
    (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) :
    prefixWeight w k p = ∑ v : Π j, ι j, let _ := Classical.propDecidable (prefixProj ι k v = p)
      if prefixProj ι k v = p then w v else 0 := by rfl

/-- Nonnegativity of `prefixWeight` under nonnegative weights `w`. -/
theorem prefixWeight_nonneg {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v) (k : Fin (K + 1))
    (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) : 0 ≤ prefixWeight w k p := by
  rw [prefixWeight_def]
  exact Finset.sum_nonneg fun v _ ↦ by by_cases hp : prefixProj ι k v = p <;> simp [hp, hw v]

/-- Sum of `prefixWeight w k` over all length-`k` prefixes equals the total sum `∑ v, w v`. -/
@[simp]
theorem sum_prefixWeight (w : (Π j, ι j) → ℝ) (k : Fin (K + 1)) :
    ∑ p : (Π j : Fin k.1, ι ⟨j.1, by omega⟩), prefixWeight w k p = ∑ v, w v :=
  sum_fiber_prefixProj k w

/-- Marginal prefix weights of `hw : IsProbDist w` sum to `1`. -/
theorem sum_prefixWeight_eq_one {w : (Π j, ι j) → ℝ} (hw : IsProbDist w) (k : Fin (K + 1)) :
    ∑ p : (Π j : Fin k.1, ι ⟨j.1, by omega⟩), prefixWeight w k p = 1 :=
  (sum_prefixWeight w k).trans hw.sum_eq_one

/-- `prefixWeight w k` is a probability distribution whenever `w` is. -/
theorem isProbDist_prefixWeight {w : (Π j, ι j) → ℝ} (hw : IsProbDist w) (k : Fin (K + 1)) :
    IsProbDist (prefixWeight w k) := ⟨prefixWeight_nonneg hw.nonneg k, sum_prefixWeight_eq_one hw k⟩

/-- Conditional expectation `E(f(V) | V_1 = p_1, ..., V_k = p_k)` under weights `w`. -/
def prefixCondMean (w f : (Π j, ι j) → ℝ) (k : Fin (K + 1))
    (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) : ℝ :=
  (∑ v : Π j, ι j, let _ := Classical.propDecidable (prefixProj ι k v = p)
    if prefixProj ι k v = p then w v * f v else 0) / prefixWeight w k p

/-- Unfolding formula for `prefixCondMean`. -/
theorem prefixCondMean_def (w f : (Π j, ι j) → ℝ) (k : Fin (K + 1))
    (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) :
    prefixCondMean w f k p = (∑ v : Π j, ι j,
      let _ := Classical.propDecidable (prefixProj ι k v = p)
      if prefixProj ι k v = p then w v * f v else 0) / prefixWeight w k p := by rfl

private lemma prefixCondMean_of_val_eq_zero {w : (Π j, ι j) → ℝ} (hw : IsProbDist w)
    (f : (Π j, ι j) → ℝ) {k : Fin (K + 1)} (hk : k.1 = 0)
    (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) : prefixCondMean w f k p = ∑ v, w v * f v := by
  have hall : ∀ v : Π j, ι j, prefixProj ι k v = p := fun v ↦
    funext fun j ↦ (Nat.not_lt_zero j.1 (hk ▸ j.2)).elim
  have hw0 : prefixWeight w k p = 1 := by
    rw [prefixWeight_def, ← hw.sum_eq_one]
    exact Finset.sum_congr rfl fun v _ ↦ by dsimp only; simp [hall v]
  rw [prefixCondMean_def, hw0, div_one]
  exact Finset.sum_congr rfl fun v _ ↦ by dsimp only; simp [hall v]

/-- At `k = 0`, `prefixCondMean w f 0 p` equals the overall weighted mean `∑ v, w v * f v`. -/
theorem prefixCondMean_zero {w : (Π j, ι j) → ℝ} (hw : IsProbDist w) (f : (Π j, ι j) → ℝ)
    (p : Π j : Fin (0 : Fin (K + 1)).1, ι ⟨j.1, by omega⟩) :
    prefixCondMean w f 0 p = ∑ v, w v * f v :=
  prefixCondMean_of_val_eq_zero hw f (Fin.val_zero (K + 1)) p

private lemma prefixWeight_mul_prefixCondMean {w : (Π j, ι j) → ℝ} (hw : ∀ v, 0 ≤ w v)
    (f : (Π j, ι j) → ℝ) (k : Fin (K + 1)) (p : Π j : Fin k.1, ι ⟨j.1, by omega⟩) :
    prefixWeight w k p * prefixCondMean w f k p = ∑ v : Π j, ι j,
      let _ := Classical.propDecidable (prefixProj ι k v = p)
      if prefixProj ι k v = p then w v * f v else 0 := by
  rw [prefixCondMean_def]
  rcases eq_or_ne (prefixWeight w k p) 0 with h0 | hne
  · rw [h0, zero_mul]; rw [prefixWeight_def] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ by
      by_cases hp : prefixProj ι k v = p <;> simp [hp, hw v]).mp h0
    exact (Finset.sum_eq_zero fun v hv ↦ by
      have hv0 := hall v hv; by_cases hp : prefixProj ι k v = p <;> simp_all).symm
  · exact mul_div_cancel₀ _ hne

section PrefixMeasurableMoments

variable [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]

/-- Conditional expectation given `prefixFiltration ι k` agrees a.e. with `prefixCondMean`. -/
theorem condExp_prefixFiltration_ae_eq {w : (Π j, ι j) → ℝ} (hw : IsProbDist w)
    (f : (Π j, ι j) → ℝ) (k : Fin (K + 1)) :
    (hw.toPMF.toMeasure)[f | prefixFiltration ι k] =ᵐ[hw.toPMF.toMeasure]
      fun v ↦ prefixCondMean w f k (prefixProj ι k v) := by
  let g : (Π j, ι j) → ℝ := fun v ↦ prefixCondMean w f k (prefixProj ι k v)
  have hm := prefixFiltration_le ι k
  have hproj : Measurable[prefixFiltration ι k, MeasurableSpace.pi] (prefixProj ι k) := by
    rw [prefixFiltration_eq_comap_prefixProj]; exact measurable_iff_comap_le.mpr le_rfl
  have hg_meas : StronglyMeasurable[prefixFiltration ι k] g :=
    (measurable_of_finite (prefixCondMean w f k)).stronglyMeasurable.comp_measurable hproj
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable
  have hs_pi : MeasurableSet s := hm s hs
  rw [prefixFiltration_eq_comap_prefixProj] at hs
  obtain ⟨t, -, rfl⟩ : ∃ t : Set (Π j : Fin k.1, ι ⟨j.1, by omega⟩),
      MeasurableSet t ∧ prefixProj ι k ⁻¹' t = s := hs
  rw [← integral_indicator hs_pi, ← integral_indicator hs_pi, integral_toPMF_toMeasure hw,
    integral_toPMF_toMeasure hw,
    ← sum_fiber_prefixProj k (fun v ↦ w v * (prefixProj ι k ⁻¹' t).indicator g v),
    ← sum_fiber_prefixProj k (fun v ↦ w v * (prefixProj ι k ⁻¹' t).indicator f v)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ t
  · trans prefixWeight w k p * prefixCondMean w f k p
    · rw [prefixWeight_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by
        by_cases hvp : prefixProj ι k v = p <;> simp [Set.indicator, hvp, hp, g]
    · rw [prefixWeight_mul_prefixCondMean hw.nonneg f k p]
      exact Finset.sum_congr rfl fun v _ ↦ by
        by_cases hvp : prefixProj ι k v = p <;> simp [Set.indicator, hvp, hp]
  · exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases hvp : prefixProj ι k v = p <;> simp [Set.indicator, hvp, hp]

/-- Expected conditional variance across `prefixFiltration` levels as a finite prefix sum. -/
theorem integral_condVar_prefixFiltration {w : (Π j, ι j) → ℝ} (hw : IsProbDist w)
    (f : (Π j, ι j) → ℝ) (k : Fin K) :
    ∫ v, Var[(hw.toPMF.toMeasure)[f | prefixFiltration ι k.succ];
        hw.toPMF.toMeasure | prefixFiltration ι k.castSucc] v ∂hw.toPMF.toMeasure =
      ∑ p : (Π j : Fin (k.1 + 1), ι ⟨j.1, by omega⟩), prefixWeight w k.succ p *
        (prefixCondMean w f k.succ p -
          prefixCondMean w f k.castSucc (fun j : Fin k.1 ↦ p ⟨j.1, by omega⟩)) ^ 2 := by
  let P : Measure (Π j, ι j) := hw.toPMF.toMeasure
  have hm1 := monotone_prefixFiltration ι (Fin.castSucc_le_succ k)
  have hm2 := prefixFiltration_le ι k.succ
  rw [integral_condVar (hm1.trans hm2)]
  have hcongr : (fun v ↦ (P[f | prefixFiltration ι k.succ] v -
        P[P[f | prefixFiltration ι k.succ] | prefixFiltration ι k.castSucc] v) ^ 2) =ᵐ[P]
      fun v ↦ (prefixCondMean w f k.succ (prefixProj ι k.succ v) -
        prefixCondMean w f k.castSucc (prefixProj ι k.castSucc v)) ^ 2 := by
    filter_upwards [condExp_prefixFiltration_ae_eq hw f k.succ,
      (condExp_condExp_of_le (μ := P) (f := f) hm1 hm2).trans
        (condExp_prefixFiltration_ae_eq hw f k.castSucc)] with v hv1 hv2; rw [hv1, hv2]
  rw [integral_congr_ae hcongr, integral_toPMF_toMeasure hw]
  let Δ : (Π j : Fin k.succ.1, ι ⟨j.1, by omega⟩) → ℝ := fun p ↦
    (prefixCondMean w f k.succ p -
      prefixCondMean w f k.castSucc (fun j : Fin k.1 ↦ p ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ^ 2
  change (∑ v : Π j, ι j, w v * Δ (prefixProj ι k.succ v)) =
    ∑ p : (Π j : Fin k.succ.1, ι ⟨j.1, by omega⟩), prefixWeight w k.succ p * Δ p
  rw [← sum_fiber_prefixProj k.succ (fun v ↦ w v * Δ (prefixProj ι k.succ v))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [prefixWeight_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases hvp : prefixProj ι k.succ v = p <;> simp [hvp]

/-- Multi-factor discrete mixture variance decomposition in prefix-filtration form
(`\eqref{Conditional_Var_sum_stack}`): for `1 ≤ K` finite factor spaces, `hw : IsProbDist w`, and
`L²` probability kernels `κ`, `Var[Y; predictiveMixture hw κ]` equals the `w`-weighted within-model
variance plus `K - 1` expected conditional variances of component means across successive levels of
`prefixFiltration ι` plus the variance of the first-factor conditional mean. -/
theorem stackingPredVariance_clause_i_filtration (hK : 1 ≤ K) {β : Type*} [MeasurableSpace β]
    {w : (Π j, ι j) → ℝ} (hw : IsProbDist w) (κ : (Π j, ι j) → Measure β)
    [∀ v, IsProbabilityMeasure (κ v)] {Y : β → ℝ} (hY : ∀ v, MemLp Y 2 (κ v)) :
    let P : Measure (Π j, ι j) := hw.toPMF.toMeasure
    let μY : (Π j, ι j) → ℝ := fun v ↦ ∫ y, Y y ∂κ v
    Var[Y; predictiveMixture hw κ] = (∑ v, w v * Var[Y; κ v]) +
      (∑ k : Fin (K - 1), ∫ v, Var[P[μY | prefixFiltration ι ⟨k.1 + 2, by omega⟩];
        P | prefixFiltration ι ⟨k.1 + 1, by omega⟩] v ∂P) +
      Var[P[μY | prefixFiltration ι ⟨1, by omega⟩]; P] := by
  intro P μY
  rw [stackingPredVariance_clause_ii_var hw κ hY]
  have htel := generalPredVariance_clause_i_integral hK (prefixFiltration ι)
    (monotone_prefixFiltration ι) (prefixFiltration_zero ι)
    (prefixFiltration_le ι (Fin.last K)) (μ := P) (Y := μY) MemLp.of_discrete
  have hterm : Var[μY; P | prefixFiltration ι (Fin.last K)] = 0 := by
    rw [prefixFiltration_last]
    exact condVar_of_stronglyMeasurable_eq_zero (hm := le_rfl)
      (measurable_of_finite μY).stronglyMeasurable Integrable.of_finite
  rw [hterm, Pi.zero_def, integral_zero, zero_add] at htel; linarith

/-- Multi-factor discrete mixture variance decomposition in explicit finite prefix-sum form
(`\eqref{Conditional_Var_sum_stack}`): for `1 ≤ K`, `hw : IsProbDist w`, and `L²` probability
kernels `κ`, `Var[Y; predictiveMixture hw κ]` equals the `w`-weighted within-model variance plus
`K - 1` `prefixWeight`-weighted sums of squared successive `prefixCondMean` increments plus the
outer first-factor squared deviation sum. -/
theorem stackingPredVariance_clause_i (hK : 1 ≤ K) {β : Type*} [MeasurableSpace β]
    {w : (Π j, ι j) → ℝ} (hw : IsProbDist w) (κ : (Π j, ι j) → Measure β)
    [∀ v, IsProbabilityMeasure (κ v)] {Y : β → ℝ} (hY : ∀ v, MemLp Y 2 (κ v)) :
    let μY : (Π j, ι j) → ℝ := fun v ↦ ∫ y, Y y ∂κ v
    Var[Y; predictiveMixture hw κ] = (∑ v, w v * Var[Y; κ v]) +
      (∑ k : Fin (K - 1), ∑ p : (Π j : Fin (k.1 + 2), ι ⟨j.1, by omega⟩),
        prefixWeight w ⟨k.1 + 2, by omega⟩ p * (prefixCondMean w μY ⟨k.1 + 2, by omega⟩ p -
          prefixCondMean w μY ⟨k.1 + 1, by omega⟩
            (fun j : Fin (k.1 + 1) ↦ p ⟨j.1, by omega⟩)) ^ 2) +
      ∑ p : (Π j : Fin 1, ι ⟨j.1, by omega⟩), prefixWeight w ⟨1, by omega⟩ p *
        (prefixCondMean w μY ⟨1, by omega⟩ p - ∑ u, w u * μY u) ^ 2 := by
  intro μY
  rw [stackingPredVariance_clause_i_filtration hK hw κ hY]
  let P : Measure (Π j, ι j) := hw.toPMF.toMeasure
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      integral_condVar_prefixFiltration hw μY ⟨k.1 + 1, by omega⟩
  · have hbot : Var[P[μY | prefixFiltration ι ⟨1, by omega⟩]; P | prefixFiltration ι 0] =
        fun _ ↦ Var[P[μY | prefixFiltration ι ⟨1, by omega⟩]; P] := by
      rw [prefixFiltration_zero, condVar_bot integrable_condExp.aemeasurable]
    have hint := integral_condVar_prefixFiltration hw μY ⟨0, hK⟩
    change ∫ v, Var[P[μY | prefixFiltration ι ⟨1, by omega⟩];
        P | prefixFiltration ι 0] v ∂P = _ at hint
    rw [hbot, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint
    rw [hint]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [prefixCondMean_of_val_eq_zero hw μY (k := (⟨0, hK⟩ : Fin K).castSucc) rfl]; rfl

end PrefixMeasurableMoments

end PrefixConditionalMoments

/-- Single-factor (`K = 1`) discrete mixture variance decomposition (`siuro_article.tex`
L658–662): for one finite factor space `ι 0`, `hw : IsProbDist w`, and `L²` probability kernels
`κ`, `Var[Y; predictiveMixture hw κ]` equals the `w`-weighted within-model variance plus the
`prefixWeight`-weighted squared deviations of single-factor conditional means from the overall
mixture mean. -/
theorem stackingPredVariance_clause_i_one {ι : Fin 1 → Type*} {β : Type*}
    [∀ j, Fintype (ι j)] [∀ j, MeasurableSpace (ι j)] [∀ j, MeasurableSingletonClass (ι j)]
    [MeasurableSpace β] {w : (Π j, ι j) → ℝ} (hw : IsProbDist w)
    (κ : (Π j, ι j) → Measure β) [∀ v, IsProbabilityMeasure (κ v)] {Y : β → ℝ}
    (hY : ∀ v, MemLp Y 2 (κ v)) :
    let μY : (Π j, ι j) → ℝ := fun v ↦ ∫ y, Y y ∂κ v
    Var[Y; predictiveMixture hw κ] = (∑ v, w v * Var[Y; κ v]) +
      ∑ p : (Π j : Fin 1, ι ⟨j.1, by omega⟩), prefixWeight w ⟨1, by omega⟩ p *
        (prefixCondMean w μY ⟨1, by omega⟩ p - ∑ u, w u * μY u) ^ 2 := by
  simpa using stackingPredVariance_clause_i le_rfl hw κ hY

/-! ### 4. Two-Level Nested Mixtures (`\eqref{postpredBMA}`, `\eqref{T1}`–`\eqref{T3}`) -/

section TwoLevelMixtures

variable {I J β : Type*}

/-- Two-stage weights `(i, j) ↦ ξ i * ω i j` satisfy `IsProbDist`. -/
theorem isProbDist_prod_mul [Fintype I] [Fintype J] {ξ : I → ℝ} (hξ : IsProbDist ξ)
    {ω : I → J → ℝ} (hω : ∀ i, IsProbDist (ω i)) :
    IsProbDist (fun p : I × J ↦ ξ p.1 * ω p.1 p.2) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hξ.nonneg p.1) ((hω p.1).nonneg p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, (hω _).sum_eq_one, mul_one]; exact hξ.sum_eq_one

/-- First-factor marginal weight `ξ i = ∑ j, w (i, j)`. -/
def marginalFstWeight [Fintype J] (w : I × J → ℝ) (i : I) : ℝ := ∑ j : J, w (i, j)

/-- Unfolding formula for `marginalFstWeight`. -/
theorem marginalFstWeight_def [Fintype J] (w : I × J → ℝ) (i : I) :
    marginalFstWeight w i = ∑ j : J, w (i, j) := by rfl

/-- Conditional second-factor weight `ω_{ij} = w (i, j) / marginalFstWeight w i`. -/
def condSndWeight [Fintype J] (w : I × J → ℝ) (i : I) (j : J) : ℝ :=
  w (i, j) / marginalFstWeight w i

/-- Unfolding formula for `condSndWeight`. -/
theorem condSndWeight_def [Fintype J] (w : I × J → ℝ) (i : I) (j : J) :
    condSndWeight w i j = w (i, j) / marginalFstWeight w i := by rfl

/-- Product rule `marginalFstWeight w i * condSndWeight w i j = w (i, j)` for nonnegative `w`. -/
@[simp]
theorem marginalFstWeight_mul_condSndWeight [Fintype J] {w : I × J → ℝ} (hw : ∀ p, 0 ≤ w p)
    (i : I) (j : J) : marginalFstWeight w i * condSndWeight w i j = w (i, j) := by
  rw [condSndWeight_def]
  rcases eq_or_ne (marginalFstWeight w i) 0 with h0 | hne
  · rw [h0, zero_mul]; rw [marginalFstWeight_def] at h0
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw (i, k)).mp h0 j (Finset.mem_univ j)).symm
  · exact mul_div_cancel₀ _ hne

/-- Variable-subset marginal weight `w_var j = ∑ i, ξ i * ω i j` (`siuro_article.tex` L245). -/
def marginalSndWeight [Fintype I] (ξ : I → ℝ) (ω : I → J → ℝ) (j : J) : ℝ := ∑ i : I, ξ i * ω i j

/-- Unfolding formula for `marginalSndWeight`. -/
theorem marginalSndWeight_def [Fintype I] (ξ : I → ℝ) (ω : I → J → ℝ) (j : J) :
    marginalSndWeight ξ ω j = ∑ i : I, ξ i * ω i j := by rfl

/-- `marginalSndWeight ξ ω` satisfies `IsProbDist` (`siuro_article.tex` L245 and L312). -/
theorem isProbDist_marginalSndWeight [Fintype I] [Fintype J] {ξ : I → ℝ} (hξ : IsProbDist ξ)
    {ω : I → J → ℝ} (hω : ∀ i, IsProbDist (ω i)) : IsProbDist (marginalSndWeight ξ ω) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ.nonneg i) ((hω i).nonneg j), ?_⟩
  simp_rw [marginalSndWeight_def]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hω _).sum_eq_one, mul_one]; exact hξ.sum_eq_one

private lemma row_sq_decomp [Fintype J] (x : ℝ) {r : J → ℝ} (hr : x = 0 ∨ ∑ j, r j = 1)
    (a : J → ℝ) (c : ℝ) : x * (∑ j, r j * (a j - c) ^ 2) =
      x * (∑ j, r j * (a j - ∑ k, r k * a k) ^ 2) + x * ((∑ k, r k * a k) - c) ^ 2 := by
  rcases hr with rfl | hr1
  · simp
  · let m : ℝ := ∑ k, r k * a k
    have hexp : ∀ j : J, r j * (a j - c) ^ 2 =
        r j * (a j - m) ^ 2 + 2 * (m - c) * (r j * a j - r j * m) + r j * (m - c) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hr1]
    change x * ((∑ j, r j * (a j - m) ^ 2) + 2 * (m - c) * (m - 1 * m) + 1 * (m - c) ^ 2) = _; ring

/-- Two-level ANOVA sum-of-squares identity (`\eqref{T2}` + `\eqref{T3}`). -/
theorem twoLevelWeightedVar_eq [Fintype I] [Fintype J] (ξ : I → ℝ) (ω : I → J → ℝ)
    (hω_sum : ∀ i, ∑ j, ω i j = 1) (yHat : I → J → ℝ) (yBar : ℝ) :
    (∑ p : I × J, ξ p.1 * ω p.1 p.2 * (yHat p.1 p.2 - yBar) ^ 2) =
      (∑ i, ξ i * ∑ j, ω i j * (yHat i j - ∑ k, ω i k * yHat i k) ^ 2) +
        ∑ i, ξ i * ((∑ j, ω i j * yHat i j) - yBar) ^ 2 := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_assoc]; rw [← Finset.mul_sum, row_sq_decomp (ξ i) (Or.inr (hω_sum i)) (yHat i) yBar]

section TwoLevelMeasures

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace β]

/-- Nested two-stage mixture equals joint mixture (`\eqref{postpredBMA}`, `\eqref{postpredstack}`).
-/
theorem twoLevelPredictiveMixture_eq {ξ : I → ℝ} (hξ : IsProbDist ξ) {ω : I → J → ℝ}
    (hω : ∀ i, IsProbDist (ω i)) (κ : I × J → Measure β) :
    predictiveMixture hξ (fun i ↦ predictiveMixture (hω i) (fun j ↦ κ (i, j))) =
      predictiveMixture (isProbDist_prod_mul hξ hω) κ := by
  rw [predictiveMixture_eq_sum, predictiveMixture_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [predictiveMixture_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← ENNReal.ofReal_mul (hξ.nonneg i)]

/-- Three-term predictive variance decomposition for a nested two-level discrete mixture
(`\eqref{T1}`–`\eqref{T3}`, `\eqref{DraperOil}`): under outer weights `hξ : IsProbDist ξ`,
conditional inner weights `hω : ∀ i, IsProbDist (ω i)`, and `L²` probability kernels `κ`, the
mixture variance splits into expected within-model variance, expected within-scenario between-model
variance, and between-scenario variance. -/
theorem twoLevelPredVariance_sum {ξ : I → ℝ} (hξ : IsProbDist ξ) {ω : I → J → ℝ}
    (hω : ∀ i, IsProbDist (ω i)) (κ : I × J → Measure β) [∀ p, IsProbabilityMeasure (κ p)]
    {Y : β → ℝ} (hY : ∀ p, MemLp Y 2 (κ p)) :
    let yHat : I → J → ℝ := fun i j ↦ ∫ y, Y y ∂κ (i, j)
    let yBarI : I → ℝ := fun i ↦ ∑ j, ω i j * yHat i j
    let yBar : ℝ := ∑ i, ξ i * yBarI i
    Var[Y; predictiveMixture (isProbDist_prod_mul hξ hω) κ] =
      (∑ i, ξ i * ∑ j, ω i j * Var[Y; κ (i, j)]) +
        (∑ i, ξ i * ∑ j, ω i j * (yHat i j - yBarI i) ^ 2) + ∑ i, ξ i * (yBarI i - yBar) ^ 2 := by
  intro yHat yBarI yBar
  rw [stackingPredVariance_clause_ii (isProbDist_prod_mul hξ hω) κ hY, add_assoc]
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [mul_assoc]; rw [← Finset.mul_sum]
  · have hmean : (∑ u : I × J, (ξ u.1 * ω u.1 u.2) * ∫ y, Y y ∂κ u) = yBar := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    rw [hmean, twoLevelWeightedVar_eq ξ ω (fun i ↦ (hω i).sum_eq_one) yHat yBar]

/-- Two-level predictive variance for arbitrary `hw : IsProbDist w` on `I × J`. -/
theorem jointTwoLevelPredVariance_sum {w : I × J → ℝ} (hw : IsProbDist w) (κ : I × J → Measure β)
    [∀ p, IsProbabilityMeasure (κ p)] {Y : β → ℝ} (hY : ∀ p, MemLp Y 2 (κ p)) :
    let ξ : I → ℝ := marginalFstWeight w
    let ω : I → J → ℝ := condSndWeight w
    let yHat : I → J → ℝ := fun i j ↦ ∫ y, Y y ∂κ (i, j)
    let yBarI : I → ℝ := fun i ↦ ∑ j, ω i j * yHat i j
    let yBar : ℝ := ∑ p : I × J, w p * ∫ y, Y y ∂κ p
    Var[Y; predictiveMixture hw κ] =
      (∑ i, ξ i * ∑ j, ω i j * Var[Y; κ (i, j)]) +
        (∑ i, ξ i * ∑ j, ω i j * (yHat i j - yBarI i) ^ 2) + ∑ i, ξ i * (yBarI i - yBar) ^ 2 := by
  intro ξ ω yHat yBarI yBar
  rw [stackingPredVariance_clause_ii hw κ hY, add_assoc]
  have hmul : ∀ i j, w (i, j) = ξ i * ω i j :=
    fun i j ↦ (marginalFstWeight_mul_condSndWeight hw.nonneg i j).symm
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [hmul i, mul_assoc]; rw [← Finset.mul_sum]
  · change (∑ p : I × J, w p * ((∫ y, Y y ∂κ p) - yBar) ^ 2) = _
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : ξ i = 0 ∨ ∑ j, ω i j = 1 := (eq_or_ne (ξ i) 0).imp_right fun hne ↦ by
      simp_rw [ω, condSndWeight_def, ← Finset.sum_div]; exact div_self hne
    change (∑ j, w (i, j) * (yHat i j - yBar) ^ 2) = _
    simp_rw [hmul i, mul_assoc]; rw [← Finset.mul_sum, row_sq_decomp (ξ i) hr (yHat i) yBar]

end TwoLevelMeasures

end TwoLevelMixtures

/-! ### 5. Gaussian Predictive Mixtures (`\eqref{stackmix}`, `\eqref{normalpredictive}`) -/

section GaussianMixtures

variable {K : Type*} [Fintype K] [MeasurableSpace K]

/-- For independent `L²` random variables `f_hat` and `ε` under a probability measure `P` and any
constant `c : ℝ`, `Var[(c + ε) - f_hat; P] = Var[f_hat; P] + Var[ε; P]` (`siuro_article.tex` L1435,
L1457). -/
theorem signalPlusNoise_residual_variance {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (c : ℝ) {f_hat ε : Ω → ℝ}
    (hf : MemLp f_hat 2 P) (hε : MemLp ε 2 P) (hindep : f_hat ⟂ᵢ[P] ε) :
    Var[fun ω ↦ (c + ε ω) - f_hat ω; P] = Var[f_hat; P] + Var[ε; P] := by
  have hrew : (fun ω ↦ (c + ε ω) - f_hat ω) = fun ω ↦ ((-f_hat ω) + ε ω) + c := by ext ω; ring
  have hneg : MemLp (fun ω ↦ -f_hat ω) 2 P := hf.neg
  have hindep_neg : (fun ω ↦ -f_hat ω) ⟂ᵢ[P] ε := hindep.comp measurable_neg measurable_id
  rw [hrew, variance_add_const (X := fun ω ↦ -f_hat ω + ε ω)
    ((hneg.add hε).aestronglyMeasurable) c, hindep_neg.variance_fun_add hneg hε, variance_fun_neg]

/-- Gaussian predictive mixture `∑ k, w k • N(μ_hat k, v_hat k)` (`\eqref{stackmix}`). -/
def gaussianPredictiveMixture {w : K → ℝ} (hw : IsProbDist w) (μ_hat : K → ℝ)
    (v_hat : K → ℝ≥0) : Measure ℝ :=
  predictiveMixture hw (fun k ↦ gaussianReal (μ_hat k) (v_hat k))

/-- Unfolding formula for `gaussianPredictiveMixture`. -/
theorem gaussianPredictiveMixture_def {w : K → ℝ} (hw : IsProbDist w) (μ_hat : K → ℝ)
    (v_hat : K → ℝ≥0) : gaussianPredictiveMixture hw μ_hat v_hat =
      predictiveMixture hw (fun k ↦ gaussianReal (μ_hat k) (v_hat k)) := by rfl

/-- `gaussianPredictiveMixture hw μ_hat v_hat` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_gaussianPredictiveMixture [MeasurableSingletonClass K]
    {w : K → ℝ} (hw : IsProbDist w) (μ_hat : K → ℝ) (v_hat : K → ℝ≥0) :
    IsProbabilityMeasure (gaussianPredictiveMixture hw μ_hat v_hat) := by
  rw [gaussianPredictiveMixture_def]; infer_instance

/-- The identity random variable belongs to `L²` of `gaussianPredictiveMixture hw μ_hat v_hat`. -/
theorem memLp_id_gaussianPredictiveMixture [MeasurableSingletonClass K] {w : K → ℝ}
    (hw : IsProbDist w) (μ_hat : K → ℝ) (v_hat : K → ℝ≥0) :
    MemLp (fun y : ℝ ↦ y) 2 (gaussianPredictiveMixture hw μ_hat v_hat) :=
  memLp_predictiveMixture hw _ fun _ ↦ memLp_id_gaussianReal 2

/-- Mean of `gaussianPredictiveMixture hw μ_hat v_hat` equals `∑ k, w k * μ_hat k`. -/
@[simp]
theorem integral_gaussianPredictiveMixture [MeasurableSingletonClass K] {w : K → ℝ}
    (hw : IsProbDist w) (μ_hat : K → ℝ) (v_hat : K → ℝ≥0) :
    ∫ y, y ∂gaussianPredictiveMixture hw μ_hat v_hat = ∑ k, w k * μ_hat k := by
  have hint : ∀ k, Integrable (fun y : ℝ ↦ y) (gaussianReal (μ_hat k) (v_hat k)) :=
    fun _ ↦ (memLp_id_gaussianReal 2).integrable one_le_two
  rw [gaussianPredictiveMixture_def, integral_predictiveMixture hw _ hint]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_id_gaussianReal]

/-- Predictive variance of `gaussianPredictiveMixture hw μ_hat v_hat` equals the `w`-weighted mean
component variance `∑ k, w k * v_hat k` plus the `w`-weighted squared deviation of component means
`μ_hat k` (`\eqref{normalpredictive}`). -/
theorem variance_gaussianPredictiveMixture [MeasurableSingletonClass K] {w : K → ℝ}
    (hw : IsProbDist w) (μ_hat : K → ℝ) (v_hat : K → ℝ≥0) :
    Var[fun y ↦ y; gaussianPredictiveMixture hw μ_hat v_hat] =
      (∑ k, w k * (v_hat k : ℝ)) + ∑ k, w k * (μ_hat k - ∑ u, w u * μ_hat u) ^ 2 := by
  have hmem : ∀ k, MemLp (fun y : ℝ ↦ y) 2 (gaussianReal (μ_hat k) (v_hat k)) :=
    fun _ ↦ memLp_id_gaussianReal 2
  rw [gaussianPredictiveMixture_def, stackingPredVariance_clause_ii hw _ hmem]
  simp_rw [variance_fun_id_gaussianReal, integral_id_gaussianReal]

end GaussianMixtures

/-! ### 6. Discrete Vanishing Criteria and Model-List Variance Sensitivity -/

/-- Weighted sum of squared deviations vanishes iff `f = c` on all positive-weight points. -/
theorem sum_sq_sub_eq_zero_iff {V : Type*} [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (f : V → ℝ) (c : ℝ) : ∑ v, w v * (f v - c) ^ 2 = 0 ↔ ∀ v, 0 < w v → f v = c := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (hw v) (sq_nonneg _)]
  refine ⟨fun h v hv ↦ ?_, fun h v _ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h v (Finset.mem_univ v)) with hw0 | hsq
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rcases eq_or_lt_of_le (hw v) with hw0 | hvpos
    · simp [← hw0]
    · simp [h v hvpos]

/-- Discrete variance under `hw.toPMF.toMeasure` vanishes iff `f` is constant on `{w > 0}`. -/
theorem variance_toPMF_toMeasure_eq_zero_iff {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {w : V → ℝ} (hw : IsProbDist w) (f : V → ℝ) :
    Var[f; hw.toPMF.toMeasure] = 0 ↔ ∀ u v, 0 < w u → 0 < w v → f u = f v := by
  rw [variance_toPMF_toMeasure hw, sum_sq_sub_eq_zero_iff hw.nonneg]
  refine ⟨fun h u v hu hv ↦ (h u hu).trans (h v hv).symm, fun h v hv ↦ ?_⟩
  have hterm : ∀ u : V, w u * f u = w u * f v := fun u ↦ by
    rcases eq_or_lt_of_le (hw.nonneg u) with hu0 | hupos
    · simp [← hu0]
    · rw [h u v hupos hv]
  simp_rw [hterm, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- Model-list sensitivity `Var(Y | D_n)(M) ≠ Var(Y | D_n)(M')` (`siuro_article.tex` L213, L549). -/
theorem exists_different_modelList_variance :
    ∃ (μ_hat : Fin 2 → ℝ) (v_hat : Fin 2 → ℝ≥0) (w₁ w₂ : Fin 2 → ℝ)
      (hw₁ : IsProbDist w₁) (hw₂ : IsProbDist w₂), (∀ k, v_hat k ≠ 0) ∧
        Var[fun y ↦ y; gaussianPredictiveMixture hw₁ μ_hat v_hat] ≠
          Var[fun y ↦ y; gaussianPredictiveMixture hw₂ μ_hat v_hat] := by
  refine ⟨![0, 2], fun _ ↦ 1, binaryPrior 1, binaryPrior (1 / 2),
    isProbDist_binaryPrior zero_le_one le_rfl,
    isProbDist_binaryPrior (by norm_num) (by norm_num), fun _ ↦ one_ne_zero, ?_⟩
  rw [variance_gaussianPredictiveMixture, variance_gaussianPredictiveMixture]
  simp [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]; norm_num

end

end Papers.arxiv_2209_00636

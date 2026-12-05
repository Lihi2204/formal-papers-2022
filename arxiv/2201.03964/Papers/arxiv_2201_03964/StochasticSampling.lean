module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Kangzhi Wang, Tingting Fan, "A
   stochastic gradient descent approach with partitioned-truncated singular value decomposition
   for large-scale inverse problems of magnetic modulus data", arXiv:2201.03964,
   https://arxiv.org/abs/2201.03964, DOI: https://doi.org/10.1088/1361-6420/ac6a03. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Papers.arxiv_2201_03964.VariationalSGD

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mini-Batch Sampling Strategies, Reshuffled Epoch Partitions, and Variance Reduction

Stochastic sampling theory for mini-batch stochastic gradient descent (SGD) over discrete sensor
arrays `{r₁, …, r_M}`:

1. **With-replacement uniform sampling (`withReplacementBatchAvg`)**: unbiasedness for both scalar
   empirical misfit (`withReplacement_expectation_eq_empiricalMisfit`) and vector-valued gradients
   (`withReplacement_expectation_vector_eq`), exact inverse-batch-size variance scaling
   (`withReplacement_variance_eq`), and concrete planar disproof of claiming equality with the
   continuous surface expectation (`planarSurfaceMisfit_ne_empiricalMisfit`,
   `not_withReplacement_expectation_eq_continuousSurfaceMisfit`).
2. **Without-replacement uniform sampling and strict variance reduction**: finite-population
   unbiasedness (`withoutReplacement_expectation_eq`), exact variance with finite-population
   correction `(M - b) / ((M - 1) * b)` (`withoutReplacement_variance_eq`), and strict variance
   reduction over with-replacement sampling whenever `1 < b < M` and dispersion is positive
   (`withoutReplacement_variance_lt_withReplacement`).
3. **Random-reshuffling epoch partitions (`epochBatch`)**: contiguous shuffled batch partitions
   when `M = n * b` (`epochBatch_card`, `epochBatch_disjoint`, `biUnion_epochBatch_eq_univ`),
   deterministic epoch sum and mean recovery (`sum_epochBatch_eq`,
   `avg_epochBatch_miniBatchAvg_eq`), and disproof of unconditional partitionability when `b ∤ M`
   (`not_exists_equalBatchPartition_five_two`).

## Main declarations

* `withReplacementBatchAvg`, `planarSurfaceMisfit_ne_empiricalMisfit`,
  `not_withReplacement_expectation_eq_continuousSurfaceMisfit`,
  `withReplacement_expectation_vector_eq`, `withReplacement_expectation_eq_empiricalMisfit`,
  `withReplacement_variance_eq`.
* `withoutReplacement_expectation_eq`, `withoutReplacement_variance_eq`,
  `withoutReplacement_variance_lt_withReplacement`.
* `epochBatch`, `epochBatch_card`, `epochBatch_disjoint`, `biUnion_epochBatch_eq_univ`,
  `sum_epochBatch_eq`, `avg_epochBatch_miniBatchAvg_eq`,
  `not_exists_equalBatchPartition_five_two`.

## Source correspondence

* Sampling strategies and Algorithm 1 (`paper.tex`,
  lines 189–207): `withReplacementBatchAvg`, `planarSurfaceMisfit_ne_empiricalMisfit`,
  `not_withReplacement_expectation_eq_continuousSurfaceMisfit`,
  `withReplacement_expectation_vector_eq`, `withReplacement_expectation_eq_empiricalMisfit`,
  `withReplacement_variance_eq`, `withoutReplacement_expectation_eq`,
  `withoutReplacement_variance_eq`, `withoutReplacement_variance_lt_withReplacement`, `epochBatch`,
  `epochBatch_card`, `epochBatch_disjoint`, `biUnion_epochBatch_eq_univ`, `sum_epochBatch_eq`,
  `avg_epochBatch_miniBatchAvg_eq`, `not_exists_equalBatchPartition_five_two`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_03964

/-! ### Empirical discretization witness and uniform with-replacement sampling -/

/-- Mini-batch average `(b : ℝ)⁻¹ • ∑ j : Fin b, v (idx j)` over an ordered `b`-tuple `idx` of
indices drawn with replacement from `Fin M`. -/
noncomputable def withReplacementBatchAvg {M b : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin M → E) (idx : Fin b → Fin M) : E :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, v (idx j)

lemma withReplacementBatchAvg_def {M b : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin M → E) (idx : Fin b → Fin M) :
    withReplacementBatchAvg v idx = (b : ℝ)⁻¹ • ∑ j : Fin b, v (idx j) := rfl

/-- Concrete planar unit-square witness (`Γ = [0, 1] × [0, 1] × {1}`, `μ Γ = 1`,
`r₀ = (0, 0, 1) ∈ Γ`, `d = 0`, `dStar r = r 0`) where `surfaceMisfit μ Γ d dStar = 1 / 6` while
`empiricalMisfit` and single-draw `withReplacementBatchAvg` equal `0`. -/
theorem planarSurfaceMisfit_ne_empiricalMisfit :
    let embed : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun y ↦ WithLp.toLp 2 ![y 0, y 1, 1]
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := (volume : Measure (Fin 2 → ℝ)).map embed
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) :=
      {r | r 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r 2 = 1}
    let r₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let d : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let dStar : EuclideanSpace ℝ (Fin 3) → ℝ := fun r ↦ r 0
    let fVal : Fin 1 → ℝ := fun _ ↦ pointwiseMisfit (d r₀) (dStar r₀)
    μ Γ = 1 ∧ r₀ ∈ Γ ∧ surfaceMisfit μ Γ d dStar = 1 / 6 ∧ empiricalMisfit fVal = 0 ∧
      ((1 ^ 1 : ℕ) : ℝ)⁻¹ * ∑ idx : Fin 1 → Fin 1, withReplacementBatchAvg fVal idx = 0 := by
  intro embed μ Γ r₀ d dStar fVal
  have hembed_cont : Continuous embed := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop
  have hΓ_meas : MeasurableSet Γ :=
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
          continuous_const))).measurableSet
  have hpre : embed ⁻¹' Γ = Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext y
    simp only [Γ, embed, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two, Pi.zero_apply, Pi.one_apply]
    change (y 0 ∈ Set.Icc 0 1 ∧ y 1 ∈ Set.Icc 0 1 ∧ (1 : ℝ) = 1) ↔ _
    simp only [Set.mem_Icc, and_true]; tauto
  have hμΓ : μ Γ = 1 := by
    rw [Measure.map_apply hembed_cont.measurable hΓ_meas, hpre, Real.volume_Icc_pi]; simp
  have hr₀ : r₀ ∈ Γ := by
    change (0 : ℝ) ∈ Set.Icc 0 1 ∧ (0 : ℝ) ∈ Set.Icc 0 1 ∧ (1 : ℝ) = 1; simp
  have hsurf : surfaceMisfit μ Γ d dStar = 1 / 6 := by
    have hf_cont :
        Continuous (fun r : EuclideanSpace ℝ (Fin 3) ↦ pointwiseMisfit (d r) (dStar r)) := by
      rw [funext fun r ↦ pointwiseMisfit_def (d r) (dStar r)]
      change Continuous (fun r : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2) * (0 - r 0) ^ 2); fun_prop
    rw [surfaceMisfit_def, hμΓ, ENNReal.toReal_one, inv_one, one_mul,
      setIntegral_map hΓ_meas hf_cont.aestronglyMeasurable hembed_cont.aemeasurable, hpre]
    have hmp := volume_preserving_finTwoArrow ℝ
    let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hIcc2 :
        e2 ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : Fin 2 → ℝ) 1 := by
      ext y
      simp only [e2, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
        Pi.zero_apply, Pi.one_apply, MeasurableEquiv.finTwoArrow_apply]
      tauto
    have hfun : (fun y : Fin 2 → ℝ ↦ pointwiseMisfit (d (embed y)) (dStar (embed y))) =
        fun y ↦ ((1 / 2) * (e2 y).1 ^ 2) * (1 : ℝ) := by
      ext y; rw [pointwiseMisfit_def]
      change (1 / 2) * (0 - y 0) ^ 2 = (1 / 2) * (y 0) ^ 2 * 1; ring
    rw [hfun, ← hIcc2,
      hmp.setIntegral_preimage_emb e2.measurableEmbedding
        (fun p : ℝ × ℝ ↦ ((1 / 2) * p.1 ^ 2) * (1 : ℝ)),
      Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul (fun x : ℝ ↦ (1 / 2) * x ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
        (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
    have hint1 : ∫ x in Set.Icc (0 : ℝ) 1, (1 / 2) * x ^ 2 = 1 / 6 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    rw [hint1, show ∫ _y in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 by simp, mul_one]
  have hfVal_zero : fVal = fun _ ↦ 0 := by ext _; simp [fVal, d, dStar, r₀]
  exact ⟨hμΓ, hr₀, hsurf, by simp [hfVal_zero, empiricalMisfit_eq_sum],
    by simp [hfVal_zero, withReplacementBatchAvg_def]⟩

/-- Uniform with-replacement mini-batch sampling from a fixed finite sensor set
`{r_1, …, r_M} ⊆ Γ` (`0 < M`, `0 < b`, `0 < μ Γ < ⊤`) does not in general equal the continuous
surface expectation `surfaceMisfit μ Γ d dStar`. -/
theorem not_withReplacement_expectation_eq_continuousSurfaceMisfit :
    ¬ ∀ (μ : Measure (EuclideanSpace ℝ (Fin 3))) (Γ : Set (EuclideanSpace ℝ (Fin 3)))
        (M b : ℕ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
        (d dStar : EuclideanSpace ℝ (Fin 3) → ℝ),
        μ Γ ≠ 0 → μ Γ ≠ ⊤ → 0 < M → 0 < b → (∀ i, sensor i ∈ Γ) →
        ((M ^ b : ℕ) : ℝ)⁻¹ *
            ∑ idx : Fin b → Fin M,
              withReplacementBatchAvg
                (fun i ↦ pointwiseMisfit (d (sensor i)) (dStar (sensor i))) idx =
          surfaceMisfit μ Γ d dStar := by
  intro hall
  obtain ⟨hμΓ, hr₀, hsurf, -, hexp⟩ := planarSurfaceMisfit_ne_empiricalMisfit
  have h := hall
    ((volume : Measure (Fin 2 → ℝ)).map (fun y ↦ WithLp.toLp 2 ![y 0, y 1, 1]))
    {r | r 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r 2 = 1}
    1 1 (fun _ ↦ WithLp.toLp 2 ![0, 0, 1]) (fun _ ↦ 0) (fun r ↦ r 0)
    (by rw [hμΓ]; exact one_ne_zero) (by rw [hμΓ]; exact ENNReal.one_ne_top)
    Nat.one_pos Nat.one_pos (fun _ ↦ hr₀)
  rw [hexp, hsurf] at h; norm_num at h

private lemma card_compl_singleton_pi {M b : ℕ} (j : Fin b) :
    Fintype.card ({k : Fin b // k ≠ j} → Fin M) = M ^ (b - 1) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  congr 1
  have hcard := Fintype.card_subtype_compl (fun k : Fin b ↦ k = j)
  simp [Fintype.card_fin] at hcard ⊢

private lemma sum_withReplacement_coord {M b : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin M → E) (j : Fin b) :
    ∑ idx : Fin b → Fin M, v (idx j) = (M ^ (b - 1) : ℝ) • ∑ i : Fin M, v i := by
  rw [← (Equiv.funSplitAt j (Fin M)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.funSplitAt_symm_apply, dite_true, Finset.sum_const, Finset.card_univ,
    card_compl_singleton_pi j, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_sum]

/-- For `0 < M`, `0 < b`, and `v : Fin M → E`, averaging `withReplacementBatchAvg v idx` uniformly
over `Fin b → Fin M` recovers `miniBatchAvg v Finset.univ`. -/
theorem withReplacement_expectation_vector_eq {M b : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (hM : 0 < M) (hb : 0 < b) (v : Fin M → E) :
    ((M ^ b : ℕ) : ℝ)⁻¹ • ∑ idx : Fin b → Fin M, withReplacementBatchAvg v idx =
      ProbabilityTheory.miniBatchAvg v Finset.univ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hpow : (M ^ b : ℝ) = (M : ℝ) * (M : ℝ) ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  simp only [withReplacementBatchAvg_def, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [sum_withReplacement_coord v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ProbabilityTheory.miniBatchAvg_def, smul_smul, Nat.cast_pow]
  congr 1; rw [hpow]; field_simp [hM_ne, hb_ne]

/-- For `0 < M` and `0 < b`, the uniform expectation of `withReplacementBatchAvg fVal` over
`Fin b → Fin M` equals `empiricalMisfit fVal`. -/
theorem withReplacement_expectation_eq_empiricalMisfit {M b : ℕ} (hM : 0 < M) (hb : 0 < b)
    (fVal : Fin M → ℝ) :
    ((M ^ b : ℕ) : ℝ)⁻¹ * ∑ idx : Fin b → Fin M, withReplacementBatchAvg fVal idx =
      empiricalMisfit fVal :=
  (withReplacement_expectation_vector_eq hM hb fVal).trans (empiricalMisfit_def fVal).symm

/-- Exact variance of uniform with-replacement mini-batch sampling: for `0 < M`, `0 < b`, and
`v : Fin M → E` in a real inner product space, the uniform mean squared error of
`withReplacementBatchAvg v` equals `(b : ℝ)⁻¹ * ((M : ℝ)⁻¹ * ∑ i, ‖v i - empiricalAvg‖ ^ 2)`. -/
theorem withReplacement_variance_eq {M b : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hM : 0 < M) (hb : 0 < b) (v : Fin M → E) :
    ((M ^ b : ℕ) : ℝ)⁻¹ *
        ∑ idx : Fin b → Fin M,
          ‖withReplacementBatchAvg v idx - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2 =
      (b : ℝ)⁻¹ *
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2) := by
  let u : Fin M → E := fun i ↦ v i - ProbabilityTheory.miniBatchAvg v Finset.univ
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hu_zero : ∑ i : Fin M, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ProbabilityTheory.miniBatchAvg_def, smul_smul,
      mul_inv_cancel₀ hM_ne, one_smul, sub_self]
  have hdiff : ∀ idx : Fin b → Fin M,
      ‖withReplacementBatchAvg v idx - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin b, u (idx j)‖ ^ 2 := fun idx ↦ by
    have h1 : withReplacementBatchAvg v idx - ProbabilityTheory.miniBatchAvg v Finset.univ =
        (b : ℝ)⁻¹ • ∑ j : Fin b, u (idx j) := by
      simp only [u, withReplacementBatchAvg_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hb_ne, one_smul]
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hexp_norm : ∀ idx : Fin b → Fin M,
      ‖∑ j : Fin b, u (idx j)‖ ^ 2 = ∑ j₁ : Fin b, ∑ j₂ : Fin b, ⟪u (idx j₁), u (idx j₂)⟫ := by
    intro idx
    rw [← real_inner_self_eq_norm_sq (∑ j : Fin b, u (idx j)), sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ inner_sum _ _ _
  have hpair : ∀ j₁ j₂ : Fin b,
      (∑ idx : Fin b → Fin M, ⟪u (idx j₁), u (idx j₂)⟫) =
        if j₁ = j₂ then (M ^ (b - 1) : ℝ) * ∑ i : Fin M, ‖u i‖ ^ 2 else 0 := by
    intro j₁ j₂
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      simpa only [smul_eq_mul] using sum_withReplacement_coord (fun i ↦ ‖u i‖ ^ 2) j₁
    · simp only [hjeq, ↓reduceIte]
      rw [← (Equiv.funSplitAt j₁ (Fin M)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_eq_zero fun rest _ ↦ ?_
      have hne' : j₂ ≠ j₁ := Ne.symm hjeq
      have hval : ∀ i₁ : Fin M,
          ⟪u ((Equiv.funSplitAt j₁ (Fin M)).symm (i₁, rest) j₁),
            u ((Equiv.funSplitAt j₁ (Fin M)).symm (i₁, rest) j₂)⟫ =
            ⟪u i₁, u (rest ⟨j₂, hne'⟩)⟫ := fun i₁ ↦ by simp [Equiv.funSplitAt_symm_apply, hne']
      simp only [hval, ← sum_inner, hu_zero, inner_zero_left]
  have hsum_norm : ∑ idx : Fin b → Fin M, ‖∑ j : Fin b, u (idx j)‖ ^ 2 =
      (b : ℝ) * (M ^ (b - 1) : ℝ) * ∑ i : Fin M, ‖u i‖ ^ 2 := by
    simp only [hexp_norm]
    rw [Finset.sum_comm]
    have h1 : ∀ j₁ : Fin b, (∑ x : Fin b → Fin M, ∑ j₂ : Fin b, ⟪u (x j₁), u (x j₂)⟫) =
        (M ^ (b - 1) : ℝ) * ∑ i : Fin M, ‖u i‖ ^ 2 := fun j₁ ↦ by
      rw [Finset.sum_comm]; simp [hpair j₁]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpow : (M ^ b : ℝ) = (M : ℝ) * (M : ℝ) ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
  simp only [hdiff, ← Finset.mul_sum, hsum_norm, Nat.cast_pow]
  dsimp only [u]; rw [hpow]; field_simp [hM_ne, hb_ne]

/-! ### Without-replacement uniform mini-batching and strict variance reduction -/

/-- Unbiasedness of uniform without-replacement mini-batch gradient sampling over `b`-element
subsets `(Finset.univ : Finset (Fin M)).powersetCard b` (`1 ≤ b ≤ M`). -/
theorem withoutReplacement_expectation_eq {M b : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hb1 : 1 ≤ b) (hbM : b ≤ M) (gVal : Fin M → E) :
    (Nat.choose M b : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset (Fin M)).powersetCard b, miniBatchGradient gVal B =
      empiricalGradient gVal := by
  simpa [miniBatchGradient_def, empiricalGradient_def] using
    ProbabilityTheory.miniBatchAvg_powersetCard_eq hb1 (S := (Finset.univ : Finset (Fin M)))
      (by simpa using hbM) gVal

/-- Exact variance of uniform without-replacement mini-batch sampling over `Fin M` (`1 ≤ b ≤ M`,
`2 ≤ M`), exhibiting the finite-population correction factor `(M - b) / ((M - 1) * b)`. -/
theorem withoutReplacement_variance_eq {M b : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hb1 : 1 ≤ b) (hbM : b ≤ M) (hM2 : 2 ≤ M) (v : Fin M → E) :
    (Nat.choose M b : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin M)).powersetCard b,
          ‖ProbabilityTheory.miniBatchAvg v B -
            ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2 =
      ((M - b : ℝ) / ((M - 1 : ℝ) * b)) *
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ‖v i - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2) := by
  simpa using ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    hb1 (S := (Finset.univ : Finset (Fin M))) (by simpa using hbM) (by simpa using hM2) v

/-- Whenever `1 < b`, `b < M`, and sample dispersion is positive, uniform without-replacement
mini-batching achieves strictly smaller variance than uniform with-replacement mini-batching. -/
theorem withoutReplacement_variance_lt_withReplacement {M b : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hb : 1 < b) (hbM : b < M) {v : Fin M → E}
    (hvar : 0 < ∑ i : Fin M, ‖v i - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2) :
    (Nat.choose M b : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin M)).powersetCard b,
          ‖ProbabilityTheory.miniBatchAvg v B -
            ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2 <
      ((M ^ b : ℕ) : ℝ)⁻¹ *
        ∑ idx : Fin b → Fin M,
          ‖withReplacementBatchAvg v idx - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2 := by
  have hM_pos : 0 < M := by omega
  rw [withoutReplacement_variance_eq (by omega) (by omega) (by omega) v,
    withReplacement_variance_eq hM_pos (by omega) v]
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hMR : (b : ℝ) < (M : ℝ) := by exact_mod_cast hbM
  have hM1_pos : 0 < (M - 1 : ℝ) := by linarith
  have hbR_pos : 0 < (b : ℝ) := by linarith
  have hfpc_lt : (M - b : ℝ) / ((M - 1 : ℝ) * b) < (b : ℝ)⁻¹ := by
    rw [div_lt_iff₀ (mul_pos hM1_pos hbR_pos), inv_mul_eq_div, mul_div_cancel_right₀ _ hbR_pos.ne']
    linarith
  exact mul_lt_mul_of_pos_right hfpc_lt (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM_pos)) hvar)

/-! ### Random-reshuffling epoch partition and non-divisibility counterexample -/

/-- The `k`-th contiguous shuffled mini-batch `{σ(k * b + j) | j ∈ Fin b}` when `M = n * b` and
`σ : Equiv.Perm (Fin M)` is the epoch permutation. -/
def epochBatch {M b n : ℕ} (hM : M = n * b) (σ : Equiv.Perm (Fin M)) (k : Fin n) :
    Finset (Fin M) :=
  Finset.univ.map
    ⟨fun j : Fin b ↦ σ (Fin.cast hM.symm ⟨k.1 * b + j.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
          (Nat.succ_mul k.1 b ▸ Nat.mul_le_mul_right b k.2)⟩),
      fun j₁ j₂ h ↦ by
        have h1 := σ.injective h; simp only [Fin.ext_iff, Fin.val_cast] at h1
        exact Fin.ext (by omega)⟩

lemma epochBatch_def {M b n : ℕ} (hM : M = n * b) (σ : Equiv.Perm (Fin M)) (k : Fin n) :
    epochBatch hM σ k =
      Finset.univ.map
        ⟨fun j : Fin b ↦ σ (Fin.cast hM.symm ⟨k.1 * b + j.1,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
              (Nat.succ_mul k.1 b ▸ Nat.mul_le_mul_right b k.2)⟩),
          fun j₁ j₂ h ↦ by
            have h1 := σ.injective h; simp only [Fin.ext_iff, Fin.val_cast] at h1
            exact Fin.ext (by omega)⟩ := rfl

/-- Every reshuffled epoch batch `epochBatch hM σ k` has cardinality `b`. -/
@[simp, grind =] theorem epochBatch_card {M b n : ℕ} (hM : M = n * b) (σ : Equiv.Perm (Fin M))
    (k : Fin n) : #(epochBatch hM σ k) = b := by simp [epochBatch_def]

/-- Distinct epoch batches `epochBatch hM σ k₁` and `epochBatch hM σ k₂` (`k₁ ≠ k₂`) are
disjoint. -/
theorem epochBatch_disjoint {M b n : ℕ} (hM : M = n * b) (σ : Equiv.Perm (Fin M))
    {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) :
    Disjoint (epochBatch hM σ k₁) (epochBatch hM σ k₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [epochBatch_def, Finset.mem_map] at hi₁ hi₂
  rcases hi₁ with ⟨j₁, -, rfl⟩
  rcases hi₂ with ⟨j₂, -, hEq⟩
  have h1 := σ.injective hEq
  simp only [Fin.ext_iff, Fin.val_cast] at h1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
  · nlinarith [j₁.2, j₂.2, Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)]
  · nlinarith [j₁.2, j₂.2, Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)]

/-- Across an epoch, the union of `epochBatch hM σ k` over `k : Fin n` exhausts `Fin M`. -/
theorem biUnion_epochBatch_eq_univ {M b n : ℕ} (hM : M = n * b) (σ : Equiv.Perm (Fin M)) :
    (Finset.univ : Finset (Fin n)).biUnion (epochBatch hM σ) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  let m : Fin (n * b) := Fin.cast hM (σ.symm i)
  have hnb_pos : 0 < n * b := lt_of_le_of_lt (Nat.zero_le _) m.2
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by simp [hb0] at hnb_pos
  let k : Fin n := ⟨m.1 / b, (Nat.div_lt_iff_lt_mul hb_pos).mpr m.2⟩
  let j : Fin b := ⟨m.1 % b, Nat.mod_lt m.1 hb_pos⟩
  refine ⟨k, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, ?_⟩⟩
  have hcast : Fin.cast hM.symm ⟨k.1 * b + j.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
        (Nat.succ_mul k.1 b ▸ Nat.mul_le_mul_right b k.2)⟩ = σ.symm i := by
    ext; simp only [Fin.val_cast, k, j, m]; exact Nat.div_add_mod' (σ.symm i).1 b
  exact (congrArg σ hcast).trans (Equiv.apply_symm_apply σ i)

/-- Deterministic epoch sum identity: summing `v` across all `n` reshuffled mini-batches
`epochBatch hM σ k` recovers `∑ i : Fin M, v i`. -/
theorem sum_epochBatch_eq {M b n : ℕ} {E : Type*} [AddCommMonoid E] (hM : M = n * b)
    (σ : Equiv.Perm (Fin M)) (v : Fin M → E) :
    ∑ k : Fin n, ∑ i ∈ epochBatch hM σ k, v i = ∑ i : Fin M, v i := by
  rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ epochBatch_disjoint hM σ hne),
    biUnion_epochBatch_eq_univ]

/-- Deterministic epoch-mean identity: averaging `miniBatchAvg v (epochBatch hM σ k)` across
`k : Fin n` recovers `miniBatchAvg v Finset.univ` for every permutation `σ`. -/
theorem avg_epochBatch_miniBatchAvg_eq {M b n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hM : M = n * b) (σ : Equiv.Perm (Fin M)) (v : Fin M → E) :
    ProbabilityTheory.miniBatchAvg
        (fun k : Fin n ↦ ProbabilityTheory.miniBatchAvg v (epochBatch hM σ k)) Finset.univ =
      ProbabilityTheory.miniBatchAvg v Finset.univ := by
  simp only [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin,
    epochBatch_card, ← Finset.smul_sum, sum_epochBatch_eq hM σ v, smul_smul]
  rw [← mul_inv, ← Nat.cast_mul, ← hM]

/-- For `M = 5` and batch size `b = 2` (`¬ 2 ∣ 5`), there does not exist any partition of `Fin 5`
into pairwise disjoint `2`-element subsets. -/
theorem not_exists_equalBatchPartition_five_two :
    ¬ ∃ (n : ℕ) (S : Fin n → Finset (Fin 5)),
      (∀ k, #(S k) = 2) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) ∧
      Finset.univ.biUnion S = Finset.univ := by
  rintro ⟨n, S, hcard, hdisj, hunion⟩
  have h5 : 5 = n * 2 := by
    calc 5 = #(Finset.univ : Finset (Fin 5)) := by simp
      _ = #(Finset.univ.biUnion S) := by rw [hunion]
      _ = ∑ k : Fin n, #(S k) := Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne
      _ = ∑ _k : Fin n, 2 := Finset.sum_congr rfl fun k _ ↦ hcard k
      _ = n * 2 := by simp
  omega

end Papers.arxiv_2201_03964

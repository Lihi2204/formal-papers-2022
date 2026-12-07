/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.KatsubeAndContinuity

/-!
# Universal Sampling Lower Bounds (Theorem 1, Proposition 2, Theorem 3)

This module proves the general sampling lower bounds of Takagi–Tajima–Gu (arXiv:2208.09178):

* **Eq. (364)** (`traceDistance_distortedState_ge_of_achievesAccuracy` and
  `traceDistance_distortedState_ge_of_strictAccuracy`): trace-distance lower bound
  `D_tr(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(σ)) ≥ 1 - 2ε` for distinguishable states.
* **Theorem 1** (`thm:sampling bound`, `main.tex:374–375`): fidelity and relative-entropy sampling
  lower bounds `sampling_bound_fidelity` and `sampling_bound_relEntropy` (plus division-free and
  strict-accuracy variants).
* **Proposition 2** (`pro:sample lower bound contraction`, `main.tex:402`): explicit accuracy lower
  bound in terms of `η^{𝔼,𝕆}` (`sampling_bound_contraction`).
* **Theorem 3** (`thm:sample bound standard deviation`, `main.tex:432`): bias/standard-deviation
  sampling lower bound (`sampling_bound_stdDev`, via `main.tex:698, 711`).
* Compiling boundary counterexamples for the equality cases `D_𝕆(ρ, σ) = 2δ`, `D_𝕆(ρ, σ) = 2 b_max`,
  and omitted domain/contraction hypotheses in Proposition 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open Matrix Cslib.Quantum Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Classical Data Processing for `TrailingProcess` and Eq. (364) -/

/-- Classical total variation distance over any finite Borel partition `B : Fin k → Set ℝ` is
bounded above by the quantum trace distance of the input states:
`(1/2) ∑_j |P_τ₁(B_j) - P_τ₂(B_j)| ≤ D_tr(τ₁, τ₂)`. -/
theorem trailingProcess_tv_le_traceDistance {N k : ℕ} (P : TrailingProcess ι N)
    (B : Fin k → Set ℝ) (hmeas : ∀ j, MeasurableSet (B j))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (huniv : (⋃ j, B j) = Set.univ)
    {τ₁ τ₂ : Matrix (Fin N → ι) (Fin N → ι) ℂ}
    (hτ₁ : τ₁.PosSemidef) (hτ₂ : τ₂.PosSemidef) :
    (1 / 2 : ℝ) * ∑ j : Fin k, |(P.probMeasure τ₁).real (B j) - (P.probMeasure τ₂).real (B j)| ≤
      traceDistance τ₁ τ₂ := by
  have h := (P.toFinitePOVM B hmeas hdisj huniv).half_sum_abs_densityProb_sub_le_traceDistance τ₁ τ₂
  have h1 : ∀ j, (P.toFinitePOVM B hmeas hdisj huniv).densityProb τ₁ j =
      (P.probMeasure τ₁).real (B j) := fun j => by
    rw [P.probMeasure_real hτ₁ (hmeas j)]
    exact P.densityProb_toFinitePOVM B hmeas hdisj huniv τ₁ j
  have h2 : ∀ j, (P.toFinitePOVM B hmeas hdisj huniv).densityProb τ₂ j =
      (P.probMeasure τ₂).real (B j) := fun j => by
    rw [P.probMeasure_real hτ₂ (hmeas j)]
    exact P.densityProb_toFinitePOVM B hmeas hdisj huniv τ₂ j
  simpa [h1, h2] using h

/-- **Eq. (364)** (strict separation `|Tr(A(ρ - σ))| > 2δ`): for a single observable `A`, if a QEM
strategy achieves `(δ, ε)`-accuracy on `{ρ, σ}` and `|Tr(A ρ) - Tr(A σ)| > 2δ`, then
`D_tr(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(σ)) ≥ 1 - 2ε`. -/
theorem traceDistance_distortedState_ge_of_expVal_gt {N : ℕ}
    (S : QEMStrategy ι N) {ρ σ A : Matrix ι ι ℂ} {δ ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (haccρ : (S.process A).probWithin (S.distortedState ρ) (expVal A ρ) δ ≥ 1 - ε)
    (haccσ : (S.process A).probWithin (S.distortedState σ) (expVal A σ) δ ≥ 1 - ε)
    (hsep : 2 * δ < |expVal A ρ - expVal A σ|) :
    1 - 2 * ε ≤ traceDistance (S.distortedState ρ) (S.distortedState σ) := by
  let P := S.process A
  let τ₁ := S.distortedState ρ
  let τ₂ := S.distortedState σ
  have hτ₁ : IsDensityMatrix τ₁ := S.isDensityMatrix_distortedState hρ
  have hτ₂ : IsDensityMatrix τ₂ := S.isDensityMatrix_distortedState hσ
  let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ₁) :=
    P.isProbabilityMeasure_probMeasure hτ₁
  let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ₂) :=
    P.isProbabilityMeasure_probMeasure hτ₂
  let S₁ : Set ℝ := {a : ℝ | |expVal A ρ - a| ≤ δ}
  let S₂ : Set ℝ := {a : ℝ | |expVal A σ - a| ≤ δ}
  let S₃ : Set ℝ := (S₁ ∪ S₂)ᶜ
  have hS1_meas : MeasurableSet S₁ :=
    (continuous_const.sub continuous_id).abs.measurable measurableSet_Iic
  have hS2_meas : MeasurableSet S₂ :=
    (continuous_const.sub continuous_id).abs.measurable measurableSet_Iic
  have hS3_meas : MeasurableSet S₃ := (hS1_meas.union hS2_meas).compl
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    have htri : |expVal A ρ - expVal A σ| ≤ |expVal A ρ - a| + |expVal A σ - a| := by
      have : expVal A ρ - expVal A σ = (expVal A ρ - a) - (expVal A σ - a) := by ring
      rw [this]; exact abs_sub _ _
    linarith [Set.mem_ofPred_eq.mp ha₁, Set.mem_ofPred_eq.mp ha₂]
  let B : Fin 3 → Set ℝ := ![S₁, S₂, S₃]
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j => by
    fin_cases j <;> simpa [B] using ‹_›
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [Function.onFun, B]
    · exact absurd rfl hij
    · exact hdisj12
    · exact disjoint_compl_right.mono_left Set.subset_union_left
    · exact hdisj12.symm
    · exact absurd rfl hij
    · exact disjoint_compl_right.mono_left Set.subset_union_right
    · exact disjoint_compl_left.mono_right Set.subset_union_left
    · exact disjoint_compl_left.mono_right Set.subset_union_right
    · exact absurd rfl hij
  have hB_univ : (⋃ j : Fin 3, B j) = Set.univ := by
    ext a; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h1 : a ∈ S₁
    · exact ⟨0, h1⟩
    · by_cases h2 : a ∈ S₂
      · exact ⟨1, h2⟩
      · exact ⟨2, by simp [B, S₃, h1, h2]⟩
  have hp1_S1 : 1 - ε ≤ (P.probMeasure τ₁).real S₁ := by
    rwa [← P.probWithin_eq_probMeasure_real hτ₁.posSemidef]
  have hp2_S2 : 1 - ε ≤ (P.probMeasure τ₂).real S₂ := by
    rwa [← P.probWithin_eq_probMeasure_real hτ₂.posSemidef]
  have hp1_union : (P.probMeasure τ₁).real S₁ + (P.probMeasure τ₁).real S₂ ≤ 1 := by
    rw [← MeasureTheory.measureReal_union hdisj12 hS2_meas]
    simp
  have hp2_union : (P.probMeasure τ₂).real S₁ + (P.probMeasure τ₂).real S₂ ≤ 1 := by
    rw [← MeasureTheory.measureReal_union hdisj12 hS2_meas]
    simp
  have htv_ge : 1 - 2 * ε ≤ (1 / 2 : ℝ) *
      ∑ j : Fin 3, |(P.probMeasure τ₁).real (B j) - (P.probMeasure τ₂).real (B j)| := by
    rw [Fin.sum_univ_three]
    have h0 : (P.probMeasure τ₁).real S₁ - (P.probMeasure τ₂).real S₁ ≤
        |(P.probMeasure τ₁).real (B 0) - (P.probMeasure τ₂).real (B 0)| := by
      simpa [B] using le_abs_self ((P.probMeasure τ₁).real S₁ - (P.probMeasure τ₂).real S₁)
    have h1 : (P.probMeasure τ₂).real S₂ - (P.probMeasure τ₁).real S₂ ≤
        |(P.probMeasure τ₁).real (B 1) - (P.probMeasure τ₂).real (B 1)| := by
      simpa [B, abs_sub_comm] using
        le_abs_self ((P.probMeasure τ₂).real S₂ - (P.probMeasure τ₁).real S₂)
    have h2 : 0 ≤ |(P.probMeasure τ₁).real (B 2) - (P.probMeasure τ₂).real (B 2)| := abs_nonneg _
    linarith
  exact htv_ge.trans (trailingProcess_tv_le_traceDistance P B hB_meas hB_disj hB_univ
    hτ₁.posSemidef hτ₂.posSemidef)

/-- **Eq. (364)** (observable-family form): if `S` achieves `(δ, ε)`-accuracy on `(states, obs)`
and `D_𝕆(ρ, σ) > 2δ` for density matrices `ρ, σ ∈ states`, then
`D_tr(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(σ)) ≥ 1 - 2ε`. -/
theorem traceDistance_distortedState_ge_of_achievesAccuracy {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ) :
    1 - 2 * ε ≤ traceDistance (S.distortedState ρ) (S.distortedState σ) := by
  have hset_ne : { r : ℝ | ∃ A ∈ observables, r = |expVal A ρ - expVal A σ| }.Nonempty := by
    obtain ⟨A, hA⟩ := hobs_ne
    exact ⟨|expVal A ρ - expVal A σ|, A, hA, rfl⟩
  obtain ⟨r, ⟨A, hA, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hset_ne hsep
  exact traceDistance_distortedState_ge_of_expVal_gt S hρ hσ
    (hacc ρ hρ_mem A hA) (hacc σ hσ_mem A hA) hr

/-- **Eq. (364)** under strict accuracy (`|Tr(Aρ) - Ê_A(ρ)| < δ`): holds even at equality
`D_𝕆(ρ, σ) ≥ 2δ` (assuming `observables` attains its supremum, e.g. `A ∈ observables` achieves
`|Tr(Aρ) - Tr(Aσ)| ≥ 2δ`). -/
theorem traceDistance_distortedState_ge_of_strictAccuracy {N : ℕ}
    (S : QEMStrategy ι N) {ρ σ A : Matrix ι ι ℂ} {δ ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (haccρ : (S.process A).probWithinStrict (S.distortedState ρ) (expVal A ρ) δ ≥ 1 - ε)
    (haccσ : (S.process A).probWithinStrict (S.distortedState σ) (expVal A σ) δ ≥ 1 - ε)
    (hsep : 2 * δ ≤ |expVal A ρ - expVal A σ|) :
    1 - 2 * ε ≤ traceDistance (S.distortedState ρ) (S.distortedState σ) := by
  let P := S.process A
  let τ₁ := S.distortedState ρ
  let τ₂ := S.distortedState σ
  have hτ₁ : IsDensityMatrix τ₁ := S.isDensityMatrix_distortedState hρ
  have hτ₂ : IsDensityMatrix τ₂ := S.isDensityMatrix_distortedState hσ
  let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ₁) :=
    P.isProbabilityMeasure_probMeasure hτ₁
  let _ : MeasureTheory.IsProbabilityMeasure (P.probMeasure τ₂) :=
    P.isProbabilityMeasure_probMeasure hτ₂
  let S₁ : Set ℝ := {a : ℝ | |expVal A ρ - a| < δ}
  let S₂ : Set ℝ := {a : ℝ | |expVal A σ - a| < δ}
  let S₃ : Set ℝ := (S₁ ∪ S₂)ᶜ
  have hS1_meas : MeasurableSet S₁ :=
    (continuous_const.sub continuous_id).abs.measurable measurableSet_Iio
  have hS2_meas : MeasurableSet S₂ :=
    (continuous_const.sub continuous_id).abs.measurable measurableSet_Iio
  have hS3_meas : MeasurableSet S₃ := (hS1_meas.union hS2_meas).compl
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    have htri : |expVal A ρ - expVal A σ| ≤ |expVal A ρ - a| + |expVal A σ - a| := by
      have : expVal A ρ - expVal A σ = (expVal A ρ - a) - (expVal A σ - a) := by ring
      rw [this]; exact abs_sub _ _
    linarith [Set.mem_ofPred_eq.mp ha₁, Set.mem_ofPred_eq.mp ha₂]
  let B : Fin 3 → Set ℝ := ![S₁, S₂, S₃]
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j => by
    fin_cases j <;> simpa [B] using ‹_›
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [Function.onFun, B]
    · exact absurd rfl hij
    · exact hdisj12
    · exact disjoint_compl_right.mono_left Set.subset_union_left
    · exact hdisj12.symm
    · exact absurd rfl hij
    · exact disjoint_compl_right.mono_left Set.subset_union_right
    · exact disjoint_compl_left.mono_right Set.subset_union_left
    · exact disjoint_compl_left.mono_right Set.subset_union_right
    · exact absurd rfl hij
  have hB_univ : (⋃ j : Fin 3, B j) = Set.univ := by
    ext a; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h1 : a ∈ S₁
    · exact ⟨0, h1⟩
    · by_cases h2 : a ∈ S₂
      · exact ⟨1, h2⟩
      · exact ⟨2, by simp [B, S₃, h1, h2]⟩
  have hp1_S1 : 1 - ε ≤ (P.probMeasure τ₁).real S₁ := by
    rw [P.probMeasure_real hτ₁.posSemidef hS1_meas]; exact haccρ
  have hp2_S2 : 1 - ε ≤ (P.probMeasure τ₂).real S₂ := by
    rw [P.probMeasure_real hτ₂.posSemidef hS2_meas]; exact haccσ
  have hp1_union : (P.probMeasure τ₁).real S₁ + (P.probMeasure τ₁).real S₂ ≤ 1 := by
    rw [← MeasureTheory.measureReal_union hdisj12 hS2_meas]
    simp
  have hp2_union : (P.probMeasure τ₂).real S₁ + (P.probMeasure τ₂).real S₂ ≤ 1 := by
    rw [← MeasureTheory.measureReal_union hdisj12 hS2_meas]
    simp
  have htv_ge : 1 - 2 * ε ≤ (1 / 2 : ℝ) *
      ∑ j : Fin 3, |(P.probMeasure τ₁).real (B j) - (P.probMeasure τ₂).real (B j)| := by
    rw [Fin.sum_univ_three]
    have h0 : (P.probMeasure τ₁).real S₁ - (P.probMeasure τ₂).real S₁ ≤
        |(P.probMeasure τ₁).real (B 0) - (P.probMeasure τ₂).real (B 0)| := by
      simpa [B] using le_abs_self ((P.probMeasure τ₁).real S₁ - (P.probMeasure τ₂).real S₁)
    have h1 : (P.probMeasure τ₂).real S₂ - (P.probMeasure τ₁).real S₂ ≤
        |(P.probMeasure τ₁).real (B 1) - (P.probMeasure τ₂).real (B 1)| := by
      simpa [B, abs_sub_comm] using
        le_abs_self ((P.probMeasure τ₂).real S₂ - (P.probMeasure τ₁).real S₂)
    have h2 : 0 ≤ |(P.probMeasure τ₁).real (B 2) - (P.probMeasure τ₂).real (B 2)| := abs_nonneg _
    linarith
  exact htv_ge.trans (trailingProcess_tv_le_traceDistance P B hB_meas hB_disj hB_univ
    hτ₁.posSemidef hτ₂.posSemidef)

/-! ### Theorem 1 (`thm:sampling bound`, eqs. (374) and (375)) -/

/-- Helper deriving the fidelity sampling bound from `1 - 2ε ≤ D_tr(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(σ))`. -/
theorem sampling_bound_fidelity_of_traceDistance {N : ℕ}
    (noise : Fin N → QuantumChannel ι ι) {ρ σ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (htd : 1 - 2 * ε ≤ traceDistance
      (tensorProdMatrix fun n => (noise n).apply ρ)
      (tensorProdMatrix fun n => (noise n).apply σ))
    (hpos : ∀ n : Fin N, 0 < fidelity ((noise n).apply ρ) ((noise n).apply σ)) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) ≤
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((noise n).apply ρ) ((noise n).apply σ)) := by
  have hτ₁ : IsDensityMatrix (tensorProdMatrix fun n => (noise n).apply ρ) :=
    isDensityMatrix_tensorProdMatrix fun n => (noise n).apply_isDensityMatrix hρ
  have hτ₂ : IsDensityMatrix (tensorProdMatrix fun n => (noise n).apply σ) :=
    isDensityMatrix_tensorProdMatrix fun n => (noise n).apply_isDensityMatrix hσ
  have hfvg : traceDistance (tensorProdMatrix fun n => (noise n).apply ρ)
      (tensorProdMatrix fun n => (noise n).apply σ) ≤
      purifiedDistance (tensorProdMatrix fun n => (noise n).apply ρ)
        (tensorProdMatrix fun n => (noise n).apply σ) :=
    traceDistance_le_sqrt_one_sub_rootFidelity_sq hτ₁ hτ₂
  have htd_nn : 0 ≤ 1 - 2 * ε := by linarith
  have hsq : (1 - 2 * ε) ^ 2 ≤ purifiedDistance
      (tensorProdMatrix fun n => (noise n).apply ρ)
      (tensorProdMatrix fun n => (noise n).apply σ) ^ 2 := by
    nlinarith [htd.trans hfvg]
  have hF_le1 : fidelity (tensorProdMatrix fun n => (noise n).apply ρ)
      (tensorProdMatrix fun n => (noise n).apply σ) ≤ 1 := fidelity_le_one hτ₁ hτ₂
  rw [purifiedDistance_eq_sqrt, Real.sq_sqrt (sub_nonneg.mpr hF_le1),
    fidelity_tensorProdMatrix (fun n => ((noise n).apply_isDensityMatrix hρ).posSemidef)
      (fun n => ((noise n).apply_isDensityMatrix hσ).posSemidef)] at hsq
  have hprod_le : ∏ n : Fin N, fidelity ((noise n).apply ρ) ((noise n).apply σ) ≤
      4 * ε * (1 - ε) := by nlinarith
  have hprod_pos : 0 < ∏ n : Fin N, fidelity ((noise n).apply ρ) ((noise n).apply σ) :=
    Finset.prod_pos fun n _ => hpos n
  have h4ε_pos : 0 < 4 * ε * (1 - ε) := by nlinarith
  have hinv_le : 1 / (4 * ε * (1 - ε)) ≤
      1 / ∏ n : Fin N, fidelity ((noise n).apply ρ) ((noise n).apply σ) :=
    one_div_le_one_div_of_le hprod_pos hprod_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos one_pos h4ε_pos) hinv_le
  have hprod_log : Real.logb 2 (1 / ∏ n : Fin N, fidelity ((noise n).apply ρ) ((noise n).apply σ)) =
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((noise n).apply ρ) ((noise n).apply σ)) := by
    unfold Real.logb
    rw [one_div, Real.log_inv, Real.log_prod (fun n _ => ne_of_gt (hpos n)),
      ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => by rw [one_div, Real.log_inv]
  linarith

/-- **Theorem 1 (`thm:sampling bound`, eq. (374)), division-free form**: for any `ρ, σ ∈ states`
with `D_𝕆(ρ, σ) > 2δ` and any `nStar` minimizing `F(ℰ_n(ρ), ℰ_n(σ))`,
`log₂(1 / (4ε(1-ε))) ≤ N * log₂(1 / F(ℰ_{nStar}(ρ), ℰ_{nStar}(σ)))`. -/
theorem sampling_bound_fidelity_mul {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (nStar : Fin N)
    (hmin : ∀ n : Fin N,
      fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) ≤
        fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
    (hFpos : 0 < fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) ≤
      (N : ℝ) * Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
  have htd := traceDistance_distortedState_ge_of_achievesAccuracy S hacc hρ_mem hσ_mem hρ hσ
    hobs_ne hsep
  have hpos : ∀ n : Fin N, 0 < fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) := fun n =>
    lt_of_lt_of_le hFpos (hmin n)
  have hsum := sampling_bound_fidelity_of_traceDistance S.noise hρ hσ hε0 hε1 htd hpos
  have hle_sum :
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) ≤
      (N : ℝ) *
        Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
    calc
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
        ≤ ∑ _n : Fin N,
            Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :=
          Finset.sum_le_sum fun n _ => Real.logb_le_logb_of_le (by norm_num)
            (div_pos one_pos (hpos n)) (one_div_le_one_div_of_le hFpos (hmin n))
      _ = (N : ℝ) *
            Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
          simp
  exact hsum.trans hle_sum

/-- **Theorem 1 (`thm:sampling bound`, eq. (374)), exact displayed form**:
`N ≥ log₂(1 / (4ε(1-ε))) / log₂(1 / F(ℰ_{nStar}(ρ), ℰ_{nStar}(σ)))`
whenever `0 < F(ℰ_{nStar}(ρ), ℰ_{nStar}(σ)) < 1`. -/
theorem sampling_bound_fidelity {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (nStar : Fin N)
    (hmin : ∀ n : Fin N,
      fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) ≤
        fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
    (hFpos : 0 < fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ))
    (hFlt1 : fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) < 1) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) /
        Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) ≤
      (N : ℝ) := by
  have hden_pos :
      0 < Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :=
    Real.logb_pos (by norm_num) ((one_lt_div hFpos).mpr hFlt1)
  rw [div_le_iff₀ hden_pos]
  exact sampling_bound_fidelity_mul S hacc hρ_mem hσ_mem hρ hσ hobs_ne hsep hε0 hε1 nStar hmin hFpos

/-- **Theorem 1 (`thm:sampling bound`, eq. (375)), division-free form**: for any `ρ, σ ∈ states`
with `D_𝕆(ρ, σ) > 2δ` and `nStar` maximizing `S_bits(ℰ_n(ρ) ‖ ℰ_n(σ))`,
`2 (1 - 2ε)^2 ≤ N * ln 2 * S_bits(ℰ_{nStar}(ρ) ‖ ℰ_{nStar}(σ))`. -/
theorem sampling_bound_relEntropy_mul {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε1 : ε ≤ 1 / 2)
    (hsupp : ∀ n : Fin N, SupportLE ((S.noise n).apply ρ) ((S.noise n).apply σ))
    (nStar : Fin N)
    (hmax : ∀ n : Fin N,
      relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) ≤
        relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :
    2 * (1 - 2 * ε) ^ 2 ≤
      (N : ℝ) * (Real.log 2 *
        relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
  have htd := traceDistance_distortedState_ge_of_achievesAccuracy S hacc hρ_mem hσ_mem hρ hσ
    hobs_ne hsep
  have hτ₁ := S.isDensityMatrix_distortedState hρ
  have hτ₂ := S.isDensityMatrix_distortedState hσ
  have hadd := relativeEntropyBits_tensorProdMatrix
    (fun n => (S.noise n).apply_isDensityMatrix hρ)
    (fun n => (S.noise n).apply_isDensityMatrix hσ)
  have hfin_each : ∀ n : Fin N,
      relativeEntropyBits ((S.noise n).apply ρ) ((S.noise n).apply σ) =
        (relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) : WithTop ℝ) :=
    fun n => relativeEntropyBits_of_supportLE (hsupp n)
  have hsum_eq : relativeEntropyBits (S.distortedState ρ) (S.distortedState σ) =
      ((∑ n : Fin N, relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) : ℝ) :
        WithTop ℝ) := by
    change relativeEntropyBits (tensorProdMatrix fun n => (S.noise n).apply ρ)
      (tensorProdMatrix fun n => (S.noise n).apply σ) = _
    rw [hadd]
    simp_rw [hfin_each]
    norm_cast
  have hsupp_tot : SupportLE (S.distortedState ρ) (S.distortedState σ) := by
    by_contra hns
    have htop := relativeEntropyBits_of_not_supportLE hns
    rw [hsum_eq] at htop
    exact WithTop.coe_ne_top htop
  have hpinsk := traceDistance_le_sqrt_relativeEntropyBits hτ₁ hτ₂ hsupp_tot
  have hval_tot : relativeEntropyBitsReal (S.distortedState ρ) (S.distortedState σ) =
      ∑ n : Fin N, relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) := by
    have h1 := relativeEntropyBits_of_supportLE hsupp_tot
    rw [hsum_eq] at h1
    exact WithTop.coe_injective h1.symm
  rw [hval_tot] at hpinsk
  have hrel_nn : 0 ≤ ∑ n : Fin N,
      relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) :=
    Finset.sum_nonneg fun n _ => div_nonneg (relativeEntropyReal_nonneg
      ((S.noise n).apply_isDensityMatrix hρ) ((S.noise n).apply_isDensityMatrix hσ) (hsupp n))
      (le_of_lt log_two_pos)
  have hsq : (1 - 2 * ε) ^ 2 ≤
      Real.sqrt ((Real.log 2 / 2) * ∑ n : Fin N,
        relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ)) ^ 2 := by
    nlinarith [htd.trans hpinsk]
  rw [Real.sq_sqrt (mul_nonneg (div_nonneg (le_of_lt log_two_pos) (by norm_num)) hrel_nn)] at hsq
  have hsum_le : ∑ n : Fin N,
      relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) ≤
      (N : ℝ) * relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) := by
    calc
      ∑ n : Fin N, relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ)
        ≤ ∑ _n : Fin N,
            relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) :=
          Finset.sum_le_sum fun n _ => hmax n
      _ = (N : ℝ) *
            relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) := by
          simp
  nlinarith [log_two_pos]

/-- **Theorem 1 (`thm:sampling bound`, eq. (375)), exact displayed form**:
`N ≥ 2 (1 - 2ε)^2 / (ln 2 · S_bits(ℰ_{nStar}(ρ) ‖ ℰ_{nStar}(σ)))`
whenever `0 < S_bits(ℰ_{nStar}(ρ) ‖ ℰ_{nStar}(σ))`. -/
theorem sampling_bound_relEntropy {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 2 * δ < obsDistinguishability observables ρ σ)
    (hε1 : ε ≤ 1 / 2)
    (hsupp : ∀ n : Fin N, SupportLE ((S.noise n).apply ρ) ((S.noise n).apply σ))
    (nStar : Fin N)
    (hmax : ∀ n : Fin N,
      relativeEntropyBitsReal ((S.noise n).apply ρ) ((S.noise n).apply σ) ≤
        relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ))
    (hSpos : 0 < relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :
    2 * (1 - 2 * ε) ^ 2 /
        (Real.log 2 *
          relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) ≤
      (N : ℝ) := by
  have hden_pos : 0 < Real.log 2 *
      relativeEntropyBitsReal ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) :=
    mul_pos log_two_pos hSpos
  rw [div_le_iff₀ hden_pos]
  exact sampling_bound_relEntropy_mul S hacc hρ_mem hσ_mem hρ hσ hobs_ne hsep hε1 hsupp nStar hmax

/-! ### Proposition 2 (`pro:sample lower bound contraction`, eq. (402)) -/

omit [DecidableEq ι] in
/-- Continuity of `ψ ↦ D_𝕆(pureState ψ, pureState φ)` along unit vectors when `observables` is
uniformly bounded in Hilbert–Schmidt / operator norm. -/
private theorem continuous_obsDistinguishability_pureState
    {observables : Set (Matrix ι ι ℂ)}
    (hobs_ne : observables.Nonempty)
    (hobs_bdd : ∃ B : ℝ, ∀ A ∈ observables, ∑ i, ∑ j, ‖A i j‖ ≤ B)
    (φ : EuclideanSpace ℂ ι) :
    Continuous (fun ψ : EuclideanSpace ℂ ι =>
      obsDistinguishability observables (pureState ψ) (pureState φ)) := by
  obtain ⟨B, hB⟩ := hobs_bdd
  have hB0 : 0 ≤ B := by
    obtain ⟨A, hA⟩ := hobs_ne
    exact (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _).trans (hB A hA)
  -- `|expVal A (pureState ψ₁) - expVal A (pureState ψ₂)| ≤ B * (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖`
  have hA_lip : ∀ A ∈ observables, ∀ ψ₁ ψ₂ : EuclideanSpace ℂ ι,
      |expVal A (pureState ψ₁) - expVal A (pureState ψ₂)| ≤
        B * (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ := by
    intro A hA ψ₁ ψ₂
    have hentry : ∀ (ψ : EuclideanSpace ℂ ι),
        expVal A (pureState ψ) = (∑ i, ∑ j, A i j * (ψ j * star (ψ i))).re := fun ψ => by
      simp only [expVal_eq_trace_re, Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply]
    rw [hentry ψ₁, hentry ψ₂, ← Complex.sub_re]
    have hsub : (∑ i, ∑ j, A i j * (ψ₁ j * star (ψ₁ i))) -
        (∑ i, ∑ j, A i j * (ψ₂ j * star (ψ₂ i))) =
        ∑ i, ∑ j, A i j * ((ψ₁ j - ψ₂ j) * star (ψ₁ i) + ψ₂ j * star (ψ₁ i - ψ₂ i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [star_sub]; ring
    rw [hsub]
    calc
      |(∑ i, ∑ j, A i j * ((ψ₁ j - ψ₂ j) * star (ψ₁ i) + ψ₂ j * star (ψ₁ i - ψ₂ i))).re|
        ≤ ‖∑ i, ∑ j, A i j * ((ψ₁ j - ψ₂ j) * star (ψ₁ i) + ψ₂ j * star (ψ₁ i - ψ₂ i))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ i, ∑ j, ‖A i j‖ * ((‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h1 : ‖ψ₁ j - ψ₂ j‖ ≤ ‖ψ₁ - ψ₂‖ := PiLp.norm_apply_le (ψ₁ - ψ₂) j
          have h2 : ‖ψ₁ i‖ ≤ ‖ψ₁‖ := PiLp.norm_apply_le ψ₁ i
          have h3 : ‖ψ₂ j‖ ≤ ‖ψ₂‖ := PiLp.norm_apply_le ψ₂ j
          have h4 : ‖ψ₁ i - ψ₂ i‖ ≤ ‖ψ₁ - ψ₂‖ := PiLp.norm_apply_le (ψ₁ - ψ₂) i
          calc
            ‖(ψ₁ j - ψ₂ j) * star (ψ₁ i) + ψ₂ j * star (ψ₁ i - ψ₂ i)‖
              ≤ ‖ψ₁ j - ψ₂ j‖ * ‖star (ψ₁ i)‖ + ‖ψ₂ j‖ * ‖star (ψ₁ i - ψ₂ i)‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ = ‖ψ₁ j - ψ₂ j‖ * ‖ψ₁ i‖ + ‖ψ₂ j‖ * ‖ψ₁ i - ψ₂ i‖ := by rw [norm_star, norm_star]
            _ ≤ ‖ψ₁ - ψ₂‖ * ‖ψ₁‖ + ‖ψ₂‖ * ‖ψ₁ - ψ₂‖ :=
                add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
                  (mul_le_mul h3 h4 (norm_nonneg _) (norm_nonneg _))
            _ = (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ := by ring
      _ = (∑ i, ∑ j, ‖A i j‖) * ((‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ B * ((‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖) :=
          mul_le_mul_of_nonneg_right (hB A hA)
            (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      _ = B * (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ := by ring
  have hBdd : ∀ ψ : EuclideanSpace ℂ ι,
      BddAbove { r : ℝ |
        ∃ A ∈ observables, r = |expVal A (pureState ψ) - expVal A (pureState φ)| } := by
    intro ψ
    refine ⟨B * (‖ψ‖ + ‖φ‖) * ‖ψ - φ‖, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact hA_lip A hA ψ φ
  -- Show `|D_𝕆(ψ₁, φ) - D_𝕆(ψ₂, φ)| ≤ B * (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖`
  have hD_lip : ∀ ψ₁ ψ₂ : EuclideanSpace ℂ ι,
      |obsDistinguishability observables (pureState ψ₁) (pureState φ) -
        obsDistinguishability observables (pureState ψ₂) (pureState φ)| ≤
        B * (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ := by
    intro ψ₁ ψ₂
    have hside : ∀ u v : EuclideanSpace ℂ ι,
        obsDistinguishability observables (pureState u) (pureState φ) -
          obsDistinguishability observables (pureState v) (pureState φ) ≤
          B * (‖u‖ + ‖v‖) * ‖u - v‖ := by
      intro u v
      have hne : { r : ℝ |
          ∃ A ∈ observables, r = |expVal A (pureState u) - expVal A (pureState φ)| }.Nonempty := by
        obtain ⟨A, hA⟩ := hobs_ne; exact ⟨_, A, hA, rfl⟩
      have hle : obsDistinguishability observables (pureState u) (pureState φ) ≤
          obsDistinguishability observables (pureState v) (pureState φ) +
            B * (‖u‖ + ‖v‖) * ‖u - v‖ := by
        refine csSup_le hne ?_
        rintro _ ⟨A, hA, rfl⟩
        have hv : |expVal A (pureState v) - expVal A (pureState φ)| ≤
            obsDistinguishability observables (pureState v) (pureState φ) :=
          le_csSup (hBdd v) ⟨A, hA, rfl⟩
        have htri : |expVal A (pureState u) - expVal A (pureState φ)| ≤
            |expVal A (pureState v) - expVal A (pureState φ)| +
              |expVal A (pureState u) - expVal A (pureState v)| := by
          have : expVal A (pureState u) - expVal A (pureState φ) =
              (expVal A (pureState v) - expVal A (pureState φ)) +
                (expVal A (pureState u) - expVal A (pureState v)) := by ring
          rw [this]; exact abs_add_le _ _
        linarith [hA_lip A hA u v]
      linarith
    rw [abs_sub_le_iff]
    exact ⟨hside ψ₁ ψ₂, by simpa [add_comm, norm_sub_rev] using hside ψ₂ ψ₁⟩
  rw [Metric.continuous_iff]
  intro ψ₀ ε hε
  let M : ℝ := B * (2 * ‖ψ₀‖ + 1) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun ψ hdist => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have h1 : ‖ψ - ψ₀‖ < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : ‖ψ - ψ₀‖ < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  have hnorm_le : ‖ψ‖ + ‖ψ₀‖ ≤ 2 * ‖ψ₀‖ + 1 := by
    have : ‖ψ‖ - ‖ψ₀‖ ≤ ‖ψ - ψ₀‖ := norm_sub_norm_le ψ ψ₀
    linarith
  have hstep1 := hD_lip ψ ψ₀
  have hstep2 : B * (‖ψ‖ + ‖ψ₀‖) * ‖ψ - ψ₀‖ ≤ M * ‖ψ - ψ₀‖ := by
    have : B * (‖ψ‖ + ‖ψ₀‖) ≤ M := by dsimp only [M]; nlinarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hstep3 : M * ‖ψ - ψ₀‖ < ε := by
    have := mul_lt_mul_of_pos_left h2 hM
    rwa [mul_div_cancel₀ _ (ne_of_gt hM)] at this
  linarith

omit [DecidableEq ι] in
/-- Explicit pure-state intermediate value theorem: given unit vectors `u, v` and any target
`δ' ∈ [0, D_𝕆(pureState v, pureState u)]`, there exists a unit vector `w` with
`D_𝕆(pureState w, pureState u) = δ'`. -/
private theorem exists_pureState_obsDistinguishability_eq
    {observables : Set (Matrix ι ι ℂ)}
    (hobs_ne : observables.Nonempty)
    (hobs_bdd : ∃ B : ℝ, ∀ A ∈ observables, ∑ i, ∑ j, ‖A i j‖ ≤ B)
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {δ' : ℝ} (hδ'0 : 0 ≤ δ')
    (hδ'le : δ' ≤ obsDistinguishability observables (pureState v) (pureState u)) :
    ∃ w : EuclideanSpace ℂ ι, ‖w‖ = 1 ∧
      obsDistinguishability observables (pureState w) (pureState u) = δ' := by
  -- Rotate `v` by a unit phase `c` so `inner ℂ u (c • v)` has nonnegative real part
  let c : ℂ := if inner ℂ u v = 0 then 1 else ((‖inner ℂ u v‖ : ℂ) / inner ℂ u v)
  have hc_norm : ‖c‖ = 1 := by
    by_cases h0 : inner ℂ u v = 0
    · simp [c, h0]
    · simp only [c, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h0)
  let v' : EuclideanSpace ℂ ι := c • v
  have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, hc_norm, hv]
  have hv'_pure : pureState v' = pureState v := by
    ext i j
    simp only [pureState_apply, v', PiLp.smul_apply, smul_eq_mul, star_mul']
    have hc2 : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    calc
      c * v i * (star c * star (v j)) = (c * star c) * (v i * star (v j)) := by ring
      _ = v i * star (v j) := by rw [hc2, one_mul]
  have hinner_re : 0 ≤ (inner ℂ u v').re := by
    dsimp only [v']
    rw [inner_smul_right]
    by_cases h0 : inner ℂ u v = 0
    · simp [c, h0]
    · simp only [c, h0, ↓reduceIte]
      rw [div_mul_cancel₀ _ h0, Complex.ofReal_re]
      exact norm_nonneg _
  let raw : ℝ → EuclideanSpace ℂ ι := fun t => ((1 - t : ℝ) : ℂ) • u + (t : ℂ) • v'
  have hraw_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖raw t‖ := by
    intro t ht
    have hsq : ‖raw t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * (inner ℂ u v').re := by
      have h1 : (‖raw t‖ ^ 2 : ℝ) = (inner ℂ (raw t) (raw t)).re := by
        simp [← Complex.ofReal_pow]
      rw [h1]
      simp only [raw, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
      have hu2 : (inner ℂ u u).re = 1 := by
        simp [hu]
      have hv2 : (inner ℂ v' v').re = 1 := by
        simp [hv'_norm]
      have hsymm : (inner ℂ v' u).re = (inner ℂ u v').re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [hu2, hv2, hsymm]; ring
    have hge : (1 / 2 : ℝ) ≤ ‖raw t‖ ^ 2 := by
      have hcross : 0 ≤ 2 * t * (1 - t) * (inner ℂ u v').re :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (by linarith [ht.2])) hinner_re
      nlinarith [sq_nonneg (2 * t - 1)]
    nlinarith [norm_nonneg (raw t)]
  let γ : ℝ → EuclideanSpace ℂ ι := fun t => (‖raw t‖⁻¹ : ℝ) • raw t
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
    have hraw_cont : Continuous raw :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).smul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
    exact (hraw_cont.norm.continuousOn.inv₀ fun t ht => ne_of_gt (hraw_pos t ht)).smul
      hraw_cont.continuousOn
  have hγ0 : γ 0 = u := by simp [γ, raw, hu]
  have hγ1 : γ 1 = v' := by simp [γ, raw, hv'_norm]
  let f : ℝ → ℝ := fun t => obsDistinguishability observables (pureState (γ t)) (pureState u)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_obsDistinguishability_pureState hobs_ne hobs_bdd u).comp_continuousOn hγ_cont
  have hf0 : f 0 = 0 := by
    simp only [f, hγ0, obsDistinguishability_eq_sSup, sub_self, abs_zero]
    have hset : { r : ℝ | ∃ A ∈ observables, r = (0 : ℝ) } = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => by obtain ⟨A, hA⟩ := hobs_ne; exact ⟨A, hA, h⟩⟩
    rw [hset, csSup_singleton]
  have hf1 : f 1 = obsDistinguishability observables (pureState v) (pureState u) := by
    simp only [f, hγ1, hv'_pure]
  have hmem : δ' ∈ Set.Icc (f 0) (f 1) := ⟨by rw [hf0]; exact hδ'0, by rw [hf1]; exact hδ'le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont hmem
  refine ⟨γ t, ?_, hft⟩
  simp only [γ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hraw_pos t ht)),
    inv_mul_cancel₀ (ne_of_gt (hraw_pos t ht))]

/-- **Proposition 2 (`pro:sample lower bound contraction`, eq. (402))**, division-free form:
if `states` contains all pure states, `observables` is uniformly bounded and separates some pair
of pure states strictly beyond `2δ`, `0 < ε ≤ 1/2`, and `2 η^{𝔼,𝕆} δ < 1`, then
`log₂(1 / (4ε(1-ε))) ≤ N * log₂(1 / (1 - 2 η^{𝔼,𝕆} δ)^2)`. -/
theorem sampling_bound_contraction_mul {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    (hpure : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → pureState ψ ∈ states)
    (hobs_ne : observables.Nonempty)
    (hobs_bdd : ∃ B : ℝ, ∀ A ∈ observables, ∑ i, ∑ j, ‖A i j‖ ≤ B)
    (hδ0 : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hsep : ∃ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      2 * δ < obsDistinguishability observables (pureState v) (pureState u))
    (hη_bdd : BddAbove { r : ℝ | ∃ (n : Fin N) (ρ : Matrix ι ι ℂ) (_ : ρ ∈ states)
      (σ : Matrix ι ι ℂ) (_ : σ ∈ states),
      0 < obsDistinguishability observables ρ σ ∧
        r = traceDistance ((S.noise n).apply ρ) ((S.noise n).apply σ) /
          obsDistinguishability observables ρ σ })
    (hηδ : 2 * generalizedContraction S.noise states observables * δ < 1) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) ≤
      (N : ℝ) *
        Real.logb 2 (1 / (1 - 2 * generalizedContraction S.noise states observables * δ) ^ 2) := by
  set η := generalizedContraction S.noise states observables
  obtain ⟨u, v, hu, hv, huv⟩ := hsep
  by_cases hN0 : N = 0
  · subst hN0
    have htd := traceDistance_distortedState_ge_of_achievesAccuracy S hacc
      (hpure v hv) (hpure u hu) (isDensityMatrix_pureState hv) (isDensityMatrix_pureState hu)
      hobs_ne huv
    have h0 : S.distortedState (pureState v) = S.distortedState (pureState u) := by
      ext x y; simp [QEMStrategy.distortedState_eq_tensorProd, tensorProdMatrix_apply]
    rw [h0, traceDistance_self] at htd
    have hε_eq : ε = 1 / 2 := by linarith
    subst hε_eq; norm_num
  have hη0 : 0 ≤ η := by
    have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
    have hDpos : 0 < obsDistinguishability observables (pureState v) (pureState u) := by linarith
    have hle := le_csSup hη_bdd
      ⟨h0, pureState v, hpure v hv, pureState u, hpure u hu, hDpos, rfl⟩
    exact (div_nonneg (traceDistance_nonneg _ _) (le_of_lt hDpos)).trans hle
  -- Choose `δ_hi` in `(2δ, D_max)` so that `η * δ' < 1` for all `δ' ∈ (2δ, δ_hi)`
  let Dmax := obsDistinguishability observables (pureState v) (pureState u)
  let δhi : ℝ := if η = 0 then Dmax else min Dmax ((2 * δ + 1 / η) / 2)
  have hδhi_gt : 2 * δ < δhi := by
    by_cases hη0' : η = 0
    · simp [δhi, hη0', Dmax, huv]
    · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη0')
      have hlt : 2 * δ < 1 / η := by
        rw [lt_div_iff₀ hη_pos]; linarith
      simp only [δhi, hη0', ↓reduceIte, lt_min_iff]
      exact ⟨huv, by linarith⟩
  -- For every `δ' ∈ (2δ, δhi)`, get pure states with `D_𝕆 = δ'` and apply Theorem 1 + FvdG
  have hbound_near : ∀ δ' ∈ Set.Ioo (2 * δ) δhi,
      Real.logb 2 (1 / (4 * ε * (1 - ε))) ≤ (N : ℝ) * Real.logb 2 (1 / (1 - η * δ') ^ 2) := by
    intro δ' hδ'
    have hδ'_le_D : δ' ≤ Dmax := by
      by_cases hη0' : η = 0
      · simp only [δhi, hη0', ↓reduceIte] at hδ'; exact le_of_lt hδ'.2
      · simp only [δhi, hη0', ↓reduceIte] at hδ'
        exact le_of_lt (lt_of_lt_of_le hδ'.2 (min_le_left _ _))
    have hηδ'_lt1 : η * δ' < 1 := by
      by_cases hη0' : η = 0
      · rw [hη0', zero_mul]; norm_num
      · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη0')
        simp only [δhi, hη0', ↓reduceIte] at hδ'
        have h1 : δ' < (2 * δ + 1 / η) / 2 := lt_of_lt_of_le hδ'.2 (min_le_right _ _)
        have h2 : 2 * δ < 1 / η := (lt_div_iff₀ hη_pos).mpr (by linarith)
        have h3 : δ' < 1 / η := by linarith
        rw [mul_comm]
        exact (lt_div_iff₀ hη_pos).mp h3
    obtain ⟨w, hw, hDw⟩ := exists_pureState_obsDistinguishability_eq hobs_ne hobs_bdd hu hv
      (by linarith [hδ'.1]) hδ'_le_D
    have hρ_dm := isDensityMatrix_pureState hw
    have hσ_dm := isDensityMatrix_pureState hu
    have htd := traceDistance_distortedState_ge_of_achievesAccuracy S hacc
      (hpure w hw) (hpure u hu) hρ_dm hσ_dm hobs_ne (by rw [hDw]; exact hδ'.1)
    -- Bound each single-copy fidelity below by `(1 - η * δ') ^ 2` via Fuchs–van de Graaf
    have hF_ge : ∀ n : Fin N,
        (1 - η * δ') ^ 2 ≤
          fidelity ((S.noise n).apply (pureState w)) ((S.noise n).apply (pureState u)) := by
      intro n
      have hDpos : 0 < obsDistinguishability observables (pureState w) (pureState u) := by
        rw [hDw]; linarith [hδ'.1]
      have htd_n :
          traceDistance ((S.noise n).apply (pureState w)) ((S.noise n).apply (pureState u)) ≤
          η * δ' := by
        have hle := le_csSup hη_bdd
          ⟨n, pureState w, hpure w hw, pureState u, hpure u hu, hDpos, rfl⟩
        rw [hDw] at hle hDpos
        exact (div_le_iff₀ hDpos).mp hle
      have hfvg := one_sub_rootFidelity_le_traceDistance
        ((S.noise n).apply_isDensityMatrix hρ_dm) ((S.noise n).apply_isDensityMatrix hσ_dm)
      have hroot : 1 - η * δ' ≤
          rootFidelity ((S.noise n).apply (pureState w)) ((S.noise n).apply (pureState u)) := by
        linarith
      rw [fidelity_eq_sq_rootFidelity]
      nlinarith [rootFidelity_nonneg ((S.noise n).apply (pureState w))
        ((S.noise n).apply (pureState u))]
    have hF_pos : ∀ n : Fin N,
        0 < fidelity ((S.noise n).apply (pureState w)) ((S.noise n).apply (pureState u)) := fun n =>
      lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (hF_ge n)
    have hsum := sampling_bound_fidelity_of_traceDistance S.noise hρ_dm hσ_dm hε0 hε1 htd hF_pos
    have hle_sum : ∑ n : Fin N,
          Real.logb 2 (1 / fidelity ((S.noise n).apply (pureState w))
            ((S.noise n).apply (pureState u))) ≤
        (N : ℝ) * Real.logb 2 (1 / (1 - η * δ') ^ 2) := by
      calc
        ∑ n : Fin N,
            Real.logb 2 (1 / fidelity ((S.noise n).apply (pureState w))
              ((S.noise n).apply (pureState u)))
          ≤ ∑ _n : Fin N, Real.logb 2 (1 / (1 - η * δ') ^ 2) :=
            Finset.sum_le_sum fun n _ => Real.logb_le_logb_of_le (by norm_num)
              (div_pos one_pos (hF_pos n))
              (one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) (hF_ge n))
        _ = (N : ℝ) * Real.logb 2 (1 / (1 - η * δ') ^ 2) := by simp
    exact hsum.trans hle_sum
  -- Pass to the limit `δ' → (2δ)⁺`
  have hcont_rhs :
      ContinuousAt (fun x : ℝ => (N : ℝ) * Real.logb 2 (1 / (1 - η * x) ^ 2)) (2 * δ) := by
    have hpos : (1 - η * (2 * δ)) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (by linarith))
    have hdiv_ne : 1 / (1 - η * (2 * δ)) ^ 2 ≠ 0 := div_ne_zero one_ne_zero hpos
    unfold Real.logb
    fun_prop (disch := assumption)
  have hlim : Tendsto (fun x : ℝ => (N : ℝ) * Real.logb 2 (1 / (1 - η * x) ^ 2))
      (𝓝[>] (2 * δ)) (𝓝 ((N : ℝ) * Real.logb 2 (1 / (1 - η * (2 * δ)) ^ 2))) :=
    hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
  have hge := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hδhi_gt] with δ' hδ'
    exact hbound_near δ' hδ')
  have halg : 1 - η * (2 * δ) = 1 - 2 * η * δ := by ring
  rwa [halg] at hge

/-- **Proposition 2 (`pro:sample lower bound contraction`, eq. (402))**, exact displayed form:
`N ≥ log₂(1 / (4ε(1-ε))) / log₂(1 / (1 - 2 η^{𝔼,𝕆} δ)^2)` when `0 < 2 η^{𝔼,𝕆} δ < 1`. -/
theorem sampling_bound_contraction {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {δ ε : ℝ}
    (hacc : S.AchievesAccuracy states observables δ ε)
    (hpure : ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 → pureState ψ ∈ states)
    (hobs_ne : observables.Nonempty)
    (hobs_bdd : ∃ B : ℝ, ∀ A ∈ observables, ∑ i, ∑ j, ‖A i j‖ ≤ B)
    (hδ0 : 0 ≤ δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hsep : ∃ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      2 * δ < obsDistinguishability observables (pureState v) (pureState u))
    (hη_bdd : BddAbove { r : ℝ | ∃ (n : Fin N) (ρ : Matrix ι ι ℂ) (_ : ρ ∈ states)
      (σ : Matrix ι ι ℂ) (_ : σ ∈ states),
      0 < obsDistinguishability observables ρ σ ∧
        r = traceDistance ((S.noise n).apply ρ) ((S.noise n).apply σ) /
          obsDistinguishability observables ρ σ })
    (hηδ_pos : 0 < 2 * generalizedContraction S.noise states observables * δ)
    (hηδ_lt1 : 2 * generalizedContraction S.noise states observables * δ < 1) :
    Real.logb 2 (1 / (4 * ε * (1 - ε))) /
        Real.logb 2 (1 / (1 - 2 * generalizedContraction S.noise states observables * δ) ^ 2) ≤
      (N : ℝ) := by
  set η := generalizedContraction S.noise states observables
  have hsq_pos : 0 < (1 - 2 * η * δ) ^ 2 := sq_pos_of_pos (by linarith)
  have hsq_lt1 : (1 - 2 * η * δ) ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < Real.logb 2 (1 / (1 - 2 * η * δ) ^ 2) :=
    Real.logb_pos (by norm_num) ((one_lt_div hsq_pos).mpr hsq_lt1)
  rw [div_le_iff₀ hden_pos]
  exact sampling_bound_contraction_mul S hacc hpure hobs_ne hobs_bdd hδ0 hε0 hε1 hsep hη_bdd
    hηδ_lt1

/-! ### Theorem 3 (`thm:sample bound standard deviation`, eqs. (698), (711), (432)) -/

/-- Pure real-valued algebra for Appendix C eqs. (698) and (711). -/
private theorem real_bias_stdDev_bound {α : Type*} {s : Set α} (hs : s.Nonempty)
    (e₁ e₂ m₁ m₂ s₁ s₂ : α → ℝ) {bMax σMax d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hs1_nn : ∀ a ∈ s, 0 ≤ s₁ a)
    (hb1 : ∀ a ∈ s, |m₁ a - e₁ a| ≤ bMax)
    (hb2 : ∀ a ∈ s, |m₂ a - e₂ a| ≤ bMax)
    (hstd1 : ∀ a ∈ s, s₁ a ≤ σMax)
    (hstd2 : ∀ a ∈ s, s₂ a ≤ σMax)
    (hkts : ∀ a ∈ s, |m₁ a - m₂ a| ≤ d * (s₁ a + s₂ a + |m₁ a - m₂ a|)) :
    sSup { r : ℝ | ∃ a ∈ s, r = |e₁ a - e₂ a| } - 2 * bMax ≤
      (2 * σMax + (sSup { r : ℝ | ∃ a ∈ s, r = |e₁ a - e₂ a| } - 2 * bMax)) * d := by
  have hA_bound : ∀ a ∈ s, (|e₁ a - e₂ a| - 2 * bMax) * (1 - d) ≤ 2 * σMax * d := by
    intro a ha
    have hΔ : |e₁ a - e₂ a| - 2 * bMax ≤ |m₁ a - m₂ a| := by
      have heq : e₁ a - e₂ a = (m₁ a - m₂ a) - (m₁ a - e₁ a) + (m₂ a - e₂ a) := by ring
      have htri : |e₁ a - e₂ a| ≤ |m₁ a - m₂ a| + |m₁ a - e₁ a| + |m₂ a - e₂ a| := by
        rw [heq]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith [hb1 a ha, hb2 a ha]
    have h1 : (|e₁ a - e₂ a| - 2 * bMax) * (1 - d) ≤ |m₁ a - m₂ a| * (1 - d) :=
      mul_le_mul_of_nonneg_right hΔ (sub_nonneg.mpr hd1)
    have h2 : |m₁ a - m₂ a| * (1 - d) ≤ (s₁ a + s₂ a) * d := by linarith [hkts a ha]
    have h3 : (s₁ a + s₂ a) * d ≤ 2 * σMax * d := by
      have := mul_le_mul_of_nonneg_right (add_le_add (hstd1 a ha) (hstd2 a ha)) hd0
      linarith
    exact h1.trans (h2.trans h3)
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    obtain ⟨a, ha⟩ := hs
    have hσ0 : 0 ≤ σMax := (hs1_nn a ha).trans (hstd1 a ha)
    linarith
  have h1md_pos : 0 < 1 - d := sub_pos.mpr (lt_of_le_of_ne hd1 hd_eq1)
  have hsup_le : sSup { r : ℝ | ∃ a ∈ s, r = |e₁ a - e₂ a| } ≤
      2 * bMax + 2 * σMax * d / (1 - d) := by
    obtain ⟨a₀, ha₀⟩ := hs
    refine csSup_le ⟨|e₁ a₀ - e₂ a₀|, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have h2 : |e₁ a - e₂ a| - 2 * bMax ≤ 2 * σMax * d / (1 - d) :=
      (le_div_iff₀ h1md_pos).mpr (hA_bound a ha)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsup_le (le_of_lt h1md_pos)
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h1md_pos)] at hmul
  linarith

/-- **Appendix C eq. (698)** (division-free form) & **eq. (711)**:
if `S` has bias bound `bMax` and standard-deviation bound `σMax` on `(states, observables)`
and `ρ, σ ∈ states` are density matrices, then
`(D_𝕆(ρ, σ) - 2 bMax) ≤ (2 σMax + (D_𝕆(ρ, σ) - 2 bMax)) * D_F(τ_ρ, τ_σ)`. -/
theorem purifiedDistance_distortedState_mul_ge_of_boundedBiasStdDev {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty) :
    obsDistinguishability observables ρ σ - 2 * bMax ≤
      (2 * σMax + (obsDistinguishability observables ρ σ - 2 * bMax)) *
        purifiedDistance (S.distortedState ρ) (S.distortedState σ) := by
  have hτ₁ := S.isDensityMatrix_distortedState hρ
  have hτ₂ := S.isDensityMatrix_distortedState hσ
  exact real_bias_stdDev_bound hobs_ne
    (fun A => expVal A ρ) (fun A => expVal A σ)
    (fun A => (S.process A).mean (S.distortedState ρ))
    (fun A => (S.process A).mean (S.distortedState σ))
    (fun A => (S.process A).stdDev (S.distortedState ρ))
    (fun A => (S.process A).stdDev (S.distortedState σ))
    (purifiedDistance_nonneg _ _) (purifiedDistance_le_one _ _)
    (fun A _ => (S.process A).stdDev_nonneg _)
    (fun A hA => hbound.2.1 ρ hρ_mem A hA)
    (fun A hA => hbound.2.1 σ hσ_mem A hA)
    (fun A hA => hbound.2.2 ρ hρ_mem A hA)
    (fun A hA => hbound.2.2 σ hσ_mem A hA)
    (fun A hA => trailingProcess_abs_mean_sub_le_purifiedDistance (S.process A) hτ₁ hτ₂
      (hbound.1 ρ hρ_mem hρ A hA) (hbound.1 σ hσ_mem hσ A hA))

/-- **Appendix C eq. (711)** (exact displayed ratio form):
`D_F(⨂_n ℰ_n(ρ), ⨂_n ℰ_n(σ)) ≥ 1 / (1 + 2 σMax / (D_𝕆(ρ, σ) - 2 bMax))`
whenever `D_𝕆(ρ, σ) > 2 bMax` and `0 ≤ σMax`. -/
theorem purifiedDistance_distortedState_ge_of_boundedBiasStdDev {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ σ - 2 * bMax) :
    1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ≤
      purifiedDistance (S.distortedState ρ) (S.distortedState σ) := by
  have hσMax0 : 0 ≤ σMax := by
    obtain ⟨A, hA⟩ := hobs_ne
    exact ((S.process A).stdDev_nonneg _).trans (hbound.2.2 ρ hρ_mem A hA)
  have hmul := purifiedDistance_distortedState_mul_ge_of_boundedBiasStdDev S hbound hρ_mem hσ_mem
    hρ hσ hobs_ne
  set Δ := obsDistinguishability observables ρ σ - 2 * bMax
  have hden_pos : 0 < 1 + 2 * σMax / Δ := by positivity
  rw [div_le_iff₀ hden_pos]
  have hfac : (1 + 2 * σMax / Δ) * Δ = 2 * σMax + Δ := by
    field_simp [ne_of_gt hsep]; ring
  have h1 := mul_le_mul_of_nonneg_right hmul (le_of_lt (inv_pos.mpr hsep))
  calc
    (1 : ℝ) = Δ * Δ⁻¹ := (mul_inv_cancel₀ (ne_of_gt hsep)).symm
    _ ≤ (2 * σMax + Δ) * purifiedDistance (S.distortedState ρ) (S.distortedState σ) * Δ⁻¹ := h1
    _ = purifiedDistance (S.distortedState ρ) (S.distortedState σ) * (1 + 2 * σMax / Δ) := by
        field_simp [ne_of_gt hsep]; ring

/-- **Theorem 3 (`thm:sample bound standard deviation`, eq. (432)), division-free form**:
for any `ρ, σ ∈ states` with `D_𝕆(ρ, σ) > 2 bMax`, `0 < σMax`, and `nStar` minimizing
`F(ℰ_n(ρ), ℰ_n(σ))`,
`log₂((1 - (1 + 2 σMax / (D_𝕆(ρ, σ) - 2 bMax))⁻²)⁻¹) ≤ N · log₂(1 / F(ℰ_{nStar}(ρ), ℰ_{nStar}(σ)))`.
-/
theorem sampling_bound_stdDev_mul {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ σ - 2 * bMax)
    (hσMax : 0 < σMax)
    (nStar : Fin N)
    (hmin : ∀ n : Fin N,
      fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) ≤
        fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
    (hFpos : 0 < fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :
    Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) ≤
      (N : ℝ) * Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
  have hDF := purifiedDistance_distortedState_ge_of_boundedBiasStdDev S hbound hρ_mem hσ_mem
    hρ hσ hobs_ne hsep
  set α : ℝ := 1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)
  have hα_gt1 : 1 < α := by
    have : 0 < 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax) := by positivity
    linarith
  have hα_pos : 0 < α := by linarith
  have hτ₁ := S.isDensityMatrix_distortedState hρ
  have hτ₂ := S.isDensityMatrix_distortedState hσ
  have hsq : (1 / α) ^ 2 ≤ purifiedDistance (S.distortedState ρ) (S.distortedState σ) ^ 2 := by
    nlinarith [div_pos one_pos hα_pos]
  rw [purifiedDistance_eq_sqrt, Real.sq_sqrt (sub_nonneg.mpr (fidelity_le_one hτ₁ hτ₂))] at hsq
  simp only [QEMStrategy.distortedState_eq_tensorProd] at hsq
  rw [fidelity_tensorProdMatrix (fun n => ((S.noise n).apply_isDensityMatrix hρ).posSemidef)
      (fun n => ((S.noise n).apply_isDensityMatrix hσ).posSemidef)] at hsq
  have hprod_le : ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) ≤
      1 - 1 / α ^ 2 := by
    rw [one_div, inv_pow, ← one_div] at hsq
    linarith
  have hpos : ∀ n : Fin N, 0 < fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) := fun n =>
    lt_of_lt_of_le hFpos (hmin n)
  have hprod_pos : 0 < ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) :=
    Finset.prod_pos fun n _ => hpos n
  have h1m_pos : 0 < 1 - 1 / α ^ 2 := by
    have : 1 / α ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hα_pos)).mpr (by nlinarith)
    linarith
  have hinv_le : (1 - 1 / α ^ 2)⁻¹ ≤
      1 / ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ) := by
    conv_rhs => rw [one_div]
    exact inv_anti₀ hprod_pos hprod_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr h1m_pos) hinv_le
  have hprod_log :
      Real.logb 2 (1 / ∏ n : Fin N, fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) =
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) := by
    unfold Real.logb
    rw [one_div, Real.log_inv, Real.log_prod (fun n _ => ne_of_gt (hpos n)),
      ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => by rw [one_div, Real.log_inv]
  have hle_sum :
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ)) ≤
      (N : ℝ) *
        Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
    calc
      ∑ n : Fin N, Real.logb 2 (1 / fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
        ≤ ∑ _n : Fin N,
            Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :=
          Finset.sum_le_sum fun n _ => Real.logb_le_logb_of_le (by norm_num)
            (div_pos one_pos (hpos n)) (one_div_le_one_div_of_le hFpos (hmin n))
      _ = (N : ℝ) *
            Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) := by
          simp
  linarith

/-- **Theorem 3 (`thm:sample bound standard deviation`, eq. (432)), exact displayed form**:
`N ≥ log₂((1 - (1 + 2 σMax / (D_𝕆(ρ, σ) - 2 bMax))⁻²)⁻¹) / log₂(1 / F(ℰ_{nStar}(ρ), ℰ_{nStar}(σ)))`
whenever `D_𝕆(ρ, σ) > 2 bMax`, `0 < σMax`, and `0 < F < 1`. -/
theorem sampling_bound_stdDev {N : ℕ}
    (S : QEMStrategy ι N) {states observables : Set (Matrix ι ι ℂ)} {bMax σMax : ℝ}
    (hbound : S.HasBoundedBiasStdDev states observables bMax σMax)
    {ρ σ : Matrix ι ι ℂ} (hρ_mem : ρ ∈ states) (hσ_mem : σ ∈ states)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hobs_ne : observables.Nonempty)
    (hsep : 0 < obsDistinguishability observables ρ σ - 2 * bMax)
    (hσMax : 0 < σMax)
    (nStar : Fin N)
    (hmin : ∀ n : Fin N,
      fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) ≤
        fidelity ((S.noise n).apply ρ) ((S.noise n).apply σ))
    (hFpos : 0 < fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ))
    (hFlt1 : fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ) < 1) :
    Real.logb 2
        ((1 - 1 / (1 + 2 * σMax / (obsDistinguishability observables ρ σ - 2 * bMax)) ^ 2)⁻¹) /
        Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) ≤
      (N : ℝ) := by
  have hden_pos :
      0 < Real.logb 2 (1 / fidelity ((S.noise nStar).apply ρ) ((S.noise nStar).apply σ)) :=
    Real.logb_pos (by norm_num) ((one_lt_div hFpos).mpr hFlt1)
  rw [div_le_iff₀ hden_pos]
  exact sampling_bound_stdDev_mul S hbound hρ_mem hσ_mem hρ hσ hobs_ne hsep hσMax nStar hmin hFpos

/-! ### Compiling Boundary Counterexamples (Documented in `## Formalization Notes`) -/

/-- Helper: single-qubit completely depolarizing channel on `Bool`. -/
private def boolCompleteDepol : QuantumChannel Bool Bool :=
  let Z : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 1
  { numKraus := 4
    kraus := fun j =>
      match j with
      | ⟨0, _⟩ => ((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ)
      | ⟨1, _⟩ => ((2 : ℂ)⁻¹) • Matrix.of (fun a b => if a != b then 1 else 0)
      | ⟨2, _⟩ => ((2 : ℂ)⁻¹) • Z
      | ⟨3, _⟩ => ((2 : ℂ)⁻¹) • Matrix.of (fun a b => if a != b then (if b then -1 else 1) else 0)
    trace_preserving := by
      rw [Fin.sum_univ_four]
      ext a b
      cases a <;> cases b <;>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num }

private theorem boolCompleteDepol_apply_of_density {τ : Matrix Bool Bool ℂ}
    (hτ : IsDensityMatrix τ) :
    boolCompleteDepol.apply τ = ((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ) := by
  have htr : τ false false + τ true true = 1 := by
    simpa [Matrix.trace, Matrix.diag, add_comm] using hτ.trace_eq_one
  ext a b
  rw [QuantumChannel.apply_eq_sum]
  unfold boolCompleteDepol
  rw [Fin.sum_univ_four]
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]
  · linear_combination (2 : ℂ)⁻¹ * htr
  · linear_combination (2 : ℂ)⁻¹ * htr

/-- **Counterexample at equality `D_𝕆(ρ, σ) = 2δ` for eq. (364) and Theorem 1**:
on a single qubit (`Bool`) with `O = {Z}`, `ρ = |0⟩⟨0|`, `σ = |1⟩⟨1|`, `δ = 1`, `ε = 0`, `N = 1`,
and a completely depolarizing noise channel (`ℰ(ρ) = ℰ(σ) = I/2`), the constant midpoint estimator
always outputting `0` achieves `Prob(|Tr(Z τ) - Ê| ≤ 1) = 1 = 1 - ε` while `D_𝕆(ρ, σ) = 2 = 2δ`
and `D_tr(ℰ(ρ), ℰ(σ)) = 0 < 1 = 1 - 2ε`. -/
theorem counterexample_eq364_at_equality :
    ∃ (S : QEMStrategy Bool 1) (states observables : Set (Matrix Bool Bool ℂ))
      (ρ σ : Matrix Bool Bool ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ ρ ∈ states ∧ σ ∈ states ∧
      S.AchievesAccuracy states observables 1 0 ∧
      obsDistinguishability observables ρ σ = 2 * 1 ∧
      traceDistance (S.distortedState ρ) (S.distortedState σ) < 1 - 2 * (0 : ℝ) := by
  let Z : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 1
  let ρ : Matrix Bool Bool ℂ := diagonal fun b => if b then 0 else 1
  let σ : Matrix Bool Bool ℂ := diagonal fun b => if b then 1 else 0
  have hρ : IsDensityMatrix ρ := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num, ?_⟩
    simp [ρ, trace_diagonal]
  have hσ : IsDensityMatrix σ := by
    refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num, ?_⟩
    simp [σ, trace_diagonal]
  let constZeroM : POVM (Fin 1) (Fin 1 → Bool) :=
    { effect := fun _ => 1
      posSemidef := fun _ => Matrix.PosSemidef.one
      sum_effect := by simp }
  let constZero : TrailingProcess Bool 1 := TrailingProcess.ofFinitePOVM constZeroM (fun _ => 0)
  let S : QEMStrategy Bool 1 :=
    { noise := fun _ => boolCompleteDepol, process := fun _ => constZero }
  refine ⟨S, {ρ, σ}, {Z}, ρ, σ, hρ, hσ, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · intro τ hτ A hA
    have hAZ : A = Z := hA
    subst hAZ
    have hτ_dm : IsDensityMatrix (S.distortedState τ) := by
      rcases hτ with rfl | rfl
      · exact S.isDensityMatrix_distortedState hρ
      · exact S.isDensityMatrix_distortedState hσ
    have hexp_abs : |expVal Z τ| ≤ 1 := by
      rcases hτ with rfl | rfl
      · have : expVal Z ρ = 1 := by
          simp [expVal_eq_trace_re, Z, ρ, diagonal_mul_diagonal, trace_diagonal]
        rw [this]; norm_num
      · have : expVal Z σ = -1 := by
          simp [expVal_eq_trace_re, Z, σ, diagonal_mul_diagonal, trace_diagonal]
        rw [this]; norm_num
    change (1 : ℝ) - 0 ≤ constZero.probWithin (S.distortedState τ) (expVal Z τ) 1
    rw [show constZero = TrailingProcess.ofFinitePOVM constZeroM (fun _ => 0) from rfl,
      TrailingProcess.probWithin_ofFinitePOVM]
    have hfilt : (Finset.univ.filter fun k : Fin 1 =>
        |expVal Z τ - (0 : ℝ)| ≤ 1) = Finset.univ := by
      ext k; simp [hexp_abs]
    rw [hfilt, constZeroM.sum_densityProb _, hτ_dm.trace_eq_one, Complex.one_re]
    norm_num
  · rw [obsDistinguishability_eq_sSup]
    have h1 : expVal Z ρ = 1 := by
      simp [expVal_eq_trace_re, Z, ρ, diagonal_mul_diagonal, trace_diagonal]
    have h2 : expVal Z σ = -1 := by
      simp [expVal_eq_trace_re, Z, σ, diagonal_mul_diagonal, trace_diagonal]
    have hset : { r : ℝ | ∃ A ∈ ({Z} : Set _), r = |expVal A ρ - expVal A σ| } = {2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨A, rfl, rfl⟩; rw [h1, h2]; norm_num
      · rintro rfl; refine ⟨Z, rfl, ?_⟩; rw [h1, h2]; norm_num
    rw [hset, csSup_singleton]; norm_num
  · have heq : boolCompleteDepol.apply ρ = boolCompleteDepol.apply σ := by
      rw [boolCompleteDepol_apply_of_density hρ, boolCompleteDepol_apply_of_density hσ]
    have hdist_eq : S.distortedState ρ = S.distortedState σ := by
      simp [QEMStrategy.distortedState_eq_tensorProd, S, heq]
    rw [hdist_eq, traceDistance_self]
    norm_num

/-- Helper: single-qubit dephasing-plus-depolarizing channel on `Bool` mapping
`τ ↦ ((1/4) τ_{00} + 3/8) |0⟩⟨0| + ((1/4) τ_{11} + 3/8) |1⟩⟨1|`, whose exact
generalized contraction coefficient with respect to `{(1/2) Z}` is `η = 1/4`. -/
private def prop2DephaseDepol : QuantumChannel Bool Bool :=
  { numKraus := 4
    kraus := fun j =>
      match j with
      | ⟨0, _⟩ => (Real.sqrt (5 / 8 : ℝ) : ℂ) • Matrix.single false false 1
      | ⟨1, _⟩ => (Real.sqrt (3 / 8 : ℝ) : ℂ) • Matrix.single true false 1
      | ⟨2, _⟩ => (Real.sqrt (3 / 8 : ℝ) : ℂ) • Matrix.single false true 1
      | ⟨3, _⟩ => (Real.sqrt (5 / 8 : ℝ) : ℂ) • Matrix.single true true 1
    trace_preserving := by
      have hs1 : (Real.sqrt (5 / 8 : ℝ) : ℂ) * (Real.sqrt (5 / 8 : ℝ) : ℂ) =
          (5 : ℂ) / 8 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
      have hs2 : (Real.sqrt (3 / 8 : ℝ) : ℂ) * (Real.sqrt (3 / 8 : ℝ) : ℂ) =
          (3 : ℂ) / 8 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
      rw [Fin.sum_univ_four]
      ext a b
      cases a <;> cases b <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.one_apply, Fintype.sum_bool,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_false, and_true,
          mul_zero, zero_mul, add_zero, zero_add, mul_one,
          Complex.star_def, Complex.conj_ofReal, map_zero, map_one, map_mul]
      · linear_combination hs1 + hs2
      · linear_combination hs2 + hs1 }

private theorem prop2DephaseDepol_apply_of_density {τ : Matrix Bool Bool ℂ}
    (hτ : IsDensityMatrix τ) :
    prop2DephaseDepol.apply τ = diagonal fun b : Bool =>
      if b then (((1 / 4 : ℝ) : ℂ) * τ true true + ((3 / 8 : ℝ) : ℂ))
      else (((1 / 4 : ℝ) : ℂ) * τ false false + ((3 / 8 : ℝ) : ℂ)) := by
  have htr : τ false false + τ true true = 1 := by
    simpa [Matrix.trace, Matrix.diag, add_comm] using hτ.trace_eq_one
  ext a b
  rw [QuantumChannel.apply_eq_sum]
  unfold prop2DephaseDepol
  rw [Fin.sum_univ_four]
  have hs1 : (Real.sqrt (5 / 8 : ℝ) : ℂ) * (Real.sqrt (5 / 8 : ℝ) : ℂ) =
      (5 : ℂ) / 8 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hs2 : (Real.sqrt (3 / 8 : ℝ) : ℂ) * (Real.sqrt (3 / 8 : ℝ) : ℂ) =
      (3 : ℂ) / 8 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  cases a <;> cases b <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.diagonal_apply, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, true_and,
      mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.star_def, Complex.conj_ofReal, map_zero, map_one, map_mul]
  · push_cast; linear_combination τ false false * hs1 + τ true true * hs2 + (3 / 8 : ℂ) * htr
  · push_cast; linear_combination τ false false * hs2 + τ true true * hs1 + (3 / 8 : ℂ) * htr

/-- **Counterexample for Proposition 2 when `∃ ρ₀ σ₀, D_𝕆(ρ₀, σ₀) > 2δ` is omitted**:
with `O = {(1/2) • Z}` (so `D_𝕆 ≤ 1 ≤ 2δ` everywhere), `δ = 1`, `ε = 1/100`, `N = 1`, and the
dephasing-plus-depolarizing channel `prop2DephaseDepol` whose exact generalized contraction
coefficient is `η^{𝔼,𝕆} = 1/4`, the constant-zero strategy achieves `(δ = 1, ε = 1/100)`-accuracy
on all density matrices and satisfies every hypothesis of Proposition 2 except the pure-state
separation condition, while `0 < 2 η δ = 1/2 < 1` and Proposition 2's RHS evaluates strictly above
`N = 1`. -/
theorem counterexample_prop2_without_large_separation :
    ∃ (S : QEMStrategy Bool 1) (states observables : Set (Matrix Bool Bool ℂ)) (δ ε : ℝ),
      (∀ τ, IsDensityMatrix τ ↔ τ ∈ states) ∧
      observables.Nonempty ∧
      (∃ B : ℝ, ∀ A ∈ observables, ∑ i, ∑ j, ‖A i j‖ ≤ B) ∧
      0 ≤ δ ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      S.AchievesAccuracy states observables δ ε ∧
      ¬ (∃ u v : EuclideanSpace ℂ Bool, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        2 * δ < obsDistinguishability observables (pureState v) (pureState u)) ∧
      BddAbove { r : ℝ | ∃ (n : Fin 1) (ρ : Matrix Bool Bool ℂ) (_ : ρ ∈ states)
        (σ : Matrix Bool Bool ℂ) (_ : σ ∈ states),
        0 < obsDistinguishability observables ρ σ ∧
          r = traceDistance ((S.noise n).apply ρ) ((S.noise n).apply σ) /
            obsDistinguishability observables ρ σ } ∧
      0 < 2 * generalizedContraction S.noise states observables * δ ∧
      2 * generalizedContraction S.noise states observables * δ < 1 ∧
      generalizedContraction S.noise states observables = 1 / 4 ∧
      (1 : ℝ) < Real.logb 2 (1 / (4 * ε * (1 - ε))) /
        Real.logb 2 (1 / (1 - 2 * generalizedContraction S.noise states observables * δ) ^ 2) := by
  let Z : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 1
  let A₀ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • Z
  let ρ₀ : Matrix Bool Bool ℂ := diagonal fun b => if b then 0 else 1
  let σ₀ : Matrix Bool Bool ℂ := diagonal fun b => if b then 1 else 0
  have hρ₀ : IsDensityMatrix ρ₀ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num,
      by simp [ρ₀, trace_diagonal]⟩
  have hσ₀ : IsDensityMatrix σ₀ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num,
      by simp [σ₀, trace_diagonal]⟩
  let constZeroM : POVM (Fin 1) (Fin 1 → Bool) :=
    { effect := fun _ => 1
      posSemidef := fun _ => Matrix.PosSemidef.one
      sum_effect := by simp }
  let constZero : TrailingProcess Bool 1 := TrailingProcess.ofFinitePOVM constZeroM (fun _ => 0)
  let S : QEMStrategy Bool 1 :=
    { noise := fun _ => prop2DephaseDepol, process := fun _ => constZero }
  have hexpA₀ : ∀ τ : Matrix Bool Bool ℂ, IsDensityMatrix τ →
      expVal A₀ τ = (τ false false).re - 1 / 2 := fun τ hτ => by
    have htr : (τ false false).re + (τ true true).re = 1 := by
      have := congrArg Complex.re hτ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have h1 : expVal A₀ τ = (1 / 2 : ℝ) * ((τ false false).re - (τ true true).re) := by
      simp [expVal_eq_trace_re, A₀, Z, Matrix.trace, Matrix.diag, Matrix.mul_apply]; ring
    linarith
  have hexpA₀_bound : ∀ τ : Matrix Bool Bool ℂ, IsDensityMatrix τ → |expVal A₀ τ| ≤ 1 / 2 :=
    fun τ hτ => by
    have hp0 : 0 ≤ (τ false false).re :=
      (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := false))).1
    have hp1 : 0 ≤ (τ true true).re :=
      (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := true))).1
    have htr : (τ false false).re + (τ true true).re = 1 := by
      have := congrArg Complex.re hτ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    rw [hexpA₀ τ hτ, abs_le]
    constructor <;> linarith
  have hdistA₀ : ∀ ρ σ : Matrix Bool Bool ℂ, IsDensityMatrix ρ → IsDensityMatrix σ →
      obsDistinguishability {A₀} ρ σ = |expVal A₀ ρ - expVal A₀ σ| := fun ρ σ _ _ => by
    rw [obsDistinguishability_eq_sSup]
    have hset : { r : ℝ | ∃ A ∈ ({A₀} : Set _), r = |expVal A ρ - expVal A σ| } =
        {|expVal A₀ ρ - expVal A₀ σ|} := by ext r; simp
    rw [hset, csSup_singleton]
  have htd_eq : ∀ ρ σ : Matrix Bool Bool ℂ, IsDensityMatrix ρ → IsDensityMatrix σ →
      traceDistance (prop2DephaseDepol.apply ρ) (prop2DephaseDepol.apply σ) =
        (1 / 4 : ℝ) * obsDistinguishability {A₀} ρ σ := by
    intro ρ σ hρ hσ
    rw [prop2DephaseDepol_apply_of_density hρ, prop2DephaseDepol_apply_of_density hσ,
      hdistA₀ ρ σ hρ hσ, hexpA₀ ρ hρ, hexpA₀ σ hσ]
    have htrρ : (ρ false false).re + (ρ true true).re = 1 := by
      have := congrArg Complex.re hρ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have htrσ : (σ false false).re + (σ true true).re = 1 := by
      have := congrArg Complex.re hσ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have hρ0_im : (ρ false false).im = 0 :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := false))).2.symm
    have hρ1_im : (ρ true true).im = 0 :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := true))).2.symm
    have hσ0_im : (σ false false).im = 0 :=
      (Complex.nonneg_iff.mp (hσ.posSemidef.diag_nonneg (i := false))).2.symm
    have hσ1_im : (σ true true).im = 0 :=
      (Complex.nonneg_iff.mp (hσ.posSemidef.diag_nonneg (i := true))).2.symm
    set d : ℝ := (ρ false false).re - (σ false false).re
    have hdiff : (diagonal fun b : Bool =>
          if b then (((1 / 4 : ℝ) : ℂ) * ρ true true + ((3 / 8 : ℝ) : ℂ))
          else (((1 / 4 : ℝ) : ℂ) * ρ false false + ((3 / 8 : ℝ) : ℂ))) -
        (diagonal fun b : Bool =>
          if b then (((1 / 4 : ℝ) : ℂ) * σ true true + ((3 / 8 : ℝ) : ℂ))
          else (((1 / 4 : ℝ) : ℂ) * σ false false + ((3 / 8 : ℝ) : ℂ))) =
        diagonal fun b : Bool =>
          if b then ((-(1 / 4 * d) : ℝ) : ℂ) else (((1 / 4 * d) : ℝ) : ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        cases a
        · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Bool.false_eq_true, ↓reduceIte]
          apply Complex.ext <;> simp [d, hρ0_im, hσ0_im]; ring
        · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ↓reduceIte]
          apply Complex.ext <;> simp [d, hρ1_im, hσ1_im]; linarith
      · simp [hab]
    unfold traceDistance
    rw [hdiff]
    have htn : (diagonal fun b : Bool =>
        if b then ((-(1 / 4 * d) : ℝ) : ℂ) else (((1 / 4 * d) : ℝ) : ℂ)).traceNorm =
        2 * |(1 / 4 : ℝ) * d| := by
      have hD_eq : (diagonal fun b : Bool =>
          if b then ((-(1 / 4 * d) : ℝ) : ℂ) else (((1 / 4 * d) : ℝ) : ℂ)) =
          (((1 / 4 * d : ℝ) : ℂ)) • Z := by
        ext a b; by_cases hab : a = b
        · subst hab; cases a <;> simp [Z]
        · simp [Matrix.diagonal_apply_ne _ hab, Z]
      have hZZ : Zᴴ * Z = 1 := by
        ext a b; cases a <;> cases b <;> simp [Z, Matrix.mul_apply]
      have hZ_tn : Z.traceNorm = 2 := by
        unfold Matrix.traceNorm
        rw [hZZ, CFC.sqrt_one, Matrix.trace_one, Fintype.card_bool]
        norm_num
      rw [hD_eq, Matrix.traceNorm_smul, hZ_tn, Complex.norm_real, Real.norm_eq_abs]; ring
    rw [htn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hd_eq : ((ρ false false).re - 1 / 2) - ((σ false false).re - 1 / 2) = d := by
      dsimp [d]; ring
    rw [hd_eq]; ring
  have hset_contr :
      { r : ℝ | ∃ (n : Fin 1) (ρ : Matrix Bool Bool ℂ) (_ : ρ ∈ { τ | IsDensityMatrix τ })
        (σ : Matrix Bool Bool ℂ) (_ : σ ∈ { τ | IsDensityMatrix τ }),
        0 < obsDistinguishability {A₀} ρ σ ∧
          r = traceDistance ((S.noise n).apply ρ) ((S.noise n).apply σ) /
            obsDistinguishability {A₀} ρ σ } = {1 / 4} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, ρ, hρ, σ, hσ, hpos, rfl⟩
      simp only [S]
      rw [htd_eq ρ σ hρ hσ, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
    · rintro rfl
      refine ⟨0, ρ₀, hρ₀, σ₀, hσ₀, ?_, ?_⟩
      · rw [hdistA₀ ρ₀ σ₀ hρ₀ hσ₀, hexpA₀ ρ₀ hρ₀, hexpA₀ σ₀ hσ₀]; simp [ρ₀, σ₀]
      · simp only [S]
        have hpos : 0 < obsDistinguishability {A₀} ρ₀ σ₀ := by
          rw [hdistA₀ ρ₀ σ₀ hρ₀ hσ₀, hexpA₀ ρ₀ hρ₀, hexpA₀ σ₀ hσ₀]; simp [ρ₀, σ₀]
        rw [htd_eq ρ₀ σ₀ hρ₀ hσ₀, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  have hη_eq : generalizedContraction S.noise { τ | IsDensityMatrix τ } {A₀} = 1 / 4 := by
    rw [generalizedContraction_eq_sSup, hset_contr, csSup_singleton]
  have hη_bdd : BddAbove { r : ℝ | ∃ (n : Fin 1) (ρ : Matrix Bool Bool ℂ)
      (_ : ρ ∈ { τ | IsDensityMatrix τ }) (σ : Matrix Bool Bool ℂ)
      (_ : σ ∈ { τ | IsDensityMatrix τ }),
      0 < obsDistinguishability {A₀} ρ σ ∧
        r = traceDistance ((S.noise n).apply ρ) ((S.noise n).apply σ) /
          obsDistinguishability {A₀} ρ σ } := by
    rw [hset_contr]; exact bddAbove_singleton
  refine ⟨S, { τ | IsDensityMatrix τ }, {A₀}, 1, 1 / 100,
    fun _ => Iff.rfl, ⟨A₀, rfl⟩, ⟨1, fun A hA => by
      have : A = A₀ := hA; subst this
      simp [A₀, Z]; norm_num⟩,
    by norm_num, by norm_num, by norm_num, ?_, ?_, hη_bdd,
    by rw [hη_eq]; norm_num, by rw [hη_eq]; norm_num, hη_eq, ?_⟩
  · intro τ hτ A hA
    have hAA : A = A₀ := hA
    subst hAA
    have hτ_dm : IsDensityMatrix (S.distortedState τ) := S.isDensityMatrix_distortedState hτ
    have hexp_le : |expVal A₀ τ| ≤ 1 := (hexpA₀_bound τ hτ).trans (by norm_num)
    change (1 : ℝ) - 1 / 100 ≤ constZero.probWithin (S.distortedState τ) (expVal A₀ τ) 1
    rw [show constZero = TrailingProcess.ofFinitePOVM constZeroM (fun _ => 0) from rfl,
      TrailingProcess.probWithin_ofFinitePOVM]
    have hfilt : (Finset.univ.filter fun k : Fin 1 =>
        |expVal A₀ τ - (0 : ℝ)| ≤ 1) = Finset.univ := by
      ext k; simp [hexp_le]
    rw [hfilt, constZeroM.sum_densityProb _, hτ_dm.trace_eq_one, Complex.one_re]
    norm_num
  · rintro ⟨u, v, hu, hv, hgt⟩
    have hdu := isDensityMatrix_pureState hv
    have hdv := isDensityMatrix_pureState hu
    rw [hdistA₀ (pureState v) (pureState u) hdu hdv] at hgt
    have htri : |expVal A₀ (pureState v) - expVal A₀ (pureState u)| ≤
        |expVal A₀ (pureState v)| + |expVal A₀ (pureState u)| := abs_sub _ _
    linarith [hexpA₀_bound (pureState v) hdu, hexpA₀_bound (pureState u) hdv]
  · rw [hη_eq]
    have hnum : 1 - 2 * (1 / 4 : ℝ) * 1 = 1 / 2 := by norm_num
    rw [hnum]
    have hden_eq : Real.logb 2 (1 / (1 / 2 : ℝ) ^ 2) = 2 := by
      have h4 : (1 / (1 / 2 : ℝ) ^ 2) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [hden_eq, one_lt_div (by norm_num : (0 : ℝ) < 2)]
    have hgt4 : (2 : ℝ) ^ (2 : ℕ) < 1 / (4 * (1 / 100 : ℝ) * (1 - 1 / 100)) := by norm_num
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt4
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    linarith

end Papers.arxiv_2208_09178

end

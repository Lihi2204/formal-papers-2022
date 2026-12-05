module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Gilles Mordant, "Extrema
   of multinomial assignment process", arXiv:2209.05028, https://arxiv.org/abs/2209.05028.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05028.Defs
public import Papers.arxiv_2209_05028.BinomialAndGreedy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quasi-Gaussian Regime for Multinomial Assignment Extrema (Theorem 1)

Formalization under standard Lean axioms of Theorem 1 of Mikhail
Lifshits and Gilles Mordant, *Extrema of multinomial assignment process* (`arXiv:2209.05028v1`):

1. **Row-extrema comparison and logarithmic-growth helpers**:
   canonical reduction of `prefixSup n v X` and `prefixInf n v X` to `Finset.univ.sup'` and
   `Finset.univ.inf'` on `Fin v`, negative association of row prefixes under
   `multinomialMatrixMeasure`, row-permutation invariance of row-extrema expectations, and
   upper/lower bounds on `E[maxAssignment]` and `E[minAssignment]` via row extrema.
2. **Quasi-Gaussian regime (Theorem 1, )**:
   under $m_n p_n / \log n \to \infty$ (`\eqref{subgaussian}`),
   `tendsto_integral_prefixSup_div_quasiGaussian`,
   `tendsto_integral_prefixInf_div_quasiGaussian`,
   `tendsto_integral_maxAssignment_div_quasiGaussian`, and
   `tendsto_integral_minAssignment_div_quasiGaussian` prove that both
   $\mathbb{E}[\max_\sigma \sum_i X_{i, \sigma(i)}]$ and
   $\mathbb{E}[\min_\sigma \sum_i X_{i, \sigma(i)}]$ are asymptotic to $m_n / n$, together with
   `HasMultinomialMatrixLaw` counterparts and the concrete non-vacuity witness
   `witness_quasiGaussian`.

## Main declarations

* `tendsto_integral_prefixSup_div_quasiGaussian`
* `tendsto_integral_prefixInf_div_quasiGaussian`
* `tendsto_integral_maxAssignment_div_quasiGaussian`
* `tendsto_integral_minAssignment_div_quasiGaussian`
* `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiGaussian`
* `HasMultinomialMatrixLaw.tendsto_integral_minAssignment_div_quasiGaussian`
* `witness_quasiGaussian`

## Source correspondence

- `main.tex`, Section 1.1 (, lines 154–170)
  and Section 2 (lines 327–433): `tendsto_integral_prefixSup_div_quasiGaussian`,
  `tendsto_integral_prefixInf_div_quasiGaussian`,
  `tendsto_integral_maxAssignment_div_quasiGaussian`,
  `tendsto_integral_minAssignment_div_quasiGaussian`,
  `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiGaussian`,
  `HasMultinomialMatrixLaw.tendsto_integral_minAssignment_div_quasiGaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Shared row-extrema and asymptotics helpers -/

section SharedHelpers

lemma fin_univ_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma prefixSup_eq_finset_sup' {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (X : Fin n → Fin n → ℕ) :
    prefixSup n v X = Finset.univ.sup' (fin_univ_nonempty hv1)
      (fun j : Fin v ↦ X ⟨0, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn⟩) := by
  rw [prefixSup_eq_sup' hv1 hvn]; refine le_antisymm ?_ ?_
  · exact Finset.sup'_le (rowPrefixFinset_nonempty (by omega) hvn) _ fun j hj ↦
      Finset.le_sup' (fun k : Fin v ↦ X ⟨0, by omega⟩ ⟨k.1, lt_of_lt_of_le k.2 hvn⟩)
        (Finset.mem_univ (⟨j.1, mem_rowPrefixFinset_iff.mp hj⟩ : Fin v))
  · exact Finset.sup'_le (fin_univ_nonempty hv1) _ fun k _ ↦
      Finset.le_sup' (fun j : Fin n ↦ X ⟨0, by omega⟩ j) (mem_rowPrefixFinset_iff.mpr k.2)

lemma prefixInf_eq_finset_inf' {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (X : Fin n → Fin n → ℕ) :
    prefixInf n v X = Finset.univ.inf' (fin_univ_nonempty hv1)
      (fun j : Fin v ↦ X ⟨0, by omega⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn⟩) := by
  rw [prefixInf_eq_inf' hv1 hvn]; refine le_antisymm ?_ ?_
  · exact Finset.le_inf' (fin_univ_nonempty hv1) _ fun k _ ↦
      Finset.inf'_le (fun j : Fin n ↦ X ⟨0, by omega⟩ j) (mem_rowPrefixFinset_iff.mpr k.2)
  · exact Finset.le_inf' (rowPrefixFinset_nonempty (by omega) hvn) _ fun j hj ↦
      Finset.inf'_le (fun k : Fin v ↦ X ⟨0, by omega⟩ ⟨k.1, lt_of_lt_of_le k.2 hvn⟩)
        (Finset.mem_univ (⟨j.1, mem_rowPrefixFinset_iff.mp hj⟩ : Fin v))

lemma prefixSup_eq_univ_sup' {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Fin n → ℕ) :
    prefixSup n n X = Finset.univ.sup' (fin_univ_nonempty hn) (fun j : Fin n ↦ X ⟨0, hn⟩ j) :=
  prefixSup_eq_finset_sup' hn le_rfl X

lemma prefixInf_eq_univ_inf' {n : ℕ} (hn : 1 ≤ n) (X : Fin n → Fin n → ℕ) :
    prefixInf n n X = Finset.univ.inf' (fin_univ_nonempty hn) (fun j : Fin n ↦ X ⟨0, hn⟩ j) :=
  prefixInf_eq_finset_inf' hn le_rfl X

lemma isNegAssociated_rowPrefix_multinomialMatrixMeasure (m : ℕ) {n v : ℕ}
    (hn : 1 ≤ n) (hvn : v ≤ n) :
    IsNegAssociated (fun (j : Fin v) (X : Fin n → Fin n → ℕ) ↦
      X ⟨0, hn⟩ ⟨j.1, lt_of_lt_of_le j.2 hvn⟩) (multinomialMatrixMeasure m n) :=
  IsNegAssociated.reindex (isNegAssociated_row_multinomialMatrixMeasure m ⟨0, hn⟩)
    (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))

lemma integral_entry_zero_multinomialMatrixMeasure (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, (X ⟨0, hn⟩ ⟨0, hn⟩ : ℝ) ∂multinomialMatrixMeasure m n =
      (m : ℝ) * (matrixCellProb n : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, matrixCellProb n) Bin(m, matrixCellProb n) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [integral_of_hasLaw_binomial (hcast.fun_comp (hasLaw_eval_multinomialMatrixMeasure m _ _)),
    mul_comm]

lemma integral_entry_zero_le_integral_prefixSup (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (m : ℝ) * (matrixCellProb n : ℝ) ≤
      ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure m n := by
  rw [← integral_entry_zero_multinomialMatrixMeasure m hn]
  refine integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _) fun X ↦ Nat.cast_le.mpr ?_
  rw [prefixSup_eq_univ_sup' hn]; exact Finset.le_sup' (fun j ↦ X ⟨0, hn⟩ j) (Finset.mem_univ _)

lemma integral_prefixInf_le_integral_entry_zero (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure m n ≤
      (m : ℝ) * (matrixCellProb n : ℝ) := by
  rw [← integral_entry_zero_multinomialMatrixMeasure m hn]
  exact integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _)
    fun X ↦ Nat.cast_le.mpr (prefixInf_le_entry_zero hn le_rfl X)

lemma integral_row_eq_row_zero (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin n → ℕ) → ℝ) (i : Fin n) :
    ∫ X, g (X i) ∂multinomialMatrixMeasure m n =
      ∫ X, g (X ⟨0, hn⟩) ∂multinomialMatrixMeasure m n := by
  let swapMat : (Fin n → Fin n → ℕ) → (Fin n → Fin n → ℕ) :=
    fun X r j ↦ X (Equiv.swap ⟨0, hn⟩ i r) (Equiv.refl (Fin n) j)
  have hmap := map_perm_multinomialMatrixMeasure m n (Equiv.swap ⟨0, hn⟩ i) (Equiv.refl (Fin n))
  have hint : AEStronglyMeasurable (fun X : Fin n → Fin n → ℕ ↦ g (X ⟨0, hn⟩))
      ((multinomialMatrixMeasure m n).map swapMat) :=
    (Measurable.of_discrete :
      Measurable fun X : Fin n → Fin n → ℕ ↦ g (X ⟨0, hn⟩)).aestronglyMeasurable
  have hcomp := (integral_map (Measurable.of_discrete : Measurable swapMat).aemeasurable hint).symm
  rw [hmap] at hcomp
  exact (integral_congr_ae (Eventually.of_forall fun X ↦ by simp [swapMat])).trans hcomp

lemma integral_maxAssignment_le_mul_integral_prefixSup (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X, maxAssignment X ∂multinomialMatrixMeasure m n ≤
      (n : ℝ) * ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure m n := by
  have hne := fin_univ_nonempty hn
  have hrow (i : Fin n) :
      ∫ X, Finset.univ.sup' hne (fun j ↦ (X i j : ℝ)) ∂multinomialMatrixMeasure m n =
        ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure m n := by
    rw [integral_row_eq_row_zero m hn (fun r ↦ Finset.univ.sup' hne (fun j ↦ (r j : ℝ))) i]
    exact integral_congr_ae (Eventually.of_forall fun X ↦ by
      dsimp only; rw [prefixSup_eq_univ_sup' hn, cast_finset_sup_nat])
  exact (integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _) (maxAssignment_le_sum_rowMax hne)).trans_eq
    (by rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_multinomialMatrixMeasure m n _]
        simp [hrow])

lemma mul_integral_prefixInf_le_integral_minAssignment (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure m n ≤
      ∫ X, minAssignment X ∂multinomialMatrixMeasure m n := by
  have hne := fin_univ_nonempty hn
  have hrow (i : Fin n) :
      ∫ X, Finset.univ.inf' hne (fun j ↦ (X i j : ℝ)) ∂multinomialMatrixMeasure m n =
        ∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure m n := by
    rw [integral_row_eq_row_zero m hn (fun r ↦ Finset.univ.inf' hne (fun j ↦ (r j : ℝ))) i]
    exact integral_congr_ae (Eventually.of_forall fun X ↦ by
      dsimp only; rw [prefixInf_eq_univ_inf' hn, cast_finset_inf_nat])
  refine Eq.trans_le ?_ (integral_mono (integrable_multinomialMatrixMeasure m n _)
    (integrable_multinomialMatrixMeasure m n _) (sum_rowMin_le_minAssignment hne))
  rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_multinomialMatrixMeasure m n _]
  simp [hrow]

private lemma tendsto_log_natCast_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_matrixCellProb_mul_log_zero :
    Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) * Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_one, Function.comp_def] using
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine (by simpa using h1.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [coe_matrixCellProb_of_one_le hn, sq, mul_inv]; ring

lemma tendsto_log_floor_mul_div_log {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ Real.log (⌊θ * (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog_top := tendsto_log_natCast_atTop
  have h_lim (a : ℝ) : Tendsto (fun n : ℕ ↦ Real.log a / Real.log (n : ℝ) + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log a)).div_atTop hlog_top).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_lim (θ / 2)) (h_lim θ) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / θ)] with n hn1 hlog1 hnθ
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h2_le : 2 ≤ θ * (n : ℝ) := by have := (div_le_iff₀ hθ).mp hnθ; linarith
    have hhalf_le : (θ / 2) * (n : ℝ) ≤ (⌊θ * (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (θ * (n : ℝ)); linarith
    have hlog_le : Real.log (θ / 2) + Real.log (n : ℝ) ≤ Real.log (⌊θ * (n : ℝ)⌋₊ : ℝ) := by
      rw [← Real.log_mul (by positivity) hnr_pos.ne']
      exact Real.log_le_log (by positivity) hhalf_le
    exact ((div_add_same hlog_pos.ne').symm).trans_le
      (div_le_div_of_nonneg_right hlog_le hlog_pos.le)
  · filter_upwards [eventually_ge_atTop 1, hlog_top.eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / θ)] with n hn1 hlog1 hnθ
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1_le : 1 ≤ θ * (n : ℝ) := by have := (div_le_iff₀ hθ).mp hnθ; linarith
    have hfl_pos : 0 < (⌊θ * (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mp (Nat.le_floor (by exact_mod_cast h1_le)))
    have hlog_le : Real.log (⌊θ * (n : ℝ)⌋₊ : ℝ) ≤ Real.log θ + Real.log (n : ℝ) := by
      rw [← Real.log_mul hθ.ne' hnr_pos.ne']
      exact Real.log_le_log hfl_pos (Nat.floor_le (by positivity))
    exact (div_le_div_of_nonneg_right hlog_le hlog_pos.le).trans_eq (div_add_same hlog_pos.ne')

lemma eventually_floor_mul_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊η * (n : ℝ)⌋₊ ∧ ⌊η * (n : ℝ)⌋₊ ≤ n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / η)] with n hnη
  have h1 : (1 : ℝ) ≤ η * (n : ℝ) := by have := (div_le_iff₀ hη0).mp hnη; linarith
  refine ⟨Nat.le_floor (by exact_mod_cast h1), ?_⟩
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ η * (n : ℝ))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hη1.le)

lemma eventually_witness_floor_sandwich (A : ℝ) (k : ℕ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      A * (Real.log (n : ℝ)) ^ k / Real.log (n : ℝ) -
        1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        (⌊A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k⌋₊ : ℝ) *
          (matrixCellProb n : ℝ) / Real.log (n : ℝ) ∧
      (⌊A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k⌋₊ : ℝ) *
        (matrixCellProb n : ℝ) / Real.log (n : ℝ) ≤
        A * (Real.log (n : ℝ)) ^ k / Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, tendsto_log_natCast_atTop.eventually_ge_atTop 1]
    with n hn hlog1
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlt := Nat.sub_one_lt_floor (A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k)
  have hfl := Nat.floor_le (by positivity : 0 ≤ A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k)
  rw [coe_matrixCellProb_of_one_le hn1]
  refine ⟨?_, ?_⟩
  · calc A * (Real.log (n : ℝ)) ^ k / Real.log (n : ℝ) -
          1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))
        = (A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k - 1) * ((n : ℝ) ^ 2)⁻¹ / Real.log (n : ℝ) := by
          field_simp [hnr_pos.ne', hlog_pos.ne']
      _ ≤ (⌊A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k⌋₊ : ℝ) *
            ((n : ℝ) ^ 2)⁻¹ / Real.log (n : ℝ) := by gcongr
  · calc (⌊A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k⌋₊ : ℝ) * ((n : ℝ) ^ 2)⁻¹ / Real.log (n : ℝ)
        ≤ (A * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ k) * ((n : ℝ) ^ 2)⁻¹ / Real.log (n : ℝ) := by
          gcongr
      _ = A * (Real.log (n : ℝ)) ^ k / Real.log (n : ℝ) := by
          field_simp [hnr_pos.ne', hlog_pos.ne']

end SharedHelpers

/-! ### Quasi-Gaussian regime (Theorem 1, ) -/

section QuasiGaussianRegime

private lemma integral_prefixSup_le_of_pos {m n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ) :
    ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure m n ≤
      (Real.log (n : ℝ) + (m : ℝ) * (matrixCellProb n : ℝ) * (Real.exp γ - 1) + 1) / γ := by
  let P := multinomialMatrixMeasure m n; let p := matrixCellProb n
  let t : ℝ := (Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp γ - 1)) / γ
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hne := fin_univ_nonempty hn
  have htail (u : ℝ) (_hu : 0 < u) :
      P.real {X | t + u ≤ (prefixSup n n X : ℝ)} ≤ 1 * Real.exp (-γ * u) := by
    rw [show {X : Fin n → Fin n → ℕ | t + u ≤ (prefixSup n n X : ℝ)} =
        {X | t + u ≤ Finset.univ.sup' hne (fun j : Fin n ↦ (X ⟨0, hn⟩ j : ℝ))} by
      ext X; simp only [Set.mem_ofPred_eq, prefixSup_eq_univ_sup' hn, cast_finset_sup_nat]]
    refine (measureReal_sup'_ge_le_mul_binomial hne
      (fun j ↦ hasLaw_eval_multinomialMatrixMeasure m ⟨0, hn⟩ j) (t + u)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (binomial_real_ge_le_exp_poisson m p hγ.le (t + u)) hnr_pos.le).trans_eq ?_
    have hexp : (m : ℝ) * (p : ℝ) * (Real.exp γ - 1) - γ * (t + u) =
        -Real.log (n : ℝ) + (-γ * u) := by dsimp only [t]; field_simp [hγ.ne']; ring
    rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_log hnr_pos,
      mul_inv_cancel_left₀ hnr_pos.ne', one_mul]
  exact (integral_le_add_div_of_tail_le_exp
    (integrable_multinomialMatrixMeasure m n _) zero_le_one hγ htail).trans_eq
    (by dsimp only [t]; ring)

private lemma sub_le_integral_prefixInf_of_pos {m n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ) :
    -(Real.log (n : ℝ) + (m : ℝ) * (matrixCellProb n : ℝ) * (Real.exp (-γ) - 1) + 1) / γ ≤
      ∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure m n := by
  let P := multinomialMatrixMeasure m n; let p := matrixCellProb n
  let t : ℝ := (Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp (-γ) - 1)) / γ
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hne := fin_univ_nonempty hn
  have htail (u : ℝ) (_hu : 0 < u) :
      P.real {X | t + u ≤ -(prefixInf n n X : ℝ)} ≤ 1 * Real.exp (-γ * u) := by
    rw [show {X : Fin n → Fin n → ℕ | t + u ≤ -(prefixInf n n X : ℝ)} =
        {X | Finset.univ.inf' hne (fun j : Fin n ↦ (X ⟨0, hn⟩ j : ℝ)) ≤ -t - u} by
      ext X; simp only [Set.mem_ofPred_eq, prefixInf_eq_univ_inf' hn, cast_finset_inf_nat]
      constructor <;> intro h <;> linarith]
    refine (measureReal_inf'_le_le_mul_binomial hne
      (fun j ↦ hasLaw_eval_multinomialMatrixMeasure m ⟨0, hn⟩ j) (-t - u)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (binomial_real_le_le_exp_poisson m p hγ.le (-t - u)) hnr_pos.le).trans_eq ?_
    have hexp : (m : ℝ) * (p : ℝ) * (Real.exp (-γ) - 1) + γ * (-t - u) =
        -Real.log (n : ℝ) + (-γ * u) := by dsimp only [t]; field_simp [hγ.ne']; ring
    rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_log hnr_pos,
      mul_inv_cancel_left₀ hnr_pos.ne', one_mul]
  have hle := integral_le_add_div_of_tail_le_exp
    (integrable_multinomialMatrixMeasure m n fun X ↦ -(prefixInf n n X : ℝ))
    zero_le_one hγ htail
  rw [integral_neg] at hle
  have hrew : -(t + 1 / γ) =
      -(Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp (-γ) - 1) + 1) / γ := by
    dsimp only [t]; ring
  linarith

private lemma tendsto_exp_sub_one_div_zero :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [Real.exp_zero, div_eq_inv_mul] using (Real.hasDerivAt_exp 0).tendsto_slope_zero

private lemma tendsto_one_sub_exp_neg_div_zero :
    Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_neg.tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
      (eventually_nhdsWithin_of_forall fun _ hx ↦ neg_ne_zero.mpr hx)
  exact (tendsto_exp_sub_one_div_zero.comp hneg).congr fun x ↦ by
    simp only [Function.comp_apply]; ring

private def quasiGaussianGamma (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.sqrt (2 / ((m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)))

private lemma eventually_pos_quasiGaussian {m : ℕ → ℕ}
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧ 0 < (m n : ℝ) * (matrixCellProb n : ℝ) ∧
        0 < (m n : ℝ) / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, tendsto_log_natCast_atTop.eventually_ge_atTop 1,
    hmp.eventually_gt_atTop 0] with n hn hlog1 hLn
  have hmp_pos : 0 < (m n : ℝ) * (matrixCellProb n : ℝ) :=
    (div_pos_iff_of_pos_right (by linarith)).mp hLn
  have hmp_pos' := hmp_pos; rw [coe_matrixCellProb_of_one_le (by omega)] at hmp_pos'
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := pos_of_mul_pos_left hmp_pos' (by positivity)
  exact ⟨hn, hlog1, hmp_pos, by positivity⟩

private lemma tendsto_quasiGaussian_gamma_aux {m : ℕ → ℕ}
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    (∀ᶠ n : ℕ in atTop, 0 < quasiGaussianGamma m n) ∧
      Tendsto (quasiGaussianGamma m) atTop (𝓝[≠] 0) ∧
      Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ))))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        1 / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ))))
        atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun n ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)
  have hlog_top := tendsto_log_natCast_atTop
  have hL_pos : ∀ᶠ n : ℕ in atTop, 0 < L n := hmp.eventually_gt_atTop 0
  have hγ_tendsto : Tendsto (quasiGaussianGamma m) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ Real.sqrt (2 / L n)) atTop (𝓝 0)
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hmp)
  have hγ_pos : ∀ᶠ n : ℕ in atTop, 0 < quasiGaussianGamma m n :=
    hL_pos.mono fun _ hn ↦ Real.sqrt_pos.mpr (by positivity)
  have hγ_nhds : Tendsto (quasiGaussianGamma m) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tendsto
      (hγ_pos.mono fun _ h ↦ h.ne')
  have hterm1 : Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ))))
      atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop zero_lt_two hmp))).congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1, hL_pos] with n hlog1 hLn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hmp_eq : (m n : ℝ) * (matrixCellProb n : ℝ) = L n * Real.log (n : ℝ) := by
      dsimp only [L]; field_simp [hlog_pos.ne']
    have hsqrt_eq : Real.sqrt (2 / L n) * L n = Real.sqrt (2 * L n) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hLn.ne']
    dsimp only [quasiGaussianGamma]
    rw [hmp_eq, mul_div_cancel_right₀ (L n) hlog_pos.ne']
    change 1 / Real.sqrt (2 * L n) = _
    rw [← hsqrt_eq]; field_simp [hlog_pos.ne']
  have hterm3 : Tendsto (fun n : ℕ ↦
      1 / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ))))
      atTop (𝓝 0) := by
    refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_top).mul hterm1 :
      Tendsto (fun n : ℕ ↦ (1 / Real.log (n : ℝ)) * (Real.log (n : ℝ) /
        (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ)))))
        atTop (𝓝 0)).congr' ?_
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
    field_simp [hlog_ne]
  exact ⟨hγ_pos, hγ_nhds, hterm1, hterm3⟩

/-- **Quasi-Gaussian row maximum asymptotics (`\eqref{subgaussian}`)**:
if `m_n p_n / log n → ∞`, then `E[max_j X_{0j}] / (m_n p_n) → 1`. -/
theorem tendsto_integral_prefixSup_div_quasiGaussian {m : ℕ → ℕ}
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
        ((m n : ℝ) * (matrixCellProb n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨hγ_pos, hγ_nhds, hterm1, hterm3⟩ := tendsto_quasiGaussian_gamma_aux hmp
  have h_upper : Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ))) +
        (Real.exp (quasiGaussianGamma m n) - 1) / quasiGaussianGamma m n +
        1 / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ)))) atTop (𝓝 1) := by
    simpa using (hterm1.add (tendsto_exp_sub_one_div_zero.comp hγ_nhds)).add hterm3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_pos_quasiGaussian hmp] with n ⟨hn, _, hmp_pos, _⟩
    exact (one_le_div hmp_pos).mpr (integral_entry_zero_le_integral_prefixSup (m n) (by omega))
  · filter_upwards [eventually_pos_quasiGaussian hmp, hγ_pos] with n ⟨hn, _, hmp_pos, _⟩ hγn
    have hm_ne : (m n : ℝ) ≠ 0 := left_ne_zero_of_mul hmp_pos.ne'
    have hp_ne : (matrixCellProb n : ℝ) ≠ 0 := right_ne_zero_of_mul hmp_pos.ne'
    refine (div_le_div_of_nonneg_right
      (integral_prefixSup_le_of_pos (m := m n) (by omega) hγn) hmp_pos.le).trans_eq ?_
    field_simp [hγn.ne', hm_ne, hp_ne]

/-- **Quasi-Gaussian row minimum asymptotics (`\eqref{subgaussian}`)**:
if `m_n p_n / log n → ∞`, then `E[min_j X_{0j}] / (m_n p_n) → 1`. -/
theorem tendsto_integral_prefixInf_div_quasiGaussian {m : ℕ → ℕ}
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (prefixInf n n X : ℝ) ∂multinomialMatrixMeasure (m n) n) /
        ((m n : ℝ) * (matrixCellProb n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨hγ_pos, hγ_nhds, hterm1, hterm3⟩ := tendsto_quasiGaussian_gamma_aux hmp
  have h_lower : Tendsto (fun n : ℕ ↦
      -Real.log (n : ℝ) / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ))) +
        (1 - Real.exp (-quasiGaussianGamma m n)) / quasiGaussianGamma m n -
        1 / (quasiGaussianGamma m n * ((m n : ℝ) * (matrixCellProb n : ℝ)))) atTop (𝓝 1) := by
    simpa [neg_div] using
      (hterm1.neg.add (tendsto_one_sub_exp_neg_div_zero.comp hγ_nhds)).sub hterm3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_pos_quasiGaussian hmp, hγ_pos] with n ⟨hn, _, hmp_pos, _⟩ hγn
    have hm_ne : (m n : ℝ) ≠ 0 := left_ne_zero_of_mul hmp_pos.ne'
    have hp_ne : (matrixCellProb n : ℝ) ≠ 0 := right_ne_zero_of_mul hmp_pos.ne'
    refine Eq.trans_le ?_ (div_le_div_of_nonneg_right
      (sub_le_integral_prefixInf_of_pos (m := m n) (by omega) hγn) hmp_pos.le)
    field_simp [hγn.ne', hm_ne, hp_ne]; ring
  · filter_upwards [eventually_pos_quasiGaussian hmp] with n ⟨hn, _, hmp_pos, _⟩
    exact (div_le_one hmp_pos).mpr (integral_prefixInf_le_integral_entry_zero (m n) (by omega))

/-- **Theorem 1 (, maximum)**: under `m_n p_n / log n → ∞`,
`E[max_σ ∑_i X_{i, σ(i)}] / (m_n / n) → 1`. -/
theorem tendsto_integral_maxAssignment_div_quasiGaussian {m : ℕ → ℕ}
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((m n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_integral_prefixSup_div_quasiGaussian hmp) ?_ ?_
  · filter_upwards [eventually_pos_quasiGaussian hmp] with n ⟨hn, _, _, hmn_pos⟩
    exact (one_le_div hmn_pos).mpr
      (div_le_integral_maxAssignment_multinomialMatrixMeasure (m n) (by omega))
  · filter_upwards [eventually_pos_quasiGaussian hmp] with n ⟨hn, _, _, hmn_pos⟩
    have hn1 : 1 ≤ n := by omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hm_ne : (m n : ℝ) ≠ 0 := by intro h; simp [h] at hmn_pos
    refine (div_le_div_of_nonneg_right
      (integral_maxAssignment_le_mul_integral_prefixSup (m n) hn1) hmn_pos.le).trans_eq ?_
    rw [coe_matrixCellProb_of_one_le hn1]; field_simp [hnr_pos.ne', hm_ne]

/-- **Theorem 1 (, minimum)**: under `m_n p_n / log n → ∞`,
`E[min_σ ∑_i X_{i, σ(i)}] / (m_n / n) → 1`. -/
theorem tendsto_integral_minAssignment_div_quasiGaussian {m : ℕ → ℕ}
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ X, minAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((m n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_integral_prefixInf_div_quasiGaussian hmp) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_pos_quasiGaussian hmp] with n ⟨hn, _, _, hmn_pos⟩
    have hn1 : 1 ≤ n := by omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hm_ne : (m n : ℝ) ≠ 0 := by intro h; simp [h] at hmn_pos
    refine Eq.trans_le ?_ (div_le_div_of_nonneg_right
      (mul_integral_prefixInf_le_integral_minAssignment (m n) hn1) hmn_pos.le)
    rw [coe_matrixCellProb_of_one_le hn1]; field_simp [hnr_pos.ne', hm_ne]
  · filter_upwards [eventually_pos_quasiGaussian hmp] with n ⟨hn, _, _, hmn_pos⟩
    exact (div_le_one hmn_pos).mpr
      (integral_minAssignment_multinomialMatrixMeasure_le_div (m n) (by omega))

/-- **Theorem 1 (, maximum)** for general random matrices `X n`
satisfying `HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiGaussian
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, maxAssignment (X n ω) ∂(P n)) / ((m n : ℝ) / (n : ℝ))) atTop (𝓝 1) :=
  (_root_.Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_quasiGaussian hmp).congr
    fun n ↦ by rw [(hX n).integral_eq maxAssignment]

/-- **Theorem 1 (, minimum)** for general random matrices `X n`
satisfying `HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_minAssignment_div_quasiGaussian
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hmp : Tendsto (fun n : ℕ ↦
      (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, minAssignment (X n ω) ∂(P n)) / ((m n : ℝ) / (n : ℝ))) atTop (𝓝 1) :=
  (_root_.Papers.arxiv_2209_05028.tendsto_integral_minAssignment_div_quasiGaussian hmp).congr
    fun n ↦ by rw [(hX n).integral_eq minAssignment]

/-- Concrete non-vacuity witness for Theorem 1: taking $m_n = \lfloor n^2 (\log n)^2 \rfloor$
satisfies $m_n p_n / \log n \to \infty$ and yields both quasi-Gaussian assignment limits. -/
theorem witness_quasiGaussian :
    Tendsto (fun n : ℕ ↦
      (⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌋₊ : ℝ) *
        (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure
          ⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌋₊ n) /
          ((⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌋₊ : ℝ) / (n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, minAssignment X ∂multinomialMatrixMeasure
          ⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌋₊ n) /
          ((⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌋₊ : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hlog_top := tendsto_log_natCast_atTop
  have hmp : Tendsto (fun n : ℕ ↦
      (⌊(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2⌋₊ : ℝ) *
        (matrixCellProb n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hlog_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1,
      eventually_witness_floor_sandwich 1 2 zero_lt_one] with n hn hlog1 hs
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h1_ge : 1 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      nlinarith [sq_nonneg (n : ℝ)]
    have hinv_le : 1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr h1_ge
    have hlo := hs.1; simp only [one_mul] at hlo
    have hsq : (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ) = Real.log (n : ℝ) := by
      field_simp [hlog_pos.ne']
    rw [hsq] at hlo; linarith
  exact ⟨hmp, tendsto_integral_maxAssignment_div_quasiGaussian hmp,
    tendsto_integral_minAssignment_div_quasiGaussian hmp⟩

end QuasiGaussianRegime

end Papers.arxiv_2209_05028

end

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.GlobalOptimality
public import Papers.arxiv_2209_09211.SimplexETF

/-!
# Label-Smoothing Asymptotics and Rank-1 Comparison (`arXiv:2209.09211v2`)

This module evaluates the cross-entropy sample loss off the diagonal at scaled simplex ETF Gram
columns and at constant logits, computes the label-smoothing objective at Neural Collapse
configurations versus rank-1 collapsed points, and proves linear divergence of the Neural Collapse
label-smoothing value as `τ → +∞`.

## Main declarations

- `Papers.arxiv_2209_09211.ceLoss_simplexETFGram_of_ne`: off-diagonal evaluation
  `ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) j = ceOptimalValue K τ + K * τ / (K - 1)`.
- `Papers.arxiv_2209_09211.ceLoss_const`: evaluation `ceLoss (fun _ ↦ c) k = Real.log K`.
- `Papers.arxiv_2209_09211.tendsto_labelSmoothing_neuralCollapse_atTop`:
  `Filter.Tendsto (fun τ ↦ ceOptimalValue K τ + α * τ) Filter.atTop Filter.atTop` for `0 < α`.
- `Papers.arxiv_2209_09211.labelSmoothingAmbientObjective_of_satisfiesNeuralCollapse`: closed-form
  value `ceOptimalValue K τ + α * τ` at any Neural Collapse pair.
- `Papers.arxiv_2209_09211.labelSmoothingAmbientObjective_rankOne`: constant value `Real.log K`
  at rank-1 collapsed pairs `W = a 1_Kᵀ`, `H = a 1_Nᵀ`.
- `Papers.arxiv_2209_09211.tendsto_labelSmoothingAmbientObjective_neuralCollapse_atTop`:
  high-temperature divergence of the Neural Collapse label-smoothing objective as `τ → +∞`.

## Source correspondence

- `Sections_revised_main/experiments.tex`, lines 122–130 (`\label{sec:other-losses}`): all six
  declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open scoped BigOperators InnerProductSpace Matrix

/-- At a scaled simplex ETF Gram column `τ • simplexETFGram K`, the sample cross-entropy loss on
any off-diagonal class `j ≠ k` equals `ceOptimalValue K τ + K * τ / (K - 1)`. -/
theorem ceLoss_simplexETFGram_of_ne {K : ℕ} (hK : 2 ≤ K) (τ : ℝ) {j k : Fin K} (hjk : j ≠ k) :
    ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) j =
      ceOptimalValue K τ + (K : ℝ) * τ / ((K : ℝ) - 1) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  have hdiff :
      ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) j -
          ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) k =
        (K : ℝ) * τ / ((K : ℝ) - 1) := by
    rw [ceLoss_eq_logSumExp_sub, ceLoss_eq_logSumExp_sub]
    simp only [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul,
      simplexETFGram_apply_of_ne hjk, simplexETFGram_apply_self hK]
    field_simp [hm_ne]; ring
  rw [← ceLoss_simplexETFGram_self hK τ k]
  linarith

/-- On any constant logit vector `fun _ : Fin K ↦ c`, the sample cross-entropy loss equals
`Real.log K`. -/
theorem ceLoss_const {K : ℕ} (c : ℝ) (k : Fin K) :
    ceLoss (fun _ : Fin K ↦ c) k = Real.log K := by
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  rw [ceLoss_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm (K : ℝ) (Real.exp c), div_mul_eq_div_div, div_self hexp_pos.ne', one_div,
    Real.log_inv, neg_neg]

/-- For positive smoothing parameter `0 < α` and `2 ≤ K`, the Neural Collapse label-smoothing loss
value `ceOptimalValue K τ + α * τ` diverges to `+∞` as `τ → +∞`. -/
theorem tendsto_labelSmoothing_neuralCollapse_atTop {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun τ : ℝ ↦ ceOptimalValue K τ + α * τ) Filter.atTop Filter.atTop := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hopt_nn : ∀ τ : ℝ, 0 ≤ ceOptimalValue K τ := by
    intro τ
    rw [ceOptimalValue_def]
    apply Real.log_nonneg
    have hnn : 0 ≤ ((K : ℝ) - 1) * Real.exp (-(K : ℝ) * τ / ((K : ℝ) - 1)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  refine Filter.tendsto_atTop_mono (fun τ ↦ ?_)
    (Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id)
  dsimp only [id]
  linarith [hopt_nn τ]

/-- For `2 ≤ K` and `1 ≤ n`, at any Neural Collapse pair `(W, H)` satisfying
`SatisfiesNeuralCollapse W H`, the label-smoothing objective equals
`ceOptimalValue K τ + α * τ` (`Sections_revised_main/experiments.tex`, line 128). -/
theorem labelSmoothingAmbientObjective_of_satisfiesNeuralCollapse {d K n : ℕ}
    (hK : 2 ≤ K) (hn : 1 ≤ n) (α τ : ℝ) {W : Matrix (Fin d) (Fin K) ℝ}
    {H : Matrix (Fin d) (Fin (K * n)) ℝ} (hNC : SatisfiesNeuralCollapse W H) :
    labelSmoothingAmbientObjective α τ W H = ceOptimalValue K τ + α * τ := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_ne : (K : ℝ) ≠ 0 := by linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨rfl, hETF⟩ := (satisfiesNeuralCollapse_iff_replicateColumns_and_etf hn).mp hNC
  have hGram := (formsSphereSimplexETF_iff.mp hETF).1
  have hcol (k : Fin K) (i : Fin n) :
      Matrix.frameCol (τ • (Wᵀ * replicateColumns n W)) (sampleIdx K n k i) =
        Matrix.frameCol (τ • simplexETFGram K) k := by
    ext ℓ
    simp only [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, replicateColumns_apply, sampleClass_sampleIdx]
    rw [show ∑ x : Fin d, W x ℓ * W x k = (Wᵀ * W) ℓ k by simp [Matrix.mul_apply], hGram]
  have hterm (k : Fin K) :
      labelSmoothingLoss α (Matrix.frameCol (τ • simplexETFGram K) k) k =
        ceOptimalValue K τ + α * τ := by
    rw [labelSmoothingLoss_def, ceLoss_simplexETFGram_self hK τ k]
    have hsum_er :
        ∑ j ∈ Finset.univ.erase k, ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) j =
          ((K : ℝ) - 1) * (ceOptimalValue K τ + (K : ℝ) * τ / ((K : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl fun j hj ↦
            ceLoss_simplexETFGram_of_ne hK τ (Finset.ne_of_mem_erase hj),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsum_er]
    field_simp [hK_ne, hK1_ne]
    ring
  rw [labelSmoothingAmbientObjective_def]
  simp_rw [hcol, hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp [hK_ne, hn_ne]

/-- For `1 ≤ K` and `1 ≤ n`, if every column of `W` and `H` equals a single unit vector
`a : EuclideanSpace ℝ (Fin d)` (that is, `W = a 1_Kᵀ` and `H = a 1_Nᵀ`), then the label-smoothing
objective equals `Real.log K`, independent of `τ` (`Sections_revised_main/experiments.tex`,
line 130). -/
theorem labelSmoothingAmbientObjective_rankOne {d K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (α τ : ℝ) {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1)
    {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hW : ∀ k : Fin K, Matrix.frameCol W k = a)
    (hH : ∀ idx : Fin (K * n), Matrix.frameCol H idx = a) :
    labelSmoothingAmbientObjective α τ W H = Real.log K := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha_sq : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hcol (idx : Fin (K * n)) :
      Matrix.frameCol (τ • (Wᵀ * H)) idx = fun _ : Fin K ↦ τ := by
    ext ℓ
    have hinner : (Wᵀ * H) ℓ idx = ⟪Matrix.frameCol W ℓ, Matrix.frameCol H idx⟫_ℝ := by
      simp [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]
    rw [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul, hinner, hW ℓ, hH idx, ha_sq,
      mul_one]
  have hterm (k : Fin K) : labelSmoothingLoss α (fun _ : Fin K ↦ τ) k = Real.log K := by
    rw [labelSmoothingLoss_def, ceLoss_const]
    have hsum_er :
        ∑ j ∈ Finset.univ.erase k, ceLoss (fun _ : Fin K ↦ τ) j =
          ((K : ℝ) - 1) * Real.log K := by
      simp_rw [ceLoss_const]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hK, Nat.cast_one]
    rw [hsum_er]
    field_simp [hK_ne]
    ring
  rw [labelSmoothingAmbientObjective_def]
  simp_rw [hcol, hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp [hK_ne, hn_ne]

/-- For `0 < α`, `2 ≤ K`, and `1 ≤ n`, at any Neural Collapse pair `(W, H)`,
`labelSmoothingAmbientObjective α τ W H → +∞` as `τ → +∞`, whereas the rank-1 collapsed value
`Real.log K` is constant in `τ` (`Sections_revised_main/experiments.tex`, lines 128–130). -/
theorem tendsto_labelSmoothingAmbientObjective_neuralCollapse_atTop {d K n : ℕ}
    (hK : 2 ≤ K) (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hNC : SatisfiesNeuralCollapse W H) :
    Filter.Tendsto (fun τ : ℝ ↦ labelSmoothingAmbientObjective α τ W H)
      Filter.atTop Filter.atTop := by
  simp_rw [labelSmoothingAmbientObjective_of_satisfiesNeuralCollapse hK hn α _ hNC]
  exact tendsto_labelSmoothing_neuralCollapse_atTop hK hα

end Papers.arxiv_2209_09211

end

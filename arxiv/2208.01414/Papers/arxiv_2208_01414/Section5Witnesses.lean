module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v1 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01414.LyapunovLMI

/-!
# Numerical Validation Example, Non-Diagonal Witnesses, and Subscript-Mismatch Disproof

Formalizes Section 5 and concrete intended-domain witnesses for
Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile Finite-time Stabilization for Discrete
Mean-field Stochastic Systems* (`ss.tex`, `arXiv:2208.01414v1`):

1. **Stock-market control example (`\label{2019finite-eee1}`, `ss.tex:964–980`)**: constructs
   `stockMarketPlant`, `stockMarketController`, and exponentially decaying weights
   `stockMarketWeights k = e^{-k/10} • 1` (`k ≤ 20`, `ε₁ = 10`, `ε₂ = 20`, `γ = 0.5086`), proves
   `(-repairedLMI ...).PosDef` uniformly for every `αBar ∈ [0, 1]`, establishes
   `stockMarket_finiteTimeStabilizable` on any `BernoulliWhiteNoise`, and proves open-loop
   instability `stockMarket_openLoop_not_finiteTimeStable` at `x₀ = 3`.
2. **Non-diagonal 2D time-varying witness (`nonDiagPlant`)**: instantiates `Plant 2 2 2 2`,
   `Controller 2 2`, and non-diagonal time-varying weights `nonDiagWeights` (`1 ≤ R_k ≤ 3 • 1`,
   `ε₁ = 1`, `ε₂ = 3`, `X_k = (1/3) • 1`, `γ = 1/2`), proving `IsFiniteTimeStabilizable` via
   `isFiniteTimeStabilizable_of_neg_repairedLMI_posDef`.
3. **Lemma 3.3 subscript-mismatch witness (`ss.tex:523, 525`)**: shows `normC₁ ... 0 ≠ normC₁ ... 1`
   on time-varying `R = ![1, 1, 4 • 1]` and proves that freezing `C̄₁` at index `0` falsifies
   Lemma 3.4's intertwining identity.

## Main declarations

- `Papers.arxiv_2208_01414.stockMarketPlant`,
  `Papers.arxiv_2208_01414.stockMarketController`,
  `Papers.arxiv_2208_01414.stockMarketWeights`,
  `Papers.arxiv_2208_01414.stockMarketWeights_posDef`,
  `Papers.arxiv_2208_01414.stockMarket_neg_repairedLMI_posDef`,
  `Papers.arxiv_2208_01414.stockMarket_finiteTimeStabilizable`,
  `Papers.arxiv_2208_01414.stockMarket_openLoop_not_finiteTimeStable`
- `Papers.arxiv_2208_01414.nonDiagPlant`, `Papers.arxiv_2208_01414.nonDiagController`,
  `Papers.arxiv_2208_01414.nonDiagWeights`,
  `Papers.arxiv_2208_01414.nonDiagWeights_posDef`,
  `Papers.arxiv_2208_01414.nonDiag_neg_repairedLMI_posDef`,
  `Papers.arxiv_2208_01414.nonDiag_finiteTimeStabilizable`
- `Papers.arxiv_2208_01414.subscriptMismatchPlant`,
  `Papers.arxiv_2208_01414.subscriptMismatchWeights`,
  `Papers.arxiv_2208_01414.exists_normC₁_step_ne`,
  `Papers.arxiv_2208_01414.exists_frozen_phiBar_intertwine_failure`

## Source correspondence

- Section 5: `stockMarketPlant`, `stockMarketController`,
  `stockMarketWeights`, `stockMarket_neg_repairedLMI_posDef`,
  `stockMarket_finiteTimeStabilizable`, `stockMarket_openLoop_not_finiteTimeStable`.
- Lemma 3.3 subscript discrepancy:
  `exists_normC₁_step_ne`, `exists_frozen_phiBar_intertwine_failure`.

## Formalization Notes

- In Lemma 3.3, `ss.tex:523, 525` print `\bar{\mathcal{C}}_{1,k}`
  instead of `\bar{\mathcal{C}}_{1,l-1}` inside `\bar{\phi}_{l,k}`, which breaks Lemma 3.4
  (`exists_normC₁_step_ne`, `exists_frozen_phiBar_intertwine_failure`).
- Section 5 (`ss.tex:976–980`) leaves `\bar{\alpha}` unspecified; the repaired LMI certifies
  finite-time stabilizability uniformly for every `\bar{\alpha} \in [0, 1]`.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Kronecker

/-! ### 1. Reusable Frobenius–Loewner bound and diagonal-scaled LMI reduction -/

private lemma matrix_mul_transpose_le_frobenius_smul_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (H : Matrix ι κ ℝ) {c : ℝ} (hc : ∑ i : ι, ∑ j : κ, H i j ^ 2 ≤ c) :
    H * Hᵀ ≤ c • (1 : Matrix ι ι ℝ) := by
  have hsymm : (c • (1 : Matrix ι ι ℝ) - H * Hᵀ).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, transpose_smul, transpose_one,
      transpose_mul, transpose_transpose]
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun u ↦ ?_⟩
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hquad : u ⬝ᵥ ((H * Hᵀ) *ᵥ u) = ∑ j : κ, (∑ i : ι, H i j * u i) ^ 2 := by
    have hL : u ⬝ᵥ ((H * Hᵀ) *ᵥ u) =
        ∑ i : ι, ∑ j : κ, ∑ i' : ι, u i * (H i j * H i' j * u i') := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
  have hcs : ∀ j : κ, (∑ i : ι, H i j * u i) ^ 2 ≤
      (∑ i : ι, H i j ^ 2) * ∑ i : ι, u i ^ 2 := fun j ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ H i j) u
  have hsum : ∑ j : κ, (∑ i : ι, H i j * u i) ^ 2 ≤
      (∑ j : κ, ∑ i : ι, H i j ^ 2) * ∑ i : ι, u i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hcs j
  have hswap : ∑ j : κ, ∑ i : ι, H i j ^ 2 = ∑ i : ι, ∑ j : κ, H i j ^ 2 := Finset.sum_comm
  have hu : u ⬝ᵥ u = ∑ i : ι, u i ^ 2 := by simp [dotProduct, sq]
  have hnonneg : 0 ≤ ∑ i : ι, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hquad, hu]
  rw [hswap] at hsum
  nlinarith

private lemma neg_repairedLMI_posDef_of_scalarX {n m p q : ℕ} (plant : Plant n m p q)
    (ctrl : Controller m n) (αBar : ℝ) {x γ cH : ℝ} (_hx : 0 < x) (hγ : 0 < γ)
    (_hcH0 : 0 ≤ cH) (hcH1 : cH < x)
    (hHbound : γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ) ≤ cH • 1)
    (hschur :
      (x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant) -
        (x ^ 2 * (x - cH)⁻¹) •
          ((nomStepStack plant ctrl αBar)ᵀ * nomStepStack plant ctrl αBar)).PosDef) :
    (-repairedLMI plant ctrl αBar (x • 1) (x • 1) γ).PosDef := by
  rw [repairedLMI_def, Matrix.neg_petersenBlockLMI_posDef_iff hγ]
  have hHH : repairedLMIH plant αBar * (repairedLMIH plant αBar)ᵀ =
      fromBlocks 0 0 0 (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ) := by
    ext (i | i) (j | j) <;>
      simp [repairedLMIH_def, Matrix.mul_apply, Fintype.sum_sum_type]
  have hEE : (repairedLMIE plant (x • 1))ᵀ * repairedLMIE plant (x • 1) =
      fromBlocks (x ^ 2 • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)) 0 0 0 := by
    rw [repairedLMIE_def, transpose_fromCols, transpose_zero, fromRows_mul_fromCols,
      Matrix.mul_smul, Matrix.mul_one, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, Matrix.mul_zero, Matrix.zero_mul]
    ext (i | i) (j | j) <;> simp [fromBlocks]
  have hS0 : nomStepStack plant ctrl αBar *
        (x • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) =
      x • nomStepStack plant ctrl αBar := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  have hS0t : (x • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) *
        (nomStepStack plant ctrl αBar)ᵀ =
      x • (nomStepStack plant ctrl αBar)ᵀ := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have hK : (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (x • (1 : Matrix (Fin n ⊕ Fin n)
      (Fin n ⊕ Fin n) ℝ)) = x • 1 := by
    rw [kronecker_smul, one_kronecker_one]
  have hsum :
      repairedLMIY plant ctrl αBar (x • 1) (x • 1) +
        γ • (repairedLMIH plant αBar * (repairedLMIH plant αBar)ᵀ) +
        γ⁻¹ • ((repairedLMIE plant (x • 1))ᵀ * repairedLMIE plant (x • 1)) =
      fromBlocks (-(x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)))
        (x • (nomStepStack plant ctrl αBar)ᵀ) (x • nomStepStack plant ctrl αBar)
        (-(x • 1 - γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ))) := by
    rw [repairedLMIY_def, hS0, hS0t, hK, hHH, hEE]
    ext (i | i) (j | j) <;> simp [fromBlocks] <;> ring
  rw [hsum]
  have hle :
      fromBlocks (-(x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)))
          (x • (nomStepStack plant ctrl αBar)ᵀ) (x • nomStepStack plant ctrl αBar)
          (-(x • 1 - γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ))) ≤
        fromBlocks (-(x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)))
          (x • (nomStepStack plant ctrl αBar)ᵀ) (x • nomStepStack plant ctrl αBar)
          (-((x - cH) • 1)) := by
    have hdiff :
        fromBlocks (-(x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)))
            (x • (nomStepStack plant ctrl αBar)ᵀ) (x • nomStepStack plant ctrl αBar)
            (-((x - cH) • 1)) -
          fromBlocks (-(x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)))
            (x • (nomStepStack plant ctrl αBar)ᵀ) (x • nomStepStack plant ctrl αBar)
            (-(x • 1 - γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ))) =
          fromBlocks 0 0 0
            (cH • 1 - γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ)) := by
      ext (i | i) (j | j) <;> simp [fromBlocks]; ring
    rw [Matrix.le_iff, hdiff]
    have hc : (cH • 1 - γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ)).PosSemidef :=
      Matrix.le_iff.mp hHbound
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u ↦ ?_⟩
    · have hsym : (cH • 1 - γ • (repairedLMIH0 plant αBar *
          (repairedLMIH0 plant αBar)ᵀ))ᵀ =
          cH • 1 - γ • (repairedLMIH0 plant αBar * (repairedLMIH0 plant αBar)ᵀ) := by
        rw [← conjTranspose_eq_transpose_of_trivial]
        exact hc.isHermitian.eq
      simp only [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, hsym]
    · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, star_trivial,
        dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero]
      exact hc.dotProduct_mulVec_nonneg _
  refine Matrix.neg_posDef_of_le_neg_posDef ?_ hle
  let I4 : Matrix (Fin 4 × (Fin n ⊕ Fin n)) (Fin 4 × (Fin n ⊕ Fin n)) ℝ := 1
  have h22 : ((x - cH) • I4).PosDef :=
    PosDef.one.smul (sub_pos.mpr hcH1)
  have hT : (x • (nomStepStack plant ctrl αBar)ᵀ)ᵀ = x • nomStepStack plant ctrl αBar := by
    rw [transpose_smul, transpose_transpose]
  rw [← hT, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ h22]
  have hinv : ((x - cH) • I4)⁻¹ = (x - cH)⁻¹ • I4 := by
    let _ : Invertible (x - cH) := invertibleOfNonzero (sub_pos.mpr hcH1).ne'
    rw [Matrix.inv_smul _ _ (by simp [I4]), invOf_eq_inv, inv_one]
  have hmid :
      x • (nomStepStack plant ctrl αBar)ᵀ * ((x - cH)⁻¹ • I4) *
          (x • nomStepStack plant ctrl αBar) =
        (x ^ 2 * (x - cH)⁻¹) •
          ((nomStepStack plant ctrl αBar)ᵀ * nomStepStack plant ctrl αBar) := by
    simp only [I4, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    congr 1
    ring
  have hfin :
      -(-(x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant)) +
          x • (nomStepStack plant ctrl αBar)ᵀ * ((x - cH) • I4)⁻¹ *
            (x • (nomStepStack plant ctrl αBar)ᵀ)ᵀ) =
        x • 1 - (x ^ 2 * γ⁻¹) • ((repairedLMIE0 plant)ᵀ * repairedLMIE0 plant) -
          (x ^ 2 * (x - cH)⁻¹) •
            ((nomStepStack plant ctrl αBar)ᵀ * nomStepStack plant ctrl αBar) := by
    rw [hT, hinv, hmid]
    abel
  rw [hfin]
  exact hschur

/-! ### 2. Stock-market numerical example -/

/-- Scalar stock-market price control LDMFS plant (`n = m = p = q = 1`). -/
noncomputable def stockMarketPlant : Plant 1 1 1 1 where
  A₁ := (11833 / 10000 : ℝ) • 1
  A₂ := (12741 / 10000 : ℝ) • 1
  C₁ := (8188 / 10000 : ℝ) • 1
  C₂ := (-1491 / 10000 : ℝ) • 1
  B := (-13517 / 10000 : ℝ) • 1
  D := (-54 / 100 : ℝ) • 1
  M := (-1005 / 10000 : ℝ) • 1
  N₁ := (-6177 / 10000 : ℝ) • 1
  N₂ := (4285 / 10000 : ℝ) • 1

/-- Non-fragile state-feedback gains `K₁ = 0.9627`, `K₂ = 0.7737` for `stockMarketPlant`. -/
noncomputable def stockMarketController : Controller 1 1 where
  K₁ := (9627 / 10000 : ℝ) • 1
  K₂ := (7737 / 10000 : ℝ) • 1

/-- Exponentially decaying positive definite weights `R_k = e^{-k/10} I_1` (`k ∈ Fin 21`). -/
noncomputable def stockMarketWeights : Fin 21 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun k _ _ ↦ Real.exp (-((k : ℝ) / 10))

/-- Positive definiteness of `stockMarketWeights k` for every `k : Fin 21`. -/
theorem stockMarketWeights_posDef (k : Fin 21) : (stockMarketWeights k).PosDef := by
  have he : stockMarketWeights k = Real.exp (-((k : ℝ) / 10)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [stockMarketWeights]
  rw [he]
  exact PosDef.one.smul (Real.exp_pos _)

private lemma stockMarketWeights_le_one (k : Fin 21) : stockMarketWeights k ≤ 1 := by
  have he : stockMarketWeights k = Real.exp (-((k : ℝ) / 10)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [stockMarketWeights]
  have hk : -((k : ℝ) / 10) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hle : Real.exp (-((k : ℝ) / 10)) ≤ 1 := Real.exp_le_one_iff.mpr hk
  have hsub : (1 : Matrix (Fin 1) (Fin 1) ℝ) - Real.exp (-((k : ℝ) / 10)) • 1 =
      (1 - Real.exp (-((k : ℝ) / 10))) • 1 := by
    rw [sub_smul, one_smul]
  rw [he, Matrix.le_iff, hsub]
  exact PosSemidef.one.smul (sub_nonneg.mpr hle)

private lemma stockMarket_H_bound {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    (5086 / 10000 : ℝ) •
        (repairedLMIH0 stockMarketPlant αBar * (repairedLMIH0 stockMarketPlant αBar)ᵀ) ≤
      (1 / 10 : ℝ) • 1 := by
  let bm : ℝ := (-13517 / 10000 : ℝ) * (-1005 / 10000 : ℝ)
  let dm : ℝ := (-54 / 100 : ℝ) * (-1005 / 10000 : ℝ)
  have hsq :
      ∑ r : Fin 4 × (Fin 1 ⊕ Fin 1), ∑ c : Fin 1 ⊕ Fin 1,
        (repairedLMIH0 stockMarketPlant αBar r c) ^ 2 ≤
        5 * bm ^ 2 + 2 * dm ^ 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    have h0' : Real.sqrt αBar ^ 2 = αBar := Real.sq_sqrt h0
    have h1' : Real.sqrt (1 - αBar) ^ 2 = 1 - αBar := Real.sq_sqrt (sub_nonneg.mpr h1)
    have hbm : (stockMarketPlant.B * stockMarketPlant.M) 0 0 = bm := by
      simp [stockMarketPlant, bm]; ring
    have hdm : (stockMarketPlant.D * stockMarketPlant.M) 0 0 = dm := by
      simp [stockMarketPlant, dm]; ring
    simp only [repairedLMIH0_apply, repairedLMIHBlocks_0, repairedLMIHBlocks_1,
      repairedLMIHBlocks_2, repairedLMIHBlocks_3, Fintype.sum_sum_type, Fin.sum_univ_one,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, hbm, hdm,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have ha1 : αBar ^ 2 ≤ 1 := by nlinarith
    have ha2 : (1 - αBar) ^ 2 ≤ 1 := by nlinarith
    have ha3 : αBar * αBar ^ 2 ≤ 1 := by nlinarith
    have ha4 : αBar * (1 - αBar) ^ 2 ≤ 1 := by nlinarith
    have ha5 : (1 - αBar) * αBar ^ 2 ≤ 1 := by nlinarith
    have hb1 : (Real.sqrt αBar * αBar * bm) ^ 2 ≤ bm ^ 2 := by
      rw [mul_pow, mul_pow, h0']; nlinarith [sq_nonneg bm]
    have hb2 : (Real.sqrt αBar * (1 - αBar) * bm) ^ 2 ≤ bm ^ 2 := by
      rw [mul_pow, mul_pow, h0']; nlinarith [sq_nonneg bm]
    have hb3 : (Real.sqrt αBar * bm) ^ 2 ≤ bm ^ 2 := by
      rw [mul_pow, h0']; nlinarith [sq_nonneg bm]
    have hb4 : (Real.sqrt (1 - αBar) * αBar * bm) ^ 2 ≤ bm ^ 2 := by
      rw [mul_pow, mul_pow, h1']; nlinarith [sq_nonneg bm]
    have hb5 : (-(Real.sqrt (1 - αBar) * αBar) * bm) ^ 2 ≤ bm ^ 2 := by
      rw [neg_mul, neg_sq, mul_pow, mul_pow, h1']; nlinarith [sq_nonneg bm]
    have hd1 : (Real.sqrt αBar * dm) ^ 2 ≤ dm ^ 2 := by
      rw [mul_pow, h0']; nlinarith [sq_nonneg dm]
    linarith
  have hle := matrix_mul_transpose_le_frobenius_smul_one (repairedLMIH0 stockMarketPlant αBar) hsq
  have hsmul := _root_.smul_le_smul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 5086 / 10000)
  rw [smul_smul] at hsmul
  have hnum : (5086 / 10000 : ℝ) * (5 * bm ^ 2 + 2 * dm ^ 2) ≤ 1 / 10 := by norm_num [bm, dm]
  refine hsmul.trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr hnum)

/-- Uniform strict feasibility of `repairedLMI` for `stockMarketPlant`: for every Bernoulli
parameter `αBar ∈ [0, 1]`, choosing `X_k = I_2` and `γ = 0.5086` renders
`(-repairedLMI stockMarketPlant stockMarketController αBar 1 1 γ).PosDef`. -/
theorem stockMarket_neg_repairedLMI_posDef {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    (-repairedLMI stockMarketPlant stockMarketController αBar 1 1 (5086 / 10000)).PosDef := by
  set a11 : ℝ := (11833 / 10000 + 12741 / 10000 + (-13517 / 10000) * (9627 / 10000 + 7737 / 10000))
  set a22 : ℝ := (11833 / 10000 + (-13517 / 10000) * (9627 / 10000))
  set c21 : ℝ := (-1491 / 10000 + 8188 / 10000 + (-54 / 100) * (7737 / 10000 + 9627 / 10000))
  set c22 : ℝ := (8188 / 10000 + (-54 / 100) * (9627 / 10000))
  set n12 : ℝ := (-6177 / 10000 + 4285 / 10000)
  set n1 : ℝ := (-6177 / 10000)
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    (1 : ℝ) • 1 - (1 ^ 2 * (5086 / 10000 : ℝ)⁻¹) •
        ((repairedLMIE0 stockMarketPlant)ᵀ * repairedLMIE0 stockMarketPlant) -
      (1 ^ 2 * (1 - 1 / 10 : ℝ)⁻¹) •
        ((nomStepStack stockMarketPlant stockMarketController αBar)ᵀ *
          nomStepStack stockMarketPlant stockMarketController αBar)
  have hS0 :
      (nomStepStack stockMarketPlant stockMarketController αBar)ᵀ *
        nomStepStack stockMarketPlant stockMarketController αBar =
        fromBlocks ((a11 ^ 2 + c21 ^ 2) • 1) ((c21 * c22) • 1)
          ((c21 * c22) • 1) ((a22 ^ 2 + c22 ^ 2) • 1) := by
    have hα := Real.mul_self_sqrt h0
    have h1α := Real.mul_self_sqrt (sub_nonneg.mpr h1)
    have h1_fin1 : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) a b = 1 := fun a b ↦ by
      fin_cases a; fin_cases b; rfl
    ext (i | i) (j | j)
    all_goals
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_sum_type,
        Fin.sum_univ_one, transpose_apply, nomStepStack_apply, nomStepBlocks_0,
        nomStepBlocks_1, nomStepBlocks_2, nomStepBlocks_3, Matrix.smul_apply, smul_eq_mul,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, h1_fin1, mul_one, mul_zero, add_zero, zero_add]
      simp only [stockMarketPlant, stockMarketController, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, h1_fin1, mul_one]
    · linear_combination (a11 ^ 2 + c21 ^ 2) * (hα + h1α)
    · linear_combination (c21 * c22) * (hα + h1α)
    · linear_combination (c21 * c22) * (hα + h1α)
    · linear_combination (a22 ^ 2 + c22 ^ 2) * (hα + h1α)
  have hE0 :
      (repairedLMIE0 stockMarketPlant)ᵀ * repairedLMIE0 stockMarketPlant =
        fromBlocks ((n12 ^ 2) • 1) 0 0 ((n1 ^ 2) • 1) := by
    have h1_fin1 : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) a b = 1 := fun a b ↦ by
      fin_cases a; fin_cases b; rfl
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_apply,
        repairedLMIE0_apply, stockMarketPlant, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, h1_fin1,
        mul_one, mul_zero, add_zero, n12]
      norm_num
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_apply,
        repairedLMIE0_apply, stockMarketPlant, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply,
        Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_apply,
        repairedLMIE0_apply, stockMarketPlant, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply,
        Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_apply,
        repairedLMIE0_apply, stockMarketPlant, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, h1_fin1, mul_one, mul_zero,
        zero_add, n1]
      norm_num
  set q00 : ℝ := 1 - (5086 / 10000 : ℝ)⁻¹ * n12 ^ 2 - (10 / 9 : ℝ) * (a11 ^ 2 + c21 ^ 2)
  set q01 : ℝ := -(10 / 9 : ℝ) * (c21 * c22)
  set q11 : ℝ := 1 - (5086 / 10000 : ℝ)⁻¹ * n1 ^ 2 - (10 / 9 : ℝ) * (a22 ^ 2 + c22 ^ 2)
  have hQ_eq : Q = fromBlocks (q00 • 1) (q01 • 1) (q01 • 1) (q11 • 1) := by
    dsimp only [Q]; rw [hS0, hE0]
    ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [fromBlocks, q00, q01, q11]; norm_num)
  have hQ_pos : Q.PosDef := by
    rw [hQ_eq, posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose]
      simp [Matrix.transpose_smul]
    · have hu' : u (Sum.inl 0) ≠ 0 ∨ u (Sum.inr 0) ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hu
        ext (i | i) <;> (fin_cases i; simp [hcon.1, hcon.2])
      have hq00 : 0 < q00 := by norm_num [q00, n12, a11, c21]
      have hdet : 0 < q00 * q11 - q01 ^ 2 := by
        norm_num [q00, q01, q11, n12, n1, a11, a22, c21, c22]
      have hquad : star u ⬝ᵥ (fromBlocks (q00 • 1) (q01 • 1) (q01 • 1) (q11 • 1) *ᵥ u) =
          q00 * (u (Sum.inl 0)) ^ 2 + 2 * q01 * u (Sum.inl 0) * u (Sum.inr 0) +
            q11 * (u (Sum.inr 0)) ^ 2 := by
        simp [dotProduct, Fintype.sum_sum_type, mulVec]; ring
      rw [hquad]
      have hcomp : q00 * (u (Sum.inl 0)) ^ 2 + 2 * q01 * u (Sum.inl 0) * u (Sum.inr 0) +
            q11 * (u (Sum.inr 0)) ^ 2 =
          q00 * (u (Sum.inl 0) + (q01 / q00) * u (Sum.inr 0)) ^ 2 +
            ((q00 * q11 - q01 ^ 2) / q00) * (u (Sum.inr 0)) ^ 2 := by
        field_simp [hq00.ne']; ring
      rw [hcomp]
      rcases hu' with h1' | h2'
      · by_cases h2z : u (Sum.inr 0) = 0
        · simpa [h2z] using mul_pos hq00 (sq_pos_iff.mpr h1')
        · have : 0 ≤ q00 * (u (Sum.inl 0) + (q01 / q00) * u (Sum.inr 0)) ^ 2 := by positivity
          have : 0 < ((q00 * q11 - q01 ^ 2) / q00) * (u (Sum.inr 0)) ^ 2 :=
            mul_pos (div_pos hdet hq00) (sq_pos_iff.mpr h2z)
          linarith
      · have : 0 ≤ q00 * (u (Sum.inl 0) + (q01 / q00) * u (Sum.inr 0)) ^ 2 := by positivity
        have : 0 < ((q00 * q11 - q01 ^ 2) / q00) * (u (Sum.inr 0)) ^ 2 :=
          mul_pos (div_pos hdet hq00) (sq_pos_iff.mpr h2')
        linarith
  simpa only [one_smul] using neg_repairedLMI_posDef_of_scalarX stockMarketPlant
    stockMarketController αBar one_pos (by norm_num) (by norm_num) (by norm_num)
    (stockMarket_H_bound h0 h1) hQ_pos

/-- Non-fragile finite-time stabilizability of `stockMarketPlant`: on any probability space and
any `noise : BernoulliWhiteNoise Ω P 20`, `stockMarketPlant` is finite-time stabilizable with
respect to `(ε₁ = 10, ε₂ = 20, T = 20, stockMarketWeights)` via `stockMarketController`. -/
theorem stockMarket_finiteTimeStabilizable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (noise : BernoulliWhiteNoise Ω P 20) :
    IsFiniteTimeStabilizable P stockMarketPlant noise 10 20 stockMarketWeights := by
  have hX : ∀ _ : Fin 21, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).PosDef :=
    fun _ ↦ PosDef.one
  have hX0 : fromBlocks (-(((20 : ℝ) / 10) • stockMarketWeights 0)) (projE₁ 1)ᵀ (projE₁ 1)
      (-(1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ≤ 0 := by
    rw [← projE₁_inv_le_iff_fromBlocks_le_zero (stockMarketWeights 0) PosDef.one 10 20]
    have hR0 : stockMarketWeights 0 = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [stockMarketWeights]
    rw [hR0, inv_one, Matrix.mul_one, projE₁_transpose_mul_projE₁, Matrix.le_iff]
    have hsub : ((20 : ℝ) / 10) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 =
        (((20 : ℝ) / 10) - 1) • 1 := by
      rw [sub_smul, one_smul]
    rw [hsub]
    exact PosSemidef.one.smul (by norm_num)
  have hXk : ∀ k : Fin 21, (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ≤
      (Rbar stockMarketWeights k)⁻¹ := fun k ↦ by
    have hRle : Rbar stockMarketWeights k ≤ 1 := by
      rw [Rbar_def, ← fromBlocks_one, Matrix.le_iff]
      have hdiff : fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 -
          fromBlocks (stockMarketWeights k) 0 0 (stockMarketWeights k) =
          fromBlocks (1 - stockMarketWeights k) 0 0 (1 - stockMarketWeights k) := by
        ext (i | i) (j | j) <;> simp [Matrix.one_apply]
      rw [hdiff]
      have hs := Matrix.le_iff.mp (stockMarketWeights_le_one k)
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero,
          ← conjTranspose_eq_transpose_of_trivial, hs.isHermitian.eq]
      · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, star_trivial,
          dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
        exact add_nonneg (hs.dotProduct_mulVec_nonneg _) (hs.dotProduct_mulVec_nonneg _)
    simpa only [inv_one] using (posDef_Rbar (stockMarketWeights_posDef k)).inv_le_inv hRle
  exact isFiniteTimeStabilizable_of_neg_repairedLMI_posDef P stockMarketPlant noise (by norm_num)
    (by norm_num) (by norm_num) stockMarketWeights_posDef stockMarketController hX hX0 hXk
    fun _ ↦ stockMarket_neg_repairedLMI_posDef noise.αBar_nonneg noise.αBar_le_one

/-- Open-loop instability of `stockMarketPlant`: with `ctrl = 0` and `F = 0`, the initial
condition `x₀ = 3` satisfies `x₀ᵀ R₀ x₀ = 9 ≤ 10`, yet `E[x₁ᵀ R₁ x₁] > 52 > 20` on
`productNoise 20 αBar` for every `αBar ∈ [0, 1]`. -/
theorem stockMarket_openLoop_not_finiteTimeStable {αBar : ℝ} (h0 : 0 ≤ αBar) (h1 : αBar ≤ 1) :
    ¬ IsFiniteTimeStable (productNoiseMeasure 20 αBar h0 h1) stockMarketPlant ⟨0, 0⟩ 0
      (productNoise 20 αBar h0 h1) 10 20 stockMarketWeights := by
  intro hstab
  set Pmeas := productNoiseMeasure 20 αBar h0 h1
  set noise := productNoise 20 αBar h0 h1
  let ξ : Fin 1 → ℝ := fun _ ↦ 3
  have hξ : ξ ⬝ᵥ (stockMarketWeights 0 *ᵥ ξ) ≤ 10 := by
    simp [ξ, stockMarketWeights, dotProduct, mulVec]; norm_num
  have hbound := hstab ξ hξ 1
  have hx1 : ∀ ω, state stockMarketPlant ⟨0, 0⟩ 0 noise ξ 1 ω =
      fun _ ↦ (11833 / 10000 + 12741 / 10000 : ℝ) * 3 +
        (8188 / 10000 + (-1491 / 10000) : ℝ) * 3 * noise.w 0 ω := fun ω ↦ by
    rw [state_succ_of_lt stockMarketPlant ⟨0, 0⟩ 0 noise ξ (by omega) ω, meanState_zero, state_zero]
    ext i; fin_cases i
    simp [stockMarketPlant, ξ, mulVec, dotProduct]; ring
  have hquad : ∀ ω, state stockMarketPlant ⟨0, 0⟩ 0 noise ξ 1 ω ⬝ᵥ
        (stockMarketWeights 1 *ᵥ state stockMarketPlant ⟨0, 0⟩ 0 noise ξ 1 ω) =
      Real.exp (-((1 : ℝ) / 10)) *
        ((11833 / 10000 + 12741 / 10000 : ℝ) * 3 +
          (8188 / 10000 + (-1491 / 10000) : ℝ) * 3 * noise.w 0 ω) ^ 2 := fun ω ↦ by
    rw [hx1 ω]; simp [stockMarketWeights, dotProduct, mulVec]; ring
  have hint_w1 : ∫ ω, ((11833 / 10000 + 12741 / 10000 : ℝ) * 3 +
      (8188 / 10000 + (-1491 / 10000) : ℝ) * 3 * noise.w 0 ω) ^ 2 ∂Pmeas =
      ((11833 / 10000 + 12741 / 10000 : ℝ) * 3) ^ 2 +
        ((8188 / 10000 + (-1491 / 10000) : ℝ) * 3) ^ 2 := by
    set a : ℝ := (11833 / 10000 + 12741 / 10000 : ℝ) * 3
    set b : ℝ := (8188 / 10000 + (-1491 / 10000) : ℝ) * 3
    have hexp : ∀ ω, (a + b * noise.w 0 ω) ^ 2 =
        (a ^ 2 + 2 * a * b * noise.w 0 ω) + b ^ 2 * (noise.w 0 ω) ^ 2 := fun ω ↦ by ring
    have hint1 : Integrable (fun ω ↦ a ^ 2 + 2 * a * b * noise.w 0 ω) Pmeas :=
      (integrable_const _).add ((noise.w_integrable 0).const_mul _)
    have hint2 : Integrable (fun ω ↦ b ^ 2 * (noise.w 0 ω) ^ 2) Pmeas :=
      (noise.w_sq_integrable 0).const_mul _
    simp_rw [hexp]
    rw [integral_add hint1 hint2,
      integral_add (integrable_const _) ((noise.w_integrable 0).const_mul _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul, noise.w_integral_zero 0, mul_zero,
      add_zero, integral_const_mul, noise.w_sq_integral_one 0, mul_one]
  change ∫ ω, state stockMarketPlant ⟨0, 0⟩ 0 noise ξ 1 ω ⬝ᵥ
      (stockMarketWeights 1 *ᵥ state stockMarketPlant ⟨0, 0⟩ 0 noise ξ 1 ω) ∂Pmeas ≤ 20 at hbound
  simp_rw [hquad] at hbound
  rw [integral_const_mul, hint_w1] at hbound
  have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-((1 : ℝ) / 10)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 10))]
  nlinarith

/-! ### 3. Non-diagonal 2D time-varying intended-domain witness -/

/-- Non-diagonal 2D LDMFS plant with all nine matrices nonzero and non-diagonal. -/
noncomputable def nonDiagPlant : Plant 2 2 2 2 where
  A₁ := !![1 / 10, 1 / 20; 1 / 20, 1 / 10]
  A₂ := !![1 / 20, 1 / 40; 1 / 40, 1 / 20]
  C₁ := !![1 / 10, 1 / 20; 1 / 20, 1 / 10]
  C₂ := !![1 / 20, 1 / 40; 1 / 40, 1 / 20]
  B := !![1, 1 / 4; 1 / 4, 1]
  D := !![1 / 2, 1 / 8; 1 / 8, 1 / 2]
  M := !![1 / 10, 1 / 20; 1 / 20, 1 / 10]
  N₁ := !![1 / 10, 1 / 20; 1 / 20, 1 / 10]
  N₂ := !![1 / 10, 1 / 20; 1 / 20, 1 / 10]

/-- Non-diagonal feedback controller for `nonDiagPlant`. -/
noncomputable def nonDiagController : Controller 2 2 where
  K₁ := !![-1 / 20, 1 / 40; 1 / 40, -1 / 20]
  K₂ := !![-1 / 20, 1 / 40; 1 / 40, -1 / 20]

/-- Non-diagonal time-varying positive definite weights `R₀, R₁, R₂` satisfying `1 ≤ R_k ≤ 3 • 1`.
-/
noncomputable def nonDiagWeights : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![2, 1; 1, 2], !![3 / 2, 1 / 2; 1 / 2, 3 / 2], !![5 / 4, 1 / 4; 1 / 4, 5 / 4]]

private lemma posSemidef_symm_two {a b : ℝ} (ha : 0 ≤ a - |b|) :
    (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, IsSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hq : star u ⬝ᵥ (!![a, b; b, a] *ᵥ u) =
        a * (u 0 ^ 2 + u 1 ^ 2) + 2 * b * (u 0 * u 1) := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have habs : -|b| * (u 0 ^ 2 + u 1 ^ 2) ≤ 2 * b * (u 0 * u 1) := by
      have h1 : 0 ≤ (u 0 + u 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (u 0 - u 1) ^ 2 := sq_nonneg _
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb]; nlinarith
      · rw [abs_of_nonpos hb]; nlinarith
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Positive definiteness of `nonDiagWeights k` for every `k : Fin 3`. -/
theorem nonDiagWeights_posDef (k : Fin 3) : (nonDiagWeights k).PosDef := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hdiff : (nonDiagWeights k - 1).PosSemidef := by
    fin_cases k
    · change (nonDiagWeights 0 - 1).PosSemidef
      have h : nonDiagWeights 0 - 1 = !![1, 1; 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1) (b := 1) (by norm_num)
    · change (nonDiagWeights 1 - 1).PosSemidef
      have h : nonDiagWeights 1 - 1 = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1 / 2) (b := 1 / 2) (by norm_num)
    · change (nonDiagWeights 2 - 1).PosSemidef
      have h : nonDiagWeights 2 - 1 = !![1 / 4, 1 / 4; 1 / 4, 1 / 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1 / 4) (b := 1 / 4) (by norm_num)
  simpa only [add_sub_cancel] using h1.add_posSemidef hdiff

private lemma nonDiagWeights_bounds (k : Fin 3) :
    1 ≤ nonDiagWeights k ∧ nonDiagWeights k ≤ (3 : ℝ) • 1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    fin_cases k
    · change (nonDiagWeights 0 - 1).PosSemidef
      have h : nonDiagWeights 0 - 1 = !![1, 1; 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1) (b := 1) (by norm_num)
    · change (nonDiagWeights 1 - 1).PosSemidef
      have h : nonDiagWeights 1 - 1 = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1 / 2) (b := 1 / 2) (by norm_num)
    · change (nonDiagWeights 2 - 1).PosSemidef
      have h : nonDiagWeights 2 - 1 = !![1 / 4, 1 / 4; 1 / 4, 1 / 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1 / 4) (b := 1 / 4) (by norm_num)
  · rw [Matrix.le_iff]
    fin_cases k
    · change ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nonDiagWeights 0).PosSemidef
      have h : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nonDiagWeights 0 =
          !![1, -1; -1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 1) (b := -1) (by norm_num)
    · change ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nonDiagWeights 1).PosSemidef
      have h : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nonDiagWeights 1 =
          !![3 / 2, -1 / 2; -1 / 2, 3 / 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 3 / 2) (b := -1 / 2) (by norm_num)
    · change ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nonDiagWeights 2).PosSemidef
      have h : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - nonDiagWeights 2 =
          !![7 / 4, -1 / 4; -1 / 4, 7 / 4] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonDiagWeights] <;> norm_num
      rw [h]; exact posSemidef_symm_two (a := 7 / 4) (b := -1 / 4) (by norm_num)

private lemma matrix_transpose_mul_le_frobenius_smul_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) {c : ℝ} (hc : ∑ i : ι, ∑ j : κ, A i j ^ 2 ≤ c) :
    Aᵀ * A ≤ c • (1 : Matrix κ κ ℝ) := by
  have hc' : ∑ j : κ, ∑ i : ι, (Aᵀ j i) ^ 2 ≤ c := by
    simpa only [transpose_apply] using (Finset.sum_comm (f := fun i j ↦ A i j ^ 2)).symm.trans_le hc
  simpa only [transpose_transpose] using matrix_mul_transpose_le_frobenius_smul_one Aᵀ hc'

/-- Strict feasibility of `repairedLMI` for `nonDiagPlant` and `nonDiagController` at
`αBar = 1 / 2`, `X = (1 / 3) • 1`, `γ = 1 / 2`. -/
theorem nonDiag_neg_repairedLMI_posDef :
    (-repairedLMI nonDiagPlant nonDiagController (1 / 2) ((1 / 3 : ℝ) • 1)
      ((1 / 3 : ℝ) • 1) (1 / 2)).PosDef := by
  have hH : (1 / 2 : ℝ) •
      (repairedLMIH0 nonDiagPlant (1 / 2) * (repairedLMIH0 nonDiagPlant (1 / 2))ᵀ) ≤
      (1 / 12 : ℝ) • 1 := by
    have hfrob : ∑ r : Fin 4 × (Fin 2 ⊕ Fin 2), ∑ c : Fin 2 ⊕ Fin 2,
        (repairedLMIH0 nonDiagPlant (1 / 2) r c) ^ 2 ≤ 1 / 6 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_four]
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hsq' : Real.sqrt (1 - 1 / 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      simp only [repairedLMIH0_apply, repairedLMIHBlocks_0, repairedLMIHBlocks_1,
        repairedLMIHBlocks_2, repairedLMIHBlocks_3, Fintype.sum_sum_type, Fin.sum_univ_two,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, nonDiagPlant, Matrix.mul_apply]
      simp_rw [mul_pow, neg_sq, mul_pow, hsq, hsq']
      norm_num
    have h1 := matrix_mul_transpose_le_frobenius_smul_one (repairedLMIH0 nonDiagPlant (1 / 2)) hfrob
    have h2 := _root_.smul_le_smul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [smul_smul] at h2
    have h2_eq : (1 / 2 : ℝ) * (1 / 6 : ℝ) = 1 / 12 := by norm_num
    change (1 / 2 : ℝ) • (repairedLMIH0 nonDiagPlant (1 / 2) *
        (repairedLMIH0 nonDiagPlant (1 / 2))ᵀ) ≤ ((1 / 2 : ℝ) * (1 / 6 : ℝ)) • 1 at h2
    rwa [h2_eq] at h2
  have hE : (repairedLMIE0 nonDiagPlant)ᵀ * repairedLMIE0 nonDiagPlant ≤ (1 / 4 : ℝ) • 1 := by
    refine matrix_transpose_mul_le_frobenius_smul_one (repairedLMIE0 nonDiagPlant) ?_
    simp only [repairedLMIE0_apply, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.add_apply, nonDiagPlant]
    norm_num
  have hS : (nomStepStack nonDiagPlant nonDiagController (1 / 2))ᵀ *
      nomStepStack nonDiagPlant nonDiagController (1 / 2) ≤ (1 / 4 : ℝ) • 1 := by
    refine matrix_transpose_mul_le_frobenius_smul_one
      (nomStepStack nonDiagPlant nonDiagController (1 / 2)) ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hsq' : Real.sqrt (1 - 1 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    simp only [nomStepStack_apply, nomStepBlocks_0, nomStepBlocks_1, nomStepBlocks_2,
      nomStepBlocks_3, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.smul_apply, smul_eq_mul, nonDiagPlant, nonDiagController, Matrix.add_apply,
      Matrix.mul_apply]
    simp only [mul_pow, hsq, hsq']
    norm_num
  refine neg_repairedLMI_posDef_of_scalarX nonDiagPlant nonDiagController (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH ?_
  have hlow : (1 / 12 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ≤
      (1 / 3 : ℝ) • 1 - ((1 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ)⁻¹) •
        ((repairedLMIE0 nonDiagPlant)ᵀ * repairedLMIE0 nonDiagPlant) -
      ((1 / 3 : ℝ) ^ 2 * ((1 / 3 : ℝ) - 1 / 12)⁻¹) •
        ((nomStepStack nonDiagPlant nonDiagController (1 / 2))ᵀ *
          nomStepStack nonDiagPlant nonDiagController (1 / 2)) := by
    have hE' := _root_.smul_le_smul_of_nonneg_left hE
      (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ)⁻¹)
    have hS' := _root_.smul_le_smul_of_nonneg_left hS
      (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ 2 * ((1 / 3 : ℝ) - 1 / 12)⁻¹)
    rw [smul_smul] at hE' hS'
    have hdom : (1 / 12 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ≤
        (1 / 3 : ℝ) • 1 - ((1 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ)⁻¹ * (1 / 4 : ℝ)) • 1 -
          ((1 / 3 : ℝ) ^ 2 * ((1 / 3 : ℝ) - 1 / 12)⁻¹ * (1 / 4 : ℝ)) • 1 := by
      rw [Matrix.le_iff, ← sub_smul, ← sub_smul, ← sub_smul]
      exact PosSemidef.one.smul (by norm_num)
    exact hdom.trans (sub_le_sub (sub_le_sub_left hE' _) hS')
  have h12 : ((1 / 12 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num)
  simpa only [add_sub_cancel] using h12.add_posSemidef (Matrix.le_iff.mp hlow)

/-- **2D non-diagonal intended-domain witness**: `nonDiagPlant` is finite-time stabilizable with
respect to `(ε₁ = 1, ε₂ = 3, T = 2, nonDiagWeights)` for any `BernoulliWhiteNoise Ω P 2` with
`noise.αBar = 1 / 2`. -/
theorem nonDiag_finiteTimeStabilizable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (noise : BernoulliWhiteNoise Ω P 2) (hα : noise.αBar = 1 / 2) :
    IsFiniteTimeStabilizable P nonDiagPlant noise 1 3 nonDiagWeights := by
  let X : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun _ ↦ (1 / 3 : ℝ) • 1
  have hX : ∀ k, (X k).PosDef := fun _ ↦ PosDef.one.smul (by norm_num)
  have hX0 : fromBlocks (-(((3 : ℝ) / 1) • nonDiagWeights 0)) (projE₁ 2)ᵀ (projE₁ 2)
      (-(X 0)) ≤ 0 := by
    rw [← projE₁_inv_le_iff_fromBlocks_le_zero (nonDiagWeights 0) (hX 0) 1 3]
    have hinv : ((1 / 3 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))⁻¹ =
        (3 : ℝ) • 1 := by
      let _ : Invertible (1 / 3 : ℝ) := invertibleOfNonzero (by norm_num)
      rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one]; norm_num
    dsimp only [X]
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, projE₁_transpose_mul_projE₁,
      div_one]
    exact _root_.smul_le_smul_of_nonneg_left (nonDiagWeights_bounds 0).1 (by norm_num)
  have hXk : ∀ k : Fin 3, X k ≤ (Rbar nonDiagWeights k)⁻¹ := fun k ↦ by
    have hRle : Rbar nonDiagWeights k ≤ (3 : ℝ) • 1 := by
      rw [Rbar_def, show ((3 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) =
          fromBlocks ((3 : ℝ) • 1) 0 0 ((3 : ℝ) • 1) from by
            ext (i | i) (j | j) <;> simp [Matrix.one_apply]]
      have hdiff : fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ((3 : ℝ) • 1) -
          fromBlocks (nonDiagWeights k) 0 0 (nonDiagWeights k) =
          fromBlocks ((3 : ℝ) • 1 - nonDiagWeights k) 0 0 ((3 : ℝ) • 1 - nonDiagWeights k) := by
        ext (i | i) (j | j) <;> simp
      rw [Matrix.le_iff, hdiff]
      have hs := Matrix.le_iff.mp (nonDiagWeights_bounds k).2
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero,
          ← conjTranspose_eq_transpose_of_trivial, hs.isHermitian.eq]
      · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, star_trivial,
          dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
        exact add_nonneg (hs.dotProduct_mulVec_nonneg _) (hs.dotProduct_mulVec_nonneg _)
    have hinv := (posDef_Rbar (nonDiagWeights_posDef k)).inv_le_inv hRle
    have h3 : ((3 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))⁻¹ = (1 / 3 : ℝ) • 1 := by
      let _ : Invertible (3 : ℝ) := invertibleOfNonzero (by norm_num)
      rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one]; norm_num
    rwa [h3] at hinv
  exact isFiniteTimeStabilizable_of_neg_repairedLMI_posDef P nonDiagPlant noise one_pos
    (by norm_num) (γ := 1 / 2) (by norm_num) nonDiagWeights_posDef nonDiagController hX hX0 hXk
    fun _ ↦ by rw [hα]; exact nonDiag_neg_repairedLMI_posDef

/-! ### 4. Lemma 3.3 subscript-mismatch counterexample (`ss.tex:523, 525`) -/

/-- Scalar plant (`C₁ = 1`, all other matrices `0`) witnessing time-varying `normC₁` step
dependence. -/
def subscriptMismatchPlant : Plant 1 1 1 1 where
  A₁ := 0
  A₂ := 0
  C₁ := 1
  C₂ := 0
  B := 0
  D := 0
  M := 0
  N₁ := 0
  N₂ := 0

/-- Time-varying positive definite weights `![1, 1, 4 • 1]` for `T = 2`. -/
noncomputable def subscriptMismatchWeights : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
  ![1, 1, (4 : ℝ) • 1]

/-- Positive definiteness of `subscriptMismatchWeights k`. -/
theorem subscriptMismatchWeights_posDef (k : Fin 3) : (subscriptMismatchWeights k).PosDef := by
  fin_cases k
  · exact PosDef.one
  · exact PosDef.one
  · exact PosDef.one.smul (by norm_num)

private lemma sqrtRbar_subM_0 : sqrtRbar subscriptMismatchWeights 0 = 1 := by
  have h0 : Rbar subscriptMismatchWeights 0 = 1 := by
    rw [Rbar_def]; ext (i | i) (j | j) <;> simp [subscriptMismatchWeights, Matrix.one_apply]
  rw [sqrtRbar_def, h0]
  exact CFC.sqrt_unique (a := (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) (b := 1)
    (Matrix.one_mul 1) PosSemidef.one.nonneg

private lemma sqrtRbar_subM_1 : sqrtRbar subscriptMismatchWeights 1 = 1 := by
  have h1 : Rbar subscriptMismatchWeights 1 = 1 := by
    rw [Rbar_def]; ext (i | i) (j | j) <;> simp [subscriptMismatchWeights, Matrix.one_apply]
  rw [sqrtRbar_def, h1]
  exact CFC.sqrt_unique (a := (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) (b := 1)
    (Matrix.one_mul 1) PosSemidef.one.nonneg

private lemma sqrtRbar_subM_2 : sqrtRbar subscriptMismatchWeights 2 = (2 : ℝ) • 1 := by
  have h2 : Rbar subscriptMismatchWeights 2 = (4 : ℝ) • 1 := by
    rw [Rbar_def]; ext (i | i) (j | j) <;> simp [subscriptMismatchWeights, Matrix.one_apply]
  rw [sqrtRbar_def, h2]
  exact CFC.sqrt_unique
    (a := (4 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) (b := (2 : ℝ) • 1)
    (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
    (PosSemidef.one.smul (by norm_num)).nonneg

/-- Step dependence of `normC₁`: on `subscriptMismatchWeights = ![1, 1, 4 • 1]`, the
normalized matrix `normC₁` differs between step `0` and step `1`. -/
theorem exists_normC₁_step_ne :
    normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 0 ≠
      normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 1 := by
  have hinv0 : invSqrtRbar subscriptMismatchWeights_posDef 0 = 1 := by
    rw [invSqrtRbar_def, PosDef.invSqrt_def, ← sqrtRbar_def, sqrtRbar_subM_0, inv_one]
  have hinv1 : invSqrtRbar subscriptMismatchWeights_posDef 1 = 1 := by
    rw [invSqrtRbar_def, PosDef.invSqrt_def, ← sqrtRbar_def, sqrtRbar_subM_1, inv_one]
  have hn0 : normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 0 =
      augC₁ subscriptMismatchPlant ⟨0, 0⟩ := by
    rw [normC₁_def, show (0 : Fin 2).succ = 1 from rfl, show (0 : Fin 2).castSucc = 0 from rfl,
      sqrtRbar_subM_1, hinv0, Matrix.one_mul, Matrix.mul_one]
  have hn1 : normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 1 =
      (2 : ℝ) • augC₁ subscriptMismatchPlant ⟨0, 0⟩ := by
    rw [normC₁_def, show (1 : Fin 2).succ = 2 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      sqrtRbar_subM_2, hinv1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  intro h
  rw [hn0, hn1] at h
  have hent := congr_fun₂ h (Sum.inr 0) (Sum.inl 0)
  simp [augC₁_def, subscriptMismatchPlant] at hent

/-- Failure of normalized-STM intertwining when freezing the `normC₁` subscript at `0`:
replacing `normC₁ ... 1` at step `1` with `normC₁ ... 0` in the `2`-step normalized STM
violates `(1 ⊗ₖ R̄₂^{1/2}) * φ_{2, 0} = φ̄_{2, 0} * R̄₀^{1/2}`. -/
theorem exists_frozen_phiBar_intertwine_failure :
    let F0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let B := augStepBlocks subscriptMismatchPlant ⟨0, 0⟩ F0 (1 / 2)
    let C₁₀ := normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 0
    let Bfrozen : ℕ → Fin 4 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun k ↦
      ![Real.sqrt (1 / 2) •
          (normA₁ subscriptMismatchPlant ⟨0, 0⟩ F0 (1 / 2) subscriptMismatchWeights_posDef
              ⟨0, by omega⟩ +
            normA₂ subscriptMismatchPlant F0 subscriptMismatchWeights_posDef ⟨0, by omega⟩),
        Real.sqrt (1 - 1 / 2) •
          normA₁ subscriptMismatchPlant ⟨0, 0⟩ F0 (1 / 2) subscriptMismatchWeights_posDef
            ⟨0, by omega⟩,
        Real.sqrt (1 / 2) • (C₁₀ +
          normC₂ subscriptMismatchPlant F0 subscriptMismatchWeights_posDef
            ⟨k % 2, Nat.mod_lt _ (by omega)⟩),
        Real.sqrt (1 - 1 / 2) • C₁₀]
    ((1 : Matrix (Fin (4 ^ 2)) (Fin (4 ^ 2)) ℝ) ⊗ₖ sqrtRbar subscriptMismatchWeights 2) *
        phiBlock B 0 2 ≠
      phiBlock Bfrozen 0 2 * sqrtRbar subscriptMismatchWeights 0 := by
  dsimp only
  intro h
  let p := eOuter 1 (2, eOuter 0 (2, 0))
  have hent := congr_fun₂ h (p, Sum.inr 0) (Sum.inl 0)
  have hp_eq :
      baseFourEquiv 2 p ∘ Fin.rev = Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 4) 2) 2 := by
    have hbf : baseFourEquiv 2 p = Fin.cons 2 (Fin.cons 2 Fin.elim0) := by
      have h1 : baseFourEquiv (1 + 1) (eOuter 1 (2, eOuter 0 (2, 0))) =
          Fin.cons 2 (baseFourEquiv 1 (eOuter 0 (2, 0))) := by
        rw [baseFourEquiv_eOuter]
      have h0 : baseFourEquiv (0 + 1) (eOuter 0 (2, 0)) =
          Fin.cons 2 (baseFourEquiv 0 0) := by
        rw [baseFourEquiv_eOuter]
      rw [baseFourEquiv_zero] at h0
      exact h1.trans (congrArg (Fin.cons 2) h0)
    rw [hbf, Fin.cons_comp_rev, Fin.cons_comp_rev]
    rfl
  have hL :
      (((1 : Matrix (Fin (4 ^ 2)) (Fin (4 ^ 2)) ℝ) ⊗ₖ sqrtRbar subscriptMismatchWeights 2) *
          phiBlock (augStepBlocks subscriptMismatchPlant ⟨0, 0⟩
            (0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (1 / 2)) 0 2)
        (p, Sum.inr 0) (Sum.inl 0) = 1 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow : ∀ q r,
        ((1 : Matrix (Fin (4 ^ 2)) (Fin (4 ^ 2)) ℝ) ⊗ₖ sqrtRbar subscriptMismatchWeights 2)
          (p, Sum.inr 0) (q, r) = if q = p then (if r = Sum.inr 0 then 2 else 0) else 0 :=
      fun q r ↦ by
        rw [kronecker_apply, Matrix.one_apply, sqrtRbar_subM_2, Matrix.smul_apply, Matrix.one_apply]
        by_cases hqp : q = p <;> by_cases hr : r = Sum.inr 0 <;> simp [hqp, hr, eq_comm]
    simp_rw [hrow, ite_mul, zero_mul]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp])
          (fun hp ↦ absurd (Finset.mem_univ p) hp),
      Finset.sum_eq_single (Sum.inr 0) (fun r _ hr ↦ by simp [hr])
          (fun hr ↦ absurd (Finset.mem_univ _) hr)]
    simp only [ite_true]
    have hstep2 : ∀ k, k < 2 →
        augStepBlocks subscriptMismatchPlant ⟨0, 0⟩ (0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) k
          2 = Real.sqrt (1 / 2) • fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 := fun k hk ↦ by
      rw [augStepBlocks_def, augLinearStepBlocks_of_lt _ _ _ _ _ hk, stepBlocks_two,
        augC₁_def, augC₂_def, deltaK₁_def, deltaK₂_def]
      ext (i | i) (j | j) <;>
        simp [subscriptMismatchPlant, Matrix.smul_apply, fromBlocks]
    rw [phiBlock_eq_pathMatrix, hp_eq, pathMatrix_snoc, pathMatrix_snoc, pathMatrix_zero,
      Matrix.mul_one, hstep2 _ (by omega), hstep2 _ (by omega)]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, fromBlocks_apply₁₁, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply_eq, mul_one, mul_zero, zero_add]
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hR :
      (phiBlock (fun k ↦ ![Real.sqrt (1 / 2) •
          (normA₁ subscriptMismatchPlant ⟨0, 0⟩ 0 (1 / 2) subscriptMismatchWeights_posDef
            ⟨0, by omega⟩ +
            normA₂ subscriptMismatchPlant 0 subscriptMismatchWeights_posDef ⟨0, by omega⟩),
        Real.sqrt (1 - 1 / 2) •
          normA₁ subscriptMismatchPlant ⟨0, 0⟩ 0 (1 / 2) subscriptMismatchWeights_posDef
            ⟨0, by omega⟩,
        Real.sqrt (1 / 2) •
          (normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 0 +
            normC₂ subscriptMismatchPlant 0 subscriptMismatchWeights_posDef
              ⟨k % 2, Nat.mod_lt _ (by omega)⟩),
        Real.sqrt (1 - 1 / 2) •
          normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 0]) 0 2 *
          sqrtRbar subscriptMismatchWeights 0) (p, Sum.inr 0) (Sum.inl 0) = 1 / 2 := by
    rw [sqrtRbar_subM_0, Matrix.mul_one]
    have hinv0 : invSqrtRbar subscriptMismatchWeights_posDef 0 = 1 := by
      rw [invSqrtRbar_def, PosDef.invSqrt_def, ← sqrtRbar_def, sqrtRbar_subM_0, inv_one]
    have hC0 : normC₁ subscriptMismatchPlant ⟨0, 0⟩ subscriptMismatchWeights_posDef 0 =
        fromBlocks 0 0 1 1 := by
      rw [normC₁_def, show (0 : Fin 2).succ = 1 from rfl, show (0 : Fin 2).castSucc = 0 from rfl,
        sqrtRbar_subM_1, hinv0, Matrix.one_mul, Matrix.mul_one, augC₁_def]
      simp [subscriptMismatchPlant]
    have hC2_0 :
        normC₂ subscriptMismatchPlant 0 subscriptMismatchWeights_posDef ⟨0, by omega⟩ = 0 := by
      simp [normC₂_def, augC₂_def, deltaK₁_def, deltaK₂_def]
    have hC2_1 :
        normC₂ subscriptMismatchPlant 0 subscriptMismatchWeights_posDef ⟨1, by omega⟩ = 0 := by
      simp [normC₂_def, augC₂_def, deltaK₁_def, deltaK₂_def]
    rw [phiBlock_eq_pathMatrix, hp_eq, pathMatrix_snoc, pathMatrix_snoc, pathMatrix_zero,
      Matrix.mul_one]
    have hvec2 : ∀ (k : ℕ) (M₀ M₁ M₂ M₃ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
        (![M₀, M₁, M₂, M₃] : Fin 4 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 2 = M₂ := by
      intro _ M₀ M₁ M₂ M₃; rfl
    rw [hvec2 1, hvec2 0, hC0, hC2_1, hC2_0]
    simp only [add_zero, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq, mul_one, mul_zero, zero_add]
    exact Real.mul_self_sqrt (by norm_num)
  rw [hL, hR] at hent
  norm_num at hent

end Papers.arxiv_2208_01414

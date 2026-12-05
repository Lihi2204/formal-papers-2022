/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03757.RelaxationSetup

/-!
# Relaxed Jacobi Splitting and Harmonic–Arithmetic Mean Extremal Bounds

Formalization of the relaxed Jacobi splitting identities, residual update formula, sign-typo
counterexample (`\eqref{JOR_splitting:eq}`), and harmonic–arithmetic mean extremal lemma
(`\ref{convex_comb:lem}`) from Andreas Frommer and Daniel B. Szyld, *On the Convergence of
Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear Systems of Equations*
(`arXiv:2209.03757`).

## Main declarations

* `Papers.arxiv_2209_03757.isMatrixSplitting_relaxedJacobi`,
  `Papers.arxiv_2209_03757.splittingIterMatrix_relaxedJacobi`,
  `Papers.arxiv_2209_03757.relaxStep_relaxedJacobi`,
  `Papers.arxiv_2209_03757.vecResidual_relaxStep_relaxedJacobi`,
  `Papers.arxiv_2209_03757.exists_relaxedJacobi_splitting_typo_counterexample`.
* `Papers.arxiv_2209_03757.inf_mul_le_sum_div_sum_inv`,
  `Papers.arxiv_2209_03757.sum_div_sum_inv_le_sup`,
  `Papers.arxiv_2209_03757.inf_mul_le_harmonic_mul_arith`,
  `Papers.arxiv_2209_03757.harmonic_mul_arith_le_sup`,
  `Papers.arxiv_2209_03757.inf_mul_le_harmonic_mul_arith_of_nonneg`,
  `Papers.arxiv_2209_03757.harmonic_mul_arith_le_sup_of_nonneg`.
* `Papers.arxiv_2209_03757.integral_randRelaxIter_one_randChoiceMeasure`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix NNReal ENNReal

/-! ### 1. Relaxed Jacobi splitting and counterexample witness -/

section RelaxedJacobi

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact relaxed Jacobi splitting: for `∀ i, A i i ≠ 0` and `ω ≠ 0`,
`(relaxedJacobiM A ω, relaxedJacobiN A ω)` is a nonsingular matrix splitting of `A`. -/
theorem isMatrixSplitting_relaxedJacobi [Field K] {A : Matrix ι ι K}
    (hdiag : ∀ i, A i i ≠ 0) {ω : K} (hω : ω ≠ 0) :
    A.IsMatrixSplitting (relaxedJacobiM A ω) (relaxedJacobiN A ω) := by
  rw [isMatrixSplitting_iff]
  refine ⟨?_, ?_⟩
  · rw [relaxedJacobiM_def,
      show ω⁻¹ • A.diagPart = (ω⁻¹ • (1 : Matrix ι ι K)) * A.diagPart by
        rw [smul_mul_assoc, Matrix.one_mul]]
    exact IsUnit.mul
      (isUnit_iff_exists_inv.mpr ⟨ω • (1 : Matrix ι ι K), by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hω, one_smul, Matrix.one_mul]⟩)
      (isUnit_diagPart_iff.mpr hdiag)
  · rw [relaxedJacobiM_def, relaxedJacobiN_def]
    have hd : ω⁻¹ • A.diagPart - ((ω⁻¹ - 1) • A.diagPart + A.jacobiOffDiag) =
        A.diagPart - A.jacobiOffDiag := by
      rw [sub_add_eq_sub_sub, ← sub_smul, sub_sub_cancel, one_smul]
    rw [hd, diagPart_def, ← jacobiDiag_def, jacobiDiag_sub_jacobiOffDiag]

/-- The stationary iteration matrix of `(relaxedJacobiM A ω, relaxedJacobiN A ω)` equals
`relaxedJacobiIter A ω`. -/
theorem splittingIterMatrix_relaxedJacobi [Field K] {A : Matrix ι ι K}
    (hdiag : ∀ i, A i i ≠ 0) {ω : K} (hω : ω ≠ 0) :
    splittingIterMatrix (relaxedJacobiM A ω) (relaxedJacobiN A ω) = relaxedJacobiIter A ω := by
  have hinv_M : (relaxedJacobiM A ω)⁻¹ = ω • A.diagPart⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [relaxedJacobiM_def, smul_mul_smul_comm, inv_mul_cancel₀ hω, one_smul,
        mul_nonsing_inv _ (A.diagPart.isUnit_iff_isUnit_det.mp (isUnit_diagPart_iff.mpr hdiag))])
  rw [splittingIterMatrix_def, hinv_M, relaxedJacobiN_def, smul_mul_assoc, Matrix.mul_add,
    Matrix.mul_smul, nonsing_inv_mul _ (A.diagPart.isUnit_iff_isUnit_det.mp
      (isUnit_diagPart_iff.mpr hdiag)), diagPart_def, ← jacobiDiag_def,
    ← jacobiIter_eq_inv_jacobiDiag_mul_jacobiOffDiag hdiag, smul_add, smul_smul,
    mul_sub, mul_inv_cancel₀ hω, mul_one, relaxedJacobiIter_def]

/-- Residual update identity for relaxed Jacobi / Gauss–Seidel / Gauss–Southwell:
`relaxStep (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) i x = x + (ω * r_i / a_{ii}) e_i`. -/
theorem relaxStep_relaxedJacobi [Field K] {A : Matrix ι ι K} (hdiag : ∀ i, A i i ≠ 0)
    (ω : K) (b x : ι → K) (i : ι) :
    relaxStep (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) i x =
      x + (ω * vecResidual A b x i / A i i) • Pi.single i (1 : K) := by
  have hinv_D : A.diagPart⁻¹ = diagonal (fun j ↦ (A j j)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [diagPart_def, diagonal_mul_diagonal]
      ext r c; rcases eq_or_ne r c with rfl | hrc
      · simp [mul_inv_cancel₀ (hdiag r)]
      · simp [hrc])
  have hc : (ω • (A.diagPart⁻¹ *ᵥ b)) i = ω * b i / A i i := by
    rw [Pi.smul_apply, smul_eq_mul, hinv_D, mulVec_diagonal, div_eq_mul_inv]
    ring
  have h1H : ((1 - relaxedJacobiIter A ω) *ᵥ x) i = ω * (A *ᵥ x) i / A i i := by
    have h1J : 1 - relaxedJacobiIter A ω = ω • (1 - A.jacobiIter) := by
      rw [relaxedJacobiIter_def, sub_add_eq_sub_sub, sub_smul, one_smul, sub_sub_cancel,
        ← smul_sub]
    have hjac_x : ((1 - A.jacobiIter) *ᵥ x) i = (A i i)⁻¹ * (A *ᵥ x) i := by
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct, mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i),
        jacobiIter_apply_self, zero_mul, zero_add]
      have hsum : (∑ j ∈ Finset.univ.erase i, A.jacobiIter i j * x j) =
          -(A i i)⁻¹ * ∑ j ∈ Finset.univ.erase i, A i j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [jacobiIter_apply_ne A (Finset.ne_of_mem_erase hj).symm, mul_assoc]
      rw [hsum, mul_add, ← mul_assoc, inv_mul_cancel₀ (hdiag i), one_mul]
      ring
    rw [h1J, smul_mulVec, Pi.smul_apply, smul_eq_mul, hjac_x, div_eq_mul_inv]
    ring
  rw [relaxStep_eq_add_single]
  congr 1
  ext l
  by_cases hli : l = i
  · subst hli
    simp only [precondResidual_apply, hc, h1H, vecResidual_apply, Pi.single_eq_same, Pi.smul_apply,
      smul_eq_mul, mul_one]
    ring
  · simp [hli]

/-- True residual update under one relaxed Jacobi step at coordinate `i`:
`r^{k+1} = r^k - (ω * r_i^k / a_{ii}) • (A *ᵥ e_i)`. -/
theorem vecResidual_relaxStep_relaxedJacobi [Field K] {A : Matrix ι ι K} (hdiag : ∀ i, A i i ≠ 0)
    (ω : K) (b x : ι → K) (i : ι) :
    vecResidual A b (relaxStep (relaxedJacobiIter A ω) (ω • (A.diagPart⁻¹ *ᵥ b)) i x) =
      vecResidual A b x - (ω * vecResidual A b x i / A i i) • (A *ᵥ Pi.single i (1 : K)) := by
  rw [relaxStep_relaxedJacobi hdiag, vecResidual_def, vecResidual_def, mulVec_add, mulVec_smul]
  ext l; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Counterexample for the sign typo in the relaxed Jacobi splitting equation:
with `A = 1 : Matrix (Fin 2) (Fin 2) ℝ` (`D = 1, B = 0`) and `ω = 3 / 2`, the standing
assumptions `A.PosDef` and `ω ∈ Set.Ioo (0 : ℝ) 2` hold, while
`ω⁻¹ • D - ((1 - ω⁻¹) • D + B)` equals `(1 / 3) • 1 ≠ A` and its iteration matrix differs
from `relaxedJacobiIter A ω`. -/
theorem exists_relaxedJacobi_splitting_typo_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ω : ℝ := 3 / 2
    let D := A.jacobiDiag
    let B := A.jacobiOffDiag
    A.PosDef ∧ ω ∈ Set.Ioo (0 : ℝ) 2 ∧
      (ω⁻¹ • D - ((1 - ω⁻¹) • D + B)) ≠ A ∧
      splittingIterMatrix (ω⁻¹ • D) ((1 - ω⁻¹) • D + B) ≠ relaxedJacobiIter A ω := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ω : ℝ := 3 / 2
  have hD : A.jacobiDiag = 1 := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp [A]
    · simp [A, hij]
  have hB : A.jacobiOffDiag = 0 := by
    rw [jacobiOffDiag_def, hD, show A = 1 from rfl, sub_self]
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [← diagonal_one]
    exact PosDef.diagonal fun _ ↦ zero_lt_one
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [hD, hB, add_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, A] at h00
    norm_num [ω] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have hinv : (ω⁻¹ • A.jacobiDiag)⁻¹ = ω • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.inv_eq_right_inv (by
        rw [hD, smul_mul_smul_comm, Matrix.one_mul]; norm_num [ω])
    rw [splittingIterMatrix_def, hinv, hD, hB, add_zero, smul_mul_smul_comm, Matrix.one_mul,
      relaxedJacobiIter_def] at h00
    simp only [ω, jacobiIter_apply_self, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_zero, add_zero] at h00
    norm_num at h00

end RelaxedJacobi

/-! ### 2. Harmonic–arithmetic mean extremal lemma -/

section HarmonicArithmetic

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Harmonic–arithmetic mean extremal lower bound: for `a i > 0`,
`min_i (γ_i * a_i) ≤ (∑ γ_i) / (∑ a_j⁻¹)`. -/
theorem inf_mul_le_sum_div_sum_inv {a γ : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i * a i) ≤ (∑ i, γ i) / ∑ j, (a j)⁻¹ := by
  have hinv_pos : 0 < ∑ j : ι, (a j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (ha j)) Finset.univ_nonempty
  rw [le_div_iff₀ hinv_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hinf := Finset.inf'_le (f := fun i ↦ γ i * a i) (Finset.mem_univ j)
  calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i * a i) * (a j)⁻¹
      ≤ (γ j * a j) * (a j)⁻¹ := mul_le_mul_of_nonneg_right hinf (inv_pos.mpr (ha j)).le
    _ = γ j := by rw [mul_assoc, mul_inv_cancel₀ (ha j).ne', mul_one]

/-- Harmonic–arithmetic mean extremal upper bound: for `a i > 0`,
`(∑ γ_i) / (∑ a_j⁻¹) ≤ max_i (γ_i * a_i)`. -/
theorem sum_div_sum_inv_le_sup {a γ : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (∑ i, γ i) / ∑ j, (a j)⁻¹ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ γ i * a i) := by
  have hinv_pos : 0 < ∑ j : ι, (a j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (ha j)) Finset.univ_nonempty
  rw [div_le_iff₀ hinv_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsup := Finset.le_sup' (f := fun i ↦ γ i * a i) (Finset.mem_univ j)
  calc γ j = (γ j * a j) * (a j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (ha j).ne', mul_one]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ γ i * a i) * (a j)⁻¹ :=
        mul_le_mul_of_nonneg_right hsup (inv_pos.mpr (ha j)).le

/-- Product of the harmonic mean of `a` and the arithmetic mean of `γ` is bounded below by
`min_i (γ_i * a_i)`. -/
theorem inf_mul_le_harmonic_mul_arith {a γ : ι → ℝ} (ha : ∀ i, 0 < a i) :
    let α := (Fintype.card ι : ℝ) / ∑ j, (a j)⁻¹
    let μ := (∑ i, γ i) / (Fintype.card ι : ℝ)
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i * a i) ≤ α * μ := by
  dsimp only
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_div_cancel₀' hn]
  exact inf_mul_le_sum_div_sum_inv ha

/-- Product of the harmonic mean of `a` and the arithmetic mean of `γ` is bounded above by
`max_i (γ_i * a_i)`. -/
theorem harmonic_mul_arith_le_sup {a γ : ι → ℝ} (ha : ∀ i, 0 < a i) :
    let α := (Fintype.card ι : ℝ) / ∑ j, (a j)⁻¹
    let μ := (∑ i, γ i) / (Fintype.card ι : ℝ)
    α * μ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ γ i * a i) := by
  dsimp only
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_div_cancel₀' hn]
  exact sum_div_sum_inv_le_sup ha

/-- Product of the harmonic mean of `a` and the arithmetic mean of `γ` is bounded below by
`min_i (γ_i * a_i)` under explicit nonnegativity of `γ`. -/
theorem inf_mul_le_harmonic_mul_arith_of_nonneg {a γ : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hγ : ∀ i, 0 ≤ γ i) :
    let α := (Fintype.card ι : ℝ) / ∑ j, (a j)⁻¹
    let μ := (∑ i, γ i) / (Fintype.card ι : ℝ)
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i * a i) ≤ α * μ := by
  by_cases hsum : ∑ i, γ i = 0
  · have hzero : ∀ i ∈ Finset.univ, γ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hγ i).mp hsum
    have hprod : ∀ i ∈ Finset.univ, γ i * a i = 0 := fun i hi ↦ by rw [hzero i hi, zero_mul]
    dsimp only
    rw [hsum, zero_div, mul_zero, Finset.inf'_congr Finset.univ_nonempty rfl hprod,
      Finset.inf'_const Finset.univ_nonempty 0]
  · exact inf_mul_le_harmonic_mul_arith ha

/-- Product of the harmonic mean of `a` and the arithmetic mean of `γ` is bounded above by
`max_i (γ_i * a_i)` under explicit nonnegativity of `γ`. -/
theorem harmonic_mul_arith_le_sup_of_nonneg {a γ : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hγ : ∀ i, 0 ≤ γ i) :
    let α := (Fintype.card ι : ℝ) / ∑ j, (a j)⁻¹
    let μ := (∑ i, γ i) / (Fintype.card ι : ℝ)
    α * μ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ γ i * a i) := by
  by_cases hsum : ∑ i, γ i = 0
  · have hzero : ∀ i ∈ Finset.univ, γ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hγ i).mp hsum
    have hprod : ∀ i ∈ Finset.univ, γ i * a i = 0 := fun i hi ↦ by rw [hzero i hi, zero_mul]
    dsimp only
    rw [hsum, zero_div, mul_zero, Finset.sup'_congr Finset.univ_nonempty rfl hprod,
      Finset.sup'_const Finset.univ_nonempty 0]
  · exact harmonic_mul_arith_le_sup ha

end HarmonicArithmetic

/-! ### 3. One-step expectation helper on `randChoiceMeasure` -/

section RandOneStep

/-- One-step expectation under `randChoiceMeasure` for any observable `Φ : (ι → R) → ℝ`. -/
theorem integral_randRelaxIter_one_randChoiceMeasure
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Ring R] (H : Matrix ι ι R) (c x₀ : ι → R) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (Φ : (ι → R) → ℝ) :
    ∫ s, Φ (randRelaxIter H c (fun n t ↦ t n) x₀ 1 s) ∂(randChoiceMeasure p hp0 hp1) =
      ∑ i : ι, p i * Φ (relaxStep H c i x₀) := by
  have hint := integral_randRelaxIter_succ_eq hp0 hp1 measurable_pi_apply
    (iIndepFun_randChoiceMeasure p hp0 hp1) (map_eval_randChoiceMeasure p hp0 hp1) H c x₀ 0 Φ
  simpa [integral_const] using hint

end RandOneStep

end Papers.arxiv_2209_03757

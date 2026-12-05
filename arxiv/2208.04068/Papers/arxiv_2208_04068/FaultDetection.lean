module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Stotsky, "Systematic Review of Newton-Schulz Iterations with Unified
   Factorizations : Integration in the Richardson Method and Application to Robust Failure
   Detection in Electrical Networks", arXiv:2208.04068 (2022-08-08),
   https://arxiv.org/abs/2208.04068. Copyright (c) 2022 Alexander Stotsky, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2208_04068.CombinedFactorization
public import Papers.arxiv_2208_04068.HarmonicInformation
public import Papers.arxiv_2208_04068.Richardson
public import Papers.arxiv_2208_04068.TikhonovRegularization

/-!
# Robust Fault Detection via Preconditioned Richardson and Tikhonov Regularization

End-to-end integration of Sections 2.4, 4, and 5 of Alexander Stotsky, *Systematic Review of
Newton-Schulz Iterations with Unified Factorizations : Integration in the Richardson Method and
Application to Robust Failure Detection in Electrical Networks* (`arXiv:2208.04068 (2022-08-08)`,
`Review_Stotsky_1.tex`):

1. **Combined-factorization Richardson integration (Sections 2.4 and 4)**:
   convergence of `Papers.arxiv_2208_04068.richardsonStepSeq` under
   `Papers.arxiv_2208_04068.combinedIter` and
   `Papers.arxiv_2208_04068.frozenSeq (Papers.arxiv_2208_04068.combinedIter A m G₀) K` for any
   order `1 ≤ m` whenever `spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`.
2. **Preconditioned Tikhonov-regularized Richardson convergence (Sections 4 and 5.3)**:
   diagonal preconditioner `Papers.arxiv_2208_04068.regPrecond`, spectral-radius contraction for
   `regInfoMatrix A β`, identification `(regInfoMatrix A β)⁻¹ *ᵥ (Aᵀ *ᵥ b) =
   A.tikhonovMatrix β *ᵥ b`, convergence of `richardsonStepSeq` to `A.tikhonovMatrix β *ᵥ b`
   across stationary, second-order Newton-Schulz, hyperpower, Durand, combined, and frozen
   preconditioner schedules, and zero-damping outer convergence to `A.pinv` as `β → 0⁺`.
3. **Uncorrupted SPD harmonic-regressor recovery (Sections 1, 4, and 5)**:
   direct Richardson recovery for general `PosDef` systems and exact recovery of `θ_star` from
   noiseless moving-window observations of `Papers.arxiv_2208_04068.harmonicRegressor` under
   `1 ≤ m`, `2 * m ≤ s ≤ k`, `0 < q₀`, and `(m : ℝ) * q₀ < Real.pi`.
4. **First-harmonic amplitude recovery and baseline accuracy (Section 5.4)**:
   `Papers.arxiv_2208_04068.firstHarmonicAmpSq` and
   `Papers.arxiv_2208_04068.firstHarmonicAmp` with continuity, convergence under regularized and
   uncorrupted Richardson iterations, zero-damping limit, and exact recovery on column-zeroed
   systems when parameters vanish on the faulted indices.
5. **End-to-end `Fin 10` Section 5.2–5.4 fault-detection theorem**:
   joint verification for `m = 5`, `q₀ = π / 10`, `s = k = 10`, faulted columns `{2, 3, 4}`,
   `β = 1 / 100`, and `ε = 1`.

## Main declarations

- **Combined-factorization Richardson integration**:
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_combinedIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq_combinedIter`.
- **Tikhonov-regularized Richardson convergence**:
  `Papers.arxiv_2208_04068.regPrecond`,
  `Papers.arxiv_2208_04068.regPrecond_def`,
  `Papers.arxiv_2208_04068.regPrecond_zero`,
  `Papers.arxiv_2208_04068.regPrecond_mul`,
  `Papers.arxiv_2208_04068.mul_regPrecond`,
  `Papers.arxiv_2208_04068.regPrecond_mulVec`,
  `Papers.arxiv_2208_04068.one_sub_regPrecond_mul`,
  `Papers.arxiv_2208_04068.isUnit_regPrecond`,
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_regPrecond_mul_lt_one`,
  `Papers.arxiv_2208_04068.regInfoMatrix_inv_mulVec_transpose`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_const`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_hyperpowerIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_durandIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_combinedIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_combinedIter`,
  `Papers.arxiv_2208_04068.tendsto_tikhonovMatrix_mulVec_nhdsWithin_zero`,
  `Papers.arxiv_2208_04068.tendsto_tikhonovMatrix_mulVec_coord_nhdsWithin_zero`.
- **Uncorrupted SPD & harmonic-regressor recovery**:
  `Papers.arxiv_2208_04068.spectralRadius_one_sub_inv_alphaPrecond_smul_lt_one`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_secondOrderIter_of_posDef`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_combinedIter_of_posDef`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_frozenSeq_secondOrderIter_of_posDef`,
  `Papers.arxiv_2208_04068.inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_harmonicInfoMatrix_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_harmonicInfoMatrix_combinedIter`,
  `Papers.arxiv_2208_04068.tendsto_richardsonStepSeq_harmonicInfoMatrix_frozenSeq_secondOrderIter`
  .
- **First-harmonic amplitude & baseline recovery**:
  `Papers.arxiv_2208_04068.firstHarmonicAmpSq`,
  `Papers.arxiv_2208_04068.firstHarmonicAmpSq_def`,
  `Papers.arxiv_2208_04068.firstHarmonicAmpSq_zero`,
  `Papers.arxiv_2208_04068.firstHarmonicAmpSq_nonneg`,
  `Papers.arxiv_2208_04068.continuous_firstHarmonicAmpSq`,
  `Papers.arxiv_2208_04068.firstHarmonicAmp`,
  `Papers.arxiv_2208_04068.firstHarmonicAmp_def`,
  `Papers.arxiv_2208_04068.firstHarmonicAmp_zero`,
  `Papers.arxiv_2208_04068.firstHarmonicAmp_nonneg`,
  `Papers.arxiv_2208_04068.sq_firstHarmonicAmp`,
  `Papers.arxiv_2208_04068.continuous_firstHarmonicAmp`,
  `Papers.arxiv_2208_04068.tendsto_firstHarmonicAmp_of_tendsto`,
  `Papers.arxiv_2208_04068.tendsto_firstHarmonicAmp_regInfoMatrix_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_firstHarmonicAmp_regInfoMatrix_frozenSeq`,
  `Papers.arxiv_2208_04068.tendsto_firstHarmonicAmp_regInfoMatrix_combinedIter`,
  `Papers.arxiv_2208_04068.tendsto_firstHarmonicAmp_harmonicInfoMatrix_secondOrderIter`,
  `Papers.arxiv_2208_04068.tendsto_firstHarmonicAmp_tikhonovMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2208_04068.zeroCols_mulVec_eq_of_eq_zero_on`,
  `Papers.arxiv_2208_04068.pinv_zeroCols_mulVec_eq_self`,
  `Papers.arxiv_2208_04068.tendsto_tikhonovMatrix_zeroCols_mulVec_eq_self`.
- **Concrete `Fin 10` end-to-end fault-detection & baseline theorems**:
  `Papers.arxiv_2208_04068.harmonic_fault_detection_fin_ten_end_to_end`,
  `Papers.arxiv_2208_04068.harmonic_fault_free_baseline_fin_ten`.

## Source correspondence

- `Review_Stotsky_1.tex` (`arXiv:2208.04068 (2022-08-08)`):
  - Section 2.4 & Section 4 (, , lines 361–389, 485–500):
    `tendsto_richardsonStepSeq_combinedIter`,
    `tendsto_richardsonStepSeq_frozenSeq_combinedIter`.
  - Section 5.3 & Section 4 (, , , lines 485–500,
    628–660):
    `regPrecond`, `spectralRadius_one_sub_regPrecond_mul_lt_one`,
    `regInfoMatrix_inv_mulVec_transpose`,
    `tendsto_richardsonStepSeq_regInfoMatrix_const`,
    `tendsto_richardsonStepSeq_regInfoMatrix_secondOrderIter`,
    `tendsto_richardsonStepSeq_regInfoMatrix_hyperpowerIter`,
    `tendsto_richardsonStepSeq_regInfoMatrix_durandIter`,
    `tendsto_richardsonStepSeq_regInfoMatrix_combinedIter`,
    `tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_secondOrderIter`,
    `tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_combinedIter`,
    `tendsto_tikhonovMatrix_mulVec_nhdsWithin_zero`,
    `tendsto_tikhonovMatrix_mulVec_coord_nhdsWithin_zero`.
  - Section 1 & Section 5 (, –, lines 211–215, 556–591):
    `tendsto_richardsonStepSeq_secondOrderIter_of_posDef`,
    `tendsto_richardsonStepSeq_combinedIter_of_posDef`,
    `tendsto_richardsonStepSeq_frozenSeq_secondOrderIter_of_posDef`,
    `inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless`,
    `tendsto_richardsonStepSeq_harmonicInfoMatrix_secondOrderIter`,
    `tendsto_richardsonStepSeq_harmonicInfoMatrix_combinedIter`,
    `tendsto_richardsonStepSeq_harmonicInfoMatrix_frozenSeq_secondOrderIter`.
  - Section 5.2–5.4 & Figure  (lines 517–520, 602–678):
    `firstHarmonicAmpSq`, `firstHarmonicAmp`,
    `tendsto_firstHarmonicAmp_regInfoMatrix_secondOrderIter`,
    `tendsto_firstHarmonicAmp_regInfoMatrix_frozenSeq`,
    `tendsto_firstHarmonicAmp_regInfoMatrix_combinedIter`,
    `tendsto_firstHarmonicAmp_harmonicInfoMatrix_secondOrderIter`,
    `tendsto_firstHarmonicAmp_tikhonovMatrix_nhdsWithin_zero`,
    `zeroCols_mulVec_eq_of_eq_zero_on`, `pinv_zeroCols_mulVec_eq_self`,
    `tendsto_tikhonovMatrix_zeroCols_mulVec_eq_self`,
    `harmonic_fault_detection_fin_ten_end_to_end`,
    `harmonic_fault_free_baseline_fin_ten`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2208_04068

/-! ### Section 1: Combined-factorization Richardson integration -/

section CombinedRichardson

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectralRadius_pow_map_ofReal_lt_one {F : Matrix n n ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hrho : spectralRadius ℂ (F.map Complex.ofRealHom) < 1) :
    spectralRadius ℂ ((F ^ p).map Complex.ofRealHom) < 1 := by
  have hpow : (F ^ p).map Complex.ofRealHom = (F.map Complex.ofRealHom) ^ p :=
    map_pow Complex.ofRealHom.mapMatrix F p
  rw [hpow]
  refine (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp ?_
  have hmul : Tendsto (fun k : ℕ ↦ p * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_left k hp)⟩
  exact (tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one_complex hrho hmul).congr
    fun k ↦ pow_mul _ p k

/-- Richardson iteration preconditioned by combined Newton-Schulz iterates
`combinedIter A m G₀` (`1 ≤ m`) over `ℝ`: if
`spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1`, then `IsUnit A` and
`richardsonStepSeq A (combinedIter A m G₀) b θ₀` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_combinedIter {A G₀ : Matrix n n ℝ} {m : ℕ} (hm : 1 ≤ m)
    (b θ₀ : n → ℝ) (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (combinedIter A m G₀) b θ₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_inv_of_one_sub_mul_tendsto_zero b θ₀ ?_
  have hexp : Tendsto (fun k : ℕ ↦ k * m ^ (k + 1) + m ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦
      ⟨B, fun k hk ↦ le_trans hk (le_trans (Nat.le_mul_of_pos_right k (pow_pos hm _))
        (Nat.le_add_right _ _))⟩
  have hpow := tendsto_pow_comp_atTop_nhds_zero_of_spectralRadius_lt_one hrho hexp
  exact hpow.congr fun k ↦ (one_sub_combinedIter_mul A m G₀ k).symm

/-- Convergence of `Matrix.richardsonStepSeq` with a frozen combined Newton-Schulz schedule
`frozenSeq (combinedIter A m G₀) K` (`1 ≤ m`) for any freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_frozenSeq_combinedIter {A G₀ : Matrix n n ℝ} {m : ℕ}
    (hm : 1 ≤ m) (b θ₀ : n → ℝ) (K : ℕ)
    (hrho : spectralRadius ℂ ((1 - G₀ * A).map Complex.ofRealHom) < 1) :
    IsUnit A ∧
      Tendsto (richardsonStepSeq A (frozenSeq (combinedIter A m G₀) K) b θ₀)
        atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  refine tendsto_richardsonStepSeq_frozenSeq (combinedIter A m G₀) b θ₀ K ?_
  rw [one_sub_combinedIter_mul]
  exact spectralRadius_pow_map_ofReal_lt_one
    (le_trans (Nat.one_le_pow K m hm) (Nat.le_add_left _ _)) hrho

end CombinedRichardson

/-! ### Section 2: Preconditioned Tikhonov-regularized Richardson convergence -/

section TikhonovPreconditioning

variable {l n : Type*} [Fintype l] [Fintype n] [DecidableEq n]

/-- Diagonal Richardson preconditioner `(alphaPrecond (regInfoMatrix A β) ε)⁻¹ • 1` for the
Tikhonov-regularized system `(β • 1 + Aᵀ * A) *ᵥ θ = Aᵀ *ᵥ b`. -/
noncomputable def regPrecond (A : Matrix l n ℝ) (β ε : ℝ) : Matrix n n ℝ :=
  (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • 1

/-- Definitional expansion of `Matrix.regPrecond`. -/
theorem regPrecond_def (A : Matrix l n ℝ) (β ε : ℝ) :
    regPrecond A β ε = (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • 1 := rfl

/-- At `A = 0` and `β = 0`, `Matrix.regPrecond` simplifies to `ε⁻¹ • 1`. -/
@[simp, grind =] theorem regPrecond_zero (ε : ℝ) :
    regPrecond (0 : Matrix l n ℝ) 0 ε = ε⁻¹ • 1 := by
  rw [regPrecond_def, regInfoMatrix_zero_matrix, zero_smul, alphaPrecond_zero]

/-- Left multiplication by `Matrix.regPrecond A β ε` acts as scalar multiplication by
`(alphaPrecond (regInfoMatrix A β) ε)⁻¹`. -/
@[simp, grind =] theorem regPrecond_mul (A : Matrix l n ℝ) (β ε : ℝ) (M : Matrix n n ℝ) :
    regPrecond A β ε * M = (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • M := by
  rw [regPrecond_def, smul_mul_assoc, Matrix.one_mul]

/-- Right multiplication by `Matrix.regPrecond A β ε` acts as scalar multiplication by
`(alphaPrecond (regInfoMatrix A β) ε)⁻¹`. -/
@[simp, grind =] theorem mul_regPrecond (A : Matrix l n ℝ) (β ε : ℝ) (M : Matrix n n ℝ) :
    M * regPrecond A β ε = (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • M := by
  rw [regPrecond_def, mul_smul_comm, Matrix.mul_one]

/-- Matrix-vector action of `Matrix.regPrecond A β ε` scales `v` by
`(alphaPrecond (regInfoMatrix A β) ε)⁻¹`. -/
@[simp, grind =] theorem regPrecond_mulVec (A : Matrix l n ℝ) (β ε : ℝ) (v : n → ℝ) :
    regPrecond A β ε *ᵥ v = (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • v := by
  rw [regPrecond_def, smul_mulVec, one_mulVec]

/-- Residual identity for `Matrix.regPrecond` applied to `Matrix.regInfoMatrix A β`:
`1 - regPrecond A β ε * regInfoMatrix A β =
  1 - (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • regInfoMatrix A β`. -/
theorem one_sub_regPrecond_mul (A : Matrix l n ℝ) (β ε : ℝ) :
    1 - regPrecond A β ε * regInfoMatrix A β =
      1 - (alphaPrecond (regInfoMatrix A β) ε)⁻¹ • regInfoMatrix A β := by
  rw [regPrecond_mul]

/-- For `0 < ε`, `Matrix.regPrecond A β ε` is invertible (`IsUnit`). -/
theorem isUnit_regPrecond (A : Matrix l n ℝ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (regPrecond A β ε) := by
  have hα : 0 < alphaPrecond (regInfoMatrix A β) ε := alphaPrecond_pos _ hε
  refine isUnit_iff_exists_inv.mpr ⟨alphaPrecond (regInfoMatrix A β) ε • 1, ?_⟩
  rw [regPrecond_mul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

/-- **Spectral contraction of the Tikhonov-regularized preconditioner**: for every matrix
`A : Matrix l n ℝ`, `0 < β`, and `0 < ε`, the preconditioned residual
`1 - regPrecond A β ε * regInfoMatrix A β` has complexified spectral radius strictly less than
`1`. -/
theorem spectralRadius_one_sub_regPrecond_mul_lt_one (A : Matrix l n ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) :
    spectralRadius ℂ ((1 - regPrecond A β ε * regInfoMatrix A β).map Complex.ofRealHom) < 1 := by
  rw [one_sub_regPrecond_mul]
  exact (spectralRadius_one_sub_inv_alphaPrecond_lt_one (posDef_regInfoMatrix A hβ) hε).2.2.1

/-- For `0 < β`, solving `regInfoMatrix A β` against `Aᵀ *ᵥ b` yields `A.tikhonovMatrix β *ᵥ b`:
`(regInfoMatrix A β)⁻¹ *ᵥ (Aᵀ *ᵥ b) = A.tikhonovMatrix β *ᵥ b`. -/
theorem regInfoMatrix_inv_mulVec_transpose (A : Matrix l n ℝ) {β : ℝ} (hβ : 0 < β)
    (b : l → ℝ) :
    (regInfoMatrix A β)⁻¹ *ᵥ (Aᵀ *ᵥ b) = A.tikhonovMatrix β *ᵥ b := by
  have hdet : IsUnit (regInfoMatrix A β).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_regInfoMatrix A hβ).isUnit
  refine (regInfoMatrix_mulVec_eq_iff_tikhonov A hβ _ b).mp ?_
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Convergence of stationary preconditioned Richardson iteration on the regularized normal system
`regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_const (A : Matrix l n ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β) (fun _ ↦ regPrecond A β ε) (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_of_spectralRadius_lt_one (Aᵀ *ᵥ b) θ₀
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- Convergence of second-order Newton-Schulz preconditioned Richardson iteration on
`regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_secondOrderIter (A : Matrix l n ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β)
        (secondOrderIter (regInfoMatrix A β) (regPrecond A β ε)) (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_secondOrderIter (Aᵀ *ᵥ b) θ₀
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- Convergence of order-`m` (`2 ≤ m`) hyperpower Newton-Schulz preconditioned Richardson
iteration on `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_hyperpowerIter (A : Matrix l n ℝ) {m : ℕ}
    (hm : 2 ≤ m) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β)
        (hyperpowerIter (regInfoMatrix A β) m (regPrecond A β ε)) (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_hyperpowerIter hm (Aᵀ *ᵥ b) θ₀
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- Convergence of Durand preconditioned Richardson iteration on
`regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_durandIter (A : Matrix l n ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β)
        (durandIter (regInfoMatrix A β) (regPrecond A β ε)) (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_durandIter (Aᵀ *ᵥ b) θ₀
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- Convergence of order-`m` (`1 ≤ m`) combined Newton-Schulz preconditioned Richardson iteration
on `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_combinedIter (A : Matrix l n ℝ) {m : ℕ}
    (hm : 1 ≤ m) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β)
        (combinedIter (regInfoMatrix A β) m (regPrecond A β ε)) (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_combinedIter hm (Aᵀ *ᵥ b) θ₀
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- Convergence of frozen second-order Newton-Schulz preconditioned Richardson iteration on
`regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b` for any freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_secondOrderIter (A : Matrix l n ℝ)
    {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ) (K : ℕ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β)
        (frozenSeq (secondOrderIter (regInfoMatrix A β) (regPrecond A β ε)) K)
        (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_frozenSeq_secondOrderIter (Aᵀ *ᵥ b) θ₀ K
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- Convergence of frozen order-`m` (`1 ≤ m`) combined Newton-Schulz preconditioned Richardson
iteration on `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b` to `A.tikhonovMatrix β *ᵥ b` for any freeze
index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_combinedIter (A : Matrix l n ℝ)
    {m : ℕ} (hm : 1 ≤ m) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (b : l → ℝ) (θ₀ : n → ℝ)
    (K : ℕ) :
    Tendsto
      (richardsonStepSeq (regInfoMatrix A β)
        (frozenSeq (combinedIter (regInfoMatrix A β) m (regPrecond A β ε)) K)
        (Aᵀ *ᵥ b) θ₀)
      atTop (𝓝 (A.tikhonovMatrix β *ᵥ b)) := by
  rw [← regInfoMatrix_inv_mulVec_transpose A hβ b]
  exact (tendsto_richardsonStepSeq_frozenSeq_combinedIter hm (Aᵀ *ᵥ b) θ₀ K
    (spectralRadius_one_sub_regPrecond_mul_lt_one A hβ hε)).2

/-- **Zero-damping outer consistency (EuclideanSpace form)**: as `β → 0⁺`,
`WithLp.toLp 2 (A.tikhonovMatrix β *ᵥ b)` converges to `A.pinv.toEuclideanLin (WithLp.toLp 2 b)`.
-/
theorem tendsto_tikhonovMatrix_mulVec_nhdsWithin_zero [DecidableEq l] (A : Matrix l n ℝ)
    (b : l → ℝ) :
    Tendsto (fun β : ℝ ↦ WithLp.toLp 2 (A.tikhonovMatrix β *ᵥ b)) (𝓝[>] 0)
      (𝓝 (A.pinv.toEuclideanLin (WithLp.toLp 2 b))) := by
  refine tendsto_regInfoMatrix_sol_nhdsWithin_zero A b (fun β ↦ A.tikhonovMatrix β *ᵥ b) ?_
  intro β hβ
  exact (regInfoMatrix_mulVec_eq_iff_tikhonov A hβ (A.tikhonovMatrix β *ᵥ b) b).mpr rfl

/-- **Zero-damping outer consistency (coordinate form)**: as `β → 0⁺`,
`A.tikhonovMatrix β *ᵥ b` converges to `A.pinv *ᵥ b` in `n → ℝ`. -/
theorem tendsto_tikhonovMatrix_mulVec_coord_nhdsWithin_zero (A : Matrix l n ℝ) (b : l → ℝ) :
    Tendsto (fun β : ℝ ↦ A.tikhonovMatrix β *ᵥ b) (𝓝[>] 0) (𝓝 (A.pinv *ᵥ b)) := by
  classical
  have hcomp := ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).tendsto _).comp
    (tendsto_tikhonovMatrix_mulVec_nhdsWithin_zero A b)
  have hpinv : (A.pinv.toEuclideanLin (WithLp.toLp 2 b)).ofLp = A.pinv *ᵥ b := by
    simp [toEuclideanLin, toLpLin_apply]
  simpa [Function.comp_def, hpinv] using hcomp

end TikhonovPreconditioning

/-! ### Section 3: Uncorrupted SPD and harmonic-regressor recovery -/

section UncorruptedHarmonic

/-- For a positive definite matrix `A : Matrix n n ℝ` and `0 < ε`, the diagonal preconditioner
`(alphaPrecond A ε)⁻¹ • 1` yields a strict spectral-radius contraction
`spectralRadius ℂ ((1 - ((alphaPrecond A ε)⁻¹ • 1) * A).map Complex.ofRealHom) < 1`. -/
theorem spectralRadius_one_sub_inv_alphaPrecond_smul_lt_one {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    spectralRadius ℂ ((1 - ((alphaPrecond A ε)⁻¹ • 1) * A).map Complex.ofRealHom) < 1 := by
  rw [smul_mul_assoc, Matrix.one_mul]
  exact (spectralRadius_one_sub_inv_alphaPrecond_lt_one hA hε).2.2.1

/-- Direct convergence of second-order Newton-Schulz preconditioned Richardson iteration to
`A⁻¹ *ᵥ b` for any `PosDef` matrix `A : Matrix n n ℝ` with `G₀ = (alphaPrecond A ε)⁻¹ • 1`
(`0 < ε`). -/
theorem tendsto_richardsonStepSeq_secondOrderIter_of_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (b θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq A (secondOrderIter A ((alphaPrecond A ε)⁻¹ • 1)) b θ₀)
      atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  (tendsto_richardsonStepSeq_secondOrderIter b θ₀
    (spectralRadius_one_sub_inv_alphaPrecond_smul_lt_one hA hε)).2

/-- Direct convergence of order-`m` (`1 ≤ m`) combined Newton-Schulz preconditioned Richardson
iteration to `A⁻¹ *ᵥ b` for any `PosDef` matrix `A : Matrix n n ℝ` with
`G₀ = (alphaPrecond A ε)⁻¹ • 1` (`0 < ε`). -/
theorem tendsto_richardsonStepSeq_combinedIter_of_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (b θ₀ : n → ℝ) :
    Tendsto
      (richardsonStepSeq A (combinedIter A m ((alphaPrecond A ε)⁻¹ • 1)) b θ₀)
      atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  (tendsto_richardsonStepSeq_combinedIter hm b θ₀
    (spectralRadius_one_sub_inv_alphaPrecond_smul_lt_one hA hε)).2

/-- Direct convergence of frozen second-order Newton-Schulz preconditioned Richardson iteration
to `A⁻¹ *ᵥ b` for any `PosDef` matrix `A : Matrix n n ℝ` with `G₀ = (alphaPrecond A ε)⁻¹ • 1`
(`0 < ε`) and freeze index `K : ℕ`. -/
theorem tendsto_richardsonStepSeq_frozenSeq_secondOrderIter_of_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (b θ₀ : n → ℝ) (K : ℕ) :
    Tendsto
      (richardsonStepSeq A (frozenSeq (secondOrderIter A ((alphaPrecond A ε)⁻¹ • 1)) K) b θ₀)
      atTop (𝓝 (A⁻¹ *ᵥ b)) :=
  (tendsto_richardsonStepSeq_frozenSeq_secondOrderIter b θ₀ K
    (spectralRadius_one_sub_inv_alphaPrecond_smul_lt_one hA hε)).2

/-- **Exact noiseless harmonic-regressor inverse solution**: under `1 ≤ m`, `2 * m ≤ s ≤ k`,
`0 < q₀`, `(m : ℝ) * q₀ < Real.pi`, and noiseless observations
`y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star` on `movingWindowSet k s`, the normal-system solution
`(harmonicInfoMatrix q₀ m k s)⁻¹ *ᵥ normalRhsVec (harmonicRegressor q₀ m) y
(movingWindowSet k s)` equals `θ_star`. -/
theorem inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless {q₀ : ℝ} {m k s : ℕ} (hm : 1 ≤ m)
    (hs : 2 * m ≤ s) (hk : s ≤ k) (hq₀ : 0 < q₀) (hpi : (m : ℝ) * q₀ < Real.pi)
    (y : ℕ → ℝ) (θ_star : Fin (2 * m) → ℝ)
    (hy : ∀ p ∈ movingWindowSet k s, y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star) :
    (harmonicInfoMatrix q₀ m k s)⁻¹ *ᵥ
        normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s) =
      θ_star := by
  have hpd : (harmonicInfoMatrix q₀ m k s).PosDef :=
    posDef_harmonicInfoMatrix_of_mul_lt_pi hm hs hk hq₀ hpi
  have hdet : IsUnit (harmonicInfoMatrix q₀ m k s).det :=
    (isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hsol :
      normalInfoMatrix (harmonicRegressor q₀ m) (movingWindowSet k s) *ᵥ
          ((harmonicInfoMatrix q₀ m k s)⁻¹ *ᵥ
            normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s)) =
        normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s) := by
    rw [← harmonicInfoMatrix_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  exact (normalInfoMatrix_mulVec_eq_iff_eq_of_noiseless (harmonicRegressor q₀ m) y
    (movingWindowSet k s) θ_star _ hy
    (by rw [← harmonicInfoMatrix_def]; exact hpd.isUnit)).mp hsol

/-- **Uncorrupted harmonic-regressor recovery (second-order Newton-Schulz Richardson)**: under
`1 ≤ m`, `2 * m ≤ s ≤ k`, `0 < q₀`, `(m : ℝ) * q₀ < Real.pi`, `0 < ε`, and noiseless signal
`y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star` on `movingWindowSet k s`, `richardsonStepSeq` on
`H := harmonicInfoMatrix q₀ m k s` with `secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)` converges
to `θ_star`. -/
theorem tendsto_richardsonStepSeq_harmonicInfoMatrix_secondOrderIter {q₀ : ℝ} {m k s : ℕ}
    (hm : 1 ≤ m) (hs : 2 * m ≤ s) (hk : s ≤ k) (hq₀ : 0 < q₀) (hpi : (m : ℝ) * q₀ < Real.pi)
    (y : ℕ → ℝ) (θ_star : Fin (2 * m) → ℝ)
    (hy : ∀ p ∈ movingWindowSet k s, y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star)
    {ε : ℝ} (hε : 0 < ε) (θ₀ : Fin (2 * m) → ℝ) :
    let H := harmonicInfoMatrix q₀ m k s
    let b := normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s)
    Tendsto (richardsonStepSeq H (secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)) b θ₀)
      atTop (𝓝 θ_star) := by
  dsimp only
  have hpd := posDef_harmonicInfoMatrix_of_mul_lt_pi hm hs hk hq₀ hpi
  rw [← inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless hm hs hk hq₀ hpi y θ_star hy]
  exact tendsto_richardsonStepSeq_secondOrderIter_of_posDef hpd hε _ θ₀

/-- **Uncorrupted harmonic-regressor recovery (combined Newton-Schulz Richardson)**: under
`1 ≤ m`, `2 * m ≤ s ≤ k`, `0 < q₀`, `(m : ℝ) * q₀ < Real.pi`, `1 ≤ r`, `0 < ε`, and noiseless
signal `y`, `richardsonStepSeq` on `H := harmonicInfoMatrix q₀ m k s` with
`combinedIter H r ((alphaPrecond H ε)⁻¹ • 1)` converges to `θ_star`. -/
theorem tendsto_richardsonStepSeq_harmonicInfoMatrix_combinedIter {q₀ : ℝ} {m k s r : ℕ}
    (hm : 1 ≤ m) (hs : 2 * m ≤ s) (hk : s ≤ k) (hq₀ : 0 < q₀) (hpi : (m : ℝ) * q₀ < Real.pi)
    (hr : 1 ≤ r) (y : ℕ → ℝ) (θ_star : Fin (2 * m) → ℝ)
    (hy : ∀ p ∈ movingWindowSet k s, y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star)
    {ε : ℝ} (hε : 0 < ε) (θ₀ : Fin (2 * m) → ℝ) :
    let H := harmonicInfoMatrix q₀ m k s
    let b := normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s)
    Tendsto (richardsonStepSeq H (combinedIter H r ((alphaPrecond H ε)⁻¹ • 1)) b θ₀)
      atTop (𝓝 θ_star) := by
  dsimp only
  have hpd := posDef_harmonicInfoMatrix_of_mul_lt_pi hm hs hk hq₀ hpi
  rw [← inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless hm hs hk hq₀ hpi y θ_star hy]
  exact tendsto_richardsonStepSeq_combinedIter_of_posDef hpd hr hε _ θ₀

/-- **Uncorrupted harmonic-regressor recovery (frozen second-order Richardson)**: under `1 ≤ m`,
`2 * m ≤ s ≤ k`, `0 < q₀`, `(m : ℝ) * q₀ < Real.pi`, `0 < ε`, `K : ℕ`, and noiseless signal
`y`, `richardsonStepSeq` on `H := harmonicInfoMatrix q₀ m k s` with
`frozenSeq (secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)) K` converges to `θ_star`. -/
theorem tendsto_richardsonStepSeq_harmonicInfoMatrix_frozenSeq_secondOrderIter {q₀ : ℝ}
    {m k s : ℕ} (hm : 1 ≤ m) (hs : 2 * m ≤ s) (hk : s ≤ k) (hq₀ : 0 < q₀)
    (hpi : (m : ℝ) * q₀ < Real.pi) (y : ℕ → ℝ) (θ_star : Fin (2 * m) → ℝ)
    (hy : ∀ p ∈ movingWindowSet k s, y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star)
    {ε : ℝ} (hε : 0 < ε) (θ₀ : Fin (2 * m) → ℝ) (K : ℕ) :
    let H := harmonicInfoMatrix q₀ m k s
    let b := normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s)
    Tendsto
      (richardsonStepSeq H (frozenSeq (secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)) K) b θ₀)
      atTop (𝓝 θ_star) := by
  dsimp only
  have hpd := posDef_harmonicInfoMatrix_of_mul_lt_pi hm hs hk hq₀ hpi
  rw [← inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless hm hs hk hq₀ hpi y θ_star hy]
  exact tendsto_richardsonStepSeq_frozenSeq_secondOrderIter_of_posDef hpd hε _ θ₀ K

end UncorruptedHarmonic

/-! ### Section 4: First-harmonic amplitude recovery and baseline accuracy -/

section FirstHarmonicAmplitude

/-- Squared amplitude `θ[0]^2 + θ[1]^2` of the fundamental (first) harmonic component of a
parameter vector `θ : Fin (2 * m) → ℝ` (`1 ≤ m`). -/
def firstHarmonicAmpSq {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) : ℝ :=
  θ ⟨0, by omega⟩ ^ 2 + θ ⟨1, by omega⟩ ^ 2

/-- Definitional expansion of `Matrix.firstHarmonicAmpSq`. -/
theorem firstHarmonicAmpSq_def {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) :
    firstHarmonicAmpSq hm θ = θ ⟨0, by omega⟩ ^ 2 + θ ⟨1, by omega⟩ ^ 2 := rfl

/-- The squared first-harmonic amplitude of `0` is `0`. -/
@[simp, grind =] theorem firstHarmonicAmpSq_zero {m : ℕ} (hm : 1 ≤ m) :
    firstHarmonicAmpSq hm 0 = 0 := by
  simp [firstHarmonicAmpSq_def]

/-- `Matrix.firstHarmonicAmpSq hm θ` is always nonnegative. -/
theorem firstHarmonicAmpSq_nonneg {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) :
    0 ≤ firstHarmonicAmpSq hm θ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Continuity of `Matrix.firstHarmonicAmpSq hm` on `Fin (2 * m) → ℝ`. -/
theorem continuous_firstHarmonicAmpSq {m : ℕ} (hm : 1 ≤ m) :
    Continuous (firstHarmonicAmpSq hm) := by
  have hfn : firstHarmonicAmpSq hm = fun θ ↦ θ ⟨0, by omega⟩ ^ 2 + θ ⟨1, by omega⟩ ^ 2 :=
    funext (firstHarmonicAmpSq_def hm)
  rw [hfn]
  exact ((continuous_apply (⟨0, by omega⟩ : Fin (2 * m))).pow 2).add
    ((continuous_apply (⟨1, by omega⟩ : Fin (2 * m))).pow 2)

/-- First-harmonic amplitude `√(θ[0]^2 + θ[1]^2)` of a harmonic parameter vector
`θ : Fin (2 * m) → ℝ` (`1 ≤ m`). -/
noncomputable def firstHarmonicAmp {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) : ℝ :=
  Real.sqrt (firstHarmonicAmpSq hm θ)

/-- Definitional expansion of `Matrix.firstHarmonicAmp`. -/
theorem firstHarmonicAmp_def {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) :
    firstHarmonicAmp hm θ = Real.sqrt (firstHarmonicAmpSq hm θ) := rfl

/-- The first-harmonic amplitude of `0` is `0`. -/
@[simp, grind =] theorem firstHarmonicAmp_zero {m : ℕ} (hm : 1 ≤ m) :
    firstHarmonicAmp hm 0 = 0 := by
  simp [firstHarmonicAmp_def]

/-- `Matrix.firstHarmonicAmp hm θ` is always nonnegative. -/
theorem firstHarmonicAmp_nonneg {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) :
    0 ≤ firstHarmonicAmp hm θ :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.firstHarmonicAmp hm θ` recovers `Matrix.firstHarmonicAmpSq hm θ`. -/
theorem sq_firstHarmonicAmp {m : ℕ} (hm : 1 ≤ m) (θ : Fin (2 * m) → ℝ) :
    firstHarmonicAmp hm θ ^ 2 = firstHarmonicAmpSq hm θ :=
  Real.sq_sqrt (firstHarmonicAmpSq_nonneg hm θ)

/-- Continuity of `Matrix.firstHarmonicAmp hm` on `Fin (2 * m) → ℝ`. -/
theorem continuous_firstHarmonicAmp {m : ℕ} (hm : 1 ≤ m) :
    Continuous (firstHarmonicAmp hm) :=
  Real.continuous_sqrt.comp (continuous_firstHarmonicAmpSq hm)

/-- Any converging family of parameter vectors induces convergence of their first-harmonic
amplitudes. -/
theorem tendsto_firstHarmonicAmp_of_tendsto {α : Type*} {l : Filter α} {m : ℕ} (hm : 1 ≤ m)
    {θ : α → Fin (2 * m) → ℝ} {θ_star : Fin (2 * m) → ℝ} (ht : Tendsto θ l (𝓝 θ_star)) :
    Tendsto (fun a ↦ firstHarmonicAmp hm (θ a)) l (𝓝 (firstHarmonicAmp hm θ_star)) :=
  ((continuous_firstHarmonicAmp hm).tendsto θ_star).comp ht

/-- Convergence of the first-harmonic amplitude under second-order Newton-Schulz preconditioned
Richardson iteration on `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b`. -/
theorem tendsto_firstHarmonicAmp_regInfoMatrix_secondOrderIter {l : Type*} [Fintype l]
    {m : ℕ} (hm : 1 ≤ m) (A : Matrix l (Fin (2 * m)) ℝ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (b : l → ℝ) (θ₀ : Fin (2 * m) → ℝ) :
    Tendsto
      (fun k ↦ firstHarmonicAmp hm (richardsonStepSeq (regInfoMatrix A β)
        (secondOrderIter (regInfoMatrix A β) (regPrecond A β ε)) (Aᵀ *ᵥ b) θ₀ k))
      atTop (𝓝 (firstHarmonicAmp hm (A.tikhonovMatrix β *ᵥ b))) :=
  tendsto_firstHarmonicAmp_of_tendsto hm
    (tendsto_richardsonStepSeq_regInfoMatrix_secondOrderIter A hβ hε b θ₀)

/-- Convergence of the first-harmonic amplitude under frozen second-order Newton-Schulz
preconditioned Richardson iteration on `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b`. -/
theorem tendsto_firstHarmonicAmp_regInfoMatrix_frozenSeq {l : Type*} [Fintype l] {m : ℕ}
    (hm : 1 ≤ m) (A : Matrix l (Fin (2 * m)) ℝ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (b : l → ℝ) (θ₀ : Fin (2 * m) → ℝ) (K : ℕ) :
    Tendsto
      (fun k ↦ firstHarmonicAmp hm (richardsonStepSeq (regInfoMatrix A β)
        (frozenSeq (secondOrderIter (regInfoMatrix A β) (regPrecond A β ε)) K) (Aᵀ *ᵥ b) θ₀ k))
      atTop (𝓝 (firstHarmonicAmp hm (A.tikhonovMatrix β *ᵥ b))) :=
  tendsto_firstHarmonicAmp_of_tendsto hm
    (tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_secondOrderIter A hβ hε b θ₀ K)

/-- Convergence of the first-harmonic amplitude under order-`r` (`1 ≤ r`) combined Newton-Schulz
preconditioned Richardson iteration on `regInfoMatrix A β *ᵥ θ = Aᵀ *ᵥ b`. -/
theorem tendsto_firstHarmonicAmp_regInfoMatrix_combinedIter {l : Type*} [Fintype l] {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (A : Matrix l (Fin (2 * m)) ℝ) {β ε : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (b : l → ℝ) (θ₀ : Fin (2 * m) → ℝ) :
    Tendsto
      (fun k ↦ firstHarmonicAmp hm (richardsonStepSeq (regInfoMatrix A β)
        (combinedIter (regInfoMatrix A β) r (regPrecond A β ε)) (Aᵀ *ᵥ b) θ₀ k))
      atTop (𝓝 (firstHarmonicAmp hm (A.tikhonovMatrix β *ᵥ b))) :=
  tendsto_firstHarmonicAmp_of_tendsto hm
    (tendsto_richardsonStepSeq_regInfoMatrix_combinedIter A hr hβ hε b θ₀)

/-- Convergence of the first-harmonic amplitude to `firstHarmonicAmp hm θ_star` on an
uncorrupted moving-window harmonic system. -/
theorem tendsto_firstHarmonicAmp_harmonicInfoMatrix_secondOrderIter {q₀ : ℝ} {m k s : ℕ}
    (hm : 1 ≤ m) (hs : 2 * m ≤ s) (hk : s ≤ k) (hq₀ : 0 < q₀) (hpi : (m : ℝ) * q₀ < Real.pi)
    (y : ℕ → ℝ) (θ_star : Fin (2 * m) → ℝ)
    (hy : ∀ p ∈ movingWindowSet k s, y p = harmonicRegressor q₀ m p ⬝ᵥ θ_star)
    {ε : ℝ} (hε : 0 < ε) (θ₀ : Fin (2 * m) → ℝ) :
    let H := harmonicInfoMatrix q₀ m k s
    let b := normalRhsVec (harmonicRegressor q₀ m) y (movingWindowSet k s)
    Tendsto
      (fun t ↦ firstHarmonicAmp hm
        (richardsonStepSeq H (secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)) b θ₀ t))
      atTop (𝓝 (firstHarmonicAmp hm θ_star)) :=
  tendsto_firstHarmonicAmp_of_tendsto hm
    (tendsto_richardsonStepSeq_harmonicInfoMatrix_secondOrderIter hm hs hk hq₀ hpi y θ_star hy
      hε θ₀)

/-- Zero-damping limit of the regularized first-harmonic amplitude: as `β → 0⁺`,
`firstHarmonicAmp hm (A.tikhonovMatrix β *ᵥ b)` converges to
`firstHarmonicAmp hm (A.pinv *ᵥ b)`. -/
theorem tendsto_firstHarmonicAmp_tikhonovMatrix_nhdsWithin_zero {l : Type*} [Fintype l]
    {m : ℕ} (hm : 1 ≤ m) (A : Matrix l (Fin (2 * m)) ℝ) (b : l → ℝ) :
    Tendsto (fun β : ℝ ↦ firstHarmonicAmp hm (A.tikhonovMatrix β *ᵥ b)) (𝓝[>] 0)
      (𝓝 (firstHarmonicAmp hm (A.pinv *ᵥ b))) :=
  tendsto_firstHarmonicAmp_of_tendsto hm (tendsto_tikhonovMatrix_mulVec_coord_nhdsWithin_zero A b)

/-- If a parameter vector `θ` vanishes on the faulted column set `S`, then multiplying by
`zeroCols H S` coincides with multiplying by `H`. -/
theorem zeroCols_mulVec_eq_of_eq_zero_on {l n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix l n ℝ) (S : Finset n) {θ : n → ℝ} (hθ : ∀ j ∈ S, θ j = 0) :
    zeroCols H S *ᵥ θ = H *ᵥ θ := by
  ext i
  simp only [mulVec, dotProduct, zeroCols_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simp [hj, hθ j hj]
  · simp [hj]

/-- **Exact pseudoinverse recovery on column-zeroed systems**: if `H : Matrix n n ℝ` is
invertible (`IsUnit H`) and `θ : n → ℝ` vanishes on the faulted column set `S`, then
`(zeroCols H S).pinv *ᵥ (zeroCols H S *ᵥ θ) = θ`. -/
theorem pinv_zeroCols_mulVec_eq_self {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsUnit H) (S : Finset n) {θ : n → ℝ} (hθ : ∀ j ∈ S, θ j = 0) :
    (zeroCols H S).pinv *ᵥ (zeroCols H S *ᵥ θ) = θ := by
  set Z : Matrix n n ℝ := zeroCols H S
  set b : EuclideanSpace ℝ n := WithLp.toLp 2 (Z *ᵥ θ)
  set x : EuclideanSpace ℝ n := WithLp.toLp 2 θ
  set x₀ : EuclideanSpace ℝ n := Z.pinv.toEuclideanLin b
  have hZx : Z.toEuclideanLin x = b := by
    apply WithLp.ofLp_injective 2
    simp [toEuclideanLin, toLpLin_apply, x, b]
  have hx_ls : Z.IsLeastSquaresSol b x := isLeastSquaresSol_of_toEuclideanLin_eq hZx
  have hx₀_ls : Z.IsLeastSquaresSol b x₀ := isLeastSquaresSol_pinv Z b
  have hZeq : Z *ᵥ (x₀.ofLp - θ) = 0 := by
    have hlin : Z.toEuclideanLin x₀ = Z.toEuclideanLin x := by
      rw [isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx₀_ls,
        isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx_ls]
    have hmul : Z *ᵥ x₀.ofLp = Z *ᵥ θ := by
      have hof := congrArg WithLp.ofLp hlin
      simpa [toEuclideanLin, toLpLin_apply, x] using hof
    rw [mulVec_sub, hmul, sub_self]
  have hdiag : diagonal (fun j : n ↦ if j ∈ S then (0 : ℝ) else 1) *ᵥ (x₀.ofLp - θ) = 0 := by
    rw [show Z = zeroCols H S from rfl, zeroCols_eq_mul_diagonal H S, ← mulVec_mulVec] at hZeq
    exact (mulVec_injective_iff_isUnit.mpr hH) (by simpa [mulVec_zero] using hZeq)
  have hcoord : ∀ j : n, j ∉ S → x₀.ofLp j = θ j := by
    intro j hj
    have hj0 := congrFun hdiag j
    rw [mulVec_diagonal] at hj0
    simp only [hj, ↓reduceIte, one_mul, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hj0
    exact hj0
  have hnorm_le : ‖x‖ ≤ ‖x₀‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ j : n, ‖x j‖ ^ 2
        = ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ S), ‖x j‖ ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : n ↦ j ∉ S)
            (fun j ↦ ‖x j‖ ^ 2)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : n ↦ ¬ j ∉ S), ‖x j‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hj
            simp [x, hθ j hj]
          rw [hzero, add_zero]
      _ = ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ S), ‖x₀ j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [show x j = x₀ j from (hcoord j hj).symm]
      _ ≤ ∑ j : n, ‖x₀ j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
  have hnorm_eq : ‖x‖ = ‖x₀‖ := le_antisymm hnorm_le (norm_pinv_toEuclideanLin_le hx_ls)
  have hxx₀ : x = x₀ := (norm_eq_norm_pinv_iff_eq hx_ls).mp hnorm_eq
  have hof : x₀.ofLp = θ := by
    simpa [x] using congrArg WithLp.ofLp hxx₀.symm
  simpa [x₀, b, toEuclideanLin, toLpLin_apply] using hof

/-- **Fault-free vs. regularized faulty baseline comparison**: if `H : Matrix n n ℝ` is
positive definite, `Z := zeroCols H S`, and `θ_star` vanishes on the faulted columns `S`, then
the uncorrupted solution `H⁻¹ *ᵥ (H *ᵥ θ_star)` equals `θ_star`, and the Tikhonov-regularized
faulty solution `Z.tikhonovMatrix β *ᵥ (H *ᵥ θ_star)` converges to `θ_star` as `β → 0⁺`. -/
theorem tendsto_tikhonovMatrix_zeroCols_mulVec_eq_self {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (S : Finset n) {θ_star : n → ℝ}
    (hθ : ∀ j ∈ S, θ_star j = 0) :
    let Z := zeroCols H S
    H⁻¹ *ᵥ (H *ᵥ θ_star) = θ_star ∧
      Tendsto (fun β : ℝ ↦ Z.tikhonovMatrix β *ᵥ (H *ᵥ θ_star)) (𝓝[>] 0) (𝓝 θ_star) := by
  dsimp only
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp hH.isUnit
  have huncorr : H⁻¹ *ᵥ (H *ᵥ θ_star) = θ_star := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hZlim := tendsto_tikhonovMatrix_mulVec_coord_nhdsWithin_zero (zeroCols H S) (H *ᵥ θ_star)
  have hZeq : (zeroCols H S).pinv *ᵥ (H *ᵥ θ_star) = θ_star := by
    rw [← zeroCols_mulVec_eq_of_eq_zero_on H S hθ]
    exact pinv_zeroCols_mulVec_eq_self hH.isUnit S hθ
  exact ⟨huncorr, by rwa [hZeq] at hZlim⟩

end FirstHarmonicAmplitude

/-! ### Section 5: End-to-end concrete `Fin 10` Section 5.2–5.4 fault-detection theorem -/

section ConcreteFinTen

/-- **End-to-end harmonic fault-detection convergence on `Fin 10`**: for the concrete harmonic
system `H = harmonicInfoMatrix (π / 10) 5 10 10`, faulted column set `S = {2, 3, 4}`,
`Z = zeroCols H S`, `β = 1 / 100`, `ε = 1`, `R = regInfoMatrix Z β`, `G₀ = regPrecond Z β ε`,
and every measurement vector `b` and initial iterate `θ₀` with `b_fault = zeroVecEntries b S`:
1. `H.PosDef`, `Z.rank = 7`, `¬ IsUnit Z.det`, and `∀ i ∈ S, b_fault i = 0`;
2. `R.PosDef` and `spectralRadius ℂ ((1 - G₀ * R).map Complex.ofRealHom) < 1`;
3. `richardsonStepSeq R (secondOrderIter R G₀) (Zᵀ *ᵥ b_fault) θ₀ → Z.tikhonovMatrix β *ᵥ b_fault`;
4. `richardsonStepSeq R (frozenSeq (secondOrderIter R G₀) 4) (Zᵀ *ᵥ b_fault) θ₀ →
   Z.tikhonovMatrix β *ᵥ b_fault`;
5. `richardsonStepSeq R (combinedIter R 2 G₀) (Zᵀ *ᵥ b_fault) θ₀ → Z.tikhonovMatrix β *ᵥ b_fault`;
6. the first-harmonic amplitude along the second-order Richardson iterates converges to
   `firstHarmonicAmp _ (Z.tikhonovMatrix β *ᵥ b_fault)`;
7. as `β' → 0⁺`, `firstHarmonicAmp _ (Z.tikhonovMatrix β' *ᵥ b_fault)` converges to
   `firstHarmonicAmp _ (Z.pinv *ᵥ b_fault)`. -/
theorem harmonic_fault_detection_fin_ten_end_to_end :
    let H : Matrix (Fin 10) (Fin 10) ℝ := harmonicInfoMatrix (Real.pi / 10) 5 10 10
    let S : Finset (Fin 10) := {2, 3, 4}
    let Z : Matrix (Fin 10) (Fin 10) ℝ := zeroCols H S
    let β : ℝ := 1 / 100
    let ε : ℝ := 1
    let R : Matrix (Fin 10) (Fin 10) ℝ := regInfoMatrix Z β
    let G₀ : Matrix (Fin 10) (Fin 10) ℝ := regPrecond Z β ε
    ∀ b θ₀ : Fin 10 → ℝ,
      let b_fault : Fin 10 → ℝ := zeroVecEntries b S
      (H.PosDef ∧ Z.rank = 7 ∧ ¬ IsUnit Z.det ∧ ∀ i ∈ S, b_fault i = 0) ∧
        (R.PosDef ∧ spectralRadius ℂ ((1 - G₀ * R).map Complex.ofRealHom) < 1) ∧
        Tendsto (richardsonStepSeq R (secondOrderIter R G₀) (Zᵀ *ᵥ b_fault) θ₀)
          atTop (𝓝 (Z.tikhonovMatrix β *ᵥ b_fault)) ∧
        Tendsto (richardsonStepSeq R (frozenSeq (secondOrderIter R G₀) 4) (Zᵀ *ᵥ b_fault) θ₀)
          atTop (𝓝 (Z.tikhonovMatrix β *ᵥ b_fault)) ∧
        Tendsto (richardsonStepSeq R (combinedIter R 2 G₀) (Zᵀ *ᵥ b_fault) θ₀)
          atTop (𝓝 (Z.tikhonovMatrix β *ᵥ b_fault)) ∧
        Tendsto
          (fun k ↦ firstHarmonicAmp (by decide : 1 ≤ 5)
            (richardsonStepSeq R (secondOrderIter R G₀) (Zᵀ *ᵥ b_fault) θ₀ k))
          atTop (𝓝 (firstHarmonicAmp (by decide : 1 ≤ 5) (Z.tikhonovMatrix β *ᵥ b_fault))) ∧
        Tendsto
          (fun β' ↦ firstHarmonicAmp (by decide : 1 ≤ 5) (Z.tikhonovMatrix β' *ᵥ b_fault))
          (𝓝[>] 0)
          (𝓝 (firstHarmonicAmp (by decide : 1 ≤ 5) (Z.pinv *ᵥ b_fault))) := by
  dsimp only
  set H : Matrix (Fin 10) (Fin 10) ℝ := harmonicInfoMatrix (Real.pi / 10) 5 10 10
  set S : Finset (Fin 10) := {2, 3, 4}
  set Z : Matrix (Fin 10) (Fin 10) ℝ := zeroCols H S
  set β : ℝ := 1 / 100
  set ε : ℝ := 1
  set R : Matrix (Fin 10) (Fin 10) ℝ := regInfoMatrix Z β
  set G₀ : Matrix (Fin 10) (Fin 10) ℝ := regPrecond Z β ε
  have hβ : 0 < β := by norm_num [β]
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨hH_pd, hZ_rank, hZ_not_unit, -, -, -⟩ := posDef_harmonicInfoMatrix_fin_ten_witness
  have hR_pd : R.PosDef := posDef_regInfoMatrix Z hβ
  have hrho : spectralRadius ℂ ((1 - G₀ * R).map Complex.ofRealHom) < 1 :=
    spectralRadius_one_sub_regPrecond_mul_lt_one Z hβ hε
  intro b θ₀
  set b_fault : Fin 10 → ℝ := zeroVecEntries b S
  have hb_zero : ∀ i ∈ S, b_fault i = 0 := fun i hi ↦ by simp [b_fault, hi]
  refine ⟨⟨hH_pd, hZ_rank, hZ_not_unit, hb_zero⟩, ⟨hR_pd, hrho⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_richardsonStepSeq_regInfoMatrix_secondOrderIter Z hβ hε b_fault θ₀
  · exact tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_secondOrderIter Z hβ hε b_fault θ₀ 4
  · exact tendsto_richardsonStepSeq_regInfoMatrix_combinedIter Z (by decide : 1 ≤ 2)
      hβ hε b_fault θ₀
  · exact tendsto_firstHarmonicAmp_regInfoMatrix_secondOrderIter (by decide : 1 ≤ 5)
      Z hβ hε b_fault θ₀
  · exact tendsto_firstHarmonicAmp_tikhonovMatrix_nhdsWithin_zero (by decide : 1 ≤ 5) Z b_fault

/-- **Concrete `Fin 10` fault-free baseline comparison**: for `H = harmonicInfoMatrix (π / 10)
5 10 10`, `S = {2, 3, 4}`, `Z = zeroCols H S`, `ε = 1`, and any noiseless signal `y` generated by
`θ_star : Fin 10 → ℝ` vanishing on `S`, the uncorrupted Richardson iterates on `H` and the
zero-damping limit of `Z.tikhonovMatrix β *ᵥ (H *ᵥ θ_star)` both recover `θ_star` and its exact
first-harmonic amplitude. -/
theorem harmonic_fault_free_baseline_fin_ten :
    let H : Matrix (Fin 10) (Fin 10) ℝ := harmonicInfoMatrix (Real.pi / 10) 5 10 10
    let S : Finset (Fin 10) := {2, 3, 4}
    let Z : Matrix (Fin 10) (Fin 10) ℝ := zeroCols H S
    let ε : ℝ := 1
    ∀ (y : ℕ → ℝ) (θ_star θ₀ : Fin 10 → ℝ),
      (∀ p ∈ movingWindowSet 10 10, y p = harmonicRegressor (Real.pi / 10) 5 p ⬝ᵥ θ_star) →
      (∀ j ∈ S, θ_star j = 0) →
      let b := normalRhsVec (harmonicRegressor (Real.pi / 10) 5) y (movingWindowSet 10 10)
      b = H *ᵥ θ_star ∧
        Tendsto (richardsonStepSeq H (secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)) b θ₀)
          atTop (𝓝 θ_star) ∧
        Tendsto
          (fun k ↦ firstHarmonicAmp (by decide : 1 ≤ 5)
            (richardsonStepSeq H (secondOrderIter H ((alphaPrecond H ε)⁻¹ • 1)) b θ₀ k))
          atTop (𝓝 (firstHarmonicAmp (by decide : 1 ≤ 5) θ_star)) ∧
        Tendsto (fun β : ℝ ↦ Z.tikhonovMatrix β *ᵥ b) (𝓝[>] 0) (𝓝 θ_star) ∧
        Tendsto (fun β : ℝ ↦ firstHarmonicAmp (by decide : 1 ≤ 5) (Z.tikhonovMatrix β *ᵥ b))
          (𝓝[>] 0) (𝓝 (firstHarmonicAmp (by decide : 1 ≤ 5) θ_star)) := by
  dsimp only
  set H : Matrix (Fin 10) (Fin 10) ℝ := harmonicInfoMatrix (Real.pi / 10) 5 10 10
  set S : Finset (Fin 10) := {2, 3, 4}
  set Z : Matrix (Fin 10) (Fin 10) ℝ := zeroCols H S
  set ε : ℝ := 1
  have hq₀ : 0 < Real.pi / 10 := by positivity
  have hpi : ((5 : ℕ) : ℝ) * (Real.pi / 10) < Real.pi := by
    push_cast
    linarith [Real.pi_pos]
  have hH_pd : H.PosDef := posDef_harmonicInfoMatrix_of_mul_lt_pi (m := 5) (k := 10) (s := 10)
    (by decide) (by decide) (by decide) hq₀ hpi
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp hH_pd.isUnit
  have hε : 0 < ε := by norm_num [ε]
  intro y θ_star θ₀ hy hθ
  set b := normalRhsVec (harmonicRegressor (Real.pi / 10) 5) y (movingWindowSet 10 10)
  have hb_eq : b = H *ᵥ θ_star := by
    have hinv := inv_mulVec_normalRhsVec_harmonic_eq_of_noiseless (q₀ := Real.pi / 10)
      (m := 5) (k := 10) (s := 10) (by decide) (by decide) (by decide) hq₀ hpi y θ_star hy
    have hmul := congrArg (H *ᵥ ·) hinv
    rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at hmul
  have hbase := tendsto_tikhonovMatrix_zeroCols_mulVec_eq_self hH_pd S hθ
  have hlimZ : Tendsto (fun β : ℝ ↦ Z.tikhonovMatrix β *ᵥ b) (𝓝[>] 0) (𝓝 θ_star) := by
    simpa only [← hb_eq] using hbase.2
  refine ⟨hb_eq, ?_, ?_, hlimZ, ?_⟩
  · exact tendsto_richardsonStepSeq_harmonicInfoMatrix_secondOrderIter (q₀ := Real.pi / 10)
      (m := 5) (k := 10) (s := 10) (by decide) (by decide) (by decide) hq₀ hpi y θ_star hy hε θ₀
  · exact tendsto_firstHarmonicAmp_harmonicInfoMatrix_secondOrderIter (q₀ := Real.pi / 10)
      (m := 5) (k := 10) (s := 10) (by decide) (by decide) (by decide) hq₀ hpi y θ_star hy hε θ₀
  · exact tendsto_firstHarmonicAmp_of_tendsto (by decide : 1 ≤ 5) hlimZ

end ConcreteFinTen

end Papers.arxiv_2208_04068

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, Wen-Wei Lin, Ching-Sung Liu,
"A new modified Newton iteration for computing nonnegative Z-eigenpairs of nonnegative tensors",
arXiv:2207.07772 (v1), https://arxiv.org/abs/2207.07772v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_07772.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Newton, MNI, PNI, and MPNI Iterations for Nonnegative Z-Eigenpairs

Newton-type iterative schemes, Schur-complement block elimination formulas, bordered Jacobian
determinant polynomials, small-perturbation nonsingularity, and trajectory equivalence between PNI
and MPNI for computing nonnegative `Z`-eigenpairs of real cubic tensors (`arXiv:2207.07772v1`).

## Main declarations

* `Papers.arxiv_2207_07772.CubicTensor.newtonCorrection`,
  `Papers.arxiv_2207_07772.CubicTensor.newtonStepZ`: bordered Newton correction
  `(d, δ) = Jf(x, λ)⁻¹ f(x, λ)` and update `(x̂, λ̂) = (x, λ) - (d, δ)` for `f(x, λ) = 0`, with
  linear-system uniqueness (`Papers.arxiv_2207_07772.CubicTensor.eq_newtonStepZ_iff`), simplex
  normalization (`Papers.arxiv_2207_07772.CubicTensor.onesVec_dotProduct_newtonStepZ_fst`), and
  root invariance
  (`Papers.arxiv_2207_07772.CubicTensor.newtonStepZ_eq_self_of_zEigenpairMap_eq_zero`).
* `Papers.arxiv_2207_07772.CubicTensor.newtonAuxVec`,
  `Papers.arxiv_2207_07772.CubicTensor.det_zJacobian_eq_neg_mul`,
  `Papers.arxiv_2207_07772.CubicTensor.isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero`,
  `Papers.arxiv_2207_07772.CubicTensor.newtonStepZ_eq_closedForm`: auxiliary vector
  `ŵ = (λ I - T(x))⁻¹ x`, Schur complement `det Jf(x, λ) = -det(λ I - T(x)) (eᵀ ŵ)`, and
  closed-form Newton update formulas for `m ≥ 2` and `eᵀ x = 1`.
* `Papers.arxiv_2207_07772.CubicTensor.mniDirection`,
  `Papers.arxiv_2207_07772.CubicTensor.mniVecStep`,
  `Papers.arxiv_2207_07772.CubicTensor.mniVecStep_nonneg`,
  `Papers.arxiv_2207_07772.CubicTensor.onesVec_dotProduct_mniVecStep`,
  `Papers.arxiv_2207_07772.CubicTensor.mniVecStep_pos`,
  `Papers.arxiv_2207_07772.CubicTensor.mniDefaultLambda`: Guo–Lin–Liu MNI projected search
  direction, normalized vector update (nonnegativity, positivity for `m ≥ 3` from positive `x`,
  and `eᵀ x_{k+1} = 1` even when `eᵀ ŵ_k = 0`), and clamped default eigenvalue update.
* `Papers.arxiv_2207_07772.CubicTensor.bllxMinRatio_le_bllxMaxRatio`,
  `Papers.arxiv_2207_07772.CubicTensor.pniTildeVec`,
  `Papers.arxiv_2207_07772.CubicTensor.pniVecStep`,
  `Papers.arxiv_2207_07772.CubicTensor.pniLambdaStep`,
  `Papers.arxiv_2207_07772.CubicTensor.pniStep`, `Papers.arxiv_2207_07772.CubicTensor.pniSeq`:
  Bi–Li–Liu–Xiao generalized ratio ordering, PNI intermediate vector `x̃` (`eᵀ x̃ = m - 1` and a
  positive coordinate), simplex-projected vector update, eigenvalue interpolation, and sequence.
* `Papers.arxiv_2207_07772.CubicTensor.mpniInitLambda`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniStep`, `Papers.arxiv_2207_07772.CubicTensor.mpniSeq`,
  `Papers.arxiv_2207_07772.CubicTensor.mpniInitSeq`: MPNI initialization, step
  `(proj(x̂), max(λ̂, 0))`, and iterate sequences, with nonnegativity, unit `ℓ₁` normalization
  (`Papers.arxiv_2207_07772.CubicTensor.l1Norm_mpniStep_fst`), and fixed-point invariance
  (`Papers.arxiv_2207_07772.CubicTensor.mpniStep_eq_self_of_isNonnegZEigenpair`).
* `Papers.arxiv_2207_07772.CubicTensor.zJacobianPolyMatrix`,
  `Papers.arxiv_2207_07772.CubicTensor.zJacobianDetPoly`,
  `Papers.arxiv_2207_07772.CubicTensor.degree_zJacobianDetPoly`,
  `Papers.arxiv_2207_07772.CubicTensor.leadingCoeff_zJacobianDetPoly`,
  `Papers.arxiv_2207_07772.CubicTensor.tendsto_det_zJacobian_div_neg_pow`,
  `Papers.arxiv_2207_07772.CubicTensor.exists_pos_forall_isUnit_det_zJacobian_add`: polynomial
  `λ ↦ det Jf(x, λ)` of degree `n - 1` and leading coefficient `-1` when `eᵀ x = 1`, `-λ^{n-1}`
  asymptotic as `λ → ∞`, and small-perturbation nonsingularity on `(λ, λ + δ)`.
* `Papers.arxiv_2207_07772.CubicTensor.pniStep_eq_mpniStep_of_favorable`,
  `Papers.arxiv_2207_07772.CubicTensor.pniSeq_eq_mpniSeq_of_favorable`: equivalence of PNI and
  MPNI under the favorable trajectory assumptions.

## Source correspondence

* `main.tex` (`arXiv:2207.07772v1`):
  - Section 2 (`main.tex:130-165`) -> `newtonCorrection`, `newtonStepZ`,
    `zJacobian_mulVec_newtonCorrection`,
    `eq_newtonCorrection_of_zJacobian_mulVec`, `eq_newtonStepZ_iff`,
    `onesVec_dotProduct_newtonStepZ_fst`, `newtonStepZ_eq_self_of_zEigenpairMap_eq_zero`
  - Section 2 (`main.tex:169-184`) ->
    `newtonAuxVec`, `sub_contractJacobian_mulVec_newtonAuxVec`, `det_zJacobian_eq_neg_mul`,
    `isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero`, `newtonStepZ_eq_closedForm`
  - Section 2 (`main.tex:185-254`) -> `mniDirection`,
    `mniVecStep`, `mniVecStep_nonneg`, `onesVec_dotProduct_mniVecStep`,
    `onesVec_dotProduct_mniVecStep_of_three_le`, `mniVecStep_pos`, `mniDefaultLambda`,
    `mniDefaultLambda_mem_Icc`
  - Section 2 (`main.tex:257-288`) -> `bllxMinRatio_le_bllxMaxRatio`,
    `pniTildeVec`, `onesVec_dotProduct_pniTildeVec`, `exists_pos_pniTildeVec`, `pniVecStep`,
    `pniLambdaStep`, `pniStep`, `pniSeq`
  - Section 2 (`main.tex:347-360`) -> `mpniInitLambda`, `mpniStep`, `mpniSeq`,
    `mpniSeq_eq_iterate`, `mpniInitSeq`, `mpniStep_nonneg_fst`, `mpniStep_nonneg_snd`,
    `l1Norm_mpniStep_fst`, `onesVec_dotProduct_mpniStep_fst`,
    `mpniStep_eq_self_of_isNonnegZEigenpair`
  - Section 2 (`main.tex:374-385`) -> `zJacobianPolyMatrix`, `zJacobianDetPoly`,
    `eval_zJacobianDetPoly`, `coeff_zJacobianDetPoly_pred`, `degree_zJacobianDetPoly`,
    `natDegree_zJacobianDetPoly`, `leadingCoeff_zJacobianDetPoly`,
    `tendsto_det_zJacobian_div_neg_pow`, `exists_pos_forall_isUnit_det_zJacobian_add`
  - Section 2 (`main.tex:464-473`) -> `pniStep_eq_mpniStep_of_favorable`,
    `pniSeq_eq_mpniSeq_of_favorable`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07772

open _root_.CubicTensor
open scoped Matrix

namespace CubicTensor

/-! ### Private algebraic and polynomial helpers -/

private lemma posPartVec_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin n → ℝ) :
    posPartVec (c • u) = c • posPartVec u := by
  ext i
  simp only [posPartVec_apply, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ hc, mul_zero]

private lemma simplexPosProj_smul_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (u : Fin n → ℝ) :
    simplexPosProj (c • u) = simplexPosProj u := by
  rw [simplexPosProj_def, simplexPosProj_def, posPartVec_smul_of_nonneg hc.le, l1Norm_smul,
    abs_of_pos hc, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private lemma det_fromBlocks_fin_unit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) [Invertible M]
    (B : Matrix (Fin n) Unit ℝ) (C : Matrix Unit (Fin n) ℝ) (D : Matrix Unit Unit ℝ) :
    (Matrix.fromBlocks M B C D).det = M.det * (D - C * M⁻¹ * B).det := by
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ k ∈ s, Filter.Tendsto (g k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ k ∈ s, g k x) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private lemma degree_zsmul_unit_le (u : ℤˣ) (p : Polynomial ℝ) :
    ((u : ℤ) • p).degree ≤ p.degree := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma exists_other_nonfixed_of_ne_swap {n : ℕ} {σ : Equiv.Perm (Fin n ⊕ Unit)} {i : Fin n}
    (hinr : σ (Sum.inr ()) = Sum.inl i) (hne : σ ≠ Equiv.swap (Sum.inl i) (Sum.inr ())) :
    ∃ k₀ : Fin n, k₀ ≠ i ∧ σ (Sum.inl k₀) ≠ Sum.inl k₀ := by
  by_contra hall
  push Not at hall
  apply hne
  ext (k | ⟨⟩)
  · by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left]
      rcases hσi : σ (Sum.inl k) with j | ⟨⟩
      · exfalso
        by_cases hji : j = k
        · subst hji
          exact Sum.inl_ne_inr (σ.injective (hσi.trans hinr.symm))
        · exact absurd (σ.injective (hσi.trans (hall j hji).symm)) (by simp [Ne.symm hji])
      · rfl
    · rw [hall k hki, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hki (Sum.inl.inj h)) Sum.inl_ne_inr]
  · rw [hinr, Equiv.swap_apply_right]

/-! ### Section 1: Original Newton step for the bordered `Z₁`-eigenpair system -/

section OriginalNewton
variable {m n : ℕ}

/-- Newton correction `(d, δ) = Jf(x, λ)⁻¹ f(x, λ)` for the bordered `Z₁`-eigenpair system of `A`
at `z = (x, λ)`. -/
noncomputable def newtonCorrection (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (Fin n → ℝ) × ℝ :=
  (sumUnitEquiv n).symm ((zJacobian A z.1 z.2)⁻¹ *ᵥ sumUnitEquiv n (zEigenpairMap A z))
theorem newtonCorrection_def (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    newtonCorrection A z =
      (sumUnitEquiv n).symm ((zJacobian A z.1 z.2)⁻¹ *ᵥ sumUnitEquiv n (zEigenpairMap A z)) := rfl

/-- One step of the original Newton iteration `(x̂, λ̂) = z - newtonCorrection A z` for
`f(x, λ) = 0`. -/
noncomputable def newtonStepZ (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (Fin n → ℝ) × ℝ :=
  z - newtonCorrection A z
theorem newtonStepZ_def (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    newtonStepZ A z = z - newtonCorrection A z := rfl
@[simp, grind =] theorem newtonStepZ_fst (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (newtonStepZ A z).1 = z.1 - (newtonCorrection A z).1 := rfl
@[simp, grind =] theorem newtonStepZ_snd (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (newtonStepZ A z).2 = z.2 - (newtonCorrection A z).2 := rfl

/-- When `Jf(x, λ)` is nonsingular, `newtonCorrection A (x, λ)` solves the bordered Newton linear
system `Jf(x, λ) (d, δ) = f(x, λ)`. -/
theorem zJacobian_mulVec_newtonCorrection (A : CubicTensor m n ℝ) {x : Fin n → ℝ} {lam : ℝ}
    (hJ : IsUnit (zJacobian A x lam).det) :
    zJacobian A x lam *ᵥ sumUnitEquiv n (newtonCorrection A (x, lam)) =
      sumUnitEquiv n (zEigenpairMap A (x, lam)) := by
  rw [newtonCorrection_def, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]

/-- When `Jf(x, λ)` is nonsingular, `fderiv ℝ (zEigenpairMap A) (x, λ)` maps
`newtonCorrection A (x, λ)` to `zEigenpairMap A (x, λ)`. -/
theorem fderiv_zEigenpairMap_newtonCorrection (A : CubicTensor m n ℝ) {x : Fin n → ℝ} {lam : ℝ}
    (hJ : IsUnit (zJacobian A x lam).det) :
    fderiv ℝ (zEigenpairMap A) (x, lam) (newtonCorrection A (x, lam)) =
      zEigenpairMap A (x, lam) := by
  apply (sumUnitEquiv n).injective
  rw [← zJacobian_mulVec_sumUnitEquiv]
  exact zJacobian_mulVec_newtonCorrection A hJ

/-- Uniqueness of the Newton correction: when `Jf(x, λ)` is nonsingular, any pair `(d, δ)` solving
`Jf(x, λ) (d, δ) = f(x, λ)` equals `newtonCorrection A (x, λ)`. -/
theorem eq_newtonCorrection_of_zJacobian_mulVec {A : CubicTensor m n ℝ} {x d : Fin n → ℝ}
    {lam δ : ℝ} (hJ : IsUnit (zJacobian A x lam).det)
    (heq : zJacobian A x lam *ᵥ sumUnitEquiv n (d, δ) =
      sumUnitEquiv n (zEigenpairMap A (x, lam))) :
    (d, δ) = newtonCorrection A (x, lam) := by
  rw [newtonCorrection_def, ← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ,
    Matrix.one_mulVec, LinearEquiv.symm_apply_apply]

/-- Linear-system characterization of the Newton step: when `Jf(x, λ)` is nonsingular,
`w = newtonStepZ A (x, λ)` holds if and only if `(x - w.1, λ - w.2)` solves the bordered Newton
system `Jf(x, λ) (x - w.1, λ - w.2) = f(x, λ)`. -/
theorem eq_newtonStepZ_iff {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    {w : (Fin n → ℝ) × ℝ} (hJ : IsUnit (zJacobian A x lam).det) :
    w = newtonStepZ A (x, lam) ↔
      zJacobian A x lam *ᵥ sumUnitEquiv n (x - w.1, lam - w.2) =
        sumUnitEquiv n (zEigenpairMap A (x, lam)) := by
  constructor
  · rintro rfl
    have hcorr : (x - (newtonStepZ A (x, lam)).1, lam - (newtonStepZ A (x, lam)).2) =
        newtonCorrection A (x, lam) := by
      ext i <;> simp
    rw [hcorr]
    exact zJacobian_mulVec_newtonCorrection A hJ
  · intro heq
    have hcorr := eq_newtonCorrection_of_zJacobian_mulVec hJ heq
    ext i
    · have h1 := congrFun (congrArg Prod.fst hcorr) i
      simp only [Pi.sub_apply, newtonStepZ_fst] at h1 ⊢
      linarith
    · have h2 := congrArg Prod.snd hcorr
      simp only [newtonStepZ_snd] at h2 ⊢
      linarith

/-- Whenever `Jf(x, λ)` is nonsingular, the vector component of `newtonStepZ A (x, λ)` satisfies
the normalization constraint `eᵀ x̂ = 1`. -/
theorem onesVec_dotProduct_newtonStepZ_fst {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hJ : IsUnit (zJacobian A x lam).det) :
    onesVec n ⬝ᵥ (newtonStepZ A (x, lam)).1 = 1 := by
  have hf := fderiv_zEigenpairMap_newtonCorrection A hJ
  rw [fderiv_zEigenpairMap_apply] at hf
  have hsnd : onesVec n ⬝ᵥ (newtonCorrection A (x, lam)).1 = onesVec n ⬝ᵥ x - 1 := by
    simpa [zEigenpairMap_snd] using congrArg Prod.snd hf
  rw [newtonStepZ_fst, dotProduct_sub, hsnd]
  ring

/-- Any root `z` of `zEigenpairMap A` is a fixed point of `newtonStepZ A`. -/
theorem newtonStepZ_eq_self_of_zEigenpairMap_eq_zero {A : CubicTensor m n ℝ}
    {z : (Fin n → ℝ) × ℝ} (hz : zEigenpairMap A z = 0) :
    newtonStepZ A z = z := by
  simp [newtonStepZ_def, newtonCorrection_def, hz]

end OriginalNewton

/-! ### Section 2: Schur complement determinant and closed-form Newton formulas -/

section SchurAndClosedForm
variable {m n : ℕ}

/-- Auxiliary Newton vector `ŵ = (λ I - T(x))⁻¹ x` in the block-eliminated Newton iteration. -/
noncomputable def newtonAuxVec (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x)⁻¹ *ᵥ x
theorem newtonAuxVec_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    newtonAuxVec A x lam =
      (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x)⁻¹ *ᵥ x := rfl

/-- When `λ I - T(x)` is nonsingular, `ŵ = newtonAuxVec A x λ` solves `(λ I - T(x)) ŵ = x`. -/
theorem sub_contractJacobian_mulVec_newtonAuxVec (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    {lam : ℝ} (hM : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x).det) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x) *ᵥ newtonAuxVec A x lam = x := by
  rw [newtonAuxVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

/-- Schur complement determinant identity: when `λ I - T(x)` is nonsingular,
`det Jf(x, λ) = -det(λ I - T(x)) * (eᵀ ŵ)`. -/
theorem det_zJacobian_eq_neg_mul {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hM : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x).det) :
    (zJacobian A x lam).det =
      -(lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x).det *
        (onesVec n ⬝ᵥ newtonAuxVec A x lam) := by
  set M := lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x
  rw [zJacobian_def, @det_fromBlocks_fin_unit n M (Matrix.invertibleOfIsUnitDet M hM),
    Matrix.det_unique (0 - Matrix.replicateRow Unit (onesVec n) * M⁻¹ * Matrix.replicateCol Unit x),
    PUnit.default_eq_unit]
  have hentry : ((0 : Matrix Unit Unit ℝ) -
      Matrix.replicateRow Unit (onesVec n) * M⁻¹ * Matrix.replicateCol Unit x) () () =
      -(onesVec n ⬝ᵥ newtonAuxVec A x lam) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, onesVec_apply, one_mul,
      newtonAuxVec_def, M, Matrix.mulVec, dotProduct]
  rw [hentry]
  ring

/-- When `λ I - T(x)` is nonsingular, `Jf(x, λ)` is nonsingular if and only if `eᵀ ŵ ≠ 0`. -/
theorem isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero {A : CubicTensor m n ℝ}
    {x : Fin n → ℝ} {lam : ℝ}
    (hM : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x).det) :
    IsUnit (zJacobian A x lam).det ↔ onesVec n ⬝ᵥ newtonAuxVec A x lam ≠ 0 := by
  rw [det_zJacobian_eq_neg_mul hM, isUnit_iff_ne_zero, mul_ne_zero_iff, neg_ne_zero]
  exact and_iff_right (isUnit_iff_ne_zero.mp hM)

/-- Closed-form block-eliminated formulas for the original Newton step `(x̂, λ̂)` when `2 ≤ m`,
`eᵀ x = 1`, `λ I - T(x)` is nonsingular, and `eᵀ ŵ ≠ 0`. -/
theorem newtonStepZ_eq_closedForm (hm : 2 ≤ m) {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hx1 : onesVec n ⬝ᵥ x = 1)
    (hM : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x).det)
    (hw : onesVec n ⬝ᵥ newtonAuxVec A x lam ≠ 0) :
    (newtonStepZ A (x, lam)).1 =
        ((m - 1 : ℕ) : ℝ)⁻¹ •
          (((m - 2 : ℕ) : ℝ) • x +
            (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹ • newtonAuxVec A x lam) ∧
      (newtonStepZ A (x, lam)).2 =
        ((m - 1 : ℕ) : ℝ)⁻¹ * (lam - (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹) := by
  have hJ : IsUnit (zJacobian A x lam).det :=
    (isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero hM).mpr hw
  set wHat := newtonAuxVec A x lam
  set s := onesVec n ⬝ᵥ wHat
  set m1 : ℝ := ((m - 1 : ℕ) : ℝ)
  set m2 : ℝ := ((m - 2 : ℕ) : ℝ)
  have hm1_eq : m1 = m2 + 1 := by
    simp only [m1, m2]
    rw [show m - 1 = (m - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
  have hm1_ne : m1 ≠ 0 := by
    have hm2_nonneg : 0 ≤ m2 := Nat.cast_nonneg _
    linarith
  set xNext : Fin n → ℝ := m1⁻¹ • (m2 • x + s⁻¹ • wHat)
  set lamNext : ℝ := m1⁻¹ * (lam - s⁻¹)
  suffices hpair : (xNext, lamNext) = newtonStepZ A (x, lam) by
    exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
  rw [eq_newtonStepZ_iff hJ, zJacobian_mulVec_sumUnitEquiv, fderiv_zEigenpairMap_apply]
  apply congrArg (sumUnitEquiv n)
  ext i
  · set M := lam • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A x
    have hMx : M *ᵥ x = lam • x - m1 • A.vecContract x := by
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        contractJacobian_mulVec_self (by omega : 1 ≤ m), m1]
    have hMw : M *ᵥ wHat = x := sub_contractJacobian_mulVec_newtonAuxVec A hM
    have hMxNext : M *ᵥ xNext =
        (m1⁻¹ * (m2 * lam + s⁻¹)) • x - m2 • A.vecContract x := by
      simp only [xNext, Matrix.mulVec_smul, Matrix.mulVec_add, hMx, hMw]
      ext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc m1⁻¹ * (m2 * (lam * x j - m1 * A.vecContract x j) + s⁻¹ * x j)
          = m1⁻¹ * (m2 * lam + s⁻¹) * x j - (m1⁻¹ * m1) * m2 * A.vecContract x j := by ring
        _ = m1⁻¹ * (m2 * lam + s⁻¹) * x j - m2 * A.vecContract x j := by
            rw [inv_mul_cancel₀ hm1_ne, one_mul]
    rw [Matrix.mulVec_sub, hMx, hMxNext]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zEigenpairMap_fst, lamNext]
    have hcoeff_x : lam - m1⁻¹ * (m2 * lam + s⁻¹) + (lam - m1⁻¹ * (lam - s⁻¹)) = lam := by
      calc lam - m1⁻¹ * (m2 * lam + s⁻¹) + (lam - m1⁻¹ * (lam - s⁻¹))
          = 2 * lam - m1⁻¹ * ((m2 + 1) * lam) := by ring
        _ = 2 * lam - (m1⁻¹ * m1) * lam := by rw [← hm1_eq]; ring
        _ = lam := by rw [inv_mul_cancel₀ hm1_ne]; ring
    calc lam * x i - m1 * A.vecContract x i -
          (m1⁻¹ * (m2 * lam + s⁻¹) * x i - m2 * A.vecContract x i) +
          (lam - m1⁻¹ * (lam - s⁻¹)) * x i
        = (lam - m1⁻¹ * (m2 * lam + s⁻¹) + (lam - m1⁻¹ * (lam - s⁻¹))) * x i -
            (m1 - m2) * A.vecContract x i := by ring
      _ = lam * x i - A.vecContract x i := by rw [hcoeff_x, hm1_eq]; ring
  · have hdot_next : onesVec n ⬝ᵥ xNext = 1 := by
      simp only [xNext, dotProduct_smul, dotProduct_add, hx1, smul_eq_mul]
      rw [mul_one, inv_mul_cancel₀ hw, ← hm1_eq, inv_mul_cancel₀ hm1_ne]
    simp only [dotProduct_sub, hdot_next, zEigenpairMap_snd]

end SchurAndClosedForm

/-! ### Section 3: MNI, PNI, and MPNI iterations -/

section Iterations
variable {m n : ℕ}

/-- Projected search direction `w` of the Guo–Lin–Liu modified Newton iteration (MNI):
`posPartVec wHat` when `|max_i wHat_i| > |min_i wHat_i|`, and `min(wHat, 0)` otherwise. -/
noncomputable def mniDirection [NeZero n] (wHat : Fin n → ℝ) : Fin n → ℝ :=
  if |Finset.univ.sup' Finset.univ_nonempty wHat| >
      |Finset.univ.inf' Finset.univ_nonempty wHat| then
    posPartVec wHat
  else
    fun i ↦ min (wHat i) 0
theorem mniDirection_def [NeZero n] (wHat : Fin n → ℝ) :
    mniDirection wHat =
      if |Finset.univ.sup' Finset.univ_nonempty wHat| >
          |Finset.univ.inf' Finset.univ_nonempty wHat| then
        posPartVec wHat
      else
        fun i ↦ min (wHat i) 0 := rfl

private lemma inv_dotProduct_smul_mniDirection_nonneg [NeZero n] (wHat : Fin n → ℝ) :
    0 ≤ (onesVec n ⬝ᵥ mniDirection wHat)⁻¹ • mniDirection wHat := by
  rw [mniDirection_def]
  split_ifs with hcond
  · have hpos : 0 ≤ posPartVec wHat := posPartVec_nonneg wHat
    have hdot : 0 ≤ onesVec n ⬝ᵥ posPartVec wHat := by
      rw [← l1Norm_eq_dotProduct_onesVec_of_nonneg hpos]
      exact l1Norm_nonneg _
    intro i
    exact mul_nonneg (inv_nonneg.mpr hdot) (hpos i)
  · have hnonpos : ∀ i : Fin n, min (wHat i) 0 ≤ 0 := fun i ↦ min_le_right _ 0
    have hdot : onesVec n ⬝ᵥ (fun i ↦ min (wHat i) 0) ≤ 0 := by
      rw [onesVec_dotProduct]
      exact Finset.sum_nonpos fun i _ ↦ hnonpos i
    intro i
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hdot) (hnonpos i)

private lemma dotProduct_mniDirection_ne_zero_of_ne_zero [NeZero n] {wHat : Fin n → ℝ}
    (hw : mniDirection wHat ≠ 0) :
    onesVec n ⬝ᵥ mniDirection wHat ≠ 0 := by
  by_cases hcond : |Finset.univ.sup' Finset.univ_nonempty wHat| >
      |Finset.univ.inf' Finset.univ_nonempty wHat|
  · simp only [mniDirection_def, hcond, ↓reduceIte] at hw ⊢
    rw [← l1Norm_eq_dotProduct_onesVec_of_nonneg (posPartVec_nonneg wHat)]
    exact l1Norm_eq_zero_iff.not.mpr hw
  · simp only [mniDirection_def, hcond, ↓reduceIte] at hw ⊢
    intro h0
    have hneg_nonneg : 0 ≤ -(fun i ↦ min (wHat i) 0) := fun i ↦ neg_nonneg.mpr (min_le_right _ 0)
    have hdot0 : onesVec n ⬝ᵥ (-(fun i ↦ min (wHat i) 0)) = 0 := by
      simp [dotProduct_neg, h0]
    rw [← l1Norm_eq_dotProduct_onesVec_of_nonneg hneg_nonneg, l1Norm_eq_zero_iff, neg_eq_zero]
      at hdot0
    exact hw hdot0

/-- Normalized vector update `x_{k+1} = x̃_{k+1} / ‖x̃_{k+1}‖₁` of MNI, where
`x̃_{k+1} = (m - 2) x_k + w_k / (eᵀ w_k)` and `w_k = mniDirection (newtonAuxVec A x_k λ_k)`. -/
noncomputable def mniVecStep [NeZero n] (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    Fin n → ℝ :=
  let w := mniDirection (newtonAuxVec A x lam)
  let xTilde := ((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ w)⁻¹ • w
  (l1Norm xTilde)⁻¹ • xTilde
theorem mniVecStep_def [NeZero n] (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    mniVecStep A x lam =
      let w := mniDirection (newtonAuxVec A x lam)
      let xTilde := ((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ w)⁻¹ • w
      (l1Norm xTilde)⁻¹ • xTilde := rfl

private lemma mniVecStep_tilde_nonneg [NeZero n] (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : 0 ≤ x) (lam : ℝ) :
    0 ≤ ((m - 2 : ℕ) : ℝ) • x +
      (onesVec n ⬝ᵥ mniDirection (newtonAuxVec A x lam))⁻¹ •
        mniDirection (newtonAuxVec A x lam) := by
  intro i
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i))
    (inv_dotProduct_smul_mniDirection_nonneg (newtonAuxVec A x lam) i)

/-- Whenever `0 ≤ x`, the MNI vector update `mniVecStep A x lam` is entrywise nonnegative. -/
theorem mniVecStep_nonneg [NeZero n] (A : CubicTensor m n ℝ) {x : Fin n → ℝ} (hx : 0 ≤ x)
    (lam : ℝ) :
    0 ≤ mniVecStep A x lam := by
  rw [mniVecStep_def]
  dsimp only
  intro i
  exact mul_nonneg (inv_nonneg.mpr (l1Norm_nonneg _)) (mniVecStep_tilde_nonneg A hx lam i)

private lemma onesVec_dotProduct_mniVecStep_of_tilde_ne_zero [NeZero n] (A : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : 0 ≤ x) (lam : ℝ)
    (hne : ((m - 2 : ℕ) : ℝ) • x +
      (onesVec n ⬝ᵥ mniDirection (newtonAuxVec A x lam))⁻¹ •
        mniDirection (newtonAuxVec A x lam) ≠ 0) :
    onesVec n ⬝ᵥ mniVecStep A x lam = 1 := by
  rw [mniVecStep_def]
  dsimp only
  rw [dotProduct_smul, smul_eq_mul,
    ← l1Norm_eq_dotProduct_onesVec_of_nonneg (mniVecStep_tilde_nonneg A hx lam),
    inv_mul_cancel₀ (l1Norm_eq_zero_iff.not.mpr hne)]

/-- For `2 ≤ m`, `0 ≤ x` with `eᵀ x = 1`, and nonzero MNI projected direction
`mniDirection (newtonAuxVec A x lam) ≠ 0`, the MNI vector update satisfies `eᵀ x_{k+1} = 1`
(even when `eᵀ ŵ_k = 0`). -/
theorem onesVec_dotProduct_mniVecStep (hm : 2 ≤ m) [NeZero n] (A : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : 0 ≤ x) (hx1 : onesVec n ⬝ᵥ x = 1) {lam : ℝ}
    (hw : mniDirection (newtonAuxVec A x lam) ≠ 0) :
    onesVec n ⬝ᵥ mniVecStep A x lam = 1 := by
  let _ := hm
  let _ := hx1
  refine onesVec_dotProduct_mniVecStep_of_tilde_ne_zero A hx lam fun h0 ↦ ?_
  set w := mniDirection (newtonAuxVec A x lam)
  have hdot_w : onesVec n ⬝ᵥ ((onesVec n ⬝ᵥ w)⁻¹ • w) = 1 := by
    rw [dotProduct_smul, smul_eq_mul,
      inv_mul_cancel₀ (dotProduct_mniDirection_ne_zero_of_ne_zero hw)]
  have hdot0 : onesVec n ⬝ᵥ (((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ w)⁻¹ • w) = 0 := by
    rw [h0, dotProduct_zero]
  have hge : 1 ≤ onesVec n ⬝ᵥ (((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ w)⁻¹ • w) := by
    rw [← hdot_w, dotProduct_add, le_add_iff_nonneg_left, onesVec_dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx i)
  linarith

/-- For `3 ≤ m` and `0 ≤ x` with `eᵀ x = 1`, the MNI vector update always satisfies
`eᵀ x_{k+1} = 1` (even when `mniDirection (newtonAuxVec A x lam) = 0` or `eᵀ ŵ_k = 0`). -/
theorem onesVec_dotProduct_mniVecStep_of_three_le (hm : 3 ≤ m) [NeZero n] (A : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : 0 ≤ x) (hx1 : onesVec n ⬝ᵥ x = 1) (lam : ℝ) :
    onesVec n ⬝ᵥ mniVecStep A x lam = 1 := by
  refine onesVec_dotProduct_mniVecStep_of_tilde_ne_zero A hx lam fun h0 ↦ ?_
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 2 by omega)
  have hdot0 : onesVec n ⬝ᵥ (((m - 2 : ℕ) : ℝ) • x +
      (onesVec n ⬝ᵥ mniDirection (newtonAuxVec A x lam))⁻¹ •
        mniDirection (newtonAuxVec A x lam)) = 0 := by
    rw [h0, dotProduct_zero]
  have hge : ((m - 2 : ℕ) : ℝ) ≤ onesVec n ⬝ᵥ (((m - 2 : ℕ) : ℝ) • x +
      (onesVec n ⬝ᵥ mniDirection (newtonAuxVec A x lam))⁻¹ •
        mniDirection (newtonAuxVec A x lam)) := by
    have hsc : onesVec n ⬝ᵥ (((m - 2 : ℕ) : ℝ) • x) = ((m - 2 : ℕ) : ℝ) := by
      rw [dotProduct_smul, hx1, smul_eq_mul, mul_one]
    rw [dotProduct_add, hsc, le_add_iff_nonneg_right, onesVec_dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      inv_dotProduct_smul_mniDirection_nonneg (newtonAuxVec A x lam) i
  linarith

/-- For `3 ≤ m` and strictly positive `x > 0` with `eᵀ x = 1`, every coordinate of the MNI vector
update `mniVecStep A x lam` is strictly positive (even when `eᵀ ŵ_k = 0`). -/
theorem mniVecStep_pos (hm : 3 ≤ m) [NeZero n] (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hx1 : onesVec n ⬝ᵥ x = 1) (lam : ℝ) (i : Fin n) :
    0 < mniVecStep A x lam i := by
  have hdot1 : onesVec n ⬝ᵥ mniVecStep A x lam = 1 :=
    onesVec_dotProduct_mniVecStep_of_three_le hm A (fun j ↦ (hx j).le) hx1 lam
  rw [mniVecStep_def] at hdot1 ⊢
  dsimp only at hdot1 ⊢
  set w := mniDirection (newtonAuxVec A x lam)
  set xTilde := ((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ w)⁻¹ • w
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 2 by omega)
  have htilde_i_pos : 0 < xTilde i := by
    have h1 : 0 < ((m - 2 : ℕ) : ℝ) * x i := mul_pos hm2_pos (hx i)
    have h2 : 0 ≤ ((onesVec n ⬝ᵥ mniDirection (newtonAuxVec A x lam))⁻¹ •
        mniDirection (newtonAuxVec A x lam)) i :=
      inv_dotProduct_smul_mniDirection_nonneg (newtonAuxVec A x lam) i
    simp only [xTilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    linarith
  have hinv_pos : 0 < (l1Norm xTilde)⁻¹ :=
    inv_pos.mpr (l1Norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hdot1)
  exact mul_pos hinv_pos htilde_i_pos

/-- Default MNI eigenvalue update clamping `λ̂_{k+1} = (λ_k - (eᵀ ŵ_k)⁻¹) / (m - 1)` to the
Collatz–Wielandt interval `[minVecRatio (A xNext^{m-1}) xNext, maxVecRatio (A xNext^{m-1}) xNext]`
(returning the upper bound when `eᵀ ŵ_k = 0`). -/
noncomputable def mniDefaultLambda [NeZero n] (A : CubicTensor m n ℝ) (x xNext : Fin n → ℝ)
    (lam : ℝ) : ℝ :=
  let wHat := newtonAuxVec A x lam
  let lamHat := ((m - 1 : ℕ) : ℝ)⁻¹ * (lam - (onesVec n ⬝ᵥ wHat)⁻¹)
  let lamBar := maxVecRatio (A.vecContract xNext) xNext
  let lamUnder := minVecRatio (A.vecContract xNext) xNext
  if onesVec n ⬝ᵥ wHat = 0 ∨ lamBar < lamHat then lamBar
  else if lamHat < lamUnder then lamUnder
  else lamHat
theorem mniDefaultLambda_def [NeZero n] (A : CubicTensor m n ℝ) (x xNext : Fin n → ℝ) (lam : ℝ) :
    mniDefaultLambda A x xNext lam =
      let wHat := newtonAuxVec A x lam
      let lamHat := ((m - 1 : ℕ) : ℝ)⁻¹ * (lam - (onesVec n ⬝ᵥ wHat)⁻¹)
      let lamBar := maxVecRatio (A.vecContract xNext) xNext
      let lamUnder := minVecRatio (A.vecContract xNext) xNext
      if onesVec n ⬝ᵥ wHat = 0 ∨ lamBar < lamHat then lamBar
      else if lamHat < lamUnder then lamUnder
      else lamHat := rfl

/-- `mniDefaultLambda` always lies in the Collatz–Wielandt interval
`[minVecRatio (A xNext^{m-1}) xNext, maxVecRatio (A xNext^{m-1}) xNext]`. -/
theorem mniDefaultLambda_mem_Icc [NeZero n] (A : CubicTensor m n ℝ) (x xNext : Fin n → ℝ)
    (lam : ℝ) :
    mniDefaultLambda A x xNext lam ∈
      Set.Icc (minVecRatio (A.vecContract xNext) xNext)
        (maxVecRatio (A.vecContract xNext) xNext) := by
  have hle := minVecRatio_le_maxVecRatio (A.vecContract xNext) xNext
  rw [mniDefaultLambda_def]
  dsimp only
  split_ifs with h1 h2
  · exact ⟨hle, le_rfl⟩
  · exact ⟨le_rfl, hle⟩
  · push Not at h1 h2
    exact ⟨h2, h1.2⟩

/-- For nonnegative `w ≥ 0` and nonzero `v ≠ 0`, `bllxMinRatio w v ≤ bllxMaxRatio w v`. -/
theorem bllxMinRatio_le_bllxMaxRatio {w v : Fin n → ℝ} (hw : 0 ≤ w) (hv : v ≠ 0) :
    bllxMinRatio w v ≤ bllxMaxRatio w v := by
  have h₂ : (nzSupport v).Nonempty := nzSupport_nonempty_iff.mpr hv
  by_cases h₁₂ : (nzSupport w \ (nzSupport w ∩ nzSupport v)).Nonempty
  · rw [bllxMinRatio_of_sdiff_nonempty hv h₁₂, bllxMaxRatio_of_sdiff_nonempty hv h₁₂]
    obtain ⟨i₀, hi₀⟩ := h₁₂
    exact (hw i₀).trans ((Finset.le_sup' (fun i ↦ w i) hi₀).trans (le_max_right _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at h₁₂
    rw [bllxMinRatio_of_sdiff_eq_empty hv h₁₂, bllxMaxRatio_of_sdiff_eq_empty hv h₁₂]
    obtain ⟨i₀, hi₀⟩ := h₂
    exact (Finset.inf'_le (fun i ↦ w i / v i) hi₀).trans
      (Finset.le_sup' (fun i ↦ w i / v i) hi₀)

/-- Intermediate unprojected vector `x̃ = (m - 2) x + (eᵀ ŵ)⁻¹ ŵ` of the Bi–Li–Liu–Xiao projected
Newton iteration (PNI). -/
noncomputable def pniTildeVec (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  ((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹ • newtonAuxVec A x lam
theorem pniTildeVec_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    pniTildeVec A x lam =
      ((m - 2 : ℕ) : ℝ) • x + (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹ • newtonAuxVec A x lam := rfl
@[simp, grind =] theorem pniTildeVec_apply (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ)
    (i : Fin n) :
    pniTildeVec A x lam i =
      ((m - 2 : ℕ) : ℝ) * x i +
        (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹ * newtonAuxVec A x lam i := rfl

/-- When `2 ≤ m`, `eᵀ x = 1`, and `eᵀ ŵ ≠ 0`, the PNI intermediate vector satisfies
`eᵀ x̃ = m - 1`. -/
theorem onesVec_dotProduct_pniTildeVec (hm : 2 ≤ m) {A : CubicTensor m n ℝ} {x : Fin n → ℝ}
    {lam : ℝ} (hx1 : onesVec n ⬝ᵥ x = 1) (hw : onesVec n ⬝ᵥ newtonAuxVec A x lam ≠ 0) :
    onesVec n ⬝ᵥ pniTildeVec A x lam = ((m - 1 : ℕ) : ℝ) := by
  rw [pniTildeVec_def, dotProduct_add, dotProduct_smul, dotProduct_smul, hx1, smul_eq_mul,
    smul_eq_mul, mul_one, inv_mul_cancel₀ hw, show m - 1 = (m - 2) + 1 by omega, Nat.cast_add,
    Nat.cast_one]

/-- When `2 ≤ m`, `eᵀ x = 1`, and `eᵀ ŵ ≠ 0`, `pniTildeVec A x λ` has at least one strictly
positive coordinate. -/
theorem exists_pos_pniTildeVec (hm : 2 ≤ m) {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hx1 : onesVec n ⬝ᵥ x = 1) (hw : onesVec n ⬝ᵥ newtonAuxVec A x lam ≠ 0) :
    ∃ i : Fin n, 0 < pniTildeVec A x lam i := by
  by_contra hall
  push Not at hall
  have hsum_nonpos : ∑ i : Fin n, pniTildeVec A x lam i ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hall i
  have hsum_eq : ∑ i : Fin n, pniTildeVec A x lam i = ((m - 1 : ℕ) : ℝ) := by
    rw [← onesVec_dotProduct, onesVec_dotProduct_pniTildeVec hm hx1 hw]
  have hm_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  linarith

/-- Projected vector update `x_{k+1} = simplexPosProj (pniTildeVec A x_k λ_k)` of PNI. -/
noncomputable def pniVecStep (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) : Fin n → ℝ :=
  simplexPosProj (pniTildeVec A x lam)
theorem pniVecStep_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    pniVecStep A x lam = simplexPosProj (pniTildeVec A x lam) := rfl

/-- Bi–Li–Liu–Xiao PNI eigenvalue update interpolating between
`λ̂ = (λ - (eᵀ ŵ)⁻¹) / (m - 1)` and `bllxMaxRatio (A xNext^{m-1}) xNext` (when
`λ̂ ≤ (λ̲ + λ̅) / 2`) or `bllxMinRatio (A xNext^{m-1}) xNext` (otherwise) with parameter `β`. -/
noncomputable def pniLambdaStep (A : CubicTensor m n ℝ) (x xNext : Fin n → ℝ) (lam β : ℝ) : ℝ :=
  let lamHat := ((m - 1 : ℕ) : ℝ)⁻¹ * (lam - (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹)
  let lamUnder := bllxMinRatio (A.vecContract xNext) xNext
  let lamBar := bllxMaxRatio (A.vecContract xNext) xNext
  if lamHat ≤ (lamUnder + lamBar) / 2 then
    lamHat + β * (lamBar - lamHat)
  else
    lamHat + β * (lamUnder - lamHat)
theorem pniLambdaStep_def (A : CubicTensor m n ℝ) (x xNext : Fin n → ℝ) (lam β : ℝ) :
    pniLambdaStep A x xNext lam β =
      let lamHat := ((m - 1 : ℕ) : ℝ)⁻¹ * (lam - (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹)
      let lamUnder := bllxMinRatio (A.vecContract xNext) xNext
      let lamBar := bllxMaxRatio (A.vecContract xNext) xNext
      if lamHat ≤ (lamUnder + lamBar) / 2 then
        lamHat + β * (lamBar - lamHat)
      else
        lamHat + β * (lamUnder - lamHat) := rfl
@[simp, grind =] theorem pniLambdaStep_zero_beta (A : CubicTensor m n ℝ) (x xNext : Fin n → ℝ)
    (lam : ℝ) :
    pniLambdaStep A x xNext lam 0 =
      ((m - 1 : ℕ) : ℝ)⁻¹ * (lam - (onesVec n ⬝ᵥ newtonAuxVec A x lam)⁻¹) := by
  simp [pniLambdaStep_def]

/-- One step of the Bi–Li–Liu–Xiao projected Newton iteration (PNI) with parameter `β`. -/
noncomputable def pniStep (A : CubicTensor m n ℝ) (β : ℝ) (z : (Fin n → ℝ) × ℝ) :
    (Fin n → ℝ) × ℝ :=
  let xNext := pniVecStep A z.1 z.2
  (xNext, pniLambdaStep A z.1 xNext z.2 β)
theorem pniStep_def (A : CubicTensor m n ℝ) (β : ℝ) (z : (Fin n → ℝ) × ℝ) :
    pniStep A β z =
      let xNext := pniVecStep A z.1 z.2
      (xNext, pniLambdaStep A z.1 xNext z.2 β) := rfl
@[simp, grind =] theorem pniStep_fst (A : CubicTensor m n ℝ) (β : ℝ) (z : (Fin n → ℝ) × ℝ) :
    (pniStep A β z).1 = pniVecStep A z.1 z.2 := rfl
@[simp, grind =] theorem pniStep_snd (A : CubicTensor m n ℝ) (β : ℝ) (z : (Fin n → ℝ) × ℝ) :
    (pniStep A β z).2 = pniLambdaStep A z.1 (pniVecStep A z.1 z.2) z.2 β := rfl

/-- Iterate sequence of the Bi–Li–Liu–Xiao projected Newton iteration (PNI) starting from
`(x₀, lam₀)` with parameter sequence `β : ℕ → ℝ`. -/
noncomputable def pniSeq (A : CubicTensor m n ℝ) (β : ℕ → ℝ) (x₀ : Fin n → ℝ) (lam₀ : ℝ) :
    ℕ → (Fin n → ℝ) × ℝ
  | 0 => (x₀, lam₀)
  | k + 1 => pniStep A (β k) (pniSeq A β x₀ lam₀ k)
@[simp, grind =] theorem pniSeq_zero (A : CubicTensor m n ℝ) (β : ℕ → ℝ) (x₀ : Fin n → ℝ)
    (lam₀ : ℝ) : pniSeq A β x₀ lam₀ 0 = (x₀, lam₀) := rfl
@[simp, grind =] theorem pniSeq_succ (A : CubicTensor m n ℝ) (β : ℕ → ℝ) (x₀ : Fin n → ℝ)
    (lam₀ : ℝ) (k : ℕ) :
    pniSeq A β x₀ lam₀ (k + 1) = pniStep A (β k) (pniSeq A β x₀ lam₀ k) := rfl

/-- Initial eigenvalue `λ₀ = maxVecRatio (A x₀^{m-1}) x₀` of the modified projected Newton
iteration (MPNI). -/
noncomputable def mpniInitLambda [NeZero n] (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) : ℝ :=
  maxVecRatio (A.vecContract x₀) x₀
theorem mpniInitLambda_def [NeZero n] (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) :
    mpniInitLambda A x₀ = maxVecRatio (A.vecContract x₀) x₀ := rfl

/-- One step `(simplexPosProj x̂, max λ̂ 0)` of the modified projected Newton iteration (MPNI),
where `(x̂, λ̂) = newtonStepZ A z`. -/
noncomputable def mpniStep (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  let p := newtonStepZ A z
  (simplexPosProj p.1, max p.2 0)
theorem mpniStep_def (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    mpniStep A z =
      let p := newtonStepZ A z
      (simplexPosProj p.1, max p.2 0) := rfl
@[simp, grind =] theorem mpniStep_fst (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (mpniStep A z).1 = simplexPosProj (newtonStepZ A z).1 := rfl
@[simp, grind =] theorem mpniStep_snd (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    (mpniStep A z).2 = max (newtonStepZ A z).2 0 := rfl

/-- Iterate sequence of MPNI starting from an arbitrary initial pair `(x₀, lam₀)`. -/
noncomputable def mpniSeq (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (lam₀ : ℝ) :
    ℕ → (Fin n → ℝ) × ℝ
  | 0 => (x₀, lam₀)
  | k + 1 => mpniStep A (mpniSeq A x₀ lam₀ k)
@[simp, grind =] theorem mpniSeq_zero (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (lam₀ : ℝ) :
    mpniSeq A x₀ lam₀ 0 = (x₀, lam₀) := rfl
@[simp, grind =] theorem mpniSeq_succ (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (lam₀ : ℝ)
    (k : ℕ) : mpniSeq A x₀ lam₀ (k + 1) = mpniStep A (mpniSeq A x₀ lam₀ k) := rfl

/-- `mpniSeq A x₀ lam₀ k` equals the `k`-fold iterate `(mpniStep A)^[k] (x₀, lam₀)`. -/
theorem mpniSeq_eq_iterate (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (lam₀ : ℝ) (k : ℕ) :
    mpniSeq A x₀ lam₀ k = (mpniStep A)^[k] (x₀, lam₀) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mpniSeq_succ, ih, Function.iterate_succ_apply']

/-- Iterate sequence of MPNI initialized with `λ₀ = mpniInitLambda A x₀`. -/
noncomputable def mpniInitSeq [NeZero n] (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × ℝ :=
  mpniSeq A x₀ (mpniInitLambda A x₀)
theorem mpniInitSeq_def [NeZero n] (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) :
    mpniInitSeq A x₀ = mpniSeq A x₀ (mpniInitLambda A x₀) := rfl
@[simp, grind =] theorem mpniInitSeq_zero [NeZero n] (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) :
    mpniInitSeq A x₀ 0 = (x₀, mpniInitLambda A x₀) := rfl
@[simp, grind =] theorem mpniInitSeq_succ [NeZero n] (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) : mpniInitSeq A x₀ (k + 1) = mpniStep A (mpniInitSeq A x₀ k) := rfl

/-- The vector component `(mpniStep A z).1` is entrywise nonnegative. -/
theorem mpniStep_nonneg_fst (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    0 ≤ (mpniStep A z).1 :=
  simplexPosProj_nonneg _

/-- The scalar component `(mpniStep A z).2` is nonnegative. -/
theorem mpniStep_nonneg_snd (A : CubicTensor m n ℝ) (z : (Fin n → ℝ) × ℝ) :
    0 ≤ (mpniStep A z).2 :=
  le_max_right _ 0

/-- Whenever `Jf(z.1, z.2)` is nonsingular, `(mpniStep A z).1` has unit `ℓ₁` norm. -/
theorem l1Norm_mpniStep_fst {A : CubicTensor m n ℝ} {z : (Fin n → ℝ) × ℝ}
    (hJ : IsUnit (zJacobian A z.1 z.2).det) :
    l1Norm (mpniStep A z).1 = 1 := by
  have hdot : onesVec n ⬝ᵥ (newtonStepZ A z).1 = 1 :=
    onesVec_dotProduct_newtonStepZ_fst hJ
  have hpos : ∃ i : Fin n, 0 < (newtonStepZ A z).1 i :=
    l1Norm_posPartVec_pos_iff.mp
      (zero_lt_one.trans_le (one_le_l1Norm_posPartVec_of_dotProduct_onesVec_eq_one hdot))
  exact l1Norm_simplexPosProj_eq_one hpos

/-- Whenever `Jf(z.1, z.2)` is nonsingular, `eᵀ (mpniStep A z).1 = 1`. -/
theorem onesVec_dotProduct_mpniStep_fst {A : CubicTensor m n ℝ} {z : (Fin n → ℝ) × ℝ}
    (hJ : IsUnit (zJacobian A z.1 z.2).det) :
    onesVec n ⬝ᵥ (mpniStep A z).1 = 1 := by
  rw [← l1Norm_eq_dotProduct_onesVec_of_nonneg (mpniStep_nonneg_fst A z), l1Norm_mpniStep_fst hJ]

/-- Every nonnegative `Z`-eigenpair `(x, λ)` of a nonnegative tensor `A` is a fixed point of
`mpniStep A`. -/
theorem mpniStep_eq_self_of_isNonnegZEigenpair {A : CubicTensor m n ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hA : IsNonneg A) (heig : IsNonnegZEigenpair A x lam) :
    mpniStep A (x, lam) = (x, lam) := by
  have hz0 : zEigenpairMap A (x, lam) = 0 :=
    (zEigenpairMap_eq_zero_iff_of_nonneg heig.1 lam).mpr heig
  have hstep : newtonStepZ A (x, lam) = (x, lam) :=
    newtonStepZ_eq_self_of_zEigenpairMap_eq_zero hz0
  rw [mpniStep_def, hstep]
  ext i
  · exact congrFun (simplexPosProj_eq_self heig.1 heig.2.2) i
  · exact max_eq_left (IsNonnegZEigenpair.lam_nonneg heig hA)

end Iterations

/-! ### Section 4: Bordered Jacobian determinant polynomial and perturbation nonsingularity -/

section DetPolynomial
variable {m n : ℕ}

/-- Polynomial bordered matrix `[[X I - T(x), x], [eᵀ, 0]]` over `Polynomial ℝ` whose evaluation
at `λ : ℝ` is `zJacobian A x λ`. -/
noncomputable def zJacobianPolyMatrix (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) (Polynomial ℝ) :=
  Matrix.fromBlocks
    ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) -
      (contractJacobian A x).map Polynomial.C)
    (Matrix.replicateCol Unit (fun i ↦ Polynomial.C (x i)))
    (Matrix.replicateRow Unit (fun _ : Fin n ↦ (1 : Polynomial ℝ)))
    (0 : Matrix Unit Unit (Polynomial ℝ))

theorem zJacobianPolyMatrix_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    zJacobianPolyMatrix A x =
      Matrix.fromBlocks
        ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) -
          (contractJacobian A x).map Polynomial.C)
        (Matrix.replicateCol Unit (fun i ↦ Polynomial.C (x i)))
        (Matrix.replicateRow Unit (fun _ : Fin n ↦ (1 : Polynomial ℝ)))
        (0 : Matrix Unit Unit (Polynomial ℝ)) := rfl
@[simp, grind =] theorem zJacobianPolyMatrix_inl_inl (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    zJacobianPolyMatrix A x (Sum.inl i) (Sum.inl j) =
      ((Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) -
        (contractJacobian A x).map Polynomial.C) i j := rfl
@[simp, grind =] theorem zJacobianPolyMatrix_inl_inr (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i : Fin n) (u : Unit) :
    zJacobianPolyMatrix A x (Sum.inl i) (Sum.inr u) = Polynomial.C (x i) := rfl
@[simp, grind =] theorem zJacobianPolyMatrix_inr_inl (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (u : Unit) (j : Fin n) :
    zJacobianPolyMatrix A x (Sum.inr u) (Sum.inl j) = 1 := rfl
@[simp, grind =] theorem zJacobianPolyMatrix_inr_inr (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (u v : Unit) :
    zJacobianPolyMatrix A x (Sum.inr u) (Sum.inr v) = 0 := rfl

/-- Univariate polynomial `det (zJacobianPolyMatrix A x)` representing `λ ↦ det Jf(x, λ)`. -/
noncomputable def zJacobianDetPoly (A : CubicTensor m n ℝ) (x : Fin n → ℝ) : Polynomial ℝ :=
  (zJacobianPolyMatrix A x).det
theorem zJacobianDetPoly_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    zJacobianDetPoly A x = (zJacobianPolyMatrix A x).det := rfl

/-- Evaluating `zJacobianDetPoly A x` at `lam : ℝ` recovers `(zJacobian A x lam).det`. -/
theorem eval_zJacobianDetPoly (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    (zJacobianDetPoly A x).eval lam = (zJacobian A x lam).det := by
  rw [zJacobianDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext (i | u) (j | v)
  · rw [RingHom.mapMatrix_apply, Matrix.map_apply, zJacobianPolyMatrix_inl_inl, zJacobian_inl_inl,
      Polynomial.coe_evalRingHom]
    by_cases hij : i = j <;> simp [hij]
  · simp
  · simp
  · simp

private lemma degree_zJacobianPolyMatrix_inl_le_one (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (a : Fin n ⊕ Unit) (k : Fin n) :
    (zJacobianPolyMatrix A x a (Sum.inl k)).degree ≤ 1 := by
  rcases a with j | u
  · by_cases hjk : j = k
    · subst hjk
      simp only [zJacobianPolyMatrix_inl_inl, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply]
      exact (Polynomial.degree_X_sub_C _).le
    · simp only [zJacobianPolyMatrix_inl_inl, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hjk, smul_eq_mul, mul_zero, zero_sub, Matrix.map_apply,
        ← Polynomial.C_neg]
      exact Polynomial.degree_C_le.trans (by decide)
  · simp only [zJacobianPolyMatrix_inr_inl, Polynomial.degree_one]
    decide

private lemma degree_zJacobianPolyMatrix_inl_le_zero_of_ne (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    {a : Fin n ⊕ Unit} {k : Fin n} (hne : a ≠ Sum.inl k) :
    (zJacobianPolyMatrix A x a (Sum.inl k)).degree ≤ 0 := by
  rcases a with j | u
  · have hjk : j ≠ k := fun h ↦ hne (congrArg Sum.inl h)
    simp only [zJacobianPolyMatrix_inl_inl, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hjk, smul_eq_mul, mul_zero, zero_sub, Matrix.map_apply,
      ← Polynomial.C_neg]
    exact Polynomial.degree_C_le
  · simp [zJacobianPolyMatrix_inr_inl]

private noncomputable def zJacPermTerm (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n ⊕ Unit)) : Polynomial ℝ :=
  (Equiv.Perm.sign σ : ℤ) • ∏ a : Fin n ⊕ Unit, zJacobianPolyMatrix A x (σ a) a

private lemma zJacPermTerm_swap_eq (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    zJacPermTerm A x (Equiv.swap (Sum.inl i) (Sum.inr ())) =
      Polynomial.C (-x i) *
        ∏ k ∈ Finset.univ.erase i,
          (Polynomial.X - Polynomial.C (contractJacobian A x k k)) := by
  have hne : (Sum.inl i : Fin n ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  rw [zJacPermTerm, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, neg_one_zsmul,
    Fintype.prod_sum_type, Finset.univ_unique (α := Unit), PUnit.default_eq_unit,
    Finset.prod_singleton, Equiv.swap_apply_right, zJacobianPolyMatrix_inl_inr]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Equiv.swap_apply_left,
    zJacobianPolyMatrix_inr_inl, one_mul]
  have hprod : (∏ k ∈ Finset.univ.erase i,
      zJacobianPolyMatrix A x (Equiv.swap (Sum.inl i) (Sum.inr ()) (Sum.inl k)) (Sum.inl k)) =
      ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (contractJacobian A x k k)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hki (Sum.inl.inj h)) Sum.inl_ne_inr]
    simp [zJacobianPolyMatrix_inl_inl]
  rw [hprod, Polynomial.C_neg]
  ring

private lemma monic_prod_X_sub_C_erase (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (∏ k ∈ Finset.univ.erase i,
      (Polynomial.X - Polynomial.C (contractJacobian A x k k))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (contractJacobian A x k k)

private lemma natDegree_prod_X_sub_C_erase (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (∏ k ∈ Finset.univ.erase i,
      (Polynomial.X - Polynomial.C (contractJacobian A x k k))).natDegree = n - 1 := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
    Polynomial.monic_X_sub_C (contractJacobian A x k k)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

private lemma degree_zJacPermTerm_swap_le (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (zJacPermTerm A x (Equiv.swap (Sum.inl i) (Sum.inr ()))).degree ≤
      ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [zJacPermTerm_swap_eq]
  have hdeg : (∏ k ∈ Finset.univ.erase i,
      (Polynomial.X - Polynomial.C (contractJacobian A x k k))).degree =
      ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (monic_prod_X_sub_C_erase A x i).ne_zero,
      natDegree_prod_X_sub_C_erase A x i]
  calc (Polynomial.C (-x i) * ∏ k ∈ Finset.univ.erase i,
        (Polynomial.X - Polynomial.C (contractJacobian A x k k))).degree
      ≤ (Polynomial.C (-x i)).degree + (∏ k ∈ Finset.univ.erase i,
          (Polynomial.X - Polynomial.C (contractJacobian A x k k))).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((n - 1 : ℕ) : WithBot ℕ) := add_le_add Polynomial.degree_C_le hdeg.le
    _ = ((n - 1 : ℕ) : WithBot ℕ) := zero_add _

private lemma coeff_zJacPermTerm_swap (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (zJacPermTerm A x (Equiv.swap (Sum.inl i) (Sum.inr ()))).coeff (n - 1) = -x i := by
  rw [zJacPermTerm_swap_eq, Polynomial.coeff_C_mul]
  have hcoeff1 : (∏ k ∈ Finset.univ.erase i,
      (Polynomial.X - Polynomial.C (contractJacobian A x k k))).coeff (n - 1) = 1 := by
    rw [← natDegree_prod_X_sub_C_erase A x i, ← Polynomial.leadingCoeff,
      (monic_prod_X_sub_C_erase A x i).leadingCoeff]
  rw [hcoeff1, mul_one]

private lemma degree_zJacPermTerm_lt_of_forall_ne_swap (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    {σ : Equiv.Perm (Fin n ⊕ Unit)}
    (hnot : ∀ i : Fin n, σ ≠ Equiv.swap (Sum.inl i) (Sum.inr ())) :
    (zJacPermTerm A x σ).degree < ((n - 1 : ℕ) : WithBot ℕ) := by
  rcases hinr : σ (Sum.inr ()) with i | ⟨⟩
  · obtain ⟨k₀, hk₀_ne, hk₀_fix⟩ := exists_other_nonfixed_of_ne_swap hinr (hnot i)
    have hi_fix : σ (Sum.inl i) ≠ Sum.inl i := fun h ↦
      Sum.inl_ne_inr (σ.injective (h.trans hinr.symm))
    have hn2 : 2 ≤ n := by
      have hcard : ({i, k₀} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rwa [Finset.card_pair hk₀_ne.symm, Finset.card_univ, Fintype.card_fin] at hcard
    let g : Fin n → ℕ := fun k ↦ if k = i ∨ k = k₀ then 0 else 1
    have hdeg_k (k : Fin n) :
        (zJacobianPolyMatrix A x (σ (Sum.inl k)) (Sum.inl k)).degree ≤ (g k : WithBot ℕ) := by
      by_cases hcond : k = i ∨ k = k₀
      · simp only [g, hcond, ↓reduceIte, Nat.cast_zero]
        rcases hcond with rfl | rfl
        · exact degree_zJacobianPolyMatrix_inl_le_zero_of_ne A x hi_fix
        · exact degree_zJacobianPolyMatrix_inl_le_zero_of_ne A x hk₀_fix
      · simp only [g, hcond, ↓reduceIte, Nat.cast_one]
        exact degree_zJacobianPolyMatrix_inl_le_one A x _ _
    have hsum_g : ∑ k : Fin n, g k = n - 2 := by
      have hfilt : (Finset.univ.erase i).erase k₀ =
          Finset.univ.filter (fun k ↦ ¬ (k = i ∨ k = k₀)) := by
        ext k
        simp [and_comm]
      have heq : ∑ k : Fin n, g k = ((Finset.univ.erase i).erase k₀).card := by
        rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h : k = i ∨ k = k₀ <;> simp [g, h]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hprod_le : (∏ a : Fin n ⊕ Unit, zJacobianPolyMatrix A x (σ a) a).degree ≤
        ((n - 2 : ℕ) : WithBot ℕ) := by
      rw [Fintype.prod_sum_type, Finset.univ_unique (α := Unit), PUnit.default_eq_unit,
        Finset.prod_singleton, hinr, zJacobianPolyMatrix_inl_inr]
      calc ((∏ k : Fin n, zJacobianPolyMatrix A x (σ (Sum.inl k)) (Sum.inl k)) *
            Polynomial.C (x i)).degree
          ≤ (∏ k : Fin n, zJacobianPolyMatrix A x (σ (Sum.inl k)) (Sum.inl k)).degree +
              (Polynomial.C (x i)).degree := Polynomial.degree_mul_le _ _
        _ ≤ (∑ k : Fin n, (g k : WithBot ℕ)) + 0 :=
            add_le_add ((Polynomial.degree_prod_le _ _).trans
              (Finset.sum_le_sum fun k _ ↦ hdeg_k k)) Polynomial.degree_C_le
        _ = ((∑ k : Fin n, g k : ℕ) : WithBot ℕ) := by rw [add_zero, ← Nat.cast_sum]
        _ = ((n - 2 : ℕ) : WithBot ℕ) := by rw [hsum_g]
    exact ((degree_zsmul_unit_le _ _).trans hprod_le).trans_lt
      (Nat.cast_lt.mpr (by omega : n - 2 < n - 1))
  · have hzero : zJacPermTerm A x σ = 0 := by
      rw [zJacPermTerm, Fintype.prod_sum_type, Finset.univ_unique (α := Unit),
        PUnit.default_eq_unit, Finset.prod_singleton, hinr, zJacobianPolyMatrix_inr_inr, mul_zero,
        smul_zero]
    rw [hzero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _

private lemma degree_zJacobianDetPoly_le (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (zJacobianDetPoly A x).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  classical
  rw [zJacobianDetPoly_def, Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  by_cases hswap : ∃ i : Fin n, σ = Equiv.swap (Sum.inl i) (Sum.inr ())
  · rcases hswap with ⟨i, rfl⟩
    exact degree_zJacPermTerm_swap_le A x i
  · push Not at hswap
    exact (degree_zJacPermTerm_lt_of_forall_ne_swap A x hswap).le

/-- When `eᵀ x = 1`, the `(n - 1)`-st coefficient of `zJacobianDetPoly A x` equals `-1`. -/
theorem coeff_zJacobianDetPoly_pred (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : onesVec n ⬝ᵥ x = 1) :
    (zJacobianDetPoly A x).coeff (n - 1) = -1 := by
  classical
  let τ : Fin n → Equiv.Perm (Fin n ⊕ Unit) := fun i ↦ Equiv.swap (Sum.inl i) (Sum.inr ())
  have hτ_inj : Function.Injective τ := fun i j hij ↦ by
    have h := Equiv.congr_fun hij (Sum.inr ())
    simpa [τ] using h
  let S : Finset (Equiv.Perm (Fin n ⊕ Unit)) := Finset.univ.image τ
  rw [zJacobianDetPoly_def, Matrix.det_apply]
  change Polynomial.lcoeff ℝ (n - 1) (∑ σ : Equiv.Perm (Fin n ⊕ Unit), zJacPermTerm A x σ) = -1
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun σ ↦ (zJacPermTerm A x σ).coeff (n - 1))
  rw [← hsplit]
  have hsdiff : ∑ σ ∈ Finset.univ \ S, (zJacPermTerm A x σ).coeff (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine degree_zJacPermTerm_lt_of_forall_ne_swap A x fun i hσi ↦ ?_
    exact (Finset.mem_sdiff.mp hσ).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hσi.symm⟩)
  have hS_sum : ∑ σ ∈ S, (zJacPermTerm A x σ).coeff (n - 1) = -1 := by
    rw [Finset.sum_image fun i _ j _ hij ↦ hτ_inj hij]
    simp_rw [τ, coeff_zJacPermTerm_swap, Finset.sum_neg_distrib]
    rw [← onesVec_dotProduct, hx]
  rw [hsdiff, zero_add, hS_sum]

/-- When `eᵀ x = 1`, `zJacobianDetPoly A x` has exact degree `n - 1`. -/
theorem degree_zJacobianDetPoly (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : onesVec n ⬝ᵥ x = 1) :
    (zJacobianDetPoly A x).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
  refine le_antisymm (degree_zJacobianDetPoly_le A x) (Polynomial.le_degree_of_ne_zero ?_)
  rw [coeff_zJacobianDetPoly_pred A hx]
  norm_num

/-- When `eᵀ x = 1`, `zJacobianDetPoly A x` has `natDegree` equal to `n - 1`. -/
theorem natDegree_zJacobianDetPoly (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : onesVec n ⬝ᵥ x = 1) :
    (zJacobianDetPoly A x).natDegree = n - 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_zJacobianDetPoly A hx)

/-- When `eᵀ x = 1`, `zJacobianDetPoly A x` has leading coefficient `-1`. -/
theorem leadingCoeff_zJacobianDetPoly (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : onesVec n ⬝ᵥ x = 1) :
    (zJacobianDetPoly A x).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_zJacobianDetPoly A hx, coeff_zJacobianDetPoly_pred A hx]

/-- Asymptotic behavior `det Jf(x, λ) / (-λ^{n-1}) → 1` as `λ → ∞` whenever `eᵀ x = 1`. -/
theorem tendsto_det_zJacobian_div_neg_pow (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : onesVec n ⬝ᵥ x = 1) :
    Filter.Tendsto (fun lam : ℝ ↦ (zJacobian A x lam).det / (-lam ^ (n - 1)))
      Filter.atTop (nhds 1) := by
  set p := zJacobianDetPoly A x
  have hnat : p.natDegree = n - 1 := natDegree_zJacobianDetPoly A hx
  have hlead : p.coeff (n - 1) = -1 := coeff_zJacobianDetPoly_pred A hx
  let f : ℝ → ℝ := fun lam ↦
    1 + ∑ k ∈ Finset.range (n - 1), (-p.coeff k) * (lam⁻¹) ^ ((n - 1) - k)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n - 1)) :
      Filter.Tendsto (fun lam : ℝ ↦ (-p.coeff k) * (lam⁻¹) ^ ((n - 1) - k))
        Filter.atTop (nhds 0) := by
    have hk_lt : k < n - 1 := Finset.mem_range.mp hk
    have hpow_ne : (n - 1) - k ≠ 0 := by omega
    have hpow0 : Filter.Tendsto (fun lam : ℝ ↦ (lam⁻¹) ^ ((n - 1) - k))
        Filter.atTop (nhds ((0 : ℝ) ^ ((n - 1) - k))) :=
      tendsto_inv_atTop_zero.pow ((n - 1) - k)
    rw [zero_pow hpow_ne] at hpow0
    simpa using hpow0.const_mul (-p.coeff k)
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds 1) := by
    simpa [f] using (tendsto_sum_zero (Finset.range (n - 1)) hterm).const_add 1
  refine hf_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hpow_ne : lam ^ (n - 1) ≠ 0 := pow_ne_zero _ hlam_ne
  rw [← eval_zJacobianDetPoly, show zJacobianDetPoly A x = p from rfl,
    Polynomial.eval_eq_sum_range, hnat, Finset.sum_range_succ, hlead, add_comm, add_div,
    neg_one_mul, neg_div_neg_eq, div_self hpow_ne, Finset.sum_div]
  simp only [f]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n - 1 := (Finset.mem_range.mp hk).le
  have hpow_split : lam ^ (n - 1) = lam ^ k * lam ^ ((n - 1) - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk_le]
  rw [div_neg, hpow_split, ← div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hlam_ne),
    div_eq_mul_inv, ← inv_pow, neg_mul]

/-- Small-perturbation nonsingularity: whenever `eᵀ x = 1`, for every `lam : ℝ` there exists
`δ > 0` such that `zJacobian A x (lam + ε)` is nonsingular for all `ε ∈ (0, δ)`. -/
theorem exists_pos_forall_isUnit_det_zJacobian_add (A : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hx : onesVec n ⬝ᵥ x = 1) (lam : ℝ) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, IsUnit (zJacobian A x (lam + ε)).det := by
  classical
  have hp_ne : zJacobianDetPoly A x ≠ 0 := by
    intro h0
    have hc := coeff_zJacobianDetPoly_pred A hx
    rw [h0, Polynomial.coeff_zero] at hc
    norm_num at hc
  let S : Finset ℝ := (zJacobianDetPoly A x).roots.toFinset.filter (fun r ↦ lam < r)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS - lam, sub_pos.mpr (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, ?_⟩
    intro ε hε
    rw [isUnit_iff_ne_zero, ← eval_zJacobianDetPoly]
    intro heval
    have hmem : lam + ε ∈ S := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr heval), by linarith [hε.1]⟩
    linarith [Finset.min'_le S (lam + ε) hmem, hε.2]
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    rw [isUnit_iff_ne_zero, ← eval_zJacobianDetPoly]
    intro heval
    apply hS
    exact ⟨lam + ε, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr heval), by linarith [hε.1]⟩⟩

end DetPolynomial

/-! ### Section 5: Mathematical equivalence of PNI and MPNI under favorable assumptions -/

section Equivalence
variable {m n : ℕ}

/-- Under the favorable single-step assumptions (`2 ≤ m`, `eᵀ z.1 = 1`, nonnegative Newton
eigenvalue update, nonsingular `z.2 I - T(z.1)` with `β = 0`, and nonsingular `Jf(z.1, z.2)`),
one PNI step coincides with one MPNI step. -/
theorem pniStep_eq_mpniStep_of_favorable (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    {z : (Fin n → ℝ) × ℝ} {β : ℝ} (hz1 : onesVec n ⬝ᵥ z.1 = 1)
    (hlam : 0 ≤ (newtonStepZ A z).2)
    (hM : IsUnit (z.2 • (1 : Matrix (Fin n) (Fin n) ℝ) - contractJacobian A z.1).det)
    (hβ : β = 0)
    (hJ : IsUnit (zJacobian A z.1 z.2).det) :
    pniStep A β z = mpniStep A z := by
  have hw : onesVec n ⬝ᵥ newtonAuxVec A z.1 z.2 ≠ 0 :=
    (isUnit_det_zJacobian_iff_dotProduct_newtonAuxVec_ne_zero hM).mp hJ
  obtain ⟨hfst, hsnd⟩ := newtonStepZ_eq_closedForm hm hz1 hM hw
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m - 1 by omega)
  have htilde : pniTildeVec A z.1 z.2 = ((m - 1 : ℕ) : ℝ) • (newtonStepZ A (z.1, z.2)).1 := by
    rw [hfst, smul_smul, mul_inv_cancel₀ hm1_pos.ne', one_smul, pniTildeVec_def]
  have hp_eta : (z.1, z.2) = z := Prod.eta z
  ext i
  · simp only [pniStep_fst, pniVecStep_def, htilde, hp_eta,
      simplexPosProj_smul_of_pos hm1_pos, mpniStep_fst]
  · simp only [pniStep_snd, hβ, pniLambdaStep_zero_beta, mpniStep_snd, max_eq_left hlam]
    rw [← hsnd, hp_eta]

/-- Under the favorable trajectory assumptions along `seq := mpniSeq A x₀ lam₀` (`2 ≤ m`,
`eᵀ x₀ = 1`, nonnegative Newton eigenvalue updates, nonsingular `λ_k I - T(x_k)` with `β_k = 0`,
and nonsingular bordered Jacobians `Jf(x_k, λ_k)`), the PNI and MPNI iterate sequences coincide
at every step `k : ℕ`. -/
theorem pniSeq_eq_mpniSeq_of_favorable (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    {β : ℕ → ℝ} {x₀ : Fin n → ℝ} {lam₀ : ℝ} (hx₀ : onesVec n ⬝ᵥ x₀ = 1)
    (hlam : ∀ k : ℕ, 0 ≤ (newtonStepZ A (mpniSeq A x₀ lam₀ k)).2)
    (hM : ∀ k : ℕ, IsUnit ((mpniSeq A x₀ lam₀ k).2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
      contractJacobian A (mpniSeq A x₀ lam₀ k).1).det)
    (hβ : ∀ k : ℕ, β k = 0)
    (hJ : ∀ k : ℕ, IsUnit (zJacobian A (mpniSeq A x₀ lam₀ k).1 (mpniSeq A x₀ lam₀ k).2).det)
    (k : ℕ) :
    pniSeq A β x₀ lam₀ k = mpniSeq A x₀ lam₀ k := by
  have hdot : ∀ j : ℕ, onesVec n ⬝ᵥ (mpniSeq A x₀ lam₀ j).1 = 1
    | 0 => hx₀
    | j + 1 => onesVec_dotProduct_mpniStep_fst (hJ j)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pniSeq_succ, ih, mpniSeq_succ]
    exact pniStep_eq_mpniStep_of_favorable hm (hdot k) (hlam k) (hM k) (hβ k) (hJ k)

end Equivalence

end CubicTensor

end Papers.arxiv_2207_07772

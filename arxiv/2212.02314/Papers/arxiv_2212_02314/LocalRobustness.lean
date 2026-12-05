module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.QuantumWasserstein

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Local Diamond-Norm Robustness and Multi-Copy Wasserstein Perturbation Bounds

Single-site evaluation and tensor-product subadditivity of `quantumWassersteinOne`, diamond-norm
local robustness of single-site quantum operations, and single-copy and multi-copy perturbation
bounds for Section 3 of Yinan Hu and Quanyan Zhu, *Finitely Repeated Adversarial Quantum Hypothesis
Testing* (`arXiv:2212.02314v1`), proved under standard Lean axioms.

## Main declarations

- `quantumWassersteinOne_fin_one_eq`: single-site (`n = 1`) identity
  `quantumWassersteinOne σ₁ σ₀ = (1 / 2) * schattenNorm 1 (σ₁ - σ₀)`.
- `quantumWassersteinOne_piKronecker_le`: hybrid-telescoping subadditivity
  `quantumWassersteinOne (Matrix.piKronecker α) (Matrix.piKronecker ρ) ≤ n * (ε / 2)`.
- `IsLocallyRobust`, `isLocallyRobust_id`: diamond-norm local robustness `diamondNorm (E - id) ≤ ε`.
- `quantumWassersteinOne_piKronecker_le_of_isLocallyRobust`,
  `quantumWassersteinOne_le_half_of_isLocallyRobust`,
  `quantumWassersteinOne_le_of_isLocallyRobust`: multi-copy and single-copy Wasserstein bounds
  under locally robust channels.

## Source correspondence

- Section 3, `\label{eq:local_robustness}` (`MAIN_IFAC_draft.tex`,
  lines 435–445): `IsLocallyRobust` and `isLocallyRobust_id`.
- Section 3, `\label{def:wasserstein_infty}`
  (`MAIN_IFAC_draft.tex`, lines 465–476): `quantumWassersteinOne_fin_one_eq`,
  `quantumWassersteinOne_le_half_of_isLocallyRobust`,
  `quantumWassersteinOne_le_of_isLocallyRobust`, and
  `quantumWassersteinOne_piKronecker_le_of_isLocallyRobust`.

## Formalization Notes

- In `\label{def:wasserstein_infty}` (`MAIN_IFAC_draft.tex`, line 473), single-copy `W_1` equals
  `(1 / 2) ‖E_1(ρ_1) - ρ_1‖_1` (`quantumWassersteinOne_fin_one_eq`) rather than
  `‖E_1(ρ_1) - ρ_1‖_1`, so Lemma 2 holds with the sharper constant `ε / 2 ≤ ε` on `n = 1` copy
  (`quantumWassersteinOne_le_half_of_isLocallyRobust`) and scales as `n * (ε / 2)` on `n`
  independent copies (`quantumWassersteinOne_piKronecker_le_of_isLocallyRobust`).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder Kronecker

namespace Papers.arxiv_2212_02314

section LocalRobustness

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- Single-site (`n = 1`) evaluation: for equal-trace Hermitian matrices `σ₁, σ₀` on a nonempty
alphabet `m`, `quantumWassersteinOne σ₁ σ₀ = (1 / 2) * schattenNorm 1 (σ₁ - σ₀)`. -/
theorem quantumWassersteinOne_fin_one_eq [Fintype m] [DecidableEq m] [Nonempty m]
    {σ₁ σ₀ : Matrix (Fin 1 → m) (Fin 1 → m) 𝕜}
    (hσ₁ : σ₁.IsHermitian) (hσ₀ : σ₀.IsHermitian) (htr : σ₁.trace = σ₀.trace) :
    quantumWassersteinOne σ₁ σ₀ = (1 / 2 : ℝ) * Matrix.schattenNorm 1 (σ₁ - σ₀) := by
  let c : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ) * Matrix.schattenNorm 1 (σ₁ - σ₀)
  let D : Fin 1 → Matrix (Fin 1 → m) (Fin 1 → m) 𝕜 := fun _ ↦ σ₁ - σ₀
  have hcD : IsWassersteinDecomp c D (σ₁ - σ₀) := by
    rw [isWassersteinDecomp_def]
    refine ⟨fun _ ↦ mul_nonneg (by norm_num) (Matrix.schattenNorm_nonneg 1 _),
      fun _ ↦ hσ₁.sub hσ₀, fun i ↦ ?_, fun _ ↦ by dsimp only [c, D]; linarith, by simp [D]⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [partialTraceCompl_zero_eq_zero_iff_trace_zero, Matrix.trace_sub, htr, sub_self]
  refine le_antisymm ?_ (half_schattenNorm_one_le_quantumWassersteinOne hσ₁ hσ₀ htr)
  simpa [c] using quantumWassersteinOne_le_of_decomp hcD

private lemma schattenNorm_one_kronecker_of_isDensityMatrix {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {σ : Matrix m₁ m₁ 𝕜} (hσ : σ.IsDensityMatrix) (A : Matrix m₂ m₂ 𝕜) :
    Matrix.schattenNorm 1 (σ ⊗ₖ A) = Matrix.schattenNorm 1 A := by
  have hS : (σ ⊗ₖ A)ᴴ * (σ ⊗ₖ A) = (σ * σ) ⊗ₖ (Aᴴ * A) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hσ.isHermitian.eq]
  have hsq : ((σ ⊗ₖ CFC.abs A) * (σ ⊗ₖ CFC.abs A)) = star (σ ⊗ₖ A) * (σ ⊗ₖ A) := by
    rw [Matrix.star_eq_conjTranspose, hS, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, CFC.abs_mul_abs]
  have hnonneg : 0 ≤ σ ⊗ₖ CFC.abs A :=
    Matrix.nonneg_iff_posSemidef.mpr (hσ.posSemidef.kronecker (Matrix.posSemidef_abs A))
  have habs : CFC.abs (σ ⊗ₖ A) = σ ⊗ₖ CFC.abs A := by
    rw [CFC.abs]
    exact (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hnonneg).mpr hsq
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 (σ ⊗ₖ A),
    Matrix.schattenNorm_eq_re_trace_rpow 1 A, habs,
    CFC.rpow_one _ (hσ.posSemidef.kronecker (Matrix.posSemidef_abs A)).nonneg,
    CFC.rpow_one _ (Matrix.posSemidef_abs A).nonneg, Matrix.trace_kronecker,
    hσ.trace, one_mul]

private lemma schattenNorm_one_submatrix_equiv {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (e : m₂ ≃ m₁) (A : Matrix m₁ m₁ 𝕜) :
    Matrix.schattenNorm 1 (A.submatrix e e) = Matrix.schattenNorm 1 A := by
  let U : Matrix m₂ m₁ 𝕜 := (1 : Matrix m₁ m₁ 𝕜).submatrix e id
  have hU1 : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, U, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      have hne : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
      simp [hne]
  have hAe : A.submatrix e e = U * A * Uᴴ := by
    ext i j
    simp [Matrix.mul_apply, U, Matrix.one_apply]
  have habs_sub : CFC.abs (A.submatrix e e) = (CFC.abs A).submatrix e e := by
    have hnonneg : 0 ≤ (CFC.abs A).submatrix e e :=
      Matrix.nonneg_iff_posSemidef.mpr ((Matrix.posSemidef_abs A).submatrix e)
    have hmul : (CFC.abs A).submatrix e e * (CFC.abs A).submatrix e e =
        star (A.submatrix e e) * (A.submatrix e e) := by
      rw [hAe, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have h1 : (CFC.abs A).submatrix e e = U * CFC.abs A * Uᴴ := by
        ext i j; simp [Matrix.mul_apply, U, Matrix.one_apply]
      rw [h1]
      calc (U * CFC.abs A * Uᴴ) * (U * CFC.abs A * Uᴴ)
          = U * CFC.abs A * (Uᴴ * U) * CFC.abs A * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.abs A * CFC.abs A) * Uᴴ := by
            rw [hU1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U * (Aᴴ * A) * Uᴴ := by
            rw [CFC.abs_mul_abs, Matrix.star_eq_conjTranspose]
        _ = U * (Aᴴ * (1 * A)) * Uᴴ := by rw [Matrix.one_mul]
        _ = U * (Aᴴ * ((Uᴴ * U) * A)) * Uᴴ := by rw [hU1]
        _ = U * (Aᴴ * Uᴴ) * (U * A * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [CFC.abs]
    exact (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hnonneg).mpr hmul
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 (A.submatrix e e),
    Matrix.schattenNorm_eq_re_trace_rpow 1 A, habs_sub,
    CFC.rpow_one _ ((Matrix.posSemidef_abs A).submatrix e).nonneg,
    CFC.rpow_one _ (Matrix.posSemidef_abs A).nonneg]
  simp only [div_self one_ne_zero, Real.rpow_one, Matrix.trace, Matrix.diag_apply,
    Matrix.submatrix_apply]
  rw [Equiv.sum_comp e (fun i ↦ CFC.abs A i i)]

private lemma piKronecker_update_sub_eq {n : ℕ} (i : Fin n)
    (M : Fin n → Matrix m m 𝕜) (A B : Matrix m m 𝕜) :
    Matrix.piKronecker (Function.update M i A) - Matrix.piKronecker (Function.update M i B) =
      ((Matrix.piKronecker (fun j : {j : Fin n // j ≠ i} ↦ M j.1)) ⊗ₖ (A - B)).submatrix
        (Matrix.piSplitRight i (fun _ : Fin n ↦ m))
        (Matrix.piSplitRight i (fun _ : Fin n ↦ m)) := by
  classical
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.piKronecker_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.piSplitRight_apply_fst, Matrix.piSplitRight_apply_snd]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have hrest₁ : (∏ j : {j : Fin n // j ≠ i}, Function.update M i A j.1 (σ j.1) (τ j.1)) =
      ∏ j : {j : Fin n // j ≠ i}, M j.1 (σ j.1) (τ j.1) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]
  have hrest₂ : (∏ j : {j : Fin n // j ≠ i}, Function.update M i B j.1 (σ j.1) (τ j.1)) =
      ∏ j : {j : Fin n // j ≠ i}, M j.1 (σ j.1) (τ j.1) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]
  rw [hrest₁, hrest₂, Function.update_self, Function.update_self]
  ring

private lemma fin_sum_univ_sub {G : Type*} [AddCommGroup G] (n : ℕ) (f : ℕ → G) :
    ∑ i : Fin n, (f (i.val + 1) - f i.val) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      abel

/-- Tensor-product subadditivity: if each site `α i, ρ i` is a density matrix with
`schattenNorm 1 (α i - ρ i) ≤ ε`, then
`quantumWassersteinOne (Matrix.piKronecker α) (Matrix.piKronecker ρ) ≤ n * (ε / 2)`. -/
theorem quantumWassersteinOne_piKronecker_le [Fintype m] [DecidableEq m] {n : ℕ}
    {α ρ : Fin n → Matrix m m 𝕜}
    (hα : ∀ i, (α i).IsDensityMatrix) (hρ : ∀ i, (ρ i).IsDensityMatrix)
    {ε : ℝ} (hε : ∀ i, Matrix.schattenNorm 1 (α i - ρ i) ≤ ε) :
    quantumWassersteinOne (Matrix.piKronecker α) (Matrix.piKronecker ρ) ≤
      (n : ℝ) * (ε / 2) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpi : Matrix.piKronecker α = Matrix.piKronecker ρ := by
      ext σ τ
      simp [Matrix.piKronecker_apply]
    rw [hpi, quantumWassersteinOne_self]
    simp
  have hε_nonneg : 0 ≤ ε := (Matrix.schattenNorm_nonneg 1 _).trans (hε ⟨0, hn⟩)
  let H : ℕ → Matrix (Fin n → m) (Fin n → m) 𝕜 := fun k ↦
    Matrix.piKronecker fun j : Fin n ↦ if j.val < k then α j else ρ j
  let D : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜 := fun i ↦ H (i.val + 1) - H i.val
  let c : Fin n → ℝ := fun _ ↦ ε / 2
  have hD_split (i : Fin n) :
      let M : Fin n → Matrix m m 𝕜 := fun j ↦ if j.val < i.val then α j else ρ j
      H (i.val + 1) = Matrix.piKronecker (Function.update M i (α i)) ∧
      H i.val = Matrix.piKronecker (Function.update M i (ρ i)) ∧
      (∀ j, (M j).IsDensityMatrix) := by
    intro M
    refine ⟨?_, ?_, fun j ↦ by dsimp only [M]; split_ifs <;> [exact hα j; exact hρ j]⟩
    · refine congrArg Matrix.piKronecker (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        dsimp only [M]
        have hval : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
        have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp [hiff]
    · refine congrArg Matrix.piKronecker (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
  have hsum : Matrix.piKronecker α - Matrix.piKronecker ρ = ∑ i : Fin n, D i := by
    have htele : ∑ i : Fin n, (H (i.val + 1) - H i.val) = H n - H 0 :=
      fin_sum_univ_sub n H
    have hHn : H n = Matrix.piKronecker α :=
      congrArg Matrix.piKronecker (funext fun j ↦ by simp [j.isLt])
    have hH0 : H 0 = Matrix.piKronecker ρ :=
      congrArg Matrix.piKronecker (funext fun j ↦ by simp)
    rw [show ∑ i : Fin n, D i = H n - H 0 from htele, hHn, hH0]
  have hcD : IsWassersteinDecomp c D (Matrix.piKronecker α - Matrix.piKronecker ρ) := by
    rw [isWassersteinDecomp_def]
    refine ⟨fun _ ↦ by dsimp only [c]; positivity, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hsum⟩
    · have hH_herm (k : ℕ) : (H k).IsHermitian :=
        Matrix.IsHermitian.piKronecker fun j ↦ by
          split_ifs
          · exact (hα j).isHermitian
          · exact (hρ j).isHermitian
      exact (hH_herm (i.val + 1)).sub (hH_herm i.val)
    · obtain ⟨h1, h2, _⟩ := hD_split i
      dsimp only [D]
      rw [h1, h2, partialTraceCompl_sub, partialTraceCompl_piKronecker,
        partialTraceCompl_piKronecker]
      have hrest : Matrix.piKronecker (fun j : {j : Fin n // j ≠ i} ↦
            Function.update (fun j ↦ if j.val < i.val then α j else ρ j) i (α i) j.1) =
          Matrix.piKronecker (fun j : {j : Fin n // j ≠ i} ↦
            Function.update (fun j ↦ if j.val < i.val then α j else ρ j) i (ρ i) j.1) := by
        refine congrArg Matrix.piKronecker (funext fun j ↦ ?_)
        rw [Function.update_of_ne j.2, Function.update_of_ne j.2]
      rw [Function.update_self, Function.update_self, (hα i).trace, (hρ i).trace, hrest, sub_self]
    · obtain ⟨h1, h2, hM_dens⟩ := hD_split i
      let M : Fin n → Matrix m m 𝕜 := fun j ↦ if j.val < i.val then α j else ρ j
      have hM_prod :
          (Matrix.piKronecker (fun j : {j : Fin n // j ≠ i} ↦ M j.1)).IsDensityMatrix := by
        refine (Matrix.isDensityMatrix_iff).mpr
          ⟨Matrix.PosSemidef.piKronecker fun j ↦ (hM_dens j.1).posSemidef, ?_⟩
        rw [Matrix.trace_piKronecker]
        exact Finset.prod_eq_one fun j _ ↦ (hM_dens j.1).trace
      dsimp only [D]
      rw [h1, h2, piKronecker_update_sub_eq i M (α i) (ρ i),
        schattenNorm_one_submatrix_equiv,
        schattenNorm_one_kronecker_of_isDensityMatrix hM_prod (α i - ρ i)]
      calc Matrix.schattenNorm 1 (α i - ρ i) ≤ ε := hε i
        _ = 2 * c i := by dsimp only [c]; ring
  have hle := quantumWassersteinOne_le_of_decomp hcD
  simpa [c, nsmul_eq_mul] using hle

/-! ### Local Robustness in Diamond Norm and Perturbation Bounds -/

/-- A single-site linear map `E : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜` is locally robust with
tolerance `ε` when `diamondNorm (E - LinearMap.id) ≤ ε`. -/
def IsLocallyRobust [Fintype m] [DecidableEq m] (ε : ℝ)
    (E : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) : Prop :=
  diamondNorm (E - LinearMap.id) ≤ ε

/-- Definitional unfolding of `IsLocallyRobust`. -/
theorem isLocallyRobust_def [Fintype m] [DecidableEq m] (ε : ℝ)
    (E : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsLocallyRobust ε E = (diamondNorm (E - LinearMap.id) ≤ ε) := rfl

/-- The identity channel is locally robust for every nonnegative tolerance `0 ≤ ε`. -/
theorem isLocallyRobust_id [Fintype m] [DecidableEq m] {ε : ℝ} (hε : 0 ≤ ε) :
    IsLocallyRobust ε (LinearMap.id : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜) := by
  rw [isLocallyRobust_def, sub_self, diamondNorm_zero]
  exact hε

/-- Multi-copy Wasserstein perturbation bound: under independent locally robust channels `E i`
mapping a density matrix `ρ` to density matrices `E i ρ`,
`quantumWassersteinOne (Matrix.piKronecker fun i ↦ E i ρ) (tensorState n ρ) ≤ n * (ε / 2)`. -/
theorem quantumWassersteinOne_piKronecker_le_of_isLocallyRobust
    [Fintype m] [DecidableEq m] {n : ℕ} {ε : ℝ}
    {E : Fin n → Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hE : ∀ i, IsLocallyRobust ε (E i))
    {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hEρ : ∀ i, (E i ρ).IsDensityMatrix) :
    quantumWassersteinOne (Matrix.piKronecker fun i ↦ E i ρ) (tensorState n ρ) ≤
      (n : ℝ) * (ε / 2) := by
  have hne : Nonempty m := hρ.nonempty
  have hbound (i : Fin n) : Matrix.schattenNorm 1 (E i ρ - ρ) ≤ ε := by
    have h1 := schattenNorm_one_sub_le_diamondNorm (E i) LinearMap.id hρ
    simp only [LinearMap.id_apply] at h1
    exact h1.trans (hE i)
  rw [tensorState_def]
  exact quantumWassersteinOne_piKronecker_le hEρ (fun _ ↦ hρ) hbound

/-- Sharp single-copy (`n = 1`) Wasserstein bound under local robustness:
`quantumWassersteinOne (tensorState 1 (E ρ)) (tensorState 1 ρ) ≤ ε / 2`. -/
theorem quantumWassersteinOne_le_half_of_isLocallyRobust
    [Fintype m] [DecidableEq m] {ε : ℝ}
    {E : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hE : IsLocallyRobust ε E)
    {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hEρ : (E ρ).IsDensityMatrix) :
    quantumWassersteinOne (tensorState 1 (E ρ)) (tensorState 1 ρ) ≤ ε / 2 := by
  have h := quantumWassersteinOne_piKronecker_le_of_isLocallyRobust
    (E := fun _ : Fin 1 ↦ E) (fun _ ↦ hE) hρ (fun _ ↦ hEρ)
  rw [← tensorState_def] at h
  simpa using h

/-- Single-copy (`n = 1`) Wasserstein tolerance bound under local robustness:
`quantumWassersteinOne (tensorState 1 (E ρ)) (tensorState 1 ρ) ≤ ε`. -/
theorem quantumWassersteinOne_le_of_isLocallyRobust
    [Fintype m] [DecidableEq m] {ε : ℝ}
    {E : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hE : IsLocallyRobust ε E)
    {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hEρ : (E ρ).IsDensityMatrix) :
    quantumWassersteinOne (tensorState 1 (E ρ)) (tensorState 1 ρ) ≤ ε := by
  have hnonneg : 0 ≤ quantumWassersteinOne (tensorState 1 (E ρ)) (tensorState 1 ρ) :=
    quantumWassersteinOne_nonneg _ _
  have hhalf := quantumWassersteinOne_le_half_of_isLocallyRobust hE hρ hEρ
  linarith

end LocalRobustness

end Papers.arxiv_2212_02314

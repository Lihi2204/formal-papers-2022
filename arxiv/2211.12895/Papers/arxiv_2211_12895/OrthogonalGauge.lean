module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2211_12895.KunduEckhausHierarchy
public import Papers.arxiv_2211_12895.Monodromy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orthogonal Gauge Transformations and Spectral Curve Invariance

Formalizes Section 4 (`\label{sec.transorm}`) of `arXiv:2211.12895v2`: linear gauge
transformations `\widetilde{T} = \mathrm{diag}(1, T)` (`\det T \neq 0`) acting by
`\widetilde{q} = T q` (`orthoTransformQ`) and `\widetilde{p} = (T^t)^{-1} p` (`orthoTransformP`),
involution preservation `q = S p^*` under `T S T^\dagger = S` (`diagMatrix2`), conjugation of
`IsLaxRecurrence`, `laxVk`, and the formal dressing series (`dressingW`, `dressingD`,
`dressingWInv`, `canonicalV0Coeff`, `canonicalH`, `canonicalG`, `canonicalF`), invariance of
`IsHierarchyEquation`, `IsKunduEckhausSolution`, and `IsManakovSolution`, stationary constant
transformation `orthoTransformC`, and monodromy spectral curve invariance, all under standard
Lean axioms.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`), Section 4
  (`\label{sec.transorm}`, lines 927–971, 996–1000, 1019–1025).
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Private Fin, matrix, and calculus helpers -/

private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl

private lemma isUnit_transpose_det {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) :
    IsUnit (Tᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hT
private lemma isUnit_transpose_inv_det {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) :
    IsUnit ((Tᵀ)⁻¹).det := by
  have h : ((Tᵀ)⁻¹).det * (Tᵀ).det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ (isUnit_transpose_det hT), Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at h; exact one_ne_zero h.symm
private lemma isUnit_conjTranspose_det {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) :
    IsUnit (Tᴴ).det := by
  rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hT)

private noncomputable def mulVec2CLM (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (A *ᵥ ·), map_add' := Matrix.mulVec_add A
      map_smul' := fun r v ↦ by simpa using Matrix.mulVec_smul A (r : ℂ) v }
private noncomputable def conjCLM {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ P * M * Q
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
private lemma mulVec_inv_mulVec {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (v : Fin 2 → ℂ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
private lemma conj_inv_conj {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsUnit P.det) (M : Matrix n n ℂ) : P⁻¹ * (P * M * P⁻¹) * P = M := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul, Matrix.mul_one]

private lemma clm_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hRL : ∀ x, R (L x) = x) (f : ℝ → E) (t : ℝ) : deriv (fun τ ↦ L (f τ)) t = L (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (L.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hLf : ¬ DifferentiableAt ℝ (fun τ ↦ L (f τ)) t := fun h ↦ hf <| by
      have h1 := R.differentiableAt.comp t h
      rwa [show (R ∘ fun τ ↦ L (f τ)) = f from funext fun τ ↦ hRL (f τ)] at h1
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hLf, map_zero]
private lemma mulVec_deriv {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (f : ℝ → Fin 2 → ℂ) (t : ℝ) : deriv (fun τ ↦ A *ᵥ f τ) t = A *ᵥ deriv f t :=
  clm_deriv (mulVec2CLM A) (mulVec2CLM A⁻¹) (mulVec_inv_mulVec hA) f t
private lemma mulVec_diff_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (f : ℝ → Fin 2 → ℂ) : Differentiable ℝ (fun τ ↦ A *ᵥ f τ) ↔ Differentiable ℝ f :=
  ⟨fun h ↦ by
    have h1 := (mulVec2CLM A⁻¹).differentiable.comp h
    rwa [show (mulVec2CLM A⁻¹ ∘ fun τ ↦ A *ᵥ f τ) = f from
      funext fun τ ↦ mulVec_inv_mulVec hA (f τ)] at h1,
   fun h ↦ (mulVec2CLM A).differentiable.comp h⟩
private lemma mulVec_contDiff_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (n : WithTop ℕ∞) (f : ℝ × ℝ → Fin 2 → ℂ) :
    ContDiff ℝ n (fun x ↦ A *ᵥ f x) ↔ ContDiff ℝ n f :=
  ⟨fun h ↦ by
    have h1 := (mulVec2CLM A⁻¹).contDiff.comp h
    rwa [show (mulVec2CLM A⁻¹ ∘ fun x ↦ A *ᵥ f x) = f from
      funext fun x ↦ mulVec_inv_mulVec hA (f x)] at h1,
   fun h ↦ (mulVec2CLM A).contDiff.comp h⟩
private lemma mulVec_dt {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (f : ℝ → ℝ → Fin 2 → ℂ) (t z : ℝ) : dt (fun τ ζ ↦ A *ᵥ f τ ζ) t z = A *ᵥ dt f t z := by
  rw [dt_def, dt_def, mulVec_deriv hA]
private lemma mulVec_dtt {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (f : ℝ → ℝ → Fin 2 → ℂ) (t z : ℝ) : dtt (fun τ ζ ↦ A *ᵥ f τ ζ) t z = A *ᵥ dtt f t z := by
  rw [dtt_def, dtt_def, show (fun τ ↦ dt (fun τ' ζ ↦ A *ᵥ f τ' ζ) τ z) = fun τ ↦ A *ᵥ dt f τ z
    from funext fun τ ↦ mulVec_dt hA f τ z, mulVec_deriv hA]
private lemma mulVec_dz {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (f : ℝ → ℝ → Fin 2 → ℂ) (t z : ℝ) : dz (fun τ ζ ↦ A *ᵥ f τ ζ) t z = A *ᵥ dz f t z := by
  rw [dz_def, dz_def, mulVec_deriv hA]
private lemma mulVec_eq_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (u v : Fin 2 → ℂ) : A *ᵥ u = A *ᵥ v ↔ u = v :=
  ⟨fun h ↦ by rw [← mulVec_inv_mulVec hA u, ← mulVec_inv_mulVec hA v, h], fun h ↦ by rw [h]⟩
private lemma mulVec_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (v : Fin 2 → ℂ) : A *ᵥ v = 0 ↔ v = 0 := by
  conv_lhs => rw [← Matrix.mulVec_zero A]
  exact mulVec_eq_iff hA v 0
private lemma conj_deriv {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsUnit P.det) (F : ℝ → Matrix n n ℂ) (t : ℝ) :
    deriv (fun τ ↦ P * F τ * P⁻¹) t = P * deriv F t * P⁻¹ :=
  clm_deriv (conjCLM P P⁻¹) (conjCLM P⁻¹ P) (conj_inv_conj hP) F t
private lemma dotProduct_mulVec_inv_transpose {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (u v : Fin 2 → ℂ) : dotProduct ((Tᵀ)⁻¹ *ᵥ u) (T *ᵥ v) = dotProduct u v := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT), Matrix.vecMul_one]
private lemma map_star_transpose_inv (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Tᵀ)⁻¹).map star = (Tᴴ)⁻¹ := by
  ext i j
  have h1 := congr_fun (congr_fun (Matrix.conjTranspose_nonsing_inv (Tᵀ)) j) i
  have h2 := congr_fun (congr_fun (Matrix.transpose_nonsing_inv (Tᴴ)) j) i
  rw [show (Tᵀ)ᴴ = (Tᴴ)ᵀ from by ext a b; rfl] at h1
  simpa [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply] using
    h1.trans h2.symm

/-! ### Lifted 3 × 3 gauge matrix `liftMatrix3` -/

/-- Block-diagonal $3 \times 3$ gauge matrix `\widetilde{T} = \mathrm{diag}(1, T)`. -/
def liftMatrix3 (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ T i' j') j) i
theorem liftMatrix3_def (T : Matrix (Fin 2) (Fin 2) ℂ) :
    liftMatrix3 T = Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ T i' j') j) i := by rfl
@[simp, grind =]
theorem liftMatrix3_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
    liftMatrix3 T i j = Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ T i' j') j) i := by rfl
/-- Lifting the $2 \times 2$ identity yields the $3 \times 3$ identity. -/
@[simp] theorem liftMatrix3_one : liftMatrix3 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fin3_cases_one, fin3_cases_two]
/-- Multiplicativity `\widetilde{A B} = \widetilde{A} \widetilde{B}`. -/
@[simp] theorem liftMatrix3_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    liftMatrix3 (A * B) = liftMatrix3 A * liftMatrix3 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liftMatrix3_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, fin3_cases_one, fin3_cases_two]
/-- Commutation `\widetilde{T} J = J \widetilde{T}` with `J = \mathrm{diag}(2/3, -1/3, -1/3)`. -/
theorem liftMatrix3_comm_matrixJ (T : Matrix (Fin 2) (Fin 2) ℂ) :
    liftMatrix3 T * matrixJ = matrixJ * liftMatrix3 T := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, liftMatrix3_apply, matrixJ_apply, fin3_cases_one, fin3_cases_two] <;>
    ring
/-- Determinant preservation `\det(\widetilde{T}) = \det(T)`. -/
@[simp] theorem det_liftMatrix3 (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftMatrix3 T).det = T.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [liftMatrix3_apply, fin3_cases_one, fin3_cases_two]
/-- Right inverse `\widetilde{T} \widetilde{T^{-1}} = I` when `\det T \neq 0`. -/
theorem liftMatrix3_mul_inv {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) :
    liftMatrix3 T * liftMatrix3 T⁻¹ = 1 := by
  rw [← liftMatrix3_mul, Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT), liftMatrix3_one]
/-- Left inverse `\widetilde{T^{-1}} \widetilde{T} = I` when `\det T \neq 0`. -/
theorem liftMatrix3_inv_mul {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) :
    liftMatrix3 T⁻¹ * liftMatrix3 T = 1 := by
  rw [← liftMatrix3_mul, Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT), liftMatrix3_one]
/-- Inversion commutes with lifting when `\det T \neq 0`. -/
theorem inv_liftMatrix3 {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) :
    (liftMatrix3 T)⁻¹ = liftMatrix3 T⁻¹ := Matrix.inv_eq_right_inv (liftMatrix3_mul_inv hT)

/-! ### Transformed potentials and Lax equivalence -/

/-- Gauge-transformed vector potential `\widetilde{p} = (T^t)^{-1} p`. -/
noncomputable def orthoTransformP (T : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (Tᵀ)⁻¹ *ᵥ p
/-- Gauge-transformed vector potential `\widetilde{q} = T q`. -/
def orthoTransformQ (T : Matrix (Fin 2) (Fin 2) ℂ) (q : Fin 2 → ℂ) : Fin 2 → ℂ := T *ᵥ q
theorem orthoTransformP_def (T : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    orthoTransformP T p = (Tᵀ)⁻¹ *ᵥ p := by rfl
@[simp, grind =]
theorem orthoTransformP_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℂ) (i : Fin 2) :
    orthoTransformP T p i = ((Tᵀ)⁻¹ *ᵥ p) i := by rfl
theorem orthoTransformQ_def (T : Matrix (Fin 2) (Fin 2) ℂ) (q : Fin 2 → ℂ) :
    orthoTransformQ T q = T *ᵥ q := by rfl
@[simp, grind =]
theorem orthoTransformQ_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (q : Fin 2 → ℂ) (i : Fin 2) :
    orthoTransformQ T q i = (T *ᵥ q) i := by rfl

/-- Bilinear pairing invariance `\widetilde{p}^t \widetilde{q} = p^t q` when `\det T \neq 0`. -/
theorem dotProduct_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : Fin 2 → ℂ) : dotProduct (orthoTransformP T p) (orthoTransformQ T q) = dotProduct p q :=
  dotProduct_mulVec_inv_transpose hT p q

/-- Characterization `\widetilde{Q} \widetilde{T} = \widetilde{T} Q` iff
`\widetilde{p} = (T^t)^{-1} p` and `\widetilde{q} = T q` (`\det T \neq 0`). -/
theorem liftMatrix3_mul_matrixQ_iff {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q p' q' : Fin 2 → ℂ) :
    matrixQ p' q' * liftMatrix3 T = liftMatrix3 T * matrixQ p q ↔
      p' = orthoTransformP T p ∧ q' = orthoTransformQ T q := by
  have hmat : matrixQ p' q' * liftMatrix3 T = liftMatrix3 T * matrixQ p q ↔
      Tᵀ *ᵥ p' = p ∧ q' = T *ᵥ q := by
    constructor
    · intro h; refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
      · have h0j := congr_fun (congr_fun h 0) (Fin.succ j)
        fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
          liftMatrix3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, fin3_cases_one,
          fin3_cases_two] at h0j ⊢; linear_combination h0j)
      · have hi0 := congr_fun (congr_fun h (Fin.succ i)) 0
        fin_cases i <;> (simp [Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
          liftMatrix3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, fin3_cases_one,
          fin3_cases_two] at hi0 ⊢; linear_combination -hi0)
    · rintro ⟨rfl, rfl⟩; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply, liftMatrix3_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, fin3_cases_one, fin3_cases_two] <;> ring
  rw [hmat, orthoTransformP_def, orthoTransformQ_def]
  have hTT := isUnit_transpose_det hT
  exact and_congr
    ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTT, Matrix.one_mulVec],
     fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTT, Matrix.one_mulVec]⟩
    Iff.rfl

private lemma matrixQ_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : Fin 2 → ℂ) :
    matrixQ (orthoTransformP T p) (orthoTransformQ T q) =
      liftMatrix3 T * matrixQ p q * liftMatrix3 T⁻¹ := by
  have h := (liftMatrix3_mul_matrixQ_iff hT p q _ _).mpr ⟨rfl, rfl⟩
  rw [← Matrix.mul_one (matrixQ _ _), ← liftMatrix3_mul_inv hT, ← Matrix.mul_assoc, h]

/-- Characterization `\widetilde{U}_0 \widetilde{T} = \widetilde{T} U_0` (`\det T \neq 0`). -/
theorem liftMatrix3_mul_matrixU0_iff {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (lam : ℂ) (p q p' q' : Fin 2 → ℂ) :
    matrixU0 lam p' q' * liftMatrix3 T = liftMatrix3 T * matrixU0 lam p q ↔
      p' = orthoTransformP T p ∧ q' = orthoTransformQ T q := by
  rw [matrixU0_def, matrixU0_def, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
    liftMatrix3_comm_matrixJ, add_right_inj, liftMatrix3_mul_matrixQ_iff hT]

private lemma matrixU0_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (lam : ℂ) (p q : Fin 2 → ℂ) :
    matrixU0 lam (orthoTransformP T p) (orthoTransformQ T q) =
      liftMatrix3 T * matrixU0 lam p q * liftMatrix3 T⁻¹ := by
  have h := (liftMatrix3_mul_matrixU0_iff hT lam p q _ _).mpr ⟨rfl, rfl⟩
  rw [← Matrix.mul_one (matrixU0 lam _ _), ← liftMatrix3_mul_inv hT, ← Matrix.mul_assoc, h]

/-- Characterization `\widetilde{U} \widetilde{T} = \widetilde{T} U` (`\det T \neq 0`). -/
theorem liftMatrix3_mul_matrixU_iff {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (lam r : ℂ) (p q p' q' : Fin 2 → ℂ) :
    matrixU lam r p' q' * liftMatrix3 T = liftMatrix3 T * matrixU lam r p q ↔
      p' = orthoTransformP T p ∧ q' = orthoTransformQ T q := by
  rw [matrixU_def, matrixU_def, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
    liftMatrix3_comm_matrixJ, add_left_inj, liftMatrix3_mul_matrixU0_iff hT]

/-- Gauge equivalence of Lax eigenfunctions `\widetilde{\Psi} = \widetilde{T} \Psi` for
`i \Psi_t + U \Psi = 0` when `\det T \neq 0`. -/
theorem lax_eigenfunction_ortho_gauge {κ : Type*} [Finite κ]
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) (lam : ℂ) (r : ℝ → ℂ)
    (p q : ℝ → Fin 2 → ℂ) {Ψ : ℝ → Matrix (Fin 3) κ ℂ} {t : ℝ}
    (hΨ_diff : DifferentiableAt ℝ Ψ t)
    (hΨ_eq : Complex.I • deriv Ψ t + matrixU lam (r t) (p t) (q t) * Ψ t = 0) :
    Complex.I • deriv (fun τ ↦ liftMatrix3 T * Ψ τ) t +
      matrixU lam (r t) (orthoTransformP T (p t)) (orthoTransformQ T (q t)) *
        (liftMatrix3 T * Ψ t) = 0 := by
  have := Fintype.ofFinite κ
  let mulL : Matrix (Fin 3) κ ℂ →L[ℝ] Matrix (Fin 3) κ ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A : Matrix (Fin 3) κ ℂ ↦ liftMatrix3 T * A
      map_add' := Matrix.mul_add (liftMatrix3 T)
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply]; exact Matrix.mul_smul (liftMatrix3 T) c A }
  have hd : deriv (fun τ ↦ liftMatrix3 T * Ψ τ) t = liftMatrix3 T * deriv Ψ t :=
    (mulL.hasFDerivAt.comp_hasDerivAt t hΨ_diff.hasDerivAt).deriv
  have hU : matrixU lam (r t) (orthoTransformP T (p t)) (orthoTransformQ T (q t)) *
      liftMatrix3 T = liftMatrix3 T * matrixU lam (r t) (p t) (q t) :=
    (liftMatrix3_mul_matrixU_iff hT lam (r t) (p t) (q t) _ _).mpr ⟨rfl, rfl⟩
  rw [hd, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_add,
    hΨ_eq, Matrix.mul_zero]

/-! ### Involution preservation (`T S T^\dagger = S`) -/

/-- Diagonal involution matrix `S = \mathrm{diag}(\sigma_1, \sigma_2)` with real entries. -/
def diagMatrix2 (σ₁ σ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (σ₁ : ℂ) (fun _ ↦ 0) j) (fun _ ↦ Fin.cases 0 (fun _ ↦ (σ₂ : ℂ)) j) i
theorem diagMatrix2_def (σ₁ σ₂ : ℝ) :
    diagMatrix2 σ₁ σ₂ = Matrix.of fun i j ↦ Fin.cases (Fin.cases (σ₁ : ℂ) (fun _ ↦ 0) j)
      (fun _ ↦ Fin.cases 0 (fun _ ↦ (σ₂ : ℂ)) j) i := by rfl
@[simp, grind =]
theorem diagMatrix2_apply (σ₁ σ₂ : ℝ) (i j : Fin 2) :
    diagMatrix2 σ₁ σ₂ i j = Fin.cases (Fin.cases (σ₁ : ℂ) (fun _ ↦ 0) j)
      (fun _ ↦ Fin.cases 0 (fun _ ↦ (σ₂ : ℂ)) j) i := by rfl
private lemma diagMatrix2_mulVec (σ₁ σ₂ : ℝ) (v : Fin 2 → ℂ) :
    diagMatrix2 σ₁ σ₂ *ᵥ v = ![(σ₁ : ℂ) * v 0, (σ₂ : ℂ) * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fin2_cases_one]
private lemma diag_reduction_vec_iff (σ₁ σ₂ : ℝ) (u v : Fin 2 → ℂ) :
    (v 0 = (σ₁ : ℂ) * star (u 0) ∧ v 1 = (σ₂ : ℂ) * star (u 1)) ↔
      v = diagMatrix2 σ₁ σ₂ *ᵥ star u := by
  rw [diagMatrix2_mulVec]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1],
    fun h ↦ ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩⟩
private lemma star_orthoTransformP {T : Matrix (Fin 2) (Fin 2) ℂ} (p : Fin 2 → ℂ) :
    star (orthoTransformP T p) = (Tᴴ)⁻¹ *ᵥ star p := by
  rw [orthoTransformP_def, ← map_star_transpose_inv T]
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_mul']
private lemma orthoTransform_diag_mul_iff (σ₁ σ₂ : ℝ) {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.det ≠ 0) :
    T * diagMatrix2 σ₁ σ₂ = diagMatrix2 σ₁ σ₂ * (Tᴴ)⁻¹ ↔
      T * diagMatrix2 σ₁ σ₂ * Tᴴ = diagMatrix2 σ₁ σ₂ :=
  let hTH := isUnit_conjTranspose_det hT
  ⟨fun h ↦ by rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTH, Matrix.mul_one],
   fun h ↦ by
     conv_rhs => rw [← h]
     rw [Matrix.mul_assoc _ Tᴴ, Matrix.mul_nonsing_inv _ hTH, Matrix.mul_one]⟩

/-- Inverse invariance: `\det T \neq 0` and `T S T^\dagger = S` imply
`T^{-1} S (T^{-1})^\dagger = S`. -/
theorem diagMatrix2_orthoTransform_inv {σ₁ σ₂ : ℝ} {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.det ≠ 0) (hTS : T * diagMatrix2 σ₁ σ₂ * Tᴴ = diagMatrix2 σ₁ σ₂) :
    T⁻¹ * diagMatrix2 σ₁ σ₂ * (T⁻¹)ᴴ = diagMatrix2 σ₁ σ₂ := by
  rw [Matrix.conjTranspose_nonsing_inv]
  calc T⁻¹ * diagMatrix2 σ₁ σ₂ * (Tᴴ)⁻¹
      = T⁻¹ * (T * diagMatrix2 σ₁ σ₂ * Tᴴ) * (Tᴴ)⁻¹ := by rw [hTS]
    _ = (T⁻¹ * T) * diagMatrix2 σ₁ σ₂ * (Tᴴ * (Tᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = diagMatrix2 σ₁ σ₂ := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT),
          Matrix.mul_nonsing_inv _ (isUnit_conjTranspose_det hT), Matrix.one_mul, Matrix.mul_one]

/-- Equivalence of `IsDiagonalReduction` under the gauge transformation when `\det T \neq 0` and
`T S T^\dagger = S`. -/
theorem isDiagonalReduction_orthoTransform_iff {σ₁ σ₂ : ℝ} {T : Matrix (Fin 2) (Fin 2) ℂ}
    {p q : ℝ → ℝ → Fin 2 → ℂ} (hT : T.det ≠ 0)
    (hTS : T * diagMatrix2 σ₁ σ₂ * Tᴴ = diagMatrix2 σ₁ σ₂) :
    IsDiagonalReduction σ₁ σ₂ (fun t z ↦ orthoTransformP T (p t z))
      (fun t z ↦ orthoTransformQ T (q t z)) ↔ IsDiagonalReduction σ₁ σ₂ p q := by
  have hTSS := (orthoTransform_diag_mul_iff σ₁ σ₂ hT).mpr hTS
  rw [isDiagonalReduction_def, isDiagonalReduction_def]
  refine forall₂_congr fun t z ↦ ?_
  rw [diag_reduction_vec_iff, diag_reduction_vec_iff, orthoTransformQ_def, star_orthoTransformP,
    Matrix.mulVec_mulVec, ← hTSS, ← Matrix.mulVec_mulVec]
  exact mulVec_eq_iff (isUnit_iff_ne_zero.mpr hT) _ _

/-- Preservation of `IsDiagonalReduction` under `\det T \neq 0` and `T S T^\dagger = S`. -/
theorem isDiagonalReduction_orthoTransform {σ₁ σ₂ : ℝ} {T : Matrix (Fin 2) (Fin 2) ℂ}
    {p q : ℝ → ℝ → Fin 2 → ℂ} (hT : T.det ≠ 0)
    (hTS : T * diagMatrix2 σ₁ σ₂ * Tᴴ = diagMatrix2 σ₁ σ₂)
    (hred : IsDiagonalReduction σ₁ σ₂ p q) :
    IsDiagonalReduction σ₁ σ₂ (fun t z ↦ orthoTransformP T (p t z))
      (fun t z ↦ orthoTransformQ T (q t z)) :=
  (isDiagonalReduction_orthoTransform_iff hT hTS).mpr hred

/-- Pointwise characterization: an invertible gauge `T` preserves `q = S p^*` for all `(p, q)`
iff `T S T^\dagger = S`. -/
theorem orthoTransform_preserves_diagonal_iff (σ₁ σ₂ : ℝ) {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.det ≠ 0) :
    (∀ p q : Fin 2 → ℂ,
      (q 0 = (σ₁ : ℂ) * star (p 0) ∧ q 1 = (σ₂ : ℂ) * star (p 1)) →
      (orthoTransformQ T q 0 = (σ₁ : ℂ) * star (orthoTransformP T p 0) ∧
        orthoTransformQ T q 1 = (σ₂ : ℂ) * star (orthoTransformP T p 1))) ↔
      T * diagMatrix2 σ₁ σ₂ * Tᴴ = diagMatrix2 σ₁ σ₂ := by
  rw [← orthoTransform_diag_mul_iff σ₁ σ₂ hT]
  constructor
  · intro h; ext i j
    have hv : ∀ v : Fin 2 → ℂ,
        (T * diagMatrix2 σ₁ σ₂) *ᵥ v = (diagMatrix2 σ₁ σ₂ * (Tᴴ)⁻¹) *ᵥ v := fun v ↦ by
      have hred := (diag_reduction_vec_iff σ₁ σ₂ _ _).mp <|
        h (star v) (diagMatrix2 σ₁ σ₂ *ᵥ v) ((diag_reduction_vec_iff σ₁ σ₂ _ _).mpr (by simp))
      rwa [orthoTransformQ_def, star_orthoTransformP, star_star, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec] at hred
    simpa [Matrix.mulVec_single, MulOpposite.op_one, one_smul] using
      congr_fun (hv (Pi.single j 1)) i
  · intro hTS p q hpq
    refine (diag_reduction_vec_iff σ₁ σ₂ _ _).mpr ?_
    rw [orthoTransformQ_def, (diag_reduction_vec_iff σ₁ σ₂ _ _).mp hpq, star_orthoTransformP,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTS]

/-! ### Lax recurrence and block transformation -/

/-- Trace invariance `\mathrm{Tr}(T F T^{-1}) = \mathrm{Tr}(F)` when `\det T \neq 0`. -/
theorem trace_orthoTransformF (T F : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.det ≠ 0) :
    Matrix.trace (T * F * T⁻¹) = Matrix.trace F := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT), Matrix.one_mul]

/-- Conjugation of `blockV0` by `\widetilde{T}`. -/
theorem blockV0_orthoTransform (T : Matrix (Fin 2) (Fin 2) ℂ)
    (Ff : ℂ) (H G : Fin 2 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ) :
    blockV0 Ff (orthoTransformP T H) (orthoTransformQ T G) (T * F * T⁻¹) =
      liftMatrix3 T * blockV0 Ff H G F * liftMatrix3 T⁻¹ := by
  have hTT_inv : (Tᵀ)⁻¹ = (T⁻¹)ᵀ := (Matrix.transpose_nonsing_inv T).symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockV0_apply, orthoTransformP_apply, orthoTransformQ_apply, Matrix.mul_apply,
      liftMatrix3_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hTT_inv, Matrix.transpose_apply, fin3_cases_one, fin3_cases_two] <;> ring

/-- Conjugation of the inductive Lax polynomials `V_k(\lambda, t)` by `\widetilde{T}` when
`\det T \neq 0`. -/
theorem laxVk_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (lam : ℂ) (t : ℝ) :
    laxVk (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ))
        (fun m τ ↦ orthoTransformP T (H m τ)) (fun m τ ↦ orthoTransformQ T (G m τ))
        (fun m τ ↦ T * F m τ * T⁻¹) k lam t =
      liftMatrix3 T * laxVk p q H G F k lam t * liftMatrix3 T⁻¹ := by
  induction k with
  | zero => rw [laxVk_zero, laxVk_zero, matrixU0_orthoTransform hT]
  | succ k ih =>
    rw [laxVk_succ, laxVk_succ, ih, trace_orthoTransformF T (F (k + 1) t) hT,
      blockV0_orthoTransform, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.add_mul,
      ← Matrix.mul_add]

private lemma vecMulVec_orthoTransform (T : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    T * Matrix.vecMulVec u v * T⁻¹ =
      Matrix.vecMulVec (orthoTransformQ T u) (orthoTransformP T v) := by
  have hTT_inv : (Tᵀ)⁻¹ = (T⁻¹)ᵀ := (Matrix.transpose_nonsing_inv T).symm
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, orthoTransformQ_apply,
    orthoTransformP_apply, Matrix.mulVec, dotProduct, hTT_inv, Matrix.transpose_apply]; ring

/-- Preservation of `IsLaxRecurrence` when `\det T \neq 0`. -/
theorem isLaxRecurrence_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ} {H G : ℕ → ℝ → Fin 2 → ℂ}
    {F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hrec : IsLaxRecurrence p q r H G F) :
    IsLaxRecurrence (fun t ↦ orthoTransformP T (p t)) (fun t ↦ orthoTransformQ T (q t)) r
      (fun k t ↦ orthoTransformP T (H k t)) (fun k t ↦ orthoTransformQ T (G k t))
      (fun k t ↦ T * F k t * T⁻¹) :=
  let hTT := isUnit_transpose_det hT
  let hTP := isUnit_transpose_inv_det hT
  let hTQ := isUnit_iff_ne_zero.mpr hT
  { diff_p := (mulVec_diff_iff hTP p).mpr hrec.diff_p
    diff_q := (mulVec_diff_iff hTQ q).mpr hrec.diff_q
    diff_H := fun k hk ↦ (mulVec_diff_iff hTP (H k)).mpr (hrec.diff_H k hk)
    diff_G := fun k hk ↦ (mulVec_diff_iff hTQ (G k)).mpr (hrec.diff_G k hk)
    diff_F := fun k hk ↦ (conjCLM T T⁻¹).differentiable.comp (hrec.diff_F k hk)
    h_one := fun t ↦ by simp only [orthoTransformP_def]; rw [mulVec_deriv hTP, hrec.h_one t,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    g_one := fun t ↦ by simp only [orthoTransformQ_def]; rw [mulVec_deriv hTQ, hrec.g_one t,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    f_one := fun t ↦ by rw [hrec.f_one t, vecMulVec_orthoTransform]
    f_deriv := fun k hk t ↦ by rw [conj_deriv hTQ, ← Matrix.smul_mul, ← Matrix.mul_smul,
      hrec.f_deriv k hk t, Matrix.mul_add, Matrix.add_mul, vecMulVec_orthoTransform,
      vecMulVec_orthoTransform]
    h_succ := fun k hk t ↦ by
      simp only [orthoTransformP_def]
      rw [mulVec_deriv hTP, hrec.h_succ k hk t, trace_orthoTransformF T _ hT, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv]
      simp only [Matrix.mul_assoc, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
      rw [Matrix.mul_nonsing_inv _ hTT, Matrix.mul_one]
    g_succ := fun k hk t ↦ by
      simp only [orthoTransformQ_def]
      rw [mulVec_deriv hTQ, hrec.g_succ k hk t, trace_orthoTransformF T _ hT, Matrix.mulVec_sub,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (T * F k t),
        Matrix.nonsing_inv_mul _ hTQ, Matrix.mul_one, mul_smul_comm, smul_mul_assoc,
        Matrix.one_mul, Matrix.mul_one] }

/-! ### Canonical formal dressing series transformation -/

private lemma projDiag_liftMatrix3_conj (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    projDiag (liftMatrix3 A * M * liftMatrix3 B) = liftMatrix3 A * projDiag M * liftMatrix3 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projDiag_apply, Matrix.mul_apply,
    liftMatrix3_apply, Fin.sum_univ_three, fin3_cases_one, fin3_cases_two]
private lemma invAdJOff_liftMatrix3_conj (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    invAdJOff (liftMatrix3 A * M * liftMatrix3 B) =
      liftMatrix3 A * invAdJOff M * liftMatrix3 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invAdJOff_apply, Matrix.mul_apply,
    liftMatrix3_apply, Fin.sum_univ_three, fin3_cases_one, fin3_cases_two] <;> ring
private lemma conjLift3_mul_conj {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (liftMatrix3 T * A * liftMatrix3 T⁻¹) * (liftMatrix3 T * B * liftMatrix3 T⁻¹) =
      liftMatrix3 T * (A * B) * liftMatrix3 T⁻¹ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftMatrix3 T⁻¹) (liftMatrix3 T), liftMatrix3_inv_mul hT, Matrix.one_mul]
private lemma conjLift3_of_comm {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0) (c : ℂ) :
    c • matrixJ = liftMatrix3 T * (c • matrixJ) * liftMatrix3 T⁻¹ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, liftMatrix3_comm_matrixJ,
    Matrix.mul_assoc matrixJ, liftMatrix3_mul_inv hT, Matrix.mul_one]

/-- Conjugation of the recursive formal dressing coefficients `W_m(t)` by `\widetilde{T}` when
`\det T \neq 0`. -/
theorem dressingW_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) :
    ∀ (m : ℕ) (t : ℝ),
      dressingW (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r m t =
        liftMatrix3 T * dressingW p q r m t * liftMatrix3 T⁻¹ := by
  set p' : ℝ → Fin 2 → ℂ := fun τ ↦ orthoTransformP T (p τ)
  set q' : ℝ → Fin 2 → ℂ := fun τ ↦ orthoTransformQ T (q τ)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t; cases m with
    | zero => rw [dressingW_zero, dressingW_zero, Matrix.mul_one, liftMatrix3_mul_inv hT]
    | succ k =>
      have hTL : IsUnit (liftMatrix3 T).det := by
        rw [det_liftMatrix3]; exact isUnit_iff_ne_zero.mpr hT
      have hderiv : deriv (dressingW p' q' r k) t =
          liftMatrix3 T * deriv (dressingW p q r k) t * liftMatrix3 T⁻¹ := by
        have heq : dressingW p' q' r k =
            fun τ ↦ liftMatrix3 T * dressingW p q r k τ * (liftMatrix3 T)⁻¹ :=
          funext fun τ ↦ by rw [ih k (Nat.lt_succ_self k) τ, inv_liftMatrix3 hT]
        rw [heq, conj_deriv hTL, inv_liftMatrix3 hT]
      have h4 : ∑ j : Fin k, dressingW p' q' r j.1 t *
            projDiag (matrixQ (p' t) (q' t) * dressingW p' q' r (k - j.1) t) =
          liftMatrix3 T * (∑ j : Fin k, dressingW p q r j.1 t *
            projDiag (matrixQ (p t) (q t) * dressingW p q r (k - j.1) t)) *
              liftMatrix3 T⁻¹ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ih j.1 (Nat.lt_succ_of_lt j.2) t, ih (k - j.1) (Nat.lt_succ_of_le (Nat.sub_le k j.1)) t,
          matrixQ_orthoTransform hT, conjLift3_mul_conj hT, projDiag_liftMatrix3_conj,
          conjLift3_mul_conj hT]
      rw [dressingW_succ, dressingW_succ, hderiv, ← smul_mul_assoc, ← mul_smul_comm,
        ih k (Nat.lt_succ_self k) t, h4]
      conv_lhs =>
        rw [matrixQ_orthoTransform hT, conjLift3_of_comm hT (r t), ← Matrix.add_mul,
          ← Matrix.mul_add, conjLift3_mul_conj hT, conjLift3_mul_conj hT]
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add,
        ← Matrix.sub_mul, ← Matrix.mul_sub, invAdJOff_liftMatrix3_conj]

/-- Conjugation of `D_m(t)` by `\widetilde{T}` when `\det T \neq 0`. -/
theorem dressingD_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    dressingD (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r m t =
      liftMatrix3 T * dressingD p q r m t * liftMatrix3 T⁻¹ := by
  cases m with
  | zero => rw [dressingD_zero, dressingD_zero]; exact conjLift3_of_comm hT (r t)
  | succ k =>
    rw [dressingD_succ, dressingD_succ, matrixQ_orthoTransform hT, dressingW_orthoTransform hT,
      conjLift3_mul_conj hT, projDiag_liftMatrix3_conj]

/-- Conjugation of `W^{-1}_m(t)` by `\widetilde{T}` when `\det T \neq 0`. -/
theorem dressingWInv_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) :
    ∀ (m : ℕ) (t : ℝ),
      dressingWInv (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r m t =
        liftMatrix3 T * dressingWInv p q r m t * liftMatrix3 T⁻¹ := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t; cases m with
    | zero => rw [dressingWInv_zero, dressingWInv_zero, Matrix.mul_one, liftMatrix3_mul_inv hT]
    | succ k =>
      rw [dressingWInv_succ, dressingWInv_succ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum,
        Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dressingW_orthoTransform hT, ih (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j)) t,
        conjLift3_mul_conj hT]

/-- Conjugation of the Laurent coefficients `C_m(t)` by `\widetilde{T}` when `\det T \neq 0`. -/
theorem canonicalV0Coeff_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    canonicalV0Coeff (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r m t =
      liftMatrix3 T * canonicalV0Coeff p q r m t * liftMatrix3 T⁻¹ := by
  rw [canonicalV0Coeff_def, canonicalV0Coeff_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hJ : -matrixJ = liftMatrix3 T * (-matrixJ) * liftMatrix3 T⁻¹ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, liftMatrix3_comm_matrixJ, Matrix.mul_assoc matrixJ,
      liftMatrix3_mul_inv hT, Matrix.mul_one]
  rw [dressingW_orthoTransform hT, dressingWInv_orthoTransform hT]
  conv_lhs => rw [hJ]
  rw [conjLift3_mul_conj hT, conjLift3_mul_conj hT]

/-- Transformation `\widetilde{\mathbf{H}}_k = (T^t)^{-1} \mathbf{H}_k` (`\det T \neq 0`). -/
theorem canonicalH_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalH (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r k t =
      orthoTransformP T (canonicalH p q r k t) := by
  cases k with
  | zero => simp [canonicalH_def, orthoTransformP_def]
  | succ k =>
    have hV0 := canonicalV0Coeff_orthoTransform hT p q r (k + 2) t
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (Nat.succ_pos k) t, ← blockV0_orthoTransform] at hV0
    ext j; rw [canonicalH_apply _ _ _ (Nat.succ_pos k) t j]
    simpa [blockV0_apply] using congr_fun (congr_fun hV0 0) (Fin.succ j)

/-- Transformation `\widetilde{\mathbf{G}}_k = T \mathbf{G}_k` (`\det T \neq 0`). -/
theorem canonicalG_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalG (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r k t =
      orthoTransformQ T (canonicalG p q r k t) := by
  cases k with
  | zero => simp [canonicalG_def, orthoTransformQ_def]
  | succ k =>
    have hV0 := canonicalV0Coeff_orthoTransform hT p q r (k + 2) t
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (Nat.succ_pos k) t, ← blockV0_orthoTransform] at hV0
    ext i; rw [canonicalG_apply _ _ _ (Nat.succ_pos k) t i]
    simpa [blockV0_apply, fin3_cases_one, fin3_cases_two] using
      congr_fun (congr_fun hV0 (Fin.succ i)) 0

/-- Conjugation `\widetilde{F}_k = T F_k T^{-1}` (`\det T \neq 0`). -/
theorem canonicalF_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalF (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ)) r k t =
      T * canonicalF p q r k t * T⁻¹ := by
  cases k with
  | zero => simp [canonicalF_def]
  | succ k =>
    have hV0 := canonicalV0Coeff_orthoTransform hT p q r (k + 2) t
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (Nat.succ_pos k) t, ← blockV0_orthoTransform] at hV0
    ext i j; rw [canonicalF_apply _ _ _ (Nat.succ_pos k) t i j]
    simpa [blockV0_apply, fin3_cases_one, fin3_cases_two] using
      congr_fun (congr_fun hV0 (Fin.succ i)) (Fin.succ j)

/-- Trace invariance `\mathrm{Tr}(\widetilde{F}_k) = \mathrm{Tr}(F_k)` (`\det T \neq 0`). -/
theorem trace_canonicalF_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    Matrix.trace (canonicalF (fun τ ↦ orthoTransformP T (p τ))
        (fun τ ↦ orthoTransformQ T (q τ)) r k t) =
      Matrix.trace (canonicalF p q r k t) := by
  rw [canonicalF_orthoTransform hT, trace_orthoTransformF T _ hT]

/-! ### Hierarchy, Kundu–Eckhaus, Manakov, stationary, and monodromy invariance -/

/-- Gauge invariance of `IsHierarchyEquation` when `\det T \neq 0`. -/
theorem isHierarchyEquation_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → ℝ → Fin 2 → ℂ) (r rk : ℝ → ℝ → ℂ)
    (H G : ℝ → ℕ → ℝ → Fin 2 → ℂ) (k : ℕ) :
    IsHierarchyEquation (fun t z ↦ orthoTransformP T (p t z))
      (fun t z ↦ orthoTransformQ T (q t z)) r rk
      (fun z m t ↦ orthoTransformP T (H z m t))
      (fun z m t ↦ orthoTransformQ T (G z m t)) k ↔
      IsHierarchyEquation p q r rk H G k := by
  have hTP := isUnit_transpose_inv_det hT
  have hTQ := isUnit_iff_ne_zero.mpr hT
  rw [isHierarchyEquation_def, isHierarchyEquation_def]
  simp only [orthoTransformP_def, orthoTransformQ_def]
  refine and_congr
    (forall_congr' fun z ↦ and_congr (mulVec_diff_iff hTP _) (mulVec_diff_iff hTQ _))
    (and_congr (forall_congr' fun t ↦ and_congr (mulVec_diff_iff hTP _) (mulVec_diff_iff hTQ _))
      (and_congr Iff.rfl (and_congr Iff.rfl
        (forall₂_congr fun t z ↦ and_congr ?_ (and_congr ?_ Iff.rfl)))))
  · rw [mulVec_dz hTP, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    exact mulVec_eq_iff hTP _ _
  · rw [mulVec_dz hTQ, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    exact mulVec_eq_iff hTQ _ _

/-- Gauge invariance of the vector Kundu–Eckhaus equation when `\det T \neq 0`. -/
theorem isKunduEckhausSolution_orthoTransform (α : ℂ) {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.det ≠ 0) (p q : ℝ → ℝ → Fin 2 → ℂ) :
    IsKunduEckhausSolution α (fun t z ↦ orthoTransformP T (p t z))
      (fun t z ↦ orthoTransformQ T (q t z)) ↔ IsKunduEckhausSolution α p q := by
  have hTP := isUnit_transpose_inv_det hT
  have hTQ := isUnit_iff_ne_zero.mpr hT
  rw [isKunduEckhausSolution_def, isKunduEckhausSolution_def]
  have hp_un : Function.uncurry (fun t z ↦ orthoTransformP T (p t z)) =
      fun x ↦ (Tᵀ)⁻¹ *ᵥ Function.uncurry p x := rfl
  have hq_un : Function.uncurry (fun t z ↦ orthoTransformQ T (q t z)) =
      fun x ↦ T *ᵥ Function.uncurry q x := rfl
  rw [hp_un, hq_un, mulVec_contDiff_iff hTP, mulVec_contDiff_iff hTQ]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun t z ↦ ?_))
  dsimp only; simp only [orthoTransformP_def, orthoTransformQ_def]
  rw [mulVec_dt hTP, mulVec_dtt hTP, mulVec_dz hTP, mulVec_dt hTQ, mulVec_dtt hTQ, mulVec_dz hTQ,
    dotProduct_mulVec_inv_transpose hT, dotProduct_mulVec_inv_transpose hT,
    dotProduct_mulVec_inv_transpose hT]
  refine and_congr ?_ ?_
  · rw [← Matrix.mulVec_smul, ← Matrix.mulVec_neg, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add]; exact mulVec_eq_iff hTP _ _
  · rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_smul,
      ← Matrix.mulVec_sub]; exact mulVec_eq_iff hTQ _ _

/-- Gauge invariance of the Manakov system when `\det T \neq 0`. -/
theorem isManakovSolution_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → ℝ → Fin 2 → ℂ) :
    IsManakovSolution (fun t z ↦ orthoTransformP T (p t z))
      (fun t z ↦ orthoTransformQ T (q t z)) ↔ IsManakovSolution p q := by
  rw [isManakovSolution_def, isManakovSolution_def]
  exact isKunduEckhausSolution_orthoTransform 0 hT p q

/-- Transformed stationary constants `\widetilde{c}_k` corresponding to
`\widetilde{C}_n = T C_n T^{-1}`. -/
noncomputable def orthoTransformC (n : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  let A := T * matrixCn n c * T⁻¹
  if k = n + 1 then (2 * A 0 0 - A 1 1) / 3
  else if k = n + 2 then (2 * A 1 1 - A 0 0) / 3
  else if k = n + 3 then A 0 1 else if k = n + 4 then A 1 0 else c k
theorem orthoTransformC_def (n : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ) :
    orthoTransformC n T c = fun k ↦ let A := T * matrixCn n c * T⁻¹
      if k = n + 1 then (2 * A 0 0 - A 1 1) / 3
      else if k = n + 2 then (2 * A 1 1 - A 0 0) / 3
      else if k = n + 3 then A 0 1 else if k = n + 4 then A 1 0 else c k := by rfl
@[simp, grind =]
theorem orthoTransformC_apply (n : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ) (k : ℕ) :
    orthoTransformC n T c k = let A := T * matrixCn n c * T⁻¹
      if k = n + 1 then (2 * A 0 0 - A 1 1) / 3
      else if k = n + 2 then (2 * A 1 1 - A 0 0) / 3
      else if k = n + 3 then A 0 1 else if k = n + 4 then A 1 0 else c k := by rfl
private lemma orthoTransformC_le {n : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ)
    {k : ℕ} (hk : k ≤ n) : orthoTransformC n T c k = c k := by
  simp only [orthoTransformC_apply]; split_ifs <;> first | omega | rfl

/-- Conjugation formula `\widetilde{C}_n = T C_n T^{-1}` for the stationary matrix. -/
theorem matrixCn_orthoTransform (n : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ → ℂ) :
    matrixCn n (orthoTransformC n T c) = T * matrixCn n c * T⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrixCn_apply, orthoTransformC_apply, fin2_cases_one] <;> ring

private lemma matrixJn_eq_blockV0 (n : ℕ) (c : ℕ → ℂ) :
    matrixJn n c = blockV0 (c (n + 1) + c (n + 2)) 0 0
      (matrixCn n c - (c (n + 1) + c (n + 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixJn_apply, blockV0_apply, matrixCn_apply,
    fin3_cases_one, fin3_cases_two, fin2_cases_one] <;> ring

/-- Conjugation formula `\widetilde{J}_n = \widetilde{T} J_n \widetilde{T}^{-1}` when
`\det T \neq 0`. -/
theorem matrixJn_orthoTransform (n : ℕ) {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (c : ℕ → ℂ) :
    matrixJn n (orthoTransformC n T c) = liftMatrix3 T * matrixJn n c * liftMatrix3 T⁻¹ := by
  have htr : Matrix.trace (matrixCn n (orthoTransformC n T c)) = Matrix.trace (matrixCn n c) := by
    rw [matrixCn_orthoTransform, trace_orthoTransformF T _ hT]
  have htr_c : ∀ d : ℕ → ℂ, Matrix.trace (matrixCn n d) = 3 * (d (n + 1) + d (n + 2)) := fun d ↦ by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, matrixCn_apply, fin2_cases_one]; ring
  rw [htr_c, htr_c] at htr
  have hsum : orthoTransformC n T c (n + 1) + orthoTransformC n T c (n + 2) =
      c (n + 1) + c (n + 2) := mul_left_cancel₀ (by norm_num) htr
  have hI : (c (n + 1) + c (n + 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      T * ((c (n + 1) + c (n + 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * T⁻¹ := by
    rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)]
  rw [matrixJn_eq_blockV0, matrixJn_eq_blockV0, hsum, matrixCn_orthoTransform]
  conv_lhs => rw [hI]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← blockV0_orthoTransform]
  simp [orthoTransformP_def, orthoTransformQ_def]

/-- Gauge equivalence of `IsStationaryEquation` under `orthoTransformC` when `\det T \neq 0`. -/
theorem isStationaryEquation_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ) (n : ℕ) (c : ℕ → ℂ) :
    IsStationaryEquation (fun t ↦ orthoTransformP T (p t)) (fun t ↦ orthoTransformQ T (q t))
        (fun k t ↦ orthoTransformP T (H k t)) (fun k t ↦ orthoTransformQ T (G k t))
        n (orthoTransformC n T c) ↔ IsStationaryEquation p q H G n c := by
  have hTT := isUnit_transpose_det hT
  have hTP := isUnit_transpose_inv_det hT
  have hTQ := isUnit_iff_ne_zero.mpr hT
  rw [isStationaryEquation_def, isStationaryEquation_def]; refine forall_congr' fun t ↦ ?_
  have hsumH : ∑ k ∈ Finset.Icc 1 n,
        orthoTransformC n T c k • orthoTransformP T (H (n + 1 - k) t) =
      (Tᵀ)⁻¹ *ᵥ ∑ k ∈ Finset.Icc 1 n, c k • H (n + 1 - k) t := by
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [orthoTransformC_le T c (Finset.mem_Icc.mp hk).2, orthoTransformP_def, Matrix.mulVec_smul]
  have hsumG : ∑ k ∈ Finset.Icc 1 n,
        orthoTransformC n T c k • orthoTransformQ T (G (n + 1 - k) t) =
      T *ᵥ ∑ k ∈ Finset.Icc 1 n, c k • G (n + 1 - k) t := by
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [orthoTransformC_le T c (Finset.mem_Icc.mp hk).2, orthoTransformQ_def, Matrix.mulVec_smul]
  have hmatH : (matrixCn n (orthoTransformC n T c))ᵀ *ᵥ orthoTransformP T (p t) =
      (Tᵀ)⁻¹ *ᵥ ((matrixCn n c)ᵀ *ᵥ p t) := by
    rw [orthoTransformP_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
    rw [matrixCn_orthoTransform, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv _ hTT, Matrix.mul_one]
  have hmatG : matrixCn n (orthoTransformC n T c) *ᵥ orthoTransformQ T (q t) =
      T *ᵥ (matrixCn n c *ᵥ q t) := by
    rw [orthoTransformQ_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
    rw [matrixCn_orthoTransform, Matrix.mul_assoc (T * matrixCn n c),
      Matrix.nonsing_inv_mul _ hTQ, Matrix.mul_one]
  rw [orthoTransformP_def, orthoTransformQ_def, hsumH, hmatH, hsumG, hmatG,
    ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← Matrix.mulVec_sub,
    mulVec_eq_zero_iff hTP, mulVec_eq_zero_iff hTQ]

/-- Similarity `\widetilde{M} = \widetilde{T} M \widetilde{T}^{-1}` of the monodromy matrix when
`\det T \neq 0`. -/
theorem monodromyMatrix_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (lam : ℂ) (t : ℝ) :
    monodromyMatrix (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ))
        (fun k τ ↦ orthoTransformP T (H k τ)) (fun k τ ↦ orthoTransformQ T (G k τ))
        (fun k τ ↦ T * F k τ * T⁻¹) n (orthoTransformC n T c) lam t =
      liftMatrix3 T * monodromyMatrix p q H G F n c lam t * liftMatrix3 T⁻¹ := by
  rw [monodromyMatrix_def, monodromyMatrix_def, laxVk_orthoTransform hT,
    matrixJn_orthoTransform n hT c]
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), orthoTransformC n T c k •
        laxVk (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ))
          (fun m τ ↦ orthoTransformP T (H m τ)) (fun m τ ↦ orthoTransformQ T (G m τ))
          (fun m τ ↦ T * F m τ * T⁻¹) (n - k) lam t =
      liftMatrix3 T * (∑ k ∈ Finset.Icc 1 (n - 1), c k • laxVk p q H G F (n - k) lam t) *
        liftMatrix3 T⁻¹ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [orthoTransformC_le T c (Nat.le_trans (Finset.mem_Icc.mp hk).2 (Nat.sub_le n 1)),
      laxVk_orthoTransform hT, mul_smul_comm, smul_mul_assoc]
  rw [hsum, orthoTransformC_le T c le_rfl, matrixU0_orthoTransform hT, ← smul_mul_assoc,
    ← mul_smul_comm]
  simp only [← Matrix.add_mul, ← Matrix.mul_add]

/-- Spectral curve invariance: `\det(\mu I - \widetilde{M}) = \det(\mu I - M)` when
`\det T \neq 0`. -/
theorem charpoly_monodromyMatrix_orthoTransform {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.det ≠ 0)
    (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (lam : ℂ) (t : ℝ) :
    (monodromyMatrix (fun τ ↦ orthoTransformP T (p τ)) (fun τ ↦ orthoTransformQ T (q τ))
        (fun k τ ↦ orthoTransformP T (H k τ)) (fun k τ ↦ orthoTransformQ T (G k τ))
        (fun k τ ↦ T * F k τ * T⁻¹) n (orthoTransformC n T c) lam t).charpoly =
      (monodromyMatrix p q H G F n c lam t).charpoly := by
  rw [monodromyMatrix_orthoTransform hT, Matrix.mul_assoc (liftMatrix3 T),
    Matrix.charpoly_mul_comm, Matrix.mul_assoc (monodromyMatrix p q H G F n c lam t),
    liftMatrix3_inv_mul hT, Matrix.mul_one]

end Papers.arxiv_2211_12895

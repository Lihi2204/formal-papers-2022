module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Brand New
   K-FACs: Speeding up K-FAC with Online Decomposition Updates", arXiv:2210.08494 (v1),
   https://arxiv.org/abs/2210.08494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Matrix.Order

/-!
# Preliminaries for Brand New K-FACs

Formalizes the mathematical preliminaries of Constantin Octavian Puiu's *Brand New K-FACs:
Speeding up K-FAC with Online Decomposition Updates* (Sections 2.1, 2.2, and 3.5):

1. Supervised learning NLL objective (`eqn_optimization_problem`).
2. Empirical Fisher Information Matrix (`eqn_FIM`) and Natural Gradient Descent step.
3. K-FAC block-diagonal approximation (`KFAC_matrix_defn`) and Kronecker inverse-vectorization
   (`kfac_block_inv_mulVec_vec`).
4. Exponentially-averaged K-factors (`eqn_EA_kfac`, `eqn_the_KFAC_process`) and equivalence.
5. R-KFAC damped low-rank Woodbury inverse (`Algorithm 1`, lines 191 and 193).
6. Spectrum continuation identity and Loewner / eigenspace properties (Section 3.5).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_08494

open Matrix
open scoped Kronecker

/-! ### 1. Supervised Learning NLL Objective -/

/-- Empirical negative log-likelihood objective over `dataset : Fin N → X × Y`. -/
noncomputable def supervisedNLL {Θ X Y : Type*} {N : ℕ} (dataset : Fin N → X × Y)
    (predProb : Θ → X → Y → ℝ) (θ : Θ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (predProb θ (dataset i).1 (dataset i).2)

/-- Unfolding lemma for `supervisedNLL`. -/
theorem supervisedNLL_def {Θ X Y : Type*} {N : ℕ} (dataset : Fin N → X × Y)
    (predProb : Θ → X → Y → ℝ) (θ : Θ) :
    supervisedNLL dataset predProb θ =
      (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (predProb θ (dataset i).1 (dataset i).2) := by
  rfl

/-- Empty-dataset (`N = 0`) totalized value of `supervisedNLL`. -/
@[simp, grind =]
theorem supervisedNLL_zero {Θ X Y : Type*} (dataset : Fin 0 → X × Y)
    (predProb : Θ → X → Y → ℝ) (θ : Θ) : supervisedNLL dataset predProb θ = 0 := by
  simp [supervisedNLL_def]

/-- When all predictive probabilities lie in `(0, 1]`, `supervisedNLL` is nonnegative. -/
theorem supervisedNLL_nonneg {Θ X Y : Type*} {N : ℕ} {dataset : Fin N → X × Y}
    {predProb : Θ → X → Y → ℝ} {θ : Θ}
    (hpos : ∀ i : Fin N, 0 < predProb θ (dataset i).1 (dataset i).2)
    (hle : ∀ i : Fin N, predProb θ (dataset i).1 (dataset i).2 ≤ 1) :
    0 ≤ supervisedNLL dataset predProb θ := by
  rw [supervisedNLL_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos i).le (hle i)))

/-- On a nonempty dataset (`0 < N`) with probabilities in `(0, 1]` and one `< 1`, `supervisedNLL`
is strictly positive. -/
theorem supervisedNLL_pos {Θ X Y : Type*} {N : ℕ} (hN : 0 < N) {dataset : Fin N → X × Y}
    {predProb : Θ → X → Y → ℝ} {θ : Θ}
    (hpos : ∀ i : Fin N, 0 < predProb θ (dataset i).1 (dataset i).2)
    (hle : ∀ i : Fin N, predProb θ (dataset i).1 (dataset i).2 ≤ 1)
    (hlt : ∃ i : Fin N, predProb θ (dataset i).1 (dataset i).2 < 1) :
    0 < supervisedNLL dataset predProb θ := by
  rw [supervisedNLL_def]
  obtain ⟨i₀, hi₀⟩ := hlt
  refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr hN)) ?_
  exact Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos i).le (hle i)))
    ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr (Real.log_neg (hpos i₀) hi₀)⟩

/-- On a nonempty dataset (`0 < N`), a constant predictive probability `c` yields `-Real.log c`. -/
theorem supervisedNLL_const {Θ X Y : Type*} {N : ℕ} (hN : 0 < N) {dataset : Fin N → X × Y}
    {predProb : Θ → X → Y → ℝ} {θ : Θ} {c : ℝ}
    (hc : ∀ i : Fin N, predProb θ (dataset i).1 (dataset i).2 = c) :
    supervisedNLL dataset predProb θ = -Real.log c := by
  rw [supervisedNLL_def]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]

/-! ### 2. Fisher Information Matrix and Natural Gradient Descent -/

/-- Empirical Fisher Information Matrix over `dataset : Fin N → X` and finite label space `Y`. -/
noncomputable def fisherMatrix {X Y : Type*} {N d : ℕ} [Fintype Y] (dataset : Fin N → X)
    (p : X → Y → ℝ) (score : X → Y → (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (N : ℝ)) • ∑ i : Fin N, ∑ y : Y,
    p (dataset i) y • Matrix.vecMulVec (score (dataset i) y) (score (dataset i) y)

/-- Unfolding lemma for `fisherMatrix`. -/
theorem fisherMatrix_def {X Y : Type*} {N d : ℕ} [Fintype Y] (dataset : Fin N → X)
    (p : X → Y → ℝ) (score : X → Y → (Fin d → ℝ)) :
    fisherMatrix dataset p score =
      (1 / (N : ℝ)) • ∑ i : Fin N, ∑ y : Y,
        p (dataset i) y • Matrix.vecMulVec (score (dataset i) y) (score (dataset i) y) := by
  rfl

/-- Entrywise expansion of `fisherMatrix`. -/
@[simp, grind =]
theorem fisherMatrix_apply {X Y : Type*} {N d : ℕ} [Fintype Y] (dataset : Fin N → X)
    (p : X → Y → ℝ) (score : X → Y → (Fin d → ℝ)) (r c : Fin d) :
    fisherMatrix dataset p score r c =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ y : Y,
        p (dataset i) y * (score (dataset i) y r * score (dataset i) y c) := by
  simp [fisherMatrix_def, Matrix.sum_apply, Finset.mul_sum, Matrix.vecMulVec_apply]

/-- Empty-dataset (`N = 0`) totalized value of `fisherMatrix`. -/
@[simp, grind =]
theorem fisherMatrix_zero {X Y : Type*} {d : ℕ} [Fintype Y] (dataset : Fin 0 → X)
    (p : X → Y → ℝ) (score : X → Y → (Fin d → ℝ)) : fisherMatrix dataset p score = 0 := by
  simp [fisherMatrix_def]

/-- The empirical Fisher Information Matrix is always symmetric. -/
theorem fisherMatrix_isSymm {X Y : Type*} {N d : ℕ} [Fintype Y] (dataset : Fin N → X)
    (p : X → Y → ℝ) (score : X → Y → (Fin d → ℝ)) : (fisherMatrix dataset p score).IsSymm := by
  ext r c; simp [mul_comm]

/-- Quadratic form of `fisherMatrix` as a weighted sum of squared directional scores. -/
theorem dotProduct_fisherMatrix_mulVec {X Y : Type*} {N d : ℕ} [Fintype Y]
    (dataset : Fin N → X) (p : X → Y → ℝ) (score : X → Y → (Fin d → ℝ)) (v : Fin d → ℝ) :
    v ⬝ᵥ (fisherMatrix dataset p score *ᵥ v) =
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ y : Y, p (dataset i) y * (score (dataset i) y ⬝ᵥ v) ^ 2 := by
  rw [fisherMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    Matrix.vecMulVec_mulVec, op_smul_eq_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [dotProduct_comm v (score (dataset i) y)]; ring

/-- When predictive probabilities are nonnegative, `fisherMatrix` is positive semidefinite. -/
theorem fisherMatrix_posSemidef {X Y : Type*} {N d : ℕ} [Fintype Y] {dataset : Fin N → X}
    {p : X → Y → ℝ} (hp : ∀ i : Fin N, ∀ y : Y, 0 ≤ p (dataset i) y)
    (score : X → Y → (Fin d → ℝ)) : (fisherMatrix dataset p score).PosSemidef := by
  rw [fisherMatrix_def]
  refine Matrix.PosSemidef.smul (Matrix.posSemidef_sum Finset.univ fun i _ ↦
    Matrix.posSemidef_sum Finset.univ fun y _ ↦ Matrix.PosSemidef.smul ?_ (hp i y)) (by positivity)
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (score (dataset i) y)

/-- On a nonempty dataset, if `p ≥ 0` and every nonzero vector pairs nontrivially with some
positively weighted score, `fisherMatrix` is positive definite. -/
theorem fisherMatrix_posDef {X Y : Type*} {N d : ℕ} [Fintype Y] (hN : 0 < N)
    {dataset : Fin N → X} {p : X → Y → ℝ} (hp : ∀ i : Fin N, ∀ y : Y, 0 ≤ p (dataset i) y)
    (score : X → Y → (Fin d → ℝ))
    (hspan : ∀ v : Fin d → ℝ, v ≠ 0 → ∃ i : Fin N, ∃ y : Y,
      0 < p (dataset i) y ∧ score (dataset i) y ⬝ᵥ v ≠ 0) :
    (fisherMatrix dataset p score).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (fisherMatrix_isSymm dataset p score)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_fisherMatrix_mulVec]
  obtain ⟨i₀, y₀, hp₀, hs₀⟩ := hspan v hv
  refine mul_pos (div_pos one_pos (Nat.cast_pos.mpr hN)) ?_
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hp i y) (sq_nonneg _)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hp i₀ y) (sq_nonneg _))
    ⟨y₀, Finset.mem_univ y₀, mul_pos hp₀ (sq_pos_of_ne_zero hs₀)⟩

/-- Natural Gradient Descent (NGD) update direction `s^(NGD) = -F⁻¹ g`. -/
noncomputable def ngdStep {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) : Fin d → ℝ :=
  -(F⁻¹ *ᵥ g)

/-- Unfolding lemma for `ngdStep`. -/
theorem ngdStep_def {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    ngdStep F g = -(F⁻¹ *ᵥ g) := by rfl

/-- Componentwise evaluation of `ngdStep`. -/
@[simp, grind =]
theorem ngdStep_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) (i : Fin d) :
    ngdStep F g i = -(F⁻¹ *ᵥ g) i := by rfl

/-- When `F` is invertible, `ngdStep F g` solves `F *ᵥ s = -g`. -/
theorem fisher_mulVec_ngdStep_eq_neg {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsUnit F) (g : Fin d → ℝ) : F *ᵥ ngdStep F g = -g := by
  rw [ngdStep_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF), Matrix.one_mulVec]

/-- When `F` is positive semidefinite, `ngdStep F g` is a descent direction (`g ⬝ᵥ s ≤ 0`). -/
theorem dotProduct_grad_ngdStep_nonpos {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.PosSemidef) (g : Fin d → ℝ) : g ⬝ᵥ ngdStep F g ≤ 0 := by
  rw [ngdStep_def, dotProduct_neg, neg_nonpos]
  simpa only [star_trivial] using hF.inv.dotProduct_mulVec_nonneg g

/-! ### 3. K-FAC Block-Diagonal Approximation and Kronecker Vectorization -/

/-- Forward Kronecker factor `A * Aᵀ`. -/
def forwardKFactor {d nM : ℕ} (A : Matrix (Fin d) (Fin nM) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * Aᵀ

/-- Unfolding lemma for `forwardKFactor`. -/
theorem forwardKFactor_def {d nM : ℕ} (A : Matrix (Fin d) (Fin nM) ℝ) :
    forwardKFactor A = A * Aᵀ := by rfl

/-- Entrywise formula for `forwardKFactor`. -/
@[simp, grind =]
theorem forwardKFactor_apply {d nM : ℕ} (A : Matrix (Fin d) (Fin nM) ℝ) (i j : Fin d) :
    forwardKFactor A i j = ∑ m : Fin nM, A i m * A j m := by
  simp [forwardKFactor_def, Matrix.mul_apply]

/-- Forward K-factors are symmetric. -/
theorem forwardKFactor_isSymm {d nM : ℕ} (A : Matrix (Fin d) (Fin nM) ℝ) :
    (forwardKFactor A).IsSymm := by
  rw [forwardKFactor_def, IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Forward K-factors are positive semidefinite. -/
theorem forwardKFactor_posSemidef {d nM : ℕ} (A : Matrix (Fin d) (Fin nM) ℝ) :
    (forwardKFactor A).PosSemidef := by
  simpa only [forwardKFactor_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-- Backward Kronecker factor `G * Gᵀ`. -/
def backwardKFactor {d nM : ℕ} (G : Matrix (Fin d) (Fin nM) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  G * Gᵀ

/-- Unfolding lemma for `backwardKFactor`. -/
theorem backwardKFactor_def {d nM : ℕ} (G : Matrix (Fin d) (Fin nM) ℝ) :
    backwardKFactor G = G * Gᵀ := by rfl

/-- Entrywise formula for `backwardKFactor`. -/
@[simp, grind =]
theorem backwardKFactor_apply {d nM : ℕ} (G : Matrix (Fin d) (Fin nM) ℝ) (i j : Fin d) :
    backwardKFactor G i j = ∑ m : Fin nM, G i m * G j m := by
  simp [backwardKFactor_def, Matrix.mul_apply]

/-- Backward K-factors are symmetric. -/
theorem backwardKFactor_isSymm {d nM : ℕ} (G : Matrix (Fin d) (Fin nM) ℝ) :
    (backwardKFactor G).IsSymm := by
  rw [backwardKFactor_def, IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Backward K-factors are positive semidefinite. -/
theorem backwardKFactor_posSemidef {d nM : ℕ} (G : Matrix (Fin d) (Fin nM) ℝ) :
    (backwardKFactor G).PosSemidef := by
  simpa only [backwardKFactor_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G

/-- Layer-block-diagonal K-FAC matrix `F^(KFAC) = blockdiag({A_l ⊗ₖ Γ_l}_{l=1..nL})`. -/
def kfacMatrix {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    (A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ)
    (G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ) :
    Matrix (Σ l : Fin nL, Fin (dA l) × Fin (dG l))
      (Σ l : Fin nL, Fin (dA l) × Fin (dG l)) ℝ :=
  Matrix.blockDiagonal' fun l ↦ forwardKFactor (A_fac l) ⊗ₖ backwardKFactor (G_fac l)

/-- Unfolding lemma for `kfacMatrix`. -/
theorem kfacMatrix_def {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    (A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ)
    (G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ) :
    kfacMatrix A_fac G_fac =
      Matrix.blockDiagonal' fun l ↦ forwardKFactor (A_fac l) ⊗ₖ backwardKFactor (G_fac l) := by
  rfl

/-- Diagonal-block entry evaluation for `kfacMatrix`. -/
@[simp, grind =]
theorem kfacMatrix_apply_eq {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    (A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ)
    (G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ)
    (l : Fin nL) (i₁ j₁ : Fin (dA l)) (i₂ j₂ : Fin (dG l)) :
    kfacMatrix A_fac G_fac ⟨l, (i₁, i₂)⟩ ⟨l, (j₁, j₂)⟩ =
      forwardKFactor (A_fac l) i₁ j₁ * backwardKFactor (G_fac l) i₂ j₂ := by
  simp [kfacMatrix_def, Matrix.blockDiagonal'_apply_eq]

/-- Off-diagonal-block entries of `kfacMatrix` vanish. -/
theorem kfacMatrix_apply_ne {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    (A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ)
    (G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ)
    {l l' : Fin nL} (h : l ≠ l') (p : Fin (dA l) × Fin (dG l))
    (q : Fin (dA l') × Fin (dG l')) :
    kfacMatrix A_fac G_fac ⟨l, p⟩ ⟨l', q⟩ = 0 := by
  rw [kfacMatrix_def, Matrix.blockDiagonal'_apply, dite_eq_right h]

private theorem posSemidef_blockDiagonal' {o : Type*} [DecidableEq o] [Finite o]
    {m' : o → Type*} [∀ l, Finite (m' l)]
    {M : ∀ l, Matrix (m' l) (m' l) ℝ} (hM : ∀ l, (M l).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  have := Fintype.ofFinite o
  have := fun l ↦ Fintype.ofFinite (m' l)
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
    congr 1; funext l; exact (hM l).isHermitian
  · rw [star_trivial]
    have hmul : ∀ l i, (Matrix.blockDiagonal' M *ᵥ x) ⟨l, i⟩ =
        (M l *ᵥ fun j ↦ x ⟨l, j⟩) i := fun l i ↦ by
      simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      rw [Fintype.sum_eq_single l]
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
      · intro l' hl'
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [Matrix.blockDiagonal'_apply, dite_eq_right hl'.symm, zero_mul]
    have hquad : x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
        ∑ l : o, (fun j ↦ x ⟨l, j⟩) ⬝ᵥ (M l *ᵥ fun j ↦ x ⟨l, j⟩) := by
      rw [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hmul l i]
    rw [hquad]
    exact Finset.sum_nonneg fun l _ ↦ by
      simpa only [star_trivial] using (hM l).dotProduct_mulVec_nonneg (fun j ↦ x ⟨l, j⟩)

private theorem isUnit_and_inv_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m' : o → Type*} [∀ l, Fintype (m' l)] [∀ l, DecidableEq (m' l)]
    {M : ∀ l, Matrix (m' l) (m' l) ℝ} (hM : ∀ l, IsUnit (M l)) :
    IsUnit (Matrix.blockDiagonal' M) ∧
      (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' fun l ↦ (M l)⁻¹ := by
  have hmulR : Matrix.blockDiagonal' M * Matrix.blockDiagonal' (fun l ↦ (M l)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun l ↦ M l * (M l)⁻¹) = (1 : ∀ l, Matrix (m' l) (m' l) ℝ) :=
      funext fun l ↦ Matrix.mul_nonsing_inv (M l) ((Matrix.isUnit_iff_isUnit_det _).mp (hM l))
    rw [h1, Matrix.blockDiagonal'_one]
  have hmulL : Matrix.blockDiagonal' (fun l ↦ (M l)⁻¹) * Matrix.blockDiagonal' M = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun l ↦ (M l)⁻¹ * M l) = (1 : ∀ l, Matrix (m' l) (m' l) ℝ) :=
      funext fun l ↦ Matrix.nonsing_inv_mul (M l) ((Matrix.isUnit_iff_isUnit_det _).mp (hM l))
    rw [h1, Matrix.blockDiagonal'_one]
  let _ : Invertible (Matrix.blockDiagonal' M) :=
    ⟨Matrix.blockDiagonal' fun l ↦ (M l)⁻¹, hmulL, hmulR⟩
  exact ⟨isUnit_of_invertible _, Matrix.inv_eq_right_inv hmulR⟩

/-- The K-FAC approximation matrix is symmetric. -/
theorem kfacMatrix_isSymm {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    (A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ)
    (G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ) :
    (kfacMatrix A_fac G_fac).IsSymm := by
  rw [kfacMatrix_def, IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; funext l; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.transpose_apply, Matrix.kronecker_apply,
    (forwardKFactor_isSymm (A_fac l)).apply, (backwardKFactor_isSymm (G_fac l)).apply]

/-- The K-FAC approximation matrix is positive semidefinite. -/
theorem kfacMatrix_posSemidef {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    (A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ)
    (G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ) :
    (kfacMatrix A_fac G_fac).PosSemidef := by
  rw [kfacMatrix_def]
  exact posSemidef_blockDiagonal' fun l ↦
    (forwardKFactor_posSemidef (A_fac l)).kronecker (backwardKFactor_posSemidef (G_fac l))

/-- Matricization `Mat(·)` inverse to `Matrix.vec`, reshaping `Fin n × Fin m → ℝ` into `m × n`.
-/
def matOfVec {m n : ℕ} (v : Fin n × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (j, i)

/-- Unfolding lemma for `matOfVec`. -/
theorem matOfVec_def {m n : ℕ} (v : Fin n × Fin m → ℝ) :
    matOfVec v = Matrix.of fun i j ↦ v (j, i) := by rfl

/-- Entrywise evaluation of `matOfVec`. -/
@[simp, grind =]
theorem matOfVec_apply {m n : ℕ} (v : Fin n × Fin m → ℝ) (i : Fin m) (j : Fin n) :
    matOfVec v i j = v (j, i) := by rfl

/-- Vectorizing `matOfVec v` recovers `v`. -/
@[simp, grind =]
theorem vec_matOfVec {m n : ℕ} (v : Fin n × Fin m → ℝ) : (matOfVec v).vec = v := by
  ext ⟨j, i⟩; rfl

/-- Matricizing `M.vec` recovers `M`. -/
@[simp, grind =]
theorem matOfVec_vec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : matOfVec M.vec = M := by
  ext i j; rfl

/-- Kronecker inverse-vectorization: `(A ⊗ₖ Γ)⁻¹ *ᵥ M.vec = (Γ⁻¹ * M * A⁻¹).vec` for symmetric
`A`. -/
theorem kfac_block_inv_mulVec_vec {dA dG : ℕ} {A : Matrix (Fin dA) (Fin dA) ℝ}
    (hA : A.IsSymm) (Γ : Matrix (Fin dG) (Fin dG) ℝ) (M : Matrix (Fin dG) (Fin dA) ℝ) :
    (A ⊗ₖ Γ)⁻¹ *ᵥ M.vec = (Γ⁻¹ * M * A⁻¹).vec := by
  rw [Matrix.inv_kronecker, Matrix.kronecker_mulVec_vec, hA.inv.eq]

/-- Kronecker inverse-vectorization on a vectorized gradient `g` via `matOfVec`. -/
theorem kfac_block_inv_mulVec_eq_vec_matOfVec {dA dG : ℕ} {A : Matrix (Fin dA) (Fin dA) ℝ}
    (hA : A.IsSymm) (Γ : Matrix (Fin dG) (Fin dG) ℝ) (g : Fin dA × Fin dG → ℝ) :
    (A ⊗ₖ Γ)⁻¹ *ᵥ g = (Γ⁻¹ * matOfVec g * A⁻¹).vec := by
  conv_lhs => rw [← vec_matOfVec g]
  exact kfac_block_inv_mulVec_vec hA Γ (matOfVec g)

/-- When all layer K-factors are invertible, `kfacMatrix` is invertible with blockwise inverse. -/
theorem kfacMatrix_isUnit_and_inv {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    {A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ}
    {G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ}
    (hA : ∀ l : Fin nL, IsUnit (forwardKFactor (A_fac l)))
    (hG : ∀ l : Fin nL, IsUnit (backwardKFactor (G_fac l))) :
    IsUnit (kfacMatrix A_fac G_fac) ∧
      (kfacMatrix A_fac G_fac)⁻¹ =
        Matrix.blockDiagonal' fun l ↦
          (forwardKFactor (A_fac l))⁻¹ ⊗ₖ (backwardKFactor (G_fac l))⁻¹ := by
  obtain ⟨hu, hinv⟩ := isUnit_and_inv_blockDiagonal' fun l ↦ (hA l).kronecker (hG l)
  refine ⟨hu, ?_⟩
  rw [kfacMatrix_def, hinv]; congr 1; funext l
  exact Matrix.inv_kronecker (forwardKFactor (A_fac l)) (backwardKFactor (G_fac l))

/-- Blockwise application of `(kfacMatrix A_fac G_fac)⁻¹` on layer `l` reduces to
`(Γ_l⁻¹ * Mat(g_l) * A_l⁻¹).vec`. -/
theorem kfacMatrix_inv_mulVec_block {nL : ℕ} {dA dG nM : Fin nL → ℕ}
    {A_fac : ∀ l : Fin nL, Matrix (Fin (dA l)) (Fin (nM l)) ℝ}
    {G_fac : ∀ l : Fin nL, Matrix (Fin (dG l)) (Fin (nM l)) ℝ}
    (hA : ∀ l : Fin nL, IsUnit (forwardKFactor (A_fac l)))
    (hG : ∀ l : Fin nL, IsUnit (backwardKFactor (G_fac l)))
    (g : (Σ l : Fin nL, Fin (dA l) × Fin (dG l)) → ℝ)
    (l : Fin nL) (p : Fin (dA l) × Fin (dG l)) :
    ((kfacMatrix A_fac G_fac)⁻¹ *ᵥ g) ⟨l, p⟩ =
      ((backwardKFactor (G_fac l))⁻¹ * matOfVec (fun q ↦ g ⟨l, q⟩) *
        (forwardKFactor (A_fac l))⁻¹).vec p := by
  rw [(kfacMatrix_isUnit_and_inv hA hG).2]
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single l]
  · have hcongr : ∑ q : Fin (dA l) × Fin (dG l),
        Matrix.blockDiagonal' (fun k ↦ (forwardKFactor (A_fac k))⁻¹ ⊗ₖ
          (backwardKFactor (G_fac k))⁻¹) ⟨l, p⟩ ⟨l, q⟩ * g ⟨l, q⟩ =
        (((forwardKFactor (A_fac l))⁻¹ ⊗ₖ (backwardKFactor (G_fac l))⁻¹) *ᵥ
          fun q ↦ g ⟨l, q⟩) p :=
      Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
    rw [hcongr, ← Matrix.inv_kronecker,
      kfac_block_inv_mulVec_eq_vec_matOfVec (forwardKFactor_isSymm (A_fac l))]
  · intro l' hl'
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [Matrix.blockDiagonal'_apply, dite_eq_right hl'.symm, zero_mul]

/-! ### 4. Exponentially-Averaged (EA) K-Factors -/

/-- Exponential-average weight `κ(i) = 1 - ρ * I_{i > 0}` from `(eqn_EA_kfac)`. -/
def eaWeight (ρ : ℝ) (i : ℕ) : ℝ := if i = 0 then 1 else 1 - ρ

/-- Unfolding lemma for `eaWeight`. -/
theorem eaWeight_def (ρ : ℝ) (i : ℕ) : eaWeight ρ i = if i = 0 then 1 else 1 - ρ := by rfl

/-- At `i = 0`, `eaWeight ρ 0 = 1`. -/
@[simp, grind =]
theorem eaWeight_zero (ρ : ℝ) : eaWeight ρ 0 = 1 := by rfl

/-- At `i + 1`, `eaWeight ρ (i + 1) = 1 - ρ`. -/
@[simp, grind =]
theorem eaWeight_succ (ρ : ℝ) (i : ℕ) : eaWeight ρ (i + 1) = 1 - ρ := by rfl

/-- Telescoping normalization: `∑_{i=0}^k κ(i) ρ^{k-i} = 1` for all `ρ : ℝ` and `k : ℕ`. -/
theorem sum_eaWeight_mul_pow_eq_one (ρ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), eaWeight ρ i * ρ ^ (k - i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, eaWeight_succ, mul_one]
    have hshift : (∑ i ∈ Finset.range (k + 1), eaWeight ρ i * ρ ^ (k + 1 - i)) =
        ρ * ∑ i ∈ Finset.range (k + 1), eaWeight ρ i * ρ ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : k + 1 - i = k - i + 1 := by omega
      rw [hpow, pow_succ']; ring
    rw [hshift, ih]; ring

/-- Closed-form EA K-factor `M_k = ∑_{i=0}^k κ(i) ρ^{k-i} M_i M_iᵀ`. -/
def eaKFactorClosed {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i ∈ Finset.range (k + 1), eaWeight ρ i • (ρ ^ (k - i) • (Mseq i * (Mseq i)ᵀ))

/-- Unfolding lemma for `eaKFactorClosed`. -/
theorem eaKFactorClosed_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (k : ℕ) :
    eaKFactorClosed Mseq ρ k =
      ∑ i ∈ Finset.range (k + 1), eaWeight ρ i • (ρ ^ (k - i) • (Mseq i * (Mseq i)ᵀ)) := by
  rfl

/-- Recursive EA K-factor process `M_0 = M_0 M_0ᵀ`, `M_{j+1} = ρ M_j + (1 - ρ) M_{j+1} M_{j+1}ᵀ`.
-/
def eaKFactorRec {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => Mseq 0 * (Mseq 0)ᵀ
  | k + 1 => ρ • eaKFactorRec Mseq ρ k + (1 - ρ) • (Mseq (k + 1) * (Mseq (k + 1))ᵀ)

/-- Base case `k = 0` of `eaKFactorRec`. -/
@[simp, grind =]
theorem eaKFactorRec_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) :
    eaKFactorRec Mseq ρ 0 = Mseq 0 * (Mseq 0)ᵀ := by rfl

/-- Recursive step `k + 1` of `eaKFactorRec`. -/
@[simp, grind =]
theorem eaKFactorRec_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (k : ℕ) :
    eaKFactorRec Mseq ρ (k + 1) =
      ρ • eaKFactorRec Mseq ρ k + (1 - ρ) • (Mseq (k + 1) * (Mseq (k + 1))ᵀ) := by rfl

/-- Equivalence of `eaKFactorClosed` (`eqn_EA_kfac`) and `eaKFactorRec` (`eqn_the_KFAC_process`).
-/
theorem eaKFactorClosed_eq_eaKFactorRec {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (k : ℕ) :
    eaKFactorClosed Mseq ρ k = eaKFactorRec Mseq ρ k := by
  induction k with
  | zero => simp [eaKFactorClosed_def]
  | succ k ih =>
    rw [eaKFactorClosed_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul,
      eaWeight_succ, eaKFactorRec_succ, ← ih, eaKFactorClosed_def, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : k + 1 - i = k - i + 1 := by omega
    rw [hpow, pow_succ', smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- The recursive EA K-factor is symmetric for all `ρ : ℝ` and `k : ℕ`. -/
theorem eaKFactorRec_isSymm {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (k : ℕ) : (eaKFactorRec Mseq ρ k).IsSymm := by
  induction k with
  | zero => rw [eaKFactorRec_zero, IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  | succ k ih =>
    rw [eaKFactorRec_succ, IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, ih.eq, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The closed-form EA K-factor is symmetric for all `ρ : ℝ` and `k : ℕ`. -/
theorem eaKFactorClosed_isSymm {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (k : ℕ) : (eaKFactorClosed Mseq ρ k).IsSymm := by
  rw [eaKFactorClosed_eq_eaKFactorRec]; exact eaKFactorRec_isSymm Mseq ρ k

/-- When `0 ≤ ρ ≤ 1`, the recursive EA K-factor is positive semidefinite. -/
theorem eaKFactorRec_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) : (eaKFactorRec Mseq ρ k).PosSemidef := by
  induction k with
  | zero =>
    simpa only [eaKFactorRec_zero, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (Mseq 0)
  | succ k ih =>
    rw [eaKFactorRec_succ]
    refine Matrix.PosSemidef.add (ih.smul hρ0) (Matrix.PosSemidef.smul ?_ (sub_nonneg.mpr hρ1))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (Mseq (k + 1))

/-- When `0 ≤ ρ ≤ 1`, the closed-form EA K-factor is positive semidefinite. -/
theorem eaKFactorClosed_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) : (eaKFactorClosed Mseq ρ k).PosSemidef := by
  rw [eaKFactorClosed_eq_eaKFactorRec]; exact eaKFactorRec_posSemidef Mseq hρ0 hρ1 k

/-! ### 5. R-KFAC Damped Low-Rank Woodbury Inverse -/

/-- Damped low-rank matrix `V * diagonal s * Vᵀ + lam • 1`. -/
def dampedLowRank {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ) (lam : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  V * Matrix.diagonal s * Vᵀ + lam • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding lemma for `dampedLowRank`. -/
theorem dampedLowRank_def {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ) (lam : ℝ) :
    dampedLowRank V s lam =
      V * Matrix.diagonal s * Vᵀ + lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- `dampedLowRank V s lam` is always symmetric. -/
theorem dampedLowRank_isSymm {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ) (lam : ℝ) :
    (dampedLowRank V s lam).IsSymm := by
  rw [dampedLowRank_def, IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- When `0 < lam` and `∀ i, 0 ≤ s i`, `dampedLowRank V s lam` is positive definite. -/
theorem dampedLowRank_posDef {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) {s : Fin r → ℝ}
    (hs : ∀ i, 0 ≤ s i) {lam : ℝ} (hlam : 0 < lam) : (dampedLowRank V s lam).PosDef := by
  rw [dampedLowRank_def]
  have hlow : (V * Matrix.diagonal s * Vᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hs).mul_mul_conjTranspose_same V
  exact Matrix.PosDef.posSemidef_add hlow (Matrix.PosDef.one.smul hlam)

/-- Closed-form Woodbury inverse of `V * diagonal s * Vᵀ + lam • 1` (`Algorithm 1`). -/
noncomputable def dampedLowRankInv {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ)
    (lam : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  V * Matrix.diagonal (fun i ↦ (s i + lam)⁻¹ - lam⁻¹) * Vᵀ +
    lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding lemma for `dampedLowRankInv`. -/
theorem dampedLowRankInv_def {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ) (lam : ℝ) :
    dampedLowRankInv V s lam =
      V * Matrix.diagonal (fun i ↦ (s i + lam)⁻¹ - lam⁻¹) * Vᵀ +
        lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- `dampedLowRankInv V s lam` is always symmetric. -/
theorem dampedLowRankInv_isSymm {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ)
    (s : Fin r → ℝ) (lam : ℝ) : (dampedLowRankInv V s lam).IsSymm := by
  rw [dampedLowRankInv_def, IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Invertibility and Woodbury inverse of `V * diagonal s * Vᵀ + lam • 1` when `Vᵀ * V = 1`,
`lam ≠ 0`, and `∀ i, s i + lam ≠ 0`. -/
theorem dampedLowRank_isUnit_and_inv {d r : ℕ} {V : Matrix (Fin d) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (s : Fin r → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hs : ∀ i, s i + lam ≠ 0) :
    IsUnit (V * Matrix.diagonal s * Vᵀ + lam • 1) ∧
      (V * Matrix.diagonal s * Vᵀ + lam • 1)⁻¹ = dampedLowRankInv V s lam := by
  set d' : Fin r → ℝ := fun i ↦ (s i + lam)⁻¹ - lam⁻¹
  have hdiag : Matrix.diagonal s * Matrix.diagonal d' + lam⁻¹ • Matrix.diagonal s +
      lam • Matrix.diagonal d' = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_mul_diagonal]
      simp only [d', Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply]
      have hsi : s i + lam ≠ 0 := hs i; field_simp [hlam, hsi]; ring
    · simp [hij]
  have hR : (V * Matrix.diagonal s * Vᵀ + lam • 1) * dampedLowRankInv V s lam = 1 := by
    rw [dampedLowRankInv_def]
    calc
      (V * Matrix.diagonal s * Vᵀ + lam • 1) * (V * Matrix.diagonal d' * Vᵀ + lam⁻¹ • 1)
          = (V * Matrix.diagonal s * Vᵀ) * (V * Matrix.diagonal d' * Vᵀ) +
              (V * Matrix.diagonal s * Vᵀ) * (lam⁻¹ • 1) +
              ((lam • 1) * (V * Matrix.diagonal d' * Vᵀ) +
                (lam • 1) * (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = V * (Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal d') * Vᵀ +
            V * (lam⁻¹ • Matrix.diagonal s) * Vᵀ +
            (V * (lam • Matrix.diagonal d') * Vᵀ + (lam * lam⁻¹) • 1) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
              smul_smul, Matrix.mul_assoc, mul_comm lam⁻¹ lam]
      _ = V * (Matrix.diagonal s * Matrix.diagonal d' + lam⁻¹ • Matrix.diagonal s +
            lam • Matrix.diagonal d') * Vᵀ + 1 := by
            rw [hV, Matrix.mul_one, mul_inv_cancel₀ hlam, one_smul, ← add_assoc]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have hS : (V * Matrix.diagonal s * Vᵀ + lam • 1)ᵀ = V * Matrix.diagonal s * Vᵀ + lam • 1 := by
    simpa only [dampedLowRank_def] using (dampedLowRank_isSymm V s lam).eq
  have hL : dampedLowRankInv V s lam * (V * Matrix.diagonal s * Vᵀ + lam • 1) = 1 := by
    have hT := congrArg Matrix.transpose hR
    rw [Matrix.transpose_mul, Matrix.transpose_one,
      (dampedLowRankInv_isSymm V s lam).eq, hS] at hT
    exact hT
  let _ : Invertible (V * Matrix.diagonal s * Vᵀ + lam • 1) :=
    ⟨dampedLowRankInv V s lam, hL, hR⟩
  exact ⟨isUnit_of_invertible _, Matrix.inv_eq_right_inv hR⟩

/-- Positive-damping specialization of `dampedLowRank_isUnit_and_inv` for `0 < lam`, `0 ≤ s`. -/
theorem dampedLowRank_isUnit_and_inv_of_nonneg {d r : ℕ} {V : Matrix (Fin d) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (V * Matrix.diagonal s * Vᵀ + lam • 1) ∧
      (V * Matrix.diagonal s * Vᵀ + lam • 1)⁻¹ = dampedLowRankInv V s lam :=
  dampedLowRank_isUnit_and_inv hV s hlam.ne' fun i ↦ (add_pos_of_nonneg_of_pos (hs i) hlam).ne'

/-- Diagonal matrix identity translating `[(D + λ I)⁻¹ - λ⁻¹ I]` in Algorithm 1 lines 191, 193.
-/
theorem diagonal_add_smul_inv_sub {r : ℕ} (s : Fin r → ℝ) {lam : ℝ} (hs : ∀ i, s i + lam ≠ 0) :
    (Matrix.diagonal s + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ - lam⁻¹ • 1 =
      Matrix.diagonal (fun i ↦ (s i + lam)⁻¹ - lam⁻¹) := by
  have hsum : Matrix.diagonal s + lam • (1 : Matrix (Fin r) (Fin r) ℝ) =
      Matrix.diagonal (fun i ↦ s i + lam) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmul : Matrix.diagonal (fun i ↦ s i + lam) * Matrix.diagonal (fun i ↦ (s i + lam)⁻¹) =
      1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hs i)]
    · simp [hij]
  rw [hsum, Matrix.inv_eq_right_inv hmul]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Exact equivalence of Algorithm 1 line 191 with `J * (V_A * diagonal s_A * V_Aᵀ + lam_A • 1)⁻¹`.
-/
theorem rkfac_right_apply_eq {dA dG rA : ℕ} {V_A : Matrix (Fin dA) (Fin rA) ℝ}
    (hVA : V_Aᵀ * V_A = 1) (s_A : Fin rA → ℝ) {lam_A : ℝ} (hlamA : lam_A ≠ 0)
    (hsA : ∀ i, s_A i + lam_A ≠ 0) (J : Matrix (Fin dG) (Fin dA) ℝ) :
    J * V_A * ((Matrix.diagonal s_A + lam_A • (1 : Matrix (Fin rA) (Fin rA) ℝ))⁻¹ -
        lam_A⁻¹ • 1) * V_Aᵀ + lam_A⁻¹ • J =
      J * (V_A * Matrix.diagonal s_A * V_Aᵀ + lam_A • 1)⁻¹ := by
  rw [diagonal_add_smul_inv_sub s_A hsA, (dampedLowRank_isUnit_and_inv hVA s_A hlamA hsA).2,
    dampedLowRankInv_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Exact equivalence of Algorithm 1 line 193 with `(V_G * diagonal s_G * V_Gᵀ + lam_G • 1)⁻¹ * M`.
-/
theorem rkfac_left_apply_eq {dA dG rG : ℕ} {V_G : Matrix (Fin dG) (Fin rG) ℝ}
    (hVG : V_Gᵀ * V_G = 1) (s_G : Fin rG → ℝ) {lam_G : ℝ} (hlamG : lam_G ≠ 0)
    (hsG : ∀ i, s_G i + lam_G ≠ 0) (M : Matrix (Fin dG) (Fin dA) ℝ) :
    V_G * ((Matrix.diagonal s_G + lam_G • (1 : Matrix (Fin rG) (Fin rG) ℝ))⁻¹ -
        lam_G⁻¹ • 1) * V_Gᵀ * M + lam_G⁻¹ • M =
      (V_G * Matrix.diagonal s_G * V_Gᵀ + lam_G • 1)⁻¹ * M := by
  rw [diagonal_add_smul_inv_sub s_G hsG, (dampedLowRank_isUnit_and_inv hVG s_G hlamG hsG).2,
    dampedLowRankInv_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Combining Algorithm 1 lines 191, 193, and 195 equals applying `(A_hat ⊗ₖ Γ_hat)⁻¹` to
`J.vec`. -/
theorem rkfac_step_vec_eq {dA dG rA rG : ℕ} {V_A : Matrix (Fin dA) (Fin rA) ℝ}
    (hVA : V_Aᵀ * V_A = 1) {V_G : Matrix (Fin dG) (Fin rG) ℝ} (hVG : V_Gᵀ * V_G = 1)
    (s_A : Fin rA → ℝ) (s_G : Fin rG → ℝ) {lam_A lam_G : ℝ} (hlamA : lam_A ≠ 0)
    (hlamG : lam_G ≠ 0) (hsA : ∀ i, s_A i + lam_A ≠ 0) (hsG : ∀ i, s_G i + lam_G ≠ 0)
    (J : Matrix (Fin dG) (Fin dA) ℝ) :
    let M : Matrix (Fin dG) (Fin dA) ℝ :=
      J * V_A * ((Matrix.diagonal s_A + lam_A • (1 : Matrix (Fin rA) (Fin rA) ℝ))⁻¹ -
        lam_A⁻¹ • 1) * V_Aᵀ + lam_A⁻¹ • J
    let S : Matrix (Fin dG) (Fin dA) ℝ :=
      V_G * ((Matrix.diagonal s_G + lam_G • (1 : Matrix (Fin rG) (Fin rG) ℝ))⁻¹ -
        lam_G⁻¹ • 1) * V_Gᵀ * M + lam_G⁻¹ • M
    S.vec = ((V_A * Matrix.diagonal s_A * V_Aᵀ + lam_A • 1) ⊗ₖ
      (V_G * Matrix.diagonal s_G * V_Gᵀ + lam_G • 1))⁻¹ *ᵥ J.vec := by
  intro M S
  have hM : M = J * (V_A * Matrix.diagonal s_A * V_Aᵀ + lam_A • 1)⁻¹ :=
    rkfac_right_apply_eq hVA s_A hlamA hsA J
  have hS : S = (V_G * Matrix.diagonal s_G * V_Gᵀ + lam_G • 1)⁻¹ * M :=
    rkfac_left_apply_eq hVG s_G hlamG hsG M
  have hsymm : (V_A * Matrix.diagonal s_A * V_Aᵀ + lam_A • 1).IsSymm := by
    simpa only [dampedLowRank_def] using dampedLowRank_isSymm V_A s_A lam_A
  rw [hS, hM, ← Matrix.mul_assoc, kfac_block_inv_mulVec_vec hsymm]

/-! ### 6. Spectrum Continuation -/

/-- Minimum available diagonal eigenvalue `min_i s_i` when `0 < r` (Section 3.5). -/
def spectrumMin {r : ℕ} (hr : 0 < r) (s : Fin r → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) s

/-- Unfolding lemma for `spectrumMin`. -/
theorem spectrumMin_def {r : ℕ} (hr : 0 < r) (s : Fin r → ℝ) :
    spectrumMin hr s =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) s := by rfl

/-- Every retained eigenvalue dominates `spectrumMin hr s`. -/
theorem spectrumMin_le {r : ℕ} (hr : 0 < r) (s : Fin r → ℝ) (i : Fin r) :
    spectrumMin hr s ≤ s i := Finset.inf'_le s (Finset.mem_univ i)

/-- If all retained eigenvalues are nonnegative, `spectrumMin hr s` is nonnegative. -/
theorem spectrumMin_nonneg {r : ℕ} (hr : 0 < r) {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ spectrumMin hr s := by
  simpa only [spectrumMin_def, Finset.le_inf'_iff] using fun i _ ↦ hs i

/-- Algebraic identity for spectrum continuation (`s ↦ s - c`, `λ ↦ λ + c`). -/
theorem spectrumContinuation_eq {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ)
    (s : Fin r → ℝ) (c lam : ℝ) :
    V * Matrix.diagonal (fun i ↦ s i - c) * Vᵀ + (lam + c) • 1 =
      V * Matrix.diagonal s * Vᵀ + c • (1 - V * Vᵀ) + lam • 1 := by
  have hdiag : Matrix.diagonal (fun i ↦ s i - c) =
      Matrix.diagonal s - c • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    add_smul, smul_sub]
  abel

/-- Spectrum continuation preserves `0 ≤ s - c`, `0 < lam + c`, and positive definiteness. -/
theorem spectrumContinuation_posDef {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ)
    {s : Fin r → ℝ} {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (hcs : ∀ i, c ≤ s i) :
    (∀ i, 0 ≤ s i - c) ∧ 0 < lam + c ∧
      (dampedLowRank V (fun i ↦ s i - c) (lam + c)).PosDef := by
  refine ⟨fun i ↦ sub_nonneg.mpr (hcs i), add_pos_of_pos_of_nonneg hlam hc, ?_⟩
  exact dampedLowRank_posDef V (fun i ↦ sub_nonneg.mpr (hcs i)) (add_pos_of_pos_of_nonneg hlam hc)

/-- On the column subspace spanned by `V` (`Vᵀ * V = 1`), spectrum continuation does not alter
the action of `V * diagonal s * Vᵀ + lam • 1`. -/
theorem spectrumContinuation_mul_cols {d r : ℕ} {V : Matrix (Fin d) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (s : Fin r → ℝ) (c lam : ℝ) :
    (V * Matrix.diagonal (fun i ↦ s i - c) * Vᵀ + (lam + c) • 1) * V =
      (V * Matrix.diagonal s * Vᵀ + lam • 1) * V := by
  rw [spectrumContinuation_eq, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc V Vᵀ V, hV, Matrix.mul_one, sub_self,
    smul_zero, add_zero, Matrix.add_mul]

/-- On vectors `v` orthogonal to `V` (`Vᵀ *ᵥ v = 0`), the spectrum-continued operator scales `v`
by `lam + c`. -/
theorem spectrumContinuation_mulVec_orth {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℝ)
    (s : Fin r → ℝ) (c lam : ℝ) {v : Fin d → ℝ} (hv : Vᵀ *ᵥ v = 0) :
    (V * Matrix.diagonal (fun i ↦ s i - c) * Vᵀ + (lam + c) • 1) *ᵥ v = (lam + c) • v := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
    zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- When `Vᵀ * V = 1`, `1 - V * Vᵀ` is positive semidefinite; hence for `0 ≤ c` spectrum
continuation dominates the unshifted damped matrix in the Loewner order. -/
theorem spectrumContinuation_sub_posSemidef {d r : ℕ} {V : Matrix (Fin d) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (s : Fin r → ℝ) {c : ℝ} (hc : 0 ≤ c) (lam : ℝ) :
    (1 - V * Vᵀ : Matrix (Fin d) (Fin d) ℝ).PosSemidef ∧
      (dampedLowRank V (fun i ↦ s i - c) (lam + c) - dampedLowRank V s lam).PosSemidef := by
  have hsymm : (1 - V * Vᵀ : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 - V * Vᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hidem : (1 - V * Vᵀ) * (1 - V * Vᵀ)ᴴ = 1 - V * Vᵀ := by
    rw [hsymm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc (V * Vᵀ) V Vᵀ, Matrix.mul_assoc V Vᵀ V, hV]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have hproj : (1 - V * Vᵀ : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
    rw [← hidem]; exact Matrix.posSemidef_self_mul_conjTranspose (1 - V * Vᵀ)
  have hdiff : dampedLowRank V (fun i ↦ s i - c) (lam + c) - dampedLowRank V s lam =
      c • (1 - V * Vᵀ) := by
    rw [dampedLowRank_def, dampedLowRank_def, spectrumContinuation_eq]; abel
  exact ⟨hproj, hdiff ▸ hproj.smul hc⟩

end Papers.arxiv_2210_08494

end

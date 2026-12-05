module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Aslani, Davod Khojasteh Salkuyeh, "A
   block triangular preconditioner for a class of three-by-three block saddle point problems",
   arXiv:2201.11282 (v1), https://arxiv.org/abs/2201.11282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_11282.SaddleSystem

/-!
# Equality-Constrained Quadratic Programming, KKT Saddle Equivalence, and Degenerate Regimes

Formalizes under standard Lean axioms Section 3, Example 3 of Hamed Aslani and
Davod Khojasteh Salkuyeh, *A block triangular preconditioner for a class of three-by-three block
saddle point problems* (`arXiv:2201.11282v1`):

1. **Equality-constrained quadratic program and Lagrangian (`(CUTER)`)**:
   `Papers.arxiv_2201_11282.saddleQPObj`, `Papers.arxiv_2201_11282.IsSaddleQPFeasible`, and
   `Papers.arxiv_2201_11282.saddleQPLagrangian`, together with exact second-order Taylor expansion
   for symmetric `A`, constraint-feasibility existence under full row rank of `B`, and agreement of
   the Lagrangian with the objective on the feasible affine subspace.
2. **Partial Fréchet derivatives and KKT–saddle equivalence**: genuine partial Fréchet derivative
   formulas (`HasFDerivAt` and `fderiv`) of `Papers.arxiv_2201_11282.saddleQPLagrangian` on `(n →
   ℝ)`, `(l → ℝ)`, and `(m → ℝ)`, the differential Karush–Kuhn–Tucker stationarity predicate
   `Papers.arxiv_2201_11282.IsSaddleQPKKT`, and its exact equivalence with both the symmetric 3×3
   saddle-point system `Papers.arxiv_2201_11282.threeBlockSaddleMatrix A B C *ᵥ Matrix.vec3 x lam
   y = Matrix.vec3 (-r) b (-q)` and the sign-flipped system
   `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`.
3. **Optimality, uniqueness, and degenerate CUTEr preconditioner regimes**: KKT necessity for local
   minimizers under linear equality constraints, global optimality for positive-semidefinite `A`
   (strict for positive-definite `A`), unique KKT and global-minimizer solvability when `A` is
   positive definite and `B`, `C` have full row rank, and concrete `Fin 2` witnesses for the
   rank-deficient `C` (`MOSARQP1`) and singular positive-semidefinite `A` (`AUG2D` / `AUG2DC`)
   preconditioner regimes.

## Main declarations

- Quadratic program & Lagrangian: `Papers.arxiv_2201_11282.saddleQPObj`,
  `Papers.arxiv_2201_11282.saddleQPObj_def`, `Papers.arxiv_2201_11282.saddleQPObj_zero_left`,
  `Papers.arxiv_2201_11282.saddleQPObj_zero_right`,
  `Papers.arxiv_2201_11282.saddleQPObj_zero_zero`, `Papers.arxiv_2201_11282.saddleQPObj_add`,
  `Papers.arxiv_2201_11282.IsSaddleQPFeasible`,
  `Papers.arxiv_2201_11282.isSaddleQPFeasible_def`,
  `Papers.arxiv_2201_11282.isSaddleQPFeasible_iff`,
  `Papers.arxiv_2201_11282.exists_isSaddleQPFeasible_of_hasFullRowRank`,
  `Papers.arxiv_2201_11282.saddleQPLagrangian`,
  `Papers.arxiv_2201_11282.saddleQPLagrangian_def`,
  `Papers.arxiv_2201_11282.saddleQPLagrangian_zero_lam`,
  `Papers.arxiv_2201_11282.saddleQPLagrangian_of_feasible`.
- Partial Fréchet derivatives & KKT equivalence:
  `Papers.arxiv_2201_11282.differentiable_saddleQPLagrangian_x`,
  `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_x`,
  `Papers.arxiv_2201_11282.fderiv_saddleQPLagrangian_x`,
  `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_y`,
  `Papers.arxiv_2201_11282.differentiable_saddleQPLagrangian_y`,
  `Papers.arxiv_2201_11282.fderiv_saddleQPLagrangian_y`,
  `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_lam`,
  `Papers.arxiv_2201_11282.differentiable_saddleQPLagrangian_lam`,
  `Papers.arxiv_2201_11282.fderiv_saddleQPLagrangian_lam`,
  `Papers.arxiv_2201_11282.IsSaddleQPKKT`, `Papers.arxiv_2201_11282.isSaddleQPKKT_def`,
  `Papers.arxiv_2201_11282.IsSaddleQPKKT.isSaddleQPFeasible`,
  `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_eqs`,
  `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_unsymmThreeBlockSaddleMatrix`.
- Global optimality, uniqueness & degenerate regimes:
  `Papers.arxiv_2201_11282.saddleQPObj_sub_of_isSaddleQPKKT`,
  `Papers.arxiv_2201_11282.saddleQPObj_le_of_isSaddleQPKKT`,
  `Papers.arxiv_2201_11282.saddleQPObj_lt_of_isSaddleQPKKT`,
  `Papers.arxiv_2201_11282.saddleQPObj_lt_of_isSaddleQPKKT_of_ne`,
  `Papers.arxiv_2201_11282.exists_isSaddleQPKKT_of_isLocalMinOn`,
  `Papers.arxiv_2201_11282.exists_isSaddleQPKKT_iff_isGlobalMin`,
  `Papers.arxiv_2201_11282.existsUnique_isSaddleQPKKT_of_posDef`,
  `Papers.arxiv_2201_11282.existsUnique_isGlobalMin_saddleQPObj_of_posDef`,
  `Papers.arxiv_2201_11282.exists_fin_two_saddleQPKKT_witness`,
  `Papers.arxiv_2201_11282.exists_rankDeficientC_precond_regime`,
  `Papers.arxiv_2201_11282.exists_posSemidefSingularA_regime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.11282v1`), Section 3, Example 3:
- Equality-constrained quadratic program  and Lagrangian `L(x, y, λ)` (lines
  517–527): `Papers.arxiv_2201_11282.saddleQPObj`, `Papers.arxiv_2201_11282.saddleQPObj_add`,
  `Papers.arxiv_2201_11282.IsSaddleQPFeasible`, `Papers.arxiv_2201_11282.saddleQPLagrangian`,
  `Papers.arxiv_2201_11282.saddleQPLagrangian_of_feasible`.
- Karush–Kuhn–Tucker stationarity `∇_x L = 0, ∇_y L = 0, ∇_λ L = 0` and reduction to `(1)` / `(2)`
  (lines 527–532): `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_x`,
  `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_y`,
  `Papers.arxiv_2201_11282.hasFDerivAt_saddleQPLagrangian_lam`,
  `Papers.arxiv_2201_11282.IsSaddleQPKKT`, `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_eqs`,
  `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.isSaddleQPKKT_iff_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.saddleQPObj_le_of_isSaddleQPKKT`,
  `Papers.arxiv_2201_11282.exists_isSaddleQPKKT_of_isLocalMinOn`,
  `Papers.arxiv_2201_11282.exists_isSaddleQPKKT_iff_isGlobalMin`,
  `Papers.arxiv_2201_11282.existsUnique_isSaddleQPKKT_of_posDef`.
- Degenerate CUTEr preconditioner regimes (`MOSARQP1`, `AUG2D`, `AUG2DC`, line 532):
  `Papers.arxiv_2201_11282.exists_rankDeficientC_precond_regime`,
  `Papers.arxiv_2201_11282.exists_posSemidefSingularA_regime`.

## Formalization Notes

None.
-/

public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2201_11282

open Matrix

/-! ### 1. Equality-Constrained Quadratic Program and Lagrangian -/

section ObjectiveAndFeasibility
variable {n m l : Type*}

/-- Objective function `(1 / 2) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x + q ⬝ᵥ y` of the equality-constrained
quadratic program in Section 3, Example 3 of `arXiv:2201.11282v1`. -/
noncomputable def saddleQPObj [Fintype n] [Fintype l] (A : Matrix n n ℝ) (r : n → ℝ) (q : l → ℝ)
    (x : n → ℝ) (y : l → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x + q ⬝ᵥ y

/-- Definitional unfolding of `Papers.arxiv_2201_11282.saddleQPObj`. -/
theorem saddleQPObj_def [Fintype n] [Fintype l] (A : Matrix n n ℝ) (r : n → ℝ) (q : l → ℝ)
    (x : n → ℝ) (y : l → ℝ) :
    saddleQPObj A r q x y = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x + q ⬝ᵥ y := by rfl

/-- Evaluating `Papers.arxiv_2201_11282.saddleQPObj` at `x = 0` reduces to the linear term `q ⬝ᵥ
y`. -/
@[simp, grind =]
theorem saddleQPObj_zero_left [Fintype n] [Fintype l] (A : Matrix n n ℝ) (r : n → ℝ)
    (q : l → ℝ) (y : l → ℝ) : saddleQPObj A r q 0 y = q ⬝ᵥ y := by
  rw [saddleQPObj_def, mulVec_zero, dotProduct_zero, mul_zero, dotProduct_zero, add_zero, zero_add]

/-- Evaluating `Papers.arxiv_2201_11282.saddleQPObj` at `y = 0` drops the `q ⬝ᵥ y` term. -/
@[simp, grind =]
theorem saddleQPObj_zero_right [Fintype n] [Fintype l] (A : Matrix n n ℝ) (r : n → ℝ)
    (q : l → ℝ) (x : n → ℝ) :
    saddleQPObj A r q x 0 = (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x := by
  rw [saddleQPObj_def, dotProduct_zero, add_zero]

/-- Evaluating `Papers.arxiv_2201_11282.saddleQPObj` at `(0, 0)` yields `0`. -/
theorem saddleQPObj_zero_zero [Fintype n] [Fintype l] (A : Matrix n n ℝ) (r : n → ℝ)
    (q : l → ℝ) : saddleQPObj A r q 0 0 = 0 := by
  rw [saddleQPObj_zero_left, dotProduct_zero]

/-- Exact second-order Taylor expansion of `Papers.arxiv_2201_11282.saddleQPObj` when `A` is
symmetric. -/
theorem saddleQPObj_add [Fintype n] [Fintype l] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (r : n → ℝ) (q : l → ℝ) (x dx : n → ℝ) (y dy : l → ℝ) :
    saddleQPObj A r q (x + dx) (y + dy) =
      saddleQPObj A r q x y + (A *ᵥ x + r) ⬝ᵥ dx + q ⬝ᵥ dy +
        (1 / 2 : ℝ) * (dx ⬝ᵥ (A *ᵥ dx)) := by
  have hcross₁ : x ⬝ᵥ (A *ᵥ dx) = (A *ᵥ x) ⬝ᵥ dx := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  have hcross₂ : dx ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) ⬝ᵥ dx := dotProduct_comm dx (A *ᵥ x)
  rw [saddleQPObj_def, saddleQPObj_def, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_add, dotProduct_add, add_dotProduct, hcross₁, hcross₂]
  ring

/-- Affine equality constraint `B *ᵥ x + Cᵀ *ᵥ y = b` of the quadratic program in Section 3,
Example 3 of `arXiv:2201.11282v1`. -/
def IsSaddleQPFeasible [Fintype n] [Fintype l] (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (b : m → ℝ) (x : n → ℝ) (y : l → ℝ) : Prop :=
  B *ᵥ x + Cᵀ *ᵥ y = b

/-- Definitional unfolding of `Papers.arxiv_2201_11282.IsSaddleQPFeasible`. -/
theorem isSaddleQPFeasible_def [Fintype n] [Fintype l] (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (b : m → ℝ) (x : n → ℝ) (y : l → ℝ) :
    IsSaddleQPFeasible B C b x y ↔ B *ᵥ x + Cᵀ *ᵥ y = b := by rfl

/-- Simp characterization of `Papers.arxiv_2201_11282.IsSaddleQPFeasible`. -/
@[simp, grind =]
theorem isSaddleQPFeasible_iff [Fintype n] [Fintype l] {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    {b : m → ℝ} {x : n → ℝ} {y : l → ℝ} :
    IsSaddleQPFeasible B C b x y ↔ B *ᵥ x + Cᵀ *ᵥ y = b := by rfl

/-- When `B` has full row rank, every `y : l → ℝ` admits a feasible partner `x : n → ℝ` solving
`Papers.arxiv_2201_11282.IsSaddleQPFeasible B C b x y`. -/
theorem exists_isSaddleQPFeasible_of_hasFullRowRank [Fintype n] [Fintype l] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) (C : Matrix l m ℝ) (b : m → ℝ) (y : l → ℝ) :
    ∃ x : n → ℝ, IsSaddleQPFeasible B C b x y := by
  obtain ⟨x, hx⟩ := hB.surjective_mulVec (b - Cᵀ *ᵥ y)
  exact ⟨x, by rw [isSaddleQPFeasible_iff, hx, sub_add_cancel]⟩

/-- Lagrangian `L(x, y, λ) = saddleQPObj A r q x y + λ ⬝ᵥ (B *ᵥ x + Cᵀ *ᵥ y - b)` of the
equality-constrained quadratic program in Section 3, Example 3 of `arXiv:2201.11282v1`. -/
noncomputable def saddleQPLagrangian [Fintype n] [Fintype m] [Fintype l]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) : ℝ :=
  saddleQPObj A r q x y + lam ⬝ᵥ (B *ᵥ x + Cᵀ *ᵥ y - b)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.saddleQPLagrangian`. -/
theorem saddleQPLagrangian_def [Fintype n] [Fintype m] [Fintype l]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    saddleQPLagrangian A B C r q b x y lam =
      saddleQPObj A r q x y + lam ⬝ᵥ (B *ᵥ x + Cᵀ *ᵥ y - b) := by rfl

/-- At zero multiplier `lam = 0`, `Papers.arxiv_2201_11282.saddleQPLagrangian` equals
`Papers.arxiv_2201_11282.saddleQPObj`. -/
@[simp, grind =]
theorem saddleQPLagrangian_zero_lam [Fintype n] [Fintype m] [Fintype l]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) (x : n → ℝ) (y : l → ℝ) :
    saddleQPLagrangian A B C r q b x y 0 = saddleQPObj A r q x y := by
  rw [saddleQPLagrangian_def, zero_dotProduct, add_zero]

/-- On feasible points `B *ᵥ x + Cᵀ *ᵥ y = b`, `Papers.arxiv_2201_11282.saddleQPLagrangian`
coincides with `Papers.arxiv_2201_11282.saddleQPObj` for every Lagrange multiplier `lam`. -/
theorem saddleQPLagrangian_of_feasible [Fintype n] [Fintype m] [Fintype l]
    (A : Matrix n n ℝ) {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (r : n → ℝ) (q : l → ℝ) {b : m → ℝ} {x : n → ℝ} {y : l → ℝ}
    (hfeas : IsSaddleQPFeasible B C b x y) (lam : m → ℝ) :
    saddleQPLagrangian A B C r q b x y lam = saddleQPObj A r q x y := by
  rw [saddleQPLagrangian_def, isSaddleQPFeasible_iff.mp hfeas, sub_self, dotProduct_zero, add_zero]

end ObjectiveAndFeasibility

/-! ### 2. Partial Fréchet Derivatives and KKT–Saddle Equivalence -/

section PartialFDerivAndKKT
variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]

private noncomputable def dotProductCLM₂ (ι : Type*) [Fintype ι] :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ι → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((ι → ℝ) →L[ℝ] ℝ)).toLinearMap.comp
      (dotProductBilin ℝ ℝ))

private lemma transpose_mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : ι → ℝ) (u : κ → ℝ) :
    (Mᵀ *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, mulVec_transpose]

private lemma hasFDerivAt_dotProduct_const_left {ι : Type*} [Fintype ι] (u x : ι → ℝ) :
    HasFDerivAt (fun x' : ι → ℝ ↦ u ⬝ᵥ x')
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ u)) x :=
  (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ u)).hasFDerivAt

private lemma hasFDerivAt_quadForm_any (A : Matrix n n ℝ) (x : n → ℝ) :
    HasFDerivAt (fun x' : n → ℝ ↦ x' ⬝ᵥ (A *ᵥ x'))
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ x + Aᵀ *ᵥ x))) x := by
  have hA_clm : HasFDerivAt (fun x' : n → ℝ ↦ A *ᵥ x')
      (LinearMap.toContinuousLinearMap A.mulVecLin) x :=
    (LinearMap.toContinuousLinearMap A.mulVecLin).hasFDerivAt
  have hbil := (dotProductCLM₂ n).hasFDerivAt_of_bilinear (hasFDerivAt_id x) hA_clm
  refine hbil.congr_fderiv ?_
  ext dx
  change x ⬝ᵥ (A *ᵥ dx) + dx ⬝ᵥ (A *ᵥ x) = (A *ᵥ x + Aᵀ *ᵥ x) ⬝ᵥ dx
  rw [← transpose_mulVec_dotProduct A x dx, dotProduct_comm dx (A *ᵥ x), add_dotProduct]
  ring

private lemma hasFDerivAt_saddleQPLagrangian_x_any
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    HasFDerivAt (fun x' ↦ saddleQPLagrangian A B C r q b x' y lam)
      (LinearMap.toContinuousLinearMap
        (dotProductBilin ℝ ℝ ((1 / 2 : ℝ) • (A *ᵥ x + Aᵀ *ᵥ x) + r + Bᵀ *ᵥ lam))) x := by
  have hquad := (hasFDerivAt_quadForm_any A x).const_smul (1 / 2 : ℝ)
  have hr := hasFDerivAt_dotProduct_const_left r x
  have hq := hasFDerivAt_const (𝕜 := ℝ) (q ⬝ᵥ y) x
  have hobj := (hquad.add hr).add hq
  have hB := (hasFDerivAt_dotProduct_const_left (Bᵀ *ᵥ lam) x).add
    (hasFDerivAt_const (𝕜 := ℝ) (lam ⬝ᵥ (Cᵀ *ᵥ y - b)) x)
  have hsum : HasFDerivAt (fun x' : n → ℝ ↦
      (((1 / 2 : ℝ) • (x' ⬝ᵥ (A *ᵥ x')) + r ⬝ᵥ x') + q ⬝ᵥ y) +
        ((Bᵀ *ᵥ lam) ⬝ᵥ x' + lam ⬝ᵥ (Cᵀ *ᵥ y - b))) _ x := hobj.add hB
  have hfun : (fun x' : n → ℝ ↦
      (((1 / 2 : ℝ) • (x' ⬝ᵥ (A *ᵥ x')) + r ⬝ᵥ x') + q ⬝ᵥ y) +
        ((Bᵀ *ᵥ lam) ⬝ᵥ x' + lam ⬝ᵥ (Cᵀ *ᵥ y - b))) =
      fun x' ↦ saddleQPLagrangian A B C r q b x' y lam := by
    ext x'
    rw [saddleQPLagrangian_def, saddleQPObj_def, smul_eq_mul, transpose_mulVec_dotProduct,
      ← dotProduct_add, add_sub_assoc]
  rw [← hfun]
  refine hsum.congr_fderiv ?_
  ext dx
  simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply,
    LinearMap.coe_toContinuousLinearMap', dotProductBilin_apply_apply, smul_eq_mul, add_dotProduct,
    smul_dotProduct]
  ring

/-- For every matrix `A` (even unsymmetric), `x' ↦ Papers.arxiv_2201_11282.saddleQPLagrangian A B
C r q b x' y lam` is everywhere Fréchet differentiable on `n → ℝ`. -/
theorem differentiable_saddleQPLagrangian_x
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    Differentiable ℝ (fun x' ↦ saddleQPLagrangian A B C r q b x' y lam) :=
  fun x ↦ (hasFDerivAt_saddleQPLagrangian_x_any A B C r q b x y lam).differentiableAt

/-- Partial Fréchet derivative of `Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to `x`
when `A` is symmetric: `dx ↦ (A *ᵥ x + r + Bᵀ *ᵥ lam) ⬝ᵥ dx`. -/
theorem hasFDerivAt_saddleQPLagrangian_x
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    HasFDerivAt (fun x' ↦ saddleQPLagrangian A B C r q b x' y lam)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ x + r + Bᵀ *ᵥ lam))) x := by
  refine (hasFDerivAt_saddleQPLagrangian_x_any A B C r q b x y lam).congr_fderiv ?_
  rw [hA.eq]
  congr 2
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Partial `fderiv` of `Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to `x` when `A`
is symmetric. -/
theorem fderiv_saddleQPLagrangian_x
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    fderiv ℝ (fun x' ↦ saddleQPLagrangian A B C r q b x' y lam) x =
      LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ x + r + Bᵀ *ᵥ lam)) :=
  (hasFDerivAt_saddleQPLagrangian_x hA B C r q b x y lam).fderiv

/-- Partial Fréchet derivative of `Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to
`y`: `dy ↦ (q + C *ᵥ lam) ⬝ᵥ dy`. -/
theorem hasFDerivAt_saddleQPLagrangian_y
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    HasFDerivAt (fun y' ↦ saddleQPLagrangian A B C r q b x y' lam)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (q + C *ᵥ lam))) y := by
  have hlin : HasFDerivAt (fun y' : l → ℝ ↦ (q + C *ᵥ lam) ⬝ᵥ y' +
      ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x + lam ⬝ᵥ (B *ᵥ x - b))) _ y :=
    (hasFDerivAt_dotProduct_const_left (q + C *ᵥ lam) y).add
      (hasFDerivAt_const ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x + lam ⬝ᵥ (B *ᵥ x - b)) y)
  have hfun : (fun y' : l → ℝ ↦ (q + C *ᵥ lam) ⬝ᵥ y' +
      ((1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) + r ⬝ᵥ x + lam ⬝ᵥ (B *ᵥ x - b))) =
      fun y' ↦ saddleQPLagrangian A B C r q b x y' lam := by
    ext y'
    rw [saddleQPLagrangian_def, saddleQPObj_def, add_dotProduct]
    have hC : (C *ᵥ lam) ⬝ᵥ y' = lam ⬝ᵥ (Cᵀ *ᵥ y') := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hC, dotProduct_sub, dotProduct_sub, dotProduct_add]
    ring
  rw [← hfun]
  exact hlin.congr_fderiv (add_zero _)

/-- `y' ↦ Papers.arxiv_2201_11282.saddleQPLagrangian A B C r q b x y' lam` is everywhere Fréchet
differentiable on `l → ℝ`. -/
theorem differentiable_saddleQPLagrangian_y
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) (x : n → ℝ) (lam : m → ℝ) :
    Differentiable ℝ (fun y' ↦ saddleQPLagrangian A B C r q b x y' lam) :=
  fun y ↦ (hasFDerivAt_saddleQPLagrangian_y A B C r q b x y lam).differentiableAt

/-- Partial `fderiv` of `Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to `y`. -/
theorem fderiv_saddleQPLagrangian_y
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    fderiv ℝ (fun y' ↦ saddleQPLagrangian A B C r q b x y' lam) y =
      LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (q + C *ᵥ lam)) :=
  (hasFDerivAt_saddleQPLagrangian_y A B C r q b x y lam).fderiv

/-- Partial Fréchet derivative of `Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to
`lam`: `dlam ↦ (B *ᵥ x + Cᵀ *ᵥ y - b) ⬝ᵥ dlam`. -/
theorem hasFDerivAt_saddleQPLagrangian_lam
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    HasFDerivAt (fun lam' ↦ saddleQPLagrangian A B C r q b x y lam')
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (B *ᵥ x + Cᵀ *ᵥ y - b))) lam := by
  have hlin : HasFDerivAt (fun lam' : m → ℝ ↦
      saddleQPObj A r q x y + (B *ᵥ x + Cᵀ *ᵥ y - b) ⬝ᵥ lam') _ lam :=
    (hasFDerivAt_const (saddleQPObj A r q x y) lam).add
      (hasFDerivAt_dotProduct_const_left (B *ᵥ x + Cᵀ *ᵥ y - b) lam)
  have hfun : (fun lam' : m → ℝ ↦ saddleQPObj A r q x y + (B *ᵥ x + Cᵀ *ᵥ y - b) ⬝ᵥ lam') =
      fun lam' ↦ saddleQPLagrangian A B C r q b x y lam' := by
    ext lam'
    rw [saddleQPLagrangian_def, dotProduct_comm]
  rw [← hfun]
  exact hlin.congr_fderiv (zero_add _)

/-- `lam' ↦ Papers.arxiv_2201_11282.saddleQPLagrangian A B C r q b x y lam'` is everywhere Fréchet
differentiable on `m → ℝ`. -/
theorem differentiable_saddleQPLagrangian_lam
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) (x : n → ℝ) (y : l → ℝ) :
    Differentiable ℝ (fun lam' ↦ saddleQPLagrangian A B C r q b x y lam') :=
  fun lam ↦ (hasFDerivAt_saddleQPLagrangian_lam A B C r q b x y lam).differentiableAt

/-- Partial `fderiv` of `Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to `lam`. -/
theorem fderiv_saddleQPLagrangian_lam
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    fderiv ℝ (fun lam' ↦ saddleQPLagrangian A B C r q b x y lam') lam =
      LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (B *ᵥ x + Cᵀ *ᵥ y - b)) :=
  (hasFDerivAt_saddleQPLagrangian_lam A B C r q b x y lam).fderiv

/-- Differential Karush–Kuhn–Tucker stationarity predicate for the equality-constrained quadratic
program in Section 3, Example 3 of `arXiv:2201.11282v1`: all three partial Fréchet derivatives of
`Papers.arxiv_2201_11282.saddleQPLagrangian` with respect to `x`, `y`, and `lam` vanish. -/
def IsSaddleQPKKT
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) : Prop :=
  fderiv ℝ (fun x' ↦ saddleQPLagrangian A B C r q b x' y lam) x = 0 ∧
    fderiv ℝ (fun y' ↦ saddleQPLagrangian A B C r q b x y' lam) y = 0 ∧
    fderiv ℝ (fun lam' ↦ saddleQPLagrangian A B C r q b x y lam') lam = 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.IsSaddleQPKKT`. -/
theorem isSaddleQPKKT_def
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    IsSaddleQPKKT A B C r q b x y lam ↔
      fderiv ℝ (fun x' ↦ saddleQPLagrangian A B C r q b x' y lam) x = 0 ∧
        fderiv ℝ (fun y' ↦ saddleQPLagrangian A B C r q b x y' lam) y = 0 ∧
        fderiv ℝ (fun lam' ↦ saddleQPLagrangian A B C r q b x y lam') lam = 0 := by rfl

private lemma toContinuousLinearMap_dotProductBilin_eq_zero_iff {ι : Type*} [Fintype ι]
    {v : ι → ℝ} :
    LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ v) = 0 ↔ v = 0 := by
  rw [map_eq_zero_iff _ (LinearEquiv.injective _), LinearMap.ext_iff]
  simp only [dotProductBilin_apply_apply, LinearMap.zero_apply, dotProduct_eq_zero_iff]

/-- Every KKT triple `(x, y, lam)` satisfies the primal equality constraint
`Papers.arxiv_2201_11282.IsSaddleQPFeasible B C b x y`. -/
theorem IsSaddleQPKKT.isSaddleQPFeasible
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    {r : n → ℝ} {q : l → ℝ} {b : m → ℝ} {x : n → ℝ} {y : l → ℝ} {lam : m → ℝ}
    (hkkt : IsSaddleQPKKT A B C r q b x y lam) :
    IsSaddleQPFeasible B C b x y := by
  have h3 := hkkt.2.2
  rw [fderiv_saddleQPLagrangian_lam, toContinuousLinearMap_dotProductBilin_eq_zero_iff,
    sub_eq_zero] at h3
  exact h3

/-- For symmetric `A`, `Papers.arxiv_2201_11282.IsSaddleQPKKT` is equivalent to the coupled linear
system `A *ᵥ x + Bᵀ *ᵥ lam = -r`, `B *ᵥ x + Cᵀ *ᵥ y = b`, and `C *ᵥ lam = -q`. -/
theorem isSaddleQPKKT_iff_eqs
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    IsSaddleQPKKT A B C r q b x y lam ↔
      A *ᵥ x + Bᵀ *ᵥ lam = -r ∧ B *ᵥ x + Cᵀ *ᵥ y = b ∧ C *ᵥ lam = -q := by
  rw [isSaddleQPKKT_def, fderiv_saddleQPLagrangian_x hA, fderiv_saddleQPLagrangian_y,
    fderiv_saddleQPLagrangian_lam, toContinuousLinearMap_dotProductBilin_eq_zero_iff,
    toContinuousLinearMap_dotProductBilin_eq_zero_iff,
    toContinuousLinearMap_dotProductBilin_eq_zero_iff, sub_eq_zero]
  have hx_iff : A *ᵥ x + r + Bᵀ *ᵥ lam = 0 ↔ A *ᵥ x + Bᵀ *ᵥ lam = -r := by
    rw [show A *ᵥ x + r + Bᵀ *ᵥ lam = (A *ᵥ x + Bᵀ *ᵥ lam) + r by abel, add_eq_zero_iff_eq_neg]
  have hy_iff : q + C *ᵥ lam = 0 ↔ C *ᵥ lam = -q := by
    rw [add_comm, add_eq_zero_iff_eq_neg]
  rw [hx_iff, hy_iff]
  tauto

/-- **Main KKT–Saddle Equivalence**: for symmetric `A`, `(x, y, lam)` satisfies the differential KKT
conditions `Papers.arxiv_2201_11282.IsSaddleQPKKT` if and only if `Matrix.vec3 x lam y` solves the
symmetric 3×3 block saddle-point system `Papers.arxiv_2201_11282.threeBlockSaddleMatrix A B C *ᵥ
Matrix.vec3 x lam y = Matrix.vec3 (-r) b (-q)`. -/
theorem isSaddleQPKKT_iff_threeBlockSaddleMatrix
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    IsSaddleQPKKT A B C r q b x y lam ↔
      threeBlockSaddleMatrix A B C *ᵥ vec3 x lam y = vec3 (-r) b (-q) := by
  rw [isSaddleQPKKT_iff_eqs hA, threeBlockSaddleMatrix_mulVec_vec3, vec3_ext_iff]

/-- **Sign-Flipped KKT–Saddle Equivalence**: for symmetric `A`, `(x, y, lam)` satisfies
`Papers.arxiv_2201_11282.IsSaddleQPKKT` if and only if `Matrix.vec3 x lam y` solves the
unsymmetric 3×3 block saddle-point system `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix A
B C *ᵥ Matrix.vec3 x lam y = Matrix.vec3 (-r) (-b) (-q)`. -/
theorem isSaddleQPKKT_iff_unsymmThreeBlockSaddleMatrix
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ)
    (x : n → ℝ) (y : l → ℝ) (lam : m → ℝ) :
    IsSaddleQPKKT A B C r q b x y lam ↔
      unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 x lam y = vec3 (-r) (-b) (-q) := by
  rw [isSaddleQPKKT_iff_threeBlockSaddleMatrix hA, threeBlockSaddleMatrix_mulVec_eq_iff]

end PartialFDerivAndKKT

/-! ### 3. Global Optimality, Uniqueness, and Degenerate Preconditioner Regimes -/

section OptimalityAndUniqueness
variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]

/-- Exact objective difference formula around any KKT point `(x, y, lam)`: for symmetric `A` and
every feasible point `(x', y')`,
`saddleQPObj A r q x' y' - saddleQPObj A r q x y = (1 / 2) * ((x' - x) ⬝ᵥ (A *ᵥ (x' - x)))`. -/
theorem saddleQPObj_sub_of_isSaddleQPKKT
    {A : Matrix n n ℝ} (hA : A.IsSymm) {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    {r : n → ℝ} {q : l → ℝ} {b : m → ℝ} {x x' : n → ℝ} {y y' : l → ℝ} {lam : m → ℝ}
    (hkkt : IsSaddleQPKKT A B C r q b x y lam)
    (hfeas' : IsSaddleQPFeasible B C b x' y') :
    saddleQPObj A r q x' y' - saddleQPObj A r q x y =
      (1 / 2 : ℝ) * ((x' - x) ⬝ᵥ (A *ᵥ (x' - x))) := by
  obtain ⟨hx_eq, hfeas, hy_eq⟩ := (isSaddleQPKKT_iff_eqs hA B C r q b x y lam).mp hkkt
  rw [isSaddleQPFeasible_iff] at hfeas'
  have hadd := saddleQPObj_add hA r q x (x' - x) y (y' - y)
  rw [add_sub_cancel, add_sub_cancel] at hadd
  have hAxr : A *ᵥ x + r = -(Bᵀ *ᵥ lam) := by
    ext i; have hi := congrFun hx_eq i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  have hq_lam : q = -(C *ᵥ lam) := by
    ext k; have hk := congrFun hy_eq k
    simp only [Pi.neg_apply] at hk ⊢; linarith
  have hnull : B *ᵥ (x' - x) + Cᵀ *ᵥ (y' - y) = 0 := by
    ext j
    have hj' := congrFun hfeas' j
    have hj := congrFun hfeas j
    simp only [mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj' hj ⊢
    linarith
  have hlin0 : (A *ᵥ x + r) ⬝ᵥ (x' - x) + q ⬝ᵥ (y' - y) = 0 := by
    rw [hAxr, hq_lam, neg_dotProduct, neg_dotProduct, transpose_mulVec_dotProduct]
    have hC : (C *ᵥ lam) ⬝ᵥ (y' - y) = lam ⬝ᵥ (Cᵀ *ᵥ (y' - y)) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hC, ← neg_add, ← dotProduct_add, hnull, dotProduct_zero, neg_zero]
  linarith

/-- **Global Optimality of KKT Points**: if `A` is positive semidefinite and `(x, y, lam)` satisfies
`Papers.arxiv_2201_11282.IsSaddleQPKKT A B C r q b x y lam`, then `(x, y)` is feasible and
globally minimizes `Papers.arxiv_2201_11282.saddleQPObj A r q` over all feasible pairs `(x', y')`.
-/
theorem saddleQPObj_le_of_isSaddleQPKKT
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    {r : n → ℝ} {q : l → ℝ} {b : m → ℝ} {x : n → ℝ} {y : l → ℝ} {lam : m → ℝ}
    (hkkt : IsSaddleQPKKT A B C r q b x y lam) :
    IsSaddleQPFeasible B C b x y ∧
      ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
        saddleQPObj A r q x y ≤ saddleQPObj A r q x' y' := by
  refine ⟨hkkt.isSaddleQPFeasible, fun x' y' hfeas' ↦ ?_⟩
  have hsub := saddleQPObj_sub_of_isSaddleQPKKT hA.isHermitian.isSymm hkkt hfeas'
  have hnn : 0 ≤ (x' - x) ⬝ᵥ (A *ᵥ (x' - x)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x' - x)
  linarith

/-- **Strict Optimality in `x` under Positive-Definite `A`**: if `A` is positive definite and `(x,
y, lam)` satisfies `Papers.arxiv_2201_11282.IsSaddleQPKKT`, then every feasible `(x', y')` with
`x' ≠ x` has strictly larger objective value. -/
theorem saddleQPObj_lt_of_isSaddleQPKKT
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    {r : n → ℝ} {q : l → ℝ} {b : m → ℝ} {x x' : n → ℝ} {y y' : l → ℝ} {lam : m → ℝ}
    (hkkt : IsSaddleQPKKT A B C r q b x y lam)
    (hfeas' : IsSaddleQPFeasible B C b x' y') (hx : x' ≠ x) :
    saddleQPObj A r q x y < saddleQPObj A r q x' y' := by
  have hsub := saddleQPObj_sub_of_isSaddleQPKKT hA.isHermitian.isSymm hkkt hfeas'
  have hpos : 0 < (x' - x) ⬝ᵥ (A *ᵥ (x' - x)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hx)
  linarith

/-- When `A` is positive definite and `C` has full row rank, `(x, y)` is the strict unique global
minimizer on the feasible set for any KKT triple `(x, y, lam)`: every distinct feasible pair
`(x', y') ≠ (x, y)` satisfies `saddleQPObj A r q x y < saddleQPObj A r q x' y'`. -/
theorem saddleQPObj_lt_of_isSaddleQPKKT_of_ne
    {A : Matrix n n ℝ} (hA : A.PosDef) {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hC : C.HasFullRowRank)
    {r : n → ℝ} {q : l → ℝ} {b : m → ℝ} {x x' : n → ℝ} {y y' : l → ℝ} {lam : m → ℝ}
    (hkkt : IsSaddleQPKKT A B C r q b x y lam)
    (hfeas' : IsSaddleQPFeasible B C b x' y') (hne : (x', y') ≠ (x, y)) :
    saddleQPObj A r q x y < saddleQPObj A r q x' y' := by
  refine saddleQPObj_lt_of_isSaddleQPKKT hA hkkt hfeas' fun hx ↦ hne ?_
  have hfeas := hkkt.isSaddleQPFeasible
  rw [isSaddleQPFeasible_iff] at hfeas hfeas'
  rw [hx] at hfeas'
  have hCT : Cᵀ *ᵥ y' = Cᵀ *ᵥ y := add_left_cancel (hfeas'.trans hfeas.symm)
  exact Prod.ext hx (hC.transpose_mulVec_injective hCT)

/-- **Karush–Kuhn–Tucker Necessary Condition**: for any symmetric `A` and any matrices `B`, `C`,
every local minimizer `(x, y)` of `Papers.arxiv_2201_11282.saddleQPObj A r q` on the affine
feasible set `{p | Papers.arxiv_2201_11282.IsSaddleQPFeasible B C b p.1 p.2}` admits a Lagrange
multiplier `lam : m → ℝ` satisfying `Papers.arxiv_2201_11282.IsSaddleQPKKT A B C r q b x y lam`.
-/
theorem exists_isSaddleQPKKT_of_isLocalMinOn
    {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) (x : n → ℝ) (y : l → ℝ)
    (hfeas : IsSaddleQPFeasible B C b x y)
    (hmin : IsLocalMinOn (fun p : (n → ℝ) × (l → ℝ) ↦ saddleQPObj A r q p.1 p.2)
      {p | IsSaddleQPFeasible B C b p.1 p.2} (x, y)) :
    ∃ lam : m → ℝ, IsSaddleQPKKT A B C r q b x y lam := by
  have hdir : ∀ (dx : n → ℝ) (dy : l → ℝ), B *ᵥ dx + Cᵀ *ᵥ dy = 0 →
      (A *ᵥ x + r) ⬝ᵥ dx + q ⬝ᵥ dy = 0 := by
    intro dx dy hnull
    let γ : ℝ → (n → ℝ) × (l → ℝ) := fun t ↦ (x + t • dx, y + t • dy)
    have hγ_cont : Continuous γ :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))
    have hγ0 : γ 0 = (x, y) := by simp [γ]
    have hγ_mem : ∀ t : ℝ, γ t ∈ {p : (n → ℝ) × (l → ℝ) | IsSaddleQPFeasible B C b p.1 p.2} := by
      intro t
      rw [Set.mem_ofPred_eq, isSaddleQPFeasible_iff]
      ext j
      have hj := congrFun (isSaddleQPFeasible_iff.mp hfeas) j
      have hn := congrFun hnull j
      simp only [γ, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hj hn ⊢
      linear_combination hj + t * hn
    have htend : Filter.Tendsto γ (𝓝 (0 : ℝ))
        (𝓝[{p | IsSaddleQPFeasible B C b p.1 p.2}] (x, y)) := by
      rw [← hγ0]
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hγ_cont.continuousAt (Filter.Eventually.of_forall hγ_mem)
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        saddleQPObj A r q x y ≤ saddleQPObj A r q (x + t • dx) (y + t • dy) :=
      htend.eventually hmin
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set S : ℝ := (A *ᵥ x + r) ⬝ᵥ dx + q ⬝ᵥ dy
    set Q : ℝ := (1 / 2 : ℝ) * (dx ⬝ᵥ (A *ᵥ dx))
    have hpoly : ∀ t : ℝ, |t| < ε → 0 ≤ t * S + t ^ 2 * Q := by
      intro t ht
      have hle := hball (by simpa [Real.dist_eq] using ht)
      have hadd := saddleQPObj_add hA r q x (t • dx) y (t • dy)
      rw [dotProduct_smul, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hadd
      have hrew : saddleQPObj A r q (x + t • dx) (y + t • dy) - saddleQPObj A r q x y =
          t * S + t ^ 2 * Q := by
        simp only [S, Q]; linarith
      linarith
    by_contra hS_ne
    rcases lt_or_gt_of_ne hS_ne with hS_neg | hS_pos
    · set δ : ℝ := min (ε / 2) ((-S) / (2 * (|Q| + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
      have hδ_lt : |δ| < ε := by
        rw [abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδQ : δ * Q ≤ δ * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) hδ_pos.le
      have hδ_bound : δ * (|Q| + 1) ≤ (-S) / 2 := by
        have hle : δ ≤ (-S) / (2 * (|Q| + 1)) := min_le_right _ _
        have hpos_den : 0 < |Q| + 1 := by positivity
        calc δ * (|Q| + 1) ≤ ((-S) / (2 * (|Q| + 1))) * (|Q| + 1) :=
              mul_le_mul_of_nonneg_right hle hpos_den.le
          _ = (-S) / 2 := by field_simp
      have hneg : δ * S + δ ^ 2 * Q < 0 := by
        have h1 : S + δ * Q < 0 := by nlinarith [abs_nonneg Q]
        have h2 : δ * S + δ ^ 2 * Q = δ * (S + δ * Q) := by ring
        rw [h2]
        exact mul_neg_of_pos_of_neg hδ_pos h1
      linarith [hpoly δ hδ_lt]
    · set δ : ℝ := min (ε / 2) (S / (2 * (|Q| + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hS_pos (by positivity))
      have hδ_lt : |-δ| < ε := by
        rw [abs_neg, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδQ : δ * Q ≤ δ * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) hδ_pos.le
      have hδ_bound : δ * (|Q| + 1) ≤ S / 2 := by
        have hle : δ ≤ S / (2 * (|Q| + 1)) := min_le_right _ _
        have hpos_den : 0 < |Q| + 1 := by positivity
        calc δ * (|Q| + 1) ≤ (S / (2 * (|Q| + 1))) * (|Q| + 1) :=
              mul_le_mul_of_nonneg_right hle hpos_den.le
          _ = S / 2 := by field_simp
      have hneg : (-δ) * S + (-δ) ^ 2 * Q < 0 := by
        have h1 : -S + δ * Q < 0 := by nlinarith [abs_nonneg Q]
        have h2 : (-δ) * S + (-δ) ^ 2 * Q = δ * (-S + δ * Q) := by ring
        rw [h2]
        exact mul_neg_of_pos_of_neg hδ_pos h1
      linarith [hpoly (-δ) hδ_lt]
  let Φ : (m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (n ⊕ l) :=
    { toFun := fun lam ↦ WithLp.toLp 2 (Sum.elim (Bᵀ *ᵥ lam) (C *ᵥ lam))
      map_add' := fun u v ↦ by
        ext (i | k) <;> simp [mulVec_add]
      map_smul' := fun c u ↦ by
        ext (i | k) <;> simp [mulVec_smul] }
  let K : Submodule ℝ (EuclideanSpace ℝ (n ⊕ l)) := LinearMap.range Φ
  let g : EuclideanSpace ℝ (n ⊕ l) := WithLp.toLp 2 (Sum.elim (-(A *ᵥ x + r)) (-q))
  have hg_mem : g ∈ Kᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    let dx : n → ℝ := fun i ↦ v.ofLp (Sum.inl i)
    let dy : l → ℝ := fun k ↦ v.ofLp (Sum.inr k)
    have hv_eq : Sum.elim dx dy = v.ofLp := Sum.elim_comp_inl_inr v.ofLp
    have hnull : B *ᵥ dx + Cᵀ *ᵥ dy = 0 := by
      rw [← dotProduct_eq_zero_iff]
      intro lam
      have horth : ⟪Φ lam, v⟫_ℝ = 0 := (Submodule.mem_orthogonal K v).mp hv _ ⟨lam, rfl⟩
      have hinner : ⟪Φ lam, v⟫_ℝ = (Bᵀ *ᵥ lam) ⬝ᵥ dx + (C *ᵥ lam) ⬝ᵥ dy := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ← hv_eq]
        change Sum.elim (Bᵀ *ᵥ lam) (C *ᵥ lam) ⬝ᵥ Sum.elim dx dy = _
        rw [sumElim_dotProduct_sumElim]
      have hB : (Bᵀ *ᵥ lam) ⬝ᵥ dx = lam ⬝ᵥ (B *ᵥ dx) := transpose_mulVec_dotProduct B lam dx
      have hC : (C *ᵥ lam) ⬝ᵥ dy = lam ⬝ᵥ (Cᵀ *ᵥ dy) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [dotProduct_comm, dotProduct_add, ← hB, ← hC, ← hinner, horth]
    have h0 := hdir dx dy hnull
    have hvg : ⟪v, g⟫_ℝ = -((A *ᵥ x + r) ⬝ᵥ dx + q ⬝ᵥ dy) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hv_eq]
      change Sum.elim (-(A *ᵥ x + r)) (-q) ⬝ᵥ Sum.elim dx dy = _
      rw [sumElim_dotProduct_sumElim, neg_dotProduct, neg_dotProduct, neg_add]
    rw [hvg, h0, neg_zero]
  rw [K.orthogonal_orthogonal] at hg_mem
  obtain ⟨lam, hlam⟩ := hg_mem
  refine ⟨lam, (isSaddleQPKKT_iff_eqs hA B C r q b x y lam).mpr
    ⟨?_, isSaddleQPFeasible_iff.mp hfeas, ?_⟩⟩
  · ext i
    have hi := congrFun (congrArg WithLp.ofLp hlam) (Sum.inl i)
    simp only [Φ, g, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl,
      Pi.neg_apply, Pi.add_apply] at hi ⊢
    linarith
  · ext k
    have hk := congrFun (congrArg WithLp.ofLp hlam) (Sum.inr k)
    simp only [Φ, g, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inr] at hk
    exact hk

/-- **Necessary and Sufficient KKT Optimality for Convex QPs**: when `A` is positive semidefinite,
a pair `(x, y)` admits a KKT multiplier `lam` if and only if `(x, y)` is feasible and globally
minimizes `Papers.arxiv_2201_11282.saddleQPObj A r q` over all feasible points. -/
theorem exists_isSaddleQPKKT_iff_isGlobalMin
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) (x : n → ℝ) (y : l → ℝ) :
    (∃ lam : m → ℝ, IsSaddleQPKKT A B C r q b x y lam) ↔
      (IsSaddleQPFeasible B C b x y ∧
        ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
          saddleQPObj A r q x y ≤ saddleQPObj A r q x' y') := by
  refine ⟨fun ⟨lam, hkkt⟩ ↦ saddleQPObj_le_of_isSaddleQPKKT hA hkkt, fun ⟨hfeas, hmin⟩ ↦ ?_⟩
  have hminOn : IsMinOn (fun p : (n → ℝ) × (l → ℝ) ↦ saddleQPObj A r q p.1 p.2)
      {p | IsSaddleQPFeasible B C b p.1 p.2} (x, y) := fun p hp ↦ hmin p.1 p.2 hp
  exact exists_isSaddleQPKKT_of_isLocalMinOn hA.isHermitian.isSymm B C r q b x y hfeas
    hminOn.isLocalMinOn

/-- **Unique KKT Solvability and Global Optimality**: when `A` is positive definite and `B`, `C`
have full row rank, there exists a unique triple `(x, y, lam)` satisfying
`Papers.arxiv_2201_11282.IsSaddleQPKKT A B C r q b x y lam`, and `(x, y)` is a global minimizer of
`Papers.arxiv_2201_11282.saddleQPObj A r q` on the feasible set. -/
theorem existsUnique_isSaddleQPKKT_of_posDef
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) :
    ∃! p : (n → ℝ) × (l → ℝ) × (m → ℝ),
      IsSaddleQPKKT A B C r q b p.1 p.2.1 p.2.2 ∧
        IsSaddleQPFeasible B C b p.1 p.2.1 ∧
        ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
          saddleQPObj A r q p.1 p.2.1 ≤ saddleQPObj A r q x' y' := by
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_threeBlockSaddleMatrix_mulVec hA hB hC (vec3 (-r) b (-q))
  let x₀ : n → ℝ := fun i ↦ u (Sum.inl (Sum.inl i))
  let lam₀ : m → ℝ := fun j ↦ u (Sum.inl (Sum.inr j))
  let y₀ : l → ℝ := fun k ↦ u (Sum.inr k)
  have hu_eq : vec3 x₀ lam₀ y₀ = u := vec3_surjective u
  have hkkt₀ : IsSaddleQPKKT A B C r q b x₀ y₀ lam₀ := by
    rw [isSaddleQPKKT_iff_threeBlockSaddleMatrix hsymm, hu_eq]
    exact hu
  obtain ⟨hfeas₀, hopt₀⟩ := saddleQPObj_le_of_isSaddleQPKKT hA.posSemidef hkkt₀
  refine ⟨(x₀, y₀, lam₀), ⟨hkkt₀, hfeas₀, hopt₀⟩, fun ⟨x, y, lam⟩ ⟨hkkt, _, _⟩ ↦ ?_⟩
  have hvec : vec3 x lam y = vec3 x₀ lam₀ y₀ := by
    rw [hu_eq]
    exact hu_uniq (vec3 x lam y) ((isSaddleQPKKT_iff_threeBlockSaddleMatrix hsymm B C r q b
      x y lam).mp hkkt)
  obtain ⟨rfl, rfl, rfl⟩ := vec3_ext_iff.mp hvec
  rfl

/-- Under `A.PosDef`, `B.HasFullRowRank`, and `C.HasFullRowRank`, the equality-constrained
quadratic program admits a unique global minimizer `(x, y)` on the feasible set. -/
theorem existsUnique_isGlobalMin_saddleQPObj_of_posDef
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (r : n → ℝ) (q : l → ℝ) (b : m → ℝ) :
    ∃! xy : (n → ℝ) × (l → ℝ),
      IsSaddleQPFeasible B C b xy.1 xy.2 ∧
        ∀ (x' : n → ℝ) (y' : l → ℝ), IsSaddleQPFeasible B C b x' y' →
          saddleQPObj A r q xy.1 xy.2 ≤ saddleQPObj A r q x' y' := by
  obtain ⟨⟨x₀, y₀, lam₀⟩, ⟨hkkt₀, hfeas₀, hopt₀⟩, _⟩ :=
    existsUnique_isSaddleQPKKT_of_posDef hA hB hC r q b
  refine ⟨(x₀, y₀), ⟨hfeas₀, hopt₀⟩, fun ⟨x, y⟩ ⟨hfeas, hopt⟩ ↦ ?_⟩
  by_contra hne
  have hlt := saddleQPObj_lt_of_isSaddleQPKKT_of_ne hA hC hkkt₀ hfeas hne
  linarith [hopt x₀ y₀ hfeas₀]

end OptimalityAndUniqueness

section DegenerateRegimes

/-- Non-trivial `Fin 2` KKT benchmark witness: explicit SPD `A`, full-row-rank `B` and `C`, and
nonzero vectors `(x, y, lam)` satisfying `Papers.arxiv_2201_11282.IsSaddleQPKKT A B C r q b x y
lam`. -/
theorem exists_fin_two_saddleQPKKT_witness :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (r q b x y lam : Fin 2 → ℝ),
      A.PosDef ∧ B.HasFullRowRank ∧ C.HasFullRowRank ∧
        x ≠ 0 ∧ y ≠ 0 ∧ lam ≠ 0 ∧
        IsSaddleQPKKT A B C r q b x y lam := by
  let oneMat : Matrix (Fin 2) (Fin 2) ℝ := 1
  have h1 : oneMat.HasFullRowRank :=
    hasFullRowRank_iff_surjective_mulVec.mpr fun v ↦ ⟨v, one_mulVec v⟩
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  refine ⟨oneMat, oneMat, oneMat, -(2 • v), -v, 2 • v, v, v, v,
    PosDef.one, h1, h1, hv, hv, hv, ?_⟩
  rw [isSaddleQPKKT_iff_eqs PosDef.one.isHermitian.isSymm]
  simp only [oneMat, transpose_one, one_mulVec, neg_neg]
  refine ⟨?_, ?_, trivial⟩ <;> (ext i; simp [v]; ring)

/-- Concrete `Fin 2` witness for the rank-deficient `C` regime (`MOSARQP1` in Section 3, Example 3,
line 532): `A` is symmetric positive definite, `B` has full row rank, and `C ≠ 0` lacks full row
rank, so `schurComplement2 A B C` is positive semidefinite and singular, both
`blockDiagPrecond2 A B C` and `xieLiPrecond1 A B C` are singular, whereas
`blockDiagPrecond1 A B C α β` remains invertible for all `0 < α` and `0 ≤ β`. -/
theorem exists_rankDeficientC_precond_regime :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ B.HasFullRowRank ∧ C ≠ 0 ∧ ¬ C.HasFullRowRank ∧
        (schurComplement2 A B C).PosSemidef ∧
        ¬ IsUnit (schurComplement2 A B C) ∧
        ¬ IsUnit (blockDiagPrecond2 A B C) ∧
        ¬ IsUnit (xieLiPrecond1 A B C) ∧
        ∀ α β : ℝ, 0 < α → 0 ≤ β → IsUnit (blockDiagPrecond1 A B C α β) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hA : A.PosDef := PosDef.one
  have hB : B.HasFullRowRank :=
    hasFullRowRank_iff_surjective_mulVec.mpr fun v ↦ ⟨v, one_mulVec v⟩
  have hC_ne : C ≠ 0 := by
    intro h0
    have h00 : C 0 0 = 0 := by rw [h0]; rfl
    simp [C] at h00
  have hC_not : ¬ C.HasFullRowRank := by
    intro hC
    obtain ⟨v, hv⟩ := hC.surjective_mulVec (fun _ ↦ (1 : ℝ))
    have h1 := congrFun hv 1
    simp [C, mulVec, dotProduct] at h1
  obtain ⟨hS₂_psd, hS₂_sing, hPD₂_sing, hP₁_sing⟩ :=
    schurComplement2_posSemidef_and_singular_of_not_hasFullRowRank hA hB hC_not
  exact ⟨A, B, C, hA, hB, hC_ne, hC_not, hS₂_psd, hS₂_sing, hPD₂_sing, hP₁_sing,
    fun α β hα hβ ↦ isUnit_blockDiagPrecond1 hA B C hα hβ⟩

/-- Concrete `Fin 2` witness for the singular positive-semidefinite `A` regime (`AUG2D` and
`AUG2DC` in Section 3, Example 3, line 532): `A ≠ 0` is symmetric positive semidefinite without
being positive definite, and neither `A` nor its diagonal part `diagonal (diag A)` is invertible. -/
theorem exists_posSemidefSingularA_regime :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ A.IsSymm ∧ A.PosSemidef ∧ ¬ A.PosDef ∧
        ¬ IsUnit A ∧ ¬ IsUnit (diagonal (diag A)) := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := by rw [h0]; rfl
    simp [A, d] at h00
  have hA_symm : A.IsSymm := isSymm_diagonal d
  have hA_psd : A.PosSemidef := by
    refine PosSemidef.diagonal ?_
    intro i
    fin_cases i <;> simp [d]
  have hdet0 : A.det = 0 := by
    simp [A, d, det_diagonal, Fin.prod_univ_two]
  have hA_sing : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  have hA_not_pd : ¬ A.PosDef := fun hpd ↦ hA_sing hpd.isUnit
  have hdiag_eq : diagonal (diag A) = A := by
    ext i j
    simp [A, diagonal_apply]
  exact ⟨A, hA_ne, hA_symm, hA_psd, hA_not_pd, hA_sing, by rwa [hdiag_eq]⟩

end DegenerateRegimes

end Papers.arxiv_2201_11282

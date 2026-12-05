module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, "On an eigenvalue property
   of Summation-By-Parts operators", arXiv:2201.01193v1, https://arxiv.org/abs/2201.01193v1.
   Original paper copyright (c) 2022 Viktor Linders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01193.Counterexample

import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Purely Imaginary Eigenvalues, $H$-Normality, and Grid-Monomial Orthogonality

Spectral structure of inflow-penalized Summation-By-Parts operators
$\tilde{D}_+ = D_+ + H^{-1} \mathbf{p}_0 \mathbf{p}_0^\top$ from Section 3 of V. Linders,
*On an eigenvalue property of Summation-By-Parts operators* (`arXiv:2201.01193`):

1. **Complex quadratic forms for real PSD/PD matrices**: real-valuedness,
   nonnegativity, and kernel characterization for `M.PosSemidef`, and strict positivity on nonzero
   complex vectors for `H.PosDef`.
2. **Weighted $H$-inner product, $H$-norm, and $H$-orthonormal subspace bases**:
   `SBPOperator.innerH`, `SBPOperator.normH`, sesquilinearity, conjugate symmetry, positive
   definiteness, and `SBPOperator.exists_orthonormalH_basis`.
3. **Right half-plane bound, kernel characterization, and imaginary spectrum**
   (`\label{lemma:zeros}`, line 217): $\mathrm{Re}(\lambda) \ge 0$ with equality iff
   $\mathbf{p}_0^\top \mathbf{w} = \mathbf{p}_n^\top \mathbf{w} = 0$ and
   $S \mathbf{w} = \mathbf{0}$, existence of imaginary eigenpairs when `¬ op.HasEigenvalueProperty`,
   and even cardinality of purely imaginary eigenvalues under `op.IsNullspaceConsistent`.
4. **$H$-normality of purely imaginary eigenvalues** (`\label{lemma:normal}`):
   `SBPOperator.IsNormalEigenvalue` and `SBPOperator.isNormalEigenvalue_of_re_eq_zero`.
5. **Grid-monomial $H$-orthogonality and sharpness** (`\label{lemma:grid_orthogonal}`):
   $\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$ for $0 \le j \le q$ under nullspace consistency,
   unconditional orthogonality for $j + 1 \le q$, a $3 \times 3$ sharpness counterexample
   `nonNullspaceConsistentSBP` without nullspace consistency, and $6 \times 6$ non-vacuity on
   `counterexampleSBP`.

## Main declarations

- `Papers.arxiv_2201_01193` (complex quadratic forms):
  `PosSemidef.im_star_dotProduct_map_mulVec`,
  `PosSemidef.star_dotProduct_map_mulVec_eq_ofReal_re`,
  `PosSemidef.re_star_dotProduct_map_mulVec_nonneg`,
  `PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff`,
  `PosSemidef.star_dotProduct_map_mulVec_eq_zero_iff`,
  `PosDef.im_star_dotProduct_map_mulVec`,
  `PosDef.re_star_dotProduct_map_mulVec_nonneg`,
  `PosDef.re_star_dotProduct_map_mulVec_eq_zero_iff`,
  `PosDef.star_dotProduct_map_mulVec_eq_zero_iff`,
  `PosDef.re_star_dotProduct_map_mulVec_pos_iff`.
- `Papers.arxiv_2201_01193` (spectral structure): `SBPOperator.innerH`, `SBPOperator.innerH_def`,
  `SBPOperator.normH`, `SBPOperator.normH_def`, `SBPOperator.innerH_comm_star`,
  `SBPOperator.innerH_star_star`, `SBPOperator.innerH_ofReal`, `SBPOperator.im_innerH_self`,
  `SBPOperator.innerH_self_eq_ofReal_re`, `SBPOperator.re_innerH_self_nonneg`,
  `SBPOperator.re_innerH_self_pos_iff`, `SBPOperator.re_innerH_self_eq_zero_iff`,
  `SBPOperator.innerH_self_eq_zero_iff`, `SBPOperator.normH_nonneg`, `SBPOperator.normH_pos_iff`,
  `SBPOperator.normH_eq_zero_iff`, `SBPOperator.sq_normH`, `SBPOperator.ofReal_sq_normH`,
  `SBPOperator.normH_star`, `SBPOperator.exists_orthonormalH_basis`,
  `SBPOperator.sum_innerH_smul_of_orthonormalH`, `SBPOperator.re_nonneg_of_isComplexEigenpair`,
  `SBPOperator.re_eq_zero_iff_of_isComplexEigenpair`,
  `SBPOperator.re_nonneg_and_eq_zero_iff_of_isComplexEigenpair`,
  `SBPOperator.exists_imaginary_eigenpair_of_not_hasEigenvalueProperty`,
  `SBPOperator.exists_nonzero_imaginary_eigenpair_of_not_hasEigenvalueProperty`,
  `SBPOperator.imaginaryEigenvalues`, `SBPOperator.imaginaryEigenvalues_def`,
  `SBPOperator.mem_imaginaryEigenvalues`,
  `SBPOperator.imaginaryEigenvalues_eq_empty_iff_hasEigenvalueProperty`,
  `SBPOperator.nonempty_imaginaryEigenvalues_of_not_hasEigenvalueProperty`,
  `SBPOperator.even_card_imaginaryEigenvalues`,
  `SBPOperator.even_card_filter_imaginary_roots_charpoly`, `SBPOperator.IsNormalEigenvalue`,
  `SBPOperator.isNormalEigenvalue_def`, `SBPOperator.isNormalEigenvalue_iff`,
  `SBPOperator.IsNormalEigenvalue.innerH_eq_zero`,
  `SBPOperator.IsNormalEigenvalue.rootMultiplicity_eq_finrank_eigenspace`,
  `SBPOperator.innerH_eq_zero_of_re_eq_zero`, `SBPOperator.isNormalEigenvalue_of_re_eq_zero`,
  `SBPOperator.isNormalEigenvalue_and_pos_rootMultiplicity_of_re_eq_zero`,
  `SBPOperator.innerH_pow_eq_zero_of_lt_order`,
  `SBPOperator.innerH_pow_eq_zero_of_re_eq_zero_of_ne_zero`,
  `SBPOperator.innerH_pow_eq_zero_of_re_eq_zero`, `nonNullspaceConsistentSBP`,
  `not_isNullspaceConsistent_nonNullspaceConsistentSBP`,
  `isComplexEigenpair_zero_nonNullspaceConsistentSBP`,
  `innerH_pow_one_nonNullspaceConsistentSBP`,
  `not_forall_innerH_pow_eq_zero_without_isNullspaceConsistent`,
  `isNormalEigenvalue_counterexample_pos`, `isNormalEigenvalue_counterexample_neg`,
  `innerH_counterexampleEigenvec_pos_neg`, `innerH_pow_counterexampleEigenvecPos_eq_zero`,
  `nonempty_and_even_card_imaginaryEigenvalues_counterexampleSBP`.

## Source correspondence

- `SBPeig.tex` (`\label{sec:Perturbations}`, lines 205–295):
  - `\label{lemma:zeros}` (Lemma 2, lines 212–214): `SBPOperator.re_nonneg_of_isComplexEigenpair`,
    `SBPOperator.re_eq_zero_iff_of_isComplexEigenpair`,
    `SBPOperator.re_nonneg_and_eq_zero_iff_of_isComplexEigenpair`.
  - Line 217: `SBPOperator.exists_imaginary_eigenpair_of_not_hasEigenvalueProperty`,
    `SBPOperator.exists_nonzero_imaginary_eigenpair_of_not_hasEigenvalueProperty`,
    `SBPOperator.imaginaryEigenvalues`, `SBPOperator.even_card_imaginaryEigenvalues`,
    `SBPOperator.even_card_filter_imaginary_roots_charpoly`.
  - Lines 219–225 & Remark 2 (lines 229–231): `SBPOperator.innerH`, `SBPOperator.normH`,
    `SBPOperator.exists_orthonormalH_basis`, `SBPOperator.IsNormalEigenvalue`.
  - `\label{lemma:normal}` (Lemma 3, lines 235–259): `SBPOperator.innerH_eq_zero_of_re_eq_zero`,
    `SBPOperator.isNormalEigenvalue_of_re_eq_zero`,
    `SBPOperator.isNormalEigenvalue_and_pos_rootMultiplicity_of_re_eq_zero`.
  - `\label{lemma:grid_orthogonal}` (Lemma 4, lines 263–294):
    `SBPOperator.innerH_pow_eq_zero_of_lt_order`,
    `SBPOperator.innerH_pow_eq_zero_of_re_eq_zero_of_ne_zero`,
    `SBPOperator.innerH_pow_eq_zero_of_re_eq_zero`, `nonNullspaceConsistentSBP`,
    `not_forall_innerH_pow_eq_zero_without_isNullspaceConsistent`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2201_01193

/-! ### 1. Complex Quadratic Forms for Real Symmetric PSD and PD Matrices -/

private theorem vec_eq_re_add_im {ι : Type*} (w : ι → ℂ) :
    w = (fun i ↦ ((w i).re : ℂ)) + Complex.I • (fun i ↦ ((w i).im : ℂ)) := by
  ext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]

private theorem star_vec_eq_re_sub_im {ι : Type*} (w : ι → ℂ) :
    star w = (fun i ↦ ((w i).re : ℂ)) - Complex.I • (fun i ↦ ((w i).im : ℂ)) := by
  ext i
  change (starRingEnd ℂ) (w i) = _
  rw [← Complex.re_add_im (w i), map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

section ComplexQuadraticForm

variable {ι : Type*} [Fintype ι]

private theorem map_algebraMap_mulVec_ofReal (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    M.map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ (u i : ℂ)) = fun i ↦ ((M *ᵥ u) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem map_algebraMap_mulVec_re_im (M : Matrix ι ι ℝ) (w : ι → ℂ) :
    M.map (algebraMap ℝ ℂ) *ᵥ w =
      (fun i ↦ ((M *ᵥ fun j ↦ (w j).re) i : ℂ)) +
        Complex.I • (fun i ↦ ((M *ᵥ fun j ↦ (w j).im) i : ℂ)) := by
  conv_lhs => rw [vec_eq_re_add_im w]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, map_algebraMap_mulVec_ofReal,
    map_algebraMap_mulVec_ofReal]

private theorem map_algebraMap_mulVec_eq_zero_iff (M : Matrix ι ι ℝ) (w : ι → ℂ) :
    M.map (algebraMap ℝ ℂ) *ᵥ w = 0 ↔
      (M *ᵥ fun j ↦ (w j).re) = 0 ∧ (M *ᵥ fun j ↦ (w j).im) = 0 := by
  rw [map_algebraMap_mulVec_re_im]
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · simpa using congrArg Complex.re (congrFun h i)
  · simpa using congrArg Complex.im (congrFun h i)
  · ext i; simp [hre, him]

private theorem ofReal_dotProduct_ofReal (u v : ι → ℝ) :
    (fun i ↦ (u i : ℂ)) ⬝ᵥ (fun i ↦ (v i : ℂ)) = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem star_dotProduct_map_mulVec_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (w : ι → ℂ) :
    star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w) =
      (((fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
          (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im) : ℝ) : ℂ) := by
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  have hsymm_uv : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [star_vec_eq_re_sub_im, map_algebraMap_mulVec_re_im, sub_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    ofReal_dotProduct_ofReal, ofReal_dotProduct_ofReal, ofReal_dotProduct_ofReal,
    ofReal_dotProduct_ofReal, hsymm_uv]
  simp only [smul_eq_mul, Complex.ofReal_add]
  calc
    ((u ⬝ᵥ (M *ᵥ u) : ℝ) : ℂ) + Complex.I * ((u ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) -
        (Complex.I * ((u ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) +
          Complex.I * (Complex.I * ((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ)))
      = ((u ⬝ᵥ (M *ᵥ u) : ℝ) : ℂ) -
          (Complex.I * Complex.I) * ((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) := by ring
    _ = ((u ⬝ᵥ (M *ᵥ u) : ℝ) : ℂ) + ((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ) := by
      rw [Complex.I_mul_I]; ring

/-- For real symmetric positive semidefinite `M`, `star w ⬝ᵥ (M_ℂ *ᵥ w)` has zero imaginary part. -/
theorem PosSemidef.im_star_dotProduct_map_mulVec {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → ℂ) : (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).im = 0 := by
  rw [star_dotProduct_map_mulVec_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian),
    Complex.ofReal_im]

/-- For real symmetric positive semidefinite `M`, `star w ⬝ᵥ (M_ℂ *ᵥ w)` equals its real part in
`ℂ`. -/
theorem PosSemidef.star_dotProduct_map_mulVec_eq_ofReal_re {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → ℂ) : star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w) =
      ((star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re : ℂ) :=
  Complex.ext (by simp) (by rw [PosSemidef.im_star_dotProduct_map_mulVec hM, Complex.ofReal_im])

/-- For real symmetric positive semidefinite `M`, `0 ≤ (star w ⬝ᵥ (M_ℂ *ᵥ w)).re`. -/
theorem PosSemidef.re_star_dotProduct_map_mulVec_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → ℂ) : 0 ≤ (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  rw [star_dotProduct_map_mulVec_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian),
    Complex.ofReal_re]
  exact add_nonneg (hM.dotProduct_mulVec_nonneg _) (hM.dotProduct_mulVec_nonneg _)

private theorem real_posSemidef_dotProduct_mulVec_eq_zero_iff {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (u : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ u) = 0 ↔ M *ᵥ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun h0 ↦ by rw [h0, dotProduct_zero]⟩
  have hsymm : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  let y : ι → ℝ := M *ᵥ u
  let s : ℝ := y ⬝ᵥ y
  let c : ℝ := y ⬝ᵥ (M *ᵥ y)
  have hc : 0 ≤ c := hM.dotProduct_mulVec_nonneg y
  have huy : u ⬝ᵥ (M *ᵥ y) = s := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  have hyu : y ⬝ᵥ (M *ᵥ u) = s := rfl
  have hyMy : y ⬝ᵥ (M *ᵥ y) = c := rfl
  have hnn : 0 ≤ ((1 + c) • u - s • y) ⬝ᵥ (M *ᵥ ((1 + c) • u - s • y)) :=
    hM.dotProduct_mulVec_nonneg _
  have hexp : ((1 + c) • u - s • y) ⬝ᵥ (M *ᵥ ((1 + c) • u - s • y)) = -s ^ 2 * (2 + c) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hu, huy, hyu, hyMy]
    ring
  rw [hexp] at hnn
  have hs0 : s = 0 := by nlinarith
  have hsum : ∑ i : ι, y i * y i = 0 := hs0
  have hyi : ∀ i : ι, y i = 0 := fun i ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (y j))).mp hsum i
      (Finset.mem_univ i))
  exact funext hyi

/-- For real symmetric positive semidefinite `M`, `(star w ⬝ᵥ (M_ℂ *ᵥ w)).re = 0 ↔ M_ℂ *ᵥ w = 0`. -/
theorem PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {w : ι → ℂ} :
    (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re = 0 ↔ M.map (algebraMap ℝ ℂ) *ᵥ w = 0 := by
  have hu0 : 0 ≤ (fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) := hM.dotProduct_mulVec_nonneg _
  have hv0 : 0 ≤ (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im) := hM.dotProduct_mulVec_nonneg _
  rw [star_dotProduct_map_mulVec_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian),
    Complex.ofReal_re, add_eq_zero_iff_of_nonneg hu0 hv0,
    real_posSemidef_dotProduct_mulVec_eq_zero_iff hM,
    real_posSemidef_dotProduct_mulVec_eq_zero_iff hM, map_algebraMap_mulVec_eq_zero_iff]

/-- For real symmetric positive semidefinite `M`, `star w ⬝ᵥ (M_ℂ *ᵥ w) = 0 ↔ M_ℂ *ᵥ w = 0`. -/
theorem PosSemidef.star_dotProduct_map_mulVec_eq_zero_iff {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {w : ι → ℂ} :
    star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w) = 0 ↔ M.map (algebraMap ℝ ℂ) *ᵥ w = 0 := by
  rw [PosSemidef.star_dotProduct_map_mulVec_eq_ofReal_re hM, Complex.ofReal_eq_zero,
    PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff hM]

/-- For real symmetric positive definite `H`, `star w ⬝ᵥ (H_ℂ *ᵥ w)` has zero imaginary part. -/
theorem PosDef.im_star_dotProduct_map_mulVec {H : Matrix ι ι ℝ} (hH : H.PosDef) (w : ι → ℂ) :
    (star w ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ w)).im = 0 :=
  PosSemidef.im_star_dotProduct_map_mulVec hH.posSemidef w

/-- For real symmetric positive definite `H`, `0 ≤ (star w ⬝ᵥ (H_ℂ *ᵥ w)).re`. -/
theorem PosDef.re_star_dotProduct_map_mulVec_nonneg {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (w : ι → ℂ) : 0 ≤ (star w ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ w)).re :=
  PosSemidef.re_star_dotProduct_map_mulVec_nonneg hH.posSemidef w

/-- For real symmetric positive definite `H`, `(star w ⬝ᵥ (H_ℂ *ᵥ w)).re = 0 ↔ w = 0`. -/
theorem PosDef.re_star_dotProduct_map_mulVec_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {w : ι → ℂ} : (star w ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ w)).re = 0 ↔ w = 0 := by
  rw [PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff hH.posSemidef,
    map_algebraMap_mulVec_eq_zero_iff]
  have hinj : ∀ u : ι → ℝ, H *ᵥ u = 0 ↔ u = 0 := fun u ↦
    ⟨fun hu ↦ hH.mulVec_injective (hu.trans (Matrix.mulVec_zero H).symm),
      fun hu ↦ by rw [hu, Matrix.mulVec_zero]⟩
  rw [hinj, hinj]
  exact ⟨fun ⟨hre, him⟩ ↦ funext fun i ↦ Complex.ext (congrFun hre i) (congrFun him i),
    fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- For real symmetric positive definite `H`, `star w ⬝ᵥ (H_ℂ *ᵥ w) = 0 ↔ w = 0`. -/
theorem PosDef.star_dotProduct_map_mulVec_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {w : ι → ℂ} : star w ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ w) = 0 ↔ w = 0 := by
  rw [PosSemidef.star_dotProduct_map_mulVec_eq_ofReal_re hH.posSemidef, Complex.ofReal_eq_zero,
    PosDef.re_star_dotProduct_map_mulVec_eq_zero_iff hH]

/-- For real symmetric positive definite `H`, `0 < (star w ⬝ᵥ (H_ℂ *ᵥ w)).re ↔ w ≠ 0`. -/
theorem PosDef.re_star_dotProduct_map_mulVec_pos_iff {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {w : ι → ℂ} : 0 < (star w ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ w)).re ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (PosDef.re_star_dotProduct_map_mulVec_nonneg hH w), ne_comm,
    Ne, PosDef.re_star_dotProduct_map_mulVec_eq_zero_iff hH]

end ComplexQuadraticForm

/-! ### 2. Weighted $H$-Inner Product, $H$-Norm, and $H$-Orthonormal Subspace Bases -/

namespace SBPOperator

section InnerHAndOrthonormalBasis

variable {n q : ℕ} {a b : ℝ}

/-- Weighted $H$-inner product $\langle \mathbf{f}, \mathbf{g} \rangle_H = \mathbf{f}^* H
\mathbf{g}$ on complex grid vectors $\mathbf{f}, \mathbf{g} \in \mathbb{C}^{n+1}$. -/
noncomputable def innerH (op : SBPOperator n q a b) (f g : Fin (n + 1) → ℂ) : ℂ :=
  star f ⬝ᵥ (op.H.map (algebraMap ℝ ℂ) *ᵥ g)

theorem innerH_def (op : SBPOperator n q a b) (f g : Fin (n + 1) → ℂ) :
    op.innerH f g = star f ⬝ᵥ (op.H.map (algebraMap ℝ ℂ) *ᵥ g) := rfl

/-- Weighted $H$-norm
$\|\mathbf{f}\|_H = \mathrm{Re}(\langle \mathbf{f}, \mathbf{f} \rangle_H)^{1/2}$ induced by $H$. -/
noncomputable def normH (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) : ℝ :=
  Real.sqrt (op.innerH f f).re

theorem normH_def (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    op.normH f = Real.sqrt (op.innerH f f).re := rfl

@[simp, grind =] theorem innerH_zero_left (op : SBPOperator n q a b) (g : Fin (n + 1) → ℂ) :
    op.innerH 0 g = 0 := by simp [innerH_def]

@[simp, grind =] theorem innerH_zero_right (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    op.innerH f 0 = 0 := by simp [innerH_def]

@[simp, grind =] theorem innerH_add_left (op : SBPOperator n q a b) (f₁ f₂ g : Fin (n + 1) → ℂ) :
    op.innerH (f₁ + f₂) g = op.innerH f₁ g + op.innerH f₂ g := by
  rw [innerH_def, innerH_def, innerH_def, star_add, add_dotProduct]

@[simp, grind =] theorem innerH_add_right (op : SBPOperator n q a b) (f g₁ g₂ : Fin (n + 1) → ℂ) :
    op.innerH f (g₁ + g₂) = op.innerH f g₁ + op.innerH f g₂ := by
  rw [innerH_def, innerH_def, innerH_def, Matrix.mulVec_add, dotProduct_add]

@[simp, grind =] theorem innerH_smul_left (op : SBPOperator n q a b) (c : ℂ)
    (f g : Fin (n + 1) → ℂ) : op.innerH (c • f) g = star c * op.innerH f g := by
  rw [innerH_def, innerH_def, star_smul, smul_dotProduct, smul_eq_mul]

@[simp, grind =] theorem innerH_smul_right (op : SBPOperator n q a b) (c : ℂ)
    (f g : Fin (n + 1) → ℂ) : op.innerH f (c • g) = c * op.innerH f g := by
  rw [innerH_def, innerH_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp, grind =] theorem innerH_neg_left (op : SBPOperator n q a b) (f g : Fin (n + 1) → ℂ) :
    op.innerH (-f) g = -op.innerH f g := by
  rw [innerH_def, innerH_def, star_neg, neg_dotProduct]

@[simp, grind =] theorem innerH_neg_right (op : SBPOperator n q a b) (f g : Fin (n + 1) → ℂ) :
    op.innerH f (-g) = -op.innerH f g := by
  rw [innerH_def, innerH_def, Matrix.mulVec_neg, dotProduct_neg]

@[simp, grind =] theorem innerH_sub_left (op : SBPOperator n q a b) (f₁ f₂ g : Fin (n + 1) → ℂ) :
    op.innerH (f₁ - f₂) g = op.innerH f₁ g - op.innerH f₂ g := by
  rw [sub_eq_add_neg, innerH_add_left, innerH_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem innerH_sub_right (op : SBPOperator n q a b) (f g₁ g₂ : Fin (n + 1) → ℂ) :
    op.innerH f (g₁ - g₂) = op.innerH f g₁ - op.innerH f g₂ := by
  rw [sub_eq_add_neg, innerH_add_right, innerH_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem innerH_sum_left {ι : Type*} (op : SBPOperator n q a b) (s : Finset ι)
    (f : ι → Fin (n + 1) → ℂ) (g : Fin (n + 1) → ℂ) :
    op.innerH (∑ i ∈ s, f i) g = ∑ i ∈ s, op.innerH (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, innerH_add_left, ih, Finset.sum_insert hi]

@[simp, grind =] theorem innerH_sum_right {ι : Type*} (op : SBPOperator n q a b) (s : Finset ι)
    (f : Fin (n + 1) → ℂ) (g : ι → Fin (n + 1) → ℂ) :
    op.innerH f (∑ i ∈ s, g i) = ∑ i ∈ s, op.innerH f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, innerH_add_right, ih, Finset.sum_insert hi]

private theorem star_dotProduct_eq {m : ℕ} (u v : Fin m → ℂ) :
    star (u ⬝ᵥ v) = star v ⬝ᵥ star u := by
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply]

private theorem conjTranspose_map_algebraMap {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (M.map (algebraMap ℝ ℂ))ᴴ = Mᵀ.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]

private theorem star_map_algebraMap_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℂ) :
    star (M.map (algebraMap ℝ ℂ) *ᵥ v) = M.map (algebraMap ℝ ℂ) *ᵥ star v := by
  ext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.conj_ofReal]

/-- Conjugate symmetry: $\langle \mathbf{g}, \mathbf{f} \rangle_H =
\overline{\langle \mathbf{f}, \mathbf{g} \rangle_H}$. -/
theorem innerH_comm_star (op : SBPOperator n q a b) (f g : Fin (n + 1) → ℂ) :
    op.innerH g f = star (op.innerH f g) := by
  rw [innerH_def, innerH_def, star_dotProduct_eq, Matrix.star_mulVec,
    conjTranspose_map_algebraMap, op.transpose_H, Matrix.dotProduct_mulVec, star_star]

/-- Complex conjugation equivariance: $\langle \overline{\mathbf{f}}, \overline{\mathbf{g}}
\rangle_H = \overline{\langle \mathbf{f}, \mathbf{g} \rangle_H}$. -/
@[simp, grind =]
theorem innerH_star_star (op : SBPOperator n q a b) (f g : Fin (n + 1) → ℂ) :
    op.innerH (star f) (star g) = star (op.innerH f g) := by
  rw [innerH_def, innerH_def, star_star, ← star_map_algebraMap_mulVec, star_dotProduct_eq,
    dotProduct_comm, star_star]

/-- Evaluation of `innerH` on real grid vectors coerced to $\mathbb{C}^{n+1}$. -/
theorem innerH_ofReal (op : SBPOperator n q a b) (u v : Fin (n + 1) → ℝ) :
    op.innerH (fun i ↦ (u i : ℂ)) (fun i ↦ (v i : ℂ)) = ((u ⬝ᵥ (op.H *ᵥ v) : ℝ) : ℂ) := by
  rw [innerH_def]
  have hstar : star (fun i : Fin (n + 1) ↦ (u i : ℂ)) = fun i ↦ (u i : ℂ) :=
    funext fun i ↦ Complex.conj_ofReal (u i)
  rw [hstar]
  simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Vanishing imaginary part of $\langle \mathbf{f}, \mathbf{f} \rangle_H$. -/
@[simp, grind =] theorem im_innerH_self (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    (op.innerH f f).im = 0 := PosDef.im_star_dotProduct_map_mulVec op.posDef_H f

/-- Self-inner product $\langle \mathbf{f}, \mathbf{f} \rangle_H$ equals its real part in `ℂ`. -/
theorem innerH_self_eq_ofReal_re (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    op.innerH f f = ((op.innerH f f).re : ℂ) :=
  PosSemidef.star_dotProduct_map_mulVec_eq_ofReal_re op.posDef_H.posSemidef f

/-- Nonnegativity of $\mathrm{Re}(\langle \mathbf{f}, \mathbf{f} \rangle_H)$. -/
theorem re_innerH_self_nonneg (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    0 ≤ (op.innerH f f).re := PosDef.re_star_dotProduct_map_mulVec_nonneg op.posDef_H f

/-- Strict positivity: $\mathrm{Re}(\langle \mathbf{f}, \mathbf{f} \rangle_H) > 0 \iff \mathbf{f}
\neq \mathbf{0}$. -/
@[simp, grind =] theorem re_innerH_self_pos_iff (op : SBPOperator n q a b) {f : Fin (n + 1) → ℂ} :
    0 < (op.innerH f f).re ↔ f ≠ 0 := PosDef.re_star_dotProduct_map_mulVec_pos_iff op.posDef_H

/-- Definiteness of the real part: $\mathrm{Re}(\langle \mathbf{f}, \mathbf{f} \rangle_H) = 0 \iff
\mathbf{f} = \mathbf{0}$. -/
@[simp, grind =] theorem re_innerH_self_eq_zero_iff (op : SBPOperator n q a b)
    {f : Fin (n + 1) → ℂ} : (op.innerH f f).re = 0 ↔ f = 0 :=
  PosDef.re_star_dotProduct_map_mulVec_eq_zero_iff op.posDef_H

/-- Definiteness of `innerH`: $\langle \mathbf{f}, \mathbf{f} \rangle_H = 0 \iff \mathbf{f} =
\mathbf{0}$. -/
@[simp, grind =] theorem innerH_self_eq_zero_iff (op : SBPOperator n q a b)
    {f : Fin (n + 1) → ℂ} : op.innerH f f = 0 ↔ f = 0 :=
  PosDef.star_dotProduct_map_mulVec_eq_zero_iff op.posDef_H

@[simp, grind =] theorem normH_zero (op : SBPOperator n q a b) : op.normH 0 = 0 := by
  simp [normH_def]

/-- Nonnegativity of $\|\mathbf{f}\|_H$. -/
theorem normH_nonneg (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) : 0 ≤ op.normH f :=
  Real.sqrt_nonneg _

/-- Strict positivity: $\|\mathbf{f}\|_H > 0 \iff \mathbf{f} \neq \mathbf{0}$. -/
@[simp, grind =] theorem normH_pos_iff (op : SBPOperator n q a b) {f : Fin (n + 1) → ℂ} :
    0 < op.normH f ↔ f ≠ 0 := by rw [normH_def, Real.sqrt_pos, op.re_innerH_self_pos_iff]

/-- Definiteness of `normH`: $\|\mathbf{f}\|_H = 0 \iff \mathbf{f} = \mathbf{0}$. -/
@[simp, grind =] theorem normH_eq_zero_iff (op : SBPOperator n q a b) {f : Fin (n + 1) → ℂ} :
    op.normH f = 0 ↔ f = 0 := by
  rw [normH_def, Real.sqrt_eq_zero (op.re_innerH_self_nonneg f), op.re_innerH_self_eq_zero_iff]

/-- Squared $H$-norm: $\|\mathbf{f}\|_H^2 = \mathrm{Re}(\langle \mathbf{f}, \mathbf{f} \rangle_H)$.
-/
@[simp, grind =] theorem sq_normH (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    op.normH f ^ 2 = (op.innerH f f).re := Real.sq_sqrt (op.re_innerH_self_nonneg f)

/-- Complexified squared $H$-norm: $(\|\mathbf{f}\|_H^2 : \mathbb{C}) = \langle \mathbf{f},
\mathbf{f} \rangle_H$. -/
theorem ofReal_sq_normH (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    ((op.normH f ^ 2 : ℝ) : ℂ) = op.innerH f f := by
  rw [op.sq_normH, ← op.innerH_self_eq_ofReal_re]

/-- Conjugation invariance of `normH`: $\|\overline{\mathbf{f}}\|_H = \|\mathbf{f}\|_H$. -/
@[simp, grind =] theorem normH_star (op : SBPOperator n q a b) (f : Fin (n + 1) → ℂ) :
    op.normH (star f) = op.normH f := by rw [normH_def, normH_def, op.innerH_star_star]; rfl

private theorem exists_orthonormalH_basis_aux (op : SBPOperator n q a b) :
    ∀ (d : ℕ) (W : Submodule ℂ (Fin (n + 1) → ℂ)), Module.finrank ℂ W = d →
      ∃ b : Fin d → (Fin (n + 1) → ℂ), (∀ k, b k ∈ W) ∧
        (∀ j k, op.innerH (b j) (b k) = if j = k then 1 else 0) ∧
        Submodule.span ℂ (Set.range b) = W
  | 0, W, hd => by
      have hbot : W = ⊥ := by
        by_contra hne
        have hpos : 0 < Module.finrank ℂ W := by
          simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
        omega
      refine ⟨Fin.elim0, fun k ↦ k.elim0, fun j ↦ j.elim0, ?_⟩
      rw [hbot, Set.range_eq_empty, Submodule.span_empty]
  | m + 1, W, hd => by
      have hne_bot : W ≠ ⊥ := by rintro rfl; simp at hd
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      set c₀ : ℂ := ((op.normH w₀ : ℂ))⁻¹
      set u₀ : Fin (n + 1) → ℂ := c₀ • w₀
      have hu₀_mem : u₀ ∈ W := W.smul_mem c₀ hw₀_mem
      have hnorm_ne : (op.normH w₀ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (op.normH_eq_zero_iff.not.mpr hw₀_ne)
      have hu₀_unit : op.innerH u₀ u₀ = 1 := by
        have hsq : op.innerH w₀ w₀ = (op.normH w₀ : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, op.ofReal_sq_normH]
        have hstar_c₀ : star c₀ = c₀ := by
          dsimp only [c₀]; rw [star_inv₀]; exact congrArg Inv.inv (Complex.conj_ofReal _)
        rw [op.innerH_smul_left, op.innerH_smul_right, hstar_c₀, hsq]
        dsimp only [c₀]; field_simp [hnorm_ne]
      let ψ : W →ₗ[ℂ] ℂ :=
        { toFun := fun w ↦ op.innerH u₀ w.1
          map_add' := fun x y ↦ op.innerH_add_right u₀ x.1 y.1
          map_smul' := fun c x ↦ by simp [op.innerH_smul_right] }
      have hψ_surj : Function.Surjective ψ := fun z ↦ ⟨z • ⟨u₀, hu₀_mem⟩, by simp [ψ, hu₀_unit]⟩
      have hfin_range : Module.finrank ℂ (LinearMap.range ψ) = 1 := by
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self]
      have hfin_ker : Module.finrank ℂ (LinearMap.ker ψ) = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ; omega
      set W' : Submodule ℂ (Fin (n + 1) → ℂ) := (LinearMap.ker ψ).map W.subtype
      have hfin_W' : Module.finrank ℂ W' = m := by rw [Submodule.finrank_map_subtype_eq, hfin_ker]
      have hmem_W' : ∀ w, w ∈ W' ↔ w ∈ W ∧ op.innerH u₀ w = 0 := fun w ↦ by
        simp only [W', Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, ψ,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun ⟨y, hy0, hyw⟩ ↦ ⟨hyw ▸ y.2, hyw ▸ hy0⟩, fun ⟨hw, hw0⟩ ↦ ⟨⟨w, hw⟩, hw0, rfl⟩⟩
      obtain ⟨b', hb'_mem, hb'_orth, hb'_span⟩ := exists_orthonormalH_basis_aux op m W' hfin_W'
      refine ⟨Fin.cons u₀ b',
        fun k ↦ Fin.cases hu₀_mem (fun i ↦ ((hmem_W' (b' i)).mp (hb'_mem i)).1) k, ?_, ?_⟩
      · intro j k
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · refine Fin.cases ?_ (fun l ↦ ?_) k
          · simp [hu₀_unit]
          · simp [((hmem_W' (b' l)).mp (hb'_mem l)).2, (Fin.succ_ne_zero l).symm]
        · refine Fin.cases ?_ (fun l ↦ ?_) k
          · simp [op.innerH_comm_star u₀ (b' i), ((hmem_W' (b' i)).mp (hb'_mem i)).2]
          · simpa [Fin.succ_inj] using hb'_orth i l
      · refine le_antisymm (Submodule.span_le.mpr ?_) fun w hw ↦ ?_
        · rintro _ ⟨k, rfl⟩
          exact Fin.cases hu₀_mem (fun i ↦ ((hmem_W' (b' i)).mp (hb'_mem i)).1) k
        · set α : ℂ := op.innerH u₀ w
          set w' : Fin (n + 1) → ℂ := w - α • u₀
          have hw'_mem : w' ∈ W' := (hmem_W' w').mpr
            ⟨W.sub_mem hw (W.smul_mem α hu₀_mem), by simp [w', α, hu₀_unit]⟩
          rw [← hb'_span] at hw'_mem
          have hw'_span : w' ∈ Submodule.span ℂ (Set.range (Fin.cons u₀ b')) :=
            Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩) hw'_mem
          have hu₀_span : u₀ ∈ Submodule.span ℂ (Set.range (Fin.cons u₀ b')) :=
            Submodule.subset_span ⟨0, by simp⟩
          rw [show w = α • u₀ + w' by simp [w']]
          exact Submodule.add_mem _ (Submodule.smul_mem _ α hu₀_span) hw'_span

/-- Every complex subspace $W \subseteq \mathbb{C}^{n+1}$ admits a finite $H$-orthonormal basis
indexed by `Fin (Module.finrank ℂ W)`. -/
theorem exists_orthonormalH_basis (op : SBPOperator n q a b)
    (W : Submodule ℂ (Fin (n + 1) → ℂ)) :
    ∃ b : Fin (Module.finrank ℂ W) → (Fin (n + 1) → ℂ),
      (∀ k, b k ∈ W) ∧ (∀ j k, op.innerH (b j) (b k) = if j = k then 1 else 0) ∧
        Submodule.span ℂ (Set.range b) = W :=
  exists_orthonormalH_basis_aux op (Module.finrank ℂ W) W rfl

/-- Orthogonal expansion $\mathbf{w} = \sum_k \langle \mathbf{b}_k, \mathbf{w} \rangle_H
\mathbf{b}_k$ along an $H$-orthonormal spanning family of $W$. -/
theorem sum_innerH_smul_of_orthonormalH {m : ℕ} (op : SBPOperator n q a b)
    {W : Submodule ℂ (Fin (n + 1) → ℂ)} {b : Fin m → (Fin (n + 1) → ℂ)}
    (horth : ∀ j k, op.innerH (b j) (b k) = if j = k then 1 else 0)
    (hspan : Submodule.span ℂ (Set.range b) = W) {w : Fin (n + 1) → ℂ} (hw : w ∈ W) :
    ∑ k : Fin m, op.innerH (b k) w • b k = w := by
  rw [← hspan] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; simp_rw [horth]; simp [ite_smul]
  | zero => simp
  | add x y _ _ ihx ihy => simp_rw [op.innerH_add_right, add_smul, Finset.sum_add_distrib, ihx, ihy]
  | smul c x _ ihx => simp_rw [op.innerH_smul_right, mul_smul, ← Finset.smul_sum, ihx]

end InnerHAndOrthonormalBasis

/-! ### 3. Right Half-Plane Bound, Kernel Characterization, and Imaginary Spectrum -/

section ZerosAndImaginarySpectrum

variable {n q : ℕ} {a b : ℝ}

private theorem map_algebraMap_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private theorem map_algebraMap_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A - B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private theorem map_algebraMap_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem map_algebraMap_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Aᵀ.map (algebraMap ℝ ℂ) = (A.map (algebraMap ℝ ℂ))ᵀ := rfl

private theorem star_dotProduct_ofReal_right {m : ℕ} (w : Fin m → ℂ) (p : Fin m → ℝ) :
    star w ⬝ᵥ (fun i ↦ (p i : ℂ)) = star ((fun i ↦ (p i : ℂ)) ⬝ᵥ w) := by
  have hp : star (fun i : Fin m ↦ (p i : ℂ)) = fun i ↦ (p i : ℂ) :=
    funext fun i ↦ Complex.conj_ofReal (p i)
  rw [star_dotProduct_eq, hp, dotProduct_comm]

private theorem map_algebraMap_vecMulVec_mulVec {m : ℕ} (p : Fin m → ℝ) (w : Fin m → ℂ) :
    (Matrix.vecMulVec p p).map (algebraMap ℝ ℂ) *ᵥ w =
      ((fun i ↦ (p i : ℂ)) ⬝ᵥ w) • fun i ↦ (p i : ℂ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((p i * p j : ℝ) : ℂ) * w j = (p j : ℂ) * w j * (p i : ℂ)
  push_cast
  ring

private theorem star_dotProduct_map_vecMulVec_mulVec {m : ℕ} (p : Fin m → ℝ) (w : Fin m → ℂ) :
    star w ⬝ᵥ ((Matrix.vecMulVec p p).map (algebraMap ℝ ℂ) *ᵥ w) =
      ((Complex.normSq ((fun i ↦ (p i : ℂ)) ⬝ᵥ w) : ℝ) : ℂ) := by
  rw [map_algebraMap_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_ofReal_right]
  exact Complex.mul_conj ((fun i ↦ (p i : ℂ)) ⬝ᵥ w)

private theorem star_dotProduct_transpose_mul_H_mulVec (op : SBPOperator n q a b)
    (w v : Fin (n + 1) → ℂ) :
    star w ⬝ᵥ (((op.tildeDPlus.map (algebraMap ℝ ℂ))ᵀ * op.H.map (algebraMap ℝ ℂ)) *ᵥ v) =
      op.innerH (op.tildeDPlus.map (algebraMap ℝ ℂ) *ᵥ w) v := by
  rw [innerH_def, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, conjTranspose_map_algebraMap,
    map_algebraMap_transpose, ← Matrix.dotProduct_mulVec]

private theorem two_mul_re_mul_re_innerH_eq_boundary_dissipation (op : SBPOperator n q a b)
    {lam : ℂ} {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) :
    2 * lam.re * (op.innerH w w).re =
      Complex.normSq ((fun i ↦ (op.p₀ i : ℂ)) ⬝ᵥ w) +
        Complex.normSq ((fun i ↦ (op.pₙ i : ℂ)) ⬝ᵥ w) +
        (star w ⬝ᵥ (op.S.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  set Hc := op.H.map (algebraMap ℝ ℂ)
  set Dc := op.tildeDPlus.map (algebraMap ℝ ℂ)
  set r : ℝ := (op.innerH w w).re
  have hr_eq : op.innerH w w = (r : ℂ) := op.innerH_self_eq_ofReal_re w
  have hlhs : star w ⬝ᵥ ((Hc * Dc + Dcᵀ * Hc) *ᵥ w) = ((2 * lam.re * r : ℝ) : ℂ) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, heig.mulVec_eq,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← innerH_def,
      star_dotProduct_transpose_mul_H_mulVec, heig.mulVec_eq, op.innerH_smul_left, ← add_mul]
    have hlam : lam + star lam = ((2 * lam.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
    rw [hlam, hr_eq, ← Complex.ofReal_mul]
  have hEq :
      star w ⬝ᵥ ((Hc * Dc + Dcᵀ * Hc) *ᵥ w) =
        star w ⬝ᵥ (((Matrix.vecMulVec op.p₀ op.p₀).map (algebraMap ℝ ℂ) +
          (Matrix.vecMulVec op.pₙ op.pₙ).map (algebraMap ℝ ℂ) +
          op.S.map (algebraMap ℝ ℂ)) *ᵥ w) := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) op.H_mul_tildeDPlus_add_transpose
    rw [map_algebraMap_add, map_algebraMap_mul, map_algebraMap_mul, map_algebraMap_transpose,
      map_algebraMap_add, map_algebraMap_add] at h
    dsimp only [Hc, Dc]; rw [h]
  have hre := congrArg Complex.re hEq
  rwa [hlhs, Complex.ofReal_re, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
    dotProduct_add, star_dotProduct_map_vecMulVec_mulVec, star_dotProduct_map_vecMulVec_mulVec,
    Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre

/-- Every complex eigenvalue $\lambda$ of $\tilde{D}_+$ has nonnegative real part:
$0 \le \mathrm{Re}(\lambda)$. -/
theorem re_nonneg_of_isComplexEigenpair (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) : 0 ≤ lam.re := by
  have hid := op.two_mul_re_mul_re_innerH_eq_boundary_dissipation heig
  have hw_pos : 0 < (op.innerH w w).re := op.re_innerH_self_pos_iff.mpr heig.ne_zero
  have hrhs : 0 ≤ Complex.normSq ((fun i ↦ (op.p₀ i : ℂ)) ⬝ᵥ w) +
      Complex.normSq ((fun i ↦ (op.pₙ i : ℂ)) ⬝ᵥ w) +
      (star w ⬝ᵥ (op.S.map (algebraMap ℝ ℂ) *ᵥ w)).re :=
    add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (PosSemidef.re_star_dotProduct_map_mulVec_nonneg op.posSemidef_S w)
  nlinarith

/-- For any complex eigenpair $(\lambda, \mathbf{w})$ of $\tilde{D}_+$, $\mathrm{Re}(\lambda) = 0$
holds iff $\mathbf{p}_0^\top \mathbf{w} = 0$, $\mathbf{p}_n^\top \mathbf{w} = 0$, and
$S \mathbf{w} = \mathbf{0}$. -/
theorem re_eq_zero_iff_of_isComplexEigenpair (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) :
    lam.re = 0 ↔ (fun i ↦ (op.p₀ i : ℂ)) ⬝ᵥ w = 0 ∧
      (fun i ↦ (op.pₙ i : ℂ)) ⬝ᵥ w = 0 ∧ op.S.map (algebraMap ℝ ℂ) *ᵥ w = 0 := by
  have hid := op.two_mul_re_mul_re_innerH_eq_boundary_dissipation heig
  have hw_pos : 0 < (op.innerH w w).re := op.re_innerH_self_pos_iff.mpr heig.ne_zero
  have hp0_nn : 0 ≤ Complex.normSq ((fun i ↦ (op.p₀ i : ℂ)) ⬝ᵥ w) := Complex.normSq_nonneg _
  have hpn_nn : 0 ≤ Complex.normSq ((fun i ↦ (op.pₙ i : ℂ)) ⬝ᵥ w) := Complex.normSq_nonneg _
  have hS_nn : 0 ≤ (star w ⬝ᵥ (op.S.map (algebraMap ℝ ℂ) *ᵥ w)).re :=
    PosSemidef.re_star_dotProduct_map_mulVec_nonneg op.posSemidef_S w
  constructor
  · intro hre
    rw [hre, mul_zero, zero_mul] at hid
    exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith),
      (PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff op.posSemidef_S).mp (by linarith)⟩
  · rintro ⟨hp0, hpn, hS⟩
    have hS0 := (PosSemidef.re_star_dotProduct_map_mulVec_eq_zero_iff op.posSemidef_S).mpr hS
    rw [hp0, hpn, Complex.normSq_zero, add_zero, zero_add, hS0] at hid
    nlinarith

/-- Combined right half-plane inequality and imaginary-axis kernel characterization for complex
eigenpairs $(\lambda, \mathbf{w})$ of $\tilde{D}_+$. -/
theorem re_nonneg_and_eq_zero_iff_of_isComplexEigenpair (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) :
    0 ≤ lam.re ∧ (lam.re = 0 ↔ (fun i ↦ (op.p₀ i : ℂ)) ⬝ᵥ w = 0 ∧
      (fun i ↦ (op.pₙ i : ℂ)) ⬝ᵥ w = 0 ∧ op.S.map (algebraMap ℝ ℂ) *ᵥ w = 0) :=
  ⟨op.re_nonneg_of_isComplexEigenpair heig, op.re_eq_zero_iff_of_isComplexEigenpair heig⟩

private theorem star_eq_neg_of_re_eq_zero {z : ℂ} (hz : z.re = 0) : star z = -z := by
  apply Complex.ext <;> simp [hz]

private theorem star_ne_self_of_re_eq_zero_of_ne_zero {z : ℂ} (hz : z.re = 0) (hne : z ≠ 0) :
    star z ≠ z := by
  rw [star_eq_neg_of_re_eq_zero hz]
  intro heq
  apply hne
  apply Complex.ext
  · simpa using hz
  · have him : -z.im = z.im := by simpa using congrArg Complex.im heq
    simp only [Complex.zero_im]; linarith

/-- If `op` lacks the eigenvalue property, then $\tilde{D}_+$ admits a complex eigenpair
$(\lambda, \mathbf{w})$ with $\mathrm{Re}(\lambda) = 0$. -/
theorem exists_imaginary_eigenpair_of_not_hasEigenvalueProperty {op : SBPOperator n q a b}
    (hnot : ¬ op.HasEigenvalueProperty) :
    ∃ (lam : ℂ) (w : Fin (n + 1) → ℂ),
      IsComplexEigenpair op.tildeDPlus lam w ∧ lam.re = 0 := by
  rw [op.hasEigenvalueProperty_iff] at hnot
  push Not at hnot
  obtain ⟨lam, w, heig, hle⟩ := hnot
  exact ⟨lam, w, heig, le_antisymm hle (op.re_nonneg_of_isComplexEigenpair heig)⟩

/-- If `op` is nullspace consistent yet lacks the eigenvalue property, then $\tilde{D}_+$ admits a
nonzero purely imaginary eigenpair $(\lambda, \mathbf{w})$ with $\overline{\lambda} = -\lambda \neq
\lambda$. -/
theorem exists_nonzero_imaginary_eigenpair_of_not_hasEigenvalueProperty
    {op : SBPOperator n q a b} (hnc : op.IsNullspaceConsistent)
    (hnot : ¬ op.HasEigenvalueProperty) :
    ∃ (lam : ℂ) (w : Fin (n + 1) → ℂ),
      IsComplexEigenpair op.tildeDPlus lam w ∧ lam.re = 0 ∧
        lam ≠ 0 ∧ star lam = -lam ∧ star lam ≠ lam := by
  obtain ⟨lam, w, heig, hre⟩ := exists_imaginary_eigenpair_of_not_hasEigenvalueProperty hnot
  have hne : lam ≠ 0 := hnc.eigenvalue_ne_zero heig
  exact ⟨lam, w, heig, hre, hne, star_eq_neg_of_re_eq_zero hre,
    star_ne_self_of_re_eq_zero_of_ne_zero hre hne⟩

/-- Finite set of distinct purely imaginary eigenvalues ($\mathrm{Re}(\lambda) = 0$) of
$\tilde{D}_+$. -/
noncomputable def imaginaryEigenvalues (op : SBPOperator n q a b) : Finset ℂ :=
  (op.tildeDPlus.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.filter (fun lam : ℂ ↦ lam.re = 0)

theorem imaginaryEigenvalues_def (op : SBPOperator n q a b) :
    op.imaginaryEigenvalues = (op.tildeDPlus.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.filter
      (fun lam : ℂ ↦ lam.re = 0) := rfl

/-- Membership characterization of `SBPOperator.imaginaryEigenvalues`. -/
@[simp, grind =] theorem mem_imaginaryEigenvalues (op : SBPOperator n q a b) {lam : ℂ} :
    lam ∈ op.imaginaryEigenvalues ↔
      (∃ w : Fin (n + 1) → ℂ, IsComplexEigenpair op.tildeDPlus lam w) ∧ lam.re = 0 := by
  have hp_ne : op.tildeDPlus.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (op.tildeDPlus.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  rw [imaginaryEigenvalues_def, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
    ← exists_isComplexEigenpair_iff_aeval_charpoly]

/-- `op` satisfies the eigenvalue property iff `op.imaginaryEigenvalues = ∅`. -/
theorem imaginaryEigenvalues_eq_empty_iff_hasEigenvalueProperty (op : SBPOperator n q a b) :
    op.imaginaryEigenvalues = ∅ ↔ op.HasEigenvalueProperty := by
  rw [Finset.eq_empty_iff_forall_notMem, op.hasEigenvalueProperty_iff]
  refine ⟨fun hempty lam w heig ↦ lt_of_le_of_ne (op.re_nonneg_of_isComplexEigenpair heig)
    fun h0 ↦ hempty lam (op.mem_imaginaryEigenvalues.mpr ⟨⟨w, heig⟩, h0.symm⟩),
    fun hprop lam hmem ↦ ?_⟩
  obtain ⟨⟨w, heig⟩, hre⟩ := op.mem_imaginaryEigenvalues.mp hmem
  exact (hprop lam w heig).ne' hre

/-- If `op` lacks the eigenvalue property, then `op.imaginaryEigenvalues` is nonempty. -/
theorem nonempty_imaginaryEigenvalues_of_not_hasEigenvalueProperty {op : SBPOperator n q a b}
    (hnot : ¬ op.HasEigenvalueProperty) : op.imaginaryEigenvalues.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun he ↦
    hnot (op.imaginaryEigenvalues_eq_empty_iff_hasEigenvalueProperty.mp he)

private theorem even_sum_of_involutive_ne {α : Type*} (s : Finset α) (f : α → α) (wt : α → ℕ)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) (hwt : ∀ x ∈ s, wt (f x) = wt x) : Even (∑ x ∈ s, wt x) := by
  classical
  suffices h : ∀ (k : ℕ) (t : Finset α), t.card = k → (∀ x ∈ t, f x ∈ t) →
      (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → (∀ x ∈ t, wt (f x) = wt x) →
      Even (∑ x ∈ t, wt x) from h s.card s rfl hmem hinv hne hwt
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro t hcard ht_mem ht_inv ht_ne ht_wt
      by_cases ht_empty : t = ∅
      · subst ht_empty; simp
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr ht_empty
        set y := f x
        have hy_erase : y ∈ t.erase x := Finset.mem_erase.mpr ⟨ht_ne x hx, ht_mem x hx⟩
        set t' := (t.erase x).erase y
        have hsum : (∑ z ∈ t, wt z) = (wt x + wt x) + ∑ z ∈ t', wt z := by
          rw [← Finset.add_sum_erase t wt hx, ← Finset.add_sum_erase (t.erase x) wt hy_erase,
            ht_wt x hx, add_assoc]
        have hcard_lt : t'.card < k :=
          (Finset.card_erase_lt_of_mem hy_erase).trans
            ((Finset.card_erase_lt_of_mem hx).trans_eq hcard)
        have ht'_sub : ∀ z ∈ t', z ∈ t := fun z hz ↦
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have ht'_mem : ∀ z ∈ t', f z ∈ t' := fun z hz ↦ by
          have hz_ny : z ≠ y := (Finset.mem_erase.mp hz).1
          have hz_nx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          have hz_t : z ∈ t := ht'_sub z hz
          refine Finset.mem_erase.mpr ⟨fun hfy ↦ hz_nx ?_, Finset.mem_erase.mpr
            ⟨fun hfx ↦ hz_ny ?_, ht_mem z hz_t⟩⟩
          · rw [← ht_inv z hz_t, hfy, ht_inv x hx]
          · rw [← ht_inv z hz_t, hfx]
        rw [hsum]
        exact Even.add ⟨wt x, rfl⟩ (ih t'.card hcard_lt t' rfl ht'_mem
          (fun z hz ↦ ht_inv z (ht'_sub z hz)) (fun z hz ↦ ht_ne z (ht'_sub z hz))
          (fun z hz ↦ ht_wt z (ht'_sub z hz)))

/-- Under nullspace consistency, `op.imaginaryEigenvalues` has even cardinality. -/
theorem even_card_imaginaryEigenvalues {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) : Even op.imaginaryEigenvalues.card := by
  rw [show op.imaginaryEigenvalues.card = ∑ _ ∈ op.imaginaryEigenvalues, 1 by simp]
  refine even_sum_of_involutive_ne op.imaginaryEigenvalues star (fun _ ↦ 1) ?_
    (fun lam _ ↦ star_star lam) ?_ (fun _ _ ↦ rfl)
  · intro lam hlam
    obtain ⟨⟨w, heig⟩, hre⟩ := op.mem_imaginaryEigenvalues.mp hlam
    exact op.mem_imaginaryEigenvalues.mpr ⟨⟨star w, heig.conj⟩, by simpa using hre⟩
  · intro lam hlam
    obtain ⟨⟨w, heig⟩, hre⟩ := op.mem_imaginaryEigenvalues.mp hlam
    exact star_ne_self_of_re_eq_zero_of_ne_zero hre (hnc.eigenvalue_ne_zero heig)

private theorem map_conj_map_algebraMap_real (p : ℝ[X]) :
    (p.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = p.map (algebraMap ℝ ℂ) := by
  rw [Polynomial.map_map]; congr 1; ext r; exact Complex.conj_ofReal r

/-- Under nullspace consistency, the multiset of purely imaginary roots of
`op.tildeDPlus.charpoly.map (algebraMap ℝ ℂ)` (counted with multiplicity) has even cardinality. -/
theorem even_card_filter_imaginary_roots_charpoly {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) :
    Even ((op.tildeDPlus.charpoly.map (algebraMap ℝ ℂ)).roots.filter
      (fun lam : ℂ ↦ lam.re = 0)).card := by
  set pc := op.tildeDPlus.charpoly.map (algebraMap ℝ ℂ)
  have hcard : (pc.roots.filter (fun lam : ℂ ↦ lam.re = 0)).card =
      ∑ lam ∈ op.imaginaryEigenvalues, pc.roots.count lam := by
    have htoFinset : (pc.roots.filter (fun lam : ℂ ↦ lam.re = 0)).toFinset =
        op.imaginaryEigenvalues := by ext lam; simp [imaginaryEigenvalues_def, pc]
    rw [← Multiset.toFinset_sum_count_eq (pc.roots.filter (fun lam : ℂ ↦ lam.re = 0)), htoFinset]
    exact Finset.sum_congr rfl fun lam hlam ↦
      Multiset.count_filter_of_pos (Finset.mem_filter.mp hlam).2
  rw [hcard]
  refine even_sum_of_involutive_ne op.imaginaryEigenvalues star (fun lam ↦ pc.roots.count lam)
    ?_ (fun lam _ ↦ star_star lam) ?_ ?_
  · intro lam hlam
    obtain ⟨⟨w, heig⟩, hre⟩ := op.mem_imaginaryEigenvalues.mp hlam
    exact op.mem_imaginaryEigenvalues.mpr ⟨⟨star w, heig.conj⟩, by simpa using hre⟩
  · intro lam hlam
    obtain ⟨⟨w, heig⟩, hre⟩ := op.mem_imaginaryEigenvalues.mp hlam
    exact star_ne_self_of_re_eq_zero_of_ne_zero hre (hnc.eigenvalue_ne_zero heig)
  · intro lam _
    rw [Polynomial.count_roots, Polynomial.count_roots]
    have hmul :=
      Polynomial.eq_rootMultiplicity_map (p := pc) (f := starRingEnd ℂ) star_injective lam
    rwa [map_conj_map_algebraMap_real op.tildeDPlus.charpoly, eq_comm] at hmul

end ZerosAndImaginarySpectrum

/-! ### 4. $H$-Normality of Purely Imaginary Eigenvalues -/

section NormalEigenvalues

variable {n q : ℕ} {a b : ℝ}

/-- Normality of $\lambda \in \mathbb{C}$ for $\tilde{D}_+$ with respect to $\langle \cdot, \cdot
\rangle_H$: $H$-orthogonality against eigenvectors of all $\mu \neq \lambda$, and equality of
algebraic and geometric multiplicities. -/
def IsNormalEigenvalue (op : SBPOperator n q a b) (lam : ℂ) : Prop :=
  (∀ (w : Fin (n + 1) → ℂ) (μ : ℂ) (v : Fin (n + 1) → ℂ),
    IsComplexEigenpair op.tildeDPlus lam w →
    IsComplexEigenpair op.tildeDPlus μ v →
    μ ≠ lam → op.innerH w v = 0) ∧
  (op.tildeDPlus.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity lam =
    Module.finrank ℂ (Module.End.eigenspace (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam)

theorem isNormalEigenvalue_def (op : SBPOperator n q a b) (lam : ℂ) :
    op.IsNormalEigenvalue lam =
      ((∀ (w : Fin (n + 1) → ℂ) (μ : ℂ) (v : Fin (n + 1) → ℂ),
        IsComplexEigenpair op.tildeDPlus lam w → IsComplexEigenpair op.tildeDPlus μ v →
          μ ≠ lam → op.innerH w v = 0) ∧
      (op.tildeDPlus.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity lam =
        Module.finrank ℂ
          (Module.End.eigenspace (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam)) := rfl

@[simp, grind =] theorem isNormalEigenvalue_iff {op : SBPOperator n q a b} {lam : ℂ} :
    op.IsNormalEigenvalue lam ↔
      (∀ (w : Fin (n + 1) → ℂ) (μ : ℂ) (v : Fin (n + 1) → ℂ),
        IsComplexEigenpair op.tildeDPlus lam w → IsComplexEigenpair op.tildeDPlus μ v →
          μ ≠ lam → op.innerH w v = 0) ∧
      (op.tildeDPlus.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity lam =
        Module.finrank ℂ
          (Module.End.eigenspace (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam) := Iff.rfl

/-- Eigenvector $H$-orthogonality projection of `SBPOperator.IsNormalEigenvalue`. -/
theorem IsNormalEigenvalue.innerH_eq_zero {op : SBPOperator n q a b} {lam : ℂ}
    (hnorm : op.IsNormalEigenvalue lam) {w : Fin (n + 1) → ℂ} {μ : ℂ} {v : Fin (n + 1) → ℂ}
    (hw : IsComplexEigenpair op.tildeDPlus lam w) (hv : IsComplexEigenpair op.tildeDPlus μ v)
    (hμ : μ ≠ lam) : op.innerH w v = 0 := hnorm.1 w μ v hw hv hμ

/-- Equality of algebraic and geometric multiplicities for a normal eigenvalue of $\tilde{D}_+$. -/
theorem IsNormalEigenvalue.rootMultiplicity_eq_finrank_eigenspace {op : SBPOperator n q a b}
    {lam : ℂ} (hnorm : op.IsNormalEigenvalue lam) :
    (op.tildeDPlus.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity lam =
      Module.finrank ℂ
        (Module.End.eigenspace (op.tildeDPlus.map (algebraMap ℝ ℂ)).mulVecLin lam) := hnorm.2

private theorem innerH_mulVec_tildeDPlus_of_re_eq_zero (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0)
    (v : Fin (n + 1) → ℂ) :
    op.innerH w (op.tildeDPlus.map (algebraMap ℝ ℂ) *ᵥ v) = lam * op.innerH w v := by
  obtain ⟨hp0, hpn, hS⟩ := (op.re_eq_zero_iff_of_isComplexEigenpair heig).mp hre
  set Hc := op.H.map (algebraMap ℝ ℂ)
  set Dc := op.tildeDPlus.map (algebraMap ℝ ℂ)
  have hHD : Hc * Dc = (Matrix.vecMulVec op.p₀ op.p₀).map (algebraMap ℝ ℂ) +
      (Matrix.vecMulVec op.pₙ op.pₙ).map (algebraMap ℝ ℂ) +
      op.S.map (algebraMap ℝ ℂ) - Dcᵀ * Hc := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) op.H_mul_tildeDPlus_add_transpose
    rw [map_algebraMap_add, map_algebraMap_mul, map_algebraMap_mul, map_algebraMap_transpose,
      map_algebraMap_add, map_algebraMap_add] at h
    exact eq_sub_of_add_eq h
  have hp0_orth : star w ⬝ᵥ ((Matrix.vecMulVec op.p₀ op.p₀).map (algebraMap ℝ ℂ) *ᵥ v) = 0 := by
    rw [map_algebraMap_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_ofReal_right, hp0, star_zero, mul_zero]
  have hpn_orth : star w ⬝ᵥ ((Matrix.vecMulVec op.pₙ op.pₙ).map (algebraMap ℝ ℂ) *ᵥ v) = 0 := by
    rw [map_algebraMap_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_ofReal_right, hpn, star_zero, mul_zero]
  have hS_orth : star w ⬝ᵥ (op.S.map (algebraMap ℝ ℂ) *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hvec : star w ᵥ* op.S.map (algebraMap ℝ ℂ) = star (op.S.map (algebraMap ℝ ℂ) *ᵥ w) := by
      rw [Matrix.star_mulVec, conjTranspose_map_algebraMap, op.transpose_S]
    rw [hvec, hS, star_zero, zero_dotProduct]
  rw [innerH_def, Matrix.mulVec_mulVec, hHD, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, dotProduct_sub, dotProduct_add, dotProduct_add, hp0_orth, hpn_orth,
    hS_orth, add_zero, add_zero, zero_sub, star_dotProduct_transpose_mul_H_mulVec,
    heig.mulVec_eq, op.innerH_smul_left, star_eq_neg_of_re_eq_zero hre, neg_mul, neg_neg]

/-- Any $\lambda$-eigenvector $\mathbf{w}$ of $\tilde{D}_+$ with $\mathrm{Re}(\lambda) = 0$ is
$H$-orthogonal to every eigenvector $\mathbf{v}$ of $\tilde{D}_+$ for $\mu \neq \lambda$. -/
theorem innerH_eq_zero_of_re_eq_zero (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0)
    {μ : ℂ} {v : Fin (n + 1) → ℂ} (hv : IsComplexEigenpair op.tildeDPlus μ v) (hμ : μ ≠ lam) :
    op.innerH w v = 0 := by
  have h1 : μ * op.innerH w v = op.innerH w (op.tildeDPlus.map (algebraMap ℝ ℂ) *ᵥ v) := by
    rw [hv.mulVec_eq, op.innerH_smul_right]
  rw [op.innerH_mulVec_tildeDPlus_of_re_eq_zero heig hre v] at h1
  exact (mul_eq_zero.mp (show (μ - lam) * op.innerH w v = 0 by linear_combination h1)).resolve_left
    (sub_ne_zero.mpr hμ)

/-- Every complex scalar $\lambda$ with $\mathrm{Re}(\lambda) = 0$ satisfies
`op.IsNormalEigenvalue lam`. -/
theorem isNormalEigenvalue_of_re_eq_zero (op : SBPOperator n q a b) {lam : ℂ}
    (hre : lam.re = 0) : op.IsNormalEigenvalue lam := by
  refine ⟨fun w μ v hw hv hμ ↦ op.innerH_eq_zero_of_re_eq_zero hw hre hv hμ, ?_⟩
  set Dc := op.tildeDPlus.map (algebraMap ℝ ℂ)
  set f : Module.End ℂ (Fin (n + 1) → ℂ) := Dc.mulVecLin
  have hgen2 : f.genEigenspace lam (2 : ℕ) ≤ f.eigenspace lam := by
    intro v hv
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, sq, mul_apply_eq_comp] at hv
    set u : Fin (n + 1) → ℂ := (f - lam • 1) v
    have hu_mem : u ∈ f.eigenspace lam := by rwa [Module.End.eigenspace_def, LinearMap.mem_ker]
    have hu_eig : Dc *ᵥ u = lam • u := Module.End.mem_eigenspace_iff.mp hu_mem
    have hu_zero : u = 0 := by
      by_contra hu_ne
      have heig_u : IsComplexEigenpair op.tildeDPlus lam u := ⟨hu_ne, hu_eig⟩
      have hu_def : u = Dc *ᵥ v - lam • v := rfl
      have hinner : op.innerH u u = 0 := by
        calc
          op.innerH u u = op.innerH u (Dc *ᵥ v - lam • v) := by rw [← hu_def]
          _ = op.innerH u (Dc *ᵥ v) - lam * op.innerH u v := by
            rw [op.innerH_sub_right, op.innerH_smul_right]
          _ = lam * op.innerH u v - lam * op.innerH u v := by
            rw [op.innerH_mulVec_tildeDPlus_of_re_eq_zero heig_u hre v]
          _ = 0 := sub_self _
      exact hu_ne (op.innerH_self_eq_zero_iff.mp hinner)
    rwa [Module.End.eigenspace_def, LinearMap.mem_ker]
  have hgen_all : ∀ k : ℕ, f.genEigenspace lam k ≤ f.eigenspace lam := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        rcases m with _ | l
        · exact le_rfl
        · intro v hv
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_succ,
            mul_apply_eq_comp] at hv
          have h1 : (f - lam • 1) v ∈ f.eigenspace lam :=
            ih ((Module.End.mem_genEigenspace_nat.mpr hv))
          rw [Module.End.eigenspace_def, LinearMap.mem_ker] at h1
          exact hgen2 (by
            rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, sq, mul_apply_eq_comp]
            exact h1)
  have hmax_eq : f.maxGenEigenspace lam = f.eigenspace lam :=
    le_antisymm (by rw [← Module.End.iSup_genEigenspace_eq, iSup_le_iff]; exact hgen_all)
      f.eigenspace_le_maxGenEigenspace
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq f lam, hmax_eq]

/-- If $(\lambda, \mathbf{w})$ is a complex eigenpair of $\tilde{D}_+$ with
$\mathrm{Re}(\lambda) = 0$, then $\lambda$ is an $H$-normal eigenvalue with positive algebraic
(and geometric) multiplicity. -/
theorem isNormalEigenvalue_and_pos_rootMultiplicity_of_re_eq_zero (op : SBPOperator n q a b)
    {lam : ℂ} {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w)
    (hre : lam.re = 0) :
    op.IsNormalEigenvalue lam ∧
      0 < (op.tildeDPlus.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity lam := by
  have hnorm := op.isNormalEigenvalue_of_re_eq_zero hre
  refine ⟨hnorm, ?_⟩
  rw [hnorm.rootMultiplicity_eq_finrank_eigenspace]
  exact Module.End.pos_finrank_genEigenspace_of_hasEigenvalue
    ((exists_isComplexEigenpair_iff_hasEigenvalue op.tildeDPlus lam).mp ⟨w, heig⟩)
    zero_lt_one

end NormalEigenvalues

/-! ### 5. Grid-Monomial $H$-Orthogonality and Sharpness Without Nullspace Consistency -/

section GridOrthogonality

variable {n q : ℕ} {a b : ℝ}

private theorem mul_innerH_ofReal_eq_neg_innerH_DMinus (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0)
    (u : Fin (n + 1) → ℝ) :
    lam * op.innerH (fun i ↦ (u i : ℂ)) w =
      -op.innerH (fun i ↦ ((op.DMinus *ᵥ u) i : ℂ)) w := by
  obtain ⟨_, hpn, _⟩ := (op.re_eq_zero_iff_of_isComplexEigenpair heig).mp hre
  set uc : Fin (n + 1) → ℂ := fun i ↦ (u i : ℂ)
  have hstar_uc : star uc = uc := funext fun i ↦ Complex.conj_ofReal (u i)
  have hstar_dm : star (fun i : Fin (n + 1) ↦ ((op.DMinus *ᵥ u) i : ℂ)) =
      fun i ↦ ((op.DMinus *ᵥ u) i : ℂ) := funext fun i ↦ Complex.conj_ofReal _
  have hHD_eq : op.H.map (algebraMap ℝ ℂ) * op.tildeDPlus.map (algebraMap ℝ ℂ) =
      (Matrix.vecMulVec op.pₙ op.pₙ).map (algebraMap ℝ ℂ) -
        (op.DMinus.map (algebraMap ℝ ℂ))ᵀ * op.H.map (algebraMap ℝ ℂ) := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) op.H_mul_tildeDPlus_eq
    rwa [map_algebraMap_mul, map_algebraMap_sub, map_algebraMap_mul, map_algebraMap_transpose] at h
  have hpn_term : uc ⬝ᵥ ((Matrix.vecMulVec op.pₙ op.pₙ).map (algebraMap ℝ ℂ) *ᵥ w) = 0 := by
    rw [map_algebraMap_vecMulVec_mulVec, hpn, zero_smul, dotProduct_zero]
  have hdm_term : uc ⬝ᵥ (((op.DMinus.map (algebraMap ℝ ℂ))ᵀ * op.H.map (algebraMap ℝ ℂ)) *ᵥ w) =
      op.innerH (fun i ↦ ((op.DMinus *ᵥ u) i : ℂ)) w := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hmv : op.DMinus.map (algebraMap ℝ ℂ) *ᵥ uc = fun i ↦ ((op.DMinus *ᵥ u) i : ℂ) := by
      ext i; simp [uc, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hmv, innerH_def, hstar_dm]
  rw [← op.innerH_smul_right, ← heig.mulVec_eq, innerH_def, hstar_uc, Matrix.mulVec_mulVec,
    hHD_eq, Matrix.sub_mulVec, dotProduct_sub, hpn_term, hdm_term, zero_sub]

/-- For any complex eigenpair $(\lambda, \mathbf{w})$ of $\tilde{D}_+$ with $\mathrm{Re}(\lambda) =
0$ and $\lambda \neq 0$, $\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$ for all $0 \le j \le q$.
-/
theorem innerH_pow_eq_zero_of_re_eq_zero_of_ne_zero (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0)
    (hlam : lam ≠ 0) {j : ℕ} (hj : j ≤ q) :
    op.innerH (fun i ↦ ((op.x i ^ j : ℝ) : ℂ)) w = 0 := by
  induction j with
  | zero =>
      have h0 := op.mul_innerH_ofReal_eq_neg_innerH_DMinus heig hre 1
      rw [op.mulVec_DMinus_one,
        show (fun i : Fin (n + 1) ↦ (((0 : Fin (n + 1) → ℝ) i : ℂ))) = 0 by ext i; simp,
        op.innerH_zero_left, neg_zero] at h0
      simpa using (mul_eq_zero.mp h0).resolve_left hlam
  | succ k ih =>
      have hstep := op.mul_innerH_ofReal_eq_neg_innerH_DMinus heig hre (op.x ^ (k + 1))
      have hstar_nat : star ((k + 1 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by simp
      rw [op.mulVec_DMinus_pow k hj,
        show (fun i : Fin (n + 1) ↦ ((((k + 1 : ℕ) : ℝ) • (op.x ^ k)) i : ℂ)) =
          ((k + 1 : ℕ) : ℂ) • fun i ↦ ((op.x i ^ k : ℝ) : ℂ) by ext i; simp,
        op.innerH_smul_left, hstar_nat, ih (Nat.le_of_succ_le hj), mul_zero, neg_zero] at hstep
      simpa using (mul_eq_zero.mp hstep).resolve_left hlam

/-- Unconditional sub-maximal grid-monomial $H$-orthogonality: for any complex eigenpair
$(\lambda, \mathbf{w})$ of $\tilde{D}_+$ with $\mathrm{Re}(\lambda) = 0$ and any $j + 1 \le q$,
$\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$. -/
theorem innerH_pow_eq_zero_of_lt_order (op : SBPOperator n q a b) {lam : ℂ}
    {w : Fin (n + 1) → ℂ} (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0)
    {j : ℕ} (hj : j + 1 ≤ q) :
    op.innerH (fun i ↦ ((op.x i ^ j : ℝ) : ℂ)) w = 0 := by
  by_cases hlam : lam = 0
  · have hstep := op.mul_innerH_ofReal_eq_neg_innerH_DMinus heig hre (op.x ^ (j + 1))
    have hstar_nat : star ((j + 1 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by simp
    rw [hlam, zero_mul, op.mulVec_DMinus_pow j hj,
      show (fun i : Fin (n + 1) ↦ ((((j + 1 : ℕ) : ℝ) • (op.x ^ j)) i : ℂ)) =
        ((j + 1 : ℕ) : ℂ) • fun i ↦ ((op.x i ^ j : ℝ) : ℂ) by ext i; simp,
      op.innerH_smul_left, hstar_nat, eq_comm, neg_eq_zero] at hstep
    exact (mul_eq_zero.mp hstep).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
  · exact op.innerH_pow_eq_zero_of_re_eq_zero_of_ne_zero heig hre hlam (Nat.le_of_succ_le hj)

/-- Under nullspace consistency, for any complex eigenpair $(\lambda, \mathbf{w})$ of $\tilde{D}_+$
with $\mathrm{Re}(\lambda) = 0$ and any $0 \le j \le q$,
$\langle \mathbf{x}^j, \mathbf{w} \rangle_H = 0$. -/
theorem innerH_pow_eq_zero_of_re_eq_zero {op : SBPOperator n q a b}
    (hnc : op.IsNullspaceConsistent) {lam : ℂ} {w : Fin (n + 1) → ℂ}
    (heig : IsComplexEigenpair op.tildeDPlus lam w) (hre : lam.re = 0) {j : ℕ} (hj : j ≤ q) :
    op.innerH (fun i ↦ ((op.x i ^ j : ℝ) : ℂ)) w = 0 :=
  op.innerH_pow_eq_zero_of_re_eq_zero_of_ne_zero heig hre (hnc.eigenvalue_ne_zero heig) hj

end GridOrthogonality

end SBPOperator

/-! ### 6. Standalone $3 \times 3$ Sharpness Counterexample & $6 \times 6$ Non-Vacuity -/

section SharpnessAndNonVacuity

private theorem sum_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

private theorem single_one_dotProduct_fin3 (k : Fin 3) (v : Fin 3 → ℝ) :
    (Pi.single k (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ v = v k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [Pi.single_eq_of_ne hjk, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ k) hmem

private theorem posDef_nonNullspaceH :
    (Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]]).PosDef := by
  set H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
  · have hstar : star u = u := rfl
    have h0 : (H *ᵥ u) 0 = 3 * u 0 - 2 * u 1 := by
      simp [Matrix.mulVec, dotProduct, sum_fin_three, H]; ring
    have h1 : (H *ᵥ u) 1 = -2 * u 0 + 2 * u 1 := by
      simp [Matrix.mulVec, dotProduct, sum_fin_three, H]
    have h2 : (H *ᵥ u) 2 = u 2 := by
      simp [Matrix.mulVec, dotProduct, sum_fin_three, H]
    have hquad : star u ⬝ᵥ (H *ᵥ u) = u 0 ^ 2 + 2 * (u 0 - u 1) ^ 2 + u 2 ^ 2 := by
      rw [hstar, dotProduct, sum_fin_three, h0, h1, h2]; ring
    rw [hquad]
    have h0_nn : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ (u 0 - u 1) ^ 2 := sq_nonneg _
    have h2_nn : 0 ≤ u 2 ^ 2 := sq_nonneg _
    by_contra! hle
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hu01 : u 0 - u 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hu2 : u 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    apply hu; ext i; fin_cases i <;> simp <;> linarith

private theorem sbp_nonNullspaceD :
    Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]] *
        Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]] +
      (Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]])ᵀ *
        Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]] =
      -Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) +
        Matrix.vecMulVec (Pi.single 2 1) (Pi.single 2 1) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, sum_fin_three, Matrix.transpose_apply,
    Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem mulVec_nonNullspaceD_one :
    Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]] *ᵥ
      (1 : Fin 3 → ℝ) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, sum_fin_three, Pi.one_apply, Pi.zero_apply, Matrix.of_apply]
  fin_cases i <;> norm_num

private theorem mulVec_nonNullspaceD_pow (k : ℕ) (hk : k + 1 ≤ 1) :
    Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]] *ᵥ
      ((![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) ^ (k + 1)) =
      ((k + 1 : ℕ) : ℝ) • ((![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) ^ k) := by
  have hk0 : k = 0 := by omega
  subst hk0
  ext i
  simp only [pow_one, pow_zero, Matrix.mulVec, dotProduct, sum_fin_three, Matrix.of_apply,
     zero_add]
  fin_cases i <;> norm_num

/-- Explicit $3 \times 3$ first-order SBP operator on $[-1, 1]$ with grid $\mathbf{x} = (-1, 0,
1)^\top$ and non-diagonal norm $H = \begin{pmatrix} 3 & -2 & 0 \\ -2 & 2 & 0 \\ 0 & 0 & 1
\end{pmatrix}$ that satisfies all axioms of an `SBPOperator` yet fails nullspace consistency. -/
noncomputable def nonNullspaceConsistentSBP : SBPOperator 2 1 (-1) 1 where
  DPlus := Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]]
  DMinus := Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]]
  H := Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]]
  S := 0
  p₀ := Pi.single 0 1
  pₙ := Pi.single 2 1
  x := ![(-1 : ℝ), 0, 1]
  lt_endpoints := by norm_num
  one_le_order := le_rfl
  mulVec_DPlus_one := by exact mulVec_nonNullspaceD_one
  mulVec_DPlus_pow := by exact mulVec_nonNullspaceD_pow
  mulVec_DMinus_one := by exact mulVec_nonNullspaceD_one
  mulVec_DMinus_pow := by exact mulVec_nonNullspaceD_pow
  dotProduct_p₀_pow := fun j _ ↦ by rw [single_one_dotProduct_fin3]; simp
  dotProduct_pₙ_pow := fun j _ ↦ by rw [single_one_dotProduct_fin3]; simp
  posDef_H := by exact posDef_nonNullspaceH
  posSemidef_S := Matrix.PosSemidef.zero
  sbp_DPlus := by rw [sbp_nonNullspaceD, add_zero]
  sbp_DMinus := by exact sbp_nonNullspaceD
  injective_x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

@[simp] theorem nonNullspaceConsistentSBP_DPlus :
    nonNullspaceConsistentSBP.DPlus =
      Matrix.of ![![(-1 / 2 : ℝ), 0, 1 / 2], ![-1 / 2, 0, 1 / 2], ![-1 / 2, 0, 1 / 2]] := rfl

@[simp] theorem nonNullspaceConsistentSBP_H :
    nonNullspaceConsistentSBP.H =
      Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]] := rfl

@[simp] theorem nonNullspaceConsistentSBP_p₀ :
    nonNullspaceConsistentSBP.p₀ = Pi.single 0 1 := rfl

@[simp] theorem nonNullspaceConsistentSBP_x :
    nonNullspaceConsistentSBP.x = ![(-1 : ℝ), 0, 1] := rfl

private theorem mulVec_nonNullspaceConsistentSBP_e1 :
    nonNullspaceConsistentSBP.DPlus *ᵥ ![(0 : ℝ), 1, 0] = 0 := by
  rw [nonNullspaceConsistentSBP_DPlus]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `nonNullspaceConsistentSBP` is not nullspace consistent because $(0, 1, 0)^\top \in \ker(D_+)$
is not a scalar multiple of $\mathbf{1}$. -/
theorem not_isNullspaceConsistent_nonNullspaceConsistentSBP :
    ¬ nonNullspaceConsistentSBP.IsNullspaceConsistent := by
  rw [SBPOperator.isNullspaceConsistent_iff_forall]
  intro hall
  obtain ⟨c, hc⟩ := (hall ![(0 : ℝ), 1, 0]).mp mulVec_nonNullspaceConsistentSBP_e1
  have hc0 : (0 : ℝ) = c := by simpa using congrFun hc 0
  have hc1 : (1 : ℝ) = c := by simpa using congrFun hc 1
  linarith

/-- `(0, ![0, 1, 0])` is a complex eigenpair of `nonNullspaceConsistentSBP.tildeDPlus` with zero
real part. -/
theorem isComplexEigenpair_zero_nonNullspaceConsistentSBP :
    IsComplexEigenpair nonNullspaceConsistentSBP.tildeDPlus 0 ![0, 1, 0] := by
  have hv_ne : (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h0; have h1 := congrFun h0 1; norm_num at h1
  have hv_mul : nonNullspaceConsistentSBP.tildeDPlus *ᵥ ![(0 : ℝ), 1, 0] =
      (0 : ℝ) • ![(0 : ℝ), 1, 0] := by
    rw [SBPOperator.mulVec_tildeDPlus, zero_smul, mulVec_nonNullspaceConsistentSBP_e1]
    have hp0 : nonNullspaceConsistentSBP.p₀ ⬝ᵥ ![(0 : ℝ), 1, 0] = 0 := by
      rw [nonNullspaceConsistentSBP_p₀, single_one_dotProduct_fin3]; rfl
    rw [hp0, zero_smul, add_zero]
  have hpair := IsComplexEigenpair.of_real hv_ne hv_mul
  have hcast : (fun i : Fin 3 ↦ ((![(0 : ℝ), 1, 0] : Fin 3 → ℝ) i : ℂ)) = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp
  simpa [hcast] using hpair

/-- Failure of top-degree ($j = q = 1$) grid-monomial $H$-orthogonality without nullspace
consistency: $\langle \mathbf{x}^1, (0, 1, 0)^\top \rangle_H = 2 \neq 0$. -/
theorem innerH_pow_one_nonNullspaceConsistentSBP :
    nonNullspaceConsistentSBP.innerH
      (fun i ↦ ((nonNullspaceConsistentSBP.x i ^ 1 : ℝ) : ℂ)) ![0, 1, 0] = 2 := by
  have hcast : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) =
      fun i : Fin 3 ↦ ((![(0 : ℝ), 1, 0] : Fin 3 → ℝ) i : ℂ) := by
    ext i; fin_cases i <;> simp
  rw [hcast, SBPOperator.innerH_ofReal, nonNullspaceConsistentSBP_x, nonNullspaceConsistentSBP_H]
  have hreal : (fun i : Fin 3 ↦ (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) i ^ 1) ⬝ᵥ
      (Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 2, 0], ![0, 0, 1]] *ᵥ ![(0 : ℝ), 1, 0]) = 2 := by
    simp only [dotProduct, sum_fin_three, Matrix.mulVec, Matrix.of_apply]; norm_num
  rw [hreal]; norm_num

/-- Hypothesis-sharpness disproof: without `SBPOperator.IsNullspaceConsistent`, grid-monomial
$H$-orthogonality up to order $q$ fails in general. -/
theorem not_forall_innerH_pow_eq_zero_without_isNullspaceConsistent :
    ¬ ∀ (op : SBPOperator 2 1 (-1) 1) (lam : ℂ) (w : Fin 3 → ℂ),
      IsComplexEigenpair op.tildeDPlus lam w → lam.re = 0 →
        ∀ j ≤ 1, op.innerH (fun i ↦ ((op.x i ^ j : ℝ) : ℂ)) w = 0 := by
  intro hall
  have h := hall nonNullspaceConsistentSBP 0 ![0, 1, 0]
    isComplexEigenpair_zero_nonNullspaceConsistentSBP Complex.zero_re 1 le_rfl
  rw [innerH_pow_one_nonNullspaceConsistentSBP] at h
  norm_num at h

/-- Non-vacuity witness on `counterexampleSBP`: $\lambda_+ = i / \sqrt{5}$ is $H$-normal. -/
theorem isNormalEigenvalue_counterexample_pos :
    counterexampleSBP.IsNormalEigenvalue counterexampleEigenvalPos :=
  counterexampleSBP.isNormalEigenvalue_of_re_eq_zero re_counterexampleEigenvalPos

/-- Non-vacuity witness on `counterexampleSBP`: $\lambda_- = -i / \sqrt{5}$ is $H$-normal. -/
theorem isNormalEigenvalue_counterexample_neg :
    counterexampleSBP.IsNormalEigenvalue counterexampleEigenvalNeg :=
  counterexampleSBP.isNormalEigenvalue_of_re_eq_zero re_counterexampleEigenvalNeg

/-- Non-vacuity witness for normal-eigenvalue $H$-orthogonality on `counterexampleSBP`:
$\langle \mathbf{w}_+, \mathbf{w}_- \rangle_H = 0$. -/
theorem innerH_counterexampleEigenvec_pos_neg :
    counterexampleSBP.innerH counterexampleEigenvecPos counterexampleEigenvecNeg = 0 := by
  refine isNormalEigenvalue_counterexample_pos.innerH_eq_zero
    isComplexEigenpair_counterexample_pos isComplexEigenpair_counterexample_neg ?_
  intro heq
  rw [counterexampleEigenvalNeg_def, counterexampleEigenvalPos_def] at heq
  have hs_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have him := congrArg Complex.im ((div_left_inj₀ hs_ne).mp heq)
  norm_num at him

/-- Non-vacuity witness for grid-monomial $H$-orthogonality on `counterexampleSBP`:
$\langle \mathbf{x}^j, \mathbf{w}_+ \rangle_H = 0$ for all $j \le 1$. -/
theorem innerH_pow_counterexampleEigenvecPos_eq_zero {j : ℕ} (hj : j ≤ 1) :
    counterexampleSBP.innerH
      (fun i ↦ ((counterexampleSBP.x i ^ j : ℝ) : ℂ)) counterexampleEigenvecPos = 0 :=
  counterexampleSBP.innerH_pow_eq_zero_of_re_eq_zero isNullspaceConsistent_counterexampleSBP
    isComplexEigenpair_counterexample_pos re_counterexampleEigenvalPos hj

/-- Non-vacuity witness for imaginary-spectrum nonemptiness and parity on `counterexampleSBP`. -/
theorem nonempty_and_even_card_imaginaryEigenvalues_counterexampleSBP :
    counterexampleSBP.imaginaryEigenvalues.Nonempty ∧
      Even counterexampleSBP.imaginaryEigenvalues.card :=
  ⟨counterexampleSBP.nonempty_imaginaryEigenvalues_of_not_hasEigenvalueProperty
      not_hasEigenvalueProperty_counterexampleSBP,
    counterexampleSBP.even_card_imaginaryEigenvalues isNullspaceConsistent_counterexampleSBP⟩

/-- Direct witness for Lemma 2 (`re_nonneg_and_eq_zero_iff_of_isComplexEigenpair`) on
`counterexampleSBP`: at `(counterexampleEigenvalPos, counterexampleEigenvecPos)`,
`0 ≤ counterexampleEigenvalPos.re` and the boundary/dissipation annihilation conditions hold. -/
theorem re_nonneg_and_eq_zero_iff_counterexample_pos :
    0 ≤ counterexampleEigenvalPos.re ∧
      ((fun i ↦ (counterexampleSBP.p₀ i : ℂ)) ⬝ᵥ counterexampleEigenvecPos = 0 ∧
        (fun i ↦ (counterexampleSBP.pₙ i : ℂ)) ⬝ᵥ counterexampleEigenvecPos = 0 ∧
        counterexampleSBP.S.map (algebraMap ℝ ℂ) *ᵥ counterexampleEigenvecPos = 0) := by
  have h := counterexampleSBP.re_nonneg_and_eq_zero_iff_of_isComplexEigenpair
    isComplexEigenpair_counterexample_pos
  exact ⟨h.1, h.2.mp re_counterexampleEigenvalPos⟩

end SharpnessAndNonVacuity

end Papers.arxiv_2201_01193
